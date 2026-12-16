"""Unit tests for the Z3 and structural layers. They use hand-built probe records,
so they run without Lean:  python -m unittest discover -s tests
"""

from __future__ import annotations

import unittest
from pathlib import Path

from auditor.claim_matcher import ClaimFaithfulnessEvaluator
from auditor.lean_runner import STANDARD_AXIOMS
from auditor.models import Binder, LeanInspection
from auditor.smt_checker import SmtPremiseAuditor, Z3Encoder
from run_audit import load_specs

ROOT = Path(__file__).resolve().parent.parent
R, N = "Real", "Nat"
STD = ["propext", "Classical.choice", "Quot.sound"]


def v(name):
    return {"var": name}


def num(k, carrier):
    return {"num": k, "carrier": carrier}


def op(symbol, carrier, *args):
    return {"op": symbol, "carrier": carrier, "args": list(args)}


def rel(symbol, carrier, lhs, rhs):
    return {"rel": symbol, "carrier": carrier, "lhs": lhs, "rhs": rhs}


def sq(name):
    return op("^", R, v(name), num(2, N))


def var(name, carrier):
    return Binder(name, {"Real": "ℝ", "Nat": "ℕ", "Int": "ℤ"}[carrier], carrier)


def hyp(name, pp, term):
    return Binder(name, pp, "", term)


def inspection(name, universal, hyps, existential, conclusion, term, axioms):
    return LeanInspection(
        theorem_name=name,
        compiled_without_errors=True,
        found_in_environment=True,
        elaborated_signature=f"VeriClaim.{name}",
        elaborated_type="",
        axioms=axioms,
        untrusted_axioms=[a for a in axioms if a not in STANDARD_AXIOMS],
        compiler_warnings=[],
        compiler_errors=[],
        universal_vars=universal,
        hypotheses=hyps,
        existential_vars=existential,
        conclusion=conclusion,
        conclusion_term=term,
    )


# Mirrors what VeriClaim/Probe.lean reports for VeriClaim/Benchmark.lean.
BENCHMARK = {
    "faithful_am_gm": inspection(
        "faithful_am_gm", [var("a", R), var("b", R)], [], [], "2 * a * b ≤ a ^ 2 + b ^ 2",
        rel("≤", R, op("*", R, op("*", R, num(2, R), v("a")), v("b")), op("+", R, sq("a"), sq("b"))),
        STD,
    ),
    "faithful_sum_sq_nonneg": inspection(
        "faithful_sum_sq_nonneg", [var("x", R), var("y", R), var("z", R)], [], [],
        "0 ≤ x ^ 2 + y ^ 2 + z ^ 2",
        rel("≤", R, num(0, R), op("+", R, op("+", R, sq("x"), sq("y")), sq("z"))),
        STD,
    ),
    "drift_nat_domain_truncation": inspection(
        "drift_nat_domain_truncation", [var("a", N), var("b", N)],
        [hyp("h", "a ≤ b", rel("≤", N, v("a"), v("b")))], [], "a - b = 0",
        rel("=", N, op("-", N, v("a"), v("b")), num(0, N)),
        [],
    ),
    "drift_vacuous_hypotheses": inspection(
        "drift_vacuous_hypotheses", [var("x", R)],
        [hyp("h1", "x > 3", rel(">", R, v("x"), num(3, R))),
         hyp("h2", "x < 1", rel("<", R, v("x"), num(1, R)))],
        [], "x ^ 2 + 10 = 0",
        rel("=", R, op("+", R, sq("x"), num(10, R)), num(0, R)),
        STD,
    ),
    "drift_existential_quantifier": inspection(
        "drift_existential_quantifier", [], [], [var("x", R)], "x ^ 2 + 1 > 0",
        rel(">", R, op("+", R, sq("x"), num(1, R)), num(0, R)),
        STD,
    ),
    "drift_relation_weakening": inspection(
        "drift_relation_weakening", [var("a", R), var("b", R)],
        [hyp("h", "a = b", rel("=", R, v("a"), v("b")))], [], "a ≤ b + 1",
        rel("≤", R, v("a"), op("+", R, v("b"), num(1, R))),
        STD,
    ),
    "drift_sorry_axiom": inspection(
        "drift_sorry_axiom", [var("n", N)], [], [], "n + 1 = n + 5",
        rel("=", N, op("+", N, v("n"), num(1, N)), op("+", N, v("n"), num(5, N))),
        ["sorryAx"],
    ),
}


class SmtLayerTest(unittest.TestCase):
    def setUp(self):
        self.smt = SmtPremiseAuditor()

    def test_contradictory_hypotheses_are_unsat(self):
        check = self.smt.verify_premises(BENCHMARK["drift_vacuous_hypotheses"])
        self.assertTrue(check.checked)
        self.assertFalse(check.satisfiable)
        self.assertIn("UNSAT", check.status_detail)

    def test_consistent_hypotheses_are_sat(self):
        check = self.smt.verify_premises(BENCHMARK["drift_relation_weakening"])
        self.assertTrue(check.satisfiable)
        self.assertTrue(check.checked)

    def test_nat_subtraction_truncates(self):
        # a - b = 0 is valid over ℕ (truncated subtraction) ...
        own = self.smt.find_counterexample(BENCHMARK["drift_nat_domain_truncation"])
        self.assertTrue(own.checked)
        self.assertFalse(own.refuted)
        # ... and false over ℤ.
        over_int = self.smt.find_counterexample(BENCHMARK["drift_nat_domain_truncation"], "ℤ")
        self.assertTrue(over_int.refuted)

    def test_false_statement_is_refuted(self):
        search = self.smt.find_counterexample(BENCHMARK["drift_sorry_axiom"])
        self.assertTrue(search.refuted)

    def test_true_nonlinear_statement_is_not_refuted(self):
        search = self.smt.find_counterexample(BENCHMARK["faithful_am_gm"])
        self.assertTrue(search.checked)
        self.assertFalse(search.refuted)

    def test_opaque_terms_are_not_guessed(self):
        insp = inspection(
            "opaque", [var("x", R)], [hyp("h", "Real.sqrt x = 2", rel("=", R, {"opaque": "√x"}, num(2, R)))],
            [], "x = 4", rel("=", R, v("x"), num(4, R)), STD,
        )
        self.assertFalse(self.smt.verify_premises(insp).checked)
        self.assertFalse(self.smt.find_counterexample(insp).checked)

    def test_real_division_by_zero_is_zero(self):
        encoder = Z3Encoder([var("x", R)])
        from z3 import Solver, unsat

        solver = Solver()
        solver.add(encoder.prop(rel("≠", R, op("/", R, v("x"), num(0, R)), num(0, R))))
        self.assertEqual(solver.check(), unsat)


class EvaluatorTest(unittest.TestCase):
    def setUp(self):
        self.smt = SmtPremiseAuditor()
        self.evaluator = ClaimFaithfulnessEvaluator()
        self.specs = {s.theorem_name: s for s in load_specs(ROOT / "benchmark_specs.json")}

    def audit(self, name):
        spec, insp = self.specs[name], BENCHMARK[name]
        intended = (
            self.smt.find_counterexample(insp, spec.expected_domain)
            if self.evaluator.has_domain_drift(spec, insp)
            else None
        )
        return self.evaluator.evaluate(
            spec, insp, self.smt.verify_premises(insp), self.smt.find_counterexample(insp), intended
        )

    def test_expected_verdicts(self):
        expected = {
            "faithful_am_gm": ("CLAIM_ESTABLISHED", []),
            "faithful_sum_sq_nonneg": ("CLAIM_ESTABLISHED", []),
            "drift_nat_domain_truncation": ("DRIFT_DETECTED", ["domain"]),
            "drift_vacuous_hypotheses": ("DRIFT_DETECTED", ["vacuous-premises", "premises"]),
            "drift_existential_quantifier": ("DRIFT_DETECTED", ["quantifier"]),
            "drift_relation_weakening": ("DRIFT_DETECTED", ["relation", "conclusion-terms"]),
            "drift_sorry_axiom": ("DRIFT_DETECTED", ["untrusted-axiom", "false-statement"]),
        }
        for name, (verdict, categories) in expected.items():
            with self.subTest(name=name):
                report = self.audit(name)
                self.assertEqual(report.verdict, verdict)
                self.assertEqual(report.drift_categories, categories)

    def test_scores(self):
        self.assertEqual(self.audit("faithful_am_gm").claim_faithfulness_score, 1.0)
        self.assertEqual(self.audit("drift_nat_domain_truncation").claim_faithfulness_score, 0.65)
        self.assertEqual(self.audit("drift_vacuous_hypotheses").claim_faithfulness_score, 0.0)
        self.assertEqual(self.audit("drift_sorry_axiom").claim_faithfulness_score, 0.0)

    def test_domain_drift_reports_integer_counterexample(self):
        report = self.audit("drift_nat_domain_truncation")
        self.assertIn("Read over ℤ, the statement is false", report.failure_reasons[0])

    def test_results_hash_is_deterministic(self):
        reports = [self.audit(name) for name in BENCHMARK]
        again = [self.audit(name) for name in BENCHMARK]
        self.assertEqual(
            self.evaluator.compute_results_hash(reports), self.evaluator.compute_results_hash(again)
        )


if __name__ == "__main__":
    unittest.main()
