"""Layer 3: structural and domain drift detection, plus the faithfulness verdict.

Compares the elaborated statement (from the Lean probe) with the ground-truth claim
spec: number domain, quantifier, conclusion relation, number of hypotheses, and the
symbols of the conclusion. Every check reads structured data reported by Lean, not a
regex over pretty-printed text.
"""

from __future__ import annotations

import hashlib
import json
import re
from dataclasses import asdict

from auditor.models import (
    ClaimSpec,
    CounterexampleSearch,
    LeanInspection,
    SmtPremiseCheck,
    TheoremAuditReport,
)

CARRIER_SYMBOL = {"Real": "ℝ", "Int": "ℤ", "Nat": "ℕ", "Rat": "ℚ", "Complex": "ℂ"}
DOMAIN_ALIASES = {**CARRIER_SYMBOL, **{symbol: symbol for symbol in CARRIER_SYMBOL.values()}}
TOKEN_COVERAGE_THRESHOLD = 0.75
_TOKEN_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_'.]*|\d+(?:\.\d+)?|\S")


class ClaimFaithfulnessEvaluator:
    def statement_domains(self, inspection: LeanInspection) -> set[str]:
        """Number domains the statement quantifies over or concludes in."""
        carriers = [b.type_const for b in inspection.universal_vars + inspection.existential_vars]
        if inspection.conclusion_term and "rel" in inspection.conclusion_term:
            carriers.append(inspection.conclusion_term.get("carrier", ""))
        return {CARRIER_SYMBOL[c] for c in carriers if c in CARRIER_SYMBOL}

    def has_domain_drift(self, spec: ClaimSpec, inspection: LeanInspection) -> bool:
        expected = DOMAIN_ALIASES.get(spec.expected_domain, spec.expected_domain)
        if not expected or not inspection.found_in_environment:
            return False
        return self.statement_domains(inspection) != {expected}

    def evaluate(
        self,
        spec: ClaimSpec,
        inspection: LeanInspection,
        smt_check: SmtPremiseCheck,
        own_refutation: CounterexampleSearch | None = None,
        intended_refutation: CounterexampleSearch | None = None,
    ) -> TheoremAuditReport:
        failures: list[str] = []
        categories: list[str] = []

        # Layer 1: compiler and kernel.
        if not inspection.compiled_without_errors:
            detail = "; ".join(inspection.compiler_errors[:2])
            failures.append(
                "Lean 4 compilation failed or declaration missing." + (f" {detail}" if detail else "")
            )
            categories.append("compile-failure")
        if inspection.untrusted_axioms:
            failures.append(
                "Untrusted axioms in the kernel proof term: "
                f"{', '.join(inspection.untrusted_axioms)}. The proof is not checked by the kernel."
            )
            categories.append("untrusted-axiom")
        if own_refutation and own_refutation.refuted:
            failures.append(
                f"The statement itself is false: Z3 counterexample {own_refutation.witness}."
            )
            categories.append("false-statement")

        # Layer 2: premise consistency.
        if not smt_check.satisfiable:
            failures.append(smt_check.status_detail)
            categories.append("vacuous-premises")

        # Layer 3: structure of the statement against the claim.
        structural: list[str] = []
        expected_domain = DOMAIN_ALIASES.get(spec.expected_domain, spec.expected_domain)
        if self.has_domain_drift(spec, inspection):
            found = ", ".join(sorted(self.statement_domains(inspection))) or "no number domain"
            message = (
                f"Domain drift: the claim is over {expected_domain}, "
                f"but the Lean statement is over {found}."
            )
            if intended_refutation and intended_refutation.refuted:
                message += (
                    f" Read over {expected_domain}, the statement is false: "
                    f"Z3 counterexample {intended_refutation.witness}."
                )
            structural.append(message)
            categories.append("domain")

        actual_quantifier = "existential" if inspection.existential_vars else "universal"
        if inspection.found_in_environment and spec.expected_quantifier != actual_quantifier:
            witnesses = ", ".join(f"{b.name} : {b.type}" for b in inspection.existential_vars)
            structural.append(
                f"Quantifier drift: the claim is {spec.expected_quantifier}, "
                f"the Lean statement is {actual_quantifier}"
                + (f" (∃ {witnesses}): one witness is enough to prove it." if witnesses else ".")
            )
            categories.append("quantifier")

        actual_op = self._conclusion_relation(inspection)
        if spec.expected_conclusion_op and actual_op != spec.expected_conclusion_op:
            structural.append(
                f"Relation drift: the claim concludes with '{spec.expected_conclusion_op}', "
                f"the Lean conclusion is '{inspection.conclusion}' ('{actual_op or 'none'}')."
            )
            categories.append("relation")

        premise_count = len(inspection.hypotheses)
        if inspection.found_in_environment and premise_count != spec.expected_premise_count:
            hyps = "; ".join(f"{h.name} : {h.type}" for h in inspection.hypotheses) or "none"
            structural.append(
                f"Premise count drift: the claim has {spec.expected_premise_count} hypothesis(es), "
                f"the Lean statement has {premise_count} ({hyps})."
            )
            categories.append("premises")

        token_coverage = self._compute_token_coverage(
            inspection.conclusion, spec.expected_conclusion_tokens
        )
        if token_coverage < TOKEN_COVERAGE_THRESHOLD:
            missing = sorted(set(spec.expected_conclusion_tokens) - self._tokens(inspection.conclusion))
            structural.append(
                f"Conclusion term drift: only {token_coverage:.0%} of the expected symbols are in "
                f"'{inspection.conclusion}' (missing: {', '.join(missing)})."
            )
            categories.append("conclusion-terms")

        failures.extend(structural)
        structural_ok = not structural and inspection.found_in_environment
        compiled = inspection.compiled_without_errors
        axioms_clean = not inspection.untrusted_axioms

        score = self._compute_faithfulness_score(
            compiled=compiled,
            axioms_clean=axioms_clean,
            premises_ok=smt_check.satisfiable,
            structural_ok=not failures,
            token_coverage=token_coverage,
        )

        return TheoremAuditReport(
            theorem_name=spec.theorem_name,
            natural_language_claim=spec.natural_language_claim,
            lean_compiler_passed=compiled,
            kernel_axioms_clean=axioms_clean,
            premises_consistent=smt_check.satisfiable,
            structural_claim_aligned=structural_ok,
            claim_faithfulness_score=round(score, 4),
            verdict="CLAIM_ESTABLISHED" if not failures else "DRIFT_DETECTED",
            failure_reasons=failures,
            drift_categories=categories,
            axioms_used=inspection.axioms,
            elaborated_signature=inspection.elaborated_signature,
            smt_premise_detail=smt_check.status_detail,
            smt_refutation_detail=own_refutation.detail if own_refutation else "",
            compiler_warnings=inspection.compiler_warnings,
        )

    def compute_manifest_hash(
        self,
        specs: list[ClaimSpec],
        lean_source: str,
        lean_toolchain: str = "",
        mathlib_rev: str = "",
    ) -> str:
        """SHA-256 of everything that determines the audit's inputs."""
        payload = {
            "specs": [asdict(s) for s in specs],
            "lean_source": lean_source.replace("\r\n", "\n"),
            "lean_toolchain": lean_toolchain,
            "mathlib_rev": mathlib_rev,
        }
        canonical = json.dumps(payload, sort_keys=True, ensure_ascii=False)
        return hashlib.sha256(canonical.encode("utf-8")).hexdigest()

    def compute_results_hash(self, reports: list[TheoremAuditReport]) -> str:
        """SHA-256 of the verdicts. Same manifest + same auditor => same results hash."""
        payload = [
            {
                "theorem": r.theorem_name,
                "verdict": r.verdict,
                "score": r.claim_faithfulness_score,
                "categories": r.drift_categories,
                "axioms": r.axioms_used,
                "signature": r.elaborated_signature,
            }
            for r in reports
        ]
        canonical = json.dumps(payload, sort_keys=True, ensure_ascii=False)
        return hashlib.sha256(canonical.encode("utf-8")).hexdigest()

    @staticmethod
    def _conclusion_relation(inspection: LeanInspection) -> str:
        term = inspection.conclusion_term or {}
        return term.get("rel") or term.get("logic") or ""

    @staticmethod
    def _tokens(text: str) -> set[str]:
        return set(_TOKEN_RE.findall(text))

    def _compute_token_coverage(self, conclusion: str, expected_tokens: list[str]) -> float:
        if not expected_tokens:
            return 1.0
        present = self._tokens(conclusion)
        return sum(1 for tok in expected_tokens if tok in present) / len(expected_tokens)

    @staticmethod
    def _compute_faithfulness_score(
        compiled: bool,
        axioms_clean: bool,
        premises_ok: bool,
        structural_ok: bool,
        token_coverage: float,
    ) -> float:
        if not compiled or not axioms_clean or not premises_ok:
            return 0.0
        base = 0.5 if structural_ok else 0.15
        return min(1.0, base + 0.5 * token_coverage)
