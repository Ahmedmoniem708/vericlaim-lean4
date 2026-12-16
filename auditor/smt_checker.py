"""Layer 2: Z3 SMT checks on the elaborated statement.

* Premise consistency: are the hypotheses jointly satisfiable? If Z3 says UNSAT,
  the theorem is vacuously true (ex falso) and proves nothing about the claim.
* Counterexample search: is there an assignment that satisfies the hypotheses but
  violates the conclusion? Run once in the statement's own domain, and once in the
  claim's intended domain when the two differ (e.g. ℕ instead of ℤ).

The expression trees come from `VeriClaim/Probe.lean`. Lean semantics are kept where
they differ from plain arithmetic: ℕ subtraction truncates at 0, and division by 0 is 0.
Anything that cannot be encoded faithfully raises `Untranslatable` and is reported
as unchecked instead of being guessed.
"""

from __future__ import annotations

from typing import Any

from z3 import (
    And,
    BoolVal,
    If,
    Implies,
    Int,
    IntVal,
    Not,
    Or,
    Real,
    RealVal,
    Solver,
    sat,
    unsat,
)

from auditor.models import Binder, CounterexampleSearch, LeanInspection, SmtPremiseCheck

REAL_CARRIERS = frozenset({"Real"})
INT_CARRIERS = frozenset({"Int"})
NAT_CARRIERS = frozenset({"Nat"})
NUMERIC_CARRIERS = REAL_CARRIERS | INT_CARRIERS | NAT_CARRIERS
DOMAIN_TO_CARRIER = {
    "ℝ": "Real", "Real": "Real",
    "ℤ": "Int", "Int": "Int",
    "ℕ": "Nat", "Nat": "Nat",
}
MAX_EXPANDED_POWER = 16
SOLVER_TIMEOUT_MS = 10_000


class Untranslatable(Exception):
    """A Lean expression with no faithful Z3 encoding."""


class Z3Encoder:
    def __init__(self, binders: list[Binder], carrier_override: str | None = None) -> None:
        self.override = carrier_override
        self.variables: dict[str, Any] = {}
        self.domain_constraints: list[Any] = []
        for binder in binders:
            carrier = self.carrier(binder.type_const)
            if carrier in REAL_CARRIERS:
                self.variables[binder.name] = Real(binder.name)
            elif carrier in INT_CARRIERS | NAT_CARRIERS:
                var = Int(binder.name)
                self.variables[binder.name] = var
                if carrier in NAT_CARRIERS:
                    self.domain_constraints.append(var >= 0)

    def carrier(self, name: str) -> str:
        if self.override and name in NUMERIC_CARRIERS:
            return self.override
        return name

    def term(self, node: dict[str, Any]) -> Any:
        if "var" in node:
            if node["var"] not in self.variables:
                raise Untranslatable(f"symbol '{node['var']}' has no numeric type")
            return self.variables[node["var"]]
        if "num" in node:
            carrier = self.carrier(node.get("carrier", ""))
            if carrier in REAL_CARRIERS:
                return RealVal(node["num"])
            if carrier in INT_CARRIERS | NAT_CARRIERS:
                return IntVal(node["num"])
            raise Untranslatable(f"numeral in unsupported type '{carrier}'")
        if "op" in node:
            return self._operation(node)
        raise Untranslatable(node.get("opaque", str(node)))

    def _operation(self, node: dict[str, Any]) -> Any:
        op = node["op"]
        carrier = self.carrier(node.get("carrier", ""))
        args = node.get("args", [])
        if carrier not in NUMERIC_CARRIERS:
            raise Untranslatable(f"operation '{op}' in unsupported type '{carrier}'")
        if op == "^":
            return self._power(args, carrier)
        xs = [self.term(arg) for arg in args]
        if op == "+":
            return xs[0] + xs[1]
        if op == "*":
            return xs[0] * xs[1]
        if op == "-":
            if carrier in NAT_CARRIERS:  # truncated subtraction: 2 - 5 = 0 in ℕ
                return If(xs[0] >= xs[1], xs[0] - xs[1], IntVal(0))
            return xs[0] - xs[1]
        if op == "neg" and carrier not in NAT_CARRIERS:
            return -xs[0]
        if op == "/":
            if carrier in REAL_CARRIERS:
                return If(xs[1] == 0, RealVal(0), xs[0] / xs[1])
            if carrier in NAT_CARRIERS:  # floor division, x / 0 = 0
                return If(xs[1] == 0, IntVal(0), xs[0] / xs[1])
        raise Untranslatable(f"operation '{op}' over '{carrier}'")

    def _power(self, args: list[dict[str, Any]], carrier: str) -> Any:
        exponent = args[1]
        if "num" not in exponent or exponent["num"] > MAX_EXPANDED_POWER:
            raise Untranslatable("power with a non-literal or large exponent")
        base = self.term(args[0])
        result = RealVal(1) if carrier in REAL_CARRIERS else IntVal(1)
        for _ in range(exponent["num"]):
            result = result * base
        return result

    def prop(self, node: dict[str, Any] | None) -> Any:
        if not node:
            raise Untranslatable("missing proposition")
        if "rel" in node:
            if self.carrier(node.get("carrier", "")) not in NUMERIC_CARRIERS:
                raise Untranslatable(f"relation over '{node.get('carrier')}'")
            lhs, rhs, op = self.term(node["lhs"]), self.term(node["rhs"]), node["rel"]
            if op == "=":
                return lhs == rhs
            if op == "≠":
                return lhs != rhs
            if op == "≤":
                return lhs <= rhs
            if op == "<":
                return lhs < rhs
            if op == "≥":
                return lhs >= rhs
            if op == ">":
                return lhs > rhs
            raise Untranslatable(f"relation '{op}'")
        if "logic" in node:
            op = node["logic"]
            parts = [self.prop(arg) for arg in node.get("args", [])]
            if op == "¬":
                return Not(parts[0])
            if op == "∧":
                return And(parts[0], parts[1])
            if op == "∨":
                return Or(parts[0], parts[1])
            if op == "↔":
                return parts[0] == parts[1]
            if op == "→":
                return Implies(parts[0], parts[1])
            raise Untranslatable(f"connective '{op}'")
        if "const" in node:
            return BoolVal(bool(node["const"]))
        raise Untranslatable(node.get("opaque", str(node)))


class SmtPremiseAuditor:
    def __init__(self, timeout_ms: int = SOLVER_TIMEOUT_MS) -> None:
        self.timeout_ms = timeout_ms

    def _solver(self) -> Solver:
        solver = Solver()
        solver.set("timeout", self.timeout_ms)
        return solver

    @staticmethod
    def _witness(solver: Solver) -> str:
        model = solver.model()
        assignments = sorted((decl.name(), model[decl]) for decl in model.decls())
        return ", ".join(f"{name} = {value}" for name, value in assignments) or "any values"

    def verify_premises(self, inspection: LeanInspection) -> SmtPremiseCheck:
        if not inspection.found_in_environment:
            return SmtPremiseCheck(
                checked=False,
                satisfiable=True,
                extracted_constraints=[],
                status_detail="NOT CHECKED: declaration not found in the Lean environment.",
            )
        if not inspection.hypotheses:
            return SmtPremiseCheck(
                checked=True,
                satisfiable=True,
                extracted_constraints=[],
                status_detail="No hypotheses: the premise set is trivially consistent.",
            )

        encoder = Z3Encoder(inspection.universal_vars)
        solver = self._solver()
        solver.add(*encoder.domain_constraints)
        encoded: list[str] = []
        unencoded: list[str] = []
        for hyp in inspection.hypotheses:
            label = f"{hyp.name} : {hyp.type}"
            try:
                solver.add(encoder.prop(hyp.term))
                encoded.append(label)
            except Untranslatable:
                unencoded.append(label)

        if not encoded:
            return SmtPremiseCheck(
                checked=False,
                satisfiable=True,
                extracted_constraints=[],
                status_detail="NOT CHECKED: no hypothesis could be encoded for Z3.",
                unencoded_constraints=unencoded,
            )

        result = solver.check()
        if result == unsat:
            # Sound even if some hypotheses were skipped: a contradictory subset
            # makes the whole premise set contradictory.
            return SmtPremiseCheck(
                checked=True,
                satisfiable=False,
                extracted_constraints=encoded,
                status_detail=(
                    f"UNSAT: hypotheses [{'; '.join(encoded)}] are contradictory, "
                    "so the theorem is vacuously true and says nothing about the claim."
                ),
                unencoded_constraints=unencoded,
            )
        if result == sat:
            witness = self._witness(solver)
            detail = f"SAT: hypotheses are jointly satisfiable (witness: {witness})."
            if unencoded:
                detail += f" {len(unencoded)} hypothesis(es) could not be encoded and were not checked."
            return SmtPremiseCheck(
                checked=not unencoded,
                satisfiable=True,
                extracted_constraints=encoded,
                status_detail=detail,
                witness=witness,
                unencoded_constraints=unencoded,
            )
        return SmtPremiseCheck(
            checked=False,
            satisfiable=True,
            extracted_constraints=encoded,
            status_detail=f"UNKNOWN: Z3 returned no answer ({solver.reason_unknown()}).",
            unencoded_constraints=unencoded,
        )

    def find_counterexample(
        self, inspection: LeanInspection, domain: str | None = None
    ) -> CounterexampleSearch:
        """Look for values satisfying every hypothesis while violating the conclusion.

        With `domain`, every numeric type is reinterpreted in that domain, which is how
        the auditor checks a statement against the domain the claim was made in.
        """
        label = domain or "its own domain"
        if not inspection.found_in_environment:
            return CounterexampleSearch(label, False, False, "", "Not checked: declaration not found.")
        if inspection.existential_vars:
            return CounterexampleSearch(
                label, False, False, "", "Not checked: existential conclusion."
            )
        override = DOMAIN_TO_CARRIER.get(domain) if domain else None
        encoder = Z3Encoder(inspection.universal_vars, carrier_override=override)
        try:
            # Every hypothesis must be encoded, or a "counterexample" could break one.
            hypotheses = [encoder.prop(hyp.term) for hyp in inspection.hypotheses]
            goal = encoder.prop(inspection.conclusion_term)
        except Untranslatable as exc:
            return CounterexampleSearch(label, False, False, "", f"Not checked: {exc}.")

        solver = self._solver()
        solver.add(*encoder.domain_constraints, *hypotheses, Not(goal))
        result = solver.check()
        if result == sat:
            witness = self._witness(solver)
            return CounterexampleSearch(
                label, True, True, witness, f"Counterexample over {label}: {witness}."
            )
        if result == unsat:
            return CounterexampleSearch(
                label, True, False, "",
                f"No counterexample over {label}: Z3 proves hypotheses ⇒ conclusion valid (UNSAT).",
            )
        return CounterexampleSearch(
            label, False, False, "", f"Inconclusive over {label}: {solver.reason_unknown()}."
        )
