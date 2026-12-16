from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any


@dataclass(frozen=True)
class ClaimSpec:
    """Ground-truth description of the natural-language claim a theorem must establish."""

    theorem_name: str
    natural_language_claim: str
    expected_domain: str
    expected_quantifier: str
    expected_conclusion_op: str
    expected_conclusion_tokens: list[str]
    expected_premise_count: int


@dataclass
class Binder:
    """A binder of the elaborated statement, as reported by the Lean probe."""

    name: str
    type: str
    type_const: str = ""
    term: dict[str, Any] | None = None  # hypotheses only: encoded proposition

    @classmethod
    def from_json(cls, raw: dict[str, Any]) -> Binder:
        return cls(
            name=raw.get("name", ""),
            type=raw.get("type", ""),
            type_const=raw.get("type_const", ""),
            term=raw.get("term"),
        )


@dataclass
class LeanInspection:
    """What Lean itself says about one declaration (Layer 1)."""

    theorem_name: str
    compiled_without_errors: bool
    found_in_environment: bool
    elaborated_signature: str
    elaborated_type: str
    axioms: list[str]
    untrusted_axioms: list[str]
    compiler_warnings: list[str]
    compiler_errors: list[str]
    universal_vars: list[Binder] = field(default_factory=list)
    hypotheses: list[Binder] = field(default_factory=list)
    existential_vars: list[Binder] = field(default_factory=list)
    conclusion: str = ""
    conclusion_term: dict[str, Any] | None = None


@dataclass
class SmtPremiseCheck:
    """Z3 verdict on whether the hypotheses can all hold at once (Layer 2)."""

    checked: bool
    satisfiable: bool
    extracted_constraints: list[str]
    status_detail: str
    witness: str = ""
    unencoded_constraints: list[str] = field(default_factory=list)


@dataclass
class CounterexampleSearch:
    """Z3 search for an assignment satisfying the hypotheses but violating the conclusion."""

    domain: str
    checked: bool
    refuted: bool
    witness: str
    detail: str


@dataclass
class TheoremAuditReport:
    theorem_name: str
    natural_language_claim: str
    lean_compiler_passed: bool
    kernel_axioms_clean: bool
    premises_consistent: bool
    structural_claim_aligned: bool
    claim_faithfulness_score: float
    verdict: str
    failure_reasons: list[str] = field(default_factory=list)
    drift_categories: list[str] = field(default_factory=list)
    axioms_used: list[str] = field(default_factory=list)
    elaborated_signature: str = ""
    smt_premise_detail: str = ""
    smt_refutation_detail: str = ""
    compiler_warnings: list[str] = field(default_factory=list)


@dataclass
class SuiteSummary:
    run_id: str
    label: str
    timestamp_utc: str
    manifest_sha256: str
    results_sha256: str
    lean_toolchain: str
    mathlib_rev: str
    total_theorems: int
    lean_compiler_pass_count: int
    true_claim_established_count: int
    false_positive_drift_count: int
    reports: list[TheoremAuditReport]
    previous_run_id: str = ""
    verdict_changes: list[str] = field(default_factory=list)
