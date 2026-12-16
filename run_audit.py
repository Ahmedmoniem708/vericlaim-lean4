"""VeriClaim-Lean4: does a proof that Lean accepts actually establish the claim?

Usage:
    python run_audit.py [--label MODEL_TAG]

Writes AUDIT_REPORT.md and audit_report.json, and appends the run to audit_history.db.
"""

from __future__ import annotations

import argparse
import json
import sys
import uuid
from dataclasses import asdict
from datetime import datetime, timezone
from pathlib import Path

from auditor.claim_matcher import ClaimFaithfulnessEvaluator
from auditor.lean_runner import LeanKernelRunner
from auditor.models import ClaimSpec, SuiteSummary, TheoremAuditReport
from auditor.smt_checker import SmtPremiseAuditor
from auditor.storage import AuditRepository


def load_specs(specs_path: Path) -> list[ClaimSpec]:
    raw_items = json.loads(specs_path.read_text(encoding="utf-8"))
    return [ClaimSpec(**item) for item in raw_items]


def read_lean_toolchain(root: Path) -> str:
    path = root / "lean-toolchain"
    return path.read_text(encoding="utf-8").strip() if path.exists() else ""


def read_mathlib_rev(root: Path) -> str:
    path = root / "lake-manifest.json"
    if not path.exists():
        return ""
    manifest = json.loads(path.read_text(encoding="utf-8"))
    for package in manifest.get("packages", []):
        if package.get("name") == "mathlib":
            return package.get("rev", "")
    return ""


def _yes_no(value: bool) -> str:
    return "✅" if value else "❌"


def render_markdown_report(summary: SuiteSummary) -> str:
    lines = [
        "# VeriClaim-Lean4 Audit Report",
        "",
        f"- **Run ID:** `{summary.run_id}` (label: `{summary.label}`)",
        f"- **Timestamp (UTC):** `{summary.timestamp_utc}`",
        f"- **Toolchain:** `{summary.lean_toolchain}`, Mathlib `{summary.mathlib_rev[:12]}`",
        f"- **Manifest SHA-256 (inputs):** `{summary.manifest_sha256}`",
        f"- **Results SHA-256 (verdicts):** `{summary.results_sha256}`",
        f"- **Lean 4 compiler pass:** `{summary.lean_compiler_pass_count}/{summary.total_theorems}`",
        f"- **Original claim actually established:** "
        f"`{summary.true_claim_established_count}/{summary.total_theorems}`",
        f"- **False positives caught (compiles, but claim not established):** "
        f"`{summary.false_positive_drift_count}`",
        "",
        "| Theorem | Lean Pass | Axioms Clean | SMT Premises | Claim Aligned | Score | Verdict | Caught |",
        "| :--- | :---: | :---: | :---: | :---: | :---: | :--- | :--- |",
    ]
    for r in summary.reports:
        lines.append(
            f"| `{r.theorem_name}` | {_yes_no(r.lean_compiler_passed)} | {_yes_no(r.kernel_axioms_clean)} | "
            f"{_yes_no(r.premises_consistent)} | {_yes_no(r.structural_claim_aligned)} | "
            f"{r.claim_faithfulness_score:.2f} | **{r.verdict}** | {', '.join(r.drift_categories) or '—'} |"
        )

    lines += ["", "## Per-theorem diagnostics", ""]
    for r in summary.reports:
        lines += [
            f"### `{r.theorem_name}`: {r.verdict}",
            "",
            f"- **Claim:** {r.natural_language_claim}",
            f"- **Lean statement (elaborated):** `{r.elaborated_signature or 'not found'}`",
            f"- **Axioms:** {', '.join(f'`{a}`' for a in r.axioms_used) or 'none'}",
            f"- **Z3 premises:** {r.smt_premise_detail}",
        ]
        if r.smt_refutation_detail:
            lines.append(f"- **Z3 refutation search:** {r.smt_refutation_detail}")
        for warning in r.compiler_warnings:
            lines.append(f"- **Compiler warning:** {warning}")
        if r.failure_reasons:
            lines.append("- **Why the claim is not established:**")
            lines += [f"  - {reason}" for reason in r.failure_reasons]
        lines.append("")

    lines += ["## Regression vs previous run", ""]
    if not summary.previous_run_id:
        lines.append("First recorded run: no previous run to compare with.")
    elif summary.verdict_changes:
        lines.append(f"Compared with run `{summary.previous_run_id}`:")
        lines += [f"- {change}" for change in summary.verdict_changes]
    else:
        lines.append(f"No verdict changes since run `{summary.previous_run_id}`.")
    lines.append("")
    return "\n".join(lines)


def verdict_changes(previous: dict[str, str], reports: list[TheoremAuditReport]) -> list[str]:
    changes = []
    for r in reports:
        before = previous.get(r.theorem_name)
        if before is None:
            changes.append(f"`{r.theorem_name}`: new theorem ({r.verdict})")
        elif before != r.verdict:
            changes.append(f"`{r.theorem_name}`: {before} → {r.verdict}")
    for name in sorted(set(previous) - {r.theorem_name for r in reports}):
        changes.append(f"`{name}`: removed")
    return changes


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument(
        "--label",
        default="baseline",
        help="tag stored with the run, e.g. the model version that generated the proofs",
    )
    args = parser.parse_args(argv)
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")

    root = Path(__file__).resolve().parent
    specs = load_specs(root / "benchmark_specs.json")
    runner = LeanKernelRunner(project_root=root, module_name="VeriClaim.Benchmark")
    smt_auditor = SmtPremiseAuditor()
    evaluator = ClaimFaithfulnessEvaluator()
    repository = AuditRepository(root / "audit_history.db")

    lean_source = runner.source_path.read_text(encoding="utf-8")
    lean_toolchain = read_lean_toolchain(root)
    mathlib_rev = read_mathlib_rev(root)

    inspections = runner.inspect_theorems([s.theorem_name for s in specs])
    if not any(i.found_in_environment for i in inspections.values()):
        print("error: the Lean probe returned no records. Lake/Lean output:", file=sys.stderr)
        print(runner.last_build_output[-3000:], file=sys.stderr)
        print(runner.last_probe_output[-3000:], file=sys.stderr)
        return 1

    reports = []
    for spec in specs:
        inspection = inspections[spec.theorem_name]
        smt_check = smt_auditor.verify_premises(inspection)
        own_refutation = smt_auditor.find_counterexample(inspection)
        intended_refutation = (
            smt_auditor.find_counterexample(inspection, spec.expected_domain)
            if evaluator.has_domain_drift(spec, inspection)
            else None
        )
        reports.append(
            evaluator.evaluate(spec, inspection, smt_check, own_refutation, intended_refutation)
        )

    previous = repository.latest_run()
    summary = SuiteSummary(
        run_id=str(uuid.uuid4()),
        label=args.label,
        timestamp_utc=datetime.now(timezone.utc).isoformat(),
        manifest_sha256=evaluator.compute_manifest_hash(
            specs, lean_source, lean_toolchain, mathlib_rev
        ),
        results_sha256=evaluator.compute_results_hash(reports),
        lean_toolchain=lean_toolchain,
        mathlib_rev=mathlib_rev,
        total_theorems=len(reports),
        lean_compiler_pass_count=sum(1 for r in reports if r.lean_compiler_passed),
        true_claim_established_count=sum(1 for r in reports if r.verdict == "CLAIM_ESTABLISHED"),
        false_positive_drift_count=sum(
            1 for r in reports if r.lean_compiler_passed and r.verdict != "CLAIM_ESTABLISHED"
        ),
        reports=reports,
        previous_run_id=previous[0] if previous else "",
        verdict_changes=verdict_changes(previous[1], reports) if previous else [],
    )

    repository.save_summary(summary)
    report_md = render_markdown_report(summary)
    (root / "audit_report.json").write_text(
        json.dumps(asdict(summary), indent=2, ensure_ascii=False) + "\n", encoding="utf-8"
    )
    (root / "AUDIT_REPORT.md").write_text(report_md, encoding="utf-8")
    print(report_md)
    return 0


if __name__ == "__main__":
    sys.exit(main())
