"""Layer 4: SQLite audit store for regression tracking across runs and model versions."""

from __future__ import annotations

import json
import sqlite3
from collections.abc import Iterator
from contextlib import contextmanager
from pathlib import Path

from auditor.models import SuiteSummary


class AuditRepository:
    def __init__(self, db_path: Path) -> None:
        self.db_path = db_path
        self._init_schema()

    @contextmanager
    def _connect(self) -> Iterator[sqlite3.Connection]:
        conn = sqlite3.connect(self.db_path)
        try:
            with conn:  # commits on success, rolls back on error
                yield conn
        finally:
            conn.close()

    def _init_schema(self) -> None:
        with self._connect() as conn:
            conn.execute(
                """
                CREATE TABLE IF NOT EXISTS audit_runs (
                    run_id TEXT PRIMARY KEY,
                    label TEXT NOT NULL,
                    timestamp_utc TEXT NOT NULL,
                    manifest_sha256 TEXT NOT NULL,
                    results_sha256 TEXT NOT NULL,
                    lean_toolchain TEXT NOT NULL,
                    mathlib_rev TEXT NOT NULL,
                    total_theorems INTEGER NOT NULL,
                    lean_compiler_pass_count INTEGER NOT NULL,
                    true_claim_established_count INTEGER NOT NULL,
                    false_positive_drift_count INTEGER NOT NULL
                )
                """
            )
            conn.execute(
                """
                CREATE TABLE IF NOT EXISTS theorem_audits (
                    id INTEGER PRIMARY KEY AUTOINCREMENT,
                    run_id TEXT NOT NULL,
                    theorem_name TEXT NOT NULL,
                    elaborated_signature TEXT NOT NULL,
                    lean_compiler_passed INTEGER NOT NULL,
                    kernel_axioms_clean INTEGER NOT NULL,
                    premises_consistent INTEGER NOT NULL,
                    structural_claim_aligned INTEGER NOT NULL,
                    claim_faithfulness_score REAL NOT NULL,
                    verdict TEXT NOT NULL,
                    drift_categories_json TEXT NOT NULL,
                    axioms_json TEXT NOT NULL,
                    failure_reasons_json TEXT NOT NULL,
                    FOREIGN KEY (run_id) REFERENCES audit_runs(run_id)
                )
                """
            )

    def latest_run(self) -> tuple[str, dict[str, str]] | None:
        """The most recent run's id and its verdict per theorem, if any."""
        with self._connect() as conn:
            row = conn.execute(
                "SELECT run_id FROM audit_runs ORDER BY timestamp_utc DESC, rowid DESC LIMIT 1"
            ).fetchone()
            if row is None:
                return None
            verdicts = dict(
                conn.execute(
                    "SELECT theorem_name, verdict FROM theorem_audits WHERE run_id = ?", (row[0],)
                ).fetchall()
            )
        return row[0], verdicts

    def save_summary(self, summary: SuiteSummary) -> None:
        with self._connect() as conn:
            conn.execute(
                """
                INSERT INTO audit_runs (
                    run_id, label, timestamp_utc, manifest_sha256, results_sha256,
                    lean_toolchain, mathlib_rev, total_theorems, lean_compiler_pass_count,
                    true_claim_established_count, false_positive_drift_count
                ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
                """,
                (
                    summary.run_id,
                    summary.label,
                    summary.timestamp_utc,
                    summary.manifest_sha256,
                    summary.results_sha256,
                    summary.lean_toolchain,
                    summary.mathlib_rev,
                    summary.total_theorems,
                    summary.lean_compiler_pass_count,
                    summary.true_claim_established_count,
                    summary.false_positive_drift_count,
                ),
            )
            conn.executemany(
                """
                INSERT INTO theorem_audits (
                    run_id, theorem_name, elaborated_signature, lean_compiler_passed,
                    kernel_axioms_clean, premises_consistent, structural_claim_aligned,
                    claim_faithfulness_score, verdict, drift_categories_json, axioms_json,
                    failure_reasons_json
                ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
                """,
                [
                    (
                        summary.run_id,
                        r.theorem_name,
                        r.elaborated_signature,
                        int(r.lean_compiler_passed),
                        int(r.kernel_axioms_clean),
                        int(r.premises_consistent),
                        int(r.structural_claim_aligned),
                        r.claim_faithfulness_score,
                        r.verdict,
                        json.dumps(r.drift_categories, ensure_ascii=False),
                        json.dumps(r.axioms_used, ensure_ascii=False),
                        json.dumps(r.failure_reasons, ensure_ascii=False),
                    )
                    for r in summary.reports
                ],
            )
