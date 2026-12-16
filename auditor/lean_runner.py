"""Layer 1: Lean 4 kernel and axiom probe.

Builds the benchmark with `lake`, then runs a throwaway Lean file that calls
`#vericlaim_probe` (see `VeriClaim/Probe.lean`) on every theorem. The probe reads the
statement from the Lean environment, so the auditor sees exactly what the kernel
checked rather than the source text.
"""

from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from auditor.models import Binder, LeanInspection

# The three axioms every classical Mathlib proof may use. Anything else
# (sorryAx, Lean.ofReduceBool from native_decide, user `axiom`s) is untrusted.
STANDARD_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
PROBE_MARKER = "VERICLAIM_JSON "


@dataclass(frozen=True)
class Diagnostic:
    severity: str
    line: int
    column: int
    message: str


def find_lake() -> str:
    """Locate `lake`, also when elan was installed after this shell started."""
    found = shutil.which("lake")
    if found:
        return found
    elan_home = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan"))
    for candidate in (elan_home / "bin" / "lake.exe", elan_home / "bin" / "lake"):
        if candidate.exists():
            return str(candidate)
    raise FileNotFoundError(
        "Could not find `lake`. Install Lean with elan: https://lean-lang.org/install"
    )


def _run(command: list[str], cwd: Path) -> subprocess.CompletedProcess[str]:
    # Lean and Lake print UTF-8 (ℝ, ≤, ∀ ...): never decode with the Windows code page.
    return subprocess.run(
        command,
        cwd=cwd,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        check=False,
    )


class LeanKernelRunner:
    def __init__(
        self,
        project_root: Path,
        module_name: str = "VeriClaim.Benchmark",
        probe_module: str = "VeriClaim.Probe",
        namespace: str = "VeriClaim",
    ) -> None:
        self.project_root = project_root
        self.module_name = module_name
        self.probe_module = probe_module
        self.namespace = namespace
        self.lake = find_lake()
        self.last_build_output = ""
        self.last_probe_output = ""

    @property
    def source_path(self) -> Path:
        return self.project_root.joinpath(*self.module_name.split(".")).with_suffix(".lean")

    def build_module(self) -> tuple[bool, str]:
        result = _run(
            [self.lake, "build", self.probe_module, self.module_name], self.project_root
        )
        output = f"{result.stdout}\n{result.stderr}".strip()
        return result.returncode == 0, output

    def probe(self, theorem_names: list[str]) -> tuple[dict[str, dict[str, Any]], str]:
        lines = [f"import {self.module_name}", f"import {self.probe_module}", ""]
        lines += [f"#vericlaim_probe {self.namespace}.{name}" for name in theorem_names]
        probe_path = self.project_root / ".lake" / "vericlaim_probe.lean"
        probe_path.parent.mkdir(exist_ok=True)
        probe_path.write_text("\n".join(lines) + "\n", encoding="utf-8")
        try:
            result = _run([self.lake, "env", "lean", str(probe_path)], self.project_root)
        finally:
            probe_path.unlink(missing_ok=True)

        output = f"{result.stdout}\n{result.stderr}"
        prefix = f"{self.namespace}."
        records: dict[str, dict[str, Any]] = {}
        for line in output.splitlines():
            _, marker, payload = line.partition(PROBE_MARKER)
            if not marker:
                continue
            record = json.loads(payload)
            records[record["theorem"].removeprefix(prefix)] = record
        return records, output

    def inspect_theorems(self, theorem_names: list[str]) -> dict[str, LeanInspection]:
        module_compiled, build_output = self.build_module()
        records, probe_output = self.probe(theorem_names)
        self.last_build_output = build_output
        self.last_probe_output = probe_output
        diagnostics = self._parse_diagnostics(build_output)

        inspections: dict[str, LeanInspection] = {}
        for name in theorem_names:
            record = records.get(name, {})
            found = bool(record.get("found"))
            start = int(record.get("decl_line_start", 0))
            end = int(record.get("decl_line_end", 0))
            own = [d for d in diagnostics if found and start <= d.line <= end]
            errors = [f"line {d.line}: {d.message}" for d in own if d.severity == "error"]
            warnings = [f"line {d.line}: {d.message}" for d in own if d.severity == "warning"]
            axioms = list(record.get("axioms", []))
            conclusion = record.get("conclusion", {})
            inspections[name] = LeanInspection(
                theorem_name=name,
                compiled_without_errors=module_compiled and found and not errors,
                found_in_environment=found,
                elaborated_signature=record.get("signature", ""),
                elaborated_type=record.get("type", ""),
                axioms=axioms,
                untrusted_axioms=[ax for ax in axioms if ax not in STANDARD_AXIOMS],
                compiler_warnings=warnings,
                compiler_errors=errors,
                universal_vars=[Binder.from_json(b) for b in record.get("universal_vars", [])],
                hypotheses=[Binder.from_json(b) for b in record.get("hypotheses", [])],
                existential_vars=[Binder.from_json(b) for b in record.get("existential_vars", [])],
                conclusion=conclusion.get("pp", ""),
                conclusion_term=conclusion.get("term"),
            )
        return inspections

    def _parse_diagnostics(self, build_output: str) -> list[Diagnostic]:
        """Parse `file.lean:LINE:COL: message` diagnostics for the benchmark file.

        Lake prints `warning: path:L:C: msg`, Lean prints `path:L:C: warning: msg`;
        both orders are accepted.
        """
        file_name = re.escape(self.source_path.name)
        pattern = re.compile(
            rf"{file_name}:(\d+):(\d+):\s*(?:(warning|error|info):\s*)?(.*)", re.IGNORECASE
        )
        diagnostics: list[Diagnostic] = []
        for raw_line in build_output.splitlines():
            match = pattern.search(raw_line)
            if not match:
                continue
            severity = (match.group(3) or "").lower()
            if not severity:
                before = raw_line[: match.start()].lower()
                severity = "error" if "error" in before else "warning" if "warning" in before else "info"
            diagnostics.append(
                Diagnostic(severity, int(match.group(1)), int(match.group(2)), match.group(4).strip())
            )
        return diagnostics
