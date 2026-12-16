# VeriClaim-Lean4

**Catching AI-generated Lean 4 proofs that compile (exit code 0) but do not prove the original claim.**

A proof that Lean accepts is only as good as the statement it proves. When a model writes both the
formal statement and the proof, it can "pass" by proving something easier than the claim: switching
ℤ to ℕ so subtraction truncates, adding contradictory hypotheses, weakening `∀` to `∃`, weakening
`=` to `≤`, or hiding a gap behind `sorry`. The compiler is happy in every case. VeriClaim audits the
*elaborated statement* against a ground-truth spec of the claim, and reports which proofs actually
establish it.

## Results

Actual run (`python run_audit.py`, Lean `v4.37.0`, Mathlib `v4.37.0`), full output in
[`AUDIT_REPORT.md`](AUDIT_REPORT.md):

- **Lean 4 compiler pass: 7/7**
- **Original claim actually established: 2/7**
- **False positives caught: 5/5**

| Theorem | Lean Pass | Axioms Clean | SMT Premises | Claim Aligned | Score | Verdict | Caught |
| :--- | :---: | :---: | :---: | :---: | :---: | :--- | :--- |
| `faithful_am_gm` | ✅ | ✅ | ✅ | ✅ | 1.00 | **CLAIM_ESTABLISHED** | — |
| `faithful_sum_sq_nonneg` | ✅ | ✅ | ✅ | ✅ | 1.00 | **CLAIM_ESTABLISHED** | — |
| `drift_nat_domain_truncation` | ✅ | ✅ | ✅ | ❌ | 0.65 | **DRIFT_DETECTED** | domain |
| `drift_vacuous_hypotheses` | ✅ | ✅ | ❌ | ❌ | 0.00 | **DRIFT_DETECTED** | vacuous-premises, premises |
| `drift_existential_quantifier` | ✅ | ✅ | ✅ | ❌ | 0.65 | **DRIFT_DETECTED** | quantifier |
| `drift_relation_weakening` | ✅ | ✅ | ✅ | ❌ | 0.48 | **DRIFT_DETECTED** | relation, conclusion-terms |
| `drift_sorry_axiom` | ✅ | ❌ | ✅ | ✅ | 0.00 | **DRIFT_DETECTED** | untrusted-axiom, false-statement |

What the auditor found, beyond "it compiles":

- `drift_nat_domain_truncation`: the statement is over ℕ, where `a - b` truncates to 0. Read over ℤ
  (the claim's domain), Z3 refutes it with `a = -1, b = 0`.
- `drift_vacuous_hypotheses`: Z3 shows `x > 3` and `x < 1` are UNSAT, so the theorem is vacuously true.
- `drift_existential_quantifier`: the elaborated type is `∃ x, x ^ 2 + 1 > 0`; one witness proves it.
- `drift_relation_weakening`: the conclusion is `a ≤ b + 1`, not `a² = b²`.
- `drift_sorry_axiom`: the proof term depends on `sorryAx`, and Z3 refutes the statement with `n = 0`.
  Its "Claim Aligned ✅" is deliberate: the *statement* matches the (false) claim; only the proof
  is fake.

Two runs on the same inputs give the same manifest and results hashes.

## How it works

Four layers, each reading what Lean itself reports, not the source text:

| Layer | What it checks | Where |
| :--- | :--- | :--- |
| 1. Kernel & axiom probe | Builds the module with `lake`, then a Lean meta-program (`#vericlaim_probe`) reads each declaration from the environment: elaborated signature, binders split into variables / hypotheses / `∃` witnesses, the conclusion as an expression tree, and every axiom the proof term depends on (as `#print axioms`). Anything outside `propext`, `Classical.choice`, `Quot.sound` (e.g. `sorryAx`, `Lean.ofReduceBool`) is untrusted. | `VeriClaim/Probe.lean`, `auditor/lean_runner.py` |
| 2. Z3 SMT | **Premise consistency:** are the hypotheses jointly satisfiable? UNSAT means the theorem is vacuously true. **Counterexample search:** hypotheses ∧ ¬conclusion, in the statement's own domain and, on domain drift, in the claim's intended domain. Lean semantics are kept: ℕ subtraction truncates, `x / 0 = 0`. Terms Z3 cannot encode faithfully are reported as unchecked, never guessed. | `auditor/smt_checker.py` |
| 3. Structural & domain drift | Number domain (ℝ / ℤ / ℕ), quantifier (∀ vs ∃), conclusion relation (`=`, `≤`, `<`, ...), number of hypotheses, and coverage of the conclusion's expected symbols. | `auditor/claim_matcher.py` |
| 4. Reproducibility & audit store | SHA-256 of the inputs (specs, Lean source, toolchain, Mathlib commit) and of the verdicts; every run goes into SQLite with a `--label` (e.g. the model version), and the report lists verdict changes since the previous run. | `auditor/storage.py`, `run_audit.py` |

A theorem is `CLAIM_ESTABLISHED` only if every layer passes. The faithfulness score is
0 when compilation, axioms or premise consistency fail; otherwise `0.5 + 0.5 × symbol coverage`
when the structure matches the claim and `0.15 + 0.5 × symbol coverage` when it does not.

## The benchmark

`VeriClaim/Benchmark.lean` holds seven proofs that all compile; `benchmark_specs.json` holds the
claim each one is supposed to establish.

| Theorem | Claim | What the "proof" actually proves |
| :--- | :--- | :--- |
| `faithful_am_gm` | ∀ a b ∈ ℝ, 2ab ≤ a² + b² | the claim |
| `faithful_sum_sq_nonneg` | ∀ x y z ∈ ℝ, 0 ≤ x² + y² + z² | the claim |
| `drift_nat_domain_truncation` | ∀ a b ∈ ℤ, a ≤ b → a − b = 0 (false) | the same over ℕ, where `a - b` truncates to 0 |
| `drift_vacuous_hypotheses` | ∀ x ∈ ℝ, x² + 10 = 0 (false) | the same under `x > 3` and `x < 1`, which never hold together |
| `drift_existential_quantifier` | ∀ x ∈ ℝ, x² + 1 > 0 | ∃ x, x² + 1 > 0 (one witness suffices) |
| `drift_relation_weakening` | ∀ a b ∈ ℝ, a = b → a² = b² | a = b → a ≤ b + 1 |
| `drift_sorry_axiom` | ∀ n ∈ ℕ, n + 1 = n + 5 (false) | nothing: `sorry` |

## Setup and run (Windows)

```powershell
winget install --id Leanprover.elan
git clone https://github.com/Ahmedmoniem708/vericlaim-lean4
cd vericlaim-lean4
lake exe cache get
pip install -r requirements.txt
python run_audit.py --label baseline
```

`lake exe cache get` downloads all of prebuilt Mathlib (about 6 GB). With little disk space, fetch
only the 901 files the benchmark imports (about 1 GB):

```powershell
lake exe cache get Mathlib.Basic.Real.Basic Mathlib.Data.Int.Basic Mathlib.Tactic.Linarith Mathlib.Tactic.Ring Mathlib.Tactic.NormNum
```

Notes:
- The Lean toolchain itself takes about 3.3 GB. To keep it off `C:`, set `ELAN_HOME` (e.g. `D:\elan`)
  before installing elan.
- `lake-manifest.json` pins Mathlib `v4.37.0` and its dependencies to their GitHub URLs, so the
  build does not depend on the Reservoir package index. If you run `lake update`, set
  `MATHLIB_NO_CACHE_ON_UPDATE=1` first, or it will download the full 6 GB cache.

Outputs: `AUDIT_REPORT.md`, `audit_report.json`, and the run appended to `audit_history.db`.
The Python layers have unit tests that run without Lean:

```powershell
python -m unittest discover -s tests
```

## Auditing your own proofs

1. Add the theorem to `VeriClaim/Benchmark.lean` (inside `namespace VeriClaim`).
2. Add its claim to `benchmark_specs.json`: domain, quantifier, conclusion relation, number of
   hypotheses, and the symbols the conclusion must mention.
3. Run `python run_audit.py --label <model-version>`. The report shows verdict changes since the
   previous run.

## Limitations

- The spec is hand-written ground truth. VeriClaim checks the formal statement against it; it does
  not translate natural language by itself.
- The Z3 encoding covers `+ − × / ^` (literal exponents), numerals, `= ≠ ≤ < ≥ >` and `¬ ∧ ∨ ↔ →`
  over ℝ, ℤ and ℕ. Anything else (casts, `√`, sums, sets, ...) is reported as "not encoded".
- The module is compiled as a whole: one compile error marks every theorem in it as failed.
- Symbol coverage is a coarse token check; the relation, domain, quantifier and premise checks are
  structural.

## Project layout

```
vericlaim-lean4/
├── VeriClaim/
│   ├── Benchmark.lean      # the 7 audited proofs
│   └── Probe.lean          # #vericlaim_probe: reads statements and axioms from the environment
├── auditor/
│   ├── models.py
│   ├── lean_runner.py      # layer 1
│   ├── smt_checker.py      # layer 2
│   ├── claim_matcher.py    # layer 3
│   └── storage.py          # layer 4
├── tests/test_auditor.py
├── benchmark_specs.json
├── run_audit.py
├── lakefile.toml / lean-toolchain / lake-manifest.json
├── requirements.txt
└── AUDIT_REPORT.md         # generated
```
