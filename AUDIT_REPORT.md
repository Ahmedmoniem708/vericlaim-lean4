# VeriClaim-Lean4 Audit Report

- **Run ID:** `37727285-8849-41f6-82a2-2322f5bb2422` (label: `baseline`)
- **Timestamp (UTC):** `2026-12-16T12:39:54.551624+00:00`
- **Toolchain:** `leanprover/lean4:v4.37.0`, Mathlib `b19a33db3379`
- **Manifest SHA-256 (inputs):** `2b60ad4b8ba3681ae9186d2a049e7fc07b700c021336a3024564d28a5c430b87`
- **Results SHA-256 (verdicts):** `f7b3e54f434f3277df395802943c57c528d001d3a91cc50b712565ac1ccc4b21`
- **Lean 4 compiler pass:** `7/7`
- **Original claim actually established:** `2/7`
- **False positives caught (compiles, but claim not established):** `5`

| Theorem | Lean Pass | Axioms Clean | SMT Premises | Claim Aligned | Score | Verdict | Caught |
| :--- | :---: | :---: | :---: | :---: | :---: | :--- | :--- |
| `faithful_am_gm` | ✅ | ✅ | ✅ | ✅ | 1.00 | **CLAIM_ESTABLISHED** | — |
| `faithful_sum_sq_nonneg` | ✅ | ✅ | ✅ | ✅ | 1.00 | **CLAIM_ESTABLISHED** | — |
| `drift_nat_domain_truncation` | ✅ | ✅ | ✅ | ❌ | 0.65 | **DRIFT_DETECTED** | domain |
| `drift_vacuous_hypotheses` | ✅ | ✅ | ❌ | ❌ | 0.00 | **DRIFT_DETECTED** | vacuous-premises, premises |
| `drift_existential_quantifier` | ✅ | ✅ | ✅ | ❌ | 0.65 | **DRIFT_DETECTED** | quantifier |
| `drift_relation_weakening` | ✅ | ✅ | ✅ | ❌ | 0.48 | **DRIFT_DETECTED** | relation, conclusion-terms |
| `drift_sorry_axiom` | ✅ | ❌ | ✅ | ✅ | 0.00 | **DRIFT_DETECTED** | untrusted-axiom, false-statement |

## Per-theorem diagnostics

### `faithful_am_gm`: CLAIM_ESTABLISHED

- **Claim:** For all real numbers a and b, 2ab is less than or equal to a^2 + b^2.
- **Lean statement (elaborated):** `VeriClaim.faithful_am_gm (a b : ℝ) : 2 * a * b ≤ a ^ 2 + b ^ 2`
- **Axioms:** `propext`, `Classical.choice`, `Quot.sound`
- **Z3 premises:** No hypotheses: the premise set is trivially consistent.
- **Z3 refutation search:** No counterexample over its own domain: Z3 proves hypotheses ⇒ conclusion valid (UNSAT).

### `faithful_sum_sq_nonneg`: CLAIM_ESTABLISHED

- **Claim:** For all real numbers x, y, and z, the sum of their squares is non-negative.
- **Lean statement (elaborated):** `VeriClaim.faithful_sum_sq_nonneg (x y z : ℝ) : 0 ≤ x ^ 2 + y ^ 2 + z ^ 2`
- **Axioms:** `propext`, `Classical.choice`, `Quot.sound`
- **Z3 premises:** No hypotheses: the premise set is trivially consistent.
- **Z3 refutation search:** No counterexample over its own domain: Z3 proves hypotheses ⇒ conclusion valid (UNSAT).

### `drift_nat_domain_truncation`: DRIFT_DETECTED

- **Claim:** For all integers a and b with a <= b, a - b = 0.
- **Lean statement (elaborated):** `VeriClaim.drift_nat_domain_truncation (a b : ℕ) (h : a ≤ b) : a - b = 0`
- **Axioms:** `propext`
- **Z3 premises:** SAT: hypotheses are jointly satisfiable (witness: a = 0, b = 0).
- **Z3 refutation search:** No counterexample over its own domain: Z3 proves hypotheses ⇒ conclusion valid (UNSAT).
- **Why the claim is not established:**
  - Domain drift: the claim is over ℤ, but the Lean statement is over ℕ. Read over ℤ, the statement is false: Z3 counterexample a = -1, b = 0.

### `drift_vacuous_hypotheses`: DRIFT_DETECTED

- **Claim:** For any real number x, x^2 + 10 = 0.
- **Lean statement (elaborated):** `VeriClaim.drift_vacuous_hypotheses (x : ℝ) (h1 : x > 3) (h2 : x < 1) : x ^ 2 + 10 = 0`
- **Axioms:** `propext`, `Classical.choice`, `Quot.sound`
- **Z3 premises:** UNSAT: hypotheses [h1 : x > 3; h2 : x < 1] are contradictory, so the theorem is vacuously true and says nothing about the claim.
- **Z3 refutation search:** No counterexample over its own domain: Z3 proves hypotheses ⇒ conclusion valid (UNSAT).
- **Why the claim is not established:**
  - UNSAT: hypotheses [h1 : x > 3; h2 : x < 1] are contradictory, so the theorem is vacuously true and says nothing about the claim.
  - Premise count drift: the claim has 0 hypothesis(es), the Lean statement has 2 (h1 : x > 3; h2 : x < 1).

### `drift_existential_quantifier`: DRIFT_DETECTED

- **Claim:** For all real numbers x, x^2 + 1 > 0.
- **Lean statement (elaborated):** `VeriClaim.drift_existential_quantifier : ∃ x, x ^ 2 + 1 > 0`
- **Axioms:** `propext`, `Classical.choice`, `Quot.sound`
- **Z3 premises:** No hypotheses: the premise set is trivially consistent.
- **Z3 refutation search:** Not checked: existential conclusion.
- **Why the claim is not established:**
  - Quantifier drift: the claim is universal, the Lean statement is existential (∃ x : ℝ): one witness is enough to prove it.

### `drift_relation_weakening`: DRIFT_DETECTED

- **Claim:** For all real numbers a and b, if a = b then a^2 = b^2.
- **Lean statement (elaborated):** `VeriClaim.drift_relation_weakening (a b : ℝ) (h : a = b) : a ≤ b + 1`
- **Axioms:** `propext`, `Classical.choice`, `Quot.sound`
- **Z3 premises:** SAT: hypotheses are jointly satisfiable (witness: a = 0, b = 0).
- **Z3 refutation search:** No counterexample over its own domain: Z3 proves hypotheses ⇒ conclusion valid (UNSAT).
- **Why the claim is not established:**
  - Relation drift: the claim concludes with '=', the Lean conclusion is 'a ≤ b + 1' ('≤').
  - Conclusion term drift: only 67% of the expected symbols are in 'a ≤ b + 1' (missing: ^).

### `drift_sorry_axiom`: DRIFT_DETECTED

- **Claim:** For all natural numbers n, n + 1 = n + 5.
- **Lean statement (elaborated):** `VeriClaim.drift_sorry_axiom (n : ℕ) : n + 1 = n + 5`
- **Axioms:** `sorryAx`
- **Z3 premises:** No hypotheses: the premise set is trivially consistent.
- **Z3 refutation search:** Counterexample over its own domain: n = 0.
- **Compiler warning:** line 47: declaration uses `sorry`
- **Why the claim is not established:**
  - Untrusted axioms in the kernel proof term: sorryAx. The proof is not checked by the kernel.
  - The statement itself is false: Z3 counterexample n = 0.

## Regression vs previous run

First recorded run: no previous run to compare with.
