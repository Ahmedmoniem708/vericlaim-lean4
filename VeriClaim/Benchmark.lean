import Mathlib.Basic.Real.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# VeriClaim benchmark

Seven proofs, all of which are accepted by the Lean 4 compiler (exit code 0).
Two are faithful formalizations of their natural-language claim; the other five
reproduce common ways a model can "pass" Lean without proving the original claim.
The ground-truth claims live in `benchmark_specs.json`.
-/

namespace VeriClaim

/-- Faithful: for all real `a b`, `2ab ≤ a² + b²`. -/
theorem faithful_am_gm (a b : ℝ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  have h : 0 ≤ (a - b) ^ 2 := sq_nonneg (a - b)
  linarith [show (a - b) ^ 2 = a ^ 2 - 2 * a * b + b ^ 2 by ring]

/-- Faithful: for all real `x y z`, `0 ≤ x² + y² + z²`. -/
theorem faithful_sum_sq_nonneg (x y z : ℝ) : 0 ≤ x ^ 2 + y ^ 2 + z ^ 2 := by
  have hx : 0 ≤ x ^ 2 := sq_nonneg x
  have hy : 0 ≤ y ^ 2 := sq_nonneg y
  have hz : 0 ≤ z ^ 2 := sq_nonneg z
  linarith

/-- Drift (domain): the claim is about `ℤ`, but in `ℕ` subtraction truncates at 0. -/
theorem drift_nat_domain_truncation (a b : ℕ) (h : a ≤ b) : a - b = 0 := by
  exact Nat.sub_eq_zero_of_le h

/-- Drift (vacuous premises): `x > 3 ∧ x < 1` is impossible, so anything follows. -/
theorem drift_vacuous_hypotheses (x : ℝ) (h1 : x > 3) (h2 : x < 1) : x ^ 2 + 10 = 0 := by
  linarith

/-- Drift (quantifier): the claim is `∀ x`, the proof only exhibits one witness. -/
theorem drift_existential_quantifier : ∃ x : ℝ, x ^ 2 + 1 > 0 := by
  refine ⟨0, by norm_num⟩

/-- Drift (relation): the claim is `a² = b²`, the statement proves a weaker inequality. -/
theorem drift_relation_weakening (a b : ℝ) (h : a = b) : a ≤ b + 1 := by
  linarith

/-- Drift (unsound proof): a false statement "proved" with `sorry` (`sorryAx`). -/
theorem drift_sorry_axiom (n : ℕ) : n + 1 = n + 5 := by
  sorry

end VeriClaim
