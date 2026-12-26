import ErdosDiscrepancy.Specs.Statements

/-!
# Corollary 1.2 (`\ref{edp}`) from the Hilbert-space discrepancy theorem

This module implements the elementary specialization of Tao's Theorem 1.1
(`\ref{hilbert}`) to the real Hilbert space `H = ℝ`, obtaining Corollary 1.2
(`\ref{edp}`) for sequences `f : ℕ → ℤ` taking values in `{-1, +1}` on `n ≥ 1`.

Given such an `f`, set `F n := (f n : ℝ)`. Then `‖F n‖ = 1` for `n ≥ 1`, and
for every homogeneous arithmetic progression `{d, 2d, ..., nd}` one has
`‖∑_{j ∈ Icc 1 n} F (j*d)‖ = |(∑_{j ∈ Icc 1 n} f (j*d) : ℤ)| = ((∑ ...).natAbs : ℝ)`.
Applying Theorem 1.1 over `ℝ` yields the required unboundedness of the integer
absolute values.
-/

namespace ErdosDiscrepancy.Impl.FourierReduction

open ErdosDiscrepancy.Specs.Statements
open scoped BigOperators

/-- Corollary 1.2 (`\ref{edp}`): the Hilbert-space discrepancy theorem over `H = ℝ`
implies the original `{-1, +1}` Erdős discrepancy statement. -/
theorem original_of_hilbert (h : HilbertDiscrepancyStatement.{0}) :
    OriginalDiscrepancyStatement := by
  intro f hf C
  let F : ℕ → ℝ := fun n => (f n : ℝ)
  have hF : ∀ n : ℕ, 1 ≤ n → ‖F n‖ = 1 := by
    intro n hn
    rcases hf n hn with h1 | h1
    · simp [F, h1]
    · simp [F, h1]
  obtain ⟨n, d, hn, hd, hbound⟩ := h ℝ ℝ F hF (C : ℝ)
  refine ⟨n, d, hn, hd, ?_⟩
  set S : ℤ := ∑ j ∈ Finset.Icc 1 n, f (j * d)
  have hsum : (∑ j ∈ Finset.Icc 1 n, F (j * d)) = (S : ℝ) := by
    simp [F, S]
  rw [hsum, Real.norm_eq_abs] at hbound
  rw [← Int.cast_abs, ← Int.cast_natAbs] at hbound
  exact Nat.cast_lt.mp hbound

end ErdosDiscrepancy.Impl.FourierReduction
