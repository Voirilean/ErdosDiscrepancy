import Mathlib

/-!
# Removing near-constant weights from a sum of unimodular numbers

Used for the passage from (4.4) to (4.6) in §4 of Tao, "The Erdős discrepancy problem".
-/

namespace ErdosDiscrepancy.Impl.BorweinChoiCoons

/-- A sum of unimodular numbers weighted by numbers close to `c` controls the plain sum. -/
theorem norm_sq_mul_le_of_weighted (s : Finset ℕ) (z w : ℕ → ℂ) (c : ℂ) (E : ℝ)
    (hz : ∀ m ∈ s, ‖z m‖ = 1) (hw : ∀ m ∈ s, ‖w m - c‖ ≤ E) :
    ‖c‖ ^ 2 * ‖∑ m ∈ s, z m‖ ^ 2 ≤
      2 * ‖∑ m ∈ s, z m * w m‖ ^ 2 + 2 * ((s.card : ℝ) * E) ^ 2 := by
  have herr : ‖∑ m ∈ s, z m * (w m - c)‖ ≤ (s.card : ℝ) * E := by
    refine (norm_sum_le _ _).trans ?_
    have h : ∀ m ∈ s, ‖z m * (w m - c)‖ ≤ E := by
      intro m hm
      rw [norm_mul, hz m hm, one_mul]
      exact hw m hm
    refine (Finset.sum_le_sum h).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  have heq : c * ∑ m ∈ s, z m = (∑ m ∈ s, z m * w m) - ∑ m ∈ s, z m * (w m - c) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ => by ring
  have hnorm : ‖c‖ * ‖∑ m ∈ s, z m‖ ≤ ‖∑ m ∈ s, z m * w m‖ + (s.card : ℝ) * E := by
    rw [← norm_mul, heq]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl herr)
  have h0 : 0 ≤ ‖c‖ * ‖∑ m ∈ s, z m‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hsq := pow_le_pow_left₀ h0 hnorm 2
  rw [mul_pow] at hsq
  nlinarith [sq_nonneg (‖∑ m ∈ s, z m * w m‖ - (s.card : ℝ) * E)]

end ErdosDiscrepancy.Impl.BorweinChoiCoons
