import Mathlib

/-!
# The pointwise inequality behind Granville--Soundararajan Lemma 3.1
-/

namespace ErdosDiscrepancy.Impl.BorweinChoiCoons

/-- For `‖a‖, ‖b‖ ≤ 1`: `1 - Re (a b̄) ≤ 2 (1 - Re a) + 2 (1 - Re b)`. -/
theorem re_mul_conj_le {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    1 - (a * starRingEnd ℂ b).re ≤ 2 * (1 - a.re) + 2 * (1 - b.re) := by
  have key : ∀ z : ℂ, ‖z‖ ≤ 1 → z.re * z.re + z.im * z.im ≤ 1 := by
    intro z hz
    rw [← Complex.normSq_apply, Complex.normSq_eq_abs, ← Complex.norm_eq_abs]
    exact pow_le_one₀ (norm_nonneg _) hz
  have h1 := key a ha
  have h2 := key b hb
  have e : (a * starRingEnd ℂ b).re = a.re * b.re + a.im * b.im := by
    simp [Complex.mul_re]
  rw [e]
  nlinarith [sq_nonneg (a.re + b.re - 2), sq_nonneg (a.im + b.im)]

end ErdosDiscrepancy.Impl.BorweinChoiCoons
