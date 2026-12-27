import Mathlib

noncomputable section
open scoped Classical BigOperators

namespace ErdosDiscrepancy.Impl.BorweinChoiCoons.PrimeSums.PerronTwist
namespace PerronTwistAux

/-- The unimodular twist `n^{-iτ}` has norm one for every positive integer `n`. -/
theorem cpow_twist_norm (n : ℕ) (hn : n ≠ 0) (τ : ℝ) :
    ‖(n : ℂ) ^ (-(τ : ℂ) * Complex.I)‖ = 1 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [← Complex.ofReal_natCast, Complex.norm_eq_abs, Complex.abs_cpow_eq_rpow_re_of_pos hnpos]
  have hre : (-(τ : ℂ) * Complex.I).re = 0 := by simp [Complex.mul_re]
  rw [hre, Real.rpow_zero]

end PerronTwistAux
end ErdosDiscrepancy.Impl.BorweinChoiCoons.PrimeSums.PerronTwist
