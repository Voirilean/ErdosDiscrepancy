import Mathlib
import ErdosDiscrepancy.Impl.BorweinChoiCoons.PrimeSums.VKDirichlet.ZeroFreeRegion
import ErdosDiscrepancy.Impl.BorweinChoiCoons.PrimeSums.VKDirichlet.LogDeriv

noncomputable section

open scoped BigOperators Classical

namespace ErdosDiscrepancy.Impl.BorweinChoiCoons.PrimeSums

/-- Vinogradov–Korobov zero-free region and logarithmic-derivative bound for the Dirichlet
L-functions modulo `r` (card `M04B1`). -/
theorem vk_dirichlet_zero_free (r : ℕ) [NeZero r] :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ k : ℕ,
      ∀ (ψ : DirichletCharacter ℂ r) (s : ℂ),
        10 ≤ |s.im| →
        1 - c / ((Real.log |s.im|) ^ ((2 : ℝ) / 3) *
            (Real.log (Real.log |s.im|)) ^ ((1 : ℝ) / 3)) ≤ s.re →
        s.re ≤ 3 →
          DirichletCharacter.LFunction ψ s ≠ 0 ∧
            ‖deriv (DirichletCharacter.LFunction ψ) s /
              DirichletCharacter.LFunction ψ s‖ ≤ C * (Real.log (|s.im| + 2)) ^ k := by
  obtain ⟨cD, hcD, hzf⟩ := vk_dirichlet_zero_free_region r
  obtain ⟨cE, C, hcE, hC, k, hld⟩ := vk_dirichlet_log_deriv r
  refine ⟨min cD cE, C, lt_min hcD hcE, hC, k, fun ψ s ht hre hre3 => ?_⟩
  have hlog : 1 < Real.log |s.im| := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    have h := Real.exp_one_lt_d9
    linarith
  have hΔ : 0 < (Real.log |s.im|) ^ ((2 : ℝ) / 3) *
      (Real.log (Real.log |s.im|)) ^ ((1 : ℝ) / 3) :=
    mul_pos (Real.rpow_pos_of_pos (by linarith) _)
      (Real.rpow_pos_of_pos (Real.log_pos hlog) _)
  have hweaken : ∀ c' : ℝ, min cD cE ≤ c' →
      1 - c' / ((Real.log |s.im|) ^ ((2 : ℝ) / 3) *
        (Real.log (Real.log |s.im|)) ^ ((1 : ℝ) / 3)) ≤ s.re := by
    intro c' hc'
    have h := div_le_div_of_nonneg_right hc' hΔ.le
    linarith
  exact ⟨hzf ψ s ht (hweaken cD (min_le_left _ _)) hre3,
    hld ψ s ht (hweaken cE (min_le_right _ _)) hre3⟩

end ErdosDiscrepancy.Impl.BorweinChoiCoons.PrimeSums
