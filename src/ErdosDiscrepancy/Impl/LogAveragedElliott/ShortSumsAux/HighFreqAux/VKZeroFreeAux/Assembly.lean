import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ZeroFreeFromGrowth
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.LogDerivBound
import Mathlib

noncomputable section

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-- Combined Vinogradov–Korobov zero-free region and polylogarithmic bound for `ζ'/ζ`. -/
def VKZeroFreeAuxStatement : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ k : ℕ,
    ∀ s : ℂ, 10 ≤ |s.im| →
      1 - c / ((Real.log |s.im|) ^ ((2 : ℝ) / 3) *
          (Real.log (Real.log |s.im|)) ^ ((1 : ℝ) / 3)) ≤ s.re →
      s.re ≤ 3 →
        riemannZeta s ≠ 0 ∧
          ‖deriv riemannZeta s / riemannZeta s‖ ≤ C * (Real.log (|s.im| + 2)) ^ k

/-- Assembly of the Vinogradov–Korobov zero-free region (`vk_zero_free_region`) and
the logarithmic-derivative bound (`vk_log_deriv_bound`). -/
theorem vk_zero_free_aux : VKZeroFreeAuxStatement := by
  obtain ⟨c₃, hc₃, hzf⟩ := vk_zero_free_region
  obtain ⟨c₄, C₄, hc₄, hC₄, k₄, hld⟩ := vk_log_deriv_bound
  refine ⟨min c₃ c₄, C₄, lt_min hc₃ hc₄, hC₄, k₄, fun s ht hlo hhi => ?_⟩
  have ht_pos : 0 < |s.im| := by linarith
  have hlog_gt1 : 1 < Real.log |s.im| := by
    have he : Real.exp 1 < |s.im| := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log |s.im| := Real.log_lt_log (Real.exp_pos 1) he
  have hloglog_pos : 0 < Real.log (Real.log |s.im|) := Real.log_pos hlog_gt1
  set Δ : ℝ := (Real.log |s.im|) ^ ((2 : ℝ) / 3) * (Real.log (Real.log |s.im|)) ^ ((1 : ℝ) / 3)
  have hΔ_pos : 0 < Δ :=
    mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos hloglog_pos _)
  have hlo3 : 1 - c₃ / Δ ≤ s.re := by
    have hdiv : min c₃ c₄ / Δ ≤ c₃ / Δ := div_le_div_of_nonneg_right (min_le_left _ _) hΔ_pos.le
    linarith
  have hlo4 : 1 - c₄ / Δ ≤ s.re := by
    have hdiv : min c₃ c₄ / Δ ≤ c₄ / Δ := div_le_div_of_nonneg_right (min_le_right _ _) hΔ_pos.le
    linarith
  exact ⟨hzf s ht hlo3 hhi, hld s ht hlo4 hhi⟩

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
