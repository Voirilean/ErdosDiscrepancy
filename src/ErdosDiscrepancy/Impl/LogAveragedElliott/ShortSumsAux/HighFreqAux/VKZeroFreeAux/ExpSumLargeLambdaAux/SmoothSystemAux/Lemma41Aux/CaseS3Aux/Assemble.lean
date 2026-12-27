import Mathlib

noncomputable section

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-- Algebraic constant bound `2^(4/η) · (e t²)^(2/η) ≤ (8 e t²)^(2/η)` for `η > 0`, `t ≥ 1`. -/
theorem vk_case3_const_rpow_le {η : ℝ} (hη : 0 < η) {t : ℕ} (ht : 1 ≤ t) :
    (2 : ℝ) ^ (4 / η) * (Real.exp 1 * (t : ℝ) ^ 2) ^ (2 / η) ≤
      (8 * Real.exp 1 * (t : ℝ) ^ 2) ^ (2 / η) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have h4eq : (2 : ℝ) ^ (4 / η) = (4 : ℝ) ^ (2 / η) := by
    have h2sq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h2sq, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  rw [h4eq, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (by positivity)]
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  have het : 0 < Real.exp 1 * (t : ℝ) ^ 2 := by positivity
  linarith

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
