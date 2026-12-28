import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.Assembly
import Mathlib

noncomputable section

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-- Vinogradov–Korobov zero-free region and logarithmic-derivative bound for `riemannZeta`. -/
def VKZeroFreeStatement : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ k : ℕ,
    ∀ s : ℂ, 10 ≤ |s.im| →
      1 - c / ((Real.log |s.im|) ^ ((2 : ℝ) / 3) *
          (Real.log (Real.log |s.im|)) ^ ((1 : ℝ) / 3)) ≤ s.re →
      s.re ≤ 3 →
        riemannZeta s ≠ 0 ∧
          ‖deriv riemannZeta s / riemannZeta s‖ ≤ C * (Real.log (|s.im| + 2)) ^ k

/-- Vinogradov–Korobov zero-free region and logarithmic-derivative bound for `riemannZeta`,
assembled in `VKZeroFreeAux/Assembly.lean` (card `M02D6C2A5`). -/
theorem vk_zero_free : VKZeroFreeStatement := by
  unfold VKZeroFreeStatement
  exact vk_zero_free_aux

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
