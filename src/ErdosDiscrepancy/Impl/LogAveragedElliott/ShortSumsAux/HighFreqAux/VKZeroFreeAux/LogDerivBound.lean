import ErdosDiscrepancy.Impl.BorweinChoiCoons.PrimeSums.VKDirichlet.LogDeriv
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.GrowthBound
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ZeroFreeFromGrowth
import Mathlib

noncomputable section

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-- Polylogarithmic bound for `ζ'/ζ` on the Vinogradov–Korobov zero-free region. -/
def VKLogDerivBoundStatement : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ k : ℕ,
    ∀ s : ℂ, 10 ≤ |s.im| →
      1 - c / ((Real.log |s.im|) ^ ((2 : ℝ) / 3) *
          (Real.log (Real.log |s.im|)) ^ ((1 : ℝ) / 3)) ≤ s.re →
      s.re ≤ 3 →
        ‖deriv riemannZeta s / riemannZeta s‖ ≤ C * (Real.log (|s.im| + 2)) ^ k

/-- Logarithmic-derivative bound for `riemannZeta` on the Vinogradov–Korobov zero-free region,
obtained by specializing `vk_dirichlet_log_deriv` at modulus `r = 1` and principal character `ψ = 1`. -/
theorem vk_log_deriv_bound : VKLogDerivBoundStatement := by
  obtain ⟨c, C, hc, hC, k, h⟩ :=
    ErdosDiscrepancy.Impl.BorweinChoiCoons.PrimeSums.vk_dirichlet_log_deriv 1
  refine ⟨c, C, hc, hC, k, fun s ht hlo hhi => ?_⟩
  have h1 := h (1 : DirichletCharacter ℂ 1) s ht hlo hhi
  simpa [DirichletCharacter.LFunction_modOne_eq] using h1

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
