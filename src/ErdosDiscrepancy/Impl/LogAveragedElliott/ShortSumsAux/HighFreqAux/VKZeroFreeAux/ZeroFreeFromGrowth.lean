import ErdosDiscrepancy.Impl.BorweinChoiCoons.PrimeSums.VKDirichlet.ZeroFreeRegion
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.GrowthBound
import Mathlib

noncomputable section

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-- Vinogradov–Korobov zero-free region for `riemannZeta`. -/
def VKZeroFreeRegionStatement : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ s : ℂ, 10 ≤ |s.im| →
      1 - c / ((Real.log |s.im|) ^ ((2 : ℝ) / 3) *
          (Real.log (Real.log |s.im|)) ^ ((1 : ℝ) / 3)) ≤ s.re →
      s.re ≤ 3 → riemannZeta s ≠ 0

/-- Vinogradov–Korobov zero-free region for `riemannZeta`, obtained by specializing
`vk_dirichlet_zero_free_region` at modulus `r = 1` and principal character `ψ = 1`. -/
theorem vk_zero_free_region : VKZeroFreeRegionStatement := by
  obtain ⟨c, hc, h⟩ :=
    ErdosDiscrepancy.Impl.BorweinChoiCoons.PrimeSums.vk_dirichlet_zero_free_region 1
  refine ⟨c, hc, fun s ht hlo hhi => ?_⟩
  have h1 := h (1 : DirichletCharacter ℂ 1) s ht hlo hhi
  simpa [DirichletCharacter.LFunction_modOne_eq] using h1

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
