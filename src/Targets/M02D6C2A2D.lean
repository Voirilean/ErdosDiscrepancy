import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.GrowthBoundAux.FinalAssembly

open scoped BigOperators
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

theorem verify_m02d6c2a2d :
    VKZetaGrowthStatement ∧ VKZetaStripLogStatement :=
  ⟨vk_zeta_growth, vk_zeta_strip_log⟩
