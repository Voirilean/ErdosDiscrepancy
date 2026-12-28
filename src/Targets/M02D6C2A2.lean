import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.GrowthBound

open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

theorem verify_m02d6c2a2 :
    VKZetaGrowthStatement ∧ VKZetaStripLogStatement :=
  ⟨vk_zeta_growth, vk_zeta_strip_log⟩
