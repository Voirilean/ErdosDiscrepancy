import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound.HalaszProp.Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound.HalaszProp.Lemma22

open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound

theorem verify_m02d5d4_lemma22 :
    GHSLemma22Statement ∧ GHSLemma22TruncStatement :=
  ⟨ghsLemma22, ghsLemma22_trunc⟩
