import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.Lemma41Statement
import ErdosDiscrepancy.Impl.CaseS3Aux.CaseS3Aux.Param

open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

theorem verify_m02d6c2a1cbd_cases3_param : ∀ (k h t s r : ℕ) (P R : ℝ) (B : Finset ℕ), B ⊆ VKSmoothSet P R → ∀ (hts : t < s), (VKCase3I2 k h t s r P B ⟨t, hts⟩ : ℝ) ≤ (VKCase3N2 k h t s r P R B : ℝ) :=
  fun k h t s r P R B hB hts => vk_case3_I2_le_N2 k h t s r P R B hB hts
