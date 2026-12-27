import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.Lemma41Statement
import ErdosDiscrepancy.Impl.CaseS3Aux.CaseS3Aux.Convolution

open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

theorem verify_m02d6c2a1cbd_cases3_conv : ∀ (k h t s r : ℕ) (P R : ℝ) (B : Finset ℕ), (VKCase3N2 k h t s r P R B : ℝ) ≤ (∑ g ∈ VKCase3Gset P R, ((VKCase3Num P R r g : ℕ) : ℝ) ^ 2) * ∑ g ∈ VKCase3Gset P R, (VKCase3L k h t s g B : ℝ) :=
  vk_case3_N2_le
