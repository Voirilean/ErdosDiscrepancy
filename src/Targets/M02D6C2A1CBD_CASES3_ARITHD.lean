import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.Lemma41Statement
import ErdosDiscrepancy.Impl.CaseS3Aux.CaseS3Aux.ArithD

open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

theorem verify_m02d6c2a1cbd_cases3_arithd : ∀ (k h t s r : ℕ) (η P R : ℝ), VKLemma41Hyp k h t s r η P R → (∑ g ∈ VKCase3Gset P R, ((VKCase3Num P R r g : ℕ) : ℝ) ^ 2) ≤ (2 : ℝ) ^ (4 / η) * ((VKSmoothSet P R).card : ℝ) * P ^ (1 / (r : ℝ)) :=
  vk_case3_num_bound
