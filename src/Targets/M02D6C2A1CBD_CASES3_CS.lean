import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.Lemma41Statement
import ErdosDiscrepancy.Impl.CaseS3Aux.CaseS3Aux.CauchySchwarz

open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

theorem verify_m02d6c2a1cbd_cases3_cs : ∀ (k h t s r : ℕ) (η P R : ℝ) (hyp : VKLemma41Hyp k h t s r η P R), (VKLemma41S0 s k h P R : ℝ) ≤ 4 * (VKLemma41S3 k h t s r P R : ℝ) → (VKLemma41S0 s k h P R : ℝ) ≤ (8 * (s : ℝ)) ^ 2 * (VKCase3I2 k h t s r P (VKSmoothSet P R) ⟨t, Nat.lt_of_succ_le hyp.2.2.2.1⟩ : ℝ) :=
  vk_case3_S0_le_I2
