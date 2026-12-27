import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.Lemma41Statement
import ErdosDiscrepancy.Impl.CaseS3Aux.CaseS3Aux.ArithJ

open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

theorem verify_m02d6c2a1cbd_cases3_arithj : ∀ (k h t s r : ℕ) (η P R : ℝ), VKLemma41Hyp k h t s r η P R → ∀ (X : Fin t → ℕ), (∀ i, X i ∈ VKSmoothSet P R) → VKJac41 h k t X ≠ 0 → (((VKCase3Gset P R).filter fun (g : ℕ) => (g : ℤ) ∣ VKJac41 h k t X).card : ℝ) ≤ (Real.exp 1 * (t : ℝ) ^ 2) ^ (2 / η) :=
  vk_case3_divisor_bound
