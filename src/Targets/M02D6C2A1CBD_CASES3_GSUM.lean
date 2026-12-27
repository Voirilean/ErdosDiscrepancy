import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.Lemma41Statement
import ErdosDiscrepancy.Impl.CaseS3Aux.CaseS3Aux.GSUM

open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

theorem verify_m02d6c2a1cbd_cases3_gsum : ∀ (k h t s : ℕ), t + h = k + 1 → t < s → ∀ (B gset : Finset ℕ) (N : ℝ), 0 ≤ N → (∀ X : Fin t → B, VKJac41 h k t (fun i => (X i : ℕ)) ≠ 0 → (((gset.filter fun (g : ℕ) => (g : ℤ) ∣ VKJac41 h k t (fun i => (X i : ℕ))).card : ℕ) : ℝ) ≤ N) → (∑ g ∈ gset, (VKCase3L k h t s g B : ℝ)) ≤ ((VKIncompleteCount (s - 1) k h B : ℕ) : ℝ) * N :=
  vk_case3_L_sum
