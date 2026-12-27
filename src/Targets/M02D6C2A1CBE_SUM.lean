import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.Lemma42Aux.SumEstimate

open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

theorem verify_m02d6c2a1cbe_sum :
  ∀ (h j : ℕ) (M R E : ℝ),
    1 ≤ h → 2 ≤ j → 1 ≤ M → 1 ≤ R →
    -(5 / 8 : ℝ) ≤ E → E ≤ -(1 / 2 : ℝ) →
    (∑ q ∈ Finset.Ioc ⌊M ^ ((1 : ℝ) / (h : ℝ))⌋₊ ⌊M ^ ((1 : ℝ) / (h : ℝ)) * R⌋₊,
        (q : ℝ) ^ E)
      ≤ Real.exp 1 * R ^ ((1 : ℝ) / 2) * M ^ ((E + 1) / (h : ℝ)) :=
  vk42_sum
