import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.SmoothCount

open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

theorem verify_m02d6f : SmoothCountStatement ∧ PrimeProductRatioStatement :=
  ⟨smooth_count, prime_product_ratio⟩
