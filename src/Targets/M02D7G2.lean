import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare.Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare.Section83

open scoped BigOperators
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare

theorem verify_m02d7g2_high_freq_u_bound :
    DirichletLargeValueStatement →
    PrimeLargeValueStatement →
    (∃ C : ℝ, 0 < C ∧
      ∀ (H P Q X T : ℝ) (a b c : ℕ → ℂ),
        1 ≤ H → 1 ≤ P → P ≤ Q → Q ≤ X → 1 ≤ T → 1 ≤ X →
        (∀ n, ‖a n‖ ≤ 1) → (∀ n, ‖b n‖ ≤ 1) → (∀ n, ‖c n‖ ≤ 1) →
        (∀ (m p : ℕ), p.Prime → P ≤ (p : ℝ) → (p : ℝ) ≤ Q → ¬ p ∣ m →
          a (m * p) = b m * c p) →
        (∫ t in (-T)..T,
            ‖∑ n ∈ Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊,
                a n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) ≤
          C * ((H * Real.log (Q / P) + 1) *
                ∑ v ∈ mrI H P Q,
                  ∫ t in (-T)..T,
                    ‖mrQPoly c P Q (v : ℝ) H ((1 : ℂ) + (t : ℂ) * Complex.I) *
                      mrRPoly b P Q (v : ℝ) H X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2
              + ((T + X) / X) * (mrNoIntervalPrimeSum a P Q X + 1 / H + 1 / P + Q / X))) →
    HighFreqUBoundStatement :=
  high_freq_u_bound
