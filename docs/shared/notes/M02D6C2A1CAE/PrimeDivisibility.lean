import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.VKIntegralAux.Lemma32Aux.Defs

set_option maxHeartbeats 1600000

noncomputable section

open scoped BigOperators
open Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-- Ford Lemma 3.2, step 2 (Vandermonde divisibility): every solution in `S_1`
has nonvanishing Jacobian, and the product bound forces one of the `8k³` primes
in `(M,2M]` not to divide `J_{k-d}(z;Ψ) J_{k-d}(w;Ψ)`. -/
def VKPrimeDivisibilityStatement : Prop :=
  ∀ (k s d : ℕ) (M P Q : ℝ) (T : ℤ) (Ψ : Fin k → Polynomial ℤ) (q : ℕ)
    (primes : Finset ℕ),
    4 ≤ k → 0 < P → d + 1 ≤ k → d + 1 ≤ s → (k : ℝ) ≤ M →
    VKPolyType k d T Ψ → 1 ≤ T → (T : ℝ) ≤ P ^ d →
    primes.card = 8 * k ^ 3 →
    (∀ p ∈ primes, p.Prime ∧ M < (p : ℝ) ∧ (p : ℝ) ≤ 2 * M) →
    P ^ (k ^ 2 - k) < primes.prod (fun p => (p : ℝ)) →
    ∃ p ∈ primes,
      VKDistinctCount k s P Q Ψ q ≤
        8 * k ^ 3 * VKS3Count k s d P Q Ψ q p

theorem vk_lemma32_prime_divisibility : VKPrimeDivisibilityStatement := by sorry

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
