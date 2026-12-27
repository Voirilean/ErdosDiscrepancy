import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.VKIntegralAux.Lemma32Aux.Defs

set_option maxHeartbeats 1600000

noncomputable section

open scoped BigOperators
open Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-- Ford Lemma 3.2, step 1: for a maximizer `Ψ` in `W`, the class `S_2` is
strictly smaller than `S_1`, hence `K_s(P,Q;Ψ;q) ≤ 2 S_1`. -/
def VKCollisionBoundStatement : Prop :=
  ∀ (k s d : ℕ) (P Q : ℝ) (T : ℤ) (Ψ : Fin k → Polynomial ℤ) (q : ℕ),
    4 ≤ k → 1 ≤ s → 1 ≤ q → (1 : ℝ) ≤ Q →
    4 * (k : ℝ) ^ 4 < (⌊P⌋₊ : ℝ) →
    VKPolyType k d T Ψ →
    (∀ Ψ' : Fin k → Polynomial ℤ, VKPolyType k d T Ψ' →
      VKCountK k s P Q Ψ' q ≤ VKCountK k s P Q Ψ q) →
    VKCountK k s P Q Ψ q ≤ 2 * VKDistinctCount k s P Q Ψ q

theorem vk_lemma32_collision_bound : VKCollisionBoundStatement := by sorry

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
