import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.VKIntegralAux.Lemma32Aux.Defs

set_option maxHeartbeats 1600000

noncomputable section

open scoped BigOperators
open Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-- Ford Lemma 3.2, step 4: if `Q > 16 s² p` with `p` prime, the diagonal lower bound beats the
Hölder upper bound on the excess class `S_5`, so `S_4 ≤ 2 S_6`. -/
def VKS4LeS6Statement : Prop :=
  ∀ (k s d : ℕ) (P Q : ℝ) (Ψ : Fin k → Polynomial ℤ) (q p c : ℕ),
    1 ≤ s → p.Prime → 0 < p → c < p → 0 ≤ P →
    16 * (s : ℝ) ^ 2 * (p : ℝ) < Q →
    VKS4Count k s d P Q Ψ q p c ≤ 2 * VKS6Count k s d P Q Ψ q p c

theorem vk_lemma32_s4_le_s6 : VKS4LeS6Statement := by sorry

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
