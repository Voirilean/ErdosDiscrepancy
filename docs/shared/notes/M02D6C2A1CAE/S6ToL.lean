import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.VKIntegralAux.Lemma32Aux.Defs

set_option maxHeartbeats 1600000

noncomputable section

open scoped BigOperators
open Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-- Ford Lemma 3.2, step 5 (`S_6 → L_s`): the congruence count `B*(m)` from
Wooley's Lemma 2.4 and the binomial transformation `Φ` give
`S_6(c,p) ≤ (k-d)! p^{(r-d-1)(r-d)/2 + rd} L_s(P,Q/p;Φ;p,q,r)`. -/
def VKS6ToLStatement : Prop :=
  ∀ (k s d r : ℕ) (P Q : ℝ) (T : ℤ) (Ψ : Fin k → Polynomial ℤ) (q p c : ℕ),
    1 ≤ s → d + 1 ≤ r → r ≤ k → p.Prime → 0 ≤ P → 0 ≤ Q → c < p →
    VKPolyType k d T Ψ → 1 ≤ T →
    VKS6Count k s d P Q Ψ q p c ≤
      Nat.factorial (k - d) * p ^ ((r - d - 1) * (r - d) / 2 + r * d) *
        VKCountL k s P (Q / (p : ℝ)) (VKPhiFromΨ k q Ψ (c : ℤ)) p q r

theorem vk_lemma32_s6_to_l : VKS6ToLStatement := by sorry

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
