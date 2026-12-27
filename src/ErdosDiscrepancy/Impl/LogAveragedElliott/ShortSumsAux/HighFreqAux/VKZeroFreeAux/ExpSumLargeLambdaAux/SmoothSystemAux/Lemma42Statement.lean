import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.Defs

noncomputable section

open scoped BigOperators Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-- Ford Lemma 4.2 (p. 36), with the standing positivity of `P` made explicit.
`Δ_L` and `C_L` are as defined in `SmoothSystemAux/Defs.lean`. -/
def VKLemma42Statement : Prop :=
  ∀ (k h t L : ℕ) (η P R : ℝ),
    60 ≤ k → h ≤ k → t + h = k + 1 → 6 * t ≤ k → 1 ≤ L → L ≤ h / 2 →
    0 < η → η ≤ 2 / (3 * (h : ℝ)) → 0 < P → R = P ^ η → (2 / η) ^ 3 ≤ R →
    (∀ Q : ℝ, P ^ ((1 : ℝ) / 3) ≤ Q → Q ≤ P →
      Q ^ ((1 : ℝ) / 2) ≤ ((VKSmoothSet Q R).card : ℝ)) →
    (VKIncompleteCount (L * t) k h (VKSmoothSet P R) : ℝ) ≤
      (10 * η) ^ ((t : ℝ) * (L : ℝ) *
          ((1 / η + (h : ℝ)) * VKAlpha h ^ ((L : ℝ) - 1) - (h : ℝ))) *
        VKC k h L t η P *
        (Real.exp 2 * R) ^ ((t : ℝ) / 2 * (L : ℝ) * ((L : ℝ) - 1)) *
        P ^ (2 * (L : ℝ) * (t : ℝ) - ((t : ℝ) / 2) * ((h : ℝ) + (k : ℝ)) +
          VKDelta h t L)

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
