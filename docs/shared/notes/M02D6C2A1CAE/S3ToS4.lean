import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.VKIntegralAux.Lemma32Aux.Defs

set_option maxHeartbeats 1600000

noncomputable section

open scoped BigOperators
open Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-- Ford Lemma 3.2, step 3 (`S_3 → S_4`, Newton identities and AM–GM).

*Corrected 2026-12-27*: the hypothesis `1 ≤ q` is indispensable.  Ford's Lemma 3.2
assumes that `q` is a *positive* integer (p. 14), and the very first step of the
argument on p. 15, `∑_{i=1}^s (x_i^j - y_i^j) = 0` for `1 ≤ j ≤ d`, is obtained
from `Ψ_j = 0` (`j ≤ d`) and `q^j ≠ 0`.  Without `1 ≤ q` the statement is false:
for `k = 2`, `s = 2`, `d = 1`, `P = 1`, `Q = 3`, `T = 1`, `Ψ = (0, 2X)`, `q = 0`,
`p = 3` one has `S_3(p) = 81` while `d! p^{2s-d} max_c S_4(c,p) = 1 · 27 · 1 = 27`. -/
def VKS3ToS4Statement : Prop :=
  ∀ (k s d : ℕ) (P Q : ℝ) (T : ℤ) (Ψ : Fin k → Polynomial ℤ) (q p : ℕ),
    d + 1 ≤ s → d < p → p.Prime → 0 ≤ P → 0 ≤ Q → 1 ≤ q →
    VKPolyType k d T Ψ →
    VKS3Count k s d P Q Ψ q p ≤
      Nat.factorial d * p ^ (2 * s - d) *
        ((Finset.range p).sup (fun c => VKS4Count k s d P Q Ψ q p c))

theorem vk_lemma32_s3_to_s4 : VKS3ToS4Statement := by sorry

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
