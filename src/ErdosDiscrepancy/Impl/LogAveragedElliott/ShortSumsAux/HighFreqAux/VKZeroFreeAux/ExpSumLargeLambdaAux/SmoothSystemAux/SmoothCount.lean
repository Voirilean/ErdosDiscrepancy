import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.SmoothCountAux.Upper
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.SmoothCountAux.Half

noncomputable section

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-- Combined cardinality bounds for smooth integers `|C(R^u, R)|` and `|C(Q, P^η)|`
(Ford, arXiv:1910.08209, Lemma 2.3 and (4.11)). -/
def VKSmoothCardBoundsStatement : Prop :=
  VKSmoothCardUpperStatement ∧ VKSmoothCardHalfStatement

/-- Proof of `VKSmoothCardBoundsStatement`, assembling the upper bound
`vk_smooth_card_upper` (Ford Lemma 2.3) and lower bound `vk_smooth_card_half`
(Ford (4.11)). -/
theorem vk_smooth_card_bounds : VKSmoothCardBoundsStatement :=
  ⟨vk_smooth_card_upper, vk_smooth_card_half⟩

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
