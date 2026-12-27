import ErdosDiscrepancy.Specs.VKBigLambda
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.BigLambdaAux.FinalAssembly

noncomputable section

open scoped BigOperators
open Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-- Ford Lemma 5.2 for `lambda ≥ 220` and `N ≥ e^{300 lambda^2}` with
existential absolute constants (card `M02D6C2A1CD`), obtained from the sink child
`M02D6C2A1CD_FINAL`. -/
theorem vk_exp_sum_large_lambda_big : VKExpSumLargeLambdaBigStatement :=
  vk_big_lambda_final.statement

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
