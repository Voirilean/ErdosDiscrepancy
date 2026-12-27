import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumMidLambdaAux.FinalAssembly

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-- The `13/5 ≤ log t / log N ≤ 87` exponential-sum bound (Ford, Theorem 2 / §6, fixed-saving
slice via the `r`-th van der Corput derivative test), re-exported from the completed child
assembly `vk_exp_sum_mid_lambda_aux` in `ExpSumMidLambdaAux.FinalAssembly`. -/
theorem vk_exp_sum_mid_lambda : VKExpSumMidLambdaStatement :=
  vk_exp_sum_mid_lambda_aux

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
