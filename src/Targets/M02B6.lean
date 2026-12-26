import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Specs.LogAveragedElliott
import ErdosDiscrepancy.Impl.LogAveragedElliott.CMReduction.MixedReduction

open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Specs.LogAveragedElliott
open ErdosDiscrepancy.Impl.LogAveragedElliott.CMReduction.MixedReduction

theorem verify_m02b6_mixed_reduction :
    ElliottCompletelyMultiplicativeStatement → MixedStatement :=
  mixed_reduction
