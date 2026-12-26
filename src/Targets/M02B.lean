import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Specs.LogAveragedElliott
import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Specs.LogAveragedElliott
import ErdosDiscrepancy.Impl.LogAveragedElliott.CompleteMultReduction

open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Specs.LogAveragedElliott

theorem verify_m02b_complete_mult_reduction :
    ElliottCompletelyMultiplicativeStatement → ElliottUnitStatement :=
  ErdosDiscrepancy.Impl.LogAveragedElliott.complete_mult_reduction

