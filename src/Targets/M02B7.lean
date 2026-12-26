import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Specs.LogAveragedElliott
import ErdosDiscrepancy.Impl.LogAveragedElliott.CMReduction.MixedReduction
import ErdosDiscrepancy.Impl.LogAveragedElliott.CMReduction.Main

open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Specs.LogAveragedElliott
open ErdosDiscrepancy.Impl.LogAveragedElliott.CMReduction.MixedReduction
open ErdosDiscrepancy.Impl.LogAveragedElliott.CMReduction.Main

theorem verify_m02b7_main :
    MixedStatement → ElliottUnitStatement :=
  complete_mult_reduction_mixed
