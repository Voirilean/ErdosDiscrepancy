import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Specs.LogAveragedElliott
import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Specs.LogAveragedElliott
import ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReduction

open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Specs.LogAveragedElliott

theorem verify_m02a_unit_reduction :
    ElliottUnitStatement → LogAveragedElliottStatement :=
  ErdosDiscrepancy.Impl.LogAveragedElliott.unit_reduction

