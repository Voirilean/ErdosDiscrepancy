import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Specs.LogAveragedElliott
import ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.G1Reduction

open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Specs.LogAveragedElliott

theorem verify_m02a6_g1_reduction :
    ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.ElliottUnitFirstStatement →
      LogAveragedElliottStatement :=
  ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.unitReductionG1
