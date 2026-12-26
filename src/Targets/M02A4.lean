import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Specs.LogAveragedElliott
import ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.G2Reduction

open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Specs.LogAveragedElliott

theorem verify_m02a4_g2_reduction :
    ElliottUnitStatement →
      ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.ElliottUnitFirstStatement :=
  ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.unitReductionG2
