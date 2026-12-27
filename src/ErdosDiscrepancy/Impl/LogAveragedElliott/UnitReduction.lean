import ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.G1Reduction
import ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.G2Reduction

/-!
# Proposition 2.1 of `arXiv:1509.05422v4`: reduction to `S¹`-valued multiplicative functions

The logarithmically averaged Elliott statement for `S¹`-valued multiplicative functions implies
the statement for multiplicative functions bounded by one.
-/

open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Specs.LogAveragedElliott

namespace ErdosDiscrepancy.Impl.LogAveragedElliott

/-- Proposition 2.1: reduce first `g₂`, then `g₁`. -/
theorem unit_reduction : ElliottUnitStatement → LogAveragedElliottStatement :=
  fun h => UnitReductionAux.unitReductionG1 (UnitReductionAux.unitReductionG2 h)

end ErdosDiscrepancy.Impl.LogAveragedElliott
