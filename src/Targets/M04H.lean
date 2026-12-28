import ErdosDiscrepancy.Impl.BorweinChoiCoons.Basic
import ErdosDiscrepancy.Impl.BorweinChoiCoons.PrimeSums
import ErdosDiscrepancy.Impl.BorweinChoiCoons.TBound
import ErdosDiscrepancy.Impl.BorweinChoiCoons.GoodClasses
import ErdosDiscrepancy.Impl.BorweinChoiCoons.Equidistribution
import ErdosDiscrepancy.Impl.BorweinChoiCoons.Contra
import ErdosDiscrepancy.Impl.BorweinChoiCoons.Diagonal
import ErdosDiscrepancy.Impl.BorweinChoiCoons.Main
import ErdosDiscrepancy.Specs.Statements

open scoped BigOperators Classical
open MeasureTheory
open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Impl.BorweinChoiCoons

universe u

theorem verify_m04h_assembly :
    VanDerCorputPretentiousStatement.{u} → MeasureTheoreticDiscrepancyStatement.{u} :=
  fun hVdC => measure_discrepancy_of_van_der_corput hVdC