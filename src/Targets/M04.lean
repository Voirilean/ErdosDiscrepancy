import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Impl.BorweinChoiCoons.Main

open ErdosDiscrepancy.Specs.Statements

universe u

theorem verify_m04_borwein_choi_coons :
    VanDerCorputPretentiousStatement.{u} → MeasureTheoreticDiscrepancyStatement.{u} :=
  ErdosDiscrepancy.Impl.BorweinChoiCoons.measure_discrepancy_of_van_der_corput.{u}
