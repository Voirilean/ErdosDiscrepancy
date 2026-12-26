import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Impl.FourierReduction.MeasureOfHilbert

open ErdosDiscrepancy.Specs.Statements

universe u

theorem verify_m01a_measure_of_hilbert :
    HilbertDiscrepancyStatement.{u} → MeasureTheoreticDiscrepancyStatement.{u} :=
  ErdosDiscrepancy.Impl.FourierReduction.measure_of_hilbert.{u}
