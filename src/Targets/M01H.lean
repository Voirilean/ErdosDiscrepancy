import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Impl.FourierReduction.Main

open ErdosDiscrepancy.Specs.Statements

universe u

theorem verify_m01h_hilbert_of_measure :
    MeasureTheoreticDiscrepancyStatement.{0} → HilbertDiscrepancyStatement.{u} :=
  ErdosDiscrepancy.Impl.FourierReduction.hilbert_of_measure.{u}

theorem verify_m01h_measure_of_hilbert :
    HilbertDiscrepancyStatement.{u} → MeasureTheoreticDiscrepancyStatement.{u} :=
  ErdosDiscrepancy.Impl.FourierReduction.measure_of_hilbert.{u}

theorem verify_m01h_original_of_hilbert :
    HilbertDiscrepancyStatement.{0} → OriginalDiscrepancyStatement :=
  ErdosDiscrepancy.Impl.FourierReduction.original_of_hilbert
