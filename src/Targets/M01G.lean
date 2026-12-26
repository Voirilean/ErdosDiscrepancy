import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Impl.FourierReduction.HilbertOfMeasure

open ErdosDiscrepancy.Specs.Statements

universe u

theorem verify_m01g_hilbert_of_measure :
    MeasureTheoreticDiscrepancyStatement.{0} → HilbertDiscrepancyStatement.{u} :=
  ErdosDiscrepancy.Impl.FourierReduction.hilbert_of_measure.{u}
