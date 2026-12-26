import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Impl.FourierReduction.OriginalOfHilbert

open ErdosDiscrepancy.Specs.Statements

theorem verify_m01b_original_of_hilbert :
    HilbertDiscrepancyStatement.{0} → OriginalDiscrepancyStatement :=
  ErdosDiscrepancy.Impl.FourierReduction.original_of_hilbert
