import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Impl.LogAveragedElliott.Main
import ErdosDiscrepancy.Impl.VanDerCorput.Main
import ErdosDiscrepancy.Impl.BorweinChoiCoons.Main
import ErdosDiscrepancy.Impl.FourierReduction.Main
import ErdosDiscrepancy.Impl.MultiplicativeSums.Main

/-!
# Final verification contract for the Erdős discrepancy problem

This file records the unconditional consequences of the completed milestone proofs:
Theorem 1.1, Corollary 1.2, Proposition 1.10, Remark 3.1, Theorems 1.8, 1.9 and 5.1 of
Terence Tao, *The Erdős discrepancy problem*, Discrete Analysis 2016:1 (arXiv:1509.05363).
-/

open ErdosDiscrepancy.Specs.Statements

/-- Theorem 1.9: logarithmically averaged nonasymptotic Elliott conjecture. -/
theorem verify_terminal_log_averaged_elliott : LogAveragedElliottStatement :=
  ErdosDiscrepancy.Impl.LogAveragedElliott.log_averaged_elliott

/-- Proposition 1.10: stochastic van der Corput pretentiousness theorem. -/
theorem verify_terminal_van_der_corput.{u} : VanDerCorputPretentiousStatement.{u} :=
  ErdosDiscrepancy.Impl.VanDerCorput.van_der_corput_of_elliott.{u}
    verify_terminal_log_averaged_elliott

/-- Remark 3.1: deterministic multiplicative van der Corput pretentiousness theorem. -/
theorem verify_terminal_multiplicative_van_der_corput :
    MultiplicativeVanDerCorputStatement :=
  ErdosDiscrepancy.Impl.VanDerCorput.mult_van_der_corput_of_elliott
    verify_terminal_log_averaged_elliott

/-- Theorem 1.8: measure-theoretic formulation of the Erdős discrepancy problem. -/
theorem verify_terminal_measure_theoretic.{u} :
    MeasureTheoreticDiscrepancyStatement.{u} :=
  ErdosDiscrepancy.Impl.BorweinChoiCoons.measure_discrepancy_of_van_der_corput.{u}
    verify_terminal_van_der_corput.{u}

/-- Theorem 1.1: vector-valued Hilbert-space formulation of the Erdős discrepancy problem. -/
theorem verify_terminal_hilbert.{u} : HilbertDiscrepancyStatement.{u} :=
  ErdosDiscrepancy.Impl.FourierReduction.hilbert_of_measure.{u}
    verify_terminal_measure_theoretic.{0}

/-- Corollary 1.2: original `{-1,+1}` formulation of the Erdős discrepancy problem. -/
theorem verify_terminal_original : OriginalDiscrepancyStatement :=
  ErdosDiscrepancy.Impl.FourierReduction.original_of_hilbert
    verify_terminal_hilbert.{0}

/-- Theorem 5.1: sums of multiplicative functions with bounded partial sums. -/
theorem verify_terminal_bounded_multiplicative_sums :
    BoundedMultiplicativeSumsStatement :=
  ErdosDiscrepancy.Impl.MultiplicativeSums.bounded_multiplicative_sums_of_van_der_corput
    verify_terminal_multiplicative_van_der_corput
