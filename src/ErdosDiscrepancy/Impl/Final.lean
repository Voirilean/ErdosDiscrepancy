import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Impl.LogAveragedElliott.Main
import ErdosDiscrepancy.Impl.VanDerCorput.Main
import ErdosDiscrepancy.Impl.BorweinChoiCoons.Main
import ErdosDiscrepancy.Impl.FourierReduction.Main
import ErdosDiscrepancy.Impl.MultiplicativeSums.Main

/-!
# Final theorem assembly for Tao's Erdős discrepancy problem

This module records the unconditional consequences obtained by composing the five completed
milestone proofs (M01--M05) of Terence Tao, *The Erdős discrepancy problem*,
Discrete Analysis 2016:1 (arXiv:1509.05363v6):

* Theorem 1.9: `log_averaged_elliott` (M02);
* Proposition 1.10 and Remark 3.1: `van_der_corput` and `multiplicative_van_der_corput` (M03);
* Theorem 1.8: `measure_theoretic` (M04);
* Theorem 1.1 and Corollary 1.2: `hilbert` and `original` (M01);
* Theorem 5.1: `bounded_multiplicative_sums` (M05).

The locked verification contract `src/Targets/TERMINAL.lean` states the same seven results.
-/

open ErdosDiscrepancy.Specs.Statements

namespace ErdosDiscrepancy.Impl.Final

/-- Theorem 1.9: logarithmically averaged nonasymptotic Elliott conjecture (M02). -/
theorem log_averaged_elliott : LogAveragedElliottStatement :=
  ErdosDiscrepancy.Impl.LogAveragedElliott.log_averaged_elliott

/-- Proposition 1.10: stochastic van der Corput pretentiousness theorem (M03). -/
theorem van_der_corput.{u} : VanDerCorputPretentiousStatement.{u} :=
  ErdosDiscrepancy.Impl.VanDerCorput.van_der_corput_of_elliott.{u}
    log_averaged_elliott

/-- Remark 3.1: deterministic multiplicative van der Corput pretentiousness theorem (M03). -/
theorem multiplicative_van_der_corput : MultiplicativeVanDerCorputStatement :=
  ErdosDiscrepancy.Impl.VanDerCorput.mult_van_der_corput_of_elliott
    log_averaged_elliott

/-- Theorem 1.8: measure-theoretic formulation of the Erdős discrepancy problem (M04). -/
theorem measure_theoretic.{u} : MeasureTheoreticDiscrepancyStatement.{u} :=
  ErdosDiscrepancy.Impl.BorweinChoiCoons.measure_discrepancy_of_van_der_corput.{u}
    van_der_corput.{u}

/-- Theorem 1.1: vector-valued Hilbert-space formulation of the Erdős discrepancy problem (M01). -/
theorem hilbert.{u} : HilbertDiscrepancyStatement.{u} :=
  ErdosDiscrepancy.Impl.FourierReduction.hilbert_of_measure.{u}
    measure_theoretic.{0}

/-- Corollary 1.2: original `{-1,+1}` formulation of the Erdős discrepancy problem (M01). -/
theorem original : OriginalDiscrepancyStatement :=
  ErdosDiscrepancy.Impl.FourierReduction.original_of_hilbert
    hilbert.{0}

/-- Theorem 5.1: sums of multiplicative functions with bounded partial sums (M05). -/
theorem bounded_multiplicative_sums : BoundedMultiplicativeSumsStatement :=
  ErdosDiscrepancy.Impl.MultiplicativeSums.bounded_multiplicative_sums_of_van_der_corput
    multiplicative_van_der_corput

end ErdosDiscrepancy.Impl.Final
