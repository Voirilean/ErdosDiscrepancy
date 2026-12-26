import ErdosDiscrepancy.Impl.FourierReduction.MeasureOfHilbert
import ErdosDiscrepancy.Impl.FourierReduction.OriginalOfHilbert
import ErdosDiscrepancy.Impl.FourierReduction.HilbertOfMeasure

/-!
# The Fourier reduction (§2 of `arXiv:1509.05363`)

This module collects the three parts of the reduction of the Erdős discrepancy problem to the
measure-theoretic statement about completely multiplicative functions:

* `ErdosDiscrepancy.Impl.FourierReduction.hilbert_of_measure`: Theorem 1.8 implies Theorem 1.1;
* `ErdosDiscrepancy.Impl.FourierReduction.measure_of_hilbert`: Theorem 1.1 implies Theorem 1.8;
* `ErdosDiscrepancy.Impl.FourierReduction.original_of_hilbert`: Theorem 1.1 implies the original
  `±1` discrepancy statement (Corollary 1.2).
-/
