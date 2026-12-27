import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.ComplexHalasz

open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

theorem verify_m02d6e : ComplexHalaszStatement ∧ ComplexHalaszIntervalStatement :=
  ⟨complex_halasz, complex_halasz_interval⟩
