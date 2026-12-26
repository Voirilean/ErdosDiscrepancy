import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Specs.LogAveragedElliott
import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Specs.LogAveragedElliott
import ErdosDiscrepancy.Impl.LogAveragedElliott.Normalization

open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Specs.LogAveragedElliott

theorem verify_m02c_normalization :
    Theorem23Statement → ElliottCompletelyMultiplicativeStatement :=
  ErdosDiscrepancy.Impl.LogAveragedElliott.normalization

