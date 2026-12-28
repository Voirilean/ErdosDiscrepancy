import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare.Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare.PrimeLargeValue

open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare

theorem verify_m02d7c2_prime_large_value :
    DirichletLargeValueStatement → PrimeLargeValueStatement :=
  prime_large_value
