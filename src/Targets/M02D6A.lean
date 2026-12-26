import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.SieveDistance

open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

theorem verify_m02d6a : SieveFnBasicStatement ∧ SieveDistanceStatement :=
  ⟨sieveFn_basic, sieve_distance⟩
