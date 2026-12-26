import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MinorArc.Defs

open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MinorArc

theorem verify_m02d3a_ramare : RamareIdentityStatement ∧ DyadicBookkeepingStatement :=
  ⟨ramare_identity, dyadic_bookkeeping⟩
