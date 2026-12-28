import ErdosDiscrepancy.Specs.MajorArcAux
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MajorArc.ThmA2.Main

open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MajorArc

theorem verify_m02d8b_thm_a2 : PropA3Statement → ThmA2Statement :=
  ThmA2.thm_a2_from_prop_a3
