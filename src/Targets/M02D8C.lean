import ErdosDiscrepancy.Specs.MajorArcAux
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MajorArc.MajorArcReduction.Main

open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MajorArc

theorem verify_m02d8c_major_arc_reduction : ThmA2Statement → MajorArcStatement :=
  MajorArcReduction.major_arc_from_thm_a2
