import ErdosDiscrepancy.Specs.MajorArcAux
import ErdosDiscrepancy.Specs.MajorArcReductionSpec
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MajorArc.MajorArcReduction.Assembly

open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MajorArc
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MajorArc.MajorArcReduction

theorem verify_m02d8c3_major_arc :
    ResidueBoundStatement → MajorArcStatement :=
  major_arc_from_residue_bound
