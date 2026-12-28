import ErdosDiscrepancy.Specs.MajorArcAux
import ErdosDiscrepancy.Specs.MajorArcReductionSpec
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MajorArc.MajorArcReduction.DyadicBlock
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MajorArc.MajorArcReduction.ResidueBound
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MajorArc.MajorArcReduction.Assembly

open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MajorArc

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MajorArc.MajorArcReduction

/-- MRT §4 reduction (`d = 1`): `ThmA2Statement` implies the major-arc estimate
`MajorArcStatement` via the dyadic-block mean-square and residue-sum estimates. -/
theorem major_arc_from_thm_a2 (h : ThmA2Statement) : MajorArcStatement :=
  major_arc_from_residue_bound
    (residue_bound_from_dyadic_block
      (dyadic_block_mean_square_from_thmA2 h))

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MajorArc.MajorArcReduction
