import ErdosDiscrepancy.Specs.MajorArcAux
import ErdosDiscrepancy.Specs.MajorArcReductionSpec
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MajorArc.MajorArcReduction.ResidueBound

open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MajorArc
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MajorArc.MajorArcReduction

theorem verify_m02d8c2_residue_bound :
    DyadicBlockMeanSquareStatement → ResidueBoundStatement :=
  residue_bound_from_dyadic_block
