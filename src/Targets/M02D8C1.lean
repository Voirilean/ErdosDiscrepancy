import ErdosDiscrepancy.Specs.MajorArcAux
import ErdosDiscrepancy.Specs.MajorArcReductionSpec
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MajorArc.MajorArcReduction.DyadicBlock

open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MajorArc
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MajorArc.MajorArcReduction

theorem verify_m02d8c1_dyadic_block :
    ThmA2Statement → DyadicBlockMeanSquareStatement :=
  dyadic_block_mean_square_from_thmA2
