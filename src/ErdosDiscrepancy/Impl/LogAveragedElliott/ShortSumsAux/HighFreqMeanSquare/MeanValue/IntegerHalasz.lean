import ErdosDiscrepancy.Specs.IntegerHalaszAux
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare.MeanValue.IntegerVdcBlock
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare.MeanValue.IntegerVdcSum
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare.MeanValue.IntegerHalaszAssembly

open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare

/-- Assembly of MR §4 Lemma 9 (Halász inequality for integers) from the
blockwise van der Corput bound (`M02D7B2C1`), the dyadic summation
(`M02D7B2C2`) and the Schur/duality assembly (`M02D7B2C3`). -/
theorem halasz_integers : HalaszIntegersStatement :=
  integer_halasz (integer_vdc_sum integer_vdc_block)

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare
