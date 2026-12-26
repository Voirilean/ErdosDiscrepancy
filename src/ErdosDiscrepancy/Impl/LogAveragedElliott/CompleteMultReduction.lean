import ErdosDiscrepancy.Impl.LogAveragedElliott.CMReduction.Main

/-!
Proposition 2.2 of T. Tao, *The logarithmically averaged Chowla and Elliott conjectures for
two-point correlations* (`arXiv:1509.05422v4`): the case of two multiplicative `S¹`-valued
functions follows from the completely multiplicative case.
-/

namespace ErdosDiscrepancy.Impl.LogAveragedElliott

open ErdosDiscrepancy.Specs.LogAveragedElliott

/-- Proposition 2.2: first pass to `g₂` multiplicative (step 6), then to both (step 7). -/
theorem complete_mult_reduction :
    ElliottCompletelyMultiplicativeStatement → ElliottUnitStatement :=
  fun h => CMReduction.Main.complete_mult_reduction_mixed
    (CMReduction.MixedReduction.mixed_reduction h)

end ErdosDiscrepancy.Impl.LogAveragedElliott
