import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound.Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound.Pointwise

/-!
# The low-frequency pointwise bound on `T₀` (MRT Appendix A, eq. (A.7))

The public entry point for the assembled bound.  The proof chain is: inclusion–exclusion
(`LowFreqBound.Defs`), the Halász bound at `t₁` (`LowFreqBound.HalaszBound`), the
Granville–Soundararajan renormalisation (`LowFreqBound.Renormalization`), Lemma A.6
(`LowFreqBound.LemmaA6`) and partial summation (`LowFreqBound.Pointwise`).
-/

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound

/-- **MRT eq. (A.7)**: for `|t| ≤ X/2` with `|t - t₁| ≤ (log X)^{1/16}`,
`‖∑_{X ≤ n ≤ 2X, n ∈ S} f(n) n^{-1-it}‖ ≤
C (exp(-M/2)/(1 + |t - t₁|) + (log X)^{-1/16})`. -/
theorem low_freq_pointwise_bound : LowFreqBoundStatement :=
  low_freq_pointwise_bound_assembled

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound
