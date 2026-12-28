import ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReduction
import ErdosDiscrepancy.Impl.LogAveragedElliott.CompleteMultReduction
import ErdosDiscrepancy.Impl.LogAveragedElliott.Normalization
import ErdosDiscrepancy.Impl.LogAveragedElliott.Contradiction

/-!
# Theorem 1.9 of `arXiv:1509.05363` (Theorem 1.3 of `arXiv:1509.05422v4`)

Final assembly of milestone M02. We compose the four completed reductions:

* `complete_mult_reduction` (Proposition 2.2, M02B):
  `ElliottCompletelyMultiplicativeStatement → ElliottUnitStatement`;
* `unit_reduction` (Proposition 2.1, M02A):
  `ElliottUnitStatement → LogAveragedElliottStatement`;
* `normalization` (end of §2, M02C):
  `Theorem23Statement → ElliottCompletelyMultiplicativeStatement`;
* `theorem23` (Theorem 2.3, M02K):
  `Theorem23Statement`.

The resulting theorem `log_averaged_elliott` is the logarithmically averaged nonasymptotic
Elliott conjecture for two-point correlations, Theorem 1.9 of *The Erdős discrepancy problem*
(`arXiv:1509.05363v6`), i.e. Theorem 1.3 of *The logarithmically averaged Chowla and Elliott
conjectures for two-point correlations* (`arXiv:1509.05422v4`).
-/

open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Specs.LogAveragedElliott

namespace ErdosDiscrepancy.Impl.LogAveragedElliott

/-- Theorem 1.9 of `arXiv:1509.05363` / Theorem 1.3 of `arXiv:1509.05422v4`: the logarithmically
averaged nonasymptotic Elliott conjecture for multiplicative functions bounded by one. -/
theorem log_averaged_elliott : LogAveragedElliottStatement :=
  unit_reduction (complete_mult_reduction (normalization theorem23))

end ErdosDiscrepancy.Impl.LogAveragedElliott
