import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound.HalaszProp.Main

/-!
# Granville–Harper–Soundararajan Proposition 2.1 (`κ = 1`)

Public wrapper for the completely multiplicative, 1-bounded specialization of
GHS Proposition 2.1. The definitions and the statement proposition live in
`HalaszProp/Defs.lean`; the assembly from Lemmas 2.2, 2.4 and 2.5 is proved as
`ghsMain` in `HalaszProp/Main.lean`.
-/

noncomputable section

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound

/-- Granville–Harper–Soundararajan (arXiv:1706.03749), Proposition 2.1, specialized to
completely multiplicative 1-bounded `f` (`κ = 1`). -/
theorem ghsProp21 : GHSProp21Statement := ghsMain

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound
