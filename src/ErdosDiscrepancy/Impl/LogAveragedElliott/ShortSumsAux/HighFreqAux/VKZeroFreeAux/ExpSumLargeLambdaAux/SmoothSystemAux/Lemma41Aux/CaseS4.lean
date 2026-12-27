import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.Lemma41Statement
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.Lemma41Aux.CaseS4Aux.Bridge

noncomputable section

open scoped BigOperators Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-! # Ford Lemma 4.1 (`S₄` case): `S₃ < S₄ → S₀ ≤ 4 S₄ → S₀ ≤ B`

The `S₄` case of Ford's Lemma 4.1 (Kevin Ford, *Vinogradov's integral and bounds for the
Riemann zeta function*, Proc. London Math. Soc. (3) 85 (2002), 565–633, pp. 34–35;
`docs/shared/notes/M02D6C2A1CBD-split-plan.md` §2.3) is proved in mainline by the completed
prerequisite card `M02D6C2A1CBD_S4ASSEMBLY` in
`ErdosDiscrepancy.Impl.S4CaseAux.Assembly` (`vk_lemma41_case_s4_assembly`), assembling the
five `S4CaseAux` modules (`Defs`, `DivisorExtraction`, `HolderBound`, `ZRDBound`,
`ModularCount`).

This module provides the interface theorem `vk_lemma41_case_s4` required by the
`Lemma41Aux.CaseS4` slot of the `VKLemma41Statement` assembly, via
`CaseS4Aux.Bridge.vk_lemma41_case_s4_core`.
-/

/-- Ford Lemma 4.1, `S₄` case (pp. 34–35): if `S₃ < S₄` and `S₀ ≤ 4 S₄`, then `S₀ ≤ B`. -/
theorem vk_lemma41_case_s4 : VKLemma41CaseS4Statement :=
  vk_lemma41_case_s4_core

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
