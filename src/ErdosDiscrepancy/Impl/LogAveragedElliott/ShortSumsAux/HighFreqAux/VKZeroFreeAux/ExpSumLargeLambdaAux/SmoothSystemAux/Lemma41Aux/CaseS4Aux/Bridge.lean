import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.Lemma41Statement
import ErdosDiscrepancy.Impl.S4CaseAux.Assembly

noncomputable section

open scoped BigOperators Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-! # Ford Lemma 4.1 (`S₄` case): bridge to the mainline `S4CaseAux.Assembly` proof

The `S₄` case of Ford's Lemma 4.1 (Kevin Ford, *Vinogradov's integral and bounds for the
Riemann zeta function*, Proc. London Math. Soc. (3) 85 (2002), 565–633, pp. 34–35;
`docs/shared/notes/M02D6C2A1CBD-split-plan.md` §2.3) is proved in the mainline module
`ErdosDiscrepancy.Impl.S4CaseAux.Assembly` (completed card
`M02D6C2A1CBD_S4ASSEMBLY`) as `vk_lemma41_case_s4_assembly`:

* `vk_lemma41_s4_extract`: `S₄ ≤ T` (smooth-divisor extraction);
* `vk_lemma41_s4_holder`: Hölder bound (4.8), `T ≤ (∑_q W(q)^{1/(2s-2t)})^{2s-2t}`;
* `vk_lemma41_s4_zrd`: `W(q) ≤ |C(P,R)|^t max_m B(m) J_{s-t}(C(P/q,R))`;
* `vk_lemma41_s4_mod`: `max_m B(m) ≤ k^{2t(1/(rη)+1)} q^{(r-h)(r-h+1)/2}`.

This auxiliary module re-exports the assembled theorem under a name available to the
`Lemma41Aux.CaseS4` interface module.
-/

/-- Ford Lemma 4.1, `S₄` case (pp. 34–35), assembled from the mainline `S4CaseAux` modules. -/
theorem vk_lemma41_case_s4_core : VKLemma41CaseS4Statement :=
  vk_lemma41_case_s4_assembly

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
