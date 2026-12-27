import ErdosDiscrepancy.Impl.VKNonSingularAux.Assembly

/-!
# Wooley's Lemma 2.4: the non-singular congruence solution count

This module is the interface required by the counting-tools sink
`SmoothSystemAux/CountingToolsAux/NonSingular.lean` of `M02D6C2A1CBC`.  The
pinned definitions `VKJac`, `VKNonSingularCount` and `VKNonSingularStatement`,
together with the theorem `vk_non_singular : VKNonSingularStatement`, are
provided by the auxiliary modules under `ErdosDiscrepancy.Impl.VKNonSingularAux`
(chiefly `HenselBridge` for the definitions and `Assembly` for the theorem);
this file only imports the assembly module.

Statement source: Kevin Ford, *Vinogradov's integral and bounds for the
Riemann zeta function*, Proc. London Math. Soc. (3) 85 (2002), 565–633,
arXiv:1910.08209, Lemma 2.4 (p. 11), originally due to T. D. Wooley,
*A note on simultaneous congruences*, J. Number Theory 58 (1996) 288–297.

The proof route (see `docs/shared/notes/M02D6C2A1CBC_WOOLEY-plan.md`):

1. first-order Taylor expansion of multivariate polynomials (card `..._WOOLEYT`);
2. Matoušek's eliminant lemma, Lemma 9.3 (card `..._WOOLEYE`);
3. formal implicit function theorem over `PowerSeries K` (card `..._WOOLEYF`);
4. Hensel bridge: non-singular solutions mod `p^s` are in bijection with
   non-singular solutions mod `p` (card `..._WOOLEYH`);
5. perturbation bound over `ZMod p`: at most `∏ k_j` non-singular zeros
   (card `..._WOOLEYP`);
6. assembly, including the degenerate case `k_j = 0` (card `..._WOOLEYS`).

All declarations live in the flat namespace
`ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux`.
-/

noncomputable section

open scoped BigOperators Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

-- `VKJac`, `VKNonSingularCount`, `VKNonSingularStatement` (from `HenselBridge`)
-- and `vk_non_singular` (from `Assembly`) are available here through the import
-- above; they are re-exported unchanged to the counting-tools sink.

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
