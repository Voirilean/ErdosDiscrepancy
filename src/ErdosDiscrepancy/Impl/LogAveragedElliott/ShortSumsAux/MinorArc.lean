import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MinorArc.Assembly

/-!
# Minor arc short exponential sum estimate (MRT §3, Proposition 2.4, `d = 1`)

Matomäki–Radziwiłł–Tao, arXiv:1503.05121v3, pp. 11–14. The proof is assembled in
`MinorArc/Assembly.lean` from the dyadic reduction, the fourth moment bound, the four-prime
representation bound and Vinogradov's lemma.
-/

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MinorArc

theorem minor_arc_short_sum : MinorArcStatement := minor_arc_assembly

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MinorArc
