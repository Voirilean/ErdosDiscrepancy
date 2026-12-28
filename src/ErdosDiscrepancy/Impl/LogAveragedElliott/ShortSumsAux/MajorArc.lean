import ErdosDiscrepancy.Specs.MajorArcAux
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MajorArc.PropA3.Main
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MajorArc.ThmA2.Main
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MajorArc.MajorArcReduction.Main

/-!
# Major arc short exponential sum estimate (MRT App. A & §4, `d = 1`, card `M02D8`)

Assembles `MajorArcStatement` from the three parallel subcards:
- `M02D8A`: MRT Proposition A.3 (`PropA3Statement`);
- `M02D8B`: MRT Theorem A.2 from Proposition A.3 (`PropA3Statement → ThmA2Statement`);
- `M02D8C`: MRT §4 major arc reduction (`ThmA2Statement → MajorArcStatement`).
-/

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MajorArc

theorem major_arc_short_sum : MajorArcStatement :=
  MajorArcReduction.major_arc_from_thm_a2 (ThmA2.thm_a2_from_prop_a3 PropA3.prop_a3_bound)

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MajorArc
