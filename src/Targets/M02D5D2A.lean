import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound.HalaszProp.Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound.HalaszProp.Shiu.SelbergBound


noncomputable section
open scoped Classical BigOperators
open ErdosDiscrepancy.Specs.Statements

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound

theorem verify_m02d5d2a :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 0 ≤ X → ∀ Z : ℝ, 2 ≤ Z →
      (((Finset.Icc 1 ⌊X⌋₊).filter (fun n : ℕ => yRough Z n)).card : ℝ) ≤
        C * (X / Real.log Z + Z ^ 2) :=
  ShiuAux.shiu_selberg_bound

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound
