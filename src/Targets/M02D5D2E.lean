import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound.HalaszProp.Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound.HalaszProp.Shiu.MainLarge


noncomputable section
open scoped Classical BigOperators
open ErdosDiscrepancy.Specs.Statements

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound

theorem verify_m02d5d2e :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℝ, 2 ≤ X₀ ∧
      ∀ (g : ℕ → ℝ) (x : ℝ),
        IsCompletelyMultiplicative (fun n => (g n : ℂ)) →
        (∀ n : ℕ, 1 ≤ n → 0 ≤ g n ∧ g n ≤ 1) →
        X₀ ≤ x →
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, g n ≤
          C * (x / Real.log x) *
            Real.exp (∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime, g p / (p : ℝ)) :=
  ShiuAux.shiu_large

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound
