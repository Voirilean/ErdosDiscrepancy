import Mathlib
import ErdosDiscrepancy.Specs.Statements

noncomputable section
open scoped BigOperators Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-- MRT (A.5), large-shift case: for `(log X)^20 < |α| ≤ 2 X` and `0 < ε < 1/4`,
the weighted cosine lower bound on `Y < p ≤ X`, `Y = exp((log X)^(2/3+ε))`. -/
def LargeShiftStatement : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 4 →
    ∃ C X_min : ℝ, 0 < C ∧ 1 < X_min ∧
      ∀ X α : ℝ, X_min ≤ X →
        (Real.log X) ^ (20 : ℝ) < |α| → |α| ≤ 2 * X →
        (1 - 2 / Real.pi) *
            Real.log (Real.log X / (Real.log X) ^ ((2 / 3 : ℝ) + ε)) - C ≤
          ∑ p ∈ (Finset.Ioc ⌊Real.exp ((Real.log X) ^ ((2 / 3 : ℝ) + ε))⌋₊ ⌊X⌋₊).filter Nat.Prime,
            (1 - |Real.cos (α * Real.log (p : ℝ) / 2)|) / (p : ℝ)

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
