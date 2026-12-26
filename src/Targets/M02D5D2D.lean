import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound.HalaszProp.Shiu.Prefix


noncomputable section
open scoped Classical BigOperators

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound

theorem verify_m02d5d2d :
    ∀ (z : ℝ) (n : ℕ), 1 ≤ z → 1 ≤ n →
      ∃ b d : ℕ,
        b ∣ n ∧ b * d = n ∧ 1 ≤ b ∧ (b : ℝ) ≤ z ∧
        (∀ p q : ℕ, p.Prime → p ∣ b → q.Prime → q ∣ d → p < q) ∧
        (d = 1 ∨ (b * (Nat.minFac d) ^ n.factorization (Nat.minFac d) > z ∧
                  Nat.Prime (Nat.minFac d) ∧ Nat.minFac d ∣ d ∧
                  ∀ q : ℕ, q.Prime → q ∣ d → Nat.minFac d ≤ q ∧
                    (Nat.minFac d) ^ n.factorization (Nat.minFac d) ∣ n)) :=
  ShiuAux.shiuPrefix_spec

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound
