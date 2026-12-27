import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound.HalaszProp.Shiu.RankinAux


noncomputable section
open scoped Classical BigOperators
open ErdosDiscrepancy.Specs.Statements

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound

theorem verify_m02d5d2c :
    (∀ z w δ : ℝ, 2 ≤ z → 2 ≤ w → 0 < δ → δ ≤ 1 →
      (((Finset.Icc 1 ⌊z⌋₊).filter
          (fun n : ℕ => ∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) ≤ w)).card : ℝ) ≤
        Real.exp (δ * Real.log z +
          (1 / δ) * ∑ p ∈ (Finset.Icc 2 ⌊w⌋₊).filter Nat.Prime, 1 / Real.log (p : ℝ))) ∧
    (∃ C : ℝ, 0 < C ∧
      ∀ (g : ℕ → ℝ),
        IsCompletelyMultiplicative (fun n => (g n : ℂ)) →
        (∀ n : ℕ, 1 ≤ n → 0 ≤ g n ∧ g n ≤ 1) →
        ∀ z : ℝ, 2 ≤ z →
          ∑ n ∈ Finset.Icc 1 ⌊z⌋₊, g n / (n : ℝ) ≤
            C * Real.exp (∑ p ∈ (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime, g p / (p : ℝ))) ∧
    (∃ C : ℝ, 0 < C ∧ ∃ z₀ : ℝ, 2 ≤ z₀ ∧
      ∀ (g : ℕ → ℝ),
        IsCompletelyMultiplicative (fun n => (g n : ℂ)) →
        (∀ n : ℕ, 1 ≤ n → 0 ≤ g n ∧ g n ≤ 1) →
        ∀ z r : ℝ, z₀ ≤ z → 2 ≤ r →
          r ≤ Real.log z / Real.log (Real.log z * Real.log (Real.log z)) →
          ∑ b ∈ ((Finset.Icc 1 ⌊z⌋₊).filter (fun b : ℕ =>
              z ^ ((1 : ℝ) / 2) ≤ (b : ℝ) ∧
              ∀ p : ℕ, p.Prime → p ∣ b → (p : ℝ) ≤ z ^ ((1 : ℝ) / r))),
            g b / (b : ℝ) ≤
            C * Real.exp (∑ p ∈ (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime, g p / (p : ℝ)) *
              Real.exp (-(r * Real.log r / 16))) :=
  ⟨ShiuAux.shiu_smooth_rankin, ShiuAux.shiu_smooth_recip_sum_le,
    ShiuAux.shiu_rough_recip_sum_le⟩

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound
