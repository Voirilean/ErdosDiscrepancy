import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound.HalaszProp.Shiu.PrimeAux


noncomputable section
open scoped Classical BigOperators

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound

theorem verify_m02d5d2b :
    (∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 2 ≤ y →
      ∑ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ≤
        C * Real.log y) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 2 ≤ y →
      ∑ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime, 1 / Real.log (p : ℝ) ≤
        C * y / (Real.log y) ^ 2) ∧
    (∀ Y : ℝ, 1 ≤ Y → ∀ N : ℕ,
      ∑ n ∈ Finset.Ioc ⌊Y⌋₊ N, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 2 / Y) ∧
    (∀ N : ℕ, ∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1) ∧
    (∀ N : ℕ, ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1) :=
  ⟨ShiuAux.shiu_prime_log_div_sum_bound, ShiuAux.shiu_prime_inv_log_sum_bound,
    ShiuAux.shiu_inv_sq_tail_bound, ShiuAux.shiu_sum_inv_sq_le_one,
    ShiuAux.shiu_prime_inv_sq_le_one⟩

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound
