import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.PrimeExpSumPerron
import Mathlib
import ErdosDiscrepancy.Specs.Statements

noncomputable section
open scoped BigOperators Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-- MRT (A.5), large-shift prime exponential sum input: for every fixed `2/3 < θ < 1`,
`A > 0` and `η > 0`, and all large `X`, every real `τ` with `(log X)^20 ≤ |τ| ≤ A X`
satisfies `‖∑_{exp((log X)^θ) < p ≤ X} p^{-1+iτ}‖ ≤ η ∑_{2 ≤ p ≤ X} 1/p`. -/
def PrimeExpSumStatement : Prop :=
  ∀ θ A η : ℝ, (2 / 3 : ℝ) < θ → θ < 1 → 0 < A → 0 < η →
    ∃ X₀ : ℝ, 1 < X₀ ∧
      ∀ X τ : ℝ, X₀ ≤ X →
        (Real.log X) ^ (20 : ℝ) ≤ |τ| → |τ| ≤ A * X →
        ‖∑ p ∈ (Finset.Ioc ⌊Real.exp ((Real.log X) ^ θ)⌋₊ ⌊X⌋₊).filter Nat.Prime,
            (p : ℂ) ^ (-(1 : ℂ) + (τ : ℂ) * Complex.I)‖
          ≤ η * ∑ p ∈ (Finset.Icc 2 ⌊X⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)

/-- The large-shift prime exponential sum bound (MRT (A.5)): combine the
Vinogradov–Korobov zero-free region and logarithmic-derivative bound
(`vk_zero_free`, card `M02D6C2A`) with the twisted Perron / contour-shift
conversion (`prime_exp_sum_perron`, card `M02D6C2B`). -/
theorem prime_exp_sum_bound : PrimeExpSumStatement := by
  unfold PrimeExpSumStatement
  exact prime_exp_sum_perron vk_zero_free

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
