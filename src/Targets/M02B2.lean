import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Impl.LogAveragedElliott.CMReduction.CMExt
import ErdosDiscrepancy.Impl.LogAveragedElliott.CMReduction.Factorization

open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Impl.LogAveragedElliott.CMReduction.CMExt
open ErdosDiscrepancy.Impl.LogAveragedElliott.CMReduction.Factorization

theorem verify_m02b2_factorization :
    (∀ (g : ℕ → ℂ) (n : ℕ), 1 ≤ n → g n = ∑ d ∈ n.divisors, cmExt g d * hFac g (n / d)) ∧
    (∀ g : ℕ → ℂ, g 1 = 1 → hFac g 1 = 1) ∧
    (∀ (g : ℕ → ℂ) (p : ℕ), Nat.Prime p → g 1 = 1 → hFac g p = 0) ∧
    (∀ (g : ℕ → ℂ) (p : ℕ) (j : ℕ), Nat.Prime p →
        hFac g (p ^ (j + 1)) = g (p ^ (j + 1)) - g p * g (p ^ j)) ∧
    (∀ (g : ℕ → ℂ), (∀ n : ℕ, 1 ≤ n → ‖g n‖ = 1) →
        ∀ (p : ℕ) (j : ℕ), Nat.Prime p → 2 ≤ j → ‖hFac g (p ^ j)‖ ≤ 2) ∧
    (∀ (g : ℕ → ℂ), (∀ n : ℕ, 1 ≤ n → ‖g n‖ = 1) →
        ∀ n : ℕ, 1 ≤ n → ‖hFac g n‖ ≤ (n : ℝ)) ∧
    (∀ (g : ℕ → ℂ), IsMultiplicative g → IsMultiplicative (hFac g)) :=
  ⟨fun g n hn => fac_conv g n hn, fun g hg1 => fac_apply_one g hg1,
    fun g p hp hg1 => fac_prime g p hp hg1,
    fun g p j hp => fac_prime_pow g p hp j,
    fun g hg p j hp hj => fac_norm_prime_pow g hg p hp j hj,
    fun g hg n hn => fac_norm_le g hg n hn, fun g hg => fac_mult g hg⟩
