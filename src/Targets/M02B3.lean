import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Impl.LogAveragedElliott.CMReduction.CMExt
import ErdosDiscrepancy.Impl.LogAveragedElliott.CMReduction.Factorization
import ErdosDiscrepancy.Impl.LogAveragedElliott.CMReduction.EulerBound

open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Impl.LogAveragedElliott.CMReduction.CMExt
open ErdosDiscrepancy.Impl.LogAveragedElliott.CMReduction.Factorization
open ErdosDiscrepancy.Impl.LogAveragedElliott.CMReduction.EulerBound

theorem verify_m02b3_euler_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (g : ℕ → ℂ), IsMultiplicative g → (∀ n : ℕ, 1 ≤ n → ‖g n‖ = 1) →
      ∀ N : ℕ, ∑ d ∈ Finset.Icc 1 N, ‖hFac g d‖ / (d : ℝ) ^ ((2 : ℝ) / 3) ≤ C :=
  euler_bound
