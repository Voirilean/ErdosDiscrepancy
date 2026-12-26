import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Impl.LogAveragedElliott.CMReduction.CMExt

open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Impl.LogAveragedElliott.CMReduction.CMExt

theorem verify_m02b1_cm_ext :
    (∀ g : ℕ → ℂ, IsCompletelyMultiplicative (cmExt g)) ∧
    (∀ (g : ℕ → ℂ) (p : ℕ), Nat.Prime p → cmExt g p = g p) ∧
    (∀ (g : ℕ → ℂ), (∀ n : ℕ, 1 ≤ n → ‖g n‖ = 1) → ∀ n : ℕ, 1 ≤ n → ‖cmExt g n‖ = 1) ∧
    (∀ (g : ℕ → ℂ) (q : ℕ) (χ : DirichletCharacter ℂ q) (t X : ℝ),
        pretentiousDist (cmExt g) χ t X = pretentiousDist g χ t X) :=
  ⟨cmExt_isCompletelyMultiplicative, fun g p hp => cmExt_prime g p hp,
    fun g hg n hn => cmExt_norm g hg n hn, fun g q χ t X => cmExt_pretentiousDist g q χ t X⟩
