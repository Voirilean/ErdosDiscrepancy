import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Impl.LogAveragedElliott.CMReduction.ClassSum

open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Impl.LogAveragedElliott.CMReduction.ClassSum

theorem verify_m02b5_class_bound :
    ∀ (g₁ g₂ : ℕ → ℂ), (∀ n : ℕ, 1 ≤ n → ‖g₁ n‖ = 1) → (∀ n : ℕ, 1 ≤ n → ‖g₂ n‖ = 1) →
      ∀ Apre ε : ℝ, 1 < Apre → 0 < ε →
        ClassBoundHyp g₁ g₂ Apre ε → ClassBoundConclusion g₁ g₂ Apre ε :=
  fun g₁ g₂ hu₁ hu₂ Apre ε hApre hε hyp => class_bound g₁ g₂ hu₁ hu₂ Apre ε hApre hε hyp
