import ErdosDiscrepancy.Impl.BorweinChoiCoons.PrimeSums
import ErdosDiscrepancy.Specs.Statements

open scoped BigOperators Classical
open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Impl.BorweinChoiCoons

theorem verify_m04b_prime_sums (r : ℕ) [NeZero r] {δ ε : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (hε : 0 < ε) (hε2 : ε < 1 / 3) :
    ∃ c X₀ : ℝ, 0 < c ∧ 3 ≤ X₀ ∧
      ∀ Z : ℝ, X₀ ≤ Z →
        ∀ ψ : DirichletCharacter ℂ r, ∀ τ : ℝ,
          Z ^ δ ≤ |τ| → |τ| ≤ Z →
            c * Real.log (Real.log Z) ≤
              ∑ p ∈ (Finset.Ioc ⌊Real.exp ((Real.log Z) ^ (2 / 3 + ε))⌋₊ ⌊Z ^ δ⌋₊).filter
                Nat.Prime,
                (1 - (ψ p * (p : ℂ) ^ (-(τ : ℂ) * Complex.I)).re) / (p : ℝ) :=
  prime_sum_lower r hδ hδ2 hε hε2