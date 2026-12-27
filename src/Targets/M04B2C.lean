import ErdosDiscrepancy.Impl.BorweinChoiCoons.PrimeSums.PerronTwist.AbelPrimeSum
import ErdosDiscrepancy.Specs.Statements

open scoped BigOperators Classical
open ErdosDiscrepancy.Impl.BorweinChoiCoons.PrimeSums.PerronTwist

theorem verify_m04b2c_abel_prime_sum :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (r : ℕ) [NeZero r] (ψ : DirichletCharacter ℂ r) (τ : ℝ) (A B : ℕ),
        4 ≤ A → A ≤ B →
        (∀ X : ℕ, A ≤ X → X ≤ B →
          ‖∑ n ∈ Finset.Icc 1 X,
              (ArithmeticFunction.vonMangoldt n : ℂ) * ψ (n : ZMod r) *
                (n : ℂ) ^ (-(τ : ℂ) * Complex.I)‖ ≤
            (X : ℝ) / (Real.log (X : ℝ)) ^ 2) →
        ‖∑ p ∈ (Finset.Ioc A B).filter Nat.Prime,
            ψ (p : ZMod r) * (p : ℂ) ^ (-(τ : ℂ) * Complex.I) / (p : ℂ)‖ ≤ C :=
  twisted_prime_reciprocal_sum_le_of_chebyshev
