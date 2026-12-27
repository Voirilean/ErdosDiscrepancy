import ErdosDiscrepancy.Impl.BorweinChoiCoons.PrimeSums.PerronTwist.TwistedPerron
import ErdosDiscrepancy.Specs.Statements

open scoped BigOperators Classical
open ErdosDiscrepancy.Impl.BorweinChoiCoons.PrimeSums.PerronTwist

theorem verify_m04b2a_twisted_perron :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (τ : ℝ) (X : ℕ) (T : ℝ),
        2 ≤ X → 2 ≤ T →
        ‖(∑ n ∈ Finset.Icc 1 X,
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q) *
              (n : ℂ) ^ (-(τ : ℂ) * Complex.I)) -
          (1 / (2 * (Real.pi : ℂ))) *
            ∫ t in (-T)..T,
              (-(deriv (DirichletCharacter.LFunction χ)
                  (((1 + 1 / Real.log (X : ℝ) : ℝ) : ℂ) + ((t + τ : ℝ) : ℂ) * Complex.I) /
                DirichletCharacter.LFunction χ
                  (((1 + 1 / Real.log (X : ℝ) : ℝ) : ℂ) + ((t + τ : ℝ) : ℂ) * Complex.I))) *
                (X : ℂ) ^ (((1 + 1 / Real.log (X : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
                (((1 + 1 / Real.log (X : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C * ((X : ℝ) * Real.log ((X : ℝ) * T) ^ 2 / T + Real.log (X : ℝ)) :=
  perron_truncated_vonMangoldt_char_twist
