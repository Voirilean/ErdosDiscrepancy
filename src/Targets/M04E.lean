import ErdosDiscrepancy.Impl.BorweinChoiCoons.Basic
import ErdosDiscrepancy.Impl.BorweinChoiCoons.Equidistribution
import ErdosDiscrepancy.Specs.Statements

open scoped BigOperators Classical
open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Impl.BorweinChoiCoons

theorem verify_m04e_equidistribution {g : ℕ → ℂ} (hg : IsCompletelyMultiplicative g)
    (hgunit : ∀ n : ℕ, 1 ≤ n → ‖g n‖ = 1)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ)
    {X A : ℝ} {k : ℕ} (hX : 3 ≤ X) (hk : 1 ≤ k) (hA : 1 ≤ A)
    (hgap : pret1 (hFac g χ t) X ≤ A) :
    ∃ K₁ K₂ : ℝ, 0 < K₁ ∧ 0 ≤ K₂ ∧
      (∀ r : ℕ, r ∣ q ^ k → ∀ b : ℕ,
          ‖classSum (hFac g χ t) X r b
              - Complex.ofReal ((1 : ℝ) / (r : ℝ)) * classSum (hFac g χ t) X 1 1‖
            ≤ K₂ * Real.exp (Real.sqrt (Real.log (Real.log X)))) ∧
      K₁ * Real.log X ≤ ‖classSum (hFac g χ t) X 1 1‖ :=
  equidistribution hg hgunit χ t hX hk hA hgap