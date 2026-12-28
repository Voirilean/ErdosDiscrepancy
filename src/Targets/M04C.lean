import ErdosDiscrepancy.Impl.BorweinChoiCoons.Basic
import ErdosDiscrepancy.Impl.BorweinChoiCoons.PrimeSums
import ErdosDiscrepancy.Impl.BorweinChoiCoons.TBound
import ErdosDiscrepancy.Specs.Statements

open scoped BigOperators Classical
open MeasureTheory
open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Impl.BorweinChoiCoons

universe u

theorem verify_m04c_t_bound {g : ℕ → ℂ} (hg : IsCompletelyMultiplicative g)
    (hgunit : ∀ n : ℕ, 1 ≤ n → ‖g n‖ = 1)
    {q q' r : ℕ} [NeZero q] [NeZero q'] [NeZero r]
    (χ : DirichletCharacter ℂ q) (χ' : DirichletCharacter ℂ q')
    (hrq : q ∣ r) (hrq' : q' ∣ r)
    {δ A : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (hA : 1 ≤ A) :
    ∃ X₁ : ℝ, 3 ≤ X₁ ∧ ∀ X : ℝ, X₁ ≤ X → ∀ t t' : ℝ,
      |t'| ≤ A * X ^ δ → |t| ≤ A * X →
      pretentiousDist g χ' t' (X ^ δ) ≤ A →
      pretentiousDist g χ t X ≤ A →
      |t| ≤ (A + 1) * X ^ δ :=
  t_bound hg hgunit χ χ' hrq hrq' hδ hδ2 hA

theorem verify_m04c_weighted_moment {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (g : Ω → ℕ → ℂ)
    (hgmeas : ∀ n : ℕ, 1 ≤ n → Measurable (fun ω => g ω n))
    (hgunit : ∀ (ω : Ω) (n : ℕ), 1 ≤ n → ‖g ω n‖ = 1)
    (hgcm : ∀ᵐ ω ∂μ, IsCompletelyMultiplicative (g ω))
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ)
    {A C X δ ε : ℝ} {H : ℕ}
    (hA : 0 ≤ A) (hC : 0 < C) (hX : 3 ≤ X) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (hε : 0 < ε) (hε2 : ε < 1) (hH : 1 ≤ H)
    (hδH : (H : ℝ) ^ 2 * δ ≤ 1) (hHA : (H : ℝ) ^ 2 * A ≤ X ^ δ)
    (hXH : (H : ℝ) ^ 2 ≤ Real.log X)
    (ht : |t| ≤ A * X ^ δ)
    (hL2 : ∀ n : ℕ, 1 ≤ n → ∫ ω, ‖∑ j ∈ Finset.Icc 1 n, g ω j‖ ^ 2 ∂μ ≤ C ^ 2) :
    ∃ E : Set Ω, MeasurableSet E ∧ μ Eᶜ ≤ ENNReal.ofReal ε ∧
      ∀ ω ∈ E,
        (1 / (H : ℝ)) * ∑ H' ∈ Finset.Icc (H + 1) (2 * H),
            Wsum (fun n => tildeChi (g ω) χ t n * hFac (g ω) χ t n) X H'
          ≤ ((32 * C ^ 2 + 96) / ε) * Real.log X :=
  weighted_moment μ g hgmeas hgunit hgcm χ t hA hC hX hδ hδ2 hε hε2 hH hδH hHA hXH ht hL2