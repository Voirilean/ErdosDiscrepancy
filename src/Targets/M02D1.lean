import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.Defs

open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.Defs

theorem verify_m02d1_defs :
    (∀ η : ℝ, 0 < η → η < 1 / 6 →
      ∃ P₀ : ℝ, 10 < P₀ ∧
        ∀ (P₁ Q₁ X₀ : ℝ),
          P₀ ≤ P₁ → (Real.log Q₁) ^ (40 / η) ≤ P₁ → P₁ < Q₁ →
          Q₁ ≤ Real.exp (Real.sqrt (Real.log X₀)) →
          ValidIntervals η X₀ (mrtP P₁ Q₁) (mrtQ P₁ Q₁) (mrtJ P₁ Q₁ X₀)) ∧
    (∀ (P Q : ℕ → ℝ) (J d m : ℕ),
      1 ≤ d → (d : ℝ) < P 1 → (∀ j ∈ Finset.Icc 1 J, P 1 ≤ P j) →
      (HasTypicalFactors P Q J (d * m) ↔ HasTypicalFactors P Q J m)) ∧
    (∀ (g : ℕ → ℂ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t X : ℝ),
      pretentiousDist g χ t X =
        primeDist (fun n => g n * starRingEnd ℂ (χ (n : ZMod q))) t X) ∧
    (∀ (g : ℕ → ℂ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t X : ℝ),
      pretentiousDist g χ⁻¹ t X =
        primeDist (fun n => g n * χ (n : ZMod q)) t X) ∧
    (∀ (g : ℕ → ℂ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      IsCompletelyMultiplicative g →
      IsCompletelyMultiplicative (fun n => g n * χ (n : ZMod q))) ∧
    (∀ (g : ℕ → ℂ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      (∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ 1) →
      ∀ n : ℕ, 1 ≤ n → ‖g n * χ (n : ZMod q)‖ ≤ 1) :=
  ⟨mrt_intervals_valid, hasTypicalFactors_mul_of_lt,
    pretentiousDist_eq_primeDist_mul,
    pretentiousDist_inv_eq_primeDist_mul,
    isCompletelyMultiplicative_mul_dirichletChar,
    norm_mul_dirichletChar_le_one⟩
