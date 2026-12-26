import ErdosDiscrepancy.Impl.BorweinChoiCoons.Basic
import ErdosDiscrepancy.Impl.BorweinChoiCoons.GoodClasses
import ErdosDiscrepancy.Impl.BorweinChoiCoons.Contra
import ErdosDiscrepancy.Specs.Statements

open scoped BigOperators Classical
open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Impl.BorweinChoiCoons

theorem verify_m04f_contra {g : ℕ → ℂ} (hg : IsCompletelyMultiplicative g)
    (hgunit : ∀ n : ℕ, 1 ≤ n → ‖g n‖ = 1)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ)
    {X A K K₁ E : ℝ} {H k : ℕ}
    (hX : 3 ≤ X) (hH : 1 ≤ H) (hk : 1 ≤ k) (hA : 1 ≤ A) (hK : 0 ≤ K)
    (hK₁ : 0 < K₁) (hE : 0 ≤ E)
    (hgap : pret1 (hFac g χ t) X ≤ A)
    (hS : K₁ * Real.log X ≤ ‖classSum (hFac g χ t) X 1 1‖)
    (herr : ∀ r : ℕ, r ∣ q ^ k → ∀ b : ℕ,
        ‖classSum (hFac g χ t) X r b
            - Complex.ofReal ((1 : ℝ) / (r : ℝ)) * classSum (hFac g χ t) X 1 1‖ ≤ E)
    (hsize : (H : ℝ) ^ 2 * E ^ 2 * ((q ^ k : ℕ) : ℝ) ^ 3 ≤ Real.log X ^ 2)
    (hjock : (1 / (H : ℝ)) * ∑ H' ∈ Finset.Icc (H + 1) (2 * H),
        ∑ a ∈ (Finset.Icc 1 (q ^ k)).filter (fun a => GoodClass q k H a),
          ‖∑ m ∈ Finset.Icc 1 H',
              tildeChi g χ t (a + m) * classSum (hFac g χ t) X (q ^ k) (a + m)‖ ^ 2
        ≤ (4 * K + 4) * Real.log X ^ 2 / ((q ^ k : ℕ) : ℝ)) :
    (1 / ((q ^ k : ℕ) : ℝ)) *
        ∑ a ∈ (Finset.Icc 1 (q ^ k)).filter (fun a => GoodClass q k H a),
          (1 / (H : ℝ)) * ∑ H' ∈ Finset.Icc (H + 1) (2 * H),
              ‖∑ m ∈ Finset.Icc 1 H', tildeChi g χ t (a + m)‖ ^ 2
      ≤ (8 * K + 24) / K₁ ^ 2 :=
  contra_bound hg hgunit χ t hX hH hk hA hK hK₁ hE hgap hS herr hsize hjock