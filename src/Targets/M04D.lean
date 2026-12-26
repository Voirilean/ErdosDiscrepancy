import ErdosDiscrepancy.Impl.BorweinChoiCoons.Basic
import ErdosDiscrepancy.Impl.BorweinChoiCoons.GoodClasses
import ErdosDiscrepancy.Specs.Statements

open scoped BigOperators Classical
open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Impl.BorweinChoiCoons

theorem verify_m04d_jock {g : ℕ → ℂ} (hg : IsCompletelyMultiplicative g)
    (hgunit : ∀ n : ℕ, 1 ≤ n → ‖g n‖ = 1)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ)
    {X K : ℝ} {H k : ℕ}
    (hX : 3 ≤ X) (hH : 1 ≤ H) (hk : 1 ≤ k) (hK : 0 ≤ K)
    (hkH : (H : ℝ) ≤ ((q ^ k : ℕ) : ℝ))
    (hHq : 16 * (H : ℝ) * ((q ^ k : ℕ) : ℝ) ≤ Real.log X)
    (hW : (1 / (H : ℝ)) * ∑ H' ∈ Finset.Icc (H + 1) (2 * H),
        Wsum (fun n => tildeChi g χ t n * hFac g χ t n) X H' ≤ K * Real.log X) :
    (1 / (H : ℝ)) * ∑ H' ∈ Finset.Icc (H + 1) (2 * H),
        ∑ a ∈ (Finset.Icc 1 (q ^ k)).filter (fun a => GoodClass q k H a),
          ‖∑ m ∈ Finset.Icc 1 H',
              tildeChi g χ t (a + m) * classSum (hFac g χ t) X (q ^ k) (a + m)‖ ^ 2
      ≤ (4 * K + 4) * Real.log X ^ 2 / ((q ^ k : ℕ) : ℝ) :=
  jock hg hgunit χ t hX hH hk hK hkH hHq hW