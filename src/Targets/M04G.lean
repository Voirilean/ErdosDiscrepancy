import ErdosDiscrepancy.Impl.BorweinChoiCoons.Basic
import ErdosDiscrepancy.Impl.BorweinChoiCoons.Diagonal
import ErdosDiscrepancy.Specs.Statements

open scoped BigOperators Classical
open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Impl.BorweinChoiCoons

theorem verify_m04g_contra_q_one {f : ℕ → ℂ} (hf : ∀ n : ℕ, f n = 1) {K' : ℝ} {H k : ℕ}
    (hH : 1 ≤ H) :
    (1 / ((1 ^ k : ℕ) : ℝ)) *
        ∑ a ∈ (Finset.Icc 1 (1 ^ k)).filter (fun a => GoodClass 1 k H a),
          (1 / (H : ℝ)) * ∑ H' ∈ Finset.Icc (H + 1) (2 * H),
              ‖∑ m ∈ Finset.Icc 1 H', f (a + m)‖ ^ 2
      ≤ K' →
      (H : ℝ) ^ 2 ≤ K' :=
  fun h => contra_q_one hf hH h

theorem verify_m04g_contra_false {g : ℕ → ℂ} (hg : IsCompletelyMultiplicative g)
    (hgunit : ∀ n : ℕ, 1 ≤ n → ‖g n‖ = 1)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive) (t : ℝ)
    {K' : ℝ} (hK' : 0 ≤ K') :
    ∃ H₀ : ℕ, 1 ≤ H₀ ∧ ∀ H k : ℕ, ∀ X : ℝ,
      H₀ ≤ H → 1 ≤ k → 3 ≤ X →
      2 * (H : ℝ) * (q : ℝ) ≤ (2 ^ k : ℝ) →
      4 * (H : ℝ) ≤ ((q ^ k : ℕ) : ℝ) →
      (1 / ((q ^ k : ℕ) : ℝ)) *
          ∑ a ∈ (Finset.Icc 1 (q ^ k)).filter (fun a => GoodClass q k H a),
            (1 / (H : ℝ)) * ∑ H' ∈ Finset.Icc (H + 1) (2 * H),
                ‖∑ m ∈ Finset.Icc 1 H', tildeChi g χ t (a + m)‖ ^ 2
        ≤ K' →
      False :=
  contra_false hg hgunit χ hprim t hK'