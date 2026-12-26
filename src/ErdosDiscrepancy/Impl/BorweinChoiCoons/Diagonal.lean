import ErdosDiscrepancy.Impl.BorweinChoiCoons.Basic
import ErdosDiscrepancy.Impl.BorweinChoiCoons.Diagonal.Reduction

/-!
# Contradiction from `(4.6)` (`§4` of `arXiv:1509.05363`)

Provides the exports required by `src/Targets/M04G.lean` and the downstream assembly `M04H`:
- `contra_q_one` (the degenerate case `q = 1`),
- `contra_false_uniform : ContraFalseUniform` (uniform threshold `H₀` depending only on `q`, `K'`),
- `contra_false` (derived from `contra_false_uniform` via `contra_false_of_uniform`).
-/

noncomputable section

open scoped BigOperators Classical
open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Impl.BorweinChoiCoons.Diagonal

namespace ErdosDiscrepancy.Impl.BorweinChoiCoons

/-- The degenerate case `q = 1` of `(4.6)` (`§4`, first paragraph after `\eqref{contra}`). -/
theorem contra_q_one {f : ℕ → ℂ} (hf : ∀ n : ℕ, f n = 1) {K' : ℝ} {H k : ℕ}
    (hH : 1 ≤ H) :
    (1 / ((1 ^ k : ℕ) : ℝ)) *
        ∑ a ∈ (Finset.Icc 1 (1 ^ k)).filter (fun a => GoodClass 1 k H a),
          (1 / (H : ℝ)) * ∑ H' ∈ Finset.Icc (H + 1) (2 * H),
              ‖∑ m ∈ Finset.Icc 1 H', f (a + m)‖ ^ 2
      ≤ K' →
      (H : ℝ) ^ 2 ≤ K' := by
  intro hle
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  have hfilt : (Finset.Icc 1 (1 ^ k)).filter (fun a => GoodClass 1 k H a) = {1} := by
    ext a
    simp [goodClass_one]
  rw [hfilt, one_pow, Nat.cast_one, div_one, one_mul, Finset.sum_singleton] at hle
  have hterm : ∀ H' ∈ Finset.Icc (H + 1) (2 * H),
      (H : ℝ) ^ 2 ≤ ‖∑ m ∈ Finset.Icc 1 H', f (1 + m)‖ ^ 2 := by
    intro H' hH'
    have hsum : ∑ m ∈ Finset.Icc 1 H', f (1 + m) = (H' : ℂ) := by
      simp_rw [hf, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
      have hH'1 : 1 ≤ H' := by have := (Finset.mem_Icc.mp hH').1; omega
      exact_mod_cast (by omega : H' + 1 - 1 = H')
    rw [hsum, Complex.norm_natCast]
    have hHH' : (H : ℝ) ≤ (H' : ℝ) := by
      exact_mod_cast (by have := (Finset.mem_Icc.mp hH').1; omega : H ≤ H')
    exact pow_le_pow_left₀ (Nat.cast_nonneg H) hHH' 2
  have hlow : (H : ℝ) ^ 2 ≤
      (1 / (H : ℝ)) * ∑ H' ∈ Finset.Icc (H + 1) (2 * H),
        ‖∑ m ∈ Finset.Icc 1 H', f (1 + m)‖ ^ 2 := by
    have hcard : ((Finset.Icc (H + 1) (2 * H)).card : ℝ) = (H : ℝ) := by
      rw [Nat.card_Icc]; exact_mod_cast (by omega : 2 * H + 1 - (H + 1) = H)
    calc (H : ℝ) ^ 2
        = (1 / (H : ℝ)) * ((H : ℝ) * (H : ℝ) ^ 2) := by
            rw [← mul_assoc, one_div_mul_cancel hHpos.ne', one_mul]
      _ = (1 / (H : ℝ)) * ∑ _H' ∈ Finset.Icc (H + 1) (2 * H), (H : ℝ) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard]
      _ ≤ (1 / (H : ℝ)) * ∑ H' ∈ Finset.Icc (H + 1) (2 * H),
            ‖∑ m ∈ Finset.Icc 1 H', f (1 + m)‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
  exact hlow.trans hle

/-- Uniform contradiction from `(4.6)` (used by downstream assembly card `M04H`). -/
theorem contra_false_uniform : ContraFalseUniform :=
  contra_false_uniform_impl

/-- Target signature `contra_false` for card `M04G`, derived from `contra_false_uniform`. -/
theorem contra_false {g : ℕ → ℂ} (hg : IsCompletelyMultiplicative g)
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
  contra_false_of_uniform contra_false_uniform hg hgunit χ hprim t hK'

end ErdosDiscrepancy.Impl.BorweinChoiCoons
