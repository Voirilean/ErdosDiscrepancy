import ErdosDiscrepancy.Impl.BorweinChoiCoons.Basic
import ErdosDiscrepancy.Impl.BorweinChoiCoons.Contra.Weighted

/-!
# From (4.4) to (4.6) in §4 of Tao, "The Erdős discrepancy problem" (arXiv:1509.05363)

The equidistribution statement turns the class sums of `h` into `S / q^k` plus an error, so the
estimate (4.4) for the sums weighted by class sums bounds the plain sums of `χ̃`.
-/

open scoped BigOperators Classical
open ErdosDiscrepancy.Specs.Statements

namespace ErdosDiscrepancy.Impl.BorweinChoiCoons

theorem contra_bound {g : ℕ → ℂ} (_hg : IsCompletelyMultiplicative g)
    (hgunit : ∀ n : ℕ, 1 ≤ n → ‖g n‖ = 1)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ)
    {X A K K₁ E : ℝ} {H k : ℕ}
    (hX : 3 ≤ X) (hH : 1 ≤ H) (_hk : 1 ≤ k) (_hA : 1 ≤ A) (_hK : 0 ≤ K)
    (hK₁ : 0 < K₁) (hE : 0 ≤ E)
    (_hgap : pret1 (hFac g χ t) X ≤ A)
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
      ≤ (8 * K + 24) / K₁ ^ 2 := by
  have hr0 : 0 < q ^ k := Nat.pos_of_ne_zero (pow_ne_zero _ (NeZero.ne q))
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = q ^ k := ⟨_, rfl⟩
  rw [← hr] at hsize hjock herr hr0 ⊢
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr0
  have hr' : (0 : ℝ) < r := by linarith
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hHR : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hH' : (0 : ℝ) < H := by linarith
  set G := (Finset.Icc 1 r).filter (fun a => GoodClass q k H a) with hG
  set I := Finset.Icc (H + 1) (2 * H) with hI
  set S := classSum (hFac g χ t) X 1 1 with hSdef
  set T : ℕ → ℕ → ℝ := fun a H' => ‖∑ m ∈ Finset.Icc 1 H',
    tildeChi g χ t (a + m) * classSum (hFac g χ t) X r (a + m)‖ ^ 2 with hT
  set C : ℝ := (r : ℝ) ^ 2 / (K₁ ^ 2 * Real.log X ^ 2) with hC
  set D : ℝ := 8 * (H : ℝ) ^ 2 * E ^ 2 with hD
  have hC0 : 0 ≤ C := by positivity
  have hD0 : 0 ≤ D := by positivity
  have key : ∀ a ∈ G, ∀ H' ∈ I,
      ‖∑ m ∈ Finset.Icc 1 H', tildeChi g χ t (a + m)‖ ^ 2 ≤ C * (2 * T a H' + D) := by
    intro a _ H' hH'I
    have h1 : ∀ m ∈ Finset.Icc 1 H', ‖tildeChi g χ t (a + m)‖ = 1 := fun m hm =>
      tildeChi_norm_one hgunit χ t (by have := (Finset.mem_Icc.mp hm).1; omega)
    have h2 : ∀ m ∈ Finset.Icc 1 H', ‖classSum (hFac g χ t) X r (a + m)
        - Complex.ofReal ((1 : ℝ) / (r : ℝ)) * S‖ ≤ E := fun m _ => herr r dvd_rfl (a + m)
    have h3 := norm_sq_mul_le_of_weighted (Finset.Icc 1 H')
      (fun m => tildeChi g χ t (a + m)) (fun m => classSum (hFac g χ t) X r (a + m))
      (Complex.ofReal ((1 : ℝ) / (r : ℝ)) * S) E h1 h2
    have hcard : (Finset.Icc 1 H').card = H' := by
      rw [Nat.card_Icc]
      omega
    have hnc : ‖Complex.ofReal ((1 : ℝ) / (r : ℝ)) * S‖ = ‖S‖ / r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), one_div_mul_eq_div]
    rw [hcard, hnc] at h3
    have hH'2 : (H' : ℝ) ≤ 2 * H := by exact_mod_cast (Finset.mem_Icc.mp hH'I).2
    have hb : 2 * ((H' : ℝ) * E) ^ 2 ≤ D := by
      have h4 : (H' : ℝ) * E ≤ 2 * H * E := mul_le_mul_of_nonneg_right hH'2 hE
      have h5 := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg H') hE) h4 2
      rw [hD]
      nlinarith
    have hlow : (K₁ * Real.log X / r) ^ 2 ≤ (‖S‖ / r) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hS hr'.le) 2
    have h6 : (K₁ * Real.log X / r) ^ 2 *
        ‖∑ m ∈ Finset.Icc 1 H', tildeChi g χ t (a + m)‖ ^ 2 ≤ 2 * T a H' + D := by
      refine (mul_le_mul_of_nonneg_right hlow (sq_nonneg _)).trans (h3.trans ?_)
      exact add_le_add le_rfl hb
    have h7 : C * (K₁ * Real.log X / r) ^ 2 = 1 := by
      rw [hC]
      have := hK₁.ne'
      have := hL.ne'
      have := hr'.ne'
      field_simp
      ring
    have h8 := mul_le_mul_of_nonneg_left h6 hC0
    rwa [← mul_assoc, h7, one_mul] at h8
  have hcI : ((I.card : ℕ) : ℝ) = H := by
    have h : I.card = H := by
      rw [hI, Nat.card_Icc]
      omega
    rw [h]
  have h1 : ∀ a, (1 / (H : ℝ)) * ∑ H' ∈ I, C * (2 * T a H' + D) =
      C * (2 * ((1 / (H : ℝ)) * ∑ H' ∈ I, T a H') + D) := by
    intro a
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul, hcI]
    have := hH'.ne'
    field_simp
    exact Or.inl (mul_comm _ _)
  have hsum : ∑ a ∈ G, (1 / (H : ℝ)) * ∑ H' ∈ I,
        ‖∑ m ∈ Finset.Icc 1 H', tildeChi g χ t (a + m)‖ ^ 2
      ≤ C * (2 * ((1 / (H : ℝ)) * ∑ H' ∈ I, ∑ a ∈ G, T a H') + (G.card : ℝ) * D) := by
    have h2 : ∑ a ∈ G, (1 / (H : ℝ)) * ∑ H' ∈ I,
          ‖∑ m ∈ Finset.Icc 1 H', tildeChi g χ t (a + m)‖ ^ 2
        ≤ ∑ a ∈ G, (1 / (H : ℝ)) * ∑ H' ∈ I, C * (2 * T a H' + D) :=
      Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun H' hH'I => key a ha H' hH'I) (by positivity)
    refine h2.trans (le_of_eq ?_)
    rw [Finset.sum_congr rfl fun a _ => h1 a, ← Finset.mul_sum, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm, Finset.sum_const, nsmul_eq_mul]
  have hcard : (G.card : ℝ) ≤ r := by
    have h : G.card ≤ r := by
      refine (Finset.card_filter_le _ _).trans ?_
      rw [Nat.card_Icc]
      omega
    exact_mod_cast h
  have hfin : C * (2 * ((1 / (H : ℝ)) * ∑ H' ∈ I, ∑ a ∈ G, T a H') + (G.card : ℝ) * D)
      ≤ C * (2 * ((4 * K + 4) * Real.log X ^ 2 / r) + (r : ℝ) * D) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hC0
    · exact mul_le_mul_of_nonneg_left hjock (by norm_num)
    · exact mul_le_mul_of_nonneg_right hcard hD0
  have htot := mul_le_mul_of_nonneg_left (hsum.trans hfin)
    (show (0 : ℝ) ≤ 1 / (r : ℝ) by positivity)
  refine htot.trans ?_
  have hE2 : (H : ℝ) ^ 2 * E ^ 2 * (r : ℝ) ^ 2 ≤ Real.log X ^ 2 := by
    refine le_trans ?_ hsize
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hrR (by norm_num)) (by positivity)
  have heq : (1 / (r : ℝ)) * (C * (2 * ((4 * K + 4) * Real.log X ^ 2 / r) + (r : ℝ) * D)) =
      (8 * K + 8) / K₁ ^ 2 +
        8 * ((H : ℝ) ^ 2 * E ^ 2 * (r : ℝ) ^ 2) / Real.log X ^ 2 / K₁ ^ 2 := by
    rw [hC, hD]
    have := hK₁.ne'
    have := hL.ne'
    have := hr'.ne'
    field_simp
    ring
  have hle : 8 * ((H : ℝ) ^ 2 * E ^ 2 * (r : ℝ) ^ 2) / Real.log X ^ 2 ≤ 8 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  rw [heq]
  have h9 := div_le_div_of_nonneg_right hle (sq_nonneg K₁)
  have h10 : (8 * K + 8) / K₁ ^ 2 + 8 / K₁ ^ 2 ≤ (8 * K + 24) / K₁ ^ 2 := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg K₁)
  exact (add_le_add le_rfl h9).trans h10

end ErdosDiscrepancy.Impl.BorweinChoiCoons
