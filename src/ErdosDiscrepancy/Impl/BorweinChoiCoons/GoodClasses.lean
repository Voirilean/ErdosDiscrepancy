import ErdosDiscrepancy.Impl.BorweinChoiCoons.GoodClasses.Lemmas

/-!
# Good residue classes and the estimate (4.4) of §4 (`arXiv:1509.05363`)

On a good class `a (mod q^k)` the values `χ̃(n + m)` do not depend on `n ≡ a`, so the weighted
second moment controls the class sums of `h` after Cauchy–Schwarz and a shift `n ↦ n - m`.
-/

noncomputable section

open scoped BigOperators Classical
open ErdosDiscrepancy.Specs.Statements

namespace ErdosDiscrepancy.Impl.BorweinChoiCoons

open GoodClasses

set_option maxHeartbeats 1600000 in
/-- The estimate (4.4) of §4 of `arXiv:1509.05363`. -/
theorem jock {g : ℕ → ℂ} (_hg : IsCompletelyMultiplicative g)
    (hgunit : ∀ n : ℕ, 1 ≤ n → ‖g n‖ = 1)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ)
    {X K : ℝ} {H k : ℕ}
    (hX : 3 ≤ X) (hH : 1 ≤ H) (hk : 1 ≤ k) (_hK : 0 ≤ K)
    (hkH : (H : ℝ) ≤ ((q ^ k : ℕ) : ℝ))
    (hHq : 16 * (H : ℝ) * ((q ^ k : ℕ) : ℝ) ≤ Real.log X)
    (hW : (1 / (H : ℝ)) * ∑ H' ∈ Finset.Icc (H + 1) (2 * H),
        Wsum (fun n => tildeChi g χ t n * hFac g χ t n) X H' ≤ K * Real.log X) :
    (1 / (H : ℝ)) * ∑ H' ∈ Finset.Icc (H + 1) (2 * H),
        ∑ a ∈ (Finset.Icc 1 (q ^ k)).filter (fun a => GoodClass q k H a),
          ‖∑ m ∈ Finset.Icc 1 H',
              tildeChi g χ t (a + m) * classSum (hFac g χ t) X (q ^ k) (a + m)‖ ^ 2
      ≤ (4 * K + 4) * Real.log X ^ 2 / ((q ^ k : ℕ) : ℝ) := by
  have hX1 : 1 < X := by linarith
  have hL : 0 < Real.log X := Real.log_pos hX1
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = q ^ k := ⟨_, rfl⟩
  rw [← hr] at hkH hHq ⊢
  have hr1 : 1 ≤ r := by
    rw [hr]; exact Nat.pos_of_ne_zero (pow_ne_zero _ (NeZero.ne q))
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr1
  have hHR : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hH0 : (0 : ℝ) < H := by linarith
  have h16 : 16 * (r : ℝ) ≤ Real.log X := by
    refine le_trans ?_ hHq
    have : (16 : ℝ) * 1 ≤ 16 * H := by linarith
    have := mul_le_mul_of_nonneg_right this hr0.le
    linarith
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hrL : (r : ℝ) + 1 ≤ Real.log X := by linarith
  have hsum : Summable (wt (1 + 1 / Real.log X)) := summable_logWeight hX1
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 1 + 1 / Real.log X := ⟨_, rfl⟩
  rw [← hs] at hsum
  have hs0 : 0 < s := by
    have : 0 < 1 / Real.log X := by positivity
    linarith
  obtain ⟨χt, hχt⟩ : ∃ χt : ℕ → ℂ, χt = tildeChi g χ t := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : ℕ → ℂ, h = hFac g χ t := ⟨_, rfl⟩
  have hχ1 : ∀ n : ℕ, 1 ≤ n → ‖χt n‖ = 1 := fun n hn => hχt ▸ tildeChi_norm_one hgunit χ t hn
  have hh1 : ∀ n : ℕ, 1 ≤ n → ‖h n‖ ≤ 1 := fun n hn => (hh ▸ hFac_norm_one hgunit χ t hn).le
  rw [← hχt, ← hh] at hW ⊢
  have hclass : ∀ b : ℕ, classSum h X r b =
      ∑' u : ℕ, if u % r = b % r then h u * (wt s u : ℂ) else 0 := by
    intro b
    unfold classSum
    refine tsum_congr fun u => ?_
    split_ifs
    · rw [wt, ← hs, Complex.ofReal_div, Complex.ofReal_one, mul_one_div]
    · rfl
  have hWs : ∀ H' : ℕ, Summable (fun n : ℕ =>
      wt s n * ‖∑ m ∈ Finset.Icc 1 H', χt (n + m) * h (n + m)‖ ^ 2) ∧
      Wsum (fun n => χt n * h n) X H' =
        ∑' n : ℕ, wt s n * ‖∑ m ∈ Finset.Icc 1 H', χt (n + m) * h (n + m)‖ ^ 2 := by
    intro H'
    have e : ∀ n : ℕ, ‖∑ m ∈ Finset.Icc 1 H', χt (n + m) * h (n + m)‖ ^ 2 / (n : ℝ) ^ s =
        wt s n * ‖∑ m ∈ Finset.Icc 1 H', χt (n + m) * h (n + m)‖ ^ 2 := by
      intro n
      rw [wt, one_div_mul_eq_div]
    have hf : ∀ n : ℕ, 1 ≤ n → ‖χt n * h n‖ ≤ 1 := by
      intro n hn
      rw [norm_mul, hχ1 n hn, one_mul]
      exact hh1 n hn
    constructor
    · have h1 := Wsum_summable hf hX1 H'
      rw [← hs] at h1
      exact h1.congr e
    · unfold Wsum
      rw [← hs]
      exact tsum_congr e
  -- the bound for a fixed length `H'` and a fixed good class `a`
  have hone : ∀ H' ∈ Finset.Icc (H + 1) (2 * H),
      ∀ a ∈ (Finset.Icc 1 r).filter (fun a => GoodClass q k H a),
      ‖∑ m ∈ Finset.Icc 1 H', χt (a + m) * classSum h X r (a + m)‖ ^ 2 ≤
        4 * Real.log X / r * (∑' n : ℕ, if n % r = a % r then
          wt s n * ‖∑ m ∈ Finset.Icc 1 H', χt (n + m) * h (n + m)‖ ^ 2 else 0) +
        128 * (H' : ℝ) ^ 2 := by
    intro H' hH' a ha
    rw [Finset.mem_Icc] at hH'
    rw [Finset.mem_filter, Finset.mem_Icc] at ha
    obtain ⟨⟨ha1, har⟩, hgood⟩ := ha
    obtain ⟨G, hG⟩ : ∃ G : ℕ → ℂ,
        G = fun n => ∑ m ∈ Finset.Icc 1 H', χt (a + m) * h (n + m) := ⟨_, rfl⟩
    obtain ⟨u, hu⟩ : ∃ u : ℕ → ℝ, u = fun n => if n % r = a % r then wt s n else 0 := ⟨_, rfl⟩
    have hu0 : ∀ n, 0 ≤ u n := fun n => by
      rw [hu]; dsimp only; split_ifs
      exacts [wt_nonneg _ _, le_rfl]
    have husum : Summable u := by
      refine Summable.of_nonneg_of_le hu0 (fun n => ?_) hsum
      rw [hu]; dsimp only; split_ifs
      exacts [le_rfl, wt_nonneg _ _]
    have hGle : ∀ n, ‖G n‖ ≤ H' := by
      intro n
      rw [hG]
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ 1 fun m hm => ?_).trans_eq (by simp)
      have hm1 := (Finset.mem_Icc.1 hm).1
      rw [norm_mul, hχ1 _ (by omega), one_mul]
      exact hh1 _ (by omega)
    have huG : Summable (fun n => u n * ‖G n‖ ^ 2) := by
      refine Summable.of_nonneg_of_le (fun n => mul_nonneg (hu0 n) (sq_nonneg _)) (fun n => ?_)
        (husum.mul_right ((H' : ℝ) ^ 2))
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hGle n) 2) (hu0 n)
    have huG1 : Summable (fun n => u n * ‖G n‖) := by
      refine Summable.of_nonneg_of_le (fun n => mul_nonneg (hu0 n) (norm_nonneg _)) (fun n => ?_)
        (husum.mul_right (H' : ℝ))
      exact mul_le_mul_of_nonneg_left (hGle n) (hu0 n)
    -- on the class, `χ̃ (n + m) = χ̃ (a + m)`
    have hRHS : (∑' n : ℕ, if n % r = a % r then
          wt s n * ‖∑ m ∈ Finset.Icc 1 H', χt (n + m) * h (n + m)‖ ^ 2 else 0) =
        ∑' n, u n * ‖G n‖ ^ 2 := by
      refine tsum_congr fun n => ?_
      rw [hu, hG]
      dsimp only
      split_ifs with hn
      · congr 3
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [Finset.mem_Icc] at hm
        congr 1
        rw [hχt]
        refine tildeChi_periodic χ t hk (by omega) (by omega) ?_ fun p hp => ?_
        · rw [← hr]; exact Nat.ModEq.add_right m hn
        · exact hgood p hp m (Finset.mem_Icc.2 ⟨hm.1, by omega⟩)
      · rw [zero_mul]
    obtain ⟨A, hA⟩ : ∃ A : ℕ → ℂ, A = fun m => ∑' n : ℕ,
        if n % r = a % r then h (n + m) * (wt s n : ℂ) else 0 := ⟨_, rfl⟩
    have hAsum : ∀ m ∈ Finset.Icc 1 H', Summable (fun n : ℕ =>
        χt (a + m) * (if n % r = a % r then h (n + m) * (wt s n : ℂ) else 0)) := by
      intro m hm
      refine Summable.mul_left _ (Summable.of_norm_bounded _ hsum fun n => ?_)
      have hm1 := (Finset.mem_Icc.1 hm).1
      split_ifs
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (wt_nonneg _ _)]
        exact mul_le_of_le_one_left (wt_nonneg _ _) (hh1 _ (by omega))
      · rw [norm_zero]; exact wt_nonneg _ _
    have hB : ∑ m ∈ Finset.Icc 1 H', χt (a + m) * A m = ∑' n, (u n : ℂ) * G n := by
      have h1 : ∀ m ∈ Finset.Icc 1 H', χt (a + m) * A m = ∑' n : ℕ,
          χt (a + m) * (if n % r = a % r then h (n + m) * (wt s n : ℂ) else 0) := by
        intro m _
        rw [hA, tsum_mul_left]
      rw [Finset.sum_congr rfl h1, ← tsum_sum hAsum]
      refine tsum_congr fun n => ?_
      rw [hu, hG]
      dsimp only
      split_ifs
      · rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => by ring
      · simp
    have hBle : ‖∑ m ∈ Finset.Icc 1 H', χt (a + m) * A m‖ ^ 2 ≤
        2 * Real.log X / r * ∑' n, u n * ‖G n‖ ^ 2 := by
      have h1 : ‖∑' n, (u n : ℂ) * G n‖ ≤ ∑' n, u n * ‖G n‖ := by
        refine tsum_of_norm_bounded huG1.hasSum fun n => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hu0 n)]
      rw [hB]
      refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
      refine (tsum_cauchy_schwarz hu0 (fun n => norm_nonneg _) husum huG).trans ?_
      refine mul_le_mul_of_nonneg_right ?_
        (tsum_nonneg fun n => mul_nonneg (hu0 n) (sq_nonneg _))
      rw [hu, hs]
      exact tsum_class_le hX1 ha1 har hrL
    have hdiff : ‖(∑ m ∈ Finset.Icc 1 H', χt (a + m) * classSum h X r (a + m)) -
        ∑ m ∈ Finset.Icc 1 H', χt (a + m) * A m‖ ≤ 8 * H' := by
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ 8 fun m hm => ?_).trans_eq
        (by rw [Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm])
      rw [Finset.mem_Icc] at hm
      rw [← mul_sub, norm_mul, hχ1 _ (by omega), one_mul, hclass, hA]
      have hmr : m ≤ 2 * r := by
        have : H ≤ r := by exact_mod_cast hkH
        omega
      exact shift_bound hh1 hs0 hsum hr1 hm.1 hmr
    rw [hRHS]
    obtain ⟨S, hS⟩ : ∃ S : ℂ,
        S = ∑ m ∈ Finset.Icc 1 H', χt (a + m) * classSum h X r (a + m) := ⟨_, rfl⟩
    obtain ⟨B, hBd⟩ : ∃ B : ℂ, B = ∑ m ∈ Finset.Icc 1 H', χt (a + m) * A m := ⟨_, rfl⟩
    rw [← hS, ← hBd] at hdiff
    rw [← hBd] at hBle
    rw [← hS]
    have h1 : ‖S‖ ≤ ‖B‖ + 8 * H' := by
      have := norm_le_norm_add_norm_sub' S B
      linarith
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 : (‖B‖ + 8 * (H' : ℝ)) ^ 2 ≤ 2 * ‖B‖ ^ 2 + 128 * (H' : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (‖B‖ - 8 * (H' : ℝ))]
    have e : 4 * Real.log X / r * ∑' n, u n * ‖G n‖ ^ 2 =
        2 * (2 * Real.log X / r * ∑' n, u n * ‖G n‖ ^ 2) := by ring
    linarith
  -- sum over the good classes
  have hlen : ∀ H' ∈ Finset.Icc (H + 1) (2 * H),
      ∑ a ∈ (Finset.Icc 1 r).filter (fun a => GoodClass q k H a),
        ‖∑ m ∈ Finset.Icc 1 H', χt (a + m) * classSum h X r (a + m)‖ ^ 2 ≤
      4 * Real.log X / r * Wsum (fun n => χt n * h n) X H' + 512 * (H : ℝ) ^ 2 * r := by
    intro H' hH'
    refine (Finset.sum_le_sum (hone H' hH')).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    obtain ⟨hs1, hs2⟩ := hWs H'
    rw [hs2]
    obtain ⟨v, hv⟩ : ∃ v : ℕ → ℝ, v = fun n =>
        wt s n * ‖∑ m ∈ Finset.Icc 1 H', χt (n + m) * h (n + m)‖ ^ 2 := ⟨_, rfl⟩
    have hv0 : ∀ n, 0 ≤ v n := fun n => by
      rw [hv]; exact mul_nonneg (wt_nonneg _ _) (sq_nonneg _)
    have hvs : Summable v := hv ▸ hs1
    have hva : ∀ a : ℕ, Summable (fun n => if n % r = a % r then v n else 0) := by
      intro a
      refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hvs
      · split_ifs
        exacts [hv0 n, le_rfl]
      · split_ifs
        exacts [le_rfl, hv0 n]
    have h1 : ∑ a ∈ (Finset.Icc 1 r).filter (fun a => GoodClass q k H a),
        (∑' n : ℕ, if n % r = a % r then
          wt s n * ‖∑ m ∈ Finset.Icc 1 H', χt (n + m) * h (n + m)‖ ^ 2 else 0) ≤
        ∑' n : ℕ, wt s n * ‖∑ m ∈ Finset.Icc 1 H', χt (n + m) * h (n + m)‖ ^ 2 := by
      have e : ∀ n, wt s n * ‖∑ m ∈ Finset.Icc 1 H', χt (n + m) * h (n + m)‖ ^ 2 = v n :=
        fun n => by rw [hv]
      simp only [e]
      rw [← tsum_sum fun a _ => hva a]
      refine tsum_le_tsum (fun n => ?_) (summable_sum fun a _ => hva a) hvs
      rw [← Finset.sum_filter]
      have hcard : (((Finset.Icc 1 r).filter (fun a => GoodClass q k H a)).filter
          (fun a => n % r = a % r)).card ≤ 1 := by
        refine Finset.card_le_one.2 fun a ha b hb => ?_
        simp only [Finset.mem_filter, Finset.mem_Icc] at ha hb
        have hab : a % r = b % r := ha.2.symm.trans hb.2
        have key : ∀ c : ℕ, 1 ≤ c → c ≤ r → (c - 1) % r = c - 1 :=
          fun c h1 h2 => Nat.mod_eq_of_lt (by omega)
        have h3 : (a - 1) ≡ (b - 1) [MOD r] := by
          refine Nat.ModEq.add_right_cancel' 1 ?_
          rw [Nat.sub_add_cancel ha.1.1.1, Nat.sub_add_cancel hb.1.1.1]
          exact hab
        unfold Nat.ModEq at h3
        rw [key a ha.1.1.1 ha.1.1.2, key b hb.1.1.1 hb.1.1.2] at h3
        omega
      refine (Finset.sum_le_card_nsmul _ _ (v n) fun _ _ => le_rfl).trans ?_
      refine (nsmul_le_nsmul_left (hv0 n) hcard).trans_eq (one_nsmul _)
    have h2 : ∑ _a ∈ (Finset.Icc 1 r).filter (fun a => GoodClass q k H a), 128 * (H' : ℝ) ^ 2 ≤
        512 * (H : ℝ) ^ 2 * r := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have h3 : (((Finset.Icc 1 r).filter (fun a => GoodClass q k H a)).card : ℝ) ≤ r := by
        exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp)
      have h4 : (H' : ℝ) ≤ 2 * H := by exact_mod_cast (Finset.mem_Icc.1 hH').2
      have h5 : (H' : ℝ) ^ 2 ≤ (2 * (H : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h4 2
      refine (mul_le_mul h3 (show 128 * (H' : ℝ) ^ 2 ≤ 512 * (H : ℝ) ^ 2 by nlinarith)
        (by positivity) hr0.le).trans_eq (mul_comm _ _)
    exact add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity)) h2
  have htot := Finset.sum_le_sum hlen
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    at htot
  have hcardH : 2 * H + 1 - (H + 1) = H := by omega
  rw [hcardH] at htot
  have h1 := mul_le_mul_of_nonneg_left htot (show (0 : ℝ) ≤ 1 / H by positivity)
  refine h1.trans ?_
  have e : 1 / (H : ℝ) * (4 * Real.log X / r *
        ∑ H' ∈ Finset.Icc (H + 1) (2 * H), Wsum (fun n => χt n * h n) X H' +
        (H : ℝ) * (512 * (H : ℝ) ^ 2 * r)) =
      4 * Real.log X / r * (1 / (H : ℝ) *
        ∑ H' ∈ Finset.Icc (H + 1) (2 * H), Wsum (fun n => χt n * h n) X H') +
        512 * (H : ℝ) ^ 2 * r := by
    field_simp
    ring
  rw [e]
  have h2 := mul_le_mul_of_nonneg_left hW (show (0 : ℝ) ≤ 4 * Real.log X / r by positivity)
  have h3 : 512 * (H : ℝ) ^ 2 * r ≤ 4 * Real.log X ^ 2 / r := by
    rw [le_div_iff₀ hr0]
    have h4 : 0 ≤ 16 * (H : ℝ) * r := by positivity
    have h5 := mul_le_mul hHq hHq h4 hL.le
    nlinarith [sq_nonneg ((H : ℝ) * r)]
  have e2 : (4 * K + 4) * Real.log X ^ 2 / r =
      4 * Real.log X / r * (K * Real.log X) + 4 * Real.log X ^ 2 / r := by
    ring
  rw [e2]
  linarith

end ErdosDiscrepancy.Impl.BorweinChoiCoons
