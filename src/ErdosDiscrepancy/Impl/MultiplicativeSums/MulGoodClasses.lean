import Mathlib
import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Impl.BorweinChoiCoons.Basic
import ErdosDiscrepancy.Impl.BorweinChoiCoons.GoodClasses.Lemmas
import ErdosDiscrepancy.Impl.BorweinChoiCoons.Contra.Weighted
import ErdosDiscrepancy.Impl.MultiplicativeSums.Basic

/-!
# Good-class estimates `(4.4)` and `(4.6)` for multiplicative functions (`M05`)

Generalises `BorweinChoiCoons.jock` and `BorweinChoiCoons.contra_bound` to any pair `(χt, h)`
where `χt` is periodic modulo `r` on a set `G ⊆ [1, r]` of good residue classes, and proves
periodicity of `mulTildeChi f χ` (and `chi2 * mulTildeChi f χ`) on good classes.
-/

noncomputable section

open scoped BigOperators Classical
open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Impl.BorweinChoiCoons
open ErdosDiscrepancy.Impl.BorweinChoiCoons.GoodClasses

namespace ErdosDiscrepancy.Impl.MultiplicativeSums

/-! ### Periodicity of `mulTildeChi` on good residue classes -/

/-- On a good residue class `M` mod `q ^ k` (`¬ p ^ k ∣ M` for all primes `p ∣ q`),
`mulTildeChi f χ N = mulTildeChi f χ M` whenever `N ≡ M [MOD q ^ k]`. -/
lemma mulTildeChi_periodic {f : ℕ → ℤ} {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {k M N : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hmod : N ≡ M [MOD q ^ k]) (hgood : ∀ p ∈ q.primeFactors, ¬ p ^ k ∣ M) :
    mulTildeChi f χ N = mulTildeChi f χ M := by
  have hq0 : q ≠ 0 := NeZero.ne q
  have hqk : q ^ k ≠ 0 := pow_ne_zero _ hq0
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = Nat.gcd M (q ^ k) := ⟨_, rfl⟩
  have hd0 : d ≠ 0 := hd ▸ Nat.gcd_ne_zero_right hqk
  have hdq : d * q ∣ q ^ k := by
    rw [← Nat.factorization_le_iff_dvd (mul_ne_zero hd0 hq0) hqk]
    intro p
    rw [Nat.factorization_mul hd0 hq0, Finsupp.add_apply, hd,
      Nat.factorization_gcd (by omega) hqk, Finsupp.inf_apply, Nat.factorization_pow,
      Finsupp.smul_apply, smul_eq_mul]
    by_cases hp : p ∈ q.primeFactors
    · have hpp := Nat.prime_of_mem_primeFactors hp
      have h1 : M.factorization p < k := by
        by_contra h
        exact hgood p hp ((Nat.Prime.pow_dvd_iff_le_factorization hpp (by omega)).2 (not_lt.1 h))
      have h2 : 1 ≤ q.factorization p :=
        (Nat.Prime.dvd_iff_one_le_factorization hpp hq0).1 (Nat.dvd_of_mem_primeFactors hp)
      have h3 : M.factorization p ⊓ k * q.factorization p ≤ M.factorization p := inf_le_left
      obtain ⟨v, hv⟩ : ∃ v, q.factorization p = v + 1 := ⟨q.factorization p - 1, by omega⟩
      obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have h4 : k * q.factorization p = k' * v + k' + v + 1 := by rw [hv, hk']; ring
      omega
    · have : q.factorization p = 0 := by
        rw [← Finsupp.not_mem_support_iff, Nat.support_factorization]; exact hp
      simp [this]
  have dM : d ∣ M := hd ▸ Nat.gcd_dvd_left _ _
  have dq : d ∣ q ^ k := hd ▸ Nat.gcd_dvd_right _ _
  have dN : d ∣ N := (Nat.ModEq.dvd_iff hmod dq).2 dM
  obtain ⟨M', hM'⟩ := dM
  obtain ⟨N', hN'⟩ := dN
  have hmodq : N' ≡ M' [MOD q] := by
    have h := Nat.ModEq.of_dvd hdq hmod
    rw [hM', hN'] at h
    exact Nat.ModEq.mul_left_cancel' hd0 h
  have hcM : Nat.Coprime M' q := by
    refine Nat.coprime_of_dvd fun p hp hpM hpq => ?_
    have h1 : d * p ∣ Nat.gcd M (q ^ k) :=
      Nat.dvd_gcd (hM' ▸ mul_dvd_mul_left d hpM) ((mul_dvd_mul_left d hpq).trans hdq)
    rw [← hd] at h1
    have h2 : d * p ∣ d * 1 := by rwa [mul_one]
    exact hp.not_dvd_one (Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_ne_zero hd0) h2)
  have hcN : Nat.Coprime N' q := by
    unfold Nat.Coprime
    rw [Nat.ModEq.gcd_eq hmodq]
    exact hcM
  have hcdM : Nat.Coprime d M' := by
    refine Nat.coprime_of_dvd fun p hp hpd hpM => ?_
    have hpq : p ∣ q := hp.dvd_of_dvd_pow (hpd.trans dq)
    exact hp.not_dvd_one (hcM.gcd_eq_one ▸ Nat.dvd_gcd hpM hpq)
  have hcdN : Nat.Coprime d N' := by
    refine Nat.coprime_of_dvd fun p hp hpd hpN => ?_
    have hpq : p ∣ q := hp.dvd_of_dvd_pow (hpd.trans dq)
    exact hp.not_dvd_one (hcN.gcd_eq_one ▸ Nat.dvd_gcd hpN hpq)
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
  have hM1 : 1 ≤ M' := Nat.pos_of_ne_zero (by rintro rfl; rw [mul_zero] at hM'; omega)
  have hN1 : 1 ≤ N' := Nat.pos_of_ne_zero (by rintro rfl; rw [mul_zero] at hN'; omega)
  rw [hM', hN', (mulTildeChi_isMultiplicative f χ).2 d N' hd1 hN1 hcdN,
    (mulTildeChi_isMultiplicative f χ).2 d M' hd1 hM1 hcdM,
    mulTildeChi_eq_chi_of_coprime f χ hN1 hcN, mulTildeChi_eq_chi_of_coprime f χ hM1 hcM,
    (ZMod.eq_iff_modEq_nat q).2 hmodq]

/-! ### Generalised good-class estimate `(4.4)` -/

set_option maxHeartbeats 1600000 in
/-- Generalised `(4.4)` estimate for any `χt`, `h` with `χt` periodic mod `r` on `G ⊆ [1, r]`. -/
theorem mul_jock {χt h : ℕ → ℂ} {r H : ℕ} {G : Finset ℕ} {X K : ℝ}
    (hG_sub : G ⊆ Finset.Icc 1 r)
    (hχ1 : ∀ n : ℕ, 1 ≤ n → ‖χt n‖ = 1)
    (hh1 : ∀ n : ℕ, 1 ≤ n → ‖h n‖ ≤ 1)
    (hper : ∀ a ∈ G, ∀ n : ℕ, 1 ≤ n → n % r = a % r →
      ∀ m ∈ Finset.Icc 1 (2 * H), χt (n + m) = χt (a + m))
    (hX : 3 ≤ X) (hH : 1 ≤ H) (hr1 : 1 ≤ r) (_hK : 0 ≤ K)
    (hkH : (H : ℝ) ≤ (r : ℝ))
    (hHq : 16 * (H : ℝ) * (r : ℝ) ≤ Real.log X)
    (hW : (1 / (H : ℝ)) * ∑ H' ∈ Finset.Icc (H + 1) (2 * H),
        Wsum (fun n => χt n * h n) X H' ≤ K * Real.log X) :
    (1 / (H : ℝ)) * ∑ H' ∈ Finset.Icc (H + 1) (2 * H),
        ∑ a ∈ G, ‖∑ m ∈ Finset.Icc 1 H', χt (a + m) * classSum h X r (a + m)‖ ^ 2
      ≤ (4 * K + 4) * Real.log X ^ 2 / (r : ℝ) := by
  have hX1 : 1 < X := by linarith
  have hL : 0 < Real.log X := Real.log_pos hX1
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
  have hone : ∀ H' ∈ Finset.Icc (H + 1) (2 * H), ∀ a ∈ G,
      ‖∑ m ∈ Finset.Icc 1 H', χt (a + m) * classSum h X r (a + m)‖ ^ 2 ≤
        4 * Real.log X / r * (∑' n : ℕ, if n % r = a % r then
          wt s n * ‖∑ m ∈ Finset.Icc 1 H', χt (n + m) * h (n + m)‖ ^ 2 else 0) +
        128 * (H' : ℝ) ^ 2 := by
    intro H' hH' a ha
    rw [Finset.mem_Icc] at hH'
    have haIcc := Finset.mem_Icc.mp (hG_sub ha)
    obtain ⟨ha1, har⟩ := haIcc
    obtain ⟨F, hF⟩ : ∃ F : ℕ → ℂ,
        F = fun n => ∑ m ∈ Finset.Icc 1 H', χt (a + m) * h (n + m) := ⟨_, rfl⟩
    obtain ⟨u, hu⟩ : ∃ u : ℕ → ℝ, u = fun n => if n % r = a % r then wt s n else 0 := ⟨_, rfl⟩
    have hu0 : ∀ n, 0 ≤ u n := fun n => by
      rw [hu]; dsimp only; split_ifs
      exacts [wt_nonneg _ _, le_rfl]
    have husum : Summable u := by
      refine Summable.of_nonneg_of_le hu0 (fun n => ?_) hsum
      rw [hu]; dsimp only; split_ifs
      exacts [le_rfl, wt_nonneg _ _]
    have hFle : ∀ n, ‖F n‖ ≤ H' := by
      intro n
      rw [hF]
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ 1 fun m hm => ?_).trans_eq (by simp)
      have hm1 := (Finset.mem_Icc.1 hm).1
      rw [norm_mul, hχ1 _ (by omega), one_mul]
      exact hh1 _ (by omega)
    have huF : Summable (fun n => u n * ‖F n‖ ^ 2) := by
      refine Summable.of_nonneg_of_le (fun n => mul_nonneg (hu0 n) (sq_nonneg _)) (fun n => ?_)
        (husum.mul_right ((H' : ℝ) ^ 2))
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hFle n) 2) (hu0 n)
    have huF1 : Summable (fun n => u n * ‖F n‖) := by
      refine Summable.of_nonneg_of_le (fun n => mul_nonneg (hu0 n) (norm_nonneg _)) (fun n => ?_)
        (husum.mul_right (H' : ℝ))
      exact mul_le_mul_of_nonneg_left (hFle n) (hu0 n)
    have hRHS : (∑' n : ℕ, if n % r = a % r then
          wt s n * ‖∑ m ∈ Finset.Icc 1 H', χt (n + m) * h (n + m)‖ ^ 2 else 0) =
        ∑' n, u n * ‖F n‖ ^ 2 := by
      refine tsum_congr fun n => ?_
      rw [hu, hF]
      dsimp only
      split_ifs with hn
      · rcases Nat.eq_zero_or_pos n with rfl | hn1
        · rw [wt_zero hs0, zero_mul, zero_mul]
        · congr 3
          refine Finset.sum_congr rfl fun m hm => ?_
          rw [Finset.mem_Icc] at hm
          congr 1
          exact hper a ha n hn1 hn m (Finset.mem_Icc.mpr ⟨hm.1, by omega⟩)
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
    have hB : ∑ m ∈ Finset.Icc 1 H', χt (a + m) * A m = ∑' n, (u n : ℂ) * F n := by
      have h1 : ∀ m ∈ Finset.Icc 1 H', χt (a + m) * A m = ∑' n : ℕ,
          χt (a + m) * (if n % r = a % r then h (n + m) * (wt s n : ℂ) else 0) := by
        intro m _
        rw [hA, tsum_mul_left]
      rw [Finset.sum_congr rfl h1, ← tsum_sum hAsum]
      refine tsum_congr fun n => ?_
      rw [hu, hF]
      dsimp only
      split_ifs
      · rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => by ring
      · simp
    have hBle : ‖∑ m ∈ Finset.Icc 1 H', χt (a + m) * A m‖ ^ 2 ≤
        2 * Real.log X / r * ∑' n, u n * ‖F n‖ ^ 2 := by
      have h1 : ‖∑' n, (u n : ℂ) * F n‖ ≤ ∑' n, u n * ‖F n‖ := by
        refine tsum_of_norm_bounded huF1.hasSum fun n => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hu0 n)]
      rw [hB]
      refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
      refine (tsum_cauchy_schwarz hu0 (fun n => norm_nonneg _) husum huF).trans ?_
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
    have e : 4 * Real.log X / r * ∑' n, u n * ‖F n‖ ^ 2 =
        2 * (2 * Real.log X / r * ∑' n, u n * ‖F n‖ ^ 2) := by ring
    linarith
  have hlen : ∀ H' ∈ Finset.Icc (H + 1) (2 * H),
      ∑ a ∈ G, ‖∑ m ∈ Finset.Icc 1 H', χt (a + m) * classSum h X r (a + m)‖ ^ 2 ≤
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
    have h1 : ∑ a ∈ G, (∑' n : ℕ, if n % r = a % r then
          wt s n * ‖∑ m ∈ Finset.Icc 1 H', χt (n + m) * h (n + m)‖ ^ 2 else 0) ≤
        ∑' n : ℕ, wt s n * ‖∑ m ∈ Finset.Icc 1 H', χt (n + m) * h (n + m)‖ ^ 2 := by
      have e : ∀ n, wt s n * ‖∑ m ∈ Finset.Icc 1 H', χt (n + m) * h (n + m)‖ ^ 2 = v n :=
        fun n => by rw [hv]
      simp only [e]
      rw [← tsum_sum fun a _ => hva a]
      refine tsum_le_tsum (fun n => ?_) (summable_sum fun a _ => hva a) hvs
      rw [← Finset.sum_filter]
      have hcard : (G.filter (fun a => n % r = a % r)).card ≤ 1 := by
        refine Finset.card_le_one.2 fun a ha b hb => ?_
        simp only [Finset.mem_filter] at ha hb
        have haI := Finset.mem_Icc.mp (hG_sub ha.1)
        have hbI := Finset.mem_Icc.mp (hG_sub hb.1)
        have hab : a % r = b % r := ha.2.symm.trans hb.2
        have key : ∀ c : ℕ, 1 ≤ c → c ≤ r → (c - 1) % r = c - 1 :=
          fun c h1 h2 => Nat.mod_eq_of_lt (by omega)
        have h3 : (a - 1) ≡ (b - 1) [MOD r] := by
          refine Nat.ModEq.add_right_cancel' 1 ?_
          rw [Nat.sub_add_cancel haI.1, Nat.sub_add_cancel hbI.1]
          exact hab
        have h4 : a - 1 = b - 1 := by
          rw [Nat.ModEq, key a haI.1 haI.2, key b hbI.1 hbI.2] at h3
          exact h3
        omega
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_of_le_one_left (hv0 n) (by exact_mod_cast hcard)
    have h2 : ∑ _a ∈ G, 128 * (H' : ℝ) ^ 2 ≤ 512 * (H : ℝ) ^ 2 * r := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : (G.card : ℝ) ≤ r := by
        have h : G.card ≤ r := by
          refine (Finset.card_le_card hG_sub).trans ?_
          rw [Nat.card_Icc]; omega
        exact_mod_cast h
      have hH'2 : (H' : ℝ) ≤ 2 * H := by exact_mod_cast (Finset.mem_Icc.mp hH').2
      have hsq : (H' : ℝ) ^ 2 ≤ 4 * (H : ℝ) ^ 2 := by
        have := pow_le_pow_left₀ (Nat.cast_nonneg H') hH'2 2
        linarith
      calc (G.card : ℝ) * (128 * (H' : ℝ) ^ 2)
          ≤ (r : ℝ) * (128 * (4 * (H : ℝ) ^ 2)) :=
            mul_le_mul hcard (by linarith) (by positivity) (by positivity)
        _ = 512 * (H : ℝ) ^ 2 * r := by ring
    exact add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity)) h2
  have hcI : ((Finset.Icc (H + 1) (2 * H)).card : ℝ) = H := by
    have : (Finset.Icc (H + 1) (2 * H)).card = H := by rw [Nat.card_Icc]; omega
    rw [this]
  have havg : (1 / (H : ℝ)) * ∑ H' ∈ Finset.Icc (H + 1) (2 * H),
      ∑ a ∈ G, ‖∑ m ∈ Finset.Icc 1 H', χt (a + m) * classSum h X r (a + m)‖ ^ 2 ≤
      4 * Real.log X / r * ((1 / (H : ℝ)) * ∑ H' ∈ Finset.Icc (H + 1) (2 * H),
        Wsum (fun n => χt n * h n) X H') + 512 * (H : ℝ) ^ 2 * r := by
    calc (1 / (H : ℝ)) * ∑ H' ∈ Finset.Icc (H + 1) (2 * H),
          ∑ a ∈ G, ‖∑ m ∈ Finset.Icc 1 H', χt (a + m) * classSum h X r (a + m)‖ ^ 2
        ≤ (1 / (H : ℝ)) * ∑ H' ∈ Finset.Icc (H + 1) (2 * H),
            (4 * Real.log X / r * Wsum (fun n => χt n * h n) X H' + 512 * (H : ℝ) ^ 2 * r) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hlen) (by positivity)
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hcI]
          have := hH0.ne'
          field_simp
          ring
  have herr_le : 512 * (H : ℝ) ^ 2 * r ≤ 4 * Real.log X ^ 2 / r := by
    rw [le_div_iff₀ hr0]
    have hsq := pow_le_pow_left₀ (by positivity) hHq 2
    have h1 : 256 * (H : ℝ) ^ 2 * (r : ℝ) ^ 2 ≤ Real.log X ^ 2 := by linarith
    nlinarith
  have hmain : 4 * Real.log X / r * ((1 / (H : ℝ)) * ∑ H' ∈ Finset.Icc (H + 1) (2 * H),
        Wsum (fun n => χt n * h n) X H') ≤ 4 * K * Real.log X ^ 2 / r := by
    calc 4 * Real.log X / r * ((1 / (H : ℝ)) * ∑ H' ∈ Finset.Icc (H + 1) (2 * H),
          Wsum (fun n => χt n * h n) X H')
        ≤ 4 * Real.log X / r * (K * Real.log X) :=
          mul_le_mul_of_nonneg_left hW (by positivity)
      _ = 4 * K * Real.log X ^ 2 / r := by ring
  linarith [show (4 * K + 4) * Real.log X ^ 2 / (r : ℝ) =
      4 * K * Real.log X ^ 2 / (r : ℝ) + 4 * Real.log X ^ 2 / (r : ℝ) by ring]

/-! ### Generalised `(4.4) → (4.6)` step (`mul_contra_bound`) -/

/-- Generalised `BorweinChoiCoons.contra_bound` for any `χt`, `h`, modulus `r ≥ 1`, and
`G ⊆ [1, r]`. -/
theorem mul_contra_bound {χt h : ℕ → ℂ} {r H : ℕ} {G : Finset ℕ} {X K K₁ E : ℝ}
    (hG_sub : G ⊆ Finset.Icc 1 r)
    (hχ1 : ∀ n : ℕ, 1 ≤ n → ‖χt n‖ = 1)
    (hX : 3 ≤ X) (hH : 1 ≤ H) (hr1 : 1 ≤ r) (_hK : 0 ≤ K)
    (hK₁ : 0 < K₁) (hE : 0 ≤ E)
    (hS : K₁ * Real.log X ≤ ‖classSum h X 1 1‖)
    (herr : ∀ b : ℕ,
        ‖classSum h X r b - Complex.ofReal ((1 : ℝ) / (r : ℝ)) * classSum h X 1 1‖ ≤ E)
    (hsize : (H : ℝ) ^ 2 * E ^ 2 * (r : ℝ) ^ 3 ≤ Real.log X ^ 2)
    (hjock : (1 / (H : ℝ)) * ∑ H' ∈ Finset.Icc (H + 1) (2 * H),
        ∑ a ∈ G, ‖∑ m ∈ Finset.Icc 1 H', χt (a + m) * classSum h X r (a + m)‖ ^ 2
        ≤ (4 * K + 4) * Real.log X ^ 2 / (r : ℝ)) :
    (1 / (r : ℝ)) * ∑ a ∈ G,
        (1 / (H : ℝ)) * ∑ H' ∈ Finset.Icc (H + 1) (2 * H),
            ‖∑ m ∈ Finset.Icc 1 H', χt (a + m)‖ ^ 2
      ≤ (8 * K + 24) / K₁ ^ 2 := by
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hr' : (0 : ℝ) < r := by linarith
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hHR : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hH' : (0 : ℝ) < H := by linarith
  set I := Finset.Icc (H + 1) (2 * H) with hI
  set S := classSum h X 1 1 with hSdef
  set T : ℕ → ℕ → ℝ := fun a H' => ‖∑ m ∈ Finset.Icc 1 H',
    χt (a + m) * classSum h X r (a + m)‖ ^ 2 with hT
  set C : ℝ := (r : ℝ) ^ 2 / (K₁ ^ 2 * Real.log X ^ 2) with hC
  set D : ℝ := 8 * (H : ℝ) ^ 2 * E ^ 2 with hD
  have hC0 : 0 ≤ C := by positivity
  have hD0 : 0 ≤ D := by positivity
  have key : ∀ a ∈ G, ∀ H' ∈ I,
      ‖∑ m ∈ Finset.Icc 1 H', χt (a + m)‖ ^ 2 ≤ C * (2 * T a H' + D) := by
    intro a _ H' hH'I
    have h1 : ∀ m ∈ Finset.Icc 1 H', ‖χt (a + m)‖ = 1 := fun m hm =>
      hχ1 _ (by have := (Finset.mem_Icc.mp hm).1; omega)
    have h2 : ∀ m ∈ Finset.Icc 1 H',
        ‖classSum h X r (a + m) - Complex.ofReal ((1 : ℝ) / (r : ℝ)) * S‖ ≤ E :=
      fun m _ => herr (a + m)
    have h3 := norm_sq_mul_le_of_weighted (Finset.Icc 1 H')
      (fun m => χt (a + m)) (fun m => classSum h X r (a + m))
      (Complex.ofReal ((1 : ℝ) / (r : ℝ)) * S) E h1 h2
    have hcard : (Finset.Icc 1 H').card = H' := by rw [Nat.card_Icc]; omega
    have hnc : ‖Complex.ofReal ((1 : ℝ) / (r : ℝ)) * S‖ = ‖S‖ / r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), one_div_mul_eq_div]
    rw [hcard, hnc] at h3
    have hH'2 : (H' : ℝ) ≤ 2 * H := by exact_mod_cast (Finset.mem_Icc.mp hH'I).2
    have hb : 2 * ((H' : ℝ) * E) ^ 2 ≤ D := by
      have h4 : (H' : ℝ) * E ≤ 2 * H * E := mul_le_mul_of_nonneg_right hH'2 hE
      have h5 := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg H') hE) h4 2
      rw [hD]; nlinarith
    have hlow : (K₁ * Real.log X / r) ^ 2 ≤ (‖S‖ / r) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hS hr'.le) 2
    have h6 : (K₁ * Real.log X / r) ^ 2 *
        ‖∑ m ∈ Finset.Icc 1 H', χt (a + m)‖ ^ 2 ≤ 2 * T a H' + D := by
      refine (mul_le_mul_of_nonneg_right hlow (sq_nonneg _)).trans (h3.trans ?_)
      exact add_le_add le_rfl hb
    have h7 : C * (K₁ * Real.log X / r) ^ 2 = 1 := by
      rw [hC]
      have := hK₁.ne'
      have := hL.ne'
      have := hr'.ne'
      field_simp; ring
    have h8 := mul_le_mul_of_nonneg_left h6 hC0
    rwa [← mul_assoc, h7, one_mul] at h8
  have hcI : ((I.card : ℕ) : ℝ) = H := by
    have h : I.card = H := by rw [hI, Nat.card_Icc]; omega
    rw [h]
  have h1 : ∀ a, (1 / (H : ℝ)) * ∑ H' ∈ I, C * (2 * T a H' + D) =
      C * (2 * ((1 / (H : ℝ)) * ∑ H' ∈ I, T a H') + D) := by
    intro a
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul, hcI]
    have := hH'.ne'
    field_simp
    exact Or.inl (mul_comm _ _)
  have hsum : ∑ a ∈ G, (1 / (H : ℝ)) * ∑ H' ∈ I, ‖∑ m ∈ Finset.Icc 1 H', χt (a + m)‖ ^ 2
      ≤ C * (2 * ((1 / (H : ℝ)) * ∑ H' ∈ I, ∑ a ∈ G, T a H') + (G.card : ℝ) * D) := by
    have h2 : ∑ a ∈ G, (1 / (H : ℝ)) * ∑ H' ∈ I, ‖∑ m ∈ Finset.Icc 1 H', χt (a + m)‖ ^ 2
        ≤ ∑ a ∈ G, (1 / (H : ℝ)) * ∑ H' ∈ I, C * (2 * T a H' + D) :=
      Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun H' hH'I => key a ha H' hH'I) (by positivity)
    refine h2.trans (le_of_eq ?_)
    rw [Finset.sum_congr rfl fun a _ => h1 a, ← Finset.mul_sum, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm, Finset.sum_const, nsmul_eq_mul]
  have hcard : (G.card : ℝ) ≤ r := by
    have h : G.card ≤ r := by
      refine (Finset.card_le_card hG_sub).trans ?_
      rw [Nat.card_Icc]; omega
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
    field_simp; ring
  have hle : 8 * ((H : ℝ) ^ 2 * E ^ 2 * (r : ℝ) ^ 2) / Real.log X ^ 2 ≤ 8 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  rw [heq]
  have h9 := div_le_div_of_nonneg_right hle (sq_nonneg K₁)
  have h10 : (8 * K + 8) / K₁ ^ 2 + 8 / K₁ ^ 2 ≤ (8 * K + 24) / K₁ ^ 2 := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg K₁)
  exact (add_le_add le_rfl h9).trans h10

end ErdosDiscrepancy.Impl.MultiplicativeSums
