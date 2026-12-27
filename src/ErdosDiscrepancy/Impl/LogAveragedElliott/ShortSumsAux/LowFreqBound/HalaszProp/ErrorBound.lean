import Mathlib
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound.HalaszProp.Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound.HalaszProp.Shiu
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound.HalaszProp.Shiu.PrimeAux
import SelbergSieve.Impl.GreenTao.ChenCount.TripleAmbient.Mertens
import SelbergSieve.Impl.GreenTao.ChenCount.TripleAmbient.PNT.Chebyshev

/-!
# GHS Lemma 2.4: the two error sums of (2.4)

Granville–Harper–Soundararajan, arXiv:1706.03749, Lemma 2.4 (p. 9), for completely
multiplicative `1`-bounded `f`.
-/

noncomputable section

open scoped Classical BigOperators
open MeasureTheory
open ErdosDiscrepancy.Specs.Statements

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound

/-- The completely multiplicative function with value `w p` at the prime `p`. -/
private def ebW (w : ℕ → ℝ) : ℕ →*₀ ℝ where
  toFun n := if n = 0 then 0 else n.factorization.prod (fun p k => w p ^ k)
  map_zero' := if_pos rfl
  map_one' := by simp
  map_mul' m n := by
    change (if m * n = 0 then (0 : ℝ) else (m * n).factorization.prod (fun p k => w p ^ k)) =
      (if m = 0 then 0 else m.factorization.prod (fun p k => w p ^ k)) *
        (if n = 0 then 0 else n.factorization.prod (fun p k => w p ^ k))
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    rw [if_neg (Nat.mul_pos hm hn).ne', if_neg hm.ne', if_neg hn.ne',
      Nat.factorization_mul hm.ne' hn.ne',
      Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]

private lemma ebW_apply (w : ℕ → ℝ) {n : ℕ} (hn : n ≠ 0) :
    ebW w n = ∏ p ∈ n.primeFactors, w p ^ n.factorization p := by
  change (if n = 0 then (0 : ℝ) else n.factorization.prod (fun p k => w p ^ k)) = _
  rw [if_neg hn]
  rfl

private lemma ebW_nonneg {w : ℕ → ℝ} (hw : ∀ p : ℕ, p.Prime → 0 ≤ w p) (n : ℕ) :
    0 ≤ ebW w n := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [map_zero]
  rw [ebW_apply w hn]
  exact Finset.prod_nonneg fun p hp => pow_nonneg (hw p (Nat.prime_of_mem_primeFactors hp)) _

private lemma ebW_le_one {w : ℕ → ℝ} (hw : ∀ p : ℕ, p.Prime → 0 ≤ w p)
    (hw1 : ∀ p : ℕ, p.Prime → w p ≤ 1) (n : ℕ) : ebW w n ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [map_zero]; exact zero_le_one
  rw [ebW_apply w hn]
  refine Finset.prod_le_one
    (fun p hp => pow_nonneg (hw p (Nat.prime_of_mem_primeFactors hp)) _) (fun p hp => ?_)
  exact pow_le_one₀ (hw p (Nat.prime_of_mem_primeFactors hp))
    (hw1 p (Nat.prime_of_mem_primeFactors hp))

private lemma ebW_prime (w : ℕ → ℝ) {p : ℕ} (hp : p.Prime) : ebW w p = w p := by
  rw [ebW_apply w hp.ne_zero, hp.primeFactors, Finset.prod_singleton, hp.factorization_self,
    pow_one]

private lemma ebW_rpow {w : ℕ → ℝ} {s : ℝ} {n : ℕ} (hn : n ≠ 0)
    (hw : ∀ p : ℕ, p.Prime → p ∣ n → w p = (p : ℝ) ^ s) : ebW w n = (n : ℝ) ^ s := by
  rw [ebW_apply w hn]
  have h1 : ∀ p ∈ n.primeFactors, w p ^ n.factorization p =
      (((p : ℝ)) ^ n.factorization p) ^ s := by
    intro p hp
    rw [hw p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp),
      ← Real.rpow_natCast ((p : ℝ) ^ s), ← Real.rpow_natCast (p : ℝ),
      ← Real.rpow_mul (Nat.cast_nonneg p), ← Real.rpow_mul (Nat.cast_nonneg p), mul_comm]
  rw [Finset.prod_congr rfl h1,
    Real.finset_prod_rpow _ _ (fun p _ => pow_nonneg (Nat.cast_nonneg p) _)]
  congr 1
  have h2 : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
    Nat.factorization_prod_pow_eq_self hn
  exact_mod_cast h2

private lemma eb_smooth_sum_le (f : ℕ →*₀ ℝ) (hf0 : ∀ n : ℕ, 0 ≤ f n) (M : ℕ)
    (hf1 : ∀ p : ℕ, p.Prime → f p < 1) (S : Finset ℕ)
    (hS : ∀ n ∈ S, ∀ p : ℕ, p.Prime → p ∣ n → p ≤ M) :
    ∑ n ∈ S, f n ≤ ∏ p ∈ (Finset.Icc 2 M).filter Nat.Prime, (1 - f p)⁻¹ := by
  have h := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := f.toMonoidHom) (fun {p} hp => by
      change ‖f p‖ < 1
      rw [Real.norm_of_nonneg (hf0 p)]; exact hf1 p hp) (M + 1)).2
  have hset : (M + 1).primesBelow = (Finset.Icc 2 M).filter Nat.Prime := by
    ext p
    simp only [Nat.primesBelow, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h2.two_le, by omega⟩, h2⟩
    · rintro ⟨⟨_, h1⟩, h2⟩
      exact ⟨by omega, h2⟩
  rw [hset] at h
  have hmem : ∀ n ∈ S, n ∈ (M + 1).smoothNumbers := by
    intro n hn
    rw [Nat.mem_smoothNumbers']
    intro p hp hpn
    have := hS n hn p hp hpn
    omega
  rw [← Finset.sum_subtype_of_mem (fun n => f n) hmem]
  exact sum_le_hasSum _ (fun i _ => hf0 _) h

private lemma eb_prod_inv_le_exp (s : Finset ℕ) (x b : ℕ → ℝ) (hx1 : ∀ p ∈ s, x p < 1)
    (hb : ∀ p ∈ s, x p / (1 - x p) ≤ b p) :
    ∏ p ∈ s, (1 - x p)⁻¹ ≤ Real.exp (∑ p ∈ s, b p) := by
  rw [Real.exp_sum]
  refine Finset.prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
  · have := hx1 p hp
    exact inv_nonneg.2 (by linarith)
  · have h1 : (0 : ℝ) < 1 - x p := by
      have := hx1 p hp
      linarith
    have h2 : (1 - x p)⁻¹ = x p / (1 - x p) + 1 := by
      field_simp
    rw [h2]
    exact (Real.add_one_le_exp _).trans (Real.exp_le_exp.2 (hb p hp))

/-- Dirichlet hyperbola rearrangement. -/
private lemma eb_hyperbola (X : ℕ) (F : ℕ → ℕ → ℝ) :
    ∑ N ∈ Finset.Icc 1 X, ∑ m ∈ N.divisors, F m (N / m) =
      ∑ m ∈ Finset.Icc 1 X, ∑ j ∈ Finset.Icc 1 (X / m), F m j := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun a _ => ⟨a.2, a.1 / a.2⟩) (fun b _ => ⟨b.1 * b.2, b.1⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨N, m⟩ h
    rw [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at h
    obtain ⟨⟨_, hNX⟩, hmN, hN0⟩ := h
    have hN : 0 < N := Nat.pos_of_ne_zero hN0
    have hm : 0 < m := Nat.pos_of_dvd_of_pos hmN hN
    have hmle : m ≤ N := Nat.le_of_dvd hN hmN
    rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc]
    exact ⟨⟨hm, hmle.trans hNX⟩, Nat.div_pos hmle hm, Nat.div_le_div_right hNX⟩
  · rintro ⟨m, j⟩ h
    rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc] at h
    obtain ⟨⟨hm, _⟩, hj, hjX⟩ := h
    have hm0 : 0 < m := hm
    have h1 : j * m ≤ X := (Nat.le_div_iff_mul_le hm0).1 hjX
    rw [mul_comm] at h1
    have h2 : 0 < m * j := Nat.mul_pos hm0 hj
    rw [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
    exact ⟨⟨h2, h1⟩, Nat.dvd_mul_right m j, h2.ne'⟩
  · rintro ⟨N, m⟩ h
    rw [Finset.mem_sigma, Nat.mem_divisors] at h
    simp only [Nat.mul_div_cancel' h.2.1]
  · rintro ⟨m, j⟩ h
    rw [Finset.mem_sigma, Finset.mem_Icc] at h
    have hm : 0 < m := h.1.1
    simp only [Nat.mul_div_cancel_left j hm]
  · rintro ⟨N, m⟩ _
    rfl

set_option maxHeartbeats 1000000 in
private lemma eb_psi_weighted : ∃ C : ℝ, 0 < C ∧ ∀ α : ℝ, 0 ≤ α → α ≤ 1 / 2 → ∀ K : ℕ,
    ∑ k ∈ Finset.Icc 1 K, ArithmeticFunction.vonMangoldt k * (k : ℝ) ^ (-α) ≤
      C * (K : ℝ) ^ (1 - α) := by
  obtain ⟨c, hc, hψ⟩ := Selberg.chebyshev_psi_linear_bound
  have hhalf : ∀ N : ℕ, ∑ k ∈ Finset.Icc 1 N,
      ArithmeticFunction.vonMangoldt k / Real.sqrt k ≤ 5 * c * Real.sqrt N := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp
      have hsplit : Finset.Icc 1 N = Finset.Icc 1 (N / 2) ∪ Finset.Ioc (N / 2) N := by
        ext k
        simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
        omega
      have hdisj : Disjoint (Finset.Icc 1 (N / 2)) (Finset.Ioc (N / 2) N) := by
        rw [Finset.disjoint_left]
        intro k hk hk'
        rw [Finset.mem_Icc] at hk
        rw [Finset.mem_Ioc] at hk'
        omega
      rw [hsplit, Finset.sum_union hdisj]
      obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt N := ⟨_, rfl⟩
      obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.sqrt 2 := ⟨_, rfl⟩
      have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
      have hs0 : 0 < s := hs ▸ Real.sqrt_pos.2 hN0
      have hr0 : 0 < r := hr ▸ Real.sqrt_pos.2 (by norm_num)
      have hr2 : r ^ 2 = 2 := by rw [hr]; exact Real.sq_sqrt (by norm_num)
      have hs2 : s ^ 2 = N := by rw [hs]; exact Real.sq_sqrt hN0.le
      have hr15 : r ≤ 1.42 := by
        rw [hr, Real.sqrt_le_left (by norm_num)]
        norm_num
      have hhalfsqrt : Real.sqrt ((N : ℝ) / 2) = s / r := by
        rw [hs, hr, Real.sqrt_div hN0.le]
      have h1 : ∑ k ∈ Finset.Icc 1 (N / 2),
          ArithmeticFunction.vonMangoldt k / Real.sqrt k ≤ 5 * c * (s / r) := by
        refine (ih (N / 2) (Nat.div_lt_self hN one_lt_two)).trans
          (mul_le_mul_of_nonneg_left ?_ (by positivity))
        rw [← hhalfsqrt]
        exact Real.sqrt_le_sqrt Nat.cast_div_le
      have h2 : ∑ k ∈ Finset.Ioc (N / 2) N,
          ArithmeticFunction.vonMangoldt k / Real.sqrt k ≤ r * c * s := by
        have h3 : ∀ k ∈ Finset.Ioc (N / 2) N,
            ArithmeticFunction.vonMangoldt k / Real.sqrt k ≤
              ArithmeticFunction.vonMangoldt k * (r / s) := by
          intro k hk
          rw [Finset.mem_Ioc] at hk
          have h4 : (N : ℝ) / 2 ≤ k := by
            have h5 : N ≤ 2 * k := by omega
            have : (N : ℝ) ≤ 2 * k := by exact_mod_cast h5
            linarith
          have h6 : s / r ≤ Real.sqrt k := hhalfsqrt ▸ Real.sqrt_le_sqrt h4
          rw [div_eq_mul_inv]
          refine mul_le_mul_of_nonneg_left ?_ ArithmeticFunction.vonMangoldt_nonneg
          have h7 := inv_anti₀ (div_pos hs0 hr0) h6
          rwa [inv_div] at h7
        refine (Finset.sum_le_sum h3).trans ?_
        rw [← Finset.sum_mul]
        have h8 : ∑ k ∈ Finset.Ioc (N / 2) N, ArithmeticFunction.vonMangoldt k ≤ c * N := by
          have h9 := hψ (N : ℝ) (Nat.cast_nonneg N)
          rw [Nat.floor_natCast] at h9
          refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_)
            (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)) h9
          rw [Finset.mem_Ioc] at hk
          exact Finset.mem_Iic.2 hk.2
        refine (mul_le_mul_of_nonneg_right h8 (div_pos hr0 hs0).le).trans (le_of_eq ?_)
        rw [← hs2]
        field_simp
        ring
      rw [← hs]
      refine (add_le_add h1 h2).trans ?_
      have h10 : 5 * c * (s / r) + r * c * s = c * s * (5 / r + r) := by
        field_simp
        ring
      have h11 : 5 / r + r ≤ 5 := by
        have h12 : 5 / r = 5 * r / 2 := by
          rw [div_eq_div_iff hr0.ne' two_ne_zero]
          linear_combination (-5) * hr2
        rw [h12]
        linarith
      rw [h10]
      have := mul_le_mul_of_nonneg_left h11 (mul_nonneg hc.le hs0.le)
      linarith
  refine ⟨5 * c, by positivity, fun α hα hα2 K => ?_⟩
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg 0) _)
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have h1 : ∀ k ∈ Finset.Icc 1 K,
      ArithmeticFunction.vonMangoldt k * (k : ℝ) ^ (-α) ≤
        (K : ℝ) ^ (1 / 2 - α) * (ArithmeticFunction.vonMangoldt k / Real.sqrt k) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk.1
    have h2 : (k : ℝ) ^ (-α) = (k : ℝ) ^ (1 / 2 - α) / Real.sqrt k := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hk0]
      congr 1
      ring
    rw [h2, mul_div_left_comm]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hk0.le (by exact_mod_cast hk.2) (by linarith))
      (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _))
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (hhalf K) (Real.rpow_nonneg hK0.le _)).trans (le_of_eq ?_)
  have h3 : (K : ℝ) ^ (1 - α) = (K : ℝ) ^ (1 / 2 - α) * Real.sqrt K := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hK0]
    congr 1
    ring
  rw [h3]
  ring

private lemma eb_prime_sum_small : ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 10 ≤ y →
    ∑ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime, 1 / (p : ℝ) ≤
      Real.log (Real.log y) + C := by
  obtain ⟨C, hC, hM⟩ := Selberg.mertens_prime_reciprocal_interval
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨1 / 2 + |Real.log (Real.log 2)| + C / Real.log 2, by positivity, fun y hy => ?_⟩
  have h2y : 2 ≤ ⌊y⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hset : (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime =
      insert 2 ((Finset.Ioc ⌊(2 : ℝ)⌋₊ ⌊y⌋₊).filter Nat.Prime) := by
    ext p
    rw [show ⌊(2 : ℝ)⌋₊ = 2 by norm_num]
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      rcases eq_or_lt_of_le h1 with h | h
      · exact Or.inl h.symm
      · exact Or.inr ⟨⟨h, h2⟩, hp⟩
    · rintro (rfl | ⟨⟨h1, h2⟩, hp⟩)
      · exact ⟨⟨le_rfl, h2y⟩, Nat.prime_two⟩
      · exact ⟨⟨by omega, h2⟩, hp⟩
  have hnot : 2 ∉ (Finset.Ioc ⌊(2 : ℝ)⌋₊ ⌊y⌋₊).filter Nat.Prime := by
    rw [show ⌊(2 : ℝ)⌋₊ = 2 by norm_num, Finset.mem_filter, Finset.mem_Ioc]
    omega
  rw [hset, Finset.sum_insert hnot]
  have h1 := (abs_le.1 (hM 2 y le_rfl (by linarith))).2
  have hlogy : 0 < Real.log y := Real.log_pos (by linarith)
  have h3 : Real.log (Real.log y / Real.log 2) =
      Real.log (Real.log y) - Real.log (Real.log 2) := Real.log_div hlogy.ne' hl2.ne'
  have h4 := neg_le_abs (Real.log (Real.log 2))
  push_cast
  linarith

private lemma eb_half_pow_sum (K : ℕ) : ∑ k ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ k ≤ 1 := by
  have h : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (1 / 2 : ℝ) ^ k = 1 - (1 / 2) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih, pow_succ]
      ring
  rw [h]
  have : (0 : ℝ) ≤ (1 / 2) ^ K := by positivity
  linarith

set_option maxHeartbeats 1000000 in
private lemma eb_prime_sum_tail : ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 10 ≤ y → ∀ X : ℕ,
    ∑ p ∈ (Finset.Icc 2 X).filter (fun p : ℕ => p.Prime ∧ y < (p : ℝ)),
      (p : ℝ) ^ (-(1 + 1 / Real.log y)) ≤ C := by
  obtain ⟨C, hC, hM⟩ := Selberg.mertens_prime_reciprocal_interval
  refine ⟨1 + C, by positivity, fun y hy X => ?_⟩
  have hy0 : (0 : ℝ) < y := by linarith
  have hlogy : 1 ≤ Real.log y := by
    refine (Real.le_log_iff_exp_le hy0).2 ?_
    have := Real.exp_one_lt_d9
    linarith
  have hlogy0 : 0 < Real.log y := by linarith
  obtain ⟨S, hS⟩ : ∃ S : Finset ℕ,
      S = (Finset.Icc 2 X).filter (fun p : ℕ => p.Prime ∧ y < (p : ℝ)) := ⟨_, rfl⟩
  rw [← hS]
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ → ℕ, κ = fun p : ℕ => ⌈Real.log p / Real.log y⌉₊ - 1 := ⟨_, rfl⟩
  have hfacts : ∀ p ∈ S, κ p ∈ Finset.Icc 1 X ∧ y ^ κ p < (p : ℝ) ∧
      (p : ℝ) ≤ y ^ (κ p + 1) ∧ p.Prime := by
    intro p hp
    rw [hS, Finset.mem_filter, Finset.mem_Icc] at hp
    obtain ⟨⟨hp2, hpX⟩, hpr, hyp⟩ := hp
    have hp0 : (0 : ℝ) < p := by linarith
    have h1 : 1 < Real.log p / Real.log y := by
      rw [one_lt_div hlogy0]
      exact Real.log_lt_log hy0 hyp
    have h2 : 1 < ⌈Real.log p / Real.log y⌉₊ := Nat.lt_ceil.2 (by exact_mod_cast h1)
    have h3 : (κ p : ℝ) = (⌈Real.log p / Real.log y⌉₊ : ℝ) - 1 := by
      rw [hκ]
      dsimp only
      rw [Nat.cast_sub h2.le, Nat.cast_one]
    have h4 : (κ p : ℝ) < Real.log p / Real.log y := by
      rw [h3]
      have := Nat.ceil_lt_add_one (show 0 ≤ Real.log p / Real.log y by linarith)
      linarith
    have h5 : Real.log p / Real.log y ≤ (κ p : ℝ) + 1 := by
      rw [h3]
      have := Nat.le_ceil (Real.log p / Real.log y)
      linarith
    have h6 : y ^ κ p < (p : ℝ) := by
      rw [← Real.log_lt_log_iff (pow_pos hy0 _) hp0, Real.log_pow]
      rwa [lt_div_iff₀ hlogy0] at h4
    have h7 : (p : ℝ) ≤ y ^ (κ p + 1) := by
      rw [← Real.log_le_log_iff hp0 (pow_pos hy0 _), Real.log_pow]
      rw [div_le_iff₀ hlogy0] at h5
      push_cast
      exact h5
    have h8 : 1 ≤ κ p := by
      rw [hκ]
      dsimp only
      omega
    have h9 : κ p ≤ X := by
      have h10 : (κ p : ℝ) < p := by
        refine lt_of_lt_of_le h4 ?_
        have h11 : Real.log p ≤ p := (Real.log_le_sub_one_of_pos hp0).trans (by linarith)
        exact (div_le_self (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))) hlogy).trans
          h11
      have h12 : κ p < p := by exact_mod_cast h10
      omega
    exact ⟨Finset.mem_Icc.2 ⟨h8, h9⟩, h6, h7, hpr⟩
  have hfiber : ∀ k ∈ Finset.Icc 1 X,
      ∑ p ∈ S.filter (fun p => κ p = k), (p : ℝ) ^ (-(1 + 1 / Real.log y)) ≤
        (1 + C) * (1 / 2 : ℝ) ^ k := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk).1
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    have h1 : ∀ p ∈ S.filter (fun p => κ p = k),
        (p : ℝ) ^ (-(1 + 1 / Real.log y)) ≤ (1 / 2 : ℝ) ^ k * (1 / (p : ℝ)) := by
      intro p hp
      rw [Finset.mem_filter] at hp
      obtain ⟨_, h2, _, hpr⟩ := hfacts p hp.1
      rw [hp.2] at h2
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.pos
      have h3 : (p : ℝ) ^ (-(1 + 1 / Real.log y)) =
          Real.exp (-(Real.log p / Real.log y)) * (1 / (p : ℝ)) := by
        rw [Real.rpow_def_of_pos hp0, one_div (p : ℝ)]
        have h4 : Real.log p * -(1 + 1 / Real.log y) =
            -(Real.log p / Real.log y) + -Real.log p := by ring
        rw [h4, Real.exp_add, Real.exp_neg (Real.log p), Real.exp_log hp0]
      rw [h3]
      refine mul_le_mul_of_nonneg_right ?_ (div_nonneg zero_le_one hp0.le)
      have h5 : (k : ℝ) ≤ Real.log p / Real.log y := by
        rw [le_div_iff₀ hlogy0, ← Real.log_pow]
        exact Real.log_le_log (pow_pos hy0 _) h2.le
      have h6 : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg, inv_eq_one_div]
        refine one_div_le_one_div_of_le two_pos ?_
        have := Real.add_one_le_exp (1 : ℝ)
        linarith
      calc Real.exp (-(Real.log p / Real.log y)) ≤ Real.exp ((k : ℝ) * (-1)) :=
            Real.exp_le_exp.2 (by linarith)
        _ = Real.exp (-1) ^ k := Real.exp_nat_mul _ _
        _ ≤ (1 / 2) ^ k := pow_le_pow_left₀ (Real.exp_pos _).le h6 k
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by norm_num) _)
    have h7 : S.filter (fun p => κ p = k) ⊆
        (Finset.Ioc ⌊y ^ k⌋₊ ⌊y ^ (k + 1)⌋₊).filter Nat.Prime := by
      intro p hp
      rw [Finset.mem_filter] at hp
      obtain ⟨_, h2, h3, hpr⟩ := hfacts p hp.1
      rw [hp.2] at h2 h3
      rw [Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨⟨(Nat.floor_lt (pow_nonneg hy0.le _)).2 h2, Nat.le_floor h3⟩, hpr⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg h7
      (fun p _ _ => div_nonneg zero_le_one (Nat.cast_nonneg p))).trans ?_
    have hyk : 10 ≤ y ^ k := by
      have h8 : y ^ 1 ≤ y ^ k := pow_le_pow_right₀ (by linarith) hk1
      rw [pow_one] at h8
      linarith
    have h9 := (abs_le.1 (hM (y ^ k) (y ^ (k + 1)) (by linarith)
      (pow_le_pow_right₀ (by linarith) (by omega)))).2
    have h10 : Real.log (y ^ (k + 1)) / Real.log (y ^ k) = ((k : ℝ) + 1) / k := by
      rw [Real.log_pow, Real.log_pow]
      push_cast
      field_simp
      ring
    have h11 : Real.log (((k : ℝ) + 1) / k) ≤ 1 := by
      have h12 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((k : ℝ) + 1) / k by positivity)
      have h13 : ((k : ℝ) + 1) / k ≤ 2 := by
        rw [div_le_iff₀ hk0]
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
        linarith
      linarith
    have h14 : C / Real.log (y ^ k) ≤ C := by
      refine div_le_self hC.le ?_
      rw [Real.log_pow]
      have : (1 : ℝ) * 1 ≤ (k : ℝ) * Real.log y :=
        mul_le_mul (by exact_mod_cast hk1) hlogy zero_le_one (Nat.cast_nonneg k)
      linarith
    rw [h10] at h9
    linarith
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.Icc 1 X) (g := κ)
    (fun p hp => (hfacts p hp).1)]
  refine (Finset.sum_le_sum hfiber).trans ?_
  rw [← Finset.mul_sum]
  have := mul_le_mul_of_nonneg_left (eb_half_pow_sum X) (show (0 : ℝ) ≤ 1 + C by linarith)
  linarith

private lemma eb_norm_cpow {n : ℕ} (hn : 0 < n) (s : ℝ) :
    ‖(n : ℂ) ^ (-(s : ℂ))‖ = (n : ℝ) ^ (-s) := by
  rw [← Complex.ofReal_natCast, Complex.norm_eq_abs,
    Complex.abs_cpow_eq_rpow_re_of_pos (by exact_mod_cast hn)]
  simp

set_option maxHeartbeats 1000000 in
private lemma eb_termA_bound : ∃ C : ℝ, 0 < C ∧ ∀ (y x : ℝ) (f : ℕ → ℂ),
    10 ≤ y → y ^ 2 ≤ x → IsCompletelyMultiplicative f → (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) →
    ‖ghsTermA y x f‖ ≤ C * (x * Real.log y / Real.log x) := by
  obtain ⟨CS, hCS, hShiu⟩ := ghsShiu
  obtain ⟨Cs, _, hsmall⟩ := eb_prime_sum_small
  obtain ⟨Ct, _, htail⟩ := eb_prime_sum_tail
  refine ⟨CS * Real.exp (Cs + Ct), mul_pos hCS (Real.exp_pos _), ?_⟩
  intro y x f hy hyx hf hb
  have hy0 : (0 : ℝ) < y := by linarith
  have hlogy : 1 ≤ Real.log y := by
    refine (Real.le_log_iff_exp_le hy0).2 ?_
    have := Real.exp_one_lt_d9
    linarith
  have hlogy0 : 0 < Real.log y := by linarith
  have hx100 : 100 ≤ x := by
    have : (10 : ℝ) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (by norm_num) hy 2
    norm_num at this
    linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hη0 : 0 ≤ 1 / Real.log y := div_nonneg zero_le_one hlogy0.le
  obtain ⟨w, hw⟩ : ∃ w : ℕ → ℝ,
      w = fun p : ℕ => if y < (p : ℝ) then (p : ℝ) ^ (-(1 / Real.log y)) else 1 := ⟨_, rfl⟩
  have hw0 : ∀ p : ℕ, p.Prime → 0 ≤ w p := by
    intro p _
    rw [hw]
    dsimp only
    split_ifs
    · exact Real.rpow_nonneg (Nat.cast_nonneg p) _
    · exact zero_le_one
  have hw1 : ∀ p : ℕ, p.Prime → w p ≤ 1 := by
    intro p hp
    rw [hw]
    dsimp only
    split_ifs
    · exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp.one_lt.le)
        (neg_nonpos.2 hη0)
    · exact le_rfl
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, g = fun n => ‖f n‖ * ebW w n := ⟨_, rfl⟩
  have hg01 : ∀ n : ℕ, 1 ≤ n → 0 ≤ g n ∧ g n ≤ 1 := by
    intro n hn
    rw [hg]
    exact ⟨mul_nonneg (norm_nonneg _) (ebW_nonneg hw0 n),
      mul_le_one₀ (hb n hn) (ebW_nonneg hw0 n) (ebW_le_one hw0 hw1 n)⟩
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℂ, G = fun n => (g n : ℂ) := ⟨_, rfl⟩
  have hGcm : IsCompletelyMultiplicative G := by
    refine ⟨?_, fun m n hm hn => ?_⟩
    · rw [hG, hg]
      dsimp only
      rw [hf.1, norm_one, map_one, mul_one, Complex.ofReal_one]
    · rw [hG, hg]
      dsimp only
      rw [hf.2 m n hm hn, norm_mul, map_mul, ← Complex.ofReal_mul]
      congr 1
      ring
  have hterm : ∀ N : ℕ, 1 ≤ N → ∀ m ∈ N.divisors,
      ‖ghsSmall y f m * (ghsLarge y f (N / m) *
          (((N / m : ℕ) : ℂ) ^ (-((1 / Real.log y : ℝ) : ℂ))))‖ =
        (ghsSmall y G m * ghsLarge y G (N / m)).re := by
    intro N hN m hm
    obtain ⟨hmN, _⟩ := Nat.mem_divisors.1 hm
    have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hmN hN
    have hn0 : 0 < N / m := Nat.div_pos (Nat.le_of_dvd hN hmN) hm0
    have h1 : ghsSmall y G m = ((‖ghsSmall y f m‖ : ℝ) : ℂ) := by
      unfold ghsSmall
      split_ifs with h
      · have h2 : ebW w m = 1 := by
          rw [ebW_apply w hm0.ne']
          refine Finset.prod_eq_one fun p hp => ?_
          have h3 := h.2 p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
          rw [hw]
          dsimp only
          rw [if_neg (not_lt.2 h3), one_pow]
        rw [hG, hg]
        dsimp only
        rw [h2, mul_one]
      · rw [norm_zero, Complex.ofReal_zero]
    have h4 : ghsLarge y G (N / m) = ((‖ghsLarge y f (N / m) *
        (((N / m : ℕ) : ℂ) ^ (-((1 / Real.log y : ℝ) : ℂ)))‖ : ℝ) : ℂ) := by
      unfold ghsLarge
      split_ifs with h
      · have h2 : ebW w (N / m) = ((N / m : ℕ) : ℝ) ^ (-(1 / Real.log y)) := by
          refine ebW_rpow hn0.ne' fun p hp hpd => ?_
          rw [hw]
          dsimp only
          rw [if_pos (h.2 p hp hpd)]
        rw [hG, hg]
        dsimp only
        rw [h2, norm_mul, eb_norm_cpow hn0]
      · rw [zero_mul, norm_zero, Complex.ofReal_zero]
    rw [h1, h4, ← Complex.ofReal_mul, Complex.ofReal_re, norm_mul]
  have hA : ‖ghsTermA y x f‖ ≤ ∑ N ∈ Finset.Icc 1 ⌊x⌋₊, g N := by
    unfold ghsTermA
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun N hN => ?_)
    have hN1 := (Finset.mem_Icc.1 hN).1
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_congr rfl (hterm N hN1), ← Complex.re_sum,
      ← ghs_convolution hGcm hN1, hG]
    exact le_of_eq (Complex.ofReal_re _)
  have hsum : ∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime, g p / (p : ℝ) ≤
      Real.log (Real.log y) + Cs + Ct := by
    have h1 : ∀ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime, g p / (p : ℝ) ≤
        (if y < (p : ℝ) then (p : ℝ) ^ (-(1 + 1 / Real.log y)) else 1 / (p : ℝ)) := by
      intro p hp
      rw [Finset.mem_filter] at hp
      have hpr := hp.2
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.pos
      have h2 : g p ≤ w p := by
        rw [hg]
        dsimp only
        rw [ebW_prime w hpr]
        exact mul_le_of_le_one_left (hw0 p hpr) (hb p hpr.one_lt.le)
      refine (div_le_div_of_nonneg_right h2 hp0.le).trans (le_of_eq ?_)
      rw [hw]
      dsimp only
      split_ifs
      · rw [neg_add, Real.rpow_add hp0, Real.rpow_neg_one, div_eq_mul_inv, mul_comm]
      · rfl
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_ite, Finset.filter_filter]
    have h3 : ∑ p ∈ ((Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime).filter (fun p : ℕ => ¬ y < (p : ℝ)),
        1 / (p : ℝ) ≤ Real.log (Real.log y) + Cs := by
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_)
        (fun p _ _ => div_nonneg zero_le_one (Nat.cast_nonneg p))) (hsmall y hy)
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc] at hp
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hp.1.1.1, Nat.le_floor (not_lt.1 hp.2)⟩, hp.1.2⟩
    have h4 := htail y hy ⌊x⌋₊
    linarith
  have hS := hShiu g x (hG ▸ hGcm) hg01 (by linarith)
  have hexp : Real.exp (∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime, g p / (p : ℝ)) ≤
      Real.log y * Real.exp (Cs + Ct) := by
    refine (Real.exp_le_exp.2 hsum).trans (le_of_eq ?_)
    rw [add_assoc, Real.exp_add, Real.exp_log hlogy0]
  refine hA.trans (hS.trans ?_)
  refine (mul_le_mul_of_nonneg_left hexp
    (mul_nonneg hCS.le (div_nonneg (by linarith) hlogx.le))).trans (le_of_eq ?_)
  ring

set_option maxHeartbeats 1000000 in
private lemma eb_termB_pointwise : ∃ C : ℝ, 0 < C ∧ ∀ (y x α : ℝ) (f : ℕ → ℂ),
    10 ≤ y → y ^ 2 ≤ x → 0 ≤ α → α ≤ 1 / Real.log y →
    (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) → IsCompletelyMultiplicative f →
    ‖∑ N ∈ Finset.Icc 1 ⌊x⌋₊,
      ∑ m ∈ N.divisors,
        ∑ k ∈ (N / m).divisors,
          ghsSmall y f m * lambdaEll y f k *
            (ghsLarge y f (N / m / k) *
              (((k : ℂ) ^ (-(α : ℂ))) *
                (((N / m / k : ℕ) : ℂ) ^ (-((2 / Real.log y : ℝ) + α : ℂ)))))‖ ≤
      C * Real.log y * x ^ (1 - α) := by
  obtain ⟨CΛ, hCΛ, hψ⟩ := eb_psi_weighted
  obtain ⟨Cs, _, hsmall⟩ := eb_prime_sum_small
  obtain ⟨Ct, _, htail⟩ := eb_prime_sum_tail
  obtain ⟨C1, hC1, hlogdiv⟩ := ShiuAux.shiu_prime_log_div_sum_bound
  obtain ⟨E1, hE1⟩ : ∃ E : ℝ, E = Real.exp (Cs + 3 * C1 + 36) := ⟨_, rfl⟩
  obtain ⟨E2, hE2⟩ : ∃ E : ℝ, E = Real.exp (2 * Ct) := ⟨_, rfl⟩
  have hE10 : 0 < E1 := hE1 ▸ Real.exp_pos _
  have hE20 : 0 < E2 := hE2 ▸ Real.exp_pos _
  refine ⟨CΛ * E1 * E2, mul_pos (mul_pos hCΛ hE10) hE20, ?_⟩
  intro y x α f hy hyx hα0 hαη hb hf
  have hy0 : (0 : ℝ) < y := by linarith
  have hlogy : 2 ≤ Real.log y := by
    refine (Real.le_log_iff_exp_le hy0).2 (le_trans ?_ hy)
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    have h1 := Real.exp_one_lt_d9
    have h2 : Real.exp 1 ^ 2 ≤ (2.7182818286 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le h1.le 2
    exact h2.trans (by norm_num)
  have hlogy0 : 0 < Real.log y := by linarith
  have hα2 : α ≤ 1 / 2 := hαη.trans (one_div_le_one_div_of_le two_pos hlogy)
  have hx100 : 100 ≤ x := by
    have : (10 : ℝ) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (by norm_num) hy 2
    norm_num at this
    linarith
  have hx0 : 0 < x := by linarith
  have hη0 : 0 ≤ 1 / Real.log y := div_nonneg zero_le_one hlogy0.le
  obtain ⟨X, hX⟩ : ∃ X : ℕ, X = ⌊x⌋₊ := ⟨_, rfl⟩
  rw [← hX]
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ℝ, A = fun m => ‖ghsSmall y f m‖ := ⟨_, rfl⟩
  obtain ⟨Lk, hLk⟩ : ∃ Lk : ℕ → ℝ,
      Lk = fun k : ℕ => ArithmeticFunction.vonMangoldt k * (k : ℝ) ^ (-α) := ⟨_, rfl⟩
  obtain ⟨Bn, hBn⟩ : ∃ Bn : ℕ → ℝ,
      Bn = fun n : ℕ => ‖ghsLarge y f n‖ * (n : ℝ) ^ (-(2 / Real.log y + α)) := ⟨_, rfl⟩
  have hA0 : ∀ m, 0 ≤ A m := fun m => hA ▸ norm_nonneg _
  have hLk0 : ∀ k, 0 ≤ Lk k := fun k => by
    rw [hLk]
    exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (Real.rpow_nonneg (Nat.cast_nonneg k) _)
  have hBn0 : ∀ n, 0 ≤ Bn n := fun n => by
    rw [hBn]
    exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hnorm : ‖∑ N ∈ Finset.Icc 1 X,
      ∑ m ∈ N.divisors,
        ∑ k ∈ (N / m).divisors,
          ghsSmall y f m * lambdaEll y f k *
            (ghsLarge y f (N / m / k) *
              (((k : ℂ) ^ (-(α : ℂ))) *
                (((N / m / k : ℕ) : ℂ) ^ (-((2 / Real.log y : ℝ) + α : ℂ)))))‖ ≤
      ∑ N ∈ Finset.Icc 1 X, ∑ m ∈ N.divisors,
        A m * ∑ k ∈ (N / m).divisors, Lk k * Bn (N / m / k) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun N hN => ?_)
    have hN1 := (Finset.mem_Icc.1 hN).1
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
    obtain ⟨hmN, _⟩ := Nat.mem_divisors.1 hm
    have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hmN hN1
    have hn0 : 0 < N / m := Nat.div_pos (Nat.le_of_dvd hN1 hmN) hm0
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    obtain ⟨hkd, _⟩ := Nat.mem_divisors.1 hk
    have hk0 : 0 < k := Nat.pos_of_dvd_of_pos hkd hn0
    have hr0 : 0 < N / m / k := Nat.div_pos (Nat.le_of_dvd hn0 hkd) hk0
    have hcast : (((2 / Real.log y : ℝ) : ℂ) + (α : ℂ)) =
        ((2 / Real.log y + α : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, norm_mul, norm_mul, norm_mul, norm_mul, eb_norm_cpow hk0, eb_norm_cpow hr0]
    have h1 := norm_lambdaEll_le_vonMangoldt (y := y) hf hb k
    rw [hA, hLk, hBn]
    dsimp only
    have h2 : 0 ≤ ‖ghsLarge y f (N / m / k)‖ * ((k : ℝ) ^ (-α) *
        ((N / m / k : ℕ) : ℝ) ^ (-(2 / Real.log y + α))) :=
      mul_nonneg (norm_nonneg _) (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    have h3 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h1 (norm_nonneg (ghsSmall y f m))) h2
    refine h3.trans (le_of_eq ?_)
    ring
  have hrearr : ∑ N ∈ Finset.Icc 1 X, ∑ m ∈ N.divisors,
        A m * ∑ k ∈ (N / m).divisors, Lk k * Bn (N / m / k) =
      ∑ m ∈ Finset.Icc 1 X, A m * ∑ n ∈ Finset.Icc 1 (X / m),
        Bn n * ∑ k ∈ Finset.Icc 1 (X / m / n), Lk k := by
    rw [eb_hyperbola X (fun m j => A m * ∑ k ∈ j.divisors, Lk k * Bn (j / k))]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    have h1 : ∀ j ∈ Finset.Icc 1 (X / m), ∑ k ∈ j.divisors, Lk k * Bn (j / k) =
        ∑ n ∈ j.divisors, Bn n * Lk (j / n) := by
      intro j _
      rw [← Nat.sum_div_divisors j (fun n => Bn n * Lk (j / n))]
      refine Finset.sum_congr rfl fun k hk => ?_
      obtain ⟨hkd, hj0⟩ := Nat.mem_divisors.1 hk
      rw [Nat.div_div_self hkd hj0, mul_comm]
    rw [Finset.sum_congr rfl h1, eb_hyperbola (X / m) (fun n k => Bn n * Lk k)]
    exact Finset.sum_congr rfl fun n _ => (Finset.mul_sum _ _ _).symm
  have hmain : ∑ m ∈ Finset.Icc 1 X, A m * ∑ n ∈ Finset.Icc 1 (X / m),
        Bn n * ∑ k ∈ Finset.Icc 1 (X / m / n), Lk k ≤
      CΛ * x ^ (1 - α) * ((∑ m ∈ Finset.Icc 1 X, A m * (m : ℝ) ^ (α - 1)) *
        ∑ n ∈ Finset.Icc 1 X, ‖ghsLarge y f n‖ * (n : ℝ) ^ (-(1 + 2 / Real.log y))) := by
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    have hm1 := (Finset.mem_Icc.1 hm).1
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
    rw [Finset.mul_sum, Finset.mul_sum]
    have h1 : ∀ n ∈ Finset.Icc 1 (X / m),
        A m * (Bn n * ∑ k ∈ Finset.Icc 1 (X / m / n), Lk k) ≤
          CΛ * x ^ (1 - α) * ((A m * (m : ℝ) ^ (α - 1)) *
            (‖ghsLarge y f n‖ * (n : ℝ) ^ (-(1 + 2 / Real.log y)))) := by
      intro n hn
      have hn1 := (Finset.mem_Icc.1 hn).1
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
      have h2 : ∑ k ∈ Finset.Icc 1 (X / m / n), Lk k ≤
          CΛ * (x ^ (1 - α) * (m : ℝ) ^ (α - 1) * (n : ℝ) ^ (α - 1)) := by
        rw [hLk]
        refine (hψ α hα0 hα2 _).trans (mul_le_mul_of_nonneg_left ?_ hCΛ.le)
        have h3 : ((X / m / n : ℕ) : ℝ) ≤ x / m / n := by
          refine Nat.cast_div_le.trans (div_le_div_of_nonneg_right ?_ hn0.le)
          refine Nat.cast_div_le.trans (div_le_div_of_nonneg_right ?_ hm0.le)
          exact hX ▸ Nat.floor_le hx0.le
        refine (Real.rpow_le_rpow (Nat.cast_nonneg _) h3 (by linarith)).trans (le_of_eq ?_)
        rw [Real.div_rpow (div_nonneg hx0.le hm0.le) hn0.le, Real.div_rpow hx0.le hm0.le,
          show α - 1 = -(1 - α) by ring, Real.rpow_neg hm0.le, Real.rpow_neg hn0.le,
          div_eq_mul_inv, div_eq_mul_inv]
      refine (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left h2 (hBn0 n)) (hA0 m)).trans (le_of_eq ?_)
      have h4 : (n : ℝ) ^ (-(1 + 2 / Real.log y)) =
          (n : ℝ) ^ (-(2 / Real.log y + α)) * (n : ℝ) ^ (α - 1) := by
        rw [← Real.rpow_add hn0]
        congr 1
        ring
      rw [h4, hBn]
      ring
    refine (Finset.sum_le_sum h1).trans
      (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc_right (Nat.div_le_self X m)) fun n _ _ => ?_)
    exact mul_nonneg (mul_nonneg hCΛ.le (Real.rpow_nonneg hx0.le _))
      (mul_nonneg (mul_nonneg (hA0 m) (Real.rpow_nonneg hm0.le _))
        (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
  -- the smooth Euler product
  have hsm : ∑ m ∈ Finset.Icc 1 X, A m * (m : ℝ) ^ (α - 1) ≤ E1 * Real.log y := by
    obtain ⟨w, hw⟩ : ∃ w : ℕ → ℝ, w = fun p : ℕ => (p : ℝ) ^ (α - 1) := ⟨_, rfl⟩
    have hw0 : ∀ p : ℕ, p.Prime → 0 ≤ w p := fun p _ => by
      rw [hw]; exact Real.rpow_nonneg (Nat.cast_nonneg p) _
    have hw34 : ∀ p : ℕ, p.Prime → w p ≤ 3 / 4 := by
      intro p hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      have h1 : w p ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [hw]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      refine h1.trans ?_
      rw [Real.rpow_neg (by linarith), ← Real.sqrt_eq_rpow]
      have h2 : 4 / 3 ≤ Real.sqrt p := by
        rw [Real.le_sqrt (by norm_num) (by linarith)]
        nlinarith
      exact (inv_anti₀ (by norm_num) h2).trans (by norm_num)
    obtain ⟨S, hS⟩ : ∃ S : Finset ℕ, S = (Finset.Icc 1 X).filter (fun m : ℕ =>
        ∀ p : ℕ, p.Prime → p ∣ m → (p : ℝ) ≤ y) := ⟨_, rfl⟩
    have h3 : ∑ m ∈ Finset.Icc 1 X, A m * (m : ℝ) ^ (α - 1) ≤ ∑ m ∈ S, ebW w m := by
      rw [hS, Finset.sum_filter]
      refine Finset.sum_le_sum fun m hm => ?_
      have hm1 := (Finset.mem_Icc.1 hm).1
      split_ifs with h
      · rw [ebW_rpow (s := α - 1) (by omega : m ≠ 0) (fun p _ _ => by rw [hw])]
        refine mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg m) _) ?_
        rw [hA]
        unfold ghsSmall
        dsimp only
        split_ifs
        · exact hb m hm1
        · rw [norm_zero]; exact zero_le_one
      · rw [hA]
        unfold ghsSmall
        dsimp only
        rw [if_neg (fun h' => h h'.2), norm_zero, zero_mul]
    have h4 := eb_smooth_sum_le (ebW w) (ebW_nonneg hw0) ⌊y⌋₊
      (fun p hp => by
        rw [ebW_prime w hp]
        exact lt_of_le_of_lt (hw34 p hp) (by norm_num)) S
      (fun m hm p hp hpm => by
        rw [hS, Finset.mem_filter] at hm
        exact Nat.le_floor (hm.2 p hp hpm))
    have h5 := eb_prod_inv_le_exp ((Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime) (fun p => ebW w p)
      (fun p => 1 / (p : ℝ) + 3 * α * (Real.log p / p) + 36 * (1 / (p : ℝ) ^ 2))
      (fun p hp => by
        have hpr := (Finset.mem_filter.1 hp).2
        dsimp only
        rw [ebW_prime w hpr]
        exact lt_of_le_of_lt (hw34 p hpr) (by norm_num))
      (fun p hp => by
        rw [Finset.mem_filter, Finset.mem_Icc] at hp
        obtain ⟨⟨_, hpy⟩, hpr⟩ := hp
        have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.pos
        have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpr.one_lt.le
        have hpy' : (p : ℝ) ≤ y := le_trans (by exact_mod_cast hpy) (Nat.floor_le hy0.le)
        dsimp only
        rw [ebW_prime w hpr]
        have hlogp : 0 ≤ Real.log p := Real.log_nonneg hp1
        have hαlog : α * Real.log p ≤ 1 := by
          have h6 : Real.log p ≤ Real.log y := Real.log_le_log hp0 hpy'
          calc α * Real.log p ≤ 1 / Real.log y * Real.log y :=
                mul_le_mul hαη h6 hlogp hη0
            _ = 1 := by rw [one_div_mul_cancel hlogy0.ne']
        have hpα : (p : ℝ) ^ α = Real.exp (α * Real.log p) := by
          rw [Real.rpow_def_of_pos hp0, mul_comm]
        have hpα3 : (p : ℝ) ^ α ≤ 3 := by
          rw [hpα]
          have h7 := Real.exp_le_exp.2 hαlog
          have h8 := Real.exp_one_lt_d9
          linarith
        have hwp : w p = (p : ℝ) ^ α / p := by
          rw [hw]
          dsimp only
          rw [Real.rpow_sub hp0, Real.rpow_one]
        have h34 := hw34 p hpr
        have h0 := hw0 p hpr
        have hx3 : w p ≤ 3 / p := by
          rw [hwp]; exact div_le_div_of_nonneg_right hpα3 hp0.le
        have hx1 : w p ≤ 1 / (p : ℝ) + 3 * α * (Real.log p / p) := by
          have h9 : (p : ℝ) ^ α - 1 ≤ α * Real.log p * (p : ℝ) ^ α := by
            rw [hpα]
            have h10 := Real.add_one_le_exp (-(α * Real.log p))
            have h11 := mul_le_mul_of_nonneg_right h10 (Real.exp_pos (α * Real.log p)).le
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h11
            nlinarith only [h11]
          have h12 : (p : ℝ) ^ α - 1 ≤ 3 * (α * Real.log p) := by
            have h13 := mul_le_mul_of_nonneg_left hpα3 (mul_nonneg hα0 hlogp)
            linarith
          have h14 : w p = 1 / (p : ℝ) + ((p : ℝ) ^ α - 1) / p := by
            rw [hwp]; ring
          have h15 : 3 * α * (Real.log p / p) = 3 * (α * Real.log p) / p := by ring
          rw [h14, h15]
          exact add_le_add le_rfl (div_le_div_of_nonneg_right h12 hp0.le)
        have hsq : (w p) ^ 2 ≤ 9 * (1 / (p : ℝ) ^ 2) := by
          refine (pow_le_pow_left₀ h0 hx3 2).trans (le_of_eq ?_)
          ring
        obtain ⟨t, ht⟩ : ∃ t, t = w p := ⟨_, rfl⟩
        rw [← ht] at h0 h34 hx1 hsq ⊢
        have h16 : t / (1 - t) ≤ t + 4 * t ^ 2 := by
          rw [div_le_iff₀ (by linarith)]
          nlinarith only [mul_nonneg (sq_nonneg t) (by linarith : (0 : ℝ) ≤ 3 - 4 * t)]
        linarith only [h16, hsq, hx1])
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h5
    have h17 := hsmall y hy
    have h18 : 3 * α * ∑ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ≤
        3 * C1 := by
      have h19 := hlogdiv y (by linarith)
      refine (mul_le_mul_of_nonneg_left h19 (by positivity)).trans ?_
      have h20 : α * Real.log y ≤ 1 := by
        calc α * Real.log y ≤ 1 / Real.log y * Real.log y :=
              mul_le_mul_of_nonneg_right hαη hlogy0.le
          _ = 1 := by rw [one_div_mul_cancel hlogy0.ne']
      have h21 := mul_le_mul_of_nonneg_left h20 (show (0 : ℝ) ≤ 3 * C1 by positivity)
      linarith only [h21]
    have h22 := ShiuAux.shiu_prime_inv_sq_le_one ⌊y⌋₊
    refine h3.trans (h4.trans (h5.trans ?_))
    have h23 : E1 * Real.log y = Real.exp (Real.log (Real.log y) + Cs + 3 * C1 + 36) := by
      rw [hE1]
      conv_lhs => rw [← Real.exp_log hlogy0]
      rw [← Real.exp_add]
      congr 1
      ring
    rw [h23]
    refine Real.exp_le_exp.2 ?_
    linarith only [h17, h18, h22]
  -- the rough Euler product
  have hro : ∑ n ∈ Finset.Icc 1 X, ‖ghsLarge y f n‖ * (n : ℝ) ^ (-(1 + 2 / Real.log y)) ≤
      E2 := by
    obtain ⟨w, hw⟩ : ∃ w : ℕ → ℝ,
        w = fun p : ℕ => if y < (p : ℝ) then (p : ℝ) ^ (-(1 + 2 / Real.log y)) else 0 :=
      ⟨_, rfl⟩
    have hw0 : ∀ p : ℕ, p.Prime → 0 ≤ w p := fun p _ => by
      rw [hw]
      dsimp only
      split_ifs
      · exact Real.rpow_nonneg (Nat.cast_nonneg p) _
      · exact le_rfl
    have hwle : ∀ p : ℕ, p.Prime → w p ≤ 1 / 2 := by
      intro p hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      rw [hw]
      dsimp only
      split_ifs
      · have h1 : (p : ℝ) ^ (-(1 + 2 / Real.log y)) ≤ (p : ℝ) ^ (-(1 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith)
            (neg_le_neg (le_add_of_nonneg_right (div_nonneg two_pos.le hlogy0.le)))
        rw [Real.rpow_neg_one] at h1
        exact h1.trans ((inv_anti₀ two_pos hp2).trans (by norm_num))
      · norm_num
    obtain ⟨S, hS⟩ : ∃ S : Finset ℕ, S = (Finset.Icc 1 X).filter (fun n : ℕ =>
        ∀ p : ℕ, p.Prime → p ∣ n → y < (p : ℝ)) := ⟨_, rfl⟩
    have h3 : ∑ n ∈ Finset.Icc 1 X, ‖ghsLarge y f n‖ * (n : ℝ) ^ (-(1 + 2 / Real.log y)) ≤
        ∑ n ∈ S, ebW w n := by
      rw [hS, Finset.sum_filter]
      refine Finset.sum_le_sum fun n hn => ?_
      have hn1 := (Finset.mem_Icc.1 hn).1
      split_ifs with h
      · rw [ebW_rpow (s := -(1 + 2 / Real.log y)) (by omega : n ≠ 0)
          (fun p hp hpd => by rw [hw]; dsimp only; rw [if_pos (h p hp hpd)])]
        refine mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg n) _) ?_
        unfold ghsLarge
        split_ifs
        · exact hb n hn1
        · rw [norm_zero]; exact zero_le_one
      · unfold ghsLarge
        rw [if_neg (fun h' => h h'.2), norm_zero, zero_mul]
    have h4 := eb_smooth_sum_le (ebW w) (ebW_nonneg hw0) X
      (fun p hp => by
        rw [ebW_prime w hp]
        exact lt_of_le_of_lt (hwle p hp) (by norm_num)) S
      (fun n hn p hp hpn => by
        rw [hS, Finset.mem_filter, Finset.mem_Icc] at hn
        exact (Nat.le_of_dvd hn.1.1 hpn).trans hn.1.2)
    have h5 := eb_prod_inv_le_exp ((Finset.Icc 2 X).filter Nat.Prime) (fun p => ebW w p)
      (fun p => if y < (p : ℝ) then 2 * (p : ℝ) ^ (-(1 + 1 / Real.log y)) else 0)
      (fun p hp => by
        have hpr := (Finset.mem_filter.1 hp).2
        dsimp only
        rw [ebW_prime w hpr]
        exact lt_of_le_of_lt (hwle p hpr) (by norm_num))
      (fun p hp => by
        have hpr := (Finset.mem_filter.1 hp).2
        have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpr.one_lt.le
        dsimp only
        rw [ebW_prime w hpr]
        have h0 := hw0 p hpr
        have h12 := hwle p hpr
        have h6 : w p / (1 - w p) ≤ 2 * w p := by
          rw [div_le_iff₀ (by linarith)]
          nlinarith only [mul_nonneg h0 (by linarith : (0 : ℝ) ≤ 1 - 2 * w p)]
        refine h6.trans ?_
        rw [hw]
        dsimp only
        split_ifs
        · refine mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hp1 (neg_le_neg ?_)) two_pos.le
          exact add_le_add le_rfl (div_le_div_of_nonneg_right one_le_two hlogy0.le)
        · rw [mul_zero])
    refine h3.trans (h4.trans (h5.trans ?_))
    rw [hE2]
    refine Real.exp_le_exp.2 ?_
    rw [← Finset.sum_filter, Finset.filter_filter, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (htail y hy X) two_pos.le
  refine hnorm.trans (hrearr ▸ hmain.trans ?_)
  have h1 : 0 ≤ ∑ n ∈ Finset.Icc 1 X, ‖ghsLarge y f n‖ * (n : ℝ) ^ (-(1 + 2 / Real.log y)) :=
    Finset.sum_nonneg fun n _ =>
      mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul hsm hro h1 (mul_nonneg hE10.le hlogy0.le))
    (show 0 ≤ CΛ * x ^ (1 - α) from mul_nonneg hCΛ.le (Real.rpow_nonneg hx0.le _))
  refine h2.trans (le_of_eq ?_)
  ring

set_option maxHeartbeats 1000000 in
theorem ghsLemma24 : GHSLemma24Statement := by
  obtain ⟨CA, hCA, hAb⟩ := eb_termA_bound
  obtain ⟨CB, hCB, hBb⟩ := eb_termB_pointwise
  refine ⟨CA + CB, add_pos hCA hCB, ?_⟩
  intro y x f hy hyx hf hb
  have hy0 : (0 : ℝ) < y := by linarith
  have hlogy0 : 0 < Real.log y := Real.log_pos (by linarith)
  have hx100 : 100 ≤ x := by
    have : (10 : ℝ) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (by norm_num) hy 2
    norm_num at this
    linarith
  have hx0 : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hη0 : 0 ≤ 1 / Real.log y := div_nonneg zero_le_one hlogy0.le
  have hAx := hAb y x f hy hyx hf hb
  have hBx : ‖ghsTermB y x f‖ ≤ CB * (x * Real.log y / Real.log x) := by
    have hpt : ∀ α ∈ Set.Ioc (0 : ℝ) (1 / Real.log y), _ ≤ CB * Real.log y * x ^ (1 - α) :=
      fun α hα => hBb y x α f hy hyx hα.1.le hα.2 hb hf
    have hcont : Continuous fun α : ℝ => CB * Real.log y * x ^ (1 - α) :=
      continuous_const.mul (continuous_const.rpow (continuous_const.sub continuous_id)
        fun _ => Or.inl hx0.ne')
    have h1 : ‖ghsTermB y x f‖ ≤
        ∫ α in (0 : ℝ)..(1 / Real.log y), CB * Real.log y * x ^ (1 - α) := by
      unfold ghsTermB
      rw [intervalIntegral.integral_of_le hη0, intervalIntegral.integral_of_le hη0]
      refine MeasureTheory.norm_integral_le_of_norm_le ?_ ?_
      · exact (hcont.intervalIntegrable 0 (1 / Real.log y)).1
      · exact (ae_restrict_mem measurableSet_Ioc).mono hpt
    have h2 : ∫ α in (0 : ℝ)..(1 / Real.log y), CB * Real.log y * x ^ (1 - α) =
        CB * Real.log y * (x / Real.log x *
          (1 - Real.exp (-(1 / Real.log y * Real.log x)))) := by
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have h3 : ∀ α : ℝ, x ^ (1 - α) = x * Real.exp (-(α * Real.log x)) := by
        intro α
        rw [Real.rpow_sub hx0, Real.rpow_one, Real.rpow_def_of_pos hx0, Real.exp_neg,
          mul_comm α, div_eq_mul_inv]
      simp_rw [h3]
      have h4 : ∀ α : ℝ, HasDerivAt (fun a : ℝ => -(x / Real.log x) *
          Real.exp (-(a * Real.log x))) (x * Real.exp (-(α * Real.log x))) α := by
        intro α
        have h5 : HasDerivAt (fun a : ℝ => -(a * Real.log x)) (-(Real.log x)) α := by
          have := ((hasDerivAt_id α).mul_const (Real.log x)).neg
          simpa using this
        have h6 := h5.exp.const_mul (-(x / Real.log x))
        have h7 : -(x / Real.log x) * (Real.exp (-(α * Real.log x)) * -(Real.log x)) =
            x * Real.exp (-(α * Real.log x)) := by
          field_simp
          ring
        rwa [h7] at h6
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun α _ => h4 α)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      rw [zero_mul, neg_zero, Real.exp_zero]
      ring
    rw [h2] at h1
    refine h1.trans ?_
    have h8 : x / Real.log x * (1 - Real.exp (-(1 / Real.log y * Real.log x))) ≤
        x / Real.log x :=
      mul_le_of_le_one_right (div_nonneg hx0.le hlogx.le)
        (by linarith [Real.exp_pos (-(1 / Real.log y * Real.log x))])
    refine (mul_le_mul_of_nonneg_left h8 (mul_nonneg hCB.le hlogy0.le)).trans (le_of_eq ?_)
    ring
  refine (add_le_add hAx hBx).trans (le_of_eq ?_)
  ring

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound
