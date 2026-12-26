import Mathlib
import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Specs.LogAveragedElliott
import ErdosDiscrepancy.Impl.LogAveragedElliott.AffineInvariance
import ErdosDiscrepancy.Impl.LogAveragedElliott.CircleMethod
import ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux.PNTError

/-!
# Proposition 2.6 of `arXiv:1509.05422`

Averaging over the primes `p ∈ P_H`.  For each `p` and `1 ≤ j ≤ H`, two applications of the
approximate affine invariance (Lemma 2.5) give
`E c_p 1_{an+j ≡ pb (ap)} g₁(an+j) g₂(an+j+ph) = (a/p) 1_{j ≡ pb (a)} X + o(1)`,
where `X` is the correlation in (2.10).  All main terms are positive multiples of `X`.
-/

open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Specs.LogAveragedElliott
open ArithmeticFunction (vonMangoldt vonMangoldt_le_log vonMangoldt_apply_prime
  vonMangoldt_eq_zero_iff)

namespace ErdosDiscrepancy.Impl.LogAveragedElliott

namespace PrimeAveraging

/-! ### Primes in `[y/2, y]` -/

lemma primes_lower : ∃ Y₀ : ℝ, 6 ≤ Y₀ ∧ ∀ y : ℝ, Y₀ ≤ y →
    1 / (4 * Real.log y) ≤
      ∑ p ∈ (Finset.Icc ⌈y/2⌉₊ ⌊y⌋₊).filter Nat.Prime, (1:ℝ)/p := by
  obtain ⟨C, hC, hpnt⟩ := UnitReductionAux.HalaszAux.halaszPNTError
  have h1 : ∀ᶠ y : ℝ in Filter.atTop, Real.log y ^ (2:ℝ) ≤ (1/16) * y ^ (1/2:ℝ) := by
    have h := (isLittleO_log_rpow_rpow_atTop (2:ℝ) (show (0:ℝ) < 1/2 by norm_num)).bound
      (show (0:ℝ) < 1/16 by norm_num)
    filter_upwards [h, Filter.eventually_ge_atTop (1:ℝ)] with y hy hy1
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hy1) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hy
    exact hy
  have h2 : ∀ᶠ y : ℝ in Filter.atTop, max 1 (24 * C) ≤ Real.log y :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  obtain ⟨Y₁, hY₁⟩ := Filter.eventually_atTop.1 (h1.and h2)
  refine ⟨max 6 Y₁, le_max_left _ _, fun y hy => ?_⟩
  have hy6 : 6 ≤ y := le_trans (le_max_left _ _) hy
  obtain ⟨hsq, hlog⟩ := hY₁ y (le_trans (le_max_right _ _) hy)
  have hy0 : 0 < y := by linarith
  have hl1 : 1 ≤ Real.log y := le_trans (le_max_left _ _) hlog
  have hlC : 24 * C ≤ Real.log y := le_trans (le_max_right _ _) hlog
  have hlC2 : 24 * C ≤ Real.log y ^ 2 := le_trans hlC (le_self_pow₀ hl1 two_ne_zero)
  rw [Real.rpow_two, ← Real.sqrt_eq_rpow] at hsq
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = ⌊y⌋₊ := ⟨_, rfl⟩
  obtain ⟨M, hMdef⟩ : ∃ M : ℕ, M = ⌊y/2⌋₊ := ⟨_, rfl⟩
  rw [← hNdef]
  have hN : (N:ℝ) ≤ y := by rw [hNdef]; exact Nat.floor_le hy0.le
  have hN3 : 3 ≤ N := by
    rw [hNdef]
    refine Nat.le_floor ?_
    norm_num
    linarith
  have hMN : M ≤ N := by
    rw [hNdef, hMdef]
    exact Nat.floor_mono (by linarith)
  have hψ1 := hpnt y (by linarith)
  have hψ2 := hpnt (y/2) (by linarith)
  rw [← hNdef] at hψ1
  rw [← hMdef] at hψ2
  have hl2 : Real.log y / 2 ≤ Real.log (y/2) := by
    rw [Real.log_div hy0.ne' two_ne_zero]
    have h4 : Real.log 4 ≤ Real.log y := Real.log_le_log (by norm_num) (by linarith)
    have e : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
      norm_num
    linarith
  have hsum : ∑ n ∈ Finset.Icc 1 N, vonMangoldt n - ∑ n ∈ Finset.Icc 1 M, vonMangoldt n
      = ∑ n ∈ Finset.Ioc M N, vonMangoldt n := by
    have hI : ∀ K : ℕ, Finset.Icc 1 K = Finset.Ioc 0 K := fun K => by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_Ioc]
      omega
    rw [hI, hI, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le M) hMN]
    ring
  have hE1 : C * y / Real.log y ^ 2 ≤ y / 24 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have := mul_le_mul_of_nonneg_left hlC2 hy0.le
    linarith
  have hE2 : C * (y/2) / Real.log (y/2) ^ 2 ≤ y / 12 := by
    have hl0 : 0 < Real.log (y/2) := by linarith
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h4 := pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ Real.log y / 2) hl2 2
    have h5 : 6 * C ≤ Real.log (y/2) ^ 2 := by
      have e : (Real.log y / 2) ^ 2 = Real.log y ^ 2 / 4 := by ring
      linarith
    have := mul_le_mul_of_nonneg_left h5 hy0.le
    linarith
  have hdiff : 3 * y / 8 ≤ ∑ n ∈ Finset.Ioc M N, vonMangoldt n := by
    rw [← hsum]
    have a1 := (abs_le.1 hψ1).1
    have a2 := (abs_le.1 hψ2).2
    linarith
  have hpp : ∑ n ∈ (Finset.Ioc M N).filter (fun n => ¬ n.Prime), vonMangoldt n ≤ y / 8 := by
    have h3 : ∑ n ∈ (Finset.Ioc M N).filter (fun n => ¬ n.Prime), vonMangoldt n
        = ∑ n ∈ (Finset.Ioc M N).filter (fun n => ¬ n.Prime ∧ IsPrimePow n), vonMangoldt n := by
      refine (Finset.sum_subset ?_ ?_).symm
      · intro n hn
        rw [Finset.mem_filter] at hn ⊢
        exact ⟨hn.1, hn.2.1⟩
      · intro n hn hn'
        rw [Finset.mem_filter] at hn
        exact vonMangoldt_eq_zero_iff.2 fun h =>
          hn' (Finset.mem_filter.2 ⟨hn.1, hn.2, h⟩)
    have h4 : (Finset.Ioc M N).filter (fun n => ¬ n.Prime ∧ IsPrimePow n)
        ⊆ (Finset.Icc 1 (Nat.sqrt N) ×ˢ Finset.Icc 1 (Nat.log 2 N)).image
          (fun q => q.1 ^ q.2) := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_Ioc] at hn
      obtain ⟨⟨_, hnN⟩, hnp, hpp⟩ := hn
      obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).1 hpp
      have hk2 : 2 ≤ k := by
        rcases Nat.lt_or_ge k 2 with h | h
        · have : k = 1 := by omega
          subst this
          exact absurd (by rwa [pow_one]) hnp
        · exact h
      refine Finset.mem_image.2 ⟨(p, k), Finset.mem_product.2
        ⟨Finset.mem_Icc.2 ⟨hp.one_lt.le, ?_⟩, Finset.mem_Icc.2 ⟨by omega, ?_⟩⟩, rfl⟩
      · rw [Nat.le_sqrt']
        exact le_trans (Nat.pow_le_pow_right hp.pos hk2) hnN
      · exact Nat.le_log_of_pow_le (by norm_num)
          (le_trans (Nat.pow_le_pow_left hp.two_le k) hnN)
    have h5 : ((Finset.Ioc M N).filter (fun n => ¬ n.Prime ∧ IsPrimePow n)).card
        ≤ Nat.sqrt N * Nat.log 2 N :=
      (Finset.card_le_card h4).trans (Finset.card_image_le.trans (by simp))
    have h6 : ∑ n ∈ (Finset.Ioc M N).filter (fun n => ¬ n.Prime ∧ IsPrimePow n), vonMangoldt n
        ≤ ((Finset.Ioc M N).filter (fun n => ¬ n.Prime ∧ IsPrimePow n)).card • Real.log y := by
      refine Finset.sum_le_card_nsmul _ _ _ fun n hn => ?_
      rw [Finset.mem_filter, Finset.mem_Ioc] at hn
      refine vonMangoldt_le_log.trans (Real.log_le_log ?_ ?_)
      · exact_mod_cast (show 0 < n by omega)
      · exact le_trans (by exact_mod_cast hn.1.2) hN
    have h7 : (Nat.sqrt N : ℝ) ≤ Real.sqrt y :=
      le_trans Real.nat_sqrt_le_real_sqrt (Real.sqrt_le_sqrt hN)
    have h8 : (Nat.log 2 N : ℝ) ≤ 2 * Real.log y := by
      have h9 : (2:ℝ) ^ Nat.log 2 N ≤ y :=
        le_trans (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)) hN
      have h10 := Real.log_le_log (by positivity) h9
      rw [Real.log_pow] at h10
      have h11 := Real.log_two_gt_d9
      have h12 := mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ Real.log 2 by linarith)
        (Nat.cast_nonneg (α := ℝ) (Nat.log 2 N))
      linarith
    rw [nsmul_eq_mul] at h6
    have h12 : ((((Finset.Ioc M N).filter (fun n => ¬ n.Prime ∧ IsPrimePow n)).card : ℕ) : ℝ)
        ≤ Real.sqrt y * (2 * Real.log y) := by
      refine le_trans (b := (Nat.sqrt N : ℝ) * (Nat.log 2 N : ℝ)) (by exact_mod_cast h5) ?_
      exact mul_le_mul h7 h8 (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
    have h13 : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hy0.le
    have h14 := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg y)
    rw [h3]
    refine h6.trans ((mul_le_mul_of_nonneg_right h12 (by linarith)).trans ?_)
    nlinarith
  have h15 : y / 4 ≤ (((Finset.Ioc M N).filter Nat.Prime).card : ℝ) * Real.log y := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Ioc M N) Nat.Prime
      (fun n => vonMangoldt n)
    have hpr : ∑ n ∈ (Finset.Ioc M N).filter Nat.Prime, vonMangoldt n
        ≤ ((Finset.Ioc M N).filter Nat.Prime).card • Real.log y := by
      refine Finset.sum_le_card_nsmul _ _ _ fun n hn => ?_
      rw [Finset.mem_filter, Finset.mem_Ioc] at hn
      rw [vonMangoldt_apply_prime hn.2]
      refine Real.log_le_log (by exact_mod_cast hn.2.pos) ?_
      exact le_trans (by exact_mod_cast hn.1.2) hN
    rw [nsmul_eq_mul] at hpr
    linarith
  have hsub : (Finset.Ioc M N).filter Nat.Prime ⊆ (Finset.Icc ⌈y/2⌉₊ N).filter Nat.Prime := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Ioc] at hp
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨?_, hp.1.2⟩, hp.2⟩
    rw [Nat.ceil_le]
    have h1 : y/2 < (M:ℝ) + 1 := by rw [hMdef]; exact Nat.lt_floor_add_one _
    have h2 : (M:ℝ) + 1 ≤ p := by exact_mod_cast hp.1.1
    linarith
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
  have h16 : ((Finset.Ioc M N).filter Nat.Prime).card • (1/y)
      ≤ ∑ p ∈ (Finset.Ioc M N).filter Nat.Prime, (1:ℝ)/p := by
    refine Finset.card_nsmul_le_sum _ _ _ fun p hp => ?_
    rw [Finset.mem_filter, Finset.mem_Ioc] at hp
    exact one_div_le_one_div_of_le (by exact_mod_cast hp.2.pos)
      (le_trans (by exact_mod_cast hp.1.2) hN)
  refine le_trans ?_ h16
  rw [nsmul_eq_mul, mul_one_div, div_le_div_iff₀ (by positivity) hy0]
  linarith

/-! ### Averages -/

lemma logExpect_congr (x ω : ℝ) {f g : ℕ → ℂ} (h : ∀ n, 1 ≤ n → f n = g n) :
    logExpect x ω f = logExpect x ω g := by
  unfold logExpect
  congr 1
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [h n (by have := (Finset.mem_Ioc.1 hn).1; omega)]

lemma logExpect_sum {ι : Type*} (x ω : ℝ) (s : Finset ι) (f : ι → ℕ → ℂ) :
    logExpect x ω (fun n => ∑ i ∈ s, f i n) = ∑ i ∈ s, logExpect x ω (f i) := by
  unfold logExpect
  rw [← Finset.sum_div]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_div]

lemma logExpect_ite (x ω : ℝ) (c : Prop) [Decidable c] (f : ℕ → ℂ) :
    logExpect x ω (fun n => if c then f n else 0) = if c then logExpect x ω f else 0 := by
  split_ifs with h
  · rfl
  · simp [logExpect]

lemma norm_logExpect_sub_le (x ω : ℝ) (f g : ℕ → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ n, 1 ≤ n → ‖f n - g n‖ ≤ B) : ‖logExpect x ω f - logExpect x ω g‖ ≤ B := by
  have hm0 : 0 ≤ harmonicMass x ω := Finset.sum_nonneg fun n _ => by positivity
  unfold logExpect
  rw [div_sub_div_same, ← Finset.sum_sub_distrib, norm_div, Complex.norm_real,
    Real.norm_of_nonneg hm0]
  refine div_le_of_le_mul₀ hm0 hB ((norm_sum_le _ _).trans ?_)
  unfold harmonicMass
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn => ?_
  have hn1 : 1 ≤ n := by
    have := (Finset.mem_Ioc.1 hn).1
    omega
  rw [← sub_div, norm_div, Complex.norm_natCast, mul_one_div]
  exact div_le_div_of_nonneg_right (h n hn1) (Nat.cast_nonneg _)

/-! ### A single prime and shift -/

/-- `c_p 1_{m ≡ pb (ap)} g₁(m) g₂(m + ph)`. -/
noncomputable def Yf (a : ℕ) (b h : ℤ) (g₁ g₂ : ℕ → ℂ) (p m : ℕ) : ℂ :=
  if Int.ModEq ((a:ℤ) * (p:ℤ)) (m:ℤ) ((p:ℤ) * b)
  then starRingEnd ℂ (g₁ p * g₂ p) * (g₁ m * evalPos g₂ ((m:ℤ) + (p:ℤ) * h))
  else 0

lemma norm_evalPos_le (g : ℕ → ℂ) (hg : ∀ n : ℕ, 1 ≤ n → ‖g n‖ = 1) (k : ℤ) :
    ‖evalPos g k‖ ≤ 1 := by
  unfold evalPos
  split_ifs with hk
  · exact (hg _ (by omega)).le
  · simp

lemma norm_Yf_le (a : ℕ) (b h : ℤ) (g₁ g₂ : ℕ → ℂ)
    (hg1u : ∀ n : ℕ, 1 ≤ n → ‖g₁ n‖ = 1) (hg2u : ∀ n : ℕ, 1 ≤ n → ‖g₂ n‖ = 1)
    (p : ℕ) (hp : 1 ≤ p) (m : ℕ) (hm : 1 ≤ m) : ‖Yf a b h g₁ g₂ p m‖ ≤ 1 := by
  unfold Yf
  split_ifs
  · rw [norm_mul, norm_mul, RCLike.norm_conj, norm_mul, hg1u p hp, hg2u p hp, hg1u m hm,
      one_mul, one_mul, one_mul]
    exact norm_evalPos_le g₂ hg2u _
  · simp

lemma Yf_mul (a : ℕ) (b h : ℤ) (g₁ g₂ : ℕ → ℂ)
    (hg1 : IsCompletelyMultiplicative g₁) (hg2 : IsCompletelyMultiplicative g₂)
    (hg1u : ∀ n : ℕ, 1 ≤ n → ‖g₁ n‖ = 1) (hg2u : ∀ n : ℕ, 1 ≤ n → ‖g₂ n‖ = 1)
    (p : ℕ) (hp : 1 ≤ p) (n : ℕ) (hn : 1 ≤ n) :
    Yf a b h g₁ g₂ p (p * n)
      = if Int.ModEq (a:ℤ) (n:ℤ) b then g₁ n * evalPos g₂ ((n:ℤ) + h) else 0 := by
  have hp0 : (0:ℤ) < p := by exact_mod_cast hp
  have hiff : Int.ModEq ((a:ℤ) * (p:ℤ)) ((p * n : ℕ) : ℤ) ((p:ℤ) * b)
      ↔ Int.ModEq (a:ℤ) (n:ℤ) b := by
    rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd]
    push_cast
    rw [← mul_sub, mul_comm (a:ℤ), mul_dvd_mul_iff_left hp0.ne']
  unfold Yf
  by_cases hb : Int.ModEq (a:ℤ) (n:ℤ) b
  · rw [if_pos (hiff.2 hb), if_pos hb]
    have e1 : g₁ (p * n) = g₁ p * g₁ n := hg1.2 p n hp hn
    have e2 : evalPos g₂ (((p * n : ℕ) : ℤ) + (p:ℤ) * h)
        = g₂ p * evalPos g₂ ((n:ℤ) + h) := by
      have e : ((p * n : ℕ) : ℤ) + (p:ℤ) * h = (p:ℤ) * ((n:ℤ) + h) := by push_cast; ring
      rw [e]
      unfold evalPos
      by_cases hk : 0 < (n:ℤ) + h
      · rw [if_pos (mul_pos hp0 hk), if_pos hk]
        have hk' : ((p:ℤ) * ((n:ℤ) + h)).toNat = p * ((n:ℤ) + h).toNat := by
          obtain ⟨k, hk2⟩ : ∃ k : ℕ, (n:ℤ) + h = k :=
            ⟨((n:ℤ) + h).toNat, (Int.toNat_of_nonneg hk.le).symm⟩
          rw [hk2, ← Nat.cast_mul, Int.toNat_natCast, Int.toNat_natCast]
        rw [hk']
        exact hg2.2 p _ hp (by omega)
      · rw [if_neg (fun h' => hk (pos_of_mul_pos_right h' hp0.le)), if_neg hk, mul_zero]
    rw [e1, e2]
    have e3 : starRingEnd ℂ (g₁ p * g₂ p) * (g₁ p * g₂ p) = 1 := by
      rw [RCLike.conj_mul, norm_mul, hg1u p hp, hg2u p hp]
      norm_num
    linear_combination (g₁ n * evalPos g₂ ((n:ℤ) + h)) * e3
  · rw [if_neg (fun h' => hb (hiff.1 h')), if_neg hb]

lemma single (a p j : ℕ) (b h : ℤ) (x ω δ Hp' : ℝ) (g₁ g₂ : ℕ → ℂ)
    (hg1 : IsCompletelyMultiplicative g₁) (hg2 : IsCompletelyMultiplicative g₂)
    (hg1u : ∀ n : ℕ, 1 ≤ n → ‖g₁ n‖ = 1) (hg2u : ∀ n : ℕ, 1 ≤ n → ‖g₂ n‖ = 1)
    (hA : ∀ (q : ℕ), 1 ≤ q → (q:ℝ) ≤ Hp' → ∀ (r : ℤ), |(r:ℝ)| ≤ Hp' →
      ∀ (X : ℕ → ℂ), (∀ n : ℕ, 1 ≤ n → ‖X n‖ ≤ 1) →
        ‖logExpect x ω (fun n => if Int.ModEq (q : ℤ) (n : ℤ) r then X n else 0) -
          (1 / (q : ℂ)) * logExpect x ω (fun n => evalPos X ((q : ℤ) * (n : ℤ) + r))‖ ≤ δ)
    (ha : 1 ≤ a) (hp : 1 ≤ p) (hj : 1 ≤ j) (haH : (a:ℝ) ≤ Hp') (hpH : (p:ℝ) ≤ Hp')
    (hjH : (j:ℝ) ≤ Hp') :
    ‖logExpect x ω (fun n => Yf a b h g₁ g₂ p (a * n + j))
      - (if Int.ModEq (a:ℤ) ((p:ℤ) * b) (j:ℤ) then (a:ℂ) / p *
          logExpect x ω (fun n => if Int.ModEq (a : ℤ) (n : ℤ) b then
            g₁ n * evalPos g₂ ((n : ℤ) + h) else 0) else 0)‖ ≤ 2 * a * δ := by
  have hHp0 : 0 ≤ Hp' := le_trans (Nat.cast_nonneg _) haH
  obtain ⟨X, hXdef⟩ : ∃ X : ℕ → ℂ, X = fun m : ℕ =>
      if Int.ModEq (a:ℤ) (m:ℤ) (j:ℤ) then Yf a b h g₁ g₂ p m else 0 := ⟨_, rfl⟩
  have hY : ∀ n : ℕ, 1 ≤ n → ‖Yf a b h g₁ g₂ p n‖ ≤ 1 := fun n hn =>
    norm_Yf_le a b h g₁ g₂ hg1u hg2u p hp n hn
  have hX : ∀ n : ℕ, 1 ≤ n → ‖X n‖ ≤ 1 := by
    intro n hn
    simp only [hXdef]
    split_ifs
    · exact hY n hn
    · simp
  have L1 := hA a ha haH (j:ℤ) (by
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]; exact hjH) _ hY
  have L2 := hA p hp hpH 0 (by simpa using hHp0) X hX
  have e1 : logExpect x ω (fun n => evalPos (Yf a b h g₁ g₂ p) ((a:ℤ) * (n:ℤ) + (j:ℤ)))
      = logExpect x ω (fun n => Yf a b h g₁ g₂ p (a * n + j)) := by
    refine logExpect_congr x ω fun n _ => ?_
    have e : (a:ℤ) * (n:ℤ) + (j:ℤ) = ((a * n + j : ℕ) : ℤ) := by push_cast; ring
    rw [e, evalPos_natCast _ (by omega)]
  have e1' : logExpect x ω (fun n => if Int.ModEq (a : ℤ) (n : ℤ) (j:ℤ) then
      Yf a b h g₁ g₂ p n else 0) = logExpect x ω X := by rw [hXdef]
  have e2 : logExpect x ω (fun n => if Int.ModEq (p : ℤ) (n : ℤ) 0 then X n else 0)
      = logExpect x ω X := by
    refine logExpect_congr x ω fun n _ => ?_
    split_ifs with h0
    · rfl
    · have hY0 : ¬ Int.ModEq ((a:ℤ) * (p:ℤ)) (n:ℤ) ((p:ℤ) * b) := fun hc =>
        h0 ((hc.of_dvd (dvd_mul_left _ _)).trans
          (Int.modEq_zero_iff_dvd.2 (dvd_mul_right _ _)))
      simp only [hXdef, Yf, if_neg hY0, ite_self]
  have e3 : logExpect x ω (fun n => evalPos X ((p:ℤ) * (n:ℤ) + 0))
      = if Int.ModEq (a:ℤ) ((p:ℤ) * b) (j:ℤ) then
          logExpect x ω (fun n => if Int.ModEq (a : ℤ) (n : ℤ) b then
            g₁ n * evalPos g₂ ((n : ℤ) + h) else 0) else 0 := by
    rw [← logExpect_ite]
    refine logExpect_congr x ω fun n hn => ?_
    have hpn : (p:ℤ) * (n:ℤ) + 0 = ((p * n : ℕ) : ℤ) := by push_cast; ring
    rw [hpn, evalPos_natCast X (Nat.mul_pos hp hn)]
    simp only [hXdef]
    rw [Yf_mul a b h g₁ g₂ hg1 hg2 hg1u hg2u p hp n hn]
    by_cases hb : Int.ModEq (a:ℤ) (n:ℤ) b
    · have h1 : Int.ModEq (a:ℤ) ((p * n : ℕ) : ℤ) ((p:ℤ) * b) := by
        push_cast
        exact hb.mul_left _
      have hiff : Int.ModEq (a:ℤ) ((p * n : ℕ) : ℤ) (j:ℤ)
          ↔ Int.ModEq (a:ℤ) ((p:ℤ) * b) (j:ℤ) :=
        ⟨fun h => h1.symm.trans h, fun h => h1.trans h⟩
      simp only [hiff]
    · simp only [if_neg hb, ite_self]
  rw [e1', e1] at L1
  rw [e2, e3] at L2
  have ha0 : (a:ℂ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  have hp0 : (p:ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have key : ∀ (EY EX EF : ℂ) (c : Prop) [Decidable c],
      EY - (if c then (a:ℂ) / p * EF else 0)
        = (a:ℂ) * (-(EX - 1 / (a:ℂ) * EY) + (EX - 1 / (p:ℂ) * (if c then EF else 0))) := by
    intro EY EX EF c _
    split_ifs <;> field_simp <;> ring
  rw [key _ (logExpect x ω X), norm_mul, Complex.norm_natCast]
  have h3 := (norm_add_le _ _).trans (add_le_add (le_of_eq_of_le (norm_neg _) L1) L2)
  refine (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)).trans (le_of_eq ?_)
  ring

lemma count_lower (a p H : ℕ) (b h : ℤ) (ha : 1 ≤ a) (hH : 4 * a ≤ H)
    (hp : 2 * (p * h.natAbs) ≤ H) :
    (H:ℝ) / (4 * a) ≤ (((Finset.Icc 1 H).filter (fun j : ℕ =>
      (1 ≤ (j:ℤ) + (p:ℤ) * h ∧ (j:ℤ) + (p:ℤ) * h ≤ (H:ℤ))
        ∧ Int.ModEq (a:ℤ) ((p:ℤ) * b) (j:ℤ))).card : ℝ) := by
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = H - p * h.natAbs := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = if 0 < h then 0 else p * h.natAbs := ⟨_, rfl⟩
  have haZ : (0:ℤ) < a := by exact_mod_cast ha
  obtain ⟨r0, hr0⟩ : ∃ r0 : ℕ, r0 = (((p:ℤ) * b - s - 1) % (a:ℤ)).toNat := ⟨_, rfl⟩
  have hr0Z : (r0:ℤ) = ((p:ℤ) * b - s - 1) % (a:ℤ) := by
    rw [hr0]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ haZ.ne')
  have hr0a : r0 < a := by
    have := Int.emod_lt_of_pos ((p:ℤ) * b - s - 1) haZ
    omega
  have hsub : (Finset.range (L / a)).image (fun t => s + r0 + 1 + a * t)
      ⊆ (Finset.Icc 1 H).filter (fun j : ℕ =>
        (1 ≤ (j:ℤ) + (p:ℤ) * h ∧ (j:ℤ) + (p:ℤ) * h ≤ (H:ℤ))
          ∧ Int.ModEq (a:ℤ) ((p:ℤ) * b) (j:ℤ)) := by
    intro j hj
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hj
    rw [Finset.mem_range] at ht
    have hat : a * (t + 1) ≤ L :=
      le_trans (Nat.mul_le_mul_left a (Nat.succ_le_of_lt ht)) (Nat.mul_div_le L a)
    have hi : r0 + 1 + a * t ≤ L := by
      have e : a * (t + 1) = a * t + a := by ring
      omega
    have hsle : s ≤ p * h.natAbs := by
      rw [hs]
      split_ifs <;> omega
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩
    · have hiZ : ((r0 + 1 + a * t : ℕ) : ℤ) ≤ (L:ℤ) := by exact_mod_cast hi
      have hLZ : (L:ℤ) = (H:ℤ) - (p:ℤ) * (h.natAbs : ℤ) := by
        have : p * h.natAbs ≤ H := by omega
        rw [hL, Nat.cast_sub this]
        push_cast
        ring
      have hj : ((s + r0 + 1 + a * t : ℕ) : ℤ) = (s:ℤ) + ((r0 + 1 + a * t : ℕ) : ℤ) := by
        push_cast
        ring
      have hi1 : (1:ℤ) ≤ ((r0 + 1 + a * t : ℕ) : ℤ) := by exact_mod_cast (by omega :
        1 ≤ r0 + 1 + a * t)
      have hph0 : (0:ℤ) ≤ (p:ℤ) * (h.natAbs : ℤ) := by positivity
      rcases lt_or_ge 0 h with h0 | h0
      · have hs0 : (s:ℤ) = 0 := by rw [hs, if_pos h0]; rfl
        have hhn : h = (h.natAbs : ℤ) := by omega
        have e : (p:ℤ) * h = (p:ℤ) * (h.natAbs : ℤ) := by rw [← hhn]
        constructor <;> omega
      · have hs0 : (s:ℤ) = (p:ℤ) * (h.natAbs : ℤ) := by
          rw [hs, if_neg (not_lt.2 h0)]
          push_cast
          ring
        have hhn : h = -(h.natAbs : ℤ) := by omega
        have e : (p:ℤ) * h = -((p:ℤ) * (h.natAbs : ℤ)) := by rw [← mul_neg, ← hhn]
        constructor <;> omega
    · rw [Int.modEq_iff_dvd]
      refine ⟨(t:ℤ) - ((p:ℤ) * b - s - 1) / (a:ℤ), ?_⟩
      have h1 := Int.emod_add_ediv ((p:ℤ) * b - s - 1) (a:ℤ)
      push_cast
      rw [hr0Z]
      linear_combination h1
  have hinj : Function.Injective (fun t => s + r0 + 1 + a * t) := by
    intro t u htu
    have : a * t = a * u := by
      simp only at htu
      omega
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at hcard
  refine le_trans ?_ (Nat.cast_le.2 hcard)
  have h1 : L < a * (L / a + 1) := Nat.lt_mul_div_succ L (by omega)
  have h2 : H ≤ 4 * (a * (L / a)) := by
    have e : a * (L / a + 1) = a * (L / a) + a := by ring
    omega
  rw [div_le_iff₀ (by have : (0:ℝ) < a := by exact_mod_cast ha
                      positivity)]
  have h3 : (H:ℝ) ≤ 4 * ((a:ℝ) * ((L / a : ℕ) : ℝ)) := by exact_mod_cast h2
  linarith

lemma norm_roundLattice_sub_le (ε : ℝ) (hε : 0 < ε) (z : ℂ) :
    ‖roundLattice ε z - z‖ ≤ ε^2 := by
  have key : ∀ t : ℝ, |((⌊t / ε^2 + 1/2⌋ : ℤ) : ℝ) * ε^2 - t| ≤ ε^2/2 := by
    intro t
    have h1 := Int.floor_le (t / ε^2 + 1/2)
    have h2 := Int.lt_floor_add_one (t / ε^2 + 1/2)
    have e : t / ε^2 * ε^2 = t := div_mul_cancel₀ _ (by positivity)
    rw [abs_le]
    constructor
    · have := mul_le_mul_of_nonneg_right h2.le (sq_nonneg ε)
      nlinarith
    · have := mul_le_mul_of_nonneg_right h1 (sq_nonneg ε)
      nlinarith
  have hre : (roundLattice ε z).re = ((⌊z.re / ε^2 + 1/2⌋ : ℤ) : ℝ) * ε^2 := by
    unfold roundLattice
    rw [← Complex.ofReal_pow]
    simp [-Complex.ofReal_pow]
  have him : (roundLattice ε z).im = ((⌊z.im / ε^2 + 1/2⌋ : ℤ) : ℝ) * ε^2 := by
    unfold roundLattice
    rw [← Complex.ofReal_pow]
    simp [-Complex.ofReal_pow]
  refine (Complex.abs_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re, Complex.sub_im, hre, him]
  have h1 := key z.re
  have h2 := key z.im
  linarith

end PrimeAveraging

open PrimeAveraging

set_option maxHeartbeats 1600000 in
/-- **Proposition 2.6** of `arXiv:1509.05422`. -/
theorem prop26 : Prop26Statement := by
  intro a b h ha _ c₀ hc₀
  obtain ⟨Y₀, hY₀6, hprimes⟩ := primes_lower
  refine ⟨c₀/32, by positivity, 1/(2 * ((h.natAbs : ℝ) + 1)), by positivity,
    fun ε hε hεle => ?_⟩
  have hk0 : (0:ℝ) ≤ (h.natAbs : ℝ) := Nat.cast_nonneg _
  have h1 : ε * (2 * ((h.natAbs : ℝ) + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).1 hεle
  have hε1 : ε ≤ 1/2 := by
    have := mul_nonneg hε.le hk0
    linarith
  have hε21 : ε^2 ≤ 1 := by nlinarith
  have hεh : ε^2 * (h.natAbs : ℝ) ≤ 1/2 := by
    have h2 : ε^2 * (h.natAbs : ℝ) ≤ ε * (h.natAbs : ℝ) :=
      mul_le_mul_of_nonneg_right (by nlinarith) hk0
    linarith
  refine ⟨max (max (Y₀/ε^2) (4 * a)) 2, le_trans (by norm_num) (le_max_right _ _),
    fun Hm hHm Hp hHp => ?_⟩
  have hHm2 : 2 ≤ Hm := le_trans (le_max_right _ _) hHm
  have hHp0 : 0 < Hp := by linarith
  have haR : (1:ℝ) ≤ a := by exact_mod_cast ha
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = c₀ * ε / (64 * a * (Hp+1)^2) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  obtain ⟨A₀, hA₀, hA⟩ := approx_affine_invariance ((a:ℝ) + Hp + 1) (by linarith) δ hδ0
  refine ⟨A₀, hA₀, fun A hAA x ω g₁ g₂ hAω hωx _ hg1 hg2 hg1u hg2u hX H hH1 hH2 => ?_⟩
  have hA' := hA A hAA x ω hAω hωx
  have hHY : Y₀ ≤ ε^2 * H := by
    have : Y₀/ε^2 ≤ (H:ℝ) :=
      le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hHm) hH1
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have h4a : 4 * a ≤ H := by
    have : ((4 * a : ℕ) : ℝ) ≤ H := by
      push_cast
      exact le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hHm) hH1
    exact_mod_cast this
  have hH2' : (2:ℝ) ≤ H := le_trans hHm2 hH1
  have hHpos : (0:ℝ) < H := by linarith
  have hlogH : 0 < Real.log H := Real.log_pos (by linarith)
  have hyH : ε^2 * (H:ℝ) ≤ H := mul_le_of_le_one_left hHpos.le hε21
  have hPmem : ∀ p ∈ primesPH ε H, p.Prime ∧ (p:ℝ) ≤ ε^2 * H := by
    intro p hp
    rw [primesPH, Finset.mem_filter, Finset.mem_Icc] at hp
    exact ⟨hp.2, le_trans (by exact_mod_cast hp.1.2) (Nat.floor_le (by positivity))⟩
  obtain ⟨X₀, hX₀⟩ : ∃ X₀ : ℂ, X₀ = logExpect x ω (fun n =>
      if Int.ModEq (a : ℤ) (n : ℤ) b then g₁ n * evalPos g₂ ((n : ℤ) + h) else 0) := ⟨_, rfl⟩
  rw [← hX₀] at hX
  have hexp : logExpect x ω (prop26Sum a b h ε H g₁ g₂)
      = ∑ p ∈ primesPH ε H, ∑ j ∈ Finset.Icc 1 H,
          if (1 ≤ (j:ℤ) + (p:ℤ) * h ∧ (j:ℤ) + (p:ℤ) * h ≤ (H:ℤ))
          then logExpect x ω (fun n => Yf a b h g₁ g₂ p (a * n + j)) else 0 := by
    have hpt : ∀ n : ℕ, 1 ≤ n → prop26Sum a b h ε H g₁ g₂ n
        = ∑ p ∈ primesPH ε H, ∑ j ∈ Finset.Icc 1 H,
          (if (1 ≤ (j:ℤ) + (p:ℤ) * h ∧ (j:ℤ) + (p:ℤ) * h ≤ (H:ℤ))
            then Yf a b h g₁ g₂ p (a * n + j) else 0) := by
      intro n _
      unfold prop26Sum
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj1 := (Finset.mem_Icc.1 hj).1
      have hm : (a:ℤ) * (n:ℤ) + (j:ℤ) = ((a * n + j : ℕ) : ℤ) := by push_cast; ring
      by_cases hV : (1 ≤ (j:ℤ) + (p:ℤ) * h ∧ (j:ℤ) + (p:ℤ) * h ≤ (H:ℤ))
      · rw [if_pos hV]
        unfold Yf
        rw [hm]
        by_cases hM : Int.ModEq ((a:ℤ) * (p:ℤ)) ((a * n + j : ℕ) : ℤ) ((p:ℤ) * b)
        · rw [if_pos ⟨hV, hM⟩, if_pos hM, evalPos_natCast g₁ (by omega)]
        · rw [if_neg (fun h' => hM h'.2), if_neg hM, mul_zero]
      · rw [if_neg hV, if_neg (fun h' => hV h'.1), mul_zero]
    rw [logExpect_congr x ω hpt, logExpect_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [logExpect_sum]
    exact Finset.sum_congr rfl fun j _ => logExpect_ite _ _ _ _
  have hmain : ∀ p ∈ primesPH ε H, ∀ j ∈ Finset.Icc 1 H,
      ‖(if (1 ≤ (j:ℤ) + (p:ℤ) * h ∧ (j:ℤ) + (p:ℤ) * h ≤ (H:ℤ))
          then logExpect x ω (fun n => Yf a b h g₁ g₂ p (a * n + j)) else 0)
        - (if (1 ≤ (j:ℤ) + (p:ℤ) * h ∧ (j:ℤ) + (p:ℤ) * h ≤ (H:ℤ))
              ∧ Int.ModEq (a:ℤ) ((p:ℤ) * b) (j:ℤ)
          then (a:ℂ) / p * X₀ else 0)‖ ≤ 2 * a * δ := by
    intro p hp j hj
    obtain ⟨hj1, hjH⟩ := Finset.mem_Icc.1 hj
    obtain ⟨hpp, hpy⟩ := hPmem p hp
    by_cases hV : (1 ≤ (j:ℤ) + (p:ℤ) * h ∧ (j:ℤ) + (p:ℤ) * h ≤ (H:ℤ))
    · have e : (if (1 ≤ (j:ℤ) + (p:ℤ) * h ∧ (j:ℤ) + (p:ℤ) * h ≤ (H:ℤ))
              ∧ Int.ModEq (a:ℤ) ((p:ℤ) * b) (j:ℤ) then (a:ℂ) / p * X₀ else 0)
          = if Int.ModEq (a:ℤ) ((p:ℤ) * b) (j:ℤ) then (a:ℂ) / p * X₀ else 0 :=
        if_congr (and_iff_right hV) rfl rfl
      rw [if_pos hV, e, hX₀]
      have hjR : (j:ℝ) ≤ H := by exact_mod_cast hjH
      exact single a p j b h x ω δ ((a:ℝ) + Hp + 1) g₁ g₂ hg1 hg2 hg1u hg2u hA' ha
        hpp.one_lt.le hj1 (by linarith) (by linarith) (by linarith)
    · rw [if_neg hV, if_neg (fun h' => hV h'.1), sub_zero, norm_zero]
      have := hδ0.le
      positivity
  have hM : ∑ p ∈ primesPH ε H, ∑ j ∈ Finset.Icc 1 H,
      (if (1 ≤ (j:ℤ) + (p:ℤ) * h ∧ (j:ℤ) + (p:ℤ) * h ≤ (H:ℤ))
          ∧ Int.ModEq (a:ℤ) ((p:ℤ) * b) (j:ℤ) then (a:ℂ) / p * X₀ else 0)
      = ((∑ p ∈ primesPH ε H, (a:ℝ) / p * (((Finset.Icc 1 H).filter (fun j : ℕ =>
          (1 ≤ (j:ℤ) + (p:ℤ) * h ∧ (j:ℤ) + (p:ℤ) * h ≤ (H:ℤ))
            ∧ Int.ModEq (a:ℤ) ((p:ℤ) * b) (j:ℤ))).card : ℝ) : ℝ) : ℂ) * X₀ := by
    rw [Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    push_cast
    ring
  have hlow : (H:ℝ)/4 * ∑ p ∈ primesPH ε H, (1:ℝ)/p
      ≤ ∑ p ∈ primesPH ε H, (a:ℝ) / p * (((Finset.Icc 1 H).filter (fun j : ℕ =>
          (1 ≤ (j:ℤ) + (p:ℤ) * h ∧ (j:ℤ) + (p:ℤ) * h ≤ (H:ℤ))
            ∧ Int.ModEq (a:ℤ) ((p:ℤ) * b) (j:ℤ))).card : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨hpp, hpy⟩ := hPmem p hp
    have hph : 2 * (p * h.natAbs) ≤ H := by
      have h2 : (p:ℝ) * (h.natAbs : ℝ) ≤ ε^2 * H * (h.natAbs : ℝ) :=
        mul_le_mul_of_nonneg_right hpy hk0
      have h3 := mul_le_mul_of_nonneg_left hεh hHpos.le
      have h4 : (2:ℝ) * ((p:ℝ) * (h.natAbs : ℝ)) ≤ H := by nlinarith
      exact_mod_cast h4
    have hc := count_lower a p H b h ha h4a hph
    have hp0 : (0:ℝ) < p := by exact_mod_cast hpp.pos
    have ha0 : (0:ℝ) < a := by linarith
    have e : (H:ℝ)/4 * (1/p) = (a:ℝ)/p * ((H:ℝ) / (4 * a)) := by field_simp; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hc (by positivity)
  have hs : 1/(4 * Real.log H) ≤ ∑ p ∈ primesPH ε H, (1:ℝ)/p := by
    refine le_trans ?_ (hprimes _ hHY)
    have hy1 : 1 < ε^2 * (H:ℝ) := by linarith
    have := Real.log_pos hy1
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hyH) (by norm_num))
  have hcard : ((primesPH ε H).card : ℝ) ≤ H + 1 := by
    have h2 : primesPH ε H ⊆ Finset.range (H+1) := fun p hp =>
      Finset.mem_range.2 (Nat.lt_succ_of_le (by exact_mod_cast le_trans (hPmem p hp).2 hyH))
    have h3 := Finset.card_le_card h2
    rw [Finset.card_range] at h3
    exact_mod_cast h3
  have herr := Finset.sum_le_card_nsmul (primesPH ε H) _ ((H:ℝ) * (2 * a * δ)) (fun p hp =>
    show ‖∑ j ∈ Finset.Icc 1 H,
        ((if (1 ≤ (j:ℤ) + (p:ℤ) * h ∧ (j:ℤ) + (p:ℤ) * h ≤ (H:ℤ))
          then logExpect x ω (fun n => Yf a b h g₁ g₂ p (a * n + j)) else 0)
        - (if (1 ≤ (j:ℤ) + (p:ℤ) * h ∧ (j:ℤ) + (p:ℤ) * h ≤ (H:ℤ))
              ∧ Int.ModEq (a:ℤ) ((p:ℤ) * b) (j:ℤ)
          then (a:ℂ) / p * X₀ else 0))‖ ≤ (H:ℝ) * (2 * a * δ) from by
      refine (norm_sum_le _ _).trans
        ((Finset.sum_le_card_nsmul _ _ _ (hmain p hp)).trans (le_of_eq ?_))
      rw [Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul])
  have herr' := (norm_sum_le _ _).trans herr
  simp only [Finset.sum_sub_distrib] at herr'
  rw [hM, nsmul_eq_mul, ← hexp] at herr'
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = ∑ p ∈ primesPH ε H, (a:ℝ) / p *
      (((Finset.Icc 1 H).filter (fun j : ℕ =>
          (1 ≤ (j:ℤ) + (p:ℤ) * h ∧ (j:ℤ) + (p:ℤ) * h ≤ (H:ℤ))
            ∧ Int.ModEq (a:ℤ) ((p:ℤ) * b) (j:ℤ))).card : ℝ) := ⟨_, rfl⟩
  rw [← hW] at herr' hlow
  have hW0 : 0 ≤ W := by
    rw [hW]
    exact Finset.sum_nonneg fun p _ => by positivity
  have t1 : ‖(W:ℂ) * X₀‖ - ‖logExpect x ω (prop26Sum a b h ε H g₁ g₂)‖
      ≤ ‖logExpect x ω (prop26Sum a b h ε H g₁ g₂) - (W:ℂ) * X₀‖ := by
    rw [norm_sub_rev]
    exact norm_sub_norm_le _ _
  have t2 : ‖(W:ℂ) * X₀‖ = W * ‖X₀‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hW0]
  have t3 : (H:ℝ)/4 * (1/(4 * Real.log H)) * (c₀ * ε) ≤ W * ‖X₀‖ := by
    have h31 : (H:ℝ)/4 * (1/(4 * Real.log H)) ≤ W :=
      le_trans (mul_le_mul_of_nonneg_left hs (by positivity)) hlow
    exact mul_le_mul h31 hX (by positivity) hW0
  have t4 : ((primesPH ε H).card : ℝ) * ((H:ℝ) * (2 * a * δ))
      ≤ c₀ * ε * H / (32 * Real.log H) := by
    have h41 : ((primesPH ε H).card : ℝ) * ((H:ℝ) * (2 * a * δ))
        ≤ (Hp+1) * (Hp * (2 * a * δ)) := by
      have := hδ0.le
      exact mul_le_mul (le_trans hcard (by linarith))
        (mul_le_mul_of_nonneg_right hH2 (by positivity)) (by positivity) (by linarith)
    have h42 : (Hp+1) * (Hp * (2 * a * δ)) ≤ c₀ * ε / 32 := by
      have ha0 : (a:ℝ) ≠ 0 := by positivity
      have hHp1 : Hp + 1 ≠ 0 := by linarith
      have e : (Hp+1) * (Hp * (2 * a * δ)) = c₀ * ε / 32 * (Hp / (Hp+1)) := by
        rw [hδ]
        field_simp
        ring
      rw [e]
      exact mul_le_of_le_one_right (by positivity)
        ((div_le_one (by linarith)).2 (by linarith))
    have h43 : c₀ * ε / 32 ≤ c₀ * ε * H / (32 * Real.log H) := by
      rw [le_div_iff₀ (by positivity)]
      have h5 : Real.log H ≤ H := Real.log_le_self hHpos.le
      have := mul_le_mul_of_nonneg_left h5 (show 0 ≤ c₀ * ε by positivity)
      linarith
    linarith
  have e1 : (H:ℝ)/4 * (1/(4 * Real.log H)) * (c₀ * ε) = c₀ * ε * H / (16 * Real.log H) := by
    field_simp
    ring
  have e2 : c₀/32 * ε * (H:ℝ) / Real.log H
      = c₀ * ε * H / (16 * Real.log H) - c₀ * ε * H / (32 * Real.log H) := by
    field_simp
    ring
  rw [e2]
  linarith

/-- The discretised bound (2.17) of `arXiv:1509.05422`. -/
theorem prop26_discretized : Prop26DiscretizedStatement := by
  intro a b h ha hh c₀ hc₀
  obtain ⟨c, hc, ε₀, hε₀, K⟩ := prop26 a b h ha hh c₀ hc₀
  have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  refine ⟨c/2, by positivity, min (min ε₀ (1/2)) (c / (36 * Real.log 4)),
    lt_min (lt_min hε₀ (by norm_num)) (by positivity), fun ε hε hεle => ?_⟩
  have h1 : ε ≤ ε₀ := le_trans hεle (le_trans (min_le_left _ _) (min_le_left _ _))
  have h2 : ε ≤ 1/2 := le_trans hεle (le_trans (min_le_left _ _) (min_le_right _ _))
  have h3 : ε * (36 * Real.log 4) ≤ c :=
    (le_div_iff₀ (by positivity)).1 (le_trans hεle (min_le_right _ _))
  have hε21 : ε^2 ≤ 1 := by nlinarith
  obtain ⟨H₀, hH₀, K1⟩ := K ε hε h1
  refine ⟨max H₀ (max (4/ε^4) 2), le_trans hH₀ (le_max_left _ _), fun Hm hHm Hp hHp => ?_⟩
  obtain ⟨A₀, hA₀, K2⟩ := K1 Hm (le_trans (le_max_left _ _) hHm) Hp hHp
  refine ⟨A₀, hA₀, fun A hA x ω g₁ g₂ hAω hωx hωl hg1 hg2 hg1u hg2u hX N hN1 hN2 => ?_⟩
  have main := K2 A hA x ω g₁ g₂ hAω hωx hωl hg1 hg2 hg1u hg2u hX N hN1 hN2
  have hN4 : 4/ε^4 ≤ (N:ℝ) :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hHm) hN1
  have hN2' : 2 ≤ N := by
    have : (2:ℝ) ≤ N :=
      le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hHm) hN1
    exact_mod_cast this
  have hb := CircleMethod.primesPH_bounds ε hε N hN2' hN4
  have hlogN : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hsum0 : 0 ≤ ∑ p ∈ primesPH ε N, (1:ℝ)/p := Finset.sum_nonneg fun p _ => by positivity
  have hpt : ∀ n : ℕ, 1 ≤ n →
      ‖prop26SumRounded a b h ε N g₁ g₂ n - prop26Sum a b h ε N g₁ g₂ n‖
        ≤ 3 * ε^2 * ((N:ℝ) * ∑ p ∈ primesPH ε N, (1:ℝ)/p + (primesPH ε N).card) := by
    intro n hn
    have hterm : ∀ p ∈ primesPH ε N,
        ‖starRingEnd ℂ (g₁ p * g₂ p) * (∑ j ∈ Finset.Icc 1 N,
            if (1 ≤ (j : ℤ) + (p : ℤ) * h ∧ (j : ℤ) + (p : ℤ) * h ≤ (N : ℤ)) ∧
                Int.ModEq ((a : ℤ) * (p : ℤ)) ((a : ℤ) * (n : ℤ) + (j : ℤ)) ((p : ℤ) * b)
            then gRounded ε g₁ (((a : ℤ) * (n : ℤ) + (j : ℤ)).toNat) *
                 gRounded ε g₂ (((a : ℤ) * (n : ℤ) + (j : ℤ) + (p : ℤ) * h).toNat)
            else 0)
          - starRingEnd ℂ (g₁ p * g₂ p) * (∑ j ∈ Finset.Icc 1 N,
            if (1 ≤ (j : ℤ) + (p : ℤ) * h ∧ (j : ℤ) + (p : ℤ) * h ≤ (N : ℤ)) ∧
                Int.ModEq ((a : ℤ) * (p : ℤ)) ((a : ℤ) * (n : ℤ) + (j : ℤ)) ((p : ℤ) * b)
            then evalPos g₁ ((a : ℤ) * (n : ℤ) + (j : ℤ)) *
                 evalPos g₂ ((a : ℤ) * (n : ℤ) + (j : ℤ) + (p : ℤ) * h)
            else 0)‖ ≤ 3 * ε^2 * ((N:ℝ)/p + 1) := by
      intro p hp
      have hpp : p.Prime := (Finset.mem_filter.1 hp).2
      rw [← mul_sub, norm_mul, RCLike.norm_conj, norm_mul, hg1u p hpp.one_lt.le,
        hg2u p hpp.one_lt.le, one_mul, one_mul, ← Finset.sum_sub_distrib]
      have hj : ∀ j ∈ Finset.Icc 1 N,
          ‖(if (1 ≤ (j : ℤ) + (p : ℤ) * h ∧ (j : ℤ) + (p : ℤ) * h ≤ (N : ℤ)) ∧
                Int.ModEq ((a : ℤ) * (p : ℤ)) ((a : ℤ) * (n : ℤ) + (j : ℤ)) ((p : ℤ) * b)
            then gRounded ε g₁ (((a : ℤ) * (n : ℤ) + (j : ℤ)).toNat) *
                 gRounded ε g₂ (((a : ℤ) * (n : ℤ) + (j : ℤ) + (p : ℤ) * h).toNat)
            else 0)
            - (if (1 ≤ (j : ℤ) + (p : ℤ) * h ∧ (j : ℤ) + (p : ℤ) * h ≤ (N : ℤ)) ∧
                Int.ModEq ((a : ℤ) * (p : ℤ)) ((a : ℤ) * (n : ℤ) + (j : ℤ)) ((p : ℤ) * b)
            then evalPos g₁ ((a : ℤ) * (n : ℤ) + (j : ℤ)) *
                 evalPos g₂ ((a : ℤ) * (n : ℤ) + (j : ℤ) + (p : ℤ) * h)
            else 0)‖
          ≤ if (1 ≤ (j : ℤ) + (p : ℤ) * h ∧ (j : ℤ) + (p : ℤ) * h ≤ (N : ℤ)) ∧
                Int.ModEq ((a : ℤ) * (p : ℤ)) ((a : ℤ) * (n : ℤ) + (j : ℤ)) ((p : ℤ) * b)
              then 3 * ε^2 else 0 := by
        intro j hj
        have hj1 := (Finset.mem_Icc.1 hj).1
        split_ifs with hC
        · obtain ⟨⟨hv1, _⟩, _⟩ := hC
          have hm : (1:ℤ) ≤ (a:ℤ) * (n:ℤ) + (j:ℤ) := by
            have : (0:ℤ) ≤ (a:ℤ) * (n:ℤ) := by positivity
            omega
          have hm2 : (1:ℤ) ≤ (a:ℤ) * (n:ℤ) + (j:ℤ) + (p:ℤ) * h := by
            have : (0:ℤ) ≤ (a:ℤ) * (n:ℤ) := by positivity
            linarith
          obtain ⟨m1, hm1⟩ : ∃ m : ℕ, m = ((a:ℤ) * (n:ℤ) + (j:ℤ)).toNat := ⟨_, rfl⟩
          obtain ⟨m2, hm2'⟩ : ∃ m : ℕ, m = ((a:ℤ) * (n:ℤ) + (j:ℤ) + (p:ℤ) * h).toNat :=
            ⟨_, rfl⟩
          have e1 : evalPos g₁ ((a : ℤ) * (n : ℤ) + (j : ℤ)) = g₁ m1 := by
            rw [evalPos, if_pos (by omega), hm1]
          have e2 : evalPos g₂ ((a : ℤ) * (n : ℤ) + (j : ℤ) + (p : ℤ) * h) = g₂ m2 := by
            rw [evalPos, if_pos (by omega), hm2']
          have hm11 : 1 ≤ m1 := by omega
          have hm21 : 1 ≤ m2 := by omega
          rw [e1, e2, ← hm1, ← hm2']
          unfold gRounded
          have d1 := norm_roundLattice_sub_le ε hε (g₁ m1)
          have d2 := norm_roundLattice_sub_le ε hε (g₂ m2)
          have u2 : ‖roundLattice ε (g₂ m2)‖ ≤ 2 := by
            have := norm_le_norm_add_norm_sub' (roundLattice ε (g₂ m2)) (g₂ m2)
            rw [hg2u m2 hm21] at this
            linarith
          have e : roundLattice ε (g₁ m1) * roundLattice ε (g₂ m2) - g₁ m1 * g₂ m2
              = (roundLattice ε (g₁ m1) - g₁ m1) * roundLattice ε (g₂ m2)
                + g₁ m1 * (roundLattice ε (g₂ m2) - g₂ m2) := by ring
          rw [e]
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, hg1u m1 hm11, one_mul]
          have := mul_le_mul d1 u2 (norm_nonneg _) (sq_nonneg ε)
          linarith
        · simp
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hj).trans ?_)
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hc1 : ((Finset.Icc 1 N).filter (fun j : ℕ =>
          (1 ≤ (j : ℤ) + (p : ℤ) * h ∧ (j : ℤ) + (p : ℤ) * h ≤ (N : ℤ)) ∧
            Int.ModEq ((a : ℤ) * (p : ℤ)) ((a : ℤ) * (n : ℤ) + (j : ℤ)) ((p : ℤ) * b))).card
          ≤ N / p + 1 := by
        refine (Finset.card_le_card_of_injOn (fun j => j / p) (t := Finset.range (N/p+1))
          ?_ ?_).trans (Finset.card_range _).le
        · intro j hj'
          have hjN := (Finset.mem_Icc.1 (Finset.mem_filter.1 hj').1).2
          exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right hjN))
        · intro j hj' k hk hjk
          have c1 := (Finset.mem_filter.1 hj').2.2
          have c2 := (Finset.mem_filter.1 hk).2.2
          have c3 : Int.ModEq (p:ℤ) (j:ℤ) (k:ℤ) :=
            Int.ModEq.add_left_cancel' _ ((c1.trans c2.symm).of_dvd (dvd_mul_left _ _))
          have c4 : j % p = k % p := Int.natCast_modEq_iff.1 c3
          have c5 : j / p = k / p := hjk
          calc j = p * (j / p) + j % p := (Nat.div_add_mod j p).symm
            _ = p * (k / p) + k % p := by rw [c4, c5]
            _ = k := Nat.div_add_mod k p
      refine le_trans (b := ((N / p + 1 : ℕ) : ℝ)) (by exact_mod_cast hc1) ?_
      push_cast
      exact add_le_add_right Nat.cast_div_le 1
    unfold prop26SumRounded prop26Sum
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans (le_of_eq ?_))
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.mul_sum (primesPH ε N) _ (N:ℝ)]
    simp only [mul_one_div]
  have herr := norm_logExpect_sub_le x ω _ _ _ (by positivity) hpt
  have hfin : 3 * ε^2 * ((N:ℝ) * ∑ p ∈ primesPH ε N, (1:ℝ)/p + (primesPH ε N).card)
      ≤ c/2 * ε * N / Real.log N := by
    rw [le_div_iff₀ hlogN]
    have b1 : (N:ℝ) * (∑ p ∈ primesPH ε N, (1:ℝ)/p) * Real.log N
        ≤ N * (4 * Real.log 4) := by
      have := (le_div_iff₀ hlogN).1 hb.2
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
    have b2 : ((primesPH ε N).card : ℝ) * Real.log N ≤ 2 * Real.log 4 * N :=
      hb.1.trans (mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (Nat.cast_nonneg _) hε21) (by positivity))
    have b4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ ε * (N:ℝ) / 2 by positivity)
    calc 3 * ε^2 * ((N:ℝ) * ∑ p ∈ primesPH ε N, (1:ℝ)/p + (primesPH ε N).card) * Real.log N
        = 3 * ε^2 * ((N:ℝ) * (∑ p ∈ primesPH ε N, (1:ℝ)/p) * Real.log N
            + (primesPH ε N).card * Real.log N) := by ring
      _ ≤ 3 * ε^2 * (N * (4 * Real.log 4) + 2 * Real.log 4 * N) :=
          mul_le_mul_of_nonneg_left (add_le_add b1 b2) (by positivity)
      _ = ε * (36 * Real.log 4) * (ε * N / 2) := by ring
      _ ≤ c * (ε * N / 2) := b4
      _ = c/2 * ε * N := by ring
  have t1 := norm_sub_norm_le (logExpect x ω (prop26Sum a b h ε N g₁ g₂))
    (logExpect x ω (prop26SumRounded a b h ε N g₁ g₂))
  rw [norm_sub_rev] at t1
  have e : c * ε * (N:ℝ) / Real.log N = c/2 * ε * N / Real.log N + c/2 * ε * N / Real.log N := by
    ring
  linarith

end ErdosDiscrepancy.Impl.LogAveragedElliott
