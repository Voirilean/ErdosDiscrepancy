import Mathlib
import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound.HalaszProp.Shiu.PrimeAux

/-!
# Rankin / Euler-product bounds for Shiu's Brun–Titchmarsh theorem

* `shiu_smooth_rankin`: Rankin's bound for the number of smooth integers.
* `shiu_smooth_recip_sum_le`: Shiu, Lemma 3.
* `shiu_rough_recip_sum_le`: Shiu, Lemma 4.
-/

noncomputable section

open scoped Classical BigOperators
open ErdosDiscrepancy.Specs.Statements

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound.ShiuAux

private lemma smooth_sum_le_prod (f : ℕ →*₀ ℝ) (hf0 : ∀ n : ℕ, 0 ≤ f n)
    (hf1 : ∀ p : ℕ, p.Prime → f p < 1) (M : ℕ) (S : Finset ℕ)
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

private lemma prod_inv_le_exp (s : Finset ℕ) (x b : ℕ → ℝ) (hx1 : ∀ p ∈ s, x p < 1)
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

private def cmDiv (g : ℕ → ℝ) (h1 : g 1 = 1)
    (hm : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → g (m * n) = g m * g n) (s : ℝ) : ℕ →*₀ ℝ where
  toFun n := if n = 0 then 0 else g n / (n : ℝ) ^ s
  map_zero' := if_pos rfl
  map_one' := by simp [h1]
  map_mul' m n := by
    change (if m * n = 0 then (0 : ℝ) else g (m * n) / ((m * n : ℕ) : ℝ) ^ s) =
      (if m = 0 then 0 else g m / (m : ℝ) ^ s) * (if n = 0 then 0 else g n / (n : ℝ) ^ s)
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · simp
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp
    rw [if_neg (Nat.mul_pos hm0 hn0).ne', if_neg hm0.ne', if_neg hn0.ne', hm m n hm0 hn0,
      Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n), mul_div_mul_comm]

private lemma cmDiv_apply {g : ℕ → ℝ} {h1 : g 1 = 1}
    {hm : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → g (m * n) = g m * g n} {s : ℝ} {n : ℕ} (hn : n ≠ 0) :
    cmDiv g h1 hm s n = g n / (n : ℝ) ^ s := by
  change (if n = 0 then 0 else g n / (n : ℝ) ^ s) = _
  rw [if_neg hn]

private lemma cmDiv_nonneg {g : ℕ → ℝ} {h1 : g 1 = 1}
    {hm : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → g (m * n) = g m * g n} {s : ℝ}
    (hg : ∀ n : ℕ, 1 ≤ n → 0 ≤ g n) (n : ℕ) : 0 ≤ cmDiv g h1 hm s n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [map_zero]
  · rw [cmDiv_apply hn.ne']
    exact div_nonneg (hg n hn) (Real.rpow_nonneg (Nat.cast_nonneg n) _)

private lemma cm_real {g : ℕ → ℝ} (hg : IsCompletelyMultiplicative (fun n => (g n : ℂ))) :
    g 1 = 1 ∧ ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → g (m * n) = g m * g n := by
  refine ⟨?_, fun m n hm hn => ?_⟩
  · have h : ((g 1 : ℝ) : ℂ) = 1 := hg.1
    exact_mod_cast h
  · have h : ((g (m * n) : ℝ) : ℂ) = (g m : ℂ) * (g n : ℂ) := hg.2 m n hm hn
    exact_mod_cast h

/-- **Rankin's bound** for smooth integers (Shiu, Lemma 1 tool). -/
theorem shiu_smooth_rankin : ∀ z w δ : ℝ, 2 ≤ z → 2 ≤ w → 0 < δ → δ ≤ 1 →
    (((Finset.Icc 1 ⌊z⌋₊).filter
        (fun n : ℕ => ∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) ≤ w)).card : ℝ) ≤
      Real.exp (δ * Real.log z +
        (1 / δ) * ∑ p ∈ (Finset.Icc 2 ⌊w⌋₊).filter Nat.Prime, 1 / Real.log (p : ℝ)) := by
  intro z w δ hz _ hδ _
  have hz0 : 0 < z := by linarith
  set f : ℕ →*₀ ℝ := cmDiv (fun _ => 1) rfl (fun _ _ _ _ => (one_mul 1).symm) δ with hf
  have hfdef : ∀ n : ℕ, n ≠ 0 → f n = 1 / (n : ℝ) ^ δ := fun n hn => by
    rw [hf, cmDiv_apply hn]
  have hf0 : ∀ n : ℕ, 0 ≤ f n := fun n => by
    rw [hf]
    exact cmDiv_nonneg (fun _ _ => zero_le_one) n
  have hfprime : ∀ p : ℕ, p.Prime → f p < 1 ∧ f p / (1 - f p) ≤
      1 / δ * (1 / Real.log p) := by
    intro p hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have hlog : 0 < Real.log p := Real.log_pos hp1
    have hpow : δ * Real.log p + 1 ≤ (p : ℝ) ^ δ := by
      rw [Real.rpow_def_of_pos (by linarith), mul_comm δ]
      exact Real.add_one_le_exp _
    have hδlog : 0 < δ * Real.log p := mul_pos hδ hlog
    have hP : 1 < (p : ℝ) ^ δ := by linarith
    have hP0 : (p : ℝ) ^ δ ≠ 0 := by linarith
    have hinv : ((p : ℝ) ^ δ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hP
    have h1 : 1 - ((p : ℝ) ^ δ)⁻¹ ≠ 0 := by linarith
    have h2 : (p : ℝ) ^ δ - 1 ≠ 0 := by linarith
    rw [hfdef p hp.ne_zero, one_div ((p : ℝ) ^ δ)]
    refine ⟨hinv, ?_⟩
    have key : ((p : ℝ) ^ δ)⁻¹ / (1 - ((p : ℝ) ^ δ)⁻¹) = 1 / ((p : ℝ) ^ δ - 1) := by
      rw [div_eq_div_iff h1 h2, mul_sub, inv_mul_cancel₀ hP0, mul_one, one_mul]
    rw [key, one_div_mul_one_div]
    exact one_div_le_one_div_of_le hδlog (by linarith)
  set S := (Finset.Icc 1 ⌊z⌋₊).filter
    (fun n : ℕ => ∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) ≤ w) with hSdef
  have hcard : (S.card : ℝ) ≤ z ^ δ * ∑ n ∈ S, f n := by
    rw [Finset.mul_sum, Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_le_sum (fun n hn => ?_)
    rw [hSdef, Finset.mem_filter, Finset.mem_Icc] at hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn.1.1
    have hnz : (n : ℝ) ≤ z := le_trans (by exact_mod_cast hn.1.2) (Nat.floor_le hz0.le)
    have hnne : n ≠ 0 := by
      have := hn.1.1
      omega
    rw [hfdef n hnne, mul_one_div, Nat.cast_one, one_le_div (Real.rpow_pos_of_pos hn0 _)]
    exact Real.rpow_le_rpow hn0.le hnz hδ.le
  have hsum := smooth_sum_le_prod f hf0 (fun p hp => (hfprime p hp).1) ⌊w⌋₊ S
    (fun n hn p hp hpn => by
      rw [hSdef, Finset.mem_filter] at hn
      exact Nat.le_floor (hn.2 p hp hpn))
  have hprod := prod_inv_le_exp ((Finset.Icc 2 ⌊w⌋₊).filter Nat.Prime) (fun p => f p)
    (fun p => 1 / δ * (1 / Real.log p))
    (fun p hp => (hfprime p (Finset.mem_filter.1 hp).2).1)
    (fun p hp => (hfprime p (Finset.mem_filter.1 hp).2).2)
  rw [← Finset.mul_sum] at hprod
  have hzpow : z ^ δ = Real.exp (δ * Real.log z) := by
    rw [Real.rpow_def_of_pos hz0, mul_comm]
  rw [Real.exp_add, ← hzpow]
  exact hcard.trans
    (mul_le_mul_of_nonneg_left (hsum.trans hprod) (Real.rpow_nonneg hz0.le _))

/-- **Shiu, Lemma 3**. -/
theorem shiu_smooth_recip_sum_le : ∃ C : ℝ, 0 < C ∧
    ∀ (g : ℕ → ℝ),
      IsCompletelyMultiplicative (fun n => (g n : ℂ)) →
      (∀ n : ℕ, 1 ≤ n → 0 ≤ g n ∧ g n ≤ 1) →
      ∀ z : ℝ, 2 ≤ z →
        ∑ n ∈ Finset.Icc 1 ⌊z⌋₊, g n / (n : ℝ) ≤
          C * Real.exp (∑ p ∈ (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime, g p / (p : ℝ)) := by
  refine ⟨Real.exp 2, Real.exp_pos _, fun g hg hg01 z _ => ?_⟩
  obtain ⟨h1, hm⟩ := cm_real hg
  set f : ℕ →*₀ ℝ := cmDiv g h1 hm 1 with hf
  have hfdef : ∀ n : ℕ, n ≠ 0 → f n = g n / (n : ℝ) := fun n hn => by
    rw [hf, cmDiv_apply hn, Real.rpow_one]
  have hf0 : ∀ n : ℕ, 0 ≤ f n := fun n => by
    rw [hf]
    exact cmDiv_nonneg (fun k hk => (hg01 k hk).1) n
  have hfprime : ∀ p : ℕ, p.Prime → f p < 1 ∧ f p / (1 - f p) ≤
      g p / (p : ℝ) + 2 * (1 / (p : ℝ) ^ 2) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hp0 : (0 : ℝ) < p := by linarith
    have hgp := hg01 p hp.pos
    rw [hfdef p hp.ne_zero]
    have hx0 : 0 ≤ g p / (p : ℝ) := div_nonneg hgp.1 hp0.le
    have hx1 : g p / (p : ℝ) ≤ 1 / (p : ℝ) := div_le_div_of_nonneg_right hgp.2 hp0.le
    have hhalf : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    have hsq : (g p / (p : ℝ)) ^ 2 ≤ 1 / (p : ℝ) ^ 2 := by
      rw [← one_div_pow]
      exact pow_le_pow_left₀ hx0 hx1 2
    obtain ⟨x, hx⟩ : ∃ x, x = g p / (p : ℝ) := ⟨_, rfl⟩
    rw [← hx] at hx0 hx1 hsq ⊢
    have hxhalf : x ≤ 1 / 2 := hx1.trans hhalf
    refine ⟨by linarith, ?_⟩
    have h3 : x / (1 - x) ≤ x + 2 * x ^ 2 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [mul_nonneg (sq_nonneg x) (by linarith : (0 : ℝ) ≤ 1 - 2 * x)]
    linarith
  have hsumeq : ∑ n ∈ Finset.Icc 1 ⌊z⌋₊, g n / (n : ℝ) = ∑ n ∈ Finset.Icc 1 ⌊z⌋₊, f n :=
    Finset.sum_congr rfl fun n hn => (hfdef n (by
      have := (Finset.mem_Icc.1 hn).1
      omega)).symm
  rw [hsumeq]
  have hsum := smooth_sum_le_prod f hf0 (fun p hp => (hfprime p hp).1) ⌊z⌋₊
    (Finset.Icc 1 ⌊z⌋₊) (fun n hn p _ hpn =>
      (Nat.le_of_dvd (Finset.mem_Icc.1 hn).1 hpn).trans (Finset.mem_Icc.1 hn).2)
  have hprod := prod_inv_le_exp ((Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime) (fun p => f p)
    (fun p => g p / (p : ℝ) + 2 * (1 / (p : ℝ) ^ 2))
    (fun p hp => (hfprime p (Finset.mem_filter.1 hp).2).1)
    (fun p hp => (hfprime p (Finset.mem_filter.1 hp).2).2)
  refine (hsum.trans hprod).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have := shiu_prime_inv_sq_le_one ⌊z⌋₊
  linarith

set_option maxHeartbeats 1000000 in
/-- **Shiu, Lemma 4**. -/
theorem shiu_rough_recip_sum_le : ∃ C : ℝ, 0 < C ∧ ∃ z₀ : ℝ, 2 ≤ z₀ ∧
    ∀ (g : ℕ → ℝ),
      IsCompletelyMultiplicative (fun n => (g n : ℂ)) →
      (∀ n : ℕ, 1 ≤ n → 0 ≤ g n ∧ g n ≤ 1) →
      ∀ z r : ℝ, z₀ ≤ z → 2 ≤ r →
        r ≤ Real.log z / Real.log (Real.log z * Real.log (Real.log z)) →
        ∑ b ∈ ((Finset.Icc 1 ⌊z⌋₊).filter (fun b : ℕ =>
            z ^ ((1 : ℝ) / 2) ≤ (b : ℝ) ∧
            ∀ p : ℕ, p.Prime → p ∣ b → (p : ℝ) ≤ z ^ ((1 : ℝ) / r))),
          g b / (b : ℝ) ≤
          C * Real.exp (∑ p ∈ (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime, g p / (p : ℝ)) *
            Real.exp (-(r * Real.log r / 16)) := by
  obtain ⟨C₁, hC₁, hlogdiv⟩ := shiu_prime_log_div_sum_bound
  have hK2sum : Summable (fun n : ℕ => 1 / (n : ℝ) ^ ((3 : ℝ) / 2)) :=
    Real.summable_one_div_nat_rpow.2 (by norm_num)
  obtain ⟨K₂, hK₂⟩ : ∃ K : ℝ, K = ∑' n : ℕ, 1 / (n : ℝ) ^ ((3 : ℝ) / 2) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = max 2 ((4 * C₁) ^ ((4 : ℝ) / 3)) := ⟨_, rfl⟩
  have hR2 : 2 ≤ R := hR ▸ le_max_left _ _
  have hlogR : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
  obtain ⟨K₃, hK₃⟩ : ∃ K : ℝ, K = C₁ / 4 * R ^ ((1 : ℝ) / 4) * Real.log R := ⟨_, rfl⟩
  have hK₃0 : 0 ≤ K₃ := by
    rw [hK₃]
    exact mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _)) hlogR
  have hexp3 := Real.add_one_le_exp (3 : ℝ)
  refine ⟨Real.exp (3 * K₂ + K₃), Real.exp_pos _, Real.exp 3, by linarith, ?_⟩
  intro g hg hg01 z r hz hr hrz
  have hz0 : 0 < z := lt_of_lt_of_le (Real.exp_pos 3) hz
  have hz1 : 1 ≤ z := by linarith
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log z := ⟨_, rfl⟩
  rw [← hL] at hrz
  have hL3 : 3 ≤ L := by
    rw [hL]
    exact (Real.le_log_iff_exp_le hz0).2 hz
  have hlogL : 1 ≤ Real.log L := by
    have he : Real.exp 1 ≤ L := by
      have := Real.exp_one_lt_d9
      linarith
    exact (Real.le_log_iff_exp_le (by linarith)).2 he
  have hLL : L ≤ L * Real.log L := le_mul_of_one_le_right (by linarith) hlogL
  have hden : 1 ≤ Real.log (L * Real.log L) :=
    le_trans hlogL (Real.log_le_log (by linarith) hLL)
  have hr0 : 0 < r := by linarith
  have hlogr : 0 < Real.log r := Real.log_pos (by linarith)
  have hrden : r * Real.log (L * Real.log L) ≤ L := by
    rwa [le_div_iff₀ (by linarith)] at hrz
  have hrL : r ≤ L * Real.log L := by
    have : r * 1 ≤ r * Real.log (L * Real.log L) := mul_le_mul_of_nonneg_left hden hr0.le
    linarith
  have hlogr_le : Real.log r ≤ Real.log (L * Real.log L) := Real.log_le_log hr0 hrL
  have hrlogr : r * Real.log r ≤ L :=
    (mul_le_mul_of_nonneg_left hlogr_le hr0.le).trans hrden
  have hrlogr0 : 0 ≤ r * Real.log r := mul_nonneg hr0.le hlogr.le
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 - r * Real.log r / (4 * L) := ⟨_, rfl⟩
  have h1δ : 1 - δ = r * Real.log r / (4 * L) := by
    rw [hδ]; ring
  have hδ0 : 0 ≤ 1 - δ := by
    rw [h1δ]
    exact div_nonneg hrlogr0 (by linarith)
  have hδ34 : 3 / 4 ≤ δ := by
    have : r * Real.log r / (4 * L) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = z ^ ((1 : ℝ) / r) := ⟨_, rfl⟩
  rw [← hy]
  have hy0 : 0 < y := hy ▸ Real.rpow_pos_of_pos hz0 _
  have hlogy : Real.log y = L / r := by
    rw [hy, Real.log_rpow hz0, hL]; ring
  have hy2 : 2 ≤ y := by
    have h1 : 1 ≤ Real.log y := by
      rw [hlogy, le_div_iff₀ hr0, one_mul]
      exact le_trans (le_mul_of_one_le_right hr0.le hden) hrden
    have h2 := (Real.le_log_iff_exp_le hy0).1 h1
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hyz : ⌊y⌋₊ ≤ ⌊z⌋₊ := by
    refine Nat.floor_le_floor ?_
    calc y ≤ z ^ (1 : ℝ) := by
          rw [hy]
          exact Real.rpow_le_rpow_of_exponent_le hz1 (by rw [div_le_one hr0]; linarith)
      _ = z := Real.rpow_one z
  obtain ⟨h1, hm⟩ := cm_real hg
  set f : ℕ →*₀ ℝ := cmDiv g h1 hm δ with hf
  have hfdef : ∀ n : ℕ, n ≠ 0 → f n = g n / (n : ℝ) ^ δ := fun n hn => by
    rw [hf, cmDiv_apply hn]
  have hf0 : ∀ n : ℕ, 0 ≤ f n := fun n => by
    rw [hf]
    exact cmDiv_nonneg (fun k hk => (hg01 k hk).1) n
  have h32 : (3 : ℝ) / 2 ≤ (2 : ℝ) ^ ((3 : ℝ) / 4) := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
    have h2 := Real.log_two_gt_d9
    have h3 : Real.log (3 / 2) ≤ Real.log 2 * (3 / 4) := by linarith
    have h4 := Real.exp_le_exp.2 h3
    rw [Real.exp_log (by norm_num)] at h4
    rwa [Real.rpow_def_of_pos (by norm_num)]
  have hfprime : ∀ p : ℕ, p.Prime → p ≤ ⌊y⌋₊ → f p < 1 ∧ f p / (1 - f p) ≤
      g p / (p : ℝ) + (1 - δ) * r ^ ((1 : ℝ) / 4) * (Real.log p / p) +
        3 * (1 / (p : ℝ) ^ ((3 : ℝ) / 2)) := by
    intro p hp hpy
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hp0 : (0 : ℝ) < p := by linarith
    have hpy' : (p : ℝ) ≤ y := le_trans (by exact_mod_cast hpy) (Nat.floor_le hy0.le)
    have hgp := hg01 p hp.pos
    have hpδ : 0 < (p : ℝ) ^ δ := Real.rpow_pos_of_pos hp0 _
    have hpδ32 : (3 : ℝ) / 2 ≤ (p : ℝ) ^ δ :=
      calc (3 : ℝ) / 2 ≤ (2 : ℝ) ^ ((3 : ℝ) / 4) := h32
        _ ≤ (p : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow (by norm_num) hp2 (by norm_num)
        _ ≤ (p : ℝ) ^ δ := Real.rpow_le_rpow_of_exponent_le (by linarith) hδ34
    have hx0 : 0 ≤ g p / (p : ℝ) ^ δ := div_nonneg hgp.1 hpδ.le
    have hx1 : g p / (p : ℝ) ^ δ ≤ 1 / (p : ℝ) ^ δ := div_le_div_of_nonneg_right hgp.2 hpδ.le
    have hx23 : g p / (p : ℝ) ^ δ ≤ 2 / 3 := by
      refine hx1.trans ?_
      rw [div_le_iff₀ hpδ]
      linarith
    have hsq : (g p / (p : ℝ) ^ δ) ^ 2 ≤ 1 / (p : ℝ) ^ ((3 : ℝ) / 2) := by
      refine (pow_le_pow_left₀ hx0 hx1 2).trans ?_
      have hpow : (p : ℝ) ^ ((3 : ℝ) / 2) ≤ ((p : ℝ) ^ δ) ^ 2 := by
        rw [← Real.rpow_natCast ((p : ℝ) ^ δ) 2, ← Real.rpow_mul hp0.le]
        refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
        push_cast
        linarith
      rw [one_div_pow]
      exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hp0 _) hpow
    have hdiff : g p / (p : ℝ) ^ δ ≤
        g p / (p : ℝ) + (1 - δ) * r ^ ((1 : ℝ) / 4) * (Real.log p / p) := by
      have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
      obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (1 - δ) * Real.log p := ⟨_, rfl⟩
      have ht0 : 0 ≤ t := ht ▸ mul_nonneg hδ0 hlogp
      have hpinv : 1 / (p : ℝ) ^ δ = Real.exp t / p := by
        have e1 : (p : ℝ) ^ δ * Real.exp t = p := by
          rw [Real.rpow_def_of_pos hp0, ← Real.exp_add, ht,
            show Real.log p * δ + (1 - δ) * Real.log p = Real.log p by ring,
            Real.exp_log hp0]
        rw [div_eq_div_iff hpδ.ne' hp0.ne', one_mul, mul_comm]
        exact e1.symm
      have het : Real.exp t ≤ r ^ ((1 : ℝ) / 4) := by
        rw [Real.rpow_def_of_pos hr0]
        refine Real.exp_le_exp.2 ?_
        have hle : Real.log p ≤ L / r := hlogy ▸ Real.log_le_log hp0 hpy'
        calc t = (1 - δ) * Real.log p := ht
          _ ≤ (1 - δ) * (L / r) := mul_le_mul_of_nonneg_left hle hδ0
          _ = Real.log r * (1 / 4) := by
            have hL0 : L ≠ 0 := by linarith
            rw [h1δ]
            field_simp
            ring
      have hexp1 : Real.exp t - 1 ≤ t * Real.exp t := by
        have h := Real.add_one_le_exp (-t)
        have h' := mul_le_mul_of_nonneg_right h (Real.exp_pos t).le
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h'
        nlinarith only [h']
      have hexp2 : Real.exp t - 1 ≤ t * r ^ ((1 : ℝ) / 4) :=
        hexp1.trans (mul_le_mul_of_nonneg_left het ht0)
      have h0e : 0 ≤ Real.exp t - 1 := by
        have := Real.add_one_le_exp t
        linarith
      have hmain : g p * (Real.exp t - 1) ≤ t * r ^ ((1 : ℝ) / 4) := by
        calc g p * (Real.exp t - 1) ≤ 1 * (Real.exp t - 1) :=
              mul_le_mul_of_nonneg_right hgp.2 h0e
          _ ≤ t * r ^ ((1 : ℝ) / 4) := by rw [one_mul]; exact hexp2
      have e2 : g p / (p : ℝ) ^ δ = g p / p + g p * (Real.exp t - 1) / p := by
        rw [div_eq_mul_one_div (g p) ((p : ℝ) ^ δ), hpinv]
        ring
      have e3 : (1 - δ) * r ^ ((1 : ℝ) / 4) * (Real.log p / p) =
          t * r ^ ((1 : ℝ) / 4) / p := by
        rw [ht]; ring
      rw [e2, e3]
      exact add_le_add_left (div_le_div_of_nonneg_right hmain hp0.le) _
    rw [hfdef p hp.ne_zero]
    obtain ⟨x, hx⟩ : ∃ x, x = g p / (p : ℝ) ^ δ := ⟨_, rfl⟩
    rw [← hx] at hx0 hx23 hsq hdiff ⊢
    refine ⟨by linarith, ?_⟩
    have h3 : x / (1 - x) ≤ x + 3 * x ^ 2 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith only [mul_nonneg (sq_nonneg x) (by linarith : (0 : ℝ) ≤ 2 - 3 * x)]
    linarith only [h3, hsq, hdiff]
  set B := (Finset.Icc 1 ⌊z⌋₊).filter (fun b : ℕ =>
      z ^ ((1 : ℝ) / 2) ≤ (b : ℝ) ∧ ∀ p : ℕ, p.Prime → p ∣ b → (p : ℝ) ≤ y) with hB
  have hstep1 : ∑ b ∈ B, g b / (b : ℝ) ≤
      Real.exp (-(r * Real.log r / 8)) * ∑ b ∈ B, f b := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun b hb => ?_)
    rw [hB, Finset.mem_filter, Finset.mem_Icc] at hb
    have hb0 : (0 : ℝ) < b := by exact_mod_cast hb.1.1
    have hbne : b ≠ 0 := by
      have := hb.1.1
      omega
    have hlogb : L / 2 ≤ Real.log b := by
      have := Real.log_le_log (Real.rpow_pos_of_pos hz0 _) hb.2.1
      rw [Real.log_rpow hz0, ← hL] at this
      linarith
    have key : g b / (b : ℝ) = g b / (b : ℝ) ^ δ * Real.exp (-((1 - δ) * Real.log b)) := by
      rw [Real.rpow_def_of_pos hb0, div_eq_mul_inv, div_eq_mul_inv, ← Real.exp_neg, mul_assoc,
        ← Real.exp_add,
        show -(Real.log b * δ) + -((1 - δ) * Real.log b) = -(Real.log b) by ring,
        Real.exp_neg, Real.exp_log hb0]
    rw [key, hfdef b hbne, mul_comm (Real.exp (-(r * Real.log r / 8)))]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
      (div_nonneg (hg01 b hb.1.1).1 (Real.rpow_nonneg hb0.le _))
    have e : r * Real.log r / 8 = (1 - δ) * (L / 2) := by
      have hL0 : L ≠ 0 := by linarith
      rw [h1δ]
      field_simp
      ring
    rw [e]
    exact neg_le_neg (mul_le_mul_of_nonneg_left hlogb hδ0)
  have hsum := smooth_sum_le_prod f hf0
    (fun p hp => by
      rw [hfdef p hp.ne_zero]
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      have hpδ : 0 < (p : ℝ) ^ δ := Real.rpow_pos_of_pos (by linarith) _
      rw [div_lt_one hpδ]
      have hgp := (hg01 p hp.pos).2
      have : (3 : ℝ) / 2 ≤ (p : ℝ) ^ δ :=
        calc (3 : ℝ) / 2 ≤ (2 : ℝ) ^ ((3 : ℝ) / 4) := h32
          _ ≤ (p : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow (by norm_num) hp2 (by norm_num)
          _ ≤ (p : ℝ) ^ δ := Real.rpow_le_rpow_of_exponent_le (by linarith) hδ34
      linarith)
    ⌊y⌋₊ B (fun n hn p hp hpn => by
      rw [hB, Finset.mem_filter] at hn
      exact Nat.le_floor (hn.2.2 p hp hpn))
  have hprod := prod_inv_le_exp ((Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime) (fun p => f p)
    (fun p => g p / (p : ℝ) + (1 - δ) * r ^ ((1 : ℝ) / 4) * (Real.log p / p) +
      3 * (1 / (p : ℝ) ^ ((3 : ℝ) / 2)))
    (fun p hp => by
      rw [Finset.mem_filter, Finset.mem_Icc] at hp
      exact (hfprime p hp.2 hp.1.2).1)
    (fun p hp => by
      rw [Finset.mem_filter, Finset.mem_Icc] at hp
      exact (hfprime p hp.2 hp.1.2).2)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hprod
  have hS1 : ∑ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime, g p / (p : ℝ) ≤
      ∑ p ∈ (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime, g p / (p : ℝ) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hyz)) (fun p hp _ => ?_)
    rw [Finset.mem_filter] at hp
    exact div_nonneg (hg01 p hp.2.pos).1 (Nat.cast_nonneg p)
  have hS2 : (1 - δ) * r ^ ((1 : ℝ) / 4) *
      ∑ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ≤
      C₁ / 4 * r ^ ((1 : ℝ) / 4) * Real.log r := by
    have h := hlogdiv y hy2
    rw [hlogy] at h
    refine (mul_le_mul_of_nonneg_left h
      (mul_nonneg hδ0 (Real.rpow_nonneg hr0.le _))).trans (le_of_eq ?_)
    have hL0 : L ≠ 0 := by linarith
    have hrne : r ≠ 0 := hr0.ne'
    rw [h1δ]
    field_simp
    ring
  have hS3 : ∑ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime, 1 / (p : ℝ) ^ ((3 : ℝ) / 2) ≤ K₂ := by
    rw [hK₂]
    exact sum_le_tsum _ (fun n _ => div_nonneg zero_le_one
      (Real.rpow_nonneg (Nat.cast_nonneg n) _)) hK2sum
  have habsorb : C₁ / 4 * r ^ ((1 : ℝ) / 4) * Real.log r ≤ K₃ + r * Real.log r / 16 := by
    have hr14 : 0 ≤ r ^ ((1 : ℝ) / 4) := Real.rpow_nonneg hr0.le _
    rcases le_or_lt r R with h | h
    · have h' : C₁ / 4 * r ^ ((1 : ℝ) / 4) * Real.log r ≤ K₃ := by
        rw [hK₃]
        refine mul_le_mul (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hr0.le h (by norm_num)) (by linarith))
          (Real.log_le_log hr0 h) hlogr.le ?_
        exact mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _)
      linarith
    · have h4C : 4 * C₁ ≤ r ^ ((3 : ℝ) / 4) := by
        have hb : (4 * C₁) ^ ((4 : ℝ) / 3) ≤ r :=
          le_trans (hR ▸ le_max_right _ _) h.le
        have := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) hb
          (show (0 : ℝ) ≤ 3 / 4 by norm_num)
        rwa [← Real.rpow_mul (by linarith), show (4 : ℝ) / 3 * (3 / 4) = 1 by norm_num,
          Real.rpow_one] at this
      have hsplit : r ^ ((3 : ℝ) / 4) * r ^ ((1 : ℝ) / 4) = r := by
        rw [← Real.rpow_add hr0, show (3 : ℝ) / 4 + 1 / 4 = 1 by norm_num, Real.rpow_one]
      have h' : C₁ / 4 * r ^ ((1 : ℝ) / 4) * Real.log r ≤ r * Real.log r / 16 := by
        have h5 : C₁ / 4 * r ^ ((1 : ℝ) / 4) ≤ r / 16 := by
          have := mul_le_mul_of_nonneg_right h4C hr14
          rw [hsplit] at this
          linarith only [this]
        have := mul_le_mul_of_nonneg_right h5 hlogr.le
        linarith only [this]
      linarith
  have hfinal := hstep1.trans (mul_le_mul_of_nonneg_left (hsum.trans hprod) (Real.exp_pos _).le)
  refine hfinal.trans ?_
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  linarith only [hS1, hS2, hS3, habsorb]

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound.ShiuAux
