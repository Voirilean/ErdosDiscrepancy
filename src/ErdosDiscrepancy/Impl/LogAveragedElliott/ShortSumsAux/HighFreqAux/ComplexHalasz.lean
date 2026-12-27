import Mathlib
import SelbergSieve.Impl.GreenTao.ChenCount.TripleAmbient.Mertens
import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.ComplexHalaszAux.Corollary

/-!
# General Complex Halász Theorem and Dyadic Twisted Form (`M02D6E`)

This module re-exports Granville–Soundararajan Corollary 1 (`ComplexHalaszStatement` and
`complex_halasz`) from `ComplexHalaszAux.Corollary` (`M02D6E3`), and derives the dyadic
twisted form `complex_halasz_interval : ComplexHalaszIntervalStatement` by applying
`complex_halasz` to the twisted completely multiplicative function `n ↦ f n * n^{-it}`
at each scale `k ∈ [⌊Y⌋₊, ⌊2Y⌋₊]`, transferring the pretentious distance from scale `x`
to scale `k` via `Selberg.mertens_prime_reciprocal_interval`, and summing by parts.
-/

noncomputable section

open scoped Classical BigOperators Real
open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.Defs

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-- Dyadic twisted Halász bound on `[Y, 2Y]`:
for a completely multiplicative `1`-bounded `f : ℕ → ℂ`, `3 ≤ Y`, `Y ≤ x`, `x ≤ Y ^ 4`,
`1 ≤ T`, `0 ≤ M₀`, and `t : ℝ` such that `M₀ ≤ primeDist f y x` for all `|y - t| ≤ 2T`,
`‖∑_{n ∈ Icc ⌊Y⌋₊ ⌊2*Y⌋₊} f n * (n : ℂ) ^ (-(1 : ℂ) - (t : ℂ) * Complex.I)‖ ≤
  C * ((M₀ + 1) * Real.exp (-M₀) + 1 / T + Real.log (Real.log x) / Real.log Y)`. -/
def ComplexHalaszIntervalStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ f : ℕ → ℂ, IsCompletelyMultiplicative f →
    (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) →
    ∀ x Y t T M₀ : ℝ, 3 ≤ Y → Y ≤ x → x ≤ Y ^ 4 → 1 ≤ T → 0 ≤ M₀ →
      (∀ y : ℝ, |y - t| ≤ 2 * T → M₀ ≤ primeDist f y x) →
      ‖∑ n ∈ Finset.Icc ⌊Y⌋₊ ⌊2 * Y⌋₊,
          f n * (n : ℂ) ^ (-(1 : ℂ) - (t : ℂ) * Complex.I)‖ ≤
        C * ((M₀ + 1) * Real.exp (-M₀) + 1 / T + Real.log (Real.log x) / Real.log Y)

namespace ComplexHalaszIntervalAux

/-- The twisted function `n ↦ f n * n^{-it}` (with value `0` at `0`). -/
private def twistFn (f : ℕ → ℂ) (t : ℝ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else f n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)

private lemma twistFn_of_pos (f : ℕ → ℂ) (t : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    twistFn f t n = f n * (n : ℂ) ^ (-(t : ℂ) * Complex.I) := by
  unfold twistFn
  rw [if_neg (by omega)]

private lemma twistFn_completelyMultiplicative {f : ℕ → ℂ}
    (hf : IsCompletelyMultiplicative f) (t : ℝ) :
    IsCompletelyMultiplicative (twistFn f t) := by
  refine ⟨?_, ?_⟩
  · rw [twistFn_of_pos f t (le_refl 1), hf.1]
    simp
  · intro m n hm hn
    have hmn : 1 ≤ m * n := one_le_mul_of_one_le_of_one_le hm hn
    rw [twistFn_of_pos f t hmn,
      twistFn_of_pos f t hm, twistFn_of_pos f t hn, hf.2 m n hm hn]
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hpow : (((m * n : ℕ) : ℂ)) ^ (-(t : ℂ) * Complex.I) =
        (m : ℂ) ^ (-(t : ℂ) * Complex.I) * (n : ℂ) ^ (-(t : ℂ) * Complex.I) := by
      rw [Nat.cast_mul, ← Complex.ofReal_natCast m, ← Complex.ofReal_natCast n,
        Complex.mul_cpow_ofReal_nonneg hm0 hn0]
    rw [hpow]
    ring

private lemma norm_nat_cpow_neg_it {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    ‖(n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ = 1 := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [Complex.norm_eq_abs, ← Complex.ofReal_natCast n,
    Complex.abs_cpow_eq_rpow_re_of_pos hnpos]
  have hre : (-(t : ℂ) * Complex.I).re = 0 := by simp
  rw [hre, Real.rpow_zero]

private lemma twistFn_norm_le_one {f : ℕ → ℂ}
    (hf1 : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) (t : ℝ) :
    ∀ n : ℕ, 1 ≤ n → ‖twistFn f t n‖ ≤ 1 := by
  intro n hn
  rw [twistFn_of_pos f t hn, norm_mul, norm_nat_cpow_neg_it hn t, mul_one]
  exact hf1 n hn

private lemma primeDist_twistFn (f : ℕ → ℂ) (t y u : ℝ) :
    primeDist (twistFn f t) y u = primeDist f (y + t) u := by
  unfold primeDist
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
  have hp1 : 1 ≤ p := hp_prime.one_le
  have hpne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  rw [twistFn_of_pos f t hp1, mul_assoc, ← Complex.cpow_add _ _ hpne]
  have hexp : -(t : ℂ) * Complex.I + -(y : ℂ) * Complex.I = -((y + t : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hexp]

private lemma term_eq_twistFn_div (f : ℕ → ℂ) (t : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    f n * (n : ℂ) ^ (-(1 : ℂ) - (t : ℂ) * Complex.I) = twistFn f t n / (n : ℂ) := by
  have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [twistFn_of_pos f t hn, div_eq_mul_inv, mul_assoc]
  congr 1
  rw [show -(1 : ℂ) - (t : ℂ) * Complex.I = -(t : ℂ) * Complex.I + (-1 : ℂ) by ring,
    Complex.cpow_add _ _ hne, Complex.cpow_neg_one]

/-- Summation by parts on `Finset.Icc a b` (`a ≤ b`) expressed purely in terms of
partial sums `S k = ∑_{n=1}^k g n` for `a ≤ k ≤ b`, plus the single boundary term `g a / a`. -/
private lemma sum_div_Icc_eq_partial_summation (g : ℕ → ℂ) (a b : ℕ) (hab : a ≤ b) :
    ∑ n ∈ Finset.Icc a b, g n / (n : ℂ) =
      g a / (a : ℂ) +
      (∑ n ∈ Finset.Icc 1 b, g n) / (b : ℂ) -
      (∑ n ∈ Finset.Icc 1 a, g n) / (a : ℂ) +
      ∑ k ∈ Finset.Ico a b,
        (∑ n ∈ Finset.Icc 1 k, g n) * ((1 : ℂ) / (k : ℂ) - (1 : ℂ) / ((k + 1 : ℕ) : ℂ)) := by
  induction b, hab using Nat.le_induction with
  | base =>
      simp
  | succ b hab ih =>
      have hIcc : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hIco : Finset.Ico a (b + 1) = insert b (Finset.Ico a b) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hS : ∑ n ∈ Finset.Icc 1 (b + 1), g n =
          (∑ n ∈ Finset.Icc 1 b, g n) + g (b + 1) := by
        have h1 : Finset.Icc 1 (b + 1) = insert (b + 1) (Finset.Icc 1 b) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [h1, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_comm]
      rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih,
        hIco, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega), hS]
      ring

/-- Elementary lower bound `0.08 < log (log 3)`. -/
private lemma log_log_three_gt : (0.08 : ℝ) < Real.log (Real.log 3) := by
  have he : Real.exp 1 < (2.7183 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hlog3 : (1.09 : ℝ) < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 3)]
    have hsplit : Real.exp (1.09 : ℝ) = Real.exp 1 * Real.exp (0.09 : ℝ) := by
      rw [← Real.exp_add]; norm_num
    have hexp09 : Real.exp (0.09 : ℝ) ≤ (1.1 : ℝ) := by
      have h := Real.add_one_le_exp (-0.09 : ℝ)
      have h1 : (0.91 : ℝ) ≤ Real.exp (-0.09 : ℝ) := by linarith
      rw [Real.exp_neg] at h1
      have hpos : (0 : ℝ) < Real.exp (0.09 : ℝ) := Real.exp_pos _
      rw [le_inv_comm₀ (by norm_num) hpos] at h1
      linarith [show (0.91 : ℝ)⁻¹ ≤ (1.1 : ℝ) by norm_num]
    rw [hsplit]
    nlinarith [Real.exp_pos (0.09 : ℝ)]
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  have hexp08 : Real.exp (0.08 : ℝ) ≤ (1.09 : ℝ) := by
    have h := Real.add_one_le_exp (-0.08 : ℝ)
    have h1 : (0.92 : ℝ) ≤ Real.exp (-0.08 : ℝ) := by linarith
    rw [Real.exp_neg] at h1
    have hpos : (0 : ℝ) < Real.exp (0.08 : ℝ) := Real.exp_pos _
    rw [le_inv_comm₀ (by norm_num) hpos] at h1
    linarith [show (0.92 : ℝ)⁻¹ ≤ (1.09 : ℝ) by norm_num]
  linarith

/-- Nonnegativity of `primeDist` for `1`-bounded functions. -/
private lemma primeDist_nonneg_local {g : ℕ → ℂ}
    (hg1 : ∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ 1) (y u : ℝ) :
    0 ≤ primeDist g y u := by
  unfold primeDist
  refine Finset.sum_nonneg fun p hp => ?_
  have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
  have hnorm : ‖g p * (p : ℂ) ^ (-(y : ℂ) * Complex.I)‖ ≤ 1 := by
    rw [norm_mul, norm_nat_cpow_neg_it hp_prime.one_le y, mul_one]
    exact hg1 p hp_prime.one_le
  have hre : (g p * (p : ℂ) ^ (-(y : ℂ) * Complex.I)).re ≤ 1 := by
    have h1 := Complex.re_le_abs (g p * (p : ℂ) ^ (-(y : ℂ) * Complex.I))
    rw [← Complex.norm_eq_abs] at h1
    linarith
  exact div_nonneg (by linarith) (Nat.cast_nonneg p)

/-- Comparing `primeDist` at scales `u` and `x`: if `u ≤ x`, the difference is bounded by
`2 * ∑_{p ∈ Ioc ⌊u⌋₊ ⌊x⌋₊, p.Prime} 1 / p`. -/
private lemma primeDist_sub_le_two_sum {g : ℕ → ℂ}
    (hg1 : ∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ 1) (y u x : ℝ) (hu : 2 ≤ u) (hux : u ≤ x) :
    primeDist g y x - primeDist g y u ≤
      2 * ∑ p ∈ (Finset.Ioc ⌊u⌋₊ ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
  have hfu : 2 ≤ ⌊u⌋₊ := Nat.le_floor hu
  have hfx : ⌊u⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono hux
  have hdisj : Disjoint ((Finset.Icc 2 ⌊u⌋₊).filter Nat.Prime)
      ((Finset.Ioc ⌊u⌋₊ ⌊x⌋₊).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2
    have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1
    omega
  have hunion : (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime =
      (Finset.Icc 2 ⌊u⌋₊).filter Nat.Prime ∪ (Finset.Ioc ⌊u⌋₊ ⌊x⌋₊).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h2, hx⟩, hp⟩
      by_cases hle : p ≤ ⌊u⌋₊
      · exact Or.inl ⟨⟨h2, hle⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, hx⟩, hp⟩
    · rintro (⟨⟨h2, hle⟩, hp⟩ | ⟨⟨hgt, hx⟩, hp⟩)
      · exact ⟨⟨h2, le_trans hle hfx⟩, hp⟩
      · exact ⟨⟨by omega, hx⟩, hp⟩
  unfold primeDist
  rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left, Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
  have hnorm : ‖g p * (p : ℂ) ^ (-(y : ℂ) * Complex.I)‖ ≤ 1 := by
    rw [norm_mul, norm_nat_cpow_neg_it hp_prime.one_le y, mul_one]
    exact hg1 p hp_prime.one_le
  have hre_ge : -1 ≤ (g p * (p : ℂ) ^ (-(y : ℂ) * Complex.I)).re := by
    have habs : |(g p * (p : ℂ) ^ (-(y : ℂ) * Complex.I)).re| ≤ 1 := by
      have h1 := Complex.abs_re_le_abs (g p * (p : ℂ) ^ (-(y : ℂ) * Complex.I))
      rw [← Complex.norm_eq_abs] at h1
      linarith
    linarith [(abs_le.mp habs).1]
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
  rw [mul_one_div]
  exact div_le_div_of_nonneg_right (by linarith) hppos.le

/-- Monotonicity of `primeDist` in the cutoff scale for `1`-bounded functions. -/
private lemma primeDist_mono_local {g : ℕ → ℂ}
    (hg1 : ∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ 1) (y : ℝ) {u v : ℝ} (huv : u ≤ v) :
    primeDist g y u ≤ primeDist g y v := by
  unfold primeDist
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, le_trans hp.1.2 (Nat.floor_mono huv)⟩, hp.2⟩
  · intro p hp _
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    have hnorm : ‖g p * (p : ℂ) ^ (-(y : ℂ) * Complex.I)‖ ≤ 1 := by
      rw [norm_mul, norm_nat_cpow_neg_it hp_prime.one_le y, mul_one]
      exact hg1 p hp_prime.one_le
    have hre : (g p * (p : ℂ) ^ (-(y : ℂ) * Complex.I)).re ≤ 1 := by
      have h1 := Complex.re_le_abs (g p * (p : ℂ) ^ (-(y : ℂ) * Complex.I))
      rw [← Complex.norm_eq_abs] at h1
      linarith
    exact div_nonneg (by linarith) (Nat.cast_nonneg p)

/-- Shifting `M₀` down by `C₀ ≥ 0` costs at most a multiplicative factor `exp C₀` in
`(M₀ + 1) * exp (-M₀)`. -/
private lemma shift_M0_bound {M₀ C₀ : ℝ} (hM₀ : 0 ≤ M₀) (hC₀ : 0 ≤ C₀) :
    (max 0 (M₀ - C₀) + 1) * Real.exp (-(max 0 (M₀ - C₀))) ≤
      Real.exp C₀ * ((M₀ + 1) * Real.exp (-M₀)) := by
  by_cases h : C₀ ≤ M₀
  · rw [max_eq_right (by linarith)]
    have hexp : Real.exp (-(M₀ - C₀)) = Real.exp C₀ * Real.exp (-M₀) := by
      rw [← Real.exp_add]; ring_nf
    rw [hexp]
    have hpos : 0 ≤ Real.exp C₀ * Real.exp (-M₀) := by positivity
    nlinarith
  · push_neg at h
    rw [max_eq_left (by linarith)]
    simp only [zero_add, neg_zero, Real.exp_zero, mul_one]
    have h1 : 1 ≤ Real.exp (C₀ - M₀) := Real.one_le_exp (by linarith)
    have h2 : Real.exp (C₀ - M₀) = Real.exp C₀ * Real.exp (-M₀) := by
      rw [← Real.exp_add]; ring_nf
    rw [h2] at h1
    nlinarith [Real.exp_pos C₀, Real.exp_pos (-M₀)]

/-- Uniform Halász bound on partial sums `∑_{n=1}^k twistFn f t n` for every `k ∈ [⌊Y⌋₊, ⌊2Y⌋₊]`. -/
private lemma twistFn_partial_sum_bound
    {C_H C_M : ℝ} (hCH_pos : 0 < C_H) (hCM_pos : 0 < C_M)
    (hCH : ∀ f : ℕ → ℂ, IsCompletelyMultiplicative f →
      (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) →
      ∀ x T M₀ : ℝ, 3 ≤ x → 1 ≤ T → 0 ≤ M₀ →
        (∀ y : ℝ, |y| ≤ 2 * T → M₀ ≤ primeDist f y x) →
        ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n‖ ≤
          C_H * x * ((M₀ + 1) * Real.exp (-M₀) + 1 / T + Real.log (Real.log x) / Real.log x))
    (hCM : ∀ a b : ℝ, 2 ≤ a → a ≤ b →
      |∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) -
          Real.log (Real.log b / Real.log a)| ≤ C_M / Real.log a)
    {f : ℕ → ℂ} (hf : IsCompletelyMultiplicative f) (hf1 : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1)
    {x Y t T M₀ : ℝ} (hY : 3 ≤ Y) (hYx : Y ≤ x) (hxY4 : x ≤ Y ^ 4) (hT : 1 ≤ T) (hM₀ : 0 ≤ M₀)
    (hdist : ∀ y : ℝ, |y - t| ≤ 2 * T → M₀ ≤ primeDist f y x)
    {k : ℕ} (hak : ⌊Y⌋₊ ≤ k) (hkb : k ≤ ⌊2 * Y⌋₊) :
    ‖∑ n ∈ Finset.Icc 1 k, twistFn f t n‖ ≤
      (C_H * max (Real.exp (2 * (Real.log 8 + C_M))) 28) * (k : ℝ) *
        ((M₀ + 1) * Real.exp (-M₀) + 1 / T + Real.log (Real.log x) / Real.log Y) := by
  have hg_cm : IsCompletelyMultiplicative (twistFn f t) := twistFn_completelyMultiplicative hf t
  have hg1 : ∀ n : ℕ, 1 ≤ n → ‖twistFn f t n‖ ≤ 1 := twistFn_norm_le_one hf1 t
  have ha3 : 3 ≤ ⌊Y⌋₊ := Nat.le_floor hY
  have hk3_nat : 3 ≤ k := le_trans ha3 hak
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3_nat
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hY_pos : (0 : ℝ) < Y := by linarith
  have hx3 : (3 : ℝ) ≤ x := le_trans hY hYx
  have hk_le_2Y : (k : ℝ) ≤ 2 * Y := le_trans (Nat.cast_le.mpr hkb) (Nat.floor_le (by linarith))
  have hY_lt_k1 : Y < (k : ℝ) + 1 := by
    have h1 : Y < (⌊Y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one Y
    have h2 : (⌊Y⌋₊ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hak
    linarith
  have hY_le_ksq : Y ≤ (k : ℝ) ^ 2 := by nlinarith
  have hlog3_gt1 : (1 : ℝ) < Real.log 3 := by
    have h1 : Real.exp 1 < (3 : ℝ) := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log 3 := Real.log_lt_log (Real.exp_pos 1) h1
  have hlogY_gt1 : (1 : ℝ) < Real.log Y :=
    lt_of_lt_of_le hlog3_gt1 (Real.log_le_log (by norm_num) hY)
  have hlogk_gt1 : (1 : ℝ) < Real.log (k : ℝ) :=
    lt_of_lt_of_le hlog3_gt1 (Real.log_le_log (by norm_num) hk3)
  have hlogx_gt1 : (1 : ℝ) < Real.log x :=
    lt_of_lt_of_le hlog3_gt1 (Real.log_le_log (by norm_num) hx3)
  have hloglogx_gt : (0.08 : ℝ) < Real.log (Real.log x) := by
    calc (0.08 : ℝ) < Real.log (Real.log 3) := log_log_three_gt
      _ ≤ Real.log (Real.log x) := Real.log_le_log (by linarith) (Real.log_le_log (by norm_num) hx3)
  have hlogY_le_2logk : Real.log Y ≤ 2 * Real.log (k : ℝ) := by
    have h1 : Real.log Y ≤ Real.log ((k : ℝ) ^ 2) := Real.log_le_log hY_pos hY_le_ksq
    rwa [Real.log_pow, Nat.cast_ofNat] at h1
  let C₀ : ℝ := 2 * (Real.log 8 + C_M)
  have hC₀_pos : 0 < C₀ := by
    have hlog8 : 0 < Real.log 8 := Real.log_pos (by norm_num)
    dsimp only [C₀]
    positivity
  let M₀' : ℝ := max 0 (M₀ - C₀)
  have hM₀'_nonneg : 0 ≤ M₀' := le_max_left 0 _
  have hdist_k : ∀ y : ℝ, |y| ≤ 2 * T → M₀' ≤ primeDist (twistFn f t) y (k : ℝ) := by
    intro y hy
    have hy_orig : M₀ ≤ primeDist (twistFn f t) y x := by
      rw [primeDist_twistFn]
      apply hdist (y + t)
      simpa [add_sub_cancel_right] using hy
    by_cases hxk : x ≤ (k : ℝ)
    · have hmono : primeDist (twistFn f t) y x ≤ primeDist (twistFn f t) y (k : ℝ) :=
        primeDist_mono_local hg1 y hxk
      have hle : M₀' ≤ M₀ := max_le hM₀ (by linarith)
      linarith
    · push_neg at hxk
      have hdiff := primeDist_sub_le_two_sum hg1 y (k : ℝ) x (by linarith) hxk.le
      have hmer := hCM (k : ℝ) x (by linarith) hxk.le
      have hsum_le :
          ∑ p ∈ (Finset.Ioc ⌊(k : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
            Real.log (Real.log x / Real.log (k : ℝ)) + C_M / Real.log (k : ℝ) := by
        linarith [(abs_le.mp hmer).2]
      have hratio : Real.log x / Real.log (k : ℝ) ≤ 8 := by
        rw [div_le_iff₀ (by linarith)]
        have hlogx4 : Real.log x ≤ 4 * Real.log Y := by
          have h1 : Real.log x ≤ Real.log (Y ^ 4) := Real.log_le_log (by linarith) hxY4
          rwa [Real.log_pow, Nat.cast_ofNat] at h1
        linarith
      have hlog_ratio : Real.log (Real.log x / Real.log (k : ℝ)) ≤ Real.log 8 :=
        Real.log_le_log (div_pos (by linarith) (by linarith)) hratio
      have hCM_div : C_M / Real.log (k : ℝ) ≤ C_M := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      have hsub_le : primeDist (twistFn f t) y x - primeDist (twistFn f t) y (k : ℝ) ≤ C₀ := by
        dsimp only [C₀]
        linarith
      have hge1 : M₀ - C₀ ≤ primeDist (twistFn f t) y (k : ℝ) := by linarith
      have hge2 : 0 ≤ primeDist (twistFn f t) y (k : ℝ) := primeDist_nonneg_local hg1 y (k : ℝ)
      exact max_le hge2 hge1
  have hhal := hCH (twistFn f t) hg_cm hg1 (k : ℝ) T M₀' hk3 hT hM₀'_nonneg hdist_k
  rw [Nat.floor_natCast] at hhal
  let Mmax : ℝ := max (Real.exp C₀) 28
  have hterm1 : (M₀' + 1) * Real.exp (-M₀') ≤ Mmax * ((M₀ + 1) * Real.exp (-M₀)) := by
    have hs := shift_M0_bound hM₀ hC₀_pos.le
    have hmax : Real.exp C₀ ≤ Mmax := le_max_left _ _
    exact le_trans hs (mul_le_mul_of_nonneg_right hmax (by positivity))
  have hterm2 : 1 / T ≤ Mmax * (1 / T) := by
    have hmax : (1 : ℝ) ≤ Mmax := le_trans (by norm_num) (le_max_right _ _)
    nlinarith [show (0 : ℝ) < 1 / T by positivity]
  have hterm3 : Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ) ≤
      Mmax * (Real.log (Real.log x) / Real.log Y) := by
    have hkx2 : (k : ℝ) ≤ x ^ 2 := by nlinarith only [hk_le_2Y, hYx, hx3]
    have hlogk_le_2logx : Real.log (k : ℝ) ≤ 2 * Real.log x := by
      have h1 : Real.log (k : ℝ) ≤ Real.log (x ^ 2) := Real.log_le_log hk_pos hkx2
      rwa [Real.log_pow, Nat.cast_ofNat] at h1
    have hloglogk_le : Real.log (Real.log (k : ℝ)) ≤ 14 * Real.log (Real.log x) := by
      have h1 : Real.log (Real.log (k : ℝ)) ≤ Real.log (2 * Real.log x) :=
        Real.log_le_log (by linarith only [hlogk_gt1]) hlogk_le_2logx
      rw [Real.log_mul (by norm_num) (by linarith only [hlogx_gt1])] at h1
      have hlog2_lt1 : Real.log 2 < 1 := by linarith only [Real.log_two_lt_d9]
      linarith only [h1, hlog2_lt1, hloglogx_gt]
    have hdiv1 : Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ) ≤
        28 * (Real.log (Real.log x) / Real.log Y) := by
      rw [div_le_iff₀ (by linarith only [hlogk_gt1])]
      have h2 : 28 * (Real.log (Real.log x) / Real.log Y) * Real.log (k : ℝ) =
          14 * Real.log (Real.log x) * ((2 * Real.log (k : ℝ)) / Real.log Y) := by ring
      rw [h2]
      have hratio_ge1 : (1 : ℝ) ≤ 2 * Real.log (k : ℝ) / Real.log Y := by
        rw [one_le_div (by linarith only [hlogY_gt1])]
        exact hlogY_le_2logk
      calc Real.log (Real.log (k : ℝ))
          ≤ 14 * Real.log (Real.log x) := hloglogk_le
        _ = 14 * Real.log (Real.log x) * 1 := (mul_one _).symm
        _ ≤ 14 * Real.log (Real.log x) * ((2 * Real.log (k : ℝ)) / Real.log Y) :=
            mul_le_mul_of_nonneg_left hratio_ge1 (by linarith only [hloglogx_gt])
    have hmax : (28 : ℝ) ≤ Mmax := le_max_right _ _
    exact le_trans hdiv1
      (mul_le_mul_of_nonneg_right hmax
        (div_nonneg (by linarith only [hloglogx_gt]) (by linarith only [hlogY_gt1])))
  have hsum_terms :
      (M₀' + 1) * Real.exp (-M₀') + 1 / T + Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ) ≤
        Mmax * ((M₀ + 1) * Real.exp (-M₀) + 1 / T + Real.log (Real.log x) / Real.log Y) := by
    linarith
  calc ‖∑ n ∈ Finset.Icc 1 k, twistFn f t n‖
      ≤ C_H * (k : ℝ) *
          ((M₀' + 1) * Real.exp (-M₀') + 1 / T + Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ)) := hhal
    _ ≤ C_H * (k : ℝ) *
          (Mmax * ((M₀ + 1) * Real.exp (-M₀) + 1 / T + Real.log (Real.log x) / Real.log Y)) :=
          mul_le_mul_of_nonneg_left hsum_terms (by positivity)
    _ = (C_H * Mmax) * (k : ℝ) *
          ((M₀ + 1) * Real.exp (-M₀) + 1 / T + Real.log (Real.log x) / Real.log Y) := by ring

end ComplexHalaszIntervalAux

open ComplexHalaszIntervalAux

/-- Proof of `ComplexHalaszIntervalStatement` from `complex_halasz` (`M02D6E3`) via
twisting, Mertens' interval prime reciprocal bound, and partial summation. -/
theorem complex_halasz_interval : ComplexHalaszIntervalStatement := by
  obtain ⟨C_H, hCH_pos, hCH⟩ := complex_halasz
  obtain ⟨C_M, hCM_pos, hCM⟩ := Selberg.mertens_prime_reciprocal_interval
  let K₁ : ℝ := C_H * max (Real.exp (2 * (Real.log 8 + C_M))) 28
  have hK₁_pos : 0 < K₁ := by
    dsimp only [K₁]
    positivity
  refine ⟨26 + 4 * K₁, by positivity, ?_⟩
  intro f hf hf1 x Y t T M₀ hY hYx hxY4 hT hM₀ hdist
  let g : ℕ → ℂ := twistFn f t
  have hg1 : ∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ 1 := twistFn_norm_le_one hf1 t
  let a : ℕ := ⌊Y⌋₊
  let b : ℕ := ⌊2 * Y⌋₊
  have ha3 : 3 ≤ a := Nat.le_floor hY
  have ha1 : 1 ≤ a := by omega
  have hab : a ≤ b := Nat.floor_mono (by linarith)
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hY_pos : (0 : ℝ) < Y := by linarith
  have hx3 : (3 : ℝ) ≤ x := le_trans hY hYx
  have hlog3_gt1 : (1 : ℝ) < Real.log 3 := by
    have h1 : Real.exp 1 < (3 : ℝ) := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log 3 := Real.log_lt_log (Real.exp_pos 1) h1
  have hlogY_gt1 : (1 : ℝ) < Real.log Y :=
    lt_of_lt_of_le hlog3_gt1 (Real.log_le_log (by norm_num) hY)
  have hloglogx_gt : (0.08 : ℝ) < Real.log (Real.log x) := by
    calc (0.08 : ℝ) < Real.log (Real.log 3) := log_log_three_gt
      _ ≤ Real.log (Real.log x) := Real.log_le_log (by linarith) (Real.log_le_log (by norm_num) hx3)
  let E : ℝ := (M₀ + 1) * Real.exp (-M₀) + 1 / T + Real.log (Real.log x) / Real.log Y
  have hE_nonneg : 0 ≤ E := by
    dsimp only [E]
    have h1 : 0 ≤ (M₀ + 1) * Real.exp (-M₀) := by positivity
    have h2 : 0 ≤ 1 / T := by positivity
    have h3 : 0 ≤ Real.log (Real.log x) / Real.log Y := div_nonneg (by linarith) (by linarith)
    linarith
  have hS_bound : ∀ k : ℕ, a ≤ k → k ≤ b → ‖∑ n ∈ Finset.Icc 1 k, g n‖ ≤ K₁ * (k : ℝ) * E :=
    fun k hak hkb =>
      twistFn_partial_sum_bound hCH_pos hCM_pos hCH hCM hf hf1 hY hYx hxY4 hT hM₀ hdist hak hkb
  have hsum_eq :
      ∑ n ∈ Finset.Icc a b, f n * (n : ℂ) ^ (-(1 : ℂ) - (t : ℂ) * Complex.I) =
        ∑ n ∈ Finset.Icc a b, g n / (n : ℂ) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := le_trans ha1 (Finset.mem_Icc.mp hn).1
    exact term_eq_twistFn_div f t hn1
  rw [show Finset.Icc ⌊Y⌋₊ ⌊2 * Y⌋₊ = Finset.Icc a b from rfl, hsum_eq,
    sum_div_Icc_eq_partial_summation g a b hab]
  have hpiece1 : ‖g a / (a : ℂ)‖ ≤ 26 * E := by
    rw [norm_div, Complex.norm_natCast]
    have hga : ‖g a‖ ≤ 1 := hg1 a ha1
    have hlogY_le_Y : Real.log Y ≤ Y := by linarith [Real.log_le_sub_one_of_pos hY_pos]
    have hY_le_2a : Y ≤ 2 * (a : ℝ) := by
      have h1 : Y < (a : ℝ) + 1 := Nat.lt_floor_add_one Y
      have h2 : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha3
      linarith
    have h1a : (1 : ℝ) / (a : ℝ) ≤ 26 * (Real.log (Real.log x) / Real.log Y) := by
      have hinv1 : (1 : ℝ) / (a : ℝ) ≤ 2 / Real.log Y := by
        rw [div_le_div_iff₀ ha_pos (by linarith)]
        linarith
      have hinv2 : 2 / Real.log Y ≤ 26 * (Real.log (Real.log x) / Real.log Y) := by
        rw [show 26 * (Real.log (Real.log x) / Real.log Y) =
            (26 * Real.log (Real.log x)) / Real.log Y by ring]
        exact div_le_div_of_nonneg_right (by linarith) (by linarith)
      exact le_trans hinv1 hinv2
    have hE_ge : Real.log (Real.log x) / Real.log Y ≤ E := by
      dsimp only [E]
      have h1 : 0 ≤ (M₀ + 1) * Real.exp (-M₀) := by positivity
      have h2 : 0 ≤ 1 / T := by positivity
      linarith
    calc ‖g a‖ / (a : ℝ) ≤ 1 / (a : ℝ) := div_le_div_of_nonneg_right hga ha_pos.le
      _ ≤ 26 * (Real.log (Real.log x) / Real.log Y) := h1a
      _ ≤ 26 * E := by linarith
  have hpiece2 : ‖(∑ n ∈ Finset.Icc 1 b, g n) / (b : ℂ)‖ ≤ K₁ * E := by
    rw [norm_div, Complex.norm_natCast]
    have hSb := hS_bound b hab (le_refl b)
    rw [div_le_iff₀ hb_pos]
    linarith
  have hpiece3 : ‖(∑ n ∈ Finset.Icc 1 a, g n) / (a : ℂ)‖ ≤ K₁ * E := by
    rw [norm_div, Complex.norm_natCast]
    have hSa := hS_bound a (le_refl a) hab
    rw [div_le_iff₀ ha_pos]
    linarith
  have hpiece4 :
      ‖∑ k ∈ Finset.Ico a b,
          (∑ n ∈ Finset.Icc 1 k, g n) * ((1 : ℂ) / (k : ℂ) - (1 : ℂ) / ((k + 1 : ℕ) : ℂ))‖ ≤
        2 * K₁ * E := by
    have htri := norm_sum_le (Finset.Ico a b) fun k =>
      (∑ n ∈ Finset.Icc 1 k, g n) * ((1 : ℂ) / (k : ℂ) - (1 : ℂ) / ((k + 1 : ℕ) : ℂ))
    have hterm : ∀ k ∈ Finset.Ico a b,
        ‖(∑ n ∈ Finset.Icc 1 k, g n) * ((1 : ℂ) / (k : ℂ) - (1 : ℂ) / ((k + 1 : ℕ) : ℂ))‖ ≤
          K₁ * E / (a : ℝ) := by
      intro k hk
      have hak : a ≤ k := (Finset.mem_Ico.mp hk).1
      have hkb : k ≤ b := le_of_lt (Finset.mem_Ico.mp hk).2
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hdiff_eq : (1 : ℂ) / (k : ℂ) - (1 : ℂ) / ((k + 1 : ℕ) : ℂ) =
          (1 : ℂ) / ((k : ℂ) * ((k + 1 : ℕ) : ℂ)) := by
        have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hk10 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [div_sub_div _ _ hk0 hk10, one_mul, mul_one]
        congr 1
        push_cast
        ring
      rw [norm_mul, hdiff_eq, norm_div, norm_one, norm_mul, Complex.norm_natCast,
        Complex.norm_natCast]
      have hSk := hS_bound k hak hkb
      have h1 : ‖∑ n ∈ Finset.Icc 1 k, g n‖ * (1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ))) ≤
          (K₁ * (k : ℝ) * E) * (1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_right hSk (by positivity)
      have h2 : (K₁ * (k : ℝ) * E) * (1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ))) =
          K₁ * E / ((k + 1 : ℕ) : ℝ) := by
        field_simp [hk_pos.ne', hk1_pos.ne']
        ring
      have h3 : K₁ * E / ((k + 1 : ℕ) : ℝ) ≤ K₁ * E / (a : ℝ) := by
        refine div_le_div_of_nonneg_left (by positivity) ha_pos ?_
        exact_mod_cast (show a ≤ k + 1 by omega)
      linarith
    have hsum_le :
        ∑ k ∈ Finset.Ico a b,
          ‖(∑ n ∈ Finset.Icc 1 k, g n) * ((1 : ℂ) / (k : ℂ) - (1 : ℂ) / ((k + 1 : ℕ) : ℂ))‖ ≤
          ((b - a : ℕ) : ℝ) * (K₁ * E / (a : ℝ)) := by
      calc ∑ k ∈ Finset.Ico a b,
              ‖(∑ n ∈ Finset.Icc 1 k, g n) * ((1 : ℂ) / (k : ℂ) - (1 : ℂ) / ((k + 1 : ℕ) : ℂ))‖
          ≤ ∑ _k ∈ Finset.Ico a b, (K₁ * E / (a : ℝ)) := Finset.sum_le_sum hterm
        _ = ((Finset.Ico a b).card : ℝ) * (K₁ * E / (a : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((b - a : ℕ) : ℝ) * (K₁ * E / (a : ℝ)) := by rw [Nat.card_Ico]
    have hba_le : ((b - a : ℕ) : ℝ) ≤ 2 * (a : ℝ) := by
      have hb_le : (b : ℝ) ≤ 2 * Y := Nat.floor_le (by linarith)
      have hY_lt : Y < (a : ℝ) + 1 := Nat.lt_floor_add_one Y
      have ha3R : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha3
      have hsub : ((b - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) := Nat.cast_sub hab
      linarith
    have hfinal4 : ((b - a : ℕ) : ℝ) * (K₁ * E / (a : ℝ)) ≤ 2 * K₁ * E := by
      calc ((b - a : ℕ) : ℝ) * (K₁ * E / (a : ℝ))
          ≤ (2 * (a : ℝ)) * (K₁ * E / (a : ℝ)) :=
            mul_le_mul_of_nonneg_right hba_le (by positivity)
        _ = 2 * K₁ * E := by
          field_simp [ha_pos.ne']
          ring
    exact le_trans htri (le_trans hsum_le hfinal4)
  have h1 := norm_add_le
    (g a / (a : ℂ) + (∑ n ∈ Finset.Icc 1 b, g n) / (b : ℂ) -
      (∑ n ∈ Finset.Icc 1 a, g n) / (a : ℂ))
    (∑ k ∈ Finset.Ico a b,
      (∑ n ∈ Finset.Icc 1 k, g n) * ((1 : ℂ) / (k : ℂ) - (1 : ℂ) / ((k + 1 : ℕ) : ℂ)))
  have h2 := norm_sub_le
    (g a / (a : ℂ) + (∑ n ∈ Finset.Icc 1 b, g n) / (b : ℂ))
    ((∑ n ∈ Finset.Icc 1 a, g n) / (a : ℂ))
  have h3 := norm_add_le
    (g a / (a : ℂ)) ((∑ n ∈ Finset.Icc 1 b, g n) / (b : ℂ))
  linarith

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
