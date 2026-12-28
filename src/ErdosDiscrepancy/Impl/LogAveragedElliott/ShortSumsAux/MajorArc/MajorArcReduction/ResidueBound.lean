import Mathlib
import ErdosDiscrepancy.Specs.MajorArcAux
import ErdosDiscrepancy.Specs.MajorArcReductionSpec
import ErdosDiscrepancy.Impl.LogAveragedElliott.CircleMethod
import SelbergSieve.Impl.GreenTao.ChenCount.SiftedLower.BFI.BombieriVinogradov.LargeSieve.GaussSum
import SelbergSieve.Impl.GreenTao.ChenCount.SiftedLower.BFI.BombieriVinogradov.Assembly.Reduction

/-!
# Residue-class short-sum bound from dyadic block estimates (`M02D8C2`)

Deduces `ResidueBoundStatement` from `DyadicBlockMeanSquareStatement` by splitting the
major-arc phase sum into residue classes `b mod q`, factoring out `d₀ = gcd(b, q)` via
`hasTypicalFactors_mul_of_lt`, expanding the reduced residue condition `m ≡ b₀ (mod q₀)`
in Dirichlet characters, changing variables `y = x / d₀`, and covering `[X / W^{10}, (X - H) / d₀]`
by top-down dyadic blocks `[X', 2 X']` where Cauchy–Schwarz converts the L² bound into L¹.
-/

noncomputable section

open scoped BigOperators Classical
open MeasureTheory
open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Specs.LogAveragedElliott
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.Defs
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.ParsevalAux
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MajorArc

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MajorArc.MajorArcReduction

/-! ### Section 1: Scale inequalities and `mrtP` monotonicity -/

private lemma mrtP_ge_P1 {P₁ Q₁ : ℝ} (hP : 10 < P₁) (hPQ : P₁ < Q₁) :
    ∀ j : ℕ, 1 ≤ j → P₁ ≤ mrtP P₁ Q₁ j := by
  intro j hj
  by_cases hj1 : j ≤ 1
  · have : j = 1 := by omega
    subst this
    simp [mrtP_one]
  · have hj2 : 2 ≤ j := by omega
    rw [mrtP_of_two_le hj2]
    have hP_pos : 0 < P₁ := by linarith
    have he_lt_10 : Real.exp 1 < 10 := by
      have := Real.exp_one_lt_d9
      linarith
    have hlogP_gt1 : 1 < Real.log P₁ := by
      rw [Real.lt_log_iff_exp_lt hP_pos]
      linarith
    have hlogQ_gt1 : 1 < Real.log Q₁ := by
      rw [Real.lt_log_iff_exp_lt (by linarith)]
      linarith
    have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 1 ≤ j)
    have h1 : (1 : ℝ) ≤ (j : ℝ) ^ (4 * j) := one_le_pow₀ hj_ge1
    have h2 : (1 : ℝ) ≤ (Real.log Q₁) ^ (j - 1) := one_le_pow₀ (le_of_lt hlogQ_gt1)
    have h3 : Real.log P₁ ≤ (j : ℝ) ^ (4 * j) * (Real.log Q₁) ^ (j - 1) * Real.log P₁ := by
      have h12 : (1 : ℝ) ≤ (j : ℝ) ^ (4 * j) * (Real.log Q₁) ^ (j - 1) := by nlinarith
      nlinarith
    calc P₁ = Real.exp (Real.log P₁) := (Real.exp_log hP_pos).symm
      _ ≤ Real.exp ((j : ℝ) ^ (4 * j) * (Real.log Q₁) ^ (j - 1) * Real.log P₁) :=
          Real.exp_le_exp.mpr h3

private lemma scales_W_pow250_le_H {X H W : ℝ} (hS : MajorArcScales X H W) :
    W ^ (250 : ℕ) ≤ H := by
  rcases hS with ⟨_, hH10, hW10, _, hWH, _⟩
  have hW_nn : 0 ≤ W := by linarith
  have hH_pos : 0 < H := by linarith
  calc W ^ (250 : ℕ)
      = Real.rpow W (250 : ℝ) := (Real.rpow_natCast W 250).symm
    _ ≤ Real.rpow (Real.rpow H (1 / 250 : ℝ)) (250 : ℝ) :=
        Real.rpow_le_rpow hW_nn hWH (by norm_num)
    _ = Real.rpow H ((1 / 250 : ℝ) * 250) := (Real.rpow_mul hH_pos.le _ _).symm
    _ = H := by norm_num

private lemma scales_W_pow125_le_logX {X H W : ℝ} (hS : MajorArcScales X H W) :
    W ^ (125 : ℕ) ≤ Real.log X := by
  rcases hS with ⟨hX10, _, hW10, _, _, hWX⟩
  have hW_nn : 0 ≤ W := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  calc W ^ (125 : ℕ)
      = Real.rpow W (125 : ℝ) := (Real.rpow_natCast W 125).symm
    _ ≤ Real.rpow (Real.rpow (Real.log X) (1 / 125 : ℝ)) (125 : ℝ) :=
        Real.rpow_le_rpow hW_nn hWX (by norm_num)
    _ = Real.rpow (Real.log X) ((1 / 125 : ℝ) * 125) := (Real.rpow_mul hlogX_pos.le _ _).symm
    _ = Real.log X := by norm_num

private lemma scales_logH_le_W {X H W : ℝ} (hS : MajorArcScales X H W) :
    Real.log H ≤ W := by
  rcases hS with ⟨_, hH10, _, hlogH, _, _⟩
  have he_lt_10 : Real.exp 1 < 10 := by
    have := Real.exp_one_lt_d9
    linarith
  have hlogH_ge1 : 1 ≤ Real.log H := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith
  have hpow : Real.log H ≤ (Real.log H) ^ (5 : ℕ) := by
    calc Real.log H = (Real.log H) ^ (1 : ℕ) := (pow_one _).symm
      _ ≤ (Real.log H) ^ (5 : ℕ) := pow_le_pow_right₀ hlogH_ge1 (by norm_num)
  exact hpow.trans hlogH

private lemma scales_H_le_sqrtX {X H W : ℝ} (hS : MajorArcScales X H W) :
    H ≤ Real.sqrt X := by
  have hlogH_le_W := scales_logH_le_W hS
  have hW125 := scales_W_pow125_le_logX hS
  rcases hS with ⟨hX10, hH10, hW10, _, _, _⟩
  have h2W : 2 * W ≤ W ^ (125 : ℕ) := by
    have h124 : (2 : ℝ) ≤ W ^ (124 : ℕ) := by
      calc (2 : ℝ) ≤ 10 := by norm_num
        _ ≤ W := hW10
        _ = W ^ (1 : ℕ) := (pow_one _).symm
        _ ≤ W ^ (124 : ℕ) := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc 2 * W = W * 2 := by ring
      _ ≤ W * W ^ (124 : ℕ) := mul_le_mul_of_nonneg_left h124 (by linarith)
      _ = W ^ (125 : ℕ) := by ring
  have hlog : Real.log H ≤ Real.log (Real.sqrt X) := by
    rw [Real.log_sqrt (by linarith)]
    linarith
  calc H = Real.exp (Real.log H) := (Real.exp_log (by linarith)).symm
    _ ≤ Real.exp (Real.log (Real.sqrt X)) := Real.exp_le_exp.mpr hlog
    _ = Real.sqrt X := Real.exp_log (Real.sqrt_pos.mpr (by linarith))

private lemma scales_sqrtX_le_X_div_2W10 {X H W : ℝ} (hS : MajorArcScales X H W) :
    Real.sqrt X ≤ X / (2 * W ^ (10 : ℕ)) := by
  have hW125 := scales_W_pow125_le_logX hS
  rcases hS with ⟨hX10, _, hW10, _, _, _⟩
  have hW_pos : 0 < W := by linarith
  have hX_pos : 0 < X := by linarith
  have hlog4 : Real.log 4 ≤ 3 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    linarith
  have hlogW : Real.log W ≤ W := by
    have h := Real.log_le_sub_one_of_pos hW_pos
    linarith
  have h21W : 21 * W ≤ W ^ (125 : ℕ) := by
    have h124 : (21 : ℝ) ≤ W ^ (124 : ℕ) := by
      calc (21 : ℝ) ≤ 10 ^ (2 : ℕ) := by norm_num
        _ ≤ W ^ (2 : ℕ) := pow_le_pow_left₀ (by norm_num) hW10 2
        _ ≤ W ^ (124 : ℕ) := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc 21 * W = W * 21 := by ring
      _ ≤ W * W ^ (124 : ℕ) := mul_le_mul_of_nonneg_left h124 hW_pos.le
      _ = W ^ (125 : ℕ) := by ring
  have h4W20_pos : 0 < 4 * W ^ (20 : ℕ) := by positivity
  have hlog_4W20 : Real.log (4 * W ^ (20 : ℕ)) ≤ Real.log X := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    linarith
  have h4W20_le_X : 4 * W ^ (20 : ℕ) ≤ X := by
    calc 4 * W ^ (20 : ℕ) = Real.exp (Real.log (4 * W ^ (20 : ℕ))) := (Real.exp_log h4W20_pos).symm
      _ ≤ Real.exp (Real.log X) := Real.exp_le_exp.mpr hlog_4W20
      _ = X := Real.exp_log hX_pos
  have h2W10_le_sqrtX : 2 * W ^ (10 : ℕ) ≤ Real.sqrt X := by
    rw [Real.le_sqrt (by positivity) hX_pos.le]
    nlinarith [show (2 * W ^ (10 : ℕ)) ^ 2 = 4 * W ^ (20 : ℕ) by ring]
  rw [le_div_iff₀ (by positivity)]
  calc Real.sqrt X * (2 * W ^ (10 : ℕ))
      ≤ Real.sqrt X * Real.sqrt X :=
        mul_le_mul_of_nonneg_left h2W10_le_sqrtX (Real.sqrt_nonneg X)
    _ = X := Real.mul_self_sqrt hX_pos.le

private lemma scales_X_div_W10_le_U {X H W : ℝ} (hS : MajorArcScales X H W)
    {d₀ : ℕ} (hd₀1 : 1 ≤ d₀) (hd₀W : (d₀ : ℝ) ≤ W) :
    X / W ^ (10 : ℕ) ≤ (X - H) / (d₀ : ℝ) := by
  have hH_le := scales_H_le_sqrtX hS
  rcases hS with ⟨hX10, _, hW10, _, _, _⟩
  have hsqrt_le : Real.sqrt X ≤ X / 2 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by linarith, by nlinarith⟩
  have hXH : X / 2 ≤ X - H := by linarith
  have hd₀_pos : (0 : ℝ) < (d₀ : ℝ) := by exact_mod_cast (by omega : 0 < d₀)
  have h2d₀ : 2 * (d₀ : ℝ) ≤ W ^ (10 : ℕ) := by
    have hW9 : (2 : ℝ) ≤ W ^ (9 : ℕ) := by
      calc (2 : ℝ) ≤ 10 := by norm_num
        _ ≤ W := hW10
        _ = W ^ (1 : ℕ) := (pow_one _).symm
        _ ≤ W ^ (9 : ℕ) := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc 2 * (d₀ : ℝ) ≤ 2 * W := by linarith
      _ = W * 2 := by ring
      _ ≤ W * W ^ (9 : ℕ) := mul_le_mul_of_nonneg_left hW9 (by linarith)
      _ = W ^ (10 : ℕ) := by ring
  rw [div_le_div_iff₀ (by positivity) hd₀_pos]
  calc X * (d₀ : ℝ) = (X / 2) * (2 * (d₀ : ℝ)) := by ring
    _ ≤ (X - H) * W ^ (10 : ℕ) :=
      mul_le_mul hXH h2d₀ (by positivity) (by linarith)

/-! ### Section 2: Measurability and integrability of step-function sums -/

private lemma intervalIntegrable_of_measurable_bound {F : ℝ → ℝ} {a b C : ℝ}
    (hab : a ≤ b) (hM : Measurable F) (hB : ∀ x ∈ Set.Ioc a b, ‖F x‖ ≤ C) :
    IntervalIntegrable F volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine Integrable.mono' ((integrableOn_const (C := C)).mpr (Or.inr measure_Ioc_lt_top))
    hM.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact hB x hx

private lemma measurable_shortSum (f : ℕ → ℂ) (h : ℝ) :
    Measurable (fun y : ℝ => shortSum f h y) := by
  have hpair : Measurable (fun y : ℝ => (⌊y⌋₊, ⌊y + h⌋₊)) :=
    (Nat.floor_mono.measurable).prod_mk
      ((Nat.floor_mono.measurable).comp (measurable_id.add_const h))
  exact (measurable_of_countable (fun p : ℕ × ℕ => ∑ n ∈ Finset.Ioc p.1 p.2, f n)).comp hpair

private lemma measurable_majorPhaseSum_filter (X H W : ℝ) (g : ℕ → ℂ) (β h : ℝ)
    (q b : ℕ) :
    Measurable (fun x : ℝ =>
      ∑ n ∈ (Finset.Icc (Nat.ceil x) ⌊x + h⌋₊).filter (fun n => n % q = b),
        if majorS X H W n then g n * stdExp ((n : ℝ) * β) else 0) := by
  have hpair : Measurable (fun x : ℝ => (Nat.ceil x, ⌊x + h⌋₊)) :=
    (Nat.ceil_mono.measurable).prod_mk
      ((Nat.floor_mono.measurable).comp (measurable_id.add_const h))
  exact (measurable_of_countable (fun p : ℕ × ℕ =>
    ∑ n ∈ (Finset.Icc p.1 p.2).filter (fun n => n % q = b),
      if majorS X H W n then g n * stdExp ((n : ℝ) * β) else 0)).comp hpair

private lemma measurable_majorPhaseSum (X H W : ℝ) (g : ℕ → ℂ) (β h : ℝ) :
    Measurable (fun x : ℝ => majorPhaseSum X H W g β h x) := by
  have hpair : Measurable (fun x : ℝ => (Nat.ceil x, ⌊x + h⌋₊)) :=
    (Nat.ceil_mono.measurable).prod_mk
      ((Nat.floor_mono.measurable).comp (measurable_id.add_const h))
  exact (measurable_of_countable (fun p : ℕ × ℕ =>
    ∑ n ∈ Finset.Icc p.1 p.2,
      if majorS X H W n then g n * stdExp ((n : ℝ) * β) else 0)).comp hpair

private lemma norm_shortSum_le_card_of_norm_le_one (f : ℕ → ℂ)
    (hf : ∀ n, 1 ≤ n → ‖f n‖ ≤ 1) (h y : ℝ) (hy : 0 ≤ y) (hh : 0 ≤ h) :
    ‖shortSum f h y‖ ≤ h + 1 := by
  unfold shortSum
  calc ‖∑ n ∈ Finset.Ioc ⌊y⌋₊ ⌊y + h⌋₊, f n‖
      ≤ ∑ n ∈ Finset.Ioc ⌊y⌋₊ ⌊y + h⌋₊, ‖f n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Ioc ⌊y⌋₊ ⌊y + h⌋₊, (1 : ℝ) := by
        refine Finset.sum_le_sum fun n hn => hf n ?_
        have := (Finset.mem_Ioc.mp hn).1
        omega
    _ = ((Finset.Ioc ⌊y⌋₊ ⌊y + h⌋₊).card : ℝ) := by simp
    _ = ((⌊y + h⌋₊ - ⌊y⌋₊ : ℕ) : ℝ) := by rw [Nat.card_Ioc]
    _ ≤ h + 1 := by
        have hle : ⌊y⌋₊ ≤ ⌊y + h⌋₊ := Nat.floor_mono (by linarith)
        rw [Nat.cast_sub hle]
        have h1 : (⌊y + h⌋₊ : ℝ) ≤ y + h := Nat.floor_le (by linarith)
        have h2 : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
        linarith

private lemma intervalIntegrable_norm_shortSum (f : ℕ → ℂ)
    (hf : ∀ n, 1 ≤ n → ‖f n‖ ≤ 1) (h a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hh : 0 ≤ h) :
    IntervalIntegrable (fun y => ‖shortSum f h y‖) volume a b := by
  refine intervalIntegrable_of_measurable_bound hab (measurable_shortSum f h).norm
    (C := h + 1) fun y hy => ?_
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact norm_shortSum_le_card_of_norm_le_one f hf h y (by linarith [hy.1]) hh

private lemma intervalIntegrable_norm_shortAvg (f : ℕ → ℂ)
    (hf : ∀ n, 1 ≤ n → ‖f n‖ ≤ 1) (h a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hh : 0 < h) :
    IntervalIntegrable (fun y => ‖shortAvg f h y‖) volume a b := by
  have hEq : (fun y => ‖shortAvg f h y‖) = (fun y => h⁻¹ * ‖shortSum f h y‖) := by
    ext y
    simp [shortAvg, norm_mul, norm_inv, Real.norm_of_nonneg hh.le]
  rw [hEq]
  exact (intervalIntegrable_norm_shortSum f hf h a b ha hab hh.le).const_mul h⁻¹

private lemma intervalIntegrable_norm_shortAvg_sq (f : ℕ → ℂ)
    (hf : ∀ n, 1 ≤ n → ‖f n‖ ≤ 1) (h a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hh : 0 < h) :
    IntervalIntegrable (fun y => ‖shortAvg f h y‖ ^ 2) volume a b := by
  have hsm : Measurable (fun y => ‖shortAvg f h y‖ ^ 2) := by
    have : (fun y => ‖shortAvg f h y‖ ^ 2) = fun y => (h⁻¹ * ‖shortSum f h y‖) ^ 2 := by
      ext y
      simp [shortAvg, norm_mul, norm_inv, Real.norm_of_nonneg hh.le]
    rw [this]
    exact (((measurable_shortSum f h).norm).const_mul h⁻¹).pow_const 2
  refine intervalIntegrable_of_measurable_bound hab hsm
    (C := (h⁻¹ * (h + 1)) ^ 2) fun y hy => ?_
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hnorm : ‖shortAvg f h y‖ = h⁻¹ * ‖shortSum f h y‖ := by
    simp [shortAvg, norm_mul, norm_inv, Real.norm_of_nonneg hh.le]
  rw [hnorm]
  have hle := norm_shortSum_le_card_of_norm_le_one f hf h y (by linarith [hy.1]) hh.le
  have h0 : 0 ≤ h⁻¹ * ‖shortSum f h y‖ := by positivity
  have h1 : h⁻¹ * ‖shortSum f h y‖ ≤ h⁻¹ * (h + 1) :=
    mul_le_mul_of_nonneg_left hle (by positivity)
  nlinarith

/-! ### Section 3: Elementary Cauchy–Schwarz and dyadic sum helpers -/

private lemma integral_le_sqrt_mul_sqrt_sq {f : ℝ → ℝ} {a b M : ℝ}
    (hab : a ≤ b) (hM : 0 < M)
    (hf1 : IntervalIntegrable f volume a b)
    (hf2 : IntervalIntegrable (fun y => (f y) ^ 2) volume a b)
    (hL2 : (∫ y in a..b, (f y) ^ 2) ≤ M) :
    (∫ y in a..b, f y) ≤ Real.sqrt ((b - a) * M) := by
  by_cases hba : b - a = 0
  · have hEq : a = b := by linarith
    subst hEq
    simp
  · have hba_pos : 0 < b - a := lt_of_le_of_ne (by linarith) (Ne.symm hba)
    set t : ℝ := Real.sqrt ((b - a) / M) with ht_def
    have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hba_pos hM)
    have hpt : ∀ y ∈ Set.Icc a b, f y ≤ (t / 2) * (f y) ^ 2 + 1 / (2 * t) := by
      intro y _
      have hsq : 0 ≤ (t * f y - 1) ^ 2 := sq_nonneg _
      have : t * f y ≤ (t ^ 2 * (f y) ^ 2 + 1) / 2 := by nlinarith
      have hdiv : f y ≤ ((t ^ 2 * (f y) ^ 2 + 1) / 2) / t := by
        rw [le_div_iff₀ ht_pos]; linarith
      calc f y ≤ ((t ^ 2 * (f y) ^ 2 + 1) / 2) / t := hdiv
        _ = (t / 2) * (f y) ^ 2 + 1 / (2 * t) := by field_simp [ht_pos.ne']; ring
    have hint_rhs : IntervalIntegrable (fun y => (t / 2) * (f y) ^ 2 + 1 / (2 * t)) volume a b :=
      (hf2.const_mul (t / 2)).add intervalIntegrable_const
    have hmono := intervalIntegral.integral_mono_on hab hf1 hint_rhs hpt
    rw [intervalIntegral.integral_add (hf2.const_mul (t / 2)) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hmono
    have ht_sq : t ^ 2 = (b - a) / M := Real.sq_sqrt (div_nonneg hba_pos.le hM.le)
    have hbound : (t / 2) * M + (b - a) * (1 / (2 * t)) = Real.sqrt ((b - a) * M) := by
      have h1 : (t / 2) * M + (b - a) * (1 / (2 * t)) = (t ^ 2 * M + (b - a)) / (2 * t) := by
        field_simp [ht_pos.ne']; ring
      rw [h1, ht_sq]
      have h2 : (b - a) / M * M + (b - a) = 2 * (b - a) := by
        field_simp [hM.ne']; ring
      rw [h2]
      have h3 : 2 * (b - a) / (2 * t) = (b - a) / t := by
        field_simp [ht_pos.ne']; ring
      rw [h3, ht_def, Real.sqrt_div hba_pos.le, div_div_eq_mul_div,
          Real.sqrt_mul hba_pos.le]
      have hba_sqrt : Real.sqrt (b - a) ≠ 0 := (Real.sqrt_pos.mpr hba_pos).ne'
      have hsq_ba : Real.sqrt (b - a) * Real.sqrt (b - a) = b - a := Real.mul_self_sqrt hba_pos.le
      rw [div_eq_iff hba_sqrt]
      calc (b - a) * Real.sqrt M
          = (Real.sqrt (b - a) * Real.sqrt (b - a)) * Real.sqrt M := by rw [hsq_ba]
        _ = Real.sqrt (b - a) * Real.sqrt M * Real.sqrt (b - a) := by ring
    calc (∫ y in a..b, f y)
        ≤ (t / 2) * (∫ y in a..b, (f y) ^ 2) + (b - a) * (1 / (2 * t)) := hmono
      _ ≤ (t / 2) * M + (b - a) * (1 / (2 * t)) := by
          have := mul_le_mul_of_nonneg_left hL2 (by positivity : 0 ≤ t / 2)
          linarith
      _ = Real.sqrt ((b - a) * M) := hbound

private lemma integral_dyadic_split {F : ℝ → ℝ} {U : ℝ} (hU : 0 ≤ U)
    (hInt : ∀ a b, 0 ≤ a → a ≤ b → b ≤ U → IntervalIntegrable F volume a b) :
    ∀ K : ℕ, (∫ y in (U / (2 : ℝ) ^ K)..U, F y) =
      ∑ k ∈ Finset.range K, ∫ y in (U / (2 : ℝ) ^ (k + 1))..(U / (2 : ℝ) ^ k), F y := by
  intro K
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ← ih]
    have h1 : 0 ≤ U / (2 : ℝ) ^ (K + 1) := by positivity
    have h2 : U / (2 : ℝ) ^ (K + 1) ≤ U / (2 : ℝ) ^ K := by
      gcongr; norm_num; exact Nat.le_succ K
    have h3 : U / (2 : ℝ) ^ K ≤ U := div_le_self hU (one_le_pow₀ (by norm_num))
    rw [add_comm (∫ y in (U / (2 : ℝ) ^ K)..U, F y)]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hInt _ _ h1 h2 h3)
      (hInt _ _ (h1.trans h2) h3 le_rfl)).symm

private lemma sum_dyadic_lengths (U : ℝ) (hU : 0 ≤ U) (K : ℕ) :
    (∑ k ∈ Finset.range K, U / (2 : ℝ) ^ (k + 1)) ≤ U := by
  have hEq : (∑ k ∈ Finset.range K, U / (2 : ℝ) ^ (k + 1)) = U - U / (2 : ℝ) ^ K := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, ih]
      have : U / (2 : ℝ) ^ K = U / (2 : ℝ) ^ (K + 1) + U / (2 : ℝ) ^ (K + 1) := by
        rw [pow_succ]; ring
      linarith
  rw [hEq]
  have : 0 ≤ U / (2 : ℝ) ^ K := by positivity
  linarith

/-! ### Section 4: Character orthogonality and residue-class reduction -/

private lemma stdExp_int_mul_add (k : ℤ) (t : ℝ) :
    stdExp ((k : ℝ) + t) = stdExp t := by
  rw [← ErdosDiscrepancy.Impl.LogAveragedElliott.CircleMethod.stdExp_add]
  have hk : stdExp (k : ℝ) = 1 := by
    unfold stdExp
    have harg : ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I =
        (k : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [harg]
    exact Complex.exp_int_mul_two_pi_mul_I k
  rw [hk, one_mul]

private lemma dirichletChar_indicator {q₀ : ℕ} [NeZero q₀] {b₀ : ℕ}
    (hb₀_lt : b₀ < q₀) (hcop : Nat.Coprime b₀ q₀) (m : ℕ) :
    (if m % q₀ = b₀ then (1 : ℂ) else 0) =
      ((Nat.totient q₀ : ℂ))⁻¹ *
        ∑ χ : DirichletCharacter ℂ q₀,
          χ⁻¹ ((ZMod.unitOfCoprime b₀ hcop : (ZMod q₀)ˣ) : ZMod q₀) * χ (m : ZMod q₀) := by
  set u_b : (ZMod q₀)ˣ := ZMod.unitOfCoprime b₀ hcop
  have hphi_pos : 0 < Nat.totient q₀ := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q₀))
  have hphi_ne : (Nat.totient q₀ : ℂ) ≠ 0 := by exact_mod_cast hphi_pos.ne'
  have hub_val : (u_b : ZMod q₀) = (b₀ : ZMod q₀) := ZMod.coe_unitOfCoprime b₀ hcop
  by_cases hm_unit : IsUnit (m : ZMod q₀)
  · rcases hm_unit with ⟨u_m, hum⟩
    rw [← hum, Selberg.LargeSieve.sum_dirichletChar_eq u_b u_m]
    have hiff : u_b = u_m ↔ m % q₀ = b₀ := by
      constructor
      · intro heq
        have hcast : (m : ZMod q₀) = (b₀ : ZMod q₀) := by
          rw [← hum, ← heq, hub_val]
        have hmod := (ZMod.natCast_eq_natCast_iff' m b₀ q₀).mp hcast
        rwa [Nat.mod_eq_of_lt hb₀_lt] at hmod
      · intro hmod
        apply Units.ext
        rw [hub_val, hum]
        exact ((ZMod.natCast_eq_natCast_iff' m b₀ q₀).mpr (by rw [hmod, Nat.mod_eq_of_lt hb₀_lt])).symm
    by_cases hcond : m % q₀ = b₀
    · rw [if_pos hcond, if_pos (hiff.mpr hcond), inv_mul_cancel₀ hphi_ne]
    · rw [if_neg hcond, if_neg (mt hiff.mp hcond), mul_zero]
  · have hnot : m % q₀ ≠ b₀ := by
      intro hmod
      have hcast : (m : ZMod q₀) = (b₀ : ZMod q₀) :=
        (ZMod.natCast_eq_natCast_iff' m b₀ q₀).mpr (by rw [hmod, Nat.mod_eq_of_lt hb₀_lt])
      rw [hcast, ← hub_val] at hm_unit
      exact hm_unit u_b.isUnit
    rw [if_neg hnot]
    have hsum0 : (∑ χ : DirichletCharacter ℂ q₀, χ⁻¹ (u_b : ZMod q₀) * χ (m : ZMod q₀)) = 0 := by
      apply Finset.sum_eq_zero
      intro χ _
      rw [MulChar.map_nonunit χ hm_unit, mul_zero]
    rw [hsum0, mul_zero]

private lemma residue_slice_pointwise_bound
    {X H W : ℝ} (hS : MajorArcScales X H W)
    {g : ℕ → ℂ} (hg_mul : IsCompletelyMultiplicative g)
    (hg_norm : ∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ 1)
    {a : ℤ} {q b d₀ q₀ : ℕ} [NeZero q₀]
    (hq1 : 1 ≤ q) (hqW : (q : ℝ) ≤ W) (hbq : b < q)
    (hd₀_eq : d₀ = Nat.gcd b q) (hq₀_eq : q₀ = q / d₀)
    {h : ℝ} (hh_pos : 0 < h) (hh_hi : h ≤ H)
    {x : ℝ} (hx0 : 0 ≤ x) (hx_hi : x ≤ X - H)
    (hx_ne : ∀ m : ℕ, x ≠ (d₀ : ℝ) * (m : ℝ)) :
    ‖∑ n ∈ (Finset.Icc (Nat.ceil x) ⌊x + h⌋₊).filter (fun n => n % q = b),
        if majorS X H W n then g n * stdExp ((n : ℝ) * ((a : ℝ) / (q : ℝ))) else 0‖ ≤
      ((Nat.totient q₀ : ℝ))⁻¹ *
        ∑ χ : DirichletCharacter ℂ q₀,
          ‖shortSum
            (fun m : ℕ => if 1 ≤ m ∧
              HasTypicalFactors
                (mrtP (majorP1 W) (majorQ1 H W))
                (mrtQ (majorP1 W) (majorQ1 H W))
                (majorJ X H W) m
              then g m * χ (m : ZMod q₀) else 0)
            (h / (d₀ : ℝ)) (x / (d₀ : ℝ))‖ := by
  subst hd₀_eq; subst hq₀_eq
  set d₀ := Nat.gcd b q
  set q₀ := q / d₀
  set b₀ := b / d₀
  have hq_pos : 0 < q := Nat.lt_of_lt_of_le Nat.zero_lt_one hq1
  have hd₀_pos : 0 < d₀ := Nat.gcd_pos_of_pos_right b hq_pos
  have hd₀_pos_r : (0 : ℝ) < (d₀ : ℝ) := by exact_mod_cast hd₀_pos
  have hd₀_dvd_b : d₀ ∣ b := Nat.gcd_dvd_left b q
  have hd₀_dvd_q : d₀ ∣ q := Nat.gcd_dvd_right b q
  have hd₀_mul_b₀ : d₀ * b₀ = b := Nat.mul_div_cancel' hd₀_dvd_b
  have hd₀_mul_q₀ : d₀ * q₀ = q := Nat.mul_div_cancel' hd₀_dvd_q
  have hb₀_lt : b₀ < q₀ := by
    have : d₀ * b₀ < d₀ * q₀ := by rw [hd₀_mul_b₀, hd₀_mul_q₀]; exact hbq
    exact lt_of_mul_lt_mul_left this (Nat.zero_le d₀)
  have hcop : Nat.Coprime b₀ q₀ := Nat.coprime_div_gcd_div_gcd hd₀_pos
  set u_b : (ZMod q₀)ˣ := ZMod.unitOfCoprime b₀ hcop
  -- Scale facts for `hasTypicalFactors_mul_of_lt`
  have hW_pow250 := scales_W_pow250_le_H hS
  rcases hS with ⟨_, _, hW10, _, _, _⟩
  have hP1_gt10 : 10 < majorP1 W := by
    unfold majorP1
    calc (10 : ℝ) < 10 ^ (2 : ℕ) := by norm_num
      _ ≤ W ^ (2 : ℕ) := pow_le_pow_left₀ (by norm_num) hW10 2
      _ ≤ W ^ (200 : ℕ) := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hP1_lt_Q1 : majorP1 W < majorQ1 H W := by
    unfold majorP1 majorQ1
    rw [lt_div_iff₀ (by positivity)]
    calc W ^ (200 : ℕ) * W ^ (3 : ℕ) = W ^ (203 : ℕ) := by ring
      _ < W ^ (250 : ℕ) := pow_lt_pow_right₀ (by linarith) (by norm_num)
      _ ≤ H := hW_pow250
  have hd₀_lt_P1 : (d₀ : ℝ) < majorP1 W := by
    have hd₀_le_q : (d₀ : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast Nat.le_of_dvd hq_pos hd₀_dvd_q
    unfold majorP1
    calc (d₀ : ℝ) ≤ (q : ℝ) := hd₀_le_q
      _ ≤ W := hqW
      _ = W ^ (1 : ℕ) := (pow_one _).symm
      _ < W ^ (200 : ℕ) := pow_lt_pow_right₀ (by linarith) (by norm_num)
  have hP_mono : ∀ j ∈ Finset.Icc 1 (majorJ X H W),
      majorP1 W ≤ mrtP (majorP1 W) (majorQ1 H W) j :=
    fun j hj => mrtP_ge_P1 hP1_gt10 hP1_lt_Q1 j (Finset.mem_Icc.mp hj).1
  -- Reindex `n = d₀ * m`
  set S_n := (Finset.Icc (Nat.ceil x) ⌊x + h⌋₊).filter (fun n => n % q = b)
  set S_m := (Finset.Ioc ⌊x / (d₀ : ℝ)⌋₊ ⌊x / (d₀ : ℝ) + h / (d₀ : ℝ)⌋₊).filter
    (fun m => m % q₀ = b₀)
  have hsum_reindex :
      (∑ n ∈ S_n, if majorS X H W n then g n * stdExp ((n : ℝ) * ((a : ℝ) / (q : ℝ))) else 0) =
      (g d₀ * stdExp ((b : ℝ) * ((a : ℝ) / (q : ℝ)))) *
        ∑ m ∈ S_m,
          if 1 ≤ m ∧ HasTypicalFactors
            (mrtP (majorP1 W) (majorQ1 H W))
            (mrtQ (majorP1 W) (majorQ1 H W))
            (majorJ X H W) m
          then g m else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun n _ => n / d₀) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [S_n, S_m, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hn ⊢
      rcases hn with ⟨⟨hlo, hhi⟩, hmod⟩
      have hdvd_n : d₀ ∣ n := by
        have : n = q * (n / q) + b := by rw [← hmod]; exact (Nat.div_add_mod n q).symm
        rw [this]
        exact dvd_add (dvd_mul_of_dvd_left hd₀_dvd_q _) hd₀_dvd_b
      have hn_eq : d₀ * (n / d₀) = n := Nat.mul_div_cancel' hdvd_n
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [Nat.floor_lt (by positivity)]
        have hx_le : x ≤ (n : ℝ) := (Nat.ceil_le.mp hlo)
        have hx_lt : x < (n : ℝ) := lt_of_le_of_ne hx_le (by
          have := hx_ne (n / d₀)
          rw [← Nat.cast_mul, hn_eq] at this
          exact this)
        rw [div_lt_iff₀ hd₀_pos_r]
        have : ((n / d₀ : ℕ) : ℝ) * (d₀ : ℝ) = (n : ℝ) := by
          rw [mul_comm, ← Nat.cast_mul, hn_eq]
        linarith
      · rw [Nat.le_floor_iff (by positivity)]
        have hn_le : (n : ℝ) ≤ x + h := (Nat.le_floor_iff (by linarith)).mp hhi
        rw [← add_div, le_div_iff₀ hd₀_pos_r]
        have : ((n / d₀ : ℕ) : ℝ) * (d₀ : ℝ) = (n : ℝ) := by
          rw [mul_comm, ← Nat.cast_mul, hn_eq]
        linarith
      · have h1 : (d₀ * (n / d₀)) % (d₀ * q₀) = d₀ * b₀ := by
          rw [hn_eq, hd₀_mul_q₀, hd₀_mul_b₀, hmod]
        rw [Nat.mul_mod_mul_left] at h1
        exact Nat.eq_of_mul_eq_mul_left hd₀_pos h1
    · intro n₁ hn₁ n₂ hn₂ heq
      dsimp only at heq
      simp only [S_n, Finset.mem_filter] at hn₁ hn₂
      have hd1 : d₀ ∣ n₁ := by
        have : n₁ = q * (n₁ / q) + b := by rw [← hn₁.2]; exact (Nat.div_add_mod n₁ q).symm
        rw [this]; exact dvd_add (dvd_mul_of_dvd_left hd₀_dvd_q _) hd₀_dvd_b
      have hd2 : d₀ ∣ n₂ := by
        have : n₂ = q * (n₂ / q) + b := by rw [← hn₂.2]; exact (Nat.div_add_mod n₂ q).symm
        rw [this]; exact dvd_add (dvd_mul_of_dvd_left hd₀_dvd_q _) hd₀_dvd_b
      rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, heq]
    · intro m hm
      simp only [S_n, S_m, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hm ⊢
      rcases hm with ⟨⟨hlo, hhi⟩, hmod⟩
      refine ⟨d₀ * m, ⟨⟨?_, ?_⟩, ?_⟩, Nat.mul_div_right m hd₀_pos⟩
      · rw [Nat.ceil_le]
        have hlt : x / (d₀ : ℝ) < (m : ℝ) := (Nat.floor_lt (by positivity)).mp hlo
        have := (div_lt_iff₀ hd₀_pos_r).mp hlt
        push_cast; linarith
      · rw [Nat.le_floor_iff (by linarith)]
        have hle : (m : ℝ) ≤ x / (d₀ : ℝ) + h / (d₀ : ℝ) := (Nat.le_floor_iff (by positivity)).mp hhi
        rw [← add_div, le_div_iff₀ hd₀_pos_r] at hle
        push_cast; linarith
      · rw [← hd₀_mul_q₀, ← hd₀_mul_b₀, Nat.mul_mod_mul_left, hmod]
    · intro n hn
      simp only [S_n, Finset.mem_filter, Finset.mem_Icc] at hn
      rcases hn with ⟨⟨hlo, hhi⟩, hmod⟩
      have hdvd_n : d₀ ∣ n := by
        have : n = q * (n / q) + b := by rw [← hmod]; exact (Nat.div_add_mod n q).symm
        rw [this]; exact dvd_add (dvd_mul_of_dvd_left hd₀_dvd_q _) hd₀_dvd_b
      have hn_eq : d₀ * (n / d₀) = n := Nat.mul_div_cancel' hdvd_n
      have hn_le_X : (n : ℝ) ≤ X := by
        have : (n : ℝ) ≤ x + h := (Nat.le_floor_iff (by linarith)).mp hhi
        linarith
      have hcond_iff : majorS X H W n ↔
          1 ≤ n / d₀ ∧ HasTypicalFactors
            (mrtP (majorP1 W) (majorQ1 H W))
            (mrtQ (majorP1 W) (majorQ1 H W))
            (majorJ X H W) (n / d₀) := by
        unfold majorS
        have h1_iff : 1 ≤ n ↔ 1 ≤ n / d₀ := by
          conv_lhs => rw [← hn_eq]
          constructor
          · intro h1; by_contra h0; push_neg at h0
            have h0' : n / d₀ = 0 := Nat.lt_one_iff.mp h0
            rw [h0', mul_zero] at h1; omega
          · intro h1; exact Nat.mul_pos hd₀_pos h1
        have htf_iff := hasTypicalFactors_mul_of_lt
          (mrtP (majorP1 W) (majorQ1 H W)) (mrtQ (majorP1 W) (majorQ1 H W))
          (majorJ X H W) d₀ (n / d₀) hd₀_pos hd₀_lt_P1 hP_mono
        rw [hn_eq] at htf_iff
        exact ⟨fun ⟨h1, _, htf⟩ => ⟨h1_iff.mp h1, htf_iff.mp htf⟩,
               fun ⟨h1, htf⟩ => ⟨h1_iff.mpr h1, hn_le_X, htf_iff.mpr htf⟩⟩
      by_cases hcond : majorS X H W n
      · rw [if_pos hcond, if_pos (hcond_iff.mp hcond)]
        have hm1 : 1 ≤ n / d₀ := (hcond_iff.mp hcond).1
        have hg_eq : g n = g d₀ * g (n / d₀) := by
          conv_lhs => rw [← hn_eq]
          exact hg_mul.2 d₀ (n / d₀) hd₀_pos hm1
        have hphase_eq : stdExp ((n : ℝ) * ((a : ℝ) / (q : ℝ))) =
            stdExp ((b : ℝ) * ((a : ℝ) / (q : ℝ))) := by
          have hdiv : n = q * (n / q) + b := by rw [← hmod]; exact (Nat.div_add_mod n q).symm
          have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast hq_pos.ne'
          set k : ℤ := ((n / q : ℕ) : ℤ) * a
          have hreal : (n : ℝ) * ((a : ℝ) / (q : ℝ)) =
              (k : ℝ) + (b : ℝ) * ((a : ℝ) / (q : ℝ)) := by
            have hk_cast : (k : ℝ) = ((n / q : ℕ) : ℝ) * (a : ℝ) := by
              dsimp only [k]; push_cast; rfl
            rw [hk_cast]
            conv_lhs => rw [hdiv]
            push_cast
            field_simp [hq_ne]
            ring
          rw [hreal, stdExp_int_mul_add]
        rw [hg_eq, hphase_eq]
        ring
      · rw [if_neg hcond, if_neg (mt hcond_iff.mpr hcond), mul_zero]
  -- Expand the `m % q₀ = b₀` filter via Dirichlet characters
  rw [hsum_reindex, norm_mul]
  have hpref_le : ‖g d₀ * stdExp ((b : ℝ) * ((a : ℝ) / (q : ℝ)))‖ ≤ 1 := by
    rw [norm_mul, ErdosDiscrepancy.Impl.LogAveragedElliott.CircleMethod.norm_stdExp, mul_one]
    exact hg_norm d₀ hd₀_pos
  have hchar_expand :
      (∑ m ∈ S_m,
        if 1 ≤ m ∧ HasTypicalFactors
          (mrtP (majorP1 W) (majorQ1 H W))
          (mrtQ (majorP1 W) (majorQ1 H W))
          (majorJ X H W) m
        then g m else 0) =
      ((Nat.totient q₀ : ℂ))⁻¹ *
        ∑ χ : DirichletCharacter ℂ q₀,
          χ⁻¹ (u_b : ZMod q₀) *
            shortSum
              (fun m : ℕ => if 1 ≤ m ∧
                HasTypicalFactors
                  (mrtP (majorP1 W) (majorQ1 H W))
                  (mrtQ (majorP1 W) (majorQ1 H W))
                  (majorJ X H W) m
                then g m * χ (m : ZMod q₀) else 0)
              (h / (d₀ : ℝ)) (x / (d₀ : ℝ)) := by
    simp only [S_m, Finset.sum_filter, shortSum]
    have hstep1 :
        (∑ m ∈ Finset.Ioc ⌊x / (d₀ : ℝ)⌋₊ ⌊x / (d₀ : ℝ) + h / (d₀ : ℝ)⌋₊,
          if m % q₀ = b₀ then
            (if 1 ≤ m ∧ HasTypicalFactors
              (mrtP (majorP1 W) (majorQ1 H W))
              (mrtQ (majorP1 W) (majorQ1 H W))
              (majorJ X H W) m
            then g m else 0)
          else 0) =
        ∑ m ∈ Finset.Ioc ⌊x / (d₀ : ℝ)⌋₊ ⌊x / (d₀ : ℝ) + h / (d₀ : ℝ)⌋₊,
          ((if m % q₀ = b₀ then (1 : ℂ) else 0) *
            (if 1 ≤ m ∧ HasTypicalFactors
              (mrtP (majorP1 W) (majorQ1 H W))
              (mrtQ (majorP1 W) (majorQ1 H W))
              (majorJ X H W) m
            then g m else 0)) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      split_ifs <;> simp
    rw [hstep1]
    simp_rw [dirichletChar_indicator hb₀_lt hcop]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs <;> ring
  have hnorm_inner :
      ‖∑ m ∈ S_m,
        if 1 ≤ m ∧ HasTypicalFactors
          (mrtP (majorP1 W) (majorQ1 H W))
          (mrtQ (majorP1 W) (majorQ1 H W))
          (majorJ X H W) m
        then g m else 0‖ ≤
      ((Nat.totient q₀ : ℝ))⁻¹ *
        ∑ χ : DirichletCharacter ℂ q₀,
          ‖shortSum
            (fun m : ℕ => if 1 ≤ m ∧
              HasTypicalFactors
                (mrtP (majorP1 W) (majorQ1 H W))
                (mrtQ (majorP1 W) (majorQ1 H W))
                (majorJ X H W) m
              then g m * χ (m : ZMod q₀) else 0)
            (h / (d₀ : ℝ)) (x / (d₀ : ℝ))‖ := by
    rw [hchar_expand, norm_mul, norm_inv, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ‖∑ χ : DirichletCharacter ℂ q₀,
            χ⁻¹ (u_b : ZMod q₀) *
              shortSum _ (h / (d₀ : ℝ)) (x / (d₀ : ℝ))‖
        ≤ ∑ χ : DirichletCharacter ℂ q₀,
            ‖χ⁻¹ (u_b : ZMod q₀) * shortSum _ (h / (d₀ : ℝ)) (x / (d₀ : ℝ))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ χ : DirichletCharacter ℂ q₀,
            ‖shortSum _ (h / (d₀ : ℝ)) (x / (d₀ : ℝ))‖ := by
          refine Finset.sum_le_sum fun χ _ => ?_
          rw [norm_mul]
          have hχ_le : ‖χ⁻¹ (u_b : ZMod q₀)‖ ≤ 1 := dirichletChar_norm_le_one χ⁻¹ _
          exact mul_le_of_le_one_left (norm_nonneg _) hχ_le
  calc ‖g d₀ * stdExp ((b : ℝ) * ((a : ℝ) / (q : ℝ)))‖ * ‖∑ m ∈ S_m, _‖
      ≤ 1 * ‖∑ m ∈ S_m, _‖ := mul_le_mul_of_nonneg_right hpref_le (norm_nonneg _)
    _ = ‖∑ m ∈ S_m, _‖ := one_mul _
    _ ≤ _ := hnorm_inner

/-! ### Section 5: Dyadic-block L¹ bound for a single character twist -/

private lemma dyadic_character_integral_bound
    {C₀ X H W : ℝ} (hC₀_pos : 0 < C₀) (hScales : MajorArcScales X H W) (hHX : H ≤ X)
    {g : ℕ → ℂ} (hg_norm : ∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ 1)
    {q₀ d₀ : ℕ} [NeZero q₀] (χ : DirichletCharacter ℂ q₀)
    (hd₀_pos : 0 < d₀) (hd₀_le_W : (d₀ : ℝ) ≤ W)
    {h : ℝ} (hh_lo : H / (W ^ 2) ≤ h) (hh_hi : h ≤ H)
    (hBlockL2 : ∀ (X' h' : ℝ), Real.sqrt X ≤ X' → 2 * X' ≤ X →
      majorQ1 H W ≤ h' → 1 ≤ h' → h' ≤ X' →
      (1 / X') * (∫ y in X'..(2 * X'),
        ‖shortAvg
          (fun m : ℕ => if 1 ≤ m ∧
            HasTypicalFactors
              (mrtP (majorP1 W) (majorQ1 H W))
              (mrtQ (majorP1 W) (majorQ1 H W))
              (majorJ X H W) m
            then g m * χ (m : ZMod q₀) else 0) h' y‖ ^ 2) ≤
        C₀ / Real.rpow W (5 / 2 : ℝ)) :
    (d₀ : ℝ) * (∫ y in (0 : ℝ)..((X - H) / (d₀ : ℝ)),
      ‖shortSum
        (fun m : ℕ => if 1 ≤ m ∧
          HasTypicalFactors
            (mrtP (majorP1 W) (majorQ1 H W))
            (mrtQ (majorP1 W) (majorQ1 H W))
            (majorJ X H W) m
          then g m * χ (m : ZMod q₀) else 0)
        (h / (d₀ : ℝ)) y‖) ≤
      (Real.sqrt C₀ + 2) * h * X / Real.rpow W (5 / 4 : ℝ) := by
  have hW_pow250 := scales_W_pow250_le_H hScales
  have hH_le_sqrtX := scales_H_le_sqrtX hScales
  have hsqrtX_le := scales_sqrtX_le_X_div_2W10 hScales
  have hT_le_U := scales_X_div_W10_le_U hScales hd₀_pos hd₀_le_W
  rcases hScales with ⟨hX10, hH10, hW10, _, _, _⟩
  have hX_pos : 0 < X := by linarith
  have hW_pos : 0 < W := by linarith
  have hXH_nn : 0 ≤ X - H := by linarith
  have hd₀_pos_r : (0 : ℝ) < (d₀ : ℝ) := by exact_mod_cast hd₀_pos
  have hd₀_ge1_r : (1 : ℝ) ≤ (d₀ : ℝ) := by exact_mod_cast hd₀_pos
  have hQ1_ge1 : 1 ≤ majorQ1 H W := by
    unfold majorQ1
    rw [one_le_div (by positivity)]
    calc W ^ (3 : ℕ) ≤ W ^ (250 : ℕ) := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ ≤ H := hW_pow250
  have hh_pos : 0 < h := by
    have : 0 < H / W ^ (2 : ℕ) := by positivity
    linarith
  set h' := h / (d₀ : ℝ)
  set U := (X - H) / (d₀ : ℝ)
  set T := X / W ^ (10 : ℕ)
  have hQ1_le_h' : majorQ1 H W ≤ h' := by
    unfold majorQ1
    have h1 : H / W ^ (3 : ℕ) = (H / W ^ (2 : ℕ)) / W := by ring
    rw [h1]
    calc (H / W ^ (2 : ℕ)) / W ≤ (H / W ^ (2 : ℕ)) / (d₀ : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hd₀_pos_r hd₀_le_W
      _ ≤ h / (d₀ : ℝ) := div_le_div_of_nonneg_right hh_lo hd₀_pos_r.le
  have hh'_ge1 : 1 ≤ h' := hQ1_ge1.trans hQ1_le_h'
  have hh'_pos : 0 < h' := by linarith
  have hh'_le_sqrtX : h' ≤ Real.sqrt X := by
    calc h' = h / (d₀ : ℝ) := rfl
      _ ≤ h := div_le_self hh_pos.le hd₀_ge1_r
      _ ≤ H := hh_hi
      _ ≤ Real.sqrt X := hH_le_sqrtX
  have hU_nn : 0 ≤ U := by positivity
  have hU_le_X : U ≤ X := by
    calc U = (X - H) / (d₀ : ℝ) := rfl
      _ ≤ X - H := div_le_self hXH_nn hd₀_ge1_r
      _ ≤ X := by linarith
  have hT_pos : 0 < T := by positivity
  set f : ℕ → ℂ := fun m =>
    if 1 ≤ m ∧ HasTypicalFactors
      (mrtP (majorP1 W) (majorQ1 H W))
      (mrtQ (majorP1 W) (majorQ1 H W))
      (majorJ X H W) m
    then g m * χ (m : ZMod q₀) else 0
  have hf_norm : ∀ m : ℕ, 1 ≤ m → ‖f m‖ ≤ 1 := by
    intro m hm
    dsimp only [f]
    split_ifs
    · exact norm_mul_dirichletChar_le_one g q₀ χ hg_norm m hm
    · simp
  -- Choose minimal `K : ℕ` with `U / 2 ^ K ≤ T`
  have hK_ex : ∃ K : ℕ, U / (2 : ℝ) ^ K ≤ T := by
    obtain ⟨K, hK⟩ := exists_nat_gt (U / T)
    refine ⟨K, ?_⟩
    have h2K : (K : ℝ) < (2 : ℝ) ^ K := by exact_mod_cast Nat.lt_two_pow_self
    have hUT : U / T < (2 : ℝ) ^ K := hK.trans h2K
    rw [div_le_iff₀ (by positivity)]
    have := (div_lt_iff₀ hT_pos).mp hUT
    linarith
  set K := Nat.find hK_ex
  have hK_le : U / (2 : ℝ) ^ K ≤ T := Nat.find_spec hK_ex
  have hK_min : ∀ k < K, T < U / (2 : ℝ) ^ k := fun k hk =>
    not_le.mp (Nat.find_min hK_ex hk)
  have hInt_F : ∀ a₁ b₁, 0 ≤ a₁ → a₁ ≤ b₁ → b₁ ≤ U →
      IntervalIntegrable (fun y => ‖shortSum f h' y‖) volume a₁ b₁ :=
    fun a₁ b₁ ha₁ hab₁ _ =>
      intervalIntegrable_norm_shortSum f hf_norm h' a₁ b₁ ha₁ hab₁ hh'_pos.le
  have hUK_nn : 0 ≤ U / (2 : ℝ) ^ K := by positivity
  have hUK_le_U : U / (2 : ℝ) ^ K ≤ U := div_le_self hU_nn (one_le_pow₀ (by norm_num))
  have hsplit_0U :
      (∫ y in (0 : ℝ)..U, ‖shortSum f h' y‖) =
        (∫ y in (0 : ℝ)..(U / (2 : ℝ) ^ K), ‖shortSum f h' y‖) +
        (∫ y in (U / (2 : ℝ) ^ K)..U, ‖shortSum f h' y‖) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hInt_F 0 _ le_rfl hUK_nn hUK_le_U)
      (hInt_F _ U hUK_nn hUK_le_U le_rfl)).symm
  -- Tail integral on `0..(U / 2 ^ K)`
  have htail :
      (∫ y in (0 : ℝ)..(U / (2 : ℝ) ^ K), ‖shortSum f h' y‖) ≤
        2 * X * h' / Real.rpow W (5 / 4 : ℝ) := by
    have hpt_tail : ∀ y ∈ Set.Icc (0 : ℝ) (U / (2 : ℝ) ^ K), ‖shortSum f h' y‖ ≤ 2 * h' := by
      intro y hy
      have := norm_shortSum_le_card_of_norm_le_one f hf_norm h' y hy.1 hh'_pos.le
      linarith
    have hm := intervalIntegral.integral_mono_on hUK_nn
      (hInt_F 0 _ le_rfl hUK_nn hUK_le_U) intervalIntegrable_const hpt_tail
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm
    have hW_rpow : Real.rpow W (5 / 4 : ℝ) ≤ W ^ (10 : ℕ) := by
      rw [← Real.rpow_natCast W 10]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    calc (∫ y in (0 : ℝ)..(U / (2 : ℝ) ^ K), ‖shortSum f h' y‖)
        ≤ (U / (2 : ℝ) ^ K) * (2 * h') := hm
      _ ≤ T * (2 * h') := mul_le_mul_of_nonneg_right hK_le (by positivity)
      _ = 2 * X * h' / W ^ (10 : ℕ) := by dsimp only [T]; ring
      _ ≤ 2 * X * h' / Real.rpow W (5 / 4 : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hW_pos _) hW_rpow
  -- Dyadic blocks on `(U / 2 ^ K)..U`
  have hblock : ∀ k ∈ Finset.range K,
      (∫ y in (U / (2 : ℝ) ^ (k + 1))..(U / (2 : ℝ) ^ k), ‖shortSum f h' y‖) ≤
        Real.sqrt C₀ * (U / (2 : ℝ) ^ (k + 1)) * h' / Real.rpow W (5 / 4 : ℝ) := by
    intro k hk
    have hk_lt : k < K := Finset.mem_range.mp hk
    set X' := U / (2 : ℝ) ^ (k + 1)
    have h2X' : 2 * X' = U / (2 : ℝ) ^ k := by
      dsimp only [X']; rw [pow_succ]; ring
    have hT_lt_2X' : T < 2 * X' := by rw [h2X']; exact hK_min k hk_lt
    have hsqrtX_le_X' : Real.sqrt X ≤ X' := by
      have : T / 2 = X / (2 * W ^ (10 : ℕ)) := by dsimp only [T]; ring
      linarith
    have hX'_pos : 0 < X' := lt_of_lt_of_le (Real.sqrt_pos.mpr hX_pos) hsqrtX_le_X'
    have h2X'_le_X : 2 * X' ≤ X := by
      rw [h2X']
      exact (div_le_self hU_nn (one_le_pow₀ (by norm_num))).trans hU_le_X
    have hh'_le_X' : h' ≤ X' := hh'_le_sqrtX.trans hsqrtX_le_X'
    have hL2_raw := hBlockL2 X' h' hsqrtX_le_X' h2X'_le_X hQ1_le_h' hh'_ge1 hh'_le_X'
    have hL2 : (∫ y in X'..(2 * X'), ‖shortAvg f h' y‖ ^ 2) ≤
        C₀ * X' / Real.rpow W (5 / 2 : ℝ) := by
      have := mul_le_mul_of_nonneg_left hL2_raw hX'_pos.le
      have hcancel : X' * ((1 / X') * ∫ y in X'..(2 * X'), ‖shortAvg f h' y‖ ^ 2) =
          ∫ y in X'..(2 * X'), ‖shortAvg f h' y‖ ^ 2 := by
        field_simp [hX'_pos.ne']
      rw [hcancel] at this
      linarith [show X' * (C₀ / Real.rpow W (5 / 2 : ℝ)) =
        C₀ * X' / Real.rpow W (5 / 2 : ℝ) by ring]
    have hM_pos : 0 < C₀ * X' / Real.rpow W (5 / 2 : ℝ) :=
      div_pos (mul_pos hC₀_pos hX'_pos) (Real.rpow_pos_of_pos hW_pos _)
    have hL1_avg := integral_le_sqrt_mul_sqrt_sq (a := X') (b := 2 * X')
      (by linarith) hM_pos
      (intervalIntegrable_norm_shortAvg f hf_norm h' X' (2 * X') hX'_pos.le (by linarith) hh'_pos)
      (intervalIntegrable_norm_shortAvg_sq f hf_norm h' X' (2 * X') hX'_pos.le (by linarith) hh'_pos)
      hL2
    have hsqrt_simp : Real.sqrt ((2 * X' - X') * (C₀ * X' / Real.rpow W (5 / 2 : ℝ))) =
        Real.sqrt C₀ * X' / Real.rpow W (5 / 4 : ℝ) := by
      have h1 : (2 * X' - X') * (C₀ * X' / Real.rpow W (5 / 2 : ℝ)) =
          (C₀ / Real.rpow W (5 / 2 : ℝ)) * (X' * X') := by ring
      have hW52_nn : 0 ≤ C₀ / Real.rpow W (5 / 2 : ℝ) :=
        div_nonneg hC₀_pos.le (Real.rpow_pos_of_pos hW_pos (5 / 2 : ℝ)).le
      rw [h1, Real.sqrt_mul hW52_nn, Real.sqrt_mul_self hX'_pos.le, Real.sqrt_div hC₀_pos.le]
      have hW_sqrt : Real.sqrt (Real.rpow W (5 / 2 : ℝ)) = Real.rpow W (5 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        change (W ^ (5 / 2 : ℝ)) ^ (1 / 2 : ℝ) = W ^ (5 / 4 : ℝ)
        rw [← Real.rpow_mul hW_pos.le]
        norm_num
      rw [hW_sqrt]
      ring
    rw [hsqrt_simp] at hL1_avg
    have hsum_eq_avg :
        (∫ y in X'..(2 * X'), ‖shortSum f h' y‖) =
          h' * ∫ y in X'..(2 * X'), ‖shortAvg f h' y‖ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ => ?_
      simp [shortAvg, norm_mul, norm_inv, Real.norm_of_nonneg hh'_pos.le]
      field_simp [hh'_pos.ne']
    rw [← h2X', hsum_eq_avg]
    calc h' * (∫ y in X'..(2 * X'), ‖shortAvg f h' y‖)
        ≤ h' * (Real.sqrt C₀ * X' / Real.rpow W (5 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hL1_avg hh'_pos.le
      _ = Real.sqrt C₀ * X' * h' / Real.rpow W (5 / 4 : ℝ) := by ring
  have hmain :
      (∫ y in (U / (2 : ℝ) ^ K)..U, ‖shortSum f h' y‖) ≤
        Real.sqrt C₀ * U * h' / Real.rpow W (5 / 4 : ℝ) := by
    rw [integral_dyadic_split hU_nn hInt_F K]
    calc (∑ k ∈ Finset.range K,
            ∫ y in (U / (2 : ℝ) ^ (k + 1))..(U / (2 : ℝ) ^ k), ‖shortSum f h' y‖)
        ≤ ∑ k ∈ Finset.range K,
            Real.sqrt C₀ * (U / (2 : ℝ) ^ (k + 1)) * h' / Real.rpow W (5 / 4 : ℝ) :=
          Finset.sum_le_sum hblock
      _ = (Real.sqrt C₀ * h' / Real.rpow W (5 / 4 : ℝ)) *
            ∑ k ∈ Finset.range K, U / (2 : ℝ) ^ (k + 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ (Real.sqrt C₀ * h' / Real.rpow W (5 / 4 : ℝ)) * U :=
          mul_le_mul_of_nonneg_left (sum_dyadic_lengths U hU_nn K)
            (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hh'_pos.le)
              (Real.rpow_pos_of_pos hW_pos _).le)
      _ = Real.sqrt C₀ * U * h' / Real.rpow W (5 / 4 : ℝ) := by ring
  rw [hsplit_0U]
  have hd₀_h' : (d₀ : ℝ) * h' = h := by
    dsimp only [h']; field_simp [hd₀_pos_r.ne']
  calc (d₀ : ℝ) * ((∫ y in (0 : ℝ)..(U / (2 : ℝ) ^ K), ‖shortSum f h' y‖) +
          (∫ y in (U / (2 : ℝ) ^ K)..U, ‖shortSum f h' y‖))
      ≤ (d₀ : ℝ) * (2 * X * h' / Real.rpow W (5 / 4 : ℝ) +
          Real.sqrt C₀ * U * h' / Real.rpow W (5 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (add_le_add htail hmain) hd₀_pos_r.le
    _ = (2 * X + Real.sqrt C₀ * U) * ((d₀ : ℝ) * h') / Real.rpow W (5 / 4 : ℝ) := by ring
    _ = (2 * X + Real.sqrt C₀ * U) * h / Real.rpow W (5 / 4 : ℝ) := by rw [hd₀_h']
    _ ≤ (2 * X + Real.sqrt C₀ * X) * h / Real.rpow W (5 / 4 : ℝ) := by
        gcongr
        exact Real.rpow_nonneg hW_pos.le _
    _ = (Real.sqrt C₀ + 2) * h * X / Real.rpow W (5 / 4 : ℝ) := by ring

/-! ### Section 6: Main theorem -/

theorem residue_bound_from_dyadic_block :
    DyadicBlockMeanSquareStatement → ResidueBoundStatement := by
  rintro ⟨C₀, hC₀_pos, hDyadic⟩
  refine ⟨Real.sqrt C₀ + 2, by positivity, ?_⟩
  intro X H W hScales hHX g hg_mul hg_norm hg_np a q hq1 hqW haq h hh_lo hh_hi
  have hXH_nn : 0 ≤ X - H := by linarith
  have hh_pos : 0 < h := by
    have hH10 : 10 ≤ H := hScales.2.1
    have hW10 : 10 ≤ W := hScales.2.2.1
    have : 0 < H / W ^ (2 : ℕ) := by positivity
    linarith
  let sliceFn : ℕ → ℝ → ℂ := fun b x =>
    ∑ n ∈ (Finset.Icc (Nat.ceil x) ⌊x + h⌋₊).filter (fun n => n % q = b),
      if majorS X H W n then g n * stdExp ((n : ℝ) * ((a : ℝ) / (q : ℝ))) else 0
  have hpt_split : ∀ x ∈ Set.Icc (0 : ℝ) (X - H),
      ‖majorPhaseSum X H W g ((a : ℝ) / (q : ℝ)) h x‖ ≤
        ∑ b ∈ Finset.range q, ‖sliceFn b x‖ := by
    intro x _
    have hfib : majorPhaseSum X H W g ((a : ℝ) / (q : ℝ)) h x =
        ∑ b ∈ Finset.range q, sliceFn b x := by
      unfold majorPhaseSum sliceFn
      symm
      exact Finset.sum_fiberwise_of_maps_to
        (fun n _ => Finset.mem_range.mpr (Nat.mod_lt n (by omega))) _
    rw [hfib]
    exact norm_sum_le _ _
  have hint_major :
      IntervalIntegrable (fun x => ‖majorPhaseSum X H W g ((a : ℝ) / (q : ℝ)) h x‖)
        volume 0 (X - H) := by
    refine intervalIntegrable_of_measurable_bound hXH_nn
      (measurable_majorPhaseSum X H W g ((a : ℝ) / (q : ℝ)) h).norm (C := h + 2) fun x hx => ?_
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    unfold majorPhaseSum
    calc ‖∑ n ∈ Finset.Icc (Nat.ceil x) ⌊x + h⌋₊,
            if majorS X H W n then g n * stdExp ((n : ℝ) * ((a : ℝ) / (q : ℝ))) else 0‖
        ≤ ∑ n ∈ Finset.Icc (Nat.ceil x) ⌊x + h⌋₊,
            ‖if majorS X H W n then g n * stdExp ((n : ℝ) * ((a : ℝ) / (q : ℝ))) else 0‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.Icc (Nat.ceil x) ⌊x + h⌋₊, (1 : ℝ) := by
          refine Finset.sum_le_sum fun n _ => ?_
          split_ifs with hS_n
          · rw [norm_mul, ErdosDiscrepancy.Impl.LogAveragedElliott.CircleMethod.norm_stdExp, mul_one]
            exact hg_norm n hS_n.1
          · simp
      _ = ((Finset.Icc (Nat.ceil x) ⌊x + h⌋₊).card : ℝ) := by simp
      _ ≤ h + 2 := by
          rw [Nat.card_Icc]
          by_cases hle : Nat.ceil x ≤ ⌊x + h⌋₊ + 1
          · rw [Nat.cast_sub hle]
            push_cast
            have h1 : (⌊x + h⌋₊ : ℝ) ≤ x + h := Nat.floor_le (by linarith [hx.1])
            have h2 : x ≤ (Nat.ceil x : ℝ) := Nat.le_ceil x
            linarith
          · have hzero : ⌊x + h⌋₊ + 1 - Nat.ceil x = 0 := Nat.sub_eq_zero_of_le (by omega)
            rw [hzero]; push_cast; linarith
  have hint_slice : ∀ b ∈ Finset.range q,
      IntervalIntegrable (fun x => ‖sliceFn b x‖) volume 0 (X - H) := by
    intro b _
    refine intervalIntegrable_of_measurable_bound hXH_nn
      (measurable_majorPhaseSum_filter X H W g ((a : ℝ) / (q : ℝ)) h q b).norm
      (C := h + 2) fun x hx => ?_
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    dsimp only [sliceFn]
    calc ‖∑ n ∈ (Finset.Icc (Nat.ceil x) ⌊x + h⌋₊).filter (fun n => n % q = b),
            if majorS X H W n then g n * stdExp ((n : ℝ) * ((a : ℝ) / (q : ℝ))) else 0‖
        ≤ ∑ n ∈ (Finset.Icc (Nat.ceil x) ⌊x + h⌋₊).filter (fun n => n % q = b),
            ‖if majorS X H W n then g n * stdExp ((n : ℝ) * ((a : ℝ) / (q : ℝ))) else 0‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.Icc (Nat.ceil x) ⌊x + h⌋₊, (1 : ℝ) := by
          refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => norm_nonneg _)).trans ?_
          refine Finset.sum_le_sum fun n _ => ?_
          split_ifs with hS_n
          · rw [norm_mul, ErdosDiscrepancy.Impl.LogAveragedElliott.CircleMethod.norm_stdExp, mul_one]
            exact hg_norm n hS_n.1
          · simp
      _ = ((Finset.Icc (Nat.ceil x) ⌊x + h⌋₊).card : ℝ) := by simp
      _ ≤ h + 2 := by
          rw [Nat.card_Icc]
          by_cases hle : Nat.ceil x ≤ ⌊x + h⌋₊ + 1
          · rw [Nat.cast_sub hle]
            push_cast
            have h1 : (⌊x + h⌋₊ : ℝ) ≤ x + h := Nat.floor_le (by linarith [hx.1])
            have h2 : x ≤ (Nat.ceil x : ℝ) := Nat.le_ceil x
            linarith
          · have hzero : ⌊x + h⌋₊ + 1 - Nat.ceil x = 0 := Nat.sub_eq_zero_of_le (by omega)
            rw [hzero]; push_cast; linarith
  have hsum_int :
      (∫ x in (0 : ℝ)..(X - H), ‖majorPhaseSum X H W g ((a : ℝ) / (q : ℝ)) h x‖) ≤
        ∑ b ∈ Finset.range q, ∫ x in (0 : ℝ)..(X - H), ‖sliceFn b x‖ := by
    have hint_sum : IntervalIntegrable (fun x => ∑ b ∈ Finset.range q, ‖sliceFn b x‖)
        volume 0 (X - H) := by
      have h := IntervalIntegrable.sum (Finset.range q) hint_slice
      have heq : (∑ b ∈ Finset.range q, fun x => ‖sliceFn b x‖) =
          (fun x => ∑ b ∈ Finset.range q, ‖sliceFn b x‖) := by
        ext x; simp [Finset.sum_apply]
      rwa [heq] at h
    calc (∫ x in (0 : ℝ)..(X - H), ‖majorPhaseSum X H W g ((a : ℝ) / (q : ℝ)) h x‖)
        ≤ ∫ x in (0 : ℝ)..(X - H), ∑ b ∈ Finset.range q, ‖sliceFn b x‖ :=
          intervalIntegral.integral_mono_on hXH_nn hint_major hint_sum hpt_split
      _ = ∑ b ∈ Finset.range q, ∫ x in (0 : ℝ)..(X - H), ‖sliceFn b x‖ :=
          intervalIntegral.integral_finset_sum hint_slice
  have hslice_bound : ∀ b ∈ Finset.range q,
      (∫ x in (0 : ℝ)..(X - H), ‖sliceFn b x‖) ≤
        (Real.sqrt C₀ + 2) * h * X / Real.rpow W (5 / 4 : ℝ) := by
    intro b hb
    have hbq : b < q := Finset.mem_range.mp hb
    set d₀ := Nat.gcd b q
    set q₀ := q / d₀
    have hd₀_pos : 0 < d₀ := Nat.gcd_pos_of_pos_right b (by omega)
    have hd₀_pos_r : (0 : ℝ) < (d₀ : ℝ) := by exact_mod_cast hd₀_pos
    have hd₀_le_q : d₀ ≤ q := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right b q)
    have hd₀_le_W : (d₀ : ℝ) ≤ W := le_trans (by exact_mod_cast hd₀_le_q) hqW
    have hq₀_pos : 0 < q₀ := Nat.div_pos hd₀_le_q hd₀_pos
    haveI : NeZero q₀ := ⟨Nat.ne_of_gt hq₀_pos⟩
    have hq₀_le_q : q₀ ≤ q := Nat.div_le_self q d₀
    have hU_nn : 0 ≤ (X - H) / (d₀ : ℝ) := by positivity
    have hh'_nn : 0 ≤ h / (d₀ : ℝ) := by positivity
    have hint_comp : ∀ χ : DirichletCharacter ℂ q₀,
        IntervalIntegrable
          (fun x => ‖shortSum
            (fun m : ℕ => if 1 ≤ m ∧
              HasTypicalFactors
                (mrtP (majorP1 W) (majorQ1 H W))
                (mrtQ (majorP1 W) (majorQ1 H W))
                (majorJ X H W) m
              then g m * χ (m : ZMod q₀) else 0)
            (h / (d₀ : ℝ)) (x / (d₀ : ℝ))‖)
          volume 0 (X - H) := by
      intro χ
      have hfn : ∀ m, 1 ≤ m →
          ‖if 1 ≤ m ∧ HasTypicalFactors
              (mrtP (majorP1 W) (majorQ1 H W))
              (mrtQ (majorP1 W) (majorQ1 H W))
              (majorJ X H W) m
            then g m * χ (m : ZMod q₀) else 0‖ ≤ 1 := by
        intro m hm
        split_ifs
        · exact norm_mul_dirichletChar_le_one g q₀ χ hg_norm m hm
        · simp
      refine intervalIntegrable_of_measurable_bound hXH_nn
        (((measurable_shortSum _ (h / (d₀ : ℝ))).comp (measurable_id.div_const (d₀ : ℝ))).norm)
        (C := h / (d₀ : ℝ) + 1) fun x hx => ?_
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact norm_shortSum_le_card_of_norm_le_one _ hfn (h / (d₀ : ℝ)) (x / (d₀ : ℝ))
        (div_nonneg hx.1.le hd₀_pos_r.le) hh'_nn
    have hnull : volume (Set.range (fun m : ℕ => (d₀ : ℝ) * (m : ℝ))) = 0 :=
      Set.Countable.measure_zero (Set.countable_range _) volume
    have hae : ∀ᵐ x ∂volume, x ∈ Set.Icc (0 : ℝ) (X - H) →
        ‖sliceFn b x‖ ≤
          ((Nat.totient q₀ : ℝ))⁻¹ *
            ∑ χ : DirichletCharacter ℂ q₀,
              ‖shortSum
                (fun m : ℕ => if 1 ≤ m ∧
                  HasTypicalFactors
                    (mrtP (majorP1 W) (majorQ1 H W))
                    (mrtQ (majorP1 W) (majorQ1 H W))
                    (majorJ X H W) m
                  then g m * χ (m : ZMod q₀) else 0)
                (h / (d₀ : ℝ)) (x / (d₀ : ℝ))‖ := by
      have hmem : ∀ᵐ x ∂volume, x ∉ Set.range (fun m : ℕ => (d₀ : ℝ) * (m : ℝ)) := by
        rw [ae_iff]; simpa using hnull
      filter_upwards [hmem] with x hx_not hx_Icc
      have hx_ne : ∀ m : ℕ, x ≠ (d₀ : ℝ) * (m : ℝ) := fun m heq => hx_not ⟨m, heq.symm⟩
      exact residue_slice_pointwise_bound hScales hg_mul hg_norm hq1 hqW hbq rfl rfl
        hh_pos hh_hi hx_Icc.1 hx_Icc.2 hx_ne
    have hInt_slice_le :
        (∫ x in (0 : ℝ)..(X - H), ‖sliceFn b x‖) ≤
          ((Nat.totient q₀ : ℝ))⁻¹ *
            ∑ χ : DirichletCharacter ℂ q₀,
              (d₀ : ℝ) * ∫ y in (0 : ℝ)..((X - H) / (d₀ : ℝ)),
                ‖shortSum
                  (fun m : ℕ => if 1 ≤ m ∧
                    HasTypicalFactors
                      (mrtP (majorP1 W) (majorQ1 H W))
                      (mrtQ (majorP1 W) (majorQ1 H W))
                      (majorJ X H W) m
                    then g m * χ (m : ZMod q₀) else 0)
                  (h / (d₀ : ℝ)) y‖ := by
      have hint_rhs : IntervalIntegrable
          (fun x => ((Nat.totient q₀ : ℝ))⁻¹ *
            ∑ χ : DirichletCharacter ℂ q₀,
              ‖shortSum
                (fun m : ℕ => if 1 ≤ m ∧
                  HasTypicalFactors
                    (mrtP (majorP1 W) (majorQ1 H W))
                    (mrtQ (majorP1 W) (majorQ1 H W))
                    (majorJ X H W) m
                  then g m * χ (m : ZMod q₀) else 0)
                (h / (d₀ : ℝ)) (x / (d₀ : ℝ))‖)
          volume 0 (X - H) := by
        have hs := IntervalIntegrable.sum Finset.univ (fun χ _ => hint_comp χ)
        have hs' : IntervalIntegrable
            (fun x => ∑ χ : DirichletCharacter ℂ q₀,
              ‖shortSum
                (fun m : ℕ => if 1 ≤ m ∧
                  HasTypicalFactors
                    (mrtP (majorP1 W) (majorQ1 H W))
                    (mrtQ (majorP1 W) (majorQ1 H W))
                    (majorJ X H W) m
                  then g m * χ (m : ZMod q₀) else 0)
                (h / (d₀ : ℝ)) (x / (d₀ : ℝ))‖)
            volume 0 (X - H) := by
          have heq : (∑ χ : DirichletCharacter ℂ q₀,
              fun x => ‖shortSum
                (fun m : ℕ => if 1 ≤ m ∧
                  HasTypicalFactors
                    (mrtP (majorP1 W) (majorQ1 H W))
                    (mrtQ (majorP1 W) (majorQ1 H W))
                    (majorJ X H W) m
                  then g m * χ (m : ZMod q₀) else 0)
                (h / (d₀ : ℝ)) (x / (d₀ : ℝ))‖) =
              (fun x => ∑ χ : DirichletCharacter ℂ q₀,
                ‖shortSum
                  (fun m : ℕ => if 1 ≤ m ∧
                    HasTypicalFactors
                      (mrtP (majorP1 W) (majorQ1 H W))
                      (mrtQ (majorP1 W) (majorQ1 H W))
                      (majorJ X H W) m
                    then g m * χ (m : ZMod q₀) else 0)
                  (h / (d₀ : ℝ)) (x / (d₀ : ℝ))‖) := by
            ext x; simp [Finset.sum_apply]
          rwa [heq] at hs
        exact hs'.const_mul _
      have hmono := intervalIntegral.integral_mono_ae_restrict hXH_nn
        (hint_slice b hb) hint_rhs (by
          filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Icc] with x hx1 hx2
          exact hx1 hx2)
      rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_finset_sum (fun χ _ => hint_comp χ)] at hmono
      refine hmono.trans_eq ?_
      congr 1
      refine Finset.sum_congr rfl fun χ _ => ?_
      have hcv := intervalIntegral.integral_comp_div
        (f := fun y => ‖shortSum
          (fun m : ℕ => if 1 ≤ m ∧
            HasTypicalFactors
              (mrtP (majorP1 W) (majorQ1 H W))
              (mrtQ (majorP1 W) (majorQ1 H W))
              (majorJ X H W) m
            then g m * χ (m : ZMod q₀) else 0)
          (h / (d₀ : ℝ)) y‖) (a := (0 : ℝ)) (b := X - H) hd₀_pos_r.ne'
      rw [zero_div] at hcv
      simpa [smul_eq_mul] using hcv
    have hphi_pos : 0 < Nat.totient q₀ := Nat.totient_pos.mpr hq₀_pos
    have hphi_ne : (Nat.totient q₀ : ℝ) ≠ 0 := by exact_mod_cast hphi_pos.ne'
    calc (∫ x in (0 : ℝ)..(X - H), ‖sliceFn b x‖)
        ≤ ((Nat.totient q₀ : ℝ))⁻¹ *
            ∑ χ : DirichletCharacter ℂ q₀,
              (d₀ : ℝ) * ∫ y in (0 : ℝ)..((X - H) / (d₀ : ℝ)),
                ‖shortSum
                  (fun m : ℕ => if 1 ≤ m ∧
                    HasTypicalFactors
                      (mrtP (majorP1 W) (majorQ1 H W))
                      (mrtQ (majorP1 W) (majorQ1 H W))
                      (majorJ X H W) m
                    then g m * χ (m : ZMod q₀) else 0)
                  (h / (d₀ : ℝ)) y‖ := hInt_slice_le
      _ ≤ ((Nat.totient q₀ : ℝ))⁻¹ *
            ∑ _χ : DirichletCharacter ℂ q₀,
              (Real.sqrt C₀ + 2) * h * X / Real.rpow W (5 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun χ _ =>
              dyadic_character_integral_bound hC₀_pos hScales hHX hg_norm χ hd₀_pos hd₀_le_W
                hh_lo hh_hi (fun X' h' h1 h2 h3 h4 h5 =>
                  hDyadic X H W hScales hHX g hg_mul hg_norm hg_np q q₀ χ
                    hq1 hqW hq₀_le_q X' h' h1 h2 h3 h4 h5))
            (by positivity)
      _ = ((Nat.totient q₀ : ℝ))⁻¹ *
            ((Fintype.card (DirichletCharacter ℂ q₀) : ℝ) *
              ((Real.sqrt C₀ + 2) * h * X / Real.rpow W (5 / 4 : ℝ))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = ((Nat.totient q₀ : ℝ))⁻¹ *
            ((Nat.totient q₀ : ℝ) *
              ((Real.sqrt C₀ + 2) * h * X / Real.rpow W (5 / 4 : ℝ))) := by
          rw [Selberg.BVAssembly.card_dirichletChar q₀]
      _ = (Real.sqrt C₀ + 2) * h * X / Real.rpow W (5 / 4 : ℝ) := by
          field_simp [hphi_ne]
  calc (∫ x in (0 : ℝ)..(X - H), ‖majorPhaseSum X H W g ((a : ℝ) / (q : ℝ)) h x‖)
      ≤ ∑ b ∈ Finset.range q, ∫ x in (0 : ℝ)..(X - H), ‖sliceFn b x‖ := hsum_int
    _ ≤ ∑ _b ∈ Finset.range q, (Real.sqrt C₀ + 2) * h * X / Real.rpow W (5 / 4 : ℝ) :=
        Finset.sum_le_sum hslice_bound
    _ = (q : ℝ) * ((Real.sqrt C₀ + 2) * h * X / Real.rpow W (5 / 4 : ℝ)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = (Real.sqrt C₀ + 2) * (q : ℝ) * h * X / Real.rpow W (5 / 4 : ℝ) := by ring

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MajorArc.MajorArcReduction
