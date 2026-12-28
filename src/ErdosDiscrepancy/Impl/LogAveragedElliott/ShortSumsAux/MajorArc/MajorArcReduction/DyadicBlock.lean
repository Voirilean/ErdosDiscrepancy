import Mathlib
import ErdosDiscrepancy.Specs.MajorArcAux
import ErdosDiscrepancy.Specs.MajorArcReductionSpec
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.ParsevalAux.Core
import SelbergSieve.Impl.GreenTao.ChenCount.TripleAmbient.Mertens

/-!
# Dyadic block mean-square bound from MRT Theorem A.2 (`M02D8C1`)

This module proves `dyadic_block_mean_square_from_thmA2 : ThmA2Statement →
DyadicBlockMeanSquareStatement`, corresponding to the application of Theorem A.2
on a single dyadic block `[X', 2 X']` in Matomäki–Radziwiłł–Tao (`arXiv:1503.05121v3`,
§4, equations (4.1)–(4.2), and Appendix A, Theorem A.2, p. 21).
-/

noncomputable section

open scoped BigOperators Classical
open MeasureTheory
open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.Defs
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.ParsevalAux
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MajorArc

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MajorArc.MajorArcReduction

/-! ### 1. Trivial mean-square bound for small `W` -/

private lemma norm_shortAvg_le_two {a : ℕ → ℂ} (ha : ∀ n : ℕ, ‖a n‖ ≤ 1)
    {h' y : ℝ} (hh' : 1 ≤ h') (hy : 0 ≤ y) :
    ‖shortAvg a h' y‖ ≤ 2 := by
  have hh'_pos : 0 < h' := by linarith
  have hsum_le : ‖shortSum a h' y‖ ≤ ((⌊y + h'⌋₊ - ⌊y⌋₊ : ℕ) : ℝ) := by
    unfold shortSum
    calc
      ‖∑ n ∈ Finset.Ioc ⌊y⌋₊ ⌊y + h'⌋₊, a n‖
          ≤ ∑ n ∈ Finset.Ioc ⌊y⌋₊ ⌊y + h'⌋₊, ‖a n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.Ioc ⌊y⌋₊ ⌊y + h'⌋₊, (1 : ℝ) :=
            Finset.sum_le_sum fun n _ => ha n
      _ = ((Finset.Ioc ⌊y⌋₊ ⌊y + h'⌋₊).card : ℝ) := by simp
      _ = ((⌊y + h'⌋₊ - ⌊y⌋₊ : ℕ) : ℝ) := by rw [Nat.card_Ioc]
  have hfloor_mono : ⌊y⌋₊ ≤ ⌊y + h'⌋₊ := Nat.floor_mono (by linarith)
  have hcard_le : ((⌊y + h'⌋₊ - ⌊y⌋₊ : ℕ) : ℝ) ≤ 2 * h' := by
    rw [Nat.cast_sub hfloor_mono]
    have h1 : (⌊y + h'⌋₊ : ℝ) ≤ y + h' := Nat.floor_le (by linarith)
    have h2 : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
    linarith
  have hsum_le' : ‖shortSum a h' y‖ ≤ 2 * h' := hsum_le.trans hcard_le
  unfold shortAvg
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hh'_pos.le]
  calc
    h'⁻¹ * ‖shortSum a h' y‖ ≤ h'⁻¹ * (2 * h') :=
      mul_le_mul_of_nonneg_left hsum_le' (inv_nonneg.mpr hh'_pos.le)
    _ = 2 := by field_simp [hh'_pos.ne']

private lemma measurable_norm_shortAvg_sq (a : ℕ → ℂ) (h' : ℝ) :
    Measurable fun y : ℝ => ‖shortAvg a h' y‖ ^ 2 := by
  have hmeas : Measurable fun y : ℝ => shortAvg a h' y := by
    unfold shortAvg shortSum
    exact ((measurable_of_countable (fun p : ℕ × ℕ => ∑ n ∈ Finset.Ioc p.1 p.2, a n)).comp
      (Nat.measurable_floor.prod_mk
        (Nat.measurable_floor.comp (measurable_id.add_const h')))).const_mul _
  exact hmeas.norm.pow_const 2

private lemma trivial_shortAvg_mean_square_le_four {a : ℕ → ℂ} (ha : ∀ n : ℕ, ‖a n‖ ≤ 1)
    {X' h' : ℝ} (hX' : 0 < X') (hh' : 1 ≤ h') :
    (1 / X') * (∫ y in X'..(2 * X'), ‖shortAvg a h' y‖ ^ 2) ≤ 4 := by
  have h2X' : X' ≤ 2 * X' := by linarith
  have hpt : ∀ y ∈ Set.Icc X' (2 * X'), ‖shortAvg a h' y‖ ^ 2 ≤ 4 := by
    intro y hy
    have h2 := norm_shortAvg_le_two ha hh' (le_trans hX'.le hy.1)
    have h0 : 0 ≤ ‖shortAvg a h' y‖ := norm_nonneg _
    nlinarith
  have hint : IntervalIntegrable (fun y : ℝ => ‖shortAvg a h' y‖ ^ 2) volume X' (2 * X') := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h2X']
    have hconst : IntegrableOn (fun _ : ℝ => (4 : ℝ)) (Set.Ioc X' (2 * X')) volume :=
      integrableOn_const.mpr (Or.inr measure_Ioc_lt_top)
    refine hconst.mono' (measurable_norm_shortAvg_sq a h').aestronglyMeasurable ?_
    refine (ae_restrict_mem measurableSet_Ioc).mono fun y hy => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt y ⟨hy.1.le, hy.2⟩
  have hmono :
      (∫ y in X'..(2 * X'), ‖shortAvg a h' y‖ ^ 2) ≤ ∫ _y in X'..(2 * X'), (4 : ℝ) :=
    intervalIntegral.integral_mono_on h2X' hint intervalIntegrable_const hpt
  have hconst_int : (∫ _y in X'..(2 * X'), (4 : ℝ)) = 4 * X' := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hconst_int] at hmono
  calc
    (1 / X') * (∫ y in X'..(2 * X'), ‖shortAvg a h' y‖ ^ 2)
        ≤ (1 / X') * (4 * X') :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = 4 := by field_simp [hX'.ne']

/-! ### 2. Elementary scale inequalities from `MajorArcScales` -/

private lemma one_lt_log_of_ten_le {t : ℝ} (ht : 10 ≤ t) : 1 < Real.log t := by
  have he : Real.exp 1 < 10 := by
    have := Real.exp_one_lt_d9
    linarith
  exact (Real.lt_log_iff_exp_lt (by linarith)).2 (lt_of_lt_of_le he ht)

private lemma W_pow_250_le_H {X H W : ℝ} (hS : MajorArcScales X H W) :
    W ^ (250 : ℕ) ≤ H := by
  rcases hS with ⟨_, hH10, hW10, _, hWH, _⟩
  have hHpos : 0 < H := by linarith
  have hWpos : 0 ≤ W := by linarith
  calc
    W ^ (250 : ℕ) ≤ (Real.rpow H (1 / 250 : ℝ)) ^ (250 : ℕ) :=
      pow_le_pow_left₀ hWpos hWH 250
    _ = Real.rpow (Real.rpow H (1 / 250 : ℝ)) ((250 : ℕ) : ℝ) :=
      (Real.rpow_natCast _ 250).symm
    _ = Real.rpow H ((1 / 250 : ℝ) * ((250 : ℕ) : ℝ)) :=
      (Real.rpow_mul hHpos.le _ _).symm
    _ = H := by norm_num

private lemma W_pow_125_le_logX {X H W : ℝ} (hS : MajorArcScales X H W) :
    W ^ (125 : ℕ) ≤ Real.log X := by
  rcases hS with ⟨hX10, _, hW10, _, _, hWX⟩
  have hlogX_pos : 0 < Real.log X := lt_trans zero_lt_one (one_lt_log_of_ten_le hX10)
  have hWpos : 0 ≤ W := by linarith
  calc
    W ^ (125 : ℕ) ≤ (Real.rpow (Real.log X) (1 / 125 : ℝ)) ^ (125 : ℕ) :=
      pow_le_pow_left₀ hWpos hWX 125
    _ = Real.rpow (Real.rpow (Real.log X) (1 / 125 : ℝ)) ((125 : ℕ) : ℝ) :=
      (Real.rpow_natCast _ 125).symm
    _ = Real.rpow (Real.log X) ((1 / 125 : ℝ) * ((125 : ℕ) : ℝ)) :=
      (Real.rpow_mul hlogX_pos.le _ _).symm
    _ = Real.log X := by norm_num

private lemma logH_le_W {X H W : ℝ} (hS : MajorArcScales X H W) :
    Real.log H ≤ W := by
  have h1 : 1 ≤ Real.log H := (one_lt_log_of_ten_le hS.2.1).le
  have hpow : Real.log H ≤ (Real.log H) ^ (5 : ℕ) :=
    le_self_pow₀ h1 (by decide)
  exact hpow.trans hS.2.2.2.1

private lemma majorP1_lt_majorQ1 {X H W : ℝ} (hS : MajorArcScales X H W) :
    majorP1 W < majorQ1 H W := by
  have hW10 : 10 ≤ W := hS.2.2.1
  have hW1 : 1 < W := by linarith
  have hW3 : 0 < W ^ (3 : ℕ) := by positivity
  unfold majorP1 majorQ1
  rw [lt_div_iff₀ hW3]
  have hpow : W ^ (200 : ℕ) * W ^ (3 : ℕ) = W ^ (203 : ℕ) := by rw [← pow_add]
  rw [hpow]
  exact lt_of_lt_of_le (pow_lt_pow_right₀ hW1 (by decide : 203 < 250)) (W_pow_250_le_H hS)

private lemma one_lt_majorQ1 {X H W : ℝ} (hS : MajorArcScales X H W) :
    1 < majorQ1 H W := by
  have hW1 : 1 < W := by linarith [hS.2.2.1]
  have h1P : (1 : ℝ) < majorP1 W := by
    unfold majorP1
    exact one_lt_pow₀ hW1 (by decide)
  exact lt_trans h1P (majorP1_lt_majorQ1 hS)

private lemma majorQ1_le_H {X H W : ℝ} (hS : MajorArcScales X H W) :
    majorQ1 H W ≤ H := by
  have hHpos : 0 ≤ H := by linarith [hS.2.1]
  have hW3 : (1 : ℝ) ≤ W ^ (3 : ℕ) := one_le_pow₀ (by linarith [hS.2.2.1])
  unfold majorQ1
  exact div_le_self hHpos hW3

private lemma log_majorQ1_pow_800_le_majorP1 {X H W : ℝ} (hS : MajorArcScales X H W) :
    (Real.log (majorQ1 H W)) ^ (40 / (1 / 20 : ℝ)) ≤ majorP1 W := by
  have hQ1_gt1 : 1 < majorQ1 H W := one_lt_majorQ1 hS
  have hQ1_pos : 0 < majorQ1 H W := by linarith
  have hlogQ1_nonneg : 0 ≤ Real.log (majorQ1 H W) := (Real.log_pos hQ1_gt1).le
  have hlogQ1_le_logH : Real.log (majorQ1 H W) ≤ Real.log H :=
    Real.log_le_log hQ1_pos (majorQ1_le_H hS)
  have hexp : (40 / (1 / 20 : ℝ)) = ((800 : ℕ) : ℝ) := by norm_num
  rw [hexp, Real.rpow_natCast]
  have hW1 : 1 ≤ W := by linarith [hS.2.2.1]
  have hlogH5_nonneg : 0 ≤ (Real.log H) ^ (5 : ℕ) :=
    pow_nonneg (le_trans hlogQ1_nonneg hlogQ1_le_logH) 5
  calc
    (Real.log (majorQ1 H W)) ^ (800 : ℕ)
        ≤ (Real.log H) ^ (800 : ℕ) := pow_le_pow_left₀ hlogQ1_nonneg hlogQ1_le_logH 800
    _ = ((Real.log H) ^ (5 : ℕ)) ^ (160 : ℕ) := by rw [← pow_mul]
    _ ≤ W ^ (160 : ℕ) := pow_le_pow_left₀ hlogH5_nonneg hS.2.2.2.1 160
    _ ≤ W ^ (200 : ℕ) := pow_le_pow_right₀ hW1 (by decide)

private lemma W_le_log_sqrtX {X H W : ℝ} (hS : MajorArcScales X H W) :
    W ≤ Real.log (Real.sqrt X) := by
  have hXpos : 0 ≤ X := by linarith [hS.1]
  have hW10 : 10 ≤ W := hS.2.2.1
  have hW125 : W ^ (125 : ℕ) ≤ Real.log X := W_pow_125_le_logX hS
  have h2W : 2 * W ≤ W ^ (125 : ℕ) := by
    have h124 : (2 : ℝ) ≤ W ^ (124 : ℕ) := by
      calc
        (2 : ℝ) ≤ 10 := by norm_num
        _ ≤ W := hW10
        _ ≤ W ^ (124 : ℕ) := le_self_pow₀ (by linarith) (by decide)
    have hmul : 2 * W ≤ W ^ (124 : ℕ) * W :=
      mul_le_mul_of_nonneg_right h124 (by linarith)
    simpa [pow_succ] using hmul
  rw [Real.log_sqrt hXpos]
  linarith

private lemma W_le_sqrtX {X H W : ℝ} (hS : MajorArcScales X H W) :
    W ≤ Real.sqrt X := by
  have hXpos : 0 < X := by linarith [hS.1]
  have hsqrt_pos : 0 < Real.sqrt X := Real.sqrt_pos.mpr hXpos
  have h1 : W + 1 ≤ Real.exp W := Real.add_one_le_exp W
  have h2 : Real.exp W ≤ Real.exp (Real.log (Real.sqrt X)) :=
    Real.exp_le_exp.mpr (W_le_log_sqrtX hS)
  rw [Real.exp_log hsqrt_pos] at h2
  linarith

private lemma majorQ1_le_exp_sqrt_log_sqrtX {X H W : ℝ} (hS : MajorArcScales X H W) :
    majorQ1 H W ≤ Real.exp (Real.sqrt (Real.log (Real.sqrt X))) := by
  have hXpos : 0 ≤ X := by linarith [hS.1]
  have hW10 : 10 ≤ W := hS.2.2.1
  have hQ1_pos : 0 < majorQ1 H W := lt_trans zero_lt_one (one_lt_majorQ1 hS)
  have hlogH_pos : 0 ≤ Real.log H := (lt_trans zero_lt_one (one_lt_log_of_ten_le hS.2.1)).le
  have hlogH_le_W : Real.log H ≤ W := logH_le_W hS
  have h2W2 : 2 * W ^ (2 : ℕ) ≤ W ^ (125 : ℕ) := by
    have h123 : (2 : ℝ) ≤ W ^ (123 : ℕ) := by
      calc
        (2 : ℝ) ≤ 10 := by norm_num
        _ ≤ W := hW10
        _ ≤ W ^ (123 : ℕ) := le_self_pow₀ (by linarith) (by decide)
    have hmul : 2 * W ^ (2 : ℕ) ≤ W ^ (123 : ℕ) * W ^ (2 : ℕ) :=
      mul_le_mul_of_nonneg_right h123 (by positivity)
    simpa [← pow_add] using hmul
  have hsq_le : (Real.log H) ^ (2 : ℕ) ≤ Real.log (Real.sqrt X) := by
    rw [Real.log_sqrt hXpos]
    have h1 : (Real.log H) ^ (2 : ℕ) ≤ W ^ (2 : ℕ) := pow_le_pow_left₀ hlogH_pos hlogH_le_W 2
    have h2 : W ^ (125 : ℕ) ≤ Real.log X := W_pow_125_le_logX hS
    linarith
  have hlogQ1_le : Real.log (majorQ1 H W) ≤ Real.sqrt (Real.log (Real.sqrt X)) := by
    calc
      Real.log (majorQ1 H W) ≤ Real.log H := Real.log_le_log hQ1_pos (majorQ1_le_H hS)
      _ = Real.sqrt ((Real.log H) ^ (2 : ℕ)) := (Real.sqrt_sq hlogH_pos).symm
      _ ≤ Real.sqrt (Real.log (Real.sqrt X)) := Real.sqrt_le_sqrt hsq_le
  calc
    majorQ1 H W = Real.exp (Real.log (majorQ1 H W)) := (Real.exp_log hQ1_pos).symm
    _ ≤ Real.exp (Real.sqrt (Real.log (Real.sqrt X))) := Real.exp_le_exp.mpr hlogQ1_le

/-! ### 3. Transferring non-pretentiousness from `X` down to block scale `X'` -/

private lemma norm_cpow_neg_mul_I_eq_one {p : ℕ} (hp : p.Prime) (u : ℝ) :
    ‖(p : ℂ) ^ (-(u : ℂ) * Complex.I)‖ = 1 := by
  have hpPos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hpNe : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [Complex.cpow_def_of_ne_zero hpNe, ← Complex.ofReal_natCast,
    ← Complex.ofReal_log hpPos.le, Complex.norm_eq_abs, Complex.abs_exp]
  have hre0 : ∀ r : ℝ, ((r : ℂ) * (-(u : ℂ) * Complex.I)).re = 0 := fun r => by
    simp [Complex.mul_re]
  rw [hre0, Real.exp_zero]

private lemma pretentiousDist_sub_le_two_mul_prime_recip
    {g : ℕ → ℂ} (hg_norm : ∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ 1)
    {q₀ : ℕ} [NeZero q₀] (χ : DirichletCharacter ℂ q₀) (u X' X : ℝ)
    (hX'2 : 2 ≤ X') (hX'X : X' ≤ X) :
    pretentiousDist g χ u X - pretentiousDist g χ u X' ≤
      2 * ∑ p ∈ (Finset.Ioc ⌊X'⌋₊ ⌊X⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
  have h2_le : 2 ≤ ⌊X'⌋₊ := Nat.le_floor (by exact_mod_cast hX'2)
  have hfl_le : ⌊X'⌋₊ ≤ ⌊X⌋₊ := Nat.floor_mono hX'X
  have hunion :
      (Finset.Icc 2 ⌊X⌋₊).filter Nat.Prime =
        (Finset.Icc 2 ⌊X'⌋₊).filter Nat.Prime ∪ (Finset.Ioc ⌊X'⌋₊ ⌊X⌋₊).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      by_cases hle : p ≤ ⌊X'⌋₊
      · exact Or.inl ⟨⟨h1, hle⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
    · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
      · exact ⟨⟨h1, le_trans h2 hfl_le⟩, hp⟩
      · exact ⟨⟨by omega, h2⟩, hp⟩
  have hdisj :
      Disjoint ((Finset.Icc 2 ⌊X'⌋₊).filter Nat.Prime)
        ((Finset.Ioc ⌊X'⌋₊ ⌊X⌋₊).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_filter, Finset.mem_Icc] at hp1
    rw [Finset.mem_filter, Finset.mem_Ioc] at hp2
    omega
  have hdiff :
      pretentiousDist g χ u X - pretentiousDist g χ u X' =
        ∑ p ∈ (Finset.Ioc ⌊X'⌋₊ ⌊X⌋₊).filter Nat.Prime,
          (1 - (g p * starRingEnd ℂ (χ (p : ZMod q₀)) *
            (p : ℂ) ^ (-(u : ℂ) * Complex.I)).re) / (p : ℝ) := by
    unfold pretentiousDist
    rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]
  rw [hdiff, Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  have hpPrime : p.Prime := (Finset.mem_filter.mp hp).2
  have hpPos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpPrime.pos
  have hnorm_prod :
      ‖g p * starRingEnd ℂ (χ (p : ZMod q₀)) * (p : ℂ) ^ (-(u : ℂ) * Complex.I)‖ ≤ 1 := by
    rw [norm_mul, norm_mul, starRingEnd_apply, norm_star, norm_cpow_neg_mul_I_eq_one hpPrime u,
      mul_one]
    have h1 := hg_norm p hpPrime.one_le
    have h2 := dirichletChar_norm_le_one χ (p : ZMod q₀)
    have h0 : 0 ≤ ‖χ (p : ZMod q₀)‖ := norm_nonneg _
    nlinarith
  have hre_ge :
      -(1 : ℝ) ≤ (g p * starRingEnd ℂ (χ (p : ZMod q₀)) *
        (p : ℂ) ^ (-(u : ℂ) * Complex.I)).re := by
    have h1 : |(g p * starRingEnd ℂ (χ (p : ZMod q₀)) *
        (p : ℂ) ^ (-(u : ℂ) * Complex.I)).re| ≤
        ‖g p * starRingEnd ℂ (χ (p : ZMod q₀)) * (p : ℂ) ^ (-(u : ℂ) * Complex.I)‖ := by
      rw [Complex.norm_eq_abs]
      exact Complex.abs_re_le_abs _
    have h2 : |(g p * starRingEnd ℂ (χ (p : ZMod q₀)) *
        (p : ℂ) ^ (-(u : ℂ) * Complex.I)).re| ≤ 1 := h1.trans hnorm_prod
    exact (abs_le.mp h2).1
  have hnum : 1 - (g p * starRingEnd ℂ (χ (p : ZMod q₀)) *
      (p : ℂ) ^ (-(u : ℂ) * Complex.I)).re ≤ 2 := by linarith
  calc
    (1 - (g p * starRingEnd ℂ (χ (p : ZMod q₀)) *
        (p : ℂ) ^ (-(u : ℂ) * Complex.I)).re) / (p : ℝ)
        ≤ 2 / (p : ℝ) := div_le_div_of_nonneg_right hnum hpPos.le
    _ = 2 * (1 / (p : ℝ)) := by ring

private lemma primeDist_transfer_from_nonPretentious
    {C_M : ℝ} (hC_M : 0 < C_M)
    (hMertens : ∀ a b : ℝ, 2 ≤ a → a ≤ b →
      |∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) -
          Real.log (Real.log b / Real.log a)| ≤ C_M / Real.log a)
    {X H W X' : ℝ} (hS : MajorArcScales X H W)
    (hX'_lo : Real.sqrt X ≤ X') (hX'_hi : 2 * X' ≤ X)
    (hW_large : Real.exp (4 * (Real.log 2 + C_M)) ≤ W)
    {g : ℕ → ℂ} (hg_norm : ∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ 1)
    (hNP : MajorArcNonPretentious X W g)
    {q₀ : ℕ} [NeZero q₀] (hq₀W : (q₀ : ℝ) ≤ W) (χ : DirichletCharacter ℂ q₀) :
    ∀ u : ℝ, |u| ≤ 2 * X' →
      (5 / 2 : ℝ) * Real.log W ≤ primeDist (fun n => g n * χ (n : ZMod q₀)) u X' := by
  intro u hu
  have hWpos : 0 < W := by linarith [hS.2.2.1]
  have hXpos : 0 < X := by linarith [hS.1]
  have hsqrt_ge_W : W ≤ Real.sqrt X := W_le_sqrtX hS
  have hX'_ge2 : 2 ≤ X' := by linarith [hS.2.2.1]
  have hX'_le_X : X' ≤ X := by linarith
  have hlogX'_ge1 : 1 ≤ Real.log X' := by
    have h1 : W ≤ Real.log (Real.sqrt X) := W_le_log_sqrtX hS
    have h2 : Real.log (Real.sqrt X) ≤ Real.log X' :=
      Real.log_le_log (Real.sqrt_pos.mpr hXpos) hX'_lo
    linarith [hS.2.2.1]
  have hlogX'_pos : 0 < Real.log X' := by linarith
  have hNP_u : W ≤ Real.exp (pretentiousDist g χ⁻¹ u X / 3) :=
    hNP q₀ hq₀W χ⁻¹ u (hu.trans hX'_hi)
  have hdistX : 3 * Real.log W ≤ pretentiousDist g χ⁻¹ u X := by
    have hlog := Real.log_le_log hWpos hNP_u
    rw [Real.log_exp] at hlog
    linarith
  have hdiff := pretentiousDist_sub_le_two_mul_prime_recip hg_norm χ⁻¹ u X' X hX'_ge2 hX'_le_X
  have hMert := hMertens X' X hX'_ge2 hX'_le_X
  have hrecip_le :
      (∑ p ∈ (Finset.Ioc ⌊X'⌋₊ ⌊X⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
        Real.log (Real.log X / Real.log X') + C_M / Real.log X' := by
    have h1 := (abs_le.mp hMert).2
    linarith
  have hratio_le2 : Real.log X / Real.log X' ≤ 2 := by
    rw [div_le_iff₀ hlogX'_pos]
    have h1 : Real.log X / 2 = Real.log (Real.sqrt X) := (Real.log_sqrt hXpos.le).symm
    have h2 : Real.log (Real.sqrt X) ≤ Real.log X' :=
      Real.log_le_log (Real.sqrt_pos.mpr hXpos) hX'_lo
    linarith
  have hlog_ratio_le : Real.log (Real.log X / Real.log X') ≤ Real.log 2 := by
    have hlogX_pos : 0 < Real.log X := lt_trans zero_lt_one (one_lt_log_of_ten_le hS.1)
    exact Real.log_le_log (div_pos hlogX_pos hlogX'_pos) hratio_le2
  have hCM_div_le : C_M / Real.log X' ≤ C_M := div_le_self hC_M.le hlogX'_ge1
  have htail_le :
      pretentiousDist g χ⁻¹ u X - pretentiousDist g χ⁻¹ u X' ≤ 2 * (Real.log 2 + C_M) := by
    linarith
  have hlogW_large : 4 * (Real.log 2 + C_M) ≤ Real.log W := by
    have h1 := Real.log_le_log (Real.exp_pos _) hW_large
    rwa [Real.log_exp] at h1
  rw [← pretentiousDist_inv_eq_primeDist_mul g q₀ χ u X']
  linarith

/-! ### 4. Bounding the right-hand side of Theorem A.2 by `7 / W^{5/2}` -/

private lemma rhs_terms_bound {X H W X' h' : ℝ}
    (hS : MajorArcScales X H W) (hX'_lo : Real.sqrt X ≤ X')
    (hQ1_le_h' : majorQ1 H W ≤ h') (hh'1 : 1 ≤ h') :
    Real.exp (-((5 / 2 : ℝ) * Real.log W)) +
      (mrtQ (majorP1 W) (majorQ1 H W) 1 / h' + 1) *
        (Real.log (mrtQ (majorP1 W) (majorQ1 H W) 1) ^ ((1 : ℝ) / 3) /
            (mrtP (majorP1 W) (majorQ1 H W) 1) ^ ((1 : ℝ) / 6 - (1 / 20 : ℝ)) +
          Real.log X' ^ (-(1 / 50 : ℝ))) ≤
      7 / W ^ (5 / 2 : ℝ) := by
  rw [mrtQ_one, mrtP_one]
  have hW10 : 10 ≤ W := hS.2.2.1
  have hWpos : 0 < W := by linarith
  have hW1 : 1 ≤ W := by linarith
  have hXpos : 0 < X := by linarith [hS.1]
  have hW52_pos : 0 < W ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos hWpos _
  -- Term 1: `exp(-(5/2) log W) = 1 / W^{5/2}`.
  have hterm1 : Real.exp (-((5 / 2 : ℝ) * Real.log W)) = 1 / W ^ (5 / 2 : ℝ) := by
    rw [Real.rpow_def_of_pos hWpos, one_div, ← Real.exp_neg]
    congr 1
    ring
  -- Factor `Q₁ / h' + 1 ≤ 2`.
  have hQ1_pos : 0 < majorQ1 H W := lt_trans zero_lt_one (one_lt_majorQ1 hS)
  have hfactor_le2 : majorQ1 H W / h' + 1 ≤ 2 := by
    have h1 : majorQ1 H W / h' ≤ 1 := (div_le_one (by linarith)).2 hQ1_le_h'
    linarith
  -- Term 2: `(log Q₁)^{1/3} / P₁^{7/60} ≤ 1 / W^{5/2}`.
  have hlogQ1_pos : 0 < Real.log (majorQ1 H W) := Real.log_pos (one_lt_majorQ1 hS)
  have hlogQ1_le_W : Real.log (majorQ1 H W) ≤ W :=
    (Real.log_le_log hQ1_pos (majorQ1_le_H hS)).trans (logH_le_W hS)
  have hP1_pow :
      (majorP1 W) ^ ((1 : ℝ) / 6 - (1 / 20 : ℝ)) = W ^ ((70 : ℝ) / 3) := by
    unfold majorP1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hWpos.le]
    congr 1
    norm_num
  have hterm2_nonneg :
      0 ≤ Real.log (majorQ1 H W) ^ ((1 : ℝ) / 3) /
        (majorP1 W) ^ ((1 : ℝ) / 6 - (1 / 20 : ℝ)) := by
    rw [hP1_pow]
    exact div_nonneg (Real.rpow_nonneg hlogQ1_pos.le _) (Real.rpow_nonneg hWpos.le _)
  have hterm2 :
      Real.log (majorQ1 H W) ^ ((1 : ℝ) / 3) /
          (majorP1 W) ^ ((1 : ℝ) / 6 - (1 / 20 : ℝ)) ≤
        1 / W ^ (5 / 2 : ℝ) := by
    rw [hP1_pow]
    have hnum : Real.log (majorQ1 H W) ^ ((1 : ℝ) / 3) ≤ W ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow hlogQ1_pos.le hlogQ1_le_W (by norm_num)
    have hden_pos : 0 < W ^ ((70 : ℝ) / 3) := Real.rpow_pos_of_pos hWpos _
    calc
      Real.log (majorQ1 H W) ^ ((1 : ℝ) / 3) / W ^ ((70 : ℝ) / 3)
          ≤ W ^ ((1 : ℝ) / 3) / W ^ ((70 : ℝ) / 3) :=
            div_le_div_of_nonneg_right hnum hden_pos.le
      _ ≤ 1 / W ^ (5 / 2 : ℝ) := by
            rw [div_le_div_iff₀ hden_pos hW52_pos, one_mul, ← Real.rpow_add hWpos]
            exact Real.rpow_le_rpow_of_exponent_le hW1 (by norm_num)
  -- Term 3: `(log X')^{-1/50} ≤ 2 / W^{5/2}`.
  have hlogX'_ge : W ^ (125 : ℕ) / 2 ≤ Real.log X' := by
    have h1 : W ^ (125 : ℕ) ≤ Real.log X := W_pow_125_le_logX hS
    have h2 : Real.log X / 2 = Real.log (Real.sqrt X) := (Real.log_sqrt hXpos.le).symm
    have h3 : Real.log (Real.sqrt X) ≤ Real.log X' :=
      Real.log_le_log (Real.sqrt_pos.mpr hXpos) hX'_lo
    linarith
  have hlogX'_pos : 0 < Real.log X' := by
    have : (0 : ℝ) < W ^ (125 : ℕ) / 2 := by positivity
    linarith
  have hterm3_nonneg : 0 ≤ Real.log X' ^ (-(1 / 50 : ℝ)) :=
    Real.rpow_nonneg hlogX'_pos.le _
  have hterm3 : Real.log X' ^ (-(1 / 50 : ℝ)) ≤ 2 / W ^ (5 / 2 : ℝ) := by
    rw [Real.rpow_neg hlogX'_pos.le, ← one_div]
    have hpow_pos : 0 < Real.log X' ^ (1 / 50 : ℝ) := Real.rpow_pos_of_pos hlogX'_pos _
    rw [div_le_div_iff₀ hpow_pos hW52_pos, one_mul]
    have h1 : (W ^ (125 : ℕ) / 2) ^ (1 / 50 : ℝ) ≤ Real.log X' ^ (1 / 50 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hlogX'_ge (by norm_num)
    have h2 : (W ^ (125 : ℕ) / 2) ^ (1 / 50 : ℝ) =
        W ^ (5 / 2 : ℝ) / (2 : ℝ) ^ (1 / 50 : ℝ) := by
      rw [Real.div_rpow (pow_nonneg hWpos.le 125) (by norm_num), ← Real.rpow_natCast,
        ← Real.rpow_mul hWpos.le]
      congr 2
      norm_num
    have h3 : (2 : ℝ) ^ (1 / 50 : ℝ) ≤ 2 := by
      calc
        (2 : ℝ) ^ (1 / 50 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have h4 : W ^ (5 / 2 : ℝ) / 2 ≤ W ^ (5 / 2 : ℝ) / (2 : ℝ) ^ (1 / 50 : ℝ) :=
      div_le_div_of_nonneg_left hW52_pos.le (Real.rpow_pos_of_pos (by norm_num) _) h3
    have h5 : W ^ (5 / 2 : ℝ) / 2 ≤ Real.log X' ^ (1 / 50 : ℝ) :=
      h4.trans (h2 ▸ h1)
    linarith
  -- Combine all terms.
  have hsum_inner :
      Real.log (majorQ1 H W) ^ ((1 : ℝ) / 3) /
          (majorP1 W) ^ ((1 : ℝ) / 6 - (1 / 20 : ℝ)) +
        Real.log X' ^ (-(1 / 50 : ℝ)) ≤
      3 / W ^ (5 / 2 : ℝ) := by
    calc
      Real.log (majorQ1 H W) ^ ((1 : ℝ) / 3) /
          (majorP1 W) ^ ((1 : ℝ) / 6 - (1 / 20 : ℝ)) +
        Real.log X' ^ (-(1 / 50 : ℝ))
          ≤ 1 / W ^ (5 / 2 : ℝ) + 2 / W ^ (5 / 2 : ℝ) := add_le_add hterm2 hterm3
      _ = 3 / W ^ (5 / 2 : ℝ) := by ring
  have hprod :
      (majorQ1 H W / h' + 1) *
        (Real.log (majorQ1 H W) ^ ((1 : ℝ) / 3) /
            (majorP1 W) ^ ((1 : ℝ) / 6 - (1 / 20 : ℝ)) +
          Real.log X' ^ (-(1 / 50 : ℝ))) ≤
      2 * (3 / W ^ (5 / 2 : ℝ)) :=
    mul_le_mul hfactor_le2 hsum_inner (add_nonneg hterm2_nonneg hterm3_nonneg) (by norm_num)
  rw [hterm1]
  calc
    1 / W ^ (5 / 2 : ℝ) +
      (majorQ1 H W / h' + 1) *
        (Real.log (majorQ1 H W) ^ ((1 : ℝ) / 3) /
            (majorP1 W) ^ ((1 : ℝ) / 6 - (1 / 20 : ℝ)) +
          Real.log X' ^ (-(1 / 50 : ℝ)))
        ≤ 1 / W ^ (5 / 2 : ℝ) + 2 * (3 / W ^ (5 / 2 : ℝ)) := add_le_add_left hprod _
    _ = 7 / W ^ (5 / 2 : ℝ) := by ring

/-! ### 5. Main theorem (`M02D8C1`) -/

/-- Dyadic block mean-square estimate deduced from MRT Theorem A.2. -/
theorem dyadic_block_mean_square_from_thmA2 :
    ThmA2Statement → DyadicBlockMeanSquareStatement := by
  intro hThmA2
  obtain ⟨C_A2, hC_A2, hA2⟩ := hThmA2
  obtain ⟨X_min, hX_min10, hA2'⟩ := hA2 (1 / 20) (by norm_num) (by norm_num)
  obtain ⟨P₀, hP₀10, hValid⟩ := mrt_intervals_valid (1 / 20) (by norm_num) (by norm_num)
  obtain ⟨C_M, hC_M, hMertens⟩ := Selberg.mertens_prime_reciprocal_interval
  set W₀ : ℝ := max (max X_min P₀) (Real.exp (4 * (Real.log 2 + C_M))) with hW₀_def
  have hW₀_ge_Xmin : X_min ≤ W₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hW₀_ge_P₀ : P₀ ≤ W₀ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hW₀_ge_exp : Real.exp (4 * (Real.log 2 + C_M)) ≤ W₀ := le_max_right _ _
  have hW₀_pos : 0 < W₀ := by linarith
  set C : ℝ := max (7 * C_A2) (4 * Real.rpow W₀ (5 / 2 : ℝ)) with hC_def
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hC_pos, ?_⟩
  intro X H W hScales _hHX g hg_cm hg_norm hNP q q₀ _hq₀ χ _hq1 hqW hq₀q X' h'
    hX'_lo hX'_hi hQ1_le_h' hh'1 hh'X'
  have hWpos : 0 < W := by linarith [hScales.2.2.1]
  have hW52_pos : 0 < Real.rpow W (5 / 2 : ℝ) := Real.rpow_pos_of_pos hWpos _
  have hXpos : 0 < X := by linarith [hScales.1]
  have hX'_pos : 0 < X' := lt_of_lt_of_le (Real.sqrt_pos.mpr hXpos) hX'_lo
  by_cases hW_small : W ≤ W₀
  · -- Small `W`: use the trivial bound `≤ 4` and absorb `W₀^{5/2}` into `C`.
    have ha_norm :
        ∀ n : ℕ, ‖(if 1 ≤ n ∧ HasTypicalFactors (mrtP (majorP1 W) (majorQ1 H W))
            (mrtQ (majorP1 W) (majorQ1 H W)) (majorJ X H W) n
          then g n * χ (n : ZMod q₀) else 0)‖ ≤ 1 := by
      intro n
      split_ifs with h
      · exact norm_mul_dirichletChar_le_one g q₀ χ hg_norm n h.1
      · simp
    have htriv := trivial_shortAvg_mean_square_le_four ha_norm hX'_pos hh'1
    have hpow_le : Real.rpow W (5 / 2 : ℝ) ≤ Real.rpow W₀ (5 / 2 : ℝ) :=
      Real.rpow_le_rpow hWpos.le hW_small (by norm_num)
    have h4_le : 4 ≤ (4 * Real.rpow W₀ (5 / 2 : ℝ)) / Real.rpow W (5 / 2 : ℝ) := by
      rw [le_div_iff₀ hW52_pos]
      linarith
    have hC_ge : (4 * Real.rpow W₀ (5 / 2 : ℝ)) / Real.rpow W (5 / 2 : ℝ) ≤
        C / Real.rpow W (5 / 2 : ℝ) :=
      div_le_div_of_nonneg_right (le_max_right _ _) hW52_pos.le
    exact htriv.trans (h4_le.trans hC_ge)
  · -- Large `W > W₀`: verify all hypotheses of `ThmA2Statement` and combine the bounds.
    have hW_gt : W₀ < W := lt_of_not_ge hW_small
    have hP₀_le_P1 : P₀ ≤ majorP1 W := by
      unfold majorP1
      have h1 : P₀ ≤ W := le_trans hW₀_ge_P₀ hW_gt.le
      have h2 : W ≤ W ^ (200 : ℕ) := le_self_pow₀ (by linarith [hScales.2.2.1]) (by decide)
      exact h1.trans h2
    have hVI :
        ValidIntervals (1 / 20) (Real.sqrt X)
          (mrtP (majorP1 W) (majorQ1 H W))
          (mrtQ (majorP1 W) (majorQ1 H W))
          (majorJ X H W) :=
      hValid (majorP1 W) (majorQ1 H W) (Real.sqrt X)
        hP₀_le_P1
        (log_majorQ1_pow_800_le_majorP1 hScales)
        (majorP1_lt_majorQ1 hScales)
        (majorQ1_le_exp_sqrt_log_sqrtX hScales)
    have hsqrt2X' : Real.sqrt (2 * X') ≤ Real.sqrt X := Real.sqrt_le_sqrt hX'_hi
    have hXmin_le_X' : X_min ≤ X' :=
      (hW₀_ge_Xmin.trans hW_gt.le).trans ((W_le_sqrtX hScales).trans hX'_lo)
    have hf_cm : IsCompletelyMultiplicative (fun n => g n * χ (n : ZMod q₀)) :=
      isCompletelyMultiplicative_mul_dirichletChar g q₀ χ hg_cm
    have hf_norm : ∀ n : ℕ, 1 ≤ n → ‖g n * χ (n : ZMod q₀)‖ ≤ 1 :=
      norm_mul_dirichletChar_le_one g q₀ χ hg_norm
    have hM_nonneg : 0 ≤ (5 / 2 : ℝ) * Real.log W := by
      have hlogW : 0 ≤ Real.log W := (Real.log_pos (by linarith [hScales.2.2.1])).le
      positivity
    have hq₀W : (q₀ : ℝ) ≤ W := le_trans (by exact_mod_cast hq₀q) hqW
    have hdist := primeDist_transfer_from_nonPretentious hC_M hMertens hScales hX'_lo hX'_hi
      (hW₀_ge_exp.trans hW_gt.le) hg_norm hNP hq₀W χ
    have happly := hA2' (Real.sqrt X) X' h' ((5 / 2 : ℝ) * Real.log W)
      (mrtP (majorP1 W) (majorQ1 H W)) (mrtQ (majorP1 W) (majorQ1 H W)) (majorJ X H W)
      (fun n => g n * χ (n : ZMod q₀))
      hVI hsqrt2X' hX'_lo hXmin_le_X' hh'1 hh'X' hf_cm hf_norm hM_nonneg hdist
    have hrhs := rhs_terms_bound hScales hX'_lo hQ1_le_h' hh'1
    calc
      (1 / X') * (∫ y in X'..(2 * X'),
          ‖shortAvg
            (fun n : ℕ => if 1 ≤ n ∧
              HasTypicalFactors
                (mrtP (majorP1 W) (majorQ1 H W))
                (mrtQ (majorP1 W) (majorQ1 H W))
                (majorJ X H W) n
              then g n * χ (n : ZMod q₀) else 0) h' y‖ ^ 2)
          ≤ C_A2 * (Real.exp (-((5 / 2 : ℝ) * Real.log W)) +
              (mrtQ (majorP1 W) (majorQ1 H W) 1 / h' + 1) *
                (Real.log (mrtQ (majorP1 W) (majorQ1 H W) 1) ^ ((1 : ℝ) / 3) /
                    (mrtP (majorP1 W) (majorQ1 H W) 1) ^ ((1 : ℝ) / 6 - (1 / 20 : ℝ)) +
                  Real.log X' ^ (-(1 / 50 : ℝ)))) := happly
      _ ≤ C_A2 * (7 / Real.rpow W (5 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hrhs hC_A2.le
      _ = (7 * C_A2) / Real.rpow W (5 / 2 : ℝ) := by ring
      _ ≤ C / Real.rpow W (5 / 2 : ℝ) :=
            div_le_div_of_nonneg_right (le_max_left _ _) hW52_pos.le

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MajorArc.MajorArcReduction
