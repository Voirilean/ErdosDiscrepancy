import Mathlib
import SelbergSieve.Impl.GreenTao.ChenCount.SiftedLower.LinearSieve.SieveFunctions.EulerMascheroni

/-!
# Elementary integral inputs for Granville–Soundararajan, Theorem 1

Equations (4.3)–(4.4) of A. Granville and K. Soundararajan, *Decay of mean-values of
multiplicative functions*, §4: the exponential integrals `Ein` and `E₁`, the identity
`Ein Y = log Y + γ + E₁ Y`, and the three elementary estimates used in Theorem 1.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux

/-- `Ein Y = ∫₀^Y (1 - e^{-y}) / y dy`. -/
def gsEin (Y : ℝ) : ℝ := ∫ y in (0 : ℝ)..Y, (1 - Real.exp (-y)) / y

/-- `E₁ a = ∫_a^∞ e^{-y} / y dy`. -/
def gsE1 (a : ℝ) : ℝ := ∫ y in Ioi a, Real.exp (-y) / y

/-- The four elementary inputs of Granville–Soundararajan §4, (4.3)–(4.4). -/
def GSIntegralBoundsStatement : Prop :=
  (∀ Y : ℝ, 0 < Y → gsEin Y = Real.log Y + Real.eulerMascheroniConstant + gsE1 Y) ∧
  (∀ a : ℝ, 0 < a → gsE1 a ≤ Real.exp (-a) / a) ∧
  (∀ L : ℝ, 0 < L → L ≤ 1 →
    L * (∫ y in Ioi (2 / L), Real.exp (-y) / y * (1 - 2 / (L * y))) ≤ L / (8 * Real.exp 2)) ∧
  1 + Real.log 2 + 1 / (8 * Real.exp 2) ≤ 12 / 7

private theorem integrable_exp_neg (a : ℝ) :
    IntegrableOn (fun y : ℝ => Real.exp (-y)) (Ioi a) := by
  simpa [neg_mul, one_mul] using exp_neg_integrableOn_Ioi a (zero_lt_one' ℝ)

private theorem integrable_E1 {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun y : ℝ => Real.exp (-y) / y) (Ioi a) := by
  refine Integrable.mono' ((integrable_exp_neg a).div_const a) ?_ ?_
  · exact ((Real.measurable_exp.comp measurable_neg).div measurable_id).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy' : a < y := hy
    have hy0 : 0 < y := ha.trans hy'
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le ha hy'.le

/-- `E₁ a ≤ e^{-a} / a`. -/
theorem gsE1_le {a : ℝ} (ha : 0 < a) : gsE1 a ≤ Real.exp (-a) / a := by
  have h := setIntegral_mono_on (integrable_E1 ha) ((integrable_exp_neg a).div_const a)
    measurableSet_Ioi (fun y (hy : a < y) =>
      div_le_div_of_nonneg_left (Real.exp_pos _).le ha hy.le)
  rw [integral_div, integral_exp_neg_Ioi] at h
  exact h

private theorem gsE1_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ gsE1 a := by
  refine setIntegral_nonneg measurableSet_Ioi fun y (hy : a < y) => ?_
  have : 0 < y := lt_of_le_of_lt ha hy
  positivity

private theorem gsE1_split {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    gsE1 a = (∫ y in a..b, Real.exp (-y) / y) + gsE1 b := by
  unfold gsE1
  rw [intervalIntegral.integral_of_le hab, ← Ioc_union_Ioi_eq_Ioi hab]
  refine setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi ?_ ?_
  · exact (integrable_E1 ha).mono_set Ioc_subset_Ioi_self
  · exact integrable_E1 (ha.trans_le hab)

private theorem gsE1_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ y in a..b, Real.exp (-y) / y = gsE1 a - gsE1 b := by
  rcases le_total a b with h | h
  · rw [gsE1_split ha h]; ring
  · rw [gsE1_split hb h, intervalIntegral.integral_symm]; ring

private theorem gsEin_eq_ein (Y : ℝ) : gsEin Y = Selberg.LinearSieve.ein Y := by
  unfold gsEin Selberg.LinearSieve.ein
  refine intervalIntegral.integral_congr_ae ?_
  have h0 : ∀ᵐ y : ℝ, y ≠ 0 := by
    simp [ae_iff, measure_singleton]
  filter_upwards [h0] with y hy _
  have h := Selberg.LinearSieve.mul_einIntegrand y
  rw [← h]
  field_simp

private theorem selberg_eulerGamma_eq :
    Selberg.LinearSieve.eulerGamma = Real.eulerMascheroniConstant := by
  have h1 := Selberg.LinearSieve.tendsto_eulerSeq
  have h2 := Real.tendsto_harmonic_sub_log.comp (tendsto_add_atTop_nat 1)
  refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
  have hharm : ∀ m : ℕ, ((harmonic m : ℚ) : ℝ) = Selberg.LinearSieve.harmonicReal m := by
    intro m
    induction m with
    | zero => simp [Selberg.LinearSieve.harmonicReal]
    | succ m ih =>
      rw [harmonic_succ, Selberg.LinearSieve.harmonicReal_succ, ← ih]
      push_cast
      ring
  simp only [Function.comp_apply, Selberg.LinearSieve.eulerSeq, hharm]

private theorem gsEin_sub_const {Y : ℝ} (hY : 0 < Y) :
    gsEin Y - Real.log Y - gsE1 Y = gsEin 1 - gsE1 1 := by
  have hcont := Selberg.LinearSieve.continuous_einIntegrand
  have hsub : ∀ y ∈ uIcc (1 : ℝ) Y, 0 < y := by
    intro y hy
    exact lt_of_lt_of_le (lt_min one_pos hY) hy.1
  have h1 : gsEin Y - gsEin 1 = ∫ y in (1 : ℝ)..Y, Selberg.LinearSieve.einIntegrand y := by
    rw [gsEin_eq_ein, gsEin_eq_ein]
    unfold Selberg.LinearSieve.ein
    exact intervalIntegral.integral_interval_sub_left
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
  have h2 : (∫ y in (1 : ℝ)..Y, Selberg.LinearSieve.einIntegrand y)
      = (∫ y in (1 : ℝ)..Y, y⁻¹) - ∫ y in (1 : ℝ)..Y, Real.exp (-y) / y := by
    have hi1 : IntervalIntegrable (fun y : ℝ => y⁻¹) volume 1 Y :=
      (continuousOn_inv₀.mono fun y hy => (hsub y hy).ne').intervalIntegrable
    have hi2 : IntervalIntegrable (fun y : ℝ => Real.exp (-y) / y) volume 1 Y :=
      ((Real.continuous_exp.comp continuous_neg).continuousOn.div continuousOn_id
        fun y hy => (hsub y hy).ne').intervalIntegrable
    rw [← intervalIntegral.integral_sub hi1 hi2]
    refine intervalIntegral.integral_congr fun y hy => ?_
    have hy0 : y ≠ 0 := (hsub y hy).ne'
    have h := Selberg.LinearSieve.mul_einIntegrand y
    field_simp
    linarith
  rw [h2, integral_inv_of_pos one_pos hY, div_one, gsE1_sub one_pos hY] at h1
  linarith

/-- `Ein Y = log Y + γ + E₁ Y` for `Y > 0`. -/
theorem gsEin_eq {Y : ℝ} (hY : 0 < Y) :
    gsEin Y = Real.log Y + Real.eulerMascheroniConstant + gsE1 Y := by
  have hcast : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hE : Tendsto (fun n : ℕ => gsE1 ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => gsE1_nonneg (Nat.cast_nonneg _)) (fun n => ?_)
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hcast)
    have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 n
    refine le_trans (gsE1_le (lt_of_lt_of_le one_pos h1)) ?_
    exact div_le_self (Real.exp_pos _).le h1
  have hlim : Tendsto (fun n : ℕ => gsEin ((n + 1 : ℕ) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ)
      - gsE1 ((n + 1 : ℕ) : ℝ)) atTop (𝓝 (Real.eulerMascheroniConstant - 0)) := by
    refine Tendsto.sub ?_ hE
    rw [← selberg_eulerGamma_eq]
    simp only [gsEin_eq_ein]
    exact Selberg.LinearSieve.tendsto_ein_sub_log
  have hconst : Tendsto (fun n : ℕ => gsEin ((n + 1 : ℕ) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ)
      - gsE1 ((n + 1 : ℕ) : ℝ)) atTop (𝓝 (gsEin 1 - gsE1 1)) :=
    tendsto_const_nhds.congr fun n => (gsEin_sub_const (by positivity)).symm
  have h := tendsto_nhds_unique hconst hlim
  rw [sub_zero, ← gsEin_sub_const hY] at h
  linarith

/-- The tail estimate used in (4.4). -/
theorem gsTail_le {L : ℝ} (hL : 0 < L) (hL1 : L ≤ 1) :
    L * (∫ y in Ioi (2 / L), Real.exp (-y) / y * (1 - 2 / (L * y))) ≤ L / (8 * Real.exp 2) := by
  have h2L : 0 < 2 / L := by positivity
  have hbound : ∀ y ∈ Ioi (2 / L),
      0 ≤ Real.exp (-y) / y * (1 - 2 / (L * y))
      ∧ Real.exp (-y) / y * (1 - 2 / (L * y)) ≤ L / 8 * Real.exp (-y) := by
    intro y hy
    have hy' : 2 / L < y := hy
    have hy0 : 0 < y := h2L.trans hy'
    have hLy : 2 < L * y := by
      rw [div_lt_iff₀ hL] at hy'
      linarith
    have hLy0 : 0 < L * y := by positivity
    have h1 : 0 ≤ 1 - 2 / (L * y) := by
      rw [sub_nonneg, div_le_one hLy0]; exact hLy.le
    refine ⟨mul_nonneg (by positivity) h1, ?_⟩
    have h2 : (1 - 2 / (L * y)) / y ≤ L / 8 := by
      have h3 : L / 8 - (1 - 2 / (L * y)) / y = (L * y - 4) ^ 2 / (8 * L * y ^ 2) := by
        field_simp
        ring
      have h4 : 0 ≤ (L * y - 4) ^ 2 / (8 * L * y ^ 2) := by positivity
      linarith
    calc Real.exp (-y) / y * (1 - 2 / (L * y))
        = Real.exp (-y) * ((1 - 2 / (L * y)) / y) := by ring
      _ ≤ Real.exp (-y) * (L / 8) := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = L / 8 * Real.exp (-y) := by ring
  have hg : IntegrableOn (fun y : ℝ => L / 8 * Real.exp (-y)) (Ioi (2 / L)) :=
    (integrable_exp_neg _).const_mul _
  have hf : IntegrableOn (fun y : ℝ => Real.exp (-y) / y * (1 - 2 / (L * y))) (Ioi (2 / L)) := by
    refine Integrable.mono' hg ?_ ?_
    · exact (((Real.measurable_exp.comp measurable_neg).div measurable_id).mul
        (measurable_const.sub (measurable_const.div
          (measurable_const.mul measurable_id)))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      rw [Real.norm_of_nonneg (hbound y hy).1]
      exact (hbound y hy).2
  have h := setIntegral_mono_on hf hg measurableSet_Ioi fun y hy => (hbound y hy).2
  rw [integral_mul_left, integral_exp_neg_Ioi] at h
  have he : Real.exp (-(2 / L)) ≤ Real.exp (-2) := by
    apply Real.exp_le_exp.2
    have : 2 ≤ 2 / L := by
      rw [le_div_iff₀ hL]; linarith
    linarith
  have h' : (∫ y in Ioi (2 / L), Real.exp (-y) / y * (1 - 2 / (L * y)))
      ≤ L / 8 * Real.exp (-2) :=
    le_trans h (mul_le_mul_of_nonneg_left he (by positivity))
  calc L * (∫ y in Ioi (2 / L), Real.exp (-y) / y * (1 - 2 / (L * y)))
      ≤ L * (L / 8 * Real.exp (-2)) := mul_le_mul_of_nonneg_left h' hL.le
    _ ≤ L * (1 / 8 * Real.exp (-2)) := by
        have := Real.exp_pos (-2 : ℝ)
        have h5 : L / 8 * Real.exp (-2) ≤ 1 / 8 * Real.exp (-2) :=
          mul_le_mul_of_nonneg_right (by linarith) this.le
        exact mul_le_mul_of_nonneg_left h5 hL.le
    _ = L / (8 * Real.exp 2) := by
        rw [Real.exp_neg]
        ring

/-- `1 + log 2 + 1 / (8 e²) ≤ 12/7`. -/
theorem gs_numeric : 1 + Real.log 2 + 1 / (8 * Real.exp 2) ≤ 12 / 7 := by
  have h1 := Real.log_two_lt_d9
  have h2 := Real.exp_one_gt_d9
  have h3 : (7.38 : ℝ) ≤ Real.exp 2 := by
    have h4 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    rw [h4]
    nlinarith
  have h5 : 1 / (8 * Real.exp 2) ≤ 1 / (8 * 7.38) :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  norm_num at h1 h5 ⊢
  linarith

/-- Granville–Soundararajan §4, (4.3)–(4.4). -/
theorem gsIntegralBounds : GSIntegralBoundsStatement :=
  ⟨fun _ hY => gsEin_eq hY, fun _ ha => gsE1_le ha, fun _ hL hL1 => gsTail_le hL hL1,
    gs_numeric⟩

end ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux
