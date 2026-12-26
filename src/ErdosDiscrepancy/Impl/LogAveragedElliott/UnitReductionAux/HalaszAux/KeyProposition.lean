import Mathlib
import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.Preliminaries
import ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux.Definitions
import ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux.MeanLogIdentity
import ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux.DerivativeMeanSquare

noncomputable section

open scoped Classical BigOperators Real ComplexConjugate
open MeasureTheory Set Filter Topology
open ErdosDiscrepancy.Specs.Statements

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux

open DerivativeMeanSquare

/-- **Granville--Soundararajan, Proposition 1** (nonnegative real case). -/
def HalaszKeyPropositionStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ f : ℕ → ℝ, IsMultiplicativeReal f →
    (∀ n : ℕ, 1 ≤ n → 0 ≤ f n ∧ f n ≤ 1) →
    ∀ x T : ℝ, 3 ≤ x → 1 ≤ T →
      (1 / x) * |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n| ≤
        (2 / Real.log x) * (∫ α in (0 : ℝ)..1,
            ((1 - x ^ (-(2 * α))) / (2 * α))
              * ‖halaszEulerProduct (fun n => (f n : ℂ)) x ((1 + α : ℝ) : ℂ)‖)
          + C * (1 / T + Real.log (Real.log x) / Real.log x)

namespace KeyProp

/-! ### Elementary integrals and bounds -/

/-- The useful quantity `P(α) = (1 - x^{-2α}) / (2α)`. -/
def P (x α : ℝ) : ℝ := (1 - x ^ (-(2 * α))) / (2 * α)

/-- `m(α) = min (log x) (1/α)`. -/
def m (x α : ℝ) : ℝ := min (Real.log x) (1 / α)

lemma P_nonneg {x α : ℝ} (hx : 1 ≤ x) (hα : 0 < α) : 0 ≤ P x α := by
  have h1 : x ^ (-(2 * α)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith)
  exact div_nonneg (by linarith) (by linarith)

lemma P_le_log {x α : ℝ} (hx : 0 < x) (hα : 0 < α) : P x α ≤ Real.log x := by
  have hlog : 1 - x ^ (-(2 * α)) ≤ 2 * α * Real.log x := by
    have hpow : x ^ (-(2 * α)) = Real.exp (-(2 * α * Real.log x)) := by
      rw [Real.rpow_def_of_pos hx]
      congr 1
      ring
    rw [hpow]
    have := Real.one_sub_le_exp_neg (2 * α * Real.log x)
    linarith
  unfold P
  rw [div_le_iff₀ (by linarith)]
  linarith

lemma P_le_inv {x α : ℝ} (hx : 0 < x) (hα : 0 < α) : P x α ≤ 1 / α := by
  unfold P
  have h1 : 0 ≤ x ^ (-(2 * α)) := Real.rpow_nonneg hx.le _
  have hnum : 1 - x ^ (-(2 * α)) ≤ 1 := by linarith
  have h2α : 0 < 2 * α := by linarith
  have h2 : (1 - x ^ (-(2 * α))) / (2 * α) ≤ 1 / (2 * α) :=
    div_le_div_of_nonneg_right hnum h2α.le
  have h3 : 1 / (2 * α) ≤ 1 / α := by
    rw [div_le_div_iff₀ h2α hα]
    nlinarith
  exact le_trans h2 h3

lemma P_le_m {x α : ℝ} (hx : 0 < x) (hα : 0 < α) : P x α ≤ m x α :=
  le_min (P_le_log hx hα) (P_le_inv hx hα)

lemma rpow_neg_two_mul (y : ℝ) (hy : 0 < y) (α : ℝ) :
    y ^ (-(2 * (α : ℝ))) = Real.exp (-(2 * α) * Real.log y) := by
  rw [Real.rpow_def_of_pos hy]
  congr 1
  ring

lemma integral_two_mul_rpow {y : ℝ} (hy : 1 < y) :
    ∫ α in (0 : ℝ)..1, (2 : ℝ) * y ^ (-(2 * α)) = (1 - y ^ (-(2 : ℝ))) / Real.log y := by
  have hy0 : 0 < y := by linarith
  have hL : Real.log y ≠ 0 := (Real.log_pos hy).ne'
  set L : ℝ := Real.log y with hLdef
  have hL : L = Real.log y := rfl
  have hderiv : ∀ α ∈ Set.uIcc (0:ℝ) 1,
      HasDerivAt (fun β : ℝ => -(1 / L) * y ^ (-(2 * β)))
        (2 * y ^ (-(2 * α))) α := by
    intro α _
    have hinner : HasDerivAt (fun β : ℝ => -(2 * β) * L) (-(2 * L)) α := by
      have h := ((hasDerivAt_id α).const_mul (-(2:ℝ))).mul_const L
      simpa [mul_assoc, mul_comm, mul_left_comm] using h
    have hexp : HasDerivAt (fun β : ℝ => Real.exp (-(2 * β) * L))
        (Real.exp (-(2 * α) * L) * (-(2 * L))) α := hinner.exp
    have hfun : (fun β : ℝ => -(1 / L) * y ^ (-(2 * β))) =
        fun β : ℝ => -(1 / L) * Real.exp (-(2 * β) * L) := by
      funext β
      rw [rpow_neg_two_mul y hy0 β]
    rw [hfun]
    have h2 := hexp.const_mul (-(1 / L))
    convert h2 using 1
    rw [rpow_neg_two_mul y hy0 α, hLdef]
    field_simp [hL]
    ring
  have hint : IntervalIntegrable (fun α : ℝ => (2 : ℝ) * y ^ (-(2 * α))) volume (0 : ℝ) 1 := by
    have hc : Continuous (fun α : ℝ => (2 : ℝ) * y ^ (-(2 * α))) := by
      have h1 : Continuous (fun α : ℝ => y ^ (-(2 * α))) := by
        have : (fun α : ℝ => y ^ (-(2 * α))) = fun α => Real.exp (-(2 * α) * L) := by
          funext β; rw [rpow_neg_two_mul y hy0 β, hLdef]
        rw [this]; fun_prop
      fun_prop
    exact hc.intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have h0 : y ^ (-(2 * (0:ℝ))) = 1 := by
    rw [show -(2 * (0:ℝ)) = (0:ℝ) by norm_num, Real.rpow_zero]
  have h1 : y ^ (-(2 * (1:ℝ))) = (y ^ 2)⁻¹ := by
    have h2 : -(2 * (1:ℝ)) = -(2:ℝ) := by norm_num
    rw [h2, Real.rpow_neg hy0.le]
    congr 1
    norm_num [Real.rpow_natCast]
  have h2' : y ^ (-(2:ℝ)) = (y ^ 2)⁻¹ := by
    rw [Real.rpow_neg hy0.le]
    congr 1
    norm_num [Real.rpow_natCast]
  rw [h0, h1, h2']
  have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy0.ne'
  field_simp [hL]
  ring

lemma integral_inv_mul_log {x : ℝ} (hx : 2 ≤ x) :
    ∫ y in (2 : ℝ)..x, 1 / (y * Real.log y) =
      Real.log (Real.log x) - Real.log (Real.log 2) := by
  have hx2 : (2:ℝ) ≤ x := hx
  have hderiv : ∀ y ∈ Set.uIcc (2:ℝ) x,
      HasDerivAt (fun t : ℝ => Real.log (Real.log t)) (1 / (y * Real.log y)) y := by
    intro y hy
    have hy2 : (2:ℝ) ≤ y := by
      rw [Set.uIcc_of_le hx2] at hy
      exact hy.1
    have hy0 : y ≠ 0 := by linarith
    have hlog : Real.log y ≠ 0 := (Real.log_pos (by linarith)).ne'
    have h1 : HasDerivAt Real.log (1 / y) y := by
      simpa [one_div] using Real.hasDerivAt_log hy0
    have h2 : HasDerivAt (fun t : ℝ => Real.log (Real.log t))
        ((1 / y) / Real.log y) y := h1.log hlog
    convert h2 using 1
    field_simp [hlog]
  have hint : IntervalIntegrable (fun y : ℝ => 1 / (y * Real.log y)) volume (2:ℝ) x := by
    have hc : ContinuousOn (fun y : ℝ => 1 / (y * Real.log y)) (Set.uIcc (2:ℝ) x) := by
      have hlogc : ContinuousOn (fun y : ℝ => Real.log y) (Set.uIcc (2:ℝ) x) := by
        refine Real.continuousOn_log.mono ?_
        intro y hy
        rw [Set.uIcc_of_le hx2] at hy
        have hy2 : (2:ℝ) ≤ y := hy.1
        intro h
        rw [h] at hy2
        norm_num at hy2
      have hden : ContinuousOn (fun y : ℝ => y * Real.log y) (Set.uIcc (2:ℝ) x) :=
        continuousOn_id.mul hlogc
      refine continuousOn_const.div hden ?_
      intro y hy
      rw [Set.uIcc_of_le hx2] at hy
      have hy2 : (2:ℝ) ≤ y := hy.1
      exact mul_ne_zero (by linarith) ((Real.log_pos (by linarith)).ne')
    exact hc.intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]

lemma integral_inv_cube {x : ℝ} (hx : 2 ≤ x) :
    ∫ y in (2 : ℝ)..x, (1 : ℝ) / y ^ 3 = 1 / 8 - 1 / (2 * x ^ 2) := by
  have hx2 : (2:ℝ) ≤ x := hx
  have hderiv : ∀ y ∈ Set.uIcc (2:ℝ) x,
      HasDerivAt (fun t : ℝ => -(1 / 2) * t ^ (-(2:ℝ))) (1 / y ^ 3) y := by
    intro y hy
    rw [Set.uIcc_of_le hx2] at hy
    have hy2 : (2:ℝ) ≤ y := hy.1
    have hy0 : 0 < y := by linarith
    have h := (Real.hasDerivAt_rpow_const (p := -(2:ℝ)) (x := y) (Or.inl hy0.ne')).const_mul (-(1/2))
    have hder : -(1 / 2) * ((-(2:ℝ)) * y ^ (-(2:ℝ) - 1)) = 1 / y ^ 3 := by
      have hpow : y ^ (-(2:ℝ) - 1) = (y^3)⁻¹ := by
        rw [show -(2:ℝ) - 1 = -((3:ℕ):ℝ) by norm_num, Real.rpow_neg hy0.le, Real.rpow_natCast]
      rw [hpow]
      field_simp [hy0.ne']
    exact h.congr_deriv hder
  have hint : IntervalIntegrable (fun y : ℝ => (1:ℝ) / y ^ 3) volume (2:ℝ) x := by
    have hc : ContinuousOn (fun y : ℝ => (1:ℝ) / y ^ 3) (Set.uIcc (2:ℝ) x) := by
      refine continuousOn_const.div ?_ ?_
      · exact (continuousOn_id.pow 3)
      · intro y hy
        rw [Set.uIcc_of_le hx2] at hy
        have hy2 : (2:ℝ) ≤ y := hy.1
        exact pow_ne_zero 3 (by linarith : y ≠ 0)
    exact hc.intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hxpow : x ^ (-(2:ℝ)) = (x^2)⁻¹ := by
    rw [Real.rpow_neg (by linarith : (0:ℝ) ≤ x)]
    congr 1
    norm_num [Real.rpow_natCast]
  have h2pow : (2:ℝ) ^ (-(2:ℝ)) = (4:ℝ)⁻¹ := by
    norm_num [Real.rpow_neg, Real.rpow_natCast]
  rw [hxpow, h2pow]
  field_simp
  ring

lemma m_eq_const_on {x : ℝ} (hx : 3 ≤ x) {a α : ℝ} (ha : a = 1 / Real.log x)
    (hα : α ∈ Set.Ioc (0:ℝ) a) : m x α = Real.log x := by
  have hα0 : 0 < α := hα.1
  have hL0 : 0 < Real.log x := lt_of_lt_of_le zero_lt_one (one_le_log_of_three_le hx)
  have hαa : α ≤ a := hα.2
  have hle : Real.log x ≤ 1 / α := by
    rw [ha] at hαa
    have : α * Real.log x ≤ 1 := by
      have := (le_div_iff₀ hL0).mp hαa
      simpa [mul_comm] using this
    rw [le_div_iff₀ hα0]
    simpa [mul_comm] using this
  exact min_eq_left hle

lemma m_eq_inv_on {x : ℝ} (hx : 3 ≤ x) {a α : ℝ} (ha : a = 1 / Real.log x)
    (hα : α ∈ Set.Ioc a 1) : m x α = 1 / α := by
  have hα0 : 0 < α := lt_trans (by
    rw [ha]; exact div_pos one_pos (lt_of_lt_of_le zero_lt_one (one_le_log_of_three_le hx))) hα.1
  have hL0 : 0 < Real.log x := lt_of_lt_of_le zero_lt_one (one_le_log_of_three_le hx)
  have haα : a ≤ α := le_of_lt hα.1
  have hle : 1 / α ≤ Real.log x := by
    rw [ha] at haα
    have : 1 ≤ α * Real.log x := by
      have := (div_le_iff₀ hL0).mp haα
      simpa [mul_comm] using this
    rw [div_le_iff₀ hα0]
    simpa [mul_comm] using this
  exact min_eq_right hle

lemma integral_inv_eq_log {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ y in a..b, 1 / y = Real.log b - Real.log a := by
  have hderiv : ∀ y ∈ Set.uIcc a b, HasDerivAt Real.log (1 / y) y := by
    intro y hy
    have hy0 : y ≠ 0 := by
      have := hy
      rw [Set.uIcc_of_le hab] at this
      linarith [this.1]
    simpa [one_div] using Real.hasDerivAt_log hy0
  have hint : IntervalIntegrable (fun y : ℝ => 1 / y) volume a b := by
    have hc : ContinuousOn (fun y : ℝ => 1 / y) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]
      refine ContinuousOn.div continuousOn_const continuousOn_id ?_
      intro y hy
      linarith [hy.1]
    exact hc.intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]

lemma integral_m_bound {x : ℝ} (hx : 3 ≤ x) :
    ∫ α in (0 : ℝ)..1, m x α ≤ 1 + Real.log (Real.log x) := by
  have hL : 1 ≤ Real.log x := one_le_log_of_three_le hx
  have hL0 : 0 < Real.log x := by linarith
  set a : ℝ := 1 / Real.log x with ha
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 := by
    rw [ha, div_le_one hL0]
    exact hL
  -- integrability of m on [0,a]
  have hint1 : IntervalIntegrable (fun α : ℝ => m x α) volume (0:ℝ) a := by
    have hconst : IntervalIntegrable (fun _ : ℝ => Real.log x) volume (0:ℝ) a :=
      intervalIntegral.intervalIntegrable_const _
    refine hconst.congr ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with α hα
    rw [Set.uIoc_of_le (le_of_lt ha0)] at hα
    exact (m_eq_const_on hx ha hα).symm
  have hint2 : IntervalIntegrable (fun α : ℝ => m x α) volume a 1 := by
    have hint0 : IntervalIntegrable (fun α : ℝ => 1 / α) volume a 1 := by
      have hc : ContinuousOn (fun α : ℝ => 1 / α) (Set.uIcc a 1) := by
        refine continuousOn_const.div continuousOn_id ?_
        intro α hα
        rw [Set.uIcc_of_le ha1] at hα
        have : 0 < α := lt_of_lt_of_le ha0 hα.1
        linarith
      exact hc.intervalIntegrable
    refine hint0.congr ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with α hα
    rw [Set.uIoc_of_le ha1] at hα
    exact (m_eq_inv_on hx ha hα).symm
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  rw [← hsplit]
  have h1 : ∫ α in (0:ℝ)..a, m x α = 1 := by
    have hcongr : ∫ α in (0:ℝ)..a, m x α = ∫ α in (0:ℝ)..a, (fun _ : ℝ => Real.log x) α := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [← MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with α hα
      rw [Set.uIoc_of_le (le_of_lt ha0)] at hα
      exact m_eq_const_on hx ha hα
    rw [hcongr, intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul]
    rw [ha]
    field_simp [hL0]
  have h2 : ∫ α in a..1, m x α = Real.log (Real.log x) := by
    have hcongr : ∫ α in a..1, m x α = ∫ α in a..1, (fun α : ℝ => 1 / α) α := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [← MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with α hα
      rw [Set.uIoc_of_le ha1] at hα
      exact m_eq_inv_on hx ha hα
    rw [hcongr, integral_inv_eq_log ha0 ha1, Real.log_one]
    rw [ha, Real.log_div one_ne_zero hL0.ne', Real.log_one]
    ring
  rw [h1, h2]

lemma sum_log_floor_le {y : ℝ} (hy : 2 ≤ y) :
    ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (Real.log y - Real.log n) ≤ y := by
  set N := ⌊y⌋₊ with hNdef
  have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast (show (1:ℝ) ≤ y by linarith))
  have hNy : (N : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hNpos : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h1 : ∑ n ∈ Finset.Icc 1 N, (Real.log y - Real.log n)
      = (N:ℝ) * (Real.log y - Real.log N) + ∑ n ∈ Finset.Icc 1 N, (Real.log N - Real.log n) := by
    rw [show (N:ℝ) * (Real.log y - Real.log N) =
        ∑ _n ∈ Finset.Icc 1 N, (Real.log y - Real.log N) by
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ => by ring
  have h2 : ∑ n ∈ Finset.Icc 1 N, (Real.log N - Real.log n) ≤ N :=
    MeanLog.sum_log_sub_le N
  have h3 : (N:ℝ) * (Real.log y - Real.log N) ≤ y - N := by
    have hratio : 0 < y / N := div_pos (by linarith) hNpos
    have hlog := Real.log_le_sub_one_of_pos hratio
    rw [Real.log_div (by linarith) hNpos.ne'] at hlog
    have h4 := mul_le_mul_of_nonneg_left hlog hNpos.le
    have he : (N:ℝ) * (y / N - 1) = y - N := by field_simp
    linarith
  rw [h1]
  linarith

lemma inner_log_nonneg {y : ℝ} {N : ℕ} (hy : 2 ≤ y) (hN : ∀ n ∈ Finset.Icc 1 N, (n:ℝ) ≤ y) :
    ∀ n ∈ Finset.Icc 1 N, 0 ≤ Real.log y - Real.log n := by
  intro n hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
  have hny : (n:ℝ) ≤ y := hN n hn
  exact sub_nonneg.mpr (Real.log_le_log (by linarith) hny)

lemma step_pointwise
    (f : ℕ → ℝ) (hf01 : ∀ n : ℕ, 1 ≤ n → 0 ≤ f n ∧ f n ≤ 1)
    {y : ℝ} (hy : 2 ≤ y) :
    (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n) / y ^ 2 ≤
      (∫ α in (0 : ℝ)..1,
        (2 / y ^ (2 + 2 * α)) * (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n * Real.log n))
      + 1 / y ^ 3 + 1 / (y * Real.log y) := by
  set N := ⌊y⌋₊ with hN
  have hy0 : 0 < y := by linarith
  have hy1 : 1 < y := by linarith
  have hlog : 0 < Real.log y := Real.log_pos hy1
  have hNpos : (0:ℝ) < N := by
    have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast (show (1:ℝ) ≤ y by linarith))
    exact_mod_cast (by omega : 0 < N)
  have hNy : (N:ℝ) ≤ y := Nat.floor_le (by linarith)
  set S : ℝ := ∑ n ∈ Finset.Icc 1 N, f n with hS
  set T : ℝ := ∑ n ∈ Finset.Icc 1 N, f n * Real.log n with hT
  set Ef : ℝ := ∑ n ∈ Finset.Icc 1 N, f n * (Real.log y - Real.log n) with hEf
  have hST : Real.log y * S = T + Ef := by
    rw [hS, hT, hEf, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  -- the integral identity
  have hαeq : ∀ α : ℝ,
      (2 : ℝ) / y ^ (2 + 2 * α) = (y ^ 2)⁻¹ * ((2 : ℝ) * y ^ (-(2 * α))) := by
    intro α
    have hsplit : y ^ (2 + 2 * α) = y ^ 2 * y ^ (2 * α) := by
      rw [show (2:ℝ) + 2 * α = ((2:ℕ):ℝ) + 2 * α by norm_num, Real.rpow_add hy0,
        Real.rpow_natCast]
    rw [hsplit]
    have hneg : y ^ (-(2 * α)) = (y ^ (2 * α))⁻¹ := by
      rw [Real.rpow_neg hy0.le]
    rw [hneg]
    have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy0.ne'
    have hyp : y ^ (2 * α) ≠ 0 := (Real.rpow_pos_of_pos hy0 _).ne'
    field_simp [hy2, hyp]
  have hInt : ∫ α in (0 : ℝ)..1, (2 / y ^ (2 + 2 * α)) * T
      = T * ((1 - y ^ (-(2:ℝ))) / (y ^ 2 * Real.log y)) := by
    have hcongr : ∫ α in (0 : ℝ)..1, (2 / y ^ (2 + 2 * α)) * T
        = ∫ α in (0 : ℝ)..1, ((y ^ 2)⁻¹ * T) * (2 * y ^ (-(2 * α))) := by
      refine intervalIntegral.integral_congr fun α _ => ?_
      rw [hαeq α]
      ring
    rw [hcongr, intervalIntegral.integral_const_mul, integral_two_mul_rpow hy1]
    have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy0.ne'
    field_simp [hy2, hlog.ne']
  -- bound Ef
  have hEf_le : Ef ≤ y := by
    have hle : Ef ≤ ∑ n ∈ Finset.Icc 1 N, (Real.log y - Real.log n) := by
      refine Finset.sum_le_sum fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hnN : (n:ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.mp hn).2
      have hny : (n:ℝ) ≤ y := le_trans hnN hNy
      have hnonneg : 0 ≤ Real.log y - Real.log n := by
        refine sub_nonneg.mpr (Real.log_le_log (by exact_mod_cast hn1) hny)
      have hf1 : f n ≤ 1 := (hf01 n hn1).2
      calc f n * (Real.log y - Real.log n)
          ≤ 1 * (Real.log y - Real.log n) :=
            mul_le_mul_of_nonneg_right hf1 hnonneg
        _ = Real.log y - Real.log n := one_mul _
    exact le_trans hle (sum_log_floor_le hy)
  -- bound T
  have hT_le : T ≤ y * Real.log y := by
    have h1 : T ≤ ∑ _n ∈ Finset.Icc 1 N, Real.log y := by
      refine Finset.sum_le_sum fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hnN : (n:ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.mp hn).2
      have hny : (n:ℝ) ≤ y := le_trans hnN hNy
      have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
      have hlogn : Real.log n ≤ Real.log y := Real.log_le_log (by exact_mod_cast hn1) hny
      have hf1 : f n ≤ 1 := (hf01 n hn1).2
      calc f n * Real.log n ≤ 1 * Real.log n := mul_le_mul_of_nonneg_right hf1 hlog0
        _ = Real.log n := one_mul _
        _ ≤ Real.log y := hlogn
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_right hNy hlog.le)
  -- combine
  have hEq : S / y ^ 2 = (T + Ef) / (y ^ 2 * Real.log y) := by
    have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy0.ne'
    rw [← hST]
    field_simp [hy0.ne', hlog.ne']
    ring
  have hdiff : (T + Ef) / (y ^ 2 * Real.log y)
      = T * ((1 - y ^ (-(2:ℝ))) / (y ^ 2 * Real.log y))
        + T / (y ^ 4 * Real.log y) + Ef / (y ^ 2 * Real.log y) := by
    have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy0.ne'
    have hy4 : y ^ 4 ≠ 0 := pow_ne_zero 4 hy0.ne'
    have hpow : y ^ (-(2:ℝ)) = (y^2)⁻¹ := by
      rw [Real.rpow_neg hy0.le]
      congr 1
      norm_num [Real.rpow_natCast]
    rw [hpow]
    field_simp [hy2, hlog.ne']
    ring
  have hb1 : T / (y ^ 4 * Real.log y) ≤ 1 / y ^ 3 := by
    have hden : 0 < y ^ 4 * Real.log y := by positivity
    rw [div_le_div_iff₀ hden (by positivity : (0:ℝ) < y ^ 3)]
    have h1 := mul_le_mul_of_nonneg_right hT_le (by positivity : 0 ≤ y ^ 3)
    have e1 : y * Real.log y * y ^ 3 = y ^ 4 * Real.log y := by ring
    rw [e1] at h1
    -- goal T * y^3 ≤ 1 * (y^4 * log y)
    simpa using h1
  have hb2 : Ef / (y ^ 2 * Real.log y) ≤ 1 / (y * Real.log y) := by
    have hden : 0 < y ^ 2 * Real.log y := by positivity
    have hden2 : 0 < y * Real.log y := by positivity
    rw [div_le_div_iff₀ hden hden2]
    have h1 := mul_le_mul_of_nonneg_right hEf_le hden2.le
    have e1 : y * (y * Real.log y) = y ^ 2 * Real.log y := by ring
    rw [e1] at h1
    simpa using h1
  rw [hEq, hdiff, ← hInt]
  exact add_le_add (add_le_add le_rfl hb1) hb2


lemma integral_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hf2 : Integrable (fun x => f x ^ 2) μ) (hg2 : Integrable (fun x => g x ^ 2) μ) :
    ∫ x, f x * g x ∂μ ≤
      Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  have hpq : Real.IsConjExponent 2 2 :=
    Real.IsConjExponent.mk (by norm_num) (by norm_num)
  have hf_mem : Memℒp f 2 μ := (memℒp_two_iff_integrable_sq hf).mpr hf2
  have hg_mem : Memℒp g 2 μ := (memℒp_two_iff_integrable_sq hg).mpr hg2
  have hf_mem' : Memℒp f (ENNReal.ofReal 2) μ := by simpa using hf_mem
  have hg_mem' : Memℒp g (ENNReal.ofReal 2) μ := by simpa using hg_mem
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := μ) (p := 2) (q := 2) hpq hf_mem' hg_mem'
  simp only [Real.norm_of_nonneg (hf0 _), Real.norm_of_nonneg (hg0 _)] at h
  simp only [Real.rpow_two] at h
  simp only [Real.sqrt_eq_rpow]
  exact h

open Classical in
set_option maxHeartbeats 6000000 in
lemma l2_sharp :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℕ → ℝ, IsMultiplicativeReal f →
      (∀ n : ℕ, 1 ≤ n → 0 ≤ f n ∧ f n ≤ 1) →
      ∀ x α : ℝ, 3 ≤ x → 0 < α → α ≤ 1 →
        let σ : ℝ := 1 + α
        let F : ℂ → ℂ := halaszEulerProduct (fun n => (f n : ℂ)) x
        let s : ℝ → ℂ := fun y => ((1 + α : ℝ) : ℂ) + (y : ℂ) * Complex.I
        (MeasureTheory.Integrable (fun y : ℝ => ‖deriv F (s y)‖ ^ 2 * (σ ^ 2 + y ^ 2)⁻¹) ∧
        Real.sqrt ((1 - x ^ (-(2 * α))) / (2 * α)) *
            Real.sqrt (∫ y : ℝ, ‖deriv F (s y)‖ ^ 2 * (σ ^ 2 + y ^ 2)⁻¹) ≤
          ‖F ((1 + α : ℝ) : ℂ)‖ * Real.sqrt (2 * Real.pi) *
              ((1 - x ^ (-(2 * α))) / (2 * α)) +
            C * min (Real.log x) (1 / α)) := by
  obtain ⟨CW, hCW, hW⟩ := W_bound
  obtain ⟨CH, hCH, hHa⟩ := Ha_sum_le
  obtain ⟨CQ, hCQ, hQ⟩ := Q_bound
  have hK := K0_pos
  set Cv : ℝ := 16 * K0 * CW with hCv
  have hCv0 : 0 ≤ Cv := by positivity
  set C : ℝ := 4 * CH * Real.sqrt Cv + CW * Real.sqrt (2 * Real.pi) * CQ / 2 with hC
  have hC0 : 0 < C := by
    rw [hC]
    positivity
  refine ⟨C, hC0, fun f hf hf01 x α hx hα hα1 => ?_⟩
  intro σ F s
  have hσd : σ = 1 + α := rfl
  set m : ℝ := min (Real.log x) (1 / α) with hmdef
  set P : ℝ := (1 - x ^ (-(2 * α))) / (2 * α) with hPdef
  have hL1 : 1 ≤ Real.log x := one_le_log_of_three_le hx
  have hm1 : 1 ≤ m := le_min hL1 (by rw [le_div_iff₀ hα]; linarith)
  have hm0 : 0 ≤ m := by linarith
  have hσ1 : 1 < σ := by linarith
  have hσ0 : 0 < σ := by linarith
  have hsσ : ∀ y, s y = (σ : ℂ) + (y : ℂ) * Complex.I := fun y => by rw [hσd]
  have hsre : ∀ y, (s y).re = σ := fun y => by rw [hsσ]; simp
  have hL1 : 1 ≤ Real.log x := one_le_log_of_three_le hx
  have hm1 : 1 ≤ m := le_min hL1 (by rw [le_div_iff₀ hα]; linarith)
  have hm0 : 0 ≤ m := by linarith
  have hσd : σ = 1 + α := rfl
  have hσ1 : 1 < σ := by linarith
  have hσ0 : 0 < σ := by linarith
  have hsσ : ∀ y, s y = (σ : ℂ) + (y : ℂ) * Complex.I := fun y => by rw [hσd]
  have hsre : ∀ y, (s y).re = σ := fun y => by rw [hsσ]; simp
  have hf1 : ∀ n : ℕ, 1 ≤ n → ‖((f n : ℝ) : ℂ)‖ ≤ 1 := fun n hn => by
    rw [Complex.norm_real, Real.norm_of_nonneg (hf01 n hn).1]
    exact (hf01 n hn).2
  have hFt1 : ∀ n, ‖Ft f x n‖ ≤ 1 := fun n => le_trans (norm_Ft_le_W hf01 x n) (W_le_one x n)
  have hGt1 : ∀ n, ‖Gt f x n‖ ≤ 1 := fun n => le_trans (norm_Gt_le_W hf01 x n) (W_le_one x n)
  have hrpow : ∀ (n : ℕ) (e : ℝ), 0 ≤ (n : ℝ) ^ e := fun n e =>
    Real.rpow_nonneg (Nat.cast_nonneg n) e
  -- the series for `F`
  have hF : ∀ z : ℂ, 0 < z.re → F z = LSeries (Ft f x) z := fun z hz => by
    show halaszEulerProduct (fun n => (f n : ℂ)) x z = _
    rw [halaszEulerProduct_eq_dirichletSeries hf1 x hz, LSeries_eq_genDS _ (Ft_zero f x)]
    rfl
  have hFts : ∀ z : ℂ, 0 < z.re → LSeriesSummable (Ft f x) z :=
    fun z hz => summable_of_W _ x (norm_Ft_le_W hf01 x) z hz
  -- `M = F(1+α)`
  obtain ⟨M, hMd⟩ : ∃ M : ℝ, M = ∑' n : ℕ, ‖Ft f x n‖ * (n : ℝ) ^ (-σ) := ⟨_, rfl⟩
  have hbF : Summable (fun n : ℕ => ‖Ft f x n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (summable_W x σ hσ0)
    rw [norm_coeff]
    exact mul_le_mul_of_nonneg_right (norm_Ft_le_W hf01 x n) (hrpow n _)
  have hM0 : 0 ≤ M := hMd ▸ tsum_nonneg fun n => mul_nonneg (norm_nonneg _) (hrpow n _)
  have hMle : M ≤ CW * m := by
    have h1 := hW x hx α hα (by linarith)
    refine le_trans ?_ h1
    rw [hMd, hσd]
    refine tsum_le_tsum (fun n => mul_le_mul_of_nonneg_right (norm_Ft_le_W hf01 x n) (hrpow n _))
      ?_ (summable_W x _ (by linarith))
    rw [← hσd]
    exact hbF.congr fun n => norm_coeff _ _ _
  have hFat : F ((1 + α : ℝ) : ℂ) = (M : ℂ) := by
    rw [← hσd, hF _ (by rwa [Complex.ofReal_re]), LSeries_eq_genDS _ (Ft_zero f x), hMd,
      Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [Ft_zero]
    · rw [npow_real σ hn, Complex.ofReal_mul, ← Ft_ofReal_norm hf01]
  have hFnorm : ‖F ((1 + α : ℝ) : ℂ)‖ = M := by
    rw [hFat, Complex.norm_real, Real.norm_of_nonneg hM0]
  have hFle : ∀ y, ‖F (s y)‖ ≤ M := fun y => by
    rw [hF _ (by rw [hsre]; exact hσ0), LSeries_eq_genDS _ (Ft_zero f x), hsσ,
      genDS_line _ (Ft_zero f x)]
    refine le_trans (norm_tsum_osc_le _ hbF y) (le_of_eq ?_)
    rw [hMd]
    exact tsum_congr fun n => norm_coeff _ _ _
  -- the series for `G`, `L(c)` and `F'`
  have hc0 : cf f x 0 = 0 := by rw [cf, Gt_zero, zero_mul]
  have hbG : Summable (fun n : ℕ => ‖Gt f x n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (summable_W x σ hσ0)
    rw [norm_coeff]
    exact mul_le_mul_of_nonneg_right (norm_Gt_le_W hf01 x n) (hrpow n _)
  have hbc : Summable (fun n : ℕ => ‖cf f x n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      (summable_log_rpow σ hσ1)
    rw [norm_coeff]
    exact mul_le_mul_of_nonneg_right (norm_cf_le hf01 x n) (hrpow n _)
  obtain ⟨bD, hbDd⟩ : ∃ bD : ℕ → ℂ, bD = fun n =>
      LSeries.logMul (Ft f x) n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ) := ⟨_, rfl⟩
  have hlogF : ∀ n : ℕ, ‖LSeries.logMul (Ft f x) n‖ = Real.log n * ‖Ft f x n‖ := fun n => by
    rw [LSeries.logMul, norm_mul, ← Complex.natCast_log, Complex.norm_real,
      Real.norm_of_nonneg (Real.log_natCast_nonneg n)]
  have hbDn : ∀ n : ℕ, ‖bD n‖ = Real.log n * ‖Ft f x n‖ * (n : ℝ) ^ (-σ) := fun n => by
    rw [hbDd]
    show ‖LSeries.logMul (Ft f x) n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ)‖ = _
    rw [norm_coeff, hlogF]
  have hbD : Summable (fun n => ‖bD n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      (summable_log_rpow σ hσ1)
    rw [hbDn]
    refine mul_le_mul_of_nonneg_right ?_ (hrpow n _)
    exact mul_le_of_le_one_right (Real.log_natCast_nonneg n) (hFt1 n)
  have hbD0 : bD 0 = 0 := by
    rw [← norm_eq_zero, hbDn, Nat.cast_zero, Real.log_zero, zero_mul, zero_mul]
  obtain ⟨G, hGd⟩ : ∃ G : ℝ → ℂ, G = fun y =>
      ∑' n, (Gt f x n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ)) * osc y n := ⟨_, rfl⟩
  obtain ⟨Lc, hLd⟩ : ∃ Lc : ℝ → ℂ, Lc = fun y =>
      ∑' n, (cf f x n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ)) * osc y n := ⟨_, rfl⟩
  obtain ⟨D, hDd⟩ : ∃ D : ℝ → ℂ, D = fun y => ∑' n, bD n * osc y n := ⟨_, rfl⟩
  have hGc : Continuous G := hGd ▸ continuous_tsum_osc _ hbG
  have hLcc : Continuous Lc := hLd ▸ continuous_tsum_osc _ hbc
  have hDc : Continuous D := hDd ▸ continuous_tsum_osc _ hbD
  have hGL : ∀ y, LSeries (Gt f x) (s y) = G y := fun y => by
    rw [hGd, LSeries_eq_genDS _ (Gt_zero f x), hsσ, genDS_line _ (Gt_zero f x)]
  have hLL : ∀ y, LSeries (cf f x) (s y) = Lc y := fun y => by
    rw [hLd, LSeries_eq_genDS _ hc0, hsσ, genDS_line _ hc0]
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hderivD : ∀ y, ‖deriv F (s y)‖ = ‖D y‖ := by
    intro y
    have hmem : s y ∈ {z : ℂ | 0 < z.re} := by
      show 0 < (s y).re
      rw [hsre]
      exact hσ0
    have heq : F =ᶠ[𝓝 (s y)] LSeries (Ft f x) :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hmem) fun z hz => hF z hz
    have habs : LSeries.abscissaOfAbsConv (Ft f x) < (s y).re :=
      abscissa_le_of _ 0 (fun u hu => hFts u (by rw [Complex.ofReal_re]; exact hu))
        (by rw [hsre]; exact hσ0)
    have h0 : LSeries.logMul (Ft f x) 0 = 0 := by
      rw [LSeries.logMul, Ft_zero, mul_zero]
    rw [heq.deriv_eq, (LSeries_hasDerivAt habs).deriv, norm_neg, LSeries_eq_genDS _ h0, hsσ,
      genDS_line _ h0, hDd, hbDd]
  have hHbound : ∀ y, ‖LSeries (LSeries.logMul (⇑(Ha f x))) (s y)‖ ≤ 4 * CH := by
    intro y
    refine le_trans (tsum_of_norm_bounded ((hHa f hf hf01 x).1.mul_left 4).hasSum fun n => ?_) ?_
    · rcases eq_or_ne n 0 with rfl | hn
      · rw [LSeries.term_zero, norm_zero]
        exact mul_nonneg (by norm_num) (mul_nonneg (norm_nonneg _) (hrpow 0 _))
      have hn0 : 0 < n := Nat.pos_of_ne_zero hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
      rw [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_natCast_cpow_of_pos hn0, hsre,
        div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg n), LSeries.logMul, norm_mul,
        ← Complex.natCast_log, Complex.norm_real,
        Real.norm_of_nonneg (Real.log_natCast_nonneg n)]
      have h1 := log_le_rpow_quarter n
      have h2 : (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (-σ) ≤ (n : ℝ) ^ (-(3 / 4) : ℝ) := by
        rw [← Real.rpow_add (by linarith)]
        exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      refine le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) (hrpow n _)) ?_
      have e : 4 * (n : ℝ) ^ (1 / 4 : ℝ) * ‖Ha f x n‖ * (n : ℝ) ^ (-σ) =
          4 * (‖Ha f x n‖ * ((n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (-σ))) := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
        (by norm_num)
    · rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (hHa f hf hf01 x).2 (by norm_num)
  have hbound : ∀ y, ‖deriv F (s y)‖ ≤ 4 * CH * ‖G y‖ + M * ‖Lc y‖ := by
    intro y
    have h := deriv_formula hf01 x (hHa f hf hf01 x).1 (s := s y) (by rw [hsre]; exact hσ1)
    have e : deriv F (s y) = -(LSeries (LSeries.logMul (⇑(Ha f x))) (s y)) * G y -
        F (s y) * Lc y := by
      rw [← hGL, ← hLL, hF _ (by rw [hsre]; exact hσ0)]
      exact h
    rw [e]
    refine le_trans (norm_sub_le _ _) ?_
    rw [norm_mul, norm_mul, norm_neg]
    exact add_le_add (mul_le_mul_of_nonneg_right (hHbound y) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (hFle y) (norm_nonneg _))
  -- the three mean squares
  have hnorm : ∀ y, ‖s y‖ ^ 2 = σ ^ 2 + y ^ 2 := fun y => by
    rw [hsσ, Complex.norm_eq_abs, Complex.sq_abs, Complex.normSq_add_mul_I]
  have hden : ∀ y : ℝ, 0 < σ ^ 2 + y ^ 2 := fun y =>
    add_pos_of_pos_of_nonneg (pow_pos hσ0 2) (sq_nonneg y)
  set h : ℝ → ℝ := fun y => ‖deriv F (s y) / s y‖ ^ 2 with hhd
  have hh : ∀ y, h y = ‖deriv F (s y)‖ ^ 2 * (σ ^ 2 + y ^ 2)⁻¹ := fun y => by
    simp only [hhd]
    rw [norm_div, div_pow, hnorm, div_eq_mul_inv]
  have hh0 : ∀ y, 0 ≤ h y := fun y => sq_nonneg _
  set v : ℝ → ℝ := fun y => ‖G y‖ ^ 2 * (σ ^ 2 + y ^ 2)⁻¹ with hvd
  set u : ℝ → ℝ := fun y => ‖Lc y‖ ^ 2 * (σ ^ 2 + y ^ 2)⁻¹ with hud
  have hcauchy := integrable_cauchy σ hσ0
  have hdom : ∀ (E : ℝ → ℂ) (B : ℝ), Continuous E → (∀ y, ‖E y‖ ≤ B) →
      Integrable (fun y => ‖E y‖ ^ 2 * (σ ^ 2 + y ^ 2)⁻¹) := by
    intro E B hE hB
    refine (hcauchy.const_mul (B ^ 2)).mono'
      ((hE.norm.pow 2).aestronglyMeasurable.mul hcauchy.aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (hden y).le))]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hB y) 2)
      (inv_nonneg.mpr (hden y).le)
  have hGmax : ∀ y, ‖G y‖ ≤ ∑' n : ℕ, ‖Gt f x n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ)‖ := fun y => by
    rw [hGd]
    exact norm_tsum_osc_le _ hbG y
  have hLmax : ∀ y, ‖Lc y‖ ≤ ∑' n : ℕ, ‖cf f x n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ)‖ := fun y => by
    rw [hLd]
    exact norm_tsum_osc_le _ hbc y
  have hvint : Integrable v := hdom G _ hGc hGmax
  have huint : Integrable u := hdom Lc _ hLcc hLmax
  have hdcont : Continuous (fun y => deriv F (s y)) := by
    have hFd : DifferentiableOn ℂ F {z : ℂ | 0 < z.re} :=
      halaszEulerProduct_differentiableOn hf1 x
    refine (hFd.analyticOnNhd hopen).deriv.continuousOn.comp_continuous ?_ (fun y => ?_)
    · show Continuous (fun y : ℝ => ((1 + α : ℝ) : ℂ) + (y : ℂ) * Complex.I)
      fun_prop
    · show 0 < (s y).re
      rw [hsre]
      exact hσ0
  have hhint_old : Integrable h := by
    have h1 := hdom (fun y => deriv F (s y))
      (4 * CH * (∑' n : ℕ, ‖Gt f x n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ)‖) +
        M * (∑' n : ℕ, ‖cf f x n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ)‖)) hdcont
      (fun y => le_trans (hbound y) (add_le_add
        (mul_le_mul_of_nonneg_left (hGmax y) (by positivity))
        (mul_le_mul_of_nonneg_left (hLmax y) hM0)))
    exact h1.congr (Eventually.of_forall fun y => (hh y).symm)
  set P : ℝ := (1 - x ^ (-(2 * α))) / (2 * α) with hPd
  -- `∫ u`
  have huQ : ∫ y, u y ≤ 2 * π * (P + CQ) := by
    have hq := hQ f hf01 x α hx hα
    have h1 := plancherel_le (cf f x) hc0 σ (P + CQ) hσ1.le hbc
      (fun N => by rw [hσd]; exact hq.1 N) (by rw [hσd]; exact hq.2)
    simp only [hud, hLd]
    exact h1
  have hu0 : 0 ≤ ∫ y, u y := integral_nonneg fun y =>
    mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (hden y).le)
  -- `∫ v`
  have hvle : ∫ y, v y ≤ Cv * m := by
    obtain ⟨b, hbd⟩ : ∃ b : ℕ → ℂ, b = fun n => Gt f x n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ) :=
      ⟨_, rfl⟩
    have hb0 : b 0 = 0 := by rw [hbd]; simp [Gt_zero]
    have hbs : Summable (fun n => ‖b n‖) := by rw [hbd]; exact hbG
    have hZ := hW x hx (2 * α) (by linarith) (by linarith)
    have hZs := summable_W x (1 + 2 * α) (by linarith)
    have hb2 : ∀ n : ℕ, ‖b n‖ ^ 2 ≤ W x n * (n : ℝ) ^ (-(2 * σ)) := by
      intro n
      rw [hbd]
      show ‖Gt f x n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ)‖ ^ 2 ≤ _
      rw [norm_coeff, mul_pow]
      have h1 : ((n : ℝ) ^ (-σ)) ^ 2 = (n : ℝ) ^ (-(2 * σ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
        congr 1
        push_cast
        ring
      rw [h1]
      refine mul_le_mul_of_nonneg_right ?_ (hrpow n _)
      have h2 : ‖Gt f x n‖ ^ 2 ≤ ‖Gt f x n‖ := by
        rw [sq]
        exact mul_le_of_le_one_left (norm_nonneg _) (hGt1 n)
      exact le_trans h2 (norm_Gt_le_W hf01 x n)
    have hb3 : ∀ n : ℕ, ‖b n‖ ^ 2 ≤ W x n * (n : ℝ) ^ (-(1 + 2 * α)) := by
      intro n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [hb0, norm_zero, W_zero, zero_mul, zero_pow two_ne_zero]
      refine le_trans (hb2 n) (mul_le_mul_of_nonneg_left ?_ (W_nonneg x n))
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
    have hb4 : ∀ n : ℕ, ‖b n‖ ^ 2 * n ≤ W x n * (n : ℝ) ^ (-(1 + 2 * α)) := by
      intro n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [hb0, norm_zero, W_zero, zero_mul, zero_pow two_ne_zero, zero_mul]
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      refine le_trans (mul_le_mul_of_nonneg_right (hb2 n) (Nat.cast_nonneg n)) (le_of_eq ?_)
      have h1 : (n : ℝ) ^ (-(2 * σ)) * (n : ℝ) = (n : ℝ) ^ (-(1 + 2 * α)) := by
        nth_rewrite 2 [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn0]
        congr 1
        rw [hσd]
        ring
      rw [mul_assoc, h1]
    have hbs2 : Summable (fun n => ‖b n‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hb3 hZs
    have hbsn : Summable (fun n : ℕ => ‖b n‖ ^ 2 * n) :=
      Summable.of_nonneg_of_le (fun _ => mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) hb4 hZs
    have hZm : ∑' n : ℕ, W x n * (n : ℝ) ^ (-(1 + 2 * α)) ≤ CW * m := by
      refine le_trans hZ (mul_le_mul_of_nonneg_left (min_le_min le_rfl ?_) hCW.le)
      exact one_div_le_one_div_of_le hα (by linarith)
    have hMV : ∀ c, ∫ y in (c - 1)..(c + 1), ‖G y‖ ^ 2 ≤ K0 * (CW * m + CW * m) := by
      intro c
      have h1 := mv_tsum b hb0 hbs hbs2 hbsn 1 c le_rfl
      have e : G = fun y => ∑' n, b n * osc y n := by rw [hGd, hbd]
      rw [e]
      refine le_trans h1 (mul_le_mul_of_nonneg_left ?_ hK.le)
      rw [one_mul]
      exact add_le_add (le_trans (tsum_le_tsum hb3 hbs2 hZs) hZm)
        (le_trans (tsum_le_tsum hb4 hbsn hZs) hZm)
    have hvle1 : ∀ y, v y ≤ ‖G y‖ ^ 2 / (1 + y ^ 2) := by
      intro y
      simp only [hvd]
      rw [div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) (sq_nonneg _)
      have := one_le_pow₀ (n := 2) hσ1.le
      linarith
    have hpos := unit_bound G hGc _ hMV v hvint hvle1
    have hneg := unit_bound (fun y => G (-y)) (hGc.comp continuous_neg) _ (mv_neg G _ 1 hMV)
      (fun y => v (-y)) hvint.comp_neg (fun y => by
        have := hvle1 (-y)
        rwa [neg_sq] at this)
    rw [integral_split v hvint 0, neg_zero, intervalIntegral.integral_same, add_zero, hCv]
    have e : 16 * K0 * CW * m = 4 * (K0 * (CW * m + CW * m)) + 4 * (K0 * (CW * m + CW * m)) := by
      ring
    rw [e]
    exact add_le_add hneg hpos
  have hv0 : 0 ≤ ∫ y, v y := integral_nonneg fun y =>
    mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (hden y).le)
  have hhint : Integrable (fun y : ℝ => ‖deriv F (s y)‖ ^ 2 * (σ ^ 2 + y ^ 2)⁻¹) :=
    hhint_old.congr (Eventually.of_forall fun y => hh y)
  refine ⟨hhint, ?_⟩
  have hwcont : Continuous (fun y : ℝ => (σ ^ 2 + y ^ 2)⁻¹) := by
    have h1 : Continuous (fun y : ℝ => σ ^ 2 + y ^ 2) := by fun_prop
    exact h1.inv₀ (fun y => (hden y).ne')
  have hw0 : ∀ y, 0 ≤ (σ ^ 2 + y ^ 2)⁻¹ := fun y => inv_nonneg.mpr (hden y).le
  have hsqrtt_cont : Continuous (fun y : ℝ => Real.sqrt ((σ ^ 2 + y ^ 2)⁻¹)) :=
    Real.continuous_sqrt.comp hwcont
  set sf : ℝ → ℝ := fun y => ‖G y‖ * Real.sqrt ((σ ^ 2 + y ^ 2)⁻¹) with hsfdef
  set sg : ℝ → ℝ := fun y => ‖Lc y‖ * Real.sqrt ((σ ^ 2 + y ^ 2)⁻¹) with hsgdef
  have hsf_ae : AEStronglyMeasurable sf volume :=
    (hGc.norm.mul hsqrtt_cont).aestronglyMeasurable
  have hsg_ae : AEStronglyMeasurable sg volume :=
    (hLcc.norm.mul hsqrtt_cont).aestronglyMeasurable
  have hsf0 : ∀ y, 0 ≤ sf y := fun y => mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  have hsg0 : ∀ y, 0 ≤ sg y := fun y => mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  have hsf2 : Integrable (fun y => sf y ^ 2) volume := by
    refine Integrable.congr hvint (Eventually.of_forall fun y => ?_)
    simp only [hsfdef, hvd]
    rw [mul_pow, Real.sq_sqrt (hw0 y)]
  have hsg2 : Integrable (fun y => sg y ^ 2) volume := by
    refine Integrable.congr huint (Eventually.of_forall fun y => ?_)
    simp only [hsgdef, hud]
    rw [mul_pow, Real.sq_sqrt (hw0 y)]
  have hCS := integral_mul_le_sqrt_mul_sqrt hsf_ae hsg_ae hsf0 hsg0 hsf2 hsg2
  have hCSprod : ∫ y : ℝ, sf y * sg y
      = ∫ y : ℝ, ‖G y‖ * ‖Lc y‖ * (σ ^ 2 + y ^ 2)⁻¹ := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [hsfdef, hsgdef]
    calc (‖G y‖ * Real.sqrt ((σ ^ 2 + y ^ 2)⁻¹)) * (‖Lc y‖ * Real.sqrt ((σ ^ 2 + y ^ 2)⁻¹))
        = ‖G y‖ * ‖Lc y‖ * (Real.sqrt ((σ ^ 2 + y ^ 2)⁻¹) * Real.sqrt ((σ ^ 2 + y ^ 2)⁻¹)) := by ring
      _ = ‖G y‖ * ‖Lc y‖ * (σ ^ 2 + y ^ 2)⁻¹ := by rw [Real.mul_self_sqrt (hw0 y)]
  have hCSsq1 : ∫ y : ℝ, sf y ^ 2 = ∫ y : ℝ, v y := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [hsfdef, hvd]
    rw [mul_pow, Real.sq_sqrt (hw0 y)]
  have hCSsq2 : ∫ y : ℝ, sg y ^ 2 = ∫ y : ℝ, u y := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [hsgdef, hud]
    rw [mul_pow, Real.sq_sqrt (hw0 y)]
  rw [hCSprod, hCSsq1, hCSsq2] at hCS
  have hcross_int : Integrable (fun y : ℝ => ‖G y‖ * ‖Lc y‖ * (σ ^ 2 + y ^ 2)⁻¹) volume := by
    refine Integrable.mono' ((hvint.add huint).const_mul (1 / 2)) ?_ ?_
    · exact (((hGc.norm).mul (hLcc.norm)).mul hwcont).aestronglyMeasurable
    · filter_upwards with y
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hw0 y))]
      have h2 : 2 * (‖G y‖ * ‖Lc y‖) ≤ ‖G y‖ ^ 2 + ‖Lc y‖ ^ 2 := by
        have := two_mul_le_add_sq ‖G y‖ ‖Lc y‖
        linarith
      change ‖G y‖ * ‖Lc y‖ * (σ ^ 2 + y ^ 2)⁻¹ ≤ (1 / 2 : ℝ) * (v y + u y)
      have h3 := mul_le_mul_of_nonneg_right h2 (hw0 y)
      have he : (1 / 2 : ℝ) * (v y + u y) =
          (‖G y‖ ^ 2 + ‖Lc y‖ ^ 2) * (σ ^ 2 + y ^ 2)⁻¹ / 2 := by
        simp only [hvd, hud]; ring
      rw [he]
      linarith
  set Bnd : ℝ → ℝ :=
    fun y => (4 * CH * ‖G y‖ + M * ‖Lc y‖) ^ 2 * (σ ^ 2 + y ^ 2)⁻¹ with hBnddef
  have hBnd_cont : Continuous Bnd := by
    simp only [hBnddef]
    exact (((continuous_const.mul hGc.norm).add (continuous_const.mul hLcc.norm)).pow 2).mul hwcont
  have hBnd_bound_int : Integrable (fun y : ℝ =>
      2 * (4 * CH) ^ 2 * v y + 2 * M ^ 2 * u y) volume :=
    (hvint.const_mul (2 * (4 * CH) ^ 2)).add (huint.const_mul (2 * M ^ 2))
  have hBnd_int : Integrable Bnd volume := by
    refine Integrable.mono' hBnd_bound_int hBnd_cont.aestronglyMeasurable ?_
    filter_upwards with y
    have hnn : 0 ≤ Bnd y := by
      show 0 ≤ (4 * CH * ‖G y‖ + M * ‖Lc y‖) ^ 2 * (σ ^ 2 + y ^ 2)⁻¹
      exact mul_nonneg (sq_nonneg _) (hw0 y)
    rw [Real.norm_of_nonneg hnn]
    simp only [hBnddef, hvd, hud]
    have h2 : (4 * CH * ‖G y‖ + M * ‖Lc y‖) ^ 2 ≤
        2 * (4 * CH) ^ 2 * ‖G y‖ ^ 2 + 2 * M ^ 2 * ‖Lc y‖ ^ 2 := by
      nlinarith [sq_nonneg (4 * CH * ‖G y‖ - M * ‖Lc y‖)]
    have h3 := mul_le_mul_of_nonneg_right h2 (hw0 y)
    have e : 2 * (4 * CH) ^ 2 * (‖G y‖ ^ 2 * (σ ^ 2 + y ^ 2)⁻¹) +
        2 * M ^ 2 * (‖Lc y‖ ^ 2 * (σ ^ 2 + y ^ 2)⁻¹) =
        (2 * (4 * CH) ^ 2 * ‖G y‖ ^ 2 + 2 * M ^ 2 * ‖Lc y‖ ^ 2) * (σ ^ 2 + y ^ 2)⁻¹ := by ring
    rw [e]
    exact h3
  have hderiv_le_Bnd : ∀ y, ‖deriv F (s y)‖ ^ 2 * (σ ^ 2 + y ^ 2)⁻¹ ≤ Bnd y := by
    intro y
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hbound y) 2
    exact mul_le_mul_of_nonneg_right h1 (hw0 y)
  have hInt_le_Bnd : (∫ y : ℝ, ‖deriv F (s y)‖ ^ 2 * (σ ^ 2 + y ^ 2)⁻¹) ≤ (∫ y : ℝ, Bnd y) :=
    integral_mono hhint hBnd_int hderiv_le_Bnd
  have hBnd_eq : (∫ y : ℝ, Bnd y) =
      (4 * CH) ^ 2 * (∫ y : ℝ, v y) + M ^ 2 * (∫ y : ℝ, u y) +
        2 * (4 * CH) * M * (∫ y : ℝ, ‖G y‖ * ‖Lc y‖ * (σ ^ 2 + y ^ 2)⁻¹) := by
    have hfun : Bnd = fun y => ((4 * CH) ^ 2 * v y + M ^ 2 * u y) +
        2 * (4 * CH) * M * (‖G y‖ * ‖Lc y‖ * (σ ^ 2 + y ^ 2)⁻¹) := by
      funext y
      simp only [hBnddef, hvd, hud]
      ring
    rw [hfun]
    have hi1 : Integrable (fun y => (4 * CH) ^ 2 * v y) volume := hvint.const_mul _
    have hi2 : Integrable (fun y => M ^ 2 * u y) volume := huint.const_mul _
    have hi12 : Integrable (fun y => (4 * CH) ^ 2 * v y + M ^ 2 * u y) volume := hi1.add hi2
    have hi3 : Integrable (fun y => 2 * (4 * CH) * M * (‖G y‖ * ‖Lc y‖ * (σ ^ 2 + y ^ 2)⁻¹)) volume :=
      hcross_int.const_mul _
    rw [integral_add hi12 hi3, integral_add hi1 hi2]
    rw [integral_mul_left, integral_mul_left, integral_mul_left]
  have hV0 : 0 ≤ ∫ y : ℝ, v y := hv0
  have hU0 : 0 ≤ ∫ y : ℝ, u y := hu0
  have hBnd_le :
      (∫ y : ℝ, Bnd y) ≤
        ((4 * CH) * Real.sqrt (∫ y : ℝ, v y) + M * Real.sqrt (∫ y : ℝ, u y)) ^ 2 := by
    rw [hBnd_eq]
    have hc : ∫ y : ℝ, ‖G y‖ * ‖Lc y‖ * (σ ^ 2 + y ^ 2)⁻¹ ≤
        Real.sqrt (∫ y : ℝ, v y) * Real.sqrt (∫ y : ℝ, u y) := hCS
    have h4CH0 : 0 ≤ 4 * CH := mul_nonneg (by norm_num) hCH.le
    have h2ab : 0 ≤ 2 * (4 * CH) * M :=
      mul_nonneg (mul_nonneg (by norm_num) h4CH0) hM0
    have hc2 := mul_le_mul_of_nonneg_left hc h2ab
    have hsV : Real.sqrt (∫ y : ℝ, v y) ^ 2 = ∫ y : ℝ, v y := Real.sq_sqrt hV0
    have hsU : Real.sqrt (∫ y : ℝ, u y) ^ 2 = ∫ y : ℝ, u y := Real.sq_sqrt hU0
    have e : ((4 * CH) * Real.sqrt (∫ y : ℝ, v y) + M * Real.sqrt (∫ y : ℝ, u y)) ^ 2 =
        (4 * CH) ^ 2 * (∫ y : ℝ, v y) + M ^ 2 * (∫ y : ℝ, u y) +
          2 * (4 * CH) * M * (Real.sqrt (∫ y : ℝ, v y) * Real.sqrt (∫ y : ℝ, u y)) := by
      linear_combination (4 * CH) ^ 2 * hsV + M ^ 2 * hsU
    rw [e]
    linarith [hc2]
  have hsqrt_le :
      Real.sqrt (∫ y : ℝ, ‖deriv F (s y)‖ ^ 2 * (σ ^ 2 + y ^ 2)⁻¹) ≤
        4 * CH * Real.sqrt (∫ y : ℝ, v y) + M * Real.sqrt (∫ y : ℝ, u y) := by
    have h1 : ∫ y : ℝ, ‖deriv F (s y)‖ ^ 2 * (σ ^ 2 + y ^ 2)⁻¹ ≤
        ((4 * CH) * Real.sqrt (∫ y : ℝ, v y) + M * Real.sqrt (∫ y : ℝ, u y)) ^ 2 :=
      le_trans hInt_le_Bnd hBnd_le
    have h2 := Real.sqrt_le_sqrt h1
    have hA0 : 0 ≤ (4 * CH) * Real.sqrt (∫ y : ℝ, v y) +
        M * Real.sqrt (∫ y : ℝ, u y) :=
      add_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) hCH.le) (Real.sqrt_nonneg _))
        (mul_nonneg hM0 (Real.sqrt_nonneg _))
    rw [Real.sqrt_sq hA0] at h2
    exact h2
  have hVle : Real.sqrt (∫ y : ℝ, v y) ≤ Real.sqrt (Cv * m) :=
    Real.sqrt_le_sqrt hvle
  have hUle : Real.sqrt (∫ y : ℝ, u y) ≤ Real.sqrt (2 * Real.pi * (P + CQ)) :=
    Real.sqrt_le_sqrt huQ
  have hP0 : 0 ≤ P := P_nonneg (by linarith) hα
  have hPm : P ≤ m := P_le_m (by linarith) hα
  -- Step B: multiply and bound each term
  have hA : Real.sqrt P * Real.sqrt (∫ y : ℝ, v y) ≤ Real.sqrt Cv * m := by
    have h1 : Real.sqrt P ≤ Real.sqrt m := Real.sqrt_le_sqrt hPm
    have h2 : Real.sqrt (∫ y : ℝ, v y) ≤ Real.sqrt (Cv * m) := hVle
    calc Real.sqrt P * Real.sqrt (∫ y : ℝ, v y)
        ≤ Real.sqrt m * Real.sqrt (Cv * m) :=
          mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = Real.sqrt Cv * m := by
        rw [Real.sqrt_mul hCv0]
        calc Real.sqrt m * (Real.sqrt Cv * Real.sqrt m)
            = Real.sqrt Cv * (Real.sqrt m * Real.sqrt m) := by ring
          _ = Real.sqrt Cv * m := by rw [Real.mul_self_sqrt hm0]
  have hB : Real.sqrt P * Real.sqrt (∫ y : ℝ, u y) ≤
      Real.sqrt (2 * Real.pi) * (P + CQ / 2) := by
    have h1 : Real.sqrt (∫ y : ℝ, u y) ≤ Real.sqrt (2 * Real.pi * (P + CQ)) := hUle
    have h2 : Real.sqrt P * Real.sqrt (2 * Real.pi * (P + CQ)) =
        Real.sqrt (2 * Real.pi) * Real.sqrt (P * (P + CQ)) := by
      rw [Real.sqrt_mul (by positivity : (0:ℝ) ≤ 2 * Real.pi)]
      rw [show Real.sqrt P * (Real.sqrt (2 * Real.pi) * Real.sqrt (P + CQ)) =
          Real.sqrt (2 * Real.pi) * (Real.sqrt P * Real.sqrt (P + CQ)) by ring]
      rw [Real.sqrt_mul hP0]
    have hPP : P * (P + CQ) ≤ (P + CQ / 2) ^ 2 := by
      nlinarith [sq_nonneg (CQ / 2), hP0, hCQ.le]
    have hPplus : 0 ≤ P + CQ / 2 := by linarith [hP0, hCQ.le]
    have h3 : Real.sqrt (P * (P + CQ)) ≤ P + CQ / 2 := by
      refine le_trans (Real.sqrt_le_sqrt hPP) ?_
      rw [Real.sqrt_sq hPplus]
    calc Real.sqrt P * Real.sqrt (∫ y : ℝ, u y)
        ≤ Real.sqrt P * Real.sqrt (2 * Real.pi * (P + CQ)) :=
          mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
      _ = Real.sqrt (2 * Real.pi) * Real.sqrt (P * (P + CQ)) := h2
      _ ≤ Real.sqrt (2 * Real.pi) * (P + CQ / 2) :=
          mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)
  have hFinal :
      Real.sqrt P * (4 * CH * Real.sqrt (∫ y : ℝ, v y) + M * Real.sqrt (∫ y : ℝ, u y)) ≤
        M * Real.sqrt (2 * Real.pi) * P + C * m := by
    have e : Real.sqrt P * (4 * CH * Real.sqrt (∫ y : ℝ, v y) + M * Real.sqrt (∫ y : ℝ, u y))
        = 4 * CH * (Real.sqrt P * Real.sqrt (∫ y : ℝ, v y)) +
          M * (Real.sqrt P * Real.sqrt (∫ y : ℝ, u y)) := by ring
    rw [e]
    have h1 : 4 * CH * (Real.sqrt P * Real.sqrt (∫ y : ℝ, v y)) ≤ 4 * CH * Real.sqrt Cv * m := by
      have h4CH0 : (0:ℝ) ≤ 4 * CH := mul_nonneg (by norm_num) hCH.le
      have := mul_le_mul_of_nonneg_left hA h4CH0
      calc 4 * CH * (Real.sqrt P * Real.sqrt (∫ y : ℝ, v y))
          ≤ 4 * CH * (Real.sqrt Cv * m) := this
        _ = 4 * CH * Real.sqrt Cv * m := by ring
    have h2 : M * (Real.sqrt P * Real.sqrt (∫ y : ℝ, u y)) ≤
        M * (Real.sqrt (2 * Real.pi) * (P + CQ / 2)) :=
      mul_le_mul_of_nonneg_left hB hM0
    have h3 : M * (Real.sqrt (2 * Real.pi) * (P + CQ / 2)) ≤
        M * Real.sqrt (2 * Real.pi) * P + (CW * Real.sqrt (2 * Real.pi) * CQ / 2) * m := by
      have hMle' : M * CQ ≤ CW * m * CQ := mul_le_mul_of_nonneg_right hMle hCQ.le
      have h4 : M * (Real.sqrt (2 * Real.pi) * (P + CQ / 2)) =
          M * Real.sqrt (2 * Real.pi) * P + (M * CQ) * Real.sqrt (2 * Real.pi) / 2 := by ring
      rw [h4]
      have h5 : (M * CQ) * Real.sqrt (2 * Real.pi) / 2 ≤
          (CW * m * CQ) * Real.sqrt (2 * Real.pi) / 2 := by
        have := mul_le_mul_of_nonneg_right hMle' (Real.sqrt_nonneg (2 * Real.pi))
        linarith
      have h6 : (CW * m * CQ) * Real.sqrt (2 * Real.pi) / 2 =
          (CW * Real.sqrt (2 * Real.pi) * CQ / 2) * m := by ring
      linarith
    have hCeq : 4 * CH * Real.sqrt Cv + CW * Real.sqrt (2 * Real.pi) * CQ / 2 = C := hC
    calc 4 * CH * (Real.sqrt P * Real.sqrt (∫ y : ℝ, v y)) +
          M * (Real.sqrt P * Real.sqrt (∫ y : ℝ, u y))
        ≤ 4 * CH * Real.sqrt Cv * m + M * (Real.sqrt (2 * Real.pi) * (P + CQ / 2)) :=
          add_le_add h1 h2
      _ ≤ 4 * CH * Real.sqrt Cv * m +
            (M * Real.sqrt (2 * Real.pi) * P + (CW * Real.sqrt (2 * Real.pi) * CQ / 2) * m) :=
          add_le_add le_rfl h3
      _ = M * Real.sqrt (2 * Real.pi) * P +
            (4 * CH * Real.sqrt Cv + CW * Real.sqrt (2 * Real.pi) * CQ / 2) * m := by ring
      _ = M * Real.sqrt (2 * Real.pi) * P + C * m := by rw [hCeq]
  have hstep : Real.sqrt P * Real.sqrt (∫ y : ℝ, ‖deriv F (s y)‖ ^ 2 * (σ ^ 2 + y ^ 2)⁻¹)
      ≤ Real.sqrt P * (4 * CH * Real.sqrt (∫ y : ℝ, v y) + M * Real.sqrt (∫ y : ℝ, u y)) :=
    mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _)
  have hmain := le_trans hstep hFinal
  have hFnorm' : ‖F ((1 : ℂ) + (α : ℂ))‖ = M := by
    simpa using hFnorm
  simpa [hFnorm', hPdef] using hmain


lemma finite_step_data
    {a : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n) {σ : ℝ} (hσ : 0 < σ) (N : ℕ) :
    Integrable (fun y : ℝ => (∑ n ∈ Finset.Icc 1 N, if (n:ℝ) ≤ y then a n else 0) ^ 2 *
        y ^ (-(1 + 2 * σ))) (volume.restrict (Set.Ioi (0:ℝ))) ∧
    (∫ y in Set.Ioi (0:ℝ),
        (∑ n ∈ Finset.Icc 1 N, if (n:ℝ) ≤ y then a n else 0) ^ 2 * y ^ (-(1 + 2 * σ)))
      = (1 / (2 * σ)) * ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
          a n * a m * (((max n m : ℕ) : ℝ) ^ (-(2 * σ))) := by
  set f : ℕ → ℕ → ℝ → ℝ := fun n m y =>
    (if (n:ℝ) ≤ y then a n else 0) * (if (m:ℝ) ≤ y then a m else 0) * y ^ (-(1 + 2 * σ))
    with hfdef
  have hr : -(1 + 2 * σ) < -1 := by linarith
  have hint : ∀ n ∈ Finset.Icc 1 N, ∀ m ∈ Finset.Icc 1 N,
      IntegrableOn (f n m) (Set.Ioi (0:ℝ)) volume := by
    intro n hn m hm
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    set k : ℕ := max n m with hkdef
    have hk1 : 1 ≤ k := le_trans hn1 (le_max_left n m)
    have hkpos : (0:ℝ) < k := by exact_mod_cast hk1
    have hky : ∀ y : ℝ, (k:ℝ) ≤ y ↔ ((n:ℝ) ≤ y ∧ (m:ℝ) ≤ y) := by
      intro y
      constructor
      · intro h
        exact ⟨le_trans (by exact_mod_cast le_max_left n m) h,
          le_trans (by exact_mod_cast le_max_right n m) h⟩
      · rintro ⟨h1, h2⟩
        rw [hkdef, Nat.cast_max]
        exact max_le h1 h2
    have hEqOn : Set.EqOn (f n m)
        ((Set.Ici (k:ℝ)).indicator (fun y : ℝ => a n * a m * y ^ (-(1 + 2 * σ)))) (Set.Ioi (0:ℝ)) := by
      intro y hy
      by_cases hkk : (k:ℝ) ≤ y
      · have hs : ((n:ℝ) ≤ y ∧ (m:ℝ) ≤ y) := (hky y).mp hkk
        have ind : (Set.Ici (k:ℝ)).indicator (fun y : ℝ => a n * a m * y ^ (-(1 + 2 * σ))) y
            = a n * a m * y ^ (-(1 + 2 * σ)) := by
          rw [Set.indicator_of_mem (by simpa using hkk)]
        rw [ind]
        simp only [hfdef, hs.1, hs.2, if_true]
      · have hnot : ¬ ((n:ℝ) ≤ y ∧ (m:ℝ) ≤ y) := fun hs => hkk ((hky y).mpr hs)
        have ind : (Set.Ici (k:ℝ)).indicator (fun y : ℝ => a n * a m * y ^ (-(1 + 2 * σ))) y = 0 := by
          rw [Set.indicator_of_not_mem (by simpa using hkk)]
        rw [ind]
        simp only [hfdef]
        by_cases hn' : (n:ℝ) ≤ y
        · have hm' : ¬ (m:ℝ) ≤ y := fun hm' => hnot ⟨hn', hm'⟩
          simp [hn', hm']
        · simp [hn']
    have h1 : IntegrableOn (fun y : ℝ => a n * a m * y ^ (-(1 + 2 * σ))) (Set.Ioi (k:ℝ)) volume :=
      (integrableOn_Ioi_rpow_of_lt hr hkpos).const_mul (a n * a m)
    have h2 : IntegrableOn (fun y : ℝ => a n * a m * y ^ (-(1 + 2 * σ))) (Set.Ici (k:ℝ)) volume :=
      h1.congr_set_ae (MeasureTheory.Ioi_ae_eq_Ici (μ := volume) (a := (k:ℝ))).symm
    have h3 : Integrable ((Set.Ici (k:ℝ)).indicator
        (fun y : ℝ => a n * a m * y ^ (-(1 + 2 * σ)))) volume :=
      (integrable_indicator_iff measurableSet_Ici).mpr h2
    exact (h3.integrableOn).congr_fun hEqOn.symm measurableSet_Ioi
  have hterm : ∀ n ∈ Finset.Icc 1 N, ∀ m ∈ Finset.Icc 1 N,
      (∫ y in Set.Ioi (0:ℝ), f n m y)
        = a n * a m * (((max n m : ℕ) : ℝ) ^ (-(2 * σ))) / (2 * σ) := by
    intro n hn m hm
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    set k : ℕ := max n m with hkdef
    have hk1 : 1 ≤ k := le_trans hn1 (le_max_left n m)
    have hkpos : (0:ℝ) < k := by exact_mod_cast hk1
    have hky : ∀ y : ℝ, (k:ℝ) ≤ y ↔ ((n:ℝ) ≤ y ∧ (m:ℝ) ≤ y) := by
      intro y
      constructor
      · intro h
        exact ⟨le_trans (by exact_mod_cast le_max_left n m) h,
          le_trans (by exact_mod_cast le_max_right n m) h⟩
      · rintro ⟨h1, h2⟩
        rw [hkdef, Nat.cast_max]
        exact max_le h1 h2
    have hEqOn : Set.EqOn (f n m)
        ((Set.Ici (k:ℝ)).indicator (fun y : ℝ => a n * a m * y ^ (-(1 + 2 * σ)))) (Set.Ioi (0:ℝ)) := by
      intro y hy
      by_cases hkk : (k:ℝ) ≤ y
      · have hs : ((n:ℝ) ≤ y ∧ (m:ℝ) ≤ y) := (hky y).mp hkk
        have ind : (Set.Ici (k:ℝ)).indicator (fun y : ℝ => a n * a m * y ^ (-(1 + 2 * σ))) y
            = a n * a m * y ^ (-(1 + 2 * σ)) := by
          rw [Set.indicator_of_mem (by simpa using hkk)]
        rw [ind]
        simp only [hfdef, hs.1, hs.2, if_true]
      · have hnot : ¬ ((n:ℝ) ≤ y ∧ (m:ℝ) ≤ y) := fun hs => hkk ((hky y).mpr hs)
        have ind : (Set.Ici (k:ℝ)).indicator (fun y : ℝ => a n * a m * y ^ (-(1 + 2 * σ))) y = 0 := by
          rw [Set.indicator_of_not_mem (by simpa using hkk)]
        rw [ind]
        simp only [hfdef]
        by_cases hn' : (n:ℝ) ≤ y
        · have hm' : ¬ (m:ℝ) ≤ y := fun hm' => hnot ⟨hn', hm'⟩
          simp [hn', hm']
        · simp [hn']
    rw [setIntegral_congr_fun measurableSet_Ioi hEqOn]
    rw [setIntegral_indicator measurableSet_Ici]
    have hset : Set.Ioi (0:ℝ) ∩ Set.Ici (k:ℝ) = Set.Ici (k:ℝ) := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ici]
      constructor
      · intro h; exact h.2
      · intro h; exact ⟨lt_of_lt_of_le hkpos h, h⟩
    rw [hset]
    have hcongr : (∫ y in Set.Ici (k:ℝ), (fun y : ℝ => a n * a m * y ^ (-(1 + 2 * σ))) y)
        = ∫ y in Set.Ioi (k:ℝ), (fun y : ℝ => a n * a m * y ^ (-(1 + 2 * σ))) y := by
      refine setIntegral_congr_set_ae ?_
      exact (MeasureTheory.Ioi_ae_eq_Ici (μ := volume) (a := (k:ℝ))).symm
    rw [hcongr]
    have hpull : (∫ y in Set.Ioi (k:ℝ), a n * a m * y ^ (-(1 + 2 * σ)))
        = (a n * a m) * ∫ y in Set.Ioi (k:ℝ), y ^ (-(1 + 2 * σ)) := by
      rw [← integral_mul_left]
    rw [hpull, integral_Ioi_rpow_of_lt hr hkpos]
    have hexp : -(1 + 2 * σ) + 1 = -(2 * σ) := by ring
    rw [hexp]
    have hne : (2 * σ) ≠ 0 := by linarith
    field_simp
  have hExp : ∀ y : ℝ,
      (∑ n ∈ Finset.Icc 1 N, if (n:ℝ) ≤ y then a n else 0) ^ 2 * y ^ (-(1 + 2 * σ))
        = ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, f n m y := by
    intro y
    rw [sq, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    try refine Finset.sum_congr rfl fun m _ => ?_
    try simp only [hfdef]
    try ring
  have hExpfun : (fun y : ℝ => (∑ n ∈ Finset.Icc 1 N, if (n:ℝ) ≤ y then a n else 0) ^ 2 * y ^ (-(1 + 2 * σ)))
      = fun y => ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, f n m y := by
    funext y
    exact hExp y
  have hInt_sum : Integrable (fun y : ℝ => ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, f n m y)
      (volume.restrict (Set.Ioi (0:ℝ))) := by
    refine integrable_finset_sum _ fun n hn => ?_
    exact integrable_finset_sum _ fun m hm => hint n hn m hm
  have hInt_fun : Integrable (fun y : ℝ => (∑ n ∈ Finset.Icc 1 N, if (n:ℝ) ≤ y then a n else 0) ^ 2 * y ^ (-(1 + 2 * σ)))
      (volume.restrict (Set.Ioi (0:ℝ))) := by
    rw [hExpfun]
    exact hInt_sum
  refine ⟨hInt_fun, ?_⟩
  rw [hExpfun]
  calc (∫ y in Set.Ioi (0:ℝ), ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, f n m y)
      = ∑ n ∈ Finset.Icc 1 N, ∫ y in Set.Ioi (0:ℝ), ∑ m ∈ Finset.Icc 1 N, f n m y := by
        rw [integral_finset_sum]
        intro n hn
        exact integrable_finset_sum _ (fun m hm => hint n hn m hm)
    _ = ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, ∫ y in Set.Ioi (0:ℝ), f n m y := by
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [integral_finset_sum]
        intro m hm
        exact hint n hn m hm
    _ = ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
          a n * a m * (((max n m : ℕ) : ℝ) ^ (-(2 * σ))) / (2 * σ) := by
        refine Finset.sum_congr rfl fun n hn => ?_
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [hterm n hn m hm]
    _ = (1 / (2 * σ)) * ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
          a n * a m * (((max n m : ℕ) : ℝ) ^ (-(2 * σ))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        ring


lemma plancherel_step_identity
    {a : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n) {σ : ℝ} (hσ : 0 < σ)
    (hsum : Summable (fun n => a n * (n:ℝ) ^ (-σ))) :
    ((∫ y in Set.Ioi (0:ℝ),
        (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, a n) ^ 2 * y ^ (-(1 + 2 * σ)))
      = (1 / (2 * Real.pi)) * ∫ y : ℝ,
          ‖∑' n : ℕ, (a n : ℂ) * (((n:ℝ) ^ (-σ) : ℝ) : ℂ) * osc y n‖ ^ 2 * (σ ^ 2 + y ^ 2)⁻¹) ∧
    Integrable (fun y : ℝ => (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, a n) ^ 2 * y ^ (-(1 + 2 * σ)))
      (volume.restrict (Set.Ioi (0:ℝ))) := by
  set c : ℕ → ℂ := fun n => (a n : ℂ) with hcdef
  set b : ℕ → ℂ := fun n => c n * (((n:ℝ) ^ (-σ) : ℝ) : ℂ) with hbdef
  have hb0 : b 0 = 0 := by
    simp only [hbdef, hcdef, Nat.cast_zero]
    rw [Real.zero_rpow (by linarith : (-σ) ≠ 0)]
    simp
  have hb_norm : ∀ n : ℕ, ‖b n‖ = a n * (n:ℝ) ^ (-σ) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hbdef, hcdef, Real.zero_rpow (by linarith : (-σ) ≠ 0)]
    · have hnpos : (0:ℝ) < n := by exact_mod_cast hn
      simp only [hbdef, hcdef]
      rw [norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (ha0 n), Real.norm_of_nonneg (Real.rpow_nonneg hnpos.le _)]
  have hb : Summable (fun n => ‖b n‖) :=
    hsum.congr (fun n => (hb_norm n).symm)
  set g : ℝ → ℂ := fun y => ∑' n, b n * osc y n with hgdef
  set IN : ℕ → ℝ := fun N => ∫ y : ℝ, ‖∑ n ∈ Finset.Icc 1 N, b n * osc y n‖ ^ 2 * (σ ^ 2 + y ^ 2)⁻¹ with hIN
  set Iinf : ℝ := ∫ y : ℝ, ‖g y‖ ^ 2 * (σ ^ 2 + y ^ 2)⁻¹ with hIinf
  have hD : Tendsto IN atTop (𝓝 Iinf) := by
    have hcauchy := integrable_cauchy σ hσ
    set B : ℝ := (∑' n, ‖b n‖) ^ 2 with hB
    have hB0 : 0 ≤ B := by positivity
    have hbound_int : Integrable (fun y : ℝ => B * (σ ^ 2 + y ^ 2)⁻¹) volume :=
      hcauchy.const_mul B
    have hwcont : Continuous (fun y : ℝ => (σ ^ 2 + y ^ 2)⁻¹) := by
      have h1 : Continuous (fun y : ℝ => σ ^ 2 + y ^ 2) := by fun_prop
      exact h1.inv₀ (fun y => by
        exact (add_pos_of_pos_of_nonneg (pow_pos hσ 2) (sq_nonneg y)).ne')
    refine tendsto_integral_of_dominated_convergence (fun y => B * (σ ^ 2 + y ^ 2)⁻¹)
      (fun N => ?_) hbound_int (fun N => ?_) (Eventually.of_forall fun y => ?_)
    · have hcont : Continuous (fun y : ℝ => ‖∑ n ∈ Finset.Icc 1 N, b n * osc y n‖ ^ 2) :=
        (continuous_finset_sum _ (fun n _ => continuous_const.mul (continuous_osc n))).norm.pow 2
      exact (hcont.mul hwcont).aestronglyMeasurable
    · filter_upwards with y
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (by positivity))]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      refine le_trans (norm_sum_le _ _) ?_
      have hsum_le : (∑ n ∈ Finset.Icc 1 N, ‖b n * osc y n‖) ≤ ∑ n ∈ Finset.Icc 1 N, ‖b n‖ := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [norm_mul, norm_osc, mul_one]
      exact le_trans hsum_le (sum_le_tsum _ (fun _ _ => norm_nonneg _) hb)
    · have hlim := tendsto_sum_Icc (fun n => b n * osc y n) (by simp [hb0]) (summable_mul_osc b hb y)
      have hcont : Continuous (fun z : ℂ => ‖z‖ ^ 2 * (σ ^ 2 + y ^ 2)⁻¹) := by
        have h1 : Continuous (fun z : ℂ => ‖z‖ ^ 2) := (Continuous.norm continuous_id).pow 2
        exact h1.mul continuous_const
      exact (hcont.tendsto _).comp hlim
  -- finite identity
  set w : ℕ → ℝ := fun M => (M:ℝ) ^ (-(2 * σ)) with hwdef
  have hIeq : ∀ N : ℕ, IN N = 2 * Real.pi * ((1 / (2 * σ)) *
      ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, a n * a m * w (max n m)) := by
    intro N
    have hpf := plancherel_finite c σ hσ N
    have habel := abel_max c w N
    have habel_re := congrArg Complex.re habel
    have hleft : (∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
        c n * conj (c m) * (w (max n m) : ℂ)).re
        = ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, a n * a m * w (max n m) := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      have : c n * conj (c m) * (w (max n m) : ℂ)
          = (((a n * a m * w (max n m)) : ℝ) : ℂ) := by
        simp only [hcdef, Complex.conj_ofReal]
        push_cast
        ring
      rw [this, Complex.ofReal_re]
    have hright : (↑(‖∑ n ∈ Finset.Icc 1 N, c n‖ ^ 2 * w N +
        ∑ M ∈ Finset.Ico 1 N, ‖∑ n ∈ Finset.Icc 1 M, c n‖ ^ 2 * (w M - w (M + 1))) : ℂ).re
        = ‖∑ n ∈ Finset.Icc 1 N, c n‖ ^ 2 * w N +
        ∑ M ∈ Finset.Ico 1 N, ‖∑ n ∈ Finset.Icc 1 M, c n‖ ^ 2 * (w M - w (M + 1)) := by
      simp only [Complex.ofReal_re]
    have hbracket : (∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, a n * a m * w (max n m))
        = ‖∑ n ∈ Finset.Icc 1 N, c n‖ ^ 2 * w N +
          ∑ M ∈ Finset.Ico 1 N, ‖∑ n ∈ Finset.Icc 1 M, c n‖ ^ 2 * (w M - w (M + 1)) := by
      rw [← hleft, habel_re, hright]
    have hpf' : IN N = Real.pi / σ *
        (‖∑ n ∈ Finset.Icc 1 N, c n‖ ^ 2 * w N +
          ∑ M ∈ Finset.Ico 1 N, ‖∑ n ∈ Finset.Icc 1 M, c n‖ ^ 2 * (w M - w (M + 1))) := by
      have hfun_eq : (fun y : ℝ => ‖∑ n ∈ Finset.Icc 1 N, b n * osc y n‖ ^ 2 * (σ ^ 2 + y ^ 2)⁻¹)
          = fun y => ‖∑ n ∈ Finset.Icc 1 N, c n * (((n:ℝ) ^ (-σ) : ℝ) : ℂ) * osc y n‖ ^ 2 *
              (σ ^ 2 + y ^ 2)⁻¹ := by
        funext y
        have hs : (∑ n ∈ Finset.Icc 1 N, b n * osc y n) =
            ∑ n ∈ Finset.Icc 1 N, c n * (((n:ℝ) ^ (-σ) : ℝ) : ℂ) * osc y n := by
          refine Finset.sum_congr rfl fun n _ => ?_
          simp only [hbdef]
        rw [hs]
      simpa [hIN, hfun_eq, ← hbracket, hwdef] using hpf
    rw [hpf', hbracket]
    field_simp
    ring
  set J : ℕ → ℝ := fun N => (1 / (2 * σ)) *
    ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, a n * a m * w (max n m) with hJ
  have hJ_tendsto : Tendsto J atTop (𝓝 (Iinf / (2 * Real.pi))) := by
    have hπ0 : (0:ℝ) < 2 * Real.pi := by positivity
    have h1 : Tendsto (fun N => IN N / (2 * Real.pi)) atTop (𝓝 (Iinf / (2 * Real.pi))) :=
      hD.div_const _
    have heq : ∀ N, J N = IN N / (2 * Real.pi) := by
      intro N
      rw [hIeq N, hJ]
      field_simp
      ring
    exact h1.congr' (Eventually.of_forall fun N => (heq N).symm)
  set sN : ℕ → ℝ → ℝ := fun N y => ∑ n ∈ Finset.Icc 1 N, if (n:ℝ) ≤ y then a n else 0 with hsN
  set sfull : ℝ → ℝ := fun y => ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, a n with hsfull
  set fN : ℕ → ℝ → ℝ := fun N y => sN N y ^ 2 * y ^ (-(1 + 2 * σ)) with hfN
  set ffull : ℝ → ℝ := fun y => sfull y ^ 2 * y ^ (-(1 + 2 * σ)) with hffull
  have hterm_meas : ∀ n : ℕ, Measurable (fun y : ℝ => if (n:ℝ) ≤ y then a n else 0) :=
    fun n => Measurable.ite measurableSet_Ici measurable_const measurable_const
  have hsN_meas : ∀ N, Measurable (sN N) := fun N =>
    Finset.measurable_sum _ (fun n _ => hterm_meas n)
  have hpow_meas : Measurable (fun y : ℝ => y ^ (-(1 + 2 * σ))) :=
    measurable_id.pow_const _
  have hfN_meas : ∀ N, Measurable (fN N) := fun N =>
    (hsN_meas N).pow_const 2 |>.mul hpow_meas
  have hfN_nonneg_ae : ∀ N, 0 ≤ᵐ[volume.restrict (Set.Ioi (0:ℝ))] fN N := by
    intro N
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with y hy
    exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (le_of_lt hy) _)
  have hJint : ∀ N, (∫ y in Set.Ioi (0:ℝ), fN N y) = J N := by
    intro N
    simpa [fN, sN, hJ, hwdef] using (finite_step_data ha0 hσ N).2
  have hmono_ae : ∀ᵐ y ∂(volume.restrict (Set.Ioi (0:ℝ))),
      Monotone (fun N => ENNReal.ofReal (fN N y)) := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with y hy
    intro N M hNM
    apply ENNReal.ofReal_le_ofReal
    have hsy0 : 0 ≤ sN N y := by
      refine Finset.sum_nonneg fun n _ => ?_
      by_cases h : (n:ℝ) ≤ y
      · simp [h, ha0 n]
      · simp [h]
    have hsum_le : sN N y ≤ sN M y := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hNM) ?_
      intro n hn hnN
      by_cases h : (n:ℝ) ≤ y
      · simp [h, ha0 n]
      · simp [h]
    have hw0 : 0 ≤ y ^ (-(1 + 2 * σ)) := Real.rpow_nonneg (le_of_lt hy) _
    simp only [fN]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hsy0 hsum_le 2) hw0
  have hlim_ae : ∀ᵐ y ∂(volume.restrict (Set.Ioi (0:ℝ))),
      Tendsto (fun N => ENNReal.ofReal (fN N y)) atTop (𝓝 (ENNReal.ofReal (ffull y))) := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with y hy
    have hy0 : 0 < y := hy
    have hfloor0 : 0 ≤ y := le_of_lt hy0
    have hconst : ∀ N ≥ ⌊y⌋₊, fN N y = ffull y := by
      intro N hN
      have hsum_eq : sN N y = sfull y := by
        simp only [sN, sfull]
        rw [← Finset.sum_filter]
        congr 1
        ext n
        simp only [Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨h1, h2⟩, hny⟩
          exact ⟨h1, (Nat.le_floor_iff hfloor0).mpr hny⟩
        · rintro ⟨h1, h2⟩
          exact ⟨⟨h1, le_trans h2 hN⟩, (Nat.le_floor_iff hfloor0).mp h2⟩
      simp only [fN, ffull, hsum_eq]
    have hTr : Tendsto (fun N => fN N y) atTop (𝓝 (ffull y)) :=
      tendsto_atTop_of_eventually_const (i₀ := ⌊y⌋₊) (x := ffull y) (fun N hN => hconst N hN)
    exact ENNReal.tendsto_ofReal hTr
  have hlin_eq : ∀ N, (∫⁻ y, ENNReal.ofReal (fN N y) ∂(volume.restrict (Set.Ioi (0:ℝ))))
      = ENNReal.ofReal (J N) := by
    intro N
    have hIntN : Integrable (fN N) (volume.restrict (Set.Ioi (0:ℝ))) := by
      simpa [fN, sN] using (finite_step_data ha0 hσ N).1
    have hfin : (∫⁻ y, ENNReal.ofReal (fN N y) ∂(volume.restrict (Set.Ioi (0:ℝ)))) < ⊤ := by
      have hh := hIntN.hasFiniteIntegral
      refine lt_of_le_of_lt (le_of_eq ?_) hh
      refine lintegral_congr_ae ?_
      filter_upwards [hfN_nonneg_ae N] with y hy
      rw [← ofReal_norm_eq_enorm, Real.norm_of_nonneg hy]
    have hIntEq := integral_eq_lintegral_of_nonneg_ae (hfN_nonneg_ae N)
      (hfN_meas N).aestronglyMeasurable
    rw [hJint N] at hIntEq
    have hto : (∫⁻ y, ENNReal.ofReal (fN N y) ∂(volume.restrict (Set.Ioi (0:ℝ)))).toReal = J N := by
      rw [← hIntEq]
    have h1 := congrArg ENNReal.ofReal hto
    rw [ENNReal.ofReal_toReal hfin.ne] at h1
    exact h1
  have hlim_lin : Tendsto (fun N => ∫⁻ y, ENNReal.ofReal (fN N y) ∂(volume.restrict (Set.Ioi (0:ℝ))))
      atTop (𝓝 (ENNReal.ofReal (Iinf / (2 * Real.pi)))) := by
    have hlt : Tendsto (fun N => ENNReal.ofReal (J N)) atTop
        (𝓝 (ENNReal.ofReal (Iinf / (2 * Real.pi)))) := ENNReal.tendsto_ofReal hJ_tendsto
    exact hlt.congr' (Eventually.of_forall fun N => (hlin_eq N).symm)
  have hmono_tend := MeasureTheory.lintegral_tendsto_of_tendsto_of_monotone
    (μ := volume.restrict (Set.Ioi (0:ℝ)))
    (f := fun N y => ENNReal.ofReal (fN N y)) (F := fun y => ENNReal.ofReal (ffull y))
    (fun N => (ENNReal.continuous_ofReal.measurable.comp (hfN_meas N)).aemeasurable)
    hmono_ae hlim_ae
  have hlin_full : (∫⁻ y, ENNReal.ofReal (ffull y) ∂(volume.restrict (Set.Ioi (0:ℝ))))
      = ENNReal.ofReal (Iinf / (2 * Real.pi)) := tendsto_nhds_unique hmono_tend hlim_lin
  have hffull_meas : Measurable ffull := by
    have hsf : Measurable sfull := by
      have hsumNat : Measurable (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, a n) :=
        measurable_of_countable _
      have := hsumNat.comp (Nat.measurable_floor (R := ℝ))
      simpa [sfull] using this
    exact (hsf.pow_const 2).mul hpow_meas
  have hffull_nonneg : 0 ≤ᵐ[volume.restrict (Set.Ioi (0:ℝ))] ffull := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with y hy
    exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (le_of_lt hy) _)
  have hreal := integral_eq_lintegral_of_nonneg_ae hffull_nonneg hffull_meas.aestronglyMeasurable
  rw [hlin_full, ENNReal.toReal_ofReal (by positivity)] at hreal
  have hIinf0 : 0 ≤ Iinf := integral_nonneg fun y =>
    mul_nonneg (sq_nonneg _) (by positivity)
  have hffull_int : Integrable ffull (volume.restrict (Set.Ioi (0:ℝ))) := by
    refine ⟨hffull_meas.aestronglyMeasurable, ?_⟩
    change (∫⁻ y, ‖ffull y‖ₑ ∂(volume.restrict (Set.Ioi (0:ℝ)))) < ⊤
    have hEq : (∫⁻ y, ‖ffull y‖ₑ ∂(volume.restrict (Set.Ioi (0:ℝ))))
        = ENNReal.ofReal (Iinf / (2 * Real.pi)) := by
      rw [← hlin_full]
      refine lintegral_congr_ae ?_
      filter_upwards [hffull_nonneg] with y hy
      rw [← ofReal_norm_eq_enorm, Real.norm_of_nonneg hy]
    rw [hEq]
    exact ENNReal.ofReal_lt_top
  refine ⟨?_, ?_⟩
  · rw [show (1 / (2 * Real.pi)) * Iinf = Iinf / (2 * Real.pi) by ring]
    exact hreal
  · exact hffull_int


lemma isMultiplicative_ofReal {f : ℕ → ℝ} (hf : IsMultiplicativeReal f) :
    IsMultiplicative (fun n => (f n : ℂ)) := by
  constructor
  · simp [hf.one]
  · intro m n hm hn hcop
    change (f (m * n) : ℂ) = (f m : ℂ) * (f n : ℂ)
    rw [hf.mul hm hn hcop]
    push_cast
    ring

lemma deriv_eq_tsum
    {f : ℕ → ℝ}
    (hf01 : ∀ n : ℕ, 1 ≤ n → 0 ≤ f n ∧ f n ≤ 1)
    {x α : ℝ} (hx : 3 ≤ x) (hα : 0 < α) (hα1 : α ≤ 1) :
    let σ : ℝ := 1 + α
    let F : ℂ → ℂ := halaszEulerProduct (fun n => (f n : ℂ)) x
    let s : ℝ → ℂ := fun y => ((1 + α : ℝ) : ℂ) + (y : ℂ) * Complex.I
    ∀ y : ℝ, ‖deriv F (s y)‖ =
      ‖∑' n : ℕ, LSeries.logMul (Ft f x) n * (((n:ℝ) ^ (-σ) : ℝ) : ℂ) * osc y n‖ := by
  intro σ F s y
  have hσd : σ = 1 + α := rfl
  have hσ0 : 0 < σ := by linarith
  have hσ1 : 1 < σ := by linarith
  have hsσ : ∀ y : ℝ, s y = (σ : ℂ) + (y : ℂ) * Complex.I := fun y => by rw [hσd]
  have hsre : ∀ y : ℝ, (s y).re = σ := fun y => by rw [hsσ]; simp
  have hf1 : ∀ n : ℕ, 1 ≤ n → ‖((f n : ℝ) : ℂ)‖ ≤ 1 := fun n hn => by
    rw [Complex.norm_real, Real.norm_of_nonneg (hf01 n hn).1]
    exact (hf01 n hn).2
  have hF : ∀ z : ℂ, 0 < z.re → F z = LSeries (Ft f x) z := fun z hz => by
    show halaszEulerProduct (fun n => (f n : ℂ)) x z = _
    rw [halaszEulerProduct_eq_dirichletSeries hf1 x hz, LSeries_eq_genDS _ (Ft_zero f x)]
    rfl
  have hFts : ∀ z : ℂ, 0 < z.re → LSeriesSummable (Ft f x) z :=
    fun z hz => summable_of_W _ x (norm_Ft_le_W hf01 x) z hz
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hmem : s y ∈ {z : ℂ | 0 < z.re} := by
    show 0 < (s y).re
    rw [hsre]
    exact hσ0
  have heq : F =ᶠ[𝓝 (s y)] LSeries (Ft f x) :=
    Filter.eventuallyEq_of_mem (hopen.mem_nhds hmem) fun z hz => hF z hz
  have habs : LSeries.abscissaOfAbsConv (Ft f x) < (s y).re :=
    abscissa_le_of _ 0 (fun u hu => hFts u (by rw [Complex.ofReal_re]; exact hu))
      (by rw [hsre]; exact hσ0)
  have h0 : LSeries.logMul (Ft f x) 0 = 0 := by
    change Complex.log (0:ℕ) * Ft f x 0 = 0
    rw [Ft_zero, mul_zero]
  rw [heq.deriv_eq, (LSeries_hasDerivAt habs).deriv, norm_neg,
    LSeries_eq_genDS _ h0, hsσ, genDS_line _ h0 σ y]


lemma step_plancherel_apply
    {f : ℕ → ℝ} (hf : IsMultiplicativeReal f)
    (hf01 : ∀ n : ℕ, 1 ≤ n → 0 ≤ f n ∧ f n ≤ 1)
    {x α : ℝ} (hx : 3 ≤ x) (hα : 0 < α) (hα1 : α ≤ 1) :
    ((∫ y in Set.Ioi (0:ℝ),
        (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ‖LSeries.logMul (Ft f x) n‖) ^ 2 * y ^ (-(3 + 2 * α)))
      = (1 / (2 * Real.pi)) * ∫ y : ℝ,
          ‖deriv (halaszEulerProduct (fun n => (f n : ℂ)) x) (((1 + α : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2
            * ((1 + α) ^ 2 + y ^ 2)⁻¹) ∧
    Integrable (fun y : ℝ => (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ‖LSeries.logMul (Ft f x) n‖) ^ 2 *
      y ^ (-(3 + 2 * α))) (volume.restrict (Set.Ioi (0:ℝ))) := by
  set a : ℕ → ℝ := fun n => ‖LSeries.logMul (Ft f x) n‖ with hadef
  have ha0 : ∀ n, 0 ≤ a n := fun n => norm_nonneg _
  have hFt1 : ∀ n, ‖Ft f x n‖ ≤ 1 := fun n => le_trans (norm_Ft_le_W hf01 x n) (W_le_one x n)
  have hlog_formula : ∀ n : ℕ, LSeries.logMul (Ft f x) n =
      ((Real.log n : ℝ) : ℂ) * (‖Ft f x n‖ : ℂ) := by
    intro n
    have hcl : Complex.log (n:ℂ) = ((Real.log n : ℝ) : ℂ) := by
      rw [show (n:ℂ) = ((n:ℝ):ℂ) by push_cast; ring]
      exact (Complex.natCast_log).symm
    calc LSeries.logMul (Ft f x) n
        = Complex.log (n:ℂ) * Ft f x n := rfl
      _ = ((Real.log n : ℝ) : ℂ) * Ft f x n := by rw [hcl]
      _ = ((Real.log n : ℝ) : ℂ) * (‖Ft f x n‖ : ℂ) := by
          congr 1
          exact Ft_ofReal_norm hf01 x n
  have hnorm : ∀ n : ℕ, a n = Real.log n * ‖Ft f x n‖ := by
    intro n
    simp only [hadef]
    rw [hlog_formula n, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.log_natCast_nonneg n), Real.norm_of_nonneg (norm_nonneg _)]
  have htoo : ∀ n : ℕ, (a n : ℂ) = LSeries.logMul (Ft f x) n := by
    intro n
    rw [hnorm n]
    conv_rhs => rw [hlog_formula n]
    push_cast
    ring
  have ha_le_log : ∀ n : ℕ, a n ≤ Real.log n := by
    intro n
    rw [hnorm n]
    simpa using mul_le_of_le_one_right (Real.log_natCast_nonneg n) (hFt1 n)
  have hsum : Summable (fun n => a n * (n:ℝ) ^ (-(1 + α))) := by
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (ha0 n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)) ?_
      (summable_log_rpow (1 + α) (by linarith))
    intro n
    exact mul_le_mul_of_nonneg_right (ha_le_log n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hkey_pair := plancherel_step_identity ha0 (show (0:ℝ) < 1 + α by linarith) hsum
  have hkey := hkey_pair.1
  have hkey_int := hkey_pair.2
  have hexp1 : -(1 + 2 * (1 + α)) = -(3 + 2 * α) := by ring
  rw [hexp1] at hkey hkey_int
  have htsum_eq : ∀ y : ℝ,
      (∑' n : ℕ, (a n : ℂ) * (((n:ℝ) ^ (-(1 + α)) : ℝ) : ℂ) * osc y n)
        = (∑' n : ℕ, LSeries.logMul (Ft f x) n * (((n:ℝ) ^ (-(1 + α)) : ℝ) : ℂ) * osc y n) := by
    intro y
    refine tsum_congr fun n => ?_
    rw [htoo n]
  have hderiv := deriv_eq_tsum hf01 hx hα hα1
  refine ⟨?_, ?_⟩
  · rw [hkey]
    congr 1
    apply integral_congr_ae
    filter_upwards with y
    rw [htsum_eq y, ← hderiv y]
  · exact hkey_int


lemma norm_logMul_Ft (f : ℕ → ℝ) (x : ℝ) (n : ℕ) :
    ‖LSeries.logMul (Ft f x) n‖ = Real.log n * ‖Ft f x n‖ := by
  have hcl : Complex.log (n:ℂ) = ((Real.log n : ℝ) : ℂ) := by
    rw [show (n:ℂ) = ((n:ℝ):ℂ) by push_cast; ring]
    exact (Complex.natCast_log).symm
  calc ‖LSeries.logMul (Ft f x) n‖
      = ‖Complex.log (n:ℂ) * Ft f x n‖ := rfl
    _ = ‖((Real.log n : ℝ) : ℂ) * Ft f x n‖ := by rw [hcl]
    _ = ‖((Real.log n : ℝ) : ℂ)‖ * ‖Ft f x n‖ := norm_mul _ _
    _ = Real.log n * ‖Ft f x n‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.log_natCast_nonneg n)]

lemma Ft_eq_of_le {f : ℕ → ℝ} (hf : IsMultiplicativeReal f)
    {x : ℝ} {n : ℕ} (hn : 1 ≤ n) (hnx : (n:ℝ) ≤ x) :
    Ft f x n = ((f n : ℝ) : ℂ) := by
  unfold Ft
  rw [halaszTruncatedFunction_eq_of_le x (isMultiplicative_ofReal hf) hn hnx]

lemma norm_logMul_Ft_eq {f : ℕ → ℝ} (hf : IsMultiplicativeReal f)
    (hf01 : ∀ n : ℕ, 1 ≤ n → 0 ≤ f n ∧ f n ≤ 1)
    {x : ℝ} {n : ℕ} (hn : 1 ≤ n) (hnx : (n:ℝ) ≤ x) :
    ‖LSeries.logMul (Ft f x) n‖ = f n * Real.log n := by
  rw [norm_logMul_Ft, Ft_eq_of_le hf hn hnx, Complex.norm_real,
    Real.norm_of_nonneg (hf01 n hn).1]
  ring

lemma Tfun_meas (f : ℕ → ℝ) :
    Measurable (fun y : ℝ => ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n * Real.log n) := by
  have hsumNat : Measurable (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, f n * Real.log n) :=
    measurable_of_countable _
  exact hsumNat.comp (Nat.measurable_floor (R := ℝ))

lemma Tfun_nonneg {f : ℕ → ℝ} (hf01 : ∀ n : ℕ, 1 ≤ n → 0 ≤ f n ∧ f n ≤ 1) (y : ℝ) :
    0 ≤ ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n * Real.log n := by
  refine Finset.sum_nonneg fun n hn => ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  exact mul_nonneg (hf01 n hn1).1 (Real.log_natCast_nonneg n)

lemma Tfun_le {f : ℕ → ℝ} (hf01 : ∀ n : ℕ, 1 ≤ n → 0 ≤ f n ∧ f n ≤ 1)
    {x y : ℝ} (hx : 3 ≤ x) (hy : y ∈ Set.Ioc (2:ℝ) x) :
    ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n * Real.log n ≤ x * Real.log x := by
  have hy0 : 0 ≤ y := le_of_lt (lt_trans (by norm_num) hy.1)
  have hyx : y ≤ x := hy.2
  have hlogx0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hNx : (⌊y⌋₊ : ℝ) ≤ x := le_trans (Nat.floor_le hy0) hyx
  have h1 : ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n * Real.log n ≤
      ∑ _n ∈ Finset.Icc 1 ⌊y⌋₊, Real.log x := by
    refine Finset.sum_le_sum fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hny : (n:ℝ) ≤ y := by
      have : n ≤ ⌊y⌋₊ := (Finset.mem_Icc.mp hn).2
      exact le_trans (by exact_mod_cast this) (Nat.floor_le hy0)
    have hnlog : Real.log n ≤ Real.log x :=
      Real.log_le_log (by exact_mod_cast hn1) (le_trans hny hyx)
    have hf1 : f n ≤ 1 := (hf01 n hn1).2
    calc f n * Real.log n ≤ 1 * Real.log n :=
          mul_le_mul_of_nonneg_right hf1 (Real.log_natCast_nonneg n)
      _ = Real.log n := one_mul _
      _ ≤ Real.log x := hnlog
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at h1
  exact le_trans h1 (mul_le_mul_of_nonneg_right hNx hlogx0)


lemma abs_integral_mul_le_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun x => f x ^ 2) μ) (hg2 : Integrable (fun x => g x ^ 2) μ) :
    |∫ x, f x * g x ∂μ| ≤
      Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  have hpq : Real.IsConjExponent 2 2 :=
    Real.IsConjExponent.mk (by norm_num) (by norm_num)
  have hf_mem : Memℒp f 2 μ := by
    refine (memℒp_two_iff_integrable_sq_norm hf).mpr ?_
    simpa [Real.norm_eq_abs, sq_abs] using hf2
  have hg_mem : Memℒp g 2 μ := by
    refine (memℒp_two_iff_integrable_sq_norm hg).mpr ?_
    simpa [Real.norm_eq_abs, sq_abs] using hg2
  have hf_mem' : Memℒp f (ENNReal.ofReal 2) μ := by simpa using hf_mem
  have hg_mem' : Memℒp g (ENNReal.ofReal 2) μ := by simpa using hg_mem
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := μ) (p := 2) (q := 2) hpq hf_mem' hg_mem'
  have h1 : |∫ x, f x * g x ∂μ| ≤ ∫ x, |f x * g x| ∂μ :=
    abs_integral_le_integral_abs
  have h2 : ∫ x, |f x * g x| ∂μ = ∫ x, ‖f x‖ * ‖g x‖ ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    calc |f x * g x| = ‖f x * g x‖ := (Real.norm_eq_abs _).symm
      _ = ‖f x‖ * ‖g x‖ := norm_mul _ _
  have h3 : ∀ x, ‖f x‖ ^ (2:ℝ) = f x ^ 2 := by
    intro x
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  have h4 : ∀ x, ‖g x‖ ^ (2:ℝ) = g x ^ 2 := by
    intro x
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  have e1 : ∫ x, ‖f x‖ ^ (2:ℝ) ∂μ = ∫ x, f x ^ 2 ∂μ :=
    integral_congr_ae (Eventually.of_forall h3)
  have e2 : ∫ x, ‖g x‖ ^ (2:ℝ) ∂μ = ∫ x, g x ^ 2 ∂μ :=
    integral_congr_ae (Eventually.of_forall h4)
  rw [e1, e2] at h
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  exact le_trans (le_trans h1 (le_of_eq h2)) h


lemma cs_and_B_bound
    {f : ℕ → ℝ} (hf : IsMultiplicativeReal f)
    (hf01 : ∀ n : ℕ, 1 ≤ n → 0 ≤ f n ∧ f n ≤ 1)
    {x α : ℝ} (hx : 3 ≤ x) (hα : 0 < α) (hα1 : α ≤ 1) :
    (∫ y in Set.Ioc (2:ℝ) x,
        (2 : ℝ) * y ^ (-(2 + 2 * α)) * (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n * Real.log n))
      ≤ 2 * Real.sqrt ((1 - x ^ (-(2 * α))) / (2 * α)) *
          Real.sqrt ((1 / (2 * Real.pi)) * ∫ y : ℝ,
            ‖deriv (halaszEulerProduct (fun n => (f n : ℂ)) x)
              (((1 + α : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 * ((1 + α) ^ 2 + y ^ 2)⁻¹) := by
  set T : ℝ → ℝ := fun y => ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n * Real.log n with hTdef
  set P : ℝ := (1 - x ^ (-(2 * α))) / (2 * α) with hPdef
  set B : ℝ := ∫ y in Set.Ioc (2:ℝ) x, T y ^ 2 * y ^ (-(3 + 2 * α)) with hBdef
  have hTmeas : Measurable T := by rw [hTdef]; exact Tfun_meas f
  have hT0 : ∀ y, 0 ≤ T y := by intro y; rw [hTdef]; exact Tfun_nonneg hf01 y
  set g1 : ℝ → ℝ := fun y => T y * y ^ (-(3 / 2 + α)) with hg1def
  set g2 : ℝ → ℝ := fun y => y ^ (-(1 / 2 + α)) with hg2def
  have hμ : MeasurableSet (Set.Ioc (2:ℝ) x) := measurableSet_Ioc
  haveI : IsFiniteMeasure (volume.restrict (Set.Ioc (2:ℝ) x)) := by
    rw [isFiniteMeasure_restrict, Real.volume_Ioc]
    simp
  have hpow1_meas : Measurable (fun y : ℝ => y ^ (-(3 / 2 + α))) := measurable_id.pow_const _
  have hpow2_meas : Measurable (fun y : ℝ => y ^ (-(1 / 2 + α))) := measurable_id.pow_const _
  have hbdd1 : ∀ y ∈ Set.Ioc (2:ℝ) x, (y ^ (-(3 / 2 + α))) ^ 2 = y ^ (-(3 + 2 * α)) := by
    intro y hy
    have hy0 : 0 < y := lt_trans (by norm_num) hy.1
    rw [sq, ← Real.rpow_add hy0]
    congr 1; ring
  have hbdd2 : ∀ y ∈ Set.Ioc (2:ℝ) x, g2 y ^ 2 = y ^ (-(1 + 2 * α)) := by
    intro y hy
    have hy0 : 0 < y := lt_trans (by norm_num) hy.1
    simp only [hg2def]
    rw [sq, ← Real.rpow_add hy0]
    congr 1; ring
  have hg1_sq_eq : ∀ y ∈ Set.Ioc (2:ℝ) x, g1 y ^ 2 = T y ^ 2 * y ^ (-(3 + 2 * α)) := by
    intro y hy
    simp only [hg1def]
    rw [mul_pow, hbdd1 y hy]
  have hf1_sq_int : Integrable (fun y => g1 y ^ 2) (volume.restrict (Set.Ioc (2:ℝ) x)) := by
    refine Integrable.mono' (integrable_const ((x * Real.log x) ^ 2 * (1 / 8)))
      ((hTmeas.mul hpow1_meas).pow_const 2).aestronglyMeasurable ?_
    filter_upwards [MeasureTheory.ae_restrict_mem hμ] with y hy
    have hy0 : 0 < y := lt_trans (by norm_num) hy.1
    rw [Real.norm_of_nonneg (by positivity)]
    rw [hg1_sq_eq y hy]
    have hTle : T y ≤ x * Real.log x := by rw [hTdef]; exact Tfun_le hf01 hx hy
    have hpowle : y ^ (-(3 + 2 * α)) ≤ (1 / 8 : ℝ) := by
      have h1 : y ^ (-(3 + 2 * α)) ≤ y ^ (-3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [hy.1]) (by linarith)
      have h2 : y ^ (-3 : ℝ) ≤ (2:ℝ) ^ (-3 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) (le_of_lt hy.1) (by norm_num)
      have h3 : (2:ℝ) ^ (-3 : ℝ) = (1 / 8 : ℝ) := by
        rw [show (-3:ℝ) = -((3:ℕ):ℝ) by norm_num, Real.rpow_neg (by norm_num),
          Real.rpow_natCast]
        norm_num
      exact le_trans h1 (le_trans h2 (le_of_eq h3))
    have hTsq : T y ^ 2 ≤ (x * Real.log x) ^ 2 :=
      pow_le_pow_left₀ (hT0 y) hTle 2
    exact mul_le_mul hTsq hpowle (Real.rpow_nonneg hy0.le _) (sq_nonneg _)
  have hg2_sq_int : Integrable (fun y => g2 y ^ 2) (volume.restrict (Set.Ioc (2:ℝ) x)) := by
    refine Integrable.mono' (integrable_const (1 / 2 : ℝ))
      (hpow2_meas.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [MeasureTheory.ae_restrict_mem hμ] with y hy
    have hy0 : 0 < y := lt_trans (by norm_num) hy.1
    rw [Real.norm_of_nonneg (by positivity), hbdd2 y hy]
    have h1 : y ^ (-(1 + 2 * α)) ≤ y ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [hy.1]) (by linarith)
    have h2 : y ^ (-1 : ℝ) ≤ (2:ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) (le_of_lt hy.1) (by norm_num)
    have h3 : (2:ℝ) ^ (-1 : ℝ) = 1 / 2 := by
      rw [show (-1:ℝ) = -((1:ℕ):ℝ) by norm_num, Real.rpow_neg (by norm_num),
        Real.rpow_natCast]
      norm_num
    exact le_trans h1 (le_trans h2 (le_of_eq h3))
  have hBnonneg : 0 ≤ B := by
    rw [hBdef]
    refine MeasureTheory.setIntegral_nonneg hμ fun y hy => ?_
    exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (le_of_lt (lt_trans (by norm_num) hy.1)) _)
  have hL_eq : (∫ y in Set.Ioc (2:ℝ) x,
        (2 : ℝ) * y ^ (-(2 + 2 * α)) * T y)
      = 2 * ∫ y in Set.Ioc (2:ℝ) x, g1 y * g2 y := by
    rw [← integral_mul_left (μ := volume.restrict (Set.Ioc (2:ℝ) x)) (2:ℝ)]
    refine MeasureTheory.setIntegral_congr_fun hμ fun y hy => ?_
    have hy0 : 0 < y := lt_trans (by norm_num) hy.1
    simp only [hg1def, hg2def]
    have hsum : -(3 / 2 + α) + -(1 / 2 + α) = -(2 + 2 * α) := by ring
    have hpow : y ^ (-(3 / 2 + α)) * y ^ (-(1 / 2 + α)) = y ^ (-(2 + 2 * α)) := by
      rw [← Real.rpow_add hy0, hsum]
    rw [← hpow]
    ring
  have hCSb : ∫ y in Set.Ioc (2:ℝ) x, g1 y * g2 y ≤
      Real.sqrt B * Real.sqrt (∫ y in Set.Ioc (2:ℝ) x, g2 y ^ 2) := by
    have h1 := le_trans (le_abs_self (∫ y in Set.Ioc (2:ℝ) x, g1 y * g2 y))
      (abs_integral_mul_le_sqrt
        ((hTmeas.mul hpow1_meas).aestronglyMeasurable) hpow2_meas.aestronglyMeasurable
        hf1_sq_int hg2_sq_int)
    have hBeq : ∫ y in Set.Ioc (2:ℝ) x, g1 y ^ 2 = B := by
      rw [hBdef]
      exact MeasureTheory.setIntegral_congr_fun hμ (fun y hy => hg1_sq_eq y hy)
    rwa [hBeq] at h1
  have hg2_int_le_P : ∫ y in Set.Ioc (2:ℝ) x, g2 y ^ 2 ≤ P := by
    have hval : ∫ y in Set.Ioc (2:ℝ) x, g2 y ^ 2 = ∫ y in (2:ℝ)..x, y ^ (-(1 + 2 * α)) := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      exact MeasureTheory.setIntegral_congr_fun hμ fun y hy => hbdd2 y hy
    rw [hval]
    have hr : ∫ y in (2:ℝ)..x, y ^ (-(1 + 2 * α)) =
        (x ^ (-(2 * α)) - (2:ℝ) ^ (-(2 * α))) / (-(2 * α)) := by
      have hnot : ¬ (-1 : ℝ) < -(1 + 2 * α) := by linarith
      rw [integral_rpow (Or.inr ⟨by linarith, ?_⟩)]
      · congr 1 <;> congr 1 <;> ring
      · rw [Set.uIcc_of_le (by linarith)]
        intro hmem
        have h21 : (2:ℝ) ≤ 0 := hmem.1
        norm_num at h21
    rw [hr, hPdef]
    have h2 : (2:ℝ) ^ (-(2 * α)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    have hxnn : 0 ≤ x ^ (-(2 * α)) := Real.rpow_nonneg (by linarith) _
    have hnum2 : (2:ℝ) ^ (-(2 * α)) - x ^ (-(2 * α)) ≤ 1 - x ^ (-(2 * α)) := by
      linarith
    have hpos2 : 0 < 2 * α := by linarith
    calc (x ^ (-(2 * α)) - (2:ℝ) ^ (-(2 * α))) / (-(2 * α))
        = ((2:ℝ) ^ (-(2 * α)) - x ^ (-(2 * α))) / (2 * α) := by ring
      _ ≤ (1 - x ^ (-(2 * α))) / (2 * α) := div_le_div_of_nonneg_right hnum2 hpos2.le
  have hstep1 : (∫ y in Set.Ioc (2:ℝ) x,
        (2 : ℝ) * y ^ (-(2 + 2 * α)) * T y) ≤ 2 * Real.sqrt P * Real.sqrt B := by
    rw [hL_eq]
    have hP0 : 0 ≤ Real.sqrt P := Real.sqrt_nonneg _
    have hB0 : 0 ≤ Real.sqrt B := Real.sqrt_nonneg _
    have h2 : ∫ y in Set.Ioc (2:ℝ) x, g1 y * g2 y ≤ Real.sqrt B * Real.sqrt P := by
      exact le_trans hCSb (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hg2_int_le_P) hB0)
    calc 2 * ∫ y in Set.Ioc (2:ℝ) x, g1 y * g2 y
        ≤ 2 * (Real.sqrt B * Real.sqrt P) := mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = 2 * Real.sqrt P * Real.sqrt B := by ring
  have hTeq : ∀ y ∈ Set.Ioc (2:ℝ) x, T y =
      ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ‖LSeries.logMul (Ft f x) n‖ := by
    intro y hy
    rw [hTdef]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hny : (n:ℝ) ≤ x := by
      have h1 : n ≤ ⌊y⌋₊ := (Finset.mem_Icc.mp hn).2
      have h2 : ⌊y⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono hy.2
      have h3 : n ≤ ⌊x⌋₊ := le_trans h1 h2
      exact le_trans (by exact_mod_cast h3) (Nat.floor_le (by linarith))
    rw [norm_logMul_Ft_eq hf hf01 hn1 hny]
  have hE := step_plancherel_apply hf hf01 hx hα hα1
  have hB_le_E : B ≤ ∫ y in Set.Ioi (0:ℝ),
      (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ‖LSeries.logMul (Ft f x) n‖) ^ 2 * y ^ (-(3 + 2 * α)) := by
    rw [hBdef]
    have hcongr : (∫ y in Set.Ioc (2:ℝ) x, T y ^ 2 * y ^ (-(3 + 2 * α)))
        = ∫ y in Set.Ioc (2:ℝ) x,
            (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ‖LSeries.logMul (Ft f x) n‖) ^ 2 * y ^ (-(3 + 2 * α)) := by
      exact MeasureTheory.setIntegral_congr_fun hμ fun y hy => by rw [hTeq y hy]
    rw [hcongr]
    refine MeasureTheory.setIntegral_mono_set hE.2 ?_ ?_
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with y hy
      exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (le_of_lt hy) _)
    · filter_upwards with y hy
      exact (by linarith [hy.1] : (0:ℝ) < y)
  have hB_le_E' : B ≤ (1 / (2 * Real.pi)) * ∫ y : ℝ,
      ‖deriv (halaszEulerProduct (fun n => (f n : ℂ)) x)
        (((1 + α : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 * ((1 + α) ^ 2 + y ^ 2)⁻¹ := by
    rw [← hE.1]
    exact hB_le_E
  have hsqrtB : Real.sqrt B ≤ Real.sqrt ((1 / (2 * Real.pi)) * ∫ y : ℝ,
      ‖deriv (halaszEulerProduct (fun n => (f n : ℂ)) x)
        (((1 + α : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 * ((1 + α) ^ 2 + y ^ 2)⁻¹) :=
    Real.sqrt_le_sqrt hB_le_E'
  exact le_trans hstep1 (mul_le_mul_of_nonneg_left hsqrtB
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))


lemma neg_log_log_two_le_one : -Real.log (Real.log 2) ≤ 1 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlt : (Real.log 2)⁻¹ < Real.exp 1 := by
    have h2 : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have he : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    rw [inv_lt_iff_one_lt_mul₀ hlog2]
    nlinarith
  have hinvpos : 0 < (Real.log 2)⁻¹ := inv_pos.mpr hlog2
  have hlog : Real.log (Real.log 2)⁻¹ < 1 :=
    (Real.log_lt_iff_lt_exp hinvpos).mpr hlt
  rw [Real.log_inv] at hlog
  linarith

lemma norm_eulerProduct_le {f : ℕ → ℝ}
    (hf01 : ∀ n : ℕ, 1 ≤ n → 0 ≤ f n ∧ f n ≤ 1)
    {x α : ℝ} (hx : 3 ≤ x) (hα : 0 < α) (hα2 : α ≤ 2) :
    ‖halaszEulerProduct (fun n => (f n : ℂ)) x ((1 + α : ℝ) : ℂ)‖ ≤
      ∑' n : ℕ, W x n * (n:ℝ) ^ (-(1 + α)) := by
  have hσ0 : 0 < 1 + α := by linarith
  have hf1 : ∀ n : ℕ, 1 ≤ n → ‖(f n : ℂ)‖ ≤ 1 := fun n hn => by
    rw [Complex.norm_real, Real.norm_of_nonneg (hf01 n hn).1]
    exact (hf01 n hn).2
  have hFz : halaszEulerProduct (fun n => (f n : ℂ)) x ((1 + α : ℝ) : ℂ)
      = LSeries (Ft f x) ((1 + α : ℝ) : ℂ) := by
    rw [halaszEulerProduct_eq_dirichletSeries hf1 x (by
      rw [Complex.ofReal_re]; linarith), LSeries_eq_genDS _ (Ft_zero f x)]
    rfl
  have hterm_norm : ∀ n : ℕ, ‖Ft f x n * halaszNPow n ((1 + α : ℝ) : ℂ)‖
      = ‖Ft f x n‖ * (n:ℝ) ^ (-(1 + α)) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Ft_zero, halaszNPow_zero, W_zero]
    · rw [norm_mul, npow_real (1 + α) (Nat.ne_of_gt hn), Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  have hsumW : Summable (fun n : ℕ => W x n * (n:ℝ) ^ (-(1 + α))) :=
    summable_W x (1 + α) hσ0
  have hsum_norm : Summable (fun n : ℕ => ‖Ft f x n * halaszNPow n ((1 + α : ℝ) : ℂ)‖) := by
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) ?_ hsumW
    intro n
    rw [hterm_norm n]
    exact mul_le_mul_of_nonneg_right (norm_Ft_le_W hf01 x n)
      (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  rw [hFz, LSeries_eq_genDS _ (Ft_zero f x)]
  calc ‖∑' n : ℕ, Ft f x n * halaszNPow n ((1 + α : ℝ) : ℂ)‖
      ≤ ∑' n : ℕ, ‖Ft f x n * halaszNPow n ((1 + α : ℝ) : ℂ)‖ :=
        norm_tsum_le_tsum_norm hsum_norm
    _ = ∑' n : ℕ, ‖Ft f x n‖ * (n:ℝ) ^ (-(1 + α)) := by
        exact tsum_congr hterm_norm
    _ ≤ ∑' n : ℕ, W x n * (n:ℝ) ^ (-(1 + α)) := by
        refine tsum_le_tsum (fun n => ?_) ?_ hsumW
        · exact mul_le_mul_of_nonneg_right (norm_Ft_le_W hf01 x n)
            (Real.rpow_nonneg (Nat.cast_nonneg n) _)
        · refine Summable.of_nonneg_of_le
            (fun n => mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)) ?_ hsumW
          intro n
          exact mul_le_mul_of_nonneg_right (norm_Ft_le_W hf01 x n)
            (Real.rpow_nonneg (Nat.cast_nonneg n) _)


set_option maxHeartbeats 2000000 in
lemma step_37_bound {f : ℕ → ℝ}
    (hf01 : ∀ n : ℕ, 1 ≤ n → 0 ≤ f n ∧ f n ≤ 1)
    {x : ℝ} (hx : 3 ≤ x) :
    (∫ y in (2:ℝ)..x, (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n) / y ^ 2)
      ≤ (∫ α in (0:ℝ)..1, ∫ y in Set.Ioc (2:ℝ) x,
            (2:ℝ) * y ^ (-(2 + 2 * α)) * (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n * Real.log n))
        + 2 * (Real.log (Real.log x) + 1) := by
  set S : ℝ → ℝ := fun y => ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n with hSdef
  set T : ℝ → ℝ := fun y => ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n * Real.log n with hTdef
  set G : ℝ → ℝ → ℝ := fun α y => (2:ℝ) * y ^ (-(2 + 2 * α)) * T y with hGdef
  set Psi : ℝ → ℝ := fun y => ∫ α in (0:ℝ)..1, G α y with hPsdef
  set E1 : ℝ → ℝ := fun y => 1 / y ^ 3 with hE1def
  set E2 : ℝ → ℝ := fun y => 1 / (y * Real.log y) with hE2def
  have hloglog0 : 0 ≤ Real.log (Real.log x) :=
    Real.log_nonneg (one_le_log_of_three_le hx)
  have hμ : MeasurableSet (Set.Ioc (2:ℝ) x) := measurableSet_Ioc
  haveI : IsFiniteMeasure (volume.restrict (Set.Ioc (2:ℝ) x)) := by
    rw [isFiniteMeasure_restrict, Real.volume_Ioc]; simp
  have hS_meas : Measurable S := by
    have : Measurable (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, f n) := measurable_of_countable _
    rw [hSdef]; exact this.comp (Nat.measurable_floor (R := ℝ))
  have hT_meas : Measurable T := by rw [hTdef]; exact Tfun_meas f
  have hS_nonneg : ∀ y, 0 ≤ S y := by
    intro y; rw [hSdef]; exact Finset.sum_nonneg fun n hn => (hf01 n (Finset.mem_Icc.mp hn).1).1
  have hS_le : ∀ y ∈ Set.Ioc (2:ℝ) x, S y ≤ x := by
    intro y hy
    rw [hSdef]
    calc ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n ≤ ∑ _n ∈ Finset.Icc 1 ⌊y⌋₊, (1:ℝ) :=
          Finset.sum_le_sum fun n hn => (hf01 n (Finset.mem_Icc.mp hn).1).2
      _ = (⌊y⌋₊ : ℝ) := by simp
      _ ≤ x := le_trans (Nat.floor_le (by linarith [hy.1])) hy.2
  have hG_meas : Measurable (fun p : ℝ × ℝ => G p.1 p.2) := by
    have hexp : Measurable (fun p : ℝ × ℝ => -(2 + 2 * p.1)) := by fun_prop
    have hpow : Measurable (fun p : ℝ × ℝ => p.2 ^ (-(2 + 2 * p.1))) := by
      simpa using measurable_snd.pow hexp
    have hTm : Measurable (fun p : ℝ × ℝ => T p.2) := hT_meas.comp measurable_snd
    simp only [hGdef]
    exact (measurable_const.mul hpow).mul hTm
  have hG_sw_meas : Measurable (fun p : ℝ × ℝ => G p.2 p.1) :=
    hG_meas.comp measurable_swap
  have hG_bound : ∀ α ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Ioc (2:ℝ) x,
      |G α y| ≤ x * Real.log x / 2 := by
    intro α hα y hy
    have hy2 : (2:ℝ) < y := hy.1
    have hy0 : 0 < y := by linarith
    have hG0 : 0 ≤ G α y := by
      simp only [hGdef]
      exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hy0.le _))
        (by rw [hTdef]; exact Tfun_nonneg hf01 y)
    rw [abs_of_nonneg hG0]
    have hTle : T y ≤ x * Real.log x := by rw [hTdef]; exact Tfun_le hf01 hx hy
    have hpowle : y ^ (-(2 + 2 * α)) ≤ (1 / 4 : ℝ) := by
      have h1 : y ^ (-(2 + 2 * α)) ≤ y ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [hy2]) (by linarith [hα.1])
      have h2 : y ^ (-2 : ℝ) ≤ (2:ℝ) ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) (le_of_lt hy2) (by norm_num)
      have h3 : (2:ℝ) ^ (-2 : ℝ) = (1 / 4 : ℝ) := by
        rw [show (-2:ℝ) = -((2:ℕ):ℝ) by norm_num, Real.rpow_neg (by norm_num),
          Real.rpow_natCast]; norm_num
      exact le_trans h1 (le_trans h2 (le_of_eq h3))
    calc G α y = 2 * y ^ (-(2 + 2 * α)) * T y := rfl
      _ ≤ 2 * (1 / 4) * (x * Real.log x) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hpowle (by norm_num)) hTle
            (by rw [hTdef]; exact Tfun_nonneg hf01 y) (by norm_num)
      _ = x * Real.log x / 2 := by ring
  have hpt : ∀ y ∈ Set.Ioc (2:ℝ) x, S y / y ^ 2 ≤ Psi y + E1 y + E2 y := by
    intro y hy
    have hy2 : (2:ℝ) ≤ y := le_of_lt hy.1
    have hsp := step_pointwise f hf01 hy2
    have hsum_eq : (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n) = S y := by rw [hSdef]
    have hT_eq : (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n * Real.log n) = T y := by rw [hTdef]
    rw [hsum_eq, hT_eq] at hsp
    have hint_eq : (∫ α in (0:ℝ)..1, (2 / y ^ (2 + 2 * α)) * T y)
        = Psi y := by
      rw [hPsdef]
      refine intervalIntegral.integral_congr fun α _ => ?_
      have hy0 : 0 < y := by linarith
      simp only [hGdef]
      rw [Real.rpow_neg hy0.le, div_eq_mul_inv]
    rw [← hint_eq]
    simpa only [hE1def, hE2def] using hsp
  have hFy_int : Integrable (fun y => S y / y ^ 2) (volume.restrict (Set.Ioc (2:ℝ) x)) := by
    have hcont : ContinuousOn (fun y : ℝ => (y ^ 2)⁻¹) (Set.Ioc (2:ℝ) x) := by
      refine ContinuousOn.inv₀ (continuousOn_id.pow 2) ?_
      intro y hy
      exact pow_ne_zero 2 (by linarith [hy.1])
    have hae : AEStronglyMeasurable (fun y : ℝ => S y / y ^ 2)
        (volume.restrict (Set.Ioc (2:ℝ) x)) := by
      have h1 : AEStronglyMeasurable (fun y : ℝ => (y ^ 2)⁻¹)
          (volume.restrict (Set.Ioc (2:ℝ) x)) := hcont.aestronglyMeasurable hμ
      have h2 := hS_meas.aestronglyMeasurable.mul h1
      refine h2.congr (Eventually.of_forall fun y => ?_)
      simp only [Pi.mul_apply, div_eq_mul_inv]
    refine Integrable.mono' (integrable_const (x / 4)) hae ?_
    filter_upwards [MeasureTheory.ae_restrict_mem hμ] with y hy
    have hy0 : 0 < y := by linarith [hy.1]
    have hnonneg : 0 ≤ S y / y ^ 2 := div_nonneg (hS_nonneg y) (by positivity)
    rw [Real.norm_of_nonneg hnonneg]
    have hy2 : (4:ℝ) ≤ y ^ 2 := by nlinarith [hy.1]
    have hb : S y / y ^ 2 ≤ x / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 4)]
      nlinarith [hS_le y hy, hS_nonneg y, hy2]
    exact le_trans hb (by norm_num)
  have hPsi_ae : AEStronglyMeasurable Psi (volume.restrict (Set.Ioc (2:ℝ) x)) := by
    have huncurry : StronglyMeasurable (fun p : ℝ × ℝ => G p.2 p.1) :=
      hG_sw_meas.stronglyMeasurable
    have hstrong : StronglyMeasurable
        (fun y : ℝ => ∫ α, G α y ∂(volume.restrict (Set.Ioc (0:ℝ) 1))) :=
      StronglyMeasurable.integral_prod_right
        (ν := volume.restrict (Set.Ioc (0:ℝ) 1))
        (f := fun y α => G α y) huncurry
    refine hstrong.aestronglyMeasurable.congr (Eventually.of_forall fun y => ?_)
    rw [hPsdef]
    exact (intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)).symm
  have hPsi_int : Integrable Psi (volume.restrict (Set.Ioc (2:ℝ) x)) := by
    refine Integrable.mono' (integrable_const (x * Real.log x / 2)) hPsi_ae ?_
    filter_upwards [MeasureTheory.ae_restrict_mem hμ] with y hy
    have hy0 : 0 < y := by linarith [hy.1]
    have hnonneg : 0 ≤ Psi y := by
      rw [hPsdef]
      refine intervalIntegral.integral_nonneg (by norm_num) fun α _ => ?_
      simp only [hGdef]
      exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hy0.le _))
        (by rw [hTdef]; exact Tfun_nonneg hf01 y)
    rw [Real.norm_of_nonneg hnonneg]
    have hle : ∀ α ∈ Set.Icc (0:ℝ) 1, G α y ≤ x * Real.log x / 2 := by
      intro α hα
      have h := hG_bound α hα y hy
      rw [abs_of_nonneg (by
        simp only [hGdef]
        exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hy0.le _))
          (by rw [hTdef]; exact Tfun_nonneg hf01 y))] at h
      exact h
    have hcontα : Continuous (fun α : ℝ => G α y) := by
      have hfun : (fun α : ℝ => G α y) =
          fun α => (2:ℝ) * Real.exp ((-(2 + 2 * α)) * Real.log y) * T y := by
        funext α
        simp only [hGdef]
        rw [Real.rpow_def_of_pos hy0]
        ring_nf
      rw [hfun]; fun_prop
    have hintα : IntervalIntegrable (fun α : ℝ => G α y) volume (0:ℝ) 1 :=
      hcontα.intervalIntegrable 0 1
    rw [hPsdef]
    have := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1) hintα
      (intervalIntegral.intervalIntegrable_const _) hle
    simpa using this
  have hE1_int : Integrable E1 (volume.restrict (Set.Ioc (2:ℝ) x)) := by
    have hc : ContinuousOn E1 (Set.Ioc (2:ℝ) x) := by
      rw [hE1def]
      refine continuousOn_const.div (continuousOn_id.pow 3) ?_
      intro y hy
      exact pow_ne_zero 3 (by linarith [hy.1])
    refine Integrable.mono' (integrable_const (1 / 8 : ℝ))
      (hc.aestronglyMeasurable hμ) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem hμ] with y hy
    have hy2 : (2:ℝ) < y := hy.1
    have h0 : 0 ≤ E1 y := by rw [hE1def]; positivity
    rw [Real.norm_of_nonneg h0]
    rw [hE1def, div_le_div_iff₀ (by positivity : (0:ℝ) < y ^ 3) (by norm_num : (0:ℝ) < 8)]
    have h2le : (2:ℝ) ≤ y := le_of_lt hy2
    have hcube : (2:ℝ) ^ 3 ≤ y ^ 3 := pow_le_pow_left₀ (by norm_num) h2le 3
    norm_num at hcube
    nlinarith
  have hE2_int : Integrable E2 (volume.restrict (Set.Ioc (2:ℝ) x)) := by
    have hlog2pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hc : ContinuousOn E2 (Set.Ioc (2:ℝ) x) := by
      rw [hE2def]
      refine continuousOn_const.div (continuousOn_id.mul ?_) ?_
      · refine ContinuousOn.mono Real.continuousOn_log ?_
        intro y hy
        have hy2 : (2:ℝ) < y := hy.1
        intro h
        rw [h] at hy2
        norm_num at hy2
      · intro y hy
        exact mul_ne_zero (by linarith [hy.1]) (Real.log_pos (by linarith [hy.1])).ne'
    refine Integrable.mono' (integrable_const (1 / (2 * Real.log 2)))
      (hc.aestronglyMeasurable hμ) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem hμ] with y hy
    have hy2 : (2:ℝ) < y := hy.1
    have hy0 : 0 < y := by linarith
    have hylog : 0 < y * Real.log y :=
      mul_pos hy0 (Real.log_pos (by linarith))
    have h0 : 0 ≤ E2 y := by rw [hE2def]; exact div_nonneg zero_le_one hylog.le
    rw [Real.norm_of_nonneg h0]
    rw [hE2def, div_le_div_iff₀ hylog (by positivity : (0:ℝ) < 2 * Real.log 2)]
    have hlogle : Real.log 2 ≤ Real.log y := Real.log_le_log (by norm_num) (le_of_lt hy2)
    have hprod : 2 * Real.log 2 ≤ y * Real.log y := by
      have h2y : (2:ℝ) ≤ y := le_of_lt hy2
      nlinarith [hlog2pos, hlogle]
    nlinarith
  set Ry : ℝ → ℝ := fun y => Psi y + E1 y + E2 y with hRydef
  have hRy_int : Integrable Ry (volume.restrict (Set.Ioc (2:ℝ) x)) := by
    have h := (hPsi_int.add hE1_int).add hE2_int
    simpa only [hRydef, Pi.add_apply] using h
  have hmono := MeasureTheory.setIntegral_mono_on hFy_int hRy_int hμ hpt
  have hLHS : (∫ y in Set.Ioc (2:ℝ) x, S y / y ^ 2)
      = ∫ y in (2:ℝ)..x, S y / y ^ 2 :=
    (intervalIntegral.integral_of_le (by linarith : (2:ℝ) ≤ x)).symm
  have hRHS_split : (∫ y in Set.Ioc (2:ℝ) x, Ry y)
      = (∫ y in Set.Ioc (2:ℝ) x, Psi y)
        + (∫ y in Set.Ioc (2:ℝ) x, E1 y)
        + (∫ y in Set.Ioc (2:ℝ) x, E2 y) := by
    rw [hRydef]
    have hi12 : Integrable (fun y => Psi y + E1 y) (volume.restrict (Set.Ioc (2:ℝ) x)) := by
      simpa [Pi.add_apply] using hPsi_int.add hE1_int
    change (∫ y in Set.Ioc (2:ℝ) x, (fun y => Psi y + E1 y) y + E2 y)
        = (∫ y in Set.Ioc (2:ℝ) x, Psi y) + (∫ y in Set.Ioc (2:ℝ) x, E1 y)
          + (∫ y in Set.Ioc (2:ℝ) x, E2 y)
    rw [integral_add (f := fun y => Psi y + E1 y) (g := E2) hi12 hE2_int]
    have := integral_add (f := Psi) (g := E1) hPsi_int hE1_int
    rw [this]
  have he1_le : (∫ y in Set.Ioc (2:ℝ) x, E1 y) ≤ 1 := by
    rw [hE1def]
    rw [← intervalIntegral.integral_of_le (by linarith : (2:ℝ) ≤ x)]
    rw [integral_inv_cube (by linarith)]
    have hx2 : 0 ≤ 1 / (2 * x ^ 2) := by positivity
    linarith
  have he2_le : (∫ y in Set.Ioc (2:ℝ) x, E2 y) ≤ Real.log (Real.log x) + 1 := by
    rw [hE2def]
    rw [← intervalIntegral.integral_of_le (by linarith : (2:ℝ) ≤ x)]
    rw [integral_inv_mul_log (by linarith)]
    have := neg_log_log_two_le_one
    linarith
  set ν : Measure ℝ := volume.restrict (Set.Ioc (0:ℝ) 1) with hνdef
  haveI : IsFiniteMeasure ν := by
    rw [hνdef, isFiniteMeasure_restrict, Real.volume_Ioc]; simp
  have hCurry_int : Integrable (Function.uncurry (fun y α => G α y))
      ((volume.restrict (Set.Ioc (2:ℝ) x)).prod ν) := by
    refine Integrable.mono' (integrable_const (x * Real.log x / 2))
      hG_sw_meas.aestronglyMeasurable ?_
    rw [hνdef, Measure.prod_restrict]
    filter_upwards [MeasureTheory.ae_restrict_mem (hμ.prod measurableSet_Ioc)] with p hp
    have h1 := hG_bound p.2 ⟨le_of_lt hp.2.1, hp.2.2⟩ p.1 hp.1
    have h0 : 0 ≤ G p.2 p.1 := by
      have hy0 : 0 < p.1 := by linarith [hp.1.1]
      simp only [hGdef]
      exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hy0.le _))
        (by rw [hTdef]; exact Tfun_nonneg hf01 p.1)
    have h1' : G p.2 p.1 ≤ x * Real.log x / 2 := by
      simpa [abs_of_nonneg h0] using h1
    change ‖G p.2 p.1‖ ≤ x * Real.log x / 2
    rw [Real.norm_of_nonneg h0]
    exact h1'
  have hFub := MeasureTheory.integral_integral_swap
    (μ := volume.restrict (Set.Ioc (2:ℝ) x)) (ν := ν)
    (f := fun y α => G α y) hCurry_int
  have hFub_eq : (∫ y in Set.Ioc (2:ℝ) x, Psi y)
      = ∫ α in (0:ℝ)..1, ∫ y in Set.Ioc (2:ℝ) x, G α y := by
    have h1 : (∫ y in Set.Ioc (2:ℝ) x, Psi y)
        = ∫ y, (∫ α, G α y ∂ν) ∂(volume.restrict (Set.Ioc (2:ℝ) x)) := by
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      rw [hPsdef]
      exact intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)
    rw [h1, hFub]
    change (∫ α in Set.Ioc (0:ℝ) 1, ∫ y in Set.Ioc (2:ℝ) x, G α y)
        = ∫ α in (0:ℝ)..1, ∫ y in Set.Ioc (2:ℝ) x, G α y
    exact (intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)).symm
  have hstep := le_trans hmono (le_of_eq hRHS_split)
  rw [hFub_eq] at hstep
  have hcomb : (∫ y in (2:ℝ)..x, S y / y ^ 2)
      ≤ (∫ α in (0:ℝ)..1, ∫ y in Set.Ioc (2:ℝ) x, G α y)
        + 1 + (Real.log (Real.log x) + 1) := by
    rw [hLHS] at hstep
    have h1 := add_le_add_left he1_le (∫ α in (0:ℝ)..1, ∫ y in Set.Ioc (2:ℝ) x, G α y)
    have h2 := add_le_add h1 he2_le
    linarith
  calc (∫ y in (2:ℝ)..x, S y / y ^ 2)
      ≤ (∫ α in (0:ℝ)..1, ∫ y in Set.Ioc (2:ℝ) x, G α y)
          + 1 + (Real.log (Real.log x) + 1) := hcomb
    _ ≤ (∫ α in (0:ℝ)..1, ∫ y in Set.Ioc (2:ℝ) x, G α y)
          + 2 * (Real.log (Real.log x) + 1) := by linarith


set_option maxHeartbeats 4000000 in
lemma step_integral_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℕ → ℝ, IsMultiplicativeReal f →
      (∀ n : ℕ, 1 ≤ n → 0 ≤ f n ∧ f n ≤ 1) →
      ∀ x : ℝ, 3 ≤ x →
        (∫ y in (2:ℝ)..x, (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n) / y ^ 2)
          ≤ 2 * (∫ α in (0:ℝ)..1,
              ((1 - x ^ (-(2 * α))) / (2 * α)) *
                ‖halaszEulerProduct (fun n => (f n : ℂ)) x ((1 + α : ℝ) : ℂ)‖)
            + C * (Real.log (Real.log x) + 1) := by
  obtain ⟨C2, hC2pos, hl2⟩ := l2_sharp
  set C3 : ℝ := 2 * C2 / Real.sqrt (2 * Real.pi) with hC3def
  have hC3pos : 0 < C3 := by rw [hC3def]; positivity
  set C : ℝ := C3 + 2 with hCdef
  have hCpos : 0 < C := by rw [hCdef]; linarith
  refine ⟨C, hCpos, fun f hf hf01 x hx => ?_⟩
  obtain ⟨CW, hCW, hW⟩ := W_bound
  set F : ℂ → ℂ := halaszEulerProduct (fun n => (f n : ℂ)) x with hFdef
  set P : ℝ → ℝ := fun α => (1 - x ^ (-(2 * α))) / (2 * α) with hPdef
  set M : ℝ → ℝ := fun α => ‖F ((1 + α : ℝ) : ℂ)‖ with hMdef
  set mf : ℝ → ℝ := fun α => min (Real.log x) (1 / α) with hmfdef
  set T : ℝ → ℝ := fun y => ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n * Real.log n with hTdef
  set G : ℝ → ℝ → ℝ := fun α y => (2:ℝ) * y ^ (-(2 + 2 * α)) * T y with hGdef
  set L : ℝ → ℝ := fun α => ∫ y in Set.Ioc (2:ℝ) x, G α y with hLdef
  set R : ℝ → ℝ := fun α => 2 * (P α * M α) + C3 * mf α with hRdef
  have hloglog0 : 0 ≤ Real.log (Real.log x) :=
    Real.log_nonneg (one_le_log_of_three_le hx)
  have hμ : MeasurableSet (Set.Ioc (2:ℝ) x) := measurableSet_Ioc
  haveI hμfin : IsFiniteMeasure (volume.restrict (Set.Ioc (2:ℝ) x)) := by
    rw [isFiniteMeasure_restrict, Real.volume_Ioc]; simp
  set ν1 : Measure ℝ := volume.restrict (Set.Ioc (0:ℝ) 1) with hν1def
  haveI hν1fin : IsFiniteMeasure ν1 := by
    rw [hν1def, isFiniteMeasure_restrict, Real.volume_Ioc]; simp
  -- helper facts about T and G, copied from the (3.7) proof
  have hT_meas : Measurable T := by rw [hTdef]; exact Tfun_meas f
  have hT_nonneg : ∀ y, 0 ≤ T y := by intro y; rw [hTdef]; exact Tfun_nonneg hf01 y
  have hG_meas : Measurable (fun p : ℝ × ℝ => G p.1 p.2) := by
    have hexp : Measurable (fun p : ℝ × ℝ => -(2 + 2 * p.1)) := by fun_prop
    have hpow : Measurable (fun p : ℝ × ℝ => p.2 ^ (-(2 + 2 * p.1))) := by
      simpa using measurable_snd.pow hexp
    have hTm : Measurable (fun p : ℝ × ℝ => T p.2) := hT_meas.comp measurable_snd
    simp only [hGdef]
    exact (measurable_const.mul hpow).mul hTm
  have hG_sw_meas : Measurable (fun p : ℝ × ℝ => G p.2 p.1) :=
    hG_meas.comp measurable_swap
  have hG_bound : ∀ α ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Ioc (2:ℝ) x,
      |G α y| ≤ x * Real.log x / 2 := by
    intro α hα y hy
    have hy2 : (2:ℝ) < y := hy.1
    have hy0 : 0 < y := by linarith
    have hG0 : 0 ≤ G α y := by
      simp only [hGdef]
      exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hy0.le _)) (hT_nonneg y)
    rw [abs_of_nonneg hG0]
    have hTle : T y ≤ x * Real.log x := by rw [hTdef]; exact Tfun_le hf01 hx hy
    have hpowle : y ^ (-(2 + 2 * α)) ≤ (1 / 4 : ℝ) := by
      have h1 : y ^ (-(2 + 2 * α)) ≤ y ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [hy2]) (by linarith [hα.1])
      have h2 : y ^ (-2 : ℝ) ≤ (2:ℝ) ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) (le_of_lt hy2) (by norm_num)
      have h3 : (2:ℝ) ^ (-2 : ℝ) = (1 / 4 : ℝ) := by
        rw [show (-2:ℝ) = -((2:ℕ):ℝ) by norm_num, Real.rpow_neg (by norm_num),
          Real.rpow_natCast]; norm_num
      exact le_trans h1 (le_trans h2 (le_of_eq h3))
    calc G α y = 2 * y ^ (-(2 + 2 * α)) * T y := rfl
      _ ≤ 2 * (1 / 4) * (x * Real.log x) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hpowle (by norm_num)) hTle
            (hT_nonneg y) (by norm_num)
      _ = x * Real.log x / 2 := by ring
  -- Step 1: (3.7)
  have h37 := step_37_bound hf01 hx
  have h37' : (∫ y in (2:ℝ)..x, (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n) / y ^ 2)
      ≤ (∫ α in (0:ℝ)..1, L α) + 2 * (Real.log (Real.log x) + 1) := by
    have hEq : (∫ α in (0:ℝ)..1, ∫ y in Set.Ioc (2:ℝ) x,
          (2:ℝ) * y ^ (-(2 * α) + -2) * (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n * Real.log n))
        = ∫ α in (0:ℝ)..1, L α := by
      refine intervalIntegral.integral_congr fun α _ => ?_
      rw [hLdef]
      try congr 1
      try (funext y; simp only [hGdef, hTdef]; rw [show -(2 * α) + -2 = -(2 + 2 * α) by ring])
    simpa [hEq] using h37
  -- Step 2: alpha pointwise bound
  have hαbound : ∀ α ∈ Set.Ioc (0:ℝ) 1, L α ≤ R α := by
    intro α hα
    have hα0 : 0 < α := hα.1
    have hα1 : α ≤ 1 := hα.2
    set Ideriv : ℝ := ∫ y : ℝ,
        ‖deriv F (((1 + α : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 *
          ((1 + α) ^ 2 + y ^ 2)⁻¹ with hIdef
    have hcs := cs_and_B_bound hf hf01 hx hα0 hα1
    have hcs' : L α ≤ 2 * Real.sqrt (P α) * Real.sqrt ((1 / (2 * Real.pi)) * Ideriv) := by
      have h := hcs
      have hL_eq : L α = ∫ y in Set.Ioc (2:ℝ) x,
          (2:ℝ) * y ^ (-(2 + 2 * α)) * (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n * Real.log n) := by
        rw [hLdef]
        try congr 1
        try (funext y; simp only [hGdef, hTdef])
      rw [← hL_eq] at h
      simpa [hPdef, hIdef, hFdef] using h
    have hl2α := hl2 f hf hf01 x α hx hα0 hα1
    have hl2' : Real.sqrt (P α) * Real.sqrt Ideriv ≤
        M α * Real.sqrt (2 * Real.pi) * P α + C2 * mf α := by
      have h := hl2α.2
      simpa [hPdef, hMdef, hmfdef, hIdef, hFdef] using h
    have hIderiv_nonneg : 0 ≤ Ideriv := by
      rw [hIdef]
      exact integral_nonneg fun y => mul_nonneg (sq_nonneg _) (by positivity)
    have hsqrt2pi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have hEfac : Real.sqrt ((1 / (2 * Real.pi)) * Ideriv) =
        Real.sqrt Ideriv / Real.sqrt (2 * Real.pi) := by
      rw [show (1 / (2 * Real.pi)) * Ideriv = Ideriv / (2 * Real.pi) by ring]
      exact Real.sqrt_div hIderiv_nonneg (2 * Real.pi)
    have h2pi_nonneg : 0 ≤ 2 / Real.sqrt (2 * Real.pi) :=
      div_nonneg (by norm_num) (Real.sqrt_nonneg _)
    calc L α ≤ 2 * Real.sqrt (P α) * Real.sqrt ((1 / (2 * Real.pi)) * Ideriv) := hcs'
      _ = (2 / Real.sqrt (2 * Real.pi)) * (Real.sqrt (P α) * Real.sqrt Ideriv) := by
          rw [hEfac]; field_simp [hsqrt2pi.ne']; ring
      _ ≤ (2 / Real.sqrt (2 * Real.pi)) *
            (M α * Real.sqrt (2 * Real.pi) * P α + C2 * mf α) :=
          mul_le_mul_of_nonneg_left hl2' h2pi_nonneg
      _ = R α := by
          rw [hRdef, hC3def]
          field_simp [hsqrt2pi.ne']
          ring
  -- Step 3: integrability of L and R on Ioc 0 1
  have hL_ae : AEStronglyMeasurable L ν1 := by
    have huncurry : StronglyMeasurable (fun p : ℝ × ℝ => G p.1 p.2) :=
      hG_meas.stronglyMeasurable
    have hstrong : StronglyMeasurable
        (fun α : ℝ => ∫ y, G α y ∂(volume.restrict (Set.Ioc (2:ℝ) x))) := by
      have := StronglyMeasurable.integral_prod_right
        (ν := volume.restrict (Set.Ioc (2:ℝ) x))
        (f := fun α y => G α y) huncurry
      exact this
    refine (hstrong.aestronglyMeasurable (μ := ν1)).congr (Eventually.of_forall fun α => ?_)
    rw [hLdef]
    try rfl
  have hL_intOn : IntegrableOn L (Set.Ioc (0:ℝ) 1) volume := by
    refine Integrable.mono' (integrable_const ((x * Real.log x / 2) * (x - 2))) hL_ae ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with α hα
    have hα' : α ∈ Set.Icc (0:ℝ) 1 := ⟨le_of_lt hα.1, hα.2⟩
    have hyGint : Integrable (G α) (volume.restrict (Set.Ioc (2:ℝ) x)) := by
      have hmeasα : Measurable (fun y : ℝ => G α y) := by
        have hpow : Measurable (fun y : ℝ => y ^ (-(2 + 2 * α))) := measurable_id.pow_const _
        simp only [hGdef]
        exact (measurable_const.mul hpow).mul hT_meas
      refine Integrable.mono' (integrable_const (x * Real.log x / 2))
        hmeasα.aestronglyMeasurable ?_
      filter_upwards [MeasureTheory.ae_restrict_mem hμ] with y hy
      have h1 := hG_bound α hα' y hy
      have h0 : 0 ≤ G α y := by
        have hy0 : 0 < y := by linarith [hy.1]
        simp only [hGdef]
        exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hy0.le _)) (hT_nonneg y)
      have h1' : G α y ≤ x * Real.log x / 2 := by simpa [abs_of_nonneg h0] using h1
      rw [Real.norm_of_nonneg h0]
      exact h1'
    have hLnonneg : 0 ≤ L α := by
      rw [hLdef]
      refine MeasureTheory.setIntegral_nonneg hμ fun y hy => ?_
      have hy0 : 0 < y := by linarith [hy.1]
      simp only [hGdef]
      exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hy0.le _)) (hT_nonneg y)
    have hLle : L α ≤ (x * Real.log x / 2) * (x - 2) := by
      rw [hLdef]
      by_cases hx2 : (2:ℝ) ≤ x
      · have hmono := MeasureTheory.setIntegral_mono_on hyGint
          (integrable_const (x * Real.log x / 2) :
            Integrable (fun _ : ℝ => x * Real.log x / 2) (volume.restrict (Set.Ioc (2:ℝ) x)))
          hμ (fun y hy => by
            have h := hG_bound α hα' y hy
            have h0 : 0 ≤ G α y := by
              have hy0 : 0 < y := by linarith [hy.1]
              simp only [hGdef]
              exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hy0.le _)) (hT_nonneg y)
            simpa [abs_of_nonneg h0] using h)
        have hval : (∫ y in Set.Ioc (2:ℝ) x, (fun _ : ℝ => x * Real.log x / 2) y) =
            (x * Real.log x / 2) * (x - 2) := by
          rw [MeasureTheory.setIntegral_const]
          rw [Real.volume_Ioc]
          rw [ENNReal.toReal_ofReal (by linarith)]
          simp [smul_eq_mul]
          ring
        exact le_trans hmono (le_of_eq hval)
      · exfalso; linarith
    rw [Real.norm_of_nonneg hLnonneg]
    exact hLle
  -- R continuous and bounded on Ioc 0 1
  have hf1 : ∀ n : ℕ, 1 ≤ n → ‖(f n : ℂ)‖ ≤ 1 := fun n hn => by
    rw [Complex.norm_real, Real.norm_of_nonneg (hf01 n hn).1]
    exact (hf01 n hn).2
  have hxpos : 0 < x := by linarith
  have hP_cont : ContinuousOn P (Set.Ioc (0:ℝ) 1) := by
    rw [hPdef]
    have hxc : Continuous (fun α : ℝ => x ^ (-(2 * α))) := by
      have hfun : (fun α : ℝ => x ^ (-(2 * α))) =
          fun α => Real.exp ((-(2 * α)) * Real.log x) := by
        funext α
        rw [Real.rpow_def_of_pos hxpos]
        congr 1; ring
      rw [hfun]; fun_prop
    have hnum : ContinuousOn (fun α : ℝ => 1 - x ^ (-(2 * α))) (Set.Ioc (0:ℝ) 1) :=
      (continuous_const.sub hxc).continuousOn
    have hden : ContinuousOn (fun α : ℝ => 2 * α) (Set.Ioc (0:ℝ) 1) :=
      (continuous_const.mul continuous_id).continuousOn
    refine hnum.div hden ?_
    intro α hα; linarith [hα.1]
  have hM_cont : ContinuousOn M (Set.Ioc (0:ℝ) 1) := by
    rw [hMdef]
    have hFd : DifferentiableOn ℂ F {z : ℂ | 0 < z.re} := by
      rw [hFdef]; exact halaszEulerProduct_differentiableOn hf1 x
    have hline : ContinuousOn (fun α : ℝ => ((1 + α : ℝ) : ℂ)) (Set.Ioc (0:ℝ) 1) := by
      fun_prop
    have hcomp : ContinuousOn (fun α : ℝ => F ((1 + α : ℝ) : ℂ)) (Set.Ioc (0:ℝ) 1) :=
      hFd.continuousOn.comp hline (fun α hα => by
        show 0 < (1 + α : ℝ); linarith [hα.1])
    exact hcomp.norm
  have hmf_cont : ContinuousOn mf (Set.Ioc (0:ℝ) 1) := by
    have hInv : ContinuousOn (fun α : ℝ => 1 / α) (Set.Ioc (0:ℝ) 1) :=
      continuousOn_const.div continuousOn_id (fun α hα => by linarith [hα.1])
    have hminfun : ∀ α : ℝ, mf α =
        (Real.log x + 1 / α - |Real.log x - 1 / α|) / 2 := by
      intro α
      simp only [hmfdef]
      rcases le_total (Real.log x) (1 / α) with h | h
      · rw [min_eq_left h, abs_of_nonpos (by linarith)]
        ring
      · rw [min_eq_right h, abs_of_nonneg (by linarith)]
        ring
    have hcont : ContinuousOn (fun α : ℝ =>
        (Real.log x + 1 / α - |Real.log x - 1 / α|) / 2) (Set.Ioc (0:ℝ) 1) := by
      refine ContinuousOn.div_const ?_ 2
      exact (continuousOn_const.add hInv).sub ((continuousOn_const.sub hInv).abs)
    rw [show mf = fun α => (Real.log x + 1 / α - |Real.log x - 1 / α|) / 2 by
      funext α; exact hminfun α]
    exact hcont
  have hM_le : ∀ α ∈ Set.Ioc (0:ℝ) 1, M α ≤ CW * mf α := by
    intro α hα
    have h := norm_eulerProduct_le hf01 hx hα.1 (by linarith [hα.2])
    have hWα := hW x hx α hα.1 (by linarith [hα.2])
    have hM_eq : M α = ‖halaszEulerProduct (fun n => (f n : ℂ)) x ((1 + α : ℝ) : ℂ)‖ := by
      rw [hMdef, hFdef]
    rw [hM_eq]
    exact le_trans h (by simpa [hmfdef] using hWα)
  have hR_cont : ContinuousOn R (Set.Ioc (0:ℝ) 1) := by
    rw [hRdef]
    have h1 : ContinuousOn (fun α : ℝ => 2 * (P α * M α)) (Set.Ioc (0:ℝ) 1) :=
      continuousOn_const.mul (hP_cont.mul hM_cont)
    have h2 : ContinuousOn (fun α : ℝ => C3 * mf α) (Set.Ioc (0:ℝ) 1) :=
      continuousOn_const.mul hmf_cont
    exact h1.add h2
  have hR_intOn : IntegrableOn R (Set.Ioc (0:ℝ) 1) volume := by
    have hae : AEStronglyMeasurable R ν1 := hR_cont.aestronglyMeasurable measurableSet_Ioc
    set CR : ℝ := 2 * Real.log x * (CW * Real.log x) + C3 * Real.log x with hCR
    have hRbound : ∀ α ∈ Set.Ioc (0:ℝ) 1, ‖R α‖ ≤ CR := by
      intro α hα
      have hPnonneg : 0 ≤ P α := P_nonneg (by linarith : (1:ℝ) ≤ x) hα.1
      have hP_le : P α ≤ Real.log x := P_le_log hxpos hα.1
      have hmf0 : 0 ≤ mf α := by
        rw [hmfdef]; exact le_min (Real.log_nonneg (by linarith : (1:ℝ) ≤ x))
          (le_of_lt (one_div_pos.mpr hα.1))
      have hmfle : mf α ≤ Real.log x := by rw [hmfdef]; exact min_le_left _ _
      have hMnonneg : 0 ≤ M α := norm_nonneg _
      have hMle := hM_le α hα
      have hRnonneg : 0 ≤ R α := by
        rw [hRdef]
        exact add_nonneg (mul_nonneg (by norm_num) (mul_nonneg hPnonneg hMnonneg))
          (mul_nonneg hC3pos.le hmf0)
      rw [Real.norm_of_nonneg hRnonneg]
      rw [hRdef]
      have hMle' : M α ≤ CW * Real.log x :=
        le_trans hMle (mul_le_mul_of_nonneg_left hmfle hCW.le)
      have h1 : 2 * (P α * M α) ≤ 2 * (Real.log x * (CW * Real.log x)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul hP_le hMle' hMnonneg
          (Real.log_nonneg (by linarith))) (by norm_num)
      have h2 : C3 * mf α ≤ C3 * Real.log x :=
        mul_le_mul_of_nonneg_left hmfle hC3pos.le
      have hCR_eq : CR = 2 * Real.log x * (CW * Real.log x) + C3 * Real.log x := rfl
      rw [hCR_eq]
      have h1' : 2 * (P α * M α) ≤ 2 * Real.log x * (CW * Real.log x) := by
        have e : 2 * (Real.log x * (CW * Real.log x)) = 2 * Real.log x * (CW * Real.log x) := by ring
        linarith
      exact add_le_add h1' h2
    refine Integrable.mono' (integrable_const CR) hae ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with α hα
    exact hRbound α hα
  -- Step 4: integrate the alpha pointwise bound and compute the elementary integral
  have hL_int_le : (∫ α in (0:ℝ)..1, L α) ≤ ∫ α in (0:ℝ)..1, R α := by
    have h := MeasureTheory.setIntegral_mono_on hL_intOn hR_intOn measurableSet_Ioc hαbound
    simpa only [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)] using h
  -- split ∫R
  have hPM_cont : ContinuousOn (fun α => P α * M α) (Set.Ioc (0:ℝ) 1) :=
    hP_cont.mul hM_cont
  have hPM_int : Integrable (fun α => P α * M α) ν1 := by
    have hae : AEStronglyMeasurable (fun α => P α * M α) ν1 :=
      hPM_cont.aestronglyMeasurable measurableSet_Ioc
    refine Integrable.mono' (integrable_const (Real.log x * (CW * Real.log x))) hae ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with α hα
    have hPnonneg : 0 ≤ P α := P_nonneg (by linarith : (1:ℝ) ≤ x) hα.1
    have hP_le : P α ≤ Real.log x := P_le_log hxpos hα.1
    have hMnonneg : 0 ≤ M α := norm_nonneg _
    have hMle := hM_le α hα
    have h0 : 0 ≤ P α * M α := mul_nonneg hPnonneg hMnonneg
    have hmfle : mf α ≤ Real.log x := by rw [hmfdef]; exact min_le_left _ _
    have hMle' : M α ≤ CW * Real.log x :=
      le_trans hMle (mul_le_mul_of_nonneg_left hmfle hCW.le)
    rw [Real.norm_of_nonneg h0]
    exact mul_le_mul hP_le hMle' hMnonneg (Real.log_nonneg (by linarith))
  have hmf_int : Integrable mf ν1 := by
    have hae : AEStronglyMeasurable mf ν1 := hmf_cont.aestronglyMeasurable measurableSet_Ioc
    refine Integrable.mono' (integrable_const (Real.log x)) hae ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with α hα
    have hmf0 : 0 ≤ mf α := by
      rw [hmfdef]; exact le_min (Real.log_nonneg (by linarith : (1:ℝ) ≤ x))
        (le_of_lt (one_div_pos.mpr hα.1))
    rw [Real.norm_of_nonneg hmf0]
    rw [hmfdef]; exact min_le_left _ _
  have hR_integral : (∫ α in Set.Ioc (0:ℝ) 1, R α)
      = 2 * (∫ α in Set.Ioc (0:ℝ) 1, P α * M α) + C3 * (∫ α in Set.Ioc (0:ℝ) 1, mf α) := by
    rw [hRdef]
    have hi1 : Integrable (fun α : ℝ => 2 * (P α * M α)) ν1 := hPM_int.const_mul 2
    have hi2 : Integrable (fun α : ℝ => C3 * mf α) ν1 := hmf_int.const_mul C3
    change (∫ α in Set.Ioc (0:ℝ) 1, (fun α : ℝ => 2 * (P α * M α)) α + (fun α : ℝ => C3 * mf α) α) = _
    rw [integral_add (f := fun α : ℝ => 2 * (P α * M α)) (g := fun α : ℝ => C3 * mf α) hi1 hi2]
    have hm1 : (∫ α in Set.Ioc (0:ℝ) 1, 2 * (P α * M α))
        = 2 * (∫ α in Set.Ioc (0:ℝ) 1, P α * M α) := by
      rw [integral_mul_left]
    have hm2 : (∫ α in Set.Ioc (0:ℝ) 1, C3 * mf α)
        = C3 * (∫ α in Set.Ioc (0:ℝ) 1, mf α) := by
      rw [integral_mul_left]
    rw [hm1, hm2]
  have hmf_bound : (∫ α in Set.Ioc (0:ℝ) 1, mf α) ≤ 1 + Real.log (Real.log x) := by
    have h := integral_m_bound hx
    have heq : (∫ α in Set.Ioc (0:ℝ) 1, mf α) = ∫ α in (0:ℝ)..1, KeyProp.m x α := by
      rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
      refine setIntegral_congr_fun measurableSet_Ioc fun α _ => ?_
      simp only [hmfdef, KeyProp.m]
    rw [heq]; exact h
  have hL_bound : (∫ α in (0:ℝ)..1, L α)
      ≤ 2 * (∫ α in (0:ℝ)..1, P α * M α) + C3 * (1 + Real.log (Real.log x)) := by
    have h1 := hL_int_le
    have h2 : (∫ α in (0:ℝ)..1, R α) = ∫ α in Set.Ioc (0:ℝ) 1, R α :=
      intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)
    rw [h2, hR_integral] at h1
    have h3 : (∫ α in (0:ℝ)..1, P α * M α) = ∫ α in Set.Ioc (0:ℝ) 1, P α * M α :=
      intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)
    rw [h3]
    have h4 := mul_le_mul_of_nonneg_left hmf_bound hC3pos.le
    linarith
  -- Step 5: assembly
  have hfinal := le_trans h37' (add_le_add_right hL_bound (2 * (Real.log (Real.log x) + 1)))
  calc (∫ y in (2:ℝ)..x, (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n) / y ^ 2)
      ≤ 2 * (∫ α in (0:ℝ)..1, P α * M α)
          + C3 * (1 + Real.log (Real.log x)) + 2 * (Real.log (Real.log x) + 1) := hfinal
    _ = 2 * (∫ α in (0:ℝ)..1, P α * M α) + C * (Real.log (Real.log x) + 1) := by
        rw [hCdef]; ring
    _ = 2 * (∫ α in (0:ℝ)..1,
              ((1 - x ^ (-(2 * α))) / (2 * α)) *
                ‖halaszEulerProduct (fun n => (f n : ℂ)) x ((1 + α : ℝ) : ℂ)‖)
          + C * (Real.log (Real.log x) + 1) := by
        congr 2
        try (refine intervalIntegral.integral_congr fun α _ => ?_)
        try simp only [hPdef, hMdef, hFdef]


end KeyProp

open KeyProp in
theorem halaszKeyProposition : HalaszKeyPropositionStatement := by
  obtain ⟨C1, hC1, hStep⟩ := step_integral_bound
  obtain ⟨C6, hC6, hMean⟩ := halaszMeanLog
  have hlog3gt1 : (1:ℝ) < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num : (0:ℝ) < 3)]
    have := Real.exp_one_lt_d9
    linarith
  have hloglog3pos : 0 < Real.log (Real.log 3) := Real.log_pos hlog3gt1
  set Cbig : ℝ := C1 + 1 + (C1 + C6) / Real.log (Real.log 3) with hCbig
  have hCbigpos : 0 < Cbig := by
    rw [hCbig]
    have h1 : 0 < (C1 + C6) / Real.log (Real.log 3) := div_pos (by linarith) hloglog3pos
    linarith
  refine ⟨Cbig, hCbigpos, fun f hf hf01 x T hx hT => ?_⟩
  have hx0 : 0 < x := by linarith
  have hlogx0 : 0 < Real.log x := Real.log_pos (by linarith)
  have hloglogx0 : 0 ≤ Real.log (Real.log x) :=
    Real.log_nonneg (one_le_log_of_three_le hx)
  have hfC : IsMultiplicative (fun n : ℕ => (f n : ℂ)) := isMultiplicative_ofReal hf
  have hbC : ∀ n : ℕ, 1 ≤ n → ‖(f n : ℂ)‖ ≤ 1 := fun n hn => by
    rw [Complex.norm_real, Real.norm_of_nonneg (hf01 n hn).1]
    exact (hf01 n hn).2
  have hScomp : ∀ y : ℝ, halaszPartialSum (fun n : ℕ => (f n : ℂ)) y =
      ((∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n : ℝ) : ℂ) := by
    intro y
    unfold halaszPartialSum
    exact (Complex.ofReal_sum _ _).symm
  have hSnorm : ∀ y : ℝ, ‖halaszPartialSum (fun n : ℕ => (f n : ℂ)) y‖ =
      ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n := by
    intro y
    rw [hScomp y, Complex.norm_real]
    exact Real.norm_of_nonneg (Finset.sum_nonneg fun n hn =>
      (hf01 n (Finset.mem_Icc.mp hn).1).1)
  have hMeanx := hMean (fun n : ℕ => (f n : ℂ)) hfC hbC x hx
  have hsumx_norm : ‖halaszPartialSum (fun n : ℕ => (f n : ℂ)) x‖ =
      |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n| := by
    rw [hScomp x, Complex.norm_real, Real.norm_eq_abs]
  rw [hsumx_norm] at hMeanx
  have hI_norm : (∫ y in (2:ℝ)..x, ‖halaszPartialSum (fun n : ℕ => (f n : ℂ)) y‖ / y ^ 2)
      = ∫ y in (2:ℝ)..x, (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n) / y ^ 2 := by
    refine intervalIntegral.integral_congr fun y _ => ?_
    rw [hSnorm y]
  rw [hI_norm] at hMeanx
  have hstep := hStep f hf hf01 x hx
  set I : ℝ := ∫ y in (2:ℝ)..x, (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n) / y ^ 2 with hI
  set J : ℝ := ∫ α in (0:ℝ)..1,
      ((1 - x ^ (-(2 * α))) / (2 * α)) *
        ‖halaszEulerProduct (fun n => (f n : ℂ)) x ((1 + α : ℝ) : ℂ)‖ with hJ
  have hI_le : I ≤ 2 * J + C1 * (Real.log (Real.log x) + 1) := by
    simpa [hI, hJ] using hstep
  have hxA : (1 / x) * |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n|
      ≤ (1 / Real.log x) * I + C6 / Real.log x := by
    calc (1 / x) * |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n|
        = x⁻¹ * ‖halaszPartialSum (fun n : ℕ => (f n : ℂ)) x‖ := by
          rw [← hsumx_norm]; ring
      _ ≤ x⁻¹ * (x / Real.log x * I + C6 * x / Real.log x) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hx0).le
          simpa [hI, hsumx_norm] using hMeanx
      _ = (1 / Real.log x) * I + C6 / Real.log x := by
          field_simp [hx0.ne', hlogx0.ne']
          ring
  have hIterm : (1 / Real.log x) * I
      ≤ (2 / Real.log x) * J + C1 * (Real.log (Real.log x) + 1) / Real.log x := by
    have h1 := mul_le_mul_of_nonneg_left hI_le (one_div_nonneg.mpr hlogx0.le)
    calc (1 / Real.log x) * I
        ≤ (1 / Real.log x) * (2 * J + C1 * (Real.log (Real.log x) + 1)) := h1
      _ = 2 / Real.log x * J + C1 * (Real.log (Real.log x) + 1) / Real.log x := by ring
  have hlogloggeom : Real.log (Real.log 3) ≤ Real.log (Real.log x) := by
    refine Real.log_le_log (Real.log_pos (by norm_num : (1:ℝ) < 3)) ?_
    exact Real.log_le_log (by norm_num) hx
  have h1_le : (1:ℝ) ≤ Real.log (Real.log x) / Real.log (Real.log 3) := by
    rw [le_div_iff₀ hloglog3pos]
    simpa using hlogloggeom
  have herr : C1 * (Real.log (Real.log x) + 1) / Real.log x + C6 / Real.log x
      ≤ Cbig * (Real.log (Real.log x) / Real.log x) := by
    have hdivx : 0 < Real.log x := hlogx0
    have hsplit : C1 * (Real.log (Real.log x) + 1) / Real.log x + C6 / Real.log x
        = C1 * (Real.log (Real.log x) / Real.log x) + (C1 + C6) * (1 / Real.log x) := by
      field_simp [hdivx.ne']; ring
    rw [hsplit]
    have hb : (1 / Real.log x) ≤
        (Real.log (Real.log x) / Real.log (Real.log 3)) * (1 / Real.log x) := by
      have hnn : 0 ≤ 1 / Real.log x := one_div_nonneg.mpr hlogx0.le
      calc 1 / Real.log x = 1 * (1 / Real.log x) := by ring
        _ ≤ (Real.log (Real.log x) / Real.log (Real.log 3)) * (1 / Real.log x) :=
            mul_le_mul_of_nonneg_right h1_le hnn
    have hc : C1 * (Real.log (Real.log x) / Real.log x) +
        (C1 + C6) * (1 / Real.log x)
        ≤ C1 * (Real.log (Real.log x) / Real.log x) +
          (C1 + C6) * ((Real.log (Real.log x) / Real.log (Real.log 3)) * (1 / Real.log x)) := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hb (by linarith))
    refine le_trans hc ?_
    have hCbig_eq : Cbig = C1 + 1 + (C1 + C6) / Real.log (Real.log 3) := hCbig
    calc C1 * (Real.log (Real.log x) / Real.log x) +
          (C1 + C6) * ((Real.log (Real.log x) / Real.log (Real.log 3)) * (1 / Real.log x))
        = (C1 + (C1 + C6) / Real.log (Real.log 3)) * (Real.log (Real.log x) / Real.log x) := by
            field_simp [hlogx0.ne', hloglog3pos.ne']
            ring
      _ ≤ Cbig * (Real.log (Real.log x) / Real.log x) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [hCbig_eq]; linarith
  have htarget : (1 / x) * |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n|
      ≤ (2 / Real.log x) * J + Cbig * (1 / T + Real.log (Real.log x) / Real.log x) := by
    have hcomb : (1 / Real.log x) * I + C6 / Real.log x
        ≤ (2 / Real.log x) * J + Cbig * (Real.log (Real.log x) / Real.log x) := by
      linarith [hIterm, herr]
    have h3 := le_trans hxA hcomb
    have h4 : Cbig * (Real.log (Real.log x) / Real.log x)
        ≤ Cbig * (1 / T + Real.log (Real.log x) / Real.log x) := by
      refine mul_le_mul_of_nonneg_left ?_ hCbigpos.le
      have hTinv : 0 ≤ 1 / T := one_div_nonneg.mpr (by linarith)
      linarith
    have h4' := add_le_add_left h4 ((2 / Real.log x) * J)
    exact le_trans h3 h4' 
  simpa [hJ] using htarget

end ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux
