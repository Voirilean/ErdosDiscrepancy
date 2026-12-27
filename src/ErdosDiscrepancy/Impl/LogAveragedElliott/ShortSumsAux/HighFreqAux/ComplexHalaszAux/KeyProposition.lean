import Mathlib
import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.Preliminaries
import ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux.Definitions
import ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux.MeanLogIdentity
import ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux.DerivativeMeanSquare
import ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux.KeyProposition
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.ComplexHalaszAux.DerivativeMeanSquare

noncomputable section

open scoped Classical BigOperators Real ComplexConjugate
open MeasureTheory Set Filter Topology
open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux
open ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux.DerivativeMeanSquare

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

open ComplexDerivativeMeanSquare

/-- **Granville--Soundararajan, Proposition 1** (complex case). -/
def ComplexKeyPropositionStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ f : ℕ → ℂ, IsMultiplicative f →
    (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) →
    ∀ x T : ℝ, 3 ≤ x → 1 ≤ T →
      IntervalIntegrable (fun α : ℝ =>
          KeyProp.P x α * halaszSupNormFun (halaszEulerProduct f x) (1 + α) T) volume (0 : ℝ) 1 ∧
        (1 / x) * ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n‖ ≤
          (2 / Real.log x) * (∫ α in (0 : ℝ)..1,
              KeyProp.P x α * halaszSupNormFun (halaszEulerProduct f x) (1 + α) T)
            + C * (1 / T + Real.log (Real.log x) / Real.log x)

lemma step_pointwise_complex (f : ℕ → ℂ) (hf01 : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1)
    {y : ℝ} (hy : 2 ≤ y) :
    ‖∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n‖ / y ^ 2 ≤
      (∫ α in (0 : ℝ)..1,
        (2 / y ^ (2 + 2 * α)) * ‖∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n * (Real.log n : ℂ)‖)
      + 1 / y ^ 3 + 1 / (y * Real.log y) := by
  set N := ⌊y⌋₊ with hN
  have hy0 : 0 < y := by linarith
  have hy1 : 1 < y := by linarith
  have hlog : 0 < Real.log y := Real.log_pos hy1
  have hNy : (N : ℝ) ≤ y := Nat.floor_le (by linarith)
  set S : ℂ := ∑ n ∈ Finset.Icc 1 N, f n with hS
  set T : ℂ := ∑ n ∈ Finset.Icc 1 N, f n * (Real.log n : ℂ) with hT
  set Ef : ℂ := ∑ n ∈ Finset.Icc 1 N, f n * ((Real.log y - Real.log n : ℝ) : ℂ) with hEf
  have hST : (Real.log y : ℂ) * S = T + Ef := by
    rw [hS, hT, hEf, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    push_cast; ring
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
  have hInt : ∫ α in (0 : ℝ)..1, (2 / y ^ (2 + 2 * α)) * ‖T‖
      = ‖T‖ * ((1 - y ^ (-(2:ℝ))) / (y ^ 2 * Real.log y)) := by
    have hcongr : ∫ α in (0 : ℝ)..1, (2 / y ^ (2 + 2 * α)) * ‖T‖
        = ∫ α in (0 : ℝ)..1, ((y ^ 2)⁻¹ * ‖T‖) * (2 * y ^ (-(2 * α))) := by
      refine intervalIntegral.integral_congr fun α _ => ?_
      rw [hαeq α]
      ring
    rw [hcongr, intervalIntegral.integral_const_mul, KeyProp.integral_two_mul_rpow hy1]
    have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy0.ne'
    field_simp [hy2, hlog.ne']
  -- bound `‖Ef‖`
  have hEf_le : ‖Ef‖ ≤ y := by
    have hle : ‖Ef‖ ≤ ∑ n ∈ Finset.Icc 1 N, (Real.log y - Real.log n) := by
      refine le_trans (norm_sum_le _ _) ?_
      refine Finset.sum_le_sum fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hnN : (n:ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.mp hn).2
      have hny : (n:ℝ) ≤ y := le_trans hnN hNy
      have hnonneg : 0 ≤ Real.log y - Real.log n := by
        refine sub_nonneg.mpr (Real.log_le_log (by exact_mod_cast hn1) hny)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnonneg]
      exact mul_le_of_le_one_left hnonneg (hf01 n hn1)
    exact le_trans hle (KeyProp.sum_log_floor_le hy)
  -- bound `‖T‖`
  have hT_le : ‖T‖ ≤ y * Real.log y := by
    have h1 : ‖T‖ ≤ ∑ _n ∈ Finset.Icc 1 N, Real.log y := by
      refine le_trans (norm_sum_le _ _) ?_
      refine Finset.sum_le_sum fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hnN : (n:ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.mp hn).2
      have hny : (n:ℝ) ≤ y := le_trans hnN hNy
      have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
      have hlogn : Real.log n ≤ Real.log y := Real.log_le_log (by exact_mod_cast hn1) hny
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog0]
      calc ‖f n‖ * Real.log n ≤ 1 * Real.log n :=
            mul_le_mul_of_nonneg_right (hf01 n hn1) hlog0
        _ = Real.log n := one_mul _
        _ ≤ Real.log y := hlogn
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_right hNy hlog.le)
  -- combine
  have hlogmul : (Real.log y) * ‖S‖ = ‖T + Ef‖ := by
    have h := congrArg norm hST
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog.le] at h
    linarith
  have hSnorm : ‖S‖ ≤ (‖T‖ + ‖Ef‖) / Real.log y := by
    rw [le_div_iff₀ hlog]
    linarith [norm_add_le T Ef]
  have hEq : ‖S‖ / y ^ 2 ≤ (‖T‖ + ‖Ef‖) / (y ^ 2 * Real.log y) := by
    have hy2pos : 0 < y ^ 2 := by positivity
    calc ‖S‖ / y ^ 2 ≤ ((‖T‖ + ‖Ef‖) / Real.log y) / y ^ 2 :=
          div_le_div_of_nonneg_right hSnorm hy2pos.le
      _ = (‖T‖ + ‖Ef‖) / (y ^ 2 * Real.log y) := by
          rw [div_div]
          congr 1
          ring
  have hdiff : (‖T‖ + ‖Ef‖) / (y ^ 2 * Real.log y)
      = ‖T‖ * ((1 - y ^ (-(2:ℝ))) / (y ^ 2 * Real.log y))
        + ‖T‖ / (y ^ 4 * Real.log y) + ‖Ef‖ / (y ^ 2 * Real.log y) := by
    have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy0.ne'
    have hy4 : y ^ 4 ≠ 0 := pow_ne_zero 4 hy0.ne'
    have hpow : y ^ (-(2:ℝ)) = (y^2)⁻¹ := by
      rw [Real.rpow_neg hy0.le]
      congr 1
      norm_num [Real.rpow_natCast]
    rw [hpow]
    field_simp [hy2, hlog.ne']
    ring
  have hb1 : ‖T‖ / (y ^ 4 * Real.log y) ≤ 1 / y ^ 3 := by
    have hden : 0 < y ^ 4 * Real.log y := by positivity
    rw [div_le_div_iff₀ hden (by positivity : (0:ℝ) < y ^ 3)]
    have h1 := mul_le_mul_of_nonneg_right hT_le (by positivity : 0 ≤ y ^ 3)
    have e1 : y * Real.log y * y ^ 3 = y ^ 4 * Real.log y := by ring
    rw [e1] at h1
    simpa using h1
  have hb2 : ‖Ef‖ / (y ^ 2 * Real.log y) ≤ 1 / (y * Real.log y) := by
    have hden : 0 < y ^ 2 * Real.log y := by positivity
    have hden2 : 0 < y * Real.log y := by positivity
    rw [div_le_div_iff₀ hden hden2]
    have h1 := mul_le_mul_of_nonneg_right hEf_le hden2.le
    have e1 : y * (y * Real.log y) = y ^ 2 * Real.log y := by ring
    rw [e1] at h1
    simpa using h1
  calc ‖S‖ / y ^ 2
      ≤ (‖T‖ + ‖Ef‖) / (y ^ 2 * Real.log y) := hEq
    _ = ‖T‖ * ((1 - y ^ (-(2:ℝ))) / (y ^ 2 * Real.log y))
        + ‖T‖ / (y ^ 4 * Real.log y) + ‖Ef‖ / (y ^ 2 * Real.log y) := hdiff
    _ ≤ (∫ α in (0 : ℝ)..1, (2 / y ^ (2 + 2 * α)) * ‖T‖)
        + 1 / y ^ 3 + 1 / (y * Real.log y) := by
        rw [← hInt]
        exact add_le_add (add_le_add le_rfl hb1) hb2

set_option maxHeartbeats 2000000 in
lemma step_37_bound_complex {f : ℕ → ℂ}
    (hf01 : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1)
    {x : ℝ} (hx : 3 ≤ x) :
    (∫ y in (2:ℝ)..x, ‖∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n‖ / y ^ 2)
      ≤ (∫ α in (0:ℝ)..1, ∫ y in Set.Ioc (2:ℝ) x,
            (2:ℝ) * y ^ (-(2 + 2 * α)) *
              ‖∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n * (Real.log n : ℂ)‖)
        + 2 * (Real.log (Real.log x) + 1) := by
  set S : ℝ → ℝ := fun y => ‖∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n‖ with hSdef
  set T : ℝ → ℝ := fun y =>
    ‖∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n * (Real.log n : ℂ)‖ with hTdef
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
    have : Measurable (fun N : ℕ => ‖∑ n ∈ Finset.Icc 1 N, f n‖) := measurable_of_countable _
    rw [hSdef]; exact this.comp (Nat.measurable_floor (R := ℝ))
  have hT_meas : Measurable T := by
    have : Measurable (fun N : ℕ => ‖∑ n ∈ Finset.Icc 1 N, f n * (Real.log n : ℂ)‖) :=
      measurable_of_countable _
    rw [hTdef]; exact this.comp (Nat.measurable_floor (R := ℝ))
  have hS_nonneg : ∀ y, 0 ≤ S y := fun y => norm_nonneg _
  have hS_le : ∀ y ∈ Set.Ioc (2:ℝ) x, S y ≤ x := by
    intro y hy
    have h1 : S y ≤ (⌊y⌋₊ : ℝ) := by
      rw [hSdef]
      refine le_trans (norm_sum_le _ _) ?_
      calc (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ‖f n‖) ≤ ∑ _n ∈ Finset.Icc 1 ⌊y⌋₊, (1:ℝ) :=
            Finset.sum_le_sum fun n hn => hf01 n (Finset.mem_Icc.mp hn).1
        _ = (⌊y⌋₊ : ℝ) := by simp
    exact le_trans h1 (le_trans (Nat.floor_le (by linarith [hy.1])) hy.2)
  have hT_nonneg : ∀ y, 0 ≤ T y := fun y => norm_nonneg _
  have hT_le : ∀ y ∈ Set.Ioc (2:ℝ) x, T y ≤ x * Real.log x := by
    intro y hy
    have hy0 : 0 < y := by linarith [hy.1]
    have hyx : y ≤ x := hy.2
    have hlogx0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    have hNx : (⌊y⌋₊ : ℝ) ≤ x := le_trans (Nat.floor_le hy0.le) hyx
    have h1 : T y ≤ ∑ _n ∈ Finset.Icc 1 ⌊y⌋₊, Real.log x := by
      rw [hTdef]
      refine le_trans (norm_sum_le _ _) ?_
      refine Finset.sum_le_sum fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hny : (n:ℝ) ≤ y := by
        have h2 : n ≤ ⌊y⌋₊ := (Finset.mem_Icc.mp hn).2
        exact le_trans (by exact_mod_cast h2) (Nat.floor_le hy0.le)
      have hnlog0 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
      have hnlog : Real.log n ≤ Real.log x :=
        Real.log_le_log (by exact_mod_cast hn1) (le_trans hny hyx)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnlog0]
      calc ‖f n‖ * Real.log n ≤ 1 * Real.log n :=
            mul_le_mul_of_nonneg_right (hf01 n hn1) hnlog0
        _ = Real.log n := one_mul _
        _ ≤ Real.log x := hnlog
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_right hNx hlogx0)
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
    have hTle : T y ≤ x * Real.log x := hT_le y hy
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
  have hpt : ∀ y ∈ Set.Ioc (2:ℝ) x, S y / y ^ 2 ≤ Psi y + E1 y + E2 y := by
    intro y hy
    have hy2 : (2:ℝ) ≤ y := le_of_lt hy.1
    have hsp := step_pointwise_complex f hf01 hy2
    have hsum_eq : ‖∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n‖ = S y := rfl
    have hT_eq : ‖∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n * (Real.log n : ℂ)‖ = T y := rfl
    rw [hsum_eq, hT_eq] at hsp
    have hint_eq : (∫ α in (0:ℝ)..1, (2 / y ^ (2 + 2 * α)) * T y) = Psi y := by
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
      exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hy0.le _)) (hT_nonneg y)
    rw [Real.norm_of_nonneg hnonneg]
    have hle : ∀ α ∈ Set.Icc (0:ℝ) 1, G α y ≤ x * Real.log x / 2 := by
      intro α hα
      have h := hG_bound α hα y hy
      rw [abs_of_nonneg (by
        simp only [hGdef]
        exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hy0.le _)) (hT_nonneg y))] at h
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
    rw [KeyProp.integral_inv_cube (by linarith)]
    have hx2 : 0 ≤ 1 / (2 * x ^ 2) := by positivity
    linarith
  have he2_le : (∫ y in Set.Ioc (2:ℝ) x, E2 y) ≤ Real.log (Real.log x) + 1 := by
    rw [hE2def]
    rw [← intervalIntegral.integral_of_le (by linarith : (2:ℝ) ≤ x)]
    rw [KeyProp.integral_inv_mul_log (by linarith)]
    have := KeyProp.neg_log_log_two_le_one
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
      exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hy0.le _)) (hT_nonneg p.1)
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

lemma sum_mul_sum_mul (A B : ℕ → ℂ) (s : Finset ℕ) (C : ℂ) :
    (∑ n ∈ s, A n) * (∑ m ∈ s, B m) * C = ∑ n ∈ s, ∑ m ∈ s, A n * B m * C := by
  rw [Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.sum_mul]

lemma finite_step_data_c (c : ℕ → ℂ) {σ : ℝ} (hσ : 0 < σ) (N : ℕ) :
    Integrable (fun y : ℝ => ‖∑ n ∈ Finset.Icc 1 N, if (n:ℝ) ≤ y then c n else 0‖ ^ 2 *
        y ^ (-(1 + 2 * σ))) (volume.restrict (Set.Ioi (0:ℝ))) ∧
    (∫ y in Set.Ioi (0:ℝ),
        ‖∑ n ∈ Finset.Icc 1 N, if (n:ℝ) ≤ y then c n else 0‖ ^ 2 * y ^ (-(1 + 2 * σ)))
      = (1 / (2 * σ)) * (∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
          c n * conj (c m) * ((((max n m : ℕ) : ℝ) ^ (-(2 * σ)) : ℝ) : ℂ)).re := by
  set Ssig : ℂ := ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
      c n * conj (c m) * ((((max n m : ℕ) : ℝ) ^ (-(2 * σ)) : ℝ) : ℂ) with hSsigdef
  set Fterm : ℕ → ℕ → ℝ → ℂ := fun n m y =>
    (if (n:ℝ) ≤ y then c n else 0) * conj (if (m:ℝ) ≤ y then c m else 0) *
      ((y ^ (-(1 + 2 * σ)) : ℝ) : ℂ) with hFdef
  have hr : -(1 + 2 * σ) < -1 := by linarith
  have hint : ∀ n ∈ Finset.Icc 1 N, ∀ m ∈ Finset.Icc 1 N,
      Integrable (Fterm n m) (volume.restrict (Set.Ioi (0:ℝ))) := by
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
    have hEqOn : Set.EqOn (Fterm n m)
        ((Set.Ici (k:ℝ)).indicator
          (fun y : ℝ => c n * conj (c m) * ((y ^ (-(1 + 2 * σ)) : ℝ) : ℂ)))
        (Set.Ioi (0:ℝ)) := by
      intro y hy
      by_cases hkk : (k:ℝ) ≤ y
      · have hs : ((n:ℝ) ≤ y ∧ (m:ℝ) ≤ y) := (hky y).mp hkk
        have ind : (Set.Ici (k:ℝ)).indicator
            (fun y : ℝ => c n * conj (c m) * ((y ^ (-(1 + 2 * σ)) : ℝ) : ℂ)) y
            = c n * conj (c m) * ((y ^ (-(1 + 2 * σ)) : ℝ) : ℂ) := by
          rw [Set.indicator_of_mem (by simpa using hkk)]
        rw [ind]
        simp only [hFdef, hs.1, hs.2, if_true]
      · have hnot : ¬ ((n:ℝ) ≤ y ∧ (m:ℝ) ≤ y) := fun hs => hkk ((hky y).mpr hs)
        have ind : (Set.Ici (k:ℝ)).indicator
            (fun y : ℝ => c n * conj (c m) * ((y ^ (-(1 + 2 * σ)) : ℝ) : ℂ)) y = 0 := by
          rw [Set.indicator_of_not_mem (by simpa using hkk)]
        rw [ind]
        simp only [hFdef]
        by_cases hn' : (n:ℝ) ≤ y
        · have hm' : ¬ (m:ℝ) ≤ y := fun hm' => hnot ⟨hn', hm'⟩
          simp [hn', hm']
        · simp [hn']
    have hbaseInt : IntegrableOn (fun y : ℝ => ((y ^ (-(1 + 2 * σ)) : ℝ) : ℂ))
        (Set.Ioi (k:ℝ)) volume :=
      (integrableOn_Ioi_rpow_of_lt hr hkpos).ofReal
    have h1 : IntegrableOn
        (fun y : ℝ => c n * conj (c m) * ((y ^ (-(1 + 2 * σ)) : ℝ) : ℂ))
        (Set.Ioi (k:ℝ)) volume :=
      hbaseInt.const_mul (c n * conj (c m))
    have h2 : IntegrableOn
        (fun y : ℝ => c n * conj (c m) * ((y ^ (-(1 + 2 * σ)) : ℝ) : ℂ))
        (Set.Ici (k:ℝ)) volume :=
      h1.congr_set_ae (MeasureTheory.Ioi_ae_eq_Ici (μ := volume) (a := (k:ℝ))).symm
    have h3 : Integrable ((Set.Ici (k:ℝ)).indicator
        (fun y : ℝ => c n * conj (c m) * ((y ^ (-(1 + 2 * σ)) : ℝ) : ℂ))) volume :=
      (integrable_indicator_iff measurableSet_Ici).mpr h2
    exact (h3.integrableOn).congr_fun hEqOn.symm measurableSet_Ioi
  have hterm : ∀ n ∈ Finset.Icc 1 N, ∀ m ∈ Finset.Icc 1 N,
      (∫ y in Set.Ioi (0:ℝ), Fterm n m y)
        = (c n * conj (c m) * ((((max n m : ℕ) : ℝ) ^ (-(2 * σ)) : ℝ) : ℂ)) *
            ((1 / (2 * σ) : ℝ) : ℂ) := by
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
    have hEqOn : Set.EqOn (Fterm n m)
        ((Set.Ici (k:ℝ)).indicator
          (fun y : ℝ => c n * conj (c m) * ((y ^ (-(1 + 2 * σ)) : ℝ) : ℂ)))
        (Set.Ioi (0:ℝ)) := by
      intro y hy
      by_cases hkk : (k:ℝ) ≤ y
      · have hs : ((n:ℝ) ≤ y ∧ (m:ℝ) ≤ y) := (hky y).mp hkk
        have ind : (Set.Ici (k:ℝ)).indicator
            (fun y : ℝ => c n * conj (c m) * ((y ^ (-(1 + 2 * σ)) : ℝ) : ℂ)) y
            = c n * conj (c m) * ((y ^ (-(1 + 2 * σ)) : ℝ) : ℂ) := by
          rw [Set.indicator_of_mem (by simpa using hkk)]
        rw [ind]
        simp only [hFdef, hs.1, hs.2, if_true]
      · have hnot : ¬ ((n:ℝ) ≤ y ∧ (m:ℝ) ≤ y) := fun hs => hkk ((hky y).mpr hs)
        have ind : (Set.Ici (k:ℝ)).indicator
            (fun y : ℝ => c n * conj (c m) * ((y ^ (-(1 + 2 * σ)) : ℝ) : ℂ)) y = 0 := by
          rw [Set.indicator_of_not_mem (by simpa using hkk)]
        rw [ind]
        simp only [hFdef]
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
    have hcongr : (∫ y in Set.Ici (k:ℝ),
          (fun y : ℝ => c n * conj (c m) * ((y ^ (-(1 + 2 * σ)) : ℝ) : ℂ)) y)
        = ∫ y in Set.Ioi (k:ℝ),
          (fun y : ℝ => c n * conj (c m) * ((y ^ (-(1 + 2 * σ)) : ℝ) : ℂ)) y := by
      refine setIntegral_congr_set_ae ?_
      exact (MeasureTheory.Ioi_ae_eq_Ici (μ := volume) (a := (k:ℝ))).symm
    rw [hcongr]
    have hpull : (∫ y in Set.Ioi (k:ℝ),
          c n * conj (c m) * ((y ^ (-(1 + 2 * σ)) : ℝ) : ℂ))
        = (c n * conj (c m)) * ∫ y in Set.Ioi (k:ℝ), ((y ^ (-(1 + 2 * σ)) : ℝ) : ℂ) := by
      rw [← integral_mul_left]
    rw [hpull]
    have hIntC : (∫ y in Set.Ioi (k:ℝ), ((y ^ (-(1 + 2 * σ)) : ℝ) : ℂ))
        = ((((k:ℝ) ^ (-(2 * σ)) / (2 * σ) : ℝ)) : ℂ) := by
      have h1 : (∫ y in Set.Ioi (k:ℝ), ((y ^ (-(1 + 2 * σ)) : ℝ) : ℂ))
          = ((∫ y in Set.Ioi (k:ℝ), y ^ (-(1 + 2 * σ)) : ℝ) : ℂ) :=
        integral_ofReal (𝕜 := ℂ)
      rw [h1, integral_Ioi_rpow_of_lt hr hkpos]
      have hexp : -(1 + 2 * σ) + 1 = -(2 * σ) := by ring
      rw [hexp]
      have hne : (2 * σ) ≠ 0 := by linarith
      congr 1
      field_simp
    rw [hIntC, hkdef]
    have hcastdiv : ((((k:ℝ) ^ (-(2 * σ)) / (2 * σ) : ℝ)) : ℂ) =
        ((((k:ℝ) ^ (-(2 * σ)) : ℝ)) : ℂ) * ((1 / (2 * σ) : ℝ) : ℂ) := by
      push_cast
      rw [div_eq_mul_inv, one_div]
    rw [hcastdiv]
    ring
  have hExp : ∀ y : ℝ,
      ((‖∑ n ∈ Finset.Icc 1 N, if (n:ℝ) ≤ y then c n else 0‖ ^ 2 *
          y ^ (-(1 + 2 * σ)) : ℝ) : ℂ)
        = ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, Fterm n m y := by
    intro y
    set s : ℂ := ∑ n ∈ Finset.Icc 1 N, if (n:ℝ) ≤ y then c n else 0 with hs
    have hsc : s * conj s = ((‖s‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj']; simp
    have hconj : conj s = ∑ m ∈ Finset.Icc 1 N, conj (if (m:ℝ) ≤ y then c m else 0) := by
      rw [hs]
      exact map_sum (starRingEnd ℂ) _ _
    calc ((‖s‖ ^ 2 * y ^ (-(1 + 2 * σ)) : ℝ) : ℂ)
        = (s * conj s) * ((y ^ (-(1 + 2 * σ)) : ℝ) : ℂ) := by
            rw [Complex.ofReal_mul, hsc]
      _ = ((∑ n ∈ Finset.Icc 1 N, if (n:ℝ) ≤ y then c n else 0) *
            (∑ m ∈ Finset.Icc 1 N, conj (if (m:ℝ) ≤ y then c m else 0))) *
            ((y ^ (-(1 + 2 * σ)) : ℝ) : ℂ) := by rw [hconj]
      _ = ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, Fterm n m y := by
            rw [sum_mul_sum_mul]
  have hInt_sum : Integrable (fun y : ℝ =>
      ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, Fterm n m y)
      (volume.restrict (Set.Ioi (0:ℝ))) := by
    refine integrable_finset_sum _ fun n hn => ?_
    exact integrable_finset_sum _ fun m hm => hint n hn m hm
  have hInt_fun : Integrable (fun y : ℝ =>
      ‖∑ n ∈ Finset.Icc 1 N, if (n:ℝ) ≤ y then c n else 0‖ ^ 2 *
        y ^ (-(1 + 2 * σ))) (volume.restrict (Set.Ioi (0:ℝ))) := by
    have h := hInt_sum.re
    refine h.congr (Eventually.of_forall fun y => ?_)
    have hEq := congrArg Complex.re (hExp y)
    rw [Complex.ofReal_re] at hEq
    exact hEq.symm
  refine ⟨hInt_fun, ?_⟩
  apply Complex.ofReal_injective
  have hL : ((∫ y in Set.Ioi (0:ℝ),
      ‖∑ n ∈ Finset.Icc 1 N, if (n:ℝ) ≤ y then c n else 0‖ ^ 2 *
        y ^ (-(1 + 2 * σ)) : ℝ) : ℂ)
      = ∫ y in Set.Ioi (0:ℝ),
        ((‖∑ n ∈ Finset.Icc 1 N, if (n:ℝ) ≤ y then c n else 0‖ ^ 2 *
          y ^ (-(1 + 2 * σ)) : ℝ) : ℂ) :=
    (integral_ofReal (𝕜 := ℂ)).symm
  rw [hL]
  rw [show (fun y : ℝ => ((‖∑ n ∈ Finset.Icc 1 N, if (n:ℝ) ≤ y then c n else 0‖ ^ 2 *
      y ^ (-(1 + 2 * σ)) : ℝ) : ℂ))
      = fun y => ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, Fterm n m y by
      funext y; exact hExp y]
  have h1 : (∫ y in Set.Ioi (0:ℝ), ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, Fterm n m y)
      = ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
          (c n * conj (c m) * ((((max n m : ℕ) : ℝ) ^ (-(2 * σ)) : ℝ) : ℂ)) *
            ((1 / (2 * σ) : ℝ) : ℂ) := by
    calc (∫ y in Set.Ioi (0:ℝ), ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, Fterm n m y)
        = ∑ n ∈ Finset.Icc 1 N, ∫ y in Set.Ioi (0:ℝ),
            ∑ m ∈ Finset.Icc 1 N, Fterm n m y := by
            rw [integral_finset_sum]
            intro n hn
            exact integrable_finset_sum _ fun m hm => hint n hn m hm
      _ = ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
            ∫ y in Set.Ioi (0:ℝ), Fterm n m y := by
            refine Finset.sum_congr rfl fun n hn => ?_
            rw [integral_finset_sum]
            intro m hm
            exact hint n hn m hm
      _ = ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
            (c n * conj (c m) * ((((max n m : ℕ) : ℝ) ^ (-(2 * σ)) : ℝ) : ℂ)) *
              ((1 / (2 * σ) : ℝ) : ℂ) := by
            refine Finset.sum_congr rfl fun n hn => ?_
            refine Finset.sum_congr rfl fun m hm => ?_
            rw [hterm n hn m hm]
  rw [h1]
  have h2 : (∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
      (c n * conj (c m) * ((((max n m : ℕ) : ℝ) ^ (-(2 * σ)) : ℝ) : ℂ)) *
        ((1 / (2 * σ) : ℝ) : ℂ))
      = Ssig * ((1 / (2 * σ) : ℝ) : ℂ) := by
    rw [hSsigdef]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.sum_mul]
  rw [h2]
  have habel := abel_max c (fun M : ℕ => (M:ℝ) ^ (-(2 * σ))) N
  have hSsigreal : ((Ssig.re : ℝ) : ℂ) = Ssig := by
    have h1 : Ssig = ((‖∑ n ∈ Finset.Icc 1 N, c n‖ ^ 2 * (N : ℝ) ^ (-(2 * σ)) +
        ∑ M ∈ Finset.Ico 1 N, ‖∑ n ∈ Finset.Icc 1 M, c n‖ ^ 2 *
          ((M : ℝ) ^ (-(2 * σ)) - ((M + 1 : ℕ) : ℝ) ^ (-(2 * σ)))) : ℝ) := by
      rw [hSsigdef]
      simpa only [Complex.ofReal_mul] using habel
    rw [h1]
    exact congrArg (fun r : ℝ => (r : ℂ)) (Complex.ofReal_re _)
  rw [Complex.ofReal_mul, hSsigreal]
  ring

lemma log_sq_mul_rpow_le {σ : ℝ} (hσ : 1 < σ) {y : ℝ} (hy : 1 ≤ y) :
    y ^ (1 - 2 * σ) * Real.log y ^ 2 ≤ 4 / (σ - 1) ^ 2 * y ^ (-σ) := by
  have hy0 : 0 < y := by linarith
  have hγ : 0 < σ - 1 := by linarith
  have hlog : Real.log y ≤ y ^ ((σ - 1) / 2) / ((σ - 1) / 2) :=
    Real.log_le_rpow_div hy0.le (by positivity)
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg hy
  have hsq : Real.log y ^ 2 ≤ (y ^ ((σ - 1) / 2) / ((σ - 1) / 2)) ^ 2 :=
    pow_le_pow_left₀ hlog0 hlog 2
  have hsq2 : (y ^ ((σ - 1) / 2) / ((σ - 1) / 2)) ^ 2 =
      4 / (σ - 1) ^ 2 * y ^ (σ - 1) := by
    have hp : (y ^ ((σ - 1) / 2)) ^ 2 = y ^ (σ - 1) := by
      rw [sq, ← Real.rpow_add hy0]
      congr 1
      ring
    rw [div_pow, hp]
    field_simp [hγ.ne']
    ring
  calc y ^ (1 - 2 * σ) * Real.log y ^ 2
      ≤ y ^ (1 - 2 * σ) * (4 / (σ - 1) ^ 2 * y ^ (σ - 1)) :=
        mul_le_mul_of_nonneg_left (le_trans hsq (le_of_eq hsq2))
          (Real.rpow_nonneg hy0.le _)
    _ = 4 / (σ - 1) ^ 2 * (y ^ (1 - 2 * σ) * y ^ (σ - 1)) := by ring
    _ = 4 / (σ - 1) ^ 2 * y ^ (-σ) := by
        congr 1
        rw [← Real.rpow_add hy0]
        congr 1
        ring

lemma plancherel_step_identity_c
    {c : ℕ → ℂ} (hc0 : c 0 = 0) (hcb : ∀ n : ℕ, ‖c n‖ ≤ Real.log n)
    {σ : ℝ} (hσ1 : 1 < σ)
    (hsum : Summable (fun n : ℕ => ‖c n‖ * (n:ℝ) ^ (-σ))) :
    let sfull : ℝ → ℝ := fun y => ‖∑ n ∈ Finset.Icc 1 ⌊y⌋₊, c n‖ ^ 2 * y ^ (-(1 + 2 * σ))
    ((∫ y in Set.Ioi (0:ℝ), sfull y)
      = (1 / (2 * Real.pi)) * ∫ y : ℝ,
          ‖∑' n : ℕ, c n * (((n:ℝ) ^ (-σ) : ℝ) : ℂ) * osc y n‖ ^ 2 * (σ ^ 2 + y ^ 2)⁻¹) ∧
    Integrable sfull (volume.restrict (Set.Ioi (0:ℝ))) := by
  intro sfull
  have hσ0 : 0 < σ := by linarith
  set b : ℕ → ℂ := fun n => c n * (((n:ℝ) ^ (-σ) : ℝ) : ℂ) with hbdef
  have hb0 : b 0 = 0 := by simp [hbdef, hc0]
  have hb_norm : ∀ n : ℕ, ‖b n‖ = ‖c n‖ * (n:ℝ) ^ (-σ) := by
    intro n
    simp only [hbdef]
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  have hb : Summable (fun n => ‖b n‖) := hsum.congr fun n => (hb_norm n).symm
  set g : ℝ → ℂ := fun y => ∑' n, b n * osc y n with hgdef
  set IN : ℕ → ℝ := fun N => ∫ y : ℝ,
    ‖∑ n ∈ Finset.Icc 1 N, b n * osc y n‖ ^ 2 * (σ ^ 2 + y ^ 2)⁻¹ with hIN
  set Iinf : ℝ := ∫ y : ℝ, ‖g y‖ ^ 2 * (σ ^ 2 + y ^ 2)⁻¹ with hIinf
  have hD : Tendsto IN atTop (𝓝 Iinf) := by
    have hcauchy := integrable_cauchy σ hσ0
    set B : ℝ := (∑' n, ‖b n‖) ^ 2 with hB
    have hB0 : 0 ≤ B := by positivity
    have hbound_int : Integrable (fun y : ℝ => B * (σ ^ 2 + y ^ 2)⁻¹) volume :=
      hcauchy.const_mul B
    have hwcont : Continuous (fun y : ℝ => (σ ^ 2 + y ^ 2)⁻¹) := by
      have h1 : Continuous (fun y : ℝ => σ ^ 2 + y ^ 2) := by fun_prop
      exact h1.inv₀ (fun y => by
        exact (add_pos_of_pos_of_nonneg (pow_pos hσ0 2) (sq_nonneg y)).ne')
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
  set Bracket : ℕ → ℝ := fun N =>
    ‖∑ n ∈ Finset.Icc 1 N, c n‖ ^ 2 * (N : ℝ) ^ (-(2 * σ)) +
      ∑ M ∈ Finset.Ico 1 N, ‖∑ n ∈ Finset.Icc 1 M, c n‖ ^ 2 *
        ((M : ℝ) ^ (-(2 * σ)) - ((M + 1 : ℕ) : ℝ) ^ (-(2 * σ))) with hBrdef
  set sN : ℕ → ℝ → ℂ := fun N y =>
    ∑ n ∈ Finset.Icc 1 N, if (n:ℝ) ≤ y then c n else 0 with hsNdef
  set fN : ℕ → ℝ → ℝ := fun N y => ‖sN N y‖ ^ 2 * y ^ (-(1 + 2 * σ)) with hfNdef
  have hfin : ∀ N, (∫ y in Set.Ioi (0:ℝ), fN N y) =
      (1 / (2 * Real.pi)) * IN N := by
    intro N
    have hfd := (finite_step_data_c c hσ0 N).2
    have hfd' : (∫ y in Set.Ioi (0:ℝ), fN N y) =
        (1 / (2 * σ)) * (∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
          c n * conj (c m) * ((((max n m : ℕ) : ℝ) ^ (-(2 * σ)) : ℝ) : ℂ)).re := by
      simpa only [fN, sN] using hfd
    have habel := abel_max c (fun M : ℕ => (M:ℝ) ^ (-(2 * σ))) N
    have hre : (∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
        c n * conj (c m) * ((((max n m : ℕ) : ℝ) ^ (-(2 * σ)) : ℝ) : ℂ)).re = Bracket N := by
      have h := congrArg Complex.re habel
      rw [Complex.ofReal_re] at h
      exact h
    have hpf := plancherel_finite c σ hσ0 N
    have hIN_eq : IN N = Real.pi / σ * Bracket N := by
      rw [hIN]
      dsimp only
      have hIntEq : (∫ y : ℝ,
          ‖∑ n ∈ Finset.Icc 1 N, b n * osc y n‖ ^ 2 * (σ ^ 2 + y ^ 2)⁻¹)
          = ∫ y : ℝ,
          ‖∑ n ∈ Finset.Icc 1 N, c n * (((n:ℝ) ^ (-σ) : ℝ) : ℂ) * osc y n‖ ^ 2 *
            (σ ^ 2 + y ^ 2)⁻¹ := by
        apply integral_congr_ae
        filter_upwards with y
        simp only [hbdef]
      rw [hIntEq, hpf]
    calc (∫ y in Set.Ioi (0:ℝ), fN N y)
        = (1 / (2 * σ)) * (∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
            c n * conj (c m) * ((((max n m : ℕ) : ℝ) ^ (-(2 * σ)) : ℝ) : ℂ)).re := hfd'
      _ = (1 / (2 * σ)) * Bracket N := by rw [hre]
      _ = (1 / (2 * Real.pi)) * IN N := by
          rw [hIN_eq]
          field_simp
          ring
  -- measurability of the finite approximants
  have hterm_meas : ∀ n : ℕ, Measurable (fun y : ℝ => if (n:ℝ) ≤ y then c n else 0) :=
    fun n => Measurable.ite measurableSet_Ici measurable_const measurable_const
  have hsN_meas : ∀ N, Measurable (sN N) := fun N =>
    Finset.measurable_sum _ (fun n _ => hterm_meas n)
  have hnorm_meas : ∀ N, Measurable (fun y => ‖sN N y‖) := fun N =>
    continuous_norm.measurable.comp (hsN_meas N)
  have hpow_meas : Measurable (fun y : ℝ => y ^ (-(1 + 2 * σ))) := measurable_id.pow_const _
  have hfN_meas : ∀ N, Measurable (fN N) := fun N =>
    ((hnorm_meas N).pow_const 2).mul hpow_meas
  -- the dominating function
  set γ : ℝ := σ - 1 with hγdef
  have hγ : 0 < γ := by rw [hγdef]; linarith
  set Cdom : ℝ := 4 / γ ^ 2 with hCdef
  have hCpos : 0 < Cdom := by rw [hCdef]; positivity
  set gdom : ℝ → ℝ := fun y => if (1:ℝ) ≤ y then Cdom * y ^ (-σ) else 0 with hgdom
  have hlog_bound : ∀ y : ℝ, 1 ≤ y →
      y ^ (1 - 2 * σ) * Real.log y ^ 2 ≤ Cdom * y ^ (-σ) := by
    intro y hy
    have h := log_sq_mul_rpow_le hσ1 hy
    simpa [Cdom, γ] using h
  have hboundN : ∀ N, ∀ y, 0 < y → ‖fN N y‖ ≤ gdom y := by
    intro N y hy0
    have hfN0 : 0 ≤ fN N y := by
      simp only [fN]
      exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hy0.le _)
    rw [Real.norm_of_nonneg hfN0]
    change fN N y ≤ (if (1:ℝ) ≤ y then Cdom * y ^ (-σ) else 0)
    by_cases hy1 : (1:ℝ) ≤ y
    · rw [if_pos hy1]
      have hsam : ‖sN N y‖ ≤ y * Real.log y := by
        have hterm_le : ∀ n ∈ Finset.Icc 1 N,
            ‖if (n:ℝ) ≤ y then c n else 0‖ ≤ if (n:ℝ) ≤ y then Real.log y else 0 := by
          intro n hn
          by_cases hny : (n:ℝ) ≤ y
          · simp only [if_pos hny]
            have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
            refine le_trans (hcb n) ?_
            exact Real.log_le_log (by exact_mod_cast hn1) hny
          · simp [hny]
        have h1 : ‖sN N y‖ ≤ ∑ n ∈ Finset.Icc 1 N, if (n:ℝ) ≤ y then Real.log y else 0 := by
          simp only [sN]
          refine le_trans (norm_sum_le _ _) ?_
          exact Finset.sum_le_sum hterm_le
        have hcount : (∑ n ∈ Finset.Icc 1 N, if (n:ℝ) ≤ y then Real.log y else 0) ≤
            y * Real.log y := by
          set t : Finset ℕ := Finset.Icc 1 ⌊y⌋₊ with htdef
          have hstep : (∑ n ∈ Finset.Icc 1 N, if (n:ℝ) ≤ y then Real.log y else 0)
              = ∑ n ∈ Finset.Icc 1 N, if n ∈ t then Real.log y else 0 := by
            refine Finset.sum_congr rfl fun n hn => ?_
            have hiff : (n:ℝ) ≤ y ↔ n ∈ t := by
              simp only [htdef, Finset.mem_Icc]
              constructor
              · intro h
                exact ⟨(Finset.mem_Icc.mp hn).1, (Nat.le_floor_iff hy0.le).mpr h⟩
              · intro h
                exact le_trans (by exact_mod_cast h.2) (Nat.floor_le hy0.le)
            by_cases h : (n:ℝ) ≤ y
            · have hmem := hiff.mp h
              simp [h, hmem]
            · have hnot : n ∉ t := fun hm => h (hiff.mpr hm)
              simp [h, hnot]
          rw [hstep, Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
          have hcard := Finset.card_le_card (Finset.inter_subset_right (s₁ := Finset.Icc 1 N) (s₂ := t))
          have htcard : t.card = ⌊y⌋₊ := by
            simp only [htdef]
            rw [Nat.card_Icc, Nat.add_sub_cancel]
          rw [htcard] at hcard
          have hcard' : (((Finset.Icc 1 N) ∩ t).card : ℝ) ≤ y :=
            le_trans (by exact_mod_cast hcard) (Nat.floor_le hy0.le)
          exact mul_le_mul_of_nonneg_right hcard' (Real.log_nonneg hy1)
        exact le_trans h1 hcount
      have hsquare : ‖sN N y‖ ^ 2 ≤ (y * Real.log y) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hsam 2
      have hstep1 : fN N y ≤ (y * Real.log y) ^ 2 * y ^ (-(1 + 2 * σ)) := by
        simp only [fN]
        exact mul_le_mul_of_nonneg_right hsquare (Real.rpow_nonneg hy0.le _)
      have hpow_eq : (y * Real.log y) ^ 2 * y ^ (-(1 + 2 * σ)) =
          y ^ (1 - 2 * σ) * Real.log y ^ 2 := by
        have hy2 : y ^ 2 = y ^ (2:ℝ) := (Real.rpow_natCast y 2).symm
        calc (y * Real.log y) ^ 2 * y ^ (-(1 + 2 * σ))
            = y ^ 2 * Real.log y ^ 2 * y ^ (-(1 + 2 * σ)) := by ring
          _ = (y ^ (2:ℝ) * y ^ (-(1 + 2 * σ))) * Real.log y ^ 2 := by rw [hy2]; ring
          _ = y ^ (1 - 2 * σ) * Real.log y ^ 2 := by
              rw [← Real.rpow_add hy0]
              congr 1
              ring
      calc fN N y ≤ (y * Real.log y) ^ 2 * y ^ (-(1 + 2 * σ)) := hstep1
        _ = y ^ (1 - 2 * σ) * Real.log y ^ 2 := hpow_eq
        _ ≤ Cdom * y ^ (-σ) := hlog_bound y hy1
    · rw [if_neg hy1]
      have hzero : sN N y = 0 := by
        simp only [sN]
        refine Finset.sum_eq_zero fun n hn => ?_
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have hny : ¬ ((n:ℝ) ≤ y) := by
          have : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn1
          linarith
        simp [hny]
      have hfzero : fN N y = 0 := by simp [fN, hzero]
      rw [hfzero]
  have hgdom_int : Integrable gdom (volume.restrict (Set.Ioi (0:ℝ))) := by
    have h1 : IntegrableOn (fun y : ℝ => Cdom * y ^ (-σ)) (Set.Ioi (1:ℝ)) volume :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : -σ < -1) one_pos).const_mul Cdom
    have h2 : IntegrableOn (fun y : ℝ => Cdom * y ^ (-σ)) (Set.Ici (1:ℝ)) volume :=
      h1.congr_set_ae (MeasureTheory.Ioi_ae_eq_Ici (μ := volume) (a := (1:ℝ))).symm
    have h3 : Integrable ((Set.Ici (1:ℝ)).indicator
        (fun y : ℝ => Cdom * y ^ (-σ))) volume :=
      (integrable_indicator_iff measurableSet_Ici).mpr h2
    refine (h3.integrableOn).congr_fun ?_ measurableSet_Ioi
    intro y hy
    change (Set.Ici (1:ℝ)).indicator (fun y : ℝ => Cdom * y ^ (-σ)) y = gdom y
    by_cases h : (1:ℝ) ≤ y
    · rw [Set.indicator_of_mem (show y ∈ Set.Ici (1:ℝ) from h)]
      change Cdom * y ^ (-σ) = (if (1:ℝ) ≤ y then Cdom * y ^ (-σ) else 0)
      rw [if_pos h]
    · rw [Set.indicator_of_not_mem (show y ∉ Set.Ici (1:ℝ) from h)]
      change 0 = (if (1:ℝ) ≤ y then Cdom * y ^ (-σ) else 0)
      rw [if_neg h]
  have hint_fN : ∀ N, Integrable (fN N) (volume.restrict (Set.Ioi (0:ℝ))) := by
    intro N
    have h := (finite_step_data_c c hσ0 N).1
    simpa only [fN, sN] using h
  have hdecay_floor : ∀ y : ℝ, 0 < y → sfull y = fN ⌊y⌋₊ y := by
    intro y hy0
    have hsum_eq : ‖∑ n ∈ Finset.Icc 1 ⌊y⌋₊, c n‖ =
        ‖sN ⌊y⌋₊ y‖ := by
      congr 1
      simp only [sN]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hiff : (n:ℝ) ≤ y ↔ n ≤ ⌊y⌋₊ := by
        constructor
        · intro h; exact (Nat.le_floor_iff hy0.le).mpr h
        · intro h; exact le_trans (by exact_mod_cast h) (Nat.floor_le hy0.le)
      simp [hiff.mpr (Finset.mem_Icc.mp hn).2]
    show ‖∑ n ∈ Finset.Icc 1 ⌊y⌋₊, c n‖ ^ 2 * y ^ (-(1 + 2 * σ)) =
      ‖sN ⌊y⌋₊ y‖ ^ 2 * y ^ (-(1 + 2 * σ))
    rw [hsum_eq]
  have hlim_ae : ∀ᵐ y ∂(volume.restrict (Set.Ioi (0:ℝ))),
      Tendsto (fun N => fN N y) atTop (𝓝 (sfull y)) := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with y hy
    have hy0 : 0 < y := hy
    have hconst : ∀ N ≥ ⌊y⌋₊, fN N y = sfull y := by
      intro N hN
      have hsum_eq : sN N y = ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, c n := by
        simp only [sN]
        rw [← Finset.sum_filter]
        congr 1
        ext n
        simp only [Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨h1, h2⟩, hny⟩
          exact ⟨h1, (Nat.le_floor_iff hy0.le).mpr hny⟩
        · rintro ⟨h1, h2⟩
          exact ⟨⟨h1, le_trans h2 hN⟩, (Nat.le_floor_iff hy0.le).mp h2⟩
      have hsf_eq : sfull y = ‖sN N y‖ ^ 2 * y ^ (-(1 + 2 * σ)) := by
        simp only [sfull, hsum_eq]
      rw [hsf_eq]
    exact tendsto_atTop_of_eventually_const (i₀ := ⌊y⌋₊) (x := sfull y)
      (fun N hN => hconst N hN)
  have hdom_ae : ∀ᵐ y ∂(volume.restrict (Set.Ioi (0:ℝ))), ‖sfull y‖ ≤ gdom y := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with y hy
    rw [hdecay_floor y hy]
    exact hboundN ⌊y⌋₊ y hy
  have hboundN_ae : ∀ N, ∀ᵐ y ∂(volume.restrict (Set.Ioi (0:ℝ))), ‖fN N y‖ ≤ gdom y := by
    intro N
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with y hy
    exact hboundN N y hy
  have hlim_int : Tendsto (fun N => ∫ y in Set.Ioi (0:ℝ), fN N y) atTop
      (𝓝 (∫ y in Set.Ioi (0:ℝ), sfull y)) := by
    refine tendsto_integral_of_dominated_convergence gdom
      (fun N => (hfN_meas N).aestronglyMeasurable) hgdom_int
      (fun N => hboundN_ae N) hlim_ae
  have hlim_fin : Tendsto (fun N => ∫ y in Set.Ioi (0:ℝ), fN N y) atTop
      (𝓝 ((1 / (2 * Real.pi)) * Iinf)) := by
    have h1 : Tendsto (fun N => (1 / (2 * Real.pi)) * IN N) atTop
        (𝓝 ((1 / (2 * Real.pi)) * Iinf)) := hD.const_mul _
    exact h1.congr' (Eventually.of_forall fun N => (hfin N).symm)
  have hEq_int : (∫ y in Set.Ioi (0:ℝ), sfull y) = (1 / (2 * Real.pi)) * Iinf :=
    tendsto_nhds_unique hlim_int hlim_fin
  have hsfull_meas : Measurable sfull := by
    have hsumNat : Measurable (fun N : ℕ => ‖∑ n ∈ Finset.Icc 1 N, c n‖ ^ 2) :=
      measurable_of_countable _
    have hcomp := hsumNat.comp (Nat.measurable_floor (R := ℝ))
    exact hcomp.mul hpow_meas
  have hsfull_int : Integrable sfull (volume.restrict (Set.Ioi (0:ℝ))) :=
    hgdom_int.mono' hsfull_meas.aestronglyMeasurable hdom_ae
  refine ⟨?_, hsfull_int⟩
  rw [hEq_int, hIinf]

lemma deriv_eq_tsum_c
    {f : ℕ → ℂ} (hf1 : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1)
    {x α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    let σ : ℝ := 1 + α
    let F : ℂ → ℂ := halaszEulerProduct f x
    let s : ℝ → ℂ := fun y => ((1 + α : ℝ) : ℂ) + (y : ℂ) * Complex.I
    ∀ y : ℝ, ‖deriv F (s y)‖ =
      ‖∑' n : ℕ, LSeries.logMul (cFt f x) n * (((n:ℝ) ^ (-σ) : ℝ) : ℂ) * osc y n‖ := by
  intro σ F s y
  have hσd : σ = 1 + α := rfl
  have hσ0 : 0 < σ := by linarith
  have hsσ : ∀ y : ℝ, s y = (σ : ℂ) + (y : ℂ) * Complex.I := fun y => by rw [hσd]
  have hsre : ∀ y : ℝ, (s y).re = σ := fun y => by rw [hsσ]; simp
  have hF : ∀ z : ℂ, 0 < z.re → F z = LSeries (cFt f x) z := fun z hz => by
    show halaszEulerProduct f x z = _
    rw [halaszEulerProduct_eq_dirichletSeries hf1 x hz, LSeries_eq_genDS _ (cFt_zero f x)]
    rfl
  have hFts : ∀ z : ℂ, 0 < z.re → LSeriesSummable (cFt f x) z :=
    fun z hz => summable_of_W _ x (norm_cFt_le_W hf1 x) z hz
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hmem : s y ∈ {z : ℂ | 0 < z.re} := by
    show 0 < (s y).re
    rw [hsre]
    exact hσ0
  have heq : F =ᶠ[𝓝 (s y)] LSeries (cFt f x) :=
    Filter.eventuallyEq_of_mem (hopen.mem_nhds hmem) fun z hz => hF z hz
  have habs : LSeries.abscissaOfAbsConv (cFt f x) < (s y).re :=
    abscissa_le_of _ 0 (fun u hu => hFts u (by rw [Complex.ofReal_re]; exact hu))
      (by rw [hsre]; exact hσ0)
  have h0 : LSeries.logMul (cFt f x) 0 = 0 := by
    change Complex.log (0:ℕ) * cFt f x 0 = 0
    rw [cFt_zero, mul_zero]
  rw [heq.deriv_eq, (LSeries_hasDerivAt habs).deriv, norm_neg,
    LSeries_eq_genDS _ h0, hsσ, genDS_line _ h0 σ y]

set_option maxHeartbeats 2000000 in
lemma cs_and_B_bound_c
    {f : ℕ → ℂ} (hf : IsMultiplicative f)
    (hf1 : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1)
    {x α : ℝ} (hx : 3 ≤ x) (hα : 0 < α) (hα1 : α ≤ 1) :
    (∫ y in Set.Ioc (2:ℝ) x,
        (2 : ℝ) * y ^ (-(2 + 2 * α)) *
          ‖∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n * (Real.log n : ℂ)‖)
      ≤ 2 * Real.sqrt (KeyProp.P x α) *
          Real.sqrt ((1 / (2 * Real.pi)) * ∫ y : ℝ,
            ‖deriv (halaszEulerProduct f x)
              (((1 + α : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 * ((1 + α) ^ 2 + y ^ 2)⁻¹) := by
  set T : ℝ → ℝ := fun y => ‖∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n * (Real.log n : ℂ)‖ with hTdef
  set P : ℝ := KeyProp.P x α with hPdef
  set B : ℝ := ∫ y in Set.Ioc (2:ℝ) x, T y ^ 2 * y ^ (-(3 + 2 * α)) with hBdef
  have hTmeas : Measurable T := by
    have hsum_meas : Measurable (fun y : ℝ =>
        ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n * (Real.log n : ℂ)) := by
      have hnat : Measurable (fun N : ℕ =>
          ∑ n ∈ Finset.Icc 1 N, f n * (Real.log n : ℂ)) := measurable_of_countable _
      exact hnat.comp (Nat.measurable_floor (R := ℝ))
    rw [hTdef]
    exact continuous_norm.measurable.comp hsum_meas
  have hT0 : ∀ y, 0 ≤ T y := fun y => norm_nonneg _
  have hT_le : ∀ y ∈ Set.Ioc (2:ℝ) x, T y ≤ x * Real.log x := by
    intro y hy
    have hy0 : 0 < y := by linarith [hy.1]
    have hlogx0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    have hNx : (⌊y⌋₊ : ℝ) ≤ x := le_trans (Nat.floor_le hy0.le) hy.2
    rw [hTdef]
    calc ‖∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n * (Real.log n : ℂ)‖
        ≤ ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ‖f n * (Real.log n : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊y⌋₊, Real.log x := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          have hny : (n:ℝ) ≤ y := by
            have h2 : n ≤ ⌊y⌋₊ := (Finset.mem_Icc.mp hn).2
            exact le_trans (by exact_mod_cast h2) (Nat.floor_le hy0.le)
          have hnlog0 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
          have hnlog : Real.log n ≤ Real.log x :=
            Real.log_le_log (by exact_mod_cast hn1) (le_trans hny hy.2)
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnlog0]
          calc ‖f n‖ * Real.log n ≤ 1 * Real.log n :=
                mul_le_mul_of_nonneg_right (hf1 n hn1) hnlog0
            _ = Real.log n := one_mul _
            _ ≤ Real.log x := hnlog
      _ = (⌊y⌋₊ : ℝ) * Real.log x := by simp
      _ ≤ x * Real.log x := mul_le_mul_of_nonneg_right hNx hlogx0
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
    have hTle : T y ≤ x * Real.log x := hT_le y hy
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
      (KeyProp.abs_integral_mul_le_sqrt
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
    simp only [KeyProp.P]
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
  -- the complex Plancherel step
  set c : ℕ → ℂ := fun n => LSeries.logMul (cFt f x) n with hcdef
  have hc0 : c 0 = 0 := by
    rw [hcdef]
    change Complex.log (0:ℕ) * cFt f x 0 = 0
    rw [cFt_zero, mul_zero]
  have hFt1 : ∀ n, ‖cFt f x n‖ ≤ 1 := fun n =>
    le_trans (norm_cFt_le_W hf1 x n) (W_le_one x n)
  have hc_bound : ∀ n : ℕ, ‖c n‖ ≤ Real.log n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [hc0]
      simp
    · have hn1 : 1 ≤ n := hn
      have hlog0 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
      have hcl : Complex.log (n:ℂ) = ((Real.log n : ℝ) : ℂ) := by
        rw [show (n:ℂ) = ((n:ℝ):ℂ) by push_cast; ring]
        exact (Complex.natCast_log).symm
      rw [hcdef]
      show ‖Complex.log (n:ℂ) * cFt f x n‖ ≤ Real.log n
      rw [norm_mul, hcl, Complex.norm_real, Real.norm_of_nonneg hlog0]
      calc Real.log n * ‖cFt f x n‖ ≤ Real.log n * 1 :=
            mul_le_mul_of_nonneg_left (hFt1 n) hlog0
        _ = Real.log n := mul_one _
  have hsum_c : Summable (fun n : ℕ => ‖c n‖ * (n:ℝ) ^ (-(1 + α))) := by
    refine Summable.of_nonneg_of_le
      (fun n => mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)) ?_
      (summable_log_rpow (1 + α) (by linarith))
    intro n
    exact mul_le_mul_of_nonneg_right (hc_bound n)
      (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hplan_pair := plancherel_step_identity_c (c := c) hc0 hc_bound
    (show (1:ℝ) < 1 + α by linarith) hsum_c
  have hplan_int : Integrable (fun y : ℝ =>
      ‖∑ n ∈ Finset.Icc 1 ⌊y⌋₊, c n‖ ^ 2 * y ^ (-(3 + 2 * α)))
      (volume.restrict (Set.Ioi (0:ℝ))) := by
    have h := hplan_pair.2
    simpa only [show -(1 + 2 * (1 + α)) = -(3 + 2 * α) by ring] using h
  have hplan_eq : (∫ y in Set.Ioi (0:ℝ),
      ‖∑ n ∈ Finset.Icc 1 ⌊y⌋₊, c n‖ ^ 2 * y ^ (-(3 + 2 * α)))
      = (1 / (2 * Real.pi)) * ∫ y : ℝ,
          ‖∑' n : ℕ, c n * (((n:ℝ) ^ (-(1 + α)) : ℝ) : ℂ) * osc y n‖ ^ 2 *
            ((1 + α) ^ 2 + y ^ 2)⁻¹ := by
    have h := hplan_pair.1
    simpa only [show -(1 + 2 * (1 + α)) = -(3 + 2 * α) by ring] using h
  have hTeq : ∀ y ∈ Set.Ioc (2:ℝ) x, T y =
      ‖∑ n ∈ Finset.Icc 1 ⌊y⌋₊, c n‖ := by
    intro y hy
    have hy0 : 0 < y := by linarith [hy.1]
    have hNx : (⌊y⌋₊ : ℝ) ≤ x := le_trans (Nat.floor_le hy0.le) hy.2
    have hsum_eq : (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n * (Real.log n : ℂ)) =
        ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, c n := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hnN : (n:ℝ) ≤ x :=
        le_trans (by exact_mod_cast (Finset.mem_Icc.mp hn).2) hNx
      have hFt : cFt f x n = f n := by
        simp only [cFt]
        exact halaszTruncatedFunction_eq_of_le x hf hn1 hnN
      have hcl : Complex.log (n:ℂ) = ((Real.log n : ℝ) : ℂ) := by
        rw [show (n:ℂ) = ((n:ℝ):ℂ) by push_cast; ring]
        exact (Complex.natCast_log).symm
      rw [hcdef]
      show f n * (Real.log n : ℂ) = LSeries.logMul (cFt f x) n
      rw [show LSeries.logMul (cFt f x) n = Complex.log (n:ℂ) * cFt f x n from rfl,
        hcl, hFt]
      ring
    rw [hTdef]
    change ‖∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n * (Real.log n : ℂ)‖ =
      ‖∑ n ∈ Finset.Icc 1 ⌊y⌋₊, c n‖
    rw [hsum_eq]
  have hB_le_E : B ≤ ∫ y in Set.Ioi (0:ℝ),
      ‖∑ n ∈ Finset.Icc 1 ⌊y⌋₊, c n‖ ^ 2 * y ^ (-(3 + 2 * α)) := by
    rw [hBdef]
    have hcongr : (∫ y in Set.Ioc (2:ℝ) x, T y ^ 2 * y ^ (-(3 + 2 * α)))
        = ∫ y in Set.Ioc (2:ℝ) x,
            ‖∑ n ∈ Finset.Icc 1 ⌊y⌋₊, c n‖ ^ 2 * y ^ (-(3 + 2 * α)) := by
      exact MeasureTheory.setIntegral_congr_fun hμ fun y hy => by rw [hTeq y hy]
    rw [hcongr]
    refine MeasureTheory.setIntegral_mono_set hplan_int ?_ ?_
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with y hy
      exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (le_of_lt hy) _)
    · filter_upwards with y hy
      exact (by linarith [hy.1] : (0:ℝ) < y)
  have hB_le_E' : B ≤ (1 / (2 * Real.pi)) * ∫ y : ℝ,
      ‖deriv (halaszEulerProduct f x)
        (((1 + α : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 * ((1 + α) ^ 2 + y ^ 2)⁻¹ := by
    have hInt_eq : (∫ y : ℝ,
        ‖deriv (halaszEulerProduct f x)
          (((1 + α : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 * ((1 + α) ^ 2 + y ^ 2)⁻¹)
        = ∫ y : ℝ,
          ‖∑' n : ℕ, c n * (((n:ℝ) ^ (-(1 + α)) : ℝ) : ℂ) * osc y n‖ ^ 2 *
            ((1 + α) ^ 2 + y ^ 2)⁻¹ := by
      apply integral_congr_ae
      filter_upwards with y
      rw [deriv_eq_tsum_c hf1 hα hα1]
    rw [hInt_eq, ← hplan_eq]
    exact hB_le_E
  have hsqrtB : Real.sqrt B ≤ Real.sqrt ((1 / (2 * Real.pi)) * ∫ y : ℝ,
      ‖deriv (halaszEulerProduct f x)
        (((1 + α : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 * ((1 + α) ^ 2 + y ^ 2)⁻¹) :=
    Real.sqrt_le_sqrt hB_le_E'
  exact le_trans hstep1 (mul_le_mul_of_nonneg_left hsqrtB
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))

lemma norm_halaszEulerProduct_vertical_le {f : ℕ → ℂ}
    (hf1 : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1)
    {x α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (t : ℝ) :
    ‖halaszEulerProduct f x (((1 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      ∑' n : ℕ, W x n * (n:ℝ) ^ (-(1 + α)) := by
  have hσ0 : 0 < 1 + α := by linarith
  set z : ℂ := ((1 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I with hzdef
  have hzre : 0 < z.re := by
    rw [hzdef]
    show 0 < (((1 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I).re
    simp
    linarith
  have hFz : halaszEulerProduct f x z = LSeries (cFt f x) z := by
    rw [halaszEulerProduct_eq_dirichletSeries hf1 x hzre, LSeries_eq_genDS _ (cFt_zero f x)]
    rfl
  have hzline : z = (((1 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I) := rfl
  rw [hzline] at hFz
  rw [hFz, LSeries_eq_genDS _ (cFt_zero f x), genDS_line _ (cFt_zero f x) (1 + α) t]
  have hbW : Summable (fun n : ℕ => W x n * (n:ℝ) ^ (-(1 + α))) :=
    summable_W x (1 + α) hσ0
  have hterm_eq : ∀ n : ℕ, ‖(cFt f x n * (((n:ℝ) ^ (-(1 + α)) : ℝ) : ℂ)) * osc t n‖
      = ‖cFt f x n‖ * (n:ℝ) ^ (-(1 + α)) := by
    intro n
    rw [norm_mul, norm_mul, norm_osc, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  have hb : Summable (fun n : ℕ => ‖(cFt f x n * (((n:ℝ) ^ (-(1 + α)) : ℝ) : ℂ)) *
      osc t n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ hbW
    intro n
    rw [hterm_eq n]
    exact mul_le_mul_of_nonneg_right (norm_cFt_le_W hf1 x n)
      (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  refine le_trans (norm_tsum_le_tsum_norm hb) ?_
  calc (∑' n : ℕ, ‖(cFt f x n * (((n:ℝ) ^ (-(1 + α)) : ℝ) : ℂ)) * osc t n‖)
      = ∑' n : ℕ, ‖cFt f x n‖ * (n:ℝ) ^ (-(1 + α)) := tsum_congr hterm_eq
    _ ≤ ∑' n : ℕ, W x n * (n:ℝ) ^ (-(1 + α)) := by
        refine tsum_le_tsum (fun n => ?_) ?_ hbW
        · exact mul_le_mul_of_nonneg_right (norm_cFt_le_W hf1 x n)
            (Real.rpow_nonneg (Nat.cast_nonneg n) _)
        · refine Summable.of_nonneg_of_le
            (fun n => mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)) ?_ hbW
          intro n
          exact mul_le_mul_of_nonneg_right (norm_cFt_le_W hf1 x n)
            (Real.rpow_nonneg (Nat.cast_nonneg n) _)

lemma halaszSupNormFun_le_W_tsum {f : ℕ → ℂ}
    (hf1 : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1)
    {x α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (T : ℝ) :
    halaszSupNormFun (halaszEulerProduct f x) (1 + α) T ≤
      ∑' n : ℕ, W x n * (n:ℝ) ^ (-(1 + α)) := by
  have hσ0 : 0 < 1 + α := by linarith
  have hB0 : 0 ≤ ∑' n : ℕ, W x n * (n:ℝ) ^ (-(1 + α)) :=
    tsum_nonneg fun n => mul_nonneg (W_nonneg x n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  exact halaszSupNorm_le_of_bound hB0 fun t _ =>
    norm_halaszEulerProduct_vertical_le hf1 hα hα1 t

lemma ciSup_Icc_eq_iSup_rat (g : ℝ → ℝ) (hg : Continuous g) (hg0 : ∀ y, 0 ≤ g y)
    {T : ℝ} (hT : 0 < T) :
    (⨆ y ∈ Set.Icc (-T) T, g y) =
      ⨆ q : ℚ, if (q:ℝ) ∈ Set.Icc (-T) T then g (q:ℝ) else 0 := by
  set Sreal : ℝ := ⨆ y ∈ Set.Icc (-T) T, g y with hSrealdef
  set Srat : ℝ := ⨆ q : ℚ, if (q:ℝ) ∈ Set.Icc (-T) T then g (q:ℝ) else 0 with hSratdef
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-T) T) (f := g) hg.continuousOn
  have hBdd_real : BddAbove (Set.range fun y : ℝ =>
      ⨆ (_ : y ∈ Set.Icc (-T) T), g y) := by
    refine ⟨max C 0, ?_⟩
    rintro _ ⟨y, rfl⟩
    change (⨆ (_ : y ∈ Set.Icc (-T) T), g y) ≤ max C 0
    by_cases hy : y ∈ Set.Icc (-T) T
    · rw [ciSup_pos hy]
      have h1 : g y ≤ ‖g y‖ := le_abs_self (g y)
      have h2 : ‖g y‖ ≤ C := hC y hy
      exact le_trans h1 (le_trans h2 (le_max_left _ _))
    · rw [show (⨆ (_ : y ∈ Set.Icc (-T) T), g y) = 0 by simp [hy]]
      exact le_max_right _ _
  have hSreal0 : 0 ≤ Sreal := by
    have h0mem : (0 : ℝ) ∈ Set.Icc (-T) T := ⟨by linarith, by linarith⟩
    have h := le_ciSup hBdd_real (0 : ℝ)
    rw [ciSup_pos h0mem] at h
    exact le_trans (hg0 0) h
  have hterm_le_real : ∀ q : ℚ,
      (if (q:ℝ) ∈ Set.Icc (-T) T then g (q:ℝ) else 0) ≤ Sreal := by
    intro q
    by_cases hq : (q:ℝ) ∈ Set.Icc (-T) T
    · rw [if_pos hq]
      have h := le_ciSup hBdd_real (q:ℝ)
      rwa [ciSup_pos hq] at h
    · rw [if_neg hq]
      exact hSreal0
  have hBdd_rat : BddAbove (Set.range fun q : ℚ =>
      if (q:ℝ) ∈ Set.Icc (-T) T then g (q:ℝ) else 0) := by
    refine ⟨Sreal, ?_⟩
    rintro _ ⟨q, rfl⟩
    exact hterm_le_real q
  have hSrat_le_real : Srat ≤ Sreal := by
    rw [hSratdef]
    exact ciSup_le hterm_le_real
  have hSrat0 : 0 ≤ Srat := by
    have h0rat : ((0 : ℚ) : ℝ) ∈ Set.Icc (-T) T := by
      simp only [Rat.cast_zero]
      exact ⟨by linarith, by linarith⟩
    have h := le_ciSup hBdd_rat (0 : ℚ)
    have h' : (if ((0 : ℚ) : ℝ) ∈ Set.Icc (-T) T then g (((0 : ℚ) : ℝ)) else 0) ≤ Srat := h
    rw [if_pos h0rat] at h'
    simp only [Rat.cast_zero] at h'
    exact le_trans (hg0 0) h'
  have hreal_le_rat : Sreal ≤ Srat := by
    rw [hSrealdef]
    refine ciSup_le fun y => ?_
    by_cases hy : y ∈ Set.Icc (-T) T
    · rw [ciSup_pos hy]
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hcont_at : ContinuousAt g y := hg.continuousAt
      rw [Metric.continuousAt_iff] at hcont_at
      obtain ⟨δ, hδpos, hδ⟩ := hcont_at ε hε
      set L : ℝ := max (-T) (y - δ / 2) with hLdef
      set U : ℝ := min T (y + δ / 2) with hUdef
      have hLU : L < U := by
        rw [hLdef, hUdef]
        exact max_lt (lt_min (by linarith [hT]) (by linarith [hy.1, hδpos]))
          (lt_min (by linarith [hy.2, hδpos]) (by linarith))
      obtain ⟨q, hqL, hqU⟩ := exists_rat_btwn hLU
      have hqIcc : (q:ℝ) ∈ Set.Icc (-T) T := by
        constructor
        · have h1 : -T ≤ L := le_max_left _ _
          linarith
        · have h1 : U ≤ T := min_le_left _ _
          linarith
      have hdist : dist (q:ℝ) y < δ := by
        rw [Real.dist_eq, abs_lt]
        constructor
        · have h1 : y - δ / 2 ≤ L := le_max_right _ _
          linarith
        · have h1 : U ≤ y + δ / 2 := min_le_right _ _
          linarith
      have hclose := hδ hdist
      have hq_le : g (q:ℝ) ≤ Srat := by
        have h := le_ciSup hBdd_rat q
        have h' : (if (q:ℝ) ∈ Set.Icc (-T) T then g (q:ℝ) else 0) ≤ Srat := h
        rwa [if_pos hqIcc] at h'
      have hdiff : g y < g (q:ℝ) + ε := by
        rw [Real.dist_eq, abs_lt] at hclose
        linarith [hclose.1]
      linarith
    · rw [show (⨆ (_ : y ∈ Set.Icc (-T) T), g y) = 0 by simp [hy]]
      exact hSrat0
  exact le_antisymm hreal_le_rat hSrat_le_real

lemma halaszSupNormFun_eq_iSup_rat {F : ℂ → ℂ}
    (hF : ContinuousOn F {z : ℂ | 0 < z.re}) {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) :
    halaszSupNormFun F σ T =
      ⨆ q : ℚ, if (q:ℝ) ∈ Set.Icc (-T) T then
        ‖F (((σ:ℝ) : ℂ) + ((q:ℝ) : ℂ) * Complex.I)‖ else 0 := by
  set g : ℝ → ℝ := fun y => ‖F ((σ:ℂ) + (y:ℂ) * Complex.I)‖ with hgdef
  have hcont : Continuous g := by
    have hline : Continuous (fun y : ℝ => (σ:ℂ) + (y:ℂ) * Complex.I) := by fun_prop
    have hmaps : ∀ y : ℝ, ((σ:ℂ) + (y:ℂ) * Complex.I) ∈ {z : ℂ | 0 < z.re} := by
      intro y
      show 0 < ((σ:ℂ) + (y:ℂ) * Complex.I).re
      simp [hσ]
    have hcomp : Continuous (fun y : ℝ => F ((σ:ℂ) + (y:ℂ) * Complex.I)) :=
      hF.comp_continuous hline hmaps
    exact hcomp.norm
  have h := ciSup_Icc_eq_iSup_rat g hcont (fun y => norm_nonneg _) hT
  change (⨆ y ∈ Set.Icc (-T) T, g y) = _
  rw [h]

lemma integral_m_sq_bound {x : ℝ} (hx : 3 ≤ x) :
    ∫ α in (0 : ℝ)..1, (KeyProp.m x α) ^ 2 ≤ 2 * Real.log x := by
  have hL : 1 ≤ Real.log x := one_le_log_of_three_le hx
  have hL0 : 0 < Real.log x := by linarith
  set a : ℝ := 1 / Real.log x with ha
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 := by
    rw [ha, div_le_one hL0]
    exact hL
  have hint1 : IntervalIntegrable (fun α : ℝ => (KeyProp.m x α) ^ 2) volume (0:ℝ) a := by
    have hconst : IntervalIntegrable (fun _ : ℝ => (Real.log x) ^ 2) volume (0:ℝ) a :=
      intervalIntegral.intervalIntegrable_const _
    refine hconst.congr ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with α hα
    rw [Set.uIoc_of_le (le_of_lt ha0)] at hα
    rw [KeyProp.m_eq_const_on hx ha hα]
  have hint2 : IntervalIntegrable (fun α : ℝ => (KeyProp.m x α) ^ 2) volume a 1 := by
    have hint0 : IntervalIntegrable (fun α : ℝ => (1 / α) ^ 2) volume a 1 := by
      have hc : ContinuousOn (fun α : ℝ => (1 / α) ^ 2) (Set.uIcc a 1) := by
        refine ContinuousOn.pow ?_ 2
        refine continuousOn_const.div continuousOn_id ?_
        intro α hα
        rw [Set.uIcc_of_le ha1] at hα
        have : 0 < α := lt_of_lt_of_le ha0 hα.1
        linarith
      exact hc.intervalIntegrable
    refine hint0.congr ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with α hα
    rw [Set.uIoc_of_le ha1] at hα
    rw [KeyProp.m_eq_inv_on hx ha hα]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  rw [← hsplit]
  have h1 : ∫ α in (0:ℝ)..a, (KeyProp.m x α) ^ 2 = Real.log x := by
    have hcongr : ∫ α in (0:ℝ)..a, (KeyProp.m x α) ^ 2 =
        ∫ α in (0:ℝ)..a, (fun _ : ℝ => (Real.log x) ^ 2) α := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [← MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with α hα
      rw [Set.uIoc_of_le (le_of_lt ha0)] at hα
      rw [KeyProp.m_eq_const_on hx ha hα]
    rw [hcongr, intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul]
    rw [ha]
    field_simp [hL0]
    ring
  have h2 : ∫ α in a..1, (KeyProp.m x α) ^ 2 = Real.log x - 1 := by
    have hcongr : ∫ α in a..1, (KeyProp.m x α) ^ 2 =
        ∫ α in a..1, (fun α : ℝ => (1 / α) ^ 2) α := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [← MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with α hα
      rw [Set.uIoc_of_le ha1] at hα
      rw [KeyProp.m_eq_inv_on hx ha hα]
    rw [hcongr]
    have hderiv : ∀ y ∈ Set.uIcc a 1, HasDerivAt (fun t : ℝ => -(1 / t)) (1 / y ^ 2) y := by
      intro y hy
      rw [Set.uIcc_of_le ha1] at hy
      have hy0 : y ≠ 0 := by linarith [hy.1, ha0]
      have h := (hasDerivAt_inv hy0).const_mul (-1)
      convert h using 1
      · funext t; ring
      · field_simp [hy0]
    have hint : IntervalIntegrable (fun y : ℝ => 1 / y ^ 2) volume a 1 := by
      have hc : ContinuousOn (fun y : ℝ => 1 / y ^ 2) (Set.uIcc a 1) := by
        refine continuousOn_const.div (continuousOn_id.pow 2) ?_
        intro y hy
        rw [Set.uIcc_of_le ha1] at hy
        exact pow_ne_zero 2 (by linarith [hy.1, ha0])
      exact hc.intervalIntegrable
    have heqfun : (fun α : ℝ => (1 / α) ^ 2) = fun y => 1 / y ^ 2 := by
      funext y; ring
    rw [heqfun, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hdiv : 1 / a = Real.log x := by
      rw [ha, one_div_one_div]
    rw [hdiv]
    ring
  rw [h1, h2]
  linarith

lemma aemeasurable_keyIntegrand {f : ℕ → ℂ}
    (hf1 : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) {x T : ℝ} (hx : 3 ≤ x) (hT : 0 < T) :
    AEMeasurable (fun α : ℝ =>
      KeyProp.P x α * halaszSupNormFun (halaszEulerProduct f x) (1 + α) T)
      (volume.restrict (Set.Ioc (0:ℝ) 1)) := by
  have hxpos : 0 < x := by linarith
  set F : ℂ → ℂ := fun z => halaszEulerProduct f x z with hFdef
  have hF_cont : ContinuousOn F {z : ℂ | 0 < z.re} :=
    (halaszEulerProduct_differentiableOn hf1 x).continuousOn
  have hP_cont : ContinuousOn (fun α : ℝ => KeyProp.P x α) (Set.Ioc (0:ℝ) 1) := by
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
  have hM_aemeas : AEMeasurable (fun α : ℝ =>
      halaszSupNormFun (halaszEulerProduct f x) (1 + α) T)
      (volume.restrict (Set.Ioc (0:ℝ) 1)) := by
    have hqterm : ∀ q : ℚ, AEMeasurable (fun α : ℝ =>
        if (q:ℝ) ∈ Set.Icc (-T) T then
          ‖halaszEulerProduct f x (((1 + α : ℝ) : ℂ) + ((q:ℝ) : ℂ) * Complex.I)‖
        else 0) (volume.restrict (Set.Ioc (0:ℝ) 1)) := by
      intro q
      by_cases hq : (q:ℝ) ∈ Set.Icc (-T) T
      · have hcongr : (fun α : ℝ =>
            if (q:ℝ) ∈ Set.Icc (-T) T then
              ‖halaszEulerProduct f x (((1 + α : ℝ) : ℂ) + ((q:ℝ) : ℂ) * Complex.I)‖
            else 0)
            = fun α : ℝ =>
              ‖halaszEulerProduct f x (((1 + α : ℝ) : ℂ) + ((q:ℝ) : ℂ) * Complex.I)‖ := by
          funext α; rw [if_pos hq]
        rw [hcongr]
        have hline : ContinuousOn (fun α : ℝ =>
            ((1 + α : ℝ) : ℂ) + ((q:ℝ) : ℂ) * Complex.I) (Set.Ioc (0:ℝ) 1) := by
          fun_prop
        have hmaps : Set.MapsTo (fun α : ℝ =>
            ((1 + α : ℝ) : ℂ) + ((q:ℝ) : ℂ) * Complex.I) (Set.Ioc (0:ℝ) 1)
            {z : ℂ | 0 < z.re} := by
          intro α hα
          show 0 < ((((1 + α : ℝ) : ℂ) + ((q:ℝ) : ℂ) * Complex.I).re)
          simp
          linarith [hα.1]
        have hcomp : ContinuousOn (fun α : ℝ =>
            halaszEulerProduct f x (((1 + α : ℝ) : ℂ) + ((q:ℝ) : ℂ) * Complex.I))
            (Set.Ioc (0:ℝ) 1) :=
          hF_cont.comp hline hmaps
        exact (hcomp.norm.aestronglyMeasurable measurableSet_Ioc).aemeasurable
      · have hcongr : (fun α : ℝ =>
            if (q:ℝ) ∈ Set.Icc (-T) T then
              ‖halaszEulerProduct f x (((1 + α : ℝ) : ℂ) + ((q:ℝ) : ℂ) * Complex.I)‖
            else 0)
            = fun _ : ℝ => (0:ℝ) := by
          funext α; rw [if_neg hq]
        rw [hcongr]
        exact aemeasurable_const
    have hsup_aemeas : AEMeasurable (fun α : ℝ => ⨆ q : ℚ,
        if (q:ℝ) ∈ Set.Icc (-T) T then
          ‖halaszEulerProduct f x (((1 + α : ℝ) : ℂ) + ((q:ℝ) : ℂ) * Complex.I)‖
        else 0) (volume.restrict (Set.Ioc (0:ℝ) 1)) :=
      AEMeasurable.iSup hqterm
    refine hsup_aemeas.congr ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with α hα
    exact (halaszSupNormFun_eq_iSup_rat hF_cont
      (show 0 < (1 + α : ℝ) by linarith [hα.1]) hT).symm
  have hP_aemeas : AEMeasurable (fun α : ℝ => KeyProp.P x α)
      (volume.restrict (Set.Ioc (0:ℝ) 1)) :=
    hP_cont.aemeasurable measurableSet_Ioc
  exact hP_aemeas.mul hM_aemeas

lemma intervalIntegrable_keyIntegrand {f : ℕ → ℂ}
    (hf1 : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1)
    {x T : ℝ} (hx : 3 ≤ x) (hT : 0 < T) :
    IntervalIntegrable (fun α : ℝ =>
      KeyProp.P x α * halaszSupNormFun (halaszEulerProduct f x) (1 + α) T)
      volume (0:ℝ) 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0:ℝ) ≤ 1)]
  obtain ⟨CW, hCW, hW⟩ := W_bound
  have hae : AEStronglyMeasurable (fun α : ℝ =>
      KeyProp.P x α * halaszSupNormFun (halaszEulerProduct f x) (1 + α) T)
      (volume.restrict (Set.Ioc (0:ℝ) 1)) :=
    (aemeasurable_keyIntegrand hf1 hx hT).aestronglyMeasurable
  refine Integrable.mono' (integrable_const (CW * (Real.log x) ^ 2)) hae ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with α hα
  have hα0 : 0 < α := hα.1
  have hα1 : α ≤ 1 := hα.2
  have hxpos : 0 < x := by linarith
  have hL0 : 0 < Real.log x := Real.log_pos (by linarith)
  have hP_nonneg : 0 ≤ KeyProp.P x α := KeyProp.P_nonneg (by linarith) hα0
  have hP_le_m : KeyProp.P x α ≤ KeyProp.m x α := KeyProp.P_le_m hxpos hα0
  have hm_nonneg : 0 ≤ KeyProp.m x α := by
    rw [KeyProp.m]
    exact le_min (Real.log_nonneg (by linarith)) (le_of_lt (one_div_pos.mpr hα0))
  have hm_le_log : KeyProp.m x α ≤ Real.log x := by
    rw [KeyProp.m]; exact min_le_left _ _
  have hM_nonneg : 0 ≤ halaszSupNormFun (halaszEulerProduct f x) (1 + α) T := by
    have hB0 : 0 ≤ ∑' n : ℕ, W x n * (n:ℝ) ^ (-(1 + α)) :=
      tsum_nonneg fun n => mul_nonneg (W_nonneg x n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    have hbdd : BddAbove (Set.range fun t : ℝ =>
        ⨆ (_ : t ∈ Set.Icc (-T) T),
          ‖halaszEulerProduct f x (((1 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖) :=
      halaszSupNorm_bddAbove_of_bound hB0 (fun t _ =>
        norm_halaszEulerProduct_vertical_le hf1 hα0 hα1 t)
    have h0mem : (0:ℝ) ∈ Set.Icc (-T) T := ⟨by linarith, by linarith⟩
    have hle := le_halaszSupNorm_of_mem (A := halaszEulerProduct f x) (σ := 1 + α)
      (T := T) h0mem hbdd
    exact le_trans (norm_nonneg _) hle
  have hM_le : halaszSupNormFun (halaszEulerProduct f x) (1 + α) T ≤
      CW * KeyProp.m x α := by
    refine le_trans (halaszSupNormFun_le_W_tsum hf1 hα0 hα1 T) ?_
    have h := hW x hx α hα0 (by linarith)
    simpa only [KeyProp.m] using h
  have hprod_nonneg : 0 ≤ KeyProp.P x α * halaszSupNormFun (halaszEulerProduct f x) (1 + α) T :=
    mul_nonneg hP_nonneg hM_nonneg
  rw [Real.norm_of_nonneg hprod_nonneg]
  calc KeyProp.P x α * halaszSupNormFun (halaszEulerProduct f x) (1 + α) T
      ≤ KeyProp.m x α * (CW * KeyProp.m x α) :=
        mul_le_mul hP_le_m hM_le hM_nonneg (by linarith)
    _ = CW * (KeyProp.m x α) ^ 2 := by ring
    _ ≤ CW * (Real.log x) ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ hCW.le
        exact pow_le_pow_left₀ hm_nonneg hm_le_log 2

lemma sqrt_add_le_sqrt_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  have hsq : (Real.sqrt a + Real.sqrt b) ^ 2 = a + b + 2 * (Real.sqrt a * Real.sqrt b) := by
    rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
    ring
  have hab : 0 ≤ 2 * (Real.sqrt a * Real.sqrt b) :=
    mul_nonneg (by norm_num) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hle : a + b ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by rw [hsq]; linarith
  calc Real.sqrt (a + b) ≤ Real.sqrt ((Real.sqrt a + Real.sqrt b) ^ 2) :=
        Real.sqrt_le_sqrt hle
    _ = Real.sqrt a + Real.sqrt b :=
        Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

set_option maxHeartbeats 4000000 in
lemma l2_sharp_complex :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℕ → ℂ, IsMultiplicative f →
      (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) →
      ∀ x T α : ℝ, 3 ≤ x → 1 ≤ T → 0 < α → α ≤ 1 →
        let F : ℂ → ℂ := halaszEulerProduct f x
        let s : ℝ → ℂ := fun y => ((1 + α : ℝ) : ℂ) + (y : ℂ) * Complex.I
        let m : ℝ := min (Real.log x) (1 / α)
        let P : ℝ := (1 - x ^ (-(2 * α))) / (2 * α)
        MeasureTheory.Integrable (fun y : ℝ => ‖deriv F (s y) / s y‖ ^ 2) ∧
        Real.sqrt P * Real.sqrt ((1 / (2 * Real.pi)) *
            ∫ y : ℝ, ‖deriv F (s y) / s y‖ ^ 2) ≤
          halaszSupNormFun F (1 + α) T * P + C * (m + m ^ 2 / T) := by
  obtain ⟨CW, hCW, hW⟩ := W_bound
  obtain ⟨CL, hCL, hWL⟩ := W_log_bound
  obtain ⟨CH, hCH, hHa⟩ := Ha_sum_le_complex
  obtain ⟨CQ, hCQ, hQ⟩ := Q_bound_complex
  have hK := K0_pos
  have hS2 := S2_nonneg
  set Cv : ℝ := 16 * K0 * CW with hCv
  have hCv0 : 0 ≤ Cv := by positivity
  set cπ : ℝ := Real.sqrt (1 / (2 * Real.pi)) with hcpi
  have hcpi0 : 0 ≤ cπ := Real.sqrt_nonneg _
  have hcpi_sqrt : cπ * Real.sqrt (2 * Real.pi) = 1 := by
    rw [hcpi, ← Real.sqrt_mul (by positivity : (0:ℝ) ≤ 1 / (2 * Real.pi))]
    have h1 : (1 / (2 * Real.pi)) * (2 * Real.pi) = 1 := by field_simp
    rw [h1, Real.sqrt_one]
  set Cfin : ℝ := 1 + (CQ / 2) * CW + 2 * CH + CH * CQ
      + 4 * CH * cπ * Real.sqrt Cv
      + cπ * 2 * Real.sqrt K0 * Real.sqrt S2
      + cπ * 2 * Real.sqrt K0 * Real.sqrt CL with hCfin
  have hCfinpos : 0 < Cfin := by
    rw [hCfin]
    have hCQ2 : 0 ≤ CQ / 2 := by linarith [hCQ]
    have hCH0 : 0 ≤ CH := le_of_lt hCH
    have hCW0 : 0 ≤ CW := le_of_lt hCW
    have hCHCQ : 0 ≤ CH * CQ := mul_nonneg hCH0 (le_of_lt hCQ)
    have hsq1 : 0 ≤ Real.sqrt Cv := Real.sqrt_nonneg _
    have hsq2 : 0 ≤ Real.sqrt S2 := Real.sqrt_nonneg _
    have hsq3 : 0 ≤ Real.sqrt CL := Real.sqrt_nonneg _
    have hsqK : 0 ≤ Real.sqrt K0 := Real.sqrt_nonneg _
    have hterm1 : 0 ≤ (CQ / 2) * CW := mul_nonneg hCQ2 hCW0
    have hterm2 : 0 ≤ 2 * CH := by linarith
    have hterm3 : 0 ≤ 4 * CH * cπ * Real.sqrt Cv := by positivity
    have hterm4 : 0 ≤ cπ * 2 * Real.sqrt K0 * Real.sqrt S2 := by positivity
    have hterm5 : 0 ≤ cπ * 2 * Real.sqrt K0 * Real.sqrt CL := by positivity
    linarith
  refine ⟨Cfin, hCfinpos, fun f hf hf1 x T α hx hT hα hα1 => ?_⟩
  intro F s m
  have hT0 : 0 < T := by linarith
  have hL1 : 1 ≤ Real.log x := one_le_log_of_three_le hx
  have hm1 : 1 ≤ m := le_min hL1 (by rw [le_div_iff₀ hα]; linarith)
  have hm0 : 0 ≤ m := by linarith
  obtain ⟨σ, hσd⟩ : ∃ σ : ℝ, σ = 1 + α := ⟨_, rfl⟩
  have hσ1 : 1 < σ := by linarith
  have hσ0 : 0 < σ := by linarith
  have hsσ : ∀ y, s y = (σ : ℂ) + (y : ℂ) * Complex.I := fun y => by rw [hσd]
  have hsre : ∀ y, (s y).re = σ := fun y => by rw [hsσ]; simp
  have hFt1 : ∀ n, ‖cFt f x n‖ ≤ 1 := fun n => le_trans (norm_cFt_le_W hf1 x n) (W_le_one x n)
  have hGt1 : ∀ n, ‖cGt f x n‖ ≤ 1 := fun n => le_trans (norm_cGt_le_W hf1 x n) (W_le_one x n)
  have hrpow : ∀ (n : ℕ) (e : ℝ), 0 ≤ (n : ℝ) ^ e := fun n e =>
    Real.rpow_nonneg (Nat.cast_nonneg n) e
  -- the series for `F`
  have hF : ∀ z : ℂ, 0 < z.re → F z = LSeries (cFt f x) z := fun z hz => by
    show halaszEulerProduct f x z = _
    rw [halaszEulerProduct_eq_dirichletSeries hf1 x hz, LSeries_eq_genDS _ (cFt_zero f x)]
    rfl
  have hFts : ∀ z : ℂ, 0 < z.re → LSeriesSummable (cFt f x) z :=
    fun z hz => summable_of_W _ x (norm_cFt_le_W hf1 x) z hz
  -- `Msum` bounds `‖F‖` everywhere and is bounded by `CW * m`
  obtain ⟨Msum, hMsumd⟩ : ∃ Msum : ℝ, Msum = ∑' n : ℕ, ‖cFt f x n‖ * (n : ℝ) ^ (-σ) := ⟨_, rfl⟩
  have hbF : Summable (fun n : ℕ => ‖cFt f x n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (summable_W x σ hσ0)
    rw [norm_coeff]
    exact mul_le_mul_of_nonneg_right (norm_cFt_le_W hf1 x n) (hrpow n _)
  have hMsum0 : 0 ≤ Msum := hMsumd ▸ tsum_nonneg fun n => mul_nonneg (norm_nonneg _) (hrpow n _)
  have hMsum_le : Msum ≤ CW * m := by
    have h1 := hW x hx α hα (by linarith)
    refine le_trans ?_ h1
    rw [hMsumd, hσd]
    refine tsum_le_tsum (fun n => mul_le_mul_of_nonneg_right (norm_cFt_le_W hf1 x n) (hrpow n _))
      ?_ (summable_W x _ (by linarith))
    rw [← hσd]
    exact hbF.congr fun n => norm_coeff _ _ _
  have hF_sum_le : ∀ y : ℝ, ‖F (s y)‖ ≤ Msum := by
    intro y
    rw [hF _ (by rw [hsre]; exact hσ0), LSeries_eq_genDS _ (cFt_zero f x), hsσ,
      genDS_line _ (cFt_zero f x)]
    refine le_trans (norm_tsum_osc_le _ hbF y) (le_of_eq ?_)
    rw [hMsumd]
    exact tsum_congr fun n => norm_coeff _ _ _
  -- the sup norm `M = sup_{|y| ≤ T} ‖F(1+α+iy)‖`
  obtain ⟨M, hMd⟩ : ∃ M : ℝ, M = halaszSupNormFun F (1 + α) T := ⟨_, rfl⟩
  have hMbdd : BddAbove (Set.range fun t =>
      ⨆ (_ : t ∈ Set.Icc (-T) T), ‖F (((1 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖) :=
    halaszSupNorm_bddAbove_of_bound hMsum0 (fun t _ => hF_sum_le t)
  have hM_le_sum : M ≤ Msum := by
    rw [hMd]
    exact halaszSupNorm_le_of_bound hMsum0 (fun t _ => hF_sum_le t)
  have hM0 : 0 ≤ M := by
    have h0mem : (0 : ℝ) ∈ Set.Icc (-T) T := by
      rw [Set.mem_Icc]; constructor <;> linarith
    have hle := le_halaszSupNorm_of_mem (A := F) (σ := 1 + α) (T := T) h0mem hMbdd
    rw [← hMd] at hle
    exact le_trans (norm_nonneg _) hle
  have hM_le : M ≤ CW * m := le_trans hM_le_sum hMsum_le
  have hFle : ∀ y : ℝ, |y| ≤ T → ‖F (s y)‖ ≤ M := by
    intro y hy
    have hyI : y ∈ Set.Icc (-T) T := by
      rw [Set.mem_Icc]; exact abs_le.mp hy
    have hle := le_halaszSupNorm_of_mem (A := F) (σ := 1 + α) (T := T) hyI hMbdd
    rw [← hMd] at hle
    have hs : (s y) = (((1 + α : ℝ) : ℂ) + (y : ℂ) * Complex.I) := rfl
    rw [hs]
    exact hle
  -- the series for `G`, `L(c)` and `F'`
  have hc0 : ccf f x 0 = 0 := by rw [ccf, cGt_zero, zero_mul]
  have hbG : Summable (fun n : ℕ => ‖cGt f x n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (summable_W x σ hσ0)
    rw [norm_coeff]
    exact mul_le_mul_of_nonneg_right (norm_cGt_le_W hf1 x n) (hrpow n _)
  have hbc : Summable (fun n : ℕ => ‖ccf f x n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      (summable_log_rpow σ hσ1)
    rw [norm_coeff]
    exact mul_le_mul_of_nonneg_right (norm_ccf_le hf1 x n) (hrpow n _)
  obtain ⟨bD, hbDd⟩ : ∃ bD : ℕ → ℂ, bD = fun n =>
      LSeries.logMul (cFt f x) n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ) := ⟨_, rfl⟩
  have hlogF : ∀ n : ℕ, ‖LSeries.logMul (cFt f x) n‖ = Real.log n * ‖cFt f x n‖ := fun n => by
    rw [LSeries.logMul, norm_mul, ← Complex.natCast_log, Complex.norm_real,
      Real.norm_of_nonneg (Real.log_natCast_nonneg n)]
  have hbDn : ∀ n : ℕ, ‖bD n‖ = Real.log n * ‖cFt f x n‖ * (n : ℝ) ^ (-σ) := fun n => by
    rw [hbDd]
    show ‖LSeries.logMul (cFt f x) n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ)‖ = _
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
      ∑' n, (cGt f x n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ)) * osc y n := ⟨_, rfl⟩
  obtain ⟨Lc, hLd⟩ : ∃ Lc : ℝ → ℂ, Lc = fun y =>
      ∑' n, (ccf f x n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ)) * osc y n := ⟨_, rfl⟩
  obtain ⟨D, hDd⟩ : ∃ D : ℝ → ℂ, D = fun y => ∑' n, bD n * osc y n := ⟨_, rfl⟩
  have hGc : Continuous G := hGd ▸ continuous_tsum_osc _ hbG
  have hLcc : Continuous Lc := hLd ▸ continuous_tsum_osc _ hbc
  have hDc : Continuous D := hDd ▸ continuous_tsum_osc _ hbD
  have hGL : ∀ y, LSeries (cGt f x) (s y) = G y := fun y => by
    rw [hGd, LSeries_eq_genDS _ (cGt_zero f x), hsσ, genDS_line _ (cGt_zero f x)]
  have hLL : ∀ y, LSeries (ccf f x) (s y) = Lc y := fun y => by
    rw [hLd, LSeries_eq_genDS _ hc0, hsσ, genDS_line _ hc0]
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hderivD : ∀ y, ‖deriv F (s y)‖ = ‖D y‖ := by
    intro y
    have hmem : s y ∈ {z : ℂ | 0 < z.re} := by
      show 0 < (s y).re
      rw [hsre]
      exact hσ0
    have heq : F =ᶠ[𝓝 (s y)] LSeries (cFt f x) :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hmem) fun z hz => hF z hz
    have habs : LSeries.abscissaOfAbsConv (cFt f x) < (s y).re :=
      abscissa_le_of _ 0 (fun u hu => hFts u (by rw [Complex.ofReal_re]; exact hu))
        (by rw [hsre]; exact hσ0)
    have h0 : LSeries.logMul (cFt f x) 0 = 0 := by
      rw [LSeries.logMul, cFt_zero, mul_zero]
    rw [heq.deriv_eq, (LSeries_hasDerivAt habs).deriv, norm_neg, LSeries_eq_genDS _ h0, hsσ,
      genDS_line _ h0, hDd, hbDd]
  have hHbound : ∀ y, ‖LSeries (LSeries.logMul (⇑(cHa f x))) (s y)‖ ≤ 4 * CH := by
    intro y
    refine le_trans (tsum_of_norm_bounded ((hHa f hf hf1 x).1.mul_left 4).hasSum fun n => ?_) ?_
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
      have e : 4 * (n : ℝ) ^ (1 / 4 : ℝ) * ‖cHa f x n‖ * (n : ℝ) ^ (-σ) =
          4 * (‖cHa f x n‖ * ((n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (-σ))) := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
        (by norm_num)
    · rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (hHa f hf hf1 x).2 (by norm_num)
  have hboundK : ∀ (K : ℝ) (y : ℝ), ‖F (s y)‖ ≤ K →
      ‖deriv F (s y)‖ ≤ 4 * CH * ‖G y‖ + K * ‖Lc y‖ := by
    intro K y hK
    have h := deriv_formula_c hf1 x (hHa f hf hf1 x).1 (s := s y) (by rw [hsre]; exact hσ1)
    have e : deriv F (s y) = -(LSeries (LSeries.logMul (⇑(cHa f x))) (s y)) * G y -
        F (s y) * Lc y := by
      rw [← hGL, ← hLL, hF _ (by rw [hsre]; exact hσ0)]
      exact h
    rw [e]
    refine le_trans (norm_sub_le _ _) ?_
    rw [norm_mul, norm_mul, norm_neg]
    exact add_le_add (mul_le_mul_of_nonneg_right (hHbound y) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right hK (norm_nonneg _))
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
  have hGmax : ∀ y, ‖G y‖ ≤ ∑' n : ℕ, ‖cGt f x n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ)‖ := fun y => by
    rw [hGd]
    exact norm_tsum_osc_le _ hbG y
  have hLmax : ∀ y, ‖Lc y‖ ≤ ∑' n : ℕ, ‖ccf f x n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ)‖ := fun y => by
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
  have hhint : Integrable h := by
    have h1 := hdom (fun y => deriv F (s y))
      (4 * CH * (∑' n : ℕ, ‖cGt f x n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ)‖) +
        Msum * (∑' n : ℕ, ‖ccf f x n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ)‖)) hdcont
      (fun y => le_trans (hboundK Msum y (hF_sum_le y)) (add_le_add
        (mul_le_mul_of_nonneg_left (hGmax y) (by positivity))
        (mul_le_mul_of_nonneg_left (hLmax y) hMsum0)))
    exact h1.congr (Eventually.of_forall fun y => (hh y).symm)
  set P : ℝ := (1 - x ^ (-(2 * α))) / (2 * α) with hPd
  -- `∫ u`
  have huQ : ∫ y, u y ≤ 2 * π * (P + CQ) := by
    have hq := hQ f hf1 x α hx hα
    have h1 := plancherel_le (ccf f x) hc0 σ (P + CQ) hσ1.le hbc
      (fun N => by rw [hσd]; exact hq.1 N) (by rw [hσd]; exact hq.2)
    simp only [hud, hLd]
    exact h1
  have hu0 : 0 ≤ ∫ y, u y := integral_nonneg fun y =>
    mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (hden y).le)
  -- `∫ v`
  have hvle : ∫ y, v y ≤ Cv * m := by
    obtain ⟨b, hbd⟩ : ∃ b : ℕ → ℂ, b = fun n => cGt f x n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ) :=
      ⟨_, rfl⟩
    have hb0 : b 0 = 0 := by rw [hbd]; simp [cGt_zero]
    have hbs : Summable (fun n => ‖b n‖) := by rw [hbd]; exact hbG
    have hZ := hW x hx (2 * α) (by linarith) (by linarith)
    have hZs := summable_W x (1 + 2 * α) (by linarith)
    have hb2 : ∀ n : ℕ, ‖b n‖ ^ 2 ≤ W x n * (n : ℝ) ^ (-(2 * σ)) := by
      intro n
      rw [hbd]
      show ‖cGt f x n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ)‖ ^ 2 ≤ _
      rw [norm_coeff, mul_pow]
      have h1 : ((n : ℝ) ^ (-σ)) ^ 2 = (n : ℝ) ^ (-(2 * σ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
        congr 1
        push_cast
        ring
      rw [h1]
      refine mul_le_mul_of_nonneg_right ?_ (hrpow n _)
      have h2 : ‖cGt f x n‖ ^ 2 ≤ ‖cGt f x n‖ := by
        rw [sq]
        exact mul_le_of_le_one_left (norm_nonneg _) (hGt1 n)
      exact le_trans h2 (norm_cGt_le_W hf1 x n)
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
  -- the tails
  obtain ⟨BT, hBT⟩ : ∃ BT : ℝ, BT = K0 * (T * S2 + CL * m ^ 3) := ⟨_, rfl⟩
  have hMVD : ∀ c, ∫ y in (c - T)..(c + T), ‖D y‖ ^ 2 ≤ BT := by
    intro c
    have hZ := hWL x hx (2 * α) (by linarith) (by linarith)
    have hb2 : ∀ n : ℕ, ‖bD n‖ ^ 2 =
        Real.log n ^ 2 * ‖cFt f x n‖ ^ 2 * (n : ℝ) ^ (-(2 * σ)) := by
      intro n
      rw [hbDn, mul_pow, mul_pow]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
      congr 1
      push_cast
      ring
    have hFsq : ∀ n, ‖cFt f x n‖ ^ 2 ≤ W x n := fun n => by
      have h2 : ‖cFt f x n‖ ^ 2 ≤ ‖cFt f x n‖ := by
        rw [sq]
        exact mul_le_of_le_one_left (norm_nonneg _) (hFt1 n)
      exact le_trans h2 (norm_cFt_le_W hf1 x n)
    have hb3 : ∀ n : ℕ, ‖bD n‖ ^ 2 ≤ Real.log n ^ 2 * (n : ℝ) ^ (-2 : ℝ) := by
      intro n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [hbD0, norm_zero, zero_pow two_ne_zero]
        exact mul_nonneg (sq_nonneg _) (hrpow 0 _)
      rw [hb2]
      refine mul_le_mul (mul_le_of_le_one_right (sq_nonneg _)
        (le_trans (hFsq n) (W_le_one x n))) ?_ (hrpow n _) (sq_nonneg _)
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
    have hb4 : ∀ n : ℕ, ‖bD n‖ ^ 2 * n ≤
        W x n * Real.log n ^ 2 * (n : ℝ) ^ (-(1 + 2 * α)) := by
      intro n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [hbD0, norm_zero, W_zero, zero_pow two_ne_zero, zero_mul, zero_mul, zero_mul]
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have h1 : (n : ℝ) ^ (-(2 * σ)) * (n : ℝ) = (n : ℝ) ^ (-(1 + 2 * α)) := by
        nth_rewrite 2 [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn0]
        congr 1
        rw [hσd]
        ring
      rw [hb2, mul_assoc, h1, mul_comm (W x n)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hFsq n) (sq_nonneg _)) (hrpow n _)
    have hbs2 : Summable (fun n => ‖bD n‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hb3 summable_S2
    have hbsn : Summable (fun n : ℕ => ‖bD n‖ ^ 2 * n) :=
      Summable.of_nonneg_of_le (fun _ => mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) hb4 hZ.1
    have h1 := mv_tsum bD hbD0 hbD hbs2 hbsn T c hT
    have h2 : ∑' n, ‖bD n‖ ^ 2 ≤ S2 := tsum_le_tsum hb3 hbs2 summable_S2
    have h3 : ∑' n : ℕ, ‖bD n‖ ^ 2 * n ≤ CL * m ^ 3 := by
      refine le_trans (tsum_le_tsum hb4 hbsn hZ.1) (le_trans hZ.2 ?_)
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ (min_le_min le_rfl ?_) 3) hCL.le
      · exact le_min (by linarith) (by positivity)
      · exact one_div_le_one_div_of_le hα (by linarith)
    rw [hDd, hBT]
    exact le_trans h1 (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left h2 hT0.le) h3) hK.le)
  have hhD : ∀ y, T ≤ |y| → h y ≤ ‖D y‖ ^ 2 / y ^ 2 := by
    intro y hy
    have hy0 : 0 < y ^ 2 := by
      have : 0 < |y| := lt_of_lt_of_le hT0 hy
      rw [← sq_abs]
      exact pow_pos this 2
    rw [hh, hderivD, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left (inv_anti₀ hy0 ?_) (sq_nonneg _)
    linarith [sq_nonneg σ]
  have htpos : ∫ y in Ioi T, h y ≤ 2 * BT / T ^ 2 :=
    tail_bound D hDc BT T hT hMVD h hhint fun y hy => hhD y (le_trans hy (le_abs_self y))
  have htneg : ∫ y in Ioi T, h (-y) ≤ 2 * BT / T ^ 2 := by
    refine tail_bound (fun y => D (-y)) (hDc.comp continuous_neg) BT T hT (mv_neg D BT T hMVD)
      (fun y => h (-y)) hhint.comp_neg fun y hy => ?_
    have := hhD (-y) (by rw [abs_neg]; exact le_trans hy (le_abs_self y))
    rwa [neg_sq] at this
  -- ===== sharp assembly =====
  have hP0 : 0 ≤ P := by
    rw [hPd]
    exact KeyProp.P_nonneg (by linarith : (1 : ℝ) ≤ x) hα
  have hPm : P ≤ m := by
    rw [hPd]
    simpa only [KeyProp.P, KeyProp.m] using KeyProp.P_le_m (by linarith : (0 : ℝ) < x) hα
  have hBT0 : 0 ≤ BT := by
    rw [hBT]
    have hS2' : 0 ≤ S2 := hS2
    positivity
  set U : ℝ := ∫ y, u y with hUdef
  set V : ℝ := ∫ y, v y with hVdef
  have hU0 : 0 ≤ U := hu0
  have hV0 : 0 ≤ V := hv0
  have hw0 : ∀ y : ℝ, 0 ≤ (σ ^ 2 + y ^ 2)⁻¹ := fun y => inv_nonneg.mpr (hden y).le
  have hwcont : Continuous (fun y : ℝ => (σ ^ 2 + y ^ 2)⁻¹) := by
    have h1 : Continuous (fun y : ℝ => σ ^ 2 + y ^ 2) := by fun_prop
    exact h1.inv₀ (fun y => (hden y).ne')
  have hsqrtt_cont : Continuous (fun y : ℝ => Real.sqrt ((σ ^ 2 + y ^ 2)⁻¹)) :=
    Real.continuous_sqrt.comp hwcont
  set sf : ℝ → ℝ := fun y => ‖G y‖ * Real.sqrt ((σ ^ 2 + y ^ 2)⁻¹) with hsfdef
  set sg : ℝ → ℝ := fun y => ‖Lc y‖ * Real.sqrt ((σ ^ 2 + y ^ 2)⁻¹) with hsgdef
  have hsf0 : ∀ y, 0 ≤ sf y := fun y =>
    mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  have hsg0 : ∀ y, 0 ≤ sg y := fun y =>
    mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  have hsf_ae : AEStronglyMeasurable sf volume :=
    (hGc.norm.mul hsqrtt_cont).aestronglyMeasurable
  have hsg_ae : AEStronglyMeasurable sg volume :=
    (hLcc.norm.mul hsqrtt_cont).aestronglyMeasurable
  have hVeq : ∫ y, sf y ^ 2 = V := by
    rw [hVdef]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [sf, v]
    rw [mul_pow, Real.sq_sqrt (hw0 y)]
  have hUeq : ∫ y, sg y ^ 2 = U := by
    rw [hUdef]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [sg, u]
    rw [mul_pow, Real.sq_sqrt (hw0 y)]
  have hsf2 : Integrable (fun y => sf y ^ 2) volume := by
    refine hvint.congr (Eventually.of_forall fun y => ?_)
    simp only [sf, v]
    rw [mul_pow, Real.sq_sqrt (hw0 y)]
  have hsg2 : Integrable (fun y => sg y ^ 2) volume := by
    refine huint.congr (Eventually.of_forall fun y => ?_)
    simp only [sg, u]
    rw [mul_pow, Real.sq_sqrt (hw0 y)]
  have hcross_int : Integrable (fun y => sf y * sg y) volume := by
    refine Integrable.mono' ((hsf2.add hsg2).const_mul (1 / 2)) (hsf_ae.mul hsg_ae) ?_
    filter_upwards with y
    rw [Real.norm_of_nonneg (mul_nonneg (hsf0 y) (hsg0 y))]
    have h2 : 2 * sf y * sg y ≤ sf y ^ 2 + sg y ^ 2 := by
      refine sub_nonneg.mp ?_
      rw [show sf y ^ 2 + sg y ^ 2 - 2 * sf y * sg y = (sf y - sg y) ^ 2 by ring]
      exact sq_nonneg _
    have h2' := mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ) ≤ 1 / 2)
    have h2'' : (1 / 2) * (2 * sf y * sg y) = sf y * sg y := by ring
    rwa [h2''] at h2'
  have hCS := KeyProp.integral_mul_le_sqrt_mul_sqrt hsf_ae hsg_ae hsf0 hsg0 hsf2 hsg2
  have hpoint : ∀ y : ℝ, |y| ≤ T → h y ≤ (4 * CH * sf y + M * sg y) ^ 2 := by
    intro y hy
    have hle := hboundK M y (hFle y hy)
    have hsq := pow_le_pow_left₀ (norm_nonneg (deriv F (s y))) hle 2
    have hrhs : (4 * CH * sf y + M * sg y) ^ 2 =
        (4 * CH * ‖G y‖ + M * ‖Lc y‖) ^ 2 * (σ ^ 2 + y ^ 2)⁻¹ := by
      simp only [sf, sg]
      rw [show 4 * CH * (‖G y‖ * Real.sqrt ((σ ^ 2 + y ^ 2)⁻¹)) +
            M * (‖Lc y‖ * Real.sqrt ((σ ^ 2 + y ^ 2)⁻¹)) =
          (4 * CH * ‖G y‖ + M * ‖Lc y‖) * Real.sqrt ((σ ^ 2 + y ^ 2)⁻¹) by ring]
      rw [mul_pow, Real.sq_sqrt (hw0 y)]
    rw [hh y, hrhs]
    exact mul_le_mul_of_nonneg_right hsq (hw0 y)
  have hfull_formula : ∀ y : ℝ, (4 * CH * sf y + M * sg y) ^ 2 =
      (4 * CH) ^ 2 * sf y ^ 2 + M ^ 2 * sg y ^ 2 +
        2 * (4 * CH) * M * (sf y * sg y) := by
    intro y; ring
  have hfull_int : Integrable (fun y => (4 * CH * sf y + M * sg y) ^ 2) volume := by
    have hi1 : Integrable (fun y => (4 * CH) ^ 2 * sf y ^ 2) volume :=
      hsf2.const_mul _
    have hi2 : Integrable (fun y => M ^ 2 * sg y ^ 2) volume := hsg2.const_mul _
    have hi3 : Integrable (fun y => 2 * (4 * CH) * M * (sf y * sg y)) volume :=
      hcross_int.const_mul _
    have h := (hi1.add hi2).add hi3
    refine h.congr (Eventually.of_forall fun y => ?_)
    change (4 * CH) ^ 2 * sf y ^ 2 + M ^ 2 * sg y ^ 2 +
        2 * (4 * CH) * M * (sf y * sg y) =
      (4 * CH * sf y + M * sg y) ^ 2
    exact (hfull_formula y).symm
  have hfull_bound : ∫ y, (4 * CH * sf y + M * sg y) ^ 2 ≤
      (4 * CH * Real.sqrt V + M * Real.sqrt U) ^ 2 := by
    have hEq : (∫ y, (4 * CH * sf y + M * sg y) ^ 2)
        = (4 * CH) ^ 2 * V + M ^ 2 * U + 2 * (4 * CH) * M * (∫ y, sf y * sg y) := by
      have hcongr : (fun y => (4 * CH * sf y + M * sg y) ^ 2) =
          fun y => (4 * CH) ^ 2 * sf y ^ 2 + M ^ 2 * sg y ^ 2 +
            2 * (4 * CH) * M * (sf y * sg y) := by
        funext y; exact hfull_formula y
      rw [hcongr]
      have hi1 : Integrable (fun y => (4 * CH) ^ 2 * sf y ^ 2) volume :=
        hsf2.const_mul _
      have hi2 : Integrable (fun y => M ^ 2 * sg y ^ 2) volume :=
        hsg2.const_mul _
      have hi3 : Integrable (fun y => 2 * (4 * CH) * M * (sf y * sg y)) volume :=
        hcross_int.const_mul _
      have h12 : Integrable
          (fun y : ℝ => (4 * CH) ^ 2 * sf y ^ 2 + M ^ 2 * sg y ^ 2) volume :=
        hi1.add hi2
      have hsum1 : (∫ y : ℝ, (4 * CH) ^ 2 * sf y ^ 2 + M ^ 2 * sg y ^ 2 +
            2 * (4 * CH) * M * (sf y * sg y)) =
          (∫ y : ℝ, (4 * CH) ^ 2 * sf y ^ 2 + M ^ 2 * sg y ^ 2) +
            (∫ y : ℝ, 2 * (4 * CH) * M * (sf y * sg y)) :=
        integral_add h12 hi3
      have hsum2 : (∫ y : ℝ, (4 * CH) ^ 2 * sf y ^ 2 + M ^ 2 * sg y ^ 2) =
          (∫ y : ℝ, (4 * CH) ^ 2 * sf y ^ 2) +
            (∫ y : ℝ, M ^ 2 * sg y ^ 2) :=
        integral_add hi1 hi2
      have hmul1 : (∫ y : ℝ, (4 * CH) ^ 2 * sf y ^ 2) =
          (4 * CH) ^ 2 * (∫ y : ℝ, sf y ^ 2) :=
        integral_mul_left ((4 * CH) ^ 2) (fun y => sf y ^ 2)
      have hmul2 : (∫ y : ℝ, M ^ 2 * sg y ^ 2) =
          M ^ 2 * (∫ y : ℝ, sg y ^ 2) :=
        integral_mul_left (M ^ 2) (fun y => sg y ^ 2)
      have hmul3 : (∫ y : ℝ, 2 * (4 * CH) * M * (sf y * sg y)) =
          (2 * (4 * CH) * M) * (∫ y : ℝ, sf y * sg y) :=
        integral_mul_left (2 * (4 * CH) * M) (fun y => sf y * sg y)
      rw [hsum1, hsum2, hmul1, hmul2, hmul3, hVeq, hUeq]
    rw [hEq]
    have hfac : 0 ≤ 2 * (4 * CH) * M := by positivity
    have hCSV : (∫ y : ℝ, sf y * sg y) ≤ Real.sqrt V * Real.sqrt U := by
      have h := hCS
      rwa [hVeq, hUeq] at h
    have hbc := mul_le_mul_of_nonneg_left hCSV hfac
    have hVsqrt : (Real.sqrt V) ^ 2 = V := Real.sq_sqrt hV0
    have hUsqrt : (Real.sqrt U) ^ 2 = U := Real.sq_sqrt hU0
    have hR : (4 * CH * Real.sqrt V + M * Real.sqrt U) ^ 2 =
        (4 * CH) ^ 2 * V + M ^ 2 * U +
          2 * (4 * CH) * M * (Real.sqrt V * Real.sqrt U) := by
      calc
        (4 * CH * Real.sqrt V + M * Real.sqrt U) ^ 2
            = (4 * CH) ^ 2 * (Real.sqrt V) ^ 2 +
                2 * (4 * CH * Real.sqrt V) * (M * Real.sqrt U) +
                M ^ 2 * (Real.sqrt U) ^ 2 := by ring
        _ = (4 * CH) ^ 2 * V +
                2 * (4 * CH * Real.sqrt V) * (M * Real.sqrt U) +
                M ^ 2 * U := by rw [hVsqrt, hUsqrt]
        _ = (4 * CH) ^ 2 * V + M ^ 2 * U +
              2 * (4 * CH) * M * (Real.sqrt V * Real.sqrt U) := by ring
    rw [hR]
    exact add_le_add_left hbc ((4 * CH) ^ 2 * V + M ^ 2 * U)
  have hmiddle_le : ∫ y in (-T)..T, h y ≤
      (4 * CH * Real.sqrt V + M * Real.sqrt U) ^ 2 := by
    have h1 : ∫ y in (-T)..T, h y ≤
        ∫ y in (-T)..T, (4 * CH * sf y + M * sg y) ^ 2 := by
      refine intervalIntegral.integral_mono_on (by linarith) hhint.intervalIntegrable
        hfull_int.intervalIntegrable fun y hy => ?_
      exact hpoint y (by
        rw [Set.mem_Icc] at hy
        exact abs_le.mpr hy)
    refine le_trans h1 ?_
    rw [intervalIntegral.integral_of_le (by linarith : (-T) ≤ T)]
    refine le_trans (MeasureTheory.setIntegral_le_integral hfull_int ?_) hfull_bound
    filter_upwards with y
    rw [hfull_formula y]
    positivity
  have htotal_le : ∫ y, h y ≤
      (4 * CH * Real.sqrt V + M * Real.sqrt U) ^ 2 + 4 * BT / T ^ 2 := by
    have hsp := integral_split h hhint T
    rw [hsp]
    have htail : (∫ y in Set.Ioi T, h (-y)) + (∫ y in Set.Ioi T, h y) ≤
        4 * BT / T ^ 2 := by
      calc
        (∫ y in Set.Ioi T, h (-y)) + (∫ y in Set.Ioi T, h y)
            ≤ 2 * BT / T ^ 2 + 2 * BT / T ^ 2 := add_le_add htneg htpos
        _ = 4 * BT / T ^ 2 := by ring
    calc
      ((∫ y in Set.Ioi T, h (-y)) + (∫ y in (-T)..T, h y)) + (∫ y in Set.Ioi T, h y)
          = (∫ y in (-T)..T, h y) +
              ((∫ y in Set.Ioi T, h (-y)) + (∫ y in Set.Ioi T, h y)) := by ring
      _ ≤ (4 * CH * Real.sqrt V + M * Real.sqrt U) ^ 2 + 4 * BT / T ^ 2 :=
          add_le_add hmiddle_le htail
  have hsqrt_total : Real.sqrt (∫ y, h y) ≤
      4 * CH * Real.sqrt V + M * Real.sqrt U + 2 * Real.sqrt BT / T := by
    have hm0 : 0 ≤ 4 * CH * Real.sqrt V + M * Real.sqrt U := by
      have : 0 ≤ 4 * CH := by positivity
      positivity
    have htail0 : 0 ≤ 4 * BT / T ^ 2 := by positivity
    have h1 := Real.sqrt_le_sqrt htotal_le
    have h2 : Real.sqrt ((4 * CH * Real.sqrt V + M * Real.sqrt U) ^ 2 + 4 * BT / T ^ 2) ≤
        Real.sqrt ((4 * CH * Real.sqrt V + M * Real.sqrt U) ^ 2) +
          Real.sqrt (4 * BT / T ^ 2) :=
      sqrt_add_le_sqrt_add (sq_nonneg _) htail0
    have h3 : Real.sqrt ((4 * CH * Real.sqrt V + M * Real.sqrt U) ^ 2) =
        4 * CH * Real.sqrt V + M * Real.sqrt U := Real.sqrt_sq hm0
    have h4 : Real.sqrt (4 * BT / T ^ 2) = 2 * Real.sqrt BT / T := by
      have h4BT : (0 : ℝ) ≤ 4 * BT := mul_nonneg (by norm_num) hBT0
      rw [Real.sqrt_div h4BT]
      rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
      rw [show (4:ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
      rw [Real.sqrt_sq hT0.le]
    linarith
  -- bound the pieces
  have hPsqrt : Real.sqrt P ≤ Real.sqrt m := Real.sqrt_le_sqrt hPm
  have hsqrtU_le : Real.sqrt (∫ y, u y) ≤ Real.sqrt (2 * Real.pi * (P + CQ)) :=
    Real.sqrt_le_sqrt huQ
  have hPU_le : Real.sqrt P * Real.sqrt (∫ y, u y) ≤
      Real.sqrt (2 * Real.pi) * (P + CQ / 2) := by
    have hp0 : 0 ≤ Real.sqrt P := Real.sqrt_nonneg _
    have hsqpi : Real.sqrt (2 * Real.pi * (P + CQ)) =
        Real.sqrt (2 * Real.pi) * Real.sqrt (P + CQ) := by
      rw [Real.sqrt_mul (by positivity : (0:ℝ) ≤ 2 * Real.pi)]
    have h3 : Real.sqrt (P * (P + CQ)) ≤ P + CQ / 2 := by
      have hplus : 0 ≤ P + CQ / 2 :=
        add_nonneg hP0 (div_nonneg (le_of_lt hCQ) (by norm_num))
      have hsqle : P * (P + CQ) ≤ (P + CQ / 2) ^ 2 := by
        refine sub_nonneg.mp ?_
        rw [show (P + CQ / 2) ^ 2 - P * (P + CQ) = (CQ / 2) ^ 2 by ring]
        exact sq_nonneg _
      calc Real.sqrt (P * (P + CQ)) ≤ Real.sqrt ((P + CQ / 2) ^ 2) :=
            Real.sqrt_le_sqrt hsqle
        _ = P + CQ / 2 := Real.sqrt_sq hplus
    calc Real.sqrt P * Real.sqrt (∫ y, u y)
        ≤ Real.sqrt P * Real.sqrt (2 * Real.pi * (P + CQ)) :=
          mul_le_mul_of_nonneg_left hsqrtU_le hp0
      _ = Real.sqrt P * (Real.sqrt (2 * Real.pi) * Real.sqrt (P + CQ)) := by rw [hsqpi]
      _ = Real.sqrt (2 * Real.pi) * (Real.sqrt P * Real.sqrt (P + CQ)) := by ring
      _ = Real.sqrt (2 * Real.pi) * Real.sqrt (P * (P + CQ)) := by
          rw [← Real.sqrt_mul hP0]
      _ ≤ Real.sqrt (2 * Real.pi) * (P + CQ / 2) :=
          mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)
  have hPV_le : Real.sqrt P * Real.sqrt V ≤ Real.sqrt Cv * m := by
    have hVle : Real.sqrt V ≤ Real.sqrt (Cv * m) := Real.sqrt_le_sqrt hvle
    have hp0 : 0 ≤ Real.sqrt P := Real.sqrt_nonneg _
    have hm0' : 0 ≤ Real.sqrt m := Real.sqrt_nonneg _
    have hmul : Real.sqrt (Cv * m) = Real.sqrt Cv * Real.sqrt m := by
      rw [Real.sqrt_mul hCv0]
    calc Real.sqrt P * Real.sqrt V
        ≤ Real.sqrt P * Real.sqrt (Cv * m) := mul_le_mul_of_nonneg_left hVle hp0
      _ ≤ Real.sqrt m * Real.sqrt (Cv * m) :=
          mul_le_mul_of_nonneg_right hPsqrt (Real.sqrt_nonneg _)
      _ = Real.sqrt m * (Real.sqrt Cv * Real.sqrt m) := by rw [hmul]
      _ = Real.sqrt Cv * (Real.sqrt m * Real.sqrt m) := by ring
      _ = Real.sqrt Cv * m := by rw [Real.mul_self_sqrt (by linarith : (0:ℝ) ≤ m)]
  have htail_term : cπ * (Real.sqrt P * (2 * Real.sqrt BT / T)) ≤
      cπ * 2 * Real.sqrt K0 * (Real.sqrt S2 * m + Real.sqrt CL * (m ^ 2 / T)) := by
    have hT0 : 0 < T := by linarith
    have hBTsqrt : Real.sqrt BT ≤
        Real.sqrt K0 * (Real.sqrt T * Real.sqrt S2 + Real.sqrt CL * (m * Real.sqrt m)) := by
      have h1 : Real.sqrt BT = Real.sqrt K0 * Real.sqrt (T * S2 + CL * m ^ 3) := by
        rw [hBT]
        rw [Real.sqrt_mul hK.le]
      rw [h1]
      have h2 : Real.sqrt (T * S2 + CL * m ^ 3) ≤
          Real.sqrt (T * S2) + Real.sqrt (CL * m ^ 3) :=
        sqrt_add_le_sqrt_add (by positivity) (by positivity)
      have h3 : Real.sqrt (T * S2) = Real.sqrt T * Real.sqrt S2 := by
        rw [Real.sqrt_mul (by linarith : (0:ℝ) ≤ T)]
      have h4 : Real.sqrt (CL * m ^ 3) = Real.sqrt CL * (m * Real.sqrt m) := by
        rw [Real.sqrt_mul (le_of_lt hCL)]
        congr 1
        have hm0s : 0 ≤ m := by linarith
        rw [show m ^ 3 = m ^ 2 * m by ring]
        rw [Real.sqrt_mul (sq_nonneg m)]
        rw [show Real.sqrt (m ^ 2) = m by rw [Real.sqrt_sq hm0s]]
      rw [h3, h4] at h2
      have hKsqrt_nonneg : 0 ≤ Real.sqrt K0 := Real.sqrt_nonneg _
      exact mul_le_mul_of_nonneg_left h2 hKsqrt_nonneg
    -- multiply by sqrt P * 2 / T
    have hPS : Real.sqrt P * (2 * Real.sqrt BT / T) ≤
        Real.sqrt K0 * (2 * Real.sqrt S2 * m + 2 * Real.sqrt CL * (m ^ 2 / T)) := by
      have hPnn : 0 ≤ Real.sqrt P := Real.sqrt_nonneg _
      have hTinv : (0:ℝ) < 2 / T := by positivity
      have h1 := mul_le_mul_of_nonneg_left hBTsqrt
        (mul_nonneg hPnn (by positivity : (0:ℝ) ≤ 2 / T))
      have h2 : Real.sqrt P * (2 / T) * (Real.sqrt K0 *
          (Real.sqrt T * Real.sqrt S2 + Real.sqrt CL * (m * Real.sqrt m))) =
          Real.sqrt K0 * (2 * Real.sqrt S2 * (Real.sqrt P * Real.sqrt T / T) +
            2 * Real.sqrt CL * (Real.sqrt P * m * Real.sqrt m / T)) := by ring
      rw [h2] at h1
      -- simplify: √P*√T/T = √(P/T) ≤ m; √P*m√m ≤ m^2
      have htermA : Real.sqrt P * Real.sqrt T / T ≤ m := by
        have hEq : Real.sqrt P * Real.sqrt T / T = Real.sqrt (P / T) := by
          have hPnn : 0 ≤ P := hP0
          have hTnn : 0 ≤ T := hT0.le
          have hsqrtT_eq : Real.sqrt T / T = 1 / Real.sqrt T := by
            have hsqrtT_ne : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hT0).ne'
            field_simp [hT0.ne', hsqrtT_ne]
          calc
            Real.sqrt P * Real.sqrt T / T
                = Real.sqrt P * (Real.sqrt T / T) := by ring
            _ = Real.sqrt P * (1 / Real.sqrt T) := by rw [hsqrtT_eq]
            _ = Real.sqrt P / Real.sqrt T := by ring
            _ = Real.sqrt (P / T) := by rw [Real.sqrt_div hPnn]
        have hle : P / T ≤ m ^ 2 := by
          have hm0s : 0 ≤ m := le_trans zero_le_one hm1
          have h1' : P / T ≤ m := by
            rw [div_le_iff₀ hT0]
            calc P ≤ m := hPm
              _ = m * 1 := by ring
              _ ≤ m * T := mul_le_mul_of_nonneg_left hT hm0s
          calc P / T ≤ m := h1'
            _ ≤ m ^ 2 := by
              have := mul_le_mul_of_nonneg_left hm1 hm0s
              simpa [pow_two] using this
        calc Real.sqrt P * Real.sqrt T / T = Real.sqrt (P / T) := hEq
          _ ≤ Real.sqrt (m ^ 2) := Real.sqrt_le_sqrt hle
          _ = m := by rw [Real.sqrt_sq (by linarith)]
      have htermB : Real.sqrt P * m * Real.sqrt m / T ≤ m ^ 2 / T := by
        refine div_le_div_of_nonneg_right ?_ (by linarith)
        calc Real.sqrt P * m * Real.sqrt m ≤ Real.sqrt m * m * Real.sqrt m := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
              exact mul_le_mul_of_nonneg_right hPsqrt (by linarith)
          _ = m * (Real.sqrt m * Real.sqrt m) := by ring
          _ = m * m := by rw [Real.mul_self_sqrt (by linarith : (0:ℝ) ≤ m)]
          _ = m ^ 2 := by ring
      have hbracket : 2 * Real.sqrt S2 * (Real.sqrt P * Real.sqrt T / T) +
          2 * Real.sqrt CL * (Real.sqrt P * m * Real.sqrt m / T) ≤
          2 * Real.sqrt S2 * m + 2 * Real.sqrt CL * (m ^ 2 / T) := by
        have hS2n : 0 ≤ Real.sqrt S2 := Real.sqrt_nonneg _
        have hCLn : 0 ≤ Real.sqrt CL := Real.sqrt_nonneg _
        have hA := mul_le_mul_of_nonneg_left htermA (show 0 ≤ 2 * Real.sqrt S2 by positivity)
        have hB := mul_le_mul_of_nonneg_left htermB (show 0 ≤ 2 * Real.sqrt CL by positivity)
        linarith
      have hK': 0 ≤ Real.sqrt K0 := Real.sqrt_nonneg _
      calc Real.sqrt P * (2 * Real.sqrt BT / T)
          ≤ Real.sqrt K0 * (2 * Real.sqrt S2 * (Real.sqrt P * Real.sqrt T / T) +
              2 * Real.sqrt CL * (Real.sqrt P * m * Real.sqrt m / T)) := by
            have h1' : Real.sqrt P * (2 * Real.sqrt BT / T) =
                Real.sqrt P * (2 / T) * Real.sqrt BT := by
              rw [div_eq_mul_inv, div_eq_mul_inv]
              ring
            rw [h1']
            exact h1
        _ ≤ Real.sqrt K0 * (2 * Real.sqrt S2 * m + 2 * Real.sqrt CL * (m ^ 2 / T)) :=
            mul_le_mul_of_nonneg_left hbracket hK'
    -- multiply by cπ
    have hcπnonneg : 0 ≤ cπ := hcpi0
    have h1 := mul_le_mul_of_nonneg_left hPS hcπnonneg
    calc cπ * (Real.sqrt P * (2 * Real.sqrt BT / T))
        ≤ cπ * (Real.sqrt K0 * (2 * Real.sqrt S2 * m + 2 * Real.sqrt CL * (m ^ 2 / T))) := h1
      _ = cπ * 2 * Real.sqrt K0 * (Real.sqrt S2 * m + Real.sqrt CL * (m ^ 2 / T)) := by
          ring
  -- final assembly
  have hBLE : cπ * Real.sqrt P * Real.sqrt (∫ y, h y) ≤
      M * P + (CQ / 2) * CW * m + 4 * CH * cπ * Real.sqrt Cv * m +
        cπ * 2 * Real.sqrt K0 * Real.sqrt S2 * m +
        cπ * 2 * Real.sqrt K0 * Real.sqrt CL * (m ^ 2 / T) := by
    have h1 : cπ * Real.sqrt P * Real.sqrt (∫ y, h y) ≤
        cπ * Real.sqrt P * (4 * CH * Real.sqrt V + M * Real.sqrt U + 2 * Real.sqrt BT / T) := by
      exact mul_le_mul_of_nonneg_left hsqrt_total
        (mul_nonneg hcpi0 (Real.sqrt_nonneg _))
    have hMterms : cπ * Real.sqrt P * (4 * CH * Real.sqrt V + M * Real.sqrt U +
        2 * Real.sqrt BT / T) =
        cπ * (4 * CH * (Real.sqrt P * Real.sqrt V)) +
        cπ * (M * (Real.sqrt P * Real.sqrt U)) +
        cπ * (Real.sqrt P * (2 * Real.sqrt BT / T)) := by ring
    have hA : cπ * (M * (Real.sqrt P * Real.sqrt U)) ≤
        M * P + (CQ / 2) * CW * m := by
      have hMnn : 0 ≤ M := hM0
      have h1 : Real.sqrt P * Real.sqrt U ≤
          Real.sqrt (2 * Real.pi) * (P + CQ / 2) := by
        rw [hUdef]
        exact hPU_le
      have h2 : cπ * (M * (Real.sqrt P * Real.sqrt U)) ≤
          cπ * (M * (Real.sqrt (2 * Real.pi) * (P + CQ / 2))) := by
        refine mul_le_mul_of_nonneg_left ?_ hcpi0
        exact mul_le_mul_of_nonneg_left h1 hMnn
      have h4 : cπ * (M * (Real.sqrt (2 * Real.pi) * (P + CQ / 2))) =
          M * (P + CQ / 2) := by
        calc
          cπ * (M * (Real.sqrt (2 * Real.pi) * (P + CQ / 2)))
              = (cπ * Real.sqrt (2 * Real.pi)) * (M * (P + CQ / 2)) := by ring
          _ = 1 * (M * (P + CQ / 2)) := by rw [hcpi_sqrt]
          _ = M * (P + CQ / 2) := by ring
      have h3 : cπ * (M * (Real.sqrt P * Real.sqrt U)) ≤ M * (P + CQ / 2) := by
        calc
          cπ * (M * (Real.sqrt P * Real.sqrt U))
              ≤ cπ * (M * (Real.sqrt (2 * Real.pi) * (P + CQ / 2))) := h2
          _ = M * (P + CQ / 2) := h4
      have h5 : M * (P + CQ / 2) = M * P + (CQ / 2) * M := by ring
      have h6 : (CQ / 2) * M ≤ (CQ / 2) * (CW * m) :=
        mul_le_mul_of_nonneg_left hM_le (div_nonneg (le_of_lt hCQ) (by norm_num))
      calc cπ * (M * (Real.sqrt P * Real.sqrt U))
          ≤ M * (P + CQ / 2) := h3
        _ = M * P + (CQ / 2) * M := h5
        _ ≤ M * P + (CQ / 2) * (CW * m) := add_le_add_left h6 (M * P)
        _ = M * P + (CQ / 2) * CW * m := by ring
    have hB : cπ * (4 * CH * (Real.sqrt P * Real.sqrt V)) ≤
        4 * CH * cπ * Real.sqrt Cv * m := by
      have h1 := mul_le_mul_of_nonneg_left hPV_le
        (by positivity : (0:ℝ) ≤ 4 * CH * cπ)
      calc cπ * (4 * CH * (Real.sqrt P * Real.sqrt V))
          = (4 * CH * cπ) * (Real.sqrt P * Real.sqrt V) := by ring
        _ ≤ (4 * CH * cπ) * (Real.sqrt Cv * m) := h1
        _ = 4 * CH * cπ * Real.sqrt Cv * m := by ring
    have hTterm : cπ * (Real.sqrt P * (2 * Real.sqrt BT / T)) ≤
        cπ * 2 * Real.sqrt K0 * Real.sqrt S2 * m +
          cπ * 2 * Real.sqrt K0 * Real.sqrt CL * (m ^ 2 / T) := by
      calc
        cπ * (Real.sqrt P * (2 * Real.sqrt BT / T))
            ≤ cπ * 2 * Real.sqrt K0 *
                (Real.sqrt S2 * m + Real.sqrt CL * (m ^ 2 / T)) := htail_term
        _ = cπ * 2 * Real.sqrt K0 * Real.sqrt S2 * m +
              cπ * 2 * Real.sqrt K0 * Real.sqrt CL * (m ^ 2 / T) := by ring
    rw [hMterms] at h1
    linarith [h1, hA, hB, hTterm]
  have hPsqrt_nonneg : 0 ≤ Real.sqrt P := Real.sqrt_nonneg _
  have hBrewrite : Real.sqrt ((1 / (2 * Real.pi)) * ∫ y, h y) =
      cπ * Real.sqrt (∫ y, h y) := by
    rw [Real.sqrt_mul (by positivity : (0:ℝ) ≤ 1 / (2 * Real.pi))]
  rw [← hMd]
  refine ⟨hhint, ?_⟩
  rw [hBrewrite]
  calc Real.sqrt P * (cπ * Real.sqrt (∫ y, h y))
      = cπ * Real.sqrt P * Real.sqrt (∫ y, h y) := by ring
    _ ≤ M * P + (CQ / 2) * CW * m + 4 * CH * cπ * Real.sqrt Cv * m +
        cπ * 2 * Real.sqrt K0 * Real.sqrt S2 * m +
        cπ * 2 * Real.sqrt K0 * Real.sqrt CL * (m ^ 2 / T) := hBLE
    _ ≤ M * P + Cfin * (m + m ^ 2 / T) := by
        have hCfin_eq : Cfin = 1 + (CQ / 2) * CW + 2 * CH + CH * CQ
            + 4 * CH * cπ * Real.sqrt Cv
            + cπ * 2 * Real.sqrt K0 * Real.sqrt S2
            + cπ * 2 * Real.sqrt K0 * Real.sqrt CL := hCfin
        have hm0' : 0 ≤ m := by linarith
        have hm1' : 1 ≤ m := hm1
        have hT0' : 0 < T := by linarith
        have hCoef1 : (CQ / 2) * CW + 4 * CH * cπ * Real.sqrt Cv +
            cπ * 2 * Real.sqrt K0 * Real.sqrt S2 ≤ Cfin := by
          rw [hCfin_eq]
          have h2CH : 0 ≤ 2 * CH := by linarith [hCH]
          have hCHCQ : 0 ≤ CH * CQ := mul_nonneg (le_of_lt hCH) (le_of_lt hCQ)
          have hLast : 0 ≤ cπ * 2 * Real.sqrt K0 * Real.sqrt CL := by positivity
          have hOne : (0 : ℝ) ≤ 1 := by norm_num
          linarith
        have hCoef2 : cπ * 2 * Real.sqrt K0 * Real.sqrt CL ≤ Cfin := by
          rw [hCfin_eq]
          have h2CH : 0 ≤ 2 * CH := by linarith [hCH]
          have hCHCQ : 0 ≤ CH * CQ := mul_nonneg (le_of_lt hCH) (le_of_lt hCQ)
          have ha : 0 ≤ (CQ / 2) * CW := by positivity
          have hb : 0 ≤ 4 * CH * cπ * Real.sqrt Cv := by positivity
          have hc : 0 ≤ cπ * 2 * Real.sqrt K0 * Real.sqrt S2 := by positivity
          linarith
        have h1 : ((CQ / 2) * CW + 4 * CH * cπ * Real.sqrt Cv +
            cπ * 2 * Real.sqrt K0 * Real.sqrt S2) * m ≤ Cfin * m :=
          mul_le_mul_of_nonneg_right hCoef1 hm0'
        have h2 : cπ * 2 * Real.sqrt K0 * Real.sqrt CL * (m ^ 2 / T) ≤ Cfin * (m ^ 2 / T) :=
          mul_le_mul_of_nonneg_right hCoef2 (by positivity)
        have h3 : M * P + ((CQ / 2) * CW + 4 * CH * cπ * Real.sqrt Cv +
            cπ * 2 * Real.sqrt K0 * Real.sqrt S2) * m +
            cπ * 2 * Real.sqrt K0 * Real.sqrt CL * (m ^ 2 / T) =
            M * P + (CQ / 2) * CW * m + 4 * CH * cπ * Real.sqrt Cv * m +
              cπ * 2 * Real.sqrt K0 * Real.sqrt S2 * m +
              cπ * 2 * Real.sqrt K0 * Real.sqrt CL * (m ^ 2 / T) := by ring
        have h4 : Cfin * m + Cfin * (m ^ 2 / T) = Cfin * (m + m ^ 2 / T) := by ring
        linarith

set_option maxHeartbeats 4000000 in
lemma step_integral_bound_complex :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℕ → ℂ, IsMultiplicative f →
      (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) →
      ∀ x T : ℝ, 3 ≤ x → 1 ≤ T →
        (∫ y in (2:ℝ)..x, ‖∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n‖ / y ^ 2)
          ≤ 2 * (∫ α in (0:ℝ)..1,
                KeyProp.P x α * halaszSupNormFun (halaszEulerProduct f x) (1 + α) T)
            + C * (Real.log (Real.log x) + 1 + Real.log x / T) := by
  obtain ⟨C2, hC2pos, hL2⟩ := l2_sharp_complex
  set Cstep : ℝ := 2 * C2 + 2 + 4 * C2 with hCstep
  have hCstepos : 0 < Cstep := by rw [hCstep]; linarith [hC2pos]
  refine ⟨Cstep, hCstepos, fun f hf hf1 x T hx hT => ?_⟩
  have hxpos : 0 < x := by linarith
  have hT0 : 0 < T := by linarith
  have hL0 : 0 < Real.log x := Real.log_pos (by linarith)
  have hloglog0 : 0 ≤ Real.log (Real.log x) :=
    Real.log_nonneg (one_le_log_of_three_le hx)
  have hμ : MeasurableSet (Set.Ioc (2:ℝ) x) := measurableSet_Ioc
  haveI hμfin : IsFiniteMeasure (volume.restrict (Set.Ioc (2:ℝ) x)) := by
    rw [isFiniteMeasure_restrict, Real.volume_Ioc]; simp
  haveI hνfin : IsFiniteMeasure (volume.restrict (Set.Ioc (0:ℝ) 1)) := by
    rw [isFiniteMeasure_restrict, Real.volume_Ioc]; simp
  let F : ℂ → ℂ := halaszEulerProduct f x
  let Tfun : ℝ → ℝ :=
    fun y => ‖∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n * (Real.log n : ℂ)‖
  let G : ℝ → ℝ → ℝ := fun α y => (2:ℝ) * y ^ (-(2 + 2 * α)) * Tfun y
  let L : ℝ → ℝ := fun α => ∫ y in Set.Ioc (2:ℝ) x, G α y
  let f1 : ℝ → ℝ := fun α =>
    2 * (KeyProp.P x α * halaszSupNormFun F (1 + α) T)
  let f2 : ℝ → ℝ := fun α =>
    2 * C2 * (KeyProp.m x α + (1 / T) * (KeyProp.m x α) ^ 2)
  let R : ℝ → ℝ := fun α => f1 α + f2 α
  have hTfun_meas : Measurable Tfun := by
    have hsum : Measurable (fun y : ℝ =>
        ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n * (Real.log n : ℂ)) := by
      have hnat : Measurable (fun N : ℕ =>
          ∑ n ∈ Finset.Icc 1 N, f n * (Real.log n : ℂ)) := measurable_of_countable _
      exact hnat.comp (Nat.measurable_floor (R := ℝ))
    exact continuous_norm.measurable.comp hsum
  have hG_meas : Measurable (fun p : ℝ × ℝ => G p.1 p.2) := by
    have hexp : Measurable (fun p : ℝ × ℝ => -(2 + 2 * p.1)) := by fun_prop
    have hpow : Measurable (fun p : ℝ × ℝ => p.2 ^ (-(2 + 2 * p.1))) := by
      simpa using measurable_snd.pow hexp
    have hTm : Measurable (fun p : ℝ × ℝ => Tfun p.2) :=
      hTfun_meas.comp measurable_snd
    show Measurable (fun p : ℝ × ℝ =>
      (2:ℝ) * p.2 ^ (-(2 + 2 * p.1)) * Tfun p.2)
    exact (measurable_const.mul hpow).mul hTm
  have hL_ae : AEStronglyMeasurable L (volume.restrict (Set.Ioc (0:ℝ) 1)) := by
    have huncurry : StronglyMeasurable (fun p : ℝ × ℝ => G p.1 p.2) :=
      hG_meas.stronglyMeasurable
    have hstrong : StronglyMeasurable
        (fun α : ℝ => ∫ y, G α y ∂(volume.restrict (Set.Ioc (2:ℝ) x))) :=
      StronglyMeasurable.integral_prod_right
        (ν := volume.restrict (Set.Ioc (2:ℝ) x))
        (f := fun α y => G α y) huncurry
    refine (hstrong.aestronglyMeasurable
      (μ := volume.restrict (Set.Ioc (0:ℝ) 1))).congr ?_
    filter_upwards with α
    change (∫ y, G α y ∂(volume.restrict (Set.Ioc (2:ℝ) x))) =
      ∫ y in Set.Ioc (2:ℝ) x, G α y
    rfl
  have hL_nonneg : ∀ α, 0 ≤ L α := by
    intro α
    refine MeasureTheory.setIntegral_nonneg hμ ?_
    intro y hy
    have hy0 : 0 < y := lt_trans (by norm_num) hy.1
    show 0 ≤ (2:ℝ) * y ^ (-(2 + 2 * α)) * Tfun y
    exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hy0.le _))
      (norm_nonneg _)
  have hPM_intOn : IntegrableOn
      (fun α : ℝ => KeyProp.P x α *
        halaszSupNormFun (halaszEulerProduct f x) (1 + α) T)
      (Set.Ioc (0:ℝ) 1) volume := by
    have h := intervalIntegrable_keyIntegrand (f := f) hf1 (x := x) (T := T) hx hT0
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le
      (by norm_num : (0:ℝ) ≤ 1)).mp h
  have hm_cont : ContinuousOn (fun α : ℝ => KeyProp.m x α) (Set.Ioc (0:ℝ) 1) := by
    have hInv : ContinuousOn (fun α : ℝ => 1 / α) (Set.Ioc (0:ℝ) 1) :=
      continuousOn_const.div continuousOn_id (fun α hα => by linarith [hα.1])
    have hminfun : ∀ α : ℝ, KeyProp.m x α =
        (Real.log x + 1 / α - |Real.log x - 1 / α|) / 2 := by
      intro α
      simp only [KeyProp.m]
      rcases le_total (Real.log x) (1 / α) with h | h
      · rw [min_eq_left h, abs_of_nonpos (by linarith)]
        ring
      · rw [min_eq_right h, abs_of_nonneg (by linarith)]
        ring
    have hcont : ContinuousOn (fun α : ℝ =>
        (Real.log x + 1 / α - |Real.log x - 1 / α|) / 2) (Set.Ioc (0:ℝ) 1) := by
      refine ContinuousOn.div_const ?_ 2
      exact (continuousOn_const.add hInv).sub ((continuousOn_const.sub hInv).abs)
    rw [show (fun α : ℝ => KeyProp.m x α) = fun α =>
        (Real.log x + 1 / α - |Real.log x - 1 / α|) / 2 by
      funext α; exact hminfun α]
    exact hcont
  have hm_ae : AEStronglyMeasurable (fun α : ℝ => KeyProp.m x α)
      (volume.restrict (Set.Ioc (0:ℝ) 1)) :=
    hm_cont.aestronglyMeasurable measurableSet_Ioc
  have hm_nonneg : ∀ α ∈ Set.Ioc (0:ℝ) 1, 0 ≤ KeyProp.m x α := by
    intro α hα
    rw [KeyProp.m]
    exact le_min (Real.log_nonneg (by linarith [hx]))
      (le_of_lt (one_div_pos.mpr hα.1))
  have hm_le_log : ∀ α ∈ Set.Ioc (0:ℝ) 1, KeyProp.m x α ≤ Real.log x := by
    intro α _hα
    rw [KeyProp.m]
    exact min_le_left _ _
  have hm_intOn : IntegrableOn (fun α : ℝ => KeyProp.m x α)
      (Set.Ioc (0:ℝ) 1) volume := by
    rw [IntegrableOn]
    refine Integrable.mono' (integrable_const (Real.log x)) hm_ae ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with α hα
    rw [Real.norm_of_nonneg (hm_nonneg α hα)]
    exact hm_le_log α hα
  have hm2_ae : AEStronglyMeasurable (fun α : ℝ => (KeyProp.m x α) ^ 2)
      (volume.restrict (Set.Ioc (0:ℝ) 1)) :=
    (hm_cont.pow 2).aestronglyMeasurable measurableSet_Ioc
  have hm2_intOn : IntegrableOn (fun α : ℝ => (KeyProp.m x α) ^ 2)
      (Set.Ioc (0:ℝ) 1) volume := by
    rw [IntegrableOn]
    refine Integrable.mono' (integrable_const ((Real.log x) ^ 2)) hm2_ae ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with α hα
    have hm0 := hm_nonneg α hα
    have hmle := hm_le_log α hα
    rw [Real.norm_of_nonneg (sq_nonneg (KeyProp.m x α))]
    exact pow_le_pow_left₀ hm0 hmle 2
  have hf1_intOn : IntegrableOn f1 (Set.Ioc (0:ℝ) 1) volume := by
    have h := hPM_intOn.const_mul 2
    simpa only [f1, F] using h
  have hf2a_intOn : IntegrableOn (fun α : ℝ => (1 / T) * (KeyProp.m x α) ^ 2)
      (Set.Ioc (0:ℝ) 1) volume := hm2_intOn.const_mul (1 / T)
  have hf2_intOn : IntegrableOn f2 (Set.Ioc (0:ℝ) 1) volume := by
    have h := (hm_intOn.add hf2a_intOn).const_mul (2 * C2)
    simpa only [f2] using h
  have hR_intOn : IntegrableOn R (Set.Ioc (0:ℝ) 1) volume := by
    have h := hf1_intOn.add hf2_intOn
    simpa only [R] using h
  have hM_nonneg : ∀ α ∈ Set.Ioc (0:ℝ) 1,
      0 ≤ halaszSupNormFun F (1 + α) T := by
    intro α hα
    have hB0 : 0 ≤ ∑' n : ℕ, W x n * (n:ℝ) ^ (-(1 + α)) :=
      tsum_nonneg fun n => mul_nonneg (W_nonneg x n)
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    have hbdd : BddAbove (Set.range fun t : ℝ =>
        ⨆ (_ : t ∈ Set.Icc (-T) T),
          ‖F (((1 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖) :=
      halaszSupNorm_bddAbove_of_bound hB0 (fun t _ =>
        norm_halaszEulerProduct_vertical_le hf1 hα.1 hα.2 t)
    have h0mem : (0 : ℝ) ∈ Set.Icc (-T) T := ⟨by linarith, by linarith⟩
    have hle := le_halaszSupNorm_of_mem (A := F) (σ := 1 + α) (T := T) h0mem hbdd
    exact le_trans (norm_nonneg _) hle
  have hR_nonneg : ∀ α ∈ Set.Ioc (0:ℝ) 1, 0 ≤ R α := by
    intro α hα
    have hP0 : 0 ≤ KeyProp.P x α := KeyProp.P_nonneg (by linarith) hα.1
    have hM0 := hM_nonneg α hα
    have hm0 := hm_nonneg α hα
    have h2C2 : 0 ≤ 2 * C2 := mul_nonneg (by norm_num) (le_of_lt hC2pos)
    show 0 ≤ f1 α + f2 α
    refine add_nonneg (mul_nonneg (by norm_num) (mul_nonneg hP0 hM0)) ?_
    refine mul_nonneg h2C2 ?_
    exact add_nonneg hm0 (mul_nonneg (one_div_nonneg.mpr hT0.le) (sq_nonneg _))
  have hL_bound : ∀ α ∈ Set.Ioc (0:ℝ) 1, L α ≤ R α := by
    intro α hα
    have hα0 : 0 < α := hα.1
    have hα1 : α ≤ 1 := hα.2
    let s : ℝ → ℂ := fun y => ((1 + α : ℝ) : ℂ) + (y : ℂ) * Complex.I
    have hnorm_s : ∀ y : ℝ, ‖s y‖ ^ 2 = (1 + α) ^ 2 + y ^ 2 := by
      intro y
      change ‖((1 + α : ℝ) : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 = _
      rw [Complex.norm_eq_abs, Complex.sq_abs, Complex.normSq_add_mul_I]
    have hEqInt : ∀ y : ℝ,
        ‖deriv F (s y)‖ ^ 2 * ((1 + α) ^ 2 + y ^ 2)⁻¹ =
          ‖deriv F (s y) / s y‖ ^ 2 := by
      intro y
      rw [norm_div, div_pow, div_eq_mul_inv, hnorm_s y]
    have hIntEq : (∫ y : ℝ,
          ‖deriv F (s y)‖ ^ 2 * ((1 + α) ^ 2 + y ^ 2)⁻¹) =
        ∫ y : ℝ, ‖deriv F (s y) / s y‖ ^ 2 := by
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      exact hEqInt y
    have hcs := cs_and_B_bound_c hf hf1 hx hα0 hα1
    have hcs' : L α ≤ 2 * Real.sqrt (KeyProp.P x α) *
        Real.sqrt ((1 / (2 * Real.pi)) *
          ∫ y : ℝ, ‖deriv F (s y) / s y‖ ^ 2) := by
      have h := hcs
      rw [hIntEq] at h
      change L α ≤ _ at h
      exact h
    obtain ⟨_, hl2⟩ := hL2 f hf hf1 x T α hx hT hα0 hα1
    have hl2' : Real.sqrt (KeyProp.P x α) *
        Real.sqrt ((1 / (2 * Real.pi)) *
          ∫ y : ℝ, ‖deriv F (s y) / s y‖ ^ 2) ≤
        halaszSupNormFun F (1 + α) T * KeyProp.P x α +
          C2 * (KeyProp.m x α + (KeyProp.m x α) ^ 2 / T) := by
      simpa only [KeyProp.P, KeyProp.m, F, s] using hl2
    have hl2'' := mul_le_mul_of_nonneg_left hl2' (by norm_num : (0:ℝ) ≤ 2)
    have h2 : 2 * Real.sqrt (KeyProp.P x α) *
        Real.sqrt ((1 / (2 * Real.pi)) *
          ∫ y : ℝ, ‖deriv F (s y) / s y‖ ^ 2) ≤ R α := by
      have hR_eq : 2 * (halaszSupNormFun F (1 + α) T * KeyProp.P x α +
            C2 * (KeyProp.m x α + (KeyProp.m x α) ^ 2 / T)) = R α := by
        show _ = f1 α + f2 α
        simp only [f1, f2]
        rw [div_eq_mul_inv]
        ring
      calc
        2 * Real.sqrt (KeyProp.P x α) *
              Real.sqrt ((1 / (2 * Real.pi)) *
                ∫ y : ℝ, ‖deriv F (s y) / s y‖ ^ 2)
            = 2 * (Real.sqrt (KeyProp.P x α) *
                Real.sqrt ((1 / (2 * Real.pi)) *
                  ∫ y : ℝ, ‖deriv F (s y) / s y‖ ^ 2)) := by ring
        _ ≤ 2 * (halaszSupNormFun F (1 + α) T * KeyProp.P x α +
              C2 * (KeyProp.m x α + (KeyProp.m x α) ^ 2 / T)) := hl2''
        _ = R α := hR_eq
    exact le_trans hcs' h2
  have hL_intOn : IntegrableOn L (Set.Ioc (0:ℝ) 1) volume := by
    rw [IntegrableOn]
    refine Integrable.mono' hR_intOn hL_ae ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with α hα
    rw [Real.norm_of_nonneg (hL_nonneg α)]
    exact hL_bound α hα
  have hL_ioc_le : (∫ α in Set.Ioc (0:ℝ) 1, L α) ≤
      ∫ α in Set.Ioc (0:ℝ) 1, R α :=
    MeasureTheory.setIntegral_mono_on hL_intOn hR_intOn measurableSet_Ioc hL_bound
  have hL_interval_le : (∫ α in (0:ℝ)..1, L α) ≤
      ∫ α in Set.Ioc (0:ℝ) 1, R α := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    exact hL_ioc_le
  have hIntf1 : (∫ α in Set.Ioc (0:ℝ) 1, f1 α) =
      2 * (∫ α in Set.Ioc (0:ℝ) 1,
        KeyProp.P x α * halaszSupNormFun F (1 + α) T) := by
    have h := integral_mul_left
      (μ := volume.restrict (Set.Ioc (0:ℝ) 1)) (2 : ℝ)
      (fun α : ℝ => KeyProp.P x α * halaszSupNormFun F (1 + α) T)
    change (∫ α in Set.Ioc (0:ℝ) 1,
      2 * (KeyProp.P x α * halaszSupNormFun F (1 + α) T)) = _
    exact h
  have hIntf2a : (∫ α in Set.Ioc (0:ℝ) 1,
        (1 / T) * (KeyProp.m x α) ^ 2) =
      (1 / T) * (∫ α in Set.Ioc (0:ℝ) 1, (KeyProp.m x α) ^ 2) :=
    integral_mul_left (μ := volume.restrict (Set.Ioc (0:ℝ) 1))
      (1 / T) (fun α : ℝ => (KeyProp.m x α) ^ 2)
  have hIntinner : (∫ α in Set.Ioc (0:ℝ) 1,
        KeyProp.m x α + (1 / T) * (KeyProp.m x α) ^ 2) =
      (∫ α in Set.Ioc (0:ℝ) 1, KeyProp.m x α) +
        (1 / T) * (∫ α in Set.Ioc (0:ℝ) 1, (KeyProp.m x α) ^ 2) := by
    have h := integral_add (μ := volume.restrict (Set.Ioc (0:ℝ) 1))
      hm_intOn hf2a_intOn
    change (∫ α in Set.Ioc (0:ℝ) 1,
        KeyProp.m x α + (1 / T) * (KeyProp.m x α) ^ 2) =
      (∫ α in Set.Ioc (0:ℝ) 1, KeyProp.m x α) +
        (∫ α in Set.Ioc (0:ℝ) 1,
          (1 / T) * (KeyProp.m x α) ^ 2) at h
    rw [h, hIntf2a]
  have hIntf2 : (∫ α in Set.Ioc (0:ℝ) 1, f2 α) =
      (2 * C2) * ((∫ α in Set.Ioc (0:ℝ) 1, KeyProp.m x α) +
        (1 / T) * (∫ α in Set.Ioc (0:ℝ) 1, (KeyProp.m x α) ^ 2)) := by
    have h := integral_mul_left
      (μ := volume.restrict (Set.Ioc (0:ℝ) 1)) (2 * C2)
      (fun α : ℝ => KeyProp.m x α + (1 / T) * (KeyProp.m x α) ^ 2)
    change (∫ α in Set.Ioc (0:ℝ) 1,
      2 * C2 * (KeyProp.m x α + (1 / T) * (KeyProp.m x α) ^ 2)) = _ at h
    rw [h, hIntinner]
  have hIntR : (∫ α in Set.Ioc (0:ℝ) 1, R α) =
      2 * (∫ α in Set.Ioc (0:ℝ) 1,
          KeyProp.P x α * halaszSupNormFun F (1 + α) T) +
        (2 * C2) * ((∫ α in Set.Ioc (0:ℝ) 1, KeyProp.m x α) +
          (1 / T) * (∫ α in Set.Ioc (0:ℝ) 1, (KeyProp.m x α) ^ 2)) := by
    have h := integral_add (μ := volume.restrict (Set.Ioc (0:ℝ) 1))
      hf1_intOn hf2_intOn
    change (∫ α in Set.Ioc (0:ℝ) 1, f1 α + f2 α) =
      (∫ α in Set.Ioc (0:ℝ) 1, f1 α) +
        (∫ α in Set.Ioc (0:ℝ) 1, f2 α) at h
    rw [h, hIntf1, hIntf2]
  have hm_ioc_le : (∫ α in Set.Ioc (0:ℝ) 1, KeyProp.m x α) ≤
      1 + Real.log (Real.log x) := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    exact KeyProp.integral_m_bound hx
  have hm2_ioc_le : (∫ α in Set.Ioc (0:ℝ) 1, (KeyProp.m x α) ^ 2) ≤
      2 * Real.log x := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    exact integral_m_sq_bound hx
  have hinner_bound : (∫ α in Set.Ioc (0:ℝ) 1, KeyProp.m x α) +
        (1 / T) * (∫ α in Set.Ioc (0:ℝ) 1, (KeyProp.m x α) ^ 2) ≤
      (1 + Real.log (Real.log x)) + (1 / T) * (2 * Real.log x) :=
    add_le_add hm_ioc_le
      (mul_le_mul_of_nonneg_left hm2_ioc_le (one_div_nonneg.mpr hT0.le))
  have h2C2_nonneg : 0 ≤ 2 * C2 :=
    mul_nonneg (by norm_num) (le_of_lt hC2pos)
  have hR_ioc_le : (∫ α in Set.Ioc (0:ℝ) 1, R α) ≤
      2 * (∫ α in Set.Ioc (0:ℝ) 1,
        KeyProp.P x α * halaszSupNormFun F (1 + α) T) +
        2 * C2 * ((1 + Real.log (Real.log x)) +
          (1 / T) * (2 * Real.log x)) := by
    calc
      (∫ α in Set.Ioc (0:ℝ) 1, R α)
          = 2 * (∫ α in Set.Ioc (0:ℝ) 1,
                KeyProp.P x α * halaszSupNormFun F (1 + α) T) +
              (2 * C2) * ((∫ α in Set.Ioc (0:ℝ) 1, KeyProp.m x α) +
                (1 / T) * (∫ α in Set.Ioc (0:ℝ) 1, (KeyProp.m x α) ^ 2)) :=
            hIntR
      _ ≤ 2 * (∫ α in Set.Ioc (0:ℝ) 1,
                KeyProp.P x α * halaszSupNormFun F (1 + α) T) +
              (2 * C2) * ((1 + Real.log (Real.log x)) +
                (1 / T) * (2 * Real.log x)) :=
            add_le_add_left (mul_le_mul_of_nonneg_left hinner_bound h2C2_nonneg) _
      _ = 2 * (∫ α in Set.Ioc (0:ℝ) 1,
                KeyProp.P x α * halaszSupNormFun F (1 + α) T) +
            2 * C2 * ((1 + Real.log (Real.log x)) +
              (1 / T) * (2 * Real.log x)) := by ring
  have h37 := step_37_bound_complex hf1 hx
  have h37L : (∫ α in (0:ℝ)..1,
        ∫ y in Set.Ioc (2:ℝ) x,
          (2:ℝ) * y ^ (-(2 + 2 * α)) *
            ‖∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n * (Real.log n : ℂ)‖) =
      ∫ α in (0:ℝ)..1, L α := by
    refine intervalIntegral.integral_congr fun α _ => ?_
    rfl
  rw [h37L] at h37
  let U : ℝ := Real.log (Real.log x)
  let Lx : ℝ := Real.log x
  let Y : ℝ := Lx / T
  have hY0 : 0 ≤ Y := div_nonneg hL0.le hT0.le
  have hS0 : 0 ≤ U + 1 := by
    dsimp [U]
    linarith [hloglog0]
  have hcoef_le :
      2 * C2 * ((1 + U) + (1 / T) * (2 * Lx)) + 2 * (U + 1) ≤
        Cstep * (U + 1 + Y) := by
    have hEqR : (1 / T) * (2 * Lx) = 2 * Y := by
      change (1 / T) * (2 * Lx) = 2 * (Lx / T)
      rw [div_eq_mul_inv, div_eq_mul_inv]
      ring
    rw [hEqR]
    have hLHS : 2 * C2 * ((1 + U) + 2 * Y) + 2 * (U + 1) =
        2 * C2 * (U + 1) + 4 * C2 * Y + 2 * (U + 1) := by ring
    rw [hLHS]
    have hA : 2 * C2 * (U + 1) ≤ (2 * C2) * (U + 1 + Y) := by
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hY0)
        (mul_nonneg (by norm_num) (le_of_lt hC2pos))
    have hB : 4 * C2 * Y ≤ (4 * C2) * (U + 1 + Y) := by
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hS0)
        (mul_nonneg (by norm_num) (le_of_lt hC2pos))
    have hC : 2 * (U + 1) ≤ 2 * (U + 1 + Y) := by
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hY0) (by norm_num)
    have hsum := add_le_add (add_le_add hA hB) hC
    calc
      2 * C2 * (U + 1) + 4 * C2 * Y + 2 * (U + 1)
          ≤ (2 * C2) * (U + 1 + Y) + (4 * C2) * (U + 1 + Y) +
              2 * (U + 1 + Y) := hsum
      _ = Cstep * (U + 1 + Y) := by rw [hCstep]; ring
  have hI_le_ioc : (∫ y in (2:ℝ)..x,
        ‖∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n‖ / y ^ 2) ≤
      2 * (∫ α in Set.Ioc (0:ℝ) 1,
        KeyProp.P x α * halaszSupNormFun F (1 + α) T) +
        Cstep * (Real.log (Real.log x) + 1 + Real.log x / T) := by
    have h47 := h37
    have hRadd := add_le_add_right hR_ioc_le (2 * (Real.log (Real.log x) + 1))
    have hFinal1 : (∫ α in (0:ℝ)..1, L α) + 2 * (Real.log (Real.log x) + 1) ≤
        2 * (∫ α in Set.Ioc (0:ℝ) 1,
          KeyProp.P x α * halaszSupNormFun F (1 + α) T) +
          (2 * C2 * ((1 + Real.log (Real.log x)) +
              (1 / T) * (2 * Real.log x)) +
            2 * (Real.log (Real.log x) + 1)) := by
      calc
        (∫ α in (0:ℝ)..1, L α) + 2 * (Real.log (Real.log x) + 1)
            ≤ (∫ α in Set.Ioc (0:ℝ) 1, R α) +
                2 * (Real.log (Real.log x) + 1) :=
              add_le_add_right hL_interval_le _
        _ ≤ (2 * (∫ α in Set.Ioc (0:ℝ) 1,
                KeyProp.P x α * halaszSupNormFun F (1 + α) T) +
              2 * C2 * ((1 + Real.log (Real.log x)) +
                (1 / T) * (2 * Real.log x))) +
              2 * (Real.log (Real.log x) + 1) := hRadd
        _ = 2 * (∫ α in Set.Ioc (0:ℝ) 1,
                KeyProp.P x α * halaszSupNormFun F (1 + α) T) +
              (2 * C2 * ((1 + Real.log (Real.log x)) +
                  (1 / T) * (2 * Real.log x)) +
                2 * (Real.log (Real.log x) + 1)) := by ring
    have hcoef_orig :
        2 * C2 * ((1 + Real.log (Real.log x)) +
            (1 / T) * (2 * Real.log x)) +
          2 * (Real.log (Real.log x) + 1) ≤
        Cstep * (Real.log (Real.log x) + 1 + Real.log x / T) := by
      change 2 * C2 * ((1 + U) + (1 / T) * (2 * Lx)) + 2 * (U + 1) ≤
        Cstep * (U + 1 + Y)
      exact hcoef_le
    calc
      (∫ y in (2:ℝ)..x, ‖∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n‖ / y ^ 2)
          ≤ (∫ α in (0:ℝ)..1, L α) + 2 * (Real.log (Real.log x) + 1) := h47
      _ ≤ 2 * (∫ α in Set.Ioc (0:ℝ) 1,
              KeyProp.P x α * halaszSupNormFun F (1 + α) T) +
            (2 * C2 * ((1 + Real.log (Real.log x)) +
                (1 / T) * (2 * Real.log x)) +
              2 * (Real.log (Real.log x) + 1)) := hFinal1
      _ ≤ 2 * (∫ α in Set.Ioc (0:ℝ) 1,
              KeyProp.P x α * halaszSupNormFun F (1 + α) T) +
            Cstep * (Real.log (Real.log x) + 1 + Real.log x / T) :=
          add_le_add_left hcoef_orig _
  have hJ_eq : (∫ α in Set.Ioc (0:ℝ) 1,
        KeyProp.P x α * halaszSupNormFun F (1 + α) T) =
      ∫ α in (0:ℝ)..1,
        KeyProp.P x α * halaszSupNormFun (halaszEulerProduct f x) (1 + α) T := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  rw [hJ_eq] at hI_le_ioc
  exact hI_le_ioc

theorem complex_key_proposition : ComplexKeyPropositionStatement := by
  obtain ⟨Cstep, hCstep_pos, hStep⟩ := step_integral_bound_complex
  obtain ⟨C6, hC6_pos, hMean⟩ := halaszMeanLog
  have hlog3gt1 : (1:ℝ) < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num : (0:ℝ) < 3)]
    have := Real.exp_one_lt_d9
    linarith
  have hloglog3pos : 0 < Real.log (Real.log 3) := Real.log_pos hlog3gt1
  set Cbig : ℝ := Cstep + (Cstep + C6) / Real.log (Real.log 3) with hCbig
  have hCbigpos : 0 < Cbig := by
    rw [hCbig]
    have h1 : 0 < (Cstep + C6) / Real.log (Real.log 3) :=
      div_pos (by linarith) hloglog3pos
    linarith
  refine ⟨Cbig, hCbigpos, fun f hf hf1 x T hx hT => ?_⟩
  have hT0 : 0 < T := by linarith
  have hxpos : 0 < x := by linarith
  have hlogx0 : 0 < Real.log x := Real.log_pos (by linarith)
  have hloglog0 : 0 ≤ Real.log (Real.log x) :=
    Real.log_nonneg (one_le_log_of_three_le hx)
  refine ⟨intervalIntegrable_keyIntegrand (f := f) hf1 hx hT0, ?_⟩
  set I : ℝ := ∫ y in (2:ℝ)..x,
      ‖∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n‖ / y ^ 2 with hIdef
  set J : ℝ := ∫ α in (0:ℝ)..1,
      KeyProp.P x α * halaszSupNormFun (halaszEulerProduct f x) (1 + α) T with hJdef
  have hstep := hStep f hf hf1 x T hx hT
  have hI_le : I ≤ 2 * J +
      Cstep * (Real.log (Real.log x) + 1 + Real.log x / T) := by
    simpa only [I, J] using hstep
  have hmean := hMean f hf hf1 x hx
  have hI_mean : (∫ y in (2:ℝ)..x, ‖halaszPartialSum f y‖ / y ^ 2) = I := by
    rw [hIdef]
    rfl
  have hxsum : ‖halaszPartialSum f x‖ =
      ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n‖ := rfl
  rw [hI_mean, hxsum] at hmean
  have hmean_div : (1 / x) * ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n‖ ≤
      (1 / Real.log x) * I + C6 / Real.log x := by
    calc
      (1 / x) * ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n‖
          ≤ (1 / x) * (x / Real.log x * I + C6 * x / Real.log x) := by
            refine mul_le_mul_of_nonneg_left hmean (one_div_nonneg.mpr hxpos.le)
      _ = (1 / Real.log x) * I + C6 / Real.log x := by
            field_simp [hxpos.ne', hlogx0.ne']
            try ring
  have hIterm : (1 / Real.log x) * I ≤
      (2 / Real.log x) * J +
        Cstep * (Real.log (Real.log x) + 1 + Real.log x / T) / Real.log x := by
    have h1 := mul_le_mul_of_nonneg_left hI_le (one_div_nonneg.mpr hlogx0.le)
    calc
      (1 / Real.log x) * I
          ≤ (1 / Real.log x) * (2 * J +
              Cstep * (Real.log (Real.log x) + 1 + Real.log x / T)) := h1
      _ = (2 / Real.log x) * J +
            Cstep * (Real.log (Real.log x) + 1 + Real.log x / T) / Real.log x := by
            ring
  have hlogloggeom : Real.log (Real.log 3) ≤ Real.log (Real.log x) := by
    refine Real.log_le_log (Real.log_pos (by norm_num : (1:ℝ) < 3)) ?_
    exact Real.log_le_log (by norm_num : (0:ℝ) < 3) hx
  have hCbig_ge : Cstep ≤ Cbig := by
    rw [hCbig]
    have hq : 0 ≤ (Cstep + C6) / Real.log (Real.log 3) :=
      div_nonneg (by linarith) hloglog3pos.le
    linarith
  have hCU : Cstep + C6 ≤ (Cbig - Cstep) * Real.log (Real.log x) := by
    have hdiff : Cbig - Cstep = (Cstep + C6) / Real.log (Real.log 3) := by
      rw [hCbig]; ring
    rw [hdiff]
    have hcoef : 0 ≤ (Cstep + C6) / Real.log (Real.log 3) :=
      div_nonneg (by linarith) hloglog3pos.le
    have hm := mul_le_mul_of_nonneg_left hlogloggeom hcoef
    have hcancel : (Cstep + C6) / Real.log (Real.log 3) * Real.log (Real.log 3) =
        Cstep + C6 := by
      field_simp [hloglog3pos.ne']
    rwa [hcancel] at hm
  have herr :
      Cstep * (Real.log (Real.log x) + 1 + Real.log x / T) / Real.log x +
          C6 / Real.log x ≤
        Cbig * (1 / T + Real.log (Real.log x) / Real.log x) := by
    let U : ℝ := Real.log (Real.log x)
    let Lx : ℝ := Real.log x
    let Y : ℝ := Lx / T
    change Cstep * (U + 1 + Y) / Lx + C6 / Lx ≤
      Cbig * (1 / T + U / Lx)
    have hU0 : 0 ≤ U := hloglog0
    have hLx0 : 0 ≤ Lx := hlogx0.le
    have hY0 : 0 ≤ Y := div_nonneg hLx0 hT0.le
    have hLT_bound : Cstep * Y ≤ Cbig * Y :=
      mul_le_mul_of_nonneg_right hCbig_ge hY0
    have hU_bound : Cstep * U + (Cstep + C6) ≤ Cbig * U := by
      calc
        Cstep * U + (Cstep + C6)
            ≤ Cstep * U + (Cbig - Cstep) * U :=
              add_le_add_left hCU (Cstep * U)
        _ = Cbig * U := by ring
    have hnum :
        Cstep * (U + 1 + Y) + C6 ≤ Cbig * (U + Y) := by
      have e1 : Cstep * (U + 1 + Y) + C6 =
          Cstep * U + (Cstep + C6) + Cstep * Y := by ring
      have e2 : Cbig * (U + Y) = Cbig * U + Cbig * Y := by ring
      rw [e1, e2]
      exact add_le_add hU_bound hLT_bound
    have hdiv := div_le_div_of_nonneg_right hnum hLx0
    have eLHS : Cstep * (U + 1 + Y) / Lx + C6 / Lx =
        (Cstep * (U + 1 + Y) + C6) / Lx := by ring
    have eRHS : Cbig * (1 / T + U / Lx) =
        (Cbig * (U + Y)) / Lx := by
      change Cbig * (1 / T + U / Lx) =
        (Cbig * (U + Lx / T)) / Lx
      have hdiv1 : (U + Lx / T) / Lx = U / Lx + 1 / T := by
        rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
        have hLxinv : Lx * Lx⁻¹ = 1 := mul_inv_cancel₀ hlogx0.ne'
        calc
          (U + Lx * T⁻¹) * Lx⁻¹ = U * Lx⁻¹ + (Lx * Lx⁻¹) * T⁻¹ := by ring
          _ = U * Lx⁻¹ + 1 * T⁻¹ := by rw [hLxinv]
      have hadd : 1 / T + U / Lx = U / Lx + 1 / T := by ring
      rw [hadd, ← hdiv1, div_eq_mul_inv, div_eq_mul_inv]
      ring
    rw [eLHS, eRHS]
    exact hdiv
  have hmain1 : (1 / x) * ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n‖ ≤
      (2 / Real.log x) * J +
        (Cstep * (Real.log (Real.log x) + 1 + Real.log x / T) / Real.log x +
          C6 / Real.log x) := by
    calc
      (1 / x) * ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n‖
          ≤ (1 / Real.log x) * I + C6 / Real.log x := hmean_div
      _ ≤ ((2 / Real.log x) * J +
            Cstep * (Real.log (Real.log x) + 1 + Real.log x / T) / Real.log x) +
            C6 / Real.log x := add_le_add_right hIterm _
      _ = (2 / Real.log x) * J +
            (Cstep * (Real.log (Real.log x) + 1 + Real.log x / T) / Real.log x +
              C6 / Real.log x) := by ring
  calc
    (1 / x) * ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n‖
        ≤ (2 / Real.log x) * J +
            (Cstep * (Real.log (Real.log x) + 1 + Real.log x / T) / Real.log x +
              C6 / Real.log x) := hmain1
    _ ≤ (2 / Real.log x) * J +
          Cbig * (1 / T + Real.log (Real.log x) / Real.log x) :=
        add_le_add_left herr ((2 / Real.log x) * J)
    _ = (2 / Real.log x) * J + Cbig *
          (1 / T + Real.log (Real.log x) / Real.log x) := rfl

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
