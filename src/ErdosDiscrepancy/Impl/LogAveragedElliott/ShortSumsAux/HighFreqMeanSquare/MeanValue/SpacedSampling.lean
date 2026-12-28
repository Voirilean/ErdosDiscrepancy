import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare.Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux.MontgomeryVaughan
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare.MeanValue.UnitIntervalSampling
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare.MeanValue.DirPolyDerivative

noncomputable section

open MeasureTheory
open ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare

theorem well_spaced_large_value : WellSpacedLargeValueStatement := by
  obtain ⟨C, hC, hmv⟩ := halaszMontgomeryVaughan
  refine ⟨(2 * C) * (2 + (Real.log 2)⁻¹), by positivity, ?_⟩
  intro a N T S hN hT hS hsep
  let R : ℝ := T + 1
  let L : ℝ := Real.log (2 * (N : ℝ))
  let b : ℕ → ℂ := fun n => a n * ((Real.log (n : ℝ) : ℂ) * Complex.I)
  let E : ℝ := ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2
  let D : ℝ := ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2
  let f : ℝ → ℝ := fun t => ‖mrDirPoly a N t‖ ^ 2
  let q : ℝ → ℝ := fun t => ‖mrDirPoly b N t‖ ^ 2
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hR : 1 ≤ R := by dsimp [R]; linarith
  have hlog : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by linarith)
  have hlogpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : 0 < L := hlogpos.trans_le hlog
  have hE : 0 ≤ E := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hD : D ≤ L ^ 2 * E := by
    dsimp [D, E]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n hn
    have hn' := Finset.mem_Icc.mp hn
    have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn'.1
    have hnN : (n : ℝ) ≤ N := by exact_mod_cast hn'.2
    have hl₀ : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn₁
    have hl : Real.log (n : ℝ) ≤ L :=
      Real.log_le_log (by linarith) (by linarith)
    change ‖a n * ((Real.log (n : ℝ) : ℂ) * Complex.I)‖ ^ 2 ≤ L ^ 2 * ‖a n‖ ^ 2
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl₀,
      Complex.norm_I, mul_one, mul_pow, mul_comm (L ^ 2) (‖a n‖ ^ 2)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl₀ hl 2) (sq_nonneg _)
  have hc (c : ℕ → ℂ) : Continuous (fun t => ‖mrDirPoly c N t‖ ^ 2) := by
    unfold mrDirPoly
    fun_prop
  have hf : Continuous f := hc a
  have hq : Continuous q := hc b
  have hi : IntervalIntegrable f volume (-R) R := hf.intervalIntegrable _ _
  have hj : IntervalIntegrable q volume (-R) R := hq.intervalIntegrable _ _
  have hsamp := unit_interval_sampling f (fun t => L * f t + L⁻¹ * q t) R S hf
    ((continuous_const.mul hf).add (continuous_const.mul hq))
    (fun t => sq_nonneg _) (fun t => by dsimp [f, q]; positivity)
    (fun t => mrDirPoly_norm_sq_deriv_bound a N L hL t) (by linarith)
    (fun t ht => by have hh := abs_le.mp (hS t ht); dsimp [R]; constructor <;> linarith)
    hsep
  have hmean₁ : (∫ t in (-R)..R, f t) ≤ C * (R + (N : ℝ)) * E :=
    hmv a N R hN hR
  have hmean₂ : (∫ t in (-R)..R, q t) ≤ C * (R + (N : ℝ)) * D :=
    hmv b N R hN hR
  have hCR : 0 ≤ C * (R + (N : ℝ)) := by positivity
  have hmean₂' := hmean₂.trans (mul_le_mul_of_nonneg_left hD hCR)
  have hsum : (∑ t ∈ S, f t) ≤ C * (R + (N : ℝ)) * (1 + 2 * L) * E := by
    refine hsamp.trans ?_
    rw [intervalIntegral.integral_add hi ((hi.const_mul L).add (hj.const_mul L⁻¹)),
      intervalIntegral.integral_add (hi.const_mul L) (hj.const_mul L⁻¹),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    calc
      _ ≤ C * (R + (N : ℝ)) * E +
          (L * (C * (R + (N : ℝ)) * E) +
            L⁻¹ * (C * (R + (N : ℝ)) * (L ^ 2 * E))) :=
        add_le_add hmean₁ (add_le_add
          (mul_le_mul_of_nonneg_left hmean₁ hL.le)
          (mul_le_mul_of_nonneg_left hmean₂' (inv_nonneg.mpr hL.le)))
      _ = _ := by field_simp [hL.ne']; ring
  have hsize : R + (N : ℝ) ≤ 2 * (T + (N : ℝ)) := by dsimp [R]; linarith
  have hfactor : 1 + 2 * L ≤ (2 + (Real.log 2)⁻¹) * L := by
    have hh := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hlogpos.le)
    rw [inv_mul_cancel₀ hlogpos.ne'] at hh
    linarith
  refine hsum.trans ?_
  calc
    _ ≤ (C * (2 * (T + (N : ℝ)))) * ((2 + (Real.log 2)⁻¹) * L) * E := by
      gcongr
    _ = _ := by ring

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare
