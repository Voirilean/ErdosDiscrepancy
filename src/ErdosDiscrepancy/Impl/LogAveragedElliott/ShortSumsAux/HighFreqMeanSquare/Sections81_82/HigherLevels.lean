import Mathlib
import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare.Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare.MeanValue.ContinuousMean
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare.Moment
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare.Sections81_82.SubsetBuchstab

/-!
# MR §8.2: Higher-level `T_j` bound (`2 ≤ j ≤ J`)

Proves `high_freq_tj_higher_levels`, bounding
`∫_{-T}^T ∑_{j=2}^J 1_{t ∈ T_j ∩ T₁} ‖F(1+it)‖² dt`
by an absolute constant times
`(T / (X / Q₁) + 1) * ((log Q₁)^{1/3} / P₁^{1/6 - η} + (log X)^{-1/50})`.
-/

noncomputable section

set_option maxHeartbeats 2400000

open scoped BigOperators Classical
open MeasureTheory
open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.Defs

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare

/-! ### Elementary inequalities and measurability helpers -/

private lemma log_ten_gt : (9 : ℝ) / 4 < Real.log 10 := by
  have hexp : Real.exp ((9 : ℝ) / 4) < 10 := by
    have h1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    have hpow : (Real.exp ((9 : ℝ) / 4)) ^ 4 = Real.exp 9 := by
      rw [← Real.exp_nat_mul]; norm_num
    have h9 : Real.exp 9 = (Real.exp 1) ^ 9 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hlt : (Real.exp 1) ^ 9 < (10 : ℝ) ^ 4 := by
      calc (Real.exp 1) ^ 9 < (2.72 : ℝ) ^ 9 := by gcongr
        _ < (10 : ℝ) ^ 4 := by norm_num
    have h4 : (Real.exp ((9 : ℝ) / 4)) ^ 4 < (10 : ℝ) ^ 4 := by
      rw [hpow, h9]; exact hlt
    by_contra hge
    push_neg at hge
    have : (10 : ℝ) ^ 4 ≤ (Real.exp ((9 : ℝ) / 4)) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) hge 4
    linarith
  rw [← Real.log_exp ((9 : ℝ) / 4)]
  exact Real.log_lt_log (Real.exp_pos _) hexp

private lemma log_le_six_rpow_sixth {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 6 * x ^ ((1 : ℝ) / 6) := by
  have hx_pos : 0 < x := by linarith
  have h1 : Real.log (x ^ ((1 : ℝ) / 6)) ≤ x ^ ((1 : ℝ) / 6) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos _)
  rw [Real.log_rpow hx_pos] at h1
  linarith

private lemma sum_inv_sq_from_two (J : ℕ) :
    ∑ j ∈ Finset.Icc 2 J, (1 : ℝ) / ((j : ℝ) ^ 2) ≤ 2 := by
  by_cases hJ : J < 2
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; norm_num
  · push_neg at hJ
    have hstep : ∀ k ∈ Finset.Icc 2 J,
        (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) := by
      intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        linarith
      rw [div_sub_div _ _ hk1_pos.ne' hk_pos.ne',
        div_le_div_iff₀ (sq_pos_of_pos hk_pos) (mul_pos hk1_pos hk_pos)]
      nlinarith
    have htele : ∑ k ∈ Finset.Icc 2 J, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) =
        1 / ((2 : ℝ) - 1) - 1 / (J : ℝ) := by
      clear hstep
      induction J, hJ using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        rw [Finset.sum_Icc_succ_top (by omega), ih]
        push_cast; ring
    have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (show 0 < J by omega)
    have h1 := (Finset.sum_le_sum hstep).trans_eq htele
    have h2 : 0 ≤ 1 / (J : ℝ) := by positivity
    linarith

private lemma continuous_mrQPoly_hl (c : ℕ → ℂ) (P Q v H : ℝ) :
    Continuous fun t : ℝ => mrQPoly c P Q v H ((1 : ℂ) + (t : ℂ) * Complex.I) := by
  unfold mrQPoly
  refine continuous_finset_sum _ fun p hp => ?_
  have hp2 : 2 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have hlin : Continuous fun t : ℝ =>
      ((1 : ℂ) + (t : ℂ) * Complex.I) * Complex.log (p : ℂ) :=
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).mul continuous_const
  have hEq : (fun t : ℝ => c p / (p : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)) =
      fun t : ℝ => c p / Complex.exp (((1 : ℂ) + (t : ℂ) * Complex.I) * Complex.log (p : ℂ)) := by
    funext t
    rw [Complex.cpow_def_of_ne_zero hp0, mul_comm (Complex.log (p : ℂ))]
  rw [hEq]
  exact continuous_const.div (Complex.continuous_exp.comp hlin) (fun _ => Complex.exp_ne_zero _)

private lemma continuous_mrRPoly_hl (b : ℕ → ℂ) (P Q v H X : ℝ) :
    Continuous fun t : ℝ => mrRPoly b P Q v H X ((1 : ℂ) + (t : ℂ) * Complex.I) := by
  unfold mrRPoly
  refine continuous_finset_sum _ fun m _ => ?_
  by_cases hm0 : m = 0
  · subst hm0
    have hzero : (fun t : ℝ =>
        b 0 / ((0 : ℕ) : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I) /
          ((countPrimesIn P Q 0 : ℂ) + 1)) = fun _ => 0 := by
      funext t
      have hs : ((1 : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
        intro h; have := congrArg Complex.re h; simp at this
      rw [show ((0 : ℕ) : ℂ) = 0 from Nat.cast_zero, Complex.zero_cpow hs, div_zero, zero_div]
    rw [hzero]; exact continuous_const
  · have hm' : (m : ℂ) ≠ 0 := by simpa using hm0
    have hlin : Continuous fun t : ℝ =>
        ((1 : ℂ) + (t : ℂ) * Complex.I) * Complex.log (m : ℂ) :=
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).mul continuous_const
    have hEq : (fun t : ℝ => b m / (m : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I) /
          ((countPrimesIn P Q m : ℂ) + 1)) =
        fun t : ℝ => b m / Complex.exp (((1 : ℂ) + (t : ℂ) * Complex.I) * Complex.log (m : ℂ)) /
          ((countPrimesIn P Q m : ℂ) + 1) := by
      funext t
      rw [Complex.cpow_def_of_ne_zero hm', mul_comm (Complex.log (m : ℂ))]
    rw [hEq]
    exact (continuous_const.div (Complex.continuous_exp.comp hlin)
      (fun _ => Complex.exp_ne_zero _)).div_const _

private lemma measurableSet_mrTjSet_hl (f : ℕ → ℂ) (P Q : ℕ → ℝ) (η : ℝ) (j : ℕ) :
    MeasurableSet (mrTjSet f P Q η j) := by
  unfold mrTjSet
  have h1 : MeasurableSet {t : ℝ |
      ∀ v ∈ mrI (mrH (P 1) (Q 1) η j) (P j) (Q j),
        ‖mrQPoly f (P j) (Q j) (v : ℝ) (mrH (P 1) (Q 1) η j)
            ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          Real.exp (-(mrAlpha η j * (v : ℝ) / mrH (P 1) (Q 1) η j))} := by
    rw [Set.setOf_forall]
    refine MeasurableSet.iInter fun v => ?_
    rw [Set.setOf_forall]
    refine MeasurableSet.iInter fun _ => ?_
    exact (isClosed_le (continuous_mrQPoly_hl f (P j) (Q j) (v : ℝ) (mrH (P 1) (Q 1) η j)).norm
      continuous_const).measurableSet
  have h2 : MeasurableSet {t : ℝ |
      ∀ i ∈ Finset.Icc 1 (j - 1),
        ∃ v ∈ mrI (mrH (P 1) (Q 1) η i) (P i) (Q i),
          Real.exp (-(mrAlpha η i * (v : ℝ) / mrH (P 1) (Q 1) η i)) <
            ‖mrQPoly f (P i) (Q i) (v : ℝ) (mrH (P 1) (Q 1) η i)
                ((1 : ℂ) + (t : ℂ) * Complex.I)‖} := by
    rw [Set.setOf_forall]
    refine MeasurableSet.iInter fun i => ?_
    rw [Set.setOf_forall]
    refine MeasurableSet.iInter fun _ => ?_
    rw [Set.setOf_exists]
    refine MeasurableSet.iUnion fun v => ?_
    by_cases hv : v ∈ mrI (mrH (P 1) (Q 1) η i) (P i) (Q i)
    · simpa [hv] using (isOpen_lt continuous_const
        (continuous_mrQPoly_hl f (P i) (Q i) (v : ℝ) (mrH (P 1) (Q 1) η i)).norm).measurableSet
    · simp [hv]
  exact h1.inter h2

private lemma intervalIntegrable_finset_sum_hl {ι : Type*} (s : Finset ι)
    (g : ι → ℝ → ℝ) (a b : ℝ)
    (hg : ∀ i ∈ s, IntervalIntegrable (g i) volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, g i t) volume a b := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using (intervalIntegrable_const (c := (0 : ℝ)))
  | @insert i s hi ih =>
    have hfun : (fun t => ∑ j ∈ insert i s, g j t) =
        fun t => g i t + ∑ j ∈ s, g j t := by
      funext t; exact Finset.sum_insert hi
    rw [hfun]
    exact (hg i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hg j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegrable_tj_hl (P Q : ℕ → ℝ) (J : ℕ) (f : ℕ → ℂ)
    (η t₁ X T : ℝ) (j : ℕ) :
    IntervalIntegrable (fun t : ℝ =>
      if t ∈ mrTjSet f P Q η j ∧ t ∈ highFreqT1 f t₁ X then
        ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2
      else 0) volume (-T) T := by
  have hcont : Continuous fun t : ℝ =>
      ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2 :=
    (continuous_dirPolyTypical_line P Q J f X).norm.pow 2
  have hmeas : MeasurableSet (mrTjSet f P Q η j ∩ highFreqT1 f t₁ X) :=
    (measurableSet_mrTjSet_hl f P Q η j).inter (measurableSet_highFreqT1 f t₁ X)
  have hfun : (fun t : ℝ =>
      if t ∈ mrTjSet f P Q η j ∧ t ∈ highFreqT1 f t₁ X then
        ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2
      else 0) =
      (mrTjSet f P Q η j ∩ highFreqT1 f t₁ X).indicator
        (fun t : ℝ => ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2) := by
    funext t; simp [Set.indicator, Set.mem_inter_iff]
  rw [hfun]
  constructor
  · exact (hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator hmeas
  · exact (hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator hmeas

private lemma continuous_mrPrimeDyadicPoly_hl (c : ℕ → ℂ) (Y : ℝ) :
    Continuous fun t : ℝ => mrPrimeDyadicPoly c Y t := by
  unfold mrPrimeDyadicPoly
  refine continuous_finset_sum _ fun p hp => ?_
  have hp2 : 2 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have hlin : Continuous fun t : ℝ =>
      ((1 : ℂ) + (t : ℂ) * Complex.I) * Complex.log (p : ℂ) :=
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).mul continuous_const
  have hEq : (fun t : ℝ => c p / (p : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)) =
      fun t : ℝ => c p / Complex.exp (((1 : ℂ) + (t : ℂ) * Complex.I) * Complex.log (p : ℂ)) := by
    funext t
    rw [Complex.cpow_def_of_ne_zero hp0, mul_comm (Complex.log (p : ℂ))]
  rw [hEq]
  exact continuous_const.div (Complex.continuous_exp.comp hlin) (fun _ => Complex.exp_ne_zero _)

private lemma continuous_mrDenseDyadicPoly_hl (a : ℕ → ℂ) (X Y₂ : ℝ) :
    Continuous fun t : ℝ => mrDenseDyadicPoly a X Y₂ t := by
  unfold mrDenseDyadicPoly
  refine continuous_finset_sum _ fun m _ => ?_
  by_cases hm0 : m = 0
  · subst hm0
    have hzero : (fun t : ℝ => a 0 / ((0 : ℕ) : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)) =
        fun _ => 0 := by
      funext t
      have hs : ((1 : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
        intro h; have := congrArg Complex.re h; simp at this
      rw [show ((0 : ℕ) : ℂ) = 0 from Nat.cast_zero, Complex.zero_cpow hs, div_zero]
    rw [hzero]; exact continuous_const
  · have hm' : (m : ℂ) ≠ 0 := by simpa using hm0
    have hlin : Continuous fun t : ℝ =>
        ((1 : ℂ) + (t : ℂ) * Complex.I) * Complex.log (m : ℂ) :=
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).mul continuous_const
    have hEq : (fun t : ℝ => a m / (m : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)) =
        fun t : ℝ => a m / Complex.exp (((1 : ℂ) + (t : ℂ) * Complex.I) * Complex.log (m : ℂ)) := by
      funext t
      rw [Complex.cpow_def_of_ne_zero hm', mul_comm (Complex.log (m : ℂ))]
    rw [hEq]
    exact continuous_const.div (Complex.continuous_exp.comp hlin) (fun _ => Complex.exp_ne_zero _)

/-! ### Monotonicity of `ValidIntervals` -/

private lemma validIntervals_mono {η X₀ : ℝ} {P Q : ℕ → ℝ} {J : ℕ}
    (hVal : ValidIntervals η X₀ P Q J) :
    (∀ i j : ℕ, 1 ≤ i → i ≤ j → P i ≤ P j) ∧
    (∀ i j : ℕ, 1 ≤ i → i ≤ j → Q i ≤ Q j) ∧
    (∀ i j : ℕ, 1 ≤ i → i < j → Q i < P j) := by
  have hQ_step : ∀ k : ℕ, 1 ≤ k → Q k < Q (k + 1) := fun k hk =>
    lt_trans (hVal.Q_lt_next_P k hk) (hVal.P_lt_Q (k + 1) (by omega))
  have hP_step : ∀ k : ℕ, 1 ≤ k → P k < P (k + 1) := fun k hk =>
    lt_trans (hVal.P_lt_Q k hk) (hVal.Q_lt_next_P k hk)
  have hP_mono : ∀ i j : ℕ, 1 ≤ i → i ≤ j → P i ≤ P j := by
    intro i j hi hij
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih => exact le_trans ih (hP_step m (by omega)).le
  have hQ_mono : ∀ i j : ℕ, 1 ≤ i → i ≤ j → Q i ≤ Q j := by
    intro i j hi hij
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih => exact le_trans ih (hQ_step m (by omega)).le
  have hQP : ∀ i j : ℕ, 1 ≤ i → i < j → Q i < P j := by
    intro i j hi hij
    exact lt_of_lt_of_le (hVal.Q_lt_next_P i hi) (hP_mono (i + 1) j (by omega) (by omega))
  exact ⟨hP_mono, hQ_mono, hQP⟩

/-! ### Trivial mean-value bound on `dirPolyTypical` -/

private lemma dirPolyTypical_mean_value_le
    {C_MV : ℝ} (hCMV_pos : 0 < C_MV)
    (hMV : ∀ (a : ℕ → ℂ) (N : ℕ) (T : ℝ), 1 ≤ N → 1 ≤ T →
      (∫ t in (-T)..T, ‖mrDirPoly a N t‖ ^ 2) ≤
        C_MV * (T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2)
    (P Q : ℕ → ℝ) (J : ℕ) (f : ℕ → ℂ) (X T : ℝ)
    (hX : 4 ≤ X) (hT1 : 1 ≤ T) (hTX : T ≤ X / 2)
    (hfBound : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) :
    (∫ t in (-T)..T, ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2) ≤
      24 * C_MV := by
  set N : ℕ := ⌊2 * X⌋₊
  have hN_ge1 : 1 ≤ N := Nat.le_floor (by norm_num; linarith)
  have hN_le : (N : ℝ) ≤ 2 * X := Nat.floor_le (by linarith)
  let a : ℕ → ℂ := fun n =>
    if n ∈ Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊ ∧ HasTypicalFactors P Q J n then f n / (n : ℂ) else 0
  have hEq : ∀ t : ℝ,
      dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X = mrDirPoly a N (-t) := by
    intro t
    unfold dirPolyTypical mrDirPoly
    have hsub : (Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊).filter (fun n : ℕ => HasTypicalFactors P Q J n) ⊆
        Finset.Icc 1 N := by
      intro n hn
      have hn' := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
      have h1 : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by norm_num; linarith)
      exact Finset.mem_Icc.mpr ⟨le_trans h1 hn'.1, hn'.2⟩
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun n hn => ?_
      have hn' := Finset.mem_filter.mp hn
      have hn1 : 1 ≤ n := by
        have h1 : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by norm_num; linarith)
        exact le_trans h1 (Finset.mem_Icc.mp hn'.1).1
      have hnc0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      simp only [a, if_pos hn']
      rw [div_eq_mul_inv, Complex.cpow_def_of_ne_zero hnc0, ← Complex.exp_neg]
      have hlog : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_log hn_pos.le]
      rw [hlog]
      have hsplit : -((Real.log (n : ℝ) : ℂ) * ((1 : ℂ) + (t : ℂ) * Complex.I)) =
          (-(Real.log (n : ℝ) : ℂ)) + (((-t : ℝ) : ℂ) * (Real.log (n : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [hsplit, Complex.exp_add]
      have hexp_neg : Complex.exp (-(Real.log (n : ℝ) : ℂ)) = (n : ℂ)⁻¹ := by
        rw [Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hn_pos, Complex.ofReal_natCast]
      rw [hexp_neg, div_eq_mul_inv, ← mul_assoc]
    · intro n _ hnot
      have hnot' : ¬ (n ∈ Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊ ∧ HasTypicalFactors P Q J n) := by
        intro hc; exact hnot (Finset.mem_filter.mpr hc)
      dsimp only [a]
      rw [if_neg hnot', zero_mul]
  have hint_eq :
      (∫ t in (-T)..T, ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2) =
      ∫ t in (-T)..T, ‖mrDirPoly a N t‖ ^ 2 := by
    have h1 :
        (∫ t in (-T)..T, ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2) =
        ∫ t in (-T)..T, ‖mrDirPoly a N (-t)‖ ^ 2 :=
      intervalIntegral.integral_congr fun t _ => by rw [hEq t]
    rw [h1, intervalIntegral.integral_comp_neg (fun u => ‖mrDirPoly a N u‖ ^ 2)]
    simp
  rw [hint_eq]
  have hmv := hMV a N T hN_ge1 hT1
  have hsum_le : ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 ≤ 8 / X := by
    have hterm : ∀ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 ≤ 4 / X ^ 2 := by
      intro n _
      by_cases hc : n ∈ Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊ ∧ HasTypicalFactors P Q J n
      · simp only [a, if_pos hc, norm_div, Complex.norm_natCast, div_pow]
        have hn1 : 1 ≤ n := le_trans (Nat.le_floor (by norm_num; linarith)) (Finset.mem_Icc.mp hc.1).1
        have hfn : ‖f n‖ ^ 2 ≤ 1 := by
          have := hfBound n hn1; nlinarith [norm_nonneg (f n)]
        have hn_ge : X / 2 ≤ (n : ℝ) := by
          have h1 : (⌊X⌋₊ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hc.1).1
          have h2 : X - 1 < (⌊X⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one X]
          linarith
        have hsq : (X / 2) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hn_ge 2
        calc ‖f n‖ ^ 2 / (n : ℝ) ^ 2 ≤ 1 / (X / 2) ^ 2 :=
              div_le_div₀ (by norm_num) hfn (by positivity) hsq
          _ = 4 / X ^ 2 := by field_simp [show X ≠ 0 by linarith]; ring
      · simp only [a, if_neg hc, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
        positivity
    calc ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2
        ≤ ∑ _n ∈ Finset.Icc 1 N, (4 / X ^ 2) := Finset.sum_le_sum hterm
      _ = ((Finset.Icc 1 N).card : ℝ) * (4 / X ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = (N : ℝ) * (4 / X ^ 2) := by rw [Nat.card_Icc, Nat.add_sub_cancel]
      _ ≤ (2 * X) * (4 / X ^ 2) := mul_le_mul_of_nonneg_right hN_le (by positivity)
      _ = 8 / X := by field_simp [show X ≠ 0 by linarith]; ring
  have hTN : T + (N : ℝ) ≤ 3 * X := by linarith
  calc (∫ t in (-T)..T, ‖mrDirPoly a N t‖ ^ 2)
      ≤ C_MV * (T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := hmv
    _ ≤ C_MV * (3 * X) * (8 / X) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hTN hCMV_pos.le) hsum_le
          (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = 24 * C_MV := by field_simp [show X ≠ 0 by linarith]; ring

/-! ### Per-(v, w) moment bound helper for `higher_level_j_bound` -/

private lemma higher_level_vw_bound
    {C_M : ℝ} (hCM_pos : 0 < C_M)
    (hM : ∀ (Y₁ Y₂ X T : ℝ) (a c : ℕ → ℂ),
        2 ≤ Y₁ → Y₁ ≤ Y₂ → 1 ≤ X → 1 ≤ T →
        (∀ n, ‖a n‖ ≤ 1) → (∀ n, ‖c n‖ ≤ 1) →
        (∫ t in (-T)..T,
            ‖(mrPrimeDyadicPoly c Y₁ t) ^ (mrMomentL Y₁ Y₂) *
                mrDenseDyadicPoly a X Y₂ t‖ ^ 2) ≤
          C_M * (T / X + (2 : ℝ) ^ (mrMomentL Y₁ Y₂) * Y₁) *
            (Nat.factorial (mrMomentL Y₁ Y₂ + 1) : ℝ) ^ 2)
    {η X T : ℝ} {P Q : ℕ → ℝ} {j : ℕ} {Hj Hj1 : ℝ}
    {a_v : ℕ → ℂ} {c_w : ℕ → ℕ → ℂ}
    (hη0 : 0 < η) (hη6 : η < 1 / 6)
    (hj2 : 2 ≤ j) (hj_pos : (0 : ℝ) < (j : ℝ)) (hj_ge2 : (2 : ℝ) ≤ (j : ℝ))
    (hj1_ge1 : 1 ≤ j - 1) (hj1_cast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1)
    (hX_pos : 0 < X) (hX_ge1 : 1 ≤ X) (hT1 : 1 ≤ T)
    (hQ1_gt10 : 10 < Q 1) (hPj1_gt10 : 10 < P (j - 1)) (hPj1_lt_Qj1 : P (j - 1) < Q (j - 1))
    (hlogPj1_gt : (9 : ℝ) / 4 < Real.log (P (j - 1)))
    (hlogQj1_gt : (9 : ℝ) / 4 < Real.log (Q (j - 1)))
    (hHj_ge2 : 2 ≤ Hj) (hHj1_ge2 : 2 ≤ Hj1)
    (hA1 : Real.log (Real.log (Q j)) / (Real.log (P (j - 1)) - 1) ≤ η / (4 * (j : ℝ) ^ 2))
    (hA2 : 8 * Real.log (Q (j - 1)) + 16 * Real.log (j : ℝ) ≤ (η / (j : ℝ) ^ 2) * Real.log (P j))
    (hlogPj_ge_432 : 432 ≤ Real.log (P j))
    (hlogQj_gt_432 : 432 < Real.log (Q j))
    (hloglogQj_gt5 : 5 < Real.log (Real.log (Q j)))
    (hav_bd : ∀ n, ‖a_v n‖ ≤ 1) (hcw_bd : ∀ w n, ‖c_w w n‖ ≤ 1)
    {v w : ℕ} (hv : v ∈ mrI Hj (P j) (Q j)) (hw : w ∈ mrI Hj1 (P (j - 1)) (Q (j - 1))) :
    Real.exp (-(2 * mrAlpha η j * ((v : ℝ) / Hj))) *
      (Real.exp (2 * (mrMomentL (Real.exp ((w : ℝ) / Hj1)) (Real.exp ((v : ℝ) / Hj)) : ℝ) *
          mrAlpha η (j - 1) * ((w : ℝ) / Hj1)) *
        ∫ t in (-T)..T,
          ‖(mrPrimeDyadicPoly (c_w w) (Real.exp ((w : ℝ) / Hj1)) t) ^
              (mrMomentL (Real.exp ((w : ℝ) / Hj1)) (Real.exp ((v : ℝ) / Hj))) *
            mrDenseDyadicPoly a_v X (Real.exp ((v : ℝ) / Hj)) t‖ ^ 2) ≤
      2 * C_M * (T / (X / Q 1) + 1) *
        Real.exp (-(9 / 20) * (η / (j : ℝ) ^ 2) * Real.log (P j) +
          (13 / 8) * Real.log (Q (j - 1)) + 1) := by
  set Y₁ : ℝ := Real.exp ((w : ℝ) / Hj1)
  set Y₂ : ℝ := Real.exp ((v : ℝ) / Hj)
  set ℓ : ℕ := mrMomentL Y₁ Y₂
  have hlogY1 : Real.log Y₁ = (w : ℝ) / Hj1 := Real.log_exp _
  have hlogY2 : Real.log Y₂ = (v : ℝ) / Hj := Real.log_exp _
  have hlogY1_lo : Real.log (P (j - 1)) - 1 ≤ Real.log Y₁ := by
    rw [hlogY1]
    have h1 : Hj1 * Real.log (P (j - 1)) - 1 < (w : ℝ) := by
      have hfl := Nat.lt_floor_add_one (Hj1 * Real.log (P (j - 1)))
      have hw1 : (⌊Hj1 * Real.log (P (j - 1))⌋₊ : ℝ) ≤ (w : ℝ) :=
        Nat.cast_le.mpr (Finset.mem_Icc.mp hw).1
      linarith
    rw [le_div_iff₀ (by linarith only [hHj1_ge2])]
    nlinarith only [h1, hHj1_ge2]
  have hlogY1_pos : (5 : ℝ) / 4 < Real.log Y₁ := by linarith only [hlogY1_lo, hlogPj1_gt]
  have hlogY1_gt0 : 0 < Real.log Y₁ := by linarith only [hlogY1_pos]
  have hlogY1_hi : Real.log Y₁ ≤ Real.log (Q (j - 1)) := by
    rw [hlogY1, div_le_iff₀ (by linarith only [hHj1_ge2])]
    have h1 : (w : ℝ) ≤ Hj1 * Real.log (Q (j - 1)) :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hw).2).trans (Nat.floor_le (by positivity))
    linarith only [h1]
  have hlogY2_lo : Real.log (P j) - 1 ≤ Real.log Y₂ := by
    rw [hlogY2]
    have h1 : Hj * Real.log (P j) - 1 < (v : ℝ) := by
      have hfl := Nat.lt_floor_add_one (Hj * Real.log (P j))
      have hv1 : (⌊Hj * Real.log (P j)⌋₊ : ℝ) ≤ (v : ℝ) :=
        Nat.cast_le.mpr (Finset.mem_Icc.mp hv).1
      linarith only [hfl, hv1]
    rw [le_div_iff₀ (by linarith only [hHj_ge2])]
    nlinarith only [h1, hHj_ge2]
  have hlogY2_hi : Real.log Y₂ ≤ Real.log (Q j) := by
    rw [hlogY2, div_le_iff₀ (by linarith only [hHj_ge2])]
    have h1 : (v : ℝ) ≤ Hj * Real.log (Q j) :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hv).2).trans (Nat.floor_le (by positivity))
    linarith only [h1]
  have hY1_ge2 : 2 ≤ Y₁ := by
    have hle : Real.log 2 ≤ Real.log Y₁ := by
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
      linarith only [hlog2, hlogY1_pos]
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (Real.log Y₁) := Real.exp_le_exp.mpr hle
      _ = Y₁ := Real.exp_log (Real.exp_pos _)
  have hY1_le_Y2 : Y₁ ≤ Y₂ := by
    have hlog_le : Real.log Y₁ ≤ Real.log Y₂ := by
      have h1 : 8 * Real.log (Q (j - 1)) ≤ Real.log (P j) := by
        have hη_le : η / (j : ℝ) ^ 2 ≤ 1 := by
          rw [div_le_one (sq_pos_of_pos hj_pos)]; nlinarith only [hη6, hj_ge2]
        have hlogj_nn : 0 ≤ Real.log (j : ℝ) := Real.log_nonneg (by linarith only [hj_ge2])
        nlinarith only [hA2, hη_le, hlogj_nn, hlogPj_ge_432]
      linarith only [hlogY1_hi, hlogY2_lo, h1, hlogQj1_gt]
    calc Y₁ = Real.exp (Real.log Y₁) := (Real.exp_log (Real.exp_pos _)).symm
      _ ≤ Real.exp (Real.log Y₂) := Real.exp_le_exp.mpr hlog_le
      _ = Y₂ := Real.exp_log (Real.exp_pos _)
  have hM_app := hM Y₁ Y₂ X T a_v (c_w w) hY1_ge2 hY1_le_Y2 hX_ge1 hT1 hav_bd (hcw_bd w)
  have hTX_factor : T / X + (2 : ℝ) ^ ℓ * Y₁ ≤
      2 * (T / (X / Q 1) + 1) * ((2 : ℝ) ^ ℓ * Y₁) := by
    have h2Y_ge1 : 1 ≤ (2 : ℝ) ^ ℓ * Y₁ := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ℓ := one_le_pow₀ (by norm_num)
      nlinarith only [h1, hY1_ge2]
    have hTX_le : T / X ≤ T / (X / Q 1) := by
      rw [div_div_eq_mul_div, div_le_div_iff₀ hX_pos hX_pos]
      exact mul_le_mul_of_nonneg_right (by nlinarith only [hT1, hQ1_gt10]) hX_pos.le
    have hTQ_nn : 0 ≤ T / (X / Q 1) := by positivity
    nlinarith only [h2Y_ge1, hTX_le, hTQ_nn]
  have hℓ_lt : (ℓ : ℝ) < Real.log Y₂ / Real.log Y₁ + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (by linarith only [hlogY2_lo, hlogPj_ge_432]) hlogY1_gt0.le)
  have hℓ_le_P : (ℓ : ℝ) ≤ Real.log Y₂ / (Real.log (P (j - 1)) - 1) + 1 := by
    have hdiv := div_le_div_of_nonneg_left (by linarith only [hlogY2_lo, hlogPj_ge_432] : 0 ≤ Real.log Y₂)
      (by linarith only [hlogPj1_gt] : 0 < Real.log (P (j - 1)) - 1) hlogY1_lo
    linarith only [hℓ_lt, hdiv]
  have hlogℓ1_le : Real.log ((ℓ : ℝ) + 1) ≤ Real.log (Real.log (Q j)) := by
    have hℓ1_le : (ℓ : ℝ) + 1 ≤ Real.log (Q j) := by
      have hdiv : Real.log Y₂ / (Real.log (P (j - 1)) - 1) ≤ Real.log (Q j) / (5 / 4) :=
        div_le_div₀ (by linarith only [hlogQj_gt_432]) hlogY2_hi (by norm_num) (by linarith only [hlogPj1_gt])
      linarith only [hℓ_le_P, hdiv, hlogQj_gt_432]
    exact Real.log_le_log (by positivity) hℓ1_le
  have hfac_exp : (2 : ℝ) ^ ℓ * Y₁ * (Nat.factorial (ℓ + 1) : ℝ) ^ 2 ≤
      Real.exp (2 * ((ℓ : ℝ) + 1) * Real.log ((ℓ : ℝ) + 1) + (ℓ : ℝ) * Real.log 2 + Real.log Y₁) := by
    have hfac1 : (Nat.factorial (ℓ + 1) : ℝ) ≤ ((ℓ : ℝ) + 1) ^ (ℓ + 1) := by
      exact_mod_cast Nat.factorial_le_pow (ℓ + 1)
    have hfac2 : (Nat.factorial (ℓ + 1) : ℝ) ^ 2 ≤ Real.exp (2 * ((ℓ : ℝ) + 1) * Real.log ((ℓ : ℝ) + 1)) := by
      have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hfac1 2
      have hexp : (((ℓ : ℝ) + 1) ^ (ℓ + 1)) ^ 2 =
          Real.exp (2 * ((ℓ : ℝ) + 1) * Real.log ((ℓ : ℝ) + 1)) := by
        rw [← pow_mul, ← Real.exp_log (pow_pos (by positivity : (0 : ℝ) < (ℓ : ℝ) + 1) _), Real.log_pow]
        push_cast; ring_nf
      rwa [hexp] at hsq
    have h2pow : (2 : ℝ) ^ ℓ = Real.exp ((ℓ : ℝ) * Real.log 2) := by
      rw [← Real.exp_log (pow_pos (show (0 : ℝ) < 2 by norm_num) ℓ), Real.log_pow]
    have hY1_eq : Y₁ = Real.exp (Real.log Y₁) := (Real.exp_log (Real.exp_pos _)).symm
    calc (2 : ℝ) ^ ℓ * Y₁ * (Nat.factorial (ℓ + 1) : ℝ) ^ 2
        ≤ (2 : ℝ) ^ ℓ * Y₁ * Real.exp (2 * ((ℓ : ℝ) + 1) * Real.log ((ℓ : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hfac2 (by positivity)
      _ = Real.exp ((ℓ : ℝ) * Real.log 2) * Real.exp (Real.log Y₁) *
            Real.exp (2 * ((ℓ : ℝ) + 1) * Real.log ((ℓ : ℝ) + 1)) := by
          rw [h2pow, ← hY1_eq]
      _ = Real.exp (2 * ((ℓ : ℝ) + 1) * Real.log ((ℓ : ℝ) + 1) + (ℓ : ℝ) * Real.log 2 + Real.log Y₁) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hexp_bound :
      -(2 * mrAlpha η j * ((v : ℝ) / Hj)) +
      2 * (ℓ : ℝ) * mrAlpha η (j - 1) * ((w : ℝ) / Hj1) +
      (2 * ((ℓ : ℝ) + 1) * Real.log ((ℓ : ℝ) + 1) + (ℓ : ℝ) * Real.log 2 + Real.log Y₁) ≤
      -(9 / 20) * (η / (j : ℝ) ^ 2) * Real.log (P j) +
        (13 / 8) * Real.log (Q (j - 1)) + 1 := by
    rw [← hlogY2, ← hlogY1]
    have hα1_pos : 0 < mrAlpha η (j - 1) := by
      unfold mrAlpha
      have h1 : (1 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := by exact_mod_cast hj1_ge1
      have h2 : (1 : ℝ) / (2 * ((j - 1 : ℕ) : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [h1]
      nlinarith only [hη0, hη6, h2]
    have hα1_lt : mrAlpha η (j - 1) < 1 / 4 := by
      unfold mrAlpha
      have hpos : 0 < (1 : ℝ) / (2 * ((j - 1 : ℕ) : ℝ)) := by positivity
      nlinarith only [hη0, hpos]
    have hα_diff : 2 * (mrAlpha η (j - 1) - mrAlpha η j) ≤ -(η / (j : ℝ) ^ 2) := by
      unfold mrAlpha
      have hj1_pos : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < j - 1 by omega)
      have hdiff : 2 * ((1 / 4 - η * (1 + 1 / (2 * ((j - 1 : ℕ) : ℝ)))) -
          (1 / 4 - η * (1 + 1 / (2 * (j : ℝ))))) =
          -(η / ((j : ℝ) * ((j - 1 : ℕ) : ℝ))) := by
        rw [hj1_cast]; field_simp [hj_pos.ne', show (j : ℝ) - 1 ≠ 0 by linarith only [hj_ge2]]; ring
      rw [hdiff, neg_le_neg_iff]
      apply div_le_div_of_nonneg_left hη0.le (mul_pos hj_pos hj1_pos)
      rw [hj1_cast]; nlinarith only [hj_ge2]
    have hterm_α : -(2 * mrAlpha η j * Real.log Y₂) + 2 * (ℓ : ℝ) * mrAlpha η (j - 1) * Real.log Y₁ ≤
        -(η / (j : ℝ) ^ 2) * Real.log Y₂ + (1 / 2) * Real.log (Q (j - 1)) := by
      have h1 : (ℓ : ℝ) * Real.log Y₁ ≤ Real.log Y₂ + Real.log Y₁ := by
        have := mul_le_mul_of_nonneg_right hℓ_lt.le hlogY1_gt0.le
        rwa [add_mul, div_mul_cancel₀ _ hlogY1_gt0.ne', one_mul] at this
      have h2 : 2 * (ℓ : ℝ) * mrAlpha η (j - 1) * Real.log Y₁ ≤
          2 * mrAlpha η (j - 1) * Real.log Y₂ + 2 * mrAlpha η (j - 1) * Real.log Y₁ := by
        have := mul_le_mul_of_nonneg_left h1 (by linarith only [hα1_pos] : 0 ≤ 2 * mrAlpha η (j - 1))
        linarith only [this]
      have h3 : 2 * (mrAlpha η (j - 1) - mrAlpha η j) * Real.log Y₂ ≤ -(η / (j : ℝ) ^ 2) * Real.log Y₂ :=
        mul_le_mul_of_nonneg_right hα_diff (by linarith only [hlogY2_lo, hlogPj_ge_432])
      have h4 : 2 * mrAlpha η (j - 1) * Real.log Y₁ ≤ (1 / 2) * Real.log (Q (j - 1)) := by
        nlinarith only [hα1_lt, hlogY1_gt0, hlogY1_hi]
      linarith only [h2, h3, h4]
    have hterm_fac : 2 * ((ℓ : ℝ) + 1) * Real.log ((ℓ : ℝ) + 1) + (ℓ : ℝ) * Real.log 2 ≤
        (11 / 20) * (η / (j : ℝ) ^ 2) * Real.log Y₂ + (1 / 8) * Real.log (Q (j - 1)) := by
      have hlog2_le : Real.log 2 ≤ (1 / 5) * Real.log (Real.log (Q j)) := by
        have : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
        linarith only [this, hloglogQj_gt5]
      have h1 : 2 * ((ℓ : ℝ) + 1) * Real.log ((ℓ : ℝ) + 1) + (ℓ : ℝ) * Real.log 2 ≤
          ((11 / 5) * (ℓ : ℝ) + 2) * Real.log (Real.log (Q j)) := by
        have ha := mul_le_mul_of_nonneg_left hlogℓ1_le (by positivity : (0 : ℝ) ≤ 2 * ((ℓ : ℝ) + 1))
        have hb := mul_le_mul_of_nonneg_left hlog2_le (Nat.cast_nonneg (α := ℝ) ℓ)
        linarith only [ha, hb]
      have h2 : ((11 / 5) * (ℓ : ℝ) + 2) * Real.log (Real.log (Q j)) ≤
          (11 / 5) * (Real.log (Real.log (Q j)) / (Real.log (P (j - 1)) - 1)) * Real.log Y₂ +
            (21 / 5) * Real.log (Real.log (Q j)) := by
        have hmul := mul_le_mul_of_nonneg_right hℓ_le_P (by linarith only [hloglogQj_gt5] : 0 ≤ Real.log (Real.log (Q j)))
        have heq : (Real.log Y₂ / (Real.log (P (j - 1)) - 1) + 1) * Real.log (Real.log (Q j)) =
            (Real.log (Real.log (Q j)) / (Real.log (P (j - 1)) - 1)) * Real.log Y₂ +
              Real.log (Real.log (Q j)) := by ring
        linarith only [hmul, heq]
      have h3 : (11 / 5) * (Real.log (Real.log (Q j)) / (Real.log (P (j - 1)) - 1)) * Real.log Y₂ ≤
          (11 / 20) * (η / (j : ℝ) ^ 2) * Real.log Y₂ := by
        have h3a := mul_le_mul_of_nonneg_right hA1 (by linarith only [hlogY2_lo, hlogPj_ge_432] : 0 ≤ Real.log Y₂)
        calc (11 / 5) * (Real.log (Real.log (Q j)) / (Real.log (P (j - 1)) - 1)) * Real.log Y₂
            = (11 / 5) * (Real.log (Real.log (Q j)) / (Real.log (P (j - 1)) - 1) * Real.log Y₂) := by ring
          _ ≤ (11 / 5) * (η / (4 * (j : ℝ) ^ 2) * Real.log Y₂) :=
              mul_le_mul_of_nonneg_left h3a (by norm_num)
          _ = (11 / 20) * (η / (j : ℝ) ^ 2) * Real.log Y₂ := by ring
      have h4 : (21 / 5) * Real.log (Real.log (Q j)) ≤ (1 / 8) * Real.log (Q (j - 1)) := by
        have hA1' : Real.log (Real.log (Q j)) ≤ (η / (4 * (j : ℝ) ^ 2)) * (Real.log (P (j - 1)) - 1) :=
          (div_le_iff₀ (by linarith only [hlogPj1_gt] : 0 < Real.log (P (j - 1)) - 1)).mp hA1
        have hcoeff : (21 / 5) * (η / (4 * (j : ℝ) ^ 2)) ≤ 1 / 8 := by
          have hle : η / (4 * (j : ℝ) ^ 2) ≤ 1 / 96 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hη6, hj_ge2]
          linarith only [hle]
        have hPQ_log : Real.log (P (j - 1)) - 1 ≤ Real.log (Q (j - 1)) := by
          linarith [Real.log_le_log (by linarith only [hPj1_gt10]) hPj1_lt_Qj1.le]
        calc (21 / 5) * Real.log (Real.log (Q j))
            ≤ (21 / 5) * ((η / (4 * (j : ℝ) ^ 2)) * (Real.log (P (j - 1)) - 1)) :=
              mul_le_mul_of_nonneg_left hA1' (by norm_num)
          _ = ((21 / 5) * (η / (4 * (j : ℝ) ^ 2))) * (Real.log (P (j - 1)) - 1) := by ring
          _ ≤ (1 / 8) * (Real.log (P (j - 1)) - 1) :=
              mul_le_mul_of_nonneg_right hcoeff (by linarith only [hlogPj1_gt])
          _ ≤ (1 / 8) * Real.log (Q (j - 1)) :=
              mul_le_mul_of_nonneg_left hPQ_log (by norm_num)
      linarith only [h1, h2, h3, h4]
    have hY2_step : -(9 / 20) * (η / (j : ℝ) ^ 2) * Real.log Y₂ ≤
        -(9 / 20) * (η / (j : ℝ) ^ 2) * Real.log (P j) + 1 := by
      have hcoeff_nn : 0 ≤ (9 / 20) * (η / (j : ℝ) ^ 2) := by positivity
      have hcoeff_le1 : (9 / 20) * (η / (j : ℝ) ^ 2) ≤ 1 := by
        have hle : η / (j : ℝ) ^ 2 ≤ 1 := by
          rw [div_le_one (sq_pos_of_pos hj_pos)]; nlinarith only [hη6, hj_ge2]
        linarith only [hle]
      nlinarith only [hcoeff_nn, hcoeff_le1, hlogY2_lo]
    linarith only [hterm_α, hterm_fac, hY2_step, hlogY1_hi]
  calc Real.exp (-(2 * mrAlpha η j * ((v : ℝ) / Hj))) *
        (Real.exp (2 * (ℓ : ℝ) * mrAlpha η (j - 1) * ((w : ℝ) / Hj1)) *
          ∫ t in (-T)..T, _)
      ≤ Real.exp (-(2 * mrAlpha η j * ((v : ℝ) / Hj))) *
        (Real.exp (2 * (ℓ : ℝ) * mrAlpha η (j - 1) * ((w : ℝ) / Hj1)) *
          (C_M * (T / X + (2 : ℝ) ^ ℓ * Y₁) * (Nat.factorial (ℓ + 1) : ℝ) ^ 2)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hM_app (Real.exp_pos _).le) (Real.exp_pos _).le
    _ ≤ Real.exp (-(2 * mrAlpha η j * ((v : ℝ) / Hj))) *
        (Real.exp (2 * (ℓ : ℝ) * mrAlpha η (j - 1) * ((w : ℝ) / Hj1)) *
          (C_M * (2 * (T / (X / Q 1) + 1) * ((2 : ℝ) ^ ℓ * Y₁)) *
            (Nat.factorial (ℓ + 1) : ℝ) ^ 2)) := by
        gcongr
    _ = 2 * C_M * (T / (X / Q 1) + 1) *
        (Real.exp (-(2 * mrAlpha η j * ((v : ℝ) / Hj))) *
         Real.exp (2 * (ℓ : ℝ) * mrAlpha η (j - 1) * ((w : ℝ) / Hj1)) *
         ((2 : ℝ) ^ ℓ * Y₁ * (Nat.factorial (ℓ + 1) : ℝ) ^ 2)) := by ring
    _ ≤ 2 * C_M * (T / (X / Q 1) + 1) *
        (Real.exp (-(2 * mrAlpha η j * ((v : ℝ) / Hj))) *
         Real.exp (2 * (ℓ : ℝ) * mrAlpha η (j - 1) * ((w : ℝ) / Hj1)) *
         Real.exp (2 * ((ℓ : ℝ) + 1) * Real.log ((ℓ : ℝ) + 1) + (ℓ : ℝ) * Real.log 2 + Real.log Y₁)) := by
        gcongr
    _ = 2 * C_M * (T / (X / Q 1) + 1) *
        Real.exp (-(2 * mrAlpha η j * ((v : ℝ) / Hj)) +
          2 * (ℓ : ℝ) * mrAlpha η (j - 1) * ((w : ℝ) / Hj1) +
          (2 * ((ℓ : ℝ) + 1) * Real.log ((ℓ : ℝ) + 1) + (ℓ : ℝ) * Real.log 2 + Real.log Y₁)) := by
        rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ 2 * C_M * (T / (X / Q 1) + 1) *
        Real.exp (-(9 / 20) * (η / (j : ℝ) ^ 2) * Real.log (P j) +
          (13 / 8) * Real.log (Q (j - 1)) + 1) := by
        gcongr

private lemma higher_level_final_exp
    {η X₀ : ℝ} {P Q : ℕ → ℝ} {J j : ℕ}
    (hVal : ValidIntervals η X₀ P Q J)
    (hQ_mono : ∀ a b : ℕ, 1 ≤ a → a ≤ b → Q a ≤ Q b)
    (hη6 : η < 1 / 6)
    (hj2 : 2 ≤ j) (hj_pos : (0 : ℝ) < (j : ℝ))
    (hj1_cast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1)
    (hQ1_gt10 : 10 < Q 1) (hQ1_le_Qj1 : Q 1 ≤ Q (j - 1))
    (hPj1_gt10 : 10 < P (j - 1)) (hPj1_lt_Qj1 : P (j - 1) < Q (j - 1))
    (hlogQ1_gt : (9 : ℝ) / 4 < Real.log (Q 1)) :
    Real.exp (-(149 / 120) * Real.log (Q (j - 1)) - (6 / 5) * Real.log (j : ℝ) + 1) ≤
      12 * ((1 / (j : ℝ) ^ 2) * (1 / Q 1)) := by
  have hexp1_le : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hlogQ1_le : Real.log (Q 1) ≤ Real.log (Q (j - 1)) :=
    Real.log_le_log (by linarith only [hQ1_gt10]) hQ1_le_Qj1
  by_cases hj_eq2 : j = 2
  · subst hj_eq2
    have hlog2_nn : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
    have h1 : -(149 / 120) * Real.log (Q 1) - (6 / 5) * Real.log (2 : ℝ) ≤ -Real.log (Q 1) := by
      linarith only [hlogQ1_gt, hlog2_nn]
    have h2 : Real.exp (-(149 / 120) * Real.log (Q (2 - 1)) - (6 / 5) * Real.log (2 : ℝ) + 1) ≤
        Real.exp (-Real.log (Q 1)) * Real.exp 1 := by
      rw [Real.exp_add]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by simpa using h1)) (Real.exp_pos 1).le
    rw [Real.exp_neg, Real.exp_log (by linarith only [hQ1_gt10] : 0 < Q 1), ← one_div] at h2
    have h4 : (1 / Q 1) * Real.exp 1 ≤ 12 * ((1 / (2 : ℝ) ^ 2) * (1 / Q 1)) := by
      have : 12 * ((1 / (2 : ℝ) ^ 2) * (1 / Q 1)) = 3 * (1 / Q 1) := by ring
      rw [this]; nlinarith only [hexp1_le, show 0 ≤ 1 / Q 1 by positivity]
    simpa using h2.trans h4
  · have hj3 : 3 ≤ j := by omega
    have hA2_prev := hVal.A2 (j - 1) (by omega)
    have hlogQj1_ge : 10 * Real.log (j : ℝ) ≤ Real.log (Q (j - 1)) := by
      have hj_le_sq : (j : ℝ) ≤ ((j - 1 : ℕ) : ℝ) ^ 2 := by
        rw [hj1_cast]
        have : (3 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj3
        nlinarith only [this]
      have hlog_cmp : Real.log (j : ℝ) ≤ 2 * Real.log ((j - 1 : ℕ) : ℝ) := by
        have := Real.log_le_log hj_pos hj_le_sq
        rw [Real.log_pow] at this; push_cast at this; exact this
      have hη_le : η / ((j - 1 : ℕ) : ℝ) ^ 2 ≤ 1 / 24 := by
        have : (2 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ j - 1 by omega)
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hη6, this]
      have hlogPj1_ge : 10 * Real.log (j : ℝ) ≤ Real.log (P (j - 1)) := by
        have hlogQ_nn : 0 ≤ Real.log (Q (j - 1 - 1)) := by
          have hQprev : 10 < Q (j - 1 - 1) :=
            lt_of_lt_of_le hQ1_gt10 (hQ_mono 1 (j - 1 - 1) le_rfl (by omega))
          exact Real.log_nonneg (by linarith only [hQprev])
        have hlogPj1_nn : 0 ≤ Real.log (P (j - 1)) := Real.log_nonneg (by linarith only [hPj1_gt10])
        have h1 : 8 * Real.log (j : ℝ) ≤ (1 / 24) * Real.log (P (j - 1)) := by
          have hmul := mul_le_mul_of_nonneg_right hη_le hlogPj1_nn
          linarith only [hA2_prev, hlog_cmp, hlogQ_nn, hmul]
        linarith only [h1, hlogPj1_nn]
      exact hlogPj1_ge.trans (Real.log_le_log (by linarith only [hPj1_gt10]) hPj1_lt_Qj1.le)
    have hlogj_nn : 0 ≤ Real.log (j : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ j by omega))
    have h1 : -(149 / 120) * Real.log (Q (j - 1)) - (6 / 5) * Real.log (j : ℝ) ≤
        -(2 * Real.log (j : ℝ)) + -Real.log (Q 1) := by
      linarith only [hlogQ1_le, hlogQj1_ge, hlogj_nn]
    have h2 : Real.exp (-(149 / 120) * Real.log (Q (j - 1)) - (6 / 5) * Real.log (j : ℝ) + 1) ≤
        Real.exp (-(2 * Real.log (j : ℝ)) + -Real.log (Q 1)) * Real.exp 1 := by
      rw [Real.exp_add]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h1) (Real.exp_pos 1).le
    have h3 : Real.exp (-(2 * Real.log (j : ℝ)) + -Real.log (Q 1)) =
        (1 / (j : ℝ) ^ 2) * (1 / Q 1) := by
      rw [Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log (by linarith only [hQ1_gt10] : 0 < Q 1),
          show 2 * Real.log (j : ℝ) = Real.log ((j : ℝ) ^ 2) from by rw [Real.log_pow]; push_cast; rfl,
          Real.exp_log (sq_pos_of_pos hj_pos), one_div, one_div]
    rw [h3] at h2
    have h4 : ((1 / (j : ℝ) ^ 2) * (1 / Q 1)) * Real.exp 1 ≤
        12 * ((1 / (j : ℝ) ^ 2) * (1 / Q 1)) := by
      nlinarith only [hexp1_le, show 0 ≤ (1 / (j : ℝ) ^ 2) * (1 / Q 1) by positivity]
    exact h2.trans h4

/-! ### Single-level bound for `2 ≤ j ≤ J` when `2 < H₁` -/

private lemma higher_level_j_bound
    {C_R C_M : ℝ} (hCR_pos : 0 < C_R) (hCM_pos : 0 < C_M)
    (hR : ∀ (H P Q X T : ℝ) (a b c : ℕ → ℂ),
        1 ≤ H → 2 ≤ P → P ≤ Q → 4 * Q ≤ X → 1 ≤ T → 1 ≤ X →
        (∀ n, ‖a n‖ ≤ 1) → (∀ n, ‖b n‖ ≤ 1) → (∀ n, ‖c n‖ ≤ 1) →
        (∀ (m p : ℕ), p.Prime → P ≤ (p : ℝ) → (p : ℝ) ≤ Q → ¬ p ∣ m →
          a (m * p) = b m * c p) →
        (∫ t in (-T)..T,
            ‖(∑ n ∈ Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊,
                a n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)) -
              ∑ v ∈ mrI H P Q,
                mrQPoly c P Q (v : ℝ) H ((1 : ℂ) + (t : ℂ) * Complex.I) *
                  mrRPoly b P Q (v : ℝ) H X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) ≤
          C_R * ((T + X) / X) * (mrNoIntervalPrimeSum a P Q X + 1 / H + 1 / P + Q / X))
    (hM : ∀ (Y₁ Y₂ X T : ℝ) (a c : ℕ → ℂ),
        2 ≤ Y₁ → Y₁ ≤ Y₂ → 1 ≤ X → 1 ≤ T →
        (∀ n, ‖a n‖ ≤ 1) → (∀ n, ‖c n‖ ≤ 1) →
        (∫ t in (-T)..T,
            ‖(mrPrimeDyadicPoly c Y₁ t) ^ (mrMomentL Y₁ Y₂) *
                mrDenseDyadicPoly a X Y₂ t‖ ^ 2) ≤
          C_M * (T / X + (2 : ℝ) ^ (mrMomentL Y₁ Y₂) * Y₁) *
            (Nat.factorial (mrMomentL Y₁ Y₂ + 1) : ℝ) ^ 2)
    {η X₀ X T : ℝ} {P Q : ℕ → ℝ} {J : ℕ} {f : ℕ → ℂ} {t₁ : ℝ}
    (hVal : ValidIntervals η X₀ P Q J)
    (hSqrtX : Real.sqrt X ≤ X₀) (hX₀X : X₀ ≤ X) (hXmin : Real.exp 10000 ≤ X)
    (hT1 : 1 ≤ T) (hTX : T ≤ X / 2)
    (hfMult : IsCompletelyMultiplicative f)
    (hfBound : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1)
    (hH1_gt : 2 < mrH (P 1) (Q 1) η 1)
    {j : ℕ} (hj : j ∈ Finset.Icc 2 J) :
    (∫ t in (-T)..T,
        if t ∈ mrTjSet f P Q η j ∧ t ∈ highFreqT1 f t₁ X then
          ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2
        else 0) ≤
      (4 * C_R) * (T / (X / Q 1) + 1) *
        ((1 / (j : ℝ) ^ 2) * (Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η)) +
          (1 / (j : ℝ) ^ 2) * (1 / P 1) + Q J / X) +
      (3000 * C_M) * (T / (X / Q 1) + 1) * ((1 / (j : ℝ) ^ 2) * (1 / Q 1)) := by
  have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
  have hjJ : j ≤ J := (Finset.mem_Icc.mp hj).2
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  have hj_ge2 : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
  have hj1_ge1 : 1 ≤ j - 1 := by omega
  have hj1_cast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hη0 : 0 < η := hVal.eta_pos
  have hη6 : η < 1 / 6 := hVal.eta_lt
  obtain ⟨hP_mono, hQ_mono, hQP⟩ := validIntervals_mono hVal
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos 10000) hXmin
  have hlogX_ge : 10000 ≤ Real.log X := by
    rw [← Real.log_exp 10000]; exact Real.log_le_log (Real.exp_pos _) hXmin
  have hX₀_pos : 0 < X₀ := lt_of_lt_of_le (Real.sqrt_pos.mpr hX_pos) hSqrtX
  have hlogX₀_le : Real.log X₀ ≤ Real.log X := Real.log_le_log hX₀_pos hX₀X
  have hP1_gt10 : 10 < P 1 := hVal.P_one_gt
  have hP1_lt_Q1 : P 1 < Q 1 := hVal.P_lt_Q 1 le_rfl
  have hQ1_gt10 : 10 < Q 1 := lt_trans hP1_gt10 hP1_lt_Q1
  have hPj_gt10 : 10 < P j := lt_of_lt_of_le hP1_gt10 (hP_mono 1 j le_rfl (by omega))
  have hPj_lt_Qj : P j < Q j := hVal.P_lt_Q j (by omega)
  have hQj_le_QJ : Q j ≤ Q J := hQ_mono j J (by omega) hjJ
  have hPj1_gt10 : 10 < P (j - 1) := lt_of_lt_of_le hP1_gt10 (hP_mono 1 (j - 1) le_rfl hj1_ge1)
  have hPj1_lt_Qj1 : P (j - 1) < Q (j - 1) := hVal.P_lt_Q (j - 1) hj1_ge1
  have hQ1_le_Qj1 : Q 1 ≤ Q (j - 1) := hQ_mono 1 (j - 1) le_rfl hj1_ge1
  have hQj1_gt10 : 10 < Q (j - 1) := lt_of_lt_of_le hQ1_gt10 hQ1_le_Qj1
  have hlogP1_gt : (9 : ℝ) / 4 < Real.log (P 1) :=
    lt_trans log_ten_gt (Real.log_lt_log (by norm_num) hP1_gt10)
  have hlogQ1_gt : (9 : ℝ) / 4 < Real.log (Q 1) :=
    lt_trans log_ten_gt (Real.log_lt_log (by norm_num) hQ1_gt10)
  have hlogPj1_gt : (9 : ℝ) / 4 < Real.log (P (j - 1)) :=
    lt_trans log_ten_gt (Real.log_lt_log (by norm_num) hPj1_gt10)
  have hlogQj1_gt : (9 : ℝ) / 4 < Real.log (Q (j - 1)) :=
    lt_trans log_ten_gt (Real.log_lt_log (by norm_num) hQj1_gt10)
  have h4QJ_le_X : 4 * Q J ≤ X := by
    have hQJ_exp : Q J ≤ Real.exp (Real.sqrt (Real.log X)) :=
      hVal.Q_J_le.trans (Real.exp_le_exp.mpr (Real.sqrt_le_sqrt hlogX₀_le))
    have hsqrt_le : Real.sqrt (Real.log X) ≤ Real.log X / 100 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by positivity, by nlinarith⟩
    have h4_le : 4 ≤ Real.exp (Real.log X / 2) := by
      have h1 : (4 : ℝ) ≤ Real.log X / 2 + 1 := by linarith
      exact h1.trans (Real.add_one_le_exp _)
    have hprod : 4 * Real.exp (Real.sqrt (Real.log X)) ≤
        Real.exp (Real.log X / 2) * Real.exp (Real.log X / 100) :=
      mul_le_mul h4_le (Real.exp_le_exp.mpr hsqrt_le) (Real.exp_pos _).le (Real.exp_pos _).le
    rw [← Real.exp_add] at hprod
    have hsum_le : Real.log X / 2 + Real.log X / 100 ≤ Real.log X := by linarith
    calc 4 * Q J ≤ 4 * Real.exp (Real.sqrt (Real.log X)) := by linarith
      _ ≤ Real.exp (Real.log X / 2 + Real.log X / 100) := hprod
      _ ≤ Real.exp (Real.log X) := Real.exp_le_exp.mpr hsum_le
      _ = X := Real.exp_log hX_pos
  have h4Qj_le_X : 4 * Q j ≤ X := by linarith
  -- Set up H_1, H_j, H_{j-1}
  set H₁ : ℝ := mrH (P 1) (Q 1) η 1
  set Hj : ℝ := mrH (P 1) (Q 1) η j
  set Hj1 : ℝ := mrH (P 1) (Q 1) η (j - 1)
  have hHj_eq : Hj = (j : ℝ) ^ 2 * H₁ := by
    simp only [Hj, H₁, mrH, Nat.cast_one, one_pow, one_mul]; ring
  have hHj1_eq : Hj1 = ((j - 1 : ℕ) : ℝ) ^ 2 * H₁ := by
    simp only [Hj1, H₁, mrH, Nat.cast_one, one_pow, one_mul]; ring
  have hHj_ge2 : 2 ≤ Hj := by
    have : (4 : ℝ) ≤ (j : ℝ) ^ 2 := by nlinarith
    rw [hHj_eq]; nlinarith
  have hHj1_ge2 : 2 ≤ Hj1 := by
    have : (1 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := by exact_mod_cast hj1_ge1
      nlinarith
    rw [hHj1_eq]; nlinarith
  have hH1_le_Q1 : H₁ ≤ Q (j - 1) ^ ((1 : ℝ) / 6) := by
    have h1 : 1 ≤ Real.log (Q 1) ^ ((1 : ℝ) / 3) :=
      Real.one_le_rpow (by linarith) (by positivity)
    have h2 : H₁ ≤ (P 1) ^ ((1 : ℝ) / 6 - η) := by
      simp only [H₁, mrH, Nat.cast_one, one_pow, one_mul]
      exact div_le_self (Real.rpow_nonneg (by linarith) _) h1
    have h3 : (P 1) ^ ((1 : ℝ) / 6 - η) ≤ (P 1) ^ ((1 : ℝ) / 6) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h4 : (P 1) ^ ((1 : ℝ) / 6) ≤ Q (j - 1) ^ ((1 : ℝ) / 6) :=
      Real.rpow_le_rpow (by linarith) (le_trans hP1_lt_Q1.le hQ1_le_Qj1) (by positivity)
    linarith
  -- Consequences of A1 and A2 at level j
  have hA1 := hVal.A1 j hj2
  have hA2 := hVal.A2 j hj2
  have hlogPj_ge_432 : 432 ≤ Real.log (P j) := by
    have h1 : (η / (j : ℝ) ^ 2) ≤ 1 / 24 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hj_pos) (by norm_num)]
      nlinarith
    have h2 : 18 ≤ 8 * Real.log (Q (j - 1)) + 16 * Real.log (j : ℝ) := by
      have : 0 ≤ Real.log (j : ℝ) := Real.log_nonneg (by linarith)
      linarith
    have h3 : 18 ≤ (1 / 24) * Real.log (P j) := by
      have hlogPj_nn : 0 ≤ Real.log (P j) := Real.log_nonneg (by linarith)
      have := mul_le_mul_of_nonneg_right h1 hlogPj_nn
      linarith
    linarith
  have hlogQj_gt_432 : 432 < Real.log (Q j) :=
    lt_of_le_of_lt hlogPj_ge_432 (Real.log_lt_log (by linarith) hPj_lt_Qj)
  have hloglogQj_gt5 : 5 < Real.log (Real.log (Q j)) := by
    have hexp5 : Real.exp 5 < 432 := by
      have h1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
      have h5 : Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h5]
      calc (Real.exp 1) ^ 5 < (2.72 : ℝ) ^ 5 := by gcongr
        _ < 432 := by norm_num
    rw [← Real.log_exp 5]
    exact Real.log_lt_log (Real.exp_pos 5) (lt_trans hexp5 hlogQj_gt_432)
  -- Define a, b_j, c for Ramaré decomposition at level j
  let a : ℕ → ℂ := fun n => if 1 ≤ n ∧ HasTypicalFactors P Q J n then f n else 0
  let bj : ℕ → ℂ := fun n => if 1 ≤ n ∧ HasTypicalFactorsExcept P Q J j n then f n else 0
  let c : ℕ → ℂ := fun n => if 1 ≤ n then f n else 0
  have ha_bd : ∀ n, ‖a n‖ ≤ 1 := by
    intro n; simp only [a]; split_ifs with h
    · exact hfBound n h.1
    · simp
  have hbj_bd : ∀ n, ‖bj n‖ ≤ 1 := by
    intro n; simp only [bj]; split_ifs with h
    · exact hfBound n h.1
    · simp
  have hc_bd : ∀ n, ‖c n‖ ≤ 1 := by
    intro n; simp only [c]; split_ifs with h
    · exact hfBound n h
    · simp
  have hfac : ∀ (m p : ℕ), p.Prime → P j ≤ (p : ℝ) → (p : ℝ) ≤ Q j → ¬ p ∣ m →
      a (m * p) = bj m * c p := by
    intro m p hp hpP hpQ _hnd
    by_cases hm0 : m = 0
    · subst hm0; simp [a, bj]
    · have hm1 : 1 ≤ m := by omega
      have hp1 : 1 ≤ p := hp.one_le
      have hmp1 : 1 ≤ m * p := Nat.mul_pos hm1 hp1
      have hiff : HasTypicalFactors P Q J (m * p) ↔ HasTypicalFactorsExcept P Q J j m := by
        constructor
        · intro htyp i hi hij
          obtain ⟨q, hq, hqmp, hqP, hqQ⟩ := htyp i hi
          have hqp : q ≠ p := by
            intro hEq; subst hEq
            rcases lt_or_gt_of_ne hij with hlt | hgt
            · have := hQP i j (Finset.mem_Icc.mp hi).1 hlt; linarith
            · have := hQP j i (by omega) hgt; linarith
          rcases hq.dvd_mul.mp hqmp with hqm | hqp_dvd
          · exact ⟨q, hq, hqm, hqP, hqQ⟩
          · exact absurd ((Nat.dvd_prime hp).mp hqp_dvd |>.resolve_left hq.ne_one) hqp
        · intro hex i hi
          by_cases hij : i = j
          · subst hij; exact ⟨p, hp, dvd_mul_left p m, hpP, hpQ⟩
          · obtain ⟨q, hq, hqm, hqP, hqQ⟩ := hex i hi hij
            exact ⟨q, hq, dvd_mul_of_dvd_left hqm p, hqP, hqQ⟩
      simp only [a, bj, c, hmp1, hm1, hp1, true_and, if_pos trivial]
      by_cases hcond : HasTypicalFactorsExcept P Q J j m
      · rw [if_pos (hiff.mpr hcond), if_pos hcond]
        exact hfMult.2 m p hm1 hp1
      · rw [if_neg (fun h => hcond (hiff.mp h)), if_neg hcond, zero_mul]
  -- Match dirPolyTypical with ∑ a n / n^{1+it}, and mrQPoly c with mrQPoly f
  have hF_eq : ∀ t : ℝ,
      dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X =
      ∑ n ∈ Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊, a n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I) := by
    intro t
    unfold dirPolyTypical
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := le_trans (Nat.le_floor (by norm_num; linarith)) (Finset.mem_Icc.mp hn).1
    simp only [a, hn1, true_and]
    split_ifs <;> simp
  have hQ_eq_c : ∀ (v : ℕ) (t : ℝ),
      mrQPoly c (P j) (Q j) (v : ℝ) Hj ((1 : ℂ) + (t : ℂ) * Complex.I) =
      mrQPoly f (P j) (Q j) (v : ℝ) Hj ((1 : ℂ) + (t : ℂ) * Complex.I) := by
    intro v t
    unfold mrQPoly
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp1 : 1 ≤ p := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1; omega
    simp [c, hp1]
  -- mrNoIntervalPrimeSum a (P j) (Q j) X = 0
  have hno_zero : mrNoIntervalPrimeSum a (P j) (Q j) X = 0 := by
    unfold mrNoIntervalPrimeSum
    refine Finset.sum_eq_zero fun n hn => ?_
    have hno := (Finset.mem_filter.mp hn).2
    have hnot : ¬ HasTypicalFactors P Q J n := by
      intro htyp
      obtain ⟨p, hp, hpn, hpP, hpQ⟩ := htyp j (Finset.mem_Icc.mpr ⟨by omega, hjJ⟩)
      exact hno p hp hpP hpQ hpn
    simp [a, hnot]
  -- Split integral into 2 * (error term) + 2 * (main term)
  let QR : ℝ → ℂ := fun t =>
    ∑ v ∈ mrI Hj (P j) (Q j),
      mrQPoly c (P j) (Q j) (v : ℝ) Hj ((1 : ℂ) + (t : ℂ) * Complex.I) *
        mrRPoly bj (P j) (Q j) (v : ℝ) Hj X ((1 : ℂ) + (t : ℂ) * Complex.I)
  have hcont_QR : Continuous QR := by
    refine continuous_finset_sum _ fun v _ =>
      (continuous_mrQPoly_hl c (P j) (Q j) (v : ℝ) Hj).mul
        (continuous_mrRPoly_hl bj (P j) (Q j) (v : ℝ) Hj X)
  have hpt_split : ∀ t : ℝ,
      (if t ∈ mrTjSet f P Q η j ∧ t ∈ highFreqT1 f t₁ X then
        ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2
      else 0) ≤
      2 * ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X - QR t‖ ^ 2 +
      2 * (if t ∈ mrTjSet f P Q η j then ‖QR t‖ ^ 2 else 0) := by
    intro t
    split_ifs with h1 h2
    · have htri : ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ≤
          ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X - QR t‖ + ‖QR t‖ := by
        simpa [sub_add_cancel] using
          norm_add_le (dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X - QR t) (QR t)
      nlinarith [sq_nonneg (‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X - QR t‖ - ‖QR t‖),
        norm_nonneg (dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X)]
    · exact absurd h1.1 h2
    · positivity
    · positivity
  have hint_err : IntervalIntegrable (fun t : ℝ =>
      2 * ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X - QR t‖ ^ 2) volume (-T) T :=
    (continuous_const.mul
      (((continuous_dirPolyTypical_line P Q J f X).sub hcont_QR).norm.pow 2)).intervalIntegrable (-T) T
  have hint_main : IntervalIntegrable (fun t : ℝ =>
      2 * (if t ∈ mrTjSet f P Q η j then ‖QR t‖ ^ 2 else 0)) volume (-T) T := by
    have hfun : (fun t : ℝ => 2 * (if t ∈ mrTjSet f P Q η j then ‖QR t‖ ^ 2 else 0)) =
        (mrTjSet f P Q η j).indicator (fun t : ℝ => 2 * ‖QR t‖ ^ 2) := by
      funext t; simp [Set.indicator]
    rw [hfun]
    have hcont2 : Continuous fun t : ℝ => 2 * ‖QR t‖ ^ 2 :=
      continuous_const.mul (hcont_QR.norm.pow 2)
    constructor
    · exact (hcont2.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator
        (measurableSet_mrTjSet_hl f P Q η j)
    · exact (hcont2.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator
        (measurableSet_mrTjSet_hl f P Q η j)
  have hsplit_int :
      (∫ t in (-T)..T,
        if t ∈ mrTjSet f P Q η j ∧ t ∈ highFreqT1 f t₁ X then
          ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2
        else 0) ≤
      2 * (∫ t in (-T)..T, ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X - QR t‖ ^ 2) +
      2 * (∫ t in (-T)..T, if t ∈ mrTjSet f P Q η j then ‖QR t‖ ^ 2 else 0) := by
    have h1 := intervalIntegral.integral_mono_on (by linarith : -T ≤ T)
      (intervalIntegrable_tj_hl P Q J f η t₁ X T j) (hint_err.add hint_main)
      (fun t _ => hpt_split t)
    rw [intervalIntegral.integral_add hint_err hint_main,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h1
    exact h1
  -- Part A: Bound the error integral via hR
  have herr_bound :
      2 * (∫ t in (-T)..T, ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X - QR t‖ ^ 2) ≤
      (4 * C_R) * (T / (X / Q 1) + 1) *
        ((1 / (j : ℝ) ^ 2) * (Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η)) +
          (1 / (j : ℝ) ^ 2) * (1 / P 1) + Q J / X) := by
    have hR_app := hR Hj (P j) (Q j) X T a bj c
      (by linarith) (by linarith) hPj_lt_Qj.le h4Qj_le_X hT1 (by linarith) ha_bd hbj_bd hc_bd hfac
    have hcongr :
        (∫ t in (-T)..T, ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X - QR t‖ ^ 2) =
        ∫ t in (-T)..T,
          ‖(∑ n ∈ Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊,
              a n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)) -
            ∑ v ∈ mrI Hj (P j) (Q j),
              mrQPoly c (P j) (Q j) (v : ℝ) Hj ((1 : ℂ) + (t : ℂ) * Complex.I) *
                mrRPoly bj (P j) (Q j) (v : ℝ) Hj X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 :=
      intervalIntegral.integral_congr fun t _ => by simp only [hF_eq t, QR]
    rw [hcongr]
    rw [hno_zero, zero_add] at hR_app
    have hTX_le : (T + X) / X ≤ 2 * (T / (X / Q 1) + 1) := by
      have h1 : (T + X) / X ≤ 2 := by rw [div_le_iff₀ hX_pos]; linarith
      have h2 : 1 ≤ T / (X / Q 1) + 1 := by
        have : 0 ≤ T / (X / Q 1) := by positivity
        linarith
      linarith
    have h1Hj : 1 / Hj =
        (1 / (j : ℝ) ^ 2) * (Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η)) := by
      rw [hHj_eq]
      have hinv : 1 / H₁ = Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η) := by
        simp only [H₁, mrH, Nat.cast_one, one_pow, one_mul, one_div, inv_div]
      rw [← hinv]; ring
    have h1Pj : 1 / P j ≤ (1 / (j : ℝ) ^ 2) * (1 / P 1) := by
      have hlog_le : Real.log (P 1) + 2 * Real.log (j : ℝ) ≤ Real.log (P j) := by
        have h1 : Real.log (P 1) ≤ Real.log (Q (j - 1)) :=
          Real.log_le_log (by linarith) (le_trans hP1_lt_Q1.le hQ1_le_Qj1)
        have h2 : 8 * Real.log (Q (j - 1)) + 16 * Real.log (j : ℝ) ≤ Real.log (P j) := by
          have hη_le : η / (j : ℝ) ^ 2 ≤ 1 := by
            rw [div_le_one (sq_pos_of_pos hj_pos)]
            nlinarith only [hη6, hj_ge2]
          have hlogPj_nn : 0 ≤ Real.log (P j) := Real.log_nonneg (by linarith only [hPj_gt10])
          nlinarith only [hη_le, hlogPj_nn, hA2]
        have hlogj_nn : 0 ≤ Real.log (j : ℝ) := Real.log_nonneg (by linarith only [hj_ge2])
        linarith only [h1, h2, hlogj_nn, hlogP1_gt]
      have hPj_ge : (j : ℝ) ^ 2 * P 1 ≤ P j := by
        have hlog_eq : Real.log ((j : ℝ) ^ 2 * P 1) = Real.log (P 1) + 2 * Real.log (j : ℝ) := by
          rw [Real.log_mul (sq_pos_of_pos hj_pos).ne' (by linarith), Real.log_pow]
          push_cast; ring
        rw [← Real.exp_log (by positivity : 0 < (j : ℝ) ^ 2 * P 1),
            ← Real.exp_log (by linarith : 0 < P j), hlog_eq]
        exact Real.exp_le_exp.mpr hlog_le
      calc 1 / P j ≤ 1 / ((j : ℝ) ^ 2 * P 1) :=
            one_div_le_one_div_of_le (by positivity) hPj_ge
        _ = (1 / (j : ℝ) ^ 2) * (1 / P 1) := by ring
    have hQjX : Q j / X ≤ Q J / X := div_le_div_of_nonneg_right hQj_le_QJ hX_pos.le
    have hsum_le : 1 / Hj + 1 / P j + Q j / X ≤
        (1 / (j : ℝ) ^ 2) * (Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η)) +
          (1 / (j : ℝ) ^ 2) * (1 / P 1) + Q J / X := by
      linarith
    have hPj_pos : 0 < P j := by linarith only [hPj_gt10]
    have hQj_pos : 0 < Q j := by linarith only [hPj_gt10, hPj_lt_Qj]
    have hsum_nn : 0 ≤ 1 / Hj + 1 / P j + Q j / X := by positivity
    calc 2 * (∫ t in (-T)..T, _)
        ≤ 2 * (C_R * ((T + X) / X) * (1 / Hj + 1 / P j + Q j / X)) :=
          mul_le_mul_of_nonneg_left hR_app (by norm_num)
      _ ≤ 2 * (C_R * (2 * (T / (X / Q 1) + 1)) *
            ((1 / (j : ℝ) ^ 2) * (Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η)) +
              (1 / (j : ℝ) ^ 2) * (1 / P 1) + Q J / X)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hTX_le hCR_pos.le) hsum_le hsum_nn (by positivity)
      _ = (4 * C_R) * (T / (X / Q 1) + 1) *
            ((1 / (j : ℝ) ^ 2) * (Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η)) +
              (1 / (j : ℝ) ^ 2) * (1 / P 1) + Q J / X) := by ring
  -- Part B: Bound the main term 2 * ∫_{T_j} ‖QR t‖² dt via momentComputation
  have hmain_bound :
      2 * (∫ t in (-T)..T, if t ∈ mrTjSet f P Q η j then ‖QR t‖ ^ 2 else 0) ≤
      (3000 * C_M) * (T / (X / Q 1) + 1) * ((1 / (j : ℝ) ^ 2) * (1 / Q 1)) := by
    let Ij := mrI Hj (P j) (Q j)
    let Ij1 := mrI Hj1 (P (j - 1)) (Q (j - 1))
    -- Pointwise bound on T_j using Cauchy-Schwarz on v ∈ Ij and lower bound on some w ∈ Ij1
    let c_w : ℕ → ℕ → ℂ := fun w p =>
      if P (j - 1) ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q (j - 1) ∧
        (p : ℝ) < Real.exp (((w : ℝ) + 1) / Hj1) then f p else 0
    let a_v : ℕ → ℂ := fun m => bj m / ((countPrimesIn (P j) (Q j) m : ℂ) + 1)
    have hcw_bd : ∀ w n, ‖c_w w n‖ ≤ 1 := by
      intro w n; simp only [c_w]; split_ifs with h
      · exact hfBound n (by
          have : (2 : ℝ) < (n : ℝ) := by linarith
          exact_mod_cast (show (1 : ℝ) ≤ (n : ℝ) by linarith))
      · simp
    have hav_bd : ∀ n, ‖a_v n‖ ≤ 1 := by
      intro n
      simp only [a_v, norm_div]
      have hden : ‖(countPrimesIn (P j) (Q j) n : ℂ) + 1‖ = (countPrimesIn (P j) (Q j) n : ℝ) + 1 := by
        rw [← Nat.cast_one, ← Nat.cast_add, Complex.norm_natCast, Nat.cast_add, Nat.cast_one]
      rw [hden]
      exact (div_le_one (by positivity)).mpr (le_trans (hbj_bd n) (by linarith [Nat.cast_nonneg (α := ℝ) (countPrimesIn (P j) (Q j) n)]))
    -- Identify mrQPoly f at level j-1 with mrPrimeDyadicPoly (c_w w) (exp(w / Hj1))
    have hexp_half : Real.exp (1 / Hj1) ≤ 2 := by
      have h1 : 1 / Hj1 ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by linarith only [hHj1_ge2]) (by norm_num)]
        linarith only [hHj1_ge2]
      calc Real.exp (1 / Hj1) ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr h1
        _ ≤ 2 := by
            have hsq : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
            have hlt : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
            nlinarith only [hsq, hlt, Real.exp_pos (1 / 2)]
    have hQw_eq : ∀ w ∈ Ij1, ∀ t : ℝ,
        mrQPoly f (P (j - 1)) (Q (j - 1)) (w : ℝ) Hj1 ((1 : ℂ) + (t : ℂ) * Complex.I) =
        mrPrimeDyadicPoly (c_w w) (Real.exp ((w : ℝ) / Hj1)) t := by
      intro w _hw t
      set Y₁ : ℝ := Real.exp ((w : ℝ) / Hj1)
      unfold mrQPoly mrPrimeDyadicPoly
      let S₁ : Finset ℕ := (Finset.Icc 2 ⌊Q (j - 1)⌋₊).filter
        (fun p : ℕ => Nat.Prime p ∧ P (j - 1) ≤ (p : ℝ) ∧
          Y₁ ≤ (p : ℝ) ∧ (p : ℝ) < Real.exp (((w : ℝ) + 1) / Hj1))
      let S₂ : Finset ℕ := (Finset.Icc 2 ⌊2 * Y₁⌋₊).filter
        (fun p : ℕ => Nat.Prime p ∧ Y₁ ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * Y₁)
      have hsub : S₁ ⊆ S₂ := by
        intro p hp
        have hp' := Finset.mem_filter.mp hp
        have hp_le2Y : (p : ℝ) ≤ 2 * Y₁ := by
          have : Real.exp (((w : ℝ) + 1) / Hj1) = Y₁ * Real.exp (1 / Hj1) := by
            rw [add_div, Real.exp_add]
          nlinarith only [hp'.2.2.2.2, this, hexp_half, Real.exp_pos ((w : ℝ) / Hj1)]
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hp'.1).1, Nat.le_floor hp_le2Y⟩,
          hp'.2.1, hp'.2.2.2.1, hp_le2Y⟩
      have hS1_eq : ∑ p ∈ S₁, f p / (p : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I) =
          ∑ p ∈ S₁, c_w w p / (p : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have hp' := Finset.mem_filter.mp hp
        have hpQ : (p : ℝ) ≤ Q (j - 1) :=
          (Nat.cast_le.mpr (Finset.mem_Icc.mp hp'.1).2).trans
            (Nat.floor_le (by linarith only [hQj1_gt10]))
        dsimp only [c_w]
        rw [if_pos ⟨hp'.2.2.1, hpQ, hp'.2.2.2.2⟩]
      have hS1_S2 : ∑ p ∈ S₁, c_w w p / (p : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I) =
          ∑ p ∈ S₂, c_w w p / (p : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I) := by
        refine Finset.sum_subset hsub fun p hp hnot => ?_
        have hp' := Finset.mem_filter.mp hp
        have hc0 : c_w w p = 0 := by
          simp only [c_w, ite_eq_right_iff]
          intro ⟨hpP, hpQ, hplt⟩
          exfalso
          apply hnot
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hp'.1).1, Nat.le_floor hpQ⟩,
            hp'.2.1, hpP, hp'.2.2.1, hplt⟩
        rw [hc0, zero_div]
      calc (∑ p ∈ (Finset.Icc 2 ⌊Q (j - 1)⌋₊).filter
              (fun p => Nat.Prime p ∧ P (j - 1) ≤ (p : ℝ) ∧
                Y₁ ≤ (p : ℝ) ∧ (p : ℝ) < Real.exp (((w : ℝ) + 1) / Hj1)),
              f p / (p : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I))
          = ∑ p ∈ S₁, f p / (p : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I) := by
              refine Finset.sum_congr ?_ fun _ _ => rfl
              ext p; simp [S₁]
        _ = ∑ p ∈ S₂, c_w w p / (p : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I) := hS1_eq.trans hS1_S2
        _ = ∑ p ∈ (Finset.Icc 2 ⌊2 * Y₁⌋₊).filter
              (fun p => Nat.Prime p ∧ Y₁ ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * Y₁),
              c_w w p / (p : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I) := by
              refine Finset.sum_congr ?_ fun _ _ => rfl
              ext p; simp [S₂]
    have hRv_eq : ∀ (v : ℕ) (t : ℝ),
        mrRPoly bj (P j) (Q j) (v : ℝ) Hj X ((1 : ℂ) + (t : ℂ) * Complex.I) =
        mrDenseDyadicPoly a_v X (Real.exp ((v : ℝ) / Hj)) t := by
      intro v t
      unfold mrRPoly mrDenseDyadicPoly
      have h1 : X * Real.exp (-((v : ℝ) / Hj)) = X / Real.exp ((v : ℝ) / Hj) := by
        rw [Real.exp_neg]; ring
      have h2 : 2 * X * Real.exp (-((v : ℝ) / Hj)) = 2 * (X / Real.exp ((v : ℝ) / Hj)) := by
        rw [Real.exp_neg]; ring
      rw [h1, h2]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [a_v]; ring
    -- Pointwise bound on T_j
    have hpt_main : ∀ t : ℝ,
        (if t ∈ mrTjSet f P Q η j then ‖QR t‖ ^ 2 else 0) ≤
        (Ij.card : ℝ) * ∑ v ∈ Ij,
          Real.exp (-(2 * mrAlpha η j * ((v : ℝ) / Hj))) *
          ∑ w ∈ Ij1,
            Real.exp (2 * (mrMomentL (Real.exp ((w : ℝ) / Hj1)) (Real.exp ((v : ℝ) / Hj)) : ℝ) *
              mrAlpha η (j - 1) * ((w : ℝ) / Hj1)) *
            ‖(mrPrimeDyadicPoly (c_w w) (Real.exp ((w : ℝ) / Hj1)) t) ^
                (mrMomentL (Real.exp ((w : ℝ) / Hj1)) (Real.exp ((v : ℝ) / Hj))) *
              mrDenseDyadicPoly a_v X (Real.exp ((v : ℝ) / Hj)) t‖ ^ 2 := by
      intro t
      split_ifs with ht
      · -- Cauchy-Schwarz on ∑_{v ∈ Ij} Q_v R_v
        have hCS : ‖QR t‖ ^ 2 ≤ (Ij.card : ℝ) * ∑ v ∈ Ij,
            ‖mrQPoly c (P j) (Q j) (v : ℝ) Hj ((1 : ℂ) + (t : ℂ) * Complex.I) *
              mrRPoly bj (P j) (Q j) (v : ℝ) Hj X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 := by
          calc ‖QR t‖ ^ 2
              ≤ (∑ v ∈ Ij, ‖mrQPoly c (P j) (Q j) (v : ℝ) Hj ((1 : ℂ) + (t : ℂ) * Complex.I) *
                  mrRPoly bj (P j) (Q j) (v : ℝ) Hj X ((1 : ℂ) + (t : ℂ) * Complex.I)‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
            _ ≤ (Ij.card : ℝ) * ∑ v ∈ Ij,
                  ‖mrQPoly c (P j) (Q j) (v : ℝ) Hj ((1 : ℂ) + (t : ℂ) * Complex.I) *
                    mrRPoly bj (P j) (Q j) (v : ℝ) Hj X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 := by
                have := sq_sum_le_card_mul_sum_sq (s := Ij)
                  (f := fun v => ‖mrQPoly c (P j) (Q j) (v : ℝ) Hj ((1 : ℂ) + (t : ℂ) * Complex.I) *
                    mrRPoly bj (P j) (Q j) (v : ℝ) Hj X ((1 : ℂ) + (t : ℂ) * Complex.I)‖)
                simpa using this
        refine hCS.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v hv => ?_) (Nat.cast_nonneg _))
        rw [norm_mul, mul_pow, hQ_eq_c v t, hRv_eq v t]
        have hQv_le : ‖mrQPoly f (P j) (Q j) (v : ℝ) Hj ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 ≤
            Real.exp (-(2 * mrAlpha η j * ((v : ℝ) / Hj))) := by
          have h1 := ht.1 v hv
          have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
          rw [← Real.exp_nat_mul] at hsq
          have heq : (2 : ℕ) * -(mrAlpha η j * (v : ℝ) / Hj) = -(2 * mrAlpha η j * ((v : ℝ) / Hj)) := by
            push_cast; ring
          rwa [heq] at hsq
        -- Find w₀ ∈ Ij1 with large Q_{w₀}
        obtain ⟨w₀, hw₀, hQw₀_gt⟩ := ht.2 (j - 1) (Finset.mem_Icc.mpr ⟨hj1_ge1, le_rfl⟩)
        rw [hQw_eq w₀ hw₀ t] at hQw₀_gt
        set ℓ₀ := mrMomentL (Real.exp ((w₀ : ℝ) / Hj1)) (Real.exp ((v : ℝ) / Hj))
        have h1_le : 1 ≤ Real.exp (2 * (ℓ₀ : ℝ) * mrAlpha η (j - 1) * ((w₀ : ℝ) / Hj1)) *
            ‖(mrPrimeDyadicPoly (c_w w₀) (Real.exp ((w₀ : ℝ) / Hj1)) t) ^ ℓ₀‖ ^ 2 := by
          have hprod_ge : 1 ≤ Real.exp (mrAlpha η (j - 1) * (w₀ : ℝ) / Hj1) *
              ‖mrPrimeDyadicPoly (c_w w₀) (Real.exp ((w₀ : ℝ) / Hj1)) t‖ := by
            have hinv : (Real.exp (-(mrAlpha η (j - 1) * (w₀ : ℝ) / Hj1)))⁻¹ =
                Real.exp (mrAlpha η (j - 1) * (w₀ : ℝ) / Hj1) := by
              rw [Real.exp_neg, inv_inv]
            have hmul := mul_le_mul_of_nonneg_left hQw₀_gt.le
              (Real.exp_pos (mrAlpha η (j - 1) * (w₀ : ℝ) / Hj1)).le
            rw [← hinv, inv_mul_cancel₀ (Real.exp_pos _).ne'] at hmul
            rwa [hinv] at hmul
          have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hprod_ge (2 * ℓ₀)
          rw [one_pow, mul_pow, ← Real.exp_nat_mul] at hpow
          have heq1 : ((2 * ℓ₀ : ℕ) : ℝ) * (mrAlpha η (j - 1) * (w₀ : ℝ) / Hj1) =
              2 * (ℓ₀ : ℝ) * mrAlpha η (j - 1) * ((w₀ : ℝ) / Hj1) := by push_cast; ring
          have heq2 : ‖mrPrimeDyadicPoly (c_w w₀) (Real.exp ((w₀ : ℝ) / Hj1)) t‖ ^ (2 * ℓ₀) =
              (‖mrPrimeDyadicPoly (c_w w₀) (Real.exp ((w₀ : ℝ) / Hj1)) t‖ ^ ℓ₀) ^ 2 := by
            rw [← pow_mul, mul_comm]
          rwa [heq1, heq2, ← norm_pow] at hpow
        have hR_le_sum : ‖mrDenseDyadicPoly a_v X (Real.exp ((v : ℝ) / Hj)) t‖ ^ 2 ≤
            ∑ w ∈ Ij1,
              Real.exp (2 * (mrMomentL (Real.exp ((w : ℝ) / Hj1)) (Real.exp ((v : ℝ) / Hj)) : ℝ) *
                mrAlpha η (j - 1) * ((w : ℝ) / Hj1)) *
              ‖(mrPrimeDyadicPoly (c_w w) (Real.exp ((w : ℝ) / Hj1)) t) ^
                  (mrMomentL (Real.exp ((w : ℝ) / Hj1)) (Real.exp ((v : ℝ) / Hj))) *
                mrDenseDyadicPoly a_v X (Real.exp ((v : ℝ) / Hj)) t‖ ^ 2 := by
          have hsingle : ‖mrDenseDyadicPoly a_v X (Real.exp ((v : ℝ) / Hj)) t‖ ^ 2 ≤
              Real.exp (2 * (ℓ₀ : ℝ) * mrAlpha η (j - 1) * ((w₀ : ℝ) / Hj1)) *
              ‖(mrPrimeDyadicPoly (c_w w₀) (Real.exp ((w₀ : ℝ) / Hj1)) t) ^ ℓ₀ *
                mrDenseDyadicPoly a_v X (Real.exp ((v : ℝ) / Hj)) t‖ ^ 2 := by
            rw [norm_mul, mul_pow, ← mul_assoc]
            simpa using mul_le_mul_of_nonneg_right h1_le (sq_nonneg _)
          have hw₀' : w₀ ∈ Ij1 := hw₀
          let gw : ℕ → ℝ := fun w =>
            Real.exp (2 * (mrMomentL (Real.exp ((w : ℝ) / Hj1)) (Real.exp ((v : ℝ) / Hj)) : ℝ) *
                mrAlpha η (j - 1) * ((w : ℝ) / Hj1)) *
              ‖(mrPrimeDyadicPoly (c_w w) (Real.exp ((w : ℝ) / Hj1)) t) ^
                  (mrMomentL (Real.exp ((w : ℝ) / Hj1)) (Real.exp ((v : ℝ) / Hj))) *
                mrDenseDyadicPoly a_v X (Real.exp ((v : ℝ) / Hj)) t‖ ^ 2
          change ‖mrDenseDyadicPoly a_v X (Real.exp ((v : ℝ) / Hj)) t‖ ^ 2 ≤ ∑ w ∈ Ij1, gw w
          have hle_sum : gw w₀ ≤ ∑ w ∈ Ij1, gw w :=
            Finset.single_le_sum (f := gw) (fun w _ => by dsimp only [gw]; positivity) hw₀'
          have hsingle' : ‖mrDenseDyadicPoly a_v X (Real.exp ((v : ℝ) / Hj)) t‖ ^ 2 ≤ gw w₀ := by
            dsimp only [gw]
            exact hsingle
          exact hsingle'.trans hle_sum
        exact mul_le_mul hQv_le hR_le_sum (sq_nonneg _) (Real.exp_pos _).le
      · exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ =>
          mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => by positivity))
    -- Integrate hpt_main over [-T, T]
    have hcont_rhs_main : Continuous (fun t : ℝ =>
        (Ij.card : ℝ) * ∑ v ∈ Ij,
          Real.exp (-(2 * mrAlpha η j * ((v : ℝ) / Hj))) *
          ∑ w ∈ Ij1,
            Real.exp (2 * (mrMomentL (Real.exp ((w : ℝ) / Hj1)) (Real.exp ((v : ℝ) / Hj)) : ℝ) *
              mrAlpha η (j - 1) * ((w : ℝ) / Hj1)) *
            ‖(mrPrimeDyadicPoly (c_w w) (Real.exp ((w : ℝ) / Hj1)) t) ^
                (mrMomentL (Real.exp ((w : ℝ) / Hj1)) (Real.exp ((v : ℝ) / Hj))) *
              mrDenseDyadicPoly a_v X (Real.exp ((v : ℝ) / Hj)) t‖ ^ 2) := by
      refine continuous_const.mul (continuous_finset_sum _ fun v _ => ?_)
      refine continuous_const.mul (continuous_finset_sum _ fun w _ => ?_)
      exact continuous_const.mul ((((continuous_mrPrimeDyadicPoly_hl (c_w w) _).pow _).mul
        (continuous_mrDenseDyadicPoly_hl a_v X _)).norm.pow 2)
    have hint_rhs_main : IntervalIntegrable _ volume (-T) T :=
      hcont_rhs_main.intervalIntegrable (-T) T
    have hint_tj_QR : IntervalIntegrable (fun t : ℝ =>
        if t ∈ mrTjSet f P Q η j then ‖QR t‖ ^ 2 else 0) volume (-T) T := by
      have hfun : (fun t : ℝ => if t ∈ mrTjSet f P Q η j then ‖QR t‖ ^ 2 else 0) =
          (mrTjSet f P Q η j).indicator (fun t : ℝ => ‖QR t‖ ^ 2) := by
        funext t; simp [Set.indicator]
      rw [hfun]
      have hcont2 := hcont_QR.norm.pow 2
      constructor
      · exact (hcont2.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator
          (measurableSet_mrTjSet_hl f P Q η j)
      · exact (hcont2.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator
          (measurableSet_mrTjSet_hl f P Q η j)
    have hint_le := intervalIntegral.integral_mono_on (by linarith : -T ≤ T)
      hint_tj_QR hint_rhs_main (fun t _ => hpt_main t)
    have hint_v : ∀ v ∈ Ij, IntervalIntegrable (fun t : ℝ =>
        Real.exp (-(2 * mrAlpha η j * ((v : ℝ) / Hj))) *
          ∑ w ∈ Ij1,
            Real.exp (2 * (mrMomentL (Real.exp ((w : ℝ) / Hj1)) (Real.exp ((v : ℝ) / Hj)) : ℝ) *
              mrAlpha η (j - 1) * ((w : ℝ) / Hj1)) *
            ‖(mrPrimeDyadicPoly (c_w w) (Real.exp ((w : ℝ) / Hj1)) t) ^
                (mrMomentL (Real.exp ((w : ℝ) / Hj1)) (Real.exp ((v : ℝ) / Hj))) *
              mrDenseDyadicPoly a_v X (Real.exp ((v : ℝ) / Hj)) t‖ ^ 2) volume (-T) T := by
      intro v _
      have hc : Continuous (fun t : ℝ =>
          Real.exp (-(2 * mrAlpha η j * ((v : ℝ) / Hj))) *
            ∑ w ∈ Ij1,
              Real.exp (2 * (mrMomentL (Real.exp ((w : ℝ) / Hj1)) (Real.exp ((v : ℝ) / Hj)) : ℝ) *
                mrAlpha η (j - 1) * ((w : ℝ) / Hj1)) *
              ‖(mrPrimeDyadicPoly (c_w w) (Real.exp ((w : ℝ) / Hj1)) t) ^
                  (mrMomentL (Real.exp ((w : ℝ) / Hj1)) (Real.exp ((v : ℝ) / Hj))) *
                mrDenseDyadicPoly a_v X (Real.exp ((v : ℝ) / Hj)) t‖ ^ 2) :=
        continuous_const.mul (continuous_finset_sum _ fun w _ =>
          continuous_const.mul ((((continuous_mrPrimeDyadicPoly_hl (c_w w) _).pow _).mul
            (continuous_mrDenseDyadicPoly_hl a_v X _)).norm.pow 2))
      exact hc.intervalIntegrable (-T) T
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finset_sum hint_v] at hint_le
    -- Bound each (v, w) term using hM and exponent arithmetic
    have hcard_Ij : (Ij.card : ℝ) ≤ 2 * (j : ℝ) ^ 2 * Q (j - 1) ^ ((1 : ℝ) / 5) := by
      have h1 : (Ij.card : ℝ) ≤ Hj * Real.log (Q j) + 1 := by
        simp only [Ij, mrI]
        rw [Nat.card_Icc]
        have hle : ⌊Hj * Real.log (P j)⌋₊ ≤ ⌊Hj * Real.log (Q j)⌋₊ :=
          Nat.floor_mono (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hPj_lt_Qj.le) (by linarith))
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
        have hfl : (⌊Hj * Real.log (Q j)⌋₊ : ℝ) ≤ Hj * Real.log (Q j) := Nat.floor_le (by positivity)
        linarith [Nat.cast_nonneg (α := ℝ) ⌊Hj * Real.log (P j)⌋₊]
      have h2 : Hj * Real.log (Q j) + 1 ≤ 2 * Hj * Real.log (Q j) := by nlinarith
      have hlogQj_le : Real.log (Q j) ≤ Q (j - 1) ^ ((1 : ℝ) / 30) := by
        have hlogPj1_sub : 0 < Real.log (P (j - 1)) - 1 := by linarith
        have hA1' : Real.log (Real.log (Q j)) ≤ (η / (4 * (j : ℝ) ^ 2)) * (Real.log (P (j - 1)) - 1) :=
          (div_le_iff₀ hlogPj1_sub).mp hA1
        have hcoeff : η / (4 * (j : ℝ) ^ 2) ≤ 1 / 30 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        have hlog_le : Real.log (Real.log (Q j)) ≤ (1 / 30) * Real.log (Q (j - 1)) := by
          have hPQ_log : Real.log (P (j - 1)) - 1 ≤ Real.log (Q (j - 1)) := by
            linarith [Real.log_le_log (by linarith) hPj1_lt_Qj1.le]
          calc Real.log (Real.log (Q j))
              ≤ (η / (4 * (j : ℝ) ^ 2)) * (Real.log (P (j - 1)) - 1) := hA1'
            _ ≤ (1 / 30) * (Real.log (P (j - 1)) - 1) :=
                mul_le_mul_of_nonneg_right hcoeff hlogPj1_sub.le
            _ ≤ (1 / 30) * Real.log (Q (j - 1)) :=
                mul_le_mul_of_nonneg_left hPQ_log (by norm_num)
        rw [← Real.exp_log (by linarith : 0 < Real.log (Q j)),
            Real.rpow_def_of_pos (by linarith : 0 < Q (j - 1))]
        exact Real.exp_le_exp.mpr (by linarith)
      calc (Ij.card : ℝ) ≤ 2 * Hj * Real.log (Q j) := h1.trans h2
        _ = 2 * (j : ℝ) ^ 2 * (H₁ * Real.log (Q j)) := by rw [hHj_eq]; ring
        _ ≤ 2 * (j : ℝ) ^ 2 * (Q (j - 1) ^ ((1 : ℝ) / 6) * Q (j - 1) ^ ((1 : ℝ) / 30)) := by
            gcongr
        _ = 2 * (j : ℝ) ^ 2 * Q (j - 1) ^ ((1 : ℝ) / 5) := by
            rw [← Real.rpow_add (by linarith : 0 < Q (j - 1))]; norm_num
    have hcard_Ij1 : (Ij1.card : ℝ) ≤ 12 * (j : ℝ) ^ 2 * Q (j - 1) ^ ((1 : ℝ) / 3) := by
      have h1 : (Ij1.card : ℝ) ≤ Hj1 * Real.log (Q (j - 1)) + 1 := by
        simp only [Ij1, mrI]
        rw [Nat.card_Icc]
        have hle : ⌊Hj1 * Real.log (P (j - 1))⌋₊ ≤ ⌊Hj1 * Real.log (Q (j - 1))⌋₊ :=
          Nat.floor_mono (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hPj1_lt_Qj1.le) (by linarith))
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
        have hfl : (⌊Hj1 * Real.log (Q (j - 1))⌋₊ : ℝ) ≤ Hj1 * Real.log (Q (j - 1)) := Nat.floor_le (by positivity)
        linarith [Nat.cast_nonneg (α := ℝ) ⌊Hj1 * Real.log (P (j - 1))⌋₊]
      have h2 : Hj1 * Real.log (Q (j - 1)) + 1 ≤ 2 * Hj1 * Real.log (Q (j - 1)) := by
        nlinarith only [hHj1_ge2, hlogQj1_gt]
      have hj1_sq : ((j - 1 : ℕ) : ℝ) ^ 2 ≤ (j : ℝ) ^ 2 := by
        rw [hj1_cast]; nlinarith only [hj_ge2]
      have hHj1_le : Hj1 ≤ (j : ℝ) ^ 2 * Q (j - 1) ^ ((1 : ℝ) / 6) := by
        rw [hHj1_eq]
        exact mul_le_mul hj1_sq hH1_le_Q1 (by linarith) (by positivity)
      have hlog_le := log_le_six_rpow_sixth (by linarith : 1 ≤ Q (j - 1))
      calc (Ij1.card : ℝ) ≤ 2 * Hj1 * Real.log (Q (j - 1)) := h1.trans h2
        _ ≤ 2 * ((j : ℝ) ^ 2 * Q (j - 1) ^ ((1 : ℝ) / 6)) * (6 * Q (j - 1) ^ ((1 : ℝ) / 6)) := by
            gcongr
        _ = 12 * (j : ℝ) ^ 2 * (Q (j - 1) ^ ((1 : ℝ) / 6) * Q (j - 1) ^ ((1 : ℝ) / 6)) := by ring
        _ = 12 * (j : ℝ) ^ 2 * Q (j - 1) ^ ((1 : ℝ) / 3) := by
            rw [← Real.rpow_add (by linarith : 0 < Q (j - 1))]; norm_num
    -- Per-(v, w) bound
    have hX_ge1 : 1 ≤ X := by linarith only [hXmin, Real.add_one_le_exp (10000 : ℝ)]
    have hvw_bound : ∀ v ∈ Ij, ∀ w ∈ Ij1,
        Real.exp (-(2 * mrAlpha η j * ((v : ℝ) / Hj))) *
        (Real.exp (2 * (mrMomentL (Real.exp ((w : ℝ) / Hj1)) (Real.exp ((v : ℝ) / Hj)) : ℝ) *
            mrAlpha η (j - 1) * ((w : ℝ) / Hj1)) *
          ∫ t in (-T)..T,
            ‖(mrPrimeDyadicPoly (c_w w) (Real.exp ((w : ℝ) / Hj1)) t) ^
                (mrMomentL (Real.exp ((w : ℝ) / Hj1)) (Real.exp ((v : ℝ) / Hj))) *
              mrDenseDyadicPoly a_v X (Real.exp ((v : ℝ) / Hj)) t‖ ^ 2) ≤
        2 * C_M * (T / (X / Q 1) + 1) *
          Real.exp (-(9 / 20) * (η / (j : ℝ) ^ 2) * Real.log (P j) +
            (13 / 8) * Real.log (Q (j - 1)) + 1) :=
      fun v hv w hw =>
        higher_level_vw_bound hCM_pos hM hη0 hη6 hj2 hj_pos hj_ge2 hj1_ge1 hj1_cast
          hX_pos hX_ge1 hT1 hQ1_gt10 hPj1_gt10 hPj1_lt_Qj1 hlogPj1_gt hlogQj1_gt
          hHj_ge2 hHj1_ge2 hA1 hA2 hlogPj_ge_432 hlogQj_gt_432 hloglogQj_gt5
          hav_bd hcw_bd hv hw
    -- Sum hvw_bound over v ∈ Ij and w ∈ Ij1
    set E_j := Real.exp (-(9 / 20) * (η / (j : ℝ) ^ 2) * Real.log (P j) +
      (13 / 8) * Real.log (Q (j - 1)) + 1)
    have hsum_vw :
        (Ij.card : ℝ) * ∑ v ∈ Ij,
          ∫ t in (-T)..T,
            Real.exp (-(2 * mrAlpha η j * ((v : ℝ) / Hj))) *
            ∑ w ∈ Ij1,
              Real.exp (2 * (mrMomentL (Real.exp ((w : ℝ) / Hj1)) (Real.exp ((v : ℝ) / Hj)) : ℝ) *
                mrAlpha η (j - 1) * ((w : ℝ) / Hj1)) *
              ‖(mrPrimeDyadicPoly (c_w w) (Real.exp ((w : ℝ) / Hj1)) t) ^
                  (mrMomentL (Real.exp ((w : ℝ) / Hj1)) (Real.exp ((v : ℝ) / Hj))) *
                mrDenseDyadicPoly a_v X (Real.exp ((v : ℝ) / Hj)) t‖ ^ 2 ≤
        (Ij.card : ℝ) ^ 2 * (Ij1.card : ℝ) * (2 * C_M * (T / (X / Q 1) + 1) * E_j) := by
      have hinner : ∀ v ∈ Ij,
          (∫ t in (-T)..T,
            Real.exp (-(2 * mrAlpha η j * ((v : ℝ) / Hj))) *
            ∑ w ∈ Ij1,
              Real.exp (2 * (mrMomentL (Real.exp ((w : ℝ) / Hj1)) (Real.exp ((v : ℝ) / Hj)) : ℝ) *
                mrAlpha η (j - 1) * ((w : ℝ) / Hj1)) *
              ‖(mrPrimeDyadicPoly (c_w w) (Real.exp ((w : ℝ) / Hj1)) t) ^
                  (mrMomentL (Real.exp ((w : ℝ) / Hj1)) (Real.exp ((v : ℝ) / Hj))) *
                mrDenseDyadicPoly a_v X (Real.exp ((v : ℝ) / Hj)) t‖ ^ 2) ≤
          (Ij1.card : ℝ) * (2 * C_M * (T / (X / Q 1) + 1) * E_j) := by
        intro v hv
        rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_finset_sum fun w _ =>
              IntervalIntegrable.const_mul
                ((((continuous_mrPrimeDyadicPoly_hl (c_w w) _).pow _).mul
                  (continuous_mrDenseDyadicPoly_hl a_v X _)).norm.pow 2 |>.intervalIntegrable (-T) T) _,
            Finset.mul_sum]
        calc ∑ w ∈ Ij1, Real.exp (-(2 * mrAlpha η j * ((v : ℝ) / Hj))) *
              (∫ t in (-T)..T,
                Real.exp (2 * (mrMomentL (Real.exp ((w : ℝ) / Hj1)) (Real.exp ((v : ℝ) / Hj)) : ℝ) *
                  mrAlpha η (j - 1) * ((w : ℝ) / Hj1)) *
                ‖(mrPrimeDyadicPoly (c_w w) (Real.exp ((w : ℝ) / Hj1)) t) ^
                    (mrMomentL (Real.exp ((w : ℝ) / Hj1)) (Real.exp ((v : ℝ) / Hj))) *
                  mrDenseDyadicPoly a_v X (Real.exp ((v : ℝ) / Hj)) t‖ ^ 2)
            = ∑ w ∈ Ij1, Real.exp (-(2 * mrAlpha η j * ((v : ℝ) / Hj))) *
              (Real.exp (2 * (mrMomentL (Real.exp ((w : ℝ) / Hj1)) (Real.exp ((v : ℝ) / Hj)) : ℝ) *
                mrAlpha η (j - 1) * ((w : ℝ) / Hj1)) *
                ∫ t in (-T)..T,
                  ‖(mrPrimeDyadicPoly (c_w w) (Real.exp ((w : ℝ) / Hj1)) t) ^
                      (mrMomentL (Real.exp ((w : ℝ) / Hj1)) (Real.exp ((v : ℝ) / Hj))) *
                    mrDenseDyadicPoly a_v X (Real.exp ((v : ℝ) / Hj)) t‖ ^ 2) := by
              refine Finset.sum_congr rfl fun w _ => ?_
              rw [intervalIntegral.integral_const_mul]
          _ ≤ ∑ _w ∈ Ij1, (2 * C_M * (T / (X / Q 1) + 1) * E_j) :=
              Finset.sum_le_sum fun w hw => hvw_bound v hv w hw
          _ = (Ij1.card : ℝ) * (2 * C_M * (T / (X / Q 1) + 1) * E_j) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      calc (Ij.card : ℝ) * ∑ v ∈ Ij, _
          ≤ (Ij.card : ℝ) * ∑ _v ∈ Ij, ((Ij1.card : ℝ) * (2 * C_M * (T / (X / Q 1) + 1) * E_j)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner) (Nat.cast_nonneg _)
        _ = (Ij.card : ℝ) ^ 2 * (Ij1.card : ℝ) * (2 * C_M * (T / (X / Q 1) + 1) * E_j) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
    -- Combine card bounds with E_j using A2
    have hEj_combine : (Ij.card : ℝ) ^ 2 * (Ij1.card : ℝ) * E_j ≤
        576 * ((1 / (j : ℝ) ^ 2) * (1 / Q 1)) := by
      have hcards : (Ij.card : ℝ) ^ 2 * (Ij1.card : ℝ) ≤
          48 * (j : ℝ) ^ 6 * Q (j - 1) ^ ((11 : ℝ) / 15) := by
        have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_Ij 2
        calc (Ij.card : ℝ) ^ 2 * (Ij1.card : ℝ)
            ≤ (2 * (j : ℝ) ^ 2 * Q (j - 1) ^ ((1 : ℝ) / 5)) ^ 2 *
                (12 * (j : ℝ) ^ 2 * Q (j - 1) ^ ((1 : ℝ) / 3)) :=
              mul_le_mul hsq hcard_Ij1 (Nat.cast_nonneg _) (by positivity)
          _ = 48 * (j : ℝ) ^ 6 *
                ((Q (j - 1) ^ ((1 : ℝ) / 5)) ^ 2 * Q (j - 1) ^ ((1 : ℝ) / 3)) := by ring
          _ = 48 * (j : ℝ) ^ 6 * Q (j - 1) ^ ((11 : ℝ) / 15) := by
              rw [← Real.rpow_natCast (Q (j - 1) ^ ((1 : ℝ) / 5)) 2,
                  ← Real.rpow_mul (by linarith : 0 ≤ Q (j - 1)),
                  ← Real.rpow_add (by linarith : 0 < Q (j - 1))]
              norm_num
      have hrew : (j : ℝ) ^ 6 * Q (j - 1) ^ ((11 : ℝ) / 15) * E_j =
          Real.exp (6 * Real.log (j : ℝ) + (11 / 15) * Real.log (Q (j - 1)) +
            (-(9 / 20) * (η / (j : ℝ) ^ 2) * Real.log (P j) +
              (13 / 8) * Real.log (Q (j - 1)) + 1)) := by
        have h1 : (j : ℝ) ^ 6 = Real.exp (6 * Real.log (j : ℝ)) := by
          rw [← Real.exp_log (pow_pos hj_pos 6), Real.log_pow]; push_cast; rfl
        have h2 : Q (j - 1) ^ ((11 : ℝ) / 15) = Real.exp ((11 / 15) * Real.log (Q (j - 1))) := by
          rw [Real.rpow_def_of_pos (by linarith : 0 < Q (j - 1))]; ring_nf
        rw [h1, h2, ← Real.exp_add, ← Real.exp_add]
      have hexp_le : 6 * Real.log (j : ℝ) + (11 / 15) * Real.log (Q (j - 1)) +
          (-(9 / 20) * (η / (j : ℝ) ^ 2) * Real.log (P j) +
            (13 / 8) * Real.log (Q (j - 1)) + 1) ≤
          -(149 / 120) * Real.log (Q (j - 1)) - (6 / 5) * Real.log (j : ℝ) + 1 := by
        have hA2_mul := mul_le_mul_of_nonneg_left hA2 (by norm_num : (0 : ℝ) ≤ 9 / 20)
        linarith
      have hfinal_exp : Real.exp (-(149 / 120) * Real.log (Q (j - 1)) - (6 / 5) * Real.log (j : ℝ) + 1) ≤
          12 * ((1 / (j : ℝ) ^ 2) * (1 / Q 1)) :=
        higher_level_final_exp hVal hQ_mono hη6 hj2 hj_pos hj1_cast hQ1_gt10 hQ1_le_Qj1
          hPj1_gt10 hPj1_lt_Qj1 hlogQ1_gt
      calc (Ij.card : ℝ) ^ 2 * (Ij1.card : ℝ) * E_j
          ≤ 48 * ((j : ℝ) ^ 6 * Q (j - 1) ^ ((11 : ℝ) / 15) * E_j) := by
            have := mul_le_mul_of_nonneg_right hcards (show 0 ≤ E_j by positivity)
            linarith only [this]
        _ = 48 * Real.exp (6 * Real.log (j : ℝ) + (11 / 15) * Real.log (Q (j - 1)) +
              (-(9 / 20) * (η / (j : ℝ) ^ 2) * Real.log (P j) +
                (13 / 8) * Real.log (Q (j - 1)) + 1)) := by rw [hrew]
        _ ≤ 48 * Real.exp (-(149 / 120) * Real.log (Q (j - 1)) - (6 / 5) * Real.log (j : ℝ) + 1) := by
            gcongr
        _ ≤ 48 * (12 * ((1 / (j : ℝ) ^ 2) * (1 / Q 1))) := by gcongr
        _ = 576 * ((1 / (j : ℝ) ^ 2) * (1 / Q 1)) := by ring
    have hstep := hint_le.trans hsum_vw
    calc 2 * (∫ t in (-T)..T, if t ∈ mrTjSet f P Q η j then ‖QR t‖ ^ 2 else 0)
        ≤ 2 * ((Ij.card : ℝ) ^ 2 * (Ij1.card : ℝ) * (2 * C_M * (T / (X / Q 1) + 1) * E_j)) :=
          mul_le_mul_of_nonneg_left hstep (by norm_num)
      _ = 4 * C_M * (T / (X / Q 1) + 1) * ((Ij.card : ℝ) ^ 2 * (Ij1.card : ℝ) * E_j) := by ring
      _ ≤ 4 * C_M * (T / (X / Q 1) + 1) * (576 * ((1 / (j : ℝ) ^ 2) * (1 / Q 1))) := by
          gcongr
      _ = (2304 * C_M) * (T / (X / Q 1) + 1) * ((1 / (j : ℝ) ^ 2) * (1 / Q 1)) := by ring
      _ ≤ (3000 * C_M) * (T / (X / Q 1) + 1) * ((1 / (j : ℝ) ^ 2) * (1 / Q 1)) := by
          have hnn : 0 ≤ (T / (X / Q 1) + 1) * ((1 / (j : ℝ) ^ 2) * (1 / Q 1)) := by positivity
          rw [mul_assoc (2304 * C_M), mul_assoc (3000 * C_M)]
          exact mul_le_mul_of_nonneg_right (by linarith) hnn
  linarith [hsplit_int, herr_bound, hmain_bound]

/-- **MR §8.2**: bound on the sum over `2 ≤ j ≤ J` of the `T_j ∩ T₁` parts of the
mean-square integral, with an absolute constant independent of `η`. -/
theorem high_freq_tj_higher_levels
    (hRamare : ∃ C : ℝ, 0 < C ∧
      ∀ (H P Q X T : ℝ) (a b c : ℕ → ℂ),
        1 ≤ H → 2 ≤ P → P ≤ Q → 4 * Q ≤ X → 1 ≤ T → 1 ≤ X →
        (∀ n, ‖a n‖ ≤ 1) → (∀ n, ‖b n‖ ≤ 1) → (∀ n, ‖c n‖ ≤ 1) →
        (∀ (m p : ℕ), p.Prime → P ≤ (p : ℝ) → (p : ℝ) ≤ Q → ¬ p ∣ m →
          a (m * p) = b m * c p) →
        (∫ t in (-T)..T,
            ‖(∑ n ∈ Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊,
                a n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)) -
              ∑ v ∈ mrI H P Q,
                mrQPoly c P Q (v : ℝ) H ((1 : ℂ) + (t : ℂ) * Complex.I) *
                  mrRPoly b P Q (v : ℝ) H X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) ≤
          C * ((T + X) / X) * (mrNoIntervalPrimeSum a P Q X + 1 / H + 1 / P + Q / X)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ η : ℝ, 0 < η → η < 1 / 6 →
        ∃ X_min : ℝ, 1 < X_min ∧
          ∀ (X₀ X T : ℝ) (P Q : ℕ → ℝ) (J : ℕ) (f : ℕ → ℂ) (t₁ : ℝ),
            ValidIntervals η X₀ P Q J →
            Real.sqrt X ≤ X₀ → X₀ ≤ X → X_min ≤ X →
            1 ≤ T → T ≤ X / 2 →
            IsCompletelyMultiplicative f →
            (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) →
            |t₁| ≤ X →
            (∀ u : ℝ, |u| ≤ X → primeDist f t₁ X ≤ primeDist f u X) →
            (∫ t in (-T)..T,
                ∑ j ∈ Finset.Icc 2 J,
                  if t ∈ mrTjSet f P Q η j ∧ t ∈ highFreqT1 f t₁ X then
                    ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2
                  else 0) ≤
              C * (T / (X / Q 1) + 1) *
                (Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η) +
                  Real.log X ^ (-(1 / 50 : ℝ))) := by
  obtain ⟨C_R, hCR_pos, hR⟩ := hRamare
  obtain ⟨C_M, hCM_pos, hM⟩ := momentComputation
  obtain ⟨C_MV, hCMV_pos, hMV⟩ := dirichlet_mean_value
  refine ⟨max (48 * C_MV) (20 * C_R + 10000 * C_M), by positivity, ?_⟩
  intro η hη0 hη6
  refine ⟨Real.exp 10000, by linarith [Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 10000)], ?_⟩
  intro X₀ X T P Q J f t₁ hVal hSqrtX hX₀X hXmin hT1 hTX hfMult hfBound _ht₁ _hMin
  have hlogX_ge : 10000 ≤ Real.log X := by
    rw [← Real.log_exp 10000]
    exact Real.log_le_log (Real.exp_pos _) hXmin
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos 10000) hXmin
  have hX_ge4 : 4 ≤ X := by
    have h1 : (1 : ℝ) + 10000 ≤ Real.exp 10000 := by linarith [Real.add_one_le_exp (10000 : ℝ)]
    linarith
  have hX₀_pos : 0 < X₀ := lt_of_lt_of_le (Real.sqrt_pos.mpr hX_pos) hSqrtX
  have hlogX₀_le : Real.log X₀ ≤ Real.log X := Real.log_le_log hX₀_pos hX₀X
  have hP1_gt10 : 10 < P 1 := hVal.P_one_gt
  have hP1_lt_Q1 : P 1 < Q 1 := hVal.P_lt_Q 1 le_rfl
  have hQ1_gt10 : 10 < Q 1 := lt_trans hP1_gt10 hP1_lt_Q1
  have hlogQ1_gt : (9 : ℝ) / 4 < Real.log (Q 1) :=
    lt_trans log_ten_gt (Real.log_lt_log (by norm_num) hQ1_gt10)
  have hlogQ1_pos : 0 < Real.log (Q 1) := by linarith
  have hP1_pos : 0 < P 1 := by linarith
  have hQ1_pos : 0 < Q 1 := by linarith
  have hRHS_factor_ge1 : 1 ≤ T / (X / Q 1) + 1 := by
    have : 0 ≤ T / (X / Q 1) := by positivity
    linarith
  have hlogX_rpow_pos : 0 < Real.log X ^ (-(1 / 50 : ℝ)) :=
    Real.rpow_pos_of_pos (by linarith) _
  have hH1_pos : 0 < mrH (P 1) (Q 1) η 1 := by unfold mrH; positivity
  have hH1_inv : 1 / mrH (P 1) (Q 1) η 1 =
      Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η) := by
    unfold mrH; simp only [Nat.cast_one, one_pow, one_mul, one_div, inv_div]
  have hC_ge1 : 48 * C_MV ≤ max (48 * C_MV) (20 * C_R + 10000 * C_M) := le_max_left _ _
  have hC_ge2 : 20 * C_R + 10000 * C_M ≤ max (48 * C_MV) (20 * C_R + 10000 * C_M) := le_max_right _ _
  -- Case split on mrH (P 1) (Q 1) η 1 ≤ 2 vs > 2
  by_cases hH1_small : mrH (P 1) (Q 1) η 1 ≤ 2
  · have hdisj : ∀ t : ℝ,
        (∑ j ∈ Finset.Icc 2 J,
          if t ∈ mrTjSet f P Q η j ∧ t ∈ highFreqT1 f t₁ X then
            ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2
          else 0) ≤
        ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2 := by
      intro t
      by_cases hex : ∃ j ∈ Finset.Icc 2 J, t ∈ mrTjSet f P Q η j ∧ t ∈ highFreqT1 f t₁ X
      · obtain ⟨j₀, hj₀, hmem₀⟩ := hex
        have huniq : ∀ j ∈ Finset.Icc 2 J, j ≠ j₀ →
            ¬ (t ∈ mrTjSet f P Q η j ∧ t ∈ highFreqT1 f t₁ X) := by
          intro j hj hne hmem
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · obtain ⟨v, hv, hltv⟩ := hmem₀.1.2 j
              (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hj).1; omega, by omega⟩)
            have hlev := hmem.1.1 v hv
            linarith
          · obtain ⟨v, hv, hltv⟩ := hmem.1.2 j₀
              (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hj₀).1; omega, by omega⟩)
            have hlev := hmem₀.1.1 v hv
            linarith
        rw [Finset.sum_eq_single j₀]
        · rw [if_pos hmem₀]
        · intro j hj hne; rw [if_neg (huniq j hj hne)]
        · intro hnot; exact absurd hj₀ hnot
      · push_neg at hex
        have : ∀ j ∈ Finset.Icc 2 J,
            (if t ∈ mrTjSet f P Q η j ∧ t ∈ highFreqT1 f t₁ X then
              ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2
            else 0) = 0 := fun j hj => if_neg (fun h => hex j hj h.1 h.2)
        rw [Finset.sum_eq_zero this]
        positivity
    have hint_lhs : IntervalIntegrable (fun t : ℝ =>
        ∑ j ∈ Finset.Icc 2 J,
          if t ∈ mrTjSet f P Q η j ∧ t ∈ highFreqT1 f t₁ X then
            ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2
          else 0) volume (-T) T := by
      let g : ℕ → ℝ → ℝ := fun j t =>
        if t ∈ mrTjSet f P Q η j ∧ t ∈ highFreqT1 f t₁ X then
          ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2
        else 0
      change IntervalIntegrable (fun t : ℝ => ∑ j ∈ Finset.Icc 2 J, g j t) volume (-T) T
      exact intervalIntegrable_finset_sum_hl (Finset.Icc 2 J) g (-T) T fun j _ =>
        intervalIntegrable_tj_hl P Q J f η t₁ X T j
    have hint_rhs : IntervalIntegrable (fun t : ℝ =>
        ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2) volume (-T) T :=
      ((continuous_dirPolyTypical_line P Q J f X).norm.pow 2).intervalIntegrable (-T) T
    have hle_int := intervalIntegral.integral_mono_on (by linarith : -T ≤ T) hint_lhs hint_rhs
      (fun t _ => hdisj t)
    have hmv_le := dirPolyTypical_mean_value_le hCMV_pos hMV P Q J f X T hX_ge4 hT1 hTX hfBound
    have hhalf : (1 : ℝ) / 2 ≤ Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η) := by
      rw [← hH1_inv]
      exact one_div_le_one_div_of_le hH1_pos hH1_small
    have hprod_ge : (1 : ℝ) / 2 ≤ (T / (X / Q 1) + 1) *
        (Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η) +
          Real.log X ^ (-(1 / 50 : ℝ))) := by
      calc (1 : ℝ) / 2 = 1 * ((1 : ℝ) / 2) := by ring
        _ ≤ (T / (X / Q 1) + 1) *
              (Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η) +
                Real.log X ^ (-(1 / 50 : ℝ))) :=
          mul_le_mul hRHS_factor_ge1 (by linarith) (by norm_num) (by linarith)
    calc (∫ t in (-T)..T, _) ≤ 24 * C_MV := hle_int.trans hmv_le
      _ = (48 * C_MV) * ((1 : ℝ) / 2) := by ring
      _ ≤ max (48 * C_MV) (20 * C_R + 10000 * C_M) *
            ((T / (X / Q 1) + 1) *
              (Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η) +
                Real.log X ^ (-(1 / 50 : ℝ)))) :=
          mul_le_mul hC_ge1 hprod_ge (by norm_num) (by positivity)
      _ = max (48 * C_MV) (20 * C_R + 10000 * C_M) * (T / (X / Q 1) + 1) *
            (Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η) +
              Real.log X ^ (-(1 / 50 : ℝ))) := by ring
  · -- Case 2: 2 < H₁
    push_neg at hH1_small
    let g : ℕ → ℝ → ℝ := fun j t =>
      if t ∈ mrTjSet f P Q η j ∧ t ∈ highFreqT1 f t₁ X then
        ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2
      else 0
    have hint_sum : (∫ t in (-T)..T, ∑ j ∈ Finset.Icc 2 J, g j t) =
        ∑ j ∈ Finset.Icc 2 J, ∫ t in (-T)..T, g j t :=
      intervalIntegral.integral_finset_sum fun j _ => intervalIntegrable_tj_hl P Q J f η t₁ X T j
    change (∫ t in (-T)..T, ∑ j ∈ Finset.Icc 2 J, g j t) ≤ _
    rw [hint_sum]
    have hper_j : ∀ j ∈ Finset.Icc 2 J,
        (∫ t in (-T)..T,
          if t ∈ mrTjSet f P Q η j ∧ t ∈ highFreqT1 f t₁ X then
            ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2
          else 0) ≤
        (4 * C_R) * (T / (X / Q 1) + 1) *
          ((1 / (j : ℝ) ^ 2) * (Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η)) +
            (1 / (j : ℝ) ^ 2) * (1 / P 1) + Q J / X) +
        (3000 * C_M) * (T / (X / Q 1) + 1) * ((1 / (j : ℝ) ^ 2) * (1 / Q 1)) :=
      fun j hj => higher_level_j_bound hCR_pos hCM_pos hR hM hVal hSqrtX hX₀X hXmin hT1 hTX
        hfMult hfBound hH1_small hj
    have hsum_j := Finset.sum_le_sum hper_j
    -- Bound 1/P 1 and 1/Q 1 by (log Q 1)^{1/3} / P 1^{1/6 - η}
    have h1P1_le : 1 / P 1 ≤ Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η) := by
      have h1 : 1 ≤ Real.log (Q 1) ^ ((1 : ℝ) / 3) :=
        Real.one_le_rpow (by linarith) (by positivity)
      have h2 : (P 1) ^ ((1 : ℝ) / 6 - η) ≤ P 1 := by
        calc (P 1) ^ ((1 : ℝ) / 6 - η) ≤ (P 1) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          _ = P 1 := Real.rpow_one _
      exact div_le_div₀ (by positivity) h1 (Real.rpow_pos_of_pos hP1_pos _) h2
    have h1Q1_le : 1 / Q 1 ≤ Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η) :=
      le_trans (one_div_le_one_div_of_le hP1_pos hP1_lt_Q1.le) h1P1_le
    -- Bound (Finset.Icc 2 J).card * (Q J / X) ≤ (log X)^{-1/50}
    have hJ_bound : (J : ℝ) ≤ Real.sqrt (Real.log X) := by
      have hpow_le : ∀ k : ℕ, 1 ≤ k → (2 : ℝ) ^ (k - 1) ≤ Real.log (Q k) := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => simp; linarith
        | succ m hm ih =>
          have hA2m := hVal.A2 (m + 1) (by omega)
          have hη_le : η / ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 1 := by
            have hm1 : (2 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ m + 1 by omega)
            rw [div_le_one (sq_pos_of_pos (by linarith))]; nlinarith
          have hlogP : 8 * Real.log (Q m) ≤ Real.log (P (m + 1)) := by
            have h1 : 0 ≤ Real.log ((m + 1 : ℕ) : ℝ) :=
              Real.log_nonneg (by exact_mod_cast (show 1 ≤ m + 1 by omega))
            have hPm : 10 < P (m + 1) :=
              lt_of_lt_of_le hP1_gt10 ((validIntervals_mono hVal).1 1 (m + 1) le_rfl (by omega))
            have hlogP_nn : 0 ≤ Real.log (P (m + 1)) := Real.log_nonneg (by linarith)
            simp only [Nat.add_sub_cancel] at hA2m
            nlinarith
          have hPQm : Real.log (P (m + 1)) ≤ Real.log (Q (m + 1)) := by
            have hPm : 10 < P (m + 1) :=
              lt_of_lt_of_le hP1_gt10 ((validIntervals_mono hVal).1 1 (m + 1) le_rfl (by omega))
            exact Real.log_le_log (by linarith) (hVal.P_lt_Q (m + 1) (by omega)).le
          have hstep : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
            have : m = (m - 1) + 1 := by omega
            conv_lhs => rw [this, pow_succ']
          have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (m - 1) := by positivity
          simp only [Nat.add_sub_cancel]
          linarith
      have hJ_le_pow : (J : ℝ) ≤ (2 : ℝ) ^ (J - 1) := by
        have hnat : J ≤ 2 ^ (J - 1) := by
          have hgen : ∀ n : ℕ, 1 ≤ n → n ≤ 2 ^ (n - 1) := by
            intro n hn
            induction n, hn using Nat.le_induction with
            | base => simp
            | succ m hm ih =>
              simp only [Nat.add_sub_cancel]
              have hpow_eq : 2 ^ m = 2 * 2 ^ (m - 1) := by
                have : m = (m - 1) + 1 := by omega
                conv_lhs => rw [this, pow_succ']
              have hpos : 1 ≤ 2 ^ (m - 1) := Nat.one_le_pow _ _ (by norm_num)
              rw [hpow_eq, two_mul]
              exact Nat.add_le_add ih hpos
          exact hgen J hVal.J_one_le
        exact_mod_cast hnat
      have hlogQJ : Real.log (Q J) ≤ Real.sqrt (Real.log X) := by
        have h1 : Real.log (Q J) ≤ Real.sqrt (Real.log X₀) := by
          rw [← Real.log_exp (Real.sqrt (Real.log X₀))]
          have hQJ_pos : 0 < Q J :=
            lt_of_lt_of_le (by linarith : (0 : ℝ) < Q 1) ((validIntervals_mono hVal).2.1 1 J le_rfl hVal.J_one_le)
          exact Real.log_le_log hQJ_pos hVal.Q_J_le
        exact h1.trans (Real.sqrt_le_sqrt hlogX₀_le)
      exact hJ_le_pow.trans ((hpow_le J hVal.J_one_le).trans hlogQJ)
    have hQJ_nn : 0 ≤ Q J :=
      (lt_of_lt_of_le (by linarith : (0 : ℝ) < Q 1)
        ((validIntervals_mono hVal).2.1 1 J le_rfl hVal.J_one_le)).le
    have hJQX_le : ((Finset.Icc 2 J).card : ℝ) * (Q J / X) ≤ Real.log X ^ (-(1 / 50 : ℝ)) := by
      have hcard_le : ((Finset.Icc 2 J).card : ℝ) ≤ (J : ℝ) := by
        have : (Finset.Icc 2 J).card ≤ J := by rw [Nat.card_Icc]; omega
        exact_mod_cast this
      have hQJ_exp : Q J ≤ Real.exp (Real.sqrt (Real.log X)) :=
        hVal.Q_J_le.trans (Real.exp_le_exp.mpr (Real.sqrt_le_sqrt hlogX₀_le))
      have hJ_exp : (J : ℝ) ≤ Real.exp (Real.sqrt (Real.log X)) :=
        hJ_bound.trans (by linarith [Real.add_one_le_exp (Real.sqrt (Real.log X))])
      have hprod : (J : ℝ) * Q J ≤ Real.exp (Real.log X / 50) := by
        have hsqrt_le : Real.sqrt (Real.log X) ≤ Real.log X / 100 := by
          rw [Real.sqrt_le_iff]; exact ⟨by positivity, by nlinarith⟩
        calc (J : ℝ) * Q J ≤ Real.exp (Real.sqrt (Real.log X)) * Real.exp (Real.sqrt (Real.log X)) :=
              mul_le_mul hJ_exp hQJ_exp hQJ_nn (Real.exp_pos _).le
          _ = Real.exp (2 * Real.sqrt (Real.log X)) := by rw [← Real.exp_add]; ring_nf
          _ ≤ Real.exp (Real.log X / 50) := Real.exp_le_exp.mpr (by linarith)
      have hX_rpow : Real.exp (Real.log X / 50) = X ^ ((1 : ℝ) / 50) := by
        rw [Real.rpow_def_of_pos hX_pos]; ring_nf
      have hlogX_le_X : Real.log X ≤ X ^ (49 : ℝ) := by
        have h1 : Real.log X ≤ X := by linarith [Real.log_le_sub_one_of_pos hX_pos]
        calc Real.log X ≤ X := h1
          _ = X ^ (1 : ℝ) := (Real.rpow_one X).symm
          _ ≤ X ^ (49 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have hfinal : X ^ ((1 : ℝ) / 50) / X ≤ Real.log X ^ (-(1 / 50 : ℝ)) := by
        rw [Real.rpow_neg (by linarith : 0 ≤ Real.log X), div_le_iff₀ hX_pos]
        have h1 : Real.log X ^ ((1 : ℝ) / 50) ≤ X ^ ((49 : ℝ) / 50) := by
          have := Real.rpow_le_rpow (by linarith : 0 ≤ Real.log X) hlogX_le_X (by positivity : (0 : ℝ) ≤ 1 / 50)
          have h49 : (49 : ℝ) * ((1 : ℝ) / 50) = (49 : ℝ) / 50 := by norm_num
          rwa [← Real.rpow_mul hX_pos.le, h49] at this
        have h2 : X ^ ((1 : ℝ) / 50) * Real.log X ^ ((1 : ℝ) / 50) ≤ X := by
          calc X ^ ((1 : ℝ) / 50) * Real.log X ^ ((1 : ℝ) / 50)
              ≤ X ^ ((1 : ℝ) / 50) * X ^ ((49 : ℝ) / 50) :=
                mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hX_pos.le _)
            _ = X ^ ((1 : ℝ) / 50 + (49 : ℝ) / 50) := (Real.rpow_add hX_pos _ _).symm
            _ = X := by norm_num
        rw [inv_mul_eq_div, le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _)]
        exact h2
      calc ((Finset.Icc 2 J).card : ℝ) * (Q J / X)
          ≤ (J : ℝ) * (Q J / X) := mul_le_mul_of_nonneg_right hcard_le (div_nonneg hQJ_nn hX_pos.le)
        _ = ((J : ℝ) * Q J) / X := by ring
        _ ≤ Real.exp (Real.log X / 50) / X := div_le_div_of_nonneg_right hprod hX_pos.le
        _ = X ^ ((1 : ℝ) / 50) / X := by rw [hX_rpow]
        _ ≤ Real.log X ^ (-(1 / 50 : ℝ)) := hfinal
    -- Sum over j ∈ Icc 2 J and collect
    set A := Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η)
    set B := Real.log X ^ (-(1 / 50 : ℝ))
    set F := T / (X / Q 1) + 1
    have hA_nn : 0 ≤ A := by positivity
    have hB_nn : 0 ≤ B := hlogX_rpow_pos.le
    have hF_nn : 0 ≤ F := by linarith
    have hsum_simp :
        (∑ j ∈ Finset.Icc 2 J,
          ((4 * C_R) * F * ((1 / (j : ℝ) ^ 2) * A + (1 / (j : ℝ) ^ 2) * (1 / P 1) + Q J / X) +
           (3000 * C_M) * F * ((1 / (j : ℝ) ^ 2) * (1 / Q 1)))) ≤
        (20 * C_R + 10000 * C_M) * F * (A + B) := by
      have hterm_le : ∀ j ∈ Finset.Icc 2 J,
          (4 * C_R) * F * ((1 / (j : ℝ) ^ 2) * A + (1 / (j : ℝ) ^ 2) * (1 / P 1) + Q J / X) +
          (3000 * C_M) * F * ((1 / (j : ℝ) ^ 2) * (1 / Q 1)) ≤
          ((8 * C_R + 3000 * C_M) * F * A) * (1 / (j : ℝ) ^ 2) + (4 * C_R * F) * (Q J / X) := by
        intro j _
        have h1 : (1 / (j : ℝ) ^ 2) * (1 / P 1) ≤ (1 / (j : ℝ) ^ 2) * A :=
          mul_le_mul_of_nonneg_left h1P1_le (by positivity)
        have h2 : (1 / (j : ℝ) ^ 2) * (1 / Q 1) ≤ (1 / (j : ℝ) ^ 2) * A :=
          mul_le_mul_of_nonneg_left h1Q1_le (by positivity)
        have h1' := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * C_R * F)
        have h2' := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 3000 * C_M * F)
        linarith only [h1', h2']
      have h1 := Finset.sum_le_sum hterm_le
      have hrhs_eq :
          (∑ j ∈ Finset.Icc 2 J,
            (((8 * C_R + 3000 * C_M) * F * A) * (1 / (j : ℝ) ^ 2) + (4 * C_R * F) * (Q J / X))) =
          ((8 * C_R + 3000 * C_M) * F * A) * (∑ j ∈ Finset.Icc 2 J, (1 : ℝ) / (j : ℝ) ^ 2) +
          (4 * C_R * F) * (((Finset.Icc 2 J).card : ℝ) * (Q J / X)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      rw [hrhs_eq] at h1
      have hinv2 := sum_inv_sq_from_two J
      have h2 : ((8 * C_R + 3000 * C_M) * F * A) * (∑ j ∈ Finset.Icc 2 J, (1 : ℝ) / (j : ℝ) ^ 2) ≤
          ((8 * C_R + 3000 * C_M) * F * A) * 2 :=
        mul_le_mul_of_nonneg_left hinv2 (by positivity)
      have h3 : (4 * C_R * F) * (((Finset.Icc 2 J).card : ℝ) * (Q J / X)) ≤
          (4 * C_R * F) * B :=
        mul_le_mul_of_nonneg_left hJQX_le (by positivity)
      have hFA_nn : 0 ≤ F * A := mul_nonneg hF_nn hA_nn
      have hFB_nn : 0 ≤ F * B := mul_nonneg hF_nn hB_nn
      have h4 : ((8 * C_R + 3000 * C_M) * F * A) * 2 + (4 * C_R * F) * B ≤
          (20 * C_R + 10000 * C_M) * F * (A + B) := by
        have hc1 : 0 ≤ C_R * (F * A) := mul_nonneg hCR_pos.le hFA_nn
        have hc2 : 0 ≤ C_M * (F * A) := mul_nonneg hCM_pos.le hFA_nn
        have hc3 : 0 ≤ C_R * (F * B) := mul_nonneg hCR_pos.le hFB_nn
        have hc4 : 0 ≤ C_M * (F * B) := mul_nonneg hCM_pos.le hFB_nn
        linarith only [hc1, hc2, hc3, hc4]
      exact (h1.trans (add_le_add h2 h3)).trans h4
    have hfinal : (20 * C_R + 10000 * C_M) * F * (A + B) ≤
        max (48 * C_MV) (20 * C_R + 10000 * C_M) * F * (A + B) := by
      have hAB_nn : 0 ≤ F * (A + B) := mul_nonneg hF_nn (by linarith)
      rw [mul_assoc (20 * C_R + 10000 * C_M), mul_assoc (max _ _)]
      exact mul_le_mul_of_nonneg_right hC_ge2 hAB_nn
    exact (hsum_j.trans hsum_simp).trans hfinal

/-! ### Higher-level bound at `η' = 2/13` under `ValidIntervals η` (`2/13 < η < 1/6`) -/

private lemma higher_level_vw_bound_2_13
    {C_M : ℝ} (hCM_pos : 0 < C_M)
    (hM : ∀ (Y₁ Y₂ X T : ℝ) (a c : ℕ → ℂ),
        2 ≤ Y₁ → Y₁ ≤ Y₂ → 1 ≤ X → 1 ≤ T →
        (∀ n, ‖a n‖ ≤ 1) → (∀ n, ‖c n‖ ≤ 1) →
        (∫ t in (-T)..T,
            ‖(mrPrimeDyadicPoly c Y₁ t) ^ (mrMomentL Y₁ Y₂) *
                mrDenseDyadicPoly a X Y₂ t‖ ^ 2) ≤
          C_M * (T / X + (2 : ℝ) ^ (mrMomentL Y₁ Y₂) * Y₁) *
            (Nat.factorial (mrMomentL Y₁ Y₂ + 1) : ℝ) ^ 2)
    {η X T : ℝ} {P Q : ℕ → ℝ} {j : ℕ} {Hj Hj1 : ℝ}
    {a_v : ℕ → ℂ} {c_w : ℕ → ℕ → ℂ}
    (hη_lo : (2 : ℝ) / 13 < η) (hη6 : η < 1 / 6)
    (hj2 : 2 ≤ j) (hj_pos : (0 : ℝ) < (j : ℝ)) (hj_ge2 : (2 : ℝ) ≤ (j : ℝ))
    (hj1_ge1 : 1 ≤ j - 1) (hj1_cast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1)
    (hX_pos : 0 < X) (hX_ge1 : 1 ≤ X) (hT1 : 1 ≤ T)
    (hQ1_gt10 : 10 < Q 1) (hPj1_gt10 : 10 < P (j - 1)) (hPj1_lt_Qj1 : P (j - 1) < Q (j - 1))
    (hlogPj1_gt : (9 : ℝ) / 4 < Real.log (P (j - 1)))
    (hlogQj1_gt : (9 : ℝ) / 4 < Real.log (Q (j - 1)))
    (hHj_ge2 : 2 ≤ Hj) (hHj1_ge2 : 2 ≤ Hj1)
    (hA1 : Real.log (Real.log (Q j)) / (Real.log (P (j - 1)) - 1) ≤ η / (4 * (j : ℝ) ^ 2))
    (hA2 : 8 * Real.log (Q (j - 1)) + 16 * Real.log (j : ℝ) ≤ (η / (j : ℝ) ^ 2) * Real.log (P j))
    (hlogPj_ge_432 : 432 ≤ Real.log (P j))
    (hlogQj_gt_432 : 432 < Real.log (Q j))
    (hloglogQj_gt5 : 5 < Real.log (Real.log (Q j)))
    (hav_bd : ∀ n, ‖a_v n‖ ≤ 1) (hcw_bd : ∀ w n, ‖c_w w n‖ ≤ 1)
    {v w : ℕ} (hv : v ∈ mrI Hj (P j) (Q j)) (hw : w ∈ mrI Hj1 (P (j - 1)) (Q (j - 1))) :
    Real.exp (-(2 * mrAlpha ((2 : ℝ) / 13) j * ((v : ℝ) / Hj))) *
      (Real.exp (2 * (mrMomentL (Real.exp ((w : ℝ) / Hj1)) (Real.exp ((v : ℝ) / Hj)) : ℝ) *
          mrAlpha ((2 : ℝ) / 13) (j - 1) * ((w : ℝ) / Hj1)) *
        ∫ t in (-T)..T,
          ‖(mrPrimeDyadicPoly (c_w w) (Real.exp ((w : ℝ) / Hj1)) t) ^
              (mrMomentL (Real.exp ((w : ℝ) / Hj1)) (Real.exp ((v : ℝ) / Hj))) *
            mrDenseDyadicPoly a_v X (Real.exp ((v : ℝ) / Hj)) t‖ ^ 2) ≤
      2 * C_M * (T / (X / Q 1) + 1) *
        Real.exp (-(37 / 100) * (η / (j : ℝ) ^ 2) * Real.log (P j) +
          (53 / 40) * Real.log (Q (j - 1)) + 1) := by
  have hη0 : 0 < η := by linarith
  set Y₁ : ℝ := Real.exp ((w : ℝ) / Hj1)
  set Y₂ : ℝ := Real.exp ((v : ℝ) / Hj)
  set ℓ : ℕ := mrMomentL Y₁ Y₂
  have hlogY1 : Real.log Y₁ = (w : ℝ) / Hj1 := Real.log_exp _
  have hlogY2 : Real.log Y₂ = (v : ℝ) / Hj := Real.log_exp _
  have hlogY1_lo : Real.log (P (j - 1)) - 1 ≤ Real.log Y₁ := by
    rw [hlogY1]
    have h1 : Hj1 * Real.log (P (j - 1)) - 1 < (w : ℝ) := by
      have hfl := Nat.lt_floor_add_one (Hj1 * Real.log (P (j - 1)))
      have hw1 : (⌊Hj1 * Real.log (P (j - 1))⌋₊ : ℝ) ≤ (w : ℝ) :=
        Nat.cast_le.mpr (Finset.mem_Icc.mp hw).1
      linarith
    rw [le_div_iff₀ (by linarith only [hHj1_ge2])]
    nlinarith only [h1, hHj1_ge2]
  have hlogY1_pos : (5 : ℝ) / 4 < Real.log Y₁ := by linarith only [hlogY1_lo, hlogPj1_gt]
  have hlogY1_gt0 : 0 < Real.log Y₁ := by linarith only [hlogY1_pos]
  have hlogY1_hi : Real.log Y₁ ≤ Real.log (Q (j - 1)) := by
    rw [hlogY1, div_le_iff₀ (by linarith only [hHj1_ge2])]
    have h1 : (w : ℝ) ≤ Hj1 * Real.log (Q (j - 1)) :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hw).2).trans (Nat.floor_le (by positivity))
    linarith only [h1]
  have hlogY2_lo : Real.log (P j) - 1 ≤ Real.log Y₂ := by
    rw [hlogY2]
    have h1 : Hj * Real.log (P j) - 1 < (v : ℝ) := by
      have hfl := Nat.lt_floor_add_one (Hj * Real.log (P j))
      have hv1 : (⌊Hj * Real.log (P j)⌋₊ : ℝ) ≤ (v : ℝ) :=
        Nat.cast_le.mpr (Finset.mem_Icc.mp hv).1
      linarith only [hfl, hv1]
    rw [le_div_iff₀ (by linarith only [hHj_ge2])]
    nlinarith only [h1, hHj_ge2]
  have hlogY2_hi : Real.log Y₂ ≤ Real.log (Q j) := by
    rw [hlogY2, div_le_iff₀ (by linarith only [hHj_ge2])]
    have h1 : (v : ℝ) ≤ Hj * Real.log (Q j) :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hv).2).trans (Nat.floor_le (by positivity))
    linarith only [h1]
  have hY1_ge2 : 2 ≤ Y₁ := by
    have hle : Real.log 2 ≤ Real.log Y₁ := by
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
      linarith only [hlog2, hlogY1_pos]
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (Real.log Y₁) := Real.exp_le_exp.mpr hle
      _ = Y₁ := Real.exp_log (Real.exp_pos _)
  have hY1_le_Y2 : Y₁ ≤ Y₂ := by
    have hlog_le : Real.log Y₁ ≤ Real.log Y₂ := by
      have h1 : 8 * Real.log (Q (j - 1)) ≤ Real.log (P j) := by
        have hη_le : η / (j : ℝ) ^ 2 ≤ 1 := by
          rw [div_le_one (sq_pos_of_pos hj_pos)]; nlinarith only [hη6, hj_ge2]
        have hlogj_nn : 0 ≤ Real.log (j : ℝ) := Real.log_nonneg (by linarith only [hj_ge2])
        nlinarith only [hA2, hη_le, hlogj_nn, hlogPj_ge_432]
      linarith only [hlogY1_hi, hlogY2_lo, h1, hlogQj1_gt]
    calc Y₁ = Real.exp (Real.log Y₁) := (Real.exp_log (Real.exp_pos _)).symm
      _ ≤ Real.exp (Real.log Y₂) := Real.exp_le_exp.mpr hlog_le
      _ = Y₂ := Real.exp_log (Real.exp_pos _)
  have hM_app := hM Y₁ Y₂ X T a_v (c_w w) hY1_ge2 hY1_le_Y2 hX_ge1 hT1 hav_bd (hcw_bd w)
  have hTX_factor : T / X + (2 : ℝ) ^ ℓ * Y₁ ≤
      2 * (T / (X / Q 1) + 1) * ((2 : ℝ) ^ ℓ * Y₁) := by
    have h2Y_ge1 : 1 ≤ (2 : ℝ) ^ ℓ * Y₁ := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ℓ := one_le_pow₀ (by norm_num)
      nlinarith only [h1, hY1_ge2]
    have hTX_le : T / X ≤ T / (X / Q 1) := by
      rw [div_div_eq_mul_div, div_le_div_iff₀ hX_pos hX_pos]
      exact mul_le_mul_of_nonneg_right (by nlinarith only [hT1, hQ1_gt10]) hX_pos.le
    have hTQ_nn : 0 ≤ T / (X / Q 1) := by positivity
    nlinarith only [h2Y_ge1, hTX_le, hTQ_nn]
  have hℓ_lt : (ℓ : ℝ) < Real.log Y₂ / Real.log Y₁ + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (by linarith only [hlogY2_lo, hlogPj_ge_432]) hlogY1_gt0.le)
  have hℓ_le_P : (ℓ : ℝ) ≤ Real.log Y₂ / (Real.log (P (j - 1)) - 1) + 1 := by
    have hdiv := div_le_div_of_nonneg_left (by linarith only [hlogY2_lo, hlogPj_ge_432] : 0 ≤ Real.log Y₂)
      (by linarith only [hlogPj1_gt] : 0 < Real.log (P (j - 1)) - 1) hlogY1_lo
    linarith only [hℓ_lt, hdiv]
  have hlogℓ1_le : Real.log ((ℓ : ℝ) + 1) ≤ Real.log (Real.log (Q j)) := by
    have hℓ1_le : (ℓ : ℝ) + 1 ≤ Real.log (Q j) := by
      have hdiv : Real.log Y₂ / (Real.log (P (j - 1)) - 1) ≤ Real.log (Q j) / (5 / 4) :=
        div_le_div₀ (by linarith only [hlogQj_gt_432]) hlogY2_hi (by norm_num) (by linarith only [hlogPj1_gt])
      linarith only [hℓ_le_P, hdiv, hlogQj_gt_432]
    exact Real.log_le_log (by positivity) hℓ1_le
  have hfac_exp : (2 : ℝ) ^ ℓ * Y₁ * (Nat.factorial (ℓ + 1) : ℝ) ^ 2 ≤
      Real.exp (2 * ((ℓ : ℝ) + 1) * Real.log ((ℓ : ℝ) + 1) + (ℓ : ℝ) * Real.log 2 + Real.log Y₁) := by
    have hfac1 : (Nat.factorial (ℓ + 1) : ℝ) ≤ ((ℓ : ℝ) + 1) ^ (ℓ + 1) := by
      exact_mod_cast Nat.factorial_le_pow (ℓ + 1)
    have hfac2 : (Nat.factorial (ℓ + 1) : ℝ) ^ 2 ≤ Real.exp (2 * ((ℓ : ℝ) + 1) * Real.log ((ℓ : ℝ) + 1)) := by
      have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hfac1 2
      have hexp : (((ℓ : ℝ) + 1) ^ (ℓ + 1)) ^ 2 =
          Real.exp (2 * ((ℓ : ℝ) + 1) * Real.log ((ℓ : ℝ) + 1)) := by
        rw [← pow_mul, ← Real.exp_log (pow_pos (by positivity : (0 : ℝ) < (ℓ : ℝ) + 1) _), Real.log_pow]
        push_cast; ring_nf
      rwa [hexp] at hsq
    have h2pow : (2 : ℝ) ^ ℓ = Real.exp ((ℓ : ℝ) * Real.log 2) := by
      rw [← Real.exp_log (pow_pos (show (0 : ℝ) < 2 by norm_num) ℓ), Real.log_pow]
    have hY1_eq : Y₁ = Real.exp (Real.log Y₁) := (Real.exp_log (Real.exp_pos _)).symm
    calc (2 : ℝ) ^ ℓ * Y₁ * (Nat.factorial (ℓ + 1) : ℝ) ^ 2
        ≤ (2 : ℝ) ^ ℓ * Y₁ * Real.exp (2 * ((ℓ : ℝ) + 1) * Real.log ((ℓ : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hfac2 (by positivity)
      _ = Real.exp ((ℓ : ℝ) * Real.log 2) * Real.exp (Real.log Y₁) *
            Real.exp (2 * ((ℓ : ℝ) + 1) * Real.log ((ℓ : ℝ) + 1)) := by
          rw [h2pow, ← hY1_eq]
      _ = Real.exp (2 * ((ℓ : ℝ) + 1) * Real.log ((ℓ : ℝ) + 1) + (ℓ : ℝ) * Real.log 2 + Real.log Y₁) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hexp_bound :
      -(2 * mrAlpha ((2 : ℝ) / 13) j * ((v : ℝ) / Hj)) +
      2 * (ℓ : ℝ) * mrAlpha ((2 : ℝ) / 13) (j - 1) * ((w : ℝ) / Hj1) +
      (2 * ((ℓ : ℝ) + 1) * Real.log ((ℓ : ℝ) + 1) + (ℓ : ℝ) * Real.log 2 + Real.log Y₁) ≤
      -(37 / 100) * (η / (j : ℝ) ^ 2) * Real.log (P j) +
        (53 / 40) * Real.log (Q (j - 1)) + 1 := by
    rw [← hlogY2, ← hlogY1]
    have hα1_pos : 0 < mrAlpha ((2 : ℝ) / 13) (j - 1) := by
      unfold mrAlpha
      have h1 : (1 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := by exact_mod_cast hj1_ge1
      have h2 : (1 : ℝ) / (2 * ((j - 1 : ℕ) : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [h1]
      nlinarith only [h2]
    have hα1_le : mrAlpha ((2 : ℝ) / 13) (j - 1) ≤ 1 / 10 := by
      unfold mrAlpha
      have hpos : 0 < (1 : ℝ) / (2 * ((j - 1 : ℕ) : ℝ)) := by positivity
      linarith only [hpos]
    have hα_diff : 2 * (mrAlpha ((2 : ℝ) / 13) (j - 1) - mrAlpha ((2 : ℝ) / 13) j) ≤
        -(12 / 13) * (η / (j : ℝ) ^ 2) := by
      unfold mrAlpha
      have hj1_pos : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < j - 1 by omega)
      have hj1_ne : (j : ℝ) - 1 ≠ 0 := by linarith only [hj_ge2]
      have hdiff : 2 * ((1 / 4 - ((2 : ℝ) / 13) * (1 + 1 / (2 * ((j - 1 : ℕ) : ℝ)))) -
          (1 / 4 - ((2 : ℝ) / 13) * (1 + 1 / (2 * (j : ℝ))))) =
          -(((2 : ℝ) / 13) / ((j : ℝ) * ((j - 1 : ℕ) : ℝ))) := by
        rw [hj1_cast]
        have hstep : 1 / (2 * ((j : ℝ) - 1)) - 1 / (2 * (j : ℝ)) =
            1 / (2 * ((j : ℝ) * ((j : ℝ) - 1))) := by
          field_simp [hj_pos.ne', hj1_ne]; ring
        calc 2 * ((1 / 4 - ((2 : ℝ) / 13) * (1 + 1 / (2 * ((j : ℝ) - 1)))) -
              (1 / 4 - ((2 : ℝ) / 13) * (1 + 1 / (2 * (j : ℝ)))))
            = -((4 : ℝ) / 13) * (1 / (2 * ((j : ℝ) - 1)) - 1 / (2 * (j : ℝ))) := by ring
          _ = -((4 : ℝ) / 13) * (1 / (2 * ((j : ℝ) * ((j : ℝ) - 1)))) := by rw [hstep]
          _ = -(((2 : ℝ) / 13) / ((j : ℝ) * ((j : ℝ) - 1))) := by
            field_simp [hj_pos.ne', hj1_ne]; ring
      rw [hdiff]
      have h1 : (12 / 13) * (η / (j : ℝ) ^ 2) ≤ ((2 : ℝ) / 13) / (j : ℝ) ^ 2 := by
        have hnum : (12 / 13) * η ≤ (2 : ℝ) / 13 := by linarith only [hη6]
        calc (12 / 13) * (η / (j : ℝ) ^ 2) = ((12 / 13) * η) / (j : ℝ) ^ 2 := by ring
          _ ≤ ((2 : ℝ) / 13) / (j : ℝ) ^ 2 := div_le_div_of_nonneg_right hnum (sq_nonneg _)
      have h2 : ((2 : ℝ) / 13) / (j : ℝ) ^ 2 ≤ ((2 : ℝ) / 13) / ((j : ℝ) * ((j - 1 : ℕ) : ℝ)) := by
        apply div_le_div_of_nonneg_left (by norm_num) (mul_pos hj_pos hj1_pos)
        rw [hj1_cast]; nlinarith only [hj_ge2]
      linarith only [h1, h2]
    have hterm_α : -(2 * mrAlpha ((2 : ℝ) / 13) j * Real.log Y₂) +
        2 * (ℓ : ℝ) * mrAlpha ((2 : ℝ) / 13) (j - 1) * Real.log Y₁ ≤
        -(12 / 13) * (η / (j : ℝ) ^ 2) * Real.log Y₂ + (1 / 5) * Real.log (Q (j - 1)) := by
      have h1 : (ℓ : ℝ) * Real.log Y₁ ≤ Real.log Y₂ + Real.log Y₁ := by
        have := mul_le_mul_of_nonneg_right hℓ_lt.le hlogY1_gt0.le
        rwa [add_mul, div_mul_cancel₀ _ hlogY1_gt0.ne', one_mul] at this
      have h2 : 2 * (ℓ : ℝ) * mrAlpha ((2 : ℝ) / 13) (j - 1) * Real.log Y₁ ≤
          2 * mrAlpha ((2 : ℝ) / 13) (j - 1) * Real.log Y₂ +
            2 * mrAlpha ((2 : ℝ) / 13) (j - 1) * Real.log Y₁ := by
        have := mul_le_mul_of_nonneg_left h1 (by linarith only [hα1_pos] : 0 ≤ 2 * mrAlpha ((2 : ℝ) / 13) (j - 1))
        linarith only [this]
      have h3 : 2 * (mrAlpha ((2 : ℝ) / 13) (j - 1) - mrAlpha ((2 : ℝ) / 13) j) * Real.log Y₂ ≤
          -(12 / 13) * (η / (j : ℝ) ^ 2) * Real.log Y₂ :=
        mul_le_mul_of_nonneg_right hα_diff (by linarith only [hlogY2_lo, hlogPj_ge_432])
      have h4 : 2 * mrAlpha ((2 : ℝ) / 13) (j - 1) * Real.log Y₁ ≤ (1 / 5) * Real.log (Q (j - 1)) := by
        nlinarith only [hα1_le, hlogY1_gt0, hlogY1_hi]
      linarith only [h2, h3, h4]
    have hterm_fac : 2 * ((ℓ : ℝ) + 1) * Real.log ((ℓ : ℝ) + 1) + (ℓ : ℝ) * Real.log 2 ≤
        (11 / 20) * (η / (j : ℝ) ^ 2) * Real.log Y₂ + (1 / 8) * Real.log (Q (j - 1)) := by
      have hlog2_le : Real.log 2 ≤ (1 / 5) * Real.log (Real.log (Q j)) := by
        have : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
        linarith only [this, hloglogQj_gt5]
      have h1 : 2 * ((ℓ : ℝ) + 1) * Real.log ((ℓ : ℝ) + 1) + (ℓ : ℝ) * Real.log 2 ≤
          ((11 / 5) * (ℓ : ℝ) + 2) * Real.log (Real.log (Q j)) := by
        have ha := mul_le_mul_of_nonneg_left hlogℓ1_le (by positivity : (0 : ℝ) ≤ 2 * ((ℓ : ℝ) + 1))
        have hb := mul_le_mul_of_nonneg_left hlog2_le (Nat.cast_nonneg (α := ℝ) ℓ)
        linarith only [ha, hb]
      have h2 : ((11 / 5) * (ℓ : ℝ) + 2) * Real.log (Real.log (Q j)) ≤
          (11 / 5) * (Real.log (Real.log (Q j)) / (Real.log (P (j - 1)) - 1)) * Real.log Y₂ +
            (21 / 5) * Real.log (Real.log (Q j)) := by
        have hmul := mul_le_mul_of_nonneg_right hℓ_le_P (by linarith only [hloglogQj_gt5] : 0 ≤ Real.log (Real.log (Q j)))
        have heq : (Real.log Y₂ / (Real.log (P (j - 1)) - 1) + 1) * Real.log (Real.log (Q j)) =
            (Real.log (Real.log (Q j)) / (Real.log (P (j - 1)) - 1)) * Real.log Y₂ +
              Real.log (Real.log (Q j)) := by ring
        linarith only [hmul, heq]
      have h3 : (11 / 5) * (Real.log (Real.log (Q j)) / (Real.log (P (j - 1)) - 1)) * Real.log Y₂ ≤
          (11 / 20) * (η / (j : ℝ) ^ 2) * Real.log Y₂ := by
        have h3a := mul_le_mul_of_nonneg_right hA1 (by linarith only [hlogY2_lo, hlogPj_ge_432] : 0 ≤ Real.log Y₂)
        calc (11 / 5) * (Real.log (Real.log (Q j)) / (Real.log (P (j - 1)) - 1)) * Real.log Y₂
            = (11 / 5) * (Real.log (Real.log (Q j)) / (Real.log (P (j - 1)) - 1) * Real.log Y₂) := by ring
          _ ≤ (11 / 5) * (η / (4 * (j : ℝ) ^ 2) * Real.log Y₂) :=
              mul_le_mul_of_nonneg_left h3a (by norm_num)
          _ = (11 / 20) * (η / (j : ℝ) ^ 2) * Real.log Y₂ := by ring
      have h4 : (21 / 5) * Real.log (Real.log (Q j)) ≤ (1 / 8) * Real.log (Q (j - 1)) := by
        have hA1' : Real.log (Real.log (Q j)) ≤ (η / (4 * (j : ℝ) ^ 2)) * (Real.log (P (j - 1)) - 1) :=
          (div_le_iff₀ (by linarith only [hlogPj1_gt] : 0 < Real.log (P (j - 1)) - 1)).mp hA1
        have hcoeff : (21 / 5) * (η / (4 * (j : ℝ) ^ 2)) ≤ 1 / 8 := by
          have hle : η / (4 * (j : ℝ) ^ 2) ≤ 1 / 96 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hη6, hj_ge2]
          linarith only [hle]
        have hPQ_log : Real.log (P (j - 1)) - 1 ≤ Real.log (Q (j - 1)) := by
          linarith [Real.log_le_log (by linarith only [hPj1_gt10]) hPj1_lt_Qj1.le]
        calc (21 / 5) * Real.log (Real.log (Q j))
            ≤ (21 / 5) * ((η / (4 * (j : ℝ) ^ 2)) * (Real.log (P (j - 1)) - 1)) :=
              mul_le_mul_of_nonneg_left hA1' (by norm_num)
          _ = ((21 / 5) * (η / (4 * (j : ℝ) ^ 2))) * (Real.log (P (j - 1)) - 1) := by ring
          _ ≤ (1 / 8) * (Real.log (P (j - 1)) - 1) :=
              mul_le_mul_of_nonneg_right hcoeff (by linarith only [hlogPj1_gt])
          _ ≤ (1 / 8) * Real.log (Q (j - 1)) :=
              mul_le_mul_of_nonneg_left hPQ_log (by norm_num)
      linarith only [h1, h2, h3, h4]
    have hY2_step : -(97 / 260) * (η / (j : ℝ) ^ 2) * Real.log Y₂ ≤
        -(37 / 100) * (η / (j : ℝ) ^ 2) * Real.log (P j) + 1 := by
      have hterm_nn : 0 ≤ (η / (j : ℝ) ^ 2) * Real.log Y₂ :=
        mul_nonneg (by positivity) (by linarith only [hlogY2_lo, hlogPj_ge_432])
      have h1 : -(97 / 260) * (η / (j : ℝ) ^ 2) * Real.log Y₂ ≤
          -(37 / 100) * (η / (j : ℝ) ^ 2) * Real.log Y₂ := by
        nlinarith only [hterm_nn]
      have hcoeff_nn : 0 ≤ (37 / 100) * (η / (j : ℝ) ^ 2) := by positivity
      have hcoeff_le1 : (37 / 100) * (η / (j : ℝ) ^ 2) ≤ 1 := by
        have hle : η / (j : ℝ) ^ 2 ≤ 1 := by
          rw [div_le_one (sq_pos_of_pos hj_pos)]; nlinarith only [hη6, hj_ge2]
        linarith only [hle]
      nlinarith only [h1, hcoeff_nn, hcoeff_le1, hlogY2_lo]
    linarith only [hterm_α, hterm_fac, hY2_step, hlogY1_hi]
  calc Real.exp (-(2 * mrAlpha ((2 : ℝ) / 13) j * ((v : ℝ) / Hj))) *
        (Real.exp (2 * (ℓ : ℝ) * mrAlpha ((2 : ℝ) / 13) (j - 1) * ((w : ℝ) / Hj1)) *
          ∫ t in (-T)..T, _)
      ≤ Real.exp (-(2 * mrAlpha ((2 : ℝ) / 13) j * ((v : ℝ) / Hj))) *
        (Real.exp (2 * (ℓ : ℝ) * mrAlpha ((2 : ℝ) / 13) (j - 1) * ((w : ℝ) / Hj1)) *
          (C_M * (T / X + (2 : ℝ) ^ ℓ * Y₁) * (Nat.factorial (ℓ + 1) : ℝ) ^ 2)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hM_app (Real.exp_pos _).le) (Real.exp_pos _).le
    _ ≤ Real.exp (-(2 * mrAlpha ((2 : ℝ) / 13) j * ((v : ℝ) / Hj))) *
        (Real.exp (2 * (ℓ : ℝ) * mrAlpha ((2 : ℝ) / 13) (j - 1) * ((w : ℝ) / Hj1)) *
          (C_M * (2 * (T / (X / Q 1) + 1) * ((2 : ℝ) ^ ℓ * Y₁)) *
            (Nat.factorial (ℓ + 1) : ℝ) ^ 2)) := by
        gcongr
    _ = 2 * C_M * (T / (X / Q 1) + 1) *
        (Real.exp (-(2 * mrAlpha ((2 : ℝ) / 13) j * ((v : ℝ) / Hj))) *
         Real.exp (2 * (ℓ : ℝ) * mrAlpha ((2 : ℝ) / 13) (j - 1) * ((w : ℝ) / Hj1)) *
         ((2 : ℝ) ^ ℓ * Y₁ * (Nat.factorial (ℓ + 1) : ℝ) ^ 2)) := by ring
    _ ≤ 2 * C_M * (T / (X / Q 1) + 1) *
        (Real.exp (-(2 * mrAlpha ((2 : ℝ) / 13) j * ((v : ℝ) / Hj))) *
         Real.exp (2 * (ℓ : ℝ) * mrAlpha ((2 : ℝ) / 13) (j - 1) * ((w : ℝ) / Hj1)) *
         Real.exp (2 * ((ℓ : ℝ) + 1) * Real.log ((ℓ : ℝ) + 1) + (ℓ : ℝ) * Real.log 2 + Real.log Y₁)) := by
        gcongr
    _ = 2 * C_M * (T / (X / Q 1) + 1) *
        Real.exp (-(2 * mrAlpha ((2 : ℝ) / 13) j * ((v : ℝ) / Hj)) +
          2 * (ℓ : ℝ) * mrAlpha ((2 : ℝ) / 13) (j - 1) * ((w : ℝ) / Hj1) +
          (2 * ((ℓ : ℝ) + 1) * Real.log ((ℓ : ℝ) + 1) + (ℓ : ℝ) * Real.log 2 + Real.log Y₁)) := by
        rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ 2 * C_M * (T / (X / Q 1) + 1) *
        Real.exp (-(37 / 100) * (η / (j : ℝ) ^ 2) * Real.log (P j) +
          (53 / 40) * Real.log (Q (j - 1)) + 1) := by
        gcongr

private lemma higher_level_final_exp_2_13
    {η X₀ : ℝ} {P Q : ℕ → ℝ} {J j : ℕ}
    (hVal : ValidIntervals η X₀ P Q J)
    (hQ_mono : ∀ a b : ℕ, 1 ≤ a → a ≤ b → Q a ≤ Q b)
    (hη6 : η < 1 / 6)
    (hj2 : 2 ≤ j) (hj_pos : (0 : ℝ) < (j : ℝ))
    (hj1_cast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1)
    (hQ1_gt10 : 10 < Q 1) (hQ1_le_Qj1 : Q 1 ≤ Q (j - 1))
    (hPj1_gt10 : 10 < P (j - 1)) (hPj1_lt_Qj1 : P (j - 1) < Q (j - 1))
    (hlogQ1_gt : (9 : ℝ) / 4 < Real.log (Q 1)) :
    Real.exp (-(13 / 10) * Real.log (Q (j - 1)) + (1 / 10) * Real.log (j : ℝ) + 1) ≤
      12 * ((1 / (j : ℝ) ^ 2) * (1 / Q 1)) := by
  have hexp1_le : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hlogQ1_le : Real.log (Q 1) ≤ Real.log (Q (j - 1)) :=
    Real.log_le_log (by linarith only [hQ1_gt10]) hQ1_le_Qj1
  by_cases hj_eq2 : j = 2
  · subst hj_eq2
    have hlog2_le : Real.log (2 : ℝ) ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    have h1 : -(13 / 10) * Real.log (Q 1) + (1 / 10) * Real.log (2 : ℝ) ≤ -Real.log (Q 1) := by
      linarith only [hlogQ1_gt, hlog2_le]
    have h2 : Real.exp (-(13 / 10) * Real.log (Q (2 - 1)) + (1 / 10) * Real.log (2 : ℝ) + 1) ≤
        Real.exp (-Real.log (Q 1)) * Real.exp 1 := by
      rw [Real.exp_add]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by simpa using h1)) (Real.exp_pos 1).le
    rw [Real.exp_neg, Real.exp_log (by linarith only [hQ1_gt10] : 0 < Q 1), ← one_div] at h2
    have h4 : (1 / Q 1) * Real.exp 1 ≤ 12 * ((1 / (2 : ℝ) ^ 2) * (1 / Q 1)) := by
      have : 12 * ((1 / (2 : ℝ) ^ 2) * (1 / Q 1)) = 3 * (1 / Q 1) := by ring
      rw [this]; nlinarith only [hexp1_le, show 0 ≤ 1 / Q 1 by positivity]
    simpa using h2.trans h4
  · have hj3 : 3 ≤ j := by omega
    have hA2_prev := hVal.A2 (j - 1) (by omega)
    have hlogQj1_ge : 10 * Real.log (j : ℝ) ≤ Real.log (Q (j - 1)) := by
      have hj_le_sq : (j : ℝ) ≤ ((j - 1 : ℕ) : ℝ) ^ 2 := by
        rw [hj1_cast]
        have : (3 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj3
        nlinarith only [this]
      have hlog_cmp : Real.log (j : ℝ) ≤ 2 * Real.log ((j - 1 : ℕ) : ℝ) := by
        have := Real.log_le_log hj_pos hj_le_sq
        rw [Real.log_pow] at this; push_cast at this; exact this
      have hη_le : η / ((j - 1 : ℕ) : ℝ) ^ 2 ≤ 1 / 24 := by
        have : (2 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ j - 1 by omega)
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hη6, this]
      have hlogPj1_ge : 10 * Real.log (j : ℝ) ≤ Real.log (P (j - 1)) := by
        have hlogQ_nn : 0 ≤ Real.log (Q (j - 1 - 1)) := by
          have hQprev : 10 < Q (j - 1 - 1) :=
            lt_of_lt_of_le hQ1_gt10 (hQ_mono 1 (j - 1 - 1) le_rfl (by omega))
          exact Real.log_nonneg (by linarith only [hQprev])
        have hlogPj1_nn : 0 ≤ Real.log (P (j - 1)) := Real.log_nonneg (by linarith only [hPj1_gt10])
        have h1 : 8 * Real.log (j : ℝ) ≤ (1 / 24) * Real.log (P (j - 1)) := by
          have hmul := mul_le_mul_of_nonneg_right hη_le hlogPj1_nn
          linarith only [hA2_prev, hlog_cmp, hlogQ_nn, hmul]
        linarith only [h1, hlogPj1_nn]
      exact hlogPj1_ge.trans (Real.log_le_log (by linarith only [hPj1_gt10]) hPj1_lt_Qj1.le)
    have hlogj_nn : 0 ≤ Real.log (j : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ j by omega))
    have h1 : -(13 / 10) * Real.log (Q (j - 1)) + (1 / 10) * Real.log (j : ℝ) ≤
        -(2 * Real.log (j : ℝ)) + -Real.log (Q 1) := by
      linarith only [hlogQ1_le, hlogQj1_ge, hlogj_nn]
    have h2 : Real.exp (-(13 / 10) * Real.log (Q (j - 1)) + (1 / 10) * Real.log (j : ℝ) + 1) ≤
        Real.exp (-(2 * Real.log (j : ℝ)) + -Real.log (Q 1)) * Real.exp 1 := by
      rw [Real.exp_add]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h1) (Real.exp_pos 1).le
    have h3 : Real.exp (-(2 * Real.log (j : ℝ)) + -Real.log (Q 1)) =
        (1 / (j : ℝ) ^ 2) * (1 / Q 1) := by
      rw [Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log (by linarith only [hQ1_gt10] : 0 < Q 1),
          show 2 * Real.log (j : ℝ) = Real.log ((j : ℝ) ^ 2) from by rw [Real.log_pow]; push_cast; rfl,
          Real.exp_log (sq_pos_of_pos hj_pos), one_div, one_div]
    rw [h3] at h2
    have h4 : ((1 / (j : ℝ) ^ 2) * (1 / Q 1)) * Real.exp 1 ≤
        12 * ((1 / (j : ℝ) ^ 2) * (1 / Q 1)) := by
      nlinarith only [hexp1_le, show 0 ≤ (1 / (j : ℝ) ^ 2) * (1 / Q 1) by positivity]
    exact h2.trans h4

set_option maxHeartbeats 4000000 in
private lemma higher_level_j_bound_2_13
    {C_R C_M : ℝ} (hCR_pos : 0 < C_R) (hCM_pos : 0 < C_M)
    (hR : ∀ (H P Q X T : ℝ) (a b c : ℕ → ℂ),
        1 ≤ H → 2 ≤ P → P ≤ Q → 4 * Q ≤ X → 1 ≤ T → 1 ≤ X →
        (∀ n, ‖a n‖ ≤ 1) → (∀ n, ‖b n‖ ≤ 1) → (∀ n, ‖c n‖ ≤ 1) →
        (∀ (m p : ℕ), p.Prime → P ≤ (p : ℝ) → (p : ℝ) ≤ Q → ¬ p ∣ m →
          a (m * p) = b m * c p) →
        (∫ t in (-T)..T,
            ‖(∑ n ∈ Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊,
                a n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)) -
              ∑ v ∈ mrI H P Q,
                mrQPoly c P Q (v : ℝ) H ((1 : ℂ) + (t : ℂ) * Complex.I) *
                  mrRPoly b P Q (v : ℝ) H X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) ≤
          C_R * ((T + X) / X) * (mrNoIntervalPrimeSum a P Q X + 1 / H + 1 / P + Q / X))
    (hM : ∀ (Y₁ Y₂ X T : ℝ) (a c : ℕ → ℂ),
        2 ≤ Y₁ → Y₁ ≤ Y₂ → 1 ≤ X → 1 ≤ T →
        (∀ n, ‖a n‖ ≤ 1) → (∀ n, ‖c n‖ ≤ 1) →
        (∫ t in (-T)..T,
            ‖(mrPrimeDyadicPoly c Y₁ t) ^ (mrMomentL Y₁ Y₂) *
                mrDenseDyadicPoly a X Y₂ t‖ ^ 2) ≤
          C_M * (T / X + (2 : ℝ) ^ (mrMomentL Y₁ Y₂) * Y₁) *
            (Nat.factorial (mrMomentL Y₁ Y₂ + 1) : ℝ) ^ 2)
    {η X₀ X T : ℝ} {P Q : ℕ → ℝ} {J : ℕ} {f : ℕ → ℂ} {t₁ : ℝ}
    (hη_lo : (2 : ℝ) / 13 < η)
    (hVal : ValidIntervals η X₀ P Q J)
    (hSqrtX : Real.sqrt X ≤ X₀) (hX₀X : X₀ ≤ X) (hXmin : Real.exp 10000 ≤ X)
    (hT1 : 1 ≤ T) (hTX : T ≤ X / 2)
    (hfMult : IsCompletelyMultiplicative f)
    (hfBound : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1)
    (hH1_gt : 2 < mrH (P 1) (Q 1) η 1)
    {j : ℕ} (hj : j ∈ Finset.Icc 2 J) :
    (∫ t in (-T)..T,
        if t ∈ mrTjSet f P Q ((2 : ℝ) / 13) j ∧ t ∈ highFreqT1 f t₁ X then
          ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2
        else 0) ≤
      (4 * C_R) * (T / (X / Q 1) + 1) *
        ((1 / (j : ℝ) ^ 2) * (Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η)) +
          (1 / (j : ℝ) ^ 2) * (1 / P 1) + Q J / X) +
      (3000 * C_M) * (T / (X / Q 1) + 1) * ((1 / (j : ℝ) ^ 2) * (1 / Q 1)) := by
  have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
  have hjJ : j ≤ J := (Finset.mem_Icc.mp hj).2
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  have hj_ge2 : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
  have hj1_ge1 : 1 ≤ j - 1 := by omega
  have hj1_cast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hη0 : 0 < η := hVal.eta_pos
  have hη6 : η < 1 / 6 := hVal.eta_lt
  obtain ⟨hP_mono, hQ_mono, hQP⟩ := validIntervals_mono hVal
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos 10000) hXmin
  have hlogX_ge : 10000 ≤ Real.log X := by
    rw [← Real.log_exp 10000]; exact Real.log_le_log (Real.exp_pos _) hXmin
  have hX₀_pos : 0 < X₀ := lt_of_lt_of_le (Real.sqrt_pos.mpr hX_pos) hSqrtX
  have hlogX₀_le : Real.log X₀ ≤ Real.log X := Real.log_le_log hX₀_pos hX₀X
  have hP1_gt10 : 10 < P 1 := hVal.P_one_gt
  have hP1_lt_Q1 : P 1 < Q 1 := hVal.P_lt_Q 1 le_rfl
  have hQ1_gt10 : 10 < Q 1 := lt_trans hP1_gt10 hP1_lt_Q1
  have hPj_gt10 : 10 < P j := lt_of_lt_of_le hP1_gt10 (hP_mono 1 j le_rfl (by omega))
  have hPj_lt_Qj : P j < Q j := hVal.P_lt_Q j (by omega)
  have hQj_le_QJ : Q j ≤ Q J := hQ_mono j J (by omega) hjJ
  have hPj1_gt10 : 10 < P (j - 1) := lt_of_lt_of_le hP1_gt10 (hP_mono 1 (j - 1) le_rfl hj1_ge1)
  have hPj1_lt_Qj1 : P (j - 1) < Q (j - 1) := hVal.P_lt_Q (j - 1) hj1_ge1
  have hQ1_le_Qj1 : Q 1 ≤ Q (j - 1) := hQ_mono 1 (j - 1) le_rfl hj1_ge1
  have hQj1_gt10 : 10 < Q (j - 1) := lt_of_lt_of_le hQ1_gt10 hQ1_le_Qj1
  have hlogP1_gt : (9 : ℝ) / 4 < Real.log (P 1) :=
    lt_trans log_ten_gt (Real.log_lt_log (by norm_num) hP1_gt10)
  have hlogQ1_gt : (9 : ℝ) / 4 < Real.log (Q 1) :=
    lt_trans log_ten_gt (Real.log_lt_log (by norm_num) hQ1_gt10)
  have hlogPj1_gt : (9 : ℝ) / 4 < Real.log (P (j - 1)) :=
    lt_trans log_ten_gt (Real.log_lt_log (by norm_num) hPj1_gt10)
  have hlogQj1_gt : (9 : ℝ) / 4 < Real.log (Q (j - 1)) :=
    lt_trans log_ten_gt (Real.log_lt_log (by norm_num) hQj1_gt10)
  have h4QJ_le_X : 4 * Q J ≤ X := by
    have hQJ_exp : Q J ≤ Real.exp (Real.sqrt (Real.log X)) :=
      hVal.Q_J_le.trans (Real.exp_le_exp.mpr (Real.sqrt_le_sqrt hlogX₀_le))
    have hsqrt_le : Real.sqrt (Real.log X) ≤ Real.log X / 100 := by
      rw [Real.sqrt_le_iff]; exact ⟨by positivity, by nlinarith⟩
    have h4_le : 4 ≤ Real.exp (Real.log X / 2) :=
      (by linarith : (4 : ℝ) ≤ Real.log X / 2 + 1).trans (Real.add_one_le_exp _)
    have hprod : 4 * Real.exp (Real.sqrt (Real.log X)) ≤
        Real.exp (Real.log X / 2) * Real.exp (Real.log X / 100) :=
      mul_le_mul h4_le (Real.exp_le_exp.mpr hsqrt_le) (Real.exp_pos _).le (Real.exp_pos _).le
    rw [← Real.exp_add] at hprod
    calc 4 * Q J ≤ 4 * Real.exp (Real.sqrt (Real.log X)) := by linarith
      _ ≤ Real.exp (Real.log X / 2 + Real.log X / 100) := hprod
      _ ≤ Real.exp (Real.log X) := Real.exp_le_exp.mpr (by linarith)
      _ = X := Real.exp_log hX_pos
  have h4Qj_le_X : 4 * Q j ≤ X := by linarith
  -- Set up H_1', H_j', H_{j-1}' at η' = 2/13
  set H₁' : ℝ := mrH (P 1) (Q 1) ((2 : ℝ) / 13) 1
  set Hj : ℝ := mrH (P 1) (Q 1) ((2 : ℝ) / 13) j
  set Hj1 : ℝ := mrH (P 1) (Q 1) ((2 : ℝ) / 13) (j - 1)
  have hH1_le_H1' : mrH (P 1) (Q 1) η 1 ≤ H₁' := by
    simp only [H₁', mrH, Nat.cast_one, one_pow, one_mul]
    exact div_le_div_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (by positivity)
  have hH1'_gt : 2 < H₁' := lt_of_lt_of_le hH1_gt hH1_le_H1'
  have hHj_eq : Hj = (j : ℝ) ^ 2 * H₁' := by
    simp only [Hj, H₁', mrH, Nat.cast_one, one_pow, one_mul]; ring
  have hHj1_eq : Hj1 = ((j - 1 : ℕ) : ℝ) ^ 2 * H₁' := by
    simp only [Hj1, H₁', mrH, Nat.cast_one, one_pow, one_mul]; ring
  have hHj_ge2 : 2 ≤ Hj := by
    have : (4 : ℝ) ≤ (j : ℝ) ^ 2 := by nlinarith
    rw [hHj_eq]; nlinarith
  have hHj1_ge2 : 2 ≤ Hj1 := by
    have : (1 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := by exact_mod_cast hj1_ge1
      nlinarith
    rw [hHj1_eq]; nlinarith
  have hH1'_le_Q1 : H₁' ≤ Q (j - 1) ^ ((1 : ℝ) / 60) := by
    have h1 : 1 ≤ Real.log (Q 1) ^ ((1 : ℝ) / 3) :=
      Real.one_le_rpow (by linarith) (by positivity)
    have h2 : H₁' ≤ (P 1) ^ ((1 : ℝ) / 6 - (2 : ℝ) / 13) := by
      simp only [H₁', mrH, Nat.cast_one, one_pow, one_mul]
      exact div_le_self (Real.rpow_nonneg (by linarith) _) h1
    have h3 : (P 1) ^ ((1 : ℝ) / 6 - (2 : ℝ) / 13) ≤ (P 1) ^ ((1 : ℝ) / 60) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h4 : (P 1) ^ ((1 : ℝ) / 60) ≤ Q (j - 1) ^ ((1 : ℝ) / 60) :=
      Real.rpow_le_rpow (by linarith) (le_trans hP1_lt_Q1.le hQ1_le_Qj1) (by positivity)
    linarith
  have hA1 := hVal.A1 j hj2
  have hA2 := hVal.A2 j hj2
  have hlogPj_ge_432 : 432 ≤ Real.log (P j) := by
    have h1 : (η / (j : ℝ) ^ 2) ≤ 1 / 24 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hj_pos) (by norm_num)]; nlinarith
    have h2 : 18 ≤ 8 * Real.log (Q (j - 1)) + 16 * Real.log (j : ℝ) := by
      have : 0 ≤ Real.log (j : ℝ) := Real.log_nonneg (by linarith)
      linarith
    have h3 : 18 ≤ (1 / 24) * Real.log (P j) := by
      have hlogPj_nn : 0 ≤ Real.log (P j) := Real.log_nonneg (by linarith)
      have := mul_le_mul_of_nonneg_right h1 hlogPj_nn
      linarith
    linarith
  have hlogQj_gt_432 : 432 < Real.log (Q j) :=
    lt_of_le_of_lt hlogPj_ge_432 (Real.log_lt_log (by linarith) hPj_lt_Qj)
  have hloglogQj_gt5 : 5 < Real.log (Real.log (Q j)) := by
    have hexp5 : Real.exp 5 < 432 := by
      have h1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
      have h5 : Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h5]
      calc (Real.exp 1) ^ 5 < (2.72 : ℝ) ^ 5 := by gcongr
        _ < 432 := by norm_num
    rw [← Real.log_exp 5]
    exact Real.log_lt_log (Real.exp_pos 5) (lt_trans hexp5 hlogQj_gt_432)
  let a : ℕ → ℂ := fun n => if 1 ≤ n ∧ HasTypicalFactors P Q J n then f n else 0
  let bj : ℕ → ℂ := fun n => if 1 ≤ n ∧ HasTypicalFactorsExcept P Q J j n then f n else 0
  let c : ℕ → ℂ := fun n => if 1 ≤ n then f n else 0
  have ha_bd : ∀ n, ‖a n‖ ≤ 1 := by
    intro n; simp only [a]; split_ifs with h
    · exact hfBound n h.1
    · simp
  have hbj_bd : ∀ n, ‖bj n‖ ≤ 1 := by
    intro n; simp only [bj]; split_ifs with h
    · exact hfBound n h.1
    · simp
  have hc_bd : ∀ n, ‖c n‖ ≤ 1 := by
    intro n; simp only [c]; split_ifs with h
    · exact hfBound n h
    · simp
  have hfac : ∀ (m p : ℕ), p.Prime → P j ≤ (p : ℝ) → (p : ℝ) ≤ Q j → ¬ p ∣ m →
      a (m * p) = bj m * c p := by
    intro m p hp hpP hpQ _hnd
    by_cases hm0 : m = 0
    · subst hm0; simp [a, bj]
    · have hm1 : 1 ≤ m := by omega
      have hp1 : 1 ≤ p := hp.one_le
      have hmp1 : 1 ≤ m * p := Nat.mul_pos hm1 hp1
      have hiff : HasTypicalFactors P Q J (m * p) ↔ HasTypicalFactorsExcept P Q J j m := by
        constructor
        · intro htyp i hi hij
          obtain ⟨q, hq, hqmp, hqP, hqQ⟩ := htyp i hi
          have hqp : q ≠ p := by
            intro hEq; subst hEq
            rcases lt_or_gt_of_ne hij with hlt | hgt
            · have := hQP i j (Finset.mem_Icc.mp hi).1 hlt; linarith
            · have := hQP j i (by omega) hgt; linarith
          rcases hq.dvd_mul.mp hqmp with hqm | hqp_dvd
          · exact ⟨q, hq, hqm, hqP, hqQ⟩
          · exact absurd ((Nat.dvd_prime hp).mp hqp_dvd |>.resolve_left hq.ne_one) hqp
        · intro hex i hi
          by_cases hij : i = j
          · subst hij; exact ⟨p, hp, dvd_mul_left p m, hpP, hpQ⟩
          · obtain ⟨q, hq, hqm, hqP, hqQ⟩ := hex i hi hij
            exact ⟨q, hq, dvd_mul_of_dvd_left hqm p, hqP, hqQ⟩
      simp only [a, bj, c, hmp1, hm1, hp1, true_and, if_pos trivial]
      by_cases hcond : HasTypicalFactorsExcept P Q J j m
      · rw [if_pos (hiff.mpr hcond), if_pos hcond]
        exact hfMult.2 m p hm1 hp1
      · rw [if_neg (fun h => hcond (hiff.mp h)), if_neg hcond, zero_mul]
  have hF_eq : ∀ t : ℝ,
      dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X =
      ∑ n ∈ Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊, a n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I) := by
    intro t
    unfold dirPolyTypical
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := le_trans (Nat.le_floor (by norm_num; linarith)) (Finset.mem_Icc.mp hn).1
    simp only [a, hn1, true_and]; split_ifs <;> simp
  have hQ_eq_c : ∀ (v : ℕ) (t : ℝ),
      mrQPoly c (P j) (Q j) (v : ℝ) Hj ((1 : ℂ) + (t : ℂ) * Complex.I) =
      mrQPoly f (P j) (Q j) (v : ℝ) Hj ((1 : ℂ) + (t : ℂ) * Complex.I) := by
    intro v t; unfold mrQPoly
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp1 : 1 ≤ p := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1; omega
    simp [c, hp1]
  have hno_zero : mrNoIntervalPrimeSum a (P j) (Q j) X = 0 := by
    unfold mrNoIntervalPrimeSum
    refine Finset.sum_eq_zero fun n hn => ?_
    have hno := (Finset.mem_filter.mp hn).2
    have hnot : ¬ HasTypicalFactors P Q J n := by
      intro htyp
      obtain ⟨p, hp, hpn, hpP, hpQ⟩ := htyp j (Finset.mem_Icc.mpr ⟨by omega, hjJ⟩)
      exact hno p hp hpP hpQ hpn
    simp [a, hnot]
  let QR : ℝ → ℂ := fun t =>
    ∑ v ∈ mrI Hj (P j) (Q j),
      mrQPoly c (P j) (Q j) (v : ℝ) Hj ((1 : ℂ) + (t : ℂ) * Complex.I) *
        mrRPoly bj (P j) (Q j) (v : ℝ) Hj X ((1 : ℂ) + (t : ℂ) * Complex.I)
  have hcont_QR : Continuous QR := by
    refine continuous_finset_sum _ fun v _ =>
      (continuous_mrQPoly_hl c (P j) (Q j) (v : ℝ) Hj).mul
        (continuous_mrRPoly_hl bj (P j) (Q j) (v : ℝ) Hj X)
  have hpt_split : ∀ t : ℝ,
      (if t ∈ mrTjSet f P Q ((2 : ℝ) / 13) j ∧ t ∈ highFreqT1 f t₁ X then
        ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2
      else 0) ≤
      2 * ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X - QR t‖ ^ 2 +
      2 * (if t ∈ mrTjSet f P Q ((2 : ℝ) / 13) j then ‖QR t‖ ^ 2 else 0) := by
    intro t
    split_ifs with h1 h2
    · have htri : ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ≤
          ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X - QR t‖ + ‖QR t‖ := by
        simpa [sub_add_cancel] using
          norm_add_le (dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X - QR t) (QR t)
      nlinarith [sq_nonneg (‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X - QR t‖ - ‖QR t‖),
        norm_nonneg (dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X)]
    · exact absurd h1.1 h2
    · positivity
    · positivity
  have hint_err : IntervalIntegrable (fun t : ℝ =>
      2 * ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X - QR t‖ ^ 2) volume (-T) T :=
    (continuous_const.mul
      (((continuous_dirPolyTypical_line P Q J f X).sub hcont_QR).norm.pow 2)).intervalIntegrable (-T) T
  have hint_main : IntervalIntegrable (fun t : ℝ =>
      2 * (if t ∈ mrTjSet f P Q ((2 : ℝ) / 13) j then ‖QR t‖ ^ 2 else 0)) volume (-T) T := by
    have hfun : (fun t : ℝ => 2 * (if t ∈ mrTjSet f P Q ((2 : ℝ) / 13) j then ‖QR t‖ ^ 2 else 0)) =
        (mrTjSet f P Q ((2 : ℝ) / 13) j).indicator (fun t : ℝ => 2 * ‖QR t‖ ^ 2) := by
      funext t; simp [Set.indicator]
    rw [hfun]
    have hcont2 : Continuous fun t : ℝ => 2 * ‖QR t‖ ^ 2 :=
      continuous_const.mul (hcont_QR.norm.pow 2)
    constructor
    · exact (hcont2.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator
        (measurableSet_mrTjSet_hl f P Q ((2 : ℝ) / 13) j)
    · exact (hcont2.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator
        (measurableSet_mrTjSet_hl f P Q ((2 : ℝ) / 13) j)
  have hsplit_int :
      (∫ t in (-T)..T,
        if t ∈ mrTjSet f P Q ((2 : ℝ) / 13) j ∧ t ∈ highFreqT1 f t₁ X then
          ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2
        else 0) ≤
      2 * (∫ t in (-T)..T, ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X - QR t‖ ^ 2) +
      2 * (∫ t in (-T)..T, if t ∈ mrTjSet f P Q ((2 : ℝ) / 13) j then ‖QR t‖ ^ 2 else 0) := by
    have h1 := intervalIntegral.integral_mono_on (by linarith : -T ≤ T)
      (intervalIntegrable_tj_hl P Q J f ((2 : ℝ) / 13) t₁ X T j) (hint_err.add hint_main)
      (fun t _ => hpt_split t)
    rw [intervalIntegral.integral_add hint_err hint_main,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h1
    exact h1
  have herr_bound :
      2 * (∫ t in (-T)..T, ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X - QR t‖ ^ 2) ≤
      (4 * C_R) * (T / (X / Q 1) + 1) *
        ((1 / (j : ℝ) ^ 2) * (Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η)) +
          (1 / (j : ℝ) ^ 2) * (1 / P 1) + Q J / X) := by
    have hR_app := hR Hj (P j) (Q j) X T a bj c
      (by linarith) (by linarith) hPj_lt_Qj.le h4Qj_le_X hT1 (by linarith) ha_bd hbj_bd hc_bd hfac
    have hcongr :
        (∫ t in (-T)..T, ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X - QR t‖ ^ 2) =
        ∫ t in (-T)..T,
          ‖(∑ n ∈ Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊,
              a n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)) -
            ∑ v ∈ mrI Hj (P j) (Q j),
              mrQPoly c (P j) (Q j) (v : ℝ) Hj ((1 : ℂ) + (t : ℂ) * Complex.I) *
                mrRPoly bj (P j) (Q j) (v : ℝ) Hj X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 :=
      intervalIntegral.integral_congr fun t _ => by simp only [hF_eq t, QR]
    rw [hcongr]
    rw [hno_zero, zero_add] at hR_app
    have hTX_le : (T + X) / X ≤ 2 * (T / (X / Q 1) + 1) := by
      have h1 : (T + X) / X ≤ 2 := by rw [div_le_iff₀ hX_pos]; linarith
      have h2 : 1 ≤ T / (X / Q 1) + 1 := by
        have : 0 ≤ T / (X / Q 1) := by positivity
        linarith
      linarith
    have h1Hj : 1 / Hj ≤
        (1 / (j : ℝ) ^ 2) * (Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η)) := by
      rw [hHj_eq]
      have hinv_le : 1 / H₁' ≤ 1 / mrH (P 1) (Q 1) η 1 :=
        one_div_le_one_div_of_le (by linarith : 0 < mrH (P 1) (Q 1) η 1) hH1_le_H1'
      have hinv : 1 / mrH (P 1) (Q 1) η 1 =
          Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η) := by
        simp only [mrH, Nat.cast_one, one_pow, one_mul, one_div, inv_div]
      calc 1 / ((j : ℝ) ^ 2 * H₁') = (1 / (j : ℝ) ^ 2) * (1 / H₁') := by ring
        _ ≤ (1 / (j : ℝ) ^ 2) * (1 / mrH (P 1) (Q 1) η 1) :=
            mul_le_mul_of_nonneg_left hinv_le (by positivity)
        _ = (1 / (j : ℝ) ^ 2) * (Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η)) := by
            rw [hinv]
    have h1Pj : 1 / P j ≤ (1 / (j : ℝ) ^ 2) * (1 / P 1) := by
      have hlog_le : Real.log (P 1) + 2 * Real.log (j : ℝ) ≤ Real.log (P j) := by
        have h1 : Real.log (P 1) ≤ Real.log (Q (j - 1)) :=
          Real.log_le_log (by linarith) (le_trans hP1_lt_Q1.le hQ1_le_Qj1)
        have h2 : 8 * Real.log (Q (j - 1)) + 16 * Real.log (j : ℝ) ≤ Real.log (P j) := by
          have hη_le : η / (j : ℝ) ^ 2 ≤ 1 := by
            rw [div_le_one (sq_pos_of_pos hj_pos)]; nlinarith only [hη6, hj_ge2]
          have hlogPj_nn : 0 ≤ Real.log (P j) := Real.log_nonneg (by linarith only [hPj_gt10])
          nlinarith only [hη_le, hlogPj_nn, hA2]
        have hlogj_nn : 0 ≤ Real.log (j : ℝ) := Real.log_nonneg (by linarith only [hj_ge2])
        linarith only [h1, h2, hlogj_nn, hlogP1_gt]
      have hPj_ge : (j : ℝ) ^ 2 * P 1 ≤ P j := by
        have hlog_eq : Real.log ((j : ℝ) ^ 2 * P 1) = Real.log (P 1) + 2 * Real.log (j : ℝ) := by
          rw [Real.log_mul (sq_pos_of_pos hj_pos).ne' (by linarith), Real.log_pow]; push_cast; ring
        rw [← Real.exp_log (by positivity : 0 < (j : ℝ) ^ 2 * P 1),
            ← Real.exp_log (by linarith : 0 < P j), hlog_eq]
        exact Real.exp_le_exp.mpr hlog_le
      calc 1 / P j ≤ 1 / ((j : ℝ) ^ 2 * P 1) := one_div_le_one_div_of_le (by positivity) hPj_ge
        _ = (1 / (j : ℝ) ^ 2) * (1 / P 1) := by ring
    have hQjX : Q j / X ≤ Q J / X := div_le_div_of_nonneg_right hQj_le_QJ hX_pos.le
    have hsum_le : 1 / Hj + 1 / P j + Q j / X ≤
        (1 / (j : ℝ) ^ 2) * (Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η)) +
          (1 / (j : ℝ) ^ 2) * (1 / P 1) + Q J / X := by
      linarith
    have hPj_pos : 0 < P j := by linarith only [hPj_gt10]
    have hQj_pos : 0 < Q j := by linarith only [hPj_gt10, hPj_lt_Qj]
    have hsum_nn : 0 ≤ 1 / Hj + 1 / P j + Q j / X := by positivity
    calc 2 * (∫ t in (-T)..T, _)
        ≤ 2 * (C_R * ((T + X) / X) * (1 / Hj + 1 / P j + Q j / X)) :=
          mul_le_mul_of_nonneg_left hR_app (by norm_num)
      _ ≤ 2 * (C_R * (2 * (T / (X / Q 1) + 1)) *
            ((1 / (j : ℝ) ^ 2) * (Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η)) +
              (1 / (j : ℝ) ^ 2) * (1 / P 1) + Q J / X)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hTX_le hCR_pos.le) hsum_le hsum_nn (by positivity)
      _ = (4 * C_R) * (T / (X / Q 1) + 1) *
            ((1 / (j : ℝ) ^ 2) * (Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η)) +
              (1 / (j : ℝ) ^ 2) * (1 / P 1) + Q J / X) := by ring
  have hmain_bound :
      2 * (∫ t in (-T)..T, if t ∈ mrTjSet f P Q ((2 : ℝ) / 13) j then ‖QR t‖ ^ 2 else 0) ≤
      (3000 * C_M) * (T / (X / Q 1) + 1) * ((1 / (j : ℝ) ^ 2) * (1 / Q 1)) := by
    let Ij := mrI Hj (P j) (Q j)
    let Ij1 := mrI Hj1 (P (j - 1)) (Q (j - 1))
    let c_w : ℕ → ℕ → ℂ := fun w p =>
      if P (j - 1) ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q (j - 1) ∧
        (p : ℝ) < Real.exp (((w : ℝ) + 1) / Hj1) then f p else 0
    let a_v : ℕ → ℂ := fun m => bj m / ((countPrimesIn (P j) (Q j) m : ℂ) + 1)
    have hcw_bd : ∀ w n, ‖c_w w n‖ ≤ 1 := by
      intro w n; simp only [c_w]; split_ifs with h
      · exact hfBound n (by
          have : (2 : ℝ) < (n : ℝ) := by linarith
          exact_mod_cast (show (1 : ℝ) ≤ (n : ℝ) by linarith))
      · simp
    have hav_bd : ∀ n, ‖a_v n‖ ≤ 1 := by
      intro n
      simp only [a_v, norm_div]
      have hden : ‖(countPrimesIn (P j) (Q j) n : ℂ) + 1‖ = (countPrimesIn (P j) (Q j) n : ℝ) + 1 := by
        rw [← Nat.cast_one, ← Nat.cast_add, Complex.norm_natCast, Nat.cast_add, Nat.cast_one]
      rw [hden]
      exact (div_le_one (by positivity)).mpr (le_trans (hbj_bd n) (by linarith [Nat.cast_nonneg (α := ℝ) (countPrimesIn (P j) (Q j) n)]))
    have hexp_half : Real.exp (1 / Hj1) ≤ 2 := by
      have h1 : 1 / Hj1 ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by linarith only [hHj1_ge2]) (by norm_num)]
        linarith only [hHj1_ge2]
      calc Real.exp (1 / Hj1) ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr h1
        _ ≤ 2 := by
            have hsq : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
            have hlt : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
            nlinarith only [hsq, hlt, Real.exp_pos (1 / 2)]
    have hQw_eq : ∀ w ∈ Ij1, ∀ t : ℝ,
        mrQPoly f (P (j - 1)) (Q (j - 1)) (w : ℝ) Hj1 ((1 : ℂ) + (t : ℂ) * Complex.I) =
        mrPrimeDyadicPoly (c_w w) (Real.exp ((w : ℝ) / Hj1)) t := by
      intro w _hw t
      set Y₁ : ℝ := Real.exp ((w : ℝ) / Hj1)
      unfold mrQPoly mrPrimeDyadicPoly
      let S₁ : Finset ℕ := (Finset.Icc 2 ⌊Q (j - 1)⌋₊).filter
        (fun p : ℕ => Nat.Prime p ∧ P (j - 1) ≤ (p : ℝ) ∧
          Y₁ ≤ (p : ℝ) ∧ (p : ℝ) < Real.exp (((w : ℝ) + 1) / Hj1))
      let S₂ : Finset ℕ := (Finset.Icc 2 ⌊2 * Y₁⌋₊).filter
        (fun p : ℕ => Nat.Prime p ∧ Y₁ ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * Y₁)
      have hsub : S₁ ⊆ S₂ := by
        intro p hp
        have hp' := Finset.mem_filter.mp hp
        have hp_le2Y : (p : ℝ) ≤ 2 * Y₁ := by
          have : Real.exp (((w : ℝ) + 1) / Hj1) = Y₁ * Real.exp (1 / Hj1) := by
            rw [add_div, Real.exp_add]
          nlinarith only [hp'.2.2.2.2, this, hexp_half, Real.exp_pos ((w : ℝ) / Hj1)]
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hp'.1).1, Nat.le_floor hp_le2Y⟩,
          hp'.2.1, hp'.2.2.2.1, hp_le2Y⟩
      have hS1_eq : ∑ p ∈ S₁, f p / (p : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I) =
          ∑ p ∈ S₁, c_w w p / (p : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have hp' := Finset.mem_filter.mp hp
        have hpQ : (p : ℝ) ≤ Q (j - 1) :=
          (Nat.cast_le.mpr (Finset.mem_Icc.mp hp'.1).2).trans
            (Nat.floor_le (by linarith only [hQj1_gt10]))
        dsimp only [c_w]; rw [if_pos ⟨hp'.2.2.1, hpQ, hp'.2.2.2.2⟩]
      have hS1_S2 : ∑ p ∈ S₁, c_w w p / (p : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I) =
          ∑ p ∈ S₂, c_w w p / (p : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I) := by
        refine Finset.sum_subset hsub fun p hp hnot => ?_
        have hp' := Finset.mem_filter.mp hp
        have hc0 : c_w w p = 0 := by
          simp only [c_w, ite_eq_right_iff]
          intro ⟨hpP, hpQ, hplt⟩; exfalso; apply hnot
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hp'.1).1, Nat.le_floor hpQ⟩,
            hp'.2.1, hpP, hp'.2.2.1, hplt⟩
        rw [hc0, zero_div]
      calc (∑ p ∈ (Finset.Icc 2 ⌊Q (j - 1)⌋₊).filter
              (fun p => Nat.Prime p ∧ P (j - 1) ≤ (p : ℝ) ∧
                Y₁ ≤ (p : ℝ) ∧ (p : ℝ) < Real.exp (((w : ℝ) + 1) / Hj1)),
              f p / (p : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I))
          = ∑ p ∈ S₁, f p / (p : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I) := by
              refine Finset.sum_congr ?_ fun _ _ => rfl; ext p; simp [S₁]
        _ = ∑ p ∈ S₂, c_w w p / (p : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I) := hS1_eq.trans hS1_S2
        _ = ∑ p ∈ (Finset.Icc 2 ⌊2 * Y₁⌋₊).filter
              (fun p => Nat.Prime p ∧ Y₁ ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * Y₁),
              c_w w p / (p : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I) := by
              refine Finset.sum_congr ?_ fun _ _ => rfl; ext p; simp [S₂]
    have hRv_eq : ∀ (v : ℕ) (t : ℝ),
        mrRPoly bj (P j) (Q j) (v : ℝ) Hj X ((1 : ℂ) + (t : ℂ) * Complex.I) =
        mrDenseDyadicPoly a_v X (Real.exp ((v : ℝ) / Hj)) t := by
      intro v t; unfold mrRPoly mrDenseDyadicPoly
      have h1 : X * Real.exp (-((v : ℝ) / Hj)) = X / Real.exp ((v : ℝ) / Hj) := by rw [Real.exp_neg]; ring
      have h2 : 2 * X * Real.exp (-((v : ℝ) / Hj)) = 2 * (X / Real.exp ((v : ℝ) / Hj)) := by rw [Real.exp_neg]; ring
      rw [h1, h2]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [a_v]; ring
    have hpt_main : ∀ t : ℝ,
        (if t ∈ mrTjSet f P Q ((2 : ℝ) / 13) j then ‖QR t‖ ^ 2 else 0) ≤
        (Ij.card : ℝ) * ∑ v ∈ Ij,
          Real.exp (-(2 * mrAlpha ((2 : ℝ) / 13) j * ((v : ℝ) / Hj))) *
          ∑ w ∈ Ij1,
            Real.exp (2 * (mrMomentL (Real.exp ((w : ℝ) / Hj1)) (Real.exp ((v : ℝ) / Hj)) : ℝ) *
              mrAlpha ((2 : ℝ) / 13) (j - 1) * ((w : ℝ) / Hj1)) *
            ‖(mrPrimeDyadicPoly (c_w w) (Real.exp ((w : ℝ) / Hj1)) t) ^
                (mrMomentL (Real.exp ((w : ℝ) / Hj1)) (Real.exp ((v : ℝ) / Hj))) *
              mrDenseDyadicPoly a_v X (Real.exp ((v : ℝ) / Hj)) t‖ ^ 2 := by
      intro t
      split_ifs with ht
      · have hCS : ‖QR t‖ ^ 2 ≤ (Ij.card : ℝ) * ∑ v ∈ Ij,
            ‖mrQPoly c (P j) (Q j) (v : ℝ) Hj ((1 : ℂ) + (t : ℂ) * Complex.I) *
              mrRPoly bj (P j) (Q j) (v : ℝ) Hj X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 := by
          calc ‖QR t‖ ^ 2
              ≤ (∑ v ∈ Ij, ‖mrQPoly c (P j) (Q j) (v : ℝ) Hj ((1 : ℂ) + (t : ℂ) * Complex.I) *
                  mrRPoly bj (P j) (Q j) (v : ℝ) Hj X ((1 : ℂ) + (t : ℂ) * Complex.I)‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
            _ ≤ (Ij.card : ℝ) * ∑ v ∈ Ij,
                  ‖mrQPoly c (P j) (Q j) (v : ℝ) Hj ((1 : ℂ) + (t : ℂ) * Complex.I) *
                    mrRPoly bj (P j) (Q j) (v : ℝ) Hj X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 := by
                have := sq_sum_le_card_mul_sum_sq (s := Ij)
                  (f := fun v => ‖mrQPoly c (P j) (Q j) (v : ℝ) Hj ((1 : ℂ) + (t : ℂ) * Complex.I) *
                    mrRPoly bj (P j) (Q j) (v : ℝ) Hj X ((1 : ℂ) + (t : ℂ) * Complex.I)‖)
                simpa using this
        refine hCS.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v hv => ?_) (Nat.cast_nonneg _))
        rw [norm_mul, mul_pow, hQ_eq_c v t, hRv_eq v t]
        have hQv_le : ‖mrQPoly f (P j) (Q j) (v : ℝ) Hj ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 ≤
            Real.exp (-(2 * mrAlpha ((2 : ℝ) / 13) j * ((v : ℝ) / Hj))) := by
          have h1 := ht.1 v hv
          have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
          rw [← Real.exp_nat_mul] at hsq
          have heq : (2 : ℕ) * -(mrAlpha ((2 : ℝ) / 13) j * (v : ℝ) / Hj) =
              -(2 * mrAlpha ((2 : ℝ) / 13) j * ((v : ℝ) / Hj)) := by push_cast; ring
          rwa [heq] at hsq
        obtain ⟨w₀, hw₀, hQw₀_gt⟩ := ht.2 (j - 1) (Finset.mem_Icc.mpr ⟨hj1_ge1, le_rfl⟩)
        rw [hQw_eq w₀ hw₀ t] at hQw₀_gt
        set ℓ₀ := mrMomentL (Real.exp ((w₀ : ℝ) / Hj1)) (Real.exp ((v : ℝ) / Hj))
        have h1_le : 1 ≤ Real.exp (2 * (ℓ₀ : ℝ) * mrAlpha ((2 : ℝ) / 13) (j - 1) * ((w₀ : ℝ) / Hj1)) *
            ‖(mrPrimeDyadicPoly (c_w w₀) (Real.exp ((w₀ : ℝ) / Hj1)) t) ^ ℓ₀‖ ^ 2 := by
          have hprod_ge : 1 ≤ Real.exp (mrAlpha ((2 : ℝ) / 13) (j - 1) * (w₀ : ℝ) / Hj1) *
              ‖mrPrimeDyadicPoly (c_w w₀) (Real.exp ((w₀ : ℝ) / Hj1)) t‖ := by
            have hinv : (Real.exp (-(mrAlpha ((2 : ℝ) / 13) (j - 1) * (w₀ : ℝ) / Hj1)))⁻¹ =
                Real.exp (mrAlpha ((2 : ℝ) / 13) (j - 1) * (w₀ : ℝ) / Hj1) := by
              rw [Real.exp_neg, inv_inv]
            have hmul := mul_le_mul_of_nonneg_left hQw₀_gt.le
              (Real.exp_pos (mrAlpha ((2 : ℝ) / 13) (j - 1) * (w₀ : ℝ) / Hj1)).le
            rw [← hinv, inv_mul_cancel₀ (Real.exp_pos _).ne'] at hmul
            rwa [hinv] at hmul
          have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hprod_ge (2 * ℓ₀)
          rw [one_pow, mul_pow, ← Real.exp_nat_mul] at hpow
          have heq1 : ((2 * ℓ₀ : ℕ) : ℝ) * (mrAlpha ((2 : ℝ) / 13) (j - 1) * (w₀ : ℝ) / Hj1) =
              2 * (ℓ₀ : ℝ) * mrAlpha ((2 : ℝ) / 13) (j - 1) * ((w₀ : ℝ) / Hj1) := by push_cast; ring
          have heq2 : ‖mrPrimeDyadicPoly (c_w w₀) (Real.exp ((w₀ : ℝ) / Hj1)) t‖ ^ (2 * ℓ₀) =
              (‖mrPrimeDyadicPoly (c_w w₀) (Real.exp ((w₀ : ℝ) / Hj1)) t‖ ^ ℓ₀) ^ 2 := by
            rw [← pow_mul, mul_comm]
          rwa [heq1, heq2, ← norm_pow] at hpow
        have hR_le_sum : ‖mrDenseDyadicPoly a_v X (Real.exp ((v : ℝ) / Hj)) t‖ ^ 2 ≤
            ∑ w ∈ Ij1,
              Real.exp (2 * (mrMomentL (Real.exp ((w : ℝ) / Hj1)) (Real.exp ((v : ℝ) / Hj)) : ℝ) *
                mrAlpha ((2 : ℝ) / 13) (j - 1) * ((w : ℝ) / Hj1)) *
              ‖(mrPrimeDyadicPoly (c_w w) (Real.exp ((w : ℝ) / Hj1)) t) ^
                  (mrMomentL (Real.exp ((w : ℝ) / Hj1)) (Real.exp ((v : ℝ) / Hj))) *
                mrDenseDyadicPoly a_v X (Real.exp ((v : ℝ) / Hj)) t‖ ^ 2 := by
          have hsingle : ‖mrDenseDyadicPoly a_v X (Real.exp ((v : ℝ) / Hj)) t‖ ^ 2 ≤
              Real.exp (2 * (ℓ₀ : ℝ) * mrAlpha ((2 : ℝ) / 13) (j - 1) * ((w₀ : ℝ) / Hj1)) *
              ‖(mrPrimeDyadicPoly (c_w w₀) (Real.exp ((w₀ : ℝ) / Hj1)) t) ^ ℓ₀ *
                mrDenseDyadicPoly a_v X (Real.exp ((v : ℝ) / Hj)) t‖ ^ 2 := by
            rw [norm_mul, mul_pow, ← mul_assoc]
            simpa using mul_le_mul_of_nonneg_right h1_le (sq_nonneg _)
          let gw : ℕ → ℝ := fun w =>
            Real.exp (2 * (mrMomentL (Real.exp ((w : ℝ) / Hj1)) (Real.exp ((v : ℝ) / Hj)) : ℝ) *
                mrAlpha ((2 : ℝ) / 13) (j - 1) * ((w : ℝ) / Hj1)) *
              ‖(mrPrimeDyadicPoly (c_w w) (Real.exp ((w : ℝ) / Hj1)) t) ^
                  (mrMomentL (Real.exp ((w : ℝ) / Hj1)) (Real.exp ((v : ℝ) / Hj))) *
                mrDenseDyadicPoly a_v X (Real.exp ((v : ℝ) / Hj)) t‖ ^ 2
          change ‖mrDenseDyadicPoly a_v X (Real.exp ((v : ℝ) / Hj)) t‖ ^ 2 ≤ ∑ w ∈ Ij1, gw w
          have hle_sum : gw w₀ ≤ ∑ w ∈ Ij1, gw w :=
            Finset.single_le_sum (f := gw) (fun w _ => by dsimp only [gw]; positivity) hw₀
          exact (show ‖mrDenseDyadicPoly a_v X (Real.exp ((v : ℝ) / Hj)) t‖ ^ 2 ≤ gw w₀ from hsingle).trans hle_sum
        exact mul_le_mul hQv_le hR_le_sum (sq_nonneg _) (Real.exp_pos _).le
      · exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ =>
          mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => by positivity))
    have hcont_rhs_main : Continuous (fun t : ℝ =>
        (Ij.card : ℝ) * ∑ v ∈ Ij,
          Real.exp (-(2 * mrAlpha ((2 : ℝ) / 13) j * ((v : ℝ) / Hj))) *
          ∑ w ∈ Ij1,
            Real.exp (2 * (mrMomentL (Real.exp ((w : ℝ) / Hj1)) (Real.exp ((v : ℝ) / Hj)) : ℝ) *
              mrAlpha ((2 : ℝ) / 13) (j - 1) * ((w : ℝ) / Hj1)) *
            ‖(mrPrimeDyadicPoly (c_w w) (Real.exp ((w : ℝ) / Hj1)) t) ^
                (mrMomentL (Real.exp ((w : ℝ) / Hj1)) (Real.exp ((v : ℝ) / Hj))) *
              mrDenseDyadicPoly a_v X (Real.exp ((v : ℝ) / Hj)) t‖ ^ 2) := by
      refine continuous_const.mul (continuous_finset_sum _ fun v _ => ?_)
      refine continuous_const.mul (continuous_finset_sum _ fun w _ => ?_)
      exact continuous_const.mul ((((continuous_mrPrimeDyadicPoly_hl (c_w w) _).pow _).mul
        (continuous_mrDenseDyadicPoly_hl a_v X _)).norm.pow 2)
    have hint_rhs_main : IntervalIntegrable _ volume (-T) T :=
      hcont_rhs_main.intervalIntegrable (-T) T
    have hint_tj_QR : IntervalIntegrable (fun t : ℝ =>
        if t ∈ mrTjSet f P Q ((2 : ℝ) / 13) j then ‖QR t‖ ^ 2 else 0) volume (-T) T := by
      have hfun : (fun t : ℝ => if t ∈ mrTjSet f P Q ((2 : ℝ) / 13) j then ‖QR t‖ ^ 2 else 0) =
          (mrTjSet f P Q ((2 : ℝ) / 13) j).indicator (fun t : ℝ => ‖QR t‖ ^ 2) := by
        funext t; simp [Set.indicator]
      rw [hfun]
      have hcont2 := hcont_QR.norm.pow 2
      constructor
      · exact (hcont2.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator
          (measurableSet_mrTjSet_hl f P Q ((2 : ℝ) / 13) j)
      · exact (hcont2.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator
          (measurableSet_mrTjSet_hl f P Q ((2 : ℝ) / 13) j)
    have hint_le := intervalIntegral.integral_mono_on (by linarith : -T ≤ T)
      hint_tj_QR hint_rhs_main (fun t _ => hpt_main t)
    have hint_v : ∀ v ∈ Ij, IntervalIntegrable (fun t : ℝ =>
        Real.exp (-(2 * mrAlpha ((2 : ℝ) / 13) j * ((v : ℝ) / Hj))) *
          ∑ w ∈ Ij1,
            Real.exp (2 * (mrMomentL (Real.exp ((w : ℝ) / Hj1)) (Real.exp ((v : ℝ) / Hj)) : ℝ) *
              mrAlpha ((2 : ℝ) / 13) (j - 1) * ((w : ℝ) / Hj1)) *
            ‖(mrPrimeDyadicPoly (c_w w) (Real.exp ((w : ℝ) / Hj1)) t) ^
                (mrMomentL (Real.exp ((w : ℝ) / Hj1)) (Real.exp ((v : ℝ) / Hj))) *
              mrDenseDyadicPoly a_v X (Real.exp ((v : ℝ) / Hj)) t‖ ^ 2) volume (-T) T := by
      intro v _
      have hc : Continuous (fun t : ℝ =>
          Real.exp (-(2 * mrAlpha ((2 : ℝ) / 13) j * ((v : ℝ) / Hj))) *
            ∑ w ∈ Ij1,
              Real.exp (2 * (mrMomentL (Real.exp ((w : ℝ) / Hj1)) (Real.exp ((v : ℝ) / Hj)) : ℝ) *
                mrAlpha ((2 : ℝ) / 13) (j - 1) * ((w : ℝ) / Hj1)) *
              ‖(mrPrimeDyadicPoly (c_w w) (Real.exp ((w : ℝ) / Hj1)) t) ^
                  (mrMomentL (Real.exp ((w : ℝ) / Hj1)) (Real.exp ((v : ℝ) / Hj))) *
                mrDenseDyadicPoly a_v X (Real.exp ((v : ℝ) / Hj)) t‖ ^ 2) :=
        continuous_const.mul (continuous_finset_sum _ fun w _ =>
          continuous_const.mul ((((continuous_mrPrimeDyadicPoly_hl (c_w w) _).pow _).mul
            (continuous_mrDenseDyadicPoly_hl a_v X _)).norm.pow 2))
      exact hc.intervalIntegrable (-T) T
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finset_sum hint_v] at hint_le
    have hcard_Ij : (Ij.card : ℝ) ≤ 2 * (j : ℝ) ^ 2 * Q (j - 1) ^ ((1 : ℝ) / 20) := by
      have h1 : (Ij.card : ℝ) ≤ Hj * Real.log (Q j) + 1 := by
        simp only [Ij, mrI]; rw [Nat.card_Icc]
        have hle : ⌊Hj * Real.log (P j)⌋₊ ≤ ⌊Hj * Real.log (Q j)⌋₊ :=
          Nat.floor_mono (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hPj_lt_Qj.le) (by linarith))
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
        have hfl : (⌊Hj * Real.log (Q j)⌋₊ : ℝ) ≤ Hj * Real.log (Q j) := Nat.floor_le (by positivity)
        linarith [Nat.cast_nonneg (α := ℝ) ⌊Hj * Real.log (P j)⌋₊]
      have h2 : Hj * Real.log (Q j) + 1 ≤ 2 * Hj * Real.log (Q j) := by nlinarith
      have hlogQj_le : Real.log (Q j) ≤ Q (j - 1) ^ ((1 : ℝ) / 30) := by
        have hlogPj1_sub : 0 < Real.log (P (j - 1)) - 1 := by linarith
        have hA1' : Real.log (Real.log (Q j)) ≤ (η / (4 * (j : ℝ) ^ 2)) * (Real.log (P (j - 1)) - 1) :=
          (div_le_iff₀ hlogPj1_sub).mp hA1
        have hcoeff : η / (4 * (j : ℝ) ^ 2) ≤ 1 / 30 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        have hlog_le : Real.log (Real.log (Q j)) ≤ (1 / 30) * Real.log (Q (j - 1)) := by
          have hPQ_log : Real.log (P (j - 1)) - 1 ≤ Real.log (Q (j - 1)) := by
            linarith [Real.log_le_log (by linarith) hPj1_lt_Qj1.le]
          calc Real.log (Real.log (Q j))
              ≤ (η / (4 * (j : ℝ) ^ 2)) * (Real.log (P (j - 1)) - 1) := hA1'
            _ ≤ (1 / 30) * (Real.log (P (j - 1)) - 1) :=
                mul_le_mul_of_nonneg_right hcoeff hlogPj1_sub.le
            _ ≤ (1 / 30) * Real.log (Q (j - 1)) :=
                mul_le_mul_of_nonneg_left hPQ_log (by norm_num)
        rw [← Real.exp_log (by linarith : 0 < Real.log (Q j)),
            Real.rpow_def_of_pos (by linarith : 0 < Q (j - 1))]
        exact Real.exp_le_exp.mpr (by linarith)
      calc (Ij.card : ℝ) ≤ 2 * Hj * Real.log (Q j) := h1.trans h2
        _ = 2 * (j : ℝ) ^ 2 * (H₁' * Real.log (Q j)) := by rw [hHj_eq]; ring
        _ ≤ 2 * (j : ℝ) ^ 2 * (Q (j - 1) ^ ((1 : ℝ) / 60) * Q (j - 1) ^ ((1 : ℝ) / 30)) := by gcongr
        _ = 2 * (j : ℝ) ^ 2 * Q (j - 1) ^ ((1 : ℝ) / 20) := by
            rw [← Real.rpow_add (by linarith : 0 < Q (j - 1))]; norm_num
    have hcard_Ij1 : (Ij1.card : ℝ) ≤ 12 * (j : ℝ) ^ 2 * Q (j - 1) ^ ((11 : ℝ) / 60) := by
      have h1 : (Ij1.card : ℝ) ≤ Hj1 * Real.log (Q (j - 1)) + 1 := by
        simp only [Ij1, mrI]; rw [Nat.card_Icc]
        have hle : ⌊Hj1 * Real.log (P (j - 1))⌋₊ ≤ ⌊Hj1 * Real.log (Q (j - 1))⌋₊ :=
          Nat.floor_mono (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hPj1_lt_Qj1.le) (by linarith))
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
        have hfl : (⌊Hj1 * Real.log (Q (j - 1))⌋₊ : ℝ) ≤ Hj1 * Real.log (Q (j - 1)) := Nat.floor_le (by positivity)
        linarith [Nat.cast_nonneg (α := ℝ) ⌊Hj1 * Real.log (P (j - 1))⌋₊]
      have h2 : Hj1 * Real.log (Q (j - 1)) + 1 ≤ 2 * Hj1 * Real.log (Q (j - 1)) := by
        nlinarith only [hHj1_ge2, hlogQj1_gt]
      have hj1_sq : ((j - 1 : ℕ) : ℝ) ^ 2 ≤ (j : ℝ) ^ 2 := by
        rw [hj1_cast]; nlinarith only [hj_ge2]
      have hHj1_le : Hj1 ≤ (j : ℝ) ^ 2 * Q (j - 1) ^ ((1 : ℝ) / 60) := by
        rw [hHj1_eq]
        exact mul_le_mul hj1_sq hH1'_le_Q1 (by linarith) (by positivity)
      have hlog_le := log_le_six_rpow_sixth (by linarith : 1 ≤ Q (j - 1))
      calc (Ij1.card : ℝ) ≤ 2 * Hj1 * Real.log (Q (j - 1)) := h1.trans h2
        _ ≤ 2 * ((j : ℝ) ^ 2 * Q (j - 1) ^ ((1 : ℝ) / 60)) * (6 * Q (j - 1) ^ ((1 : ℝ) / 6)) := by gcongr
        _ = 12 * (j : ℝ) ^ 2 * (Q (j - 1) ^ ((1 : ℝ) / 60) * Q (j - 1) ^ ((1 : ℝ) / 6)) := by ring
        _ = 12 * (j : ℝ) ^ 2 * Q (j - 1) ^ ((11 : ℝ) / 60) := by
            rw [← Real.rpow_add (by linarith : 0 < Q (j - 1))]; norm_num
    have hX_ge1 : 1 ≤ X := by linarith only [hXmin, Real.add_one_le_exp (10000 : ℝ)]
    have hvw_bound : ∀ v ∈ Ij, ∀ w ∈ Ij1,
        Real.exp (-(2 * mrAlpha ((2 : ℝ) / 13) j * ((v : ℝ) / Hj))) *
        (Real.exp (2 * (mrMomentL (Real.exp ((w : ℝ) / Hj1)) (Real.exp ((v : ℝ) / Hj)) : ℝ) *
            mrAlpha ((2 : ℝ) / 13) (j - 1) * ((w : ℝ) / Hj1)) *
          ∫ t in (-T)..T,
            ‖(mrPrimeDyadicPoly (c_w w) (Real.exp ((w : ℝ) / Hj1)) t) ^
                (mrMomentL (Real.exp ((w : ℝ) / Hj1)) (Real.exp ((v : ℝ) / Hj))) *
              mrDenseDyadicPoly a_v X (Real.exp ((v : ℝ) / Hj)) t‖ ^ 2) ≤
        2 * C_M * (T / (X / Q 1) + 1) *
          Real.exp (-(37 / 100) * (η / (j : ℝ) ^ 2) * Real.log (P j) +
            (53 / 40) * Real.log (Q (j - 1)) + 1) :=
      fun v hv w hw =>
        higher_level_vw_bound_2_13 hCM_pos hM hη_lo hη6 hj2 hj_pos hj_ge2 hj1_ge1 hj1_cast
          hX_pos hX_ge1 hT1 hQ1_gt10 hPj1_gt10 hPj1_lt_Qj1 hlogPj1_gt hlogQj1_gt
          hHj_ge2 hHj1_ge2 hA1 hA2 hlogPj_ge_432 hlogQj_gt_432 hloglogQj_gt5
          hav_bd hcw_bd hv hw
    set E_j := Real.exp (-(37 / 100) * (η / (j : ℝ) ^ 2) * Real.log (P j) +
      (53 / 40) * Real.log (Q (j - 1)) + 1)
    have hsum_vw :
        (Ij.card : ℝ) * ∑ v ∈ Ij,
          ∫ t in (-T)..T,
            Real.exp (-(2 * mrAlpha ((2 : ℝ) / 13) j * ((v : ℝ) / Hj))) *
            ∑ w ∈ Ij1,
              Real.exp (2 * (mrMomentL (Real.exp ((w : ℝ) / Hj1)) (Real.exp ((v : ℝ) / Hj)) : ℝ) *
                mrAlpha ((2 : ℝ) / 13) (j - 1) * ((w : ℝ) / Hj1)) *
              ‖(mrPrimeDyadicPoly (c_w w) (Real.exp ((w : ℝ) / Hj1)) t) ^
                  (mrMomentL (Real.exp ((w : ℝ) / Hj1)) (Real.exp ((v : ℝ) / Hj))) *
                mrDenseDyadicPoly a_v X (Real.exp ((v : ℝ) / Hj)) t‖ ^ 2 ≤
        (Ij.card : ℝ) ^ 2 * (Ij1.card : ℝ) * (2 * C_M * (T / (X / Q 1) + 1) * E_j) := by
      have hinner : ∀ v ∈ Ij,
          (∫ t in (-T)..T,
            Real.exp (-(2 * mrAlpha ((2 : ℝ) / 13) j * ((v : ℝ) / Hj))) *
            ∑ w ∈ Ij1,
              Real.exp (2 * (mrMomentL (Real.exp ((w : ℝ) / Hj1)) (Real.exp ((v : ℝ) / Hj)) : ℝ) *
                mrAlpha ((2 : ℝ) / 13) (j - 1) * ((w : ℝ) / Hj1)) *
              ‖(mrPrimeDyadicPoly (c_w w) (Real.exp ((w : ℝ) / Hj1)) t) ^
                  (mrMomentL (Real.exp ((w : ℝ) / Hj1)) (Real.exp ((v : ℝ) / Hj))) *
                mrDenseDyadicPoly a_v X (Real.exp ((v : ℝ) / Hj)) t‖ ^ 2) ≤
          (Ij1.card : ℝ) * (2 * C_M * (T / (X / Q 1) + 1) * E_j) := by
        intro v hv
        rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_finset_sum fun w _ =>
              IntervalIntegrable.const_mul
                ((((continuous_mrPrimeDyadicPoly_hl (c_w w) _).pow _).mul
                  (continuous_mrDenseDyadicPoly_hl a_v X _)).norm.pow 2 |>.intervalIntegrable (-T) T) _,
            Finset.mul_sum]
        calc ∑ w ∈ Ij1, Real.exp (-(2 * mrAlpha ((2 : ℝ) / 13) j * ((v : ℝ) / Hj))) *
              (∫ t in (-T)..T,
                Real.exp (2 * (mrMomentL (Real.exp ((w : ℝ) / Hj1)) (Real.exp ((v : ℝ) / Hj)) : ℝ) *
                  mrAlpha ((2 : ℝ) / 13) (j - 1) * ((w : ℝ) / Hj1)) *
                ‖(mrPrimeDyadicPoly (c_w w) (Real.exp ((w : ℝ) / Hj1)) t) ^
                    (mrMomentL (Real.exp ((w : ℝ) / Hj1)) (Real.exp ((v : ℝ) / Hj))) *
                  mrDenseDyadicPoly a_v X (Real.exp ((v : ℝ) / Hj)) t‖ ^ 2)
            = ∑ w ∈ Ij1, Real.exp (-(2 * mrAlpha ((2 : ℝ) / 13) j * ((v : ℝ) / Hj))) *
              (Real.exp (2 * (mrMomentL (Real.exp ((w : ℝ) / Hj1)) (Real.exp ((v : ℝ) / Hj)) : ℝ) *
                mrAlpha ((2 : ℝ) / 13) (j - 1) * ((w : ℝ) / Hj1)) *
                ∫ t in (-T)..T,
                  ‖(mrPrimeDyadicPoly (c_w w) (Real.exp ((w : ℝ) / Hj1)) t) ^
                      (mrMomentL (Real.exp ((w : ℝ) / Hj1)) (Real.exp ((v : ℝ) / Hj))) *
                    mrDenseDyadicPoly a_v X (Real.exp ((v : ℝ) / Hj)) t‖ ^ 2) := by
              refine Finset.sum_congr rfl fun w _ => ?_
              rw [intervalIntegral.integral_const_mul]
          _ ≤ ∑ _w ∈ Ij1, (2 * C_M * (T / (X / Q 1) + 1) * E_j) :=
              Finset.sum_le_sum fun w hw => hvw_bound v hv w hw
          _ = (Ij1.card : ℝ) * (2 * C_M * (T / (X / Q 1) + 1) * E_j) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      calc (Ij.card : ℝ) * ∑ v ∈ Ij, _
          ≤ (Ij.card : ℝ) * ∑ _v ∈ Ij, ((Ij1.card : ℝ) * (2 * C_M * (T / (X / Q 1) + 1) * E_j)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner) (Nat.cast_nonneg _)
        _ = (Ij.card : ℝ) ^ 2 * (Ij1.card : ℝ) * (2 * C_M * (T / (X / Q 1) + 1) * E_j) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hEj_combine : (Ij.card : ℝ) ^ 2 * (Ij1.card : ℝ) * E_j ≤
        576 * ((1 / (j : ℝ) ^ 2) * (1 / Q 1)) := by
      have hcards : (Ij.card : ℝ) ^ 2 * (Ij1.card : ℝ) ≤
          48 * (j : ℝ) ^ 6 * Q (j - 1) ^ ((17 : ℝ) / 60) := by
        have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_Ij 2
        calc (Ij.card : ℝ) ^ 2 * (Ij1.card : ℝ)
            ≤ (2 * (j : ℝ) ^ 2 * Q (j - 1) ^ ((1 : ℝ) / 20)) ^ 2 *
                (12 * (j : ℝ) ^ 2 * Q (j - 1) ^ ((11 : ℝ) / 60)) :=
              mul_le_mul hsq hcard_Ij1 (Nat.cast_nonneg _) (by positivity)
          _ = 48 * (j : ℝ) ^ 6 *
                ((Q (j - 1) ^ ((1 : ℝ) / 20)) ^ 2 * Q (j - 1) ^ ((11 : ℝ) / 60)) := by ring
          _ = 48 * (j : ℝ) ^ 6 * Q (j - 1) ^ ((17 : ℝ) / 60) := by
              rw [← Real.rpow_natCast (Q (j - 1) ^ ((1 : ℝ) / 20)) 2,
                  ← Real.rpow_mul (by linarith : 0 ≤ Q (j - 1)),
                  ← Real.rpow_add (by linarith : 0 < Q (j - 1))]
              norm_num
      have hrew : (j : ℝ) ^ 6 * Q (j - 1) ^ ((17 : ℝ) / 60) * E_j =
          Real.exp (6 * Real.log (j : ℝ) + (17 / 60) * Real.log (Q (j - 1)) +
            (-(37 / 100) * (η / (j : ℝ) ^ 2) * Real.log (P j) +
              (53 / 40) * Real.log (Q (j - 1)) + 1)) := by
        have h1 : (j : ℝ) ^ 6 = Real.exp (6 * Real.log (j : ℝ)) := by
          rw [← Real.exp_log (pow_pos hj_pos 6), Real.log_pow]; push_cast; rfl
        have h2 : Q (j - 1) ^ ((17 : ℝ) / 60) = Real.exp ((17 / 60) * Real.log (Q (j - 1))) := by
          rw [Real.rpow_def_of_pos (by linarith : 0 < Q (j - 1))]; ring_nf
        rw [h1, h2, ← Real.exp_add, ← Real.exp_add]
      have hexp_le : 6 * Real.log (j : ℝ) + (17 / 60) * Real.log (Q (j - 1)) +
          (-(37 / 100) * (η / (j : ℝ) ^ 2) * Real.log (P j) +
            (53 / 40) * Real.log (Q (j - 1)) + 1) ≤
          -(13 / 10) * Real.log (Q (j - 1)) + (1 / 10) * Real.log (j : ℝ) + 1 := by
        have hA2_mul := mul_le_mul_of_nonneg_left hA2 (by norm_num : (0 : ℝ) ≤ 37 / 100)
        have hlogj_nn : 0 ≤ Real.log (j : ℝ) := Real.log_nonneg (by linarith only [hj_ge2])
        linarith
      have hfinal_exp : Real.exp (-(13 / 10) * Real.log (Q (j - 1)) + (1 / 10) * Real.log (j : ℝ) + 1) ≤
          12 * ((1 / (j : ℝ) ^ 2) * (1 / Q 1)) :=
        higher_level_final_exp_2_13 hVal hQ_mono hη6 hj2 hj_pos hj1_cast hQ1_gt10 hQ1_le_Qj1
          hPj1_gt10 hPj1_lt_Qj1 hlogQ1_gt
      calc (Ij.card : ℝ) ^ 2 * (Ij1.card : ℝ) * E_j
          ≤ 48 * ((j : ℝ) ^ 6 * Q (j - 1) ^ ((17 : ℝ) / 60) * E_j) := by
            have := mul_le_mul_of_nonneg_right hcards (show 0 ≤ E_j by positivity)
            linarith only [this]
        _ = 48 * Real.exp (6 * Real.log (j : ℝ) + (17 / 60) * Real.log (Q (j - 1)) +
              (-(37 / 100) * (η / (j : ℝ) ^ 2) * Real.log (P j) +
                (53 / 40) * Real.log (Q (j - 1)) + 1)) := by rw [hrew]
        _ ≤ 48 * Real.exp (-(13 / 10) * Real.log (Q (j - 1)) + (1 / 10) * Real.log (j : ℝ) + 1) := by gcongr
        _ ≤ 48 * (12 * ((1 / (j : ℝ) ^ 2) * (1 / Q 1))) := by gcongr
        _ = 576 * ((1 / (j : ℝ) ^ 2) * (1 / Q 1)) := by ring
    have hstep := hint_le.trans hsum_vw
    calc 2 * (∫ t in (-T)..T, if t ∈ mrTjSet f P Q ((2 : ℝ) / 13) j then ‖QR t‖ ^ 2 else 0)
        ≤ 2 * ((Ij.card : ℝ) ^ 2 * (Ij1.card : ℝ) * (2 * C_M * (T / (X / Q 1) + 1) * E_j)) :=
          mul_le_mul_of_nonneg_left hstep (by norm_num)
      _ = 4 * C_M * (T / (X / Q 1) + 1) * ((Ij.card : ℝ) ^ 2 * (Ij1.card : ℝ) * E_j) := by ring
      _ ≤ 4 * C_M * (T / (X / Q 1) + 1) * (576 * ((1 / (j : ℝ) ^ 2) * (1 / Q 1))) := by gcongr
      _ = (2304 * C_M) * (T / (X / Q 1) + 1) * ((1 / (j : ℝ) ^ 2) * (1 / Q 1)) := by ring
      _ ≤ (3000 * C_M) * (T / (X / Q 1) + 1) * ((1 / (j : ℝ) ^ 2) * (1 / Q 1)) := by
          have hnn : 0 ≤ (T / (X / Q 1) + 1) * ((1 / (j : ℝ) ^ 2) * (1 / Q 1)) := by positivity
          rw [mul_assoc (2304 * C_M), mul_assoc (3000 * C_M)]
          exact mul_le_mul_of_nonneg_right (by linarith) hnn
  linarith [hsplit_int, herr_bound, hmain_bound]

/-- Higher-level bound for `T_j(2/13) ∩ T₁` (`2 ≤ j ≤ J`) under `ValidIntervals η`
with `2/13 < η < 1/6`, used in Subcase 2b of MR §8.1. -/
theorem high_freq_tj_higher_levels_two_thirteenths
    (hRamare : ∃ C : ℝ, 0 < C ∧
      ∀ (H P Q X T : ℝ) (a b c : ℕ → ℂ),
        1 ≤ H → 2 ≤ P → P ≤ Q → 4 * Q ≤ X → 1 ≤ T → 1 ≤ X →
        (∀ n, ‖a n‖ ≤ 1) → (∀ n, ‖b n‖ ≤ 1) → (∀ n, ‖c n‖ ≤ 1) →
        (∀ (m p : ℕ), p.Prime → P ≤ (p : ℝ) → (p : ℝ) ≤ Q → ¬ p ∣ m →
          a (m * p) = b m * c p) →
        (∫ t in (-T)..T,
            ‖(∑ n ∈ Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊,
                a n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)) -
              ∑ v ∈ mrI H P Q,
                mrQPoly c P Q (v : ℝ) H ((1 : ℂ) + (t : ℂ) * Complex.I) *
                  mrRPoly b P Q (v : ℝ) H X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) ≤
          C * ((T + X) / X) * (mrNoIntervalPrimeSum a P Q X + 1 / H + 1 / P + Q / X)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ η : ℝ, (2 : ℝ) / 13 < η → η < 1 / 6 →
        ∃ X_min : ℝ, 1 < X_min ∧
          ∀ (X₀ X T : ℝ) (P Q : ℕ → ℝ) (J : ℕ) (f : ℕ → ℂ) (t₁ : ℝ),
            ValidIntervals η X₀ P Q J →
            Real.sqrt X ≤ X₀ → X₀ ≤ X → X_min ≤ X →
            1 ≤ T → T ≤ X / 2 →
            IsCompletelyMultiplicative f →
            (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) →
            |t₁| ≤ X →
            (∀ u : ℝ, |u| ≤ X → primeDist f t₁ X ≤ primeDist f u X) →
            (∫ t in (-T)..T,
                ∑ j ∈ Finset.Icc 2 J,
                  if t ∈ mrTjSet f P Q ((2 : ℝ) / 13) j ∧ t ∈ highFreqT1 f t₁ X then
                    ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2
                  else 0) ≤
              C * (T / (X / Q 1) + 1) *
                (Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η) +
                  Real.log X ^ (-(1 / 50 : ℝ))) := by
  obtain ⟨C_R, hCR_pos, hR⟩ := hRamare
  obtain ⟨C_M, hCM_pos, hM⟩ := momentComputation
  obtain ⟨C_MV, hCMV_pos, hMV⟩ := dirichlet_mean_value
  refine ⟨max (48 * C_MV) (20 * C_R + 10000 * C_M), by positivity, ?_⟩
  intro η hη_lo hη6
  have hη0 : 0 < η := by linarith
  refine ⟨Real.exp 10000, by linarith [Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 10000)], ?_⟩
  intro X₀ X T P Q J f t₁ hVal hSqrtX hX₀X hXmin hT1 hTX hfMult hfBound _ht₁ _hMin
  have hlogX_ge : 10000 ≤ Real.log X := by
    rw [← Real.log_exp 10000]; exact Real.log_le_log (Real.exp_pos _) hXmin
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos 10000) hXmin
  have hX_ge4 : 4 ≤ X := by linarith [hXmin, Real.add_one_le_exp (10000 : ℝ)]
  have hX₀_pos : 0 < X₀ := lt_of_lt_of_le (Real.sqrt_pos.mpr hX_pos) hSqrtX
  have hlogX₀_le : Real.log X₀ ≤ Real.log X := Real.log_le_log hX₀_pos hX₀X
  have hP1_gt10 : 10 < P 1 := hVal.P_one_gt
  have hP1_lt_Q1 : P 1 < Q 1 := hVal.P_lt_Q 1 le_rfl
  have hQ1_gt10 : 10 < Q 1 := lt_trans hP1_gt10 hP1_lt_Q1
  have hlogQ1_gt : (9 : ℝ) / 4 < Real.log (Q 1) :=
    lt_trans log_ten_gt (Real.log_lt_log (by norm_num) hQ1_gt10)
  have hlogQ1_pos : 0 < Real.log (Q 1) := by linarith
  have hP1_pos : 0 < P 1 := by linarith
  have hQ1_pos : 0 < Q 1 := by linarith
  have hRHS_factor_ge1 : 1 ≤ T / (X / Q 1) + 1 := by
    have : 0 ≤ T / (X / Q 1) := by positivity
    linarith
  have hlogX_rpow_pos : 0 < Real.log X ^ (-(1 / 50 : ℝ)) :=
    Real.rpow_pos_of_pos (by linarith) _
  have hH1_pos : 0 < mrH (P 1) (Q 1) η 1 := by unfold mrH; positivity
  have hH1_inv : 1 / mrH (P 1) (Q 1) η 1 =
      Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η) := by
    unfold mrH; simp only [Nat.cast_one, one_pow, one_mul, one_div, inv_div]
  have hC_ge1 : 48 * C_MV ≤ max (48 * C_MV) (20 * C_R + 10000 * C_M) := le_max_left _ _
  have hC_ge2 : 20 * C_R + 10000 * C_M ≤ max (48 * C_MV) (20 * C_R + 10000 * C_M) := le_max_right _ _
  by_cases hH1_small : mrH (P 1) (Q 1) η 1 ≤ 2
  · have hdisj : ∀ t : ℝ,
        (∑ j ∈ Finset.Icc 2 J,
          if t ∈ mrTjSet f P Q ((2 : ℝ) / 13) j ∧ t ∈ highFreqT1 f t₁ X then
            ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2
          else 0) ≤
        ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2 := by
      intro t
      by_cases hex : ∃ j ∈ Finset.Icc 2 J, t ∈ mrTjSet f P Q ((2 : ℝ) / 13) j ∧ t ∈ highFreqT1 f t₁ X
      · obtain ⟨j₀, hj₀, hmem₀⟩ := hex
        have huniq : ∀ j ∈ Finset.Icc 2 J, j ≠ j₀ →
            ¬ (t ∈ mrTjSet f P Q ((2 : ℝ) / 13) j ∧ t ∈ highFreqT1 f t₁ X) := by
          intro j hj hne hmem
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · obtain ⟨v, hv, hltv⟩ := hmem₀.1.2 j
              (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hj).1; omega, by omega⟩)
            have hlev := hmem.1.1 v hv
            linarith
          · obtain ⟨v, hv, hltv⟩ := hmem.1.2 j₀
              (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hj₀).1; omega, by omega⟩)
            have hlev := hmem₀.1.1 v hv
            linarith
        rw [Finset.sum_eq_single j₀]
        · rw [if_pos hmem₀]
        · intro j hj hne; rw [if_neg (huniq j hj hne)]
        · intro hnot; exact absurd hj₀ hnot
      · push_neg at hex
        have : ∀ j ∈ Finset.Icc 2 J,
            (if t ∈ mrTjSet f P Q ((2 : ℝ) / 13) j ∧ t ∈ highFreqT1 f t₁ X then
              ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2
            else 0) = 0 := fun j hj => if_neg (fun h => hex j hj h.1 h.2)
        rw [Finset.sum_eq_zero this]; positivity
    have hint_lhs : IntervalIntegrable (fun t : ℝ =>
        ∑ j ∈ Finset.Icc 2 J,
          if t ∈ mrTjSet f P Q ((2 : ℝ) / 13) j ∧ t ∈ highFreqT1 f t₁ X then
            ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2
          else 0) volume (-T) T := by
      let g : ℕ → ℝ → ℝ := fun j t =>
        if t ∈ mrTjSet f P Q ((2 : ℝ) / 13) j ∧ t ∈ highFreqT1 f t₁ X then
          ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2
        else 0
      change IntervalIntegrable (fun t : ℝ => ∑ j ∈ Finset.Icc 2 J, g j t) volume (-T) T
      exact intervalIntegrable_finset_sum_hl (Finset.Icc 2 J) g (-T) T fun j _ =>
        intervalIntegrable_tj_hl P Q J f ((2 : ℝ) / 13) t₁ X T j
    have hint_rhs : IntervalIntegrable (fun t : ℝ =>
        ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2) volume (-T) T :=
      ((continuous_dirPolyTypical_line P Q J f X).norm.pow 2).intervalIntegrable (-T) T
    have hle_int := intervalIntegral.integral_mono_on (by linarith : -T ≤ T) hint_lhs hint_rhs
      (fun t _ => hdisj t)
    have hmv_le := dirPolyTypical_mean_value_le hCMV_pos hMV P Q J f X T hX_ge4 hT1 hTX hfBound
    have hhalf : (1 : ℝ) / 2 ≤ Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η) := by
      rw [← hH1_inv]; exact one_div_le_one_div_of_le hH1_pos hH1_small
    have hprod_ge : (1 : ℝ) / 2 ≤ (T / (X / Q 1) + 1) *
        (Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η) +
          Real.log X ^ (-(1 / 50 : ℝ))) := by
      calc (1 : ℝ) / 2 = 1 * ((1 : ℝ) / 2) := by ring
        _ ≤ (T / (X / Q 1) + 1) *
              (Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η) +
                Real.log X ^ (-(1 / 50 : ℝ))) :=
          mul_le_mul hRHS_factor_ge1 (by linarith) (by norm_num) (by linarith)
    calc (∫ t in (-T)..T, _) ≤ 24 * C_MV := hle_int.trans hmv_le
      _ = (48 * C_MV) * ((1 : ℝ) / 2) := by ring
      _ ≤ max (48 * C_MV) (20 * C_R + 10000 * C_M) *
            ((T / (X / Q 1) + 1) *
              (Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η) +
                Real.log X ^ (-(1 / 50 : ℝ)))) :=
          mul_le_mul hC_ge1 hprod_ge (by norm_num) (by positivity)
      _ = max (48 * C_MV) (20 * C_R + 10000 * C_M) * (T / (X / Q 1) + 1) *
            (Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η) +
              Real.log X ^ (-(1 / 50 : ℝ))) := by ring
  · push_neg at hH1_small
    let g : ℕ → ℝ → ℝ := fun j t =>
      if t ∈ mrTjSet f P Q ((2 : ℝ) / 13) j ∧ t ∈ highFreqT1 f t₁ X then
        ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2
      else 0
    have hint_sum : (∫ t in (-T)..T, ∑ j ∈ Finset.Icc 2 J, g j t) =
        ∑ j ∈ Finset.Icc 2 J, ∫ t in (-T)..T, g j t :=
      intervalIntegral.integral_finset_sum fun j _ =>
        intervalIntegrable_tj_hl P Q J f ((2 : ℝ) / 13) t₁ X T j
    change (∫ t in (-T)..T, ∑ j ∈ Finset.Icc 2 J, g j t) ≤ _
    rw [hint_sum]
    have hper_j : ∀ j ∈ Finset.Icc 2 J,
        (∫ t in (-T)..T,
          if t ∈ mrTjSet f P Q ((2 : ℝ) / 13) j ∧ t ∈ highFreqT1 f t₁ X then
            ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2
          else 0) ≤
        (4 * C_R) * (T / (X / Q 1) + 1) *
          ((1 / (j : ℝ) ^ 2) * (Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η)) +
            (1 / (j : ℝ) ^ 2) * (1 / P 1) + Q J / X) +
        (3000 * C_M) * (T / (X / Q 1) + 1) * ((1 / (j : ℝ) ^ 2) * (1 / Q 1)) :=
      fun j hj => higher_level_j_bound_2_13 hCR_pos hCM_pos hR hM hη_lo hVal hSqrtX hX₀X hXmin
        hT1 hTX hfMult hfBound hH1_small hj
    have hsum_j := Finset.sum_le_sum hper_j
    have h1P1_le : 1 / P 1 ≤ Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η) := by
      have h1 : 1 ≤ Real.log (Q 1) ^ ((1 : ℝ) / 3) :=
        Real.one_le_rpow (by linarith) (by positivity)
      have h2 : (P 1) ^ ((1 : ℝ) / 6 - η) ≤ P 1 := by
        calc (P 1) ^ ((1 : ℝ) / 6 - η) ≤ (P 1) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          _ = P 1 := Real.rpow_one _
      exact div_le_div₀ (by positivity) h1 (Real.rpow_pos_of_pos hP1_pos _) h2
    have h1Q1_le : 1 / Q 1 ≤ Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η) :=
      le_trans (one_div_le_one_div_of_le hP1_pos hP1_lt_Q1.le) h1P1_le
    have hJ_bound : (J : ℝ) ≤ Real.sqrt (Real.log X) := by
      have hpow_le : ∀ k : ℕ, 1 ≤ k → (2 : ℝ) ^ (k - 1) ≤ Real.log (Q k) := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => simp; linarith
        | succ m hm ih =>
          have hA2m := hVal.A2 (m + 1) (by omega)
          have hη_le : η / ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 1 := by
            have hm1 : (2 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ m + 1 by omega)
            rw [div_le_one (sq_pos_of_pos (by linarith))]; nlinarith
          have hlogP : 8 * Real.log (Q m) ≤ Real.log (P (m + 1)) := by
            have h1 : 0 ≤ Real.log ((m + 1 : ℕ) : ℝ) :=
              Real.log_nonneg (by exact_mod_cast (show 1 ≤ m + 1 by omega))
            have hPm : 10 < P (m + 1) :=
              lt_of_lt_of_le hP1_gt10 ((validIntervals_mono hVal).1 1 (m + 1) le_rfl (by omega))
            have hlogP_nn : 0 ≤ Real.log (P (m + 1)) := Real.log_nonneg (by linarith)
            simp only [Nat.add_sub_cancel] at hA2m
            nlinarith
          have hPQm : Real.log (P (m + 1)) ≤ Real.log (Q (m + 1)) := by
            have hPm : 10 < P (m + 1) :=
              lt_of_lt_of_le hP1_gt10 ((validIntervals_mono hVal).1 1 (m + 1) le_rfl (by omega))
            exact Real.log_le_log (by linarith) (hVal.P_lt_Q (m + 1) (by omega)).le
          have hstep : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
            have : m = (m - 1) + 1 := by omega
            conv_lhs => rw [this, pow_succ']
          have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (m - 1) := by positivity
          simp only [Nat.add_sub_cancel]; linarith
      have hJ_le_pow : (J : ℝ) ≤ (2 : ℝ) ^ (J - 1) := by
        have hnat : J ≤ 2 ^ (J - 1) := by
          have hgen : ∀ n : ℕ, 1 ≤ n → n ≤ 2 ^ (n - 1) := by
            intro n hn
            induction n, hn using Nat.le_induction with
            | base => simp
            | succ m hm ih =>
              simp only [Nat.add_sub_cancel]
              have hpow_eq : 2 ^ m = 2 * 2 ^ (m - 1) := by
                have : m = (m - 1) + 1 := by omega
                conv_lhs => rw [this, pow_succ']
              have hpos : 1 ≤ 2 ^ (m - 1) := Nat.one_le_pow _ _ (by norm_num)
              rw [hpow_eq, two_mul]; exact Nat.add_le_add ih hpos
          exact hgen J hVal.J_one_le
        exact_mod_cast hnat
      have hlogQJ : Real.log (Q J) ≤ Real.sqrt (Real.log X) := by
        have h1 : Real.log (Q J) ≤ Real.sqrt (Real.log X₀) := by
          rw [← Real.log_exp (Real.sqrt (Real.log X₀))]
          have hQJ_pos : 0 < Q J :=
            lt_of_lt_of_le (by linarith : (0 : ℝ) < Q 1) ((validIntervals_mono hVal).2.1 1 J le_rfl hVal.J_one_le)
          exact Real.log_le_log hQJ_pos hVal.Q_J_le
        exact h1.trans (Real.sqrt_le_sqrt hlogX₀_le)
      exact hJ_le_pow.trans ((hpow_le J hVal.J_one_le).trans hlogQJ)
    have hQJ_nn : 0 ≤ Q J :=
      (lt_of_lt_of_le (by linarith : (0 : ℝ) < Q 1)
        ((validIntervals_mono hVal).2.1 1 J le_rfl hVal.J_one_le)).le
    have hJQX_le : ((Finset.Icc 2 J).card : ℝ) * (Q J / X) ≤ Real.log X ^ (-(1 / 50 : ℝ)) := by
      have hcard_le : ((Finset.Icc 2 J).card : ℝ) ≤ (J : ℝ) := by
        have : (Finset.Icc 2 J).card ≤ J := by rw [Nat.card_Icc]; omega
        exact_mod_cast this
      have hQJ_exp : Q J ≤ Real.exp (Real.sqrt (Real.log X)) :=
        hVal.Q_J_le.trans (Real.exp_le_exp.mpr (Real.sqrt_le_sqrt hlogX₀_le))
      have hJ_exp : (J : ℝ) ≤ Real.exp (Real.sqrt (Real.log X)) :=
        hJ_bound.trans (by linarith [Real.add_one_le_exp (Real.sqrt (Real.log X))])
      have hprod : (J : ℝ) * Q J ≤ Real.exp (Real.log X / 50) := by
        have hsqrt_le : Real.sqrt (Real.log X) ≤ Real.log X / 100 := by
          rw [Real.sqrt_le_iff]; exact ⟨by positivity, by nlinarith⟩
        calc (J : ℝ) * Q J ≤ Real.exp (Real.sqrt (Real.log X)) * Real.exp (Real.sqrt (Real.log X)) :=
              mul_le_mul hJ_exp hQJ_exp hQJ_nn (Real.exp_pos _).le
          _ = Real.exp (2 * Real.sqrt (Real.log X)) := by rw [← Real.exp_add]; ring_nf
          _ ≤ Real.exp (Real.log X / 50) := Real.exp_le_exp.mpr (by linarith)
      have hX_rpow : Real.exp (Real.log X / 50) = X ^ ((1 : ℝ) / 50) := by
        rw [Real.rpow_def_of_pos hX_pos]; ring_nf
      have hlogX_le_X : Real.log X ≤ X ^ (49 : ℝ) := by
        have h1 : Real.log X ≤ X := by linarith [Real.log_le_sub_one_of_pos hX_pos]
        calc Real.log X ≤ X := h1
          _ = X ^ (1 : ℝ) := (Real.rpow_one X).symm
          _ ≤ X ^ (49 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have hfinal : X ^ ((1 : ℝ) / 50) / X ≤ Real.log X ^ (-(1 / 50 : ℝ)) := by
        rw [Real.rpow_neg (by linarith : 0 ≤ Real.log X), div_le_iff₀ hX_pos]
        have h1 : Real.log X ^ ((1 : ℝ) / 50) ≤ X ^ ((49 : ℝ) / 50) := by
          have := Real.rpow_le_rpow (by linarith : 0 ≤ Real.log X) hlogX_le_X (by positivity : (0 : ℝ) ≤ 1 / 50)
          have h49 : (49 : ℝ) * ((1 : ℝ) / 50) = (49 : ℝ) / 50 := by norm_num
          rwa [← Real.rpow_mul hX_pos.le, h49] at this
        have h2 : X ^ ((1 : ℝ) / 50) * Real.log X ^ ((1 : ℝ) / 50) ≤ X := by
          calc X ^ ((1 : ℝ) / 50) * Real.log X ^ ((1 : ℝ) / 50)
              ≤ X ^ ((1 : ℝ) / 50) * X ^ ((49 : ℝ) / 50) :=
                mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hX_pos.le _)
            _ = X ^ ((1 : ℝ) / 50 + (49 : ℝ) / 50) := (Real.rpow_add hX_pos _ _).symm
            _ = X := by norm_num
        rw [inv_mul_eq_div, le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _)]
        exact h2
      calc ((Finset.Icc 2 J).card : ℝ) * (Q J / X)
          ≤ (J : ℝ) * (Q J / X) := mul_le_mul_of_nonneg_right hcard_le (div_nonneg hQJ_nn hX_pos.le)
        _ = ((J : ℝ) * Q J) / X := by ring
        _ ≤ Real.exp (Real.log X / 50) / X := div_le_div_of_nonneg_right hprod hX_pos.le
        _ = X ^ ((1 : ℝ) / 50) / X := by rw [hX_rpow]
        _ ≤ Real.log X ^ (-(1 / 50 : ℝ)) := hfinal
    set A := Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η)
    set B := Real.log X ^ (-(1 / 50 : ℝ))
    set F := T / (X / Q 1) + 1
    have hA_nn : 0 ≤ A := by positivity
    have hB_nn : 0 ≤ B := hlogX_rpow_pos.le
    have hF_nn : 0 ≤ F := by linarith
    have hsum_simp :
        (∑ j ∈ Finset.Icc 2 J,
          ((4 * C_R) * F * ((1 / (j : ℝ) ^ 2) * A + (1 / (j : ℝ) ^ 2) * (1 / P 1) + Q J / X) +
           (3000 * C_M) * F * ((1 / (j : ℝ) ^ 2) * (1 / Q 1)))) ≤
        (20 * C_R + 10000 * C_M) * F * (A + B) := by
      have hterm_le : ∀ j ∈ Finset.Icc 2 J,
          (4 * C_R) * F * ((1 / (j : ℝ) ^ 2) * A + (1 / (j : ℝ) ^ 2) * (1 / P 1) + Q J / X) +
          (3000 * C_M) * F * ((1 / (j : ℝ) ^ 2) * (1 / Q 1)) ≤
          ((8 * C_R + 3000 * C_M) * F * A) * (1 / (j : ℝ) ^ 2) + (4 * C_R * F) * (Q J / X) := by
        intro j _
        have h1 : (1 / (j : ℝ) ^ 2) * (1 / P 1) ≤ (1 / (j : ℝ) ^ 2) * A :=
          mul_le_mul_of_nonneg_left h1P1_le (by positivity)
        have h2 : (1 / (j : ℝ) ^ 2) * (1 / Q 1) ≤ (1 / (j : ℝ) ^ 2) * A :=
          mul_le_mul_of_nonneg_left h1Q1_le (by positivity)
        have h1' := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * C_R * F)
        have h2' := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 3000 * C_M * F)
        linarith only [h1', h2']
      have h1 := Finset.sum_le_sum hterm_le
      have hrhs_eq :
          (∑ j ∈ Finset.Icc 2 J,
            (((8 * C_R + 3000 * C_M) * F * A) * (1 / (j : ℝ) ^ 2) + (4 * C_R * F) * (Q J / X))) =
          ((8 * C_R + 3000 * C_M) * F * A) * (∑ j ∈ Finset.Icc 2 J, (1 : ℝ) / (j : ℝ) ^ 2) +
          (4 * C_R * F) * (((Finset.Icc 2 J).card : ℝ) * (Q J / X)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      rw [hrhs_eq] at h1
      have hinv2 := sum_inv_sq_from_two J
      have h2 : ((8 * C_R + 3000 * C_M) * F * A) * (∑ j ∈ Finset.Icc 2 J, (1 : ℝ) / (j : ℝ) ^ 2) ≤
          ((8 * C_R + 3000 * C_M) * F * A) * 2 :=
        mul_le_mul_of_nonneg_left hinv2 (by positivity)
      have h3 : (4 * C_R * F) * (((Finset.Icc 2 J).card : ℝ) * (Q J / X)) ≤
          (4 * C_R * F) * B :=
        mul_le_mul_of_nonneg_left hJQX_le (by positivity)
      have hFA_nn : 0 ≤ F * A := mul_nonneg hF_nn hA_nn
      have hFB_nn : 0 ≤ F * B := mul_nonneg hF_nn hB_nn
      have h4 : ((8 * C_R + 3000 * C_M) * F * A) * 2 + (4 * C_R * F) * B ≤
          (20 * C_R + 10000 * C_M) * F * (A + B) := by
        have hc1 : 0 ≤ C_R * (F * A) := mul_nonneg hCR_pos.le hFA_nn
        have hc2 : 0 ≤ C_M * (F * A) := mul_nonneg hCM_pos.le hFA_nn
        have hc3 : 0 ≤ C_R * (F * B) := mul_nonneg hCR_pos.le hFB_nn
        have hc4 : 0 ≤ C_M * (F * B) := mul_nonneg hCM_pos.le hFB_nn
        linarith only [hc1, hc2, hc3, hc4]
      exact (h1.trans (add_le_add h2 h3)).trans h4
    have hfinal : (20 * C_R + 10000 * C_M) * F * (A + B) ≤
        max (48 * C_MV) (20 * C_R + 10000 * C_M) * F * (A + B) := by
      have hAB_nn : 0 ≤ F * (A + B) := mul_nonneg hF_nn (by linarith)
      rw [mul_assoc (20 * C_R + 10000 * C_M), mul_assoc (max _ _)]
      exact mul_le_mul_of_nonneg_right hC_ge2 hAB_nn
    exact (hsum_j.trans hsum_simp).trans hfinal

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare
