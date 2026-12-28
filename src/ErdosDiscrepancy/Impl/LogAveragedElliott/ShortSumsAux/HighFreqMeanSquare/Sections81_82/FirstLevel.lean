import Mathlib
import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare.Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare.Sections81_82.FirstLevelCore
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare.Sections81_82.HigherLevels
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare.Sections81_82.Subcase2bU

/-!
# MR §8.1 (`M02D7F2C`): First-level `T₁` mean-square bound

Assembles the full `j = 1` bound `high_freq_tj_first_level` by combining:
- `first_level_core_bound` (`Sections81_82.FirstLevelCore`) for `η ≤ 2/13` and for
  the `T₁(2/13)` piece when `2/13 < η < 1/6`,
- `high_freq_tj_higher_levels_two_thirteenths` (`Sections81_82.HigherLevels`) for
  the `∑_{j=2}^J T_j(2/13)` piece when `2/13 < η < 1/6`,
- `high_freq_u_bound_two_thirteenths` (`Sections81_82.Subcase2bU`) for the
  `U(2/13)` piece when `2/13 < η < 1/6`.
-/

noncomputable section

open scoped BigOperators Classical
open MeasureTheory
open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.Defs

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare

private lemma continuous_mrQPoly_fl2 (c : ℕ → ℂ) (P Q v H : ℝ) :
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

private lemma measurableSet_mrTjSet_fl2 (f : ℕ → ℂ) (P Q : ℕ → ℝ) (η : ℝ) (j : ℕ) :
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
    exact isClosed_le (continuous_mrQPoly_fl2 f (P j) (Q j) (v : ℝ) (mrH (P 1) (Q 1) η j)).norm
      continuous_const |>.measurableSet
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
        (continuous_mrQPoly_fl2 f (P i) (Q i) (v : ℝ) (mrH (P 1) (Q 1) η i)).norm).measurableSet
    · simp [hv]
  exact h1.inter h2

private lemma measurableSet_mrUSet_fl2 (f : ℕ → ℂ) (P Q : ℕ → ℝ) (η : ℝ) (J : ℕ) :
    MeasurableSet (mrUSet f P Q η J) := by
  unfold mrUSet
  rw [Set.setOf_forall]
  refine MeasurableSet.iInter fun j => ?_
  rw [Set.setOf_forall]
  refine MeasurableSet.iInter fun _ => ?_
  exact (measurableSet_mrTjSet_fl2 f P Q η j).compl

private lemma intervalIntegrable_ind_fl2 (P Q : ℕ → ℝ) (J : ℕ) (f : ℕ → ℂ)
    (t₁ X T : ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    IntervalIntegrable (fun t : ℝ =>
      if t ∈ S ∧ t ∈ highFreqT1 f t₁ X then
        ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2
      else 0) volume (-T) T := by
  have hcont : Continuous fun t : ℝ =>
      ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2 :=
    (continuous_dirPolyTypical_line P Q J f X).norm.pow 2
  have hmeas : MeasurableSet (S ∩ highFreqT1 f t₁ X) :=
    hS.inter (measurableSet_highFreqT1 f t₁ X)
  have hfun : (fun t : ℝ =>
      if t ∈ S ∧ t ∈ highFreqT1 f t₁ X then
        ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2
      else 0) =
      (S ∩ highFreqT1 f t₁ X).indicator
        (fun t : ℝ => ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2) := by
    funext t; simp [Set.indicator, Set.mem_inter_iff]
  rw [hfun]
  constructor
  · exact (hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator hmeas
  · exact (hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator hmeas

/-- **MR §8.1**: bound on the `j = 1` part `T₁(η) ∩ T₁` of the high-frequency
mean-square integral, with an absolute constant independent of `η`. -/
theorem high_freq_tj_first_level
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
                if t ∈ mrTjSet f P Q η 1 ∧ t ∈ highFreqT1 f t₁ X then
                  ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2
                else 0) ≤
              C * (T / (X / Q 1) + 1) *
                (Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η) +
                  Real.log X ^ (-(1 / 50 : ℝ))) := by
  obtain ⟨C_core, hCcore_pos, hCore⟩ := first_level_core_bound hRamare
  obtain ⟨C_hi, hChi_pos, hHi⟩ := high_freq_tj_higher_levels_two_thirteenths hRamare
  obtain ⟨C_u, hCu_pos, hU⟩ := high_freq_u_bound_two_thirteenths
  refine ⟨C_core + C_hi + C_u, by linarith, ?_⟩
  intro η hη0 hη6
  by_cases hη_le : η ≤ (2 : ℝ) / 13
  · refine ⟨Real.exp 10000, by linarith [Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 10000)], ?_⟩
    intro X₀ X T P Q J f t₁ hVal hSqrtX hX₀X hXmin hT1 hTX hfMult hfBound _ht₁ _hMin
    have hcore := hCore η η X₀ X T P Q J f t₁ hη0 hη6 hη0 le_rfl hVal hSqrtX hX₀X hXmin
      hT1 hTX hfMult hfBound (Or.inr (Or.inl hη_le))
    have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos 10000) hXmin
    have hlogX_pos : 0 < Real.log X := by
      have : (10000 : ℝ) ≤ Real.log X := by
        rw [← Real.log_exp 10000]; exact Real.log_le_log (Real.exp_pos _) hXmin
      linarith
    have hP1_pos : 0 < P 1 := by linarith [hVal.P_one_gt]
    have hQ1_pos : 0 < Q 1 := lt_trans hP1_pos (hVal.P_lt_Q 1 le_rfl)
    have hlogQ1_pos : 0 < Real.log (Q 1) := Real.log_pos (by linarith [hVal.P_one_gt, hVal.P_lt_Q 1 le_rfl])
    have hnn : 0 ≤ (T / (X / Q 1) + 1) *
        (Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η) +
          Real.log X ^ (-(1 / 50 : ℝ))) := by positivity
    calc (∫ t in (-T)..T, _)
        ≤ C_core * ((T / (X / Q 1) + 1) *
            (Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η) +
              Real.log X ^ (-(1 / 50 : ℝ)))) := by linarith
      _ ≤ (C_core + C_hi + C_u) * ((T / (X / Q 1) + 1) *
            (Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η) +
              Real.log X ^ (-(1 / 50 : ℝ)))) :=
          mul_le_mul_of_nonneg_right (by linarith) hnn
      _ = (C_core + C_hi + C_u) * (T / (X / Q 1) + 1) *
            (Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η) +
              Real.log X ^ (-(1 / 50 : ℝ))) := by ring
  · push_neg at hη_le
    obtain ⟨X_hi, hXhi_gt1, hHi_η⟩ := hHi η hη_le hη6
    obtain ⟨X_u, hXu_gt1, hU_η⟩ := hU η hη_le hη6
    refine ⟨max (Real.exp 10000) (max X_hi X_u),
      lt_of_lt_of_le (by linarith [Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 10000)])
        (le_max_left _ _), ?_⟩
    intro X₀ X T P Q J f t₁ hVal hSqrtX hX₀X hXmin hT1 hTX hfMult hfBound ht₁ hMin
    have hX_exp : Real.exp 10000 ≤ X := (le_max_left _ _).trans hXmin
    have hX_hi : X_hi ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hXmin
    have hX_u : X_u ≤ X := ((le_max_right _ _).trans (le_max_right _ _)).trans hXmin
    -- Pointwise covering of ℝ by T₁(2/13) ∪ (⋃_{2 ≤ j ≤ J} T_j(2/13)) ∪ U(2/13)
    have hpt : ∀ t : ℝ,
        (if t ∈ mrTjSet f P Q η 1 ∧ t ∈ highFreqT1 f t₁ X then
          ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2
        else 0) ≤
        (if t ∈ mrTjSet f P Q ((2 : ℝ) / 13) 1 ∧ t ∈ highFreqT1 f t₁ X then
          ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2
        else 0) +
        (∑ j ∈ Finset.Icc 2 J,
          if t ∈ mrTjSet f P Q ((2 : ℝ) / 13) j ∧ t ∈ highFreqT1 f t₁ X then
            ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2
          else 0) +
        (if t ∈ mrUSet f P Q ((2 : ℝ) / 13) J ∧ t ∈ highFreqT1 f t₁ X then
          ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2
        else 0) := by
      intro t
      have h1_nn : 0 ≤ (if t ∈ mrTjSet f P Q ((2 : ℝ) / 13) 1 ∧ t ∈ highFreqT1 f t₁ X then
          ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2 else 0) := by
        split_ifs <;> positivity
      have h2_nn : 0 ≤ ∑ j ∈ Finset.Icc 2 J,
          if t ∈ mrTjSet f P Q ((2 : ℝ) / 13) j ∧ t ∈ highFreqT1 f t₁ X then
            ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2 else 0 :=
        Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
      have h3_nn : 0 ≤ (if t ∈ mrUSet f P Q ((2 : ℝ) / 13) J ∧ t ∈ highFreqT1 f t₁ X then
          ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2 else 0) := by
        split_ifs <;> positivity
      by_cases ht : t ∈ mrTjSet f P Q η 1 ∧ t ∈ highFreqT1 f t₁ X
      · rw [if_pos ht]
        by_cases hu : t ∈ mrUSet f P Q ((2 : ℝ) / 13) J
        · have h3 : (if t ∈ mrUSet f P Q ((2 : ℝ) / 13) J ∧ t ∈ highFreqT1 f t₁ X then
              ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2 else 0) =
              ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2 :=
            if_pos ⟨hu, ht.2⟩
          linarith
        · unfold mrUSet at hu
          simp only [Set.mem_setOf_eq, not_forall, Classical.not_not] at hu
          obtain ⟨j, hj, htj⟩ := hu
          by_cases hj1 : j = 1
          · subst hj1
            rw [if_pos ⟨htj, ht.2⟩]; linarith
          · have hj2 : j ∈ Finset.Icc 2 J := by
              have := Finset.mem_Icc.mp hj
              exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
            have hsingle : ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2 ≤
                ∑ k ∈ Finset.Icc 2 J,
                  if t ∈ mrTjSet f P Q ((2 : ℝ) / 13) k ∧ t ∈ highFreqT1 f t₁ X then
                    ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2
                  else 0 := by
              have hle := Finset.single_le_sum
                (f := fun k => if t ∈ mrTjSet f P Q ((2 : ℝ) / 13) k ∧ t ∈ highFreqT1 f t₁ X then
                  ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2 else 0)
                (fun _ _ => by dsimp only; split_ifs <;> positivity) hj2
              have hmem : t ∈ mrTjSet f P Q ((2 : ℝ) / 13) j ∧ t ∈ highFreqT1 f t₁ X := ⟨htj, ht.2⟩
              simpa [hmem] using hle
            linarith
      · rw [if_neg ht]; linarith
    -- Integrability of all 4 integrands
    have hint_lhs := intervalIntegrable_ind_fl2 P Q J f t₁ X T
      (measurableSet_mrTjSet_fl2 f P Q η 1)
    have hint_1 := intervalIntegrable_ind_fl2 P Q J f t₁ X T
      (measurableSet_mrTjSet_fl2 f P Q ((2 : ℝ) / 13) 1)
    have hint_2 : IntervalIntegrable (fun t : ℝ =>
        ∑ j ∈ Finset.Icc 2 J,
          if t ∈ mrTjSet f P Q ((2 : ℝ) / 13) j ∧ t ∈ highFreqT1 f t₁ X then
            ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2
          else 0) volume (-T) T := by
      induction (Finset.Icc 2 J) using Finset.induction_on with
      | empty => simpa using (intervalIntegrable_const (c := (0 : ℝ)))
      | @insert i s hi ih =>
        have hfun : (fun t : ℝ => ∑ j ∈ insert i s,
            if t ∈ mrTjSet f P Q ((2 : ℝ) / 13) j ∧ t ∈ highFreqT1 f t₁ X then
              ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2
            else 0) =
            fun t : ℝ =>
              (if t ∈ mrTjSet f P Q ((2 : ℝ) / 13) i ∧ t ∈ highFreqT1 f t₁ X then
                ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2
              else 0) +
              ∑ j ∈ s,
                if t ∈ mrTjSet f P Q ((2 : ℝ) / 13) j ∧ t ∈ highFreqT1 f t₁ X then
                  ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2
                else 0 := by funext t; exact Finset.sum_insert hi
        rw [hfun]
        exact (intervalIntegrable_ind_fl2 P Q J f t₁ X T
          (measurableSet_mrTjSet_fl2 f P Q ((2 : ℝ) / 13) i)).add ih
    have hint_3 := intervalIntegrable_ind_fl2 P Q J f t₁ X T
      (measurableSet_mrUSet_fl2 f P Q ((2 : ℝ) / 13) J)
    have hmono := intervalIntegral.integral_mono_on (by linarith : -T ≤ T)
      hint_lhs ((hint_1.add hint_2).add hint_3) (fun t _ => hpt t)
    rw [intervalIntegral.integral_add (hint_1.add hint_2) hint_3,
        intervalIntegral.integral_add hint_1 hint_2] at hmono
    -- Bound the 3 pieces
    have hb1 := hCore η ((2 : ℝ) / 13) X₀ X T P Q J f t₁ hη0 hη6 (by norm_num) hη_le.le
      hVal hSqrtX hX₀X hX_exp hT1 hTX hfMult hfBound (Or.inr (Or.inl le_rfl))
    have hb2 := hHi_η X₀ X T P Q J f t₁ hVal hSqrtX hX₀X hX_hi hT1 hTX hfMult hfBound ht₁ hMin
    have hb3 := hU_η X₀ X T P Q J f t₁ hVal hSqrtX hX₀X hX_u hT1 hTX hfMult hfBound ht₁ hMin
    linarith

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare
