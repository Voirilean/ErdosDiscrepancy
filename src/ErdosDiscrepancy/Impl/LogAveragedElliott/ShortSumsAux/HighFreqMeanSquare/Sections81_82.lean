import Mathlib
import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare.Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare.Sections81_82.SubsetBuchstab
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare.Sections81_82.HigherLevels
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare.Sections81_82.FirstLevel

noncomputable section

open scoped BigOperators Classical
open MeasureTheory
open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.Defs

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare

private lemma continuous_mrQPoly_line (c : ℕ → ℂ) (P Q v H : ℝ) :
    Continuous fun t : ℝ => mrQPoly c P Q v H ((1 : ℂ) + (t : ℂ) * Complex.I) := by
  unfold mrQPoly
  refine continuous_finset_sum _ fun p hp => ?_
  have hp2 : 2 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
  have hp0 : (p : ℂ) ≠ 0 := by
    exact_mod_cast (show p ≠ 0 by omega)
  have hlin : Continuous fun t : ℝ =>
      ((1 : ℂ) + (t : ℂ) * Complex.I) * Complex.log (p : ℂ) :=
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).mul continuous_const
  have hEq : (fun t : ℝ => c p / (p : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)) =
      fun t : ℝ => c p / Complex.exp (((1 : ℂ) + (t : ℂ) * Complex.I) * Complex.log (p : ℂ)) := by
    funext t
    rw [Complex.cpow_def_of_ne_zero hp0, mul_comm (Complex.log (p : ℂ))]
  rw [hEq]
  exact continuous_const.div (Complex.continuous_exp.comp hlin) (fun _ => Complex.exp_ne_zero _)

private lemma measurableSet_mrTjSet (f : ℕ → ℂ) (P Q : ℕ → ℝ) (η : ℝ) (j : ℕ) :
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
    exact isClosed_le (continuous_mrQPoly_line f (P j) (Q j) (v : ℝ) (mrH (P 1) (Q 1) η j)).norm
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
        (continuous_mrQPoly_line f (P i) (Q i) (v : ℝ) (mrH (P 1) (Q 1) η i)).norm).measurableSet
    · simp [hv]
  exact h1.inter h2

private lemma intervalIntegrable_tj_term (P Q : ℕ → ℝ) (J : ℕ) (f : ℕ → ℂ)
    (η t₁ X T : ℝ) (j : ℕ) :
    IntervalIntegrable (fun t : ℝ =>
      if t ∈ mrTjSet f P Q η j ∧ t ∈ highFreqT1 f t₁ X then
        ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2
      else 0) volume (-T) T := by
  have hcont : Continuous fun t : ℝ =>
      ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2 :=
    (continuous_dirPolyTypical_line P Q J f X).norm.pow 2
  have hmeas : MeasurableSet (mrTjSet f P Q η j ∩ highFreqT1 f t₁ X) :=
    (measurableSet_mrTjSet f P Q η j).inter (measurableSet_highFreqT1 f t₁ X)
  have hfun : (fun t : ℝ =>
      if t ∈ mrTjSet f P Q η j ∧ t ∈ highFreqT1 f t₁ X then
        ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2
      else 0) =
      (mrTjSet f P Q η j ∩ highFreqT1 f t₁ X).indicator
        (fun t : ℝ => ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2) := by
    funext t
    simp [Set.indicator, Set.mem_inter_iff]
  rw [hfun]
  constructor
  · exact (hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator hmeas
  · exact (hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator hmeas

/-- Assembly of MR §§8.1–8.2 (`HighFreqTjBoundStatement`) from `M02D7F2A`, `M02D7F2B`,
and `M02D7F2C`. -/
theorem high_freq_tj_bound :
    (∃ C : ℝ, 0 < C ∧
      ∀ (H P Q X T : ℝ) (a b c : ℕ → ℂ),
        1 ≤ H → 1 ≤ P → P ≤ Q → Q ≤ X → 1 ≤ T → 1 ≤ X →
        (∀ n, ‖a n‖ ≤ 1) → (∀ n, ‖b n‖ ≤ 1) → (∀ n, ‖c n‖ ≤ 1) →
        (∀ (m p : ℕ), p.Prime → P ≤ (p : ℝ) → (p : ℝ) ≤ Q → ¬ p ∣ m →
          a (m * p) = b m * c p) →
        (∫ t in (-T)..T,
            ‖∑ n ∈ Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊,
                a n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) ≤
          C * ((H * Real.log (Q / P) + 1) *
                ∑ v ∈ mrI H P Q,
                  ∫ t in (-T)..T,
                    ‖mrQPoly c P Q (v : ℝ) H ((1 : ℂ) + (t : ℂ) * Complex.I) *
                      mrRPoly b P Q (v : ℝ) H X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2
              + ((T + X) / X) * (mrNoIntervalPrimeSum a P Q X + 1 / H + 1 / P + Q / X))) →
    HighFreqTjBoundStatement := by
  intro _hBuchstab
  obtain ⟨C₁, hC₁pos, h₁⟩ := high_freq_tj_first_level ramare_error_l2_bound
  obtain ⟨C₂, hC₂pos, h₂⟩ := high_freq_tj_higher_levels ramare_error_l2_bound
  refine ⟨C₁ + C₂, by linarith, ?_⟩
  intro η hη0 hη6
  obtain ⟨X₁, hX₁, hb₁⟩ := h₁ η hη0 hη6
  obtain ⟨X₂, hX₂, hb₂⟩ := h₂ η hη0 hη6
  refine ⟨max X₁ X₂, lt_of_lt_of_le hX₁ (le_max_left _ _), ?_⟩
  intro X₀ X T P Q J f t₁ hVal hSqrtX hX₀X hXmin hT1 hTX hfMult hfBound ht₁ hMin
  have h1 := hb₁ X₀ X T P Q J f t₁ hVal hSqrtX hX₀X ((le_max_left _ _).trans hXmin)
    hT1 hTX hfMult hfBound ht₁ hMin
  have h2 := hb₂ X₀ X T P Q J f t₁ hVal hSqrtX hX₀X ((le_max_right _ _).trans hXmin)
    hT1 hTX hfMult hfBound ht₁ hMin
  have hIcc : Finset.Icc 1 J = insert 1 (Finset.Icc 2 J) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    have hJ1 : 1 ≤ J := hVal.J_one_le
    omega
  have hnotmem : (1 : ℕ) ∉ Finset.Icc 2 J := by
    simp
  have hsum_eq : (fun t : ℝ =>
      ∑ j ∈ Finset.Icc 1 J,
        if t ∈ mrTjSet f P Q η j ∧ t ∈ highFreqT1 f t₁ X then
          ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2
        else 0) =
      fun t : ℝ =>
        (if t ∈ mrTjSet f P Q η 1 ∧ t ∈ highFreqT1 f t₁ X then
          ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2
        else 0) +
        ∑ j ∈ Finset.Icc 2 J,
          if t ∈ mrTjSet f P Q η j ∧ t ∈ highFreqT1 f t₁ X then
            ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2
          else 0 := by
    funext t
    rw [hIcc, Finset.sum_insert hnotmem]
  rw [hsum_eq]
  have hint1 : IntervalIntegrable (fun t : ℝ =>
      if t ∈ mrTjSet f P Q η 1 ∧ t ∈ highFreqT1 f t₁ X then
        ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2
      else 0) volume (-T) T :=
    intervalIntegrable_tj_term P Q J f η t₁ X T 1
  have hint2 : IntervalIntegrable (fun t : ℝ =>
      ∑ j ∈ Finset.Icc 2 J,
        if t ∈ mrTjSet f P Q η j ∧ t ∈ highFreqT1 f t₁ X then
          ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2
        else 0) volume (-T) T := by
    induction (Finset.Icc 2 J) using Finset.induction_on with
    | empty =>
      simpa using (intervalIntegrable_const (c := (0 : ℝ)))
    | @insert i s hi ih =>
      have hfun : (fun t : ℝ => ∑ j ∈ insert i s,
          if t ∈ mrTjSet f P Q η j ∧ t ∈ highFreqT1 f t₁ X then
            ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2
          else 0) =
          fun t : ℝ =>
            (if t ∈ mrTjSet f P Q η i ∧ t ∈ highFreqT1 f t₁ X then
              ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2
            else 0) +
            ∑ j ∈ s,
              if t ∈ mrTjSet f P Q η j ∧ t ∈ highFreqT1 f t₁ X then
                ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2
              else 0 := by
        funext t; exact Finset.sum_insert hi
      rw [hfun]
      exact (intervalIntegrable_tj_term P Q J f η t₁ X T i).add ih
  rw [intervalIntegral.integral_add hint1 hint2]
  linarith

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare
