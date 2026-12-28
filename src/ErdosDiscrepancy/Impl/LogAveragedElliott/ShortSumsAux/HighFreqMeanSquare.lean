import Mathlib
import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare.Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare.MeanValue
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare.PrimeLargeValue
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare.BuchstabV2
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare.Sections81_82
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare.Section83

/-!
# High-frequency (`T₁`) mean-square bound: MR §8.4 assembly (card `M02D7`)

Combines the five flat parallel subcards (`M02D7B2`, `M02D7C2`, `M02D7D2`,
`M02D7F2`, `M02D7G2`) to prove `HighFreqMeanSquareStatement`.
-/

noncomputable section

open scoped BigOperators Classical
open MeasureTheory
open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.Defs

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare

private lemma integrableOn_Icc_to_intervalIntegrable {φ : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (h : IntegrableOn φ (Set.Icc a b) volume) :
    IntervalIntegrable φ volume a b :=
  ⟨h.mono_set Set.Ioc_subset_Icc_self, by
    rw [Set.Ioc_eq_empty (not_lt.mpr hab)]
    exact integrableOn_empty⟩

private lemma continuous_mrQPoly (c : ℕ → ℂ) (P Q v H : ℝ) :
    Continuous fun t : ℝ =>
      mrQPoly c P Q v H ((1 : ℂ) + (t : ℂ) * Complex.I) := by
  unfold mrQPoly
  refine continuous_finset_sum _ fun p hp => ?_
  have hp_ge2 : 2 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlin : Continuous fun t : ℝ =>
      ((1 : ℂ) + (t : ℂ) * Complex.I) * Complex.log (p : ℂ) :=
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).mul continuous_const
  have hEq : (fun t : ℝ => c p / (p : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)) =
      fun t : ℝ => c p / Complex.exp (((1 : ℂ) + (t : ℂ) * Complex.I) * Complex.log (p : ℂ)) := by
    funext t
    rw [Complex.cpow_def_of_ne_zero hp_ne, mul_comm (Complex.log (p : ℂ))]
  rw [hEq]
  exact continuous_const.div (Complex.continuous_exp.comp hlin) (fun _ => Complex.exp_ne_zero _)

private lemma measurableSet_mrTjSet (f : ℕ → ℂ) (P Q : ℕ → ℝ) (η : ℝ) (j : ℕ) :
    MeasurableSet (mrTjSet f P Q η j) := by
  have hset : mrTjSet f P Q η j =
      (⋂ v ∈ mrI (mrH (P 1) (Q 1) η j) (P j) (Q j),
        {t : ℝ | ‖mrQPoly f (P j) (Q j) (v : ℝ) (mrH (P 1) (Q 1) η j)
            ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          Real.exp (-(mrAlpha η j * (v : ℝ) / mrH (P 1) (Q 1) η j))}) ∩
      (⋂ i ∈ Finset.Icc 1 (j - 1),
        ⋃ v ∈ mrI (mrH (P 1) (Q 1) η i) (P i) (Q i),
          {t : ℝ | Real.exp (-(mrAlpha η i * (v : ℝ) / mrH (P 1) (Q 1) η i)) <
            ‖mrQPoly f (P i) (Q i) (v : ℝ) (mrH (P 1) (Q 1) η i)
              ((1 : ℂ) + (t : ℂ) * Complex.I)‖}) := by
    ext t
    simp [mrTjSet]
  rw [hset]
  refine MeasurableSet.inter ?_ ?_
  · refine Finset.measurableSet_biInter _ fun v _ => ?_
    have hcont : Continuous fun t : ℝ =>
        ‖mrQPoly f (P j) (Q j) (v : ℝ) (mrH (P 1) (Q 1) η j)
          ((1 : ℂ) + (t : ℂ) * Complex.I)‖ :=
      (continuous_mrQPoly f (P j) (Q j) (v : ℝ) (mrH (P 1) (Q 1) η j)).norm
    exact measurableSet_Iic.preimage hcont.measurable
  · refine Finset.measurableSet_biInter _ fun i _ => ?_
    refine Finset.measurableSet_biUnion _ fun v _ => ?_
    have hcont : Continuous fun t : ℝ =>
        ‖mrQPoly f (P i) (Q i) (v : ℝ) (mrH (P 1) (Q 1) η i)
          ((1 : ℂ) + (t : ℂ) * Complex.I)‖ :=
      (continuous_mrQPoly f (P i) (Q i) (v : ℝ) (mrH (P 1) (Q 1) η i)).norm
    exact measurableSet_Ioi.preimage hcont.measurable

private lemma measurableSet_mrUSet (f : ℕ → ℂ) (P Q : ℕ → ℝ) (η : ℝ) (J : ℕ) :
    MeasurableSet (mrUSet f P Q η J) := by
  have hset : mrUSet f P Q η J = ⋂ j ∈ Finset.Icc 1 J, (mrTjSet f P Q η j)ᶜ := by
    ext t
    simp [mrUSet]
  rw [hset]
  exact Finset.measurableSet_biInter _ fun j _ => (measurableSet_mrTjSet f P Q η j).compl

set_option maxHeartbeats 800000 in
/-- Proof of `HighFreqMeanSquareStatement` (card `M02D7`) by MR §8.4 assembly. -/
theorem high_freq_mean_square : HighFreqMeanSquareStatement := by
  have hB : DirichletLargeValueStatement := dirichlet_large_value
  have hC : PrimeLargeValueStatement := prime_large_value hB
  have hD := buchstab_decomposition_v2
  rcases high_freq_tj_bound hD with ⟨C₁, hC₁pos, hF⟩
  rcases high_freq_u_bound hB hC hD with ⟨C₂, hC₂pos, hG⟩
  refine ⟨C₁ + C₂, by linarith, ?_⟩
  intro η hη0 hη1
  rcases hF η hη0 hη1 with ⟨X₁, hX₁, hFη⟩
  rcases hG η hη0 hη1 with ⟨X₂, hX₂, hGη⟩
  refine ⟨max X₁ X₂, lt_of_lt_of_le hX₁ (le_max_left _ _), ?_⟩
  intro X₀ X T P Q J f t₁ hV hX₀1 hX₀2 hXmin hT1 hT2 hf hf1 ht₁ hmin
  have hXge1 : X₁ ≤ X := le_trans (le_max_left _ _) hXmin
  have hXge2 : X₂ ≤ X := le_trans (le_max_right _ _) hXmin
  have hboundF := hFη X₀ X T P Q J f t₁ hV hX₀1 hX₀2 hXge1 hT1 hT2 hf hf1 ht₁ hmin
  have hboundG := hGη X₀ X T P Q J f t₁ hV hX₀1 hX₀2 hXge2 hT1 hT2 hf hf1 ht₁ hmin
  have hTle : -T ≤ T := by linarith
  let g : ℝ → ℝ := fun t =>
    ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2
  have hg_nonneg : ∀ t : ℝ, 0 ≤ g t := fun _ => pow_nonneg (norm_nonneg _) 2
  have hIntBase : IntegrableOn g (Set.Icc (-T) T) :=
    ((continuous_dirPolyTypical_line P Q J f X).norm.pow 2).continuousOn.integrableOn_Icc
  have hIntLHS : IntervalIntegrable
      (fun t : ℝ => highFreqMeanSquareIntegrand P Q J f t₁ t X) volume (-T) T :=
    integrableOn_Icc_to_intervalIntegrable hTle
      (highFreqMeanSquareIntegrand_integrableOn P Q J f t₁ X T)
  have hIntTjTerm : ∀ j ∈ Finset.Icc 1 J,
      IntervalIntegrable
        (fun t : ℝ => if t ∈ mrTjSet f P Q η j ∧ t ∈ highFreqT1 f t₁ X then g t else 0)
        volume (-T) T := by
    intro j _
    have hfun : (fun t : ℝ =>
        if t ∈ mrTjSet f P Q η j ∧ t ∈ highFreqT1 f t₁ X then g t else 0) =
      (mrTjSet f P Q η j ∩ highFreqT1 f t₁ X).indicator g := by
      funext t
      simp [Set.indicator, Set.mem_inter_iff]
    rw [hfun]
    exact integrableOn_Icc_to_intervalIntegrable hTle
      (hIntBase.indicator
        ((measurableSet_mrTjSet f P Q η j).inter (measurableSet_highFreqT1 f t₁ X)))
  have hIntTj : IntervalIntegrable
      (fun t : ℝ => ∑ j ∈ Finset.Icc 1 J,
        if t ∈ mrTjSet f P Q η j ∧ t ∈ highFreqT1 f t₁ X then g t else 0)
      volume (-T) T := by
    have heq : (∑ j ∈ Finset.Icc 1 J, fun t : ℝ =>
        if t ∈ mrTjSet f P Q η j ∧ t ∈ highFreqT1 f t₁ X then g t else 0) =
      (fun t : ℝ => ∑ j ∈ Finset.Icc 1 J,
        if t ∈ mrTjSet f P Q η j ∧ t ∈ highFreqT1 f t₁ X then g t else 0) := by
      funext t
      simp [Finset.sum_apply]
    rw [← heq]
    exact IntervalIntegrable.sum (Finset.Icc 1 J) hIntTjTerm
  have hIntU : IntervalIntegrable
      (fun t : ℝ => if t ∈ mrUSet f P Q η J ∧ t ∈ highFreqT1 f t₁ X then g t else 0)
      volume (-T) T := by
    have hfun : (fun t : ℝ =>
        if t ∈ mrUSet f P Q η J ∧ t ∈ highFreqT1 f t₁ X then g t else 0) =
      (mrUSet f P Q η J ∩ highFreqT1 f t₁ X).indicator g := by
      funext t
      simp [Set.indicator, Set.mem_inter_iff]
    rw [hfun]
    exact integrableOn_Icc_to_intervalIntegrable hTle
      (hIntBase.indicator
        ((measurableSet_mrUSet f P Q η J).inter (measurableSet_highFreqT1 f t₁ X)))
  have hpt : ∀ t ∈ Set.Icc (-T) T,
      highFreqMeanSquareIntegrand P Q J f t₁ t X ≤
        (∑ j ∈ Finset.Icc 1 J,
          if t ∈ mrTjSet f P Q η j ∧ t ∈ highFreqT1 f t₁ X then g t else 0) +
        (if t ∈ mrUSet f P Q η J ∧ t ∈ highFreqT1 f t₁ X then g t else 0) := by
    intro t _
    have hnonnegTj : 0 ≤ ∑ j ∈ Finset.Icc 1 J,
        if t ∈ mrTjSet f P Q η j ∧ t ∈ highFreqT1 f t₁ X then g t else 0 := by
      refine Finset.sum_nonneg fun j _ => ?_
      split_ifs
      · exact hg_nonneg t
      · exact le_rfl
    have hnonnegU : 0 ≤
        if t ∈ mrUSet f P Q η J ∧ t ∈ highFreqT1 f t₁ X then g t else 0 := by
      split_ifs
      · exact hg_nonneg t
      · exact le_rfl
    change (if t ∈ highFreqT1 f t₁ X then g t else 0) ≤ _
    by_cases ht1 : t ∈ highFreqT1 f t₁ X
    · rw [if_pos ht1]
      by_cases hU : t ∈ mrUSet f P Q η J
      · rw [if_pos ⟨hU, ht1⟩]
        linarith
      · simp only [mrUSet, Set.mem_setOf_eq, not_forall, not_not] at hU
        rcases hU with ⟨j₀, hj₀, htj₀⟩
        have hle_sum : g t ≤ ∑ j ∈ Finset.Icc 1 J,
            if t ∈ mrTjSet f P Q η j ∧ t ∈ highFreqT1 f t₁ X then g t else 0 := by
          have hmem := Finset.single_le_sum
            (f := fun j => if t ∈ mrTjSet f P Q η j ∧ t ∈ highFreqT1 f t₁ X then g t else 0)
            (fun j _ => by dsimp only; split_ifs; exact hg_nonneg t; exact le_rfl) hj₀
          simpa [htj₀, ht1] using hmem
        linarith
    · rw [if_neg ht1]
      linarith
  have hmono : (∫ t in (-T)..T, highFreqMeanSquareIntegrand P Q J f t₁ t X) ≤
      (∫ t in (-T)..T,
        ((∑ j ∈ Finset.Icc 1 J,
            if t ∈ mrTjSet f P Q η j ∧ t ∈ highFreqT1 f t₁ X then g t else 0) +
          (if t ∈ mrUSet f P Q η J ∧ t ∈ highFreqT1 f t₁ X then g t else 0))) :=
    intervalIntegral.integral_mono_on hTle hIntLHS (hIntTj.add hIntU) hpt
  have hadd : (∫ t in (-T)..T,
        ((∑ j ∈ Finset.Icc 1 J,
            if t ∈ mrTjSet f P Q η j ∧ t ∈ highFreqT1 f t₁ X then g t else 0) +
          (if t ∈ mrUSet f P Q η J ∧ t ∈ highFreqT1 f t₁ X then g t else 0))) =
      (∫ t in (-T)..T,
        ∑ j ∈ Finset.Icc 1 J,
          if t ∈ mrTjSet f P Q η j ∧ t ∈ highFreqT1 f t₁ X then g t else 0) +
      (∫ t in (-T)..T,
        if t ∈ mrUSet f P Q η J ∧ t ∈ highFreqT1 f t₁ X then g t else 0) :=
    intervalIntegral.integral_add hIntTj hIntU
  have hboundF' : (∫ t in (-T)..T,
      ∑ j ∈ Finset.Icc 1 J,
        if t ∈ mrTjSet f P Q η j ∧ t ∈ highFreqT1 f t₁ X then g t else 0) ≤
      C₁ * (T / (X / Q 1) + 1) *
        (Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η) +
          Real.log X ^ (-(1 / 50 : ℝ))) := hboundF
  have hboundG' : (∫ t in (-T)..T,
      if t ∈ mrUSet f P Q η J ∧ t ∈ highFreqT1 f t₁ X then g t else 0) ≤
      C₂ * (T / (X / Q 1) + 1) *
        (Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η) +
          Real.log X ^ (-(1 / 50 : ℝ))) := hboundG
  linarith

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare
