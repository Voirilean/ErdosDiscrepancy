import Mathlib

/-!
# MR §4 Lemma 7 (part 1): unit-interval sampling inequality

For continuous nonnegative functions `f, g : ℝ → ℝ` with `|f'(x)| ≤ g(x)` everywhere,
and any `1`-separated finite set `S ⊆ [-R, R - 1]`, we prove
`∑ t ∈ S, f t ≤ ∫ x in (-R)..R, (f x + g x)`.
-/

noncomputable section

open scoped BigOperators
open MeasureTheory Set

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare

/-- Single-point unit-interval comparison:
`f t ≤ ∫ x in t..(t + 1), (f x + g x)` whenever `f, g` are continuous, `g ≥ 0`,
and `|f'(x)| ≤ g(x)` everywhere. -/
private lemma point_le_unit_interval_integral (f g : ℝ → ℝ) (t : ℝ)
    (hf : Continuous f) (hg : Continuous g)
    (hgn : ∀ x, 0 ≤ g x)
    (hd : ∀ x, ∃ d : ℝ, HasDerivAt f d x ∧ |d| ≤ g x) :
    f t ≤ ∫ x in t..(t + 1), (f x + g x) := by
  let H : ℝ → ℝ := fun x => f x + ∫ u in t..x, g u
  have hH_hasDeriv : ∀ x, ∃ d' : ℝ, HasDerivAt H d' x ∧ 0 ≤ d' := by
    intro x
    obtain ⟨d, hfd, hdg⟩ := hd x
    have hgd : HasDerivAt (fun y => ∫ u in t..y, g u) (g x) x :=
      intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable t x)
        (hg.stronglyMeasurableAtFilter volume (nhds x)) hg.continuousAt
    refine ⟨d + g x, hfd.add hgd, ?_⟩
    have := (abs_le.mp hdg).1
    linarith
  have hH_mono : Monotone H := by
    apply monotone_of_deriv_nonneg
    · intro x
      obtain ⟨d', hd', _⟩ := hH_hasDeriv x
      exact hd'.differentiableAt
    · intro x
      obtain ⟨d', hd', hd'0⟩ := hH_hasDeriv x
      simpa [hd'.deriv] using hd'0
  have hpoint : ∀ x ∈ Set.Icc t (t + 1), f t ≤ f x + ∫ u in t..(t + 1), g u := by
    intro x hx
    have htx : H t ≤ H x := hH_mono hx.1
    have hHt : H t = f t := by simp [H]
    have hsplit : (∫ u in t..x, g u) + (∫ u in x..(t + 1), g u) = ∫ u in t..(t + 1), g u :=
      intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable t x)
        (hg.intervalIntegrable x (t + 1))
    have hrem : 0 ≤ ∫ u in x..(t + 1), g u :=
      intervalIntegral.integral_nonneg hx.2 (fun u _ => hgn u)
    have hle : ∫ u in t..x, g u ≤ ∫ u in t..(t + 1), g u := by linarith
    rw [hHt] at htx
    dsimp only [H] at htx
    linarith
  have hint :
      (∫ _ in t..(t + 1), f t) ≤ ∫ x in t..(t + 1), (f x + ∫ u in t..(t + 1), g u) := by
    refine intervalIntegral.integral_mono_on (by linarith)
      (continuous_const.intervalIntegrable t (t + 1))
      ((hf.add continuous_const).intervalIntegrable t (t + 1)) ?_
    intro x hx
    exact hpoint x hx
  have hlhs : (∫ _ in t..(t + 1), f t) = f t := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hrhs :
      (∫ x in t..(t + 1), (f x + ∫ u in t..(t + 1), g u)) =
        ∫ x in t..(t + 1), (f x + g x) := by
    rw [intervalIntegral.integral_add (hf.intervalIntegrable t (t + 1))
          (continuous_const.intervalIntegrable t (t + 1)),
        intervalIntegral.integral_const, smul_eq_mul]
    have h1 : (t + 1 - t) * (∫ u in t..(t + 1), g u) = ∫ u in t..(t + 1), g u := by ring
    rw [h1, ← intervalIntegral.integral_add (hf.intervalIntegrable t (t + 1))
          (hg.intervalIntegrable t (t + 1))]
  linarith

/-- **MR §4 Lemma 7 (unit-interval sampling inequality)**:
For continuous nonnegative `f, g : ℝ → ℝ` with `|f'(x)| ≤ g(x)` everywhere,
and a `1`-separated finite set `S` with `[t, t + 1] ⊆ [-R, R]` for all `t ∈ S`,
`∑ t ∈ S, f t ≤ ∫ x in (-R)..R, (f x + g x)`. -/
theorem unit_interval_sampling (f g : ℝ → ℝ) (R : ℝ) (S : Finset ℝ)
    (hf : Continuous f) (hg : Continuous g)
    (hn : ∀ x, 0 ≤ f x) (hgn : ∀ x, 0 ≤ g x)
    (hd : ∀ x, ∃ d : ℝ, HasDerivAt f d x ∧ |d| ≤ g x)
    (hR : 0 ≤ R)
    (hS : ∀ t ∈ S, -R ≤ t ∧ t + 1 ≤ R)
    (hsep : ∀ t ∈ S, ∀ r ∈ S, t ≠ r → 1 ≤ |t - r|) :
    ∑ t ∈ S, f t ≤ ∫ x in (-R)..R, f x + g x := by
  have hsum_le : ∑ t ∈ S, f t ≤ ∑ t ∈ S, ∫ x in Set.Ioc t (t + 1), (f x + g x) := by
    refine Finset.sum_le_sum ?_
    intro t _
    have h1 := point_le_unit_interval_integral f g t hf hg hgn hd
    rwa [intervalIntegral.integral_of_le (by linarith : t ≤ t + 1)] at h1
  have hdisj : (S : Set ℝ).PairwiseDisjoint (fun t => Set.Ioc t (t + 1)) := by
    intro t ht r hr hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hxt hxr
    have hsep' := hsep t ht r hr hne
    rw [le_abs] at hsep'
    rcases hsep' with h1 | h2
    · linarith [hxt.1, hxr.2]
    · linarith [hxt.2, hxr.1]
  have hint_each : ∀ t ∈ S, IntegrableOn (fun x => f x + g x) (Set.Ioc t (t + 1)) volume := by
    intro t _
    exact ((hf.add hg).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hbiUnion :
      (∑ t ∈ S, ∫ x in Set.Ioc t (t + 1), (f x + g x)) =
        ∫ x in (⋃ t ∈ S, Set.Ioc t (t + 1)), (f x + g x) := by
    exact (MeasureTheory.integral_finset_biUnion S (fun _ _ => measurableSet_Ioc) hdisj
      hint_each).symm
  have hsub : (⋃ t ∈ S, Set.Ioc t (t + 1)) ⊆ Set.Ioc (-R) R := by
    refine Set.iUnion₂_subset ?_
    intro t ht x hx
    obtain ⟨h1, h2⟩ := hS t ht
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hle_big :
      (∫ x in (⋃ t ∈ S, Set.Ioc t (t + 1)), (f x + g x)) ≤
        ∫ x in Set.Ioc (-R) R, (f x + g x) := by
    refine MeasureTheory.setIntegral_mono_set
      (((hf.add hg).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self)
      (Filter.Eventually.of_forall (fun x => add_nonneg (hn x) (hgn x)))
      hsub.eventuallyLE
  have hbig_eq : (∫ x in Set.Ioc (-R) R, (f x + g x)) = ∫ x in (-R)..R, f x + g x :=
    (intervalIntegral.integral_of_le (by linarith : -R ≤ R)).symm
  linarith

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare
