import Mathlib
import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Specs.MajorArcAux
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound
import ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux.MontgomeryVaughan

/-!
# MRT Proposition A.3: full mean-square bound on `[-T, T]` (card `M02D8A`)

Assembly of Proposition A.3 of Matomäki–Radziwiłł–Tao, *An averaged form of
Chowla's conjecture* (`arXiv:1503.05121v3`, Appendix A, p. 22):

* for `1 ≤ T ≤ X / 2`, choose a minimizer `t₁ ∈ [-X, X]` of `u ↦ primeDist f u X`;
  on the high-frequency set `T₁` apply `M02D7`
  (`HighFreqMeanSquare.high_freq_mean_square`);
  on the complement `|t - t₁| ≤ (log X)^{1/16}` square and integrate the
  pointwise bound `M02D5` (`LowFreqBound.low_freq_pointwise_bound`);
* for `T > X / 2`, apply the Montgomery–Vaughan mean value theorem
  (`HalaszAux.halaszMontgomeryVaughan`, card `H04`).
-/

noncomputable section

set_option maxHeartbeats 2000000

open scoped BigOperators Classical
open MeasureTheory
open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.Defs
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MajorArc
namespace PropA3

private lemma integrableOn_Icc_to_intervalIntegrable {φ : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (h : IntegrableOn φ (Set.Icc a b) volume) :
    IntervalIntegrable φ volume a b :=
  ⟨h.mono_set Set.Ioc_subset_Icc_self, by
    rw [Set.Ioc_eq_empty (not_lt.mpr hab)]
    exact integrableOn_empty⟩

/-! ## The minimizer of the prime distance on `[-X, X]` -/

private lemma continuous_primeDist (f : ℕ → ℂ) (X : ℝ) :
    Continuous fun u : ℝ => primeDist f u X := by
  unfold primeDist
  refine continuous_finset_sum _ ?_
  intro p hp
  have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
  have hp_ne : (p : ℂ) ≠ 0 := by
    have : p ≠ 0 := by have := hp_prime.two_le; omega
    exact_mod_cast this
  have hpow : Continuous fun u : ℝ => (p : ℂ) ^ (-(u : ℂ) * Complex.I) := by
    have hEq : (fun u : ℝ => (p : ℂ) ^ (-(u : ℂ) * Complex.I)) =
        fun u : ℝ => Complex.exp (Complex.log (p : ℂ) * (-(u : ℂ) * Complex.I)) := by
      funext u
      rw [Complex.cpow_def_of_ne_zero hp_ne]
    rw [hEq]
    refine Complex.continuous_exp.comp ?_
    have h1 : Continuous fun u : ℝ => -(u : ℂ) * Complex.I :=
      (Complex.continuous_ofReal.neg).mul continuous_const
    exact continuous_const.mul h1
  have hre : Continuous fun u : ℝ => (f p * (p : ℂ) ^ (-(u : ℂ) * Complex.I)).re :=
    Complex.continuous_re.comp (continuous_const.mul hpow)
  exact (continuous_const.sub hre).div_const _

private lemma exists_minimizer_primeDist (f : ℕ → ℂ) (X : ℝ) (hX : 0 ≤ X) :
    ∃ t₁ : ℝ, |t₁| ≤ X ∧ ∀ u : ℝ, |u| ≤ X → primeDist f t₁ X ≤ primeDist f u X := by
  have hcont : Continuous fun u : ℝ => primeDist f u X := continuous_primeDist f X
  have hne : (Set.Icc (-X) X).Nonempty := ⟨0, by constructor <;> linarith⟩
  obtain ⟨t₁, ht₁, hmin⟩ := (CompactIccSpace.isCompact_Icc (a := -X) (b := X)).exists_isMinOn hne hcont.continuousOn
  exact ⟨t₁, abs_le.mpr ht₁, fun u hu => hmin (abs_le.mp hu)⟩

/-! ## Elementary integral bound for the low-frequency region -/

/-- `∫_{-δ}^{δ} (1 + |u|)^{-2} du ≤ 2` for `δ ≥ 0`. -/
private lemma integral_inv_one_add_abs_sq_le (δ : ℝ) (hδ : 0 ≤ δ) :
    (∫ u in (-δ)..δ, 1 / (1 + |u|) ^ 2) ≤ 2 := by
  have hcont : Continuous fun u : ℝ => 1 / (1 + |u|) ^ 2 := by
    have h1 : Continuous fun u : ℝ => (1 : ℝ) + |u| := continuous_const.add continuous_abs
    exact continuous_const.div (h1.pow 2) (fun u => by
      have hpos : (0 : ℝ) < (1 + |u|) ^ 2 := by positivity
      exact ne_of_gt hpos)
  have hsplit : (∫ u in (-δ)..δ, 1 / (1 + |u|) ^ 2)
      = (∫ u in (-δ)..0, 1 / (1 + |u|) ^ 2) + (∫ u in (0 : ℝ)..δ, 1 / (1 + |u|) ^ 2) := by
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-δ) 0) (hcont.intervalIntegrable 0 δ)).symm
  have hneg : (∫ u in (-δ)..0, 1 / (1 + |u|) ^ 2)
      = ∫ u in (0 : ℝ)..δ, 1 / (1 + u) ^ 2 := by
    have hcomp := intervalIntegral.integral_comp_neg
      (f := fun u : ℝ => 1 / (1 + |u|) ^ 2) (a := (0 : ℝ)) (b := δ)
    rw [show -(0 : ℝ) = 0 by ring] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr (fun u hu => ?_)
    have hu0 : 0 ≤ u := by
      have hu' : u ∈ Set.Icc (0 : ℝ) δ := by rwa [Set.uIcc_of_le hδ] at hu
      exact hu'.1
    simp [abs_of_nonneg hu0]
  have hpos_eq : (∫ u in (0 : ℝ)..δ, 1 / (1 + |u|) ^ 2)
      = ∫ u in (0 : ℝ)..δ, 1 / (1 + u) ^ 2 := by
    refine intervalIntegral.integral_congr (fun u hu => ?_)
    have hu0 : 0 ≤ u := by
      have hu' : u ∈ Set.Icc (0 : ℝ) δ := by rwa [Set.uIcc_of_le hδ] at hu
      exact hu'.1
    simp [abs_of_nonneg hu0]
  have hFTC : (∫ u in (0 : ℝ)..δ, 1 / (1 + u) ^ 2) = 1 - (1 + δ)⁻¹ := by
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) δ,
        HasDerivAt (fun v : ℝ => -(1 + v)⁻¹) (1 / (1 + u) ^ 2) u := by
      intro u hu
      have hu0 : 0 ≤ u := by
        have hu' : u ∈ Set.Icc (0 : ℝ) δ := by rwa [Set.uIcc_of_le hδ] at hu
        exact hu'.1
      have h1 : HasDerivAt (fun v : ℝ => 1 + v) 1 u := by
        simpa using (hasDerivAt_id u).const_add 1
      have h2 : HasDerivAt (fun v : ℝ => (1 + v)⁻¹) (-1 / (1 + u) ^ 2) u := by
        have hne : (1 : ℝ) + u ≠ 0 := by
          have hpos : (0 : ℝ) < 1 + u := by linarith [hu0]
          exact ne_of_gt hpos
        simpa using h1.inv hne
      have h3 : HasDerivAt (fun v : ℝ => -((1 + v)⁻¹)) (1 / (1 + u) ^ 2) u := by
        have := h2.neg
        simpa [neg_div, neg_neg] using this
      simpa [one_div, neg_div] using h3
    have hint : IntervalIntegrable (fun u : ℝ => 1 / (1 + u) ^ 2) volume 0 δ := by
      have hcontOn : ContinuousOn (fun u : ℝ => 1 / (1 + u) ^ 2) (Set.Icc 0 δ) := by
        refine continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2) ?_
        intro u hu
        have hpos : (0 : ℝ) < (1 + u) ^ 2 := by
          have : 0 ≤ u := hu.1
          positivity
        exact ne_of_gt hpos
      exact integrableOn_Icc_to_intervalIntegrable hδ hcontOn.integrableOn_Icc
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    rw [h]
    have h0 : (1 : ℝ) + 0 = 1 := by norm_num
    rw [h0, inv_one]
    ring
  have hle1 : (∫ u in (0 : ℝ)..δ, 1 / (1 + u) ^ 2) ≤ 1 := by
    rw [hFTC]
    have : (0 : ℝ) ≤ (1 + δ)⁻¹ := by positivity
    linarith
  calc (∫ u in (-δ)..δ, 1 / (1 + |u|) ^ 2)
      = (∫ u in (-δ)..0, 1 / (1 + |u|) ^ 2) + (∫ u in (0 : ℝ)..δ, 1 / (1 + |u|) ^ 2) := hsplit
    _ = (∫ u in (0 : ℝ)..δ, 1 / (1 + u) ^ 2) + (∫ u in (0 : ℝ)..δ, 1 / (1 + u) ^ 2) := by
        rw [hneg, hpos_eq]
    _ = 2 * (∫ u in (0 : ℝ)..δ, 1 / (1 + u) ^ 2) := by ring
    _ ≤ 2 * 1 := by linarith
    _ = 2 := by norm_num

/-! ## The low-frequency complement bound -/

private lemma low_freq_complement_bound
    {C3 : ℝ} (hC3 : 0 < C3)
    (hLF : ∀ (η X₀ X M t₁ : ℝ) (P Q : ℕ → ℝ) (J : ℕ) (f : ℕ → ℂ),
      ValidIntervals η X₀ P Q J → Real.sqrt X ≤ X₀ → X₀ ≤ X →
      IsCompletelyMultiplicative f → (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) →
      -X ≤ t₁ → t₁ ≤ X →
      primeDist f t₁ X < (1 / 8 : ℝ) * Real.log (Real.log X) →
      0 ≤ M → (∀ u : ℝ, |u| ≤ X → M ≤ primeDist f u X) →
      ∀ t : ℝ, |t| ≤ X / 2 → |t - t₁| ≤ (Real.log X) ^ (1 / 16 : ℝ) →
        ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ≤
          C3 * (Real.exp (-(M / 2)) / (1 + |t - t₁|) + (Real.log X) ^ (-(1 / 16 : ℝ))))
    {η X₀ X T M t₁ : ℝ} {P Q : ℕ → ℝ} {J : ℕ} {f : ℕ → ℂ}
    (hV : ValidIntervals η X₀ P Q J)
    (hsqrt : Real.sqrt X ≤ X₀) (hX0X : X₀ ≤ X) (hX : 10 ≤ X) (hT1 : 1 ≤ T)
    (hTX : T ≤ X / 2)
    (hfmult : IsCompletelyMultiplicative f) (hf1 : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1)
    (ht₁lo : -X ≤ t₁) (ht₁hi : t₁ ≤ X)
    (hsmall : primeDist f t₁ X < (1 / 8 : ℝ) * Real.log (Real.log X))
    (hM0 : 0 ≤ M) (hMdist : ∀ u : ℝ, |u| ≤ X → M ≤ primeDist f u X) :
    (∫ t in (-T)..T,
        if t ∈ highFreqT1 f t₁ X then (0 : ℝ)
        else ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2)
      ≤ 8 * C3 ^ 2 * (Real.exp (-M) + (Real.log X) ^ (-(1 / 16 : ℝ))) := by
  set δ : ℝ := (Real.log X) ^ (1 / 16 : ℝ) with hδdef
  set E : ℝ := Real.exp (-(M / 2)) with hEdef
  set ε : ℝ := (Real.log X) ^ (-(1 / 16 : ℝ)) with hεdef
  have hlog10 : 1 ≤ Real.log 10 := by
    have h1 : Real.exp 1 ≤ 10 := by
      have := Real.exp_one_lt_d9
      linarith
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  have hlogX_ge : 1 ≤ Real.log X := le_trans hlog10 (Real.log_le_log (by norm_num) hX)
  have hlogX_pos : 0 < Real.log X := by linarith
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hlogX_pos _
  have hδ_nonneg : 0 ≤ δ := le_of_lt hδ_pos
  have hε_eq : ε = δ⁻¹ := by
    rw [hεdef, hδdef, Real.rpow_neg hlogX_pos.le]
  have hεpos : 0 < ε := by rw [hε_eq]; positivity
  have hEpos : 0 < E := Real.exp_pos _
  have hE_sq : E ^ 2 = Real.exp (-M) := by
    rw [hEdef, pow_two, ← Real.exp_add]
    congr 1
    ring
  let F : ℝ → ℂ := fun t => dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X
  let ψ : ℝ → ℝ := fun t => (C3 * (E / (1 + |t - t₁|) + ε)) ^ 2
  let S : Set ℝ := Set.Icc (t₁ - δ) (t₁ + δ)
  let g : ℝ → ℝ := fun t => if t ∈ highFreqT1 f t₁ X then 0 else ‖F t‖ ^ 2
  have hψ_nonneg : ∀ x : ℝ, 0 ≤ ψ x := by
    intro x
    have hden : 0 < 1 + |x - t₁| := by positivity
    have hfrac : 0 ≤ E / (1 + |x - t₁|) := div_nonneg (le_of_lt hEpos) hden.le
    have : 0 ≤ C3 * (E / (1 + |x - t₁|) + ε) :=
      mul_nonneg (le_of_lt hC3) (by linarith)
    exact sq_nonneg _
  have hS_meas : MeasurableSet S := measurableSet_Icc
  have hψ_cont : Continuous ψ := by
    have h1 : Continuous fun t : ℝ => |t - t₁| :=
      continuous_abs.comp (continuous_id.sub continuous_const)
    have h2 : Continuous fun t : ℝ => (1 : ℝ) + |t - t₁| := continuous_const.add h1
    have h3 : Continuous fun t : ℝ => E / (1 + |t - t₁|) :=
      continuous_const.div h2 (fun t => by have := abs_nonneg (t - t₁); linarith)
    exact (continuous_const.mul (h3.add continuous_const)).pow 2
  have hg_le : ∀ t ∈ Set.Icc (-T) T, g t ≤ S.indicator ψ t := by
    intro t ht
    have ht_abs : |t| ≤ X / 2 := by
      have h1 : |t| ≤ T := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
      linarith
    by_cases hmem : t ∈ highFreqT1 f t₁ X
    · have hnonneg : 0 ≤ S.indicator ψ t := Set.indicator_nonneg (fun x _ => hψ_nonneg x) t
      simp only [g, if_pos hmem]
      exact hnonneg
    · have hleδ : |t - t₁| ≤ δ := by
        by_contra hgt
        exact hmem (Or.inr (not_le.mp hgt))
      have hS : t ∈ S := by
        change t ∈ Set.Icc (t₁ - δ) (t₁ + δ)
        constructor
        · have := (abs_le.mp hleδ).1; linarith
        · have := (abs_le.mp hleδ).2; linarith
      have hpt := hLF η X₀ X M t₁ P Q J f hV hsqrt hX0X hfmult hf1 ht₁lo ht₁hi
        hsmall hM0 hMdist t ht_abs hleδ
      have hsq : ‖F t‖ ^ 2 ≤ ψ t := by
        have hnonneg : 0 ≤ ‖F t‖ := norm_nonneg _
        have h2 := pow_le_pow_left₀ hnonneg hpt 2
        simpa only [ψ, F] using h2
      simp only [g, if_neg hmem]
      have hΦψ : S.indicator ψ t = ψ t := Set.indicator_of_mem hS ψ
      rw [hΦψ]
      exact hsq
  have hF_cont : Continuous F := continuous_dirPolyTypical_line P Q J f X
  have hg_int : IntervalIntegrable g volume (-T) T := by
    have hcont : Continuous fun t : ℝ => ‖F t‖ ^ 2 := (hF_cont.norm).pow 2
    have hIcc : IntegrableOn (fun t : ℝ => ‖F t‖ ^ 2) (Set.Icc (-T) T) :=
      hcont.continuousOn.integrableOn_Icc
    have hmeas : MeasurableSet (highFreqT1 f t₁ X) := measurableSet_highFreqT1 f t₁ X
    have hEq : g = (highFreqT1 f t₁ X)ᶜ.indicator (fun t : ℝ => ‖F t‖ ^ 2) := by
      funext t
      by_cases h : t ∈ highFreqT1 f t₁ X <;> simp [g, Set.indicator, h]
    rw [hEq]
    exact integrableOn_Icc_to_intervalIntegrable (by linarith) (hIcc.indicator hmeas.compl)
  have hΦ_int : IntervalIntegrable (S.indicator ψ) volume (-T) T := by
    have hIcc : IntegrableOn ψ (Set.Icc (-T) T) :=
      hψ_cont.continuousOn.integrableOn_Icc
    exact integrableOn_Icc_to_intervalIntegrable (by linarith) (hIcc.indicator hS_meas)
  have hmono : (∫ t in (-T)..T, g t) ≤ (∫ t in (-T)..T, S.indicator ψ t) :=
    intervalIntegral.integral_mono_on (by linarith) hg_int hΦ_int hg_le
  have hΦ_eq_set : (∫ t in (-T)..T, S.indicator ψ t) = ∫ t in Set.Ioc (-T) T, S.indicator ψ t :=
    intervalIntegral.integral_of_le (by linarith)
  have hstep1 : ∫ t in Set.Ioc (-T) T, S.indicator ψ t = ∫ t in Set.Ioc (-T) T ∩ S, ψ t :=
    MeasureTheory.setIntegral_indicator hS_meas
  have hsubset : Set.Ioc (-T) T ∩ S ⊆ Set.Ioc (t₁ - 2 * δ) (t₁ + 2 * δ) := by
    intro x hx
    have hxS : x ∈ S := hx.2
    change x ∈ Set.Icc (t₁ - δ) (t₁ + δ) at hxS
    exact ⟨by linarith [hxS.1, hδ_pos], by linarith [hxS.2, hδ_pos]⟩
  have hstep2 : ∫ t in Set.Ioc (-T) T ∩ S, ψ t ≤ ∫ t in Set.Ioc (t₁ - 2 * δ) (t₁ + 2 * δ), ψ t := by
    refine MeasureTheory.setIntegral_mono_set ?_ ?_ ?_
    · exact hψ_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    · exact Filter.Eventually.of_forall (fun x => hψ_nonneg x)
    · exact Filter.Eventually.of_forall (fun x hx => hsubset hx)
  have hstep3 : ∫ t in Set.Ioc (t₁ - 2 * δ) (t₁ + 2 * δ), ψ t
      = ∫ t in (t₁ - 2 * δ)..(t₁ + 2 * δ), ψ t :=
    (intervalIntegral.integral_of_le (by linarith)).symm
  have hstep4 : ∫ t in (t₁ - 2 * δ)..(t₁ + 2 * δ), ψ t
      = ∫ u in (-(2 * δ))..(2 * δ), (C3 * (E / (1 + |u|) + ε)) ^ 2 := by
    have hcomp := intervalIntegral.integral_comp_add_right (f := ψ) (a := -(2 * δ)) (b := 2 * δ) (d := t₁)
    rw [show -(2 * δ) + t₁ = t₁ - 2 * δ by ring, show 2 * δ + t₁ = t₁ + 2 * δ by ring] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr (fun u _ => ?_)
    simp only [ψ]
    have hu : u + t₁ - t₁ = u := by ring
    rw [hu]
  have hstep5 : ∫ u in (-(2 * δ))..(2 * δ), (C3 * (E / (1 + |u|) + ε)) ^ 2
      ≤ 8 * C3 ^ 2 * (Real.exp (-M) + ε) := by
    have hpt : ∀ u : ℝ, (C3 * (E / (1 + |u|) + ε)) ^ 2 ≤
        2 * C3 ^ 2 * E ^ 2 / (1 + |u|) ^ 2 + 2 * C3 ^ 2 * ε ^ 2 := by
      intro u
      have hden : (0 : ℝ) < 1 + |u| := by positivity
      have hsq : (E / (1 + |u|) + ε) ^ 2 ≤ 2 * ((E / (1 + |u|)) ^ 2 + ε ^ 2) := by
        nlinarith [sq_nonneg (E / (1 + |u|) - ε)]
      have hmul : C3 ^ 2 * (E / (1 + |u|) + ε) ^ 2 ≤
          C3 ^ 2 * (2 * ((E / (1 + |u|)) ^ 2 + ε ^ 2)) :=
        mul_le_mul_of_nonneg_left hsq (sq_nonneg C3)
      calc (C3 * (E / (1 + |u|) + ε)) ^ 2
          = C3 ^ 2 * (E / (1 + |u|) + ε) ^ 2 := by ring
        _ ≤ C3 ^ 2 * (2 * ((E / (1 + |u|)) ^ 2 + ε ^ 2)) := hmul
        _ = 2 * C3 ^ 2 * E ^ 2 / (1 + |u|) ^ 2 + 2 * C3 ^ 2 * ε ^ 2 := by
            field_simp [hden.ne']
            ring
    have hc1 : Continuous fun u : ℝ => (C3 * (E / (1 + |u|) + ε)) ^ 2 := by
      have h1 : Continuous fun u : ℝ => |u| := continuous_abs
      have h2 : Continuous fun u : ℝ => (1 : ℝ) + |u| := continuous_const.add h1
      have h3 : Continuous fun u : ℝ => E / (1 + |u|) :=
        continuous_const.div h2 (fun u => by have := abs_nonneg u; linarith)
      exact (continuous_const.mul (h3.add continuous_const)).pow 2
    have hc2 : Continuous fun u : ℝ => 2 * C3 ^ 2 * E ^ 2 / (1 + |u|) ^ 2 + 2 * C3 ^ 2 * ε ^ 2 := by
      have h1 : Continuous fun u : ℝ => |u| := continuous_abs
      have h2 : Continuous fun u : ℝ => (1 : ℝ) + |u| := continuous_const.add h1
      have h3 : Continuous fun u : ℝ => 2 * C3 ^ 2 * E ^ 2 / (1 + |u|) ^ 2 :=
        continuous_const.div (h2.pow 2) (fun u => by
          have hpos : (0 : ℝ) < (1 + |u|) ^ 2 := by positivity
          exact ne_of_gt hpos)
      exact h3.add continuous_const
    have hmono2 := intervalIntegral.integral_mono_on
      (show -(2 * δ) ≤ 2 * δ by linarith) (hc1.intervalIntegrable (μ := volume) _ _)
      (hc2.intervalIntegrable (μ := volume) _ _)
      (fun u _ => hpt u)
    have hI1 : (∫ u in (-(2 * δ))..(2 * δ), 2 * C3 ^ 2 * E ^ 2 / (1 + |u|) ^ 2)
        = 2 * C3 ^ 2 * E ^ 2 * (∫ u in (-(2 * δ))..(2 * δ), 1 / (1 + |u|) ^ 2) := by
      have heq : (fun u : ℝ => 2 * C3 ^ 2 * E ^ 2 / (1 + |u|) ^ 2)
          = fun u : ℝ => (2 * C3 ^ 2 * E ^ 2) * (1 / (1 + |u|) ^ 2) := by
        funext u; ring
      rw [heq, intervalIntegral.integral_const_mul]
    have hI2 : (∫ u in (-(2 * δ))..(2 * δ), 2 * C3 ^ 2 * ε ^ 2)
        = (2 * δ - -(2 * δ)) * (2 * C3 ^ 2 * ε ^ 2) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    have hint_rhs : (∫ u in (-(2 * δ))..(2 * δ),
        2 * C3 ^ 2 * E ^ 2 / (1 + |u|) ^ 2 + 2 * C3 ^ 2 * ε ^ 2)
        = 2 * C3 ^ 2 * E ^ 2 * (∫ u in (-(2 * δ))..(2 * δ), 1 / (1 + |u|) ^ 2)
          + (2 * δ - -(2 * δ)) * (2 * C3 ^ 2 * ε ^ 2) := by
      rw [intervalIntegral.integral_add
        (by
          have heq : (fun u : ℝ => 2 * C3 ^ 2 * E ^ 2 / (1 + |u|) ^ 2)
              = fun u : ℝ => (2 * C3 ^ 2 * E ^ 2) * (1 / (1 + |u|) ^ 2) := by
            funext u; ring
          rw [heq]
          exact ((continuous_const.mul (continuous_const.div ((continuous_const.add continuous_abs).pow 2)
            (fun u => by
              have hpos : (0 : ℝ) < (1 + |u|) ^ 2 := by positivity
              exact ne_of_gt hpos))).intervalIntegrable _ _))
        (continuous_const.intervalIntegrable _ _)]
      rw [hI1, hI2]
    have hint_le : (∫ u in (-(2 * δ))..(2 * δ), 1 / (1 + |u|) ^ 2) ≤ 2 :=
      integral_inv_one_add_abs_sq_le (2 * δ) (by linarith)
    have hcalc : 2 * C3 ^ 2 * E ^ 2 * (∫ u in (-(2 * δ))..(2 * δ), 1 / (1 + |u|) ^ 2)
        + (2 * δ - -(2 * δ)) * (2 * C3 ^ 2 * ε ^ 2)
        ≤ 8 * C3 ^ 2 * (Real.exp (-M) + ε) := by
      have hInt_le := mul_le_mul_of_nonneg_left hint_le (by positivity : (0:ℝ) ≤ 2 * C3 ^ 2 * E ^ 2)
      have hεδ : ε ^ 2 * δ = ε := by
        rw [hε_eq]
        field_simp
        ring
      have hconst : (2 * δ - -(2 * δ)) * (2 * C3 ^ 2 * ε ^ 2) = 8 * C3 ^ 2 * ε := by
        have step1 : (2 * δ - -(2 * δ)) * (2 * C3 ^ 2 * ε ^ 2)
            = 8 * C3 ^ 2 * (ε ^ 2 * δ) := by ring
        rw [step1, hεδ]
      have hterm1' : 2 * C3 ^ 2 * E ^ 2 * 2 = 4 * C3 ^ 2 * Real.exp (-M) := by
        rw [← hE_sq]; ring
      have hterm1'' : 4 * C3 ^ 2 * Real.exp (-M) ≤ 8 * C3 ^ 2 * Real.exp (-M) := by
        have hexp_pos : 0 < Real.exp (-M) := Real.exp_pos _
        have hC3sq : 0 < C3 ^ 2 := by positivity
        nlinarith
      calc 2 * C3 ^ 2 * E ^ 2 * (∫ u in (-(2 * δ))..(2 * δ), 1 / (1 + |u|) ^ 2)
            + (2 * δ - -(2 * δ)) * (2 * C3 ^ 2 * ε ^ 2)
          = 2 * C3 ^ 2 * E ^ 2 * (∫ u in (-(2 * δ))..(2 * δ), 1 / (1 + |u|) ^ 2)
              + 8 * C3 ^ 2 * ε := by rw [hconst]
        _ ≤ 2 * C3 ^ 2 * E ^ 2 * 2 + 8 * C3 ^ 2 * ε := by linarith
        _ = 4 * C3 ^ 2 * Real.exp (-M) + 8 * C3 ^ 2 * ε := by rw [hterm1']
        _ ≤ 8 * C3 ^ 2 * Real.exp (-M) + 8 * C3 ^ 2 * ε := by linarith
        _ = 8 * C3 ^ 2 * (Real.exp (-M) + ε) := by ring
    calc (∫ u in (-(2 * δ))..(2 * δ), (C3 * (E / (1 + |u|) + ε)) ^ 2)
        ≤ (∫ u in (-(2 * δ))..(2 * δ),
            2 * C3 ^ 2 * E ^ 2 / (1 + |u|) ^ 2 + 2 * C3 ^ 2 * ε ^ 2) := hmono2
      _ = 2 * C3 ^ 2 * E ^ 2 * (∫ u in (-(2 * δ))..(2 * δ), 1 / (1 + |u|) ^ 2)
            + (2 * δ - -(2 * δ)) * (2 * C3 ^ 2 * ε ^ 2) := hint_rhs
      _ ≤ 8 * C3 ^ 2 * (Real.exp (-M) + ε) := hcalc
  calc (∫ t in (-T)..T, g t)
      ≤ (∫ t in (-T)..T, S.indicator ψ t) := hmono
    _ = ∫ t in Set.Ioc (-T) T, S.indicator ψ t := hΦ_eq_set
    _ = ∫ t in Set.Ioc (-T) T ∩ S, ψ t := hstep1
    _ ≤ ∫ t in Set.Ioc (t₁ - 2 * δ) (t₁ + 2 * δ), ψ t := hstep2
    _ = ∫ t in (t₁ - 2 * δ)..(t₁ + 2 * δ), ψ t := hstep3
    _ = ∫ u in (-(2 * δ))..(2 * δ), (C3 * (E / (1 + |u|) + ε)) ^ 2 := hstep4
    _ ≤ 8 * C3 ^ 2 * (Real.exp (-M) + ε) := hstep5

/-! ## The large-`T` bound via Montgomery–Vaughan -/

private lemma mv_large_T_bound
    {C0 : ℝ} (hC0 : 0 < C0)
    (hMV : ∀ (a : ℕ → ℂ) (N : ℕ) (T : ℝ), 1 ≤ N → 1 ≤ T →
      (∫ t in (-T)..T,
          ‖∑ n ∈ Finset.Icc 1 N, a n *
              Complex.exp ((t : ℂ) * (Real.log (n : ℝ) : ℂ) * Complex.I)‖ ^ 2) ≤
        C0 * (T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2)
    {η : ℝ} (hη0 : 0 < η) (hη6 : η < 1 / 6)
    (P Q : ℕ → ℝ) (J : ℕ) (f : ℕ → ℂ) (X T : ℝ)
    (hP1 : 10 < P 1) (hPQ1 : P 1 < Q 1)
    (hX : 10 ≤ X) (hT1 : 1 ≤ T) (hTX : X / 2 < T)
    (hf1 : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) :
    (∫ t in (-T)..T,
        ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2) ≤
      40 * C0 * (T / (X / Q 1) + 1) *
        (Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η)) := by
  set N : ℕ := ⌊2 * X⌋₊ with hNdef
  have hXpos : 0 < X := by linarith
  have hN_ge1 : 1 ≤ N := Nat.le_floor (by norm_num; linarith)
  have hN_le : (N : ℝ) ≤ 2 * X := Nat.floor_le (by linarith)
  let a : ℕ → ℂ := fun n =>
    if n ∈ Finset.Icc ⌊X⌋₊ N ∧ HasTypicalFactors P Q J n then f n / (n : ℂ) else 0
  have hnorm_eq : ∀ t : ℝ,
      ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ =
        ‖∑ n ∈ Finset.Icc 1 N,
          a n * Complex.exp (((-t : ℝ) : ℂ) * (Real.log (n : ℝ) : ℂ) * Complex.I)‖ := by
    intro t
    unfold dirPolyTypical
    have hsub : (Finset.Icc ⌊X⌋₊ N).filter (HasTypicalFactors P Q J) ⊆ Finset.Icc 1 N := by
      intro n hn
      have hmem := (Finset.mem_filter.mp hn).1
      have h1 : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by norm_num; linarith)
      exact Finset.mem_Icc.mpr ⟨le_trans h1 (Finset.mem_Icc.mp hmem).1, (Finset.mem_Icc.mp hmem).2⟩
    have hsum_eq : ∑ n ∈ Finset.Icc 1 N,
          a n * Complex.exp (((-t : ℝ) : ℂ) * (Real.log (n : ℝ) : ℂ) * Complex.I) =
        ∑ n ∈ (Finset.Icc ⌊X⌋₊ N).filter (HasTypicalFactors P Q J),
          f n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I) := by
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun n hn => ?_
        have hn' := Finset.mem_filter.mp hn
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (hsub hn)).1
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
        have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
        simp only [a, if_pos hn']
        rw [Complex.cpow_def_of_ne_zero hn_ne]
        have hlog : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
          rw [← Complex.ofReal_natCast, Complex.ofReal_log hn_pos.le]
        rw [hlog]
        have hcp : Complex.exp ((Real.log (n : ℝ) : ℂ) * ((1 : ℂ) + (t : ℂ) * Complex.I)) =
            (n : ℂ) * Complex.exp ((t : ℂ) * (Real.log (n : ℝ) : ℂ) * Complex.I) := by
          rw [mul_add, mul_one, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hn_pos,
              Complex.ofReal_natCast]
          congr 2; ring
        rw [hcp]
        have hexp_inv : Complex.exp (((-t : ℝ) : ℂ) * (Real.log (n : ℝ) : ℂ) * Complex.I) =
            (Complex.exp ((t : ℂ) * (Real.log (n : ℝ) : ℂ) * Complex.I))⁻¹ := by
          rw [← Complex.exp_neg]; congr 1; push_cast; ring
        rw [hexp_inv]
        have hne_exp := Complex.exp_ne_zero ((t : ℂ) * (Real.log (n : ℝ) : ℂ) * Complex.I)
        field_simp [hn_ne, hne_exp]
      · intro n _ hnnot
        have : ¬ (n ∈ Finset.Icc ⌊X⌋₊ N ∧ HasTypicalFactors P Q J n) := by
          intro h; exact hnnot (Finset.mem_filter.mpr h)
        simp only [a, if_neg this, zero_mul]
    rw [hsum_eq]
  have hint_eq : (∫ t in (-T)..T,
        ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2) =
      ∫ t in (-T)..T, ‖∑ n ∈ Finset.Icc 1 N,
          a n * Complex.exp ((t : ℂ) * (Real.log (n : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
    have h1 : (fun t : ℝ => ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2)
        = fun t : ℝ => ‖∑ n ∈ Finset.Icc 1 N,
            a n * Complex.exp (((-t : ℝ) : ℂ) * (Real.log (n : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
      funext t
      rw [hnorm_eq t]
    rw [h1, intervalIntegral.integral_comp_neg (f := fun t : ℝ =>
      ‖∑ n ∈ Finset.Icc 1 N,
          a n * Complex.exp ((t : ℂ) * (Real.log (n : ℝ) : ℂ) * Complex.I)‖ ^ 2)]
    simp
  rw [hint_eq]
  have hmv := hMV a N T hN_ge1 hT1
  have hsum_le : ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 ≤ 8 / X := by
    have hterm : ∀ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 ≤ 4 / X ^ 2 := by
      intro n hn
      by_cases hc : n ∈ Finset.Icc ⌊X⌋₊ N ∧ HasTypicalFactors P Q J n
      · simp only [a, if_pos hc, norm_div, Complex.norm_natCast, div_pow]
        have hfn : ‖f n‖ ^ 2 ≤ 1 := by
          have := hf1 n (Finset.mem_Icc.mp hn).1
          nlinarith [norm_nonneg (f n)]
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
  have hTN : T + (N : ℝ) ≤ 5 * T := by
    have : 2 * X ≤ 4 * T := by linarith
    linarith
  have hQ1pos : 0 < Q 1 := by linarith
  have hlog10 : 1 ≤ Real.log 10 := by
    have h1 : Real.exp 1 ≤ 10 := by
      have := Real.exp_one_lt_d9
      linarith
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  have h_inv_le : 1 / Q 1 ≤ Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η) := by
    have hlogQ1 : 1 ≤ Real.log (Q 1) := le_trans hlog10 (Real.log_le_log (by norm_num) (by linarith))
    have hLQ_ge1 : 1 ≤ Real.log (Q 1) ^ ((1 : ℝ) / 3) := by
      have := Real.one_le_rpow hlogQ1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
      simpa using this
    have hP1pos : 0 < P 1 := by linarith
    have hexp_pos : 0 < (1 : ℝ) / 6 - η := by linarith
    have hPpow_pos : 0 < (P 1) ^ ((1 : ℝ) / 6 - η) := Real.rpow_pos_of_pos hP1pos _
    have hPpow_le : (P 1) ^ ((1 : ℝ) / 6 - η) ≤ (Q 1) ^ ((1 : ℝ) / 6 - η) :=
      Real.rpow_le_rpow hP1pos.le (le_of_lt hPQ1) (le_of_lt hexp_pos)
    have hQpow_le : (Q 1) ^ ((1 : ℝ) / 6 - η) ≤ Q 1 := by
      have h1 := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ Q 1) (by linarith : (1 : ℝ) / 6 - η ≤ 1)
      rwa [Real.rpow_one] at h1
    have hQ_le : Q 1 ≤ Q 1 * Real.log (Q 1) ^ ((1 : ℝ) / 3) := by
      have := mul_le_mul_of_nonneg_left hLQ_ge1 hQ1pos.le
      simpa using this
    have hmain : (P 1) ^ ((1 : ℝ) / 6 - η) ≤ Q 1 * Real.log (Q 1) ^ ((1 : ℝ) / 3) :=
      le_trans (le_trans hPpow_le hQpow_le) hQ_le
    rw [div_le_div_iff₀ hQ1pos hPpow_pos]
    nlinarith [hmain]
  have hTX_ineq : T / X ≤ (T / (X / Q 1) + 1) *
      (Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η)) := by
    have hXQpos : 0 < X / Q 1 := div_pos hXpos hQ1pos
    have h1 : T / X = (T / (X / Q 1)) / Q 1 := by
      field_simp [hXpos.ne', hQ1pos.ne']
      ring
    rw [h1]
    have h2 : T / (X / Q 1) ≤ T / (X / Q 1) + 1 := by linarith
    have h3 : (T / (X / Q 1)) / Q 1 ≤ (T / (X / Q 1) + 1) / Q 1 :=
      div_le_div_of_nonneg_right h2 hQ1pos.le
    have h4 : (T / (X / Q 1) + 1) / Q 1 = (T / (X / Q 1) + 1) * (1 / Q 1) := by ring
    rw [h4] at h3
    refine le_trans h3 ?_
    exact mul_le_mul_of_nonneg_left h_inv_le (by positivity)
  calc (∫ t in (-T)..T, ‖∑ n ∈ Finset.Icc 1 N,
          a n * Complex.exp ((t : ℂ) * (Real.log (n : ℝ) : ℂ) * Complex.I)‖ ^ 2)
      ≤ C0 * (T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := hmv
    _ ≤ C0 * (5 * T) * (8 / X) := by
        have h1 : C0 * (T + (N : ℝ)) ≤ C0 * (5 * T) :=
          mul_le_mul_of_nonneg_left hTN hC0.le
        have h2 : ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 ≥ 0 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
        have := mul_le_mul h1 hsum_le h2 (by positivity)
        linarith
    _ = 40 * C0 * (T / X) := by field_simp [hXpos.ne']; ring
    _ ≤ 40 * C0 * ((T / (X / Q 1) + 1) *
          (Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η))) :=
        mul_le_mul_of_nonneg_left hTX_ineq (by positivity)
    _ = 40 * C0 * (T / (X / Q 1) + 1) *
          (Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η)) := by ring

/-! ## Assembly: MRT Proposition A.3 -/

/-- **MRT Proposition A.3** (`arXiv:1503.05121v3`, Appendix A p. 22): full mean-square
bound on `[-T, T]` for `dirPolyTypical`, for all `T ≥ 1`. -/
theorem prop_a3_bound : PropA3Statement := by
  obtain ⟨C2, hC2pos, hHF⟩ := HighFreqMeanSquare.high_freq_mean_square
  obtain ⟨C3, hC3pos, hLF⟩ := LowFreqBound.low_freq_pointwise_bound
  obtain ⟨C0, hC0pos, hMV⟩ :=
    ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux.halaszMontgomeryVaughan
  refine ⟨C2 + 8 * C3 ^ 2 + 40 * C0, by positivity, ?_⟩
  intro η hη0 hη6
  obtain ⟨X2, hX2gt1, hHFη⟩ := hHF η hη0 hη6
  refine ⟨max 10 X2, le_max_left _ _, ?_⟩
  intro X₀ X T M P Q J f hV hsqrt hX0X hXmin hT1 hfmult hf1 hM0 hMdist
  have hX10 : 10 ≤ X := le_trans (le_max_left _ _) hXmin
  have hX2X : X2 ≤ X := le_trans (le_max_right _ _) hXmin
  have hXpos : 0 < X := by linarith
  obtain ⟨t₁, ht₁abs, ht₁min⟩ := exists_minimizer_primeDist f X (by linarith)
  have ht₁lo : -X ≤ t₁ := (abs_le.mp ht₁abs).1
  have ht₁hi : t₁ ≤ X := (abs_le.mp ht₁abs).2
  let F : ℝ → ℂ := fun t => dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X
  have hF_cont : Continuous F := continuous_dirPolyTypical_line P Q J f X
  have hTle : -T ≤ T := by linarith
  have hF_sq_int : IntervalIntegrable (fun t : ℝ => ‖F t‖ ^ 2) volume (-T) T :=
    ((hF_cont.norm).pow 2).intervalIntegrable (-T) T
  have hHFint : IntervalIntegrable (fun t : ℝ => highFreqMeanSquareIntegrand P Q J f t₁ t X) volume (-T) T := by
    exact integrableOn_Icc_to_intervalIntegrable hTle
      (highFreqMeanSquareIntegrand_integrableOn P Q J f t₁ X T)
  have hcomp_int : IntervalIntegrable
      (fun t : ℝ => if t ∈ highFreqT1 f t₁ X then (0 : ℝ) else ‖F t‖ ^ 2) volume (-T) T := by
    have hIcc : IntegrableOn (fun t : ℝ => ‖F t‖ ^ 2) (Set.Icc (-T) T) :=
      ((hF_cont.norm).pow 2).continuousOn.integrableOn_Icc
    have hmeas : MeasurableSet (highFreqT1 f t₁ X) := measurableSet_highFreqT1 f t₁ X
    have hEq : (fun t : ℝ => if t ∈ highFreqT1 f t₁ X then (0 : ℝ) else ‖F t‖ ^ 2)
        = (highFreqT1 f t₁ X)ᶜ.indicator (fun t : ℝ => ‖F t‖ ^ 2) := by
      funext t
      by_cases h : t ∈ highFreqT1 f t₁ X <;> simp [Set.indicator, h]
    rw [hEq]
    exact integrableOn_Icc_to_intervalIntegrable hTle (hIcc.indicator hmeas.compl)
  have hsplit : (∫ t in (-T)..T, ‖F t‖ ^ 2)
      = (∫ t in (-T)..T, highFreqMeanSquareIntegrand P Q J f t₁ t X)
        + (∫ t in (-T)..T, if t ∈ highFreqT1 f t₁ X then (0 : ℝ) else ‖F t‖ ^ 2) := by
    have hpt : ∀ t : ℝ, ‖F t‖ ^ 2 =
        highFreqMeanSquareIntegrand P Q J f t₁ t X +
          (if t ∈ highFreqT1 f t₁ X then (0 : ℝ) else ‖F t‖ ^ 2) := by
      intro t
      unfold highFreqMeanSquareIntegrand
      by_cases h : t ∈ highFreqT1 f t₁ X <;> simp [h, F]
    have hfun : (fun t : ℝ => ‖F t‖ ^ 2) = fun t : ℝ =>
        highFreqMeanSquareIntegrand P Q J f t₁ t X +
          (if t ∈ highFreqT1 f t₁ X then (0 : ℝ) else ‖F t‖ ^ 2) := funext hpt
    rw [hfun]
    exact intervalIntegral.integral_add hHFint hcomp_int
  have hinner_nonneg : 0 ≤ (T / (X / Q 1) + 1) *
      (Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η) +
        Real.log X ^ (-(1 / 50 : ℝ))) := by
    have hP1q : P 1 < Q 1 := hV.P_lt_Q 1 (le_refl 1)
    have hP1pos : 0 < P 1 := by linarith [hV.P_one_gt]
    have hQ1pos : 0 < Q 1 := by linarith
    have hXQpos : 0 < X / Q 1 := div_pos hXpos hQ1pos
    have h1 : 0 ≤ T / (X / Q 1) := div_nonneg (by linarith) hXQpos.le
    have hlogQpos : 0 < Real.log (Q 1) := Real.log_pos (by linarith [hP1q, hV.P_one_gt])
    have h2 : 0 ≤ Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η) :=
      div_nonneg (Real.rpow_pos_of_pos hlogQpos _).le (Real.rpow_pos_of_pos hP1pos _).le
    have hlogXpos : 0 < Real.log X := Real.log_pos (by linarith)
    have h3 : 0 ≤ Real.log X ^ (-(1 / 50 : ℝ)) := (Real.rpow_pos_of_pos hlogXpos _).le
    have hfac : 0 ≤ T / (X / Q 1) + 1 := by linarith
    exact mul_nonneg hfac (by linarith)
  by_cases hcase : T ≤ X / 2
  · -- Case `1 ≤ T ≤ X / 2`
    have hHFbound := hHFη X₀ X T P Q J f t₁ hV hsqrt hX0X hX2X hT1 hcase hfmult hf1 ht₁abs ht₁min
    by_cases hA : (1 / 8 : ℝ) * Real.log (Real.log X) ≤ primeDist f t₁ X
    · -- Subcase `primeDist f t₁ X ≥ (1/8) log log X`: `T₁ = [-T, T]`
      have hcomp0 : (∫ t in (-T)..T, if t ∈ highFreqT1 f t₁ X then (0 : ℝ) else ‖F t‖ ^ 2) = 0 := by
        have hzero : (fun t : ℝ => if t ∈ highFreqT1 f t₁ X then (0 : ℝ) else ‖F t‖ ^ 2)
            = fun _ => 0 := by
          funext t
          exact if_pos (Or.inl hA)
        rw [hzero, intervalIntegral.integral_zero]
      have hHFbound' : (∫ t in (-T)..T, highFreqMeanSquareIntegrand P Q J f t₁ t X) ≤
          C2 * ((T / (X / Q 1) + 1) *
            (Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η) +
              Real.log X ^ (-(1 / 50 : ℝ)))) := by
        simpa [mul_assoc] using hHFbound
      rw [hsplit, hcomp0, add_zero]
      refine le_trans hHFbound' ?_
      have hexp_pos : 0 < Real.exp (-(M : ℝ)) := Real.exp_pos _
      have hC2le : C2 ≤ C2 + 8 * C3 ^ 2 + 40 * C0 := by
        have h1 : 0 ≤ C3 ^ 2 := sq_nonneg C3
        linarith [hC0pos]
      have hstep1 : C2 * ((T / (X / Q 1) + 1) *
            (Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η) +
              Real.log X ^ (-(1 / 50 : ℝ))))
          ≤ (C2 + 8 * C3 ^ 2 + 40 * C0) * ((T / (X / Q 1) + 1) *
            (Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η) +
              Real.log X ^ (-(1 / 50 : ℝ)))) :=
        mul_le_mul_of_nonneg_right hC2le hinner_nonneg
      have hstep2 : (C2 + 8 * C3 ^ 2 + 40 * C0) * ((T / (X / Q 1) + 1) *
            (Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η) +
              Real.log X ^ (-(1 / 50 : ℝ))))
          ≤ (C2 + 8 * C3 ^ 2 + 40 * C0) * (Real.exp (-(M : ℝ)) +
            (T / (X / Q 1) + 1) *
              (Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η) +
                Real.log X ^ (-(1 / 50 : ℝ)))) := by
        have hCnonneg : 0 ≤ C2 + 8 * C3 ^ 2 + 40 * C0 := by positivity
        nlinarith [le_of_lt hexp_pos]
      exact le_trans hstep1 hstep2
    · -- Subcase `primeDist f t₁ X < (1/8) log log X`: split `T₁` vs complement
      have hsmall : primeDist f t₁ X < (1 / 8 : ℝ) * Real.log (Real.log X) := not_le.mp hA
      have hcomp_le := low_freq_complement_bound hC3pos hLF hV hsqrt hX0X hX10 hT1 hcase
        hfmult hf1 ht₁lo ht₁hi hsmall hM0 hMdist
      have hlogX_ge : 1 ≤ Real.log X := by
        have h1 : Real.exp 1 ≤ 10 := by
          have := Real.exp_one_lt_d9
          linarith
        have hl10 : 1 ≤ Real.log 10 := by
          have := Real.log_le_log (Real.exp_pos 1) h1
          rwa [Real.log_exp] at this
        exact le_trans hl10 (Real.log_le_log (by norm_num) hX10)
      have hε_le : Real.log X ^ (-(1 / 16 : ℝ)) ≤
          (T / (X / Q 1) + 1) * Real.log X ^ (-(1 / 50 : ℝ)) := by
        have h1 : Real.log X ^ (-(1 / 16 : ℝ)) ≤ Real.log X ^ (-(1 / 50 : ℝ)) := by
          exact Real.rpow_le_rpow_of_exponent_le hlogX_ge (by norm_num)
        have hQ1pos : 0 < Q 1 := by linarith [hV.P_one_gt, hV.P_lt_Q 1 (le_refl 1)]
        have hXQpos : 0 < X / Q 1 := div_pos hXpos hQ1pos
        have h2 : 0 ≤ T / (X / Q 1) := div_nonneg (by linarith) hXQpos.le
        have hlogXpos : 0 < Real.log X := by linarith
        have hbpos : 0 ≤ Real.log X ^ (-(1 / 50 : ℝ)) := (Real.rpow_pos_of_pos hlogXpos _).le
        have h3 : Real.log X ^ (-(1 / 50 : ℝ)) ≤
            (T / (X / Q 1) + 1) * Real.log X ^ (-(1 / 50 : ℝ)) := by
          nlinarith
        exact le_trans h1 h3
      have hA_ge_eps : Real.log X ^ (-(1 / 16 : ℝ)) ≤ (T / (X / Q 1) + 1) *
          (Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η) +
            Real.log X ^ (-(1 / 50 : ℝ))) := by
        have hP1q : P 1 < Q 1 := hV.P_lt_Q 1 (le_refl 1)
        have hP1pos : 0 < P 1 := by linarith [hV.P_one_gt]
        have hQ1pos : 0 < Q 1 := by linarith
        have hXQpos : 0 < X / Q 1 := div_pos hXpos hQ1pos
        have hlogQpos : 0 < Real.log (Q 1) := Real.log_pos (by linarith [hP1q, hV.P_one_gt])
        have ha_nonneg : 0 ≤ Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η) :=
          div_nonneg (Real.rpow_pos_of_pos hlogQpos _).le (Real.rpow_pos_of_pos hP1pos _).le
        have hfac : 0 ≤ T / (X / Q 1) + 1 := by
          have : 0 ≤ T / (X / Q 1) := div_nonneg (by linarith) hXQpos.le
          linarith
        have hmono : (T / (X / Q 1) + 1) * Real.log X ^ (-(1 / 50 : ℝ)) ≤
            (T / (X / Q 1) + 1) * (Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η) +
              Real.log X ^ (-(1 / 50 : ℝ))) :=
          mul_le_mul_of_nonneg_left (by linarith) hfac
        exact le_trans hε_le hmono
      have hHFbound' : (∫ t in (-T)..T, highFreqMeanSquareIntegrand P Q J f t₁ t X) ≤
          C2 * ((T / (X / Q 1) + 1) *
            (Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η) +
              Real.log X ^ (-(1 / 50 : ℝ)))) := by
        simpa [mul_assoc] using hHFbound
      rw [hsplit]
      have hstep : (∫ t in (-T)..T, highFreqMeanSquareIntegrand P Q J f t₁ t X)
          + (∫ t in (-T)..T, if t ∈ highFreqT1 f t₁ X then (0 : ℝ) else ‖F t‖ ^ 2)
          ≤ C2 * ((T / (X / Q 1) + 1) *
              (Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η) +
                Real.log X ^ (-(1 / 50 : ℝ))))
            + 8 * C3 ^ 2 * (Real.exp (-(M : ℝ)) + Real.log X ^ (-(1 / 16 : ℝ))) :=
        add_le_add hHFbound' hcomp_le
      refine le_trans hstep ?_
      set E0 : ℝ := (T / (X / Q 1) + 1) *
        (Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η) +
          Real.log X ^ (-(1 / 50 : ℝ))) with hE0
      have hE0_nonneg : 0 ≤ E0 := hinner_nonneg
      have hexp_pos : 0 < Real.exp (-(M : ℝ)) := Real.exp_pos _
      have hεE : Real.log X ^ (-(1 / 16 : ℝ)) ≤ E0 := hA_ge_eps
      have hstep1 : 8 * C3 ^ 2 * (Real.exp (-(M : ℝ)) + Real.log X ^ (-(1 / 16 : ℝ)))
          ≤ 8 * C3 ^ 2 * (Real.exp (-(M : ℝ)) + E0) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hcalc : C2 * E0 + 8 * C3 ^ 2 * (Real.exp (-(M : ℝ)) + E0)
          ≤ (C2 + 8 * C3 ^ 2 + 40 * C0) * (Real.exp (-(M : ℝ)) + E0) := by
        have hC1 : 8 * C3 ^ 2 ≤ C2 + 8 * C3 ^ 2 + 40 * C0 := by
          linarith [hC2pos, hC0pos]
        have hC2 : C2 + 8 * C3 ^ 2 ≤ C2 + 8 * C3 ^ 2 + 40 * C0 := by
          linarith [hC0pos]
        have h1 : 8 * C3 ^ 2 * (Real.exp (-(M : ℝ)) + E0) ≤
            8 * C3 ^ 2 * Real.exp (-(M : ℝ)) + 8 * C3 ^ 2 * E0 := by ring_nf; rfl
        have h2 : 8 * C3 ^ 2 * Real.exp (-(M : ℝ)) ≤
            (C2 + 8 * C3 ^ 2 + 40 * C0) * Real.exp (-(M : ℝ)) :=
          mul_le_mul_of_nonneg_right hC1 (le_of_lt hexp_pos)
        have h3 : (C2 + 8 * C3 ^ 2) * E0 ≤ (C2 + 8 * C3 ^ 2 + 40 * C0) * E0 :=
          mul_le_mul_of_nonneg_right hC2 hE0_nonneg
        nlinarith [h1, h2, h3]
      have hfinal : C2 * E0 + 8 * C3 ^ 2 * (Real.exp (-(M : ℝ)) + Real.log X ^ (-(1 / 16 : ℝ)))
          ≤ (C2 + 8 * C3 ^ 2 + 40 * C0) * (Real.exp (-(M : ℝ)) + E0) :=
        le_trans (by linarith [hstep1]) hcalc
      simpa [E0, mul_assoc] using hfinal
  · -- Case `T > X / 2`
    have hTX : X / 2 < T := lt_of_not_ge hcase
    have hMVb := mv_large_T_bound hC0pos hMV hη0 hη6 P Q J f X T hV.P_one_gt
      (hV.P_lt_Q 1 (le_refl 1)) hX10 hT1 hTX hf1
    refine le_trans hMVb ?_
    set a1 : ℝ := Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η) with ha1
    set E0 : ℝ := (T / (X / Q 1) + 1) *
      (Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η) +
        Real.log X ^ (-(1 / 50 : ℝ))) with hE0
    have hE0_nonneg : 0 ≤ E0 := hinner_nonneg
    have hP1q : P 1 < Q 1 := hV.P_lt_Q 1 (le_refl 1)
    have hP1pos : 0 < P 1 := by linarith [hV.P_one_gt]
    have hlogQpos : 0 < Real.log (Q 1) := Real.log_pos (by linarith [hP1q, hV.P_one_gt])
    have ha1_nonneg : 0 ≤ a1 := by
      rw [ha1]
      exact div_nonneg (Real.rpow_pos_of_pos hlogQpos _).le (Real.rpow_pos_of_pos hP1pos _).le
    have hQ1pos : 0 < Q 1 := by linarith
    have hXQpos : 0 < X / Q 1 := div_pos hXpos hQ1pos
    have hfac : 0 ≤ T / (X / Q 1) + 1 := by
      have : 0 ≤ T / (X / Q 1) := div_nonneg (by linarith) hXQpos.le
      linarith
    have hb_nonneg : 0 ≤ Real.log X ^ (-(1 / 50 : ℝ)) := by
      have hlogXpos : 0 < Real.log X := Real.log_pos (by linarith)
      exact (Real.rpow_pos_of_pos hlogXpos _).le
    have hle1 : (T / (X / Q 1) + 1) * a1 ≤ E0 := by
      have hmono : (T / (X / Q 1) + 1) * a1 ≤ (T / (X / Q 1) + 1) * (a1 + Real.log X ^ (-(1 / 50 : ℝ))) :=
        mul_le_mul_of_nonneg_left (by linarith) hfac
      have hE0eq : (T / (X / Q 1) + 1) * (a1 + Real.log X ^ (-(1 / 50 : ℝ))) = E0 := by
        rw [ha1]
      rwa [hE0eq] at hmono
    have hstep1 : 40 * C0 * (T / (X / Q 1) + 1) * a1 ≤ 40 * C0 * E0 := by
      have h := mul_le_mul_of_nonneg_left hle1 (by positivity : (0 : ℝ) ≤ 40 * C0)
      calc 40 * C0 * (T / (X / Q 1) + 1) * a1 = 40 * C0 * ((T / (X / Q 1) + 1) * a1) := by ring
        _ ≤ 40 * C0 * E0 := h
    have hstep2 : 40 * C0 * E0 ≤ (C2 + 8 * C3 ^ 2 + 40 * C0) * E0 := by
      refine mul_le_mul_of_nonneg_right ?_ hE0_nonneg
      have h1 : 0 ≤ C3 ^ 2 := sq_nonneg C3
      linarith [hC2pos]
    have hstep3 : (C2 + 8 * C3 ^ 2 + 40 * C0) * E0
        ≤ (C2 + 8 * C3 ^ 2 + 40 * C0) * (Real.exp (-(M : ℝ)) + E0) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have := Real.exp_pos (-(M : ℝ))
      linarith
    exact le_trans hstep1 (le_trans hstep2 hstep3)

end PropA3
end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MajorArc
