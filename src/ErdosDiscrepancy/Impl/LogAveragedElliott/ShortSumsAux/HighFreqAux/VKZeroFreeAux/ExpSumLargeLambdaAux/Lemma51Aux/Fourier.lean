import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.Lemma51Aux.Defs
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.PSeries

/-!
# M02D6C2A1CC_FOURIER: Fourier identity and bounds for the kernels

Proof of `VKFourierStatement` for Ford Lemma 5.1 (Kevin Ford, *Vinogradov's integral and
bounds for the Riemann zeta function*, Proc. London Math. Soc. (3) 85 (2002), Lemma 5.1,
pp. 43--44):

* `fourier_identity`: for `A ≥ 1` and `y ∈ ℝ`,
  `∑'_{c ∈ ℤ} e(c y) f_A(c) = (π² A / 2) ℓ(y; 1/(2A))`, where `f_A(c) = (A sin(πc/(2A))/c)²`
  (`(π/2)²` at `c = 0`) and `ℓ(y; w) = max 0 (1 - ‖y‖/w)`.
* `0 ≤ ℓ ≤ 1`, `w ≤ ‖x‖ → ℓ(x; w) = 0`.
* `f_A ≥ 0`, and `1 ≤ A`, `1 ≤ x ≤ A` implies `f_A(x) ≥ 1` (using `Real.mul_le_sin`).

The Fourier identity is proved by computing the Fourier coefficients of the `1`-periodic tent
function `x ↦ VKell x w` (with `w = 1/(2A) ≤ 1/2`) directly from the integral formula for
`fourierCoeff`, then applying pointwise convergence of the Fourier series
(`has_pointwise_sum_fourier_series_of_summable`).
-/

noncomputable section

open scoped BigOperators
open Classical Complex MeasureTheory Set

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-! ### Elementary properties of `VKNearestIntDist` and the periodic tent `VKell` -/

private lemma vkNearestIntDist_neg (x : ℝ) :
    VKNearestIntDist (-x) = VKNearestIntDist x := by
  unfold VKNearestIntDist
  apply le_antisymm
  · have h := round_le (-x) (-(round x))
    calc |(-x) - ((round (-x) : ℤ) : ℝ)|
        ≤ |(-x) - ((-(round x) : ℤ) : ℝ)| := h
      _ = |x - ((round x : ℤ) : ℝ)| := by
          have h' : (-x) - ((-(round x) : ℤ) : ℝ) =
              -(x - ((round x : ℤ) : ℝ)) := by
            push_cast; ring
          rw [h', abs_neg]
  · have h := round_le x (-(round (-x)))
    calc |x - ((round x : ℤ) : ℝ)|
        ≤ |x - ((-(round (-x)) : ℤ) : ℝ)| := h
      _ = |(-x) - ((round (-x) : ℤ) : ℝ)| := by
          have h' : x - ((-(round (-x)) : ℤ) : ℝ) =
              -((-x) - ((round (-x) : ℤ) : ℝ)) := by
            push_cast; ring
          rw [h', abs_neg]

private lemma vkNearestIntDist_add_one (x : ℝ) :
    VKNearestIntDist (x + 1) = VKNearestIntDist x := by
  unfold VKNearestIntDist
  rw [round_add_one]
  push_cast
  ring_nf

private lemma vkNearestIntDist_sub_le (x y : ℝ) :
    |VKNearestIntDist x - VKNearestIntDist y| ≤ |x - y| := by
  unfold VKNearestIntDist
  set A : ℝ := x - ((round x : ℤ) : ℝ)
  set B : ℝ := y - ((round y : ℤ) : ℝ)
  have hA : |A| ≤ |x - y| + |B| := by
    have h := round_le x (round y)
    calc |A| = |x - ((round x : ℤ) : ℝ)| := rfl
      _ ≤ |x - ((round y : ℤ) : ℝ)| := h
      _ = |(x - y) + B| := by
          congr 1
          simp only [B]
          ring
      _ ≤ |x - y| + |B| := abs_add_le _ _
  have hB : |B| ≤ |x - y| + |A| := by
    have h := round_le y (round x)
    calc |B| = |y - ((round y : ℤ) : ℝ)| := rfl
      _ ≤ |y - ((round x : ℤ) : ℝ)| := h
      _ = |(y - x) + A| := by
          congr 1
          simp only [A]
          ring
      _ ≤ |y - x| + |A| := abs_add_le _ _
      _ = |x - y| + |A| := by rw [abs_sub_comm]
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private lemma continuous_vkNearestIntDist :
    Continuous (fun x : ℝ => VKNearestIntDist x) := by
  rw [Metric.continuous_iff]
  intro b ε hε
  refine ⟨ε, hε, fun a ha => ?_⟩
  rw [Real.dist_eq] at ha ⊢
  calc |VKNearestIntDist a - VKNearestIntDist b|
      ≤ |a - b| := vkNearestIntDist_sub_le a b
    _ < ε := ha

private lemma vkNearestIntDist_nonneg (x : ℝ) : 0 ≤ VKNearestIntDist x :=
  abs_nonneg _

private lemma continuous_vkell (w : ℝ) :
    Continuous (fun x : ℝ => VKell x w) := by
  unfold VKell
  exact continuous_const.max
    (continuous_const.sub (continuous_vkNearestIntDist.div_const w))

private lemma periodic_vkell (w : ℝ) :
    Function.Periodic (fun x : ℝ => ((VKell x w : ℝ) : ℂ)) 1 := by
  intro x
  change ((VKell (x + 1) w : ℝ) : ℂ) = ((VKell x w : ℝ) : ℂ)
  unfold VKell
  rw [vkNearestIntDist_add_one]

/-- The `1`-periodic tent function `VKell · w` as a continuous map on `AddCircle 1`. -/
private def vkEll (w : ℝ) : C(AddCircle (1 : ℝ), ℂ) where
  toFun := (periodic_vkell w).lift
  continuous_toFun := by
    have h : Continuous fun x : ℝ => ((VKell x w : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_vkell w)
    exact h.quotient_liftOn' _

private lemma vkEll_coe (w x : ℝ) :
    vkEll w (x : AddCircle (1 : ℝ)) = ((VKell x w : ℝ) : ℂ) := rfl

private lemma vkNearestIntDist_eq_abs {x : ℝ}
    (hx : x ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2)) :
    VKNearestIntDist x = |x| := by
  unfold VKNearestIntDist
  rcases eq_or_lt_of_le hx.2 with hx2 | hx2
  · have hx' : x = (1 / 2 : ℝ) := hx2
    subst hx'
    have hr : round (1 / 2 : ℝ) = 1 := by
      have h := round_two_inv (α := ℝ)
      norm_num at h ⊢
      exact h
    rw [hr]
    norm_num
  · have hx' : x ∈ Set.Ico (-(1 / 2) : ℝ) (1 / 2) := ⟨hx.1, hx2⟩
    rw [round_eq_zero_iff.mpr hx']
    simp

private lemma vkell_eq_abs {w x : ℝ} (hx : x ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2)) :
    VKell x w = max 0 (1 - |x| / w) := by
  unfold VKell
  rw [vkNearestIntDist_eq_abs hx]


section IntegralLemmas

private lemma integral_tent_cos_zero (w : ℝ) (hw0 : 0 < w) :
    2 * ∫ x in (0 : ℝ)..w, (1 - x / w) * Real.cos (2 * Real.pi * (0 : ℝ) * x) = w := by
  have hfun : (fun x : ℝ => (1 - x / w) * Real.cos (2 * Real.pi * (0 : ℝ) * x))
      = fun x : ℝ => 1 - x / w := by
    funext x
    simp
  rw [hfun]
  let F : ℝ → ℝ := fun x => x - x ^ 2 / (2 * w)
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) w, HasDerivAt F (1 - x / w) x := by
    intro x _
    have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_id x).pow 2
    have hsq' : HasDerivAt (fun y : ℝ => y ^ 2 / (2 * w)) ((2 * x) / (2 * w)) x :=
      hsq.div_const (2 * w)
    have hF : HasDerivAt (fun y : ℝ => y - y ^ 2 / (2 * w))
        (1 - (2 * x) / (2 * w)) x :=
      (hasDerivAt_id x).sub hsq'
    have hd : 1 - (2 * x) / (2 * w) = 1 - x / w := by
      field_simp [hw0.ne']
      ring
    rw [hd] at hF
    simpa [F] using hF
  have hcont : Continuous (fun x : ℝ => 1 - x / w) := by fun_prop
  have hfund := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable _ _)
  rw [hfund]
  simp [F]
  field_simp [hw0.ne']
  ring

private lemma integral_tent_cos (w : ℝ) (hw0 : 0 < w) (n : ℤ) (hn : n ≠ 0) :
    2 * ∫ x in (0 : ℝ)..w,
        (1 - x / w) * Real.cos (2 * Real.pi * (n : ℝ) * x)
      = Real.sin (Real.pi * (n : ℝ) * w) ^ 2 /
          (Real.pi ^ 2 * (n : ℝ) ^ 2 * w) := by
  set c : ℝ := 2 * Real.pi * (n : ℝ) with hc_def
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hc0 : c ≠ 0 := by
    rw [hc_def]
    exact mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_pos.ne') hnR
  set θ : ℝ := Real.pi * (n : ℝ) * w with hθ_def
  let F : ℝ → ℝ := fun x =>
    (1 - x / w) * (Real.sin (c * x) / c) - (Real.cos (c * x) - 1) / (w * c ^ 2)
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) w,
      HasDerivAt F ((1 - x / w) * Real.cos (c * x)) x := by
    intro x _
    have hcx : HasDerivAt (fun y : ℝ => c * y) c x := by
      simpa using (hasDerivAt_id x).const_mul c
    have hsin : HasDerivAt (fun y : ℝ => Real.sin (c * y)) (Real.cos (c * x) * c) x := by
      have := (Real.hasDerivAt_sin (c * x)).comp x hcx
      simpa [Function.comp] using this
    have hsin' : HasDerivAt (fun y : ℝ => Real.sin (c * y) / c) (Real.cos (c * x)) x := by
      have h := hsin.div_const c
      have hc' : Real.cos (c * x) * c / c = Real.cos (c * x) := by
        field_simp [hc0]
      rw [hc'] at h
      exact h
    have hcos : HasDerivAt (fun y : ℝ => Real.cos (c * y)) (-Real.sin (c * x) * c) x := by
      have := (Real.hasDerivAt_cos (c * x)).comp x hcx
      simpa [Function.comp] using this
    have hcos1 : HasDerivAt (fun y : ℝ => Real.cos (c * y) - 1) (-Real.sin (c * x) * c) x :=
      hcos.sub_const 1
    have hcos' : HasDerivAt (fun y : ℝ => (Real.cos (c * y) - 1) / (w * c ^ 2))
        ((-Real.sin (c * x) * c) / (w * c ^ 2)) x :=
      hcos1.div_const (w * c ^ 2)
    have hlin : HasDerivAt (fun y : ℝ => 1 - y / w) (-(1 / w)) x := by
      have h1 : HasDerivAt (fun y : ℝ => y / w) (1 / w) x :=
        (hasDerivAt_id x).div_const w
      have h2 : HasDerivAt (fun y : ℝ => 1 - y / w) (-(1 / w)) x := by
        have h := (hasDerivAt_const (x := x) (c := (1 : ℝ))).sub h1
        simpa using h
      exact h2
    have hprod : HasDerivAt (fun y : ℝ => (1 - y / w) * (Real.sin (c * y) / c))
        ((-(1 / w)) * (Real.sin (c * x) / c) + (1 - x / w) * Real.cos (c * x)) x :=
      hlin.mul hsin'
    have hFd : HasDerivAt F
        (((-(1 / w)) * (Real.sin (c * x) / c) + (1 - x / w) * Real.cos (c * x)) -
          ((-Real.sin (c * x) * c) / (w * c ^ 2))) x :=
      hprod.sub hcos'
    convert hFd using 1
    field_simp [hc0, hw0.ne']
    ring
  have hcont : Continuous (fun x : ℝ => (1 - x / w) * Real.cos (c * x)) := by fun_prop
  have hfund := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable _ _)
  have hcongr : ∫ x in (0 : ℝ)..w,
      (1 - x / w) * Real.cos (2 * Real.pi * (n : ℝ) * x) =
      ∫ x in (0 : ℝ)..w, (1 - x / w) * Real.cos (c * x) := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [hc_def]
  rw [hcongr, hfund]
  have hFw : F w = (1 - Real.cos (c * w)) / (w * c ^ 2) := by
    simp only [F]
    have hww : w / w = 1 := by field_simp [hw0.ne']
    rw [hww]
    simp only [sub_self, zero_mul, zero_sub]
    ring
  have hF0 : F 0 = 0 := by
    simp [F]
  rw [hFw, hF0, sub_zero]
  have hcw : c * w = 2 * θ := by
    rw [hc_def, hθ_def]
    ring
  have hcos2 : 1 - Real.cos (2 * θ) = 2 * Real.sin θ ^ 2 := by
    have h := Real.cos_two_mul' θ
    have h2 := Real.sin_sq_add_cos_sq θ
    linarith
  have hc2 : c ^ 2 = 4 * (Real.pi ^ 2 * (n : ℝ) ^ 2) := by
    rw [hc_def]
    ring
  rw [hcw, hcos2, hc2]
  field_simp [hw0.ne', hnR, Real.pi_pos.ne']
  ring

end IntegralLemmas

section FourierCoeff

private lemma exp_neg_add_exp (θ : ℝ) :
    Complex.exp (-((θ : ℂ) * Complex.I)) + Complex.exp ((θ : ℂ) * Complex.I) =
      ((2 * Real.cos θ : ℝ) : ℂ) := by
  have h1 : Complex.exp ((θ : ℂ) * Complex.I) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h2 : Complex.exp (-((θ : ℂ) * Complex.I)) =
      (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    have harg : -((θ : ℂ) * Complex.I) = (((-θ : ℝ) : ℂ)) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_mul_I]
    have hc : Complex.cos (((-θ : ℝ) : ℂ)) = (Real.cos θ : ℂ) := by
      rw [← Complex.ofReal_cos]
      simp
    have hs : Complex.sin (((-θ : ℝ) : ℂ)) = -(Real.sin θ : ℂ) := by
      rw [← Complex.ofReal_sin]
      simp
    rw [hc, hs]
    ring
  rw [h1, h2]
  push_cast
  ring

private lemma fourierCoeff_vkEll_eq_real_integral (w : ℝ) (hw0 : 0 < w) (hw : w ≤ 1 / 2)
    (n : ℤ) :
    fourierCoeff (vkEll w) n =
      ((2 * ∫ x in (0 : ℝ)..w,
          (1 - x / w) * Real.cos (2 * Real.pi * (n : ℝ) * x) : ℝ) : ℂ) := by
  let F : ℝ → ℂ := fun x =>
    Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ))) *
      ((VKell x w : ℝ) : ℂ)
  have hFcont : Continuous F := by
    have h1 : Continuous fun x : ℝ => ((VKell x w : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_vkell w)
    have h2 : Continuous fun x : ℝ =>
        Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ))) := by
      fun_prop
    exact h2.mul h1
  have hA : fourierCoeff (vkEll w) n =
      ∫ x in (-(1 / 2) : ℝ)..(1 / 2), F x := by
    rw [fourierCoeff_eq_intervalIntegral (vkEll w) n (-(1 / 2))]
    have hT : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
    rw [hT]
    have h1 : (1 : ℝ) / (1 : ℝ) = 1 := by norm_num
    rw [h1, one_smul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [fourier_coe_apply, smul_eq_mul, vkEll_coe]
    have hexp : 2 * (Real.pi : ℂ) * Complex.I * ((-n : ℤ) : ℂ) * (x : ℂ) /
          ((1 : ℝ) : ℂ) =
        -(2 * (Real.pi : ℂ) * Complex.I * ((n : ℤ) : ℂ) * (x : ℂ)) := by
      push_cast
      norm_num
    rw [hexp]
  have hB : (∫ x in (-(1 / 2) : ℝ)..(1 / 2), F x) =
      (∫ x in (0 : ℝ)..(1 / 2), F x) + (∫ x in (0 : ℝ)..(1 / 2), F (-x)) := by
    have hsplit : (∫ x in (-(1 / 2) : ℝ)..0, F x) +
        (∫ x in (0 : ℝ)..(1 / 2), F x) =
        ∫ x in (-(1 / 2) : ℝ)..(1 / 2), F x :=
      intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hFcont.intervalIntegrable _ _) (hFcont.intervalIntegrable _ _)
    rw [← hsplit]
    have hneg_eq : (∫ x in (-(1 / 2) : ℝ)..0, F x) =
        ∫ x in (0 : ℝ)..(1 / 2), F (-x) := by
      have hneg := intervalIntegral.integral_comp_neg (f := fun y : ℝ => F (-y))
        (a := (-(1 / 2) : ℝ)) (b := (0 : ℝ))
      simpa using hneg
    rw [hneg_eq, add_comm]
  have hFnegcont : Continuous fun x : ℝ => F (-x) := hFcont.comp continuous_neg
  have hC : (∫ x in (0 : ℝ)..(1 / 2), F x) +
      (∫ x in (0 : ℝ)..(1 / 2), F (-x)) =
      ∫ x in (0 : ℝ)..(1 / 2), (F x + F (-x)) := by
    rw [← intervalIntegral.integral_add (μ := volume)
      (hFcont.intervalIntegrable _ _) (hFnegcont.intervalIntegrable _ _)]
  have hD : ∫ x in (0 : ℝ)..(1 / 2), (F x + F (-x)) =
      ∫ x in (0 : ℝ)..(1 / 2),
        ((2 * Real.cos (2 * Real.pi * (n : ℝ) * x) : ℝ) : ℂ) *
          ((VKell x w : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hx
    have hx0 : 0 ≤ x := hx.1
    have hVKeq : VKell (-x) w = VKell x w := by
      unfold VKell
      rw [vkNearestIntDist_neg]
    have hFx : F x = Complex.exp (-((((2 * Real.pi * (n : ℝ) * x : ℝ)) : ℂ) * Complex.I)) *
        ((VKell x w : ℝ) : ℂ) := by
      simp only [F]
      congr 1
      push_cast
      ring
    have hFneg : F (-x) = Complex.exp (((((2 * Real.pi * (n : ℝ) * x : ℝ)) : ℂ) * Complex.I)) *
        ((VKell x w : ℝ) : ℂ) := by
      simp only [F]
      rw [hVKeq]
      congr 1
      push_cast
      ring
    rw [hFx, hFneg, ← add_mul, exp_neg_add_exp]
  have hE : ∫ x in (0 : ℝ)..(1 / 2),
        ((2 * Real.cos (2 * Real.pi * (n : ℝ) * x) : ℝ) : ℂ) *
          ((VKell x w : ℝ) : ℂ)
      = ((2 * (∫ x in (0 : ℝ)..(1 / 2),
            Real.cos (2 * Real.pi * (n : ℝ) * x) * max 0 (1 - x / w)) : ℝ) : ℂ) := by
    have hcongr : ∫ x in (0 : ℝ)..(1 / 2),
        ((2 * Real.cos (2 * Real.pi * (n : ℝ) * x) : ℝ) : ℂ) *
          ((VKell x w : ℝ) : ℂ)
        = ∫ x in (0 : ℝ)..(1 / 2),
          ((2 * (Real.cos (2 * Real.pi * (n : ℝ) * x) * max 0 (1 - x / w)) : ℝ) : ℂ) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hx
      have hx0 : 0 ≤ x := hx.1
      have hxI : x ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2) := ⟨by linarith, hx.2⟩
      have hVK : VKell x w = max 0 (1 - x / w) := by
        rw [vkell_eq_abs hxI, _root_.abs_of_nonneg hx0]
      rw [hVK]
      push_cast
      ring
    rw [hcongr, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul]
  have hF : ∫ x in (0 : ℝ)..(1 / 2),
        Real.cos (2 * Real.pi * (n : ℝ) * x) * max 0 (1 - x / w)
      = ∫ x in (0 : ℝ)..w, (1 - x / w) * Real.cos (2 * Real.pi * (n : ℝ) * x) := by
    let g : ℝ → ℝ := fun x => Real.cos (2 * Real.pi * (n : ℝ) * x) * max 0 (1 - x / w)
    have hgcont : Continuous g := by fun_prop
    have hsplit : (∫ x in (0 : ℝ)..w, g x) + (∫ x in w..(1 / 2), g x) =
        ∫ x in (0 : ℝ)..(1 / 2), g x :=
      intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hgcont.intervalIntegrable _ _) (hgcont.intervalIntegrable _ _)
    rw [← hsplit]
    have hzero : ∫ x in w..(1 / 2), g x = 0 := by
      have hcongr : ∫ x in w..(1 / 2), g x = ∫ x in w..(1 / 2), (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [Set.uIcc_of_le hw] at hx
        have hxw : w ≤ x := hx.1
        have hxw' : 1 ≤ x / w := (one_le_div hw0).mpr hxw
        have hmax : max (0 : ℝ) (1 - x / w) = 0 := max_eq_left (by linarith)
        simp only [g, hmax, mul_zero]
      rw [hcongr, intervalIntegral.integral_zero]
    have hleft : ∫ x in (0 : ℝ)..w, g x =
        ∫ x in (0 : ℝ)..w, (1 - x / w) * Real.cos (2 * Real.pi * (n : ℝ) * x) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le hw0.le] at hx
      have hxw : x ≤ w := hx.2
      have hdiv : x / w ≤ 1 := (div_le_one hw0).mpr hxw
      have hmax : max (0 : ℝ) (1 - x / w) = 1 - x / w := max_eq_right (by linarith)
      simp only [g, hmax]
      ring
    rw [hzero, add_zero, hleft]
  calc fourierCoeff (vkEll w) n
      = ∫ x in (-(1 / 2) : ℝ)..(1 / 2), F x := hA
    _ = (∫ x in (0 : ℝ)..(1 / 2), F x) + (∫ x in (0 : ℝ)..(1 / 2), F (-x)) := hB
    _ = ∫ x in (0 : ℝ)..(1 / 2), (F x + F (-x)) := hC
    _ = ∫ x in (0 : ℝ)..(1 / 2),
          ((2 * Real.cos (2 * Real.pi * (n : ℝ) * x) : ℝ) : ℂ) *
            ((VKell x w : ℝ) : ℂ) := hD
    _ = ((2 * (∫ x in (0 : ℝ)..(1 / 2),
            Real.cos (2 * Real.pi * (n : ℝ) * x) * max 0 (1 - x / w)) : ℝ) : ℂ) := hE
    _ = ((2 * (∫ x in (0 : ℝ)..w,
            (1 - x / w) * Real.cos (2 * Real.pi * (n : ℝ) * x)) : ℝ) : ℂ) := by rw [hF]


private lemma fourierCoeff_vkEll (w : ℝ) (hw0 : 0 < w) (hw : w ≤ 1 / 2) (n : ℤ) :
    fourierCoeff (vkEll w) n =
      ((if n = 0 then w else
          Real.sin (Real.pi * (n : ℝ) * w) ^ 2 /
            (Real.pi ^ 2 * (n : ℝ) ^ 2 * w) : ℝ) : ℂ) := by
  rw [fourierCoeff_vkEll_eq_real_integral w hw0 hw n]
  congr 1
  by_cases hn : n = 0
  · subst hn
    simpa using integral_tent_cos_zero w hw0
  · rw [if_neg hn]
    exact integral_tent_cos w hw0 n hn

private lemma summable_fourierCoeff_vkEll (w : ℝ) (hw0 : 0 < w) (hw : w ≤ 1 / 2) :
    Summable (fourierCoeff (vkEll w)) := by
  have h2 : Summable fun n : ℤ => 1 / (n : ℝ) ^ 2 :=
    Real.summable_one_div_int_pow.2 (by norm_num)
  let C : ℝ := 1 / (Real.pi ^ 2 * w)
  have hbound : ∀ n : ℤ, n ≠ 0 → ‖fourierCoeff (vkEll w) n‖ ≤ C * (1 / (n : ℝ) ^ 2) := by
    intro n hn
    rw [fourierCoeff_vkEll w hw0 hw n, if_neg hn]
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have hden : 0 < Real.pi ^ 2 * (n : ℝ) ^ 2 * w := by positivity
    have hsin : Real.sin (Real.pi * (n : ℝ) * w) ^ 2 ≤ 1 := Real.sin_sq_le_one _
    have hnn : 0 ≤ Real.sin (Real.pi * (n : ℝ) * w) ^ 2 :=
      sq_nonneg _
    calc |Real.sin (Real.pi * (n : ℝ) * w) ^ 2 /
            (Real.pi ^ 2 * (n : ℝ) ^ 2 * w)|
        = Real.sin (Real.pi * (n : ℝ) * w) ^ 2 /
            (Real.pi ^ 2 * (n : ℝ) ^ 2 * w) := abs_of_nonneg (div_nonneg hnn hden.le)
      _ ≤ 1 / (Real.pi ^ 2 * (n : ℝ) ^ 2 * w) :=
          div_le_div_of_nonneg_right hsin hden.le
      _ = C * (1 / (n : ℝ) ^ 2) := by
          simp only [C]
          field_simp [hw0.ne', Real.pi_pos.ne', hnR]
          ring
  have h0 : Summable fun n : ℤ => if n = 0 then ‖fourierCoeff (vkEll w) 0‖ else 0 :=
    summable_of_ne_finset_zero (s := {0}) fun n hn => by
      rw [if_neg (by simpa using hn)]
  have hg : Summable fun n : ℤ =>
      (if n = 0 then ‖fourierCoeff (vkEll w) 0‖ else 0) + C * (1 / (n : ℝ) ^ 2) :=
    h0.add (h2.mul_left C)
  refine Summable.of_norm_bounded _ hg fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · rw [if_pos rfl]
    have : (1 : ℝ) / ((0 : ℤ) : ℝ) ^ 2 = 0 := by norm_num
    rw [this, mul_zero, add_zero]
  · rw [if_neg hn, zero_add]
    exact hbound n hn

private lemma hasSum_fourierCoeff_vkEll (w : ℝ) (hw0 : 0 < w) (hw : w ≤ 1 / 2) (y : ℝ) :
    HasSum (fun n : ℤ => fourierCoeff (vkEll w) n * VKe ((n : ℝ) * y))
      ((VKell y w : ℝ) : ℂ) := by
  have h := has_pointwise_sum_fourier_series_of_summable (T := 1) (f := vkEll w)
    (summable_fourierCoeff_vkEll w hw0 hw) (y : AddCircle (1 : ℝ))
  rw [vkEll_coe w y] at h
  refine h.congr_fun fun n => ?_
  rw [smul_eq_mul, fourier_coe_apply]
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (y : ℂ) / ((1 : ℝ) : ℂ) =
      ((2 * Real.pi * ((n : ℝ) * y) : ℝ) : ℂ) * Complex.I := by
    push_cast
    norm_num
    ring
  rw [harg]
  simp only [VKe]

private lemma vkf_eq_scaled_fourierCoeff (A : ℝ) (hA1 : 1 ≤ A) (n : ℤ) :
    (VKf A (n : ℝ) : ℂ) =
      ((Real.pi ^ 2 * A / 2 : ℝ) : ℂ) * fourierCoeff (vkEll (1 / (2 * A))) n := by
  have hA0 : 0 < A := lt_of_lt_of_le zero_lt_one hA1
  have hw0 : 0 < 1 / (2 * A) := by positivity
  have hw : 1 / (2 * A) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  rw [fourierCoeff_vkEll (1 / (2 * A)) hw0 hw n, ← Complex.ofReal_mul]
  congr 1
  by_cases hn : n = 0
  · subst hn
    simp [VKf]
    field_simp [hA0.ne']
    ring
  · have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have hx0 : (n : ℝ) ≠ 0 := hnR
    rw [VKf, if_neg hx0, if_neg hn]
    have harg : Real.pi * (n : ℝ) / (2 * A) =
        Real.pi * (n : ℝ) * (1 / (2 * A)) := by
      field_simp [hA0.ne']
    rw [harg]
    field_simp [hA0.ne', hnR, Real.pi_pos.ne']
    ring


theorem vk_fourier_kernel : VKFourierStatement := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A hA1 y
    have hA0 : 0 < A := lt_of_lt_of_le zero_lt_one hA1
    have hw0 : 0 < 1 / (2 * A) := by positivity
    have hw : 1 / (2 * A) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hsum := hasSum_fourierCoeff_vkEll (1 / (2 * A)) hw0 hw y
    have hscaled := hsum.mul_left ((Real.pi ^ 2 * A / 2 : ℝ) : ℂ)
    have hfun : (fun n : ℤ =>
        ((Real.pi ^ 2 * A / 2 : ℝ) : ℂ) *
          (fourierCoeff (vkEll (1 / (2 * A))) n * VKe ((n : ℝ) * y))) =
        fun n : ℤ => VKe ((n : ℝ) * y) * (VKf A (n : ℝ) : ℂ) := by
      funext n
      rw [← mul_assoc, ← vkf_eq_scaled_fourierCoeff A hA1 n]
      ring
    have htsum : (∑' n : ℤ, VKe ((n : ℝ) * y) * (VKf A (n : ℝ) : ℂ)) =
        ((Real.pi ^ 2 * A / 2 : ℝ) : ℂ) * ((VKell y (1 / (2 * A)) : ℝ) : ℂ) := by
      rw [← hfun]
      exact hscaled.tsum_eq
    rw [htsum]
    push_cast
    ring
  · intro x w
    unfold VKell
    exact le_max_left _ _
  · intro x w hw
    unfold VKell
    refine max_le zero_le_one ?_
    have hdist := vkNearestIntDist_nonneg x
    have hdiv : 0 ≤ VKNearestIntDist x / w := div_nonneg hdist hw.le
    linarith
  · intro x w hw hle
    unfold VKell
    have h : 1 - VKNearestIntDist x / w ≤ 0 := by
      have hge : 1 ≤ VKNearestIntDist x / w := (one_le_div hw).mpr hle
      linarith
    exact max_eq_left h
  · intro A x hA
    unfold VKf
    split_ifs
    · positivity
    · positivity
  · intro A x hA1 hx1 hxA
    have hA0 : 0 < A := lt_of_lt_of_le zero_lt_one hA1
    have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    have hxne : x ≠ 0 := hx0.ne'
    unfold VKf
    rw [if_neg hxne]
    have hθ0 : 0 ≤ Real.pi * x / (2 * A) := by positivity
    have hθle : Real.pi * x / (2 * A) ≤ Real.pi / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Real.pi_pos]
    have hmul := Real.mul_le_sin hθ0 hθle
    have hsin_ge : x / A ≤ Real.sin (Real.pi * x / (2 * A)) := by
      have hval : 2 / Real.pi * (Real.pi * x / (2 * A)) = x / A := by
        field_simp [Real.pi_pos.ne', hA0.ne']
        ring
      rwa [hval] at hmul
    have hge : 1 ≤ A * Real.sin (Real.pi * x / (2 * A)) / x := by
      have hm := mul_le_mul_of_nonneg_left hsin_ge hA0.le
      have hAx : A * (x / A) = x := by
        field_simp [hA0.ne']
      rw [hAx] at hm
      have hle' : x ≤ A * Real.sin (Real.pi * x / (2 * A)) := hm
      rw [le_div_iff₀ hx0]
      linarith
    have hsq : 1 ≤ (A * Real.sin (Real.pi * x / (2 * A)) / x) ^ 2 := by
      nlinarith [hge, sq_nonneg (A * Real.sin (Real.pi * x / (2 * A)) / x - 1)]
    exact hsq

end FourierCoeff

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux