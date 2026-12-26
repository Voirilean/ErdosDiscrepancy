import Mathlib
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.ParsevalAux.Core
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.ParsevalAux.Smoothing

/-!
# Mean square of the truncated Perron integral

The core computation of Lemma 14 of Matomäki–Radziwiłł (`arXiv:1501.04585v4`, pp. 22–23), in the
form without low-frequency splitting used in Matomäki–Radziwiłł–Tao (`arXiv:1503.05121v3`,
Appendix A):
`(1/X) ∫_X^{2X} |perronIntegral|² ≤ C (X²/h²) ∫_{-T}^{T} |A(1+it)|² w(t)² dt`.
-/

noncomputable section

open scoped BigOperators Classical
open MeasureTheory Set

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.ParsevalAux

/-- The mean square bound for the truncated Perron integral (MR Lemma 14). -/
def PerronMeanSquareStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (X h T : ℝ) (a : ℕ → ℂ), 10 ≤ X → 1 ≤ h → h ≤ X → 0 ≤ T →
      (1 / X) * (∫ x in X..(2 * X), ‖perronIntegral a X h T x‖ ^ 2) ≤
        C * ((X ^ 2 / h ^ 2) * ∫ t in (-T)..T, ‖APoly a X t‖ ^ 2 * pweight X h t ^ 2)

private theorem swap_interval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → ℝ → E} (hf : Continuous (Function.uncurry f)) {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) :
    ∫ x in a..b, ∫ y in c..d, f x y = ∫ y in c..d, ∫ x in a..b, f x y := by
  simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  refine MeasureTheory.integral_integral_swap ?_
  rw [Measure.prod_restrict]
  exact (hf.continuousOn.integrableOn_compact
    ((isCompact_Icc (a := a) (b := b)).prod (isCompact_Icc (a := c) (b := d)))).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

private theorem sq_integral_le {φ : ℝ → ℝ} (hφ : Continuous φ) {a b : ℝ} (hab : a ≤ b) :
    (∫ x in a..b, φ x) ^ 2 ≤ (b - a) * ∫ x in a..b, φ x ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  set I := ∫ x in a..b, φ x with hI
  set J := ∫ x in a..b, φ x ^ 2 with hJ
  have h0 : 0 ≤ ∫ x in a..b, ((b - a) * φ x - I) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _
  have e : (∫ x in a..b, ((b - a) * φ x - I) ^ 2) = (b - a) * ((b - a) * J - I ^ 2) := by
    have h1 : (fun x => ((b - a) * φ x - I) ^ 2)
        = fun x => ((b - a) ^ 2 * φ x ^ 2 - (2 * (b - a) * I) * φ x) + I ^ 2 := by
      funext x
      ring
    have i1 : IntervalIntegrable (fun x => (b - a) ^ 2 * φ x ^ 2) volume a b :=
      (continuous_const.mul (hφ.pow 2)).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun x => (2 * (b - a) * I) * φ x) volume a b :=
      (continuous_const.mul hφ).intervalIntegrable _ _
    rw [h1, intervalIntegral.integral_add (i1.sub i2) intervalIntegrable_const,
      intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
      ← hI, ← hJ]
    ring
  rw [e] at h0
  have h2 := nonneg_of_mul_nonneg_right h0 (sub_pos.2 hlt)
  linarith

private theorem window_le (c T : ℝ) :
    ∫ t in (-T)..T, 1 / (1 + (c - t) ^ 2) ≤ Real.pi := by
  have e : (fun t : ℝ => 1 / (1 + (c - t) ^ 2)) = fun t => 1 / (1 + (t - c) ^ 2) := by
    funext t
    ring
  rw [e, intervalIntegral.integral_comp_sub_right (fun x : ℝ => 1 / (1 + x ^ 2)) c,
    integral_one_div_one_add_sq]
  have h1 := Real.arctan_lt_pi_div_two (T - c)
  have h2 := Real.neg_pi_div_two_lt_arctan (-T - c)
  linarith

private theorem kernel_double_le {b : ℝ → ℝ} (hb : Continuous b) {T : ℝ} (hT : 0 ≤ T) :
    ∫ t1 in (-T)..T, ∫ t2 in (-T)..T, b t1 * b t2 * (1 / (1 + (t1 - t2) ^ 2))
      ≤ Real.pi * ∫ t in (-T)..T, b t ^ 2 := by
  have hTT : -T ≤ T := by linarith
  have hk : Continuous fun p : ℝ × ℝ => 1 / (1 + (p.1 - p.2) ^ 2) :=
    continuous_const.div (continuous_const.add ((continuous_fst.sub continuous_snd).pow 2))
      fun p => by positivity
  set F1 : ℝ → ℝ → ℝ := fun t1 t2 => b t1 ^ 2 * (1 / (1 + (t1 - t2) ^ 2)) with hF1
  set F2 : ℝ → ℝ → ℝ := fun t1 t2 => b t2 ^ 2 * (1 / (1 + (t1 - t2) ^ 2)) with hF2
  have c1 : Continuous (Function.uncurry F1) := ((hb.comp continuous_fst).pow 2).mul hk
  have c2 : Continuous (Function.uncurry F2) := ((hb.comp continuous_snd).pow 2).mul hk
  have c0 : Continuous (Function.uncurry fun t1 t2 => b t1 * b t2 * (1 / (1 + (t1 - t2) ^ 2))) :=
    ((hb.comp continuous_fst).mul (hb.comp continuous_snd)).mul hk
  have d0 : Continuous fun t1 => ∫ t2 in (-T)..T, b t1 * b t2 * (1 / (1 + (t1 - t2) ^ 2)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' c0 _ _
  have d1 : Continuous fun t1 => ∫ t2 in (-T)..T, F1 t1 t2 :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' c1 _ _
  have d2 : Continuous fun t1 => ∫ t2 in (-T)..T, F2 t1 t2 :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' c2 _ _
  have hinner : ∀ t1, (∫ t2 in (-T)..T, b t1 * b t2 * (1 / (1 + (t1 - t2) ^ 2)))
      ≤ (1 / 2) * ((∫ t2 in (-T)..T, F1 t1 t2) + ∫ t2 in (-T)..T, F2 t1 t2) := by
    intro t1
    have j0 : IntervalIntegrable
        (fun t2 => b t1 * b t2 * (1 / (1 + (t1 - t2) ^ 2))) volume (-T) T :=
      (c0.comp (Continuous.Prod.mk t1)).intervalIntegrable _ _
    have j1 : IntervalIntegrable (fun t2 => F1 t1 t2) volume (-T) T :=
      (c1.comp (Continuous.Prod.mk t1)).intervalIntegrable _ _
    have j2 : IntervalIntegrable (fun t2 => F2 t1 t2) volume (-T) T :=
      (c2.comp (Continuous.Prod.mk t1)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add j1 j2, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hTT j0 ((j1.add j2).const_mul _) fun t2 _ => ?_
    have hk0 : 0 ≤ 1 / (1 + (t1 - t2) ^ 2) := by positivity
    have hab : b t1 * b t2 ≤ (1 / 2) * (b t1 ^ 2 + b t2 ^ 2) := by
      have := two_mul_le_add_sq (b t1) (b t2)
      linarith
    calc b t1 * b t2 * (1 / (1 + (t1 - t2) ^ 2))
        ≤ (1 / 2) * (b t1 ^ 2 + b t2 ^ 2) * (1 / (1 + (t1 - t2) ^ 2)) :=
          mul_le_mul_of_nonneg_right hab hk0
      _ = (1 / 2) * (F1 t1 t2 + F2 t1 t2) := by
          simp only [hF1, hF2]
          ring
  have hb2 : IntervalIntegrable (fun t => b t ^ 2) volume (-T) T :=
    (hb.pow 2).intervalIntegrable _ _
  have e1 : (∫ t1 in (-T)..T, ∫ t2 in (-T)..T, F1 t1 t2)
      ≤ Real.pi * ∫ t in (-T)..T, b t ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hTT (d1.intervalIntegrable _ _)
      (hb2.const_mul _) fun t1 _ => ?_
    simp only [hF1]
    rw [intervalIntegral.integral_const_mul, mul_comm Real.pi]
    exact mul_le_mul_of_nonneg_left (window_le t1 T) (sq_nonneg _)
  have e2 : (∫ t1 in (-T)..T, ∫ t2 in (-T)..T, F2 t1 t2)
      ≤ Real.pi * ∫ t in (-T)..T, b t ^ 2 := by
    rw [swap_interval c2 hTT hTT, ← intervalIntegral.integral_const_mul]
    have d3 : Continuous fun t2 => ∫ t1 in (-T)..T, F2 t1 t2 :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun t2 t1 => F2 t1 t2) (c2.comp continuous_swap) _ _
    refine intervalIntegral.integral_mono_on hTT (d3.intervalIntegrable _ _)
      (hb2.const_mul _) fun t2 _ => ?_
    simp only [hF2]
    rw [intervalIntegral.integral_const_mul, mul_comm Real.pi]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have e : (fun t1 : ℝ => 1 / (1 + (t1 - t2) ^ 2)) = fun t1 => 1 / (1 + (t2 - t1) ^ 2) := by
      funext t1
      ring
    rw [e]
    exact window_le t2 T
  calc ∫ t1 in (-T)..T, ∫ t2 in (-T)..T, b t1 * b t2 * (1 / (1 + (t1 - t2) ^ 2))
      ≤ ∫ t1 in (-T)..T,
          (1 / 2) * ((∫ t2 in (-T)..T, F1 t1 t2) + ∫ t2 in (-T)..T, F2 t1 t2) :=
        intervalIntegral.integral_mono_on hTT (d0.intervalIntegrable _ _)
          (((d1.add d2).const_smul (1 / 2 : ℝ)).intervalIntegrable _ _) fun t1 _ => hinner t1
    _ = (1 / 2) * ((∫ t1 in (-T)..T, ∫ t2 in (-T)..T, F1 t1 t2)
          + ∫ t1 in (-T)..T, ∫ t2 in (-T)..T, F2 t1 t2) := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add (d1.intervalIntegrable _ _) (d2.intervalIntegrable _ _)]
    _ ≤ Real.pi * ∫ t in (-T)..T, b t ^ 2 := by linarith

/-- The kernel `((1 + u)^{1+it} - 1) / (1 + it)`, extended continuously to `u < 0`. -/
private def Fker (u t : ℝ) : ℂ :=
  (Complex.exp ((1 + (t : ℂ) * Complex.I) * (Real.log (1 + max u 0) : ℂ)) - 1)
    / (1 + (t : ℂ) * Complex.I)

private theorem sline_ne_zero (t : ℝ) : (1 + (t : ℂ) * Complex.I) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

private theorem continuous_Fker : Continuous fun p : ℝ × ℝ => Fker p.1 p.2 := by
  have hs : Continuous fun p : ℝ × ℝ => 1 + (p.2 : ℂ) * Complex.I :=
    continuous_const.add ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  have hl : Continuous fun p : ℝ × ℝ => Real.log (1 + max p.1 0) := by
    refine Continuous.log (continuous_const.add (continuous_fst.max continuous_const)) fun p => ?_
    have := le_max_right p.1 0
    linarith
  unfold Fker
  exact ((Complex.continuous_exp.comp
    (hs.mul (Complex.continuous_ofReal.comp hl))).sub continuous_const).div hs
    fun p => sline_ne_zero p.2

private theorem ofReal_cpow_eq_exp {y : ℝ} (hy : 0 < y) (s : ℂ) :
    (y : ℂ) ^ s = Complex.exp (s * (Real.log y : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hy.ne'), mul_comm,
    Complex.ofReal_log hy.le]

private theorem Fker_eq {u : ℝ} (hu : 0 ≤ u) (t : ℝ) :
    Fker u t = (((1 + u : ℝ) : ℂ) ^ (1 + (t : ℂ) * Complex.I) - 1)
      / (1 + (t : ℂ) * Complex.I) := by
  unfold Fker
  rw [max_eq_left hu, ofReal_cpow_eq_exp (by linarith)]

private theorem norm_exp_sline {y : ℝ} (hy : 0 < y) (t : ℝ) :
    ‖Complex.exp ((1 + (t : ℂ) * Complex.I) * (Real.log y : ℂ))‖ = y := by
  rw [Complex.norm_eq_abs, Complex.abs_exp]
  have : ((1 + (t : ℂ) * Complex.I) * (Real.log y : ℂ)).re = Real.log y := by
    simp
  rw [this, Real.exp_log hy]

private theorem norm_Fker_le_u {u : ℝ} (hu : 0 ≤ u) (t : ℝ) : ‖Fker u t‖ ≤ u := by
  set s : ℂ := 1 + (t : ℂ) * Complex.I with hs
  have hs0 : s ≠ 0 := sline_ne_zero t
  have hd : ∀ v ∈ Icc (0 : ℝ) u,
      HasDerivWithinAt (fun v : ℝ => Complex.exp (s * (Real.log (1 + v) : ℂ)))
        (Complex.exp (s * (Real.log (1 + v) : ℂ)) * (s * ((1 / (1 + v) : ℝ) : ℂ)))
        (Icc 0 u) v := by
    intro v hv
    have h1 : (1 + v) ≠ 0 := by
      have := hv.1
      linarith
    have h2 : HasDerivAt (fun v : ℝ => Real.log (1 + v)) (1 / (1 + v)) v :=
      ((hasDerivAt_id v).const_add 1).log h1
    exact ((h2.ofReal_comp.const_mul s).cexp).hasDerivWithinAt
  have hbound : ∀ v ∈ Ico (0 : ℝ) u,
      ‖Complex.exp (s * (Real.log (1 + v) : ℂ)) * (s * ((1 / (1 + v) : ℝ) : ℂ))‖ ≤ ‖s‖ := by
    intro v hv
    have h1 : 0 < 1 + v := by
      have := hv.1
      linarith
    rw [norm_mul, norm_mul, hs, norm_exp_sline h1, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (one_div_pos.2 h1)]
    refine le_of_eq ?_
    field_simp
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hd hbound u (right_mem_Icc.2 hu)
  simp only [add_zero, Real.log_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    sub_zero] at h
  unfold Fker
  rw [max_eq_left hu, norm_div, ← hs, div_le_iff₀ (norm_pos_iff.2 hs0), mul_comm u]
  exact h

private theorem norm_Fker_le_div {u : ℝ} (hu : 0 ≤ u) (hu3 : u ≤ 3) (t : ℝ) :
    ‖Fker u t‖ ≤ 10 / (1 + |t|) := by
  set s : ℂ := 1 + (t : ℂ) * Complex.I with hs
  have ht : (0 : ℝ) < 1 + |t| := by positivity
  have hsn : (1 + |t|) / 2 ≤ ‖s‖ := by
    have h1 : ‖s‖ ^ 2 = 1 + t ^ 2 := by
      rw [Complex.norm_eq_abs, Complex.sq_abs, Complex.normSq_apply, hs]
      simp
      ring
    have h2 : ((1 + |t|) / 2) ^ 2 ≤ ‖s‖ ^ 2 := by
      rw [h1]
      have := sq_abs t
      nlinarith [sq_nonneg (|t| - 1)]
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) h2
  have hs0 : 0 < ‖s‖ := lt_of_lt_of_le (by positivity) hsn
  unfold Fker
  rw [max_eq_left hu, norm_div, ← hs, div_le_div_iff₀ hs0 ht]
  have h1 : ‖Complex.exp (s * (Real.log (1 + u) : ℂ)) - 1‖ ≤ 5 := by
    refine (norm_sub_le _ _).trans ?_
    rw [hs, norm_exp_sline (by linarith), norm_one]
    linarith
  calc ‖Complex.exp (s * (Real.log (1 + u) : ℂ)) - 1‖ * (1 + |t|)
      ≤ 5 * (1 + |t|) := mul_le_mul_of_nonneg_right h1 ht.le
    _ ≤ 10 * ‖s‖ := by linarith

private theorem norm_Fker_le_weight {X h u : ℝ} (hX : 0 < X) (hhX : h ≤ X) (hu : 0 ≤ u)
    (hu' : u ≤ 3 * h / X) (t : ℝ) : ‖Fker u t‖ ≤ 30 * pweight X h t := by
  have hhX' : h / X ≤ 1 := (div_le_one hX).2 hhX
  have e : 3 * h / X = 3 * (h / X) := by ring
  have hu3 : u ≤ 3 := by linarith
  have h1 := norm_Fker_le_u hu t
  have h2 := norm_Fker_le_div hu hu3 t
  have ht : (0 : ℝ) < 1 + |t| := by positivity
  have hhX0 : 0 ≤ h / X := by
    have : 0 ≤ 3 * (h / X) := by linarith
    linarith
  unfold pweight
  rcases le_total (h / X) (1 / (1 + |t|)) with hm | hm
  · rw [min_eq_left hm]
    linarith
  · rw [min_eq_right hm]
    have e2 : 30 * (1 / (1 + |t|)) = 3 * (10 / (1 + |t|)) := by ring
    have : 0 ≤ 10 / (1 + |t|) := by positivity
    linarith

/-- The averaging identity behind the smoothing of the Perron kernel. -/
private theorem average_identity {x h : ℝ} (hx : 0 < x) (hh : 0 < h) (t : ℝ) :
    (((x + h : ℝ) : ℂ) ^ (1 + (t : ℂ) * Complex.I)
          - (x : ℂ) ^ (1 + (t : ℂ) * Complex.I)) / ((h : ℂ) * (1 + (t : ℂ) * Complex.I))
      = 1 / (2 * (h : ℂ) ^ 2) *
        ((x : ℂ) ^ (1 + (t : ℂ) * Complex.I) * (x : ℂ) * (∫ u in (h / x)..(3 * h / x), Fker u t)
          - ((x + h : ℝ) : ℂ) ^ (1 + (t : ℂ) * Complex.I) * ((x + h : ℝ) : ℂ)
              * ∫ u in (0 : ℝ)..(2 * h / (x + h)), Fker u t) := by
  set s : ℂ := 1 + (t : ℂ) * Complex.I with hs
  have hs0 : s ≠ 0 := sline_ne_zero t
  have hsre : 0 < s.re := by simp [hs]
  have hxh : 0 < x + h := by linarith
  have hcp : Continuous fun y : ℝ => (y : ℂ) ^ s := Complex.continuous_ofReal_cpow_const hsre
  set f : ℝ → ℂ := fun w => (((x + w : ℝ) : ℂ) ^ s - (x : ℂ) ^ s) / s with hf
  set g : ℝ → ℂ := fun w => (((x + w : ℝ) : ℂ) ^ s - ((x + h : ℝ) : ℂ) ^ s) / s with hg
  have fc : Continuous f :=
    ((hcp.comp (continuous_const.add continuous_id)).sub continuous_const).div_const _
  have gc : Continuous g :=
    ((hcp.comp (continuous_const.add continuous_id)).sub continuous_const).div_const _
  have h1 : (∫ w in h..(3 * h), f w)
      = (x : ℂ) ^ s * (x : ℂ) * ∫ u in (h / x)..(3 * h / x), Fker u t := by
    have h2 := intervalIntegral.smul_integral_comp_mul_left (a := h / x) (b := 3 * h / x)
      (f := f) x
    have e1 : x * (h / x) = h := by field_simp
    have e2 : x * (3 * h / x) = 3 * h := by field_simp
    rw [e1, e2] at h2
    rw [← h2, Complex.real_smul]
    have h3 : (∫ u in (h / x)..(3 * h / x), f (x * u))
        = ∫ u in (h / x)..(3 * h / x), (x : ℂ) ^ s * Fker u t := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      have hle : h / x ≤ 3 * h / x := by
        rw [div_le_div_iff_of_pos_right hx]
        linarith
      rw [uIcc_of_le hle] at hu
      have hu0 : 0 ≤ u := le_trans (div_pos hh hx).le hu.1
      have e3 : ((x + x * u : ℝ) : ℂ) ^ s = (x : ℂ) ^ s * ((1 + u : ℝ) : ℂ) ^ s := by
        have e4 : ((x + x * u : ℝ) : ℂ) = (x : ℂ) * ((1 + u : ℝ) : ℂ) := by
          push_cast
          ring
        rw [e4, Complex.mul_cpow_ofReal_nonneg hx.le (by linarith)]
      simp only [hf]
      rw [e3, Fker_eq hu0, ← hs]
      ring
    rw [h3, intervalIntegral.integral_const_mul]
    ring
  have h4 : (∫ w in h..(3 * h), g w)
      = ((x + h : ℝ) : ℂ) ^ s * ((x + h : ℝ) : ℂ)
          * ∫ u in (0 : ℝ)..(2 * h / (x + h)), Fker u t := by
    have h2 := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 2 * h / (x + h))
      (f := g) (x + h) h
    have e1 : h + (x + h) * 0 = h := by ring
    have e2 : h + (x + h) * (2 * h / (x + h)) = 3 * h := by
      field_simp
      ring
    rw [e1, e2] at h2
    rw [← h2, Complex.real_smul]
    have h3 : (∫ u in (0 : ℝ)..(2 * h / (x + h)), g (h + (x + h) * u))
        = ∫ u in (0 : ℝ)..(2 * h / (x + h)), ((x + h : ℝ) : ℂ) ^ s * Fker u t := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      have hle : (0 : ℝ) ≤ 2 * h / (x + h) := div_nonneg (by linarith) hxh.le
      rw [uIcc_of_le hle] at hu
      have hu0 : 0 ≤ u := hu.1
      have e3 : ((x + (h + (x + h) * u) : ℝ) : ℂ) ^ s
          = ((x + h : ℝ) : ℂ) ^ s * ((1 + u : ℝ) : ℂ) ^ s := by
        have e4 : ((x + (h + (x + h) * u) : ℝ) : ℂ)
            = ((x + h : ℝ) : ℂ) * ((1 + u : ℝ) : ℂ) := by
          push_cast
          ring
        rw [e4, Complex.mul_cpow_ofReal_nonneg hxh.le (by linarith)]
      simp only [hg]
      rw [e3, Fker_eq hu0, ← hs]
      ring
    rw [h3, intervalIntegral.integral_const_mul]
    ring
  have h5 : (∫ w in h..(3 * h), f w) - (∫ w in h..(3 * h), g w)
      = (2 * (h : ℂ)) * ((((x + h : ℝ) : ℂ) ^ s - (x : ℂ) ^ s) / s) := by
    rw [← intervalIntegral.integral_sub (fc.intervalIntegrable _ _) (gc.intervalIntegrable _ _)]
    have e : (fun w => f w - g w) = fun _ => (((x + h : ℝ) : ℂ) ^ s - (x : ℂ) ^ s) / s := by
      funext w
      simp only [hf, hg]
      ring
    rw [e, intervalIntegral.integral_const, Complex.real_smul]
    push_cast
    ring
  have hh0 : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  rw [← h1, ← h4, h5]
  field_simp
  ring

attribute [local irreducible] Fker in
set_option maxHeartbeats 1000000 in
/-- **Mean square of the truncated Perron integral** (MR Lemma 14). -/
theorem perron_mean_square_bound : PerronMeanSquareStatement := by
  obtain ⟨g, hgC, hg0, -, hgone, hgsupp, Cg, hCg, hgdec⟩ := smoothBump_exists
  refine ⟨5000 * Cg, by positivity, ?_⟩
  intro X h T a hX hh hhX hT
  have hX0 : 0 < X := by linarith
  have hh0 : 0 < h := by linarith
  have hTT : -T ≤ T := by linarith
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ → ℂ, A = fun (t : ℝ) => APoly a X t := ⟨_, rfl⟩
  have hA : Continuous A := by
    rw [hAdef]
    unfold APoly dPoly
    refine continuous_finset_sum _ fun n hn => ?_
    have hn0 : (n : ℂ) ≠ 0 := by
      rw [Finset.mem_Icc] at hn
      have h1 : 0 < ⌊X⌋₊ := Nat.floor_pos.2 (by linarith)
      have h2 : 0 < n := lt_of_lt_of_le h1 hn.1
      exact_mod_cast h2.ne'
    refine continuous_const.div (Continuous.const_cpow ?_ (Or.inl hn0)) fun t => ?_
    · exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    · exact Complex.cpow_ne_zero_iff.2 (Or.inl hn0)
  set I := ∫ t in (-T)..T, ‖APoly a X t‖ ^ 2 * pweight X h t ^ 2 with hIdef
  have hpw : Continuous fun t => pweight X h t := by
    unfold pweight
    exact continuous_const.min (continuous_const.div (continuous_const.add continuous_abs)
      fun t => by positivity)
  have hI0 : 0 ≤ I :=
    intervalIntegral.integral_nonneg hTT fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ → ℝ, L = fun (y : ℝ) => Real.log (max y (X / 4)) := ⟨_, rfl⟩
  have hL : Continuous L := by
    rw [hLdef]
    exact Continuous.log (continuous_id.max continuous_const)
      fun y => (lt_max_of_lt_right (by positivity : (0 : ℝ) < X / 4)).ne'
  have hLlog : ∀ y, X / 4 ≤ y → L y = Real.log y := fun y hy => by
    simp only [hLdef, max_eq_left hy]
  obtain ⟨E, hEdef⟩ : ∃ E : ℝ → ℝ → ℂ, E = fun (t y : ℝ) => Complex.exp ((t : ℂ) * Complex.I * (L y : ℂ)) := ⟨_, rfl⟩
  have hE : Continuous fun p : ℝ × ℝ => E p.1 p.2 := by
    rw [hEdef]
    exact Complex.continuous_exp.comp
      (((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const).mul
        (Complex.continuous_ofReal.comp (hL.comp continuous_snd)))
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ → ℝ → ℂ, B = fun (u t : ℝ) => A t * Fker u t := ⟨_, rfl⟩
  have hB : Continuous fun p : ℝ × ℝ => B p.1 p.2 := by
    rw [hBdef]
    exact (hA.comp continuous_snd).mul continuous_Fker
  have hE2 : ∀ {Z : Type} [TopologicalSpace Z] {f g : Z → ℝ}, Continuous f → Continuous g →
      Continuous fun z => E (f z) (g z) := fun hf hg => hE.comp (hf.prod_mk hg)
  have hB2 : ∀ {Z : Type} [TopologicalSpace Z] {f g : Z → ℝ}, Continuous f → Continuous g →
      Continuous fun z => B (f z) (g z) := fun hf hg => hB.comp (hf.prod_mk hg)
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ → ℝ → ℂ, G = fun (u y : ℝ) => ∫ t in (-T)..T, B u t * E t y := ⟨_, rfl⟩
  have hG : Continuous fun p : ℝ × ℝ => G p.1 p.2 := by
    have h3 : Continuous (Function.uncurry fun (p : ℝ × ℝ) (t : ℝ) => B p.1 t * E t p.2) :=
      (hB2 (continuous_fst.comp continuous_fst) continuous_snd).mul
        (hE2 continuous_snd (continuous_snd.comp continuous_fst))
    have h4 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) h3 (-T) T
    rw [hGdef]
    exact h4
  have hG2 : ∀ {Z : Type} [TopologicalSpace Z] {f g : Z → ℝ}, Continuous f → Continuous g →
      Continuous fun z => G (f z) (g z) := fun hf hg => hG.comp (hf.prod_mk hg)
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ → ℝ → ℝ, Q = fun (u y : ℝ) => y ^ 4 * ‖G u y‖ ^ 2 := ⟨_, rfl⟩
  have hQ : Continuous fun p : ℝ × ℝ => Q p.1 p.2 := by
    rw [hQdef]
    exact (continuous_snd.pow 4).mul (hG.norm.pow 2)
  have hQ0 : ∀ u y, 0 ≤ Q u y := fun u y => by
    rw [hQdef]
    exact mul_nonneg (by positivity) (sq_nonneg _)
  have hQu : ∀ u, Continuous fun y => Q u y := fun u => hQ.comp (Continuous.Prod.mk u)
  set U := 3 * h / X with hUdef
  have hU0 : 0 ≤ U := by
    rw [hUdef]
    positivity
  -- the mean value estimate with a smooth weight
  have hW : ∀ u ∈ Icc (0 : ℝ) U, ∀ Y : ℝ, X ≤ Y →
      ∫ y in (Y / 2)..(4 * Y), g (y / Y) * Q u y ≤ 900 * Real.pi * Cg * Y ^ 5 * I := by
    intro u hu Y hY
    have hY0 : 0 < Y := lt_of_lt_of_le hX0 hY
    have hYY : Y / 2 ≤ 4 * Y := by linarith
    have hgY : Continuous fun y => g (y / Y) := hgC.continuous.comp (continuous_id.div_const _)
    obtain ⟨w, hwdef⟩ : ∃ w : ℝ → ℂ, w = fun (y : ℝ) => ((g (y / Y) * y ^ 4 : ℝ) : ℂ) := ⟨_, rfl⟩
    have hw : Continuous w := by
      rw [hwdef]
      exact Complex.continuous_ofReal.comp (hgY.mul (continuous_id.pow 4))
    obtain ⟨K, hKdef⟩ : ∃ K : ℝ → ℂ, K = fun (τ : ℝ) => ∫ y in (Y / 2)..(4 * Y), w y * E τ y := ⟨_, rfl⟩
    have hKbound : ∀ τ : ℝ, ‖K τ‖ ≤ Y ^ 5 * (Cg / (1 + τ ^ 2)) := by
      intro τ
      set M := ∫ v in Ioi (0 : ℝ), (g v : ℂ) * (v : ℂ) ^ ((4 : ℂ) + (τ : ℂ) * Complex.I) with hM
      have hM1 : M = ∫ v in (1 / 2 : ℝ)..4,
          (g v : ℂ) * (v : ℂ) ^ ((4 : ℂ) + (τ : ℂ) * Complex.I) := by
        rw [intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 4),
          ← integral_Icc_eq_integral_Ioc]
        refine setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioi
          (fun v hv => lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hv.1) (fun v hv => ?_)
        rw [hgsupp v hv.2, Complex.ofReal_zero, zero_mul]
      have h2 := intervalIntegral.smul_integral_comp_mul_left (a := (1 / 2 : ℝ)) (b := 4)
        (f := fun y => w y * E τ y) Y
      have e1 : Y * (1 / 2) = Y / 2 := by ring
      have e2 : Y * 4 = 4 * Y := by ring
      rw [e1, e2] at h2
      have h3 : (∫ v in (1 / 2 : ℝ)..4, w (Y * v) * E τ (Y * v))
          = (((Y ^ 4 : ℝ) : ℂ) * Complex.exp ((τ : ℂ) * Complex.I * (Real.log Y : ℂ))) * M := by
        rw [hM1, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun v hv => ?_
        rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 4)] at hv
        have hv0 : 0 < v := lt_of_lt_of_le (by norm_num) hv.1
        have hYv : X / 4 ≤ Y * v := by
          have h1 : X * (1 / 2) ≤ Y * v := mul_le_mul hY hv.1 (by norm_num) hY0.le
          linarith
        have e3 : Y * v / Y = v := by field_simp
        have e4 : (v : ℂ) ^ ((4 : ℂ) + (τ : ℂ) * Complex.I)
            = (v : ℂ) ^ 4 * Complex.exp ((τ : ℂ) * Complex.I * (Real.log v : ℂ)) := by
          rw [Complex.cpow_add _ _ (by exact_mod_cast hv0.ne'),
            ofReal_cpow_eq_exp hv0 ((τ : ℂ) * Complex.I)]
          congr 1
          exact_mod_cast Complex.cpow_natCast (v : ℂ) 4
        simp only [hwdef, hEdef]
        rw [e3, hLlog _ hYv, Real.log_mul hY0.ne' hv0.ne', e4, Complex.ofReal_add, mul_add,
          Complex.exp_add]
        push_cast
        ring
      rw [h3] at h2
      have h4 : K τ = (Y : ℂ) * ((((Y ^ 4 : ℝ) : ℂ)
          * Complex.exp ((τ : ℂ) * Complex.I * (Real.log Y : ℂ))) * M) := by
        rw [← Complex.real_smul, h2, hKdef]
      have hexp : ‖Complex.exp ((τ : ℂ) * Complex.I * (Real.log Y : ℂ))‖ = 1 := by
        have e : (τ : ℂ) * Complex.I * (Real.log Y : ℂ)
            = ((τ * Real.log Y : ℝ) : ℂ) * Complex.I := by
          push_cast
          ring
        rw [e, Complex.norm_exp_ofReal_mul_I]
      rw [h4, norm_mul, norm_mul, norm_mul, hexp, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hY0, abs_of_pos (pow_pos hY0 4),
        ← mul_assoc, ← pow_succ']
      rw [hM]
      exact mul_le_mul_of_nonneg_left (hgdec τ) (pow_pos hY0 5).le
    have hBu : Continuous fun t => B u t := hB.comp (Continuous.Prod.mk u)
    obtain ⟨Φ, hΦdef⟩ : ∃ Φ : ℝ → ℝ → ℝ → ℂ, Φ = fun (y t1 t2 : ℝ) =>
      w y * ((B u t1 * E t1 y) * (starRingEnd ℂ) (B u t2 * E t2 y)) := ⟨_, rfl⟩
    have hΦ : Continuous fun p : ℝ × ℝ × ℝ => Φ p.1 p.2.1 p.2.2 := by
      have c1 : Continuous fun p : ℝ × ℝ × ℝ => B u p.2.1 * E p.2.1 p.1 :=
        (hB2 continuous_const (continuous_fst.comp continuous_snd)).mul
          (hE2 (continuous_fst.comp continuous_snd) continuous_fst)
      have c2 : Continuous fun p : ℝ × ℝ × ℝ => B u p.2.2 * E p.2.2 p.1 :=
        (hB2 continuous_const (continuous_snd.comp continuous_snd)).mul
          (hE2 (continuous_snd.comp continuous_snd) continuous_fst)
      rw [hΦdef]
      exact (hw.comp continuous_fst).mul (c1.mul (Complex.continuous_conj.comp c2))
    have hΦ2 : ∀ {Z : Type} [TopologicalSpace Z] {f g k : Z → ℝ}, Continuous f → Continuous g →
        Continuous k → Continuous fun z => Φ (f z) (g z) (k z) :=
      fun hf hg hk => hΦ.comp (hf.prod_mk (hg.prod_mk hk))
    have hΦ1 : Continuous (Function.uncurry fun y t1 => ∫ t2 in (-T)..T, Φ y t1 t2) := by
      have h3 : Continuous (Function.uncurry fun (p : ℝ × ℝ) (t2 : ℝ) => Φ p.1 p.2 t2) :=
        hΦ2 (continuous_fst.comp continuous_fst) (continuous_snd.comp continuous_fst)
          continuous_snd
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h3 _ _
    have hexpand : ∀ y, w y * (G u y * (starRingEnd ℂ) (G u y))
        = ∫ t1 in (-T)..T, ∫ t2 in (-T)..T, Φ y t1 t2 := by
      intro y
      have hi : Continuous fun t => B u t * E t y :=
        hBu.mul (hE2 continuous_id continuous_const)
      have hconj : (starRingEnd ℂ) (∫ t in (-T)..T, B u t * E t y)
          = ∫ t2 in (-T)..T, (starRingEnd ℂ) (B u t2 * E t2 y) :=
        (ContinuousLinearMap.intervalIntegral_comp_comm
          (μ := volume) (Complex.conjCLE : ℂ →L[ℝ] ℂ) (hi.intervalIntegrable (-T) T)).symm
      simp only [hGdef, hΦdef]
      rw [hconj]
      rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t1 _ => ?_
      try dsimp only
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    have hcast : ((∫ y in (Y / 2)..(4 * Y), g (y / Y) * Q u y : ℝ) : ℂ)
        = ∫ t1 in (-T)..T, ∫ t2 in (-T)..T,
            (B u t1 * (starRingEnd ℂ) (B u t2)) * K (t1 - t2) := by
      rw [← intervalIntegral.integral_ofReal]
      have h1 : (∫ y in (Y / 2)..(4 * Y), ((g (y / Y) * Q u y : ℝ) : ℂ))
          = ∫ y in (Y / 2)..(4 * Y), ∫ t1 in (-T)..T, ∫ t2 in (-T)..T, Φ y t1 t2 := by
        refine intervalIntegral.integral_congr fun y _ => ?_
        try dsimp only
        rw [← hexpand y, Complex.mul_conj']
        simp only [hwdef, hQdef]
        push_cast
        ring
      rw [h1, swap_interval hΦ1 hYY hTT]
      refine intervalIntegral.integral_congr fun t1 _ => ?_
      try dsimp only
      have h2 : Continuous (Function.uncurry fun y t2 => Φ y t1 t2) :=
        hΦ2 continuous_fst continuous_const continuous_snd
      rw [swap_interval h2 hYY hTT]
      refine intervalIntegral.integral_congr fun t2 _ => ?_
      simp only [hKdef]
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ => ?_
      have eE : E t1 y * (starRingEnd ℂ) (E t2 y) = E (t1 - t2) y := by
        simp only [hEdef]
        rw [← Complex.exp_conj, ← Complex.exp_add]
        congr 1
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
        push_cast
        ring
      simp only [hΦdef, map_mul]
      rw [← eE]
      ring
    obtain ⟨b, hbdef⟩ : ∃ b : ℝ → ℝ, b = fun (t : ℝ) => ‖B u t‖ := ⟨_, rfl⟩
    have hb : Continuous b := by
      rw [hbdef]
      exact hBu.norm
    obtain ⟨J, hJdef⟩ : ∃ J : ℝ → ℝ → ℝ, J = fun (t1 t2 : ℝ) => b t1 * b t2 * (1 / (1 + (t1 - t2) ^ 2)) := ⟨_, rfl⟩
    have hJ : Continuous (Function.uncurry J) := by
      rw [hJdef]
      exact ((hb.comp continuous_fst).mul (hb.comp continuous_snd)).mul
        (continuous_const.div (continuous_const.add ((continuous_fst.sub continuous_snd).pow 2))
          fun p => by positivity)
    have hK : Continuous K := by
      have h3 : Continuous (Function.uncurry fun (τ : ℝ) (y : ℝ) => w y * E τ y) :=
        (hw.comp continuous_snd).mul (hE2 continuous_fst continuous_snd)
      have h4 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := volume) h3 (Y / 2) (4 * Y)
      rw [hKdef]
      exact h4
    obtain ⟨Ψ, hΨdef⟩ : ∃ Ψ : ℝ → ℝ → ℂ, Ψ = fun (t1 t2 : ℝ) =>
      (B u t1 * (starRingEnd ℂ) (B u t2)) * K (t1 - t2) := ⟨_, rfl⟩
    have hΨ : Continuous (Function.uncurry Ψ) := by
      rw [hΨdef]
      exact ((hBu.comp continuous_fst).mul
        (Complex.continuous_conj.comp (hBu.comp continuous_snd))).mul
        (hK.comp (continuous_fst.sub continuous_snd))
    have hΨn : ∀ t1 t2, ‖Ψ t1 t2‖ ≤ (Y ^ 5 * Cg) * J t1 t2 := by
      intro t1 t2
      simp only [hΨdef, hJdef, hbdef]
      rw [norm_mul, norm_mul, RCLike.norm_conj]
      refine le_trans (mul_le_mul_of_nonneg_left (hKbound (t1 - t2))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))) (le_of_eq ?_)
      ring
    have d1 : Continuous fun t1 => ∫ t2 in (-T)..T, Ψ t1 t2 :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hΨ _ _
    have d2 : Continuous fun t1 => ∫ t2 in (-T)..T, J t1 t2 :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hJ _ _
    have hnorm : ‖∫ t1 in (-T)..T, ∫ t2 in (-T)..T, Ψ t1 t2‖
        ≤ (Y ^ 5 * Cg) * ∫ t1 in (-T)..T, ∫ t2 in (-T)..T, J t1 t2 := by
      refine (intervalIntegral.norm_integral_le_integral_norm hTT).trans ?_
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hTT (d1.norm.intervalIntegrable _ _)
        ((d2.const_smul (Y ^ 5 * Cg)).intervalIntegrable _ _) fun t1 _ => ?_
      refine (intervalIntegral.norm_integral_le_integral_norm hTT).trans ?_
      rw [← intervalIntegral.integral_const_mul]
      have j1 : Continuous fun t2 => Ψ t1 t2 := hΨ.comp (Continuous.Prod.mk t1)
      have j2 : Continuous fun t2 => J t1 t2 := hJ.comp (Continuous.Prod.mk t1)
      exact intervalIntegral.integral_mono_on hTT (j1.norm.intervalIntegrable _ _)
        ((continuous_const.mul j2).intervalIntegrable _ _) fun t2 _ => hΨn t1 t2
    have hb2 : (∫ t in (-T)..T, b t ^ 2) ≤ 900 * I := by
      have hI' : I = ∫ t in (-T)..T, ‖A t‖ ^ 2 * pweight X h t ^ 2 := by
        rw [hIdef, hAdef]
      rw [hI', ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hTT ((hb.pow 2).intervalIntegrable _ _)
        ((continuous_const.mul ((hA.norm.pow 2).mul (hpw.pow 2))).intervalIntegrable _ _)
        fun t _ => ?_
      have h1 := norm_Fker_le_weight hX0 hhX hu.1 hu.2 t
      have h2 : b t ≤ ‖A t‖ * (30 * pweight X h t) := by
        simp only [hbdef, hBdef, norm_mul]
        exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      have h3 := pow_le_pow_left₀ (show 0 ≤ b t by rw [hbdef]; exact norm_nonneg _) h2 2
      refine h3.trans (le_of_eq ?_)
      ring
    have hfin : (∫ y in (Y / 2)..(4 * Y), g (y / Y) * Q u y)
        ≤ (Y ^ 5 * Cg) * (Real.pi * (900 * I)) := by
      have h1 : (∫ y in (Y / 2)..(4 * Y), g (y / Y) * Q u y)
          ≤ ‖∫ t1 in (-T)..T, ∫ t2 in (-T)..T, Ψ t1 t2‖ := by
        simp only [hΨdef]
        rw [← hcast, Complex.norm_real]
        exact le_abs_self _
      refine h1.trans (hnorm.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
      rw [hJdef]
      refine (kernel_double_le hb hT).trans ?_
      exact mul_le_mul_of_nonneg_left hb2 Real.pi_pos.le
    refine hfin.trans (le_of_eq ?_)
    ring
  have hQint : ∀ u ∈ Icc (0 : ℝ) U,
      ∫ y in X..(3 * X), Q u y ≤ 8100 * Real.pi * Cg * X ^ 5 * I := by
    intro u hu
    have hii : ∀ c d : ℝ, IntervalIntegrable (fun y => Q u y) volume c d :=
      fun c d => (hQu u).intervalIntegrable c d
    have hpiece : ∀ Y : ℝ, X ≤ Y →
        ∫ y in Y..(2 * Y), Q u y ≤ 900 * Real.pi * Cg * Y ^ 5 * I := by
      intro Y hY
      have hY0 : 0 < Y := lt_of_lt_of_le hX0 hY
      have hgY : Continuous fun y => g (y / Y) := hgC.continuous.comp (continuous_id.div_const _)
      have e : (∫ y in Y..(2 * Y), Q u y) = ∫ y in Y..(2 * Y), g (y / Y) * Q u y := by
        refine intervalIntegral.integral_congr fun y hy => ?_
        rw [uIcc_of_le (by linarith)] at hy
        have h1 : y / Y ∈ Icc (1 : ℝ) 2 := by
          constructor
          · rw [le_div_iff₀ hY0]
            linarith [hy.1]
          · rw [div_le_iff₀ hY0]
            exact hy.2
        simp only [hgone _ h1, one_mul]
      rw [e]
      refine le_trans ?_ (hW u hu Y hY)
      refine intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
        (Filter.Eventually.of_forall fun y => mul_nonneg (hg0 _) (hQ0 _ _))
        ((hgY.mul (hQu u)).intervalIntegrable _ _)
    have h1 := hpiece X le_rfl
    have h2 := hpiece (3 * X / 2) (by linarith)
    have e2 : 2 * (3 * X / 2) = 3 * X := by ring
    rw [e2] at h2
    have h3 : (∫ y in (2 * X)..(3 * X), Q u y) ≤ ∫ y in (3 * X / 2)..(3 * X), Q u y :=
      intervalIntegral.integral_mono_interval (by linarith) (by linarith) le_rfl
        (Filter.Eventually.of_forall fun y => hQ0 _ _) (hii _ _)
    have h4 := intervalIntegral.integral_add_adjacent_intervals (hii X (2 * X))
      (hii (2 * X) (3 * X))
    have h5 : (3 * X / 2) ^ 5 ≤ 8 * X ^ 5 := by
      have e : (3 * X / 2) ^ 5 = (243 / 32) * X ^ 5 := by ring
      have : 0 ≤ X ^ 5 := by positivity
      linarith
    have h6 : 900 * Real.pi * Cg * (3 * X / 2) ^ 5 * I ≤ 900 * Real.pi * Cg * (8 * X ^ 5) * I :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 (by positivity)) hI0
    have e3 : 900 * Real.pi * Cg * X ^ 5 * I + 900 * Real.pi * Cg * (8 * X ^ 5) * I
        = 8100 * Real.pi * Cg * X ^ 5 * I := by ring
    linarith
  -- the pointwise bound
  set c1 : ℝ := 1 / (4 * Real.pi ^ 2 * h ^ 3 * X) with hc1
  have hc10 : 0 ≤ c1 := by
    have := Real.pi_pos
    positivity
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ → ℝ, R = fun (x : ℝ) => ∫ u in (0 : ℝ)..U, (Q u x + Q u (x + h)) := ⟨_, rfl⟩
  have hQ2 : Continuous (Function.uncurry fun x u => Q u x + Q u (x + h)) :=
    (hQ.comp continuous_swap).add
      (hQ.comp (continuous_snd.prod_mk (continuous_fst.add continuous_const)))
  have hR : Continuous R := by
    have h4 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) hQ2 0 U
    rw [hRdef]
    exact h4
  have hpt : ∀ x ∈ Icc X (2 * X), ‖perronIntegral a X h T x‖ ^ 2 ≤ c1 * R x := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hX0 hx.1
    have hxh : 0 < x + h := by linarith
    have hle1 : h / x ≤ 3 * h / x := by
      rw [div_le_div_iff_of_pos_right hx0]
      linarith
    have hle2 : (0 : ℝ) ≤ 2 * h / (x + h) := div_nonneg (by linarith) hxh.le
    have hxU : 3 * h / x ≤ U := by
      rw [hUdef]
      exact div_le_div_of_nonneg_left (by linarith) hX0 hx.1
    have hxU2 : 2 * h / (x + h) ≤ U := by
      rw [hUdef]
      have h1 : 2 * h / (x + h) ≤ 2 * h / X :=
        div_le_div_of_nonneg_left (by linarith) hX0 (by linarith [hx.1])
      have h2 : 2 * h / X ≤ 3 * h / X := div_le_div_of_nonneg_right (by linarith) hX0.le
      exact h1.trans h2
    set P1 := ∫ u in (h / x)..(3 * h / x), G u x with hP1
    set P2 := ∫ u in (0 : ℝ)..(2 * h / (x + h)), G u (x + h) with hP2
    have hswap : ∀ (c d y : ℝ), c ≤ d →
        (∫ t in (-T)..T, A t * (E t y * ∫ u in c..d, Fker u t)) = ∫ u in c..d, G u y := by
      intro c d y hcd
      have h1 : Continuous (Function.uncurry fun u t => B u t * E t y) :=
        (hB2 continuous_fst continuous_snd).mul (hE2 continuous_snd continuous_const)
      simp only [hGdef]
      rw [swap_interval h1 hcd hTT]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [hBdef]
      rw [← mul_assoc, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ => ?_
      ring
    have hkey : perronIntegral a X h T x
        = (1 / (2 * (Real.pi : ℂ))) * (1 / (2 * (h : ℂ) ^ 2))
            * (((x ^ 2 : ℝ) : ℂ) * P1 - (((x + h) ^ 2 : ℝ) : ℂ) * P2) := by
      have hsp : ∀ (y : ℝ), X / 4 ≤ y → 0 < y → ∀ t : ℝ,
          (y : ℂ) ^ (1 + (t : ℂ) * Complex.I) * (y : ℂ) = ((y ^ 2 : ℝ) : ℂ) * E t y := by
        intro y hy hy0 t
        simp only [hEdef]
        rw [hLlog y hy, Complex.cpow_add _ _ (by exact_mod_cast hy0.ne'), Complex.cpow_one,
          ofReal_cpow_eq_exp hy0]
        push_cast
        ring
      have hyx : X / 4 ≤ x := by linarith [hx.1]
      have hyxh : X / 4 ≤ x + h := by linarith [hx.1]
      have hint : ∀ t : ℝ,
          APoly a X t * ((((x + h : ℝ) : ℂ) ^ (1 + (t : ℂ) * Complex.I)
              - (x : ℂ) ^ (1 + (t : ℂ) * Complex.I)) / ((h : ℂ) * (1 + (t : ℂ) * Complex.I)))
            = (1 / (2 * (h : ℂ) ^ 2))
              * (((x ^ 2 : ℝ) : ℂ) * (A t * (E t x * ∫ u in (h / x)..(3 * h / x), Fker u t))
                - (((x + h) ^ 2 : ℝ) : ℂ)
                  * (A t * (E t (x + h) * ∫ u in (0 : ℝ)..(2 * h / (x + h)), Fker u t))) := by
        intro t
        rw [average_identity hx0 hh0 t, hsp x hyx hx0 t, hsp (x + h) hyxh hxh t]
        simp only [hAdef]
        ring
      have hcont : ∀ (c d y : ℝ), Continuous fun t => A t * (E t y * ∫ u in c..d, Fker u t) := by
        intro c d y
        have h1 : Continuous fun t => ∫ u in c..d, Fker u t :=
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (f := fun t u => Fker u t) (continuous_Fker.comp continuous_swap) _ _
        exact hA.mul ((hE2 continuous_id continuous_const).mul h1)
      unfold perronIntegral
      rw [intervalIntegral.integral_congr (fun t _ => hint t),
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub
          ((continuous_const.mul (hcont _ _ _)).intervalIntegrable _ _)
          ((continuous_const.mul (hcont _ _ _)).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        hswap _ _ _ hle1, hswap _ _ _ hle2, ← mul_assoc]
    have hGu : ∀ y, Continuous fun u => G u y := fun y => hG2 continuous_id continuous_const
    have hcs : ∀ (c d y : ℝ), 0 ≤ c → c ≤ d → d ≤ U → d - c ≤ 2 * h / X →
        ‖∫ u in c..d, G u y‖ ^ 2 ≤ (2 * h / X) * ∫ u in (0 : ℝ)..U, ‖G u y‖ ^ 2 := by
      intro c d y hc hcd hdU hlen
      have h1 : ‖∫ u in c..d, G u y‖ ≤ ∫ u in c..d, ‖G u y‖ :=
        intervalIntegral.norm_integral_le_integral_norm hcd
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h3 := sq_integral_le (hGu y).norm hcd
      have h4 : (∫ u in c..d, ‖G u y‖ ^ 2) ≤ ∫ u in (0 : ℝ)..U, ‖G u y‖ ^ 2 :=
        intervalIntegral.integral_mono_interval hc hcd hdU
          (Filter.Eventually.of_forall fun u => sq_nonneg _)
          (((hGu y).norm.pow 2).intervalIntegrable _ _)
      have h5 : 0 ≤ ∫ u in c..d, ‖G u y‖ ^ 2 :=
        intervalIntegral.integral_nonneg hcd fun _ _ => sq_nonneg _
      exact h2.trans (h3.trans (mul_le_mul hlen h4 h5 (by positivity)))
    have hb1 : ‖P1‖ ^ 2 ≤ (2 * h / X) * ∫ u in (0 : ℝ)..U, ‖G u x‖ ^ 2 := by
      refine hcs _ _ _ (div_pos hh0 hx0).le hle1 hxU ?_
      have e : 3 * h / x - h / x = 2 * h / x := by ring
      rw [e]
      exact div_le_div_of_nonneg_left (by linarith) hX0 hx.1
    have hb2 : ‖P2‖ ^ 2 ≤ (2 * h / X) * ∫ u in (0 : ℝ)..U, ‖G u (x + h)‖ ^ 2 := by
      refine hcs _ _ _ le_rfl hle2 hxU2 ?_
      rw [sub_zero]
      exact div_le_div_of_nonneg_left (by linarith) hX0 (by linarith [hx.1])
    have hRe : R x = x ^ 4 * (∫ u in (0 : ℝ)..U, ‖G u x‖ ^ 2)
        + (x + h) ^ 4 * ∫ u in (0 : ℝ)..U, ‖G u (x + h)‖ ^ 2 := by
      simp only [hRdef, hQdef]
      rw [intervalIntegral.integral_add
        ((continuous_const.mul ((hGu x).norm.pow 2)).intervalIntegrable _ _)
        ((continuous_const.mul ((hGu (x + h)).norm.pow 2)).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hconst : ‖(1 / (2 * (Real.pi : ℂ))) * (1 / (2 * (h : ℂ) ^ 2))‖
        = 1 / (4 * Real.pi * h ^ 2) := by
      have e : (1 / (2 * (Real.pi : ℂ))) * (1 / (2 * (h : ℂ) ^ 2))
          = ((1 / (4 * Real.pi * h ^ 2) : ℝ) : ℂ) := by
        push_cast
        ring
      rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
      have := Real.pi_pos
      positivity
    set d := ‖((x ^ 2 : ℝ) : ℂ) * P1 - (((x + h) ^ 2 : ℝ) : ℂ) * P2‖ with hd
    have hd1 : d ≤ x ^ 2 * ‖P1‖ + (x + h) ^ 2 * ‖P2‖ := by
      refine (norm_sub_le _ _).trans (le_of_eq ?_)
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x), abs_of_nonneg (sq_nonneg (x + h))]
    have hd2 : d ^ 2 ≤ 2 * (2 * h / X) * R x := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hd1 2
      have h2 : (x ^ 2 * ‖P1‖ + (x + h) ^ 2 * ‖P2‖) ^ 2
          ≤ 2 * (x ^ 4 * ‖P1‖ ^ 2 + (x + h) ^ 4 * ‖P2‖ ^ 2) := by
        have := two_mul_le_add_sq (x ^ 2 * ‖P1‖) ((x + h) ^ 2 * ‖P2‖)
        nlinarith
      have h3 : x ^ 4 * ‖P1‖ ^ 2
          ≤ x ^ 4 * ((2 * h / X) * ∫ u in (0 : ℝ)..U, ‖G u x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hb1 (by positivity)
      have h4 : (x + h) ^ 4 * ‖P2‖ ^ 2
          ≤ (x + h) ^ 4 * ((2 * h / X) * ∫ u in (0 : ℝ)..U, ‖G u (x + h)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hb2 (by positivity)
      have e : 2 * (2 * h / X) * R x
          = 2 * (x ^ 4 * ((2 * h / X) * ∫ u in (0 : ℝ)..U, ‖G u x‖ ^ 2)
            + (x + h) ^ 4 * ((2 * h / X) * ∫ u in (0 : ℝ)..U, ‖G u (x + h)‖ ^ 2)) := by
        rw [hRe]
        ring
      linarith
    rw [hkey, norm_mul, hconst, mul_pow, ← hd]
    have h5 := mul_le_mul_of_nonneg_left hd2 (sq_nonneg (1 / (4 * Real.pi * h ^ 2)))
    refine h5.trans (le_of_eq ?_)
    rw [hc1]
    have := Real.pi_pos.ne'
    field_simp
    ring
  -- integration in `x`
  have hXX : X ≤ 2 * X := by linarith
  have hsline : ∀ (y : ℝ), X / 4 ≤ y → 0 < y → ∀ t : ℝ,
      (y : ℂ) ^ (1 + (t : ℂ) * Complex.I) = (y : ℂ) * E t y := by
    intro y hy hy0 t
    simp only [hEdef]
    rw [hLlog y hy, Complex.cpow_add _ _ (by exact_mod_cast hy0.ne'), Complex.cpow_one,
      ofReal_cpow_eq_exp hy0]
  obtain ⟨P', hP'def⟩ : ∃ P' : ℝ → ℂ, P' = fun (x : ℝ) => (1 / (2 * (Real.pi : ℂ))) *
    ∫ t in (-T)..T, A t * ((((x + h : ℝ) : ℂ) * E t (x + h) - (x : ℂ) * E t x)
      / ((h : ℂ) * (1 + (t : ℂ) * Complex.I))) := ⟨_, rfl⟩
  have hP' : Continuous P' := by
    rw [hP'def]
    have h1 : Continuous (Function.uncurry fun (x t : ℝ) =>
        A t * ((((x + h : ℝ) : ℂ) * E t (x + h) - (x : ℂ) * E t x)
          / ((h : ℂ) * (1 + (t : ℂ) * Complex.I)))) := by
      refine (hA.comp continuous_snd).mul (Continuous.div (Continuous.sub ?_ ?_) ?_ fun p => ?_)
      · exact (Complex.continuous_ofReal.comp (continuous_fst.add continuous_const)).mul
          (hE2 continuous_snd (continuous_fst.add continuous_const))
      · exact (Complex.continuous_ofReal.comp continuous_fst).mul
          (hE2 continuous_snd continuous_fst)
      · exact continuous_const.mul (continuous_const.add
          ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
      · exact mul_ne_zero (by exact_mod_cast hh0.ne') (sline_ne_zero _)
    exact continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h1 _ _)
  have hPP : ∀ x ∈ Icc X (2 * X), perronIntegral a X h T x = P' x := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hX0 hx.1
    have hxh : 0 < x + h := by linarith
    have hyx : X / 4 ≤ x := by linarith [hx.1]
    have hyxh : X / 4 ≤ x + h := by linarith [hx.1]
    unfold perronIntegral
    simp only [hP'def, hAdef]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    try dsimp only
    rw [hsline x hyx hx0 t, hsline (x + h) hyxh hxh t]
  have hQx : ∀ u ∈ Icc (0 : ℝ) U,
      ∫ x in X..(2 * X), (Q u x + Q u (x + h)) ≤ 16200 * Real.pi * Cg * X ^ 5 * I := by
    intro u hu
    have hii : ∀ c d : ℝ, IntervalIntegrable (fun y => Q u y) volume c d :=
      fun c d => (hQu u).intervalIntegrable c d
    have h1 : (∫ x in X..(2 * X), Q u x) ≤ ∫ y in X..(3 * X), Q u y :=
      intervalIntegral.integral_mono_interval le_rfl hXX (by linarith)
        (Filter.Eventually.of_forall fun y => hQ0 _ _) (hii _ _)
    have h2 : (∫ x in X..(2 * X), Q u (x + h)) ≤ ∫ y in X..(3 * X), Q u y := by
      rw [intervalIntegral.integral_comp_add_right (fun y => Q u y) h]
      exact intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
        (Filter.Eventually.of_forall fun y => hQ0 _ _) (hii _ _)
    have hii2 : IntervalIntegrable (fun x => Q u (x + h)) volume X (2 * X) := by
      have hc : Continuous fun x => Q u (x + h) :=
        hQ.comp (continuous_const.prod_mk (continuous_id.add continuous_const))
      exact hc.intervalIntegrable _ _
    rw [intervalIntegral.integral_add (hii _ _) hii2]
    have h3 := hQint u hu
    have e : 16200 * Real.pi * Cg * X ^ 5 * I = 2 * (8100 * Real.pi * Cg * X ^ 5 * I) := by ring
    linarith
  have hRint : (∫ x in X..(2 * X), R x) ≤ U * (16200 * Real.pi * Cg * X ^ 5 * I) := by
    simp only [hRdef]
    rw [swap_interval hQ2 hXX hU0]
    have h1 : Continuous fun u => ∫ x in X..(2 * X), (Q u x + Q u (x + h)) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun u x => Q u x + Q u (x + h)) (hQ2.comp continuous_swap) _ _
    have h2 := intervalIntegral.integral_mono_on (μ := volume) hU0 (h1.intervalIntegrable _ _)
      (intervalIntegrable_const (c := 16200 * Real.pi * Cg * X ^ 5 * I)) hQx
    rwa [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h2
  have hmain : (∫ x in X..(2 * X), ‖perronIntegral a X h T x‖ ^ 2)
      ≤ c1 * (U * (16200 * Real.pi * Cg * X ^ 5 * I)) := by
    have e : (∫ x in X..(2 * X), ‖perronIntegral a X h T x‖ ^ 2)
        = ∫ x in X..(2 * X), ‖P' x‖ ^ 2 := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le hXX] at hx
      simp only [hPP x hx]
    rw [e]
    have h1 : (∫ x in X..(2 * X), ‖P' x‖ ^ 2) ≤ ∫ x in X..(2 * X), c1 * R x := by
      refine intervalIntegral.integral_mono_on hXX ((hP'.norm.pow 2).intervalIntegrable _ _)
        ((continuous_const.mul hR).intervalIntegrable _ _) fun x hx => ?_
      rw [← hPP x hx]
      exact hpt x hx
    rw [intervalIntegral.integral_const_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hRint hc10)
  have hfinal : (1 / X) * (c1 * (U * (16200 * Real.pi * Cg * X ^ 5 * I)))
      = (12150 / Real.pi) * Cg * (X ^ 2 / h ^ 2 * I) := by
    rw [hc1, hUdef]
    have := Real.pi_pos.ne'
    field_simp
    ring
  have h12150 : 12150 / Real.pi ≤ 5000 := by
    rw [div_le_iff₀ Real.pi_pos]
    have := Real.pi_gt_three
    linarith
  calc (1 / X) * (∫ x in X..(2 * X), ‖perronIntegral a X h T x‖ ^ 2)
      ≤ (1 / X) * (c1 * (U * (16200 * Real.pi * Cg * X ^ 5 * I))) :=
        mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = (12150 / Real.pi) * Cg * (X ^ 2 / h ^ 2 * I) := hfinal
    _ ≤ 5000 * Cg * (X ^ 2 / h ^ 2 * I) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h12150 hCg.le)
          (mul_nonneg (by positivity) hI0)

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.ParsevalAux
