import ErdosDiscrepancy.Specs.VKReduction

set_option maxHeartbeats 2000000

noncomputable section

open scoped BigOperators
open Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-! ## Taylor polynomial for `log (1 + x)` -/

private def LogPoly (k : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j - 1) * x ^ j / (j : ℝ)

private lemma sum_Icc_one_eq_sum_range (k : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc 1 k, f j = ∑ i ∈ Finset.range k, f (i + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), Finset.sum_range_succ, ih]

private lemma LogPoly_eq_fin (k : ℕ) (x : ℝ) :
    LogPoly k x =
      ∑ j : Fin k, (-1 : ℝ) ^ (j.val) * x ^ (j.val + 1) / ((j.val + 1 : ℕ) : ℝ) := by
  unfold LogPoly
  rw [sum_Icc_one_eq_sum_range]
  have hsimp : (∑ i ∈ Finset.range k,
        (-1 : ℝ) ^ (i + 1 - 1) * x ^ (i + 1) / ((i + 1 : ℕ) : ℝ))
      = ∑ i ∈ Finset.range k, (-1 : ℝ) ^ i * x ^ (i + 1) / ((i + 1 : ℕ) : ℝ) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Nat.add_sub_cancel]
  rw [hsimp]
  rw [← Fin.sum_univ_eq_sum_range
    (fun i : ℕ => (-1 : ℝ) ^ i * x ^ (i + 1) / ((i + 1 : ℕ) : ℝ)) k]

private lemma geom_alt (k : ℕ) (x : ℝ) :
    (∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j - 1) * x ^ (j - 1)) * (1 + x)
      = 1 - (-x) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
      rw [add_mul, ih]
      have hk : (-1 : ℝ) ^ (k + 1 - 1) * x ^ (k + 1 - 1) = (-x) ^ k := by
        rw [show k + 1 - 1 = k by omega]
        rw [← neg_pow]
      rw [hk]
      have h2 : (-x) ^ (k + 1) = (-x) ^ k * (-x) := pow_succ _ _
      rw [h2]
      ring

private lemma hasDerivAt_LogPoly (k : ℕ) (x : ℝ) :
    HasDerivAt (LogPoly k) (∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j - 1) * x ^ (j - 1)) x := by
  have h : ∀ j ∈ Finset.Icc 1 k,
      HasDerivAt (fun s : ℝ => (-1 : ℝ) ^ (j - 1) * s ^ j / (j : ℝ))
        (((-1 : ℝ) ^ (j - 1)) * x ^ (j - 1)) x := by
    intro j hj
    have hpow : HasDerivAt (fun s : ℝ => s ^ j) ((j : ℝ) * x ^ (j - 1)) x :=
      hasDerivAt_pow j x
    have h2 : HasDerivAt (fun s : ℝ => (-1 : ℝ) ^ (j - 1) * s ^ j / (j : ℝ))
        (((-1 : ℝ) ^ (j - 1)) * ((j : ℝ) * x ^ (j - 1)) / (j : ℝ)) x :=
      (hpow.const_mul ((-1 : ℝ) ^ (j - 1))).div_const (j : ℝ)
    convert h2 using 1
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjne : (j : ℝ) ≠ 0 := by
      exact_mod_cast (show j ≠ 0 by omega)
    field_simp
    ring
  have hsum := HasDerivAt.sum h
  simpa [LogPoly] using hsum

private lemma hasDerivAt_log_sub (k : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    HasDerivAt (fun s : ℝ => Real.log (1 + s) - LogPoly k s)
      (((-1 : ℝ) ^ k * x ^ k) / (1 + x)) x := by
  have h1x : (1 : ℝ) + x ≠ 0 := by linarith
  have hlog : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + x)) x := by
    have hlin : HasDerivAt (fun s : ℝ => 1 + s) 1 x := by
      simpa using (hasDerivAt_const (x := x) (c := (1 : ℝ))).add (hasDerivAt_id x)
    have := hlin.log h1x
    simpa using this
  have hsub := hlog.sub (hasDerivAt_LogPoly k x)
  convert hsub using 1
  have hg := geom_alt k x
  have hsum : (∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j - 1) * x ^ (j - 1))
      = (1 - (-x) ^ k) / (1 + x) := by
    rw [eq_div_iff h1x]
    linarith
  rw [hsum, show (-x) ^ k = (-1) ^ k * x ^ k by rw [neg_pow]]
  field_simp [h1x]

private lemma log_taylor_bound (k : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    |Real.log (1 + x) - LogPoly k x| ≤ x ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
  have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hderiv_A : ∀ s : ℝ,
      HasDerivAt (fun t : ℝ => t ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) (s ^ k) s := by
    intro s
    have h := (hasDerivAt_pow (k + 1) s).div_const (((k + 1 : ℕ) : ℝ))
    convert h using 1
    rw [Nat.add_sub_cancel]
    field_simp
  have hderiv_F : ∀ s : ℝ, 0 ≤ s →
      HasDerivAt (fun t : ℝ => Real.log (1 + t) - LogPoly k t)
        (((-1 : ℝ) ^ k * s ^ k) / (1 + s)) s := by
    intro s hs
    exact hasDerivAt_log_sub k s hs
  have hcont_poly : Continuous (fun s : ℝ => LogPoly k s) := by
    unfold LogPoly
    apply continuous_finset_sum
    intro j hj
    fun_prop
  have hcont_F : ContinuousOn (fun s : ℝ => Real.log (1 + s) - LogPoly k s) (Set.Ici 0) := by
    apply ContinuousOn.sub
    · apply ContinuousOn.log (by fun_prop) ?_
      intro s hs
      have hs' : (0 : ℝ) ≤ s := Set.mem_Ici.mp hs
      linarith
    · exact hcont_poly.continuousOn
  have hdiff_F : DifferentiableOn ℝ (fun s : ℝ => Real.log (1 + s) - LogPoly k s)
      (interior (Set.Ici 0)) := by
    intro s hs
    rw [interior_Ici] at hs
    exact (hderiv_F s (le_of_lt hs)).differentiableAt.differentiableWithinAt
  have hdiff_minus : DifferentiableOn ℝ
      (fun s : ℝ => s ^ (k + 1) / ((k + 1 : ℕ) : ℝ) - (Real.log (1 + s) - LogPoly k s))
      (interior (Set.Ici 0)) := by
    intro s hs
    rw [interior_Ici] at hs
    exact ((hderiv_A s).sub (hderiv_F s (le_of_lt hs))).differentiableAt.differentiableWithinAt
  have hdiff_plus : DifferentiableOn ℝ
      (fun s : ℝ => s ^ (k + 1) / ((k + 1 : ℕ) : ℝ) + (Real.log (1 + s) - LogPoly k s))
      (interior (Set.Ici 0)) := by
    intro s hs
    rw [interior_Ici] at hs
    exact ((hderiv_A s).add (hderiv_F s (le_of_lt hs))).differentiableAt.differentiableWithinAt
  have hcont_minus : ContinuousOn
      (fun s : ℝ => s ^ (k + 1) / ((k + 1 : ℕ) : ℝ) - (Real.log (1 + s) - LogPoly k s))
      (Set.Ici 0) := by
    apply ContinuousOn.sub
    · fun_prop
    · exact hcont_F
  have hcont_plus : ContinuousOn
      (fun s : ℝ => s ^ (k + 1) / ((k + 1 : ℕ) : ℝ) + (Real.log (1 + s) - LogPoly k s))
      (Set.Ici 0) := by
    apply ContinuousOn.add
    · fun_prop
    · exact hcont_F
  have hnonneg_minus : ∀ s ∈ interior (Set.Ici 0),
      0 ≤ deriv (fun s : ℝ => s ^ (k + 1) / ((k + 1 : ℕ) : ℝ) -
        (Real.log (1 + s) - LogPoly k s)) s := by
    intro s hs
    rw [interior_Ici] at hs
    have hs0 : 0 ≤ s := le_of_lt hs
    have hd := (hderiv_A s).sub (hderiv_F s hs0)
    rw [hd.deriv]
    have hspos : 0 < 1 + s := by linarith
    have hfrac : |((-1 : ℝ) ^ k) / (1 + s)| ≤ 1 := by
      rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos hspos]
      rw [div_le_one hspos]
      linarith
    have hfrac2 : ((-1 : ℝ) ^ k) / (1 + s) ≤ 1 := (abs_le.mp hfrac).2
    have hfrac3 : -1 ≤ ((-1 : ℝ) ^ k) / (1 + s) := (abs_le.mp hfrac).1
    have hsk : 0 ≤ s ^ k := pow_nonneg hs0 k
    have : s ^ k - (-1 : ℝ) ^ k * s ^ k / (1 + s)
        = s ^ k * (1 - (-1 : ℝ) ^ k / (1 + s)) := by
      field_simp [ne_of_gt hspos]
      ring
    rw [this]
    apply mul_nonneg hsk
    linarith
  have hnonneg_plus : ∀ s ∈ interior (Set.Ici 0),
      0 ≤ deriv (fun s : ℝ => s ^ (k + 1) / ((k + 1 : ℕ) : ℝ) +
        (Real.log (1 + s) - LogPoly k s)) s := by
    intro s hs
    rw [interior_Ici] at hs
    have hs0 : 0 ≤ s := le_of_lt hs
    have hd := (hderiv_A s).add (hderiv_F s hs0)
    rw [hd.deriv]
    have hspos : 0 < 1 + s := by linarith
    have hfrac : |((-1 : ℝ) ^ k) / (1 + s)| ≤ 1 := by
      rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos hspos]
      rw [div_le_one hspos]
      linarith
    have hfrac2 : ((-1 : ℝ) ^ k) / (1 + s) ≤ 1 := (abs_le.mp hfrac).2
    have hfrac3 : -1 ≤ ((-1 : ℝ) ^ k) / (1 + s) := (abs_le.mp hfrac).1
    have hsk : 0 ≤ s ^ k := pow_nonneg hs0 k
    have : s ^ k + (-1 : ℝ) ^ k * s ^ k / (1 + s)
        = s ^ k * (1 + (-1 : ℝ) ^ k / (1 + s)) := by
      field_simp [ne_of_gt hspos]
      ring
    rw [this]
    apply mul_nonneg hsk
    linarith
  have hmono_minus := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
    hcont_minus hdiff_minus hnonneg_minus
  have hmono_plus := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
    hcont_plus hdiff_plus hnonneg_plus
  have h0mem : (0 : ℝ) ∈ Set.Ici 0 := Set.mem_Ici.mpr (le_refl 0)
  have hxmem : x ∈ Set.Ici 0 := Set.mem_Ici.mpr hx
  have h1 := hmono_minus h0mem hxmem hx
  have h2 := hmono_plus h0mem hxmem hx
  have hF0 : Real.log (1 + (0:ℝ)) - LogPoly k 0 = 0 := by
    have hpoly0 : LogPoly k 0 = 0 := by
      unfold LogPoly
      apply Finset.sum_eq_zero
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      rw [zero_pow (by omega : j ≠ 0)]
      ring
    rw [hpoly0]
    simp
  have h0pow : (0:ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) = 0 := by
    rw [zero_pow (by omega : k + 1 ≠ 0)]
    simp
  have h1' : 0 ≤ x ^ (k + 1) / ((k + 1 : ℕ) : ℝ) - (Real.log (1 + x) - LogPoly k x) := by
    have h1a : (0:ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) - (Real.log (1 + 0) - LogPoly k 0) ≤
        x ^ (k + 1) / ((k + 1 : ℕ) : ℝ) - (Real.log (1 + x) - LogPoly k x) := h1
    rw [h0pow, hF0] at h1a
    simpa using h1a
  have h2' : 0 ≤ x ^ (k + 1) / ((k + 1 : ℕ) : ℝ) + (Real.log (1 + x) - LogPoly k x) := by
    have h2a : (0:ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) + (Real.log (1 + 0) - LogPoly k 0) ≤
        x ^ (k + 1) / ((k + 1 : ℕ) : ℝ) + (Real.log (1 + x) - LogPoly k x) := h2
    rw [h0pow, hF0] at h2a
    simpa using h2a
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ## Elementary complex exponential bounds -/

private lemma neg_self_le_sin (x : ℝ) (hx : 0 ≤ x) : -x ≤ Real.sin x := by
  have hdiff : Differentiable ℝ (fun s : ℝ => s + Real.sin s) := by fun_prop
  have hnonneg : ∀ s : ℝ, 0 ≤ deriv (fun s : ℝ => s + Real.sin s) s := by
    intro s
    have hd : HasDerivAt (fun s : ℝ => s + Real.sin s) (1 + Real.cos s) s := by
      simpa using (hasDerivAt_id s).add (Real.hasDerivAt_sin s)
    rw [hd.deriv]
    have := Real.neg_one_le_cos s
    linarith
  have hmono := monotone_of_deriv_nonneg hdiff hnonneg
  have h := hmono hx
  simp at h
  linarith

private lemma abs_sin_le_abs (t : ℝ) : |Real.sin t| ≤ |t| := by
  have key : ∀ x : ℝ, 0 ≤ x → |Real.sin x| ≤ x := by
    intro x hx
    exact abs_le.mpr ⟨neg_self_le_sin x hx, Real.sin_le hx⟩
  rcases le_total 0 t with ht | ht
  · simpa [abs_of_nonneg ht] using key t ht
  · have h := key (-t) (by linarith : 0 ≤ -t)
    simpa [abs_neg, Real.sin_neg, abs_of_nonpos ht] using h

private lemma norm_exp_I_mul_sub_one_le (y : ℝ) :
    ‖Complex.exp ((y : ℂ) * Complex.I) - 1‖ ≤ |y| := by
  have hcosy : Real.cos y = 1 - 2 * Real.sin (y / 2) ^ 2 := by
    have h := Real.cos_two_mul (y / 2)
    have hy : 2 * (y / 2) = y := by ring
    rw [hy] at h
    have hs := Real.sin_sq (y / 2)
    linarith
  have hrepr : Complex.exp ((y : ℂ) * Complex.I) - 1 =
      ((Real.cos y - 1 : ℝ) : ℂ) + ((Real.sin y : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  have hns : Complex.normSq (Complex.exp ((y : ℂ) * Complex.I) - 1)
      = 4 * Real.sin (y / 2) ^ 2 := by
    rw [hrepr, Complex.normSq_apply]
    have hre : (↑(Real.cos y - 1) + ↑(Real.sin y) * Complex.I : ℂ).re = Real.cos y - 1 := by
      rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    have him : (↑(Real.cos y - 1) + ↑(Real.sin y) * Complex.I : ℂ).im = Real.sin y := by
      rw [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    rw [hre, him, hcosy]
    have hsin : Real.sin y = 2 * Real.sin (y / 2) * Real.cos (y / 2) := by
      have h := Real.sin_two_mul (y / 2)
      have hy : 2 * (y / 2) = y := by ring
      rwa [hy] at h
    rw [hsin]
    have hs := Real.sin_sq (y / 2)
    nlinarith [hs]
  have hsq : ‖Complex.exp ((y : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |y| ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, hns]
    have hs := abs_sin_le_abs (y / 2)
    have hsqsin : Real.sin (y / 2) ^ 2 ≤ (|y| / 2) ^ 2 := by
      have h1 : |Real.sin (y / 2)| ^ 2 ≤ |y / 2| ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hs 2
      rw [sq_abs, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)] at h1
      exact h1
    nlinarith [sq_nonneg |Real.sin (y / 2)|, abs_nonneg y]
  nlinarith [norm_nonneg (Complex.exp ((y : ℂ) * Complex.I) - 1), abs_nonneg y]

private lemma norm_exp_I_mul_sub_exp_I_mul_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |a - b| := by
  have h : Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)
      = Complex.exp ((b : ℂ) * Complex.I) *
          (Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact norm_exp_I_mul_sub_one_le (a - b)

private lemma pos_cpow_eq_exp {x : ℝ} (hx : 0 < x) (w : ℂ) :
    ((x : ℂ) ^ w) = Complex.exp ((Real.log x : ℂ) * w) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast ne_of_gt hx)]
  rw [← Complex.ofReal_log (le_of_lt hx)]

private lemma norm_pos_pow_neg_mul_I {x t : ℝ} (hx : 0 < x) :
    ‖(x : ℂ) ^ (-(t : ℂ) * Complex.I)‖ = 1 := by
  rw [pos_cpow_eq_exp hx]
  have h : (Real.log x : ℂ) * (-(t : ℂ) * Complex.I)
      = ((-(t * Real.log x) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma cpow_add_eq_mul {z q : ℝ} (hz : 0 < z) (hq : 0 ≤ q) (w : ℂ) :
    (((z + q : ℝ) : ℂ) ^ w) = ((z : ℂ) ^ w) * (((1 + q / z : ℝ) : ℂ) ^ w) := by
  have h1 : (0:ℝ) < 1 + q / z := by positivity
  have hzq : (0:ℝ) < z + q := by linarith
  rw [pos_cpow_eq_exp hzq, pos_cpow_eq_exp hz, pos_cpow_eq_exp h1]
  have harg : z + q = z * (1 + q / z) := by
    rw [mul_add, mul_one, mul_div_cancel₀ _ (ne_of_gt hz)]
  rw [harg, Real.log_mul (ne_of_gt hz) (ne_of_gt h1)]
  push_cast
  rw [add_mul, Complex.exp_add]

/-! ## Finite-sum and interval shift lemmas -/

private lemma norm_sum_sub_sum_le_card_sdiff (s t : Finset ℕ) (f : ℕ → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖∑ x ∈ s, f x - ∑ x ∈ t, f x‖ ≤ ((s \ t).card + (t \ s).card : ℝ) := by
  classical
  have hsplit : ∑ x ∈ s, f x - ∑ x ∈ t, f x
      = ∑ x ∈ s \ t, f x - ∑ x ∈ t \ s, f x := by
    have h1 := Finset.sum_inter_add_sum_diff s t f
    have h2 := Finset.sum_inter_add_sum_diff t s f
    rw [Finset.inter_comm] at h2
    rw [← h1, ← h2]
    ring
  rw [hsplit]
  calc ‖∑ x ∈ s \ t, f x - ∑ x ∈ t \ s, f x‖
      ≤ ‖∑ x ∈ s \ t, f x‖ + ‖∑ x ∈ t \ s, f x‖ := norm_sub_le _ _
    _ ≤ ∑ x ∈ s \ t, ‖f x‖ + ∑ x ∈ t \ s, ‖f x‖ := by
        exact add_le_add (norm_sum_le _ _) (norm_sum_le _ _)
    _ ≤ ∑ x ∈ s \ t, (1:ℝ) + ∑ x ∈ t \ s, (1:ℝ) := by
        exact add_le_add (Finset.sum_le_sum fun x _ => hf x)
          (Finset.sum_le_sum fun x _ => hf x)
    _ = ((s \ t).card + (t \ s).card : ℝ) := by simp

private lemma ioc_shift_bound {N R q : ℕ} (hNR : N < R) (hq : 1 ≤ q) (f : ℕ → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖∑ m ∈ Finset.Ioc N R, f m - ∑ n ∈ Finset.Ioc N (R - 1), f (n + q)‖ ≤ 2 * q := by
  classical
  set t : Finset ℕ := (Finset.Ioc N (R - 1)).image (fun n => n + q) with ht
  have hsum_t : ∑ x ∈ t, f x = ∑ n ∈ Finset.Ioc N (R - 1), f (n + q) := by
    rw [ht, Finset.sum_image]
    intro x _ y _ hxy
    omega
  rw [← hsum_t]
  have hbound := norm_sum_sub_sum_le_card_sdiff (Finset.Ioc N R) t f hf
  have hsub1 : Finset.Ioc N R \ t ⊆ Finset.Ioc N (N + q) := by
    intro x hx
    rw [Finset.mem_sdiff] at hx
    obtain ⟨hxI, hxt⟩ := hx
    rw [Finset.mem_Ioc] at hxI ⊢
    refine ⟨hxI.1, ?_⟩
    by_contra hcon
    have hxgt : N + q < x := Nat.lt_of_not_ge hcon
    apply hxt
    rw [ht, Finset.mem_image]
    refine ⟨x - q, ?_, ?_⟩
    · rw [Finset.mem_Ioc]
      constructor <;> omega
    · omega
  have hsub2 : t \ Finset.Ioc N R ⊆ Finset.Ioc R (R + q - 1) := by
    intro x hx
    rw [Finset.mem_sdiff] at hx
    obtain ⟨hxt, hxI⟩ := hx
    rw [ht, Finset.mem_image] at hxt
    obtain ⟨n, hn, rfl⟩ := hxt
    rw [Finset.mem_Ioc] at hn
    rw [Finset.mem_Ioc]
    refine ⟨?_, ?_⟩
    · by_contra hcon
      have hle : n + q ≤ R := Nat.le_of_not_lt hcon
      apply hxI
      rw [Finset.mem_Ioc]
      exact ⟨by omega, hle⟩
    · omega
  have hc1 : (Finset.Ioc N R \ t).card ≤ q := by
    calc (Finset.Ioc N R \ t).card ≤ (Finset.Ioc N (N + q)).card := Finset.card_le_card hsub1
      _ = q := by rw [Nat.card_Ioc]; omega
  have hc2 : (t \ Finset.Ioc N R).card ≤ q := by
    calc (t \ Finset.Ioc N R).card ≤ (Finset.Ioc R (R + q - 1)).card := Finset.card_le_card hsub2
      _ = q - 1 := by rw [Nat.card_Ioc]; omega
      _ ≤ q := by omega
  have hcards : ((Finset.Ioc N R \ t).card + (t \ Finset.Ioc N R).card : ℝ) ≤ 2 * q := by
    have h1 : ((Finset.Ioc N R \ t).card : ℝ) ≤ q := by exact_mod_cast hc1
    have h2 : ((t \ Finset.Ioc N R).card : ℝ) ≤ q := by exact_mod_cast hc2
    linarith
  exact le_trans hbound hcards

/-! ## Phase exponent comparison -/

private lemma phase_exponent_real (k : ℕ) (t z : ℝ) (hz : z ≠ 0) (m : ℕ) :
    2 * Real.pi * (∑ j : Fin k, VKGamma t z (j.val + 1) * (m : ℝ) ^ (j.val + 1))
      = -(t * LogPoly k ((m : ℝ) / z)) := by
  rw [LogPoly_eq_fin]
  have hR : -(t * ∑ j : Fin k,
        (-1 : ℝ) ^ (j.val) * ((m : ℝ) / z) ^ (j.val + 1) / ((j.val + 1 : ℕ) : ℝ))
      = ∑ j : Fin k, -(t * ((-1 : ℝ) ^ (j.val) * ((m : ℝ) / z) ^ (j.val + 1)
          / ((j.val + 1 : ℕ) : ℝ))) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [hR, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold VKGamma
  have hj : ((j.val + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hzpow : z ^ (j.val + 1) ≠ 0 := pow_ne_zero _ hz
  have hsign : (-1 : ℝ) ^ (j.val + 1) = - (-1) ^ j.val := by
    rw [pow_succ]
    ring
  rw [hsign, div_pow]
  field_simp [hpi, hj, hzpow]
  ring

private lemma VKPhaseExp_eq (k : ℕ) (t z : ℝ) (hz : z ≠ 0) (m : ℕ) :
    VKPhaseExp k t z m =
      Complex.exp (((-(t * LogPoly k ((m : ℝ) / z))) : ℝ) * Complex.I) := by
  unfold VKPhaseExp VKe
  rw [phase_exponent_real k t z hz m]

private lemma cpow_sub_phaseExp_bound (k : ℕ) (t z : ℝ) (m : ℕ)
    (hz : 0 < z) (hm : 0 ≤ (m : ℝ)) (ht : 0 ≤ t) :
    ‖(((z + (m:ℝ)) : ℝ) : ℂ) ^ (-(t:ℂ) * Complex.I)
        - ((z:ℂ) ^ (-(t:ℂ) * Complex.I)) * VKPhaseExp k t z m‖
      ≤ t * (((m:ℝ)/z) ^ (k+1)) / ((k+1:ℕ):ℝ) := by
  have h1x : (0:ℝ) < 1 + (m:ℝ)/z := by positivity
  have hsplit : (((z + (m:ℝ)) : ℝ) : ℂ) ^ (-(t:ℂ) * Complex.I)
      = ((z:ℂ) ^ (-(t:ℂ) * Complex.I)) *
        (((1 + (m:ℝ)/z : ℝ) : ℂ) ^ (-(t:ℂ) * Complex.I)) :=
    cpow_add_eq_mul hz hm _
  rw [hsplit, ← mul_sub, norm_mul, norm_pos_pow_neg_mul_I hz, one_mul]
  rw [pos_cpow_eq_exp h1x, VKPhaseExp_eq k t z (ne_of_gt hz) m]
  have hx0 : 0 ≤ (m:ℝ)/z := by positivity
  have hcast1 : (Real.log (1 + (m:ℝ)/z) : ℂ) * (-(t:ℂ) * Complex.I)
      = ((-(t * Real.log (1 + (m:ℝ)/z)) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hcast1]
  have hdiff := norm_exp_I_mul_sub_exp_I_mul_le
    (-(t * Real.log (1 + (m:ℝ)/z))) (-(t * LogPoly k ((m:ℝ)/z)))
  have habs : |(-(t * Real.log (1 + (m:ℝ)/z))) - (-(t * LogPoly k ((m:ℝ)/z)))|
      = t * |Real.log (1 + (m:ℝ)/z) - LogPoly k ((m:ℝ)/z)| := by
    rw [show (-(t * Real.log (1 + (m:ℝ)/z))) - (-(t * LogPoly k ((m:ℝ)/z)))
        = -(t * (Real.log (1 + (m:ℝ)/z) - LogPoly k ((m:ℝ)/z))) by ring,
      abs_neg, abs_mul, abs_of_nonneg ht]
  rw [habs] at hdiff
  refine le_trans hdiff ?_
  have htb := log_taylor_bound k ((m:ℝ)/z) hx0
  calc t * |Real.log (1 + (m:ℝ)/z) - LogPoly k ((m:ℝ)/z)|
      ≤ t * (((m:ℝ)/z) ^ (k+1) / ((k+1:ℕ):ℝ)) :=
        mul_le_mul_of_nonneg_left htb ht
    _ = t * (((m:ℝ)/z) ^ (k+1)) / ((k+1:ℕ):ℝ) := by ring


/-! ## Main theorem: Ford (5.1)--(5.2), averaging and Taylor reduction -/

theorem vk_shift_taylor_reduction : VKShiftStatement := by
  intro N hN t ht k hk M1 M2 hM1 hM1N hM2 hM2N B hBne hB R hNR hR u hu0 hu1 Q hQ
  let M : ℕ := ⌊M1⌋₊
  let C : ℕ := B.card
  let w : ℂ := -(t : ℂ) * Complex.I
  let g : ℕ → ℂ := fun n => ((n : ℂ) + (u : ℂ)) ^ w
  let S : ℂ := ∑ n ∈ Finset.Ioc N R, g n
  let S1 : Finset ℕ := Finset.Ioc N (R - 1)
  let z : ℕ → ℝ := fun n => (n : ℝ) + u
  let A0 : ℂ := ∑ a ∈ Finset.Icc 1 M, ∑ b ∈ B, ∑ n ∈ S1, g (n + a * b)
  let A1 : ℂ := ∑ a ∈ Finset.Icc 1 M, ∑ b ∈ B, ∑ n ∈ S1,
    ((z n : ℝ) : ℂ) ^ w * VKPhaseExp k t (z n) (a * b)
  change ‖S‖ ≤ (N : ℝ) / ((M : ℝ) * (C : ℝ)) * Q
    + t * (M1 * M2) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * (N : ℝ) ^ k) + 2 * M1 * M2
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have hMge : 1 ≤ M := by
    dsimp [M]
    exact Nat.le_floor (by exact_mod_cast hM1 : ((1 : ℕ) : ℝ) ≤ M1)
  have hMposnat : 0 < M := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMposnat
  have hMleM1 : (M : ℝ) ≤ M1 := by
    dsimp [M]
    exact Nat.floor_le (by linarith)
  have hMleN : (M : ℝ) ≤ (N : ℝ) := le_trans hMleM1 hM1N
  have hCposnat : 0 < C := by
    dsimp [C]
    exact Finset.card_pos.mpr hBne
  have hCpos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hCposnat
  have hMneC : (M : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hMposnat)
  have hCneC : (C : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hCposnat)
  have hKne : ((M : ℂ) * (C : ℂ)) ≠ 0 := mul_ne_zero hMneC hCneC
  have hKpos : (0 : ℝ) < (M : ℝ) * (C : ℝ) := mul_pos hMpos hCpos
  have ht0 : 0 ≤ t := le_trans hNpos.le ht
  have hg_norm : ∀ n : ℕ, ‖g n‖ = 1 := by
    intro n
    have hzpos : (0 : ℝ) < (n : ℝ) + u := by
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have hcast : ((n : ℂ) + (u : ℂ)) = ((((n : ℝ) + u : ℝ)) : ℂ) := by push_cast; ring
    dsimp [g, w]
    rw [hcast]
    exact norm_pos_pow_neg_mul_I hzpos (t := t)
  have hcardS1 : S1.card ≤ N := by
    dsimp [S1]
    rw [Nat.card_Ioc]
    omega
  have hz_ge : ∀ n ∈ S1, (N : ℝ) ≤ z n := by
    intro n hn
    have hn' : n ∈ Finset.Ioc N (R - 1) := hn
    rw [Finset.mem_Ioc] at hn'
    obtain ⟨hn1, hn2⟩ := hn'
    have h1 : (N : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    dsimp [z]
    linarith
  have hz_pos : ∀ n ∈ S1, 0 < z n := fun n hn => lt_of_lt_of_le hNpos (hz_ge n hn)
  have hz_mem : ∀ n ∈ S1, z n ∈ Set.Icc (N : ℝ) (2 * (N : ℝ)) := by
    intro n hn
    constructor
    · exact hz_ge n hn
    · have hn' : n ∈ Finset.Ioc N (R - 1) := hn
      rw [Finset.mem_Ioc] at hn'
      obtain ⟨hn1, hn2⟩ := hn'
      have h2 : (n : ℝ) ≤ (R : ℝ) - 1 := by
        have hle : (n : ℝ) ≤ ((R - 1 : ℕ) : ℝ) := by exact_mod_cast hn2
        rwa [Nat.cast_sub (by omega : 1 ≤ R), Nat.cast_one] at hle
      have hR2 : (R : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hR
      dsimp [z]
      linarith
  have hQ0 : 0 ≤ Q := by
    have hmemN : (N : ℝ) ∈ Set.Icc (N : ℝ) (2 * (N : ℝ)) := by
      constructor <;> linarith
    exact le_trans (norm_nonneg _) (hQ (N : ℝ) hmemN)
  -- Estimate 1: averaging and interval shift
  have hSavg : (1 / ((M : ℂ) * (C : ℂ))) *
      ∑ a ∈ Finset.Icc 1 M, ∑ b ∈ B, S = S := by
    have hcardIcc : (Finset.Icc 1 M).card = M := by
      rw [Nat.card_Icc]
      omega
    have hinner : (∑ a ∈ Finset.Icc 1 M, ∑ b ∈ B, S)
        = ((M : ℂ) * (C : ℂ)) * S := by
      have hb : ∀ a : ℕ, (∑ b ∈ B, S) = (C : ℂ) * S := by
        intro a
        rw [Finset.sum_const, nsmul_eq_mul]
      rw [Finset.sum_congr rfl (fun a _ => hb a)]
      rw [Finset.sum_const, hcardIcc, nsmul_eq_mul]
      ring
    rw [hinner, ← mul_assoc, one_div, inv_mul_cancel₀ hKne, one_mul]
  have hdiff_eq : S - (1 / ((M : ℂ) * (C : ℂ))) * A0
      = (1 / ((M : ℂ) * (C : ℂ))) *
          ∑ a ∈ Finset.Icc 1 M, ∑ b ∈ B,
            (S - ∑ n ∈ S1, g (n + a * b)) := by
    calc S - (1 / ((M : ℂ) * (C : ℂ))) * A0
        = (1 / ((M : ℂ) * (C : ℂ))) * (∑ a ∈ Finset.Icc 1 M, ∑ b ∈ B, S)
            - (1 / ((M : ℂ) * (C : ℂ))) * A0 := by rw [hSavg]
      _ = (1 / ((M : ℂ) * (C : ℂ))) *
            ((∑ a ∈ Finset.Icc 1 M, ∑ b ∈ B, S) - A0) := by rw [mul_sub]
      _ = (1 / ((M : ℂ) * (C : ℂ))) *
            ∑ a ∈ Finset.Icc 1 M, ∑ b ∈ B,
              (S - ∑ n ∈ S1, g (n + a * b)) := by
            congr 1
            dsimp [A0]
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro a ha
            rw [← Finset.sum_sub_distrib]
  have hnormK : ‖(1 : ℂ) / ((M : ℂ) * (C : ℂ))‖ = 1 / ((M : ℝ) * (C : ℝ)) := by
    rw [norm_div, norm_one]
    have hcastK : ((M : ℂ) * (C : ℂ)) = (((M : ℝ) * (C : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [hcastK, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hKpos]
  have h1 : ‖S - (1 / ((M : ℂ) * (C : ℂ))) * A0‖ ≤ 2 * M1 * M2 := by
    rw [hdiff_eq, norm_mul, hnormK]
    have hinner : ‖∑ a ∈ Finset.Icc 1 M, ∑ b ∈ B,
        (S - ∑ n ∈ S1, g (n + a * b))‖
        ≤ ∑ a ∈ Finset.Icc 1 M, ∑ b ∈ B, (2 * ((a : ℝ) * (b : ℝ))) := by
      calc ‖∑ a ∈ Finset.Icc 1 M, ∑ b ∈ B, (S - ∑ n ∈ S1, g (n + a * b))‖
          ≤ ∑ a ∈ Finset.Icc 1 M, ‖∑ b ∈ B, (S - ∑ n ∈ S1, g (n + a * b))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ a ∈ Finset.Icc 1 M, ∑ b ∈ B, ‖S - ∑ n ∈ S1, g (n + a * b)‖ := by
            apply Finset.sum_le_sum
            intro a ha
            exact norm_sum_le _ _
        _ ≤ ∑ a ∈ Finset.Icc 1 M, ∑ b ∈ B, (2 * ((a : ℝ) * (b : ℝ))) := by
            apply Finset.sum_le_sum
            intro a ha
            apply Finset.sum_le_sum
            intro b hb
            have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
            have hb1 : 1 ≤ b := (hB b hb).1
            have hq1 : 1 ≤ a * b := by
              have : 0 < a * b := Nat.mul_pos (by omega) (by omega)
              omega
            have hpair := ioc_shift_bound hNR hq1 g (fun x => le_of_eq (hg_norm x))
            dsimp [S, S1]
            simpa [Nat.cast_mul] using hpair
    have hterm : ∀ a ∈ Finset.Icc 1 M, ∀ b ∈ B,
        2 * ((a : ℝ) * (b : ℝ)) ≤ 2 * ((M : ℝ) * M2) := by
      intro a ha b hb
      have haM : (a : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ha).2
      have hbM2 : (b : ℝ) ≤ M2 := (hB b hb).2
      have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
      have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
      have hM2nonneg : (0 : ℝ) ≤ M2 := by linarith
      nlinarith
    have hsum_bound :
        ∑ a ∈ Finset.Icc 1 M, ∑ b ∈ B, (2 * ((a : ℝ) * (b : ℝ)))
          ≤ 2 * ((M : ℝ) * (M : ℝ)) * ((C : ℝ) * M2) := by
      calc ∑ a ∈ Finset.Icc 1 M, ∑ b ∈ B, (2 * ((a : ℝ) * (b : ℝ)))
          ≤ ∑ a ∈ Finset.Icc 1 M, ∑ _b ∈ B, (2 * ((M : ℝ) * M2)) := by
              apply Finset.sum_le_sum
              intro a ha
              apply Finset.sum_le_sum
              intro b hb
              exact hterm a ha b hb
        _ = ((Finset.Icc 1 M).card : ℝ) * ((B.card : ℝ) * (2 * ((M : ℝ) * M2))) := by
              simp only [Finset.sum_const, nsmul_eq_mul]
              try ring
        _ = 2 * ((M : ℝ) * (M : ℝ)) * ((C : ℝ) * M2) := by
              have hcardIcc : (Finset.Icc 1 M).card = M := by
                rw [Nat.card_Icc]; omega
              rw [hcardIcc]
              dsimp [C]
              ring
    calc (1 / ((M : ℝ) * (C : ℝ))) *
          ‖∑ a ∈ Finset.Icc 1 M, ∑ b ∈ B,
            (S - ∑ n ∈ S1, g (n + a * b))‖
        ≤ (1 / ((M : ℝ) * (C : ℝ))) *
            ∑ a ∈ Finset.Icc 1 M, ∑ b ∈ B, (2 * ((a : ℝ) * (b : ℝ))) :=
          mul_le_mul_of_nonneg_left hinner (le_of_lt (one_div_pos.mpr hKpos))
      _ ≤ (1 / ((M : ℝ) * (C : ℝ))) *
            (2 * ((M : ℝ) * (M : ℝ)) * ((C : ℝ) * M2)) :=
          mul_le_mul_of_nonneg_left hsum_bound (le_of_lt (one_div_pos.mpr hKpos))
      _ = 2 * (M : ℝ) * M2 := by
          field_simp
          ring
      _ ≤ 2 * M1 * M2 := by
          have hM2nonneg : (0 : ℝ) ≤ M2 := by linarith
          nlinarith
  -- Estimate 2: Taylor error
  have hterm_taylor : ∀ (a b n : ℕ), a ∈ Finset.Icc 1 M → b ∈ B → n ∈ S1 →
      ‖g (n + a * b) - ((z n : ℝ) : ℂ) ^ w * VKPhaseExp k t (z n) (a * b)‖
        ≤ t * (((a * b : ℕ) : ℝ) ^ (k + 1)) /
            (((k + 1 : ℕ) : ℝ) * (N : ℝ) ^ (k + 1)) := by
    intro a b n ha hb hn
    have hzpos : 0 < z n := hz_pos n hn
    have hznN : (N : ℝ) ≤ z n := hz_ge n hn
    have hq0 : (0 : ℝ) ≤ ((a * b : ℕ) : ℝ) := Nat.cast_nonneg _
    have hbound := cpow_sub_phaseExp_bound k t (z n) (a * b) hzpos hq0 ht0
    have harg : ((n + a * b : ℕ) : ℂ) + (u : ℂ)
        = (((z n + ((a * b : ℕ) : ℝ)) : ℝ) : ℂ) := by
      dsimp [z]; push_cast; ring
    have hg_eq : g (n + a * b) =
        (((z n + ((a * b : ℕ) : ℝ)) : ℝ) : ℂ) ^ (-(t : ℂ) * Complex.I) := by
      dsimp [g, w]
      rw [harg]
    have hzpow_eq : ((z n : ℝ) : ℂ) ^ w =
        ((z n : ℝ) : ℂ) ^ (-(t : ℂ) * Complex.I) := rfl
    rw [hg_eq, hzpow_eq]
    refine le_trans hbound ?_
    have hdiv_le : (((a * b : ℕ) : ℝ) / z n) ^ (k + 1)
        ≤ (((a * b : ℕ) : ℝ) / (N : ℝ)) ^ (k + 1) := by
      apply pow_le_pow_left₀ (by positivity)
      exact div_le_div_of_nonneg_left hq0 hNpos hznN
    calc t * ((((a * b : ℕ) : ℝ) / z n) ^ (k + 1)) / ((k + 1 : ℕ) : ℝ)
        ≤ t * ((((a * b : ℕ) : ℝ) / (N : ℝ)) ^ (k + 1)) / ((k + 1 : ℕ) : ℝ) := by
          gcongr
      _ = t * (((a * b : ℕ) : ℝ) ^ (k + 1)) /
            (((k + 1 : ℕ) : ℝ) * (N : ℝ) ^ (k + 1)) := by
          rw [div_pow]
          ring_nf
  have hsum_n_bound : ∀ a ∈ Finset.Icc 1 M, ∀ b ∈ B,
      ∑ n ∈ S1, ‖g (n + a * b) - ((z n : ℝ) : ℂ) ^ w * VKPhaseExp k t (z n) (a * b)‖
        ≤ t * (((a * b : ℕ) : ℝ) ^ (k + 1)) / (((k + 1 : ℕ) : ℝ) * (N : ℝ) ^ k) := by
    intro a ha b hb
    calc ∑ n ∈ S1,
          ‖g (n + a * b) - ((z n : ℝ) : ℂ) ^ w * VKPhaseExp k t (z n) (a * b)‖
        ≤ ∑ n ∈ S1, t * (((a * b : ℕ) : ℝ) ^ (k + 1)) /
              (((k + 1 : ℕ) : ℝ) * (N : ℝ) ^ (k + 1)) := by
            apply Finset.sum_le_sum
            intro n hn
            exact hterm_taylor a b n ha hb hn
      _ = (S1.card : ℝ) * (t * (((a * b : ℕ) : ℝ) ^ (k + 1)) /
              (((k + 1 : ℕ) : ℝ) * (N : ℝ) ^ (k + 1))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (t * (((a * b : ℕ) : ℝ) ^ (k + 1)) /
              (((k + 1 : ℕ) : ℝ) * (N : ℝ) ^ (k + 1))) := by
            apply mul_le_mul_of_nonneg_right
            · exact_mod_cast hcardS1
            · positivity
      _ = t * (((a * b : ℕ) : ℝ) ^ (k + 1)) /
            (((k + 1 : ℕ) : ℝ) * (N : ℝ) ^ k) := by
            rw [pow_succ]
            have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp
            try ring
  have hA01_eq : A0 - A1 = ∑ a ∈ Finset.Icc 1 M, ∑ b ∈ B, ∑ n ∈ S1,
      (g (n + a * b) - ((z n : ℝ) : ℂ) ^ w * VKPhaseExp k t (z n) (a * b)) := by
    dsimp [A0, A1]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro b hb
    rw [← Finset.sum_sub_distrib]
  have h2 : ‖A0 - A1‖ ≤ (M : ℝ) * (C : ℝ) *
      (t * (M1 * M2) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * (N : ℝ) ^ k)) := by
    rw [hA01_eq]
    have htriple : ‖∑ a ∈ Finset.Icc 1 M, ∑ b ∈ B, ∑ n ∈ S1,
          (g (n + a * b) - ((z n : ℝ) : ℂ) ^ w * VKPhaseExp k t (z n) (a * b))‖
        ≤ ∑ a ∈ Finset.Icc 1 M, ∑ b ∈ B, ∑ n ∈ S1,
          ‖g (n + a * b) - ((z n : ℝ) : ℂ) ^ w * VKPhaseExp k t (z n) (a * b)‖ := by
      calc ‖∑ a ∈ Finset.Icc 1 M, ∑ b ∈ B, ∑ n ∈ S1,
            (g (n + a * b) - ((z n : ℝ) : ℂ) ^ w * VKPhaseExp k t (z n) (a * b))‖
          ≤ ∑ a ∈ Finset.Icc 1 M,
              ‖∑ b ∈ B, ∑ n ∈ S1,
                (g (n + a * b) - ((z n : ℝ) : ℂ) ^ w * VKPhaseExp k t (z n) (a * b))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ a ∈ Finset.Icc 1 M, ∑ b ∈ B,
              ‖∑ n ∈ S1,
                (g (n + a * b) - ((z n : ℝ) : ℂ) ^ w * VKPhaseExp k t (z n) (a * b))‖ := by
            apply Finset.sum_le_sum
            intro a ha
            exact norm_sum_le _ _
        _ ≤ ∑ a ∈ Finset.Icc 1 M, ∑ b ∈ B, ∑ n ∈ S1,
              ‖g (n + a * b) - ((z n : ℝ) : ℂ) ^ w * VKPhaseExp k t (z n) (a * b)‖ := by
            apply Finset.sum_le_sum
            intro a ha
            apply Finset.sum_le_sum
            intro b hb
            exact norm_sum_le _ _
    refine le_trans htriple ?_
    calc ∑ a ∈ Finset.Icc 1 M, ∑ b ∈ B, ∑ n ∈ S1,
          ‖g (n + a * b) - ((z n : ℝ) : ℂ) ^ w * VKPhaseExp k t (z n) (a * b)‖
        ≤ ∑ a ∈ Finset.Icc 1 M, ∑ b ∈ B,
            t * (((a * b : ℕ) : ℝ) ^ (k + 1)) /
              (((k + 1 : ℕ) : ℝ) * (N : ℝ) ^ k) := by
            apply Finset.sum_le_sum
            intro a ha
            apply Finset.sum_le_sum
            intro b hb
            exact hsum_n_bound a ha b hb
      _ ≤ ∑ a ∈ Finset.Icc 1 M, ∑ b ∈ B,
            t * ((M1 * M2) ^ (k + 1)) /
              (((k + 1 : ℕ) : ℝ) * (N : ℝ) ^ k) := by
            apply Finset.sum_le_sum
            intro a ha
            apply Finset.sum_le_sum
            intro b hb
            have haM : (a : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ha).2
            have hbM2 : (b : ℝ) ≤ M2 := (hB b hb).2
            have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
            have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
            have hM2nonneg : (0 : ℝ) ≤ M2 := by linarith
            have hab_le : ((a * b : ℕ) : ℝ) ≤ M1 * M2 := by
              rw [Nat.cast_mul]
              have h1 : (a : ℝ) * (b : ℝ) ≤ (M : ℝ) * M2 :=
                mul_le_mul haM hbM2 hb0 hMpos.le
              have h2 : (M : ℝ) * M2 ≤ M1 * M2 :=
                mul_le_mul_of_nonneg_right hMleM1 hM2nonneg
              exact le_trans h1 h2
            have hab0 : (0 : ℝ) ≤ ((a * b : ℕ) : ℝ) := Nat.cast_nonneg _
            have hpowle : (((a * b : ℕ) : ℝ) ^ (k + 1)) ≤ ((M1 * M2) ^ (k + 1)) :=
              pow_le_pow_left₀ hab0 hab_le (k + 1)
            have hden : 0 ≤ t / (((k + 1 : ℕ) : ℝ) * (N : ℝ) ^ k) := by positivity
            calc t * (((a * b : ℕ) : ℝ) ^ (k + 1)) /
                  (((k + 1 : ℕ) : ℝ) * (N : ℝ) ^ k)
                = (t / (((k + 1 : ℕ) : ℝ) * (N : ℝ) ^ k)) *
                    (((a * b : ℕ) : ℝ) ^ (k + 1)) := by ring
              _ ≤ (t / (((k + 1 : ℕ) : ℝ) * (N : ℝ) ^ k)) * ((M1 * M2) ^ (k + 1)) := by
                    exact mul_le_mul_of_nonneg_left hpowle hden
              _ = t * ((M1 * M2) ^ (k + 1)) /
                    (((k + 1 : ℕ) : ℝ) * (N : ℝ) ^ k) := by ring
      _ = ((Finset.Icc 1 M).card : ℝ) * ((B.card : ℝ) *
            (t * ((M1 * M2) ^ (k + 1)) / (((k + 1 : ℕ) : ℝ) * (N : ℝ) ^ k))) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            try ring
      _ = (M : ℝ) * (C : ℝ) *
            (t * ((M1 * M2) ^ (k + 1)) / (((k + 1 : ℕ) : ℝ) * (N : ℝ) ^ k)) := by
            have hcardIcc : (Finset.Icc 1 M).card = M := by rw [Nat.card_Icc]; omega
            rw [hcardIcc]
            dsimp [C]
            push_cast
            ring
  -- Estimate 3: main phase term
  have hA1_eq : A1 = ∑ n ∈ S1, ((z n : ℝ) : ℂ) ^ w * VKPhaseSum k M t (z n) B := by
    dsimp [A1]
    calc ∑ a ∈ Finset.Icc 1 M, ∑ b ∈ B, ∑ n ∈ S1,
          ((z n : ℝ) : ℂ) ^ w * VKPhaseExp k t (z n) (a * b)
        = ∑ a ∈ Finset.Icc 1 M, ∑ n ∈ S1, ∑ b ∈ B,
            ((z n : ℝ) : ℂ) ^ w * VKPhaseExp k t (z n) (a * b) := by
            apply Finset.sum_congr rfl
            intro a ha
            exact Finset.sum_comm
      _ = ∑ n ∈ S1, ∑ a ∈ Finset.Icc 1 M, ∑ b ∈ B,
            ((z n : ℝ) : ℂ) ^ w * VKPhaseExp k t (z n) (a * b) := by
            exact Finset.sum_comm
      _ = ∑ n ∈ S1, ((z n : ℝ) : ℂ) ^ w * VKPhaseSum k M t (z n) B := by
            apply Finset.sum_congr rfl
            intro n hn
            dsimp [VKPhaseSum]
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro a ha
            rw [Finset.mul_sum]
  have h3 : ‖A1‖ ≤ (N : ℝ) * Q := by
    rw [hA1_eq]
    calc ‖∑ n ∈ S1, ((z n : ℝ) : ℂ) ^ w * VKPhaseSum k M t (z n) B‖
        ≤ ∑ n ∈ S1, ‖((z n : ℝ) : ℂ) ^ w * VKPhaseSum k M t (z n) B‖ :=
          norm_sum_le _ _
      _ ≤ ∑ n ∈ S1, Q := by
            apply Finset.sum_le_sum
            intro n hn
            rw [norm_mul]
            have hzp : ‖((z n : ℝ) : ℂ) ^ w‖ = 1 := by
              dsimp [w]
              exact norm_pos_pow_neg_mul_I (hz_pos n hn) (t := t)
            rw [hzp, one_mul]
            exact hQ (z n) (hz_mem n hn)
      _ = (S1.card : ℝ) * Q := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * Q := by
            apply mul_le_mul_of_nonneg_right _ hQ0
            exact_mod_cast hcardS1
  -- Combine the three estimates
  have hscaleK : ∀ zz : ℂ, ‖(1 / ((M : ℂ) * (C : ℂ))) * zz‖
      = (1 / ((M : ℝ) * (C : ℝ))) * ‖zz‖ := by
    intro zz
    rw [norm_mul, hnormK]
  have hEn : ‖(1 / ((M : ℂ) * (C : ℂ))) * (A0 - A1)‖ ≤
      t * (M1 * M2) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * (N : ℝ) ^ k) := by
    rw [hscaleK]
    calc (1 / ((M : ℝ) * (C : ℝ))) * ‖A0 - A1‖
        ≤ (1 / ((M : ℝ) * (C : ℝ))) * ((M : ℝ) * (C : ℝ) *
            (t * (M1 * M2) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * (N : ℝ) ^ k))) :=
            mul_le_mul_of_nonneg_left h2 (le_of_lt (one_div_pos.mpr hKpos))
      _ = t * (M1 * M2) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * (N : ℝ) ^ k) := by
            field_simp
            try ring
  have hNQ : ‖(1 / ((M : ℂ) * (C : ℂ))) * A1‖ ≤
      (N : ℝ) / ((M : ℝ) * (C : ℝ)) * Q := by
    rw [hscaleK]
    calc (1 / ((M : ℝ) * (C : ℝ))) * ‖A1‖
        ≤ (1 / ((M : ℝ) * (C : ℝ))) * ((N : ℝ) * Q) :=
            mul_le_mul_of_nonneg_left h3 (le_of_lt (one_div_pos.mpr hKpos))
      _ = (N : ℝ) / ((M : ℝ) * (C : ℝ)) * Q := by
            field_simp
            try ring
  have hdecomp : S = (S - (1 / ((M : ℂ) * (C : ℂ))) * A0)
      + (1 / ((M : ℂ) * (C : ℂ))) * (A0 - A1)
      + (1 / ((M : ℂ) * (C : ℂ))) * A1 := by ring
  have htri : ‖S‖ ≤ ‖S - (1 / ((M : ℂ) * (C : ℂ))) * A0‖
      + ‖(1 / ((M : ℂ) * (C : ℂ))) * (A0 - A1)‖
      + ‖(1 / ((M : ℂ) * (C : ℂ))) * A1‖ := by
    calc ‖S‖ = ‖(S - (1 / ((M : ℂ) * (C : ℂ))) * A0)
          + (1 / ((M : ℂ) * (C : ℂ))) * (A0 - A1)
          + (1 / ((M : ℂ) * (C : ℂ))) * A1‖ := by rw [← hdecomp]
      _ ≤ ‖(S - (1 / ((M : ℂ) * (C : ℂ))) * A0)
          + (1 / ((M : ℂ) * (C : ℂ))) * (A0 - A1)‖
          + ‖(1 / ((M : ℂ) * (C : ℂ))) * A1‖ := norm_add_le _ _
      _ ≤ ‖S - (1 / ((M : ℂ) * (C : ℂ))) * A0‖
          + ‖(1 / ((M : ℂ) * (C : ℂ))) * (A0 - A1)‖
          + ‖(1 / ((M : ℂ) * (C : ℂ))) * A1‖ := by
            linarith [norm_add_le (S - (1 / ((M : ℂ) * (C : ℂ))) * A0)
              ((1 / ((M : ℂ) * (C : ℂ))) * (A0 - A1))]
  calc ‖S‖ ≤ ‖S - (1 / ((M : ℂ) * (C : ℂ))) * A0‖
        + ‖(1 / ((M : ℂ) * (C : ℂ))) * (A0 - A1)‖
        + ‖(1 / ((M : ℂ) * (C : ℂ))) * A1‖ := htri
    _ ≤ 2 * M1 * M2 + t * (M1 * M2) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * (N : ℝ) ^ k)
        + (N : ℝ) / ((M : ℝ) * (C : ℝ)) * Q := by linarith
    _ = (N : ℝ) / ((M : ℝ) * (C : ℝ)) * Q
        + t * (M1 * M2) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * (N : ℝ) ^ k)
        + 2 * M1 * M2 := by ring
