import Mathlib

/-!
# A smooth cut-off with quadratic decay of its Mellin transform

This is the smoothing function used in the proof of Lemma 14 of Matomäki–Radziwiłł,
*Multiplicative functions in short intervals* (`arXiv:1501.04585v4`, p. 23): a `C²` function
`g` with values in `[0, 1]`, equal to `1` on `[1, 2]` and vanishing outside `[1/2, 4]`, such
that `∫_{v > 0} g v · v ^ (4 + iτ) dv = O(1 / (1 + τ²))`.
-/

noncomputable section

open MeasureTheory Set Filter Topology

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.ParsevalAux

/-- There is a `C²` cut-off `g : ℝ → [0, 1]`, equal to `1` on `[1, 2]` and vanishing outside
`[1/2, 4]`, whose integral against `v ^ (4 + iτ)` decays like `1 / (1 + τ²)`. -/
def SmoothBumpStatement : Prop :=
  ∃ g : ℝ → ℝ, ContDiff ℝ 2 g ∧ (∀ v, 0 ≤ g v) ∧ (∀ v, g v ≤ 1) ∧
    (∀ v ∈ Icc (1 : ℝ) 2, g v = 1) ∧ (∀ v, v ∉ Icc (1 / 2 : ℝ) 4 → g v = 0) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℝ,
      ‖∫ v in Ioi (0 : ℝ), (g v : ℂ) * (v : ℂ) ^ ((4 : ℂ) + (τ : ℂ) * Complex.I)‖ ≤
        C / (1 + τ ^ 2)

/-- Two integrations by parts: the Fourier integral of a `C²` function which vanishes near the
endpoints of the interval decays quadratically. -/
theorem fourier_decay_of_contDiff_two (H : ℝ → ℂ) (hH : ContDiff ℝ 2 H) (a b : ℝ) (hab : a ≤ b)
    (ha : H =ᶠ[𝓝 a] 0) (hb : H =ᶠ[𝓝 b] 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℝ,
      ‖∫ w in a..b, H w * Complex.exp ((τ : ℂ) * Complex.I * (w : ℂ))‖ ≤ C / (1 + τ ^ 2) := by
  have h2 : ContDiff ℝ (1 + 1) H := by
    rw [one_add_one_eq_two]
    exact hH
  obtain ⟨hH1, -, hHd⟩ := contDiff_succ_iff_deriv.1 h2
  have hH2 : Differentiable ℝ (deriv H) := hHd.differentiable (by norm_num)
  have hH2c : Continuous (deriv (deriv H)) := hHd.continuous_deriv (by norm_num)
  have hHa : H a = 0 := ha.eq_of_nhds
  have hHb : H b = 0 := hb.eq_of_nhds
  have hda : deriv H a = 0 := by
    rw [ha.deriv_eq]
    exact deriv_const a (0 : ℂ)
  have hdb : deriv H b = 0 := by
    rw [hb.deriv_eq]
    exact deriv_const b (0 : ℂ)
  set C₁ := ∫ w in a..b, ‖H w‖ with hC₁
  set C₂ := ∫ w in a..b, ‖deriv (deriv H) w‖ with hC₂
  have hC₁0 : 0 ≤ C₁ := intervalIntegral.integral_nonneg hab fun _ _ => norm_nonneg _
  have hC₂0 : 0 ≤ C₂ := intervalIntegral.integral_nonneg hab fun _ _ => norm_nonneg _
  refine ⟨C₁ + C₂ + 1, by linarith, fun τ => ?_⟩
  set E : ℝ → ℂ := fun w => Complex.exp ((τ : ℂ) * Complex.I * (w : ℂ)) with hEdef
  have hE : ∀ w : ℝ, HasDerivAt E ((τ : ℂ) * Complex.I * E w) w := fun w => by
    have h0 : HasDerivAt (fun w : ℝ => (w : ℂ)) 1 w := Complex.ofRealCLM.hasDerivAt
    have h1 : HasDerivAt (fun w : ℝ => (τ : ℂ) * Complex.I * (w : ℂ))
        ((τ : ℂ) * Complex.I) w := by
      have h2 := h0.const_mul ((τ : ℂ) * Complex.I)
      rwa [mul_one] at h2
    exact h1.cexp.congr_deriv (by simp only [hEdef]; ring)
  have hEc : Continuous E := continuous_iff_continuousAt.2 fun w => (hE w).continuousAt
  have hEn : ∀ w : ℝ, ‖E w‖ = 1 := fun w => by
    have e : (τ : ℂ) * Complex.I * (w : ℂ) = ((τ * w : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    simp only [hEdef, e, Complex.norm_exp_ofReal_mul_I]
  have key : ∀ F : ℝ → ℂ, Differentiable ℝ F → Continuous (deriv F) → F a = 0 → F b = 0 →
      (∫ w in a..b, deriv F w * E w) = -((τ : ℂ) * Complex.I) * ∫ w in a..b, F w * E w := by
    intro F hF hF' hFa hFb
    have hFc : Continuous F := hF.continuous
    have i1 : IntervalIntegrable (fun w => deriv F w * E w) volume a b :=
      (hF'.mul hEc).intervalIntegrable a b
    have i2 : IntervalIntegrable (fun w => F w * ((τ : ℂ) * Complex.I * E w)) volume a b :=
      (hFc.mul (continuous_const.mul hEc)).intervalIntegrable a b
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
      (f := fun w => F w * E w)
      (f' := fun w => deriv F w * E w + F w * ((τ : ℂ) * Complex.I * E w))
      (fun w _ => (hF w).hasDerivAt.mul (hE w)) (i1.add i2)
    beta_reduce at h
    rw [intervalIntegral.integral_add i1 i2, hFa, hFb, zero_mul, zero_mul, sub_zero] at h
    have e : (∫ w in a..b, F w * ((τ : ℂ) * Complex.I * E w)) =
        (τ : ℂ) * Complex.I * ∫ w in a..b, F w * E w := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun w _ => by ring
    rw [e] at h
    linear_combination h
  have hI : (∫ w in a..b, deriv (deriv H) w * E w) =
      -(τ : ℂ) ^ 2 * ∫ w in a..b, H w * E w := by
    rw [key (deriv H) hH2 hH2c hda hdb, key H hH1 hHd.continuous hHa hHb]
    have : (-((τ : ℂ) * Complex.I)) * (-((τ : ℂ) * Complex.I)) = -(τ : ℂ) ^ 2 := by
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination (τ : ℂ) ^ 2 * hI2
    rw [← mul_assoc, this]
  have hbound : ∀ F : ℝ → ℂ, ‖∫ w in a..b, F w * E w‖ ≤ ∫ w in a..b, ‖F w‖ := fun F => by
    refine (intervalIntegral.norm_integral_le_integral_norm hab).trans_eq ?_
    exact intervalIntegral.integral_congr fun w _ => by simp only [norm_mul, hEn, mul_one]
  have b1 : ‖∫ w in a..b, H w * E w‖ ≤ C₁ := hbound H
  have b2 : τ ^ 2 * ‖∫ w in a..b, H w * E w‖ ≤ C₂ := by
    have h := hbound (deriv (deriv H))
    rw [hI, norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
    exact h
  change ‖∫ w in a..b, H w * E w‖ ≤ (C₁ + C₂ + 1) / (1 + τ ^ 2)
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- The cut-off of Lemma 14 of Matomäki–Radziwiłł exists. -/
theorem smoothBump_exists : SmoothBumpStatement := by
  let f : ContDiffBump (3 / 2 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun v => f v := ⟨_, rfl⟩
  have hgC : ContDiff ℝ 2 g := by
    rw [hg]
    exact f.contDiff
  have hg0 : ∀ v, 0 ≤ g v := fun v => by
    rw [hg]
    exact f.nonneg
  have hg1 : ∀ v, g v ≤ 1 := fun v => by
    rw [hg]
    exact f.le_one
  have hgone : ∀ v ∈ Icc (1 : ℝ) 2, g v = 1 := fun v hv => by
    rw [hg]
    refine f.one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    change -(1 / 2 : ℝ) ≤ v - 3 / 2 ∧ v - 3 / 2 ≤ 1 / 2
    constructor <;> linarith [hv.1, hv.2]
  have hgzero : ∀ v, v ≤ 1 / 2 ∨ 5 / 2 ≤ v → g v = 0 := fun v hv => by
    rw [hg]
    refine f.zero_of_le_dist ?_
    change (1 : ℝ) ≤ dist v (3 / 2)
    rw [Real.dist_eq, le_abs]
    rcases hv with h | h
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  refine ⟨g, hgC, hg0, hg1, hgone, fun v hv => hgzero v ?_, ?_⟩
  · rw [mem_Icc, not_and_or, not_le, not_le] at hv
    rcases hv with h | h
    · exact Or.inl h.le
    · exact Or.inr (by linarith)
  -- the substitution `v = exp w`
  obtain ⟨H, hH⟩ : ∃ H : ℝ → ℂ,
      H = fun w => ((g (Real.exp w) * Real.exp (5 * w) : ℝ) : ℂ) := ⟨_, rfl⟩
  have hHC : ContDiff ℝ 2 H := by
    rw [hH]
    exact Complex.ofRealCLM.contDiff.comp
      ((hgC.comp Real.contDiff_exp).mul
        (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)))
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = Real.log (1 / 2) - 1 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = Real.log 4 + 1 := ⟨_, rfl⟩
  have hab : a ≤ b := by
    have h1 : Real.log (1 / 2) ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
    rw [ha, hb]
    linarith
  have hlow : ∀ w, w < Real.log (1 / 2) → g (Real.exp w) = 0 := fun w hw => by
    have h1 := Real.exp_lt_exp.2 hw
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2)] at h1
    exact hgzero _ (Or.inl h1.le)
  have hhigh : ∀ w, Real.log 4 < w → g (Real.exp w) = 0 := fun w hw => by
    have h1 := Real.exp_lt_exp.2 hw
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 4)] at h1
    exact hgzero _ (Or.inr (by linarith))
  have hHa : H =ᶠ[𝓝 a] 0 := by
    have h1 : ∀ᶠ w in 𝓝 a, w < Real.log (1 / 2) := Iio_mem_nhds (by rw [ha]; linarith)
    filter_upwards [h1] with w hw
    simp only [hH, hlow w hw, zero_mul, Complex.ofReal_zero, Pi.zero_apply]
  have hHb : H =ᶠ[𝓝 b] 0 := by
    have h1 : ∀ᶠ w in 𝓝 b, Real.log 4 < w := Ioi_mem_nhds (by rw [hb]; linarith)
    filter_upwards [h1] with w hw
    simp only [hH, hhigh w hw, zero_mul, Complex.ofReal_zero, Pi.zero_apply]
  obtain ⟨C, hC, hdecay⟩ := fourier_decay_of_contDiff_two H hHC a b hab hHa hHb
  refine ⟨C, hC, fun τ => ?_⟩
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℂ,
      F = fun v => (g v : ℂ) * (v : ℂ) ^ ((4 : ℂ) + (τ : ℂ) * Complex.I) := ⟨_, rfl⟩
  have hFc : Continuous F := by
    rw [hF]
    refine (Complex.continuous_ofReal.comp hgC.continuous).mul
      (Complex.continuous_ofReal_cpow_const ?_)
    simp
  have hsub : Ioc (Real.exp a) (Real.exp b) ⊆ Ioi 0 := fun x hx => (Real.exp_pos a).trans hx.1
  have h1 : (∫ v in Ioi (0 : ℝ), F v) = ∫ v in Ioc (Real.exp a) (Real.exp b), F v := by
    refine setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioi hsub
      (fun x hx => ?_)
    have hx0 : 0 < x := hx.1
    have hg' : g x = 0 := by
      rcases le_or_gt x (Real.exp a) with h | h
      · have h3 : Real.exp a < 1 / 2 := by
          have h4 := Real.exp_lt_exp.2 (show a < Real.log (1 / 2) by rw [ha]; linarith)
          rwa [Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2)] at h4
        exact hgzero _ (Or.inl (h.trans h3.le))
      · have h5 : Real.exp b < x := by
          by_contra h6
          exact hx.2 ⟨h, not_lt.1 h6⟩
        have h4 := Real.exp_lt_exp.2 (show Real.log 4 < b by rw [hb]; linarith)
        rw [Real.exp_log (by norm_num : (0 : ℝ) < 4)] at h4
        exact hgzero _ (Or.inr (by linarith))
    simp only [hF, hg', Complex.ofReal_zero, zero_mul]
  have h2 : (∫ v in Ioc (Real.exp a) (Real.exp b), F v) =
      ∫ v in Real.exp a..Real.exp b, F v :=
    (intervalIntegral.integral_of_le (Real.exp_le_exp.2 hab)).symm
  have h3 : (∫ w in a..b, Real.exp w • (F ∘ Real.exp) w) =
      ∫ v in Real.exp a..Real.exp b, F v :=
    intervalIntegral.integral_comp_smul_deriv' (fun w _ => Real.hasDerivAt_exp w)
      Real.continuous_exp.continuousOn hFc.continuousOn
  have h4 : (∫ w in a..b, Real.exp w • (F ∘ Real.exp) w) =
      ∫ w in a..b, H w * Complex.exp ((τ : ℂ) * Complex.I * (w : ℂ)) := by
    refine intervalIntegral.integral_congr fun w _ => ?_
    have e : ((Real.exp w : ℝ) : ℂ) ^ ((4 : ℂ) + (τ : ℂ) * Complex.I) =
        Complex.exp ((w : ℂ) * ((4 : ℂ) + (τ : ℂ) * Complex.I)) := by
      rw [Complex.ofReal_exp, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
        Complex.log_exp (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le])]
    have e2 : Complex.exp (w : ℂ) * Complex.exp ((w : ℂ) * ((4 : ℂ) + (τ : ℂ) * Complex.I)) =
        Complex.exp (5 * (w : ℂ)) * Complex.exp ((τ : ℂ) * Complex.I * (w : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      ring_nf
    change Real.exp w • F (Real.exp w) = H w * Complex.exp ((τ : ℂ) * Complex.I * (w : ℂ))
    rw [Complex.real_smul]
    simp only [hF, hH]
    rw [e, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_exp]
    push_cast
    linear_combination (g (Real.exp w) : ℂ) * e2
  have h5 : (∫ v in Ioi (0 : ℝ), F v) =
      ∫ w in a..b, H w * Complex.exp ((τ : ℂ) * Complex.I * (w : ℂ)) := by
    rw [h1, h2, ← h3, h4]
  rw [hF] at h5
  rw [h5]
  exact hdecay τ

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.ParsevalAux
