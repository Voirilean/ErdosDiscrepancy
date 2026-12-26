import Mathlib
import ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux.Definitions

/-!
# Montgomery's maximum principle for Dirichlet series

Granville–Soundararajan, *Decay of mean values of multiplicative functions*
(`arXiv:math/9911246`), Lemma 2.2: for `∑ |a n| / n < ∞`, `T ≥ 1` and `0 ≤ α ≤ 1`,
`sup_{|y| ≤ T} |A(1+α+iy)| ≤ sup_{|y| ≤ 2T} |A(1+iy)| + C (α/T) ∑ |a n| / n`.

The proof writes `n^{-α} = (1/π) ∫ α/(α²+t²) n^{-it} dt` (Fourier inversion for `e^{-α|u|}`),
so that `A(1+α+iy)` is the average of `A(1+i(y+t))` against this kernel, and splits the integral
at `|t| = T`.
-/

noncomputable section

open scoped Classical BigOperators FourierTransform Real
open MeasureTheory Set Filter Topology

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux

/-- Granville–Soundararajan, Lemma 2.2, with an absolute constant. -/
def HalaszMaximumPrincipleStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ a : ℕ → ℂ, Summable (fun n : ℕ => ‖a n‖ / (n : ℝ)) →
    ∀ T α : ℝ, 1 ≤ T → 0 ≤ α → α ≤ 1 →
      halaszSupNorm a (1 + α) T ≤
        halaszSupNorm a 1 (2 * T) + C * (α / T) * ∑' n : ℕ, ‖a n‖ / (n : ℝ)

namespace MaximumPrinciple

/-! ### The Fourier transform of `e^{-b|x|}` -/

lemma integrableOn_Ioi_cexp {c : ℂ} (hc : 0 < c.re) :
    IntegrableOn (fun x : ℝ => Complex.exp (-(c * x))) (Ioi 0) := by
  refine Integrable.mono' (exp_neg_integrableOn_Ioi 0 hc)
    (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun x => ?_)
  rw [Complex.norm_eq_abs, Complex.abs_exp]
  refine Real.exp_le_exp.mpr (le_of_eq ?_)
  simp [Complex.mul_re]

lemma integral_Ioi_cexp {c : ℂ} (hc : 0 < c.re) :
    ∫ x in Ioi (0 : ℝ), Complex.exp (-(c * x)) = c⁻¹ := by
  have hc0 : c ≠ 0 := fun h => by simp [h] at hc
  have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (fun x : ℝ => -(Complex.exp (-(c * x))) / c)
      (Complex.exp (-(c * x))) x := by
    intro x _
    have h1 : HasDerivAt (fun x : ℝ => -(c * (x : ℂ))) (-c) x := by
      have h := ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c).neg
      simpa using h
    have h2 := (h1.cexp.neg).div_const c
    refine h2.congr_deriv ?_
    field_simp
  have htend : Tendsto (fun x : ℝ => -(Complex.exp (-(c * x))) / c) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => Complex.exp (-(c * x))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h2 : Tendsto (fun x : ℝ => Real.exp (-(c.re * x))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)
      refine h2.congr fun x => ?_
      rw [Complex.norm_eq_abs, Complex.abs_exp]
      simp [Complex.mul_re]
    have h3 := (h1.neg).div_const c
    simpa using h3
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_Ioi_cexp hc) htend]
  simp [neg_div]

/-- The Cauchy kernel `b / (b² + t²)`. -/
def K (b t : ℝ) : ℝ := b / (b ^ 2 + t ^ 2)

lemma K_nonneg {b : ℝ} (hb : 0 < b) (t : ℝ) : 0 ≤ K b t := by
  unfold K; positivity

lemma K_neg (b t : ℝ) : K b (-t) = K b t := by
  unfold K; rw [neg_sq]

lemma K_eq {b : ℝ} (hb : 0 < b) (t : ℝ) : K b t = b⁻¹ * (1 + (t / b) ^ 2)⁻¹ := by
  unfold K
  have : b ^ 2 + t ^ 2 ≠ 0 := by positivity
  field_simp
  ring

lemma integrable_K {b : ℝ} (hb : 0 < b) : Integrable (K b) := by
  have h := (integrable_inv_one_add_sq.comp_div hb.ne').const_mul b⁻¹
  refine h.congr (ae_of_all _ fun t => ?_)
  exact (K_eq hb t).symm

lemma integrable_exp_neg_abs {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ => (Real.exp (-(b * |x|)) : ℂ)) := by
  have hI : IntegrableOn (fun x : ℝ => (Real.exp (-(b * |x|)) : ℂ)) (Ioi 0) := by
    have h := (exp_neg_integrableOn_Ioi 0 hb).ofReal (𝕜 := ℂ)
    refine h.congr ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx => ?_))
    simp only [neg_mul, abs_of_pos (mem_Ioi.mp hx)]
    rfl
  have hJ : IntegrableOn (fun x : ℝ => (Real.exp (-(b * |x|)) : ℂ)) (Iic 0) := by
    have h : IntegrableOn (fun x : ℝ => (Real.exp (-(b * |(-x)|)) : ℂ)) (Iic (-0)) := by
      have h1 := (MeasurePreserving.integrableOn_comp_preimage
        (Measure.measurePreserving_neg (volume : Measure ℝ))
        (Homeomorph.neg ℝ).measurableEmbedding
        (f := fun x : ℝ => (Real.exp (-(b * |x|)) : ℂ)) (s := Ici 0)).mpr
          (integrableOn_Ici_iff_integrableOn_Ioi.mpr hI)
      simpa [Function.comp_def] using h1
    simpa using h
  have := hJ.union hI
  rwa [Iic_union_Ioi, integrableOn_univ] at this

lemma fourier_exp_neg_abs {b : ℝ} (hb : 0 < b) (ξ : ℝ) :
    𝓕 (fun x : ℝ => (Real.exp (-(b * |x|)) : ℂ)) ξ
      = ((2 * K b (2 * π * ξ) : ℝ) : ℂ) := by
  rw [Real.fourierIntegral_real_eq_integral_exp_smul]
  set g : ℝ → ℂ := fun v => Complex.exp (((-2 * π * v * ξ : ℝ) : ℂ) * Complex.I) •
    (Real.exp (-(b * |v|)) : ℂ) with hg
  have hgi : Integrable g := by
    refine Integrable.mono' (integrable_exp_neg_abs hb).norm
      (Continuous.aestronglyMeasurable (by rw [hg]; fun_prop)) (ae_of_all _ fun v => ?_)
    rw [hg]
    simp only [smul_eq_mul, norm_mul]
    rw [Complex.norm_exp_ofReal_mul_I, one_mul]
  set cp : ℂ := (b : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * Complex.I with hcp
  set cm : ℂ := (b : ℂ) - ((2 * π * ξ : ℝ) : ℂ) * Complex.I with hcm
  have hcpre : 0 < cp.re := by
    rw [hcp]; simp [Complex.mul_re, hb]
  have hcmre : 0 < cm.re := by
    rw [hcm]; simp [Complex.mul_re, hb]
  have h1 : ∫ v in Ioi (0 : ℝ), g v = cp⁻¹ := by
    rw [← integral_Ioi_cexp hcpre]
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
    simp only [hg, smul_eq_mul, abs_of_pos (mem_Ioi.mp hv), Complex.ofReal_exp]
    rw [← Complex.exp_add]
    congr 1
    rw [hcp]
    push_cast
    ring
  have h2 : ∫ v in Iic (0 : ℝ), g v = cm⁻¹ := by
    have e : ∫ v in Iic (0 : ℝ), g v = ∫ v in Ioi (0 : ℝ), g (-v) := by
      have h := integral_comp_neg_Iic (0 : ℝ) (fun v => g (-v))
      simpa using h
    rw [e, ← integral_Ioi_cexp hcmre]
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
    simp only [hg, smul_eq_mul, abs_neg, abs_of_pos (mem_Ioi.mp hv), Complex.ofReal_exp]
    rw [← Complex.exp_add]
    congr 1
    rw [hcm]
    push_cast
    ring
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ)) hgi.integrableOn hgi.integrableOn,
    h1, h2]
  have hp : cp ≠ 0 := fun h => by simp [h] at hcpre
  have hm : cm ≠ 0 := fun h => by simp [h] at hcmre
  have hprod : cm * cp = ((b ^ 2 + (2 * π * ξ) ^ 2 : ℝ) : ℂ) := by
    rw [hcm, hcp]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have hsum : cm + cp = 2 * (b : ℂ) := by
    rw [hcm, hcp]; ring
  have hpos : (b ^ 2 + (2 * π * ξ) ^ 2 : ℝ) ≠ 0 := by positivity
  have hposC : ((b ^ 2 + (2 * π * ξ) ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos
  rw [inv_add_inv hm hp, hsum, hprod]
  unfold K
  push_cast
  ring

/-- `e^{-b|u|} = (1/π) ∫ b/(b²+t²) e^{itu} dt`. -/
lemma exp_neg_abs_eq_integral {b : ℝ} (hb : 0 < b) (u : ℝ) :
    (Real.exp (-(b * |u|)) : ℂ)
      = (π : ℂ)⁻¹ * ∫ t : ℝ, (K b t : ℂ) * Complex.exp (((t * u : ℝ) : ℂ) * Complex.I) := by
  set f : ℝ → ℂ := fun x => (Real.exp (-(b * |x|)) : ℂ) with hf
  have hFf : 𝓕 f = fun ξ => ((2 * K b (2 * π * ξ) : ℝ) : ℂ) :=
    funext fun ξ => fourier_exp_neg_abs hb ξ
  have hint : Integrable (𝓕 f) := by
    rw [hFf]
    exact (((integrable_K hb).comp_mul_left' (by positivity : (2 * π : ℝ) ≠ 0)).const_mul
      2).ofReal
  have hcont : Continuous f := by rw [hf]; fun_prop
  have hinv := congrFun (hcont.fourier_inversion (integrable_exp_neg_abs hb) hint) u
  rw [hFf, Real.fourierIntegralInv_eq'] at hinv
  set G : ℝ → ℂ := fun t => (K b t : ℂ) * Complex.exp (((t * u : ℝ) : ℂ) * Complex.I) with hG
  have e : ∀ v : ℝ, Complex.exp (((2 * π * inner v u : ℝ) : ℂ) * Complex.I) •
      ((2 * K b (2 * π * v) : ℝ) : ℂ) = 2 * G (2 * π * v) := by
    intro v
    have hin : (inner v u : ℝ) = u * v := by
      simp [inner]
      exact mul_comm v u
    rw [hin, hG]
    simp only [smul_eq_mul]
    push_cast
    ring_nf
  rw [integral_congr_ae (ae_of_all _ e), integral_mul_left,
    MeasureTheory.Measure.integral_comp_mul_left G (2 * π)] at hinv
  show f u = _
  rw [← hinv, abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹), Complex.real_smul]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp
  ring

lemma integral_K {b : ℝ} (hb : 0 < b) : ∫ t, K b t = π := by
  have h := exp_neg_abs_eq_integral hb 0
  simp only [abs_zero, mul_zero, neg_zero, Real.exp_zero, Complex.ofReal_one,
    Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at h
  rw [integral_complex_ofReal] at h
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp at h
  exact_mod_cast h.symm

lemma integral_compl_K_le {b T : ℝ} (hb : 0 < b) (hT : 0 < T) :
    ∫ t in (Icc (-T) T)ᶜ, K b t ≤ 2 * b / T := by
  have hKi := integrable_K hb
  have hIoi : ∫ t in Ioi T, K b t ≤ b / T := by
    have hr : IntegrableOn (fun t : ℝ => b * t ^ (-2 : ℝ)) (Ioi T) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hT).const_mul b
    have h1 : ∫ t in Ioi T, K b t ≤ ∫ t in Ioi T, b * t ^ (-2 : ℝ) := by
      refine setIntegral_mono_on hKi.integrableOn hr measurableSet_Ioi fun t ht => ?_
      have ht0 : 0 < t := lt_trans hT ht
      have e : t ^ (-2 : ℝ) = (t ^ 2)⁻¹ := by
        rw [Real.rpow_neg ht0.le]
        norm_cast
      rw [e, ← div_eq_mul_inv]
      unfold K
      exact div_le_div_of_nonneg_left hb.le (by positivity) (le_add_of_nonneg_left (sq_nonneg b))
    refine h1.trans (le_of_eq ?_)
    rw [integral_mul_left, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hT]
    norm_num
    rw [Real.rpow_neg_one]
    ring
  have hIio : ∫ t in Iio (-T), K b t = ∫ t in Ioi T, K b t := by
    rw [← integral_Iic_eq_integral_Iio]
    have h := integral_comp_neg_Iic (-T) (K b)
    rw [neg_neg] at h
    rw [← h]
    simp only [K_neg]
  have hdisj : Disjoint (Iio (-T)) (Ioi T) := by
    rw [Set.disjoint_left]
    intro t h1 h2
    rw [mem_Iio] at h1
    rw [mem_Ioi] at h2
    linarith
  have hcompl : (Icc (-T) T)ᶜ = Iio (-T) ∪ Ioi T := by
    ext t
    simp only [mem_compl_iff, mem_Icc, mem_union, mem_Iio, mem_Ioi, not_and_or, not_le]
  rw [hcompl, setIntegral_union hdisj measurableSet_Ioi hKi.integrableOn hKi.integrableOn,
    hIio]
  have e : 2 * b / T = b / T + b / T := by ring
  rw [e]
  exact add_le_add hIoi hIoi

/-! ### Dirichlet series on the lines `Re s ≥ 1` -/

lemma norm_term_le (a : ℕ → ℂ) (σ t : ℝ) (hσ : 1 ≤ σ) (n : ℕ) :
    ‖a n * halaszNPow n ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ ‖a n‖ / (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  rw [norm_mul, norm_halaszNPow_of_pos h, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have e : ((σ : ℂ) + (t : ℂ) * Complex.I).re = σ := by simp
  rw [e, ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h) (by linarith)

lemma summable_norm_term {a : ℕ → ℂ} (ha : Summable (fun n : ℕ => ‖a n‖ / (n : ℝ)))
    (σ t : ℝ) (hσ : 1 ≤ σ) :
    Summable (fun n => ‖a n * halaszNPow n ((σ : ℂ) + (t : ℂ) * Complex.I)‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_term_le a σ t hσ) ha

lemma norm_genDS_le {a : ℕ → ℂ} (ha : Summable (fun n : ℕ => ‖a n‖ / (n : ℝ)))
    (σ t : ℝ) (hσ : 1 ≤ σ) :
    ‖halaszGenDS a ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ ∑' n : ℕ, ‖a n‖ / (n : ℝ) :=
  (norm_tsum_le_tsum_norm (summable_norm_term ha σ t hσ)).trans
    (tsum_le_tsum (norm_term_le a σ t hσ) (summable_norm_term ha σ t hσ) ha)

lemma norm_genDS_le_supNorm {a : ℕ → ℂ} (ha : Summable (fun n : ℕ => ‖a n‖ / (n : ℝ)))
    {σ T t : ℝ} (hσ : 1 ≤ σ) (ht : t ∈ Icc (-T) T) :
    ‖halaszGenDS a ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ halaszSupNorm a σ T := by
  have hbdd : BddAbove (range fun t : ℝ => ⨆ (_ : t ∈ Icc (-T) T),
      ‖halaszGenDS a ((σ : ℂ) + (t : ℂ) * Complex.I)‖) := by
    refine ⟨∑' n : ℕ, ‖a n‖ / (n : ℝ), ?_⟩
    rintro y ⟨s, rfl⟩
    refine Real.iSup_le (fun _ => norm_genDS_le ha σ s hσ) ?_
    exact tsum_nonneg fun _ => by positivity
  unfold halaszSupNorm
  refine le_trans (le_of_eq ?_) (le_ciSup hbdd t)
  exact (ciSup_pos (f := fun _ : t ∈ Icc (-T) T =>
    ‖halaszGenDS a ((σ : ℂ) + (t : ℂ) * Complex.I)‖) ht).symm

lemma supNorm_nonneg (a : ℕ → ℂ) (σ T : ℝ) : 0 ≤ halaszSupNorm a σ T :=
  Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => norm_nonneg _

/-- `A(1+b+iy)` as an average of `A` on the line `Re s = 1`. -/
lemma genDS_eq_integral {a : ℕ → ℂ} (ha : Summable (fun n : ℕ => ‖a n‖ / (n : ℝ)))
    {b : ℝ} (hb : 0 < b) (y : ℝ) :
    halaszGenDS a (((1 + b : ℝ) : ℂ) + (y : ℂ) * Complex.I)
      = (π : ℂ)⁻¹ * ∫ t : ℝ, (K b t : ℂ) *
          halaszGenDS a (((1 : ℝ) : ℂ) + ((y + t : ℝ) : ℂ) * Complex.I) := by
  set F : ℕ → ℝ → ℂ := fun n t => (K b t : ℂ) *
    (a n * halaszNPow n (((1 : ℝ) : ℂ) + ((y + t : ℝ) : ℂ) * Complex.I)) with hF
  have hmeas : ∀ n, AEStronglyMeasurable (F n) volume := by
    intro n
    have hK : Continuous fun t => (K b t : ℂ) := by
      refine Complex.continuous_ofReal.comp ?_
      refine continuous_const.div (by fun_prop) fun t => ?_
      positivity
    have hT : Continuous fun t : ℝ =>
        a n * halaszNPow n (((1 : ℝ) : ℂ) + ((y + t : ℝ) : ℂ) * Complex.I) := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h
        simp only [halaszNPow_zero, mul_zero]
        exact continuous_const
      simp only [halaszNPow_eq_cpow h.ne']
      refine continuous_const.mul (Continuous.const_cpow (by fun_prop) (Or.inl ?_))
      exact_mod_cast h.ne'
    exact (hK.mul hT).aestronglyMeasurable
  have hbound : ∀ n t, ‖F n t‖ ≤ K b t * (‖a n‖ / (n : ℝ)) := by
    intro n t
    rw [hF]
    simp only
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (K_nonneg hb t)]
    exact mul_le_mul_of_nonneg_left (norm_term_le a 1 (y + t) le_rfl n) (K_nonneg hb t)
  have hint : ∀ n, Integrable (F n) := fun n =>
    Integrable.mono' ((integrable_K hb).mul_const _) (hmeas n) (ae_of_all _ (hbound n))
  have hsum : Summable fun n => ∫ t, ‖F n t‖ := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _)
      (fun n => ?_) (ha.mul_left π)
    rw [← integral_K hb, ← integral_mul_right]
    exact integral_mono (hint n).norm ((integrable_K hb).mul_const _) (hbound n)
  have hswap := integral_tsum_of_summable_integral_norm hint hsum
  have hterm : ∀ n, ∫ t, F n t
      = (π : ℂ) * (a n * halaszNPow n (((1 + b : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
    intro n
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      simp [hF]
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast h.ne'
    have hnR : (0 : ℝ) < n := by exact_mod_cast h
    have hlog : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    have hcpow : ∀ s : ℂ, halaszNPow n s = Complex.exp (-(s * (Real.log n : ℂ))) := by
      intro s
      rw [halaszNPow_eq_cpow h.ne', Complex.cpow_def_of_ne_zero hn0, ← Complex.natCast_log]
      congr 1
      ring
    have hP := exp_neg_abs_eq_integral hb (-(Real.log n))
    rw [abs_neg, abs_of_nonneg hlog] at hP
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hI : ∫ t : ℝ, (K b t : ℂ) * Complex.exp (((t * -Real.log n : ℝ) : ℂ) * Complex.I)
        = (π : ℂ) * (Real.exp (-(b * Real.log n)) : ℂ) := by
      rw [hP, ← mul_assoc, mul_inv_cancel₀ hπ, one_mul]
    have e : ∀ t : ℝ, F n t
        = (a n * halaszNPow n (((1 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) *
            ((K b t : ℂ) * Complex.exp (((t * -Real.log n : ℝ) : ℂ) * Complex.I)) := by
      intro t
      rw [hF]
      simp only
      have h1 : halaszNPow n (((1 : ℝ) : ℂ) + ((y + t : ℝ) : ℂ) * Complex.I)
          = halaszNPow n (((1 : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
              Complex.exp (((t * -Real.log n : ℝ) : ℂ) * Complex.I) := by
        rw [hcpow, hcpow, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [h1]
      ring
    rw [integral_congr_ae (ae_of_all _ e), integral_mul_left, hI]
    have h2 : halaszNPow n (((1 + b : ℝ) : ℂ) + (y : ℂ) * Complex.I)
        = halaszNPow n (((1 : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
            (Real.exp (-(b * Real.log n)) : ℂ) := by
      rw [hcpow, hcpow, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [h2]
    ring
  have hR : ∫ t : ℝ, (K b t : ℂ) *
        halaszGenDS a (((1 : ℝ) : ℂ) + ((y + t : ℝ) : ℂ) * Complex.I)
      = ∫ t : ℝ, ∑' n, F n t := by
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [hF, halaszGenDS]
    rw [tsum_mul_left]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [hR, ← hswap, tsum_congr hterm, tsum_mul_left, ← mul_assoc, inv_mul_cancel₀ hπ, one_mul]
  rfl

end MaximumPrinciple

open MaximumPrinciple

/-- **Montgomery's maximum principle** (Granville–Soundararajan, Lemma 2.2). -/
theorem halaszMaximumPrinciple : HalaszMaximumPrincipleStatement := by
  refine ⟨1, one_pos, fun a ha T α hT hα _ => ?_⟩
  set S := ∑' n : ℕ, ‖a n‖ / (n : ℝ) with hS
  set M := halaszSupNorm a 1 (2 * T) with hM
  have hS0 : 0 ≤ S := tsum_nonneg fun _ => by positivity
  have hM0 : 0 ≤ M := supNorm_nonneg _ _ _
  have hT0 : 0 < T := by linarith
  have hR : 0 ≤ M + 1 * (α / T) * S := by
    have : 0 ≤ α / T := div_nonneg hα hT0.le
    positivity
  unfold halaszSupNorm
  refine Real.iSup_le (fun y => Real.iSup_le (fun hy => ?_) hR) hR
  rcases eq_or_lt_of_le hα with h0 | hαpos
  · rw [← h0, add_zero]
    have hy2 : y ∈ Icc (-(2 * T)) (2 * T) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    refine (norm_genDS_le_supNorm ha le_rfl hy2).trans ?_
    simp [← hM]
  rw [genDS_eq_integral ha hαpos y]
  have hKi := integrable_K hαpos
  set g : ℝ → ℝ := fun t => M * K α t + S * (Icc (-T) T)ᶜ.indicator (K α) t with hg
  have hgi : Integrable g :=
    (hKi.const_mul M).add ((hKi.indicator measurableSet_Icc.compl).const_mul S)
  have hbound : ∀ t : ℝ, ‖(K α t : ℂ) *
      halaszGenDS a (((1 : ℝ) : ℂ) + ((y + t : ℝ) : ℂ) * Complex.I)‖ ≤ g t := by
    intro t
    have hK0 := K_nonneg hαpos t
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hK0, hg]
    simp only
    by_cases ht : t ∈ Icc (-T) T
    · rw [Set.indicator_of_not_mem (by simpa using ht), mul_zero, add_zero, mul_comm M]
      refine mul_le_mul_of_nonneg_left (norm_genDS_le_supNorm ha le_rfl ?_) hK0
      exact ⟨by linarith [hy.1, ht.1], by linarith [hy.2, ht.2]⟩
    · rw [Set.indicator_of_mem (by simpa using ht)]
      have h1 := mul_le_mul_of_nonneg_left (norm_genDS_le ha 1 (y + t) le_rfl) hK0
      have h2 : 0 ≤ M * K α t := mul_nonneg hM0 hK0
      rw [← hS] at h1
      linarith [mul_comm S (K α t)]
  have hle := norm_integral_le_of_norm_le hgi (ae_of_all _ hbound)
  have hgval : ∫ t, g t = M * π + S * ∫ t in (Icc (-T) T)ᶜ, K α t := by
    rw [hg, integral_add (hKi.const_mul M) ((hKi.indicator measurableSet_Icc.compl).const_mul S),
      integral_mul_left, integral_mul_left, integral_K hαpos,
      integral_indicator measurableSet_Icc.compl]
  have htail := integral_compl_K_le hαpos hT0
  rw [hgval] at hle
  have hπ : 0 < π := Real.pi_pos
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hπ.le, inv_mul_le_iff₀ hπ]
  refine hle.trans ?_
  have h3 : S * ∫ t in (Icc (-T) T)ᶜ, K α t ≤ S * (2 * α / T) :=
    mul_le_mul_of_nonneg_left htail hS0
  have h4 : S * (2 * α / T) ≤ π * (α / T) * S := by
    have h5 : 2 * α / T ≤ π * (α / T) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right Real.two_le_pi (div_nonneg hα hT0.le)
    rw [mul_comm S]
    exact mul_le_mul_of_nonneg_right h5 hS0
  have e : π * (M + 1 * (α / T) * S) = M * π + π * (α / T) * S := by ring
  rw [e]
  linarith

end ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux
