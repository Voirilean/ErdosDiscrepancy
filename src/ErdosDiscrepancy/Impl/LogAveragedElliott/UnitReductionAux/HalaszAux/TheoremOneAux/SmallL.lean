import Mathlib
import ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux.KeyProposition
import ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux.TheoremOneAux.IntegralBounds
import ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux.TheoremOneAux.PointwiseBounds

/-!
# Granville–Soundararajan, Theorem 1 in the range `L ≤ 1`

`L = ‖F(1)‖ / log x`.  The integral of Proposition 1 is split at `α₀ = 1 / (L log x)`
(Granville–Soundararajan §4, (4.3)–(4.4)).  Since `‖F(1)‖ ≥ 1`, the split point always lies
in `[0, 1]`.
-/

noncomputable section

open scoped Classical BigOperators
open MeasureTheory Set Filter

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux

open DerivativeMeanSquare

/-- Granville–Soundararajan, Theorem 1, when `L = ‖F(1)‖ / log x ≤ 1`. -/
def HalaszTheoremOneSmallLStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ f : ℕ → ℝ, IsMultiplicativeReal f →
    (∀ n : ℕ, 1 ≤ n → 0 ≤ f n ∧ f n ≤ 1) →
    ∀ x T : ℝ, 3 ≤ x → 1 ≤ T →
      let L : ℝ := ‖halaszEulerProduct (fun n => (f n : ℂ)) x 1‖ / Real.log x
      L ≤ 1 →
      (1 / x) * |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n| ≤
        L * (Real.log (Real.exp Real.eulerMascheroniConstant / L) + 12 / 7)
          + C * (1 / T + Real.log (Real.log x) / Real.log x)

/-! ### The norm of the Euler product on the real axis -/

private def gsG (f : ℕ → ℝ) (x α : ℝ) : ℝ :=
  ∑' n : ℕ, ‖Ft f x n‖ * (n : ℝ) ^ (-(1 + max α 0))

private theorem Ft_zero (f : ℕ → ℝ) (x : ℝ) : Ft f x 0 = 0 := by
  simp [Ft, halaszTruncatedFunction, truncatedBy]

private theorem Ft_one (f : ℕ → ℝ) (x : ℝ) : Ft f x 1 = 1 := by
  simp [Ft, halaszTruncatedFunction, truncatedBy]

private theorem Ft_eq_coe {f : ℕ → ℝ} (hf : ∀ n : ℕ, 1 ≤ n → 0 ≤ f n ∧ f n ≤ 1)
    (x : ℝ) (n : ℕ) : Ft f x n = ((‖Ft f x n‖ : ℝ) : ℂ) := by
  have h : ∃ r : ℝ, 0 ≤ r ∧ Ft f x n = (r : ℂ) := by
    unfold Ft halaszTruncatedFunction truncatedBy
    split_ifs with h0 h1
    · exact ⟨0, le_rfl, by simp⟩
    · refine ⟨∏ p ∈ n.primeFactors, f (p ^ n.factorization p), ?_, by push_cast; rfl⟩
      refine Finset.prod_nonneg fun p hp => (hf _ ?_).1
      exact Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos
    · exact ⟨0, le_rfl, by simp⟩
  obtain ⟨r, hr, he⟩ := h
  rw [he, Complex.norm_real, Real.norm_of_nonneg hr]

private theorem gs_term_le {f : ℕ → ℝ} (hf : ∀ n : ℕ, 1 ≤ n → 0 ≤ f n ∧ f n ≤ 1)
    (x : ℝ) {α : ℝ} (hα : 0 ≤ α) (n : ℕ) :
    ‖Ft f x n‖ * (n : ℝ) ^ (-(1 + α)) ≤ W x n * (n : ℝ) ^ (-(1 : ℝ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Ft_zero, norm_zero, zero_mul]
    exact mul_nonneg (W_nonneg x 0) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · exact mul_le_mul (norm_Ft_le_W hf x n)
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _) (W_nonneg x n)

private theorem gs_summable {f : ℕ → ℝ} (hf : ∀ n : ℕ, 1 ≤ n → 0 ≤ f n ∧ f n ≤ 1)
    (x : ℝ) {α : ℝ} (hα : 0 ≤ α) :
    Summable (fun n : ℕ => ‖Ft f x n‖ * (n : ℝ) ^ (-(1 + α))) :=
  Summable.of_nonneg_of_le
    (fun n => mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    (gs_term_le hf x hα) (summable_W x 1 one_pos)

private theorem norm_F_eq_gsG {f : ℕ → ℝ} (hf : ∀ n : ℕ, 1 ≤ n → 0 ≤ f n ∧ f n ≤ 1)
    (x : ℝ) {α : ℝ} (hα : 0 ≤ α) :
    ‖halaszEulerProduct (fun n => (f n : ℂ)) x ((1 + α : ℝ) : ℂ)‖ = gsG f x α := by
  have hf' : ∀ n : ℕ, 1 ≤ n → ‖(f n : ℂ)‖ ≤ 1 := by
    intro n hn
    rw [Complex.norm_real, Real.norm_of_nonneg (hf n hn).1]
    exact (hf n hn).2
  rw [halaszEulerProduct_eq_dirichletSeries hf' x (s := ((1 + α : ℝ) : ℂ))
    (by rw [Complex.ofReal_re]; linarith)]
  unfold halaszDirichletSeries halaszGenDS gsG
  rw [max_eq_left hα]
  have hterm : ∀ n : ℕ,
      halaszTruncatedFunction (fun k => (f k : ℂ)) x n * halaszNPow n ((1 + α : ℝ) : ℂ)
        = ((‖Ft f x n‖ * (n : ℝ) ^ (-(1 + α)) : ℝ) : ℂ) := by
    intro n
    change Ft f x n * _ = _
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [halaszNPow_zero, mul_zero, Ft_zero, norm_zero, zero_mul, Complex.ofReal_zero]
    · have hpow : halaszNPow n ((1 + α : ℝ) : ℂ) = (((n : ℝ) ^ (-(1 + α)) : ℝ) : ℂ) := by
        rw [halaszNPow_eq_cpow hn.ne', Complex.ofReal_cpow (Nat.cast_nonneg n),
          Complex.ofReal_natCast, Complex.ofReal_neg]
      rw [hpow, Complex.ofReal_mul, ← Ft_eq_coe hf x n]
  rw [tsum_congr hterm, ← Complex.ofReal_tsum, Complex.norm_real,
    Real.norm_of_nonneg (tsum_nonneg fun n =>
      mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))]

private theorem continuous_gsG {f : ℕ → ℝ} (hf : ∀ n : ℕ, 1 ≤ n → 0 ≤ f n ∧ f n ≤ 1)
    (x : ℝ) : Continuous (gsG f x) := by
  unfold gsG
  refine continuous_tsum (fun n => ?_) (summable_W x 1 one_pos) fun n α => ?_
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Ft_zero, norm_zero, zero_mul]
      exact continuous_const
    · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
      exact continuous_const.mul (continuous_const.rpow
        (continuous_const.add (continuous_id.max continuous_const)).neg fun _ => Or.inl hn0)
  · rw [Real.norm_of_nonneg
      (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))]
    exact gs_term_le hf x (le_max_right _ _) n

private theorem gsG_nonneg (f : ℕ → ℝ) (x α : ℝ) : 0 ≤ gsG f x α :=
  tsum_nonneg fun _ => mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

private theorem gsG_le_zero {f : ℕ → ℝ} (hf : ∀ n : ℕ, 1 ≤ n → 0 ≤ f n ∧ f n ≤ 1)
    (x α : ℝ) : gsG f x α ≤ gsG f x 0 := by
  unfold gsG
  rw [max_self]
  refine tsum_le_tsum (fun n => ?_) (gs_summable hf x (le_max_right _ _))
    (gs_summable hf x le_rfl)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Ft_zero, norm_zero, zero_mul, zero_mul]
  · refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
      (by linarith [le_max_right α 0])

private theorem one_le_gsG_zero {f : ℕ → ℝ} (hf : ∀ n : ℕ, 1 ≤ n → 0 ≤ f n ∧ f n ≤ 1)
    (x : ℝ) : 1 ≤ gsG f x 0 := by
  unfold gsG
  rw [max_self]
  have h := le_tsum (gs_summable hf x le_rfl) 1 fun n _ =>
    mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  simpa [Ft_one] using h

/-! ### The kernel and the two exponential integrals -/

private def gsP (x α : ℝ) : ℝ := (1 - x ^ (-(2 * α))) / (2 * α)

private theorem gs_rpow_eq {x : ℝ} (hx : 0 < x) (α : ℝ) :
    x ^ (-(2 * α)) = Real.exp (-(2 * Real.log x * α)) := by
  rw [Real.rpow_def_of_pos hx]
  congr 1
  ring

private theorem gsP_bounds {x α : ℝ} (hx : 1 ≤ x) (hα : 0 ≤ α) :
    0 ≤ gsP x α ∧ gsP x α ≤ Real.log x ∧ α * gsP x α ≤ 1 / 2 := by
  have hx0 : 0 < x := by linarith
  have hl : 0 ≤ Real.log x := Real.log_nonneg hx
  have he : x ^ (-(2 * α)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith)
  have he0 : 0 ≤ x ^ (-(2 * α)) := Real.rpow_nonneg hx0.le _
  have hlow : 1 - 2 * Real.log x * α ≤ x ^ (-(2 * α)) := by
    rw [gs_rpow_eq hx0]
    have h := Real.add_one_le_exp (-(2 * Real.log x * α))
    linarith
  unfold gsP
  rcases hα.eq_or_lt with h | h
  · subst h
    simp [hl]
  · refine ⟨div_nonneg (by linarith) (by linarith), ?_, ?_⟩
    · rw [div_le_iff₀ (by linarith)]
      nlinarith
    · have heq : α * ((1 - x ^ (-(2 * α))) / (2 * α)) = (1 - x ^ (-(2 * α))) / 2 := by
        field_simp
        ring
      rw [heq]
      linarith

private theorem measurable_gsP {x : ℝ} (hx : 0 < x) : Measurable (gsP x) := by
  have hc : Continuous fun α : ℝ => x ^ (-(2 * α)) :=
    continuous_const.rpow (continuous_const.mul continuous_id).neg fun _ => Or.inl hx.ne'
  unfold gsP
  exact (continuous_const.sub hc).measurable.div (continuous_const.mul continuous_id).measurable

private theorem integral_gsP_first {x α₀ : ℝ} (hx : 1 < x) :
    ∫ α in (0 : ℝ)..α₀, gsP x α = gsEin (2 * Real.log x * α₀) / 2 := by
  have hx0 : 0 < x := by linarith
  have hl : 0 < Real.log x := Real.log_pos hx
  have hpt : ∀ α : ℝ, gsP x α
      = Real.log x * ((1 - Real.exp (-(2 * Real.log x * α))) / (2 * Real.log x * α)) := by
    intro α
    unfold gsP
    rw [gs_rpow_eq hx0]
    rcases eq_or_ne α 0 with h | h
    · subst h
      simp
    · field_simp
      ring
  simp only [hpt]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun y => (1 - Real.exp (-y)) / y)
      (by positivity : 2 * Real.log x ≠ 0), mul_zero, smul_eq_mul]
  unfold gsEin
  field_simp
  ring

private theorem integral_gsP_second {x α₀ : ℝ} (hx : 1 < x) (hα₀ : 0 < α₀) (h1 : α₀ ≤ 1) :
    ∫ α in α₀..1, gsP x α / α
      = Real.log x * ∫ y in (2 * Real.log x * α₀)..(2 * Real.log x),
          (1 - Real.exp (-y)) / y ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hl : 0 < Real.log x := Real.log_pos hx
  have hpt : ∀ α ∈ uIcc α₀ 1, gsP x α / α
      = 2 * Real.log x ^ 2 *
          ((1 - Real.exp (-(2 * Real.log x * α))) / (2 * Real.log x * α) ^ 2) := by
    intro α hα
    rw [uIcc_of_le h1] at hα
    have h : α ≠ 0 := (lt_of_lt_of_le hα₀ hα.1).ne'
    unfold gsP
    rw [gs_rpow_eq hx0]
    field_simp
    ring
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun y => (1 - Real.exp (-y)) / y ^ 2)
      (by positivity : 2 * Real.log x ≠ 0), mul_one, smul_eq_mul]
  field_simp
  ring

private theorem integrable_exp_div {a : ℝ} (ha : 0 < a) (k : ℕ) :
    IntegrableOn (fun y : ℝ => Real.exp (-y) / y ^ k) (Ioi a) := by
  have hexp : IntegrableOn (fun y : ℝ => Real.exp (-y)) (Ioi a) := by
    simpa [neg_mul, one_mul] using exp_neg_integrableOn_Ioi a (zero_lt_one' ℝ)
  refine Integrable.mono' (hexp.div_const (a ^ k)) ?_ ?_
  · exact ((Real.measurable_exp.comp measurable_neg).div
      (measurable_id.pow_const k)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy' : a < y := hy
    have hy0 : 0 < y := ha.trans hy'
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le (pow_pos ha k)
      (pow_le_pow_left₀ ha.le hy'.le k)

private theorem integral_tail_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ y in a..b, (1 - Real.exp (-y)) / y ^ 2
      ≤ 1 / a - ∫ y in Ioi a, Real.exp (-y) / y ^ 2 := by
  have hpow : ∀ y ∈ Ioi a, y ^ (-2 : ℝ) = 1 / y ^ 2 := by
    intro y hy
    have hy0 : 0 < y := ha.trans hy
    rw [Real.rpow_neg hy0.le, one_div]
    norm_num
  have h1 : IntegrableOn (fun y : ℝ => 1 / y ^ 2) (Ioi a) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) ha).congr_fun hpow
      measurableSet_Ioi
  have h2 := integrable_exp_div ha 2
  have hg : IntegrableOn (fun y : ℝ => (1 - Real.exp (-y)) / y ^ 2) (Ioi a) := by
    refine (h1.sub h2).congr (Eventually.of_forall fun y => ?_)
    simp only [Pi.sub_apply]
    ring
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi a)] fun y : ℝ => (1 - Real.exp (-y)) / y ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy0 : 0 < y := ha.trans hy
    have he : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    exact div_nonneg (by linarith) (by positivity)
  have hfull : ∫ y in Ioi a, (1 - Real.exp (-y)) / y ^ 2
      = 1 / a - ∫ y in Ioi a, Real.exp (-y) / y ^ 2 := by
    have h3 : ∫ y in Ioi a, 1 / y ^ 2 = 1 / a := by
      rw [← setIntegral_congr_fun measurableSet_Ioi hpow,
        integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) ha]
      have h4 : (-2 : ℝ) + 1 = -1 := by norm_num
      rw [h4, Real.rpow_neg_one]
      ring
    rw [← h3, ← integral_sub h1 h2]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
    ring
  rw [← hfull, intervalIntegral.integral_of_le hab]
  exact setIntegral_mono_set hg hnn (Eventually.of_forall fun y hy => hy.1)

/-! ### Theorem 1 -/

set_option maxHeartbeats 1000000 in
/-- Granville–Soundararajan, Theorem 1, in the range `L ≤ 1`. -/
theorem halaszTheoremOneSmallL : HalaszTheoremOneSmallLStatement := by
  obtain ⟨C1, hC1, hkey⟩ := halaszKeyProposition
  obtain ⟨C2, hC2, h42⟩ := gs_norm_eulerProduct_le_one_add
  refine ⟨C1 + C2 + 1, by positivity, ?_⟩
  intro f hfm hf x T hx hT L hL1
  have hx0 : (0 : ℝ) < x := by linarith
  have hx1 : (1 : ℝ) < x := by linarith
  have hlx : 1 < Real.log x := by
    rw [Real.lt_log_iff_exp_lt hx0]
    linarith [Real.exp_one_lt_d9]
  have hlx0 : 0 < Real.log x := by linarith
  have hF1 : ‖halaszEulerProduct (fun n => (f n : ℂ)) x 1‖ = gsG f x 0 := by
    have h := norm_F_eq_gsG hf x (le_refl (0 : ℝ))
    rwa [add_zero, Complex.ofReal_one] at h
  have hLlog : L * Real.log x = gsG f x 0 := by
    show ‖halaszEulerProduct (fun n => (f n : ℂ)) x 1‖ / Real.log x * Real.log x = _
    rw [div_mul_cancel₀ _ hlx0.ne', hF1]
  have hLlog1 : 1 ≤ L * Real.log x := hLlog ▸ one_le_gsG_zero hf x
  have hL0 : 0 < L := by
    by_contra h
    have h' := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hlx0.le
    linarith
  set α₀ : ℝ := 1 / (L * Real.log x) with hα₀def
  have hα₀ : 0 < α₀ := by positivity
  have hα₀1 : α₀ ≤ 1 := by
    rw [hα₀def, div_le_one (by linarith)]
    exact hLlog1
  have h2L : 2 * Real.log x * α₀ = 2 / L := by
    rw [hα₀def]
    field_simp
    ring
  have h2L0 : 0 < 2 / L := by positivity
  have h2Lle : 2 / L ≤ 2 * Real.log x := by
    rw [div_le_iff₀ hL0]
    nlinarith
  -- integrability
  have hPint : IntervalIntegrable (gsP x) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine Integrable.mono' (integrable_const (Real.log x))
      (measurable_gsP hx0).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with α hα
    have h := gsP_bounds hx1.le hα.1.le
    rw [Real.norm_of_nonneg h.1]
    exact h.2.1
  have hQint : IntervalIntegrable (fun α => gsP x α * gsG f x α) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine Integrable.mono' (integrable_const (Real.log x * gsG f x 0))
      ((measurable_gsP hx0).mul (continuous_gsG hf x).measurable).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with α hα
    have h := gsP_bounds hx1.le hα.1.le
    rw [Real.norm_of_nonneg (mul_nonneg h.1 (gsG_nonneg f x α))]
    exact mul_le_mul h.2.1 (gsG_le_zero hf x α) (gsG_nonneg f x α) hlx0.le
  have hsub1 : uIcc (0 : ℝ) α₀ ⊆ uIcc 0 1 := by
    rw [uIcc_of_le hα₀.le, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl hα₀1
  have hsub2 : uIcc α₀ 1 ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le hα₀1, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc hα₀.le le_rfl
  -- first range
  have hA : ∫ α in (0 : ℝ)..α₀, gsP x α * gsG f x α
      ≤ gsG f x 0 * (gsEin (2 / L) / 2) + C2 * Real.log x / (2 * T) * α₀ := by
    have hR : IntervalIntegrable
        (fun α => gsP x α * gsG f x 0 + C2 * Real.log x / (2 * T)) volume 0 α₀ :=
      ((hPint.mono_set hsub1).mul_const _).add intervalIntegrable_const
    have h := intervalIntegral.integral_mono_on hα₀.le (hQint.mono_set hsub1) hR
      fun α hα => by
        have hα0 : 0 ≤ α := hα.1
        have hP := gsP_bounds hx1.le hα0
        have hG := h42 f hf x T α hx hT hα0 (le_trans hα.2 hα₀1)
        rw [norm_F_eq_gsG hf x hα0, hF1] at hG
        have h1 := mul_le_mul_of_nonneg_left hG hP.1
        have h2 : C2 * Real.log x / T * (α * gsP x α) ≤ C2 * Real.log x / T * (1 / 2) :=
          mul_le_mul_of_nonneg_left hP.2.2 (by positivity)
        have h3 : gsP x α * (gsG f x 0 + C2 * (α / T) * Real.log x)
            = gsP x α * gsG f x 0 + C2 * Real.log x / T * (α * gsP x α) := by ring
        have h4 : C2 * Real.log x / T * (1 / 2) = C2 * Real.log x / (2 * T) := by ring
        linarith
    rw [intervalIntegral.integral_add ((hPint.mono_set hsub1).mul_const _)
      intervalIntegrable_const, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, integral_gsP_first hx1, h2L] at h
    linarith
  -- second range
  have hB : ∫ α in α₀..1, gsP x α * gsG f x α
      ≤ Real.log x * (L / 2 - ∫ y in Ioi (2 / L), Real.exp (-y) / y ^ 2)
        + Real.log (L * Real.log x) / 2 := by
    have hcontP : ContinuousOn (gsP x) (uIcc α₀ 1) := by
      rw [uIcc_of_le hα₀1]
      have hc : Continuous fun α : ℝ => x ^ (-(2 * α)) :=
        continuous_const.rpow (continuous_const.mul continuous_id).neg fun _ => Or.inl hx0.ne'
      unfold gsP
      refine (continuous_const.sub hc).continuousOn.div
        (continuous_const.mul continuous_id).continuousOn fun α hα => ?_
      have : 0 < α := lt_of_lt_of_le hα₀ hα.1
      exact mul_ne_zero two_ne_zero this.ne'
    have hPdiv : IntervalIntegrable (fun α => gsP x α / α) volume α₀ 1 := by
      refine (hcontP.div continuousOn_id fun α hα => ?_).intervalIntegrable
      rw [uIcc_of_le hα₀1] at hα
      exact (lt_of_lt_of_le hα₀ hα.1).ne'
    have hinv : IntervalIntegrable (fun α : ℝ => (1 / 2 : ℝ) * α⁻¹) volume α₀ 1 := by
      refine (continuousOn_const.mul (continuousOn_inv₀.mono fun α hα => ?_)).intervalIntegrable
      rw [uIcc_of_le hα₀1] at hα
      exact (lt_of_lt_of_le hα₀ hα.1).ne'
    have h := intervalIntegral.integral_mono_on hα₀1 (hQint.mono_set hsub2)
      (hPdiv.add (hPint.mono_set hsub2)) fun α hα => by
        have hα0 : 0 < α := lt_of_lt_of_le hα₀ hα.1
        have hP := gsP_bounds hx1.le hα0.le
        have hG := gs_norm_eulerProduct_le hf x hα0
        rw [norm_F_eq_gsG hf x hα0.le] at hG
        have h1 := mul_le_mul_of_nonneg_left hG hP.1
        have h2 : gsP x α * (1 + 1 / α) = gsP x α / α + gsP x α := by ring
        linarith
    have hPle : ∫ α in α₀..1, gsP x α ≤ Real.log (L * Real.log x) / 2 := by
      have h' := intervalIntegral.integral_mono_on hα₀1 (hPint.mono_set hsub2) hinv
        fun α hα => by
          have hα0 : 0 < α := lt_of_lt_of_le hα₀ hα.1
          unfold gsP
          rw [div_le_iff₀ (by linarith)]
          have h2 : (1 / 2 : ℝ) * α⁻¹ * (2 * α) = 1 := by
            field_simp
          rw [h2]
          have := Real.rpow_nonneg hx0.le (-(2 * α))
          linarith
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hα₀ one_pos] at h'
      have h3 : (1 : ℝ) / α₀ = L * Real.log x := by
        rw [hα₀def, one_div_one_div]
      rw [h3] at h'
      linarith
    have htail := integral_tail_le h2L0 h2Lle
    have h5 : (1 : ℝ) / (2 / L) = L / 2 := one_div_div _ _
    rw [h5] at htail
    have h6 := mul_le_mul_of_nonneg_left htail hlx0.le
    rw [intervalIntegral.integral_add hPdiv (hPint.mono_set hsub2),
      integral_gsP_second hx1 hα₀ hα₀1, h2L] at h
    linarith
  -- combine
  have hI : ∫ α in (0 : ℝ)..1, ((1 - x ^ (-(2 * α))) / (2 * α))
        * ‖halaszEulerProduct (fun n => (f n : ℂ)) x ((1 + α : ℝ) : ℂ)‖
      = (∫ α in (0 : ℝ)..α₀, gsP x α * gsG f x α) + ∫ α in α₀..1, gsP x α * gsG f x α := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hQint.mono_set hsub1)
      (hQint.mono_set hsub2)]
    refine intervalIntegral.integral_congr fun α hα => ?_
    rw [uIcc_of_le zero_le_one] at hα
    simp only [norm_F_eq_gsG hf x hα.1, gsP]
  have hk := hkey f hfm hf x T hx hT
  rw [hI] at hk
  set J : ℝ := ∫ y in Ioi (2 / L), Real.exp (-y) / y ^ 2 with hJ
  have hmain : (2 / Real.log x) * ((∫ α in (0 : ℝ)..α₀, gsP x α * gsG f x α)
        + ∫ α in α₀..1, gsP x α * gsG f x α)
      ≤ L * gsEin (2 / L) + L - 2 * J + C2 * α₀ / T
        + Real.log (L * Real.log x) / Real.log x := by
    have h := mul_le_mul_of_nonneg_left (add_le_add hA hB)
      (show 0 ≤ 2 / Real.log x by positivity)
    refine le_trans h (le_of_eq ?_)
    rw [← hLlog]
    field_simp
    ring
  have htail : L * gsE1 (2 / L) - 2 * J ≤ L / (8 * Real.exp 2) := by
    have h1 : IntegrableOn (fun y : ℝ => Real.exp (-y) / y) (Ioi (2 / L)) := by
      simpa using integrable_exp_div h2L0 1
    have h2 := integrable_exp_div h2L0 2
    have heq : L * (∫ y in Ioi (2 / L), Real.exp (-y) / y * (1 - 2 / (L * y)))
        = L * gsE1 (2 / L) - 2 * J := by
      unfold gsE1
      rw [hJ, ← integral_mul_left, ← integral_mul_left, ← integral_mul_left,
        ← integral_sub (h1.const_mul L) (h2.const_mul 2)]
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
      have hy0 : y ≠ 0 := (h2L0.trans hy).ne'
      have hL' : L ≠ 0 := hL0.ne'
      field_simp
      ring
    rw [← heq]
    exact gsTail_le hL0 hL1
  have hEin := gsEin_eq h2L0
  have hlog2L : Real.log (2 / L) = Real.log 2 - Real.log L :=
    Real.log_div two_ne_zero hL0.ne'
  have hfinal : L * gsEin (2 / L) + L - 2 * J
      ≤ L * (Real.log (Real.exp Real.eulerMascheroniConstant / L) + 12 / 7) := by
    have hlogd : Real.log (Real.exp Real.eulerMascheroniConstant / L)
        = Real.eulerMascheroniConstant - Real.log L := by
      rw [Real.log_div (Real.exp_ne_zero _) hL0.ne', Real.log_exp]
    have hnum := mul_le_mul_of_nonneg_left gs_numeric hL0.le
    have h8 : L * (1 + Real.log 2 + 1 / (8 * Real.exp 2))
        = L + L * Real.log 2 + L / (8 * Real.exp 2) := by ring
    rw [hlogd, hEin, hlog2L]
    have h9 : L * (Real.log 2 - Real.log L + Real.eulerMascheroniConstant + gsE1 (2 / L))
        = L * Real.log 2 - L * Real.log L + L * Real.eulerMascheroniConstant
          + L * gsE1 (2 / L) := by ring
    have h10 : L * (Real.eulerMascheroniConstant - Real.log L + 12 / 7)
        = L * Real.eulerMascheroniConstant - L * Real.log L + L * (12 / 7) := by ring
    rw [h9, h10]
    linarith
  have hC2T : C2 * α₀ / T ≤ C2 * (1 / T) := by
    rw [mul_one_div C2 T]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hC2.le hα₀1) (show (0 : ℝ) ≤ T by linarith)
  have hLL : Real.log (L * Real.log x) / Real.log x
      ≤ Real.log (Real.log x) / Real.log x := by
    refine div_le_div_of_nonneg_right (Real.log_le_log (by linarith) ?_) hlx0.le
    exact mul_le_of_le_one_left hlx0.le hL1
  have hLLnn : 0 ≤ Real.log (Real.log x) / Real.log x :=
    div_nonneg (Real.log_nonneg hlx.le) hlx0.le
  have hTnn : (0 : ℝ) ≤ 1 / T := by positivity
  have hend : (C1 + C2 + 1) * (1 / T + Real.log (Real.log x) / Real.log x)
      = C1 * (1 / T + Real.log (Real.log x) / Real.log x) + C2 * (1 / T)
        + Real.log (Real.log x) / Real.log x
        + (1 / T + C2 * (Real.log (Real.log x) / Real.log x)) := by ring
  have hextra : 0 ≤ 1 / T + C2 * (Real.log (Real.log x) / Real.log x) :=
    add_nonneg hTnn (mul_nonneg hC2.le hLLnn)
  linarith

end ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux
