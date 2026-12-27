import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.Defs

noncomputable section

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-! ## Ford Lemma 4.3: maximum bound for `E_j`

This module proves `VKLemma43Statement`, corresponding to Lemma 4.3 (pp. 38–40) of
Kevin Ford, *Vinogradov's integral and bounds for the Riemann zeta function*,
Proc. London Math. Soc. (3) 85 (2002), 565–633 (arXiv:1910.08209).
-/

/-- Ford Lemma 4.3 (p. 38): upper bound for `E_j` over `2 ≤ j ≤ L` in terms of
`x = 4 log k / (A η α)`. -/
def VKLemma43Statement : Prop :=
  ∀ (k h L : ℕ) (η P A : ℝ),
    2 ≤ h → 2 ≤ k → 1 ≤ P → 0 < η → 0 < A → Real.log P ≥ A →
    4 * Real.log (k : ℝ) / (A * η * VKAlpha h) < 1 →
    ∀ j : ℕ, 2 ≤ j → j ≤ L →
      VKE k h L j η P ≤
        (4 * Real.log (k : ℝ) / η) *
          (1 + (h : ℝ) * (1 +
            (1 - 4 * Real.log (k : ℝ) / (A * η * VKAlpha h)) *
              Real.log (1 - 4 * Real.log (k : ℝ) / (A * η * VKAlpha h)) /
              (4 * Real.log (k : ℝ) / (A * η * VKAlpha h))))

private lemma two_mul_log_le_sub_inv {t : ℝ} (ht : 1 ≤ t) :
    2 * Real.log t ≤ t - t⁻¹ := by
  let f : ℝ → ℝ := fun u => u - u⁻¹ - 2 * Real.log u
  have hderiv : ∀ u ∈ Set.Ici (1 : ℝ), HasDerivAt f (1 + u⁻¹ ^ 2 - 2 * u⁻¹) u := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
    have h1 : HasDerivAt (fun x : ℝ => x) 1 u := hasDerivAt_id u
    have h2 : HasDerivAt (fun x : ℝ => x⁻¹) (-(u ^ 2)⁻¹) u := hasDerivAt_inv hu_pos.ne'
    have h3 : HasDerivAt (fun x : ℝ => 2 * Real.log x) (2 * u⁻¹) u :=
      (Real.hasDerivAt_log hu_pos.ne').const_mul 2
    have hsub := (h1.sub h2).sub h3
    convert hsub using 1
    field_simp [hu_pos.ne']
  have hmono : MonotoneOn f (Set.Ici (1 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici (1 : ℝ))
    · exact fun u hu => (hderiv u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [(hderiv u (interior_subset hu)).deriv]
      have hsq : 1 + u⁻¹ ^ 2 - 2 * u⁻¹ = (1 - u⁻¹) ^ 2 := by ring
      rw [hsq]
      exact sq_nonneg _
  have hle : f 1 ≤ f t := hmono (Set.left_mem_Ici) ht ht
  have hf1 : f 1 = 0 := by simp [f]
  dsimp only [f] at hle hf1
  linarith

private lemma log_P_coeff_nonneg {h j : ℕ} (hh : 2 ≤ h) (hj : 2 ≤ j) :
    0 ≤ (j : ℝ) - ((j : ℝ) - 1) / (h : ℝ) - (h : ℝ) + (h : ℝ) * VKAlpha h ^ (j : ℝ) := by
  have hpos : 0 < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
  have hα_pos : 0 < VKAlpha h := VKAlpha_pos hh
  have hα_lt : VKAlpha h < 1 := VKAlpha_lt_one hh
  induction j, hj using Nat.le_induction with
  | base =>
    rw [show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num, Real.rpow_two]
    unfold VKAlpha
    have hne : (h : ℝ) ≠ 0 := hpos.ne'
    have hzero :
        (2 : ℝ) - ((2 : ℝ) - 1) / (h : ℝ) - (h : ℝ) + (h : ℝ) * (1 - 1 / (h : ℝ)) ^ 2 = 0 := by
      field_simp [hne]
      ring
    linarith
  | succ m hm ih =>
    have hstep :
        (((m + 1 : ℕ) : ℝ) - (((m + 1 : ℕ) : ℝ) - 1) / (h : ℝ) - (h : ℝ) +
          (h : ℝ) * VKAlpha h ^ ((m + 1 : ℕ) : ℝ)) -
        ((m : ℝ) - ((m : ℝ) - 1) / (h : ℝ) - (h : ℝ) +
          (h : ℝ) * VKAlpha h ^ (m : ℝ)) =
        VKAlpha h * (1 - VKAlpha h ^ (m - 1)) := by
      rw [Real.rpow_natCast, Real.rpow_natCast]
      have hm1 : m = (m - 1) + 1 := by omega
      have hpow : VKAlpha h ^ m = VKAlpha h * VKAlpha h ^ (m - 1) := by
        conv_lhs => rw [hm1]
        rw [pow_succ']
      have hpow1 : VKAlpha h ^ (m + 1) = VKAlpha h * VKAlpha h ^ m := pow_succ' _ _
      rw [hpow1, hpow]
      push_cast
      unfold VKAlpha
      have hne : (h : ℝ) ≠ 0 := hpos.ne'
      field_simp [hne]
      ring
    have hpow_le : VKAlpha h ^ (m - 1) ≤ 1 := pow_le_one₀ hα_pos.le hα_lt.le
    have hdiff_nonneg : 0 ≤ VKAlpha h * (1 - VKAlpha h ^ (m - 1)) :=
      mul_nonneg hα_pos.le (sub_nonneg.mpr hpow_le)
    linarith

private lemma one_sub_mul_log_ge_neg {x : ℝ} (hx : x < 1) :
    -x ≤ (1 - x) * Real.log (1 - x) := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx
  have hlog : Real.log (1 / (1 - x)) ≤ 1 / (1 - x) - 1 :=
    Real.log_le_sub_one_of_pos (one_div_pos.mpr h1x)
  rw [one_div, Real.log_inv] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog h1x.le
  have hcancel : (1 - x) * ((1 - x)⁻¹ - 1) = x := by
    field_simp [h1x.ne']
  linarith

private lemma neg_h_log_alpha_sq_mul_alpha_le_one {h : ℕ} (hh : 2 ≤ h) :
    (-(h : ℝ) * Real.log (VKAlpha h)) ^ 2 * VKAlpha h ≤ 1 := by
  have hpos : 0 < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
  have hα_pos : 0 < VKAlpha h := VKAlpha_pos hh
  have hα_lt : VKAlpha h < 1 := VKAlpha_lt_one hh
  set α := VKAlpha h
  set c := -(h : ℝ) * Real.log α
  have hc_pos : 0 < c := by
    have hlog_neg : Real.log α < 0 := Real.log_neg hα_pos hα_lt
    exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr hpos) hlog_neg
  set t := Real.sqrt (1 / α)
  have h1_le_invα : 1 ≤ 1 / α := (one_le_div hα_pos).mpr hα_lt.le
  have ht_ge_one : 1 ≤ t := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt h1_le_invα
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_ge_one
  have ht_sq : t ^ 2 = 1 / α := Real.sq_sqrt (one_div_nonneg.mpr hα_pos.le)
  have hlog_t : 2 * Real.log t = c / (h : ℝ) := by
    have h1 : Real.log (t ^ 2) = 2 * Real.log t := by
      rw [Real.log_pow]
      norm_num
    rw [← h1, ht_sq, one_div, Real.log_inv]
    dsimp only [c]
    field_simp [hpos.ne']
    ring
  have hsub_t : t - t⁻¹ = 1 / ((h : ℝ) * Real.sqrt α) := by
    have hα_def : 1 - α = 1 / (h : ℝ) := by
      dsimp only [α, VKAlpha]
      ring
    have htsq_sub : t ^ 2 - 1 = 1 / ((h : ℝ) * α) := by
      rw [ht_sq]
      have hne_α : α ≠ 0 := hα_pos.ne'
      have hne_h : (h : ℝ) ≠ 0 := hpos.ne'
      calc
        1 / α - 1 = (1 - α) / α := by field_simp [hne_α]
        _ = (1 / (h : ℝ)) / α := by rw [hα_def]
        _ = 1 / ((h : ℝ) * α) := by field_simp [hne_h, hne_α]
    have hsqrt_inv : t = 1 / Real.sqrt α := by
      dsimp only [t]
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
    have hsqrt_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα_pos
    have hsqrt_sq : Real.sqrt α * Real.sqrt α = α := Real.mul_self_sqrt hα_pos.le
    calc
      t - t⁻¹ = (t ^ 2 - 1) / t := by
        field_simp [ht_pos.ne']
        ring
      _ = (1 / ((h : ℝ) * α)) / (1 / Real.sqrt α) := by rw [htsq_sub, hsqrt_inv]
      _ = (1 / ((h : ℝ) * (Real.sqrt α * Real.sqrt α))) / (1 / Real.sqrt α) := by rw [hsqrt_sq]
      _ = 1 / ((h : ℝ) * Real.sqrt α) := by
        field_simp [hpos.ne', hsqrt_pos.ne']
        have hmul_sq : Real.sqrt α * ((h : ℝ) * Real.sqrt α) = (h : ℝ) * (Real.sqrt α * Real.sqrt α) := by ring
        rw [hmul_sq, hsqrt_sq]
  have hineq := two_mul_log_le_sub_inv ht_ge_one
  rw [hlog_t, hsub_t] at hineq
  have hsqrt_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα_pos
  have hc_sqrt : c * Real.sqrt α ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_left hineq (mul_pos hpos hsqrt_pos).le
    have hlhs : (h : ℝ) * Real.sqrt α * (c / (h : ℝ)) = c * Real.sqrt α := by
      field_simp [hpos.ne']
      ring
    have hrhs : (h : ℝ) * Real.sqrt α * (1 / ((h : ℝ) * Real.sqrt α)) = 1 := by
      field_simp [hpos.ne', hsqrt_pos.ne']
    linarith only [hmul, hlhs, hrhs]
  have hsq : (c * Real.sqrt α) ^ 2 ≤ 1 ^ 2 :=
    pow_le_pow_left₀ (mul_pos hc_pos hsqrt_pos).le hc_sqrt 2
  have hsq_eq : (c * Real.sqrt α) ^ 2 = c ^ 2 * α := by
    rw [mul_pow, Real.sq_sqrt hα_pos.le]
  linarith only [hsq, hsq_eq]

private lemma case1_bound {h : ℕ} {x z : ℝ} (hh : 2 ≤ h) (hz : 2 ≤ z)
    (hcase : -(h : ℝ) * Real.log (VKAlpha h) * VKAlpha h ≤ 1 - x) :
    (h : ℝ) - 1 / (h : ℝ) - VKAlpha h * x + VKAlpha h * (x - 1) * z -
        (h : ℝ) * VKAlpha h ^ z ≤
      VKAlpha h * x := by
  have hh_pos : 0 < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
  have hα_pos : 0 < VKAlpha h := VKAlpha_pos hh
  set α := VKAlpha h
  set c := -(h : ℝ) * Real.log α
  have hF2 : (h : ℝ) - 1 / (h : ℝ) - α * x + α * (x - 1) * 2 - (h : ℝ) * α ^ (2 : ℝ) = α * x := by
    rw [Real.rpow_two]
    dsimp only [α, VKAlpha]
    field_simp [hh_pos.ne']
    ring
  have hexp : 1 + (z - 2) * Real.log α ≤ Real.exp ((z - 2) * Real.log α) := by
    linarith only [Real.add_one_le_exp ((z - 2) * Real.log α)]
  have hpow_ge : α ^ (2 : ℝ) * (1 + (z - 2) * Real.log α) ≤ α ^ z := by
    have h1 : α ^ (2 : ℝ) * Real.exp ((z - 2) * Real.log α) = α ^ z := by
      rw [Real.rpow_def_of_pos hα_pos, Real.rpow_def_of_pos hα_pos, ← Real.exp_add]
      congr 1
      ring
    rw [← h1]
    exact mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hα_pos.le _)
  have hpow_ge' : α ^ 2 + α ^ 2 * ((z - 2) * Real.log α) ≤ α ^ z := by
    rw [Real.rpow_two] at hpow_ge
    linarith only [hpow_ge]
  have h3 : -(h : ℝ) * (α ^ z - α ^ 2) ≤ c * α ^ 2 * (z - 2) := by
    have hmul := mul_le_mul_of_nonneg_left hpow_ge' hh_pos.le
    have heq : (h : ℝ) * (α ^ 2 * ((z - 2) * Real.log α)) = -(c * α ^ 2 * (z - 2)) := by
      dsimp only [c]
      ring
    linarith only [hmul, heq]
  have h4 : α * (z - 2) * (c * α - (1 - x)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hα_pos.le (sub_nonneg.mpr hz))
      (sub_nonpos.mpr hcase)
  have h5 : α * (x - 1) * (z - 2) + c * α ^ 2 * (z - 2) = α * (z - 2) * (c * α - (1 - x)) := by
    ring
  rw [Real.rpow_two] at hF2
  linarith only [hF2, h3, h4, h5]

private lemma case2_bound {h : ℕ} {x z : ℝ} (hh : 2 ≤ h) (hx_lt : x < 1)
    (hcase : 1 - x < -(h : ℝ) * Real.log (VKAlpha h) * VKAlpha h) :
    (h : ℝ) - 1 / (h : ℝ) - VKAlpha h * x + VKAlpha h * (x - 1) * z -
        (h : ℝ) * VKAlpha h ^ z ≤
      VKAlpha h * (((h : ℝ) + 1) * x + (h : ℝ) * (1 - x) * Real.log (1 - x)) := by
  have hh_pos : 0 < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
  have hh_ge_two : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hα_pos : 0 < VKAlpha h := VKAlpha_pos hh
  have hα_lt : VKAlpha h < 1 := VKAlpha_lt_one hh
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx_lt
  set α := VKAlpha h
  set c := -(h : ℝ) * Real.log α
  have hlogα_neg : Real.log α < 0 := Real.log_neg hα_pos hα_lt
  have hc_pos : 0 < c := mul_pos_of_neg_of_neg (neg_lt_zero.mpr hh_pos) hlogα_neg
  have hlogα_eq : Real.log α = -c / (h : ℝ) := by
    dsimp only [c]
    field_simp [hh_pos.ne']
  set y := Real.log (α * (1 - x) / c) / Real.log α
  have harg_pos : 0 < α * (1 - x) / c := by positivity
  have hαy : α ^ y = α * (1 - x) / c := by
    rw [Real.rpow_def_of_pos hα_pos]
    have hmul : Real.log α * y = Real.log (α * (1 - x) / c) := by
      dsimp only [y]
      exact mul_div_cancel₀ _ hlogα_neg.ne
    rw [hmul, Real.exp_log harg_pos]
  -- Step A: F(z)/A ≤ F(y)/A
  have hFz_le_Fy :
      (h : ℝ) - 1 / (h : ℝ) - α * x + α * (x - 1) * z - (h : ℝ) * α ^ z ≤
      (h : ℝ) - 1 / (h : ℝ) - α * x + α * (x - 1) * y - (h : ℝ) * α ^ y := by
    have hexp : 1 + (z - y) * Real.log α ≤ Real.exp ((z - y) * Real.log α) := by
      linarith only [Real.add_one_le_exp ((z - y) * Real.log α)]
    have hpow_ge : α ^ y * (1 + (z - y) * Real.log α) ≤ α ^ z := by
      have h1 : α ^ y * Real.exp ((z - y) * Real.log α) = α ^ z := by
        rw [Real.rpow_def_of_pos hα_pos, Real.rpow_def_of_pos hα_pos, ← Real.exp_add]
        congr 1
        ring
      rw [← h1]
      exact mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hα_pos.le _)
    have hmul := mul_le_mul_of_nonneg_left hpow_ge hh_pos.le
    have hterm : (h : ℝ) * (α ^ y * ((z - y) * Real.log α)) = -(α * (1 - x) * (z - y)) := by
      rw [hαy, hlogα_eq]
      field_simp [hh_pos.ne', hc_pos.ne']
      ring
    linarith only [hmul, hterm]
  -- Step B: Elementary bounds on c
  have hc_ge_one : 1 ≤ c := by
    have hlog : Real.log α ≤ α - 1 := Real.log_le_sub_one_of_pos hα_pos
    have hαsub : α - 1 = -(1 / (h : ℝ)) := by
      dsimp only [α, VKAlpha]
      ring
    rw [hαsub] at hlog
    have hmul := mul_le_mul_of_nonneg_left (neg_le_neg hlog) hh_pos.le
    have hrhs : (h : ℝ) * -Real.log α = c := by dsimp only [c]; ring
    have hlhs : (h : ℝ) * -(-(1 / (h : ℝ))) = 1 := by field_simp [hh_pos.ne']
    linarith only [hmul, hrhs, hlhs]
  have hc_le_invα : c ≤ 1 / α := by
    have hlog : Real.log (1 / α) ≤ 1 / α - 1 :=
      Real.log_le_sub_one_of_pos (one_div_pos.mpr hα_pos)
    rw [one_div, Real.log_inv] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hh_pos.le
    have hlhs : (h : ℝ) * -Real.log α = c := by dsimp only [c]; ring
    have hrhs : (h : ℝ) * (α⁻¹ - 1) = 1 / α := by
      have hne_sub : (h : ℝ) - 1 ≠ 0 := by linarith only [hh_ge_two]
      have hα_frac : α = ((h : ℝ) - 1) / (h : ℝ) := by
        dsimp only [α, VKAlpha]
        field_simp [hh_pos.ne']
      rw [hα_frac]
      field_simp [hh_pos.ne', hne_sub]
    linarith only [hmul, hlhs, hrhs]
  have hlogc_ge : 1 - 1 / c ≤ Real.log c := by
    have hlog : Real.log (1 / c) ≤ 1 / c - 1 :=
      Real.log_le_sub_one_of_pos (one_div_pos.mpr hc_pos)
    rw [one_div, Real.log_inv, ← one_div] at hlog
    linarith only [hlog]
  have hcsq_le : c ^ 2 * α ≤ 1 := neg_h_log_alpha_sq_mul_alpha_le_one hh
  -- Step C: Rewrite F(y)/A in factored form
  have hlog_arg :
      Real.log (α * (1 - x) / c) = Real.log (1 - x) - c / (h : ℝ) - Real.log c := by
    rw [Real.log_div (mul_pos hα_pos h1x_pos).ne' hc_pos.ne',
        Real.log_mul hα_pos.ne' h1x_pos.ne', hlogα_eq]
    ring
  have hFy_eq :
      (h : ℝ) - 1 / (h : ℝ) - α * x + α * (x - 1) * y - (h : ℝ) * α ^ y =
      α * (((h : ℝ) + 1) - x +
        ((h : ℝ) / c) * (1 - x) * (Real.log (1 - x) - c / (h : ℝ) - Real.log c - 1)) := by
    rw [hαy]
    have hy_eq : y = -((h : ℝ) / c) * (Real.log (1 - x) - c / (h : ℝ) - Real.log c) := by
      dsimp only [y]
      rw [hlog_arg, hlogα_eq]
      field_simp [hh_pos.ne', hc_pos.ne']
      ring
    rw [hy_eq]
    have h_sub_inv : (h : ℝ) - 1 / (h : ℝ) = ((h : ℝ) + 1) * α := by
      dsimp only [α, VKAlpha]
      field_simp [hh_pos.ne']
      ring
    rw [h_sub_inv]
    field_simp [hh_pos.ne', hc_pos.ne']
    ring
  -- Step D: Show the factored difference is nonnegative
  have hdiff_eq :
      (((h : ℝ) + 1) * x + (h : ℝ) * (1 - x) * Real.log (1 - x)) -
      (((h : ℝ) + 1) - x +
        ((h : ℝ) / c) * (1 - x) * (Real.log (1 - x) - c / (h : ℝ) - Real.log c - 1)) =
      x + (h : ℝ) * (1 - 1 / c) * ((1 - x) * Real.log (1 - x)) +
        (1 - x) * (((h : ℝ) / c) * (1 + Real.log c) - (h : ℝ)) := by
    field_simp [hh_pos.ne', hc_pos.ne']
    ring
  have hstep1 :
      -(h : ℝ) * (1 - 1 / c) * x ≤
      (h : ℝ) * (1 - 1 / c) * ((1 - x) * Real.log (1 - x)) := by
    have h1 : 0 ≤ (h : ℝ) * (1 - 1 / c) :=
      mul_nonneg hh_pos.le (sub_nonneg.mpr ((div_le_one hc_pos).mpr hc_ge_one))
    have h2 := mul_le_mul_of_nonneg_left (one_sub_mul_log_ge_neg hx_lt) h1
    linarith only [h2]
  have hstep2 :
      -(1 - x) * ((h : ℝ) * (1 - 1 / c) ^ 2) ≤
      (1 - x) * (((h : ℝ) / c) * (1 + Real.log c) - (h : ℝ)) := by
    have h1 : ((h : ℝ) / c) * (1 + (1 - 1 / c)) ≤ ((h : ℝ) / c) * (1 + Real.log c) :=
      mul_le_mul_of_nonneg_left (by linarith only [hlogc_ge]) (div_nonneg hh_pos.le hc_pos.le)
    have h2 : ((h : ℝ) / c) * (1 + (1 - 1 / c)) - (h : ℝ) = -(h : ℝ) * (1 - 1 / c) ^ 2 := by
      field_simp [hc_pos.ne']
      ring
    have h3 : -((h : ℝ) * (1 - 1 / c) ^ 2) ≤ ((h : ℝ) / c) * (1 + Real.log c) - (h : ℝ) := by
      linarith only [h1, h2]
    have h4 := mul_le_mul_of_nonneg_left h3 h1x_pos.le
    linarith only [h4]
  have hlin_coeff : 0 ≤ 1 - (h : ℝ) + (h : ℝ) / c := by
    have h1 := mul_le_mul_of_nonneg_right hc_le_invα (mul_pos hh_pos hα_pos).le
    have hlhs : c * ((h : ℝ) * α) = c * ((h : ℝ) - 1) := by
      dsimp only [α, VKAlpha]
      field_simp [hh_pos.ne']
    have hrhs : 1 / α * ((h : ℝ) * α) = (h : ℝ) := by
      field_simp [hα_pos.ne']
    have h2 : (h : ℝ) - 1 ≤ (h : ℝ) / c := (le_div_iff₀ hc_pos).mpr (by linarith only [h1, hlhs, hrhs])
    linarith only [h2]
  have hstep3 :
      (1 - c * α) * (1 - (h : ℝ) + (h : ℝ) / c) ≤ x * (1 - (h : ℝ) + (h : ℝ) / c) :=
    mul_le_mul_of_nonneg_right (by linarith only [hcase]) hlin_coeff
  have hstep4 :
      (1 - x) * ((h : ℝ) * (1 - 1 / c) ^ 2) ≤ (c * α) * ((h : ℝ) * (1 - 1 / c) ^ 2) :=
    mul_le_mul_of_nonneg_right hcase.le (mul_nonneg hh_pos.le (sq_nonneg _))
  have hstep5 :
      (1 - c * α) * (1 - (h : ℝ) + (h : ℝ) / c) -
        (c * α) * ((h : ℝ) * (1 - 1 / c) ^ 2) =
      (1 - c ^ 2 * α) / c := by
    have hhα : (h : ℝ) * α = (h : ℝ) - 1 := by
      dsimp only [α, VKAlpha]
      field_simp [hh_pos.ne']
    have h1 :
        (1 - c * α) * (1 - (h : ℝ) + (h : ℝ) / c) -
          (c * α) * ((h : ℝ) * (1 - 1 / c) ^ 2) =
        ((h : ℝ) - (h : ℝ) * α) / c - c * α + (1 - (h : ℝ) + (h : ℝ) * α) := by
      field_simp [hc_pos.ne']
      ring
    rw [h1, hhα]
    field_simp [hc_pos.ne']
    ring
  have hstep6 : 0 ≤ (1 - c ^ 2 * α) / c := div_nonneg (sub_nonneg.mpr hcsq_le) hc_pos.le
  have hlin_id : x * (1 - (h : ℝ) + (h : ℝ) / c) = x + -(h : ℝ) * (1 - 1 / c) * x := by
    field_simp [hc_pos.ne']
    ring
  have hdiff_nonneg :
      0 ≤ (((h : ℝ) + 1) * x + (h : ℝ) * (1 - x) * Real.log (1 - x)) -
        (((h : ℝ) + 1) - x +
          ((h : ℝ) / c) * (1 - x) * (Real.log (1 - x) - c / (h : ℝ) - Real.log c - 1)) := by
    rw [hdiff_eq]
    linarith only [hstep1, hstep2, hstep3, hstep4, hstep5, hstep6, hlin_id]
  have hFy_le :
      (h : ℝ) - 1 / (h : ℝ) - α * x + α * (x - 1) * y - (h : ℝ) * α ^ y ≤
      α * (((h : ℝ) + 1) * x + (h : ℝ) * (1 - x) * Real.log (1 - x)) := by
    rw [hFy_eq]
    exact mul_le_mul_of_nonneg_left (by linarith only [hdiff_nonneg]) hα_pos.le
  exact le_trans hFz_le_Fy hFy_le

/-- Proof of Ford Lemma 4.3 (`VKLemma43Statement`). -/
theorem vk_lemma43 : VKLemma43Statement := by
  intro k h L η P A hh hk _hP hη hA hlogP hx_lt j hj2 hjL
  have hh_pos : 0 < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
  have hk_gt_one : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
  have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos hk_gt_one
  have hα_pos : 0 < VKAlpha h := VKAlpha_pos hh
  have hα_lt : VKAlpha h < 1 := VKAlpha_lt_one hh
  set α := VKAlpha h
  set x := 4 * Real.log (k : ℝ) / (A * η * α)
  have hx_pos : 0 < x := by
    dsimp only [x]
    positivity
  have h4logk : 4 * Real.log (k : ℝ) / η = A * α * x := by
    dsimp only [x]
    field_simp [hA.ne', hη.ne', hα_pos.ne']
    ring
  set R := (4 * Real.log (k : ℝ) / η) *
    (1 + (h : ℝ) * (1 + (1 - x) * Real.log (1 - x) / x))
  have hterm_nonneg : 0 ≤ 1 + (1 - x) * Real.log (1 - x) / x := by
    have h1 := one_sub_mul_log_ge_neg hx_lt
    have h2 : 0 ≤ (x + (1 - x) * Real.log (1 - x)) / x :=
      div_nonneg (by linarith only [h1]) hx_pos.le
    have heq : (x + (1 - x) * Real.log (1 - x)) / x = 1 + (1 - x) * Real.log (1 - x) / x := by
      field_simp [hx_pos.ne']
    linarith only [h2, heq]
  have hR_ge_base : 4 * Real.log (k : ℝ) / η ≤ R := by
    have hfac : 1 ≤ 1 + (h : ℝ) * (1 + (1 - x) * Real.log (1 - x) / x) := by
      have hmul : 0 ≤ (h : ℝ) * (1 + (1 - x) * Real.log (1 - x) / x) :=
        mul_nonneg hh_pos.le hterm_nonneg
      linarith only [hmul]
    have hbase_pos : 0 ≤ 4 * Real.log (k : ℝ) / η := by positivity
    dsimp only [R]
    nlinarith only [hfac, hbase_pos]
  have hR_nonneg : 0 ≤ R := le_trans (by positivity) hR_ge_base
  have hR_eq : R = A * (α * (((h : ℝ) + 1) * x + (h : ℝ) * (1 - x) * Real.log (1 - x))) := by
    dsimp only [R]
    rw [h4logk]
    field_simp [hx_pos.ne']
    ring
  let Fval : ℝ :=
    A * ((h : ℝ) - 1 / (h : ℝ) - α * x + α * (x - 1) * (j : ℝ) - (h : ℝ) * α ^ (j : ℝ))
  have hE_le_mul_F : VKE k h L j η P ≤ α ^ ((L : ℝ) - (j : ℝ)) * Fval := by
    unfold VKE
    have hpow_nonneg : 0 ≤ α ^ ((L : ℝ) - (j : ℝ)) := Real.rpow_nonneg hα_pos.le _
    apply mul_le_mul_of_nonneg_left _ hpow_nonneg
    have hcoeff := log_P_coeff_nonneg hh hj2
    have hlog_step :
        ((j : ℝ) - ((j : ℝ) - 1) / (h : ℝ) - (h : ℝ) + (h : ℝ) * α ^ (j : ℝ)) * A ≤
        ((j : ℝ) - ((j : ℝ) - 1) / (h : ℝ) - (h : ℝ) + (h : ℝ) * α ^ (j : ℝ)) * Real.log P :=
      mul_le_mul_of_nonneg_left hlogP hcoeff
    have hF_eq :
        (4 * Real.log (k : ℝ) / η) * ((j : ℝ) - 1) -
          ((j : ℝ) - ((j : ℝ) - 1) / (h : ℝ) - (h : ℝ) + (h : ℝ) * α ^ (j : ℝ)) * A =
        Fval := by
      rw [h4logk]
      dsimp only [Fval, α, VKAlpha]
      field_simp [hh_pos.ne']
      ring
    linarith only [hlog_step, hF_eq]
  have hF_le_R : Fval ≤ R := by
    by_cases hcase : -(h : ℝ) * Real.log α * α ≤ 1 - x
    · have hj2' : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
      have h1 := case1_bound hh hj2' hcase
      have h2 : Fval ≤ A * (α * x) := mul_le_mul_of_nonneg_left h1 hA.le
      have h3 : A * (α * x) = 4 * Real.log (k : ℝ) / η := by linarith only [h4logk]
      linarith only [h2, h3, hR_ge_base]
    · push_neg at hcase
      have h1 := case2_bound (z := (j : ℝ)) hh hx_lt hcase
      rw [hR_eq]
      exact mul_le_mul_of_nonneg_left h1 hA.le
  have hLj_nonneg : 0 ≤ (L : ℝ) - (j : ℝ) := by
    have : (j : ℝ) ≤ (L : ℝ) := by exact_mod_cast hjL
    linarith only [this]
  have hpow_le_one : α ^ ((L : ℝ) - (j : ℝ)) ≤ 1 :=
    Real.rpow_le_one hα_pos.le hα_lt.le hLj_nonneg
  have hpow_nonneg : 0 ≤ α ^ ((L : ℝ) - (j : ℝ)) := Real.rpow_nonneg hα_pos.le _
  have hmul_le_R : α ^ ((L : ℝ) - (j : ℝ)) * Fval ≤ R := by
    by_cases hF0 : 0 ≤ Fval
    · calc
        α ^ ((L : ℝ) - (j : ℝ)) * Fval ≤ 1 * Fval :=
          mul_le_mul_of_nonneg_right hpow_le_one hF0
        _ = Fval := one_mul _
        _ ≤ R := hF_le_R
    · push_neg at hF0
      exact le_trans (mul_nonpos_of_nonneg_of_nonpos hpow_nonneg hF0.le) hR_nonneg
  exact le_trans hE_le_mul_F hmul_le_R

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
