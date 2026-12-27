import Mathlib

noncomputable section

open MeasureTheory Filter Topology Complex
open scoped Classical BigOperators

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

section ElementaryHelpers

private lemma norm_cexp_eq (z : ℂ) : ‖Complex.exp z‖ = Real.exp z.re := by
  rw [Complex.norm_eq_abs, Complex.abs_exp]

private lemma norm_le_abs_re_add_abs_im (z : ℂ) : ‖z‖ ≤ |z.re| + |z.im| := by
  rw [Complex.norm_eq_abs]
  exact Complex.abs_le_abs_re_add_abs_im z

private lemma ofReal_cpow_eq_cexp {u : ℝ} (hu : 0 < u) (w : ℂ) :
    (u : ℂ) ^ w = Complex.exp (w * (Real.log u : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne'),
    Complex.ofReal_log hu.le, mul_comm]

private lemma norm_ofReal_cpow {u : ℝ} (hu : 0 < u) (w : ℂ) :
    ‖(u : ℂ) ^ w‖ = u ^ w.re := by
  rw [ofReal_cpow_eq_cexp hu, norm_cexp_eq, Real.rpow_def_of_pos hu]
  congr 1
  simp [Complex.mul_re, mul_comm]

private lemma norm_nat_cpow {n : ℕ} (hn : 1 ≤ n) (w : ℂ) :
    ‖(n : ℂ) ^ w‖ = (n : ℝ) ^ w.re := by
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hn)
  simpa using norm_ofReal_cpow hn' w


private lemma differentiable_const_cpow_neg {c : ℂ} (hc : c ≠ 0) :
    Differentiable ℂ (fun s : ℂ => c ^ (-s)) := by
  have hfun : (fun s : ℂ => c ^ (-s)) = fun s : ℂ => Complex.exp (Complex.log c * (-s)) := by
    ext s
    exact Complex.cpow_def_of_ne_zero hc (-s)
  rw [hfun]
  exact Complex.differentiable_exp.comp ((differentiable_const _).mul differentiable_id.neg)

private lemma differentiable_const_cpow_one_sub {c : ℂ} (hc : c ≠ 0) :
    Differentiable ℂ (fun s : ℂ => c ^ (1 - s)) := by
  have hfun : (fun s : ℂ => c ^ (1 - s)) = fun s : ℂ => Complex.exp (Complex.log c * (1 - s)) := by
    ext s
    exact Complex.cpow_def_of_ne_zero hc (1 - s)
  rw [hfun]
  exact Complex.differentiable_exp.comp
    ((differentiable_const _).mul ((differentiable_const _).sub differentiable_id))


private lemma hasDerivAt_ofReal_cpow_neg {u : ℝ} (hu : 0 < u) (s : ℂ) :
    HasDerivAt (fun x : ℝ => Complex.exp (-s * (Real.log x : ℂ)))
      (-s * Complex.exp (-s * (Real.log u : ℂ)) * (u⁻¹ : ℂ)) u := by
  have hlog : HasDerivAt (fun x : ℝ => (Real.log x : ℂ)) ((u⁻¹ : ℝ) : ℂ) u := by
    simpa [Complex.real_smul] using
      (Complex.ofRealCLM.hasDerivAt (x := Real.log u)).scomp u (Real.hasDerivAt_log hu.ne')
  have hmul : HasDerivAt (fun x : ℝ => -s * (Real.log x : ℂ)) (-s * ((u⁻¹ : ℝ) : ℂ)) u :=
    hlog.const_mul (-s)
  have hexp := hmul.cexp
  convert hexp using 1
  simp only [Complex.ofReal_inv]
  ring

private lemma hasDerivAt_ofReal_cpow_one_sub {u : ℝ} (hu : 0 < u) (s : ℂ) :
    HasDerivAt (fun x : ℝ => Complex.exp ((1 - s) * (Real.log x : ℂ)))
      ((1 - s) * Complex.exp (-s * (Real.log u : ℂ))) u := by
  have hlog : HasDerivAt (fun x : ℝ => (Real.log x : ℂ)) ((u⁻¹ : ℝ) : ℂ) u := by
    simpa [Complex.real_smul] using
      (Complex.ofRealCLM.hasDerivAt (x := Real.log u)).scomp u (Real.hasDerivAt_log hu.ne')
  have hmul : HasDerivAt (fun x : ℝ => (1 - s) * (Real.log x : ℂ))
      ((1 - s) * ((u⁻¹ : ℝ) : ℂ)) u :=
    hlog.const_mul (1 - s)
  have hexp := hmul.cexp
  convert hexp using 1
  have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  have hsplit : Complex.exp ((1 - s) * (Real.log u : ℂ)) =
      (u : ℂ) * Complex.exp (-s * (Real.log u : ℂ)) := by
    have h1 : (1 - s) * (Real.log u : ℂ) = (Real.log u : ℂ) + (-s * (Real.log u : ℂ)) := by ring
    rw [h1, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hu]
  rw [hsplit, Complex.ofReal_inv]
  field_simp [hu0]
  ring


private lemma norm_ofReal_cpow_neg_sub_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {s : ℂ} (hs : 0 < s.re) :
    ‖(a : ℂ) ^ (-s) - (b : ℂ) ^ (-s)‖ ≤
      (‖s‖ / s.re) * (a ^ (-s.re) - b ^ (-s.re)) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  let g : ℝ → ℂ := fun x => Complex.exp (-s * (Real.log x : ℂ))
  let g' : ℝ → ℂ := fun x => -s * Complex.exp (-s * (Real.log x : ℂ)) * (x⁻¹ : ℂ)
  have hg_deriv : ∀ x ∈ Set.uIcc a b, HasDerivAt g (g' x) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    exact hasDerivAt_ofReal_cpow_neg (lt_of_lt_of_le ha hx.1) s
  have hg'_cont : ContinuousOn g' (Set.uIcc a b) := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hxpos : 0 < x := lt_of_lt_of_le ha hx.1
    have hxne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxpos.ne'
    have h1 : ContinuousAt (fun t : ℝ => Complex.exp (-s * (Real.log t : ℂ))) x :=
      Complex.continuous_exp.continuousAt.comp
        (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp
          (Real.continuousAt_log hxpos.ne')))
    have h2 : ContinuousAt (fun t : ℝ => (t⁻¹ : ℂ)) x :=
      Complex.continuous_ofReal.continuousAt.inv₀ hxne
    exact ((continuousAt_const.mul h1).mul h2).continuousWithinAt
  have hint_g : ∫ x in a..b, g' x = g b - g a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv hg'_cont.intervalIntegrable
  have hnorm_le : ‖g a - g b‖ ≤ ∫ x in a..b, ‖g' x‖ := by
    have hneg : g a - g b = -(∫ x in a..b, g' x) := by rw [hint_g]; ring
    rw [hneg, norm_neg]
    exact intervalIntegral.norm_integral_le_integral_norm hab
  let h : ℝ → ℝ := fun x => -Real.exp (-s.re * Real.log x) / s.re
  let h' : ℝ → ℝ := fun x => Real.exp (-s.re * Real.log x) * x⁻¹
  have hh_deriv : ∀ x ∈ Set.uIcc a b, HasDerivAt h (h' x) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hxpos : 0 < x := lt_of_lt_of_le ha hx.1
    have h1 : HasDerivAt (fun t : ℝ => -s.re * Real.log t) (-s.re * x⁻¹) x :=
      (Real.hasDerivAt_log hxpos.ne').const_mul (-s.re)
    have h2 : HasDerivAt (fun t : ℝ => -Real.exp (-s.re * Real.log t) / s.re)
        (-(Real.exp (-s.re * Real.log x) * (-s.re * x⁻¹)) / s.re) x :=
      h1.exp.neg.div_const s.re
    convert h2 using 1
    simp only [h']
    field_simp [hs.ne', hxpos.ne']
    ring
  have hh'_cont : ContinuousOn h' (Set.uIcc a b) := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hxpos : 0 < x := lt_of_lt_of_le ha hx.1
    exact ((Real.continuous_exp.continuousAt.comp
      (continuousAt_const.mul (Real.continuousAt_log hxpos.ne'))).mul
      (continuousAt_id.inv₀ hxpos.ne')).continuousWithinAt
  have hint_h : ∫ x in a..b, h' x = h b - h a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hh_deriv hh'_cont.intervalIntegrable
  have hcongr : ∫ x in a..b, ‖g' x‖ = ‖s‖ * ∫ x in a..b, h' x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le hab] at hx
    have hxpos : 0 < x := lt_of_lt_of_le ha hx.1
    simp only [g', h', norm_mul, norm_neg, norm_cexp_eq, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hxpos.le]
    have hre : (-s * (Real.log x : ℂ)).re = -s.re * Real.log x := by simp [Complex.mul_re]
    rw [hre, mul_assoc]
  rw [ofReal_cpow_eq_cexp ha, ofReal_cpow_eq_cexp hb]
  change ‖g a - g b‖ ≤ _
  calc
    ‖g a - g b‖ ≤ ∫ x in a..b, ‖g' x‖ := hnorm_le
    _ = ‖s‖ * (h b - h a) := by rw [hcongr, hint_h]
    _ = (‖s‖ / s.re) * (a ^ (-s.re) - b ^ (-s.re)) := by
      simp only [h, Real.rpow_def_of_pos ha, Real.rpow_def_of_pos hb]
      ring

private lemma norm_ofReal_cpow_neg_sub_le_rpow {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hba : b ≤ a + 1) {s : ℂ} (hs : 0 < s.re) :
    ‖(a : ℂ) ^ (-s) - (b : ℂ) ^ (-s)‖ ≤ ‖s‖ * a ^ (-(s.re + 1)) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  let g : ℝ → ℂ := fun x => Complex.exp (-s * (Real.log x : ℂ))
  let g' : ℝ → ℂ := fun x => -s * Complex.exp (-s * (Real.log x : ℂ)) * (x⁻¹ : ℂ)
  have hg_deriv : ∀ x ∈ Set.uIcc a b, HasDerivAt g (g' x) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    exact hasDerivAt_ofReal_cpow_neg (lt_of_lt_of_le ha hx.1) s
  have hg'_cont : ContinuousOn g' (Set.uIcc a b) := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hxpos : 0 < x := lt_of_lt_of_le ha hx.1
    have hxne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxpos.ne'
    have h1 : ContinuousAt (fun t : ℝ => Complex.exp (-s * (Real.log t : ℂ))) x :=
      Complex.continuous_exp.continuousAt.comp
        (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp
          (Real.continuousAt_log hxpos.ne')))
    have h2 : ContinuousAt (fun t : ℝ => (t⁻¹ : ℂ)) x :=
      Complex.continuous_ofReal.continuousAt.inv₀ hxne
    exact ((continuousAt_const.mul h1).mul h2).continuousWithinAt
  have hint_g : ∫ x in a..b, g' x = g b - g a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv hg'_cont.intervalIntegrable
  have hnorm_bound : ∀ x ∈ Set.Icc a b, ‖g' x‖ ≤ ‖s‖ * a ^ (-(s.re + 1)) := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le ha hx.1
    simp only [g', norm_mul, norm_neg, norm_cexp_eq, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hxpos.le]
    have hre : (-s * (Real.log x : ℂ)).re = -s.re * Real.log x := by simp [Complex.mul_re]
    rw [hre, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg s)
    have hlog : Real.log a ≤ Real.log x := Real.log_le_log ha hx.1
    have hexp_le : Real.exp (-s.re * Real.log x) ≤ Real.exp (-s.re * Real.log a) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hinv_le : x⁻¹ ≤ a⁻¹ := inv_anti₀ ha hx.1
    have hprod : Real.exp (-s.re * Real.log x) * x⁻¹ ≤ Real.exp (-s.re * Real.log a) * a⁻¹ :=
      mul_le_mul hexp_le hinv_le (inv_nonneg.mpr hxpos.le) (Real.exp_pos _).le
    refine le_trans hprod ?_
    rw [Real.rpow_def_of_pos ha, show -(s.re + 1) = -s.re + (-1) by ring,
      mul_add, mul_neg_one, Real.exp_add, Real.exp_neg, Real.exp_log ha, mul_comm (-s.re)]
  rw [ofReal_cpow_eq_cexp ha, ofReal_cpow_eq_cexp hb]
  change ‖g a - g b‖ ≤ _
  have hneg : g a - g b = -(∫ x in a..b, g' x) := by rw [hint_g]; ring
  rw [hneg, norm_neg]
  calc
    ‖∫ x in a..b, g' x‖ ≤ ∫ x in a..b, ‖g' x‖ :=
      intervalIntegral.norm_integral_le_integral_norm hab
    _ ≤ ∫ _x in a..b, (‖s‖ * a ^ (-(s.re + 1))) := by
      refine intervalIntegral.integral_mono_on hab hg'_cont.norm.intervalIntegrable
        intervalIntegrable_const hnorm_bound
    _ = (b - a) * (‖s‖ * a ^ (-(s.re + 1))) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ 1 * (‖s‖ * a ^ (-(s.re + 1))) := by
      refine mul_le_mul_of_nonneg_right (by linarith) ?_
      exact mul_nonneg (norm_nonneg s) (Real.rpow_nonneg ha.le _)
    _ = ‖s‖ * a ^ (-(s.re + 1)) := one_mul _


private lemma hasSum_rpow_neg_sub_succ (N : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    HasSum (fun k : ℕ => ((N + k + 1 : ℕ) : ℝ) ^ (-σ) - ((N + k + 2 : ℕ) : ℝ) ^ (-σ))
      (((N + 1 : ℕ) : ℝ) ^ (-σ)) := by
  refine (hasSum_iff_tendsto_nat_of_nonneg ?_ _).mpr ?_
  · intro k
    have h1 : (0 : ℝ) < ((N + k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2 : ((N + k + 1 : ℕ) : ℝ) ≤ ((N + k + 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : N + k + 1 ≤ N + k + 2)
    have hle : ((N + k + 2 : ℕ) : ℝ) ^ (-σ) ≤ ((N + k + 1 : ℕ) : ℝ) ^ (-σ) :=
      Real.rpow_le_rpow_of_nonpos h1 h2 (by linarith)
    linarith
  · have hsum : ∀ M : ℕ,
        ∑ k ∈ Finset.range M,
          (((N + k + 1 : ℕ) : ℝ) ^ (-σ) - ((N + k + 2 : ℕ) : ℝ) ^ (-σ)) =
        ((N + 1 : ℕ) : ℝ) ^ (-σ) - ((N + M + 1 : ℕ) : ℝ) ^ (-σ) := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ, ih]
        have heq : N + M + 2 = N + (M + 1) + 1 := by omega
        rw [heq]
        ring
    simp_rw [hsum]
    have htend0 : Tendsto (fun M : ℕ => ((N + M + 1 : ℕ) : ℝ) ^ (-σ)) atTop (𝓝 0) := by
      have hcast : Tendsto (fun M : ℕ => ((N + M + 1 : ℕ) : ℝ)) atTop atTop := by
        refine tendsto_atTop_atTop.mpr fun b => ?_
        obtain ⟨M₀, hM₀⟩ := exists_nat_gt b
        refine ⟨M₀, fun M hM => ?_⟩
        have : (M₀ : ℝ) ≤ ((N + M + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : M₀ ≤ N + M + 1)
        linarith
      exact (tendsto_rpow_neg_atTop hσ).comp hcast
    simpa using tendsto_const_nhds.sub htend0


private lemma differentiableOn_tsum_of_locally_dominated {U : Set ℂ} (hU : IsOpen U)
    {f : ℕ → ℂ → ℂ} (hf_diff : ∀ n : ℕ, DifferentiableOn ℂ (f n) U)
    (hdom : ∀ s₀ ∈ U, ∃ V ∈ 𝓝[U] s₀, ∃ M : ℕ → ℝ,
      Summable M ∧ ∀ n : ℕ, ∀ z ∈ V, ‖f n z‖ ≤ M n) :
    DifferentiableOn ℂ (fun z => ∑' n : ℕ, f n z) U := by
  have hloc : TendstoLocallyUniformlyOn
      (fun m z => ∑ n ∈ Finset.range m, f n z)
      (fun z => ∑' n : ℕ, f n z) atTop U := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε s₀ hs₀
    obtain ⟨V, hV_nhds, M, hM_sum, hM_bound⟩ := hdom s₀ hs₀
    have htail_tend : Tendsto (fun m : ℕ => ∑' k : ℕ, M (k + m)) atTop (𝓝 0) := by
      have htail_eq : ∀ m : ℕ, (∑' k : ℕ, M (k + m)) = (∑' n : ℕ, M n) - ∑ n ∈ Finset.range m, M n := by
        intro m
        have hsplit := _root_.sum_add_tsum_nat_add m hM_sum
        linarith
      simp_rw [htail_eq]
      have hsub := (tendsto_const_nhds (x := ∑' n : ℕ, M n)).sub hM_sum.hasSum.tendsto_sum_nat
      simpa using hsub
    have hev : ∀ᶠ m in atTop, ∑' k : ℕ, M (k + m) < ε :=
      htail_tend.eventually (Iio_mem_nhds hε)
    refine ⟨V, hV_nhds, ?_⟩
    filter_upwards [hev] with m hm y hy
    have hsum_norm : Summable (fun n : ℕ => ‖f n y‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hM_bound n y hy) hM_sum
    have hsum_f : Summable (fun n : ℕ => f n y) := hsum_norm.of_norm
    have hdiff : (∑' n : ℕ, f n y) - ∑ n ∈ Finset.range m, f n y = ∑' k : ℕ, f (k + m) y := by
      have hsplit := _root_.sum_add_tsum_nat_add m hsum_f
      linear_combination hsplit.symm
    rw [dist_eq_norm, hdiff]
    have hnorm_le : ‖∑' k : ℕ, f (k + m) y‖ ≤ ∑' k : ℕ, M (k + m) := by
      calc
        ‖∑' k : ℕ, f (k + m) y‖ ≤ ∑' k : ℕ, ‖f (k + m) y‖ :=
          norm_tsum_le_tsum_norm (hsum_norm.comp_injective (add_left_injective m))
        _ ≤ ∑' k : ℕ, M (k + m) :=
          tsum_le_tsum (fun k => hM_bound (k + m) y hy)
            (hsum_norm.comp_injective (add_left_injective m))
            (hM_sum.comp_injective (add_left_injective m))
    exact lt_of_le_of_lt hnorm_le hm
  refine hloc.differentiableOn ?_ hU
  refine Eventually.of_forall fun m => ?_
  intro z hz
  exact DifferentiableWithinAt.sum fun n _ => hf_diff n z hz

private lemma isPreconnected_re_pos : IsPreconnected {s : ℂ | (0 : ℝ) < s.re} := by
  have hconv : Convex ℝ {s : ℂ | (0 : ℝ) < s.re} := by
    intro x hx y hy a b ha hb hab
    change (0 : ℝ) < (a • x + b • y).re
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    have hx' : 0 < x.re := hx
    have hy' : 0 < y.re := hy
    rcases lt_or_eq_of_le ha with ha_pos | rfl
    · nlinarith
    · have hb1 : b = 1 := by linarith
      subst hb1
      simpa using hy'
  exact hconv.isPreconnected


end ElementaryHelpers

section RiemannZetaBound

private def zetaTerm (s : ℂ) (n : ℕ) : ℂ :=
  (s - 1) * ((n + 1 : ℕ) : ℂ) ^ (-s) +
    ((n + 2 : ℕ) : ℂ) ^ (1 - s) - ((n + 1 : ℕ) : ℂ) ^ (1 - s)

private lemma sum_zetaTerm_range (s : ℂ) (N : ℕ) :
    ∑ n ∈ Finset.range N, zetaTerm s n =
      (s - 1) * (∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℂ) ^ (-s)) +
        ((N + 1 : ℕ) : ℂ) ^ (1 - s) - 1 := by
  induction N with
  | zero =>
    simp [Complex.one_cpow]
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    unfold zetaTerm
    ring

private lemma zetaTerm_eq_integral (s : ℂ) (n : ℕ) :
    zetaTerm s n =
      (s - 1) * ∫ u in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ),
        (((n + 1 : ℕ) : ℂ) ^ (-s) - (u : ℂ) ^ (-s)) := by
  set a : ℝ := ((n + 1 : ℕ) : ℝ)
  set b : ℝ := ((n + 2 : ℕ) : ℝ)
  have ha : 0 < a := Nat.cast_pos.mpr (by omega)
  have hab : a ≤ b := by simp only [a, b]; exact_mod_cast (by omega : n + 1 ≤ n + 2)
  have hb : 0 < b := lt_of_lt_of_le ha hab
  let F : ℝ → ℂ := fun x => Complex.exp ((1 - s) * (Real.log x : ℂ))
  let F' : ℝ → ℂ := fun x => (1 - s) * Complex.exp (-s * (Real.log x : ℂ))
  have hF_deriv : ∀ x ∈ Set.uIcc a b, HasDerivAt F (F' x) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    exact hasDerivAt_ofReal_cpow_one_sub (lt_of_lt_of_le ha hx.1) s
  have hF'_cont : ContinuousOn F' (Set.uIcc a b) := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hxpos : 0 < x := lt_of_lt_of_le ha hx.1
    exact (continuousAt_const.mul (Complex.continuous_exp.continuousAt.comp
      (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp
        (Real.continuousAt_log hxpos.ne'))))).continuousWithinAt
  have hint_F : ∫ x in a..b, F' x = F b - F a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hF'_cont.intervalIntegrable
  have hF_val : F b - F a = ((n + 2 : ℕ) : ℂ) ^ (1 - s) - ((n + 1 : ℕ) : ℂ) ^ (1 - s) := by
    have h1 : F b = ((n + 2 : ℕ) : ℂ) ^ (1 - s) := by
      simpa [F, b] using (ofReal_cpow_eq_cexp hb (1 - s)).symm
    have h2 : F a = ((n + 1 : ℕ) : ℂ) ^ (1 - s) := by
      simpa [F, a] using (ofReal_cpow_eq_cexp ha (1 - s)).symm
    rw [h1, h2]
  have hcpow_cont : ContinuousOn (fun u : ℝ => (u : ℂ) ^ (-s)) (Set.uIcc a b) := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hxpos : 0 < x := lt_of_lt_of_le ha hx.1
    have heq : (fun u : ℝ => (u : ℂ) ^ (-s)) =ᶠ[𝓝 x]
        (fun u : ℝ => Complex.exp (-s * (Real.log u : ℂ))) := by
      filter_upwards [isOpen_Ioi.mem_nhds hxpos] with u hu
      exact ofReal_cpow_eq_cexp hu (-s)
    exact ((Complex.continuous_exp.continuousAt.comp
      (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp
        (Real.continuousAt_log hxpos.ne')))).congr heq.symm).continuousWithinAt
  have hint_sub :
      ∫ u in a..b, (((n + 1 : ℕ) : ℂ) ^ (-s) - (u : ℂ) ^ (-s)) =
        ((n + 1 : ℕ) : ℂ) ^ (-s) - ∫ u in a..b, (u : ℂ) ^ (-s) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hcpow_cont.intervalIntegrable,
      intervalIntegral.integral_const]
    have hba : b - a = 1 := by simp only [a, b]; push_cast; ring
    rw [hba, one_smul]
  have hint_u : (1 - s) * ∫ u in a..b, (u : ℂ) ^ (-s) =
      ((n + 2 : ℕ) : ℂ) ^ (1 - s) - ((n + 1 : ℕ) : ℂ) ^ (1 - s) := by
    rw [← intervalIntegral.integral_const_mul]
    have hcongr : ∫ u in a..b, (1 - s) * (u : ℂ) ^ (-s) = ∫ u in a..b, F' u := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le hab] at hu
      have hupos : 0 < u := lt_of_lt_of_le ha hu.1
      simp only [F', ofReal_cpow_eq_cexp hupos (-s)]
    rw [hcongr, hint_F, hF_val]
  unfold zetaTerm
  rw [hint_sub, mul_sub]
  have hneg : (s - 1) * ∫ u in a..b, (u : ℂ) ^ (-s) =
      -((1 - s) * ∫ u in a..b, (u : ℂ) ^ (-s)) := by ring
  rw [hneg, hint_u]
  ring

private lemma norm_zetaTerm_le {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    ‖zetaTerm s n‖ ≤
      ‖s - 1‖ * (‖s‖ / s.re) * (((n + 1 : ℕ) : ℝ) ^ (-s.re) - ((n + 2 : ℕ) : ℝ) ^ (-s.re)) := by
  set a : ℝ := ((n + 1 : ℕ) : ℝ)
  set b : ℝ := ((n + 2 : ℕ) : ℝ)
  have ha : 0 < a := Nat.cast_pos.mpr (by omega)
  have hab : a ≤ b := by simp only [a, b]; exact_mod_cast (by omega : n + 1 ≤ n + 2)
  have hba : b - a = 1 := by simp only [a, b]; push_cast; ring
  rw [zetaTerm_eq_integral, norm_mul]
  have hcont : ContinuousOn (fun u : ℝ => ((n + 1 : ℕ) : ℂ) ^ (-s) - (u : ℂ) ^ (-s))
      (Set.uIcc a b) := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hxpos : 0 < x := lt_of_lt_of_le ha hx.1
    have heq : (fun u : ℝ => (u : ℂ) ^ (-s)) =ᶠ[𝓝 x]
        (fun u : ℝ => Complex.exp (-s * (Real.log u : ℂ))) := by
      filter_upwards [isOpen_Ioi.mem_nhds hxpos] with u hu
      exact ofReal_cpow_eq_cexp hu (-s)
    exact (continuousAt_const.sub ((Complex.continuous_exp.continuousAt.comp
      (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp
        (Real.continuousAt_log hxpos.ne')))).congr heq.symm)).continuousWithinAt
  have hpoint : ∀ u ∈ Set.Icc a b,
      ‖((n + 1 : ℕ) : ℂ) ^ (-s) - (u : ℂ) ^ (-s)‖ ≤
        (‖s‖ / s.re) * (a ^ (-s.re) - b ^ (-s.re)) := by
    intro u hu
    have h1 : ‖(a : ℂ) ^ (-s) - (u : ℂ) ^ (-s)‖ ≤ (‖s‖ / s.re) * (a ^ (-s.re) - u ^ (-s.re)) :=
      norm_ofReal_cpow_neg_sub_le ha hu.1 hs
    have h2 : b ^ (-s.re) ≤ u ^ (-s.re) :=
      Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le ha hu.1) hu.2 (by linarith)
    have h3 : (‖s‖ / s.re) * (a ^ (-s.re) - u ^ (-s.re)) ≤
        (‖s‖ / s.re) * (a ^ (-s.re) - b ^ (-s.re)) :=
      mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (norm_nonneg s) hs.le)
    simpa [a] using le_trans h1 h3
  have hint_le :
      ‖∫ u in a..b, (((n + 1 : ℕ) : ℂ) ^ (-s) - (u : ℂ) ^ (-s))‖ ≤
        (‖s‖ / s.re) * (a ^ (-s.re) - b ^ (-s.re)) := by
    calc
      ‖∫ u in a..b, (((n + 1 : ℕ) : ℂ) ^ (-s) - (u : ℂ) ^ (-s))‖
        ≤ ∫ u in a..b, ‖((n + 1 : ℕ) : ℂ) ^ (-s) - (u : ℂ) ^ (-s)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hab
      _ ≤ ∫ _u in a..b, ((‖s‖ / s.re) * (a ^ (-s.re) - b ^ (-s.re))) :=
          intervalIntegral.integral_mono_on hab hcont.norm.intervalIntegrable
            intervalIntegrable_const hpoint
      _ = (b - a) * ((‖s‖ / s.re) * (a ^ (-s.re) - b ^ (-s.re))) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
      _ = (‖s‖ / s.re) * (a ^ (-s.re) - b ^ (-s.re)) := by rw [hba, one_mul]
  calc
    ‖s - 1‖ * ‖∫ u in a..b, (((n + 1 : ℕ) : ℂ) ^ (-s) - (u : ℂ) ^ (-s))‖
      ≤ ‖s - 1‖ * ((‖s‖ / s.re) * (a ^ (-s.re) - b ^ (-s.re))) :=
        mul_le_mul_of_nonneg_left hint_le (norm_nonneg _)
    _ = ‖s - 1‖ * (‖s‖ / s.re) * (((n + 1 : ℕ) : ℝ) ^ (-s.re) - ((n + 2 : ℕ) : ℝ) ^ (-s.re)) := by
        simp only [a, b]; ring

private lemma norm_zetaTerm_le_rpow {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    ‖zetaTerm s n‖ ≤ ‖s - 1‖ * ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-(s.re + 1)) := by
  set a : ℝ := ((n + 1 : ℕ) : ℝ)
  set b : ℝ := ((n + 2 : ℕ) : ℝ)
  have ha : 0 < a := Nat.cast_pos.mpr (by omega)
  have hab : a ≤ b := by simp only [a, b]; exact_mod_cast (by omega : n + 1 ≤ n + 2)
  have hba : b - a = 1 := by simp only [a, b]; push_cast; ring
  rw [zetaTerm_eq_integral, norm_mul]
  have hcont : ContinuousOn (fun u : ℝ => ((n + 1 : ℕ) : ℂ) ^ (-s) - (u : ℂ) ^ (-s))
      (Set.uIcc a b) := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hxpos : 0 < x := lt_of_lt_of_le ha hx.1
    have heq : (fun u : ℝ => (u : ℂ) ^ (-s)) =ᶠ[𝓝 x]
        (fun u : ℝ => Complex.exp (-s * (Real.log u : ℂ))) := by
      filter_upwards [isOpen_Ioi.mem_nhds hxpos] with u hu
      exact ofReal_cpow_eq_cexp hu (-s)
    exact (continuousAt_const.sub ((Complex.continuous_exp.continuousAt.comp
      (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp
        (Real.continuousAt_log hxpos.ne')))).congr heq.symm)).continuousWithinAt
  have hpoint : ∀ u ∈ Set.Icc a b,
      ‖((n + 1 : ℕ) : ℂ) ^ (-s) - (u : ℂ) ^ (-s)‖ ≤ ‖s‖ * a ^ (-(s.re + 1)) := by
    intro u hu
    have hu1 : u ≤ a + 1 := by linarith [hu.2]
    simpa [a] using norm_ofReal_cpow_neg_sub_le_rpow ha hu.1 hu1 hs
  have hint_le :
      ‖∫ u in a..b, (((n + 1 : ℕ) : ℂ) ^ (-s) - (u : ℂ) ^ (-s))‖ ≤ ‖s‖ * a ^ (-(s.re + 1)) := by
    calc
      ‖∫ u in a..b, (((n + 1 : ℕ) : ℂ) ^ (-s) - (u : ℂ) ^ (-s))‖
        ≤ ∫ u in a..b, ‖((n + 1 : ℕ) : ℂ) ^ (-s) - (u : ℂ) ^ (-s)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hab
      _ ≤ ∫ _u in a..b, (‖s‖ * a ^ (-(s.re + 1))) :=
          intervalIntegral.integral_mono_on hab hcont.norm.intervalIntegrable
            intervalIntegrable_const hpoint
      _ = (b - a) * (‖s‖ * a ^ (-(s.re + 1))) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
      _ = ‖s‖ * a ^ (-(s.re + 1)) := by rw [hba, one_mul]
  calc
    ‖s - 1‖ * ‖∫ u in a..b, (((n + 1 : ℕ) : ℂ) ^ (-s) - (u : ℂ) ^ (-s))‖
      ≤ ‖s - 1‖ * (‖s‖ * a ^ (-(s.re + 1))) := mul_le_mul_of_nonneg_left hint_le (norm_nonneg _)
    _ = ‖s - 1‖ * ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-(s.re + 1)) := by simp only [a]; ring

private lemma summable_zetaTerm {s : ℂ} (hs : 0 < s.re) : Summable (zetaTerm s) := by
  have hmaj : Summable (fun n : ℕ =>
      ‖s - 1‖ * (‖s‖ / s.re) * (((n + 1 : ℕ) : ℝ) ^ (-s.re) - ((n + 2 : ℕ) : ℝ) ^ (-s.re))) := by
    have h0 : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-s.re) - ((n + 2 : ℕ) : ℝ) ^ (-s.re)) := by
      simpa using (hasSum_rpow_neg_sub_succ 0 hs).summable
    exact h0.mul_left _
  exact (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_zetaTerm_le hs) hmaj).of_norm

private def zetaFactorLocal (s : ℂ) : ℂ :=
  Function.update (fun w : ℂ => (w - 1) * riemannZeta w) 1 1 s

private lemma differentiable_zetaFactorLocal : Differentiable ℂ zetaFactorLocal := by
  let f : ℂ → ℂ := fun w => (w - 1) * riemannZeta w
  have hlim : limUnder (𝓝[≠] (1 : ℂ)) f = 1 := riemannZeta_residue_one.limUnder_eq
  have hdiff : DifferentiableOn ℂ f (Set.univ \ {1}) := by
    intro w hw
    exact ((differentiableAt_id.sub (differentiableAt_const 1)).mul
      (differentiableAt_riemannZeta hw.2)).differentiableWithinAt
  have ho : (fun w => f w - f 1) =o[𝓝[≠] (1 : ℂ)] (fun w => (w - 1)⁻¹) := by
    rw [Asymptotics.isLittleO_iff_tendsto']
    · have h1 : Tendsto (fun w : ℂ => f w - f 1) (𝓝[≠] 1) (𝓝 (1 - f 1)) :=
        riemannZeta_residue_one.sub_const (f 1)
      have h2 : Tendsto (fun w : ℂ => w - 1) (𝓝[≠] 1) (𝓝 (1 - 1)) :=
        (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).sub_const 1
      have h3 : Tendsto (fun w : ℂ => (f w - f 1) * (w - 1)) (𝓝[≠] 1) (𝓝 ((1 - f 1) * (1 - 1))) :=
        h1.mul h2
      simpa [div_inv_eq_mul] using h3
    · filter_upwards [self_mem_nhdsWithin] with w hw hinv
      exact False.elim (inv_ne_zero (sub_ne_zero.mpr hw) hinv)
  have hupd := Complex.differentiableOn_update_limUnder_of_isLittleO Filter.univ_mem hdiff ho
  rw [hlim] at hupd
  exact differentiableOn_univ.mp hupd

private lemma zetaFactorLocal_eq_one_add_tsum_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    zetaFactorLocal s = 1 + ∑' n : ℕ, zetaTerm s n := by
  have hs0 : 0 < s.re := by linarith
  have hs1 : s ≠ 1 := by
    intro h
    rw [h, Complex.one_re] at hs
    linarith
  simp only [zetaFactorLocal, Function.update_of_ne hs1]
  have hsum_zeta : HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℂ) ^ (-s)) (riemannZeta s) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    have hsumm : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℂ) ^ (-s)) := by
      have hr : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-s.re)) := by
        have h1 := (Real.summable_nat_rpow_inv.mpr hs).comp_injective Nat.succ_injective
        refine h1.congr fun n => ?_
        simp only [Function.comp_apply, Real.rpow_neg (Nat.cast_nonneg (n + 1))]
      refine Summable.of_norm ?_
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hr
      rw [norm_nat_cpow (by omega), Complex.neg_re]
    have hcongr : (fun n : ℕ => ((n + 1 : ℕ) : ℂ) ^ (-s)) =
        (fun n : ℕ => (1 : ℂ) / ((n : ℂ) + 1) ^ s) := by
      ext n
      push_cast
      rw [one_div, Complex.cpow_neg]
    rw [← hcongr]
    exact hsumm.hasSum
  have htend1 : Tendsto
      (fun N : ℕ => (s - 1) * ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℂ) ^ (-s))
      atTop (𝓝 ((s - 1) * riemannZeta s)) :=
    hsum_zeta.tendsto_sum_nat.const_mul (s - 1)
  have htend2 : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℂ) ^ (1 - s)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hcast : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ)) atTop atTop := by
      refine tendsto_atTop_atTop.mpr fun b => ?_
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt b
      refine ⟨N₀, fun N hN => ?_⟩
      have : (N₀ : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N₀ ≤ N + 1)
      linarith
    have hpos : 0 < s.re - 1 := by linarith
    have hnorm : (fun N : ℕ => ‖((N + 1 : ℕ) : ℂ) ^ (1 - s)‖) =
        (fun N : ℕ => ((N + 1 : ℕ) : ℝ) ^ (-(s.re - 1))) := by
      ext N
      rw [norm_nat_cpow (by omega)]
      congr 1
      simp only [Complex.sub_re, Complex.one_re]
      ring
    rw [hnorm]
    exact (tendsto_rpow_neg_atTop hpos).comp hcast
  have htend_rhs : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, zetaTerm s n)
      atTop (𝓝 ((s - 1) * riemannZeta s + 0 - 1)) := by
    simp_rw [sum_zetaTerm_range]
    exact (htend1.add htend2).sub tendsto_const_nhds
  have htend_lhs : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, zetaTerm s n)
      atTop (𝓝 (∑' n : ℕ, zetaTerm s n)) :=
    (summable_zetaTerm hs0).hasSum.tendsto_sum_nat
  have heq := tendsto_nhds_unique htend_rhs htend_lhs
  linear_combination heq

private lemma zetaFactorLocal_eq_one_add_tsum {s : ℂ} (hs : 0 < s.re) :
    zetaFactorLocal s = 1 + ∑' n : ℕ, zetaTerm s n := by
  let U : Set ℂ := {z : ℂ | (0 : ℝ) < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hF_an : AnalyticOnNhd ℂ zetaFactorLocal U :=
    differentiable_zetaFactorLocal.differentiableOn.analyticOnNhd hU_open
  have hG_diff : DifferentiableOn ℂ (fun z => 1 + ∑' n : ℕ, zetaTerm z n) U := by
    refine (differentiableOn_const 1).add ?_
    refine differentiableOn_tsum_of_locally_dominated hU_open ?_ ?_
    · intro n
      refine Differentiable.differentiableOn ?_
      unfold zetaTerm
      have hc1 : (((n + 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hc2 : (((n + 2 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact (((differentiable_id.sub (differentiable_const 1)).mul
        (differentiable_const_cpow_neg hc1)).add
        (differentiable_const_cpow_one_sub hc2)).sub
        (differentiable_const_cpow_one_sub hc1)
    · intro s₀ hs₀
      have hs₀_pos : 0 < s₀.re := hs₀
      set δ : ℝ := s₀.re / 2 with hδ_def
      have hδ : 0 < δ := by positivity
      refine ⟨Metric.ball s₀ δ, nhdsWithin_le_nhds (Metric.ball_mem_nhds s₀ hδ),
        fun n => (‖s₀‖ + δ + 1) * (‖s₀‖ + δ) * ((n + 1 : ℕ) : ℝ) ^ (-(δ + 1)), ?_, ?_⟩
      · have h1 : Summable (fun k : ℕ => ((k : ℝ) ^ (δ + 1))⁻¹) :=
          Real.summable_nat_rpow_inv.mpr (by linarith)
        have h2 : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-(δ + 1))) := by
          have h2' := h1.comp_injective Nat.succ_injective
          refine h2'.congr fun n => ?_
          simp only [Function.comp_apply, Real.rpow_neg (Nat.cast_nonneg (n + 1))]
        exact h2.mul_left _
      · intro n z hz
        have hdist : ‖z - s₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        have hre_diff : |z.re - s₀.re| ≤ ‖z - s₀‖ := by
          rw [← Complex.sub_re, Complex.norm_eq_abs]
          exact Complex.abs_re_le_abs (z - s₀)
        have hz_re : δ < z.re := by
          have h1 : s₀.re - z.re ≤ |z.re - s₀.re| := by
            rw [abs_sub_comm]; exact le_abs_self _
          linarith
        have hz_pos : 0 < z.re := lt_trans hδ hz_re
        have hz_norm : ‖z‖ ≤ ‖s₀‖ + δ := by
          have := norm_sub_norm_le z s₀
          linarith
        have hz_sub1 : ‖z - 1‖ ≤ ‖s₀‖ + δ + 1 := by
          calc
            ‖z - 1‖ ≤ ‖z‖ + ‖(1 : ℂ)‖ := norm_sub_le z 1
            _ = ‖z‖ + 1 := by simp
            _ ≤ ‖s₀‖ + δ + 1 := by linarith
        have hbase := norm_zetaTerm_le_rpow hz_pos n
        have hrpow_le : ((n + 1 : ℕ) : ℝ) ^ (-(z.re + 1)) ≤ ((n + 1 : ℕ) : ℝ) ^ (-(δ + 1)) := by
          refine Real.rpow_le_rpow_of_exponent_le ?_ (by linarith)
          exact_mod_cast (by omega : 1 ≤ n + 1)
        calc
          ‖zetaTerm z n‖ ≤ ‖z - 1‖ * ‖z‖ * ((n + 1 : ℕ) : ℝ) ^ (-(z.re + 1)) := hbase
          _ ≤ (‖s₀‖ + δ + 1) * (‖s₀‖ + δ) * ((n + 1 : ℕ) : ℝ) ^ (-(δ + 1)) := by
            refine mul_le_mul ?_ hrpow_le (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
            exact mul_le_mul hz_sub1 hz_norm (norm_nonneg z) (by positivity)
  have hG_an : AnalyticOnNhd ℂ (fun z => 1 + ∑' n : ℕ, zetaTerm z n) U :=
    hG_diff.analyticOnNhd hU_open
  have h2_mem : (2 : ℂ) ∈ U := by change (0 : ℝ) < (2 : ℂ).re; norm_num
  have hev : zetaFactorLocal =ᶠ[𝓝 (2 : ℂ)] (fun z => 1 + ∑' n : ℕ, zetaTerm z n) := by
    have hopen1 : IsOpen {z : ℂ | (1 : ℝ) < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmem1 : (2 : ℂ) ∈ {z : ℂ | (1 : ℝ) < z.re} := by
      change (1 : ℝ) < (2 : ℂ).re; norm_num
    filter_upwards [hopen1.mem_nhds hmem1] with z hz
    exact zetaFactorLocal_eq_one_add_tsum_of_one_lt_re hz
  exact hF_an.eqOn_of_preconnected_of_eventuallyEq hG_an isPreconnected_re_pos h2_mem hev hs

end RiemannZetaBound


/-! ### Euler--Maclaurin truncation of `ζ` -/

private lemma boundary_core {t σ : ℝ} (ht3 : 3 ≤ t) (hσlo : (1 / 2 : ℝ) ≤ σ)
    (N : ℕ) (hNle : (N : ℝ) ≤ t) (hNge : t ≤ ((N + 1 : ℕ) : ℝ)) :
    ((N + 1 : ℕ) : ℝ) ^ (1 - σ) ≤ 2 * t ^ (1 - σ) := by
  have htpos : 0 < t := by linarith
  have hN1pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by
    have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
    have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    linarith
  have hN1le : ((N + 1 : ℕ) : ℝ) ≤ 2 * t := by
    have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
    linarith
  have hpow_nonneg : 0 ≤ t ^ (1 - σ) := Real.rpow_nonneg htpos.le _
  rcases le_total σ 1 with hle | hge
  · have hexp_nonneg : 0 ≤ 1 - σ := by linarith
    have h1 : ((N + 1 : ℕ) : ℝ) ^ (1 - σ) ≤ (2 * t) ^ (1 - σ) :=
      Real.rpow_le_rpow hN1pos.le hN1le hexp_nonneg
    have h2 : (2 * t) ^ (1 - σ) ≤ 2 * t ^ (1 - σ) := by
      rw [Real.mul_rpow (by norm_num) htpos.le]
      have h3 : (2 : ℝ) ^ (1 - σ) ≤ 2 := by
        have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (by linarith : 1 - σ ≤ (1 : ℝ))
        simpa using h
      nlinarith [hpow_nonneg]
    linarith
  · have hexp_nonpos : 1 - σ ≤ 0 := by linarith
    have h1 : ((N + 1 : ℕ) : ℝ) ^ (1 - σ) ≤ t ^ (1 - σ) :=
      Real.rpow_le_rpow_of_nonpos htpos hNge hexp_nonpos
    nlinarith [hpow_nonneg]

private lemma tail_core {t σ B : ℝ} (ht3 : 3 ≤ t) (hσlo : (1 / 2 : ℝ) ≤ σ)
    (N : ℕ) (hNge : t ≤ ((N + 1 : ℕ) : ℝ)) (hB : B ≤ t + 2) :
    B / σ * ((N + 1 : ℕ) : ℝ) ^ (-σ) ≤ 6 * t ^ (1 - σ) := by
  have ht1 : 1 ≤ t := by linarith
  have htpos : 0 < t := by linarith
  have hσpos : 0 < σ := by linarith
  have hN1pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by
    have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
    have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    linarith
  have hfrac : B / σ ≤ 2 * t + 4 := by
    rw [div_le_iff₀ hσpos]
    nlinarith
  have hN1neg : ((N + 1 : ℕ) : ℝ) ^ (-σ) ≤ t ^ (-σ) :=
    Real.rpow_le_rpow_of_nonpos htpos hNge (by linarith)
  have hstep : B / σ * ((N + 1 : ℕ) : ℝ) ^ (-σ) ≤ (2 * t + 4) * t ^ (-σ) :=
    mul_le_mul hfrac hN1neg (Real.rpow_nonneg hN1pos.le _) (by linarith)
  have hsplit : (2 * t + 4) * t ^ (-σ) = 2 * t ^ (1 - σ) + 4 * t ^ (-σ) := by
    have hpow : t ^ (1 - σ) = t * t ^ (-σ) := by
      have h := Real.rpow_add htpos 1 (-σ)
      rw [show (1 : ℝ) + (-σ) = 1 - σ by ring] at h
      rw [h, Real.rpow_one]
    rw [hpow]
    ring
  have hdecay : t ^ (-σ) ≤ t ^ (1 - σ) :=
    Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
  calc
    B / σ * ((N + 1 : ℕ) : ℝ) ^ (-σ) ≤ (2 * t + 4) * t ^ (-σ) := hstep
    _ = 2 * t ^ (1 - σ) + 4 * t ^ (-σ) := hsplit
    _ ≤ 2 * t ^ (1 - σ) + 4 * t ^ (1 - σ) := by linarith
    _ = 6 * t ^ (1 - σ) := by ring

private lemma mul_div_self_right (a b : ℝ) (hb : b ≠ 0) : b * a / b = a := by
  field_simp

/-- For `1/2 ≤ Re s ≤ 2` and `3 ≤ |Im s|`, truncating the Dirichlet series of `ζ(s)` at
`⌊|Im s|⌋` leaves an error `O(|Im s|^{1 - Re s})`. -/
def ZetaTruncBoundStatement : Prop :=
  ∃ C > 0, ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 2 → 3 ≤ |s.im| →
    ‖riemannZeta s - ∑ n ∈ Finset.Ioc 0 ⌊|s.im|⌋₊, (n : ℂ) ^ (-s)‖ ≤
      C * (|s.im| ^ (1 - s.re) + 1)

private lemma abs_im_le_norm_sub_one (z : ℂ) : |z.im| ≤ ‖z - 1‖ := by
  have h := Complex.abs_im_le_abs (z - 1)
  rw [Complex.sub_im, Complex.one_im, sub_zero] at h
  simpa [Complex.norm_eq_abs] using h

theorem zeta_trunc_bound : ZetaTruncBoundStatement := by
  refine ⟨8, by norm_num, ?_⟩
  intro s hlo hhi ht
  set t : ℝ := |s.im| with ht_def
  have ht3 : 3 ≤ t := ht
  have ht1 : 1 ≤ t := by linarith
  have htpos : 0 < t := by linarith
  set N : ℕ := ⌊t⌋₊ with hN_def
  have hN3 : 3 ≤ N := Nat.le_floor ht3
  have hNle : (N : ℝ) ≤ t := Nat.floor_le (le_of_lt htpos)
  have hσpos : 0 < s.re := by linarith
  have hs1 : s ≠ 1 := by
    intro h
    rw [h] at ht_def
    simp at ht_def
    linarith
  have hN1ge : t ≤ ((N + 1 : ℕ) : ℝ) := by
    have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
    have hNlt : t < (N : ℝ) + 1 := by
      rw [hN_def]
      exact Nat.lt_floor_add_one t
    linarith
  have hden_t : t ≤ ‖s - 1‖ := abs_im_le_norm_sub_one s
  have hden_pos : 0 < ‖s - 1‖ := by linarith
  have hden_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  -- The Euler--Maclaurin expansion `(s - 1) * ζ(s) = 1 + ∑' n, zetaTerm s n`.
  have hfactor := zetaFactorLocal_eq_one_add_tsum (s := s) hσpos
  have h1 : (s - 1) * riemannZeta s = 1 + ∑' n : ℕ, zetaTerm s n := by
    simpa [zetaFactorLocal, Function.update_of_ne hs1] using hfactor
  have hsumsplit : ∑' n : ℕ, zetaTerm s n =
      ∑ n ∈ Finset.range N, zetaTerm s n + ∑' k : ℕ, zetaTerm s (k + N) := by
    exact (sum_add_tsum_nat_add N (summable_zetaTerm hσpos)).symm
  have hrange : ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℂ) ^ (-s) =
      ∑ n ∈ Finset.Ioc 0 N, (n : ℂ) ^ (-s) := by
    refine Finset.sum_bij (fun n _ => n + 1) ?_ ?_ ?_ ?_
    · intro n hn
      rw [Finset.mem_range] at hn
      refine Finset.mem_Ioc.mpr ⟨?_, ?_⟩
      · dsimp only; omega
      · dsimp only; omega
    · intro a _ b _ hab
      dsimp only at hab
      omega
    · intro b hb
      rw [Finset.mem_Ioc] at hb
      refine ⟨b - 1, ?_, ?_⟩
      · rw [Finset.mem_range]; omega
      · dsimp only; omega
    · intro n _
      rfl
  have h2 := sum_zetaTerm_range s N
  rw [hrange] at h2
  have hident : (s - 1) * (riemannZeta s - ∑ n ∈ Finset.Ioc 0 N, (n : ℂ) ^ (-s))
      = ((N + 1 : ℕ) : ℂ) ^ (1 - s) + ∑' k : ℕ, zetaTerm s (k + N) := by
    rw [mul_sub, h1, hsumsplit, h2]
    ring
  have hEq : riemannZeta s - ∑ n ∈ Finset.Ioc 0 N, (n : ℂ) ^ (-s) =
      (((N + 1 : ℕ) : ℂ) ^ (1 - s) + ∑' k : ℕ, zetaTerm s (k + N)) / (s - 1) := by
    rw [eq_div_iff hden_ne, mul_comm]
    exact hident
  -- Size of the boundary term.
  have hAnorm : ‖((N + 1 : ℕ) : ℂ) ^ (1 - s)‖ = ((N + 1 : ℕ) : ℝ) ^ (1 - s.re) := by
    rw [norm_nat_cpow (by omega : 1 ≤ N + 1), Complex.sub_re, Complex.one_re]
  have hA_bound : ‖((N + 1 : ℕ) : ℂ) ^ (1 - s)‖ ≤ ‖s - 1‖ * (2 * t ^ (1 - s.re)) := by
    rw [hAnorm, mul_comm]
    have hcore := boundary_core ht3 hlo N hNle hN1ge
    have hnorm_ge_one : (1 : ℝ) ≤ ‖s - 1‖ := by linarith
    have hpow_nonneg : 0 ≤ t ^ (1 - s.re) := Real.rpow_nonneg htpos.le _
    calc
      ((N + 1 : ℕ) : ℝ) ^ (1 - s.re) ≤ 2 * t ^ (1 - s.re) := hcore
      _ ≤ 2 * t ^ (1 - s.re) * ‖s - 1‖ := by nlinarith
  -- Size of the tail of the expansion.
  have hsumm_shift : Summable (fun k : ℕ => zetaTerm s (k + N)) :=
    (summable_zetaTerm hσpos).comp_injective (add_left_injective N)
  have hterm : ∀ k : ℕ, ‖zetaTerm s (k + N)‖ ≤
      ‖s - 1‖ * (‖s‖ / s.re) *
        ((((k + N) + 1 : ℕ) : ℝ) ^ (-s.re) - (((k + N) + 2 : ℕ) : ℝ) ^ (-s.re)) :=
    fun k => norm_zetaTerm_le hσpos (k + N)
  have h0 := hasSum_rpow_neg_sub_succ N hσpos
  have h0' : HasSum (fun k : ℕ =>
      (((k + N) + 1 : ℕ) : ℝ) ^ (-s.re) - (((k + N) + 2 : ℕ) : ℝ) ^ (-s.re))
      (((N + 1 : ℕ) : ℝ) ^ (-s.re)) := by
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h0
  have hcomp : HasSum (fun k : ℕ => ‖s - 1‖ * (‖s‖ / s.re) *
        ((((k + N) + 1 : ℕ) : ℝ) ^ (-s.re) - (((k + N) + 2 : ℕ) : ℝ) ^ (-s.re)))
      (‖s - 1‖ * (‖s‖ / s.re) * ((N + 1 : ℕ) : ℝ) ^ (-s.re)) :=
    h0'.mul_left _
  have hsumm_norm : Summable (fun k : ℕ => ‖zetaTerm s (k + N)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hcomp.summable
  have hTbound : ‖∑' k : ℕ, zetaTerm s (k + N)‖ ≤
      ‖s - 1‖ * (‖s‖ / s.re) * ((N + 1 : ℕ) : ℝ) ^ (-s.re) := by
    calc
      ‖∑' k : ℕ, zetaTerm s (k + N)‖ ≤ ∑' k : ℕ, ‖zetaTerm s (k + N)‖ :=
        norm_tsum_le_tsum_norm hsumm_norm
      _ ≤ ∑' k : ℕ, ‖s - 1‖ * (‖s‖ / s.re) *
            ((((k + N) + 1 : ℕ) : ℝ) ^ (-s.re) - (((k + N) + 2 : ℕ) : ℝ) ^ (-s.re)) :=
        tsum_le_tsum hterm hsumm_norm hcomp.summable
      _ = ‖s - 1‖ * (‖s‖ / s.re) * ((N + 1 : ℕ) : ℝ) ^ (-s.re) := hcomp.tsum_eq
  have hnorm_s : ‖s‖ ≤ t + 2 := by
    have h := Complex.abs_le_abs_re_add_abs_im s
    rw [abs_of_pos hσpos] at h
    rw [Complex.norm_eq_abs]
    linarith
  have htailnum := tail_core ht3 hlo N hN1ge hnorm_s
  have hT_bound : ‖∑' k : ℕ, zetaTerm s (k + N)‖ ≤ ‖s - 1‖ * (6 * t ^ (1 - s.re)) := by
    calc
      ‖∑' k : ℕ, zetaTerm s (k + N)‖ ≤
          ‖s - 1‖ * (‖s‖ / s.re) * ((N + 1 : ℕ) : ℝ) ^ (-s.re) := hTbound
      _ = ‖s - 1‖ * ((‖s‖ / s.re) * ((N + 1 : ℕ) : ℝ) ^ (-s.re)) := by ring
      _ ≤ ‖s - 1‖ * (6 * t ^ (1 - s.re)) :=
        mul_le_mul_of_nonneg_left htailnum (norm_nonneg _)
  -- Conclusion.
  have hsum_le : ‖((N + 1 : ℕ) : ℂ) ^ (1 - s) + ∑' k : ℕ, zetaTerm s (k + N)‖ ≤
      ‖s - 1‖ * (8 * t ^ (1 - s.re)) := by
    calc
      ‖((N + 1 : ℕ) : ℂ) ^ (1 - s) + ∑' k : ℕ, zetaTerm s (k + N)‖
          ≤ ‖((N + 1 : ℕ) : ℂ) ^ (1 - s)‖ + ‖∑' k : ℕ, zetaTerm s (k + N)‖ := norm_add_le _ _
      _ ≤ ‖s - 1‖ * (2 * t ^ (1 - s.re)) + ‖s - 1‖ * (6 * t ^ (1 - s.re)) :=
            add_le_add hA_bound hT_bound
      _ = ‖s - 1‖ * (8 * t ^ (1 - s.re)) := by ring
  calc
    ‖riemannZeta s - ∑ n ∈ Finset.Ioc 0 N, (n : ℂ) ^ (-s)‖
        = ‖(((N + 1 : ℕ) : ℂ) ^ (1 - s) + ∑' k : ℕ, zetaTerm s (k + N)) / (s - 1)‖ := by
          rw [hEq]
    _ = ‖((N + 1 : ℕ) : ℂ) ^ (1 - s) + ∑' k : ℕ, zetaTerm s (k + N)‖ / ‖s - 1‖ :=
          norm_div _ _
    _ ≤ ‖s - 1‖ * (8 * t ^ (1 - s.re)) / ‖s - 1‖ :=
          div_le_div_of_nonneg_right hsum_le (norm_nonneg _)
    _ = 8 * t ^ (1 - s.re) := mul_div_self_right _ _ (ne_of_gt hden_pos)
    _ ≤ 8 * (t ^ (1 - s.re) + 1) := by
          nlinarith [Real.rpow_nonneg htpos.le (1 - s.re)]

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

end
