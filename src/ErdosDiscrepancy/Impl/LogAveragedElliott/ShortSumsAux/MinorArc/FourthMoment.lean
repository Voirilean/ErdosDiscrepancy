import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MinorArc.Defs

/-!
# Fourth-moment bound (MRT arXiv:1503.05121v3, §3, (3.3))

Expanding `‖B_m‖⁴` over quadruples of primes, writing the four window integrals as one integral
over `ℝ⁴`, and summing the geometric progression in `m` pointwise gives the weight
`minInvDist (H / P) (N α)` with `N = p₁ + p₂ - p₃ - p₄`; the integrand is supported in a tube of
volume `O(X H³)`.
-/

noncomputable section
open scoped BigOperators Classical ComplexConjugate
open MeasureTheory Set
open ErdosDiscrepancy.Specs.LogAveragedElliott

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MinorArc

private lemma fm_norm_stdExp (z : ℝ) : ‖stdExp z‖ = 1 := Complex.norm_exp_ofReal_mul_I _

private lemma fm_stdExp_natCast_mul (m : ℕ) (z : ℝ) : stdExp (m * z) = stdExp z ^ m := by
  unfold stdExp
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma fm_stdExp_conj (z : ℝ) : conj (stdExp z) = stdExp (-z) := by
  unfold stdExp
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

private lemma fm_stdExp_add (a b : ℝ) : stdExp a * stdExp b = stdExp (a + b) := by
  unfold stdExp
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma fm_norm_stdExp_sub_one (z : ℝ) :
    ‖stdExp z - 1‖ = 2 * |Real.sin (Real.pi * z)| := by
  have h : ‖stdExp z - 1‖ ^ 2 = (2 * |Real.sin (Real.pi * z)|) ^ 2 := by
    rw [Complex.norm_eq_abs, Complex.sq_abs, Complex.normSq_apply]
    unfold stdExp
    rw [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im, mul_pow, sq_abs]
    have h1 : Real.cos (2 * Real.pi * z) = 1 - 2 * Real.sin (Real.pi * z) ^ 2 := by
      rw [mul_assoc, Real.cos_two_mul, Real.cos_sq']
      ring
    have h2 := Real.sin_sq_add_cos_sq (2 * Real.pi * z)
    linear_combination h2 - 2 * h1
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h

private lemma fm_two_mul_distToInt_le (z : ℝ) :
    2 * distToInt z ≤ |Real.sin (Real.pi * z)| := by
  unfold distToInt
  have h1 := Int.floor_le (z + 1 / 2)
  have h2 := Int.lt_floor_add_one (z + 1 / 2)
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k = ⌊z + 1 / 2⌋ := ⟨_, rfl⟩
  rw [← hk] at h1 h2 ⊢
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = z - k := ⟨_, rfl⟩
  rw [← hw]
  have hw2 : |w| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hs : |Real.sin (Real.pi * z)| = |Real.sin (Real.pi * w)| := by
    have e : Real.pi * z = Real.pi * w + k * Real.pi := by rw [hw]; ring
    have hk1 : |((-1 : ℝ)) ^ k| = 1 := by
      rw [← Real.norm_eq_abs, norm_zpow, norm_neg, norm_one, one_zpow]
    rw [e, Real.sin_add_int_mul_pi, abs_mul, hk1, one_mul]
  have h3 := Real.mul_le_sin (x := Real.pi * |w|) (by positivity)
    (by nlinarith [Real.pi_pos, abs_nonneg w])
  have e2 : 2 / Real.pi * (Real.pi * |w|) = 2 * |w| := by
    rw [← mul_assoc, div_mul_cancel₀ _ Real.pi_ne_zero]
  rw [e2] at h3
  have h4 : |Real.sin (Real.pi * w)| = |Real.sin (Real.pi * |w|)| := by
    rcases abs_cases w with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]
    · rw [h, mul_neg, Real.sin_neg, abs_neg]
  rw [hs, h4]
  exact h3.trans (le_abs_self _)

private lemma fm_norm_geom_le (z : ℝ) (a b : ℕ) (hab : a ≤ b) (hz : 0 < distToInt z) :
    ‖∑ m ∈ Finset.Icc a b, stdExp (m * z)‖ ≤ 1 / distToInt z := by
  have hs := fm_two_mul_distToInt_le z
  have hn : 4 * distToInt z ≤ ‖stdExp z - 1‖ := by
    rw [fm_norm_stdExp_sub_one]; linarith
  have hne : stdExp z ≠ 1 := by
    intro h
    rw [h, sub_self, norm_zero] at hn
    linarith
  simp_rw [fm_stdExp_natCast_mul]
  rw [← Nat.Ico_succ_right, geom_sum_Ico hne (Nat.le_succ_of_le hab), norm_div]
  have h2 : ‖stdExp z ^ b.succ - stdExp z ^ a‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, norm_pow, fm_norm_stdExp, one_pow, one_pow]
    norm_num
  calc _ ≤ 2 / (4 * distToInt z) := div_le_div₀ (by norm_num) h2 (by linarith) hn
    _ ≤ 1 / distToInt z := by
        rw [div_le_div_iff₀ (by linarith) hz]
        linarith

private lemma fm_norm_convex_sum_le (s : Finset ℕ) (z M : ℝ)
    (hconv : ∀ a ∈ s, ∀ b ∈ s, ∀ c : ℕ, a ≤ c → c ≤ b → c ∈ s)
    (hM : 1 ≤ M) (hlen : ∀ a ∈ s, ∀ b ∈ s, (b : ℝ) - a ≤ M) :
    ‖∑ m ∈ s, stdExp (m * z)‖ ≤ 2 * minInvDist M z := by
  have hM0 : 0 ≤ M := by linarith
  have hd0 : 0 ≤ distToInt z := abs_nonneg _
  have hmin0 : 0 ≤ minInvDist M z := by
    unfold minInvDist
    split_ifs
    · exact hM0
    · exact le_min hM0 (div_nonneg zero_le_one hd0)
  rcases s.eq_empty_or_nonempty with h | h
  · rw [h, Finset.sum_empty, norm_zero]
    linarith
  obtain ⟨lo, hlo⟩ : ∃ lo, lo = s.min' h := ⟨_, rfl⟩
  obtain ⟨hi, hhi⟩ : ∃ hi, hi = s.max' h := ⟨_, rfl⟩
  have hlom : lo ∈ s := hlo ▸ s.min'_mem h
  have hhim : hi ∈ s := hhi ▸ s.max'_mem h
  have hle : lo ≤ hi := by rw [hlo]; exact s.min'_le _ hhim
  have hs : s = Finset.Icc lo hi := by
    ext m
    rw [Finset.mem_Icc]
    constructor
    · intro hm
      exact ⟨hlo ▸ s.min'_le _ hm, hhi ▸ s.le_max' _ hm⟩
    · rintro ⟨h1, h2⟩
      exact hconv lo hlom hi hhim m h1 h2
  have htriv : ‖∑ m ∈ s, stdExp (m * z)‖ ≤ 2 * M := by
    have hcard : (s.card : ℝ) ≤ 2 * M := by
      have e : s.card = hi + 1 - lo := by
        rw [← Nat.card_Icc, ← hs]
      rw [e, Nat.cast_sub (by omega)]
      push_cast
      have := hlen lo hlom hi hhim
      linarith
    refine (norm_sum_le _ _).trans ?_
    simp only [fm_norm_stdExp, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact hcard
  unfold minInvDist
  split_ifs with hz
  · exact htriv
  have hz' : 0 < distToInt z := lt_of_le_of_ne hd0 (Ne.symm hz)
  have hg : ‖∑ m ∈ s, stdExp (m * z)‖ ≤ 1 / distToInt z := by
    rw [hs]
    exact fm_norm_geom_le z lo hi hle hz'
  have h0 : 0 ≤ 1 / distToInt z := div_nonneg zero_le_one hd0
  rcases min_cases M (1 / distToInt z) with ⟨h', _⟩ | ⟨h', _⟩
  · rw [h']; exact htriv
  · rw [h']; linarith

private def fmTube (X H : ℝ) (p1 p2 p3 p4 : ℕ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {x | x.1 ∈ Icc 0 X ∧
    x.2.1 ∈ Icc ((p2 : ℝ) / p1 * x.1 - 3 * H) ((p2 : ℝ) / p1 * x.1 + 3 * H) ∧
    x.2.2.1 ∈ Icc ((p3 : ℝ) / p1 * x.1 - 3 * H) ((p3 : ℝ) / p1 * x.1 + 3 * H) ∧
    x.2.2.2 ∈ Icc ((p4 : ℝ) / p1 * x.1 - 3 * H) ((p4 : ℝ) / p1 * x.1 + 3 * H)}

private lemma fm_tube_measurable (X H : ℝ) (p1 p2 p3 p4 : ℕ) :
    MeasurableSet (fmTube X H p1 p2 p3 p4) := by
  have hc : ∀ (r : ℝ) (f : ℝ × ℝ × ℝ × ℝ → ℝ), Measurable f →
      MeasurableSet {x : ℝ × ℝ × ℝ × ℝ | f x ∈ Icc (r * x.1 - 3 * H) (r * x.1 + 3 * H)} := by
    intro r f hf
    have h1 : Measurable fun x : ℝ × ℝ × ℝ × ℝ => r * x.1 - 3 * H :=
      (measurable_fst.const_mul r).sub_const _
    have h2 : Measurable fun x : ℝ × ℝ × ℝ × ℝ => r * x.1 + 3 * H :=
      (measurable_fst.const_mul r).add_const _
    exact (measurableSet_le h1 hf).inter (measurableSet_le hf h2)
  refine (measurable_fst measurableSet_Icc).inter
    ((hc _ _ ?_).inter ((hc _ _ ?_).inter (hc _ _ ?_)))
  · exact measurable_snd.fst
  · exact measurable_snd.snd.fst
  · exact measurable_snd.snd.snd

private lemma fm_tube_volume (X H : ℝ) (hH : 0 ≤ H) (p1 p2 p3 p4 : ℕ) :
    volume (fmTube X H p1 p2 p3 p4)
      = ENNReal.ofReal X * ENNReal.ofReal ((6 * H) ^ 3) := by
  have hTm := fm_tube_measurable X H p1 p2 p3 p4
  rw [Measure.volume_eq_prod, Measure.prod_apply hTm]
  have hsec : ∀ t : ℝ, volume (Prod.mk t ⁻¹' fmTube X H p1 p2 p3 p4) =
      (Icc 0 X).indicator (fun _ => ENNReal.ofReal ((6 * H) ^ 3)) t := by
    intro t
    by_cases ht : t ∈ Icc 0 X
    · rw [indicator_of_mem ht]
      have e : Prod.mk t ⁻¹' fmTube X H p1 p2 p3 p4
          = Icc ((p2 : ℝ) / p1 * t - 3 * H) ((p2 : ℝ) / p1 * t + 3 * H) ×ˢ
            (Icc ((p3 : ℝ) / p1 * t - 3 * H) ((p3 : ℝ) / p1 * t + 3 * H) ×ˢ
              Icc ((p4 : ℝ) / p1 * t - 3 * H) ((p4 : ℝ) / p1 * t + 3 * H)) := by
        ext y
        simp only [fmTube, mem_preimage, mem_setOf_eq, mem_prod, ht, true_and]
      have hv : ∀ c : ℝ, volume (Icc (c - 3 * H) (c + 3 * H)) = ENNReal.ofReal (6 * H) := by
        intro c
        rw [Real.volume_Icc]
        congr 1
        ring
      rw [e, Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod,
        Measure.prod_prod, hv, hv, hv]
      have h6 : (0 : ℝ) ≤ 6 * H := by linarith
      rw [← ENNReal.ofReal_mul h6, ← ENNReal.ofReal_mul h6]
      congr 1
      ring
    · rw [indicator_of_not_mem ht]
      have e : Prod.mk t ⁻¹' fmTube X H p1 p2 p3 p4 = ∅ := by
        ext y
        simp only [fmTube, mem_preimage, mem_setOf_eq, ht, false_and, mem_empty_iff_false]
      rw [e, measure_empty]
  simp_rw [hsec]
  rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc, sub_zero, mul_comm]

private lemma fm_quad_prod (u1 u2 u3 u4 : ℝ → ℂ) :
    (∫ x : ℝ × ℝ × ℝ × ℝ, u1 x.1 * (u2 x.2.1 * (u3 x.2.2.1 * u4 x.2.2.2)))
      = (∫ x, u1 x) * ((∫ x, u2 x) * ((∫ x, u3 x) * ∫ x, u4 x)) := by
  have e3 : (∫ w : ℝ × ℝ, u3 w.1 * u4 w.2) = (∫ x, u3 x) * ∫ x, u4 x :=
    integral_prod_mul u3 u4
  have e2 : (∫ y : ℝ × ℝ × ℝ, u2 y.1 * (u3 y.2.1 * u4 y.2.2))
      = (∫ x, u2 x) * ∫ w : ℝ × ℝ, u3 w.1 * u4 w.2 :=
    integral_prod_mul u2 (fun w : ℝ × ℝ => u3 w.1 * u4 w.2)
  have e1 : (∫ x : ℝ × ℝ × ℝ × ℝ, u1 x.1 * (u2 x.2.1 * (u3 x.2.2.1 * u4 x.2.2.2)))
      = (∫ x, u1 x) * ∫ y : ℝ × ℝ × ℝ, u2 y.1 * (u3 y.2.1 * u4 y.2.2) :=
    integral_prod_mul u1 (fun y : ℝ × ℝ × ℝ => u2 y.1 * (u3 y.2.1 * u4 y.2.2))
  rw [e1, e2, e3]

private lemma fm_quad_bound (X H P : ℝ) (hH : 1 ≤ H) (hP : 1 ≤ P) (hPH : P ≤ H) (hX : 0 ≤ X)
    (θ : ℝ → ℂ) (hθm : Measurable θ) (hθ : ∀ x : ℝ, ‖θ x‖ ≤ 1)
    (hsupp : ∀ x : ℝ, θ x ≠ 0 → x ∈ Set.Icc (0 : ℝ) X)
    (p1 p2 p3 p4 : ℕ) (h1 : P ≤ (p1 : ℝ) ∧ (p1 : ℝ) ≤ 2 * P)
    (h2 : (p2 : ℝ) ≤ 2 * P) (h3 : (p3 : ℝ) ≤ 2 * P) (h4 : (p4 : ℝ) ≤ 2 * P) (z : ℝ) :
    ‖∑ m ∈ (Finset.Icc 1 ⌊X / P⌋₊).filter (fun m : ℕ =>
        (m : ℝ) * p1 ≤ X ∧ (m : ℝ) * p2 ≤ X ∧ (m : ℝ) * p3 ≤ X ∧ (m : ℝ) * p4 ≤ X),
      stdExp (m * z) * (thetaWindow H θ (m * p1) * (thetaWindow H θ (m * p2) *
        (conj (thetaWindow H θ (m * p3)) * conj (thetaWindow H θ (m * p4)))))‖
      ≤ 432 * (X * H ^ 3) * minInvDist (H / P) z := by
  have hH0 : 0 ≤ H := by linarith
  have hp1 : (0 : ℝ) < p1 := lt_of_lt_of_le (by linarith) h1.1
  have hHP : 1 ≤ H / P := (one_le_div (by linarith)).mpr hPH
  obtain ⟨Mq, hMq⟩ : ∃ Mq : Finset ℕ, Mq = (Finset.Icc 1 ⌊X / P⌋₊).filter (fun m : ℕ =>
      (m : ℝ) * p1 ≤ X ∧ (m : ℝ) * p2 ≤ X ∧ (m : ℝ) * p3 ≤ X ∧ (m : ℝ) * p4 ≤ X) := ⟨_, rfl⟩
  rw [← hMq]
  obtain ⟨W, hW⟩ : ∃ W : ℕ → ℕ → ℝ → ℂ, ∀ (m p : ℕ),
      W m p = (Ioc ((m : ℝ) * p - H) ((m : ℝ) * p)).indicator θ :=
    ⟨fun m p => (Ioc ((m : ℝ) * p - H) ((m : ℝ) * p)).indicator θ, fun _ _ => rfl⟩
  have hWint : ∀ m p : ℕ, Integrable (W m p) := by
    intro m p
    have h1' : Integrable ((Ioc ((m : ℝ) * p - H) ((m : ℝ) * p)).indicator
        (fun _ => (1 : ℝ))) :=
      (integrable_indicator_iff measurableSet_Ioc).mpr
        (integrableOn_const.mpr (Or.inr measure_Ioc_lt_top))
    rw [hW]
    refine h1'.mono' (hθm.indicator measurableSet_Ioc).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Ioc ((m : ℝ) * p - H) ((m : ℝ) * p)
    · rw [indicator_of_mem hx, indicator_of_mem hx]; exact hθ x
    · rw [indicator_of_not_mem hx, indicator_of_not_mem hx, norm_zero]
  have hWc : ∀ m p : ℕ, Integrable (fun x => conj (W m p x)) := by
    intro m p
    refine (hWint m p).norm.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
    · exact Complex.continuous_conj.comp_aestronglyMeasurable (hWint m p).aestronglyMeasurable
    · rw [RCLike.norm_conj]
  have hwin : ∀ m p : ℕ, thetaWindow H θ ((m : ℝ) * p) = ∫ x, W m p x := by
    intro m p
    unfold thetaWindow
    rw [hW, intervalIntegral.integral_of_le (by linarith),
      integral_indicator measurableSet_Ioc]
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℝ × ℝ × ℝ × ℝ → ℂ, ∀ (m : ℕ) (x : ℝ × ℝ × ℝ × ℝ),
      F m x = W m p1 x.1 * (W m p2 x.2.1 * (conj (W m p3 x.2.2.1) * conj (W m p4 x.2.2.2))) :=
    ⟨fun m x => W m p1 x.1 * (W m p2 x.2.1 * (conj (W m p3 x.2.2.1) * conj (W m p4 x.2.2.2))),
      fun _ _ => rfl⟩
  have hFint : ∀ m : ℕ, Integrable (F m) := by
    intro m
    have h := (hWint m p1).prod_mul ((hWint m p2).prod_mul ((hWc m p3).prod_mul (hWc m p4)))
    have e : F m = fun x : ℝ × ℝ × ℝ × ℝ => W m p1 x.1 * (W m p2 x.2.1 *
        (conj (W m p3 x.2.2.1) * conj (W m p4 x.2.2.2))) := funext (hF m)
    rw [e]
    exact h
  have hsum : ∑ m ∈ Mq, stdExp (m * z) * (thetaWindow H θ (m * p1) * (thetaWindow H θ (m * p2) *
        (conj (thetaWindow H θ (m * p3)) * conj (thetaWindow H θ (m * p4)))))
      = ∫ x, ∑ m ∈ Mq, stdExp (m * z) * F m x := by
    rw [integral_finset_sum _ (fun m _ => (hFint m).const_mul _)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [integral_mul_left, hwin, hwin, hwin, hwin, ← integral_conj, ← integral_conj,
      ← fm_quad_prod]
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => (hF m x).symm)
  obtain ⟨box, hbox⟩ : ∃ box : ℕ → ℝ × ℝ × ℝ × ℝ → Prop, ∀ (m : ℕ) (x : ℝ × ℝ × ℝ × ℝ),
      box m x ↔ (x.1 ∈ Ioc ((m : ℝ) * p1 - H) ((m : ℝ) * p1) ∧
        x.2.1 ∈ Ioc ((m : ℝ) * p2 - H) ((m : ℝ) * p2) ∧
        x.2.2.1 ∈ Ioc ((m : ℝ) * p3 - H) ((m : ℝ) * p3) ∧
        x.2.2.2 ∈ Ioc ((m : ℝ) * p4 - H) ((m : ℝ) * p4)) :=
    ⟨_, fun _ _ => Iff.rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ × ℝ × ℝ × ℝ → ℂ, ∀ x : ℝ × ℝ × ℝ × ℝ,
      G x = θ x.1 * (θ x.2.1 * (conj (θ x.2.2.1) * conj (θ x.2.2.2))) :=
    ⟨_, fun _ => rfl⟩
  have hpt : ∀ x, (∑ m ∈ Mq, stdExp (m * z) * F m x)
      = G x * ∑ m ∈ Mq.filter (fun m => box m x), stdExp (m * z) := by
    intro x
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hF, hW, hW, hW, hW]
    by_cases hb : box m x
    · rw [if_pos hb, hG]
      obtain ⟨b1, b2, b3, b4⟩ := (hbox m x).mp hb
      rw [indicator_of_mem b1, indicator_of_mem b2, indicator_of_mem b3, indicator_of_mem b4]
      ring
    · rw [if_neg hb]
      rw [hbox, not_and_or, not_and_or, not_and_or] at hb
      rcases hb with h | h | h | h <;> rw [indicator_of_not_mem h] <;> simp
  have hmin0 : 0 ≤ minInvDist (H / P) z := by
    unfold minInvDist
    split_ifs
    · linarith
    · exact le_min (by linarith) (div_nonneg zero_le_one (abs_nonneg _))
  have hfib : ∀ x, ‖∑ m ∈ Mq.filter (fun m => box m x), stdExp (m * z)‖
      ≤ 2 * minInvDist (H / P) z := by
    intro x
    have hmem : ∀ m : ℕ, m ∈ Mq.filter (fun m => box m x) ↔
        ((1 ≤ m ∧ m ≤ ⌊X / P⌋₊) ∧ ((m : ℝ) * p1 ≤ X ∧ (m : ℝ) * p2 ≤ X ∧
          (m : ℝ) * p3 ≤ X ∧ (m : ℝ) * p4 ≤ X)) ∧ box m x := by
      intro m
      rw [Finset.mem_filter, hMq, Finset.mem_filter, Finset.mem_Icc]
    refine fm_norm_convex_sum_le _ z (H / P) ?_ hHP ?_
    · intro a ha b hb c hac hcb
      rw [hmem] at ha hb ⊢
      obtain ⟨⟨⟨ha1, _⟩, _⟩, hab⟩ := ha
      obtain ⟨⟨⟨_, hb2⟩, ⟨q1, q2, q3, q4⟩⟩, hbb⟩ := hb
      obtain ⟨a1, a2, a3, a4⟩ := (hbox _ _).mp hab
      obtain ⟨b1, b2, b3, b4⟩ := (hbox _ _).mp hbb
      have hac' : (a : ℝ) ≤ c := by exact_mod_cast hac
      have hcb' : (c : ℝ) ≤ b := by exact_mod_cast hcb
      have step : ∀ (p : ℕ) (y : ℝ), y ∈ Ioc ((a : ℝ) * p - H) ((a : ℝ) * p) →
          y ∈ Ioc ((b : ℝ) * p - H) ((b : ℝ) * p) →
          y ∈ Ioc ((c : ℝ) * p - H) ((c : ℝ) * p) := by
        intro p y ya yb
        have m1 := mul_le_mul_of_nonneg_right hcb' (Nat.cast_nonneg (α := ℝ) p)
        have m2 := mul_le_mul_of_nonneg_right hac' (Nat.cast_nonneg (α := ℝ) p)
        exact ⟨by linarith [yb.1], by linarith [ya.2]⟩
      have le_X : ∀ p : ℕ, (b : ℝ) * p ≤ X → (c : ℝ) * p ≤ X := fun p hp =>
        (mul_le_mul_of_nonneg_right hcb' (Nat.cast_nonneg p)).trans hp
      exact ⟨⟨⟨le_trans ha1 hac, le_trans hcb hb2⟩,
          ⟨le_X _ q1, le_X _ q2, le_X _ q3, le_X _ q4⟩⟩,
        (hbox _ _).mpr ⟨step _ _ a1 b1, step _ _ a2 b2, step _ _ a3 b3, step _ _ a4 b4⟩⟩
    · intro a ha b hb
      rw [hmem] at ha hb
      have a1 := ((hbox _ _).mp ha.2).1
      have b1 := ((hbox _ _).mp hb.2).1
      have key : ((b : ℝ) - a) * p1 ≤ H := by
        have := b1.1
        have := a1.2
        nlinarith
      rcases le_or_lt ((b : ℝ) - a) 0 with h | h
      · linarith
      · rw [le_div_iff₀ (by linarith)]
        exact le_trans (mul_le_mul_of_nonneg_left h1.1 h.le) key
  have hdom : ∀ x, ‖∑ m ∈ Mq, stdExp (m * z) * F m x‖
      ≤ (fmTube X H p1 p2 p3 p4).indicator (fun _ => 2 * minInvDist (H / P) z) x := by
    intro x
    rw [hpt]
    by_cases hzero : G x = 0 ∨ Mq.filter (fun m => box m x) = ∅
    · have : G x * ∑ m ∈ Mq.filter (fun m => box m x), stdExp (m * z) = 0 := by
        rcases hzero with h | h
        · rw [h, zero_mul]
        · rw [h, Finset.sum_empty, mul_zero]
      rw [this, norm_zero]
      exact indicator_nonneg (fun _ _ => by linarith) x
    rw [not_or] at hzero
    obtain ⟨hGx, hne⟩ := hzero
    obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hbm := (hbox _ _).mp (Finset.mem_filter.mp hm).2
    have hθ1 : θ x.1 ≠ 0 := fun h => hGx (by rw [hG, h, zero_mul])
    have hθ2 : θ x.2.1 ≠ 0 := fun h => hGx (by rw [hG, h, zero_mul, mul_zero])
    have hθ3 : θ x.2.2.1 ≠ 0 := fun h => hGx (by rw [hG, h]; simp)
    have hθ4 : θ x.2.2.2 ≠ 0 := fun h => hGx (by rw [hG, h]; simp)
    have hkey : ∀ (p : ℕ), (p : ℝ) ≤ 2 * P → ∀ y : ℝ,
        y ∈ Ioc ((m : ℝ) * p - H) ((m : ℝ) * p) →
        y ∈ Icc ((p : ℝ) / p1 * x.1 - 3 * H) ((p : ℝ) / p1 * x.1 + 3 * H) := by
      intro p hp y hy
      have hr0 : 0 ≤ (p : ℝ) / p1 := div_nonneg (Nat.cast_nonneg p) hp1.le
      have hr2 : (p : ℝ) / p1 ≤ 2 := by
        rw [div_le_iff₀ hp1]
        linarith [h1.1]
      have e : (p : ℝ) / p1 * ((m : ℝ) * p1) = (m : ℝ) * p := by
        field_simp
        ring
      have c1 := mul_le_mul_of_nonneg_left hbm.1.1.le hr0
      have c2 := mul_le_mul_of_nonneg_left hbm.1.2 hr0
      rw [mul_sub, e] at c1
      rw [e] at c2
      have c3 : (p : ℝ) / p1 * H ≤ 2 * H := mul_le_mul_of_nonneg_right hr2 hH0
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hxT : x ∈ fmTube X H p1 p2 p3 p4 :=
      ⟨hsupp _ hθ1, hkey p2 h2 _ hbm.2.1, hkey p3 h3 _ hbm.2.2.1, hkey p4 h4 _ hbm.2.2.2⟩
    rw [indicator_of_mem hxT, norm_mul]
    have hG1 : ‖G x‖ ≤ 1 := by
      rw [hG, norm_mul, norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj]
      exact mul_le_one₀ (hθ _) (mul_nonneg (norm_nonneg _)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
        (mul_le_one₀ (hθ _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (mul_le_one₀ (hθ _) (norm_nonneg _) (hθ _)))
    exact (mul_le_mul hG1 (hfib x) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hfin : volume (fmTube X H p1 p2 p3 p4) ≠ ⊤ := by
    rw [fm_tube_volume X H hH0]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hint : Integrable ((fmTube X H p1 p2 p3 p4).indicator
      (fun _ => 2 * minInvDist (H / P) z)) :=
    (integrable_indicator_iff (fm_tube_measurable _ _ _ _ _ _)).mpr
      (integrableOn_const.mpr (Or.inr hfin.lt_top))
  rw [hsum]
  refine (norm_integral_le_of_norm_le hint (Filter.Eventually.of_forall hdom)).trans ?_
  rw [integral_indicator_const _ (fm_tube_measurable _ _ _ _ _ _), fm_tube_volume X H hH0,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hX, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul]
  exact le_of_eq (by ring)

theorem fourth_moment : FourthMomentStatement := by
  refine ⟨432, by norm_num, ?_⟩
  intro X H P hX hH hP hPH g hg α θ hθm hθ hsupp Qset hQ
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℕ → ℂ, ∀ m p : ℕ, a m p =
      if (m : ℝ) * (p : ℝ) ≤ X then
        g p * stdExp (((m : ℝ) * (p : ℝ)) * α) * thetaWindow H θ ((m : ℝ) * (p : ℝ))
      else 0 := ⟨_, fun _ _ => rfl⟩
  have hB : ∀ m, blockB X H g α θ Qset m = ∑ p ∈ Qset, a m p := by
    intro m
    unfold blockB
    exact Finset.sum_congr rfl fun p _ => (ha m p).symm
  have key : ∀ (f h : ℕ → ℂ),
      (∑ p ∈ Qset, f p) * ((∑ p ∈ Qset, f p) * ((∑ p ∈ Qset, h p) * (∑ p ∈ Qset, h p)))
        = ∑ p1 ∈ Qset, ∑ p2 ∈ Qset, ∑ p3 ∈ Qset, ∑ p4 ∈ Qset,
            f p1 * (f p2 * (h p3 * h p4)) := by
    intro f h
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p1 _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p2 _ => ?_
    rw [Finset.sum_mul_sum]
    simp only [Finset.mul_sum]
  have hexp : ∀ m, ((‖blockB X H g α θ Qset m‖ ^ 4 : ℝ) : ℂ)
      = ∑ p1 ∈ Qset, ∑ p2 ∈ Qset, ∑ p3 ∈ Qset, ∑ p4 ∈ Qset,
          a m p1 * (a m p2 * (conj (a m p3) * conj (a m p4))) := by
    intro m
    rw [hB, ← key (a m) (fun p => conj (a m p)), ← map_sum]
    obtain ⟨S, hS⟩ : ∃ S : ℂ, S = ∑ p ∈ Qset, a m p := ⟨_, rfl⟩
    rw [← hS]
    have h := Complex.mul_conj' S
    push_cast
    linear_combination (-(‖S‖ : ℂ) ^ 2 - S * conj S) * h
  have hterm : ∀ (m p1 p2 p3 p4 : ℕ),
      a m p1 * (a m p2 * (conj (a m p3) * conj (a m p4)))
        = if (m : ℝ) * p1 ≤ X ∧ (m : ℝ) * p2 ≤ X ∧ (m : ℝ) * p3 ≤ X ∧ (m : ℝ) * p4 ≤ X then
            (g p1 * g p2 * conj (g p3) * conj (g p4)) *
              (stdExp (m * ((((p1 : ℤ) + (p2 : ℤ) - (p3 : ℤ) - (p4 : ℤ) : ℤ) : ℝ) * α)) *
                (thetaWindow H θ (m * p1) * (thetaWindow H θ (m * p2) *
                  (conj (thetaWindow H θ (m * p3)) * conj (thetaWindow H θ (m * p4))))))
          else 0 := by
    intro m p1 p2 p3 p4
    split_ifs with h
    · obtain ⟨h1, h2, h3, h4⟩ := h
      have e : stdExp (((m : ℝ) * p1) * α) * stdExp (((m : ℝ) * p2) * α)
            * conj (stdExp (((m : ℝ) * p3) * α)) * conj (stdExp (((m : ℝ) * p4) * α))
          = stdExp (m * ((((p1 : ℤ) + (p2 : ℤ) - (p3 : ℤ) - (p4 : ℤ) : ℤ) : ℝ) * α)) := by
        rw [fm_stdExp_conj, fm_stdExp_conj, fm_stdExp_add, fm_stdExp_add, fm_stdExp_add]
        congr 1
        push_cast
        ring
      rw [ha, ha, ha, ha, if_pos h1, if_pos h2, if_pos h3, if_pos h4, ← e]
      simp only [map_mul]
      ring
    · rw [not_and_or, not_and_or, not_and_or] at h
      rcases h with h | h | h | h
      · rw [ha m p1, if_neg h, zero_mul]
      · rw [ha m p2, if_neg h, zero_mul, mul_zero]
      · rw [ha m p3, if_neg h, map_zero, zero_mul, mul_zero, mul_zero]
      · rw [ha m p4, if_neg h, map_zero, mul_zero, mul_zero, mul_zero]
  have htotal : ((∑ m ∈ Finset.Icc 1 ⌊X / P⌋₊, ‖blockB X H g α θ Qset m‖ ^ 4 : ℝ) : ℂ)
      = ∑ p1 ∈ Qset, ∑ p2 ∈ Qset, ∑ p3 ∈ Qset, ∑ p4 ∈ Qset,
          ∑ m ∈ Finset.Icc 1 ⌊X / P⌋₊,
            a m p1 * (a m p2 * (conj (a m p3) * conj (a m p4))) := by
    rw [Complex.ofReal_sum]
    simp_rw [hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p1 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p2 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p3 _ => ?_
    rw [Finset.sum_comm]
  have hq : ∀ p1 ∈ Qset, ∀ p2 ∈ Qset, ∀ p3 ∈ Qset, ∀ p4 ∈ Qset,
      ‖∑ m ∈ Finset.Icc 1 ⌊X / P⌋₊, a m p1 * (a m p2 * (conj (a m p3) * conj (a m p4)))‖
        ≤ 432 * (X * H ^ 3) * minInvDist (H / P)
          ((((p1 : ℤ) + (p2 : ℤ) - (p3 : ℤ) - (p4 : ℤ) : ℤ) : ℝ) * α) := by
    intro p1 h1 p2 h2 p3 h3 p4 h4
    have hg1 : ∀ p ∈ Qset, ‖g p‖ ≤ 1 := fun p hp => hg p (hQ p hp).1.one_le
    simp_rw [hterm]
    rw [← Finset.sum_filter, ← Finset.mul_sum, norm_mul]
    have hc : ‖g p1 * g p2 * conj (g p3) * conj (g p4)‖ ≤ 1 := by
      rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj]
      exact mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (hg1 _ h1) (norm_nonneg _) (hg1 _ h2))
        (norm_nonneg _) (hg1 _ h3)) (norm_nonneg _) (hg1 _ h4)
    refine (mul_le_of_le_one_left (norm_nonneg _) hc).trans ?_
    exact fm_quad_bound X H P hH hP hPH (by linarith) θ hθm hθ hsupp p1 p2 p3 p4
      ⟨(hQ p1 h1).2.1, (hQ p1 h1).2.2⟩ (hQ p2 h2).2.2 (hQ p3 h3).2.2 (hQ p4 h4).2.2 _
  have hreal : ∑ m ∈ Finset.Icc 1 ⌊X / P⌋₊, ‖blockB X H g α θ Qset m‖ ^ 4
      = ‖((∑ m ∈ Finset.Icc 1 ⌊X / P⌋₊, ‖blockB X H g α θ Qset m‖ ^ 4 : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg]
    exact Finset.sum_nonneg fun _ _ => by positivity
  rw [hreal, htotal]
  simp only [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p1 h1 => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p2 h2 => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p3 h3 => ?_)
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun p4 h4 => hq p1 h1 p2 h2 p3 h3 p4 h4)

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MinorArc
