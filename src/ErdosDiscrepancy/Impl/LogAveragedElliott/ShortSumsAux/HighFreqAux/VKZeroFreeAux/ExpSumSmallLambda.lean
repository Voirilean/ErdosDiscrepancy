import Mathlib
set_option maxHeartbeats 4000000

noncomputable section
open scoped BigOperators Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

local instance : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩

private def phaseExp (x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

private lemma phaseExp_norm (x : ℝ) : ‖phaseExp x‖ = 1 := by
  unfold phaseExp
  exact Complex.norm_exp_ofReal_mul_I _

private lemma phaseExp_add (x y : ℝ) : phaseExp (x + y) = phaseExp x * phaseExp y := by
  unfold phaseExp
  have h : ((2 * Real.pi * (x + y) : ℝ) : ℂ)
      = ((2 * Real.pi * x : ℝ) : ℂ) + ((2 * Real.pi * y : ℝ) : ℂ) := by
    push_cast; ring
  rw [h, add_mul, Complex.exp_add]

private lemma phaseExp_neg (x : ℝ) : phaseExp (-x) = starRingEnd ℂ (phaseExp x) := by
  unfold phaseExp
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_neg]
  push_cast
  ring

private lemma phaseExp_eq_exp_M (x : ℝ) :
    phaseExp x = Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) := rfl

private lemma cos_one_sub_two_mul_sin_sq (x : ℝ) :
    1 - Real.cos (2 * x) = 2 * (Real.sin x) ^ 2 := by
  have := Real.sin_sq_add_cos_sq x
  have hc := Real.cos_two_mul x
  nlinarith

private lemma norm_one_sub_phaseExp_ge {d : ℝ} (hd : |d| ≤ 1 / 2) :
    4 * |d| ≤ ‖1 - phaseExp d‖ := by
  have hphase : phaseExp d = Complex.exp (((2 * Real.pi * d : ℝ) : ℂ) * Complex.I) := rfl
  have hre : (1 - phaseExp d).re = 1 - Real.cos (2 * Real.pi * d) := by
    rw [hphase]
    simp only [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re]
  have him : (1 - phaseExp d).im = - Real.sin (2 * Real.pi * d) := by
    rw [hphase]
    simp only [Complex.sub_im, Complex.one_im, Complex.exp_ofReal_mul_I_im]
    ring
  have hsq : ‖1 - phaseExp d‖ ^ 2 = 2 * (1 - Real.cos (2 * Real.pi * d)) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
    have h := Real.sin_sq_add_cos_sq (2 * Real.pi * d)
    nlinarith
  have hcos : 1 - Real.cos (2 * Real.pi * d) = 2 * (Real.sin (Real.pi * d)) ^ 2 := by
    have := cos_one_sub_two_mul_sin_sq (Real.pi * d)
    have h2 : 2 * (Real.pi * d) = 2 * Real.pi * d := by ring
    rwa [h2] at this
  have hsinlower : 2 * |d| ≤ |Real.sin (Real.pi * d)| := by
    have hx0 : 0 ≤ Real.pi * |d| := by positivity
    have hxle : Real.pi * |d| ≤ Real.pi / 2 := by
      nlinarith [abs_nonneg d, hd, Real.pi_pos]
    have hmul := Real.mul_le_sin hx0 hxle
    have hval : 2 / Real.pi * (Real.pi * |d|) = 2 * |d| := by
      field_simp [Real.pi_ne_zero]
      ring
    rw [hval] at hmul
    have habs : |Real.sin (Real.pi * d)| = Real.sin (Real.pi * |d|) := by
      rcases le_or_lt 0 d with hd0 | hdneg
      · rw [_root_.abs_of_nonneg hd0]
        rcases eq_or_lt_of_le hd0 with h0 | hpos0
        · subst h0; simp
        · have hd1 : d ≤ 1 / 2 := by rwa [_root_.abs_of_nonneg hd0] at hd
          have hs : 0 < Real.sin (Real.pi * d) :=
            Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos, hd1])
          rw [_root_.abs_of_pos hs]
      · rw [_root_.abs_of_neg hdneg]
        have hpos : 0 < -d := by linarith
        have hlt : Real.pi * (-d) < Real.pi := by
          have : -d ≤ 1 / 2 := by rw [_root_.abs_of_neg hdneg] at hd; linarith
          nlinarith [Real.pi_pos]
        have hspos : 0 < Real.sin (Real.pi * (-d)) := Real.sin_pos_of_pos_of_lt_pi (by positivity) hlt
        have heq : Real.pi * d = -(Real.pi * (-d)) := by ring
        rw [heq, Real.sin_neg, abs_neg, _root_.abs_of_pos hspos]
    rwa [habs]
  have hsqge : 16 * d ^ 2 ≤ ‖1 - phaseExp d‖ ^ 2 := by
    rw [hsq, hcos]
    have h1 : 4 * d ^ 2 ≤ (Real.sin (Real.pi * d)) ^ 2 := by
      have h := hsinlower
      have hsq2 : (2 * |d|) ^ 2 ≤ |Real.sin (Real.pi * d)| ^ 2 := by
        exact pow_le_pow_left₀ (by positivity) h 2
      have hsqabs : |Real.sin (Real.pi * d)| ^ 2 = (Real.sin (Real.pi * d)) ^ 2 := by
        rw [_root_.sq_abs]
      rw [hsqabs] at hsq2
      have : (2 * |d|) ^ 2 = 4 * d ^ 2 := by
        rw [mul_pow, sq_abs]; norm_num
      linarith
    linarith
  have hnonneg : 0 ≤ ‖1 - phaseExp d‖ := norm_nonneg _
  have h4 : (4 * |d|) ^ 2 ≤ ‖1 - phaseExp d‖ ^ 2 := by
    have : (4 * |d|) ^ 2 = 16 * d ^ 2 := by rw [mul_pow, sq_abs]; norm_num
    linarith
  have habs := abs_le_of_sq_le_sq h4 hnonneg
  simpa [_root_.abs_of_nonneg (by positivity : (0:ℝ) ≤ 4 * |d|)] using habs

private lemma phaseExp_ne_one_of_ne_zero {d : ℝ} (hd : |d| ≤ 1 / 2) (hpos : 0 < |d|) :
    phaseExp d ≠ 1 := by
  intro h
  have hnorm : ‖1 - phaseExp d‖ = 0 := by rw [h]; simp
  have := norm_one_sub_phaseExp_ge hd
  linarith

private lemma phaseExp_re (d : ℝ) : (phaseExp d).re = Real.cos (2 * Real.pi * d) := by
  unfold phaseExp; rw [Complex.exp_ofReal_mul_I_re]

private lemma phaseExp_im (d : ℝ) : (phaseExp d).im = Real.sin (2 * Real.pi * d) := by
  unfold phaseExp; rw [Complex.exp_ofReal_mul_I_im]

private lemma one_div_one_sub_phaseExp (d : ℝ) (hd : phaseExp d ≠ 1) :
    1 / (1 - phaseExp d) = 1 / 2 + Complex.I * ((Real.cot (Real.pi * d) : ℝ) : ℂ) / 2 := by
  set x : ℝ := Real.pi * d with hx
  set a : ℝ := Real.cos x with ha
  set b : ℝ := Real.sin x with hb
  have hcs : a ^ 2 + b ^ 2 = 1 := by
    have h := Real.sin_sq_add_cos_sq x
    rw [ha, hb]; linarith
  have hcos2 : Real.cos (2 * Real.pi * d) = a ^ 2 - b ^ 2 := by
    have h2 : 2 * Real.pi * d = 2 * x := by rw [hx]; ring
    rw [h2, Real.cos_two_mul, ← ha]
    nlinarith [hcs]
  have hsin2 : Real.sin (2 * Real.pi * d) = 2 * a * b := by
    have h2 : 2 * Real.pi * d = 2 * x := by rw [hx]; ring
    rw [h2, Real.sin_two_mul, ← ha, ← hb]
    ring
  have hq : (1 : ℂ) - phaseExp d = 2 * (b : ℂ) * ((b : ℂ) - Complex.I * (a : ℂ)) := by
    apply Complex.ext
    · simp [phaseExp_re, hcos2, hcs, Complex.mul_re, Complex.sub_re]
      nlinarith [hcs]
    · simp [phaseExp_im, hsin2, hcs, Complex.mul_im, Complex.sub_im]
      nlinarith [hcs]
  have hba : ((b : ℂ) - Complex.I * (a : ℂ)) * ((b : ℂ) + Complex.I * (a : ℂ)) = 1 := by
    apply Complex.ext
    · simp [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.I_re, Complex.I_im]
      nlinarith [hcs]
    · simp [Complex.mul_im, Complex.add_im, Complex.sub_im, Complex.I_re, Complex.I_im]
      ring
  have hb_ne : b ≠ 0 := by
    intro hb0
    apply hd
    have h := hq
    rw [hb0] at h
    simp at h
    exact (sub_eq_zero.mp h).symm
  have hbC_ne : (b : ℂ) ≠ 0 := by exact_mod_cast hb_ne
  have hba_ne : ((b : ℂ) - Complex.I * (a : ℂ)) ≠ 0 := by
    intro h0
    have := hba
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  have h2b_ne : (2 : ℂ) * (b : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hbC_ne
  have hden_ne : (2 : ℂ) * (b : ℂ) * ((b : ℂ) - Complex.I * (a : ℂ)) ≠ 0 :=
    mul_ne_zero h2b_ne hba_ne
  have hw : 1 / (1 - phaseExp d) = ((b : ℂ) + Complex.I * (a : ℂ)) / (2 * (b : ℂ)) := by
    rw [hq, div_eq_iff hden_ne]
    have hstep : ((b : ℂ) + Complex.I * (a : ℂ)) / (2 * (b : ℂ)) *
        (2 * (b : ℂ) * ((b : ℂ) - Complex.I * (a : ℂ)))
        = ((b : ℂ) + Complex.I * (a : ℂ)) * ((b : ℂ) - Complex.I * (a : ℂ)) := by
      rw [div_mul_eq_mul_div]
      have hre : ((b : ℂ) + Complex.I * (a : ℂ)) *
          (2 * (b : ℂ) * ((b : ℂ) - Complex.I * (a : ℂ)))
          = (2 * (b : ℂ)) * (((b : ℂ) + Complex.I * (a : ℂ)) * ((b : ℂ) - Complex.I * (a : ℂ))) := by ring
      rw [hre, mul_div_cancel_left₀ _ h2b_ne]
    rw [hstep, mul_comm, hba]
  have hcot : Real.cot (Real.pi * d) = a / b := by
    rw [Real.cot_eq_cos_div_sin, ← hx, ← ha, ← hb]
  have hR : (1 / 2 : ℂ) + Complex.I * ((Real.cot (Real.pi * d) : ℝ) : ℂ) / 2
      = ((b : ℂ) + Complex.I * (a : ℂ)) / (2 * (b : ℂ)) := by
    rw [hcot]
    push_cast
    rw [eq_div_iff h2b_ne]
    field_simp [hbC_ne]
    ring
    exact Or.inl trivial
  rw [hw, hR]


private lemma two_mul_abs_le_abs_sin_pi {d : ℝ} (hd : |d| ≤ 1 / 2) :
    2 * |d| ≤ |Real.sin (Real.pi * d)| := by
  have hx0 : 0 ≤ Real.pi * |d| := by positivity
  have hxle : Real.pi * |d| ≤ Real.pi / 2 := by
    nlinarith [abs_nonneg d, hd, Real.pi_pos]
  have hmul := Real.mul_le_sin hx0 hxle
  have hval : 2 / Real.pi * (Real.pi * |d|) = 2 * |d| := by
    field_simp [Real.pi_ne_zero]; ring
  rw [hval] at hmul
  have habs : |Real.sin (Real.pi * d)| = Real.sin (Real.pi * |d|) := by
    rcases le_or_lt 0 d with hd0 | hdneg
    · rw [_root_.abs_of_nonneg hd0]
      rcases eq_or_lt_of_le hd0 with h0 | hpos0
      · subst h0; simp
      · have hd1 : d ≤ 1 / 2 := by rwa [_root_.abs_of_nonneg hd0] at hd
        have hs : 0 < Real.sin (Real.pi * d) :=
          Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos, hd1])
        rw [_root_.abs_of_pos hs]
    · rw [_root_.abs_of_neg hdneg]
      have hpos : 0 < -d := by linarith
      have hlt : Real.pi * (-d) < Real.pi := by
        have hd1 : -d ≤ 1 / 2 := by rw [_root_.abs_of_neg hdneg] at hd; linarith
        nlinarith [Real.pi_pos]
      have hspos : 0 < Real.sin (Real.pi * (-d)) := Real.sin_pos_of_pos_of_lt_pi (by positivity) hlt
      have heq : Real.pi * d = -(Real.pi * (-d)) := by ring
      rw [heq, Real.sin_neg, abs_neg, _root_.abs_of_pos hspos]
  rwa [habs]

private lemma norm_one_div_one_sub_phaseExp_le {d : ℝ} (hd0 : 0 < |d|) (hd : |d| ≤ 1 / 2) :
    ‖1 / (1 - phaseExp d)‖ ≤ 1 / (4 * |d|) := by
  have hge := norm_one_sub_phaseExp_ge hd
  have hpos : 0 < ‖1 - phaseExp d‖ := by linarith
  have hpos' : 0 < 4 * |d| := by positivity
  simpa [one_div] using (one_div_le_one_div_of_le hpos' hge)

private lemma norm_one_div_one_sub_phaseExp_le' {d ρ : ℝ} (hd0 : ρ ≤ |d|) (hρ : 0 < ρ)
    (hd : |d| ≤ 1 / 2) :
    ‖1 / (1 - phaseExp d)‖ ≤ 1 / ρ := by
  have h := norm_one_div_one_sub_phaseExp_le (lt_of_lt_of_le hρ hd0) hd
  have hle : 1 / (4 * |d|) ≤ 1 / ρ := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  linarith

private lemma cot_bound {d : ℝ} (hd0 : 0 < |d|) (hd : |d| ≤ 1 / 2) :
    |Real.cot (Real.pi * d)| ≤ 1 / (2 * |d|) := by
  have hsin := two_mul_abs_le_abs_sin_pi hd
  have hsinpos : 0 < |Real.sin (Real.pi * d)| := by linarith [mul_pos (by norm_num : (0:ℝ)<2) hd0]
  rw [Real.cot_eq_cos_div_sin, _root_.abs_div]
  have hcos : |Real.cos (Real.pi * d)| ≤ 1 := Real.abs_cos_le_one _
  have h1 : |Real.cos (Real.pi * d)| / |Real.sin (Real.pi * d)| ≤ 1 / |Real.sin (Real.pi * d)| := by
    rw [div_le_div_iff hsinpos hsinpos]
    nlinarith [hsinpos]
  have h2 : 1 / |Real.sin (Real.pi * d)| ≤ 1 / (2 * |d|) := by
    apply one_div_le_one_div_of_le (by positivity) hsin
  linarith

private lemma phaseExp_ne_one_of_abs {d ρ : ℝ} (hd0 : ρ ≤ |d|) (hρ : 0 < ρ) (hd : |d| ≤ 1 / 2) :
    phaseExp d ≠ 1 :=
  phaseExp_ne_one_of_ne_zero (d := d) hd (lt_of_lt_of_le hρ hd0)

private lemma w_eq (d : ℝ) (hd : phaseExp d ≠ 1) :
    1 / (1 - phaseExp d) = 1 / 2 + Complex.I * ((Real.cot (Real.pi * d) : ℝ) : ℂ) / 2 :=
  one_div_one_sub_phaseExp d hd

private lemma w_sub_w_norm (d1 d2 : ℝ) (h1 : phaseExp d1 ≠ 1) (h2 : phaseExp d2 ≠ 1) :
    ‖1 / (1 - phaseExp d2) - 1 / (1 - phaseExp d1)‖
      = |Real.cot (Real.pi * d2) - Real.cot (Real.pi * d1)| / 2 := by
  rw [one_div_one_sub_phaseExp d2 h2, one_div_one_sub_phaseExp d1 h1]
  have h : (1 / 2 : ℂ) + Complex.I * ((Real.cot (Real.pi * d2) : ℝ) : ℂ) / 2
        - (1 / 2 + Complex.I * ((Real.cot (Real.pi * d1) : ℝ) : ℂ) / 2)
      = Complex.I * (((Real.cot (Real.pi * d2) - Real.cot (Real.pi * d1) : ℝ) : ℂ) / 2) := by
    push_cast; ring
  rw [h, norm_mul, norm_div]
  have hI : ‖Complex.I‖ = 1 := by simp
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [hI, h2, one_mul, Complex.norm_real]
  rfl

private lemma sum_range_abs_sub_eq_of_antitone {c : ℕ → ℝ} {n : ℕ}
    (h : ∀ k < n, c (k + 1) ≤ c k) :
    ∑ k ∈ Finset.range n, |c (k + 1) - c k| = c 0 - c n := by
  have h1 : ∑ k ∈ Finset.range n, |c (k + 1) - c k| = ∑ k ∈ Finset.range n, (c k - c (k + 1)) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [abs_of_nonpos]
    · ring
    · have := h k (Finset.mem_range.mp hk); linarith
  rw [h1]
  have h2 : ∑ k ∈ Finset.range n, (c k - c (k + 1)) = -(∑ k ∈ Finset.range n, (c (k + 1) - c k)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro k _; ring
  rw [h2, Finset.sum_range_sub]
  ring

private lemma cot_antitoneOn_neg : AntitoneOn Real.cot (Set.Ioo (-Real.pi) 0) := by
  have hderiv : ∀ x ∈ Set.Ioo (-Real.pi) (0:ℝ),
      HasDerivAt Real.cot (-(1 / (Real.sin x) ^ 2)) x := by
    intro x hx
    have hsinne : Real.sin x ≠ 0 := by
      have hneg := Real.sin_neg_of_neg_of_neg_pi_lt hx.2 hx.1
      linarith
    have hcos : HasDerivAt Real.cos (-Real.sin x) x := Real.hasDerivAt_cos x
    have hsin : HasDerivAt Real.sin (Real.cos x) x := Real.hasDerivAt_sin x
    have hdiv := hcos.div hsin hsinne
    have hEq : Real.cot =ᶠ[nhds x] (fun y => Real.cos y / Real.sin y) := by
      filter_upwards [Filter.Eventually.of_forall (fun y => Real.cot_eq_cos_div_sin y)] with y hy
      exact hy
    have hdiv' := hdiv.congr_of_eventuallyEq hEq
    convert hdiv' using 1
    field_simp [hsinne]
    nlinarith [Real.sin_sq_add_cos_sq x]
  have hcont : ContinuousOn Real.cot (Set.Ioo (-Real.pi) 0) := by
    intro x hx
    exact (hderiv x hx).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ Real.cot (interior (Set.Ioo (-Real.pi) (0:ℝ))) := by
    rw [interior_Ioo]
    intro x hx
    exact (hderiv x hx).differentiableAt.differentiableWithinAt
  apply antitoneOn_of_deriv_nonpos (convex_Ioo _ _) hcont hdiff
  intro x hx
  rw [interior_Ioo] at hx
  have hd := hderiv x hx
  rw [hd.deriv]
  have : 0 ≤ 1 / (Real.sin x) ^ 2 := by positivity
  linarith


private lemma sum_Icc_eq_sum_range_add (f : ℕ → ℂ) {a b : ℕ} (hab : a ≤ b) :
    ∑ n ∈ Finset.Icc a b, f n = ∑ k ∈ Finset.range (b - a + 1), f (a + k) := by
  have himage : Finset.Icc a b = (Finset.range (b - a + 1)).image (fun k => a + k) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro ⟨h1, h2⟩
      exact ⟨n - a, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩
      omega
  rw [himage, Finset.sum_image]
  intro x _ y _ hxy
  omega

private lemma sum_range_sub_mul (A B : ℕ → ℂ) :
    ∀ L : ℕ, 1 ≤ L →
      ∑ k ∈ Finset.range L, (A k - A (k + 1)) * B k
        = A 0 * B 0 + ∑ k ∈ Finset.range (L - 1), A (k + 1) * (B (k + 1) - B k)
            - A L * B (L - 1) := by
  intro L hL
  induction L with
  | zero => omega
  | succ L ih =>
      rcases Nat.eq_zero_or_pos L with h0 | hpos
      · subst h0
        simp
        ring
      · have ih' := ih hpos
        have hLm : L + 1 - 1 = L := by omega
        rw [Finset.sum_range_succ, ih', hLm]
        conv_rhs =>
          rw [show L = (L - 1) + 1 by omega, Finset.sum_range_succ]
        simp only [show L - 1 + 1 = L by omega, show L - 1 + 1 + 1 = L + 1 by omega]
        ring

private lemma kusmin_landau_neg
    (a b : ℕ) (g : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (hρ2 : ρ ≤ 1 / 2)
    (hδlo : ∀ n, a ≤ n → n < b → -(1 / 2 : ℝ) ≤ g (n + 1) - g n)
    (hδhi : ∀ n, a ≤ n → n < b → g (n + 1) - g n ≤ -ρ)
    (hmono : MonotoneOn (fun n => g (n + 1) - g n) (Set.Icc a (b - 1))) :
    ‖∑ n ∈ Finset.Icc a b, phaseExp (g n)‖ ≤ 20 / ρ := by
  rcases lt_trichotomy a b with hab | hab | hab
  · -- main case a < b
    set L : ℕ := b - a with hLdef
    have hL : 1 ≤ L := by omega
    have hLa : a + L = b := by omega
    set A : ℕ → ℂ := fun k => phaseExp (g (a + k)) with hAdef
    set d : ℕ → ℝ := fun k => g (a + k + 1) - g (a + k) with hddef
    set w : ℕ → ℂ := fun k => 1 / (1 - phaseExp (d k)) with hwdef
    have hd_lo : ∀ k, k < L → -(1 / 2 : ℝ) ≤ d k := by
      intro k hk
      have hlt : a + k < b := by omega
      exact hδlo (a + k) (by omega) hlt
    have hd_hi : ∀ k, k < L → d k ≤ -ρ := by
      intro k hk
      have hlt : a + k < b := by omega
      exact hδhi (a + k) (by omega) hlt
    have hd_abs : ∀ k, k < L → |d k| ≤ 1 / 2 := by
      intro k hk
      have h1 := hd_lo k hk
      have h2 := hd_hi k hk
      rw [abs_le]
      constructor
      · linarith
      · exact le_trans h2 (by linarith)
    have hd_pos : ∀ k, k < L → ρ ≤ |d k| := by
      intro k hk
      have h2 := hd_hi k hk
      have hneg : d k ≤ 0 := by linarith
      rw [abs_of_nonpos hneg]
      linarith
    have hd_ne : ∀ k, k < L → phaseExp (d k) ≠ 1 := by
      intro k hk
      exact phaseExp_ne_one_of_ne_zero (hd_abs k hk) (lt_of_lt_of_le hρ (hd_pos k hk))
    have hstep : ∀ k, k < L → A k = (A k - A (k + 1)) * w k := by
      intro k hk
      have hq : A (k + 1) = A k * phaseExp (d k) := by
        unfold A d
        rw [show a + (k + 1) = a + k + 1 by omega]
        rw [← phaseExp_add]
        congr 1
        ring
      have h1 : (1 : ℂ) - phaseExp (d k) ≠ 0 := sub_ne_zero.mpr (Ne.symm (hd_ne k hk))
      rw [hq, hwdef]
      rw [show A k - A k * phaseExp (d k) = A k * (1 - phaseExp (d k)) by ring]
      rw [mul_assoc, mul_one_div_cancel h1, mul_one]
    -- reindex the original sum
    have hreindex : ∑ n ∈ Finset.Icc a b, phaseExp (g n) = ∑ k ∈ Finset.range (L + 1), A k := by
      rw [sum_Icc_eq_sum_range_add (f := fun n => phaseExp (g n)) (le_of_lt hab)]
    rw [hreindex, Finset.sum_range_succ]
    have hsumL : ∑ k ∈ Finset.range L, A k
        = ∑ k ∈ Finset.range L, (A k - A (k + 1)) * w k := by
      apply Finset.sum_congr rfl
      intro k hk
      exact hstep k (Finset.mem_range.mp hk)
    rw [hsumL, sum_range_sub_mul A w L hL]
    -- bound
    have hA_norm : ∀ k, ‖A k‖ = 1 := fun k => phaseExp_norm _
    have hw_bound : ∀ k, k < L → ‖w k‖ ≤ 1 / ρ := by
      intro k hk
      have := norm_one_div_one_sub_phaseExp_le' (hd_pos k hk) hρ (hd_abs k hk)
      simpa [w] using this
    -- antitone sequence of cot values
    set c : ℕ → ℝ := fun k => Real.cot (Real.pi * d k) with hcdef
    have hc_antitone : ∀ k, k + 1 < L → c (k + 1) ≤ c k := by
      intro k hk
      have hk1 : k < L := by omega
      have hd_le : d k ≤ d (k + 1) := by
        have hmem1 : a + k ∈ Set.Icc a (b - 1) := by
          constructor <;> omega
        have hmem2 : a + (k + 1) ∈ Set.Icc a (b - 1) := by
          constructor <;> omega
        exact hmono hmem1 hmem2 (by omega)
      have hd1lo := hd_lo k hk1
      have hd1hi := hd_hi k hk1
      have hd2lo := hd_lo (k+1) hk
      have hd2hi := hd_hi (k+1) hk
      have hpi := Real.pi_pos
      have hm1lo : Real.pi * (-(1/2 : ℝ)) ≤ Real.pi * d k :=
        mul_le_mul_of_nonneg_left hd1lo (le_of_lt hpi)
      have hm1hi : Real.pi * d k < 0 :=
        mul_neg_of_pos_of_neg hpi (by linarith)
      have hm2lo : Real.pi * (-(1/2 : ℝ)) ≤ Real.pi * d (k + 1) :=
        mul_le_mul_of_nonneg_left hd2lo (le_of_lt hpi)
      have hm2hi : Real.pi * d (k + 1) < 0 :=
        mul_neg_of_pos_of_neg hpi (by linarith)
      have hhalf1 : Real.pi * (-(1/2 : ℝ)) = -(Real.pi / 2) := by ring
      have hgt : -Real.pi < -(Real.pi / 2) := by linarith
      have h1' : -(Real.pi / 2) ≤ Real.pi * d k := by rwa [← hhalf1]
      have h2' : -(Real.pi / 2) ≤ Real.pi * d (k + 1) := by rwa [← hhalf1]
      have hx1mem : Real.pi * d k ∈ Set.Ioo (-Real.pi) (0:ℝ) := by
        constructor
        · exact lt_of_lt_of_le hgt h1'
        · exact hm1hi
      have hx2mem : Real.pi * d (k+1) ∈ Set.Ioo (-Real.pi) (0:ℝ) := by
        constructor
        · exact lt_of_lt_of_le hgt h2'
        · exact hm2hi
      have hxle : Real.pi * d k ≤ Real.pi * d (k+1) :=
        mul_le_mul_of_nonneg_left hd_le (le_of_lt hpi)
      exact cot_antitoneOn_neg hx1mem hx2mem hxle
    -- bound the middle sum
    have hmid : ‖∑ k ∈ Finset.range (L - 1), A (k + 1) * (w (k + 1) - w k)‖ ≤ 1 / (2 * ρ) := by
      have hterm : ∀ k, k < L - 1 →
          ‖A (k + 1) * (w (k + 1) - w k)‖ = |c (k + 1) - c k| / 2 := by
        intro k hk
        have hkL : k + 1 < L := by omega
        have hk' : k < L := by omega
        rw [norm_mul, hA_norm, one_mul]
        have h1 := hd_ne k hk'
        have h2 := hd_ne (k+1) hkL
        exact w_sub_w_norm (d k) (d (k+1)) h1 h2
      have hsum : ∑ k ∈ Finset.range (L - 1), ‖A (k + 1) * (w (k + 1) - w k)‖
          = ∑ k ∈ Finset.range (L - 1), |c (k + 1) - c k| / 2 := by
        apply Finset.sum_congr rfl
        intro k hk
        exact hterm k (Finset.mem_range.mp hk)
      have hnormle : ‖∑ k ∈ Finset.range (L - 1), A (k + 1) * (w (k + 1) - w k)‖
          ≤ ∑ k ∈ Finset.range (L - 1), ‖A (k + 1) * (w (k + 1) - w k)‖ :=
        norm_sum_le _ _
      rw [hsum] at hnormle
      have hsumcot : ∑ k ∈ Finset.range (L - 1), |c (k + 1) - c k| / 2
          = (∑ k ∈ Finset.range (L - 1), |c (k + 1) - c k|) / 2 := by
        rw [Finset.sum_div]
      rw [hsumcot] at hnormle
      have hanti := sum_range_abs_sub_eq_of_antitone (c := c) (n := L - 1) (by
        intro k hk
        exact hc_antitone k (by omega))
      rw [hanti] at hnormle
      have hc_bound : ∀ k, k < L → |c k| ≤ 1 / (2 * ρ) := by
        intro k hk
        have := cot_bound (lt_of_lt_of_le hρ (hd_pos k hk)) (hd_abs k hk)
        have hle : 1 / (2 * |d k|) ≤ 1 / (2 * ρ) := by
          apply one_div_le_one_div_of_le (by positivity)
          nlinarith [hd_pos k hk]
        linarith
      have h0 := hc_bound 0 (by omega)
      have hlast := hc_bound (L - 1) (by omega)
      have hdiff : c 0 - c (L - 1) ≤ 1 / ρ := by
        calc c 0 - c (L - 1) ≤ |c 0| + |c (L - 1)| := by
              linarith [le_abs_self (c 0), neg_le_abs (c (L - 1))]
          _ ≤ 1 / (2 * ρ) + 1 / (2 * ρ) := add_le_add h0 hlast
          _ = 1 / ρ := by field_simp [hρ.ne']; ring
      have hhalf : (c 0 - c (L - 1)) / 2 ≤ 1 / (2 * ρ) := by
        have h1 : (c 0 - c (L - 1)) / 2 ≤ (1 / ρ) / 2 := by linarith
        have h2 : (1 / ρ) / 2 = 1 / (2 * ρ) := by field_simp [hρ.ne']; ring
        linarith
      linarith
    -- final triangle bound
    have htri : ‖A 0 * w 0 + (∑ k ∈ Finset.range (L - 1), A (k + 1) * (w (k + 1) - w k))
          - A L * w (L - 1) + A L‖ ≤ 20 / ρ := by
      have h1 : ‖A 0 * w 0‖ ≤ 1 / ρ := by
        rw [norm_mul, hA_norm, one_mul]
        exact hw_bound 0 (by omega)
      have h2 : ‖A L * w (L - 1)‖ ≤ 1 / ρ := by
        rw [norm_mul, hA_norm, one_mul]
        exact hw_bound (L - 1) (by omega)
      have h3 : ‖A L‖ = 1 := hA_norm L
      have h4 : ‖A 0 * w 0 + (∑ k ∈ Finset.range (L - 1), A (k + 1) * (w (k + 1) - w k))
            - A L * w (L - 1) + A L‖
          ≤ ‖A 0 * w 0‖ + ‖∑ k ∈ Finset.range (L - 1), A (k + 1) * (w (k + 1) - w k)‖
            + ‖A L * w (L - 1)‖ + ‖A L‖ := by
        have hsub := norm_add_le
          (A 0 * w 0 + (∑ k ∈ Finset.range (L - 1), A (k + 1) * (w (k + 1) - w k)) - A L * w (L - 1)) (A L)
        have hsub2 := norm_sub_le
          (A 0 * w 0 + (∑ k ∈ Finset.range (L - 1), A (k + 1) * (w (k + 1) - w k))) (A L * w (L - 1))
        have hadd := norm_add_le (A 0 * w 0) (∑ k ∈ Finset.range (L - 1), A (k + 1) * (w (k + 1) - w k))
        linarith
      have h5 : 1 + 1 / ρ + 1 / (2 * ρ) + 1 / ρ ≤ 20 / ρ := by
        have hρpos : 0 < ρ := hρ
        have h1 : 1 + 1 / ρ + 1 / (2 * ρ) + 1 / ρ = (ρ + 5 / 2) / ρ := by
          field_simp [hρ.ne']; ring
        rw [h1, div_le_div_iff₀ hρpos hρpos]
        nlinarith [hρ2, hρpos]
      linarith
    simpa [sub_add_eq_add_sub] using htri
  · -- a = b
    subst hab
    simp only [Finset.Icc_self, Finset.sum_singleton]
    rw [phaseExp_norm]
    have hρpos : 0 < ρ := hρ
    rw [le_div_iff₀ hρpos]
    linarith [hρ2]
  · -- b < a
    have hempty : Finset.Icc a b = ∅ := Finset.Icc_eq_empty_of_lt hab
    simp [hempty]
    positivity


private def corr (N : ℕ) (z : ℤ → ℂ) (h : ℤ) : ℂ :=
  ∑ m ∈ Finset.Icc (1:ℤ) (N:ℤ), z (m + h) * starRingEnd ℂ (z m)

private lemma sum_Icc_shift_int (f : ℤ → ℂ) (a b c : ℤ) :
    ∑ n ∈ Finset.Icc a b, f (n + c) = ∑ m ∈ Finset.Icc (a + c) (b + c), f m := by
  refine Finset.sum_bij (fun (n : ℤ) (_ : n ∈ Finset.Icc a b) => n + c) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_Icc] at hn ⊢
    constructor <;> omega
  · intro n1 _ n2 _ h
    exact add_right_cancel h
  · intro m hm
    simp only [Finset.mem_Icc] at hm
    refine ⟨m - c, ?_, by ring⟩
    simp only [Finset.mem_Icc]
    constructor <;> omega
  · intro n _
    rfl

private lemma sum_Icc_eq_of_support {N : ℕ} {a b : ℤ} (z : ℤ → ℂ)
    (hz0 : ∀ m, m < 1 ∨ (N:ℤ) < m → z m = 0) (ha : a ≤ 1) (hb : (N:ℤ) ≤ b) :
    ∑ m ∈ Finset.Icc a b, z m = ∑ m ∈ Finset.Icc (1:ℤ) (N:ℤ), z m := by
  symm
  apply Finset.sum_subset
  · intro m hm
    simp only [Finset.mem_Icc] at hm ⊢
    omega
  · intro m hm hnot
    apply hz0
    simp only [Finset.mem_Icc] at hm
    by_contra hc
    push_neg at hc
    exact hnot (by simp only [Finset.mem_Icc]; omega)

private lemma sum_Icc_eq_of_support_mul {N : ℕ} {a b : ℤ} (z : ℤ → ℂ) (g : ℤ → ℂ)
    (hz0 : ∀ m, m < 1 ∨ (N:ℤ) < m → z m = 0) (ha : a ≤ 1) (hb : (N:ℤ) ≤ b) :
    ∑ m ∈ Finset.Icc a b, g m * z m = ∑ m ∈ Finset.Icc (1:ℤ) (N:ℤ), g m * z m := by
  symm
  apply Finset.sum_subset
  · intro m hm
    simp only [Finset.mem_Icc] at hm ⊢
    omega
  · intro m hm hnot
    rw [hz0 m]
    · simp
    simp only [Finset.mem_Icc] at hm
    by_contra hc
    push_neg at hc
    exact hnot (by simp only [Finset.mem_Icc]; omega)

private lemma corr_neg (N : ℕ) (z : ℤ → ℂ)
    (hz0' : ∀ m, m < 1 ∨ (N:ℤ) < m → z m = 0) {h : ℕ} (hhN : h ≤ N) :
    corr N z (-(h:ℤ)) = starRingEnd ℂ (corr N z (h:ℤ)) := by
  have hstep : corr N z (-(h:ℤ))
      = ∑ n ∈ Finset.Icc (1 - (h:ℤ)) ((N:ℤ) - h), z n * starRingEnd ℂ (z (n + h)) := by
    unfold corr
    have hshift := sum_Icc_shift_int (fun m => z (m + -(h:ℤ)) * starRingEnd ℂ (z m))
          (1 - (h:ℤ)) ((N:ℤ) - h) (h:ℤ)
    have hI : Finset.Icc ((1 - (h:ℤ)) + h) (((N:ℤ) - h) + h) = Finset.Icc (1:ℤ) (N:ℤ) := by
      congr 1 <;> ring
    rw [hI] at hshift
    rw [← hshift]
    apply Finset.sum_congr rfl
    intro n _
    have hn : n + (h:ℤ) + -(h:ℤ) = n := by ring
    rw [hn]
  rw [hstep]
  -- restrict lower
  have hsub1 : Finset.Icc (1:ℤ) ((N:ℤ) - h) ⊆ Finset.Icc (1 - (h:ℤ)) ((N:ℤ) - h) := by
    intro m hm
    simp only [Finset.mem_Icc] at hm ⊢
    omega
  have hzero1 : ∀ m ∈ Finset.Icc (1 - (h:ℤ)) ((N:ℤ) - h), m ∉ Finset.Icc (1:ℤ) ((N:ℤ) - h) →
      z m * starRingEnd ℂ (z (m + h)) = 0 := by
    intro m hm hnot
    have hm' : m < 1 := by
      simp only [Finset.mem_Icc] at hm hnot
      by_contra hcon
      push_neg at hcon
      exact hnot ⟨hcon, hm.2⟩
    rw [hz0' m (Or.inl hm'), zero_mul]
  rw [← Finset.sum_subset hsub1 hzero1]
  -- extend upper
  have hsub2 : Finset.Icc (1:ℤ) ((N:ℤ) - h) ⊆ Finset.Icc (1:ℤ) (N:ℤ) := by
    intro m hm
    simp only [Finset.mem_Icc] at hm ⊢
    omega
  have hzero2 : ∀ m ∈ Finset.Icc (1:ℤ) (N:ℤ), m ∉ Finset.Icc (1:ℤ) ((N:ℤ) - h) →
      z m * starRingEnd ℂ (z (m + h)) = 0 := by
    intro m hm hnot
    have hgt : (N:ℤ) < m + h := by
      simp only [Finset.mem_Icc] at hm hnot
      by_contra hcon
      push_neg at hcon
      exact hnot ⟨hm.1, by omega⟩
    rw [hz0' (m + h) (Or.inr hgt), map_zero, mul_zero]
  rw [Finset.sum_subset hsub2 hzero2]
  unfold corr
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro n _
  simp [mul_comm]


private lemma sum_Icc_neg_eq (f : ℤ → ℝ) (n : ℕ) :
    ∑ d ∈ Finset.Icc (-(n:ℤ)) (n:ℤ), f d
      = f 0 + ∑ d ∈ Finset.Icc (1:ℤ) (n:ℤ), f d
            + ∑ d ∈ Finset.Icc (1:ℤ) (n:ℤ), f (-d) := by
  have hA : Finset.Icc (-(n:ℤ)) (n:ℤ)
      = Finset.Icc (-(n:ℤ)) (-1) ∪ {0} ∪ Finset.Icc (1:ℤ) (n:ℤ) := by
    ext d
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]
    constructor
    · intro ⟨h1, h2⟩
      rcases lt_trichotomy d 0 with hlt | heq | hgt
      · exact Or.inl (Or.inl ⟨h1, by omega⟩)
      · exact Or.inl (Or.inr heq)
      · exact Or.inr ⟨by omega, h2⟩
    · rintro ((⟨h1, h2⟩ | rfl) | ⟨h1, h2⟩)
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
  rw [hA]
  have hdisjA : Disjoint (Finset.Icc (-(n:ℤ)) (-1)) ({0} : Finset ℤ) := by
    rw [Finset.disjoint_left]
    intro d hd h0
    simp only [Finset.mem_singleton] at h0
    subst h0
    simp at hd
  have hdisjB : Disjoint (Finset.Icc (-(n:ℤ)) (-1) ∪ {0}) (Finset.Icc (1:ℤ) (n:ℤ)) := by
    rw [Finset.disjoint_left]
    intro d hd hd2
    rw [Finset.mem_union] at hd
    have h2 := (Finset.mem_Icc.mp hd2).1
    rcases hd with hd | hd
    · have := (Finset.mem_Icc.mp hd).2
      omega
    · simp only [Finset.mem_singleton] at hd
      subst hd
      omega
  rw [Finset.sum_union hdisjB, Finset.sum_union hdisjA]
  have hAneg : ∑ d ∈ Finset.Icc (-(n:ℤ)) (-1), f d
      = ∑ d ∈ Finset.Icc (1:ℤ) (n:ℤ), f (-d) := by
    refine Finset.sum_bij (fun (d : ℤ) (_ : d ∈ Finset.Icc (-(n:ℤ)) (-1)) => -d) ?_ ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_Icc] at hd ⊢
      omega
    · intro a _ b _ h
      exact neg_injective h
    · intro d hd
      simp only [Finset.mem_Icc] at hd
      refine ⟨-d, ?_, by ring⟩
      simp only [Finset.mem_Icc]
      omega
    · intro d _
      simp
  rw [hAneg]
  simp only [Finset.sum_singleton]
  ring

private lemma sum_range_range_sub_le (f : ℤ → ℝ) (hf : ∀ d, 0 ≤ f d) (H : ℕ) (hH : 1 ≤ H) :
    ∑ k ∈ Finset.range H, ∑ l ∈ Finset.range H, f ((k:ℤ) - (l:ℤ))
      ≤ (H:ℝ) * ∑ d ∈ Finset.Icc (-((H-1 : ℕ) : ℤ)) (((H-1 : ℕ) : ℤ)), f d := by
  set D : Finset ℤ := Finset.Icc (-((H-1 : ℕ) : ℤ)) (((H-1 : ℕ) : ℤ)) with hD
  have hmemD : ∀ k ∈ Finset.range H, ∀ l ∈ Finset.range H, ((k:ℤ) - (l:ℤ)) ∈ D := by
    intro k hk l hl
    have hk' : k < H := Finset.mem_range.mp hk
    have hl' : l < H := Finset.mem_range.mp hl
    simp only [hD, Finset.mem_Icc]
    omega
  have h1 : ∀ k ∈ Finset.range H, ∀ l ∈ Finset.range H,
      f ((k:ℤ) - (l:ℤ)) = ∑ d ∈ D, if ((k:ℤ) - (l:ℤ)) = d then f d else 0 := by
    intro k hk l hl
    rw [Finset.sum_ite_eq]
    simp [hmemD k hk l hl]
  calc ∑ k ∈ Finset.range H, ∑ l ∈ Finset.range H, f ((k:ℤ) - (l:ℤ))
      = ∑ k ∈ Finset.range H, ∑ l ∈ Finset.range H, ∑ d ∈ D,
          if ((k:ℤ) - (l:ℤ)) = d then f d else 0 := by
        apply Finset.sum_congr rfl; intro k hk
        apply Finset.sum_congr rfl; intro l hl
        exact h1 k hk l hl
    _ = ∑ d ∈ D, ∑ k ∈ Finset.range H, ∑ l ∈ Finset.range H,
          if ((k:ℤ) - (l:ℤ)) = d then f d else 0 := by
        calc ∑ k ∈ Finset.range H, ∑ l ∈ Finset.range H, ∑ d ∈ D,
              (if ((k:ℤ) - (l:ℤ)) = d then f d else 0)
            = ∑ l ∈ Finset.range H, ∑ k ∈ Finset.range H, ∑ d ∈ D,
                (if ((k:ℤ) - (l:ℤ)) = d then f d else 0) := Finset.sum_comm
          _ = ∑ l ∈ Finset.range H, ∑ d ∈ D, ∑ k ∈ Finset.range H,
                (if ((k:ℤ) - (l:ℤ)) = d then f d else 0) := by
              apply Finset.sum_congr rfl; intro l _; exact Finset.sum_comm
          _ = ∑ d ∈ D, ∑ l ∈ Finset.range H, ∑ k ∈ Finset.range H,
                (if ((k:ℤ) - (l:ℤ)) = d then f d else 0) := Finset.sum_comm
          _ = ∑ d ∈ D, ∑ k ∈ Finset.range H, ∑ l ∈ Finset.range H,
                (if ((k:ℤ) - (l:ℤ)) = d then f d else 0) := by
              apply Finset.sum_congr rfl; intro d _; exact Finset.sum_comm
    _ ≤ ∑ d ∈ D, (H:ℝ) * f d := by
        apply Finset.sum_le_sum
        intro d hd
        have hkbound : ∀ k ∈ Finset.range H,
            ∑ l ∈ Finset.range H, (if ((k:ℤ) - (l:ℤ)) = d then f d else 0) ≤ f d := by
          intro k hk
          have hre : ∀ l : ℕ, ((k:ℤ) - (l:ℤ)) = d ↔ (l : ℤ) = (k:ℤ) - d := by
            intro l; constructor <;> intro h <;> omega
          have : ∑ l ∈ Finset.range H, (if ((k:ℤ) - (l:ℤ)) = d then f d else 0)
              = ∑ l ∈ Finset.range H, (if (l : ℤ) = (k:ℤ) - d then f d else 0) := by
            apply Finset.sum_congr rfl; intro l _; simp only [hre l]
          rw [this]
          have hmap : ∑ l ∈ Finset.range H, (if (l : ℤ) = (k:ℤ) - d then f d else 0)
              = ∑ z ∈ (Finset.range H).image (fun l:ℕ => (l:ℤ)),
                  (if z = (k:ℤ) - d then f d else 0) := by
            rw [Finset.sum_image]
            intro a _ b _ hb
            exact_mod_cast hb
          rw [hmap, Finset.sum_ite_eq']
          split_ifs
          · exact le_rfl
          · exact hf d
        calc ∑ k ∈ Finset.range H, ∑ l ∈ Finset.range H,
              (if ((k:ℤ) - (l:ℤ)) = d then f d else 0)
            ≤ ∑ k ∈ Finset.range H, f d := Finset.sum_le_sum hkbound
          _ = (H:ℝ) * f d := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = (H:ℝ) * ∑ d ∈ D, f d := by rw [Finset.mul_sum]

set_option maxHeartbeats 5000000 in
private lemma weyl_differencing
    (N H : ℕ) (hH : 1 ≤ H) (hHN : H ≤ N) (z : ℤ → ℂ)
    (hz : ∀ m, ‖z m‖ ≤ 1) (hz0 : ∀ m, m < 1 ∨ (N:ℤ) < m → z m = 0) :
    ‖∑ m ∈ Finset.Icc (1:ℤ) (N:ℤ), z m‖ ^ 2 ≤
      (2 * (N:ℝ) / (H:ℝ)) *
        ((N:ℝ) + ∑ h ∈ Finset.Icc (1:ℕ) (H-1), 2 * ‖corr N z (h:ℤ)‖) := by
  set I : Finset ℤ := Finset.Icc (1 - (H:ℤ)) (N:ℤ) with hI
  set W : ℤ → ℂ := fun n => ∑ k ∈ Finset.range H, z (n + (k:ℤ)) with hW
  set S : ℂ := ∑ m ∈ Finset.Icc (1:ℤ) (N:ℤ), z m with hS
  -- Step 1: sum of windows equals H * S
  have hsum : ∑ n ∈ I, W n = (H:ℂ) * S := by
    simp only [hW]
    rw [Finset.sum_comm]
    have hinner : ∀ k ∈ Finset.range H,
        ∑ n ∈ I, z (n + (k:ℤ)) = S := by
      intro k hk
      have hkH : (k:ℤ) ≤ (H:ℤ) - 1 := by
        have := Finset.mem_range.mp hk; omega
      have hshift := sum_Icc_shift_int (fun m => z m) (1 - (H:ℤ)) (N:ℤ) (k:ℤ)
      have hgoal : ∑ n ∈ I, z (n + (k:ℤ))
          = ∑ m ∈ Finset.Icc ((1 - (H:ℤ)) + (k:ℤ)) ((N:ℤ) + (k:ℤ)), z m := by
        simp only [hI]
        exact hshift
      rw [hgoal]
      apply sum_Icc_eq_of_support z hz0
      · omega
      · omega
    rw [Finset.sum_congr rfl hinner]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  -- Step 2: Cauchy-Schwarz
  have hcard : (I.card : ℝ) = (N:ℝ) + (H:ℝ) := by
    simp only [hI]
    rw [Int.card_Icc]
    have hcast : ((N:ℤ) + 1 - (1 - (H:ℤ))) = ((N + H : ℕ) : ℤ) := by push_cast; ring
    rw [hcast, Int.toNat_natCast]
    simp only [Nat.cast_add]
  have hcs : ‖∑ n ∈ I, W n‖ ^ 2 ≤ ((N:ℝ) + (H:ℝ)) * ∑ n ∈ I, ‖W n‖ ^ 2 := by
    have h1 : ‖∑ n ∈ I, W n‖ ≤ ∑ n ∈ I, ‖W n‖ := norm_sum_le _ _
    have h2 := sq_sum_le_card_mul_sum_sq (s := I) (f := fun n => ‖W n‖)
    have h3 : ‖∑ n ∈ I, W n‖ ^ 2 ≤ (∑ n ∈ I, ‖W n‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [hcard] at h2
    linarith
  -- Step 3: expansion of the sum of squared norms
  have hinner_corr : ∀ k ∈ Finset.range H, ∀ l ∈ Finset.range H,
      ∑ n ∈ I, z (n + (k:ℤ)) * starRingEnd ℂ (z (n + (l:ℤ)))
        = corr N z ((k:ℤ) - (l:ℤ)) := by
    intro k hk l hl
    have hkH : (k:ℤ) ≤ (H:ℤ) - 1 := by have := Finset.mem_range.mp hk; omega
    have hlH : (l:ℤ) ≤ (H:ℤ) - 1 := by have := Finset.mem_range.mp hl; omega
    have hshift := sum_Icc_shift_int
        (fun m => z (m + ((k:ℤ) - (l:ℤ))) * starRingEnd ℂ (z m))
        (1 - (H:ℤ)) (N:ℤ) (l:ℤ)
    have h1 : ∀ n ∈ I, z (n + (k:ℤ)) * starRingEnd ℂ (z (n + (l:ℤ)))
        = z (n + (l:ℤ) + ((k:ℤ) - (l:ℤ))) * starRingEnd ℂ (z (n + (l:ℤ))) := by
      intro n _
      have : n + (l:ℤ) + ((k:ℤ) - (l:ℤ)) = n + (k:ℤ) := by ring
      rw [this]
    rw [Finset.sum_congr rfl h1]
    have hgoal : ∑ n ∈ I, z (n + (l:ℤ) + ((k:ℤ) - (l:ℤ))) * starRingEnd ℂ (z (n + (l:ℤ)))
        = ∑ m ∈ Finset.Icc ((1 - (H:ℤ)) + (l:ℤ)) ((N:ℤ) + (l:ℤ)),
            z (m + ((k:ℤ) - (l:ℤ))) * starRingEnd ℂ (z m) := by
      simp only [hI]
      exact hshift
    rw [hgoal]
    symm
    apply Finset.sum_subset
    · intro m hm
      simp only [Finset.mem_Icc] at hm ⊢
      constructor <;> omega
    · intro m hm hnot
      simp only [Finset.mem_Icc] at hm hnot
      have hmout : m < 1 ∨ (N:ℤ) < m := by
        by_contra hc
        push_neg at hc
        exact hnot ⟨hc.1, hc.2⟩
      rw [hz0 m hmout, map_zero, mul_zero]
  have hsqC : ((∑ n ∈ I, ‖W n‖ ^ 2 : ℝ) : ℂ)
      = ∑ k ∈ Finset.range H, ∑ l ∈ Finset.range H, corr N z ((k:ℤ) - (l:ℤ)) := by
    have h1 : ((∑ n ∈ I, ‖W n‖ ^ 2 : ℝ) : ℂ)
        = ∑ n ∈ I, W n * starRingEnd ℂ (W n) := by
      rw [Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro n _
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    rw [h1]
    simp only [hW, map_sum, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l hl
    exact hinner_corr k hk l hl
  -- Step 4: bound the double sum
  have hsq_bound : ∑ n ∈ I, ‖W n‖ ^ 2
      ≤ (H:ℝ) * ((N:ℝ) + 2 * ∑ h ∈ Finset.Icc (1:ℕ) (H-1), ‖corr N z (h:ℤ)‖) := by
    have hnonneg : 0 ≤ ∑ n ∈ I, ‖W n‖ ^ 2 := Finset.sum_nonneg (fun n _ => sq_nonneg _)
    have hnormeq : ‖((∑ n ∈ I, ‖W n‖ ^ 2 : ℝ) : ℂ)‖ = ∑ n ∈ I, ‖W n‖ ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg]
    have hb1 : ‖∑ k ∈ Finset.range H, ∑ l ∈ Finset.range H, corr N z ((k:ℤ) - (l:ℤ))‖
        ≤ ∑ k ∈ Finset.range H, ∑ l ∈ Finset.range H, ‖corr N z ((k:ℤ) - (l:ℤ))‖ := by
      calc ‖∑ k ∈ Finset.range H, ∑ l ∈ Finset.range H, corr N z ((k:ℤ) - (l:ℤ))‖
          ≤ ∑ k ∈ Finset.range H, ‖∑ l ∈ Finset.range H, corr N z ((k:ℤ) - (l:ℤ))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range H, ∑ l ∈ Finset.range H, ‖corr N z ((k:ℤ) - (l:ℤ))‖ := by
            apply Finset.sum_le_sum; intro k _
            exact norm_sum_le _ _
    have hfiber := sum_range_range_sub_le (fun d => ‖corr N z d‖) (fun d => norm_nonneg _) H hH
    have hsplit := sum_Icc_neg_eq (fun d => ‖corr N z d‖) (H-1)
    have hsym : ∀ d ∈ Finset.Icc (1:ℤ) ((H-1:ℕ):ℤ),
        ‖corr N z (-d)‖ = ‖corr N z d‖ := by
      intro d hd
      obtain ⟨hd1, hd2⟩ := Finset.mem_Icc.mp hd
      have hd0 : 0 ≤ d := by omega
      let m : ℕ := d.toNat
      have hmd : (m:ℤ) = d := Int.toNat_of_nonneg hd0
      have hmN : m ≤ N := by
        have h1 : (m:ℤ) ≤ (N:ℤ) := by
          rw [hmd]; omega
        exact_mod_cast h1
      have hc := corr_neg N z hz0 hmN
      have hc' : corr N z (-d) = starRingEnd ℂ (corr N z d) := by
        rw [← hmd]; exact hc
      rw [hc']
      exact RCLike.norm_conj _
    have hc0 : ‖corr N z 0‖ ≤ (N:ℝ) := by
      simp only [corr]
      calc ‖∑ m ∈ Finset.Icc (1:ℤ) (N:ℤ), z (m + 0) * starRingEnd ℂ (z m)‖
          ≤ ∑ m ∈ Finset.Icc (1:ℤ) (N:ℤ), ‖z (m + 0) * starRingEnd ℂ (z m)‖ :=
            norm_sum_le _ _
        _ = ∑ m ∈ Finset.Icc (1:ℤ) (N:ℤ), ‖z m‖ ^ 2 := by
            apply Finset.sum_congr rfl; intro m _
            rw [norm_mul, RCLike.norm_conj]
            rw [show m + 0 = m by ring]
            ring
        _ ≤ ∑ m ∈ Finset.Icc (1:ℤ) (N:ℤ), (1:ℝ) := by
            apply Finset.sum_le_sum; intro m _
            have h1 := hz m
            have h2 := norm_nonneg (z m)
            nlinarith
        _ = (N:ℝ) := by simp
    have hsumbound : ∑ k ∈ Finset.range H, ∑ l ∈ Finset.range H, ‖corr N z ((k:ℤ) - (l:ℤ))‖
        ≤ (H:ℝ) * ((N:ℝ) + 2 * ∑ h ∈ Finset.Icc (1:ℕ) (H-1), ‖corr N z (h:ℤ)‖) := by
      refine le_trans hfiber ?_
      rw [hsplit]
      have hsymsum : ∑ d ∈ Finset.Icc (1:ℤ) ((H-1:ℕ):ℤ), ‖corr N z (-d)‖
          = ∑ d ∈ Finset.Icc (1:ℤ) ((H-1:ℕ):ℤ), ‖corr N z d‖ := by
        apply Finset.sum_congr rfl
        intro d hd
        exact hsym d hd
      rw [hsymsum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hconv : ∑ d ∈ Finset.Icc (1:ℤ) ((H-1:ℕ):ℤ), ‖corr N z d‖
          = ∑ h ∈ Finset.Icc (1:ℕ) (H-1), ‖corr N z (h:ℤ)‖ := by
        refine Finset.sum_bij (fun (d:ℤ) _ => d.toNat) ?_ ?_ ?_ ?_
        · intro d hd
          obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hd
          simp only [Finset.mem_Icc]
          omega
        · intro a ha b hb hab
          obtain ⟨ha1,_⟩ := Finset.mem_Icc.mp ha
          obtain ⟨hb1,_⟩ := Finset.mem_Icc.mp hb
          have ha0 : 0 ≤ a := by omega
          have hb0 : 0 ≤ b := by omega
          have := congrArg (fun n:ℕ => (n:ℤ)) hab
          simpa [Int.toNat_of_nonneg ha0, Int.toNat_of_nonneg hb0] using this
        · intro h hh
          obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hh
          refine ⟨(h:ℤ), ?_, ?_⟩
          · simp only [Finset.mem_Icc]; omega
          · exact Int.toNat_natCast h
        · intro d hd
          obtain ⟨h1,_⟩ := Finset.mem_Icc.mp hd
          have h0 : 0 ≤ d := by omega
          rw [Int.toNat_of_nonneg h0]
      rw [hconv]
      have hS := Finset.sum_nonneg (s := Finset.Icc (1:ℕ) (H-1)) (f := fun h => ‖corr N z (h:ℤ)‖)
        (fun h _ => norm_nonneg _)
      linarith
    have h1 : ∑ n ∈ I, ‖W n‖ ^ 2
        = ‖∑ k ∈ Finset.range H, ∑ l ∈ Finset.range H, corr N z ((k:ℤ) - (l:ℤ))‖ := by
      rw [← hnormeq, hsqC]
    rw [h1]
    exact le_trans hb1 hsumbound
  -- Step 5: combine
  have hHpos : (0:ℝ) < (H:ℝ) := by exact_mod_cast hH
  have hHnorm : ‖∑ n ∈ I, W n‖ = (H:ℝ) * ‖S‖ := by
    rw [hsum, norm_mul]
    have hHc : ‖((H:ℕ) : ℂ)‖ = (H:ℝ) := by
      rw [Complex.norm_natCast]
    rw [hHc]
  have hstep2 : ((H:ℝ) * ‖S‖) ^ 2
      ≤ ((N:ℝ) + (H:ℝ)) * ((H:ℝ) * ((N:ℝ) + 2 * ∑ h ∈ Finset.Icc (1:ℕ) (H-1), ‖corr N z (h:ℤ)‖)) := by
    rw [← hHnorm]
    exact le_trans hcs (mul_le_mul_of_nonneg_left hsq_bound (by positivity))
  have hgoal : ‖S‖ ^ 2
      ≤ (2 * (N:ℝ) / (H:ℝ)) *
        ((N:ℝ) + ∑ h ∈ Finset.Icc (1:ℕ) (H-1), 2 * ‖corr N z (h:ℤ)‖) := by
    have hH2 : (0:ℝ) < (H:ℝ) ^ 2 := by positivity
    have hNsum : (0:ℝ) ≤ (N:ℝ) + 2 * ∑ h ∈ Finset.Icc (1:ℕ) (H-1), ‖corr N z (h:ℤ)‖ := by
      have hS : (0:ℝ) ≤ ∑ h ∈ Finset.Icc (1:ℕ) (H-1), ‖corr N z (h:ℤ)‖ :=
        Finset.sum_nonneg (fun h _ => norm_nonneg _)
      have hN : (0:ℝ) ≤ (N:ℝ) := by positivity
      linarith
    have h1 : ‖S‖ ^ 2
        ≤ ((N:ℝ) + (H:ℝ)) / (H:ℝ) * ((N:ℝ) + 2 * ∑ h ∈ Finset.Icc (1:ℕ) (H-1), ‖corr N z (h:ℤ)‖) := by
      have hH2ne : (H:ℝ) ^ 2 ≠ 0 := ne_of_gt hH2
      have hA := hstep2
      have hH2eq : ((H:ℝ) * ‖S‖) ^ 2 = ((H:ℝ)^2) * ‖S‖ ^ 2 := by ring
      rw [hH2eq] at hA
      have hR : ((N:ℝ) + (H:ℝ)) * ((H:ℝ) * ((N:ℝ) + 2 * ∑ h ∈ Finset.Icc (1:ℕ) (H-1), ‖corr N z (h:ℤ)‖))
          = ((H:ℝ)^2) * (((N:ℝ) + (H:ℝ)) / (H:ℝ) * ((N:ℝ) + 2 * ∑ h ∈ Finset.Icc (1:ℕ) (H-1), ‖corr N z (h:ℤ)‖)) := by
            field_simp [ne_of_gt hHpos]; ring
      rw [hR] at hA
      exact le_of_mul_le_mul_left hA hH2
    have h2 : ((N:ℝ) + (H:ℝ)) / (H:ℝ) ≤ 2 * (N:ℝ) / (H:ℝ) := by
      rw [div_le_div_iff₀ hHpos hHpos]
      have hHN' : (H:ℝ) ≤ (N:ℝ) := by exact_mod_cast hHN
      nlinarith [hHN', hHpos]
    have hsum2 : (N:ℝ) + 2 * ∑ h ∈ Finset.Icc (1:ℕ) (H-1), ‖corr N z (h:ℤ)‖
        = (N:ℝ) + ∑ h ∈ Finset.Icc (1:ℕ) (H-1), 2 * ‖corr N z (h:ℤ)‖ := by
      rw [Finset.mul_sum]
    rw [← hsum2]
    exact le_trans h1 (mul_le_mul_of_nonneg_right h2 hNsum)
  simpa [hS] using hgoal



private noncomputable def flog (t u : ℝ) : ℝ → ℝ :=
  fun x => -(t / (2 * Real.pi)) * Real.log (x + u)

private noncomputable def phi2 (t u h k : ℝ) : ℝ → ℝ :=
  fun x => flog t u (x + h + k) - flog t u (x + h) - flog t u (x + k) + flog t u x

private noncomputable def R2 (h k : ℝ) : ℝ → ℝ :=
  fun A => h * k * (2 * A + h + k) / (A * (A + h) * (A + k) * (A + h + k))

private lemma R2_antitone {h k : ℝ} (hh : 0 ≤ h) (hk : 0 ≤ k) :
    AntitoneOn (R2 h k) (Set.Ioi 0) := by
  intro A hA B hB hAB
  have hA0 : 0 < A := hA
  have hB0 : 0 < B := hB
  have hBA : 0 ≤ B - A := by linarith
  have hdiff : R2 h k A - R2 h k B
      = h*k*(B-A)*(2*A^3*B + A^3*h + A^3*k + 2*A^2*B^2 + 5*A^2*B*h + 5*A^2*B*k + 2*A^2*h^2 + 4*A^2*h*k + 2*A^2*k^2 + 2*A*B^3 + 5*A*B^2*h + 5*A*B^2*k + 4*A*B*h^2 + 10*A*B*h*k + 4*A*B*k^2 + A*h^3 + 4*A*h^2*k + 4*A*h*k^2 + A*k^3 + B^3*h + B^3*k + 2*B^2*h^2 + 4*B^2*h*k + 2*B^2*k^2 + B*h^3 + 4*B*h^2*k + 4*B*h*k^2 + B*k^3 + h^3*k + 2*h^2*k^2 + h*k^3) / (A*B*(A+h)*(A+k)*(B+h)*(B+k)*(A+h+k)*(B+h+k)) := by
    unfold R2
    field_simp
    ring
  rw [← sub_nonneg, hdiff]
  apply div_nonneg
  · positivity
  · positivity

private lemma flog_hasDerivAt {t u x : ℝ} (hx : x + u ≠ 0) :
    HasDerivAt (flog t u) (-(t / (2 * Real.pi)) * (x + u)⁻¹) x := by
  unfold flog
  have hshift : HasDerivAt (fun y : ℝ => y + u) 1 x := (hasDerivAt_id x).add_const u
  have hlog : HasDerivAt (fun y : ℝ => Real.log (y + u)) ((x + u)⁻¹) x := by
    have h := (Real.hasDerivAt_log hx).comp x hshift
    simpa using h
  have h := hlog.const_mul (-(t / (2 * Real.pi)))
  simpa [mul_assoc] using h

private lemma phi2_hasDerivAt {t u h k x : ℝ}
    (h1 : x + h + k + u ≠ 0) (h2 : x + h + u ≠ 0)
    (h3 : x + k + u ≠ 0) (h0 : x + u ≠ 0) :
    HasDerivAt (phi2 t u h k)
      (-(t / (2 * Real.pi)) * R2 h k (x + u)) x := by
  unfold phi2 R2
  have d1 := (flog_hasDerivAt (t := t) (u := u) (x := x + h + k) h1).comp x
    (show HasDerivAt (fun y : ℝ => y + h + k) 1 x by
      simpa using ((hasDerivAt_id x).add_const h).add_const k)
  have d2 := (flog_hasDerivAt (t := t) (u := u) (x := x + h) h2).comp x
    (show HasDerivAt (fun y : ℝ => y + h) 1 x by simpa using (hasDerivAt_id x).add_const h)
  have d3 := (flog_hasDerivAt (t := t) (u := u) (x := x + k) h3).comp x
    (show HasDerivAt (fun y : ℝ => y + k) 1 x by simpa using (hasDerivAt_id x).add_const k)
  have d0 := flog_hasDerivAt (t := t) (u := u) (x := x) h0
  have d1' : HasDerivAt (fun y : ℝ => flog t u (y + h + k))
      (-(t / (2 * Real.pi)) * (x + h + k + u)⁻¹) x := by
    simpa [add_assoc, mul_assoc] using d1
  have d2' : HasDerivAt (fun y : ℝ => flog t u (y + h))
      (-(t / (2 * Real.pi)) * (x + h + u)⁻¹) x := by
    simpa [mul_assoc] using d2
  have d3' : HasDerivAt (fun y : ℝ => flog t u (y + k))
      (-(t / (2 * Real.pi)) * (x + k + u)⁻¹) x := by
    simpa [mul_assoc] using d3
  have e := ((d1'.sub d2').sub d3').add d0
  convert e using 1
  have hA0 : x + u ≠ 0 := h0
  have hAu : x + u + h ≠ 0 := by intro hh; apply h2; linarith
  have hAv : x + u + k ≠ 0 := by intro hh; apply h3; linarith
  have hAuv : x + u + h + k ≠ 0 := by intro hh; apply h1; linarith
  field_simp [hA0, hAu, hAv, hAuv]
  ring

private lemma R2_upper {h k A : ℝ} (hh : 0 ≤ h) (hk : 0 ≤ k)
    (hleA : h ≤ A) (hkeA : k ≤ A) (hA : 0 < A) :
    R2 h k A ≤ 4 * h * k / A ^ 3 := by
  unfold R2
  have hdenpos : 0 < A * (A + h) * (A + k) * (A + h + k) := by positivity
  have hden : A ^ 4 ≤ A * (A + h) * (A + k) * (A + h + k) := by
    have h1 : A ≤ A + h := by linarith
    have h2 : A ≤ A + k := by linarith
    have h3 : A ≤ A + h + k := by linarith
    calc A ^ 4 = A * A * A * A := by ring
      _ ≤ A * (A + h) * (A + k) * (A + h + k) := by gcongr <;> linarith
  have hnum : 2 * A + h + k ≤ 4 * A := by linarith
  have hk0 : 0 ≤ h * k := mul_nonneg hh hk
  have hnum_le : h * k * (2 * A + h + k) ≤ h * k * (4 * A) :=
    mul_le_mul_of_nonneg_left hnum hk0
  have hstep1 : h * k * (2 * A + h + k) / (A * (A + h) * (A + k) * (A + h + k))
      ≤ h * k * (4 * A) / (A * (A + h) * (A + k) * (A + h + k)) := by
    exact div_le_div_of_nonneg_right hnum_le (le_of_lt hdenpos)
  have hstep2 : h * k * (4 * A) / (A * (A + h) * (A + k) * (A + h + k))
      ≤ h * k * (4 * A) / A ^ 4 := by
    have hnum0 : 0 ≤ h * k * (4 * A) := by
      have h4 : (0:ℝ) ≤ 4 * A := by linarith
      exact mul_nonneg hk0 h4
    exact div_le_div_of_nonneg_left hnum0 (by positivity : (0:ℝ) < A ^ 4) hden
  have hstep3 : h * k * (4 * A) / A ^ 4 = 4 * h * k / A ^ 3 := by
    field_simp [ne_of_gt hA]
    ring
  linarith

private lemma R2_lower {h k A N : ℝ} (hh : 0 ≤ h) (hk : 0 ≤ k) (hN : 0 < N)
    (hNA : N ≤ A) (hA3 : A ≤ 3 * N) (hhN : h ≤ N) (hkN : k ≤ N) :
    h * k / (120 * N ^ 3) ≤ R2 h k A := by
  unfold R2
  have hA0 : 0 < A := by linarith
  have hdenpos : 0 < A * (A + h) * (A + k) * (A + h + k) := by positivity
  have hden : A * (A + h) * (A + k) * (A + h + k) ≤ 240 * N ^ 4 := by
    have h1 : A + h ≤ 4 * N := by linarith
    have h2 : A + k ≤ 4 * N := by linarith
    have h3 : A + h + k ≤ 5 * N := by linarith
    calc A * (A + h) * (A + k) * (A + h + k)
        ≤ (3 * N) * (4 * N) * (4 * N) * (5 * N) := by gcongr <;> linarith
      _ = 240 * N ^ 4 := by ring
  have hnum : 2 * N * (h * k) ≤ h * k * (2 * A + h + k) := by
    have hk0 : 0 ≤ h * k := mul_nonneg hh hk
    have hle : 2 * N ≤ 2 * A + h + k := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hle hk0]
  have hstep0 : h * k / (120 * N ^ 3) = (2 * N * (h * k)) / (240 * N ^ 4) := by
    field_simp [ne_of_gt hN]; ring
  have hstep1 : (2 * N * (h * k)) / (240 * N ^ 4)
      ≤ (h * k * (2 * A + h + k)) / (240 * N ^ 4) := by
    exact div_le_div_of_nonneg_right hnum (by positivity)
  have hstep2 : (h * k * (2 * A + h + k)) / (240 * N ^ 4)
      ≤ (h * k * (2 * A + h + k)) / (A * (A + h) * (A + k) * (A + h + k)) := by
    have hnum0 : 0 ≤ h * k * (2 * A + h + k) := by
      have hkk : 0 ≤ h * k := mul_nonneg hh hk
      have h2A : 0 ≤ 2 * A + h + k := by linarith
      exact mul_nonneg hkk h2A
    exact div_le_div_of_nonneg_left hnum0 hdenpos hden
  linarith

private lemma phi2_continuousOn {t u h k x1 x2 : ℝ} (hx : x1 ≤ x2)
    (hpos : ∀ y ∈ Set.Icc x1 x2, 0 < y + u) (hh : 0 ≤ h) (hk : 0 ≤ k) :
    ContinuousOn (phi2 t u h k) (Set.Icc x1 x2) := by
  have hcont_shift : ∀ c : ℝ, (∀ y ∈ Set.Icc x1 x2, 0 < y + u + c) →
      ContinuousOn (fun y : ℝ => flog t u (y + c)) (Set.Icc x1 x2) := by
    intro c hc
    unfold flog
    have hlin : ContinuousOn (fun y : ℝ => y + c + u) (Set.Icc x1 x2) :=
      (continuousOn_id.add continuousOn_const).add continuousOn_const
    have hlog : ContinuousOn (fun y : ℝ => Real.log (y + c + u)) (Set.Icc x1 x2) := by
      apply ContinuousOn.log hlin
      intro y hy
      exact ne_of_gt (by have := hc y hy; linarith)
    exact continuousOn_const.mul hlog
  have h1 : ContinuousOn (fun y : ℝ => flog t u (y + h + k)) (Set.Icc x1 x2) := by
    have := hcont_shift (h + k) (by intro y hy; have := hpos y hy; linarith)
    simpa [add_assoc] using this
  have h2 : ContinuousOn (fun y : ℝ => flog t u (y + h)) (Set.Icc x1 x2) :=
    hcont_shift h (by intro y hy; have := hpos y hy; linarith)
  have h3 : ContinuousOn (fun y : ℝ => flog t u (y + k)) (Set.Icc x1 x2) :=
    hcont_shift k (by intro y hy; have := hpos y hy; linarith)
  have h0 : ContinuousOn (fun y : ℝ => flog t u y) (Set.Icc x1 x2) := by
    have := hcont_shift 0 (by intro y hy; have := hpos y hy; simpa using this)
    simpa using this
  exact ((h1.sub h2).sub h3).add h0

private lemma phi2_slope {t u h k x1 x2 : ℝ} (hx : x1 < x2)
    (hpos : ∀ y ∈ Set.Icc x1 x2, 0 < y + u) (hh : 0 ≤ h) (hk : 0 ≤ k) :
    ∃ c ∈ Set.Ioo x1 x2,
      (phi2 t u h k x2 - phi2 t u h k x1) / (x2 - x1)
        = -(t / (2 * Real.pi)) * R2 h k (c + u) := by
  have hcont : ContinuousOn (phi2 t u h k) (Set.Icc x1 x2) :=
    phi2_continuousOn (le_of_lt hx) hpos hh hk
  have hderiv : ∀ y ∈ Set.Ioo x1 x2, HasDerivAt (phi2 t u h k)
      (-(t / (2 * Real.pi)) * R2 h k (y + u)) y := by
    intro y hy
    have hyI : y ∈ Set.Icc x1 x2 := Set.Ioo_subset_Icc_self hy
    have hpu : 0 < y + u := hpos y hyI
    apply phi2_hasDerivAt
    · have : 0 ≤ h + k := by linarith
      linarith
    · linarith
    · linarith
    · linarith
  obtain ⟨c, hc, hcs⟩ := exists_hasDerivAt_eq_slope (phi2 t u h k)
      (fun y => -(t / (2 * Real.pi)) * R2 h k (y + u)) hx hcont hderiv
  exact ⟨c, hc, hcs.symm⟩

private lemma phase_sum_bound
    (N t u : ℝ) (h k : ℕ) (L : ℕ) (hL : 1 ≤ L)
    (hN : 2 ≤ N) (htN : N ≤ t) (hu0 : 0 < u) (hu1 : u ≤ 1)
    (hh1 : 1 ≤ h) (hk1 : 1 ≤ k)
    (hhN : (h:ℝ) ≤ N) (hkN : (k:ℝ) ≤ N) (hLN : L ≤ N)
    (hcond : t * (h:ℝ) * (k:ℝ) / N ^ 3 ≤ 1 / 4) :
    ‖∑ m ∈ Finset.Icc 1 L, phaseExp (phi2 t u (h:ℝ) (k:ℝ) (N + (m:ℝ)))‖
      ≤ 20 / (t * (h:ℝ) * (k:ℝ) / (1000 * N ^ 3)) := by
  set ρ : ℝ := t * (h:ℝ) * (k:ℝ) / (1000 * N ^ 3) with hρdef
  have hNpos : 0 < N := by linarith
  have hhpos : 0 < (h:ℝ) := by exact_mod_cast hh1
  have hkpos : 0 < (k:ℝ) := by exact_mod_cast hk1
  have hh0 : (0:ℝ) ≤ h := le_of_lt hhpos
  have hk0 : (0:ℝ) ≤ k := le_of_lt hkpos
  have htpos : 0 < t := by linarith
  have hρpos : 0 < ρ := by
    rw [hρdef]; positivity
  have hρ2 : ρ ≤ 1 / 2 := by
    have hA := hcond
    have hρeq : ρ = (t * (h:ℝ) * (k:ℝ) / N ^ 3) / 1000 := by
      rw [hρdef, div_div]
      congr 1
      ring
    rw [hρeq]
    have : (t * (h:ℝ) * (k:ℝ) / N ^ 3) / 1000 ≤ (1/4) / 1000 := by
      exact div_le_div_of_nonneg_right hA (by norm_num)
    norm_num at this ⊢
    linarith
  set g : ℕ → ℝ := fun m => phi2 t u (h:ℝ) (k:ℝ) (N + (m:ℝ)) with hgdef
  -- derivative bounds at any point y in the relevant range
  have hderiv_bound : ∀ y : ℝ, N ≤ y → y ≤ 2 * N + 1 →
      -(1 / 2 : ℝ) ≤ -(t / (2 * Real.pi)) * R2 (h:ℝ) (k:ℝ) (y + u) ∧
      -(t / (2 * Real.pi)) * R2 (h:ℝ) (k:ℝ) (y + u) ≤ -ρ := by
    intro y hyN hy2N
    have hA_low : N ≤ y + u := by linarith
    have hA_up : y + u ≤ 3 * N := by linarith
    have hA_pos : 0 < y + u := by linarith
    -- upper bound on R2
    have hleA : (h:ℝ) ≤ y + u := by linarith
    have hkeA : (k:ℝ) ≤ y + u := by linarith
    have hup := R2_upper hh0 hk0 hleA hkeA hA_pos
    have hRle : R2 (h:ℝ) (k:ℝ) (y + u) ≤ 4 * (h:ℝ) * (k:ℝ) / N ^ 3 := by
      have hpow : N ^ 3 ≤ (y + u) ^ 3 := by
        exact pow_le_pow_left₀ (le_of_lt hNpos) (by linarith) 3
      have hdiv : 4 * (h:ℝ) * (k:ℝ) / (y + u) ^ 3 ≤ 4 * (h:ℝ) * (k:ℝ) / N ^ 3 := by
        have hnum0 : 0 ≤ 4 * (h:ℝ) * (k:ℝ) := by positivity
        exact div_le_div_of_nonneg_left hnum0 (by positivity : (0:ℝ) < N ^ 3) hpow
      linarith
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hup_phi : -(t / (2 * Real.pi)) * R2 (h:ℝ) (k:ℝ) (y + u) ≥
        -(2 * t * (h:ℝ) * (k:ℝ)) / (Real.pi * N ^ 3) := by
      have h1 : (t / (2 * Real.pi)) * R2 (h:ℝ) (k:ℝ) (y + u)
          ≤ 2 * t * (h:ℝ) * (k:ℝ) / (Real.pi * N ^ 3) := by
        calc (t / (2 * Real.pi)) * R2 (h:ℝ) (k:ℝ) (y + u)
            ≤ (t / (2 * Real.pi)) * (4 * (h:ℝ) * (k:ℝ) / N ^ 3) :=
              mul_le_mul_of_nonneg_left hRle (by positivity)
          _ = 2 * t * (h:ℝ) * (k:ℝ) / (Real.pi * N ^ 3) := by
              field_simp [ne_of_gt hpi_pos]; ring
      have hneg := neg_le_neg h1
      simpa [neg_div] using hneg
    have hlower_phi : -(t / (2 * Real.pi)) * R2 (h:ℝ) (k:ℝ) (y + u) ≤ -ρ := by
      have hlow := R2_lower hh0 hk0 hNpos hA_low hA_up hhN hkN
      have hprod : (t / (2 * Real.pi)) * ((h:ℝ) * (k:ℝ) / (120 * N ^ 3))
          ≤ (t / (2 * Real.pi)) * R2 (h:ℝ) (k:ℝ) (y + u) :=
        mul_le_mul_of_nonneg_left hlow (by positivity)
      have heq1 : (t / (2 * Real.pi)) * ((h:ℝ) * (k:ℝ) / (120 * N ^ 3))
          = t * (h:ℝ) * (k:ℝ) / (240 * Real.pi * N ^ 3) := by
        field_simp [ne_of_gt hpi_pos]; ring
      have hge : t * (h:ℝ) * (k:ℝ) / (1000 * N ^ 3)
          ≤ t * (h:ℝ) * (k:ℝ) / (240 * Real.pi * N ^ 3) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hpi4 : Real.pi < 4 := Real.pi_lt_four
        have hnum0 : 0 ≤ t * (h:ℝ) * (k:ℝ) := by positivity
        have hdenle : 240 * Real.pi * N ^ 3 ≤ 1000 * N ^ 3 := by
          have hpi_le : 240 * Real.pi ≤ 1000 := by nlinarith [hpi4]
          exact mul_le_mul_of_nonneg_right hpi_le (by positivity : (0:ℝ) ≤ N ^ 3)
        nlinarith [mul_le_mul_of_nonneg_left hdenle hnum0]
      have hge' : ρ ≤ (t / (2 * Real.pi)) * R2 (h:ℝ) (k:ℝ) (y + u) := by
        rw [hρdef]
        linarith
      linarith
    constructor
    · -- ≥ -1/2
      have hpi_ge : (2 : ℝ) / Real.pi ≤ 1 := by
        have hpi_gt : (2:ℝ) ≤ Real.pi := Real.two_le_pi
        rw [div_le_iff₀ hpi_pos]; linarith
      have hbound : 2 * t * (h:ℝ) * (k:ℝ) / (Real.pi * N ^ 3) ≤ 1 / 2 := by
        have hc := hcond
        have hrew : 2 * t * (h:ℝ) * (k:ℝ) / (Real.pi * N ^ 3)
            = (2 / Real.pi) * (t * (h:ℝ) * (k:ℝ) / N ^ 3) := by
          field_simp [ne_of_gt hpi_pos]; ring
        have hc0 : 0 ≤ t * (h:ℝ) * (k:ℝ) / N ^ 3 := by positivity
        have hprod := mul_le_mul hpi_ge hc hc0 (by norm_num : (0:ℝ) ≤ 1)
        rw [hrew]
        linarith
      have hup' : -(2 * t * (h:ℝ) * (k:ℝ) / (Real.pi * N ^ 3)) ≤
          -(t / (2 * Real.pi)) * R2 (h:ℝ) (k:ℝ) (y + u) := by
        simpa [neg_div] using hup_phi
      linarith
    · exact hlower_phi
  -- differences bounds via MVT
  have hdelta_bounds : ∀ n : ℕ, 1 ≤ n → n < L →
      -(1 / 2 : ℝ) ≤ g (n + 1) - g n ∧ g (n + 1) - g n ≤ -ρ := by
    intro n hn1 hnL
    have hxle : N + (n:ℝ) ≤ N + (n:ℝ) + 1 := by linarith
    have hpos : ∀ y ∈ Set.Icc (N + (n:ℝ)) (N + (n:ℝ) + 1), 0 < y + u := by
      intro y hy
      have hy1 : N + (n:ℝ) ≤ y := hy.1
      have hn0 : (0:ℝ) ≤ n := by positivity
      linarith
    obtain ⟨c, hc, hcs⟩ := phi2_slope (t := t) (u := u) (h := (h:ℝ)) (k := (k:ℝ))
      (by linarith : N + (n:ℝ) < N + (n:ℝ) + 1) hpos hh0 hk0
    have hslope : g (n + 1) - g n = -(t / (2 * Real.pi)) * R2 (h:ℝ) (k:ℝ) (c + u) := by
      have hg1 : g (n + 1) = phi2 t u (h:ℝ) (k:ℝ) (N + (n:ℝ) + 1) := by
        unfold g; congr 1; push_cast; ring
      have hg0 : g n = phi2 t u (h:ℝ) (k:ℝ) (N + (n:ℝ)) := rfl
      rw [hg1, hg0]
      have hx2x1 : N + (n:ℝ) + 1 - (N + (n:ℝ)) = 1 := by ring
      have := hcs
      rw [hx2x1, div_one] at this
      exact this
    have hc_low : N ≤ c := by
      have := hc.1
      have hn0 : (0:ℝ) ≤ n := by positivity
      linarith
    have hc_up : c ≤ 2 * N + 1 := by
      have hc2 := hc.2
      have hL' : (n:ℝ) + 1 ≤ L := by exact_mod_cast (by omega : n + 1 ≤ L)
      have hLNr : (L:ℝ) ≤ N := by exact_mod_cast hLN
      push_cast at hL'
      linarith
    have hb := hderiv_bound c hc_low hc_up
    rw [hslope]
    exact hb
  -- monotonicity of differences
  have hmono : MonotoneOn (fun n => g (n + 1) - g n) (Set.Icc 1 (L - 1)) := by
    intro m1 hm1 m2 hm2 hmle
    dsimp only
    have hm1' : 1 ≤ m1 ∧ m1 ≤ L - 1 := by simpa using hm1
    have hm2' : 1 ≤ m2 ∧ m2 ≤ L - 1 := by simpa using hm2
    obtain ⟨hm11, hm12⟩ := hm1'
    obtain ⟨hm21, hm22⟩ := hm2' 
    rcases lt_or_eq_of_le hmle with hlt | heq
    · -- m1 < m2
      have hm1L : m1 < L := by omega
      have hm2L : m2 < L := by omega
      have hpos1 : ∀ y ∈ Set.Icc (N + (m1:ℝ)) (N + (m1:ℝ) + 1), 0 < y + u := by
        intro y hy
        have hn0 : (0:ℝ) ≤ (m1:ℝ) := by positivity
        linarith [hy.1]
      have hpos2 : ∀ y ∈ Set.Icc (N + (m2:ℝ)) (N + (m2:ℝ) + 1), 0 < y + u := by
        intro y hy
        have hn0 : (0:ℝ) ≤ (m2:ℝ) := by positivity
        linarith [hy.1]
      obtain ⟨c1, hc1, hcs1⟩ := phi2_slope (t := t) (u := u) (h := (h:ℝ)) (k := (k:ℝ))
        (by linarith : N + (m1:ℝ) < N + (m1:ℝ) + 1) hpos1 hh0 hk0
      obtain ⟨c2, hc2, hcs2⟩ := phi2_slope (t := t) (u := u) (h := (h:ℝ)) (k := (k:ℝ))
        (by linarith : N + (m2:ℝ) < N + (m2:ℝ) + 1) hpos2 hh0 hk0
      have hd1 : g (m1 + 1) - g m1 = -(t / (2 * Real.pi)) * R2 (h:ℝ) (k:ℝ) (c1 + u) := by
        have hg1 : g (m1 + 1) = phi2 t u (h:ℝ) (k:ℝ) (N + (m1:ℝ) + 1) := by
          unfold g; congr 1; push_cast; ring
        rw [hg1]
        have hx2x1 : N + (m1:ℝ) + 1 - (N + (m1:ℝ)) = 1 := by ring
        have := hcs1; rw [hx2x1, div_one] at this; exact this
      have hd2 : g (m2 + 1) - g m2 = -(t / (2 * Real.pi)) * R2 (h:ℝ) (k:ℝ) (c2 + u) := by
        have hg1 : g (m2 + 1) = phi2 t u (h:ℝ) (k:ℝ) (N + (m2:ℝ) + 1) := by
          unfold g; congr 1; push_cast; ring
        rw [hg1]
        have hx2x1 : N + (m2:ℝ) + 1 - (N + (m2:ℝ)) = 1 := by ring
        have := hcs2; rw [hx2x1, div_one] at this; exact this
      rw [hd1, hd2]
      have hc_le : c1 < c2 := by
        have h1 : c1 < N + (m1:ℝ) + 1 := hc1.2
        have h2 : N + (m2:ℝ) < c2 := hc2.1
        have hmcast : (m1:ℝ) + 1 ≤ (m2:ℝ) := by exact_mod_cast (by omega : m1 + 1 ≤ m2)
        linarith
      have hA_le : c1 + u ≤ c2 + u := by linarith
      have hc1pos : 0 < c1 + u := by
        have hc1l := hc1.1
        have hm0 : (0:ℝ) ≤ m1 := by positivity
        linarith
      have hc2pos : 0 < c2 + u := by linarith
      have hRle : R2 (h:ℝ) (k:ℝ) (c2 + u) ≤ R2 (h:ℝ) (k:ℝ) (c1 + u) :=
        R2_antitone hh0 hk0 hc1pos hc2pos hA_le
      have hcoef : 0 ≤ t / (2 * Real.pi) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hRle hcoef]
    · -- equal
      rw [heq]
  have hmain := kusmin_landau_neg 1 L g ρ hρpos hρ2
    (fun n hn1 hnL => (hdelta_bounds n (by omega) (by omega)).1)
    (fun n hn1 hnL => (hdelta_bounds n (by omega) (by omega)).2)
    hmono
  simpa [g] using hmain



private lemma cpow_eq_phaseExp {n : ℕ} {t u : ℝ} (hn : 0 < n) (hu : 0 < u) :
    (((n:ℂ) + (u:ℂ)) ^ (-(t:ℂ) * Complex.I)) = phaseExp (flog t u (n:ℝ)) := by
  have hx : 0 < (n:ℝ) + u := by positivity
  have hbase : ((n:ℂ) + (u:ℂ)) = (((n:ℝ) + u : ℝ) : ℂ) := by push_cast; ring
  rw [hbase, Complex.cpow_def_of_ne_zero (by exact_mod_cast ne_of_gt hx)]
  have hlog : Complex.log ((((n:ℝ) + u : ℝ)) : ℂ) = ((Real.log ((n:ℝ) + u) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_log (le_of_lt hx)]
  rw [hlog]
  unfold phaseExp flog
  congr 1
  push_cast
  field_simp [Real.pi_ne_zero]
  ring

private lemma phaseExp_combine (a b c d : ℝ) :
    phaseExp a * starRingEnd ℂ (phaseExp b) * starRingEnd ℂ (phaseExp c) * phaseExp d
      = phaseExp (a - b - c + d) := by
  rw [← phaseExp_neg b, ← phaseExp_neg c]
  rw [← phaseExp_add, ← phaseExp_add, ← phaseExp_add]
  congr 1

private lemma sum_Icc_nat_int (f : ℤ → ℂ) (L : ℕ) :
    ∑ m ∈ Finset.Icc 1 L, f (m:ℤ) = ∑ m ∈ Finset.Icc (1:ℤ) (L:ℤ), f m := by
  refine Finset.sum_bij (fun (m : ℕ) (_ : m ∈ Finset.Icc 1 L) => (m:ℤ)) ?_ ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_Icc] at hm ⊢
    omega
  · intro a _ b _ h
    simpa using h
  · intro m hm
    simp only [Finset.mem_Icc] at hm
    refine ⟨m.toNat, ?_, ?_⟩
    · simp only [Finset.mem_Icc]
      omega
    · exact Int.toNat_of_nonneg (by omega)
  · intro m _
    rfl


private noncomputable def zSeq (N M : ℕ) (t u : ℝ) : ℤ → ℂ :=
  fun m => if 1 ≤ m ∧ m ≤ (M:ℤ) then phaseExp (flog t u ((N:ℝ) + (m.toNat:ℝ))) else 0

private noncomputable def wSeq (N M : ℕ) (t u : ℝ) (h : ℕ) : ℤ → ℂ :=
  fun m => zSeq N M t u (m + (h:ℤ)) * starRingEnd ℂ (zSeq N M t u m)

private lemma toNat_cast_eq_real {m : ℤ} (h0 : 0 ≤ m) : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by
  have h : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg h0
  exact_mod_cast h

private lemma zSeq_norm (N M : ℕ) (t u : ℝ) (m : ℤ) :
    ‖zSeq N M t u m‖ ≤ 1 := by
  unfold zSeq
  split_ifs with h
  · rw [phaseExp_norm]
  · simp

private lemma zSeq_eq_of_mem {N M : ℕ} {t u : ℝ} {m : ℤ}
    (h1 : 1 ≤ m) (h2 : m ≤ (M:ℤ)) :
    zSeq N M t u m = phaseExp (flog t u ((N:ℝ) + (m.toNat:ℝ))) := by
  unfold zSeq
  simp [h1, h2]

private lemma zSeq_eq_zero_of_gt {N M : ℕ} {t u : ℝ} {m : ℤ} (hm : (M:ℤ) < m) :
    zSeq N M t u m = 0 := by
  unfold zSeq
  have hnot : ¬ (1 ≤ m ∧ m ≤ (M:ℤ)) := by omega
  simp [hnot]

private lemma zSeq_zero (N M : ℕ) (t u : ℝ) (hMN : M ≤ N) {m : ℤ}
    (hm : m < 1 ∨ (N:ℤ) < m) : zSeq N M t u m = 0 := by
  unfold zSeq
  have hnot : ¬ (1 ≤ m ∧ m ≤ (M:ℤ)) := by
    rcases hm with hlt | hgt
    · omega
    · omega
  simp [hnot]

private lemma wSeq_norm (N M : ℕ) (t u : ℝ) (h : ℕ) (m : ℤ) :
    ‖wSeq N M t u h m‖ ≤ 1 := by
  unfold wSeq
  rw [norm_mul, RCLike.norm_conj]
  have h1 := zSeq_norm N M t u (m + (h:ℤ))
  have h2 := zSeq_norm N M t u m
  have h1n := norm_nonneg (zSeq N M t u (m + (h:ℤ)))
  have h2n := norm_nonneg (zSeq N M t u m)
  nlinarith

private lemma wSeq_zero (N M : ℕ) (t u : ℝ) (h : ℕ) (hMN : M ≤ N) {m : ℤ}
    (hm : m < 1 ∨ (N:ℤ) < m) : wSeq N M t u h m = 0 := by
  unfold wSeq
  rw [zSeq_zero N M t u hMN hm, map_zero, mul_zero]

private lemma corr_wSeq_eq (N M : ℕ) (t u : ℝ) (h k : ℕ)
    (hh1 : 1 ≤ h) (hk1 : 1 ≤ k) (hhk : h + k ≤ M) (hMN : M ≤ N) :
    corr N (wSeq N M t u h) (k:ℤ)
      = ∑ m ∈ Finset.Icc 1 (M - h - k),
          phaseExp (phi2 t u (h:ℝ) (k:ℝ) ((N:ℝ) + (m:ℝ))) := by
  set L : ℕ := M - h - k with hLdef
  have hsum_nz : corr N (wSeq N M t u h) (k:ℤ)
      = ∑ m ∈ Finset.Icc (1:ℤ) (N:ℤ),
          (if (1 ≤ m ∧ m + (h:ℤ) + (k:ℤ) ≤ (M:ℤ))
            then phaseExp (phi2 t u (h:ℝ) (k:ℝ) ((N:ℝ) + (m:ℝ)))
            else 0) := by
    unfold corr wSeq
    apply Finset.sum_congr rfl
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmN : m ≤ (N:ℤ) := (Finset.mem_Icc.mp hm).2
    by_cases hcond : 1 ≤ m ∧ m + (h:ℤ) + (k:ℤ) ≤ (M:ℤ)
    · -- all factors live in the support
      have h1 := hcond.1
      have h2 := hcond.2
      have hm_le : m ≤ (M:ℤ) := by omega
      have hmh1 : 1 ≤ m + (h:ℤ) := by omega
      have hmhM : m + (h:ℤ) ≤ (M:ℤ) := by omega
      have hmk1 : 1 ≤ m + (k:ℤ) := by omega
      have hmkM : m + (k:ℤ) ≤ (M:ℤ) := by omega
      have hmhk1 : 1 ≤ m + (h:ℤ) + (k:ℤ) := by omega
      rw [show m + (k:ℤ) + (h:ℤ) = m + (h:ℤ) + (k:ℤ) by ring]
      rw [zSeq_eq_of_mem hmhk1 h2, zSeq_eq_of_mem hmk1 hmkM,
          zSeq_eq_of_mem hmh1 hmhM, zSeq_eq_of_mem hm1 hm_le]
      -- convert to phase combination
      have hm0 : 0 ≤ m := by omega
      have hmt : ((m.toNat : ℕ) : ℝ) = (m:ℝ) := toNat_cast_eq_real hm0
      have hmh0 : 0 ≤ m + (h:ℤ) + (k:ℤ) := by omega
      have hmk0 : 0 ≤ m + (k:ℤ) := by omega
      have hmh0' : 0 ≤ m + (h:ℤ) := by omega
      have ht1 : (((m + (h:ℤ) + (k:ℤ)).toNat : ℕ) : ℝ) = (m:ℝ) + (h:ℝ) + (k:ℝ) := by
        rw [toNat_cast_eq_real hmh0]; push_cast; ring
      have ht2 : (((m + (k:ℤ)).toNat : ℕ) : ℝ) = (m:ℝ) + (k:ℝ) := by
        rw [toNat_cast_eq_real hmk0]; push_cast; ring
      have ht3 : (((m + (h:ℤ)).toNat : ℕ) : ℝ) = (m:ℝ) + (h:ℝ) := by
        rw [toNat_cast_eq_real hmh0']; push_cast; ring
      rw [ht1, ht2, ht3, hmt]
      simp only [map_mul, Complex.conj_conj]
      rw [← mul_assoc]
      rw [phaseExp_combine, if_pos hcond]
      congr 1
      unfold phi2 flog
      ring
    · -- one factor vanishes
      have hgt : (M:ℤ) < m + (h:ℤ) + (k:ℤ) := by
        by_contra hc
        push_neg at hc
        exact hcond ⟨hm1, hc⟩
      have hzero : zSeq N M t u (m + (k:ℤ) + (h:ℤ)) = 0 := by
        apply zSeq_eq_zero_of_gt
        omega
      rw [hzero]
      simp [hcond]
  rw [hsum_nz]
  -- now restrict the sum from Icc 1 N to Icc 1 L
  have hconv : ∀ m ∈ Finset.Icc (1:ℤ) (N:ℤ),
      (1 ≤ m ∧ m + (h:ℤ) + (k:ℤ) ≤ (M:ℤ)) ↔ m ∈ Finset.Icc (1:ℤ) (L:ℤ) := by
    intro m hm
    have hm1 := (Finset.mem_Icc.mp hm).1
    have hmN := (Finset.mem_Icc.mp hm).2
    simp only [Finset.mem_Icc]
    constructor
    · intro hc; constructor <;> omega
    · intro hc; constructor
      · exact hc.1
      · have hL : (L:ℤ) = (M:ℤ) - (h:ℤ) - (k:ℤ) := by
          have : L = M - h - k := hLdef
          omega
        omega
  have h1 : ∑ m ∈ Finset.Icc (1:ℤ) (N:ℤ),
        (if (1 ≤ m ∧ m + (h:ℤ) + (k:ℤ) ≤ (M:ℤ))
          then phaseExp (phi2 t u (h:ℝ) (k:ℝ) ((N:ℝ) + (m:ℝ))) else 0)
      = ∑ m ∈ Finset.Icc (1:ℤ) (N:ℤ),
          (if m ∈ Finset.Icc (1:ℤ) (L:ℤ)
            then phaseExp (phi2 t u (h:ℝ) (k:ℝ) ((N:ℝ) + (m:ℝ))) else 0) := by
    apply Finset.sum_congr rfl; intro m hm
    have hcv := hconv m hm
    by_cases hc : (1 ≤ m ∧ m + (h:ℤ) + (k:ℤ) ≤ (M:ℤ))
    · have hc2 : m ∈ Finset.Icc (1:ℤ) (L:ℤ) := hcv.mp hc
      simp [hc, hc2]
    · have hc2 : m ∉ Finset.Icc (1:ℤ) (L:ℤ) := by
        intro hmem; exact hc (hcv.mpr hmem)
      simp [hc, hc2]
  rw [h1]
  rw [Finset.sum_ite_mem]
  have hLF : (L:ℤ) = (M:ℤ) - (h:ℤ) - (k:ℤ) := by
    have h1 : L + h + k = M := by omega
    have h1' : (L:ℤ) + (h:ℤ) + (k:ℤ) = (M:ℤ) := by exact_mod_cast h1
    omega
  have hsub : Finset.Icc (1:ℤ) (N:ℤ) ∩ Finset.Icc (1:ℤ) (L:ℤ) = Finset.Icc (1:ℤ) (L:ℤ) := by
    ext m
    simp only [Finset.mem_inter, Finset.mem_Icc]
    constructor
    · intro h; exact h.2
    · intro h; exact ⟨⟨h.1, by omega⟩, h⟩
  rw [hsub]
  -- rewrite to Nat-indexed sum
  rw [← sum_Icc_nat_int (fun m => phaseExp (phi2 t u (h:ℝ) (k:ℝ) ((N:ℝ) + (m:ℝ)))) L]
  apply Finset.sum_congr rfl
  intro m _
  congr 2


private lemma cpow_it_norm (n : ℕ) (t u : ℝ) (hn : 0 < n) (hu : 0 < u) :
    ‖((n:ℂ) + (u:ℂ)) ^ (-(t:ℂ) * Complex.I)‖ = 1 := by
  rw [cpow_eq_phaseExp hn hu, phaseExp_norm]

private lemma harmonic_le_one_add_log_N (H N : ℕ) (hH : 1 ≤ H) (hHN : H ≤ N) (hN : 2 ≤ N) :
    harmonic (H - 1) ≤ 1 + Real.log (N:ℝ) := by
  have h1 : harmonic (H - 1) ≤ 1 + Real.log ((H - 1 : ℕ) : ℝ) := harmonic_le_one_add_log (H-1)
  have h2 : Real.log ((H - 1 : ℕ) : ℝ) ≤ Real.log (N:ℝ) := by
    rcases Nat.eq_zero_or_pos (H - 1) with h0 | hpos
    · rw [h0]; simp
      have : 0 < Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
      linarith
    · have hle : ((H - 1 : ℕ) : ℝ) ≤ (N:ℝ) := by exact_mod_cast (by omega : H - 1 ≤ N)
      exact Real.log_le_log (by exact_mod_cast hpos) hle
  linarith

private lemma sum_Icc_one_div_eq_harmonic (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) = (harmonic n : ℝ) := by
  rw [harmonic_eq_sum_Icc]
  push_cast
  apply Finset.sum_congr rfl
  intro k _
  rw [one_div]



private lemma H_props (N : ℕ) (t : ℝ) (hN : 1048576 ≤ N) (htN : (N:ℝ) ≤ t)
    (ht_bound : t ≤ (N:ℝ) ^ ((13:ℝ)/5)) :
    let X : ℝ := min (Real.sqrt (Real.sqrt ((N:ℝ)^3))) (Real.sqrt ((N:ℝ)^3 / t))
    let H : ℕ := Nat.floor (X / 2)
    4 ≤ X ∧ 1 ≤ H ∧ H ≤ N ∧ (H:ℝ) ≤ X / 2 ∧ X / 4 ≤ (H:ℝ) ∧
      (H:ℝ) ^ 2 * t / (N:ℝ) ^ 3 ≤ 1 / 4 := by
  intro X H
  have hN2 : (2:ℝ) ≤ (N:ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
  have hNpos : (0:ℝ) < (N:ℝ) := by linarith
  have htpos : 0 < t := by linarith
  have hN1 : (1:ℝ) ≤ (N:ℝ) := by linarith
  -- power bound N^(2/5) >= 256
  have hN5 : ((16:ℝ)^5) ≤ (N:ℝ) := by
    have h : ((1048576 : ℕ) : ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
    norm_num at h ⊢
    exact h
  have hrpow16 : (((16:ℝ)^5) ^ ((2:ℝ)/5)) = 256 := by
    have h16 : ((16:ℝ)^5) = (16:ℝ) ^ (5:ℝ) := (Real.rpow_natCast (16:ℝ) 5).symm
    calc (((16:ℝ)^5) ^ ((2:ℝ)/5))
        = ((16:ℝ) ^ (5:ℝ)) ^ ((2:ℝ)/5) := by rw [h16]
      _ = (16:ℝ) ^ ((5:ℝ) * ((2:ℝ)/5)) := (Real.rpow_mul (by norm_num) 5 (2/5)).symm
      _ = (16:ℝ) ^ (2:ℝ) := by norm_num
      _ = (16:ℝ) ^ 2 := Real.rpow_natCast _ _
      _ = 256 := by norm_num
  have hN25 : (256:ℝ) ≤ (N:ℝ) ^ ((2:ℝ)/5) := by
    have hle := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ (16:ℝ)^5) hN5
      (by norm_num : (0:ℝ) ≤ (2:ℝ)/5)
    rw [hrpow16] at hle
    exact hle
  have hpowadd : (N:ℝ) ^ ((2:ℝ)/5) * (N:ℝ) ^ ((13:ℝ)/5) = (N:ℝ)^3 := by
    rw [← Real.rpow_add hNpos]
    have hsum : ((2:ℝ)/5 + (13:ℝ)/5) = ((3:ℕ):ℝ) := by norm_num
    rw [hsum, Real.rpow_natCast]
  have hN135pos : (0:ℝ) ≤ (N:ℝ) ^ ((13:ℝ)/5) :=
    le_of_lt (Real.rpow_pos_of_pos hNpos _)
  have ht16 : 16 * t ≤ (N:ℝ)^3 := by
    have h1 : 16 * t ≤ 16 * (N:ℝ) ^ ((13:ℝ)/5) := by nlinarith [ht_bound]
    have h2 : (16:ℝ) ≤ (N:ℝ) ^ ((2:ℝ)/5) := by linarith [hN25]
    have h3 : 16 * (N:ℝ) ^ ((13:ℝ)/5) ≤ (N:ℝ) ^ ((2:ℝ)/5) * (N:ℝ) ^ ((13:ℝ)/5) :=
      mul_le_mul_of_nonneg_right h2 hN135pos
    linarith [hpowadd]
  -- X bounds
  have hHub4 : (4:ℝ) ≤ Real.sqrt (Real.sqrt ((N:ℝ)^3)) := by
    rw [Real.le_sqrt (by norm_num) (Real.sqrt_nonneg _)]
    norm_num
    rw [Real.le_sqrt (by norm_num : (0:ℝ) ≤ 16) (by positivity)]
    have h16N : (16:ℝ) ≤ (N:ℝ) := by linarith [hN2]
    have hcube : (16:ℝ)^3 ≤ (N:ℝ)^3 := pow_le_pow_left₀ (by norm_num) h16N 3
    norm_num at hcube ⊢
    linarith
  have hRight4 : (4:ℝ) ≤ Real.sqrt ((N:ℝ)^3 / t) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    rw [le_div_iff₀ htpos]
    norm_num
    linarith
  have hX4 : (4:ℝ) ≤ X := by
    rw [show X = min (Real.sqrt (Real.sqrt ((N:ℝ)^3))) (Real.sqrt ((N:ℝ)^3 / t)) from rfl]
    exact le_min hHub4 hRight4
  have hXnonneg : (0:ℝ) ≤ X := by linarith
  have hXleleft : X ≤ Real.sqrt (Real.sqrt ((N:ℝ)^3)) := by
    rw [show X = min (Real.sqrt (Real.sqrt ((N:ℝ)^3))) (Real.sqrt ((N:ℝ)^3 / t)) from rfl]
    exact min_le_left _ _
  have hXleright : X ≤ Real.sqrt ((N:ℝ)^3 / t) := by
    rw [show X = min (Real.sqrt (Real.sqrt ((N:ℝ)^3))) (Real.sqrt ((N:ℝ)^3 / t)) from rfl]
    exact min_le_right _ _
  -- H bounds
  have hHub_le_N : Real.sqrt (Real.sqrt ((N:ℝ)^3)) ≤ (N:ℝ) := by
    have h1 : (N:ℝ)^3 ≤ (N:ℝ)^4 := by
      calc (N:ℝ)^3 = (N:ℝ)^3 * 1 := by ring
        _ ≤ (N:ℝ)^3 * (N:ℝ) := mul_le_mul_of_nonneg_left hN1 (by positivity)
        _ = (N:ℝ)^4 := by ring
    have h2 : Real.sqrt (Real.sqrt ((N:ℝ)^3)) ≤ Real.sqrt (Real.sqrt ((N:ℝ)^4)) :=
      Real.sqrt_le_sqrt (Real.sqrt_le_sqrt h1)
    have h3 : Real.sqrt (Real.sqrt ((N:ℝ)^4)) = (N:ℝ) := by
      rw [show (N:ℝ)^4 = ((N:ℝ)^2)^2 by ring, Real.sqrt_sq (by positivity),
          Real.sqrt_sq (by positivity)]
    linarith
  have hXleN : X ≤ (N:ℝ) := le_trans hXleleft hHub_le_N
  have hH1 : 1 ≤ H := by
    have h : 1 ≤ X / 2 := by linarith [hX4]
    have hfloor : 1 ≤ ⌊X / 2⌋₊ := Nat.floor_pos.mpr h
    simpa [H] using hfloor
  have hHle : (H:ℝ) ≤ X / 2 := by
    have : (H:ℝ) = (⌊X / 2⌋₊ : ℝ) := rfl
    rw [this]
    exact Nat.floor_le (by positivity)
  have hHN : H ≤ N := by
    have hreal : (H:ℝ) ≤ (N:ℝ) := by linarith [hHle, hXleN]
    exact_mod_cast hreal
  have hHge : X / 4 ≤ (H:ℝ) := by
    have hlt := Nat.lt_floor_add_one (X / 2)
    have : X / 2 - 1 < (⌊X / 2⌋₊ : ℝ) := by linarith
    have : (H:ℝ) = (⌊X / 2⌋₊ : ℝ) := rfl
    rw [this]
    linarith [hX4]
  -- KL condition
  have hHsq : (H:ℝ)^2 ≤ X^2 / 4 := by
    calc (H:ℝ)^2 ≤ (X/2)^2 := by
          apply pow_le_pow_left₀ (by positivity) hHle
      _ = X^2 / 4 := by ring
  have hXsq : X^2 ≤ (N:ℝ)^3 / t := by
    have h := pow_le_pow_left₀ hXnonneg hXleright 2
    rw [Real.sq_sqrt (by positivity)] at h
    exact h
  have hcond : (H:ℝ)^2 * t / (N:ℝ)^3 ≤ 1 / 4 := by
    have h1 : (H:ℝ)^2 * t ≤ X^2 / 4 * t :=
      mul_le_mul_of_nonneg_right hHsq (le_of_lt htpos)
    have h2 : X^2 / 4 * t ≤ ((N:ℝ)^3 / t) / 4 * t := by
      have := mul_le_mul_of_nonneg_right hXsq (le_of_lt htpos)
      linarith
    have h3 : ((N:ℝ)^3 / t) / 4 * t = (N:ℝ)^3 / 4 := by
      field_simp [ne_of_gt htpos]; ring
    have h4 : (H:ℝ)^2 * t ≤ (N:ℝ)^3 / 4 := by linarith
    rw [div_le_iff₀ (by positivity : (0:ℝ) < (N:ℝ)^3)]
    linarith
  exact ⟨hX4, hH1, hHN, hHle, hHge, hcond⟩



private lemma corr_wSeq_zero_of_gt (N M : ℕ) (t u : ℝ) (h k : ℕ)
    (hh1 : 1 ≤ h) (hk1 : 1 ≤ k) (hgt : M < h + k) :
    corr N (wSeq N M t u h) (k:ℤ) = 0 := by
  unfold corr wSeq
  apply Finset.sum_eq_zero
  intro m hm
  have hm1 := (Finset.mem_Icc.mp hm).1
  have hgt' : (M:ℤ) < m + (k:ℤ) + (h:ℤ) := by omega
  have hzero := zSeq_eq_zero_of_gt (N:=N) (M:=M) (t:=t) (u:=u) hgt'
  rw [hzero]
  simp

private lemma corr_U_bound
    (N M : ℕ) (t u : ℝ) (h k : ℕ)
    (hN2 : 2 ≤ (N:ℝ)) (htN : (N:ℝ) ≤ t) (hu0 : 0 < u) (hu1 : u ≤ 1)
    (hMN : M ≤ N) (hh1 : 1 ≤ h) (hk1 : 1 ≤ k)
    (hhN : (h:ℝ) ≤ (N:ℝ)) (hkN : (k:ℝ) ≤ (N:ℝ))
    (hcond : t * (h:ℝ) * (k:ℝ) / (N:ℝ)^3 ≤ 1/4) :
    ‖corr N (wSeq N M t u h) (k:ℤ)‖ ≤ 20000 * (N:ℝ)^3 / (t * (h:ℝ) * (k:ℝ)) := by
  have hNpos : 0 < (N:ℝ) := by linarith
  have htpos : 0 < t := by linarith
  have hhpos : 0 < (h:ℝ) := by exact_mod_cast hh1
  have hkpos : 0 < (k:ℝ) := by exact_mod_cast hk1
  by_cases hhkm : h + k ≤ M
  · by_cases hL1 : 1 ≤ M - h - k
    · have hLN : M - h - k ≤ N := by omega
      have heq := corr_wSeq_eq N M t u h k hh1 hk1 hhkm hMN
      have hLNr : ((M - h - k : ℕ) : ℝ) ≤ (N:ℝ) := by exact_mod_cast hLN
      have hp := phase_sum_bound (N:ℝ) t u h k (M - h - k) hL1 hN2 htN hu0 hu1
        hh1 hk1 hhN hkN hLNr hcond
      have hval : 20 / (t * (h:ℝ) * (k:ℝ) / (1000 * (N:ℝ)^3))
          = 20000 * (N:ℝ)^3 / (t * (h:ℝ) * (k:ℝ)) := by
        field_simp [ne_of_gt hNpos, ne_of_gt htpos, ne_of_gt hhpos, ne_of_gt hkpos]
        ring
      rw [heq, ← hval]
      exact hp
    · have hL0 : M - h - k = 0 := by omega
      have heq := corr_wSeq_eq N M t u h k hh1 hk1 hhkm hMN
      rw [heq, hL0]
      have hempty : Finset.Icc (1:ℕ) 0 = ∅ := by simp
      rw [hempty, Finset.sum_empty, norm_zero]
      positivity
  · have hgt : M < h + k := by omega
    rw [corr_wSeq_zero_of_gt N M t u h k hh1 hk1 hgt, norm_zero]
    positivity


private lemma corr_sq_bound
    (N M : ℕ) (t u : ℝ) (h H : ℕ)
    (hN2 : 2 ≤ (N:ℝ)) (htN : (N:ℝ) ≤ t) (hu0 : 0 < u) (hu1 : u ≤ 1)
    (hMN : M ≤ N) (hH1 : 1 ≤ H) (hHN : H ≤ N)
    (hh1 : 1 ≤ h) (hhH : h ≤ H - 1)
    (hHcond : (H:ℝ)^2 * t / (N:ℝ)^3 ≤ 1/4) :
    ‖corr N (zSeq N M t u) (h:ℤ)‖ ^ 2
      ≤ 2 * (N:ℝ)^2 / (H:ℝ)
        + 80000 * (N:ℝ)^4 * (1 + Real.log (N:ℝ)) / (t * (H:ℝ) * (h:ℝ)) := by
  have hNpos : 0 < (N:ℝ) := by linarith
  have htpos : 0 < t := by linarith
  have hH0 : (0:ℝ) < (H:ℝ) := by exact_mod_cast hH1
  have hh0 : (0:ℝ) < (h:ℝ) := by exact_mod_cast hh1
  have hh_le_H : (h:ℝ) ≤ (H:ℝ) := by exact_mod_cast (by omega : h ≤ H)
  have hh_le_N : (h:ℝ) ≤ (N:ℝ) := by exact_mod_cast (by omega : h ≤ N)
  -- bound each U_{h,k}
  have hUk : ∀ k ∈ Finset.Icc (1:ℕ) (H-1),
      ‖corr N (wSeq N M t u h) (k:ℤ)‖ ≤ 20000 * (N:ℝ)^3 / (t * (h:ℝ) * (k:ℝ)) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkH : k ≤ H - 1 := (Finset.mem_Icc.mp hk).2
    have hk_le_H : (k:ℝ) ≤ (H:ℝ) := by exact_mod_cast (by omega : k ≤ H)
    have hk_le_N : (k:ℝ) ≤ (N:ℝ) := by exact_mod_cast (by omega : k ≤ N)
    have hkpos : 0 < (k:ℝ) := by exact_mod_cast hk1
    have h_hk_le : (h:ℝ) * (k:ℝ) ≤ (H:ℝ)^2 := by
      calc (h:ℝ) * (k:ℝ) ≤ (H:ℝ) * (H:ℝ) :=
            mul_le_mul hh_le_H hk_le_H (le_of_lt hkpos) (le_of_lt hH0)
        _ = (H:ℝ)^2 := by ring
    have hcond_hk : t * (h:ℝ) * (k:ℝ) / (N:ℝ)^3 ≤ 1/4 := by
      rw [div_le_iff₀ (by positivity : (0:ℝ) < (N:ℝ)^3)]
      have h1 := mul_le_mul_of_nonneg_left h_hk_le (le_of_lt htpos)
      have h2 := hHcond
      rw [div_le_iff₀ (by positivity : (0:ℝ) < (N:ℝ)^3)] at h2
      linarith
    exact corr_U_bound N M t u h k hN2 htN hu0 hu1 hMN hh1 hk1 hh_le_N hk_le_N hcond_hk
  -- sum of U bounds
  have hsum_k : ∑ k ∈ Finset.Icc (1:ℕ) (H-1), ‖corr N (wSeq N M t u h) (k:ℤ)‖
      ≤ (20000 * (N:ℝ)^3 / (t * (h:ℝ))) * (1 + Real.log (N:ℝ)) := by
    calc ∑ k ∈ Finset.Icc (1:ℕ) (H-1), ‖corr N (wSeq N M t u h) (k:ℤ)‖
        ≤ ∑ k ∈ Finset.Icc (1:ℕ) (H-1), (20000 * (N:ℝ)^3 / (t * (h:ℝ) * (k:ℝ))) :=
          Finset.sum_le_sum (fun k hk => hUk k hk)
      _ = ∑ k ∈ Finset.Icc (1:ℕ) (H-1),
            ((20000 * (N:ℝ)^3 / (t * (h:ℝ))) * (1 / (k:ℝ))) := by
          apply Finset.sum_congr rfl
          intro k hk
          have hkpos : 0 < (k:ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
          field_simp [ne_of_gt hkpos, ne_of_gt htpos, ne_of_gt hh0]
      _ = (20000 * (N:ℝ)^3 / (t * (h:ℝ))) *
            ∑ k ∈ Finset.Icc (1:ℕ) (H-1), (1 : ℝ) / (k:ℝ) := by
          rw [Finset.mul_sum]
      _ = (20000 * (N:ℝ)^3 / (t * (h:ℝ))) * (harmonic (H-1) : ℝ) := by
          rw [sum_Icc_one_div_eq_harmonic]
      _ ≤ (20000 * (N:ℝ)^3 / (t * (h:ℝ))) * (1 + Real.log (N:ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact harmonic_le_one_add_log_N H N hH1 hHN (by exact_mod_cast hN2)
  -- apply Weyl differencing to wSeq
  have hw := weyl_differencing N H hH1 hHN (wSeq N M t u h)
      (fun m => wSeq_norm N M t u h m) (fun m hm => wSeq_zero N M t u h hMN hm)
  have hsumw : ∑ m ∈ Finset.Icc (1:ℤ) (N:ℤ), wSeq N M t u h m
      = corr N (zSeq N M t u) (h:ℤ) := by
    unfold wSeq corr
    rfl
  rw [hsumw] at hw
  calc ‖corr N (zSeq N M t u) (h:ℤ)‖ ^ 2
      ≤ (2 * (N:ℝ) / (H:ℝ)) *
          ((N:ℝ) + ∑ k ∈ Finset.Icc (1:ℕ) (H-1), 2 * ‖corr N (wSeq N M t u h) (k:ℤ)‖) := hw
    _ ≤ (2 * (N:ℝ) / (H:ℝ)) *
          ((N:ℝ) + 2 * ((20000 * (N:ℝ)^3 / (t * (h:ℝ))) * (1 + Real.log (N:ℝ)))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h2 : ∑ k ∈ Finset.Icc (1:ℕ) (H-1), 2 * ‖corr N (wSeq N M t u h) (k:ℤ)‖
            = 2 * ∑ k ∈ Finset.Icc (1:ℕ) (H-1), ‖corr N (wSeq N M t u h) (k:ℤ)‖ := by
          rw [Finset.mul_sum]
        rw [h2]
        linarith [hsum_k]
    _ = 2 * (N:ℝ)^2 / (H:ℝ)
          + 80000 * (N:ℝ)^4 * (1 + Real.log (N:ℝ)) / (t * (H:ℝ) * (h:ℝ)) := by
        field_simp [ne_of_gt hH0, ne_of_gt htpos, ne_of_gt hh0]
        ring


private lemma sum_corr_bound
    (N M : ℕ) (t u : ℝ) (H : ℕ)
    (hN2 : 2 ≤ (N:ℝ)) (htN : (N:ℝ) ≤ t) (hu0 : 0 < u) (hu1 : u ≤ 1)
    (hMN : M ≤ N) (hH1 : 1 ≤ H) (hHN : H ≤ N)
    (hHcond : (H:ℝ)^2 * t / (N:ℝ)^3 ≤ 1/4) :
    ∑ h ∈ Finset.Icc (1:ℕ) (H-1), ‖corr N (zSeq N M t u) (h:ℤ)‖
      ≤ Real.sqrt 2 * (N:ℝ) * Real.sqrt (H:ℝ)
        + Real.sqrt 80000 * (N:ℝ)^2 * (1 + Real.log (N:ℝ)) / Real.sqrt t := by
  have hNpos : 0 < (N:ℝ) := by linarith
  have htpos : 0 < t := by linarith
  have hH0 : (0:ℝ) < (H:ℝ) := by exact_mod_cast hH1
  set Lg : ℝ := 1 + Real.log (N:ℝ) with hLgdef
  have hLg : 0 ≤ Lg := by
    rw [hLgdef]
    have : 0 ≤ Real.log (N:ℝ) := le_of_lt (Real.log_pos (by linarith : (1:ℝ) < N))
    linarith
  -- sum of squares
  have hsqsum : ∑ h ∈ Finset.Icc (1:ℕ) (H-1), ‖corr N (zSeq N M t u) (h:ℤ)‖ ^ 2
      ≤ 2 * (N:ℝ)^2 + 80000 * (N:ℝ)^4 * Lg ^ 2 / (t * (H:ℝ)) := by
    have hper : ∀ h ∈ Finset.Icc (1:ℕ) (H-1),
        ‖corr N (zSeq N M t u) (h:ℤ)‖ ^ 2
          ≤ 2 * (N:ℝ)^2 / (H:ℝ) + 80000 * (N:ℝ)^4 * Lg / (t * (H:ℝ) * (h:ℝ)) := by
      intro h hh
      have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
      have hhH : h ≤ H - 1 := (Finset.mem_Icc.mp hh).2
      have := corr_sq_bound N M t u h H hN2 htN hu0 hu1 hMN hH1 hHN hh1 hhH hHcond
      simpa [Lg, hLgdef] using this
    calc ∑ h ∈ Finset.Icc (1:ℕ) (H-1), ‖corr N (zSeq N M t u) (h:ℤ)‖ ^ 2
        ≤ ∑ h ∈ Finset.Icc (1:ℕ) (H-1),
            (2 * (N:ℝ)^2 / (H:ℝ) + 80000 * (N:ℝ)^4 * Lg / (t * (H:ℝ) * (h:ℝ))) :=
          Finset.sum_le_sum hper
      _ = ∑ h ∈ Finset.Icc (1:ℕ) (H-1), 2 * (N:ℝ)^2 / (H:ℝ)
            + ∑ h ∈ Finset.Icc (1:ℕ) (H-1), 80000 * (N:ℝ)^4 * Lg / (t * (H:ℝ) * (h:ℝ)) := by
          rw [Finset.sum_add_distrib]
      _ = ((Finset.Icc (1:ℕ) (H-1)).card : ℝ) * (2 * (N:ℝ)^2 / (H:ℝ))
            + (80000 * (N:ℝ)^4 * Lg / (t * (H:ℝ))) *
                ∑ h ∈ Finset.Icc (1:ℕ) (H-1), (1 / (h:ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          congr 1
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro h hh
          have hhpos : 0 < (h:ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hh).1
          field_simp [ne_of_gt hhpos, ne_of_gt htpos, ne_of_gt hH0]
      _ = ((Finset.Icc (1:ℕ) (H-1)).card : ℝ) * (2 * (N:ℝ)^2 / (H:ℝ))
            + (80000 * (N:ℝ)^4 * Lg / (t * (H:ℝ))) * (harmonic (H-1) : ℝ) := by
          rw [sum_Icc_one_div_eq_harmonic]
      _ ≤ (H:ℝ) * (2 * (N:ℝ)^2 / (H:ℝ))
            + (80000 * (N:ℝ)^4 * Lg / (t * (H:ℝ))) * Lg := by
          have hcard : ((Finset.Icc (1:ℕ) (H-1)).card : ℝ) ≤ (H:ℝ) := by
            rw [Nat.card_Icc]
            have : H - 1 + 1 - 1 = H - 1 := by omega
            rw [this]
            have : ((H - 1 : ℕ) : ℝ) ≤ (H:ℝ) := by exact_mod_cast (by omega : H - 1 ≤ H)
            exact this
          have h1 : ((Finset.Icc (1:ℕ) (H-1)).card : ℝ) * (2 * (N:ℝ)^2 / (H:ℝ))
              ≤ (H:ℝ) * (2 * (N:ℝ)^2 / (H:ℝ)) := by
            apply mul_le_mul_of_nonneg_right hcard (by positivity)
          have h2 : (harmonic (H-1) : ℝ) ≤ Lg := by
            have := harmonic_le_one_add_log_N H N hH1 hHN (by exact_mod_cast hN2)
            simpa [Lg, hLgdef] using this
          have hfac : 0 ≤ 80000 * (N:ℝ)^4 * Lg / (t * (H:ℝ)) := by positivity
          have h3 : (80000 * (N:ℝ)^4 * Lg / (t * (H:ℝ))) * (harmonic (H-1) : ℝ)
              ≤ (80000 * (N:ℝ)^4 * Lg / (t * (H:ℝ))) * Lg :=
            mul_le_mul_of_nonneg_left h2 hfac
          linarith
      _ = 2 * (N:ℝ)^2 + 80000 * (N:ℝ)^4 * Lg ^ 2 / (t * (H:ℝ)) := by
          field_simp [ne_of_gt hH0, ne_of_gt htpos]
          ring
  -- Cauchy-Schwarz over h
  have hsum_nn : 0 ≤ ∑ h ∈ Finset.Icc (1:ℕ) (H-1), ‖corr N (zSeq N M t u) (h:ℤ)‖ :=
    Finset.sum_nonneg (fun h _ => norm_nonneg _)
  have hcs : (∑ h ∈ Finset.Icc (1:ℕ) (H-1), ‖corr N (zSeq N M t u) (h:ℤ)‖) ^ 2
      ≤ 2 * (H:ℝ) * (N:ℝ)^2 + 80000 * (N:ℝ)^4 * Lg ^ 2 / t := by
    have hsq := sq_sum_le_card_mul_sum_sq (s := Finset.Icc (1:ℕ) (H-1))
      (f := fun h => ‖corr N (zSeq N M t u) (h:ℤ)‖)
    have hcard : ((Finset.Icc (1:ℕ) (H-1)).card : ℝ) ≤ (H:ℝ) := by
      rw [Nat.card_Icc]
      have hEq : H - 1 + 1 - 1 = H - 1 := by omega
      rw [hEq]
      have hle : H - 1 ≤ H := by omega
      exact_mod_cast hle
    have hsquares_nn : 0 ≤ ∑ h ∈ Finset.Icc (1:ℕ) (H-1),
        ‖corr N (zSeq N M t u) (h:ℤ)‖ ^ 2 :=
      Finset.sum_nonneg (fun h _ => sq_nonneg _)
    have h1 : ((Finset.Icc (1:ℕ) (H-1)).card : ℝ) *
          (∑ h ∈ Finset.Icc (1:ℕ) (H-1), ‖corr N (zSeq N M t u) (h:ℤ)‖ ^ 2)
        ≤ (H:ℝ) * (2 * (N:ℝ)^2 + 80000 * (N:ℝ)^4 * Lg ^ 2 / (t * (H:ℝ))) := by
      apply mul_le_mul hcard hsqsum hsquares_nn (by positivity)
    have h2 : (H:ℝ) * (2 * (N:ℝ)^2 + 80000 * (N:ℝ)^4 * Lg ^ 2 / (t * (H:ℝ)))
        = 2 * (H:ℝ) * (N:ℝ)^2 + 80000 * (N:ℝ)^4 * Lg ^ 2 / t := by
      field_simp [ne_of_gt hH0, ne_of_gt htpos]
      ring
    calc (∑ h ∈ Finset.Icc (1:ℕ) (H-1), ‖corr N (zSeq N M t u) (h:ℤ)‖) ^ 2
        ≤ ((Finset.Icc (1:ℕ) (H-1)).card : ℝ) *
            (∑ h ∈ Finset.Icc (1:ℕ) (H-1), ‖corr N (zSeq N M t u) (h:ℤ)‖ ^ 2) := hsq
      _ ≤ (H:ℝ) * (2 * (N:ℝ)^2 + 80000 * (N:ℝ)^4 * Lg ^ 2 / (t * (H:ℝ))) := h1
      _ = 2 * (H:ℝ) * (N:ℝ)^2 + 80000 * (N:ℝ)^4 * Lg ^ 2 / t := h2
  have hle_sqrt : ∑ h ∈ Finset.Icc (1:ℕ) (H-1), ‖corr N (zSeq N M t u) (h:ℤ)‖
      ≤ Real.sqrt (2 * (H:ℝ) * (N:ℝ)^2 + 80000 * (N:ℝ)^4 * Lg ^ 2 / t) := by
    rw [Real.le_sqrt hsum_nn (by positivity)]
    exact hcs
  have hsqrt_add : Real.sqrt (2 * (H:ℝ) * (N:ℝ)^2 + 80000 * (N:ℝ)^4 * Lg ^ 2 / t)
      ≤ Real.sqrt (2 * (H:ℝ) * (N:ℝ)^2)
        + Real.sqrt (80000 * (N:ℝ)^4 * Lg ^ 2 / t) := by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · have hA : Real.sqrt (2 * (H:ℝ) * (N:ℝ)^2) ^ 2 = 2 * (H:ℝ) * (N:ℝ)^2 :=
        Real.sq_sqrt (by positivity)
      have hB : Real.sqrt (80000 * (N:ℝ)^4 * Lg ^ 2 / t) ^ 2
          = 80000 * (N:ℝ)^4 * Lg ^ 2 / t := Real.sq_sqrt (by positivity)
      have hsa := Real.sqrt_nonneg (2 * (H:ℝ) * (N:ℝ)^2)
      have hsb := Real.sqrt_nonneg (80000 * (N:ℝ)^4 * Lg ^ 2 / t)
      nlinarith
  have hsqrt1 : Real.sqrt (2 * (H:ℝ) * (N:ℝ)^2)
      = Real.sqrt 2 * (N:ℝ) * Real.sqrt (H:ℝ) := by
    calc Real.sqrt (2 * (H:ℝ) * (N:ℝ)^2)
        = Real.sqrt ((N:ℝ)^2 * (2 * (H:ℝ))) := by ring_nf
      _ = Real.sqrt ((N:ℝ)^2) * Real.sqrt (2 * (H:ℝ)) := by
            rw [Real.sqrt_mul (by positivity)]
      _ = (N:ℝ) * Real.sqrt (2 * (H:ℝ)) := by rw [Real.sqrt_sq (le_of_lt hNpos)]
      _ = (N:ℝ) * (Real.sqrt 2 * Real.sqrt (H:ℝ)) := by
            congr 1
            rw [show 2 * (H:ℝ) = (2:ℝ) * (H:ℝ) by ring, Real.sqrt_mul (by norm_num)]
      _ = Real.sqrt 2 * (N:ℝ) * Real.sqrt (H:ℝ) := by ring
  have hsqrt2 : Real.sqrt (80000 * (N:ℝ)^4 * Lg ^ 2 / t)
      = Real.sqrt 80000 * (N:ℝ)^2 * Lg / Real.sqrt t := by
    rw [show 80000 * (N:ℝ)^4 * Lg ^ 2 / t = (80000 * (N:ℝ)^4 * Lg ^ 2) / t by ring]
    rw [Real.sqrt_div (by positivity)]
    congr 1
    rw [show 80000 * (N:ℝ)^4 * Lg ^ 2 = 80000 * ((N:ℝ)^2 * Lg)^2 by ring]
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 80000)]
    rw [Real.sqrt_sq (by positivity : (0:ℝ) ≤ (N:ℝ)^2 * Lg)]
    ring
  calc ∑ h ∈ Finset.Icc (1:ℕ) (H-1), ‖corr N (zSeq N M t u) (h:ℤ)‖
      ≤ Real.sqrt (2 * (H:ℝ) * (N:ℝ)^2 + 80000 * (N:ℝ)^4 * Lg ^ 2 / t) := hle_sqrt
    _ ≤ Real.sqrt (2 * (H:ℝ) * (N:ℝ)^2) + Real.sqrt (80000 * (N:ℝ)^4 * Lg ^ 2 / t) := hsqrt_add
    _ = Real.sqrt 2 * (N:ℝ) * Real.sqrt (H:ℝ)
          + Real.sqrt 80000 * (N:ℝ)^2 * Lg / Real.sqrt t := by rw [hsqrt1, hsqrt2]
    _ = Real.sqrt 2 * (N:ℝ) * Real.sqrt (H:ℝ)
          + Real.sqrt 80000 * (N:ℝ)^2 * (1 + Real.log (N:ℝ)) / Real.sqrt t := by
          simp [Lg, hLgdef]


private lemma sqrt_sqrt_cube_eq (N : ℝ) (hN : 0 ≤ N) :
    Real.sqrt (Real.sqrt (N^3)) = N ^ ((3:ℝ)/4) := by
  have h3 : N^3 = N ^ (3:ℝ) := (Real.rpow_natCast N 3).symm
  calc Real.sqrt (Real.sqrt (N^3))
      = (Real.sqrt (N^3)) ^ ((1:ℝ)/2) := by rw [Real.sqrt_eq_rpow]
    _ = ((N^3) ^ ((1:ℝ)/2)) ^ ((1:ℝ)/2) := by rw [Real.sqrt_eq_rpow]
    _ = ((N ^ (3:ℝ)) ^ ((1:ℝ)/2)) ^ ((1:ℝ)/2) := by rw [h3]
    _ = (N ^ ((3:ℝ) * ((1:ℝ)/2))) ^ ((1:ℝ)/2) := by rw [← Real.rpow_mul hN]
    _ = N ^ (((3:ℝ) * ((1:ℝ)/2)) * ((1:ℝ)/2)) := by rw [← Real.rpow_mul hN]
    _ = N ^ ((3:ℝ)/4) := by norm_num

private theorem vk_exp_sum_small_lambda_test :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (N : ℕ), 2 ≤ N → ∀ t : ℝ, (N : ℝ) ≤ t →
        Real.log t / Real.log N ≤ (13 : ℝ) / 5 →
        ∀ (R : ℕ), N < R → R ≤ 2 * N → ∀ u : ℝ, 0 < u → u ≤ 1 →
          ‖∑ n ∈ Finset.Ioc N R, ((n : ℂ) + (u : ℂ)) ^ (-(t : ℂ) * Complex.I)‖
            ≤ 2097152 * (N : ℝ) ^ (1 - (1/100 : ℝ)) := by
  refine ⟨2097152, 1 / 100, by norm_num, by norm_num, ?_⟩
  intro N hN t htN hlam R hNR hR2N u hu0 hu1
  by_cases hNbig : 1048576 ≤ N
  · -- main branch: N large
    have hN2nat : 2 ≤ N := by omega
    have hN2 : 2 ≤ (N:ℝ) := by exact_mod_cast hN2nat
    have hNpos : 0 < (N:ℝ) := by linarith
    have htpos : 0 < t := by linarith
    have hN1 : (1:ℝ) ≤ (N:ℝ) := by linarith
    have hlogNpos : 0 < Real.log (N:ℝ) := Real.log_pos (by linarith : (1:ℝ) < N)
    have ht_bound : t ≤ (N:ℝ) ^ ((13:ℝ)/5) := by
      have hlog_le : Real.log t ≤ ((13:ℝ)/5) * Real.log (N:ℝ) := by
        have h := hlam
        rw [div_le_iff₀ hlogNpos] at h
        linarith
      have hexp := Real.exp_le_exp.mpr hlog_le
      rw [Real.exp_log htpos] at hexp
      rw [Real.rpow_def_of_pos hNpos]
      rw [mul_comm (Real.log (N:ℝ))]
      exact hexp
    let X : ℝ := min (Real.sqrt (Real.sqrt ((N:ℝ)^3))) (Real.sqrt ((N:ℝ)^3 / t))
    let H : ℕ := Nat.floor (X / 2)
    have hprops := H_props N t hNbig htN ht_bound
    obtain ⟨hX4, hH1, hHN, hHle, hHge, hHcond⟩ := hprops
    have hXpos : 0 < X := by linarith
    have hH0 : 0 < (H:ℝ) := by
      have hHposnat : 0 < H := lt_of_lt_of_le (by norm_num : 0 < 1) hH1
      exact_mod_cast hHposnat
    let M : ℕ := R - N
    have hMdef : R = N + M := by omega
    have hM1 : 1 ≤ M := by omega
    have hMN : M ≤ N := by omega
    let F : ℕ → ℂ := fun n => ((n:ℂ) + (u:ℂ)) ^ (-(t:ℂ) * Complex.I)
    have hS_reindex : ∑ n ∈ Finset.Ioc N R, F n
        = ∑ m ∈ Finset.Icc 1 M, phaseExp (flog t u ((N:ℝ)+(m:ℝ))) := by
      have h1 : ∑ n ∈ Finset.Ioc N R, F n
          = ∑ m ∈ Finset.Icc 1 M, F (N + m) := by
        refine Finset.sum_bij (fun (n:ℕ) (_:n∈Finset.Ioc N R) => n - N) ?_ ?_ ?_ ?_
        · intro n hn
          simp only [Finset.mem_Ioc] at hn
          simp only [Finset.mem_Icc]
          omega
        · intro a ha b hb hab
          simp only [Finset.mem_Ioc] at ha hb
          have hab' : a - N = b - N := hab
          omega
        · intro m hm
          simp only [Finset.mem_Icc] at hm
          refine ⟨N + m, ?_, ?_⟩
          · simp only [Finset.mem_Ioc]
            omega
          · show N + m - N = m
            omega
        · intro n hn
          simp only [Finset.mem_Ioc] at hn
          have hh : N + (n - N) = n := by omega
          rw [hh]
      rw [h1]
      apply Finset.sum_congr rfl
      intro m hm
      have hm1 := (Finset.mem_Icc.mp hm).1
      have hpos : 0 < N + m := by omega
      change (((N + m : ℕ) : ℂ) + (u:ℂ)) ^ (-(t:ℂ) * Complex.I)
        = phaseExp (flog t u ((N:ℝ)+(m:ℝ)))
      rw [cpow_eq_phaseExp hpos hu0]
      congr 1
      push_cast
      ring
    have hS_z : ∑ n ∈ Finset.Ioc N R, F n
        = ∑ m ∈ Finset.Icc (1:ℤ) (N:ℤ), zSeq N M t u m := by
      rw [hS_reindex]
      have h1 : ∑ m ∈ Finset.Icc 1 M, phaseExp (flog t u ((N:ℝ)+(m:ℝ)))
          = ∑ m ∈ Finset.Icc 1 M, zSeq N M t u (m:ℤ) := by
        apply Finset.sum_congr rfl
        intro m hm
        have hm1 := (Finset.mem_Icc.mp hm).1
        have hm2 := (Finset.mem_Icc.mp hm).2
        have hzm := zSeq_eq_of_mem (N:=N) (M:=M) (t:=t) (u:=u) (m:=(m:ℤ))
          (by omega : (1:ℤ) ≤ (m:ℤ)) (by exact_mod_cast hm2 : (m:ℤ) ≤ (M:ℤ))
        rw [hzm]
        congr 1
      rw [h1]
      rw [sum_Icc_nat_int (fun m => zSeq N M t u m) M]
      apply Finset.sum_subset
      · intro m hm
        simp only [Finset.mem_Icc] at hm ⊢
        omega
      · intro m hm hnot
        have hgt : (M:ℤ) < m := by
          simp only [Finset.mem_Icc] at hm hnot
          by_contra hc
          push_neg at hc
          exact hnot ⟨by omega, by omega⟩
        exact zSeq_eq_zero_of_gt hgt
    have hW1 := weyl_differencing N H hH1 hHN (zSeq N M t u)
      (fun m => zSeq_norm N M t u m) (fun m hm => zSeq_zero N M t u hMN hm)
    have hW1' : ‖∑ n ∈ Finset.Ioc N R, F n‖ ^ 2
        ≤ (2 * (N:ℝ) / (H:ℝ)) *
          ((N:ℝ) + ∑ h ∈ Finset.Icc (1:ℕ) (H-1), 2 * ‖corr N (zSeq N M t u) (h:ℤ)‖) := by
      rw [hS_z]
      exact hW1
    have hsumcorr := sum_corr_bound N M t u H hN2 htN hu0 hu1 hMN hH1 hHN hHcond
    set Lg : ℝ := 1 + Real.log (N:ℝ) with hLgdef
    have hLg : 0 ≤ Lg := by
      rw [hLgdef]
      have : 0 ≤ Real.log (N:ℝ) := le_of_lt hlogNpos
      linarith
    have hLg1 : (1:ℝ) ≤ Lg := by rw [hLgdef]; linarith [hlogNpos]
    have hS_sq1 : ‖∑ n ∈ Finset.Ioc N R, F n‖ ^ 2
        ≤ (2 * (N:ℝ) / (H:ℝ)) *
          ((N:ℝ) + 2 * (Real.sqrt 2 * (N:ℝ) * Real.sqrt (H:ℝ)
            + Real.sqrt 80000 * (N:ℝ)^2 * Lg / Real.sqrt t)) := by
      refine le_trans hW1' ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h2 : ∑ h ∈ Finset.Icc (1:ℕ) (H-1), 2 * ‖corr N (zSeq N M t u) (h:ℤ)‖
          = 2 * ∑ h ∈ Finset.Icc (1:ℕ) (H-1), ‖corr N (zSeq N M t u) (h:ℤ)‖ := by
        rw [Finset.mul_sum]
      rw [h2]
      have hsumcorr' : ∑ h ∈ Finset.Icc (1:ℕ) (H-1), ‖corr N (zSeq N M t u) (h:ℤ)‖
          ≤ Real.sqrt 2 * (N:ℝ) * Real.sqrt (H:ℝ)
            + Real.sqrt 80000 * (N:ℝ)^2 * Lg / Real.sqrt t := by
        simpa [Lg, hLgdef] using hsumcorr
      linarith
    have hsqrtH_pos : 0 < Real.sqrt (H:ℝ) := Real.sqrt_pos.mpr hH0
    have hsqrtH_sq : Real.sqrt (H:ℝ) ^ 2 = (H:ℝ) := Real.sq_sqrt (le_of_lt hH0)
    have hsqrtdiv : Real.sqrt (H:ℝ) / (H:ℝ) = 1 / Real.sqrt (H:ℝ) := by
      field_simp [ne_of_gt hH0, ne_of_gt hsqrtH_pos]
    have hS_sq2 : ‖∑ n ∈ Finset.Ioc N R, F n‖ ^ 2
        ≤ 2 * (N:ℝ)^2 / (H:ℝ)
          + 4 * Real.sqrt 2 * (N:ℝ)^2 / Real.sqrt (H:ℝ)
          + 4 * Real.sqrt 80000 * (N:ℝ)^3 * Lg / (Real.sqrt t * (H:ℝ)) := by
      refine le_trans hS_sq1 (le_of_eq ?_)
      calc (2 * (N:ℝ) / (H:ℝ)) *
            ((N:ℝ) + 2 * (Real.sqrt 2 * (N:ℝ) * Real.sqrt (H:ℝ)
              + Real.sqrt 80000 * (N:ℝ)^2 * Lg / Real.sqrt t))
          = 2 * (N:ℝ)^2 / (H:ℝ)
            + 4 * Real.sqrt 2 * (N:ℝ)^2 * (Real.sqrt (H:ℝ) / (H:ℝ))
            + 4 * Real.sqrt 80000 * (N:ℝ)^3 * Lg / (Real.sqrt t * (H:ℝ)) := by
              field_simp [ne_of_gt hH0, ne_of_gt htpos]
              ring
        _ = 2 * (N:ℝ)^2 / (H:ℝ)
            + 4 * Real.sqrt 2 * (N:ℝ)^2 / Real.sqrt (H:ℝ)
            + 4 * Real.sqrt 80000 * (N:ℝ)^3 * Lg / (Real.sqrt t * (H:ℝ)) := by
              rw [hsqrtdiv]
              ring
    -- lower bound X >= N^{1/5}
    have hX_low : (N:ℝ) ^ ((1:ℝ)/5) ≤ X := by
      by_cases hcase : Real.sqrt (Real.sqrt ((N:ℝ)^3)) ≤ Real.sqrt ((N:ℝ)^3 / t)
      · have hXeq : X = Real.sqrt (Real.sqrt ((N:ℝ)^3)) := by
          show X = Real.sqrt (Real.sqrt ((N:ℝ)^3))
          rw [show X = min (Real.sqrt (Real.sqrt ((N:ℝ)^3))) (Real.sqrt ((N:ℝ)^3 / t)) from rfl,
            min_eq_left hcase]
        rw [hXeq, sqrt_sqrt_cube_eq (N:ℝ) (le_of_lt hNpos)]
        exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      · have hXeq : X = Real.sqrt ((N:ℝ)^3 / t) := by
          show X = Real.sqrt ((N:ℝ)^3 / t)
          rw [show X = min (Real.sqrt (Real.sqrt ((N:ℝ)^3))) (Real.sqrt ((N:ℝ)^3 / t)) from rfl,
            min_eq_right (le_of_lt (lt_of_not_ge hcase))]
        rw [hXeq]
        have hN3t : (N:ℝ)^((2:ℝ)/5) ≤ (N:ℝ)^3 / t := by
          rw [le_div_iff₀ htpos]
          have hp2 : 0 < (N:ℝ)^((2:ℝ)/5) := Real.rpow_pos_of_pos hNpos _
          have h1 : (N:ℝ)^((2:ℝ)/5) * t ≤ (N:ℝ)^((2:ℝ)/5) * (N:ℝ)^((13:ℝ)/5) :=
            mul_le_mul_of_nonneg_left ht_bound (le_of_lt hp2)
          have hpow : (N:ℝ)^((2:ℝ)/5) * (N:ℝ)^((13:ℝ)/5) = (N:ℝ)^3 := by
            rw [← Real.rpow_add hNpos]
            have hsum : ((2:ℝ)/5 + (13:ℝ)/5) = ((3:ℕ):ℝ) := by norm_num
            rw [hsum, Real.rpow_natCast]
          linarith
        have hsqrt := Real.sqrt_le_sqrt hN3t
        have hsqrtN : Real.sqrt ((N:ℝ)^((2:ℝ)/5)) = (N:ℝ)^((1:ℝ)/5) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hNpos)]
          norm_num
        rwa [hsqrtN] at hsqrt
    -- lower bound X * sqrt t >= N^{11/10}
    have hX_prod : (N:ℝ)^((11:ℝ)/10) ≤ X * Real.sqrt t := by
      by_cases hcase : Real.sqrt (Real.sqrt ((N:ℝ)^3)) ≤ Real.sqrt ((N:ℝ)^3 / t)
      · have hXeq : X = Real.sqrt (Real.sqrt ((N:ℝ)^3)) := by
          show X = Real.sqrt (Real.sqrt ((N:ℝ)^3))
          rw [show X = min (Real.sqrt (Real.sqrt ((N:ℝ)^3))) (Real.sqrt ((N:ℝ)^3 / t)) from rfl,
            min_eq_left hcase]
        rw [hXeq, sqrt_sqrt_cube_eq (N:ℝ) (le_of_lt hNpos)]
        have hsqrtN_eq : Real.sqrt (N:ℝ) = (N:ℝ)^((1:ℝ)/2) := by
          rw [Real.sqrt_eq_rpow]
        have hsqrt_ge : Real.sqrt (N:ℝ) ≤ Real.sqrt t := Real.sqrt_le_sqrt htN
        have hprod_ge : (N:ℝ)^((3:ℝ)/4) * (N:ℝ)^((1:ℝ)/2) ≤ (N:ℝ)^((3:ℝ)/4) * Real.sqrt t :=
          mul_le_mul_of_nonneg_left (by rwa [hsqrtN_eq] at hsqrt_ge) (Real.rpow_nonneg (le_of_lt hNpos) _)
        have hpow : (N:ℝ)^((3:ℝ)/4) * (N:ℝ)^((1:ℝ)/2) = (N:ℝ)^((5:ℝ)/4) := by
          rw [← Real.rpow_add hNpos]; norm_num
        have hle : (N:ℝ)^((11:ℝ)/10) ≤ (N:ℝ)^((5:ℝ)/4) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
        linarith
      · have hXeq : X = Real.sqrt ((N:ℝ)^3 / t) := by
          show X = Real.sqrt ((N:ℝ)^3 / t)
          rw [show X = min (Real.sqrt (Real.sqrt ((N:ℝ)^3))) (Real.sqrt ((N:ℝ)^3 / t)) from rfl,
            min_eq_right (le_of_lt (lt_of_not_ge hcase))]
        have hsq : (X * Real.sqrt t)^2 = (N:ℝ)^3 := by
          rw [mul_pow, Real.sq_sqrt (le_of_lt htpos), hXeq,
            Real.sq_sqrt (by positivity : (0:ℝ) ≤ (N:ℝ)^3 / t)]
          field_simp [ne_of_gt htpos]
        have hsq2 : ((N:ℝ)^((11:ℝ)/10))^2 ≤ (X * Real.sqrt t)^2 := by
          rw [hsq]
          have hpow2 : ((N:ℝ)^((11:ℝ)/10))^2 = (N:ℝ)^((11:ℝ)/5) := by
            rw [sq, ← Real.rpow_add hNpos]; norm_num
          rw [hpow2, show (N:ℝ)^3 = (N:ℝ)^(3:ℝ) from (Real.rpow_natCast (N:ℝ) 3).symm]
          exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
        have hnonneg : (0:ℝ) ≤ X * Real.sqrt t := by positivity
        have habs := abs_le_of_sq_le_sq hsq2 hnonneg
        have hleft_nn : 0 ≤ (N:ℝ)^((11:ℝ)/10) := Real.rpow_nonneg (le_of_lt hNpos) _
        simpa [abs_of_nonneg hleft_nn] using habs
    -- remainder bounds
    have hT1rem : (N:ℝ)^2 / X ≤ (N:ℝ)^((19:ℝ)/10) := by
      have hxlow_pos : 0 < (N:ℝ)^((1:ℝ)/5) := Real.rpow_pos_of_pos hNpos _
      have h1 : (N:ℝ)^2 / X ≤ (N:ℝ)^2 / (N:ℝ)^((1:ℝ)/5) :=
        div_le_div_of_nonneg_left (by positivity) hxlow_pos hX_low
      have heq : (N:ℝ)^2 / (N:ℝ)^((1:ℝ)/5) = (N:ℝ)^((9:ℝ)/5) := by
        rw [show (N:ℝ)^2 = (N:ℝ)^(2:ℝ) from (Real.rpow_natCast (N:ℝ) 2).symm,
          ← Real.rpow_sub hNpos]
        norm_num
      have hle : (N:ℝ)^((9:ℝ)/5) ≤ (N:ℝ)^((19:ℝ)/10) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      linarith
    have hT2rem : (N:ℝ)^2 / Real.sqrt X ≤ (N:ℝ)^((19:ℝ)/10) := by
      have hsqrt_ge : (N:ℝ)^((1:ℝ)/10) ≤ Real.sqrt X := by
        have h := Real.sqrt_le_sqrt hX_low
        have heq : Real.sqrt ((N:ℝ)^((1:ℝ)/5)) = (N:ℝ)^((1:ℝ)/10) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hNpos)]
          norm_num
        rwa [heq] at h
      have hsqrtX_pos : 0 < Real.sqrt X := Real.sqrt_pos.mpr hXpos
      have h1 : (N:ℝ)^2 / Real.sqrt X ≤ (N:ℝ)^2 / (N:ℝ)^((1:ℝ)/10) :=
        div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hNpos _) hsqrt_ge
      have heq : (N:ℝ)^2 / (N:ℝ)^((1:ℝ)/10) = (N:ℝ)^((19:ℝ)/10) := by
        rw [show (N:ℝ)^2 = (N:ℝ)^(2:ℝ) from (Real.rpow_natCast (N:ℝ) 2).symm,
          ← Real.rpow_sub hNpos]
        norm_num
      linarith
    have hT3rem : (N:ℝ)^3 / (Real.sqrt t * X) ≤ (N:ℝ)^((19:ℝ)/10) := by
      have hsqrtpos : 0 < Real.sqrt t := Real.sqrt_pos.mpr htpos
      have hdenpos : 0 < Real.sqrt t * X := mul_pos hsqrtpos hXpos
      have hprod : (N:ℝ)^((11:ℝ)/10) ≤ Real.sqrt t * X := by
        rw [mul_comm]; exact hX_prod
      have h1 : (N:ℝ)^3 / (Real.sqrt t * X) ≤ (N:ℝ)^3 / (N:ℝ)^((11:ℝ)/10) :=
        div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hNpos _) hprod
      have heq : (N:ℝ)^3 / (N:ℝ)^((11:ℝ)/10) = (N:ℝ)^((19:ℝ)/10) := by
        rw [show (N:ℝ)^3 = (N:ℝ)^(3:ℝ) from (Real.rpow_natCast (N:ℝ) 3).symm,
          ← Real.rpow_sub hNpos]
        norm_num
      linarith
    have hHinv : (1:ℝ) / (H:ℝ) ≤ 4 / X := by
      rw [div_le_div_iff₀ hH0 hXpos]
      nlinarith [hHge]
    have hsqrtH_ge : Real.sqrt X / 2 ≤ Real.sqrt (H:ℝ) := by
      have hXle4H : X ≤ 4 * (H:ℝ) := by linarith [hHge]
      have h := Real.sqrt_le_sqrt hXle4H
      have h4 : Real.sqrt (4 * (H:ℝ)) = 2 * Real.sqrt (H:ℝ) := by
        rw [show (4:ℝ) * (H:ℝ) = (2:ℝ)^2 * (H:ℝ) by norm_num,
          Real.sqrt_mul (by positivity : (0:ℝ) ≤ (2:ℝ)^2),
          Real.sqrt_sq (by norm_num)]
      linarith
    have hsqrtX_pos : 0 < Real.sqrt X := Real.sqrt_pos.mpr hXpos
    have hS_sq3 : ‖∑ n ∈ Finset.Ioc N R, F n‖ ^ 2
        ≤ 8 * (N:ℝ)^2 / X
          + 8 * Real.sqrt 2 * (N:ℝ)^2 / Real.sqrt X
          + 16 * Real.sqrt 80000 * (N:ℝ)^3 * Lg / (Real.sqrt t * X) := by
      refine le_trans hS_sq2 ?_
      have hterm1 : 2 * (N:ℝ)^2 / (H:ℝ) ≤ 8 * (N:ℝ)^2 / X := by
        have := mul_le_mul_of_nonneg_left hHinv (by positivity : (0:ℝ) ≤ 2 * (N:ℝ)^2)
        have heq : 2 * (N:ℝ)^2 / (H:ℝ) = (2 * (N:ℝ)^2) * (1 / (H:ℝ)) := by ring
        have heq2 : 8 * (N:ℝ)^2 / X = (2 * (N:ℝ)^2) * (4 / X) := by ring
        linarith
      have hterm2 : 4 * Real.sqrt 2 * (N:ℝ)^2 / Real.sqrt (H:ℝ)
          ≤ 8 * Real.sqrt 2 * (N:ℝ)^2 / Real.sqrt X := by
        have hle : 1 / Real.sqrt (H:ℝ) ≤ 2 / Real.sqrt X := by
          rw [div_le_div_iff₀ hsqrtH_pos hsqrtX_pos]
          nlinarith [hsqrtH_ge]
        have := mul_le_mul_of_nonneg_left hle (by positivity : (0:ℝ) ≤ 4 * Real.sqrt 2 * (N:ℝ)^2)
        have heq : 4 * Real.sqrt 2 * (N:ℝ)^2 / Real.sqrt (H:ℝ)
            = (4 * Real.sqrt 2 * (N:ℝ)^2) * (1 / Real.sqrt (H:ℝ)) := by ring
        have heq2 : 8 * Real.sqrt 2 * (N:ℝ)^2 / Real.sqrt X
            = (4 * Real.sqrt 2 * (N:ℝ)^2) * (2 / Real.sqrt X) := by ring
        linarith
      have hterm3 : 4 * Real.sqrt 80000 * (N:ℝ)^3 * Lg / (Real.sqrt t * (H:ℝ))
          ≤ 16 * Real.sqrt 80000 * (N:ℝ)^3 * Lg / (Real.sqrt t * X) := by
        have := mul_le_mul_of_nonneg_left hHinv
          (by positivity : (0:ℝ) ≤ 4 * Real.sqrt 80000 * (N:ℝ)^3 * Lg / Real.sqrt t)
        have heq : 4 * Real.sqrt 80000 * (N:ℝ)^3 * Lg / (Real.sqrt t * (H:ℝ))
            = (4 * Real.sqrt 80000 * (N:ℝ)^3 * Lg / Real.sqrt t) * (1 / (H:ℝ)) := by ring
        have heq2 : 16 * Real.sqrt 80000 * (N:ℝ)^3 * Lg / (Real.sqrt t * X)
            = (4 * Real.sqrt 80000 * (N:ℝ)^3 * Lg / Real.sqrt t) * (4 / X) := by ring
        linarith
      linarith
    have hsqrt80000_le : Real.sqrt 80000 ≤ 300 := by
      have h := Real.sqrt_le_sqrt (by norm_num : (80000:ℝ) ≤ 300^2)
      have h2 : Real.sqrt (300^2) = 300 := Real.sqrt_sq (by norm_num)
      rwa [h2] at h
    have hsqrt2_le : Real.sqrt 2 ≤ 2 := by
      have h := Real.sqrt_le_sqrt (by norm_num : (2:ℝ) ≤ 2^2)
      have h2 : Real.sqrt (2^2) = 2 := Real.sqrt_sq (by norm_num)
      rwa [h2] at h
    have hS_sq_bound : ‖∑ n ∈ Finset.Ioc N R, F n‖ ^ 2
        ≤ 5000 * (N:ℝ)^((19:ℝ)/10) * Lg := by
      refine le_trans hS_sq3 ?_
      have hA : 8 * (N:ℝ)^2 / X ≤ 8 * (N:ℝ)^((19:ℝ)/10) := by
        have := mul_le_mul_of_nonneg_left hT1rem (by norm_num : (0:ℝ) ≤ 8)
        have heq : 8 * (N:ℝ)^2 / X = 8 * ((N:ℝ)^2 / X) := by ring
        linarith
      have hB : 8 * Real.sqrt 2 * (N:ℝ)^2 / Real.sqrt X
          ≤ 16 * (N:ℝ)^((19:ℝ)/10) := by
        have h1 := mul_le_mul_of_nonneg_left hT2rem (by positivity : (0:ℝ) ≤ 8 * Real.sqrt 2)
        have heq : 8 * Real.sqrt 2 * (N:ℝ)^2 / Real.sqrt X
            = (8 * Real.sqrt 2) * ((N:ℝ)^2 / Real.sqrt X) := by ring
        have h2 : (8 * Real.sqrt 2) * (N:ℝ)^((19:ℝ)/10) ≤ 16 * (N:ℝ)^((19:ℝ)/10) := by
          have : 8 * Real.sqrt 2 ≤ 16 := by linarith [hsqrt2_le]
          exact mul_le_mul_of_nonneg_right this (by positivity)
        linarith
      have hC : 16 * Real.sqrt 80000 * (N:ℝ)^3 * Lg / (Real.sqrt t * X)
          ≤ 4800 * (N:ℝ)^((19:ℝ)/10) * Lg := by
        have h1 : (N:ℝ)^3 * Lg / (Real.sqrt t * X)
            ≤ (N:ℝ)^((19:ℝ)/10) * Lg := by
          have hm := mul_le_mul_of_nonneg_right hT3rem hLg
          have heq : (N:ℝ)^3 * Lg / (Real.sqrt t * X)
              = ((N:ℝ)^3 / (Real.sqrt t * X)) * Lg := by ring
          rwa [heq]
        have h2 : 16 * Real.sqrt 80000 ≤ 4800 := by linarith [hsqrt80000_le]
        have heq : 16 * Real.sqrt 80000 * (N:ℝ)^3 * Lg / (Real.sqrt t * X)
            = (16 * Real.sqrt 80000) * ((N:ℝ)^3 * Lg / (Real.sqrt t * X)) := by ring
        have hmul := mul_le_mul h2 h1 (by positivity) (by norm_num : (0:ℝ) ≤ 4800)
        have heq2 : 4800 * ((N:ℝ)^((19:ℝ)/10) * Lg)
            = 4800 * (N:ℝ)^((19:ℝ)/10) * Lg := by ring
        rw [heq]
        rw [heq2] at hmul
        exact hmul
      have hP : (0:ℝ) ≤ (N:ℝ)^((19:ℝ)/10) := Real.rpow_nonneg (le_of_lt hNpos) _
      nlinarith [hA, hB, hC, hLg1, hP]
    -- final log and constant comparison
    have hlog_bound : Real.log (N:ℝ) ≤ 100 * (N:ℝ)^((1:ℝ)/100) := by
      have hxpos : 0 < (N:ℝ)^((1:ℝ)/100) := Real.rpow_pos_of_pos hNpos _
      have hlogx : Real.log ((N:ℝ)^((1:ℝ)/100)) = ((1:ℝ)/100) * Real.log (N:ℝ) :=
        Real.log_rpow hNpos _
      have hle := Real.log_le_sub_one_of_pos hxpos
      linarith
    have hLg_bound : Lg ≤ 101 * (N:ℝ)^((1:ℝ)/100) := by
      have hx1 : (1:ℝ) ≤ (N:ℝ)^((1:ℝ)/100) := by
        have h := Real.rpow_le_rpow (x := (1:ℝ)) (y := (N:ℝ)) (z := (1:ℝ)/100)
          (by norm_num) hN1 (by norm_num)
        simpa using h
      rw [hLgdef]; linarith [hlog_bound]
    have hNpow : ((N:ℝ)^(1 - (1/100:ℝ)))^2 = (N:ℝ)^((99:ℝ)/50) := by
      rw [sq, ← Real.rpow_add hNpos]
      have hexp : (1:ℝ) - (1/100:ℝ) + (1 - (1/100:ℝ)) = (99:ℝ)/50 := by norm_num
      rw [hexp]
    have htarget_sq : ‖∑ n ∈ Finset.Ioc N R, F n‖ ^ 2
        ≤ (2097152 * (N:ℝ)^(1 - (1/100:ℝ)))^2 := by
      rw [mul_pow, hNpow]
      have h1 : Lg ≤ 101 * (N:ℝ)^((1:ℝ)/100) := hLg_bound
      have h2 : 5000 * (N:ℝ)^((19:ℝ)/10) * Lg
          ≤ 505000 * (N:ℝ)^((191:ℝ)/100) := by
        have hm := mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ 5000 * (N:ℝ)^((19:ℝ)/10))
        have hpow : (N:ℝ)^((19:ℝ)/10) * (N:ℝ)^((1:ℝ)/100) = (N:ℝ)^((191:ℝ)/100) := by
          rw [← Real.rpow_add hNpos]
          congr 1
          norm_num
        have heq : 5000 * (N:ℝ)^((19:ℝ)/10) * (101 * (N:ℝ)^((1:ℝ)/100))
            = 505000 * ((N:ℝ)^((19:ℝ)/10) * (N:ℝ)^((1:ℝ)/100)) := by ring
        rw [heq, hpow] at hm
        linarith
      have hpowle : (N:ℝ)^((191:ℝ)/100) ≤ (N:ℝ)^((99:ℝ)/50) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      have hconst : (505000:ℝ) ≤ (2097152:ℝ)^2 := by norm_num
      have hPpos : (0:ℝ) ≤ (N:ℝ)^((191:ℝ)/100) := Real.rpow_nonneg (le_of_lt hNpos) _
      have h3 : 505000 * (N:ℝ)^((191:ℝ)/100)
          ≤ (2097152:ℝ)^2 * (N:ℝ)^((99:ℝ)/50) := by
        have hmul := mul_le_mul hconst hpowle hPpos (by positivity : (0:ℝ) ≤ (2097152:ℝ)^2)
        linarith
      have h4 := hS_sq_bound
      linarith
    have habs := abs_le_of_sq_le_sq htarget_sq
      (by positivity : (0:ℝ) ≤ 2097152 * (N:ℝ)^(1 - (1/100:ℝ)))
    have hnorm_nonneg : 0 ≤ ‖∑ n ∈ Finset.Ioc N R, F n‖ := norm_nonneg _
    simpa [abs_of_nonneg hnorm_nonneg, F] using habs
  · -- small N branch
    have hN2nat : 2 ≤ N := by omega
    have hNpos : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hMleN : R - N ≤ N := by omega
    have hterm : ∀ n ∈ Finset.Ioc N R,
        ‖((n:ℂ) + (u:ℂ)) ^ (-(t:ℂ) * Complex.I)‖ = 1 := by
      intro n hn
      have hnpos : 0 < n := by have := (Finset.mem_Ioc.mp hn).1; omega
      exact cpow_it_norm n t u hnpos hu0
    have hSle : ‖∑ n ∈ Finset.Ioc N R, ((n:ℂ) + (u:ℂ)) ^ (-(t:ℂ) * Complex.I)‖
        ≤ (R - N : ℕ) := by
      calc ‖∑ n ∈ Finset.Ioc N R, ((n:ℂ) + (u:ℂ)) ^ (-(t:ℂ) * Complex.I)‖
          ≤ ∑ n ∈ Finset.Ioc N R, ‖((n:ℂ) + (u:ℂ)) ^ (-(t:ℂ) * Complex.I)‖ := norm_sum_le _ _
        _ = ∑ n ∈ Finset.Ioc N R, (1:ℝ) := by apply Finset.sum_congr rfl; exact hterm
        _ = ((Finset.Ioc N R).card : ℝ) := by simp
        _ = (R - N : ℕ) := by rw [Nat.card_Ioc]
    have hrpow1 : (1:ℝ) ≤ (N:ℝ)^(1 - (1/100:ℝ)) := by
      have h1N : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
      have h := Real.rpow_le_rpow (x := (1:ℝ)) (y := (N:ℝ)) (z := 1 - (1/100:ℝ))
        (by norm_num) h1N (by norm_num)
      simpa using h
    have hNcomp : (R - N : ℕ) ≤ 2097152 * (N:ℝ)^(1 - (1/100:ℝ)) := by
      have hle : (R - N : ℕ) ≤ 2097152 := by omega
      have h1 : ((R - N : ℕ) : ℝ) ≤ 2097152 := by exact_mod_cast hle
      have h2 : (2097152:ℝ) ≤ 2097152 * (N:ℝ)^(1 - (1/100:ℝ)) := by
        have := mul_le_mul_of_nonneg_left hrpow1 (by norm_num : (0:ℝ) ≤ 2097152)
        simpa using this
      linarith
    exact le_trans hSle hNcomp

/-- Van der Corput exponential-sum bound in the range `1 ≤ λ ≤ 13/5`, `λ = log t / log N`, with a fixed power saving (Ford, *Vinogradov's integral and bounds for the Riemann zeta function*, Proc. London Math. Soc. (3) 85 (2002), Lemma 6.2; classical van der Corput derivative test) -/
def VKExpSumSmallLambdaStatement : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (N : ℕ), 2 ≤ N → ∀ t : ℝ, (N : ℝ) ≤ t →
      Real.log t / Real.log N ≤ (13 : ℝ) / 5 →
      ∀ (R : ℕ), N < R → R ≤ 2 * N → ∀ u : ℝ, 0 < u → u ≤ 1 →
        ‖∑ n ∈ Finset.Ioc N R, ((n : ℂ) + (u : ℂ)) ^ (-(t : ℂ) * Complex.I)‖
          ≤ C * (N : ℝ) ^ (1 - c)

theorem vk_exp_sum_small_lambda : VKExpSumSmallLambdaStatement := by
  unfold VKExpSumSmallLambdaStatement
  refine ⟨2097152, 1 / 100, by norm_num, by norm_num, ?_⟩
  intro N hN t htN hlam R hNR hR2N u hu0 hu1
  obtain ⟨_, _, _, _, hbound⟩ := vk_exp_sum_small_lambda_test
  exact hbound N hN t htN hlam R hNR hR2N u hu0 hu1

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
