import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound.HalaszProp.Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound.HalaszProp.Lemma22
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound.HalaszProp.ErrorBound
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound.HalaszProp.Truncation

/-!
# Granville–Harper–Soundararajan Proposition 2.1 (`κ = 1`): assembly

For non-integer `x` the truncated identity (2.3) on `Re s = 2` is moved, for each `(α, β)`, to
`Re s = c₀ - α - β/2` by Cauchy's theorem; after `w = s + α + β/2` this is the integral (2.5) on
`Re w = c₀`, whose part `|t| ≤ T` is the triple integral (2.1) (substitute `β = 2β'`) and whose
tail is bounded by Lemma 2.5. Integer `x` follows by a limit from the left, where the truncated
sums `M_{y,x}` do not jump; the case `x = y²` is trivial since then `M_{y,x} = 0`.
-/

noncomputable section
open scoped Classical BigOperators Topology
open Filter MeasureTheory intervalIntegral
open Complex (I)
open ErdosDiscrepancy.Specs.Statements

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound

/-- Common form of the integrands of (2.1), (2.3) and (2.5), with a free base of the power. -/
private def gmK (y x : ℝ) (f : ℕ → ℂ) (base a b : ℝ) (s : ℂ) : ℂ :=
  ghsS y f s * ghsL y f (s + (a : ℂ) + (b : ℂ)) * ghsLambdaSum y x f (s + (a : ℂ)) *
    ghsLambdaSum y x f (s + (a : ℂ) + (b : ℂ)) * (base : ℂ) ^ s / s

private lemma gm_integrand23 (y x : ℝ) (f : ℕ → ℂ) (a b : ℝ) (s : ℂ) :
    ghsIntegrand23Trunc y x f a b s = gmK y x f x a b s := rfl

private lemma gm_integrand25 (y x : ℝ) (f : ℕ → ℂ) (α β : ℝ) (w : ℂ) :
    ghsIntegrand25 y x f α β w = gmK y x f x α β (w - (α : ℂ) - (β : ℂ) / 2) := by
  unfold ghsIntegrand25 gmK
  have e1 : w - (α : ℂ) - (β : ℂ) / 2 + (α : ℂ) + (β : ℂ) = w + (β : ℂ) / 2 := by ring
  have e2 : w - (α : ℂ) - (β : ℂ) / 2 + (α : ℂ) = w - (β : ℂ) / 2 := by ring
  rw [e1, e2]

private lemma gm_integrand21 (y x x' : ℝ) (f : ℕ → ℂ) (α β : ℝ) (w : ℂ)
    (hM : ghsLambdaSum y x' f = ghsLambdaSum y x f) :
    ghsIntegrand y x' f α β w = gmK y x f x' α (2 * β) (w - (α : ℂ) - (β : ℂ)) := by
  unfold ghsIntegrand gmK
  have e1 : w - (α : ℂ) - (β : ℂ) + (α : ℂ) + ((2 * β : ℝ) : ℂ) = w + (β : ℂ) := by
    push_cast; ring
  have e2 : w - (α : ℂ) - (β : ℂ) + (α : ℂ) = w - (β : ℂ) := by ring
  rw [e1, e2, hM]

private lemma gm_norm_natpow (n : ℕ) (hn : 1 ≤ n) (s : ℂ) :
    ‖(n : ℂ) ^ (-s)‖ = (n : ℝ) ^ (-s.re) := by
  have hcast : (n : ℂ) = ((n : ℝ) : ℂ) := by push_cast; ring
  rw [hcast, Complex.norm_eq_abs,
    Complex.abs_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hn) (-s)]
  simp

private lemma gm_factor (f : ℕ → ℂ) (hf1 : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) {p : ℕ}
    (hp : p.Prime) {s : ℂ} (hs : (1 / 30 : ℝ) ≤ s.re) :
    1 - (2 : ℝ) ^ (-(1 / 30) : ℝ) ≤ ‖1 - f p * (p : ℂ) ^ (-s)‖ := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hle : (p : ℝ) ^ (-s.re) ≤ (2 : ℝ) ^ (-(1 / 30) : ℝ) := by
    calc (p : ℝ) ^ (-s.re) ≤ (p : ℝ) ^ (-(1 / 30) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ ≤ (2 : ℝ) ^ (-(1 / 30) : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) h2 (by norm_num)
  have h : ‖f p * (p : ℂ) ^ (-s)‖ ≤ (2 : ℝ) ^ (-(1 / 30) : ℝ) := by
    rw [norm_mul, norm_prime_cpow_neg hp s]
    exact (mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg p) _)
      (hf1 p hp.one_le)).trans hle
  have h3 := norm_sub_norm_le (1 : ℂ) (f p * (p : ℂ) ^ (-s))
  rw [norm_one] at h3
  linarith

private lemma gm_rho_pos : 0 < 1 - (2 : ℝ) ^ (-(1 / 30) : ℝ) :=
  sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))

private lemma gm_S_diff (y : ℝ) (f : ℕ → ℂ) (hf1 : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) {s : ℂ}
    (hs : (1 / 30 : ℝ) ≤ s.re) : DifferentiableAt ℂ (ghsS y f) s := by
  have key : ∀ t : Finset ℕ, (∀ p ∈ t, p.Prime) →
      DifferentiableAt ℂ (fun w : ℂ => ∏ p ∈ t, (1 - f p * (p : ℂ) ^ (-w))⁻¹) s := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.prod_empty]
      exact differentiableAt_const _
    | @insert p t hpt ih =>
      intro h
      simp only [Finset.prod_insert hpt]
      have hp := h p (Finset.mem_insert_self _ _)
      refine DifferentiableAt.mul ?_ (ih fun q hq => h q (Finset.mem_insert_of_mem hq))
      have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
      refine DifferentiableAt.inv ?_ ?_
      · exact (differentiableAt_const _).sub ((differentiableAt_const _).mul
          (differentiableAt_id.neg.const_cpow (Or.inl hp0)))
      · have h1 := gm_factor f hf1 hp hs
        have h2 := gm_rho_pos
        exact norm_pos_iff.mp (by linarith)
  exact key _ fun p hp => (Finset.mem_filter.mp hp).2

private lemma gm_M_diff (y x : ℝ) (f : ℕ → ℂ) (s : ℂ) :
    DifferentiableAt ℂ (ghsLambdaSum y x f) s := by
  unfold ghsLambdaSum
  refine DifferentiableAt.sum fun m hm => ?_
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  exact (differentiableAt_const _).mul (differentiableAt_id.neg.const_cpow (Or.inl hm0))

private lemma gm_diff (y x : ℝ) (f : ℕ → ℂ) (hf : IsCompletelyMultiplicative f)
    (hf1 : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) {base a b : ℝ} (hbase : 0 < base) {s : ℂ}
    (h1 : (1 / 30 : ℝ) ≤ s.re) (h2 : 1 < (s + (a : ℂ) + (b : ℂ)).re) :
    DifferentiableAt ℂ (gmK y x f base a b) s := by
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at h1
    linarith
  have hb0 : (base : ℂ) ≠ 0 := by exact_mod_cast hbase.ne'
  have hA : DifferentiableAt ℂ (fun w : ℂ => w + (a : ℂ)) s :=
    differentiableAt_id.add_const _
  have hAB : DifferentiableAt ℂ (fun w : ℂ => w + (a : ℂ) + (b : ℂ)) s := hA.add_const _
  have hL : DifferentiableAt ℂ (fun w : ℂ => ghsL y f (w + (a : ℂ) + (b : ℂ))) s :=
    DifferentiableAt.comp (g := ghsL y f) (f := fun w : ℂ => w + (a : ℂ) + (b : ℂ)) s
      (ghsL_hasDerivAt hf hf1 h2).differentiableAt hAB
  have hM1 : DifferentiableAt ℂ (fun w : ℂ => ghsLambdaSum y x f (w + (a : ℂ))) s :=
    DifferentiableAt.comp (g := ghsLambdaSum y x f) (f := fun w : ℂ => w + (a : ℂ)) s
      (gm_M_diff y x f _) hA
  have hM2 : DifferentiableAt ℂ (fun w : ℂ => ghsLambdaSum y x f (w + (a : ℂ) + (b : ℂ))) s :=
    DifferentiableAt.comp (g := ghsLambdaSum y x f)
      (f := fun w : ℂ => w + (a : ℂ) + (b : ℂ)) s (gm_M_diff y x f _) hAB
  have hpow : DifferentiableAt ℂ (fun w : ℂ => (base : ℂ) ^ w) s :=
    differentiableAt_id.const_cpow (Or.inl hb0)
  exact ((((gm_S_diff y f hf1 h1).mul hL).mul hM1).mul hM2 |>.mul hpow).div
    differentiableAt_id hs0

private lemma gm_cont (y x : ℝ) (f : ℕ → ℂ) (hf : IsCompletelyMultiplicative f)
    (hf1 : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) {X : Type*} [TopologicalSpace X]
    (base a b : X → ℝ) (s : X → ℂ) (hbase : Continuous base) (ha : Continuous a)
    (hb : Continuous b) (hs : Continuous s) (hb0 : ∀ q, 0 < base q)
    (h1 : ∀ q, (1 / 30 : ℝ) ≤ (s q).re) (h2 : ∀ q, 1 < (s q + (a q : ℂ) + (b q : ℂ)).re) :
    Continuous fun q => gmK y x f (base q) (a q) (b q) (s q) := by
  refine continuous_iff_continuousAt.mpr fun q => ?_
  have hs0 : s q ≠ 0 := by
    intro h
    have := h1 q
    rw [h, Complex.zero_re] at this
    linarith
  have hA : ContinuousAt (fun q => s q + (a q : ℂ)) q :=
    (hs.add (Complex.continuous_ofReal.comp ha)).continuousAt
  have hAB : ContinuousAt (fun q => s q + (a q : ℂ) + (b q : ℂ)) q :=
    ((hs.add (Complex.continuous_ofReal.comp ha)).add
      (Complex.continuous_ofReal.comp hb)).continuousAt
  have hS : ContinuousAt (fun q => ghsS y f (s q)) q :=
    ContinuousAt.comp (g := ghsS y f) (f := s) (x := q)
      (gm_S_diff y f hf1 (h1 q)).continuousAt hs.continuousAt
  have hL : ContinuousAt (fun q => ghsL y f (s q + (a q : ℂ) + (b q : ℂ))) q :=
    ContinuousAt.comp (g := ghsL y f) (f := fun q => s q + (a q : ℂ) + (b q : ℂ)) (x := q)
      (ghsL_hasDerivAt hf hf1 (h2 q)).continuousAt hAB
  have hM1 : ContinuousAt (fun q => ghsLambdaSum y x f (s q + (a q : ℂ))) q :=
    ContinuousAt.comp (g := ghsLambdaSum y x f) (f := fun q => s q + (a q : ℂ)) (x := q)
      (gm_M_diff y x f _).continuousAt hA
  have hM2 : ContinuousAt (fun q => ghsLambdaSum y x f (s q + (a q : ℂ) + (b q : ℂ))) q :=
    ContinuousAt.comp (g := ghsLambdaSum y x f)
      (f := fun q => s q + (a q : ℂ) + (b q : ℂ)) (x := q) (gm_M_diff y x f _).continuousAt hAB
  have hpow : ContinuousAt (fun q => (base q : ℂ) ^ (s q)) q :=
    ContinuousAt.cpow (Complex.continuous_ofReal.comp hbase).continuousAt hs.continuousAt
      (Complex.ofReal_mem_slitPlane.mpr (hb0 q))
  exact (((hS.mul hL).mul hM1).mul hM2 |>.mul hpow).div hs.continuousAt hs0

private lemma gm_bound (y x : ℝ) (f : ℕ → ℂ) (hf : IsCompletelyMultiplicative f)
    (hf1 : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) (hx : 1 ≤ x) (c0 : ℝ) (hc0 : 1 < c0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (a b : ℝ) (s : ℂ), (1 / 30 : ℝ) ≤ s.re → s.re ≤ 2 →
      0 ≤ (s + (a : ℂ)).re → c0 ≤ (s + (a : ℂ) + (b : ℂ)).re →
      ‖gmK y x f x a b s‖ ≤ B / ‖s‖ := by
  obtain ⟨Sb, hSb⟩ : ∃ Sb : ℝ, Sb = ∏ _p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime,
      (1 - (2 : ℝ) ^ (-(1 / 30) : ℝ))⁻¹ := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = ∑' n : ℕ, (n : ℝ) ^ (-c0) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, Real.log m := ⟨_, rfl⟩
  have hsum : Summable fun n : ℕ => (n : ℝ) ^ (-c0) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hρ := gm_rho_pos
  have hSb0 : 0 ≤ Sb := by
    rw [hSb]; exact Finset.prod_nonneg fun _ _ => (inv_pos.mpr hρ).le
  have hZ0 : 0 ≤ Z := by
    rw [hZ]; exact tsum_nonneg fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hN0 : 0 ≤ N := by
    rw [hN]; exact Finset.sum_nonneg fun m _ => Real.log_natCast_nonneg m
  have hS : ∀ s : ℂ, (1 / 30 : ℝ) ≤ s.re → ‖ghsS y f s‖ ≤ Sb := by
    intro s hs
    unfold ghsS
    rw [norm_prod, hSb]
    refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun p hp => ?_
    rw [norm_inv, inv_eq_one_div, inv_eq_one_div]
    exact one_div_le_one_div_of_le hρ (gm_factor f hf1 (Finset.mem_filter.mp hp).2 hs)
  have hL : ∀ w : ℂ, c0 ≤ w.re → ‖ghsL y f w‖ ≤ Z := by
    intro w hw
    unfold ghsL
    rw [hZ]
    refine tsum_of_norm_bounded hsum.hasSum fun n => ?_
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h, ghsLarge_zero, zero_mul, norm_zero]
      exact Real.rpow_nonneg (Nat.cast_nonneg _) _
    · have h2 : ‖(n : ℂ) ^ (-w)‖ ≤ (n : ℝ) ^ (-c0) := by
        rw [gm_norm_natpow n h]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h) (by linarith)
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (ghsLarge_norm_le_one hf1 n)).trans h2
  have hM : ∀ w : ℂ, 0 ≤ w.re → ‖ghsLambdaSum y x f w‖ ≤ N := by
    intro w hw
    unfold ghsLambdaSum
    refine (norm_sum_le _ _).trans ?_
    rw [hN]
    refine (Finset.sum_le_sum fun m hm => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun m _ _ => Real.log_natCast_nonneg m)
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    have h1 : ‖lambdaEll y f m‖ ≤ Real.log m :=
      (norm_lambdaEll_le_vonMangoldt hf hf1 m).trans ArithmeticFunction.vonMangoldt_le_log
    have h2 : ‖(m : ℂ) ^ (-w)‖ ≤ 1 := by
      rw [gm_norm_natpow m hm1]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hm1) (by linarith)
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) h2).trans h1
  refine ⟨Sb * Z * N * N * x ^ 2, by positivity, fun a b s h1 h2 h3 h4 => ?_⟩
  unfold gmK
  rw [norm_div]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  rw [norm_mul, norm_mul, norm_mul, norm_mul]
  have hx2 : ‖(x : ℂ) ^ s‖ ≤ x ^ 2 := by
    rw [Complex.norm_eq_abs, Complex.abs_cpow_eq_rpow_re_of_pos (by linarith)]
    calc x ^ s.re ≤ x ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx h2
      _ = x ^ 2 := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have b1 := hS s h1
  have b2 := hL _ h4
  have b3 := hM _ h3
  have b4 := hM (s + (a : ℂ) + (b : ℂ)) (le_trans (by linarith) h4)
  exact mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul b1 b2 (norm_nonneg _) hSb0) b3
    (norm_nonneg _) (mul_nonneg hSb0 hZ0)) b4 (norm_nonneg _)
    (mul_nonneg (mul_nonneg hSb0 hZ0) hN0)) hx2 (norm_nonneg _)
    (mul_nonneg (mul_nonneg (mul_nonneg hSb0 hZ0) hN0) hN0)

private lemma gm_shift (y x : ℝ) (f : ℕ → ℂ) (hf : IsCompletelyMultiplicative f)
    (hf1 : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) (hx : 1 ≤ x) (c0 B : ℝ) (hc0 : 1 < c0) (hB0 : 0 ≤ B)
    (hB : ∀ (a b : ℝ) (s : ℂ), (1 / 30 : ℝ) ≤ s.re → s.re ≤ 2 →
      0 ≤ (s + (a : ℂ)).re → c0 ≤ (s + (a : ℂ) + (b : ℂ)).re →
      ‖gmK y x f x a b s‖ ≤ B / ‖s‖)
    (a b σ U : ℝ) (hσ1 : 1 / 30 ≤ σ) (hσ2 : σ ≤ 2) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hσab : c0 ≤ σ + a + b) (hU : 0 < U) :
    ‖(∫ t in (-U)..U, gmK y x f x a b ((σ : ℂ) + (t : ℂ) * I) * I)
      - ∫ t in (-U)..U, gmK y x f x a b (((2 : ℝ) : ℂ) + (t : ℂ) * I) * I‖ ≤ 4 * B / U := by
  have hx0 : 0 < x := by linarith
  have hre : ∀ u c : ℝ, ((u : ℂ) + (c : ℂ) * I).re = u := fun u c => by simp
  have him : ∀ u c : ℝ, ((u : ℂ) + (c : ℂ) * I).im = c := fun u c => by simp
  have hdiff : DifferentiableOn ℂ (gmK y x f x a b)
      (Set.uIcc σ 2 ×ℂ Set.uIcc (-U) U) := by
    intro s hs
    rw [Complex.mem_reProdIm, Set.uIcc_of_le hσ2] at hs
    refine (gm_diff y x f hf hf1 hx0 (le_trans hσ1 hs.1.1) ?_).differentiableWithinAt
    simp only [Complex.add_re, Complex.ofReal_re]
    linarith [hs.1.1]
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (gmK y x f x a b)
    ((σ : ℂ) + ((-U : ℝ) : ℂ) * I) (((2 : ℝ) : ℂ) + (U : ℂ) * I)
    (by rw [hre, hre, him, him]; exact hdiff)
  rw [hre, hre, him, him] at h
  have hH : ∀ c : ℝ, |c| = U →
      ‖∫ u in σ..(2 : ℝ), gmK y x f x a b ((u : ℂ) + (c : ℂ) * I)‖ ≤ B / U * |2 - σ| := by
    intro c hc
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
    rw [Set.uIoc_of_le hσ2] at hu
    refine (hB a b _ ?_ ?_ ?_ ?_).trans ?_
    · rw [hre]; linarith [hu.1]
    · rw [hre]; exact hu.2
    · rw [Complex.add_re, hre, Complex.ofReal_re]; linarith [hu.1]
    · rw [Complex.add_re, Complex.add_re, hre, Complex.ofReal_re, Complex.ofReal_re]
      linarith [hu.1]
    · refine div_le_div_of_nonneg_left hB0 hU ?_
      have := Complex.abs_im_le_abs ((u : ℂ) + (c : ℂ) * I)
      rw [him, hc] at this
      rwa [Complex.norm_eq_abs]
  have h1 := hH (-U) (by rw [abs_neg, abs_of_pos hU])
  have h2 := hH U (abs_of_pos hU)
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
  have e : (∫ t in (-U)..U, gmK y x f x a b ((σ : ℂ) + (t : ℂ) * I)) * I
      - (∫ t in (-U)..U, gmK y x f x a b (((2 : ℝ) : ℂ) + (t : ℂ) * I)) * I
      = (∫ u in σ..(2 : ℝ), gmK y x f x a b ((u : ℂ) + ((-U : ℝ) : ℂ) * I))
        - ∫ u in σ..(2 : ℝ), gmK y x f x a b ((u : ℂ) + (U : ℂ) * I) := by
    rw [smul_eq_mul, smul_eq_mul] at h
    linear_combination (-1 : ℂ) * h
  rw [e]
  have h3 : |2 - σ| ≤ 2 := by
    rw [abs_le]; constructor <;> linarith
  have h4 : B / U * |2 - σ| ≤ B / U * 2 :=
    mul_le_mul_of_nonneg_left h3 (div_nonneg hB0 hU.le)
  refine (norm_sub_le _ _).trans ((add_le_add (h1.trans h4) (h2.trans h4)).trans_eq ?_)
  ring

private lemma gm_log {y : ℝ} (hy : 10 ≤ y) : 2.07 < Real.log y := by
  have h1 : Real.log 8 ≤ Real.log y := Real.log_le_log (by norm_num) (by linarith)
  have h2 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
  have h3 := Real.log_two_gt_d9
  norm_num at h3 ⊢
  linarith

private lemma gm_eta {y : ℝ} (hy : 10 ≤ y) :
    0 < 1 / Real.log y ∧ 2 * (1 / Real.log y) ≤ 1 - 1 / 30 := by
  have h := gm_log hy
  have h0 : 0 < Real.log y := lt_trans (by norm_num) h
  refine ⟨one_div_pos.mpr h0, ?_⟩
  rw [mul_one_div, div_le_iff₀ h0]
  nlinarith

private lemma gm_nonint : ∃ C1 C2 : ℝ, 0 < C1 ∧ 0 < C2 ∧
    ∀ (y x T : ℝ) (f : ℕ → ℂ), 10 ≤ y → y ^ 2 ≤ x → 1 ≤ T → T ≤ x ^ (9 / 10 : ℝ) →
      IsCompletelyMultiplicative f → (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) → (⌊x⌋₊ : ℝ) ≠ x →
      ‖ghsTripleIntegral y x T f - ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n‖ ≤
        C1 * x * Real.log y / Real.log x + C2 * x * Real.log x / T := by
  obtain ⟨C1, hC1, h24⟩ := ghsLemma24
  obtain ⟨C2, hC2, h25⟩ := ghsLemma25
  refine ⟨C1, C2, hC1, hC2, ?_⟩
  intro y x T f hy hyx hT1 hT hf hf1 hx
  have hx100 : 100 ≤ x := le_trans (by nlinarith) hyx
  have hlogx1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) hx100)
  have hlogx : 0 < Real.log x := by linarith
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 1 / Real.log y := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; exact (gm_eta hy).1
  have hη1 : 2 * η ≤ 1 - 1 / 30 := by rw [hη]; exact (gm_eta hy).2
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℝ, c0 = 1 + 1 / Real.log x := ⟨_, rfl⟩
  have hc01 : 1 < c0 := by
    have : 0 < 1 / Real.log x := one_div_pos.mpr hlogx
    linarith
  have hc02 : c0 ≤ 2 := by
    have : 1 / Real.log x ≤ 1 := by rw [div_le_one hlogx]; exact hlogx1
    linarith
  obtain ⟨ca, hca⟩ : ∃ ca : ℝ → ℝ, ∀ a, ca a = max 0 (min a η) := ⟨_, fun _ => rfl⟩
  obtain ⟨cb, hcb⟩ : ∃ cb : ℝ → ℝ, ∀ b, cb b = max 0 (min b (2 * η)) := ⟨_, fun _ => rfl⟩
  have hcac : Continuous ca := by
    rw [funext hca]; exact continuous_const.max (continuous_id.min continuous_const)
  have hcbc : Continuous cb := by
    rw [funext hcb]; exact continuous_const.max (continuous_id.min continuous_const)
  have hca0 : ∀ a, 0 ≤ ca a := fun a => by rw [hca]; exact le_max_left _ _
  have hcb0 : ∀ b, 0 ≤ cb b := fun b => by rw [hcb]; exact le_max_left _ _
  have hca1 : ∀ a, ca a ≤ η := fun a => by rw [hca]; exact max_le hη0.le (min_le_right _ _)
  have hcb1 : ∀ b, cb b ≤ 2 * η := fun b => by
    rw [hcb]; exact max_le (by linarith) (min_le_right _ _)
  have hcaid : ∀ a ∈ Set.uIcc (0 : ℝ) η, ca a = a := by
    intro a ha
    rw [Set.uIcc_of_le hη0.le] at ha
    rw [hca, min_eq_left ha.2, max_eq_right ha.1]
  have hcbid : ∀ b ∈ Set.uIcc (0 : ℝ) (2 * η), cb b = b := by
    intro b hb
    rw [Set.uIcc_of_le (by linarith)] at hb
    rw [hcb, min_eq_left hb.2, max_eq_right hb.1]
  have hre : ∀ u t : ℝ, ((u : ℂ) + (t : ℂ) * I).re = u := fun u t => by simp
  have hσ : ∀ a b : ℝ, 1 / 30 ≤ c0 - ca a - cb b / 2 := fun a b => by
    linarith [hca1 a, hcb1 b]
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ × ℝ → ℝ → ℂ, ∀ (p : ℝ × ℝ) (t : ℝ), Φ p t =
      gmK y x f x (ca p.1) (cb p.2) (((c0 - ca p.1 - cb p.2 / 2 : ℝ) : ℂ) + (t : ℂ) * I) * I :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℝ × ℝ → ℝ → ℂ, ∀ (p : ℝ × ℝ) (t : ℝ), Ψ p t =
      gmK y x f x (ca p.1) (cb p.2) (((2 : ℝ) : ℂ) + (t : ℂ) * I) * I :=
    ⟨_, fun _ _ => rfl⟩
  have hΦc : Continuous (Function.uncurry Φ) := by
    have e : Function.uncurry Φ = fun q : (ℝ × ℝ) × ℝ =>
        gmK y x f x (ca q.1.1) (cb q.1.2)
          (((c0 - ca q.1.1 - cb q.1.2 / 2 : ℝ) : ℂ) + (q.2 : ℂ) * I) * I := by
      funext q; exact hΦ q.1 q.2
    rw [e]
    have h1 : Continuous fun q : (ℝ × ℝ) × ℝ => ca q.1.1 :=
      hcac.comp (continuous_fst.comp continuous_fst)
    have h2 : Continuous fun q : (ℝ × ℝ) × ℝ => cb q.1.2 :=
      hcbc.comp (continuous_snd.comp continuous_fst)
    have h3 : Continuous fun q : (ℝ × ℝ) × ℝ =>
        ((c0 - ca q.1.1 - cb q.1.2 / 2 : ℝ) : ℂ) + (q.2 : ℂ) * I :=
      (Complex.continuous_ofReal.comp ((continuous_const.sub h1).sub (h2.div_const _))).add
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
    refine (gm_cont y x f hf hf1 (fun _ => x) _ _ _ continuous_const h1 h2 h3
      (fun _ => by linarith) (fun q => ?_) (fun q => ?_)).mul continuous_const
    · rw [hre]; exact hσ _ _
    · rw [Complex.add_re, Complex.add_re, hre, Complex.ofReal_re, Complex.ofReal_re]
      linarith [hcb0 q.1.2]
  have hΨc : Continuous (Function.uncurry Ψ) := by
    have e : Function.uncurry Ψ = fun q : (ℝ × ℝ) × ℝ =>
        gmK y x f x (ca q.1.1) (cb q.1.2) (((2 : ℝ) : ℂ) + (q.2 : ℂ) * I) * I := by
      funext q; exact hΨ q.1 q.2
    rw [e]
    have h1 : Continuous fun q : (ℝ × ℝ) × ℝ => ca q.1.1 :=
      hcac.comp (continuous_fst.comp continuous_fst)
    have h2 : Continuous fun q : (ℝ × ℝ) × ℝ => cb q.1.2 :=
      hcbc.comp (continuous_snd.comp continuous_fst)
    have h3 : Continuous fun q : (ℝ × ℝ) × ℝ => ((2 : ℝ) : ℂ) + (q.2 : ℂ) * I :=
      continuous_const.add ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
    refine (gm_cont y x f hf hf1 (fun _ => x) _ _ _ continuous_const h1 h2 h3
      (fun _ => by linarith) (fun q => ?_) (fun q => ?_)).mul continuous_const
    · rw [hre]; norm_num
    · rw [Complex.add_re, Complex.add_re, hre, Complex.ofReal_re, Complex.ofReal_re]
      linarith [hca0 q.1.1, hcb0 q.1.2]
  have hΦi : ∀ (p : ℝ × ℝ) (u v : ℝ), IntervalIntegrable (Φ p) volume u v := fun p u v =>
    (show Continuous (Φ p) from
      hΦc.comp (Continuous.prod_mk continuous_const continuous_id)).intervalIntegrable u v
  have hPc : ∀ u v : ℝ, Continuous fun p : ℝ × ℝ => ∫ t in u..v, Φ p t := fun u v =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hΦc u v
  have hQc : ∀ u v : ℝ, Continuous fun p : ℝ × ℝ => ∫ t in u..v, Ψ p t := fun u v =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hΨc u v
  have hIc : ∀ g : ℝ × ℝ → ℂ, Continuous g →
      Continuous fun α : ℝ => ∫ β in (0 : ℝ)..(2 * η), g (α, β) := fun g hg =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun α β => g (α, β)) (show Continuous (Function.uncurry fun α β => g (α, β)) from hg)
      0 (2 * η)
  have hadd : ∀ g h : ℝ × ℝ → ℂ, Continuous g → Continuous h →
      (∫ α in (0 : ℝ)..η, ∫ β in (0 : ℝ)..(2 * η), (g (α, β) + h (α, β)))
        = (∫ α in (0 : ℝ)..η, ∫ β in (0 : ℝ)..(2 * η), g (α, β))
          + ∫ α in (0 : ℝ)..η, ∫ β in (0 : ℝ)..(2 * η), h (α, β) := by
    intro g h hg hh
    rw [← intervalIntegral.integral_add ((hIc g hg).intervalIntegrable _ _)
      ((hIc h hh).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun α _ => ?_
    exact intervalIntegral.integral_add
      ((show Continuous (fun β => g (α, β)) from
        hg.comp (Continuous.prod_mk continuous_const continuous_id)).intervalIntegrable _ _)
      ((show Continuous (fun β => h (α, β)) from
        hh.comp (Continuous.prod_mk continuous_const continuous_id)).intervalIntegrable _ _)
  have h23 : ∀ U : ℝ, ghsInt23Trunc y x 2 U f = (1 / (2 * (Real.pi : ℂ) * I)) *
      ∫ α in (0 : ℝ)..η, ∫ β in (0 : ℝ)..(2 * η), ∫ t in (-U)..U, Ψ (α, β) t := by
    intro U
    unfold ghsInt23Trunc
    have e2 : 2 / Real.log y = 2 * η := by rw [hη]; ring
    rw [← hη, e2]
    congr 1
    refine intervalIntegral.integral_congr fun α hα => ?_
    refine intervalIntegral.integral_congr fun β hβ => ?_
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [hΨ, hcaid α hα, hcbid β hβ, gm_integrand23]
  obtain ⟨B, hB0, hB⟩ := gm_bound y x f hf hf1 (by linarith) c0 hc01
  have hdiffb : ∀ U : ℝ, 0 < U →
      ‖(∫ α in (0 : ℝ)..η, ∫ β in (0 : ℝ)..(2 * η), ∫ t in (-U)..U, Φ (α, β) t)
        - ∫ α in (0 : ℝ)..η, ∫ β in (0 : ℝ)..(2 * η), ∫ t in (-U)..U, Ψ (α, β) t‖
        ≤ 4 * B / U * |2 * η - 0| * |η - 0| := by
    intro U hU
    have e : (∫ α in (0 : ℝ)..η, ∫ β in (0 : ℝ)..(2 * η), ∫ t in (-U)..U, Φ (α, β) t)
          - (∫ α in (0 : ℝ)..η, ∫ β in (0 : ℝ)..(2 * η), ∫ t in (-U)..U, Ψ (α, β) t)
        = ∫ α in (0 : ℝ)..η, ∫ β in (0 : ℝ)..(2 * η),
            ((∫ t in (-U)..U, Φ (α, β) t) - ∫ t in (-U)..U, Ψ (α, β) t) := by
      rw [sub_eq_iff_eq_add, ← hadd (fun p => (∫ t in (-U)..U, Φ p t) - ∫ t in (-U)..U, Ψ p t)
        (fun p => ∫ t in (-U)..U, Ψ p t) ((hPc _ _).sub (hQc _ _)) (hQc _ _)]
      refine intervalIntegral.integral_congr fun α _ => ?_
      refine intervalIntegral.integral_congr fun β _ => ?_
      exact (sub_add_cancel _ _).symm
    rw [e]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun α _ => ?_
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun β _ => ?_
    have h := gm_shift y x f hf hf1 (by linarith) c0 B hc01 hB0 hB (ca α) (cb β)
      (c0 - ca α - cb β / 2) U (hσ α β) (by linarith [hca0 α, hcb0 β]) (hca0 α) (hcb0 β)
      (by linarith [hcb0 β]) hU
    simp only [hΦ, hΨ]
    exact h
  obtain ⟨V, hV⟩ : ∃ V : ℂ,
      V = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n - ghsTermA y x f - ghsTermB y x f := ⟨_, rfl⟩
  have hlim : Tendsto (fun U : ℝ => ghsInt23Trunc y x 2 U f) atTop (𝓝 V) := by
    rw [hV]
    exact ghsLemma22_trunc y x 2 f hy (by linarith) hx (by norm_num) hf hf1
  have hD : Tendsto (fun U : ℝ => (1 / (2 * (Real.pi : ℂ) * I)) *
      ∫ α in (0 : ℝ)..η, ∫ β in (0 : ℝ)..(2 * η), ∫ t in (-U)..U, Φ (α, β) t) atTop (𝓝 V) := by
    have h0 : Tendsto (fun U : ℝ => (1 / (2 * (Real.pi : ℂ) * I)) *
        (∫ α in (0 : ℝ)..η, ∫ β in (0 : ℝ)..(2 * η), ∫ t in (-U)..U, Φ (α, β) t)
        - ghsInt23Trunc y x 2 U f) atTop (𝓝 0) := by
      refine squeeze_zero_norm'
        (a := fun U : ℝ => ‖1 / (2 * (Real.pi : ℂ) * I)‖ * (4 * B * |2 * η - 0| * |η - 0|) / U)
        ?_ (tendsto_const_nhds.div_atTop tendsto_id)
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with U hU
      rw [h23, ← mul_sub, norm_mul, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left ((hdiffb U hU).trans_eq (by ring)) (norm_nonneg _)
    have h1 := h0.add hlim
    rw [zero_add] at h1
    exact h1.congr fun U => sub_add_cancel _ _
  have hsplit : ∀ U : ℝ, T ≤ U → (1 / (2 * (Real.pi : ℂ) * I)) *
      (∫ α in (0 : ℝ)..η, ∫ β in (0 : ℝ)..(2 * η), ∫ t in (-U)..U, Φ (α, β) t)
      = ghsTripleIntegral y x T f + ghsTail25 y x T U f := by
    intro U _
    have hJ : ∀ p : ℝ × ℝ, (∫ t in (-U)..U, Φ p t)
        = ((∫ t in (-U)..(-T), Φ p t) + ∫ t in T..U, Φ p t) + ∫ t in (-T)..T, Φ p t := by
      intro p
      rw [← intervalIntegral.integral_add_adjacent_intervals (hΦi p (-U) (-T)) (hΦi p (-T) U),
        ← intervalIntegral.integral_add_adjacent_intervals (hΦi p (-T) T) (hΦi p T U)]
      ring
    have hsum : (∫ α in (0 : ℝ)..η, ∫ β in (0 : ℝ)..(2 * η), ∫ t in (-U)..U, Φ (α, β) t)
        = (∫ α in (0 : ℝ)..η, ∫ β in (0 : ℝ)..(2 * η),
            ((∫ t in (-U)..(-T), Φ (α, β) t) + ∫ t in T..U, Φ (α, β) t))
          + ∫ α in (0 : ℝ)..η, ∫ β in (0 : ℝ)..(2 * η), ∫ t in (-T)..T, Φ (α, β) t := by
      rw [← hadd (fun p => (∫ t in (-U)..(-T), Φ p t) + ∫ t in T..U, Φ p t)
        (fun p => ∫ t in (-T)..T, Φ p t) ((hPc _ _).add (hPc _ _)) (hPc _ _)]
      refine intervalIntegral.integral_congr fun α _ => ?_
      refine intervalIntegral.integral_congr fun β _ => ?_
      exact hJ (α, β)
    rw [hsum, mul_add, add_comm]
    congr 1
    · have e : Set.EqOn
          (fun α => ∫ β in (0 : ℝ)..(2 * η), ∫ t in (-T)..T, Φ (α, β) t)
          (fun α => 2 * ∫ β in (0 : ℝ)..η, ∫ t in (-T)..T,
            ghsIntegrand y x f α β (((1 + 1 / Real.log x : ℝ) : ℂ) + (t : ℂ) * I) * I)
          (Set.uIcc 0 η) := by
        intro α hα
        have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := η)
          (fun β => ∫ t in (-T)..T, Φ (α, β) t) 2
        rw [mul_zero] at h
        dsimp only
        rw [← h, Complex.real_smul]
        push_cast
        congr 1
        refine intervalIntegral.integral_congr fun β hβ => ?_
        refine intervalIntegral.integral_congr fun t _ => ?_
        have hβ2 : cb (2 * β) = 2 * β := by
          refine hcbid _ ?_
          rw [Set.uIcc_of_le hη0.le] at hβ
          rw [Set.uIcc_of_le (by linarith)]
          exact ⟨by linarith [hβ.1], by linarith [hβ.2]⟩
        have harg : ((c0 - α - 2 * β / 2 : ℝ) : ℂ) + (t : ℂ) * I
            = ((c0 : ℝ) : ℂ) + (t : ℂ) * I - (α : ℂ) - (β : ℂ) := by
          push_cast; ring
        simp only [hΦ, hcaid α hα, hβ2]
        rw [harg, gm_integrand21 y x x f α β _ rfl]
        congr 2
        rw [hc0]; push_cast; ring
      unfold ghsTripleIntegral
      rw [← hη, intervalIntegral.integral_congr e, intervalIntegral.integral_const_mul]
      have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      field_simp
      ring
    · unfold ghsTail25
      have e2 : 2 / Real.log y = 2 * η := by rw [hη]; ring
      rw [← hη, e2]
      congr 1
      refine intervalIntegral.integral_congr fun α hα => ?_
      refine intervalIntegral.integral_congr fun β hβ => ?_
      have key : ∀ t : ℝ, Φ (α, β) t = ghsIntegrand25 y x f α β
          (((1 + 1 / Real.log x : ℝ) : ℂ) + (t : ℂ) * I) * I := by
        intro t
        have harg : ((c0 - α - β / 2 : ℝ) : ℂ) + (t : ℂ) * I
            = ((c0 : ℝ) : ℂ) + (t : ℂ) * I - (α : ℂ) - (β : ℂ) / 2 := by
          push_cast; ring
        simp only [hΦ, hcaid α hα, hcbid β hβ]
        rw [harg, gm_integrand25]
        congr 3
        rw [hc0]
      simp only [key]
  have htail : ‖V - ghsTripleIntegral y x T f‖ ≤ C2 * x * Real.log x / T := by
    have ht : Tendsto (fun U : ℝ => ghsTail25 y x T U f) atTop
        (𝓝 (V - ghsTripleIntegral y x T f)) := by
      refine (hD.sub_const (ghsTripleIntegral y x T f)).congr' ?_
      filter_upwards [eventually_ge_atTop T] with U hU
      rw [hsplit U hU]; ring
    refine le_of_tendsto ht.norm ?_
    filter_upwards [eventually_ge_atTop T] with U hU
    exact h25 y x T U f hy hyx hT1 hT hU hf hf1
  have h24' := h24 y x f hy hyx hf hf1
  have e : ghsTripleIntegral y x T f - ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n
      = -(V - ghsTripleIntegral y x T f) - (ghsTermA y x f + ghsTermB y x f) := by
    rw [hV]; ring
  rw [e]
  have h1 : ‖-(V - ghsTripleIntegral y x T f) - (ghsTermA y x f + ghsTermB y x f)‖
      ≤ ‖V - ghsTripleIntegral y x T f‖ + (‖ghsTermA y x f‖ + ‖ghsTermB y x f‖) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg]
    exact add_le_add_left (norm_add_le _ _) _
  linarith

theorem ghsMain : GHSProp21Statement := by
  obtain ⟨C1, C2, hC1, hC2, hmain⟩ := gm_nonint
  refine ⟨C1 + C2 + 2, by linarith, ?_⟩
  intro y x T f hy hyx hT1 hT hf hf1
  have hx100 : 100 ≤ x := le_trans (by nlinarith) hyx
  have hy0 : 0 < y := by linarith
  have hlogy : 1 ≤ Real.log y := le_trans (by norm_num) (gm_log hy).le
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hE1 : 0 ≤ x * Real.log y / Real.log x :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) hlogx.le
  have hE2 : 0 ≤ x * Real.log x / T :=
    div_nonneg (mul_nonneg (by linarith) hlogx.le) (by linarith)
  have hfin : ∀ r : ℝ, r ≤ C1 * x * Real.log y / Real.log x + C2 * x * Real.log x / T
        + 2 * (x * Real.log y / Real.log x) →
      r ≤ (C1 + C2 + 2) * (x * Real.log y / Real.log x + x * Real.log x / T) := by
    intro r hr
    have e1 : C1 * x * Real.log y / Real.log x = C1 * (x * Real.log y / Real.log x) := by ring
    have e2 : C2 * x * Real.log x / T = C2 * (x * Real.log x / T) := by ring
    rw [e1, e2] at hr
    nlinarith [mul_nonneg hC1.le hE2, mul_nonneg hC2.le hE1]
  have hC1E : 0 ≤ C1 * x * Real.log y / Real.log x :=
    div_nonneg (mul_nonneg (mul_nonneg hC1.le (by linarith)) (by linarith)) hlogx.le
  have hC2E : 0 ≤ C2 * x * Real.log x / T :=
    div_nonneg (mul_nonneg (mul_nonneg hC2.le (by linarith)) hlogx.le) (by linarith)
  by_cases hx : (⌊x⌋₊ : ℝ) ≠ x
  · exact hfin _ (le_trans (hmain y x T f hy hyx hT1 hT hf hf1 hx) (by linarith))
  push_neg at hx
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌊x⌋₊ := ⟨_, rfl⟩
  rw [← hN] at hx ⊢
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) ≤ N := by rw [hx]; linarith
    exact_mod_cast this
  rcases eq_or_lt_of_le hyx with heq | hlt
  · have hxy : x / y = y := by
      rw [← heq]; field_simp; ring
    have hM : ∀ s : ℂ, ghsLambdaSum y x f s = 0 := by
      intro s
      unfold ghsLambdaSum
      rw [Finset.filter_eq_empty_iff.mpr, Finset.sum_empty]
      intro m _ h
      rw [hxy] at h
      exact lt_irrefl _ (h.1.trans h.2)
    have hTI : ghsTripleIntegral y x T f = 0 := by
      unfold ghsTripleIntegral ghsIntegrand
      simp [hM]
    rw [hTI, zero_sub, norm_neg]
    have h1 : ‖∑ n ∈ Finset.Icc 1 N, f n‖ ≤ x := by
      refine (norm_sum_le _ _).trans
        ((Finset.sum_le_sum fun n hn => hf1 n (Finset.mem_Icc.mp hn).1).trans ?_)
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one, hx]
    have h2 : 2 * (x * Real.log y / Real.log x) = x := by
      have e : Real.log x = 2 * Real.log y := by
        rw [← heq, Real.log_pow]; norm_num
      have : Real.log y ≠ 0 := by linarith
      rw [e]; field_simp; ring
    exact hfin _ (h1.trans (by linarith))
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 1 / Real.log y := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; exact (gm_eta hy).1
  have hη1 : 2 * η ≤ 1 - 1 / 30 := by rw [hη]; exact (gm_eta hy).2
  obtain ⟨ca, hca⟩ : ∃ ca : ℝ → ℝ, ∀ a, ca a = max 0 (min a η) := ⟨_, fun _ => rfl⟩
  have hcac : Continuous ca := by
    rw [funext hca]; exact continuous_const.max (continuous_id.min continuous_const)
  have hca0 : ∀ a, 0 ≤ ca a := fun a => by rw [hca]; exact le_max_left _ _
  have hca1 : ∀ a, ca a ≤ η := fun a => by rw [hca]; exact max_le hη0.le (min_le_right _ _)
  have hcaid : ∀ a ∈ Set.uIcc (0 : ℝ) η, ca a = a := by
    intro a ha
    rw [Set.uIcc_of_le hη0.le] at ha
    rw [hca, min_eq_left ha.2, max_eq_right ha.1]
  obtain ⟨base, hbase⟩ : ∃ base : ℝ → ℝ, ∀ z, base z = max z (x - 1) := ⟨_, fun _ => rfl⟩
  have hbasec : Continuous base := by
    rw [funext hbase]; exact continuous_id.max continuous_const
  have hbase99 : ∀ z, 99 ≤ base z := fun z => by
    rw [hbase]; exact le_trans (by linarith) (le_max_right _ _)
  have hbaselog : ∀ z, 1 ≤ Real.log (base z) := fun z => by
    rw [Real.le_log_iff_exp_le (by linarith [hbase99 z])]
    exact le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (hbase99 z))
  obtain ⟨g, hg⟩ : ∃ g : (((ℝ × ℝ) × ℝ) × ℝ) → ℝ → ℂ, ∀ r u, g r u =
      gmK y x f (base r.1.1.1) (ca r.1.2) (2 * ca r.2)
        (((1 + 1 / Real.log (base r.1.1.1) - ca r.1.2 - ca r.2 : ℝ) : ℂ)
          + ((r.1.1.2 * u : ℝ) : ℂ) * I) * I := ⟨_, fun _ _ => rfl⟩
  have hgc : Continuous (Function.uncurry g) := by
    have e : Function.uncurry g = fun q : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ =>
        gmK y x f (base q.1.1.1.1) (ca q.1.1.2) (2 * ca q.1.2)
          (((1 + 1 / Real.log (base q.1.1.1.1) - ca q.1.1.2 - ca q.1.2 : ℝ) : ℂ)
            + ((q.1.1.1.2 * q.2 : ℝ) : ℂ) * I) * I := by
      funext q; exact hg q.1 q.2
    rw [e]
    have h1 : Continuous fun q : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ => base q.1.1.1.1 :=
      hbasec.comp (continuous_fst.comp (continuous_fst.comp
        (continuous_fst.comp continuous_fst)))
    have h2 : Continuous fun q : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ => ca q.1.1.2 :=
      hcac.comp (continuous_snd.comp (continuous_fst.comp continuous_fst))
    have h3 : Continuous fun q : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ => ca q.1.2 :=
      hcac.comp (continuous_snd.comp continuous_fst)
    have h4 : Continuous fun q : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ => q.1.1.1.2 * q.2 :=
      (continuous_snd.comp (continuous_fst.comp (continuous_fst.comp continuous_fst))).mul
        continuous_snd
    have h5 : Continuous fun q : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ => Real.log (base q.1.1.1.1) :=
      h1.log fun q => (by linarith [hbase99 q.1.1.1.1] : (0 : ℝ) < _).ne'
    have h6 : Continuous fun q : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ =>
        ((1 + 1 / Real.log (base q.1.1.1.1) - ca q.1.1.2 - ca q.1.2 : ℝ) : ℂ)
          + ((q.1.1.1.2 * q.2 : ℝ) : ℂ) * I := by
      refine (Complex.continuous_ofReal.comp ?_).add
        ((Complex.continuous_ofReal.comp h4).mul continuous_const)
      refine ((continuous_const.add (continuous_const.div h5 fun q => ?_)).sub h2).sub h3
      exact (lt_of_lt_of_le one_pos (hbaselog _)).ne'
    have hpos : ∀ z, 0 ≤ 1 / Real.log (base z) := fun z =>
      one_div_nonneg.mpr (le_trans zero_le_one (hbaselog z))
    have hpos' : ∀ z, 0 < 1 / Real.log (base z) := fun z =>
      one_div_pos.mpr (lt_of_lt_of_le one_pos (hbaselog z))
    refine (gm_cont y x f hf hf1 _ _ _ _ h1 h2 (continuous_const.mul h3) h6
      (fun q => by linarith [hbase99 q.1.1.1.1]) (fun q => ?_) (fun q => ?_)).mul
      continuous_const
    · have e : ∀ u t : ℝ, ((u : ℂ) + (t : ℂ) * I).re = u := fun u t => by simp
      rw [e]
      linarith [hca1 q.1.1.2, hca1 q.1.2, hpos q.1.1.1.1]
    · have e : ∀ u t : ℝ, ((u : ℂ) + (t : ℂ) * I).re = u := fun u t => by simp
      rw [Complex.add_re, Complex.add_re, e, Complex.ofReal_re, Complex.ofReal_re]
      linarith [hca0 q.1.2, hpos' q.1.1.1.1]
  have hG3 : Continuous fun r : ((ℝ × ℝ) × ℝ) × ℝ =>
      (r.1.1.2 : ℂ) * ∫ u in (-1 : ℝ)..1, g r u :=
    (Complex.continuous_ofReal.comp
      (continuous_snd.comp (continuous_fst.comp continuous_fst))).mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hgc _ _)
  have hG2 : Continuous fun r : (ℝ × ℝ) × ℝ =>
      ∫ β in (0 : ℝ)..η, ((r.1.2 : ℂ) * ∫ u in (-1 : ℝ)..1, g (r, β) u) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (r : (ℝ × ℝ) × ℝ) (β : ℝ) => (r.1.2 : ℂ) * ∫ u in (-1 : ℝ)..1, g (r, β) u)
      (show Continuous (Function.uncurry fun (r : (ℝ × ℝ) × ℝ) (β : ℝ) =>
        (r.1.2 : ℂ) * ∫ u in (-1 : ℝ)..1, g (r, β) u) from hG3) 0 η
  have hG1 : Continuous fun r : ℝ × ℝ => ∫ α in (0 : ℝ)..η,
      ∫ β in (0 : ℝ)..η, ((r.2 : ℂ) * ∫ u in (-1 : ℝ)..1, g ((r, α), β) u) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (r : ℝ × ℝ) (α : ℝ) =>
        ∫ β in (0 : ℝ)..η, ((r.2 : ℂ) * ∫ u in (-1 : ℝ)..1, g ((r, α), β) u))
      (show Continuous (Function.uncurry fun (r : ℝ × ℝ) (α : ℝ) =>
        ∫ β in (0 : ℝ)..η, ((r.2 : ℂ) * ∫ u in (-1 : ℝ)..1, g ((r, α), β) u)) from hG2) 0 η
  obtain ⟨F, hFdef⟩ : ∃ F : ℝ × ℝ → ℂ, ∀ r, F r = (1 / ((Real.pi : ℂ) * I)) *
      ∫ α in (0 : ℝ)..η, ∫ β in (0 : ℝ)..η,
        ((r.2 : ℂ) * ∫ u in (-1 : ℝ)..1, g ((r, α), β) u) := ⟨_, fun _ => rfl⟩
  have hFc : Continuous F := by
    rw [funext hFdef]; exact continuous_const.mul hG1
  have hF : ∀ x' T' : ℝ, x - 1 ≤ x' → (∀ s, ghsLambdaSum y x' f s = ghsLambdaSum y x f s) →
      F (x', T') = ghsTripleIntegral y x' T' f := by
    intro x' T' h1 hM
    have hb : base x' = x' := by rw [hbase, max_eq_left h1]
    rw [hFdef]
    unfold ghsTripleIntegral
    rw [← hη]
    congr 1
    refine intervalIntegral.integral_congr fun α hα => ?_
    refine intervalIntegral.integral_congr fun β hβ => ?_
    have h := intervalIntegral.smul_integral_comp_mul_left (a := -1) (b := 1)
      (fun t : ℝ => ghsIntegrand y x' f α β
        (((1 + 1 / Real.log x' : ℝ) : ℂ) + (t : ℂ) * I) * I) T'
    rw [mul_neg, mul_one] at h
    dsimp only
    rw [← h, Complex.real_smul]
    congr 1
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [hg, hcaid α hα, hcaid β hβ, hb]
    rw [gm_integrand21 y x x' f α β _ (funext hM)]
    congr 2
    push_cast; ring
  have hev : ∀ᶠ x' in 𝓝[<] x, x - 1 < x' ∧ x' < x ∧ y ^ 2 < x' ∧
      ∀ s, ghsLambdaSum y x' f s = ghsLambdaSum y x f s := by
    have h1 : ∀ᶠ x' in 𝓝[<] x, x - 1 < x' :=
      (eventually_gt_nhds (by linarith)).filter_mono nhdsWithin_le_nhds
    have h2 : ∀ᶠ x' in 𝓝[<] x, x' < x := eventually_nhdsWithin_of_forall fun _ h => h
    have h3 : ∀ᶠ x' in 𝓝[<] x, y ^ 2 < x' :=
      (eventually_gt_nhds hlt).filter_mono nhdsWithin_le_nhds
    have h4 : ∀ᶠ x' in 𝓝[<] x, ∀ m ∈ (Finset.Icc 1 ⌊x⌋₊).filter
        (fun m : ℕ => y < (m : ℝ) ∧ (m : ℝ) < x / y), (m : ℝ) < x' / y := by
      rw [eventually_all_finset]
      intro m hm
      have : (m : ℝ) * y < x := by
        rw [← lt_div_iff₀ hy0]; exact (Finset.mem_filter.mp hm).2.2
      filter_upwards [(eventually_gt_nhds this).filter_mono
        (nhdsWithin_le_nhds (s := Set.Iio x))] with x' hx'
      rwa [lt_div_iff₀ hy0]
    filter_upwards [h1, h2, h3, h4] with x' a1 a2 a3 a4
    refine ⟨a1, a2, a3, fun s => ?_⟩
    unfold ghsLambdaSum
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨m1, _⟩, m3, m4⟩
      have m5 : (m : ℝ) < x / y := m4.trans (div_lt_div_of_pos_right a2 hy0)
      have m6 : x / y ≤ x := div_le_self (by linarith) (by linarith)
      exact ⟨⟨m1, Nat.le_floor (by linarith)⟩, m3, m5⟩
    · rintro ⟨m12, m3, m4⟩
      have m5 := a4 m (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr m12, m3, m4⟩)
      have m6 : x' / y ≤ x' := div_le_self (by linarith) (by linarith)
      exact ⟨⟨m12.1, Nat.le_floor (by linarith)⟩, m3, m5⟩
  have hTx : min T (x ^ (9 / 10 : ℝ)) = T := min_eq_left hT
  have hpowc : ContinuousAt (fun z : ℝ => min T (z ^ (9 / 10 : ℝ))) x :=
    continuousAt_const.min (Real.continuousAt_rpow_const _ _ (Or.inr (by norm_num)))
  have hcont : Tendsto (fun x' : ℝ => F (x', min T (x' ^ (9 / 10 : ℝ)))) (𝓝[<] x)
      (𝓝 (F (x, T))) := by
    have h1 : ContinuousAt (fun x' : ℝ => F (x', min T (x' ^ (9 / 10 : ℝ)))) x :=
      ContinuousAt.comp (g := F) (f := fun x' : ℝ => (x', min T (x' ^ (9 / 10 : ℝ)))) (x := x)
        hFc.continuousAt (continuousAt_id.prod hpowc)
    have h2 := h1.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio x))
    simp only [hTx] at h2
    exact h2
  have hR : Tendsto (fun x' : ℝ => C1 * x' * Real.log y / Real.log x'
        + C2 * x' * Real.log x' / min T (x' ^ (9 / 10 : ℝ))) (𝓝[<] x)
      (𝓝 (C1 * x * Real.log y / Real.log x + C2 * x * Real.log x / T)) := by
    have hlog : ContinuousAt Real.log x := Real.continuousAt_log (by linarith)
    have h1 : ContinuousAt (fun x' : ℝ => C1 * x' * Real.log y / Real.log x'
        + C2 * x' * Real.log x' / min T (x' ^ (9 / 10 : ℝ))) x :=
      (((continuousAt_const.mul continuousAt_id).mul continuousAt_const).div hlog hlogx.ne').add
        (((continuousAt_const.mul continuousAt_id).mul hlog).div hpowc
          (by rw [hTx]; linarith))
    have h2 := h1.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio x))
    simp only [hTx] at h2
    exact h2
  have hlimit : ‖F (x, T) - ∑ n ∈ Finset.Icc 1 (N - 1), f n‖
      ≤ C1 * x * Real.log y / Real.log x + C2 * x * Real.log x / T := by
    refine le_of_tendsto_of_tendsto (hcont.sub_const _).norm hR ?_
    filter_upwards [hev] with x' ⟨a1, a2, a3, a4⟩
    have hNr : ((N - 1 : ℕ) : ℝ) = x - 1 := by rw [Nat.cast_sub hN1, Nat.cast_one, hx]
    have hfl : ⌊x'⌋₊ = N - 1 := by
      rw [Nat.floor_eq_iff (by linarith), hNr]
      exact ⟨a1.le, by linarith⟩
    have hne : (⌊x'⌋₊ : ℝ) ≠ x' := by rw [hfl, hNr]; exact a1.ne
    have h := hmain y x' (min T (x' ^ (9 / 10 : ℝ))) f hy a3.le
      (le_min hT1 (Real.one_le_rpow (by nlinarith) (by norm_num))) (min_le_right _ _) hf hf1 hne
    rw [hfl] at h
    rw [hF x' _ a1.le a4]
    exact h
  rw [hF x T (by linarith) (fun _ => rfl)] at hlimit
  have hsplit : ∑ n ∈ Finset.Icc 1 N, f n = ∑ n ∈ Finset.Icc 1 (N - 1), f n + f N := by
    have h := Finset.sum_Icc_succ_top (a := 1) (b := N - 1) (by omega) f
    rw [show N - 1 + 1 = N by omega] at h
    exact h
  have hfN : ‖f N‖ ≤ x * Real.log y / Real.log x := by
    refine (hf1 N hN1).trans ((one_le_div hlogx).mpr ?_)
    have h1 := Real.log_le_sub_one_of_pos (show 0 < x by linarith)
    have h2 := le_mul_of_one_le_right (show 0 ≤ x by linarith) hlogy
    linarith
  rw [hsplit, ← sub_sub]
  refine hfin _ ((norm_sub_le _ _).trans ?_)
  linarith

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound
