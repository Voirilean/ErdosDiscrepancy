import Mathlib
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound.HalaszProp.Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound.HalaszProp.Perron

/-!
# GHS Lemma 2.2: the identity (2.3) = (2.4)

Both the integrand with the full series `L'/L` and the one with the truncated sums `M_{y,x}`
are Dirichlet series in `s`.  The argument is carried out on their coefficients: a generic
lemma identifies the triple integral with the Perron integral of the `(α, β)`-integrated
coefficients, the partial sum of those coefficients is computed explicitly for `Λ_ℓ`, and for
`n ≤ x` the truncated coefficients agree with the full ones.
-/

noncomputable section

open scoped Classical BigOperators Topology
open Filter MeasureTheory
open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound

/-- `g n * n ^ (-γ)`. -/
private def shiftw (g : ℕ → ℂ) (γ : ℝ) (n : ℕ) : ℂ := g n * (n : ℂ) ^ (-(γ : ℂ))

/-- The coefficient of `n ^ (-s)` in the integrand at `(α, β)`. -/
private def coef (y : ℝ) (f P Q : ℕ → ℂ) (α β : ℝ) : ℕ → ℂ :=
  LSeries.convolution (ghsSmall y f)
    (LSeries.convolution (shiftw P α)
      (LSeries.convolution (shiftw Q (α + β)) (shiftw (ghsLarge y f) (α + β))))

/-- The integrand without the factor `x ^ s / s`. -/
private def Vfun (y : ℝ) (f P Q : ℕ → ℂ) (α β : ℝ) (w : ℂ) : ℂ :=
  ghsS y f w * ((∑' n : ℕ, P n * (n : ℂ) ^ (-(w + (α : ℂ)))) *
    ((∑' n : ℕ, Q n * (n : ℂ) ^ (-(w + (α : ℂ) + (β : ℂ)))) *
      ghsL y f (w + (α : ℂ) + (β : ℂ))))

/-- The coefficients integrated over `α` and `β`. -/
private def hco (y : ℝ) (f P Q : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∫ α in (0 : ℝ)..(1 / Real.log y), ∫ β in (0 : ℝ)..(2 / Real.log y), coef y f P Q α β n

private def rconv (a b : ℕ → ℝ) (n : ℕ) : ℝ := ∑ d ∈ n.divisors, a d * b (n / d)

private def majorant (y : ℝ) (f : ℕ → ℂ) : ℕ → ℝ :=
  rconv (fun n => ‖ghsSmall y f n‖)
    (rconv (fun n => ArithmeticFunction.vonMangoldt n)
      (rconv (fun n => ArithmeticFunction.vonMangoldt n) (fun _ => 1)))

private lemma rconv_nonneg {a b : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n) (n : ℕ) :
    0 ≤ rconv a b n :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (ha _) (hb _)

private lemma majorant_nonneg (y : ℝ) (f : ℕ → ℂ) (n : ℕ) : 0 ≤ majorant y f n :=
  rconv_nonneg (fun _ => norm_nonneg _)
    (rconv_nonneg (fun _ => ArithmeticFunction.vonMangoldt_nonneg)
      (rconv_nonneg (fun _ => ArithmeticFunction.vonMangoldt_nonneg) fun _ => zero_le_one)) n

private lemma majorant_zero (y : ℝ) (f : ℕ → ℂ) : majorant y f 0 = 0 := by
  simp [majorant, rconv]

private lemma coef_zero (y : ℝ) (f P Q : ℕ → ℂ) (α β : ℝ) : coef y f P Q α β 0 = 0 := by
  unfold coef
  rw [LSeries_convolution_apply, Nat.divisors_zero, Finset.sum_empty]

private lemma norm_natCast_cpow {n : ℕ} (hn : n ≠ 0) (z : ℂ) :
    ‖(n : ℂ) ^ z‖ = (n : ℝ) ^ z.re := by
  rw [Complex.norm_eq_abs, ← Complex.ofReal_natCast,
    Complex.abs_cpow_eq_rpow_re_of_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn))]

private lemma zero_of_norm_le_vonMangoldt {P : ℕ → ℂ}
    (hP : ∀ n, ‖P n‖ ≤ ArithmeticFunction.vonMangoldt n) : P 0 = 0 := by
  have h := hP 0
  rw [ArithmeticFunction.map_zero] at h
  exact norm_le_zero_iff.1 h

private lemma norm_term_le_rpow {g : ℕ → ℂ} {G : ℕ → ℝ} (hg : ∀ n, ‖g n‖ ≤ G n)
    (hg0 : g 0 = 0) {σ : ℝ} {w : ℂ} (hw : σ ≤ w.re) (n : ℕ) :
    ‖g n * (n : ℂ) ^ (-w)‖ ≤ G n * (n : ℝ) ^ (-σ) := by
  by_cases hn : n = 0
  · subst hn
    rw [hg0, zero_mul, norm_zero]
    exact mul_nonneg ((norm_nonneg _).trans (hg 0)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · rw [norm_mul, norm_natCast_cpow hn, Complex.neg_re]
    refine mul_le_mul (hg n) ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      ((norm_nonneg _).trans (hg n))
    exact Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast Nat.pos_of_ne_zero hn) (by linarith)

private lemma norm_shiftw_le {g : ℕ → ℂ} {G : ℕ → ℝ} (hg : ∀ n, ‖g n‖ ≤ G n)
    (hg0 : g 0 = 0) {γ : ℝ} (hγ : 0 ≤ γ) (n : ℕ) : ‖shiftw g γ n‖ ≤ G n := by
  have h := norm_term_le_rpow hg hg0 (σ := 0) (w := (γ : ℂ)) (by simpa using hγ) n
  rw [neg_zero, Real.rpow_zero, mul_one] at h
  exact h

private lemma norm_conv_le {a b : ℕ → ℂ} {A B : ℕ → ℝ} (ha : ∀ n, ‖a n‖ ≤ A n)
    (hb : ∀ n, ‖b n‖ ≤ B n) (n : ℕ) : ‖LSeries.convolution a b n‖ ≤ rconv A B n := by
  rw [LSeries_convolution_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [norm_mul]
  exact mul_le_mul (ha d) (hb _) (norm_nonneg _) ((norm_nonneg _).trans (ha d))

private lemma norm_coef_le {y : ℝ} {f P Q : ℕ → ℂ} (hb : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1)
    (hP : ∀ n, ‖P n‖ ≤ ArithmeticFunction.vonMangoldt n)
    (hQ : ∀ n, ‖Q n‖ ≤ ArithmeticFunction.vonMangoldt n)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (n : ℕ) :
    ‖coef y f P Q α β n‖ ≤ majorant y f n := by
  refine norm_conv_le (fun _ => le_rfl) (fun m => ?_) n
  refine norm_conv_le
    (fun k => norm_shiftw_le hP (zero_of_norm_le_vonMangoldt hP) hα k) (fun k => ?_) m
  exact norm_conv_le
    (fun j => norm_shiftw_le hQ (zero_of_norm_le_vonMangoldt hQ) (add_nonneg hα hβ) j)
    (fun j => norm_shiftw_le (ghsLarge_norm_le_one hb) (ghsLarge_zero y f) (add_nonneg hα hβ) j) k

private lemma ofReal_rconv (a b : ℕ → ℝ) :
    (fun n => (rconv a b n : ℂ))
      = LSeries.convolution (fun n => (a n : ℂ)) (fun n => (b n : ℂ)) := by
  funext n
  rw [LSeries_convolution_apply]
  simp [rconv]

private lemma summable_majorant {y : ℝ} {f : ℕ → ℂ} (hf : IsCompletelyMultiplicative f)
    (hb : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) {c : ℝ} (hc : 1 < c) :
    Summable (fun n => majorant y f n * (n : ℝ) ^ (-c)) := by
  have hcre : 1 < ((c : ℂ)).re := by simpa using hc
  have h1 : LSeriesSummable (fun n => ((‖ghsSmall y f n‖ : ℝ) : ℂ)) c := by
    have h := (ghsSmall_dirichletSummable (y := y) hf hb (s := (c : ℂ))
      (by simpa using zero_lt_one.trans hc)).1
    refine Summable.of_norm (h.congr fun n => ?_)
    rw [LSeries_term_eq_mul _ (by simp [ghsSmall_zero]) (c : ℂ) n, norm_mul, norm_mul,
      Complex.norm_real, norm_norm]
  have h2 : LSeriesSummable (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) c :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hcre
  have h3 : LSeriesSummable (fun _ : ℕ => ((1 : ℝ) : ℂ)) c :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => by simp) hcre
  have h4 : LSeriesSummable (fun n => (majorant y f n : ℂ)) c := by
    unfold majorant
    rw [ofReal_rconv, ofReal_rconv, ofReal_rconv]
    exact h1.convolution (h2.convolution (h2.convolution h3))
  refine h4.norm.congr fun n => ?_
  rw [LSeries_term_eq_mul _ (by simp [majorant_zero]) (c : ℂ) n, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (majorant_nonneg y f n)]
  by_cases hn : n = 0
  · subst hn
    simp [majorant_zero]
  · rw [norm_natCast_cpow hn, Complex.neg_re, Complex.ofReal_re]

private lemma summable_vonMangoldt_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ)) := by
  have h := (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (σ : ℂ))
    (by simpa using hσ)).norm
  refine h.congr fun n => ?_
  rw [LSeries_term_eq_mul _ (by simp) (σ : ℂ) n, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  by_cases hn : n = 0
  · subst hn
    simp
  · rw [norm_natCast_cpow hn, Complex.neg_re, Complex.ofReal_re]

private lemma hasSum_weight {P : ℕ → ℂ} (hP : ∀ n, ‖P n‖ ≤ ArithmeticFunction.vonMangoldt n)
    {w : ℂ} (hw : 1 < w.re) :
    HasSum (fun n : ℕ => P n * (n : ℂ) ^ (-w)) (∑' n : ℕ, P n * (n : ℂ) ^ (-w)) :=
  (Summable.of_norm_bounded _ (summable_vonMangoldt_rpow hw)
    (norm_term_le_rpow hP (zero_of_norm_le_vonMangoldt hP) le_rfl)).hasSum

private lemma lshs_shiftw {g : ℕ → ℂ} (hg0 : g 0 = 0) (γ : ℝ) {w A : ℂ}
    (h : HasSum (fun n : ℕ => g n * (n : ℂ) ^ (-(w + (γ : ℂ)))) A) :
    LSeriesHasSum (shiftw g γ) w A := by
  refine h.congr_fun fun n => ?_
  rw [LSeries_term_eq_mul _ (by simp [shiftw, hg0]) w n]
  unfold shiftw
  by_cases hn : n = 0
  · subst hn
    simp [hg0]
  · rw [mul_assoc, ← Complex.cpow_add _ _ (Nat.cast_ne_zero.2 hn)]
    congr 2
    ring

private lemma coef_hasSum {y : ℝ} {f P Q : ℕ → ℂ} (hf : IsCompletelyMultiplicative f)
    (hb : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1)
    (hP : ∀ n, ‖P n‖ ≤ ArithmeticFunction.vonMangoldt n)
    (hQ : ∀ n, ‖Q n‖ ≤ ArithmeticFunction.vonMangoldt n)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) {w : ℂ} (hw : 1 < w.re) :
    HasSum (fun n : ℕ => coef y f P Q α β n * (n : ℂ) ^ (-w)) (Vfun y f P Q α β w) := by
  have hs : LSeriesHasSum (ghsSmall y f) w (ghsS y f w) := by
    obtain ⟨hsumm, heq⟩ := ghsSmall_dirichletSummable (y := y) hf hb (s := w)
      (zero_lt_one.trans hw)
    have h := (Summable.of_norm hsumm).hasSum
    rw [← heq] at h
    exact h.congr_fun fun n => LSeries_term_eq_mul _ (ghsSmall_zero y f) w n
  have hre1 : 1 < (w + (α : ℂ)).re := by
    rw [Complex.add_re, Complex.ofReal_re]; linarith
  have hre2 : 1 < (w + (α : ℂ) + (β : ℂ)).re := by
    rw [Complex.add_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_re]; linarith
  have hcast : w + (((α + β : ℝ)) : ℂ) = w + (α : ℂ) + (β : ℂ) := by push_cast; ring
  have h1 : LSeriesHasSum (shiftw P α) w (∑' n : ℕ, P n * (n : ℂ) ^ (-(w + (α : ℂ)))) :=
    lshs_shiftw (zero_of_norm_le_vonMangoldt hP) α (hasSum_weight hP hre1)
  have h2 : LSeriesHasSum (shiftw Q (α + β)) w
      (∑' n : ℕ, Q n * (n : ℂ) ^ (-(w + (α : ℂ) + (β : ℂ)))) := by
    refine lshs_shiftw (zero_of_norm_le_vonMangoldt hQ) (α + β) ?_
    rw [hcast]
    exact hasSum_weight hQ hre2
  have h3 : LSeriesHasSum (shiftw (ghsLarge y f) (α + β)) w
      (ghsL y f (w + (α : ℂ) + (β : ℂ))) := by
    refine lshs_shiftw (ghsLarge_zero y f) (α + β) ?_
    rw [hcast]
    exact ghsLarge_hasSum hb hre2
  have h : LSeriesHasSum (coef y f P Q α β) w (Vfun y f P Q α β w) :=
    hs.convolution (h1.convolution (h2.convolution h3))
  exact h.congr_fun fun n => (LSeries_term_eq_mul _ (coef_zero y f P Q α β) w n).symm

private lemma continuous_shiftw {X : Type*} [TopologicalSpace X] {g : ℕ → ℂ} (hg0 : g 0 = 0)
    {γ : X → ℝ} (hγ : Continuous γ) (n : ℕ) : Continuous fun p => shiftw g (γ p) n := by
  unfold shiftw
  by_cases hn : n = 0
  · subst hn
    simp only [hg0, zero_mul]
    exact continuous_const
  · exact continuous_const.mul
      ((Complex.continuous_ofReal.comp hγ).neg.const_cpow (Or.inl (Nat.cast_ne_zero.2 hn)))

private lemma continuous_conv {X : Type*} [TopologicalSpace X] {a b : X → ℕ → ℂ}
    (ha : ∀ n, Continuous fun p => a p n) (hb : ∀ n, Continuous fun p => b p n) (n : ℕ) :
    Continuous fun p => LSeries.convolution (a p) (b p) n := by
  simp only [LSeries_convolution_apply]
  exact continuous_finset_sum _ fun d _ => (ha d).mul (hb _)

private lemma continuous_coef {y : ℝ} {f P Q : ℕ → ℂ} (hP0 : P 0 = 0) (hQ0 : Q 0 = 0)
    (n : ℕ) : Continuous fun p : ℝ × ℝ => coef y f P Q p.1 p.2 n := by
  have h3 : ∀ k : ℕ, Continuous fun p : ℝ × ℝ =>
      LSeries.convolution (shiftw Q (p.1 + p.2)) (shiftw (ghsLarge y f) (p.1 + p.2)) k :=
    fun k => continuous_conv (a := fun p : ℝ × ℝ => shiftw Q (p.1 + p.2))
      (b := fun p : ℝ × ℝ => shiftw (ghsLarge y f) (p.1 + p.2))
      (fun j => continuous_shiftw hQ0 (continuous_fst.add continuous_snd) j)
      (fun j => continuous_shiftw (ghsLarge_zero y f) (continuous_fst.add continuous_snd) j) k
  have h2 : ∀ k : ℕ, Continuous fun p : ℝ × ℝ =>
      LSeries.convolution (shiftw P p.1)
        (LSeries.convolution (shiftw Q (p.1 + p.2)) (shiftw (ghsLarge y f) (p.1 + p.2))) k :=
    fun k => continuous_conv (a := fun p : ℝ × ℝ => shiftw P p.1)
      (b := fun p : ℝ × ℝ => LSeries.convolution (shiftw Q (p.1 + p.2))
        (shiftw (ghsLarge y f) (p.1 + p.2)))
      (fun j => continuous_shiftw hP0 continuous_fst j) h3 k
  exact continuous_conv (a := fun _ : ℝ × ℝ => ghsSmall y f)
    (b := fun p : ℝ × ℝ => LSeries.convolution (shiftw P p.1)
      (LSeries.convolution (shiftw Q (p.1 + p.2)) (shiftw (ghsLarge y f) (p.1 + p.2))))
    (fun _ => continuous_const) h2 n

private lemma continuous_series {X : Type*} [TopologicalSpace X] {g : ℕ → ℂ} {G : ℕ → ℝ}
    (hg : ∀ n, ‖g n‖ ≤ G n) (hg0 : g 0 = 0) {c : ℝ}
    (hG : Summable fun n : ℕ => G n * (n : ℝ) ^ (-c)) {w : X → ℂ} (hw : Continuous w)
    (hre : ∀ p, c ≤ (w p).re) : Continuous fun p => ∑' n : ℕ, g n * (n : ℂ) ^ (-(w p)) := by
  refine continuous_tsum (fun n => ?_) hG fun n p => norm_term_le_rpow hg hg0 (hre p) n
  by_cases hn : n = 0
  · subst hn
    simp only [hg0, zero_mul]
    exact continuous_const
  · exact continuous_const.mul (hw.neg.const_cpow (Or.inl (Nat.cast_ne_zero.2 hn)))

private lemma continuous_ghsS_line {y : ℝ} {f : ℕ → ℂ} (hb : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1)
    {c : ℝ} (hc : 0 < c) :
    Continuous fun t : ℝ => ghsS y f ((c : ℂ) + (t : ℂ) * Complex.I) := by
  unfold ghsS
  refine continuous_finset_prod _ fun p hp => ?_
  have hpp : p.Prime := (Finset.mem_filter.1 hp).2
  refine Continuous.inv₀ ?_ fun t => ?_
  · refine continuous_const.sub (continuous_const.mul ?_)
    exact ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).neg).const_cpow
      (Or.inl (Nat.cast_ne_zero.2 hpp.ne_zero))
  · intro h
    have hlt := norm_ghsFactor_lt_one hb hpp (s := (c : ℂ) + (t : ℂ) * Complex.I)
      (by simpa using hc)
    rw [← sub_eq_zero.1 h, norm_one] at hlt
    exact lt_irrefl 1 hlt

private lemma continuous_Vfun {y : ℝ} {f P Q : ℕ → ℂ} (hb : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1)
    (hP : ∀ n, ‖P n‖ ≤ ArithmeticFunction.vonMangoldt n)
    (hQ : ∀ n, ‖Q n‖ ≤ ArithmeticFunction.vonMangoldt n) {c : ℝ} (hc : 1 < c) :
    Continuous fun p : ℝ × ℝ × ℝ =>
      Vfun y f P Q (max p.1 0) (max p.2.1 0) ((c : ℂ) + (p.2.2 : ℂ) * Complex.I) := by
  have hline : Continuous fun p : ℝ × ℝ × ℝ => (c : ℂ) + (p.2.2 : ℂ) * Complex.I :=
    continuous_const.add ((Complex.continuous_ofReal.comp
      (continuous_snd.comp continuous_snd)).mul continuous_const)
  have hα : Continuous fun p : ℝ × ℝ × ℝ => ((max p.1 0 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_fst.max continuous_const)
  have hβ : Continuous fun p : ℝ × ℝ × ℝ => ((max p.2.1 0 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ((continuous_fst.comp continuous_snd).max continuous_const)
  have hre1 : ∀ p : ℝ × ℝ × ℝ,
      c ≤ ((c : ℂ) + (p.2.2 : ℂ) * Complex.I + ((max p.1 0 : ℝ) : ℂ)).re := by
    intro p
    simp
  have hre2 : ∀ p : ℝ × ℝ × ℝ,
      c ≤ ((c : ℂ) + (p.2.2 : ℂ) * Complex.I + ((max p.1 0 : ℝ) : ℂ)
        + ((max p.2.1 0 : ℝ) : ℂ)).re := by
    intro p
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_self, add_zero]
    have h1 := le_max_right p.1 0
    have h2 := le_max_right p.2.1 0
    linarith
  have hone : Summable fun n : ℕ => (1 : ℝ) * (n : ℝ) ^ (-c) := by
    simp only [one_mul]
    exact Real.summable_nat_rpow.2 (by linarith)
  unfold Vfun ghsL
  refine ((continuous_ghsS_line hb (zero_lt_one.trans hc)).comp
    (continuous_snd.comp continuous_snd)).mul (Continuous.mul ?_ (Continuous.mul ?_ ?_))
  · exact continuous_series hP (zero_of_norm_le_vonMangoldt hP)
      (summable_vonMangoldt_rpow hc) (hline.add hα) hre1
  · exact continuous_series hQ (zero_of_norm_le_vonMangoldt hQ)
      (summable_vonMangoldt_rpow hc) ((hline.add hα).add hβ) hre2
  · exact continuous_series (G := fun _ => 1) (ghsLarge_norm_le_one hb) (ghsLarge_zero y f)
      hone ((hline.add hα).add hβ) hre2

private lemma swap_intervals {F : ℝ → ℝ → ℂ} (hF : Continuous (Function.uncurry F))
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    ∫ u in a..b, ∫ v in c..d, F u v = ∫ v in c..d, ∫ u in a..b, F u v := by
  simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  refine integral_integral_swap ?_
  rw [Measure.prod_restrict]
  exact (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)

/-- The Dirichlet series of the integrated coefficients. -/
private lemma hasSum_hco {y : ℝ} {f P Q : ℕ → ℂ} (hy : 10 ≤ y)
    (hf : IsCompletelyMultiplicative f) (hb : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1)
    (hP : ∀ n, ‖P n‖ ≤ ArithmeticFunction.vonMangoldt n)
    (hQ : ∀ n, ‖Q n‖ ≤ ArithmeticFunction.vonMangoldt n) {w : ℂ} (hw : 1 < w.re) :
    HasSum (fun n : ℕ => hco y f P Q n * (n : ℂ) ^ (-w))
      (∫ α in (0 : ℝ)..(1 / Real.log y), ∫ β in (0 : ℝ)..(2 / Real.log y),
        Vfun y f P Q α β w) := by
  have hlog : 0 < Real.log y := Real.log_pos (by linarith)
  have h1η : (0 : ℝ) ≤ 1 / Real.log y := by positivity
  have h2η : (0 : ℝ) ≤ 2 / Real.log y := by positivity
  set M : ℕ → ℝ := fun n => majorant y f n * (n : ℝ) ^ (-w.re) with hM
  have hMs : Summable M := summable_majorant hf hb hw
  have hterm : ∀ α β : ℝ, 0 ≤ α → 0 ≤ β → ∀ n : ℕ,
      ‖coef y f P Q α β n * (n : ℂ) ^ (-w)‖ ≤ M n := by
    intro α β hα hβ n
    by_cases hn : n = 0
    · subst hn
      rw [coef_zero, zero_mul, norm_zero]
      simp [hM, majorant_zero]
    · rw [norm_mul, norm_natCast_cpow hn, Complex.neg_re]
      exact mul_le_mul_of_nonneg_right (norm_coef_le hb hP hQ hα hβ n)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hcont : ∀ n : ℕ, Continuous fun p : ℝ × ℝ => coef y f P Q p.1 p.2 n * (n : ℂ) ^ (-w) :=
    fun n => (continuous_coef (zero_of_norm_le_vonMangoldt hP)
      (zero_of_norm_le_vonMangoldt hQ) n).mul continuous_const
  have hinner : ∀ α : ℝ, 0 ≤ α →
      HasSum (fun n : ℕ => ∫ β in (0 : ℝ)..(2 / Real.log y), coef y f P Q α β n * (n : ℂ) ^ (-w))
        (∫ β in (0 : ℝ)..(2 / Real.log y), Vfun y f P Q α β w) := by
    intro α hα
    refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun n _ => M n)
      (fun n => ?_) (fun n => ?_) ?_ intervalIntegrable_const ?_
    · exact ((hcont n).comp (continuous_const.prod_mk continuous_id)).aestronglyMeasurable
    · refine Eventually.of_forall fun β hβ => ?_
      rw [Set.uIoc_of_le h2η] at hβ
      exact hterm α β hα hβ.1.le n
    · exact Eventually.of_forall fun _ _ => hMs
    · refine Eventually.of_forall fun β hβ => ?_
      rw [Set.uIoc_of_le h2η] at hβ
      exact coef_hasSum hf hb hP hQ hα hβ.1.le hw
  have houter : HasSum (fun n : ℕ => ∫ α in (0 : ℝ)..(1 / Real.log y),
        ∫ β in (0 : ℝ)..(2 / Real.log y), coef y f P Q α β n * (n : ℂ) ^ (-w))
      (∫ α in (0 : ℝ)..(1 / Real.log y), ∫ β in (0 : ℝ)..(2 / Real.log y),
        Vfun y f P Q α β w) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ => M n * |2 / Real.log y - 0|)
      (fun n => ?_) (fun n => ?_) ?_ intervalIntegrable_const ?_
    · exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun α β => coef y f P Q α β n * (n : ℂ) ^ (-w)) (hcont n) 0
        (2 / Real.log y)).aestronglyMeasurable
    · refine Eventually.of_forall fun α hα => ?_
      rw [Set.uIoc_of_le h1η] at hα
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun β hβ => ?_
      rw [Set.uIoc_of_le h2η] at hβ
      exact hterm α β hα.1.le hβ.1.le n
    · exact Eventually.of_forall fun _ _ => hMs.mul_right _
    · refine Eventually.of_forall fun α hα => ?_
      rw [Set.uIoc_of_le h1η] at hα
      exact hinner α hα.1.le
  refine houter.congr_fun fun n => ?_
  unfold hco
  rw [← intervalIntegral.integral_mul_const]
  exact intervalIntegral.integral_congr fun α _ => (intervalIntegral.integral_mul_const _ _).symm

private lemma summable_hco {y : ℝ} {f P Q : ℕ → ℂ} (hy : 10 ≤ y)
    (hf : IsCompletelyMultiplicative f) (hb : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1)
    (hP : ∀ n, ‖P n‖ ≤ ArithmeticFunction.vonMangoldt n)
    (hQ : ∀ n, ‖Q n‖ ≤ ArithmeticFunction.vonMangoldt n) {c : ℝ} (hc : 1 < c) :
    Summable (fun n : ℕ => ‖hco y f P Q n‖ * (n : ℝ) ^ (-c)) := by
  have hlog : 0 < Real.log y := Real.log_pos (by linarith)
  have h1η : (0 : ℝ) ≤ 1 / Real.log y := by positivity
  have h2η : (0 : ℝ) ≤ 2 / Real.log y := by positivity
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    (fun n => ?_) (((summable_majorant (y := y) hf hb hc).mul_left
      (|2 / Real.log y - 0| * |1 / Real.log y - 0|)))
  have h : ‖hco y f P Q n‖
      ≤ majorant y f n * |2 / Real.log y - 0| * |1 / Real.log y - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun α hα => ?_
    rw [Set.uIoc_of_le h1η] at hα
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun β hβ => ?_
    rw [Set.uIoc_of_le h2η] at hβ
    exact norm_coef_le hb hP hQ hα.1.le hβ.1.le n
  refine le_trans (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    (le_of_eq ?_)
  ring

set_option maxHeartbeats 1000000 in
/-- The triple integral tends to the partial sum of the integrated coefficients. -/
private lemma tendsto_triple {y x c : ℝ} {f P Q : ℕ → ℂ} (hy : 10 ≤ y) (hx : 2 < x)
    (hxf : (⌊x⌋₊ : ℝ) ≠ x) (hc : 1 < c)
    (hf : IsCompletelyMultiplicative f) (hb : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1)
    (hP : ∀ n, ‖P n‖ ≤ ArithmeticFunction.vonMangoldt n)
    (hQ : ∀ n, ‖Q n‖ ≤ ArithmeticFunction.vonMangoldt n) :
    Tendsto (fun U : ℝ => (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        ∫ α in (0 : ℝ)..(1 / Real.log y),
          ∫ β in (0 : ℝ)..(2 / Real.log y),
            ∫ t in (-U)..U,
              Vfun y f P Q α β ((c : ℂ) + (t : ℂ) * Complex.I) *
                (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) / ((c : ℂ) + (t : ℂ) * Complex.I) *
                Complex.I)
      atTop (𝓝 (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, hco y f P Q n)) := by
  have hlog : 0 < Real.log y := Real.log_pos (by linarith)
  have h1η : (0 : ℝ) ≤ 1 / Real.log y := by positivity
  have h2η : (0 : ℝ) ≤ 2 / Real.log y := by positivity
  have hxn : ∀ n : ℕ, (n : ℝ) ≠ x := by
    intro n hn
    apply hxf
    rw [← hn, Nat.floor_natCast]
  obtain ⟨C, _, hper⟩ := ghsQuantitativePerron
  refine (hper (hco y f P Q) c x (by linarith) (by linarith) hxn
    (summable_hco hy hf hb hP hQ hc)).2.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with U hU
  have hU' : -U ≤ U := by linarith
  congr 1
  obtain ⟨W, hW⟩ : ∃ W : ℝ → ℝ → ℝ → ℂ, W = fun (α β t : ℝ) =>
      Vfun y f P Q (max α 0) (max β 0) ((c : ℂ) + (t : ℂ) * Complex.I) *
        (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) / ((c : ℂ) + (t : ℂ) * Complex.I) *
        Complex.I := ⟨_, rfl⟩
  have hWc : Continuous fun p : ℝ × ℝ × ℝ => W p.1 p.2.1 p.2.2 := by
    simp only [hW]
    have hline : Continuous fun p : ℝ × ℝ × ℝ => (c : ℂ) + (p.2.2 : ℂ) * Complex.I :=
      continuous_const.add ((Complex.continuous_ofReal.comp
        (continuous_snd.comp continuous_snd)).mul continuous_const)
    have hne : ∀ p : ℝ × ℝ × ℝ, (c : ℂ) + (p.2.2 : ℂ) * Complex.I ≠ 0 := by
      intro p h
      have := congrArg Complex.re h
      simp at this
      linarith
    exact (((continuous_Vfun hb hP hQ hc).mul
      (hline.const_cpow (Or.inl (by exact_mod_cast (by linarith : x ≠ 0))))).div
      hline hne).mul continuous_const
  have hmax : ∀ α ∈ Set.uIcc 0 (1 / Real.log y), ∀ β ∈ Set.uIcc 0 (2 / Real.log y),
      ∀ t : ℝ, W α β t = Vfun y f P Q α β ((c : ℂ) + (t : ℂ) * Complex.I) *
        (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) / ((c : ℂ) + (t : ℂ) * Complex.I) *
        Complex.I := by
    intro α hα β hβ t
    rw [Set.uIcc_of_le h1η] at hα
    rw [Set.uIcc_of_le h2η] at hβ
    simp only [hW, max_eq_left hα.1, max_eq_left hβ.1]
  have hR : (∫ α in (0 : ℝ)..(1 / Real.log y), ∫ β in (0 : ℝ)..(2 / Real.log y),
      ∫ t in (-U)..U,
        Vfun y f P Q α β ((c : ℂ) + (t : ℂ) * Complex.I) *
          (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) / ((c : ℂ) + (t : ℂ) * Complex.I) *
          Complex.I)
      = ∫ α in (0 : ℝ)..(1 / Real.log y), ∫ β in (0 : ℝ)..(2 / Real.log y),
          ∫ t in (-U)..U, W α β t := by
    refine intervalIntegral.integral_congr fun α hα => ?_
    refine intervalIntegral.integral_congr fun β hβ => ?_
    exact intervalIntegral.integral_congr fun t _ => (hmax α hα β hβ t).symm
  have hswap1 : (∫ α in (0 : ℝ)..(1 / Real.log y), ∫ β in (0 : ℝ)..(2 / Real.log y),
        ∫ t in (-U)..U, W α β t)
      = ∫ α in (0 : ℝ)..(1 / Real.log y), ∫ t in (-U)..U,
          ∫ β in (0 : ℝ)..(2 / Real.log y), W α β t := by
    refine intervalIntegral.integral_congr fun α _ => ?_
    exact swap_intervals (F := fun β t => W α β t)
      (hWc.comp (continuous_const.prod_mk (continuous_fst.prod_mk continuous_snd))) h2η hU'
  have hinnerc : Continuous (Function.uncurry fun α t : ℝ =>
      ∫ β in (0 : ℝ)..(2 / Real.log y), W α β t) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : ℝ × ℝ) (β : ℝ) => W p.1 β p.2) ?_ 0 (2 / Real.log y)
    exact hWc.comp ((continuous_fst.comp continuous_fst).prod_mk
      (continuous_snd.prod_mk (continuous_snd.comp continuous_fst)))
  have hswap2 := swap_intervals (F := fun α t : ℝ => ∫ β in (0 : ℝ)..(2 / Real.log y), W α β t)
    hinnerc h1η hU'
  rw [hR, hswap1, hswap2]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have hw : 1 < ((c : ℂ) + (t : ℂ) * Complex.I).re := by simpa using hc
  have hsum : ghsDirSeries (hco y f P Q) ((c : ℂ) + (t : ℂ) * Complex.I)
      = ∫ α in (0 : ℝ)..(1 / Real.log y), ∫ β in (0 : ℝ)..(2 / Real.log y),
          Vfun y f P Q α β ((c : ℂ) + (t : ℂ) * Complex.I) :=
    (hasSum_hco hy hf hb hP hQ hw).tsum_eq
  simp only [hsum, ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun α hα => ?_
  exact intervalIntegral.integral_congr fun β hβ => (hmax α hα β hβ t).symm

/-! ### The coefficients for `Λ_ℓ` -/

private lemma conv_lambda_large {y : ℝ} {f : ℕ → ℂ} (hf : IsCompletelyMultiplicative f)
    (γ : ℝ) {K : ℕ} (hK : K ≠ 0) :
    LSeries.convolution (shiftw (lambdaEll y f) γ) (shiftw (ghsLarge y f) γ) K
      = ghsLarge y f K * (Complex.log (K : ℂ) * (K : ℂ) ^ (-(γ : ℂ))) := by
  have hterm : ∀ b ∈ K.divisors,
      shiftw (lambdaEll y f) γ b * shiftw (ghsLarge y f) γ (K / b)
        = lambdaEll y f b * ghsLarge y f (K / b) * (K : ℂ) ^ (-(γ : ℂ)) := by
    intro b hb
    have hdvd : b ∣ K := (Nat.mem_divisors.1 hb).1
    have hmul : (K : ℂ) ^ (-(γ : ℂ))
        = (b : ℂ) ^ (-(γ : ℂ)) * ((K / b : ℕ) : ℂ) ^ (-(γ : ℂ)) := by
      rw [← Complex.natCast_mul_natCast_cpow, ← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
    unfold shiftw
    rw [hmul]
    ring
  have hflip : ∑ b ∈ K.divisors, lambdaEll y f b * ghsLarge y f (K / b)
      = ghsLarge y f K * Complex.log (K : ℂ) := by
    rw [← ghsLarge_lambdaEll_convolution hf (Nat.one_le_iff_ne_zero.2 hK),
      ← Nat.sum_div_divisors K (fun d => ghsLarge y f d * lambdaEll y f (K / d))]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [Nat.div_div_self (Nat.mem_divisors.1 hb).1 hK, mul_comm]
  rw [LSeries_convolution_apply, Finset.sum_congr rfl hterm, ← Finset.sum_mul, hflip, mul_assoc]

private lemma integral_log_cpow {K : ℕ} (hK : K ≠ 0) (α B : ℝ) :
    ∫ β in (0 : ℝ)..B, Complex.log (K : ℂ) * (K : ℂ) ^ (-((α + β : ℝ) : ℂ))
      = (K : ℂ) ^ (-(α : ℂ)) - (K : ℂ) ^ (-((α + B : ℝ) : ℂ)) := by
  have hpow : ∀ γ : ℝ, (K : ℂ) ^ (-(γ : ℂ)) = Complex.exp (-(Complex.log (K : ℂ) * γ)) := by
    intro γ
    rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.2 hK), mul_neg]
  simp only [hpow]
  have hderiv : ∀ β ∈ Set.uIcc 0 B,
      HasDerivAt (fun β : ℝ => -Complex.exp (-(Complex.log (K : ℂ) * ((α + β : ℝ) : ℂ))))
        (Complex.log (K : ℂ) * Complex.exp (-(Complex.log (K : ℂ) * ((α + β : ℝ) : ℂ)))) β := by
    intro β _
    have h1 : HasDerivAt (fun β : ℝ => ((α + β : ℝ) : ℂ)) 1 β := by
      simpa using ((hasDerivAt_id β).const_add α).ofReal_comp
    have h2 := ((h1.const_mul (Complex.log (K : ℂ))).neg.cexp).neg
    refine h2.congr_deriv ?_
    ring
  have hint : IntervalIntegrable
      (fun β : ℝ => Complex.log (K : ℂ) *
        Complex.exp (-(Complex.log (K : ℂ) * ((α + β : ℝ) : ℂ)))) volume 0 B :=
    (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.add continuous_id))).neg)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, add_zero]
  ring

private def termAn (y : ℝ) (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ m ∈ n.divisors,
    ghsSmall y f m *
      (ghsLarge y f (n / m) * (((n / m : ℕ) : ℂ) ^ (-((1 / Real.log y : ℝ) : ℂ))))

private def termBn (y : ℝ) (f : ℕ → ℂ) (α : ℝ) (n : ℕ) : ℂ :=
  ∑ m ∈ n.divisors,
    ∑ k ∈ (n / m).divisors,
      ghsSmall y f m * lambdaEll y f k *
        (ghsLarge y f (n / m / k) *
          (((k : ℂ) ^ (-(α : ℂ))) *
            (((n / m / k : ℕ) : ℂ) ^ (-((2 / Real.log y : ℝ) + α : ℂ)))))

private lemma ghsTermA_eq (y x : ℝ) (f : ℕ → ℂ) :
    ghsTermA y x f = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, termAn y f n := rfl

private lemma ghsTermB_eq (y x : ℝ) (f : ℕ → ℂ) :
    ghsTermB y x f
      = ∫ α in (0 : ℝ)..(1 / Real.log y), ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, termBn y f α n := rfl

private lemma continuous_termBn (y : ℝ) (f : ℕ → ℂ) (n : ℕ) :
    Continuous fun α : ℝ => termBn y f α n := by
  unfold termBn
  refine continuous_finset_sum _ fun m hm => continuous_finset_sum _ fun k hk => ?_
  have hk0 : k ≠ 0 := (Nat.pos_of_mem_divisors hk).ne'
  have hM : n / m ≠ 0 := (Nat.mem_divisors.1 hk).2
  have hK : n / m / k ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hM) (Nat.mem_divisors.1 hk).1)
      (Nat.pos_of_ne_zero hk0)).ne'
  refine continuous_const.mul (continuous_const.mul (Continuous.mul ?_ ?_))
  · exact Complex.continuous_ofReal.neg.const_cpow (Or.inl (Nat.cast_ne_zero.2 hk0))
  · exact (continuous_const.add Complex.continuous_ofReal).neg.const_cpow
      (Or.inl (Nat.cast_ne_zero.2 hK))

private lemma integral_coef_beta {y : ℝ} {f : ℕ → ℂ} (hf : IsCompletelyMultiplicative f)
    (α : ℝ) (n : ℕ) :
    ∫ β in (0 : ℝ)..(2 / Real.log y), coef y f (lambdaEll y f) (lambdaEll y f) α β n
      = (∑ d ∈ n.divisors, ghsSmall y f d * (ghsLarge y f (n / d) *
          (Complex.log ((n / d : ℕ) : ℂ) * ((n / d : ℕ) : ℂ) ^ (-(α : ℂ)))))
        - termBn y f α n := by
  -- the inner convolution in closed form
  have hcoef : ∀ β : ℝ, coef y f (lambdaEll y f) (lambdaEll y f) α β n
      = ∑ d ∈ n.divisors, ghsSmall y f d *
          ∑ a ∈ (n / d).divisors, shiftw (lambdaEll y f) α a *
            (ghsLarge y f (n / d / a) * (Complex.log ((n / d / a : ℕ) : ℂ) *
              ((n / d / a : ℕ) : ℂ) ^ (-((α + β : ℝ) : ℂ)))) := by
    intro β
    unfold coef
    rw [LSeries_convolution_apply]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [LSeries_convolution_apply]
    congr 1
    refine Finset.sum_congr rfl fun a ha => ?_
    have hM : n / d ≠ 0 := (Nat.mem_divisors.1 ha).2
    have hK : n / d / a ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hM) (Nat.mem_divisors.1 ha).1)
        (Nat.pos_of_mem_divisors ha)).ne'
    rw [conv_lambda_large hf (α + β) hK]
  have hcontβ : ∀ K : ℕ, K ≠ 0 → Continuous fun β : ℝ =>
      Complex.log (K : ℂ) * (K : ℂ) ^ (-((α + β : ℝ) : ℂ)) := by
    intro K hK
    exact continuous_const.mul
      ((Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).neg.const_cpow
        (Or.inl (Nat.cast_ne_zero.2 hK)))
  have hKne : ∀ d ∈ n.divisors, ∀ a ∈ (n / d).divisors, n / d / a ≠ 0 := by
    intro d _ a ha
    have hM : n / d ≠ 0 := (Nat.mem_divisors.1 ha).2
    exact (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hM) (Nat.mem_divisors.1 ha).1)
      (Nat.pos_of_mem_divisors ha)).ne'
  have hint : ∫ β in (0 : ℝ)..(2 / Real.log y), coef y f (lambdaEll y f) (lambdaEll y f) α β n
      = ∑ d ∈ n.divisors, ghsSmall y f d *
          ∑ a ∈ (n / d).divisors, shiftw (lambdaEll y f) α a *
            (ghsLarge y f (n / d / a) * (((n / d / a : ℕ) : ℂ) ^ (-(α : ℂ))
              - ((n / d / a : ℕ) : ℂ) ^ (-((α + 2 / Real.log y : ℝ) : ℂ)))) := by
    simp only [hcoef]
    rw [intervalIntegral.integral_finset_sum]
    · refine Finset.sum_congr rfl fun d hd => ?_
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finset_sum]
      · congr 1
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          integral_log_cpow (hKne d hd a ha)]
      · intro a ha
        exact (continuous_const.mul (continuous_const.mul
          (hcontβ _ (hKne d hd a ha)))).intervalIntegrable _ _
    · intro d hd
      exact (continuous_const.mul (continuous_finset_sum _ fun a ha =>
        continuous_const.mul (continuous_const.mul
          (hcontβ _ (hKne d hd a ha))))).intervalIntegrable _ _
  rw [hint]
  unfold termBn
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases hM : n / d = 0
  · simp [hM]
  have hsplit : ∑ a ∈ (n / d).divisors, shiftw (lambdaEll y f) α a *
        (ghsLarge y f (n / d / a) * (((n / d / a : ℕ) : ℂ) ^ (-(α : ℂ))
          - ((n / d / a : ℕ) : ℂ) ^ (-((α + 2 / Real.log y : ℝ) : ℂ))))
      = LSeries.convolution (shiftw (lambdaEll y f) α) (shiftw (ghsLarge y f) α) (n / d)
        - ∑ a ∈ (n / d).divisors, lambdaEll y f a *
            (ghsLarge y f (n / d / a) * (((a : ℂ) ^ (-(α : ℂ))) *
              (((n / d / a : ℕ) : ℂ) ^ (-((2 / Real.log y : ℝ) + α : ℂ))))) := by
    rw [LSeries_convolution_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hexp : (((α + 2 / Real.log y : ℝ)) : ℂ) = ((2 / Real.log y : ℝ) : ℂ) + (α : ℂ) := by
      push_cast; ring
    rw [hexp]
    unfold shiftw
    ring
  rw [hsplit, conv_lambda_large hf α hM, mul_sub, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun a _ => by ring

private lemma hco_full {y : ℝ} {f : ℕ → ℂ} (hf : IsCompletelyMultiplicative f) {n : ℕ}
    (hn : 1 ≤ n) :
    hco y f (lambdaEll y f) (lambdaEll y f) n
      = f n - termAn y f n - ∫ α in (0 : ℝ)..(1 / Real.log y), termBn y f α n := by
  have hM : ∀ d ∈ n.divisors, n / d ≠ 0 := by
    intro d hd
    exact (Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.mem_divisors.1 hd).1)
      (Nat.pos_of_mem_divisors hd)).ne'
  have hcontα : ∀ d ∈ n.divisors, Continuous fun α : ℝ =>
      Complex.log ((n / d : ℕ) : ℂ) * ((n / d : ℕ) : ℂ) ^ (-(α : ℂ)) := by
    intro d hd
    exact continuous_const.mul (Complex.continuous_ofReal.neg.const_cpow
      (Or.inl (Nat.cast_ne_zero.2 (hM d hd))))
  have hmain : ∫ α in (0 : ℝ)..(1 / Real.log y),
      ∑ d ∈ n.divisors, ghsSmall y f d * (ghsLarge y f (n / d) *
        (Complex.log ((n / d : ℕ) : ℂ) * ((n / d : ℕ) : ℂ) ^ (-(α : ℂ))))
      = f n - termAn y f n := by
    have hone : ∀ d ∈ n.divisors,
        ∫ α in (0 : ℝ)..(1 / Real.log y),
          Complex.log ((n / d : ℕ) : ℂ) * ((n / d : ℕ) : ℂ) ^ (-(α : ℂ))
        = 1 - ((n / d : ℕ) : ℂ) ^ (-((1 / Real.log y : ℝ) : ℂ)) := by
      intro d hd
      have h := integral_log_cpow (hM d hd) 0 (1 / Real.log y)
      simp only [zero_add, Complex.ofReal_zero, neg_zero, Complex.cpow_zero] at h
      exact h
    rw [intervalIntegral.integral_finset_sum, ghs_convolution (y := y) hf hn]
    · unfold termAn
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hone d hd]
      ring
    · intro d hd
      exact (continuous_const.mul (continuous_const.mul (hcontα d hd))).intervalIntegrable _ _
  unfold hco
  simp only [integral_coef_beta hf]
  rw [intervalIntegral.integral_sub, hmain]
  · exact (continuous_finset_sum _ fun d hd => continuous_const.mul
      (continuous_const.mul (hcontα d hd))).intervalIntegrable _ _
  · exact (continuous_termBn y f n).intervalIntegrable _ _

private lemma sum_hco_full {y : ℝ} {f : ℕ → ℂ} (hf : IsCompletelyMultiplicative f) (x : ℝ) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, hco y f (lambdaEll y f) (lambdaEll y f) n
      = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n - ghsTermA y x f - ghsTermB y x f := by
  rw [ghsTermA_eq, ghsTermB_eq, intervalIntegral.integral_finset_sum
    (fun n _ => (continuous_termBn y f n).intervalIntegrable _ _),
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun n hn => hco_full hf (Finset.mem_Icc.1 hn).1

/-! ### The truncated weights -/

/-- `Λ_ℓ` restricted to the range of the sum `M_{y,x}`. -/
private def lambdaTr (y x : ℝ) (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun m : ℕ => y < (m : ℝ) ∧ (m : ℝ) < x / y)
  then lambdaEll y f n else 0

private lemma norm_lambdaTr_le {y x : ℝ} {f : ℕ → ℂ} (hf : IsCompletelyMultiplicative f)
    (hb : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) (n : ℕ) :
    ‖lambdaTr y x f n‖ ≤ ArithmeticFunction.vonMangoldt n := by
  unfold lambdaTr
  split_ifs
  · exact norm_lambdaEll_le_vonMangoldt hf hb n
  · rw [norm_zero]
    exact ArithmeticFunction.vonMangoldt_nonneg

private lemma tsum_lambdaTr (y x : ℝ) (f : ℕ → ℂ) (w : ℂ) :
    ∑' n : ℕ, lambdaTr y x f n * (n : ℂ) ^ (-w) = ghsLambdaSum y x f w := by
  unfold ghsLambdaSum
  rw [tsum_eq_sum (s := (Finset.Icc 1 ⌊x⌋₊).filter
    (fun m : ℕ => y < (m : ℝ) ∧ (m : ℝ) < x / y))]
  · refine Finset.sum_congr rfl fun n hn => ?_
    rw [lambdaTr, if_pos hn]
  · intro n hn
    rw [lambdaTr, if_neg hn, zero_mul]

private lemma lambdaTr_eq {y x : ℝ} {f : ℕ → ℂ} (hy : 0 < y) {a b N : ℕ}
    (ha : lambdaEll y f a ≠ 0) (hb : lambdaEll y f b ≠ 0) (hdvd : a * b ∣ N) (hN : N ≠ 0)
    (hNx : N ≤ ⌊x⌋₊) (hx : 0 ≤ x) :
    lambdaTr y x f a = lambdaEll y f a ∧ lambdaTr y x f b = lambdaEll y f b := by
  have hbig : ∀ k : ℕ, lambdaEll y f k ≠ 0 → y < (k : ℝ) ∧ 1 ≤ k := by
    intro k hk
    obtain ⟨p, j, hp, hj, hk', hyp⟩ := exists_prime_pow_of_lambdaEll_ne_zero hk
    have hpk : p ≤ k := by
      rw [hk']
      exact Nat.le_self_pow (by omega) p
    exact ⟨lt_of_lt_of_le hyp (by exact_mod_cast hpk), le_trans hp.one_le hpk⟩
  obtain ⟨hay, ha1⟩ := hbig a ha
  obtain ⟨hby, hb1⟩ := hbig b hb
  have hab : a * b ≤ ⌊x⌋₊ := le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hdvd) hNx
  have habx : (a : ℝ) * b ≤ x := by
    have h : ((a * b : ℕ) : ℝ) ≤ x := le_trans (by exact_mod_cast hab) (Nat.floor_le hx)
    exact_mod_cast h
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha1
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb1
  have hax : (a : ℝ) < x / y := by
    rw [lt_div_iff₀ hy]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hby ha0) habx
  have hbx : (b : ℝ) < x / y := by
    rw [lt_div_iff₀ hy]
    have h := mul_lt_mul_of_pos_left hay hb0
    rw [mul_comm (b : ℝ) a] at h
    exact lt_of_lt_of_le h habx
  have hmem : ∀ k : ℕ, 1 ≤ k → k ≤ a * b → y < (k : ℝ) → (k : ℝ) < x / y →
      lambdaTr y x f k = lambdaEll y f k := by
    intro k hk1 hk hky hkx
    rw [lambdaTr, if_pos]
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hk1, le_trans hk hab⟩, hky, hkx⟩
  exact ⟨hmem a ha1 (Nat.le_mul_of_pos_right a hb1) hay hax,
    hmem b hb1 (Nat.le_mul_of_pos_left b ha1) hby hbx⟩

private lemma coef_lambdaTr {y x : ℝ} {f : ℕ → ℂ} (hy : 0 < y) (hx : 0 ≤ x) (α β : ℝ) {n : ℕ}
    (hnx : n ≤ ⌊x⌋₊) :
    coef y f (lambdaTr y x f) (lambdaTr y x f) α β n
      = coef y f (lambdaEll y f) (lambdaEll y f) α β n := by
  unfold coef
  rw [LSeries_convolution_apply, LSeries_convolution_apply]
  refine Finset.sum_congr rfl fun d hd => ?_
  congr 1
  rw [LSeries_convolution_apply, LSeries_convolution_apply]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [LSeries_convolution_apply, LSeries_convolution_apply, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hM0 : n / d ≠ 0 := (Nat.mem_divisors.1 ha).2
  have hMn : n / d ≤ n := Nat.div_le_self _ _
  have habdvd : a * b ∣ n / d :=
    Nat.mul_dvd_of_dvd_div (Nat.mem_divisors.1 ha).1 (Nat.mem_divisors.1 hb).1
  have htr0 : ∀ k : ℕ, lambdaEll y f k = 0 → lambdaTr y x f k = 0 := by
    intro k hk
    unfold lambdaTr
    rw [hk, ite_self]
  by_cases ha0 : lambdaEll y f a = 0
  · simp [shiftw, ha0, htr0 a ha0]
  by_cases hb0 : lambdaEll y f b = 0
  · simp [shiftw, hb0, htr0 b hb0]
  obtain ⟨h1, h2⟩ := lambdaTr_eq hy ha0 hb0 habdvd hM0 (le_trans hMn hnx) hx
  unfold shiftw
  rw [h1, h2]

/-! ### Lemma 2.2 -/

private lemma integrand23_eq (y x : ℝ) (f : ℕ → ℂ) (α β : ℝ) (s : ℂ) :
    ghsIntegrand23 y x f α β s
      = Vfun y f (lambdaEll y f) (lambdaEll y f) α β s * (x : ℂ) ^ s / s := by
  have hneg : ∀ w : ℂ, ∑' n : ℕ, -lambdaEll y f n * (n : ℂ) ^ (-w)
      = -∑' n : ℕ, lambdaEll y f n * (n : ℂ) ^ (-w) := by
    intro w
    rw [← tsum_neg]
    exact tsum_congr fun n => neg_mul _ _
  unfold ghsIntegrand23 Vfun
  rw [hneg, hneg]
  ring

private lemma integrand23Trunc_eq (y x : ℝ) (f : ℕ → ℂ) (α β : ℝ) (s : ℂ) :
    ghsIntegrand23Trunc y x f α β s
      = Vfun y f (lambdaTr y x f) (lambdaTr y x f) α β s * (x : ℂ) ^ s / s := by
  unfold ghsIntegrand23Trunc Vfun
  rw [tsum_lambdaTr, tsum_lambdaTr]
  ring

/-- GHS Lemma 2.2 with the full `L'/L` series. -/
theorem ghsLemma22 : GHSLemma22Statement := by
  intro y x c f hy hx hxf hc hf hb
  have h := tendsto_triple hy hx hxf hc hf hb (norm_lambdaEll_le_vonMangoldt (y := y) hf hb)
    (norm_lambdaEll_le_vonMangoldt (y := y) hf hb)
  rw [sum_hco_full hf x] at h
  refine h.congr fun U => ?_
  unfold ghsInt23
  simp only [integrand23_eq]

/-- GHS Lemma 2.2 with the finite sums `M_{y,x}`. -/
theorem ghsLemma22_trunc : GHSLemma22TruncStatement := by
  intro y x c f hy hx hxf hc hf hb
  have h := tendsto_triple hy hx hxf hc hf hb (norm_lambdaTr_le (y := y) (x := x) hf hb)
    (norm_lambdaTr_le (y := y) (x := x) hf hb)
  have hsum : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, hco y f (lambdaTr y x f) (lambdaTr y x f) n
      = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n - ghsTermA y x f - ghsTermB y x f := by
    rw [← sum_hco_full hf x]
    refine Finset.sum_congr rfl fun n hn => ?_
    unfold hco
    refine intervalIntegral.integral_congr fun α _ => ?_
    refine intervalIntegral.integral_congr fun β _ => ?_
    exact coef_lambdaTr (by linarith) (by linarith) α β (Finset.mem_Icc.1 hn).2
  rw [hsum] at h
  refine h.congr fun U => ?_
  unfold ghsInt23Trunc
  simp only [integrand23Trunc_eq]

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound
