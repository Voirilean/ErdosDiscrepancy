import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.SieveDistance
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.CosineSegment
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.Equidistribution

/-!
# M02D6D: MRT Lemma A.4(ii) assembly (high-frequency pretentious distance lower bound)

Formalization of Lemma A.4(ii) of Matomäki–Radziwiłł–Tao, *An averaged form of Chowla's
conjecture* (`arXiv:1503.05121v3`, Appendix A, pp. 22–23), for complex `1`-bounded completely
multiplicative `f`, in the form needed by the high-frequency Halász estimate (`M02D6G`).

The proof combines:
* `sieve_distance` (`M02D6A`): multiplying by the prime-sieve indicator at most halves the
  pretentious prime distance;
* the elementary pointwise inequality
  `(1 - Re(f(p) p^{-it})) + (1 - Re(f(p) p^{-it₁})) ≥ 2 (1 - |cos (β log p)|)`, `β = (t - t₁)/2`;
* `cosine_segment` (`M02D6B`) for the moderate-shift case `|t - t₁| ≤ (log X)^20`;
* `large_shift_equidistribution` (`M02D6C`) for the large-shift case `|t - t₁| > (log X)^20`.
-/

noncomputable section

open scoped BigOperators Classical Real
open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.Defs

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-- MRT Lemma A.4(ii): if `t₁` minimizes `primeDist f · X` over `|u| ≤ X`, `|t| ≤ X`, and
either `primeDist f t₁ X ≥ (1/8) log log X` or `|t - t₁| > (log X)^{1/16}/2`, then the
sieve-weighted prime distance at `t` is at least `(1/6 - 1/(3π) - ε) log log X`. -/
def DistanceLowerBoundStatement : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ X_min : ℝ, 1 < X_min ∧
      ∀ (f : ℕ → ℂ), IsCompletelyMultiplicative f →
        (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) →
        ∀ (keepPrime : ℕ → Prop) (t₁ t X : ℝ),
          X_min ≤ X → |t₁| ≤ X → |t| ≤ X →
          (∀ u : ℝ, |u| ≤ X → primeDist f t₁ X ≤ primeDist f u X) →
          ((1 / 8 : ℝ) * Real.log (Real.log X) ≤ primeDist f t₁ X ∨
            Real.log X ^ ((1 : ℝ) / 16) / 2 < |t - t₁|) →
          (1 / 6 - 1 / (3 * Real.pi) - ε) * Real.log (Real.log X) ≤
            primeDist (fun n => f n * sieveFn keepPrime n) t X

/-- `exp (-i θ)`. -/
private noncomputable def expNeg (θ : ℝ) : ℂ :=
  Complex.exp ((-(θ : ℂ)) * Complex.I)

/-- `exp (i θ)`. -/
private noncomputable def expPos (θ : ℝ) : ℂ :=
  Complex.exp ((θ : ℂ) * Complex.I)

private lemma abs_cos_le_one (x : ℝ) : |Real.cos x| ≤ 1 :=
  abs_le.mpr ⟨Real.neg_one_le_cos x, Real.cos_le_one x⟩

private lemma norm_nat_cpow_neg_mul_I {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    ‖(n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ = 1 := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have e : (n : ℂ) = ((n : ℝ) : ℂ) := by simp
  rw [Complex.norm_eq_abs, e, Complex.abs_cpow_eq_rpow_re_of_pos hnpos]
  have hre : (-(t : ℂ) * Complex.I).re = 0 := by simp [Complex.mul_re]
  rw [hre, Real.rpow_zero]

private lemma nat_cpow_neg_mul_I_eq_expNeg {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    (n : ℂ) ^ (-(t : ℂ) * Complex.I) = expNeg (t * Real.log (n : ℝ)) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hnne : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  unfold expNeg
  rw [Complex.cpow_def_of_ne_zero hnne, ← Complex.ofReal_natCast,
    ← Complex.ofReal_log hnpos.le]
  congr 1
  push_cast
  ring

private lemma expPos_re (θ : ℝ) : (expPos θ).re = Real.cos θ := by
  unfold expPos
  rw [Complex.exp_re]
  simp [Complex.mul_re, Complex.mul_im]

private lemma expPos_im (θ : ℝ) : (expPos θ).im = Real.sin θ := by
  unfold expPos
  rw [Complex.exp_im]
  simp [Complex.mul_re, Complex.mul_im]

private lemma expNeg_re (θ : ℝ) : (expNeg θ).re = Real.cos θ := by
  unfold expNeg
  rw [Complex.exp_re]
  simp [Complex.mul_re, Complex.mul_im]

private lemma expNeg_im (θ : ℝ) : (expNeg θ).im = - Real.sin θ := by
  unfold expNeg
  rw [Complex.exp_im]
  simp [Complex.mul_re, Complex.mul_im]

private lemma re_exp_sum {z : ℂ} {θ : ℝ} :
    (z * expNeg θ).re + (z * expPos θ).re = 2 * z.re * Real.cos θ := by
  rw [Complex.mul_re, Complex.mul_re, expNeg_re, expNeg_im, expPos_re, expPos_im]
  ring

private lemma cosine_term_le {z : ℂ} (hz : ‖z‖ ≤ 1) (θ : ℝ) :
    2 * (1 - |Real.cos θ|) ≤
      (1 - (z * expNeg θ).re) + (1 - (z * expPos θ).re) := by
  have hrr : (1 - (z * expNeg θ).re) + (1 - (z * expPos θ).re)
      = 2 - 2 * z.re * Real.cos θ := by
    have := re_exp_sum (z := z) (θ := θ)
    linarith
  rw [hrr]
  have hzr : |z.re| ≤ 1 := by
    calc |z.re| ≤ Complex.abs z := Complex.abs_re_le_abs z
      _ = ‖z‖ := (Complex.norm_eq_abs z).symm
      _ ≤ 1 := hz
  have hprod : |z.re * Real.cos θ| ≤ |Real.cos θ| := by
    rw [abs_mul]
    calc |z.re| * |Real.cos θ| ≤ 1 * |Real.cos θ| :=
          mul_le_mul_of_nonneg_right hzr (abs_nonneg _)
      _ = |Real.cos θ| := one_mul _
  have hle := (abs_le.mp hprod).2
  linarith

private lemma term_identity_t (f : ℕ → ℂ) {p : ℕ} (hp : 1 ≤ p) (t₁ t : ℝ) :
    f p * (p : ℂ) ^ (-(t : ℂ) * Complex.I) =
      (f p * expNeg (((t + t₁) / 2) * Real.log (p : ℝ))) *
        expNeg (((t - t₁) / 2) * Real.log (p : ℝ)) := by
  rw [nat_cpow_neg_mul_I_eq_expNeg hp t]
  unfold expNeg
  rw [mul_assoc, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma term_identity_t1 (f : ℕ → ℂ) {p : ℕ} (hp : 1 ≤ p) (t₁ t : ℝ) :
    f p * (p : ℂ) ^ (-(t₁ : ℂ) * Complex.I) =
      (f p * expNeg (((t + t₁) / 2) * Real.log (p : ℝ))) *
        expPos (((t - t₁) / 2) * Real.log (p : ℝ)) := by
  rw [nat_cpow_neg_mul_I_eq_expNeg hp t₁]
  unfold expNeg expPos
  rw [mul_assoc, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma term_lower_bound {f : ℕ → ℂ}
    (hf1 : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) {p : ℕ} (hp : p.Prime) (t₁ t : ℝ) :
    2 * (1 - |Real.cos (((t - t₁) / 2) * Real.log (p : ℝ))|) ≤
      (1 - (f p * (p : ℂ) ^ (-(t : ℂ) * Complex.I)).re) +
        (1 - (f p * (p : ℂ) ^ (-(t₁ : ℂ) * Complex.I)).re) := by
  rw [term_identity_t f hp.one_le t₁ t, term_identity_t1 f hp.one_le t₁ t]
  have hz : ‖f p * expNeg (((t + t₁) / 2) * Real.log (p : ℝ))‖ ≤ 1 := by
    rw [norm_mul]
    have h1 : ‖expNeg (((t + t₁) / 2) * Real.log (p : ℝ))‖ = 1 := by
      unfold expNeg
      rw [Complex.norm_eq_abs, Complex.abs_exp]
      have hre : ((-(((((t + t₁) / 2) * Real.log (p : ℝ) : ℝ) : ℂ))) * Complex.I).re = 0 := by
        rw [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.neg_im, Complex.ofReal_im]
        ring
      rw [hre, Real.exp_zero]
    rw [h1, mul_one]
    exact hf1 p hp.one_le
  exact cosine_term_le hz (((t - t₁) / 2) * Real.log (p : ℝ))

/-- The key pointwise-average lower bound: minimality of `t₁` and the pointwise cosine
inequality imply `primeDist f t X ≥ ∑_{p ≤ X} (1 - |cos (β log p)|)/p`, `β = (t - t₁)/2`. -/
private lemma primeDist_ge_cos_sum {f : ℕ → ℂ}
    (hf1 : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) {t₁ t X : ℝ}
    (hmin : ∀ u : ℝ, |u| ≤ X → primeDist f t₁ X ≤ primeDist f u X)
    (ht : |t| ≤ X) :
    ∑ p ∈ (Finset.Icc 2 ⌊X⌋₊).filter Nat.Prime,
        (1 - |Real.cos (((t - t₁) / 2) * Real.log (p : ℝ))|) / (p : ℝ) ≤
      primeDist f t X := by
  classical
  have hmin' : primeDist f t₁ X ≤ primeDist f t X := hmin t ht
  have hsum :
      ∑ p ∈ (Finset.Icc 2 ⌊X⌋₊).filter Nat.Prime,
          2 * (1 - |Real.cos (((t - t₁) / 2) * Real.log (p : ℝ))|) / (p : ℝ)
        ≤ primeDist f t X + primeDist f t₁ X := by
    unfold primeDist
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    have hpP : p.Prime := (Finset.mem_filter.mp hp).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpP.pos
    have h := term_lower_bound hf1 hpP t₁ t
    have hdiv := div_le_div_of_nonneg_right h hp_pos.le
    calc 2 * (1 - |Real.cos (((t - t₁) / 2) * Real.log (p : ℝ))|) / (p : ℝ)
        = (2 * (1 - |Real.cos (((t - t₁) / 2) * Real.log (p : ℝ))|)) / (p : ℝ) := rfl
      _ ≤ ((1 - (f p * (p : ℂ) ^ (-(t : ℂ) * Complex.I)).re) +
            (1 - (f p * (p : ℂ) ^ (-(t₁ : ℂ) * Complex.I)).re)) / (p : ℝ) := hdiv
      _ = (1 - (f p * (p : ℂ) ^ (-(t : ℂ) * Complex.I)).re) / (p : ℝ) +
            (1 - (f p * (p : ℂ) ^ (-(t₁ : ℂ) * Complex.I)).re) / (p : ℝ) := by ring
  have hhalf : (1 / 2 : ℝ) * (primeDist f t X + primeDist f t₁ X) ≤ primeDist f t X := by
    linarith
  calc ∑ p ∈ (Finset.Icc 2 ⌊X⌋₊).filter Nat.Prime,
          (1 - |Real.cos (((t - t₁) / 2) * Real.log (p : ℝ))|) / (p : ℝ)
      = (1 / 2 : ℝ) * ∑ p ∈ (Finset.Icc 2 ⌊X⌋₊).filter Nat.Prime,
          2 * (1 - |Real.cos (((t - t₁) / 2) * Real.log (p : ℝ))|) / (p : ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        ring
    _ ≤ (1 / 2 : ℝ) * (primeDist f t X + primeDist f t₁ X) :=
        mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ primeDist f t X := hhalf

private lemma sum_Ioc_le_sum_Icc (β Y X : ℝ) :
    ∑ p ∈ (Finset.Ioc ⌊Y⌋₊ ⌊X⌋₊).filter Nat.Prime,
        (1 - |Real.cos (β * Real.log (p : ℝ))|) / (p : ℝ) ≤
      ∑ p ∈ (Finset.Icc 2 ⌊X⌋₊).filter Nat.Prime,
        (1 - |Real.cos (β * Real.log (p : ℝ))|) / (p : ℝ) := by
  classical
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hp ⊢
    obtain ⟨⟨-, h2⟩, hP⟩ := hp
    exact ⟨⟨hP.two_le, h2⟩, hP⟩
  · intro p hp _
    have hpP : p.Prime := (Finset.mem_filter.mp hp).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpP.pos
    apply div_nonneg _ hp_pos.le
    have hc := abs_cos_le_one (β * Real.log (p : ℝ))
    linarith

private lemma log_div_rpow {X r : ℝ} (hX : 1 < X) :
    Real.log (Real.log X / Real.log X ^ r) = (1 - r) * Real.log (Real.log X) := by
  have hlogX : 0 < Real.log X := Real.log_pos hX
  have hpow : 0 < Real.log X ^ r := Real.rpow_pos_of_pos hlogX r
  rw [Real.log_div hlogX.ne' hpow.ne', Real.log_rpow hlogX]
  ring

private lemma case_lower_bound {L ε ε' C : ℝ} (hL : 0 ≤ L)
    (hε' : 0 < ε') (hε'le : ε' ≤ ε / 4) (hC : C ≤ (ε / 4) * L) :
    (1 / 3 - 2 / (3 * Real.pi) - ε / 2) * L ≤
      (1 - 2 / Real.pi) * ((1 / 3 - ε') * L) - C := by
  have hpi := Real.pi_gt_three
  have hcoef1 : 1 - 2 / Real.pi ≤ 1 := by
    have h2 : 0 ≤ 2 / Real.pi := by positivity
    linarith
  have hstep1 : (1 - 2 / Real.pi) * ε' ≤ ε / 4 := by
    calc (1 - 2 / Real.pi) * ε' ≤ 1 * ε' :=
          mul_le_mul_of_nonneg_right hcoef1 hε'.le
      _ = ε' := one_mul _
      _ ≤ ε / 4 := hε'le
  have hdiff : (1 - 2 / Real.pi) * ((1 / 3 - ε') * L) - C
      - (1 / 3 - 2 / (3 * Real.pi) - ε / 2) * L
      = (ε / 2 - (1 - 2 / Real.pi) * ε') * L - C := by ring
  have hnonneg : 0 ≤ (ε / 2 - (1 - 2 / Real.pi) * ε') * L - C := by
    have hcoef : ε / 4 ≤ ε / 2 - (1 - 2 / Real.pi) * ε' := by linarith
    have h1 : (ε / 4) * L ≤ (ε / 2 - (1 - 2 / Real.pi) * ε') * L :=
      mul_le_mul_of_nonneg_right hcoef hL
    linarith
  linarith

theorem distance_lower_bound : DistanceLowerBoundStatement := by
  intro ε hε
  set ε' : ℝ := min (ε / 4) (1 / 100) with hε'def
  have hε'pos : 0 < ε' := by
    rw [hε'def]; exact lt_min (by linarith) (by norm_num)
  have hε'lt : ε' < 1 / 4 := by
    rw [hε'def]; exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hε'le : ε' ≤ ε / 4 := by
    rw [hε'def]; exact min_le_left _ _
  obtain ⟨C_c, X_c, hcos⟩ := cosine_segment
  obtain ⟨C_l, X_l, hC_l_pos, hX_l_gt, hls⟩ :=
    large_shift_equidistribution ε' hε'pos hε'lt
  set C : ℝ := max C_c C_l with hCdef
  have hCpos : 0 < C := lt_of_lt_of_le hC_l_pos (le_max_right _ _)
  have hCc_le : C_c ≤ C := le_max_left _ _
  have hCl_le : C_l ≤ C := le_max_right _ _
  have hCnn : 0 ≤ C := hCpos.le
  set A : ℝ := max 1 (4 * C / ε) with hAdef
  have hA1 : 1 ≤ A := le_max_left _ _
  have hA2 : 4 * C / ε ≤ A := le_max_right _ _
  refine ⟨max (max X_c X_l) (Real.exp (Real.exp A)), ?_, ?_⟩
  · have h1 : X_l ≤ max (max X_c X_l) (Real.exp (Real.exp A)) :=
      le_trans (le_max_right _ _) (le_max_left _ _)
    linarith
  · intro f hf hf1 keepPrime t₁ t X hX ht₁ ht hmin hbranch
    have hX_Xc : X_c ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
    have hX_Xl : X_l ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
    have hX_exp : Real.exp (Real.exp A) ≤ X := le_trans (le_max_right _ _) hX
    have hX_gt1 : 1 < X := by
      have hle : X_l ≤ X := hX_Xl
      linarith
    have hlogX_pos : 0 < Real.log X := Real.log_pos hX_gt1
    have hlogA : Real.exp A ≤ Real.log X := by
      have h := Real.log_le_log (Real.exp_pos (Real.exp A)) hX_exp
      rwa [Real.log_exp] at h
    have hloglogA : A ≤ Real.log (Real.log X) := by
      have h := Real.log_le_log (Real.exp_pos A) hlogA
      rwa [Real.log_exp] at h
    have hLnn : 0 ≤ Real.log (Real.log X) := by linarith
    have hCbig : C ≤ (ε / 4) * Real.log (Real.log X) := by
      have h1 : 4 * C / ε ≤ Real.log (Real.log X) := le_trans hA2 hloglogA
      have hεne : ε ≠ 0 := ne_of_gt hε
      have h2 : (ε / 4) * (4 * C / ε) = C := by field_simp; ring
      have h3 : (ε / 4) * (4 * C / ε) ≤ (ε / 4) * Real.log (Real.log X) :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
      rwa [h2] at h3
    rcases hbranch with hfirst | hsecond
    · -- Branch 1: `primeDist f t₁ X ≥ (1/8) log log X`
      have hpd1 : (1 / 8 : ℝ) * Real.log (Real.log X) ≤ primeDist f t X :=
        le_trans hfirst (hmin t ht)
      have hsieve := sieve_distance f hf hf1 keepPrime t X (by linarith)
      have hcoef : (1 / 6 - 1 / (3 * Real.pi) - ε) ≤ 1 / 16 := by
        have hpi : Real.pi < 3.15 := Real.pi_lt_d2
        have h48 : (5 : ℝ) / 48 ≤ 1 / (3 * Real.pi) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          nlinarith
        linarith
      have h16 : (1 / 16 : ℝ) * Real.log (Real.log X) ≤
          primeDist (fun n => f n * sieveFn keepPrime n) t X := by
        calc (1 / 16 : ℝ) * Real.log (Real.log X)
            = (1 / 2 : ℝ) * ((1 / 8 : ℝ) * Real.log (Real.log X)) := by ring
          _ ≤ (1 / 2 : ℝ) * primeDist f t X :=
              mul_le_mul_of_nonneg_left hpd1 (by norm_num)
          _ ≤ primeDist (fun n => f n * sieveFn keepPrime n) t X := hsieve
      have := mul_le_mul_of_nonneg_right hcoef hLnn
      linarith
    · -- Branch 2: `|t - t₁| > (log X)^{1/16}/2`
      have hseg : (1 / 3 - 2 / (3 * Real.pi) - ε / 2) * Real.log (Real.log X) ≤
          ∑ p ∈ (Finset.Ioc ⌊Real.exp (Real.log X ^ ((2 : ℝ) / 3 + ε'))⌋₊ ⌊X⌋₊).filter Nat.Prime,
            (1 - |Real.cos (((t - t₁) / 2) * Real.log (p : ℝ))|) / (p : ℝ) := by
        by_cases hle : |t - t₁| ≤ Real.log X ^ (20 : ℝ)
        · -- Moderate shift: apply `cosine_segment`
          have hβlo : Real.log X ^ ((1 : ℝ) / 16) / 4 ≤ |(t - t₁) / 2| := by
            have habs : |(t - t₁) / 2| = |t - t₁| / 2 := by rw [abs_div]; norm_num
            rw [habs]; linarith
          have hleN : |t - t₁| ≤ Real.log X ^ (20 : ℕ) := by
            rwa [show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hle
          have hβhi : |(t - t₁) / 2| ≤ Real.log X ^ (20 : ℕ) / 2 := by
            have habs : |(t - t₁) / 2| = |t - t₁| / 2 := by rw [abs_div]; norm_num
            rw [habs]
            exact div_le_div_of_nonneg_right hleN (by norm_num)
          have hc := hcos ε' X ((t - t₁) / 2) hε'pos hε'lt hX_Xc hβlo hβhi
          rw [log_div_rpow (X := X) (r := 2 / 3 + ε') hX_gt1] at hc
          have hc' : (1 - 2 / Real.pi) *
                ((1 - (2 / 3 + ε')) * Real.log (Real.log X)) - C ≤
              ∑ p ∈ (Finset.Ioc ⌊Real.exp (Real.log X ^ ((2 : ℝ) / 3 + ε'))⌋₊ ⌊X⌋₊).filter
                Nat.Prime,
                (1 - |Real.cos (((t - t₁) / 2) * Real.log (p : ℝ))|) / (p : ℝ) := by
            linarith
          rw [show (1 : ℝ) - (2 / 3 + ε') = 1 / 3 - ε' by ring] at hc'
          exact le_trans (case_lower_bound hLnn hε'pos hε'le hCbig) hc'
        · -- Large shift: apply `large_shift_equidistribution`
          push_neg at hle
          have hαle : |t - t₁| ≤ 2 * X := by
            calc |t - t₁| ≤ |t| + |t₁| := abs_sub _ _
              _ ≤ X + X := add_le_add ht ht₁
              _ = 2 * X := by ring
          have hc := hls X (t - t₁) hX_Xl hle hαle
          have hsum_eq :
              ∑ p ∈ (Finset.Ioc ⌊Real.exp (Real.log X ^ ((2 : ℝ) / 3 + ε'))⌋₊ ⌊X⌋₊).filter
                Nat.Prime,
                (1 - |Real.cos ((t - t₁) * Real.log (p : ℝ) / 2)|) / (p : ℝ)
              = ∑ p ∈ (Finset.Ioc ⌊Real.exp (Real.log X ^ ((2 : ℝ) / 3 + ε'))⌋₊ ⌊X⌋₊).filter
                Nat.Prime,
                (1 - |Real.cos (((t - t₁) / 2) * Real.log (p : ℝ))|) / (p : ℝ) := by
            apply Finset.sum_congr rfl
            intro p _
            have harg : (t - t₁) * Real.log (p : ℝ) / 2 =
                ((t - t₁) / 2) * Real.log (p : ℝ) := by ring
            rw [harg]
          rw [hsum_eq] at hc
          rw [log_div_rpow (X := X) (r := 2 / 3 + ε') hX_gt1] at hc
          have hc' : (1 - 2 / Real.pi) *
                ((1 - (2 / 3 + ε')) * Real.log (Real.log X)) - C ≤
              ∑ p ∈ (Finset.Ioc ⌊Real.exp (Real.log X ^ ((2 : ℝ) / 3 + ε'))⌋₊ ⌊X⌋₊).filter
                Nat.Prime,
                (1 - |Real.cos (((t - t₁) / 2) * Real.log (p : ℝ))|) / (p : ℝ) := by
            linarith
          rw [show (1 : ℝ) - (2 / 3 + ε') = 1 / 3 - ε' by ring] at hc'
          exact le_trans (case_lower_bound hLnn hε'pos hε'le hCbig) hc'
      have hpd_ge_seg :
          ∑ p ∈ (Finset.Ioc ⌊Real.exp (Real.log X ^ ((2 : ℝ) / 3 + ε'))⌋₊ ⌊X⌋₊).filter Nat.Prime,
            (1 - |Real.cos (((t - t₁) / 2) * Real.log (p : ℝ))|) / (p : ℝ) ≤
          primeDist f t X := by
        refine le_trans ?_ (primeDist_ge_cos_sum (f := f) hf1 (t₁ := t₁) (t := t) (X := X)
          hmin ht)
        exact sum_Ioc_le_sum_Icc (((t - t₁) / 2))
          (Real.exp (Real.log X ^ ((2 : ℝ) / 3 + ε'))) X
      have hpd_ge : (1 / 3 - 2 / (3 * Real.pi) - ε / 2) * Real.log (Real.log X) ≤
          primeDist f t X := le_trans hseg hpd_ge_seg
      have hsieve := sieve_distance f hf hf1 keepPrime t X (by linarith)
      have hhalf : (1 / 6 - 1 / (3 * Real.pi) - ε / 4) * Real.log (Real.log X) ≤
          primeDist (fun n => f n * sieveFn keepPrime n) t X := by
        calc (1 / 6 - 1 / (3 * Real.pi) - ε / 4) * Real.log (Real.log X)
            = (1 / 2 : ℝ) *
                ((1 / 3 - 2 / (3 * Real.pi) - ε / 2) * Real.log (Real.log X)) := by ring
          _ ≤ (1 / 2 : ℝ) * primeDist f t X :=
              mul_le_mul_of_nonneg_left hpd_ge (by norm_num)
          _ ≤ primeDist (fun n => f n * sieveFn keepPrime n) t X := hsieve
      have hle2 : (1 / 6 - 1 / (3 * Real.pi) - ε) * Real.log (Real.log X) ≤
          (1 / 6 - 1 / (3 * Real.pi) - ε / 4) * Real.log (Real.log X) := by
        apply mul_le_mul_of_nonneg_right _ hLnn
        linarith
      linarith

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
