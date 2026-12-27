import Mathlib
import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.Preliminaries
import ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux.Definitions
import ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux.MertensProduct
import ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux.MaximumPrinciple
import ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux.DerivativeMeanSquare
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.ComplexHalaszAux.KeyProposition

/-!
# Granville–Soundararajan, Theorem 1 and Corollary 1 (general complex Halász bound)

This module proves `complex_halasz : ComplexHalaszStatement` following
A. Granville and K. Soundararajan, *Decay of mean-values of multiplicative functions*,
`arXiv:math/9911246v1` (§4, pp. 19–20), building on the complex Proposition 1
(`complex_key_proposition`, `M02D6E2`).

## Proof outline
1. **Euler-product bound on `Re s = 1`**: For completely multiplicative `1`-bounded `f`,
   each local factor is a geometric series `(1 - f(p) p^{-(1+iy)})⁻¹`, whose norm is bounded by
   `(1 - 1/p)⁻¹ · exp(4/p²) · exp(-(1 - Re(f(p) p^{-iy})) / p)`. Multiplying over `p ≤ x`
   and using `halaszMertensProduct` gives `‖F(1 + iy)‖ ≤ C_E · log x · exp(-primeDist f y x)`.
2. **Pointwise bounds for `sup_{|y| ≤ T} ‖F(1 + α + iy)‖`**: Using `halaszMaximumPrinciple`
   (Lemma 2.2) together with `∑ ‖f̃(n)‖ / n ≪ log x` gives (4.2), while direct Dirichlet-series
   comparison with `∑ n^{-(1+α)} ≤ 1 + 1/α` gives (4.1).
3. **Splitting the `α`-integral**: Letting `L = C_E exp(-M₀)`, the cases `L > 1` (trivial
   bound `≤ x`) and `L log x ≤ 1` (single range) are immediate; for `L ≤ 1 < L log x`,
   splitting `[0, 1]` at `1 / log x` and `α₀ = 1 / (L log x)` yields
   `C ((M₀ + 1) exp(-M₀) + 1/T + log log x / log x)`.
-/

noncomputable section

open scoped Classical BigOperators Real
open MeasureTheory Set Filter
open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.Defs
open ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux
open ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux.DerivativeMeanSquare

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-- **Granville–Soundararajan, Corollary 1** (general complex Halász mean-value bound):
for a completely multiplicative `1`-bounded `f : ℕ → ℂ`, `x ≥ 3`, `T ≥ 1`, and `M₀ ≥ 0`
satisfying `M₀ ≤ primeDist f y x` for all `|y| ≤ 2T`,
`‖∑_{n ≤ x} f n‖ ≤ C * x * ((M₀ + 1) * exp (-M₀) + 1 / T + log (log x) / log x)`. -/
def ComplexHalaszStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ f : ℕ → ℂ, IsCompletelyMultiplicative f →
    (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) →
    ∀ x T M₀ : ℝ, 3 ≤ x → 1 ≤ T → 0 ≤ M₀ →
      (∀ y : ℝ, |y| ≤ 2 * T → M₀ ≤ primeDist f y x) →
      ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n‖ ≤
        C * x * ((M₀ + 1) * Real.exp (-M₀) + 1 / T + Real.log (Real.log x) / Real.log x)

namespace ComplexHalaszAux

/-! ### Step 1: Completely multiplicative Euler-product bound on `Re s = 1` -/

private lemma isCompletelyMultiplicative_pow {f : ℕ → ℂ} (hf : IsCompletelyMultiplicative f)
    {p : ℕ} (hp : 1 ≤ p) (k : ℕ) : f (p ^ k) = (f p) ^ k := by
  induction k with
  | zero => simp [hf.1]
  | succ k ih =>
      rw [pow_succ, hf.2 (p ^ k) p (Nat.one_le_pow k p hp) hp, ih, pow_succ]

private lemma isMultiplicative_of_completely {f : ℕ → ℂ} (hf : IsCompletelyMultiplicative f) :
    IsMultiplicative f :=
  ⟨hf.1, fun m n hm hn _ => hf.2 m n hm hn⟩

private lemma halaszLocalFactor_eq_inv_one_sub {f : ℕ → ℂ}
    (hf : IsCompletelyMultiplicative f)
    (hf1 : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1)
    {p : ℕ} (hp : 2 ≤ p) (y : ℝ) :
    halaszLocalFactor f p ((1 : ℂ) + (y : ℂ) * Complex.I) =
      (1 - f p * ((p : ℂ) ^ (-((1 : ℂ) + (y : ℂ) * Complex.I))))⁻¹ := by
  set s : ℂ := (1 : ℂ) + (y : ℂ) * Complex.I
  set z : ℂ := f p * (p : ℂ) ^ (-s)
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hp1 : 1 ≤ p := by omega
  have hpne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnorm_p : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ)⁻¹ := by
    rw [Complex.norm_eq_abs, ← Complex.ofReal_natCast,
      Complex.abs_cpow_eq_rpow_re_of_pos hp0]
    have hre : (-s).re = -1 := by simp [s]
    rw [hre, Real.rpow_neg_one]
  have hnorm_z : ‖z‖ < 1 := by
    rw [show ‖z‖ = ‖f p‖ * ‖(p : ℂ) ^ (-s)‖ from norm_mul _ _, hnorm_p]
    have hfp : ‖f p‖ ≤ 1 := hf1 p hp1
    have hpinv : (p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) (by exact_mod_cast hp)
    nlinarith [norm_nonneg (f p)]
  have hterm : ∀ k : ℕ, halaszLocalTerm f p s k = z ^ k := by
    intro k
    cases k with
    | zero => simp [halaszLocalTerm]
    | succ k =>
        rw [halaszLocalTerm_succ]
        simp only [halaszPrimePow]
        have hpk0 : p ^ (k + 1) ≠ 0 := pow_ne_zero _ (by omega)
        rw [halaszNPow_eq_cpow hpk0, isCompletelyMultiplicative_pow hf hp1 (k + 1)]
        have hcpow : ((p ^ (k + 1) : ℕ) : ℂ) ^ (-s) = ((p : ℂ) ^ (-s)) ^ (k + 1) := by
          have hpk : ((p ^ (k + 1) : ℕ) : ℂ) = (((p : ℝ) ^ (k + 1) : ℝ) : ℂ) := by
            push_cast; rfl
          have hlogp : Complex.log (p : ℂ) = (Real.log (p : ℝ) : ℂ) := by
            rw [← Complex.ofReal_natCast, Complex.ofReal_log hp0.le]
          rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hpk0),
            Complex.cpow_def_of_ne_zero hpne, ← Complex.exp_nat_mul, hpk,
            ← Complex.ofReal_log (pow_nonneg hp0.le _), Real.log_pow, hlogp]
          congr 1; push_cast; ring
        rw [hcpow, ← mul_pow]
  unfold halaszLocalFactor
  rw [tsum_congr hterm, tsum_geometric_of_norm_lt_one hnorm_z]

private lemma norm_local_factor_le_complex {f : ℕ → ℂ}
    (hf : IsCompletelyMultiplicative f)
    (hf1 : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1)
    {p : ℕ} (hp : 2 ≤ p) (y : ℝ) :
    ‖halaszLocalFactor f p ((1 : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      (1 - (p : ℝ)⁻¹)⁻¹ * Real.exp (4 * ((p : ℝ) ^ 2)⁻¹) *
        Real.exp (-((1 - (f p * (p : ℂ) ^ (-(y : ℂ) * Complex.I)).re) / (p : ℝ))) := by
  rw [halaszLocalFactor_eq_inv_one_sub hf hf1 hp y, norm_inv]
  set w : ℂ := f p * (p : ℂ) ^ (-(y : ℂ) * Complex.I)
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp1 : 1 ≤ p := by omega
  have hpne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcpow_split : (p : ℂ) ^ (-((1 : ℂ) + (y : ℂ) * Complex.I)) =
      (((p : ℝ)⁻¹ : ℝ) : ℂ) * (p : ℂ) ^ (-(y : ℂ) * Complex.I) := by
    have h1 : -((1 : ℂ) + (y : ℂ) * Complex.I) = (-1 : ℂ) + (-(y : ℂ) * Complex.I) := by ring
    rw [h1, Complex.cpow_add _ _ hpne, Complex.cpow_neg_one, ← Complex.ofReal_natCast,
      ← Complex.ofReal_inv]
  have hz_eq : f p * (p : ℂ) ^ (-((1 : ℂ) + (y : ℂ) * Complex.I)) =
      (((p : ℝ)⁻¹ : ℝ) : ℂ) * w := by
    rw [hcpow_split]
    simp only [w]
    ring
  have hnorm_p_iy : ‖(p : ℂ) ^ (-(y : ℂ) * Complex.I)‖ = 1 := by
    rw [Complex.norm_eq_abs, ← Complex.ofReal_natCast,
      Complex.abs_cpow_eq_rpow_re_of_pos hp0]
    simp
  have hnorm_w : ‖w‖ ≤ 1 := by
    rw [show ‖w‖ = ‖f p‖ * ‖(p : ℂ) ^ (-(y : ℂ) * Complex.I)‖ from norm_mul _ _,
      hnorm_p_iy, mul_one]
    exact hf1 p hp1
  have hre_le : w.re ≤ 1 := by
    rw [Complex.norm_eq_abs] at hnorm_w
    exact (Complex.re_le_abs w).trans hnorm_w
  have hre_ge : -1 ≤ w.re := by
    rw [Complex.norm_eq_abs] at hnorm_w
    exact (abs_le.mp ((Complex.abs_re_le_abs w).trans hnorm_w)).1
  set r : ℝ := w.re
  set δ : ℝ := (1 - r) / (p : ℝ)
  have hδ0 : 0 ≤ δ := div_nonneg (by linarith) hp0.le
  have hδ_le : δ ≤ 2 / (p : ℝ) := div_le_div_of_nonneg_right (by linarith) hp0.le
  have h1mp : 0 < 1 - (p : ℝ)⁻¹ := by
    have : (p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp2
    linarith
  have h1mr : 1 - r / (p : ℝ) = (1 - (p : ℝ)⁻¹) + δ := by
    simp only [δ]
    field_simp [hp0.ne']
  have h1mr_pos : 0 < 1 - r / (p : ℝ) := by linarith
  have hre_sub : (1 - f p * (p : ℂ) ^ (-((1 : ℂ) + (y : ℂ) * Complex.I))).re =
      1 - r / (p : ℝ) := by
    rw [hz_eq, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, inv_mul_eq_div]
  have hnorm_ge : 1 - r / (p : ℝ) ≤
      ‖1 - f p * (p : ℂ) ^ (-((1 : ℂ) + (y : ℂ) * Complex.I))‖ := by
    rw [← hre_sub, Complex.norm_eq_abs]
    exact Complex.re_le_abs _
  have hstep1 : ‖1 - f p * (p : ℂ) ^ (-((1 : ℂ) + (y : ℂ) * Complex.I))‖⁻¹ ≤
      (1 - r / (p : ℝ))⁻¹ :=
    inv_anti₀ h1mr_pos hnorm_ge
  have hstep2 : (1 - r / (p : ℝ))⁻¹ ≤ (1 - (p : ℝ)⁻¹)⁻¹ * (1 + δ)⁻¹ := by
    rw [← mul_inv]
    refine inv_anti₀ (mul_pos h1mp (by linarith)) ?_
    have hprod : (1 - (p : ℝ)⁻¹) * (1 + δ) = (1 - (p : ℝ)⁻¹) + δ - (p : ℝ)⁻¹ * δ := by ring
    have hnn : 0 ≤ (p : ℝ)⁻¹ * δ := by positivity
    linarith
  have hstep3 : (1 + δ)⁻¹ ≤ Real.exp (-(δ / (1 + δ))) := by
    have h1 : -(δ / (1 + δ)) + 1 = (1 + δ)⁻¹ := by
      have hpos : (1 + δ) ≠ 0 := by linarith
      field_simp [hpos]
    rw [← h1]
    exact Real.add_one_le_exp (-(δ / (1 + δ)))
  have hstep4 : -(δ / (1 + δ)) ≤ -δ + 4 * ((p : ℝ) ^ 2)⁻¹ := by
    have h1 : -(δ / (1 + δ)) = -δ + δ ^ 2 / (1 + δ) := by
      have hpos : (1 + δ) ≠ 0 := by linarith
      field_simp [hpos]
      ring
    rw [h1]
    have h2 : δ ^ 2 / (1 + δ) ≤ δ ^ 2 := div_le_self (sq_nonneg δ) (by linarith)
    have h3 : δ ^ 2 ≤ (2 / (p : ℝ)) ^ 2 := by nlinarith
    have h4 : (2 / (p : ℝ)) ^ 2 = 4 * ((p : ℝ) ^ 2)⁻¹ := by
      field_simp [hp0.ne']
      ring
    linarith
  have hstep5 : (1 + δ)⁻¹ ≤ Real.exp (4 * ((p : ℝ) ^ 2)⁻¹) * Real.exp (-δ) := by
    calc (1 + δ)⁻¹ ≤ Real.exp (-(δ / (1 + δ))) := hstep3
      _ ≤ Real.exp (-δ + 4 * ((p : ℝ) ^ 2)⁻¹) := Real.exp_le_exp.mpr hstep4
      _ = Real.exp (4 * ((p : ℝ) ^ 2)⁻¹) * Real.exp (-δ) := by
            rw [← Real.exp_add, add_comm]
  calc ‖1 - f p * (p : ℂ) ^ (-((1 : ℂ) + (y : ℂ) * Complex.I))‖⁻¹
      ≤ (1 - r / (p : ℝ))⁻¹ := hstep1
    _ ≤ (1 - (p : ℝ)⁻¹)⁻¹ * (1 + δ)⁻¹ := hstep2
    _ ≤ (1 - (p : ℝ)⁻¹)⁻¹ * (Real.exp (4 * ((p : ℝ) ^ 2)⁻¹) * Real.exp (-δ)) :=
          mul_le_mul_of_nonneg_left hstep5 (inv_nonneg.mpr h1mp.le)
    _ = (1 - (p : ℝ)⁻¹)⁻¹ * Real.exp (4 * ((p : ℝ) ^ 2)⁻¹) * Real.exp (-δ) := by ring

private lemma norm_eulerProduct_line_le_primeDist {f : ℕ → ℂ}
    (hf : IsCompletelyMultiplicative f)
    (hf1 : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1)
    (x y : ℝ) :
    ‖halaszEulerProduct f x ((1 : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      halaszPrimeProduct x * Real.exp (4 * halaszPrimeSquareSum x) *
        Real.exp (-primeDist f y x) := by
  rw [halaszEulerProduct, norm_prod]
  have hprod_le : ∏ p ∈ halaszPrimes x,
        ‖halaszLocalFactor f p ((1 : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      ∏ p ∈ halaszPrimes x,
        ((1 - (p : ℝ)⁻¹)⁻¹ * Real.exp (4 * ((p : ℝ) ^ 2)⁻¹) *
          Real.exp (-((1 - (f p * (p : ℂ) ^ (-(y : ℂ) * Complex.I)).re) / (p : ℝ)))) := by
    refine Finset.prod_le_prod (fun p _ => norm_nonneg _) fun p hp => ?_
    exact norm_local_factor_le_complex hf hf1 (mem_halaszPrimes.mp hp).1.two_le y
  refine hprod_le.trans ?_
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have hE1 : ∏ p ∈ halaszPrimes x, Real.exp (4 * ((p : ℝ) ^ 2)⁻¹) =
      Real.exp (4 * halaszPrimeSquareSum x) := by
    rw [← Real.exp_sum, halaszPrimeSquareSum, Finset.mul_sum]
  have hE2 : ∏ p ∈ halaszPrimes x,
        Real.exp (-((1 - (f p * (p : ℂ) ^ (-(y : ℂ) * Complex.I)).re) / (p : ℝ))) =
      Real.exp (-primeDist f y x) := by
    rw [← Real.exp_sum, Finset.sum_neg_distrib]
    rfl
  rw [hE1, hE2]
  rfl

private lemma exists_eulerProduct_line_bound :
    ∃ C_E : ℝ, 1 < C_E ∧ ∀ f : ℕ → ℂ, IsCompletelyMultiplicative f →
      (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) →
      ∀ x y : ℝ, 3 ≤ x →
        ‖halaszEulerProduct f x ((1 : ℂ) + (y : ℂ) * Complex.I)‖ ≤
          C_E * Real.log x * Real.exp (-primeDist f y x) := by
  obtain ⟨Cm, hCm, hMer⟩ := halaszMertensProduct.1
  have hSq := halaszMertensProduct.2.2
  set C_E : ℝ := (Real.exp Real.eulerMascheroniConstant + Cm) * Real.exp 8 with hCEdef
  have hγpos : 0 < Real.eulerMascheroniConstant := by
    linarith [Real.one_half_lt_eulerMascheroniConstant]
  have hexpγ : 1 < Real.exp Real.eulerMascheroniConstant := Real.one_lt_exp_iff.mpr hγpos
  have hexp8 : 1 < Real.exp 8 := Real.one_lt_exp_iff.mpr (by norm_num)
  have hCE1 : 1 < C_E := by
    rw [hCEdef]
    nlinarith
  refine ⟨C_E, hCE1, fun f hf hf1 x y hx => ?_⟩
  have hlog3 : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 3)]
    linarith [Real.exp_one_lt_d9]
  have hlogx : 1 ≤ Real.log x :=
    le_trans hlog3.le (Real.log_le_log (by norm_num : (0 : ℝ) < 3) hx)
  have hP : halaszPrimeProduct x ≤
      (Real.exp Real.eulerMascheroniConstant + Cm) * Real.log x := by
    have h := (abs_le.mp (hMer x hx)).2
    nlinarith
  have hS : Real.exp (4 * halaszPrimeSquareSum x) ≤ Real.exp 8 :=
    Real.exp_le_exp.mpr (by linarith [(hSq x).2])
  have hPnn : 0 ≤ halaszPrimeProduct x := by
    unfold halaszPrimeProduct
    refine Finset.prod_nonneg fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_halaszPrimes.mp hp).1.two_le
    have : (p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp2
    exact inv_nonneg.mpr (by linarith)
  have hprod : halaszPrimeProduct x * Real.exp (4 * halaszPrimeSquareSum x) ≤
      C_E * Real.log x := by
    calc halaszPrimeProduct x * Real.exp (4 * halaszPrimeSquareSum x)
        ≤ ((Real.exp Real.eulerMascheroniConstant + Cm) * Real.log x) * Real.exp 8 :=
            mul_le_mul hP hS (Real.exp_pos _).le (by positivity)
      _ = C_E * Real.log x := by rw [hCEdef]; ring
  calc ‖halaszEulerProduct f x ((1 : ℂ) + (y : ℂ) * Complex.I)‖
      ≤ halaszPrimeProduct x * Real.exp (4 * halaszPrimeSquareSum x) *
          Real.exp (-primeDist f y x) :=
          norm_eulerProduct_line_le_primeDist hf hf1 x y
    _ ≤ C_E * Real.log x * Real.exp (-primeDist f y x) :=
          mul_le_mul_of_nonneg_right hprod (Real.exp_pos _).le

/-! ### Step 2: Pointwise bounds (4.1) and (4.2) for `halaszSupNormFun` -/

private lemma halaszSupNormFun_eq_supNorm {f : ℕ → ℂ}
    (hf1 : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) (x : ℝ) {σ : ℝ} (hσ : 0 < σ) (T : ℝ) :
    halaszSupNormFun (halaszEulerProduct f x) σ T =
      halaszSupNorm (halaszTruncatedFunction f x) σ T := by
  unfold halaszSupNormFun halaszSupNorm
  refine iSup_congr fun t => iSup_congr fun _ => ?_
  have hs : 0 < (((σ : ℂ) + (t : ℂ) * Complex.I)).re := by simpa using hσ
  rw [halaszEulerProduct_eq_dirichletSeries hf1 x hs]
  rfl

private lemma summable_trunc_div {f : ℕ → ℂ}
    (hf1 : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) (x : ℝ) :
    Summable (fun n : ℕ => ‖halaszTruncatedFunction f x n‖ / (n : ℝ)) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
    (summable_W x 1 one_pos)
  rw [Real.rpow_neg_one, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (norm_trunc_le_W hf1 x n) (Nat.cast_nonneg _)

private lemma tsum_trunc_div_le_primeProduct {f : ℕ → ℂ}
    (hf1 : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) (x : ℝ) :
    ∑' n : ℕ, ‖halaszTruncatedFunction f x n‖ / (n : ℝ) ≤ halaszPrimeProduct x := by
  have hprod : ∑' n : ℕ, W x n * (n : ℝ) ^ (-(1 : ℝ)) = halaszPrimeProduct x := by
    rw [W_tsum_eq x 1 one_pos, halaszPrimeProduct]
    exact Finset.prod_congr rfl fun p _ => by rw [Real.rpow_neg_one]
  rw [← hprod]
  refine tsum_le_tsum (fun n => ?_) (summable_trunc_div hf1 x) (summable_W x 1 one_pos)
  rw [Real.rpow_neg_one, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (norm_trunc_le_W hf1 x n) (Nat.cast_nonneg _)

/-- Complex bound (4.1): `sup_{|y| ≤ T} ‖F(1 + α + iy)‖ ≤ 1 + 1 / α` for `α > 0`. -/
private lemma supNorm_eulerProduct_le_one_add_inv {f : ℕ → ℂ}
    (hf1 : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) (x T : ℝ) {α : ℝ} (hα : 0 < α) :
    halaszSupNormFun (halaszEulerProduct f x) (1 + α) T ≤ 1 + 1 / α := by
  unfold halaszSupNormFun
  have hB : 0 ≤ 1 + 1 / α := by positivity
  refine Real.iSup_le (fun t => Real.iSup_le (fun _ => ?_) hB) hB
  set s : ℂ := ((1 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I
  have hs : 0 < s.re := by simp [s]; linarith
  rw [halaszEulerProduct_eq_dirichletSeries hf1 x hs]
  unfold halaszDirichletSeries halaszGenDS
  have hsum : Summable (fun n : ℕ => (n : ℝ) ^ (-(1 + α))) :=
    Real.summable_nat_rpow.2 (by linarith)
  have hterm : ∀ n : ℕ,
      ‖halaszTruncatedFunction f x n * halaszNPow n s‖ ≤ (n : ℝ) ^ (-(1 + α)) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [halaszNPow_zero, mul_zero, norm_zero]
      exact Real.rpow_nonneg (Nat.cast_nonneg _) _
    · have hnpow : ‖halaszNPow n s‖ = (n : ℝ) ^ (-(1 + α)) := by
        rw [norm_halaszNPow_of_pos hn]
        have hsre : s.re = 1 + α := by simp [s]
        rw [hsre]
      rw [norm_mul, hnpow]
      exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (halaszTruncatedFunction_norm_le x hf1 n hn)
  have hs_norm : Summable (fun n : ℕ => ‖halaszTruncatedFunction f x n * halaszNPow n s‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hsum
  exact ((norm_tsum_le_tsum_norm hs_norm).trans (tsum_le_tsum hterm hs_norm hsum)).trans
    (tsum_rpow_le α hα)

/-- Complex bound (4.2): from `halaszMaximumPrinciple` and Step 1. -/
private lemma exists_supNorm_eulerProduct_max_bound :
    ∃ C_E C_2 : ℝ, 1 < C_E ∧ 0 < C_2 ∧
      ∀ f : ℕ → ℂ, IsCompletelyMultiplicative f →
        (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) →
        ∀ x T M₀ α : ℝ, 3 ≤ x → 1 ≤ T → 0 ≤ α → α ≤ 1 →
          (∀ y : ℝ, |y| ≤ 2 * T → M₀ ≤ primeDist f y x) →
          halaszSupNormFun (halaszEulerProduct f x) (1 + α) T ≤
            C_E * Real.log x * Real.exp (-M₀) + C_2 * (α / T) * Real.log x := by
  obtain ⟨C_E, hCE1, hLine⟩ := exists_eulerProduct_line_bound
  obtain ⟨Cmax, hCmax, hMaxP⟩ := halaszMaximumPrinciple
  obtain ⟨Cm, hCm, hMer⟩ := halaszMertensProduct.1
  set C_P : ℝ := Real.exp Real.eulerMascheroniConstant + Cm with hCPdef
  have hCP : 0 < C_P := by positivity
  refine ⟨C_E, Cmax * C_P, hCE1, mul_pos hCmax hCP,
    fun f hf hf1 x T M₀ α hx hT hα0 hα1 hM => ?_⟩
  have hlog3 : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 3)]
    linarith [Real.exp_one_lt_d9]
  have hlogx : 1 ≤ Real.log x :=
    le_trans hlog3.le (Real.log_le_log (by norm_num : (0 : ℝ) < 3) hx)
  have hP : halaszPrimeProduct x ≤ C_P * Real.log x := by
    have h := (abs_le.mp (hMer x hx)).2
    rw [hCPdef]
    nlinarith
  have ha : Summable (fun n : ℕ => ‖halaszTruncatedFunction f x n‖ / (n : ℝ)) :=
    summable_trunc_div hf1 x
  rw [halaszSupNormFun_eq_supNorm hf1 x (by linarith) T]
  have h1 := hMaxP (halaszTruncatedFunction f x) ha T α hT hα0 hα1
  have hsup1 : halaszSupNorm (halaszTruncatedFunction f x) 1 (2 * T) ≤
      C_E * Real.log x * Real.exp (-M₀) := by
    rw [← halaszSupNormFun_eq_supNorm hf1 x one_pos (2 * T)]
    unfold halaszSupNormFun
    have hB : 0 ≤ C_E * Real.log x * Real.exp (-M₀) := by positivity
    refine Real.iSup_le (fun y => Real.iSup_le (fun hy => ?_) hB) hB
    have habs : |y| ≤ 2 * T := abs_le.mpr hy
    have hdist : M₀ ≤ primeDist f y x := hM y habs
    have hline := hLine f hf hf1 x y hx
    have hcoe : ((1 : ℝ) : ℂ) + (y : ℂ) * Complex.I = (1 : ℂ) + (y : ℂ) * Complex.I := by simp
    rw [hcoe]
    exact hline.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hdist))
      (by positivity))
  have htsum : ∑' n : ℕ, ‖halaszTruncatedFunction f x n‖ / (n : ℝ) ≤ C_P * Real.log x :=
    (tsum_trunc_div_le_primeProduct hf1 x).trans hP
  have hαT : 0 ≤ α / T := div_nonneg hα0 (by linarith)
  have h2 : Cmax * (α / T) * (∑' n : ℕ, ‖halaszTruncatedFunction f x n‖ / (n : ℝ)) ≤
      (Cmax * C_P) * (α / T) * Real.log x := by
    have h := mul_le_mul_of_nonneg_left htsum (mul_nonneg hCmax.le hαT)
    linarith [show Cmax * (α / T) * (C_P * Real.log x) =
      (Cmax * C_P) * (α / T) * Real.log x by ring]
  linarith

/-! ### Step 3: Kernel bounds and elementary integrals -/

private lemma keyP_bounds {x α : ℝ} (hx : 1 ≤ x) (hα : 0 < α) :
    0 ≤ KeyProp.P x α ∧ KeyProp.P x α ≤ Real.log x ∧
      KeyProp.P x α ≤ 1 / (2 * α) ∧ α * KeyProp.P x α ≤ 1 / 2 := by
  have hx0 : 0 < x := by linarith
  have hpow_le : x ^ (-(2 * α)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith)
  have hpow_nn : 0 ≤ x ^ (-(2 * α)) := Real.rpow_nonneg hx0.le _
  have hlow : 1 - 2 * Real.log x * α ≤ x ^ (-(2 * α)) := by
    rw [Real.rpow_def_of_pos hx0]
    have h := Real.add_one_le_exp (-(2 * Real.log x * α))
    have heq : Real.log x * -(2 * α) = -(2 * Real.log x * α) := by ring
    rw [heq]
    linarith
  unfold KeyProp.P
  refine ⟨div_nonneg (by linarith) (by linarith), ?_, ?_, ?_⟩
  · rw [div_le_iff₀ (by linarith)]
    nlinarith
  · exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  · have heq : α * ((1 - x ^ (-(2 * α))) / (2 * α)) = (1 - x ^ (-(2 * α))) / 2 := by
      field_simp [hα.ne']
      ring
    rw [heq]
    linarith

private lemma integral_inv_sq_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ α in a..b, (α ^ 2)⁻¹ = a⁻¹ - b⁻¹ := by
  have hderiv : ∀ x ∈ uIcc a b, HasDerivAt (fun t : ℝ => -t⁻¹) ((x ^ 2)⁻¹) x := by
    intro x hx
    have hx0 : x ≠ 0 := by
      rcases le_total a b with h | h
      · rw [uIcc_of_le h] at hx; linarith [hx.1]
      · rw [uIcc_of_ge h] at hx; linarith [hx.1]
    have h := (hasDerivAt_inv hx0).neg
    simpa using h
  have hcont : ContinuousOn (fun t : ℝ => (t ^ 2)⁻¹) (uIcc a b) := by
    refine ContinuousOn.inv₀ (continuousOn_pow 2) fun x hx => ?_
    have hx0 : x ≠ 0 := by
      rcases le_total a b with h | h
      · rw [uIcc_of_le h] at hx; linarith [hx.1]
      · rw [uIcc_of_ge h] at hx; linarith [hx.1]
    exact pow_ne_zero 2 hx0
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  ring

private lemma intervalIntegrable_inv_of_pos {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun α : ℝ => α⁻¹) volume a b := by
  refine (continuousOn_inv₀.mono fun α hα => ?_).intervalIntegrable
  rw [uIcc_of_le hab] at hα
  exact (lt_of_lt_of_le ha hα.1).ne'

private lemma intervalIntegrable_inv_sq_of_pos {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun α : ℝ => (α ^ 2)⁻¹) volume a b := by
  refine (ContinuousOn.inv₀ (continuousOn_pow 2) fun α hα => ?_).intervalIntegrable
  rw [uIcc_of_le hab] at hα
  exact pow_ne_zero 2 (lt_of_lt_of_le ha hα.1).ne'

end ComplexHalaszAux

open ComplexHalaszAux

set_option maxHeartbeats 1000000 in
/-- **Granville–Soundararajan, Corollary 1** (general complex Halász mean-value bound). -/
theorem complex_halasz : ComplexHalaszStatement := by
  obtain ⟨CK, hCK, hKey⟩ := complex_key_proposition
  obtain ⟨C_E, C_2, hCE1, hC2, hMax⟩ := exists_supNorm_eulerProduct_max_bound
  set C : ℝ := 3 * C_E + C_2 + CK + 1 with hCdef
  have hCpos : 0 < C := by positivity
  refine ⟨C, hCpos, fun f hf hf1 x T M₀ hx hT hM₀ hdist => ?_⟩
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hT0 : 0 < T := by linarith
  have hlog3 : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 3)]
    linarith [Real.exp_one_lt_d9]
  have hlogx_gt1 : 1 < Real.log x :=
    lt_of_lt_of_le hlog3 (Real.log_le_log (by norm_num : (0 : ℝ) < 3) hx)
  have hlogx0 : 0 < Real.log x := by linarith
  have hloglog0 : 0 ≤ Real.log (Real.log x) := Real.log_nonneg hlogx_gt1.le
  have hTinv0 : 0 ≤ 1 / T := by positivity
  have hLL0 : 0 ≤ Real.log (Real.log x) / Real.log x := div_nonneg hloglog0 hlogx0.le
  set L : ℝ := C_E * Real.exp (-M₀) with hLdef
  have hLpos : 0 < L := by positivity
  -- Case 1: `L > 1` (trivial bound `‖∑_{n ≤ x} f(n)‖ ≤ x`)
  by_cases hL1 : 1 < L
  · have htriv : ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n‖ ≤ x := by
      calc ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n‖
          ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖f n‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) :=
            Finset.sum_le_sum fun n hn => hf1 n (Finset.mem_Icc.mp hn).1
        _ = (⌊x⌋₊ : ℝ) := by simp
        _ ≤ x := Nat.floor_le hx0.le
    have hMexp : 1 ≤ C_E * ((M₀ + 1) * Real.exp (-M₀)) := by
      have h1 : 1 ≤ M₀ + 1 := by linarith
      have h2 : L ≤ C_E * ((M₀ + 1) * Real.exp (-M₀)) := by
        rw [hLdef]
        have h3 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-M₀)).le
        have h4 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ C_E by linarith)
        linarith
      linarith
    have hCE_le_C : C_E ≤ C := by rw [hCdef]; linarith
    have h1 : 1 ≤ C * ((M₀ + 1) * Real.exp (-M₀) + 1 / T +
        Real.log (Real.log x) / Real.log x) := by
      have hnn : 0 ≤ (M₀ + 1) * Real.exp (-M₀) := by positivity
      have h2 := mul_le_mul_of_nonneg_right hCE_le_C hnn
      have h3 : C * ((M₀ + 1) * Real.exp (-M₀)) ≤
          C * ((M₀ + 1) * Real.exp (-M₀) + 1 / T + Real.log (Real.log x) / Real.log x) :=
        mul_le_mul_of_nonneg_left (by linarith) hCpos.le
      exact hMexp.trans (h2.trans h3)
    calc ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n‖ ≤ x := htriv
      _ = x * 1 := (mul_one x).symm
      _ ≤ x * (C * ((M₀ + 1) * Real.exp (-M₀) + 1 / T +
            Real.log (Real.log x) / Real.log x)) :=
          mul_le_mul_of_nonneg_left h1 hx0.le
      _ = C * x * ((M₀ + 1) * Real.exp (-M₀) + 1 / T +
            Real.log (Real.log x) / Real.log x) := by ring
  -- Remaining cases: `L ≤ 1`
  push_neg at hL1
  have hKey_f := hKey f (isMultiplicative_of_completely hf) hf1 x T hx hT
  have hInt : IntervalIntegrable
      (fun α : ℝ => KeyProp.P x α * halaszSupNormFun (halaszEulerProduct f x) (1 + α) T)
      volume (0 : ℝ) 1 := hKey_f.1
  have hMain := hKey_f.2
  set g : ℝ → ℝ := fun α =>
    KeyProp.P x α * halaszSupNormFun (halaszEulerProduct f x) (1 + α) T with hgdef
  set β : ℝ := (Real.log x)⁻¹ with hβdef
  have hβ0 : 0 < β := inv_pos.mpr hlogx0
  have hβ1 : β < 1 := inv_lt_one_of_one_lt₀ hlogx_gt1
  -- Helper: bound on `[0, β]`
  have hInt_0β : ∫ α in (0 : ℝ)..β, g α ≤ L * Real.log x + C_2 * Real.log x / (2 * T) * β := by
    have hsub : uIcc (0 : ℝ) β ⊆ uIcc 0 1 := by
      rw [uIcc_of_le hβ0.le, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc le_rfl hβ1.le
    have hmono := intervalIntegral.integral_mono_on_of_le_Ioo hβ0.le (hInt.mono_set hsub)
      intervalIntegrable_const (fun α hα => by
        have hP := keyP_bounds hx1 hα.1
        have hM := hMax f hf hf1 x T M₀ α hx hT hα.1.le (le_trans hα.2.le hβ1.le) hdist
        have h1 := mul_le_mul_of_nonneg_left hM hP.1
        have h2 : KeyProp.P x α * (C_E * Real.log x * Real.exp (-M₀)) ≤
            Real.log x * (C_E * Real.log x * Real.exp (-M₀)) :=
          mul_le_mul_of_nonneg_right hP.2.1 (by positivity)
        have h3 : KeyProp.P x α * (C_2 * (α / T) * Real.log x) ≤
            C_2 * Real.log x / (2 * T) := by
          have heq : KeyProp.P x α * (C_2 * (α / T) * Real.log x) =
              (α * KeyProp.P x α) * (C_2 * Real.log x / T) := by ring
          rw [heq]
          have hle := mul_le_mul_of_nonneg_right hP.2.2.2 (by positivity : 0 ≤ C_2 * Real.log x / T)
          have hhalf : (1 / 2 : ℝ) * (C_2 * Real.log x / T) = C_2 * Real.log x / (2 * T) := by ring
          linarith
        have h4 : Real.log x * (C_E * Real.log x * Real.exp (-M₀)) =
            L * (Real.log x) ^ 2 := by rw [hLdef]; ring
        show g α ≤ L * (Real.log x) ^ 2 + C_2 * Real.log x / (2 * T)
        rw [hgdef]
        linarith)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    have heq : β * (L * (Real.log x) ^ 2 + C_2 * Real.log x / (2 * T)) =
        L * Real.log x + C_2 * Real.log x / (2 * T) * β := by
      rw [hβdef]
      field_simp [hlogx0.ne']
      ring
    linarith
  -- Helper: bound on `[β, b]` for `β ≤ b ≤ 1` using (4.2)
  have hInt_βb : ∀ b : ℝ, β ≤ b → b ≤ 1 →
      ∫ α in β..b, g α ≤
        (L * Real.log x / 2) * Real.log (b / β) +
          C_2 * Real.log x / (2 * T) * (b - β) := by
    intro b hβb hb1
    have hsub : uIcc β b ⊆ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le hβb, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc hβ0.le hb1
    have hinv_int : IntervalIntegrable (fun α : ℝ => (L * Real.log x / 2) * α⁻¹) volume β b :=
      (intervalIntegrable_inv_of_pos hβ0 hβb).const_mul _
    have hmono := intervalIntegral.integral_mono_on hβb (hInt.mono_set hsub)
      (hinv_int.add intervalIntegrable_const) (fun α hα => by
        have hα0 : 0 < α := lt_of_lt_of_le hβ0 hα.1
        have hP := keyP_bounds hx1 hα0
        have hM := hMax f hf hf1 x T M₀ α hx hT hα0.le (le_trans hα.2 hb1) hdist
        have h1 := mul_le_mul_of_nonneg_left hM hP.1
        have h2 : KeyProp.P x α * (C_E * Real.log x * Real.exp (-M₀)) ≤
            (L * Real.log x / 2) * α⁻¹ := by
          have hle := mul_le_mul_of_nonneg_right hP.2.2.1 (by positivity : 0 ≤ L * Real.log x)
          have hCE : C_E * Real.log x * Real.exp (-M₀) = L * Real.log x := by rw [hLdef]; ring
          rw [hCE]
          have heq : 1 / (2 * α) * (L * Real.log x) = (L * Real.log x / 2) * α⁻¹ := by
            field_simp [hα0.ne']
          linarith
        have h3 : KeyProp.P x α * (C_2 * (α / T) * Real.log x) ≤
            C_2 * Real.log x / (2 * T) := by
          have heq : KeyProp.P x α * (C_2 * (α / T) * Real.log x) =
              (α * KeyProp.P x α) * (C_2 * Real.log x / T) := by ring
          rw [heq]
          have hle := mul_le_mul_of_nonneg_right hP.2.2.2 (by positivity : 0 ≤ C_2 * Real.log x / T)
          have hhalf : (1 / 2 : ℝ) * (C_2 * Real.log x / T) = C_2 * Real.log x / (2 * T) := by ring
          linarith
        show g α ≤ (L * Real.log x / 2) * α⁻¹ + C_2 * Real.log x / (2 * T)
        rw [hgdef]
        linarith)
    rw [intervalIntegral.integral_add hinv_int intervalIntegrable_const,
      intervalIntegral.integral_const_mul, integral_inv_of_pos hβ0 (lt_of_lt_of_le hβ0 hβb),
      intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith
  -- Now establish `(2 / log x) * ∫_0^1 g ≤ 3 C_E (M₀ + 1) e^{-M₀} + C_2 / T + log log x / log x`
  have hIntegralBound : (2 / Real.log x) * (∫ α in (0 : ℝ)..1, g α) ≤
      3 * C_E * ((M₀ + 1) * Real.exp (-M₀)) + C_2 * (1 / T) +
        Real.log (Real.log x) / Real.log x := by
    by_cases hLlog : L * Real.log x ≤ 1
    · -- Case 2: `L * log x ≤ 1`, split `[0, 1]` at `β = 1 / log x`
      have hsub1 : uIcc (0 : ℝ) β ⊆ uIcc 0 1 := by
        rw [uIcc_of_le hβ0.le, uIcc_of_le zero_le_one]
        exact Icc_subset_Icc le_rfl hβ1.le
      have hsub2 : uIcc β 1 ⊆ uIcc (0 : ℝ) 1 := by
        rw [uIcc_of_le hβ1.le, uIcc_of_le zero_le_one]
        exact Icc_subset_Icc hβ0.le le_rfl
      have hsplit : ∫ α in (0 : ℝ)..1, g α =
          (∫ α in (0 : ℝ)..β, g α) + ∫ α in β..1, g α :=
        (intervalIntegral.integral_add_adjacent_intervals (hInt.mono_set hsub1)
          (hInt.mono_set hsub2)).symm
      have h2 := hInt_βb 1 hβ1.le le_rfl
      have h1divβ : (1 : ℝ) / β = Real.log x := by rw [hβdef, one_div, inv_inv]
      rw [h1divβ] at h2
      have hsum : ∫ α in (0 : ℝ)..1, g α ≤
          L * Real.log x + (L * Real.log x / 2) * Real.log (Real.log x) +
            C_2 * Real.log x / (2 * T) := by
        rw [hsplit]
        linarith
      have hmul := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ 2 / Real.log x by positivity)
      have hrhs : (2 / Real.log x) *
            (L * Real.log x + (L * Real.log x / 2) * Real.log (Real.log x) +
              C_2 * Real.log x / (2 * T)) =
          2 * L + L * Real.log (Real.log x) + C_2 * (1 / T) := by
        field_simp [hlogx0.ne', hT0.ne']
        ring
      have hL_le_inv : L ≤ (Real.log x)⁻¹ := by
        have : L ≤ 1 / Real.log x := (le_div_iff₀ hlogx0).mpr hLlog
        simpa [one_div] using this
      have hLloglog : L * Real.log (Real.log x) ≤ Real.log (Real.log x) / Real.log x := by
        rw [div_eq_mul_inv, mul_comm (Real.log (Real.log x))]
        exact mul_le_mul_of_nonneg_right hL_le_inv hloglog0
      have h2L : 2 * L ≤ 3 * C_E * ((M₀ + 1) * Real.exp (-M₀)) := by
        rw [hLdef]
        have h1 : 2 ≤ 3 * (M₀ + 1) := by linarith
        have h2' := mul_le_mul_of_nonneg_right h1 (mul_pos (show 0 < C_E by linarith) (Real.exp_pos (-M₀))).le
        linarith
      linarith
    · -- Case 3: `1 < L * log x` and `L ≤ 1`, split `[0, 1]` at `β` and `α₀ = 1 / (L * log x)`
      push_neg at hLlog
      set α₀ : ℝ := 1 / (L * Real.log x) with hα₀def
      have hα₀pos : 0 < α₀ := by positivity
      have hβα₀ : β ≤ α₀ := by
        rw [hβdef, hα₀def, one_div]
        exact inv_anti₀ (mul_pos hLpos hlogx0) (mul_le_of_le_one_left hlogx0.le hL1)
      have hα₀1 : α₀ < 1 := by
        rw [hα₀def]
        exact (div_lt_one (by positivity)).mpr hLlog
      have hsub1 : uIcc (0 : ℝ) β ⊆ uIcc 0 1 := by
        rw [uIcc_of_le hβ0.le, uIcc_of_le zero_le_one]
        exact Icc_subset_Icc le_rfl hβ1.le
      have hsub2 : uIcc β α₀ ⊆ uIcc (0 : ℝ) 1 := by
        rw [uIcc_of_le hβα₀, uIcc_of_le zero_le_one]
        exact Icc_subset_Icc hβ0.le hα₀1.le
      have hsub3 : uIcc α₀ 1 ⊆ uIcc (0 : ℝ) 1 := by
        rw [uIcc_of_le hα₀1.le, uIcc_of_le zero_le_one]
        exact Icc_subset_Icc hα₀pos.le le_rfl
      have hsub12 : uIcc (0 : ℝ) α₀ ⊆ uIcc 0 1 := by
        rw [uIcc_of_le hα₀pos.le, uIcc_of_le zero_le_one]
        exact Icc_subset_Icc le_rfl hα₀1.le
      have hsplit : ∫ α in (0 : ℝ)..1, g α =
          (∫ α in (0 : ℝ)..β, g α) + (∫ α in β..α₀, g α) + ∫ α in α₀..1, g α := by
        rw [← intervalIntegral.integral_add_adjacent_intervals (hInt.mono_set hsub12)
          (hInt.mono_set hsub3),
          ← intervalIntegral.integral_add_adjacent_intervals (hInt.mono_set hsub1)
          (hInt.mono_set hsub2)]
      have h2 := hInt_βb α₀ hβα₀ hα₀1.le
      have hα₀divβ : α₀ / β = L⁻¹ := by
        rw [hα₀def, hβdef]
        field_simp [hLpos.ne', hlogx0.ne']
        ring
      rw [hα₀divβ] at h2
      -- Piece 3: `[α₀, 1]` using (4.1): `g α ≤ (1/2) * α⁻¹ + (1/2) * (α ^ 2)⁻¹`
      have h3 : ∫ α in α₀..1, g α ≤
          (1 / 2 : ℝ) * Real.log (Real.log x) + (L * Real.log x) / 2 := by
        have hi1 : IntervalIntegrable (fun α : ℝ => (1 / 2 : ℝ) * α⁻¹) volume α₀ 1 :=
          (intervalIntegrable_inv_of_pos hα₀pos hα₀1.le).const_mul _
        have hi2 : IntervalIntegrable (fun α : ℝ => (1 / 2 : ℝ) * (α ^ 2)⁻¹) volume α₀ 1 :=
          (intervalIntegrable_inv_sq_of_pos hα₀pos hα₀1.le).const_mul _
        have hmono := intervalIntegral.integral_mono_on hα₀1.le (hInt.mono_set hsub3)
          (hi1.add hi2) (fun α hα => by
            have hα0 : 0 < α := lt_of_lt_of_le hα₀pos hα.1
            have hP := keyP_bounds hx1 hα0
            have h41 := supNorm_eulerProduct_le_one_add_inv hf1 x T hα0
            have hle1 := mul_le_mul_of_nonneg_left h41 hP.1
            have hle2 := mul_le_mul_of_nonneg_right hP.2.2.1 (by positivity : 0 ≤ 1 + 1 / α)
            have heq : 1 / (2 * α) * (1 + 1 / α) =
                (1 / 2 : ℝ) * α⁻¹ + (1 / 2 : ℝ) * (α ^ 2)⁻¹ := by
              field_simp [hα0.ne']
              ring
            show g α ≤ (1 / 2 : ℝ) * α⁻¹ + (1 / 2 : ℝ) * (α ^ 2)⁻¹
            rw [hgdef]
            linarith)
        rw [intervalIntegral.integral_add hi1 hi2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          integral_inv_of_pos hα₀pos one_pos, integral_inv_sq_of_pos hα₀pos one_pos] at hmono
        have h1divα₀ : (1 : ℝ) / α₀ = L * Real.log x := by
          rw [hα₀def, one_div_one_div]
        have hα₀inv : α₀⁻¹ = L * Real.log x := by
          rw [hα₀def, one_div, inv_inv]
        rw [h1divα₀, hα₀inv] at hmono
        have hlog_le : Real.log (L * Real.log x) ≤ Real.log (Real.log x) :=
          Real.log_le_log (by positivity) (mul_le_of_le_one_left hlogx0.le hL1)
        linarith
      have hC2α₀ : C_2 * Real.log x / (2 * T) * α₀ ≤ C_2 * Real.log x / (2 * T) :=
        mul_le_of_le_one_right (by positivity) hα₀1.le
      have hsum : ∫ α in (0 : ℝ)..1, g α ≤
          (3 / 2 : ℝ) * L * Real.log x + (L * Real.log x / 2) * Real.log (L⁻¹) +
            C_2 * Real.log x / (2 * T) + (1 / 2 : ℝ) * Real.log (Real.log x) := by
        rw [hsplit]
        have heq_c2 : C_2 * Real.log x / (2 * T) * β + C_2 * Real.log x / (2 * T) * (α₀ - β) =
            C_2 * Real.log x / (2 * T) * α₀ := by ring
        linarith
      have hmul := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ 2 / Real.log x by positivity)
      have hrhs : (2 / Real.log x) *
            ((3 / 2 : ℝ) * L * Real.log x + (L * Real.log x / 2) * Real.log (L⁻¹) +
              C_2 * Real.log x / (2 * T) + (1 / 2 : ℝ) * Real.log (Real.log x)) =
          3 * L + L * Real.log (L⁻¹) + C_2 * (1 / T) + Real.log (Real.log x) / Real.log x := by
        field_simp [hlogx0.ne', hT0.ne']
        ring
      have hlogLinv : Real.log (L⁻¹) ≤ M₀ := by
        rw [Real.log_inv, hLdef, Real.log_mul (by linarith) (Real.exp_pos _).ne',
          Real.log_exp]
        have hlogCE : 0 < Real.log C_E := Real.log_pos hCE1
        linarith
      have hLterm : 3 * L + L * Real.log (L⁻¹) ≤ 3 * C_E * ((M₀ + 1) * Real.exp (-M₀)) := by
        have h1 : L * Real.log (L⁻¹) ≤ L * M₀ := mul_le_mul_of_nonneg_left hlogLinv hLpos.le
        have h2' : 3 * L + L * M₀ = (M₀ + 3) * L := by ring
        have h3' : M₀ + 3 ≤ 3 * (M₀ + 1) := by linarith
        have h4' := mul_le_mul_of_nonneg_right h3' hLpos.le
        have h5' : 3 * (M₀ + 1) * L = 3 * C_E * ((M₀ + 1) * Real.exp (-M₀)) := by
          rw [hLdef]; ring
        linarith
      linarith
  -- Combine with `complex_key_proposition` and multiply by `x`
  have hdiv : (1 / x) * ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n‖ ≤
      C * ((M₀ + 1) * Real.exp (-M₀) + 1 / T + Real.log (Real.log x) / Real.log x) := by
    have hnnM : 0 ≤ (M₀ + 1) * Real.exp (-M₀) := by positivity
    have hcoef1 : 3 * C_E ≤ C := by rw [hCdef]; linarith
    have hcoef2 : C_2 + CK ≤ C := by rw [hCdef]; linarith
    have hcoef3 : 1 + CK ≤ C := by rw [hCdef]; linarith
    have h1 : 3 * C_E * ((M₀ + 1) * Real.exp (-M₀)) ≤ C * ((M₀ + 1) * Real.exp (-M₀)) :=
      mul_le_mul_of_nonneg_right hcoef1 hnnM
    have h2 : (C_2 + CK) * (1 / T) ≤ C * (1 / T) :=
      mul_le_mul_of_nonneg_right hcoef2 hTinv0
    have h3 : (1 + CK) * (Real.log (Real.log x) / Real.log x) ≤
        C * (Real.log (Real.log x) / Real.log x) :=
      mul_le_mul_of_nonneg_right hcoef3 hLL0
    have hMain' : (1 / x) * ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n‖ ≤
        (2 / Real.log x) * (∫ α in (0 : ℝ)..1, g α) +
          (CK * (1 / T) + CK * (Real.log (Real.log x) / Real.log x)) := by
      simpa [mul_add] using hMain
    have h2' : C_2 * (1 / T) + CK * (1 / T) ≤ C * (1 / T) := by
      simpa [add_mul] using h2
    have h3' : Real.log (Real.log x) / Real.log x +
        CK * (Real.log (Real.log x) / Real.log x) ≤
        C * (Real.log (Real.log x) / Real.log x) := by
      simpa [add_mul, one_mul] using h3
    calc (1 / x) * ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n‖
        ≤ (2 / Real.log x) * (∫ α in (0 : ℝ)..1, g α) +
            (CK * (1 / T) + CK * (Real.log (Real.log x) / Real.log x)) := hMain'
      _ ≤ (3 * C_E * ((M₀ + 1) * Real.exp (-M₀)) + C_2 * (1 / T) +
            Real.log (Real.log x) / Real.log x) +
            (CK * (1 / T) + CK * (Real.log (Real.log x) / Real.log x)) :=
          add_le_add_right hIntegralBound _
      _ = 3 * C_E * ((M₀ + 1) * Real.exp (-M₀)) +
            (C_2 * (1 / T) + CK * (1 / T)) +
            (Real.log (Real.log x) / Real.log x +
              CK * (Real.log (Real.log x) / Real.log x)) := by ring
      _ ≤ C * ((M₀ + 1) * Real.exp (-M₀)) + C * (1 / T) +
            C * (Real.log (Real.log x) / Real.log x) :=
          add_le_add (add_le_add h1 h2') h3'
      _ = C * ((M₀ + 1) * Real.exp (-M₀) + 1 / T +
            Real.log (Real.log x) / Real.log x) := by ring
  have hmulx := mul_le_mul_of_nonneg_left hdiv hx0.le
  have hlhs : x * ((1 / x) * ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n‖) =
      ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n‖ := by
    field_simp [hx0.ne']
  rw [hlhs] at hmulx
  calc ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n‖
      ≤ x * (C * ((M₀ + 1) * Real.exp (-M₀) + 1 / T +
          Real.log (Real.log x) / Real.log x)) := hmulx
    _ = C * x * ((M₀ + 1) * Real.exp (-M₀) + 1 / T +
          Real.log (Real.log x) / Real.log x) := by ring

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
