import Mathlib
import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.Preliminaries
import ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux.Definitions
import ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux.PNTError
import ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux.MertensProduct
import ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux.MaximumPrinciple
import SelbergSieve.Impl.GreenTao.ChenCount.SiftedLower.SieveDensity.MertensFirst

/-!
# Granville–Soundararajan, Lemma 3.2

Mean-square bound for `F'(1+α+iy)/(1+α+iy)`, where `F` is the Euler product over the primes
`p ≤ x` of a multiplicative function `0 ≤ f ≤ 1`.  We follow §3b of Granville and
Soundararajan, *Decay of mean-values of multiplicative functions* (`arXiv:math/9911246`).

The paper uses the Montgomery–Vaughan mean value theorem with the individual weights `T + n`
and Plancherel's formula.  Both are obtained here from the positivity of explicit kernels:

* `mv_tsum`: the weighted mean value inequality, from a Gaussian kernel;
* `plancherel_le`: a one-sided Plancherel inequality for Dirichlet series, from the Cauchy
  kernel and Abel summation.

The main statement is `HalaszDerivativeMeanSquareStatement`, proved by
`halaszDerivativeMeanSquare`.
-/

noncomputable section

open scoped Classical BigOperators Real ComplexConjugate
open MeasureTheory Set Filter Topology
open ArithmeticFunction (moebius)
open ErdosDiscrepancy.Specs.Statements

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux

namespace DerivativeMeanSquare

/-! ### Oscillating factors -/

/-- `n^{-iy}`. -/
def osc (y : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (((-(y * Real.log n) : ℝ) : ℂ) * Complex.I)

lemma norm_osc (y : ℝ) (n : ℕ) : ‖osc y n‖ = 1 := by
  rw [osc, Complex.norm_exp_ofReal_mul_I]

lemma continuous_osc (n : ℕ) : Continuous (fun y => osc y n) := by
  unfold osc
  fun_prop

lemma osc_mul_conj (y : ℝ) (n m : ℕ) :
    osc y n * conj (osc y m) =
      Complex.exp (((-(y * (Real.log n - Real.log m)) : ℝ) : ℂ) * Complex.I) := by
  unfold osc
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma summable_mul_osc (b : ℕ → ℂ) (hb : Summable (fun n => ‖b n‖)) (y : ℝ) :
    Summable (fun n => b n * osc y n) :=
  Summable.of_norm (hb.congr fun n => by rw [norm_mul, norm_osc, mul_one])

lemma continuous_tsum_osc (b : ℕ → ℂ) (hb : Summable (fun n => ‖b n‖)) :
    Continuous (fun y => ∑' n, b n * osc y n) :=
  continuous_tsum (fun n => continuous_const.mul (continuous_osc n)) hb
    (fun n y => by rw [norm_mul, norm_osc, mul_one])

lemma norm_tsum_osc_le (b : ℕ → ℂ) (hb : Summable (fun n => ‖b n‖)) (y : ℝ) :
    ‖∑' n, b n * osc y n‖ ≤ ∑' n, ‖b n‖ :=
  tsum_of_norm_bounded hb.hasSum (fun n => by rw [norm_mul, norm_osc, mul_one])

lemma tendsto_sum_Icc (u : ℕ → ℂ) (h0 : u 0 = 0) (hu : Summable u) :
    Tendsto (fun N => ∑ n ∈ Finset.Icc 1 N, u n) atTop (𝓝 (∑' n, u n)) := by
  have h := hu.hasSum.tendsto_sum_nat
  have h2 := h.comp (tendsto_add_atTop_nat 1)
  refine h2.congr fun N => ?_
  show ∑ n ∈ Finset.range (N + 1), u n = _
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos N), h0, zero_add]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext n
  simp only [Finset.mem_Ico, Finset.mem_Icc]
  omega

/-! ### Comparison of sums with integrals -/

lemma sum_Ioc_le_integral (f : ℝ → ℝ) (a N : ℕ) (haN : a ≤ N)
    (hf : AntitoneOn f (Set.Icc (a : ℝ) N)) :
    ∑ n ∈ Finset.Ioc a N, f n ≤ ∫ t in (a : ℝ)..N, f t := by
  have e : Finset.Ioc a N = (Finset.Ico a N).image (· + 1) := by
    ext m
    simp only [Finset.mem_Ioc, Finset.mem_image, Finset.mem_Ico]
    constructor
    · intro h
      exact ⟨m - 1, by omega, by omega⟩
    · rintro ⟨b, hb, rfl⟩
      omega
  rw [e, Finset.sum_image (fun b _ c _ h => by simpa using h)]
  exact AntitoneOn.sum_le_integral_Ico haN hf

lemma sum_rpow_Ioc (β : ℝ) (hβ : 0 < β) (a N : ℕ) (ha : 1 ≤ a) (haN : a ≤ N) :
    ∑ n ∈ Finset.Ioc a N, (n : ℝ) ^ (-(1 + β)) ≤ ((a : ℝ) ^ (-β) - (N : ℝ) ^ (-β)) / β := by
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have haN' : (a : ℝ) ≤ N := by exact_mod_cast haN
  have hanti : AntitoneOn (fun t : ℝ => t ^ (-(1 + β))) (Set.Icc (a : ℝ) N) := by
    intro s hs t _ hst
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le ha0 hs.1) hst (by linarith)
  refine le_trans (sum_Ioc_le_integral (fun t : ℝ => t ^ (-(1 + β))) a N haN hanti) ?_
  have h0 : (0 : ℝ) ∉ Set.uIcc (a : ℝ) N := by
    rw [Set.uIcc_of_le haN']
    exact fun h => absurd h.1 (not_le.mpr ha0)
  rw [integral_rpow (Or.inr ⟨by intro h; linarith, h0⟩)]
  have e : -(1 + β) + 1 = -β := by ring
  rw [e, div_neg, ← neg_div, neg_sub]

lemma tsum_rpow_le (β : ℝ) (hβ : 0 < β) :
    ∑' n : ℕ, (n : ℝ) ^ (-(1 + β)) ≤ 1 + 1 / β := by
  refine Real.tsum_le_of_sum_range_le (fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _) ?_
  intro N
  have h1 : ∑ n ∈ Finset.range N, (n : ℝ) ^ (-(1 + β)) ≤
      ∑ n ∈ Finset.range (max N 1 + 1), (n : ℝ) ^ (-(1 + β)) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun i _ _ => Real.rpow_nonneg (Nat.cast_nonneg i) _)
  have h2 : Finset.range (max N 1 + 1) = insert 0 (insert 1 (Finset.Ioc 1 (max N 1))) := by
    ext n
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioc]
    omega
  have h3 : ∑ n ∈ Finset.range (max N 1 + 1), (n : ℝ) ^ (-(1 + β)) =
      1 + ∑ n ∈ Finset.Ioc 1 (max N 1), (n : ℝ) ^ (-(1 + β)) := by
    rw [h2, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have hz : ((0 : ℕ) : ℝ) ^ (-(1 + β)) = 0 := by
      rw [Nat.cast_zero, Real.zero_rpow (by intro h; linarith)]
    rw [hz, Nat.cast_one, Real.one_rpow, zero_add]
  have h4 := sum_rpow_Ioc β hβ 1 (max N 1) le_rfl (le_max_right _ _)
  rw [Nat.cast_one, Real.one_rpow] at h4
  have h5 : (1 - ((max N 1 : ℕ) : ℝ) ^ (-β)) / β ≤ 1 / β := by
    refine div_le_div_of_nonneg_right ?_ hβ.le
    linarith [Real.rpow_nonneg (Nat.cast_nonneg (max N 1)) (-β)]
  linarith

/-! ### The Gaussian kernel and the weighted mean value inequality -/

lemma norm_gauss_integral (T c l : ℝ) (hT : 0 < T) :
    ‖∫ y : ℝ, Complex.exp (((-(y * l) : ℝ) : ℂ) * Complex.I) *
      ((Real.exp (-((y - c) ^ 2 / (2 * T ^ 2))) : ℝ) : ℂ)‖ =
      Real.sqrt (2 * π) * T * Real.exp (-((T * l) ^ 2 / 2)) := by
  set G : ℝ → ℂ := fun y => Complex.exp (((-(y * l) : ℝ) : ℂ) * Complex.I) *
      ((Real.exp (-((y - c) ^ 2 / (2 * T ^ 2))) : ℝ) : ℂ) with hG
  have hb : 0 < (((1 / (2 * T ^ 2) : ℝ)) : ℂ).re := by
    rw [Complex.ofReal_re]
    positivity
  have h1 : ∫ y, G y = ∫ x, G (x + c) := (integral_add_right_eq_self G c).symm
  have hT' : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  have h2 : ∀ x, G (x + c) = Complex.exp (((-(c * l) : ℝ) : ℂ) * Complex.I) *
      (Complex.exp (Complex.I * ((-l : ℝ) : ℂ) * (x : ℂ)) *
        Complex.exp (-(((1 / (2 * T ^ 2) : ℝ)) : ℂ) * (x : ℂ) ^ 2)) := by
    intro x
    simp only [hG]
    rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  rw [h1, integral_congr_ae (Eventually.of_forall h2), integral_mul_left,
    fourierIntegral_gaussian hb]
  have h3 : (π : ℂ) / (((1 / (2 * T ^ 2) : ℝ)) : ℂ) = ((2 * π * T ^ 2 : ℝ) : ℂ) := by
    push_cast
    field_simp
    ring
  have h4 : -(((-l : ℝ)) : ℂ) ^ 2 / (4 * (((1 / (2 * T ^ 2) : ℝ)) : ℂ)) =
      ((-((T * l) ^ 2 / 2) : ℝ) : ℂ) := by
    push_cast
    field_simp
    ring
  rw [h3, h4, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, ← Complex.ofReal_exp,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  congr 1
  rw [Complex.norm_eq_abs, Complex.abs_cpow_eq_rpow_re_of_pos (by positivity)]
  rw [show ((1 : ℂ) / 2).re = (1 / 2 : ℝ) by norm_num, ← Real.sqrt_eq_rpow,
    Real.sqrt_mul (by positivity), Real.sqrt_sq hT.le]

lemma sum_exp_le (n N : ℕ) (hn : 1 ≤ n) (T : ℝ) (hT : 1 ≤ T) :
    ∑ m ∈ Finset.Icc 1 N, Real.exp (-((T * (Real.log n - Real.log m)) ^ 2 / 2)) ≤
      Real.exp 2 * (1 + 2 * n / T) := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set g : ℕ → ℝ := fun m => Real.exp (-(2 * T * |Real.log n - Real.log m|)) with hg
  have h1 : ∀ m ∈ Finset.Icc 1 N,
      Real.exp (-((T * (Real.log n - Real.log m)) ^ 2 / 2)) ≤ Real.exp 2 * g m := by
    intro m _
    simp only [hg]
    rw [← Real.exp_add, Real.exp_le_exp]
    have h := sq_nonneg (T * |Real.log n - Real.log m| - 2)
    have e : (T * |Real.log n - Real.log m|) ^ 2 = (T * (Real.log n - Real.log m)) ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs]
    nlinarith
  refine le_trans (Finset.sum_le_sum h1) ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have hsplit : ∑ m ∈ Finset.Icc 1 N, g m ≤
      ∑ m ∈ Finset.Icc 1 n, g m + ∑ m ∈ Finset.Ioc n (max n N), g m := by
    rw [← Finset.sum_union]
    · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => (Real.exp_pos _).le)
      intro m hm
      rw [Finset.mem_Icc] at hm
      rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
      omega
    · rw [Finset.disjoint_left]
      intro m h1 h2
      rw [Finset.mem_Icc] at h1
      rw [Finset.mem_Ioc] at h2
      omega
  have hA : ∑ m ∈ Finset.Icc 1 n, g m ≤ 1 + n / (2 * T) := by
    set r : ℝ := Real.exp (-(2 * T / n)) with hr
    have hr0 : 0 ≤ r := (Real.exp_pos _).le
    have hu : 0 < 2 * T / n := by positivity
    have hr1 : r < 1 := by
      rw [hr, Real.exp_lt_one_iff]
      linarith
    have h2 : ∀ m ∈ Finset.Icc 1 n, g m ≤ r ^ (n - m) := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hm.1
      have hmn : (m : ℝ) ≤ n := by exact_mod_cast hm.2
      have hlog : Real.log m ≤ Real.log n := Real.log_le_log hm0 hmn
      have hl : ((n : ℝ) - m) / n ≤ Real.log n - Real.log m := by
        have h := Real.log_le_sub_one_of_pos (div_pos hm0 hn0)
        rw [Real.log_div hm0.ne' hn0.ne'] at h
        have e : ((n : ℝ) - m) / n = 1 - (m : ℝ) / n := by
          rw [sub_div, div_self hn0.ne']
        linarith
      simp only [hg, hr]
      rw [← Real.exp_nat_mul, Real.exp_le_exp, abs_of_nonneg (by linarith), Nat.cast_sub hm.2]
      have e : ((n : ℝ) - m) * -(2 * T / n) = -(2 * T * (((n : ℝ) - m) / n)) := by ring
      rw [e, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_left hl (by positivity)
    refine le_trans (Finset.sum_le_sum h2) ?_
    have h3 : ∑ m ∈ Finset.Icc 1 n, r ^ (n - m) = ∑ k ∈ Finset.range n, r ^ k := by
      rw [← Finset.sum_range_reflect (fun k => r ^ k) n, ← Nat.Ico_succ_right,
        Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_congr (by simp) fun k _ => ?_
      show r ^ (n - (1 + k)) = r ^ (n - 1 - k)
      congr 1
      omega
    rw [h3]
    have h4 : ∑ k ∈ Finset.range n, r ^ k ≤ (1 - r)⁻¹ := by
      rw [← tsum_geometric_of_lt_one hr0 hr1]
      exact sum_le_tsum _ (fun i _ => pow_nonneg hr0 i) (summable_geometric_of_lt_one hr0 hr1)
    refine le_trans h4 ?_
    have hr2 : r ≤ (1 + 2 * T / n)⁻¹ := by
      rw [hr, Real.exp_neg]
      exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (2 * T / n)])
    have h5 : (2 * T / n) / (1 + 2 * T / n) ≤ 1 - r := by
      have h1u : (1 + 2 * T / n) ≠ 0 := by positivity
      have e : (2 * T / n) / (1 + 2 * T / n) = 1 - (1 + 2 * T / n)⁻¹ := by
        rw [eq_sub_iff_add_eq, inv_eq_one_div, div_add_div_same, add_comm, div_self h1u]
      linarith
    have h6 : (1 - r)⁻¹ ≤ ((2 * T / n) / (1 + 2 * T / n))⁻¹ :=
      inv_anti₀ (div_pos hu (by positivity)) h5
    refine le_trans h6 (le_of_eq ?_)
    have h1u : (n : ℝ) + 2 * T ≠ 0 := by positivity
    rw [inv_div]
    field_simp
    ring
  have hB : ∑ m ∈ Finset.Ioc n (max n N), g m ≤ n / T := by
    set M := max n N with hM
    have hnM : n ≤ M := le_max_left _ _
    have hM0 : (0 : ℝ) < M := lt_of_lt_of_le hn0 (by exact_mod_cast hnM)
    have h2 : ∑ m ∈ Finset.Ioc n M, g m =
        (n : ℝ) ^ (2 * T) * ∑ m ∈ Finset.Ioc n M, (m : ℝ) ^ (-(1 + (2 * T - 1))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm' := (Finset.mem_Ioc.mp hm).1
      have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hle : Real.log n ≤ Real.log (m : ℝ) :=
        Real.log_le_log hn0 (by exact_mod_cast (by omega : n ≤ m))
      simp only [hg]
      rw [abs_of_nonpos (by linarith), Real.rpow_def_of_pos hn0, Real.rpow_def_of_pos hm0,
        ← Real.exp_add]
      congr 1
      ring
    have h3 := sum_rpow_Ioc (2 * T - 1) (by linarith) n M hn hnM
    rw [h2]
    have h4 : ((n : ℝ) ^ (-(2 * T - 1)) - (M : ℝ) ^ (-(2 * T - 1))) / (2 * T - 1) ≤
        (n : ℝ) ^ (-(2 * T - 1)) / (2 * T - 1) := by
      refine div_le_div_of_nonneg_right ?_ (by linarith)
      linarith [Real.rpow_nonneg hM0.le (-(2 * T - 1))]
    refine le_trans (mul_le_mul_of_nonneg_left (le_trans h3 h4)
      (Real.rpow_nonneg hn0.le _)) ?_
    have h5 : (n : ℝ) ^ (2 * T) * (n : ℝ) ^ (-(2 * T - 1)) = n := by
      rw [← Real.rpow_add hn0, show 2 * T + -(2 * T - 1) = 1 by ring, Real.rpow_one]
    rw [mul_div_assoc', h5]
    exact div_le_div_of_nonneg_left hn0.le hT0 (by linarith)
  have e : (n : ℝ) / (2 * T) = (n / T) / 2 := by
    rw [div_div, mul_comm]
  have e2 : 2 * (n : ℝ) / T = 2 * (n / T) := by ring
  have h0 : 0 ≤ (n : ℝ) / T := by positivity
  linarith

/-- The constant of the weighted mean value inequality. -/
def K0 : ℝ := Real.exp (1 / 2) * Real.sqrt (2 * π) * Real.exp 2 * 2

lemma K0_pos : 0 < K0 := by
  unfold K0
  positivity

lemma mv_finite (b : ℕ → ℂ) (N : ℕ) (T c : ℝ) (hT : 1 ≤ T) :
    ∫ y in (c - T)..(c + T), ‖∑ n ∈ Finset.Icc 1 N, b n * osc y n‖ ^ 2 ≤
      K0 * ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2 * (T + n) := by
  have hT0 : (0 : ℝ) < T := by linarith
  set S : ℝ → ℂ := fun y => ∑ n ∈ Finset.Icc 1 N, b n * osc y n with hS
  set w : ℝ → ℝ := fun y => Real.exp (-((y - c) ^ 2 / (2 * T ^ 2))) with hw
  have hwint : Integrable w := by
    have h := (integrable_exp_neg_mul_sq (b := 1 / (2 * T ^ 2)) (by positivity)).comp_sub_right c
    refine h.congr (Eventually.of_forall fun y => ?_)
    simp only [hw]
    congr 1
    ring
  have hScont : Continuous S := by
    rw [hS]
    exact continuous_finset_sum _ fun n _ => continuous_const.mul (continuous_osc n)
  have hwcont : Continuous w := by
    rw [hw]
    fun_prop
  have hSb : ∀ y, ‖S y‖ ≤ ∑ n ∈ Finset.Icc 1 N, ‖b n‖ := fun y => by
    refine norm_sum_le_of_le _ fun n _ => ?_
    rw [norm_mul, norm_osc, mul_one]
  have hSw : Integrable (fun y => ‖S y‖ ^ 2 * w y) := by
    refine (hwint.const_mul ((∑ n ∈ Finset.Icc 1 N, ‖b n‖) ^ 2)).mono'
      ((hScont.norm.pow 2).mul hwcont).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hSb y) 2)
      (Real.exp_pos _).le
  have h1 : ∫ y in (c - T)..(c + T), ‖S y‖ ^ 2 ≤
      Real.exp (1 / 2) * ∫ y, ‖S y‖ ^ 2 * w y := by
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_mul_left]
    refine le_trans (setIntegral_mono_on ?_ (hSw.const_mul _).integrableOn measurableSet_Ioc
      fun y hy => ?_) (setIntegral_le_integral (hSw.const_mul _)
      (Eventually.of_forall fun y => ?_))
    · exact ((hScont.norm.pow 2).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    · have h2 : Real.exp (-(1 / 2)) ≤ w y := by
        simp only [hw]
        rw [Real.exp_le_exp, neg_le_neg_iff, div_le_iff₀ (by positivity)]
        have : (y - c) ^ 2 ≤ T ^ 2 := by
          refine sq_le_sq' ?_ ?_ <;> linarith [hy.1, hy.2]
        linarith
      have h3 : Real.exp (1 / 2) * Real.exp (-(1 / 2)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc ‖S y‖ ^ 2 = Real.exp (1 / 2) * (‖S y‖ ^ 2 * Real.exp (-(1 / 2))) := by
            rw [mul_left_comm, h3, mul_one]
        _ ≤ Real.exp (1 / 2) * (‖S y‖ ^ 2 * w y) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
              (Real.exp_pos _).le
    · exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
  set E : ℕ → ℕ → ℝ :=
    fun n m => Real.exp (-((T * (Real.log n - Real.log m)) ^ 2 / 2)) with hE
  have h4 : ∫ y, ‖S y‖ ^ 2 * w y ≤ Real.sqrt (2 * π) * T *
      ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, ‖b n‖ * ‖b m‖ * E n m := by
    set J : ℕ → ℕ → ℂ := fun n m => ∫ y : ℝ,
      Complex.exp (((-(y * (Real.log n - Real.log m)) : ℝ) : ℂ) * Complex.I) * (w y : ℂ) with hJ
    have hJint : ∀ n m : ℕ, Integrable (fun y : ℝ => b n * conj (b m) *
        (Complex.exp (((-(y * (Real.log n - Real.log m)) : ℝ) : ℂ) * Complex.I) * (w y : ℂ))) := by
      intro n m
      refine Integrable.const_mul ?_ _
      refine hwint.mono' (Continuous.aestronglyMeasurable (by fun_prop))
        (Eventually.of_forall fun y => ?_)
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
    have h5 : ((∫ y, ‖S y‖ ^ 2 * w y : ℝ) : ℂ) =
        ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, b n * conj (b m) * J n m := by
      refine (integral_ofReal (𝕜 := ℂ)).symm.trans ?_
      have e : ∀ y, ((‖S y‖ ^ 2 * w y : ℝ) : ℂ) =
          ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, b n * conj (b m) *
            (Complex.exp (((-(y * (Real.log n - Real.log m)) : ℝ) : ℂ) * Complex.I) *
              (w y : ℂ)) := by
        intro y
        rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj']
        simp only [hS]
        rw [map_sum, Finset.sum_mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [map_mul, ← osc_mul_conj]
        ring
      refine (integral_congr_ae (Eventually.of_forall e)).trans ?_
      rw [integral_finset_sum _ (fun n _ => integrable_finset_sum _ fun m _ => hJint n m)]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [integral_finset_sum _ (fun m _ => hJint n m)]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [integral_mul_left]
    have h6 : ‖((∫ y, ‖S y‖ ^ 2 * w y : ℝ) : ℂ)‖ = ∫ y, ‖S y‖ ^ 2 * w y := by
      rw [Complex.norm_real, Real.norm_of_nonneg
        (integral_nonneg fun y => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
    rw [← h6, h5]
    have h7 : ∀ n m : ℕ, ‖J n m‖ = Real.sqrt (2 * π) * T * E n m := fun n m => by
      simp only [hJ, hE, hw]
      exact norm_gauss_integral T c _ hT0
    rw [Finset.mul_sum]
    refine norm_sum_le_of_le _ fun n _ => ?_
    rw [Finset.mul_sum]
    refine norm_sum_le_of_le _ fun m _ => ?_
    rw [norm_mul, norm_mul, RCLike.norm_conj, h7]
    exact le_of_eq (by ring)
  have h8 : ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, ‖b n‖ * ‖b m‖ * E n m ≤
      ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2 * ∑ m ∈ Finset.Icc 1 N, E n m := by
    have hsym : ∀ n m, E n m = E m n := fun n m => by
      simp only [hE]
      congr 1
      ring
    have h9 : ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, ‖b m‖ ^ 2 * E n m =
        ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2 * ∑ m ∈ Finset.Icc 1 N, E n m := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by rw [hsym m n]
    have h10 : ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, ‖b n‖ * ‖b m‖ * E n m ≤
        ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
          (‖b n‖ ^ 2 * E n m / 2 + ‖b m‖ ^ 2 * E n m / 2) := by
      refine Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun m _ => ?_
      have h := two_mul_le_add_sq ‖b n‖ ‖b m‖
      have hE0 : 0 ≤ E n m := (Real.exp_pos _).le
      nlinarith [mul_le_mul_of_nonneg_right h hE0]
    refine le_trans h10 (le_of_eq ?_)
    simp only [Finset.sum_add_distrib, ← Finset.sum_div]
    rw [h9]
    have e : ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, ‖b n‖ ^ 2 * E n m =
        ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2 * ∑ m ∈ Finset.Icc 1 N, E n m :=
      Finset.sum_congr rfl fun n _ => by rw [Finset.mul_sum]
    rw [e]
    ring
  have h11 : ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2 * ∑ m ∈ Finset.Icc 1 N, E n m ≤
      ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2 * (Real.exp 2 * (1 + 2 * n / T)) := by
    refine Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    exact sum_exp_le n N (Finset.mem_Icc.mp hn).1 T hT
  have h12 : Real.sqrt (2 * π) * T *
      ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2 * (Real.exp 2 * (1 + 2 * n / T)) ≤
      Real.sqrt (2 * π) * Real.exp 2 * 2 * ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2 * (T + n) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ => ?_
    have e : Real.sqrt (2 * π) * T * (‖b n‖ ^ 2 * (Real.exp 2 * (1 + 2 * n / T))) =
        Real.sqrt (2 * π) * Real.exp 2 * ‖b n‖ ^ 2 * (T + 2 * n) := by
      field_simp
      ring
    rw [e]
    have h0 : 0 ≤ Real.sqrt (2 * π) * Real.exp 2 * ‖b n‖ ^ 2 := by positivity
    have : T + 2 * (n : ℝ) ≤ 2 * (T + n) := by linarith
    refine le_trans (mul_le_mul_of_nonneg_left this h0) (le_of_eq (by ring))
  have h13 := le_trans h4 (mul_le_mul_of_nonneg_left (le_trans h8 h11) (by positivity))
  refine le_trans h1 (le_trans (mul_le_mul_of_nonneg_left (le_trans h13 h12)
    (Real.exp_pos _).le) (le_of_eq ?_))
  unfold K0
  ring

/-- **Weighted mean value inequality** (the form of Montgomery–Vaughan used in the paper). -/
lemma mv_tsum (b : ℕ → ℂ) (h0 : b 0 = 0) (hb : Summable (fun n => ‖b n‖))
    (hb2 : Summable (fun n => ‖b n‖ ^ 2)) (hbn : Summable (fun n : ℕ => ‖b n‖ ^ 2 * n))
    (T c : ℝ) (hT : 1 ≤ T) :
    ∫ y in (c - T)..(c + T), ‖∑' n, b n * osc y n‖ ^ 2 ≤
      K0 * (T * ∑' n, ‖b n‖ ^ 2 + ∑' n : ℕ, ‖b n‖ ^ 2 * n) := by
  have hlim : Tendsto
      (fun N => ∫ y in (c - T)..(c + T), ‖∑ n ∈ Finset.Icc 1 N, b n * osc y n‖ ^ 2) atTop
      (𝓝 (∫ y in (c - T)..(c + T), ‖∑' n, b n * osc y n‖ ^ 2)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => (∑' n, ‖b n‖) ^ 2) (Eventually.of_forall fun N => ?_)
      (Eventually.of_forall fun N => Eventually.of_forall fun y _ => ?_)
      intervalIntegrable_const (Eventually.of_forall fun y _ => ?_)
    · exact ((continuous_finset_sum _ fun n _ =>
        continuous_const.mul (continuous_osc n)).norm.pow 2).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      refine le_trans (norm_sum_le _ _) ?_
      refine le_trans (Finset.sum_le_sum fun n _ =>
        le_of_eq (show ‖b n * osc y n‖ = ‖b n‖ by rw [norm_mul, norm_osc, mul_one])) ?_
      exact sum_le_tsum _ (fun _ _ => norm_nonneg _) hb
    · exact (tendsto_sum_Icc (fun n => b n * osc y n) (show b 0 * osc y 0 = 0 by rw [h0, zero_mul])
        (summable_mul_osc b hb y)).norm.pow 2
  refine le_of_tendsto' hlim fun N => le_trans (mv_finite b N T c hT)
    (mul_le_mul_of_nonneg_left ?_ K0_pos.le)
  have e : ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2 * (T + n) =
      T * ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2 + ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2 * (n : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ => by ring
  rw [e]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (sum_le_tsum _ (fun _ _ => sq_nonneg _) hb2) (by linarith))
    (sum_le_tsum _ (fun _ _ => by positivity) hbn)

/-! ### Summation over blocks -/

lemma sum_inv_sq_le_two (K : ℕ) : ∑ k ∈ Finset.range K, (((k : ℝ) + 1) ^ 2)⁻¹ ≤ 2 := by
  have h : ∀ K : ℕ, ∑ k ∈ Finset.range K, (((k : ℝ) + 1) ^ 2)⁻¹ ≤ 2 - 2 / ((K : ℝ) + 1) := by
    intro K
    induction K with
    | zero => norm_num
    | succ K ih =>
      rw [Finset.sum_range_succ]
      have h : (((K : ℝ) + 1) ^ 2)⁻¹ ≤ 2 / ((K : ℝ) + 1) - 2 / ((K : ℝ) + 2) := by
        have h1 : (K : ℝ) + 1 ≠ 0 := by positivity
        have h2 : (K : ℝ) + 2 ≠ 0 := by positivity
        have e : 2 / ((K : ℝ) + 1) - 2 / ((K : ℝ) + 2) =
            2 / (((K : ℝ) + 1) * ((K : ℝ) + 2)) := by
          rw [div_sub_div _ _ h1 h2]
          congr 1
          ring
        rw [e, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) K]
      have e2 : (K : ℝ) + 1 + 1 = K + 2 := by ring
      push_cast
      rw [e2]
      linarith
  refine le_trans (h K) ?_
  have : (0 : ℝ) ≤ 2 / (K + 1) := by positivity
  linarith

lemma integral_Ioi_le_of_blocks (h : ℝ → ℝ) (hh : Integrable h) (a T S : ℝ) (hT : 0 < T)
    (hS : ∀ K : ℕ, ∑ k ∈ Finset.range K, ∫ y in (a + k * T)..(a + (k + 1) * T), h y ≤ S) :
    ∫ y in Ioi a, h y ≤ S := by
  have hlim := intervalIntegral_tendsto_integral_Ioi (μ := volume) (f := h)
    (b := fun K : ℕ => a + K * T) (l := atTop) a hh.integrableOn
    (tendsto_atTop_add_const_left _ _
      (Tendsto.atTop_mul_const hT tendsto_natCast_atTop_atTop))
  refine le_of_tendsto' hlim fun K => ?_
  have h1 := intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => a + k * T)
    (n := K) (f := h) (μ := volume) (fun k _ => hh.intervalIntegrable)
  simp only [Nat.cast_zero, zero_mul, add_zero] at h1
  rw [← h1]
  simpa only [Nat.cast_add, Nat.cast_one] using hS K

lemma tail_bound (D : ℝ → ℂ) (hD : Continuous D) (B T : ℝ) (hT : 1 ≤ T)
    (hMV : ∀ c, ∫ y in (c - T)..(c + T), ‖D y‖ ^ 2 ≤ B)
    (h : ℝ → ℝ) (hh : Integrable h) (hle : ∀ y, T ≤ y → h y ≤ ‖D y‖ ^ 2 / y ^ 2) :
    ∫ y in Ioi T, h y ≤ 2 * B / T ^ 2 := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hB : 0 ≤ B := le_trans
    (intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _) (hMV 0)
  refine integral_Ioi_le_of_blocks h hh T T _ hT0 fun K => ?_
  have hblock : ∀ k : ℕ, ∫ y in (T + k * T)..(T + (k + 1) * T), h y ≤
      B / T ^ 2 * (((k : ℝ) + 1) ^ 2)⁻¹ := by
    intro k
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hle1 : T + k * T ≤ T + (k + 1) * T := by nlinarith
    have hpos : 0 < ((k : ℝ) + 1) * T := by positivity
    have h1 : ∫ y in (T + k * T)..(T + (k + 1) * T), h y ≤
        ∫ y in (T + k * T)..(T + (k + 1) * T), ‖D y‖ ^ 2 / (((k : ℝ) + 1) * T) ^ 2 := by
      refine intervalIntegral.integral_mono_on hle1 hh.intervalIntegrable
        (((hD.norm.pow 2).div_const _).intervalIntegrable _ _) fun y hy => ?_
      have hy1 : ((k : ℝ) + 1) * T ≤ y := by
        have := hy.1
        nlinarith
      have hyT : T ≤ y := le_trans (by nlinarith) hy1
      refine le_trans (hle y hyT) ?_
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (pow_le_pow_left₀ hpos.le hy1 2)
    have h2 : ∫ y in (T + k * T)..(T + (k + 1) * T), ‖D y‖ ^ 2 ≤ B := by
      refine le_trans ?_ (hMV (T + k * T + T))
      have e : T + k * T + T - T = T + k * T := by ring
      rw [e]
      exact intervalIntegral.integral_mono_interval le_rfl hle1 (by nlinarith)
        (Eventually.of_forall fun _ => sq_nonneg _) ((hD.norm.pow 2).intervalIntegrable _ _)
    rw [intervalIntegral.integral_div] at h1
    refine le_trans h1 ?_
    rw [div_le_iff₀ (by positivity)]
    have e : B / T ^ 2 * (((k : ℝ) + 1) ^ 2)⁻¹ * (((k : ℝ) + 1) * T) ^ 2 = B := by
      have h1 : ((k : ℝ) + 1) ^ 2 ≠ 0 := pow_ne_zero 2 (by positivity)
      have h3 : T ^ 2 ≠ 0 := pow_ne_zero 2 hT0.ne'
      calc B / T ^ 2 * (((k : ℝ) + 1) ^ 2)⁻¹ * (((k : ℝ) + 1) * T) ^ 2
          = B * ((T ^ 2)⁻¹ * T ^ 2) * ((((k : ℝ) + 1) ^ 2)⁻¹ * ((k : ℝ) + 1) ^ 2) := by
            rw [mul_pow, div_eq_mul_inv]
            ring
        _ = B := by rw [inv_mul_cancel₀ h3, inv_mul_cancel₀ h1, mul_one, mul_one]
    rw [e]
    exact h2
  refine le_trans (Finset.sum_le_sum fun k _ => hblock k) ?_
  rw [← Finset.mul_sum]
  refine le_trans (mul_le_mul_of_nonneg_left (sum_inv_sq_le_two K) (by positivity))
    (le_of_eq (by ring))

lemma unit_bound (D : ℝ → ℂ) (hD : Continuous D) (B : ℝ)
    (hMV : ∀ c, ∫ y in (c - 1)..(c + 1), ‖D y‖ ^ 2 ≤ B)
    (h : ℝ → ℝ) (hh : Integrable h) (hle : ∀ y, h y ≤ ‖D y‖ ^ 2 / (1 + y ^ 2)) :
    ∫ y in Ioi 0, h y ≤ 4 * B := by
  have hB : 0 ≤ B := le_trans
    (intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _) (hMV 0)
  refine integral_Ioi_le_of_blocks h hh 0 1 _ one_pos fun K => ?_
  have hblock : ∀ k : ℕ, ∫ y in (0 + k * 1)..(0 + (k + 1) * 1), h y ≤
      2 * B * (((k : ℝ) + 1) ^ 2)⁻¹ := by
    intro k
    simp only [zero_add, mul_one]
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h1 : ∫ y in (k : ℝ)..(k + 1), h y ≤
        ∫ y in (k : ℝ)..(k + 1), ‖D y‖ ^ 2 / (1 + (k : ℝ) ^ 2) := by
      refine intervalIntegral.integral_mono_on (by linarith) hh.intervalIntegrable
        (((hD.norm.pow 2).div_const _).intervalIntegrable _ _) fun y hy => ?_
      refine le_trans (hle y) ?_
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (by have := pow_le_pow_left₀ hk0 hy.1 2; linarith)
    have h2 : ∫ y in (k : ℝ)..(k + 1), ‖D y‖ ^ 2 ≤ B := by
      refine le_trans ?_ (hMV (k + 1))
      rw [add_sub_cancel_right]
      exact intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
        (Eventually.of_forall fun _ => sq_nonneg _) ((hD.norm.pow 2).intervalIntegrable _ _)
    rw [intervalIntegral.integral_div] at h1
    refine le_trans h1 ?_
    rw [div_le_iff₀ (by positivity)]
    have h3 : (1 : ℝ) ≤ 2 * (((k : ℝ) + 1) ^ 2)⁻¹ * (1 + (k : ℝ) ^ 2) := by
      have e : 2 * (((k : ℝ) + 1) ^ 2)⁻¹ * (1 + (k : ℝ) ^ 2) =
          2 * (1 + (k : ℝ) ^ 2) / ((k : ℝ) + 1) ^ 2 := by ring
      rw [e, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg ((k : ℝ) - 1)]
    calc _ ≤ B := h2
      _ = B * 1 := (mul_one _).symm
      _ ≤ B * (2 * (((k : ℝ) + 1) ^ 2)⁻¹ * (1 + (k : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left h3 hB
      _ = 2 * B * (((k : ℝ) + 1) ^ 2)⁻¹ * (1 + (k : ℝ) ^ 2) := by ring
  refine le_trans (Finset.sum_le_sum fun k _ => hblock k) ?_
  rw [← Finset.mul_sum]
  refine le_trans (mul_le_mul_of_nonneg_left (sum_inv_sq_le_two K) (by positivity))
    (le_of_eq (by ring))

lemma mv_neg (D : ℝ → ℂ) (B T : ℝ) (hMV : ∀ c, ∫ y in (c - T)..(c + T), ‖D y‖ ^ 2 ≤ B) :
    ∀ c, ∫ y in (c - T)..(c + T), ‖D (-y)‖ ^ 2 ≤ B := fun c => by
  rw [intervalIntegral.integral_comp_neg (fun y => ‖D y‖ ^ 2)]
  have e1 : -(c + T) = -c - T := by ring
  have e2 : -(c - T) = -c + T := by ring
  rw [e1, e2]
  exact hMV (-c)

lemma integral_split (h : ℝ → ℝ) (hh : Integrable h) (T : ℝ) :
    ∫ y, h y = (∫ y in Ioi T, h (-y)) + (∫ y in (-T)..T, h y) + ∫ y in Ioi T, h y := by
  rw [integral_comp_neg_Ioi T h,
    ← intervalIntegral.integral_Iic_sub_Iic hh.integrableOn hh.integrableOn]
  have := intervalIntegral.integral_Iic_add_Ioi (b := T) (f := h) (μ := volume)
    hh.integrableOn hh.integrableOn
  linarith

/-! ### The Cauchy kernel and the one-sided Plancherel inequality -/

lemma integral_cauchy (σ l : ℝ) (hσ : 0 < σ) :
    ∫ y : ℝ, Complex.exp (((-(y * l) : ℝ) : ℂ) * Complex.I) *
        (((σ ^ 2 + y ^ 2)⁻¹ : ℝ) : ℂ) =
      ((π / σ * Real.exp (-(σ * |l|)) : ℝ) : ℂ) := by
  have h := MaximumPrinciple.exp_neg_abs_eq_integral hσ (-l)
  rw [abs_neg] at h
  have e : ∀ y : ℝ, (MaximumPrinciple.K σ y : ℂ) *
        Complex.exp (((y * -l : ℝ) : ℂ) * Complex.I) =
      (σ : ℂ) * (Complex.exp (((-(y * l) : ℝ) : ℂ) * Complex.I) *
        (((σ ^ 2 + y ^ 2)⁻¹ : ℝ) : ℂ)) := by
    intro y
    rw [MaximumPrinciple.K, mul_neg, div_eq_mul_inv, Complex.ofReal_mul]
    ring
  rw [integral_congr_ae (Eventually.of_forall e), integral_mul_left] at h
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hσ' : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ.ne'
  rw [Complex.ofReal_mul, Complex.ofReal_div, h]
  field_simp
  ring

lemma integrable_cauchy (σ : ℝ) (hσ : 0 < σ) : Integrable (fun y : ℝ => (σ ^ 2 + y ^ 2)⁻¹) := by
  refine ((MaximumPrinciple.integrable_K hσ).const_mul σ⁻¹).congr
    (Eventually.of_forall fun y => ?_)
  show σ⁻¹ * MaximumPrinciple.K σ y = (σ ^ 2 + y ^ 2)⁻¹
  rw [MaximumPrinciple.K, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hσ.ne', one_mul]

lemma abel_max (c : ℕ → ℂ) (w : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, c n * conj (c m) * (w (max n m) : ℂ) =
      ((‖∑ n ∈ Finset.Icc 1 N, c n‖ ^ 2 * w N + ∑ M ∈ Finset.Ico 1 N,
        ‖∑ n ∈ Finset.Icc 1 M, c n‖ ^ 2 * (w M - w (M + 1)) : ℝ) : ℂ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hstep : ∑ n ∈ Finset.Icc 1 (N + 1), ∑ m ∈ Finset.Icc 1 (N + 1),
          c n * conj (c m) * (w (max n m) : ℂ) =
        ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, c n * conj (c m) * (w (max n m) : ℂ) +
        (w (N + 1) : ℂ) * (((∑ n ∈ Finset.Icc 1 (N + 1), c n) *
            conj (∑ n ∈ Finset.Icc 1 (N + 1), c n)) -
          (∑ n ∈ Finset.Icc 1 N, c n) * conj (∑ n ∈ Finset.Icc 1 N, c n)) := by
      have h1 : 1 ≤ N + 1 := Nat.succ_le_succ (Nat.zero_le _)
      simp only [Finset.sum_Icc_succ_top h1, Finset.sum_add_distrib, map_add]
      have e1 : ∑ n ∈ Finset.Icc 1 N, c n * conj (c (N + 1)) * (w (max n (N + 1)) : ℂ) =
          (∑ n ∈ Finset.Icc 1 N, c n) * conj (c (N + 1)) * (w (N + 1) : ℂ) := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [max_eq_right (le_trans (Finset.mem_Icc.mp hn).2 (Nat.le_succ N))]
      have e2 : ∑ m ∈ Finset.Icc 1 N, c (N + 1) * conj (c m) * (w (max (N + 1) m) : ℂ) =
          c (N + 1) * conj (∑ n ∈ Finset.Icc 1 N, c n) * (w (N + 1) : ℂ) := by
        rw [map_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [max_eq_left (le_trans (Finset.mem_Icc.mp hm).2 (Nat.le_succ N))]
      rw [e1, e2, max_self]
      ring
    rw [hstep, ih]
    have hΦ : ∀ z : ℂ, z * conj z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
      rw [Complex.mul_conj', Complex.ofReal_pow]
    rw [hΦ, hΦ]
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      simp [mul_comm]
    · rw [Finset.sum_Ico_succ_top h0]
      push_cast
      ring

lemma weight_eq (σ : ℝ) {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (n : ℝ) ^ (-σ) * (m : ℝ) ^ (-σ) * Real.exp (-(σ * |Real.log n - Real.log m|)) =
      ((max n m : ℕ) : ℝ) ^ (-(2 * σ)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  rcases le_total m n with h | h
  · have hl : Real.log m ≤ Real.log n := Real.log_le_log hm0 (by exact_mod_cast h)
    rw [max_eq_left h, abs_of_nonneg (by linarith), Real.rpow_def_of_pos hn0,
      Real.rpow_def_of_pos hm0, Real.rpow_def_of_pos hn0, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  · have hl : Real.log n ≤ Real.log m := Real.log_le_log hn0 (by exact_mod_cast h)
    rw [max_eq_right h, abs_of_nonpos (by linarith), Real.rpow_def_of_pos hn0,
      Real.rpow_def_of_pos hm0, Real.rpow_def_of_pos hm0, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring

lemma plancherel_finite (c : ℕ → ℂ) (σ : ℝ) (hσ : 0 < σ) (N : ℕ) :
    ∫ y : ℝ, ‖∑ n ∈ Finset.Icc 1 N, c n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * osc y n‖ ^ 2 *
        (σ ^ 2 + y ^ 2)⁻¹ =
      π / σ * (‖∑ n ∈ Finset.Icc 1 N, c n‖ ^ 2 * (N : ℝ) ^ (-(2 * σ)) +
        ∑ M ∈ Finset.Ico 1 N, ‖∑ n ∈ Finset.Icc 1 M, c n‖ ^ 2 *
          ((M : ℝ) ^ (-(2 * σ)) - ((M + 1 : ℕ) : ℝ) ^ (-(2 * σ)))) := by
  have habel : (∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, c n * conj (c m) *
        ((((max n m : ℕ) : ℝ) ^ (-(2 * σ)) : ℝ) : ℂ)) =
      ((‖∑ n ∈ Finset.Icc 1 N, c n‖ ^ 2 * (N : ℝ) ^ (-(2 * σ)) +
        ∑ M ∈ Finset.Ico 1 N, ‖∑ n ∈ Finset.Icc 1 M, c n‖ ^ 2 *
          ((M : ℝ) ^ (-(2 * σ)) - ((M + 1 : ℕ) : ℝ) ^ (-(2 * σ))) : ℝ) : ℂ) :=
    abel_max c (fun M : ℕ => (M : ℝ) ^ (-(2 * σ))) N
  apply Complex.ofReal_injective
  refine (integral_ofReal (𝕜 := ℂ)).symm.trans ?_
  rw [Complex.ofReal_mul, ← habel]
  have hint := integrable_cauchy σ hσ
  have hterm : ∀ n m : ℕ, Integrable (fun y : ℝ => c n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ) *
      conj (c m * (((m : ℝ) ^ (-σ) : ℝ) : ℂ)) *
      (Complex.exp (((-(y * (Real.log n - Real.log m)) : ℝ) : ℂ) * Complex.I) *
        (((σ ^ 2 + y ^ 2)⁻¹ : ℝ) : ℂ))) := by
    intro n m
    refine Integrable.const_mul ?_ _
    refine hint.mono' ?_ (Eventually.of_forall fun y => ?_)
    · have h1 : Continuous (fun y : ℝ =>
          Complex.exp (((-(y * (Real.log n - Real.log m)) : ℝ) : ℂ) * Complex.I)) := by
        fun_prop
      exact h1.aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hint.aestronglyMeasurable)
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
  have e : ∀ y : ℝ, ((‖∑ n ∈ Finset.Icc 1 N, c n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * osc y n‖ ^ 2 *
        (σ ^ 2 + y ^ 2)⁻¹ : ℝ) : ℂ) =
      ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, c n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ) *
        conj (c m * (((m : ℝ) ^ (-σ) : ℝ) : ℂ)) *
        (Complex.exp (((-(y * (Real.log n - Real.log m)) : ℝ) : ℂ) * Complex.I) *
          (((σ ^ 2 + y ^ 2)⁻¹ : ℝ) : ℂ)) := by
    intro y
    rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj', map_sum,
      Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← osc_mul_conj, map_mul (starRingEnd ℂ) (c m * _)]
    ring
  refine (integral_congr_ae (Eventually.of_forall e)).trans ?_
  rw [integral_finset_sum _ (fun n _ => integrable_finset_sum _ fun m _ => hterm n m),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [integral_finset_sum _ (fun m _ => hterm n m), Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [integral_mul_left, integral_cauchy σ _ hσ,
    ← weight_eq σ (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hm).1,
    map_mul (starRingEnd ℂ), Complex.conj_ofReal]
  simp only [Complex.ofReal_mul]
  ring

lemma rpow_diff_le (σ : ℝ) (hσ : 1 ≤ 2 * σ) {M : ℕ} (hM : 1 ≤ M) :
    (M : ℝ) ^ (-(2 * σ)) - ((M + 1 : ℕ) : ℝ) ^ (-(2 * σ)) ≤
      2 * σ * (M : ℝ) ^ (-(2 * σ + 1)) := by
  set a : ℝ := (M : ℝ) with ha
  have ha0 : 0 < a := by
    rw [ha]
    exact_mod_cast hM
  have ha1 : ((M + 1 : ℕ) : ℝ) = a + 1 := by
    rw [ha]
    push_cast
    ring
  rw [ha1]
  have hs : (-1 : ℝ) ≤ -(1 / (a + 1)) := by
    have : 1 / (a + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    linarith
  have hB := one_add_mul_self_le_rpow_one_add hs hσ
  have h1 : 1 + -(1 / (a + 1)) = a / (a + 1) := by
    field_simp
  rw [h1, Real.div_rpow ha0.le (by positivity)] at hB
  have h2 : (a + 1) ^ (-(2 * σ)) = a ^ (-(2 * σ)) * (a ^ (2 * σ) / (a + 1) ^ (2 * σ)) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_neg ha0.le]
    have h3 : a ^ (2 * σ) ≠ 0 := (Real.rpow_pos_of_pos ha0 _).ne'
    have h4 : (a + 1) ^ (2 * σ) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
    field_simp
  have h5 : a ^ (-(2 * σ + 1)) = a ^ (-(2 * σ)) * (1 / a) := by
    rw [neg_add, Real.rpow_add ha0, Real.rpow_neg_one, one_div]
  have h6 : 1 / (a + 1) ≤ 1 / a := one_div_le_one_div_of_le ha0 (by linarith)
  have h7 : 0 ≤ a ^ (-(2 * σ)) := Real.rpow_nonneg ha0.le _
  have h8 : 1 - 2 * σ * (1 / a) ≤ a ^ (2 * σ) / (a + 1) ^ (2 * σ) := by
    refine le_trans ?_ hB
    have := mul_le_mul_of_nonneg_left h6 (show (0 : ℝ) ≤ 2 * σ by linarith)
    linarith
  have h9 := mul_le_mul_of_nonneg_left h8 h7
  rw [← h2] at h9
  rw [h5]
  nlinarith [h9]

lemma plancherel_le (c : ℕ → ℂ) (hc0 : c 0 = 0) (σ Q : ℝ) (hσ : 1 ≤ σ)
    (hc : Summable (fun n => ‖c n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ)‖))
    (hQ : ∀ N : ℕ, ∑ M ∈ Finset.Ico 1 N, ‖∑ n ∈ Finset.Icc 1 M, c n‖ ^ 2 *
      (M : ℝ) ^ (-(2 * σ + 1)) ≤ Q)
    (hlim : Tendsto (fun N : ℕ => ‖∑ n ∈ Finset.Icc 1 N, c n‖ ^ 2 * (N : ℝ) ^ (-(2 * σ)))
      atTop (𝓝 0)) :
    ∫ y : ℝ, ‖∑' n, c n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * osc y n‖ ^ 2 * (σ ^ 2 + y ^ 2)⁻¹ ≤
      2 * π * Q := by
  have hσ0 : 0 < σ := by linarith
  set b : ℕ → ℂ := fun n => c n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ) with hb
  have hD : Tendsto (fun N : ℕ => ∫ y : ℝ, ‖∑ n ∈ Finset.Icc 1 N, b n * osc y n‖ ^ 2 *
        (σ ^ 2 + y ^ 2)⁻¹) atTop
      (𝓝 (∫ y : ℝ, ‖∑' n, b n * osc y n‖ ^ 2 * (σ ^ 2 + y ^ 2)⁻¹)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun y => (∑' n, ‖b n‖) ^ 2 * (σ ^ 2 + y ^ 2)⁻¹) (fun N => ?_)
      ((integrable_cauchy σ hσ0).const_mul _) (fun N => Eventually.of_forall fun y => ?_)
      (Eventually.of_forall fun y => ?_)
    · exact ((continuous_finset_sum _ fun n _ =>
        continuous_const.mul (continuous_osc n)).norm.pow 2).aestronglyMeasurable.mul
        (integrable_cauchy σ hσ0).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (by positivity))]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      refine le_trans (norm_sum_le _ _) ?_
      refine le_trans (Finset.sum_le_sum fun n _ =>
        le_of_eq (show ‖b n * osc y n‖ = ‖b n‖ by rw [norm_mul, norm_osc, mul_one])) ?_
      exact sum_le_tsum _ (fun _ _ => norm_nonneg _) hc
    · exact ((tendsto_sum_Icc (fun n => b n * osc y n)
        (by simp only [hb, hc0, zero_mul]) (summable_mul_osc b hc y)).norm.pow 2).mul_const _
  have hR : Tendsto (fun N : ℕ => π / σ *
        (‖∑ n ∈ Finset.Icc 1 N, c n‖ ^ 2 * (N : ℝ) ^ (-(2 * σ))) + 2 * π * Q) atTop
      (𝓝 (π / σ * 0 + 2 * π * Q)) := (hlim.const_mul _).add_const _
  rw [mul_zero, zero_add] at hR
  refine le_of_tendsto_of_tendsto' hD hR fun N => ?_
  simp only [hb]
  rw [plancherel_finite c σ hσ0 N, mul_add]
  refine add_le_add le_rfl ?_
  have h1 : ∑ M ∈ Finset.Ico 1 N, ‖∑ n ∈ Finset.Icc 1 M, c n‖ ^ 2 *
        ((M : ℝ) ^ (-(2 * σ)) - ((M + 1 : ℕ) : ℝ) ^ (-(2 * σ))) ≤
      2 * σ * ∑ M ∈ Finset.Ico 1 N, ‖∑ n ∈ Finset.Icc 1 M, c n‖ ^ 2 *
        (M : ℝ) ^ (-(2 * σ + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun M hM => ?_
    have h := rpow_diff_le σ (by linarith) (Finset.mem_Ico.mp hM).1
    refine le_trans (mul_le_mul_of_nonneg_left h (sq_nonneg _)) (le_of_eq (by ring))
  have h2 := mul_le_mul_of_nonneg_left
    (le_trans h1 (mul_le_mul_of_nonneg_left (hQ N) (by linarith : (0 : ℝ) ≤ 2 * σ)))
    (show 0 ≤ π / σ by positivity)
  refine le_trans h2 (le_of_eq ?_)
  have hσ' : σ ≠ 0 := hσ0.ne'
  field_simp
  ring

/-! ### Elementary logarithmic bounds -/

lemma sq_log_le (n : ℕ) (γ : ℝ) (hγ : 0 < γ) :
    Real.log n ^ 2 ≤ 4 / γ ^ 2 * (n : ℝ) ^ γ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Real.zero_rpow hγ.ne']
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : Real.log n = 2 / γ * Real.log ((n : ℝ) ^ (γ / 2)) := by
    rw [Real.log_rpow hn0]
    field_simp
    ring
  have h2 : Real.log ((n : ℝ) ^ (γ / 2)) ≤ (n : ℝ) ^ (γ / 2) :=
    Real.log_le_self (Real.rpow_nonneg hn0.le _)
  have h3 : Real.log n ≤ 2 / γ * (n : ℝ) ^ (γ / 2) := by
    rw [h1]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have h4 := pow_le_pow_left₀ (Real.log_natCast_nonneg n) h3 2
  refine le_trans h4 (le_of_eq ?_)
  have h5 : ((n : ℝ) ^ (γ / 2)) ^ 2 = (n : ℝ) ^ γ := by
    rw [sq, ← Real.rpow_add hn0, add_halves]
  rw [mul_pow, h5, div_pow]
  ring

lemma summable_log_rpow (σ : ℝ) (hσ : 1 < σ) :
    Summable (fun n : ℕ => Real.log n * (n : ℝ) ^ (-σ)) := by
  set γ := σ - 1 with hγ
  have hγ0 : 0 < γ := by linarith
  have h : Summable (fun n : ℕ => 2 / γ * (n : ℝ) ^ (-(1 + γ / 2))) :=
    (Real.summable_nat_rpow.mpr (by linarith)).mul_left _
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (Real.log_natCast_nonneg n)
    (Real.rpow_nonneg (Nat.cast_nonneg n) _)) (fun n => ?_) h
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.cast_zero, Real.log_zero, zero_mul]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg le_rfl _)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : Real.log n = 2 / γ * Real.log ((n : ℝ) ^ (γ / 2)) := by
    rw [Real.log_rpow hn0]
    field_simp
    ring
  have h3 : Real.log n ≤ 2 / γ * (n : ℝ) ^ (γ / 2) := by
    rw [h1]
    exact mul_le_mul_of_nonneg_left (Real.log_le_self (Real.rpow_nonneg hn0.le _))
      (by positivity)
  refine le_trans (mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hn0.le _)) (le_of_eq ?_)
  rw [mul_assoc, ← Real.rpow_add hn0]
  congr 2
  rw [hγ]
  ring

lemma log_le_rpow_quarter (n : ℕ) : Real.log n ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Real.zero_rpow]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : Real.log n = 4 * Real.log ((n : ℝ) ^ (1 / 4 : ℝ)) := by
    rw [Real.log_rpow hn0]
    ring
  rw [h1]
  exact mul_le_mul_of_nonneg_left (Real.log_le_self (Real.rpow_nonneg hn0.le _)) (by norm_num)

lemma summable_S1 : Summable (fun n : ℕ => Real.log n * (n : ℝ) ^ (-(3 / 2) : ℝ)) :=
  summable_log_rpow (3 / 2) (by norm_num)

lemma summable_S2 : Summable (fun n : ℕ => Real.log n ^ 2 * (n : ℝ) ^ (-2 : ℝ)) := by
  have h : Summable (fun n : ℕ => 16 * (n : ℝ) ^ (-(3 / 2) : ℝ)) :=
    (Real.summable_nat_rpow.mpr (by norm_num)).mul_left _
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (sq_nonneg _)
    (Real.rpow_nonneg (Nat.cast_nonneg n) _)) (fun n => ?_) h
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : (0 : ℝ) ^ (-2 : ℝ) = 0 := Real.zero_rpow (by norm_num)
    have h1 : (0 : ℝ) ^ (-(3 / 2) : ℝ) = 0 := Real.zero_rpow (by norm_num)
    simp [h0, h1]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 := sq_log_le n (1 / 2) (by norm_num)
  refine le_trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hn0.le _)) (le_of_eq ?_)
  have e : (4 : ℝ) / (1 / 2) ^ 2 = 16 := by norm_num
  rw [e, mul_assoc, ← Real.rpow_add hn0]
  norm_num

/-- `S₁ = ∑ log n / n^{3/2}`. -/
def S1 : ℝ := ∑' n : ℕ, Real.log n * (n : ℝ) ^ (-(3 / 2) : ℝ)

/-- `S₂ = ∑ log² n / n²`. -/
def S2 : ℝ := ∑' n : ℕ, Real.log n ^ 2 * (n : ℝ) ^ (-2 : ℝ)

lemma S1_nonneg : 0 ≤ S1 := tsum_nonneg fun n =>
  mul_nonneg (Real.log_natCast_nonneg n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)

lemma S2_nonneg : 0 ≤ S2 := tsum_nonneg fun n =>
  mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)

lemma one_le_log_of_three_le {x : ℝ} (hx : 3 ≤ x) : 1 ≤ Real.log x := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

/-! ### The arithmetic functions -/

/-- The completely multiplicative function with the values `f p` at the primes. -/
def gc (f : ℕ → ℝ) (n : ℕ) : ℂ := n.factorization.prod fun p k => (f p : ℂ) ^ k

lemma gc_one (f : ℕ → ℝ) : gc f 1 = 1 := by simp [gc]

lemma gc_mul (f : ℕ → ℝ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    gc f (m * n) = gc f m * gc f n := by
  unfold gc
  rw [Nat.factorization_mul hm hn,
    Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]

lemma gc_prime_pow (f : ℕ → ℝ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    gc f (p ^ k) = (f p : ℂ) ^ k := by
  unfold gc
  rw [hp.factorization_pow, Finsupp.prod_single_index]
  exact pow_zero _

lemma gc_norm_le {f : ℕ → ℝ} (hf : ∀ n : ℕ, 1 ≤ n → 0 ≤ f n ∧ f n ≤ 1) (n : ℕ) :
    ‖gc f n‖ ≤ 1 := by
  unfold gc Finsupp.prod
  rw [norm_prod]
  refine Finset.prod_le_one (fun _ _ => norm_nonneg _) fun p hp => ?_
  have hp' : p.Prime := by
    rw [Nat.support_factorization] at hp
    exact Nat.prime_of_mem_primeFactors hp
  rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (hf p hp'.one_le).1]
  exact pow_le_one₀ (hf p hp'.one_le).1 (hf p hp'.one_le).2

/-- The truncated function of `f`. -/
def Ft (f : ℕ → ℝ) (x : ℝ) (n : ℕ) : ℂ := halaszTruncatedFunction (fun k => (f k : ℂ)) x n

/-- The truncated completely multiplicative function. -/
def Gt (f : ℕ → ℝ) (x : ℝ) (n : ℕ) : ℂ := halaszTruncatedFunction (gc f) x n

/-- The indicator of the integers all of whose prime factors are at most `x`. -/
def W (x : ℝ) (n : ℕ) : ℝ := ‖halaszTruncatedFunction (fun _ => (1 : ℂ)) x n‖

lemma W_nonneg (x : ℝ) (n : ℕ) : 0 ≤ W x n := norm_nonneg _

lemma W_zero (x : ℝ) : W x 0 = 0 := by
  simp [W, halaszTruncatedFunction, truncatedBy_zero]

lemma W_le_one (x : ℝ) (n : ℕ) : W x n ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [W_zero]
    exact zero_le_one
  exact halaszTruncatedFunction_norm_le x (fun _ _ => by simp) n hn

lemma norm_trunc_le_W {g : ℕ → ℂ} (hg : ∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ 1) (x : ℝ) (n : ℕ) :
    ‖halaszTruncatedFunction g x n‖ ≤ W x n := by
  by_cases h : n ≠ 0 ∧ ∀ p ∈ n.primeFactors, p ∈ halaszPrimes x
  · have h1 : W x n = 1 := by
      rw [W, halaszTruncatedFunction, truncatedBy_eq_of_smooth _ _ h.1 h.2,
        Finset.prod_const_one, norm_one]
    rw [h1]
    exact halaszTruncatedFunction_norm_le x hg n (Nat.pos_of_ne_zero h.1)
  · have h0 : halaszTruncatedFunction g x n = 0 := by
      refine truncatedBy_eq_zero_of_not_smooth _ _ ?_
      by_cases hn : n = 0
      · exact Or.inl hn
      · right
        by_contra hc
        push_neg at hc
        exact h ⟨hn, hc⟩
    rw [h0, norm_zero]
    exact W_nonneg x n

lemma norm_Ft_le_W {f : ℕ → ℝ} (hf : ∀ n : ℕ, 1 ≤ n → 0 ≤ f n ∧ f n ≤ 1) (x : ℝ) (n : ℕ) :
    ‖Ft f x n‖ ≤ W x n :=
  norm_trunc_le_W (fun k hk => by
    rw [Complex.norm_real, Real.norm_of_nonneg (hf k hk).1]
    exact (hf k hk).2) x n

lemma norm_Gt_le_W {f : ℕ → ℝ} (hf : ∀ n : ℕ, 1 ≤ n → 0 ≤ f n ∧ f n ≤ 1) (x : ℝ) (n : ℕ) :
    ‖Gt f x n‖ ≤ W x n :=
  norm_trunc_le_W (fun k _ => gc_norm_le hf k) x n

lemma Ft_zero (f : ℕ → ℝ) (x : ℝ) : Ft f x 0 = 0 := by
  simp [Ft, halaszTruncatedFunction, truncatedBy_zero]

lemma Gt_zero (f : ℕ → ℝ) (x : ℝ) : Gt f x 0 = 0 := by
  simp [Gt, halaszTruncatedFunction, truncatedBy_zero]

lemma Gt_eq (f : ℕ → ℝ) (x : ℝ) {n : ℕ} (hn : n ≠ 0) :
    Gt f x n = if (∀ p ∈ n.primeFactors, p ∈ halaszPrimes x) then gc f n else 0 := by
  unfold Gt halaszTruncatedFunction
  split_ifs with h
  · rw [truncatedBy_eq_of_smooth _ _ hn h,
      Finset.prod_congr rfl (fun p hp => gc_prime_pow f (Nat.prime_of_mem_primeFactors hp) _)]
    rw [gc, Finsupp.prod, Nat.support_factorization]
  · refine truncatedBy_eq_zero_of_not_smooth _ _ (Or.inr ?_)
    by_contra hc
    push_neg at hc
    exact h hc

lemma Gt_one (f : ℕ → ℝ) (x : ℝ) : Gt f x 1 = 1 := by
  rw [Gt_eq f x one_ne_zero, if_pos (by simp), gc_one]

lemma Gt_mul (f : ℕ → ℝ) (x : ℝ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    Gt f x (m * n) = Gt f x m * Gt f x n := by
  rw [Gt_eq f x (mul_ne_zero hm hn), Gt_eq f x hm, Gt_eq f x hn, Nat.primeFactors_mul hm hn,
    gc_mul f hm hn]
  simp only [Finset.forall_mem_union]
  by_cases h1 : ∀ p ∈ m.primeFactors, p ∈ halaszPrimes x
  · by_cases h2 : ∀ p ∈ n.primeFactors, p ∈ halaszPrimes x
    · rw [if_pos ⟨h1, h2⟩, if_pos h1, if_pos h2]
    · rw [if_neg (fun h => h2 h.2), if_neg h2, mul_zero]
  · rw [if_neg (fun h => h1 h.1), if_neg h1, zero_mul]

lemma Ft_ofReal_norm {f : ℕ → ℝ} (hf : ∀ n : ℕ, 1 ≤ n → 0 ≤ f n ∧ f n ≤ 1) (x : ℝ) (n : ℕ) :
    Ft f x n = (‖Ft f x n‖ : ℂ) := by
  by_cases h : n ≠ 0 ∧ ∀ p ∈ n.primeFactors, p ∈ halaszPrimes x
  · have e : Ft f x n = ((∏ p ∈ n.primeFactors, f (p ^ n.factorization p) : ℝ) : ℂ) := by
      rw [Ft, halaszTruncatedFunction, truncatedBy_eq_of_smooth _ _ h.1 h.2,
        Complex.ofReal_prod]
    have h0 : 0 ≤ ∏ p ∈ n.primeFactors, f (p ^ n.factorization p) :=
      Finset.prod_nonneg fun p hp =>
        (hf _ (Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos)).1
    rw [e, Complex.norm_real, Real.norm_of_nonneg h0]
  · have h0 : Ft f x n = 0 := by
      unfold Ft halaszTruncatedFunction
      refine truncatedBy_eq_zero_of_not_smooth _ _ ?_
      by_cases hn : n = 0
      · exact Or.inl hn
      · right
        by_contra hc
        push_neg at hc
        exact h ⟨hn, hc⟩
    rw [h0, norm_zero, Complex.ofReal_zero]

/-! ### Dirichlet series on a vertical line -/

lemma npow_real (σ : ℝ) {n : ℕ} (hn : n ≠ 0) :
    halaszNPow n (σ : ℂ) = (((n : ℝ) ^ (-σ) : ℝ) : ℂ) := by
  rw [halaszNPow_eq_cpow hn, Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_neg,
    Complex.ofReal_natCast]

lemma npow_line (σ y : ℝ) {n : ℕ} (hn : n ≠ 0) :
    halaszNPow n ((σ : ℂ) + (y : ℂ) * Complex.I) =
      (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * osc y n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [halaszNPow_eq_cpow hn, Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn),
    ← Complex.natCast_log, Real.rpow_def_of_pos hn', Complex.ofReal_exp, osc, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma LSeries_eq_genDS (g : ℕ → ℂ) (hg : g 0 = 0) (s : ℂ) :
    LSeries g s = halaszGenDS g s := by
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [hg]
  · rw [LSeries.term_of_ne_zero hn, halaszNPow_eq_cpow hn, Complex.cpow_neg, div_eq_mul_inv]

lemma genDS_line (g : ℕ → ℂ) (hg : g 0 = 0) (σ y : ℝ) :
    halaszGenDS g ((σ : ℂ) + (y : ℂ) * Complex.I) =
      ∑' n, (g n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ)) * osc y n := by
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [hg]
  · rw [npow_line σ y hn, mul_assoc]

lemma norm_coeff (g : ℕ → ℂ) (σ : ℝ) (n : ℕ) :
    ‖g n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ)‖ = ‖g n‖ * (n : ℝ) ^ (-σ) := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]

lemma summable_W (x σ : ℝ) (hσ : 0 < σ) : Summable (fun n : ℕ => W x n * (n : ℝ) ^ (-σ)) := by
  have h := summable_halaszDirichletTerm_norm (f := fun _ => (1 : ℂ)) (fun _ _ => by simp) x
    (s := (σ : ℂ)) (by simpa using hσ)
  refine h.congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [halaszDirichletTerm, W_zero]
  · rw [halaszDirichletTerm, norm_mul, norm_halaszNPow_of_pos (Nat.pos_of_ne_zero hn),
      Complex.ofReal_re, W]

lemma W_tsum_eq (x σ : ℝ) (hσ : 0 < σ) :
    ∑' n : ℕ, W x n * (n : ℝ) ^ (-σ) = ∏ p ∈ halaszPrimes x, (1 - (p : ℝ) ^ (-σ))⁻¹ := by
  have h := halaszEulerProduct_eq_dirichletSeries (f := fun _ => (1 : ℂ))
    (fun _ _ => by simp) x (s := (σ : ℂ)) (by simpa using hσ)
  apply Complex.ofReal_injective
  rw [Complex.ofReal_tsum, Complex.ofReal_prod]
  have hloc : ∀ p ∈ halaszPrimes x, halaszLocalFactor (fun _ => (1 : ℂ)) p (σ : ℂ) =
      (((1 - (p : ℝ) ^ (-σ))⁻¹ : ℝ) : ℂ) := by
    intro p hp
    have hp' := (mem_halaszPrimes.mp hp).1
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp'.one_lt
    have hr0 : 0 ≤ (p : ℝ) ^ (-σ) := Real.rpow_nonneg (Nat.cast_nonneg p) _
    have hr1 : (p : ℝ) ^ (-σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
    have ht : ∀ k : ℕ, halaszLocalTerm (fun _ => (1 : ℂ)) p (σ : ℂ) k =
        ((((p : ℝ) ^ (-σ)) ^ k : ℝ) : ℂ) := by
      intro k
      rcases eq_or_ne k 0 with rfl | hk
      · simp
      rw [halaszLocalTerm_eq_of_ne_zero _ _ _ hk, one_mul, halaszPrimePow,
        npow_real σ (pow_ne_zero k hp'.ne_zero)]
      congr 1
      rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) k, ← Real.rpow_mul (Nat.cast_nonneg p),
        mul_comm, Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast]
    rw [halaszLocalFactor, tsum_congr ht, ← Complex.ofReal_tsum,
      tsum_geometric_of_lt_one hr0 hr1]
  have ht : ∀ n : ℕ, ((W x n * (n : ℝ) ^ (-σ) : ℝ) : ℂ) =
      halaszTruncatedFunction (fun _ => (1 : ℂ)) x n * halaszNPow n (σ : ℂ) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [W_zero]
    have h1 : halaszTruncatedFunction (fun _ => (1 : ℂ)) x n = (W x n : ℂ) := by
      by_cases hs : ∀ p ∈ n.primeFactors, p ∈ halaszPrimes x
      · rw [W, halaszTruncatedFunction, truncatedBy_eq_of_smooth _ _ hn hs,
          Finset.prod_const_one, norm_one, Complex.ofReal_one]
      · have h0 : halaszTruncatedFunction (fun _ => (1 : ℂ)) x n = 0 := by
          refine truncatedBy_eq_zero_of_not_smooth _ _ (Or.inr ?_)
          by_contra hc
          push_neg at hc
          exact hs hc
        rw [W, h0, norm_zero, Complex.ofReal_zero]
    rw [h1, npow_real σ hn, Complex.ofReal_mul]
  rw [tsum_congr ht, ← Finset.prod_congr rfl hloc]
  exact h.symm

lemma primeProduct_le : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 3 ≤ x → halaszPrimeProduct x ≤ C * Real.log x := by
  obtain ⟨C, hC, h⟩ := halaszMertensProduct.1
  refine ⟨Real.exp Real.eulerMascheroniConstant + C, by positivity, fun x hx => ?_⟩
  have h1 := (abs_le.mp (h x hx)).2
  have h2 := one_le_log_of_three_le hx
  have h3 := mul_le_mul_of_nonneg_left h2 hC.le
  rw [add_mul]
  linarith

lemma rankin : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 3 ≤ x →
    ∑' n : ℕ, W x n * (n : ℝ) ^ (-(1 - 1 / (4 * Real.log x))) ≤ C * Real.log x := by
  obtain ⟨C0, hC0, hP⟩ := primeProduct_le
  obtain ⟨Cm, hCm, hM⟩ := Selberg.SieveDensity.mertens_first
  refine ⟨Real.exp (2 * (1 + Cm)) * C0, by positivity, fun x hx => ?_⟩
  have hL := one_le_log_of_three_le hx
  set γ : ℝ := 1 / (4 * Real.log x) with hγ
  have hγ0 : 0 < γ := by positivity
  have hγ1 : γ ≤ 1 / 4 := by
    rw [hγ]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hγL : γ * Real.log x = 1 / 4 := by
    rw [hγ]
    field_simp
    ring
  rw [W_tsum_eq x (1 - γ) (by linarith)]
  have hfac : ∀ p ∈ halaszPrimes x, (1 - (p : ℝ) ^ (-(1 - γ)))⁻¹ ≤
      (1 - (p : ℝ)⁻¹)⁻¹ * Real.exp (8 * γ * (Real.log p / p)) := by
    intro p hp
    obtain ⟨hp', hpx⟩ := mem_halaszPrimes.mp hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp'.two_le
    have hp0 : (0 : ℝ) < p := by linarith
    have hlp : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
    have hlpx : Real.log p ≤ Real.log x := Real.log_le_log hp0 hpx
    set y : ℝ := γ * Real.log p with hy
    have hy0 : 0 ≤ y := mul_nonneg hγ0.le hlp
    have hy1 : y ≤ 1 / 4 := hγL ▸ mul_le_mul_of_nonneg_left hlpx hγ0.le
    have hexp : Real.exp y - 1 ≤ 2 * y := by
      have h := Real.abs_exp_sub_one_le (x := y) (by rw [abs_of_nonneg hy0]; linarith)
      rw [abs_of_nonneg hy0] at h
      exact le_trans (le_abs_self _) h
    have hq : (p : ℝ) ^ (-(1 - γ)) = Real.exp y / p := by
      rw [neg_sub, Real.rpow_sub hp0, Real.rpow_one, Real.rpow_def_of_pos hp0, mul_comm]
    have he32 : Real.exp y ≤ 3 / 2 := by linarith
    have hq1 : Real.exp y / p ≤ 3 / 4 := by
      rw [div_le_iff₀ hp0]
      linarith
    have hinv : (p : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) hp2
    rw [hq]
    have h1q : 0 < 1 - Real.exp y / p := by linarith
    have h1p : 0 < 1 - (p : ℝ)⁻¹ := by linarith
    have hkey : 1 - (p : ℝ)⁻¹ ≤
        (1 - Real.exp y / p) * Real.exp (8 * γ * (Real.log p / p)) := by
      have h1 : 8 * γ * (Real.log p / p) = 8 * y / p := by
        rw [hy]
        ring
      have h2 : 1 - (p : ℝ)⁻¹ = (1 - Real.exp y / p) + (Real.exp y - 1) / p := by
        rw [sub_div, one_div]
        ring
      have h3 : (Real.exp y - 1) / p ≤ (1 - Real.exp y / p) * (8 * y / p) := by
        have h4 : (Real.exp y - 1) / p ≤ 2 * y / p := div_le_div_of_nonneg_right hexp hp0.le
        have h5 : 2 * y / p = (1 / 4) * (8 * y / p) := by ring
        refine le_trans h4 (h5 ▸ mul_le_mul_of_nonneg_right (by linarith) ?_)
        positivity
      have h6 : 8 * y / p + 1 ≤ Real.exp (8 * y / p) := Real.add_one_le_exp _
      rw [h1, h2]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h6 h1q.le)
      rw [mul_add, mul_one]
      linarith
    rw [inv_eq_one_div, inv_eq_one_div (1 - (p : ℝ)⁻¹), one_div_mul_eq_div,
      div_le_div_iff₀ h1q h1p, one_mul, mul_comm (Real.exp _)]
    exact hkey
  refine le_trans (Finset.prod_le_prod (fun p hp => ?_) hfac) ?_
  · have hp' := (mem_halaszPrimes.mp hp).1
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp'.one_lt
    have : (p : ℝ) ^ (-(1 - γ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
    exact inv_nonneg.mpr (by linarith)
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum]
  have hsum : ∑ p ∈ halaszPrimes x, Real.log p / p ≤ Real.log x + Cm := by
    have h2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
    have e : halaszPrimes x = (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime := by
      ext p
      simp only [halaszPrimes, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨h1, h3⟩, hp⟩
        exact ⟨⟨by omega, h3⟩, hp⟩
      · rintro ⟨⟨_, h3⟩, hp⟩
        exact ⟨⟨hp.two_le, h3⟩, hp⟩
    have h3 := (abs_le.mp (hM ⌊x⌋₊ h2)).2
    have h4 : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < ⌊x⌋₊)) (Nat.floor_le (by linarith))
    rw [e]
    unfold Selberg.SieveDensity.mertensLogSum at h3
    linarith
  have h5 : 8 * γ * ∑ p ∈ halaszPrimes x, Real.log p / p ≤ 2 * (1 + Cm) := by
    refine le_trans (mul_le_mul_of_nonneg_left hsum (by positivity)) ?_
    have h6 : 8 * γ * (Real.log x + Cm) = 2 + 8 * γ * Cm := by
      rw [mul_add, mul_assoc 8 γ (Real.log x), hγL]
      ring
    have h7 := mul_le_mul_of_nonneg_right hγ1 hCm.le
    rw [h6]
    nlinarith
  have h8 := mul_le_mul (hP x hx) (Real.exp_le_exp.mpr h5) (Real.exp_pos _).le
    (mul_nonneg hC0.le (by linarith))
  refine le_trans h8 (le_of_eq (by ring))

lemma W_bound : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 3 ≤ x → ∀ β : ℝ, 0 < β → β ≤ 2 →
    ∑' n : ℕ, W x n * (n : ℝ) ^ (-(1 + β)) ≤ C * min (Real.log x) (1 / β) := by
  obtain ⟨C0, hC0, hP⟩ := primeProduct_le
  refine ⟨max C0 3, lt_of_lt_of_le hC0 (le_max_left _ _), fun x hx β hβ hβ2 => ?_⟩
  have hL := one_le_log_of_three_le hx
  have hmin0 : 0 ≤ min (Real.log x) (1 / β) := le_min (by linarith) (by positivity)
  rcases le_total (Real.log x) (1 / β) with h | h
  · rw [min_eq_left h]
    have h1 : ∑' n : ℕ, W x n * (n : ℝ) ^ (-(1 + β)) ≤
        ∑' n : ℕ, W x n * (n : ℝ) ^ (-(1 : ℝ)) := by
      refine tsum_le_tsum (fun n => ?_) (summable_W x _ (by linarith)) (summable_W x _ one_pos)
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [W_zero, zero_mul, zero_mul]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)) (W_nonneg x n)
    have h2 : ∑' n : ℕ, W x n * (n : ℝ) ^ (-(1 : ℝ)) = halaszPrimeProduct x := by
      rw [W_tsum_eq x 1 one_pos, halaszPrimeProduct]
      exact Finset.prod_congr rfl fun p _ => by rw [Real.rpow_neg_one]
    refine le_trans (le_trans h1 (h2 ▸ hP x hx)) ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
  · rw [min_eq_right h]
    have h1 : ∑' n : ℕ, W x n * (n : ℝ) ^ (-(1 + β)) ≤ ∑' n : ℕ, (n : ℝ) ^ (-(1 + β)) := by
      refine tsum_le_tsum (fun n => ?_) (summable_W x _ (by linarith))
        (Real.summable_nat_rpow.mpr (by linarith))
      exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg n) _) (W_le_one x n)
    refine le_trans (le_trans h1 (tsum_rpow_le β hβ)) ?_
    have h2 : 1 + 1 / β ≤ 3 * (1 / β) := by
      have : 1 ≤ 2 * (1 / β) := by
        rw [mul_one_div, le_div_iff₀ hβ]
        linarith
      linarith
    exact le_trans h2 (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

lemma W_log_bound : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 3 ≤ x → ∀ β : ℝ, 0 < β → β ≤ 2 →
    Summable (fun n : ℕ => W x n * Real.log n ^ 2 * (n : ℝ) ^ (-(1 + β))) ∧
    ∑' n : ℕ, W x n * Real.log n ^ 2 * (n : ℝ) ^ (-(1 + β)) ≤
      C * min (Real.log x) (1 / β) ^ 3 := by
  obtain ⟨CR, hCR, hR⟩ := rankin
  refine ⟨64 * (1 + CR), by positivity, fun x hx β hβ hβ2 => ?_⟩
  have hL := one_le_log_of_three_le hx
  have hnn : ∀ n : ℕ, 0 ≤ W x n * Real.log n ^ 2 * (n : ℝ) ^ (-(1 + β)) := fun n =>
    mul_nonneg (mul_nonneg (W_nonneg x n) (sq_nonneg _))
      (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hb : ∀ n : ℕ, W x n * Real.log n ^ 2 * (n : ℝ) ^ (-(1 + β)) ≤
      16 / β ^ 2 * (n : ℝ) ^ (-(1 + β / 2)) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [W_zero, zero_mul, zero_mul]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg 0) _)
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 := sq_log_le n (β / 2) (by linarith)
    have e : (4 : ℝ) / (β / 2) ^ 2 = 16 / β ^ 2 := by
      field_simp
      ring
    rw [e] at h1
    have h2 : W x n * Real.log n ^ 2 ≤ 16 / β ^ 2 * (n : ℝ) ^ (β / 2) := by
      refine le_trans (mul_le_of_le_one_left (sq_nonneg _) (W_le_one x n)) h1
    refine le_trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hn0.le _)) (le_of_eq ?_)
    rw [mul_assoc, ← Real.rpow_add hn0]
    congr 2
    ring
  have hsb : Summable (fun n : ℕ => 16 / β ^ 2 * (n : ℝ) ^ (-(1 + β / 2))) :=
    (Real.summable_nat_rpow.mpr (by linarith)).mul_left _
  have hs : Summable (fun n : ℕ => W x n * Real.log n ^ 2 * (n : ℝ) ^ (-(1 + β))) :=
    Summable.of_nonneg_of_le hnn hb hsb
  refine ⟨hs, ?_⟩
  have hA : ∑' n : ℕ, W x n * Real.log n ^ 2 * (n : ℝ) ^ (-(1 + β)) ≤ 64 * (1 / β) ^ 3 := by
    refine le_trans (tsum_le_tsum hb hs hsb) ?_
    rw [tsum_mul_left]
    refine le_trans (mul_le_mul_of_nonneg_left (tsum_rpow_le (β / 2) (by linarith))
      (by positivity)) ?_
    have h2 : 1 + 1 / (β / 2) ≤ 4 / β := by
      have e : 1 + 1 / (β / 2) = (β + 2) / β := by
        field_simp
      rw [e]
      exact div_le_div_of_nonneg_right (by linarith) hβ.le
    refine le_trans (mul_le_mul_of_nonneg_left h2 (by positivity)) (le_of_eq ?_)
    field_simp
    ring
  have hB : ∑' n : ℕ, W x n * Real.log n ^ 2 * (n : ℝ) ^ (-(1 + β)) ≤
      64 * CR * Real.log x ^ 3 := by
    set γ : ℝ := 1 / (4 * Real.log x) with hγ
    have hγ0 : 0 < γ := by positivity
    have hγ1 : γ ≤ 1 / 4 := by
      rw [hγ]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hc : ∀ n : ℕ, W x n * Real.log n ^ 2 * (n : ℝ) ^ (-(1 + β)) ≤
        64 * Real.log x ^ 2 * (W x n * (n : ℝ) ^ (-(1 - γ))) := by
      intro n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [W_zero, zero_mul, zero_mul, zero_mul, mul_zero]
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have h1 := sq_log_le n γ hγ0
      have e : (4 : ℝ) / γ ^ 2 = 64 * Real.log x ^ 2 := by
        rw [hγ]
        field_simp
        ring
      rw [e] at h1
      have h2 : (n : ℝ) ^ (-(1 + β)) ≤ (n : ℝ) ^ (-(1 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      have h3 : (n : ℝ) ^ γ * (n : ℝ) ^ (-(1 : ℝ)) = (n : ℝ) ^ (-(1 - γ)) := by
        rw [← Real.rpow_add hn0]
        congr 1
        ring
      have h4 := mul_le_mul h1 h2 (Real.rpow_nonneg hn0.le _)
        (mul_nonneg (by positivity) (Real.rpow_nonneg hn0.le _))
      rw [mul_assoc (64 * Real.log x ^ 2), h3] at h4
      have h5 := mul_le_mul_of_nonneg_left h4 (W_nonneg x n)
      rw [mul_assoc]
      refine le_trans h5 (le_of_eq (by ring))
    have hsc := (summable_W x (1 - γ) (by linarith)).mul_left (64 * Real.log x ^ 2)
    refine le_trans (tsum_le_tsum hc hs hsc) ?_
    rw [tsum_mul_left]
    refine le_trans (mul_le_mul_of_nonneg_left (hR x hx) (by positivity)) (le_of_eq (by ring))
  rcases le_total (Real.log x) (1 / β) with h | h
  · rw [min_eq_left h]
    refine le_trans hB (mul_le_mul_of_nonneg_right ?_ (by positivity))
    linarith
  · rw [min_eq_right h]
    refine le_trans hA (mul_le_mul_of_nonneg_right ?_ (by positivity))
    linarith

/-! ### The factorisation `F = H G` -/

/-- `Ft` as an arithmetic function. -/
def Fa (f : ℕ → ℝ) (x : ℝ) : ArithmeticFunction ℂ := ⟨fun n => Ft f x n, Ft_zero f x⟩

/-- `Gt` as an arithmetic function. -/
def Ga (f : ℕ → ℝ) (x : ℝ) : ArithmeticFunction ℂ := ⟨fun n => Gt f x n, Gt_zero f x⟩

/-- The Dirichlet inverse of `Gt`. -/
def Ua (f : ℕ → ℝ) (x : ℝ) : ArithmeticFunction ℂ :=
  ⟨fun n => (moebius n : ℂ) * Gt f x n, by simp [Gt_zero]⟩

/-- The quotient `H = F / G`. -/
def Ha (f : ℕ → ℝ) (x : ℝ) : ArithmeticFunction ℂ := Fa f x * Ua f x

lemma Ua_mul_Ga (f : ℕ → ℝ) (x : ℝ) : Ua f x * Ga f x = 1 := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [ArithmeticFunction.mul_apply]
  have e : ∑ p ∈ n.divisorsAntidiagonal, Ua f x p.1 * Ga f x p.2 =
      (∑ d ∈ n.divisors, (moebius d : ℂ)) * Gt f x n := by
    rw [Finset.sum_mul, ← Nat.sum_divisorsAntidiagonal (fun a _ => (moebius a : ℂ) * Gt f x n)]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' := Nat.mem_divisorsAntidiagonal.mp hp
    have h0 : p.1 * p.2 ≠ 0 := by
      rw [hp'.1]
      exact hn
    have h1 : p.1 ≠ 0 := left_ne_zero_of_mul h0
    have h2 : p.2 ≠ 0 := right_ne_zero_of_mul h0
    show (moebius p.1 : ℂ) * Gt f x p.1 * Gt f x p.2 = (moebius p.1 : ℂ) * Gt f x n
    rw [mul_assoc, ← Gt_mul f x h1 h2, hp'.1]
  rw [e]
  have hm : (∑ d ∈ n.divisors, (moebius d : ℂ)) = if n = 1 then 1 else 0 := by
    have h := congrArg (fun F : ArithmeticFunction ℤ => F n)
      ArithmeticFunction.moebius_mul_coe_zeta
    simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
    exact_mod_cast h
  rw [hm, ArithmeticFunction.one_apply]
  split_ifs with h1
  · rw [h1, Gt_one, one_mul]
  · rw [zero_mul]

lemma Ha_mul_Ga (f : ℕ → ℝ) (x : ℝ) : Ha f x * Ga f x = Fa f x := by
  rw [Ha, mul_assoc, Ua_mul_Ga, mul_one]

lemma isMult_of (g : ℕ → ℂ) (h0 : g 0 = 0) (h : IsMultiplicative g) :
    ArithmeticFunction.IsMultiplicative (⟨g, h0⟩ : ArithmeticFunction ℂ) := by
  refine ⟨h.1, fun {m n} hc => ?_⟩
  show g (m * n) = g m * g n
  rcases eq_or_ne m 0 with rfl | hm
  · rw [zero_mul, h0, zero_mul]
  rcases eq_or_ne n 0 with rfl | hn
  · rw [mul_zero, h0, mul_zero]
  exact h.2 m n (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn) hc

lemma Ha_isMultiplicative {f : ℕ → ℝ} (hf : IsMultiplicativeReal f) (x : ℝ) :
    ArithmeticFunction.IsMultiplicative (Ha f x) := by
  have hF : ArithmeticFunction.IsMultiplicative (Fa f x) :=
    isMult_of _ _ (halaszTruncatedFunction_isMultiplicative (fun k => (f k : ℂ)) x)
  have hU : ArithmeticFunction.IsMultiplicative (Ua f x) := by
    refine isMult_of _ _ ⟨?_, fun m n hm hn hc => ?_⟩
    · show (moebius 1 : ℂ) * Gt f x 1 = 1
      rw [ArithmeticFunction.moebius_apply_one, Int.cast_one, one_mul, Gt_one]
    · show (moebius (m * n) : ℂ) * Gt f x (m * n) =
        ((moebius m : ℂ) * Gt f x m) * ((moebius n : ℂ) * Gt f x n)
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc,
        Gt_mul f x (by omega) (by omega), Int.cast_mul]
      ring
  exact hF.mul hU

lemma Ft_prime_pow (f : ℕ → ℝ) (x : ℝ) {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : k ≠ 0) :
    Ft f x (p ^ k) = if p ∈ halaszPrimes x then (f (p ^ k) : ℂ) else 0 := by
  have hpf : (p ^ k).primeFactors = {p} := Nat.primeFactors_prime_pow hk hp
  have hn : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
  unfold Ft halaszTruncatedFunction
  split_ifs with h
  · rw [truncatedBy_eq_of_smooth _ _ hn (by
      intro q hq
      rw [hpf, Finset.mem_singleton] at hq
      rw [hq]
      exact h), hpf, Finset.prod_singleton, hp.factorization_pow, Finsupp.single_eq_same]
  · refine truncatedBy_eq_zero_of_not_smooth _ _ (Or.inr ⟨p, ?_, h⟩)
    rw [hpf]
    exact Finset.mem_singleton_self p

lemma Ha_prime_pow (f : ℕ → ℝ) (x : ℝ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    Ha f x (p ^ (k + 1)) = Ft f x (p ^ (k + 1)) - Gt f x p * Ft f x (p ^ k) := by
  rw [Ha, mul_comm, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b => Ua f x a * Fa f x b),
    Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ', Finset.sum_range_succ']
  have hz : ∑ j ∈ Finset.range k,
      Ua f x (p ^ (j + 1 + 1)) * Fa f x (p ^ (k + 1) / p ^ (j + 1 + 1)) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hμ : moebius (p ^ (j + 1 + 1)) = 0 := by
      rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega), if_neg (by omega)]
    show (moebius (p ^ (j + 1 + 1)) : ℂ) * Gt f x (p ^ (j + 1 + 1)) * _ = 0
    rw [hμ, Int.cast_zero, zero_mul, zero_mul]
  rw [hz, zero_add]
  show (moebius (p ^ (0 + 1)) : ℂ) * Gt f x (p ^ (0 + 1)) * Ft f x (p ^ (k + 1) / p ^ (0 + 1)) +
      (moebius (p ^ 0) : ℂ) * Gt f x (p ^ 0) * Ft f x (p ^ (k + 1) / p ^ 0) = _
  have hd : p ^ (k + 1) / p = p ^ k := by
    rw [pow_succ, Nat.mul_div_cancel _ hp.pos]
  rw [zero_add, pow_one, pow_zero, ArithmeticFunction.moebius_apply_prime hp,
    ArithmeticFunction.moebius_apply_one, Gt_one, Nat.div_one, hd]
  push_cast
  ring

lemma Gt_prime (f : ℕ → ℝ) (x : ℝ) {p : ℕ} (hp : p.Prime) :
    Gt f x p = if p ∈ halaszPrimes x then (f p : ℂ) else 0 := by
  rw [Gt_eq f x hp.ne_zero, hp.primeFactors]
  have e : gc f p = (f p : ℂ) := by
    have h := gc_prime_pow f hp 1
    rwa [pow_one, pow_one] at h
  simp only [Finset.mem_singleton, forall_eq, e]

lemma norm_Ha_prime_pow {f : ℕ → ℝ} (hf : IsMultiplicativeReal f)
    (hf01 : ∀ n : ℕ, 1 ≤ n → 0 ≤ f n ∧ f n ≤ 1) (x : ℝ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ‖Ha f x (p ^ (k + 1))‖ ≤ 1 ∧ Ha f x p = 0 := by
  have h1 : Ha f x p = 0 := by
    have h := Ha_prime_pow f x hp 0
    rw [zero_add, pow_one, pow_zero] at h
    have hF1 : Ft f x 1 = 1 := (halaszTruncatedFunction_isMultiplicative _ x).1
    have hFp : Ft f x p = Gt f x p := by
      have h2 := Ft_prime_pow f x hp one_ne_zero
      rw [pow_one] at h2
      rw [h2, Gt_prime f x hp]
    rw [h, hF1, hFp, mul_one, sub_self]
  refine ⟨?_, h1⟩
  rw [Ha_prime_pow f x hp k, Ft_prime_pow f x hp (Nat.succ_ne_zero k), Gt_prime f x hp]
  split_ifs with hm
  · have hk : Ft f x (p ^ k) = (f (p ^ k) : ℂ) := by
      rcases eq_or_ne k 0 with rfl | hk
      · rw [pow_zero, hf.1, Complex.ofReal_one]
        exact (halaszTruncatedFunction_isMultiplicative _ x).1
      · rw [Ft_prime_pow f x hp hk, if_pos hm]
    rw [hk, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_le]
    have ha := hf01 (p ^ (k + 1)) (Nat.one_le_pow _ _ hp.pos)
    have hb := hf01 p hp.one_le
    have hc := hf01 (p ^ k) (Nat.one_le_pow _ _ hp.pos)
    have hbc : f p * f (p ^ k) ≤ 1 := mul_le_one₀ hb.2 hc.1 hc.2
    have hbc0 : 0 ≤ f p * f (p ^ k) := mul_nonneg hb.1 hc.1
    constructor <;> linarith [ha.1, ha.2]
  · rw [zero_mul, sub_zero, norm_zero]
    exact zero_le_one

lemma local_bound {f : ℕ → ℝ} (hf : IsMultiplicativeReal f)
    (hf01 : ∀ n : ℕ, 1 ≤ n → 0 ≤ f n ∧ f n ≤ 1) (x : ℝ)
    (a : ℕ → ℂ) (ha : ∀ n, a n = (‖Ha f x n‖ : ℂ)) (ha1 : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ 1)
    {p : ℕ} (hp : p.Prime) :
    ‖halaszLocalFactor a p (((3 / 4 : ℝ)) : ℂ)‖ ≤
      Real.exp (3 * (p : ℝ) ^ (-(3 / 2) : ℝ)) := by
  have hs : 0 < (((3 / 4 : ℝ)) : ℂ).re := by
    rw [Complex.ofReal_re]
    norm_num
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (p : ℝ) ^ (-(3 / 4) : ℝ) := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := hr ▸ Real.rpow_nonneg hp0.le _
  have hr35 : r ≤ 3 / 5 := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by norm_num) ?_
    have h1 : r ^ 4 = (p : ℝ) ^ (-3 : ℝ) := by
      rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
      norm_num
    have h2 : (p : ℝ) ^ (-3 : ℝ) ≤ (2 : ℝ) ^ (-3 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by norm_num)
    have h3 : (2 : ℝ) ^ (-3 : ℝ) = 1 / 8 := by
      rw [Real.rpow_neg (by norm_num), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
      norm_num
    rw [h1]
    refine le_trans h2 ?_
    rw [h3]
    norm_num
  have hr1 : r < 1 := by linarith
  have hsum := summable_halaszLocalTerm_norm (f := a) ha1 hp.two_le hs
  have hb : ∀ k : ℕ, ‖halaszLocalTerm a p (((3 / 4 : ℝ)) : ℂ) k‖ ≤ r ^ k := by
    intro k
    have h := halaszLocalTerm_norm_le (f := a) ha1 hp.two_le hs k
    rwa [Complex.ofReal_re, ← hr] at h
  have h1 : halaszLocalTerm a p (((3 / 4 : ℝ)) : ℂ) 1 = 0 := by
    rw [halaszLocalTerm_eq_of_ne_zero _ _ _ one_ne_zero, halaszPrimePow, pow_one, ha p,
      (norm_Ha_prime_pow hf hf01 x hp 0).2, norm_zero, Complex.ofReal_zero, zero_mul]
  have hsum2 : Summable (fun k => ‖halaszLocalTerm a p (((3 / 4 : ℝ)) : ℂ) (k + 2)‖) :=
    (summable_nat_add_iff (f := fun k => ‖halaszLocalTerm a p (((3 / 4 : ℝ)) : ℂ) k‖) 2).mpr hsum
  have htail : ∑' k : ℕ, ‖halaszLocalTerm a p (((3 / 4 : ℝ)) : ℂ) (k + 2)‖ ≤
      r ^ 2 * (1 - r)⁻¹ := by
    have hg : Summable (fun k : ℕ => r ^ 2 * r ^ k) :=
      (summable_geometric_of_lt_one hr0 hr1).mul_left _
    refine le_trans (tsum_le_tsum (fun k => ?_) hsum2 hg) (le_of_eq ?_)
    · refine le_trans (hb (k + 2)) (le_of_eq ?_)
      rw [pow_add, mul_comm]
    · rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
  have hfirst : ∑ i ∈ Finset.range 2, ‖halaszLocalTerm a p (((3 / 4 : ℝ)) : ℂ) i‖ = 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, halaszLocalTerm_zero, h1, norm_one,
      norm_zero, add_zero]
  have hall := sum_add_tsum_nat_add 2 hsum
  rw [hfirst] at hall
  have h2 : ‖halaszLocalFactor a p (((3 / 4 : ℝ)) : ℂ)‖ ≤ 1 + r ^ 2 * (1 - r)⁻¹ := by
    refine le_trans (norm_tsum_le_tsum_norm hsum) ?_
    rw [← hall]
    exact add_le_add le_rfl htail
  have h3 : r ^ 2 * (1 - r)⁻¹ ≤ 3 * r ^ 2 := by
    have h4 : (1 - r)⁻¹ ≤ 3 := by
      have h5 : (2 / 5 : ℝ) ≤ 1 - r := by linarith
      have h6 := inv_anti₀ (by norm_num : (0 : ℝ) < 2 / 5) h5
      refine le_trans h6 (by norm_num)
    refine le_trans (mul_le_mul_of_nonneg_left h4 (sq_nonneg _)) (le_of_eq (by ring))
  have h7 : r ^ 2 = (p : ℝ) ^ (-(3 / 2) : ℝ) := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
    norm_num
  refine le_trans h2 ?_
  have h8 := Real.add_one_le_exp (3 * (p : ℝ) ^ (-(3 / 2) : ℝ))
  rw [h7] at h3 ⊢
  linarith

lemma Ha_sum_le : ∃ C : ℝ, 0 < C ∧ ∀ f : ℕ → ℝ, IsMultiplicativeReal f →
    (∀ n : ℕ, 1 ≤ n → 0 ≤ f n ∧ f n ≤ 1) → ∀ x : ℝ,
    Summable (fun n : ℕ => ‖Ha f x n‖ * (n : ℝ) ^ (-(3 / 4) : ℝ)) ∧
    ∑' n : ℕ, ‖Ha f x n‖ * (n : ℝ) ^ (-(3 / 4) : ℝ) ≤ C := by
  have hps : Summable (fun n : ℕ => (n : ℝ) ^ (-(3 / 2) : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  refine ⟨Real.exp (3 * ∑' n : ℕ, (n : ℝ) ^ (-(3 / 2) : ℝ)), Real.exp_pos _,
    fun f hf hf01 x => ?_⟩
  set a : ℕ → ℂ := fun n => (‖Ha f x n‖ : ℂ) with ha
  have hmul := Ha_isMultiplicative hf x
  have ham : IsMultiplicative a := by
    constructor
    · simp only [ha, hmul.1, norm_one, Complex.ofReal_one]
    · intro m n _ _ hc
      simp only [ha, hmul.map_mul_of_coprime hc, norm_mul, Complex.ofReal_mul]
  have ha1 : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ 1 := by
    intro n hn
    rw [multiplicative_prod_primeFactors ham hn, norm_prod]
    refine Finset.prod_le_one (fun _ _ => norm_nonneg _) fun p hp => ?_
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hk : n.factorization p ≠ 0 := by
      have : p ∈ n.factorization.support := by
        rwa [Nat.support_factorization]
      exact Finsupp.mem_support_iff.mp this
    obtain ⟨k, hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [hk']
    simp only [ha, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    exact (norm_Ha_prime_pow hf hf01 x hp' k).1
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, ‖Ha f x n‖ * (n : ℝ) ^ (-(3 / 4) : ℝ) ≤
      Real.exp (3 * ∑' n : ℕ, (n : ℝ) ^ (-(3 / 2) : ℝ)) := by
    intro N
    set P := halaszPrimes (N : ℝ) with hPd
    have hP : ∀ p ∈ P, Nat.Prime p := fun p hp => (mem_halaszPrimes.mp hp).1
    have hs : 0 < (((3 / 4 : ℝ)) : ℂ).re := by
      rw [Complex.ofReal_re]
      norm_num
    obtain ⟨hsn, hprod⟩ := summable_dirichletTerm_truncatedBy_and_eulerProduct (P := P) hP ha1 hs
    set t : ℕ → ℂ := fun n => halaszDirichletTerm (truncatedBy P a) (((3 / 4 : ℝ)) : ℂ) n with ht
    have htr : ∀ n : ℕ, t n = (‖t n‖ : ℂ) := by
      intro n
      rcases eq_or_ne n 0 with rfl | hn
      · simp [ht, halaszDirichletTerm]
      have h1 : truncatedBy P a n = (‖truncatedBy P a n‖ : ℂ) := by
        by_cases h : ∀ p ∈ n.primeFactors, p ∈ P
        · have e : truncatedBy P a n =
              ((∏ p ∈ n.primeFactors, ‖Ha f x (p ^ n.factorization p)‖ : ℝ) : ℂ) := by
            rw [truncatedBy_eq_of_smooth _ _ hn h, Complex.ofReal_prod]
          rw [e, Complex.norm_real, Real.norm_of_nonneg
            (Finset.prod_nonneg fun _ _ => norm_nonneg _)]
        · have h0 : truncatedBy P a n = 0 := by
            refine truncatedBy_eq_zero_of_not_smooth _ _ (Or.inr ?_)
            by_contra hc
            push_neg at hc
            exact h hc
          rw [h0, norm_zero, Complex.ofReal_zero]
      simp only [ht, halaszDirichletTerm]
      rw [npow_real (3 / 4) hn, h1, ← Complex.ofReal_mul, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (norm_nonneg _)
          (Real.rpow_nonneg (Nat.cast_nonneg n) _))]
    have h1 : ∀ n ∈ Finset.range N, ‖Ha f x n‖ * (n : ℝ) ^ (-(3 / 4) : ℝ) = ‖t n‖ := by
      intro n hn
      rw [Finset.mem_range] at hn
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [ht, halaszDirichletTerm]
      have hsm : ∀ p ∈ n.primeFactors, p ∈ P := by
        intro p hp
        have h2 := Nat.mem_primeFactors.mp hp
        refine mem_halaszPrimes.mpr ⟨h2.1, ?_⟩
        have h3 : p ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) h2.2.1
        exact_mod_cast (le_trans h3 hn.le)
      have h2 : truncatedBy P a n = a n := by
        rw [truncatedBy_eq_of_smooth _ _ hn0 hsm,
          ← multiplicative_prod_primeFactors ham (Nat.pos_of_ne_zero hn0)]
      simp only [ht, halaszDirichletTerm]
      rw [norm_mul, norm_halaszNPow_of_pos (Nat.pos_of_ne_zero hn0), Complex.ofReal_re, h2]
      simp only [ha, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    rw [Finset.sum_congr rfl h1]
    refine le_trans (sum_le_tsum _ (fun _ _ => norm_nonneg _) hsn) ?_
    have h4 : ∑' n, ‖t n‖ = ‖halaszGenDS (truncatedBy P a) (((3 / 4 : ℝ)) : ℂ)‖ := by
      have h5 : halaszGenDS (truncatedBy P a) (((3 / 4 : ℝ)) : ℂ) = ((∑' n, ‖t n‖ : ℝ) : ℂ) := by
        rw [Complex.ofReal_tsum]
        exact tsum_congr htr
      rw [h5, Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)]
    change ∑' n, ‖t n‖ ≤ _
    rw [h4, ← hprod, norm_prod]
    refine le_trans (Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      fun p hp => local_bound hf hf01 x a (fun _ => rfl) ha1 (hP p hp)) ?_
    rw [← Real.exp_sum, Real.exp_le_exp, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact sum_le_tsum _ (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) hps
  have hnn : ∀ n : ℕ, 0 ≤ ‖Ha f x n‖ * (n : ℝ) ^ (-(3 / 4) : ℝ) := fun n =>
    mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  exact ⟨summable_of_sum_range_le hnn hpart, Real.tsum_le_of_sum_range_le hnn hpart⟩

/-! ### The derivative `F' = H' G - F · L(c)` -/

open LSeries.notation in
lemma conv_Ha_Gt (f : ℕ → ℝ) (x : ℝ) : (⇑(Ha f x) ⍟ Gt f x) = Ft f x := by
  funext n
  rw [LSeries.convolution_def]
  have h := congrArg (fun F : ArithmeticFunction ℂ => F n) (Ha_mul_Ga f x)
  simp only [ArithmeticFunction.mul_apply] at h
  exact h

/-- `c(n) = g(n) Λ(n)`. -/
def cf (f : ℕ → ℝ) (x : ℝ) (n : ℕ) : ℂ := Gt f x n * (ArithmeticFunction.vonMangoldt n : ℂ)

lemma norm_cf_le {f : ℕ → ℝ} (hf01 : ∀ n : ℕ, 1 ≤ n → 0 ≤ f n ∧ f n ≤ 1) (x : ℝ) (n : ℕ) :
    ‖cf f x n‖ ≤ Real.log n := by
  rw [cf, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  refine le_trans (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg
    (le_trans (norm_Gt_le_W hf01 x n) (W_le_one x n)))
    ArithmeticFunction.vonMangoldt_le_log

open LSeries.notation in
lemma conv_cf_Gt (f : ℕ → ℝ) (x : ℝ) : (cf f x ⍟ Gt f x) = LSeries.logMul (Gt f x) := by
  funext n
  rw [LSeries.convolution_def]
  show ∑ p ∈ n.divisorsAntidiagonal, cf f x p.1 * Gt f x p.2 = Complex.log n * Gt f x n
  have e : ∑ p ∈ n.divisorsAntidiagonal, cf f x p.1 * Gt f x p.2 =
      (∑ d ∈ n.divisors, (ArithmeticFunction.vonMangoldt d : ℂ)) * Gt f x n := by
    rw [Finset.sum_mul, ← Nat.sum_divisorsAntidiagonal
      (fun a _ => (ArithmeticFunction.vonMangoldt a : ℂ) * Gt f x n)]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' := Nat.mem_divisorsAntidiagonal.mp hp
    have h0 : p.1 * p.2 ≠ 0 := by
      rw [hp'.1]
      exact hp'.2
    have h1 : p.1 ≠ 0 := left_ne_zero_of_mul h0
    have h2 : p.2 ≠ 0 := right_ne_zero_of_mul h0
    rw [cf, mul_right_comm, ← Gt_mul f x h1 h2, hp'.1, mul_comm]
  rw [e, ← Complex.ofReal_sum, ArithmeticFunction.vonMangoldt_sum, ← Complex.natCast_log]

lemma LSeriesSummable_of_norm_le (g : ℕ → ℂ) (s : ℂ) (u : ℕ → ℝ) (hu : Summable u)
    (hu0 : ∀ n, 0 ≤ u n) (h : ∀ n : ℕ, n ≠ 0 → ‖g n‖ * (n : ℝ) ^ (-s.re) ≤ u n) :
    LSeriesSummable g s := by
  refine Summable.of_norm_bounded u hu fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · rw [LSeries.term_zero, norm_zero]
    exact hu0 0
  have hn0 : 0 < n := Nat.pos_of_ne_zero hn
  rw [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_natCast_cpow_of_pos hn0,
    div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg n)]
  exact h n hn

lemma abscissa_le_of (g : ℕ → ℂ) (a : ℝ) (h : ∀ y : ℝ, a < y → LSeriesSummable g y) {s : ℂ}
    (hs : a < s.re) : LSeries.abscissaOfAbsConv g < s.re :=
  lt_of_le_of_lt (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable h)
    (by exact_mod_cast hs)

lemma summable_of_W (g : ℕ → ℂ) (x : ℝ) (hg : ∀ n, ‖g n‖ ≤ W x n) (s : ℂ) (hs : 0 < s.re) :
    LSeriesSummable g s :=
  LSeriesSummable_of_norm_le g s _ (summable_W x s.re hs)
    (fun n => mul_nonneg (W_nonneg x n) (Real.rpow_nonneg (Nat.cast_nonneg n) _))
    (fun n _ => mul_le_mul_of_nonneg_right (hg n) (Real.rpow_nonneg (Nat.cast_nonneg n) _))

lemma summable_Ha (f : ℕ → ℝ) (x : ℝ)
    (hH : Summable (fun n : ℕ => ‖Ha f x n‖ * (n : ℝ) ^ (-(3 / 4) : ℝ))) (s : ℂ)
    (hs : 3 / 4 ≤ s.re) : LSeriesSummable (⇑(Ha f x)) s := by
  refine LSeriesSummable_of_norm_le _ s _ hH
    (fun n => mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) _))
    fun n hn => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.pos_of_ne_zero hn) (by linarith)

open LSeries.notation in
lemma deriv_formula {f : ℕ → ℝ} (hf01 : ∀ n : ℕ, 1 ≤ n → 0 ≤ f n ∧ f n ≤ 1) (x : ℝ)
    (hH : Summable (fun n : ℕ => ‖Ha f x n‖ * (n : ℝ) ^ (-(3 / 4) : ℝ))) {s : ℂ}
    (hs : 1 < s.re) :
    deriv (halaszEulerProduct (fun n => (f n : ℂ)) x) s =
      -(LSeries (LSeries.logMul (⇑(Ha f x))) s) * LSeries (Gt f x) s -
        LSeries (Ft f x) s * LSeries (cf f x) s := by
  have hf1 : ∀ n : ℕ, 1 ≤ n → ‖((f n : ℝ) : ℂ)‖ ≤ 1 := fun n hn => by
    rw [Complex.norm_real, Real.norm_of_nonneg (hf01 n hn).1]
    exact (hf01 n hn).2
  have hF : ∀ z : ℂ, 0 < z.re →
      halaszEulerProduct (fun n => (f n : ℂ)) x z = LSeries (Ft f x) z := fun z hz => by
    rw [halaszEulerProduct_eq_dirichletSeries hf1 x hz, LSeries_eq_genDS _ (Ft_zero f x)]
    rfl
  have hHs : ∀ z : ℂ, 3 / 4 ≤ z.re → LSeriesSummable (⇑(Ha f x)) z := summable_Ha f x hH
  have hGs : ∀ z : ℂ, 0 < z.re → LSeriesSummable (Gt f x) z :=
    fun z hz => summable_of_W _ x (norm_Gt_le_W hf01 x) z hz
  have hFG : ∀ z : ℂ, 3 / 4 < z.re →
      LSeries (Ft f x) z = LSeries (⇑(Ha f x)) z * LSeries (Gt f x) z := fun z hz => by
    rw [← conv_Ha_Gt f x, LSeries_convolution' (hHs z hz.le) (hGs z (by linarith))]
  have habsH : LSeries.abscissaOfAbsConv (⇑(Ha f x)) < s.re :=
    abscissa_le_of _ (3 / 4) (fun y hy => hHs y (by rw [Complex.ofReal_re]; exact hy.le))
      (by linarith)
  have habsG : LSeries.abscissaOfAbsConv (Gt f x) < s.re :=
    abscissa_le_of _ 0 (fun y hy => hGs y (by rw [Complex.ofReal_re]; exact hy)) (by linarith)
  have hopen : IsOpen {z : ℂ | 3 / 4 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hmem : s ∈ {z : ℂ | 3 / 4 < z.re} := by
    show 3 / 4 < s.re
    linarith
  have heq : halaszEulerProduct (fun n => (f n : ℂ)) x =ᶠ[𝓝 s]
      fun z => LSeries (⇑(Ha f x)) z * LSeries (Gt f x) z := by
    refine Filter.eventuallyEq_of_mem (hopen.mem_nhds hmem) fun z hz => ?_
    have hz' : 3 / 4 < z.re := hz
    rw [hF z (by linarith), hFG z hz']
  have hd := (LSeries_hasDerivAt habsH).mul (LSeries_hasDerivAt habsG)
  rw [heq.deriv_eq, hd.deriv, hFG s (by linarith)]
  have hc : LSeriesSummable (cf f x) s := by
    have hsum := summable_log_rpow s.re hs
    refine LSeriesSummable_of_norm_le _ s _ hsum
      (fun n => mul_nonneg (Real.log_natCast_nonneg n)
        (Real.rpow_nonneg (Nat.cast_nonneg n) _))
      fun n _ => mul_le_mul_of_nonneg_right (norm_cf_le hf01 x n)
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hGlog : LSeries (LSeries.logMul (Gt f x)) s =
      LSeries (cf f x) s * LSeries (Gt f x) s := by
    rw [← conv_cf_Gt f x, LSeries_convolution' hc (hGs s (by linarith))]
  rw [hGlog]
  ring

/-! ### The partial sums of `c` -/

/-- `ψ(k) = ∑_{n ≤ k} Λ(n)`. -/
def psi (k : ℕ) : ℝ := ∑ n ∈ Finset.Icc 1 k, ArithmeticFunction.vonMangoldt n

lemma psi_nonneg (k : ℕ) : 0 ≤ psi k :=
  Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg

lemma psi_bound : ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, psi k ≤ k * (1 + C / Real.log k ^ 2) := by
  obtain ⟨C, hC, h⟩ := halaszPNTError
  refine ⟨max C 2, lt_max_of_lt_right two_pos, fun k => ?_⟩
  rcases le_or_lt 3 k with hk | hk
  · have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
    have h1 := (abs_le.mp (h k hk')).2
    rw [Nat.floor_natCast] at h1
    have h2 : C * k / Real.log k ^ 2 ≤ max C 2 * k / Real.log k ^ 2 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg k)) (sq_nonneg _)
    have e : (k : ℝ) * (1 + max C 2 / Real.log k ^ 2) =
        k + max C 2 * k / Real.log k ^ 2 := by ring
    rw [e]
    unfold psi
    linarith
  · interval_cases k
    · simp [psi]
    · simp [psi]
    · have h2 : psi 2 = Real.log 2 := by
        unfold psi
        rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_insert (by decide),
          Finset.sum_singleton, ArithmeticFunction.vonMangoldt_apply_one,
          ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two, zero_add]
        norm_num
      have h3 : 0 ≤ max C 2 / Real.log 2 ^ 2 :=
        div_nonneg (le_trans hC.le (le_max_left _ _)) (sq_nonneg _)
      have h4 : Real.log 2 ≤ 1 := by
        have := Real.log_two_lt_d9
        linarith
      rw [h2]
      push_cast
      linarith

lemma div_log_sq_le {C : ℝ} (hC : 0 ≤ C) (k : ℕ) : C / Real.log k ^ 2 ≤ 4 * C := by
  rcases lt_or_le k 2 with hk | hk
  · have h0 : Real.log k = 0 := by
      interval_cases k <;> simp
    rw [h0, zero_pow two_ne_zero, div_zero]
    linarith
  have h1 : (1 / 2 : ℝ) ≤ Real.log k := by
    have h2 : Real.log 2 ≤ Real.log k := Real.log_le_log two_pos (by exact_mod_cast hk)
    have := Real.log_two_gt_d9
    linarith
  have h3 : (1 / 4 : ℝ) ≤ Real.log k ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) h1 2
    norm_num at this ⊢
    exact this
  rw [div_le_iff₀ (by linarith)]
  nlinarith

lemma sum_vonMangoldt_composite (M : ℕ) (hM : 1 ≤ M) :
    ∑ n ∈ (Finset.Icc 1 M).filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n ≤
      Real.sqrt M * Real.log M := by
  set S := (Finset.Icc 1 M).filter (fun n => ¬ n.Prime ∧ IsPrimePow n) with hS
  have h1 : ∑ n ∈ (Finset.Icc 1 M).filter (fun n => ¬ n.Prime),
      ArithmeticFunction.vonMangoldt n = ∑ n ∈ S, ArithmeticFunction.vonMangoldt n := by
    symm
    refine Finset.sum_subset (fun n hn => ?_) (fun n hn hn' => ?_)
    · rw [hS, Finset.mem_filter] at hn
      exact Finset.mem_filter.mpr ⟨hn.1, hn.2.1⟩
    · rw [Finset.mem_filter] at hn
      rw [ArithmeticFunction.vonMangoldt_eq_zero_iff]
      intro h
      exact hn' (Finset.mem_filter.mpr ⟨hn.1, hn.2, h⟩)
  have h2 : ∀ p ∈ S.image Nat.minFac,
      ∑ n ∈ S.filter (fun n => n.minFac = p), ArithmeticFunction.vonMangoldt n ≤
        Real.log M := by
    intro p hp
    obtain ⟨m, hm, hmp⟩ := Finset.mem_image.mp hp
    have hm' := Finset.mem_filter.mp hm
    have hp' : p.Prime := hmp ▸ Nat.minFac_prime hm'.2.2.ne_one
    have hform : ∀ n ∈ S.filter (fun n => n.minFac = p),
        n = p ^ Nat.log p n ∧ 1 ≤ Nat.log p n ∧ Nat.log p n ≤ Nat.log p M ∧
          ArithmeticFunction.vonMangoldt n = Real.log p := by
      intro n hn
      rw [Finset.mem_filter] at hn
      have hn' := Finset.mem_filter.mp hn.1
      have hv : ArithmeticFunction.vonMangoldt n = Real.log p := by
        rw [ArithmeticFunction.vonMangoldt_apply, if_pos hn'.2.2, hn.2]
      obtain ⟨q, k, hq, hk, hqk⟩ := (isPrimePow_nat_iff n).mp hn'.2.2
      have hmin : n.minFac = q := by
        rw [← hqk]
        exact hq.pow_minFac hk.ne'
      have hqp : q = p := by rw [← hmin]; exact hn.2
      have hnk : p ^ k = n := by rw [← hqp]; exact hqk
      have hlog : Nat.log p n = k := by rw [← hnk, Nat.log_pow hp'.one_lt]
      rw [hlog]
      refine ⟨hnk.symm, hk, ?_, hv⟩
      refine Nat.le_log_of_pow_le hp'.one_lt ?_
      rw [hnk]
      exact (Finset.mem_Icc.mp hn'.1).2
    have hcard : (S.filter (fun n => n.minFac = p)).card ≤ Nat.log p M := by
      have h := Finset.card_le_card_of_injOn (s := S.filter (fun n => n.minFac = p))
        (t := Finset.Icc 1 (Nat.log p M)) (fun n => Nat.log p n)
        (fun n hn => Finset.mem_Icc.mpr ⟨(hform n hn).2.1, (hform n hn).2.2.1⟩)
        (fun a ha b hb hab => by
          have hab' : Nat.log p a = Nat.log p b := hab
          rw [(hform a ha).1, (hform b hb).1, hab'])
      simpa using h
    rw [Finset.sum_congr rfl (fun n hn => (hform n hn).2.2.2), Finset.sum_const, nsmul_eq_mul]
    have hlogp : 0 ≤ Real.log p := Real.log_natCast_nonneg p
    refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hlogp) ?_
    rw [← Real.log_pow]
    refine Real.log_le_log (pow_pos (by exact_mod_cast hp'.pos) _) ?_
    exact_mod_cast Nat.pow_log_le_self p (by omega : M ≠ 0)
  have h3 : (S.image Nat.minFac).card ≤ Nat.sqrt M := by
    have hsub : S.image Nat.minFac ⊆ Finset.Icc 1 (Nat.sqrt M) := by
      intro p hp
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hp
      have hm' := Finset.mem_filter.mp hm
      have hm1 := (Finset.mem_Icc.mp hm'.1)
      refine Finset.mem_Icc.mpr ⟨Nat.minFac_pos m, Nat.le_sqrt'.mpr ?_⟩
      exact le_trans (Nat.minFac_sq_le_self (by omega) hm'.2.1) hm1.2
    simpa using Finset.card_le_card hsub
  rw [h1, ← Finset.sum_fiberwise_of_maps_to (fun n hn => Finset.mem_image_of_mem Nat.minFac hn)]
  refine le_trans (Finset.sum_le_sum h2) ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg M)
  exact le_trans (Nat.cast_le.mpr h3) Real.nat_sqrt_le_real_sqrt

lemma norm_cf_le_vonMangoldt {f : ℕ → ℝ} (hf01 : ∀ n : ℕ, 1 ≤ n → 0 ≤ f n ∧ f n ≤ 1) (x : ℝ)
    (n : ℕ) : ‖cf f x n‖ ≤ ArithmeticFunction.vonMangoldt n := by
  rw [cf, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg
    (le_trans (norm_Gt_le_W hf01 x n) (W_le_one x n))

lemma norm_sum_cf_le {f : ℕ → ℝ} (hf01 : ∀ n : ℕ, 1 ≤ n → 0 ≤ f n ∧ f n ≤ 1) (x : ℝ) (M : ℕ)
    (hM : 1 ≤ M) : ‖∑ n ∈ Finset.Icc 1 M, cf f x n‖ ≤
      psi (min M ⌊x⌋₊) + Real.sqrt M * Real.log M := by
  refine le_trans (norm_sum_le _ _) ?_
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 M) Nat.Prime]
  refine add_le_add ?_ (le_trans (Finset.sum_le_sum fun n _ => norm_cf_le_vonMangoldt hf01 x n)
    (sum_vonMangoldt_composite M hM))
  have e : ∑ n ∈ (Finset.Icc 1 M).filter Nat.Prime, ‖cf f x n‖ =
      ∑ n ∈ (Finset.Icc 1 (min M ⌊x⌋₊)).filter Nat.Prime, ‖cf f x n‖ := by
    symm
    refine Finset.sum_subset (fun n hn => ?_) (fun n hn hn' => ?_)
    · simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      exact ⟨⟨hn.1.1, le_trans hn.1.2 (min_le_left _ _)⟩, hn.2⟩
    · simp only [Finset.mem_filter, Finset.mem_Icc] at hn hn'
      have h0 : ¬ (n : ℝ) ≤ x := fun h =>
        hn' ⟨⟨hn.1.1, le_min hn.1.2 (Nat.le_floor h)⟩, hn.2⟩
      rw [cf, Gt_prime f x hn.2, if_neg (fun h => h0 (mem_halaszPrimes.mp h).2), zero_mul,
        norm_zero]
  rw [e]
  refine le_trans (Finset.sum_le_sum fun n _ => norm_cf_le_vonMangoldt hf01 x n) ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg

lemma sum_inv_log_sq (X : ℕ) :
    ∑ M ∈ Finset.Ioc 1 X, ((M : ℝ) * Real.log M ^ 2)⁻¹ ≤ 4 := by
  rcases lt_or_le X 2 with hX | hX
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]
    norm_num
  have hX' : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hsplit : Finset.Ioc 1 X = insert 2 (Finset.Ioc 2 X) := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_insert]
    omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have hl2 := Real.log_two_gt_d9
  have hl20 : 0 < Real.log 2 := by linarith
  have h1 : (((2 : ℕ) : ℝ) * Real.log ((2 : ℕ) : ℝ) ^ 2)⁻¹ ≤ 2 := by
    push_cast
    have h3 : (1 / 2 : ℝ) ≤ 2 * Real.log 2 ^ 2 := by nlinarith
    refine le_trans (inv_anti₀ (by norm_num) h3) (by norm_num)
  have hpos : ∀ t : ℝ, 2 ≤ t → 0 < Real.log t := fun t ht => Real.log_pos (by linarith)
  have hanti : AntitoneOn (fun t : ℝ => (t * Real.log t ^ 2)⁻¹) (Set.Icc ((2 : ℕ) : ℝ) X) := by
    intro s hs t _ hst
    have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs.1
    have hls := hpos s hs2
    refine inv_anti₀ (mul_pos (by linarith) (pow_pos hls 2)) ?_
    exact mul_le_mul hst (pow_le_pow_left₀ hls.le (Real.log_le_log (by linarith) hst) 2)
      (sq_nonneg _) (by linarith)
  have h2 := sum_Ioc_le_integral (fun t : ℝ => (t * Real.log t ^ 2)⁻¹) 2 X hX hanti
  have h3 : ∫ t in ((2 : ℕ) : ℝ)..X, (t * Real.log t ^ 2)⁻¹ =
      -(Real.log X)⁻¹ - -(Real.log ((2 : ℕ) : ℝ))⁻¹ := by
    have hmem : ∀ t ∈ Set.uIcc ((2 : ℕ) : ℝ) X, 2 ≤ t := fun t ht => by
      rw [Set.uIcc_of_le (by exact_mod_cast hX)] at ht
      exact_mod_cast ht.1
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => -(Real.log t)⁻¹) (fun t ht => ?_) ?_
    · have ht2 := hmem t ht
      have ht0 : t ≠ 0 := by
        intro h
        linarith
      have hd := ((Real.hasDerivAt_log ht0).inv (hpos t ht2).ne').neg
      refine hd.congr_deriv ?_
      rw [mul_inv, ← neg_div, neg_neg, div_eq_mul_inv]
    · refine ContinuousOn.intervalIntegrable ?_
      refine ContinuousOn.inv₀ ?_ fun t ht => ?_
      · refine ContinuousOn.mul continuousOn_id (ContinuousOn.pow ?_ 2)
        refine Real.continuousOn_log.mono fun t ht => ?_
        have := hmem t ht
        intro h
        rw [Set.mem_singleton_iff] at h
        linarith
      · have := hmem t ht
        exact (mul_pos (by linarith) (pow_pos (hpos t this) 2)).ne'
  have h4 : 0 ≤ (Real.log X)⁻¹ := inv_nonneg.mpr (hpos X hX').le
  have h5 : (Real.log ((2 : ℕ) : ℝ))⁻¹ ≤ 2 := by
    push_cast
    refine le_trans (inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) (by linarith)) (by norm_num)
  linarith

lemma Q_bound : ∃ CQ : ℝ, 0 < CQ ∧ ∀ f : ℕ → ℝ,
    (∀ n : ℕ, 1 ≤ n → 0 ≤ f n ∧ f n ≤ 1) → ∀ x α : ℝ, 3 ≤ x → 0 < α →
      (∀ N : ℕ, ∑ M ∈ Finset.Ico 1 N, ‖∑ n ∈ Finset.Icc 1 M, cf f x n‖ ^ 2 *
          (M : ℝ) ^ (-(2 * (1 + α) + 1)) ≤ (1 - x ^ (-(2 * α))) / (2 * α) + CQ) ∧
      Tendsto (fun N : ℕ => ‖∑ n ∈ Finset.Icc 1 N, cf f x n‖ ^ 2 *
          (N : ℝ) ^ (-(2 * (1 + α)))) atTop (𝓝 0) := by
  obtain ⟨Cp, hCp, hpsi⟩ := psi_bound
  set C5 : ℝ := 2 * Cp + 4 * Cp ^ 2 with hC5
  have hC50 : 0 ≤ C5 := by positivity
  have hS1 := S1_nonneg
  have hS2 := S2_nonneg
  refine ⟨3 / 2 + 5 * C5 + 2 * (1 + 4 * Cp) * S1 + S2, by positivity,
    fun f hf01 x α hx hα => ?_⟩
  set X := ⌊x⌋₊ with hXd
  have hX3 : 3 ≤ X := Nat.le_floor (by exact_mod_cast hx)
  have hXx : (X : ℝ) ≤ x := Nat.floor_le (by linarith)
  -- the size of `ψ(min M X) / M`
  have ha1 : ∀ M : ℕ, 1 ≤ M → psi (min M X) / M ≤ 1 + 4 * Cp := by
    intro M hM
    have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
    rw [div_le_iff₀ hM0]
    refine le_trans (hpsi _) ?_
    rw [mul_comm (1 + 4 * Cp)]
    refine mul_le_mul (by exact_mod_cast min_le_left M X)
      (add_le_add le_rfl (div_log_sq_le hCp.le _)) ?_ hM0.le
    exact add_nonneg zero_le_one (div_nonneg hCp.le (sq_nonneg _))
  have ha0 : ∀ M : ℕ, 0 ≤ psi (min M X) / M := fun M =>
    div_nonneg (psi_nonneg _) (Nat.cast_nonneg M)
  have hsq : ∀ k : ℕ, (psi k / k) ^ 2 ≤ 1 + C5 / Real.log k ^ 2 := by
    intro k
    have h0 : 0 ≤ psi k / k := div_nonneg (psi_nonneg _) (Nat.cast_nonneg k)
    set e := Cp / Real.log k ^ 2 with he
    have he0 : 0 ≤ e := div_nonneg hCp.le (sq_nonneg _)
    have h1 : psi k / k ≤ 1 + e := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [Nat.cast_zero, div_zero]
        linarith
      rw [div_le_iff₀ (by exact_mod_cast hk), mul_comm]
      exact hpsi k
    have h2 : e ^ 2 ≤ 4 * Cp ^ 2 / Real.log k ^ 2 := by
      have h3 := mul_le_mul_of_nonneg_right (div_log_sq_le hCp.le k) he0
      rw [← he, ← sq] at h3
      refine le_trans h3 (le_of_eq ?_)
      rw [he]
      ring
    have h4 : C5 / Real.log k ^ 2 = 2 * e + 4 * Cp ^ 2 / Real.log k ^ 2 := by
      rw [hC5, he]
      ring
    refine le_trans (pow_le_pow_left₀ h0 h1 2) ?_
    rw [h4]
    nlinarith
  have hPhi : ∀ M : ℕ, 1 ≤ M → ‖∑ n ∈ Finset.Icc 1 M, cf f x n‖ ≤
      (M : ℝ) * (psi (min M X) / M + Real.log M / Real.sqrt M) := by
    intro M hM
    have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
    refine le_trans (norm_sum_cf_le hf01 x M hM) (le_of_eq ?_)
    have hs0 : Real.sqrt M ≠ 0 := (Real.sqrt_pos.mpr hM0).ne'
    have hss := Real.mul_self_sqrt hM0.le
    have h1 : (M : ℝ) * (Real.log M / Real.sqrt M) = Real.sqrt M * Real.log M := by
      rw [mul_div_assoc', div_eq_iff hs0]
      linear_combination -(Real.log M) * hss
    rw [mul_add, h1, mul_div_cancel₀ _ hM0.ne', hXd]
  refine ⟨fun N => ?_, ?_⟩
  · have hterm : ∀ M ∈ Finset.Ico 1 N, ‖∑ n ∈ Finset.Icc 1 M, cf f x n‖ ^ 2 *
          (M : ℝ) ^ (-(2 * (1 + α) + 1)) ≤
        (psi (min M X) / M) ^ 2 * (M : ℝ) ^ (-(1 + 2 * α)) +
          (2 * (1 + 4 * Cp)) * (Real.log M * (M : ℝ) ^ (-(3 / 2) : ℝ)) +
          Real.log M ^ 2 * (M : ℝ) ^ (-2 : ℝ) := by
      intro M hM
      have hM1 : 1 ≤ M := (Finset.mem_Ico.mp hM).1
      have hM0 : (0 : ℝ) < M := by exact_mod_cast hM1
      have hM1' : (1 : ℝ) ≤ M := by exact_mod_cast hM1
      set a := psi (min M X) / M with had
      set b := Real.log M / Real.sqrt M with hbd
      have hb0 : 0 ≤ b := div_nonneg (Real.log_natCast_nonneg M) (Real.sqrt_nonneg _)
      have h1 : ‖∑ n ∈ Finset.Icc 1 M, cf f x n‖ ^ 2 * (M : ℝ) ^ (-(2 * (1 + α) + 1)) ≤
          (a + b) ^ 2 * (M : ℝ) ^ (-(1 + 2 * α)) := by
        have h2 := pow_le_pow_left₀ (norm_nonneg _) (hPhi M hM1) 2
        refine le_trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hM0.le _))
          (le_of_eq ?_)
        have h3 : (M : ℝ) ^ 2 * (M : ℝ) ^ (-(2 * (1 + α) + 1)) = (M : ℝ) ^ (-(1 + 2 * α)) := by
          rw [← Real.rpow_natCast (M : ℝ) 2, ← Real.rpow_add hM0]
          congr 1
          push_cast
          ring
        rw [mul_pow, mul_right_comm, h3, mul_comm]
      have h4 : (M : ℝ) ^ (-(1 + 2 * α)) ≤ (M : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hM1' (by linarith)
      have hsqrt : Real.sqrt M = (M : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
      have h5 : b * (M : ℝ) ^ (-1 : ℝ) = Real.log M * (M : ℝ) ^ (-(3 / 2) : ℝ) := by
        rw [hbd, hsqrt, div_eq_mul_inv, ← Real.rpow_neg hM0.le, mul_assoc,
          ← Real.rpow_add hM0]
        norm_num
      have h6 : b ^ 2 * (M : ℝ) ^ (-1 : ℝ) = Real.log M ^ 2 * (M : ℝ) ^ (-2 : ℝ) := by
        rw [hbd, div_pow, Real.sq_sqrt hM0.le, div_eq_mul_inv, ← Real.rpow_neg_one, mul_assoc,
          ← Real.rpow_add hM0]
        norm_num
      have h7 : (2 * a * b) * (M : ℝ) ^ (-(1 + 2 * α)) ≤
          (2 * (1 + 4 * Cp)) * (Real.log M * (M : ℝ) ^ (-(3 / 2) : ℝ)) := by
        rw [← h5, ← mul_assoc]
        refine mul_le_mul ?_ h4 (Real.rpow_nonneg hM0.le _) (mul_nonneg (by positivity) hb0)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (ha1 M hM1) (by norm_num)) hb0
      have h8 : b ^ 2 * (M : ℝ) ^ (-(1 + 2 * α)) ≤ Real.log M ^ 2 * (M : ℝ) ^ (-2 : ℝ) := by
        rw [← h6]
        exact mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
      have h9 : (a + b) ^ 2 * (M : ℝ) ^ (-(1 + 2 * α)) =
          a ^ 2 * (M : ℝ) ^ (-(1 + 2 * α)) + (2 * a * b) * (M : ℝ) ^ (-(1 + 2 * α)) +
            b ^ 2 * (M : ℝ) ^ (-(1 + 2 * α)) := by ring
      linarith
    refine le_trans (Finset.sum_le_sum hterm) ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hB1 : ∑ M ∈ Finset.Ico 1 N, Real.log M * (M : ℝ) ^ (-(3 / 2) : ℝ) ≤ S1 :=
      sum_le_tsum _ (fun n _ => mul_nonneg (Real.log_natCast_nonneg n)
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)) summable_S1
    have hB2 : ∑ M ∈ Finset.Ico 1 N, Real.log M ^ 2 * (M : ℝ) ^ (-2 : ℝ) ≤ S2 :=
      sum_le_tsum _ (fun n _ => mul_nonneg (sq_nonneg _)
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)) summable_S2
    set g : ℕ → ℝ := fun M => (psi (min M X) / M) ^ 2 * (M : ℝ) ^ (-(1 + 2 * α)) with hg
    have hg0 : ∀ M, 0 ≤ g M := fun M =>
      mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg M) _)
    set Y := max N X with hY
    have hXY : X ≤ Y := le_max_right _ _
    have hA : ∑ M ∈ Finset.Ico 1 N, g M ≤
        ∑ M ∈ Finset.Icc 1 X, g M + ∑ M ∈ Finset.Ioc X Y, g M := by
      rw [← Finset.sum_union]
      · refine Finset.sum_le_sum_of_subset_of_nonneg (fun M hM => ?_) (fun i _ _ => hg0 i)
        rw [Finset.mem_Ico] at hM
        rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
        have := le_max_left N X
        omega
      · rw [Finset.disjoint_left]
        intro M h1 h2
        rw [Finset.mem_Icc] at h1
        rw [Finset.mem_Ioc] at h2
        omega
    set P : ℝ := (1 - x ^ (-(2 * α))) / (2 * α) with hP
    have hlow : ∑ M ∈ Finset.Icc 1 X, g M ≤ 1 + P + 4 * C5 := by
      have h1 : ∀ M ∈ Finset.Icc 1 X, g M ≤
          (M : ℝ) ^ (-(1 + 2 * α)) + C5 * ((M : ℝ) * Real.log M ^ 2)⁻¹ := by
        intro M hM
        have hM' := Finset.mem_Icc.mp hM
        have hM0 : (0 : ℝ) < M := by exact_mod_cast hM'.1
        have hM1' : (1 : ℝ) ≤ M := by exact_mod_cast hM'.1
        simp only [hg]
        rw [min_eq_left hM'.2]
        refine le_trans (mul_le_mul_of_nonneg_right (hsq M) (Real.rpow_nonneg hM0.le _)) ?_
        rw [add_mul, one_mul]
        refine add_le_add le_rfl ?_
        have h4 : (M : ℝ) ^ (-(1 + 2 * α)) ≤ (M : ℝ)⁻¹ := by
          rw [← Real.rpow_neg_one]
          exact Real.rpow_le_rpow_of_exponent_le hM1' (by linarith)
        refine le_trans (mul_le_mul_of_nonneg_left h4 (div_nonneg hC50 (sq_nonneg _)))
          (le_of_eq ?_)
        rw [mul_inv]
        ring
      refine le_trans (Finset.sum_le_sum h1) ?_
      have hsplit : Finset.Icc 1 X = insert 1 (Finset.Ioc 1 X) := by
        ext n
        simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]
        omega
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have h2 : ∑ M ∈ Finset.Icc 1 X, (M : ℝ) ^ (-(1 + 2 * α)) ≤ 1 + P := by
        rw [hsplit, Finset.sum_insert (by simp), Nat.cast_one, Real.one_rpow]
        refine add_le_add le_rfl ?_
        have h3 := sum_rpow_Ioc (2 * α) (by linarith) 1 X le_rfl (by omega)
        rw [Nat.cast_one, Real.one_rpow] at h3
        refine le_trans h3 ?_
        rw [hP]
        refine div_le_div_of_nonneg_right ?_ (by linarith)
        have h4 : x ^ (-(2 * α)) ≤ (X : ℝ) ^ (-(2 * α)) :=
          Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (by omega : 0 < X)) hXx (by linarith)
        linarith
      have h5 : ∑ M ∈ Finset.Icc 1 X, ((M : ℝ) * Real.log M ^ 2)⁻¹ ≤ 4 := by
        rw [hsplit, Finset.sum_insert (by simp), Nat.cast_one, Real.log_one,
          zero_pow two_ne_zero, mul_zero, inv_zero, zero_add]
        exact sum_inv_log_sq X
      have h6 := mul_le_mul_of_nonneg_left h5 hC50
      linarith
    have hhigh : ∑ M ∈ Finset.Ioc X Y, g M ≤ (1 + C5) / 2 := by
      have hX0 : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
      have hlX : 1 ≤ Real.log X := one_le_log_of_three_le (by exact_mod_cast hX3)
      have hCX : (psi X / X) ^ 2 ≤ 1 + C5 := by
        refine le_trans (hsq X) (add_le_add le_rfl ?_)
        have h1 : (1 : ℝ) ≤ Real.log X ^ 2 := one_le_pow₀ hlX
        rw [div_le_iff₀ (by linarith)]
        exact le_mul_of_one_le_right hC50 h1
      have h1 : ∀ M ∈ Finset.Ioc X Y, g M =
          (psi X / X) ^ 2 * (X : ℝ) ^ 2 * (M : ℝ) ^ (-(1 + (2 + 2 * α))) := by
        intro M hM
        have hM' := Finset.mem_Ioc.mp hM
        have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
        simp only [hg]
        rw [min_eq_right hM'.1.le]
        have h2 : (M : ℝ) ^ (-(1 + (2 + 2 * α))) =
            (M : ℝ) ^ (-(1 + 2 * α)) * ((M : ℝ) ^ 2)⁻¹ := by
          rw [← Real.rpow_natCast (M : ℝ) 2, ← Real.rpow_neg hM0.le, ← Real.rpow_add hM0]
          congr 1
          push_cast
          ring
        rw [h2]
        have hM2 : (M : ℝ) ≠ 0 := hM0.ne'
        have hX2 : (X : ℝ) ≠ 0 := hX0.ne'
        field_simp
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
      have h2 := sum_rpow_Ioc (2 + 2 * α) (by linarith) X Y (by omega) hXY
      have h3 : ((X : ℝ) ^ (-(2 + 2 * α)) - (Y : ℝ) ^ (-(2 + 2 * α))) / (2 + 2 * α) ≤
          (X : ℝ) ^ (-(2 + 2 * α)) / 2 := by
        refine le_trans (div_le_div_of_nonneg_right
          (sub_le_self _ (Real.rpow_nonneg (Nat.cast_nonneg Y) _)) (by linarith)) ?_
        exact div_le_div_of_nonneg_left (Real.rpow_nonneg hX0.le _) two_pos (by linarith)
      refine le_trans (mul_le_mul_of_nonneg_left (le_trans h2 h3)
        (mul_nonneg (sq_nonneg _) (sq_nonneg _))) ?_
      have h4 : (X : ℝ) ^ 2 * (X : ℝ) ^ (-(2 + 2 * α)) ≤ 1 := by
        rw [← Real.rpow_natCast (X : ℝ) 2, ← Real.rpow_add hX0]
        refine Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ X)) ?_
        push_cast
        linarith
      have h5 := mul_le_mul hCX h4
        (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hX0.le _)) (by linarith)
      have e : (psi X / X) ^ 2 * (X : ℝ) ^ 2 * ((X : ℝ) ^ (-(2 + 2 * α)) / 2) =
          (psi X / X) ^ 2 * ((X : ℝ) ^ 2 * (X : ℝ) ^ (-(2 + 2 * α))) / 2 := by ring
      rw [e]
      linarith
    have h7 := mul_le_mul_of_nonneg_left hB1 (show 0 ≤ 2 * (1 + 4 * Cp) by positivity)
    linarith
  · have hbound : ∀ N : ℕ, 1 ≤ N → ‖∑ n ∈ Finset.Icc 1 N, cf f x n‖ ^ 2 *
        (N : ℝ) ^ (-(2 * (1 + α))) ≤ (3 + 4 * Cp) ^ 2 * (N : ℝ) ^ (-(2 * α)) := by
      intro N hN
      have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
      have hs0 : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN0
      have hb : Real.log N / Real.sqrt N ≤ 2 := by
        rw [div_le_iff₀ hs0]
        have h1 := Real.log_le_self hs0.le
        rw [Real.log_sqrt hN0.le] at h1
        linarith
      have h1 : ‖∑ n ∈ Finset.Icc 1 N, cf f x n‖ ≤ (N : ℝ) * (3 + 4 * Cp) := by
        refine le_trans (hPhi N hN) (mul_le_mul_of_nonneg_left ?_ hN0.le)
        linarith [ha1 N hN]
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      refine le_trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hN0.le _))
        (le_of_eq ?_)
      have h3 : (N : ℝ) ^ 2 * (N : ℝ) ^ (-(2 * (1 + α))) = (N : ℝ) ^ (-(2 * α)) := by
        rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_add hN0]
        congr 1
        push_cast
        ring
      rw [mul_pow, mul_right_comm, h3, mul_comm]
    have hlim : Tendsto (fun N : ℕ => (3 + 4 * Cp) ^ 2 * (N : ℝ) ^ (-(2 * α))) atTop
        (𝓝 ((3 + 4 * Cp) ^ 2 * 0)) :=
      ((tendsto_rpow_neg_atTop (by linarith : 0 < 2 * α)).comp
        tendsto_natCast_atTop_atTop).const_mul _
    rw [mul_zero] at hlim
    refine squeeze_zero' (Eventually.of_forall fun N =>
      mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg N) _)) ?_ hlim
    exact (eventually_ge_atTop 1).mono fun N hN => hbound N hN

end DerivativeMeanSquare

/-! ### Lemma 3.2 -/

/-- Granville–Soundararajan, Lemma 3.2: the mean square of `F'(s)/s` on the line
`Re s = 1 + α` for the Euler product `F` of a multiplicative `0 ≤ f ≤ 1` over the primes
`p ≤ x`. -/
def HalaszDerivativeMeanSquareStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ f : ℕ → ℝ, IsMultiplicativeReal f → (∀ n : ℕ, 1 ≤ n → 0 ≤ f n ∧ f n ≤ 1) →
    ∀ x T α : ℝ, 3 ≤ x → 1 ≤ T → 0 < α → α ≤ 1 →
      let F : ℂ → ℂ := halaszEulerProduct (fun n => (f n : ℂ)) x
      let s : ℝ → ℂ := fun y => ((1 + α : ℝ) : ℂ) + (y : ℂ) * Complex.I
      let m : ℝ := min (Real.log x) (1 / α)
      MeasureTheory.Integrable (fun y : ℝ => ‖deriv F (s y) / s y‖ ^ 2) ∧
      (1 / (2 * Real.pi)) * ∫ y : ℝ, ‖deriv F (s y) / s y‖ ^ 2 ≤
        ‖F ((1 + α : ℝ) : ℂ)‖ ^ 2 * ((1 - x ^ (-(2 * α))) / (2 * α))
          + C * (1 / T + m ^ 3 / T ^ 2 + m ^ 2)

open DerivativeMeanSquare in
set_option maxHeartbeats 1600000 in
theorem halaszDerivativeMeanSquare : HalaszDerivativeMeanSquareStatement := by
  obtain ⟨CW, hCW, hW⟩ := W_bound
  obtain ⟨CL, hCL, hWL⟩ := W_log_bound
  obtain ⟨CH, hCH, hHa⟩ := Ha_sum_le
  obtain ⟨CQ, hCQ, hQ⟩ := Q_bound
  have hK := K0_pos
  have hS2 := S2_nonneg
  set Cv : ℝ := 16 * K0 * CW with hCv
  have hCv0 : 0 ≤ Cv := by positivity
  set C : ℝ := CW ^ 2 * CQ + CW * (4 * CH) + CW * (4 * CH) * CQ + CW * (4 * CH) * Cv +
    (4 * CH) ^ 2 * Cv + 4 * K0 * (S2 + CL) + 1 with hC
  have hC0 : 0 < C := by
    rw [hC]
    refine add_pos_of_nonneg_of_pos ?_ one_pos
    positivity
  refine ⟨C, hC0, fun f hf hf01 x T α hx hT hα hα1 => ?_⟩
  intro F s m
  have hT0 : 0 < T := by linarith
  have hL1 : 1 ≤ Real.log x := one_le_log_of_three_le hx
  have hm1 : 1 ≤ m := le_min hL1 (by rw [le_div_iff₀ hα]; linarith)
  have hm0 : 0 ≤ m := by linarith
  obtain ⟨σ, hσd⟩ : ∃ σ : ℝ, σ = 1 + α := ⟨_, rfl⟩
  have hσ1 : 1 < σ := by linarith
  have hσ0 : 0 < σ := by linarith
  have hsσ : ∀ y, s y = (σ : ℂ) + (y : ℂ) * Complex.I := fun y => by rw [hσd]
  have hsre : ∀ y, (s y).re = σ := fun y => by rw [hsσ]; simp
  have hf1 : ∀ n : ℕ, 1 ≤ n → ‖((f n : ℝ) : ℂ)‖ ≤ 1 := fun n hn => by
    rw [Complex.norm_real, Real.norm_of_nonneg (hf01 n hn).1]
    exact (hf01 n hn).2
  have hFt1 : ∀ n, ‖Ft f x n‖ ≤ 1 := fun n => le_trans (norm_Ft_le_W hf01 x n) (W_le_one x n)
  have hGt1 : ∀ n, ‖Gt f x n‖ ≤ 1 := fun n => le_trans (norm_Gt_le_W hf01 x n) (W_le_one x n)
  have hrpow : ∀ (n : ℕ) (e : ℝ), 0 ≤ (n : ℝ) ^ e := fun n e =>
    Real.rpow_nonneg (Nat.cast_nonneg n) e
  -- the series for `F`
  have hF : ∀ z : ℂ, 0 < z.re → F z = LSeries (Ft f x) z := fun z hz => by
    show halaszEulerProduct (fun n => (f n : ℂ)) x z = _
    rw [halaszEulerProduct_eq_dirichletSeries hf1 x hz, LSeries_eq_genDS _ (Ft_zero f x)]
    rfl
  have hFts : ∀ z : ℂ, 0 < z.re → LSeriesSummable (Ft f x) z :=
    fun z hz => summable_of_W _ x (norm_Ft_le_W hf01 x) z hz
  -- `M = F(1+α)`
  obtain ⟨M, hMd⟩ : ∃ M : ℝ, M = ∑' n : ℕ, ‖Ft f x n‖ * (n : ℝ) ^ (-σ) := ⟨_, rfl⟩
  have hbF : Summable (fun n : ℕ => ‖Ft f x n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (summable_W x σ hσ0)
    rw [norm_coeff]
    exact mul_le_mul_of_nonneg_right (norm_Ft_le_W hf01 x n) (hrpow n _)
  have hM0 : 0 ≤ M := hMd ▸ tsum_nonneg fun n => mul_nonneg (norm_nonneg _) (hrpow n _)
  have hMle : M ≤ CW * m := by
    have h1 := hW x hx α hα (by linarith)
    refine le_trans ?_ h1
    rw [hMd, hσd]
    refine tsum_le_tsum (fun n => mul_le_mul_of_nonneg_right (norm_Ft_le_W hf01 x n) (hrpow n _))
      ?_ (summable_W x _ (by linarith))
    rw [← hσd]
    exact hbF.congr fun n => norm_coeff _ _ _
  have hFat : F ((1 + α : ℝ) : ℂ) = (M : ℂ) := by
    rw [← hσd, hF _ (by rwa [Complex.ofReal_re]), LSeries_eq_genDS _ (Ft_zero f x), hMd,
      Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [Ft_zero]
    · rw [npow_real σ hn, Complex.ofReal_mul, ← Ft_ofReal_norm hf01]
  have hFnorm : ‖F ((1 + α : ℝ) : ℂ)‖ = M := by
    rw [hFat, Complex.norm_real, Real.norm_of_nonneg hM0]
  have hFle : ∀ y, ‖F (s y)‖ ≤ M := fun y => by
    rw [hF _ (by rw [hsre]; exact hσ0), LSeries_eq_genDS _ (Ft_zero f x), hsσ,
      genDS_line _ (Ft_zero f x)]
    refine le_trans (norm_tsum_osc_le _ hbF y) (le_of_eq ?_)
    rw [hMd]
    exact tsum_congr fun n => norm_coeff _ _ _
  -- the series for `G`, `L(c)` and `F'`
  have hc0 : cf f x 0 = 0 := by rw [cf, Gt_zero, zero_mul]
  have hbG : Summable (fun n : ℕ => ‖Gt f x n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (summable_W x σ hσ0)
    rw [norm_coeff]
    exact mul_le_mul_of_nonneg_right (norm_Gt_le_W hf01 x n) (hrpow n _)
  have hbc : Summable (fun n : ℕ => ‖cf f x n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      (summable_log_rpow σ hσ1)
    rw [norm_coeff]
    exact mul_le_mul_of_nonneg_right (norm_cf_le hf01 x n) (hrpow n _)
  obtain ⟨bD, hbDd⟩ : ∃ bD : ℕ → ℂ, bD = fun n =>
      LSeries.logMul (Ft f x) n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ) := ⟨_, rfl⟩
  have hlogF : ∀ n : ℕ, ‖LSeries.logMul (Ft f x) n‖ = Real.log n * ‖Ft f x n‖ := fun n => by
    rw [LSeries.logMul, norm_mul, ← Complex.natCast_log, Complex.norm_real,
      Real.norm_of_nonneg (Real.log_natCast_nonneg n)]
  have hbDn : ∀ n : ℕ, ‖bD n‖ = Real.log n * ‖Ft f x n‖ * (n : ℝ) ^ (-σ) := fun n => by
    rw [hbDd]
    show ‖LSeries.logMul (Ft f x) n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ)‖ = _
    rw [norm_coeff, hlogF]
  have hbD : Summable (fun n => ‖bD n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      (summable_log_rpow σ hσ1)
    rw [hbDn]
    refine mul_le_mul_of_nonneg_right ?_ (hrpow n _)
    exact mul_le_of_le_one_right (Real.log_natCast_nonneg n) (hFt1 n)
  have hbD0 : bD 0 = 0 := by
    rw [← norm_eq_zero, hbDn, Nat.cast_zero, Real.log_zero, zero_mul, zero_mul]
  obtain ⟨G, hGd⟩ : ∃ G : ℝ → ℂ, G = fun y =>
      ∑' n, (Gt f x n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ)) * osc y n := ⟨_, rfl⟩
  obtain ⟨Lc, hLd⟩ : ∃ Lc : ℝ → ℂ, Lc = fun y =>
      ∑' n, (cf f x n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ)) * osc y n := ⟨_, rfl⟩
  obtain ⟨D, hDd⟩ : ∃ D : ℝ → ℂ, D = fun y => ∑' n, bD n * osc y n := ⟨_, rfl⟩
  have hGc : Continuous G := hGd ▸ continuous_tsum_osc _ hbG
  have hLcc : Continuous Lc := hLd ▸ continuous_tsum_osc _ hbc
  have hDc : Continuous D := hDd ▸ continuous_tsum_osc _ hbD
  have hGL : ∀ y, LSeries (Gt f x) (s y) = G y := fun y => by
    rw [hGd, LSeries_eq_genDS _ (Gt_zero f x), hsσ, genDS_line _ (Gt_zero f x)]
  have hLL : ∀ y, LSeries (cf f x) (s y) = Lc y := fun y => by
    rw [hLd, LSeries_eq_genDS _ hc0, hsσ, genDS_line _ hc0]
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hderivD : ∀ y, ‖deriv F (s y)‖ = ‖D y‖ := by
    intro y
    have hmem : s y ∈ {z : ℂ | 0 < z.re} := by
      show 0 < (s y).re
      rw [hsre]
      exact hσ0
    have heq : F =ᶠ[𝓝 (s y)] LSeries (Ft f x) :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hmem) fun z hz => hF z hz
    have habs : LSeries.abscissaOfAbsConv (Ft f x) < (s y).re :=
      abscissa_le_of _ 0 (fun u hu => hFts u (by rw [Complex.ofReal_re]; exact hu))
        (by rw [hsre]; exact hσ0)
    have h0 : LSeries.logMul (Ft f x) 0 = 0 := by
      rw [LSeries.logMul, Ft_zero, mul_zero]
    rw [heq.deriv_eq, (LSeries_hasDerivAt habs).deriv, norm_neg, LSeries_eq_genDS _ h0, hsσ,
      genDS_line _ h0, hDd, hbDd]
  have hHbound : ∀ y, ‖LSeries (LSeries.logMul (⇑(Ha f x))) (s y)‖ ≤ 4 * CH := by
    intro y
    refine le_trans (tsum_of_norm_bounded ((hHa f hf hf01 x).1.mul_left 4).hasSum fun n => ?_) ?_
    · rcases eq_or_ne n 0 with rfl | hn
      · rw [LSeries.term_zero, norm_zero]
        exact mul_nonneg (by norm_num) (mul_nonneg (norm_nonneg _) (hrpow 0 _))
      have hn0 : 0 < n := Nat.pos_of_ne_zero hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
      rw [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_natCast_cpow_of_pos hn0, hsre,
        div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg n), LSeries.logMul, norm_mul,
        ← Complex.natCast_log, Complex.norm_real,
        Real.norm_of_nonneg (Real.log_natCast_nonneg n)]
      have h1 := log_le_rpow_quarter n
      have h2 : (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (-σ) ≤ (n : ℝ) ^ (-(3 / 4) : ℝ) := by
        rw [← Real.rpow_add (by linarith)]
        exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      refine le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) (hrpow n _)) ?_
      have e : 4 * (n : ℝ) ^ (1 / 4 : ℝ) * ‖Ha f x n‖ * (n : ℝ) ^ (-σ) =
          4 * (‖Ha f x n‖ * ((n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (-σ))) := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
        (by norm_num)
    · rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (hHa f hf hf01 x).2 (by norm_num)
  have hbound : ∀ y, ‖deriv F (s y)‖ ≤ 4 * CH * ‖G y‖ + M * ‖Lc y‖ := by
    intro y
    have h := deriv_formula hf01 x (hHa f hf hf01 x).1 (s := s y) (by rw [hsre]; exact hσ1)
    have e : deriv F (s y) = -(LSeries (LSeries.logMul (⇑(Ha f x))) (s y)) * G y -
        F (s y) * Lc y := by
      rw [← hGL, ← hLL, hF _ (by rw [hsre]; exact hσ0)]
      exact h
    rw [e]
    refine le_trans (norm_sub_le _ _) ?_
    rw [norm_mul, norm_mul, norm_neg]
    exact add_le_add (mul_le_mul_of_nonneg_right (hHbound y) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (hFle y) (norm_nonneg _))
  -- the three mean squares
  have hnorm : ∀ y, ‖s y‖ ^ 2 = σ ^ 2 + y ^ 2 := fun y => by
    rw [hsσ, Complex.norm_eq_abs, Complex.sq_abs, Complex.normSq_add_mul_I]
  have hden : ∀ y : ℝ, 0 < σ ^ 2 + y ^ 2 := fun y =>
    add_pos_of_pos_of_nonneg (pow_pos hσ0 2) (sq_nonneg y)
  set h : ℝ → ℝ := fun y => ‖deriv F (s y) / s y‖ ^ 2 with hhd
  have hh : ∀ y, h y = ‖deriv F (s y)‖ ^ 2 * (σ ^ 2 + y ^ 2)⁻¹ := fun y => by
    simp only [hhd]
    rw [norm_div, div_pow, hnorm, div_eq_mul_inv]
  have hh0 : ∀ y, 0 ≤ h y := fun y => sq_nonneg _
  set v : ℝ → ℝ := fun y => ‖G y‖ ^ 2 * (σ ^ 2 + y ^ 2)⁻¹ with hvd
  set u : ℝ → ℝ := fun y => ‖Lc y‖ ^ 2 * (σ ^ 2 + y ^ 2)⁻¹ with hud
  have hcauchy := integrable_cauchy σ hσ0
  have hdom : ∀ (E : ℝ → ℂ) (B : ℝ), Continuous E → (∀ y, ‖E y‖ ≤ B) →
      Integrable (fun y => ‖E y‖ ^ 2 * (σ ^ 2 + y ^ 2)⁻¹) := by
    intro E B hE hB
    refine (hcauchy.const_mul (B ^ 2)).mono'
      ((hE.norm.pow 2).aestronglyMeasurable.mul hcauchy.aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (hden y).le))]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hB y) 2)
      (inv_nonneg.mpr (hden y).le)
  have hGmax : ∀ y, ‖G y‖ ≤ ∑' n : ℕ, ‖Gt f x n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ)‖ := fun y => by
    rw [hGd]
    exact norm_tsum_osc_le _ hbG y
  have hLmax : ∀ y, ‖Lc y‖ ≤ ∑' n : ℕ, ‖cf f x n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ)‖ := fun y => by
    rw [hLd]
    exact norm_tsum_osc_le _ hbc y
  have hvint : Integrable v := hdom G _ hGc hGmax
  have huint : Integrable u := hdom Lc _ hLcc hLmax
  have hdcont : Continuous (fun y => deriv F (s y)) := by
    have hFd : DifferentiableOn ℂ F {z : ℂ | 0 < z.re} :=
      halaszEulerProduct_differentiableOn hf1 x
    refine (hFd.analyticOnNhd hopen).deriv.continuousOn.comp_continuous ?_ (fun y => ?_)
    · show Continuous (fun y : ℝ => ((1 + α : ℝ) : ℂ) + (y : ℂ) * Complex.I)
      fun_prop
    · show 0 < (s y).re
      rw [hsre]
      exact hσ0
  have hhint : Integrable h := by
    have h1 := hdom (fun y => deriv F (s y))
      (4 * CH * (∑' n : ℕ, ‖Gt f x n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ)‖) +
        M * (∑' n : ℕ, ‖cf f x n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ)‖)) hdcont
      (fun y => le_trans (hbound y) (add_le_add
        (mul_le_mul_of_nonneg_left (hGmax y) (by positivity))
        (mul_le_mul_of_nonneg_left (hLmax y) hM0)))
    exact h1.congr (Eventually.of_forall fun y => (hh y).symm)
  refine ⟨hhint, ?_⟩
  set P : ℝ := (1 - x ^ (-(2 * α))) / (2 * α) with hPd
  -- `∫ u`
  have huQ : ∫ y, u y ≤ 2 * π * (P + CQ) := by
    have hq := hQ f hf01 x α hx hα
    have h1 := plancherel_le (cf f x) hc0 σ (P + CQ) hσ1.le hbc
      (fun N => by rw [hσd]; exact hq.1 N) (by rw [hσd]; exact hq.2)
    simp only [hud, hLd]
    exact h1
  have hu0 : 0 ≤ ∫ y, u y := integral_nonneg fun y =>
    mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (hden y).le)
  -- `∫ v`
  have hvle : ∫ y, v y ≤ Cv * m := by
    obtain ⟨b, hbd⟩ : ∃ b : ℕ → ℂ, b = fun n => Gt f x n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ) :=
      ⟨_, rfl⟩
    have hb0 : b 0 = 0 := by rw [hbd]; simp [Gt_zero]
    have hbs : Summable (fun n => ‖b n‖) := by rw [hbd]; exact hbG
    have hZ := hW x hx (2 * α) (by linarith) (by linarith)
    have hZs := summable_W x (1 + 2 * α) (by linarith)
    have hb2 : ∀ n : ℕ, ‖b n‖ ^ 2 ≤ W x n * (n : ℝ) ^ (-(2 * σ)) := by
      intro n
      rw [hbd]
      show ‖Gt f x n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ)‖ ^ 2 ≤ _
      rw [norm_coeff, mul_pow]
      have h1 : ((n : ℝ) ^ (-σ)) ^ 2 = (n : ℝ) ^ (-(2 * σ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
        congr 1
        push_cast
        ring
      rw [h1]
      refine mul_le_mul_of_nonneg_right ?_ (hrpow n _)
      have h2 : ‖Gt f x n‖ ^ 2 ≤ ‖Gt f x n‖ := by
        rw [sq]
        exact mul_le_of_le_one_left (norm_nonneg _) (hGt1 n)
      exact le_trans h2 (norm_Gt_le_W hf01 x n)
    have hb3 : ∀ n : ℕ, ‖b n‖ ^ 2 ≤ W x n * (n : ℝ) ^ (-(1 + 2 * α)) := by
      intro n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [hb0, norm_zero, W_zero, zero_mul, zero_pow two_ne_zero]
      refine le_trans (hb2 n) (mul_le_mul_of_nonneg_left ?_ (W_nonneg x n))
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
    have hb4 : ∀ n : ℕ, ‖b n‖ ^ 2 * n ≤ W x n * (n : ℝ) ^ (-(1 + 2 * α)) := by
      intro n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [hb0, norm_zero, W_zero, zero_mul, zero_pow two_ne_zero, zero_mul]
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      refine le_trans (mul_le_mul_of_nonneg_right (hb2 n) (Nat.cast_nonneg n)) (le_of_eq ?_)
      have h1 : (n : ℝ) ^ (-(2 * σ)) * (n : ℝ) = (n : ℝ) ^ (-(1 + 2 * α)) := by
        nth_rewrite 2 [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn0]
        congr 1
        rw [hσd]
        ring
      rw [mul_assoc, h1]
    have hbs2 : Summable (fun n => ‖b n‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hb3 hZs
    have hbsn : Summable (fun n : ℕ => ‖b n‖ ^ 2 * n) :=
      Summable.of_nonneg_of_le (fun _ => mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) hb4 hZs
    have hZm : ∑' n : ℕ, W x n * (n : ℝ) ^ (-(1 + 2 * α)) ≤ CW * m := by
      refine le_trans hZ (mul_le_mul_of_nonneg_left (min_le_min le_rfl ?_) hCW.le)
      exact one_div_le_one_div_of_le hα (by linarith)
    have hMV : ∀ c, ∫ y in (c - 1)..(c + 1), ‖G y‖ ^ 2 ≤ K0 * (CW * m + CW * m) := by
      intro c
      have h1 := mv_tsum b hb0 hbs hbs2 hbsn 1 c le_rfl
      have e : G = fun y => ∑' n, b n * osc y n := by rw [hGd, hbd]
      rw [e]
      refine le_trans h1 (mul_le_mul_of_nonneg_left ?_ hK.le)
      rw [one_mul]
      exact add_le_add (le_trans (tsum_le_tsum hb3 hbs2 hZs) hZm)
        (le_trans (tsum_le_tsum hb4 hbsn hZs) hZm)
    have hvle1 : ∀ y, v y ≤ ‖G y‖ ^ 2 / (1 + y ^ 2) := by
      intro y
      simp only [hvd]
      rw [div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) (sq_nonneg _)
      have := one_le_pow₀ (n := 2) hσ1.le
      linarith
    have hpos := unit_bound G hGc _ hMV v hvint hvle1
    have hneg := unit_bound (fun y => G (-y)) (hGc.comp continuous_neg) _ (mv_neg G _ 1 hMV)
      (fun y => v (-y)) hvint.comp_neg (fun y => by
        have := hvle1 (-y)
        rwa [neg_sq] at this)
    rw [integral_split v hvint 0, neg_zero, intervalIntegral.integral_same, add_zero, hCv]
    have e : 16 * K0 * CW * m = 4 * (K0 * (CW * m + CW * m)) + 4 * (K0 * (CW * m + CW * m)) := by
      ring
    rw [e]
    exact add_le_add hneg hpos
  have hv0 : 0 ≤ ∫ y, v y := integral_nonneg fun y =>
    mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (hden y).le)
  -- the tails
  obtain ⟨BT, hBT⟩ : ∃ BT : ℝ, BT = K0 * (T * S2 + CL * m ^ 3) := ⟨_, rfl⟩
  have hMVD : ∀ c, ∫ y in (c - T)..(c + T), ‖D y‖ ^ 2 ≤ BT := by
    intro c
    have hZ := hWL x hx (2 * α) (by linarith) (by linarith)
    have hb2 : ∀ n : ℕ, ‖bD n‖ ^ 2 =
        Real.log n ^ 2 * ‖Ft f x n‖ ^ 2 * (n : ℝ) ^ (-(2 * σ)) := by
      intro n
      rw [hbDn, mul_pow, mul_pow]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
      congr 1
      push_cast
      ring
    have hFsq : ∀ n, ‖Ft f x n‖ ^ 2 ≤ W x n := fun n => by
      have h2 : ‖Ft f x n‖ ^ 2 ≤ ‖Ft f x n‖ := by
        rw [sq]
        exact mul_le_of_le_one_left (norm_nonneg _) (hFt1 n)
      exact le_trans h2 (norm_Ft_le_W hf01 x n)
    have hb3 : ∀ n : ℕ, ‖bD n‖ ^ 2 ≤ Real.log n ^ 2 * (n : ℝ) ^ (-2 : ℝ) := by
      intro n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [hbD0, norm_zero, zero_pow two_ne_zero]
        exact mul_nonneg (sq_nonneg _) (hrpow 0 _)
      rw [hb2]
      refine mul_le_mul (mul_le_of_le_one_right (sq_nonneg _)
        (le_trans (hFsq n) (W_le_one x n))) ?_ (hrpow n _) (sq_nonneg _)
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
    have hb4 : ∀ n : ℕ, ‖bD n‖ ^ 2 * n ≤
        W x n * Real.log n ^ 2 * (n : ℝ) ^ (-(1 + 2 * α)) := by
      intro n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [hbD0, norm_zero, W_zero, zero_pow two_ne_zero, zero_mul, zero_mul, zero_mul]
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have h1 : (n : ℝ) ^ (-(2 * σ)) * (n : ℝ) = (n : ℝ) ^ (-(1 + 2 * α)) := by
        nth_rewrite 2 [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn0]
        congr 1
        rw [hσd]
        ring
      rw [hb2, mul_assoc, h1, mul_comm (W x n)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hFsq n) (sq_nonneg _)) (hrpow n _)
    have hbs2 : Summable (fun n => ‖bD n‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hb3 summable_S2
    have hbsn : Summable (fun n : ℕ => ‖bD n‖ ^ 2 * n) :=
      Summable.of_nonneg_of_le (fun _ => mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) hb4 hZ.1
    have h1 := mv_tsum bD hbD0 hbD hbs2 hbsn T c hT
    have h2 : ∑' n, ‖bD n‖ ^ 2 ≤ S2 := tsum_le_tsum hb3 hbs2 summable_S2
    have h3 : ∑' n : ℕ, ‖bD n‖ ^ 2 * n ≤ CL * m ^ 3 := by
      refine le_trans (tsum_le_tsum hb4 hbsn hZ.1) (le_trans hZ.2 ?_)
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ (min_le_min le_rfl ?_) 3) hCL.le
      · exact le_min (by linarith) (by positivity)
      · exact one_div_le_one_div_of_le hα (by linarith)
    rw [hDd, hBT]
    exact le_trans h1 (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left h2 hT0.le) h3) hK.le)
  have hhD : ∀ y, T ≤ |y| → h y ≤ ‖D y‖ ^ 2 / y ^ 2 := by
    intro y hy
    have hy0 : 0 < y ^ 2 := by
      have : 0 < |y| := lt_of_lt_of_le hT0 hy
      rw [← sq_abs]
      exact pow_pos this 2
    rw [hh, hderivD, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left (inv_anti₀ hy0 ?_) (sq_nonneg _)
    linarith [sq_nonneg σ]
  have htpos : ∫ y in Ioi T, h y ≤ 2 * BT / T ^ 2 :=
    tail_bound D hDc BT T hT hMVD h hhint fun y hy => hhD y (le_trans hy (le_abs_self y))
  have htneg : ∫ y in Ioi T, h (-y) ≤ 2 * BT / T ^ 2 := by
    refine tail_bound (fun y => D (-y)) (hDc.comp continuous_neg) BT T hT (mv_neg D BT T hMVD)
      (fun y => h (-y)) hhint.comp_neg fun y hy => ?_
    have := hhD (-y) (by rw [abs_neg]; exact le_trans hy (le_abs_self y))
    rwa [neg_sq] at this
  -- the middle range
  set A : ℝ := M ^ 2 + M * (4 * CH) with hA
  set B : ℝ := M * (4 * CH) + (4 * CH) ^ 2 with hB
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  have hmid : ∫ y in (-T)..T, h y ≤ A * (∫ y, u y) + B * (∫ y, v y) := by
    have hsum : Integrable (fun y => A * u y + B * v y) :=
      (huint.const_mul A).add (hvint.const_mul B)
    have h1 : ∀ y, h y ≤ A * u y + B * v y := by
      intro y
      have h2 : ‖deriv F (s y)‖ ^ 2 ≤ A * ‖Lc y‖ ^ 2 + B * ‖G y‖ ^ 2 := by
        refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (hbound y) 2) ?_
        have h3 := two_mul_le_add_sq ‖G y‖ ‖Lc y‖
        have h4 : 0 ≤ M * (4 * CH) := by positivity
        have h5 := mul_le_mul_of_nonneg_left h3 h4
        rw [hA, hB]
        nlinarith [h5]
      rw [hh]
      refine le_trans (mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr (hden y).le))
        (le_of_eq ?_)
      simp only [hud, hvd]
      ring
    have h6 : ∫ y in (-T)..T, h y ≤ ∫ y in (-T)..T, (A * u y + B * v y) :=
      intervalIntegral.integral_mono_on (by linarith) hhint.intervalIntegrable
        hsum.intervalIntegrable fun y _ => h1 y
    refine le_trans h6 ?_
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine le_trans (setIntegral_le_integral hsum
      (Eventually.of_forall fun y => le_trans (hh0 y) (h1 y))) (le_of_eq ?_)
    rw [integral_add (huint.const_mul A) (hvint.const_mul B), integral_mul_left,
      integral_mul_left]
  -- assembly
  have hP0 : 0 ≤ P := by
    have h1 : x ^ (-(2 * α)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    exact div_nonneg (by linarith) (by linarith)
  have hPm : P ≤ m := by
    refine le_min ?_ ?_
    · rw [hPd, div_le_iff₀ (by linarith)]
      have h1 := Real.add_one_le_exp (-(2 * α) * Real.log x)
      rw [mul_comm (-(2 * α)), ← Real.rpow_def_of_pos (by linarith : 0 < x)] at h1
      linarith
    · rw [hPd]
      have h1 : 0 ≤ x ^ (-(2 * α)) := Real.rpow_nonneg (by linarith) _
      rw [div_le_div_iff₀ (by linarith) hα]
      nlinarith
  have htotal : ∫ y, h y ≤ A * (2 * π * (P + CQ)) + B * (Cv * m) + 4 * BT / T ^ 2 := by
    rw [integral_split h hhint T]
    have h1 := le_trans hmid (add_le_add (mul_le_mul_of_nonneg_left huQ hA0)
      (mul_le_mul_of_nonneg_left hvle hB0))
    refine le_trans (add_le_add (add_le_add htneg h1) htpos) (le_of_eq ?_)
    ring
  have hmain : (1 / (2 * π)) * ∫ y, h y ≤ A * (P + CQ) + B * (Cv * m) + 4 * BT / T ^ 2 := by
    have hπ1 : 1 ≤ 2 * π := by linarith [Real.two_le_pi]
    have hπ0 : 0 < 2 * π := by linarith
    have hrest : 0 ≤ B * (Cv * m) + 4 * BT / T ^ 2 := by
      have hBT0 : 0 ≤ BT := by
        rw [hBT]
        positivity
      positivity
    have h1 : B * (Cv * m) + 4 * BT / T ^ 2 ≤
        (B * (Cv * m) + 4 * BT / T ^ 2) * (2 * π) := le_mul_of_one_le_right hrest hπ1
    rw [one_div, inv_mul_le_iff₀ hπ0]
    have e : 2 * π * (A * (P + CQ) + B * (Cv * m) + 4 * BT / T ^ 2) =
        A * (2 * π * (P + CQ)) + (B * (Cv * m) + 4 * BT / T ^ 2) * (2 * π) := by ring
    rw [e]
    refine le_trans htotal ?_
    rw [add_assoc]
    exact add_le_add le_rfl h1
  rw [hFnorm]
  refine le_trans hmain ?_
  have hm2 : m ≤ m ^ 2 := le_self_pow₀ hm1 two_ne_zero
  have t1 : A * (P + CQ) ≤ M ^ 2 * P +
      (CW ^ 2 * CQ + CW * (4 * CH) + CW * (4 * CH) * CQ) * m ^ 2 := by
    have e : A * (P + CQ) = M ^ 2 * P + M ^ 2 * CQ + (4 * CH) * (M * P) +
        (4 * CH) * CQ * M := by
      rw [hA]
      ring
    have h1 : M ^ 2 * CQ ≤ CW ^ 2 * CQ * m ^ 2 := by
      have h := pow_le_pow_left₀ hM0 hMle 2
      rw [mul_pow] at h
      refine le_trans (mul_le_mul_of_nonneg_right h hCQ.le) (le_of_eq (by ring))
    have h2 : (4 * CH) * (M * P) ≤ CW * (4 * CH) * m ^ 2 := by
      have h := mul_le_mul hMle hPm hP0 (by positivity)
      refine le_trans (mul_le_mul_of_nonneg_left h (by positivity)) (le_of_eq (by ring))
    have h3 : (4 * CH) * CQ * M ≤ CW * (4 * CH) * CQ * m ^ 2 := by
      have h := le_trans hMle (mul_le_mul_of_nonneg_left hm2 hCW.le)
      refine le_trans (mul_le_mul_of_nonneg_left h (by positivity)) (le_of_eq (by ring))
    rw [e]
    nlinarith only [h1, h2, h3]
  have t2 : B * (Cv * m) ≤ (CW * (4 * CH) * Cv + (4 * CH) ^ 2 * Cv) * m ^ 2 := by
    have h1 : B ≤ CW * m * (4 * CH) + (4 * CH) ^ 2 := by
      rw [hB]
      exact add_le_add (mul_le_mul_of_nonneg_right hMle (by positivity)) le_rfl
    refine le_trans (mul_le_mul_of_nonneg_right h1 (mul_nonneg hCv0 hm0)) ?_
    have h2 : (4 * CH) ^ 2 * Cv * m ≤ (4 * CH) ^ 2 * Cv * m ^ 2 :=
      mul_le_mul_of_nonneg_left hm2 (mul_nonneg (sq_nonneg _) hCv0)
    have e : (CW * m * (4 * CH) + (4 * CH) ^ 2) * (Cv * m) =
        CW * (4 * CH) * Cv * m ^ 2 + (4 * CH) ^ 2 * Cv * m := by ring
    rw [e, add_mul]
    exact add_le_add le_rfl h2
  have t3 : 4 * BT / T ^ 2 ≤ 4 * K0 * (S2 + CL) * (1 / T + m ^ 3 / T ^ 2) := by
    have e : 4 * BT / T ^ 2 = 4 * K0 * S2 * (1 / T) + 4 * K0 * CL * (m ^ 3 / T ^ 2) := by
      rw [hBT]
      field_simp
      ring
    have h1 : 0 ≤ 1 / T := by positivity
    have h2 : 0 ≤ m ^ 3 / T ^ 2 := by positivity
    rw [e]
    have h3 := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hK.le) hCL.le) h1
    have h4 := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hK.le) hS2) h2
    nlinarith only [h3, h4]
  have hfinal : (CW ^ 2 * CQ + CW * (4 * CH) + CW * (4 * CH) * CQ) * m ^ 2 +
      (CW * (4 * CH) * Cv + (4 * CH) ^ 2 * Cv) * m ^ 2 +
      4 * K0 * (S2 + CL) * (1 / T + m ^ 3 / T ^ 2) ≤
      C * (1 / T + m ^ 3 / T ^ 2 + m ^ 2) := by
    have h1 : 0 ≤ 1 / T + m ^ 3 / T ^ 2 := by positivity
    have h2 : CW ^ 2 * CQ + CW * (4 * CH) + CW * (4 * CH) * CQ + CW * (4 * CH) * Cv +
        (4 * CH) ^ 2 * Cv ≤ C := by
      have : 0 ≤ 4 * K0 * (S2 + CL) := by positivity
      rw [hC]
      linarith
    have h3 : 4 * K0 * (S2 + CL) ≤ C := by
      have : 0 ≤ CW ^ 2 * CQ + CW * (4 * CH) + CW * (4 * CH) * CQ + CW * (4 * CH) * Cv +
          (4 * CH) ^ 2 * Cv := by positivity
      rw [hC]
      linarith
    have h4 := mul_le_mul_of_nonneg_right h2 (sq_nonneg m)
    have h5 := mul_le_mul_of_nonneg_right h3 h1
    refine le_trans (le_of_eq ?_) (le_trans (add_le_add h4 h5) (le_of_eq ?_))
    · ring
    · ring
  refine le_trans (add_le_add (add_le_add t1 t2) t3)
    (le_trans (le_of_eq ?_) (add_le_add (le_refl (M ^ 2 * P)) hfinal))
  ring

end ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux
