import Mathlib
import SelbergSieve.Impl.GreenTao.ChenCount.SiftedLower.BFI.BombieriVinogradov.SiegelWalfisz.Perron.Kernel

/-!
# Quantitative truncated Perron formula

The truncated Perron formula for an absolutely convergent Dirichlet series
`∑ a n n^{-s}` at a non-integer point `x`, with the error bounded termwise, and the resulting
limit as the truncation height tends to infinity.  Used for Granville–Harper–Soundararajan,
Proposition 2.1.
-/

noncomputable section

open scoped Classical BigOperators Topology
open MeasureTheory Filter

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound

/-- The Dirichlet series `∑' n, a n * n^{-s}`. -/
def ghsDirSeries (a : ℕ → ℂ) (s : ℂ) : ℂ := ∑' n : ℕ, a n * (n : ℂ) ^ (-s)

/-- Quantitative truncated Perron formula, together with its limit form. -/
def GHSQuantitativePerronStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (a : ℕ → ℂ) (c x : ℝ), 0 < c → 1 < x → (∀ n : ℕ, (n : ℝ) ≠ x) →
    Summable (fun n : ℕ => ‖a n‖ * (n : ℝ) ^ (-c)) →
    (∀ T : ℝ, 0 < T →
      ‖(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
          (∫ t in (-T)..T, ghsDirSeries a ((c : ℂ) + (t : ℂ) * Complex.I) *
              (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) / ((c : ℂ) + (t : ℂ) * Complex.I) *
              Complex.I) -
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n‖ ≤
        C * ∑' n : ℕ, ‖a n‖ * (x / n) ^ c * min 1 (1 / (T * |Real.log (x / n)|))) ∧
    Tendsto (fun T : ℝ => (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
          ∫ t in (-T)..T, ghsDirSeries a ((c : ℂ) + (t : ℂ) * Complex.I) *
              (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) / ((c : ℂ) + (t : ℂ) * Complex.I) *
              Complex.I)
      atTop (nhds (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n))

private lemma line_ne (c t : ℝ) (hc : 0 < c) : (c : ℂ) + (t : ℂ) * Complex.I ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  linarith

private lemma cpow_ratio (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (s : ℂ) :
    ((x / y : ℝ) : ℂ) ^ s = (x : ℂ) ^ s * (y : ℂ) ^ (-s) := by
  have hxy : ((x / y : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (div_pos hx hy).ne'
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have h1 : Complex.log ((x / y : ℝ) : ℂ) = Complex.log x - Complex.log y := by
    rw [← Complex.ofReal_log (div_pos hx hy).le, ← Complex.ofReal_log hx.le,
      ← Complex.ofReal_log hy.le, Real.log_div hx.ne' hy.ne']
    push_cast
    ring
  rw [Complex.cpow_def_of_ne_zero hxy, Complex.cpow_def_of_ne_zero hx',
    Complex.cpow_def_of_ne_zero hy', h1, ← Complex.exp_add]
  congr 1
  ring

theorem ghsQuantitativePerron : GHSQuantitativePerronStatement := by
  obtain ⟨C1, hC1, hK⟩ := Selberg.perron_kernel_bound
  refine ⟨C1 + 1, by linarith, fun a c x hc hx hxn hs => ?_⟩
  have hx0 : 0 < x := by linarith
  set S : ℂ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n with hS
  -- basic facts about the ratios `x / n`
  have hratio : ∀ n : ℕ, n ≠ 0 → 0 < x / n ∧ x / n ≠ 1 := by
    intro n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    refine ⟨div_pos hx0 hn', fun h => ?_⟩
    rw [div_eq_one_iff_eq hn'.ne'] at h
    exact hxn n h.symm
  have hzero : (x / ((0 : ℕ) : ℝ)) ^ c = 0 := by
    rw [Nat.cast_zero, div_zero, Real.zero_rpow hc.ne']
  -- the majorant
  have hmaj : Summable (fun n : ℕ => ‖a n‖ * (x / n) ^ c) := by
    refine (hs.mul_left (x ^ c)).congr fun n => ?_
    rw [Real.div_rpow hx0.le (Nat.cast_nonneg n), Real.rpow_neg (Nat.cast_nonneg n)]
    ring
  have hterm_nonneg : ∀ (T : ℝ), 0 < T → ∀ n : ℕ,
      0 ≤ ‖a n‖ * (x / n) ^ c * min 1 (1 / (T * |Real.log (x / n)|)) := by
    intro T hT n
    exact mul_nonneg (mul_nonneg (norm_nonneg _)
      (Real.rpow_nonneg (div_nonneg hx0.le (Nat.cast_nonneg n)) c))
      (le_min zero_le_one (div_nonneg zero_le_one (mul_nonneg hT.le (abs_nonneg _))))
  have hterm_le : ∀ (T : ℝ) (n : ℕ),
      ‖a n‖ * (x / n) ^ c * min 1 (1 / (T * |Real.log (x / n)|)) ≤ ‖a n‖ * (x / n) ^ c := by
    intro T n
    exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _)
      (Real.rpow_nonneg (div_nonneg hx0.le (Nat.cast_nonneg n)) c)) (min_le_left _ _)
  have hEsum : ∀ (T : ℝ), 0 < T → Summable (fun n : ℕ =>
      ‖a n‖ * (x / n) ^ c * min 1 (1 / (T * |Real.log (x / n)|))) := fun T hT =>
    Summable.of_nonneg_of_le (hterm_nonneg T hT) (hterm_le T) hmaj
  -- part (i)
  have hmain : ∀ T : ℝ, 0 < T →
      ‖(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
          (∫ t in (-T)..T, ghsDirSeries a ((c : ℂ) + (t : ℂ) * Complex.I) *
              (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) / ((c : ℂ) + (t : ℂ) * Complex.I) *
              Complex.I) - S‖ ≤
        (C1 + 1) * ∑' n : ℕ, ‖a n‖ * (x / n) ^ c * min 1 (1 / (T * |Real.log (x / n)|)) := by
    intro T hT
    set F : ℕ → ℝ → ℂ := fun n t => a n * (n : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I)) *
      (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) / ((c : ℂ) + (t : ℂ) * Complex.I) with hF
    have hF0 : ∀ t, F 0 t = 0 := by
      intro t
      have hne : -((c : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := neg_ne_zero.2 (line_ne c t hc)
      show a 0 * ((0 : ℕ) : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I)) * _ / _ = 0
      rw [Nat.cast_zero, Complex.zero_cpow hne, mul_zero, zero_mul, zero_div]
    have hFeq : ∀ n : ℕ, n ≠ 0 → ∀ t, F n t = a n *
        ((((x / n : ℝ)) : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) /
          ((c : ℂ) + (t : ℂ) * Complex.I)) := by
      intro n hn t
      have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      rw [cpow_ratio x n hx0 hn', Complex.ofReal_natCast]
      simp only [hF]
      ring
    have hFcont : ∀ n : ℕ, Continuous (F n) := by
      intro n
      rcases eq_or_ne n 0 with rfl | hn
      · rw [show F 0 = fun _ => 0 from funext hF0]
        exact continuous_const
      · rw [show F n = _ from funext (hFeq n hn)]
        refine continuous_const.mul (Continuous.div ?_ (by fun_prop) (fun t => line_ne c t hc))
        exact Continuous.const_cpow (by fun_prop)
          (Or.inl (by exact_mod_cast (hratio n hn).1.ne'))
    have hFbound : ∀ (n : ℕ) (t : ℝ), ‖F n t‖ ≤ ‖a n‖ * (x / n) ^ c / c := by
      intro n t
      rcases eq_or_ne n 0 with rfl | hn
      · rw [hF0, norm_zero, hzero, mul_zero, zero_div]
      have hpos := (hratio n hn).1
      have h1 : ‖(((x / n : ℝ)) : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)‖ = (x / n) ^ c := by
        rw [Complex.norm_eq_abs, Complex.abs_cpow_eq_rpow_re_of_pos hpos]
        simp
      have h2 : c ≤ ‖(c : ℂ) + (t : ℂ) * Complex.I‖ := by
        rw [Complex.norm_eq_abs]
        have := Complex.abs_re_le_abs ((c : ℂ) + (t : ℂ) * Complex.I)
        simp at this
        rwa [_root_.abs_of_pos hc] at this
      rw [hFeq n hn, norm_mul, norm_div, h1, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (Real.rpow_nonneg hpos.le c) hc h2) (norm_nonneg _)
    have hbsum : Summable (fun n : ℕ => ‖a n‖ * (x / n) ^ c / c) := hmaj.div_const c
    have hFsum : ∀ t : ℝ, Summable (fun n => F n t) := fun t =>
      Summable.of_norm_bounded _ hbsum (fun n => hFbound n t)
    have hseries : ∀ t : ℝ, ghsDirSeries a ((c : ℂ) + (t : ℂ) * Complex.I) *
        (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) / ((c : ℂ) + (t : ℂ) * Complex.I) =
          ∑' n, F n t := by
      intro t
      unfold ghsDirSeries
      rw [← tsum_mul_right, ← tsum_div_const]
    have hHS : HasSum (fun n => ∫ t in (-T)..T, F n t) (∫ t in (-T)..T, ∑' n, F n t) := by
      refine intervalIntegral.hasSum_integral_of_dominated_convergence
        (fun n _ => ‖a n‖ * (x / n) ^ c / c)
        (fun n => (hFcont n).aestronglyMeasurable)
        (fun n => Eventually.of_forall fun t _ => hFbound n t)
        (Eventually.of_forall fun t _ => hbsum)
        intervalIntegrable_const
        (Eventually.of_forall fun t _ => (hFsum t).hasSum)
    -- the kernel
    set K : ℕ → ℂ := fun n => (1 / (2 * (Real.pi : ℂ))) *
      ∫ t in (-T)..T, (((x / n : ℝ)) : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) /
        ((c : ℂ) + (t : ℂ) * Complex.I) with hKdef
    set b : ℕ → ℂ := fun n => (1 / (2 * (Real.pi : ℂ))) * ∫ t in (-T)..T, F n t with hb
    have hb0 : b 0 = 0 := by
      simp only [hb, hF0]
      simp
    have hbK : ∀ n : ℕ, n ≠ 0 → b n = a n * K n := by
      intro n hn
      simp only [hb, hKdef]
      rw [show F n = _ from funext (hFeq n hn), intervalIntegral.integral_const_mul]
      ring
    have hbHS : HasSum b ((1 / (2 * (Real.pi : ℂ))) * ∫ t in (-T)..T, ∑' n, F n t) :=
      hHS.mul_left _
    have hind : HasSum (fun n : ℕ => if n ∈ Finset.Icc 1 ⌊x⌋₊ then a n else 0) S := by
      have h := hasSum_sum_of_ne_finset_zero
        (s := Finset.Icc 1 ⌊x⌋₊)
        (f := fun n : ℕ => if n ∈ Finset.Icc 1 ⌊x⌋₊ then a n else 0)
        (fun n hn => if_neg hn)
      rwa [Finset.sum_congr rfl (fun n hn => if_pos hn)] at h
    have hIeq : (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
          (∫ t in (-T)..T, ghsDirSeries a ((c : ℂ) + (t : ℂ) * Complex.I) *
              (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) / ((c : ℂ) + (t : ℂ) * Complex.I) *
              Complex.I) =
        (1 / (2 * (Real.pi : ℂ))) * ∫ t in (-T)..T, ∑' n, F n t := by
      rw [intervalIntegral.integral_mul_const]
      simp only [hseries]
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
      field_simp
      ring
    rw [hIeq]
    have hdiff := hbHS.sub hind
    rw [← hdiff.tsum_eq]
    have hle : ∀ n : ℕ, ‖b n - (if n ∈ Finset.Icc 1 ⌊x⌋₊ then a n else 0)‖ ≤
        (C1 + 1) * (‖a n‖ * (x / n) ^ c * min 1 (1 / (T * |Real.log (x / n)|))) := by
      intro n
      rcases eq_or_ne n 0 with rfl | hn
      · rw [hb0, if_neg (by simp), sub_zero, norm_zero]
        exact mul_nonneg (by linarith) (hterm_nonneg T hT 0)
      have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      obtain ⟨hpos, hne1⟩ := hratio n hn
      have hiff : n ∈ Finset.Icc 1 ⌊x⌋₊ ↔ 1 < x / n := by
        rw [Finset.mem_Icc, Nat.le_floor_iff hx0.le, one_lt_div hn']
        constructor
        · intro h
          exact lt_of_le_of_ne h.2 (hxn n)
        · intro h
          exact ⟨Nat.pos_of_ne_zero hn, h.le⟩
      have hind' : (if n ∈ Finset.Icc 1 ⌊x⌋₊ then a n else 0) =
          a n * (if 1 < x / n then (1 : ℂ) else 0) := by
        by_cases h : 1 < x / (n : ℝ)
        · rw [if_pos (hiff.2 h), if_pos h, mul_one]
        · rw [if_neg (fun hm => h (hiff.1 hm)), if_neg h, mul_zero]
      rw [hbK n hn, hind', ← mul_sub, norm_mul]
      have h := hK (x / n) c T hpos hne1 hc hT
      have h' := mul_le_mul_of_nonneg_left h (norm_nonneg (a n))
      refine le_trans h' ?_
      have e : ‖a n‖ * (C1 * (x / n) ^ c * min 1 (1 / (T * |Real.log (x / n)|))) =
          C1 * (‖a n‖ * (x / n) ^ c * min 1 (1 / (T * |Real.log (x / n)|))) := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (by linarith) (hterm_nonneg T hT n)
    have hE := (hEsum T hT).mul_left (C1 + 1)
    have hns : Summable (fun n : ℕ => ‖b n - (if n ∈ Finset.Icc 1 ⌊x⌋₊ then a n else 0)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hE
    refine le_trans (norm_tsum_le_tsum_norm hns) ?_
    rw [← tsum_mul_left]
    exact tsum_le_tsum hle hns hE
  refine ⟨hmain, ?_⟩
  -- part (ii)
  have hE0 : Tendsto (fun T : ℝ => ∑' n : ℕ,
      ‖a n‖ * (x / n) ^ c * min 1 (1 / (T * |Real.log (x / n)|))) atTop (nhds 0) := by
    have h := tendsto_tsum_of_dominated_convergence (α := ℝ) (β := ℕ) (G := ℝ) (𝓕 := atTop)
      (f := fun T n => ‖a n‖ * (x / n) ^ c * min 1 (1 / (T * |Real.log (x / n)|)))
      (g := fun _ => 0) (bound := fun n => ‖a n‖ * (x / n) ^ c) hmaj
      (fun n => by
        rcases eq_or_ne n 0 with rfl | hn
        · simp only [hzero, mul_zero, zero_mul]
          exact tendsto_const_nhds
        obtain ⟨hpos, hne1⟩ := hratio n hn
        have hL : 0 < |Real.log (x / n)| :=
          abs_pos.2 (Real.log_ne_zero_of_pos_of_ne_one hpos hne1)
        have h1 : Tendsto (fun T : ℝ => 1 / (T * |Real.log (x / n)|)) atTop (nhds 0) := by
          simp only [one_div]
          exact tendsto_inv_atTop_zero.comp (tendsto_id.atTop_mul_const hL)
        have h2 : Tendsto (fun T : ℝ => min 1 (1 / (T * |Real.log (x / n)|))) atTop
            (nhds (min 1 0)) := tendsto_const_nhds.min h1
        rw [min_eq_right zero_le_one] at h2
        have h3 := h2.const_mul (‖a n‖ * (x / n) ^ c)
        rwa [mul_zero] at h3)
      (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT n
        rw [Real.norm_of_nonneg (hterm_nonneg T hT n)]
        exact hterm_le T n)
    rwa [tsum_zero] at h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hE1 := hE0.const_mul (C1 + 1)
  rw [mul_zero] at hE1
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hE1
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  exact hmain T hT

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound
