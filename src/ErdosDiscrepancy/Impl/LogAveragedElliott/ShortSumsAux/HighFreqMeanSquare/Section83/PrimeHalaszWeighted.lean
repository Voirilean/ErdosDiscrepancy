import Mathlib
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare.Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFree
import SelbergSieve.Impl.GreenTao.ChenCount.SiftedLower.BFI.SiegelWalfisz.ZeroFreeRegion.DirichletLogDeriv

/-!
# MR §4 Lemma 11 (weighted): Halász inequality for primes with `p⁻² (log p)⁻¹` weight

This module proves the true `1 / (p² log p)`-weighted prime Halász inequality needed in MR §8.3:
for any `1`-separated finite set `S ⊆ [-T, T]` and `10 ≤ P ≤ T`,
```
∑ t ∈ S, ‖mrPrimeDyadicPoly a P t‖²
  ≤ C * (P + |S| * P * exp(-c * log P / ((log T)^{2/3} (log log T)^{1/3})) * (log T)^k)
      * ∑_{P ≤ p ≤ 2P} ‖a p‖² / (p² * log p).
```
The proof uses `DualityPrincipleStatement` (MR Lemma 10) together with the Gaussian weight
`w(n) = exp(-(log n - x₀)²)` (`x₀ = log(√2 * P)`), whose Mellin/Laplace kernel
`gaussM x₀ s = exp(x₀ * s + s² / 4) / (2 * √π)` is entire with super-exponential vertical decay,
allowing a direct finite-rectangle contour shift on `[σ₀, 2] × [-T, T]` using `vk_zero_free`.
-/

noncomputable section

open scoped BigOperators Classical
open Complex MeasureTheory Filter Topology
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare.Section83

/-! ## Part 1: Gaussian Mellin kernel `gaussM` -/

private def gaussM (x₀ : ℝ) (s : ℂ) : ℂ :=
  Complex.exp ((x₀ : ℂ) * s + s ^ 2 / 4) / ((2 * Real.sqrt Real.pi : ℝ) : ℂ)

private lemma differentiable_gaussM (x₀ : ℝ) : Differentiable ℂ (gaussM x₀) := by
  unfold gaussM
  refine Differentiable.div_const ?_ _
  exact Complex.differentiable_exp.comp
    ((differentiable_const _).mul differentiable_id |>.add ((differentiable_id.pow 2).div_const 4))

private lemma norm_gaussM (x₀ σ t : ℝ) :
    ‖gaussM x₀ ((σ : ℂ) + (t : ℂ) * I)‖ =
      Real.exp (x₀ * σ + (σ ^ 2 - t ^ 2) / 4) / (2 * Real.sqrt Real.pi) := by
  unfold gaussM
  have hden_pos : 0 < 2 * Real.sqrt Real.pi := by positivity
  rw [norm_div, Complex.norm_eq_abs, Complex.abs_exp, Complex.norm_real,
    Real.norm_of_nonneg hden_pos.le]
  congr 1
  have hre : ((x₀ : ℂ) * ((σ : ℂ) + (t : ℂ) * I) + ((σ : ℂ) + (t : ℂ) * I) ^ 2 / 4).re =
      x₀ * σ + (σ ^ 2 - t ^ 2) / 4 := by
    simp [sq, Complex.add_re, Complex.mul_re, Complex.div_ofReal_re]
  rw [hre]

private lemma integrable_gaussM_vertical (x₀ σ : ℝ) :
    Integrable (fun t : ℝ => gaussM x₀ ((σ : ℂ) + (t : ℂ) * I)) := by
  have hcont : Continuous (fun t : ℝ => gaussM x₀ ((σ : ℂ) + (t : ℂ) * I)) :=
    (differentiable_gaussM x₀).continuous.comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
  have hdom : Integrable (fun t : ℝ =>
      (Real.exp (x₀ * σ + σ ^ 2 / 4) / (2 * Real.sqrt Real.pi)) * Real.exp (-(1 / 4 : ℝ) * t ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun t => ?_)
  rw [norm_gaussM]
  have h1 : x₀ * σ + (σ ^ 2 - t ^ 2) / 4 = (x₀ * σ + σ ^ 2 / 4) + (-(1 / 4 : ℝ) * t ^ 2) := by ring
  rw [h1, Real.exp_add, mul_div_right_comm]

private lemma integral_gaussM_mul_cpow (x₀ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (∫ t : ℝ, gaussM x₀ ((2 : ℂ) + (t : ℂ) * I) * (n : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * I))) =
      (Real.exp (-((Real.log (n : ℝ) - x₀) ^ 2)) : ℂ) := by
  set u : ℝ := x₀ - Real.log (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hlog : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log hn_pos.le]
  have hsimp : ∀ t : ℝ,
      gaussM x₀ ((2 : ℂ) + (t : ℂ) * I) * (n : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * I)) =
        (Complex.exp ((2 * u + 1 : ℝ) : ℂ) / ((2 * Real.sqrt Real.pi : ℝ) : ℂ)) *
          Complex.exp (-((1 / 4 : ℂ)) * (t : ℂ) ^ 2 + (((u + 1 : ℝ) : ℂ) * I) * (t : ℂ)) := by
    intro t
    unfold gaussM
    rw [Complex.cpow_def_of_ne_zero hn_ne, hlog, div_mul_eq_mul_div, ← Complex.exp_add,
      div_mul_eq_mul_div, ← Complex.exp_add]
    congr 2
    push_cast [u]
    ring_nf
    simp only [I_sq]
    ring
  simp_rw [hsimp]
  rw [MeasureTheory.integral_mul_left]
  have hb : (-(1 / 4 : ℂ)).re < 0 := by norm_num
  have hgauss := integral_cexp_quadratic hb (((u + 1 : ℝ) : ℂ) * I) 0
  have hgauss' : (∫ t : ℝ, Complex.exp (-(1 / 4 : ℂ) * (t : ℂ) ^ 2 + (((u + 1 : ℝ) : ℂ) * I) * (t : ℂ))) =
      (Real.pi / -(-(1 / 4 : ℂ))) ^ ((1 : ℂ) / 2) *
        Complex.exp (0 - (((u + 1 : ℝ) : ℂ) * I) ^ 2 / (4 * (-(1 / 4 : ℂ)))) := by
    simpa only [add_zero] using hgauss
  rw [hgauss']
  have hsqrt : (Real.pi / -(-(1 / 4 : ℂ))) ^ ((1 : ℂ) / 2) = ((2 * Real.sqrt Real.pi : ℝ) : ℂ) := by
    have h4pi : (Real.pi : ℂ) / -(-(1 / 4 : ℂ)) = ((4 * Real.pi : ℝ) : ℂ) := by
      push_cast; ring
    have hhalf : ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [h4pi, hhalf, ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 4 * Real.pi)]
    congr 1
    rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    have hsq4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq4]
  rw [hsqrt]
  have hden_ne : ((2 * Real.sqrt Real.pi : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.sqrt Real.pi).ne'
  have hexp_arg : 0 - (((u + 1 : ℝ) : ℂ) * I) ^ 2 / (4 * (-(1 / 4 : ℂ))) = ((-((u + 1) ^ 2) : ℝ) : ℂ) := by
    rw [zero_sub, mul_pow, I_sq]
    push_cast
    ring
  rw [hexp_arg]
  have hcancel : Complex.exp ((2 * u + 1 : ℝ) : ℂ) / ((2 * Real.sqrt Real.pi : ℝ) : ℂ) *
      (((2 * Real.sqrt Real.pi : ℝ) : ℂ) * Complex.exp ((-((u + 1) ^ 2) : ℝ) : ℂ)) =
      Complex.exp ((2 * u + 1 : ℝ) : ℂ) * Complex.exp ((-((u + 1) ^ 2) : ℝ) : ℂ) := by
    rw [← mul_assoc, div_mul_cancel₀ _ hden_ne]
  rw [hcancel, ← Complex.exp_add, ← Complex.ofReal_add, ← Complex.ofReal_exp]
  congr 1
  dsimp only [u]
  ring

/-! ## Part 2: Finite-rectangle contour shift and holomorphic zeta kernel `zetaH` -/

/-- Entire regularization `φ(w) = (w - 1) ζ(w)` with `φ(1) = 1`. -/
private def zetaPhi (w : ℂ) : ℂ :=
  Function.update (fun z : ℂ => (z - 1) * riemannZeta z) 1 1 w

private lemma zetaPhi_one : zetaPhi 1 = 1 := by
  simp [zetaPhi]

private lemma zetaPhi_of_ne_one {w : ℂ} (hw : w ≠ 1) :
    zetaPhi w = (w - 1) * riemannZeta w := by
  simp [zetaPhi, hw]

private lemma differentiable_zetaPhi : Differentiable ℂ zetaPhi := by
  have hdiff_on : DifferentiableOn ℂ (fun z : ℂ => (z - 1) * riemannZeta z) ({1}ᶜ : Set ℂ) := by
    intro z hz
    have hz1 : z ≠ 1 := hz
    exact ((differentiableAt_id.sub (differentiableAt_const 1)).mul
      (differentiableAt_riemannZeta hz1)).differentiableWithinAt
  have hcont_one : ContinuousAt zetaPhi 1 := by
    rw [ContinuousAt, zetaPhi_one, Metric.tendsto_nhds]
    intro ε hε
    have hres := (Metric.tendsto_nhds.mp riemannZeta_residue_one) ε hε
    rw [eventually_nhdsWithin_iff] at hres
    filter_upwards [hres] with z hz
    by_cases hz1 : z = 1
    · subst hz1; simp [zetaPhi_one, hε]
    · rw [zetaPhi_of_ne_one hz1]; exact hz hz1
  have hdiff_compl : DifferentiableOn ℂ zetaPhi ({1}ᶜ : Set ℂ) := by
    refine hdiff_on.congr fun z hz => ?_
    exact zetaPhi_of_ne_one hz
  have hdiff_univ : DifferentiableOn ℂ zetaPhi Set.univ := by
    rw [← Complex.differentiableOn_compl_singleton_and_continuousAt_iff (c := (1 : ℂ))
      Filter.univ_mem]
    refine ⟨?_, hcont_one⟩
    simpa [← Set.compl_eq_univ_diff] using hdiff_compl
  exact differentiableOn_univ.mp hdiff_univ

private lemma zetaPhi_ne_zero_of_one_le_re {w : ℂ} (hw : 1 ≤ w.re) : zetaPhi w ≠ 0 := by
  by_cases h1 : w = 1
  · rw [h1, zetaPhi_one]; exact one_ne_zero
  · rw [zetaPhi_of_ne_one h1]
    exact mul_ne_zero (sub_ne_zero.mpr h1) (riemannZeta_ne_zero_of_one_le_re hw)

/-- Regularized negative logarithmic derivative `-(φ'/φ)(w)`, equal to
`-(ζ'/ζ)(w) - 1/(w - 1)` for `w ≠ 1`. -/
private def zetaH (w : ℂ) : ℂ :=
  -(deriv zetaPhi w / zetaPhi w)

private lemma zetaH_eq_of_ne_one {w : ℂ} (hw : w ≠ 1) (hζ : riemannZeta w ≠ 0) :
    zetaH w = -(deriv riemannZeta w / riemannZeta w) - 1 / (w - 1) := by
  have hev : zetaPhi =ᶠ[𝓝 w] fun z : ℂ => (z - 1) * riemannZeta z := by
    filter_upwards [isOpen_ne.mem_nhds hw] with z hz
    exact zetaPhi_of_ne_one hz
  have hd : deriv zetaPhi w =
      riemannZeta w + (w - 1) * deriv riemannZeta w := by
    rw [hev.deriv_eq]
    have h1 : HasDerivAt (fun z : ℂ => z - 1) 1 w :=
      (hasDerivAt_id w).sub_const 1
    have h2 : HasDerivAt riemannZeta (deriv riemannZeta w) w :=
      (differentiableAt_riemannZeta hw).hasDerivAt
    have hmul := h1.mul h2
    simpa [one_mul, add_comm] using hmul.deriv
  unfold zetaH
  rw [hd, zetaPhi_of_ne_one hw]
  have hw1 : w - 1 ≠ 0 := sub_ne_zero.mpr hw
  field_simp [hw1, hζ]
  ring

private lemma differentiableAt_zetaH {w : ℂ} (hφ : zetaPhi w ≠ 0) :
    DifferentiableAt ℂ zetaH w := by
  unfold zetaH
  have hd : Differentiable ℂ (deriv zetaPhi) :=
    (Complex.analyticOnNhd_iff_differentiableOn isOpen_univ).mpr
      differentiable_zetaPhi.differentiableOn |>.deriv.differentiableOn |> differentiableOn_univ.mp
  exact ((hd w).div (differentiable_zetaPhi w) hφ).neg

private lemma zetaH_compact_strip :
    ∃ δ₀ M₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 / 4 ∧ 0 < M₀ ∧
      ∀ w : ℂ, 1 - δ₀ ≤ w.re → w.re ≤ 3 → |w.im| ≤ 10 →
        zetaPhi w ≠ 0 ∧ ‖zetaH w‖ ≤ M₀ := by
  set K : Set ℂ := (Set.Icc (1 : ℝ) 3) ×ℂ (Set.Icc (-10 : ℝ) 10)
  have hK_compact : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hK_nonempty : K.Nonempty := ⟨(1 : ℂ), ⟨⟨le_rfl, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩⟩
  have hcont_norm : Continuous (fun w : ℂ => ‖zetaPhi w‖) :=
    differentiable_zetaPhi.continuous.norm
  obtain ⟨w₀, hw₀K, hw₀_min⟩ := hK_compact.exists_isMinOn hK_nonempty hcont_norm.continuousOn
  have hm_pos : 0 < ‖zetaPhi w₀‖ := by
    rw [norm_pos_iff]
    exact zetaPhi_ne_zero_of_one_le_re hw₀K.1.1
  -- Uniform continuity of `zetaPhi` on the compact box `[1/2, 3] × [-10, 10]`
  set B : Set ℂ := (Set.Icc (1 / 2 : ℝ) 3) ×ℂ (Set.Icc (-10 : ℝ) 10)
  have hB_compact : IsCompact B := isCompact_Icc.reProdIm isCompact_Icc
  have huc := hB_compact.uniformContinuousOn_of_continuous differentiable_zetaPhi.continuous.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := huc (‖zetaPhi w₀‖ / 2) (half_pos hm_pos)
  set δ₀ : ℝ := min (1 / 4) (δ₁ / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (half_pos hδ₁_pos)
  have hδ₀_le : δ₀ ≤ 1 / 4 := min_le_left _ _
  have hne : ∀ w : ℂ, 1 - δ₀ ≤ w.re → w.re ≤ 3 → |w.im| ≤ 10 → zetaPhi w ≠ 0 := by
    intro w hlo hhi him
    by_cases h1 : 1 ≤ w.re
    · exact zetaPhi_ne_zero_of_one_le_re h1
    · push_neg at h1
      set w' : ℂ := ⟨1, w.im⟩
      have hwB : w ∈ B := ⟨⟨by linarith, hhi⟩, abs_le.mp him⟩
      have hw'K : w' ∈ K := ⟨⟨le_rfl, by norm_num⟩, abs_le.mp him⟩
      have hw'B : w' ∈ B := ⟨⟨by norm_num, by norm_num⟩, abs_le.mp him⟩
      have hdist : dist w w' < δ₁ := by
        rw [Complex.dist_eq, show w - w' = ((w.re - 1 : ℝ) : ℂ) by
          apply Complex.ext <;> simp [w']]
        rw [Complex.abs_ofReal, abs_of_neg (by linarith)]
        have : δ₀ ≤ δ₁ / 2 := min_le_right _ _
        linarith
      have hclose : ‖zetaPhi w - zetaPhi w'‖ < ‖zetaPhi w₀‖ / 2 := by
        simpa [dist_eq_norm] using hδ₁ w hwB w' hw'B hdist
      have hge : ‖zetaPhi w₀‖ ≤ ‖zetaPhi w'‖ := hw₀_min hw'K
      have hpos : 0 < ‖zetaPhi w‖ := by
        have htri := norm_sub_norm_le (zetaPhi w') (zetaPhi w)
        rw [norm_sub_rev] at htri
        linarith
      exact norm_pos_iff.mp hpos
  -- Bound `‖zetaH‖` on the compact strip `K' = [1 - δ₀, 3] × [-10, 10]`
  set K' : Set ℂ := (Set.Icc (1 - δ₀) 3) ×ℂ (Set.Icc (-10 : ℝ) 10)
  have hK'_compact : IsCompact K' := isCompact_Icc.reProdIm isCompact_Icc
  have hK'_cont : ContinuousOn (fun w : ℂ => ‖zetaH w‖) K' := by
    intro w hw
    exact ((differentiableAt_zetaH (hne w hw.1.1 hw.1.2 (abs_le.mpr hw.2))).continuousAt.norm).continuousWithinAt
  obtain ⟨w₁, _, hw₁_max⟩ := hK'_compact.exists_isMaxOn
    ⟨(1 : ℂ), ⟨⟨by simp; linarith, by simp⟩, ⟨by simp, by simp⟩⟩⟩ hK'_cont
  refine ⟨δ₀, max 1 ‖zetaH w₁‖, hδ₀_pos, hδ₀_le, by positivity, ?_⟩
  intro w hlo hhi him
  refine ⟨hne w hlo hhi him, ?_⟩
  have hwK' : w ∈ K' := ⟨⟨hlo, hhi⟩, abs_le.mp him⟩
  exact le_trans (hw₁_max hwK') (le_max_right _ _)

/-! ## Part 3: Gaussian-weighted twisted von Mangoldt bound -/

private lemma LSeries_vonMangoldt_eq_neg_logDeriv {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)) s =
      -(deriv riemannZeta s / riemannZeta s) := by
  have h1 := Selberg.ZeroFreeRegion.LSeries_vonMangoldt_mul_eq_neg_logDeriv
    (1 : DirichletCharacter ℂ 1) hs
  have hL : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) = riemannZeta :=
    DirichletCharacter.LFunction_modOne_eq
  rw [hL] at h1
  rw [← h1]
  unfold LSeries
  congr 1
  funext n
  unfold LSeries.term
  split_ifs with hn
  · rfl
  · simp [MulChar.one_apply (isUnit_of_subsingleton _)]

private lemma summable_vonMangoldt_div_sq :
    Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2) := by
  have h := (show LSeriesSummable
      (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        (1 : DirichletCharacter ℂ 1) n) (2 : ℂ) from by
      have h1 : LSeries.abscissaOfAbsConv
          (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            (1 : DirichletCharacter ℂ 1) n) ≤ 1 :=
        Selberg.ZeroFreeRegion.abscissaOfAbsConv_vonMangoldt_mul_le_one (1 : DirichletCharacter ℂ 1)
      have h2 : (1 : EReal) < ((2 : ℂ).re : EReal) := by
        simp only [Complex.re_ofNat]
        exact_mod_cast (by norm_num : (1 : ℝ) < 2)
      exact LSeriesSummable_of_abscissaOfAbsConv_lt_re (lt_of_le_of_lt h1 h2)).norm
  refine h.congr fun n => ?_
  unfold LSeries.term
  by_cases hn : n = 0
  · subst hn; simp
  · simp only [hn, ↓reduceIte, MulChar.one_apply (isUnit_of_subsingleton _),
      mul_one, norm_div, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), Complex.re_ofNat, Real.rpow_two]

private lemma norm_zetaH_re_two_le {w : ℂ} (hw : w.re = 2) :
    ‖zetaH w‖ ≤ (∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2) + 1 := by
  have hw1 : w ≠ 1 := by intro h; rw [h] at hw; simp at hw
  have hζ : riemannZeta w ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by linarith)
  rw [zetaH_eq_of_ne_one hw1 hζ]
  have h1 : ‖-(deriv riemannZeta w / riemannZeta w)‖ ≤
      ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2 := by
    rw [← LSeries_vonMangoldt_eq_neg_logDeriv (by linarith)]
    unfold LSeries
    refine (norm_tsum_le_tsum_norm ?_).trans (le_of_eq ?_)
    · refine summable_vonMangoldt_div_sq.congr fun n => ?_
      unfold LSeries.term
      by_cases hn : n = 0
      · subst hn; simp
      · simp only [hn, ↓reduceIte, norm_div, Complex.norm_real,
          Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
          Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), hw, Real.rpow_two]
    · congr 1; funext n
      unfold LSeries.term
      by_cases hn : n = 0
      · subst hn; simp
      · simp only [hn, ↓reduceIte, norm_div, Complex.norm_real,
          Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
          Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), hw, Real.rpow_two]
  have h2 : ‖(1 : ℂ) / (w - 1)‖ ≤ 1 := by
    rw [norm_div, norm_one]
    have hden : (1 : ℝ) ≤ ‖w - 1‖ := by
      have hre : (w - 1).re = 1 := by simp [hw]; norm_num
      calc (1 : ℝ) = |(w - 1).re| := by rw [hre]; norm_num
        _ ≤ ‖w - 1‖ := by rw [Complex.norm_eq_abs]; exact Complex.abs_re_le_abs _
    exact div_le_one_of_le₀ hden (norm_nonneg _)
  exact (norm_sub_le _ _).trans (add_le_add h1 h2)

set_option maxHeartbeats 800000 in
private lemma gauss_pole_integral_bound (x₀ τ : ℝ) (hx₀ : 0 ≤ x₀) :
    ‖∫ t : ℝ, gaussM x₀ ((2 : ℂ) + (t : ℂ) * I) / (((2 : ℂ) + (t : ℂ) * I) + (τ : ℂ) * I - 1)‖ ≤
      12 * Real.exp x₀ * Real.exp (-τ ^ 2 / 4) + 12 * Real.exp (x₀ / 2) := by
  set s₀ : ℂ := (1 : ℂ) - (τ : ℂ) * I
  set M₀ : ℂ := gaussM x₀ s₀
  set phi : ℂ → ℂ := fun s => M₀ * Complex.exp ((s - s₀) ^ 2 / 4)
  set g₁ : ℂ → ℂ :=
    Function.update (fun s : ℂ => (gaussM x₀ s - phi s) / (s - s₀)) s₀
      (deriv (fun s : ℂ => gaussM x₀ s - phi s) s₀)
  have hphi_diff : Differentiable ℂ phi := by
    unfold phi
    exact differentiable_const _ |>.mul
      (Complex.differentiable_exp.comp (((differentiable_id.sub (differentiable_const s₀)).pow 2).div_const 4))
  have hnum_diff : Differentiable ℂ (fun s : ℂ => gaussM x₀ s - phi s) :=
    (differentiable_gaussM x₀).sub hphi_diff
  have hnum_zero : gaussM x₀ s₀ - phi s₀ = 0 := by
    simp [phi, M₀]
  have hg₁_diff : Differentiable ℂ g₁ := by
    have hdiff_compl : DifferentiableOn ℂ g₁ ({s₀}ᶜ : Set ℂ) := by
      intro s hs
      have hne : s ≠ s₀ := hs
      have hev : g₁ =ᶠ[𝓝 s] fun z : ℂ => (gaussM x₀ z - phi z) / (z - s₀) := by
        filter_upwards [isOpen_ne.mem_nhds hne] with z hz
        simp [g₁, hz]
      exact (DifferentiableAt.congr_of_eventuallyEq
        ((hnum_diff s).div (differentiableAt_id.sub (differentiableAt_const s₀)) (sub_ne_zero.mpr hne))
        hev).differentiableWithinAt
    have hcont_s₀ : ContinuousAt g₁ s₀ := by
      have hslope : Tendsto (fun z : ℂ => (gaussM x₀ z - phi z) / (z - s₀)) (𝓝[≠] s₀)
          (𝓝 (deriv (fun s : ℂ => gaussM x₀ s - phi s) s₀)) := by
        have hhd := (hnum_diff s₀).hasDerivAt
        rw [hasDerivAt_iff_tendsto_slope] at hhd
        refine hhd.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hz
        simp [slope, vsub_eq_sub, smul_eq_mul, hnum_zero, div_eq_inv_mul]
      rw [ContinuousAt, show g₁ s₀ = deriv (fun s : ℂ => gaussM x₀ s - phi s) s₀ by simp [g₁],
        Metric.tendsto_nhds]
      intro ε hε
      have h1 := (Metric.tendsto_nhds.mp hslope) ε hε
      rw [eventually_nhdsWithin_iff] at h1
      filter_upwards [h1] with z hz
      by_cases hzs : z = s₀
      · subst hzs; simp [g₁, hε]
      · simp only [g₁, Function.update_of_ne hzs]; exact hz hzs
    have huniv : DifferentiableOn ℂ g₁ Set.univ := by
      rw [← Complex.differentiableOn_compl_singleton_and_continuousAt_iff (c := s₀) Filter.univ_mem]
      exact ⟨by simpa [← Set.compl_eq_univ_diff] using hdiff_compl, hcont_s₀⟩
    exact differentiableOn_univ.mp huniv
  -- Split the integrand on `Re s = 2`: `gaussM / (s - s₀) = g₁ s + phi s / (s - s₀)`
  have hsplit_fn : ∀ t : ℝ,
      gaussM x₀ ((2 : ℂ) + (t : ℂ) * I) / (((2 : ℂ) + (t : ℂ) * I) + (τ : ℂ) * I - 1) =
        g₁ ((2 : ℂ) + (t : ℂ) * I) +
          phi ((2 : ℂ) + (t : ℂ) * I) / (((2 : ℂ) + (t : ℂ) * I) - s₀) := by
    intro t
    have hsub : ((2 : ℂ) + (t : ℂ) * I) + (τ : ℂ) * I - 1 = ((2 : ℂ) + (t : ℂ) * I) - s₀ := by
      simp [s₀]; ring
    have hne : ((2 : ℂ) + (t : ℂ) * I) ≠ s₀ := by
      intro h
      have := congrArg Complex.re h
      simp [s₀] at this
    rw [hsub, show g₁ ((2 : ℂ) + (t : ℂ) * I) =
      (gaussM x₀ ((2 : ℂ) + (t : ℂ) * I) - phi ((2 : ℂ) + (t : ℂ) * I)) /
        (((2 : ℂ) + (t : ℂ) * I) - s₀) by simp [g₁, hne]]
    ring
  -- Bound norm of `phi (σ + it)`
  have hnorm_phi : ∀ σ t : ℝ,
      ‖phi ((σ : ℂ) + (t : ℂ) * I)‖ =
        ‖M₀‖ * Real.exp (((σ - 1) ^ 2 - (t + τ) ^ 2) / 4) := by
    intro σ t
    simp only [phi, norm_mul, Complex.norm_eq_abs, Complex.abs_exp]
    congr 2
    have hdiff : ((σ : ℂ) + (t : ℂ) * I) - s₀ = ((σ - 1 : ℝ) : ℂ) + ((t + τ : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [s₀]
    rw [hdiff]
    simp [sq, Complex.add_re, Complex.mul_re, Complex.div_ofReal_re]
  have hnorm_M₀ : ‖M₀‖ = Real.exp (x₀ + (1 - τ ^ 2) / 4) / (2 * Real.sqrt Real.pi) := by
    have hs₀ : s₀ = ((1 : ℝ) : ℂ) + ((-τ : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [s₀]
    simpa [M₀, hs₀] using norm_gaussM x₀ 1 (-τ)
  -- Integrability of `phi (2 + it) / (2 + it - s₀)` and `g₁ (σ + it)` for `σ ∈ {1/2, 2}`
  have hphi_int_2 : Integrable (fun t : ℝ =>
      phi ((2 : ℂ) + (t : ℂ) * I) / (((2 : ℂ) + (t : ℂ) * I) - s₀)) := by
    have hcont : Continuous (fun t : ℝ =>
        phi ((2 : ℂ) + (t : ℂ) * I) / (((2 : ℂ) + (t : ℂ) * I) - s₀)) := by
      refine (hphi_diff.continuous.comp
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).div
        ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const)
        fun t => ?_
      intro h
      have := congrArg Complex.re (sub_eq_zero.mp h)
      simp [s₀] at this
    have hdom : Integrable (fun t : ℝ =>
        (‖M₀‖ * Real.exp (1 / 4 : ℝ)) * Real.exp (-(1 / 4 : ℝ) * (t + τ) ^ 2)) :=
      ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).comp_add_right τ).const_mul _
    refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun t => ?_)
    have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
    rw [norm_div, h2, hnorm_phi]
    have hden_ge1 : (1 : ℝ) ≤ ‖((2 : ℂ) + (t : ℂ) * I) - s₀‖ := by
      have hre : (((2 : ℂ) + (t : ℂ) * I) - s₀).re = 1 := by simp [s₀]; ring
      calc (1 : ℝ) = |(((2 : ℂ) + (t : ℂ) * I) - s₀).re| := by rw [hre]; norm_num
        _ ≤ ‖((2 : ℂ) + (t : ℂ) * I) - s₀‖ := by
            rw [Complex.norm_eq_abs]; exact Complex.abs_re_le_abs _
    have hdiv : ‖M₀‖ * Real.exp (((2 - 1 : ℝ) ^ 2 - (t + τ) ^ 2) / 4) /
        ‖((2 : ℝ) : ℂ) + (t : ℂ) * I - s₀‖ ≤
        ‖M₀‖ * Real.exp (((2 - 1 : ℝ) ^ 2 - (t + τ) ^ 2) / 4) :=
      div_le_self (by positivity) (by rw [← h2]; exact hden_ge1)
    refine hdiv.trans ?_
    have hexp : ((2 - 1 : ℝ) ^ 2 - (t + τ) ^ 2) / 4 = (1 / 4 : ℝ) + (-(1 / 4 : ℝ) * (t + τ) ^ 2) := by
      ring
    rw [hexp, Real.exp_add, mul_assoc]
  have hg₁_int : ∀ σ : ℝ, σ ≠ 1 → Integrable (fun t : ℝ => g₁ ((σ : ℂ) + (t : ℂ) * I)) := by
    intro σ hσ1
    have hcont : Continuous (fun t : ℝ => g₁ ((σ : ℂ) + (t : ℂ) * I)) :=
      hg₁_diff.continuous.comp
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
    have hdom : Integrable (fun t : ℝ =>
        (Real.exp (x₀ * σ + σ ^ 2 / 4) / (2 * Real.sqrt Real.pi * |σ - 1|)) *
          Real.exp (-(1 / 4 : ℝ) * t ^ 2) +
        (‖M₀‖ * Real.exp ((σ - 1) ^ 2 / 4) / |σ - 1|) *
          Real.exp (-(1 / 4 : ℝ) * (t + τ) ^ 2)) :=
      ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _).add
        (((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).comp_add_right τ).const_mul _)
    refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun t => ?_)
    have hne : ((σ : ℂ) + (t : ℂ) * I) ≠ s₀ := by
      intro h; have := congrArg Complex.re h; simp [s₀] at this; exact hσ1 this
    have hden_ge : |σ - 1| ≤ ‖((σ : ℂ) + (t : ℂ) * I) - s₀‖ := by
      have hre : (((σ : ℂ) + (t : ℂ) * I) - s₀).re = σ - 1 := by simp [s₀]
      rw [← hre, Complex.norm_eq_abs]; exact Complex.abs_re_le_abs _
    have hσ1_pos : 0 < |σ - 1| := abs_pos.mpr (sub_ne_zero.mpr hσ1)
    rw [show g₁ ((σ : ℂ) + (t : ℂ) * I) =
      (gaussM x₀ ((σ : ℂ) + (t : ℂ) * I) - phi ((σ : ℂ) + (t : ℂ) * I)) /
        (((σ : ℂ) + (t : ℂ) * I) - s₀) by simp [g₁, hne], norm_div]
    calc ‖gaussM x₀ ((σ : ℂ) + (t : ℂ) * I) - phi ((σ : ℂ) + (t : ℂ) * I)‖ /
          ‖((σ : ℂ) + (t : ℂ) * I) - s₀‖
        ≤ (‖gaussM x₀ ((σ : ℂ) + (t : ℂ) * I)‖ + ‖phi ((σ : ℂ) + (t : ℂ) * I)‖) / |σ - 1| := by
          exact div_le_div₀ (by positivity) (norm_sub_le _ _) hσ1_pos hden_ge
      _ = (Real.exp (x₀ * σ + σ ^ 2 / 4) / (2 * Real.sqrt Real.pi * |σ - 1|)) *
            Real.exp (-(1 / 4 : ℝ) * t ^ 2) +
          (‖M₀‖ * Real.exp ((σ - 1) ^ 2 / 4) / |σ - 1|) *
            Real.exp (-(1 / 4 : ℝ) * (t + τ) ^ 2) := by
          rw [norm_gaussM, hnorm_phi, add_div]
          have h1 : Real.exp (x₀ * σ + (σ ^ 2 - t ^ 2) / 4) =
              Real.exp (x₀ * σ + σ ^ 2 / 4) * Real.exp (-(1 / 4 : ℝ) * t ^ 2) := by
            rw [← Real.exp_add]; congr 1; ring
          have h2 : Real.exp (((σ - 1) ^ 2 - (t + τ) ^ 2) / 4) =
              Real.exp ((σ - 1) ^ 2 / 4) * Real.exp (-(1 / 4 : ℝ) * (t + τ) ^ 2) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [h1, h2]
          ring
  -- Shift `g₁` from `Re s = 2` to `Re s = 1/2` by Cauchy on `[1/2, 2] × [-R, R]`, `R → ∞`
  have hshift_eq : (∫ t : ℝ, g₁ ((2 : ℂ) + (t : ℂ) * I)) =
      ∫ t : ℝ, g₁ ((1 / 2 : ℂ) + (t : ℂ) * I) := by
    have hrect : ∀ R : ℝ, 0 < R →
        (∫ t in (-R)..R, g₁ ((2 : ℂ) + (t : ℂ) * I)) -
          (∫ t in (-R)..R, g₁ ((1 / 2 : ℂ) + (t : ℂ) * I)) =
          I⁻¹ * ((∫ x in (1 / 2 : ℝ)..2, g₁ ((x : ℂ) + (R : ℂ) * I)) -
            (∫ x in (1 / 2 : ℝ)..2, g₁ ((x : ℂ) + ((-R : ℝ) : ℂ) * I))) := by
      intro R _
      have hc := integral_boundary_rect_eq_zero_of_differentiableOn g₁
        ⟨1 / 2, -R⟩ ⟨2, R⟩ hg₁_diff.differentiableOn
      dsimp only at hc
      have h12 : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num
      have h2c : ((2 : ℝ) : ℂ) = (2 : ℂ) := by norm_num
      simp only [smul_eq_mul, h12, h2c] at hc
      have hI : I ≠ 0 := I_ne_zero
      apply mul_left_cancel₀ hI
      rw [← mul_assoc, mul_inv_cancel₀ hI, one_mul]
      linear_combination hc
    have htend_L : Tendsto (fun R : ℝ =>
        (∫ t in (-R)..R, g₁ ((2 : ℂ) + (t : ℂ) * I)) -
          (∫ t in (-R)..R, g₁ ((1 / 2 : ℂ) + (t : ℂ) * I)))
        atTop (𝓝 ((∫ t : ℝ, g₁ ((2 : ℂ) + (t : ℂ) * I)) -
          (∫ t : ℝ, g₁ ((1 / 2 : ℂ) + (t : ℂ) * I)))) :=
      (MeasureTheory.intervalIntegral_tendsto_integral (hg₁_int 2 (by norm_num))
        tendsto_neg_atTop_atBot tendsto_id).sub
        (MeasureTheory.intervalIntegral_tendsto_integral
          (by simpa using hg₁_int (1 / 2) (by norm_num))
          tendsto_neg_atTop_atBot tendsto_id)
    have htend_hor : ∀ sgn : ℝ, |sgn| = 1 →
        Tendsto (fun R : ℝ => ∫ x in (1 / 2 : ℝ)..2, g₁ ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I))
          atTop (𝓝 0) := by
      intro sgn hsgn
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbound : ∀ᶠ R : ℝ in atTop,
          ‖∫ x in (1 / 2 : ℝ)..2, g₁ ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I)‖ ≤
            (2 * (Real.exp (2 * x₀ + 1) / (2 * Real.sqrt Real.pi) + ‖M₀‖ * Real.exp (1 / 4))) *
              Real.exp (-(R - |τ|) ^ 2 / 4) := by
        filter_upwards [eventually_ge_atTop (|τ| + 2)] with R hR
        have hR_pos : 0 < R := by linarith [abs_nonneg τ]
        have hR_sub : 2 ≤ R - |τ| := by linarith
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (1 / 2 : ℝ)) (b := 2)
          (f := fun x : ℝ => g₁ ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I))
          (C := (Real.exp (2 * x₀ + 1) / (2 * Real.sqrt Real.pi) + ‖M₀‖ * Real.exp (1 / 4)) *
            Real.exp (-(R - |τ|) ^ 2 / 4)) fun x hx => ?_
        · refine hle.trans ?_
          rw [show |(2 : ℝ) - 1 / 2| = 3 / 2 by norm_num]
          have hnn : 0 ≤ (Real.exp (2 * x₀ + 1) / (2 * Real.sqrt Real.pi) +
              ‖M₀‖ * Real.exp (1 / 4)) * Real.exp (-(R - |τ|) ^ 2 / 4) := by positivity
          nlinarith
        · rw [Set.uIoc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 2)] at hx
          have hx1 : 1 / 2 ≤ x := hx.1.le
          have hx2 : x ≤ 2 := hx.2
          have him_ge : R - |τ| ≤ |sgn * R + τ| := by
            have h1 : |sgn * R| = R := by rw [abs_mul, hsgn, one_mul, abs_of_pos hR_pos]
            have h2 := abs_sub_abs_le_abs_sub (sgn * R) (-τ)
            simp only [abs_neg, sub_neg_eq_add] at h2
            linarith
          have hden_ge1 : (1 : ℝ) ≤ ‖((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I) - s₀‖ := by
            have him : (((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I) - s₀).im = sgn * R + τ := by
              simp [s₀]
            calc (1 : ℝ) ≤ R - |τ| := by linarith
              _ ≤ |sgn * R + τ| := him_ge
              _ = |(((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I) - s₀).im| := by rw [him]
              _ ≤ ‖((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I) - s₀‖ := by
                rw [Complex.norm_eq_abs]; exact Complex.abs_im_le_abs _
          have hne : ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I) ≠ s₀ := by
            intro h; rw [h, sub_self, norm_zero] at hden_ge1; linarith
          dsimp only
          rw [show g₁ ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I) =
            (gaussM x₀ ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I) -
              phi ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I)) /
              (((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I) - s₀) by
              simp only [g₁, Function.update_of_ne hne], norm_div]
          have hdiv : ‖gaussM x₀ ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I) -
              phi ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I)‖ /
              ‖((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I) - s₀‖ ≤
              ‖gaussM x₀ ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I)‖ +
              ‖phi ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I)‖ :=
            (div_le_self (norm_nonneg _) hden_ge1).trans (norm_sub_le _ _)
          refine hdiv.trans ?_
          rw [norm_gaussM, hnorm_phi]
          have hsq1 : (R - |τ|) ^ 2 ≤ (sgn * R) ^ 2 := by
            have h1 : (sgn * R) ^ 2 = R ^ 2 := by
              rw [mul_pow, show sgn ^ 2 = 1 by nlinarith [_root_.sq_abs sgn], one_mul]
            rw [h1]
            nlinarith [abs_nonneg τ]
          have hsq2 : (R - |τ|) ^ 2 ≤ (sgn * R + τ) ^ 2 := by
            rw [← _root_.sq_abs (sgn * R + τ)]
            exact pow_le_pow_left₀ (by linarith) him_ge 2
          have hexp1 : Real.exp (x₀ * x + (x ^ 2 - (sgn * R) ^ 2) / 4) ≤
              Real.exp (2 * x₀ + 1) * Real.exp (-(R - |τ|) ^ 2 / 4) := by
            rw [← Real.exp_add]
            apply Real.exp_le_exp.mpr
            nlinarith
          have hexp2 : Real.exp (((x - 1) ^ 2 - (sgn * R + τ) ^ 2) / 4) ≤
              Real.exp (1 / 4 : ℝ) * Real.exp (-(R - |τ|) ^ 2 / 4) := by
            rw [← Real.exp_add]
            apply Real.exp_le_exp.mpr
            nlinarith
          have hden_pos : 0 < 2 * Real.sqrt Real.pi := by positivity
          have h1 : Real.exp (x₀ * x + (x ^ 2 - (sgn * R) ^ 2) / 4) / (2 * Real.sqrt Real.pi) ≤
              (Real.exp (2 * x₀ + 1) / (2 * Real.sqrt Real.pi)) * Real.exp (-(R - |τ|) ^ 2 / 4) := by
            rw [div_mul_eq_mul_div]
            exact div_le_div_of_nonneg_right hexp1 hden_pos.le
          have h2 : ‖M₀‖ * Real.exp (((x - 1) ^ 2 - (sgn * R + τ) ^ 2) / 4) ≤
              (‖M₀‖ * Real.exp (1 / 4)) * Real.exp (-(R - |τ|) ^ 2 / 4) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left hexp2 (norm_nonneg _)
          linarith
      have hzero : Tendsto (fun R : ℝ =>
          (2 * (Real.exp (2 * x₀ + 1) / (2 * Real.sqrt Real.pi) + ‖M₀‖ * Real.exp (1 / 4))) *
            Real.exp (-(R - |τ|) ^ 2 / 4)) atTop (𝓝 0) := by
        have hlin : Tendsto (fun R : ℝ => -(R - |τ|) ^ 2 / 4) atTop atBot := by
          have h1 : Tendsto (fun R : ℝ => R - |τ|) atTop atTop :=
            tendsto_id.atTop_add tendsto_const_nhds
          have h2 : Tendsto (fun R : ℝ => (R - |τ|) ^ 2) atTop atTop :=
            (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp h1
          exact (tendsto_neg_atTop_atBot.comp h2).atBot_div_const (by norm_num : (0 : ℝ) < 4)
        simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul
          (2 * (Real.exp (2 * x₀ + 1) / (2 * Real.sqrt Real.pi) + ‖M₀‖ * Real.exp (1 / 4)))
      exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound hzero
    have htend_R : Tendsto (fun R : ℝ =>
        I⁻¹ * ((∫ x in (1 / 2 : ℝ)..2, g₁ ((x : ℂ) + (R : ℂ) * I)) -
          (∫ x in (1 / 2 : ℝ)..2, g₁ ((x : ℂ) + ((-R : ℝ) : ℂ) * I))))
        atTop (𝓝 0) := by
      have hneg := htend_hor (-1) (by norm_num)
      have hpos := htend_hor 1 (by norm_num)
      simp only [neg_one_mul, one_mul] at hneg hpos
      simpa using (hpos.sub hneg).const_mul I⁻¹
    have htend_L0 : Tendsto (fun R : ℝ =>
        (∫ t in (-R)..R, g₁ ((2 : ℂ) + (t : ℂ) * I)) -
          (∫ t in (-R)..R, g₁ ((1 / 2 : ℂ) + (t : ℂ) * I)))
        atTop (𝓝 0) := by
      refine htend_R.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      exact (hrect R hR).symm
    exact sub_eq_zero.mp (tendsto_nhds_unique htend_L htend_L0)
  -- Now bound the two pieces!
  have hgauss_int : ∫ t : ℝ, Real.exp (-(1 / 4 : ℝ) * t ^ 2) = 2 * Real.sqrt Real.pi := by
    rw [integral_gaussian (1 / 4 : ℝ)]
    have h1 : Real.pi / (1 / 4 : ℝ) = 4 * Real.pi := by ring
    rw [h1, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hgauss_shift : ∫ t : ℝ, Real.exp (-(1 / 4 : ℝ) * (t + τ) ^ 2) = 2 * Real.sqrt Real.pi := by
    rw [MeasureTheory.integral_add_right_eq_self (fun t : ℝ => Real.exp (-(1 / 4 : ℝ) * t ^ 2)) τ]
    exact hgauss_int
  have hbound_phi : ‖∫ t : ℝ, phi ((2 : ℂ) + (t : ℂ) * I) / (((2 : ℂ) + (t : ℂ) * I) - s₀)‖ ≤
      ‖M₀‖ * Real.exp (1 / 4) * (2 * Real.sqrt Real.pi) := by
    calc ‖∫ t : ℝ, phi ((2 : ℂ) + (t : ℂ) * I) / (((2 : ℂ) + (t : ℂ) * I) - s₀)‖
        ≤ ∫ t : ℝ, ‖phi ((2 : ℂ) + (t : ℂ) * I) / (((2 : ℂ) + (t : ℂ) * I) - s₀)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t : ℝ, (‖M₀‖ * Real.exp (1 / 4)) * Real.exp (-(1 / 4 : ℝ) * (t + τ) ^ 2) := by
          refine integral_mono hphi_int_2.norm
            (((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).comp_add_right τ).const_mul _)
            fun t => ?_
          have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
          rw [norm_div, h2, hnorm_phi]
          have hden_ge1 : (1 : ℝ) ≤ ‖((2 : ℂ) + (t : ℂ) * I) - s₀‖ := by
            have hre : (((2 : ℂ) + (t : ℂ) * I) - s₀).re = 1 := by simp [s₀]; ring
            calc (1 : ℝ) = |(((2 : ℂ) + (t : ℂ) * I) - s₀).re| := by rw [hre]; norm_num
              _ ≤ ‖((2 : ℂ) + (t : ℂ) * I) - s₀‖ := by
                  rw [Complex.norm_eq_abs]; exact Complex.abs_re_le_abs _
          have hdiv : ‖M₀‖ * Real.exp (((2 - 1 : ℝ) ^ 2 - (t + τ) ^ 2) / 4) /
              ‖((2 : ℝ) : ℂ) + (t : ℂ) * I - s₀‖ ≤
              ‖M₀‖ * Real.exp (((2 - 1 : ℝ) ^ 2 - (t + τ) ^ 2) / 4) :=
            div_le_self (by positivity) (by rw [← h2]; exact hden_ge1)
          refine hdiv.trans ?_
          have hexp : ((2 - 1 : ℝ) ^ 2 - (t + τ) ^ 2) / 4 =
              (1 / 4 : ℝ) + (-(1 / 4 : ℝ) * (t + τ) ^ 2) := by ring
          rw [hexp, Real.exp_add, mul_assoc]
      _ = ‖M₀‖ * Real.exp (1 / 4) * (2 * Real.sqrt Real.pi) := by
          rw [MeasureTheory.integral_mul_left, hgauss_shift]
  have hbound_g₁ : ‖∫ t : ℝ, g₁ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
      2 * Real.exp (x₀ / 2 + 1 / 16) + 2 * ‖M₀‖ * Real.exp (1 / 16) * (2 * Real.sqrt Real.pi) := by
    have hg₁_half_int : Integrable (fun t : ℝ => g₁ ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
      simpa using hg₁_int (1 / 2) (by norm_num)
    have hdom_int : Integrable (fun t : ℝ =>
        (2 * Real.exp (x₀ / 2 + 1 / 16) / (2 * Real.sqrt Real.pi)) *
          Real.exp (-(1 / 4 : ℝ) * t ^ 2) +
        (2 * ‖M₀‖ * Real.exp (1 / 16)) * Real.exp (-(1 / 4 : ℝ) * (t + τ) ^ 2)) :=
      ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _).add
        (((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).comp_add_right τ).const_mul _)
    calc ‖∫ t : ℝ, g₁ ((1 / 2 : ℂ) + (t : ℂ) * I)‖
        ≤ ∫ t : ℝ, ‖g₁ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t : ℝ, ((2 * Real.exp (x₀ / 2 + 1 / 16) / (2 * Real.sqrt Real.pi)) *
            Real.exp (-(1 / 4 : ℝ) * t ^ 2) +
          (2 * ‖M₀‖ * Real.exp (1 / 16)) * Real.exp (-(1 / 4 : ℝ) * (t + τ) ^ 2)) := by
          refine integral_mono hg₁_half_int.norm hdom_int fun t => ?_
          have hne : ((1 / 2 : ℂ) + (t : ℂ) * I) ≠ s₀ := by
            intro h; have := congrArg Complex.re h; simp [s₀] at this
          have hden_ge : (1 / 2 : ℝ) ≤ ‖((1 / 2 : ℂ) + (t : ℂ) * I) - s₀‖ := by
            have hre : (((1 / 2 : ℂ) + (t : ℂ) * I) - s₀).re = -(1 / 2) := by
              simp [s₀]; norm_num
            calc (1 / 2 : ℝ) = |(((1 / 2 : ℂ) + (t : ℂ) * I) - s₀).re| := by
                  rw [hre, abs_neg, _root_.abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
              _ ≤ ‖((1 / 2 : ℂ) + (t : ℂ) * I) - s₀‖ := by
                  rw [Complex.norm_eq_abs]; exact Complex.abs_re_le_abs _
          rw [show g₁ ((1 / 2 : ℂ) + (t : ℂ) * I) =
            (gaussM x₀ ((1 / 2 : ℂ) + (t : ℂ) * I) - phi ((1 / 2 : ℂ) + (t : ℂ) * I)) /
              (((1 / 2 : ℂ) + (t : ℂ) * I) - s₀) by dsimp only [g₁]; rw [Function.update_of_ne hne],
            norm_div]
          have h1 := div_le_div₀ (by positivity : (0 : ℝ) ≤ _)
            (norm_sub_le (gaussM x₀ ((1 / 2 : ℂ) + (t : ℂ) * I))
              (phi ((1 / 2 : ℂ) + (t : ℂ) * I))) (by norm_num : (0 : ℝ) < 1 / 2) hden_ge
          refine h1.trans ?_
          have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
          rw [h12, norm_gaussM, hnorm_phi]
          have ha : Real.exp (x₀ * (1 / 2 : ℝ) + ((1 / 2 : ℝ) ^ 2 - t ^ 2) / 4) =
              Real.exp (x₀ / 2 + 1 / 16) * Real.exp (-(1 / 4 : ℝ) * t ^ 2) := by
            rw [← Real.exp_add]; congr 1; ring
          have hb : Real.exp (((1 / 2 - 1 : ℝ) ^ 2 - (t + τ) ^ 2) / 4) =
              Real.exp (1 / 16 : ℝ) * Real.exp (-(1 / 4 : ℝ) * (t + τ) ^ 2) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [ha, hb]
          apply le_of_eq; ring
      _ = 2 * Real.exp (x₀ / 2 + 1 / 16) +
            2 * ‖M₀‖ * Real.exp (1 / 16) * (2 * Real.sqrt Real.pi) := by
          rw [integral_add
            ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _)
            (((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).comp_add_right τ).const_mul _),
            MeasureTheory.integral_mul_left, MeasureTheory.integral_mul_left, hgauss_int, hgauss_shift]
          have hne : 2 * Real.sqrt Real.pi ≠ 0 := (by positivity : (0 : ℝ) < 2 * Real.sqrt Real.pi).ne'
          field_simp [hne]
  -- Combine `hbound_phi` and `hbound_g₁`
  have hmain : ‖∫ t : ℝ, gaussM x₀ ((2 : ℂ) + (t : ℂ) * I) /
      (((2 : ℂ) + (t : ℂ) * I) + (τ : ℂ) * I - 1)‖ ≤
      2 * Real.exp (x₀ / 2 + 1 / 16) +
        (‖M₀‖ * Real.exp (1 / 4) + 2 * ‖M₀‖ * Real.exp (1 / 16)) * (2 * Real.sqrt Real.pi) := by
    simp_rw [hsplit_fn]
    rw [integral_add (by simpa using hg₁_int 2 (by norm_num)) hphi_int_2, hshift_eq]
    calc ‖(∫ t : ℝ, g₁ ((1 / 2 : ℂ) + (t : ℂ) * I)) +
            ∫ t : ℝ, phi ((2 : ℂ) + (t : ℂ) * I) / (((2 : ℂ) + (t : ℂ) * I) - s₀)‖
        ≤ ‖∫ t : ℝ, g₁ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ +
            ‖∫ t : ℝ, phi ((2 : ℂ) + (t : ℂ) * I) / (((2 : ℂ) + (t : ℂ) * I) - s₀)‖ :=
          norm_add_le _ _
      _ ≤ _ := by linarith [hbound_g₁, hbound_phi]
  refine hmain.trans ?_
  have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he14 : Real.exp (1 / 4 : ℝ) ≤ 3 :=
    le_trans (Real.exp_le_exp.mpr (by norm_num)) he1.le
  have he116 : Real.exp (1 / 16 : ℝ) ≤ 3 :=
    le_trans (Real.exp_le_exp.mpr (by norm_num)) he1.le
  have hM₀_mul : ‖M₀‖ * (2 * Real.sqrt Real.pi) =
      Real.exp x₀ * Real.exp (1 / 4) * Real.exp (-τ ^ 2 / 4) := by
    rw [hnorm_M₀]
    have hne : 2 * Real.sqrt Real.pi ≠ 0 := (by positivity : (0 : ℝ) < 2 * Real.sqrt Real.pi).ne'
    rw [div_mul_cancel₀ _ hne, show x₀ + (1 - τ ^ 2) / 4 = x₀ + 1 / 4 + (-τ ^ 2 / 4) by ring,
      Real.exp_add, Real.exp_add]
  have hterm1 : 2 * Real.exp (x₀ / 2 + 1 / 16) ≤ 12 * Real.exp (x₀ / 2) := by
    rw [Real.exp_add]
    nlinarith [Real.exp_pos (x₀ / 2)]
  have hterm2 : (‖M₀‖ * Real.exp (1 / 4) + 2 * ‖M₀‖ * Real.exp (1 / 16)) * (2 * Real.sqrt Real.pi) ≤
      12 * Real.exp x₀ * Real.exp (-τ ^ 2 / 4) := by
    have hfactor : (‖M₀‖ * Real.exp (1 / 4) + 2 * ‖M₀‖ * Real.exp (1 / 16)) * (2 * Real.sqrt Real.pi) =
        (Real.exp (1 / 4) + 2 * Real.exp (1 / 16)) * (‖M₀‖ * (2 * Real.sqrt Real.pi)) := by ring
    rw [hfactor, hM₀_mul]
    have hcoeff : (Real.exp (1 / 4 : ℝ) + 2 * Real.exp (1 / 16 : ℝ)) * Real.exp (1 / 4 : ℝ) ≤ 12 := by
      have h14 : Real.exp (1 / 4 : ℝ) ≤ 2 := by
        have hsq : Real.exp (1 / 4 : ℝ) ^ 4 < 3 := by
          rw [← Real.exp_nat_mul]; norm_num; exact he1
        by_contra h
        push_neg at h
        have hpow : (2 : ℝ) ^ 4 < Real.exp (1 / 4 : ℝ) ^ 4 :=
          pow_lt_pow_left₀ h (by norm_num) (by norm_num)
        linarith
      have h116 : Real.exp (1 / 16 : ℝ) ≤ 2 :=
        le_trans (Real.exp_le_exp.mpr (by norm_num)) h14
      have hsum : Real.exp (1 / 4 : ℝ) + 2 * Real.exp (1 / 16 : ℝ) ≤ 6 := by linarith
      exact (mul_le_mul hsum h14 (Real.exp_pos _).le (by norm_num)).trans (by norm_num)
    have hnn : 0 ≤ Real.exp x₀ * Real.exp (-τ ^ 2 / 4) := by positivity
    calc (Real.exp (1 / 4) + 2 * Real.exp (1 / 16)) *
            (Real.exp x₀ * Real.exp (1 / 4) * Real.exp (-τ ^ 2 / 4))
        = ((Real.exp (1 / 4) + 2 * Real.exp (1 / 16)) * Real.exp (1 / 4)) *
            (Real.exp x₀ * Real.exp (-τ ^ 2 / 4)) := by ring
      _ ≤ 12 * (Real.exp x₀ * Real.exp (-τ ^ 2 / 4)) := mul_le_mul_of_nonneg_right hcoeff hnn
      _ = 12 * Real.exp x₀ * Real.exp (-τ ^ 2 / 4) := by ring
  linarith

private lemma norm_gauss_zetaH_tail_le (x₀ τ T : ℝ) (hT : 0 ≤ T) :
    ‖(∫ t : ℝ, gaussM x₀ ((2 : ℂ) + (t : ℂ) * I) * zetaH (((2 : ℂ) + (t : ℂ) * I) + (τ : ℂ) * I)) -
      (∫ t in (-T)..T, gaussM x₀ ((2 : ℂ) + (t : ℂ) * I) *
        zetaH (((2 : ℂ) + (t : ℂ) * I) + (τ : ℂ) * I))‖ ≤
      ((∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2) + 1) *
        Real.exp (2 * x₀ + 1 - T ^ 2 / 8) * (4 * Real.sqrt Real.pi) := by
  set L2 : ℝ := ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2
  have hL2_nn : 0 ≤ L2 := tsum_nonneg fun n =>
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg (sq_nonneg _)
  set G : ℂ → ℂ := fun s => gaussM x₀ s * zetaH (s + (τ : ℂ) * I)
  have hG2_int : Integrable (fun t : ℝ => G ((2 : ℂ) + (t : ℂ) * I)) := by
    refine ((integrable_gaussM_vertical x₀ 2).norm.const_mul (L2 + 1)).mono' ?_
      (ae_of_all _ fun t => ?_)
    · have hcont : Continuous (fun t : ℝ => G ((2 : ℂ) + (t : ℂ) * I)) := by
        refine ((differentiable_gaussM x₀).continuous.comp
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).mul ?_
        have hw_cont : Continuous (fun t : ℝ => ((2 : ℂ) + (t : ℂ) * I) + (τ : ℂ) * I) :=
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).add continuous_const
        exact continuous_iff_continuousAt.mpr fun t =>
          (differentiableAt_zetaH (zetaPhi_ne_zero_of_one_le_re (by simp))).continuousAt.comp
            hw_cont.continuousAt
      exact hcont.aestronglyMeasurable
    · simp only [G, norm_mul]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (norm_zetaH_re_two_le (by simp)) (norm_nonneg _)
  rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  have hdiff_eq : (∫ t : ℝ, G ((2 : ℂ) + (t : ℂ) * I)) -
      (∫ t in Set.Ioc (-T) T, G ((2 : ℂ) + (t : ℂ) * I)) =
      ∫ t in (Set.Ioc (-T) T)ᶜ, G ((2 : ℂ) + (t : ℂ) * I) := by
    have hadd := integral_add_compl (s := Set.Ioc (-T) T) measurableSet_Ioc hG2_int
    exact (eq_sub_of_add_eq' hadd).symm
  rw [hdiff_eq]
  have hdom_int : Integrable (fun t : ℝ =>
      ((L2 + 1) * Real.exp (2 * x₀ + 1 - T ^ 2 / 8)) * Real.exp (-(1 / 8 : ℝ) * t ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 8)).const_mul _
  calc ‖∫ t in (Set.Ioc (-T) T)ᶜ, G ((2 : ℂ) + (t : ℂ) * I)‖
      ≤ ∫ t in (Set.Ioc (-T) T)ᶜ, ‖G ((2 : ℂ) + (t : ℂ) * I)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t in (Set.Ioc (-T) T)ᶜ,
          ((L2 + 1) * Real.exp (2 * x₀ + 1 - T ^ 2 / 8)) * Real.exp (-(1 / 8 : ℝ) * t ^ 2) := by
        refine setIntegral_mono_on hG2_int.norm.integrableOn hdom_int.integrableOn
          measurableSet_Ioc.compl fun t ht => ?_
        have htsq : T ^ 2 ≤ t ^ 2 := by
          simp only [Set.mem_compl_iff, Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
          rcases ht with h1 | h2 <;> nlinarith
        simp only [G, norm_mul]
        have hgm : ‖gaussM x₀ ((2 : ℂ) + (t : ℂ) * I)‖ =
            Real.exp (x₀ * 2 + (2 ^ 2 - t ^ 2) / 4) / (2 * Real.sqrt Real.pi) := by
          rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, norm_gaussM]
        rw [hgm]
        have hH2 : ‖zetaH (((2 : ℂ) + (t : ℂ) * I) + (τ : ℂ) * I)‖ ≤ L2 + 1 :=
          norm_zetaH_re_two_le (by simp)
        have hden_ge1 : (1 : ℝ) ≤ 2 * Real.sqrt Real.pi := by
          have : (1 : ℝ) ≤ Real.sqrt Real.pi := by
            rw [Real.le_sqrt (by norm_num) Real.pi_pos.le]; linarith [Real.pi_gt_three]
          linarith
        have hexp : Real.exp (x₀ * 2 + (2 ^ 2 - t ^ 2) / 4) ≤
            Real.exp (2 * x₀ + 1 - T ^ 2 / 8) * Real.exp (-(1 / 8 : ℝ) * t ^ 2) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          nlinarith
        have hdiv : Real.exp (x₀ * 2 + (2 ^ 2 - t ^ 2) / 4) / (2 * Real.sqrt Real.pi) ≤
            Real.exp (2 * x₀ + 1 - T ^ 2 / 8) * Real.exp (-(1 / 8 : ℝ) * t ^ 2) :=
          (div_le_self (Real.exp_pos _).le hden_ge1).trans hexp
        calc Real.exp (x₀ * 2 + (2 ^ 2 - t ^ 2) / 4) / (2 * Real.sqrt Real.pi) *
              ‖zetaH (((2 : ℂ) + (t : ℂ) * I) + (τ : ℂ) * I)‖
            ≤ (Real.exp (2 * x₀ + 1 - T ^ 2 / 8) * Real.exp (-(1 / 8 : ℝ) * t ^ 2)) * (L2 + 1) :=
              mul_le_mul hdiv hH2 (norm_nonneg _) (by positivity)
          _ = ((L2 + 1) * Real.exp (2 * x₀ + 1 - T ^ 2 / 8)) * Real.exp (-(1 / 8 : ℝ) * t ^ 2) := by
              ring
    _ ≤ ∫ t : ℝ, ((L2 + 1) * Real.exp (2 * x₀ + 1 - T ^ 2 / 8)) * Real.exp (-(1 / 8 : ℝ) * t ^ 2) :=
        setIntegral_le_integral hdom_int (ae_of_all _ fun _ => by positivity)
    _ ≤ (L2 + 1) * Real.exp (2 * x₀ + 1 - T ^ 2 / 8) * (4 * Real.sqrt Real.pi) := by
        rw [MeasureTheory.integral_mul_left, integral_gaussian (1 / 8 : ℝ)]
        have hsq8 : Real.sqrt (Real.pi / (1 / 8 : ℝ)) ≤ 4 * Real.sqrt Real.pi := by
          rw [show Real.pi / (1 / 8 : ℝ) = 8 * Real.pi by ring,
            Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8)]
          have : Real.sqrt 8 ≤ 4 := by
            rw [Real.sqrt_le_left (by norm_num)]; norm_num
          exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
        exact mul_le_mul_of_nonneg_left hsq8 (by positivity)

set_option maxHeartbeats 2400000 in
private lemma gauss_vonMangoldt_twist_bound :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ k : ℕ,
      ∀ (P T τ : ℝ),
        10 ≤ P → 10 ≤ T → P ≤ T → |τ| ≤ 2 * T →
        ‖∑' n : ℕ,
            (ArithmeticFunction.vonMangoldt n : ℂ) *
              (Real.exp (-((Real.log (n : ℝ) - Real.log (Real.sqrt 2 * P)) ^ 2)) : ℂ) *
              (n : ℂ) ^ (-(τ : ℂ) * I)‖ ≤
          C * P * Real.exp (-τ ^ 2 / 4) +
          C * P *
            Real.exp (-c * Real.log P /
              ((Real.log T) ^ ((2 : ℝ) / 3) * (Real.log (Real.log T)) ^ ((1 : ℝ) / 3))) *
            (Real.log T) ^ k := by
  obtain ⟨δ₀, M₀, hδ₀_pos, hδ₀_le, hM₀_pos, hcompact⟩ := zetaH_compact_strip
  obtain ⟨c_vk, C_vk, hc_vk_pos, hC_vk_pos, k_vk, hVK⟩ := vk_zero_free
  -- Choose `c = min (δ₀ / 4) (c_vk / 4)` and `k = k_vk`
  -- Wait: for `T ≥ 10`, `D(3T) = (log(3T))^(2/3) * (log log (3T))^(1/3) ≤ 4 * D(T)`.
  -- So `c := min (min (δ₀ / 4) (c_vk / 4)) (1 / 4)` guarantees `1 - c / D(T) ≥ max (1 - δ₀) (1 - c_vk / D(3T))`!
  set c : ℝ := min (min (δ₀ / 4) (c_vk / 4)) (1 / 4) with hc_def
  have hc_pos : 0 < c := lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
  have hc_le_delta : c ≤ δ₀ / 4 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hc_le_vk : c ≤ c_vk / 4 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hc_le_quarter : c ≤ 1 / 4 := min_le_right _ _
  -- Sum of `Λ(n) / n^2`
  set L2 : ℝ := ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2
  have hL2_nn : 0 ≤ L2 := tsum_nonneg fun n => by
    exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (sq_nonneg _)
  -- Choose a generous explicit constant `C`
  set C0 : ℝ := M₀ + C_vk * (3 : ℝ) ^ k_vk + 1
  have hC0_pos : 0 < C0 := by positivity
  set C : ℝ := 100 * (C0 + L2 + 1)
  refine ⟨c, C, hc_pos, by positivity, k_vk, ?_⟩
  intro P T τ hP10 hT10 hPT hτ_le
  set x₀ : ℝ := Real.log (Real.sqrt 2 * P)
  have hPpos : 0 < P := by linarith
  have hTpos : 0 < T := by linarith
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hexp_x₀ : Real.exp x₀ = Real.sqrt 2 * P := Real.exp_log (mul_pos hsq2_pos hPpos)
  have hx₀_nn : 0 ≤ x₀ := Real.log_nonneg (by
    have hsq2 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    nlinarith)
  have hlogT_ge2 : (2 : ℝ) < Real.log T := by
    have he2 : Real.exp 2 < 10 := by
      have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 : ℝ)]
    rw [← Real.log_exp 2]
    exact Real.log_lt_log (Real.exp_pos 2) (lt_of_lt_of_le he2 hT10)
  have hlogT_pos : 0 < Real.log T := by linarith
  have hloglogT_pos : 0 < Real.log (Real.log T) := Real.log_pos (by linarith)
  have hloglogT_gt : (1 / 2 : ℝ) < Real.log (Real.log T) :=
    lt_trans (by linarith [Real.log_two_gt_d9]) (Real.log_lt_log (by norm_num) hlogT_ge2)
  set D_T : ℝ := Real.log T ^ ((2 : ℝ) / 3) * Real.log (Real.log T) ^ ((1 : ℝ) / 3)
  have hD_T_pos : 0 < D_T := by positivity
  have hD_T_ge1 : (1 : ℝ) ≤ D_T := by
    have hcube : D_T ^ 3 = Real.log T ^ 2 * Real.log (Real.log T) := by
      dsimp only [D_T]
      rw [mul_pow, ← Real.rpow_natCast (Real.log T ^ ((2 : ℝ) / 3)) 3,
        ← Real.rpow_natCast (Real.log (Real.log T) ^ ((1 : ℝ) / 3)) 3,
        ← Real.rpow_mul hlogT_pos.le, ← Real.rpow_mul hloglogT_pos.le]
      norm_num
    have hgt1 : (1 : ℝ) < D_T ^ 3 := by rw [hcube]; nlinarith
    nlinarith [sq_nonneg (D_T - 1)]
  -- Step 1: Fubini at `Re s = 2`
  have hfubini :
      (∑' n : ℕ,
          (ArithmeticFunction.vonMangoldt n : ℂ) *
            (Real.exp (-((Real.log (n : ℝ) - x₀) ^ 2)) : ℂ) *
            (n : ℂ) ^ (-(τ : ℂ) * I)) =
        ∫ t : ℝ, gaussM x₀ ((2 : ℂ) + (t : ℂ) * I) *
          (-(deriv riemannZeta ((2 : ℂ) + ((t + τ : ℝ) : ℂ) * I) /
            riemannZeta ((2 : ℂ) + ((t + τ : ℝ) : ℂ) * I))) := by
    let F : ℕ → ℝ → ℂ := fun n t =>
      if n = 0 then 0 else
        (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-(τ : ℂ) * I) *
          (gaussM x₀ ((2 : ℂ) + (t : ℂ) * I) * (n : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * I)))
    have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) volume := by
      intro n
      by_cases hn : n = 0
      · simp only [F, hn, ↓reduceIte]; exact aestronglyMeasurable_const
      · simp only [F, hn, ↓reduceIte]
        have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast hn
        have hcont : Continuous (fun t : ℝ =>
            gaussM x₀ ((2 : ℂ) + (t : ℂ) * I) * (n : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * I))) := by
          refine ((differentiable_gaussM x₀).continuous.comp
            (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).mul ?_
          have hcp : (fun t : ℝ => (n : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * I))) =
              fun t : ℝ => Complex.exp (Complex.log (n : ℂ) * (-((2 : ℂ) + (t : ℂ) * I))) := by
            funext t; exact Complex.cpow_def_of_ne_zero hn_ne _
          rw [hcp]
          exact Complex.continuous_exp.comp
            (continuous_const.mul (continuous_const.add
              (Complex.continuous_ofReal.mul continuous_const)).neg)
        exact (continuous_const.mul hcont).aestronglyMeasurable
    have hF_norm_int : ∀ n : ℕ,
        ∫⁻ t : ℝ, ‖F n t‖ₑ ≤
          ENNReal.ofReal (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2) *
            ∫⁻ t : ℝ, ‖gaussM x₀ ((2 : ℂ) + (t : ℂ) * I)‖ₑ := by
      intro n
      by_cases hn : n = 0
      · simp [F, hn]
      · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
        have heq : ∀ t : ℝ, ‖F n t‖ₑ =
            ENNReal.ofReal (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2) *
              ‖gaussM x₀ ((2 : ℂ) + (t : ℂ) * I)‖ₑ := by
          intro t
          simp only [F, hn, ↓reduceIte]
          have h1 : ‖(n : ℂ) ^ (-(τ : ℂ) * I)‖ = 1 := by
            rw [Complex.norm_natCast_cpow_of_pos hn_pos]; simp
          have h2 : ‖(n : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * I))‖ = ((n : ℝ) ^ 2)⁻¹ := by
            rw [Complex.norm_natCast_cpow_of_pos hn_pos]
            simp only [Complex.neg_re, Complex.add_re, Complex.re_ofNat, Complex.mul_re,
              Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
              mul_one, sub_self, add_zero, Real.rpow_neg (Nat.cast_nonneg n), Real.rpow_two]
          have hnorm : ‖(ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-(τ : ℂ) * I) *
              (gaussM x₀ ((2 : ℂ) + (t : ℂ) * I) * (n : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * I)))‖ =
              (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2) *
                ‖gaussM x₀ ((2 : ℂ) + (t : ℂ) * I)‖ := by
            rw [norm_mul, norm_mul, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, h1, h2]
            ring
          rw [← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm, hnorm,
            ENNReal.ofReal_mul (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (sq_nonneg _))]
        simp_rw [heq]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have htsum_ne_top : (∑' n : ℕ, ∫⁻ t : ℝ, ‖F n t‖ₑ) ≠ ⊤ := by
      have hle : (∑' n : ℕ, ∫⁻ t : ℝ, ‖F n t‖ₑ) ≤
          (∑' n : ℕ, ENNReal.ofReal (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2)) *
            ∫⁻ t : ℝ, ‖gaussM x₀ ((2 : ℂ) + (t : ℂ) * I)‖ₑ := by
        rw [← ENNReal.tsum_mul_right]
        exact ENNReal.tsum_le_tsum hF_norm_int
      have h1 : (∑' n : ℕ, ENNReal.ofReal (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2)) ≠ ⊤ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg
          (fun n => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (sq_nonneg _))
          summable_vonMangoldt_div_sq]
        exact ENNReal.ofReal_ne_top
      have h2 : (∫⁻ t : ℝ, ‖gaussM x₀ ((2 : ℂ) + (t : ℂ) * I)‖ₑ) ≠ ⊤ :=
        (integrable_gaussM_vertical x₀ 2).2.ne
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top h1 h2) hle
    have hint_tsum := MeasureTheory.integral_tsum hF_meas htsum_ne_top
    have hlhs : (∑' n : ℕ, ∫ t : ℝ, F n t) =
        ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) *
          (Real.exp (-((Real.log (n : ℝ) - x₀) ^ 2)) : ℂ) * (n : ℂ) ^ (-(τ : ℂ) * I) := by
      congr 1; funext n
      by_cases hn : n = 0
      · subst hn; simp [F]
      · simp only [F, hn, ↓reduceIte]
        rw [MeasureTheory.integral_mul_left, integral_gaussM_mul_cpow x₀ (Nat.pos_of_ne_zero hn)]
        ring
    have hrhs : (∫ t : ℝ, ∑' n : ℕ, F n t) =
        ∫ t : ℝ, gaussM x₀ ((2 : ℂ) + (t : ℂ) * I) *
          (-(deriv riemannZeta ((2 : ℂ) + ((t + τ : ℝ) : ℂ) * I) /
            riemannZeta ((2 : ℂ) + ((t + τ : ℝ) : ℂ) * I))) := by
      congr 1; funext t
      have hs : 1 < ((2 : ℂ) + ((t + τ : ℝ) : ℂ) * I).re := by simp
      rw [← LSeries_vonMangoldt_eq_neg_logDeriv hs]
      unfold LSeries
      rw [← tsum_mul_left]
      congr 1; funext n
      unfold LSeries.term
      by_cases hn : n = 0
      · simp [F, hn]
      · simp only [F, hn, ↓reduceIte]
        have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast hn
        have hexp : (n : ℂ) ^ (-((2 : ℂ) + ((t + τ : ℝ) : ℂ) * I)) =
            (n : ℂ) ^ (-(τ : ℂ) * I) * (n : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * I)) := by
          rw [← Complex.cpow_add _ _ hn_ne]
          congr 1; push_cast; ring
        rw [div_eq_mul_inv, ← Complex.cpow_neg, hexp]
        ring
    rw [← hlhs, ← hrhs, hint_tsum]
  -- Step 2: Split `-ζ'/ζ(s + iτ) = zetaH(s + iτ) + 1/(s + iτ - 1)` on `Re s = 2`
  have hsplit_int :
      (∫ t : ℝ, gaussM x₀ ((2 : ℂ) + (t : ℂ) * I) *
          (-(deriv riemannZeta ((2 : ℂ) + ((t + τ : ℝ) : ℂ) * I) /
            riemannZeta ((2 : ℂ) + ((t + τ : ℝ) : ℂ) * I)))) =
        (∫ t : ℝ, gaussM x₀ ((2 : ℂ) + (t : ℂ) * I) *
            zetaH ((2 : ℂ) + ((t + τ : ℝ) : ℂ) * I)) +
        (∫ t : ℝ, gaussM x₀ ((2 : ℂ) + (t : ℂ) * I) /
            (((2 : ℂ) + (t : ℂ) * I) + (τ : ℂ) * I - 1)) := by
    have hfun : ∀ t : ℝ,
        gaussM x₀ ((2 : ℂ) + (t : ℂ) * I) *
          (-(deriv riemannZeta ((2 : ℂ) + ((t + τ : ℝ) : ℂ) * I) /
            riemannZeta ((2 : ℂ) + ((t + τ : ℝ) : ℂ) * I))) =
        gaussM x₀ ((2 : ℂ) + (t : ℂ) * I) *
            zetaH ((2 : ℂ) + ((t + τ : ℝ) : ℂ) * I) +
          gaussM x₀ ((2 : ℂ) + (t : ℂ) * I) /
            (((2 : ℂ) + (t : ℂ) * I) + (τ : ℂ) * I - 1) := by
      intro t
      set w : ℂ := (2 : ℂ) + ((t + τ : ℝ) : ℂ) * I
      have hw1 : w ≠ 1 := by intro h; have := congrArg Complex.re h; simp [w] at this
      have hζ : riemannZeta w ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by simp [w])
      have hH := zetaH_eq_of_ne_one hw1 hζ
      have hw_eq : ((2 : ℂ) + (t : ℂ) * I) + (τ : ℂ) * I - 1 = w - 1 := by
        simp [w]; ring
      rw [hw_eq, hH]
      ring
    simp_rw [hfun]
    have hint_pole : Integrable (fun t : ℝ =>
        gaussM x₀ ((2 : ℂ) + (t : ℂ) * I) /
          (((2 : ℂ) + (t : ℂ) * I) + (τ : ℂ) * I - 1)) := by
      refine (integrable_gaussM_vertical x₀ 2).norm.mono' ?_ (ae_of_all _ fun t => ?_)
      · refine (((differentiable_gaussM x₀).continuous.comp
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).div
          (((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).add
            continuous_const).sub continuous_const) fun t => ?_).aestronglyMeasurable
        intro h; have := congrArg Complex.re h; simp at this; norm_num at this
      · rw [norm_div]
        have hden : (1 : ℝ) ≤ ‖((2 : ℂ) + (t : ℂ) * I) + (τ : ℂ) * I - 1‖ := by
          have hre : (((2 : ℂ) + (t : ℂ) * I) + (τ : ℂ) * I - 1).re = 1 := by simp; ring
          calc (1 : ℝ) = |(((2 : ℂ) + (t : ℂ) * I) + (τ : ℂ) * I - 1).re| := by rw [hre]; norm_num
            _ ≤ _ := by rw [Complex.norm_eq_abs]; exact Complex.abs_re_le_abs _
        exact div_le_self (norm_nonneg _) hden
    have hint_H : Integrable (fun t : ℝ =>
        gaussM x₀ ((2 : ℂ) + (t : ℂ) * I) *
          zetaH ((2 : ℂ) + ((t + τ : ℝ) : ℂ) * I)) := by
      refine ((integrable_gaussM_vertical x₀ 2).norm.const_mul (L2 + 1)).mono' ?_
        (ae_of_all _ fun t => ?_)
      · have hcont : Continuous (fun t : ℝ =>
            gaussM x₀ ((2 : ℂ) + (t : ℂ) * I) *
              zetaH ((2 : ℂ) + ((t + τ : ℝ) : ℂ) * I)) := by
          refine ((differentiable_gaussM x₀).continuous.comp
            (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).mul ?_
          have hw_cont : Continuous (fun t : ℝ => (2 : ℂ) + ((t + τ : ℝ) : ℂ) * I) :=
            continuous_const.add ((Complex.continuous_ofReal.comp
              (continuous_id.add continuous_const)).mul continuous_const)
          exact continuous_iff_continuousAt.mpr fun t =>
            (differentiableAt_zetaH (zetaPhi_ne_zero_of_one_le_re (by simp))).continuousAt.comp
              hw_cont.continuousAt
        exact hcont.aestronglyMeasurable
      · rw [norm_mul, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact norm_zetaH_re_two_le (by simp)
    exact integral_add hint_H hint_pole
  -- Step 3: Bound `∫_{-∞}^{∞} gaussM(2+it) * zetaH(2+i(t+τ)) dt` by splitting `|t| ≤ T` and `|t| > T`
  set σ₀ : ℝ := 1 - c / D_T
  have hσ₀_lt1 : σ₀ < 1 := by
    have : 0 < c / D_T := div_pos hc_pos hD_T_pos
    dsimp only [σ₀]; linarith
  have hσ₀_gt_half : 1 / 2 < σ₀ := by
    have : c / D_T ≤ 1 / 4 := (div_le_self hc_pos.le hD_T_ge1).trans hc_le_quarter
    dsimp only [σ₀]; linarith
  have hσ₀_ge_compact : 1 - δ₀ ≤ σ₀ := by
    have : c / D_T ≤ δ₀ := (div_le_self hc_pos.le hD_T_ge1).trans (by linarith)
    dsimp only [σ₀]; linarith
  -- VK bound on `w = s + iτ` for `σ₀ ≤ s.re ≤ 2` and `|s.im| ≤ T` (so `|w.im| ≤ 3T`)
  have hrect_zetaH : ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ 2 → |s.im| ≤ T →
      zetaPhi (s + (τ : ℂ) * I) ≠ 0 ∧
        ‖zetaH (s + (τ : ℂ) * I)‖ ≤ C0 * (Real.log T) ^ k_vk := by
    intro s hs_lo hs_hi hs_im
    set w : ℂ := s + (τ : ℂ) * I
    have hw_re : w.re = s.re := by simp [w]
    have hw_im : w.im = s.im + τ := by simp [w]
    have hw_im_le : |w.im| ≤ 3 * T := by
      rw [hw_im]
      exact (abs_add_le s.im τ).trans (by linarith)
    have hlogT_ge1 : (1 : ℝ) ≤ Real.log T := by linarith
    have hlogT_pow_ge1 : (1 : ℝ) ≤ (Real.log T) ^ k_vk := one_le_pow₀ hlogT_ge1
    by_cases him10 : |w.im| ≤ 10
    · obtain ⟨hne, hbd⟩ := hcompact w (by linarith) (by linarith) him10
      refine ⟨hne, hbd.trans ?_⟩
      have : M₀ ≤ C0 := by dsimp only [C0]; linarith [show 0 ≤ C_vk * (3 : ℝ) ^ k_vk by positivity]
      nlinarith
    · push_neg at him10
      -- Show `1 - c_vk / D(|w.im|) ≤ σ₀`
      have hlog3T_le : Real.log (3 * T) ≤ 2 * Real.log T := by
        rw [Real.log_mul (by norm_num) hTpos.ne']
        have hlog3 : Real.log 3 < Real.log T := Real.log_lt_log (by norm_num) (by linarith)
        linarith
      have hlogw_pos : 0 < Real.log |w.im| := Real.log_pos (by linarith)
      have hlogw_le : Real.log |w.im| ≤ 2 * Real.log T :=
        (Real.log_le_log (by linarith) hw_im_le).trans hlog3T_le
      have hloglogw_le : Real.log (Real.log |w.im|) ≤ 4 * Real.log (Real.log T) := by
        have h1 : Real.log (Real.log |w.im|) ≤ Real.log (2 * Real.log T) :=
          Real.log_le_log hlogw_pos hlogw_le
        rw [Real.log_mul (by norm_num) hlogT_pos.ne'] at h1
        have h2 : Real.log 2 ≤ 2 * Real.log (Real.log T) := by
          have := Real.log_two_lt_d9
          linarith
        linarith
      have hll_pos : 0 < Real.log (Real.log |w.im|) := by
        apply Real.log_pos
        have he2 : Real.exp 2 < 10 := by
          have ha : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
          have hb : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          have : Real.exp 1 * Real.exp 1 < 2.7182818286 * 2.7182818286 :=
            mul_lt_mul'' ha ha (Real.exp_pos 1).le (Real.exp_pos 1).le
          linarith only [hb, this]
        have : (2 : ℝ) < Real.log |w.im| := by
          rw [← Real.log_exp 2]
          exact Real.log_lt_log (Real.exp_pos 2) (by linarith only [he2, him10])
        linarith only [this]
      have hD_w_le : Real.log |w.im| ^ ((2 : ℝ) / 3) * Real.log (Real.log |w.im|) ^ ((1 : ℝ) / 3) ≤
          4 * D_T := by
        have h1 : Real.log |w.im| ^ ((2 : ℝ) / 3) ≤ (2 * Real.log T) ^ ((2 : ℝ) / 3) :=
          Real.rpow_le_rpow hlogw_pos.le hlogw_le (by norm_num)
        have h2 : Real.log (Real.log |w.im|) ^ ((1 : ℝ) / 3) ≤
            (4 * Real.log (Real.log T)) ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow hll_pos.le hloglogw_le (by norm_num)
        have hmul := mul_le_mul h1 h2 (Real.rpow_nonneg hll_pos.le _) (by positivity)
        rw [Real.mul_rpow (by norm_num) hlogT_pos.le,
          Real.mul_rpow (by norm_num) hloglogT_pos.le] at hmul
        have hconst : (2 : ℝ) ^ ((2 : ℝ) / 3) * (4 : ℝ) ^ ((1 : ℝ) / 3) ≤ 4 := by
          have ha : (2 : ℝ) ^ ((2 : ℝ) / 3) ≤ 2 :=
            (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) / 3 ≤ 1)).trans (by norm_num)
          have hb : (4 : ℝ) ^ ((1 : ℝ) / 3) ≤ 2 := by
            have : (4 : ℝ) ^ ((1 : ℝ) / 3) ≤ (4 : ℝ) ^ ((1 : ℝ) / 2) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) (by norm_num)
            refine this.trans ?_
            rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          exact (mul_le_mul ha hb (by positivity) (by norm_num)).trans (by norm_num)
        calc Real.log |w.im| ^ ((2 : ℝ) / 3) * Real.log (Real.log |w.im|) ^ ((1 : ℝ) / 3)
            ≤ ((2 : ℝ) ^ ((2 : ℝ) / 3) * (4 : ℝ) ^ ((1 : ℝ) / 3)) * D_T := by
              dsimp only [D_T]
              have hrew : (2 : ℝ) ^ ((2 : ℝ) / 3) * Real.log T ^ ((2 : ℝ) / 3) *
                  ((4 : ℝ) ^ ((1 : ℝ) / 3) * Real.log (Real.log T) ^ ((1 : ℝ) / 3)) =
                  (2 : ℝ) ^ ((2 : ℝ) / 3) * (4 : ℝ) ^ ((1 : ℝ) / 3) *
                    (Real.log T ^ ((2 : ℝ) / 3) * Real.log (Real.log T) ^ ((1 : ℝ) / 3)) := by ring
              linarith only [hmul, hrew]
          _ ≤ 4 * D_T := mul_le_mul_of_nonneg_right hconst hD_T_pos.le
      have hD_w_pos : 0 < Real.log |w.im| ^ ((2 : ℝ) / 3) *
          Real.log (Real.log |w.im|) ^ ((1 : ℝ) / 3) :=
        mul_pos (Real.rpow_pos_of_pos hlogw_pos _) (Real.rpow_pos_of_pos hll_pos _)
      have hw_re_ge : 1 - c_vk / (Real.log |w.im| ^ ((2 : ℝ) / 3) *
          Real.log (Real.log |w.im|) ^ ((1 : ℝ) / 3)) ≤ w.re := by
        have h1 : c / D_T ≤ c_vk / (Real.log |w.im| ^ ((2 : ℝ) / 3) *
            Real.log (Real.log |w.im|) ^ ((1 : ℝ) / 3)) := by
          calc c / D_T ≤ (c_vk / 4) / D_T := div_le_div_of_nonneg_right hc_le_vk hD_T_pos.le
            _ = c_vk / (4 * D_T) := by ring
            _ ≤ c_vk / (Real.log |w.im| ^ ((2 : ℝ) / 3) *
                Real.log (Real.log |w.im|) ^ ((1 : ℝ) / 3)) :=
              div_le_div_of_nonneg_left hc_vk_pos.le hD_w_pos hD_w_le
        calc 1 - c_vk / (Real.log |w.im| ^ ((2 : ℝ) / 3) *
                Real.log (Real.log |w.im|) ^ ((1 : ℝ) / 3))
            ≤ 1 - c / D_T := by linarith only [h1]
          _ = σ₀ := rfl
          _ ≤ s.re := hs_lo
          _ = w.re := hw_re.symm
      obtain ⟨hζ_ne, hlogd_le⟩ := hVK w him10.le hw_re_ge (by linarith)
      have hw_ne1 : w ≠ 1 := by
        intro h; rw [h] at him10; simp at him10; linarith
      refine ⟨by rw [zetaPhi_of_ne_one hw_ne1]; exact mul_ne_zero (sub_ne_zero.mpr hw_ne1) hζ_ne, ?_⟩
      rw [zetaH_eq_of_ne_one hw_ne1 hζ_ne]
      have h1_le : ‖(1 : ℂ) / (w - 1)‖ ≤ 1 := by
        rw [norm_div, norm_one]
        have hden : (1 : ℝ) ≤ ‖w - 1‖ := by
          have him : (w - 1).im = w.im := by simp
          calc (1 : ℝ) ≤ |w.im| := by linarith
            _ = |(w - 1).im| := by rw [him]
            _ ≤ ‖w - 1‖ := by rw [Complex.norm_eq_abs]; exact Complex.abs_im_le_abs _
        exact div_le_one_of_le₀ hden (norm_nonneg _)
      have hlog_w2 : Real.log (|w.im| + 2) ≤ 3 * Real.log T := by
        have h1 : |w.im| + 2 ≤ 4 * T := by linarith
        have h2 : Real.log (|w.im| + 2) ≤ Real.log (4 * T) :=
          Real.log_le_log (by linarith) h1
        rw [Real.log_mul (by norm_num) hTpos.ne'] at h2
        have hlog4 : Real.log 4 < Real.log T := Real.log_lt_log (by norm_num) (by linarith)
        linarith
      have hpow_le : Real.log (|w.im| + 2) ^ k_vk ≤ (3 : ℝ) ^ k_vk * (Real.log T) ^ k_vk := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog_w2 k_vk
      calc ‖-(deriv riemannZeta w / riemannZeta w) - 1 / (w - 1)‖
          ≤ ‖-(deriv riemannZeta w / riemannZeta w)‖ + ‖(1 : ℂ) / (w - 1)‖ := norm_sub_le _ _
        _ ≤ C_vk * Real.log (|w.im| + 2) ^ k_vk + 1 := by rw [norm_neg]; linarith
        _ ≤ C_vk * ((3 : ℝ) ^ k_vk * (Real.log T) ^ k_vk) + 1 * (Real.log T) ^ k_vk := by
            nlinarith
        _ ≤ C0 * (Real.log T) ^ k_vk := by
            dsimp only [C0]
            nlinarith
  -- Apply Cauchy rectangle on `[σ₀, 2] × [-T, T]` to `G(s) = gaussM x₀ s * zetaH (s + iτ)`
  set G : ℂ → ℂ := fun s => gaussM x₀ s * zetaH (s + (τ : ℂ) * I)
  have hG_diff : DifferentiableOn ℂ G {s : ℂ | σ₀ ≤ s.re ∧ s.re ≤ 2 ∧ |s.im| ≤ T} := by
    intro s hs
    have hshift : DifferentiableAt ℂ (fun z : ℂ => z + (τ : ℂ) * I) s :=
      differentiableAt_id.add (differentiableAt_const _)
    have hH_at : DifferentiableAt ℂ (fun z : ℂ => zetaH (z + (τ : ℂ) * I)) s :=
      DifferentiableAt.comp (g := zetaH) s
        (differentiableAt_zetaH (hrect_zetaH s hs.1 hs.2.1 hs.2.2).1) hshift
    exact ((differentiable_gaussM x₀ s).mul hH_at).differentiableWithinAt
  have hsub_rect : (Set.uIcc (⟨σ₀, -T⟩ : ℂ).re (⟨2, T⟩ : ℂ).re) ×ℂ
      (Set.uIcc (⟨σ₀, -T⟩ : ℂ).im (⟨2, T⟩ : ℂ).im) ⊆
      {s : ℂ | σ₀ ≤ s.re ∧ s.re ≤ 2 ∧ |s.im| ≤ T} := by
    intro s hs
    rw [Complex.mem_reProdIm] at hs
    simp only [Set.uIcc_of_le (by linarith : σ₀ ≤ 2), Set.uIcc_of_le (by linarith : -T ≤ T)] at hs
    exact ⟨hs.1.1, hs.1.2, abs_le.mpr hs.2⟩
  have hcauchy := integral_boundary_rect_eq_zero_of_differentiableOn G ⟨σ₀, -T⟩ ⟨2, T⟩
    (hG_diff.mono hsub_rect)
  dsimp only at hcauchy
  simp only [smul_eq_mul] at hcauchy
  have hR_bound :
      ‖∫ t in (-T)..T, G ((2 : ℂ) + (t : ℂ) * I)‖ ≤
        ‖∫ t in (-T)..T, G ((σ₀ : ℂ) + (t : ℂ) * I)‖ +
        ‖∫ x in σ₀..2, G ((x : ℂ) + ((-T : ℝ) : ℂ) * I)‖ +
        ‖∫ x in σ₀..2, G ((x : ℂ) + (T : ℂ) * I)‖ := by
    have hI : I * (∫ t in (-T)..T, G ((2 : ℂ) + (t : ℂ) * I)) =
        I * (∫ t in (-T)..T, G ((σ₀ : ℂ) + (t : ℂ) * I)) -
          (∫ x in σ₀..2, G ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) +
          (∫ x in σ₀..2, G ((x : ℂ) + (T : ℂ) * I)) := by
      have h2c : ((2 : ℝ) : ℂ) = (2 : ℂ) := by norm_num
      rw [h2c] at hcauchy
      linear_combination hcauchy
    have hnorm := congrArg norm hI
    simp only [norm_mul, Complex.norm_I, one_mul] at hnorm
    rw [hnorm]
    calc ‖I * (∫ t in (-T)..T, G ((σ₀ : ℂ) + (t : ℂ) * I)) -
            (∫ x in σ₀..2, G ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) +
            (∫ x in σ₀..2, G ((x : ℂ) + (T : ℂ) * I))‖
        ≤ ‖I * (∫ t in (-T)..T, G ((σ₀ : ℂ) + (t : ℂ) * I)) -
            (∫ x in σ₀..2, G ((x : ℂ) + ((-T : ℝ) : ℂ) * I))‖ +
          ‖∫ x in σ₀..2, G ((x : ℂ) + (T : ℂ) * I)‖ := norm_add_le _ _
      _ ≤ ‖I * (∫ t in (-T)..T, G ((σ₀ : ℂ) + (t : ℂ) * I))‖ +
          ‖∫ x in σ₀..2, G ((x : ℂ) + ((-T : ℝ) : ℂ) * I)‖ +
          ‖∫ x in σ₀..2, G ((x : ℂ) + (T : ℂ) * I)‖ := by
          gcongr; exact norm_sub_le _ _
      _ = _ := by simp
  -- Bound the left vertical side `Re s = σ₀`, `|t| ≤ T`
  have hgauss_int : ∫ t : ℝ, Real.exp (-(1 / 4 : ℝ) * t ^ 2) = 2 * Real.sqrt Real.pi := by
    rw [integral_gaussian (1 / 4 : ℝ)]
    have h1 : Real.pi / (1 / 4 : ℝ) = 4 * Real.pi := by ring
    rw [h1, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hleft_bound :
      ‖∫ t in (-T)..T, G ((σ₀ : ℂ) + (t : ℂ) * I)‖ ≤
        Real.exp (x₀ * σ₀ + σ₀ ^ 2 / 4) * C0 * (Real.log T) ^ k_vk := by
    have hcont_left : ContinuousOn (fun t : ℝ => G ((σ₀ : ℂ) + (t : ℂ) * I)) (Set.Icc (-T) T) := by
      refine hG_diff.continuousOn.comp
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn ?_
      intro u hu
      exact ⟨by simp, by simp; linarith, by simp [abs_le.mpr hu]⟩
    rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
    calc ‖∫ t in Set.Ioc (-T) T, G ((σ₀ : ℂ) + (t : ℂ) * I)‖
        ≤ ∫ t in Set.Ioc (-T) T, ‖G ((σ₀ : ℂ) + (t : ℂ) * I)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t in Set.Ioc (-T) T,
            (Real.exp (x₀ * σ₀ + σ₀ ^ 2 / 4) * C0 * (Real.log T) ^ k_vk /
              (2 * Real.sqrt Real.pi)) * Real.exp (-(1 / 4 : ℝ) * t ^ 2) := by
          refine setIntegral_mono_on ?_ ?_ measurableSet_Ioc fun t ht => ?_
          · exact hcont_left.norm.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
          · exact ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _).integrableOn
          · simp only [G, norm_mul, norm_gaussM]
            have hH := (hrect_zetaH ((σ₀ : ℂ) + (t : ℂ) * I) (by simp) (by simp; linarith)
              (by simp [abs_le.mpr ⟨ht.1.le, ht.2⟩])).2
            have h1 : x₀ * σ₀ + (σ₀ ^ 2 - t ^ 2) / 4 =
                (x₀ * σ₀ + σ₀ ^ 2 / 4) + (-(1 / 4 : ℝ) * t ^ 2) := by ring
            rw [h1, Real.exp_add]
            have hmul := mul_le_mul_of_nonneg_left hH (by positivity :
              0 ≤ Real.exp (x₀ * σ₀ + σ₀ ^ 2 / 4) * Real.exp (-(1 / 4 : ℝ) * t ^ 2) /
                (2 * Real.sqrt Real.pi))
            refine hmul.trans (le_of_eq ?_); ring
      _ ≤ ∫ t : ℝ,
            (Real.exp (x₀ * σ₀ + σ₀ ^ 2 / 4) * C0 * (Real.log T) ^ k_vk /
              (2 * Real.sqrt Real.pi)) * Real.exp (-(1 / 4 : ℝ) * t ^ 2) :=
          setIntegral_le_integral
            ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _)
            (ae_of_all _ fun _ => by positivity)
      _ = Real.exp (x₀ * σ₀ + σ₀ ^ 2 / 4) * C0 * (Real.log T) ^ k_vk := by
          rw [MeasureTheory.integral_mul_left, hgauss_int]
          have hne : 2 * Real.sqrt Real.pi ≠ 0 := (by positivity : (0 : ℝ) < 2 * Real.sqrt Real.pi).ne'
          field_simp [hne]
  -- Bound the two horizontal sides `Im s = ±T`, `x ∈ [σ₀, 2]`
  have hhor_bound : ∀ sgn : ℝ, |sgn| = 1 →
      ‖∫ x in σ₀..2, G ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖ ≤
        2 * Real.exp (2 * x₀ + 1 - T ^ 2 / 4) * C0 * (Real.log T) ^ k_vk := by
    intro sgn hsgn
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := σ₀) (b := 2)
      (f := fun x : ℝ => G ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I))
      (C := Real.exp (2 * x₀ + 1 - T ^ 2 / 4) * C0 * (Real.log T) ^ k_vk) fun x hx => ?_
    · refine hle.trans ?_
      have habs : |2 - σ₀| ≤ 2 := by rw [_root_.abs_of_nonneg (by linarith)]; linarith
      have hnn : 0 ≤ Real.exp (2 * x₀ + 1 - T ^ 2 / 4) * C0 * (Real.log T) ^ k_vk := by positivity
      nlinarith
    · rw [Set.uIoc_of_le (by linarith : σ₀ ≤ 2)] at hx
      dsimp only
      simp only [G, norm_mul, norm_gaussM]
      have him_abs : |sgn * T| = T := by rw [abs_mul, hsgn, one_mul, _root_.abs_of_pos hTpos]
      have hH := (hrect_zetaH ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)
        (by simp [hx.1.le]) (by simp [hx.2]) (by simp [him_abs])).2
      have hsq : (sgn * T) ^ 2 = T ^ 2 := by
        rw [mul_pow, show sgn ^ 2 = 1 by nlinarith [_root_.sq_abs sgn], one_mul]
      have hexp : Real.exp (x₀ * x + (x ^ 2 - (sgn * T) ^ 2) / 4) ≤
          Real.exp (2 * x₀ + 1 - T ^ 2 / 4) := by
        rw [hsq]; apply Real.exp_le_exp.mpr; nlinarith [hx.1, hx.2]
      have hden_ge1 : (1 : ℝ) ≤ 2 * Real.sqrt Real.pi := by
        have : (1 : ℝ) ≤ Real.sqrt Real.pi := by
          rw [Real.le_sqrt (by norm_num) Real.pi_pos.le]; linarith [Real.pi_gt_three]
        linarith
      have hdiv : Real.exp (x₀ * x + (x ^ 2 - (sgn * T) ^ 2) / 4) / (2 * Real.sqrt Real.pi) ≤
          Real.exp (2 * x₀ + 1 - T ^ 2 / 4) :=
        (div_le_self (Real.exp_pos _).le hden_ge1).trans hexp
      rw [mul_assoc]
      exact mul_le_mul hdiv hH (norm_nonneg _) (by positivity)
  -- Bound the tail `|t| > T` on `Re s = 2`
  have htail_bound :
      ‖(∫ t : ℝ, G ((2 : ℂ) + (t : ℂ) * I)) - (∫ t in (-T)..T, G ((2 : ℂ) + (t : ℂ) * I))‖ ≤
        (L2 + 1) * Real.exp (2 * x₀ + 1 - T ^ 2 / 8) * (4 * Real.sqrt Real.pi) :=
    norm_gauss_zetaH_tail_le x₀ τ T hTpos.le
  -- Step 4: Compare all error terms to `P * exp(-c * log P / D_T) * (log T)^k_vk`
  have hdecay_pos : 0 < Real.exp (-c * Real.log P / D_T) := Real.exp_pos _
  have hlogT_pow_ge1 : (1 : ℝ) ≤ (Real.log T) ^ k_vk := one_le_pow₀ (by linarith)
  have hP_decay_1 : Real.exp (x₀ * σ₀ + σ₀ ^ 2 / 4) ≤ 4 * P * Real.exp (-c * Real.log P / D_T) := by
    have hlog_x₀ : x₀ = Real.log (Real.sqrt 2) + Real.log P :=
      Real.log_mul hsq2_pos.ne' hPpos.ne'
    have hlog_sq2_nn : 0 ≤ Real.log (Real.sqrt 2) :=
      Real.log_nonneg (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num)
    have hσ₀_le1 : σ₀ ≤ 1 := hσ₀_lt1.le
    have h1 : x₀ * σ₀ = Real.log (Real.sqrt 2) * σ₀ + Real.log P - c * Real.log P / D_T := by
      rw [hlog_x₀]; dsimp only [σ₀]; ring
    have h2 : Real.log (Real.sqrt 2) * σ₀ + σ₀ ^ 2 / 4 ≤ Real.log (Real.sqrt 2) + 1 / 4 := by
      have h2a : Real.log (Real.sqrt 2) * σ₀ ≤ Real.log (Real.sqrt 2) := by
        calc Real.log (Real.sqrt 2) * σ₀ ≤ Real.log (Real.sqrt 2) * 1 :=
              mul_le_mul_of_nonneg_left hσ₀_le1 hlog_sq2_nn
          _ = Real.log (Real.sqrt 2) := mul_one _
      have h2b : σ₀ ^ 2 ≤ 1 := by
        nlinarith [hσ₀_gt_half, hσ₀_le1]
      exact add_le_add h2a (div_le_div_of_nonneg_right h2b (by norm_num))
    have hexp_le : Real.exp (x₀ * σ₀ + σ₀ ^ 2 / 4) ≤
        Real.exp (Real.log (Real.sqrt 2) + 1 / 4) * Real.exp (Real.log P) *
          Real.exp (-c * Real.log P / D_T) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      rw [neg_mul, neg_div]
      linarith
    refine hexp_le.trans ?_
    rw [Real.exp_log hPpos, Real.exp_add, Real.exp_log hsq2_pos]
    have hsq2_le2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have he14 : Real.exp (1 / 4 : ℝ) ≤ 2 := by
      have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hsq : Real.exp (1 / 4 : ℝ) ^ 4 < 3 := by
        rw [← Real.exp_nat_mul]; norm_num; exact he1
      by_contra h
      push_neg at h
      have hpow : (2 : ℝ) ^ 4 < Real.exp (1 / 4 : ℝ) ^ 4 :=
        pow_lt_pow_left₀ h (by norm_num) (by norm_num)
      linarith only [hsq, hpow]
    have hprod : Real.sqrt 2 * Real.exp (1 / 4 : ℝ) ≤ 4 := by nlinarith [Real.exp_pos (1 / 4 : ℝ)]
    have hnn : 0 ≤ P * Real.exp (-c * Real.log P / D_T) := by positivity
    calc Real.sqrt 2 * Real.exp (1 / 4) * P * Real.exp (-c * Real.log P / D_T)
        = (Real.sqrt 2 * Real.exp (1 / 4)) * (P * Real.exp (-c * Real.log P / D_T)) := by ring
      _ ≤ 4 * (P * Real.exp (-c * Real.log P / D_T)) := mul_le_mul_of_nonneg_right hprod hnn
      _ = 4 * P * Real.exp (-c * Real.log P / D_T) := by ring
  have hP_half_le : Real.exp (x₀ / 2) ≤ 2 * P * Real.exp (-c * Real.log P / D_T) := by
    have hlogP_pos : 0 < Real.log P := Real.log_pos (by linarith)
    have h1 : x₀ / 2 ≤ Real.log 2 + Real.log P - c * Real.log P / D_T := by
      have hlog_x₀ : x₀ = Real.log (Real.sqrt 2) + Real.log P :=
        Real.log_mul hsq2_pos.ne' hPpos.ne'
      have hsq2_le2 : Real.log (Real.sqrt 2) ≤ Real.log 2 :=
        Real.log_le_log hsq2_pos (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
      have hcD : c / D_T ≤ 1 / 4 := (div_le_self hc_pos.le hD_T_ge1).trans hc_le_quarter
      have hcP : c * Real.log P / D_T ≤ (1 / 4) * Real.log P := by
        rw [show c * Real.log P / D_T = (c / D_T) * Real.log P by ring]
        exact mul_le_mul_of_nonneg_right hcD hlogP_pos.le
      linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    calc Real.exp (x₀ / 2) ≤ Real.exp (Real.log 2 + Real.log P - c * Real.log P / D_T) :=
          Real.exp_le_exp.mpr h1
      _ = Real.exp (Real.log 2) * Real.exp (Real.log P) * Real.exp (-c * Real.log P / D_T) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ = 2 * P * Real.exp (-c * Real.log P / D_T) := by
          rw [Real.exp_log (by norm_num), Real.exp_log hPpos]
  have hT_exp_le : Real.exp (2 * x₀ + 1 - T ^ 2 / 8) ≤ P * Real.exp (-c * Real.log P / D_T) := by
    have hlog20 : Real.log 20 ≤ 3 := by
      have he3 : (20 : ℝ) ≤ Real.exp 3 := by
        have h1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
        have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h3]; nlinarith [sq_nonneg (Real.exp 1 - 2.7182818283)]
      rw [← Real.log_exp 3]
      exact Real.log_le_log (by norm_num) he3
    have hx₀_le : x₀ ≤ 2 + T / 10 := by
      have hsq2_le2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have hmul_le : Real.sqrt 2 * P ≤ 20 * (T / 10) := by nlinarith
      have hlog_le : x₀ ≤ Real.log (20 * (T / 10)) :=
        Real.log_le_log (mul_pos hsq2_pos hPpos) hmul_le
      rw [Real.log_mul (by norm_num) (by positivity)] at hlog_le
      have hT10_log : Real.log (T / 10) ≤ T / 10 - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      linarith
    have hlogP_nn : 0 ≤ Real.log P := Real.log_nonneg (by linarith)
    have hσP_nn : 0 ≤ Real.log P - c * Real.log P / D_T := by
      have heq : Real.log P - c * Real.log P / D_T = σ₀ * Real.log P := by
        dsimp only [σ₀]; ring
      rw [heq]; exact mul_nonneg (by linarith) hlogP_nn
    have h1 : 2 * x₀ + 1 - T ^ 2 / 8 ≤ Real.log P - c * Real.log P / D_T := by
      nlinarith
    calc Real.exp (2 * x₀ + 1 - T ^ 2 / 8)
        ≤ Real.exp (Real.log P - c * Real.log P / D_T) := Real.exp_le_exp.mpr h1
      _ = Real.exp (Real.log P) * Real.exp (-c * Real.log P / D_T) := by
          rw [← Real.exp_add]; congr 1; ring
      _ = P * Real.exp (-c * Real.log P / D_T) := by rw [Real.exp_log hPpos]
  have hT_exp_le4 : Real.exp (2 * x₀ + 1 - T ^ 2 / 4) ≤ P * Real.exp (-c * Real.log P / D_T) :=
    (Real.exp_le_exp.mpr (by nlinarith)).trans hT_exp_le
  -- Combine everything!
  rw [hfubini, hsplit_int]
  have hG_eq : (fun t : ℝ => gaussM x₀ ((2 : ℂ) + (t : ℂ) * I) *
      zetaH ((2 : ℂ) + ((t + τ : ℝ) : ℂ) * I)) =
      fun t : ℝ => G ((2 : ℂ) + (t : ℂ) * I) := by
    funext t; simp only [G]; congr 2; push_cast; ring
  rw [hG_eq]
  have hpole := gauss_pole_integral_bound x₀ τ hx₀_nn
  have hH_total : ‖∫ t : ℝ, G ((2 : ℂ) + (t : ℂ) * I)‖ ≤
      ‖∫ t in (-T)..T, G ((2 : ℂ) + (t : ℂ) * I)‖ +
      ‖(∫ t : ℝ, G ((2 : ℂ) + (t : ℂ) * I)) - (∫ t in (-T)..T, G ((2 : ℂ) + (t : ℂ) * I))‖ := by
    have : (∫ t : ℝ, G ((2 : ℂ) + (t : ℂ) * I)) =
        (∫ t in (-T)..T, G ((2 : ℂ) + (t : ℂ) * I)) +
        ((∫ t : ℝ, G ((2 : ℂ) + (t : ℂ) * I)) - (∫ t in (-T)..T, G ((2 : ℂ) + (t : ℂ) * I))) := by
      ring
    conv_lhs => rw [this]
    exact norm_add_le _ _
  have hhor_pos := hhor_bound 1 (by norm_num)
  have hhor_neg := hhor_bound (-1) (by norm_num)
  simp only [one_mul, neg_one_mul] at hhor_pos hhor_neg
  have h4sqpi : 4 * Real.sqrt Real.pi ≤ 8 := by
    have : Real.sqrt Real.pi ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; linarith [Real.pi_lt_four]
    linarith
  have hsq2_le2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h1 : 12 * Real.exp x₀ * Real.exp (-τ ^ 2 / 4) ≤ C * P * Real.exp (-τ ^ 2 / 4) := by
    rw [hexp_x₀]
    have hnn : 0 ≤ P * Real.exp (-τ ^ 2 / 4) := by positivity
    have hC24 : 12 * Real.sqrt 2 ≤ C := by dsimp only [C]; linarith
    calc 12 * (Real.sqrt 2 * P) * Real.exp (-τ ^ 2 / 4)
        = (12 * Real.sqrt 2) * (P * Real.exp (-τ ^ 2 / 4)) := by ring
      _ ≤ C * (P * Real.exp (-τ ^ 2 / 4)) := mul_le_mul_of_nonneg_right hC24 hnn
      _ = C * P * Real.exp (-τ ^ 2 / 4) := by ring
  have h2 : 12 * Real.exp (x₀ / 2) +
      Real.exp (x₀ * σ₀ + σ₀ ^ 2 / 4) * C0 * (Real.log T) ^ k_vk +
      2 * Real.exp (2 * x₀ + 1 - T ^ 2 / 4) * C0 * (Real.log T) ^ k_vk +
      2 * Real.exp (2 * x₀ + 1 - T ^ 2 / 4) * C0 * (Real.log T) ^ k_vk +
      (L2 + 1) * Real.exp (2 * x₀ + 1 - T ^ 2 / 8) * (4 * Real.sqrt Real.pi) ≤
      C * P * Real.exp (-c * Real.log P / D_T) * (Real.log T) ^ k_vk := by
    set E : ℝ := P * Real.exp (-c * Real.log P / D_T)
    have hE_nn : 0 ≤ E := by positivity
    have ha : 12 * Real.exp (x₀ / 2) ≤ 24 * E * (Real.log T) ^ k_vk := by
      have h12 : 12 * Real.exp (x₀ / 2) ≤ 24 * E := by
        dsimp only [E]; linarith [hP_half_le]
      exact h12.trans (le_mul_of_one_le_right (by positivity) hlogT_pow_ge1)
    have hb : Real.exp (x₀ * σ₀ + σ₀ ^ 2 / 4) * C0 * (Real.log T) ^ k_vk ≤
        4 * C0 * E * (Real.log T) ^ k_vk := by
      have hmul := mul_le_mul_of_nonneg_right hP_decay_1 (by positivity : 0 ≤ C0 * (Real.log T) ^ k_vk)
      dsimp only [E]; linarith
    have hc1 : 2 * Real.exp (2 * x₀ + 1 - T ^ 2 / 4) * C0 * (Real.log T) ^ k_vk ≤
        2 * C0 * E * (Real.log T) ^ k_vk := by
      have hmul := mul_le_mul_of_nonneg_right hT_exp_le4 (by positivity : 0 ≤ 2 * C0 * (Real.log T) ^ k_vk)
      linarith
    have hd : (L2 + 1) * Real.exp (2 * x₀ + 1 - T ^ 2 / 8) * (4 * Real.sqrt Real.pi) ≤
        8 * (L2 + 1) * E * (Real.log T) ^ k_vk := by
      have h0 : Real.exp (2 * x₀ + 1 - T ^ 2 / 8) * (4 * Real.sqrt Real.pi) ≤ E * 8 :=
        mul_le_mul hT_exp_le h4sqpi (by positivity) hE_nn
      have h1' : (L2 + 1) * Real.exp (2 * x₀ + 1 - T ^ 2 / 8) * (4 * Real.sqrt Real.pi) ≤
          8 * (L2 + 1) * E := by
        have := mul_le_mul_of_nonneg_left h0 (by linarith : 0 ≤ L2 + 1)
        linarith
      exact h1'.trans (le_mul_of_one_le_right (by positivity) hlogT_pow_ge1)
    have hC_ge : 24 + 8 * C0 + 8 * (L2 + 1) ≤ C := by dsimp only [C]; linarith
    have hsum : (24 + 8 * C0 + 8 * (L2 + 1)) * (E * (Real.log T) ^ k_vk) ≤
        C * (E * (Real.log T) ^ k_vk) :=
      mul_le_mul_of_nonneg_right hC_ge (by positivity)
    have hsum_eq : 24 * E * (Real.log T) ^ k_vk + 4 * C0 * E * (Real.log T) ^ k_vk +
        2 * C0 * E * (Real.log T) ^ k_vk + 2 * C0 * E * (Real.log T) ^ k_vk +
        8 * (L2 + 1) * E * (Real.log T) ^ k_vk =
        (24 + 8 * C0 + 8 * (L2 + 1)) * (E * (Real.log T) ^ k_vk) := by ring
    have hCE_eq : C * (E * (Real.log T) ^ k_vk) =
        C * P * Real.exp (-c * Real.log P / D_T) * (Real.log T) ^ k_vk := by
      dsimp only [E]; ring
    calc 12 * Real.exp (x₀ / 2) +
          Real.exp (x₀ * σ₀ + σ₀ ^ 2 / 4) * C0 * (Real.log T) ^ k_vk +
          2 * Real.exp (2 * x₀ + 1 - T ^ 2 / 4) * C0 * (Real.log T) ^ k_vk +
          2 * Real.exp (2 * x₀ + 1 - T ^ 2 / 4) * C0 * (Real.log T) ^ k_vk +
          (L2 + 1) * Real.exp (2 * x₀ + 1 - T ^ 2 / 8) * (4 * Real.sqrt Real.pi)
        ≤ 24 * E * (Real.log T) ^ k_vk + 4 * C0 * E * (Real.log T) ^ k_vk +
          2 * C0 * E * (Real.log T) ^ k_vk + 2 * C0 * E * (Real.log T) ^ k_vk +
          8 * (L2 + 1) * E * (Real.log T) ^ k_vk :=
          add_le_add (add_le_add (add_le_add (add_le_add ha hb) hc1) hc1) hd
      _ = (24 + 8 * C0 + 8 * (L2 + 1)) * (E * (Real.log T) ^ k_vk) := hsum_eq
      _ ≤ C * (E * (Real.log T) ^ k_vk) := hsum
      _ = C * P * Real.exp (-c * Real.log P / D_T) * (Real.log T) ^ k_vk := hCE_eq
  calc ‖(∫ t : ℝ, G ((2 : ℂ) + (t : ℂ) * I)) +
          ∫ t : ℝ, gaussM x₀ ((2 : ℂ) + (t : ℂ) * I) /
            (((2 : ℂ) + (t : ℂ) * I) + (τ : ℂ) * I - 1)‖
      ≤ ‖∫ t : ℝ, G ((2 : ℂ) + (t : ℂ) * I)‖ +
        ‖∫ t : ℝ, gaussM x₀ ((2 : ℂ) + (t : ℂ) * I) /
          (((2 : ℂ) + (t : ℂ) * I) + (τ : ℂ) * I - 1)‖ := norm_add_le _ _
    _ ≤ C * P * Real.exp (-τ ^ 2 / 4) +
        C * P * Real.exp (-c * Real.log P / D_T) * (Real.log T) ^ k_vk := by
      linarith [hH_total, hR_bound, hleft_bound, hhor_pos, hhor_neg, htail_bound, hpole, h1, h2]

/-! ## Part 4: 1-separated Gaussian sum bound and duality assembly -/

private lemma sum_exp_neg_sq_div4_well_spaced (S : Finset ℝ) (t : ℝ)
    (hS_sep : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → 1 ≤ |u - v|) :
    ∑ r ∈ S, Real.exp (-(t - r) ^ 2 / 4) ≤ 10 := by
  -- For each `k : ℕ`, at most 2 elements `r ∈ S` lie in `[t + k, t + k + 1)` or `(t - k - 1, t - k]`
  -- Even simpler: map each `r ∈ S` to `⌊r - t⌋ : ℤ`, which is injective on `S`!
  have hinj : Set.InjOn (fun r : ℝ => ⌊r - t⌋) (S : Set ℝ) := by
    intro u hu v hv heq
    by_contra hne
    have hsep := hS_sep u hu v hv hne
    have hu1 : (⌊u - t⌋ : ℝ) ≤ u - t := Int.floor_le _
    have hu2 : u - t < (⌊u - t⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have hv1 : (⌊v - t⌋ : ℝ) ≤ v - t := Int.floor_le _
    have hv2 : v - t < (⌊v - t⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    dsimp only at heq
    rw [heq] at hu1 hu2
    have habs : |u - v| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith
  -- For each `r ∈ S` with `k = ⌊r - t⌋`, `|t - r| ≥ (Int.natAbs k : ℝ) - 1`, or split `k ≥ 0` and `k < 0`
  set f : ℤ → ℝ := fun k =>
    if 0 ≤ k then Real.exp (-(k : ℝ) ^ 2 / 4) else Real.exp (-((k + 1 : ℤ) : ℝ) ^ 2 / 4)
  have hterm : ∀ r ∈ S, Real.exp (-(t - r) ^ 2 / 4) ≤ f ⌊r - t⌋ := by
    intro r _
    set k : ℤ := ⌊r - t⌋
    have hk1 : (k : ℝ) ≤ r - t := Int.floor_le _
    have hk2 : r - t < (k : ℝ) + 1 := Int.lt_floor_add_one _
    dsimp only [f]
    split_ifs with h0
    · apply Real.exp_le_exp.mpr
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast h0
      nlinarith
    · apply Real.exp_le_exp.mpr
      have hk_neg : (k : ℝ) + 1 ≤ 0 := by
        have : k + 1 ≤ 0 := by omega
        exact_mod_cast this
      push_cast
      nlinarith
  have hsum_le : ∑ r ∈ S, Real.exp (-(t - r) ^ 2 / 4) ≤ ∑ k ∈ S.image (fun r => ⌊r - t⌋), f k := by
    calc ∑ r ∈ S, Real.exp (-(t - r) ^ 2 / 4)
        ≤ ∑ r ∈ S, f ⌊r - t⌋ := Finset.sum_le_sum hterm
      _ = ∑ k ∈ S.image (fun r => ⌊r - t⌋), f k := (Finset.sum_image hinj).symm
  -- Bound `∑_{k ∈ K} f k ≤ 2 * ∑_{n=0}^∞ exp(-n^2 / 4) ≤ 2 * (1 + ∑_{n=0}^∞ (exp(-1/4))^n)`?
  -- Wait: for `n ≥ 1`, `exp(-n^2/4) ≤ exp(-n/4)`! For `n = 0`, `exp(0) = 1`.
  -- So `∑_{n=0}^∞ exp(-n^2/4) ≤ ∑_{n=0}^∞ exp(-1/4)^n = 1 / (1 - exp(-1/4)) ≤ 5`!
  -- Wait: `exp(-1/4) ≤ 4/5`? Check: `exp(1/4) ≥ 1 + 1/4 = 5/4`, so `exp(-1/4) ≤ 4/5`!
  -- Thus `1 / (1 - 4/5) = 5`, so `2 * 5 = 10`!!
  set K := S.image (fun r => ⌊r - t⌋)
  have hsplit : ∑ k ∈ K, f k =
      (∑ k ∈ K.filter (fun k : ℤ => 0 ≤ k), f k) +
      (∑ k ∈ K.filter (fun k : ℤ => ¬ 0 ≤ k), f k) :=
    (Finset.sum_filter_add_sum_filter_not K (fun k : ℤ => 0 ≤ k) f).symm
  have hgeom : ∀ (M : Finset ℕ), ∑ n ∈ M, Real.exp (-(n : ℝ) ^ 2 / 4) ≤ 5 := by
    intro M
    have he14 : Real.exp (-(1 / 4 : ℝ)) ≤ 4 / 5 := by
      have h1 : (5 / 4 : ℝ) ≤ Real.exp (1 / 4 : ℝ) := by
        linarith [Real.add_one_le_exp (1 / 4 : ℝ)]
      rw [Real.exp_neg]
      calc (Real.exp (1 / 4 : ℝ))⁻¹ ≤ (5 / 4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1
        _ = 4 / 5 := by norm_num
    have hle_pow : ∀ n ∈ M, Real.exp (-(n : ℝ) ^ 2 / 4) ≤ (4 / 5 : ℝ) ^ n := by
      intro n _
      have hnsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
        rcases eq_or_ne n 0 with rfl | hn
        · norm_num
        · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
          nlinarith
      calc Real.exp (-(n : ℝ) ^ 2 / 4)
          ≤ Real.exp (-(n : ℝ) / 4) := Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp (-(1 / 4 : ℝ)) ^ n := by
            rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ (4 / 5 : ℝ) ^ n := pow_le_pow_left₀ (Real.exp_pos _).le he14 n
    have hsum_range : ∀ N : ℕ, ∑ n ∈ Finset.range N, (4 / 5 : ℝ) ^ n ≤ 5 := by
      intro N
      rw [geom_sum_eq (by norm_num : (4 / 5 : ℝ) ≠ 1)]
      have hnn : 0 ≤ (4 / 5 : ℝ) ^ N := by positivity
      have hrew : ((4 / 5 : ℝ) ^ N - 1) / (4 / 5 - 1) = 5 * (1 - (4 / 5 : ℝ) ^ N) := by ring
      rw [hrew]
      linarith
    set N := M.sup id + 1
    have hsub : M ⊆ Finset.range N := fun n hn =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))
    calc ∑ n ∈ M, Real.exp (-(n : ℝ) ^ 2 / 4)
        ≤ ∑ n ∈ M, (4 / 5 : ℝ) ^ n := Finset.sum_le_sum hle_pow
      _ ≤ ∑ n ∈ Finset.range N, (4 / 5 : ℝ) ^ n :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ 5 := hsum_range N
  have hpos_part : ∑ k ∈ K.filter (fun k : ℤ => 0 ≤ k), f k ≤ 5 := by
    have hinj1 : Set.InjOn Int.toNat (K.filter (fun k : ℤ => 0 ≤ k) : Set ℤ) := by
      intro a ha b hb hab
      have ha0 : 0 ≤ a := (Finset.mem_filter.mp ha).2
      have hb0 : 0 ≤ b := (Finset.mem_filter.mp hb).2
      omega
    have heq : ∑ k ∈ K.filter (fun k : ℤ => 0 ≤ k), f k =
        ∑ n ∈ (K.filter (fun k : ℤ => 0 ≤ k)).image Int.toNat, Real.exp (-(n : ℝ) ^ 2 / 4) := by
      rw [Finset.sum_image hinj1]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk0 : 0 ≤ k := (Finset.mem_filter.mp hk).2
      simp only [f, hk0, ↓reduceIte]
      have hcast : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hk0
      rw [hcast]
    rw [heq]
    exact hgeom _
  have hneg_part : ∑ k ∈ K.filter (fun k : ℤ => ¬ 0 ≤ k), f k ≤ 5 := by
    have hinj2 : Set.InjOn (fun k : ℤ => (-(k + 1)).toNat)
        (K.filter (fun k : ℤ => ¬ 0 ≤ k) : Set ℤ) := by
      intro a ha b hb hab
      have ha0 : a < 0 := not_le.mp (Finset.mem_filter.mp ha).2
      have hb0 : b < 0 := not_le.mp (Finset.mem_filter.mp hb).2
      dsimp only at hab
      have h1 : ((-(a + 1)).toNat : ℤ) = -(a + 1) := Int.toNat_of_nonneg (by omega)
      have h2 : ((-(b + 1)).toNat : ℤ) = -(b + 1) := Int.toNat_of_nonneg (by omega)
      omega
    have heq : ∑ k ∈ K.filter (fun k : ℤ => ¬ 0 ≤ k), f k =
        ∑ n ∈ (K.filter (fun k : ℤ => ¬ 0 ≤ k)).image (fun k : ℤ => (-(k + 1)).toNat),
          Real.exp (-(n : ℝ) ^ 2 / 4) := by
      rw [Finset.sum_image hinj2]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk0 : ¬ 0 ≤ k := (Finset.mem_filter.mp hk).2
      simp only [f, hk0, ↓reduceIte]
      have hcast : (((-(k + 1)).toNat : ℕ) : ℝ) = -((k + 1 : ℤ) : ℝ) := by
        have hnn : 0 ≤ -(k + 1) := by omega
        have : (((-(k + 1)).toNat : ℕ) : ℤ) = -(k + 1) := Int.toNat_of_nonneg hnn
        exact_mod_cast this
      rw [hcast, neg_sq]
    rw [heq]
    exact hgeom _
  linarith

/-- **Weighted MR Lemma 11 (Halász inequality for primes with `1 / (p² log p)` weight)**:
for any `1`-separated finite set `S ⊆ [-T, T]` and `10 ≤ P ≤ T`,
`∑ t ∈ S, ‖mrPrimeDyadicPoly a P t‖² ≤ C * (P + |S| * P * exp(-c log P / D_T) * (log T)^k) * ∑_{P ≤ p ≤ 2P} ‖a p‖² / (p² log p)`. -/
theorem prime_halasz_weighted :
    DualityPrincipleStatement →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ k : ℕ,
      ∀ (a : ℕ → ℂ) (P T : ℝ) (S : Finset ℝ),
        10 ≤ P → 10 ≤ T → P ≤ T →
        (∀ t ∈ S, |t| ≤ T) →
        (∀ t ∈ S, ∀ r ∈ S, t ≠ r → 1 ≤ |t - r|) →
        ∑ t ∈ S, ‖mrPrimeDyadicPoly a P t‖ ^ 2 ≤
          C * (P + (S.card : ℝ) * P *
            Real.exp (-c * Real.log P /
              ((Real.log T) ^ ((2 : ℝ) / 3) * (Real.log (Real.log T)) ^ ((1 : ℝ) / 3))) *
            (Real.log T) ^ k) *
            ∑ p ∈ (Finset.Icc 2 ⌊2 * P⌋₊).filter
                (fun p => Nat.Prime p ∧ P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * P),
              ‖a p‖ ^ 2 / ((p : ℝ) ^ 2 * Real.log (p : ℝ)) := by
  intro hDual
  obtain ⟨c, C₁, hc_pos, hC₁_pos, k, hTwist⟩ := gauss_vonMangoldt_twist_bound
  refine ⟨c, 30 * C₁, hc_pos, by positivity, k, ?_⟩
  intro a P T S hP10 hT10 hPT hS_bd hS_sep
  set I_P : Finset ℕ := (Finset.Icc 2 ⌊2 * P⌋₊).filter
    (fun p => Nat.Prime p ∧ P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * P)
  set D_T : ℝ := Real.log T ^ ((2 : ℝ) / 3) * Real.log (Real.log T) ^ ((1 : ℝ) / 3)
  set D : ℝ := 30 * C₁ * (P + (S.card : ℝ) * P *
    Real.exp (-c * Real.log P / D_T) * (Real.log T) ^ k)
  have hPpos : 0 < P := by linarith
  have hTpos : 0 < T := by linarith
  have hlogT_pos : 0 < Real.log T := Real.log_pos (by linarith)
  have hD_nn : 0 ≤ D := by positivity
  -- Index `S` and `I_P` by `Fin`
  let eS : Fin S.card ≃ S := S.equivFin.symm
  let eP : Fin I_P.card ≃ I_P := I_P.equivFin.symm
  let x : Fin S.card → Fin I_P.card → ℂ := fun i j =>
    ((Real.sqrt (Real.log ((eP j : ℕ) : ℝ)) : ℝ) : ℂ) *
      (((eP j : ℕ) : ℂ) ^ (-(((eS i : ℝ) : ℂ) * I)))
  -- Prove the dual inequality: for every `b : Fin S.card → ℂ`,
  -- `∑ j, ‖∑ i, b i * x i j‖² ≤ D * ∑ i, ‖b i‖²`
  have hdual_bound : ∀ b : Fin S.card → ℂ,
      ∑ j : Fin I_P.card, ‖∑ i : Fin S.card, b i * x i j‖ ^ 2 ≤
        D * ∑ i : Fin S.card, ‖b i‖ ^ 2 := by
    intro b
    set x₀ : ℝ := Real.log (Real.sqrt 2 * P)
    -- Step 1: Lower-bound the Gaussian weight on `p ∈ I_P`
    have hw_ge : ∀ p ∈ I_P, Real.exp (-1 : ℝ) ≤ Real.exp (-((Real.log (p : ℝ) - x₀) ^ 2)) := by
      intro p hp
      have hp_lo : P ≤ (p : ℝ) := (Finset.mem_filter.mp hp).2.2.1
      have hp_hi : (p : ℝ) ≤ 2 * P := (Finset.mem_filter.mp hp).2.2.2
      have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hlog_p_lo : Real.log P ≤ Real.log (p : ℝ) := Real.log_le_log hPpos hp_lo
      have hlog_p_hi : Real.log (p : ℝ) ≤ Real.log 2 + Real.log P := by
        rw [← Real.log_mul (by norm_num) hPpos.ne']
        exact Real.log_le_log (by linarith) hp_hi
      have hx₀_eq : x₀ = Real.log (Real.sqrt 2) + Real.log P :=
        Real.log_mul hsq2_pos.ne' hPpos.ne'
      have hlog_sq2 : Real.log (Real.sqrt 2) = Real.log 2 / 2 := by
        rw [Real.sqrt_eq_rpow, Real.log_rpow (by norm_num)]; ring
      have habs : |Real.log (p : ℝ) - x₀| ≤ 1 := by
        rw [hx₀_eq, hlog_sq2, abs_le]
        have hlog2_lt1 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        constructor <;> linarith
      apply Real.exp_le_exp.mpr
      have hsq : (Real.log (p : ℝ) - x₀) ^ 2 ≤ 1 := by
        rw [← _root_.sq_abs]
        nlinarith [habs, abs_nonneg (Real.log (p : ℝ) - x₀)]
      linarith
    -- Step 2: Summability of `Λ(n) * exp(-(log n - x₀)²) * ‖∑ i, b i * n^{-i t_i}‖²`
    have hsum_w : Summable (fun n : ℕ =>
        ArithmeticFunction.vonMangoldt n * Real.exp (-((Real.log (n : ℝ) - x₀) ^ 2))) := by
      -- For `n ≥ 1`, `exp(-(log n - x₀)²) ≤ exp(2 x₀ + 4) / n²` since `2 log n ≤ (log n - x₀)² + 2 x₀ + 4`
      refine (summable_vonMangoldt_div_sq.mul_left (Real.exp (2 * x₀ + 4))).of_nonneg_of_le
        (fun n => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.exp_pos _).le)
        fun n => ?_
      by_cases hn : n = 0
      · subst hn; simp
      · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
        have h1 : Real.exp (-((Real.log (n : ℝ) - x₀) ^ 2)) ≤
            Real.exp (2 * x₀ + 4) / (n : ℝ) ^ 2 := by
          rw [le_div_iff₀ (sq_pos_of_pos hn_pos),
            show (n : ℝ) ^ 2 = Real.exp (2 * Real.log (n : ℝ)) by
              rw [show (2 : ℝ) * Real.log (n : ℝ) = Real.log ((n : ℝ) ^ 2) by
                rw [Real.log_pow]; ring, Real.exp_log (sq_pos_of_pos hn_pos)],
            ← Real.exp_add]
          apply Real.exp_le_exp.mpr
          nlinarith [sq_nonneg (Real.log (n : ℝ) - x₀ - 1)]
        have hmul := mul_le_mul_of_nonneg_left h1 (@ArithmeticFunction.vonMangoldt_nonneg n)
        refine hmul.trans (le_of_eq ?_); ring
    -- Step 3: Compare finite prime sum to full `tsum` over `n : ℕ`
    have hLHS_le :
        ∑ j : Fin I_P.card, ‖∑ i : Fin S.card, b i * x i j‖ ^ 2 ≤
          Real.exp 1 * ∑' n : ℕ,
            ArithmeticFunction.vonMangoldt n * Real.exp (-((Real.log (n : ℝ) - x₀) ^ 2)) *
              ‖∑ i : Fin S.card, b i * ((n : ℂ) ^ (-(((eS i : ℝ) : ℂ) * I)))‖ ^ 2 := by
      have hsum_full : Summable (fun n : ℕ =>
          ArithmeticFunction.vonMangoldt n * Real.exp (-((Real.log (n : ℝ) - x₀) ^ 2)) *
            ‖∑ i : Fin S.card, b i * ((n : ℂ) ^ (-(((eS i : ℝ) : ℂ) * I)))‖ ^ 2) := by
        set Bsum : ℝ := (∑ i : Fin S.card, ‖b i‖) ^ 2
        refine (hsum_w.mul_right Bsum).of_nonneg_of_le
          (fun _ => mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.exp_pos _).le) (sq_nonneg _))
          fun n => ?_
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.exp_pos _).le)
        refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans ?_) 2
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul]
        by_cases hn : n = 0
        · subst hn
          have h0 : ‖((0 : ℕ) : ℂ) ^ (-(((eS i : ℝ) : ℂ) * I))‖ ≤ 1 := by
            by_cases hti : (-(((eS i : ℝ) : ℂ) * I)) = 0
            · rw [hti, Complex.cpow_zero, norm_one]
            · rw [Nat.cast_zero, Complex.zero_cpow hti, norm_zero]; norm_num
          exact mul_le_of_le_one_right (norm_nonneg _) h0
        · rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
          simp
      have hfin_le :
          ∑ j : Fin I_P.card, ‖∑ i : Fin S.card, b i * x i j‖ ^ 2 ≤
            Real.exp 1 * ∑ p ∈ I_P,
              ArithmeticFunction.vonMangoldt p * Real.exp (-((Real.log (p : ℝ) - x₀) ^ 2)) *
                ‖∑ i : Fin S.card, b i * ((p : ℂ) ^ (-(((eS i : ℝ) : ℂ) * I)))‖ ^ 2 := by
        rw [Finset.mul_sum]
        have hreindex : ∑ j : Fin I_P.card, ‖∑ i : Fin S.card, b i * x i j‖ ^ 2 =
            ∑ p ∈ I_P,
              Real.log (p : ℝ) *
                ‖∑ i : Fin S.card, b i * ((p : ℂ) ^ (-(((eS i : ℝ) : ℂ) * I)))‖ ^ 2 := by
          rw [← Finset.sum_attach I_P]
          refine Fintype.sum_equiv eP _ _ fun j => ?_
          set p : ℕ := (eP j : ℕ)
          have hp_mem : p ∈ I_P := (eP j).2
          have hp_ge2 : 2 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp_mem).1).1
          have hlog_pos : 0 < Real.log (p : ℝ) :=
            Real.log_pos (by exact_mod_cast (by omega : 1 < p))
          have hpull : (∑ i : Fin S.card, b i * x i j) =
              ((Real.sqrt (Real.log (p : ℝ)) : ℝ) : ℂ) *
                ∑ i : Fin S.card, b i * ((p : ℂ) ^ (-(((eS i : ℝ) : ℂ) * I))) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [x, p]; ring
          rw [hpull, norm_mul, mul_pow, Complex.norm_real,
            Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hlog_pos.le]
        rw [hreindex]
        refine Finset.sum_le_sum fun p hp => ?_
        have hp_prime : Nat.Prime p := (Finset.mem_filter.mp hp).2.1
        rw [ArithmeticFunction.vonMangoldt_apply_prime hp_prime]
        have h1 : (1 : ℝ) ≤ Real.exp 1 * Real.exp (-((Real.log (p : ℝ) - x₀) ^ 2)) := by
          have := mul_le_mul_of_nonneg_left (hw_ge p hp) (Real.exp_pos 1).le
          rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
        have hlog_nn : 0 ≤ Real.log (p : ℝ) :=
          Real.log_nonneg (by exact_mod_cast hp_prime.one_lt.le)
        calc Real.log (p : ℝ) * ‖∑ i : Fin S.card, b i * ((p : ℂ) ^ (-(((eS i : ℝ) : ℂ) * I)))‖ ^ 2
            = 1 * (Real.log (p : ℝ) *
                ‖∑ i : Fin S.card, b i * ((p : ℂ) ^ (-(((eS i : ℝ) : ℂ) * I)))‖ ^ 2) := by ring
          _ ≤ (Real.exp 1 * Real.exp (-((Real.log (p : ℝ) - x₀) ^ 2))) *
                (Real.log (p : ℝ) *
                  ‖∑ i : Fin S.card, b i * ((p : ℂ) ^ (-(((eS i : ℝ) : ℂ) * I)))‖ ^ 2) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = Real.exp 1 * (Real.log (p : ℝ) * Real.exp (-((Real.log (p : ℝ) - x₀) ^ 2)) *
                ‖∑ i : Fin S.card, b i * ((p : ℂ) ^ (-(((eS i : ℝ) : ℂ) * I)))‖ ^ 2) := by ring
      exact hfin_le.trans (mul_le_mul_of_nonneg_left
        (sum_le_tsum I_P
          (fun _ _ => mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.exp_pos _).le) (sq_nonneg _))
          hsum_full)
        (Real.exp_pos 1).le)
    -- Step 4: Expand the `tsum` as a double sum over `i, j : Fin S.card`
    have hexpand :
        ((∑' n : ℕ,
            ArithmeticFunction.vonMangoldt n * Real.exp (-((Real.log (n : ℝ) - x₀) ^ 2)) *
              ‖∑ i : Fin S.card, b i * ((n : ℂ) ^ (-(((eS i : ℝ) : ℂ) * I)))‖ ^ 2 : ℝ) : ℂ) =
          ∑ i : Fin S.card, ∑ j : Fin S.card,
            b i * starRingEnd ℂ (b j) *
              ∑' n : ℕ,
                (ArithmeticFunction.vonMangoldt n : ℂ) *
                  (Real.exp (-((Real.log (n : ℝ) - x₀) ^ 2)) : ℂ) *
                  (n : ℂ) ^ (-(((eS i : ℝ) - (eS j : ℝ) : ℝ) : ℂ) * I) := by
      have hterm_eq : ∀ n : ℕ,
          ((ArithmeticFunction.vonMangoldt n * Real.exp (-((Real.log (n : ℝ) - x₀) ^ 2)) *
              ‖∑ i : Fin S.card, b i * ((n : ℂ) ^ (-(((eS i : ℝ) : ℂ) * I)))‖ ^ 2 : ℝ) : ℂ) =
            ∑ i : Fin S.card, ∑ j : Fin S.card,
              b i * starRingEnd ℂ (b j) *
                ((ArithmeticFunction.vonMangoldt n : ℂ) *
                  (Real.exp (-((Real.log (n : ℝ) - x₀) ^ 2)) : ℂ) *
                  (n : ℂ) ^ (-(((eS i : ℝ) - (eS j : ℝ) : ℝ) : ℂ) * I)) := by
        intro n
        by_cases hn : n = 0
        · subst hn; simp
        · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
          have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast hn
          have hnorm_sq : ((‖∑ i : Fin S.card, b i * ((n : ℂ) ^ (-(((eS i : ℝ) : ℂ) * I)))‖ ^ 2 : ℝ) : ℂ) =
              (∑ i : Fin S.card, b i * ((n : ℂ) ^ (-(((eS i : ℝ) : ℂ) * I)))) *
                starRingEnd ℂ (∑ j : Fin S.card, b j * ((n : ℂ) ^ (-(((eS j : ℝ) : ℂ) * I)))) := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
          rw [Complex.ofReal_mul, Complex.ofReal_mul, hnorm_sq, map_sum, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_mul]
          have hconj_cpow : starRingEnd ℂ ((n : ℂ) ^ (-(((eS j : ℝ) : ℂ) * I))) =
              (n : ℂ) ^ ((((eS j : ℝ) : ℂ) * I)) := by
            rw [Complex.cpow_def_of_ne_zero hn_ne, Complex.cpow_def_of_ne_zero hn_ne,
              ← Complex.exp_conj, map_mul, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
            have hlog : starRingEnd ℂ (Complex.log (n : ℂ)) = Complex.log (n : ℂ) := by
              rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg n), Complex.conj_ofReal]
            rw [hlog]; congr 1; ring
          rw [hconj_cpow]
          have hprod : (n : ℂ) ^ (-(((eS i : ℝ) : ℂ) * I)) * (n : ℂ) ^ ((((eS j : ℝ) : ℂ) * I)) =
              (n : ℂ) ^ (-(((eS i : ℝ) - (eS j : ℝ) : ℝ) : ℂ) * I) := by
            rw [← Complex.cpow_add _ _ hn_ne]; congr 1; push_cast; ring
          linear_combination ((ArithmeticFunction.vonMangoldt n : ℂ) *
            (Real.exp (-((Real.log (n : ℝ) - x₀) ^ 2)) : ℂ) * b i * starRingEnd ℂ (b j)) * hprod
      rw [Complex.ofReal_tsum]
      simp_rw [hterm_eq]
      have hsumm_ij : ∀ i j : Fin S.card, Summable (fun n : ℕ =>
          b i * starRingEnd ℂ (b j) *
            ((ArithmeticFunction.vonMangoldt n : ℂ) *
              (Real.exp (-((Real.log (n : ℝ) - x₀) ^ 2)) : ℂ) *
              (n : ℂ) ^ (-(((eS i : ℝ) - (eS j : ℝ) : ℝ) : ℂ) * I))) := by
        intro i j
        refine Summable.of_norm_bounded (g := fun n : ℕ =>
            ‖b i‖ * ‖b j‖ * (ArithmeticFunction.vonMangoldt n * Real.exp (-((Real.log (n : ℝ) - x₀) ^ 2))))
            (hsum_w.mul_left _) fun n => ?_
        rw [norm_mul, norm_mul, norm_mul, norm_mul,
          show ‖starRingEnd ℂ (b j)‖ = ‖b j‖ from norm_star (b j),
          Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
          Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        by_cases hn : n = 0
        · subst hn; simp
        · rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
          simp [mul_assoc]
      rw [(hasSum_sum fun i _ => hasSum_sum fun j _ => (hsumm_ij i j).hasSum).tsum_eq]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => tsum_mul_left
    -- Step 5: Bound the double sum via `hTwist` and `sum_exp_neg_sq_div4_well_spaced`
    have htsum_bound :
        (∑' n : ℕ,
            ArithmeticFunction.vonMangoldt n * Real.exp (-((Real.log (n : ℝ) - x₀) ^ 2)) *
              ‖∑ i : Fin S.card, b i * ((n : ℂ) ^ (-(((eS i : ℝ) : ℂ) * I)))‖ ^ 2) ≤
          (10 * C₁ * P + C₁ * (S.card : ℝ) * P *
            Real.exp (-c * Real.log P / D_T) * (Real.log T) ^ k) *
            ∑ i : Fin S.card, ‖b i‖ ^ 2 := by
      have hnn_tsum : 0 ≤ ∑' n : ℕ,
          ArithmeticFunction.vonMangoldt n * Real.exp (-((Real.log (n : ℝ) - x₀) ^ 2)) *
            ‖∑ i : Fin S.card, b i * ((n : ℂ) ^ (-(((eS i : ℝ) : ℂ) * I)))‖ ^ 2 :=
        tsum_nonneg fun _ => mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.exp_pos _).le) (sq_nonneg _)
      calc (∑' n : ℕ,
              ArithmeticFunction.vonMangoldt n * Real.exp (-((Real.log (n : ℝ) - x₀) ^ 2)) *
                ‖∑ i : Fin S.card, b i * ((n : ℂ) ^ (-(((eS i : ℝ) : ℂ) * I)))‖ ^ 2)
          = ‖((∑' n : ℕ,
              ArithmeticFunction.vonMangoldt n * Real.exp (-((Real.log (n : ℝ) - x₀) ^ 2)) *
                ‖∑ i : Fin S.card, b i * ((n : ℂ) ^ (-(((eS i : ℝ) : ℂ) * I)))‖ ^ 2 : ℝ) : ℂ)‖ := by
            rw [Complex.norm_real, Real.norm_of_nonneg hnn_tsum]
        _ ≤ ∑ i : Fin S.card, ∑ j : Fin S.card,
              ‖b i‖ * ‖b j‖ *
                (C₁ * P * Real.exp (-((eS i : ℝ) - (eS j : ℝ)) ^ 2 / 4) +
                 C₁ * P * Real.exp (-c * Real.log P / D_T) * (Real.log T) ^ k) := by
            rw [hexpand]
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
            rw [norm_mul, norm_mul, show ‖starRingEnd ℂ (b j)‖ = ‖b j‖ from norm_star (b j)]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hτ : |(eS i : ℝ) - (eS j : ℝ)| ≤ 2 * T := by
              have hi := hS_bd (eS i : ℝ) (eS i).2
              have hj := hS_bd (eS j : ℝ) (eS j).2
              exact (abs_sub _ _).trans (by linarith)
            exact hTwist P T ((eS i : ℝ) - (eS j : ℝ)) hP10 hT10 hPT hτ
        _ = C₁ * P * (∑ i : Fin S.card, ∑ j : Fin S.card,
              ‖b i‖ * ‖b j‖ * Real.exp (-((eS i : ℝ) - (eS j : ℝ)) ^ 2 / 4)) +
            (C₁ * P * Real.exp (-c * Real.log P / D_T) * (Real.log T) ^ k) *
              (∑ i : Fin S.card, ‖b i‖) ^ 2 := by
            simp_rw [mul_add, Finset.sum_add_distrib]
            congr 1
            · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
            · rw [sq, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
        _ ≤ C₁ * P * (10 * ∑ i : Fin S.card, ‖b i‖ ^ 2) +
            (C₁ * P * Real.exp (-c * Real.log P / D_T) * (Real.log T) ^ k) *
              ((S.card : ℝ) * ∑ i : Fin S.card, ‖b i‖ ^ 2) := by
            apply add_le_add
            · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              -- Schur's test: `‖b i‖ * ‖b j‖ ≤ (‖b i‖² + ‖b j‖²) / 2`
              have hschur : ∑ i : Fin S.card, ∑ j : Fin S.card,
                  ‖b i‖ * ‖b j‖ * Real.exp (-((eS i : ℝ) - (eS j : ℝ)) ^ 2 / 4) ≤
                  ∑ i : Fin S.card, ‖b i‖ ^ 2 *
                    (∑ j : Fin S.card, Real.exp (-((eS i : ℝ) - (eS j : ℝ)) ^ 2 / 4)) := by
                have hhalf : ∀ i j : Fin S.card,
                    ‖b i‖ * ‖b j‖ * Real.exp (-((eS i : ℝ) - (eS j : ℝ)) ^ 2 / 4) ≤
                    (‖b i‖ ^ 2 / 2) * Real.exp (-((eS i : ℝ) - (eS j : ℝ)) ^ 2 / 4) +
                    (‖b j‖ ^ 2 / 2) * Real.exp (-((eS j : ℝ) - (eS i : ℝ)) ^ 2 / 4) := by
                  intro i j
                  have hsym : ((eS j : ℝ) - (eS i : ℝ)) ^ 2 = ((eS i : ℝ) - (eS j : ℝ)) ^ 2 := by ring
                  rw [hsym]
                  nlinarith [sq_nonneg (‖b i‖ - ‖b j‖),
                    Real.exp_pos (-((eS i : ℝ) - (eS j : ℝ)) ^ 2 / 4)]
                calc ∑ i : Fin S.card, ∑ j : Fin S.card,
                      ‖b i‖ * ‖b j‖ * Real.exp (-((eS i : ℝ) - (eS j : ℝ)) ^ 2 / 4)
                    ≤ ∑ i : Fin S.card, ∑ j : Fin S.card,
                        ((‖b i‖ ^ 2 / 2) * Real.exp (-((eS i : ℝ) - (eS j : ℝ)) ^ 2 / 4) +
                         (‖b j‖ ^ 2 / 2) * Real.exp (-((eS j : ℝ) - (eS i : ℝ)) ^ 2 / 4)) :=
                      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hhalf i j
                  _ = ∑ i : Fin S.card, ‖b i‖ ^ 2 *
                        (∑ j : Fin S.card, Real.exp (-((eS i : ℝ) - (eS j : ℝ)) ^ 2 / 4)) := by
                      simp_rw [Finset.sum_add_distrib]
                      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
                        (f := fun i j => (‖b j‖ ^ 2 / 2) * Real.exp (-((eS j : ℝ) - (eS i : ℝ)) ^ 2 / 4))]
                      rw [← Finset.sum_add_distrib]
                      refine Finset.sum_congr rfl fun i _ => ?_
                      rw [← Finset.mul_sum]
                      ring
              refine hschur.trans ?_
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun i _ => ?_
              rw [mul_comm (10 : ℝ)]
              refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
              have hreindex : (∑ j : Fin S.card, Real.exp (-((eS i : ℝ) - (eS j : ℝ)) ^ 2 / 4)) =
                  ∑ r ∈ S, Real.exp (-((eS i : ℝ) - r) ^ 2 / 4) := by
                rw [← Finset.sum_attach S]
                exact Fintype.sum_equiv eS _ _ fun _ => rfl
              rw [hreindex]
              exact sum_exp_neg_sq_div4_well_spaced S (eS i : ℝ) hS_sep
            · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin S.card)))
                (f := fun i => ‖b i‖)
              simpa [Fintype.card_fin] using hcs
        _ = (10 * C₁ * P + C₁ * (S.card : ℝ) * P *
              Real.exp (-c * Real.log P / D_T) * (Real.log T) ^ k) *
              ∑ i : Fin S.card, ‖b i‖ ^ 2 := by ring
    -- Step 6: Multiply by `exp 1 < 3`
    have he1 : Real.exp 1 ≤ 3 := (lt_trans Real.exp_one_lt_d9 (by norm_num)).le
    have hcoeff : Real.exp 1 * (10 * C₁ * P + C₁ * (S.card : ℝ) * P *
        Real.exp (-c * Real.log P / D_T) * (Real.log T) ^ k) ≤ D := by
      dsimp only [D]
      nlinarith [he1, mul_nonneg hC₁_pos.le hPpos.le,
        show 0 ≤ C₁ * (S.card : ℝ) * P *
          Real.exp (-c * Real.log P / D_T) * (Real.log T) ^ k by positivity]
    exact hLHS_le.trans ((mul_le_mul_of_nonneg_left htsum_bound (Real.exp_pos 1).le).trans
      (by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hcoeff (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
  -- Apply `DualityPrincipleStatement` to the transpose matrix `y j i = x i j`
  let y : Fin I_P.card → Fin S.card → ℂ := fun j i => x i j
  have hprimal := hDual I_P.card S.card y D hD_nn hdual_bound
  -- Evaluate `hprimal` at `α j = a p / (p * √(log p))`
  let α : Fin I_P.card → ℂ := fun j =>
    a (eP j : ℕ) / (((((eP j : ℕ) : ℝ) * Real.sqrt (Real.log ((eP j : ℕ) : ℝ))) : ℝ) : ℂ)
  have hprimal_α := hprimal α
  have hLHS_eq : (∑ i : Fin S.card, ‖∑ j : Fin I_P.card, α j * y j i‖ ^ 2) =
      ∑ t ∈ S, ‖mrPrimeDyadicPoly a P t‖ ^ 2 := by
    rw [← Finset.sum_attach S]
    refine Fintype.sum_equiv eS _ _ fun i => ?_
    congr 2
    unfold mrPrimeDyadicPoly
    rw [← Finset.sum_attach I_P]
    refine Fintype.sum_equiv eP _ _ fun j => ?_
    set p : ℕ := (eP j : ℕ)
    set t : ℝ := (eS i : ℝ)
    have hp_mem : p ∈ I_P := (eP j).2
    have hp_ge2 : 2 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp_mem).1).1
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
    have hlog_pos : 0 < Real.log (p : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < p))
    have hsq_ne : ((Real.sqrt (Real.log (p : ℝ)) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hlog_pos).ne'
    have hcpow : (p : ℂ) ^ ((1 : ℂ) + (t : ℂ) * I) = (p : ℂ) * (p : ℂ) ^ ((t : ℂ) * I) := by
      rw [Complex.cpow_add _ _ hp_ne, Complex.cpow_one]
    have hcpow_neg : (p : ℂ) ^ (-((t : ℂ) * I)) = ((p : ℂ) ^ ((t : ℂ) * I))⁻¹ :=
      Complex.cpow_neg _ _
    simp only [α, y, x, p, t]
    rw [hcpow, hcpow_neg, Complex.ofReal_mul, Complex.ofReal_natCast, div_mul_eq_mul_div]
    rw [show a p * (((Real.sqrt (Real.log (p : ℝ)) : ℝ) : ℂ) * ((p : ℂ) ^ ((t : ℂ) * I))⁻¹) =
        (a p * ((p : ℂ) ^ ((t : ℂ) * I))⁻¹) * ((Real.sqrt (Real.log (p : ℝ)) : ℝ) : ℂ) by ring]
    rw [mul_div_mul_right _ _ hsq_ne, ← div_eq_mul_inv, div_div, mul_comm _ (p : ℂ)]
  have hRHS_eq : (∑ j : Fin I_P.card, ‖α j‖ ^ 2) =
      ∑ p ∈ I_P, ‖a p‖ ^ 2 / ((p : ℝ) ^ 2 * Real.log (p : ℝ)) := by
    rw [← Finset.sum_attach I_P]
    refine Fintype.sum_equiv eP _ _ fun j => ?_
    set p : ℕ := (eP j : ℕ)
    have hp_mem : p ∈ I_P := (eP j).2
    have hp_ge2 : 2 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp_mem).1).1
    have hlog_pos : 0 < Real.log (p : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < p))
    simp only [α, p]
    rw [norm_div, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg p) (Real.sqrt_nonneg _)),
      div_pow, mul_pow, Real.sq_sqrt hlog_pos.le]
  rw [← hLHS_eq, ← hRHS_eq]
  exact hprimal_α

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare.Section83
