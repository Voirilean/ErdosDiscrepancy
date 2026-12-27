import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound.HalaszProp
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound.PrimeSum
import ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux.MontgomeryVaughan
import SelbergSieve.Impl.GreenTao.ChenCount.SiftedLower.BFI.BombieriVinogradov.LargeConductors.TypeIIParts.ShortChebyshev.Main
import SelbergSieve.Impl.GreenTao.ChenCount.SiftedLower.BFI.BombieriVinogradov.ZeroFreeRegion.DirichletGrowth
import SelbergSieve.Impl.GreenTao.ChenCount.SiftedLower.SieveDensity.MertensFirst

/-!
# Halász bound for the inclusion–exclusion sum at `t₁` (MRT eq. (A.9))

Matomäki–Radziwiłł–Tao, *An averaged form of Chowla's conjecture*
(`arXiv:1503.05121v3`), pp. 25–28.

For every `I ⊆ {1,…,J}` the function `n ↦ g_I(n) f(n) n^{-it₁}` is completely
multiplicative, so GHS Proposition 2.1 applies to it with `y = Q_J` and `T = (log X)^2`.
The signed sum over `I` only touches the smooth Euler product, where Lemma A.8 bounds
each interval factor. The remaining two sums over `Λ_ℓ` are controlled by a mean value
theorem with weight `Λ(m)` (not `Λ(m)^2`), and the Euler product by the maximum modulus
principle.

The interval conditions force `Q_J > (log X / 2)^48`, so `y ≥ 4 (log X)^4` for large `X`;
this is what allows the mean value theorem to be used with `T = (log X)^2`.
-/

noncomputable section

open scoped BigOperators Classical
open MeasureTheory
open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.Defs

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound

/-- MRT eq. (A.9): the inclusion–exclusion sum at the distinguished frequency `t₁`. -/
def HalaszSummatoryBoundStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (η X₀ X M t₁ : ℝ) (P Q : ℕ → ℝ) (J : ℕ) (f : ℕ → ℂ),
      ValidIntervals η X₀ P Q J →
      Real.sqrt X ≤ X₀ → X₀ ≤ X →
      IsCompletelyMultiplicative f →
      (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) →
      |t₁| ≤ X / 2 + (Real.log X) ^ (1 / 16 : ℝ) →
      primeDist f t₁ X < (1 / 8 : ℝ) * Real.log (Real.log X) →
      0 ≤ M →
      (∀ u : ℝ, |u| ≤ X → M ≤ primeDist f u X) →
      (1 / X) * ‖∑ I ∈ (Finset.Icc 1 J).powerset,
          (-1 : ℂ) ^ I.card * subsetSummatory P Q I f t₁ X‖ ≤
        C * (Real.exp (-(M / 2)) + (Real.log X) ^ (-(1 / 16 : ℝ)))

namespace HalaszBoundAux

open Selberg.HeightPlancherel
open ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux
  (plancherel_norm_sq integrable_FT_of_contDiff_two_of_supp integrable_norm_sq_of_supp
    integrable_norm_sq_FT)

/-! ### A mean value theorem with von Mangoldt weight (GHS Lemma 2.6) -/

set_option maxHeartbeats 2000000 in
theorem primeMeanValue :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ), 2 ≤ T → ∀ (S : Finset ℕ),
      (∀ m ∈ S, 4 * T ^ 2 ≤ (m : ℝ)) → ∀ (b : ℕ → ℂ) (a : ℕ → ℝ),
      (∀ m ∈ S, ‖b m‖ ≤ a m * ArithmeticFunction.vonMangoldt m) →
      (∫ t in (-T)..T,
          ‖∑ m ∈ S, b m *
            Complex.exp (-((t : ℂ) * (Real.log (m : ℝ) : ℂ)) * Complex.I)‖ ^ 2) ≤
        C * ∑ m ∈ S, a m ^ 2 * ArithmeticFunction.vonMangoldt m * (m : ℝ) := by
  obtain ⟨CΛ, hCΛ0, hCΛ⟩ := Selberg.short_interval_chebyshev
  refine ⟨72 * Real.pi * (CΛ + 1), by positivity, fun T hT S hS b a hb => ?_⟩
  have hT0 : 0 < T := by linarith
  set δ : ℝ := 1 / (2 * T) with hδ
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδ4 : δ ≤ 1 / 4 := by
    rw [hδ]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  let χ : ContDiffBump (0 : ℝ) := ⟨1 / (4 * T), δ, by positivity, by
    rw [hδ]; exact one_div_lt_one_div_of_lt (by positivity) (by linarith)⟩
  have hχ0 : ∀ x, 0 ≤ χ x := fun x => χ.nonneg
  have hχ1 : ∀ x, χ x ≤ 1 := fun x => χ.le_one
  have hχsupp : ∀ x : ℝ, δ ≤ |x| → χ x = 0 := by
    intro x hx
    apply χ.zero_of_le_dist
    rw [dist_zero_right, Real.norm_eq_abs]
    exact hx
  have hχone : ∀ x : ℝ, |x| ≤ 1 / (4 * T) → χ x = 1 := by
    intro x hx
    apply χ.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    exact hx
  have hχcont : Continuous (fun x => χ x) := χ.continuous
  have hχint : Integrable (fun x => χ x) := χ.integrable
  have hχcd : ContDiff ℝ 2 (fun x : ℝ => ((χ x : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp χ.contDiff
  -- integrals of the bump
  have hχlow : δ ≤ ∫ x, χ x := by
    have h1 : ∫ x, Set.indicator (Set.Icc (-(1 / (4 * T))) (1 / (4 * T)))
        (fun _ => (1 : ℝ)) x = δ := by
      rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
        Real.volume_Icc, ENNReal.toReal_ofReal (by
          have : 0 ≤ 1 / (4 * T) := by positivity
          linarith), hδ]
      field_simp
      ring
    rw [← h1]
    refine integral_mono ((integrable_indicator_iff measurableSet_Icc).2
      (integrableOn_const.2 (Or.inr measure_Icc_lt_top))) hχint fun x => ?_
    by_cases hx : x ∈ Set.Icc (-(1 / (4 * T))) (1 / (4 * T))
    · rw [Set.indicator_of_mem hx, hχone x (abs_le.2 hx)]
    · rw [Set.indicator_of_not_mem hx]; exact hχ0 x
  have hχsq : ∫ x, χ x ^ 2 ≤ 2 * δ := by
    have h1 : ∫ x, Set.indicator (Set.Icc (-δ) δ) (fun _ => (1 : ℝ)) x = 2 * δ := by
      rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
        Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
      ring
    rw [← h1]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg _)
      ((integrable_indicator_iff measurableSet_Icc).2
        (integrableOn_const.2 (Or.inr measure_Icc_lt_top)))
      (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Set.Icc (-δ) δ
    · rw [Set.indicator_of_mem hx]
      exact pow_le_one₀ (hχ0 x) (hχ1 x)
    · rw [Set.indicator_of_not_mem hx]
      have : δ ≤ |x| := by
        by_contra hc
        exact hx (abs_le.1 (not_le.1 hc).le)
      simp [hχsupp x this]
  have h2δ : 2 * δ = 1 / T := by rw [hδ]; field_simp
  -- the auxiliary function
  set G : ℝ → ℂ := fun w => ∑ m ∈ S, b m * ((χ (w + Real.log (m : ℝ)) : ℝ) : ℂ) with hG
  have hGcd : ContDiff ℝ 2 G := by
    rw [hG]
    refine ContDiff.sum fun m _ => contDiff_const.mul ?_
    exact hχcd.comp (contDiff_id.add contDiff_const)
  have hGcont : Continuous G := hGcd.continuous
  set R : ℝ := ∑ m ∈ S, Real.log (m : ℝ) with hR
  have hmpos : ∀ m ∈ S, (1 : ℝ) ≤ (m : ℝ) := by
    intro m hm
    have := hS m hm
    nlinarith
  have hGsupp : ∀ w, w ∉ Set.Icc (-R - δ) δ → G w = 0 := by
    intro w hw
    rw [hG]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hlog0 : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (hmpos m hm)
    have hlogR : Real.log (m : ℝ) ≤ R := by
      rw [hR]
      exact Finset.single_le_sum (fun k hk => Real.log_nonneg (hmpos k hk)) hm
    have : δ ≤ |w + Real.log (m : ℝ)| := by
      by_contra hc
      have h' := abs_lt.1 (not_le.1 hc)
      exact hw ⟨by linarith [h'.1], by linarith [h'.2]⟩
    simp [hχsupp _ this]
  have hGint : Integrable G :=
    hGcont.integrable_of_hasCompactSupport
      (HasCompactSupport.intro (K := Set.Icc (-R - δ) δ) isCompact_Icc hGsupp)
  have hFTint : Integrable (FT G) := integrable_FT_of_contDiff_two_of_supp hGcd hGsupp
  -- Fourier transform of `G`
  set hc : ℝ → ℂ := fun x => ((χ x : ℝ) : ℂ) with hhc
  have hexpcont : ∀ t c : ℝ, Continuous
      (fun x : ℝ => Complex.exp ((t : ℂ) * ((x : ℂ) + (c : ℂ)) * Complex.I)) := by
    intro t c; fun_prop
  have hint : ∀ t c : ℝ, Integrable
      (fun x : ℝ => hc x * Complex.exp ((t : ℂ) * ((x : ℂ) + (c : ℂ)) * Complex.I)) := by
    intro t c
    refine Continuous.integrable_of_hasCompactSupport
      ((Complex.continuous_ofReal.comp hχcont).mul (hexpcont t c)) ?_
    refine HasCompactSupport.intro (K := Set.Icc (-δ) δ) isCompact_Icc fun x hx => ?_
    have : δ ≤ |x| := by
      by_contra h
      exact hx (abs_le.1 (not_le.1 h).le)
    simp [hhc, hχsupp x this]
  set H : ℝ → ℂ := fun t => ∫ x : ℝ, hc x * Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) with hH
  have hHint : ∀ t : ℝ, Integrable
      (fun x : ℝ => hc x * Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) := by
    intro t
    have := hint t 0
    simpa only [Complex.ofReal_zero, add_zero] using this
  have hFT : ∀ t : ℝ, FT G t = H t * ∑ m ∈ S, b m *
      Complex.exp (-((t : ℂ) * (Real.log (m : ℝ) : ℂ)) * Complex.I) := by
    intro t
    have hterm : ∀ m : ℕ,
        (fun w : ℝ => hc (w + Real.log (m : ℝ)) * Complex.exp ((t : ℂ) * (w : ℂ) * Complex.I)) =
          fun w : ℝ => (fun x : ℝ => hc x * Complex.exp
            ((t : ℂ) * ((x : ℂ) + ((-Real.log (m : ℝ) : ℝ) : ℂ)) * Complex.I))
              (w + Real.log (m : ℝ)) := by
      intro m
      funext w
      simp only
      congr 3
      push_cast
      ring
    have hintm : ∀ m ∈ S, Integrable (fun w : ℝ => b m *
        (hc (w + Real.log (m : ℝ)) * Complex.exp ((t : ℂ) * (w : ℂ) * Complex.I))) := by
      intro m _
      refine Integrable.const_mul ?_ _
      rw [hterm m]
      exact (hint t (-Real.log (m : ℝ))).comp_add_right (Real.log (m : ℝ))
    have h1 : FT G t = ∑ m ∈ S, b m *
        ∫ w : ℝ, hc (w + Real.log (m : ℝ)) * Complex.exp ((t : ℂ) * (w : ℂ) * Complex.I) := by
      unfold FT
      rw [show (fun w : ℝ => G w * Complex.exp ((t : ℂ) * (w : ℂ) * Complex.I)) =
          fun w : ℝ => ∑ m ∈ S, b m *
            (hc (w + Real.log (m : ℝ)) * Complex.exp ((t : ℂ) * (w : ℂ) * Complex.I)) by
        funext w
        rw [hG, Finset.sum_mul]
        exact Finset.sum_congr rfl fun m _ => by rw [hhc]; ring]
      rw [integral_finset_sum _ hintm]
      exact Finset.sum_congr rfl fun m _ => integral_mul_left _ _
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have h2 : (∫ w : ℝ, hc (w + Real.log (m : ℝ)) *
        Complex.exp ((t : ℂ) * (w : ℂ) * Complex.I)) =
        H t * Complex.exp (-((t : ℂ) * (Real.log (m : ℝ) : ℂ)) * Complex.I) := by
      rw [hterm m]
      rw [integral_add_right_eq_self (fun x : ℝ => hc x * Complex.exp
        ((t : ℂ) * ((x : ℂ) + ((-Real.log (m : ℝ) : ℝ) : ℂ)) * Complex.I)) (Real.log (m : ℝ))]
      rw [hH]
      simp only
      rw [← integral_mul_right]
      congr 1
      funext x
      beta_reduce
      rw [mul_assoc (hc x), ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [h2]; ring
  -- lower bound for `H`
  have hHlow : ∀ t : ℝ, |t| ≤ T → 7 / 8 * δ ≤ ‖H t‖ := by
    intro t ht
    refine le_trans ?_ (Complex.re_le_abs (H t))
    have hre : (H t).re = ∫ x : ℝ, χ x * Real.cos (t * x) := by
      have h0 := integral_re (𝕜 := ℂ) (hHint t)
      simp only [RCLike.re_to_complex] at h0
      rw [hH]
      simp only
      rw [← h0]
      congr 1
      funext x
      rw [hhc]
      simp only
      rw [Complex.re_ofReal_mul, ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re]
    rw [hre]
    calc 7 / 8 * δ ≤ 7 / 8 * ∫ x, χ x := by linarith
      _ = ∫ x, 7 / 8 * χ x := (integral_mul_left _ _).symm
      _ ≤ ∫ x, χ x * Real.cos (t * x) := by
        refine integral_mono (hχint.const_mul _) ?_ fun x => ?_
        · refine Continuous.integrable_of_hasCompactSupport (hχcont.mul (by fun_prop)) ?_
          refine HasCompactSupport.intro (K := Set.Icc (-δ) δ) isCompact_Icc fun x hx => ?_
          have : δ ≤ |x| := by
            by_contra h
            exact hx (abs_le.1 (not_le.1 h).le)
          simp [hχsupp x this]
        · by_cases hx : δ ≤ |x|
          · simp [hχsupp x hx]
          · have hx' : |x| ≤ δ := (not_le.1 hx).le
            have htx : |t * x| ≤ 1 / 2 := by
              rw [abs_mul]
              calc |t| * |x| ≤ T * δ := mul_le_mul ht hx' (abs_nonneg _) hT0.le
                _ = 1 / 2 := by rw [hδ]; field_simp; ring
            have hsq : (t * x) ^ 2 ≤ 1 / 4 := by
              have := pow_le_pow_left₀ (abs_nonneg _) htx 2
              rw [sq_abs] at this
              linarith
            have hcos := Real.one_sub_sq_div_two_le_cos (x := t * x)
            have h78 : 7 / 8 ≤ Real.cos (t * x) := by linarith
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_left h78 (hχ0 x)
  -- pointwise bound for `G`
  have hGbd : ∀ w : ℝ, ‖G w‖ ^ 2 ≤ 6 * (CΛ + 1) / T *
      ∑ m ∈ S, a m ^ 2 * ArithmeticFunction.vonMangoldt m * (m : ℝ) *
        χ (w + Real.log (m : ℝ)) ^ 2 := by
    intro w
    set W := S.filter (fun m : ℕ => χ (w + Real.log (m : ℝ)) ≠ 0) with hW
    have hrhs0 : 0 ≤ 6 * (CΛ + 1) / T *
        ∑ m ∈ S, a m ^ 2 * ArithmeticFunction.vonMangoldt m * (m : ℝ) *
          χ (w + Real.log (m : ℝ)) ^ 2 := by
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ => ?_)
      have := ArithmeticFunction.vonMangoldt_nonneg (n := m)
      positivity
    have hGW : G w = ∑ m ∈ W, b m * ((χ (w + Real.log (m : ℝ)) : ℝ) : ℂ) := by
      rw [hG, hW]
      simp only
      rw [Finset.sum_filter_of_ne]
      intro m _ hne h0
      apply hne
      rw [h0]
      simp
    rcases W.eq_empty_or_nonempty with hWe | ⟨m₀, hm₀⟩
    · rw [hGW, hWe]
      simpa using hrhs0
    set x : ℝ := Real.exp (-w) with hx
    have hx0 : 0 < x := Real.exp_pos _
    have hWmem : ∀ m ∈ W, m ∈ S ∧ x * (1 - δ) ≤ (m : ℝ) ∧ (m : ℝ) ≤ x * (1 + 1 / T) := by
      intro m hm
      rw [hW, Finset.mem_filter] at hm
      obtain ⟨hmS, hne⟩ := hm
      have hlt : |w + Real.log (m : ℝ)| < δ := by
        by_contra h
        exact hne (hχsupp _ (not_lt.1 h))
      have hm0 : (0 : ℝ) < m := lt_of_lt_of_le one_pos (hmpos m hmS)
      have hmx : (m : ℝ) = x * Real.exp (w + Real.log (m : ℝ)) := by
        rw [hx, ← Real.exp_add, neg_add_cancel_left, Real.exp_log hm0]
      have h' := abs_lt.1 hlt
      have hlo : 1 - δ ≤ Real.exp (w + Real.log (m : ℝ)) := by
        have := Real.add_one_le_exp (w + Real.log (m : ℝ))
        linarith [h'.1]
      have hhi : Real.exp (w + Real.log (m : ℝ)) ≤ 1 + 1 / T := by
        have h3 : Real.exp (w + Real.log (m : ℝ)) ≤ Real.exp δ :=
          Real.exp_le_exp.2 h'.2.le
        have h4 := Real.exp_bound_div_one_sub_of_interval hδ0.le (by linarith : δ < 1)
        have h5 : 1 / (1 - δ) ≤ 1 + 2 * δ := by
          rw [div_le_iff₀ (by linarith)]
          nlinarith
        rw [← h2δ]
        exact le_trans h3 (le_trans h4 h5)
      refine ⟨hmS, ?_, ?_⟩
      · calc x * (1 - δ) ≤ x * Real.exp (w + Real.log (m : ℝ)) :=
              mul_le_mul_of_nonneg_left hlo hx0.le
          _ = (m : ℝ) := hmx.symm
      · calc (m : ℝ) = x * Real.exp (w + Real.log (m : ℝ)) := hmx
          _ ≤ x * (1 + 1 / T) := mul_le_mul_of_nonneg_left hhi hx0.le
    have h1T : 1 / T ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hT
    have h1T0 : 0 ≤ 1 / T := by positivity
    have hxlow : 2 * T ^ 2 ≤ x := by
      obtain ⟨hmS, _, hhi⟩ := hWmem m₀ hm₀
      have h4 := hS m₀ hmS
      have : x * (1 + 1 / T) ≤ x * 2 := mul_le_mul_of_nonneg_left (by linarith) hx0.le
      linarith
    have hx8 : 8 ≤ x := by nlinarith
    have hxT : T ≤ x := by nlinarith
    have hxTdiv : 1 ≤ x / T := by rwa [le_div_iff₀ hT0, one_mul]
    have hxT2 : x / T ≤ x / 2 := div_le_div_of_nonneg_left hx0.le (by norm_num) hT
    set h' : ℕ := ⌈2 * x / T⌉₊ with hh'
    set Y : ℕ := ⌊x * (1 + 1 / T)⌋₊ with hY
    have h2xT : 2 * x / T = 2 * (x / T) := by ring
    have hxY : x * (1 + 1 / T) = x + x / T := by ring
    have hh'lo : 2 * x / T ≤ (h' : ℝ) := Nat.le_ceil _
    have hh'hi : (h' : ℝ) < 2 * x / T + 1 := Nat.ceil_lt_add_one (by positivity)
    have hYhi : (Y : ℝ) ≤ x * (1 + 1 / T) := Nat.floor_le (by positivity)
    have hYlo : x * (1 + 1 / T) < (Y : ℝ) + 1 := Nat.lt_floor_add_one _
    have h1h : 1 ≤ h' := by
      rw [hh']
      exact Nat.one_le_iff_ne_zero.2 (by
        rw [Ne, Nat.ceil_eq_zero, not_le]
        positivity)
    have hhY : h' ≤ Y := by
      have : (h' : ℝ) < (Y : ℝ) + 1 := by
        rw [h2xT] at hh'hi
        rw [hxY] at hYlo
        linarith
      have : h' < Y + 1 := by exact_mod_cast this
      omega
    have hYh : Y ≤ h' ^ 2 := by
      have h1 : (Y : ℝ) ≤ (h' : ℝ) ^ 2 := by
        have h2 : (2 * x / T) ^ 2 ≤ (h' : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hh'lo 2
        have h3 : 8 * x ≤ (2 * x / T) ^ 2 := by
          rw [div_pow, le_div_iff₀ (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_left hxlow hx0.le]
        rw [hxY] at hYhi
        linarith
      exact_mod_cast h1
    have hsub : W ⊆ Finset.Ioc (Y - h') Y := by
      intro m hm
      obtain ⟨_, hlo, hhi⟩ := hWmem m hm
      rw [Finset.mem_Ioc]
      refine ⟨?_, Nat.le_floor hhi⟩
      have h1 : ((Y - h' : ℕ) : ℝ) < (m : ℝ) := by
        rw [Nat.cast_sub hhY]
        have h2 : x * δ = x / T / 2 := by rw [hδ]; ring
        have h3 : 0 < x / T := by positivity
        rw [hxY] at hYhi
        rw [h2xT] at hh'lo
        nlinarith
      exact_mod_cast h1
    have hΛW : ∑ m ∈ W, ArithmeticFunction.vonMangoldt m ≤ (CΛ + 1) * (3 * x / T) := by
      calc ∑ m ∈ W, ArithmeticFunction.vonMangoldt m
          ≤ ∑ m ∈ Finset.Ioc (Y - h') Y, ArithmeticFunction.vonMangoldt m :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
        _ ≤ CΛ * (h' : ℝ) := hCΛ Y h' h1h hhY hYh
        _ ≤ (CΛ + 1) * (3 * x / T) := by
          refine mul_le_mul (by linarith) ?_ (Nat.cast_nonneg _) (by linarith)
          have : 3 * x / T = 3 * (x / T) := by ring
          rw [h2xT] at hh'hi
          linarith
    have hnorm : ‖G w‖ ≤ ∑ m ∈ W,
        a m * ArithmeticFunction.vonMangoldt m * χ (w + Real.log (m : ℝ)) := by
      rw [hGW]
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun m hm => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hχ0 _)]
      exact mul_le_mul_of_nonneg_right (hb m (hWmem m hm).1) (hχ0 _)
    have hCS : (∑ m ∈ W,
        a m * ArithmeticFunction.vonMangoldt m * χ (w + Real.log (m : ℝ))) ^ 2 ≤
        (∑ m ∈ W, ArithmeticFunction.vonMangoldt m) *
          ∑ m ∈ W, a m ^ 2 * ArithmeticFunction.vonMangoldt m *
            χ (w + Real.log (m : ℝ)) ^ 2 := by
      refine Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul W
        (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg) (fun m _ => ?_) (fun m _ => ?_)
      · exact mul_nonneg (mul_nonneg (sq_nonneg _) ArithmeticFunction.vonMangoldt_nonneg)
          (sq_nonneg _)
      · ring
    have hsq : ‖G w‖ ^ 2 ≤ (∑ m ∈ W, ArithmeticFunction.vonMangoldt m) *
        ∑ m ∈ W, a m ^ 2 * ArithmeticFunction.vonMangoldt m *
          χ (w + Real.log (m : ℝ)) ^ 2 :=
      le_trans (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) hCS
    refine le_trans hsq ?_
    have hsum0 : 0 ≤ ∑ m ∈ W, a m ^ 2 * ArithmeticFunction.vonMangoldt m *
        χ (w + Real.log (m : ℝ)) ^ 2 :=
      Finset.sum_nonneg fun m _ => mul_nonneg
        (mul_nonneg (sq_nonneg _) ArithmeticFunction.vonMangoldt_nonneg) (sq_nonneg _)
    refine le_trans (mul_le_mul_of_nonneg_right hΛW hsum0) ?_
    have hstep : (CΛ + 1) * (3 * x / T) * ∑ m ∈ W, a m ^ 2 *
          ArithmeticFunction.vonMangoldt m * χ (w + Real.log (m : ℝ)) ^ 2 ≤
        6 * (CΛ + 1) / T * ∑ m ∈ W, a m ^ 2 * ArithmeticFunction.vonMangoldt m * (m : ℝ) *
          χ (w + Real.log (m : ℝ)) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun m hm => ?_
      have hxm : x ≤ 2 * (m : ℝ) := by
        obtain ⟨_, hlo, _⟩ := hWmem m hm
        have : x * (1 / 2) ≤ x * (1 - δ) := mul_le_mul_of_nonneg_left (by linarith) hx0.le
        linarith
      set A : ℝ := a m ^ 2 * ArithmeticFunction.vonMangoldt m *
        χ (w + Real.log (m : ℝ)) ^ 2 with hA
      have hA0 : 0 ≤ A := mul_nonneg
        (mul_nonneg (sq_nonneg _) ArithmeticFunction.vonMangoldt_nonneg) (sq_nonneg _)
      have hrw : a m ^ 2 * ArithmeticFunction.vonMangoldt m * (m : ℝ) *
          χ (w + Real.log (m : ℝ)) ^ 2 = A * (m : ℝ) := by rw [hA]; ring
      rw [hrw]
      have hk : 0 ≤ (CΛ + 1) / T := div_nonneg (by linarith) hT0.le
      have e1 : (CΛ + 1) * (3 * x / T) * A = ((CΛ + 1) / T * A) * (3 * x) := by ring
      have e2 : 6 * (CΛ + 1) / T * (A * (m : ℝ)) = ((CΛ + 1) / T * A) * (6 * m) := by ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hk hA0)
    refine le_trans hstep (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun m _ _ => ?_
    have := ArithmeticFunction.vonMangoldt_nonneg (n := m)
    positivity
  -- assembly
  set Sa : ℝ := ∑ m ∈ S, a m ^ 2 * ArithmeticFunction.vonMangoldt m * (m : ℝ) with hSadef
  have hSa0 : 0 ≤ Sa := Finset.sum_nonneg fun m _ => by
    have := ArithmeticFunction.vonMangoldt_nonneg (n := m)
    positivity
  have hχsqint : Integrable (fun x => χ x ^ 2) := by
    refine Continuous.integrable_of_hasCompactSupport (hχcont.pow 2) ?_
    refine HasCompactSupport.intro (K := Set.Icc (-δ) δ) isCompact_Icc fun x hx => ?_
    have : δ ≤ |x| := by
      by_contra h
      exact hx (abs_le.1 (not_le.1 h).le)
    simp [hχsupp x this]
  have hGsqint : Integrable (fun w => ‖G w‖ ^ 2) :=
    integrable_norm_sq_of_supp hGcont hGsupp
  have hGsq : ∫ w, ‖G w‖ ^ 2 ≤ 6 * (CΛ + 1) / T ^ 2 * Sa := by
    have hmi : ∀ m ∈ S, Integrable (fun w => a m ^ 2 * ArithmeticFunction.vonMangoldt m *
        (m : ℝ) * χ (w + Real.log (m : ℝ)) ^ 2) := fun m _ =>
      (hχsqint.comp_add_right (Real.log (m : ℝ))).const_mul _
    calc ∫ w, ‖G w‖ ^ 2
        ≤ ∫ w, 6 * (CΛ + 1) / T * ∑ m ∈ S, a m ^ 2 * ArithmeticFunction.vonMangoldt m *
            (m : ℝ) * χ (w + Real.log (m : ℝ)) ^ 2 :=
          integral_mono hGsqint ((integrable_finset_sum _ hmi).const_mul _) hGbd
      _ = 6 * (CΛ + 1) / T * ∑ m ∈ S, a m ^ 2 * ArithmeticFunction.vonMangoldt m *
            (m : ℝ) * ∫ x, χ x ^ 2 := by
          rw [integral_mul_left, integral_finset_sum _ hmi]
          congr 1
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [integral_mul_left,
            integral_add_right_eq_self (fun x => χ x ^ 2) (Real.log (m : ℝ))]
      _ = 6 * (CΛ + 1) / T * (Sa * ∫ x, χ x ^ 2) := by rw [hSadef, Finset.sum_mul]
      _ ≤ 6 * (CΛ + 1) / T * (Sa * (1 / T)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hSa0) (by positivity)
          rw [← h2δ]; exact hχsq
      _ = 6 * (CΛ + 1) / T ^ 2 * Sa := by ring
  set F : ℝ → ℂ := fun t => ∑ m ∈ S, b m *
    Complex.exp (-((t : ℂ) * (Real.log (m : ℝ) : ℂ)) * Complex.I) with hF
  have hFcont : Continuous F := by
    rw [hF]
    exact continuous_finset_sum _ fun m _ => by fun_prop
  have hFTcont : Continuous (FT G) := continuous_FT hGint
  have hFTsqint : Integrable (fun t => ‖FT G t‖ ^ 2) := integrable_norm_sq_FT hGint hFTint
  have hpt : ∀ t ∈ Set.Icc (-T) T, ‖F t‖ ^ 2 ≤ 6 * T ^ 2 * ‖FT G t‖ ^ 2 := by
    intro t ht
    have htT : |t| ≤ T := abs_le.2 ht
    have h1 : 7 / 8 * δ * ‖F t‖ ≤ ‖FT G t‖ := by
      rw [hFT t, norm_mul]
      exact mul_le_mul_of_nonneg_right (hHlow t htT) (norm_nonneg _)
    have h2 : ‖F t‖ ≤ 16 / 7 * T * ‖FT G t‖ := by
      have e : ‖F t‖ = 16 / 7 * T * (7 / 8 * δ * ‖F t‖) := by
        rw [hδ]; field_simp; ring
      calc ‖F t‖ = 16 / 7 * T * (7 / 8 * δ * ‖F t‖) := e
        _ ≤ 16 / 7 * T * ‖FT G t‖ := mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    refine le_trans h3 ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    nlinarith [sq_nonneg T]
  have hTT : -T ≤ T := by linarith
  calc (∫ t in (-T)..T, ‖F t‖ ^ 2)
      ≤ ∫ t in (-T)..T, 6 * T ^ 2 * ‖FT G t‖ ^ 2 :=
        intervalIntegral.integral_mono_on hTT
          ((hFcont.norm.pow 2).intervalIntegrable _ _)
          ((continuous_const.mul (hFTcont.norm.pow 2)).intervalIntegrable _ _) hpt
    _ = 6 * T ^ 2 * ∫ t in (-T)..T, ‖FT G t‖ ^ 2 := intervalIntegral.integral_const_mul _ _
    _ ≤ 6 * T ^ 2 * ∫ t, ‖FT G t‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [intervalIntegral.integral_of_le hTT]
        exact setIntegral_le_integral hFTsqint
          (Filter.Eventually.of_forall fun t => sq_nonneg _)
    _ = 6 * T ^ 2 * (2 * Real.pi * ∫ w, ‖G w‖ ^ 2) := by
        rw [plancherel_norm_sq hGint hGcont hFTint]
    _ ≤ 6 * T ^ 2 * (2 * Real.pi * (6 * (CΛ + 1) / T ^ 2 * Sa)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hGsq (by positivity)) (by positivity)
    _ = 72 * Real.pi * (CΛ + 1) * Sa := by field_simp; ring

/-! ### Euler products -/

/-- The local logarithm `-log (1 - h(p) p^{-w})`. -/
def ell (h : ℕ → ℂ) (w : ℂ) (p : ℕ) : ℂ := -Complex.log (1 - h p * (p : ℂ) ^ (-w))

lemma norm_z_le {h : ℕ → ℂ} (hb : ∀ n : ℕ, 1 ≤ n → ‖h n‖ ≤ 1) {p : ℕ} (hp : p.Prime)
    (w : ℂ) : ‖h p * (p : ℂ) ^ (-w)‖ ≤ (p : ℝ) ^ (-w.re) := by
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]
  exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hb p hp.one_lt.le)

lemma rpow_prime_le_three_quarters {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 3 / 4 ≤ σ) :
    (p : ℝ) ^ (-σ) ≤ 3 / 4 := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h3 : (p : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-σ) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) h2 (by linarith)
  have h4 : (2 : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-(1 / 2) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h5 : (2 : ℝ) ^ (-(1 / 2) : ℝ) ≤ 3 / 4 := by
    have hsq : ((2 : ℝ) ^ (-(1 / 2) : ℝ)) ^ 2 = 1 / 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num [Real.rpow_neg_one]
    have h0 : 0 ≤ (2 : ℝ) ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (by norm_num) _
    nlinarith
  linarith

lemma rpow_sq_le {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 3 / 4 ≤ σ) :
    ((p : ℝ) ^ (-σ)) ^ 2 ≤ (p : ℝ) ^ (-(3 / 2) : ℝ) := by
  have h1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have h0 : (0 : ℝ) ≤ p := by linarith
  rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
  refine Real.rpow_le_rpow_of_exponent_le h1 ?_
  push_cast
  linarith

lemma norm_ell_sub_le {h : ℕ → ℂ} (hb : ∀ n : ℕ, 1 ≤ n → ‖h n‖ ≤ 1) {p : ℕ} (hp : p.Prime)
    {w : ℂ} (hw : 3 / 4 ≤ w.re) :
    ‖ell h w p - h p * (p : ℂ) ^ (-w)‖ ≤ 2 * (p : ℝ) ^ (-(3 / 2) : ℝ) := by
  set z := h p * (p : ℂ) ^ (-w) with hz
  have hzp : ‖z‖ ≤ (p : ℝ) ^ (-w.re) := norm_z_le hb hp w
  have hz34 : ‖z‖ ≤ 3 / 4 := le_trans hzp (rpow_prime_le_three_quarters hp hw)
  have hz1 : ‖-z‖ < 1 := by rw [norm_neg]; linarith
  have h1 := Complex.norm_log_one_add_sub_self_le hz1
  rw [norm_neg] at h1
  have e : ell h w p - z = -(Complex.log (1 + -z) - -z) := by
    unfold ell
    rw [← hz, ← sub_eq_add_neg]
    ring
  rw [e, norm_neg]
  refine le_trans h1 ?_
  have h2 : (1 - ‖z‖)⁻¹ ≤ 4 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have h3 : ‖z‖ ^ 2 ≤ (p : ℝ) ^ (-(3 / 2) : ℝ) :=
    le_trans (pow_le_pow_left₀ (norm_nonneg _) hzp 2) (rpow_sq_le hp hw)
  have h4 : ‖z‖ ^ 2 * (1 - ‖z‖)⁻¹ ≤ (p : ℝ) ^ (-(3 / 2) : ℝ) * 4 :=
    mul_le_mul h3 h2 (inv_nonneg.2 (by linarith))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  linarith

lemma norm_ell_le {h : ℕ → ℂ} (hb : ∀ n : ℕ, 1 ≤ n → ‖h n‖ ≤ 1) {p : ℕ} (hp : p.Prime)
    {w : ℂ} (hw : 3 / 4 ≤ w.re) :
    ‖ell h w p‖ ≤ (p : ℝ) ^ (-w.re) + 2 * (p : ℝ) ^ (-(3 / 2) : ℝ) := by
  have h1 := norm_ell_sub_le hb hp hw
  have h2 := norm_z_le hb hp w
  have h3 := norm_le_norm_add_norm_sub' (ell h w p) (h p * (p : ℂ) ^ (-w))
  linarith

lemma re_ell_le {h : ℕ → ℂ} (hb : ∀ n : ℕ, 1 ≤ n → ‖h n‖ ≤ 1) {p : ℕ} (hp : p.Prime)
    {w : ℂ} (hw : 3 / 4 ≤ w.re) :
    |(ell h w p).re - (h p * (p : ℂ) ^ (-w)).re| ≤ 2 * (p : ℝ) ^ (-(3 / 2) : ℝ) := by
  rw [← Complex.sub_re]
  exact le_trans (Complex.abs_re_le_abs _) (norm_ell_sub_le hb hp hw)

lemma summable_prime_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-σ)) :=
  (Real.summable_nat_rpow.2 (by linarith : -σ < -1)).comp_injective
    Nat.Primes.coe_nat_injective

lemma summable_ell {h : ℕ → ℂ} (hb : ∀ n : ℕ, 1 ≤ n → ‖h n‖ ≤ 1) {w : ℂ} (hw : 1 < w.re) :
    Summable (fun p : Nat.Primes => ell h w p) := by
  refine Summable.of_norm_bounded
    (fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-w.re) + 2 * ((p : ℕ) : ℝ) ^ (-(3 / 2) : ℝ))
    ((summable_prime_rpow hw).add ((summable_prime_rpow (by norm_num)).mul_left 2))
    fun p => norm_ell_le hb p.2 (by linarith)

lemma ghsL_eq_exp {h : ℕ → ℂ} (hcm : IsCompletelyMultiplicative h)
    (hb : ∀ n : ℕ, 1 ≤ n → ‖h n‖ ≤ 1) (y : ℝ) {w : ℂ} (hw : 1 < w.re) :
    ghsL y h w =
      Complex.exp (∑' p : Nat.Primes, if y < ((p : ℕ) : ℝ) then ell h w p else 0) := by
  have hw0 : -w ≠ 0 := by
    intro h0
    rw [neg_eq_zero] at h0
    rw [h0] at hw
    simp at hw
    linarith
  let φ : ℕ →*₀ ℂ :=
    { toFun := fun n => ghsLarge y h n * (n : ℂ) ^ (-w)
      map_zero' := by simp [ghsLarge_zero]
      map_one' := by simp [ghsLarge_one hcm]
      map_mul' := by
        intro m n
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp [ghsLarge_zero]
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp [ghsLarge_zero]
        simp only
        rw [ghsLarge_mul hcm hm hn, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
        ring }
  have hsum : Summable (fun n => ‖φ n‖) := by
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
      (Real.summable_nat_rpow.2 (by linarith : -w.re < -1))
    change ‖ghsLarge y h n * (n : ℂ) ^ (-w)‖ ≤ (n : ℝ) ^ (-w.re)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [ghsLarge_zero]
      exact Real.rpow_nonneg le_rfl _
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos hn, Complex.neg_re]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (ghsLarge_norm_le_one hb n)
  have hprod := EulerProduct.eulerProduct_completely_multiplicative_hasProd (f := φ) hsum
  have hF : Summable (fun p : Nat.Primes =>
      if y < ((p : ℕ) : ℝ) then ell h w p else 0) := by
    refine Summable.of_norm_bounded _ (summable_ell hb hw).norm fun p => ?_
    split_ifs <;> simp
  have hexp := hF.hasSum.cexp
  have heq : (Complex.exp ∘ fun p : Nat.Primes =>
      if y < ((p : ℕ) : ℝ) then ell h w p else 0) =
      fun p : Nat.Primes => (1 - φ (p : ℕ))⁻¹ := by
    funext p
    have hp : (p : ℕ).Prime := p.2
    have hφ : φ (p : ℕ) = ghsLarge y h (p : ℕ) * ((p : ℕ) : ℂ) ^ (-w) := rfl
    have hrough : yRough y (p : ℕ) ↔ y < ((p : ℕ) : ℝ) := by
      constructor
      · intro hr
        exact hr.2 _ hp dvd_rfl
      · intro hy
        refine ⟨hp.ne_zero, fun q hq hqp => ?_⟩
        rw [(Nat.prime_dvd_prime_iff_eq hq hp).1 hqp]
        exact hy
    simp only [Function.comp_apply]
    rw [hφ]
    unfold ghsLarge
    by_cases hy : y < ((p : ℕ) : ℝ)
    · rw [if_pos hy, if_pos (hrough.2 hy)]
      unfold ell
      have hne : 1 - h p * ((p : ℕ) : ℂ) ^ (-w) ≠ 0 := by
        intro h0
        have h1 : h p * ((p : ℕ) : ℂ) ^ (-w) = 1 := (sub_eq_zero.1 h0).symm
        have h2 := le_trans (norm_z_le hb hp w)
          (rpow_prime_le_three_quarters hp (by linarith : 3 / 4 ≤ w.re))
        rw [h1, norm_one] at h2
        linarith
      rw [Complex.exp_neg, Complex.exp_log hne]
    · rw [if_neg hy, if_neg (fun hr => hy (hrough.1 hr))]
      simp
  rw [heq] at hexp
  exact hprod.unique hexp

lemma ghsL_one_eq_exp {h : ℕ → ℂ} (hcm : IsCompletelyMultiplicative h)
    (hb : ∀ n : ℕ, 1 ≤ n → ‖h n‖ ≤ 1) {w : ℂ} (hw : 1 < w.re) :
    ghsL 1 h w = Complex.exp (∑' p : Nat.Primes, ell h w p) := by
  rw [ghsL_eq_exp hcm hb 1 hw]
  congr 1
  refine tsum_congr fun p => ?_
  rw [if_pos]
  exact_mod_cast p.2.one_lt

lemma norm_ghsL_one {h : ℕ → ℂ} (hcm : IsCompletelyMultiplicative h)
    (hb : ∀ n : ℕ, 1 ≤ n → ‖h n‖ ≤ 1) {w : ℂ} (hw : 1 < w.re) :
    ‖ghsL 1 h w‖ = Real.exp (∑' p : Nat.Primes, (ell h w p).re) := by
  rw [ghsL_one_eq_exp hcm hb hw, Complex.norm_eq_abs, Complex.abs_exp,
    Complex.re_tsum (summable_ell hb hw)]

lemma norm_ghsL_le_zeta {h : ℕ → ℂ} (hb : ∀ n : ℕ, 1 ≤ n → ‖h n‖ ≤ 1) (y : ℝ) {w : ℂ}
    (hw : 1 < w.re) : ‖ghsL y h w‖ ≤ 1 + 1 / (w.re - 1) := by
  refine le_trans ?_ (Selberg.tsum_rpow_neg_le hw)
  have hle : ∀ n : ℕ, ‖ghsLarge y h n * (n : ℂ) ^ (-w)‖ ≤
      if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-w.re) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [ghsLarge_zero]
    rw [if_neg hn.ne', norm_mul, Complex.norm_natCast_cpow_of_pos hn, Complex.neg_re]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (ghsLarge_norm_le_one hb n)
  have hs : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-w.re)) := by
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
      (Real.summable_nat_rpow.2 (by linarith : -w.re < -1))
    · split_ifs
      · exact le_rfl
      · exact Real.rpow_nonneg (Nat.cast_nonneg _) _
    · split_ifs
      · exact Real.rpow_nonneg (Nat.cast_nonneg _) _
      · exact le_rfl
  have hs' : Summable (fun n : ℕ => ‖ghsLarge y h n * (n : ℂ) ^ (-w)‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hle hs
  exact le_trans (norm_tsum_le_tsum_norm hs') (tsum_le_tsum hle hs' hs)

lemma exp_tsum_prime_rpow_le {σ : ℝ} (hσ : 1 < σ) :
    Real.exp (∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-σ)) ≤ 1 + 1 / (σ - 1) := by
  set one : ℕ → ℂ := fun _ => 1 with hone
  have hcm : IsCompletelyMultiplicative one := ⟨rfl, fun _ _ _ _ => by simp [hone]⟩
  have hb : ∀ n : ℕ, 1 ≤ n → ‖one n‖ ≤ 1 := fun _ _ => by simp [hone]
  have hre : (σ : ℂ).re = σ := Complex.ofReal_re σ
  have hw : 1 < (σ : ℂ).re := by rwa [hre]
  have h1 := norm_ghsL_le_zeta hb 1 hw
  rw [norm_ghsL_one hcm hb hw, hre] at h1
  refine le_trans (Real.exp_le_exp.2 ?_) h1
  refine tsum_le_tsum (fun p => ?_) (summable_prime_rpow hσ)
    ((Complex.hasSum_re (summable_ell hb hw).hasSum).summable)
  have hp : (p : ℕ).Prime := p.2
  set x : ℝ := ((p : ℕ) : ℝ) ^ (-σ) with hx
  have hx0 : 0 ≤ x := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hx1 : x < 1 := by
    have := rpow_prime_le_three_quarters hp (σ := σ) (by linarith)
    linarith
  have hz : one (p : ℕ) * ((p : ℕ) : ℂ) ^ (-(σ : ℂ)) = (x : ℂ) := by
    rw [hone, hx, Complex.ofReal_cpow (Nat.cast_nonneg _)]
    simp
  unfold ell
  rw [hz, show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_log (by linarith : 0 ≤ 1 - x), ← Complex.ofReal_neg, Complex.ofReal_re]
  have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 - x)
  linarith

/-! ### Lemma A.8 and the signed sum over the interval subsets -/

lemma norm_exp_sub_one_le (A : ℂ) :
    ‖Complex.exp A - 1‖ ≤ Real.exp ((A.re + ‖A‖) / 2) := by
  have h1 : Complex.exp A - 1 =
      Complex.exp (A / 2) * (Complex.exp (A / 2) - Complex.exp (-(A / 2))) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add, add_halves, add_neg_cancel,
      Complex.exp_zero]
  have h2 : ‖Complex.exp (A / 2)‖ = Real.exp (A.re / 2) := by
    rw [Complex.norm_eq_abs, Complex.abs_exp]
    congr 1
    simp
  have h3 : ‖Complex.exp (A / 2) - Complex.exp (-(A / 2))‖ ≤ Real.exp (‖A‖ / 2) := by
    have hsq : ‖Complex.exp (A / 2) - Complex.exp (-(A / 2))‖ ^ 2 =
        Real.exp A.re + Real.exp (-A.re) - 2 * Real.cos A.im := by
      have hre : (A / 2).re = A.re / 2 := by simp
      have him : (A / 2).im = A.im / 2 := by simp
      rw [Complex.norm_eq_abs, Complex.sq_abs, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.exp_re, Complex.exp_im,
        Complex.neg_re, Complex.neg_im, Real.cos_neg, Real.sin_neg, hre, him]
      have ea : Real.exp A.re = Real.exp (A.re / 2) ^ 2 := by
        rw [sq, ← Real.exp_add, add_halves]
      have eb : Real.exp (-A.re) = Real.exp (-(A.re / 2)) ^ 2 := by
        rw [sq, ← Real.exp_add]
        congr 1
        ring
      have eab : Real.exp (A.re / 2) * Real.exp (-(A.re / 2)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have ec : Real.cos A.im = Real.cos (A.im / 2) ^ 2 - Real.sin (A.im / 2) ^ 2 := by
        have := Real.cos_two_mul' (A.im / 2)
        rwa [show 2 * (A.im / 2) = A.im by ring] at this
      have es := Real.sin_sq_add_cos_sq (A.im / 2)
      rw [ea, eb, ec]
      linear_combination
        (-2 * (Real.cos (A.im / 2) ^ 2 - Real.sin (A.im / 2) ^ 2)) * eab +
          (Real.exp (A.re / 2) ^ 2 + Real.exp (-(A.re / 2)) ^ 2) * es
    have hnorm : Real.sqrt (A.re ^ 2 + A.im ^ 2) = ‖A‖ := by
      rw [Complex.norm_eq_abs, Complex.abs_apply, Complex.normSq_apply, sq, sq]
    have h4 := lemmaA8 A.re A.im
    rw [hnorm, ← hsq] at h4
    have h5 : Real.exp ‖A‖ = Real.exp (‖A‖ / 2) ^ 2 := by
      rw [sq, ← Real.exp_add, add_halves]
    rw [h5] at h4
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_pos _).le two_ne_zero).1 h4
  rw [h1, norm_mul, h2]
  refine le_trans (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le) ?_
  rw [← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith)

/-- The primes up to `y`. -/
def primesUpTo (y : ℝ) : Finset ℕ := (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime

lemma mem_primesUpTo {y : ℝ} (hy : 0 ≤ y) {p : ℕ} :
    p ∈ primesUpTo y ↔ p.Prime ∧ (p : ℝ) ≤ y := by
  unfold primesUpTo
  rw [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨_, h2⟩, hp⟩
    exact ⟨hp, le_trans (by exact_mod_cast h2) (Nat.floor_le hy)⟩
  · rintro ⟨hp, h⟩
    exact ⟨⟨hp.two_le, Nat.le_floor h⟩, hp⟩

lemma gSubset_prime (P Q : ℕ → ℝ) (I : Finset ℕ) {p : ℕ} (hp : p.Prime) :
    gSubset P Q I p =
      if ∃ j ∈ I, P j ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q j then 0 else 1 := by
  split_ifs with h
  · obtain ⟨j, hj, h1, h2⟩ := h
    exact (gSubset_eq_zero_iff hp.ne_zero).2 ⟨j, hj, p, hp, dvd_rfl, h1, h2⟩
  · exact (gSubset_apply_prime hp).2 fun j hj hc => h ⟨j, hj, hc⟩

set_option maxHeartbeats 2000000 in
lemma norm_sum_ghsS_le {h : ℕ → ℂ} (hb : ∀ n : ℕ, 1 ≤ n → ‖h n‖ ≤ 1)
    {η X₀ : ℝ} {P Q : ℕ → ℝ} {J : ℕ} (hV : ValidIntervals η X₀ P Q J)
    (y : ℝ) {w : ℂ} (hw : 3 / 4 ≤ w.re) :
    ‖∑ I ∈ (Finset.Icc 1 J).powerset,
        (-1 : ℂ) ^ I.card * ghsS y (fun n => gSubset P Q I n * h n) w‖ ≤
      Real.exp (∑ p ∈ primesUpTo y, ((ell h w p).re + ‖ell h w p‖) / 2) := by
  set B : ℕ → Finset ℕ := fun j =>
    (primesUpTo y).filter (fun p : ℕ => P j ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q j) with hB
  set U : Finset ℕ := (Finset.Icc 1 J).biUnion B with hU
  set A : ℕ → ℂ := fun j => ∑ p ∈ B j, ell h w p with hA
  set AR : ℂ := ∑ p ∈ primesUpTo y \ U, ell h w p with hAR
  have hUsub : U ⊆ primesUpTo y := by
    rw [hU]
    exact Finset.biUnion_subset.2 fun j _ => Finset.filter_subset _ _
  have hlt : ∀ j k : ℕ, 1 ≤ j → j < k → Q j < P k := by
    intro j k hj hjk
    have h1 : Q j ≤ Q (k - 1) := Q_mono hV hj (by omega)
    have h2 : Q (k - 1) < P (k - 1 + 1) := hV.Q_lt_next_P (k - 1) (by omega)
    rw [show k - 1 + 1 = k by omega] at h2
    linarith
  have hdisj : ∀ s : Finset ℕ, s ⊆ Finset.Icc 1 J → (s : Set ℕ).PairwiseDisjoint B := by
    intro s hs j hj k hk hjk
    have hj1 : 1 ≤ j := (Finset.mem_Icc.1 (hs hj)).1
    have hk1 : 1 ≤ k := (Finset.mem_Icc.1 (hs hk)).1
    refine Finset.disjoint_left.2 fun p hpj hpk => ?_
    rw [hB] at hpj hpk
    have h1 := (Finset.mem_filter.1 hpj).2
    have h2 := (Finset.mem_filter.1 hpk).2
    rcases lt_or_gt_of_ne hjk with hl | hl
    · linarith [hlt j k hj1 hl, h1.2, h2.1]
    · linarith [hlt k j hk1 hl, h2.2, h1.1]
  have hS : ∀ I ∈ (Finset.Icc 1 J).powerset,
      ghsS y (fun n => gSubset P Q I n * h n) w =
        Complex.exp AR * ∏ j ∈ Finset.Icc 1 J \ I, Complex.exp (A j) := by
    intro I hI
    rw [Finset.mem_powerset] at hI
    have h1 : ghsS y (fun n => gSubset P Q I n * h n) w =
        Complex.exp (∑ p ∈ primesUpTo y,
          if ∃ j ∈ I, P j ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q j then 0 else ell h w p) := by
      rw [Complex.exp_sum]
      unfold ghsS primesUpTo
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpp : p.Prime := (Finset.mem_filter.1 hp).2
      simp only
      rw [gSubset_prime P Q I hpp]
      split_ifs with hbad
      · simp
      · have hne : 1 - h p * (p : ℂ) ^ (-w) ≠ 0 := by
          intro h0
          have e1 : h p * (p : ℂ) ^ (-w) = 1 := (sub_eq_zero.1 h0).symm
          have e2 := le_trans (norm_z_le hb hpp w) (rpow_prime_le_three_quarters hpp hw)
          rw [e1, norm_one] at e2
          linarith
        unfold ell
        rw [one_mul, Complex.exp_neg, Complex.exp_log hne]
    rw [h1, ← Complex.exp_sum, ← Complex.exp_add]
    congr 1
    have h2 : (∑ p ∈ primesUpTo y,
          if ∃ j ∈ I, P j ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q j then 0 else ell h w p) =
        ∑ p ∈ (primesUpTo y \ U) ∪ (Finset.Icc 1 J \ I).biUnion B, ell h w p := by
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext p
      rw [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro ⟨hp, hgood⟩
        by_cases hpU : p ∈ U
        · right
          rw [hU, Finset.mem_biUnion] at hpU
          obtain ⟨j, hj, hpj⟩ := hpU
          refine Finset.mem_biUnion.2 ⟨j, Finset.mem_sdiff.2 ⟨hj, fun hjI => ?_⟩, hpj⟩
          rw [hB] at hpj
          exact hgood ⟨j, hjI, (Finset.mem_filter.1 hpj).2⟩
        · exact Or.inl ⟨hp, hpU⟩
      · rintro (⟨hp, hpU⟩ | hmemU)
        · refine ⟨hp, fun ⟨k, hk, hk'⟩ => hpU ?_⟩
          rw [hU]
          refine Finset.mem_biUnion.2 ⟨k, hI hk, ?_⟩
          rw [hB]
          exact Finset.mem_filter.2 ⟨hp, hk'⟩
        · obtain ⟨j, hj, hpj⟩ := Finset.mem_biUnion.1 hmemU
          rw [Finset.mem_sdiff] at hj
          have hpj' := hpj
          rw [hB] at hpj'
          obtain ⟨hp, hpint⟩ := Finset.mem_filter.1 hpj'
          refine ⟨hp, fun ⟨k, hk, hk'⟩ => ?_⟩
          have hjk : j ≠ k := fun e => hj.2 (e ▸ hk)
          have hpk : p ∈ B k := by
            rw [hB]
            exact Finset.mem_filter.2 ⟨hp, hk'⟩
          have hd := hdisj (Finset.Icc 1 J) (Finset.Subset.refl _)
            (Finset.mem_coe.2 hj.1) (Finset.mem_coe.2 (hI hk)) hjk
          exact Finset.disjoint_left.1 hd hpj hpk
    rw [h2, Finset.sum_union, Finset.sum_biUnion (hdisj _ Finset.sdiff_subset)]
    refine Finset.disjoint_left.2 fun p hp hp' => ?_
    rw [Finset.mem_sdiff] at hp
    apply hp.2
    obtain ⟨j, hj, hpj⟩ := Finset.mem_biUnion.1 hp'
    rw [hU]
    exact Finset.mem_biUnion.2 ⟨j, (Finset.mem_sdiff.1 hj).1, hpj⟩
  have hsum : (∑ I ∈ (Finset.Icc 1 J).powerset,
        (-1 : ℂ) ^ I.card * ghsS y (fun n => gSubset P Q I n * h n) w) =
      Complex.exp AR * ∏ j ∈ Finset.Icc 1 J, (-1 + Complex.exp (A j)) := by
    rw [Finset.prod_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I hI => ?_
    rw [hS I hI, Finset.prod_const]
    ring
  rw [hsum, norm_mul, norm_prod]
  have hARn : ‖Complex.exp AR‖ ≤
      Real.exp (∑ p ∈ primesUpTo y \ U, ((ell h w p).re + ‖ell h w p‖) / 2) := by
    rw [Complex.norm_eq_abs, Complex.abs_exp]
    refine Real.exp_le_exp.2 ?_
    rw [hAR, Complex.re_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    have := Complex.re_le_abs (ell h w p)
    rw [← Complex.norm_eq_abs] at this
    linarith
  have hAj : ∀ j ∈ Finset.Icc 1 J, ‖-1 + Complex.exp (A j)‖ ≤
      Real.exp (∑ p ∈ B j, ((ell h w p).re + ‖ell h w p‖) / 2) := by
    intro j _
    rw [neg_add_eq_sub]
    refine le_trans (norm_exp_sub_one_le _) (Real.exp_le_exp.2 ?_)
    rw [← Finset.sum_div, Finset.sum_add_distrib, hA]
    simp only
    rw [Complex.re_sum]
    have := norm_sum_le (B j) (fun p => ell h w p)
    linarith
  have hprod : ∏ j ∈ Finset.Icc 1 J, ‖-1 + Complex.exp (A j)‖ ≤
      Real.exp (∑ p ∈ U, ((ell h w p).re + ‖ell h w p‖) / 2) := by
    rw [hU, Finset.sum_biUnion (hdisj _ (Finset.Subset.refl _)), Real.exp_sum]
    exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) hAj
  refine le_trans (mul_le_mul hARn hprod
    (Finset.prod_nonneg fun _ _ => norm_nonneg _) (Real.exp_pos _).le) ?_
  rw [← Real.exp_add, Finset.sum_sdiff hUsub]

/-! ### The smooth and rough Euler products together -/

/-- A fixed convergent sum over primes. -/
def K32 : ℝ := ∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-(3 / 2) : ℝ)

lemma K32_nonneg : 0 ≤ K32 :=
  tsum_nonneg fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _

lemma mertens_log : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
    ∑ p ∈ primesUpTo x, Real.log (p : ℝ) / (p : ℝ) ≤ Real.log x + C := by
  obtain ⟨C, hC, h⟩ := Selberg.SieveDensity.mertens_first
  refine ⟨C, hC, fun x hx => ?_⟩
  have hn : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have h1 := (abs_le.1 (h ⌊x⌋₊ hn)).2
  have h2 : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < ⌊x⌋₊)) (Nat.floor_le (by linarith))
  have e : primesUpTo x = (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime := by
    ext p
    unfold primesUpTo
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h3⟩, hp⟩
      exact ⟨⟨by omega, h3⟩, hp⟩
    · rintro ⟨⟨_, h3⟩, hp⟩
      exact ⟨⟨hp.two_le, h3⟩, hp⟩
  rw [e]
  unfold Selberg.SieveDensity.mertensLogSum at h1
  linarith

lemma rpow_diff_le {p : ℕ} (hp : p.Prime) {c α β ηy : ℝ} (hc : 1 ≤ c) (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hαη : α ≤ ηy) (hβη : β ≤ ηy) (hlog : ηy * Real.log (p : ℝ) ≤ 1) :
    (p : ℝ) ^ (-(c - α - β)) - (p : ℝ) ^ (-(c + β)) ≤
      3 * Real.exp 3 * ηy * (Real.log (p : ℝ) / (p : ℝ)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hlp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp1
  set u : ℝ := (α + 2 * β) * Real.log (p : ℝ) with hu
  have hu0 : 0 ≤ u := mul_nonneg (by linarith) hlp
  have hu3 : u ≤ 3 * ηy * Real.log (p : ℝ) := by
    rw [hu]
    exact mul_le_mul_of_nonneg_right (by linarith) hlp
  have hu3' : u ≤ 3 := by
    have : 3 * ηy * Real.log (p : ℝ) = 3 * (ηy * Real.log (p : ℝ)) := by ring
    linarith
  have hexp : Real.exp u - 1 ≤ u * Real.exp 3 := by
    have h1 : Real.exp u - 1 ≤ u * Real.exp u := by
      have h2 := Real.add_one_le_exp (-u)
      have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos u).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h3
      nlinarith
    exact le_trans h1 (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hu3') hu0)
  have hsplit : (p : ℝ) ^ (-(c - α - β)) - (p : ℝ) ^ (-(c + β)) =
      (p : ℝ) ^ (-(c + β)) * (Real.exp u - 1) := by
    have h1 : (p : ℝ) ^ (-(c - α - β)) = (p : ℝ) ^ (-(c + β)) * Real.exp u := by
      rw [Real.rpow_def_of_pos hp0, Real.rpow_def_of_pos hp0, ← Real.exp_add, hu]
      congr 1
      ring
    rw [h1]; ring
  rw [hsplit]
  have h2 : (p : ℝ) ^ (-(c + β)) ≤ (p : ℝ)⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
  have h3 : 0 ≤ Real.exp u - 1 := by
    have := Real.one_le_exp hu0
    linarith
  calc (p : ℝ) ^ (-(c + β)) * (Real.exp u - 1)
      ≤ (p : ℝ)⁻¹ * (u * Real.exp 3) :=
        mul_le_mul h2 hexp h3 (inv_nonneg.2 hp0.le)
    _ ≤ (p : ℝ)⁻¹ * (3 * ηy * Real.log (p : ℝ) * Real.exp 3) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu3 (Real.exp_pos _).le)
          (inv_nonneg.2 hp0.le)
    _ = 3 * Real.exp 3 * ηy * (Real.log (p : ℝ) / (p : ℝ)) := by
        rw [div_eq_mul_inv]; ring

set_option maxHeartbeats 2000000 in
lemma smooth_rough_bound {Cm : ℝ} (hCm : 0 < Cm)
    (hMer : ∀ x : ℝ, 2 ≤ x →
      ∑ p ∈ primesUpTo x, Real.log (p : ℝ) / (p : ℝ) ≤ Real.log x + Cm)
    {h : ℕ → ℂ} (hcm : IsCompletelyMultiplicative h) (hb : ∀ n : ℕ, 1 ≤ n → ‖h n‖ ≤ 1)
    {η X₀ : ℝ} {P Q : ℕ → ℝ} {J : ℕ} (hV : ValidIntervals η X₀ P Q J)
    {y c α β t : ℝ} (hy : 2 ≤ y) (hlogy : 8 ≤ Real.log y) (hc : 1 < c)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαη : α ≤ 1 / Real.log y) (hβη : β ≤ 1 / Real.log y) :
    ‖∑ I ∈ (Finset.Icc 1 J).powerset,
        (-1 : ℂ) ^ I.card * ghsS y (fun n => gSubset P Q I n * h n)
          (((c - α - β : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ *
      ‖ghsL y h (((c + β : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      Real.exp (3 * K32 + 3 * Real.exp 3 * (1 + Cm)) *
        Real.sqrt ‖ghsL 1 h (((c + β : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ *
        Real.exp ((∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-(c + β))) / 2) := by
  set w : ℂ := ((c - α - β : ℝ) : ℂ) + (t : ℂ) * Complex.I with hw
  set w' : ℂ := ((c + β : ℝ) : ℂ) + (t : ℂ) * Complex.I with hw'
  have hwre : w.re = c - α - β := by simp [hw]
  have hw're : w'.re = c + β := by simp [hw']
  have hη8 : 1 / Real.log y ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hlogy
  have hw34 : 3 / 4 ≤ w.re := by rw [hwre]; linarith
  have hw'1 : 1 < w'.re := by rw [hw're]; linarith
  have hy0 : 0 ≤ y := by linarith
  have h1 := norm_sum_ghsS_le hb hV y hw34
  set F1 : Nat.Primes → ℝ := fun p =>
    if ((p : ℕ) : ℝ) ≤ y then ((ell h w p).re + ‖ell h w p‖) / 2 else 0 with hF1
  set F2 : Nat.Primes → ℝ := fun p =>
    if y < ((p : ℕ) : ℝ) then (ell h w' p).re else 0 with hF2
  set D : Nat.Primes → ℝ := fun p =>
    if ((p : ℕ) : ℝ) ≤ y then ((p : ℕ) : ℝ) ^ (-(c - α - β)) - ((p : ℕ) : ℝ) ^ (-(c + β))
    else 0 with hD
  have hfin : ∀ g : ℕ → ℝ, HasSum (fun p : Nat.Primes =>
      if ((p : ℕ) : ℝ) ≤ y then g p else 0) (∑ p ∈ primesUpTo y, g p) := by
    intro g
    have hmem : ∀ p : ℕ, p ∈ primesUpTo y → p.Prime := fun p hp => ((mem_primesUpTo hy0).1 hp).1
    set s : Finset Nat.Primes :=
      (primesUpTo y).subtype (fun p => p.Prime) with hs
    have e1 : ∑ p ∈ primesUpTo y, g p =
        ∑ p ∈ s, if ((p : ℕ) : ℝ) ≤ y then g p else 0 := by
      rw [hs]
      exact ((Finset.sum_subtype_of_mem (fun p : ℕ => if (p : ℝ) ≤ y then g p else 0) hmem).trans
        (Finset.sum_congr rfl fun p hp => if_pos ((mem_primesUpTo hy0).1 hp).2)).symm
    rw [e1]
    refine hasSum_sum_of_ne_finset_zero fun p hp => ?_
    rw [if_neg]
    intro hle
    exact hp (by
      rw [hs, Finset.mem_subtype]
      exact (mem_primesUpTo hy0).2 ⟨p.2, hle⟩)
  have hF1sum : HasSum F1 (∑ p ∈ primesUpTo y, ((ell h w p).re + ‖ell h w p‖) / 2) :=
    hfin (fun p => ((ell h w p).re + ‖ell h w p‖) / 2)
  have hF2sum : Summable F2 := by
    refine Summable.of_norm_bounded _ (summable_ell hb hw'1).norm fun p => ?_
    rw [hF2]
    simp only
    split_ifs
    · rw [Real.norm_eq_abs]
      exact (Complex.abs_re_le_abs _).trans_eq (Complex.norm_eq_abs _).symm
    · simp
  have hDsum : HasSum D (∑ p ∈ primesUpTo y,
      ((p : ℝ) ^ (-(c - α - β)) - (p : ℝ) ^ (-(c + β)))) :=
    hfin (fun p => (p : ℝ) ^ (-(c - α - β)) - (p : ℝ) ^ (-(c + β)))
  have hL : ‖ghsL y h w'‖ = Real.exp (∑' p, F2 p) := by
    rw [ghsL_eq_exp hcm hb y hw'1, Complex.norm_eq_abs, Complex.abs_exp]
    congr 1
    have hs : Summable (fun p : Nat.Primes =>
        if y < ((p : ℕ) : ℝ) then ell h w' p else 0) := by
      refine Summable.of_norm_bounded _ (summable_ell hb hw'1).norm fun p => ?_
      split_ifs <;> simp
    rw [Complex.re_tsum hs]
    refine tsum_congr fun p => ?_
    rw [hF2]
    simp only
    split_ifs <;> simp
  have hre : Summable (fun p : Nat.Primes => (ell h w' p).re) :=
    (Complex.hasSum_re (summable_ell hb hw'1).hasSum).summable
  have hpr : Summable (fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-(c + β))) :=
    summable_prime_rpow (by linarith)
  have h32 : Summable (fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-(3 / 2) : ℝ)) :=
    summable_prime_rpow (by norm_num)
  have hpt : ∀ p : Nat.Primes, F1 p + F2 p ≤
      (ell h w' p).re / 2 + ((p : ℕ) : ℝ) ^ (-(c + β)) / 2 + D p +
        3 * ((p : ℕ) : ℝ) ^ (-(3 / 2) : ℝ) := by
    intro p
    have hp : (p : ℕ).Prime := p.2
    have h32p : 0 ≤ ((p : ℕ) : ℝ) ^ (-(3 / 2) : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hnw' := norm_ell_le hb hp (by linarith : 3 / 4 ≤ w'.re)
    have hre' := abs_le.1 (re_ell_le hb hp (by linarith : 3 / 4 ≤ w'.re))
    rw [hw're] at hnw'
    have hrele' : (ell h w' p).re ≤ ((p : ℕ) : ℝ) ^ (-(c + β)) +
        2 * ((p : ℕ) : ℝ) ^ (-(3 / 2) : ℝ) := by
      refine le_trans ?_ hnw'
      have := Complex.re_le_abs (ell h w' p)
      rwa [← Complex.norm_eq_abs] at this
    by_cases hpy : ((p : ℕ) : ℝ) ≤ y
    · have e1 : F1 p = ((ell h w p).re + ‖ell h w p‖) / 2 := by rw [hF1]; exact if_pos hpy
      have e2 : F2 p = 0 := by rw [hF2]; exact if_neg (not_lt.2 hpy)
      have e3 : D p = ((p : ℕ) : ℝ) ^ (-(c - α - β)) - ((p : ℕ) : ℝ) ^ (-(c + β)) := by
        rw [hD]; exact if_pos hpy
      have hnw := norm_ell_le hb hp hw34
      have hrew := abs_le.1 (re_ell_le hb hp hw34)
      rw [hwre] at hnw
      have hz : (h p * ((p : ℕ) : ℂ) ^ (-w)).re - (h p * ((p : ℕ) : ℂ) ^ (-w')).re ≤
          ((p : ℕ) : ℝ) ^ (-(c - α - β)) - ((p : ℕ) : ℝ) ^ (-(c + β)) := by
        have hp0 : ((p : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
        have hpR : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast hp.pos
        have hsplit : ∀ σ : ℝ, ((p : ℕ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) =
            ((((p : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ) * ((p : ℕ) : ℂ) ^ (-((t : ℂ) * Complex.I)) := by
          intro σ
          rw [neg_add, Complex.cpow_add _ _ hp0, Complex.ofReal_cpow hpR.le]
          push_cast
          rfl
        have hdiff : h p * ((p : ℕ) : ℂ) ^ (-w) - h p * ((p : ℕ) : ℂ) ^ (-w') =
            (((((p : ℕ) : ℝ) ^ (-(c - α - β)) - ((p : ℕ) : ℝ) ^ (-(c + β)) : ℝ)) : ℂ) *
              (h p * ((p : ℕ) : ℂ) ^ (-((t : ℂ) * Complex.I))) := by
          rw [hw, hw', hsplit, hsplit]
          push_cast
          ring
        have hunit : ‖h p * ((p : ℕ) : ℂ) ^ (-((t : ℂ) * Complex.I))‖ ≤ 1 := by
          have := norm_z_le hb hp ((t : ℂ) * Complex.I)
          simpa using this
        have h0 : 0 ≤ ((p : ℕ) : ℝ) ^ (-(c - α - β)) - ((p : ℕ) : ℝ) ^ (-(c + β)) := by
          have : ((p : ℕ) : ℝ) ^ (-(c + β)) ≤ ((p : ℕ) : ℝ) ^ (-(c - α - β)) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_lt.le) (by linarith)
          linarith
        rw [← Complex.sub_re, hdiff]
        refine le_trans (Complex.re_le_abs _) ?_
        rw [← Complex.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg h0]
        exact mul_le_of_le_one_right h0 hunit
      rw [e1, e2, e3]
      linarith [hrew.1, hrew.2, hre'.1, hre'.2]
    · have e1 : F1 p = 0 := by rw [hF1]; exact if_neg hpy
      have e2 : F2 p = (ell h w' p).re := by rw [hF2]; exact if_pos (not_le.1 hpy)
      have e3 : D p = 0 := by rw [hD]; exact if_neg hpy
      rw [e1, e2, e3]
      linarith
  have hDle : ∑ p ∈ primesUpTo y, ((p : ℝ) ^ (-(c - α - β)) - (p : ℝ) ^ (-(c + β))) ≤
      3 * Real.exp 3 * (1 + Cm) := by
    have hlogy0 : 0 < Real.log y := by linarith
    calc ∑ p ∈ primesUpTo y, ((p : ℝ) ^ (-(c - α - β)) - (p : ℝ) ^ (-(c + β)))
        ≤ ∑ p ∈ primesUpTo y,
            3 * Real.exp 3 * (1 / Real.log y) * (Real.log (p : ℝ) / (p : ℝ)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          obtain ⟨hpp, hpy⟩ := (mem_primesUpTo hy0).1 hp
          refine rpow_diff_le hpp hc.le hα hβ hαη hβη ?_
          rw [one_div, inv_mul_le_iff₀ hlogy0, mul_one]
          exact Real.log_le_log (by exact_mod_cast hpp.pos) hpy
      _ = 3 * Real.exp 3 * (1 / Real.log y) *
            ∑ p ∈ primesUpTo y, Real.log (p : ℝ) / (p : ℝ) := by rw [Finset.mul_sum]
      _ ≤ 3 * Real.exp 3 * (1 / Real.log y) * (Real.log y + Cm) :=
          mul_le_mul_of_nonneg_left (hMer y hy) (by positivity)
      _ = 3 * Real.exp 3 * (1 + Cm / Real.log y) := by field_simp
      _ ≤ 3 * Real.exp 3 * (1 + Cm) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have : Cm / Real.log y ≤ Cm := div_le_self hCm.le (by linarith)
          linarith
  have htotal : (∑' p, F1 p) + ∑' p, F2 p ≤
      (∑' p : Nat.Primes, (ell h w' p).re) / 2 +
        (∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-(c + β))) / 2 +
        (3 * K32 + 3 * Real.exp 3 * (1 + Cm)) := by
    have hrhs : HasSum (fun p : Nat.Primes =>
        (ell h w' p).re / 2 + ((p : ℕ) : ℝ) ^ (-(c + β)) / 2 + D p +
          3 * ((p : ℕ) : ℝ) ^ (-(3 / 2) : ℝ))
        ((∑' p : Nat.Primes, (ell h w' p).re) / 2 +
          (∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-(c + β))) / 2 +
          (∑ p ∈ primesUpTo y, ((p : ℝ) ^ (-(c - α - β)) - (p : ℝ) ^ (-(c + β)))) +
          3 * K32) :=
      (((hre.hasSum.div_const 2).add (hpr.hasSum.div_const 2)).add hDsum).add
        (h32.hasSum.mul_left 3)
    have hle := hasSum_le hpt (hF1sum.summable.hasSum.add hF2sum.hasSum) hrhs
    linarith
  calc _ ≤ Real.exp (∑ p ∈ primesUpTo y, ((ell h w p).re + ‖ell h w p‖) / 2) *
        ‖ghsL y h w'‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = Real.exp ((∑' p, F1 p) + ∑' p, F2 p) := by
        rw [hL, hF1sum.tsum_eq, Real.exp_add]
    _ ≤ Real.exp ((∑' p : Nat.Primes, (ell h w' p).re) / 2 +
          (∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-(c + β))) / 2 +
          (3 * K32 + 3 * Real.exp 3 * (1 + Cm))) := Real.exp_le_exp.2 htotal
    _ = _ := by
        rw [norm_ghsL_one hcm hb hw'1, ← Real.exp_half, Real.exp_add, Real.exp_add]
        ring

/-! ### The maximum modulus step -/

set_option maxHeartbeats 2000000 in
lemma line_bound {Cm : ℝ}
    (hMer : ∀ x : ℝ, 2 ≤ x →
      ∑ p ∈ primesUpTo x, Real.log (p : ℝ) / (p : ℝ) ≤ Real.log x + Cm)
    (hCm : 0 < Cm) {f : ℕ → ℂ} (hcm : IsCompletelyMultiplicative f)
    (hb : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) {h : ℕ → ℂ} (hhcm : IsCompletelyMultiplicative h)
    (hhb : ∀ n : ℕ, 1 ≤ n → ‖h n‖ ≤ 1) {t₁ X L M : ℝ}
    (hh : ∀ n : ℕ, h n = f n * (n : ℂ) ^ (-(t₁ : ℂ) * Complex.I))
    (hL : 1 ≤ L) (hX : 2 ≤ X) (hLX : Real.log X = L) {v : ℝ}
    (hM : M ≤ primeDist f (t₁ + v) X) :
    ‖ghsL 1 h (((1 + 1 / L : ℝ) : ℂ) + (v : ℂ) * Complex.I)‖ ≤
      2 * Real.exp (2 * K32 + 2 + 2 * Cm) * L * Real.exp (-M) := by
  set c : ℝ := 1 + 1 / L with hc
  set w : ℂ := (c : ℂ) + (v : ℂ) * Complex.I with hw
  have hL0 : 0 < L := by linarith
  have hc1 : 1 < c := by
    have : 0 < 1 / L := by positivity
    rw [hc]; linarith
  have hwre : w.re = c := by simp [hw]
  have hw1 : 1 < w.re := by rw [hwre]; exact hc1
  rw [norm_ghsL_one hhcm hhb hw1]
  have hre : Summable (fun p : Nat.Primes => (ell h w p).re) :=
    (Complex.hasSum_re (summable_ell hhb hw1).hasSum).summable
  have hpr : Summable (fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-c)) := summable_prime_rpow hc1
  have h32 : Summable (fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-(3 / 2) : ℝ)) :=
    summable_prime_rpow (by norm_num)
  have hX0 : 0 ≤ X := by linarith
  have hzle : ∀ p : Nat.Primes, (h p * ((p : ℕ) : ℂ) ^ (-w)).re ≤ ((p : ℕ) : ℝ) ^ (-c) := by
    intro p
    have h1 := norm_z_le hhb p.2 w
    rw [hwre] at h1
    refine le_trans ?_ h1
    have := Complex.re_le_abs (h p * ((p : ℕ) : ℂ) ^ (-w))
    rwa [← Complex.norm_eq_abs] at this
  set D : Nat.Primes → ℝ := fun p =>
    if ((p : ℕ) : ℝ) ≤ X then ((p : ℕ) : ℝ) ^ (-c) - (h p * ((p : ℕ) : ℂ) ^ (-w)).re
    else 0 with hD
  have hDsum : HasSum D (∑ p ∈ primesUpTo X,
      ((p : ℝ) ^ (-c) - (h p * (p : ℂ) ^ (-w)).re)) := by
    have hmem : ∀ p : ℕ, p ∈ primesUpTo X → p.Prime := fun p hp => ((mem_primesUpTo hX0).1 hp).1
    set s : Finset Nat.Primes := (primesUpTo X).subtype (fun p => p.Prime) with hs
    have e1 : ∑ p ∈ primesUpTo X, ((p : ℝ) ^ (-c) - (h p * (p : ℂ) ^ (-w)).re) =
        ∑ p ∈ s, D p := by
      rw [hs, Finset.sum_congr rfl (g := fun p : Nat.Primes =>
        ((p : ℕ) : ℝ) ^ (-c) - (h p * ((p : ℕ) : ℂ) ^ (-w)).re)]
      · exact (Finset.sum_subtype_of_mem
          (fun p : ℕ => (p : ℝ) ^ (-c) - (h p * (p : ℂ) ^ (-w)).re) hmem).symm
      · intro p hp
        rw [Finset.mem_subtype] at hp
        exact if_pos ((mem_primesUpTo hX0).1 hp).2
    rw [e1]
    refine hasSum_sum_of_ne_finset_zero fun p hp => ?_
    rw [hD]
    refine if_neg fun hle => hp ?_
    rw [hs, Finset.mem_subtype]
    exact (mem_primesUpTo hX0).2 ⟨p.2, hle⟩
  have hDle : ∀ p : Nat.Primes, D p ≤
      ((p : ℕ) : ℝ) ^ (-c) - (h p * ((p : ℕ) : ℂ) ^ (-w)).re := by
    intro p
    rw [hD]
    simp only
    split_ifs
    · exact le_rfl
    · linarith [hzle p]
  have hpt : ∀ p : Nat.Primes, (ell h w p).re ≤
      ((p : ℕ) : ℝ) ^ (-c) - D p + 2 * ((p : ℕ) : ℝ) ^ (-(3 / 2) : ℝ) := by
    intro p
    have h1 := (abs_le.1 (re_ell_le hhb p.2 (by linarith : 3 / 4 ≤ w.re))).2
    linarith [hDle p]
  have hsum1 : HasSum (fun p : Nat.Primes =>
      ((p : ℕ) : ℝ) ^ (-c) - D p + 2 * ((p : ℕ) : ℝ) ^ (-(3 / 2) : ℝ))
      ((∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-c)) -
        (∑ p ∈ primesUpTo X, ((p : ℝ) ^ (-c) - (h p * (p : ℂ) ^ (-w)).re)) + 2 * K32) :=
    (hpr.hasSum.sub hDsum).add (h32.hasSum.mul_left 2)
  have hle := hasSum_le hpt hre.hasSum hsum1
  -- compare with the pretentious distance
  have hDlow : primeDist f (t₁ + v) X - (2 + 2 * Cm) ≤
      ∑ p ∈ primesUpTo X, ((p : ℝ) ^ (-c) - (h p * (p : ℂ) ^ (-w)).re) := by
    have hterm : ∀ p ∈ primesUpTo X,
        (1 - (f p * (p : ℂ) ^ (-((t₁ + v : ℝ) : ℂ) * Complex.I)).re) / (p : ℝ) -
          2 / L * (Real.log (p : ℝ) / (p : ℝ)) ≤
        (p : ℝ) ^ (-c) - (h p * (p : ℂ) ^ (-w)).re := by
      intro p hp
      obtain ⟨hpp, _⟩ := (mem_primesUpTo hX0).1 hp
      have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hpp.ne_zero
      have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
      have hz : h p * (p : ℂ) ^ (-w) = (((p : ℝ) ^ (-c) : ℝ) : ℂ) *
          (f p * (p : ℂ) ^ (-((t₁ + v : ℝ) : ℂ) * Complex.I)) := by
        have e : (p : ℂ) ^ (-(t₁ : ℂ) * Complex.I) * (p : ℂ) ^ (-w) =
            (((p : ℝ) ^ (-c) : ℝ) : ℂ) * (p : ℂ) ^ (-((t₁ + v : ℝ) : ℂ) * Complex.I) := by
          rw [Complex.ofReal_cpow hpR.le]
          rw [show ((p : ℝ) : ℂ) = (p : ℂ) from Complex.ofReal_natCast p]
          rw [← Complex.cpow_add _ _ hp0, ← Complex.cpow_add _ _ hp0, hw]
          congr 1
          push_cast
          ring
        rw [hh p, mul_assoc, e]
        ring
      set r : ℝ := (f p * (p : ℂ) ^ (-((t₁ + v : ℝ) : ℂ) * Complex.I)).re with hr
      have hzre : (h p * (p : ℂ) ^ (-w)).re = (p : ℝ) ^ (-c) * r := by
        rw [hz, Complex.re_ofReal_mul]
      have hnorm : ‖f p * (p : ℂ) ^ (-((t₁ + v : ℝ) : ℂ) * Complex.I)‖ ≤ 1 := by
        rw [norm_mul, norm_prime_cpow_neg_I p hpp.pos, mul_one]
        exact hb p hpp.one_lt.le
      have hr1 : r ≤ 1 := by
        refine le_trans ?_ hnorm
        have := Complex.re_le_abs (f p * (p : ℂ) ^ (-((t₁ + v : ℝ) : ℂ) * Complex.I))
        rwa [← Complex.norm_eq_abs] at this
      have hr2 : -1 ≤ r := by
        have h1 := Complex.abs_re_le_abs (f p * (p : ℂ) ^ (-((t₁ + v : ℝ) : ℂ) * Complex.I))
        rw [← Complex.norm_eq_abs] at h1
        exact (abs_le.1 (le_trans h1 hnorm)).1
      have hgap : (p : ℝ)⁻¹ - (p : ℝ) ^ (-c) ≤ Real.log (p : ℝ) / (p : ℝ) / L := by
        have h1 : (p : ℝ) ^ (-c) = (p : ℝ)⁻¹ * Real.exp (-(Real.log (p : ℝ) / L)) := by
          rw [Real.rpow_def_of_pos hpR, ← Real.exp_log (inv_pos.2 hpR), ← Real.exp_add,
            Real.log_inv, hc]
          congr 1
          ring
        have h2 : 1 - Real.exp (-(Real.log (p : ℝ) / L)) ≤ Real.log (p : ℝ) / L := by
          have := Real.add_one_le_exp (-(Real.log (p : ℝ) / L))
          linarith
        have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hpR.le)
        have e : (p : ℝ)⁻¹ * (Real.log (p : ℝ) / L) = Real.log (p : ℝ) / (p : ℝ) / L := by
          ring
        rw [e, mul_sub, mul_one, ← h1] at h3
        exact h3
      have hcle : (p : ℝ) ^ (-c) ≤ (p : ℝ)⁻¹ := by
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hpp.one_lt.le) (by linarith)
      rw [hzre]
      have h4 : ((p : ℝ)⁻¹ - (p : ℝ) ^ (-c)) * (1 - r) ≤
          (Real.log (p : ℝ) / (p : ℝ) / L) * 2 :=
        mul_le_mul hgap (by linarith) (by linarith)
          (div_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)) hpR.le)
            hL0.le)
      have e1 : (1 - r) / (p : ℝ) = (p : ℝ)⁻¹ * (1 - r) := by ring
      have e2 : 2 / L * (Real.log (p : ℝ) / (p : ℝ)) = (Real.log (p : ℝ) / (p : ℝ) / L) * 2 := by
        ring
      rw [e1, e2]
      nlinarith
    have h1 := Finset.sum_le_sum hterm
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h1
    have h2 : 2 / L * ∑ p ∈ primesUpTo X, Real.log (p : ℝ) / (p : ℝ) ≤ 2 + 2 * Cm := by
      have h3 := mul_le_mul_of_nonneg_left (hMer X hX) (by positivity : 0 ≤ 2 / L)
      rw [hLX] at h3
      have e : 2 / L * (L + Cm) = 2 + 2 * (Cm / L) := by field_simp; ring
      have h4 : Cm / L ≤ Cm := div_le_self hCm.le hL
      linarith
    have h5 : (∑ p ∈ primesUpTo X,
        (1 - (f p * (p : ℂ) ^ (-((t₁ + v : ℝ) : ℂ) * Complex.I)).re) / (p : ℝ)) =
        primeDist f (t₁ + v) X := rfl
    linarith
  have hpsum : (∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-c)) ≤ Real.log (1 + L) := by
    have h1 := exp_tsum_prime_rpow_le hc1
    have e : 1 + 1 / (c - 1) = 1 + L := by
      rw [hc, add_sub_cancel_left, one_div_one_div]
    rw [e] at h1
    exact (Real.le_log_iff_exp_le (by linarith)).2 h1
  have hfinal : (∑' p : Nat.Primes, (ell h w p).re) ≤
      Real.log (1 + L) + (2 * K32 + 2 + 2 * Cm) + -M := by linarith
  refine le_trans (Real.exp_le_exp.2 hfinal) ?_
  rw [Real.exp_add, Real.exp_add, Real.exp_log (by linarith : 0 < 1 + L)]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have h2L : 1 + L ≤ 2 * L := by linarith
  calc (1 + L) * Real.exp (2 * K32 + 2 + 2 * Cm)
      ≤ (2 * L) * Real.exp (2 * K32 + 2 + 2 * Cm) :=
        mul_le_mul_of_nonneg_right h2L (Real.exp_pos _).le
    _ = 2 * Real.exp (2 * K32 + 2 + 2 * Cm) * L := by ring

set_option maxHeartbeats 2000000 in
lemma max_mod_bound {h : ℕ → ℂ} (hcm : IsCompletelyMultiplicative h)
    (hb : ∀ n : ℕ, 1 ≤ n → ‖h n‖ ≤ 1) {L B₀ : ℝ} (hL : 4 ≤ L) (hB₀ : 0 ≤ B₀)
    (hline : ∀ v : ℝ, |v| ≤ L ^ 2 →
      ‖ghsL 1 h (((1 + 1 / L : ℝ) : ℂ) + (v : ℂ) * Complex.I)‖ ≤ B₀)
    {σ t : ℝ} (hσ1 : 1 + 1 / L ≤ σ) (hσ2 : σ ≤ 2) (ht : |t| ≤ L ^ 2) :
    ‖ghsL 1 h ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      (B₀ + 1) * ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 := by
  set c : ℝ := 1 + 1 / L with hc
  set T : ℝ := L ^ 2 with hT
  have hL0 : 0 < L := by linarith
  have hinv : 0 < 1 / L := by positivity
  have hc1 : 1 < c := by rw [hc]; linarith
  have hc2 : c < 2 := by
    have : 1 / L ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hL
    rw [hc]; linarith
  have hT0 : 0 < T := by rw [hT]; positivity
  set U : Set ℂ := Set.Ioo c 2 ×ℂ Set.Ioo (-T) T with hU
  set G : ℂ → ℂ := fun z => ghsL 1 h z / z ^ 2 with hG
  have hcl : closure U = Set.Icc c 2 ×ℂ Set.Icc (-T) T := by
    rw [hU, Complex.closure_reProdIm, closure_Ioo hc2.ne, closure_Ioo (by linarith : -T ≠ T)]
  have hz0 : ∀ z : ℂ, 1 ≤ z.re → z ≠ 0 := by
    intro z hz h0
    rw [h0] at hz
    simp at hz
    linarith
  have hdiff : DifferentiableOn ℂ G (closure U) := by
    intro z hz
    rw [hcl] at hz
    have hzre : 1 < z.re := lt_of_lt_of_le hc1 hz.1.1
    have hd := (ghsDefs.2.2.2.2.1 1 h hcm hb z hzre).2
    exact (hd.differentiableAt.div (differentiableAt_id.pow 2)
      (pow_ne_zero 2 (hz0 z hzre.le))).differentiableWithinAt
  have hbd : Bornology.IsBounded U := by
    rw [hU]
    exact (Metric.isBounded_Ioo _ _).reProdIm (Metric.isBounded_Ioo _ _)
  have hnormG : ∀ z : ℂ, ‖G z‖ = ‖ghsL 1 h z‖ / ‖z‖ ^ 2 := by
    intro z
    rw [hG]
    simp only
    rw [norm_div, norm_pow]
  have hrele : ∀ z : ℂ, 1 ≤ z.re → 1 ≤ ‖z‖ := by
    intro z hz
    have := Complex.re_le_abs z
    rw [← Complex.norm_eq_abs] at this
    linarith
  have hfr : ∀ z ∈ frontier U, ‖G z‖ ≤ B₀ + 1 := by
    intro z hz
    rw [hU, Complex.frontier_reProdIm, closure_Ioo hc2.ne, closure_Ioo (by linarith : -T ≠ T),
      frontier_Ioo hc2, frontier_Ioo (by linarith : -T < T)] at hz
    rcases hz with ⟨hre, him⟩ | ⟨hre, him⟩
    · -- horizontal sides
      have hzre : c ≤ z.re := hre.1
      have hzre1 : 1 < z.re := lt_of_lt_of_le hc1 hzre
      have h1 := norm_ghsL_le_zeta hb 1 hzre1
      have h2 : 1 / (z.re - 1) ≤ L := by
        rw [div_le_iff₀ (by linarith)]
        have : 1 / L ≤ z.re - 1 := by
          have h' : c - 1 ≤ z.re - 1 := sub_le_sub_right hzre 1
          rwa [hc, add_sub_cancel_left] at h'
        have := mul_le_mul_of_nonneg_left this hL0.le
        rw [mul_one_div, div_self hL0.ne'] at this
        linarith
      have h3 : T ≤ ‖z‖ := by
        have h4 := Complex.abs_im_le_abs z
        rw [← Complex.norm_eq_abs] at h4
        have h5 : |z.im| = T := by
          rw [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff] at him
          rcases him with h | h
          · rw [h, abs_neg, abs_of_pos hT0]
          · rw [h, abs_of_pos hT0]
        linarith
      have h6 : 1 + L ≤ ‖z‖ ^ 2 := by
        have h7 : T ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ hT0.le h3 2
        have h8 : 16 ≤ T := by rw [hT]; nlinarith
        have h9 : 1 + L ≤ T := by rw [hT]; nlinarith
        nlinarith
      rw [hnormG]
      have h10 : ‖ghsL 1 h z‖ / ‖z‖ ^ 2 ≤ 1 := by
        rw [div_le_one (by linarith)]
        linarith
      linarith
    · -- vertical sides
      rw [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff] at hre
      rcases hre with hre | hre
      · have hzim : |z.im| ≤ T := abs_le.2 him
        have h1 := hline z.im hzim
        have h2 : ((c : ℝ) : ℂ) + (z.im : ℂ) * Complex.I = z := by
          rw [← hre]
          exact Complex.re_add_im z
        rw [h2] at h1
        have h3 := hrele z (by rw [hre]; linarith)
        rw [hnormG]
        have h4 : (1 : ℝ) ≤ ‖z‖ ^ 2 := one_le_pow₀ h3
        have h5 : ‖ghsL 1 h z‖ / ‖z‖ ^ 2 ≤ ‖ghsL 1 h z‖ := div_le_self (norm_nonneg _) h4
        linarith
      · have hzre1 : 1 < z.re := by rw [hre]; norm_num
        have h1 := norm_ghsL_le_zeta hb 1 hzre1
        rw [hre] at h1
        norm_num at h1
        rw [← Complex.norm_eq_abs] at h1
        have h3 : (2 : ℝ) ≤ ‖z‖ := by
          have := Complex.re_le_abs z
          rw [← Complex.norm_eq_abs, hre] at this
          exact this
        have h4 : (4 : ℝ) ≤ ‖z‖ ^ 2 := by nlinarith
        rw [hnormG]
        have h5 : ‖ghsL 1 h z‖ / ‖z‖ ^ 2 ≤ 1 := by
          rw [div_le_one (by linarith)]
          linarith
        linarith
  set z₀ : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I with hz₀
  have hz₀re : z₀.re = σ := by simp [hz₀]
  have hz₀im : z₀.im = t := by simp [hz₀]
  have hmem : z₀ ∈ closure U := by
    rw [hcl]
    refine ⟨?_, ?_⟩
    · rw [Set.mem_preimage, hz₀re]
      exact ⟨hσ1, hσ2⟩
    · rw [Set.mem_preimage, hz₀im]
      exact abs_le.1 ht
  have h1 := Complex.norm_le_of_forall_mem_frontier_norm_le hbd hdiff.diffContOnCl hfr hmem
  rw [hnormG] at h1
  have h2 : (0 : ℝ) < ‖z₀‖ ^ 2 := by
    have h3 := hrele z₀ (by rw [hz₀re]; linarith)
    positivity
  rwa [div_le_iff₀ h2] at h1

/-! ### Consequences of the interval conditions -/

lemma P_gt_ten {η X₀ : ℝ} {P Q : ℕ → ℝ} {J : ℕ} (hV : ValidIntervals η X₀ P Q J)
    {j : ℕ} (hj : 1 ≤ j) : 10 < P j := by
  induction j, hj using Nat.le_induction with
  | base => exact hV.P_one_gt
  | succ m hm ih =>
      have h1 := hV.P_lt_Q m hm
      have h2 := hV.Q_lt_next_P m hm
      linarith

lemma log_Q_ge {η X₀ : ℝ} {P Q : ℕ → ℝ} {J : ℕ} (hV : ValidIntervals η X₀ P Q J)
    {j : ℕ} (hj : 1 ≤ j) : (4 : ℝ) ^ j ≤ 2 * Real.log (Q j) := by
  induction j, hj using Nat.le_induction with
  | base =>
      have h1 : 10 < Q 1 := lt_trans hV.P_one_gt (hV.P_lt_Q 1 le_rfl)
      have h2 : (2 : ℝ) ≤ Real.log (Q 1) := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        have h3 := Real.exp_one_lt_d9
        have h4 : Real.exp 2 = Real.exp 1 ^ 2 := by
          rw [sq, ← Real.exp_add]; norm_num
        have h5 : Real.exp 1 ^ 2 ≤ 3 ^ 2 :=
          pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) 2
        linarith
      linarith
  | succ m hm ih =>
      have hm1 : 1 ≤ m + 1 := by omega
      have hP10 := P_gt_ten hV hm1
      have hA2 := hV.A2 (m + 1) (by omega)
      rw [Nat.add_sub_cancel] at hA2
      have hlogP : 0 ≤ Real.log (P (m + 1)) := Real.log_nonneg (by linarith)
      have hcast : (2 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 2 ≤ m + 1)
      have hcoef : η / ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / 24 := by
        have h4 : (4 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
        rw [div_le_iff₀ (by linarith)]
        have := hV.eta_lt
        linarith
      have hlogm : 0 ≤ Real.log ((m + 1 : ℕ) : ℝ) := Real.log_nonneg (by linarith)
      have h1 : 8 * Real.log (Q m) ≤ 1 / 24 * Real.log (P (m + 1)) := by
        have := mul_le_mul_of_nonneg_right hcoef hlogP
        linarith
      have h2 : Real.log (P (m + 1)) ≤ Real.log (Q (m + 1)) :=
        Real.log_le_log (by linarith) (hV.P_lt_Q (m + 1) hm1).le
      have h3 : (0 : ℝ) ≤ (4 : ℝ) ^ m := by positivity
      rw [pow_succ]
      linarith

lemma P_J_large {η X₀ : ℝ} {P Q : ℕ → ℝ} {J : ℕ} (hV : ValidIntervals η X₀ P Q J)
    {L : ℝ} (hL : 4 ≤ L) (hlog : L / 2 ≤ Real.log X₀) : (L / 2) ^ 48 < P J := by
  have hJ := hV.J_one_le
  have hPJ := P_gt_ten hV hJ
  have hQnext : Real.exp (Real.sqrt (Real.log X₀)) < Q (J + 1) := by
    by_contra hc
    have := hV.J_greatest (J + 1) (by omega) (not_lt.1 hc)
    omega
  have hQ0 : 0 < Q (J + 1) := lt_trans (Real.exp_pos _) hQnext
  have h1 : Real.sqrt (Real.log X₀) < Real.log (Q (J + 1)) :=
    (Real.lt_log_iff_exp_lt hQ0).2 hQnext
  have hL2 : (1 : ℝ) < L / 2 := by linarith
  have hsq : 0 < Real.sqrt (L / 2) := Real.sqrt_pos.2 (by linarith)
  have h2 : Real.log (L / 2) / 2 < Real.log (Real.log (Q (J + 1))) := by
    rw [← Real.log_sqrt (by linarith : (0 : ℝ) ≤ L / 2)]
    exact Real.log_lt_log hsq (lt_of_le_of_lt (Real.sqrt_le_sqrt hlog) h1)
  have hlogPJ : 1 < Real.log (P J) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hA1 := hV.A1 (J + 1) (by omega)
  rw [Nat.add_sub_cancel] at hA1
  have hcast : (2 : ℝ) ≤ ((J + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ J + 1)
  have hcoef : η / (4 * ((J + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / 96 := by
    have h4 : (4 : ℝ) ≤ ((J + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    rw [div_le_iff₀ (by positivity)]
    have := hV.eta_lt
    linarith
  have h3 : Real.log (Real.log (Q (J + 1))) ≤ 1 / 96 * (Real.log (P J) - 1) := by
    have h4 := le_trans hA1 hcoef
    rwa [div_le_iff₀ (by linarith)] at h4
  have h5 : Real.log ((L / 2) ^ 48) < Real.log (P J) := by
    rw [Real.log_pow]
    push_cast
    linarith
  exact (Real.log_lt_log_iff (pow_pos (by linarith) _) (by linarith)).1 h5

/-! ### Triple integrals -/

lemma triple_sum {ι : Type*} (s : Finset ι) (c : ι → ℂ) (K : ι → ℝ × ℝ × ℝ → ℂ)
    (hK : ∀ i, Continuous (K i)) (a b a' b' : ℝ) :
    ∑ i ∈ s, c i * (∫ x in (0 : ℝ)..a, ∫ y in (0 : ℝ)..b, ∫ z in a'..b', K i (x, y, z)) =
      ∫ x in (0 : ℝ)..a, ∫ y in (0 : ℝ)..b, ∫ z in a'..b', ∑ i ∈ s, c i * K i (x, y, z) := by
  have h1 : ∀ i, Continuous (fun q : ℝ × ℝ => ∫ z in a'..b', K i (q.1, q.2, z)) := by
    intro i
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (q : ℝ × ℝ) (z : ℝ) => K i (q.1, q.2, z)) ?_ a' b'
    exact (hK i).comp (by fun_prop :
      Continuous (fun r : (ℝ × ℝ) × ℝ => (r.1.1, r.1.2, r.2)))
  have h2 : ∀ i, Continuous (fun x : ℝ => ∫ y in (0 : ℝ)..b, ∫ z in a'..b', K i (x, y, z)) := by
    intro i
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (x y : ℝ) => ∫ z in a'..b', K i (x, y, z)) (h1 i) 0 b
  have e1 : ∀ x y : ℝ, (∫ z in a'..b', ∑ i ∈ s, c i * K i (x, y, z)) =
      ∑ i ∈ s, c i * ∫ z in a'..b', K i (x, y, z) := by
    intro x y
    rw [intervalIntegral.integral_finset_sum]
    · exact Finset.sum_congr rfl fun i _ => intervalIntegral.integral_const_mul _ _
    · intro i _
      exact (continuous_const.mul ((hK i).comp (by fun_prop :
        Continuous (fun z : ℝ => (x, y, z))))).intervalIntegrable _ _
  have e2 : ∀ x : ℝ, (∫ y in (0 : ℝ)..b, ∫ z in a'..b', ∑ i ∈ s, c i * K i (x, y, z)) =
      ∑ i ∈ s, c i * ∫ y in (0 : ℝ)..b, ∫ z in a'..b', K i (x, y, z) := by
    intro x
    simp only [e1]
    rw [intervalIntegral.integral_finset_sum]
    · exact Finset.sum_congr rfl fun i _ => intervalIntegral.integral_const_mul _ _
    · intro i _
      exact (continuous_const.mul ((h1 i).comp (by fun_prop :
        Continuous (fun y : ℝ => (x, y))))).intervalIntegrable _ _
  simp only [e2]
  rw [intervalIntegral.integral_finset_sum]
  · exact (Finset.sum_congr rfl fun i _ => intervalIntegral.integral_const_mul _ _).symm
  · intro i _
    exact (continuous_const.mul (h2 i)).intervalIntegrable _ _

lemma integral_exp_neg_le {L a : ℝ} (hL : 0 < L) :
    ∫ α in (0 : ℝ)..a, Real.exp (-(L * α)) ≤ 1 / L := by
  have hderiv : ∀ x ∈ Set.uIcc 0 a,
      HasDerivAt (fun α => -(Real.exp (-(L * α)) / L)) (Real.exp (-(L * x))) x := by
    intro x _
    have h1 : HasDerivAt (fun α => -(L * α)) (-L) x := by
      simpa using ((hasDerivAt_id x).const_mul L).neg
    have h2 := (h1.exp.div_const L).neg
    convert h2 using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous (fun α => Real.exp (-(L * α)))).intervalIntegrable _ _)]
  have h0 : Real.exp (-(L * 0)) = 1 := by simp
  have h1 : 0 ≤ Real.exp (-(L * a)) / L := div_nonneg (Real.exp_pos _).le hL.le
  rw [h0]
  linarith

lemma integral_rpow_le {L a : ℝ} (hL : 0 < L) (ha : 0 ≤ a) :
    ∫ β in (0 : ℝ)..a, (β + 1 / L) ^ (-(3 / 2) : ℝ) ≤ 2 * Real.sqrt L := by
  have hinv : 0 < 1 / L := by positivity
  have hpos : ∀ x ∈ Set.uIcc 0 a, 0 < x + 1 / L := by
    intro x hx
    rw [Set.uIcc_of_le ha] at hx
    linarith [hx.1]
  have hcont : ContinuousOn (fun β : ℝ => (β + 1 / L) ^ (-(3 / 2) : ℝ)) (Set.uIcc 0 a) :=
    ContinuousOn.rpow_const (by fun_prop) fun x hx => Or.inl (hpos x hx).ne'
  have hderiv : ∀ x ∈ Set.uIcc 0 a,
      HasDerivAt (fun β => -2 * (β + 1 / L) ^ (-(1 / 2) : ℝ))
        ((x + 1 / L) ^ (-(3 / 2) : ℝ)) x := by
    intro x hx
    have h1 : HasDerivAt (fun β => β + 1 / L) 1 x := (hasDerivAt_id x).add_const _
    have h2 := (h1.rpow_const (p := (-(1 / 2) : ℝ)) (Or.inl (hpos x hx).ne')).const_mul (-2)
    convert h2 using 1
    rw [show (-(1 / 2) : ℝ) - 1 = -(3 / 2) by norm_num]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have h0 : (0 + 1 / L) ^ (-(1 / 2) : ℝ) = Real.sqrt L := by
    rw [zero_add, one_div, Real.inv_rpow hL.le, Real.rpow_neg hL.le, inv_inv,
      Real.sqrt_eq_rpow]
  have h1 : 0 ≤ (a + 1 / L) ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (by linarith) _
  rw [h0]
  linarith

/-! ### The `Λ_ℓ` sums -/

lemma lambdaSum_meanValue {C : ℝ}
    (hMV : ∀ (T : ℝ), 2 ≤ T → ∀ (S : Finset ℕ),
      (∀ m ∈ S, 4 * T ^ 2 ≤ (m : ℝ)) → ∀ (b : ℕ → ℂ) (a : ℕ → ℝ),
      (∀ m ∈ S, ‖b m‖ ≤ a m * ArithmeticFunction.vonMangoldt m) →
      (∫ t in (-T)..T,
          ‖∑ m ∈ S, b m *
            Complex.exp (-((t : ℂ) * (Real.log (m : ℝ) : ℂ)) * Complex.I)‖ ^ 2) ≤
        C * ∑ m ∈ S, a m ^ 2 * ArithmeticFunction.vonMangoldt m * (m : ℝ))
    {h : ℕ → ℂ} (hcm : IsCompletelyMultiplicative h) (hb : ∀ n : ℕ, 1 ≤ n → ‖h n‖ ≤ 1)
    {y x T σ : ℝ} (hT : 2 ≤ T) (hy : 4 * T ^ 2 ≤ y) :
    (∫ t in (-T)..T, ‖ghsLambdaSum y x h ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) ≤
      C * ∑ m ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun m : ℕ => y < (m : ℝ) ∧ (m : ℝ) < x / y),
        ArithmeticFunction.vonMangoldt m / (m : ℝ) ^ (2 * σ - 1) := by
  set S := (Finset.Icc 1 ⌊x⌋₊).filter (fun m : ℕ => y < (m : ℝ) ∧ (m : ℝ) < x / y) with hS
  have hm1 : ∀ m ∈ S, 1 ≤ m := fun m hm => by
    rw [hS, Finset.mem_filter, Finset.mem_Icc] at hm
    exact hm.1.1
  have hmy : ∀ m ∈ S, 4 * T ^ 2 ≤ (m : ℝ) := fun m hm => by
    rw [hS, Finset.mem_filter] at hm
    linarith [hm.2.1]
  have hnorm := ghsDefs.2.2.2.1 y h hcm hb
  have hbm : ∀ m ∈ S, ‖lambdaEll y h m * (m : ℂ) ^ (-(σ : ℂ))‖ ≤
      (m : ℝ) ^ (-σ) * ArithmeticFunction.vonMangoldt m := by
    intro m hm
    have hm0 : 0 < m := hm1 m hm
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos hm0, Complex.neg_re, Complex.ofReal_re,
      mul_comm]
    exact mul_le_mul_of_nonneg_left (hnorm m) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have h1 := hMV T hT S hmy (fun m => lambdaEll y h m * (m : ℂ) ^ (-(σ : ℂ)))
    (fun m => (m : ℝ) ^ (-σ)) hbm
  have e1 : ∀ t : ℝ, ghsLambdaSum y x h ((σ : ℂ) + (t : ℂ) * Complex.I) =
      ∑ m ∈ S, lambdaEll y h m * (m : ℂ) ^ (-(σ : ℂ)) *
        Complex.exp (-((t : ℂ) * (Real.log (m : ℝ) : ℂ)) * Complex.I) := by
    intro t
    unfold ghsLambdaSum
    rw [← hS]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm0 : (m : ℂ) ≠ 0 := by
      have : 0 < m := hm1 m hm
      exact_mod_cast this.ne'
    rw [neg_add, Complex.cpow_add _ _ hm0, mul_assoc]
    congr 2
    rw [Complex.cpow_def_of_ne_zero hm0, Complex.natCast_log]
    congr 1
    ring
  have e2 : ∑ m ∈ S, ((m : ℝ) ^ (-σ)) ^ 2 * ArithmeticFunction.vonMangoldt m * (m : ℝ) =
      ∑ m ∈ S, ArithmeticFunction.vonMangoldt m / (m : ℝ) ^ (2 * σ - 1) := by
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm0 : (0 : ℝ) < m := by
      have : 0 < m := hm1 m hm
      exact_mod_cast this
    have e : ((m : ℝ) ^ (-σ)) ^ 2 * (m : ℝ) = ((m : ℝ) ^ (2 * σ - 1))⁻¹ := by
      rw [← Real.rpow_neg hm0.le, ← Real.rpow_natCast, ← Real.rpow_mul hm0.le]
      conv_lhs => arg 2; rw [← Real.rpow_one (m : ℝ)]
      rw [← Real.rpow_add hm0]
      congr 1
      push_cast
      ring
    rw [div_eq_mul_inv, ← e]
    ring
  simp only [e1]
  rw [e2] at h1
  exact h1

end HalaszBoundAux

open HalaszBoundAux

set_option maxHeartbeats 4000000 in
/-- **MRT eq. (A.9)**: Halász bound for the inclusion–exclusion sum at `t₁`. -/
theorem halaszSummatoryBound : HalaszSummatoryBoundStatement := by
  obtain ⟨CG, hCG0, hCG⟩ := ghsProp21
  obtain ⟨CV, hCV0, hCV⟩ := primeMeanValue
  obtain ⟨CE, hCE0, hCE⟩ := ghsEq26
  obtain ⟨Cm, hCm0, hMer⟩ := mertens_log
  set C2 : ℝ := Real.exp (3 * K32 + 3 * Real.exp 3 * (1 + Cm)) with hC2
  set C4 : ℝ := 2 * Real.exp (2 * K32 + 2 + 2 * Cm) with hC4
  set K : ℝ := (C2 * 2 * Real.sqrt 2 * Real.exp 1) * (Real.exp 1 * CV * CE) * 2 with hK
  have hC20 : 0 < C2 := Real.exp_pos _
  have hC40 : 0 < C4 := by rw [hC4]; positivity
  have hK0 : 0 < K := by rw [hK]; positivity
  set CM : ℝ := K * (Real.sqrt C4 + 1) + 4 * CG with hCM
  have hCM0 : 0 < CM := by rw [hCM]; positivity
  refine ⟨100 + CM, by linarith, ?_⟩
  intro η X₀ X M t₁ P Q J f hV hsX hX₀X hf hfb ht₁ _ hM0 hM
  have hJ := hV.J_one_le
  have hQJ10 : 10 < Q J := lt_trans (P_gt_ten hV hJ) (hV.P_lt_Q J hJ)
  have hX₀0 : 0 < X₀ := by
    rcases (le_trans (Real.sqrt_nonneg X) hsX).lt_or_eq with h | h
    · exact h
    · exfalso
      have h1 := hV.Q_J_le
      rw [← h] at h1
      simp at h1
      linarith
  have hX0 : 0 < X := lt_of_lt_of_le hX₀0 hX₀X
  have hsqX₀ : 2 < Real.sqrt (Real.log X₀) := by
    have h1 : Real.exp 2 < Real.exp (Real.sqrt (Real.log X₀)) := by
      refine lt_of_lt_of_le ?_ (le_trans hQJ10.le hV.Q_J_le)
      have h3 := Real.exp_one_lt_d9
      have h4 : Real.exp 2 = Real.exp 1 ^ 2 := by
        rw [sq, ← Real.exp_add]; norm_num
      have h5 : Real.exp 1 ^ 2 ≤ 3 ^ 2 :=
        pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) 2
      linarith
    exact Real.exp_lt_exp.1 h1
  have hlogX₀ : 4 < Real.log X₀ := by
    have h1 := (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 2)).1 hsqX₀
    linarith
  set L : ℝ := Real.log X with hL
  have hlogle : Real.log X₀ ≤ L := Real.log_le_log hX₀0 hX₀X
  have hL4 : 4 < L := lt_of_lt_of_le hlogX₀ hlogle
  have hL0 : 0 < L := by linarith
  have hexpL : Real.exp L = X := Real.exp_log hX0
  have hrpow0 : 0 ≤ L ^ (-(1 / 16 : ℝ)) := Real.rpow_nonneg hL0.le _
  rcases le_or_lt L 100 with hsmall | hbig
  · -- bounded range: the trivial bound suffices
    have htriv : ‖∑ I ∈ (Finset.Icc 1 J).powerset,
        (-1 : ℂ) ^ I.card * subsetSummatory P Q I f t₁ X‖ ≤ X := by
      rw [← sum_typical_summatory_eq P Q J f t₁ X]
      refine le_trans (norm_sum_le _ _) ?_
      refine le_trans (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun n hn => ?_) ?_
      · rw [Finset.mem_filter, Finset.mem_Icc] at hn
        have hn1 : 1 ≤ n := hn.1.1
        rw [norm_mul, norm_prime_cpow_neg_I n hn1, mul_one]
        exact hfb n hn1
      · rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        refine le_trans ?_ (Nat.floor_le hX0.le)
        exact_mod_cast le_trans (Finset.card_filter_le _ _) (by simp)
    have h1 : (100 : ℝ)⁻¹ ≤ L ^ (-(1 / 16 : ℝ)) := by
      have h2 : (100 : ℝ) ^ (-(1 / 16 : ℝ)) ≤ L ^ (-(1 / 16 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hL0 hsmall (by norm_num)
      refine le_trans ?_ h2
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h3 : (1 : ℝ) ≤ (100 + CM) * (Real.exp (-(M / 2)) + L ^ (-(1 / 16 : ℝ))) := by
      have h4 : (100 : ℝ) * (100 : ℝ)⁻¹ ≤
          (100 + CM) * (Real.exp (-(M / 2)) + L ^ (-(1 / 16 : ℝ))) := by
        refine mul_le_mul (by linarith) ?_ (by norm_num) (by linarith)
        linarith [(Real.exp_pos (-(M / 2))).le]
      norm_num at h4 ⊢
      exact h4
    refine le_trans ?_ h3
    rw [one_div, inv_mul_le_iff₀ hX0, mul_one]
    exact htriv
  · -- the main range
    set y : ℝ := Q J with hy
    set T : ℝ := L ^ 2 with hT
    set h : ℕ → ℂ := fun n => f n * (n : ℂ) ^ (-(t₁ : ℂ) * Complex.I) with hh
    have hhcm : IsCompletelyMultiplicative h := by
      refine ⟨by simp [hh, hf.1], fun m n hm hn => ?_⟩
      simp only [hh]
      rw [hf.2 m n hm hn, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
      ring
    have hhb : ∀ n : ℕ, 1 ≤ n → ‖h n‖ ≤ 1 := by
      intro n hn
      simp only [hh]
      rw [norm_mul, norm_prime_cpow_neg_I n hn, mul_one]
      exact hfb n hn
    set F : Finset ℕ → ℕ → ℂ := fun I n => gSubset P Q I n * h n with hF
    have hFcm : ∀ I, IsCompletelyMultiplicative (F I) := by
      intro I
      have hg := gSubset_isCompletelyMultiplicative P Q I
      refine ⟨by simp only [hF]; rw [hg.1, hhcm.1, one_mul], fun m n hm hn => ?_⟩
      simp only [hF]
      rw [hg.2 m n hm hn, hhcm.2 m n hm hn]
      ring
    have hFb : ∀ I, ∀ n : ℕ, 1 ≤ n → ‖F I n‖ ≤ 1 := by
      intro I n hn
      simp only [hF]
      rw [norm_mul]
      exact mul_le_one₀ (gSubset_norm_le_one P Q I n) (norm_nonneg _) (hhb n hn)
    -- sizes
    have hlogX₀half : L / 2 ≤ Real.log X₀ := by
      have h1 : Real.log (Real.sqrt X) ≤ Real.log X₀ :=
        Real.log_le_log (Real.sqrt_pos.2 hX0) hsX
      rwa [Real.log_sqrt hX0.le] at h1
    have hPJ : (L / 2) ^ 48 < P J := P_J_large hV (by linarith) hlogX₀half
    have hyP : P J < y := hV.P_lt_Q J hJ
    have hy4 : 4 * T ^ 2 ≤ y := by
      have h1 : 4 * T ^ 2 ≤ (L / 2) ^ 48 := by
        have e : (L / 2) ^ 48 = (L / 2) ^ 4 * (L / 2) ^ 44 := by rw [← pow_add]
        have h2 : (50 : ℝ) ^ 44 ≤ (L / 2) ^ 44 := pow_le_pow_left₀ (by norm_num) (by linarith) 44
        have h3 : (64 : ℝ) ≤ (50 : ℝ) ^ 44 := by norm_num
        have h4 : (L / 2) ^ 4 * 64 ≤ (L / 2) ^ 4 * (L / 2) ^ 44 :=
          mul_le_mul_of_nonneg_left (le_trans h3 h2) (by positivity)
        have e2 : (L / 2) ^ 4 * 64 = 4 * T ^ 2 := by rw [hT]; ring
        rw [e, ← e2]
        exact h4
      linarith
    have hT2 : 2 ≤ T := by
      rw [hT]
      exact le_trans (by norm_num : (2 : ℝ) ≤ 100 ^ 2) (pow_le_pow_left₀ (by norm_num) hbig.le 2)
    have hyT : (10 : ℝ) ^ 4 ≤ y := by
      have h1 : (100 : ℝ) ^ 2 ≤ T := by rw [hT]; exact pow_le_pow_left₀ (by norm_num) hbig.le 2
      have h2 : ((100 : ℝ) ^ 2) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
      have h3 : (10 : ℝ) ^ 4 ≤ ((100 : ℝ) ^ 2) ^ 2 := by norm_num
      linarith only [h2, h3, hy4, sq_nonneg T]
    have hy10 : 10 ≤ y := le_trans (by norm_num) hyT
    have hy2 : 2 ≤ y := by linarith
    have hy0 : 0 < y := by linarith
    have hlogy8 : 8 ≤ Real.log y := by
      rw [Real.le_log_iff_exp_le hy0]
      have h1 := Real.exp_one_lt_d9
      have h2 : Real.exp 8 = Real.exp 1 ^ 8 := by
        rw [← Real.exp_nat_mul]; norm_num
      have h3 : Real.exp 1 ^ 8 ≤ (2.72 : ℝ) ^ 8 :=
        pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) 8
      have h4 : (2.72 : ℝ) ^ 8 ≤ 10 ^ 4 := by norm_num
      linarith
    have hlogy0 : 0 < Real.log y := by linarith
    have hlogyL : Real.log y ≤ Real.sqrt L := by
      have h1 : Real.log y ≤ Real.sqrt (Real.log X₀) := by
        have h2 := Real.log_le_log hy0 hV.Q_J_le
        rwa [Real.log_exp] at h2
      exact le_trans h1 (Real.sqrt_le_sqrt hlogle)
    have hsqrtL : 10 ≤ Real.sqrt L := by
      have h1 : Real.sqrt 100 ≤ Real.sqrt L := Real.sqrt_le_sqrt hbig.le
      rwa [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h1
    have hsqrtsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL0.le
    have hy2X : y ^ 2 ≤ X := by
      have h1 : Real.log (y ^ 2) ≤ Real.log X := by
        rw [Real.log_pow, ← hL]
        push_cast
        have h2 : 10 * Real.sqrt L ≤ Real.sqrt L * Real.sqrt L :=
          mul_le_mul_of_nonneg_right hsqrtL (Real.sqrt_nonneg L)
        linarith only [h2, hsqrtsq, hlogyL, Real.sqrt_nonneg L]
      exact (Real.log_le_log_iff (by positivity) hX0).1 h1
    set ηy : ℝ := 1 / Real.log y with hηy
    have hηy0 : 0 < ηy := by rw [hηy]; positivity
    have hηy8 : ηy ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hlogy8
    have h1L : 1 / L ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hbig.le
    have h1L0 : 0 < 1 / L := by positivity
    have hcube : L ^ 3 / 6 ≤ X := by
      have h1 := Real.pow_div_factorial_le_exp (x := L) hL0.le 3
      rw [hexpL] at h1
      norm_num [Nat.factorial] at h1 ⊢
      exact h1
    have hTX : T ≤ X ^ (9 / 10 : ℝ) := by
      rw [Real.rpow_def_of_pos hX0, ← hL]
      have h1 := Real.pow_div_factorial_le_exp (x := L * (9 / 10)) (by positivity) 3
      refine le_trans ?_ h1
      norm_num [Nat.factorial]
      rw [hT]
      have h2 : L ^ 2 * 100 ≤ L ^ 2 * L := mul_le_mul_of_nonneg_left hbig.le (sq_nonneg _)
      linarith only [h2, sq_nonneg L]
    have hsum_le : ∀ v : ℝ, |v| ≤ T → |t₁ + v| ≤ X := by
      intro v hv
      have h1 : L ^ (1 / 16 : ℝ) ≤ L := by
        conv_rhs => rw [← Real.rpow_one L]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have h2 : L + T ≤ X / 2 := by
        have h3 : L ^ 2 * 100 ≤ L ^ 2 * L := mul_le_mul_of_nonneg_left hbig.le (sq_nonneg _)
        have h4 : L * 100 ≤ L * L := mul_le_mul_of_nonneg_left hbig.le hL0.le
        rw [hT]
        linarith only [hcube, h3, h4, sq_nonneg L]
      calc |t₁ + v| ≤ |t₁| + |v| := abs_add _ _
        _ ≤ X := by linarith
    -- maximum modulus
    set B : ℝ := Real.sqrt C4 * Real.sqrt L * Real.exp (-(M / 2)) + 1 with hB
    have hB1 : 1 ≤ B := by
      rw [hB]
      have : 0 ≤ Real.sqrt C4 * Real.sqrt L * Real.exp (-(M / 2)) := by positivity
      linarith
    have hFzero : ∀ σ t : ℝ, 1 + 1 / L ≤ σ → σ ≤ 2 → |t| ≤ T →
        Real.sqrt ‖ghsL 1 h ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          B * ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ := by
      intro σ t hσ1 hσ2 ht
      set B₀ : ℝ := C4 * L * Real.exp (-M) with hB₀
      have hB₀0 : 0 ≤ B₀ := by rw [hB₀]; positivity
      have hline : ∀ v : ℝ, |v| ≤ L ^ 2 →
          ‖ghsL 1 h (((1 + 1 / L : ℝ) : ℂ) + (v : ℂ) * Complex.I)‖ ≤ B₀ := by
        intro v hv
        have h1 := line_bound hMer hCm0 hf hfb hhcm hhb (t₁ := t₁) (X := X) (L := L) (M := M)
          (fun n => rfl) (by linarith) (by
            have := Real.add_one_le_exp L
            linarith) hL.symm (v := v) (hM _ (hsum_le v hv))
        exact h1
      have h1 := max_mod_bound hhcm hhb (by linarith : 4 ≤ L) hB₀0 hline hσ1 hσ2 ht
      set z : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I with hz
      have h2 : Real.sqrt (B₀ + 1) ≤ B := by
        have e : Real.sqrt B₀ = Real.sqrt C4 * Real.sqrt L * Real.exp (-(M / 2)) := by
          rw [hB₀, Real.sqrt_mul (by positivity), Real.sqrt_mul hC40.le]
          congr 1
          rw [show -M = -(M / 2) + -(M / 2) by ring, Real.exp_add,
            Real.sqrt_mul_self (Real.exp_pos _).le]
        rw [hB, ← e, Real.sqrt_le_left (by positivity)]
        have h3 := Real.sq_sqrt hB₀0
        have h4 : (Real.sqrt B₀ + 1) ^ 2 = Real.sqrt B₀ ^ 2 + 2 * Real.sqrt B₀ + 1 := by ring
        linarith only [h3, h4, Real.sqrt_nonneg B₀]
      calc Real.sqrt ‖ghsL 1 h z‖ ≤ Real.sqrt ((B₀ + 1) * ‖z‖ ^ 2) := Real.sqrt_le_sqrt h1
        _ = Real.sqrt (B₀ + 1) * ‖z‖ := by
            rw [Real.sqrt_mul (by linarith), Real.sqrt_sq (norm_nonneg _)]
        _ ≤ B * ‖z‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    -- the integrand
    set c₀ : ℝ := 1 + 1 / L with hc₀
    set cl : ℝ → ℝ := fun a => max 0 (min a ηy) with hcl
    have hcl0 : ∀ a, 0 ≤ cl a := fun a => le_max_left _ _
    have hclη : ∀ a, cl a ≤ ηy := fun a => max_le hηy0.le (min_le_right _ _)
    have hclid : ∀ a, a ∈ Set.uIcc 0 ηy → cl a = a := by
      intro a ha
      rw [Set.uIcc_of_le hηy0.le] at ha
      simp only [hcl]
      rw [min_eq_left ha.2, max_eq_right ha.1]
    set Kf : Finset ℕ → ℝ × ℝ × ℝ → ℂ := fun I q =>
      ghsIntegrand y X (F I) (cl q.1) (cl q.2.1) ((c₀ : ℂ) + (q.2.2 : ℂ) * Complex.I) *
        Complex.I with hKf
    have hKcont : ∀ I, Continuous (Kf I) := by
      intro I
      have hclc : Continuous cl := by rw [hcl]; fun_prop
      have hα : Continuous (fun q : ℝ × ℝ × ℝ => ((cl q.1 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (hclc.comp continuous_fst)
      have hβ : Continuous (fun q : ℝ × ℝ × ℝ => ((cl q.2.1 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (hclc.comp (continuous_fst.comp continuous_snd))
      have hs : Continuous (fun q : ℝ × ℝ × ℝ => (c₀ : ℂ) + (q.2.2 : ℂ) * Complex.I) :=
        continuous_const.add ((Complex.continuous_ofReal.comp
          (continuous_snd.comp continuous_snd)).mul continuous_const)
      have hw1 : Continuous (fun q : ℝ × ℝ × ℝ =>
          (c₀ : ℂ) + (q.2.2 : ℂ) * Complex.I - (cl q.1 : ℂ) - (cl q.2.1 : ℂ)) :=
        (hs.sub hα).sub hβ
      have hw1re : ∀ q : ℝ × ℝ × ℝ, 3 / 4 ≤
          ((c₀ : ℂ) + (q.2.2 : ℂ) * Complex.I - (cl q.1 : ℂ) - (cl q.2.1 : ℂ)).re := by
        intro q
        have e : ((c₀ : ℂ) + (q.2.2 : ℂ) * Complex.I - (cl q.1 : ℂ) - (cl q.2.1 : ℂ)).re =
            c₀ - cl q.1 - cl q.2.1 := by simp
        rw [e, hc₀]
        linarith [hclη q.1, hclη q.2.1]
      have hw1ne : ∀ q : ℝ × ℝ × ℝ,
          (c₀ : ℂ) + (q.2.2 : ℂ) * Complex.I - (cl q.1 : ℂ) - (cl q.2.1 : ℂ) ≠ 0 := by
        intro q h0
        have h1 := hw1re q
        rw [h0] at h1
        norm_num at h1
      have hS : Continuous (fun q : ℝ × ℝ × ℝ => ghsS y (F I)
          ((c₀ : ℂ) + (q.2.2 : ℂ) * Complex.I - (cl q.1 : ℂ) - (cl q.2.1 : ℂ))) := by
        unfold ghsS
        refine continuous_finset_prod _ fun p hp => ?_
        have hpp : p.Prime := (Finset.mem_filter.1 hp).2
        have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hpp.ne_zero
        refine Continuous.inv₀ (continuous_const.sub (continuous_const.mul
          (Continuous.const_cpow hw1.neg (Or.inl hp0)))) fun q h0 => ?_
        have e1 : F I p * (p : ℂ) ^ (-((c₀ : ℂ) + (q.2.2 : ℂ) * Complex.I - (cl q.1 : ℂ) -
            (cl q.2.1 : ℂ))) = 1 := (sub_eq_zero.1 h0).symm
        have e2 := le_trans (norm_z_le (hFb I) hpp _)
          (rpow_prime_le_three_quarters hpp (hw1re q))
        rw [e1, norm_one] at e2
        linarith
      have hLc : Continuous (fun q : ℝ × ℝ × ℝ => ghsL y (F I)
          ((c₀ : ℂ) + (q.2.2 : ℂ) * Complex.I + (cl q.2.1 : ℂ))) := by
        rw [continuous_iff_continuousAt]
        intro q
        have hre : 1 < ((c₀ : ℂ) + (q.2.2 : ℂ) * Complex.I + (cl q.2.1 : ℂ)).re := by
          have e : ((c₀ : ℂ) + (q.2.2 : ℂ) * Complex.I + (cl q.2.1 : ℂ)).re =
              c₀ + cl q.2.1 := by simp
          rw [e, hc₀]
          linarith [hcl0 q.2.1]
        have hd := (ghsDefs.2.2.2.2.1 y (F I) (hFcm I) (hFb I) _ hre).2
        exact ContinuousAt.comp (g := ghsL y (F I)) hd.continuousAt (hs.add hβ).continuousAt
      have hM' : ∀ g : ℝ × ℝ × ℝ → ℂ, Continuous g →
          Continuous (fun q => ghsLambdaSum y X (F I) (g q)) := by
        intro g hg
        unfold ghsLambdaSum
        refine continuous_finset_sum _ fun m hm => ?_
        have hm1 : 1 ≤ m := (Finset.mem_Icc.1 (Finset.mem_filter.1 hm).1).1
        have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
        exact continuous_const.mul (Continuous.const_cpow hg.neg (Or.inl hm0))
      have hXc : (X : ℂ) ≠ 0 := by exact_mod_cast hX0.ne'
      simp only [hKf]
      unfold ghsIntegrand
      exact ((((hS.mul hLc).mul (hM' _ (hs.sub hβ))).mul (hM' _ (hs.add hβ))).mul
        (Continuous.const_cpow hw1 (Or.inl hXc))).div hw1 hw1ne |>.mul continuous_const
    have htriple : ∀ I, ghsTripleIntegral y X T (F I) =
        (1 / ((Real.pi : ℂ) * Complex.I)) *
          ∫ α in (0 : ℝ)..ηy, ∫ β in (0 : ℝ)..ηy, ∫ t in (-T)..T, Kf I (α, β, t) := by
      intro I
      unfold ghsTripleIntegral
      rw [← hηy, ← hL, ← hc₀]
      congr 1
      refine intervalIntegral.integral_congr fun α hα => ?_
      refine intervalIntegral.integral_congr fun β hβ => ?_
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [hKf]
      rw [hclid α hα, hclid β hβ]
    set G : ℝ × ℝ × ℝ → ℂ := fun q =>
      ∑ I ∈ (Finset.Icc 1 J).powerset, (-1 : ℂ) ^ I.card * Kf I q with hG
    have hGcont : Continuous G := by
      rw [hG]
      exact continuous_finset_sum _ fun I _ => continuous_const.mul (hKcont I)
    have hsumtriple : ∑ I ∈ (Finset.Icc 1 J).powerset,
          (-1 : ℂ) ^ I.card * ghsTripleIntegral y X T (F I) =
        (1 / ((Real.pi : ℂ) * Complex.I)) *
          ∫ α in (0 : ℝ)..ηy, ∫ β in (0 : ℝ)..ηy, ∫ t in (-T)..T, G (α, β, t) := by
      simp only [htriple]
      rw [show (∫ α in (0 : ℝ)..ηy, ∫ β in (0 : ℝ)..ηy, ∫ t in (-T)..T, G (α, β, t)) =
          ∑ I ∈ (Finset.Icc 1 J).powerset, (-1 : ℂ) ^ I.card *
            ∫ α in (0 : ℝ)..ηy, ∫ β in (0 : ℝ)..ηy, ∫ t in (-T)..T, Kf I (α, β, t) by
        rw [triple_sum _ _ Kf hKcont], Finset.mul_sum]
      exact Finset.sum_congr rfl fun I _ => by ring
    -- the two sums over `Λ_ℓ`
    set K₁ : ℝ := (C2 * 2 * Real.sqrt 2 * Real.exp 1) * B * (Real.exp 1 * CV * CE) with hK₁
    have hK₁0 : 0 ≤ K₁ := by
      rw [hK₁]
      have : 0 ≤ B := by linarith
      positivity
    have hinner : ∀ α ∈ Set.Icc 0 ηy, ∀ β ∈ Set.Icc 0 ηy,
        ‖∫ t in (-T)..T, G (α, β, t)‖ ≤
          K₁ * X * Real.exp (-(L * α)) * (β + 1 / L) ^ (-(3 / 2) : ℝ) := by
      intro α hα β hβ
      set u : ℝ := β + 1 / L with hu
      have hu0 : 0 < u := by rw [hu]; linarith only [hβ.1, h1L0]
      have hu1 : u ≤ 1 := by rw [hu]; linarith only [hβ.2, hηy8, h1L]
      set lam : ℝ := (X / y) ^ β with hlam
      have hXy1 : 1 ≤ X / y := by
        rw [le_div_iff₀ hy0, one_mul]
        have h1 : y * 1 ≤ y * y := mul_le_mul_of_nonneg_left (by linarith only [hyT]) hy0.le
        have h2 : y * y ≤ X := by rw [← sq]; exact hy2X
        linarith only [h1, h2]
      have hXy0 : 0 < X / y := by positivity
      have hlam0 : 0 < lam := Real.rpow_pos_of_pos hXy0 _
      set Mm : ℝ → ℂ := fun t => ghsLambdaSum y X h (((c₀ - β : ℝ) : ℂ) + (t : ℂ) * Complex.I)
        with hMm
      set Mp : ℝ → ℂ := fun t => ghsLambdaSum y X h (((c₀ + β : ℝ) : ℂ) + (t : ℂ) * Complex.I)
        with hMp
      have hMc : ∀ σ : ℝ, Continuous
          (fun t : ℝ => ghsLambdaSum y X h ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
        intro σ
        unfold ghsLambdaSum
        refine continuous_finset_sum _ fun m hm => ?_
        have hm1 : 1 ≤ m := (Finset.mem_Icc.1 (Finset.mem_filter.1 hm).1).1
        have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
        exact continuous_const.mul (Continuous.const_cpow (by fun_prop) (Or.inl hm0))
      have hMmc : Continuous Mm := hMc _
      have hMpc : Continuous Mp := hMc _
      have hLu : u * L = β * L + 1 := by rw [hu]; field_simp
      have hXinvL : X ^ (1 / L) = Real.exp 1 := by
        rw [Real.rpow_def_of_pos hX0, ← hL, mul_one_div, div_self hL0.ne']
      have hEq : ∀ lm : ℝ, 0 < |lm| → |lm| ≤ 1 →
          ∑ m ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun m : ℕ => y < (m : ℝ) ∧ (m : ℝ) < X / y),
            ArithmeticFunction.vonMangoldt m / (m : ℝ) ^ (1 - lm) ≤
          CE * (X / y) ^ (max lm 0) * (1 / |lm|) := by
        intro lm h1 h2
        refine le_trans (hCE y X lm hy10 hy2X h1 h2) ?_
        exact mul_le_mul_of_nonneg_left (min_le_left _ _)
          (mul_nonneg hCE0.le (Real.rpow_nonneg hXy0.le _))
      have hmono : ∀ e₁ e₂ : ℝ, e₂ ≤ e₁ →
          ∑ m ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun m : ℕ => y < (m : ℝ) ∧ (m : ℝ) < X / y),
            ArithmeticFunction.vonMangoldt m / (m : ℝ) ^ e₁ ≤
          ∑ m ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun m : ℕ => y < (m : ℝ) ∧ (m : ℝ) < X / y),
            ArithmeticFunction.vonMangoldt m / (m : ℝ) ^ e₂ := by
        intro e₁ e₂ he
        refine Finset.sum_le_sum fun m hm => ?_
        have hm1 : 1 ≤ m := (Finset.mem_Icc.1 (Finset.mem_filter.1 hm).1).1
        have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
        exact div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg
          (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_le_rpow_of_exponent_le hmR he)
      have hMmsq : (∫ t in (-T)..T, ‖Mm t‖ ^ 2) ≤
          CV * (CE * (lam ^ 2 * Real.exp 1) * (1 / u)) := by
        have h1 := lambdaSum_meanValue (x := X) (σ := c₀ - β) hCV hhcm hhb hT2 hy4
        refine le_trans h1 (mul_le_mul_of_nonneg_left ?_ hCV0.le)
        set lm : ℝ := 2 * β + 1 / L with hlm
        have hlm0 : 0 < lm := by rw [hlm]; linarith only [hβ.1, h1L0]
        have hlm1 : lm ≤ 1 := by rw [hlm]; linarith only [hβ.2, hηy8, h1L]
        refine le_trans (hmono _ (1 - lm) (by rw [hc₀, hlm]; linarith)) ?_
        have h2 := hEq lm (by rwa [abs_of_pos hlm0]) (by rwa [abs_of_pos hlm0])
        rw [abs_of_pos hlm0, max_eq_left hlm0.le] at h2
        refine le_trans h2 ?_
        refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ hCE0.le)
          (one_div_le_one_div_of_le hu0 (by rw [hu, hlm]; linarith only [hβ.1])) (by positivity)
          (by positivity)
        have e : (X / y) ^ lm = lam ^ 2 * (X / y) ^ (1 / L) := by
          rw [hlm, Real.rpow_add hXy0, hlam, ← Real.rpow_natCast ((X / y) ^ β) 2,
            ← Real.rpow_mul hXy0.le]
          congr 2
          push_cast
          ring
        rw [e]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        rw [← hXinvL]
        exact Real.rpow_le_rpow hXy0.le (div_le_self hX0.le (by linarith)) h1L0.le
      have hMpsq : (∫ t in (-T)..T, ‖Mp t‖ ^ 2) ≤ CV * (CE * (1 / u)) := by
        have h1 := lambdaSum_meanValue (x := X) (σ := c₀ + β) hCV hhcm hhb hT2 hy4
        refine le_trans h1 (mul_le_mul_of_nonneg_left ?_ hCV0.le)
        set lm : ℝ := -(2 * β + 2 / L) with hlm
        have h2L : 2 / L = 2 * (1 / L) := by ring
        have hlm0 : lm < 0 := by rw [hlm, h2L]; linarith [hβ.1]
        have habs : |lm| = 2 * β + 2 / L := by rw [abs_of_neg hlm0, hlm, neg_neg]
        refine le_trans (hmono _ (1 - lm) (by rw [hc₀, hlm, h2L]; linarith)) ?_
        have h2 := hEq lm (abs_pos.2 hlm0.ne) (by rw [habs, h2L]; linarith [hβ.2])
        rw [max_eq_right hlm0.le, Real.rpow_zero, mul_one, habs] at h2
        refine le_trans h2 (mul_le_mul_of_nonneg_left ?_ hCE0.le)
        exact one_div_le_one_div_of_le hu0 (by rw [h2L]; linarith [hβ.1])
      have hprodint : (∫ t in (-T)..T, ‖Mm t‖ * ‖Mp t‖) ≤
          Real.exp 1 * CV * CE * lam / u := by
        have hTT : -T ≤ T := by linarith
        have hle : (∫ t in (-T)..T, ‖Mm t‖ * ‖Mp t‖) ≤
            ∫ t in (-T)..T, (lam⁻¹ / 2 * ‖Mm t‖ ^ 2 + lam / 2 * ‖Mp t‖ ^ 2) := by
          refine intervalIntegral.integral_mono_on hTT
            ((hMmc.norm.mul hMpc.norm).intervalIntegrable _ _)
            (((continuous_const.mul (hMmc.norm.pow 2)).add
              (continuous_const.mul (hMpc.norm.pow 2))).intervalIntegrable _ _) fun t _ => ?_
          have h1 : 0 ≤ (‖Mm t‖ - lam * ‖Mp t‖) ^ 2 / (2 * lam) := by positivity
          have e : (‖Mm t‖ - lam * ‖Mp t‖) ^ 2 / (2 * lam) =
              lam⁻¹ / 2 * ‖Mm t‖ ^ 2 + lam / 2 * ‖Mp t‖ ^ 2 - ‖Mm t‖ * ‖Mp t‖ := by
            field_simp
            ring
          linarith
        have hIm : IntervalIntegrable (fun t => lam⁻¹ / 2 * ‖Mm t‖ ^ 2) volume (-T) T :=
          (continuous_const.mul (hMmc.norm.pow 2)).intervalIntegrable _ _
        have hIp : IntervalIntegrable (fun t => lam / 2 * ‖Mp t‖ ^ 2) volume (-T) T :=
          (continuous_const.mul (hMpc.norm.pow 2)).intervalIntegrable _ _
        rw [intervalIntegral.integral_add hIm hIp, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul] at hle
        have h1 := mul_le_mul_of_nonneg_left hMmsq
          (by positivity : 0 ≤ lam⁻¹ / 2)
        have h2 := mul_le_mul_of_nonneg_left hMpsq (by positivity : 0 ≤ lam / 2)
        have e : lam⁻¹ / 2 * (CV * (CE * (lam ^ 2 * Real.exp 1) * (1 / u))) +
            lam / 2 * (CV * (CE * (1 / u))) =
            (Real.exp 1 + 1) / 2 * (CV * CE * lam / u) := by
          field_simp
          ring
        have h3 : (Real.exp 1 + 1) / 2 * (CV * CE * lam / u) ≤
            Real.exp 1 * (CV * CE * lam / u) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)
          linarith
        have e2 : Real.exp 1 * (CV * CE * lam / u) = Real.exp 1 * CV * CE * lam / u := by ring
        linarith
      -- pointwise bound for the integrand
      set A0 : ℝ := (C2 * 2 * Real.sqrt 2 * Real.exp 1) * B * X ^ (1 - α - β) *
        u ^ (-(1 / 2) : ℝ) with hA0
      have hA00 : 0 ≤ A0 := by
        rw [hA0]
        have : 0 ≤ B := by linarith
        have := Real.rpow_nonneg hX0.le (1 - α - β)
        have := Real.rpow_nonneg hu0.le (-(1 / 2) : ℝ)
        positivity
      have hpt : ∀ t ∈ Set.Icc (-T) T, ‖G (α, β, t)‖ ≤ A0 * (‖Mm t‖ * ‖Mp t‖) := by
        intro t ht
        have hαu : α ∈ Set.uIcc 0 ηy := by rwa [Set.uIcc_of_le hηy0.le]
        have hβu : β ∈ Set.uIcc 0 ηy := by rwa [Set.uIcc_of_le hηy0.le]
        set w1 : ℂ := ((c₀ - α - β : ℝ) : ℂ) + (t : ℂ) * Complex.I with hw1
        set w2 : ℂ := ((c₀ + β : ℝ) : ℂ) + (t : ℂ) * Complex.I with hw2
        have e1 : (c₀ : ℂ) + (t : ℂ) * Complex.I - (α : ℂ) - (β : ℂ) = w1 := by
          rw [hw1]; push_cast; ring
        have e2 : (c₀ : ℂ) + (t : ℂ) * Complex.I + (β : ℂ) = w2 := by
          rw [hw2]; push_cast; ring
        have e3 : (c₀ : ℂ) + (t : ℂ) * Complex.I - (β : ℂ) =
            ((c₀ - β : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
          push_cast; ring
        have hFL : ∀ I ∈ (Finset.Icc 1 J).powerset, ghsL y (F I) w2 = ghsL y h w2 := by
          intro I hI
          unfold ghsL
          refine tsum_congr fun n => ?_
          congr 1
          unfold ghsLarge
          split_ifs with hr
          · simp only [hF]
            have : gSubset P Q I n = 1 := by
              rw [gSubset_eq_one_iff hr.1]
              intro j hj p hp hpn hc
              have h1 := hr.2 p hp hpn
              have hjJ := Finset.mem_Icc.1 (Finset.mem_powerset.1 hI hj)
              have h2 : Q j ≤ Q J := Q_mono hV hjJ.1 hjJ.2
              linarith [hc.2]
            rw [this, one_mul]
          · rfl
        have hFM : ∀ I ∈ (Finset.Icc 1 J).powerset, ∀ z : ℂ,
            ghsLambdaSum y X (F I) z = ghsLambdaSum y X h z := by
          intro I hI z
          unfold ghsLambdaSum
          refine Finset.sum_congr rfl fun m _ => ?_
          congr 1
          unfold lambdaEll
          refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun k _ => ?_
          have hpp := Nat.prime_of_mem_primeFactors hp
          split_ifs with hc
          · have : gSubset P Q I p = 1 := by
              rw [gSubset_apply_prime hpp]
              intro j hj hc'
              have hjJ := Finset.mem_Icc.1 (Finset.mem_powerset.1 hI hj)
              have h2 : Q j ≤ Q J := Q_mono hV hjJ.1 hjJ.2
              linarith [hc.2, hc'.2]
            simp only [hF]
            rw [this, one_mul]
          · rfl
        have hGeq : G (α, β, t) =
            (∑ I ∈ (Finset.Icc 1 J).powerset, (-1 : ℂ) ^ I.card * ghsS y (F I) w1) *
              ghsL y h w2 * Mm t * Mp t * ((X : ℂ) ^ w1 / w1) * Complex.I := by
          simp only [hG]
          rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun I hI => ?_
          simp only [hKf]
          rw [hclid α hαu, hclid β hβu]
          unfold ghsIntegrand
          rw [e1, e2, e3, hFL I hI, hFM I hI, hFM I hI]
          have e4 : ghsLambdaSum y X h w2 = Mp t := rfl
          have e5 : ghsLambdaSum y X h (((c₀ - β : ℝ) : ℂ) + (t : ℂ) * Complex.I) = Mm t := rfl
          rw [e4, e5]
          ring
        have hw1re : w1.re = c₀ - α - β := by simp [hw1]
        have hw1im : w1.im = t := by simp [hw1]
        have hw2re : w2.re = c₀ + β := by simp [hw2]
        have hw2im : w2.im = t := by simp [hw2]
        have hw1re34 : 3 / 4 ≤ c₀ - α - β := by
          rw [hc₀]; linarith [hα.2, hβ.2]
        have hw1n : 0 < ‖w1‖ := by
          have h1 : w1.re ≤ ‖w1‖ := by rw [Complex.norm_eq_abs]; exact Complex.re_le_abs w1
          refine lt_of_lt_of_le ?_ h1
          rw [hw1re]
          exact lt_of_lt_of_le (by norm_num) hw1re34
        have hXw : ‖(X : ℂ) ^ w1‖ = Real.exp 1 * X ^ (1 - α - β) := by
          rw [Complex.norm_eq_abs, Complex.abs_cpow_eq_rpow_re_of_pos hX0, hw1re,
            ← hXinvL, ← Real.rpow_add hX0]
          congr 1
          rw [hc₀]; ring
        have hw12 : ‖w2‖ ≤ 2 * ‖w1‖ := by
          have h1 : ‖w2‖ ^ 2 ≤ (2 * ‖w1‖) ^ 2 := by
            rw [mul_pow, Complex.norm_eq_abs, Complex.norm_eq_abs, Complex.sq_abs,
              Complex.sq_abs, Complex.normSq_apply, Complex.normSq_apply, hw1re, hw1im,
              hw2re, hw2im]
            have h2 : c₀ + β ≤ 2 * (c₀ - α - β) := by
              rw [hc₀]; linarith [hα.2, hβ.2]
            have h3 : 0 ≤ c₀ + β := by rw [hc₀]; linarith [hβ.1]
            have h4 := mul_self_le_mul_self h3 h2
            linarith only [h4, mul_self_nonneg t]
          exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h1
        have hSR := smooth_rough_bound hCm0 hMer hhcm hhb hV (y := y) (c := c₀) (α := α)
          (β := β) (t := t) hy2 hlogy8 (by rw [hc₀]; linarith) hα.1 hβ.1 hα.2 hβ.2
        rw [← hw1, ← hw2, ← hC2] at hSR
        have hFz := hFzero (c₀ + β) t (by linarith [hβ.1]) (by rw [hc₀]; linarith [hβ.2])
          (abs_le.2 ht)
        rw [← hw2] at hFz
        have hzeta : Real.exp ((∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-(c₀ + β))) / 2) ≤
            Real.sqrt 2 * u ^ (-(1 / 2) : ℝ) := by
          have h1 := exp_tsum_prime_rpow_le (σ := c₀ + β) (by rw [hc₀]; linarith [hβ.1])
          have e : c₀ + β - 1 = u := by rw [hc₀, hu]; ring
          rw [e] at h1
          have h2 : 1 + 1 / u ≤ 2 / u := by
            have e2 : 2 / u = 1 / u + 1 / u := by ring
            have : 1 ≤ 1 / u := by rwa [le_div_iff₀ hu0, one_mul]
            linarith
          have h3 := Real.sqrt_le_sqrt (le_trans h1 h2)
          rw [← Real.exp_half] at h3
          have e3 : Real.sqrt (2 / u) = Real.sqrt 2 * u ^ (-(1 / 2) : ℝ) := by
            rw [Real.sqrt_div (by norm_num), Real.rpow_neg hu0.le, ← Real.sqrt_eq_rpow,
              div_eq_mul_inv]
          rwa [e3] at h3
        have hSL : ‖∑ I ∈ (Finset.Icc 1 J).powerset, (-1 : ℂ) ^ I.card * ghsS y (F I) w1‖ *
            ‖ghsL y h w2‖ ≤
            C2 * (B * (2 * ‖w1‖)) * (Real.sqrt 2 * u ^ (-(1 / 2) : ℝ)) := by
          refine le_trans hSR ?_
          refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ hC20.le) hzeta (Real.exp_pos _).le
            (by
              have : 0 ≤ B := by linarith
              positivity)
          exact le_trans hFz (mul_le_mul_of_nonneg_left hw12 (by linarith))
        rw [hGeq]
        simp only [norm_mul, norm_div, Complex.norm_eq_abs Complex.I, Complex.abs_I, mul_one]
        rw [hXw]
        have hmain := mul_le_mul_of_nonneg_right hSL
          (by
            have := Real.rpow_nonneg hX0.le (1 - α - β)
            positivity : 0 ≤ ‖Mm t‖ * ‖Mp t‖ * (Real.exp 1 * X ^ (1 - α - β) / ‖w1‖))
        have eL : ∀ a b : ℝ, a * b * ‖Mm t‖ * ‖Mp t‖ *
            (Real.exp 1 * X ^ (1 - α - β) / ‖w1‖) =
            a * b * (‖Mm t‖ * ‖Mp t‖ * (Real.exp 1 * X ^ (1 - α - β) / ‖w1‖)) := by
          intro a b; ring
        rw [eL]
        refine le_trans hmain (le_of_eq ?_)
        rw [hA0]
        have hw1n' := hw1n.ne'
        generalize ‖w1‖ = W at hw1n' ⊢
        field_simp
        ring
      have hTT : -T ≤ T := by linarith
      have hGc : Continuous (fun t : ℝ => G (α, β, t)) :=
        hGcont.comp (by fun_prop : Continuous (fun t : ℝ => (α, β, t)))
      calc ‖∫ t in (-T)..T, G (α, β, t)‖
          ≤ ∫ t in (-T)..T, ‖G (α, β, t)‖ := intervalIntegral.norm_integral_le_integral_norm hTT
        _ ≤ ∫ t in (-T)..T, A0 * (‖Mm t‖ * ‖Mp t‖) :=
            intervalIntegral.integral_mono_on hTT (hGc.norm.intervalIntegrable _ _)
              ((continuous_const.mul (hMmc.norm.mul hMpc.norm)).intervalIntegrable _ _) hpt
        _ = A0 * ∫ t in (-T)..T, ‖Mm t‖ * ‖Mp t‖ := intervalIntegral.integral_const_mul _ _
        _ ≤ A0 * (Real.exp 1 * CV * CE * lam / u) := mul_le_mul_of_nonneg_left hprodint hA00
        _ = K₁ * (X ^ (1 - α - β) * lam) * (u ^ (-(1 / 2) : ℝ) / u) := by
            rw [hA0, hK₁]; ring
        _ ≤ K₁ * (X * Real.exp (-(L * α))) * u ^ (-(3 / 2) : ℝ) := by
            have e1 : u ^ (-(1 / 2) : ℝ) / u = u ^ (-(3 / 2) : ℝ) := by
              rw [div_eq_mul_inv, ← Real.rpow_neg_one u, ← Real.rpow_add hu0]
              norm_num
            have e2 : X ^ (1 - α - β) * lam ≤ X * Real.exp (-(L * α)) := by
              have h1 : lam ≤ X ^ β :=
                Real.rpow_le_rpow hXy0.le (div_le_self hX0.le (by linarith)) hβ.1
              have h2 : X * Real.exp (-(L * α)) = X ^ (1 - α - β) * X ^ β := by
                rw [← Real.rpow_add hX0]
                have e3 : Real.exp (-(L * α)) = X ^ (-α) := by
                  rw [Real.rpow_def_of_pos hX0, ← hL]
                  congr 1
                  ring
                rw [e3]
                conv_lhs => arg 1; rw [← Real.rpow_one X]
                rw [← Real.rpow_add hX0]
                congr 1
                ring
              rw [h2]
              exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hX0.le _)
            rw [e1]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e2 hK₁0)
              (Real.rpow_nonneg hu0.le _)
        _ = K₁ * X * Real.exp (-(L * α)) * u ^ (-(3 / 2) : ℝ) := by ring
    clear_value G
    have htripleNorm : ‖∫ α in (0 : ℝ)..ηy, ∫ β in (0 : ℝ)..ηy, ∫ t in (-T)..T, G (α, β, t)‖ ≤
        K₁ * X * (1 / L) * (2 * Real.sqrt L) := by
      have h1c : Continuous (fun q : ℝ × ℝ => ∫ t in (-T)..T, G (q.1, q.2, t)) := by
        refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun (q : ℝ × ℝ) (z : ℝ) => G (q.1, q.2, z)) ?_ (-T) T
        exact hGcont.comp (by fun_prop :
          Continuous (fun r : (ℝ × ℝ) × ℝ => (r.1.1, r.1.2, r.2)))
      have h2c : Continuous (fun α : ℝ =>
          ∫ β in (0 : ℝ)..ηy, ∫ t in (-T)..T, G (α, β, t)) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun (α β : ℝ) => ∫ t in (-T)..T, G (α, β, t)) h1c 0 ηy
      set Iβ : ℝ := ∫ β in (0 : ℝ)..ηy, (β + 1 / L) ^ (-(3 / 2) : ℝ) with hIβ
      have hφc : ContinuousOn (fun β : ℝ => (β + 1 / L) ^ (-(3 / 2) : ℝ)) (Set.uIcc 0 ηy) := by
        refine ContinuousOn.rpow_const (by fun_prop) fun x hx => Or.inl ?_
        rw [Set.uIcc_of_le hηy0.le] at hx
        have := hx.1
        positivity
      have hIβ0 : 0 ≤ Iβ := by
        refine intervalIntegral.integral_nonneg hηy0.le fun x hx => Real.rpow_nonneg ?_ _
        linarith [hx.1]
      have hIβle : Iβ ≤ 2 * Real.sqrt L := integral_rpow_le hL0 hηy0.le
      have hmid : ∀ α ∈ Set.Icc 0 ηy,
          ‖∫ β in (0 : ℝ)..ηy, ∫ t in (-T)..T, G (α, β, t)‖ ≤
            K₁ * X * Real.exp (-(L * α)) * Iβ := by
        intro α hα
        have hc1 : Continuous (fun β : ℝ => ∫ t in (-T)..T, G (α, β, t)) :=
          h1c.comp (by fun_prop : Continuous (fun β : ℝ => (α, β)))
        calc ‖∫ β in (0 : ℝ)..ηy, ∫ t in (-T)..T, G (α, β, t)‖
            ≤ ∫ β in (0 : ℝ)..ηy, ‖∫ t in (-T)..T, G (α, β, t)‖ :=
              intervalIntegral.norm_integral_le_integral_norm hηy0.le
          _ ≤ ∫ β in (0 : ℝ)..ηy,
                K₁ * X * Real.exp (-(L * α)) * (β + 1 / L) ^ (-(3 / 2) : ℝ) :=
              intervalIntegral.integral_mono_on hηy0.le (hc1.norm.intervalIntegrable _ _)
                (continuousOn_const.mul hφc).intervalIntegrable (fun β hβ => hinner α hα β hβ)
          _ = K₁ * X * Real.exp (-(L * α)) * Iβ := intervalIntegral.integral_const_mul _ _
      have hK₁X : 0 ≤ K₁ * X := mul_nonneg hK₁0 hX0.le
      calc ‖∫ α in (0 : ℝ)..ηy, ∫ β in (0 : ℝ)..ηy, ∫ t in (-T)..T, G (α, β, t)‖
          ≤ ∫ α in (0 : ℝ)..ηy, ‖∫ β in (0 : ℝ)..ηy, ∫ t in (-T)..T, G (α, β, t)‖ :=
            intervalIntegral.norm_integral_le_integral_norm hηy0.le
        _ ≤ ∫ α in (0 : ℝ)..ηy, K₁ * X * Iβ * Real.exp (-(L * α)) := by
            refine intervalIntegral.integral_mono_on hηy0.le (h2c.norm.intervalIntegrable _ _)
              ((by fun_prop : Continuous (fun α => K₁ * X * Iβ * Real.exp (-(L * α))))
                |>.intervalIntegrable _ _) fun α hα => ?_
            refine le_trans (hmid α hα) (le_of_eq (by ring))
        _ = K₁ * X * Iβ * ∫ α in (0 : ℝ)..ηy, Real.exp (-(L * α)) :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ K₁ * X * Iβ * (1 / L) :=
            mul_le_mul_of_nonneg_left (integral_exp_neg_le hL0) (mul_nonneg hK₁X hIβ0)
        _ ≤ K₁ * X * (2 * Real.sqrt L) * (1 / L) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hIβle hK₁X) h1L0.le
        _ = K₁ * X * (1 / L) * (2 * Real.sqrt L) := by ring
    -- collect
    set N : ℝ := ((Finset.Icc 1 J).powerset.card : ℝ) with hN
    have hNval : N = 2 ^ J := by
      rw [hN, Finset.card_powerset, Nat.card_Icc, Nat.add_sub_cancel]
      push_cast
      rfl
    have hNle : N ≤ 2 * Real.sqrt (Real.sqrt L) := by
      have h1 := log_Q_ge hV hJ
      have h2 : ((2 : ℝ) ^ J) ^ 2 ≤ (2 * Real.sqrt (Real.sqrt L)) ^ 2 := by
        have e : ((2 : ℝ) ^ J) ^ 2 = 4 ^ J := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        have e2 : (2 * Real.sqrt (Real.sqrt L)) ^ 2 = 4 * Real.sqrt L := by
          rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]; norm_num
        rw [e, e2]
        rw [← hy] at h1
        linarith [Real.sqrt_nonneg L]
      rw [hNval]
      exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h2
    have herr : ∀ I ∈ (Finset.Icc 1 J).powerset,
        ‖ghsTripleIntegral y X T (F I) - ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, F I n‖ ≤
          CG * (X * Real.log y / L + X * L / T) := by
      intro I _
      have h1 := hCG y X T (F I) hy10 hy2X (by linarith) hTX (hFcm I) (hFb I)
      rwa [← hL] at h1
    have hdecomp : ‖∑ I ∈ (Finset.Icc 1 J).powerset,
          (-1 : ℂ) ^ I.card * subsetSummatory P Q I f t₁ X‖ ≤
        ‖∑ I ∈ (Finset.Icc 1 J).powerset,
          (-1 : ℂ) ^ I.card * ghsTripleIntegral y X T (F I)‖ +
          N * (CG * (X * Real.log y / L + X * L / T)) := by
      have hsub : ∀ I, subsetSummatory P Q I f t₁ X = ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, F I n :=
        fun I => rfl
      simp only [hsub]
      set A : ℂ := ∑ I ∈ (Finset.Icc 1 J).powerset,
        (-1 : ℂ) ^ I.card * ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, F I n with hA
      set Bt : ℂ := ∑ I ∈ (Finset.Icc 1 J).powerset,
        (-1 : ℂ) ^ I.card * ghsTripleIntegral y X T (F I) with hBt
      have h1 : ‖Bt - A‖ ≤ N * (CG * (X * Real.log y / L + X * L / T)) := by
        rw [hA, hBt, ← Finset.sum_sub_distrib]
        refine le_trans (norm_sum_le _ _) ?_
        rw [hN, ← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun I hI => ?_
        rw [← mul_sub, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        exact herr I hI
      have h2 := norm_le_norm_add_norm_sub Bt A
      linarith
    have hmainterm : ‖∑ I ∈ (Finset.Icc 1 J).powerset,
          (-1 : ℂ) ^ I.card * ghsTripleIntegral y X T (F I)‖ ≤
        K₁ * X * (1 / L) * (2 * Real.sqrt L) := by
      rw [hsumtriple, norm_mul]
      have hpi : ‖(1 : ℂ) / ((Real.pi : ℂ) * Complex.I)‖ ≤ 1 := by
        rw [norm_div, norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_eq_abs, Complex.abs_I, mul_one, abs_of_pos Real.pi_pos,
          div_le_one Real.pi_pos]
        linarith [Real.two_le_pi]
      refine le_trans (mul_le_mul hpi htripleNorm (norm_nonneg _) zero_le_one) ?_
      rw [one_mul]
    have hsqrtdiv : Real.sqrt L / L = (Real.sqrt L)⁻¹ := by
      rw [div_eq_iff hL0.ne', inv_mul_eq_div, eq_div_iff (by positivity), hsqrtsq]
    have hmain2 : K₁ * X * (1 / L) * (2 * Real.sqrt L) =
        X * (K * (Real.sqrt C4 * Real.exp (-(M / 2)) + (Real.sqrt L)⁻¹)) := by
      have e : B * (Real.sqrt L / L) =
          Real.sqrt C4 * Real.exp (-(M / 2)) + (Real.sqrt L)⁻¹ := by
        rw [hsqrtdiv, hB]
        have h1 : Real.sqrt L ≠ 0 := by positivity
        field_simp
        ring
      rw [← e, hK₁, hK]
      ring
    have hsqrtrpow : (Real.sqrt L)⁻¹ ≤ L ^ (-(1 / 16 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hL0.le]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have herr2 : N * (CG * (X * Real.log y / L + X * L / T)) ≤
        X * (4 * CG * L ^ (-(1 / 16 : ℝ))) := by
      set r : ℝ := Real.sqrt (Real.sqrt L) with hr
      have hr0 : 0 < r := by rw [hr]; positivity
      have hrr : r * r = Real.sqrt L := Real.mul_self_sqrt (Real.sqrt_nonneg _)
      have e1 : X * L / T = X / L := by rw [hT]; field_simp; ring
      have h1 : X * Real.log y / L + X * L / T ≤ X * (2 * Real.sqrt L) / L := by
        rw [e1, ← add_div]
        refine div_le_div_of_nonneg_right ?_ hL0.le
        have h2 : X * Real.log y + X = X * (Real.log y + 1) := by ring
        rw [h2]
        exact mul_le_mul_of_nonneg_left (by linarith) hX0.le
      have h3 : N * (CG * (X * Real.log y / L + X * L / T)) ≤
          (2 * r) * (CG * (X * (2 * Real.sqrt L) / L)) := by
        refine mul_le_mul hNle (mul_le_mul_of_nonneg_left h1 hCG0.le) ?_ (by positivity)
        have : 0 ≤ X * Real.log y / L + X * L / T := by
          have := hlogy0.le
          positivity
        positivity
      have e2 : (2 * r) * (CG * (X * (2 * Real.sqrt L) / L)) = X * (4 * CG * r⁻¹) := by
        have h4 : L = r * r * (r * r) := by rw [hrr, hsqrtsq]
        rw [← hrr]
        conv_lhs => rw [show (2 * r) * (CG * (X * (2 * (r * r)) / L)) =
          X * (4 * CG) * (r * r * r / L) by ring]
        have h5 : r * r * r / L = r⁻¹ := by
          rw [div_eq_iff hL0.ne', inv_mul_eq_div, eq_div_iff hr0.ne']
          conv_rhs => rw [h4]
          ring
        rw [h5]
        ring
      have h6 : r⁻¹ ≤ L ^ (-(1 / 16 : ℝ)) := by
        have e3 : r = L ^ (1 / 4 : ℝ) := by
          rw [hr, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hL0.le]
          norm_num
        rw [e3, ← Real.rpow_neg hL0.le]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      refine le_trans h3 ?_
      rw [e2]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h6 (by positivity)) hX0.le
    have hfinal : ‖∑ I ∈ (Finset.Icc 1 J).powerset,
          (-1 : ℂ) ^ I.card * subsetSummatory P Q I f t₁ X‖ ≤
        X * ((100 + CM) * (Real.exp (-(M / 2)) + L ^ (-(1 / 16 : ℝ)))) := by
      refine le_trans hdecomp ?_
      refine le_trans (add_le_add (le_trans hmainterm (le_of_eq hmain2)) herr2) ?_
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ hX0.le
      set E : ℝ := Real.exp (-(M / 2)) with hE
      set R : ℝ := L ^ (-(1 / 16 : ℝ)) with hR
      have hE0 : 0 ≤ E := (Real.exp_pos _).le
      have h1 : K * (Real.sqrt C4 * E + (Real.sqrt L)⁻¹) ≤
          K * ((Real.sqrt C4 + 1) * (E + R)) := by
        refine mul_le_mul_of_nonneg_left ?_ hK0.le
        have h2 : (Real.sqrt C4 + 1) * (E + R) =
            Real.sqrt C4 * E + R + (Real.sqrt C4 * R + E) := by ring
        have h3 : 0 ≤ Real.sqrt C4 * R + E :=
          add_nonneg (mul_nonneg (Real.sqrt_nonneg _) hrpow0) hE0
        linarith
      have h4 : 4 * CG * R ≤ 4 * CG * (E + R) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h5 : CM * (E + R) ≤ (100 + CM) * (E + R) :=
        mul_le_mul_of_nonneg_right (by linarith) (add_nonneg hE0 hrpow0)
      have e : CM * (E + R) = K * ((Real.sqrt C4 + 1) * (E + R)) + 4 * CG * (E + R) := by
        rw [hCM]; ring
      linarith
    rw [one_div, inv_mul_le_iff₀ hX0]
    exact hfinal

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound
