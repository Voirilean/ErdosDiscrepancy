import Mathlib
import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Specs.LogAveragedElliott
import ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.Preliminaries
import SelbergSieve.Impl.GreenTao.ChenCount.SiftedLower.BFI.TypeII.OffDiagonal.BilinearKloosterman.SmallArgumentSpectrum.RegularSpectrum.KuznetsovSieve.TwoCuspBands.SpectralRealization.JointTrace.CommonSpectrum.WeightZeroTrace.ForwardFormula.ResolventTrace.IndexedTrace.RawKuznetsov.ResolventTransfer.StripTestTransfer.HeightPlancherel.Main
import SelbergSieve.Impl.GreenTao.ChenCount.SiftedLower.BFI.BombieriVinogradov.LargeSieve.Additive

noncomputable section
open scoped Classical BigOperators Topology
open MeasureTheory Filter
open Selberg.HeightPlancherel
open Selberg.LargeSieve

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux

/-! ### Elementary logarithmic and summation helpers -/

lemma log_one_add_ge {u : ℝ} (hu : 0 ≤ u) : u / (1 + u) ≤ Real.log (1 + u) := by
  have h1 : 0 < 1 + u := by linarith
  have h2 := Real.log_le_sub_one_of_pos (x := (1 + u)⁻¹) (inv_pos.mpr h1)
  rw [Real.log_inv] at h2
  have h3 : (1 + u)⁻¹ - 1 = -(u / (1 + u)) := by
    field_simp [h1.ne']
  rw [h3] at h2
  linarith

lemma log_succ_sub_log_ge {n N : ℕ} (hn : 1 ≤ n) (hnN : n < N) :
    (1 : ℝ) / (N : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogdiv : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) =
      Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) := by
    rw [Real.log_div (by positivity) (ne_of_gt hnpos)]
  rw [hlogdiv]
  have hratio : (((n + 1 : ℕ) : ℝ) / (n : ℝ)) = 1 + (1 / (n : ℝ)) := by
    field_simp [ne_of_gt hnpos]
  rw [hratio]
  have h1 : (1 / (n : ℝ)) / (1 + 1 / (n : ℝ)) ≤ Real.log (1 + 1 / (n : ℝ)) :=
    log_one_add_ge (by positivity)
  have h2 : (1 / (n : ℝ)) / (1 + 1 / (n : ℝ)) = 1 / ((n : ℝ) + 1) := by
    field_simp [ne_of_gt hnpos]
  have h3 : (1 : ℝ) / ((n : ℝ) + 1) ≥ 1 / (N : ℝ) := by
    gcongr
    exact_mod_cast (Nat.succ_le_of_lt hnN)
  linarith

lemma sum_intervalIntegral_le_of_ordered
    (H : ℝ → ℝ) (hH : Continuous H) (hH0 : ∀ x, 0 ≤ H x)
    (a b : ℕ → ℝ)
    (hab : ∀ n, 1 ≤ n → a n ≤ b n) :
    ∀ N : ℕ, 1 ≤ N →
      (∀ n, 1 ≤ n → n < N → b n ≤ a (n + 1)) →
      a 1 ≤ b N ∧
      ∑ n ∈ Finset.Icc 1 N, ∫ x in (a n)..(b n), H x ≤ ∫ x in (a 1)..(b N), H x := by
  have hint : ∀ u v : ℝ, IntervalIntegrable H volume u v :=
    fun u v => hH.intervalIntegrable u v
  intro N hN
  induction N with
  | zero => omega
  | succ M ih =>
    intro hgap
    by_cases hM : M = 0
    · subst hM
      constructor
      · simpa using hab 1 le_rfl
      · simp only [Finset.Icc_self, Finset.sum_singleton, zero_add]
        exact le_rfl
    · have hM1 : 1 ≤ M := by omega
      have hgapM : ∀ n, 1 ≤ n → n < M → b n ≤ a (n + 1) :=
        fun n hn hlt => hgap n hn (by omega)
      have ihpair := ih hM1 hgapM
      have hbM_ge_a1 : a 1 ≤ b M := ihpair.1
      have ihsum : ∑ n ∈ Finset.Icc 1 M, ∫ x in (a n)..(b n), H x ≤
          ∫ x in (a 1)..(b M), H x := ihpair.2
      have hbM_le_aM1 : b M ≤ a (M + 1) := hgap M hM1 (by omega)
      have haM1_le_bM1 : a (M + 1) ≤ b (M + 1) := hab (M + 1) (by omega)
      constructor
      · linarith
      · have hsum : ∑ n ∈ Finset.Icc 1 (M + 1), ∫ x in (a n)..(b n), H x =
            (∑ n ∈ Finset.Icc 1 M, ∫ x in (a n)..(b n), H x) +
              ∫ x in (a (M + 1))..(b (M + 1)), H x := by
          have hset : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
            ext x
            simp only [Finset.mem_Icc, Finset.mem_insert]
            omega
          rw [hset]
          have hnot : (M + 1) ∉ Finset.Icc 1 M := by simp
          rw [Finset.sum_insert hnot]
          ring
        have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
          (hint (a 1) (b M)) (hint (b M) (a (M + 1)))
        have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
          (hint (a 1) (a (M + 1))) (hint (a (M + 1)) (b (M + 1)))
        have hmid_nonneg : 0 ≤ ∫ x in (b M)..(a (M + 1)), H x :=
          intervalIntegral.integral_nonneg hbM_le_aM1 (fun x _ => hH0 x)
        have hwhole : ∫ x in (a 1)..(b (M + 1)), H x =
            (∫ x in (a 1)..(b M), H x) + (∫ x in (b M)..(a (M + 1)), H x) +
              ∫ x in (a (M + 1))..(b (M + 1)), H x := by
          rw [← hsplit2, ← hsplit1]
        rw [hsum, hwhole]
        linarith

/-! ### Fourier transform helpers -/

lemma plancherel_norm_sq {u : ℝ → ℂ} (hu : Integrable u) (huc : Continuous u)
    (hFu : Integrable (FT u)) :
    ∫ x : ℝ, ‖FT u x‖ ^ 2 = 2 * Real.pi * ∫ x : ℝ, ‖u x‖ ^ 2 := by
  have h := FT_parseval (u := u) (v := u) hu huc hu hFu
  have hmul : ∀ z : ℂ, z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z =>
    complex_mul_star_eq_norm_sq z
  have hconv : ((∫ x : ℝ, ‖FT u x‖ ^ 2 : ℝ) : ℂ) =
      ((2 * Real.pi * ∫ x : ℝ, ‖u x‖ ^ 2 : ℝ) : ℂ) := by
    calc
      ((∫ x : ℝ, ‖FT u x‖ ^ 2 : ℝ) : ℂ)
          = ∫ x : ℝ, ((‖FT u x‖ ^ 2 : ℝ) : ℂ) := (integral_ofReal).symm
      _ = ∫ x : ℝ, FT u x * starRingEnd ℂ (FT u x) := by
            congr 1; funext x; exact (hmul (FT u x)).symm
      _ = 2 * (Real.pi : ℂ) * ∫ x : ℝ, u x * starRingEnd ℂ (u x) := h
      _ = 2 * (Real.pi : ℂ) * ∫ x : ℝ, ((‖u x‖ ^ 2 : ℝ) : ℂ) := by
            congr 1; congr 1; funext x; exact hmul (u x)
      _ = 2 * (Real.pi : ℂ) * ((∫ x : ℝ, ‖u x‖ ^ 2 : ℝ) : ℂ) := by
            rw [show (∫ x : ℝ, ((‖u x‖ ^ 2 : ℝ) : ℂ)) =
              ((∫ x : ℝ, ‖u x‖ ^ 2 : ℝ) : ℂ) from integral_ofReal]
      _ = ((2 * Real.pi * ∫ x : ℝ, ‖u x‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  exact Complex.ofReal_injective hconv

lemma integrable_FT_of_contDiff_two_of_supp {u : ℝ → ℂ} {a b : ℝ}
    (hu : ContDiff ℝ 2 u) (hsupp : ∀ y, y ∉ Set.Icc a b → u y = 0) :
    Integrable (FT u) := by
  have hu1contDiff : ContDiff ℝ 1 (deriv u) := by
    have h := (contDiff_succ_iff_deriv (𝕜 := ℝ) (F := ℂ) (n := (1 : ℕ∞)) (f₂ := u)).mp ?_
    · exact h.2.2
    · simpa using hu
  have hu_diff : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hu1_diff : Differentiable ℝ (deriv u) := hu1contDiff.differentiable (by norm_num)
  have hu_cont : Continuous u := hu.continuous
  have hu1_cont : Continuous (deriv u) := hu.continuous_deriv (by norm_num)
  have hu2_cont : Continuous (deriv (deriv u)) := hu1contDiff.continuous_deriv (by norm_num)
  have htsupp : tsupport u ⊆ Set.Icc a b := by
    refine closure_minimal ?_ isClosed_Icc
    intro y hy
    by_contra hmem
    exact hy (hsupp y hmem)
  have htsupp1 : tsupport (deriv u) ⊆ Set.Icc a b := by
    refine closure_minimal ?_ isClosed_Icc
    intro y hy
    exact htsupp (support_deriv_subset hy)
  have hzero1 : ∀ y, y ∉ Set.Icc a b → deriv u y = 0 := by
    intro y hy
    by_contra hne
    exact hy (htsupp (support_deriv_subset hne))
  have hzero2 : ∀ y, y ∉ Set.Icc a b → deriv (deriv u) y = 0 := by
    intro y hy
    by_contra hne
    exact hy (htsupp1 (support_deriv_subset hne))
  have hd1 : ∀ y : ℝ, HasDerivAt u (deriv u y) y := fun y => (hu_diff y).hasDerivAt
  have hd2 : ∀ y : ℝ, HasDerivAt (deriv u) (deriv (deriv u) y) y := fun y =>
    (hu1_diff y).hasDerivAt
  have hu_int : Integrable u := integrable_of_supp hu_cont hsupp
  have hu1_int : Integrable (deriv u) := integrable_of_supp hu1_cont hzero1
  have hu2_int : Integrable (deriv (deriv u)) := integrable_of_supp hu2_cont hzero2
  have htend_u_top : Tendsto u atTop (𝓝 0) := by
    have hev : ∀ᶠ y : ℝ in atTop, u y = 0 :=
      (Filter.eventually_gt_atTop b).mono (fun y hy => hsupp y (by
        intro hmem; exact (not_le_of_gt hy) hmem.2))
    exact tendsto_const_nhds.congr' (hev.mono (fun y hy => hy.symm))
  have htend_u_bot : Tendsto u atBot (𝓝 0) := by
    have hev : ∀ᶠ y : ℝ in atBot, u y = 0 :=
      (Filter.eventually_lt_atBot a).mono (fun y hy => hsupp y (by
        intro hmem; exact (not_le_of_gt hy) hmem.1))
    exact tendsto_const_nhds.congr' (hev.mono (fun y hy => hy.symm))
  have htend_u1_top : Tendsto (deriv u) atTop (𝓝 0) := by
    have hev : ∀ᶠ y : ℝ in atTop, deriv u y = 0 :=
      (Filter.eventually_gt_atTop b).mono (fun y hy => hzero1 y (by
        intro hmem; exact (not_le_of_gt hy) hmem.2))
    exact tendsto_const_nhds.congr' (hev.mono (fun y hy => hy.symm))
  have htend_u1_bot : Tendsto (deriv u) atBot (𝓝 0) := by
    have hev : ∀ᶠ y : ℝ in atBot, deriv u y = 0 :=
      (Filter.eventually_lt_atBot a).mono (fun y hy => hzero1 y (by
        intro hmem; exact (not_le_of_gt hy) hmem.1))
    exact tendsto_const_nhds.congr' (hev.mono (fun y hy => hy.symm))
  exact FT_integrable hd1 hd2 hu_int hu1_int hu2_int
    htend_u_bot htend_u_top htend_u1_bot htend_u1_top

lemma integrable_norm_sq_FT {u : ℝ → ℂ} (hu : Integrable u)
    (hFu : Integrable (FT u)) : Integrable (fun x : ℝ => ‖FT u x‖ ^ 2) := by
  let M : ℝ := ∫ y : ℝ, ‖u y‖
  have hM_nonneg : 0 ≤ M := integral_nonneg (fun _ => norm_nonneg _)
  have hbound : ∀ x : ℝ, ‖FT u x‖ ^ 2 ≤ M * ‖FT u x‖ := by
    intro x
    have h1 : ‖FT u x‖ ≤ M := norm_FT_le (u := u) x
    have h2 : 0 ≤ ‖FT u x‖ := norm_nonneg _
    nlinarith
  refine (hFu.norm.const_mul M).mono' ?_ (Eventually.of_forall (fun x => ?_))
  · exact ((continuous_FT hu).norm.pow 2).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hbound x

lemma integrable_norm_sq_of_supp {u : ℝ → ℂ} {a b : ℝ} (h : Continuous u)
    (hsupp : ∀ x, x ∉ Set.Icc a b → u x = 0) :
    Integrable (fun x : ℝ => ‖u x‖ ^ 2) := by
  have hc : Continuous (fun x : ℝ => ‖u x‖ ^ 2) := h.norm.pow 2
  have hcs : HasCompactSupport (fun x : ℝ => ‖u x‖ ^ 2) :=
    HasCompactSupport.intro (K := Set.Icc a b) isCompact_Icc (fun x hx => by simp [hsupp x hx])
  exact Continuous.integrable_of_hasCompactSupport hc hcs

lemma hasDerivAt_FT_of_supp {u : ℝ → ℂ} {R : ℝ} (hu_cont : Continuous u)
    (hu_zero : ∀ y, y ∉ Set.Icc (-R) R → u y = 0) :
    ∀ x : ℝ, HasDerivAt (FT u)
      (FT (fun y : ℝ => ((y : ℂ) * Complex.I) * u y) x) x := by
  intro x
  let F : ℝ → ℝ → ℂ := fun z y => u y * Complex.exp ((z : ℂ) * (y : ℂ) * Complex.I)
  let F' : ℝ → ℝ → ℂ := fun z y =>
    u y * (Complex.exp ((z : ℂ) * (y : ℂ) * Complex.I) * ((y : ℂ) * Complex.I))
  let bound : ℝ → ℝ := fun y => ‖u y‖ * |y|
  have hu_int_each : ∀ z : ℝ, Integrable (F z) := by
    intro z
    refine integrable_of_supp (a := -R) (b := R) ?_ ?_
    · exact hu_cont.mul (by fun_prop : Continuous (fun y : ℝ =>
        Complex.exp ((z : ℂ) * (y : ℂ) * Complex.I)))
    · intro y hy; simp [F, hu_zero y hy]
  have hbound_int : Integrable bound := by
    have hbc : Continuous (fun y : ℝ => ((y : ℂ) * Complex.I) * u y) := by fun_prop
    have hbc_zero : ∀ y, y ∉ Set.Icc (-R) R → ((y : ℂ) * Complex.I) * u y = 0 := by
      intro y hy; simp [hu_zero y hy]
    have hbc_int : Integrable (fun y : ℝ => ((y : ℂ) * Complex.I) * u y) :=
      integrable_of_supp (a := -R) (b := R) hbc hbc_zero
    have hnorm := hbc_int.norm
    refine hnorm.congr (Eventually.of_forall (fun y => ?_))
    simp only [bound, Pi.norm_def, Real.norm_eq_abs, norm_mul, norm_mul, Complex.norm_I,
      mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_abs]
    ring
  have hF'_meas : AEStronglyMeasurable (F' x) volume := by
    have hcont : Continuous (F' x) := by
      dsimp only [F']
      fun_prop
    exact hcont.aestronglyMeasurable
  have hF_meas : ∀ᶠ z in 𝓝 x, AEStronglyMeasurable (F z) volume := by
    refine Eventually.of_forall (fun z => ?_)
    have hc : Continuous (F z) := by
      dsimp only [F]
      fun_prop
    exact hc.aestronglyMeasurable
  have hbound : ∀ᵐ y : ℝ ∂volume, ∀ z ∈ Metric.ball x (1 : ℝ), ‖F' z y‖ ≤ bound y := by
    refine Eventually.of_forall (fun y z _ => ?_)
    dsimp only [F', bound]
    have hexpnorm : ‖Complex.exp ((z : ℂ) * (y : ℂ) * Complex.I)‖ = 1 := by
      have hrw : (z : ℂ) * (y : ℂ) * Complex.I = (((z * y : ℝ) : ℂ)) * Complex.I := by
        push_cast; ring
      rw [hrw]
      exact Complex.norm_exp_ofReal_mul_I (z * y)
    rw [norm_mul, norm_mul, hexpnorm, one_mul]
    have hynorm : ‖(y : ℂ) * Complex.I‖ = |y| := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [hynorm]
  have hdiff : ∀ᵐ y : ℝ ∂volume, ∀ z ∈ Metric.ball x (1 : ℝ),
      HasDerivAt (fun z : ℝ => F z y) (F' z y) z := by
    refine Eventually.of_forall (fun y z _ => ?_)
    dsimp only [F, F']
    have hlin : HasDerivAt (fun z : ℝ => (z : ℂ) * (y : ℂ) * Complex.I)
        ((y : ℂ) * Complex.I) z := by
      have h1 : HasDerivAt (fun z : ℝ => (z : ℂ)) (1 : ℂ) z :=
        Complex.ofRealCLM.hasDerivAt
      have h2 : HasDerivAt (fun z : ℝ => (z : ℂ) * ((y : ℂ) * Complex.I))
          ((1 : ℂ) * ((y : ℂ) * Complex.I)) z := h1.mul_const _
      simpa [mul_assoc, one_mul] using h2
    have hexp : HasDerivAt (fun z : ℝ => Complex.exp ((z : ℂ) * (y : ℂ) * Complex.I))
        (Complex.exp ((z : ℂ) * (y : ℂ) * Complex.I) * ((y : ℂ) * Complex.I)) z :=
      hlin.cexp
    have hprod := hexp.const_mul (u y)
    convert hprod using 1
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (𝕜 := ℝ) (E := ℂ) (ε := (1 : ℝ)) (bound := bound)
    (F := F) (F' := F') (x₀ := x)
    zero_lt_one hF_meas (hu_int_each x) hF'_meas hbound hbound_int hdiff
  have hderiv : HasDerivAt (fun z : ℝ => ∫ y : ℝ, F z y) (∫ y : ℝ, F' x y) x := key.2
  have hfun : (fun z : ℝ => ∫ y : ℝ, F z y) = FT u := by
    funext z; rfl
  have hval : (∫ y : ℝ, F' x y) = FT (fun y : ℝ => ((y : ℂ) * Complex.I) * u y) x := by
    dsimp only [F']
    congr 1
    funext y
    ring
  rwa [hfun, hval] at hderiv

/-! ### The Dirichlet-polynomial integrand -/

def mvExp (t : ℝ) (n : ℕ) : ℂ :=
  Complex.exp ((t : ℂ) * (Real.log (n : ℝ) : ℂ) * Complex.I)

def mvf (a : ℕ → ℂ) (N : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, a n * mvExp t n

lemma contDiff_mvExp (n : ℕ) : ContDiff ℝ 2 (fun t : ℝ => mvExp t n) := by
  unfold mvExp
  have hlin : ContDiff ℝ 2 (fun t : ℝ => (t : ℂ) * (Real.log (n : ℝ) : ℂ) * Complex.I) := by
    have h1 : ContDiff ℝ 2 (fun t : ℝ => (t : ℂ)) := Complex.ofRealCLM.contDiff
    have h2 : ContDiff ℝ 2 (fun _ : ℝ => (Real.log (n : ℝ) : ℂ) * Complex.I) := contDiff_const
    simpa [mul_assoc] using h1.mul h2
  exact Complex.contDiff_exp.comp hlin

lemma contDiff_mvf (a : ℕ → ℂ) (N : ℕ) : ContDiff ℝ 2 (mvf a N) := by
  unfold mvf
  refine ContDiff.sum ?_
  intro n hn
  exact contDiff_const.mul (contDiff_mvExp n)

lemma continuous_mvf (a : ℕ → ℂ) (N : ℕ) : Continuous (mvf a N) :=
  (contDiff_mvf a N).continuous

lemma norm_mvExp (t : ℝ) (n : ℕ) : ‖mvExp t n‖ = 1 := by
  unfold mvExp
  have hrw : (t : ℂ) * (Real.log (n : ℝ) : ℂ) * Complex.I =
      (((t * Real.log (n : ℝ) : ℝ) : ℂ)) * Complex.I := by
    push_cast; ring
  rw [hrw]
  exact Complex.norm_exp_ofReal_mul_I (t * Real.log (n : ℝ))

lemma norm_mvf_le_sum (a : ℕ → ℂ) (N : ℕ) (t : ℝ) :
    ‖mvf a N t‖ ≤ ∑ n ∈ Finset.Icc 1 N, ‖a n‖ := by
  unfold mvf
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun n _ => ?_
  rw [norm_mul, norm_mvExp, mul_one]

lemma norm_mvf_sq_le (a : ℕ → ℂ) (N : ℕ) (t : ℝ) :
    ‖mvf a N t‖ ^ 2 ≤ (N : ℝ) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  have h1 : ‖mvf a N t‖ ≤ ∑ n ∈ Finset.Icc 1 N, ‖a n‖ := norm_mvf_le_sum a N t
  have h2 : (∑ n ∈ Finset.Icc 1 N, ‖a n‖) ^ 2 ≤
      (Finset.Icc 1 N).card * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hcard : ((Finset.Icc 1 N).card : ℝ) = (N : ℝ) := by
    rw [Nat.card_Icc]
    simp
  calc
    ‖mvf a N t‖ ^ 2 ≤ (∑ n ∈ Finset.Icc 1 N, ‖a n‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (Finset.Icc 1 N).card * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := h2
    _ = (N : ℝ) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by rw [hcard]

/-! ### Montgomery–Vaughan statement and proof -/

def HalaszMontgomeryVaughanStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (a : ℕ → ℂ) (N : ℕ) (T : ℝ), 1 ≤ N → 1 ≤ T →
    (∫ t in (-T)..T,
        ‖∑ n ∈ Finset.Icc 1 N, a n *
            Complex.exp ((t : ℂ) * (Real.log (n : ℝ) : ℂ) * Complex.I)‖ ^ 2) ≤
      C * (T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2

set_option maxHeartbeats 2000000 in
theorem halaszMontgomeryVaughan : HalaszMontgomeryVaughanStatement := by
  refine ⟨20, by norm_num, ?_⟩
  intro a N T hN hT
  change (∫ t in (-T)..T, ‖mvf a N t‖ ^ 2) ≤
    20 * (T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2
  let A : ℝ := ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2
  let I : ℝ := ∫ t in (-T)..T, ‖mvf a N t‖ ^ 2
  have hA_nonneg : 0 ≤ A := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hI_nonneg : 0 ≤ I :=
    intervalIntegral.integral_nonneg (by linarith : -T ≤ T) (fun t _ => sq_nonneg _)
  have hM_nonneg : 0 ≤ T + (N : ℝ) := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    linarith
  change I ≤ 20 * (T + (N : ℝ)) * A
  by_cases hA0 : A = 0
  · have hzeroA : ∀ n ∈ Finset.Icc 1 N, ‖a n‖ = 0 := by
      intro n hn
      have hsum0 : ∑ m ∈ Finset.Icc 1 N, ‖a m‖ ^ 2 = 0 := by
        dsimp [A] at hA0; exact hA0
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg
        (fun m _ => sq_nonneg (‖a m‖))).mp hsum0 n hn
      nlinarith [hterm, norm_nonneg (a n)]
    have hfzero : ∀ t : ℝ, mvf a N t = 0 := by
      intro t
      unfold mvf
      refine Finset.sum_eq_zero fun n hn => ?_
      have han : a n = 0 := by
        have hnorm0 : ‖a n‖ = 0 := hzeroA n hn
        have hnsq : Complex.normSq (a n) = 0 := by
          rw [Complex.normSq_eq_norm_sq, hnorm0]
          norm_num
        exact Complex.normSq_eq_zero.mp hnsq
      rw [han]
      simp
    have hI0 : I = 0 := by
      dsimp [I]
      simp [hfzero]
    rw [hI0, hA0]
    simp
  · have hApos : 0 < A := lt_of_le_of_ne hA_nonneg (Ne.symm hA0)
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hTpos : 0 < T := by linarith
    let ε : ℝ := 1 / (4 * (N : ℝ))
    have hεpos : 0 < ε := by dsimp [ε]; positivity
    have hεval : 2 * ε * (N : ℝ) = 1 / 2 := by
      dsimp [ε]
      field_simp [hNpos.ne']
      ring
    have hεle : ε ≤ 1 / 4 := by
      dsimp [ε]
      rw [div_le_div_iff (by positivity) (by norm_num)]
      nlinarith
    let R : ℝ := T + ε
    have hRpos : 0 < R := by dsimp [R]; linarith
    have hTR : T < R := by dsimp [R]; linarith
    have hTleR : T ≤ R := le_of_lt hTR
    let χ : ContDiffBump (0 : ℝ) := ContDiffBump.mk T R hTpos hTR
    have hχ_one_abs : ∀ t : ℝ, |t| ≤ T → (χ t : ℝ) = 1 := by
      intro t ht
      apply ContDiffBump.one_of_mem_closedBall
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      exact ht
    have hχ_one : ∀ t ∈ Set.Icc (-T) T, (χ t : ℝ) = 1 := by
      intro t ht
      apply hχ_one_abs
      rw [abs_le]
      exact ht
    have hχ_zero_ge : ∀ y : ℝ, R ≤ |y| → (χ y : ℝ) = 0 := by
      intro y hy
      by_contra hne
      have hmem : y ∈ Function.support (fun x : ℝ => (χ x : ℝ)) := hne
      rw [ContDiffBump.support_eq] at hmem
      have hlt : |y| < R := by
        have h := hmem
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at h
        simpa using h
      linarith
    have h_abs_ge_of_not_mem : ∀ y : ℝ, y ∉ Set.Icc (-R) R → R ≤ |y| := by
      intro y hy
      by_cases h1 : y < -R
      · rw [abs_of_neg (by linarith)]
        linarith
      · push_neg at h1
        have h2 : R < y := by
          by_contra hle
          push_neg at hle
          exact hy ⟨by linarith, hle⟩
        rw [abs_of_pos (by linarith)]
        linarith
    have hχ_zero : ∀ y : ℝ, y ∉ Set.Icc (-R) R → (χ y : ℝ) = 0 :=
      fun y hy => hχ_zero_ge y (h_abs_ge_of_not_mem y hy)
    have hχ_nonneg : ∀ x : ℝ, 0 ≤ (χ x : ℝ) := fun x => ContDiffBump.nonneg χ
    have hχ_le_one : ∀ x : ℝ, (χ x : ℝ) ≤ 1 := fun x => ContDiffBump.le_one χ
    have hχ_contDiff : ContDiff ℝ 2 (fun t : ℝ => (χ t : ℝ)) := by
      have h := χ.contDiff (n := (2 : ℕ∞))
      simpa using h
    have hχc_contDiff : ContDiff ℝ 2 (fun t : ℝ => (χ t : ℂ)) := by
      have hcomp := Complex.ofRealCLM.contDiff.comp hχ_contDiff
      simpa using hcomp
    have hconj_contDiff : ContDiff ℝ 2 (fun z : ℂ => starRingEnd ℂ z) := by
      have h := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := (2 : WithTop ℕ∞))
        ((Complex.conjCLE : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ)
      simpa using h
    let f : ℝ → ℂ := mvf a N
    let w : ℝ → ℂ := fun t => (χ t : ℂ) * starRingEnd ℂ (f t)
    let g : ℝ → ℂ := fun t => ((t : ℂ) * Complex.I) * w t
    have hf_contDiff : ContDiff ℝ 2 f := contDiff_mvf a N
    have hf_cont : Continuous f := hf_contDiff.continuous
    have hw_contDiff : ContDiff ℝ 2 w := by
      dsimp [w]
      exact hχc_contDiff.mul (hconj_contDiff.comp hf_contDiff)
    have hw_cont : Continuous w := hw_contDiff.continuous
    have hg_contDiff : ContDiff ℝ 2 g := by
      dsimp [g]
      have hlin : ContDiff ℝ 2 (fun t : ℝ => (t : ℂ) * Complex.I) := by
        have h1 : ContDiff ℝ 2 (fun t : ℝ => (t : ℂ)) := Complex.ofRealCLM.contDiff
        have h2 : ContDiff ℝ 2 (fun _ : ℝ => Complex.I) := contDiff_const
        exact h1.mul h2
      exact hlin.mul hw_contDiff
    have hg_cont : Continuous g := hg_contDiff.continuous
    have hw_zero_ge : ∀ y : ℝ, R ≤ |y| → w y = 0 := by
      intro y hy
      dsimp [w]
      rw [hχ_zero_ge y hy]
      simp
    have hw_zero : ∀ y : ℝ, y ∉ Set.Icc (-R) R → w y = 0 :=
      fun y hy => hw_zero_ge y (h_abs_ge_of_not_mem y hy)
    have hg_zero : ∀ y : ℝ, y ∉ Set.Icc (-R) R → g y = 0 := by
      intro y hy
      dsimp [g]
      rw [hw_zero y hy]
      simp
    have hw_int : Integrable w := integrable_of_supp (a := -R) (b := R) hw_cont hw_zero
    have hg_int : Integrable g := integrable_of_supp (a := -R) (b := R) hg_cont hg_zero
    have hFw_int : Integrable (FT w) :=
      integrable_FT_of_contDiff_two_of_supp (a := -R) (b := R) hw_contDiff hw_zero
    have hFg_int : Integrable (FT g) :=
      integrable_FT_of_contDiff_two_of_supp (a := -R) (b := R) hg_contDiff hg_zero
    have hFw_sq_int : Integrable (fun x : ℝ => ‖FT w x‖ ^ 2) :=
      integrable_norm_sq_FT hw_int hFw_int
    have hFg_sq_int : Integrable (fun x : ℝ => ‖FT g x‖ ^ 2) :=
      integrable_norm_sq_FT hg_int hFg_int
    have hw_sq_int : Integrable (fun x : ℝ => ‖w x‖ ^ 2) :=
      integrable_norm_sq_of_supp hw_cont hw_zero
    have hPl_w : ∫ x : ℝ, ‖FT w x‖ ^ 2 = 2 * Real.pi * ∫ x : ℝ, ‖w x‖ ^ 2 :=
      plancherel_norm_sq hw_int hw_cont hFw_int
    have hPl_g : ∫ x : ℝ, ‖FT g x‖ ^ 2 = 2 * Real.pi * ∫ x : ℝ, ‖g x‖ ^ 2 :=
      plancherel_norm_sq hg_int hg_cont hFg_int
    let δ : ℝ := 1 / (N : ℝ)
    have hδpos : 0 < δ := by dsimp [δ]; positivity
    have hδinv : δ⁻¹ = (N : ℝ) := by
      dsimp [δ]
      simp [δ]
    let H : ℝ → ℝ := fun x => (δ⁻¹ + R) * ‖FT w x‖ ^ 2 + R⁻¹ * ‖FT g x‖ ^ 2
    have hH_cont : Continuous H := by
      dsimp [H]
      exact (continuous_const.mul ((continuous_FT hw_int).norm.pow 2)).add
        (continuous_const.mul ((continuous_FT hg_int).norm.pow 2))
    have hH_nonneg : ∀ x : ℝ, 0 ≤ H x := by
      intro x; dsimp [H]; positivity
    have hH_int : Integrable H := by
      dsimp [H]
      exact (hFw_sq_int.const_mul (δ⁻¹ + R)).add (hFg_sq_int.const_mul R⁻¹)
    have hFT_deriv : ∀ x : ℝ, HasDerivAt (FT w) (FT g x) x := by
      intro x
      have h := hasDerivAt_FT_of_supp hw_cont hw_zero x
      simpa [g] using h
    let aa : ℕ → ℝ := fun n => Real.log (n : ℝ) - δ / 2
    let bb : ℕ → ℝ := fun n => Real.log (n : ℝ) + δ / 2
    have hgap_ab : ∀ n, 1 ≤ n → n < N → bb n ≤ aa (n + 1) := by
      intro n hn hnN
      dsimp [aa, bb, δ]
      have hlog := log_succ_sub_log_ge (N := N) hn hnN
      linarith
    have hsum_gall : ∑ n ∈ Finset.Icc 1 N, ‖FT w (Real.log (n : ℝ))‖ ^ 2 ≤
        ∫ x in (aa 1)..(bb N), H x := by
      have hterm : ∀ n ∈ Finset.Icc 1 N,
          ‖FT w (Real.log (n : ℝ))‖ ^ 2 ≤ ∫ x in (aa n)..(bb n), H x := by
        intro n hn
        have hgo := gallagher_sobolev (f := FT w) (f' := FT g) hFT_deriv
          (continuous_FT hg_int) (Real.log (n : ℝ)) δ R hδpos hRpos
        simpa [H, aa, bb] using hgo
      have h1 : ∑ n ∈ Finset.Icc 1 N, ‖FT w (Real.log (n : ℝ))‖ ^ 2 ≤
          ∑ n ∈ Finset.Icc 1 N, ∫ x in (aa n)..(bb n), H x :=
        Finset.sum_le_sum hterm
      have h2 := (sum_intervalIntegral_le_of_ordered H hH_cont hH_nonneg aa bb
        (fun n hn => by dsimp [aa, bb]; linarith [hδpos]) N hN hgap_ab).2
      exact h1.trans h2
    have hsum_le_whole : ∑ n ∈ Finset.Icc 1 N, ‖FT w (Real.log (n : ℝ))‖ ^ 2 ≤
        ∫ x : ℝ, H x := by
      have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hNge1
      have hlog1 : Real.log ((1 : ℕ) : ℝ) = 0 := by simpa using Real.log_one
      have hab1N : aa 1 ≤ bb N := by
        dsimp [aa, bb]
        rw [hlog1]
        linarith [hlogN, hδpos]
      have hint_eq : ∫ x in (aa 1)..(bb N), H x = ∫ x in Set.Ioc (aa 1) (bb N), H x :=
        intervalIntegral.integral_of_le hab1N
      have hle := MeasureTheory.setIntegral_le_integral (μ := volume) (f := H)
        (s := Set.Ioc (aa 1) (bb N)) hH_int (Eventually.of_forall hH_nonneg)
      calc
        ∑ n ∈ Finset.Icc 1 N, ‖FT w (Real.log (n : ℝ))‖ ^ 2
            ≤ ∫ x in (aa 1)..(bb N), H x := hsum_gall
        _ = ∫ x in Set.Ioc (aa 1) (bb N), H x := hint_eq
        _ ≤ ∫ x : ℝ, H x := hle
    have hH_integral : ∫ x : ℝ, H x =
        (δ⁻¹ + R) * (∫ x : ℝ, ‖FT w x‖ ^ 2) +
          R⁻¹ * (∫ x : ℝ, ‖FT g x‖ ^ 2) := by
      dsimp [H]
      have hadd := MeasureTheory.integral_add (μ := volume)
        (f := fun x : ℝ => (δ⁻¹ + R) * ‖FT w x‖ ^ 2)
        (g := fun x : ℝ => R⁻¹ * ‖FT g x‖ ^ 2)
        (hFw_sq_int.const_mul (δ⁻¹ + R)) (hFg_sq_int.const_mul R⁻¹)
      calc
        ∫ x : ℝ, H x = ∫ x : ℝ, ((δ⁻¹ + R) * ‖FT w x‖ ^ 2 + R⁻¹ * ‖FT g x‖ ^ 2) := by rfl
        _ = (∫ x : ℝ, (δ⁻¹ + R) * ‖FT w x‖ ^ 2) +
              ∫ x : ℝ, R⁻¹ * ‖FT g x‖ ^ 2 := hadd
        _ = (δ⁻¹ + R) * (∫ x : ℝ, ‖FT w x‖ ^ 2) +
              R⁻¹ * (∫ x : ℝ, ‖FT g x‖ ^ 2) := by
              rw [MeasureTheory.integral_mul_left, MeasureTheory.integral_mul_left]
    have hg_sq_le : ∫ x : ℝ, ‖g x‖ ^ 2 ≤ R ^ 2 * ∫ x : ℝ, ‖w x‖ ^ 2 := by
      have hgbound : ∀ x : ℝ, ‖g x‖ ^ 2 ≤ R ^ 2 * ‖w x‖ ^ 2 := by
        intro x
        by_cases hx : x ∈ Set.Icc (-R) R
        · have hxabs : |x| ≤ R := by rw [abs_le]; exact hx
          have hnormg : ‖g x‖ = |x| * ‖w x‖ := by
            change ‖((x : ℂ) * Complex.I) * w x‖ = |x| * ‖w x‖
            rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
          rw [hnormg, mul_pow, sq_abs]
          have hx2 : x ^ 2 ≤ R ^ 2 := by
            have := abs_le.mp hxabs
            nlinarith
          exact mul_le_mul_of_nonneg_right hx2 (sq_nonneg _)
        · have hw0 : w x = 0 := hw_zero x hx
          have hg0 : g x = 0 := by dsimp [g]; rw [hw0]; simp
          rw [hg0, hw0]; simp
      have hint := MeasureTheory.integral_mono (μ := volume)
        (f := fun x : ℝ => ‖g x‖ ^ 2) (g := fun x : ℝ => R ^ 2 * ‖w x‖ ^ 2)
        (integrable_norm_sq_of_supp hg_cont hg_zero)
        (hw_sq_int.const_mul (R ^ 2)) hgbound
      rwa [MeasureTheory.integral_mul_left] at hint
    have hS_le : ∑ n ∈ Finset.Icc 1 N, ‖FT w (Real.log (n : ℝ))‖ ^ 2 ≤
        2 * Real.pi * ((N : ℝ) + 2 * R) * ∫ x : ℝ, ‖w x‖ ^ 2 := by
      set W : ℝ := ∫ x : ℝ, ‖w x‖ ^ 2 with hWdef
      have hWnonneg : 0 ≤ W := integral_nonneg (fun _ => sq_nonneg _)
      have hHbound : ∫ x : ℝ, H x ≤ 2 * Real.pi * ((N : ℝ) + 2 * R) * W := by
        rw [hH_integral, hPl_w]
        have hPg_le : ∫ x : ℝ, ‖FT g x‖ ^ 2 ≤ 2 * Real.pi * R ^ 2 * W := by
          rw [hPl_g]
          calc
            2 * Real.pi * ∫ x : ℝ, ‖g x‖ ^ 2
                ≤ 2 * Real.pi * (R ^ 2 * W) := by
                  gcongr
            _ = 2 * Real.pi * R ^ 2 * W := by ring
        have hterm2 : R⁻¹ * (∫ x : ℝ, ‖FT g x‖ ^ 2) ≤ 2 * Real.pi * R * W := by
          have hle := mul_le_mul_of_nonneg_left hPg_le (inv_nonneg.mpr hRpos.le)
          have heq : R⁻¹ * (2 * Real.pi * R ^ 2 * W) = 2 * Real.pi * R * W := by
            field_simp [hRpos.ne']
            ring
          exact hle.trans (le_of_eq heq)
        have hterm1 : (δ⁻¹ + R) * (2 * Real.pi * W) = ((N : ℝ) + R) * (2 * Real.pi * W) := by
          rw [hδinv]
        calc
          (δ⁻¹ + R) * (2 * Real.pi * W) + R⁻¹ * (∫ x : ℝ, ‖FT g x‖ ^ 2)
              = ((N : ℝ) + R) * (2 * Real.pi * W) +
                  R⁻¹ * (∫ x : ℝ, ‖FT g x‖ ^ 2) := by rw [hδinv]
          _ ≤ ((N : ℝ) + R) * (2 * Real.pi * W) + 2 * Real.pi * R * W := by
                linarith
          _ = 2 * Real.pi * ((N : ℝ) + 2 * R) * W := by ring
      exact (hsum_le_whole).trans hHbound
    have hw_sq_le : ∫ x : ℝ, ‖w x‖ ^ 2 ≤ I + A / 2 := by
      have hzero_real : ∀ x : ℝ, x ∉ Set.Icc (-R) R → ‖w x‖ ^ 2 = 0 := by
        intro x hx; rw [hw_zero x hx]; simp
      have hsupp_eq := MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
        (μ := volume) (f := fun x : ℝ => ‖w x‖ ^ 2) (s := Set.Icc (-R) R) hzero_real
      have hIccIoc : ∫ x in Set.Icc (-R) R, ‖w x‖ ^ 2 =
          ∫ x in Set.Ioc (-R) R, ‖w x‖ ^ 2 :=
        MeasureTheory.integral_Icc_eq_integral_Ioc
      have hIocInt : ∫ x in Set.Ioc (-R) R, ‖w x‖ ^ 2 =
          ∫ x in (-R)..R, ‖w x‖ ^ 2 :=
        (intervalIntegral.integral_of_le (by linarith : -R ≤ R)).symm
      have hwhole_eq : ∫ x : ℝ, ‖w x‖ ^ 2 = ∫ x in (-R)..R, ‖w x‖ ^ 2 := by
        rw [← hsupp_eq, hIccIoc, hIocInt]
      rw [hwhole_eq]
      have hpt : ∀ x ∈ Set.Icc (-R) R, ‖w x‖ ^ 2 ≤ ‖f x‖ ^ 2 := by
        intro x hx
        have hnormw : ‖w x‖ = ‖(χ x : ℂ)‖ * ‖f x‖ := by
          change ‖(χ x : ℂ) * starRingEnd ℂ (f x)‖ = ‖(χ x : ℂ)‖ * ‖f x‖
          rw [norm_mul]
          congr 1
          simp
        rw [hnormw, mul_pow]
        have hχabs : ‖(χ x : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hχ_nonneg x)]
          exact hχ_le_one x
        have hχsq : ‖(χ x : ℂ)‖ ^ 2 ≤ 1 := by
          nlinarith [norm_nonneg (χ x : ℂ)]
        simpa using mul_le_mul_of_nonneg_right hχsq (sq_nonneg (‖f x‖))
      have hmono := intervalIntegral.integral_mono_on (by linarith : -R ≤ R)
        ((hw_cont.norm.pow 2).intervalIntegrable (μ := volume) (-R) R)
        ((hf_cont.norm.pow 2).intervalIntegrable (μ := volume) (-R) R) hpt
      have hf2cont : Continuous (fun x : ℝ => ‖f x‖ ^ 2) := hf_cont.norm.pow 2
      have hleft : ∫ x in (-R)..(-T), ‖f x‖ ^ 2 ≤ ε * ((N : ℝ) * A) := by
        have hmono2 := intervalIntegral.integral_mono_on (by linarith : -R ≤ -T)
          (hf2cont.intervalIntegrable (μ := volume) (-R) (-T))
          (continuous_const.intervalIntegrable (μ := volume) (-R) (-T))
          (fun x _ => norm_mvf_sq_le a N x)
        have hlen : -T - (-R) = ε := by dsimp [R]; ring
        have hconst : ∫ x in (-R)..(-T), ((N : ℝ) * A) = ε * ((N : ℝ) * A) := by
          rw [intervalIntegral.integral_const]
          rw [hlen]
          simp [smul_eq_mul]
        rwa [hconst] at hmono2
      have hright : ∫ x in T..R, ‖f x‖ ^ 2 ≤ ε * ((N : ℝ) * A) := by
        have hmono2 := intervalIntegral.integral_mono_on (by linarith : T ≤ R)
          (hf2cont.intervalIntegrable (μ := volume) T R)
          (continuous_const.intervalIntegrable (μ := volume) T R)
          (fun x _ => norm_mvf_sq_le a N x)
        have hlen : R - T = ε := by dsimp [R]; ring
        have hconst : ∫ x in T..R, ((N : ℝ) * A) = ε * ((N : ℝ) * A) := by
          rw [intervalIntegral.integral_const]
          rw [hlen]
          simp [smul_eq_mul]
        rwa [hconst] at hmono2
      have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
        (hf2cont.intervalIntegrable (μ := volume) (-R) (-T)) (hf2cont.intervalIntegrable (μ := volume) (-T) T)
      have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
        (hf2cont.intervalIntegrable (μ := volume) (-R) T) (hf2cont.intervalIntegrable (μ := volume) T R)
      have hwhole_split : ∫ x in (-R)..R, ‖f x‖ ^ 2 =
          (∫ x in (-R)..(-T), ‖f x‖ ^ 2) + (∫ x in (-T)..T, ‖f x‖ ^ 2) +
            ∫ x in T..R, ‖f x‖ ^ 2 := by
        rw [← hsplit2, ← hsplit1]
      have houter : (∫ x in (-R)..(-T), ‖f x‖ ^ 2) + (∫ x in (-T)..T, ‖f x‖ ^ 2) +
            ∫ x in T..R, ‖f x‖ ^ 2 ≤
          ε * ((N : ℝ) * A) + I + ε * ((N : ℝ) * A) := by
        linarith [hleft, hright]
      have hsum_eps : ε * ((N : ℝ) * A) + ε * ((N : ℝ) * A) = A / 2 := by
        calc
          ε * ((N : ℝ) * A) + ε * ((N : ℝ) * A) = (2 * ε * (N : ℝ)) * A := by ring
          _ = (1 / 2) * A := by rw [hεval]
          _ = A / 2 := by ring
      calc
        ∫ x in (-R)..R, ‖w x‖ ^ 2 ≤ ∫ x in (-R)..R, ‖f x‖ ^ 2 := hmono
        _ = (∫ x in (-R)..(-T), ‖f x‖ ^ 2) + (∫ x in (-T)..T, ‖f x‖ ^ 2) +
              ∫ x in T..R, ‖f x‖ ^ 2 := hwhole_split
        _ ≤ ε * ((N : ℝ) * A) + I + ε * ((N : ℝ) * A) := houter
        _ = I + A / 2 := by linarith [hsum_eps]
    have hS_bound : ∑ n ∈ Finset.Icc 1 N, ‖FT w (Real.log (n : ℝ))‖ ^ 2 ≤
        4 * Real.pi * (T + (N : ℝ)) * (I + A / 2) := by
      have hNR : (N : ℝ) + 2 * R ≤ 2 * (T + (N : ℝ)) := by
        dsimp [R]
        have : 2 * ε ≤ 1 / 2 := by nlinarith [hεle]
        linarith
      have hWnonneg : 0 ≤ ∫ x : ℝ, ‖w x‖ ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
      have hcoef_nonneg : 0 ≤ 2 * Real.pi * ((N : ℝ) + 2 * R) := by positivity
      calc
        ∑ n ∈ Finset.Icc 1 N, ‖FT w (Real.log (n : ℝ))‖ ^ 2
            ≤ 2 * Real.pi * ((N : ℝ) + 2 * R) * ∫ x : ℝ, ‖w x‖ ^ 2 := hS_le
        _ ≤ 2 * Real.pi * (2 * (T + (N : ℝ))) * ∫ x : ℝ, ‖w x‖ ^ 2 := by
              gcongr
        _ = 4 * Real.pi * (T + (N : ℝ)) * ∫ x : ℝ, ‖w x‖ ^ 2 := by ring
        _ ≤ 4 * Real.pi * (T + (N : ℝ)) * (I + A / 2) := by
              have hcoef : 0 ≤ 4 * Real.pi * (T + (N : ℝ)) := by
                have : 0 ≤ Real.pi := Real.pi_nonneg
                positivity
              exact mul_le_mul_of_nonneg_left hw_sq_le hcoef
    have hFT_interval : ∀ x : ℝ, FT w x =
        ∫ t in (-R)..R, w t * Complex.exp ((x : ℂ) * (t : ℂ) * Complex.I) := by
      intro x
      have hle : -R ≤ R := by linarith
      rw [intervalIntegral.integral_of_le hle]
      refine (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero ?_).symm
      intro t ht
      have hwt : w t = 0 := by
        apply hw_zero_ge
        by_cases hleft : t ≤ -R
        · rw [abs_of_nonpos (by linarith)]
          linarith
        · push_neg at hleft
          have hright : R < t := by
            by_contra hle'
            push_neg at hle'
            exact ht ⟨by linarith, hle'⟩
          rw [abs_of_pos (by linarith)]
          linarith
      rw [hwt]
      simp
    let J : ℝ := ∫ x in (-R)..R, (χ x : ℝ) * ‖f x‖ ^ 2
    have hJ_nonneg : 0 ≤ J :=
      intervalIntegral.integral_nonneg (by linarith : -R ≤ R)
        (fun x _ => mul_nonneg (hχ_nonneg x) (sq_nonneg _))
    have hI_le_J : I ≤ J := by
      have hχf2cont : Continuous (fun x : ℝ => (χ x : ℝ) * ‖f x‖ ^ 2) :=
        (ContDiff.continuous hχ_contDiff).mul (hf_cont.norm.pow 2)
      have hcongr : ∫ x in (-T)..T, (χ x : ℝ) * ‖f x‖ ^ 2 =
          ∫ x in (-T)..T, ‖f x‖ ^ 2 := by
        refine intervalIntegral.integral_congr ?_
        intro x hx
        have hxI : x ∈ Set.Icc (-T) T := by
          rwa [Set.uIcc_of_le (by linarith : -T ≤ T)] at hx
        dsimp only
        rw [hχ_one x hxI, one_mul]
      have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
        ((ContDiff.continuous hχ_contDiff).mul (hf_cont.norm.pow 2) |>.intervalIntegrable (μ := volume) (-R) (-T))
        ((ContDiff.continuous hχ_contDiff).mul (hf_cont.norm.pow 2) |>.intervalIntegrable (μ := volume) (-T) T)
      have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
        ((ContDiff.continuous hχ_contDiff).mul (hf_cont.norm.pow 2) |>.intervalIntegrable (μ := volume) (-R) T)
        ((ContDiff.continuous hχ_contDiff).mul (hf_cont.norm.pow 2) |>.intervalIntegrable T R)
      have hJsplit : J = (∫ x in (-R)..(-T), (χ x : ℝ) * ‖f x‖ ^ 2) +
          (∫ x in (-T)..T, (χ x : ℝ) * ‖f x‖ ^ 2) +
            ∫ x in T..R, (χ x : ℝ) * ‖f x‖ ^ 2 := by
        change (∫ x in (-R)..R, (χ x : ℝ) * ‖f x‖ ^ 2) = _
        rw [← hsplit2, ← hsplit1]
      have hleft_nn : 0 ≤ ∫ x in (-R)..(-T), (χ x : ℝ) * ‖f x‖ ^ 2 :=
        intervalIntegral.integral_nonneg (by linarith : -R ≤ -T)
          (fun x _ => mul_nonneg (hχ_nonneg x) (sq_nonneg _))
      have hright_nn : 0 ≤ ∫ x in T..R, (χ x : ℝ) * ‖f x‖ ^ 2 :=
        intervalIntegral.integral_nonneg (by linarith : T ≤ R)
          (fun x _ => mul_nonneg (hχ_nonneg x) (sq_nonneg _))
      calc
        I = ∫ x in (-T)..T, ‖f x‖ ^ 2 := rfl
        _ = ∫ x in (-T)..T, (χ x : ℝ) * ‖f x‖ ^ 2 := hcongr.symm
        _ ≤ J := by rw [hJsplit]; linarith
    have hJcomplex : (J : ℂ) =
        ∫ t in (-R)..R, (χ t : ℂ) * starRingEnd ℂ (f t) * f t := by
      dsimp [J]
      rw [← intervalIntegral.integral_ofReal]
      congr 1
      funext t
      rw [Complex.ofReal_mul]
      have hnorm : ((Complex.abs (f t) ^ 2 : ℝ) : ℂ) = starRingEnd ℂ (f t) * f t := by
        rw [show Complex.abs (f t) = ‖f t‖ from (Complex.norm_eq_abs (f t)).symm]
        rw [mul_comm (starRingEnd ℂ (f t)) (f t)]
        exact (complex_mul_star_eq_norm_sq (f t)).symm
      rw [hnorm]
      ring
    have hJsum : (J : ℂ) =
        ∑ n ∈ Finset.Icc 1 N, a n * FT w (Real.log (n : ℝ)) := by
      rw [hJcomplex]
      symm
      calc
        ∑ n ∈ Finset.Icc 1 N, a n * FT w (Real.log (n : ℝ))
            = ∑ n ∈ Finset.Icc 1 N, ∫ t in (-R)..R,
                a n * (w t * Complex.exp (((Real.log (n : ℝ) : ℂ) * (t : ℂ)) * Complex.I)) := by
              refine Finset.sum_congr rfl fun n hn => ?_
              rw [hFT_interval (Real.log (n : ℝ))]
              rw [← intervalIntegral.integral_const_mul]
        _ = ∫ t in (-R)..R, ∑ n ∈ Finset.Icc 1 N,
                a n * (w t * Complex.exp (((Real.log (n : ℝ) : ℂ) * (t : ℂ)) * Complex.I)) := by
              rw [intervalIntegral.integral_finset_sum]
              intro n hn
              have hcont : Continuous (fun t : ℝ =>
                  a n * (w t * Complex.exp (((Real.log (n : ℝ) : ℂ) * (t : ℂ)) * Complex.I))) := by
                fun_prop
              exact hcont.intervalIntegrable (μ := volume) (-R) R
        _ = ∫ t in (-R)..R, (χ t : ℂ) * starRingEnd ℂ (f t) * f t := by
              congr 1
              funext t
              have hsum_eq : ∑ n ∈ Finset.Icc 1 N,
                  a n * (w t * Complex.exp (((Real.log (n : ℝ) : ℂ) * (t : ℂ)) * Complex.I)) =
                  w t * mvf a N t := by
                dsimp [mvf]
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun n hn => ?_
                have hexp : Complex.exp (((Real.log (n : ℝ) : ℂ) * (t : ℂ)) * Complex.I) =
                    mvExp t n := by
                  unfold mvExp
                  congr 1
                  ring
                rw [hexp]
                ring
              rw [hsum_eq]
    have hCS : J ^ 2 ≤ A * ∑ n ∈ Finset.Icc 1 N, ‖FT w (Real.log (n : ℝ))‖ ^ 2 := by
      have hJnorm : ‖(J : ℂ)‖ = J := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hJ_nonneg]
      have hsum_norm : ‖(J : ℂ)‖ ≤
          ∑ n ∈ Finset.Icc 1 N, ‖a n‖ * ‖FT w (Real.log (n : ℝ))‖ := by
        rw [hJsum]
        refine (norm_sum_le _ _).trans ?_
        refine Finset.sum_le_sum fun n hn => ?_
        rw [norm_mul]
      have hsq_le : J ^ 2 ≤
          (∑ n ∈ Finset.Icc 1 N, ‖a n‖ * ‖FT w (Real.log (n : ℝ))‖) ^ 2 := by
        rw [← hJnorm]
        exact pow_le_pow_left₀ (norm_nonneg _) hsum_norm 2
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 N)
        (fun n => ‖a n‖) (fun n => ‖FT w (Real.log (n : ℝ))‖)
      have hprod : (∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2) *
          (∑ n ∈ Finset.Icc 1 N, ‖FT w (Real.log (n : ℝ))‖ ^ 2) =
          A * ∑ n ∈ Finset.Icc 1 N, ‖FT w (Real.log (n : ℝ))‖ ^ 2 := by
        rfl
      exact hsq_le.trans (by simpa [hprod] using hcs)
    have hI_sq : I ^ 2 ≤
        4 * Real.pi * (T + (N : ℝ)) * A * I + 2 * Real.pi * (T + (N : ℝ)) * A ^ 2 := by
      have h1 : I ^ 2 ≤ A * ∑ n ∈ Finset.Icc 1 N, ‖FT w (Real.log (n : ℝ))‖ ^ 2 :=
        (pow_le_pow_left₀ hI_nonneg hI_le_J 2).trans hCS
      have h2 : A * ∑ n ∈ Finset.Icc 1 N, ‖FT w (Real.log (n : ℝ))‖ ^ 2 ≤
          A * (4 * Real.pi * (T + (N : ℝ)) * (I + A / 2)) :=
        mul_le_mul_of_nonneg_left hS_bound hA_nonneg
      have h3 : A * (4 * Real.pi * (T + (N : ℝ)) * (I + A / 2)) =
          4 * Real.pi * (T + (N : ℝ)) * A * I + 2 * Real.pi * (T + (N : ℝ)) * A ^ 2 := by
        ring
      rw [h3] at h2
      exact h1.trans h2
    -- final algebraic deduction
    by_contra hcon
    push_neg at hcon
    have hMpos : 0 < T + (N : ℝ) := by
      have hNpos' : (0 : ℝ) < (N : ℝ) := hNpos
      linarith
    have hMge1 : 1 ≤ T + (N : ℝ) := by
      have hNge : (1 : ℝ) ≤ (N : ℝ) := hNge1
      linarith
    have hIpos : 0 < I := by nlinarith
    have hpi0 : 0 ≤ Real.pi := Real.pi_nonneg
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    -- derive contradiction from hI_sq and hcon
    have hI_sq_gt : 20 * ((T + (N : ℝ)) * A) * I < I ^ 2 := by
      nlinarith [hcon, hIpos]
    have hbound_upper : 4 * Real.pi * (T + (N : ℝ)) * A * I +
        2 * Real.pi * (T + (N : ℝ)) * A ^ 2 <
        17 * ((T + (N : ℝ)) * A) * I := by
      have hApos' : 0 < A := hApos
      -- bound the second term using I > 20*M*A
      have hterm2 : 2 * Real.pi * (T + (N : ℝ)) * A ^ 2 <
          (T + (N : ℝ)) * A * I := by
        have h1 : 2 * Real.pi * A < I := by nlinarith [hcon, hpi4, hpi0, hMge1, hApos']
        have h2 : 0 < (T + (N : ℝ)) * A := mul_pos hMpos hApos'
        nlinarith [mul_lt_mul_of_pos_left h1 h2]
      have hterm1 : 4 * Real.pi * (T + (N : ℝ)) * A * I ≤
          16 * ((T + (N : ℝ)) * A) * I := by
        have hpi_le : 4 * Real.pi ≤ 16 := by linarith
        have hMAI : 0 ≤ (T + (N : ℝ)) * A * I := by positivity
        calc
          4 * Real.pi * (T + (N : ℝ)) * A * I
              = (4 * Real.pi) * ((T + (N : ℝ)) * A * I) := by ring
          _ ≤ 16 * ((T + (N : ℝ)) * A * I) := mul_le_mul_of_nonneg_right hpi_le hMAI
          _ = 16 * ((T + (N : ℝ)) * A) * I := by ring
      nlinarith
    have hmid : 17 * ((T + (N : ℝ)) * A) * I ≤ 20 * ((T + (N : ℝ)) * A) * I := by
      have hMAI : 0 ≤ (T + (N : ℝ)) * A * I := by positivity
      nlinarith
    have hfinal_lt : 4 * Real.pi * (T + (N : ℝ)) * A * I +
        2 * Real.pi * (T + (N : ℝ)) * A ^ 2 < I ^ 2 :=
      lt_of_lt_of_le hbound_upper (le_trans hmid (le_of_lt hI_sq_gt))
    exact lt_irrefl (I ^ 2) (lt_of_le_of_lt hI_sq hfinal_lt)

end ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux
