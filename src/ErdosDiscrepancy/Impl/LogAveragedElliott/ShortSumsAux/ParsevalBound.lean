import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.ParsevalAux.Core
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.ParsevalAux.WeightedTail
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.ParsevalAux.PerronMeanSquare
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.ParsevalAux.PerronError

/-!
# Parseval bound for short averages (MR Lemma 14 / MRT Appendix A)

The mean square of the truncated Perron integral is bounded uniformly in the truncation height `T`;
since the integral tends to the short average outside a countable set, Fatou's lemma gives the
bound for the short average itself.
-/

noncomputable section
open scoped BigOperators Classical Topology ENNReal
open MeasureTheory Filter

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.ParsevalBound

open ParsevalAux

abbrev ParsevalBoundStatement := ParsevalAux.ParsevalBoundStatement

private lemma pb_APoly_continuous (a : ℕ → ℂ) (X : ℝ) (hX : 1 ≤ X) :
    Continuous (APoly a X) := by
  unfold APoly dPoly
  refine continuous_finset_sum _ fun n hn => ?_
  have hn0 : (n : ℂ) ≠ 0 := by
    rw [Finset.mem_Icc] at hn
    have h1 : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by exact_mod_cast hX)
    exact Nat.cast_ne_zero.2 (by omega)
  refine continuous_const.div (Continuous.const_cpow (by fun_prop) (Or.inl hn0)) fun t => ?_
  rw [Ne, Complex.cpow_eq_zero_iff]
  exact fun h => hn0 h.1

private lemma pb_perron_continuousOn (a : ℕ → ℂ) (X h T : ℝ) (hX : 1 ≤ X) (hh : 0 < h) :
    ContinuousOn (fun x => perronIntegral a X h T x) (Set.Ioi 0) := by
  rw [continuousOn_iff_continuous_restrict]
  have hA := pb_APoly_continuous a X hX
  have hne : ∀ t : ℝ, (1 : ℂ) + (t : ℂ) * Complex.I ≠ 0 := by
    intro t h
    have := congrArg Complex.re h
    simp at this
  have hpow : ∀ c : ℝ, 0 ≤ c → Continuous fun p : Set.Ioi (0 : ℝ) × ℝ =>
      (((p.1 : ℝ) + c : ℝ) : ℂ) ^ (1 + (p.2 : ℂ) * Complex.I) := by
    intro c hc
    refine Continuous.cpow (by fun_prop) (by fun_prop) fun p => ?_
    have : (0 : ℝ) < (p.1 : ℝ) := p.1.2
    exact Or.inl (by rw [Complex.ofReal_re]; linarith)
  have h1 : Continuous fun x : Set.Ioi (0 : ℝ) => ∫ t in (-T)..T,
      APoly a X t *
        (((((x : ℝ) + h : ℝ) : ℂ) ^ (1 + (t : ℂ) * Complex.I) -
          ((x : ℝ) : ℂ) ^ (1 + (t : ℂ) * Complex.I)) /
        ((h : ℂ) * (1 + (t : ℂ) * Complex.I))) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
    change Continuous fun p : Set.Ioi (0 : ℝ) × ℝ => APoly a X p.2 *
      (((((p.1 : ℝ) + h : ℝ) : ℂ) ^ (1 + (p.2 : ℂ) * Complex.I) -
        ((p.1 : ℝ) : ℂ) ^ (1 + (p.2 : ℂ) * Complex.I)) /
      ((h : ℂ) * (1 + (p.2 : ℂ) * Complex.I)))
    have h0 := hpow 0 le_rfl
    simp only [add_zero] at h0
    exact (hA.comp continuous_snd).mul (((hpow h hh.le).sub h0).div (by fun_prop)
      fun p => mul_ne_zero (Complex.ofReal_ne_zero.2 hh.ne') (hne _))
  exact continuous_const.mul h1

theorem parseval_short_interval_bound : ParsevalBoundStatement := by
  obtain ⟨Cw, hCw, hw⟩ := weighted_tail_bound
  obtain ⟨Cp, hCp, hp⟩ := perron_mean_square_bound
  obtain ⟨Ce, _, he⟩ := perron_error_bound
  refine ⟨Cp * Cw, mul_pos hCp hCw, ?_⟩
  intro X h a M hX hh hhX ha hM h1 h2
  have hX0 : 0 < X := by linarith
  have hh0 : 0 < h := by linarith
  have h2X : X ≤ 2 * X := by linarith
  have hK0 : 0 ≤ X * (Cp * Cw * M) :=
    mul_nonneg hX0.le (mul_nonneg (mul_pos hCp hCw).le hM)
  obtain ⟨μ, hμ⟩ : ∃ μ : Measure ℝ, μ = volume.restrict (Set.Ioc X (2 * X)) := ⟨_, rfl⟩
  have hcont : ∀ T : ℝ, ContinuousOn (fun x => ‖perronIntegral a X h T x‖ ^ 2)
      (Set.Icc X (2 * X)) := fun T =>
    ((pb_perron_continuousOn a X h T (by linarith) hh0).mono
      (fun x hx => lt_of_lt_of_le hX0 hx.1)).norm.pow 2
  have hint : ∀ T : ℝ, Integrable (fun x => ‖perronIntegral a X h T x‖ ^ 2) μ := fun T => by
    rw [hμ]
    exact (hcont T).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hbound : ∀ T : ℝ, 0 ≤ T →
      ∫⁻ x, ENNReal.ofReal (‖perronIntegral a X h T x‖ ^ 2) ∂μ ≤
        ENNReal.ofReal (X * (Cp * Cw * M)) := by
    intro T hT
    rw [← ofReal_integral_eq_lintegral_ofReal (hint T) (ae_of_all _ fun x => sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 := hp X h T a hX hh hhX hT
    have h4 := hw X h a M hX hh hhX ha hM h1 h2 T hT
    have h5 := h3.trans (mul_le_mul_of_nonneg_left h4 hCp.le)
    rw [intervalIntegral.integral_of_le h2X, ← hμ, one_div, inv_mul_le_iff₀ hX0] at h5
    refine h5.trans (le_of_eq ?_)
    ring
  have hlim : ∀ᵐ x ∂μ, Tendsto
      (fun n : ℕ => ENNReal.ofReal (‖perronIntegral a X h ((n : ℝ) + 1) x‖ ^ 2)) atTop
      (𝓝 (ENNReal.ofReal (‖shortAvg a h x‖ ^ 2))) := by
    have hB : (Set.range (fun n : ℕ => (n : ℝ)) ∪
        Set.range (fun n : ℕ => (n : ℝ) - h)).Countable :=
      (Set.countable_range _).union (Set.countable_range _)
    have h3 : ∀ᵐ x ∂μ, x ∈ Set.Ioc X (2 * X) := by
      rw [hμ]; exact ae_restrict_mem measurableSet_Ioc
    have : NoAtoms μ := by rw [hμ]; infer_instance
    filter_upwards [h3, hB.ae_not_mem μ] with x hx hxB
    have hn1 : ∀ n : ℕ, x ≠ n := fun n hn => hxB (Or.inl ⟨n, hn.symm⟩)
    have hn2 : ∀ n : ℕ, x + h ≠ n := fun n hn =>
      hxB (Or.inr ⟨n, by dsimp only; linarith⟩)
    have h4 := (he X h x a hX hh hhX hx.1.le hx.2 ha hn1 hn2).2
    have h5 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    exact ENNReal.tendsto_ofReal (((h4.comp h5).norm).pow 2)
  have hmeasS : Measurable fun x => ‖shortAvg a h x‖ ^ 2 := by
    have h3 : Measurable fun x => shortAvg a h x := by
      unfold shortAvg shortSum
      exact ((measurable_of_countable (fun p : ℕ × ℕ => ∑ n ∈ Finset.Ioc p.1 p.2, a n)).comp
        (Nat.measurable_floor.prod_mk
          (Nat.measurable_floor.comp (measurable_id.add_const h)))).const_mul _
    exact h3.norm.pow_const 2
  have hfatou : ∫⁻ x, ENNReal.ofReal (‖shortAvg a h x‖ ^ 2) ∂μ ≤
      ENNReal.ofReal (X * (Cp * Cw * M)) := by
    have h3 : ∫⁻ x, ENNReal.ofReal (‖shortAvg a h x‖ ^ 2) ∂μ =
        ∫⁻ x, liminf (fun n : ℕ =>
          ENNReal.ofReal (‖perronIntegral a X h ((n : ℝ) + 1) x‖ ^ 2)) atTop ∂μ :=
      lintegral_congr_ae (hlim.mono fun x hx => hx.liminf_eq.symm)
    rw [h3]
    refine (lintegral_liminf_le' fun n => ?_).trans ?_
    · exact ENNReal.measurable_ofReal.comp_aemeasurable (hint _).aemeasurable
    · refine liminf_le_of_frequently_le' (Frequently.of_forall fun n => ?_)
      exact hbound _ (by positivity)
  have hfinal : ∫ x, ‖shortAvg a h x‖ ^ 2 ∂μ ≤ X * (Cp * Cw * M) := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => sq_nonneg _)
      hmeasS.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hK0 hfatou
  rw [intervalIntegral.integral_of_le h2X, ← hμ, one_div, inv_mul_le_iff₀ hX0]
  exact hfinal

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.ParsevalBound
