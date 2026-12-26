import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MinorArc.Defs

/-!
# Volume of the tube of quadruples in the fourth-moment expansion (MRT §3, p. 13)
-/

noncomputable section
open MeasureTheory Set

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MinorArc

theorem tube_volume : TubeVolumeStatement := by
  refine ⟨216, by norm_num, ?_⟩
  rintro X H hX hH p1 p2 p3 p4 ⟨h1, h12, h23, h34, h4⟩
  have hp1 : (0 : ℝ) < p1 := by exact_mod_cast h1
  have hX0 : 0 ≤ X := by linarith
  have hH0 : 0 ≤ H := by linarith
  set I : ℝ → ℝ → Set ℝ := fun r t => Icc (r * t - 3 * H) (r * t + 3 * H) with hI
  set r2 : ℝ := (p2 : ℝ) / p1 with hr2
  set r3 : ℝ := (p3 : ℝ) / p1 with hr3
  set r4 : ℝ := (p4 : ℝ) / p1 with hr4
  set T : Set (ℝ × ℝ × ℝ × ℝ) :=
    {x | x.1 ∈ Icc 0 X ∧ x.2.1 ∈ I r2 x.1 ∧ x.2.2.1 ∈ I r3 x.1 ∧ x.2.2.2 ∈ I r4 x.1} with hT
  -- the tube is contained in `T`
  have hkey : ∀ (p : ℕ), p1 ≤ p → p ≤ p4 → ∀ (m : ℕ) (x1 xi : ℝ),
      (m : ℝ) * p1 - H ≤ x1 → x1 ≤ (m : ℝ) * p1 →
      (m : ℝ) * p - H ≤ xi → xi ≤ (m : ℝ) * p → xi ∈ I ((p : ℝ) / p1) x1 := by
    intro p hp1p hpp4 m x1 xi a1 a2 b1 b2
    have hr1 : 1 ≤ (p : ℝ) / p1 := by
      rw [le_div_iff₀ hp1, one_mul]
      exact_mod_cast hp1p
    have hr2' : (p : ℝ) / p1 ≤ 2 := by
      rw [div_le_iff₀ hp1]
      exact le_trans (by exact_mod_cast hpp4) h4
    have e : (p : ℝ) / p1 * ((m : ℝ) * p1) = (m : ℝ) * p := by
      field_simp
      ring
    have hr0 : 0 ≤ (p : ℝ) / p1 := by linarith
    have c1 := mul_le_mul_of_nonneg_left a1 hr0
    have c2 := mul_le_mul_of_nonneg_left a2 hr0
    rw [mul_sub, e] at c1
    rw [e] at c2
    have c3 : (p : ℝ) / p1 * H ≤ 2 * H := mul_le_mul_of_nonneg_right hr2' hH0
    show xi ∈ Icc _ _
    exact ⟨by linarith, by linarith⟩
  have hsub : tubeSet X H p1 p2 p3 p4 ⊆ T := by
    rintro x ⟨hx1, _, _, _, m, ha, hb, hc, hd⟩
    refine ⟨⟨hx1.1, hx1.2⟩, ?_, ?_, ?_⟩
    · exact hkey p2 h12 (le_trans h23 h34) m _ _ ha.1 ha.2 hb.1 hb.2
    · exact hkey p3 (le_trans h12 h23) h34 m _ _ ha.1 ha.2 hc.1 hc.2
    · exact hkey p4 (le_trans h12 (le_trans h23 h34)) le_rfl m _ _ ha.1 ha.2 hd.1 hd.2
  have hTm : MeasurableSet T := by
    have hc : ∀ (r : ℝ) (f : ℝ × ℝ × ℝ × ℝ → ℝ), Measurable f →
        MeasurableSet {x : ℝ × ℝ × ℝ × ℝ | f x ∈ I r x.1} := by
      intro r f hf
      have h1 : Measurable fun x : ℝ × ℝ × ℝ × ℝ => r * x.1 - 3 * H :=
        (measurable_fst.const_mul r).sub_const _
      have h2 : Measurable fun x : ℝ × ℝ × ℝ × ℝ => r * x.1 + 3 * H :=
        (measurable_fst.const_mul r).add_const _
      exact (measurableSet_le h1 hf).inter (measurableSet_le hf h2)
    refine (measurable_fst measurableSet_Icc).inter
      ((hc r2 _ ?_).inter ((hc r3 _ ?_).inter (hc r4 _ ?_)))
    · exact measurable_snd.fst
    · exact measurable_snd.snd.fst
    · exact measurable_snd.snd.snd
  have hvol : volume T = ENNReal.ofReal X * ENNReal.ofReal ((6 * H) ^ 3) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hTm]
    have hsec : ∀ t : ℝ, volume (Prod.mk t ⁻¹' T) =
        (Icc 0 X).indicator (fun _ => ENNReal.ofReal ((6 * H) ^ 3)) t := by
      intro t
      by_cases ht : t ∈ Icc 0 X
      · rw [indicator_of_mem ht]
        have e : Prod.mk t ⁻¹' T = I r2 t ×ˢ (I r3 t ×ˢ I r4 t) := by
          ext y
          simp only [hT, mem_preimage, mem_setOf_eq, mem_prod, ht, true_and]
        have hv : ∀ r : ℝ, volume (I r t) = ENNReal.ofReal (6 * H) := by
          intro r
          simp only [hI, Real.volume_Icc]
          congr 1
          ring
        rw [e, Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod,
          Measure.prod_prod, hv, hv, hv]
        have h6 : (0 : ℝ) ≤ 6 * H := by linarith
        rw [← ENNReal.ofReal_mul h6, ← ENNReal.ofReal_mul h6]
        congr 1
        ring
      · rw [indicator_of_not_mem ht]
        have e : Prod.mk t ⁻¹' T = ∅ := by
          ext y
          simp only [hT, mem_preimage, mem_setOf_eq, ht, false_and, mem_empty_iff_false]
        rw [e, measure_empty]
    simp_rw [hsec]
    rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc, sub_zero, mul_comm]
  have hfin : volume T ≠ ⊤ := by
    rw [hvol]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  calc (volume (tubeSet X H p1 p2 p3 p4)).toReal ≤ (volume T).toReal :=
        ENNReal.toReal_mono hfin (measure_mono hsub)
    _ = 216 * X * H ^ 3 := by
        rw [hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal hX0,
          ENNReal.toReal_ofReal (by positivity)]
        ring

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MinorArc
