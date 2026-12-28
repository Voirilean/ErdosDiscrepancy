import Mathlib
import ErdosDiscrepancy.Specs.MajorArcAux
import ErdosDiscrepancy.Specs.MajorArcReductionSpec

/-!
# Partial summation and assembly of the major-arc estimate (`M02D8C3`)

Proves `major_arc_from_residue_bound : ResidueBoundStatement → MajorArcStatement`
following MRT (`arXiv:1503.05121v3`, §4):
1. Deduce `H * W ≤ X`, `H ≤ X`, and `W ^ 2 ≤ H` from `MajorArcScales X H W`.
2. Truncate `x ∈ [X - H, X]` using the trivial bound `‖shortMajorSum‖ ≤ H + 1 ≤ 2H`.
3. On `x ∈ [0, X - H]`, write `α = a / q + θ` with `|θ| ≤ W / (qH)` and apply
   continuous Abel summation (FTC) to obtain
   `‖shortMajorSum X H W g α x‖ ≤ ‖majorPhaseSum X H W g (a/q) H x‖
     + 2π|θ| ∫_0^H ‖majorPhaseSum X H W g (a/q) t x‖ dt`.
4. Integrate over `x ∈ [0, X - H]`, swap the double integral via Fubini/Tonelli,
   apply `ResidueBoundStatement` for `t ∈ [H / W², H]` (including `t = H`), and
   apply the trivial bound `‖majorPhaseSum‖ ≤ t + 1 ≤ 2H / W²` for `t ∈ [0, H / W²]`.
-/

noncomputable section

open scoped BigOperators Classical
open MeasureTheory
open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Specs.LogAveragedElliott
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.Defs
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MajorArc

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MajorArc.MajorArcReduction

section ScaleHelpers

private lemma log_ge_one_of_ten_le {y : ℝ} (hy : 10 ≤ y) : 1 ≤ Real.log y := by
  have he : Real.exp 1 ≤ y := by
    have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    linarith
  have h0 : 0 < Real.exp 1 := Real.exp_pos 1
  simpa [Real.log_exp] using Real.log_le_log h0 he

private lemma scales_H_mul_W_le_X {X H W : ℝ} (hS : MajorArcScales X H W) :
    H * W ≤ X := by
  rcases hS with ⟨hX, hH, hW, hlogH, _, hlogX⟩
  have hXpos : 0 < X := by linarith
  have hHpos : 0 < H := by linarith
  have hWpos : 0 < W := by linarith
  have hlogX_ge : 1 ≤ Real.log X := log_ge_one_of_ten_le hX
  have hlogH_ge : 1 ≤ Real.log H := log_ge_one_of_ten_le hH
  have hlogX_pos : 0 < Real.log X := by linarith
  set u : ℝ := Real.rpow (Real.log X) (1 / 125 : ℝ)
  have hu_ge : 10 ≤ u := le_trans hW hlogX
  have hu_ge1 : 1 ≤ u := by linarith
  have hlogH_le_u : Real.log H ≤ u := by
    have hpow : Real.log H ≤ (Real.log H) ^ (5 : ℕ) :=
      le_self_pow₀ hlogH_ge (by norm_num)
    exact le_trans (le_trans hpow hlogH) hlogX
  have hlogW_le_u : Real.log W ≤ u := by
    have h1 : Real.log W ≤ W - 1 := Real.log_le_sub_one_of_pos hWpos
    linarith
  have hu125 : u ^ (125 : ℕ) = Real.log X := by
    dsimp only [u]
    rw [← Real.rpow_natCast]
    change ((Real.log X) ^ (1 / 125 : ℝ)) ^ (125 : ℝ) = Real.log X
    rw [← Real.rpow_mul hlogX_pos.le]
    norm_num
  have h2u_le_logX : 2 * u ≤ Real.log X := by
    have h1 : 2 * u ≤ u ^ (2 : ℕ) := by nlinarith
    have h2 : u ^ (2 : ℕ) ≤ u ^ (125 : ℕ) :=
      pow_le_pow_right₀ hu_ge1 (by norm_num)
    linarith
  have hlog_mul : Real.log (H * W) ≤ Real.log X := by
    rw [Real.log_mul hHpos.ne' hWpos.ne']
    linarith
  exact (Real.log_le_log_iff (mul_pos hHpos hWpos) hXpos).mp hlog_mul

private lemma scales_H_le_X {X H W : ℝ} (hS : MajorArcScales X H W) :
    H ≤ X := by
  have hHW : H * W ≤ X := scales_H_mul_W_le_X hS
  have hH : 10 ≤ H := hS.2.1
  have hW : 10 ≤ W := hS.2.2.1
  nlinarith

private lemma scales_W_sq_le_H {X H W : ℝ} (hS : MajorArcScales X H W) :
    W ^ (2 : ℕ) ≤ H := by
  rcases hS with ⟨_, hH, hW, _, hWH, _⟩
  have hHpos : 0 < H := by linarith
  have hWpos : 0 ≤ W := by linarith
  have hWge1 : 1 ≤ W := by linarith
  have h1 : W ^ (2 : ℕ) ≤ W ^ (250 : ℕ) :=
    pow_le_pow_right₀ hWge1 (by norm_num)
  have h2 : W ^ (250 : ℕ) ≤ (Real.rpow H (1 / 250 : ℝ)) ^ (250 : ℕ) :=
    pow_le_pow_left₀ hWpos hWH 250
  have h3 : (Real.rpow H (1 / 250 : ℝ)) ^ (250 : ℕ) = H := by
    rw [← Real.rpow_natCast]
    change (H ^ (1 / 250 : ℝ)) ^ (250 : ℝ) = H
    rw [← Real.rpow_mul hHpos.le]
    norm_num
  linarith

private lemma rpow_five_fourths {W : ℝ} (hW : 0 < W) :
    Real.rpow W (5 / 4 : ℝ) = W * Real.rpow W (1 / 4 : ℝ) := by
  change W ^ (5 / 4 : ℝ) = W * W ^ (1 / 4 : ℝ)
  have h : (5 / 4 : ℝ) = 1 + 1 / 4 := by norm_num
  rw [h, Real.rpow_add hW, Real.rpow_one]

end ScaleHelpers

section BasicPhaseSum

private lemma stdExp_norm (α : ℝ) : ‖stdExp α‖ = 1 := by
  unfold stdExp
  simpa using Complex.norm_exp_ofReal_mul_I (2 * Real.pi * α)

private lemma stdExp_add (α β : ℝ) : stdExp (α + β) = stdExp α * stdExp β := by
  unfold stdExp
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma majorPhaseSum_eq_fixed_sum {X H W : ℝ} {g : ℕ → ℂ} {β h x : ℝ}
    {N : ℕ} (hx : 0 ≤ x) (hh : 0 ≤ h) (hN : x + h ≤ (N : ℝ)) :
    majorPhaseSum X H W g β h x =
      ∑ n ∈ Finset.Icc 0 N,
        if (x ≤ (n : ℝ) ∧ (n : ℝ) ≤ x + h) then
          (if majorS X H W n then g n * stdExp ((n : ℝ) * β) else 0)
        else 0 := by
  symm
  rw [← Finset.sum_filter]
  unfold majorPhaseSum
  congr 1
  ext n
  simp only [Finset.mem_Icc, Finset.mem_filter, zero_le, true_and]
  constructor
  · intro ⟨_, hx_le, hn_le⟩
    exact ⟨Nat.ceil_le.mpr hx_le, (Nat.le_floor_iff (by linarith)).mpr hn_le⟩
  · intro ⟨h1, h2⟩
    have hx_le : x ≤ (n : ℝ) := Nat.ceil_le.mp h1
    have hn_le : (n : ℝ) ≤ x + h := (Nat.le_floor_iff (by linarith)).mp h2
    have hn_N : n ≤ N := by exact_mod_cast le_trans hn_le hN
    exact ⟨hn_N, hx_le, hn_le⟩

private lemma norm_majorPhaseSum_le {X H W : ℝ} {g : ℕ → ℂ}
    (hg : ∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ 1) (β : ℝ) {h x : ℝ} (hx : 0 ≤ x) (hh : 0 ≤ h) :
    ‖majorPhaseSum X H W g β h x‖ ≤ h + 1 := by
  unfold majorPhaseSum
  calc
    ‖∑ n ∈ Finset.Icc (Nat.ceil x) ⌊x + h⌋₊,
        if majorS X H W n then g n * stdExp ((n : ℝ) * β) else 0‖
      ≤ ∑ n ∈ Finset.Icc (Nat.ceil x) ⌊x + h⌋₊,
          ‖if majorS X H W n then g n * stdExp ((n : ℝ) * β) else 0‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Icc (Nat.ceil x) ⌊x + h⌋₊, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro n _
        split_ifs with hS
        · rw [norm_mul, stdExp_norm, mul_one]
          exact hg n hS.1
        · simp
    _ = ((Finset.Icc (Nat.ceil x) ⌊x + h⌋₊).card : ℝ) := by simp
    _ ≤ h + 1 := by
        rw [Nat.card_Icc]
        by_cases hle : Nat.ceil x ≤ ⌊x + h⌋₊
        · have hsub : ((⌊x + h⌋₊ + 1 - Nat.ceil x : ℕ) : ℝ) =
              (⌊x + h⌋₊ : ℝ) + 1 - (Nat.ceil x : ℝ) := by
            rw [Nat.cast_sub (by omega)]
            push_cast
            ring
          rw [hsub]
          have h1 : (⌊x + h⌋₊ : ℝ) ≤ x + h := Nat.floor_le (by linarith)
          have h2 : x ≤ (Nat.ceil x : ℝ) := Nat.le_ceil x
          linarith
        · have h0 : ⌊x + h⌋₊ + 1 - Nat.ceil x = 0 := by omega
          rw [h0]
          norm_num
          linarith

private lemma measurable_majorPhaseSum_fixed (X H W : ℝ) (g : ℕ → ℂ) (β : ℝ) (N : ℕ) :
    Measurable (fun p : ℝ × ℝ =>
      ∑ n ∈ Finset.Icc 0 N,
        if (p.1 ≤ (n : ℝ) ∧ (n : ℝ) ≤ p.1 + p.2) then
          (if majorS X H W n then g n * stdExp ((n : ℝ) * β) else 0)
        else 0) := by
  refine Finset.measurable_sum _ (fun n _ => ?_)
  have hmeas_set : MeasurableSet {p : ℝ × ℝ | p.1 ≤ (n : ℝ) ∧ (n : ℝ) ≤ p.1 + p.2} := by
    have h1 : MeasurableSet {p : ℝ × ℝ | p.1 ≤ (n : ℝ)} :=
      measurableSet_le measurable_fst measurable_const
    have h2 : MeasurableSet {p : ℝ × ℝ | (n : ℝ) ≤ p.1 + p.2} :=
      measurableSet_le measurable_const (measurable_fst.add measurable_snd)
    exact h1.inter h2
  exact Measurable.ite hmeas_set measurable_const measurable_const

private lemma intervalIntegrable_norm_majorPhaseSum_x (X H W : ℝ) (g : ℕ → ℂ)
    (hg : ∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ 1) (β h a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hh : 0 ≤ h) :
    IntervalIntegrable (fun x => ‖majorPhaseSum X H W g β h x‖) volume a b := by
  set N : ℕ := ⌈b + h⌉₊
  have hN : b + h ≤ (N : ℝ) := Nat.le_ceil (b + h)
  have hmeas : Measurable (fun x : ℝ =>
      ‖∑ n ∈ Finset.Icc 0 N,
        if (x ≤ (n : ℝ) ∧ (n : ℝ) ≤ x + h) then
          (if majorS X H W n then g n * stdExp ((n : ℝ) * β) else 0)
        else 0‖) :=
    ((measurable_majorPhaseSum_fixed X H W g β N).comp
      (Measurable.prod_mk measurable_id measurable_const)).norm
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  haveI : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; simp [Real.volume_Ioc]⟩
  have hae : AEStronglyMeasurable (fun x => ‖majorPhaseSum X H W g β h x‖)
      (volume.restrict (Set.Ioc a b)) := by
    refine hmeas.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [majorPhaseSum_eq_fixed_sum (by linarith [hx.1]) hh (by linarith [hx.2])]
  refine (integrable_const (h + 1)).mono' hae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact norm_majorPhaseSum_le hg β (by linarith [hx.1]) hh

private lemma integrable_uncurry_norm_majorPhaseSum (X H W : ℝ) (g : ℕ → ℂ)
    (hg : ∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ 1) (β A B : ℝ) (_hA : 0 ≤ A) (_hB : 0 ≤ B) :
    Integrable (Function.uncurry (fun x t : ℝ => ‖majorPhaseSum X H W g β t x‖))
      ((volume.restrict (Set.Ioc 0 A)).prod (volume.restrict (Set.Ioc 0 B))) := by
  rw [Measure.prod_restrict]
  set N : ℕ := ⌈A + B⌉₊
  have hN : A + B ≤ (N : ℝ) := Nat.le_ceil (A + B)
  have hmeas : Measurable (fun p : ℝ × ℝ =>
      ‖∑ n ∈ Finset.Icc 0 N,
        if (p.1 ≤ (n : ℝ) ∧ (n : ℝ) ≤ p.1 + p.2) then
          (if majorS X H W n then g n * stdExp ((n : ℝ) * β) else 0)
        else 0‖) :=
    (measurable_majorPhaseSum_fixed X H W g β N).norm
  have hSmeas : MeasurableSet (Set.Ioc 0 A ×ˢ Set.Ioc 0 B) :=
    measurableSet_Ioc.prod measurableSet_Ioc
  haveI : IsFiniteMeasure ((volume.prod volume).restrict (Set.Ioc 0 A ×ˢ Set.Ioc 0 B)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Measure.prod_prod]
    exact ENNReal.mul_lt_top (by simp [Real.volume_Ioc]) (by simp [Real.volume_Ioc])
  have hae : AEStronglyMeasurable
      (Function.uncurry (fun x t : ℝ => ‖majorPhaseSum X H W g β t x‖))
      ((volume.prod volume).restrict (Set.Ioc 0 A ×ˢ Set.Ioc 0 B)) := by
    refine hmeas.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem hSmeas] with p hp
    simp only [Set.mem_prod, Set.mem_Ioc] at hp
    change ‖_‖ = ‖majorPhaseSum X H W g β p.2 p.1‖
    rw [majorPhaseSum_eq_fixed_sum (by linarith [hp.1.1]) (by linarith [hp.2.1])
      (by linarith [hp.1.2, hp.2.2])]
  refine (integrable_const (B + 1)).mono' hae ?_
  filter_upwards [ae_restrict_mem hSmeas] with p hp
  simp only [Set.mem_prod, Set.mem_Ioc] at hp
  change ‖‖majorPhaseSum X H W g β p.2 p.1‖‖ ≤ B + 1
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  have h1 : ‖majorPhaseSum X H W g β p.2 p.1‖ ≤ p.2 + 1 :=
    norm_majorPhaseSum_le hg β (by linarith [hp.1.1]) (by linarith [hp.2.1])
  linarith [hp.2.2]

private lemma intervalIntegrable_inner_t_majorPhaseSum (X H W : ℝ) (g : ℕ → ℂ)
    (hg : ∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ 1) (β A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    IntervalIntegrable (fun x => ∫ t in (0 : ℝ)..B, ‖majorPhaseSum X H W g β t x‖)
      volume 0 A := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hA]
  have hint := integrable_uncurry_norm_majorPhaseSum X H W g hg β A B hA hB
  have hint_x : Integrable
      (fun x => ∫ t in Set.Ioc 0 B, ‖majorPhaseSum X H W g β t x‖)
      (volume.restrict (Set.Ioc 0 A)) :=
    hint.integral_prod_left
  refine hint_x.congr ?_
  filter_upwards with x
  exact (intervalIntegral.integral_of_le hB).symm

private lemma intervalIntegrable_inner_x_majorPhaseSum (X H W : ℝ) (g : ℕ → ℂ)
    (hg : ∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ 1) (β A a b : ℝ) (hA : 0 ≤ A) (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => ∫ x in (0 : ℝ)..A, ‖majorPhaseSum X H W g β t x‖)
      volume a b := by
  have hint_full : IntegrableOn
      (fun t => ∫ x in Set.Ioc 0 A, ‖majorPhaseSum X H W g β t x‖)
      (Set.Ioc 0 b) volume :=
    (integrable_uncurry_norm_majorPhaseSum X H W g hg β A b hA (by linarith)).integral_prod_right
  have hsub : Set.Ioc a b ⊆ Set.Ioc 0 b := fun t ht => ⟨lt_of_le_of_lt ha ht.1, ht.2⟩
  have hint_ab : IntegrableOn
      (fun t => ∫ x in Set.Ioc 0 A, ‖majorPhaseSum X H W g β t x‖)
      (Set.Ioc a b) volume :=
    hint_full.mono_set hsub
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine hint_ab.congr ?_
  filter_upwards with t
  exact (intervalIntegral.integral_of_le hA).symm

private lemma integral_majorPhaseSum_swap (X H W : ℝ) (g : ℕ → ℂ)
    (hg : ∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ 1) (β A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (∫ x in (0 : ℝ)..A, ∫ t in (0 : ℝ)..B, ‖majorPhaseSum X H W g β t x‖) =
      ∫ t in (0 : ℝ)..B, ∫ x in (0 : ℝ)..A, ‖majorPhaseSum X H W g β t x‖ := by
  rw [intervalIntegral.integral_of_le hA, intervalIntegral.integral_of_le hB]
  simp_rw [intervalIntegral.integral_of_le hB, intervalIntegral.integral_of_le hA]
  exact MeasureTheory.integral_integral_swap
    (integrable_uncurry_norm_majorPhaseSum X H W g hg β A B hA hB)

end BasicPhaseSum

section PartialSummation

private lemma hasDerivAt_stdExp_shift (x θ t : ℝ) :
    HasDerivAt (fun u : ℝ => stdExp ((x + u) * θ))
      (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I * stdExp ((x + t) * θ)) t := by
  unfold stdExp
  have hinner : HasDerivAt (fun u : ℝ => ((2 * Real.pi * ((x + u) * θ) : ℝ) : ℂ) * Complex.I)
      (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I) t := by
    have hreal : HasDerivAt (fun u : ℝ => 2 * Real.pi * ((x + u) * θ)) (2 * Real.pi * θ) t := by
      have h1 : HasDerivAt (fun u : ℝ => x + u) 1 t := (hasDerivAt_id t).const_add x
      have h2 : HasDerivAt (fun u : ℝ => (x + u) * θ) (1 * θ) t := h1.mul_const θ
      have h3 := h2.const_mul (2 * Real.pi)
      simpa [mul_assoc] using h3
    exact (hreal.ofReal_comp).mul_const Complex.I
  simpa [mul_comm, mul_left_comm, mul_assoc] using hinner.cexp

private lemma continuous_stdExp_shift (x θ : ℝ) :
    Continuous (fun u : ℝ => stdExp ((x + u) * θ)) := by
  unfold stdExp
  fun_prop

private lemma stdExp_ftc_indicator {x H θ : ℝ} {n : ℕ}
    (hxn : x ≤ (n : ℝ)) (hnH : (n : ℝ) ≤ x + H) :
    stdExp ((n : ℝ) * θ) =
      stdExp ((x + H) * θ) -
        ∫ t in (0 : ℝ)..H,
          if (n : ℝ) ≤ x + t then
            ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I * stdExp ((x + t) * θ)
          else 0 := by
  set c : ℂ := ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I
  set φ : ℝ → ℂ := fun u => stdExp ((x + u) * θ)
  set φ' : ℝ → ℂ := fun u => c * φ u
  have hφ'_cont : Continuous φ' := continuous_const.mul (continuous_stdExp_shift x θ)
  have h0nx : (0 : ℝ) ≤ (n : ℝ) - x := by linarith
  have hnxH : (n : ℝ) - x ≤ H := by linarith
  have hae_ne : ∀ᵐ t ∂volume, t ≠ (n : ℝ) - x := by
    rw [MeasureTheory.ae_iff]
    simp
  have hae1 : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) ((n : ℝ) - x) →
      (if (n : ℝ) ≤ x + t then φ' t else 0) = (0 : ℂ) := by
    filter_upwards [hae_ne] with t hne ht
    rw [Set.uIoc_of_le h0nx] at ht
    have hlt : t < (n : ℝ) - x := lt_of_le_of_ne ht.2 hne
    have hnot : ¬ ((n : ℝ) ≤ x + t) := by linarith
    simp [hnot]
  have hae2 : ∀ᵐ t ∂volume, t ∈ Set.uIoc ((n : ℝ) - x) H →
      (if (n : ℝ) ≤ x + t then φ' t else 0) = φ' t := by
    filter_upwards with t ht
    rw [Set.uIoc_of_le hnxH] at ht
    have hle : (n : ℝ) ≤ x + t := by linarith [ht.1]
    simp [hle]
  have hint1 : IntervalIntegrable (fun t => if (n : ℝ) ≤ x + t then φ' t else 0)
      volume 0 ((n : ℝ) - x) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h0nx]
    have h0 : IntegrableOn (fun _ : ℝ => (0 : ℂ)) (Set.Ioc 0 ((n : ℝ) - x)) volume :=
      integrableOn_const.mpr (Or.inr (by simp [Real.volume_Ioc]))
    refine h0.congr ?_
    change ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 ((n : ℝ) - x))), _
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hae1] with t ht hmem
    rw [Set.uIoc_of_le h0nx] at ht
    exact (ht hmem).symm
  have hint2 : IntervalIntegrable (fun t => if (n : ℝ) ≤ x + t then φ' t else 0)
      volume ((n : ℝ) - x) H := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hnxH]
    have hφ_int : IntegrableOn φ' (Set.Ioc ((n : ℝ) - x) H) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hnxH).mp (hφ'_cont.intervalIntegrable _ _)
    refine hφ_int.congr ?_
    change ∀ᵐ t ∂(volume.restrict (Set.Ioc ((n : ℝ) - x) H)), _
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hae2] with t ht hmem
    rw [Set.uIoc_of_le hnxH] at ht
    exact (ht hmem).symm
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
  have hval1 : ∫ t in (0 : ℝ)..((n : ℝ) - x), (if (n : ℝ) ≤ x + t then φ' t else 0) = 0 := by
    rw [intervalIntegral.integral_congr_ae hae1, intervalIntegral.integral_zero]
  have hval2 : ∫ t in ((n : ℝ) - x)..H, (if (n : ℝ) ≤ x + t then φ' t else 0) =
      φ H - φ ((n : ℝ) - x) := by
    rw [intervalIntegral.integral_congr_ae hae2]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => hasDerivAt_stdExp_shift x θ u)
      (hφ'_cont.intervalIntegrable _ _)
  have hφnx : φ ((n : ℝ) - x) = stdExp ((n : ℝ) * θ) := by
    show stdExp ((x + ((n : ℝ) - x)) * θ) = stdExp ((n : ℝ) * θ)
    ring_nf
  rw [hsplit, hval1, hval2, zero_add, hφnx]
  ring

private lemma partial_summation_pointwise (X H W : ℝ) (g : ℕ → ℂ)
    (α β x : ℝ) (hx : 0 ≤ x) (hH : 0 ≤ H) :
    ‖shortMajorSum X H W g α x‖ ≤
      ‖majorPhaseSum X H W g β H x‖ +
        2 * Real.pi * |α - β| * ∫ t in (0 : ℝ)..H, ‖majorPhaseSum X H W g β t x‖ := by
  set θ : ℝ := α - β
  set coeff : ℕ → ℂ := fun n => if majorS X H W n then g n * stdExp ((n : ℝ) * β) else 0
  set c : ℂ := ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I
  set φ : ℝ → ℂ := fun u => stdExp ((x + u) * θ)
  set φ' : ℝ → ℂ := fun u => c * φ u
  have hφ'_cont : Continuous φ' := continuous_const.mul (continuous_stdExp_shift x θ)
  have hterm : ∀ n ∈ Finset.Icc (Nat.ceil x) ⌊x + H⌋₊,
      (if majorS X H W n then g n * stdExp ((n : ℝ) * α) else 0) =
        coeff n * φ H -
          ∫ t in (0 : ℝ)..H, (if (n : ℝ) ≤ x + t then coeff n * φ' t else 0) := by
    intro n hn
    simp only [Finset.mem_Icc] at hn
    have hxn : x ≤ (n : ℝ) := Nat.ceil_le.mp hn.1
    have hnH : (n : ℝ) ≤ x + H := (Nat.le_floor_iff (by linarith)).mp hn.2
    have hα : (n : ℝ) * α = (n : ℝ) * β + (n : ℝ) * θ := by ring
    have hmul : (if majorS X H W n then g n * stdExp ((n : ℝ) * α) else 0) =
        coeff n * stdExp ((n : ℝ) * θ) := by
      dsimp only [coeff]
      split_ifs
      · rw [hα, stdExp_add, mul_assoc]
      · simp
    rw [hmul, stdExp_ftc_indicator hxn hnH, mul_sub]
    congr 1
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    ext t
    dsimp only [φ', φ, c]
    split_ifs <;> simp
  have hint_term : ∀ n ∈ Finset.Icc (Nat.ceil x) ⌊x + H⌋₊,
      IntervalIntegrable (fun t => if (n : ℝ) ≤ x + t then coeff n * φ' t else 0) volume 0 H := by
    intro n _
    have hmeas : Measurable (fun t : ℝ => if (n : ℝ) ≤ x + t then coeff n * φ' t else 0) :=
      Measurable.ite (measurableSet_le measurable_const (measurable_const.add measurable_id))
        (measurable_const.mul hφ'_cont.measurable) measurable_const
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hH]
    haveI : IsFiniteMeasure (volume.restrict (Set.Ioc 0 H)) :=
      ⟨by rw [Measure.restrict_apply_univ]; simp [Real.volume_Ioc]⟩
    refine (integrable_const (‖coeff n‖ * (2 * Real.pi * |θ|))).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards with t
    split_ifs
    · rw [norm_mul, norm_mul]
      have hc : ‖c‖ = 2 * Real.pi * |θ| := by
        dsimp only [c]
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos]
      rw [hc, stdExp_norm, mul_one]
    · rw [norm_zero]
      positivity
  have hsum_eq : shortMajorSum X H W g α x =
      majorPhaseSum X H W g β H x * φ H -
        ∫ t in (0 : ℝ)..H, majorPhaseSum X H W g β t x * φ' t := by
    unfold shortMajorSum
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [← intervalIntegral.integral_finset_sum hint_term]
    congr 1
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le hH] at ht
    have hpull : (∑ n ∈ Finset.Icc (Nat.ceil x) ⌊x + H⌋₊,
        if (n : ℝ) ≤ x + t then coeff n * φ' t else 0) =
        (∑ n ∈ Finset.Icc (Nat.ceil x) ⌊x + H⌋₊,
          if (n : ℝ) ≤ x + t then coeff n else 0) * φ' t := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      split_ifs <;> simp
    rw [hpull]
    congr 1
    unfold majorPhaseSum
    rw [← Finset.sum_filter]
    congr 1
    ext n
    simp only [Finset.mem_Icc, Finset.mem_filter]
    constructor
    · intro ⟨⟨h1, h2⟩, hnt⟩
      exact ⟨h1, (Nat.le_floor_iff (by linarith [ht.1])).mpr hnt⟩
    · intro ⟨h1, h2⟩
      have hnt : (n : ℝ) ≤ x + t := (Nat.le_floor_iff (by linarith [ht.1])).mp h2
      have hnH : n ≤ ⌊x + H⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by linarith [ht.2])
      exact ⟨⟨h1, hnH⟩, hnt⟩
  rw [hsum_eq]
  have hφH : ‖φ H‖ = 1 := stdExp_norm _
  have hφ'norm : ∀ t : ℝ, ‖φ' t‖ = 2 * Real.pi * |θ| := by
    intro t
    dsimp only [φ', c]
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos,
      stdExp_norm, mul_one]
  calc
    ‖majorPhaseSum X H W g β H x * φ H -
        ∫ t in (0 : ℝ)..H, majorPhaseSum X H W g β t x * φ' t‖
      ≤ ‖majorPhaseSum X H W g β H x * φ H‖ +
          ‖∫ t in (0 : ℝ)..H, majorPhaseSum X H W g β t x * φ' t‖ := norm_sub_le _ _
    _ ≤ ‖majorPhaseSum X H W g β H x‖ +
          ∫ t in (0 : ℝ)..H, ‖majorPhaseSum X H W g β t x * φ' t‖ := by
        rw [norm_mul, hφH, mul_one]
        exact add_le_add_left (intervalIntegral.norm_integral_le_integral_norm hH) _
    _ = ‖majorPhaseSum X H W g β H x‖ +
          2 * Real.pi * |θ| * ∫ t in (0 : ℝ)..H, ‖majorPhaseSum X H W g β t x‖ := by
        congr 1
        have hrew : (fun t => ‖majorPhaseSum X H W g β t x * φ' t‖) =
            (fun t => (2 * Real.pi * |θ|) * ‖majorPhaseSum X H W g β t x‖) := by
          ext t
          rw [norm_mul, hφ'norm t, mul_comm]
        rw [hrew, intervalIntegral.integral_const_mul]

end PartialSummation

set_option maxHeartbeats 800000 in
/-- Assembly of the MRT §4 major-arc estimate (`MajorArcStatement`) from the
residue-class short-sum bound (`ResidueBoundStatement`) via tail truncation,
continuous Abel summation, and Fubini/Tonelli. -/
theorem major_arc_from_residue_bound :
    ResidueBoundStatement → MajorArcStatement := by
  rintro ⟨C_res, hCres_pos, hRes⟩
  refine ⟨C_res + 4 * Real.pi + 2 * Real.pi * C_res + 2, by positivity, ?_⟩
  intro X H W hScales g hg_mult hg_bd hg_np α a q hApprox
  have hX10 : 10 ≤ X := hScales.1
  have hH10 : 10 ≤ H := hScales.2.1
  have hW10 : 10 ≤ W := hScales.2.2.1
  have hXpos : 0 < X := by linarith
  have hHpos : 0 < H := by linarith
  have hWpos : 0 < W := by linarith
  have hWge1 : 1 ≤ W := by linarith
  have hHW_le_X : H * W ≤ X := scales_H_mul_W_le_X hScales
  have hH_le_X : H ≤ X := scales_H_le_X hScales
  have hW2_le_H : W ^ (2 : ℕ) ≤ H := scales_W_sq_le_H hScales
  have hXH_nonneg : 0 ≤ X - H := by linarith
  rcases hApprox with ⟨hq1, hqW, hcop, hθ_bd⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  set β : ℝ := (a : ℝ) / (q : ℝ)
  set θ : ℝ := α - β
  have hW14_pos : 0 < Real.rpow W (1 / 4 : ℝ) := Real.rpow_pos_of_pos hWpos _
  have hW54_pos : 0 < Real.rpow W (5 / 4 : ℝ) := Real.rpow_pos_of_pos hWpos _
  have hW54 : Real.rpow W (5 / 4 : ℝ) = W * Real.rpow W (1 / 4 : ℝ) :=
    rpow_five_fourths hWpos
  have hW14_le_W : Real.rpow W (1 / 4 : ℝ) ≤ W := by
    calc Real.rpow W (1 / 4 : ℝ) ≤ Real.rpow W 1 :=
          Real.rpow_le_rpow_of_exponent_le hWge1 (by norm_num)
      _ = W := Real.rpow_one W
  have hW14_le_W3 : Real.rpow W (1 / 4 : ℝ) ≤ W ^ (3 : ℕ) := by
    calc Real.rpow W (1 / 4 : ℝ) ≤ Real.rpow W (3 : ℕ) :=
          Real.rpow_le_rpow_of_exponent_le hWge1 (by norm_num)
      _ = W ^ (3 : ℕ) := Real.rpow_natCast W 3
  -- Split ∫_0^X into [0, X - H] and [X - H, X]
  have hint_left : IntervalIntegrable (fun x => ‖shortMajorSum X H W g α x‖) volume 0 (X - H) :=
    intervalIntegrable_norm_majorPhaseSum_x X H W g hg_bd α H 0 (X - H) le_rfl hXH_nonneg hHpos.le
  have hint_right : IntervalIntegrable (fun x => ‖shortMajorSum X H W g α x‖) volume (X - H) X :=
    intervalIntegrable_norm_majorPhaseSum_x X H W g hg_bd α H (X - H) X hXH_nonneg (by linarith) hHpos.le
  have hsplit_X : (∫ x in (0 : ℝ)..X, ‖shortMajorSum X H W g α x‖) =
      (∫ x in (0 : ℝ)..(X - H), ‖shortMajorSum X H W g α x‖) +
      (∫ x in (X - H)..X, ‖shortMajorSum X H W g α x‖) :=
    (intervalIntegral.integral_add_adjacent_intervals hint_left hint_right).symm
  -- 1. Tail bound on [X - H, X]
  have htail : (∫ x in (X - H)..X, ‖shortMajorSum X H W g α x‖) ≤
      2 * (H * X / Real.rpow W (1 / 4 : ℝ)) := by
    have hpt : ∀ x ∈ Set.Icc (X - H) X, ‖shortMajorSum X H W g α x‖ ≤ 2 * H := by
      intro x hx
      have h1 : ‖majorPhaseSum X H W g α H x‖ ≤ H + 1 :=
        norm_majorPhaseSum_le hg_bd α (by linarith [hx.1]) hHpos.le
      change ‖majorPhaseSum X H W g α H x‖ ≤ 2 * H
      linarith
    have h1 : (∫ x in (X - H)..X, ‖shortMajorSum X H W g α x‖) ≤
        ∫ _x in (X - H)..X, (2 * H) :=
      intervalIntegral.integral_mono_on (by linarith) hint_right intervalIntegrable_const hpt
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    have h2 : (X - (X - H)) * (2 * H) = 2 * H * H := by ring
    rw [h2] at h1
    have h3 : 2 * H * H ≤ 2 * (H * X / Real.rpow W (1 / 4 : ℝ)) := by
      rw [mul_div_assoc', le_div_iff₀ hW14_pos]
      have h4 : H * Real.rpow W (1 / 4 : ℝ) ≤ H * W :=
        mul_le_mul_of_nonneg_left hW14_le_W hHpos.le
      have h5 : H * Real.rpow W (1 / 4 : ℝ) ≤ X := le_trans h4 hHW_le_X
      nlinarith
    exact le_trans h1 h3
  -- 2. Main interval [0, X - H] via partial summation
  have hint_main1 : IntervalIntegrable (fun x => ‖majorPhaseSum X H W g β H x‖) volume 0 (X - H) :=
    intervalIntegrable_norm_majorPhaseSum_x X H W g hg_bd β H 0 (X - H) le_rfl hXH_nonneg hHpos.le
  have hint_main2 : IntervalIntegrable
      (fun x => ∫ t in (0 : ℝ)..H, ‖majorPhaseSum X H W g β t x‖) volume 0 (X - H) :=
    intervalIntegrable_inner_t_majorPhaseSum X H W g hg_bd β (X - H) H hXH_nonneg hHpos.le
  have hmain_le : (∫ x in (0 : ℝ)..(X - H), ‖shortMajorSum X H W g α x‖) ≤
      (∫ x in (0 : ℝ)..(X - H), ‖majorPhaseSum X H W g β H x‖) +
      2 * Real.pi * |θ| *
        (∫ x in (0 : ℝ)..(X - H), ∫ t in (0 : ℝ)..H, ‖majorPhaseSum X H W g β t x‖) := by
    have h1 := intervalIntegral.integral_mono_on hXH_nonneg hint_left
      (hint_main1.add (hint_main2.const_mul (2 * Real.pi * |θ|)))
      (fun x hx => partial_summation_pointwise X H W g α β x hx.1 hHpos.le)
    rw [intervalIntegral.integral_add hint_main1 (hint_main2.const_mul _),
      intervalIntegral.integral_const_mul] at h1
    exact h1
  -- 2a. Term at t = H
  have hW2_ge1 : 1 ≤ W ^ (2 : ℕ) := by nlinarith
  have hH_div_W2_le_H : H / W ^ (2 : ℕ) ≤ H := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have htermH : (∫ x in (0 : ℝ)..(X - H), ‖majorPhaseSum X H W g β H x‖) ≤
      C_res * (H * X / Real.rpow W (1 / 4 : ℝ)) := by
    have h1 := hRes X H W hScales hH_le_X g hg_mult hg_bd hg_np a q hq1 hqW hcop H
      hH_div_W2_le_H le_rfl
    have h2 : C_res * (q : ℝ) * H * X / Real.rpow W (5 / 4 : ℝ) ≤
        C_res * (H * X / Real.rpow W (1 / 4 : ℝ)) := by
      rw [hW54]
      have hnum : C_res * (q : ℝ) * H * X ≤ C_res * W * H * X := by
        have hC : 0 ≤ C_res * H * X := by positivity
        nlinarith
      calc C_res * (q : ℝ) * H * X / (W * Real.rpow W (1 / 4 : ℝ))
          ≤ C_res * W * H * X / (W * Real.rpow W (1 / 4 : ℝ)) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ = C_res * (H * X / Real.rpow W (1 / 4 : ℝ)) := by
            field_simp [hWpos.ne', hW14_pos.ne']
            ring
    exact le_trans h1 h2
  -- 2b. Swap the double integral and split t ∈ [0, H] at t₀ = H / W²
  let t₀ : ℝ := H / W ^ (2 : ℕ)
  have ht₀_ge1 : 1 ≤ t₀ := by
    dsimp only [t₀]
    rw [one_le_div (by positivity)]
    exact hW2_le_H
  have ht₀_nonneg : 0 ≤ t₀ := by linarith
  have ht₀_le_H : t₀ ≤ H := hH_div_W2_le_H
  have hswap := integral_majorPhaseSum_swap X H W g hg_bd β (X - H) H hXH_nonneg hHpos.le
  have hint_t1 : IntervalIntegrable
      (fun t => ∫ x in (0 : ℝ)..(X - H), ‖majorPhaseSum X H W g β t x‖) volume 0 t₀ :=
    intervalIntegrable_inner_x_majorPhaseSum X H W g hg_bd β (X - H) 0 t₀ hXH_nonneg le_rfl ht₀_nonneg
  have hint_t2 : IntervalIntegrable
      (fun t => ∫ x in (0 : ℝ)..(X - H), ‖majorPhaseSum X H W g β t x‖) volume t₀ H :=
    intervalIntegrable_inner_x_majorPhaseSum X H W g hg_bd β (X - H) t₀ H hXH_nonneg ht₀_nonneg ht₀_le_H
  have hsplit_t : (∫ t in (0 : ℝ)..H, ∫ x in (0 : ℝ)..(X - H), ‖majorPhaseSum X H W g β t x‖) =
      (∫ t in (0 : ℝ)..t₀, ∫ x in (0 : ℝ)..(X - H), ‖majorPhaseSum X H W g β t x‖) +
      (∫ t in t₀..H, ∫ x in (0 : ℝ)..(X - H), ‖majorPhaseSum X H W g β t x‖) :=
    (intervalIntegral.integral_add_adjacent_intervals hint_t1 hint_t2).symm
  -- Small t ∈ [0, t₀]
  have hsmall_t : (∫ t in (0 : ℝ)..t₀, ∫ x in (0 : ℝ)..(X - H), ‖majorPhaseSum X H W g β t x‖) ≤
      2 * H ^ (2 : ℕ) * X / W ^ (4 : ℕ) := by
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) t₀,
        (∫ x in (0 : ℝ)..(X - H), ‖majorPhaseSum X H W g β t x‖) ≤ 2 * t₀ * X := by
      intro t ht
      have hint_x := intervalIntegrable_norm_majorPhaseSum_x X H W g hg_bd β t 0 (X - H)
        le_rfl hXH_nonneg ht.1
      have h1 : (∫ x in (0 : ℝ)..(X - H), ‖majorPhaseSum X H W g β t x‖) ≤
          ∫ _x in (0 : ℝ)..(X - H), (2 * t₀) :=
        intervalIntegral.integral_mono_on hXH_nonneg hint_x intervalIntegrable_const
          (fun x hx => by
            have hbd : ‖majorPhaseSum X H W g β t x‖ ≤ t + 1 :=
              norm_majorPhaseSum_le hg_bd β hx.1 ht.1
            linarith [ht.2, ht₀_ge1])
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
      have h2 : (X - H) * (2 * t₀) ≤ X * (2 * t₀) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have h1 := intervalIntegral.integral_mono_on ht₀_nonneg hint_t1 intervalIntegrable_const hpt
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
    have h2 : t₀ * (2 * t₀ * X) = 2 * H ^ (2 : ℕ) * X / W ^ (4 : ℕ) := by
      dsimp only [t₀]
      field_simp [hWpos.ne']
      ring
    linarith
  have hsmall_term : 2 * Real.pi * |θ| *
      (∫ t in (0 : ℝ)..t₀, ∫ x in (0 : ℝ)..(X - H), ‖majorPhaseSum X H W g β t x‖) ≤
      4 * Real.pi * (H * X / Real.rpow W (1 / 4 : ℝ)) := by
    have hθ_le : |θ| ≤ W / H := by
      calc |θ| ≤ W / ((q : ℝ) * H) := hθ_bd
        _ ≤ W / (1 * H) := div_le_div_of_nonneg_left hWpos.le (by positivity)
            (mul_le_mul_of_nonneg_right hq_ge1 hHpos.le)
        _ = W / H := by rw [one_mul]
    have hInt_nonneg : 0 ≤ ∫ t in (0 : ℝ)..t₀,
        ∫ x in (0 : ℝ)..(X - H), ‖majorPhaseSum X H W g β t x‖ :=
      intervalIntegral.integral_nonneg ht₀_nonneg (fun t _ =>
        intervalIntegral.integral_nonneg hXH_nonneg (fun x _ => norm_nonneg _))
    have h1 : 2 * Real.pi * |θ| *
        (∫ t in (0 : ℝ)..t₀, ∫ x in (0 : ℝ)..(X - H), ‖majorPhaseSum X H W g β t x‖) ≤
        2 * Real.pi * (W / H) * (2 * H ^ (2 : ℕ) * X / W ^ (4 : ℕ)) :=
      calc 2 * Real.pi * |θ| *
            (∫ t in (0 : ℝ)..t₀, ∫ x in (0 : ℝ)..(X - H), ‖majorPhaseSum X H W g β t x‖)
          ≤ 2 * Real.pi * (W / H) *
            (∫ t in (0 : ℝ)..t₀, ∫ x in (0 : ℝ)..(X - H), ‖majorPhaseSum X H W g β t x‖) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hθ_le (by positivity)) hInt_nonneg
        _ ≤ 2 * Real.pi * (W / H) * (2 * H ^ (2 : ℕ) * X / W ^ (4 : ℕ)) :=
            mul_le_mul_of_nonneg_left hsmall_t (by positivity)
    have h2 : 2 * Real.pi * (W / H) * (2 * H ^ (2 : ℕ) * X / W ^ (4 : ℕ)) =
        4 * Real.pi * (H * X / W ^ (3 : ℕ)) := by
      field_simp [hHpos.ne', hWpos.ne']
      ring
    have h3 : 4 * Real.pi * (H * X / W ^ (3 : ℕ)) ≤
        4 * Real.pi * (H * X / Real.rpow W (1 / 4 : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact div_le_div_of_nonneg_left (by positivity) hW14_pos hW14_le_W3
    exact le_trans h1 (h2.le.trans h3)
  -- Large t ∈ [t₀, H]
  have hlarge_t : (∫ t in t₀..H, ∫ x in (0 : ℝ)..(X - H), ‖majorPhaseSum X H W g β t x‖) ≤
      C_res * (q : ℝ) * H ^ (2 : ℕ) * X / Real.rpow W (5 / 4 : ℝ) := by
    have hpt : ∀ t ∈ Set.Icc t₀ H,
        (∫ x in (0 : ℝ)..(X - H), ‖majorPhaseSum X H W g β t x‖) ≤
          C_res * (q : ℝ) * H * X / Real.rpow W (5 / 4 : ℝ) := by
      intro t ht
      have h1 := hRes X H W hScales hH_le_X g hg_mult hg_bd hg_np a q hq1 hqW hcop t ht.1 ht.2
      have h2 : C_res * (q : ℝ) * t * X / Real.rpow W (5 / 4 : ℝ) ≤
          C_res * (q : ℝ) * H * X / Real.rpow W (5 / 4 : ℝ) := by
        apply div_le_div_of_nonneg_right _ hW54_pos.le
        have hC : 0 ≤ C_res * (q : ℝ) * X := by positivity
        nlinarith [ht.2]
      exact le_trans h1 h2
    have h1 := intervalIntegral.integral_mono_on ht₀_le_H hint_t2 intervalIntegrable_const hpt
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    have h2 : (H - t₀) * (C_res * (q : ℝ) * H * X / Real.rpow W (5 / 4 : ℝ)) ≤
        H * (C_res * (q : ℝ) * H * X / Real.rpow W (5 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h3 : H * (C_res * (q : ℝ) * H * X / Real.rpow W (5 / 4 : ℝ)) =
        C_res * (q : ℝ) * H ^ (2 : ℕ) * X / Real.rpow W (5 / 4 : ℝ) := by
      ring
    exact le_trans h1 (h2.trans h3.le)
  have hlarge_term : 2 * Real.pi * |θ| *
      (∫ t in t₀..H, ∫ x in (0 : ℝ)..(X - H), ‖majorPhaseSum X H W g β t x‖) ≤
      2 * Real.pi * C_res * (H * X / Real.rpow W (1 / 4 : ℝ)) := by
    have hInt_nonneg : 0 ≤ ∫ t in t₀..H,
        ∫ x in (0 : ℝ)..(X - H), ‖majorPhaseSum X H W g β t x‖ :=
      intervalIntegral.integral_nonneg ht₀_le_H (fun t _ =>
        intervalIntegral.integral_nonneg hXH_nonneg (fun x _ => norm_nonneg _))
    have h1 : 2 * Real.pi * |θ| *
        (∫ t in t₀..H, ∫ x in (0 : ℝ)..(X - H), ‖majorPhaseSum X H W g β t x‖) ≤
        2 * Real.pi * (W / ((q : ℝ) * H)) *
          (C_res * (q : ℝ) * H ^ (2 : ℕ) * X / Real.rpow W (5 / 4 : ℝ)) :=
      calc 2 * Real.pi * |θ| *
            (∫ t in t₀..H, ∫ x in (0 : ℝ)..(X - H), ‖majorPhaseSum X H W g β t x‖)
          ≤ 2 * Real.pi * (W / ((q : ℝ) * H)) *
            (∫ t in t₀..H, ∫ x in (0 : ℝ)..(X - H), ‖majorPhaseSum X H W g β t x‖) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hθ_bd (by positivity)) hInt_nonneg
        _ ≤ 2 * Real.pi * (W / ((q : ℝ) * H)) *
            (C_res * (q : ℝ) * H ^ (2 : ℕ) * X / Real.rpow W (5 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlarge_t (by positivity)
    have h2 : 2 * Real.pi * (W / ((q : ℝ) * H)) *
        (C_res * (q : ℝ) * H ^ (2 : ℕ) * X / Real.rpow W (5 / 4 : ℝ)) =
        2 * Real.pi * C_res * (H * X / Real.rpow W (1 / 4 : ℝ)) := by
      rw [hW54]
      field_simp [hq_pos.ne', hHpos.ne', hWpos.ne', hW14_pos.ne']
      ring
    exact le_trans h1 h2.le
  -- Assemble all four bounds
  rw [hsplit_X]
  rw [hswap, hsplit_t, mul_add] at hmain_le
  have hsum_all :
      (∫ x in (0 : ℝ)..(X - H), ‖majorPhaseSum X H W g β H x‖) +
        (2 * Real.pi * |θ| *
            (∫ t in (0 : ℝ)..t₀, ∫ x in (0 : ℝ)..(X - H), ‖majorPhaseSum X H W g β t x‖) +
          2 * Real.pi * |θ| *
            (∫ t in t₀..H, ∫ x in (0 : ℝ)..(X - H), ‖majorPhaseSum X H W g β t x‖)) +
        (∫ x in (X - H)..X, ‖shortMajorSum X H W g α x‖) ≤
      (C_res + 4 * Real.pi + 2 * Real.pi * C_res + 2) *
        (H * X / Real.rpow W (1 / 4 : ℝ)) := by
    have h1 := add_le_add (add_le_add htermH (add_le_add hsmall_term hlarge_term)) htail
    have h2 : C_res * (H * X / Real.rpow W (1 / 4 : ℝ)) +
        (4 * Real.pi * (H * X / Real.rpow W (1 / 4 : ℝ)) +
          2 * Real.pi * C_res * (H * X / Real.rpow W (1 / 4 : ℝ))) +
        2 * (H * X / Real.rpow W (1 / 4 : ℝ)) =
        (C_res + 4 * Real.pi + 2 * Real.pi * C_res + 2) *
          (H * X / Real.rpow W (1 / 4 : ℝ)) := by ring
    exact h1.trans h2.le
  exact (add_le_add_right hmain_le _).trans hsum_all

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MajorArc.MajorArcReduction
