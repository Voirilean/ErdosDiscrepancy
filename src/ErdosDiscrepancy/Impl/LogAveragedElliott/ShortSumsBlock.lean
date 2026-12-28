import Mathlib
import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Specs.LogAveragedElliott
import ErdosDiscrepancy.Specs.ShortSumsAssembly
import ErdosDiscrepancy.Specs.MajorArcAux
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.TypicalDensity
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MinorArc
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MajorArc

/-!
# Single-scale dyadic block estimate (MRT Proposition 2.4, `d = 1`)

Assembles `ErdosDiscrepancy.Specs.ShortSumsAssembly.SingleBlockStatement` from
Matomäki–Radziwiłł–Tao, *An averaged form of Chowla's conjecture* (`arXiv:1503.05121v3`):
* Lemma 2.2 (`TypicalDensity.lean`, card `M02D2`),
* Proposition 2.4 minor arcs §3 (`MinorArc.lean`, card `M02D3`),
* §4 / Appendix A major arcs (`MajorArc.lean`, card `M02D8`).

The parameter `W` is shrunk to `W₀ = (log H)^5` (monotonicity of `MajorArcScales` and
`MajorArcNonPretentious`), so that `log P₁ / log Q₁ = O(log log H / log H)` with
`P₁ = W₀^{200}`, `Q₁ = H / W₀^3`.
-/

set_option maxHeartbeats 4000000

noncomputable section

open scoped BigOperators Classical
open MeasureTheory
open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Specs.LogAveragedElliott
open ErdosDiscrepancy.Specs.ShortSumsAssembly
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.Defs
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.TypicalDensity
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MinorArc
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MajorArc

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsBlock

private lemma stdExp_norm (α : ℝ) : ‖stdExp α‖ = 1 := by
  unfold stdExp
  simpa using Complex.norm_exp_ofReal_mul_I (2 * Real.pi * α)

private lemma stdExp_add (α β : ℝ) : stdExp (α + β) = stdExp α * stdExp β := by
  unfold stdExp
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma majorS_eq_minorS (X H W : ℝ) : majorS X H W = minorS X H W := by
  funext n
  unfold majorS minorS majorP1 minorP1 majorQ1 minorQ1 majorJ minorJ
  rfl

private lemma majorScales_shrink {Y : ℝ} {H W : ℝ}
    (hlogH : 16 ≤ Real.log H) (hsc : MajorArcScales Y H W) :
    MajorArcScales Y H ((Real.log H) ^ (5 : ℕ)) := by
  obtain ⟨hY, hH, hW, hlogW, hWH, hWY⟩ := hsc
  have hx5 : (Real.log H) ^ (5 : ℕ) ≤ W := hlogW
  refine ⟨hY, hH, ?_, le_refl _, ?_, ?_⟩
  · calc (10 : ℝ) ≤ (16 : ℝ) ^ (5 : ℕ) := by norm_num
      _ ≤ (Real.log H) ^ (5 : ℕ) := pow_le_pow_left₀ (by norm_num) hlogH 5
  · exact le_trans hx5 hWH
  · exact le_trans hx5 hWY

private lemma minorScales_of_majorScales {Y H W : ℝ} (hsc : MajorArcScales Y H W) :
    MinorArcScales Y H W := by
  obtain ⟨hY, hH, hW, hlogW, hWH, hWY⟩ := hsc
  exact ⟨hY, hH, hW, hlogW, hWH, hWY⟩

private lemma majorNonPretentious_shrink {Y W W' : ℝ} {g : ℕ → ℂ}
    (hW' : W' ≤ W) (hNP : MajorArcNonPretentious Y W g) :
    MajorArcNonPretentious Y W' g := by
  intro q _ hq χ t ht
  exact le_trans hW' (hNP q (le_trans hq hW') χ t ht)

private lemma minorNonPretentious_of_majorNonPretentious {Y W : ℝ} {g : ℕ → ℂ}
    (hNP : MajorArcNonPretentious Y W g) : MinorArcNonPretentious Y W g := by
  intro q _ hq χ t ht
  exact hNP q hq χ t ht


/-! ### Converting the discrete block sum into an integral of the short step sum -/

/-- The short step sum `∑_{ceil x ≤ m ≤ floor (x+H)} h m`. -/
private def stepSum (h : ℕ → ℂ) (H : ℝ) (x : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc (Nat.ceil x) ⌊x + H⌋₊, h m

private lemma stepSum_eq_shortMajorSum (X H W : ℝ) (g : ℕ → ℂ) (α x : ℝ) :
    stepSum (fun m => if majorS X H W m then g m * stdExp ((m : ℝ) * α) else 0) H x =
      shortMajorSum X H W g α x := rfl

private lemma stepSum_eq_shortMinorSum (X H W : ℝ) (g : ℕ → ℂ) (α x : ℝ) :
    stepSum (fun m => if minorS X H W m then g m * stdExp ((m : ℝ) * α) else 0) H x =
      shortMinorSum X H W g α x := by
  rfl

private lemma ceil_eq_succ_of_mem_Ioo {n : ℕ} {x : ℝ}
    (hx : x ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1)) :
    Nat.ceil x = n + 1 := by
  rw [Nat.ceil_eq_iff (by omega : n + 1 ≠ 0)]
  constructor
  · have h := hx.1
    push_cast
    linarith
  · push_cast
    exact hx.2.le

private lemma floor_add_eq_of_mem_Ioo {n H : ℕ} {x : ℝ}
    (hx : x ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1)) :
    ⌊x + (H : ℝ)⌋₊ = n + H := by
  have hxH : 0 ≤ x + (H : ℝ) := by
    have h1 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have h2 : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
    linarith [hx.1]
  rw [Nat.floor_eq_iff hxH]
  constructor
  · push_cast
    linarith [hx.1]
  · push_cast
    linarith [hx.2]

private lemma stepSum_eq_Icc_of_mem_Ioo {h : ℕ → ℂ} {H n : ℕ} {x : ℝ}
    (hx : x ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1)) :
    stepSum h (H : ℝ) x = ∑ m ∈ Finset.Icc (n + 1) (n + H), h m := by
  unfold stepSum
  rw [ceil_eq_succ_of_mem_Ioo hx, floor_add_eq_of_mem_Ioo (H := H) hx]

private lemma integral_norm_stepSum_Ioo {h : ℕ → ℂ} (H n : ℕ) :
    ∫ x in (n : ℝ)..((n : ℝ) + 1), ‖stepSum h (H : ℝ) x‖
      = ‖∑ m ∈ Finset.Icc (n + 1) (n + H), h m‖ := by
  have hne : ∀ᵐ x : ℝ, x ≠ (n : ℝ) + 1 := by
    have hnull : volume ({((n : ℝ) + 1)} : Set ℝ) = 0 := measure_singleton _
    simpa [ae_iff] using hnull
  have hcongr : ∀ᵐ x : ℝ,
      x ∈ Set.uIoc (n : ℝ) ((n : ℝ) + 1) →
        ‖stepSum h (H : ℝ) x‖ = ‖∑ m ∈ Finset.Icc (n + 1) (n + H), h m‖ := by
    filter_upwards [hne] with x hx hmem
    rw [Set.uIoc_of_le (by norm_num)] at hmem
    rw [stepSum_eq_Icc_of_mem_Ioo (h := h) (H := H)
      ⟨hmem.1, lt_of_le_of_ne hmem.2 hx⟩]
  rw [intervalIntegral.integral_congr_ae hcongr]
  rw [intervalIntegral.integral_const]
  simp

private lemma norm_Icc_sum_le {h : ℕ → ℂ} (hh : ∀ m : ℕ, 1 ≤ m → ‖h m‖ ≤ 1)
    {n H : ℕ} (hn : 1 ≤ n) :
    ‖∑ m ∈ Finset.Icc (n + 1) (n + H), h m‖ ≤ (H : ℝ) := by
  calc
    ‖∑ m ∈ Finset.Icc (n + 1) (n + H), h m‖
      ≤ ∑ m ∈ Finset.Icc (n + 1) (n + H), ‖h m‖ := norm_sum_le _ _
    _ ≤ ∑ _m ∈ Finset.Icc (n + 1) (n + H), (1 : ℝ) := by
        refine Finset.sum_le_sum fun m hm => ?_
        exact hh m (by rw [Finset.mem_Icc] at hm; omega)
    _ = ((Finset.Icc (n + 1) (n + H)).card : ℝ) := by simp
    _ ≤ (H : ℝ) := by
        rw [Nat.card_Icc]
        have hsub : n + H + 1 - (n + 1) = H := by omega
        rw [hsub]

private lemma norm_stepSum_le {h : ℕ → ℂ} (hh : ∀ m : ℕ, 1 ≤ m → ‖h m‖ ≤ 1)
    {H : ℝ} (hH : 0 ≤ H) {x : ℝ} (hx : 0 < x) :
    ‖stepSum h H x‖ ≤ H + 1 := by
  unfold stepSum
  calc
    ‖∑ m ∈ Finset.Icc (Nat.ceil x) ⌊x + H⌋₊, h m‖
      ≤ ∑ m ∈ Finset.Icc (Nat.ceil x) ⌊x + H⌋₊, ‖h m‖ := norm_sum_le _ _
    _ ≤ ∑ _m ∈ Finset.Icc (Nat.ceil x) ⌊x + H⌋₊, (1 : ℝ) := by
        refine Finset.sum_le_sum fun m hm => ?_
        rw [Finset.mem_Icc] at hm
        refine hh m ?_
        have hxceil : 1 ≤ Nat.ceil x := by
          have h2 : (0 : ℝ) < (Nat.ceil x : ℝ) := lt_of_lt_of_le hx (Nat.le_ceil x)
          exact_mod_cast h2
        omega
    _ = ((Finset.Icc (Nat.ceil x) ⌊x + H⌋₊).card : ℝ) := by simp
    _ ≤ H + 1 := by
        rw [Nat.card_Icc]
        by_cases hle : Nat.ceil x ≤ ⌊x + H⌋₊
        · have hsub : ((⌊x + H⌋₊ + 1 - Nat.ceil x : ℕ) : ℝ) =
              (⌊x + H⌋₊ : ℝ) + 1 - (Nat.ceil x : ℝ) := by
            rw [Nat.cast_sub (by omega)]
            push_cast
            ring
          rw [hsub]
          have h1 : (⌊x + H⌋₊ : ℝ) ≤ x + H := Nat.floor_le (by linarith)
          have h2 : x ≤ (Nat.ceil x : ℝ) := Nat.le_ceil x
          linarith
        · have h0 : ⌊x + H⌋₊ + 1 - Nat.ceil x = 0 := by omega
          rw [h0]
          norm_num
          linarith


private lemma measurable_stepSum_fixed (h : ℕ → ℂ) (H : ℝ) (N : ℕ) :
    Measurable (fun x : ℝ =>
      ∑ m ∈ Finset.Icc 1 N,
        if (x ≤ (m : ℝ) ∧ (m : ℝ) ≤ x + H) then h m else 0) := by
  refine Finset.measurable_sum _ (fun m _ => ?_)
  have hmeas : MeasurableSet {x : ℝ | x ≤ (m : ℝ) ∧ (m : ℝ) ≤ x + H} := by
    have h1 : MeasurableSet {x : ℝ | x ≤ (m : ℝ)} :=
      measurableSet_le measurable_id measurable_const
    have h2 : MeasurableSet {x : ℝ | (m : ℝ) ≤ x + H} :=
      measurableSet_le measurable_const (measurable_id.add measurable_const)
    exact h1.inter h2
  exact Measurable.ite hmeas measurable_const measurable_const

private lemma stepSum_eq_fixed_of_pos {h : ℕ → ℂ} {H : ℝ} (hH : 0 ≤ H)
    {N : ℕ} {x : ℝ} (hx0 : 0 < x) (hxN : x + H ≤ (N : ℝ)) :
    stepSum h H x =
      ∑ m ∈ Finset.Icc 1 N,
        if (x ≤ (m : ℝ) ∧ (m : ℝ) ≤ x + H) then h m else 0 := by
  have hxceil : 1 ≤ Nat.ceil x := by
    have h0 : (0 : ℝ) < (Nat.ceil x : ℝ) := lt_of_lt_of_le hx0 (Nat.le_ceil x)
    exact_mod_cast h0
  have hflN : ⌊x + H⌋₊ ≤ N := by
    have h1 : (⌊x + H⌋₊ : ℝ) ≤ x + H := Nat.floor_le (by linarith)
    have h2 : (⌊x + H⌋₊ : ℝ) ≤ (N : ℝ) := by linarith
    exact_mod_cast h2
  have hL : stepSum h H x =
      ∑ m ∈ Finset.Icc (Nat.ceil x) ⌊x + H⌋₊,
        if (Nat.ceil x ≤ m ∧ m ≤ ⌊x + H⌋₊) then h m else 0 := by
    rw [stepSum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [if_pos (Finset.mem_Icc.mp hm)]
  have hsub : Finset.Icc (Nat.ceil x) ⌊x + H⌋₊ ⊆ Finset.Icc 1 N := by
    intro m hm
    rw [Finset.mem_Icc] at hm ⊢
    exact ⟨le_trans hxceil hm.1, le_trans hm.2 hflN⟩
  have hEqIcc : (∑ m ∈ Finset.Icc (Nat.ceil x) ⌊x + H⌋₊,
        (if (Nat.ceil x ≤ m ∧ m ≤ ⌊x + H⌋₊) then h m else (0 : ℂ)))
      = ∑ m ∈ Finset.Icc 1 N,
        (if (Nat.ceil x ≤ m ∧ m ≤ ⌊x + H⌋₊) then h m else (0 : ℂ)) := by
    rw [Finset.sum_subset hsub]
    intro m _ hnot
    exact if_neg (fun hcon => hnot (Finset.mem_Icc.mpr hcon))
  rw [hL, hEqIcc]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mem_Icc] at hm
  have hcond : (Nat.ceil x ≤ m ∧ m ≤ ⌊x + H⌋₊) ↔ (x ≤ (m : ℝ) ∧ (m : ℝ) ≤ x + H) := by
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨Nat.ceil_le.mp h1, le_trans (by exact_mod_cast h2) (Nat.floor_le (by linarith))⟩
    · rintro ⟨h1, h2⟩
      exact ⟨Nat.ceil_le.mpr h1, (Nat.le_floor_iff (by linarith)).mpr h2⟩
  by_cases hh : (Nat.ceil x ≤ m ∧ m ≤ ⌊x + H⌋₊)
  · rw [if_pos hh, if_pos (hcond.mp hh)]
  · rw [if_neg hh, if_neg (fun h => hh (hcond.mpr h))]

private lemma intervalIntegrable_norm_stepSum {h : ℕ → ℂ}
    (hh : ∀ m : ℕ, 1 ≤ m → ‖h m‖ ≤ 1) {H : ℝ} (hH : 0 ≤ H)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun x : ℝ => ‖stepSum h H x‖) volume a b := by
  set N : ℕ := ⌈b + H⌉₊
  have hN : b + H ≤ (N : ℝ) := Nat.le_ceil (b + H)
  have hmeasφ : Measurable (fun x : ℝ =>
      ‖∑ m ∈ Finset.Icc 1 N,
        if (x ≤ (m : ℝ) ∧ (m : ℝ) ≤ x + H) then h m else 0‖) :=
    (measurable_stepSum_fixed h H N).norm
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  haveI : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; simp [Real.volume_Ioc]⟩
  have hae : AEStronglyMeasurable (fun x : ℝ => ‖stepSum h H x‖)
      (volume.restrict (Set.Ioc a b)) := by
    refine hmeasφ.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hxpos : 0 < x := by linarith [hx.1]
    rw [stepSum_eq_fixed_of_pos hH hxpos (by linarith [hx.2])]
  refine (integrable_const (H + 1)).mono' hae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact norm_stepSum_le hh hH (by linarith [hx.1])

private lemma sum_intervalIntegral_Ico (f : ℝ → ℝ)
    (hf : ∀ c d : ℝ, 0 ≤ c → c ≤ d → IntervalIntegrable f volume c d)
    (c : ℕ) : ∀ d : ℕ, c ≤ d →
      ∑ n ∈ Finset.Ico c d, ∫ x in (n : ℝ)..((n : ℝ) + 1), f x
        = ∫ x in (c : ℝ)..(d : ℝ), f x := by
  intro d hcd
  induction d, hcd using Nat.le_induction with
  | base => simp
  | succ d hcd ih =>
      rw [Finset.sum_Ico_succ_top hcd, ih]
      push_cast
      have h1 : IntervalIntegrable f volume (c : ℝ) (d : ℝ) :=
        hf (c : ℝ) (d : ℝ) (Nat.cast_nonneg c) (by exact_mod_cast hcd)
      have h2 : IntervalIntegrable f volume (d : ℝ) ((d : ℝ) + 1) :=
        hf (d : ℝ) ((d : ℝ) + 1) (Nat.cast_nonneg d) (by linarith)
      exact intervalIntegral.integral_add_adjacent_intervals h1 h2

private lemma discrete_le_integral {h : ℕ → ℂ}
    (hh : ∀ m : ℕ, 1 ≤ m → ‖h m‖ ≤ 1)
    {Y : ℝ} (hY : 2 ≤ Y) {H : ℕ} (hH : 1 ≤ H) :
    ∑ n ∈ Finset.Ioc ⌊Y / 2⌋₊ ⌊Y⌋₊,
        (1 / ((H : ℝ) * (n : ℝ))) * ‖∑ m ∈ Finset.Icc (n + 1) (n + H), h m‖
      ≤ (2 / ((H : ℝ) * Y)) * (∫ x in (0 : ℝ)..Y, ‖stepSum h (H : ℝ) x‖) + 2 / Y := by
  set a : ℕ := ⌊Y / 2⌋₊ with ha_def
  set b : ℕ := ⌊Y⌋₊ with hb_def
  have hYpos : 0 < Y := by linarith
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hb_le : (b : ℝ) ≤ Y := Nat.floor_le (by linarith)
  have hY_lt_b1 : Y < (b : ℝ) + 1 := Nat.lt_floor_add_one Y
  have ha_le : (a : ℝ) ≤ Y / 2 := Nat.floor_le (by positivity)
  have ha_gt : Y / 2 < (a : ℝ) + 1 := Nat.lt_floor_add_one (Y / 2)
  have hterm : ∀ n ∈ Finset.Ioc a b,
      (1 / ((H : ℝ) * (n : ℝ))) * ‖∑ m ∈ Finset.Icc (n + 1) (n + H), h m‖
        ≤ (2 / ((H : ℝ) * Y)) * ∫ x in (n : ℝ)..((n : ℝ) + 1), ‖stepSum h (H : ℝ) x‖ := by
    intro n hn
    rw [Finset.mem_Ioc] at hn
    obtain ⟨han, _⟩ := hn
    have hn1 : 1 ≤ n := by omega
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hn_gt : Y / 2 < (n : ℝ) := by
      have h1 : (a : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast han
      linarith
    have hle : 1 / ((H : ℝ) * (n : ℝ)) ≤ 2 / ((H : ℝ) * Y) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h2n : Y ≤ 2 * (n : ℝ) := by linarith
      nlinarith [hHpos, hYpos]
    rw [integral_norm_stepSum_Ioo (h := h) H n]
    exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  have hIoc : Finset.Ioc a b = Finset.Ico (a + 1) (b + 1) := by
    ext k
    simp only [Finset.mem_Ioc, Finset.mem_Ico]
    omega
  have hab : a ≤ b := Nat.floor_mono (by linarith : Y / 2 ≤ Y)
  have htele : ∑ n ∈ Finset.Ioc a b,
        ∫ x in (n : ℝ)..((n : ℝ) + 1), ‖stepSum h (H : ℝ) x‖
      = ∫ x in ((a + 1 : ℕ) : ℝ)..((b + 1 : ℕ) : ℝ), ‖stepSum h (H : ℝ) x‖ := by
    rw [hIoc]
    exact sum_intervalIntegral_Ico (fun x => ‖stepSum h (H : ℝ) x‖)
      (fun c d hc hcd => intervalIntegrable_norm_stepSum hh (by positivity) hc hcd) (a + 1) (b + 1)
      (by omega)
  rw [htele]
  have hc0 : (0 : ℝ) ≤ ((a + 1 : ℕ) : ℝ) := by positivity
  have hcY : ((a + 1 : ℕ) : ℝ) ≤ Y := by
    have h1 : (a : ℝ) + 1 ≤ Y := by linarith
    push_cast
    linarith
  have hYd : Y ≤ ((b + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  have hInt_aY : IntervalIntegrable (fun x : ℝ => ‖stepSum h (H : ℝ) x‖) volume
      ((a + 1 : ℕ) : ℝ) Y :=
    intervalIntegrable_norm_stepSum hh (by positivity) hc0 hcY
  have hInt_Yd : IntervalIntegrable (fun x : ℝ => ‖stepSum h (H : ℝ) x‖) volume
      Y ((b + 1 : ℕ) : ℝ) :=
    intervalIntegrable_norm_stepSum hh (by positivity) (by linarith) hYd
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hInt_aY hInt_Yd
  have hmono : ∫ x in ((a + 1 : ℕ) : ℝ)..Y, ‖stepSum h (H : ℝ) x‖
      ≤ ∫ x in (0 : ℝ)..Y, ‖stepSum h (H : ℝ) x‖ := by
    refine intervalIntegral.integral_mono_interval hc0 hcY le_rfl ?_ ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x _
      exact norm_nonneg _
    · exact intervalIntegrable_norm_stepSum hh (by positivity) (by linarith) (by linarith)
  have hb1 : 1 ≤ b := by
    have h2 : (2 : ℕ) ≤ ⌊Y⌋₊ := Nat.le_floor (by exact_mod_cast hY)
    have h2' : 2 ≤ b := by simpa [hb_def] using h2
    omega
  have hYb_eq : ∫ x in Y..((b + 1 : ℕ) : ℝ), ‖stepSum h (H : ℝ) x‖
      = (((b : ℝ) + 1) - Y) *
          ‖∑ m ∈ Finset.Icc (b + 1) (b + H), h m‖ := by
    have hb1cast : ((b + 1 : ℕ) : ℝ) = (b : ℝ) + 1 := by push_cast; ring
    rw [hb1cast]
    have hne : ∀ᵐ x : ℝ, x ≠ (b : ℝ) + 1 := by
      have hnull : volume ({(b : ℝ) + 1} : Set ℝ) = 0 := measure_singleton _
      simpa [ae_iff] using hnull
    have hcongr : ∀ᵐ x : ℝ,
        x ∈ Set.uIoc Y ((b : ℝ) + 1) →
          ‖stepSum h (H : ℝ) x‖ = ‖∑ m ∈ Finset.Icc (b + 1) (b + H), h m‖ := by
      filter_upwards [hne] with x hx hmem
      rw [Set.uIoc_of_le (by linarith)] at hmem
      have hxb : (b : ℝ) < x := lt_of_le_of_lt hb_le hmem.1
      have hxlt : x < (b : ℝ) + 1 := lt_of_le_of_ne hmem.2 hx
      rw [stepSum_eq_Icc_of_mem_Ioo (h := h) (H := H) ⟨hxb, hxlt⟩]
    rw [intervalIntegral.integral_congr_ae hcongr]
    rw [intervalIntegral.integral_const]
    simp
  have hQle : ‖∑ m ∈ Finset.Icc (b + 1) (b + H), h m‖ ≤ (H : ℝ) :=
    norm_Icc_sum_le hh hb1
  set c : ℝ := ((b : ℝ) + 1) - Y with hcdef
  have hc_nonneg : 0 ≤ c := by rw [hcdef]; linarith
  have hc_le_one : c ≤ 1 := by rw [hcdef]; linarith
  have htail : (∫ x in Y..((b + 1 : ℕ) : ℝ), ‖stepSum h (H : ℝ) x‖) ≤ c * (H : ℝ) := by
    rw [hYb_eq]
    exact mul_le_mul_of_nonneg_left hQle hc_nonneg
  set I : ℝ := ∫ x in (0 : ℝ)..Y, ‖stepSum h (H : ℝ) x‖ with hIdef
  have hleft : (∫ x in ((a + 1 : ℕ) : ℝ)..Y, ‖stepSum h (H : ℝ) x‖) ≤ I := by
    rw [hIdef]
    refine intervalIntegral.integral_mono_interval hc0 hcY le_rfl ?_ ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x _
      exact norm_nonneg _
    · exact intervalIntegrable_norm_stepSum hh (by positivity) (by linarith) (by linarith)
  have hHne : ((H : ℝ)) ≠ 0 := by positivity
  have hYne : Y ≠ 0 := by linarith
  have hstep : (2 / ((H : ℝ) * Y)) *
        (∫ x in ((a + 1 : ℕ) : ℝ)..((b + 1 : ℕ) : ℝ), ‖stepSum h (H : ℝ) x‖)
      = (2 / ((H : ℝ) * Y)) *
          ((∫ x in ((a + 1 : ℕ) : ℝ)..Y, ‖stepSum h (H : ℝ) x‖) +
            (∫ x in Y..((b + 1 : ℕ) : ℝ), ‖stepSum h (H : ℝ) x‖)) := by
    rw [hsplit]
  have hstep2 : (2 / ((H : ℝ) * Y)) *
          ((∫ x in ((a + 1 : ℕ) : ℝ)..Y, ‖stepSum h (H : ℝ) x‖) +
            (∫ x in Y..((b + 1 : ℕ) : ℝ), ‖stepSum h (H : ℝ) x‖))
      ≤ (2 / ((H : ℝ) * Y)) * (I + c * (H : ℝ)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith
  have hstep3 : (2 / ((H : ℝ) * Y)) * (I + c * (H : ℝ))
      = (2 / ((H : ℝ) * Y)) * I + 2 * c / Y := by
    field_simp [hHne, hYne]
    ring
  have hstep4 : (2 / ((H : ℝ) * Y)) * I + 2 * c / Y
      ≤ (2 / ((H : ℝ) * Y)) * I + 2 / Y := by
    have h1 : 2 * c / Y ≤ 2 * 1 / Y := by
      apply div_le_div_of_nonneg_right ?_ hYpos.le
      linarith
    have h2 : 2 * (1 : ℝ) / Y = 2 / Y := by ring
    linarith
  calc
    (2 / ((H : ℝ) * Y)) *
        (∫ x in ((a + 1 : ℕ) : ℝ)..((b + 1 : ℕ) : ℝ), ‖stepSum h (H : ℝ) x‖)
      = (2 / ((H : ℝ) * Y)) *
          ((∫ x in ((a + 1 : ℕ) : ℝ)..Y, ‖stepSum h (H : ℝ) x‖) +
            (∫ x in Y..((b + 1 : ℕ) : ℝ), ‖stepSum h (H : ℝ) x‖)) := hstep
    _ ≤ (2 / ((H : ℝ) * Y)) * (I + c * (H : ℝ)) := hstep2
    _ = (2 / ((H : ℝ) * Y)) * I + 2 * c / Y := hstep3
    _ ≤ (2 / ((H : ℝ) * Y)) * I + 2 / Y := hstep4
    _ = (2 / ((H : ℝ) * Y)) * (∫ x in (0 : ℝ)..Y, ‖stepSum h (H : ℝ) x‖) + 2 / Y := by
        rw [hIdef]



/-! ### The typical-factorization complement and Dirichlet approximation -/

private lemma major_density_ratio_le {Y H W : ℝ}
    (hlogH : 16 ≤ Real.log H) (hsc : MajorArcScales Y H W) :
    Real.log (majorP1 ((Real.log H) ^ (5 : ℕ))) /
        Real.log (majorQ1 H ((Real.log H) ^ (5 : ℕ)))
      ≤ 1013 * (Real.log (Real.log H) / Real.log H) := by
  set x : ℝ := Real.log H with hxdef
  have hx : 16 ≤ x := hlogH
  have hxpos : 0 < x := by linarith
  have hH10 : 10 ≤ H := hsc.2.1
  have hHpos : 0 < H := by linarith
  have hlogx0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hW0pos : 0 < x ^ (5 : ℕ) := pow_pos hxpos 5
  have hW0_le : x ^ (5 : ℕ) ≤ Real.rpow H (1 / 250 : ℝ) := by
    have h1 : (Real.log H) ^ (5 : ℕ) ≤ W := hsc.2.2.2.1
    have h2 : W ≤ Real.rpow H (1 / 250 : ℝ) := hsc.2.2.2.2.1
    rw [← hxdef] at h1
    exact le_trans h1 h2
  have hlogW0_le : 5 * Real.log x ≤ x / 250 := by
    have hlog1 := Real.log_le_log hW0pos hW0_le
    rw [Real.log_pow] at hlog1
    have hlogH250 : Real.log (Real.rpow H (1 / 250 : ℝ)) = x / 250 := by
      rw [show Real.rpow H (1 / 250 : ℝ) = H ^ (1 / 250 : ℝ) from rfl]
      rw [Real.log_rpow hHpos]
      rw [hxdef]
      ring
    rw [hlogH250] at hlog1
    simpa using hlog1
  have h15 : 15 * Real.log x ≤ 3 * x / 250 := by linarith
  have hlogW0 : Real.log (x ^ (5 : ℕ)) = 5 * Real.log x := by
    rw [Real.log_pow]
    push_cast
    ring
  have hlogP1 : Real.log (majorP1 (x ^ 5)) = 1000 * Real.log x := by
    unfold majorP1
    rw [Real.log_pow, hlogW0]
    push_cast
    ring
  have hlogQ1 : Real.log (majorQ1 H (x ^ 5)) = x - 15 * Real.log x := by
    unfold majorQ1
    rw [Real.log_div (by linarith) (by positivity), Real.log_pow, hlogW0]
    rw [hxdef]
    ring
  have hlogQ1_pos : 0 < Real.log (majorQ1 H (x ^ 5)) := by
    rw [hlogQ1]
    linarith
  rw [hlogP1, hlogQ1]
  have hden_pos : 0 < (247 / 250 : ℝ) * x := by positivity
  have hden_le : (247 / 250 : ℝ) * x ≤ x - 15 * Real.log x := by linarith
  have hnum : 1000 * Real.log x / (x - 15 * Real.log x)
      ≤ 1000 * Real.log x / ((247 / 250 : ℝ) * x) := by
    apply div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
  refine hnum.trans ?_
  have hcoef : 1000 * Real.log x / ((247 / 250 : ℝ) * x)
      = (250000 / 247 : ℝ) * (Real.log x / x) := by
    field_simp
    ring
  rw [hcoef]
  have hle : (250000 / 247 : ℝ) ≤ 1013 := by norm_num
  exact mul_le_mul_of_nonneg_right hle (div_nonneg hlogx0 hxpos.le)

private lemma bad_card_le
    {Cd X₁ Y H W : ℝ} (hCdpos : 0 < Cd)
    (hdens : ∀ (X P₁ Q₁ X₀ : ℝ), X₁ ≤ X → 10 < P₁ → P₁ < Q₁ → Q₁ ≤ X →
      Real.sqrt X ≤ X₀ → X₀ ≤ X → Q₁ ≤ Real.exp (Real.sqrt (Real.log X₀)) →
      (((Finset.Icc 1 ⌊X⌋₊).filter
          (fun n => ¬ HasTypicalFactors (mrtP P₁ Q₁) (mrtQ P₁ Q₁) (mrtJ P₁ Q₁ X₀) n)).card : ℝ)
        ≤ Cd * (Real.log P₁ / Real.log Q₁) * X)
    (hX₁Y : X₁ ≤ Y) (hlogH : 16 ≤ Real.log H)
    (hlogY : 64 * (Real.log H) ^ 2 ≤ Real.log Y)
    (hsc : MajorArcScales Y H W) :
    (((Finset.Icc 1 ⌊Y⌋₊).filter (fun n => ¬ majorS Y H ((Real.log H) ^ (5 : ℕ)) n)).card : ℝ)
      ≤ Cd * (1013 * (Real.log (Real.log H) / Real.log H)) * Y := by
  set x : ℝ := Real.log H with hxdef
  set W0 : ℝ := x ^ (5 : ℕ) with hW0def
  have hsc' : MajorArcScales Y H W0 := majorScales_shrink hlogH hsc
  obtain ⟨hY10, hH10, hW10, hlogW, hWH, hWY⟩ := hsc'
  have hY0 : 0 ≤ Y := by linarith
  have hHpos : 0 < H := by linarith
  have hYpos : 0 < Y := by linarith
  have hx : 16 ≤ x := hlogH
  have hxpos : 0 < x := by linarith
  have hW0_ge10 : 10 ≤ W0 := hW10
  -- P₁ = W0^200, Q₁ = H / W0^3
  have hW0_gt10 : 10 < W0 := by
    rw [hW0def]
    calc (10 : ℝ) < (16 : ℝ) ^ (5 : ℕ) := by norm_num
      _ ≤ x ^ (5 : ℕ) := pow_le_pow_left₀ (by norm_num) hx 5
  have hP1_gt : 10 < majorP1 W0 := by
    unfold majorP1
    have h1 : W0 ≤ W0 ^ (200 : ℕ) := by
      have hW01 : 1 ≤ W0 := by linarith
      exact le_self_pow₀ hW01 (by norm_num : (200 : ℕ) ≠ 0)
    exact lt_of_lt_of_le hW0_gt10 h1
  have hW0_gt_one : 1 < W0 := by linarith
  have hW0_250 : W0 ^ (250 : ℕ) ≤ H := by
    have h1 : W0 ^ (250 : ℕ) ≤ (Real.rpow H (1 / 250 : ℝ)) ^ (250 : ℕ) :=
      pow_le_pow_left₀ (by linarith) hWH 250
    have h2 : (Real.rpow H (1 / 250 : ℝ)) ^ (250 : ℕ) = H := by
      have h1 : (Real.rpow H (1 / 250 : ℝ)) = H ^ (1 / 250 : ℝ) := rfl
      rw [h1, ← Real.rpow_natCast (H ^ (1 / 250 : ℝ)) 250, ← Real.rpow_mul hHpos.le]
      norm_num
    linarith
  have hP1_lt_Q1 : majorP1 W0 < majorQ1 H W0 := by
    unfold majorP1 majorQ1
    have h203 : W0 ^ (200 : ℕ) * W0 ^ (3 : ℕ) = W0 ^ (203 : ℕ) := by
      rw [← pow_add]
    have hlt : W0 ^ (203 : ℕ) < W0 ^ (250 : ℕ) :=
      pow_lt_pow_right₀ hW0_gt_one (by norm_num)
    have hltH : W0 ^ (203 : ℕ) < H := lt_of_lt_of_le hlt hW0_250
    rw [lt_div_iff₀ (by positivity)]
    rw [h203]
    exact hltH
  have hQ1_le_Y : majorQ1 H W0 ≤ Y := by
    unfold majorQ1
    have hW3 : 1 ≤ W0 ^ (3 : ℕ) := one_le_pow₀ (by linarith)
    have hleH : H / W0 ^ (3 : ℕ) ≤ H := div_le_self (by linarith) hW3
    have hHY : H ≤ Y := by
      have h1 : x ≤ Real.log Y := by
        have h2 : x ≤ x ^ 2 := by
          have : 1 ≤ x := by linarith
          simpa using pow_le_pow_right₀ this (by norm_num : 1 ≤ 2)
        linarith
      calc H = Real.exp (Real.log H) := (Real.exp_log hHpos).symm
        _ ≤ Real.exp (Real.log Y) := Real.exp_le_exp.mpr h1
        _ = Y := Real.exp_log hYpos
    linarith
  have hsqrt_le : Real.sqrt Y ≤ Real.sqrt Y := le_rfl
  have hsqrtY_le_Y : Real.sqrt Y ≤ Y := by
    calc Real.sqrt Y ≤ Real.sqrt Y ^ 2 := by
          have h1 : 1 ≤ Real.sqrt Y := Real.one_le_sqrt.mpr (by linarith)
          simpa using pow_le_pow_right₀ h1 (by norm_num : 1 ≤ 2)
      _ = Y := Real.sq_sqrt hY0
  have hQexp : majorQ1 H W0 ≤ Real.exp (Real.sqrt (Real.log (Real.sqrt Y))) := by
    have hlogQ1_le : Real.log (majorQ1 H W0) ≤ x := by
      unfold majorQ1
      have h1 : Real.log (H / W0 ^ (3 : ℕ)) ≤ Real.log H := by
        apply Real.log_le_log (by positivity)
        have hW3 : 1 ≤ W0 ^ (3 : ℕ) := one_le_pow₀ (by linarith)
        exact div_le_self (by linarith) hW3
      rw [hxdef]
      exact h1
    have hsqrt : x ≤ Real.sqrt (Real.log (Real.sqrt Y)) := by
      have hlogsqrt : Real.log (Real.sqrt Y) = Real.log Y / 2 := by
        rw [Real.log_sqrt hY0]
      rw [hlogsqrt]
      have hsq : x ^ 2 ≤ Real.log Y / 2 := by nlinarith
      exact Real.le_sqrt_of_sq_le hsq
    calc majorQ1 H W0 = Real.exp (Real.log (majorQ1 H W0)) :=
          (Real.exp_log (by unfold majorQ1; positivity)).symm
      _ ≤ Real.exp (Real.sqrt (Real.log (Real.sqrt Y))) := Real.exp_le_exp.mpr (le_trans hlogQ1_le hsqrt)
  have hd := hdens Y (majorP1 W0) (majorQ1 H W0) (Real.sqrt Y)
    hX₁Y hP1_gt hP1_lt_Q1 hQ1_le_Y hsqrt_le hsqrtY_le_Y hQexp
  -- identify the filters
  have hfilter : (Finset.Icc 1 ⌊Y⌋₊).filter (fun n => ¬ majorS Y H W0 n)
      = (Finset.Icc 1 ⌊Y⌋₊).filter
          (fun n => ¬ HasTypicalFactors (mrtP (majorP1 W0) (majorQ1 H W0))
            (mrtQ (majorP1 W0) (majorQ1 H W0))
            (mrtJ (majorP1 W0) (majorQ1 H W0) (Real.sqrt Y)) n) := by
    apply Finset.filter_congr
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hnY : (n : ℝ) ≤ Y := le_trans (by exact_mod_cast hn.2) (Nat.floor_le hY0)
    constructor
    · intro hnot htf
      apply hnot
      unfold majorS majorJ
      exact ⟨hn.1, hnY, htf⟩
    · intro hnot hS
      apply hnot
      unfold majorS majorJ at hS
      exact hS.2.2
  rw [hfilter]
  refine hd.trans ?_
  have hratio := major_density_ratio_le (Y := Y) (H := H) (W := W) hlogH hsc
  have hLpos : 0 ≤ Real.log (Real.log H) / Real.log H := by
    apply div_nonneg _ (by linarith [hlogH])
    exact Real.log_nonneg (by linarith)
  calc Cd * (Real.log (majorP1 W0) / Real.log (majorQ1 H W0)) * Y
      ≤ Cd * (1013 * (Real.log (Real.log H) / Real.log H)) * Y := by
        refine mul_le_mul_of_nonneg_right ?_ hY0
        refine mul_le_mul_of_nonneg_left ?_ hCdpos.le
        simpa [W0] using hratio
    _ = Cd * (1013 * (Real.log (Real.log H) / Real.log H)) * Y := rfl


private lemma card_filter_window_le {a b H m : ℕ} (hH : 1 ≤ H) :
    (((Finset.Ioc a b).filter (fun n => n + 1 ≤ m ∧ m ≤ n + H)).card : ℝ) ≤ (H : ℝ) := by
  set t : Finset ℕ := (Finset.Ioc a b).filter (fun n => n + 1 ≤ m ∧ m ≤ n + H)
  have ht : ∀ n ∈ t, n + 1 ≤ m ∧ m ≤ n + H := fun n hn => (Finset.mem_filter.mp hn).2
  have hcard : t.card ≤ H := by
    by_cases hm : m ≤ H
    · have hsub : t ⊆ Finset.range m := by
        intro n hn
        have h1 := (ht n hn).1
        rw [Finset.mem_range]
        omega
      calc t.card ≤ (Finset.range m).card := Finset.card_le_card hsub
        _ = m := Finset.card_range m
        _ ≤ H := hm
    · have hsub : t ⊆ Finset.Icc (m - H) (m - 1) := by
        intro n hn
        have h1 := (ht n hn).1
        have h2 := (ht n hn).2
        rw [Finset.mem_Icc]
        omega
      calc t.card ≤ (Finset.Icc (m - H) (m - 1)).card := Finset.card_le_card hsub
        _ = H := by
            rw [Nat.card_Icc]
            omega
  exact_mod_cast hcard

private lemma double_sum_bad_le {s : Finset ℕ} {H N : ℕ} {f : ℕ → ℝ}
    (hf : ∀ m, 0 ≤ f m)
    (hsub : ∀ n ∈ s, ∀ m ∈ Finset.Icc (n + 1) (n + H), m ∈ Finset.Icc 1 N)
    (hcard : ∀ m, (((s.filter (fun n => n + 1 ≤ m ∧ m ≤ n + H)).card : ℝ) ≤ (H : ℝ))) :
    ∑ n ∈ s, ∑ m ∈ Finset.Icc (n + 1) (n + H), f m
      ≤ (H : ℝ) * ∑ m ∈ Finset.Icc 1 N, f m := by
  have hstep : ∀ n ∈ s, ∑ m ∈ Finset.Icc (n + 1) (n + H), f m
      = ∑ m ∈ Finset.Icc 1 N, if (n + 1 ≤ m ∧ m ≤ n + H) then f m else 0 := by
    intro n hn
    rw [← Finset.sum_filter]
    congr 1
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨h1m, h2m⟩ := Finset.mem_Icc.mp (hsub n hn m (Finset.mem_Icc.mpr ⟨h1, h2⟩))
      exact ⟨⟨h1m, h2m⟩, h1, h2⟩
    · rintro ⟨_, h1, h2⟩
      exact ⟨h1, h2⟩
  calc ∑ n ∈ s, ∑ m ∈ Finset.Icc (n + 1) (n + H), f m
      = ∑ n ∈ s, ∑ m ∈ Finset.Icc 1 N,
          if (n + 1 ≤ m ∧ m ≤ n + H) then f m else 0 :=
        Finset.sum_congr rfl hstep
    _ = ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ s,
          if (n + 1 ≤ m ∧ m ≤ n + H) then f m else 0 := Finset.sum_comm
    _ = ∑ m ∈ Finset.Icc 1 N,
          f m * ((s.filter (fun n => n + 1 ≤ m ∧ m ≤ n + H)).card : ℝ) := by
        apply Finset.sum_congr rfl
        intro m _
        rw [← Finset.sum_filter]
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ ∑ m ∈ Finset.Icc 1 N, f m * (H : ℝ) := by
        apply Finset.sum_le_sum
        intro m _
        exact mul_le_mul_of_nonneg_left (hcard m) (hf m)
    _ = (H : ℝ) * ∑ m ∈ Finset.Icc 1 N, f m := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m _
        ring

private lemma floor_add_nat (Y : ℝ) (hY : 0 ≤ Y) : ∀ H : ℕ, ⌊Y + (H : ℝ)⌋₊ = ⌊Y⌋₊ + H := by
  intro H
  induction H with
  | zero => simp
  | succ k ih =>
      have h1 : Y + ((k + 1 : ℕ) : ℝ) = (Y + (k : ℝ)) + 1 := by push_cast; ring
      have hk0 : 0 ≤ Y + (k : ℝ) := by positivity
      rw [h1, Nat.floor_add_one hk0, ih]
      push_cast
      ring

private lemma complement_sum_le
    {Y : ℝ} {H : ℕ} {W : ℝ} {g : ℕ → ℂ} (α : ℝ)
    {Cd L : ℝ} (hCd : 0 ≤ Cd) (hL : 0 ≤ L)
    (hY2 : 2 ≤ Y) (hH1 : 1 ≤ H)
    (hg : ∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ 1)
    (hbad : (((Finset.Icc 1 ⌊Y⌋₊).filter (fun n => ¬ majorS Y (H : ℝ) W n)).card : ℝ)
        ≤ Cd * (1013 * L) * Y) :
    ∑ n ∈ Finset.Ioc ⌊Y / 2⌋₊ ⌊Y⌋₊,
        (1 / ((H : ℝ) * (n : ℝ))) *
          ‖∑ m ∈ Finset.Icc (n + 1) (n + H),
              if ¬ majorS Y (H : ℝ) W m then g m * stdExp ((m : ℝ) * α) else 0‖
      ≤ 2 * Cd * (1013 * L) + 2 * (H : ℝ) / Y := by
  set s : Finset ℕ := Finset.Ioc ⌊Y / 2⌋₊ ⌊Y⌋₊
  have hYpos : 0 < Y := by linarith
  have hY0 : 0 ≤ Y := by linarith
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH1
  have hHne : (H : ℝ) ≠ 0 := ne_of_gt hHpos
  have hYne : Y ≠ 0 := ne_of_gt hYpos
  have hnorm : ∀ n ∈ s,
      ‖∑ m ∈ Finset.Icc (n + 1) (n + H),
          if ¬ majorS Y (H : ℝ) W m then g m * stdExp ((m : ℝ) * α) else 0‖
      ≤ ∑ m ∈ Finset.Icc (n + 1) (n + H),
          if ¬ majorS Y (H : ℝ) W m then (1 : ℝ) else 0 := by
    intro n hn
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
    split_ifs with hns
    · simp
    · rw [norm_mul, stdExp_norm, mul_one]
      have hn1 : 1 ≤ n := by
        have := (Finset.mem_Ioc.mp hn).1
        omega
      have hm1 : 1 ≤ m := by
        have := (Finset.mem_Icc.mp hm).1
        omega
      exact hg m hm1
  have hweight : ∀ n ∈ s, (1 / ((H : ℝ) * (n : ℝ))) ≤ 2 / ((H : ℝ) * Y) := by
    intro n hn
    have hn1 : 1 ≤ n := by
      have := (Finset.mem_Ioc.mp hn).1
      omega
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hn_gt : Y / 2 < (n : ℝ) := by
      have h1 : (⌊Y / 2⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by
        have := (Finset.mem_Ioc.mp hn).1
        exact_mod_cast this
      have h2 := Nat.lt_floor_add_one (Y / 2)
      linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h2n : Y ≤ 2 * (n : ℝ) := by linarith
    nlinarith [hHpos, hYpos]
  have hsum_nonneg : ∀ n ∈ s,
      0 ≤ ∑ m ∈ Finset.Icc (n + 1) (n + H),
        if ¬ majorS Y (H : ℝ) W m then (1 : ℝ) else 0 := fun n _ =>
    Finset.sum_nonneg fun m _ => by split_ifs <;> norm_num
  have h1 : ∑ n ∈ s,
        (1 / ((H : ℝ) * (n : ℝ))) *
          ‖∑ m ∈ Finset.Icc (n + 1) (n + H),
              if ¬ majorS Y (H : ℝ) W m then g m * stdExp ((m : ℝ) * α) else 0‖
      ≤ ∑ n ∈ s, (2 / ((H : ℝ) * Y)) *
          ∑ m ∈ Finset.Icc (n + 1) (n + H),
            if ¬ majorS Y (H : ℝ) W m then (1 : ℝ) else 0 := by
    apply Finset.sum_le_sum
    intro n hn
    exact le_trans (mul_le_mul_of_nonneg_left (hnorm n hn) (by positivity))
      (mul_le_mul_of_nonneg_right (hweight n hn) (hsum_nonneg n hn))
  have hf_nonneg : ∀ m : ℕ, 0 ≤ (if ¬ majorS Y (H : ℝ) W m then (1 : ℝ) else 0) := by
    intro m
    split_ifs <;> norm_num
  have hfloor_add : ⌊Y + (H : ℝ)⌋₊ = ⌊Y⌋₊ + H := floor_add_nat Y hY0 H
  have hsubIcc : ∀ n ∈ s, ∀ m ∈ Finset.Icc (n + 1) (n + H),
      m ∈ Finset.Icc 1 ⌊Y + (H : ℝ)⌋₊ := by
    intro n hn m hm
    rw [Finset.mem_Icc] at hm ⊢
    have hnb : n ≤ ⌊Y⌋₊ := (Finset.mem_Ioc.mp hn).2
    have hn1 : 1 ≤ n := by
      have := (Finset.mem_Ioc.mp hn).1
      omega
    rw [hfloor_add]
    omega
  have hdouble := double_sum_bad_le (s := s) (H := H) (N := ⌊Y + (H : ℝ)⌋₊)
    (f := fun m => if ¬ majorS Y (H : ℝ) W m then (1 : ℝ) else 0)
    hf_nonneg hsubIcc (fun m => card_filter_window_le (a := ⌊Y / 2⌋₊) (b := ⌊Y⌋₊) (m := m) hH1)
  have hbadYH : (((Finset.Icc 1 ⌊Y + (H : ℝ)⌋₊).filter
        (fun m => ¬ majorS Y (H : ℝ) W m)).card : ℝ)
      ≤ Cd * (1013 * L) * Y + (H : ℝ) := by
    set B : Finset ℕ := (Finset.Icc 1 ⌊Y + (H : ℝ)⌋₊).filter
      (fun m => ¬ majorS Y (H : ℝ) W m)
    set B0 : Finset ℕ := (Finset.Icc 1 ⌊Y⌋₊).filter
      (fun m => ¬ majorS Y (H : ℝ) W m)
    have hsub : B ⊆ B0 ∪ Finset.Icc (⌊Y⌋₊ + 1) (⌊Y⌋₊ + H) := by
      intro m hm
      have hm' := Finset.mem_filter.mp hm
      have hmIcc := Finset.mem_Icc.mp hm'.1
      rw [hfloor_add] at hmIcc
      rw [Finset.mem_union]
      by_cases hle : m ≤ ⌊Y⌋₊
      · left
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hmIcc.1, hle⟩, hm'.2⟩
      · right
        exact Finset.mem_Icc.mpr ⟨by omega, hmIcc.2⟩
    have hc1 : B.card ≤ (B0 ∪ Finset.Icc (⌊Y⌋₊ + 1) (⌊Y⌋₊ + H)).card :=
      Finset.card_le_card hsub
    have hc2 : (B0 ∪ Finset.Icc (⌊Y⌋₊ + 1) (⌊Y⌋₊ + H)).card
        ≤ B0.card + (Finset.Icc (⌊Y⌋₊ + 1) (⌊Y⌋₊ + H)).card := Finset.card_union_le _ _
    have hc3 : (Finset.Icc (⌊Y⌋₊ + 1) (⌊Y⌋₊ + H)).card = H := by
      rw [Nat.card_Icc]
      omega
    have hnat : B.card ≤ B0.card + H := by
      have h := le_trans hc1 hc2
      omega
    have hcast : (B.card : ℝ) ≤ (B0.card : ℝ) + (H : ℝ) := by exact_mod_cast hnat
    have hB0bad : (B0.card : ℝ) ≤ Cd * (1013 * L) * Y := hbad
    linarith
  have hcard_eq : ∑ m ∈ Finset.Icc 1 ⌊Y + (H : ℝ)⌋₊,
        (if ¬ majorS Y (H : ℝ) W m then (1 : ℝ) else 0)
      = (((Finset.Icc 1 ⌊Y + (H : ℝ)⌋₊).filter
          (fun m => ¬ majorS Y (H : ℝ) W m)).card : ℝ) := by
    rw [← Finset.sum_filter]
    simp
  calc ∑ n ∈ s,
        (1 / ((H : ℝ) * (n : ℝ))) *
          ‖∑ m ∈ Finset.Icc (n + 1) (n + H),
              if ¬ majorS Y (H : ℝ) W m then g m * stdExp ((m : ℝ) * α) else 0‖
      ≤ ∑ n ∈ s, (2 / ((H : ℝ) * Y)) *
          ∑ m ∈ Finset.Icc (n + 1) (n + H),
            if ¬ majorS Y (H : ℝ) W m then (1 : ℝ) else 0 := h1
    _ = (2 / ((H : ℝ) * Y)) * ∑ n ∈ s, ∑ m ∈ Finset.Icc (n + 1) (n + H),
          if ¬ majorS Y (H : ℝ) W m then (1 : ℝ) else 0 := by
        rw [Finset.mul_sum]
    _ ≤ (2 / ((H : ℝ) * Y)) * ((H : ℝ) * ∑ m ∈ Finset.Icc 1 ⌊Y + (H : ℝ)⌋₊,
          if ¬ majorS Y (H : ℝ) W m then (1 : ℝ) else 0) := by
        apply mul_le_mul_of_nonneg_left hdouble (by positivity)
    _ = (2 / ((H : ℝ) * Y)) * ((H : ℝ) *
          (((Finset.Icc 1 ⌊Y + (H : ℝ)⌋₊).filter
              (fun m => ¬ majorS Y (H : ℝ) W m)).card : ℝ)) := by
        rw [hcard_eq]
    _ ≤ (2 / ((H : ℝ) * Y)) * ((H : ℝ) * (Cd * (1013 * L) * Y + (H : ℝ))) := by
        apply mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left hbadYH (by positivity)
    _ = 2 * Cd * (1013 * L) + 2 * (H : ℝ) / Y := by
        field_simp [hHne, hYne]
        ring

private lemma dirichlet_approx {Y H W0 α : ℝ} (hsc : MajorArcScales Y H W0) :
    ∃ (a : ℤ) (q : ℕ), 1 ≤ q ∧ (q : ℝ) ≤ H / W0 ∧
      Nat.Coprime a.natAbs q ∧ |α - (a : ℝ) / (q : ℝ)| ≤ W0 / ((q : ℝ) * H) := by
  obtain ⟨hY10, hH10, hW10, hlogW, hWH, hWY⟩ := hsc
  have hHpos : 0 < H := by linarith
  have hW0pos : 0 < W0 := by linarith
  have hH1 : 1 ≤ H := by linarith
  have hWH_le : W0 ≤ H := by
    have h1 : Real.rpow H (1 / 250 : ℝ) ≤ H := by
      have h := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ H by linarith)
        (by norm_num : (1 / 250 : ℝ) ≤ 1)
      simpa using h
    linarith
  have hHW1 : 1 ≤ H / W0 := by
    rw [le_div_iff₀ hW0pos]
    linarith
  set n : ℕ := ⌊H / W0⌋₊ with hndef
  have hn1 : 1 ≤ n := by
    rw [hndef]
    exact Nat.le_floor (by simpa using hHW1 : ((1 : ℕ) : ℝ) ≤ H / W0)
  have hnpos : 0 < n := by omega
  obtain ⟨r, hrbound, hrden⟩ := Real.exists_rat_abs_sub_le_and_den_le α hnpos
  refine ⟨r.num, r.den, ?_, ?_, ?_, ?_⟩
  · exact Rat.den_pos r
  · -- q ≤ n ≤ H/W0
    have hqle : (r.den : ℝ) ≤ (n : ℝ) := by exact_mod_cast hrden
    have hnle : (n : ℝ) ≤ H / W0 := Nat.floor_le (by positivity)
    exact le_trans hqle hnle
  · exact Rat.reduced r
  · -- |α - num/den| ≤ W0/(den*H)
    have hqpos : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast Rat.den_pos r
    have hqnpos : (0 : ℝ) < ((n : ℝ) + 1) * (r.den : ℝ) := by positivity
    have hfloor_lt : H / W0 < (n : ℝ) + 1 := by
      have := Nat.lt_floor_add_one (H / W0)
      simpa [hndef] using this
    have hH_lt : H < W0 * ((n : ℝ) + 1) := by
      rw [div_lt_iff₀ hW0pos] at hfloor_lt
      linarith
    have hstep1 : 1 / ((n : ℝ) + 1) ≤ W0 / H := by
      rw [div_le_div_iff₀ (by positivity) hHpos]
      linarith
    have hstep2 : 1 / (((n : ℝ) + 1) * (r.den : ℝ)) ≤ W0 / ((r.den : ℝ) * H) := by
      calc 1 / (((n : ℝ) + 1) * (r.den : ℝ))
          = (1 / ((n : ℝ) + 1)) * (1 / (r.den : ℝ)) := by field_simp
        _ ≤ (W0 / H) * (1 / (r.den : ℝ)) :=
            mul_le_mul_of_nonneg_right hstep1 (by positivity)
        _ = W0 / ((r.den : ℝ) * H) := by
            rw [div_mul_div_comm, mul_one, mul_comm H (r.den : ℝ)]
    have hcast : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := by
      have h := congrArg (fun z : ℚ => (z : ℝ)) (Rat.num_div_den r)
      push_cast at h
      exact h.symm
    rw [hcast] at hrbound
    exact le_trans hrbound hstep2


private lemma conj_div_norm_mul (z : ℂ) (hz : ‖z‖ ≠ 0) :
    starRingEnd ℂ z / ((‖z‖ : ℝ) : ℂ) * z = ((‖z‖ : ℝ) : ℂ) := by
  have hzC : ((‖z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hz
  rw [div_mul_eq_mul_div, mul_comm (starRingEnd ℂ z) z, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  have hcast : ((‖z‖ ^ 2 : ℝ) : ℂ) = ((‖z‖ : ℝ) : ℂ) ^ 2 := by push_cast; ring
  rw [hcast, sq]
  exact mul_div_cancel_right₀ _ hzC

private lemma target_term_norm_eq (g : ℕ → ℂ) (α : ℝ) (n H : ℕ) :
    ‖∑ j ∈ Finset.Icc 1 H, g (n + j) * stdExp ((j : ℝ) * α)‖
      = ‖∑ m ∈ Finset.Icc (n + 1) (n + H), g m * stdExp ((m : ℝ) * α)‖ := by
  have hsplit : ∑ j ∈ Finset.Icc 1 H, g (n + j) * stdExp ((j : ℝ) * α)
      = stdExp (-(n : ℝ) * α) *
          ∑ m ∈ Finset.Icc (n + 1) (n + H), g m * stdExp ((m : ℝ) * α) := by
    have h1 : ∀ j ∈ Finset.Icc 1 H,
        g (n + j) * stdExp ((j : ℝ) * α)
          = stdExp (-(n : ℝ) * α) * (g (n + j) * stdExp (((n + j : ℕ) : ℝ) * α)) := by
      intro j _
      have harg : -(n : ℝ) * α + ((n + j : ℕ) : ℝ) * α = (j : ℝ) * α := by
        push_cast
        ring
      rw [← harg, stdExp_add]
      ring
    have hsum : ∑ m ∈ Finset.Icc (n + 1) (n + H), g m * stdExp ((m : ℝ) * α)
        = ∑ j ∈ Finset.Icc 1 H, g (n + j) * stdExp (((n + j : ℕ) : ℝ) * α) := by
      rw [← Finset.image_add_left_Icc (1 : ℕ) H n]
      rw [Finset.sum_image (fun x _ y _ h => Nat.add_left_cancel h)]
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, hsum]
  rw [hsplit, norm_mul, stdExp_norm, one_mul]

private lemma major_truncated_bound
    {Y : ℝ} {H : ℕ} {W0 : ℝ} {g : ℕ → ℂ} {α : ℝ} {a : ℤ} {q : ℕ} {C_maj : ℝ}
    (hCmaj : 0 ≤ C_maj)
    (hmaj : ∀ (X Hh W : ℝ), MajorArcScales X Hh W →
      ∀ (g' : ℕ → ℂ), IsCompletelyMultiplicative g' →
        (∀ n : ℕ, 1 ≤ n → ‖g' n‖ ≤ 1) → MajorArcNonPretentious X W g' →
      ∀ (α' : ℝ) (a' : ℤ) (q' : ℕ), MajorArcApprox Hh W α' a' q' →
        (∫ x in (0 : ℝ)..X, ‖shortMajorSum X Hh W g' α' x‖) ≤
          C_maj * (Hh * X / Real.rpow W (1 / 4 : ℝ)))
    (hsc : MajorArcScales Y (H : ℝ) W0)
    (hgcm : IsCompletelyMultiplicative g)
    (hgb : ∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ 1)
    (hNP : MajorArcNonPretentious Y W0 g)
    (happ : MajorArcApprox (H : ℝ) W0 α a q)
    (hY2 : 2 ≤ Y) (hH1 : 1 ≤ H) :
    ∑ n ∈ Finset.Ioc ⌊Y / 2⌋₊ ⌊Y⌋₊,
        (1 / ((H : ℝ) * (n : ℝ))) *
          ‖∑ m ∈ Finset.Icc (n + 1) (n + H),
            if majorS Y (H : ℝ) W0 m then g m * stdExp ((m : ℝ) * α) else 0‖
      ≤ 2 * C_maj / Real.rpow W0 (1 / 4 : ℝ) + 2 / Y := by
  set hS : ℕ → ℂ := fun m =>
    if majorS Y (H : ℝ) W0 m then g m * stdExp ((m : ℝ) * α) else 0 with hSdef
  have hh : ∀ m : ℕ, 1 ≤ m → ‖hS m‖ ≤ 1 := by
    intro m hm
    dsimp only [hS]
    by_cases hSm : majorS Y (H : ℝ) W0 m
    · rw [if_pos hSm, norm_mul, stdExp_norm, mul_one]
      exact hgb m hm
    · rw [if_neg hSm, norm_zero]
      norm_num
  have hdisc := discrete_le_integral hh hY2 hH1
  have hW0pos : 0 < W0 := by
    have := hsc.2.2.1
    linarith
  have hint : (∫ x in (0 : ℝ)..Y, ‖stepSum hS (H : ℝ) x‖)
      ≤ C_maj * ((H : ℝ) * Y / Real.rpow W0 (1 / 4 : ℝ)) := by
    have h := hmaj Y (H : ℝ) W0 hsc g hgcm hgb hNP α a q happ
    have heq : (fun x : ℝ => ‖stepSum hS (H : ℝ) x‖)
        = fun x : ℝ => ‖shortMajorSum Y (H : ℝ) W0 g α x‖ := by
      funext x
      unfold stepSum shortMajorSum
      rfl
    rw [heq]
    exact h
  refine hdisc.trans ?_
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH1
  have hYpos : 0 < Y := by linarith
  have hHne : (H : ℝ) ≠ 0 := ne_of_gt hHpos
  have hYne : Y ≠ 0 := ne_of_gt hYpos
  have hrpow_ne : Real.rpow W0 (1 / 4 : ℝ) ≠ 0 :=
    ne_of_gt (Real.rpow_pos_of_pos hW0pos _)
  have hmul : (2 / ((H : ℝ) * Y)) * (∫ x in (0 : ℝ)..Y, ‖stepSum hS (H : ℝ) x‖)
      ≤ (2 / ((H : ℝ) * Y)) *
          (C_maj * ((H : ℝ) * Y / Real.rpow W0 (1 / 4 : ℝ))) := by
    apply mul_le_mul_of_nonneg_left hint (by positivity)
  have hcalc : (2 / ((H : ℝ) * Y)) *
        (C_maj * ((H : ℝ) * Y / Real.rpow W0 (1 / 4 : ℝ)))
      = 2 * C_maj / Real.rpow W0 (1 / 4 : ℝ) := by
    field_simp [hHne, hYne, hrpow_ne]
    ring
  linarith


private lemma minor_truncated_bound
    {Y : ℝ} {H : ℕ} {W0 : ℝ} {g : ℕ → ℂ} {α : ℝ} {a : ℤ} {q : ℕ} {C_min : ℝ}
    (hCmin : 0 ≤ C_min)
    (hmin : ∀ (X Hh W : ℝ), MinorArcScales X Hh W →
      ∀ (g' : ℕ → ℂ), IsCompletelyMultiplicative g' →
        (∀ n : ℕ, 1 ≤ n → ‖g' n‖ ≤ 1) → MinorArcNonPretentious X W g' →
      ∀ (α' : ℝ) (a' : ℤ) (q' : ℕ), MinorArcApprox Hh W α' a' q' →
        ∀ (θ : ℝ → ℂ), Measurable θ → (∀ x : ℝ, ‖θ x‖ ≤ 1) →
          (∀ x : ℝ, θ x ≠ 0 → x ∈ Set.Icc (0 : ℝ) X) →
          ‖minorIntegral X Hh W g' α' θ‖ ≤
            C_min * (Real.rpow (Real.log Hh) (1 / 4 : ℝ) * Real.log (Real.log Hh) /
              Real.rpow W (1 / 4 : ℝ)) * (Hh * X))
    (hsc : MajorArcScales Y (H : ℝ) W0)
    (hgcm : IsCompletelyMultiplicative g)
    (hgb : ∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ 1)
    (hNP : MinorArcNonPretentious Y W0 g)
    (happ : MinorArcApprox (H : ℝ) W0 α a q)
    (hY2 : 2 ≤ Y) (hH1 : 1 ≤ H) :
    ∑ n ∈ Finset.Ioc ⌊Y / 2⌋₊ ⌊Y⌋₊,
        (1 / ((H : ℝ) * (n : ℝ))) *
          ‖∑ m ∈ Finset.Icc (n + 1) (n + H),
            if majorS Y (H : ℝ) W0 m then g m * stdExp ((m : ℝ) * α) else 0‖
      ≤ 2 * C_min *
          (Real.rpow (Real.log (H : ℝ)) (1 / 4 : ℝ) *
            Real.log (Real.log (H : ℝ)) / Real.rpow W0 (1 / 4 : ℝ)) + 2 / Y := by
  have hsc_min : MinorArcScales Y (H : ℝ) W0 := minorScales_of_majorScales hsc
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH1
  have hYpos : 0 < Y := by linarith
  set hS : ℕ → ℂ := fun m =>
    if majorS Y (H : ℝ) W0 m then g m * stdExp ((m : ℝ) * α) else 0 with hSdef
  have hpred : ∀ m : ℕ, minorS Y (H : ℝ) W0 m = majorS Y (H : ℝ) W0 m :=
    fun m => (congrFun (majorS_eq_minorS Y (H : ℝ) W0) m).symm
  have hSc_eq : (fun m : ℕ => if minorS Y (H : ℝ) W0 m then g m * stdExp ((m : ℝ) * α) else 0)
      = hS := by
    funext m
    dsimp only [hS]
    by_cases hm : majorS Y (H : ℝ) W0 m
    · have hm' : minorS Y (H : ℝ) W0 m := by rw [hpred m]; exact hm
      rw [if_pos hm, if_pos hm']
    · have hm' : ¬ minorS Y (H : ℝ) W0 m := by
        intro hc
        exact hm (by rw [← hpred m]; exact hc)
      rw [if_neg hm, if_neg hm']
  have hh : ∀ m : ℕ, 1 ≤ m → ‖hS m‖ ≤ 1 := by
    intro m hm
    dsimp only [hS]
    by_cases hSm : majorS Y (H : ℝ) W0 m
    · rw [if_pos hSm, norm_mul, stdExp_norm, mul_one]
      exact hgb m hm
    · rw [if_neg hSm, norm_zero]
      norm_num
  have hdisc := discrete_le_integral hh hY2 hH1
  -- measurable test function
  set N : ℕ := ⌈Y + (H : ℝ)⌉₊ with hNdef
  set φ : ℝ → ℂ := fun x =>
    ∑ m ∈ Finset.Icc 1 N,
      if (x ≤ (m : ℝ) ∧ (m : ℝ) ≤ x + (H : ℝ)) then hS m else 0 with hφdef
  have hφ_meas : Measurable φ := by
    simp only [hφdef]
    exact measurable_stepSum_fixed hS (H : ℝ) N
  have hφ_eq : ∀ x ∈ Set.Ioc (0 : ℝ) Y,
      shortMinorSum Y (H : ℝ) W0 g α x = φ x := by
    intro x hx
    have hxpos : 0 < x := hx.1
    have hxN : x + (H : ℝ) ≤ (N : ℝ) := by
      have h1 : x + (H : ℝ) ≤ Y + (H : ℝ) := by linarith [hx.2]
      exact le_trans h1 (Nat.le_ceil (Y + (H : ℝ)))
    rw [← stepSum_eq_shortMinorSum Y (H : ℝ) W0 g α x]
    rw [stepSum_eq_fixed_of_pos (le_of_lt hHpos) hxpos hxN]
    simp only [hφdef]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hc : (x ≤ (m : ℝ) ∧ (m : ℝ) ≤ x + (H : ℝ))
    · rw [if_pos hc, if_pos hc]
      exact congrFun hSc_eq m
    · rw [if_neg hc, if_neg hc]
  set ψ : ℂ → ℂ := fun z =>
    if ‖z‖ = 0 then 0 else starRingEnd ℂ z / ((‖z‖ : ℝ) : ℂ) with hψdef
  have hψ_meas : Measurable ψ := by
    simp only [hψdef]
    have hset : MeasurableSet {z : ℂ | ‖z‖ = 0} :=
      (measurableSet_singleton (0 : ℝ)).preimage continuous_norm.measurable
    have hnum : Measurable (fun z : ℂ => starRingEnd ℂ z) :=
      Complex.continuous_conj.measurable
    have hden : Measurable (fun z : ℂ => ((‖z‖ : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp continuous_norm.measurable
    exact Measurable.ite hset measurable_const (hnum.div hden)
  set θ : ℝ → ℂ := fun x =>
    if x ∈ Set.Ioc (0 : ℝ) Y then ψ (φ x) else 0 with hθdef
  have hθ_meas : Measurable θ := by
    simp only [hθdef]
    exact Measurable.ite measurableSet_Ioc (hψ_meas.comp hφ_meas) measurable_const
  have hθ_bound : ∀ x : ℝ, ‖θ x‖ ≤ 1 := by
    intro x
    simp only [hθdef]
    by_cases hx : x ∈ Set.Ioc (0 : ℝ) Y
    · rw [if_pos hx]
      simp only [hψdef]
      by_cases hz : ‖φ x‖ = 0
      · rw [if_pos hz, norm_zero]
        norm_num
      · rw [if_neg hz]
        have hnorm : ‖starRingEnd ℂ (φ x) / ((‖φ x‖ : ℝ) : ℂ)‖ = 1 := by
          rw [norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg (φ x))]
          exact div_self hz
        rw [hnorm]
    · rw [if_neg hx, norm_zero]
      norm_num
  have hθ_support : ∀ x : ℝ, θ x ≠ 0 → x ∈ Set.Icc (0 : ℝ) Y := by
    intro x hx
    simp only [hθdef] at hx
    by_cases hmem : x ∈ Set.Ioc (0 : ℝ) Y
    · exact ⟨le_of_lt hmem.1, hmem.2⟩
    · rw [if_neg hmem] at hx
      exact absurd rfl hx
  have hint := hmin Y (H : ℝ) W0 hsc_min g hgcm hgb hNP α a q happ θ
    hθ_meas hθ_bound hθ_support
  -- identify the minor integral with the integral of the norm
  have hzero_out : ∀ x : ℝ, x ∉ Set.Ioc (0 : ℝ) Y →
      θ x * shortMinorSum Y (H : ℝ) W0 g α x = 0 := by
    intro x hx
    simp only [hθdef]
    rw [if_neg hx, zero_mul]
  have hInt1 : minorIntegral Y (H : ℝ) W0 g α θ
      = ∫ x in Set.Ioc (0 : ℝ) Y, θ x * shortMinorSum Y (H : ℝ) W0 g α x := by
    unfold minorIntegral
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero hzero_out).symm
  have hcongr_fun : ∀ x ∈ Set.Ioc (0 : ℝ) Y,
      θ x * shortMinorSum Y (H : ℝ) W0 g α x
        = ((‖shortMinorSum Y (H : ℝ) W0 g α x‖ : ℝ) : ℂ) := by
    intro x hx
    simp only [hθdef]
    rw [if_pos hx]
    have hSx : shortMinorSum Y (H : ℝ) W0 g α x = φ x := hφ_eq x hx
    rw [hSx]
    simp only [hψdef]
    by_cases hz : ‖φ x‖ = 0
    · rw [if_pos hz, zero_mul, hz]
      simp
    · rw [if_neg hz]
      exact conj_div_norm_mul (φ x) hz
  have hInt2 : (∫ x in Set.Ioc (0 : ℝ) Y, θ x * shortMinorSum Y (H : ℝ) W0 g α x)
      = ∫ x in Set.Ioc (0 : ℝ) Y, ((‖shortMinorSum Y (H : ℝ) W0 g α x‖ : ℝ) : ℂ) :=
    setIntegral_congr_fun measurableSet_Ioc hcongr_fun
  have hInt3 : (∫ x in Set.Ioc (0 : ℝ) Y, ((‖shortMinorSum Y (H : ℝ) W0 g α x‖ : ℝ) : ℂ))
      = ((∫ x in Set.Ioc (0 : ℝ) Y, ‖shortMinorSum Y (H : ℝ) W0 g α x‖ : ℝ) : ℂ) :=
    integral_ofReal
  have hnormInt : ‖minorIntegral Y (H : ℝ) W0 g α θ‖
      = ∫ x in (0 : ℝ)..Y, ‖shortMinorSum Y (H : ℝ) W0 g α x‖ := by
    rw [hInt1, hInt2, hInt3, Complex.norm_real]
    have hnonneg : 0 ≤ ∫ x in Set.Ioc (0 : ℝ) Y,
        ‖shortMinorSum Y (H : ℝ) W0 g α x‖ :=
      setIntegral_nonneg measurableSet_Ioc (fun x _ => norm_nonneg _)
    rw [Real.norm_of_nonneg hnonneg, intervalIntegral.integral_of_le (by linarith)]
  have hint' : (∫ x in (0 : ℝ)..Y, ‖shortMinorSum Y (H : ℝ) W0 g α x‖)
      ≤ C_min * (Real.rpow (Real.log (H : ℝ)) (1 / 4 : ℝ) *
            Real.log (Real.log (H : ℝ)) / Real.rpow W0 (1 / 4 : ℝ)) * ((H : ℝ) * Y) := by
    rw [← hnormInt]
    exact hint
  have hshort_eq : ∀ x : ℝ, shortMinorSum Y (H : ℝ) W0 g α x = stepSum hS (H : ℝ) x := by
    intro x
    rw [← stepSum_eq_shortMinorSum Y (H : ℝ) W0 g α x, hSc_eq]
  have hint'' : (∫ x in (0 : ℝ)..Y, ‖stepSum hS (H : ℝ) x‖)
      ≤ C_min * (Real.rpow (Real.log (H : ℝ)) (1 / 4 : ℝ) *
            Real.log (Real.log (H : ℝ)) / Real.rpow W0 (1 / 4 : ℝ)) * ((H : ℝ) * Y) := by
    have hcongr2 : (fun x : ℝ => ‖shortMinorSum Y (H : ℝ) W0 g α x‖)
        = fun x : ℝ => ‖stepSum hS (H : ℝ) x‖ := by
      funext x
      rw [hshort_eq x]
    rw [← hcongr2]
    exact hint'
  refine hdisc.trans ?_
  have hHne : (H : ℝ) ≠ 0 := ne_of_gt hHpos
  have hYne : Y ≠ 0 := ne_of_gt hYpos
  have hmul := mul_le_mul_of_nonneg_left hint''
    (by positivity : (0 : ℝ) ≤ 2 / ((H : ℝ) * Y))
  have hcalc : (2 / ((H : ℝ) * Y)) *
        (C_min * (Real.rpow (Real.log (H : ℝ)) (1 / 4 : ℝ) *
            Real.log (Real.log (H : ℝ)) / Real.rpow W0 (1 / 4 : ℝ)) * ((H : ℝ) * Y))
      = 2 * C_min *
          (Real.rpow (Real.log (H : ℝ)) (1 / 4 : ℝ) *
            Real.log (Real.log (H : ℝ)) / Real.rpow W0 (1 / 4 : ℝ)) := by
    have hHY : (H : ℝ) * Y ≠ 0 := mul_ne_zero hHne hYne
    rw [div_mul_eq_mul_div]
    have h1 : 2 * (C_min * (Real.rpow (Real.log (H : ℝ)) (1 / 4 : ℝ) *
            Real.log (Real.log (H : ℝ)) / Real.rpow W0 (1 / 4 : ℝ)) * ((H : ℝ) * Y))
        = (2 * C_min * (Real.rpow (Real.log (H : ℝ)) (1 / 4 : ℝ) *
            Real.log (Real.log (H : ℝ)) / Real.rpow W0 (1 / 4 : ℝ))) * ((H : ℝ) * Y) := by
      ring
    rw [h1]
    exact mul_div_cancel_right₀ _ hHY
  linarith


private lemma log_sixteen_bounds {x : ℝ} (hx : 16 ≤ x) :
    2 ≤ Real.log x ∧ 0 < Real.log x := by
  have hxpos : 0 < x := by linarith
  have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he1pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hexp2 : Real.exp 2 < 16 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  have h2 : (2 : ℝ) ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 2) (le_trans hexp2.le hx)
    simpa using h
  exact ⟨h2, by linarith⟩

private lemma inv_le_log_div {x : ℝ} (hx : 16 ≤ x) :
    x⁻¹ ≤ Real.log x / x := by
  have hxpos : 0 < x := by linarith
  have hl := (log_sixteen_bounds hx).1
  rw [inv_eq_one_div]
  exact div_le_div_of_nonneg_right (by linarith) hxpos.le

private lemma rpow_five_quarter_eq {x : ℝ} (hx : 0 < x) :
    Real.rpow (x ^ (5 : ℕ)) (1 / 4 : ℝ) = x * Real.rpow x (1 / 4 : ℝ) := by
  have hpow : x ^ (5 : ℕ) = Real.rpow x (5 : ℝ) := (Real.rpow_natCast x 5).symm
  rw [hpow]
  have hconv : Real.rpow (Real.rpow x (5 : ℝ)) (1 / 4 : ℝ) = (x ^ (5 : ℝ)) ^ (1 / 4 : ℝ) := rfl
  rw [hconv, ← Real.rpow_mul hx.le]
  have h54 : (5 : ℝ) * (1 / 4 : ℝ) = (1 : ℝ) + 1 / 4 := by norm_num
  rw [h54, Real.rpow_add hx (1 : ℝ) (1 / 4 : ℝ), Real.rpow_one]
  rfl

private lemma inv_rpow_five_four_le {x : ℝ} (hx : 16 ≤ x) :
    1 / Real.rpow (x ^ (5 : ℕ)) (1 / 4 : ℝ) ≤ Real.log x / x := by
  have hxpos : 0 < x := by linarith
  rw [rpow_five_quarter_eq hxpos]
  have hq1 : 1 ≤ Real.rpow x (1 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hxq_ge : x ≤ x * Real.rpow x (1 / 4 : ℝ) := by nlinarith
  calc 1 / (x * Real.rpow x (1 / 4 : ℝ)) ≤ 1 / x :=
        one_div_le_one_div_of_le hxpos hxq_ge
    _ = x⁻¹ := by rw [one_div]
    _ ≤ Real.log x / x := inv_le_log_div hx

private lemma rpow_quarter_ratio {x : ℝ} (hx : 16 ≤ x) :
    Real.rpow x (1 / 4 : ℝ) * Real.log x / Real.rpow (x ^ (5 : ℕ)) (1 / 4 : ℝ)
      = Real.log x / x := by
  have hxpos : 0 < x := by linarith
  rw [rpow_five_quarter_eq hxpos]
  have hqpos : Real.rpow x (1 / 4 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hxpos _)
  field_simp [hxpos.ne', hqpos]
  ring

private lemma exp_neg_le_inv {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ 1 / x := by
  have hxle : x ≤ Real.exp x := by
    have := Real.add_one_le_exp x
    linarith
  calc Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x
    _ ≤ x⁻¹ := inv_anti₀ hx hxle
    _ = 1 / x := by rw [one_div]

private lemma two_div_Y_le {x Y : ℝ} (hx : 16 ≤ x)
    (hlogY : 64 * x ^ 2 ≤ Real.log Y) (hYpos : 0 < Y) :
    2 / Y ≤ Real.log x / x := by
  have hxpos : 0 < x := by linarith
  have hxle : x ≤ 64 * x ^ 2 := by nlinarith
  have hYge : Real.exp x ≤ Y := by
    rw [show Y = Real.exp (Real.log Y) from (Real.exp_log hYpos).symm]
    exact Real.exp_le_exp.mpr (le_trans hxle hlogY)
  calc 2 / Y ≤ 2 / Real.exp x :=
        div_le_div_of_nonneg_left (by norm_num) (Real.exp_pos x) hYge
    _ = 2 * Real.exp (-x) := by
        rw [Real.exp_neg]
        field_simp [Real.exp_ne_zero x]
    _ ≤ 2 * (1 / x) := mul_le_mul_of_nonneg_left (exp_neg_le_inv hxpos) (by norm_num)
    _ = 2 / x := by ring
    _ ≤ Real.log x / x := by
        have hl := (log_sixteen_bounds hx).1
        exact div_le_div_of_nonneg_right hl hxpos.le

private lemma two_H_div_Y_le {H Y : ℝ} (hHpos : 0 < H) (hlogH : 16 ≤ Real.log H)
    (hlogY : 64 * (Real.log H) ^ 2 ≤ Real.log Y) (hYpos : 0 < Y) :
    2 * H / Y ≤ Real.log (Real.log H) / Real.log H := by
  set x : ℝ := Real.log H with hxdef
  have hx : 16 ≤ x := hlogH
  have hxpos : 0 < x := by linarith
  have hHge : H = Real.exp x := by rw [hxdef]; exact (Real.exp_log hHpos).symm
  have hYge : Real.exp (64 * x ^ 2) ≤ Y := by
    rw [show Y = Real.exp (Real.log Y) from (Real.exp_log hYpos).symm]
    exact Real.exp_le_exp.mpr hlogY
  have h2x : 2 * x ≤ 64 * x ^ 2 := by nlinarith
  have h1 : H / Y ≤ Real.exp (-x) := by
    rw [hHge]
    calc Real.exp x / Y ≤ Real.exp x / Real.exp (64 * x ^ 2) :=
          div_le_div_of_nonneg_left (le_of_lt (Real.exp_pos x)) (Real.exp_pos _) hYge
      _ = Real.exp (x - 64 * x ^ 2) := by rw [← Real.exp_sub]
      _ ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
  calc 2 * H / Y = 2 * (H / Y) := by ring
    _ ≤ 2 * Real.exp (-x) := mul_le_mul_of_nonneg_left h1 (by norm_num)
    _ ≤ 2 * (1 / x) := mul_le_mul_of_nonneg_left (exp_neg_le_inv hxpos) (by norm_num)
    _ = 2 / x := by ring
    _ ≤ Real.log x / x := by
        have hl := (log_sixteen_bounds hx).1
        exact div_le_div_of_nonneg_right hl hxpos.le


/-- **Single-scale dyadic block estimate** (MRT Proposition 2.4, `d = 1`). -/
theorem single_block_estimate : SingleBlockStatement := by
  obtain ⟨Cd, hCdpos, X₁, hX₁1, hdens⟩ := typical_factorization_density
  obtain ⟨Cmaj, hCmajpos, hmaj⟩ := major_arc_short_sum
  obtain ⟨Cmin, hCminpos, hmin⟩ := minor_arc_short_sum
  refine ⟨2 * Cmaj + 2 * Cmin + 2026 * Cd + 20, max X₁ 1, ?_, ?_, ?_⟩
  · positivity
  · exact le_max_right _ _
  intro Y H W g hY hlogH hlogY hsc hgcm hgb hNP α
  have hH1 : 1 ≤ H := by
    have h10 : (1 : ℝ) ≤ (H : ℝ) := by linarith [hsc.2.1]
    exact_mod_cast h10
  have hY2 : 2 ≤ Y := by linarith [hsc.1]
  have hYpos : 0 < Y := by linarith
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH1
  have hX₁Y : X₁ ≤ Y := le_trans (le_max_left _ _) hY
  set x : ℝ := Real.log (H : ℝ) with hxdef
  set W0 : ℝ := x ^ (5 : ℕ) with hW0def
  have hx : 16 ≤ x := hlogH
  have hxpos : 0 < x := by linarith
  have hW0_eq : W0 = (Real.log (H : ℝ)) ^ (5 : ℕ) := by rw [hW0def, hxdef]
  have hW0_le_W : W0 ≤ W := by
    rw [hW0_eq]
    exact hsc.2.2.2.1
  have hsc' : MajorArcScales Y (H : ℝ) W0 := by
    rw [hW0_eq]
    exact majorScales_shrink hlogH hsc
  have hNP' : MajorArcNonPretentious Y W0 g := majorNonPretentious_shrink hW0_le_W hNP
  have hNPmin : MinorArcNonPretentious Y W0 g := minorNonPretentious_of_majorNonPretentious hNP'
  set L : ℝ := Real.log x / x with hLdef
  have hLnonneg : 0 ≤ L := by
    rw [hLdef]
    exact div_nonneg (log_sixteen_bounds hx).2.le hxpos.le
  have hlogYx : 64 * x ^ 2 ≤ Real.log Y := by
    rw [hxdef]
    exact hlogY
  have htwoY : 2 / Y ≤ L := by
    rw [hLdef]
    exact two_div_Y_le hx hlogYx hYpos
  have htwoHY : 2 * (H : ℝ) / Y ≤ L := by
    rw [hLdef]
    exact two_H_div_Y_le hHpos hlogH hlogYx hYpos
  obtain ⟨a, q0, hq01, hq0_le, hq0cop, hαq0⟩ := dirichlet_approx hsc'
  have hTrunc : ∑ n ∈ Finset.Ioc ⌊Y / 2⌋₊ ⌊Y⌋₊,
      (1 / ((H : ℝ) * (n : ℝ))) *
        ‖∑ m ∈ Finset.Icc (n + 1) (n + H),
          if majorS Y (H : ℝ) W0 m then g m * stdExp ((m : ℝ) * α) else 0‖
      ≤ (2 * Cmaj + 2 * Cmin + 2) * L := by
    by_cases hq0W : (q0 : ℝ) ≤ W0
    · have happ : MajorArcApprox (H : ℝ) W0 α a q0 := ⟨hq01, hq0W, hq0cop, hαq0⟩
      have hb := major_truncated_bound hCmajpos.le hmaj hsc' hgcm hgb hNP' happ hY2 hH1
      refine hb.trans ?_
      have h1 : 2 * Cmaj / Real.rpow W0 (1 / 4 : ℝ) ≤ 2 * Cmaj * L := by
        rw [hW0def, hLdef]
        have hle := inv_rpow_five_four_le hx
        have heq : 2 * Cmaj / Real.rpow (x ^ (5 : ℕ)) (1 / 4 : ℝ)
            = 2 * Cmaj * (1 / Real.rpow (x ^ (5 : ℕ)) (1 / 4 : ℝ)) := by ring
        rw [heq]
        exact mul_le_mul_of_nonneg_left hle (by positivity)
      have hsum : 2 * Cmaj * L + 2 / Y ≤ (2 * Cmaj + 2 * Cmin + 2) * L := by
        have h1' : 2 * Cmaj * L + L = (2 * Cmaj + 1) * L := by ring
        have hcoef : 2 * Cmaj + 1 ≤ 2 * Cmaj + 2 * Cmin + 2 := by linarith [hCminpos.le]
        calc 2 * Cmaj * L + 2 / Y ≤ 2 * Cmaj * L + L := by linarith [htwoY]
          _ = (2 * Cmaj + 1) * L := h1'
          _ ≤ (2 * Cmaj + 2 * Cmin + 2) * L :=
              mul_le_mul_of_nonneg_right hcoef hLnonneg
      linarith
    · have hW0lt : W0 < (q0 : ℝ) := lt_of_not_ge hq0W
      have hq0pos : 0 < q0 := by omega
      have happ : MinorArcApprox (H : ℝ) W0 α a q0 :=
        ⟨hq0pos, hW0lt, hq0_le, hq0cop, hαq0⟩
      have hb := minor_truncated_bound hCminpos.le hmin hsc' hgcm hgb hNPmin happ hY2 hH1
      have hratio : Real.rpow (Real.log (H : ℝ)) (1 / 4 : ℝ) *
            Real.log (Real.log (H : ℝ)) / Real.rpow W0 (1 / 4 : ℝ) = L := by
        rw [hW0def, hLdef, ← hxdef]
        exact rpow_quarter_ratio hx
      rw [hratio] at hb
      have hsum : 2 * Cmin * L + 2 / Y ≤ (2 * Cmaj + 2 * Cmin + 2) * L := by
        have h1' : 2 * Cmin * L + L = (2 * Cmin + 1) * L := by ring
        have hcoef : 2 * Cmin + 1 ≤ 2 * Cmaj + 2 * Cmin + 2 := by linarith [hCmajpos.le]
        calc 2 * Cmin * L + 2 / Y ≤ 2 * Cmin * L + L := by linarith [htwoY]
          _ = (2 * Cmin + 1) * L := h1'
          _ ≤ (2 * Cmaj + 2 * Cmin + 2) * L :=
              mul_le_mul_of_nonneg_right hcoef hLnonneg
      linarith
  have hbad := bad_card_le (Cd := Cd) (X₁ := X₁) (Y := Y) (H := (H : ℝ)) (W := W)
    hCdpos hdens hX₁Y hlogH hlogY hsc
  have hbad' : (((Finset.Icc 1 ⌊Y⌋₊).filter (fun n => ¬ majorS Y (H : ℝ) W0 n)).card : ℝ)
      ≤ Cd * (1013 * L) * Y := hbad
  have hcomp := complement_sum_le (W := W0) (Cd := Cd) (L := L) (H := H) (Y := Y) (g := g) α
    hCdpos.le hLnonneg hY2 hH1 hgb hbad'
  have hsplit_target :
      ∑ n ∈ Finset.Ioc ⌊Y / 2⌋₊ ⌊Y⌋₊,
          (1 / ((H : ℝ) * (n : ℝ))) *
            ‖∑ j ∈ Finset.Icc 1 H, g (n + j) * stdExp ((j : ℝ) * α)‖
        ≤ (∑ n ∈ Finset.Ioc ⌊Y / 2⌋₊ ⌊Y⌋₊,
            (1 / ((H : ℝ) * (n : ℝ))) *
              ‖∑ m ∈ Finset.Icc (n + 1) (n + H),
                if majorS Y (H : ℝ) W0 m then g m * stdExp ((m : ℝ) * α) else 0‖)
          + (∑ n ∈ Finset.Ioc ⌊Y / 2⌋₊ ⌊Y⌋₊,
            (1 / ((H : ℝ) * (n : ℝ))) *
              ‖∑ m ∈ Finset.Icc (n + 1) (n + H),
                if ¬ majorS Y (H : ℝ) W0 m then g m * stdExp ((m : ℝ) * α) else 0‖) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro n hn
    have hn1 : (0 : ℝ) < (n : ℝ) := by
      have hmem := (Finset.mem_Ioc.mp hn).1
      have hn1nat : 1 ≤ n := by omega
      exact_mod_cast hn1nat
    rw [target_term_norm_eq g α n H]
    have hsplit_sum : ∑ m ∈ Finset.Icc (n + 1) (n + H), g m * stdExp ((m : ℝ) * α)
        = (∑ m ∈ Finset.Icc (n + 1) (n + H),
              if majorS Y (H : ℝ) W0 m then g m * stdExp ((m : ℝ) * α) else 0)
          + ∑ m ∈ Finset.Icc (n + 1) (n + H),
              if ¬ majorS Y (H : ℝ) W0 m then g m * stdExp ((m : ℝ) * α) else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hm : majorS Y (H : ℝ) W0 m
      · simp [hm]
      · simp [hm]
    rw [hsplit_sum]
    set A : ℂ := ∑ m ∈ Finset.Icc (n + 1) (n + H),
      if majorS Y (H : ℝ) W0 m then g m * stdExp ((m : ℝ) * α) else 0 with hAdef
    set B : ℂ := ∑ m ∈ Finset.Icc (n + 1) (n + H),
      if ¬ majorS Y (H : ℝ) W0 m then g m * stdExp ((m : ℝ) * α) else 0 with hBdef
    have htri : ‖A + B‖ ≤ ‖A‖ + ‖B‖ := norm_add_le A B
    calc (1 / ((H : ℝ) * (n : ℝ))) * ‖A + B‖
        ≤ (1 / ((H : ℝ) * (n : ℝ))) * (‖A‖ + ‖B‖) := by
          apply mul_le_mul_of_nonneg_left htri (by positivity)
      _ = 1 / ((H : ℝ) * (n : ℝ)) * ‖A‖ + 1 / ((H : ℝ) * (n : ℝ)) * ‖B‖ := by ring
  have hgoal_le :
      ∑ n ∈ Finset.Ioc ⌊Y / 2⌋₊ ⌊Y⌋₊,
          (1 / ((H : ℝ) * (n : ℝ))) *
            ‖∑ j ∈ Finset.Icc 1 H, g (n + j) * stdExp ((j : ℝ) * α)‖
        ≤ (2 * Cmaj + 2 * Cmin + 2) * L + (2 * Cd * (1013 * L) + 2 * (H : ℝ) / Y) := by
    calc _ ≤ _ + _ := hsplit_target
      _ ≤ (2 * Cmaj + 2 * Cmin + 2) * L + (2 * Cd * (1013 * L) + 2 * (H : ℝ) / Y) :=
          add_le_add hTrunc hcomp
  have hfin :
      ∑ n ∈ Finset.Ioc ⌊Y / 2⌋₊ ⌊Y⌋₊,
          (1 / ((H : ℝ) * (n : ℝ))) *
            ‖∑ j ∈ Finset.Icc 1 H, g (n + j) * stdExp ((j : ℝ) * α)‖
        ≤ (2 * Cmaj + 2 * Cmin + 2026 * Cd + 20) * L := by
    refine hgoal_le.trans ?_
    have h1 : 2 * Cd * (1013 * L) = 2026 * Cd * L := by ring
    have hcoef : (2 * Cmaj + 2 * Cmin + 2) * L + 2026 * Cd * L + L
        = (2 * Cmaj + 2 * Cmin + 2026 * Cd + 3) * L := by ring
    have hstep1 : (2 * Cmaj + 2 * Cmin + 2) * L + (2 * Cd * (1013 * L) + 2 * (H : ℝ) / Y)
        ≤ (2 * Cmaj + 2 * Cmin + 2) * L + 2026 * Cd * L + L := by
      rw [h1]
      linarith [htwoHY]
    refine hstep1.trans ?_
    rw [hcoef]
    apply mul_le_mul_of_nonneg_right _ hLnonneg
    linarith
  exact hfin

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsBlock
