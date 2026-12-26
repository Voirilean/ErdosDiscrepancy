import Mathlib
import ErdosDiscrepancy.Specs.Statements

/-!
# The compact metrizable space `CMF` of completely multiplicative unit-circle functions

This file sets up the space `CMF` of completely multiplicative functions
`g : ℕ → ℂ` taking values on the unit circle for `n ≥ 1` (with the unused value at `0`
normalized to `0`), following Tao, *The Erdős discrepancy problem*,
Discrete Analysis 2016:1 (`arXiv:1509.05363`), Section 2 (`\ref{fourier-sec}`).

`CMF` is realized as a closed subset of the compact product `ℕ → closedBall (0 : ℂ) 1`
cut out by the closed conditions `g 0 = 0`, `g 1 = 1`, multiplicativity, and `‖g n‖ = 1`
for `n ≥ 1`. It is therefore compact, Hausdorff, and second countable (hence metrizable).
-/

noncomputable section

open scoped Classical BigOperators
open MeasureTheory
open ErdosDiscrepancy.Specs.Statements

namespace ErdosDiscrepancy.Impl.FourierReduction

/-- Completely multiplicative functions `g : ℕ → ℂ` normalized by `g 0 = 0`, with
`‖g n‖ = 1` for all `n ≥ 1`. -/
abbrev CMF : Type :=
  { g : ℕ → ℂ // g 0 = 0 ∧ IsCompletelyMultiplicative g ∧ ∀ n, 1 ≤ n → ‖g n‖ = 1 }

/-- The compact ambient product of closed unit discs. -/
abbrev CMFAmbient : Type := ℕ → Metric.closedBall (0 : ℂ) 1

namespace CMFSpaceAux

instance instCompactSpaceAmbient : CompactSpace CMFAmbient := by
  haveI : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (ProperSpace.isCompact_closedBall (0 : ℂ) 1)
  exact Pi.compactSpace

lemma norm_le_one (g : CMF) (n : ℕ) : ‖g.1 n‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    simp [g.2.1]
  · rw [g.2.2.2 n h]

/-- The embedding of `CMF` into the compact product of unit discs. -/
def toAmbient (g : CMF) : CMFAmbient :=
  fun n => ⟨g.1 n, by
    rw [Metric.mem_closedBall, dist_eq_norm]
    simpa using norm_le_one g n⟩

/-- The predicate cutting out `CMF` inside the compact product `CMFAmbient`. It encodes
the closed conditions `g 0 = 0`, `g 1 = 1`, multiplicativity, and `‖g n‖ = 1` for `n ≥ 1`. -/
def good (x : CMFAmbient) : Prop :=
  (x 0 : ℂ) = 0 ∧ IsCompletelyMultiplicative (fun n => (x n : ℂ)) ∧
    ∀ n, 1 ≤ n → ‖(x n : ℂ)‖ = 1

lemma continuous_eval (n : ℕ) : Continuous (fun x : CMFAmbient => (x n : ℂ)) :=
  (continuous_subtype_val (p := fun z : ℂ => z ∈ Metric.closedBall (0 : ℂ) 1)).comp
    (continuous_apply n)

lemma isClosed_good : IsClosed {x : CMFAmbient | good x} := by
  have h0 : IsClosed {x : CMFAmbient | (x 0 : ℂ) = 0} :=
    isClosed_eq (continuous_eval 0) continuous_const
  have hmult : IsClosed {x : CMFAmbient | IsCompletelyMultiplicative (fun n => (x n : ℂ))} := by
    have hset : {x : CMFAmbient | IsCompletelyMultiplicative (fun n => (x n : ℂ))} =
        {x : CMFAmbient | (x 1 : ℂ) = 1} ∩
          ⋂ m : ℕ, ⋂ n : ℕ, ⋂ (_ : 1 ≤ m), ⋂ (_ : 1 ≤ n),
            {x : CMFAmbient | (x (m * n) : ℂ) = (x m : ℂ) * (x n : ℂ)} := by
      ext x
      simp [IsCompletelyMultiplicative]
    rw [hset]
    refine IsClosed.inter (isClosed_eq (continuous_eval 1) continuous_const) ?_
    exact isClosed_iInter fun m => isClosed_iInter fun n =>
      isClosed_iInter fun _hm => isClosed_iInter fun _hn =>
        isClosed_eq (continuous_eval (m * n)) ((continuous_eval m).mul (continuous_eval n))
  have hnorm : IsClosed {x : CMFAmbient | ∀ n, 1 ≤ n → ‖(x n : ℂ)‖ = 1} := by
    have hset : {x : CMFAmbient | ∀ n, 1 ≤ n → ‖(x n : ℂ)‖ = 1} =
        ⋂ n : ℕ, ⋂ (_ : 1 ≤ n), {x : CMFAmbient | ‖(x n : ℂ)‖ = 1} := by
      ext x
      simp
    rw [hset]
    exact isClosed_iInter fun n => isClosed_iInter fun _hn =>
      isClosed_eq (continuous_eval n).norm continuous_const
  have hset : {x : CMFAmbient | good x} =
      {x : CMFAmbient | (x 0 : ℂ) = 0} ∩
        ({x : CMFAmbient | IsCompletelyMultiplicative (fun n => (x n : ℂ))} ∩
          {x : CMFAmbient | ∀ n, 1 ≤ n → ‖(x n : ℂ)‖ = 1}) := by
    ext x
    simp [good, and_assoc]
  rw [hset]
  exact h0.inter (hmult.inter hnorm)

lemma isCompact_good : IsCompact {x : CMFAmbient | good x} :=
  isClosed_good.isCompact

/-- `CMF` is homeomorphic to a closed subset of the compact product `CMFAmbient`. -/
def homeo : CMF ≃ₜ {x : CMFAmbient // good x} where
  toFun g := ⟨toAmbient g, g.2.1, g.2.2.1, g.2.2.2⟩
  invFun x := ⟨fun n => (x.1 n : ℂ), x.2.1, x.2.2.1, x.2.2.2⟩
  left_inv g := by
    apply Subtype.ext
    funext n
    rfl
  right_inv x := by
    apply Subtype.ext
    funext n
    apply Subtype.ext
    rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro n
    apply Continuous.subtype_mk
    exact (continuous_apply n).comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro n
    exact (continuous_subtype_val (p := fun z : ℂ => z ∈ Metric.closedBall (0 : ℂ) 1)).comp
      ((continuous_apply n).comp continuous_subtype_val)

end CMFSpaceAux

instance : CompactSpace CMF := by
  haveI h : CompactSpace {x : CMFAmbient // CMFSpaceAux.good x} :=
    isCompact_iff_compactSpace.mp CMFSpaceAux.isCompact_good
  exact CMFSpaceAux.homeo.symm.compactSpace

instance : T2Space CMF := inferInstance

instance : SecondCountableTopology CMF :=
  (Topology.IsInducing.subtypeVal (Y := ℕ → ℂ)).secondCountableTopology

instance : MeasurableSpace CMF := borel CMF
instance : BorelSpace CMF := ⟨rfl⟩

/-- Evaluation `cmfEval n g = g n`. -/
def cmfEval (n : ℕ) (g : CMF) : ℂ := g.1 n

/-- Partial sum `cmfSum n g = ∑_{1 ≤ j ≤ n} g j`. -/
def cmfSum (n : ℕ) (g : CMF) : ℂ := ∑ j ∈ Finset.Icc 1 n, g.1 j

/-- Squared modulus of the partial sum `cmfSumSq n g = ‖cmfSum n g‖ ^ 2`. -/
def cmfSumSq (n : ℕ) (g : CMF) : ℝ := ‖cmfSum n g‖ ^ 2

lemma continuous_cmfEval (n : ℕ) : Continuous (cmfEval n) :=
  (continuous_apply n).comp continuous_subtype_val

lemma measurable_cmfEval (n : ℕ) : Measurable (cmfEval n) :=
  (continuous_cmfEval n).measurable

lemma continuous_cmfSum (n : ℕ) : Continuous (cmfSum n) := by
  unfold cmfSum
  exact continuous_finset_sum (Finset.Icc 1 n) (fun j _ => continuous_cmfEval j)

lemma measurable_cmfSum (n : ℕ) : Measurable (cmfSum n) :=
  (continuous_cmfSum n).measurable

lemma continuous_cmfSumSq (n : ℕ) : Continuous (cmfSumSq n) := by
  simpa [cmfSumSq] using ((continuous_cmfSum n).norm).pow 2

lemma measurable_cmfSumSq (n : ℕ) : Measurable (cmfSumSq n) :=
  (continuous_cmfSumSq n).measurable

lemma cmfSumSq_nonneg (n : ℕ) (g : CMF) : 0 ≤ cmfSumSq n g :=
  pow_nonneg (norm_nonneg _) 2

/-- Bundle a completely multiplicative function `g : ℕ → ℂ` with unit values on
positive integers into a `CMF`, updating the unused value at `0` to `0`. -/
def cmfMk (g : ℕ → ℂ) (hg : IsCompletelyMultiplicative g)
    (hunit : ∀ n : ℕ, 1 ≤ n → ‖g n‖ = 1) : CMF :=
  ⟨fun n => if n = 0 then 0 else g n, by
    refine ⟨?_, ?_, ?_⟩
    · simp
    · refine ⟨?_, ?_⟩
      · simp [hg.1]
      · intro m n hm hn
        have hm0 : m ≠ 0 := by omega
        have hn0 : n ≠ 0 := by omega
        have hmn0 : m * n ≠ 0 := by positivity
        simp [hm0, hn0, hmn0, hg.2 m n hm hn]
    · intro n hn
      have hn0 : n ≠ 0 := by omega
      simp [hn0, hunit n hn]⟩

lemma cmfMk_apply (g : ℕ → ℂ) (hg : IsCompletelyMultiplicative g)
    (hunit : ∀ n : ℕ, 1 ≤ n → ‖g n‖ = 1) {n : ℕ} (hn : 1 ≤ n) :
    (cmfMk g hg hunit).1 n = g n := by
  have hn0 : n ≠ 0 := by omega
  simp [cmfMk, hn0]

end ErdosDiscrepancy.Impl.FourierReduction
