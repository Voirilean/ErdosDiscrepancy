import Mathlib

/-!
# Measure-theoretic helper lemmas for the stochastic van der Corput argument
-/

namespace ErdosDiscrepancy.Impl.VanDerCorput

open MeasureTheory
open scoped BigOperators

/-- A measurable real-valued function uniformly bounded on a finite measure space is integrable. -/
theorem integrable_of_measurable_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ ω, ‖f ω‖ ≤ B) : Integrable f μ := by
  refine Integrable.mono (g := fun _ : Ω => B) (integrable_const B)
    hf.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall ?_
  intro ω
  simpa [Real.norm_eq_abs, abs_of_nonneg hB0] using hB ω

/-- Integrability of the squared norm of a partial sum of unit-modulus measurable functions. -/
theorem integrable_norm_sq_partial_sum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (g : Ω → ℕ → ℂ)
    (hgmeas : ∀ n : ℕ, 1 ≤ n → Measurable (fun ω => g ω n))
    (hgunit : ∀ (ω : Ω) (n : ℕ), 1 ≤ n → ‖g ω n‖ = 1)
    (N : ℕ) (hN : 1 ≤ N) :
    Integrable (fun ω => ‖∑ j ∈ Finset.Icc 1 N, g ω j‖ ^ 2) μ := by
  have hmeas_sum : Measurable (fun ω => ∑ j ∈ Finset.Icc 1 N, g ω j) := by
    refine Finset.measurable_sum _ ?_
    intro j hj
    exact hgmeas j (Finset.mem_Icc.mp hj).1
  have hmeas : Measurable (fun ω => ‖∑ j ∈ Finset.Icc 1 N, g ω j‖ ^ 2) :=
    (hmeas_sum.norm.pow_const 2)
  refine integrable_of_measurable_bound hmeas (B := (N : ℝ) ^ 2) (by positivity) ?_
  intro ω
  have hsum_norm : ‖∑ j ∈ Finset.Icc 1 N, g ω j‖ ≤ (N : ℝ) := by
    calc ‖∑ j ∈ Finset.Icc 1 N, g ω j‖
        ≤ ∑ j ∈ Finset.Icc 1 N, ‖g ω j‖ := norm_sum_le _ _
      _ = ∑ _j ∈ Finset.Icc 1 N, (1 : ℝ) := by
          refine Finset.sum_congr rfl ?_
          intro j hj
          exact hgunit ω j (Finset.mem_Icc.mp hj).1
      _ = (N : ℝ) := by
          rw [Finset.sum_const, Nat.card_Icc]
          simp
  have hnonneg : 0 ≤ ‖∑ j ∈ Finset.Icc 1 N, g ω j‖ := norm_nonneg _
  have hsq : ‖∑ j ∈ Finset.Icc 1 N, g ω j‖ ^ 2 ≤ (N : ℝ) ^ 2 := by
    nlinarith
  simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (N : ℝ)),
    abs_of_nonneg (sq_nonneg ‖∑ j ∈ Finset.Icc 1 N, g ω j‖)] using hsq


/-- Uniform norm bound for a block of `H` unit-modulus shifts. -/
theorem norm_shift_sum_le {Ω : Type*} (g : Ω → ℕ → ℂ)
    (hgunit : ∀ (ω : Ω) (n : ℕ), 1 ≤ n → ‖g ω n‖ = 1)
    (n H : ℕ) (hn : 1 ≤ n) (ω : Ω) :
    ‖∑ h ∈ Finset.Icc 1 H, g ω (n + h)‖ ≤ (H : ℝ) := by
  calc ‖∑ h ∈ Finset.Icc 1 H, g ω (n + h)‖
      ≤ ∑ h ∈ Finset.Icc 1 H, ‖g ω (n + h)‖ := norm_sum_le _ _
    _ = ∑ _h ∈ Finset.Icc 1 H, (1 : ℝ) := by
        refine Finset.sum_congr rfl ?_
        intro h hh
        exact hgunit ω (n + h) (by have := (Finset.mem_Icc.mp hh).1; omega)
    _ = (H : ℝ) := by
        rw [Finset.sum_const, Nat.card_Icc]
        simp

/-- Integrability of the squared norm of a shifted block sum. -/
theorem integrable_norm_sq_shift_sum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (g : Ω → ℕ → ℂ)
    (hgmeas : ∀ n : ℕ, 1 ≤ n → Measurable (fun ω => g ω n))
    (hgunit : ∀ (ω : Ω) (n : ℕ), 1 ≤ n → ‖g ω n‖ = 1)
    (n H : ℕ) (hn : 1 ≤ n) :
    Integrable (fun ω => ‖∑ h ∈ Finset.Icc 1 H, g ω (n + h)‖ ^ 2) μ := by
  have hmeas_sum : Measurable (fun ω => ∑ h ∈ Finset.Icc 1 H, g ω (n + h)) := by
    refine Finset.measurable_sum _ ?_
    intro h hh
    exact hgmeas (n + h) (by have := (Finset.mem_Icc.mp hh).1; omega)
  have hmeas : Measurable (fun ω => ‖∑ h ∈ Finset.Icc 1 H, g ω (n + h)‖ ^ 2) :=
    hmeas_sum.norm.pow_const 2
  refine integrable_of_measurable_bound hmeas (B := (H : ℝ) ^ 2) (by positivity) ?_
  intro ω
  have hnorm := norm_shift_sum_le g hgunit n H hn ω
  have hnn : 0 ≤ ‖∑ h ∈ Finset.Icc 1 H, g ω (n + h)‖ := norm_nonneg _
  have hsq : ‖∑ h ∈ Finset.Icc 1 H, g ω (n + h)‖ ^ 2 ≤ (H : ℝ) ^ 2 := by
    nlinarith
  simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (H : ℝ)),
    abs_of_nonneg (sq_nonneg ‖∑ h ∈ Finset.Icc 1 H, g ω (n + h)‖)] using hsq

/-- Pointwise quadratic bound for a difference of two vectors in a normed group. -/
theorem norm_sub_sq_le_two {E : Type*} [SeminormedAddCommGroup E] (a b : E) :
    ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h := norm_sub_le a b
  have ha : 0 ≤ ‖a‖ := norm_nonneg a
  have hb : 0 ≤ ‖b‖ := norm_nonneg b
  have hab : 0 ≤ ‖a‖ + ‖b‖ := add_nonneg ha hb
  have hsub : 0 ≤ ‖a - b‖ := norm_nonneg (a - b)
  have hsq1 : ‖a - b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := by
    nlinarith
  have hsq2 : (‖a‖ + ‖b‖) ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
    nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  linarith

end ErdosDiscrepancy.Impl.VanDerCorput
