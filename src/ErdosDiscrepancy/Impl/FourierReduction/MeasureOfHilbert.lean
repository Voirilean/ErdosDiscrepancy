import ErdosDiscrepancy.Specs.Statements

/-!
# Theorem 1.8 from Theorem 1.1: measure-theoretic discrepancy via `L²(Ω, μ)`

Terence Tao, *The Erdős discrepancy problem*, Discrete Analysis 2016:1 (`arXiv:1509.05363`),
Section 2 (`\ref{fourier-sec}`), first paragraph, derives Theorem 1.8 (`\ref{mes}`) from
Theorem 1.1 (`\ref{hilbert}`).

Let `(Ω, μ)` be a probability space and let `g : Ω → ℕ → ℂ` be measurable in `ω`, of unit modulus
on `n ≥ 1`, and such that `g ω` is completely multiplicative for `μ`-a.e. `ω`.  We regard
`f n := (ω ↦ g ω n)` as an element of the complex Hilbert space `Lp ℂ 2 μ = L²(Ω, μ)`, in which
`‖T‖ ^ 2 = ∫ ω, ‖T ω‖ ^ 2 ∂μ`.  If all the `L²` partial sums of `g` were bounded by `C`, then
`‖f n‖ = 1` for `n ≥ 1`, and complete multiplicativity together with `‖g ω d‖ = 1` gives, for
`n, d ≥ 1`,
`∫ ω, ‖∑ j ∈ Finset.Icc 1 n, g ω (j * d)‖ ^ 2 ∂μ = ∫ ω, ‖∑ j ∈ Finset.Icc 1 n, g ω j‖ ^ 2 ∂μ ≤ C`,
i.e. `‖∑ j ∈ Finset.Icc 1 n, f (j * d)‖ ^ 2 ≤ C`.  This contradicts Theorem 1.1 applied to `f` in
the Hilbert space `L²(Ω, μ)`.
-/

open ErdosDiscrepancy.Specs.Statements
open MeasureTheory
open scoped Classical BigOperators

namespace ErdosDiscrepancy.Impl.FourierReduction

/-- Theorem 1.8 (`\\ref{mes}`) is a consequence of Theorem 1.1 (`\\ref{hilbert}`):
the vector-valued Erdős discrepancy problem in an arbitrary Hilbert space implies the
measure-theoretic formulation of the discrepancy problem. -/
theorem measure_of_hilbert.{u} :
    HilbertDiscrepancyStatement.{u} → MeasureTheoreticDiscrepancyStatement.{u} := by
  intro hH Ω _ μ _ g hmeas hunit hmult C
  by_contra hcon
  push_neg at hcon
  -- In `L²(Ω, μ)` the square of the norm is the integral of the squared pointwise norm.
  have key : ∀ T : Lp ℂ 2 μ, ‖T‖ ^ 2 = ∫ ω, ‖T ω‖ ^ 2 ∂μ := by
    intro T
    have hint := MeasureTheory.L2.integrable_inner (𝕜 := ℂ) T T
    rw [InnerProductSpace.norm_sq_eq_inner (𝕜 := ℂ) T, MeasureTheory.L2.inner_def (𝕜 := ℂ),
      ← integral_re hint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only [inner_self_eq_norm_sq_to_K]
    rw [← RCLike.ofReal_pow]
    exact RCLike.ofReal_re _
  -- The coordinate functions `ω ↦ g ω n` are unit vectors of `L²(Ω, μ)` for `n ≥ 1`.
  have hmemLp : ∀ n : ℕ, 1 ≤ n → Memℒp (fun ω => g ω n) 2 μ := by
    intro n hn
    refine Memℒp.of_bound (hmeas n hn).aestronglyMeasurable 1 ?_
    exact Filter.Eventually.of_forall fun ω => (hunit ω n hn).le
  obtain ⟨F, hFnorm, hFcoe⟩ : ∃ F : ℕ → Lp ℂ 2 μ, (∀ n : ℕ, 1 ≤ n → ‖F n‖ = 1) ∧
      (∀ n : ℕ, 1 ≤ n → ⇑(F n) =ᵐ[μ] fun ω => g ω n) := by
    refine ⟨fun n => if hn : 1 ≤ n then (hmemLp n hn).toLp (fun ω => g ω n) else 0, ?_, ?_⟩
    · intro n hn
      simp only [dif_pos hn, MeasureTheory.Lp.norm_toLp]
      have h1 : eLpNorm (fun ω => g ω n) 2 μ = eLpNorm (fun _ : Ω => (1 : ℂ)) 2 μ :=
        eLpNorm_congr_norm_ae (Filter.Eventually.of_forall fun ω => by simp [hunit ω n hn])
      rw [h1, eLpNorm_const' (1 : ℂ) two_ne_zero ENNReal.ofNat_ne_top]
      simp
    · intro n hn
      simp only [dif_pos hn]
      exact (hmemLp n hn).coeFn_toLp
  -- Finite sums of the coordinate classes are represented by the corresponding pointwise sums.
  have hsumcoe : ∀ (s : Finset ℕ) (u : ℕ → ℕ), (∀ j ∈ s, 1 ≤ u j) →
      ⇑(∑ j ∈ s, F (u j)) =ᵐ[μ] fun ω => ∑ j ∈ s, g ω (u j) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        intro _ _
        simp only [Finset.sum_empty]
        exact MeasureTheory.Lp.coeFn_zero (E := ℂ) (p := (2 : ENNReal)) (μ := μ)
    | @insert i s hi ih =>
        intro u hu
        filter_upwards [MeasureTheory.Lp.coeFn_add (F (u i)) (∑ x ∈ s, F (u x)),
          hFcoe (u i) (hu i (Finset.mem_insert_self i s)),
          ih u fun j hj => hu j (Finset.mem_insert_of_mem hj)] with ω h0 h1 h2
        rw [Finset.sum_insert hi, h0]
        simp only [Pi.add_apply, h1, h2, Finset.sum_insert hi]
  -- Apply Theorem 1.1 in the Hilbert space `L²(Ω, μ)`.
  obtain ⟨n, d, hn, hd, hlt⟩ := hH ℂ (Lp ℂ 2 μ) F hFnorm (C + 1)
  have hcoe : ⇑(∑ j ∈ Finset.Icc 1 n, F (j * d))
      =ᵐ[μ] fun ω => ∑ j ∈ Finset.Icc 1 n, g ω (j * d) :=
    hsumcoe (Finset.Icc 1 n) (fun j => j * d)
      (fun j hj => ((Finset.mem_Icc.mp hj).1).trans (Nat.le_mul_of_pos_right j hd))
  -- The squared `L²` norm of the partial sum along `d` equals the squared `L²` norm of `g`.
  have hnormS : ‖(∑ j ∈ Finset.Icc 1 n, F (j * d))‖ ^ 2
      = ∫ ω, ‖∑ j ∈ Finset.Icc 1 n, g ω j‖ ^ 2 ∂μ := by
    rw [key _]
    have e1 : (fun ω => ‖(∑ j ∈ Finset.Icc 1 n, F (j * d)) ω‖ ^ 2)
        =ᵐ[μ] fun ω => ‖∑ j ∈ Finset.Icc 1 n, g ω (j * d)‖ ^ 2 := by
      filter_upwards [hcoe] with ω hω
      rw [hω]
    rw [integral_congr_ae e1]
    have e2 : (fun ω => ‖∑ j ∈ Finset.Icc 1 n, g ω (j * d)‖ ^ 2)
        =ᵐ[μ] fun ω => ‖∑ j ∈ Finset.Icc 1 n, g ω j‖ ^ 2 := by
      filter_upwards [hmult] with ω hω
      rw [Finset.sum_congr rfl fun j hj => hω.2 j d (Finset.mem_Icc.mp hj).1 hd,
        ← Finset.sum_mul, norm_mul, hunit ω d hd, mul_one]
    rw [integral_congr_ae e2]
  -- Combine with the assumed bound to obtain a contradiction.
  have hb : ‖(∑ j ∈ Finset.Icc 1 n, F (j * d))‖ ^ 2 ≤ C := by
    rw [hnormS]
    exact hcon n hn
  have hpos : (0 : ℝ) ≤ C := by
    have h0 := sq_nonneg (‖(∑ j ∈ Finset.Icc 1 n, F (j * d))‖)
    linarith
  have hlt1 : ‖(∑ j ∈ Finset.Icc 1 n, F (j * d))‖ < 1 := by
    by_contra hc
    push_neg at hc
    have h2 : ‖(∑ j ∈ Finset.Icc 1 n, F (j * d))‖
        ≤ ‖(∑ j ∈ Finset.Icc 1 n, F (j * d))‖ ^ 2 := by
      have h3 := mul_le_mul_of_nonneg_left hc
        (norm_nonneg (‖(∑ j ∈ Finset.Icc 1 n, F (j * d))‖))
      nlinarith
    linarith
  have h4 : C + 1 < 1 := hlt.trans hlt1
  linarith

end ErdosDiscrepancy.Impl.FourierReduction
