import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Impl.FourierReduction.CMFSpace
import ErdosDiscrepancy.Impl.FourierReduction.FiniteFourier

open MeasureTheory
open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Impl.FourierReduction

universe u

theorem verify_m01f_finite_fourier
    (C : ℝ) (hC : 0 ≤ C)
    (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (f : ℕ → H)
    (hf : ∀ n : ℕ, 1 ≤ n → ‖f n‖ = 1)
    (hdisc : ∀ n d : ℕ, 1 ≤ n → 1 ≤ d → ‖∑ j ∈ Finset.Icc 1 n, f (j * d)‖ ≤ C)
    (X : ℕ) (hX : 1 ≤ X) :
    ∃ ν : ProbabilityMeasure CMF,
      ∀ n : ℕ, 1 ≤ n → n ≤ X →
        (∫ g : CMF, cmfSumSq n g ∂(ν : Measure CMF)) ≤ (C + 1) ^ 2 :=
  finite_fourier_reduction C hC H f hf hdisc X hX
