import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Impl.FourierReduction.CMFSpace
import ErdosDiscrepancy.Impl.FourierReduction.Compactness

open MeasureTheory Filter
open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Impl.FourierReduction

theorem verify_m01d_compactness
    (B : ℝ) (ν : ℕ → ProbabilityMeasure CMF) (X : ℕ → ℕ)
    (hX : Tendsto X atTop atTop)
    (h : ∀ k n : ℕ, 1 ≤ n → n ≤ X k →
      (∫ g : CMF, cmfSumSq n g ∂(ν k : Measure CMF)) ≤ B) :
    ∃ νlim : ProbabilityMeasure CMF,
      ∀ n : ℕ, 1 ≤ n →
        (∫ g : CMF, cmfSumSq n g ∂(νlim : Measure CMF)) ≤ B :=
  exists_limit_probabilityMeasure B ν X hX h
