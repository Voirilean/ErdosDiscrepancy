import Mathlib
import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Impl.FourierReduction.CMFSpace
import ErdosDiscrepancy.Impl.FourierReduction.Compactness
import ErdosDiscrepancy.Impl.FourierReduction.Complexification
import ErdosDiscrepancy.Impl.FourierReduction.FiniteFourier

/-!
# Theorem 1.8 implies Theorem 1.1

Section 2 of T. Tao, *The Erdős discrepancy problem* (arXiv:1509.05363), in contrapositive form.
-/

open MeasureTheory Filter
open ErdosDiscrepancy.Specs.Statements

universe u

namespace ErdosDiscrepancy.Impl.FourierReduction

/-- The measure-theoretic statement (Theorem 1.8) implies the vector-valued discrepancy
theorem (Theorem 1.1). -/
theorem hilbert_of_measure :
    MeasureTheoreticDiscrepancyStatement.{0} → HilbertDiscrepancyStatement.{u} := by
  intro hmts 𝕜 _ H _ _ _ f hf
  by_contra hcon
  unfold UnboundedDiscrepancy at hcon
  push_neg at hcon
  obtain ⟨C, hC⟩ := hcon
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC 1 1 le_rfl le_rfl)
  obtain ⟨Hc, iN, iI, iC, ι, hadd, hnorm⟩ := exists_complexification 𝕜 H
  have hF : ∀ n : ℕ, 1 ≤ n → ‖ι (f n)‖ = 1 := fun n hn => by
    rw [hnorm]
    exact hf n hn
  have hdisc : ∀ n d : ℕ, 1 ≤ n → 1 ≤ d → ‖∑ j ∈ Finset.Icc 1 n, ι (f (j * d))‖ ≤ C := by
    intro n d hn hd
    have h : ∑ j ∈ Finset.Icc 1 n, ι (f (j * d)) = ι (∑ j ∈ Finset.Icc 1 n, f (j * d)) :=
      (map_sum (AddMonoidHom.mk' ι hadd) (fun j => f (j * d)) (Finset.Icc 1 n)).symm
    rw [h, hnorm]
    exact hC n d hn hd
  have hν : ∀ k : ℕ, ∃ ν : ProbabilityMeasure CMF, ∀ n : ℕ, 1 ≤ n → n ≤ k + 1 →
      (∫ g : CMF, cmfSumSq n g ∂(ν : Measure CMF)) ≤ (C + 1) ^ 2 := fun k =>
    finite_fourier_reduction C hC0 Hc (fun n => ι (f n)) hF hdisc (k + 1) (by omega)
  choose ν hν using hν
  obtain ⟨νlim, hlim⟩ := exists_limit_probabilityMeasure ((C + 1) ^ 2) ν (fun k => k + 1)
    (tendsto_add_atTop_nat 1) (fun k n h1 h2 => hν k n h1 h2)
  obtain ⟨n, hn, hlt⟩ := hmts CMF (νlim : Measure CMF) (fun g n => g.1 n)
    (fun n _ => measurable_cmfEval n) (fun g n hn => g.2.2.2 n hn)
    (Filter.Eventually.of_forall fun g => g.2.2.1) ((C + 1) ^ 2 + 1)
  have h2 : (∫ g : CMF, ‖∑ j ∈ Finset.Icc 1 n, g.1 j‖ ^ 2 ∂(νlim : Measure CMF))
      ≤ (C + 1) ^ 2 := hlim n hn
  linarith

end ErdosDiscrepancy.Impl.FourierReduction
