import Mathlib
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare.Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux.MontgomeryVaughan

/-!
# MR §4 Lemma 6: the continuous Dirichlet-polynomial mean square

`dirichlet_mean_value` proves `DirichletMeanValueStatement` by identifying the
Dirichlet polynomial `mrDirPoly` of `HighFreqMeanSquare/Defs.lean` with the
exponential sum appearing in the mainline Montgomery–Vaughan mean value theorem
`halaszMontgomeryVaughan`
(`UnitReductionAux/HalaszAux/MontgomeryVaughan.lean`, MR Lemma 6).
-/

noncomputable section

open scoped Classical BigOperators
open ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare

/-- Pointwise identification of `mrDirPoly` with the exponential sum in
`HalaszMontgomeryVaughanStatement`. -/
lemma mrDirPoly_eq_halaszSum (a : ℕ → ℂ) (N : ℕ) (t : ℝ) :
    mrDirPoly a N t =
      ∑ n ∈ Finset.Icc 1 N, a n *
        Complex.exp ((t : ℂ) * (Real.log (n : ℝ) : ℂ) * Complex.I) := rfl

/-- **MR Lemma 6 (mean value theorem for Dirichlet polynomials)**:
`∫_{-T}^{T} ‖∑_{n ≤ N} a_n n^{it}‖² dt ≪ (T + N) ∑_{n ≤ N} ‖a_n‖²`. -/
theorem dirichlet_mean_value : DirichletMeanValueStatement := by
  obtain ⟨C, hC, hbound⟩ := halaszMontgomeryVaughan
  refine ⟨C, hC, ?_⟩
  intro a N T hN hT
  simpa [mrDirPoly] using hbound a N T hN hT

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare
