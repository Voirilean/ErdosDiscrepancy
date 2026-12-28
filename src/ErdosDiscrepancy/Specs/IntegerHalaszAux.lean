import Mathlib
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare.Defs

/-!
# Auxiliary statements for MR §4 Lemma 9 (Halász inequality for integers)

Immutable shared statement pins for the split of card `M02D7B2C`
(Matomäki–Radziwiłł, *Multiplicative functions in short intervals*,
arXiv:1501.04585v4, Lemma 9; Iwaniec–Kowalski, *Analytic Number Theory*,
Theorem 9.6).
-/

noncomputable section

open scoped BigOperators Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare

/-- The integer exponential sum `∑_{1 ≤ n ≤ N} n^{iθ}` (this is `mrDirPoly` for `a = 1`). -/
def intExpSum (N : ℕ) (θ : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N,
    Complex.exp ((θ : ℂ) * (Real.log (n : ℝ) : ℂ) * Complex.I)

/-- Van der Corput-type pointwise bound for integer exponential sums:
`‖∑_{n≤N} n^{iθ}‖ ≪ N/θ + √θ log(2θ)` for `θ ≥ 1`. -/
def IntegerExpSumVdCStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (N : ℕ) (θ : ℝ), 1 ≤ N → 1 ≤ θ →
      ‖intExpSum N θ‖ ≤ C * ((N : ℝ) / θ + Real.sqrt θ * Real.log (2 * θ))

/-- Blockwise van der Corput bound on half-dyadic blocks `(A, B]` with
`2A ≤ B ≤ 2A + 1`.  In the regime `2θ ≤ A` (slow phase) the bound is
first-derivative type `M/θ`; in the regime `A < 2θ` (fast phase) the bound
is second-derivative type `√M + √θ + √(M log(2M))`, where `M = B - A`. -/
def IntegerVdCBlockStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (θ : ℝ) (A B : ℕ), 1 ≤ θ → 1 ≤ A → 2 * A ≤ B → B ≤ 2 * A + 1 →
      ((2 * θ ≤ (A : ℝ)) →
          ‖∑ n ∈ Finset.Ioc A B,
              Complex.exp ((θ : ℂ) * (Real.log (n : ℝ) : ℂ) * Complex.I)‖ ≤
            C * (((B - A : ℕ) : ℝ) / θ)) ∧
      (((A : ℝ) < 2 * θ) →
          ‖∑ n ∈ Finset.Ioc A B,
              Complex.exp ((θ : ℂ) * (Real.log (n : ℝ) : ℂ) * Complex.I)‖ ≤
            C * (Real.sqrt (((B - A : ℕ) : ℝ)) + Real.sqrt θ +
              Real.sqrt (((B - A : ℕ) : ℝ) * Real.log (2 * ((B - A : ℕ) : ℝ)))))

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare
