import Mathlib
import ErdosDiscrepancy.Specs.MajorArcAux
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.ParsevalAux.Core

/-!
# Shared intermediate statements for MRT §4 major-arc reduction (`M02D8C`)

These definitions decompose the proof of `MajorArcStatement` from `ThmA2Statement`
along MRT (arXiv:1503.05121v3), §4 equations (4.2)–(4.4):
- `DyadicBlockMeanSquareStatement`: the single dyadic block mean-square estimate
  obtained from Theorem A.2 after transferring the pretentious distance from `X`
  down to the block scale `X'` using Mertens' theorem;
- `ResidueBoundStatement`: the residue-class weighted short-sum estimate (4.3)
  obtained from the dyadic block estimate by Dirichlet-character expansion,
  change of variables, dyadic covering, and Cauchy–Schwarz.
-/

noncomputable section

open scoped BigOperators Classical
open MeasureTheory
open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Specs.LogAveragedElliott
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.Defs
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.ParsevalAux
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MajorArc

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MajorArc.MajorArcReduction

/-- The phase-twisted short sum over `S = majorS X H W` with arbitrary phase `β`
and interval length `h`: `∑_{x ≤ n ≤ x+h, n ∈ S} g(n) e(β n)`. -/
def majorPhaseSum (X H W : ℝ) (g : ℕ → ℂ) (β : ℝ) (h x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc (Nat.ceil x) ⌊x + h⌋₊,
    if majorS X H W n then g n * stdExp ((n : ℝ) * β) else 0

/-- Single dyadic-block mean-square estimate obtained from MRT Theorem A.2.

For every scale satisfying `MajorArcScales`, every primitive residue-class
character `χ (mod q₀)` with `q₀ ≤ q ≤ W`, and every dyadic block scale `X'`
with `√X ≤ X'` and `2 X' ≤ X`, the typical-factor sum twisted by `g χ`
has normalized mean square `O(W^{-5/2})` on `[X', 2 X']`, for every
short interval length `h' ∈ [Q₁, X']`. -/
def DyadicBlockMeanSquareStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (X H W : ℝ), MajorArcScales X H W → H ≤ X →
    ∀ (g : ℕ → ℂ), IsCompletelyMultiplicative g →
      (∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ 1) →
      MajorArcNonPretentious X W g →
    ∀ (q q₀ : ℕ) [NeZero q₀] (χ : DirichletCharacter ℂ q₀),
      1 ≤ q → (q : ℝ) ≤ W → q₀ ≤ q →
    ∀ (X' h' : ℝ), Real.sqrt X ≤ X' → 2 * X' ≤ X →
      majorQ1 H W ≤ h' → 1 ≤ h' → h' ≤ X' →
      (1 / X') * (∫ y in X'..(2 * X'),
        ‖shortAvg
          (fun n : ℕ => if 1 ≤ n ∧
            HasTypicalFactors
              (mrtP (majorP1 W) (majorQ1 H W))
              (mrtQ (majorP1 W) (majorQ1 H W))
              (majorJ X H W) n
            then g n * χ (n : ZMod q₀) else 0) h' y‖ ^ 2) ≤
        C / Real.rpow W (5 / 2 : ℝ)

/-- Residue-class weighted short-sum bound (MRT §4, equation (4.3), `d = 1`).

For every `1 ≤ q ≤ W` and `h ∈ [H/W², H]`,
`∫_0^{X-H} |∑_{x ≤ n ≤ x+h, n ∈ S} g(n) e((a/q)n)| dx ≪ q h X / W^{5/4}`. -/
def ResidueBoundStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (X H W : ℝ), MajorArcScales X H W → H ≤ X →
    ∀ (g : ℕ → ℂ), IsCompletelyMultiplicative g →
      (∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ 1) →
      MajorArcNonPretentious X W g →
    ∀ (a : ℤ) (q : ℕ), 1 ≤ q → (q : ℝ) ≤ W → Nat.Coprime a.natAbs q →
    ∀ (h : ℝ), H / (W ^ 2) ≤ h → h ≤ H →
      (∫ x in (0 : ℝ)..(X - H),
        ‖majorPhaseSum X H W g ((a : ℝ) / (q : ℝ)) h x‖) ≤
        C * (q : ℝ) * h * X / Real.rpow W (5 / 4 : ℝ)

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MajorArc.MajorArcReduction
