import Mathlib
import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Specs.LogAveragedElliott
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.ParsevalAux.Core

/-!
# Major arc short exponential sum estimate: shared specification (card `M02D8`)

Pinned definitions and intermediate statements for the three-way split of `M02D8`
(Matomäki–Radziwiłł–Tao, *An averaged form of Chowla's conjecture*,
`arXiv:1503.05121v3`, Appendix A pp. 21–22 & §4 pp. 14–16, `d = 1`):
- `PropA3Statement`: MRT Proposition A.3 (full `[-T, T]` mean-square bound for `dirPolyTypical`);
- `ThmA2Statement`: MRT Theorem A.2 (short-interval mean-square bound via Parseval);
- `MajorArcStatement`: MRT §4 major-arc estimate `≪ HX / W^{1/4}` for `1 ≤ q ≤ W`,
  `|α - a/q| ≤ W / (qH)`.
-/

noncomputable section

open scoped BigOperators Classical
open MeasureTheory
open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Specs.LogAveragedElliott
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.Defs

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MajorArc

/-- `P₁ = W^{200}` of MRT (arXiv:1503.05121v3) Proposition 2.4. -/
def majorP1 (W : ℝ) : ℝ := W ^ (200 : ℕ)

/-- `Q₁ = H / W³` of MRT Proposition 2.4. -/
def majorQ1 (H W : ℝ) : ℝ := H / W ^ (3 : ℕ)

/-- The cutoff index `J` attached to `P₁ = W^{200}`, `Q₁ = H/W³`, `X₀ = √X`. -/
def majorJ (X H W : ℝ) : ℕ :=
  mrtJ (majorP1 W) (majorQ1 H W) (Real.sqrt X)

/-- The typical-factorization set `S = S_{P₁,Q₁,√X,X}` of MRT §§3–4. -/
def majorS (X H W : ℝ) (n : ℕ) : Prop :=
  1 ≤ n ∧ (n : ℝ) ≤ X ∧
    HasTypicalFactors (mrtP (majorP1 W) (majorQ1 H W))
      (mrtQ (majorP1 W) (majorQ1 H W)) (majorJ X H W) n

/-- The short sum `∑_{x ≤ n ≤ x+H} 1_S(n) g(n) e(αn)`. -/
def shortMajorSum (X H W : ℝ) (g : ℕ → ℂ) (α : ℝ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc (Nat.ceil x) ⌊x + H⌋₊,
    if majorS X H W n then g n * stdExp ((n : ℝ) * α) else 0

/-- The scale assumptions on `X, H, W` from MRT Proposition 2.4. -/
def MajorArcScales (X H W : ℝ) : Prop :=
  10 ≤ X ∧ 10 ≤ H ∧ 10 ≤ W ∧
    (Real.log H) ^ (5 : ℕ) ≤ W ∧
    W ≤ Real.rpow H (1 / 250 : ℝ) ∧
    W ≤ Real.rpow (Real.log X) (1 / 125 : ℝ)

/-- The non-pretentiousness hypothesis (2.3) with scale parameter `W`. -/
def MajorArcNonPretentious (X W : ℝ) (g : ℕ → ℂ) : Prop :=
  ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ W →
    ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ X →
      W ≤ Real.exp (pretentiousDist g χ t X / 3)

/-- The major-arc approximation data for `α`: `1 ≤ q ≤ W`, `(a, q) = 1`,
`|α - a/q| ≤ W / (qH)`. -/
def MajorArcApprox (H W α : ℝ) (a : ℤ) (q : ℕ) : Prop :=
  1 ≤ q ∧ (q : ℝ) ≤ W ∧
    Nat.Coprime a.natAbs q ∧
    |α - (a : ℝ) / (q : ℝ)| ≤ W / ((q : ℝ) * H)

/-- **MRT Proposition A.3** (`arXiv:1503.05121v3`, Appendix A, p. 22):
full mean-square bound on `[-T, T]` for `dirPolyTypical` for all `T ≥ 1`. -/
def PropA3Statement : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ η : ℝ, 0 < η → η < 1 / 6 →
      ∃ X_min : ℝ, 10 ≤ X_min ∧
        ∀ (X₀ X T M : ℝ) (P Q : ℕ → ℝ) (J : ℕ) (f : ℕ → ℂ),
          ValidIntervals η X₀ P Q J →
          Real.sqrt X ≤ X₀ → X₀ ≤ X → X_min ≤ X →
          1 ≤ T →
          IsCompletelyMultiplicative f →
          (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) →
          0 ≤ M →
          (∀ u : ℝ, |u| ≤ X → M ≤ primeDist f u X) →
          (∫ t in (-T)..T,
            ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2) ≤
            C * (Real.exp (-M) +
              (T / (X / Q 1) + 1) *
                (Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η) +
                  Real.log X ^ (-(1 / 50 : ℝ))))

/-- **MRT Theorem A.2** (`arXiv:1503.05121v3`, Appendix A, p. 21):
short-interval mean-square bound for `1_S(n) f(n)` on `[X, 2X]`. -/
def ThmA2Statement : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ η : ℝ, 0 < η → η < 1 / 6 →
      ∃ X_min : ℝ, 10 ≤ X_min ∧
        ∀ (X₀ X h M : ℝ) (P Q : ℕ → ℝ) (J : ℕ) (f : ℕ → ℂ),
          ValidIntervals η X₀ P Q J →
          Real.sqrt (2 * X) ≤ X₀ → X₀ ≤ X → X_min ≤ X →
          1 ≤ h → h ≤ X →
          IsCompletelyMultiplicative f →
          (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) →
          0 ≤ M →
          (∀ u : ℝ, |u| ≤ 2 * X → M ≤ primeDist f u X) →
          (1 / X) * (∫ x in X..(2 * X),
            ‖ParsevalAux.shortAvg
              (fun n => if 1 ≤ n ∧ HasTypicalFactors P Q J n then f n else 0) h x‖ ^ 2) ≤
            C * (Real.exp (-M) +
              (Q 1 / h + 1) *
                (Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η) +
                  Real.log X ^ (-(1 / 50 : ℝ))))

/-- **MRT §4 Major Arc Estimate** (`arXiv:1503.05121v3`, eq. (4.1), `d = 1`):
for `1 ≤ q ≤ W`, `(a, q) = 1`, `|α - a/q| ≤ W / (qH)`,
`∫_0^X ‖∑_{x ≤ n ≤ x+H, n ∈ S} g(n) e(nα)‖ dx ≤ C * (H * X / W^{1/4})`. -/
def MajorArcStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (X H W : ℝ), MajorArcScales X H W →
    ∀ (g : ℕ → ℂ), IsCompletelyMultiplicative g →
      (∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ 1) →
      MajorArcNonPretentious X W g →
    ∀ (α : ℝ) (a : ℤ) (q : ℕ), MajorArcApprox H W α a q →
      (∫ x in (0 : ℝ)..X, ‖shortMajorSum X H W g α x‖) ≤
        C * (H * X / Real.rpow W (1 / 4 : ℝ))

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MajorArc
