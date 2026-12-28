import Mathlib
import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Specs.LogAveragedElliott
import ErdosDiscrepancy.Specs.MajorArcAux

/-!
# Assembly interface for Proposition 2.4 of `arXiv:1509.05422v4`

Tao, *The logarithmically averaged Chowla and Elliott conjectures for two-point
correlations*, Proposition 2.4 (PDF p. 13, eqs. (2.5)–(2.6)) gives

`∑_{x/ω<n≤x} (1/(Hn)) |∑_{j=1}^H g₁(n+j) e(jα)| ≤ (log log H)/(log H) · log ω`

uniformly in `α ∈ ℝ` and `H_− ≤ H ≤ H_+`, where the involved multiplicative function `g₁`
satisfies (2.3) at scale `A`.  This file splits the final assembly of the formal
statement `ErdosDiscrepancy.Specs.LogAveragedElliott.Prop24Statement` into three
independent `PROOF` obligations:

* `SingleBlockStatement`: the single-scale block estimate obtained from
  Matomäki–Radziwiłł–Tao, *An averaged form of Chowla's conjecture*
  (`arXiv:1503.05121v3`), Lemma 2.2 (formalized in `M02D2`), Proposition 2.4 for
  minor arcs (formalized in `M02D3`) and the major-arc estimate of §4 / Appendix A
  (formalized in `M02D8`), together with Dirichlet approximation and the typical
  factorization density of Lemma 2.2.
* `MertensTransferStatement`: transfer of non-pretentiousness (2.3) from scale `x`
  down to a dyadic block scale `Y ≤ 2x` with `log x ≤ exp(A/10) log Y`, losing at
  most `A/5 + O(1)`; proved from Mertens' second theorem for prime reciprocal sums.
* `AssemblyFromBlocksStatement`: the final dyadic assembly combining the two
  statements above to give `Prop24Statement`, splitting the logarithmic support at
  `X_cut = x^{exp(-A/10)}`.
-/

noncomputable section

open scoped BigOperators Classical
open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Specs.LogAveragedElliott
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MajorArc

namespace ErdosDiscrepancy.Specs.ShortSumsAssembly

/-- **Mertens transfer of non-pretentiousness.**

If `g` satisfies (2.3) at scale `A` and scale `x`, and `2 ≤ Y ≤ 2x` is a dyadic block
scale with `log x ≤ exp(A/10) · log Y` (i.e. `Y ≥ x^{exp(-A/10)}`), then the pretentious
distance at scale `Y` stays as large as `(4/5)A - C`, uniformly in `q ≤ W`, characters
`χ (mod q)` and `|t| ≤ Y`.  Consequently, whenever `3 log W ≤ (4/5)A - C` and `W ≤ A`,
one has `W ≤ exp(pretentiousDist g χ t Y / 3)` for all `q ≤ W`, `χ`, `|t| ≤ Y`, which
is exactly `MajorArcNonPretentious Y W g`.

The proof uses
`Selberg.mertens_prime_reciprocal_interval` (Mertens' second theorem in interval form)
and the elementary tail bound
`pretentiousDist g χ t x - pretentiousDist g χ t Y ≤ 2 ∑_{Y<p≤x} 1/p`,
together with monotonicity of `pretentiousDist` when `x ≤ Y`. -/
def MertensTransferStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (x Y A W : ℝ) (g : ℕ → ℂ),
      2 ≤ A → 2 ≤ x → 2 ≤ Y → Y ≤ 2 * x →
      1 ≤ Real.log Y →
      Real.log x ≤ Real.exp (A / 10) * Real.log Y →
      W ≤ A → 0 < W →
      3 * Real.log W ≤ (4 / 5) * A - C →
      (∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ 1) →
      (∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ A →
        ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ A * x →
          A ≤ pretentiousDist g χ t x) →
      MajorArcNonPretentious Y W g

/-- **Single-scale dyadic block estimate** (MRT Proposition 2.4 with `d = 1` and
Lemma 2.2 density input).

For all scales `Y`, natural `H`, and `W ≥ (log H)^5` satisfying `MajorArcScales Y H W`
(with `log H ≥ 16` and `log Y ≥ 64 (log H)^2`, and `Y ≥ Y₀` above a threshold depending
only on the density constant), if `g` is completely multiplicative, `|g| ≤ 1` and
satisfies `MajorArcNonPretentious Y W g`, then for every `α ∈ ℝ`,
`∑_{Y/2 < n ≤ Y} (1/(Hn)) |∑_{j=1}^H g(n+j) e(jα)| ≤ C (log log H)/(log H)`.

The proof uses Dirichlet approximation `Real.exists_rat_abs_sub_le_and_den_le` with
denominator bound `⌊H/W⌋` to split `α` into the major arc (`q ≤ W`) and the minor arc
(`W < q ≤ H/W`), then applies `MajorArcStatement` (M02D8) and `MinorArcStatement`
(M02D3, with `θ(x) = conj(S(x))/|S(x)|`), compares the unit-interval integral with the
discrete sum, and bounds the complement of the typical-factorization set by
`TypicalDensityStatement` (M02D2, with `P₁ = W^200`, `Q₁ = H/W^3`). -/
def SingleBlockStatement : Prop :=
  ∃ C Y₀ : ℝ, 0 < C ∧ 1 ≤ Y₀ ∧
    ∀ (Y : ℝ) (H : ℕ) (W : ℝ) (g : ℕ → ℂ),
      Y₀ ≤ Y →
      16 ≤ Real.log (H : ℝ) →
      64 * (Real.log (H : ℝ)) ^ 2 ≤ Real.log Y →
      MajorArcScales Y (H : ℝ) W →
      IsCompletelyMultiplicative g →
      (∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ 1) →
      MajorArcNonPretentious Y W g →
      ∀ α : ℝ,
        ∑ n ∈ Finset.Ioc ⌊Y / 2⌋₊ ⌊Y⌋₊,
            (1 / ((H : ℝ) * (n : ℝ))) *
              ‖∑ j ∈ Finset.Icc 1 H, g (n + j) * stdExp ((j : ℝ) * α)‖
          ≤ C * (Real.log (Real.log (H : ℝ)) / Real.log (H : ℝ))

/-- **Dyadic assembly of Proposition 2.4** (Tao, `arXiv:1509.05422v4`, eqs. (2.5)–(2.6)).

Assuming the single-block estimate and the Mertens transfer statement, the full
`Prop24Statement` follows: given `δ > 0`, choose `H₀` so that
`4 C_block (log log H)/(log H) ≤ δ/2` (and the scale inequalities hold), and then `A₀`
large compared to `H_+` and `δ`.  Split `logSupport x ω` at
`X_cut = x^{exp(-A/10)}`; the part `n ≤ X_cut` is bounded by the trivial harmonic
estimate `∑_{n≤X_cut} 1/n ≤ 1 + log X_cut` (which is `≤ (δ/4) log ω`), while the part
`n > max(x/ω, X_cut)` is covered by at most `2 + log₂ ω` dyadic blocks `(Y/2, Y]`.
The bounds `log x ≤ exp(A/10) log Y`, `Y ≥ x^{exp(-A/10)}` and the scale conditions of
`SingleBlockStatement` follow from `A ≥ A₀`; summing the block bounds gives at most
`(δ/2) log ω`. -/
def AssemblyFromBlocksStatement : Prop :=
  SingleBlockStatement → MertensTransferStatement → Prop24Statement

end ErdosDiscrepancy.Specs.ShortSumsAssembly
