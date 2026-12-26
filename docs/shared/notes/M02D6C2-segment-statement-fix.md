# M02D6C2 / M02D6C3 statement fix: use the MRT (A.5) truncated prime segment

## The problem

The split that created `M02D6C2` fixed `PrimeExpSumStatement` as

```lean
∀ A η > 0, ∃ X₀, ∀ X ≥ X₀, ∀ τ, (log X)^20 ≤ |τ| ≤ A X →
  ‖∑_{2 ≤ p ≤ X} p^{-1+iτ}‖ ≤ η ∑_{2 ≤ p ≤ X} 1/p.
```

and `M02D6C3`'s `LargeShiftStatement` as the same cosine bound summed over
**all** primes `2 ≤ p ≤ X`.  This is stronger than the paper.

The paper route is:

* MRT, arXiv:1503.05121v3, Appendix A, (A.4)–(A.5): the cosine lower bound is
  summed over `Y < p ≤ X` where `Y = exp((log X)^{2/3+ε})`, and its RHS is
  `(1 - 2/π) log(log X / log Y) + O(1) = (1 - 2/π)(1/3 - ε) log log X + O(1)`.
* Tao, arXiv:1509.05363, proof of Lemma 4.1 (and MRT the same passage) invokes
  the Vinogradov–Korobov zero-free region only for prime sums over
  `exp((log X)^{2/3+ε}) < p ≤ X^δ` (equivalently over `exp((log Z)^θ) < p ≤ Z`
  with `θ > 2/3`).
* Matomäki–Radziwiłł, arXiv:1502.02374, Lemma 2, gives the contour-shift bound

  `∑_{P < p ≤ Q} p^{-1-it} ≪ log X / (1 + |t|) + (log X)^{-A}`

  for `exp((log X)^θ) ≤ P ≤ Q ≤ X`, `θ > 2/3`, `|t| ≤ X`, using the
  Vinogradov–Korobov zero-free region and `|log ζ| ≪ (log |t|)^{O(1)}` in that
  region (equivalently the log-derivative bound there).

Why the all-primes version is not available from Vinogradov–Korobov: after the
Perron/contour shift for the prime zeta function, the vertical integral at
`Re s = -δ` decays like `P^{-δ}` with `δ ≈ c/(log |τ|)^{2/3}`, so it only decays
when `log P ≫ (log |τ|)^{2/3}`.  For `P = 2` there is no decay; the residue at
the origin is `log ζ(1+iτ) - Q(1+iτ)` (`Q` the prime-power series, `O(1)`).
Bounding this by `o(log log X)` uniformly in `τ` is not a consequence of the
zero-free region: the standard bound is only `O(log log |τ|)` (and on RH even
`o(log log |τ|)` for the individual `|ζ(1+it)|` problem is delicate; cf. the
MathOverflow discussions 242945 and 247958).  The primes below
`exp((log X)^{2/3})` have total reciprocal mass `(2/3) log log X`, so they cannot
be discarded by a trivial estimate.  In the downstream application `M02D6C3`,
the Erdős–Turán step only needs the Fourier modes over the set
`S = {p prime : Y < p ≤ X}` of MRT (A.4), and the weights
`W = ∑_{p ∈ S} 1/p = (1/3 - ε) log log X + O(1)` (Mertens).

This is not a counterexample to the split stub: it is an over-strong statement
not supported by the cited papers or the pinned dependency, so a maintenance card
should replace the two stub definitions by the paper-faithful truncated versions.

## Corrected statements (keep names and namespace)

Both files live in namespace
`ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux`.

`src/ErdosDiscrepancy/Impl/LogAveragedElliott/ShortSumsAux/HighFreqAux/PrimeExpSum.lean`:

```lean
import Mathlib
import ErdosDiscrepancy.Specs.Statements

noncomputable section
open scoped BigOperators Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-- MRT (A.5), large-shift prime exponential sum input: for every fixed `2/3 < θ < 1`,
`A > 0` and `η > 0`, and all large `X`, every real `τ` with `(log X)^20 ≤ |τ| ≤ A X`
satisfies `‖∑_{exp((log X)^θ) < p ≤ X} p^{-1+iτ}‖ ≤ η ∑_{2 ≤ p ≤ X} 1/p`. -/
def PrimeExpSumStatement : Prop :=
  ∀ θ A η : ℝ, (2 / 3 : ℝ) < θ → θ < 1 → 0 < A → 0 < η →
    ∃ X₀ : ℝ, 1 < X₀ ∧
      ∀ X τ : ℝ, X₀ ≤ X →
        (Real.log X) ^ (20 : ℝ) ≤ |τ| → |τ| ≤ A * X →
        ‖∑ p ∈ (Finset.Ioc ⌊Real.exp ((Real.log X) ^ θ)⌋₊ ⌊X⌋₊).filter Nat.Prime,
            (p : ℂ) ^ (-(1 : ℂ) + (τ : ℂ) * Complex.I)‖
          ≤ η * ∑ p ∈ (Finset.Icc 2 ⌊X⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
```

`src/ErdosDiscrepancy/Impl/LogAveragedElliott/ShortSumsAux/HighFreqAux/Equidistribution.lean`:

```lean
import Mathlib
import ErdosDiscrepancy.Specs.Statements

noncomputable section
open scoped BigOperators Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-- MRT (A.5), large-shift case: for `(log X)^20 < |α| ≤ 2 X` and `0 < ε < 1/4`,
the weighted cosine lower bound on `Y < p ≤ X`, `Y = exp((log X)^(2/3+ε))`. -/
def LargeShiftStatement : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 4 →
    ∃ C X_min : ℝ, 0 < C ∧ 1 < X_min ∧
      ∀ X α : ℝ, X_min ≤ X →
        (Real.log X) ^ (20 : ℝ) < |α| → |α| ≤ 2 * X →
        (1 - 2 / Real.pi) *
            Real.log (Real.log X / (Real.log X) ^ ((2 / 3 : ℝ) + ε)) - C ≤
          ∑ p ∈ (Finset.Ioc ⌊Real.exp ((Real.log X) ^ ((2 / 3 : ℝ) + ε))⌋₊ ⌊X⌋₊).filter Nat.Prime,
            (1 - |Real.cos (α * Real.log (p : ℝ) / 2)|) / (p : ℝ)

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
```

These two files are intended to be **definition-only placeholders in mainline**
(no `sorry`, no theorems); the future `M02D6C2` card adds
`theorem prime_exp_sum_bound : PrimeExpSumStatement` to `PrimeExpSum.lean`, and the
future `M02D6C3` card adds
`theorem large_shift_equidistribution : LargeShiftStatement` to
`Equidistribution.lean`.

## Downstream check

* `M02D6C2`: VK zero-free region + log-derivative bound for `ζ` (can be split
  further into (a) VK zero-free region/log-deriv and (b) MR Lemma 2
  Perron/contour shift + Mertens) proves `PrimeExpSumStatement`.
* `M02D6C3`: apply `weighted_cosine_equidist` (M02D6C1) to
  `S = (Finset.Ioc ⌊Real.exp ((Real.log X) ^ ((2 / 3 : ℝ) + ε))⌋₊ ⌊X⌋₊).filter Nat.Prime`,
  `w p = 1/p`, `x p = α * Real.log p / 2`; the corrected `PrimeExpSumStatement`
  with `θ = 2/3 + ε`, `A = 2 H`, `η` small gives the Fourier-mode hypothesis
  (`|n α| ≥ |α| > (log X)^20`, `|n α| ≤ 2 H X`).  Mertens gives
  `W = (1/3 - ε) log log X + O(1)`.  The result implies
  `(1 - 2/π)(1/3 - ε') log log X - C ≥ (1/3 - 2/(3π) - ε/2) log log X`,
  enough for `M02D6D` (as recorded in its card).
