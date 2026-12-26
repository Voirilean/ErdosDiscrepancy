# M02D (`Prop24Statement`) — Paper-Aligned MRT/MR Decomposition Plan

## 1. Status of `Prop24Statement`

The earlier target issue documented in `docs/shared/notes/M02D-prop24-target-analysis.md`
was fixed by maintenance card `FIX_M02_LAE_STATEMENTS` (`notes/FIX_M02_LAE_STATEMENTS.tex`).
The current locked `Prop24Statement` in `src/ErdosDiscrepancy/Specs/LogAveragedElliott.lean`
has the paper-faithful quantifier order (`∀ δ > 0, ∃ H₀ ≥ 1, ∀ Hm ≥ H₀, ∀ Hp ≥ Hm, ∃ A₀ > 1, ...`),
matching eq. (2.6) of Terence Tao, *The logarithmically averaged Chowla and Elliott conjectures for
two-point correlations*, `arXiv:1509.05422v4` (PDF p. 13, `docs/shared/papers/Tao2015-LogAveragedElliott.pdf`).

## 2. Primary Literature Alignment

Because `Prop24Statement` assumes `g₁` is already **completely multiplicative** and unimodular,
we invoke the `d = 1` (completely multiplicative) case of Proposition 2.4 together with Lemma 2.2 of:

- **MRT**: K. Matomäki, M. Radziwiłł, T. Tao, *An averaged form of Chowla's conjecture*,
  `arXiv:1503.05121v3` (`docs/shared/papers/MatomakiRadziwillTao2015-AveragedChowla.pdf`).
- **MR**: K. Matomäki, M. Radziwiłł, *Multiplicative functions in short intervals*,
  `arXiv:1501.04585v4` (`docs/shared/papers/MatomakiRadziwill2015-MultiplicativeShortIntervals.pdf`).

## 3. Child Card DAG (`M02D1`–`M02D8` → `M02D`)

All child modules live in `src/ErdosDiscrepancy/Impl/LogAveragedElliott/ShortSumsAux/`.

| Card | Module | Paper Reference | Depends On | Role |
| --- | --- | --- | --- | --- |
| `M02D1` | `ShortSumsAux/Defs.lean` | MRT Def. 2.1 & App. A p. 21 | — | `mrtP`, `mrtQ`, `mrtJ`, `HasTypicalFactors`, `ValidIntervals`, `primeDist`, `dirPoly`, `dirPolyTypical`, `countPrimesIn` + elementary validity/factoring lemmas |
| `M02D2` | `ShortSumsAux/TypicalDensity.lean` | MRT Lemma 2.2 (pp. 8–9) | `M02D1` | Sieve upper bound `#{1 ≤ n ≤ X : n ∉ S} ≪ (log P₁ / log Q₁) X` |
| `M02D3` | `ShortSumsAux/MinorArc.lean` | MRT §3, Prop. 2.4 (`q > W`, `d = 1`, pp. 11–14) | `M02D1` | Ramaré identity (3.2) + Hölder + 4-prime sieve + Vinogradov lemma |
| `M02D4` | `ShortSumsAux/ParsevalBound.lean` | MR Lemma 14 (pp. 21–23) & MRT App. A p. 21 | `M02D1` | Complex-valued Parseval bound from `dirPoly` `L²` integrals to short-interval mean square |
| `M02D5` | `ShortSumsAux/LowFreqBound.lean` | MRT App. A, Lemmas A.6–A.8 & (A.7) (pp. 24–28) | `M02D1` | Pointwise bound on `T₀` (`|t - t₁| ≤ (log X)^{1/16}`) for completely multiplicative `f` |
| `M02D6` | `ShortSumsAux/HighFreqHalasz.lean` | MRT App. A, Lemmas A.4–A.5 (pp. 22–24) | `M02D1` | Distance lower bound & Ramaré-weighted Halász estimate on `T₁` at scale `X' ∈ [√X, X]` |
| `M02D7` | `ShortSumsAux/HighFreqMeanSquare.lean` | MR Prop. 1 (§§4–8) & MRT App. A p. 24 | `M02D1`, `M02D6` | Iterative Buchstab/Ramaré decomposition & large-value mean-square bound on `T₁` |
| `M02D8` | `ShortSumsAux/MajorArc.lean` | MRT App. A (Prop. A.3, Thm. A.2) & §4 (pp. 14–16) | `M02D1`, `M02D4`, `M02D5`, `M02D7` | Assemble Prop. A.3 → Thm. A.2 → Major arc (`1 ≤ q ≤ W`, `d = 1`) bound `≪ HX / W^{1/4}` |
| `M02D` | `ShortSums.lean` | Tao `arXiv:1509.05422v4` Prop. 2.4 (p. 13) | `M02D2`, `M02D3`, `M02D8` | Dirichlet approximation (`M02D3` / `M02D8`) + `M02D2` + dyadic averaging on `(max(x/ω, x^{e^{-A/10}}), x]` + trivial bound on `n ≤ x^{e^{-A/10}}` |

## 4. Key Subtlety Handled in Final Assembly (`M02D`)

In `Prop24Statement`, non-pretentiousness `pretentiousDist g₁ χ t x ≥ A` is given at scale `x`,
while `x / ω` may be as small as `log x`. In `M02D` (`ShortSums.lean`), split `logSupport x ω` at
`X_cut := x ^ exp(-A / 10)`:
1. For `n ≤ X_cut`: if `x/ω < X_cut` then `log ω ≥ (1 - exp(-A/10)) log x ≥ (1/2) log x`, so the trivial
   harmonic bound gives `≤ log X_cut + 1 ≤ 2 exp(-A/10) log ω + 1 ≤ (δ/4) log ω` for `A ≥ A₀(δ)`.
2. For `n > max(x/ω, X_cut)`: cover by `≤ 2 log ω` dyadic blocks `(X_k, 2 X_k]`. On each block,
   Mertens' second theorem gives `pretentiousDist g₁ χ t X_k ≥ A - 2(A/10 + O(1)) ≥ (4/5)A - O(1) ≥ 3 log W`,
   so `M02D2` + `M02D3` + `M02D8` yield `≪ (log log H / log H)` per block, summing to `≤ (δ/2) log ω`
   once `H ≥ H₀(δ)`.
