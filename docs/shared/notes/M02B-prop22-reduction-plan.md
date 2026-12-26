# Card `M02B` — Proposition 2.2 of arXiv:1509.05422v4: detailed reduction plan

This note records the proof plan behind the split of card `M02B`
(`ElliottCompletelyMultiplicativeStatement → ElliottUnitStatement`, i.e. Proposition 2.2 of
Terence Tao, *The logarithmically averaged Chowla and Elliott conjectures for two-point
correlations*, `arXiv:1509.05422v4`; PDF `docs/shared/papers/Tao2015-LogAveragedElliott.pdf`,
pp. 10–11).  It is meant for the solvers of the sub-cards `M02B1`–`M02B7`.

## 1. The mathematical difficulty not visible in the paper

The paper's proof of Proposition 2.2 decomposes **only** `g₁` (`g₁ = g̃₁ * h`) and then applies
"the hypothesis that Theorem 1.3 holds for completely multiplicative `g̃₁`" to
`∑_{d ≤ A₀} h(d) ∑_{x/ω<n≤x, d | a₁n+b₁} g̃₁((a₁n+b₁)/d) g₂(a₂n+b₂)/n`.
That is not literally possible, because the available hypothesis
(`ElliottCompletelyMultiplicativeStatement`) requires **both** functions of the pair to be
completely multiplicative, while `g₂` is only multiplicative.

Decomposing *both* functions at once creates a double divisor sum `∑_{d₁,d₂}` whose tail
`d₁ > A₀` or `d₂ > A₀` **cannot** be estimated by the crude "mass of an arithmetic progression"
bound: for large `d` the first term of the progression can sit at `n ≈ x/ω`, contributing
`1/n ≈ ω/x`, which is not `O((1/d) log ω)` and makes `∑_d |h(d)| · (that)` diverge.

The correct (and provable) arrangement is **two successive one-sided reductions**:

* `M02B6`: `ElliottCompletelyMultiplicativeStatement → MixedStatement`
  (i.e. `g₁` completely multiplicative, `g₂` multiplicative), obtained by factoring
  **only** `g₂ = cmExt g₂ * hFac g₂`; the tail is then a *single* divisor sum and converges.
* `M02B7`: `MixedStatement → ElliottUnitStatement`, obtained by factoring **only**
  `g₁ = cmExt g₁ * hFac g₁` and applying the mixed statement to the pair
  `(cmExt g₁, g₂)` at the scale `x/d`.

Both steps use the same change of variables `n = d m + r` (`M02B5`) and the same
mass/Euler-product bookkeeping (`M02B3`, `M02B4`).

## 2. The estimates

Write `c = a₁b₂ - a₂b₁ ≠ 0`, `h_i = hFac g_i`.

* **Mass of one progression** (`ap_mass`, `M02B4`). For `d > 2|b|` and `2|b| ≤ x`:
  `∑_{x/ω<n≤x, d | a n + b} 1/n ≤ (2a/d)(log ω + 5)`.
  Proof: put `m = (an+b)/d ≥ 1`, so `1/n = a/(dm-b) ≤ 2a/(dm)`; the `m`-range has ratio `≤ eω`.
* **Class count** (`class_count`, `M02B4`): `d | a r + b` cuts out at most `a` classes mod `d`.
* **Change of variables** (`class_bound`, `M02B5`): if the correlation bound holds at scale
  `Apre` with accuracy `ε`, then for a class `r` mod `D` (`r < D`, `r < x/ω`, `Apre ≤ ω`,
  `log Apre ≤ ε log ω`) and linear forms `(A,C,B,E)` with `AE - CB ≠ 0`,
  `‖∑_{n ≡ r (D)} g₁(A m + B) g₂(C m + E)/n‖ ≤ (1/D)(ε log ω) + 8`, where `m = (n-r)/D`.
  The scale `x` becomes `x/D`; the hypothesis is applied at `(x/D, min ω (x/D))`, and the case
  `x/D < Apre` is handled trivially (the `m`-range then has harmonic mass `≤ log Apre + 2`).
* **Euler product** (`euler_bound`, `M02B3`): `∑_{d ≤ N} |h d| / d^{2/3} ≤ C` for all `N`,
  whence `∑_{d > A₀} |h d| / d ≤ C A₀^{-1/3}`.

## 3. Bookkeeping (identical in `M02B6` and `M02B7`)

With `A₀ ≥ max(3, (8 a C/ε)³, 2|b|+1)` and `ε' = ε/(4 a A₀²)` (where `a, b` refer to the
function being factored):

* small divisors: `∑_{d ≤ A₀} |h d| · a · ((1/d) ε' log ω + 8) ≤ a A₀²(ε' log ω + 8) ≤ (ε/2) log ω`;
* large divisors: `∑_{d > A₀} |h d| (2a/d)(log ω + 5) ≤ 2 a C A₀^{-1/3}(log ω + 5) ≤ (ε/2) log ω`.

The final scale `A` is chosen **after** `A₀`: the `∃ A` of the hypothesis quantifier is
extracted with `Classical.choose` (it precedes the non-pretentiousness hypothesis, so there is
no circularity), and `A := max (A_hyp + 2(2 log A₀ + 1), exp(32 a A₀²/ε), A₀² + 1,
2(|b₁|+|b₂|+1) + 2, e^5)`.  The non-pretentiousness hypothesis is transported from scale `A`
to `A_hyp` and from `x` to `x/d` by `pretentious_shift` (`M02B4`), using
`pretentiousDist (cmExt g) = pretentiousDist g` (`M02B1`).

## 4. Sub-card DAG

| card | content | deps |
| --- | --- | --- |
| `M02B1` | `cmExt`, its complete multiplicativity, values at primes, unimodularity, pretentious distance | — |
| `M02B2` | `hFac` (Möbius factor), `g = cmExt g * hFac g`, `hFac g p = 0`, `|hFac g (p^j)| ≤ 2`, `|hFac g n| ≤ n`, multiplicativity | `M02B1` |
| `M02B3` | Euler product bound `∑_{d≤N} |hFac g d| d^{-2/3} ≤ C` | `M02B2` |
| `M02B4` | `harmonic_range`, `class_count`, `ap_mass`, `pretentious_shift` | — |
| `M02B5` | `class_bound`: change of variables `n = D m + r` in one residue class | `M02B4` |
| `M02B6` | `mixed_reduction : ElliottCompletelyMultiplicativeStatement → MixedStatement` | `M02B1`–`M02B5` |
| `M02B7` | `complete_mult_reduction_mixed : MixedStatement → ElliottUnitStatement` | `M02B1`–`M02B6` |

After all sub-cards are integrated, card `M02B` itself only has to define, in
`src/ErdosDiscrepancy/Impl/LogAveragedElliott/CompleteMultReduction.lean`,

```lean
def complete_mult_reduction :
    ElliottCompletelyMultiplicativeStatement → ElliottUnitStatement :=
  fun h => Main.complete_mult_reduction_mixed (MixedReduction.mixed_reduction h)
```

plus the note `notes/M02B.tex`.
