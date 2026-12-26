# M02D5D sub-DAG: Granville–Harper–Soundararajan Proposition 2.1 (κ = 1)

Design note for the children of card `M02D5D`
(`src/ErdosDiscrepancy/Impl/LogAveragedElliott/ShortSumsAux/LowFreqBound/HalaszProp.lean`).

## 1. Source

A. Granville, A. J. Harper, K. Soundararajan, *A new proof of Halász's theorem, and its
consequences*, arXiv:1706.03749, §2, pp. 7–11:
Proposition 2.1, (2.1)–(2.2), Lemmas 2.2–2.5, equations (2.3)–(2.6).
PDF: `docs/shared/papers/GranvilleHarperSoundararajan2019-Halasz.pdf`
(pages 7–11 of the PDF).  Statement pin: `docs/shared/notes/statement-pins/M02D5.md`.

We formalize the specialization fixed by card `M02D5D`:
`f : ℕ → ℂ` **completely multiplicative** with `‖f n‖ ≤ 1` for all `n ≥ 1`
(hence `f ∈ C(1)`: `|Λ_f(n)| ≤ Λ(n)`), `κ = 1`.
In this case (2.2) becomes

```
∑_{n ≤ x} f(n) + O( x (log y) / log x + x (log x) / T ).
```

## 2. Setup (paper p. 7)

For a real parameter `y ≥ 10`:

* `s(p^k) = f(p)^k` if `p ≤ y`, `0` if `p > y`;  `s` is completely multiplicative.
* `ℓ(p^k) = 0` if `p ≤ y`, `f(p)^k` if `p > y`;  `ℓ` is completely multiplicative.
* `f = s * ℓ` (Dirichlet convolution): every `n ≥ 1` factors uniquely as `n = m k` with `m`
  `y`-smooth (`all primes ≤ y`) and `k` `y`-rough (`all primes > y`), and
  `f(n) = s(m) ℓ(k)`.
* `S(s) = ∑ s(n) n^{-s} = ∏_{p ≤ y} (1 - f(p) p^{-s})^{-1}` (analytic, nonvanishing for `Re s > 0`).
* `L(s) = ∑ ℓ(n) n^{-s} = ∑_{p(n) > y} f(n) n^{-s}` (absolutely convergent for `Re s > 1`).
* `-L'/L(s) = ∑_{n ≥ 1} Λ_ℓ(n) n^{-s}` with `Λ_ℓ(p^k) = f(p)^k log p` for `p > y` and
  `Λ_ℓ(n) = 0` otherwise; `|Λ_ℓ(n)| ≤ Λ(n)`.
* `M_{y,x}(s) = ∑_{y < m < x/y} Λ_ℓ(m) m^{-s}`.

## 3. The paper's statements in our specialization

### Proposition 2.1 (2.1)–(2.2), pp. 7

Let `10 ≤ y ≤ √x` (i.e. `y^2 ≤ x`), `η = 1/log y`, `c₀ = 1 + 1/log x`, `1 ≤ T ≤ x^{9/10}`.
Then

```
(1/(π i)) ∫_0^η ∫_0^η ∫_{c₀-iT}^{c₀+iT}
   S(s-α-β) L(s+β) M(s-β) M(s+β) x^{s-α-β}/(s-α-β) ds dβ dα
 = ∑_{n ≤ x} f(n) + O( x log y / log x + x log x / T ).
```

The normalisation `1/(π i)` (not `1/(2π i)`) matches the paper: (2.1) is obtained from (2.3)
by the substitution `β ↦ 2β`, which produces the factor `2`.

### Lemma 2.2, (2.3)–(2.4), pp. 8–9

For `10 ≤ y`, `x > 2` non-integer, `c > 1`, `η = 1/log y`:

```
(1/(2π i)) ∫_0^η ∫_0^{2η} ∫_{c-i∞}^{c+i∞}
   S(s) L(s+α+β) (L'/L)(s+α) (L'/L)(s+α+β) x^s/s ds dβ dα
 = ∑_{n ≤ x} f(n)
   - ∑_{m n ≤ x} s(m) ℓ(n) / n^η
   - ∫_0^η ∑_{m k n ≤ x} s(m) Λ_ℓ(k) ℓ(n) / (k^α n^{2η+α}) dα .
```

(The `ds` integral is the symmetric improper integral `lim_{U→∞} ∫_{-U}^{U} F(c+it) i dt`.)
On `Re s = c > 1` the two `L'/L` series can equivalently be replaced by the finite sums
`M_{y,x}(s+α)`, `M_{y,x}(s+α+β)`: by Perron's formula the `s`-integral is a sum over
`a b c d ≤ x`, and since `c, d` in the support of `Λ_ℓ` satisfy `c, d > y`, all of
`a, b, c, d` are `< x/y`.  (Paper p. 9, lines after (2.6).)  Both forms are stated.

### Lemma 2.3 (Shiu's Brun–Titchmarsh inequality), p. 9

The paper only uses Shiu's theorem [Shiu 1980, Theorem 1] in the special case `q = 1`,
`z = x` (full interval).  The following specialisation suffices: there is an absolute
`C > 0` such that for every **completely multiplicative** `g : ℕ → ℝ` with
`0 ≤ g n ≤ 1` for all `n ≥ 1` and every `x ≥ 2`,

```
∑_{n ≤ x} g(n) ≤ C * (x / log x) * exp( ∑_{p ≤ x} g(p) / p ).
```

This is the `κ = 1` case of Shiu's theorem (`|Λ_g(n)| ≤ Λ(n)`); the constant is absolute.

### Lemma 2.4, p. 9

For `10 ≤ y`, `y² ≤ x`:

```
∑_{m n ≤ x} |s(m)| |ℓ(n)| / n^η
  + ∫_0^η ∑_{m k n ≤ x} |s(m)| |Λ_ℓ(k)| |ℓ(n)| / (k^α n^{2η+α}) dα
  ≤ C * x * log y / log x .
```

Proof (paper): for the first sum write it as `∑_{N ≤ x} g₁(N)` with
`g₁(p) = |f(p)| min(1, p^{-η})` (completely multiplicative, 0 ≤ g₁ ≤ 1) and apply
Lemma 2.3; then `∑_{p ≤ x} g₁(p)/p = ∑_{p ≤ y} |f(p)|/p + ∑_{y < p ≤ x} |f(p)|/p^{1+η}
≪ log log y + O(1)`, whose exponential is `≪ log y`.  For the second sum use
`∑_{k ≤ K} Λ(k)/k^α ≪ K^{1-α}` (from `ψ(x) ≪ x`) and Euler-product bounds
`∏_{p ≤ y} (1 - p^{-(1-α)})^{-1} ≪ log y`, `∏_{p > y} (1 - p^{-1-2η})^{-1} ≪ 1`
for `0 < α ≤ η = 1/log y`; then `∫_0^η x^{1-α} log y dα ≤ x log y / log x`.

### Lemma 2.5, p. 10 (and (2.6))

For `x^{9/10} ≥ T ≥ 1` and `U ≥ T`, the part of the (2.5) integral

```
(1/(2π i)) ∫_0^η ∫_0^{2η} ∫_{T ≤ |t| ≤ U}
   S(s-α-β/2) L(s+β/2) M(s-β/2) M(s+β/2)
      x^{s-α-β/2}/(s-α-β/2) ds dβ dα        (Re s = c₀)
```

is bounded by `C * x * log x / T` uniformly in `U ≥ T`.
Proof: quantitative Perron error sum (see `M02D5D3`), then split `N = k₁ k₂ m n` into
`N ≤ x/2`, `N > 3x/2` (bounded using (2.6) and the Euler-product bound `log y`) and
`x/2 ≤ N ≤ 3x/2` (divisor bounds, for `κ = 1` the trivial count plus the short-interval
divisor bound `Selberg.ShortDivisor.zeta_pow_short_interval` with `K = 1` or `2`).
Equation (2.6): for `0 < |λ| ≤ 1`,

```
∑_{y < m < x/y} Λ(m) / m^{1-λ}
   ≪ (x/y)^{max(λ,0)} min( 1/|λ|, log x ),
```

proved by partial summation from the Chebyshev bound `ψ(x) ≪ x`
(available as `Selberg.chebyshev_psi_linear_bound` in
`SelbergSieve.Impl.GreenTao.ChenCount.TripleAmbient.PNT.Chebyshev`, and via
`ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux.PNTError`).

## 4. The child cards

All children live in the namespace
`ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound`
and in the directory
`src/ErdosDiscrepancy/Impl/LogAveragedElliott/ShortSumsAux/LowFreqBound/HalaszProp/`.

A verified draft of all definitions and `*Statement` propositions of `Defs.lean`
(compiles in Lean 4.16 with this project's imports, no `sorry`) is stored at
`docs/shared/notes/M02D5D/Defs-draft.lean`.  **M02D5D1 must use these names and these
definitions verbatim** (up to cosmetic rewriting) so that the sibling cards can rely on
them.

| Code | File | Depends on | Role |
| --- | --- | --- | --- |
| M02D5D1 | `HalaszProp/Defs.lean` | — | definitions, all `*Statement` Props, elementary lemmas (`GHSDefsStatement`) |
| M02D5D2 | `HalaszProp/Shiu.lean` | M02D5D1 | `ghsShiu : GHSShiuStatement` (Lemma 2.3, `q=1, κ=1`) |
| M02D5D3 | `HalaszProp/Perron.lean` | — | `ghsQuantitativePerron : GHSQuantitativePerronStatement` |
| M02D5D4 | `HalaszProp/Lemma22.lean` | M02D5D1, M02D5D3 | `ghsLemma22 : GHSLemma22Statement`, `ghsLemma22_trunc : GHSLemma22TruncStatement` |
| M02D5D5 | `HalaszProp/ErrorBound.lean` | M02D5D1, M02D5D2 | `ghsLemma24 : GHSLemma24Statement` |
| M02D5D6 | `HalaszProp/Truncation.lean` | M02D5D1, M02D5D3 | `ghsLemma25 : GHSLemma25Statement`, `ghsEq26 : GHSEq26Statement` |
| M02D5D7 | `HalaszProp/Main.lean` | M02D5D1, M02D5D3, M02D5D4, M02D5D5, M02D5D6 | `ghsMain : GHSProp21Statement` (assembly) |
| M02D5D | `HalaszProp.lean` | M02D5D7 | wrapper: `theorem ghsProp21 : GHSProp21Statement := ghsMain` |

`GHSProp21Statement` and all the other `*Statement` Props are **defined in
`HalaszProp/Defs.lean`** (card M02D5D1), see the draft.  Do not redefine them elsewhere.

### M02D5D1 (`HalaszProp/Defs.lean`)

Use exactly the declarations of `docs/shared/notes/M02D5D/Defs-draft.lean`:
`yRough`, `ghsSmall`, `ghsLarge`, `lambdaEll`, `ghsS`, `ghsL`, `ghsLambdaSum`,
`ghsIntegrand`, `ghsTripleIntegral`, `ghsTermA`, `ghsTermB`, `ghsIntegrand23`,
`ghsInt23`, `ghsIntegrand23Trunc`, `ghsInt23Trunc`, `ghsIntegrand25`, `ghsTail25`,
and the Props `GHSProp21Statement`, `GHSLemma22Statement`, `GHSLemma22TruncStatement`,
`GHSShiuStatement`, `GHSLemma24Statement`, `GHSLemma25Statement`, `GHSEq26Statement`,
`GHSDefsStatement`.

Prove `ghsDefs : GHSDefsStatement`, i.e. the six elementary groups of facts:
1. `ghsSmall` and `ghsLarge` are completely multiplicative, with value `1` at `1`;
2. convolution identity `f n = ∑_{d | n} ghsSmall y f d * ghsLarge y f (n / d)` for `n ≥ 1`
   (unique `y`-smooth / `y`-rough decomposition);
3. `lambdaEll y f (p^k) = if y < p then f p ^ k * log p else 0` for `p` prime, `k ≥ 1`;
4. `‖lambdaEll y f n‖ ≤ vonMangoldt n` for completely multiplicative 1-bounded `f`;
5. for `1 < Re s`: `HasSum (fun n => ghsLarge y f n * n^{-s}) (ghsL y f s)` and
   `HasDerivAt (ghsL y f) (ghsL y f s * ∑' n, (-lambdaEll y f n) * n^{-s}) s`
   (termwise differentiation of the absolutely convergent Dirichlet series; `-L'/L = ∑ Λ_ℓ n^{-s}`);
6. for `0 < Re s`: `ghsS y f s ≠ 0` and `HasSum (fun n => ghsSmall y f n * n^{-s}) (ghsS y f s)`
   (finite Euler product of the `y`-smooth series).

Target: `verify_m02d5d1 : GHSDefsStatement := ghsDefs`.

### M02D5D2 (`HalaszProp/Shiu.lean`)

Implement `ghsShiu : GHSShiuStatement` (definition in `Defs.lean`).
This is the `q = 1`, `z = x`, `κ = 1`, completely multiplicative case of Shiu's
Brun–Titchmarsh inequality (GHS Lemma 2.3), a theorem of P. Shiu, *A Brun–Titchmarsh
inequality for multiplicative functions*, J. London Math. Soc. (2) 22 (1980), 1–9.
Known proof routes: Selberg sieve upper bound (the upstream `SelbergSieve` project has
sieve machinery, e.g. `SelbergSieve.Impl.GreenTao.ChenCount.SiftedLower.LinearSieve.*`),
or the elementary q=1 argument from Shiu's paper.  The statement is only needed for
completely multiplicative `0 ≤ g ≤ 1`; small `x` is absorbed in `C`.

Target: `verify_m02d5d2 : GHSShiuStatement := ghsShiu`.

### M02D5D3 (`HalaszProp/Perron.lean`)

This card is self-contained (no dependency on `Defs.lean`): define, in the namespace
`...LowFreqBound`, `ghsDirSeries (a : ℕ → ℂ) (s : ℂ) : ℂ := ∑' n, a n * (n : ℂ) ^ (-s)`
and `GHSQuantitativePerronStatement : Prop`, and prove
`ghsQuantitativePerron : GHSQuantitativePerronStatement`.
The statement: for `a : ℕ → ℂ`, `0 < c`, `x > 1` non-integer, `T > 0`, and
`Summable (fun n => ‖a n‖ * n^{-c})`, one has
```
‖ (1/(2π i)) ∫_{c-iT}^{c+iT} (∑ a_n n^{-s}) x^s/s ds - ∑_{n ≤ x} a_n ‖
  ≤ C * ∑_n ‖a n‖ (x/n)^c min(1, 1/(T |log(x/n)|))
```
and the `T → ∞` limit equals `∑_{n ≤ x} a_n`.

Tools already in the mainline / upstream:
* `Selberg.perron_kernel_bound` and `Selberg.perron_kernel_at_one`
  (`SelbergSieve.Impl.GreenTao.ChenCount.SiftedLower.BFI.BombieriVinogradov.SiegelWalfisz.Perron.Kernel`
  and `...Perron.KernelAtOne`) give exactly the kernel bound
  `‖(1/(2π))∫_{-T}^T y^{c+it}/(c+it) dt - 1_{y>1}‖ ≤ C y^c min(1, 1/(T|log y|))`;
* `ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.ParsevalAux.Core` has related
  Perron definitions (`perronJ_bound`, `perronIntegral`);
* the upstream `...SiegelWalfisz.Perron.Main` (`PerronAux.main_general`) shows how to
  interchange the sum and integral and to handle the term `n = x`.

Target: `verify_m02d5d3 : GHSQuantitativePerronStatement := ghsQuantitativePerron`.

### M02D5D4 (`HalaszProp/Lemma22.lean`)

Prove `ghsLemma22 : GHSLemma22Statement` (the paper's (2.3)=(2.4), full `L'/L` series)
and `ghsLemma22_trunc : GHSLemma22TruncStatement` (same identity with the finite sums
`ghsLambdaSum = M_{y,x}`, which is what the assembly uses).  Both are defined in
`Defs.lean`.

Route (paper pp. 8–9):
* integrate `L(s+α+β)(L'/L)(s+α+β)` over `β ∈ [0, 2η]` to get
  `L(s+α+2η) - L(s+α)` (fundamental theorem of calculus for `L` along the line),
* in the first term expand `(L'/L)(s+α) = -∑ Λ_ℓ(k) k^{-s-α}` and apply Perron
  (M02D5D3 at `T → ∞`) to get `-∫_0^η ∑_{mkn ≤ x} ...`;
* in the second term use `(L'/L)(s+α) L(s+α) = ∂_α L(s+α)` and integrate over `α` to get
  `L(s) - L(s+η)`, then Perron for `S(s)L(s) - S(s)L(s+η)`;
* justify the interchange of the `s`-integral with the `β`/`α`-integrals and the
  summations (absolute convergence on `Re s = c > 1`).
* The truncated form `GHSLemma22TruncStatement` follows from the full form by the
  Perron coefficient argument of paper p. 9: expanding all four Dirichlet series, Perron
  gives a sum over `a b c d ≤ x`; since `Λ_ℓ` is supported on `y`-rough numbers, `c,d > y`,
  so `a,b,c,d < x/y` and the terms with `c ≥ x/y` or `d ≥ x/y` never occur.

Target:
```
theorem verify_m02d5d4 :
    GHSLemma22Statement ∧ GHSLemma22TruncStatement :=
  ⟨ghsLemma22, ghsLemma22_trunc⟩
```

### M02D5D5 (`HalaszProp/ErrorBound.lean`)

Prove `ghsLemma24 : GHSLemma24Statement` (GHS Lemma 2.4, `κ = 1`).  Uses
`ghsShiu` (M02D5D2), Chebyshev `ψ(x) ≪ x`, Euler products.
Target: `verify_m02d5d5 : GHSLemma24Statement := ghsLemma24`.

### M02D5D6 (`HalaszProp/Truncation.lean`)

Prove `ghsLemma25 : GHSLemma25Statement` (GHS Lemma 2.5 as a uniform bound over
`T ≤ U`) and `ghsEq26 : GHSEq26Statement` (equation (2.6)).  Uses
`ghsQuantitativePerron` (M02D5D3), `Selberg.chebyshev_psi_linear_bound`, and
`Selberg.ShortDivisor.zeta_pow_short_interval` (module
`SelbergSieve.Impl.GreenTao.ChenCount.SiftedLower.BFI.ShortDivisor.ZetaShortInterval.Main`).
Target:
```
theorem verify_m02d5d6 :
    GHSLemma25Statement ∧ GHSEq26Statement :=
  ⟨ghsLemma25, ghsEq26⟩
```

### M02D5D7 (`HalaszProp/Main.lean`)

Prove `ghsMain : GHSProp21Statement`.  Route:
1. For `x > 2` non-integer, apply `ghsLemma22_trunc` with `c = 2` (any `c > 1`) to get
   `∑_{n ≤ x} f n - ghsTermA - ghsTermB`.
2. Contour shift (elementary complex analysis, paper §2.2): for fixed `α, β ∈ [0,η]` put
   `G(α,β,s) = S(s) L(s+α+β) M(s+α) M(s+α+β) x^s / s`, analytic in the strip
   `Re s ∈ [c₀ - α - β/2, 2]` (note `c₀ - α - β/2 ≥ 1 - 3/(2 log 10) > 0` and
   `Re(s+α+β) ≥ c₀ + α/2 + β/2 > 1`), with `G = O(1/|Im s|)` uniformly in the strip.
   Cauchy's theorem + vanishing of the horizontal integrals as `|Im s| → ∞` gives equality
   of the improper vertical integrals on `Re s = 2` and `Re s = c₀ - α - β/2`.
3. Substitute `w = s + α + β/2`; the integral becomes the `(2.5)` integral on `Re w = c₀`
   with `α ∈ [0,η]`, `β ∈ [0,2η]`, i.e. `ghsIntegrand25`.
4. Split `(2.5)_{∞} = (2.5)_{T} + tail`; `ghsLemma25` bounds the tail by `C x log x / T`
   (the improper tail is the limit of `ghsTail25 y x T U`; the uniform bound passes to the
   limit).
5. Substitute `β = 2β'` (`dβ = 2 dβ'`, `β' ∈ [0,η]`): then `β/2 = β'` and
   `(1/(2π i)) ∫_0^η ∫_0^{2η} = (1/(2π i)) · 2 ∫_0^η ∫_0^η = (1/(π i)) ∫_0^η ∫_0^η`,
   which identifies the result with `ghsTripleIntegral y x T f`
   (defined with `1/(π i)` and `α, β' ∈ [0,η]`).
6. Bound `‖ghsTermA‖ + ‖ghsTermB‖ ≤ C x log y / log x` by `ghsLemma24` (`y^2 ≤ x`).
7. Integer `x`: pass to the limit `x' ↓ x` through non-integer `x'`; both
   `ghsTripleIntegral` and `∑_{n ≤ ⌊x⌋} f n` are continuous from the right except for
   the finite set of jumps where `x/y ∈ ℕ`; each such jump is bounded by
   `O(√x (log x)^2) ≪ x log y / log x` (using `y ≤ √x` and `|Λ_ℓ(p^k)| ≤ log x`).
   (Any other route proving the statement for all real `x ≥ 100` is fine.)

Target: `verify_m02d5d7 : GHSProp21Statement := ghsMain`.

### Parent M02D5D (`HalaszProp.lean`)

```lean
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound.HalaszProp.Main

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound

theorem ghsProp21 : GHSProp21Statement := ghsMain

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound
```

## 5. Constraints

* Never `import Targets` / `Targets.*` from `Specs/` or `Impl/`.
* No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`.
* `GHSProp21Statement` must keep exactly the form of the draft (universal constant `C`
  independent of `f, y, x, T`; error `C * (x log y / log x + x log x / T)`).
