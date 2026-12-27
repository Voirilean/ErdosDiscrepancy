# `M02D6C2A1B` — further split: van der Corput derivative tests for `13/5 ≤ λ ≤ 87`

## 0. Authoritative statement (pinned, NOT to be changed)

In `src/ErdosDiscrepancy/Impl/LogAveragedElliott/ShortSumsAux/HighFreqAux/VKZeroFreeAux/ExpSumMidLambda.lean`
(namespace `ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux`):

```lean
def VKExpSumMidLambdaStatement : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (N : ℕ), 2 ≤ N → ∀ t : ℝ, (N : ℝ) ≤ t →
      Real.log t / Real.log N ≤ 87 →
      (13 : ℝ) / 5 ≤ Real.log t / Real.log N →
      ∀ (R : ℕ), N < R → R ≤ 2 * N → ∀ u : ℝ, 0 < u → u ≤ 1 →
        ‖∑ n ∈ Finset.Ioc N R,
            ((n : ℂ) + (u : ℂ)) ^ (-(t : ℂ) * Complex.I)‖
          ≤ C * (N : ℝ) ^ (1 - c)
```

This is the `λ ∈ [13/5, 87]` slice of Ford's Theorem 2
(K. Ford, *Vinogradov's integral and bounds for the Riemann zeta function*,
Proc. London Math. Soc. (3) 85 (2002), 565–633, arXiv:1910.08209;
`docs/shared/papers/Ford2002-VinogradovIntegralRiemannZeta.pdf`, Theorem 2 and §6).
Ford's Theorem 2 gives the explicit saving `1/(133.66 λ²) ≥ 1/(133.66·87²) > 0`
on this range.  The card description (`M02D6C2A1B`) explicitly recommends a
self-contained classical van der Corput proof and explicitly authorises
splitting it further.

## 1. Proof route (self-contained, classical van der Corput / Weyl differencing)

Write `e(x) = exp(2π i x)` and `f(x) = -(t/2π) log(x + u)`, so
`(n+u)^{-it} = e(f(n))`.  Put `λ = log t / log N` and
`r = ⌈λ⌉ ∈ {3, …, 87}` (for `N ≥ 2`, `t ≥ N` and `13/5 ≤ λ ≤ 87`), and
`δ = r + 1 - λ ∈ [1, 2)`.  The derivatives satisfy the exact formula

```lean
iteratedDeriv (j+1) (logPhase t u) x
  = - (t / (2 * Real.pi)) * (-1)^j * (j.factorial : ℝ) * (x + u) ^ (-(j+1 : ℝ))
```

so on `x ∈ [N, 3N]` (with `t = N^λ`),

```lean
(t / (2π)) * r! * (3N)^{-(r+1)}
  ≤ |iteratedDeriv (r+1) (logPhase t u) x|
  ≤ (t / (2π)) * r! * N^{-(r+1)}
  = (r! / (2π)) * N^{-δ}   (up to the factor 3^{-(r+1)} in the lower bound).
```

### 1.1 First derivative test (Kusmin–Landau) and one-step Weyl differencing

* **Kusmin–Landau** (`kusmin_landau`): if `g : ℝ → ℝ` is `C¹` on `[A, B]`,
  `|g'|` is monotone (either direction) on `[A, B]` and
  `ρ ≤ |g'(x)| ≤ 1/2` there, then
  `‖∑_{n ∈ (A, B]} e(g(n))‖ ≤ 16 / ρ`.
  Proof: write `δ_n = g(n+1) - g(n) ∈ [ρ, 1/2]` (monotone), and
  `e(g(n)) = (e(g(n+1)) - e(g(n))) / (e(δ_n) - 1)`.  Since
  `|e(δ) - 1| = 2 sin(πδ) ≥ 4δ` (`Real.mul_le_sin`), the sequence
  `w_n = 1/(e(δ_n) - 1)` has `|w_n| ≤ 1/(4ρ)` and total variation
  `≤ ∫_ρ^{1/2} (2π)/(4t)^2 dt = π/(8ρ)`; Abel summation gives the bound.
* **Weyl differencing** (`weyl_differencing`): for any `a : ℕ → ℂ` with
  `‖a n‖ ≤ 1` on `(A, B]`, `M = B - A`, `1 ≤ H ≤ M`,

  ```lean
  ‖∑_{n ∈ Ioc A B} a n‖² ≤
    (2 * M / H) * (M + 2 * ∑_{d=1}^{H-1}
      ‖∑_{n ∈ Ioc A (B-d)} a(n+d) * conj(a n)‖)
  ```

  Proof: `Y_n = ∑_{h=0}^{H-1} a_{n+h}` (extension by zero outside `(A,B]`);
  `H∑_{n} a_n = ∑_n Y_n`; Cauchy–Schwarz and expansion of
  `∑_n |Y_n|²` into diagonal `H M` plus off-diagonal `T_d`, then use `H ≤ M`.

### 1.2 Iterated differences and the log phase

With `Δ_h g(x) = g(x+h) - g(x)` and `iterDelta hs g` the `foldl` of `Δ` over
the list `hs`, one has
* `deriv (iterDelta hs g) x = iterDelta hs (deriv g) x`;
* generalized mean value theorem:
  `iterDelta hs g x = (∏ h∈hs, h) * iteratedDeriv hs.length g ξ`
  for some `ξ ∈ [x, x + ∑_{h∈hs} h]`.

For `logPhase t u x = -(t/(2π)) log(x+u)` all higher derivatives are
`const_j * (x+u)^{-j}` with alternating signs, and the absolute values of
`iterDelta hs (deriv (logPhase t u))` are non-increasing in `x` and keep the
constant sign `(-1)^{r+1}`.  Consequently (`logPhase_iterDelta_KLPhase`), for
`hs.length = r`, all `h ∈ hs` positive, `∑_{h∈hs} h ≤ N/2` and
`(∏ h∈hs, h) * (r!/(2π)) * N^{-δ} ≤ 1/2`,

```lean
KLPhase (iterDelta hs (logPhase t u)) N R
  ((∏ h∈hs, h) * (r! / (2π · 3^{r+1})) * N^{-δ})
```

where `KLPhase g A B ρ` packages: `0 < ρ`, `ContDiffOn ℝ 1 g [A,B]`,
`|deriv g|` monotone (either direction), and `ρ ≤ |deriv g x| ≤ 1/2` on
`[A,B]`.

### 1.3 Iterated Weyl estimate (`iterated_weyl_bound`)

Let `M = B - A`, `1 ≤ r, H`, `r H ≤ M/2`, and suppose for every list `hs` of
length `r` with entries in `[1, H]`,
`KLPhase (iterDelta hs f) A B ((∏ h∈hs, h) * ρ)`.
Let `S_hs = ∑_{n ∈ (A, B - ∑hs]} e(iterDelta hs f n)` and
`Z_j = ∑_{|hs|=j, 1≤h_i≤H} ‖S_hs‖`, `W_j = Z_j / H^j`.  Weyl differencing gives

```lean
‖S_hs‖² ≤ (2 M / H) * (M + 2 * ∑_{d=1}^{H-1} ‖S_{hs ++ [d]}‖)
```

(note `iterDelta (hs ++ [d]) f n = iterDelta hs f (n+d) - iterDelta hs f n`).
Summing with Cauchy–Schwarz over the `H^j` tuples of length `j` yields

```lean
W_j ≤ √2 * M / √H + 2 * √M * √W_{j+1}   (j < r).
```

The last level is bounded by Kusmin–Landau:
`W_r ≤ (16/ρ) * ((2 + log H)/H)^r`.
Unrolling the `r` square roots gives a bound of the form
`W_0 ≤ Σ_{l=0}^{r-1} A^{2^{-l}} B^{2(1-2^{-l})} + B^{2(1-2^{-r})} R^{2^{-r}}`
with `A = √2 M/√H`, `B = 2√M`, `R = (16/ρ)((2+log H)/H)^r`; after dropping
the harmless `√2/4 ≤ 2` factor this is the inequality in `IteratedWeylStatement`
(terms inflated by factors `2` for convenience):

```lean
‖∑_{n ∈ Ioc A B} e(f(n))‖ ≤
  8*r*M * (2/√H)^(1/2^{r-1})
  + 2*(4M)^(1 - 1/2^r) * ((16/ρ) * ((2 + log H)/H)^r)^(1/2^r)
```

### 1.4 Final choice of parameters (`13/5 ≤ λ ≤ 87`)

Take `r = ⌈λ⌉`, `δ = r+1-λ ∈ [1,2)`, `θ = δ/r ∈ [1/87, 2/3)`.  Let

```lean
U_r = r! / (2π),   L_r = r! / (2π · 3^{r+1}),
c_r = (1 / (2 U_r))^(1/r) / 2,
H = ⌊c_r * N^θ⌋.
```

Then for `N ≥ N₀(r)` one has `H ≥ 1`, `H^r ≤ c_r^r N^δ`, hence
`(∏ h) * U_r * N^{-δ} ≤ 1/2` for every tuple with entries `≤ H`; also
`r H ≤ M/2` whenever `M = R - N ≥ 2 r H`.
* If `M < 2 r H`, the trivial bound `|S| ≤ M ≤ 2 r c_r N^{2/3}` gives a saving
  `≥ 1/3`.
* If `M ≥ 2 r H`, apply `iterated_weyl_bound` with `ρ = L_r N^{-δ}`.
  The first term is
  `≤ C_r N * (2/√H)^{1/2^{r-1}} ≤ C'_r N^{1 - θ/2^r}`,
  with `θ/2^r ≥ 1/(87·2^87) ≥ 2^{-94}`.
  The second term is
  `≤ C''_r N^{1-2^{-r}} (log N)^{r/2^r} ≤ C'''_r N^{1 - 2^{-88}}`
  for `N` large (`r ≤ 87`), after using `H ≥ (c_r/2) N^θ` and the
  cancellation `N^δ / H^r ≈ N^0`.
* Small `N` (below `N₀ := max_{3 ≤ r ≤ 87} N₀(r)`) is absorbed into `C` by the
  trivial bound `|S| ≤ N ≤ N₀^c N^{1-c}`.

Thus any `c ≤ 2^{-95}` works (e.g. `c = 2^{-100}`), and the final statement is
`VKExpSumMidLambdaStatement`.

## 2. Split DAG (4 PROOF children)

All files live under
`src/ErdosDiscrepancy/Impl/LogAveragedElliott/ShortSumsAux/HighFreqAux/VKZeroFreeAux/ExpSumMidLambdaAux/`
(namespace `ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux`).

| child | file | statement | depends on |
| --- | --- | --- | --- |
| `M02D6C2A1BA` | `KusminLandau.lean` | `expPhase`, `delta`, `iterDelta`, `shiftProd`, `KLPhase`; `KusminLandauStatement ∧ WeylDifferencingStatement` | — |
| `M02D6C2A1BB` | `LogPhaseDiff.lean` | `logPhase`, `LogPhaseDerivLower/Upper`; `LogPhaseKLStatement` (`logPhase_iterDelta_KLPhase`) | `BA` |
| `M02D6C2A1BC` | `IteratedWeyl.lean` | `IteratedWeylStatement` (`iterated_weyl_bound`) | `BA` |
| `M02D6C2A1BD` | `FinalAssembly.lean` | `VKExpSumMidLambdaStatement` (verbatim card statement) and `vk_exp_sum_mid_lambda_aux` | `BA`, `BB`, `BC` |

`M02D6C2A1BD` is the sink; `rewireParentDependsOn = ["M02D6C2A1BD"]`.
After all children finish, the parent `M02D6C2A1B` only writes
`ExpSumMidLambda.lean`:

```lean
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumMidLambdaAux.FinalAssembly

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

theorem vk_exp_sum_mid_lambda : VKExpSumMidLambdaStatement :=
  vk_exp_sum_mid_lambda_aux

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
```

(so `VKExpSumMidLambdaStatement` must be defined in `FinalAssembly.lean`, not
redefined in `ExpSumMidLambda.lean`).

## 3. References

* K. Ford, *Vinogradov's integral and bounds for the Riemann zeta function*,
  Proc. London Math. Soc. (3) 85 (2002), 565–633, arXiv:1910.08209,
  `docs/shared/papers/Ford2002-VinogradovIntegralRiemannZeta.pdf`:
  Theorem 2 (the target bound), §6 (Weyl shifting, Lemmas 6.1–6.2).
* H. L. Montgomery, *Ten Lectures on the Interface between Analytic Number
  Theory and Harmonic Analysis*, AMS 1994, Ch. 8 (Kusmin–Landau first
  derivative test and Weyl differencing); standard van der Corput derivative
  tests.
* H. Iwaniec, E. Kowalski, *Analytic Number Theory*, AMS 2004, Ch. 8
  (exponential sum estimates via van der Corput's method).

The route is the one explicitly recommended in the card description of
`M02D6C2A1B`; no statement is strengthened relative to Ford's Theorem 2.
