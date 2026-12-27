# M02D6C2A2 — split plan: Ford growth bound and strip log bound for ζ

Parent statement (pinned, verbatim in `src/Targets/M02D6C2A2.lean`):

```lean
def VKZetaGrowthStatement : Prop :=
  ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
    ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re → s.re ≤ 1 → 3 ≤ |s.im| →
      ‖riemannZeta s‖ ≤
        A * |s.im| ^ (B * (1 - s.re) ^ ((3 : ℝ) / 2)) * (Real.log |s.im|) ^ ((2 : ℝ) / 3)

def VKZetaStripLogStatement : Prop :=
  ∃ A : ℝ, 0 < A ∧
    ∀ s : ℂ, 1 ≤ s.re → 3 ≤ |s.im| →
      ‖riemannZeta s‖ ≤ A * (Real.log |s.im|) ^ ((2 : ℝ) / 3)
```

Literature: Ford, *Vinogradov's integral and bounds for the Riemann zeta function*
(arXiv:1910.08209), Theorem 1, (7.1), Lemma 7.3; Ford, *Zero-free regions for the Riemann
zeta function* (arXiv:1910.08205), (1.2); Khale, arXiv:2210.06457, (2.4);
Leong, arXiv:2405.04869, Lemma 6 (strip bound).

The parent is split into the following single-sink DAG (namespace
`ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux`, directory
`src/ErdosDiscrepancy/Impl/LogAveragedElliott/ShortSumsAux/HighFreqAux/VKZeroFreeAux/GrowthBoundAux/`):

| code | file | statement | depends on |
| --- | --- | --- | --- |
| `M02D6C2A2A` | `ZetaTrunc.lean` | `ZetaTruncBoundStatement`: for `1/2 ≤ Re s ≤ 2`, `3 ≤ |Im s|`, `N = ⌊|Im s|⌋`, `‖ζ(s) − Σ_{n≤N} n^{-s}‖ ≤ C(|Im s|^{1−Re s} + 1)` | — |
| `M02D6C2A2B` | `DyadicExpSum.lean` | `DyadicWeightedBlockStatement`: for `2 ≤ N < R ≤ 2N`, `Re s > 0`, `N ≤ |Im s|`, `‖Σ_{N<n≤R} n^{-s}‖ ≤ C N^{1−Re s−1/(Dλ²)}` | `M02D6C2A1` |
| `M02D6C2A2C` | `CubicSum.lean` | `CubicExpSumStatement`: `Σ_{j<r} exp(a j log2 − (j log2)³/(D L²)) ≤ K L^{2/3} exp((2/3)√(D/3) a^{3/2} L)` | — |
| `M02D6C2A2D` | `FinalAssembly.lean` | verbatim copy of the parent statement (`VKZetaGrowthStatement ∧ VKZetaStripLogStatement`) | A, B, C |

## Proof outline

1. **Euler–Maclaurin truncation (A).** The dependency `.deps/selberg-sieve` contains a
   complete Euler–Maclaurin expansion of `(s−1)ζ(s)` in
   `.../SiegelWalfisz/LFunctionBounds/Main.lean` (section `RiemannZetaBound`, all `private`):
   with `zetaTerm s n = (s−1)(n+1)^{-s} + (n+2)^{1−s} − (n+1)^{1−s}`,
   `(s−1)ζ(s) = 1 + ∑' n, zetaTerm s n` for `Re s > 0`, and
   `‖zetaTerm s n‖ ≤ ‖s−1‖ ‖s‖ (n+1)^{-(Re s+1)}`. Hence for `N = ⌊|Im s|⌋`,
   `ζ(s) − Σ_{n≤N} n^{-s} = ((N+1)^{1−s} + Σ_{n≥N} zetaTerm s n)/(s−1)`,
   giving `O(|Im s|^{1−σ} + 1)`.
2. **Weighted dyadic blocks (B).** Take `u → 0⁺` in `VKExpSumStatement` (continuous finite
   sum) to get the `u = 0` exponential-sum bound. Then Abel summation with weights
   `w_n = n^{-σ}` gives `‖Σ_{N<n≤R} n^{-s}‖ ≤ N^{-σ} · C N^{1−1/(Dλ²)}`.
3. **Cubic exponential sum (C).** For `f(x) = a x − x³/(D L²)`, split on
   `a ≤ L^{-2/3}` (crude truncation at `X = √(2D)L^{2/3}` plus geometric tail) and
   `a ≥ L^{-2/3}` (quadratic decay around `x₀ = L√(aD/3)` and the Gaussian lattice bound
   `Σ_k e^{-κk²} = O(1/√κ)`), using `a^{-1/4} ≤ L^{1/6}`.
4. **Assembly (D).** Dyadic decomposition of `Σ_{n≤⌊t⌋} n^{-s}` with `t = |Im s|`,
   `L = log t ≥ 1`; the block sums equal `exp((1−σ)u_j − u_j³/(D L²))` with `u_j = j log 2`.
   - Growth: `1/2 ≤ σ ≤ 1`; enlarge `B` above `(2/3)√(D/3)` to absorb `t^{1−σ}`.
   - Strip: `σ ≥ 1`; for `1 ≤ σ ≤ 2` take `a = 0`, remainder `O(1)`; for `σ ≥ 2`,
     `‖ζ(σ+iτ)‖ ≤ Σ n^{-2} ≤ 2`.
