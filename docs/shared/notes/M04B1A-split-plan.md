# M04B1A — split plan: the `λ ≥ 220` exponential-sum bound in the BorweinChoiCoons tree

Written by session `a818b6ec-a9db-45eb-aa8f-1b9ff42b2226` when splitting card `M04B1A`.
Parent statement is pinned verbatim in `src/Targets/M04B1A.lean` (NOT to be changed):

```lean
theorem verify_m04b1a : VKExpSumLargeLambdaStatement := vk_exp_sum_large_lambda
```

with `open ErdosDiscrepancy.Impl.BorweinChoiCoons.PrimeSums` and the statement (see
`docs/shared/notes/M04B1-split-plan.md` §2):

```lean
def VKExpSumLargeLambdaStatement : Prop :=
  ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
    ∀ (N : ℕ), 2 ≤ N → ∀ t : ℝ, (N : ℝ) ≤ t →
      (220 : ℝ) ≤ Real.log t / Real.log N →
      ∀ (R : ℕ), N < R → R ≤ 2 * N → ∀ u : ℝ, 0 < u → u ≤ 1 →
        ‖∑ n ∈ Finset.Ioc N R, ((n : ℂ) + (u : ℂ)) ^ (-(t : ℂ) * Complex.I)‖
          ≤ C * (N : ℝ) ^ (1 - 1 / (D * (Real.log t / Real.log N) ^ 2))
```

This is the `λ ≥ 220` slice of Ford, *Vinogradov's integral and bounds for the Riemann zeta
function*, Proc. LMS (3) 85 (2002) 565–633, arXiv:1910.08209 = `docs/shared/papers/Ford2002-VinogradovIntegral.pdf`,
Theorem 2 / Lemma 5.2 (p. 48), with Ford's explicit constants `7.5` and `133.58` weakened to
existential `C, D`. No constant is strengthened and no hypothesis is dropped.

## 1. Why this card cannot be finished today (and cannot be finished by derivative tests)

`λ ≥ 220` is exactly the range in which the required saving `N^{-1/(Dλ²)}` **forces** Vinogradov's
mean-value method; this is not a matter of effort but of the shape of the available bounds.

* Every bounded-`λ` tool in mainline is an `r`-fold van der Corput (Weyl) differencing bound
  (`ExpSumSmallLambda.lean`, `ExpSumMidLambdaAux/*`, `ExpSumLargeLambdaAux/MidLambda.lean`).
  The Kusmin–Landau hypothesis for the `r`-fold differenced phase forces
  `1 ≤ r + 1 - λ < 2` (see `logPhase_iterDelta_KLPhase` in `ExpSumMidLambdaAux/LogPhaseDiff.lean`
  and its use at `MidLambda.lean` lines 824–846), i.e. `r = ⌈λ⌉`, because the differenced phase
  has first derivative `≍ t H^r / N^{r+1}`, which must be `≤ 1` with `H ≥ 1`.
* With `r ≍ λ` the resulting saving is `≍ θ/2^r ≍ 2^{-λ}` (first term of `iterated_weyl_bound`),
  which is **smaller** than `1/(Dλ²)` as soon as `2^{λ} ≫ Dλ` — certainly for all large `λ`.
  Since `D` must be a *single* absolute constant working for every `λ ≥ 220`, no choice of
  `(C, D)` can turn a `2^{-λ}` saving into a `1/(Dλ²)` saving: for fixed `D` and `λ → ∞` the
  inequality `N^{1-2^{-λ}} ≤ C N^{1-1/(Dλ²)}` fails as `N → ∞`.
  (Exponent pairs `A^j B` give the same `k_j(j+2-λ)` with `k_j = 1/(2^{j+1}-2)`, again `≍ 2^{-λ}`.)
* The trivial bound `‖∑‖ ≤ N` only helps for `N < e^{300λ²}` (this is the "upgrading (6.6)" trick
  already used in `M02D6C2A1CF`), so it cannot replace the missing non-trivial bound for large `N`.

Hence the mathematics of this card *is* Ford §§2–5: Theorem 3 (Vinogradov integral
`J_{s,k}(P)` via efficient differencing), Theorem 4 (incomplete smooth systems
`J_{s,k,h}(C(P,R))`), Lemma 5.1 (reduction of `S(N,t)`), Lemma 5.2 (parameter choice
`μ₁ = 0.1905`, `μ₂ = 0.1603`, `k ≈ 1.5403λ`, `g ≈ 1.2453λ`, `h ≈ 1.1818λ`, `ξ = 6`).

## 2. That machinery is already being formalized in the sibling tree `M02D6C2A1C`

`M02D6C2A1C` (`λ ≥ 87`) is split into exactly the Ford §§2–5 pieces, and its sink
`M02D6C2A1CF` delivers the **stronger** statement (hypothesis `87 ≤ λ` instead of `220 ≤ λ`):

| card | file | statement |
| --- | --- | --- |
| `M02D6C2A1CA` | `ExpSumLargeLambdaAux/VinogradovIntegralBound.lean` | `VKVinogradovIntegralStatement` (Ford Thm 3) |
| `M02D6C2A1CB` | `ExpSumLargeLambdaAux/SmoothSystemBound.lean` | `VKSmoothSystemStatement` (Ford Thm 4) |
| `M02D6C2A1CC` | `ExpSumLargeLambdaAux/Lemma51Reduction.lean` | `VKReductionStatement` (Ford Lemma 5.1) |
| `M02D6C2A1CD` | `ExpSumLargeLambdaAux/BigLambda.lean` | `VKExpSumLargeLambdaBigStatement` (Ford Lemma 5.2, `λ ≥ 220`) |
| `M02D6C2A1CE` | `ExpSumLargeLambdaAux/MidLambda.lean` | `VKExpSumLargeLambdaMidStatement` (Ford Lemma 5.3, `87 ≤ λ ≤ 220`) — **completed** |
| `M02D6C2A1CF` | `ExpSumLargeLambdaAux/FinalAssembly.lean` | `VKExpSumLargeLambdaAuxStatement` (`λ ≥ 87`, verbatim copy of the `M02D6C2A1C` statement) |

Plans: `M02D6C2A1C-ford5-split-plan.md`, `M02D6C2A1CA-ford3-split-plan.md`,
`M02D6C2A1CB-ford4-split-plan.md` in this directory.

`M04B1A`'s statement is a **direct weakening** of `VKExpSumLargeLambdaAuxStatement`: the
hypothesis `220 ≤ λ` implies `87 ≤ λ` and the right-hand side
`C * N^{1 - 1/(Dλ²)}` is *identical*. Re-implementing Ford §§2–5 a second time under
`Impl/BorweinChoiCoons/PrimeSums/VKDirichlet/` would duplicate several thousand lines of
hard analytic number theory for no mathematical gain — `M04B1-split-plan.md` §2 already
prescribes "reuse any mainline result there (in particular a completed
`VKExpSumLargeLambdaStatement` for `λ ≥ 87` implies this card)".

## 3. The single-sink DAG (1 child)

| code | file (owned) | statement | depends on |
| --- | --- | --- | --- |
| `M04B1A1` | `PrimeSums/VKDirichlet/ExpSumLargeLambdaAux.lean` | `VKExpSumLargeLambdaAuxStatement` (verbatim copy of the parent statement, so the module does not import the parent file) | `M02D6C2A1CF` |

`rewireParentDependsOn = ["M04B1A1"]`. All names live in the flat namespace
`ErdosDiscrepancy.Impl.BorweinChoiCoons.PrimeSums`, so `open ...PrimeSums` in the targets works.

`M04B1A` is rewired onto the sink `M04B1A1`; its final file `ExpSumLargeLambda.lean` then only
has to define `VKExpSumLargeLambdaStatement` verbatim and re-export, e.g.

```lean
def VKExpSumLargeLambdaStatement : Prop := VKExpSumLargeLambdaAuxStatement

theorem vk_exp_sum_large_lambda : VKExpSumLargeLambdaStatement :=
  vk_exp_sum_large_lambda_aux
```

### `M04B1A1` — the restriction step

```lean
def VKExpSumLargeLambdaAuxStatement : Prop :=
  ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
    ∀ (N : ℕ), 2 ≤ N → ∀ t : ℝ, (N : ℝ) ≤ t →
      (220 : ℝ) ≤ Real.log t / Real.log N →
      ∀ (R : ℕ), N < R → R ≤ 2 * N → ∀ u : ℝ, 0 < u → u ≤ 1 →
        ‖∑ n ∈ Finset.Ioc N R, ((n : ℂ) + (u : ℂ)) ^ (-(t : ℂ) * Complex.I)‖
          ≤ C * (N : ℝ) ^ (1 - 1 / (D * (Real.log t / Real.log N) ^ 2))
```

Proof (pure reuse, no new mathematics): import
`ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.FinalAssembly`
(the `M02D6C2A1CF` module, namespace
`ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux`), `obtain ⟨C, D, hC, hD, h⟩`
from `vk_exp_sum_large_lambda_aux`, and feed the same `C, D` to the goal: `h N hN t ht (by linarith)
R hNR hR2N u hu hu1` is already the goal, because `220 ≤ λ → 87 ≤ λ` and the right-hand side does
not change. The two statements live in different namespaces, so there is no name clash.

Fallback (only if `M02D6C2A1CF` is ever abandoned): prove the statement directly along Ford
Lemma 5.2 using `M02D6C2A1CA/CB/CC` (Theorems 3–4 and Lemma 5.1); the `λ ≥ 220` parameter
choice is the *easier* of Ford's two cases (`ξ = 6`, no `λ ≤ 220` ceiling).

## 4. Why this split is faithful to the literature

* `M04B1A1`'s statement is a verbatim copy of the `λ ≥ 220` slice of Ford Theorem 2, i.e. exactly
  Lemma 5.2 with `7.5`, `133.58` replaced by existential constants — no strengthening.
* The split does **not** invent a new route: it wires the already-planned Ford §§2–5 formalization
  (`M02D6C2A1C` tree) into the Dirichlet zero-free-region tree, which is what
  `M04B1-split-plan.md` §2 asks for.
* No child is stronger than its paper source and no hypothesis of Ford Theorem 2 is dropped
  (`N ≥ 2`, `t ≥ N`, `λ ≥ 220`, `N < R ≤ 2N`, `0 < u ≤ 1` are all kept).
