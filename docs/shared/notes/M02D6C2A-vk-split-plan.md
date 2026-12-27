# M02D6C2A — split plan: Vinogradov–Korobov zero-free region and log-derivative bound for ζ

## 0. Parent statement (pinned verbatim, NOT to be changed)

`M02D6C2A` asks for `VKZeroFreeStatement` in
`src/ErdosDiscrepancy/Impl/LogAveragedElliott/ShortSumsAux/HighFreqAux/VKZeroFree.lean`
(namespace `ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux`):

```lean
def VKZeroFreeStatement : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ k : ℕ,
    ∀ s : ℂ, 10 ≤ |s.im| →
      1 - c / ((Real.log |s.im|) ^ ((2 : ℝ) / 3) *
          (Real.log (Real.log |s.im|)) ^ ((1 : ℝ) / 3)) ≤ s.re →
      s.re ≤ 3 →
        riemannZeta s ≠ 0 ∧
          ‖deriv riemannZeta s / riemannZeta s‖ ≤ C * (Real.log (|s.im| + 2)) ^ k
```

This is the Vinogradov–Korobov (VK) zero-free region for ζ together with the standard
logarithmic-derivative bound (Tao, *The Erdős discrepancy problem*, arXiv:1509.05363, proof of
Lemma 4.1 `\ref{tb}`; Montgomery, *Topics in Multiplicative Number Theory*, §9.5; Ford,
*Zero-free regions for the Riemann zeta function*, arXiv:1910.08205, Theorem 1; Khale,
arXiv:2210.06457, Appendix B; Leong, arXiv:2405.04869).

Because the analytic core (the `(1-σ)^{3/2}` growth bound for ζ near `Re s = 1`) is a large
project of its own, `M02D6C2A` is split into the following single-sink DAG.  All statements
are **weakenings with unspecified absolute constants** of theorems in the published
literature; no statement is stronger than the cited theorem.

## 1. References (all in `docs/shared/papers/`)

- `Ford2002-VinogradovIntegralRiemannZeta.pdf` = K. Ford, *Vinogradov's integral and bounds
  for the Riemann zeta function*, Proc. London Math. Soc. (3) 85 (2002), 565–633,
  arXiv:1910.08209.  Theorem 1 = the `(1-σ)^{3/2}` growth bound; Theorem 2 = the exponential
  sum bound `S(N,t) ≤ 9.463 N^{1-1/(133.66 λ²)}` (`λ = log t / log N`); Lemma 7.1 = crude
  bound for `σ ≤ 15/16` or `t ≤ 10^100`; Lemma 7.2 = truncation of ζ by `∑_{n≤t} n^{-s}`,
  error `≤ 10^{-80}`; Lemma 7.3 = partial summation on dyadic blocks turning an exponential
  sum bound into the growth bound with `B = (2/3)√(D/3)` (indeed `(2/3)√(133.66/3) = 4.45`).
- `Ford2002-ZeroFreeRegionsRiemannZeta.pdf` = K. Ford, *Zero-free regions for the Riemann
  zeta function*, arXiv:1910.08205.  Theorem 1 = growth bound (1.2) ⟹ VK zero-free region.
- `Khale2022-ExplicitVKZeroFreeDirichletL.pdf` = T. Khale, arXiv:2210.06457.  (2.4)–(2.5),
  Appendix B Theorem B.1 = growth bound (2.4) ⟹ VK zero-free region (explicit).
- `Leong2024-LogDerivativeBoundsRiemannZeta.pdf` = N. Leong, arXiv:2405.04869.  Lemma 5–6 =
  `|ζ(1+it)| ≤ C (log t)^{2/3}` and `|ζ(σ+it)| ≤ C (log t)^{2/3}` for `σ ≥ 1`; §4–5 =
  logarithmic derivative and reciprocal bounds in zero-free regions.

Reusable declarations already in the pinned dependency `.deps/selberg-sieve`
(namespace `Selberg.ZeroFreeRegion`, re-exported by `import SelbergSieve`):
- `three_four_one_zeta : 1 < σ → 0 ≤ 3 Re(-ζ'/ζ(σ)) + 4 Re(-ζ'/ζ(σ+it)) + Re(-ζ'/ζ(σ+2it))`;
- `zeta_log_deriv_real_bound : ∃ Cζ ≥ 0, ∀ σ ∈ (1,2], -Re(ζ'/ζ(σ)) ≤ 1/(σ-1) + Cζ`;
- `norm_inv_riemannZeta_le : 1 < s.re → ‖ζ s‖⁻¹ ≤ 1 + 1/(s.re - 1)`;
- `landau_logDeriv_bound` (general Landau/Borel–Carathéodory bound with a finite set `K` of
  zeros in a disc, `SelbergSieve/.../SiegelWalfisz/ZeroFreeRegion/LandauLemma.lean`);
- `log_deriv_bound_zero_free_disc` (`∃ C > 0` with `‖f'/f s‖ ≤ C M / R` for `s ∈ closedBall s₀ (R/4)`
  when `f` is entire, zero-free on `closedBall s₀ R` and `‖f z‖ ≤ exp M ‖f s₀‖` there);
- `dirichlet_LFunction_classical_zero_free` (classical `1/log` zero-free region; for `q = 1`
  it gives the classical zero-free region for `ζ`, via
  `DirichletCharacter.LFunction_modOne_eq`);
- `zetaFactor` (`(s-1)ζ(s)` regularised at `s = 1`, entire) and `zeta_log_deriv_eq_zetaFactor`.

Mainline: `zeta_logDeriv_bound` in
`src/ErdosDiscrepancy/Impl/LogAveragedElliott/ShortSumsAux/HighFreqAux/CosineSegment.lean`
(`1 < σ ≤ 2`, `2 ≤ |τ|` ⟹ `‖ζ'/ζ(σ+iτ)‖ ≤ B (log(|τ|+4))^2`).

## 2. Children

| code | file | statement | depends on |
| --- | --- | --- | --- |
| `M02D6C2A1` | `VKZeroFreeAux/ExpSumBound.lean` | `VKExpSumStatement` | — |
| `M02D6C2A2` | `VKZeroFreeAux/GrowthBound.lean` | `VKZetaGrowthStatement`, `VKZetaStripLogStatement` | `M02D6C2A1` |
| `M02D6C2A3` | `VKZeroFreeAux/ZeroFreeFromGrowth.lean` | `VKZeroFreeRegionStatement` | `M02D6C2A2` |
| `M02D6C2A4` | `VKZeroFreeAux/LogDerivBound.lean` | `VKLogDerivBoundStatement` | `M02D6C2A2`, `M02D6C2A3` |
| `M02D6C2A5` | `VKZeroFreeAux/Assembly.lean` | `VKZeroFreeAuxStatement` (verbatim copy of the parent statement) | `M02D6C2A3`, `M02D6C2A4` |

The parent `M02D6C2A` is rewired to depend on the sink `M02D6C2A5`; its final assembly in
`VKZeroFree.lean` is only

```lean
theorem vk_zero_free : VKZeroFreeStatement := by
  unfold VKZeroFreeStatement VKZeroFreeAuxStatement
  exact vk_zero_free_aux
```

### `M02D6C2A1` — exponential sum bound (Ford Theorem 2, non-explicit form)

```lean
def VKExpSumStatement : Prop :=
  ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
    ∀ (N : ℕ), 2 ≤ N → ∀ t : ℝ, (N : ℝ) ≤ t →
      ∀ (R : ℕ), N < R → R ≤ 2 * N → ∀ u : ℝ, 0 < u → u ≤ 1 →
        ‖∑ n ∈ Finset.Ioc N R, ((n : ℂ) + (u : ℂ)) ^ (-(t : ℂ) * Complex.I)‖
          ≤ C * (N : ℝ) ^ (1 - 1 / (D * (Real.log t / Real.log N) ^ 2))
```

Literature: Ford (arXiv:1910.08209) Theorem 2 with explicit `C = 9.463`, `D = 133.66`;
Khale (2.5).  Ford proves the explicit form in §3–§6: for small `λ = log t / log N` by Weyl
shifting and van der Corput derivative tests (§6), for large `λ` by bounds for Vinogradov's
integral `J_{s,k}(P)` (§3–§5).  The statement above is the existential weakening (any
absolute `C, D`).  This is the classical exponential sum bound in Vinogradov's method for
`ζ` near `Re s = 1`.  It may be split further (e.g. small-`λ` van der Corput derivative
tests, large-`λ` Vinogradov integral) if needed.

### `M02D6C2A2` — growth bound and strip bound for ζ (Ford Theorem 1 + Leong Lemma 6)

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

Literature: Ford (arXiv:1910.08209) Theorem 1 / Ford (arXiv:1910.08205) (1.2) / Khale (2.4)
for the growth bound; Leong Lemma 6 for the strip bound.

Proof route from `M02D6C2A1`:
1. Euler–Maclaurin truncation (Ford (7.1), obtained by partial summation):
   for `0 < σ ≤ 2` (here `1/2 ≤ σ ≤ 2`) and `N = ⌊|t|⌋`,
   `ζ(s) = ∑_{n=1}^{N} n^{-s} + (N+1/2)^{1-s}/(s-1) + s ∫_{N+1/2}^∞ ({w}-1/2) w^{-s-1} dw`,
   whence `‖ζ(s) - ∑_{n≤N} n^{-s}‖ ≤ C (|t|^{1-σ}/|t| + |s| |t|^{-σ}) ≤ C' |t|^{1-σ}`.
   (Ford's Lemma 7.2 sharpens this to `10^{-80}` for `σ ≥ 15/16`, `t ≥ 10^{100}` using the
   Fourier expansion of `{w}-1/2`; this is not needed for the non-explicit statement, since
   the exponent `B` may be enlarged.)
2. Dyadic Abel summation: with `r = ⌈log t / log 2⌉` and `N = ⌊t⌋`,
   `‖∑_{n≤N} n^{-s}‖ ≤ 1 + ∑_{j=0}^{r-1} 2^{-jσ} S(2^j, t)`, and `M02D6C2A1` gives
   `2^{-jσ}S(2^j,t) ≤ C exp((1-σ) u_j - u_j³/(D L²))` with `u_j = j log 2`, `L = log t`.
3. Sum/integral estimate (Ford Lemma 7.3): the maximum of `x ↦ (1-σ)x - x³/(D L²)` is
   `B (1-σ)^{3/2} L` with `B = (2/3)√(D/3)`, giving
   `‖∑_{n≤N} n^{-s}‖ ≤ C' t^{B(1-σ)^{3/2}} (log t)^{2/3}`; enlarging `B` absorbs the
   truncation error of step 1 (and the crude bound for `σ ≤ 15/16`, where
   `t^{1-σ} ≤ t^{4(1-σ)^{3/2}}`).
4. For `σ ≥ 1` the same dyadic sum has terms `exp(-(σ-1)u_j - u_j³/(D L²)) ≤ exp(-u_j³/(D L²))`
   and the truncation error is `O(1)`, which gives the strip bound
   `‖ζ(σ+it)‖ ≤ A (log t)^{2/3}` for `σ ≥ 1` (for `σ ≥ 2` use `|ζ(σ+it)| ≤ ζ(σ) ≤ 2`).

### `M02D6C2A3` — VK zero-free region from the growth bound

```lean
def VKZeroFreeRegionStatement : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ s : ℂ, 10 ≤ |s.im| →
      1 - c / ((Real.log |s.im|) ^ ((2 : ℝ) / 3) *
          (Real.log (Real.log |s.im|)) ^ ((1 : ℝ) / 3)) ≤ s.re →
      s.re ≤ 3 → riemannZeta s ≠ 0
```

Literature: Ford (arXiv:1910.08205) Theorem 1; Khale Appendix B (Theorem B.1); Montgomery
§9.5.  The classical template is `Selberg.ZeroFreeRegion.zero_free_riemannZeta` /
`landau_bound_zeta` in `.deps/selberg-sieve/.../SiegelWalfisz/ZeroFreeRegion/Main.lean`,
which converts the convexity bound `‖(z-1)ζ(z)‖ ≤ C (|z.im|+2)^2` into the classical `1/log`
region.  Here one replaces the convexity bound by the growth bound of `M02D6C2A2` and uses:
- `Selberg.ZeroFreeRegion.three_four_one_zeta` at `σ = 1 + η > 1`, `t` and `2t`;
- `Selberg.ZeroFreeRegion.zeta_log_deriv_real_bound` for the two terms with real part
  `1 + η > 1`;
- `Selberg.ZeroFreeRegion.landau_logDeriv_bound` with `f = riemannZeta`, centre
  `s₀ = (1 + η) + i t`, radius `R = 2η`, `K = {s}` for a hypothetical zero `s = β + it`
  with `η = F(1-β)` (say `F = 2`; then `|s - s₀| = (F+1)(1-β) ≤ R/2`), and
  `‖ζ z‖ ≤ exp(M) ‖ζ s₀‖` on `closedBall s₀ R`, where `log M = O(log log t)` thanks to
  `M02D6C2A2` (both the growth bound for `Re z ≤ 1` and the strip bound for `Re z ≥ 1`)
  and `Selberg.ZeroFreeRegion.norm_inv_riemannZeta_le` (giving `‖ζ s₀‖ ≥ η/2`);
- the resulting bound `-Re(ζ'/ζ(s₀)) ≤ 1/η - 1/((F+1)(1-β)) + C log log t / η` contradicts
  the 3-4-1 inequality as soon as `1-β ≤ c/((log t)^{2/3}(log log t)^{1/3})` with `c > 0`
  small enough: one gets `1-β ≥ c'/log log t`, impossible for large `t`;
- the range `10 ≤ |Im s| ≤ T₀` (bounded `|t|`) follows from the classical zero-free region
  `Selberg.dirichlet_LFunction_classical_zero_free` (for the principal character mod 1,
  using `DirichletCharacter.LFunction_modOne_eq`), by choosing `c` small enough;
- `1 ≤ Re s ≤ 3` is trivial (`riemannZeta_ne_zero_of_one_le_re`); for `Im s < 0` use
  conjugation (`ζ(conj s) = conj (ζ s)`).

### `M02D6C2A4` — logarithmic derivative on the VK region

```lean
def VKLogDerivBoundStatement : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ k : ℕ,
    ∀ s : ℂ, 10 ≤ |s.im| →
      1 - c / ((Real.log |s.im|) ^ ((2 : ℝ) / 3) *
          (Real.log (Real.log |s.im|)) ^ ((1 : ℝ) / 3)) ≤ s.re →
      s.re ≤ 3 →
        ‖deriv riemannZeta s / riemannZeta s‖ ≤ C * (Real.log (|s.im| + 2)) ^ k
```

Literature: Tao (arXiv:1509.05363), proof of Lemma 4.1 and footnote 17 ("estimation of the
logarithmic derivative in the zero-free region"); Leong (arXiv:2405.04869); standard
Cauchy/Borel–Carathéodory consequence of the zero-free region.

Proof route (using `M02D6C2A2`, `M02D6C2A3`):
- VK strip `1 - c/20 · Δ(t) ≤ Re s ≤ 1` (`Δ(t) = 1/((log t)^{2/3}(log log t)^{1/3})`):
  put `δ = c Δ(t)/20`, centre `s₁ = (1 + 5δ) + i Im s`, `R = 24 δ`.  Then
  `s ∈ closedBall s₁ (R/4)` and `closedBall s₁ R` lies in the zero-free region of
  `M02D6C2A3` and in `{Re ≥ 1/2}` (for `|Im s| ≥ 12`).  Apply
  `Selberg.ZeroFreeRegion.log_deriv_bound_zero_free_disc` to the entire function
  `zetaFactor z = (z-1)ζ(z)` (avoiding the pole of `ζ` at `1`), with
  `‖zetaFactor z‖ ≤ exp(M) ‖zetaFactor s₁‖` where `log M = O(log log t)` by the growth
  bound, the strip bound and `norm_inv_riemannZeta_le`; this gives
  `‖zetaFactor'/zetaFactor s‖ ≤ C M/R = O((log t)^{2/3}(log log t)^{4/3})`, and
  `zeta_log_deriv_eq_zetaFactor` converts this into the bound for `ζ'/ζ`
  (`|1/(s-1)| ≤ 1/|Im s|`).  Take e.g. `k = 2`.
- Range `1 ≤ Re s ≤ 3`: for `1 < Re s ≤ 2` use the mainline `zeta_logDeriv_bound`
  (`CosineSegment.lean`); extend to `Re s = 1` by continuity of `ζ'/ζ` at `1 + i Im s`
  (`ζ(1+it) ≠ 0`, `riemannZeta_ne_zero_of_one_le_re`); for `2 ≤ Re s ≤ 3` use absolute
  convergence of `-ζ'/ζ(s) = ∑ Λ(n) n^{-s}` and `zeta_log_deriv_real_bound` at `σ = 2`.
- Bounded `10 ≤ |Im s| ≤ 12`: compactness (ζ is zero-free there by `M02D6C2A3`).

### `M02D6C2A5` — assembly

Defines `VKZeroFreeAuxStatement` as a verbatim copy of the parent statement
`VKZeroFreeStatement` (so that the parent file `VKZeroFree.lean`, which will import this
module, is not imported here) and proves `vk_zero_free_aux : VKZeroFreeAuxStatement` from
`M02D6C2A3` (`vk_zero_free_region`) and `M02D6C2A4` (`vk_log_deriv_bound`): take
`c = min c₃ c₄` (the VK region shrinks when `c` decreases, so both bounds hold for this
common `c`), `C = C₄`, `k = k₄`.

The parent card `M02D6C2A` then only has to write `VKZeroFree.lean` with the pinned
`VKZeroFreeStatement` and the one-line proof above.
