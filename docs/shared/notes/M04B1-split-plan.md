# M04B1 — split plan: Vinogradov–Korobov zero-free region and log-derivative bound for Dirichlet L-functions

## 0. Parent statement (pinned verbatim in `src/Targets/M04B1.lean`, NOT to be changed)

```lean
theorem verify_m04b1_vk_dirichlet (r : ℕ) [NeZero r] :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ k : ℕ,
      ∀ (ψ : DirichletCharacter ℂ r) (s : ℂ),
        10 ≤ |s.im| →
        1 - c / ((Real.log |s.im|) ^ ((2 : ℝ) / 3) *
            (Real.log (Real.log |s.im|)) ^ ((1 : ℝ) / 3)) ≤ s.re →
        s.re ≤ 3 →
          DirichletCharacter.LFunction ψ s ≠ 0 ∧
            ‖deriv (DirichletCharacter.LFunction ψ) s /
              DirichletCharacter.LFunction ψ s‖ ≤ C * (Real.log (|s.im| + 2)) ^ k :=
  vk_dirichlet_zero_free r
```

The modulus `r ≥ 1` is **fixed** and all constants `c, C, k` may depend on `r` (and on absolute
constants); the content is the uniform statement over all `ψ : DirichletCharacter ℂ r` (principal
and non-principal, primitive or not) and all `s` in the Vinogradov–Korobov (VK) strip.

References (all in `docs/shared/papers/`):

- **Khale 2022**, *An explicit Vinogradov–Korobov zero-free region for Dirichlet L-functions*,
  arXiv:2210.06457 = `Khale2022-ExplicitVKZeroFreeDirichletL.pdf`.
  Theorem 1.1 and (1.4); the growth bound (2.4) for the Hurwitz zeta function; Lemma 5.1
  (`(2.4) ⇒ L(s,χ)` growth bound); Lemma 5.2 (integral of `log|L|` against `sech²`);
  Lemma 6.1–6.4 (zero detector, zero counts); Lemma 6.5–6.6 (explicit formula kernel);
  §7 (trigonometric inequality); §8–10 (final contradiction); **Appendix B** (Theorem B.1:
  qualitative/quantitative VK zero-free region from (2.4) for fixed modulus `q`).
- **Ford 2002**, *Vinogradov's integral and bounds for the Riemann zeta function*,
  Proc. LMS (3) 85 (2002) 565–633, arXiv:1910.08209 = `Ford2002-VinogradovIntegral.pdf`:
  Theorem 1 (`(1-σ)^{3/2}` growth bound), Theorem 2 (exponential sums
  `S(N,t) ≤ 9.463 N^{1-1/(133.66 λ²)}`), Theorem 3–4 (Vinogradov integral, smooth systems),
  **Lemmas 7.1, 7.2, 7.3** (Euler–Maclaurin truncation and dyadic summation: exp-sum bound ⇒
  growth bound).
- **Ford 2002b**, *Zero-free regions for the Riemann zeta function*, arXiv:1910.08205 =
  `Ford2002-ZeroFreeRegionsRiemannZeta.pdf`: Theorem 1 (growth bound (1.2) ⇒ VK region (1.1)),
  Lemma 2.2 (vertical-strip Jensen / zero detector), Lemmas 4.1–4.3, 5.1, 6.1–6.6.
- **Leong 2024**, arXiv:2405.04869 = `Leong2024-LogDerivativeBoundsRiemannZeta.pdf`:
  Lemma 6 (`|ζ(σ+it)| ≤ C (log t)^{2/3}` for `σ ≥ 1`), §4–5 (log-derivative bounds in
  zero-free regions).
- Montgomery, *Topics in Multiplicative Number Theory*, §9.5 (VK proof route).
- Tao, *The Erdős discrepancy problem*, arXiv:1509.05363, proof of Lemma 4.1 (and footnote 17
  on `|ζ'/ζ| ≪ log^{O(1)}|t|` in the VK region).

Reusable mainline / upstream declarations:

- `src/ErdosDiscrepancy/Impl/LogAveragedElliott/ShortSumsAux/HighFreqAux/VKZeroFreeAux/`
  - `ExpSumSmallLambda.lean`: `VKExpSumSmallLambdaStatement` (proved, `1 ≤ λ ≤ 13/5`,
    `‖∑_{N<n≤R}(n+u)^{-it}‖ ≤ C N^{1-c}` with `C = 2097152`, `c = 1/100`),
  - `ExpSumMidLambda.lean` / `ExpSumMidLambdaAux/FinalAssembly.lean`:
    `VKExpSumMidLambdaStatement` (proved, `13/5 ≤ λ ≤ 87`, `C N^{1-c}`),
  - `ExpSumLargeLambdaAux/MidLambda.lean`: `VKExpSumLargeLambdaMidStatement` (proved,
    `87 ≤ λ ≤ 220`, `C N^{1-1/(Dλ²)}`),
  - `λ ≥ 220` is **not yet in mainline** (under construction in the sibling tree
    `M02D6C2A1C → M02D6C2A1CD / M02D6C2A1CF`, definitions `VKSmoothSet`, `VKIncompleteCount`,
    `VKSmoothSystemStatement` in `ExpSumLargeLambdaAux/SmoothSystemBound.lean` and
    `SmoothSystemAux/Defs.lean`; plans in `docs/shared/notes/M02D6C2A1C-ford5-split-plan.md`
    and `M02D6C2A1CB-ford4-split-plan.md`).
- `.deps/selberg-sieve` (`import SelbergSieve`):
  - `Selberg.ZeroFreeRegion.log_deriv_bound_zero_free_disc` (Borel–Carathéodory: `f` entire,
    zero-free on `closedBall s₀ R`, `‖f z‖ ≤ exp M ‖f s₀‖` ⇒ `‖f'/f s‖ ≤ C M / R` on
    `closedBall s₀ (R/4)`),
  - `Selberg.ZeroFreeRegion.landau_logDeriv_bound` (Landau/Borel–Carathéodory with a finite
    zero set `K` in `closedBall s₀ (R/2)`),
  - `Selberg.dirichlet_LFunction_classical_zero_free` (classical `1/log` zero-free region),
  - `Selberg.ZeroFreeRegion.norm_inv_LFunction_le` (`1 < Re s` ⇒
    `‖L(s,χ)⁻¹‖ ≤ 1 + 1/(Re s - 1)`),
  - `Selberg.dirichlet_LFunction_log_deriv_eq_LSeries`
    (`1 < Re s` ⇒ `-L'/L(s,χ) = LSeries (Λ · χ) s`),
  - `Selberg.ZeroFreeRegion.zeta_log_deriv_real_bound`,
    `Selberg.ZeroFreeRegion.three_four_one_zeta`,
  - `Selberg.dirichlet_LFunction_bound_half` (convexity: `Re s ≥ 1/2`, `χ ≠ 1` ⇒
    `‖L(s,χ)‖ ≤ 4 q (‖s‖ + 1)`).
- Mathlib (`import Mathlib`):
  - `DirichletCharacter.LFunction`, `differentiable_LFunction`,
    `differentiableAt_LFunction`, `LFunction_eq_LSeries`, `LFunction_ne_zero_of_one_le_re`,
    `LFunction_ne_zero_of_re_eq_one`, `LFunction_changeLevel`,
    `continuousOn_neg_logDeriv_LFunction_of_nontriv`,
    `DirichletCharacter.norm_LFunction_product_ge_one` (the 3-4-1 inequality in product form:
    `‖L(1+x,χ0)^3 · L(1+x+iy,χ)^4 · L(1+x+2iy,χ²)‖ ≥ 1` for `x > 0`),
    character orthogonality (`∑ a, χ a = 0` for `χ ≠ 1`).

## 1. The single-sink DAG (6 children)

| code | file (owned) | statement | depends on |
| --- | --- | --- | --- |
| `M04B1A` | `PrimeSums/VKDirichlet/ExpSumLargeLambda.lean` | `VKExpSumLargeLambdaStatement` (Ford Thm 2 for `λ ≥ 220`) | — |
| `M04B1B` | `PrimeSums/VKDirichlet/HurwitzGrowth.lean` | `VKHurwitzGrowthStatement` (Ford Thm 1 / (2.4)) | `M04B1A` |
| `M04B1C` | `PrimeSums/VKDirichlet/DirichletGrowth.lean` | `VKDirichletGrowthStatement r ∧ VKDirichletStripStatement r` (Khale Lemma 5.1 + strip) | `M04B1B` |
| `M04B1D` | `PrimeSums/VKDirichlet/ZeroFreeRegion.lean` | `VKDirichletZeroFreeStatement r` (Khale App. B / Ford Thm 1) | `M04B1C` |
| `M04B1E` | `PrimeSums/VKDirichlet/LogDeriv.lean` | `VKDirichletLogDerivStatement r` (Cauchy/Borel–Carathéodory) | `M04B1C`, `M04B1D` |
| `M04B1F` | `PrimeSums/VKDirichlet.lean` | `vk_dirichlet_zero_free` (parent target verbatim) | `M04B1D`, `M04B1E` |

`rewireParentDependsOn = ["M04B1F"]`. All statements live in namespace
`ErdosDiscrepancy.Impl.BorweinChoiCoons.PrimeSums` (so `open ...PrimeSums` in the targets works).

**Important note on parameters.** Every child statement is *per modulus*: `∃ A B, ∀ ψ :
DirichletCharacter ℂ r, ...` for a *fixed* `r`. No child claims uniformity in `r`.

## 2. Exact statements

### `M04B1A` — Ford Theorem 2 for `λ ≥ 220`

```lean
def VKExpSumLargeLambdaStatement : Prop :=
  ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
    ∀ (N : ℕ), 2 ≤ N → ∀ t : ℝ, (N : ℝ) ≤ t →
      (220 : ℝ) ≤ Real.log t / Real.log N →
      ∀ (R : ℕ), N < R → R ≤ 2 * N → ∀ u : ℝ, 0 < u → u ≤ 1 →
        ‖∑ n ∈ Finset.Ioc N R, ((n : ℂ) + (u : ℂ)) ^ (-(t : ℂ) * Complex.I)‖
          ≤ C * (N : ℝ) ^ (1 - 1 / (D * (Real.log t / Real.log N) ^ 2))
```

This is the `λ ≥ 220` slice of Ford's Theorem 2 (arXiv:1910.08209), i.e. the Vinogradov-integral
part (Ford §§3–5, Theorems 3–4); the `λ ≤ 220` slices are already mainline (see above), and
`D` can be enlarged to absorb the fixed savings `C N^{1-c}` of the `λ ≤ 87` ranges:
for `λ ≤ 87` one has `N^{1-c} ≤ N^{1-1/(Dλ²)}` as soon as `D ≥ 1/c`.
The identical statement is being formalized in the M02 tree (`M02D6C2A1C` / `M02D6C2A1CD` /
`M02D6C2A1CF`); reuse any mainline result there (in particular a completed
`VKExpSumLargeLambdaStatement` for `λ ≥ 87` implies this card).

### `M04B1B` — VK growth bound for Hurwitz zeta difference and `ζ` (Ford Thm 1 / (2.4))

```lean
noncomputable def hurwitzDiff (u : ℝ) (s : ℂ) : ℂ :=
  ∑' n : ℕ, (((n : ℂ) + (u : ℂ)) ^ (-s) - (((n + 1 : ℕ) : ℂ)) ^ (-s))

def VKHurwitzGrowthStatement : Prop :=
  ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
    (∀ (u : ℝ), 0 < u → u ≤ 1 → ∀ s : ℂ,
      (1 / 2 : ℝ) ≤ s.re → s.re ≤ 1 → 3 ≤ |s.im| →
        ‖hurwitzDiff u s‖ ≤
          A * u⁻¹ * |s.im| ^ (B * (1 - s.re) ^ ((3 : ℝ) / 2)) *
            (Real.log |s.im|) ^ ((2 : ℝ) / 3)) ∧
    (∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re → s.re ≤ 1 → 3 ≤ |s.im| →
        ‖riemannZeta s‖ ≤
          A * |s.im| ^ (B * (1 - s.re) ^ ((3 : ℝ) / 2)) *
            (Real.log |s.im|) ^ ((2 : ℝ) / 3))
```

`hurwitzDiff u s` is `ζ(s,u) - ζ(s)` (absolutely convergent for `Re s > 0`, `0 < u ≤ 1`); the
factor `u⁻¹` absorbs `|u^{-s}| = u^{-σ} ≤ u⁻¹`. Proof: Ford Lemma 7.1 (crude range
`σ ≤ 15/16` or `t ≤ 10^100`), Lemma 7.2 (sharp truncation at `t`), Lemma 7.3 (dyadic partial
summation + cubic maximisation `g(x) = (1-σ)x - x³/(D log²t)`, `B = (2/3)√(D/3)`) applied with
Ford's Theorem 2 for **all** `λ ≥ 1` obtained by combining the three mainline range statements
(`VKExpSumSmallLambdaStatement`, `VKExpSumMidLambdaStatement`,
`VKExpSumLargeLambdaMidStatement`) with `M04B1A`.

### `M04B1C` — growth bound and strip bound for `L(s,ψ)` (Khale Lemma 5.1; Leong Lemma 6)

```lean
def VKDirichletGrowthStatement (r : ℕ) [NeZero r] : Prop :=
  ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
    ∀ (ψ : DirichletCharacter ℂ r) (s : ℂ),
      (1 / 2 : ℝ) ≤ s.re → s.re ≤ 1 → 3 ≤ |s.im| →
        ‖DirichletCharacter.LFunction ψ s‖ ≤
          A * |s.im| ^ (B * (1 - s.re) ^ ((3 : ℝ) / 2)) *
            (Real.log |s.im|) ^ ((2 : ℝ) / 3)

def VKDirichletStripStatement (r : ℕ) [NeZero r] : Prop :=
  ∃ A K : ℝ, 0 < A ∧ 0 < K ∧
    ∀ (ψ : DirichletCharacter ℂ r) (s : ℂ),
      1 ≤ s.re → s.re ≤ 3 → 3 ≤ |s.im| →
        ‖DirichletCharacter.LFunction ψ s‖ ≤ A * (Real.log (|s.im| + 2)) ^ K

theorem vk_dirichlet_growth (r : ℕ) [NeZero r] :
    VKDirichletGrowthStatement r ∧ VKDirichletStripStatement r
```

Route: the Hurwitz identity `L(s,ψ) = r^{-s} ∑_{a=1}^{r} ψ(a) ζ(s,a/r) =
r^{-s}(∑_a ψ(a)) ζ(s) + r^{-s} ∑_a ψ(a) hurwitzDiff (a/r) s` (proved for `Re s > 1` from the
absolutely convergent series and extended to `Re s > 0` by the identity theorem; multiply by
`(s-1)` in the principal case), character orthogonality (`∑_a ψ(a) = 0` for `ψ ≠ 1`), and the
`hurwitzDiff`/`ζ` bounds of `M04B1B`. Strip bound: `σ = 1` from the growth bound, `1 ≤ σ ≤
1 + 1/log(|u|+2)` by the maximum modulus principle with the Euler-product bound
`‖L(σ+iv,ψ)‖ ≤ ζ(σ) ≤ C + 1/(σ-1)`, `σ ≥ 1 + 1/log` by the Euler product, `σ ∈ [2,3]`
trivially.

### `M04B1D` — VK zero-free region (Khale Theorem 1.1/(1.4) & Appendix B; Ford Thm 1)

```lean
def VKDirichletZeroFreeStatement (r : ℕ) [NeZero r] : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (ψ : DirichletCharacter ℂ r) (s : ℂ),
      10 ≤ |s.im| →
      1 - c / ((Real.log |s.im|) ^ ((2 : ℝ) / 3) *
          (Real.log (Real.log |s.im|)) ^ ((1 : ℝ) / 3)) ≤ s.re →
      s.re ≤ 3 → DirichletCharacter.LFunction ψ s ≠ 0
```

Route: qualitative version of Khale Appendix B (Theorem B.1) with `q = r` fixed, using the
growth/strip bounds of `M04B1C`:
(a) 3-4-1 trigonometric inequality for characters
`3(-L'/L(σ,1)) + 4 Re(-L'/L(σ+it,ψ)) + Re(-L'/L(σ+2it,ψ²)) ≥ 0` (`σ > 1`; pointwise from
`3 + 4 cos θ + cos 2θ = 2(1+cos θ)² ≥ 0`, equivalently differentiate Mathlib's
`DirichletCharacter.norm_LFunction_product_ge_one`), and the degree-4 refinement
`∑_{j=0}^4 b_j cos(jθ) = 8(cos θ + a₁)²(cos θ + a₂)² ≥ 0` (Khale (7.1), Ford (5.1));
(b) vertical-strip Jensen / zero-detector formula (Ford Lemma 2.2, Khale Lemma 6.1 & 6.2) for
`f = L(·,ψ)` (or `(s-1)L(·,1)`), with the `sech²`-integral of `log|L|` on the line `Re = σ+η > 1`
bounded via the Euler-product lower bound (`Selberg.ZeroFreeRegion.norm_inv_LFunction_le`)
and the growth bound (Khale Lemma 5.2);
(c) zero-count bounds near `1 + it` (Khale Lemma 6.3 / Ford Lemma 4.2) and zero-sum bounds
(Khale Lemma 6.4 / Ford Lemma 4.3, plus an argument-principle/Jensen count in strips for
`|Im ρ - t| ≥ 1`, Khale Lemma 4.3–4.4 / Ford (4.3));
(d) the compactly supported kernel `f`, its Laplace transform `F`, `K_ψ(s) = ∑ Λ(n)ψ(n)n^{-s}
f(log n)` and the explicit formula of Ford Lemmas 4.5–4.6 / Khale Lemmas 6.5–6.6,
trigonometric inequality at `s = 1 + ijt`, `j = 1..4` (Khale Lemma 7.1, (8.1)–(8.2)),
final inequality Khale Lemma 9.1 / §10 (or Ford §7);
(e) bounded `|t|` (`10 ≤ |t| ≤ T₀`): the classical zero-free region
`Selberg.dirichlet_LFunction_classical_zero_free` with `c` small enough;
`Re s > 1`: `DirichletCharacter.LFunction_ne_zero_of_one_le_re` (and `|s.im| ≥ 10` excludes
`s = 1`).

This is the hardest card of the tree; it may be split further along (a)–(e).

### `M04B1E` — log-derivative bound

```lean
def VKDirichletLogDerivStatement (r : ℕ) [NeZero r] : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ k : ℕ,
    ∀ (ψ : DirichletCharacter ℂ r) (s : ℂ),
      10 ≤ |s.im| →
      1 - c / ((Real.log |s.im|) ^ ((2 : ℝ) / 3) *
          (Real.log (Real.log |s.im|)) ^ ((1 : ℝ) / 3)) ≤ s.re →
      s.re ≤ 3 →
        ‖deriv (DirichletCharacter.LFunction ψ) s /
            DirichletCharacter.LFunction ψ s‖ ≤
          C * (Real.log (|s.im| + 2)) ^ k
```

Route: `c ≤ c₀/2` with `c₀` from `M04B1D`. On the VK strip take `δ = c/Δ(|s.im|)`,
`Δ(t) = (log t)^{2/3}(log log t)^{1/3}`, centre `s₁ = 1 + δ/2 + i Im s`, radius `R = 2δ`, and
apply `Selberg.ZeroFreeRegion.log_deriv_bound_zero_free_disc` to `f = L(·,ψ)` (for `ψ = 1`,
`f z = (z-1)L(z,1)`); `M = O(log log(2+|s.im|))` comes from `M04B1C` and the Euler-product lower
bound at `s₁`. This gives `‖L'/L s‖ ≪_r (log(2+|s.im|))^{2/3} (log log(2+|s.im|))^{4/3}`
(`k = 1` or `2`). For `Re s ≥ 1`: `-L'/L(s,ψ) = ∑ Λ(n)ψ(n)n^{-s}` on `Re s > 1`
(`Selberg.dirichlet_LFunction_log_deriv_eq_LSeries`,
`Selberg.ZeroFreeRegion.zeta_log_deriv_real_bound`), and `Re s = 1` by continuity
(`DirichletCharacter.continuousOn_neg_logDeriv_LFunction_of_nontriv`).

### `M04B1F` — assembly

```lean
theorem vk_dirichlet_zero_free (r : ℕ) [NeZero r] :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ k : ℕ,
      ∀ (ψ : DirichletCharacter ℂ r) (s : ℂ),
        10 ≤ |s.im| →
        1 - c / ((Real.log |s.im|) ^ ((2 : ℝ) / 3) *
            (Real.log (Real.log |s.im|)) ^ ((1 : ℝ) / 3)) ≤ s.re →
        s.re ≤ 3 →
          DirichletCharacter.LFunction ψ s ≠ 0 ∧
            ‖deriv (DirichletCharacter.LFunction ψ) s /
              DirichletCharacter.LFunction ψ s‖ ≤ C * (Real.log (|s.im| + 2)) ^ k
```

Take `c = min c_D c_E`; `Δ(t) > 0` for `t ≥ 10` (`log t ≥ log 10 > 1`) and
`1 - min c_D c_E / Δ ≤ s.re` implies both `1 - c_D/Δ ≤ s.re` and `1 - c_E/Δ ≤ s.re`.
The file `PrimeSums/VKDirichlet.lean` is exactly the module imported by the parent target
`src/Targets/M04B1.lean`.

## 3. Why this split is faithful to the literature

* The three functional pieces named in the M04B1 card description — the `(1-σ)^{3/2}` growth
  bound for Hurwitz/Dirichlet L-functions, the VK zero-free region, and the
  Cauchy/Borel–Carathéodory log-derivative bound — are isolated as `M04B1B+C`, `M04B1D` and
  `M04B1E`; `M04B1A` isolates the pure exponential-sum input (Ford Theorem 2) needed for the
  growth bound, and `M04B1F` is the assembly.
* Every statement is a *qualitative* weakening (arbitrary positive constants, allowed to depend
  on the fixed modulus `r`) of a theorem in the cited papers: Ford Theorem 1/2, Khale
  (2.4)/Lemma 5.1/Theorem 1.1/Appendix B, Leong Lemma 6. No statement is stronger than its
  source, and no missing hypothesis was dropped.
* The bottleneck is `M04B1A` (`λ ≥ 220` exponential sums = Ford's Vinogradov-integral method),
  which is the same analytic core as the blocked `M02D6C2A1C` tree; all Dirichlet-specific parts
  (`M04B1C`, `M04B1D`, `M04B1E`, `M04B1F`) are independent of it once `M04B1B` is in place
  (their statements only mention `DirichletCharacter.LFunction`).
