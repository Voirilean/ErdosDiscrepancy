# M02D6C2A1CD — split plan: Ford Lemma 5.2 (λ ≥ 220, N ≥ e^{300λ²}, existential constants)

Split of `M02D6C2A1CD` (child of `M02D6C2A1C`).  All statements are weakenings of
Kevin Ford, *Vinogradov's integral and bounds for the Riemann zeta function*,
Proc. London Math. Soc. (3) 85 (2002), 565–633, arXiv:1910.08209, Lemma 5.2 (p. 48)
and §5 (pp. 45–50), with **existential** absolute constants `C, D`.

## 0. Statement (pinned in `Specs/VKBigLambda.lean`)

`VKExpSumLargeLambdaBigStatement`: `∃ C D > 0`, for `N ≥ 2`, `t ≥ N`,
`λ = log t / log N ≥ 220`, `N ≥ e^{300λ²}`, `N < R ≤ 2N`, `0 < u ≤ 1`,
`‖∑_{N<n≤R} (n+u)^{-it}‖ ≤ C N^{1 - 1/(D λ²)}`.

All shared definitions and all child statement predicates live in the immutable
spec file `src/ErdosDiscrepancy/Specs/VKBigLambda.lean` (installed by this split).

## 1. Parameter choice (simpler than Ford's, with much larger margin)

Since `C, D` are existential we use the rational parameters

* `μ1 = 1/4`, `μ2 = 1/5` (`1 - μ1 - μ2 = 11/20`, so `k ≈ (20/11)λ`),
* `φ = 4/3` (`g = ⌊4λ/3 + 1/2⌋`), `γ = 5/4` (`h = ⌊5λ/4 + 1/2⌋`), `T = g - h + 1`,
* `σ = 1/2` (`s = ⌊h (T-1)/2⌋ + 1`),
* `η = 1/(6 g^{3/2})` (`ξ = 6`), `D_CB = 30`,
* `M1 = N^{1/4}`, `M2 = N^{1/5}`, `B = VKSmoothSet M2 (M2^η)`,
* `H = ∑_{j=h}^g min(j μ2, j - λ, λ - j(1-μ1-μ2))` (Ford (5.11)),
* `E2 = T(T-1)/2 + η s²/(2T) + h T exp(-s/(hT))` (Ford (5.18)).

The choices satisfy all hypotheses of `VKReductionStatement` (CC), of
`VKSmoothSystemStatement` (CB) with `k := g`, `h := h`, `t := T`, `s := s`,
`D := 30`, `η := η`, `P := M2`, and of the strong smooth-card bound below.

## 2. Children (single-sink DAG, sink = `M02D6C2A1CD_FINAL`)

All files live in
`src/ErdosDiscrepancy/Impl/LogAveragedElliott/ShortSumsAux/HighFreqAux/VKZeroFreeAux/ExpSumLargeLambdaAux/BigLambdaAux/`.

| code | file | theorem / statement | depends on |
| --- | --- | --- | --- |
| `M02D6C2A1CD_PARAMS` | `Params.lean` | `vk_big_lambda_params : VKBigLambdaParamsStatement` | — |
| `M02D6C2A1CD_SMOOTH` | `SmoothCard.lean` | `vk_big_smooth_card : VKBigSmoothCardStatement` | — |
| `M02D6C2A1CD_WEIGHT` | `WeightBound.lean` | `vk_big_weight : VKBigWeightStatement` | — |
| `M02D6C2A1CD_EXPONENT` | `ExponentBound.lean` | `vk_big_exponent : VKBigExponentStatement` | PARAMS |
| `M02D6C2A1CD_PREFACTOR` | `PrefactorBound.lean` | `vk_big_prefactor : VKBigPrefactorStatement` | PARAMS |
| `M02D6C2A1CD_FINAL` | `FinalAssembly.lean` | `vk_big_lambda_final : VKExpSumLargeLambdaBigStatement` | PARAMS, SMOOTH, WEIGHT, EXPONENT, PREFACTOR |

The parent file `BigLambda.lean` is supplied in this split's `reductionFiles`
and only imports `Specs/VKBigLambda` and `BigLambdaAux/FinalAssembly` and proves
`vk_exp_sum_large_lambda_big` from `vk_big_lambda_final`.

## 3. Statement pins and proof routes

### PARAMS — `vk_big_lambda_params : VKBigLambdaParamsStatement`

Pure floor/real inequalities for `λ ≥ 220` and the N-dependent facts for
`N ≥ e^{300λ²}`, as listed in the structure (`Specs/VKBigLambda.lean`).  All
bounds are direct consequences of `Nat.floor_le`, `Nat.lt_floor_add_one`,
`Real.rpow` monotonicity and elementary estimates.  Key values:
`k ∈ [1.8λ, 1.82λ]`, `g ∈ [4λ/3 - 1/2, 4λ/3 + 1/2]`, `h ∈ [5λ/4 - 1/2, 5λ/4 + 1/2]`,
`T ∈ [λ/12, λ/12+2]`, `s ∈ [λ²/22, 0.0556 λ²]`, `s ≤ 2^g`, `D g² ≤ 60λ²`.
For `s ≤ (h/2)T` split on the parity of `h` (when `h` is odd one needs `T ≤ h-2`).

### SMOOTH — `vk_big_smooth_card : VKBigSmoothCardStatement`

For `λ ≥ 220`, `P ≥ e^{60λ²}`, `η = 1/(6g^{3/2})`, `g = ⌊4λ/3+1/2⌋`:
`P^{4/5} ≤ |C(P, P^η)|`.

Route: adapt the proof of `vk_smooth_card_half` in
`.../SmoothSystemAux/SmoothCountAux/Half.lean` (Ford (4.11)).  With
`R = P^η`, `L = log R = η log P`, `u = ⌊log P / L⌋ = ⌊1/η⌋`,
`M = #{primes in (√R, R]} ≥ (log 2/4) R/L` (`vkPi_interval_lower`),
products of `u` distinct primes give
`|C(P,R)| ≥ C(M,u) ≥ (M/(2u))^u ≥ base^u`,
`base = (log 2/10) R/(uL)`.
Under `X = log P ≥ 60λ²` and `g ≥ 4λ/3 - 1/2`, the worst case of
`log(base^u)/X` is at `λ=220, X=60·220²` where it is `≈ 0.8181 > 4/5`.
The proof only needs the elementary estimates
`uη ≥ 1-η`, `uηX ≥ 60λ²/(6(4λ/3+1/2)^{3/2})`, `log(uηX) ≤ log X`, and
`(0.2-η)X ≥ log(X/(log2/10))`, all monotone in `λ` for `λ ≥ 220` and `X ≥ 60λ²`.
Also need `R ≥ 60^10` (true since `η log P ≥ 60λ²/(6(4λ/3+1/2)^{3/2}) > 100`)
and `base ≥ 1`.

### WEIGHT — `vk_big_weight : VKBigWeightStatement`

Ford (5.10)–(5.11).  For `j ∈ [h,g]`, with `M = ⌊M1⌋`,
`W_j = VKWeight N M1 M2 t r s j`.  Bound the second argument of the `min`:
* `2 ≤ 2^{2g+4}`;
* `s t M2^j/(π j N^j) ≤ 2^g tM2^j/N^j ≤ 2^{2g+4} max(1, tM2^j/N^j, ...)`;
* `2sM2^j/(r M^j) ≤ 2^{g+1}/13 · (M2/M)^j ≤ 2^{g+1}` since `M2 ≤ M`, `s ≤ 2^g`, `r ≥ 13g`;
* `4π j (2N)^j/(r t M^j) ≤ (4π j/r) 2^j N^j 2^j/(t M1^j) ≤ 4^g N^j/(tM1^j)`
  using `M ≥ M1/2` (`M1 ≥ 1`), `j ≤ g`, `r ≥ 13g`.
Thus `W_j ≤ 2^{2g+4} max(1, tM2^j/N^j, N^j/(tM1^j))`.
With `t=N^λ`, `M1=N^{μ1}`, `M2=N^{μ2}` this equals
`2^{2g+4} M2^j N^{-min(jμ2, j-λ, λ-j(1-μ1-μ2))}`.
Multiply over `j∈[h,g]` (`T` terms, `T≤g`) to get `2^{4g²}`,
`M2^{∑j}`, `N^{-H}`.

### EXPONENT — `vk_big_exponent : VKBigExponentStatement`

All quantities are explicit.  Suggested bounds (constants chosen so that the
`λ²`-coefficients below have comfortable slack):

* `H_lower`: `H ≥ Σ_{j=h}^{U} min(0.2j, λ-0.55j)` where
  `U = ⌈4λ/3 - 1/2⌉ ≤ g`; on `[h,U]` the `j-λ` branch is never below the
  displayed min for `j ≥ 5λ/4` (and differs by `< 0.4` on at most one term).
  With `m=⌊4λ/3⌋` split at `m` and use the closed forms for sums of linear
  terms; the resulting quadratic inequality gives `H ≥ 0.02153 λ²`.
* `E_upper`: use `k ≤ 1.82λ`, `T ≤ λ/12+2`, `s ≤ 0.0556λ²`,
  `h ≤ 5λ/4+1/2`, `g ≥ 4λ/3-1/2`, `s/(hT) ≥ (T-1)/(2T) ≥ 9/19` (as `T ≥ 19`)
  and `exp(-9/19) ≤ 0.623`.  Then
  `(1/4)η0k² + (1/5)E2 ≤ 0.01614 λ² ≤ 0.0163 λ²`.
* `s_lower`: `s ≥ h(T-1)/2 ≥ λ²/22`.
* `net_lower`: from the first three (`0.0213 - 0.0163 - (2/25)·0.0556 = 0.000552 ≥ 1/2000`).

### PREFACTOR — `vk_big_prefactor : VKBigPrefactorStatement`

For fixed `ρ,θ > 0`, show the `λ`-dependent prefactor
`((5r)^k · k^{θk³} · exp(VKBigLogC2 λ) · 2^{4g²})^{1/(2rs)}` is bounded for
`λ ≥ 220`, `0.499k² ≤ r ≤ ρk²`, `s = VKBigS λ`.  Since
`2rs ≥ 2·0.499·1.8²·(1/22) λ⁴ > 0.147 λ⁴`, it suffices to bound each log term
divided by `λ⁴` (up to a constant):
* `k log(5r) = O_ρ(λ log λ)`;
* `θ k³ log k ≤ θ·6.03·1.12 λ³ log λ`;
* `s²/T ≤ 0.0556²·12 λ³`;
* `10.5 T (log g)²/(D g η²) = (378/D) T g² (log g)²/D?` — explicitly
  `10.5·36/30 · T g² (log g)² ≤ 12.6·0.1646 λ³ (log g)² ≤ 2.08 λ³ (log g)²`
  and `(log g)²/λ ≤ (log 293)²/220` for `λ ≥ 220`;
* the last (possibly positive) term of `VKBigLogC2` is bounded by
  `s(1/η+h)log(1/(10η)) ≤ 0.0556·9.27·1.5 λ^{3.5} log λ`;
* `4g² log 2 ≤ 5λ²`.
All quotients by `λ⁴` are bounded (at worst `O(1)` or `O(θ)` or `O(ρ)`), giving
an explicit positive `K` (e.g. `K = exp(C(θ + |log ρ| + 1))`).

### FINAL — `vk_big_lambda_final : VKExpSumLargeLambdaBigStatement`

Given the statement hypotheses, set `λ = log t/log N` and the parameters above.
Apply `vk_lemma51_reduction` (CC) with `k,r,s,h,g,M1,M2,B` where `r` is obtained
from `vk_vinogradov_integral` (CA) for this `k`; use
`vk_vinogradov_integral_s_lower_half` for `r ≥ 0.499 k²` (hence `r ≥ 13g`, `r ≥ s`).
Bound the three terms of `VKReductionRHS`:

* `2M1M2 = 2N^{9/20}` and `t(M1M2)^{k+1}/(kN^k) ≤ 1` (the exponent is
  `λ - 0.55k + 0.45 ≤ 0.45 - 0.01λ < 0`);
* replace `J_{r,k}` by CA (`k^{θk³} N^{(1/4)η0k²}`), `J_{s,g,h}(B)` by CB
  (`exp(VKBigLogC2 λ) N^{(1/5)(2s - (T/2)(h+g) + E2)}`) using `VKIncompleteCount_mono`
  and `B = VKSmoothSet M2 (M2^η)`, the weight product by WEIGHT, and
  `M2/|B| ≤ M2^{1/5} = N^{1/25}` by SMOOTH.  The `2s` and `(T/2)(h+g)`
  terms cancel (`∑_{j=h}^g j = T(h+g)/2`), giving
  `inner ≤ (5r)^k k^{θk³} exp(VKBigLogC2 λ) 2^{4g²} N^{(1/4)η0k²+(1/5)E2-H}`.
  By PREFACTOR the prefactor is `≤ K`, and by EXPONENT the exponent satisfies
  `1/(25r) + ((1/4)η0k²+(1/5)E2-H)/(2rs) ≤ -(λ²/2000)/(2rs)
   ≤ -1/(737 ρ λ²)`.
Choose `D := 1000*(ρ+1)` and `C := max 2 (max K 1) + 2` (any finite positive
constants absorbing the `N^{0.45}` and constant terms).

## 4. Protection rules

* Do not modify `Specs/VKBigLambda.lean` (installed immutably by this split).
* Never import `Targets.*`; do not write to `Specs/` or `Targets/`; no
  `sorry`/`admit`/`axiom`/`native_decide`/`implemented_by`/`unsafe` in outputs.
* `notes/<CODE>.tex` must be nonempty for each card.
