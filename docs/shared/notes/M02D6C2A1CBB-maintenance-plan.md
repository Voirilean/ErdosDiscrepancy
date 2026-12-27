# M02D6C2A1CBB — maintenance decomposition plan (Ford Lemma 2.3 + (4.11))

Written by session `d28fb678-c254-490d-a6e0-b2146bb537a7` when giving up card
`M02D6C2A1CBB` after publishing maintenance cards (user-authorised route).

## 0. Why maintenance cards

`M02D6C2A1CBB` asks for TWO substantial analytic lemmas in one `PROOF` card:

* `VKSmoothCardUpperStatement` (Ford Lemma 2.3, p. 11): for `0<u`, `(2u)^3 ≤ R`,
  `90000 ≤ (2u)^3`,
  `((VKSmoothSet (R^u) R).card : ℝ) ≤ R^u * (2/u)^u`.
* `VKSmoothCardHalfStatement` (Ford (4.11), p. 40): under the §4 hypotheses
  `60 ≤ k`, `10 ≤ D`, `exp(D k^2) ≤ P`,
  `2/k^3 < η ≤ 1/(2k)`, `18/k ≤ 4 log k/(D k^2 η) ≤ 0.4`,
  `P^{1/3} ≤ Q ≤ P`, one has
  `Q^{1/2} ≤ (VKSmoothSet Q (P^η)).card`.

The card is at `splitDepth = 10` (project max split depth), so it cannot be split
further.  A direct formalisation needs ~1200–1500 new lines of Lean (the upper
bound needs the Rankin/Abel machinery plus a finite Euler product; the lower
bound needs an explicit Chebyshev lower bound for `θ`/`ψ`/`π` and a counting
injection).  This exceeds a single session budget.  Therefore the work is
decomposed into three path-disjoint maintenance cards, after which
`M02D6C2A1CBB` only needs a short final assembly in `SmoothCount.lean`.

The locked target `src/Targets/M02D6C2A1CBB.lean` needs NO change:
`theorem verify_m02d6c2a1cbb : VKSmoothCardBoundsStatement := vk_smooth_card_bounds`.

## 1. Maintenance cards (path-disjoint)

All new files live under
`src/ErdosDiscrepancy/Impl/LogAveragedElliott/ShortSumsAux/HighFreqAux/VKZeroFreeAux/ExpSumLargeLambdaAux/SmoothSystemAux/SmoothCountAux/`
and use the flat namespace
`ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux`
(they may import `...SmoothSystemAux.Defs`, `Mathlib`, and the Selberg dependency).

| card | file | content | depends on |
| --- | --- | --- | --- |
| `FIX_M02D6C2A1CBB_PI` | `SmoothCountAux/PrimeLower.lean` | explicit elementary lower bounds for `ψ`, `θ`, `π` | — |
| `FIX_M02D6C2A1CBB_UPPER` | `SmoothCountAux/Upper.lean` | `def VKSmoothCardUpperStatement`, `theorem vk_smooth_card_upper` | — |
| `FIX_M02D6C2A1CBB_HALF` | `SmoothCountAux/Half.lean` | `def VKSmoothCardHalfStatement`, `theorem vk_smooth_card_half` | `FIX_M02D6C2A1CBB_PI` |

After those three cards enter mainline, re-claim `M02D6C2A1CBB` and write in
`SmoothSystemAux/SmoothCount.lean` only:

```lean
import ...SmoothSystemAux.Defs
import ...SmoothSystemAux.SmoothCountAux.Upper
import ...SmoothSystemAux.SmoothCountAux.Half

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

def VKSmoothCardBoundsStatement : Prop :=
  VKSmoothCardUpperStatement ∧ VKSmoothCardHalfStatement

theorem vk_smooth_card_bounds : VKSmoothCardBoundsStatement :=
  ⟨vk_smooth_card_upper, vk_smooth_card_half⟩

end ...
```

(Definitions `VKSmoothCardUpperStatement` / `VKSmoothCardHalfStatement` must be
exactly the pinned statements of
`docs/shared/notes/M02D6C2A1CB-ford4-split-plan.md` §2.)

## 2. `PrimeLower.lean` blueprint (`FIX_M02D6C2A1CBB_PI`)

The pinned Mathlib (Lean v4.16.0) has `Nat.primeCounting` but NO `Chebyshev`
file.  The sealed dependency `selberg-sieve` has
`Selberg.SieveDensity.chebyshevTheta_le : chebyshevTheta n ≤ n * log 4`
(`import SelbergSieve.Impl.GreenTao.ChenCount.SiftedLower.SieveDensity.MertensFirst`),
plus `log_factorial_ge`, `log_factorial_le`, `log_factorial_eq_sum_primes`.
Available in Mathlib: `padicValNat_factorial : Nat.log p n < b →
padicValNat p n.factorial = ∑ i ∈ Ico 1 b, n / p^i`,
`Nat.factorization_prod_pow_eq_self`, `Real.log_le_rpow_div`.

Suggested API (all over `ℕ`, values in `ℝ`):

```lean
def vkTheta (N : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ)
-- equal by rfl to Selberg.SieveDensity.chebyshevTheta

def vkPsi (N : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (Nat.log p N : ℝ) * Real.log (p : ℝ)
```

Prove:

1. `vkTheta_le : vkTheta N ≤ N * log 4` (from `chebyshevTheta_le`).
2. `vkTheta_le_card_mul_log : vkTheta N ≤ (#primes ≤ N) * log N` for `2 ≤ N`
   (each `log p ≤ log N`).
3. `vkPsi_lower : 2*n*log 2 - 3 ≤ vkPsi (2*n)` for `1 ≤ n`.
   Proof: `log_factorial_ge (2n)` and `log_factorial_le n` give
   `2n log2 - 3 ≤ log ((2n)!/(n!)^2) = log (Nat.choose (2*n) n)`.
   `log_factorial_eq_sum_primes` turns `log choose` into a sum over primes.
   For each prime `p ≤ 2n`, `padicValNat p (2n)! - 2 * padicValNat p n! ≤
   Nat.log p (2n)` (using `padicValNat_factorial` and
   `floor(2n/p^i) - 2*floor(n/p^i) ∈ {0,1}`).
   Summing gives `log choose ≤ vkPsi (2n)`.  (For `p > n`, `padicValNat p n! = 0`.)
4. `vkPsi_sub_vkTheta_le : vkPsi N - vkTheta N ≤ √N * log N` (`2 ≤ N`):
   contribution of prime powers `p^k`, `k≥2`, is `≤ log N` per prime `p ≤ √N`;
   there are at most `√N` such primes.
5. `vkTheta_lower : (N:ℝ)*log 2/2 - 4 - √N * log N ≤ vkTheta N` for `4 ≤ N`.
   Use item 3 with `n = N/2` (or `⌊N/2⌋`): `2n ≥ N-2`, monotonicity of `vkPsi`,
   then item 4.
6. `vkPi_lower : Real.log 2 * (N:ℝ) / 4 / Real.log N ≤
      ((Finset.Icc 1 N).filter Nat.Prime).card` for large `N`
   (e.g. `90000 ≤ N` but `R ≥ k^10 ≥ 60^10` is the actual use).
   From `vkTheta N ≤ (#primes≤N)*log N` and item 5:
   `#primes≤N ≥ (N log2/2 - 4 - √N logN)/log N`
   `≥ (log2/4)*N/log N` once `√N/log N ≥ 16/log2 + 4/log N`.
   For `N ≥ 60^10` use `Real.log_le_rpow_div` with `ε=1/4`:
   `log N ≤ 4 N^{1/4}`, so `√N/logN ≥ N^{1/4}/4 ≥ 60^{2.5}/4 > 6900`.
7. Optional: interval form
   `#primes in (√R,R] ≥ (log2/4)*R/log R` for `R ≥ 60^{10}` via card difference
   and monotonicity of `x/log x` (or direct bounds).

## 3. `Upper.lean` blueprint (`FIX_M02D6C2A1CBB_UPPER`)

Reusable compiled draft of the basic helpers is in
`docs/shared/notes/M02D6C2A1CBB/UpperDraft.lean` (theta, Abel summation
`abel_theta`, MVT bound `gfun_diff_le`; it type-checks as-is in this project).

Fix `0 < u`, `R ≥ (2u)^3 ≥ 90000`.  Then `u > 22.4` and `R ≥ 90000`.
Put `L = log R`, `t = log (2u)`, `z = 2u ≥ 44.8`,
`β = 1 - t/L ∈ [2/3, 1)` (since `L ≥ 3 log(2u) = 3t`).
Let `S = (Finset.Ioc ⌊√R⌋₊ ⌊R⌋₊).filter Nat.Prime`.

Steps:

1. `A := ∑ p ∈ S, (p:ℝ)^(-β)`.
   `|C(R^u,R)| = |VKSmoothSet (R^u) R|`.
2. Abel (`abel_theta` with `g n = gfun β n = n^{-β}/log n`):
   `A ≤ vkTheta b * gfun β b + ∑ n ∈ Ico a b, vkTheta n * (gfun β n - gfun β(n+1))`,
   `a = ⌊√R⌋`, `b = ⌊R⌋`.
   Bound `vkTheta b ≤ b log4 ≤ R log4`; `log b ≥ L - log 2`;
   `b^{1-β} ≤ R^{1-β} = exp t = z`; so boundary `≤ log4 * z/(L-log2)`.
   For the sum use `gfun_diff_le` (`UpperDraft.lean`) and `vkTheta n ≤ n log4`:
   `∑ ≤ log4 * ∑_{n ∈ Ico a b} (β n^{-β}/log n + n^{-β}/log² n)`.
   Extend the range to `[N0,N2]`, `N0=⌈R^{1/2}⌉₊`, `N2=⌈R⌉₊`; the single
   missing endpoint term is `≤ 1/(8u) ≤ 1/100`.
3. Two-block estimate (`s0=1/2, s1=3/4, s2=1`, `N_i = ⌈R^{s_i}⌉₊`,
   `c0 = 301/300`):
   for `A=N_{i-1}, B=N_i`, `n ∈ Ioc A B`:
   * `∑ n^{-β}/log n ≤ (1/log A) ∑ n^{-β}`
     `≤ (1/log A) ∫_A^B x^{-β} dx`
     (`AntitoneOn.sum_le_integral` + `integral_rpow`),
   * `log A ≥ s_{i-1} L`,
   * `B^{1-β} ≤ c0 z^{s_i}`, `A^{1-β} ≥ z^{s_{i-1}}`.
   With `y = z^{-1/4} ∈ [0,2/5]` (use `z ≥ 44.8`) and
   `c0 z^{3/4}-z^{1/2}= z(c0 y-y²)`, `c0 z-z^{3/4}=z(c0-y)`:
   ```lean
   T1 := ∑ n ..., n^{-β}/log n   ≤ z/t * F y
   T2 := ∑ n ..., n^{-β}/log² n  ≤ z/(L*t) * G y
   F y := 2*(c0*y-y^2) + (4/3)*(c0-y)       -- ≤ 7/5 for y∈[0,2/5]
   G y := 4*(c0*y-y^2) + (16/9)*(c0-y)      -- ≤ 21/10 for y∈[0,2/5]
   ```
   `F ≤ 7/5` follows from
   `7/5 - F y = 450*(y-101/600)^2 + const > 0`; `G ≤ 21/10` from completing
   the square at `y=503/1800`.  Both are `nlinarith` with one `sq_nonneg`.
4. Euler product / box sum: `B := ⌊R^u⌋₊`.  Every `n ∈ C(R^u,R)` has all prime
   divisors in `S` and factorization exponents `< B+1`.  Use
   `Finset.prod_univ_sum` and injectivity of the exponent-to-integer map
   (via `factorization_prod_prime_pow` in
   `...ShortSumsAux.LowFreqBound.HalaszProp.Defs`,
   or `Nat.factorization_prod_pow_eq_self`) to get
   ```
   ∑ n ∈ C(R^u,R), n^{-β} ≤ ∏ p ∈ S, ∑ a ∈ range (B+1), p^{-β*a}
                              ≤ ∏ p ∈ S, (1 - p^{-β})⁻¹
   ≤ exp (∑ p ∈ S, p^{-β}/(1-p^{-β}))
   ```
   (geometric series bound via `geom_sum_eq`, `div_le_iff₀`).
   For `p ∈ S`, `p ≥ 300` and `β ≥ 2/3`, so `x=p^{-β} ≤ 300^{-2/3} < 1/40` and
   `-log(1-x) ≤ x/(1-x) ≤ x + (40/39)*x²`.
   Also `∑_{p ∈ S} p^{-2β} ≤ ∑_{n>300} n^{-4/3} ≤ 3*300^{-1/3} ≤ 1/2`
   (`AntitoneOn.sum_le_integral` on `x^{-4/3}`).
   Hence `∏(1-p^{-β})⁻¹ ≤ exp (A + 0.52)`.
5. Therefore `|C(R^u,R)| ≤ R^{uβ} * exp(A+0.52)`, and it suffices to prove
   `A + 0.52 ≤ log4 * z/2` (since `R^{1-β}=z`, `u=z/2`,
   `R^{u(1-β)} (2/u)^u = exp(u t - u log(u/2)) = exp(u log4) = exp(log4*z/2)`).
6. Final numerical inequality.  From steps 2–3 it suffices:
   ```
   log4 * z/(L-log2) + log4*(β*z*F/t + z*G/(L*t)) + log4/100 + 0.52
       ≤ log4 * z/2
   ```
   (using `F≤7/5, G≤21/10`).  Note `t ≥ 3.7`, `L ≥ 3t`.
   Split cases `L ≤ 5t` (then `β ≤ 4/5`, denominators `≥ 3t`) and `L ≥ 5t`
   (then `β ≤ 1`, denominators `≥ 5t`).  After dividing by `z` it suffices to
   show for `t ≥ 3.7`:
   * `L ≤ 5t`: `1/(3t-log2) + (4/5)(7/5)/t + (21/10)/(3t²) + 0.39/z ≤ 1/2`
     (at `t=3.7,z=44.8` the left side is `≈0.459`);
   * `L ≥ 5t`: `1/(5t-log2) + (7/5)/t + (21/10)/(5t²) + 0.39/z ≤ 1/2`
     (at `t=3.7,z=44.8` the left side is `≈0.474`).
   Both left sides are decreasing in `t` and in `z`; prove with rational
   bounds (`log2 ≤ 0.7` from `Real.log_two_lt_d9`) and
   `3.7 ≤ t` from `z ≥ 44.8`.
   For `3.7 ≤ t` use `exp(3.7) ≤ 44.8`: with `Real.exp_one_lt_d9` and
   `Real.exp_bound'` applied to `7/10` (`n=4`), `exp(3.7) = (exp 1)^3 * exp(7/10)
   ≤ 2.7182818286^3 * 2.0147 < 44.8`.

## 4. `Half.lean` blueprint (`FIX_M02D6C2A1CBB_HALF`)

Assume all hypotheses of `VKSmoothCardHalfStatement`; write `R = P^η`,
`L = log R`, `u = ⌊log Q / log R⌋₊`, `S = primes in (√R,R]`, `M = S.card`,
`n1 = ⌊√R⌋`, `n2 = ⌊R⌋`.

1. Positivity: `P ≥ exp(D k^2) > 1`, `R > 0`, `Q > 0`.
   `log P ≥ D k²`; hypothesis `4 log k/(D k² η) ≤ 0.4` gives
   `D k² η ≥ 10 log k`; hence `log R = η log P ≥ 10 log k`, so
   `R ≥ k^{10} ≥ 60^{10}`.
   Also `D k² η ≤ (4 k log k)/18` (from `18/k ≤ ...`), so
   `η ≤ 2 log k/(9D k) ≤ 1/(2k)` is already assumed.
2. `log R = η log P`, `log Q ∈ [(1/3) log P, log P]`.  Therefore
   `Lq/Lr = log Q/log R ∈ [1/(3η), 1/η]`, and with `2/k^3 < η ≤ 1/(2k)`:
   `40 ≤ 2k/3 ≤ u ≤ k^3/2`.
   Also `R^u ≤ Q` (as `u ≤ log Q/log R`) and `u ≥ 1`.
3. Prime-count lower bound in the interval:
   `M ≥ (log2/2) R/log R - (2 log2+3)/log R - 2√R`
   `≥ (log2/4) R/log R ≥ (log2/4) R/L`
   using `vkPi_lower`-style bounds from `PrimeLower.lean` at `n2` and
   `π(⌊√R⌋) ≤ √R`; and `R ≥ 60^{10}` gives `√R/log R ≥ R^{1/4}/4 ≥ 6900`.
4. Counting: let `T = S.powersetCard u`.  `T.card = Nat.choose M u`.
   Map `Φ : T → ℕ`, `Φ A = ∏ p∈A, p`.
   * `Φ A ≤ R^u ≤ Q` (each `p ≤ R`), hence `Φ A ∈ VKSmoothSet Q R`:
     any prime `q | Φ A` divides some `p∈A` (`Prime.dvd_finset_prod_iff`),
     so `q=p∈S`, giving `√R < q ≤ R`; `Φ A ≥ 1`.
   * `Φ` is injective on `T`: if `∏A = ∏B`, any `p∈A` divides `∏B`, hence
     divides some `q∈B`; both prime ⇒ `p=q`, so `A⊆B`; symmetrically.
   Thus `(VKSmoothSet Q R).card ≥ Nat.choose M u` (`Finset.card_le_card_of_injOn`,
   `Finset.card_powersetCard`).
5. Binomial lower bound: for `2u ≤ M`,
   `Nat.choose M u ≥ (M/(2u))^u`.
   Proof: `Nat.choose_eq_descFactorial_div_factorial` (cast to `ℝ`),
   `Nat.descFactorial_eq_prod_range`, each factor `M-i ≥ M/2` for `i<u≤M/2`,
   and `Nat.factorial_le_pow : u! ≤ u^u`.
6. Chain:
   `Nat.choose M u ≥ (M/(2u))^u ≥ ((log2/8)*R/(u log R))^u`
   `≥ R^{(u+1)/2} ≥ Q^{1/2}`.
   The middle inequality follows by taking logs; it suffices to show
   `(1/2 - 1/(2u)) L - log u - log L + log(log2/8) ≥ 0`.
   * `L ≥ 10 log k`, `u ≤ k³/2`, `u ≥ 40`.
   * monotonicity in `L` reduces to `L0 = 10 log k`: for `L≥L0`,
     `(L-L0)(1/2 - 1/(2u) - 1/L0) ≥ 0` because `1/2-1/80 > 1/40`.
   * at `L0`: `log u ≤ 3 log k`, `log L0 = log(10 log k) ≤ log k`
     (since `10 log k ≤ k` for `k ≥ 60`), and
     `(1/2-1/80)*10 log k = (39/8) log k`; need
     `0.875 log k ≥ log(8/log2)`.  Use `log k ≥ 4` (`exp 4 < 60`) and
     `log(8/log2) ≤ 2.5` (`8/log2 < exp(5/2)`, from
     `Real.log_two_gt_d9` and `Real.exp_one_gt_d9`).
   * `Q^{1/2} ≤ R^{(u+1)/2}` because `u > log Q/log R - 1`.
   Provides `Q^{1/2} ≤ Nat.choose M u ≤ |VKSmoothSet Q R|`.

## 5. Final assembly for `M02D6C2A1CBB`

`SmoothCount.lean` imports `Defs`, `Upper`, `Half`; defines
`VKSmoothCardBoundsStatement := VKSmoothCardUpperStatement ∧
VKSmoothCardHalfStatement` and proves it as
`⟨vk_smooth_card_upper, vk_smooth_card_half⟩`.  Target
`src/Targets/M02D6C2A1CBB.lean` then resolves unchanged.


## 6. Cards actually created by session d28fb678

* `FIX_M02D6C2A1CBB_PI` (READY, priority 1995) — `SmoothCountAux/PrimeLower.lean`.
* `FIX_M02D6C2A1CBB_UPPER` (READY, priority 1994) — `SmoothCountAux/Upper.lean`.
* `FIX_M02D6C2A1CBB_HALF` (BLOCKED on `_PI`, priority 1993) —
  `SmoothCountAux/Half.lean`.

`docs/shared/notes/M02D6C2A1CBB/UpperDraft.lean` contains the already
type-checked base lemmas (`vkTheta`, `vkTheta_le`, `vkTheta_natCast`,
`vkTheta_diff`, `telescope_Ioc`, `abel_theta`, `gfun_hasDerivAt`,
`gfun_diff_le`) that can be pasted verbatim into `Upper.lean`.
