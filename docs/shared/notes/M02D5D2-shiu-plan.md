# M02D5D2 split plan: Shiu's Brun–Titchmarsh bound (GHS Lemma 2.3, q=1, κ=1)

Source paper: P. Shiu, *A Brun–Titchmarsh theorem for multiplicative functions*,
J. Reine Angew. Math. **313** (1980), 161–170.
PDF of the article (10 pages, journal pp. 161–170) uploaded at
`docs/shared/papers/Shiu1980-BrunTitchmarshMultiplicative.pdf`.
GHS (Granville–Harper–Soundararajan, arXiv:1706.03749) Lemma 2.3, p. 9, is exactly
Theorem 1 of Shiu with `q = 1`, `z = x`, `κ = 1`, full interval.

Target of card `M02D5D2` (`ghsShiu : GHSShiuStatement` in
`.../HalaszProp/Shiu.lean`):

```
∃ C > 0, ∀ (g : ℕ → ℝ) (x : ℝ),
  IsCompletelyMultiplicative (fun n => (g n : ℂ)) →
  (∀ n ≥ 1, 0 ≤ g n ∧ g n ≤ 1) → 2 ≤ x →
  ∑_{n ≤ ⌊x⌋} g n ≤ C * (x / log x) * exp (∑_{p ≤ x} g p / p).
```

The proof follows Shiu's Theorem 1 (special case `k = 1`, `a = 1`, `y = x`, `β = 0`),
with the following simplifications that are valid because `g` is completely multiplicative
with `0 ≤ g ≤ 1` (so `g n ≤ 1` pointwise, `A₁ = 1`, and no `Ω(n)`/condition (ii) is needed):

* take `z := x^(1/10)` (Shiu's `z = y^(α/10)` with `y = x`, `α = 1/2` up to constants),
* use `g n ≤ 1` to bound all counting classes `II`, `III` trivially (no `f(n) ≪ n^ε`),
* use `0 ≤ g ≤ 1` and complete multiplicativity for the `g`-weighted classes `I`, `IV`.

The proof is split into five independent child cards (all `PROOF`, in the new
sub-directory `.../HalaszProp/Shiu/` and namespace
`ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound.ShiuAux`):

| code | file | deps | content |
| --- | --- | --- | --- |
| M02D5D2A | `Shiu/SelbergBound.lean` | — | Selberg upper bound sieve: `Φ(X,Z) ≪ X/log Z + Z²` |
| M02D5D2B | `Shiu/PrimeAux.lean` | — | Chebyshev-type prime sums `∑ log p/p`, `∑ 1/log p`, `∑ 1/p²` |
| M02D5D2C | `Shiu/RankinAux.lean` | A, B | Rankin/Euler-product lemmas (Shiu Lemmas 1, 3, 4) |
| M02D5D2D | `Shiu/Prefix.lean` | — | greedy prefix decomposition `n = b · d` |
| M02D5D2E | `Shiu/MainLarge.lean` | A, B, C, D | class I–IV estimates and the large-`x` theorem |

The parent `M02D5D2` then only has to absorb the range `2 ≤ x ≤ X₀` into the constant.

Notation used below:
`Φ(X,Z) := #{n ∈ [1, ⌊X⌋] : q(n) > Z}` (i.e. all prime factors of `n` exceed `Z`;
equivalently `yRough Z n` from `HalaszProp/Defs.lean`; `n = 1` is included),
`Ψ(X,Y) := #{n ∈ [1, ⌊X⌋] : all prime factors of n are ≤ Y}`.
`q(n)` (resp. `p(n)`) is the least (resp. greatest) prime factor of `n` for `n ≥ 2`.

## M02D5D2A — Selberg upper bound (`SelbergBound.lean`)

Contract (target):

```
∃ C > 0, ∀ X ≥ 0, ∀ Z ≥ 2,
  (shiuRoughCount X Z : ℝ) ≤ C * (X / Real.log Z + Z ^ 2),
shiuRoughCount X Z := ((Finset.Icc 1 ⌊X⌋₊).filter (fun n => yRough Z n)).card
```

This is Shiu's Lemma 2 with `k = 1`, `a = 1`:
`Φ(x,y;z) ≤ y/(φ(k) log z) + z²` (p. 164 of the paper, "simplest Selberg upper bound
sieve method", Halberstam–Richert p. 104).

Suggested proof (self-contained, in the same style as the mainline
`ErdosDiscrepancy.Impl.LogAveragedElliott` files):
Let `R := ⌊Z⌋₊`, `D := {d ∈ Icc 1 R | Squarefree d}`, `G := ∑_{d∈D} 1/φ(d)`.
1. `G = Selberg.sieveG (fun _ : Fin 1 => 1) (fun _ => 0) R` (use
   `Selberg.identity_form_sieveH` from
   `SelbergSieve.Impl.GreenTao.SieveComparison.IdentityForm.Main`;
   `sieveH` with `a=1,b=0` is `μ²(d)/φ(d)`), hence by
   `Selberg.identity_sieveG_log_bound`
   (`SelbergSieve.Impl.GreenTao.SieveComparison.Normalizer.Main`)
   one has `|G - log R| ≤ Cg` for all `R ≥ 2`, so `G ≥ (1/2) log R` for `R ≥ R₁`.
2. Optimal weights (all `d ∈ D`):
   `λ_d := (μ(d) * d / G) * ∑_{e ∈ D, d ∣ e} μ(e/d) * μ(e) / φ(e)`,
   `λ_d := 0` for `d ∉ D`. Then `λ_1 = 1`.
   (Equivalently `λ_d = (μ(d)/G) * (d/φ(d)) * ∑_{k : d k ∈ D} 1/φ(k)`.)
   Prove:
   * for `e ∈ D`: `Y_e := ∑_{d∈D, e∣d} λ_d/d = μ(e)/(G φ(e))`;
   * `∑_{d₁,d₂∈D} λ_{d₁} λ_{d₂} / lcm(d₁,d₂) = ∑_{e∈D} φ(e) Y_e² = 1/G`
     (use `gcd(d₁,d₂) = ∑_{e ∣ gcd} φ(e)`);
   * `|λ_d| ≤ 1` for `d ∈ D`, using `d/φ(d) = ∑_{m∣d} 1/φ(m)` for squarefree `d`:
     `|λ_d| ≤ (1/G) ∑_{m∣d} ∑_{k : dk∈D} 1/φ(mk) ≤ (1/G) ∑_{n∈D} 1/φ(n) = 1`.
3. Selberg inequality: for every `n ≥ 1`,
   `1_{yRough Z n} ≤ (∑_{d∈D, d∣n} λ_d)^2` (if `n` is `Z`-rough, the only `d ∈ D`
   dividing `n` is `d = 1`, and `λ_1 = 1`; otherwise the square is nonnegative).
   Sum over `n ∈ Icc 1 ⌊X⌋₊`:
   `Φ(X,Z) ≤ ∑_{d₁,d₂∈D} λ_{d₁}λ_{d₂} ⌊⌊X⌋₊ / lcm(d₁,d₂)⌋`
   `≤ ⌊X⌋₊ / G + |D|² ≤ X/G + R²`
   (use `|⌊N/L⌋ - N/L| ≤ 1` and `|λ_d| ≤ 1`).
   Conclude using `G ≥ (1/2) log R` and `R ≤ Z`, `log R ≥ (1/2) log Z` for `Z ≥ 4`;
   the bounded range `2 ≤ Z ≤ 4` (and the small-`R` range) is absorbed into `C` by the
   trivial bound `Φ(X,Z) ≤ ⌊X⌋₊ + 1`.

## M02D5D2B — Chebyshev-type prime sums (`PrimeAux.lean`)

Contracts (target is the conjunction):

```
A1. ∃ C > 0, ∀ y ≥ 2,
      ∑_{p ∈ (Icc 2 ⌊y⌋₊).filter Prime} log p / p ≤ C * log y
A2. ∃ C > 0, ∀ y ≥ 2,
      ∑_{p ∈ (Icc 2 ⌊y⌋₊).filter Prime} 1 / log p ≤ C * y / (log y)^2
A3. ∀ Y ≥ 1, ∀ N : ℕ, ∑_{n ∈ Ioc ⌊Y⌋₊ N} 1/n² ≤ 2 / Y
A4. ∀ N : ℕ, ∑_{n ∈ Icc 2 N} 1/n² ≤ 1
A5. ∀ N : ℕ, ∑_{p ∈ (Icc 2 N).filter Prime} 1/p² ≤ 1
```

Suggested proofs (all elementary; no PNT needed):
`Selberg.SieveDensity.chebyshevTheta_le` (`SelbergSieve.Impl.GreenTao.ChenCount.SiftedLower.SieveDensity.MertensFirst`)
gives `∑_{p ≤ n} log p ≤ n log 4` for all `n : ℕ`.
* A1: dyadic blocks `(2^{j-1}, 2^j]`: for `p > 2^{j-1}`, `log p / p ≤ log p / 2^{j-1}`;
  the block contributes `≤ θ(2^j)/2^{j-1} ≤ 2 log 4`. Summing `j = 1..⌈log₂ y⌉` gives
  `O(log y)`.
* A2: dyadic blocks `(2^{j-1}, 2^j]`, `j ≥ 2`: `1/log p ≤ 1/((j-1) log 2)`, while
  `#(block) ≤ θ(2^j)/((j-1) log 2)`, so block contribution `≤ 2^j log 4 / ((j-1) log 2)^2`.
  The sum over `j ≤ m` is `O(2^m/m²)` (split `j ≤ m/2` / `j > m/2` and use geometric
  decay), and `y ≥ 2^{m-1}`, `m ≥ log₂ y`. Small `y` absorbed in the constant.
* A3: telescope `1/n² ≤ 1/(n(n-1)) = 1/(n-1) - 1/n` from `n = ⌊Y⌋₊ + 1` to `N`.
* A4/A5: same telescope from `n = 2` gives `≤ 1`; A5 follows from A4 (subset).

## M02D5D2C — Rankin / Euler-product lemmas (`RankinAux.lean`, imports A and B)

Contracts (target is the conjunction; `g : ℕ → ℝ` always satisfies
`IsCompletelyMultiplicative (fun n => (g n : ℂ))` and `∀ n ≥ 1, 0 ≤ g n ∧ g n ≤ 1`):

```
C1 (Rankin, Shiu Lemma 1 tool):
  ∀ z w δ : ℝ, 2 ≤ z → 2 ≤ w → 0 < δ → δ ≤ 1 →
    (Ψ(z,w) : ℝ) ≤ exp ( δ * log z
                        + (1/δ) * ∑_{p ∈ (Icc 2 ⌊w⌋₊).filter Prime} 1/log p )
C2 (Shiu Lemma 3):
  ∃ C > 0, ∀ g, ∀ z ≥ 2,
    ∑_{n ∈ Icc 1 ⌊z⌋₊} g n / n ≤ C * exp (∑_{p ∈ (Icc 2 ⌊z⌋₊).filter Prime} g p / p)
C3 (Shiu Lemma 4):
  ∃ C > 0, ∃ z₀ ≥ 2, ∀ g, ∀ z ≥ z₀, ∀ r ≥ 2,
    r ≤ log z / log (log z * log (log z)) →
    ∑_{b ∈ (Icc 1 ⌊z⌋₊).filter (fun b =>
        z^(1/2) ≤ b ∧ ∀ p prime, p ∣ b → p ≤ z^(1/r))}
      g b / b ≤ C * exp (∑_{p ≤ z} g p / p) * exp (-(r * log r / 16))
```

Suggested proofs:
* C1: `Ψ(z,w) ≤ z^δ * ∏_{p ≤ w} (1 - p^{-δ})^{-1}` (expand `n^δ ≤ z^δ` and the finite
  geometric products up to exponent `z`), then
  `-log(1 - p^{-δ}) ≤ p^{-δ}/(1 - p^{-δ}) = 1/(p^δ - 1) ≤ 1/(δ log p)` (using
  `e^{δ log p} - 1 ≥ δ log p`).
* C2: `∑_{n ≤ z} g n / n ≤ ∏_{p ≤ z} (1 - g p / p)^{-1}` (finite geometric expansion),
  and `-log(1 - x) ≤ x + x²` for `0 ≤ x ≤ 1/2` together with
  `∑_p (g p / p)^2 ≤ ∑_{n≥2} 1/n² ≤ 1` (B-A4) gives the constant.
* C3: Let `y := z^(1/r)` and `δ := 1 - r * log r / (4 * log z)` (so `3/4 ≤ δ ≤ 1`).
  Using `b ≥ z^(1/2)` and `1 - δ > 0`
  `∑_{b ≥ z^(1/2)} g b / b ≤ z^(-(1-δ)/2) * ∑_{b smooth ≤ z} g b / b^δ
   ≤ z^(-(1-δ)/2) * ∏_{p ≤ y} (1 - g p / p^δ)^{-1}`.
  Then `log ∏ ... ≤ ∑_{p ≤ y} g p / p + ∑_{p ≤ y} (1-δ) log p / p^δ + O(1)`
  (use `-log(1-x) ≤ x + x²` and `1/(p^δ) - 1/p = (p^{1-δ}-1)/p`);
  `∑_{p ≤ y} log p / p^δ ≤ y^{1-δ} ∑_{p ≤ y} log p / p ≤ C y^{1-δ} log y` (B-A1);
  `(1-δ) log y = log r / 4`, `y^{1-δ} = r^{1/4}`, so this term is
  `O(r^{1/4} log r) ≤ r log r / 32` for `r ≥ R₁`; the finitely many `2 ≤ r < R₁`
  are absorbed into `C`. Note `-(1-δ)/2 * log z = -r log r / 8`.
  (Also `r log r ≤ log z` follows from the hypothesis for large `z`; check `r log r/16`
  slack: `-r log r/8 + C r^{1/4} log r ≤ -r log r/16` once `r ≥ R₁`.)

## M02D5D2D — Prefix decomposition (`Prefix.lean`)

The greedy decomposition of Shiu (5.2), p. 166: for `n > z > 1` write `n = b d` where
`b` is the maximal divisor of `n` with `b ≤ z` and all prime factors of `b` smaller than
all prime factors of `n/b` (prefix of the ordered prime factorization).

Contract (target, pure arithmetic):

```
∀ z n : ℝ → ℕ, 1 ≤ z → 1 ≤ n →
  ∃ b d : ℕ,
    b ∣ n ∧ b * d = n ∧ 1 ≤ b ∧ b ≤ z ∧
    (∀ p q, p.Prime → p ∣ b → q.Prime → q ∣ d → p < q) ∧
    (d = 1 ∨ (b * (Nat.minFac d)^(n.factorization (Nat.minFac d)) > z ∧
              Nat.Prime (Nat.minFac d) ∧ Nat.minFac d ∣ d ∧
              ∀ q, q.Prime → q ∣ d → Nat.minFac d ≤ q ∧
                (Nat.minFac d)^(n.factorization (Nat.minFac d)) ∣ n))
```

The file may define the explicit function
`shiuPrefixSet z n := n.divisors.filter (fun b => b ≤ z ∧ ∀ p∈b.primeFactors, ∀ q∈(n/b).primeFactors, p < q)`,
`shiuPrefix z n := if h : (shiuPrefixSet z n).Nonempty then (shiuPrefixSet z n).max' h else 1`,
`shiuCoPrefix z n := n / shiuPrefix z n` and prove the contract for them, or prove
existence directly. Useful facts: `Nat.minFac_prime`, `Nat.minFac_dvd`,
`Nat.minFac_le_of_dvd`; `1 ∈ shiuPrefixSet z n`; maximality of `shiuPrefix` gives
`b * (Nat.minFac d)^(n.factorization (Nat.minFac d)) > z` (otherwise multiplying `b` by the
least prime power of `d` gives a larger member of `shiuPrefixSet`).
Consequences used by `MainLarge`: for `z < n`, `d ≥ 2`, `Nat.minFac d` is the least prime
factor of `d`, all primes of `b` are `< Nat.minFac d`, and `g n = g b * g d`.

## M02D5D2E — Class bounds + large-`x` theorem (`MainLarge.lean`, imports A,B,C,D)

Contract (target):

```
∃ C > 0, ∃ X₀ ≥ 2, ∀ (g : ℕ → ℝ) (x : ℝ),
  IsCompletelyMultiplicative (fun n => (g n : ℂ)) →
  (∀ n ≥ 1, 0 ≤ g n ∧ g n ≤ 1) → X₀ ≤ x →
  ∑_{n ∈ Icc 1 ⌊x⌋₊} g n ≤ C * (x / log x) *
    exp (∑_{p ∈ (Icc 2 ⌊x⌋₊).filter Prime} g p / p)
```

Proof outline (Shiu §5, pp. 166–169), with `z := x^(1/10)` and
`W := log x * log log x`; `X₀` is chosen large enough for all inequalities below.

1. Split `n ≤ x` into `n ≤ z` (contribution `≤ z ≤ x/log x`) and `n > z`.
   For `n > z` use the Prefix decomposition `n = b d` (D), with `d ≥ 2`,
   `q := Nat.minFac d` the least prime factor of `d` and `b ≤ z`,
   `b * q^(n.factorization q) > z`, all primes of `b` `< q`.
2. Define the four classes:
   * I: `z^(1/2) < q`;
   * II: `q ≤ z^(1/2)` and `b ≤ z^(1/2)`;
   * III: `q ≤ W` and `z^(1/2) < b`;
   * IV: `W < q ≤ z^(1/2)` and `z^(1/2) < b`.
3. Class I: by injectivity of `n ↦ (b,d) = (b_n,d_n)`,
   `∑_{n∈I} g n ≤ ∑_{b ≤ z} g b * Φ(x/b, z^(1/2))`;
   apply A: `≤ C_A ∑_b g b (2 x/(b log z) + z)`;
   apply C2 (with `z`): `≤ C (x / log z) exp(∑_{p≤z} g p/p) + C z²`;
   use `log z = (1/10) log x` and `z² = x^(1/5) ≤ x/log x`.
4. Class II: `b ≤ z^(1/2)` and `q ≤ z^(1/2)` imply
   `q^(n.factorization q) > z/b ≥ z^(1/2)`. For a prime `p ≤ z^(1/2)` let
   `s_p :=` least `s ≥ 1` with `p^s > z^(1/2)`. Every `n ∈ II` is divisible by
   `q^(s_q)` for some prime `q ≤ z^(1/2)`, so
   `#II ≤ ∑_{p ≤ z^(1/2)} (x / p^{s_p} + 1)`.
   Split primes `p ≤ z^(1/4)` (each `1/p^{s_p} < z^(-1/2)`, at most `z^(1/4)` primes)
   and `p > z^(1/4)` (`s_p ≥ 2`, `∑ 1/p² ≤ 2 z^(-1/4)` by B-A3), getting
   `∑ p^{-s_p} ≤ 3 z^(-1/4)`; hence
   `∑_{n∈II} g n ≤ #II ≤ 3 x z^(-1/4) + z^(1/2) ≪ x/log x` (since `g ≤ 1`).
5. Class III: all primes of `b` are `< q ≤ W`, so `b` is `W`-smooth with
   `z^(1/2) < b ≤ z`. But `g ≤ 1`, so
   `∑_{n∈III} g n ≤ #III ≤ ∑_{b ∈ (z^(1/2), z], W-smooth} (x/b + 1)
    ≤ x z^(-1/2) Ψ(z, W) + z`.
   Apply C1 with `w = W ≥ log z * log log z` and `δ = (log log x)^(-1/2)` plus B-A2:
   `Ψ(z, W) ≤ exp(δ log z + (1/δ) C_B W/(log W)^2) ≤ z^(1/4)` for large `x`
   (because `δ log z = 0.1 log x / √(log log x)` and
   `(1/δ) W / (log W)^2 ≤ C' log x / √(log log x)`). Hence
   `∑_{n∈III} g n ≤ x z^(-1/4) + z ≪ x/log x`.
6. Class IV: for each integer `r` with `2 ≤ r ≤ r₀ := ⌊log z / log W⌋`, let
   `IV_r := {n ∈ IV : z^(1/(r+1)) < q ≤ z^(1/r)}`.
   These cover class IV: for `n ∈ IV`, let `r` be the least integer `≥ 2` with
   `q > z^(1/(r+1))`; then `q ≤ z^(1/r)` and `r ≤ r₀` since
   `W > z^(1/(r₀+1))`.
   For `n ∈ IV_r`, all primes of `b` are `≤ z^(1/r)` and all primes of `d` exceed
   `z^(1/(r+1))` (since `q > z^(1/(r+1))`). Hence
   `∑_{n∈IV_r} g n ≤ ∑_{b ∈ B_r} g b * Φ(x/b, z^(1/(r+1)))`, where
   `B_r := {b ∈ (z^(1/2), z] : all prime factors of b ≤ z^(1/r)}`.
   Apply A and C3:
   `≤ C_A [ (r+1)(x/log z) ∑_{b∈B_r} g b/b + z^{2/(r+1)} ∑_{b∈B_r} g b ]`
   `≤ C_A C_C (r+1)(x/log z) exp(∑_{p≤z} g p/p) exp(-r log r/16) + C_A z · z^{2/(r+1)}`.
   Summing over `2 ≤ r ≤ r₀`: `∑_{r≥2} (r+1) exp(-r log r/16) < ∞` and
   `∑_{r=2}^{r₀} z^{1 + 2/(r+1)} ≤ r₀ z^{5/3} ≪ x/log x`.
   As `log z = (1/10) log x` and `∑_{p≤z} g p/p ≤ ∑_{p≤x} g p/p`, the class IV
   contribution is `O((x/log x) exp(∑_{p≤x} g p/p))`.
7. Combine the five contributions (`n ≤ z`, I, II, III, IV) into the contract.

## Parent card (`Shiu.lean`)

Given `shiu_large` from M02D5D2E with constants `C₁, X₀`:
set `C := max C₁ (Real.log X₀)` (positive since `C₁ > 0` and `X₀ ≥ 2`).
For `2 ≤ x < X₀`, use `g n ≤ 1`:
`∑_{n ≤ ⌊x⌋} g n ≤ ⌊x⌋₊ ≤ x ≤ (x / log x) * log X₀ ≤ C (x / log x) exp(∑_{p≤x} g p/p)`
because `log x ≤ log X₀` and `exp(·) ≥ 1`.
This yields `ghsShiu : GHSShiuStatement`.

## Useful mainline / upstream declarations

* `ErdosDiscrepancy.Specs.Statements.IsCompletelyMultiplicative`
* `ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound.yRough` (`HalaszProp/Defs.lean`)
* `Selberg.identity_sieveG_log_bound`
  (`SelbergSieve.Impl.GreenTao.SieveComparison.Normalizer.Main`)
* `Selberg.identity_form_sieveH`
  (`SelbergSieve.Impl.GreenTao.SieveComparison.IdentityForm.Main`)
* `Selberg.chebyshevTheta_le`
  (`SelbergSieve.Impl.GreenTao.ChenCount.SiftedLower.SieveDensity.MertensFirst`)
* `Selberg.chebyshev_psi_linear_bound`
  (`SelbergSieve.Impl.GreenTao.ChenCount.TripleAmbient.PNT.Chebyshev`)
* `Nat.minFac_prime`, `Nat.minFac_dvd`, `Nat.minFac_le_of_dvd`
* The project already contains related Rankin/Euler-product/Mertens lemmas in
  `ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux.*`
  (`halaszMertensProduct`, `norm_halaszEulerProduct_le_deficit`, etc.) which may be
  reused or imitated.
