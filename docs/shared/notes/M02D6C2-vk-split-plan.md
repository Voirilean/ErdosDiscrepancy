# M02D6C2 — split plan: Vinogradov–Korobov input + twisted Perron conversion

## 0. Authoritative statement of M02D6C2 (after `FIX_M02D6C2_SEGMENT`)

The original split that created `M02D6C2` used an **all-primes** statement, which is
strictly stronger than the cited literature and not available from the pinned
`selberg-sieve` dependency.  Maintenance card `FIX_M02D6C2_SEGMENT` replaced it by the
paper-faithful **truncated prime segment** `PrimeExpSumStatement`; that definition is now
in mainline `src/ErdosDiscrepancy/Impl/LogAveragedElliott/ShortSumsAux/HighFreqAux/PrimeExpSum.lean`
and is the unique authoritative contract (the older text in the M02D6C2 card description is
obsolete):

```lean
namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

def PrimeExpSumStatement : Prop :=
  ∀ θ A η : ℝ, (2 / 3 : ℝ) < θ → θ < 1 → 0 < A → 0 < η →
    ∃ X₀ : ℝ, 1 < X₀ ∧
      ∀ X τ : ℝ, X₀ ≤ X →
        (Real.log X) ^ (20 : ℝ) ≤ |τ| → |τ| ≤ A * X →
        ‖∑ p ∈ (Finset.Ioc ⌊Real.exp ((Real.log X) ^ θ)⌋₊ ⌊X⌋₊).filter Nat.Prime,
            (p : ℂ) ^ (-(1 : ℂ) + (τ : ℂ) * Complex.I)‖
          ≤ η * ∑ p ∈ (Finset.Icc 2 ⌊X⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
```

## 1. Why a split is needed

The paper route is Matomäki–Radziwiłł, *A note on the Liouville function in short intervals*,
arXiv:1502.02374, Lemma 2 (pp. 3–4), specialized to `P = exp((log X)^θ)`, `Q = X`, `t = τ`:

> for `exp((log X)^θ) ≤ P ≤ Q ≤ X` with `θ > 2/3` and `|t| ≤ X`,
> `∑_{P < p ≤ Q} p^{-1-it} ≪ log X/(1+|t|) + (log X)^{-A}`.

The proof uses the **Vinogradov–Korobov zero-free region** for `ζ`:
for `|t| ≥ 10`,
`ζ(σ + it) ≠ 0` for `σ ≥ 1 - c / ((log |t|)^{2/3} (log log |t|)^{1/3})`,
together with the logarithmic-derivative bound `|ζ'/ζ(σ+it)| ≪ log^{O(1)}|t|` in this region
(see Tao, arXiv:1509.05363, proof of Lemma 4.1 and its footnote; Montgomery, *Topics in
Multiplicative Number Theory*, §9.5; Ford, *Zero-free regions for the Riemann zeta function*,
arXiv:1910.08205; Khale, arXiv:2210.06457, Appendix B; Leong, arXiv:2405.04869).

The pinned dependency `.deps/selberg-sieve` only provides the **classical** `1/log`
zero-free regions (`Selberg.ZeroFreeRegion.zero_free_riemannZeta`,
`Selberg.dirichlet_LFunction_classical_zero_free`) and the classical `ζ'/ζ` bound on `Re > 1`
(`Selberg.zeta_log_deriv_real_bound`).  The exponent `2/3` is exactly the threshold here:
with a region of width `δ = c/(log H)^γ`, the contour shift in `s` decays by
`P^{-δ} = exp(-δ (log X)^θ)`, which tends to `0` iff `θ > γ`; since the statement quantifies
all `θ ∈ (2/3, 1)`, one needs `γ ≤ 2/3` (up to the `(log log H)^{-1/3}` factor).
Hence the classical `1/log` region is insufficient and the `2/3` VK input must be built.

The three reference papers found for this card are uploaded at:
- `docs/shared/papers/Khale2022-ExplicitVKZeroFreeDirichletL.pdf`
- `docs/shared/papers/Ford2002-ZeroFreeRegionsRiemannZeta.pdf`
- `docs/shared/papers/Leong2024-LogDerivativeBoundsRiemannZeta.pdf`

## 2. Children

### `M02D6C2A` — `HighFreqAux/VKZeroFree.lean`

Define verbatim (statement pinned in `docs/shared/notes/statement-pins/M02D6C2.md`):

```lean
def VKZeroFreeStatement : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ k : ℕ,
    ∀ s : ℂ, 10 ≤ |s.im| →
      1 - c / ((Real.log |s.im|) ^ ((2 : ℝ) / 3) *
          (Real.log (Real.log |s.im|)) ^ ((1 : ℝ) / 3)) ≤ s.re →
      s.re ≤ 3 →
        riemannZeta s ≠ 0 ∧
          ‖deriv riemannZeta s / riemannZeta s‖ ≤ C * (Real.log (|s.im| + 2)) ^ k

theorem vk_zero_free : VKZeroFreeStatement
```

The range `2 ≤ Re s ≤ 3` is trivial (`ζ` is zero-free for `Re s > 1`, and `ζ'/ζ` is bounded
by absolute convergence of the Dirichlet series `∑ Λ(n) n^{-s}`); the content is the VK strip
`1 - c/(log|t|)^{2/3}(log log|t|)^{1/3} ≤ Re s ≤ 2`.

Proof route (standard, may be split further):
1. **Growth bound near `Re s = 1`** (Vinogradov–Korobov / Ford):
   `∃ A B, ∀ s, 1/2 ≤ s.re → s.re ≤ 1 → 3 ≤ |s.im| →
      ‖riemannZeta s‖ ≤ A * |s.im| ^ (B * (1 - s.re) ^ (3/2)) * (Real.log |s.im|) ^ (2/3)`.
   Ford arXiv:1910.08205 Theorem 1 / (1.2) reduces the VK zero-free region to this bound
   (`B = 4.45, A = 76.2` in Ford/Bellotti); Khale arXiv:2210.06457 §2 cites (2.4) in the form
   `|ζ(σ+it) - 1| ≤ A t^{B(1-σ)^{3/2}} (log t)^{2/3}` for `1/2 ≤ σ ≤ 1`.
2. **From the growth bound to the zero-free region** via the classical 3-4-1 inequality and
   the Jensen/Landau argument (Ford 1910.08205 Theorem 1; Khale Appendix B; Montgomery §9.5).
   The Selberg dependency already contains a full classical template in
   `.deps/selberg-sieve/src/SelbergSieve/Impl/GreenTao/ChenCount/SiftedLower/BFI/SiegelWalfisz/ZeroFreeRegion/Main.lean`
   (`three_four_one_zeta`, `landau_bound_zeta`, `zero_free_riemannZeta`), which can be adapted
   from the classical convexity bound to the `(1-σ)^{3/2}` growth bound.
3. **Log-derivative bound**: the VK argument gives `|log ζ(σ+it)| ≪ log^{O(1)}|t|` in the
   region (Tao, arXiv:1509.05363, proof of Lemma 4.1, footnote 17; Montgomery §9.5;
   Leong arXiv:2405.04869 gives explicit `O(log t)` bounds).  Cauchy's estimate on discs of
   radius `≍ c/(log|t|)^{2/3}(loglog|t|)^{1/3}` inside the zero-free region then yields
   `‖ζ'/ζ‖ ≤ C (log(|t|+2))^k` for some `k : ℕ`.

A future session may split this into (A1) the `(1-σ)^{3/2}` growth bound for `ζ` and (A2) the
conversion to zero-free + log-derivative bounds.

### `M02D6C2B` — `HighFreqAux/PrimeExpSumPerron.lean`

Defines (statements pinned):

```lean
def PrimeExpSumAuxStatement : Prop :=
  ∀ θ A η : ℝ, (2 / 3 : ℝ) < θ → θ < 1 → 0 < A → 0 < η →
    ∃ X₀ : ℝ, 1 < X₀ ∧
      ∀ X τ : ℝ, X₀ ≤ X →
        (Real.log X) ^ (20 : ℝ) ≤ |τ| → |τ| ≤ A * X →
        ‖∑ p ∈ (Finset.Ioc ⌊Real.exp ((Real.log X) ^ θ)⌋₊ ⌊X⌋₊).filter Nat.Prime,
            (p : ℂ) ^ (-(1 : ℂ) + (τ : ℂ) * Complex.I)‖
          ≤ η * ∑ p ∈ (Finset.Icc 2 ⌊X⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)

def PrimeExpSumPerronStatement : Prop :=
  VKZeroFreeStatement → PrimeExpSumAuxStatement

theorem prime_exp_sum_perron : PrimeExpSumPerronStatement
```

Suggested proof route (chosen to avoid any branch of `log ζ`; only `ζ'/ζ` and the VK bound
are used):

1. Set `P := Real.exp ((Real.log X)^θ)`, `κ := 1 / Real.log X`, `T := (|τ| + 1)/2`.
   Pick `y ∈ (X, ⌊X⌋+1)` and `z ∈ (P, ⌊P⌋+1)` non-integers with `y > X` and `z > P`
   (such points exist).  Note that the prime sum over `(Ioc ⌊P⌋₊ ⌊X⌋₊)` equals the sum over
   primes `p ∈ (P, X]` because there is no integer in `(⌊P⌋₊, P]` or `(⌊X⌋₊, X]`.
   Changing the upper/lower endpoints from `X,P` to `y,z` changes the sum by at most
   `1/X + 1/P ≤ 1`.
2. Relate the prime sum to the weighted von Mangoldt sum
   `T(y) := ∑_{n≤y} Λ(n) (n:ℂ)^(-1 + τ*I) / (Real.log n : ℂ)`.
   Since `Λ(p)/log p = 1` and `Λ(p^k)/log(p^k) = 1/k`, one has
   `T(y) = ∑_{p≤y} p^{-1+iτ} + ∑_{p^k≤y, k≥2} (1/k) p^{-k(1-iτ)}`, and the prime-power
   error is `≤ ∑_p 1/(p(p-1)) ≤ 1` (absolutely).  Thus
   `‖S - (T(y) - T(z))‖ ≤ 3` for `S = ∑_{P<p≤X} p^{-1+iτ}`.
3. Integral representation: for `σ ≥ 0`, `V(y, σ) := ∑_{n≤y} Λ(n) (n:ℂ)^(-σ + τ*I)`.
   Since `∫_0^∞ n^{-u} du = 1 / Real.log n` (`n ≥ 2`),
   `T(y) = ∫_0^∞ V(y, 1+u) du`.
4. For fixed `u ∈ [0,1]`, apply the mainline quantitative truncated Perron formula
   `ghsQuantitativePerron` (`src/.../LowFreqBound/Perron.lean`, statement
   `GHSQuantitativePerronStatement`) to
   `a n := (ArithmeticFunction.vonMangoldt n : ℂ) * (n:ℂ)^(-(1+u) + τ*I)`
   with `c = κ`, `x = y` and `x = z`, and truncation height `T`.  On the line `Re s = κ`
   one has `ghsDirSeries a (κ + it) = -deriv riemannZeta w / riemannZeta w` with
   `w = 1+u-iτ+(κ+it)` (`Re w = 1+u+κ > 1`, via
   `ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div`).
   The Perron error is bounded by `C * E_u(y,T)` with
   `E_u(y,T) = ∑' n, Λ n * n^{-(1+u)} * (y/n)^κ * min 1 (1 / (T * |Real.log (y/n)|))`;
   split `n ≤ y/2`, `y/2 < n < 2y`, `n ≥ 2y` (using `|log(y/n)| ≥ |y-n|/(2y)` in the middle
   range, `(y/n)^κ ≤ e²`, and `∑' Λ n n^{-1-κ} ≤ 1/κ + Cζ` from
   `Selberg.zeta_log_deriv_real_bound`) to obtain `E_u(y,T) ≤ C (log X)^2 / T`
   uniformly for `u ∈ [0,1]`, `y ∈ [P, 2X]`, `T ≥ (log X)^20/2`.  This is
   `≤ η / 10` for `X ≥ X₀`.
5. Subtract the two Perron integrals.  The difference is the integral over `Re s = κ`,
   `|Im s| ≤ T`, of `G_u(s) / s` where
   `G_u(s) := (-ζ'/ζ(1+u-iτ+s)) * (y^s - z^s)`.
   `G_u` is holomorphic on the rectangle
   `[-(σ₀+u), κ] × [-T, T]` (see below) and vanishes at `s = 0`; to avoid the removable
   singularity at `s = 0` use the entire function
   `H(s) := ∫_{log z}^{log y} Complex.exp (s * u) du`, which satisfies
   `H(s) = (y^s - z^s)/s` for `s ≠ 0` and `H(0) = log y - log z`; differentiate under the
   integral sign (`intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv`) to get
   `Differentiable ℂ H`.  Then `H(s) * (-ζ'/ζ(1+u-iτ+s))` is holomorphic on the closed
   rectangle including `s = 0`.
6. **Rectangle contour shift with negative left edge.**  Prove the following variant of
   `Selberg.perron_contour_shift_bound` (allowed since `σ₀` there is assumed `> 0`):
   if `g` is holomorphic on `[a,b] × [-T,T]` with `a < 0 < b` and `‖g‖ ≤ K` there, and
   `g(0)=0`, then
   `‖∫_{t∈[-T,T]} g(b+it)/(b+it) dt‖ ≤ K * (2 * log (2*T/|a| + 1) + 2*(b-a)/T)`.
   Proof: apply `Complex.integral_boundary_rect_eq_zero_of_differentiableOn` to
   `s ↦ g(s)/s` (holomorphic on the rectangle, removable at 0 by `g(0)=0`), bound the left
   side by `K ∫ dt/√(a²+t²) = 2K arsinh(T/|a|) ≤ 2K log(2T/|a|+1)` and the two horizontal
   sides by `K (b-a)/T` each (the same computation as in
   `.deps/selberg-sieve/.../SiegelWalfisz/ContourShift/Main.lean`).
7. Take `H := 2*|τ| + 3` and
   `σ₀ := (1/2) * min (1/2) (c / ((Real.log H)^(2/3) * (Real.log (Real.log H))^(1/3)))`,
   where `(c, C, k)` are the constants of `VKZeroFreeStatement`.  For
   `s ∈ [-(σ₀+u), κ] × [-T,T]` put `w = 1+u-iτ+s`; then
   `Re w ∈ [1-σ₀, 1+u+κ] ⊆ [1-σ₀, 3]` and `|Im w| ∈ [(|τ|-1)/2, (3|τ|+1)/2] ⊆ [10, H]`
   for `X ≥ X₀` (as `(log X)^20 ≥ 21`).  The VK statement applies with strict margin
   `σ₀ ≤ (1/2) δ(H)`, so `ζ(w) ≠ 0` and
   `‖ζ'/ζ(w)‖ ≤ C * (Real.log (H+2))^k` on the rectangle (for `Re w ≥ 2` this also follows
   directly from absolute convergence; include it or choose `σ₀` small enough).
   On the left vertical side `Re s = -(σ₀+u)` one has
   `|y^s - z^s| ≤ y^{-σ₀-u} + z^{-σ₀-u} ≤ 2 P^{-σ₀-u} ≤ 2 P^{-σ₀}`;
   on the horizontal sides `|y^s - z^s| ≤ 2 e`.
   Hence the shifted integral is at most
   `C' * (log X)^k * log(2T/σ₀ + 1) * P^{-σ₀}` (plus `o(1)`).
8. Decay: with `H ≤ 2*A*X + 3` and `P = exp((log X)^θ)`,
   `σ₀ ≥ c' / ((log X)^(2/3) (log log X)^(1/3))`, so
   `P^{-σ₀} ≤ exp(-c' * (log X)^(θ - 2/3) / (2 * (log log X)^(1/3))) → 0`
   faster than any power of `log X`.  Therefore the whole contour term is `≤ η/10` for
   `X ≥ X₀(θ, A, η)` (even for `|τ|` as large as `A X`).
9. Tail `u ≥ 1`: split `n ≤ √y` and `√y < n ≤ y`:
   `‖V(y,1+u)‖ ≤ ∑_{n≤√y} Λ n n^{-1-u} + ∑_{√y<n≤y} Λ n n^{-1-u}`
   `≤ y^{-u/2} ∑_{n≤y} Λ n / n + y^{-u} ∑_{n≤y} Λ n / n`,
   and `∑_{n≤y} Λ n / n ≤ (log y)(1 + log y) ≤ 2 (log y)^2` (as `Λ n ≤ log n ≤ log y`).
   Integrating `u` from `1` to `∞` gives `≤ C (log y)^2 / √y → 0`.
   (Do the same for `z`.)
10. Finally `‖S‖ ≤ 2 + ‖T(y) - T(z)‖ ≤ 3 + η/2` for large `X`, while
    `Selberg.mertens_prime_reciprocal_interval` (`a = 2`, `b = X`) gives
    `∑_{2≤p≤X} 1/p ≥ Real.log (Real.log X) - C`, hence
    `η * ∑_{2≤p≤X} 1/p ≥ 3 + η/2` for `X ≥ X₀(η)`.  This proves
    `PrimeExpSumAuxStatement`, hence the implication against `VKZeroFreeStatement`.

The module must not import `Targets.*` and must not touch `Specs/` or `Targets/`.
The theorem in the real module must have no `sorry`/`admit`/`axiom`/`native_decide`/
`implemented_by`/`unsafe`, and `notes/M02D6C2B.tex` must be nonempty.
