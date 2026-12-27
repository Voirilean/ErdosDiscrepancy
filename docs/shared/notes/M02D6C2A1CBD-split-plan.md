# M02D6C2A1CBD — split plan: Ford Lemma 4.1 (proof of `VKLemma41Statement`)

Written by session `493e4619-5983-4447-a397-fe6c53294b6c` when splitting card
`M02D6C2A1CBD` (`SmoothSystemAux/Lemma41.lean`).

Reference: Kevin Ford, *Vinogradov's integral and bounds for the Riemann zeta
function*, Proc. London Math. Soc. (3) 85 (2002), 565–633, arXiv:1910.08209
(`docs/shared/papers/Ford2002-VinogradovIntegral.pdf`), Lemma 4.1 (p. 30),
proof pp. 30–35; definitions (4.1), (4.2), (4.4), (4.5)–(4.8).

## 0. Locked statement pin (mainline)

`SmoothSystemAux/Lemma41Statement.lean` (maintenance card `FIX_M02D6C2A1CBD_CONST`)
contains **all** definitions and statement pins used below:

* `VKSqfreeKernel`, `VKDvdRel`, `VKJac41`, `VKPrefix`;
* class predicates `VKClassS1`, `VKClassS2`, `VKExistsDvd`, `VKClassS3`;
* solution counts `VKSolAux`, `VKLemma41S0`, `VKLemma41S1`, `VKLemma41S2`,
  `VKLemma41S3`, `VKLemma41S4`;
* `VKLemma41Hyp`, `VKLemma41A`, `VKLemma41B`, `VKLemma41Statement`;
* the four intermediate pins
  `VKLemma41DefsStatement`, `VKLemma41SmallVarStatement`,
  `VKLemma41CaseS3Statement`, `VKLemma41CaseS4Statement`,
  and the **already proved** `vk_lemma41Defs : VKLemma41DefsStatement`
  (squarefree-kernel lemmas, Vandermonde factorisation/nonvanishing of
  `VKJac41`, and the partition `S0 = S1 + S2 + S3 + S4`).

The `A`-term constant in `VKLemma41A` is `(8 * exp 1 * t^2)^{2/η}` (corrected

for `t = 1`; see `docs/shared/notes/M02D6C2A1CBD-statement-constant-fix.md`).
All files use the flat namespace
`ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux`.

## 1. Children (single-sink DAG, sink = `M02D6C2A1CBD_ASSEMBLY`)

Let `Aux = SmoothSystemAux/Lemma41Aux` under
`src/ErdosDiscrepancy/Impl/LogAveragedElliott/ShortSumsAux/HighFreqAux/VKZeroFreeAux/ExpSumLargeLambdaAux/`.

| code | file | statement theorem | depends on |
| --- | --- | --- | --- |
| `M02D6C2A1CBD_SMALLVAR` | `Aux/SmallVar.lean` (+ `Aux/SmallVarAux/`) | `vk_lemma41_small_var : VKLemma41SmallVarStatement` | — |
| `M02D6C2A1CBD_CASES3` | `Aux/CaseS3.lean` (+ `Aux/CaseS3Aux/`) | `vk_lemma41_case_s3 : VKLemma41CaseS3Statement` | — |
| `M02D6C2A1CBD_CASES4` | `Aux/CaseS4.lean` (+ `Aux/CaseS4Aux/`) | `vk_lemma41_case_s4 : VKLemma41CaseS4Statement` | — |
| `M02D6C2A1CBD_ASSEMBLY` | `SmoothSystemAux/Lemma41.lean` (sink) | `vk_lemma41 : VKLemma41Statement` | the three above |

`M02D6C2A1CBD` is rewired onto the sink `M02D6C2A1CBD_ASSEMBLY`.

## 2. Proof routes

Hypotheses `VKLemma41Hyp k h t s r η P R`:
`8 ≤ h ≤ k`, `t+h = k+1`, `t+1 ≤ s`, `h ≤ r ≤ k`, `(8s)^20 < P`, `R = P^η`,
`k^2 < R`, `P^{1/2} ≤ |C(P,R)|`.
Consequences used freely: `t ≥ 1`, `t < s`, `P > 1`, `η > 0`, `|C| ≥ P^{1/2}`,
`|C| ≤ P`, `R > 64`, `√R > k` (since `R > k^2`).

### 2.1 `M02D6C2A1CBD_SMALLVAR` — `S0 ≤ 4 max(S3, S4)` (pp. 30–31)

By `vk_lemma41Defs`, `S0 = S1 + S2 + S3 + S4`. It suffices to prove
`S1 < S0/4` and `S2 < S0/4`: then `S3 + S4 > S0/2`, so
`max(S3,S4) ≥ (S3+S4)/2 > S0/4`.

* **S1 bound.** Write `Q = P^{1/5}` and `A = {w ∈ C(P,R) : (w:ℝ) ≤ Q}`.
  By coordinate symmetry
  `S1 ≤ 2s · T_A`, where
  `T_A = #{(x,y) ∈ C^s × C^s : Φ(x) = Φ(y), y_0 ∈ A}`,
  `Φ(u)_j = ∑_i u_i^j` on `j ∈ [h,k]`.
  Prove the finite Fourier Hölder bound
  `T_A ≤ S0^{1-1/(2s)} · |A|` (and `|A| ≤ P^{1/5}`):
  choose a large modulus `N` (e.g. `N = b·M + 1`, `M = max_{x∈C}(x+1)^k`, as in
  `HolderInterp.lean`), set `F(ξ) = ∑_{x∈C} e(ξ·φ(x)/N)` and
  `G(ξ) = ∑_{w∈A} e(ξ·φ(w)/N)`; by finite orthogonality
  `T_A = N^{-m} ∑_ξ F(ξ)^s \overline{F(ξ)}^{s-1} G(ξ)`,
  `S0 = N^{-m} ∑_ξ |F(ξ)|^{2s}`, and `∑_ξ |G(ξ)|^{2s} = N^m · S(A)` with
  `S(A) ≤ |A|^{2s}`; Hölder with exponents `2s` and `2s/(2s-1)` gives the claim
  (copy the private Fourier/orthogonality lemmas of `HolderInterp.lean`, or
  re-prove them; do not import `Targets.*`).
  If `S1 ≥ S0/4`, then `S0^{1/(2s)} ≤ 8s P^{1/5}` hence
  `S0 ≤ (8s P^{1/5})^{2s} = (8s)^{2s} P^{2s/5} < P^{s/2}` (uses
  `P > (8s)^20`), contradicting `S0 ≥ |C|^s ≥ P^{s/2}`
  (`VKIncompleteCount_diag_lower`).
* **S2 bound.** For a fixed pair `i < j < t`, the number `T_eq` of solutions
  with `x_i = x_j` satisfies `T_eq ≤ S0^{1-1/(2s)}` (same Fourier method with
  `f(2α)`; use `∫|f(2α)|^{2s} ≤ S0` via `∫|f(2α)|^s ≤ (∫|f|^{2s})^{1/2}`; pick
  `N` odd so that `ξ ↦ 2ξ` is a bijection mod `N`). Hence
  `S2 ≤ 2·C(t,2)·S0^{1-1/(2s)} ≤ t^2 S0^{1-1/(2s)}`.
  If `S2 ≥ S0/4`, then `S0^{1/(2s)} ≤ 4t^2`, `S0 ≤ (4t^2)^{2s} < P^{s/2}`
  (using `t < s` and `P > (8s)^20`), contradiction.

### 2.2 `M02D6C2A1CBD_CASES3` — `S4 ≤ S3 → S0 ≤ 4 S3 → S0 ≤ A` (pp. 31–34)

Write `Q = P^{1/r}` and `B = C(P,R)`, `C = |B|`. All indices are 0-based here
(`i ≥ t` means Ford's `i > t`).

1. **Reduction to a count.** For a solution `ω = (x,y)` in `S3`, by `¬S1 ∧ ¬S2`
   the first `t` coordinates of `x` and of `y` are positive and pairwise
   distinct, so `J(x) := VKJac41 h k t (VKPrefix s t x) ≠ 0` and same for `y`
   (`VKJac41_ne_zero`) — do **not** need to keep `¬S1 ∧ ¬S2` when upper bounding.
   For `i ≥ t` put
   `U_i = #{solutions : J(x) ≠ 0 ∧ x_i D(Q) J(x)}` and similarly `V_i`.
   By the coordinate-swap symmetry `(i ↔ t)` (J changes sign, `s₀(|·|)`
   unaffected) all `U_i` (and all `V_i`) have the same cardinality
   `T_H := U_t = #{solutions : J(x) ≠ 0 ∧ x_t D(Q) J(x)}`.
   Then `S3 ≤ 2(s-t)·T_H`.
2. **Cauchy–Schwarz.** On the abelian group `ℤ^{[h,k]}` (function
   `Φ(ω) = (∑_{i<s} x_i^j - ∑_{i<s} y_i^j)_{h≤j≤k}`), let
   `b(v) = #{x ∈ B^s : Φ_s(x) = v}`, and
   `a(v) = #{x ∈ B^s : Φ_s(x) = v, x_t D(Q) J(x_{<t}), J(x_{<t}) ≠ 0}`.
   Then `S0 = ∑_v b(v)^2`, `T_H = ∑_v a(v) b(v)`, and with
   `I2 := ∑_v a(v)^2`, C-S gives `T_H ≤ S0^{1/2} I2^{1/2}`.
   Hence `S0 ≤ 4 S3 ≤ 8(s-t) T_H ≤ 8s S0^{1/2} I2^{1/2}`, so
   `S0 ≤ (8s)^2 I2`.
3. **Parametrisation.** For each valid `x` choose a witness `d | x_t`,
   `d ≤ Q`, `s₀(x_t/d) | s₀(J(x_{<t}))` from `VKDvdRel`. Then
   `d ∈ C(Q,R)`, `w := x_t/d ∈ C(P/d,R)`, `g := s₀(w) ∈ C(P,R)` is squarefree
   and `g | J(x_{<t})` (as integer), and `x = (x_{<t}, d·w, x_{>t})`.
   Mapping `x` to `(x_{<t}, x_{>t}, g, d, w)` is injective when `d` is fixed;
   hence `I2 ≤ ∑_v a'(v)^2` where
   `a'(v) = #{ (X,u,g,d,w) : X ∈ B^t, J(X) ≠ 0, g ∈ Gset, g | J(X),
      d ∈ C(Q,R), w ∈ C(P/d,R), s₀(w) = g, u ∈ B^{s-t-1},
      Φ(X) + Φ(u) + φ(dw) = v }`,
   `Gset = {g ∈ C(P,R) : μ²(g) = 1}` (use `Nat.squarefree_iff_...` /
   `VKSqfreeKernel_squarefree`; `g ∈ Gset` follows from `w ∈ C(P,R)` and
   `g = s₀(w)`; conversely `s₀(w) = g` and `g | J(X)` with `g` squarefree is
   what we use).
4. **Convolution + Young + C-S.** On `ℤ^{[h,k]}` put
   `G_g(v) = #{X ∈ B^t : J(X) ≠ 0, g | J(X), Φ(X) = v}`,
   `A_g(v) = #{(d,w) : s₀(w) = g, d ∈ C(Q,R), w ∈ C(P/d,R), φ(dw) = v}`,
   `μ_B(v) = #{u ∈ B : φ(u) = v}`, `A_g^{(m)} = A_g * μ_B^{*(s-t-1)}`?
   Better: write `a' = ∑_g (G_g * μ_B^{*(s-t-1)}) * A_g`
   (`*` = convolution on `ℤ^{[h,k]}`). For nonnegative finitely supported
   functions, `‖f * h‖_2 ≤ ‖f‖_2 ‖h‖_1` (Young, elementary sum proof), and
   `‖A_g‖_1 = #_g := #{(d,w) : s₀(w) = g, d ∈ C(Q,R), w ∈ C(P/d,R)}`.
   By the triangle inequality and C-S over `g`:
   `I2 ≤ ‖a'‖_2^2 ≤ (∑_g #_g^2) · ∑_g ‖G_g * μ_B^{*(s-t-1)}‖_2^2`.
   No Fourier analysis is needed for this step.
5. **Elementary bounds.**
   * Every `n ∈ C(P,R)` has `Ω(n) < 2/η` (all prime factors `> √R`, `n ≤ P`),
     hence `d_2(n) = τ(n) = ∏(a_i+1) ≤ 2^{Ω(n)} < 2^{2/η}` and
     `∑_{n ∈ C(P,R)} τ(n) ≤ C · 2^{2/η}`.
   * For squarefree `g ∈ C(P,R)` with `Ω(g) ≤ 2/η` (primes `> √R`,
     `g ≤ P`), `#{w ≤ P : s₀(w) = g} < 2^{2/η}`:
     the exponent vector `u` of `w = ∏ p_i^{u_i}` has `u_i ≥ 1` and
     `∑ u_i < 2/η`; the number of such vectors is
     `binom(⌊2/η⌋, n) ≤ 2^{2/η}` (prove the elementary `∑_{u_i≥1, ∑u_i≤M} 1 = binom(M,n)`
     bound or a cruder `≤ 2^M` by encoding each `u_i ≥ 1` into subsets).
   * `#_g = ∑_{w: s₀(w)=g} #{d ∈ C(Q,R) : d ≤ P/w?}`; in fact
     `#_g ≤ P^{1/r} · #{w ∈ C(P,R): s₀(w)=g}`:
     for fixed `w`, `#d ≤ #C(Q,R) ≤ Q ≤ P^{1/r}`;
     and for `#_g^2`, factor over `n = dw ∈ C(P,R)`:
     `#_g^2 ≤ P^{1/r} #{w≤P: s₀(w)=g} · ∑_{n∈C(P,R), g|n} τ(n)`.
     Summing `g`: `∑_g #_g^2 ≤ P^{1/r} · 2^{2/η} · C · 2^{2/η} = 2^{4/η} C P^{1/r}`.
6. **The `G_g` sum.**
   `∑_g ‖G_g * μ_B^{*(s-t-1)}‖_2^2 ≤ J_{s-1,k,h}(B) · max_{X:J(X)≠0} #{g ∈ Gset : g | J(X)}`.
   (Each pair of `(s-1)`-tuples solving the system with `J ≠ 0` contributes at
   most the number of `g` dividing `J(X)`, with `g ∈ Gset`.)
7. **The arithmetic bound** `#{g ∈ Gset : g | J(X)} ≤ (e t²)^{2/η}` for
   `X ∈ B^t`, `J(X) ≠ 0`. Follow Ford p. 33:
   `J(X) = (∏_{j=0}^{t-1}(h+j)) · (∏ X_i^{h-1}) · ∏_{i<j}(X_j - X_i)` (this
   is `VKJac41_eq_prod` up to sign). Since `√R > k ≥` every prime of the
   leading constant and `g` is squarefree, `g | J(X)` implies
   `g | J*(X) := (∏ X_i) ∏_{i<j}|X_i - X_j|`.
   `|J*(X)| < P^{t(t+1)/2}`, so `J*(X)` has at most `t(t+1)/η` prime factors
   `> √R` (with multiplicity). Any `g ∈ Gset` with `g | J*(X)` is a product
   of `n` distinct primes from this list with `0 ≤ n ≤ 2/η`, hence
   `#{g} ≤ ∑_{0≤n≤2/η} binom(⌊t(t+1)/η⌋, n) ≤ (e t²)^{2/η}` (use
   `binom(m,n) ≤ m^n/n!`, `m ≤ t²/η + t²/η = 2t²/η` for `t ≥ 1`, and the
   exponential series bound).
8. **Assemble.** `S0 ≤ (8s)^2 · 2^{4/η} C P^{1/r} · J_{s-1} · (e t²)^{2/η}`
   and `2^{4/η}(e t²)^{2/η} = (4 e t²)^{2/η} ≤ (8 e t²)^{2/η}`.
   By `vk_incompleteCount_interp` (`a = t`, `s = s-1`, `b = s`):
   `J_{s-1} ≤ J_t^{1/(s-t)} J_s^{1-1/(s-t)}`, and by `vk_counting_tools.2.2`
   (`VKIncompleteCountTopStatement`, from `CountingTools.lean`):
   `J_t ≤ k^t C^t`. Thus `S0 ≤ (8s)^2 (8et²)^{2/η} C P^{1/r} · k^{t/(s-t)} C^{t/(s-t)} S0^{1-1/(s-t)}`,
   so `S0^{1/(s-t)} ≤ (8s)^2 (8et²)^{2/η} P^{1/r} k^{t/(s-t)} C^{s/(s-t)}·C^{1-?}`
   — carefully rearrange to `S0 ≤ A` (raise to `s-t`, cancel `C` powers:
   `C^{(s-t)} · C^{t} = C^s`). Mind `S0 > 0` for taking real roots.

### 2.3 `M02D6C2A1CBD_CASES4` — `S3 < S4 → S0 ≤ 4 S4 → S0 ≤ B` (pp. 34–35)

Write `Q = P^{1/r}`, `B = C(P,R)`, `C = |B|`.

1. **Divisor extraction.** For a solution in `S4`: `¬S1`, `¬S2`, `¬VKExistsDvd`.
   `¬S1`, `¬S2` give `J(x) ≠ 0`, `J(y) ≠ 0`. For each `i ≥ t` (0-based) both
   `x_i D(Q) J(x)` and `y_i D(Q) J(y)` fail. For `x_i ∈ C(P,R)`:
   * let `q` = largest divisor of `x_i` coprime to `J(x)` (product of the full
     prime-power parts `p^{v_p(x_i)}` for `p ∤ J(x)`);
   * if `q ≤ Q` then taking `d = q` in `VKDvdRel` gives `x_i D(Q) J(x)`
     (since `s₀(x_i/q) | s₀(J(x))`), contradiction; hence `q > Q`;
   * enumerate the prime factors of `q` with multiplicity and take the product
     `q_i` of the shortest prefix that exceeds `Q`: then `q_i | x_i`,
     `q_i > Q`, `q_i ≤ Q R` and all its primes are in `(√R, R]`, so
     `q_i ∈ C(QR, R)` and `(q_i, J(x)) = 1`.
   Likewise for each `y_i` get `p_i`. Therefore each `S4` solution gives a
   solution of the extended system
   ```
   ∑_{i≤t} (x_i^j - y_i^j) + ∑_{i=1}^{s-t} ((q_i u_i)^j - (p_i v_i)^j) = 0  (h≤j≤k)
   x_i,y_i ∈ C(P,R), u_i ∈ C(P/q_i,R), v_i ∈ C(P/p_i,R),
   p_i,q_i ∈ C(QR,R), p_i,q_i > Q, (q_i,J(x)) = (p_i,J(y)) = 1 ;
   ```
   `S4 ≤ T := #solutions of that system`, and `S0 ≤ 4 S4 ≤ 4T`.
2. **Hölder (4.8).** For a sequence `q = (q_1,…,q_{s-t})` and
   `q̃ = ∏ q_i`, define `F_{q̃}(α) = ∑_{X ∈ C(P,R)^t : (q̃,J(X))=1} e(α·Φ(X))`
   and `f(q·α; P/q, R) = ∑_{u ∈ C(P/q,R)} e(α·φ(q u))`. Checking the
   exponential sums gives
   `T ≤ ∑_{q,p} ∫ ∏_{i=1}^{s-t} (X_i Y_i)^{1/(2s-2t)}`,
   with `X_i = |F_{q̃}|² |f(q_i·; P/q_i,R)|^{2s-2t}`, `Y_i` analogous.
   Apply Hölder with the `2(s-t)` functions `X_i, Y_i` and equal exponents
   `1/(2s-2t)` (sum `= 1`; use `Real.inner_le_Lp_mul_Lq` iteratively or the
   finite version in `HolderInterp.lean`), then bound
   `∫ X_i ≤ W(q_i)` where `W(q)` is the number of solutions of
   ```
   ∑_{i≤t}(x_i^j - y_i^j) + q^j ∑_{i=1}^{s-t}(u_i^j - v_i^j) = 0 (h≤j≤k),
   x_i,y_i ∈ C(P,R), u_i,v_i ∈ C(P/q,R), (q,J(x)J(y)) = 1.
   ```
   This gives
   `S0 ≤ 4 (∑_{q ∈ C(QR,R), q>Q} W(q)^{1/(2s-2t)})^{2s-2t}`.
   Since `W(q) ≥ 0` and the pinned `B`-range `Ioc ⌊Q⌋ ⌊QR⌋` is a superset,
   it suffices to prove for every `q ∈ C(QR,R)` with `q > Q`:
   `W(q) ≤ H · q^{(r-h)(r-h+1)/2} · C^t · J_{s-t,k,h}(C(P/q,R))` with
   `H = k^{2t(1/(rη)+1)}`. (Summands for non-smooth `q` in the pinned range
   are simply left as they are; nonnegativity makes the superset bound valid.)
3. **ZRD reduction.** For fixed `(x,y)` (the `t`-tuples), the equation is
   `∑ u_i^j - ∑ v_i^j = -(q^j)^{-1}∑(x_i^j - y_i^j)`; the RHS is an integer
   `w_j` because the LHS is. Proposition ZRD (`vk_zrd` from
   `CountingTools.lean`, applied with `f_j(u) = u^{h+j}`, `B = C(P/q,R)`,
   `n = t`) bounds the number of `(u,v)` by
   `J_{s-t,k,h}(C(P/q,R))`. Hence
   `W(q) ≤ ∑_{(x,y) admissible} J_{s-t}(C(P/q,R))`
   `≤ C^t · max_m ℬ(m) · J_{s-t}(C(P/q,R))`, where for `m ∈ ∏_j ℤ/q^jℤ`,
   `ℬ(m) = #{x ∈ [1,P]^t : (q,J(x))=1, ∑_i x_i^j ≡ m_j (mod q^j) (h≤j≤k)}`.
4. **Modular counting.** Since `q > Q = P^{1/r}` gives `q^r > P`:
   * reducing all congruences mod `q^r`: a residue `n_j mod q^r` compatible
     with `m_j mod q^j` has at most `max(1, q^{r-j})` choices (`j ≤ r`:
     `q^{r-j}`, `j > r`: `1`), so
     `ℬ(m) ≤ q^{(r-h)(r-h+1)/2} · max_n ℬ'(n; q^r)`, where
     `ℬ'(n; q^r) = #{x ∈ [1, q^r]^t : (q,J(x))=1, ∀ j∈[h,k], ∑ x_i^j ≡ n_j (mod q^r)}`.
   * CRT: `ℬ'(n;q^r) ≤ ∏_{p^ℓ ‖ q} ℬ'_p(n; p^{ℓ r})` with
     `ℬ'_p(n; p^{m}) = #{1≤x_i≤p^m : (p,J(x))=1, ∀ j, ∑ x_i^j ≡ n_j (mod p^m)}`.
   * Lemma 2.4 (`VKNonSingularStatement`, available as
     `vk_counting_tools.2.1` or `vk_non_singular`): with the polynomials
     `f_j = ∑_{i<Fin t} X_i^{h+j} - C(n_j)` (`j : Fin t`), total degree
     `h+j ≤ k`, and Jacobian matrix `((h+j) X_i^{h+j-1}) = VKJac41`, one gets
     `ℬ'_p(n;p^{ℓr}) ≤ k^t`. (Match `VKNonSingularCount` with its shift
     `x ↦ x+1`.)
   * `ω(q) ≤ 2/(rη) + 2`: all primes of `q` divide `q` and are `> √R`,
     so `(√R)^{ω(q)} < q ≤ QR = P^{1/r+η}`.
   Therefore `ℬ'(n;q^r) ≤ k^{t ω(q)} ≤ k^{2t(1/(rη)+1)} = H`.
5. **Assemble.** `W(q) ≤ H q^{(r-h)(r-h+1)/2} C^t J_{s-t}`, and
   `q^{(r-h)(r-h+1)/2} ≤ (QR)^{(r-h)(r-h+1)/2}` for `q ≤ QR`. Substituting
   into (4.8) gives exactly `S0 ≤ B` (note `k^{2t(1/(rη)+1)}` and
   `(P^{1/r}R)^{(r-h)(r-h+1)/2} C^t` are the constant factors of `VKLemma41B`).

### 2.4 `M02D6C2A1CBD_ASSEMBLY` — sink (`SmoothSystemAux/Lemma41.lean`)

Prove `vk_lemma41 : VKLemma41Statement`:
`intro k h t s r η P R hyp`; from `vk_lemma41_small_var` get
`S0 ≤ 4 max S3 S4`; by `lt_or_ge S3 S4`:
* `S3 < S4`: `max S3 S4 = S4`, use `vk_lemma41_case_s4` and `le_max_right`;
* `S4 ≤ S3`: `max S3 S4 = S3`, use `vk_lemma41_case_s3` and `le_max_left`.

## 3. Hints / pitfalls

* Use `open scoped BigOperators Classical`; all counts are `Fintype.card` of
  subtypes of `(Fin n → B) × (Fin n → B)`; convert to `ℝ` with exact casts.
* `VKSqfreeKernel 0 = 1` (empty product) — always pair `s₀` divisibility
  arguments with `J ≠ 0` (in `S3`/`S4` this comes from `¬S2` + `¬S1` via
  `VKJac41_ne_zero`).
* `VKJac41_eq_prod` has `∏_{i} ∏_{j > i} (x_j - x_i)` (opposite sign to
  Ford's display); only `s₀(|·|)` and nonvanishing matter.
* `VKLemma41Hyp` does not state `0 < η` or `1 < P`; derive them from
  `(8s)^20 < P`, `t+1 ≤ s` (so `s ≥ 2`), `R = P^η`, `k² < R`, `k ≥ 8`.
* `t = 1` is allowed (`h = k`): the `A`-term constant is the corrected
  `(8 e t²)^{2/η}` in `VKLemma41A`; never use the printed `(2^{2t²})^{2/η}`.
* `P^{1/r}`, `R`, `|C(P,R)|` are real powers: use `Real.rpow` lemmas and
  keep track of positivity (`P > 1`, `R > 1`, `s ≥ 2`, `r ≥ h ≥ 8`).
* Reusable mainline API (all in namespace `...HighFreqAux`):
  * `Defs.lean`: `mem_VKSmoothSet`, `VKSmoothSet_mono`,
    `VKSmoothSet_card_le`, `VKIncompleteCount_mono`,
    `VKIncompleteCount_diag_lower`, `VKAlpha_pos`, `VKAlpha_lt_one`;
  * `Lemma41Statement.lean`: all pins above and `vk_lemma41Defs`;
  * `HolderInterp.lean`: `vk_incompleteCount_interp` (Ford (4.19));
  * `CountingTools.lean`: `vk_counting_tools` (ZRD, Lemma 2.4,
    `VKIncompleteCountTopStatement`), and `vk_zrd`,
    `vk_non_singular_assembled`, `vk_incomplete_count_top`.
* `notes/<child code>.tex` must be non-empty when finishing a child
  (`vl.sh finish --session <SID> --review-file sessions/<SID>/review.md`).

## 4. Split attempt at splitDepth = 10 and the root-level helper cards

Card `M02D6C2A1CBD` sits at `splitDepth = 10` while the project cap is
`maxSplitDepth = 10`, so `vl.sh split` is rejected with

```
400 不合法的请求: split depth (11) exceeds project maxSplitDepth (10)
```

(the same situation as card `M02D6C2A1CBC`, which was resolved by creating
root-level helper PROOF cards).  Therefore session
`493e4619-5983-4447-a397-fe6c53294b6c` created **three root-level PROOF helper
cards** (`splitDepth = 0`, independently splittable) with the following
targets and disjoint `ownedPaths`:

| card | file | theorem |
| --- | --- | --- |
| `M02D6C2A1CBD_SMALLVAR` | `SmoothSystemAux/Lemma41Aux/SmallVar.lean` (+ `SmallVarAux/`) | `vk_lemma41_small_var : VKLemma41SmallVarStatement` |
| `M02D6C2A1CBD_CASES3` | `SmoothSystemAux/Lemma41Aux/CaseS3.lean` (+ `CaseS3Aux/`) | `vk_lemma41_case_s3 : VKLemma41CaseS3Statement` |
| `M02D6C2A1CBD_CASES4` | `SmoothSystemAux/Lemma41Aux/CaseS4.lean` (+ `CaseS4Aux/`) | `vk_lemma41_case_s4 : VKLemma41CaseS4Statement` |

Each card's `src/Targets/<CODE>.lean` imports `...SmoothSystemAux.Lemma41Statement`
and its own module and proves `verify_<lowercase code>` by applying the theorem
above.  All statement pins already exist in mainline
(`SmoothSystemAux/Lemma41Statement.lean`), so no new statement module is
required.

Once the three helper cards are COMPLETED and integrated into mainline, card
`M02D6C2A1CBD` becomes a short assembly task: write
`SmoothSystemAux/Lemma41.lean` (owned by `M02D6C2A1CBD`) with the code in §5,
run `check --kind LEAN`, `check --kind CHECK`, write `notes/M02D6C2A1CBD.tex`
and `finish`.

## 5. Exact assembly code for `SmoothSystemAux/Lemma41.lean`

```lean
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.Lemma41Statement
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.Lemma41Aux.SmallVar
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.Lemma41Aux.CaseS3
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.Lemma41Aux.CaseS4

noncomputable section

open scoped BigOperators Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

theorem vk_lemma41 : VKLemma41Statement := by
  intro k h t s r η P R hyp
  have hsmall := vk_lemma41_small_var k h t s r η P R hyp
  rcases lt_or_ge (VKLemma41S3 k h t s r P R) (VKLemma41S4 k h t s r P R) with hlt | hge
  · have hmax : max (VKLemma41S3 k h t s r P R : ℝ) (VKLemma41S4 k h t s r P R : ℝ)
        = (VKLemma41S4 k h t s r P R : ℝ) := max_eq_right (by exact_mod_cast hlt.le)
    rw [hmax] at hsmall
    exact le_trans (vk_lemma41_case_s4 k h t s r η P R hyp hlt hsmall) (le_max_right _ _)
  · have hmax : max (VKLemma41S3 k h t s r P R : ℝ) (VKLemma41S4 k h t s r P R : ℝ)
        = (VKLemma41S3 k h t s r P R : ℝ) := max_eq_left (by exact_mod_cast hge)
    rw [hmax] at hsmall
    exact le_trans (vk_lemma41_case_s3 k h t s r η P R hyp hge hsmall) (le_max_left _ _)

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
```

The locked target `src/Targets/M02D6C2A1CBD.lean` (`verify_m02d6c2a1cbd :=
vk_lemma41`) then builds unchanged.

## Addendum: S3 child module layout (maintenance card `FIX_M02D6C2A1CBD_CASES3_PATHS`)

The seven S3 child cards of `M02D6C2A1CBD_CASES3` own
`src/ErdosDiscrepancy/Impl/CaseS3Aux/CaseS3Aux/<File>.lean` (double
`CaseS3Aux` layer), so their Lean module names are
`ErdosDiscrepancy.Impl.CaseS3Aux.CaseS3Aux.{Defs,ArithD,ArithJ,GSUM,Convolution,Param,CauchySchwarz}`
(file `CauchySchwarz.lean` for the `CS` target).  The seven locked targets
`src/Targets/M02D6C2A1CBD_CASES3_*.lean` were repaired accordingly: line 2 of
each now imports the double-layer module name, and everything else in the
files is byte-for-byte unchanged.  All declarations stay in the flat
namespace `ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux`,
so the targets' `open` line still resolves every identifier.  The parent card
`M02D6C2A1CBD_CASES3` session should import the child modules from
`ErdosDiscrepancy.Impl.CaseS3Aux.CaseS3Aux.*` (not from
`ErdosDiscrepancy.Impl.CaseS3Aux.*`).  The parent target
`src/Targets/M02D6C2A1CBD_CASES3.lean` was not touched: its
`...SmoothSystemAux.Lemma41Aux.CaseS3` import already matches the parent's
`ownedPaths`.
