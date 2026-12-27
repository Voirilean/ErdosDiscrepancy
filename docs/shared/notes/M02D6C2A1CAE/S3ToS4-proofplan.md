# Ford Lemma 3.2, step 3 — `S_3(p) ≤ d! p^(2s-d) max_c S_4(c,p)`: verified proof plan

Card `FIX_M02D6C2A1CAE_S34B` (module `.../Lemma32Aux/S3ToS4.lean`).
Companion cards created to supply the missing mainline API:

* `FIX_M02D6C2A1CAE_S34B_NEWTON`  → `.../Lemma32Aux/NewtonFibre.lean`  (Step 4 below),
* `FIX_M02D6C2A1CAE_S34B_FOURIER` → `.../Lemma32Aux/DiscreteFourier.lean` (Step 3 toolkit).

## 0. The pinned statement is TRUE, and TIGHT

With the hypothesis `1 ≤ q` restored, `VKS3ToS4Statement` was verified by exhaustive
enumeration of the `Fintype.card`s over many small parameter choices, e.g.
(`k,d,P,T = 1,1,1,1`, `Ψ = (0)`, so the Jacobian condition is vacuous):

| s | p | Q | S_3 = P^(2k)·A | max_c S_4(c,p) | d!·p^(2s-d)·max S_4 | ratio |
|---|---|---|----------------|----------------|----------------------|-------|
| 2 | 3 | 9  | 489   | 19  | 513   | 0.953 |
| 2 | 5 | 15 | 2255  | 19  | 2375  | 0.949 |
| 2 | 7 | 21 | 6181  | 19  | 6517  | 0.948 |
| 2 | 11| 33 | 23969 | 19  | 25289 | 0.948 |
| 3 | 3 | 12 | 1156  | 44  | 1188  | 0.973 |

(`A = #{(x,y) ∈ [1,Q]^(2s) : ∑x_i = ∑y_i}`; `S_4(c,p) = P^(2k)·A'`, `A'` the same count
over the residue class `-c`, of size `N = ⌊(Q+c)/p⌋`. The maximum is always attained at
`c = p-1`, the class with `⌈Q/p⌉` elements.) The mixed cases
`(k,s,d,Ψ,q,p) = (2,2,1,(0,2X),1,3)`, `(2,3,1,(0,2X),1,3)`, `(2,2,1,(0,2X),2,3)` etc.
were also checked and satisfy the inequality.

**Consequence: the constant `d!·p^(2s-d)` admits no slack.** Any argument that loses a
factor `p`, `s` or `Q/p` (e.g. Hölder instead of AM–GM, or relaxing the `j ≤ d`
equations to congruences) is insufficient. Ford's exact argument is required.

## 1. Notation

Fix `k,s,d,P,Q,T,Ψ,q,p` with `d+1 ≤ s`, `d < p`, `p` prime, `1 ≤ q`, `VKPolyType k d T Ψ`.
Write `Z = {z ∈ (Fin ⌊P⌋₊)^k // ¬ p ∣ J_{k-d}(z;Ψ)}`, `X = (Fin ⌊Q⌋₊)^s`,
`res : X → (Fin s → ZMod p)` for the residue vector of `(x_i + 1)` mod `p`, and

* `Θ_z(z) = ∑_{j=1}^{k} (∑_i Ψ_j(z_i)) · M^j`,  `w(x) = ∑_{j=1}^{k} q^j x^j · M^j`,
  `Θ(z,x) = Θ_z(z) + ∑_i w(x_i)`,

for a base `M` larger than every coordinate difference. Because `M` is large,
`∀ j : E_j(z,z') + q^j D_j(x,y) = 0` (i.e. `VKCountKCond`) **is equivalent** to the
single integer equation `Θ(z,x) = Θ(z',y)`. So with `V = Z × X` and, for
`c : Fin s → ZMod p`, `T : ℤ`,

    n_c(T) = #{v ∈ V // res(v.x) = c ∧ Θ(v) = T}  ∈ ℕ,

the solution sets of (3.1) are the "diagonal" sets `{(v,v') : Θ v = Θ v'}`.

## 2. The proof

**Step 1 (exact fibre decomposition — NOT a relaxation).** Since `Ψ_j = 0` for `j ≤ d`
and `q^j ≠ 0`, every solution counted by `S_3(p)` satisfies `∑_i x_i^j = ∑_i y_i^j` for
`j ≤ d`, hence `res x` and `res y` lie in the *same* fibre
`B_s(w) = {c ∈ (ZMod p)^s : ∑_i c_i^j = w_j, 1 ≤ j ≤ d}`. The fibres partition
`(ZMod p)^s`, so partitioning the solution set by `w` gives the **identity**

    S_3(p) = ∑_{w ∈ (ZMod p)^d} ‖ ∑_{c ∈ B_s(w)} n_c ‖²,      ‖n‖² := ∑_T n(T)²,

and, with `b = -c mod p` (so that `{x ≤ Q : x ≡ b (mod p)} = {p-c, 2p-c, …, Np-c}`,
`N = ⌊(Q+c)/p⌋`, exactly the range of `x_i = p(u_i+1) - c` in `VKS4Count`),

    S_4(c,p) = ‖ n_{(b,…,b)} ‖².

*Warning:* replacing the `j ≤ d` equations by congruences mod `p` before decomposing
into fibres is **wrong**: it multiplies the count by about `(Q/p)^d` and no longer
implies the sharp constant. The fibre decomposition above is exact because the
equations themselves are kept.

**Step 2 (Cauchy–Schwarz, purely combinatorial).** `‖∑_{c ∈ B} n_c‖² ≤ |B| · ∑_{c ∈ B} ‖n_c‖²`.
No Fourier analysis is needed here: `n_c` are genuine vectors of `ℓ²(ℤ)` (equivalently,
`M(c,c') = ⟨n_c,n_{c'}⟩` is a Gram matrix, hence positive semi-definite).

**Step 3 (AM–GM — the only step that needs the Fourier transform).** For every `c`,

    ‖n_c‖² ≤ (1/s) ∑_{i=1}^{s} ‖ n_{(c_i,…,c_i)} ‖².

Indeed, by discrete Parseval over `τ ∈ range N` with `N > 2·max|Θ|` (card `_FOURIER`):

    ‖n_c‖² = N⁻¹ ∑_τ |R(τ)|² ∏_{i=1}^s |G_{c_i}(τ)|²,
    R(τ) = ∑_{z ∈ Z} e(τ Θ_z(z)/N),   G_b(τ) = ∑_{x ≤ Q, x ≡ b (p)} e(τ w(x)/N),

the factorisation being valid because `Θ` is *additive* in the coordinates `x_i`; and
`|R(τ)|²·|G_b(τ)|^{2s}` is exactly the transform of `n_{(b,..,b)}`. Now apply AM–GM
pointwise in `τ`: `∏_i |G_{c_i}|² ≤ (1/s) ∑_i |G_{c_i}|^{2s}`.

**Step 4 (fibre bound, card `_NEWTON`).** `|B_s(w)| ≤ d! · p^{s-d}` — Ford p. 15,
items (2)–(3): free choice of `c_{d+1},…,c_s` (`p^{s-d}`), and `|B_d(v)| ≤ d!` by the
Newton–Girard identities over `ZMod p` (`m` invertible mod `p` for `m ≤ d < p`), exactly
as in `.../VKIntegralAux/NewtonBase.lean` (which proves the same thing over `ℚ`).

**Step 5 (assembly).**

    S_3 = ∑_w ‖∑_{c∈B_s(w)} n_c‖²
        ≤ ∑_w |B_s(w)| ∑_{c ∈ B_s(w)} ‖n_c‖²                        (Step 2)
        ≤ ∑_w |B_s(w)| · (1/s) ∑_i ∑_{c ∈ B_s(w)} ‖n_{c^{(i)}}‖²     (Step 3)
        ≤ max_w |B_s(w)| · (1/s) ∑_i ∑_{c ∈ (ZMod p)^s} ‖n_{c^{(i)}}‖²
        = d! p^{s-d} · (1/s) · s · p^{s-1} ∑_b ‖n_{(b,..,b)}‖²      (Step 4)
        = d! p^{2s-d-1} ∑_b S_4(b,p) ≤ d! p^{2s-d} · max_c S_4(c,p).

(The reindexing `∑_{c ∈ (ZMod p)^s} ‖n_{c^{(i)}}‖² = p^{s-1} ∑_b ‖n_{(b,..,b)}‖²` holds
because the summand depends only on `c_i`; the factor `1/s · s = 1` cancels exactly,
which is why the AM–GM form of Step 3 is indispensable.)

## 3. What remains for `FIX_M02D6C2A1CAE_S34B`

Once `_NEWTON` and `_FOURIER` are in mainline, `S3ToS4.lean` only has to
(1) set up `V`, `Θ`, `n_c` and prove the two identities of Step 1
(`Fintype.card` manipulations: partition by the fibre, then by `T`),
(2) prove the factorisation `∑_T n_c(T)·e(τT/N) = R(τ)·∏_i G_{c_i}(τ)` used in Step 3,
(3) run Step 5.


## 6. Reference implementation available

A **complete and compiling** implementation of the module requested by
`FIX_M02D6C2A1CAE_S34B_FOURIER` (`Lemma32Aux/DiscreteFourier.lean`) is in
`docs/shared/notes/M02D6C2A1CAE/DiscreteFourier-reference.lean`; it can be pasted
verbatim into the card's `ownedPaths` file (it imports only `Mathlib`, contains no
`sorry`/`axiom`/`native_decide`, and provides exactly the API listed in that card's
description, so its target `verify_*` theorems go through unchanged).
