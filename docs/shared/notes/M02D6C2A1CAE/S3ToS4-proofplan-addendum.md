# `S3ToS4` proof plan — addendum (2026-12-27, second statement correction)

Card `FIX_M02D6C2A1CAE_S34B` was abandoned with `INVALID_STATEMENT`: its pin is **false**,
because in addition to `1 ≤ q` (first correction, card `FIX_M02D6C2A1CAE_S34`) the hypothesis
`d ≤ k` is missing.  The corrected statement is in
`docs/shared/notes/M02D6C2A1CAE/S3ToS4.lean`; the machine-checked counterexample is
`docs/shared/notes/M02D6C2A1CAE/S3ToS4-counterexample2.lean`
(`cx0_counterexample : ¬ CXStatement`).

## Why `d ≤ k` is needed

`VKCountKCond` has one equation per `j : Fin k`, i.e. it constrains the power sums
`∑_i x_i^{j+1}` only for `1 ≤ j+1 ≤ k`.  Ford's step 3 (p. 15) starts from
`∑_i x_i^j = ∑_i y_i^j` for `1 ≤ j ≤ d`, which comes from `Ψ_j = 0` for `j ≤ d`
(vacuous when `d ≤ k`) and `q^j ≠ 0`.  If `k < d`, then `VKPolyType k d T Ψ` forces
`Ψ = 0`, the equations stop at `j = k`, and the residue vectors of `x` and `y` need **not**
lie in the same fibre `B_s(w)` of `(ZMod p)^d`.

Counterexample (machine checked): `k = 0, s = 2, d = 1, P = 1, Q = 10, T = 1, Ψ = ()`,
`q = 1, p = 2`:

* `VKS3Count 0 2 1 1 10 Ψ 1 2 = ⌊10⌋^4 = 10000` (no equations; `VKJacFirst 0 1 Ψ z` is the
  determinant of the `0 × 0` matrix, i.e. `1`, not divisible by `2`);
* `VKS4Count 0 2 1 1 10 Ψ 1 2 c = ⌊(10+c)/2⌋^4 = 625` for `c = 0, 1`;
* RHS `= 1! * 2^(2*2-1) * 625 = 5000 < 10000`.

Asymptotic family: `k < d < p`, `Ψ = 0`, `q = 1`, `P = 1`, `Q → ∞` gives
`S_3 ~ Q^(2s-k)` versus RHS `~ d! p^(k-d) Q^(2s-k)`, and `d! < p^d`, so the ratio tends to
`p^(d-k)/d! > 1` for `d ≥ 2` (tiny concrete case `k = 1, s = 3, d = 2, p = 3, Q = 6`,
`Ψ = (0)`: `S_3 = 4332 > 3240 = 2! · 3^4 · 20`).

With `d ≤ k` the original proof plan (`S3ToS4-proofplan.md`, Steps 1–5) is valid verbatim:
every power sum `1 ≤ j ≤ d` is constrained by an equation of `VKCountKCond`.
Ford's Lemma 3.2 itself has `d ≤ r - 1 ≤ k - 1`, so the application
(`VKLemma32Statement`) always satisfies `d ≤ k`.

## Status of the auxiliary API (both landed in mainline)

* `.../Lemma32Aux/NewtonFibre.lean` (`FIX_M02D6C2A1CAE_S34B_NEWTON`, COMPLETED):
  `VKFibre {R} [CommRing R] [Fintype R] [DecidableEq R] (s d : Nat) (w : Fin d → R)`,
  `vkFibre_card_d : (VKFibre d d v).card ≤ Nat.factorial d` for `d < p`,
  `vkFibre_card : (VKFibre s d w).card ≤ Nat.factorial d * p ^ (s - d)` for `d ≤ s`.
  (Note: `VKFibre` is stated for a general finite commutative ring `R`; instantiate at
  `R = ZMod p` with `[Fact p.Prime]`.)
* `.../Lemma32Aux/DiscreteFourier.lean` (`FIX_M02D6C2A1CAE_S34B_FOURIER`, COMPLETED):
  `VKExp N m = exp (2 π i m / N)`, `vkExp_add`, `vkExp_norm`, `vkExp_eq_one_iff`,
  `vkExp_orthogonality(_zero)`, `vk_parseval`, `vk_indicator`, `vk_amgm_real`,
  `vk_amgm_complex`.


## Partial reference implementation (compiles, no `sorry`)

`docs/shared/notes/M02D6C2A1CAE/S3ToS4-reference-partial.lean` is a **compiling** Lean file
(555 lines, checked with `vl.sh check --kind LEAN`, no `sorry`/`axiom`/`native_decide`) that
already contains, for the corrected statement:

* the discrete character toolkit (`vkChar`, `vkVecChar`, `sum_vkVecChar_eq`, ...),
* `vk34V` / `vk34U` / `vk34W` (the equation vector; `x_i` is represented as `x.val + 1`),
  `vk34TZ` (`p ∤ J_{k-d}(z)`), `vk34ρ` (`(x_i + 1) mod p`),
* `vk34_same_fibre` (**fibre rigidity**: `d ≤ k`, `1 ≤ q`, `VKPolyType k d T Ψ`, `W = 0`
  ⟹ `∑_i x_i^{j+1} = ∑_i y_i^{j+1}` in `ZMod p` for `j < d`),
* `vk34_master` / `vk34_master_real`: the **master identity** for an arbitrary predicate `Pr`
  on `x`-tuples,
* `vk34_sum_fibre_map` and `vk34_g_Xc`: the **factorisation** of the `x`-character sum over
  residue classes mod `p` (`g_C α = ∑_{c ∈ C} ∏_i G_{c i} α`).

The remaining steps (1–5 of the blueprint above) are untouched.  Two practical pitfalls found
while extending it:

* `Fintype (ZMod p)` needs `[NeZero p]` (from `hp : p.Prime` via `haveI : NeZero p := ⟨hp.ne_zero⟩`);
* do **not** use `Fintype.card_congr` between the subtype of `VKS3Count` and a subtype of a
  different ambient type (`... × {x // Pr x}`): the `Fintype` instances synthesized for
  `{x // (fun _ => True) x}` are not definitionally equal in different elaboration contexts
  (`instDecidableTrue` vs `Classical.propDecidable`) and instance unification spins
  (`whnf` timeout).  Rewrite both counts with `Fintype.card_subtype` and use
  `Finset.card_bij` between the two filtered `Finset`s instead.

## Lean-level blueprint for `S3ToS4.lean` (card `FIX_M02D6C2A1CAE_S34C`)

`.../Lemma32Aux/S4VsS6.lean` (COMPLETED, 1094 lines) proves the *neighbouring* statement
`S_4(c,p) ≤ 2 S_6(c,p)` by exactly the technique needed here, and can be used as a
template: it contains (as `private` lemmas, so they must be copied, not imported)

* `vkChar` / `vkVecChar` on `ZMod M` and the orthogonality law
  `sum_vkVecChar_eq : ∑ α : Fin k → ZMod M, vkVecChar M α v = if (∀ j, v j = 0) then M^k else 0`
  for `(v j).natAbs < M` (characteristic-function filter without any analysis);
* `vkS46_master`: the "master identity"
  `∑ α, |F α|² |g α|^{2s} = M^k * #{t : Quad // ∀ j, W t j = 0}`,
  where `F α = ∑_{z ∈ Z, p ∤ J(z)} χ(V(z))`, `g α = ∑_u χ(U(u))` and `W` is the full
  equation vector; `M` is chosen `vkS46M ...` larger than twice every `natAbs` of `W`;
* the size bounds `vkS46MaxΨ`, `vkS46MaxU`, `vkS46M`, `vkS46V_natAbs_le`,
  `vkS46U_natAbs_le`, `vkS46W_natAbs_lt`;
* the reduction `vkS46_card_good_eq` (splitting `p ∣ J(z) J(w)` into `p ∣ J(z) ∨ p ∣ J(w)`).

Steps to formalize (with the corrected hypothesis `d ≤ k`):

1. **Vectors.**  With `Z = {z : Fin k → Fin ⌊P⌋₊ // ¬ (p:ℤ) ∣ VKJacFirst k d Ψ (fun i => z_i+1)}`,
   `V(z)_j = ∑_{i<k} (Ψ j).eval (z_i+1)` and
   `U(u)_j = q^{j+1} * (u+1)^{j+1}` (`u : Fin ⌊Q⌋₊`), the equation vector of a tuple
   `(z,w,x,y)` is `W = V(z) - V(w) + ∑_i U(x_i) - ∑_i U(y_i)`; `W = 0` is literally
   `VKCountKCond`, and `VKS3Count` is the number of such tuples with `z, w ∈ Z`
   (use `p.Prime` for `p ∣ a*b ↔ p ∣ a ∨ p ∣ b`).
2. **Fibre decomposition.**  From `d ≤ k`, `VKPolyType k d T Ψ` (`Ψ_j = 0` for `j+1 ≤ d`)
   and `1 ≤ q`: `W = 0` implies `q^{j+1} ∑_i (x_i^{j+1} - y_i^{j+1}) = 0`, hence
   `∑_i x_i^{j+1} = ∑_i y_i^{j+1}` in `ℤ`, hence in `ZMod p`.  So the residue vectors
   `ρ(x)_i = (x_i + 1 : ZMod p)` of `x` and `y` lie in the **same** fibre
   `VKFibre s d w` (`w : Fin d → ZMod p`).  Fibres partition `(Fin s → ZMod p)`, so
   splitting the solution set by `w` is a disjoint union:
   `S_3 = ∑_w #{ (z,w',x,y) : z,w' ∈ Z, ρ(x), ρ(y) ∈ VKFibre s d w, W = 0 }`.
   (Do **not** weaken the `j ≤ d` equations to congruences mod `p`; keep them exact.)
3. **Master identity per fibre.**  With `X_C := {x : Fin s → Fin ⌊Q⌋₊ // ∀ i, ρ(x)_i ∈ C}`
   and `g_C α = ∑_{x ∈ X_C} vkVecChar M α (∑_i U(x_i))`, the `vkS46_master` argument gives
   `∑ α, |F α|² |g_C α|² = M^k * #{ (z,w,x,y) : z,w ∈ Z, x,y ∈ X_C, W = 0 }` for any
   `C : Finset (Fin s → ZMod p)` (in particular `C = VKFibre s d w`, or `C = {b}`).
4. **Factorisation by residues.**  `g_C α = ∑_{c ∈ C} ∏_i G_{c i} α`, where
   `G_b α = ∑_{u : Fin ⌊Q⌋₊, (u+1 : ZMod p) = b} vkVecChar M α (U(u))`; this uses
   `vkVecChar` multiplicativity (`vkVecChar_sum_finset`) and
   `(i : Fin s) → VK3C (c i)` for the fibre `X_{c}` (product over coordinates).
5. **Cauchy–Schwarz + AM–GM pointwise in `α`.**
   `|g_C α|² = |∑_{c ∈ C} ∏_i G_{c i} α|² ≤ |C| ∑_{c ∈ C} ∏_i |G_{c i} α|²`
   and `∏_i |G_{c i} α|² ≤ (1/s) ∑_i |G_{c i} α|^{2s}` (`vk_amgm_complex`).
6. **Collapse.**  `∑_α |F α|² |G_b α|^{2s} = M^k * #{x, y all in class b, W = 0}`
   by Step 3 with `C = {b}`.  For `b = -(c : ZMod p)` (`c < p`) this cardinality is exactly
   `VKS4Count k s d P Q Ψ q p c` via the bijection
   `u_i ↦ x_i = p (u_i + 1) - c` between `Fin ⌊(Q+c)/p⌋₊` and
   `{x : Fin ⌊Q⌋₊ // (x+1 : ZMod p) = -(c : ZMod p)}`.
7. **Bookkeeping.**  `|VKFibre s d w| ≤ d! p^{s-d}` (`vkFibre_card`), and for each fixed
   `i : Fin s`, `∑_{c : Fin s → ZMod p} f(c i) = p^{s-1} ∑_b f(const b)`; hence
   `S_3 ≤ d! p^{s-d} * (1/s) * s * p^{s-1} * ∑_{c<p} S_4(c,p)`
   `= d! p^{2s-d-1} ∑_{c<p} S_4(c,p) ≤ d! p^{2s-d} max_c S_4(c,p)`.
   (Since `d + 1 ≤ s`, `2s - d - 1 ≥ 0`.)

Degenerate cases: with `d ≤ k`, `k = 0` forces `d = 0`; then there are no equations and
`VKS3Count = ⌊Q⌋^{2s}`, `VKS4Count c = ⌊(Q+c)/p⌋^{2s}`, and
`⌊Q⌋ ≤ p ⌊(Q + (p-1))/p⌋` gives the inequality (equality is attained for `Q = mp`).
The blueprint above also covers `k = 0` (empty `Fin k` sums) if the lemmas are stated
without a `0 < k` hypothesis.

The theorems to deliver (unchanged names, statement in
`docs/shared/notes/M02D6C2A1CAE/S3ToS4.lean`):

```
def VKS3ToS4Statement : Prop :=
  ∀ (k s d : ℕ) (P Q : ℝ) (T : ℤ) (Ψ : Fin k → Polynomial ℤ) (q p : ℕ),
    d + 1 ≤ s → d ≤ k → d < p → p.Prime → 0 ≤ P → 0 ≤ Q → 1 ≤ q →
    VKPolyType k d T Ψ →
    VKS3Count k s d P Q Ψ q p ≤
      Nat.factorial d * p ^ (2 * s - d) *
        ((Finset.range p).sup (fun c => VKS4Count k s d P Q Ψ q p c))

theorem vk_lemma32_s3_to_s4 : VKS3ToS4Statement
```
