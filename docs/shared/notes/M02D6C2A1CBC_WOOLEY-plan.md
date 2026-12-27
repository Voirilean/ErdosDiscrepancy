# M02D6C2A1CBC_WOOLEY — split plan and proof route

Card `M02D6C2A1CBC_WOOLEY` (root-level PROOF card) asks for a proof of

```lean
def VKJac (d : ℕ) (f : Fin d → MvPolynomial (Fin d) ℤ) (x : Fin d → ℤ) : ℤ :=
  Matrix.det (fun i j : Fin d => MvPolynomial.eval x (MvPolynomial.pderiv i (f j)))

def VKNonSingularCount (d : ℕ) (f : Fin d → MvPolynomial (Fin d) ℤ) (p s : ℕ) : ℕ :=
  Fintype.card { x : Fin d → Fin (p ^ s) //
    (∀ j : Fin d,
      (MvPolynomial.eval (fun i => ((x i : ℕ) + 1 : ℤ)) (f j)) % ((p ^ s : ℕ) : ℤ) = 0) ∧
    ¬ (p : ℤ) ∣ VKJac d f (fun i => ((x i : ℕ) + 1 : ℤ)) }

def VKNonSingularStatement : Prop :=
  ∀ (d : ℕ) (f : Fin d → MvPolynomial (Fin d) ℤ) (kk : Fin d → ℕ) (p s : ℕ),
    1 ≤ d → p.Prime → 1 ≤ s → (∀ j : Fin d, (f j).totalDegree ≤ kk j) →
    VKNonSingularCount d f p s ≤ ∏ j : Fin d, kk j

theorem vk_non_singular : VKNonSingularStatement
```

This is Ford, arXiv:1910.08209, Lemma 2.4 (p. 11), attributed to T. D. Wooley,
*A note on simultaneous congruences*, J. Number Theory 58 (1996) 288–297
(`docs/shared/papers/Wooley1996-SimultaneousCongruences.pdf`).

## Route used by this split (elementary, avoids Wooley's Lemma 2)

The original Wooley proof uses an elaborate effective elimination lemma
(generic polynomials, transcendence bases, deformation with Lemma 1).  A much
simpler route for the *non-singular* count is the Matoušek–Chen–Kayal–Wigderson
proof of Bézout's inequality for non-singular zeros, adapted from `ℝ` to the
power-series field `𝔽_p((t))` (or to `ℤ_p`).  See

* J. Matoušek, *Polynomials*, a chapter for the Mathematics++ Lecture Notes
  (rev. 19/V/14), Theorem 9.2, Lemma 9.3 and §9.2,
  `https://kam.mff.cuni.cz/~matousek/polychap.pdf`,
* X. Chen, N. Kayal, A. Wigderson, *Partial derivatives in arithmetic
  complexity and beyond*, Found. Trends Theor. Comput. Sci. 6 (2010), §5.

The only external algebraic inputs are:

1. **Taylor expansion (first order).** For any commutative ring `S`,
   `f : MvPolynomial (Fin d) S`, `y h : Fin d → S`, `t : S`, there is `r : S`
   with
   `eval (y + t • h) f = eval y f + t * (∑ i, h i * eval y (∂_i f)) + t^2 * r`.
   This is proven by a short induction on `MvPolynomial` (C, X, +, *).

2. **Eliminant (Matoušek Lemma 9.3).** Let `K` be a field, `f_j ∈ K[x_1,…,x_d]`
   with `1 ≤ d_j` and `deg f_j ≤ d_j`, and let `π` be a polynomial with
   `deg π ≤ 1`.  Put `D = d_1 ⋯ d_d`.  Then there is a nonzero
   `h ∈ K[y_1,…,y_d,z]` such that
   * `h(f_1,…,f_d,π) = 0` identically, and
   * `deg_z h ≤ D`.
   Proof: consider monomials `y^α z^{α_{d+1}}` with weighted degree
   `w(α) = ∑ d_i α_i + α_{d+1} ≤ W` and `α_{d+1} ≤ D`.  If their number
   exceeds the dimension `C(W+d, d)` of the space of degree-`≤ W` polynomials
   in `x`, substitution `y_i ↦ f_i`, `z ↦ π` is linearly dependent; a nontrivial
   relation is the desired `h`.  The count is
   `|A(W)| ≥ (D+1) N(W-D)` where
   `N(T) = #{α ∈ ℕ^d : ∑ d_i α_i ≤ T} ≥ D^{-1} C(T+d, d)`.
   The last inequality follows by partitioning
   `B(T) = {β ∈ ℕ^d : ∑ β_i ≤ T}` (cardinality `C(T+d,d)`) by the `D` residue
   classes `(β_i mod d_i)`; the zero class is largest via `β ↦ β - r`.
   Take `W > d D (D+1)` to finish.  (Stars and bars
   `|B(T)| = C(T+d,d)` is proven by the usual induction using Pascal's identity.)

3. **Formal implicit function theorem over power series.** Let `K` be a field,
   `f : Fin d → MvPolynomial (Fin d) K`, `a : Fin d → K`, and suppose
   `det (∂_i f_j(a))` is a unit (i.e. nonzero).  For every
   `δ : Fin d → PowerSeries K` with `constantCoeff (δ_j) = f_j(a)`, there is
   `x : Fin d → PowerSeries K` with `constantCoeff (x_i) = a_i` and
   `f_j(x) = δ_j` (`MvPolynomial.eval₂ (PowerSeries.C K) x (f j) = δ j`).
   Moreover, any two solutions with the same constant terms `a` have equal
   coefficients in degrees `< M` whenever their right-hand sides agree in
   degrees `< M`.
   Proof: construct the coefficients of `x` recursively.  If the coefficients
   of degree `< n` are known (`y`), the coefficient of `X^n` in `f_j(y + X^n h)`
   is, using Taylor (1) and `2n ≥ n+1` for `n ≥ 1`,
   `[X^n] f_j(y) + ∑_i h_{i,0} · ∂_i f_j(a)`.
   Since the Jacobian matrix at `a` is invertible over `K`, the `n`-th
   coefficient is uniquely determined by solving a linear system.  The
   uniqueness mod `X^M` follows by the same induction on the coefficient degree.

4. **Mod `p^s` ↔ mod `p` bridge (Hensel lifting, one digit at a time).**
   For `d ≥ 1`, `p` prime and `s ≥ 1`, the number of non-singular solutions
   modulo `p^s` equals the number of non-singular solutions modulo `p`.
   More precisely it equals the number of `a : Fin d → ZMod p` with
   `f_j(a) = 0` and `det(∂_i f_j(a)) ≠ 0` (after mapping coefficients to
   `ZMod p`).  Proof: each non-singular solution mod `p^m` lifts uniquely to
   mod `p^{m+1}` by writing `A + p^m H`, applying Taylor (1) with `t = p^m`,
   and inverting the Jacobian matrix modulo `p`.  Reduction mod `p^m` is the
   inverse map; iterate from `m = 1` to `m = s` and identify
   `Fin (p^s) ↔ ZMod (p^s)` via `x ↦ x + 1`.

5. **Mod `p` bound by perturbation (the main step).**  Let `p` be prime,
   `d ≥ 1`, `f_j ∈ F_p[x_1,…,x_d]`, `1 ≤ k_j`, `deg f_j ≤ k_j`, `D = ∏ k_j`.
   Then the number `N` of `a ∈ (F_p)^d` with `f_j(a) = 0` and
   `det(∂_i f_j(a)) ≠ 0` satisfies `N ≤ D`.
   Proof:
   * If `N ≤ 1`, trivial since `D ≥ 1`.  Assume `N ≥ 2`.
   * For each such `a_l`, apply (3) with `δ = 0` to get an exact lift
     `α_l ∈ (R)^d`, `R = PowerSeries (ZMod p)`, with constant term `a_l`.
   * Choose a linear polynomial `π(x) = ∑ c_i x_i` with coefficients
     `c_i ∈ R` (viewed in `K = FractionRing R`) such that the `π(α_l)` are
     pairwise distinct.  One explicit construction: choose
     `ξ ∈ R` with `P_{ll'}(ξ) ≠ 0` for all `l < l'`, where
     `P_{ll'}(X) = ∑_i (α_l - α_{l'})_i X^i ∈ R[X]` is a nonzero polynomial
     (`α_l` have distinct constant terms), and set `c_i = ξ^i`.  Such `ξ`
     exists because `R` is an infinite integral domain and a nonzero
     polynomial has finitely many roots (`Polynomial.finite_setOf_isRoot`).
     (Alternatively choose coefficients in the infinite field `K` and clear
     denominators; the explicit `ξ` construction keeps coefficients in `R`.)
   * Apply (2) over `K` to the `f_j` (with coefficients mapped from `F_p` to
     `K`) and `π` to obtain `h ∈ K[y,z]`, `h ≠ 0`, `deg_z h ≤ D`,
     `h(f,π) = 0`.
   * Clear denominators of the finitely many coefficients of `h` (using
     `IsLocalization.surj` for `FractionRing R`) to get `s ∈ R \ {0}` and
     `h' ∈ R[y,z]` nonzero with `h' = s • h`.  Write
     `h' = ∑_{l ≤ D} c_l(y) z^l` with some `c_l ∈ R[y]` nonzero.
     Choose `ε : Fin d → R` with `c_{l_0}(t^M ε) ≠ 0`: this is a nonzero
     polynomial in `ε` over the infinite domain `R`, so `MvPolynomial.funext`
     (contrapositive) provides a point.  Put `δ_j = X^M * ε_j` in `R`.
     Then `h(δ, z)` is not the zero polynomial in `z` over `K`.
   * For each `a_l`, apply (3) with this `δ` and the same constant term `a_l`
     (the constant term of `δ_j` is `0 = f_j(a_l)`) to get
     `β_l ∈ R^d` with `f(β_l) = δ`.  By the uniqueness part of (3),
     `β_l ≡ α_l (mod X^M)` for `M` larger than the maximum `X`-adic valuation
     of `π(α_l) - π(α_{l'})` (`l ≠ l'`).  Hence the `N` values
     `π(β_l) ∈ R ⊂ K` are pairwise distinct.
   * Since `f(β_l) = δ`, we have `h(δ, π(β_l)) = h(f(β_l), π(β_l)) = 0`.
     Thus the nonzero univariate polynomial `h(δ, ·) ∈ K[z]` of degree `≤ D`
     has `N` distinct roots in the field `K`, so `N ≤ D`.
     (`Polynomial.card_roots'` or the standard root bound over a field.)

6. **Assembly.**  Given the pinned data, if some `kk j = 0`, then `f j` has
   total degree `≤ 0`, hence is a constant; its partial derivatives vanish, so
   the Jacobian determinant is zero and both sides are `0`.  Otherwise all
   `kk j ≥ 1`; apply (4) to replace the mod `p^s` count by the `ZMod p` count
   of the mapped polynomials, and apply (5) to bound it by `∏ kk j`.  The
   degree bound survives `MvPolynomial.map` because the support of `map φ f` is
   contained in the support of `f` (`MvPolynomial.support_map_subset`).

## Children (single-sink DAG)

All modules use the flat namespace
`ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux`
(import `Mathlib` only; never import `Targets.*`).  Let
`Aux = src/ErdosDiscrepancy/Impl/VKNonSingularAux`
(the auxiliary modules are deliberately placed outside
`src/ErdosDiscrepancy/Impl/LogAveragedElliott`, which is owned by the unfinished
milestone card `M02`, so that the split children do not conflict with `M02`'s
directory ownership; the parent card `M02D6C2A1CBC_WOOLEY` keeps ownership of
`.../SmoothSystemAux/CountingToolsAux/NonSingular.lean`, which after the
children is a thin module importing `Aux/Assembly.lean`).

| code | file | statement | depends on |
| --- | --- | --- | --- |
| `M02D6C2A1CBC_WOOLEYT` | `Aux/Taylor.lean` | `vk_taylor : VKTaylorStatement` (first-order Taylor, item 1) | — |
| `M02D6C2A1CBC_WOOLEYE` | `Aux/Eliminant.lean` | `vk_eliminant : VKEliminantStatement` (Matoušek Lemma 9.3, item 2) | — |
| `M02D6C2A1CBC_WOOLEYF` | `Aux/FormalIFT.lean` | `vk_formal_ift : VKFormalIFTStatement` (item 3) | `T` |
| `M02D6C2A1CBC_WOOLEYH` | `Aux/HenselBridge.lean` | definitions + `vk_non_singular_mod_prime : VKNonSingularModPrimeStatement` (item 4) | `T` |
| `M02D6C2A1CBC_WOOLEYP` | `Aux/ModPCount.lean` | `vk_mod_p_count : VKModPCountStatement` (item 5) | `E`, `F` |
| `M02D6C2A1CBC_WOOLEYS` | `Aux/Assembly.lean` (sink) | `vk_non_singular : VKNonSingularStatement` (item 6) | `H`, `P` |

## Exact statement pins

### `VKTaylorStatement`

```lean
def VKTaylorStatement : Prop :=
  ∀ (S : Type) [CommRing S] (d : ℕ) (f : MvPolynomial (Fin d) S)
    (y h : Fin d → S) (t : S),
    ∃ r : S,
      MvPolynomial.eval (fun i => y i + t * h i) f =
        MvPolynomial.eval y f +
          t * (∑ i : Fin d, h i * MvPolynomial.eval y (MvPolynomial.pderiv i f)) +
          t ^ 2 * r
```

### `VKEliminantStatement`

```lean
def VKEliminantStatement : Prop :=
  ∀ (K : Type) [Field K] (d : ℕ)
    (f : Fin d → MvPolynomial (Fin d) K) (π : MvPolynomial (Fin d) K)
    (kk : Fin d → ℕ),
    1 ≤ d → (∀ j, 1 ≤ kk j) →
    (∀ j, (f j).totalDegree ≤ kk j) →
    π.totalDegree ≤ 1 →
    ∃ h : MvPolynomial (Fin (d + 1)) K,
      h ≠ 0 ∧
      MvPolynomial.aeval (Fin.snoc f π) h = 0 ∧
      MvPolynomial.degreeOf (Fin.last d) h ≤ ∏ j : Fin d, kk j
```

### `VKFormalIFTStatement`

```lean
def VKFormalLiftStatement : Prop :=
  ∀ (K : Type) [Field K] (d : ℕ)
    (f : Fin d → MvPolynomial (Fin d) K) (a : Fin d → K)
    (hjac : IsUnit (Matrix.det (Matrix.of fun i j : Fin d =>
        MvPolynomial.eval a (MvPolynomial.pderiv i (f j)))))
    (δ : Fin d → PowerSeries K),
    (∀ j, PowerSeries.constantCoeff K (δ j) = MvPolynomial.eval a (f j)) →
    ∃ x : Fin d → PowerSeries K,
      (∀ i, PowerSeries.constantCoeff K (x i) = a i) ∧
      (∀ j, MvPolynomial.eval₂ (PowerSeries.C K) x (f j) = δ j)

def VKFormalLiftUniqueStatement : Prop :=
  ∀ (K : Type) [Field K] (d : ℕ)
    (f : Fin d → MvPolynomial (Fin d) K) (a : Fin d → K)
    (hjac : IsUnit (Matrix.det (Matrix.of fun i j : Fin d =>
        MvPolynomial.eval a (MvPolynomial.pderiv i (f j)))))
    (M : ℕ) (δ δ' : Fin d → PowerSeries K)
    (hδ : ∀ j n, n < M → PowerSeries.coeff K n (δ j) = PowerSeries.coeff K n (δ' j))
    (x x' : Fin d → PowerSeries K)
    (hx : ∀ i, PowerSeries.constantCoeff K (x i) = a i)
    (hx' : ∀ i, PowerSeries.constantCoeff K (x' i) = a i)
    (hfx : ∀ j, MvPolynomial.eval₂ (PowerSeries.C K) x (f j) = δ j)
    (hfx' : ∀ j, MvPolynomial.eval₂ (PowerSeries.C K) x' (f j) = δ' j),
    ∀ i n, n < M → PowerSeries.coeff K n (x i) = PowerSeries.coeff K n (x' i)

def VKFormalIFTStatement : Prop :=
  VKFormalLiftStatement ∧ VKFormalLiftUniqueStatement
```

(Note the comma after the last hypothesis of `VKFormalLiftUniqueStatement` —
it is a binder of the Π-type, not the end of a theorem type.)

### `VKModPCountStatement`

```lean
def VKModPCountStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (d : ℕ)
    (f : Fin d → MvPolynomial (Fin d) (ZMod p)) (kk : Fin d → ℕ),
    1 ≤ d → (∀ j, 1 ≤ kk j) → (∀ j, (f j).totalDegree ≤ kk j) →
    Fintype.card { a : Fin d → ZMod p //
      (∀ j, MvPolynomial.eval a (f j) = 0) ∧
      (Matrix.det (Matrix.of fun i j : Fin d =>
        MvPolynomial.eval a (MvPolynomial.pderiv i (f j)))) ≠ 0 }
      ≤ ∏ j : Fin d, kk j
```

### Definitions and `VKNonSingularModPrimeStatement` (in `HenselBridge.lean`)

The three definitions `VKJac`, `VKNonSingularCount`, `VKNonSingularStatement`
are copied verbatim from the card pin (they must stay definitionally identical
to the target contract).  Add

```lean
def VKNonSingularZModCount (d : ℕ) (f : Fin d → MvPolynomial (Fin d) ℤ) (p : ℕ) [Fact p.Prime] : ℕ :=
  Fintype.card { a : Fin d → ZMod p //
    (∀ j : Fin d, MvPolynomial.eval a
      (MvPolynomial.map (Int.castRingHom (ZMod p)) (f j)) = 0) ∧
    Matrix.det (Matrix.of fun i j : Fin d =>
      MvPolynomial.eval a (MvPolynomial.pderiv i
        (MvPolynomial.map (Int.castRingHom (ZMod p)) (f j)))) ≠ 0 }

def VKNonSingularModPrimeStatement : Prop :=
  ∀ (d : ℕ) (f : Fin d → MvPolynomial (Fin d) ℤ) (p s : ℕ) [Fact p.Prime],
    1 ≤ d → 1 ≤ s →
    VKNonSingularCount d f p s = VKNonSingularZModCount d f p
```

### Sink `Aux/Assembly.lean`

Imports `Eliminant`, `FormalIFT`, `HenselBridge`, `ModPCount` (and transitively
`Taylor`) and proves

```lean
theorem vk_non_singular : VKNonSingularStatement
```

The parent card `M02D6C2A1CBC_WOOLEY` owns
`src/.../SmoothSystemAux/CountingToolsAux/NonSingular.lean`; after all children
are integrated, it only needs to be a thin module importing
`ErdosDiscrepancy.Impl.VKNonSingularAux.Assembly` (so the parent target
`src/Targets/M02D6C2A1CBC_WOOLEY.lean` resolves `VKNonSingularStatement` and
`vk_non_singular`).

## Formalization hints

* `MvPolynomial.pderiv` is a derivation; `MvPolynomial.pderiv_map` relates it
  to `MvPolynomial.map`; `MvPolynomial.eval₂` evaluates a polynomial over `K`
  at elements of a `K`-algebra.
* `MvPolynomial.induction_on` gives the C / X / + / * induction for the Taylor
  lemma (for multiplication use `L_{gh} = g(a) L_h + h(a) L_g`, and collect the
  `t^2`-remainder into one term).
* `MvPolynomial.finSuccEquiv` converts `MvPolynomial (Fin (d+1)) K` to
  `Polynomial (MvPolynomial (Fin d) K)` and extracts the `z`-coefficients.
* For the stars-and-bars count of `B(T) = {β : Fin d → ℕ // ∑ β_i ≤ T}`,
  induction on `d` with `Finset.sum_range_succ`/hockey-stick
  (`Nat.sum_range_choose` style) is enough; `Nat.choose` satisfies Pascal.
* `Polynomial.card_roots'`/`Polynomial.finite_setOf_isRoot` give the root
  bounds over integral domains/fields; `MvPolynomial.funext` (with
  `[IsDomain R] [Infinite R]`) turns a nonzero polynomial into a nonzero
  evaluation.  `PowerSeries (ZMod p)` is a domain; it is infinite because
  `n ↦ PowerSeries.X ^ n` is injective (`PowerSeries.coeff_X_pow`).
* For the mod-`p^s` bridge, work in `ZMod (p^m)`; the condition `p ∤ J` is
  equivalent to `IsUnit J` in `ZMod (p^m)`.  The lifting step writes
  `A + p^m H` and uses `vk_taylor` with `t = (p^m : ℤ)` (or in `ZMod (p^{m+1})`)
  and `p^{m+1} ∣ (p^m)^2` for `m ≥ 1`.
* In the sink, the case `kk j = 0` forces `f j` to be a constant
  (`MvPolynomial.totalDegree_eq_zero_iff_eq_C`), hence has zero partial
  derivatives and the Jacobian determinant vanishes.
