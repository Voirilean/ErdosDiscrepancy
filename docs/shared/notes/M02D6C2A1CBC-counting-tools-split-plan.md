# M02D6C2A1CBC — split plan: counting tools (Proposition ZRD, Wooley Lemma 2.4, `J_{t,k,h} ≤ k^t |B|^t`)

Written by session `cb7d391d-dd80-4fe9-b50a-8425b10f4dc3` when splitting card
`M02D6C2A1CBC`.  The statement pins are those of
`docs/shared/notes/M02D6C2A1CB-ford4-split-plan.md` §2 (lines 177–218), which follow
Kevin Ford, *Vinogradov's integral and bounds for the Riemann zeta function*,
Proc. London Math. Soc. (3) 85 (2002), 565–633, arXiv:1910.08209
(`docs/shared/papers/Ford2002-VinogradovIntegral.pdf`):

* Proposition ZRD (p. 12),
* Lemma 2.4 (p. 11, due to Wooley [33]),
* the assertion `J_{t,k,h}(C(P,R)) ≤ k^t |C(P,R)|^t` used at the end of the proof of
  Lemma 4.1 (p. 34).

(The `t = k - h + 1` parameter convention of Ford's §4 is already in force in the pins.)

## 0. Why this card is split

`M02D6C2A1CBC` owns `SmoothSystemAux/CountingTools.lean` and its locked target
`src/Targets/M02D6C2A1CBC.lean`:

```lean
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.CountingTools

open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

theorem verify_m02d6c2a1cbc : VKCountingToolsStatement :=
  vk_counting_tools
```

The target bundles three statements of very different difficulty:

1. `VKZRDStatement` — an elementary finite Cauchy–Schwarz inequality (easy);
2. `VKNonSingularStatement` — **Wooley's theorem** (the 10-page paper [33] of Ford's
   bibliography; no algebraic geometry needed thanks to Wooley's elementary proof);
3. `VKIncompleteCountTopStatement` — a 0-dimensional complete-intersection
   (`Bézout`-type) count for the power-sum system, of independent interest.

Therefore the card is split into four `PROOF` cards forming a single-sink DAG.  All
files use the flat namespace
`ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux` (as in `Defs.lean`).

## 1. Children

Let `Aux = src/ErdosDiscrepancy/Impl/LogAveragedElliott/ShortSumsAux/HighFreqAux/VKZeroFreeAux/ExpSumLargeLambdaAux/SmoothSystemAux`.

| code | file | statement theorem | depends on |
| --- | --- | --- | --- |
| `M02D6C2A1CBC1` | `Aux/CountingToolsAux/ZRD.lean` | `vk_zrd : VKZRDStatement` | — |
| `M02D6C2A1CBC2` | `Aux/CountingToolsAux/NonSingular.lean` | `vk_non_singular : VKNonSingularStatement` | — |
| `M02D6C2A1CBC3` | `Aux/CountingToolsAux/TopCount.lean` | `vk_incomplete_count_top : VKIncompleteCountTopStatement` | `M02D6C2A1CBC2` |
| `M02D6C2A1CBC4` | `Aux/CountingTools.lean` (sink) | `vk_counting_tools : VKCountingToolsStatement` | `CBC1`, `CBC2`, `CBC3` |

`M02D6C2A1CBC` is rewired onto the sink `M02D6C2A1CBC4`.

`CountingToolsAux/TopCount.lean` imports `SmoothSystemAux/Defs.lean` (for
`VKIncompleteCount`) and `CountingToolsAux/NonSingular.lean`.  The sink
`CountingTools.lean` imports the three auxiliary files and contains only the
conjunction definition and its assembly.

## 2. Statement pins (authoritative text)

### `M02D6C2A1CBC1` — `CountingToolsAux/ZRD.lean`

```lean
def VKZRDStatement : Prop :=
  ∀ (n : ℕ) (α : Type) [Fintype α] [DecidableEq α]
    (f : Fin n → α → ℤ) (B : Finset α) (w : Fin n → ℤ),
    Fintype.card { xy : α × α //
        xy.1 ∈ B ∧ xy.2 ∈ B ∧ ∀ j : Fin n, f j xy.1 - f j xy.2 = w j } ≤
      Fintype.card { xy : α × α //
        xy.1 ∈ B ∧ xy.2 ∈ B ∧ ∀ j : Fin n, f j xy.1 - f j xy.2 = 0 }

theorem vk_zrd : VKZRDStatement
```

### `M02D6C2A1CBC2` — `CountingToolsAux/NonSingular.lean`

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

### `M02D6C2A1CBC3` — `CountingToolsAux/TopCount.lean`

```lean
def VKIncompleteCountTopStatement : Prop :=
  ∀ (t k h : ℕ) (B : Finset ℕ), 1 ≤ t → 1 ≤ h → h ≤ k → t + h = k + 1 →
    (∀ b ∈ B, 1 ≤ b) →
    (VKIncompleteCount t k h B : ℝ) ≤ (k : ℝ) ^ t * (B.card : ℝ) ^ t

theorem vk_incomplete_count_top : VKIncompleteCountTopStatement
```

### `M02D6C2A1CBC4` — `CountingTools.lean` (sink)

```lean
import …SmoothSystemAux.CountingToolsAux.ZRD
import …SmoothSystemAux.CountingToolsAux.NonSingular
import …SmoothSystemAux.CountingToolsAux.TopCount

def VKCountingToolsStatement : Prop :=
  VKZRDStatement ∧ VKNonSingularStatement ∧ VKIncompleteCountTopStatement

theorem vk_counting_tools : VKCountingToolsStatement :=
  ⟨vk_zrd, vk_non_singular, vk_incomplete_count_top⟩
```

## 3. Proof routes

### `M02D6C2A1CBC1` (Proposition ZRD) — already proved

A complete Lean proof was verified against Mathlib `v4.16.0` (`check --kind LEAN`
PASSED in scratch by the splitting session) and is stored at
**`docs/shared/notes/M02D6C2A1CBC/ZRD.lean`**.  Copy it verbatim into
`CountingToolsAux/ZRD.lean` (it already contains `VKZRDStatement` and `vk_zrd`).

Outline (Ford p. 12, second proof): put `φ x = (f_j x)_j : Fin n → ℤ` and
`N v = |{x ∈ B : φ x = v}|`, `V = B.image φ`.  Mapping `(x, y)` to `φ x` gives
`I(f; w; B) = ∑_{v ∈ V} N v * N (v - w)` and `I(f; 0; B) = ∑_{v ∈ V} N v * N v`.
Termwise AM–GM `2 N v * N (v - w) ≤ N v * N v + N (v - w) * N (v - w)` and the
reindexing `∑_{v ∈ V} N (v-w)^2 = ∑_{u ∈ V.image (·-w)} N u^2 ≤ ∑_{u ∈ V} N u^2`
(using `N u = 0` for `u ∉ V`) finish the proof.

### `M02D6C2A1CBC2` (Wooley's Lemma 2.4)

Reference: T. D. Wooley, *A note on simultaneous congruences*,
J. Number Theory 58 (1996), no. 2, 288–297 (reference [33] of Ford).  A copy is at
**`docs/shared/papers/Wooley1996-SimultaneousCongruences.pdf`**.  Wooley gives an
*essentially elementary* proof (no algebraic geometry) of exactly the required bound.

Its structure (all steps are elementary):

* **Lemma 1 (non-vanishing).**  If `F ∈ ℤ[y_1,…,y_t]` is non-trivial and `n ≠ 0`, then
  `F(n a) ≠ 0` for some `a ∈ ℤ^t`.  Induction on `t` + "a non-zero univariate
  polynomial has finitely many roots".
* **Lemma 2 (effective elimination).**  Let `f_1,…,f_d ∈ ℤ[x_1,…,x_d]` of degrees
  `≤ k_i`, `p` prime, `s ≥ 1`, and suppose `p ∤ J(f; c)` for some `c ∈ ℤ^d`.  Then for
  each `j` there are non-trivial `Ψ_j ∈ ℤ[y_1,…,y_{d+1}]` and `g_1,…,g_d ∈ ℤ[x]` with
  (i) `g_i ≡ f_i (mod p^s)`;  (ii) `Ψ_j(g_1,…,g_d, x_j) ≡ 0`;
  (iii) `deg_{y_{d+1}} Ψ_j ≤ k_1 ⋯ k_d`;  (iv) `Ψ_j ∉ ℤ[y_1,…,y_d]`.
  Construction: introduce generic polynomials `F_i` with `δ = ∑_i #I(k_i)`
  independent transcendental coefficients (`I(k)` = monomials of total degree `≤ k`),
  and `B = k_1 ⋯ k_d`.  In `T[x_1,…,x_d]`, `T = ℚ(t_1,…,t_δ)`, the polynomials
  `F_1^{a_1} ⋯ F_d^{a_d} x_j^b` with `k_1 a_1 + ⋯ + k_d a_d + b ≤ D`, `0 ≤ b ≤ B`,
  are more numerous than `dim_T {deg ≤ D} = C(d+D, d)` once `B ≥ ∏ k_i` and `D` is
  large (`(B+1)/(∏ k_i) · C(d+D,d) · (1 + O(D^{-1}))`), so they are linearly
  dependent; the relation is a `Φ_j ∈ ℤ[y_1,…,y_{d+1}, t]` with
  `Φ_j(F, x_j, t) ≡ 0` and `deg_{y_{d+1}} ≤ B`.  Deform the coefficients
  `t ↦ a + p^s b` with Lemma 1 to make the relation non-trivial, obtaining `g`, `Ψ`.
  Part (iv) is proved by a minimal-degree argument using `p ∤ J(g; c)`.
* **Lemma 3 (Hensel).**  If `a ∈ ℚ_p^d`, `f_j(a) ≡ 0 (mod p^s)` and `p^δ ‖ J(f; a)`
  with `2δ < s`, then there is a unique `b ∈ ℚ_p^d` with `f_j(b) = 0` and
  `b ≡ a (mod p^{s-δ})`.
* **Proof of Theorem 1.**  If `N(f; p^s) > 0`, pick `c` with `p ∤ J(f; c)`.  The `N(f; p^s)`
  solutions lift uniquely (Lemma 3) to `y^{(1)},…,y^{(N)} ∈ ℚ_p^d`;
  let `u = max_{i,l<m} v_p(y_i^{(l)} - y_i^{(m)})`; substitute
  `y_1 = ∑_{i=1}^d p^{2(i-1)u} z_i`, `y_j = z_j` (`j ≥ 2`), `h_j(z) = f_j(y)`.  Then
  `N(f;p^s) = N(h; p^{2du})` and the `N` solutions have *distinct first coordinates*
  mod `p^{2du}`.  Apply Lemma 2 to `h` (with modulus `p^{2du}`): `z_1` is counted by
  `N_1(g - p^{2du} a; p^{2du})` for suitable `a` with `Ψ_1(p^{2du} a, ·)` non-trivial
  in `x_1` of degree `≤ k_1⋯k_d`; every solution lifts (Lemma 3) to a `w_1 ∈ ℚ_p`
  with `Ψ_1(p^{2du} a, w_1) = 0`.  A non-zero univariate polynomial over `ℚ_p` has at
  most `deg` roots, so `N ≤ k_1⋯k_d`.

Alternative (Wooley's §3 sketch): derive Theorem 1 from Bézout's theorem
(Hartshorne I.7.7).  This is much heavier (intersection multiplicities, degrees of
projective varieties) and is not recommended.

Formalization hints: Mathlib has `Padic`/`PadicInt` (`ℚ_[p]`, `ℤ_[p]`), and it may be
convenient to reduce `s` to `1` by the Hensel bijection between non-singular solutions
mod `p` and mod `p^s` (then `ℚ_p^d` can be replaced by `ZMod (p^s)`-lifting arguments
if desired; note however that Wooley's proof handles all `s` at once).  The owner may
split this card further (e.g. Lemma 1 / Lemma 2 / Lemma 3 / assembly).

### `M02D6C2A1CBC3` (the bound `J_{t,k,h}(B) ≤ k^t |B|^t`)

Ford p. 34.  Note `t = k - h + 1` is the number of equations `h ≤ j ≤ k`, and
`VKIncompleteCount t k h B` counts pairs of `t`-tuples; for fixed
`y ∈ B^t` one must bound the number of `x ∈ B^t` with
`∑_i x_i^j = ∑_i y_i^j` for all `h ≤ j ≤ k`.

Two routes:

**(A) Reduction to a 0-dimensional complete-intersection (Bézout) bound.**
The affine system `∑_{i=1}^t x_i^j = u_j` (`h ≤ j ≤ k`) in `t` variables has
degrees `h, h+1, …, k`.  Its top homogeneous parts are
`∑_i X_i^j = 0` (`h ≤ j ≤ k`, `t` consecutive power sums in `t` variables); these
have no common non-zero zero as soon as the characteristic does not divide any
`1 ≤ j ≤ k`:

> **Lemma (no zeros at infinity).**  Let `K` be a field, `t ≥ 1`, `h ≥ 1`,
> `k = h + t - 1`, and assume `j ≠ 0` in `K` for `1 ≤ j ≤ k` (e.g. `CharZero K`,
> or `K = ZMod p` with `p > k`).  If `X : Fin t → K` satisfies
> `∑_i (X i)^j = 0` for all `h ≤ j ≤ k`, then `X i = 0` for all `i`.
>
> Proof (induction on `t`):  if some `X i = 0`, delete it and use the induction
> hypothesis on the remaining `t-1` variables (the first `t-1` of the `t` vanishing
> conditions are `t-1` consecutive ones).  Otherwise `e_t = ∏_i X_i ≠ 0` is the
> product of the (non-zero) roots, so every `X_i` is a root of
> `T^t - e_1 T^{t-1} + … + (-1)^t e_t`, giving the Newton recurrence
> `p_n = e_1 p_{n-1} - … + (-1)^{t-1} e_t p_{n-t}` for all `n ≥ t` (where
> `p_n = ∑_i X_i^n`).  From `p_h = … = p_{h+t-1} = 0` the recurrence gives
> `p_n = 0` for all `n ≥ h` (forward) and, solving backwards from `n = h+t-1` down to
> `n = t+1`, also `p_{h-1} = … = p_1 = 0`.  Newton's identities for `1 ≤ n ≤ t`,
> with `n` invertible, then give `e_1 = … = e_t = 0`, contradicting `e_t ≠ 0`.
> (Mathlib has `MvPolynomial.esymm`, `MvPolynomial.psum` and
> `MvPolynomial.psum_eq_mul_esymm_sub_sum` in
> `Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities`.)

Consequently, over `K = ℂ` (or over `F̄_p` with `char p > k`), the projective closure
of the system meets `{Z = 0}` in no point, so the intersection is finite and Bézout
gives at most `h(h+1)⋯k ≤ k^t` solutions; hence
`J_{t,k,h}(B) ≤ k^t |B|^t`.  This route needs a formalized affine Bézout bound for
`t` equations of degrees `d_1,…,d_t` with no common zero at infinity
(`# solutions ≤ ∏ d_i`), e.g. via the Koszul/Hilbert-series argument or via a
projective intersection theorem.

**(B) Ford's mod-`p` route using `M02D6C2A1CBC2`.**
Fix `y ∈ B^t`, put `u_j = ∑_i y_i^j`, choose a prime `p > t · max B` and count
`x ∈ B^t` with `∑_i x_i^j ≡ u_j (mod p)`; the congruence is implied by the exact
equations, and `x ↦ x mod p` is injective on `B`.  If `p ≤ k` then
`|B|^t ≤ (max B)^t ≤ (p/t)^t ≤ k^t`, so the statement is trivial; assume `p > k`.
Then `char = p > k` and the Lemma above applies in `F̄_p`; a Bézout bound over `F̄_p`
gives at most `∏_{j=h}^k j ≤ k^t` solutions modulo `p` — this counts *all* solutions,
not only the non-singular ones.  If only Lemma 2.4 is available (non-singular
solutions `≤ k^t`), the singular tuples (`x_i = x_{i'}`) have to be handled
separately: group `x` by its multiplicity pattern `(m_1,…,m_r)` (`r < t`,
`∑ m_l = t`, distinct `v_l`), the equations becoming
`∑_l m_l v_l^j = u_j`; a clean way to finish this induction was not found by the
splitting session, so route (A) (or a full proof of the complete-intersection bound)
is recommended.

## 4. Notes on `M02D6C2A1CBC`'s own target

The locked target `src/Targets/M02D6C2A1CBC.lean` needs
`VKCountingToolsStatement` and `vk_counting_tools` in
`SmoothSystemAux/CountingTools.lean`, which is exactly what `M02D6C2A1CBC4` writes.
No change to `src/Targets/` or `src/…/Specs/` is needed.

## 5. Postscript: this card cannot be split (`maxSplitDepth = 10`)

The splitting session then tried to submit the above split and received

```
400 不合法的请求: split depth (11) exceeds project maxSplitDepth (10)
```

i.e. `M02D6C2A1CBC` already sits at `splitDepth = 10` (the project maximum), so it is a
leaf of the card tree and cannot be split into children.  Instead of splitting, the
splitting session created three **standalone root-level `PROOF` cards** (splittable,
`splitDepth = 0`) which own the three auxiliary files of §1, and gave up
`M02D6C2A1CBC`:

| code | file | statement theorem |
| --- | --- | --- |
| `M02D6C2A1CBC_ZRD` | `Aux/CountingToolsAux/ZRD.lean` | `vk_zrd : VKZRDStatement` |
| `M02D6C2A1CBC_WOOLEY` | `Aux/CountingToolsAux/NonSingular.lean` | `vk_non_singular : VKNonSingularStatement` |
| `M02D6C2A1CBC_TOPBOUND` | `Aux/CountingToolsAux/TopCount.lean` | `vk_incomplete_count_top : VKIncompleteCountTopStatement` |

None of these files overlaps the `ownedPaths` of `M02D6C2A1CBC`
(`Aux/CountingTools.lean` and `notes/M02D6C2A1CBC.tex`), so once the three helper cards
are integrated, the next owner of `M02D6C2A1CBC` can complete its locked target with the
sink file of §2 by simply importing the three modules:

```lean
import …SmoothSystemAux.CountingToolsAux.ZRD
import …SmoothSystemAux.CountingToolsAux.NonSingular
import …SmoothSystemAux.CountingToolsAux.TopCount

noncomputable section
open scoped BigOperators Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

def VKCountingToolsStatement : Prop :=
  VKZRDStatement ∧ VKNonSingularStatement ∧ VKIncompleteCountTopStatement

theorem vk_counting_tools : VKCountingToolsStatement :=
  ⟨vk_zrd, vk_non_singular, vk_incomplete_count_top⟩

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
```

(the `ZRD`, `NonSingular` and `TopCount` modules live in the same flat namespace, so the
names are used directly).  Nothing in the statement pins is weakened: all three
statements still have to be proved, and `VKLemma41Statement` downstream needs them.

## 6. Verified building block: "no common zero at infinity" for the Vinogradov system

`docs/shared/notes/M02D6C2A1CBC/NoInfinity.lean` contains a complete Lean proof
(`check --kind LEAN` PASSED against Mathlib v4.16.0, no `sorry`) of the following
lemma, which is the characteristic-free "no zeros at infinity" ingredient for the
`top-count` card `M02D6C2A1CBC_TOPBOUND` (it works both over `ℂ` and over `F̄_p` with
`p > h + t - 1`):

```lean
theorem powerSums_zero_of_consecutive (K : Type*) [Field K] (t : ℕ) :
    ∀ (h : ℕ), 1 ≤ h →
      (∀ j : ℕ, 1 ≤ j → j ≤ h + t - 1 → (j : K) ≠ 0) →
      ∀ (x : Fin t → K),
        (∀ j : ℕ, h ≤ j → j ≤ h + t - 1 → ∑ i : Fin t, (x i) ^ j = 0) →
        ∀ i, x i = 0
```

(statement as in the file, inside namespace `VKPowerSumInfinity`; copy the file and
rename the namespace as needed).  Proof: Vieta (`∏ (T - x i) = ∑ (-1)^l e_l T^{t-l}`,
Mathlib `Multiset.prod_X_sub_X_eq_sum_esymm`) gives Newton's recurrence
`p_m = ∑_{l<t} (-1)^l e_{l+1} p_{m-1-l}` for `m ≥ t`; `t` consecutive zero power sums
propagate forward and backward to `p_1 = … = p_t = 0` (when all `x i ≠ 0`, so that
`e_t = ∏ x i ≠ 0`), and Mathlib's Newton identity
(`MvPolynomial.psum_eq_mul_esymm_sub_sum`) then forces `e_1 = … = e_t = 0`, contradicting
`e_t ≠ 0`; the case of a zero coordinate is handled by induction on `t`.

Together with a 0-dimensional affine Bézout bound over an algebraically closed field,
this proves `M02D6C2A1CBC_TOPBOUND`: for `u ∈ K^t`, the system
`∑_{i=1}^t x_i^j = u_j` (`h ≤ j ≤ k = h + t - 1`) has at most
`h(h+1)···k ≤ k^t` solutions in `K^t`.

## 7. Formalization blueprint for the two hard cards

### `M02D6C2A1CBC_WOOLEY` — details

The following pieces are needed (all inside `CountingToolsAux/NonSingular.lean`,
no `import Targets`, same flat namespace):

1. **Wooley's Lemma 1 — already formalized and verified.**
   `docs/shared/notes/M02D6C2A1CBC/WooleyLemma1.lean` (`check --kind LEAN` PASSED,
   no `sorry`) proves
   ```lean
   theorem wooley_lemma1 {t : ℕ} (F : MvPolynomial (Fin t) ℤ) (F ≠ 0) {n : ℤ} (n ≠ 0) :
       ∃ a : Fin t → ℤ, MvPolynomial.eval (fun i => n * a i) F ≠ 0
   ```
   (proof: a polynomial over `ℤ` vanishing on the grid `(nℤ)^t` is zero; induction on
   `t` via `MvPolynomial.finSuccEquiv` and `Polynomial.eq_zero_of_infinite_isRoot`).
2. **Wooley's Lemma 3 (Hensel) — only the unit-Jacobian case is used.**
   In the proof of Theorem 1 all lifts are applied at points with `p ∤ J`, so it
   suffices to prove: if `p` is prime, `m ≥ 1`, `a : Fin d → ℤ` satisfies
   `f_j(a) ≡ 0 (mod p^m)` and `p ∤ VKJac d f a`, then there is a unique
   `b : Fin d → ℤ_[p]` (Mathlib `PadicInt`) with `eval b (f j) = 0` for all `j` and
   `b i ≡ a i (mod p^m)`.  A convenient formalization is induction on `m` using the
   Taylor congruence
   `f_j (a + p^t h) ≡ f_j(a) + p^t · Σ_i h_i · ∂_i f_j(a) (mod p^{2t})`
   (for `t ≥ 1`); the linear system over `ℤ/p` is uniquely solvable because `J` is
   invertible mod `p`.  (`MvPolynomial.pderiv` exists in Mathlib; a Taylor expansion
   for `MvPolynomial` is not in Mathlib and has to be proved from scratch.)
3. **Wooley's Lemma 2 (elimination).**  Needed form (modulus `p^m`):
   if `p ∤ VKJac d f c` for some `c : Fin d → ℤ`, then there are
   `g : Fin d → MvPolynomial (Fin d) ℤ` with `g i ≡ f i (mod p^m)` coefficient-wise and,
   for each `j`, a non-trivial `Ψ : MvPolynomial (Fin (d+1)) ℤ` with
   `totalDegree` in the last variable `≤ ∏ kk`,
   `Ψ` non-trivial in the last variable, and `Ψ(g_1,…,g_d, X j) = 0` in
   `MvPolynomial (Fin d) ℤ` (substitute the `g i` for the first `d` variables and
   `X j` for the last).
   Proof as in Wooley §2: generic polynomials `F_j = Σ_{α ≤ k_j} t_{j,α} X^α` over
   `T = ℚ(t_1,…,t_δ)`; the polynomials `F^a X_j^b` of weighted degree
   `Σ k_i a_i + b ≤ D` with `b ≤ B := ∏ kk` outnumber
   `dim_T {totalDegree ≤ D} = C(D+d, d)` for `D` large with an explicit estimate
   (`#S_B ≥ (B+1)/(∏ kk) · C(D+d,d) · (1+O(D^{-1}))`); linear dependence gives `Φ`;
   deform the coefficients via Lemma 1 (with `n = p^m`); property (iv)
   (`Ψ ∉ ℤ[y_1,…,y_d]`) is proved by a minimal-degree argument using `p ∤ J(g;c)`.
   Mathlib tools: `MvPolynomial.basisMonomials`, `Module.finrank`,
   `LinearIndependent`/`LinearDependent`, `Polynomial.funext`, `MvPolynomial.funext`.
4. **Assembly (proof of Theorem 1).**  Given `N(f; p^s) > 0`, lift all solutions
   (item 2) to `y^{(l)} ∈ ℤ_[p]^d`; for `N ≥ 2` let
   `u = max_{i,l<m} v_p(y_i^{(l)} - y_i^{(m)})` (for `N ≤ 1` the bound is immediate
   since `∏ kk ≥ 1` once all `kk j ≥ 1`, and `N = 0` when some `kk j = 0`);
   substitute `y_1 = z_1 + Σ_{i=2}^d p^{2(i-1)u} z_i`, `y_j = z_j` (`j ≥ 2`),
   `h_j(z) = f_j(y)`.  This substitution is unimodular (determinant `1`), hence
   induces a bijection on `(ℤ/p^m)^d` preserving `0` and `p ∤ VKJac`; the
   `N` solutions `z` mod `p^{2du}` are distinct and have distinct first coordinates
   mod `p^{2du}`.  Apply item 3 to `h` with modulus `p^{2du}`: each solution lifts
   (item 2) to a root `w_1 ∈ ℤ_[p]` of a non-trivial univariate polynomial of degree
   `≤ ∏ kk`, so `N ≤ ∏ kk`.

### `M02D6C2A1CBC_TOPBOUND` — details

Use `docs/shared/notes/M02D6C2A1CBC/NoInfinity.lean`
(`VKPowerSumInfinity.powerSums_zero_of_consecutive`, verified) for the "no common
zero at infinity" step.  The missing ingredient is then a **0-dimensional affine
Bézout bound over an algebraically closed field**; the precise statement needed is

```lean
-- K algebraically closed; f_1,…,f_d with totalDegree ≤ k j; writing
-- `top j = MvPolynomial.homogeneousComponent (k j) (f j)` for the degree-`k j`
-- homogeneous part, assume the `top j` have no common non-zero zero.
theorem affine_bezout_bound {K : Type*} [Field K] [IsAlgClosed K] {d : ℕ}
    (f : Fin d → MvPolynomial (Fin d) K) (k : Fin d → ℕ)
    (hdeg : ∀ j, (f j).totalDegree ≤ k j)
    (hinf : ∀ x : Fin d → K, (∃ i, x i ≠ 0) →
      ∃ j, MvPolynomial.eval x (MvPolynomial.homogeneousComponent (k j) (f j)) ≠ 0) :
    Set.Finite {x : Fin d → K | ∀ j, MvPolynomial.eval x (f j) = 0}
    ∧ Nat.card {x : Fin d → K // ∀ j, MvPolynomial.eval x (f j) = 0} ≤ ∏ j, k j
```

(For `K = ℂ` this is classical Bézout; for `K = AlgebraicClosure (ZMod p)` with
`p > k := max degrees` one needs the same statement; `hinf` is exactly what
`NoInfinity` provides for the power-sum system, in characteristic `> k`.)
Known proof routes: (i) projective/homogenized Bézout via intersection multiplicity
(Hartshorne I.7.7, as sketched in Wooley §3); (ii) commutative algebra: for a
zero-dimensional ideal generated by `d` polynomials of degrees `k_j` in `d` variables
the quotient has `K`-dimension `≤ ∏ k_j` (Koszul complex / regular sequence —
Mathlib has `Mathlib/RingTheory/Regular/RegularSequence.lean` but no Hilbert series
machinery); (iii) elimination/resultant bounds.  Once `affine_bezout_bound` is
available, `VKIncompleteCountTopStatement` follows: fix `y ∈ B^t`, put
`u_j = ∑_i y_i^j`, view the exact integer system `∑_i x_i^j = u_j (h ≤ j ≤ k)` as a
complex (or algebraic-closure) system in `t = k - h + 1` variables; the injective
map `x ↦ (x_i : ℂ)` from `B^t` into `ℂ^t` gives `# {x ∈ B^t : system} ≤ ∏_{j=h}^k j ≤ k^t`,
and summing over the `|B|^t` choices of `y` gives the bound.
