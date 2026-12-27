# M02D6C2A1CB — split plan: Ford Theorem 4 (incomplete systems over `C(P,P^η)`)

Written by session `652c2df1-2287-4e74-b80f-29aba33935d2` when splitting card
`M02D6C2A1CB`.  All statements follow Kevin Ford, *Vinogradov's integral and bounds for
the Riemann zeta function*, Proc. London Math. Soc. (3) 85 (2002), 565–633,
arXiv:1910.08209 (PDF at `docs/shared/papers/Ford2002-VinogradovIntegral.pdf`),
Theorem 4 (p. 7) and §4 (pp. 30–41), plus the §2 lemmas used there
(Lemma 2.2 pp. 9–11, Lemma 2.3 p. 11, Lemma 2.4 p. 11, Proposition ZRD p. 12).
The `t` parameter satisfies Ford's §4 definition `t = k - h + 1`
(written `t + h = k + 1`); see the addendum in
`docs/shared/notes/M02D6C2A1C-ford5-split-plan.md`.

## 0. Parent statement (locked, corrected by `FIX_M02D6C2A1CB_TREL`)

`M02D6C2A1CB` owns
`src/ErdosDiscrepancy/Impl/LogAveragedElliott/ShortSumsAux/HighFreqAux/VKZeroFreeAux/ExpSumLargeLambdaAux/SmoothSystemBound.lean`
and its locked target `src/Targets/M02D6C2A1CB.lean`:
`theorem verify_m02d6c2a1cb : VKSmoothSystemStatement := vk_smooth_system_bound`.

```lean
def VKSmoothSet (P R : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊P⌋₊).filter (fun n =>
    ∀ p ∈ Finset.Icc 1 ⌊P⌋₊, p.Prime → p ∣ n → Real.sqrt R < (p : ℝ) ∧ (p : ℝ) ≤ R)

def VKIncompleteCount (s k h : ℕ) (B : Finset ℕ) : ℕ :=
  Fintype.card { xy : (Fin s → B) × (Fin s → B) //
    ∀ j ∈ Finset.Icc h k, ∑ i : Fin s, ((xy.1 i : ℕ) ^ j) = ∑ i : Fin s, ((xy.2 i : ℕ) ^ j) }

def VKSmoothSystemStatement : Prop :=
  ∀ (k h t s : ℕ), 60 ≤ k → 9 * k ≤ 10 * h → h + 2 ≤ k → t + h = k + 1 → 1 ≤ t →
    2 * t ≤ s → s ≤ (h / 2) * t →
    ∀ (D η P : ℝ), 10 ≤ D → Real.exp (D * (k : ℝ) ^ 2) ≤ P →
      2 / (k : ℝ) ^ 3 < η → η ≤ 1 / (2 * (k : ℝ)) →
      18 / (k : ℝ) ≤ 4 * Real.log (k : ℝ) / (D * (k : ℝ) ^ 2 * η) →
      4 * Real.log (k : ℝ) / (D * (k : ℝ) ^ 2 * η) ≤ 0.4 →
      (VKIncompleteCount s k h (VKSmoothSet P (P ^ η)) : ℝ) ≤
        Real.exp ((s : ℝ) ^ 2 / (t : ℝ) +
            10.5 * (t : ℝ) * (Real.log (k : ℝ)) ^ 2 / (D * (k : ℝ) * η ^ 2) -
            (s : ℝ) * ((1 / η + (h : ℝ)) * (1 - 1 / (h : ℝ)) ^ ((s : ℝ) / (t : ℝ)) - (h : ℝ)) *
              Real.log (1 / (10 * η))) *
          P ^ (2 * (s : ℝ) - ((t : ℝ) / 2) * ((h : ℝ) + (k : ℝ)) +
            (t : ℝ) * ((t : ℝ) - 1) / 2 + η * (s : ℝ) ^ 2 / (2 * (t : ℝ)) +
            (h : ℝ) * (t : ℝ) * Real.exp (-(s : ℝ) / ((h : ℝ) * (t : ℝ))))
```

## 1. Children (single-sink DAG, sink = `M02D6C2A1CBH`)

All new files live in
`src/ErdosDiscrepancy/Impl/LogAveragedElliott/ShortSumsAux/HighFreqAux/VKZeroFreeAux/ExpSumLargeLambdaAux/SmoothSystemAux/`
and use the flat namespace
`ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux`.

| code | file | statement | depends on |
| --- | --- | --- | --- |
| `M02D6C2A1CBA` | `Defs.lean` (+ rewrite `SmoothSystemBound.lean`) | moved definitions + `VKAlpha`, `VKDelta`, `VKE`, `VKC`; `VKSmoothBasicStatement` | — |
| `M02D6C2A1CBB` | `SmoothCount.lean` | `VKSmoothCardBoundsStatement` = Ford Lemma 2.3 + (4.11) | CBA |
| `M02D6C2A1CBC` | `CountingTools.lean` | `VKCountingToolsStatement` = Proposition ZRD + Lemma 2.4 + `J_{t,k,h} ≤ k^t|B|^t` | CBA |
| `M02D6C2A1CBD` | `Lemma41.lean` | `VKLemma41Statement` = Ford Lemma 4.1 verbatim | CBA, CBC |
| `M02D6C2A1CBE` | `Lemma42.lean` | `VKLemma42Statement` = Ford Lemma 4.2 verbatim | CBA, CBB, CBD |
| `M02D6C2A1CBF` | `Lemma43.lean` | `VKLemma43Statement` = Ford Lemma 4.3 | CBA |
| `M02D6C2A1CBG` | `HolderInterp.lean` | `VKIncompleteCountInterpStatement` = Hölder interpolation (4.19) | CBA |
| `M02D6C2A1CBH` | `FinalAssembly.lean` | `vk_smooth_system_bound : VKSmoothSystemStatement` | CBA, CBB, CBE, CBF, CBG |

`M02D6C2A1CB` is rewired onto the sink `M02D6C2A1CBH`.

### Important structural note (definition move, no import cycle)

The definitions `VKSmoothSet`, `VKIncompleteCount`, `VKSmoothSystemStatement` currently
live in `SmoothSystemBound.lean` (owned by the parent `M02D6C2A1CB`).  Since the sink
child must prove `vk_smooth_system_bound` in a new module, all children have to import
the definitions from a module that is **not** the parent file (otherwise the parent's
`SmoothSystemBound.lean`, which will import the sink module, would be in an import
cycle).  Therefore child `M02D6C2A1CBA` (a descendant of the parent, so path overlap is
allowed) owns **both** `SmoothSystemAux/Defs.lean` and `SmoothSystemBound.lean`:

* `Defs.lean` receives, **byte-identically**, the three definitions above (plus
  `VKAlpha`, `VKDelta`, `VKE`, `VKC` and the basic lemmas).
* `SmoothSystemBound.lean` is rewritten to exactly
  `import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.Defs`.

When the parent `M02D6C2A1CB` is re-claimed after the children are done, its file
`SmoothSystemBound.lean` only needs

```lean
import ...SmoothSystemAux.Defs
import ...SmoothSystemAux.FinalAssembly
```

and nothing else: `vk_smooth_system_bound` is proved in `FinalAssembly.lean` (sink
child `M02D6C2A1CBH`), so the locked target `src/Targets/M02D6C2A1CB.lean` resolves
immediately.

## 2. Exact statement pins

The authoritative pins are the `stubFiles` of the split plus the Lean text below.

### `M02D6C2A1CBA` — `Defs.lean`

```lean
def VKAlpha (h : ℕ) : ℝ := 1 - 1 / (h : ℝ)

def VKDelta (h t j : ℕ) : ℝ :=
  (t : ℝ) * ((t : ℝ) - 1) / 2 + (h : ℝ) * (t : ℝ) * VKAlpha h ^ (j : ℝ)

def VKE (k h L j : ℕ) (η P : ℝ) : ℝ :=
  VKAlpha h ^ ((L : ℝ) - (j : ℝ)) *
    ((4 * Real.log (k : ℝ) / η) * ((j : ℝ) - 1) -
      ((j : ℝ) - ((j : ℝ) - 1) / (h : ℝ) - (h : ℝ) + (h : ℝ) * VKAlpha h ^ (j : ℝ)) *
        Real.log P)

def VKC (k h L t : ℕ) (η P : ℝ) : ℝ :=
  if hL : L ≤ 1 then (k : ℝ) ^ (t : ℝ)
  else
    (Finset.Icc 2 L).sup' (by have h2 : 2 ≤ L := by omega; exact ⟨2, by simp [h2]⟩)
      (fun j => Real.exp ((t : ℝ) * VKE k h L j η P))

structure VKSmoothBasicStatement : Prop where
  mem_VKSmoothSet : ∀ (P R : ℝ) (n : ℕ),
    n ∈ VKSmoothSet P R ↔
      1 ≤ n ∧ n ≤ ⌊P⌋₊ ∧ ∀ p : ℕ, p.Prime → p ∣ n → Real.sqrt R < (p : ℝ) ∧ (p : ℝ) ≤ R
  VKSmoothSet_mono : ∀ {P P' R : ℝ}, P ≤ P' → VKSmoothSet P R ⊆ VKSmoothSet P' R
  VKSmoothSet_card_le : ∀ (P R : ℝ), (VKSmoothSet P R).card ≤ ⌊P⌋₊
  VKIncompleteCount_mono : ∀ (s k h : ℕ) {B B' : Finset ℕ}, B ⊆ B' →
    VKIncompleteCount s k h B ≤ VKIncompleteCount s k h B'
  VKIncompleteCount_diag_lower : ∀ (s k h : ℕ) (B : Finset ℕ),
    B.card ^ s ≤ VKIncompleteCount s k h B
  VKAlpha_pos : ∀ {h : ℕ}, 2 ≤ h → 0 < VKAlpha h
  VKAlpha_lt_one : ∀ {h : ℕ}, 2 ≤ h → VKAlpha h < 1
```

### `M02D6C2A1CBB` — `SmoothCount.lean`

```lean
def VKSmoothCardUpperStatement : Prop :=
  ∀ (R u : ℝ), (2 * u) ^ 3 ≤ R → 90000 ≤ (2 * u) ^ 3 → 0 < u →
    ((VKSmoothSet (R ^ u) R).card : ℝ) ≤ R ^ u * (2 / u) ^ u

def VKSmoothCardHalfStatement : Prop :=
  ∀ (k : ℕ) (D η P Q : ℝ), 60 ≤ k → 10 ≤ D → Real.exp (D * (k : ℝ) ^ 2) ≤ P →
    (2 : ℝ) / (k : ℝ) ^ 3 < η → η ≤ 1 / (2 * (k : ℝ)) →
    18 / (k : ℝ) ≤ 4 * Real.log (k : ℝ) / (D * (k : ℝ) ^ 2 * η) →
    4 * Real.log (k : ℝ) / (D * (k : ℝ) ^ 2 * η) ≤ 0.4 →
    P ^ ((1 : ℝ) / 3) ≤ Q → Q ≤ P →
    Q ^ ((1 : ℝ) / 2) ≤ ((VKSmoothSet Q (P ^ η)).card : ℝ)

def VKSmoothCardBoundsStatement : Prop :=
  VKSmoothCardUpperStatement ∧ VKSmoothCardHalfStatement
```

Proof remarks.
* `VKSmoothCardUpperStatement` is Ford Lemma 2.3 (p. 11).  Ford's proof uses the
  Rankin trick with `β = 1 - log(u/0.713)/log R` and the reciprocal prime sum bound
  (2.3) `Σ_{√R<p≤R} 1/p ≤ log 2 + 2.5/log²R`.  The upstream module
  `Selberg.mertens_prime_reciprocal_interval`
  (`.deps/selberg-sieve/src/SelbergSieve/Impl/GreenTao/ChenCount/TripleAmbient/Mertens.lean`)
  gives `|Σ_{a<p≤b} 1/p - log(log b/log a)| ≤ C/log a` with the explicit constant
  `C = 2*(3*(3+log 4)+2) ≈ 30.32`, which is too large at `R = 60^10` for the paper's
  exact constants; either prove a sharper explicit reciprocal-prime-sum bound or an
  explicit Chebyshev-type bound `θ(x) ≤ x log 4` (already available as
  `Selberg.SieveDensity.chebyshevTheta_le`) combined with a matching lower bound
  `θ(x) ≥ c x`.
* `VKSmoothCardHalfStatement` is exactly (4.11) asserted in the proof of Theorem 4
  (p. 40): with `δ = 1/11`, `ω = log Q/log P ∈ [1/3,1]`, `w = ⌊1.1ω/η⌋`, Lemma 2.2
  gives `|C(Q,P^η)| ≥ Q^β` with `β = 1 - (log(1.2 log P) + w log(11w))/log Q`.
  The paper claims `β ≥ 0.9`; using only (1.10), `k ≥ 60` and `η ≤ 1/(2k)` one gets
  the (sufficient) `β ≥ 1/2` cleanly:
  `log(1.2 log P)/log Q ≤ 3 log(1.2 Dk²)/(Dk²) ≤ 0.001` and
  `w log(11w)/log Q ≤ 1.1 log(12.1/η)/(η Dk²) ≤ 1.1·(3.5 log k)/(10 log k) ≤ 0.39`.
  **An elementary alternative** avoiding Lemma 2.2 (and explicit Rosser–Schoenfeld):
  use an explicit Chebyshev lower bound `π(x) ≥ c x/log x` (`c ≈ 0.1` is enough) to get
  `M = |{p prime : √R < p ≤ R}| ≥ (c/2) R/log R`, then every multiset of
  `u = log Q/log R = ω/η` primes from `(√R,R]` has product `≤ R^u = Q`, and the number
  of such multisets is `≥ (M/u)^u ≥ R^{u/2} = Q^{1/2}` since
  `u ≤ k³/2`, `R ≥ k^{10}`, `u√R ≤ k^8/2 ≤ (c/2)k^{10}/(10 log k)`.
  Both routes are acceptable — only the statement is pinned.

### `M02D6C2A1CBC` — `CountingTools.lean`

```lean
def VKZRDStatement : Prop :=
  ∀ (n : ℕ) (α : Type) [Fintype α] [DecidableEq α]
    (f : Fin n → α → ℤ) (B : Finset α) (w : Fin n → ℤ),
    Fintype.card { xy : α × α //
        xy.1 ∈ B ∧ xy.2 ∈ B ∧ ∀ j : Fin n, f j xy.1 - f j xy.2 = w j } ≤
      Fintype.card { xy : α × α //
        xy.1 ∈ B ∧ xy.2 ∈ B ∧ ∀ j : Fin n, f j xy.1 - f j xy.2 = 0 }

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

def VKIncompleteCountTopStatement : Prop :=
  ∀ (t k h : ℕ) (B : Finset ℕ), 1 ≤ t → 1 ≤ h → h ≤ k → t + h = k + 1 →
    (∀ b ∈ B, 1 ≤ b) →
    (VKIncompleteCount t k h B : ℝ) ≤ (k : ℝ) ^ t * (B.card : ℝ) ^ t

def VKCountingToolsStatement : Prop :=
  VKZRDStatement ∧ VKNonSingularStatement ∧ VKIncompleteCountTopStatement
```

Proof remarks: ZRD is the finite Cauchy–Schwarz of p. 12 (`n(v)` = number of `x ∈ B`
with `f_j(x) = v_j`); Lemma 2.4 is Wooley's nonsingular congruence count (Hensel lifting
to mod `p` then induction on `d` or a Bezout-type argument); the last field is the
assertion `J_{t,k,h}(C(P,R)) ≤ k^t |C(P,R)|^t` used at the end of the proof of Lemma 4.1
(p. 34), proved by choosing a prime `p > t·max B` and applying Lemma 2.4 to the
nonsingular solutions (singular tuples having repeated coordinates are handled by
induction on the number of distinct coordinates).

### `M02D6C2A1CBD` — `Lemma41.lean`

```lean
def VKLemma41Statement : Prop :=
  ∀ (k h t s r : ℕ) (η P R : ℝ),
    8 ≤ h → h ≤ k → t + h = k + 1 → t + 1 ≤ s → h ≤ r → r ≤ k →
    (8 * (s : ℝ)) ^ 20 < P → R = P ^ η → (k : ℝ) ^ 2 < R →
    P ^ ((1 : ℝ) / 2) ≤ ((VKSmoothSet P R).card : ℝ) →
    (VKIncompleteCount s k h (VKSmoothSet P R) : ℝ) ≤
      max
        (((8 * (s : ℝ)) ^ 2 * ((2 : ℝ) ^ (2 * (t : ℝ) ^ 2)) ^ (2 / η) *
              P ^ (1 / (r : ℝ))) ^ ((s : ℝ) - (t : ℝ)) *
          (k : ℝ) ^ (t : ℝ) * ((VKSmoothSet P R).card : ℝ) ^ (s : ℝ))
        (4 * (k : ℝ) ^ (2 * (t : ℝ) * (1 / ((r : ℝ) * η) + 1)) *
          ((VKSmoothSet P R).card : ℝ) ^ (t : ℝ) *
          (P ^ (1 / (r : ℝ)) * R) ^ (((r : ℝ) - (h : ℝ)) * ((r : ℝ) - (h : ℝ) + 1) / 2) *
          (∑ q ∈ Finset.Ioc ⌊P ^ (1 / (r : ℝ))⌋₊ ⌊P ^ (1 / (r : ℝ)) * R⌋₊,
            (VKIncompleteCount (s - t) k h (VKSmoothSet (P / (q : ℝ)) R) : ℝ) ^
              (1 / (2 * (s : ℝ) - 2 * (t : ℝ)))) ^
            (2 * (s : ℝ) - 2 * (t : ℝ)))
```

This is Ford Lemma 4.1 (p. 30) verbatim (eq. (4.3) and the displayed bound).  The proof
(pp. 30–35) splits solutions of (4.1) into `S1`, `S2`, `S3`, `S4`; `S1` and `S2` are
eliminated by Hölder and (4.3) (using the diagonal lower bound (4.4)), `S3` uses the
Jacobian `J(x)` and the divisor relation `x D(Q) y` (p. 30), `s₀(w) | J(x)`, at most
`(e t²)^{2/η}` admissible `g`, and Hölder interpolation with `J_t ≤ k^t|C|^t`,
`S4` extracts a divisor `q ∈ C(P^{1/r}R,R)`, uses the functions `F_q`, Hölder in
`q`, `W(q)` and Proposition ZRD + Lemma 2.4 (with `ω(q) ≤ 2/(rη)+2`).

### `M02D6C2A1CBE` — `Lemma42.lean`

```lean
def VKLemma42Statement : Prop :=
  ∀ (k h t L : ℕ) (η P R : ℝ),
    60 ≤ k → h ≤ k → t + h = k + 1 → 6 * t ≤ k → 1 ≤ L → L ≤ h / 2 →
    0 < η → η ≤ 2 / (3 * (h : ℝ)) → R = P ^ η → (2 / η) ^ 3 ≤ R →
    (∀ Q : ℝ, P ^ ((1 : ℝ) / 3) ≤ Q → Q ≤ P →
      Q ^ ((1 : ℝ) / 2) ≤ ((VKSmoothSet Q R).card : ℝ)) →
    (VKIncompleteCount (L * t) k h (VKSmoothSet P R) : ℝ) ≤
      (10 * η) ^ ((t : ℝ) * (L : ℝ) *
          ((1 / η + (h : ℝ)) * VKAlpha h ^ ((L : ℝ) - 1) - (h : ℝ))) *
        VKC k h L t η P *
        (Real.exp 2 * R) ^ ((t : ℝ) / 2 * (L : ℝ) * ((L : ℝ) - 1)) *
        P ^ (2 * (L : ℝ) * (t : ℝ) - ((t : ℝ) / 2) * ((h : ℝ) + (k : ℝ)) +
          VKDelta h t L)
```

This is Ford Lemma 4.2 (p. 36) verbatim: (4.9), (4.10), (4.11) and the bound with
`Δ_L`, `C_L` (as defined in `Defs.lean`).  Proof pp. 36–38: `P_j = P^{α^{L-j}}`,
`M_j = P^{α^{L-j}} R^{-h(1-α^{L-j})}`, `ν = log M/log R`, induction (4.13) on `j`;
base case uses `J_t ≤ k^t|C|^t` and Lemma 2.3 (`M ≤ M(2ν)^{1/ν} ≤ M(6η)^{1/η₁}`,
(4.14)); induction step applies Lemma 4.1 with `r = h`, estimates the `q`-sum by the
integral `∫ x^E dx` (`E ∈ [-5/8,-1/2]`), and uses `(4.15)`, `f_j ≤ (j²-j)/(2h)` and
`e^{tE_2} > C_1`.

### `M02D6C2A1CBF` — `Lemma43.lean`

```lean
def VKLemma43Statement : Prop :=
  ∀ (k h L : ℕ) (η P A : ℝ),
    2 ≤ h → 2 ≤ k → 1 ≤ P → 0 < η → 0 < A → Real.log P ≥ A →
    4 * Real.log (k : ℝ) / (A * η * VKAlpha h) < 1 →
    ∀ j : ℕ, 2 ≤ j → j ≤ L →
      VKE k h L j η P ≤
        (4 * Real.log (k : ℝ) / η) *
          (1 + (h : ℝ) * (1 +
            (1 - 4 * Real.log (k : ℝ) / (A * η * VKAlpha h)) *
              Real.log (1 - 4 * Real.log (k : ℝ) / (A * η * VKAlpha h)) /
              (4 * Real.log (k : ℝ) / (A * η * VKAlpha h))))
```

Ford Lemma 4.3 (p. 38), stated for `2 ≤ j ≤ L` (the only range where `E_j` is used) and
with the harmless standing hypotheses `k ≥ 2`, `P ≥ 1`, `A > 0` made explicit.  Proof
pp. 38–40: `E_j ≤ max_{z≥2} F(z)` with `F(z) = A(h - 1/h - αx + αz(x-1) - hα^z)`;
`F` has a unique maximum at `y` with (4.17) `α^y = α(1-x)/(-h log α)`; if `y < 2`
then `max F = F(2) = 4 log k/η`; otherwise (4.18) `x ≥ 1/(2h-1)` and the expansion of
`-h log α` give the bound, using `(1-x) log(1-x) ≥ -x`.

### `M02D6C2A1CBG` — `HolderInterp.lean`

```lean
def VKIncompleteCountInterpStatement : Prop :=
  ∀ (k h : ℕ) (B : Finset ℕ) (a s b : ℕ), h ≤ k → 1 ≤ a → a < b → a ≤ s → s ≤ b →
    (VKIncompleteCount s k h B : ℝ) ≤
      (VKIncompleteCount a k h B : ℝ) ^ (((b - s : ℕ) : ℝ) / ((b - a : ℕ) : ℝ)) *
      (VKIncompleteCount b k h B : ℝ) ^ (((s - a : ℕ) : ℝ) / ((b - a : ℕ) : ℝ))
```

Hölder interpolation (4.19) in the form needed for `s = Lt + u`, `a = Lt`, `b = (L+1)t`.
Suggested proof: put `φ(x) = (x^h,…,x^k) ∈ ℤ^m` (`m = k-h+1`),
`μ = Σ_{x∈B} δ_{φ(x)}`; then `J_s = (μ^{*s} * μ̃^{*s})(0)`.  In the finite group
`(ℤ/N)^m` with `N > 2·b·(max B)^k + 1` (so that the support of `A_s` does not wrap
around), Fourier inversion gives `J_s = N^{-m} Σ_χ c_χ^s` with `c_χ = |μ̂(χ)|² ≥ 0`, and
finite Hölder gives the inequality.  Handle `B = ∅` separately.

### `M02D6C2A1CBH` — `FinalAssembly.lean` (sink)

```lean
theorem vk_smooth_system_bound : VKSmoothSystemStatement
```

Assembly (Ford pp. 40–41), with `A = Dk²`, `R = P^η`:
1. `6t ≤ k`, `h ≥ 54`, `η ≤ 2/(3h)`, `R ≥ e^{ηDk²} ≥ k^{10} ≥ (2/η)³` (from (1.10));
   `(4.11)` follows from `VKSmoothCardHalfStatement`.
2. `x = 4h log k/(Dk²η(h-1)) ∈ [18/k, 0.408]`, hence
   `1 + (1-x)log(1-x)/x ≤ 0.5866x`; Lemma 4.3 gives
   `max_{j≥2} E_j ≤ 10.5 log²k/(Dkη²)`, so
   `log C_L ≤ 10.5 t log²k/(Dkη²) - tL((1/η+h)α^{L-1}-h) log(1/(10η))`.
3. `L = s / t`, `u = s % t`: if `u = 0` use Lemma 4.2 with `L`; if `u > 0` then
   `L + 1 ≤ h/2`, apply Lemma 4.2 with `L` and `L+1` and Hölder (4.19) with
   exponents `1 - u/t` and `u/t`.
4. The exponent bookkeeping: `(1-u/t)Δ_L + (u/t)Δ_{L+1}
   = t(t-1)/2 + htα^L(1-u/(ht)) < t(t-1)/2 + ht e^{-s/(ht)}`;
   `(e²R)^{(t/2)(L²+L(u-t/2))} < (e²R)^{s²/(2t)} = e^{s²/t} P^{ηs²/(2t)}`;
   and `α^{L-1} > α^L ≥ α^{s/t}` gives the constant
   `s²/t + 10.5 t log²k/(Dkη²) - s((1/η+h)α^{s/t} - h) log(1/(10η))`.
