# M02D6C2A1C — split plan: Ford §5 (Theorem 2 for λ ≥ 87)

Written by session `88b055e9-28be-4fb9-9a6b-1d270221e3fa` when splitting card
`M02D6C2A1C`.  All statements below are weakenings with **unspecified absolute
constants** (where indicated) of theorems in Kevin Ford, *Vinogradov's integral and
bounds for the Riemann zeta function*, Proc. London Math. Soc. (3) 85 (2002), 565–633,
arXiv:1910.08209, PDF at `docs/shared/papers/Ford2002-VinogradovIntegral.pdf`.
No statement is stronger than the cited theorem.

## 0. Parent statement (pinned verbatim, NOT to be changed)

`M02D6C2A1C` owns `src/ErdosDiscrepancy/Impl/LogAveragedElliott/ShortSumsAux/HighFreqAux/VKZeroFreeAux/ExpSumLargeLambda.lean`
(namespace `ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux`):

```lean
def VKExpSumLargeLambdaStatement : Prop :=
  ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
    ∀ (N : ℕ), 2 ≤ N → ∀ t : ℝ, (N : ℝ) ≤ t →
      (87 : ℝ) ≤ Real.log t / Real.log N →
      ∀ (R : ℕ), N < R → R ≤ 2 * N → ∀ u : ℝ, 0 < u → u ≤ 1 →
        ‖∑ n ∈ Finset.Ioc N R, ((n : ℂ) + (u : ℂ)) ^ (-(t : ℂ) * Complex.I)‖ ≤
          C * (N : ℝ) ^ (1 - 1 / (D * (Real.log t / Real.log N) ^ 2))

theorem vk_exp_sum_large_lambda : VKExpSumLargeLambdaStatement
```

This is Ford's Theorem 2 (λ = log t / log N):
`S(N,t) ≤ 9.463 N^{1-1/(133.66 λ²)}`, restricted to `λ ≥ 87`, in
existential-constant form.

## 1. Children (single-sink DAG, sink = `M02D6C2A1CF`)

All child modules live in
`src/ErdosDiscrepancy/Impl/LogAveragedElliott/ShortSumsAux/HighFreqAux/VKZeroFreeAux/ExpSumLargeLambdaAux/`
and use the flat namespace
`ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux`.

| code | file | statement | depends on |
| --- | --- | --- | --- |
| `M02D6C2A1CA` | `VinogradovIntegralBound.lean` | `VKVinogradovIntegralStatement` (Ford Thm 3, k ≥ 129 part) | — |
| `M02D6C2A1CB` | `SmoothSystemBound.lean` | `VKSmoothSystemStatement` (Ford Thm 4, verbatim) | — |
| `M02D6C2A1CC` | `Lemma51Reduction.lean` | `VKReductionStatement` (Ford Lemma 5.1, pointwise form) | CA, CB |
| `M02D6C2A1CD` | `BigLambda.lean` | `VKExpSumLargeLambdaBigStatement` (Ford Lemma 5.2, λ ≥ 220) | CA, CB, CC |
| `M02D6C2A1CE` | `MidLambda.lean` | `VKExpSumLargeLambdaMidStatement` (Ford Lemma 5.3, 87 ≤ λ ≤ 220) | — |
| `M02D6C2A1CF` | `FinalAssembly.lean` | `VKExpSumLargeLambdaAuxStatement` (verbatim copy of parent) | CD, CE |

`M02D6C2A1C` is rewired onto the sink `CF`; its final file
`ExpSumLargeLambda.lean` only has to define `VKExpSumLargeLambdaStatement`
verbatim and prove

```lean
theorem vk_exp_sum_large_lambda : VKExpSumLargeLambdaStatement := by
  unfold VKExpSumLargeLambdaStatement VKExpSumLargeLambdaAuxStatement
  exact vk_exp_sum_large_lambda_aux
```

### `M02D6C2A1CA` — Ford Theorem 3 (complete Vinogradov integral)

```lean
def VKCompleteCount (s k P : ℕ) : ℕ :=
  Fintype.card { xy : (Fin s → Fin P) × (Fin s → Fin P) //
    ∀ j : Fin k, ∑ i : Fin s, ((xy.1 i).val + 1) ^ (j.val + 1) =
                   ∑ i : Fin s, ((xy.2 i).val + 1) ^ (j.val + 1) }

def VKVinogradovIntegralStatement : Prop :=
  ∃ ρ θ η : ℝ, 0 < ρ ∧ 0 < θ ∧ 0 < η ∧ η ≤ 0.001 ∧
    ∀ k : ℕ, 129 ≤ k →
      ∃ s : ℕ, (s : ℝ) ≤ ρ * (k : ℝ) ^ 2 ∧
        ∀ P : ℕ, 1 ≤ P →
          (VKCompleteCount s k P : ℝ) ≤
            (k : ℝ) ^ (θ * (k : ℝ) ^ 3) *
              (P : ℝ) ^ (2 * (s : ℝ) - (k : ℝ) * ((k : ℝ) + 1) / 2 +
                η * (k : ℝ) ^ 2)
```

Paper source: Ford Theorem 3 (p. 6, second part): for `k ≥ 129` there is an integer
`s ≤ ρ k²` with `J_{s,k}(P) ≤ k^{θ k³} P^{2s - k(k+1)/2 + 0.001 k²}` (`P ≥ 1`);
the piecewise constants (1.7) are `(ρ,θ) = (3.22313, 2.4183)` for `129 ≤ k ≤ 149`,
`(3.21734, 2.3849)` for `150 ≤ k ≤ 199`, `(3.21432, 2.3291)` for `k ≥ 200`; the
displayed existential statement with `η ≤ 0.001` is a direct weakening.

Proof route (§2–3): Lemma 2.1 (primes in short intervals), Lemma 3.2 (efficient
differencing step with `k` congruence conditions and primes `p ∈ [M, ηM]`),
Lemmas 3.5–3.6 (iteration of the deficit `Δ`), and the Hölder interpolation in the
proof of Theorem 3 (with the finite computation of Program 1 for `129 ≤ k ≤ 1001`).
This card is a prime candidate for further splitting along those lemmas.

Remark used downstream: any `s` satisfying the displayed inequality for all `P ≥ 1`
automatically satisfies `s ≥ k(k+1)/2 - η k²` (compare with the diagonal solutions
`VKCompleteCount s k P ≥ P^s` and let `P → ∞`); in particular `s ≥ k²/2` and `s ≥ 2`.

### `M02D6C2A1CB` — Ford Theorem 4 (incomplete systems over `C(P,R)`)

```lean
def VKSmoothSet (P R : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊P⌋₊).filter (fun n =>
    ∀ p ∈ Finset.Icc 1 ⌊P⌋₊, p.Prime → p ∣ n → Real.sqrt R < (p : ℝ) ∧ (p : ℝ) ≤ R)

def VKIncompleteCount (s k h : ℕ) (B : Finset ℕ) : ℕ :=
  Fintype.card { xy : (Fin s → B) × (Fin s → B) //
    ∀ j ∈ Finset.Icc h k, ∑ i : Fin s, ((xy.1 i : ℕ) ^ j) = ∑ i : Fin s, ((xy.2 i : ℕ) ^ j) }

def VKSmoothSystemStatement : Prop :=
  ∀ (k h t s : ℕ), 60 ≤ k → 9 * k ≤ 10 * h → h + 2 ≤ k → 1 ≤ t →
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

Paper source: Ford Theorem 4 (p. 7) verbatim: `k ≥ 60`, `0.9k ≤ h ≤ k-2`,
`2t ≤ s ≤ ⌊h/2⌋ t`, `P ≥ e^{Dk²}` with `D ≥ 10`, (1.10), and the displayed bound
with `C = s²/t + 10.5 t log²k/(D k η²) - s((1/η + h)(1-1/h)^{s/t} - h) log(1/(10η))`.
(`⌊h/2⌋ t` is formalised as `(h / 2) * t` with `ℕ`-division.)
`VKSmoothSet P R` is `C(P,R)` of §2; `VKIncompleteCount s k h` is `J_{s,k,h}` of (1.8).

Proof route (§4): Lemma 2.1/2.2 (prime intervals and size of `C(P,R)`),
Lemma 4.1 (efficient differencing with primes in short intervals and prime tables
below 7300), Proposition ZRD, and the induction on `s` in the proof of Theorem 4.
Another prime candidate for further splitting along §4.

### `M02D6C2A1CC` — Ford Lemma 5.1 (reduction of the exponential sum)

```lean
def VKWeight (N M1 M2 t : ℝ) (r s j : ℕ) : ℝ :=
  min (2 * (s : ℝ) * M2 ^ j)
    (2 * (s : ℝ) * M2 ^ j / ((r : ℝ) * (⌊M1⌋₊ : ℝ) ^ j)
      + (s : ℝ) * t * M2 ^ j / (Real.pi * (j : ℝ) * N ^ j)
      + 4 * Real.pi * (j : ℝ) * (2 * N) ^ j / ((r : ℝ) * t * (⌊M1⌋₊ : ℝ) ^ j) + 2)

def VKReductionRHS (N : ℕ) (t M1 M2 : ℝ) (k r s h g : ℕ) (B : Finset ℕ) : ℝ :=
  2 * M1 * M2 + t * (M1 * M2) ^ (k + 1) / ((k : ℝ) * (N : ℝ) ^ k) +
    (N : ℝ) * (M2 / (B.card : ℝ)) ^ ((1 : ℝ) / (r : ℝ)) *
      ( (5 * (r : ℝ)) ^ k * M2 ^ (-(2 * s : ℤ)) *
        ((⌊M1⌋₊ : ℝ) ^ (-(2 * r : ℤ) + ((k * (k + 1) / 2 : ℕ) : ℤ))) *
        (VKCompleteCount r k ⌊M1⌋₊ : ℝ) * (VKIncompleteCount s g h B : ℝ) *
        ∏ j ∈ Finset.Icc h g, VKWeight N M1 M2 t r s j ) ^
          ((1 : ℝ) / (2 * (r : ℝ) * (s : ℝ)))

def VKReductionStatement : Prop :=
  ∀ (N : ℕ), 1 ≤ N → ∀ (t : ℝ), (N : ℝ) ≤ t →
  ∀ (k r s : ℕ), 2 ≤ k → 2 ≤ r → 2 ≤ s →
  ∀ (h g : ℕ), 1 ≤ h → h ≤ g → g ≤ k →
  ∀ (M1 M2 : ℝ), 1 ≤ M1 → M1 ≤ N → 1 ≤ M2 → M2 ≤ N →
  ∀ (B : Finset ℕ), B.Nonempty → (∀ b ∈ B, 1 ≤ b ∧ (b : ℝ) ≤ M2) →
  ∀ (R : ℕ), N < R → R ≤ 2 * N → ∀ (u : ℝ), 0 < u → u ≤ 1 →
    ‖∑ n ∈ Finset.Ioc N R, ((n : ℂ) + (u : ℂ)) ^ (-(t : ℂ) * Complex.I)‖ ≤
      VKReductionRHS N t M1 M2 k r s h g B
```

Paper source: Ford Lemma 5.1 (p. 42).  The paper states the bound for
`S(N,t) = max_{0<u≤1} max_{N<R≤2N} |∑_{N<n≤R} (n+u)^{-it}|`; the pointwise form
above is exactly what the proof establishes (note `(M2/|B|)^{1/r}`, and the paper's
`M = ⌊M1⌋`).

Proof route (pp. 42–45): average over `a ≤ M1`, `b ∈ B`; Taylor expand
`log(1+ab/z)` (5.1) and put `γ_j = (-1)^j t/(2π j z^j)`; apply Hölder twice to get
(5.3) `|U|^{2rs} ≤ |B|^{2rs-2s} M^{2rs-2r} J_{r,k}(M) T`; expand the cutoff
`1 ≤ c_j ≤ r M^j` with the Beurling–Selberg minorant `ℓ(x;w)` and its Fourier
series (pp. 43–44) to obtain (5.4); bound `|D_j|` by the elementary count (5.6);
finally use Proposition ZRD to replace `J_{s,k,1}(B)` by `J_{s,g,h}(B)`.

### `M02D6C2A1CD` — Ford Lemma 5.2 (quantitative bound for λ ≥ 220)

```lean
def VKExpSumLargeLambdaBigStatement : Prop :=
  ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
    ∀ (N : ℕ), 2 ≤ N → ∀ t : ℝ, (N : ℝ) ≤ t →
      (220 : ℝ) ≤ Real.log t / Real.log N →
      Real.exp (300 * (Real.log t / Real.log N) ^ 2) ≤ (N : ℝ) →
      ∀ (R : ℕ), N < R → R ≤ 2 * N → ∀ u : ℝ, 0 < u → u ≤ 1 →
        ‖∑ n ∈ Finset.Ioc N R, ((n : ℂ) + (u : ℂ)) ^ (-(t : ℂ) * Complex.I)‖ ≤
          C * (N : ℝ) ^ (1 - 1 / (D * (Real.log t / Real.log N) ^ 2))
```

Paper source: Ford Lemma 5.2 (p. 48), weakened to existential `C, D`
(Ford proves `7.5` and `133.58`).

Proof route: Lemma 5.1 with `μ1 = 0.1905`, `μ2 = 0.1603`,
`k = ⌊λ/(1-μ1-μ2) + 0.000003⌋`, `M1 = N^{μ1}`, `M2 = N^{μ2}`,
`g = ⌊1.2453λ + 1/2⌋`, `h = ⌊1.1818λ + 1/2⌋`, `t = g - h + 1`,
`s = ⌊0.3299 h (t-1)⌋ + 1`, `r` the integer given by Theorem 3 for this `k`,
`B = C(M2, M2^η)`, `η = 1/(ξ g^{3/2})`, `ξ = 6`, `D = 30.57`.  The paper's
computations (5.14)–(5.31) show the prefactor is uniformly bounded and the exponent
is `≤ -1/(133.58 λ²)`.  Because `C, D` are existential here, cruder inequalities
yielding any positive saving `c/λ²` are enough; the only uniform requirements are
that the λ-dependent prefactor
`C3^{1/r} (λ^{5λ} C1 C2)^{1/(2rs)}` stays bounded and that
`E ≤ -c/λ²` for some absolute `c > 0`.  Note the constraints of (5.7) must be
checked for the `r` produced by Theorem 3: from the diagonal bound
`J_{r,k}(P) ≥ P^r` and `η ≤ 0.001` one gets `r ≥ k(k+1)/2 - η k² ≥ k²/2`,
which implies `r ≥ 13g`, `r ≥ s` and `r ≤ ρ k²` for `λ ≥ 220`.

### `M02D6C2A1CE` — Ford Lemma 5.3 (bounded range 87 ≤ λ ≤ 220)

```lean
def VKExpSumLargeLambdaMidStatement : Prop :=
  ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
    ∀ (N : ℕ), 2 ≤ N → ∀ t : ℝ, (N : ℝ) ≤ t →
      (87 : ℝ) ≤ Real.log t / Real.log N →
      Real.log t / Real.log N ≤ 220 →
      ∀ (R : ℕ), N < R → R ≤ 2 * N → ∀ u : ℝ, 0 < u → u ≤ 1 →
        ‖∑ n ∈ Finset.Ioc N R, ((n : ℂ) + (u : ℂ)) ^ (-(t : ℂ) * Complex.I)‖ ≤
          C * (N : ℝ) ^ (1 - 1 / (D * (Real.log t / Real.log N) ^ 2))
```

Paper source: Ford Lemma 5.3 (p. 50), weakened to existential `C, D`
(Ford proves `8.4` and `133.66` for `N ≥ e^{300λ²}`; here no lower bound on `N`
is required because the saving is fixed on the compact λ-range).

Two proof routes:

1. **Recommended self-contained route (van der Corput).**  Apply the classical
   `r`-th derivative test with `r = ⌊λ⌋ + 1 ∈ [88, 221]` (or a fixed `r = 221`)
   to `f(x) = -(t/2π) log(x+u)`: on `[N, 2N+2]`,
   `|f^{(r)}(x)| = t (r-1)!/(2π (x+u)^r) ≍_r t/N^r = N^{λ-r}` and `f^{(r)}`
   is monotone of constant sign.  The `r`-th derivative test gives
   `|S| ≤ C_r N^{1 - c_r}` with `c_r ≥ 1/2^{r+1} ≥ 1/2^{222}` uniformly for
   `87 ≤ λ ≤ 220`; take `D ≥ 2^{222}/87²` and `C = max_r C_r` (an absolute
   constant).  The building blocks (Kusmin–Landau, iterated Weyl differencing,
   derivatives of the log phase) are in the sibling cards
   `M02D6C2A1BA/BB/BC` (`VKZeroFreeAux/ExpSumMidLambdaAux/...`), and their
   statements are for general `r`.
2. **Paper route (Ford Lemma 5.3).**  Use Lemma 5.1 with `μ1 = 0.1905`,
   `μ2 = 0.1603`, `ξ = 3.6`, `s = ⌊0.3299 h t⌋ + 1`, `g = ⌊λ/(1-μ1)⌋+1+a`,
   `h = ⌊λ/(1-μ2)⌋ - b` (`a,b ∈ {0,1}`), `t = g-h+1`, and partition
   `[87,220]` into intervals on which `⌊λ/(1-μ1)⌋`, `⌊λ/(1-μ2)⌋` and
   `k = ⌊λ/(1-μ1-μ2) + 0.000003⌋` are constant; verify the finite list of
   intervals (Programs 2–3 of the Appendix).  This route needs CA, CB, CC
   (this card deliberately does not depend on them in the DAG so that the
   self-contained route can start immediately).

### `M02D6C2A1CF` — final assembly

```lean
def VKExpSumLargeLambdaAuxStatement : Prop :=
  ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
    ∀ (N : ℕ), 2 ≤ N → ∀ t : ℝ, (N : ℝ) ≤ t →
      (87 : ℝ) ≤ Real.log t / Real.log N →
      ∀ (R : ℕ), N < R → R ≤ 2 * N → ∀ u : ℝ, 0 < u → u ≤ 1 →
        ‖∑ n ∈ Finset.Ioc N R, ((n : ℂ) + (u : ℂ)) ^ (-(t : ℂ) * Complex.I)‖ ≤
          C * (N : ℝ) ^ (1 - 1 / (D * (Real.log t / Real.log N) ^ 2))
```

Proof: take `(Cmid, Dmid)` from CE and `(Cbig, Dbig)` from CD; set
`D = max Dmid Dbig`, `C = max Cmid (max Cbig (Real.exp (300 / D)))`.  For
`87 ≤ λ ≤ 220` use CE.  For `λ ≥ 220`: if `N ≥ e^{300λ²}` use CD (noting
`1/(D λ²) ≤ 1/(Dbig λ²)` makes the right side smaller); if
`N < e^{300λ²}`, use the trivial bound `‖∑‖ ≤ N` and
`N^{1/(D λ²)} < exp(300λ²/(D λ²)) = exp(300/D) ≤ C`.


---

## ADDENDUM (session `c2235129-ac32-4468-ab58-9304c8166ea7`, card `M02D6C2A1CB`)

**The `VKSmoothSystemStatement` pinned in §1 above is FALSE as written**: it leaves `t`
as a free integer, but Ford defines `t = k - h + 1` at the beginning of §4 (p. 30),
before Lemma 4.1 and Theorem 4.  Counterexample to the free-`t` statement:
`k = 60, h = 54, t = 1, s = 2, D = 10, η = 13/10000, P = exp 200000` satisfies all the
displayed hypotheses, has `RHS = exp(C + E log P) < 1` (because
`E = -0.960816… < 0` and `C = 167173.30…`), while `LHS ≥ 1` (1 ∈ `C(P,P^η)`, diagonal
solutions).  The corrected statement adds the hypothesis `t + h = k + 1`
(equivalently `t = k - h + 1`); see `docs/shared/notes/M02D6C2A1CB-statement-fix.md`
for the full counterexample, the corrected Lean definition (verified by
`check --kind LEAN`) and the §4 proof outline.  Maintenance card
`FIX_M02D6C2A1CB_TREL` was created to install the definition-only file
`.../ExpSumLargeLambdaAux/SmoothSystemBound.lean` with the corrected statement.
