# M02D6C2A1CAE — split plan: Ford Lemma 3.2 (efficient differencing `K_s → L_s`)

Written by session `a097b784-85c6-4e56-8533-d568f6bd7db9` when splitting card
`M02D6C2A1CAE`.  Follows Ford, *Vinogradov's integral and bounds for the Riemann
zeta function*, Proc. LMS 85 (2002), arXiv:1910.08209, Lemma 3.2 and its proof
(pp. 14–18), together with the standard input Wooley's Lemma 2.4 (p. 11).

All auxiliary modules live in the new directory

```
src/ErdosDiscrepancy/Impl/LogAveragedElliott/ShortSumsAux/HighFreqAux/VKZeroFreeAux/ExpSumLargeLambdaAux/VKIntegralAux/Lemma32Aux/
```

and use the flat namespace
`ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux`.

## 0. Pinned parent statement (`VKLemma32Statement`)

The exact definition is placed in `Lemma32Aux/Defs.lean` (child `A`) and is
verbatim:

```lean
def VKLemma32Statement : Prop :=
  ∀ (k r d s : ℕ) (M P Q : ℝ) (T : ℤ) (Ψ : Fin k → Polynomial ℤ) (q : ℕ),
    4 ≤ k → 2 ≤ r → r ≤ k → d ≤ r - 1 → d + 1 ≤ s →
    P ^ ((1 : ℝ) / ((k : ℝ) + 1)) ≤ M → M ≤ P ^ ((1 : ℝ) / (r : ℝ)) →
    32 * (s : ℝ) ^ 2 * M < Q → Q ≤ P → (k : ℝ) ≤ M →
    1 ≤ q →
    VKPolyType k d T Ψ → 1 ≤ T → (T : ℝ) ≤ P ^ d →
    (8 * k ^ 3 : ℕ) ≤ VKPi (2 * M) - VKPi M →
    ∃ (Φ : Fin k → Polynomial ℤ) (T' : ℤ) (p : ℕ),
      p.Prime ∧ M < (p : ℝ) ∧ (p : ℝ) ≤ 2 * M ∧
      1 ≤ T' ∧ (T' : ℝ) ≤ 2 * P ^ d ∧ VKPolyType k d T' Φ ∧
      (VKCountK k s P Q Ψ q : ℝ) ≤
        64 * (k : ℝ) ^ 3 * (Nat.factorial k : ℝ) *
          (p : ℝ) ^ (2 * s + (r ^ 2 - r + d ^ 2 - d) / 2) *
          (VKCountL k s P (Q / (p : ℝ)) Φ p q r : ℝ)
```

## 1. Children (single-sink DAG, sink = last card `G`)

| code | file | statement |
| --- | --- | --- |
| `M02D6C2A1CAEA` | `Lemma32Aux/Defs.lean` | auxiliary counts `VKDistinctCount` (`S₁`), `VKCollisionCount` (`S₂`), `VKS3Count` (`S₃(p)`), `VKS4Count` (`S₄(c,p)`), `VKS6Count` (`S₆(c,p)`), `VKPhiFromΨ`, `VKJacFirst`, the final `VKLemma32Statement`, and `VKLemma32DefsStatement` (partition `S₁+S₂=K_s`, doubling preserves type `(d,T)`, `Φ` preserves type `(d,T)`) |
| `M02D6C2A1CAEB` | `Lemma32Aux/CollisionBound.lean` | `VKCollisionBoundStatement`: for a maximizer `Ψ` of `K_s` among type `(d,T)`, `S₂ < S₁`, hence `K_s ≤ 2 S₁` (uses the Hölder/diagonal lower-bound contradiction; requires `⌊P⌋ > 4k⁴`) |
| `M02D6C2A1CAEC` | `Lemma32Aux/PrimeDivisibility.lean` | `VKPrimeDivisibilityStatement`: every `S₁` solution has `J_{k-d}(z;Ψ)J_{k-d}(w;Ψ) ≠ 0`, and the Vandermonde/product bound gives one prime in the chosen `8k³`-element subset of `(M,2M]` not dividing it; hence `S₁ ≤ 8k³ max_p S₃(p)` |
| `M02D6C2A1CAED` | `Lemma32Aux/S3ToS4.lean` | `VKS3ToS4Statement` (Ford (3.4)): `S₃(p) ≤ d! p^{2s-d} max_c S₄(c,p)`, by residue-class decomposition, Newton identities (`|B_d| ≤ d!`) and AM–GM |
| `M02D6C2A1CAEE` | `Lemma32Aux/S4VsS6.lean` | `VKS4LeS6Statement` (Ford p. 17): under `16 s² p < Q`, the diagonal lower bound contradicts the Hölder upper bound for `S₅ ≥ S₆`, so `S₄(c,p) ≤ 2 S₆(c,p)` |
| `M02D6C2A1CAEF` | `Lemma32Aux/S6ToL.lean` | `VKS6ToLStatement` (Ford (3.7) and Lemma 2.4): `S₆(c,p) ≤ (k-d)! p^{(r-d-1)(r-d)/2+rd} L_s(P,Q/p;Φ;p,q,r)`, with `B*(m)` bounded by `(k-d)!` using Wooley's Lemma 2.4 (nonsingular congruence systems) |
| `M02D6C2A1CAEG` | `Lemma32Aux/Assembly.lean` | proves `VKLemma32Statement` (`vk_lemma32_assembly`), combining the five child statements and the arithmetic estimates from the hypotheses |

After the children are integrated, the parent card `M02D6C2A1CAE` becomes active
again: implement `Lemma32Differencing.lean` by importing `Lemma32Aux.Defs` and
`Lemma32Aux.Assembly` and defining

```lean
theorem vk_lemma32_differencing : VKLemma32Statement := vk_lemma32_assembly
```

## 2. Note on the binomial transformation `Φ`

Ford's printed display on p. 17,
`Φ_j(z) = ∑_{ℓ=0}^j binom(j,ℓ) Ψ_ℓ(z)c^{j-ℓ}`,
omits the factor `q^{j-ℓ}`.  With the printed formula, (3.5) and (3.6) are not
equivalent when `q > 1`.  The correct transform used in `Lemma32Aux/Defs.lean` is

```lean
def VKPhiFromΨ (k q : ℕ) (Ψ : Fin k → Polynomial ℤ) (c : ℤ) : Fin k → Polynomial ℤ :=
  fun j => ∑ ℓ : Fin (j.val + 1),
    Polynomial.C (VKPhiCoef ((q : ℤ) * c) (j.val + 1) (ℓ.val + 1)) *
      Ψ ⟨ℓ.val, lt_of_lt_of_le ℓ.isLt (Nat.succ_le_of_lt j.isLt)⟩
```

i.e. `Φ_j(z) = ∑_{ℓ=1}^j binom(j,ℓ) (qc)^{j-ℓ} Ψ_ℓ(z)`.  This is the
triangular transform that turns the equations of (3.5) into (3.6); it preserves
`VKPolyType k d T` and the leading coefficients, hence
`J_{k-d}(z;Φ)=J_{k-d}(z;Ψ)`.  This does not alter the pinned statement, which
only asserts existence of some `Φ` of type `(d,T')`.

## 3. Fine print for the split children

* Do not import `Targets.*` from any `Impl` or `Specs` file.
* No `sorry`/`admit`/`axiom`/`native_decide`/`implemented_by`/`unsafe` in
  delivered modules.
* `notes/<CODE>.tex` must be nonempty.
* Ford's Lemma 2.4 (Wooley) is not yet in mainline; it is a proof ingredient
  inside `Lemma32Aux/S6ToL.lean` (which may be split further if desired).
