# M02D6C2A1CAE step 4 (`S4VsS6`): missing `p.Prime` hypothesis

Session `d9bd2e4d-390a-448a-a833-f68325bca222` (card `FIX_M02D6C2A1CAE_S46`) found that
the pinned statement `VKS4LeS6Statement` in `S4VsS6.lean` quantifies over an arbitrary
`p : ℕ` with only `0 < p` and `c < p`.  However, `VKS4Cond` uses the product
condition `¬ (p : ℤ) ∣ J(z) J(w)`.

The proof route of Ford, arXiv:1910.08209, Lemma 3.2, pp. 15–17 (and the proof plan of
this card) forms the exponential sum

`F~(α) = ∑_{z : (J_{k-d}(z;Ψ), p) = 1} e(∑_j α_j ∑_i Ψ_j(z_i))`

so that `|F~(α)|²` counts pairs `(z,w)` with **both** `(p, J(z)) = (p, J(w)) = 1`.
The identification of this with `¬ p ∣ J(z)J(w)` uses Euclid's lemma and is valid only
when `p` is prime.  For instance, for `p = 6`, `J(z) = 2`, `J(w) = 3` one has
`¬ 6 ∣ J(z)J(w)` but `6 ∣ J(z) · J(w)` fails the factorization; for `p = 4`,
`J(z) = 2`, `J(w) = 1` gives `4 ∤ 2` while `(4, 2) ≠ 1`.  Thus the product-coprimality
condition does not factor through a single-variable condition `(p, J(z)) = 1`.

This is an oversight: in the source proof (Ford p. 15, (3.3)) the parameter `p` is a
prime in the set `𝒫 ⊂ (M, 2M]`, and the sibling statements `VKS3ToS4Statement` and
`VKS6ToLStatement` both explicitly assume `p.Prime`.

## Fix

Add the hypothesis `p.Prime` to `VKS4LeS6Statement` (and keep `0 < p`, `c < p`):

```lean
def VKS4LeS6Statement : Prop :=
  ∀ (k s d : ℕ) (P Q : ℝ) (Ψ : Fin k → Polynomial ℤ) (q p c : ℕ),
    1 ≤ s → p.Prime → 0 < p → c < p → 0 ≤ P →
    16 * (s : ℝ) ^ 2 * (p : ℝ) < Q →
    VKS4Count k s d P Q Ψ q p c ≤ 2 * VKS6Count k s d P Q Ψ q p c
```

`docs/shared/notes/M02D6C2A1CAE/S4VsS6.lean` has been updated accordingly and a follow-up
maintenance card has been published for the corrected statement.
