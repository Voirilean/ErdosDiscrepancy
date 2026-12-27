# M02D6C2A1CAA — delivered definitions in `Section3Defs.lean`

Delivered by session `d59b2040-2b92-498c-99cb-e2f763d6f208`.
Module:
`src/ErdosDiscrepancy/Impl/LogAveragedElliott/ShortSumsAux/HighFreqAux/VKZeroFreeAux/ExpSumLargeLambdaAux/VKIntegralAux/Section3Defs.lean`
(namespace `ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux`).

Since the split `stubFiles` were not persisted in the repo, the exact signatures
below are the authoritative pins of `Section3Defs.lean`.  Sibling cards should
import `...VKIntegralAux.Section3Defs` and use these constants.

## Definitions (exact signatures)

```lean
def VKCompleteCount (s k P : ℕ) : ℕ

def VKIdPoly (k : ℕ) : Fin k → Polynomial ℤ
-- VKIdPoly k j = Polynomial.X ^ (j.val + 1), i.e. Ψ_{j+1}(z) = z^{j+1}

def VKPolyType (k d : ℕ) (T : ℤ) (Ψ : Fin k → Polynomial ℤ) : Prop
-- ∃ m : ℕ, ∀ j : Fin k,
--   (j.val + 1 ≤ d → Ψ j = 0) ∧
--   (d < j.val + 1 → (Ψ j).natDegree = j.val + 1 - d ∧
--     (Ψ j).leadingCoeff =
--       ((Nat.factorial (j.val + 1) / Nat.factorial (j.val + 1 - d) : ℕ) : ℤ) * 2 ^ m * T)

def VKJacDet (k d : ℕ) (Ψ : Fin k → Polynomial ℤ) (z : Fin (k - d) → ℤ) : ℤ
-- J_{k-d}(z;Ψ) = det(Ψ'_j(z_i))_{1≤i≤k-d, d+1≤j≤k}; index l : Fin (k-d) ↦ j = d+l

def VKCountKCond (k s N M : ℕ) (Ψ : Fin k → Polynomial ℤ) (q : ℕ)
    (t : ((Fin k → Fin N) × (Fin k → Fin N)) × ((Fin s → Fin M) × (Fin s → Fin M))) : Prop

def VKCountK (k s : ℕ) (P Q : ℝ) (Ψ : Fin k → Polynomial ℤ) (q : ℕ) : ℕ
-- K_s(P,Q;Ψ;q) of Ford (3.1), with z_i,w_i ∈ Fin ⌊P⌋₊ and x_i,y_i ∈ Fin ⌊Q⌋₊

def VKCountLCond (k s N M : ℕ) (Ψ : Fin k → Polynomial ℤ) (p q r : ℕ)
    (t : ((Fin k → Fin N) × (Fin k → Fin N)) × ((Fin s → Fin M) × (Fin s → Fin M))) : Prop

def VKCountL (k s : ℕ) (P Q : ℝ) (Ψ : Fin k → Polynomial ℤ) (p q r : ℕ) : ℕ
-- L_s(P,Q;Ψ;p,q,r) of Ford (3.2), with z_i ≡ w_i (mod p^r)

def VKPi (x : ℝ) : ℕ
-- Nat.primeCounting ⌊x⌋₊

def VKPhiCoef (c : ℤ) (j l : ℕ) : ℤ
-- (Nat.choose j l : ℤ) * c ^ (j - l)

def VKPhiRec (k r : ℕ) (Δ : ℝ) (j : ℕ) : ℕ → ℝ
-- φ_i = VKPhiRec k r Δ j (j - i); φ_j = 1/r,
-- φ_J = 1/(2r) + ((k^2+k+r^2-r+J^2-J-2Δ)/(4kr)) φ_{J+1}

def VKJ (k r : ℕ) (Δ : ℝ) : ℕ
-- greatest j ≤ 9*r/10 (Nat division) with 2 ≤ j and
-- ((j-1)*(j-2) : ℝ) ≤ 2Δ - ((k-r : ℕ) : ℝ)*((k-r+1 : ℕ) : ℝ); 0 if none

def VKDelta0 (k r : ℕ) (Δ : ℝ) : ℝ
-- Δ*(1-φ1) - k + (φ1/2)*(k^2+k+r^2-r), φ1 = VKPhiRec k r Δ (VKJ k r Δ) (VKJ k r Δ - 1)

def VKCn (k : ℕ) (η V : ℝ) (Δ : ℕ → ℝ) : ℕ → ℝ
-- VKCn k η V Δ 0 = 1, VKCn k η V Δ 1 = k!, and for m = n+2:
-- VKCn ... (n+2) = VKCn ... (n+1) *
--   max (k^{3k} * η^{4k(n+1)+k²}) (V^((k+1)*(Δ (n+1) - Δ (n+2))))

def VKVinogradovIntegralAuxStatement : Prop
-- verbatim copy of the parent's VKVinogradovIntegralStatement
```

## Bundle `VKSection3BasicStatement` (structure in `Prop`)

Fields (same names as the standalone theorems proved in the module):

```lean
VKCompleteCount_diag_lower : ∀ s k P : ℕ, P ^ s ≤ VKCompleteCount s k P
VKCompleteCount_trivial_upper : ∀ s k P : ℕ, VKCompleteCount s k P ≤ P ^ (2 * s)
VKCompleteCount_mono : ∀ s k : ℕ, ∀ P P' : ℕ, P ≤ P' →
  VKCompleteCount s k P ≤ VKCompleteCount s k P'
VKCountK_trivial : ∀ (k s : ℕ) (P Q : ℝ) (Ψ : Fin k → Polynomial ℤ) (q : ℕ),
  VKCountK k s P Q Ψ q ≤ ⌊P⌋₊ ^ (2 * k) * ⌊Q⌋₊ ^ (2 * s)
VKCountK_idPoly_eq : ∀ (k s : ℕ) (P : ℝ),
  VKCountK k s P P (VKIdPoly k) 1 = VKCompleteCount (s + k) k ⌊P⌋₊
VKCountK_ge_diag : ∀ (k s : ℕ) (P Q : ℝ) (Ψ : Fin k → Polynomial ℤ) (q : ℕ),
  ⌊P⌋₊ ^ k * VKCompleteCount s k ⌊Q⌋₊ ≤ VKCountK k s P Q Ψ q
VKCountL_mono : ∀ (k s : ℕ) (P : ℝ) (Ψ : Fin k → Polynomial ℤ) (p q r : ℕ) (Q Q' : ℝ),
  Q ≤ Q' → VKCountL k s P Q Ψ p q r ≤ VKCountL k s P Q' Ψ p q r
VKCountK_mono : ∀ (k s : ℕ) (P : ℝ) (Ψ : Fin k → Polynomial ℤ) (q : ℕ) (Q Q' : ℝ),
  Q ≤ Q' → VKCountK k s P Q Ψ q ≤ VKCountK k s P Q' Ψ q
```

and `theorem vk_section3_basic : VKSection3BasicStatement`.

## Remarks for sibling cards

* `VKCountK` and `VKCountL` take **real** bounds `P Q` and round them down
  (`Fin ⌊P⌋₊`, `Fin ⌊Q⌋₊`); entries are encoded as `Fin N` with value `i.val + 1`.
* `VKPolyType` takes `T : ℤ` (so shifts with negative coefficients stay
  expressible, while the statements ask for `1 ≤ T`).
* `VKJ` is defined by `Nat.findGreatest`, so the maximality statement is
  `Nat.findGreatest_eq_iff`-style; it equals `0` if there is no admissible `j`.
* `VKPhiRec k r Δ j (j - i)` is `φ_i` and `VKPhiRec k r Δ j 0 = 1/r`.
