import Mathlib
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.VKIntegralAux.Section3Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.VKIntegralAux.VandermondeLemma

set_option maxHeartbeats 1600000

noncomputable section

open scoped BigOperators
open Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-- `J_{k-d}(z; Ψ)` evaluated at the first `k-d` coordinates of a `k`-tuple `z`. -/
def VKJacFirst (k d : ℕ) (Ψ : Fin k → Polynomial ℤ) (z : Fin k → ℤ) : ℤ :=
  VKJacDet k d Ψ (fun i : Fin (k - d) => z ⟨i.val, by have := i.isLt; omega⟩)

/-- Solutions of (3.1) counted by `K_s` with the `z`-tuple and the `w`-tuple each
having pairwise distinct entries (Ford's `S_1`). -/
def VKDistinctCount (k s : ℕ) (P Q : ℝ) (Ψ : Fin k → Polynomial ℤ) (q : ℕ) : ℕ :=
  Fintype.card
    { t : ((Fin k → Fin ⌊P⌋₊) × (Fin k → Fin ⌊P⌋₊)) ×
          ((Fin s → Fin ⌊Q⌋₊) × (Fin s → Fin ⌊Q⌋₊)) //
      VKCountKCond k s ⌊P⌋₊ ⌊Q⌋₊ Ψ q t ∧
        Function.Injective t.1.1 ∧ Function.Injective t.1.2 }

/-- Solutions of (3.1) counted by `K_s` with a repeated `z_i = z_j` or `w_i = w_j`
(Ford's `S_2`). -/
def VKCollisionCount (k s : ℕ) (P Q : ℝ) (Ψ : Fin k → Polynomial ℤ) (q : ℕ) : ℕ :=
  Fintype.card
    { t : ((Fin k → Fin ⌊P⌋₊) × (Fin k → Fin ⌊P⌋₊)) ×
          ((Fin s → Fin ⌊Q⌋₊) × (Fin s → Fin ⌊Q⌋₊)) //
      VKCountKCond k s ⌊P⌋₊ ⌊Q⌋₊ Ψ q t ∧
        (¬ Function.Injective t.1.1 ∨ ¬ Function.Injective t.1.2) }

/-- Solutions of (3.1) with `(p, J_{k-d}(z; Ψ) J_{k-d}(w; Ψ)) = 1`
(Ford's `S_3(p)`). -/
def VKS3Count (k s d : ℕ) (P Q : ℝ) (Ψ : Fin k → Polynomial ℤ) (q p : ℕ) : ℕ :=
  Fintype.card
    { t : ((Fin k → Fin ⌊P⌋₊) × (Fin k → Fin ⌊P⌋₊)) ×
          ((Fin s → Fin ⌊Q⌋₊) × (Fin s → Fin ⌊Q⌋₊)) //
      VKCountKCond k s ⌊P⌋₊ ⌊Q⌋₊ Ψ q t ∧
        ¬ (p : ℤ) ∣
          VKJacFirst k d Ψ (fun i => (((t.1.1 i).val + 1 : ℕ) : ℤ)) *
          VKJacFirst k d Ψ (fun i => (((t.1.2 i).val + 1 : ℕ) : ℤ)) }

/-- The defining equations of Ford's `S_4(c,p)` (3.5): the `z,w` Jacobian is
coprime to `p` and, with `x_i = p u_i - c`, `y_i = p v_i - c`,
`∑ (Ψ_j(z_i) - Ψ_j(w_i)) + q^j ∑ (x_i^j - y_i^j) = 0` for all `1 ≤ j ≤ k`. -/
def VKS4Cond (k s d : ℕ) (P : ℝ) (Ψ : Fin k → Polynomial ℤ) (q p c : ℕ) {N : ℕ}
    (t : ((Fin k → Fin ⌊P⌋₊) × (Fin k → Fin ⌊P⌋₊)) ×
         ((Fin s → Fin N) × (Fin s → Fin N))) : Prop :=
  (¬ (p : ℤ) ∣
      VKJacFirst k d Ψ (fun i => (((t.1.1 i).val + 1 : ℕ) : ℤ)) *
      VKJacFirst k d Ψ (fun i => (((t.1.2 i).val + 1 : ℕ) : ℤ))) ∧
    ∀ j : Fin k,
      (∑ i : Fin k, ((Ψ j).eval (((t.1.1 i).val + 1 : ℕ) : ℤ) -
                     (Ψ j).eval (((t.1.2 i).val + 1 : ℕ) : ℤ))) +
        (q : ℤ) ^ (j.val + 1) *
          (∑ i : Fin s,
            ((((p : ℤ) * (((t.2.1 i).val + 1 : ℕ) : ℤ) - (c : ℤ)) ^ (j.val + 1)) -
             (((p : ℤ) * (((t.2.2 i).val + 1 : ℕ) : ℤ) - (c : ℤ)) ^ (j.val + 1)))) = 0

/-- Ford's `S_4(c,p)`: solutions of (3.5) with `1 ≤ u_i, v_i ≤ (Q+c)/p`. -/
def VKS4Count (k s d : ℕ) (P Q : ℝ) (Ψ : Fin k → Polynomial ℤ) (q p c : ℕ) : ℕ :=
  Fintype.card
    { t : ((Fin k → Fin ⌊P⌋₊) × (Fin k → Fin ⌊P⌋₊)) ×
          ((Fin s → Fin ⌊(Q + (c : ℝ)) / (p : ℝ)⌋₊) ×
           (Fin s → Fin ⌊(Q + (c : ℝ)) / (p : ℝ)⌋₊)) //
      VKS4Cond k s d P Ψ q p c (N := ⌊(Q + (c : ℝ)) / (p : ℝ)⌋₊) t }

/-- Ford's `S_6(c,p)`: solutions of (3.5) with `1 ≤ u_i, v_i ≤ Q/p`. -/
def VKS6Count (k s d : ℕ) (P Q : ℝ) (Ψ : Fin k → Polynomial ℤ) (q p c : ℕ) : ℕ :=
  Fintype.card
    { t : ((Fin k → Fin ⌊P⌋₊) × (Fin k → Fin ⌊P⌋₊)) ×
          ((Fin s → Fin ⌊Q / (p : ℝ)⌋₊) ×
           (Fin s → Fin ⌊Q / (p : ℝ)⌋₊)) //
      VKS4Cond k s d P Ψ q p c (N := ⌊Q / (p : ℝ)⌋₊) t }

/-- The binomial transform of Ford's Lemma 3.2:
`Φ_j(z) = ∑_{ℓ=1}^j binom(j,ℓ) (qc)^{j-ℓ} Ψ_ℓ(z)` (with `Ψ₀ = 0`).
The factor `q^{j-ℓ}` is suppressed in Ford's printed display of `Φ_j`, but is
required for the equivalence of (3.5) and (3.6) when `q > 1` (the leading term
`ℓ = j` is unchanged, so `Φ` still has type `(d,T)` and the same Jacobian). -/
def VKPhiFromΨ (k q : ℕ) (Ψ : Fin k → Polynomial ℤ) (c : ℤ) : Fin k → Polynomial ℤ :=
  fun j => ∑ ℓ : Fin (j.val + 1),
    Polynomial.C (VKPhiCoef ((q : ℤ) * c) (j.val + 1) (ℓ.val + 1)) *
      Ψ ⟨ℓ.val, lt_of_lt_of_le ℓ.isLt (Nat.succ_le_of_lt j.isLt)⟩

/-- The pinned statement of card `M02D6C2A1CAE` (Ford Lemma 3.2, efficient
differencing `K_s → L_s`). -/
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


/-- Elementary facts about the auxiliary counts and polynomial transformations:
the partition `K_s = S_1 + S_2`, stability of type `(d,T)` under doubling and
under the binomial transformation `Ψ ↦ Φ`. -/
def VKLemma32DefsStatement : Prop :=
  (∀ (k s : ℕ) (P Q : ℝ) (Ψ : Fin k → Polynomial ℤ) (q : ℕ),
      VKDistinctCount k s P Q Ψ q + VKCollisionCount k s P Q Ψ q =
        VKCountK k s P Q Ψ q) ∧
  (∀ (k d : ℕ) (T : ℤ) (Ψ : Fin k → Polynomial ℤ),
      VKPolyType k d T Ψ →
        VKPolyType k d T (fun j => (2 : Polynomial ℤ) * Ψ j)) ∧
  (∀ (k d q : ℕ) (T : ℤ) (Ψ : Fin k → Polynomial ℤ) (c : ℤ),
      VKPolyType k d T Ψ → VKPolyType k d T (VKPhiFromΨ k q Ψ c))

theorem vk_lemma32_defs : VKLemma32DefsStatement := by sorry

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
