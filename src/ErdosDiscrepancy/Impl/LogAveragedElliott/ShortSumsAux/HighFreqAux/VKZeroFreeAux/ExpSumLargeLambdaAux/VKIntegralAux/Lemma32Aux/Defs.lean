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

private lemma vk_distinct_add_collision (k s : ℕ) (P Q : ℝ)
    (Ψ : Fin k → Polynomial ℤ) (q : ℕ) :
    VKDistinctCount k s P Q Ψ q + VKCollisionCount k s P Q Ψ q =
      VKCountK k s P Q Ψ q := by
  classical
  unfold VKDistinctCount VKCollisionCount VKCountK
  let α := ((Fin k → Fin ⌊P⌋₊) × (Fin k → Fin ⌊P⌋₊)) ×
    ((Fin s → Fin ⌊Q⌋₊) × (Fin s → Fin ⌊Q⌋₊))
  let cond : α → Prop := VKCountKCond k s ⌊P⌋₊ ⌊Q⌋₊ Ψ q
  let inj : { t : α // cond t } → Prop := fun x =>
    Function.Injective x.1.1.1 ∧ Function.Injective x.1.1.2
  have h1 : Fintype.card { t : α // cond t ∧ Function.Injective t.1.1 ∧ Function.Injective t.1.2 } =
      Fintype.card { x : { t : α // cond t } // inj x } := by
    refine Fintype.card_congr ?_
    exact
      { toFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
        invFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have h2 : Fintype.card { t : α // cond t ∧ (¬ Function.Injective t.1.1 ∨ ¬ Function.Injective t.1.2) } =
      Fintype.card { x : { t : α // cond t } // ¬ inj x } := by
    refine Fintype.card_congr ?_
    exact
      { toFun := fun x => ⟨⟨x.1, x.2.1⟩, not_and_or.mpr x.2.2⟩
        invFun := fun x => ⟨x.1.1, x.1.2, not_and_or.mp x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [h1, h2, Fintype.card_subtype_compl]
  exact Nat.add_sub_of_le (Fintype.card_subtype_le inj)

private lemma vk_polyType_double (k d : ℕ) (T : ℤ) (Ψ : Fin k → Polynomial ℤ)
    (hΨ : VKPolyType k d T Ψ) :
    VKPolyType k d T (fun j => (2 : Polynomial ℤ) * Ψ j) := by
  obtain ⟨m, hm⟩ := hΨ
  refine ⟨m + 1, fun j => ?_⟩
  constructor
  · intro hj
    dsimp only
    rw [(hm j).1 hj, mul_zero]
  · intro hj
    dsimp only
    obtain ⟨hdeg, hlead⟩ := (hm j).2 hj
    have h2eq : (2 : Polynomial ℤ) = Polynomial.C (2 : ℤ) := by simp
    have h2ne : (2 : ℤ) ≠ 0 := by norm_num
    constructor
    · rw [h2eq, Polynomial.natDegree_C_mul h2ne, hdeg]
    · rw [h2eq, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hlead, pow_succ]
      ring

private lemma vk_polyType_phi_with_m (k d q m : ℕ) (T : ℤ) (Ψ : Fin k → Polynomial ℤ) (c : ℤ)
    (hm : ∀ j : Fin k,
      (j.val + 1 ≤ d → Ψ j = 0) ∧
        (d < j.val + 1 → (Ψ j).natDegree = j.val + 1 - d ∧
          (Ψ j).leadingCoeff =
            ((Nat.factorial (j.val + 1) / Nat.factorial (j.val + 1 - d) : ℕ) : ℤ) *
              2 ^ m * T)) :
    ∀ j : Fin k,
      (j.val + 1 ≤ d → VKPhiFromΨ k q Ψ c j = 0) ∧
        (d < j.val + 1 → (VKPhiFromΨ k q Ψ c j).natDegree = j.val + 1 - d ∧
          (VKPhiFromΨ k q Ψ c j).leadingCoeff =
            ((Nat.factorial (j.val + 1) / Nat.factorial (j.val + 1 - d) : ℕ) : ℤ) *
              2 ^ m * T) := by
  intro j
  constructor
  · intro hj
    unfold VKPhiFromΨ
    apply Finset.sum_eq_zero
    intro ℓ _
    have hℓ : (⟨ℓ.val, lt_of_lt_of_le ℓ.isLt (Nat.succ_le_of_lt j.isLt)⟩ : Fin k).val + 1 ≤ d := by
      have := ℓ.isLt
      dsimp only
      omega
    rw [(hm _).1 hℓ, mul_zero]
  · intro hj
    obtain ⟨hdeg_j, hlead_j⟩ := (hm j).2 hj
    have hsplit : VKPhiFromΨ k q Ψ c j =
        (∑ ℓ : Fin j.val,
          Polynomial.C (VKPhiCoef ((q : ℤ) * c) (j.val + 1) (ℓ.val + 1)) *
            Ψ ⟨ℓ.val, lt_trans ℓ.isLt j.isLt⟩) + Ψ j := by
      unfold VKPhiFromΨ
      rw [Fin.sum_univ_castSucc]
      congr 1
      have hcoef : VKPhiCoef ((q : ℤ) * c) (j.val + 1) (j.val + 1) = 1 := by
        unfold VKPhiCoef
        simp
      simp only [Fin.val_last, hcoef, map_one, one_mul, Fin.eta]
    set rest : Polynomial ℤ :=
      ∑ ℓ : Fin j.val,
        Polynomial.C (VKPhiCoef ((q : ℤ) * c) (j.val + 1) (ℓ.val + 1)) *
          Ψ ⟨ℓ.val, lt_trans ℓ.isLt j.isLt⟩
    have hrest_le : rest.natDegree ≤ j.val - d := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun ℓ _ => ?_)
      refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
      by_cases hℓ : ℓ.val + 1 ≤ d
      · rw [(hm ⟨ℓ.val, lt_trans ℓ.isLt j.isLt⟩).1 hℓ, Polynomial.natDegree_zero]
        exact Nat.zero_le _
      · push_neg at hℓ
        rw [((hm ⟨ℓ.val, lt_trans ℓ.isLt j.isLt⟩).2 hℓ).1]
        have := ℓ.isLt
        dsimp only
        omega
    have hrest_lt : rest.natDegree < (Ψ j).natDegree := by
      rw [hdeg_j]
      omega
    have hdeg_eq : (VKPhiFromΨ k q Ψ c j).natDegree = j.val + 1 - d := by
      rw [hsplit, Polynomial.natDegree_add_eq_right_of_natDegree_lt hrest_lt, hdeg_j]
    refine ⟨hdeg_eq, ?_⟩
    calc
      (VKPhiFromΨ k q Ψ c j).leadingCoeff
          = (VKPhiFromΨ k q Ψ c j).coeff (j.val + 1 - d) := by
            rw [Polynomial.leadingCoeff, hdeg_eq]
      _ = rest.coeff (j.val + 1 - d) + (Ψ j).coeff (j.val + 1 - d) := by
            rw [hsplit, Polynomial.coeff_add]
      _ = 0 + (Ψ j).coeff (Ψ j).natDegree := by
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [← hdeg_j]; exact hrest_lt),
                ← hdeg_j]
      _ = (Ψ j).leadingCoeff := by rw [zero_add, ← Polynomial.leadingCoeff]
      _ = ((Nat.factorial (j.val + 1) / Nat.factorial (j.val + 1 - d) : ℕ) : ℤ) * 2 ^ m * T :=
            hlead_j

theorem vk_lemma32_defs : VKLemma32DefsStatement :=
  ⟨vk_distinct_add_collision, vk_polyType_double, fun k d q T Ψ c ⟨m, hm⟩ =>
    ⟨m, vk_polyType_phi_with_m k d q m T Ψ c hm⟩⟩

/-- The Jacobian determinant `VKJacDet` is invariant under the binomial
transformation `Ψ ↦ VKPhiFromΨ k q Ψ c`. -/
theorem vk_jacDet_phi (k d q : ℕ) (T : ℤ) (Ψ : Fin k → Polynomial ℤ) (c : ℤ)
    (z : Fin (k - d) → ℤ) (hΨ : VKPolyType k d T Ψ) :
    VKJacDet k d (VKPhiFromΨ k q Ψ c) z = VKJacDet k d Ψ z := by
  obtain ⟨m, hm⟩ := hΨ
  rw [vk_jacDet_formula k d m T (VKPhiFromΨ k q Ψ c) (vk_polyType_phi_with_m k d q m T Ψ c hm) z,
      vk_jacDet_formula k d m T Ψ hm z]

/-- The Jacobian `VKJacFirst` evaluated at the first `k - d` coordinates is
invariant under the binomial transformation `Ψ ↦ VKPhiFromΨ k q Ψ c`. -/
theorem vk_jacFirst_phi (k d q : ℕ) (T : ℤ) (Ψ : Fin k → Polynomial ℤ) (c : ℤ)
    (z : Fin k → ℤ) (hΨ : VKPolyType k d T Ψ) :
    VKJacFirst k d (VKPhiFromΨ k q Ψ c) z = VKJacFirst k d Ψ z :=
  vk_jacDet_phi k d q T Ψ c (fun i : Fin (k - d) => z ⟨i.val, by have := i.isLt; omega⟩) hΨ

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
