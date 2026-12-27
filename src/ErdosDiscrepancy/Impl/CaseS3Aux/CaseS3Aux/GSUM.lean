import ErdosDiscrepancy.Impl.CaseS3Aux.CaseS3Aux.Defs

noncomputable section

open scoped BigOperators Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-! # Ford Lemma 4.1 (`S₃` case): `∑_{g ∈ gset} L_g ≤ J_{s-1, k, h}(B) · N`

Double-counting bound on `∑ g ∈ gset, (VKCase3L k h t s g B : ℝ)` from a uniform bound `N ≥ 0`
on the number of divisors `g ∈ gset` of any nonzero prefix Jacobian `VKJac41 h k t X`.
-/

/-- Concatenation equivalence `(Fin t → B) × (Fin (s - t - 1) → B) ≃ (Fin (s - 1) → B)` when
`t < s`. -/
private def tupleSplitEquiv {t s : ℕ} (hts : t < s) (B : Finset ℕ) :
    (Fin t → B) × (Fin (s - t - 1) → B) ≃ (Fin (s - 1) → B) :=
  let e : Fin t ⊕ Fin (s - t - 1) ≃ Fin (s - 1) :=
    finSumFinEquiv.trans (finCongr (by omega))
  { toFun := fun p i => Sum.elim p.1 p.2 (e.symm i)
    invFun := fun z => (fun i => z (e (Sum.inl i)), fun i => z (e (Sum.inr i)))
    left_inv := fun ⟨x, u⟩ => by
      ext i <;> simp
    right_inv := fun z => by
      funext i
      cases h : e.symm i with
      | inl a =>
        have hi : e (Sum.inl a) = i := by
          simpa [h] using e.apply_symm_apply i
        simp [h, hi]
      | inr b =>
        have hi : e (Sum.inr b) = i := by
          simpa [h] using e.apply_symm_apply i
        simp [h, hi] }

private theorem tupleSplitEquiv_sum {t s : ℕ} (hts : t < s) (B : Finset ℕ)
    (p : (Fin t → B) × (Fin (s - t - 1) → B)) (j : ℕ) :
    (∑ i : Fin (s - 1), ((tupleSplitEquiv hts B p i : ℕ) ^ j)) =
      (∑ i : Fin t, ((p.1 i : ℕ) ^ j)) + (∑ i : Fin (s - t - 1), ((p.2 i : ℕ) ^ j)) := by
  let e : Fin t ⊕ Fin (s - t - 1) ≃ Fin (s - 1) :=
    finSumFinEquiv.trans (finCongr (by omega))
  change (∑ i : Fin (s - 1), ((Sum.elim p.1 p.2 (e.symm i) : B) : ℕ) ^ j) = _
  rw [← Equiv.sum_comp e]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_sum_type]
  simp

/-- Card of split `(t, s - t - 1)`-tuple solutions equals `VKIncompleteCount (s - 1) k h B`. -/
private theorem splitSolFinset_card {k h t s : ℕ} (hts : t < s) (B : Finset ℕ) :
    (Finset.univ.filter fun pq :
        ((Fin t → B) × (Fin (s - t - 1) → B)) × ((Fin t → B) × (Fin (s - t - 1) → B)) =>
        ∀ j ∈ Finset.Icc h k,
          (∑ i : Fin t, ((pq.1.1 i : ℕ) ^ j)) + (∑ i : Fin (s - t - 1), ((pq.1.2 i : ℕ) ^ j)) =
          (∑ i : Fin t, ((pq.2.1 i : ℕ) ^ j)) + (∑ i : Fin (s - t - 1), ((pq.2.2 i : ℕ) ^ j))).card
      = VKIncompleteCount (s - 1) k h B := by
  rw [← Fintype.card_subtype]
  unfold VKIncompleteCount
  refine Fintype.card_congr ?_
  let e2 := (tupleSplitEquiv hts B).prodCongr (tupleSplitEquiv hts B)
  refine Equiv.subtypeEquiv e2 ?_
  intro pq
  constructor <;> intro hpq j hj
  · have h1 := tupleSplitEquiv_sum hts B pq.1 j
    have h2 := tupleSplitEquiv_sum hts B pq.2 j
    simpa [e2, h1, h2] using hpq j hj
  · have h1 := tupleSplitEquiv_sum hts B pq.1 j
    have h2 := tupleSplitEquiv_sum hts B pq.2 j
    have h := hpq j hj
    simpa [e2, h1, h2] using h

/-- Ford Lemma 4.1 (`S₃` case): `∑_{g ∈ gset} L_g ≤ J_{s-1, k, h}(B) · N`. -/
theorem vk_case3_L_sum :
    ∀ (k h t s : ℕ), t + h = k + 1 → t < s → ∀ (B gset : Finset ℕ) (N : ℝ),
      0 ≤ N →
      (∀ X : Fin t → B, VKJac41 h k t (fun i => (X i : ℕ)) ≠ 0 →
        (((gset.filter fun (g : ℕ) => (g : ℤ) ∣ VKJac41 h k t (fun i => (X i : ℕ))).card : ℕ) : ℝ) ≤ N) →
      (∑ g ∈ gset, (VKCase3L k h t s g B : ℝ)) ≤ ((VKIncompleteCount (s - 1) k h B : ℕ) : ℝ) * N := by
  intro k h t s _htk hts B gset N hN hbound
  let S : Finset (((Fin t → B) × (Fin (s - t - 1) → B)) ×
      ((Fin t → B) × (Fin (s - t - 1) → B))) :=
    Finset.univ.filter fun pq =>
      ∀ j ∈ Finset.Icc h k,
        (∑ i : Fin t, ((pq.1.1 i : ℕ) ^ j)) + (∑ i : Fin (s - t - 1), ((pq.1.2 i : ℕ) ^ j)) =
        (∑ i : Fin t, ((pq.2.1 i : ℕ) ^ j)) + (∑ i : Fin (s - t - 1), ((pq.2.2 i : ℕ) ^ j))
  have hS_card : S.card = VKIncompleteCount (s - 1) k h B :=
    splitSolFinset_card hts B
  have hL_le : ∀ g : ℕ,
      (VKCase3L k h t s g B : ℝ) ≤
        ∑ pq ∈ S, (if VKJac41 h k t (fun i => (pq.1.1 i : ℕ)) ≠ 0 ∧
            (g : ℤ) ∣ VKJac41 h k t (fun i => (pq.1.1 i : ℕ)) then (1 : ℝ) else 0) := by
    intro g
    have hnat : VKCase3L k h t s g B ≤
        (S.filter fun pq =>
          VKJac41 h k t (fun i => (pq.1.1 i : ℕ)) ≠ 0 ∧
          (g : ℤ) ∣ VKJac41 h k t (fun i => (pq.1.1 i : ℕ))).card := by
      unfold VKCase3L
      rw [Fintype.card_subtype]
      apply Finset.card_le_card
      intro pq hpq
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hpq ⊢
      exact ⟨hpq.2.2.2.2, hpq.1, hpq.2.1⟩
    calc
      (VKCase3L k h t s g B : ℝ)
          ≤ ((S.filter fun pq =>
              VKJac41 h k t (fun i => (pq.1.1 i : ℕ)) ≠ 0 ∧
              (g : ℤ) ∣ VKJac41 h k t (fun i => (pq.1.1 i : ℕ))).card : ℝ) := by
            exact_mod_cast hnat
      _ = ∑ pq ∈ S, (if VKJac41 h k t (fun i => (pq.1.1 i : ℕ)) ≠ 0 ∧
            (g : ℤ) ∣ VKJac41 h k t (fun i => (pq.1.1 i : ℕ)) then (1 : ℝ) else 0) := by
            rw [Finset.sum_boole]
  calc
    (∑ g ∈ gset, (VKCase3L k h t s g B : ℝ))
        ≤ ∑ g ∈ gset, ∑ pq ∈ S,
            (if VKJac41 h k t (fun i => (pq.1.1 i : ℕ)) ≠ 0 ∧
              (g : ℤ) ∣ VKJac41 h k t (fun i => (pq.1.1 i : ℕ)) then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun g _ => hL_le g
    _ = ∑ pq ∈ S, ∑ g ∈ gset,
            (if VKJac41 h k t (fun i => (pq.1.1 i : ℕ)) ≠ 0 ∧
              (g : ℤ) ∣ VKJac41 h k t (fun i => (pq.1.1 i : ℕ)) then (1 : ℝ) else 0) :=
          Finset.sum_comm
    _ ≤ ∑ _pq ∈ S, N := by
          apply Finset.sum_le_sum
          intro pq _
          by_cases hJ : VKJac41 h k t (fun i => (pq.1.1 i : ℕ)) ≠ 0
          · have heq :
                (∑ g ∈ gset,
                  (if VKJac41 h k t (fun i => (pq.1.1 i : ℕ)) ≠ 0 ∧
                    (g : ℤ) ∣ VKJac41 h k t (fun i => (pq.1.1 i : ℕ)) then (1 : ℝ) else 0)) =
                ((gset.filter fun (g : ℕ) =>
                  (g : ℤ) ∣ VKJac41 h k t (fun i => (pq.1.1 i : ℕ))).card : ℝ) := by
              rw [← Finset.sum_boole]
              apply Finset.sum_congr rfl
              intro g _
              simp [hJ]
            rw [heq]
            exact hbound pq.1.1 hJ
          · have hzero :
                (∑ g ∈ gset,
                  (if VKJac41 h k t (fun i => (pq.1.1 i : ℕ)) ≠ 0 ∧
                    (g : ℤ) ∣ VKJac41 h k t (fun i => (pq.1.1 i : ℕ)) then (1 : ℝ) else 0)) = 0 := by
              apply Finset.sum_eq_zero
              intro g _
              simp [hJ]
            rw [hzero]
            exact hN
    _ = (S.card : ℝ) * N := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((VKIncompleteCount (s - 1) k h B : ℕ) : ℝ) * N := by
          rw [hS_card]

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
