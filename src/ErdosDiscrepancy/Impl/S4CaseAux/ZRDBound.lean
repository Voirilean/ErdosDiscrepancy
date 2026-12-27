import ErdosDiscrepancy.Impl.S4CaseAux.Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.CountingToolsAux.ZRD

noncomputable section

open scoped BigOperators Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-! # Ford Lemma 4.1 (`S₄` case): ZRD reduction for `W(q)`

Implements Ford's Proposition ZRD step (Proc. London Math. Soc. (3) 85 (2002), p. 35;
`docs/shared/notes/M02D6C2A1CBD-split-plan.md` §2.3 step 3):
for every `q ≥ 1`,
`W(q) ≤ |C(P, R)|^t * max_m B(m) * J_{s-t, k, h}(C(P/q, R))`.
-/

/-- ZRD reduction bound for the weighted count `W(q)` (Ford p. 35). -/
theorem vk_lemma41_s4_zrd : VKLemma41S4ZRDStatement := by
  intro k h t s r η P R hyp q hq
  rcases hyp with ⟨hh8, hhk, htk, _, _, _, _, _, _, _⟩
  let B_P := VKSmoothSet P R
  let B_q := VKSmoothSet (P / (q : ℝ)) R
  let α := Fin (s - t) → B_q
  let f : Fin t → α → ℤ := fun j u => ∑ i : Fin (s - t), ((u i : ℕ) : ℤ) ^ (h + (j : ℕ))
  let GoodPair : (Fin t → B_P) → (Fin t → B_P) → Prop := fun y x =>
    Nat.Coprime q (VKJac41 h k t (fun a => (x a : ℕ))).natAbs ∧
    ∀ j : Fin t,
      (∑ a : Fin t, ((x a : ℕ) ^ (h + (j : ℕ)))) ≡
        (∑ a : Fin t, ((y a : ℕ) ^ (h + (j : ℕ)))) [MOD q ^ (h + (j : ℕ))]
  let w : (Fin t → B_P) → (Fin t → B_P) → Fin t → ℤ := fun y x j =>
    ((∑ a : Fin t, ((y a : ℕ) : ℤ) ^ (h + (j : ℕ))) -
      (∑ a : Fin t, ((x a : ℕ) : ℤ) ^ (h + (j : ℕ)))) / ((q ^ (h + (j : ℕ)) : ℕ) : ℤ)
  -- Step 1: Embed valid weighted tuples into the fibered sigma type over (y, x)
  let toFiber : { τ : VKWTuple t s P R q // τ.OK k h } →
      Σ (y : Fin t → B_P), Σ (x : { x : Fin t → B_P // GoodPair y x }),
        { uv : α × α // uv.1 ∈ (Finset.univ : Finset α) ∧ uv.2 ∈ (Finset.univ : Finset α) ∧
          ∀ j : Fin t, f j uv.1 - f j uv.2 = w y x.1 j } := fun τ =>
    have hgood : GoodPair τ.1.y τ.1.x := by
      refine ⟨τ.2.1, fun j => ?_⟩
      have hj : h + (j : ℕ) ∈ Finset.Icc h k := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have heq := τ.2.2.2 (h + (j : ℕ)) hj
      change (∑ a : Fin t, (τ.1.x a : ℕ) ^ (h + (j : ℕ))) % q ^ (h + (j : ℕ)) =
        (∑ a : Fin t, (τ.1.y a : ℕ) ^ (h + (j : ℕ))) % q ^ (h + (j : ℕ))
      have h1 : (∑ a : Fin t, (τ.1.x a : ℕ) ^ (h + (j : ℕ)) +
          q ^ (h + (j : ℕ)) * ∑ i : Fin (s - t), (τ.1.u i : ℕ) ^ (h + (j : ℕ))) %
          q ^ (h + (j : ℕ)) =
          (∑ a : Fin t, (τ.1.x a : ℕ) ^ (h + (j : ℕ))) % q ^ (h + (j : ℕ)) :=
        Nat.add_mul_mod_self_left _ _ _
      have h2 : (∑ a : Fin t, (τ.1.y a : ℕ) ^ (h + (j : ℕ)) +
          q ^ (h + (j : ℕ)) * ∑ i : Fin (s - t), (τ.1.v i : ℕ) ^ (h + (j : ℕ))) %
          q ^ (h + (j : ℕ)) =
          (∑ a : Fin t, (τ.1.y a : ℕ) ^ (h + (j : ℕ))) % q ^ (h + (j : ℕ)) :=
        Nat.add_mul_mod_self_left _ _ _
      rw [← h1, ← h2, heq]
    ⟨τ.1.y, ⟨τ.1.x, hgood⟩, ⟨(τ.1.u, τ.1.v), Finset.mem_univ _, Finset.mem_univ _, by
      intro j
      have hj : h + (j : ℕ) ∈ Finset.Icc h k := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have heq_nat := τ.2.2.2 (h + (j : ℕ)) hj
      have heq_int :
          (∑ a : Fin t, ((τ.1.x a : ℕ) : ℤ) ^ (h + (j : ℕ))) +
            ((q ^ (h + (j : ℕ)) : ℕ) : ℤ) * (∑ i : Fin (s - t), ((τ.1.u i : ℕ) : ℤ) ^ (h + (j : ℕ))) =
          (∑ a : Fin t, ((τ.1.y a : ℕ) : ℤ) ^ (h + (j : ℕ))) +
            ((q ^ (h + (j : ℕ)) : ℕ) : ℤ) * (∑ i : Fin (s - t), ((τ.1.v i : ℕ) : ℤ) ^ (h + (j : ℕ))) := by
        exact_mod_cast heq_nat
      have hmul : ((q ^ (h + (j : ℕ)) : ℕ) : ℤ) * (f j τ.1.u - f j τ.1.v) =
          (∑ a : Fin t, ((τ.1.y a : ℕ) : ℤ) ^ (h + (j : ℕ))) -
            (∑ a : Fin t, ((τ.1.x a : ℕ) : ℤ) ^ (h + (j : ℕ))) := by
        dsimp only [f]
        linarith
      have hqne : ((q ^ (h + (j : ℕ)) : ℕ) : ℤ) ≠ 0 := by
        exact_mod_cast (pow_pos (by omega : 0 < q) (h + (j : ℕ))).ne'
      dsimp only [w]
      rw [← hmul, Int.mul_ediv_cancel_left _ hqne]⟩⟩
  have htoFiber_inj : Function.Injective toFiber := by
    intro τ₁ τ₂ hEq
    rcases τ₁ with ⟨⟨x1, y1, u1, v1⟩, ok1⟩
    rcases τ₂ with ⟨⟨x2, y2, u2, v2⟩, ok2⟩
    dsimp only [toFiber] at hEq
    have hy : y1 = y2 := congrArg Sigma.fst hEq
    subst hy
    have h1 := eq_of_heq (Sigma.ext_iff.mp hEq).2
    have hx : x1 = x2 := congrArg (fun z => z.1.1) h1
    subst hx
    have h2 := eq_of_heq (Sigma.ext_iff.mp h1).2
    have huv : (u1, v1) = (u2, v2) := congrArg Subtype.val h2
    rcases Prod.mk.inj huv with ⟨rfl, rfl⟩
    rfl
  -- Step 2: Bound each (y, x)-fiber by VKIncompleteCount (s - t) k h B_q via vk_zrd
  have hfib_le : ∀ (y : Fin t → B_P) (x : { x : Fin t → B_P // GoodPair y x }),
      Fintype.card { uv : α × α // uv.1 ∈ (Finset.univ : Finset α) ∧
          uv.2 ∈ (Finset.univ : Finset α) ∧ ∀ j : Fin t, f j uv.1 - f j uv.2 = w y x.1 j } ≤
        VKIncompleteCount (s - t) k h B_q := by
    intro y x
    have hzrd := vk_zrd t α f (Finset.univ : Finset α) (w y x.1)
    refine le_trans hzrd ?_
    unfold VKIncompleteCount
    refine le_of_eq (Fintype.card_congr (Equiv.subtypeEquivRight ?_))
    intro uv
    simp only [Finset.mem_univ, true_and, f]
    constructor
    · intro h0 j hj
      rw [Finset.mem_Icc] at hj
      let j' : Fin t := ⟨j - h, by omega⟩
      have hj_eq : h + (j' : ℕ) = j := by dsimp [j']; omega
      have hsub := h0 j'
      rw [hj_eq, sub_eq_zero] at hsub
      exact_mod_cast hsub
    · intro heq j
      have hj : h + (j : ℕ) ∈ Finset.Icc h k := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [sub_eq_zero]
      exact_mod_cast heq (h + (j : ℕ)) hj
  -- Step 3: Bound the number of x for each fixed y by VKModMaxB k h t P q
  have hx_le : ∀ y : Fin t → B_P,
      Fintype.card { x : Fin t → B_P // GoodPair y x } ≤ VKModMaxB k h t P q := by
    intro y
    let m : Fin t → ℕ := fun j => ∑ a : Fin t, ((y a : ℕ) ^ (h + (j : ℕ)))
    refine le_trans ?_ (VKModCountB_le_VKModMaxB htk hq m)
    unfold VKModCountB
    let emb : { x : Fin t → B_P // GoodPair y x } →
        { x : Fin t → Finset.Icc 1 ⌊P⌋₊ //
          Nat.Coprime q (VKJac41 h k t (fun i => (x i : ℕ))).natAbs ∧
          ∀ j : Fin t, (∑ i : Fin t, ((x i : ℕ) ^ (h + (j : ℕ)))) ≡ m j [MOD q ^ (h + (j : ℕ))] } :=
      fun x =>
        ⟨fun a =>
          let hm := (mem_VKSmoothSet P R (x.1 a : ℕ)).mp (x.1 a).2
          ⟨(x.1 a : ℕ), Finset.mem_Icc.mpr ⟨hm.1, hm.2.1⟩⟩,
          x.2⟩
    have hemb_inj : Function.Injective emb := by
      intro x₁ x₂ hEq
      apply Subtype.ext
      funext a
      apply Subtype.ext
      have := congrArg Subtype.val (congrFun (congrArg Subtype.val hEq) a)
      exact this
    exact Fintype.card_le_of_injective emb hemb_inj
  -- Step 4: Assemble via Fintype.card_sigma
  calc VKLemma41W k h t s P R q
      ≤ Fintype.card (Σ (y : Fin t → B_P), Σ (x : { x : Fin t → B_P // GoodPair y x }),
          { uv : α × α // uv.1 ∈ (Finset.univ : Finset α) ∧ uv.2 ∈ (Finset.univ : Finset α) ∧
            ∀ j : Fin t, f j uv.1 - f j uv.2 = w y x.1 j }) :=
        Fintype.card_le_of_injective toFiber htoFiber_inj
    _ = ∑ y : Fin t → B_P, ∑ x : { x : Fin t → B_P // GoodPair y x },
          Fintype.card { uv : α × α // uv.1 ∈ (Finset.univ : Finset α) ∧
            uv.2 ∈ (Finset.univ : Finset α) ∧ ∀ j : Fin t, f j uv.1 - f j uv.2 = w y x.1 j } := by
        simp only [Fintype.card_sigma]
    _ ≤ ∑ y : Fin t → B_P, ∑ _x : { x : Fin t → B_P // GoodPair y x },
          VKIncompleteCount (s - t) k h B_q := by
        refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun x _ => hfib_le y x
    _ = ∑ y : Fin t → B_P,
          Fintype.card { x : Fin t → B_P // GoodPair y x } * VKIncompleteCount (s - t) k h B_q := by
        simp [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ _y : Fin t → B_P, VKModMaxB k h t P q * VKIncompleteCount (s - t) k h B_q := by
        refine Finset.sum_le_sum fun y _ => Nat.mul_le_mul_right _ (hx_le y)
    _ = B_P.card ^ t * VKModMaxB k h t P q * VKIncompleteCount (s - t) k h B_q := by
        simp [Finset.sum_const, smul_eq_mul, Fintype.card_fun, mul_assoc]

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
