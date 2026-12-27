import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.Lemma41Statement
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.Lemma41Aux.SmallVarAux.Fourier

noncomputable section

open scoped BigOperators Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

namespace SmallVarCountingAux

/-! ### Generic manipulations of `VKSolAux` -/

lemma VKSolAux_eq_filter (s k h : ℕ) (B : Finset ℕ)
    (p : (Fin s → ℕ) → (Fin s → ℕ) → Prop) :
    VKSolAux s k h B p =
      (Finset.univ.filter (fun xy : (Fin s → B) × (Fin s → B) =>
        (∀ j ∈ Finset.Icc h k, ∑ i : Fin s, ((xy.1 i : ℕ) ^ j) = ∑ i : Fin s, ((xy.2 i : ℕ) ^ j)) ∧
        p (fun i => (xy.1 i : ℕ)) (fun i => (xy.2 i : ℕ)))).card := by
  classical
  unfold VKSolAux
  rw [Fintype.card_subtype]

lemma VKSolAux_mono {s k h : ℕ} {B : Finset ℕ}
    {p q : (Fin s → ℕ) → (Fin s → ℕ) → Prop} (hpq : ∀ x y, p x y → q x y) :
    VKSolAux s k h B p ≤ VKSolAux s k h B q := by
  classical
  rw [VKSolAux_eq_filter, VKSolAux_eq_filter]
  apply Finset.card_le_card
  intro xy hxy
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy ⊢
  exact ⟨hxy.1, hpq (fun i => (xy.1 i : ℕ)) (fun i => (xy.2 i : ℕ)) hxy.2⟩

lemma VKSolAux_le_sum {s k h : ℕ} {B : Finset ℕ} {ι : Type*} [Fintype ι]
    (p : (Fin s → ℕ) → (Fin s → ℕ) → Prop)
    (q : ι → (Fin s → ℕ) → (Fin s → ℕ) → Prop)
    (hpq : ∀ x y, p x y → ∃ i, q i x y) :
    VKSolAux s k h B p ≤ ∑ i : ι, VKSolAux s k h B (q i) := by
  classical
  simp only [VKSolAux_eq_filter]
  have hsub : (Finset.univ.filter (fun xy : (Fin s → B) × (Fin s → B) =>
        (∀ j ∈ Finset.Icc h k, ∑ i : Fin s, ((xy.1 i : ℕ) ^ j) = ∑ i : Fin s, ((xy.2 i : ℕ) ^ j)) ∧
        p (fun i => (xy.1 i : ℕ)) (fun i => (xy.2 i : ℕ)))) ⊆
      (Finset.univ : Finset ι).biUnion (fun i =>
        Finset.univ.filter (fun xy : (Fin s → B) × (Fin s → B) =>
          (∀ j ∈ Finset.Icc h k, ∑ l : Fin s, ((xy.1 l : ℕ) ^ j) = ∑ l : Fin s, ((xy.2 l : ℕ) ^ j)) ∧
          q i (fun l => (xy.1 l : ℕ)) (fun l => (xy.2 l : ℕ)))) := by
    intro xy hxy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy
    obtain ⟨hsys, hp⟩ := hxy
    obtain ⟨i, hi⟩ := hpq (fun l => (xy.1 l : ℕ)) (fun l => (xy.2 l : ℕ)) hp
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hsys, hi⟩
  calc
    (Finset.univ.filter (fun xy : (Fin s → B) × (Fin s → B) =>
        (∀ j ∈ Finset.Icc h k, ∑ i : Fin s, ((xy.1 i : ℕ) ^ j) = ∑ i : Fin s, ((xy.2 i : ℕ) ^ j)) ∧
        p (fun i => (xy.1 i : ℕ)) (fun i => (xy.2 i : ℕ)))).card
      ≤ ((Finset.univ : Finset ι).biUnion (fun i =>
          Finset.univ.filter (fun xy : (Fin s → B) × (Fin s → B) =>
            (∀ j ∈ Finset.Icc h k, ∑ l : Fin s, ((xy.1 l : ℕ) ^ j) = ∑ l : Fin s, ((xy.2 l : ℕ) ^ j)) ∧
            q i (fun l => (xy.1 l : ℕ)) (fun l => (xy.2 l : ℕ))))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ i : ι, (Finset.univ.filter (fun xy : (Fin s → B) × (Fin s → B) =>
          (∀ j ∈ Finset.Icc h k, ∑ l : Fin s, ((xy.1 l : ℕ) ^ j) = ∑ l : Fin s, ((xy.2 l : ℕ) ^ j)) ∧
          q i (fun l => (xy.1 l : ℕ)) (fun l => (xy.2 l : ℕ)))).card :=
        Finset.card_biUnion_le

/-! ### Permutation invariance of `VKSolAux` -/

lemma sum_perm_apply {s : ℕ} (σ : Equiv.Perm (Fin s)) {B : Finset ℕ}
    (x : Fin s → B) (j : ℕ) :
    ∑ i : Fin s, (((x (σ i)) : ℕ) ^ j) = ∑ i : Fin s, ((x i : ℕ) ^ j) := by
  exact Equiv.sum_comp σ (fun i => ((x i : ℕ) ^ j))

lemma VKSolAux_perm {s k h : ℕ} {B : Finset ℕ} (σ : Equiv.Perm (Fin s))
    (p q : (Fin s → ℕ) → (Fin s → ℕ) → Prop)
    (hpq : ∀ x y : Fin s → ℕ, q x y ↔ p (fun i => x (σ i)) (fun i => y (σ i))) :
    VKSolAux s k h B q = VKSolAux s k h B p := by
  classical
  have hsys : ∀ (x y : Fin s → B),
      (∀ j ∈ Finset.Icc h k, ∑ i : Fin s, ((x (σ i) : ℕ) ^ j) = ∑ i : Fin s, ((y (σ i) : ℕ) ^ j)) ↔
      (∀ j ∈ Finset.Icc h k, ∑ i : Fin s, ((x i : ℕ) ^ j) = ∑ i : Fin s, ((y i : ℕ) ^ j)) := by
    intro x y
    constructor <;> intro hh j hj
    · rw [← sum_perm_apply σ x j, ← sum_perm_apply σ y j]
      exact hh j hj
    · rw [sum_perm_apply σ x j, sum_perm_apply σ y j]
      exact hh j hj
  let e : ((Fin s → B) × (Fin s → B)) ≃ ((Fin s → B) × (Fin s → B)) :=
    { toFun := fun xy => (fun i => xy.1 (σ i), fun i => xy.2 (σ i))
      invFun := fun xy => (fun i => xy.1 (σ.symm i), fun i => xy.2 (σ.symm i))
      left_inv := by
        intro xy
        ext i <;> simp
      right_inv := by
        intro xy
        ext i <;> simp }
  have hiff : ∀ xy : (Fin s → B) × (Fin s → B),
      ((∀ j ∈ Finset.Icc h k, ∑ i : Fin s, ((xy.1 i : ℕ) ^ j) = ∑ i : Fin s, ((xy.2 i : ℕ) ^ j)) ∧
        q (fun i => (xy.1 i : ℕ)) (fun i => (xy.2 i : ℕ))) ↔
      ((∀ j ∈ Finset.Icc h k, ∑ i : Fin s, ((e xy).1 i : ℕ) ^ j = ∑ i : Fin s, ((e xy).2 i : ℕ) ^ j) ∧
        p (fun i => ((e xy).1 i : ℕ)) (fun i => ((e xy).2 i : ℕ))) := by
    intro xy
    have hesys : e xy = (fun i => xy.1 (σ i), fun i => xy.2 (σ i)) := rfl
    rw [hesys]
    constructor
    · rintro ⟨hs, hq⟩
      exact ⟨(hsys xy.1 xy.2).2 hs, (hpq (fun i => (xy.1 i : ℕ)) (fun i => (xy.2 i : ℕ))).1 hq⟩
    · rintro ⟨hs, hp⟩
      exact ⟨(hsys xy.1 xy.2).1 hs, (hpq (fun i => (xy.1 i : ℕ)) (fun i => (xy.2 i : ℕ))).2 hp⟩
  unfold VKSolAux
  exact Fintype.card_congr (e.subtypeEquiv hiff)

/-! ### Moving coordinates to canonical positions -/

lemma exists_perm_coord {s : ℕ} (hs : 0 < s) (i : Fin s) :
    ∃ σ : Equiv.Perm (Fin s), σ ⟨0, hs⟩ = i := by
  by_cases h : i = ⟨0, hs⟩
  · exact ⟨Equiv.refl _, by simp [h]⟩
  · exact ⟨Equiv.swap ⟨0, hs⟩ i, Equiv.swap_apply_left _ _⟩

lemma VKSolAux_coord_le {s k h : ℕ} (hs : 0 < s) (B : Finset ℕ) (Q : ℝ) (i : Fin s) :
    VKSolAux s k h B (fun x y => (x i : ℝ) ≤ Q) =
      VKSolAux s k h B (fun x y => (x ⟨0, hs⟩ : ℝ) ≤ Q) := by
  obtain ⟨σ, hσ⟩ := exists_perm_coord hs i
  refine VKSolAux_perm σ _ _ ?_
  intro x y
  simp only [hσ]

lemma exists_perm_pair {s : ℕ} (h2 : 2 ≤ s) {i j : Fin s} (hij : (i : ℕ) < (j : ℕ)) :
    ∃ σ : Equiv.Perm (Fin s), σ ⟨0, by omega⟩ = i ∧ σ ⟨1, by omega⟩ = j := by
  set e0 : Fin s := ⟨0, by omega⟩
  set e1 : Fin s := ⟨1, by omega⟩
  have hne : i ≠ j := by intro h; rw [h] at hij; exact lt_irrefl _ hij
  refine ⟨Equiv.swap (Equiv.swap e0 i e1) j * Equiv.swap e0 i, ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    have hne1 : i ≠ Equiv.swap e0 i e1 := by
      by_cases hi : i = e1
      · rw [hi, Equiv.swap_apply_right]
        intro h
        have hv := congrArg Fin.val h
        simp [e0, e1] at hv
      · have hfix : Equiv.swap e0 i e1 = e1 := by
          refine Equiv.swap_apply_of_ne_of_ne ?_ ?_
          · intro h
            have hv := congrArg Fin.val h
            simp [e0, e1] at hv
          · intro h; exact hi h.symm
        rw [hfix]
        exact hi
    rw [Equiv.swap_apply_of_ne_of_ne hne1 hne]
  · rw [Equiv.Perm.mul_apply]
    exact Equiv.swap_apply_left _ _

lemma VKSolAux_pair_eq {s k h : ℕ} (B : Finset ℕ) (i₀ i₁ : Fin s) (hi : i₀ ≠ i₁)
    (i j : Fin s) (σ : Equiv.Perm (Fin s)) (hσ₀ : σ i₀ = i) (hσ₁ : σ i₁ = j) :
    VKSolAux s k h B (fun x y => x i = x j) =
      VKSolAux s k h B (fun x y => x i₀ = x i₁) := by
  refine VKSolAux_perm σ _ _ ?_
  intro x y
  simp only [hσ₀, hσ₁]

/-! ### Bijections between `cons`-form subtypes and `VKSolAux` -/

lemma sum_cons_apply (n : ℕ) {B : Finset ℕ} (w : B) (x' : Fin n → B) (j : ℕ) :
    (∑ i : Fin (n+1), (((Fin.cons (α := fun _ => B) w x' i : B)) : ℕ) ^ j) =
      (w : ℕ) ^ j + ∑ i : Fin n, ((x' i : B) : ℕ) ^ j := by
  rw [Fin.sum_univ_succ]
  simp [Fin.cons_zero, Fin.cons_succ]

def consFun (n k h : ℕ) (B A : Finset ℕ) (hA : ∀ w ∈ A, w ∈ B)
    (q : {q : A × ((Fin n → B) × (Fin (n+1) → B)) //
      ∀ j ∈ Finset.Icc h k,
        (q.1 : ℕ) ^ (j : ℕ) + ∑ i : Fin n, ((q.2.1 i : ℕ) ^ (j : ℕ)) =
          ∑ i : Fin (n+1), ((q.2.2 i : ℕ) ^ (j : ℕ))}) :
    {xy : (Fin (n+1) → B) × (Fin (n+1) → B) //
      (∀ j ∈ Finset.Icc h k, ∑ i : Fin (n+1), ((xy.1 i : ℕ) ^ j) = ∑ i : Fin (n+1), ((xy.2 i : ℕ) ^ j)) ∧
        (fun i => (xy.1 i : ℕ)) ⟨0, Nat.succ_pos n⟩ ∈ A} :=
  ⟨(Fin.cons (α := fun _ => B)
      ⟨((q.val.1 : A) : ℕ), hA q.val.1 q.val.1.2⟩ q.val.2.1, q.val.2.2), by
    refine ⟨?_, ?_⟩
    · intro j hj
      have hq := q.property j hj
      rw [sum_cons_apply (B := B) n ⟨((q.val.1 : A) : ℕ), hA q.val.1 q.val.1.2⟩ q.val.2.1 j]
      exact hq
    · simp only [Fin.cons_zero]
      exact q.val.1.2⟩

def consInvFun (n k h : ℕ) (B A : Finset ℕ) (hA : ∀ w ∈ A, w ∈ B)
    (xy : {xy : (Fin (n+1) → B) × (Fin (n+1) → B) //
      (∀ j ∈ Finset.Icc h k, ∑ i : Fin (n+1), ((xy.1 i : ℕ) ^ j) = ∑ i : Fin (n+1), ((xy.2 i : ℕ) ^ j)) ∧
        (fun i => (xy.1 i : ℕ)) ⟨0, Nat.succ_pos n⟩ ∈ A}) :
    {q : A × ((Fin n → B) × (Fin (n+1) → B)) //
      ∀ j ∈ Finset.Icc h k,
        (q.1 : ℕ) ^ (j : ℕ) + ∑ i : Fin n, ((q.2.1 i : ℕ) ^ (j : ℕ)) =
          ∑ i : Fin (n+1), ((q.2.2 i : ℕ) ^ (j : ℕ))} :=
  ⟨(⟨(xy.val.1 ⟨0, Nat.succ_pos n⟩ : ℕ), xy.property.2⟩, Fin.tail xy.val.1, xy.val.2), by
    intro j hj
    have hsys := xy.property.1 j hj
    have hcs : Fin.cons (α := fun _ => B)
        ⟨(xy.val.1 ⟨0, Nat.succ_pos n⟩ : ℕ), hA _ xy.property.2⟩ (Fin.tail xy.val.1) =
          xy.val.1 := by
      have h : (⟨(xy.val.1 ⟨0, Nat.succ_pos n⟩ : ℕ), hA _ xy.property.2⟩ : B) =
          xy.val.1 ⟨0, Nat.succ_pos n⟩ := Subtype.ext rfl
      rw [h]
      exact Fin.cons_self_tail (α := fun _ => B) xy.val.1
    rw [← hcs, sum_cons_apply (B := B) n
      ⟨(xy.val.1 ⟨0, Nat.succ_pos n⟩ : ℕ), hA _ xy.property.2⟩ (Fin.tail xy.val.1) j] at hsys
    exact hsys⟩

def consCardEquiv (n k h : ℕ) (B A : Finset ℕ) (hA : ∀ w ∈ A, w ∈ B) :
    {q : A × ((Fin n → B) × (Fin (n+1) → B)) //
      ∀ j ∈ Finset.Icc h k,
        (q.1 : ℕ) ^ (j : ℕ) + ∑ i : Fin n, ((q.2.1 i : ℕ) ^ (j : ℕ)) =
          ∑ i : Fin (n+1), ((q.2.2 i : ℕ) ^ (j : ℕ))} ≃
    {xy : (Fin (n+1) → B) × (Fin (n+1) → B) //
      (∀ j ∈ Finset.Icc h k, ∑ i : Fin (n+1), ((xy.1 i : ℕ) ^ j) = ∑ i : Fin (n+1), ((xy.2 i : ℕ) ^ j)) ∧
        (fun i => (xy.1 i : ℕ)) ⟨0, Nat.succ_pos n⟩ ∈ A} where
  toFun := consFun n k h B A hA
  invFun := consInvFun n k h B A hA
  left_inv q := by
    obtain ⟨⟨w, x', y⟩, hq⟩ := q
    rfl
  right_inv xy := by
    obtain ⟨⟨x, y⟩, hsys, hmem⟩ := xy
    apply Subtype.ext
    apply Prod.ext
    · show Fin.cons (α := fun _ => B)
          (⟨(x ⟨0, Nat.succ_pos n⟩ : ℕ), hA _ hmem⟩ : B) (Fin.tail x) = x
      have h : (⟨(x ⟨0, Nat.succ_pos n⟩ : ℕ), hA _ hmem⟩ : B) = x ⟨0, Nat.succ_pos n⟩ :=
        Subtype.ext rfl
      rw [h]
      exact Fin.cons_self_tail (α := fun _ => B) x
    · rfl

lemma card_TA_cons (n k h : ℕ) (B A : Finset ℕ) (hA : ∀ w ∈ A, w ∈ B) :
    Fintype.card {q : A × ((Fin n → B) × (Fin (n+1) → B)) //
      ∀ j ∈ Finset.Icc h k,
        (q.1 : ℕ) ^ (j : ℕ) + ∑ i : Fin n, ((q.2.1 i : ℕ) ^ (j : ℕ)) =
          ∑ i : Fin (n+1), ((q.2.2 i : ℕ) ^ (j : ℕ))} =
    VKSolAux (n+1) k h B (fun x y => (x (0 : Fin (n+1)) : ℕ) ∈ A) := by
  rw [Fintype.card_congr (consCardEquiv n k h B A hA)]
  unfold VKSolAux
  refine @Fintype.card_congr _ _ ?_ ?_ (Equiv.refl _)

lemma sum_cons_cons_apply (n : ℕ) {B : Finset ℕ} (w : B) (x'' : Fin n → B) (j : ℕ) :
    (∑ i : Fin (n+2), (((Fin.cons (α := fun _ => B) w
        (Fin.cons (α := fun _ => B) w x'') i : B)) : ℕ) ^ j) =
      2 * (w : ℕ) ^ j + ∑ i : Fin n, ((x'' i : B) : ℕ) ^ j := by
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  ring

def eqFun (n k h : ℕ) (B : Finset ℕ)
    (q : {q : B × ((Fin n → B) × (Fin (n+2) → B)) //
      ∀ j ∈ Finset.Icc h k,
        2 * (q.1 : ℕ) ^ (j : ℕ) + ∑ i : Fin n, ((q.2.1 i : ℕ) ^ (j : ℕ)) =
          ∑ i : Fin (n+2), ((q.2.2 i : ℕ) ^ (j : ℕ))}) :
    {xy : (Fin (n+2) → B) × (Fin (n+2) → B) //
      (∀ j ∈ Finset.Icc h k, ∑ i : Fin (n+2), ((xy.1 i : ℕ) ^ j) = ∑ i : Fin (n+2), ((xy.2 i : ℕ) ^ j)) ∧
        (xy.1 (0 : Fin (n+2)) : ℕ) = (xy.1 (1 : Fin (n+2)) : ℕ)} :=
  ⟨(Fin.cons (α := fun _ => B) q.val.1 (Fin.cons (α := fun _ => B) q.val.1 q.val.2.1), q.val.2.2), by
    refine ⟨?_, ?_⟩
    · intro j hj
      have hq := q.property j hj
      rw [sum_cons_cons_apply (B := B) n q.val.1 q.val.2.1 j]
      exact hq
    · rw [show (1 : Fin (n+2)) = (0 : Fin (n+1)).succ from rfl]
      simp only [Fin.cons_zero, Fin.cons_succ]⟩

def eqInvFun (n k h : ℕ) (B : Finset ℕ)
    (xy : {xy : (Fin (n+2) → B) × (Fin (n+2) → B) //
      (∀ j ∈ Finset.Icc h k, ∑ i : Fin (n+2), ((xy.1 i : ℕ) ^ j) = ∑ i : Fin (n+2), ((xy.2 i : ℕ) ^ j)) ∧
        (xy.1 (0 : Fin (n+2)) : ℕ) = (xy.1 (1 : Fin (n+2)) : ℕ)}) :
    {q : B × ((Fin n → B) × (Fin (n+2) → B)) //
      ∀ j ∈ Finset.Icc h k,
        2 * (q.1 : ℕ) ^ (j : ℕ) + ∑ i : Fin n, ((q.2.1 i : ℕ) ^ (j : ℕ)) =
          ∑ i : Fin (n+2), ((q.2.2 i : ℕ) ^ (j : ℕ))} :=
  ⟨(xy.val.1 (0 : Fin (n+2)), Fin.tail (Fin.tail xy.val.1), xy.val.2), by
    intro j hj
    have hsys := xy.property.1 j hj
    have ht : Fin.tail xy.val.1 (0 : Fin (n+1)) = xy.val.1 (0 : Fin (n+2)) := by
      apply Subtype.ext
      show ((Fin.tail xy.val.1 (0 : Fin (n+1)) : B) : ℕ) = ((xy.val.1 (0 : Fin (n+2)) : B) : ℕ)
      rw [show ((Fin.tail xy.val.1 (0 : Fin (n+1)) : B) : ℕ) = ((xy.val.1 (1 : Fin (n+2)) : B) : ℕ) from by simp [Fin.tail]]
      exact xy.property.2.symm
    have h1 : Fin.cons (α := fun _ => B) (xy.val.1 (0 : Fin (n+2)))
        (Fin.cons (α := fun _ => B) (xy.val.1 (0 : Fin (n+2)))
          (Fin.tail (Fin.tail xy.val.1))) = xy.val.1 := by
      have h : Fin.cons (α := fun _ => B) (xy.val.1 (0 : Fin (n+2)))
          (Fin.tail (Fin.tail xy.val.1)) = Fin.tail xy.val.1 := by
        have hh := Fin.cons_self_tail (α := fun _ => B) (Fin.tail xy.val.1)
        rwa [ht] at hh
      have h2 : Fin.cons (α := fun _ => B) (xy.val.1 (0 : Fin (n+2)))
          (Fin.tail xy.val.1) = xy.val.1 := Fin.cons_self_tail (α := fun _ => B) xy.val.1
      rw [h, h2]
    rw [← h1, sum_cons_cons_apply (B := B) n (xy.val.1 (0 : Fin (n+2)))
      (Fin.tail (Fin.tail xy.val.1)) j] at hsys
    exact hsys⟩

def eqCardEquiv (n k h : ℕ) (B : Finset ℕ) :
    {q : B × ((Fin n → B) × (Fin (n+2) → B)) //
      ∀ j ∈ Finset.Icc h k,
        2 * (q.1 : ℕ) ^ (j : ℕ) + ∑ i : Fin n, ((q.2.1 i : ℕ) ^ (j : ℕ)) =
          ∑ i : Fin (n+2), ((q.2.2 i : ℕ) ^ (j : ℕ))} ≃
    {xy : (Fin (n+2) → B) × (Fin (n+2) → B) //
      (∀ j ∈ Finset.Icc h k, ∑ i : Fin (n+2), ((xy.1 i : ℕ) ^ j) = ∑ i : Fin (n+2), ((xy.2 i : ℕ) ^ j)) ∧
        (xy.1 (0 : Fin (n+2)) : ℕ) = (xy.1 (1 : Fin (n+2)) : ℕ)} where
  toFun := eqFun n k h B
  invFun := eqInvFun n k h B
  left_inv q := by
    obtain ⟨⟨w, x'', y⟩, hq⟩ := q
    rfl
  right_inv xy := by
    obtain ⟨⟨x, y⟩, hsys, heq⟩ := xy
    apply Subtype.ext
    apply Prod.ext
    · show Fin.cons (α := fun _ => B) (x (0 : Fin (n+2)))
          (Fin.cons (α := fun _ => B) (x (0 : Fin (n+2)))
            (Fin.tail (Fin.tail x))) = x
      have ht : Fin.tail x (0 : Fin (n+1)) = x (0 : Fin (n+2)) := by
        apply Subtype.ext
        show ((Fin.tail x (0 : Fin (n+1)) : B) : ℕ) = ((x (0 : Fin (n+2)) : B) : ℕ)
        rw [show ((Fin.tail x (0 : Fin (n+1)) : B) : ℕ) = ((x (1 : Fin (n+2)) : B) : ℕ) from by simp [Fin.tail]]
        exact heq.symm
      have h1 : Fin.cons (α := fun _ => B) (x (0 : Fin (n+2)))
          (Fin.cons (α := fun _ => B) (x (0 : Fin (n+2)))
            (Fin.tail (Fin.tail x))) = x := by
        have h : Fin.cons (α := fun _ => B) (x (0 : Fin (n+2)))
            (Fin.tail (Fin.tail x)) = Fin.tail x := by
          have hh := Fin.cons_self_tail (α := fun _ => B) (Fin.tail x)
          rwa [ht] at hh
        have h2 : Fin.cons (α := fun _ => B) (x (0 : Fin (n+2)))
            (Fin.tail x) = x := Fin.cons_self_tail (α := fun _ => B) x
        rw [h, h2]
      exact h1
    · rfl

lemma card_TEq_cons (n k h : ℕ) (B : Finset ℕ) :
    Fintype.card {q : B × ((Fin n → B) × (Fin (n+2) → B)) //
      ∀ j ∈ Finset.Icc h k,
        2 * (q.1 : ℕ) ^ (j : ℕ) + ∑ i : Fin n, ((q.2.1 i : ℕ) ^ (j : ℕ)) =
          ∑ i : Fin (n+2), ((q.2.2 i : ℕ) ^ (j : ℕ))} =
    VKSolAux (n+2) k h B (fun x y => x (0 : Fin (n+2)) = x (1 : Fin (n+2))) := by
  rw [Fintype.card_congr (eqCardEquiv n k h B)]
  unfold VKSolAux
  refine @Fintype.card_congr _ _ ?_ ?_ (Equiv.refl _)

end SmallVarCountingAux

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
