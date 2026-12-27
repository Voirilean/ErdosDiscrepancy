import ErdosDiscrepancy.Impl.CaseS3Aux.CaseS3Aux.Defs

noncomputable section

open scoped BigOperators Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-! # Ford Lemma 4.1 (`S₃` case): convolution, Young, and Cauchy–Schwarz bound for `N₂`

We prove `vk_case3_N2_le`:
`N₂ ≤ (∑_{g ∈ Gset} #_g²) * (∑_{g ∈ Gset} L_g)`.

The proof is completely elementary (no Fourier analysis):
1. Express `N₂ = ∑_{v ∈ S_V} a(v)²` by grouping valid parametrized tuples `(g, X, u, d, w)`
   according to their power-sum vector `v : Finset.Icc h k → ℤ`.
2. Decompose `a(v) = ∑_{g ∈ Gset} c_g(v)` where `c_g(v) = ∑_{dw ∈ DW_g} F_g(v - φ(dw))`.
3. By Cauchy–Schwarz on `dw ∈ DW_g` and translation invariance of `v ↦ v - φ(dw)`,
   `∑_{v ∈ S_V} c_g(v)² ≤ #_g² · L_g`.
4. By discrete Minkowski (`∑_v (∑_g c_g(v))² ≤ (∑_g √(∑_v c_g(v)²))²`) and Cauchy–Schwarz
   over `g ∈ Gset`, `N₂ ≤ (∑_g #_g²) · (∑_g L_g)`.
-/

/-- Generic fiber-square identity: the number of pairs `(p, q)` in a finite type satisfying
`pred p ∧ pred q ∧ f p = f q` equals `∑ v ∈ S, (#{p : pred p ∧ f p = v})²` whenever `S`
contains the image of `f`. -/
private theorem card_pairs_eq_sum_sq {α β : Type*} [Fintype α] [DecidableEq β]
    (pred : α → Prop) (f : α → β) (S : Finset β) (hS : ∀ a : α, f a ∈ S) :
    Fintype.card { pq : α × α // pred pq.1 ∧ pred pq.2 ∧ f pq.1 = f pq.2 } =
      ∑ v ∈ S, (Finset.univ.filter fun a : α => pred a ∧ f a = v).card ^ 2 := by
  classical
  have h1 : Fintype.card { pq : α × α // pred pq.1 ∧ pred pq.2 ∧ f pq.1 = f pq.2 } =
      (Finset.univ.filter fun pq : α × α => pred pq.1 ∧ pred pq.2 ∧ f pq.1 = f pq.2).card :=
    Fintype.card_subtype _
  rw [h1]
  have hpart : (Finset.univ.filter fun pq : α × α => pred pq.1 ∧ pred pq.2 ∧ f pq.1 = f pq.2) =
      S.biUnion fun v =>
        (Finset.univ.filter fun a : α => pred a ∧ f a = v) ×ˢ
          (Finset.univ.filter fun b : α => pred b ∧ f b = v) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_product]
    constructor
    · rintro ⟨ha, hb, hab⟩
      exact ⟨f a, hS a, ⟨ha, rfl⟩, ⟨hb, hab.symm⟩⟩
    · rintro ⟨v, _, ⟨ha, hva⟩, ⟨hb, hvb⟩⟩
      exact ⟨ha, hb, hva.trans hvb.symm⟩
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.card_product, sq]
  · intro v₁ _ v₂ _ hne
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ h₁ h₂
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    exact hne (h₁.1.2.symm.trans h₂.1.2)

/-- Discrete `ℓ²` triangle inequality (Minkowski) for nonnegative functions on `Finset`:
`∑_{v ∈ S} (∑_{g ∈ G} c g v)² ≤ (∑_{g ∈ G} √(∑_{v ∈ S} (c g v)²))²`. -/
private theorem sum_sq_sum_le_sq_sum_sqrt {ι κ : Type*} (S : Finset ι) (G : Finset κ)
    (c : κ → ι → ℝ) (hc : ∀ g ∈ G, ∀ v ∈ S, 0 ≤ c g v) :
    ∑ v ∈ S, (∑ g ∈ G, c g v) ^ 2 ≤
      (∑ g ∈ G, Real.sqrt (∑ v ∈ S, (c g v) ^ 2)) ^ 2 := by
  have hexp : ∑ v ∈ S, (∑ g ∈ G, c g v) ^ 2 =
      ∑ g₁ ∈ G, ∑ g₂ ∈ G, ∑ v ∈ S, c g₁ v * c g₂ v := by
    simp_rw [sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g₁ _ => ?_
    rw [Finset.sum_comm]
  rw [hexp, sq, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun g₁ hg₁ => Finset.sum_le_sum fun g₂ hg₂ => ?_
  have hnn : 0 ≤ ∑ v ∈ S, c g₁ v * c g₂ v :=
    Finset.sum_nonneg fun v hv => mul_nonneg (hc g₁ hg₁ v hv) (hc g₂ hg₂ v hv)
  have hcs : (∑ v ∈ S, c g₁ v * c g₂ v) ^ 2 ≤
      (∑ v ∈ S, (c g₁ v) ^ 2) * (∑ v ∈ S, (c g₂ v) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq S (c g₁) (c g₂)
  have hs₁ : 0 ≤ ∑ v ∈ S, (c g₁ v) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs₂ : 0 ≤ ∑ v ∈ S, (c g₂ v) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc ∑ v ∈ S, c g₁ v * c g₂ v
      = Real.sqrt ((∑ v ∈ S, c g₁ v * c g₂ v) ^ 2) := (Real.sqrt_sq hnn).symm
    _ ≤ Real.sqrt ((∑ v ∈ S, (c g₁ v) ^ 2) * (∑ v ∈ S, (c g₂ v) ^ 2)) :=
        Real.sqrt_le_sqrt hcs
    _ = Real.sqrt (∑ v ∈ S, (c g₁ v) ^ 2) * Real.sqrt (∑ v ∈ S, (c g₂ v) ^ 2) :=
        Real.sqrt_mul hs₁ _

/-- Main convolution / Young / Cauchy–Schwarz bound for `N₂`. -/
theorem vk_case3_N2_le (k h t s r : ℕ) (P R : ℝ) (B : Finset ℕ) :
    (VKCase3N2 k h t s r P R B : ℝ) ≤
      (∑ g ∈ VKCase3Gset P R, ((VKCase3Num P R r g : ℕ) : ℝ) ^ 2) *
        ∑ g ∈ VKCase3Gset P R, (VKCase3L k h t s g B : ℝ) := by
  classical
  let V := { j : ℕ // j ∈ Finset.Icc h k } → ℤ
  let φParam : VKCase3ParamType t s r P R B → V :=
    fun p j => (VKCase3ParamPowSum p j.1 : ℤ)
  let φXu : (Fin t → B) × (Fin (s - t - 1) → B) → V :=
    fun xu j =>
      (((∑ i : Fin t, ((xu.1 i : ℕ) ^ j.1)) +
        (∑ i : Fin (s - t - 1), ((xu.2 i : ℕ) ^ j.1)) : ℕ) : ℤ)
  let φDW : ℕ × ℕ → V := fun dw j => (((dw.1 * dw.2) ^ j.1 : ℕ) : ℤ)
  let S_V : Finset V := Finset.univ.image φParam
  let S_Xu : Finset V := Finset.univ.image φXu
  -- Step 1: Express `N₂ = ∑ v ∈ S_V, a(v)²`
  let aNat : V → ℕ := fun v =>
    (Finset.univ.filter fun p : VKCase3ParamType t s r P R B =>
      VKCase3ParamPred k h t s r P R B p ∧ φParam p = v).card
  have hN2_eq : VKCase3N2 k h t s r P R B = ∑ v ∈ S_V, aNat v ^ 2 := by
    have hcard := card_pairs_eq_sum_sq (VKCase3ParamPred k h t s r P R B) φParam S_V
      (fun p => Finset.mem_image_of_mem φParam (Finset.mem_univ p))
    have hiff : ∀ pq : VKCase3ParamType t s r P R B × VKCase3ParamType t s r P R B,
        (VKCase3ParamPred k h t s r P R B pq.1 ∧
          VKCase3ParamPred k h t s r P R B pq.2 ∧
          ∀ j ∈ Finset.Icc h k, VKCase3ParamPowSum pq.1 j = VKCase3ParamPowSum pq.2 j) ↔
        (VKCase3ParamPred k h t s r P R B pq.1 ∧
          VKCase3ParamPred k h t s r P R B pq.2 ∧
          φParam pq.1 = φParam pq.2) := by
      intro pq
      refine and_congr_right fun _ => and_congr_right fun _ => ?_
      constructor
      · intro hEq; funext j; dsimp only [φParam]; exact_mod_cast hEq j.1 j.2
      · intro hEq j hj
        have h' := congrFun hEq ⟨j, hj⟩
        dsimp only [φParam] at h'
        exact_mod_cast h'
    unfold VKCase3N2
    rw [← hcard]
    exact Fintype.card_congr (Equiv.subtypeEquivRight hiff)
  -- Step 2: Define `F g w` and express `L_g = ∑ w ∈ S_Xu, F g w ^ 2`
  let FNat : ℕ → V → ℕ := fun g w =>
    (Finset.univ.filter fun xu : (Fin t → B) × (Fin (s - t - 1) → B) =>
      (VKJac41 h k t (fun i => (xu.1 i : ℕ)) ≠ 0 ∧
        (g : ℤ) ∣ VKJac41 h k t (fun i => (xu.1 i : ℕ))) ∧
      φXu xu = w).card
  have hL_eq : ∀ g : ℕ, VKCase3L k h t s g B = ∑ w ∈ S_Xu, FNat g w ^ 2 := by
    intro g
    have hcard := card_pairs_eq_sum_sq
      (fun xu : (Fin t → B) × (Fin (s - t - 1) → B) =>
        VKJac41 h k t (fun i => (xu.1 i : ℕ)) ≠ 0 ∧
        (g : ℤ) ∣ VKJac41 h k t (fun i => (xu.1 i : ℕ)))
      φXu S_Xu (fun xu => Finset.mem_image_of_mem φXu (Finset.mem_univ xu))
    have hiff : ∀ pq : ((Fin t → B) × (Fin (s - t - 1) → B)) ×
          ((Fin t → B) × (Fin (s - t - 1) → B)),
        (VKJac41 h k t (fun i => (pq.1.1 i : ℕ)) ≠ 0 ∧
          (g : ℤ) ∣ VKJac41 h k t (fun i => (pq.1.1 i : ℕ)) ∧
          VKJac41 h k t (fun i => (pq.2.1 i : ℕ)) ≠ 0 ∧
          (g : ℤ) ∣ VKJac41 h k t (fun i => (pq.2.1 i : ℕ)) ∧
          ∀ j ∈ Finset.Icc h k,
            (∑ i : Fin t, ((pq.1.1 i : ℕ) ^ j)) +
              (∑ i : Fin (s - t - 1), ((pq.1.2 i : ℕ) ^ j)) =
            (∑ i : Fin t, ((pq.2.1 i : ℕ) ^ j)) +
              (∑ i : Fin (s - t - 1), ((pq.2.2 i : ℕ) ^ j))) ↔
        ((VKJac41 h k t (fun i => (pq.1.1 i : ℕ)) ≠ 0 ∧
            (g : ℤ) ∣ VKJac41 h k t (fun i => (pq.1.1 i : ℕ))) ∧
          (VKJac41 h k t (fun i => (pq.2.1 i : ℕ)) ≠ 0 ∧
            (g : ℤ) ∣ VKJac41 h k t (fun i => (pq.2.1 i : ℕ))) ∧
          φXu pq.1 = φXu pq.2) := by
      intro pq
      constructor
      · rintro ⟨h1, h2, h3, h4, h5⟩
        refine ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ?_⟩
        funext j; dsimp only [φXu]; exact_mod_cast h5 j.1 j.2
      · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩
        refine ⟨h1, h2, h3, h4, fun j hj => ?_⟩
        have h' := congrFun h5 ⟨j, hj⟩
        dsimp only [φXu] at h'
        exact_mod_cast h'
    unfold VKCase3L
    refine (Fintype.card_congr (Equiv.subtypeEquivRight hiff)).trans ?_
    convert hcard
  -- Step 3: Decompose `aNat v = ∑ g ∈ Gset, ∑ dw ∈ DW_g, FNat g (v - φDW dw)`
  have ha_eq : ∀ v : V,
      aNat v = ∑ g ∈ VKCase3Gset P R, ∑ dw ∈ VKCase3DWSet P R r g, FNat g (v - φDW dw) := by
    intro v
    have hcard_lhs : aNat v =
        Fintype.card { p : VKCase3ParamType t s r P R B //
          VKCase3ParamPred k h t s r P R B p ∧ φParam p = v } :=
      (Fintype.card_subtype _).symm
    have hcard_rhs : (∑ g ∈ VKCase3Gset P R, ∑ dw ∈ VKCase3DWSet P R r g, FNat g (v - φDW dw)) =
        Fintype.card (Σ g : VKCase3Gset P R, Σ dw : VKCase3DWSet P R r g.1,
          { xu : (Fin t → B) × (Fin (s - t - 1) → B) //
            (VKJac41 h k t (fun i => (xu.1 i : ℕ)) ≠ 0 ∧
              ((g : ℕ) : ℤ) ∣ VKJac41 h k t (fun i => (xu.1 i : ℕ))) ∧
            φXu xu = v - φDW dw.1 }) := by
      rw [Fintype.card_sigma, ← Finset.sum_coe_sort (VKCase3Gset P R)]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Fintype.card_sigma, ← Finset.sum_coe_sort (VKCase3DWSet P R r g.1)]
      refine Finset.sum_congr rfl fun dw _ => ?_
      exact (Fintype.card_subtype _).symm
    rw [hcard_lhs, hcard_rhs]
    refine Fintype.card_congr
      { toFun := fun ⟨⟨g, X, u, d, w⟩, hpred, hφ⟩ =>
          ⟨g, ⟨(d.1, w.1), by
            simp only [VKCase3DWSet, Finset.mem_filter, Finset.mem_product]
            exact ⟨⟨d.2, w.2⟩, hpred.2.2.1, hpred.2.2.2⟩⟩,
            ⟨(X, u), ⟨hpred.1, hpred.2.1⟩, by
              funext j
              have hj := congrFun hφ j
              simp only [φParam, VKCase3ParamPowSum, φXu, φDW] at hj ⊢
              rw [Pi.sub_apply]
              push_cast at hj ⊢
              linarith⟩⟩
        invFun := fun ⟨g, ⟨⟨d, w⟩, hdw⟩, ⟨⟨X, u⟩, ⟨hJ, hgJ⟩, hφ⟩⟩ =>
          ⟨(g, X, u, ⟨d, (Finset.mem_product.mp (Finset.mem_filter.mp hdw).1).1⟩,
            ⟨w, (Finset.mem_product.mp (Finset.mem_filter.mp hdw).1).2⟩),
            ⟨hJ, hgJ, (Finset.mem_filter.mp hdw).2.1, (Finset.mem_filter.mp hdw).2.2⟩, by
            funext j
            have hj := congrFun hφ j
            simp only [φParam, VKCase3ParamPowSum, φXu, φDW] at hj ⊢
            rw [Pi.sub_apply] at hj
            push_cast at hj ⊢
            linarith⟩
        left_inv := fun ⟨⟨g, X, u, d, w⟩, _, _⟩ => rfl
        right_inv := fun ⟨g, ⟨⟨d, w⟩, _⟩, ⟨⟨X, u⟩, ⟨_, _⟩, _⟩⟩ => rfl }
  -- Step 4: Young's inequality per `g` via Cauchy–Schwarz on `dw ∈ DW_g`
  let c : ℕ → V → ℝ := fun g v =>
    ∑ dw ∈ VKCase3DWSet P R r g, (FNat g (v - φDW dw) : ℝ)
  have hc_nn : ∀ g v, 0 ≤ c g v := fun g v =>
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hYoung : ∀ g : ℕ,
      ∑ v ∈ S_V, (c g v) ^ 2 ≤
        ((VKCase3Num P R r g : ℕ) : ℝ) ^ 2 * (VKCase3L k h t s g B : ℝ) := by
    intro g
    have h1 : ∀ v ∈ S_V,
        (c g v) ^ 2 ≤ ((VKCase3Num P R r g : ℕ) : ℝ) *
          ∑ dw ∈ VKCase3DWSet P R r g, (FNat g (v - φDW dw) : ℝ) ^ 2 := by
      intro v _
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (VKCase3DWSet P R r g)
        (fun _ => (1 : ℝ)) (fun dw => (FNat g (v - φDW dw) : ℝ))
      simpa [c, VKCase3Num] using hcs
    have h2 : ∑ v ∈ S_V, (c g v) ^ 2 ≤
        ((VKCase3Num P R r g : ℕ) : ℝ) *
          ∑ dw ∈ VKCase3DWSet P R r g, ∑ v ∈ S_V, (FNat g (v - φDW dw) : ℝ) ^ 2 := by
      calc ∑ v ∈ S_V, (c g v) ^ 2
          ≤ ∑ v ∈ S_V, ((VKCase3Num P R r g : ℕ) : ℝ) *
              ∑ dw ∈ VKCase3DWSet P R r g, (FNat g (v - φDW dw) : ℝ) ^ 2 :=
            Finset.sum_le_sum h1
        _ = ((VKCase3Num P R r g : ℕ) : ℝ) *
              ∑ v ∈ S_V, ∑ dw ∈ VKCase3DWSet P R r g, (FNat g (v - φDW dw) : ℝ) ^ 2 := by
            rw [← Finset.mul_sum]
        _ = ((VKCase3Num P R r g : ℕ) : ℝ) *
              ∑ dw ∈ VKCase3DWSet P R r g, ∑ v ∈ S_V, (FNat g (v - φDW dw) : ℝ) ^ 2 := by
            rw [Finset.sum_comm]
    have hshift : ∀ dw : ℕ × ℕ,
        ∑ v ∈ S_V, (FNat g (v - φDW dw) : ℝ) ^ 2 ≤ (VKCase3L k h t s g B : ℝ) := by
      intro dw
      suffices hnat : ∑ v ∈ S_V, FNat g (v - φDW dw) ^ 2 ≤ VKCase3L k h t s g B by
        exact_mod_cast hnat
      rw [hL_eq g]
      have hinj : Set.InjOn (fun v : V => v - φDW dw) (S_V : Set V) := by
        intro v₁ _ v₂ _ hsub
        exact sub_left_inj.mp hsub
      rw [← Finset.sum_image (f := fun w => FNat g w ^ 2) hinj]
      refine Finset.sum_le_sum_of_ne_zero fun w _ hne => ?_
      have hpos : 0 < FNat g w := by
        by_contra h0
        have h0' : FNat g w = 0 := by omega
        exact hne (by simp [h0'])
      obtain ⟨xu, hxu⟩ := Finset.card_pos.mp hpos
      have hφ : φXu xu = w := (Finset.mem_filter.mp hxu).2.2
      rw [← hφ]
      exact Finset.mem_image_of_mem φXu (Finset.mem_univ xu)
    calc ∑ v ∈ S_V, (c g v) ^ 2
        ≤ ((VKCase3Num P R r g : ℕ) : ℝ) *
            ∑ dw ∈ VKCase3DWSet P R r g, ∑ v ∈ S_V, (FNat g (v - φDW dw) : ℝ) ^ 2 := h2
      _ ≤ ((VKCase3Num P R r g : ℕ) : ℝ) *
            ∑ _dw ∈ VKCase3DWSet P R r g, (VKCase3L k h t s g B : ℝ) := by
          exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun dw _ => hshift dw) (Nat.cast_nonneg _)
      _ = ((VKCase3Num P R r g : ℕ) : ℝ) ^ 2 * (VKCase3L k h t s g B : ℝ) := by
          simp [VKCase3Num, sq, mul_assoc]
  -- Step 5: Minkowski + Cauchy–Schwarz over `g ∈ Gset`
  have hN2_real : (VKCase3N2 k h t s r P R B : ℝ) =
      ∑ v ∈ S_V, (∑ g ∈ VKCase3Gset P R, c g v) ^ 2 := by
    rw [hN2_eq]
    push_cast
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [ha_eq v]
    push_cast
    rfl
  rw [hN2_real]
  calc ∑ v ∈ S_V, (∑ g ∈ VKCase3Gset P R, c g v) ^ 2
      ≤ (∑ g ∈ VKCase3Gset P R, Real.sqrt (∑ v ∈ S_V, (c g v) ^ 2)) ^ 2 :=
        sum_sq_sum_le_sq_sum_sqrt S_V (VKCase3Gset P R) c (fun g _ v _ => hc_nn g v)
    _ ≤ (∑ g ∈ VKCase3Gset P R,
          ((VKCase3Num P R r g : ℕ) : ℝ) * Real.sqrt (VKCase3L k h t s g B : ℝ)) ^ 2 := by
        refine pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _) ?_ 2
        refine Finset.sum_le_sum fun g _ => ?_
        calc Real.sqrt (∑ v ∈ S_V, (c g v) ^ 2)
            ≤ Real.sqrt (((VKCase3Num P R r g : ℕ) : ℝ) ^ 2 * (VKCase3L k h t s g B : ℝ)) :=
              Real.sqrt_le_sqrt (hYoung g)
          _ = ((VKCase3Num P R r g : ℕ) : ℝ) * Real.sqrt (VKCase3L k h t s g B : ℝ) := by
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
    _ ≤ (∑ g ∈ VKCase3Gset P R, ((VKCase3Num P R r g : ℕ) : ℝ) ^ 2) *
          (∑ g ∈ VKCase3Gset P R, (Real.sqrt (VKCase3L k h t s g B : ℝ)) ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq (VKCase3Gset P R)
          (fun g => ((VKCase3Num P R r g : ℕ) : ℝ))
          (fun g => Real.sqrt (VKCase3L k h t s g B : ℝ))
    _ = (∑ g ∈ VKCase3Gset P R, ((VKCase3Num P R r g : ℕ) : ℝ) ^ 2) *
          ∑ g ∈ VKCase3Gset P R, (VKCase3L k h t s g B : ℝ) := by
        congr 1
        refine Finset.sum_congr rfl fun g _ => Real.sq_sqrt (Nat.cast_nonneg _)

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
