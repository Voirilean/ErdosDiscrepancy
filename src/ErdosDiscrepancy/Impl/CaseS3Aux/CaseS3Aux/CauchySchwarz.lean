import ErdosDiscrepancy.Impl.CaseS3Aux.CaseS3Aux.Defs

noncomputable section

open scoped BigOperators Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-! # Ford Lemma 4.1 (`S₃` case): `S₃ ≤ 2(s - t) T_H` and Cauchy–Schwarz `S₀ ≤ (8s)² I₂`

We prove `vk_case3_S0_le_I2`: under `VKLemma41Hyp k h t s r η P R` and `S₀ ≤ 4 S₃`,
`(VKLemma41S0 s k h P R : ℝ) ≤ (8 * (s : ℝ)) ^ 2 * (VKCase3I2 k h t s r P (VKSmoothSet P R) ⟨t, _⟩ : ℝ)`.
-/

/-- `T_H(i₀)`: solutions `(x, y) ∈ B^s × B^s` of the incomplete Vinogradov system where `x`
satisfies `VKCase3TuplePred` at coordinate `i₀`. -/
def VKCase3TH (k h t s r : ℕ) (P : ℝ) (B : Finset ℕ) (i₀ : Fin s) : ℕ :=
  VKSolAux s k h B (fun x _ => VKCase3TuplePred k h t s r P i₀ x)

/-- Coordinate symmetry: `T_H(i) = T_H(i₀)` for all `i, i₀ : Fin s` with `t ≤ i` and `t ≤ i₀`. -/
theorem vk_case3_TH_eq (k h t s r : ℕ) (P : ℝ) (B : Finset ℕ)
    (i i₀ : Fin s) (hi : t ≤ (i : ℕ)) (hi₀ : t ≤ (i₀ : ℕ)) :
    VKCase3TH k h t s r P B i = VKCase3TH k h t s r P B i₀ := by
  classical
  unfold VKCase3TH VKSolAux
  let σ : Fin s ≃ Fin s := Equiv.swap i i₀
  have hσ_fix : ∀ (m : Fin s), (m : ℕ) < t → σ m = m := by
    intro m hm
    have hmi : m ≠ i := fun hEq => by subst hEq; omega
    have hmi₀ : m ≠ i₀ := fun hEq => by subst hEq; omega
    exact Equiv.swap_apply_of_ne_of_ne hmi hmi₀
  have hpref : ∀ (x : Fin s → B),
      VKPrefix s t (fun m => (x (σ m) : ℕ)) = VKPrefix s t (fun m => (x m : ℕ)) := by
    intro x
    funext m
    unfold VKPrefix
    split_ifs with hms
    · simp only [hσ_fix ⟨m.1, hms⟩ m.2]
    · rfl
  have hsum : ∀ (x : Fin s → B) (j : ℕ),
      ∑ m : Fin s, ((x (σ m) : ℕ) ^ j) = ∑ m : Fin s, ((x m : ℕ) ^ j) := by
    intro x j
    exact Equiv.sum_comp σ (fun m => (x m : ℕ) ^ j)
  have hpred_iff : ∀ (x : Fin s → B),
      VKCase3TuplePred k h t s r P i₀ (fun m => (x (σ m) : ℕ)) ↔
        VKCase3TuplePred k h t s r P i (fun m => (x m : ℕ)) := by
    intro x
    unfold VKCase3TuplePred
    rw [hpref x]
    have hσi₀ : σ i₀ = i := Equiv.swap_apply_right i i₀
    dsimp only
    rw [hσi₀]
  refine Fintype.card_congr
    { toFun := fun ⟨⟨x, y⟩, hsol, hpred⟩ =>
        ⟨(x ∘ σ, y),
          fun j hj => by simpa only [Function.comp_apply, hsum x j] using hsol j hj,
          (hpred_iff x).mpr hpred⟩
      invFun := fun ⟨⟨x, y⟩, hsol, hpred⟩ =>
        ⟨(x ∘ σ, y),
          fun j hj => by simpa only [Function.comp_apply, hsum x j] using hsol j hj,
          by
            have h1 := (hpred_iff (x ∘ σ)).mp
            have hcomp : (fun m => ((x ∘ σ) (σ m) : ℕ)) = fun m => (x m : ℕ) := by
              funext m; simp [σ]
            rw [hcomp] at h1
            exact h1 hpred⟩
      left_inv := fun ⟨⟨x, y⟩, _, _⟩ => by
        apply Subtype.ext; apply Prod.ext
        · funext m; simp [σ]
        · rfl
      right_inv := fun ⟨⟨x, y⟩, _, _⟩ => by
        apply Subtype.ext; apply Prod.ext
        · funext m; simp [σ]
        · rfl }

/-- Union bound with coordinate and `(x, y)` symmetry: `S₃ ≤ 2 (s - t) T_H(t)`. -/
theorem vk_case3_S3_le_TH (k h t s r : ℕ) (η P R : ℝ) (hyp : VKLemma41Hyp k h t s r η P R) :
    VKLemma41S3 k h t s r P R ≤
      2 * (s - t) * VKCase3TH k h t s r P (VKSmoothSet P R) ⟨t, Nat.lt_of_succ_le hyp.2.2.2.1⟩ := by
  classical
  have hh8 : 8 ≤ h := hyp.1
  have htk : t + h = k + 1 := hyp.2.2.1
  have hts : t < s := Nat.lt_of_succ_le hyp.2.2.2.1
  let B := VKSmoothSet P R
  let i₀ : Fin s := ⟨t, hts⟩
  let It : Finset (Fin s) := Finset.univ.filter fun i : Fin s => t ≤ (i : ℕ)
  have hIt_card : It.card = s - t := by
    have hbij : It.card = (Finset.Ico t s).card := by
      refine Finset.card_bij (fun i _ => (i : ℕ)) ?_ ?_ ?_
      · intro i hi
        simp only [It, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_Ico.mpr ⟨hi, i.2⟩
      · intro a _ b _ hab; exact Fin.ext hab
      · intro n hn
        obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hn
        exact ⟨⟨n, h2⟩, by simp [It, h1], rfl⟩
    rw [hbij, Nat.card_Ico]
  let isSol : (Fin s → B) × (Fin s → B) → Prop := fun xy =>
    ∀ j ∈ Finset.Icc h k, ∑ i : Fin s, ((xy.1 i : ℕ) ^ j) = ∑ i : Fin s, ((xy.2 i : ℕ) ^ j)
  let SA (i : Fin s) : Finset ((Fin s → B) × (Fin s → B)) :=
    Finset.univ.filter fun xy =>
      isSol xy ∧ VKCase3TuplePred k h t s r P i (fun m => (xy.1 m : ℕ))
  let SB (i : Fin s) : Finset ((Fin s → B) × (Fin s → B)) :=
    Finset.univ.filter fun xy =>
      isSol xy ∧ VKCase3TuplePred k h t s r P i (fun m => (xy.2 m : ℕ))
  let S3set : Finset ((Fin s → B) × (Fin s → B)) :=
    Finset.univ.filter fun xy =>
      isSol xy ∧ VKClassS3 k h t s r P (fun m => (xy.1 m : ℕ)) (fun m => (xy.2 m : ℕ))
  have hS3_eq : VKLemma41S3 k h t s r P R = S3set.card := by
    unfold VKLemma41S3 VKSolAux
    rw [Fintype.card_subtype]
  have hSA_card : ∀ i : Fin s, (SA i).card = VKCase3TH k h t s r P B i := by
    intro i
    unfold VKCase3TH VKSolAux
    rw [Fintype.card_subtype]
  have hSB_card : ∀ i : Fin s, (SB i).card = (SA i).card := by
    intro i
    refine Finset.card_bij (fun xy _ => (xy.2, xy.1)) ?_ ?_ ?_
    · intro xy hxy
      simp only [SB, SA, Finset.mem_filter, Finset.mem_univ, true_and] at hxy ⊢
      exact ⟨fun j hj => (hxy.1 j hj).symm, hxy.2⟩
    · intro a _ b _ hab
      exact Prod.ext (congrArg Prod.snd hab) (congrArg Prod.fst hab)
    · intro xy hxy
      refine ⟨(xy.2, xy.1), ?_, rfl⟩
      simp only [SB, SA, Finset.mem_filter, Finset.mem_univ, true_and] at hxy ⊢
      exact ⟨fun j hj => (hxy.1 j hj).symm, hxy.2⟩
  have hsub : S3set ⊆ It.biUnion (fun i => SA i ∪ SB i) := by
    intro xy hxy
    simp only [S3set, Finset.mem_filter, Finset.mem_univ, true_and] at hxy
    obtain ⟨hsol, _, hnoS2, hexists⟩ := hxy
    have hpos_x : ∀ m : Fin t, 0 < VKPrefix s t (fun a => (xy.1 a : ℕ)) m := by
      intro m
      simp only [VKPrefix, dif_pos (lt_trans m.2 hts)]
      exact ((mem_VKSmoothSet P R _).mp (xy.1 ⟨m.1, lt_trans m.2 hts⟩).2).1
    have hpos_y : ∀ m : Fin t, 0 < VKPrefix s t (fun a => (xy.2 a : ℕ)) m := by
      intro m
      simp only [VKPrefix, dif_pos (lt_trans m.2 hts)]
      exact ((mem_VKSmoothSet P R _).mp (xy.2 ⟨m.1, lt_trans m.2 hts⟩).2).1
    have hinj_x : Function.Injective (VKPrefix s t (fun a => (xy.1 a : ℕ))) := by
      intro a b hab
      by_contra hne
      have hlt_or : (a : ℕ) < (b : ℕ) ∨ (b : ℕ) < (a : ℕ) :=
        lt_or_gt_of_ne (fun h => hne (Fin.ext h))
      rcases hlt_or with hlt | hlt
      · apply hnoS2
        refine ⟨⟨a.1, lt_trans a.2 hts⟩, ⟨b.1, lt_trans b.2 hts⟩, hlt, b.2, Or.inl ?_⟩
        simpa only [VKPrefix, dif_pos (lt_trans a.2 hts), dif_pos (lt_trans b.2 hts)] using hab
      · apply hnoS2
        refine ⟨⟨b.1, lt_trans b.2 hts⟩, ⟨a.1, lt_trans a.2 hts⟩, hlt, a.2, Or.inl ?_⟩
        simpa only [VKPrefix, dif_pos (lt_trans a.2 hts), dif_pos (lt_trans b.2 hts)] using hab.symm
    have hinj_y : Function.Injective (VKPrefix s t (fun a => (xy.2 a : ℕ))) := by
      intro a b hab
      by_contra hne
      have hlt_or : (a : ℕ) < (b : ℕ) ∨ (b : ℕ) < (a : ℕ) :=
        lt_or_gt_of_ne (fun h => hne (Fin.ext h))
      rcases hlt_or with hlt | hlt
      · apply hnoS2
        refine ⟨⟨a.1, lt_trans a.2 hts⟩, ⟨b.1, lt_trans b.2 hts⟩, hlt, b.2, Or.inr ?_⟩
        simpa only [VKPrefix, dif_pos (lt_trans a.2 hts), dif_pos (lt_trans b.2 hts)] using hab
      · apply hnoS2
        refine ⟨⟨b.1, lt_trans b.2 hts⟩, ⟨a.1, lt_trans a.2 hts⟩, hlt, a.2, Or.inr ?_⟩
        simpa only [VKPrefix, dif_pos (lt_trans a.2 hts), dif_pos (lt_trans b.2 hts)] using hab.symm
    have hJx : VKJac41 h k t (VKPrefix s t (fun a => (xy.1 a : ℕ))) ≠ 0 :=
      VKJac41_ne_zero (by omega) htk hpos_x hinj_x
    have hJy : VKJac41 h k t (VKPrefix s t (fun a => (xy.2 a : ℕ))) ≠ 0 :=
      VKJac41_ne_zero (by omega) htk hpos_y hinj_y
    obtain ⟨i, hi, hrel⟩ := hexists
    rw [Finset.mem_biUnion]
    refine ⟨i, by simp [It, hi], ?_⟩
    rw [Finset.mem_union]
    rcases hrel with hxrel | hyrel
    · left
      simp only [SA, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hsol, hJx, hxrel⟩
    · right
      simp only [SB, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hsol, hJy, hyrel⟩
  rw [hS3_eq]
  calc S3set.card
      ≤ (It.biUnion (fun i => SA i ∪ SB i)).card := Finset.card_le_card hsub
    _ ≤ ∑ i ∈ It, (SA i ∪ SB i).card := Finset.card_biUnion_le
    _ ≤ ∑ i ∈ It, ((SA i).card + (SB i).card) :=
        Finset.sum_le_sum fun i _ => Finset.card_union_le _ _
    _ = ∑ _i ∈ It, (2 * VKCase3TH k h t s r P B i₀) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi_ge : t ≤ (i : ℕ) := (Finset.mem_filter.mp hi).2
        rw [hSB_card i, hSA_card i, vk_case3_TH_eq k h t s r P B i i₀ hi_ge le_rfl, two_mul]
    _ = 2 * (s - t) * VKCase3TH k h t s r P B i₀ := by
        rw [Finset.sum_const, hIt_card, smul_eq_mul]
        ring

/-- Cauchy–Schwarz on power-sum fibers: `T_H(i₀)² ≤ I₂(i₀) · S₀`. -/
theorem vk_case3_TH_sq_le (k h t s r : ℕ) (P : ℝ) (B : Finset ℕ) (i₀ : Fin s) :
    (VKCase3TH k h t s r P B i₀ : ℝ) ^ 2 ≤
      (VKCase3I2 k h t s r P B i₀ : ℝ) * (VKIncompleteCount s k h B : ℝ) := by
  classical
  let V := { j : ℕ // j ∈ Finset.Icc h k } → ℕ
  let φ : (Fin s → B) → V := fun x j => ∑ i : Fin s, ((x i : ℕ) ^ j.1)
  let S_V : Finset V := Finset.univ.image φ
  let aNat : V → ℕ := fun v => (Finset.univ.filter fun x : Fin s → B => φ x = v).card
  let bNat : V → ℕ := fun v =>
    (Finset.univ.filter fun x : Fin s → B =>
      VKCase3TuplePred k h t s r P i₀ (fun m => (x m : ℕ)) ∧ φ x = v).card
  have hfiber : ∀ (p q : (Fin s → B) → Prop),
      (Finset.univ.filter fun xy : (Fin s → B) × (Fin s → B) =>
        (∀ j ∈ Finset.Icc h k,
          ∑ i : Fin s, ((xy.1 i : ℕ) ^ j) = ∑ i : Fin s, ((xy.2 i : ℕ) ^ j)) ∧
        p xy.1 ∧ q xy.2).card =
      ∑ v ∈ S_V,
        (Finset.univ.filter fun x : Fin s → B => p x ∧ φ x = v).card *
          (Finset.univ.filter fun y : Fin s → B => q y ∧ φ y = v).card := by
    intro p q
    have hpart : (Finset.univ.filter fun xy : (Fin s → B) × (Fin s → B) =>
          (∀ j ∈ Finset.Icc h k,
            ∑ i : Fin s, ((xy.1 i : ℕ) ^ j) = ∑ i : Fin s, ((xy.2 i : ℕ) ^ j)) ∧
          p xy.1 ∧ q xy.2) =
        S_V.biUnion fun v =>
          (Finset.univ.filter fun x : Fin s → B => p x ∧ φ x = v) ×ˢ
            (Finset.univ.filter fun y : Fin s → B => q y ∧ φ y = v) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_product]
      constructor
      · rintro ⟨hsol, hx, hy⟩
        refine ⟨φ x, Finset.mem_image_of_mem φ (Finset.mem_univ x), ⟨hx, rfl⟩, ⟨hy, ?_⟩⟩
        funext j; exact (hsol j.1 j.2).symm
      · rintro ⟨v, _, ⟨hx, hφx⟩, ⟨hy, hφy⟩⟩
        refine ⟨fun j hj => ?_, hx, hy⟩
        have h1 := congrFun hφx ⟨j, hj⟩
        have h2 := congrFun hφy ⟨j, hj⟩
        exact h1.trans h2.symm
    rw [hpart, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun v _ => Finset.card_product _ _
    · intro v₁ _ v₂ _ hne
      rw [Finset.disjoint_left]
      intro ⟨x, y⟩ h₁ h₂
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      exact hne (h₁.1.2.symm.trans h₂.1.2)
  have hS0_eq : VKIncompleteCount s k h B = ∑ v ∈ S_V, aNat v ^ 2 := by
    unfold VKIncompleteCount
    rw [Fintype.card_subtype]
    have h1 := hfiber (fun _ => True) (fun _ => True)
    convert h1 using 1
    · congr 1; ext xy; simp
    · refine Finset.sum_congr rfl fun v _ => by simp [aNat, sq]
  have hTH_eq : VKCase3TH k h t s r P B i₀ = ∑ v ∈ S_V, bNat v * aNat v := by
    unfold VKCase3TH VKSolAux
    rw [Fintype.card_subtype]
    have h1 := hfiber (fun x => VKCase3TuplePred k h t s r P i₀ (fun m => (x m : ℕ)))
      (fun _ => True)
    convert h1 using 1
    · congr 1; ext xy; simp
    · refine Finset.sum_congr rfl fun v _ => by simp [aNat, bNat]
  have hI2_eq : VKCase3I2 k h t s r P B i₀ = ∑ v ∈ S_V, bNat v ^ 2 := by
    unfold VKCase3I2 VKSolAux
    rw [Fintype.card_subtype]
    have h1 := hfiber (fun x => VKCase3TuplePred k h t s r P i₀ (fun m => (x m : ℕ)))
      (fun y => VKCase3TuplePred k h t s r P i₀ (fun m => (y m : ℕ)))
    have hfeq : (Finset.univ.filter fun xy : (Fin s → B) × (Fin s → B) =>
        (∀ j ∈ Finset.Icc h k,
          ∑ i : Fin s, ((xy.1 i : ℕ) ^ j) = ∑ i : Fin s, ((xy.2 i : ℕ) ^ j)) ∧
        VKCase3TuplePred k h t s r P i₀ (fun m => (xy.1 m : ℕ)) ∧
        VKCase3TuplePred k h t s r P i₀ (fun m => (xy.2 m : ℕ))) =
      (Finset.univ.filter fun xy : (Fin s → B) × (Fin s → B) =>
        (∀ j ∈ Finset.Icc h k,
          ∑ i : Fin s, ((xy.1 i : ℕ) ^ j) = ∑ i : Fin s, ((xy.2 i : ℕ) ^ j)) ∧
        VKCase3TuplePred k h t s r P i₀ (fun m => (xy.1 m : ℕ)) ∧
        VKCase3TuplePred k h t s r P i₀ (fun m => (xy.2 m : ℕ))) := rfl
    convert h1 using 1
    · congr 1
      ext xy; simp
    · refine Finset.sum_congr rfl fun v _ => by simp [bNat, sq]
  rw [hTH_eq, hI2_eq, hS0_eq]
  push_cast
  exact Finset.sum_mul_sq_le_sq_mul_sq S_V (fun v => (bNat v : ℝ)) (fun v => (aNat v : ℝ))

/-- Combined bound: if `S₀ ≤ 4 S₃`, then `S₀ ≤ (8s)² I₂(t)`. -/
theorem vk_case3_S0_le_I2 (k h t s r : ℕ) (η P R : ℝ) (hyp : VKLemma41Hyp k h t s r η P R)
    (hS0 : (VKLemma41S0 s k h P R : ℝ) ≤ 4 * (VKLemma41S3 k h t s r P R : ℝ)) :
    (VKLemma41S0 s k h P R : ℝ) ≤
      (8 * (s : ℝ)) ^ 2 *
        (VKCase3I2 k h t s r P (VKSmoothSet P R) ⟨t, Nat.lt_of_succ_le hyp.2.2.2.1⟩ : ℝ) := by
  let i₀ : Fin s := ⟨t, Nat.lt_of_succ_le hyp.2.2.2.1⟩
  by_cases h0 : (VKLemma41S0 s k h P R : ℝ) = 0
  · rw [h0]
    exact mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  · have hS0_pos : 0 < (VKLemma41S0 s k h P R : ℝ) :=
      lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm h0)
    have hS3 : (VKLemma41S3 k h t s r P R : ℝ) ≤
        2 * ((s - t : ℕ) : ℝ) * (VKCase3TH k h t s r P (VKSmoothSet P R) i₀ : ℝ) := by
      exact_mod_cast vk_case3_S3_le_TH k h t s r η P R hyp
    have hst : ((s - t : ℕ) : ℝ) ≤ (s : ℝ) := by
      exact_mod_cast Nat.sub_le s t
    have hTH_nn : 0 ≤ (VKCase3TH k h t s r P (VKSmoothSet P R) i₀ : ℝ) := Nat.cast_nonneg _
    have hS0_le_TH : (VKLemma41S0 s k h P R : ℝ) ≤
        8 * (s : ℝ) * (VKCase3TH k h t s r P (VKSmoothSet P R) i₀ : ℝ) := by
      nlinarith
    have hcs : (VKCase3TH k h t s r P (VKSmoothSet P R) i₀ : ℝ) ^ 2 ≤
        (VKCase3I2 k h t s r P (VKSmoothSet P R) i₀ : ℝ) * (VKLemma41S0 s k h P R : ℝ) := by
      simpa only [VKLemma41S0] using vk_case3_TH_sq_le k h t s r P (VKSmoothSet P R) i₀
    have hsq : (VKLemma41S0 s k h P R : ℝ) ^ 2 ≤
        (8 * (s : ℝ)) ^ 2 * (VKCase3I2 k h t s r P (VKSmoothSet P R) i₀ : ℝ) *
          (VKLemma41S0 s k h P R : ℝ) := by
      calc (VKLemma41S0 s k h P R : ℝ) ^ 2
          ≤ (8 * (s : ℝ) * (VKCase3TH k h t s r P (VKSmoothSet P R) i₀ : ℝ)) ^ 2 :=
            pow_le_pow_left₀ hS0_pos.le hS0_le_TH 2
        _ = (8 * (s : ℝ)) ^ 2 * (VKCase3TH k h t s r P (VKSmoothSet P R) i₀ : ℝ) ^ 2 := by ring
        _ ≤ (8 * (s : ℝ)) ^ 2 *
              ((VKCase3I2 k h t s r P (VKSmoothSet P R) i₀ : ℝ) * (VKLemma41S0 s k h P R : ℝ)) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
        _ = (8 * (s : ℝ)) ^ 2 * (VKCase3I2 k h t s r P (VKSmoothSet P R) i₀ : ℝ) *
              (VKLemma41S0 s k h P R : ℝ) := by ring
    nlinarith

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
