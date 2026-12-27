import ErdosDiscrepancy.Impl.S4CaseAux.Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.CountingTools

noncomputable section

open scoped BigOperators Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-! # Ford Lemma 4.1 (`S₄` case): modular counting bound for `VKModMaxB`

Implements Ford's modular counting step (Proc. London Math. Soc. (3) 85 (2002), p. 35;
`docs/shared/notes/M02D6C2A1CBD-split-plan.md` §2.3 step 4):
for every `q ∈ VKS4WSupport r P R`,
`VKModMaxB k h t P q ≤ k^{2t(1/(rη) + 1)} * q^{(r-h)(r-h+1)/2}`.
-/

/-! ## Congruence invariance of `VKJac41` -/

/-- `VKJac41` depends only on the residue classes of `x` modulo `M`. -/
private theorem VKJac41_zmod_congr {h k t M : ℕ} {x y : Fin t → ℕ}
    (hxy : ∀ i : Fin t, x i ≡ y i [MOD M]) :
    ((VKJac41 h k t x : ℤ) : ZMod M) = ((VKJac41 h k t y : ℤ) : ZMod M) := by
  unfold VKJac41
  change (Int.castRingHom (ZMod M)) (Matrix.det _) = (Int.castRingHom (ZMod M)) (Matrix.det _)
  rw [RingHom.map_det, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, map_mul, map_pow, map_natCast]
  have hcast : ((x i : ℕ) : ZMod M) = ((y i : ℕ) : ZMod M) :=
    (ZMod.natCast_eq_natCast_iff (x i) (y i) M).mpr (hxy i)
  rw [hcast]

/-- Coprimality with `M` is preserved when `x` and `y` are congruent modulo `M`. -/
private theorem VKJac41_coprime_congr {h k t M : ℕ} {x y : Fin t → ℕ}
    (hxy : ∀ i : Fin t, x i ≡ y i [MOD M])
    (hcop : Nat.Coprime M (VKJac41 h k t x).natAbs) :
    Nat.Coprime M (VKJac41 h k t y).natAbs := by
  have hz : ((VKJac41 h k t x : ℤ) : ZMod M) = ((VKJac41 h k t y : ℤ) : ZMod M) :=
    VKJac41_zmod_congr hxy
  have hdvd : (M : ℤ) ∣ VKJac41 h k t x - VKJac41 h k t y := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [hz]
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
  have hpM : p ∣ M := dvd_trans hpdvd (Nat.gcd_dvd_left _ _)
  have hpJy : p ∣ (VKJac41 h k t y).natAbs := dvd_trans hpdvd (Nat.gcd_dvd_right _ _)
  have hpJy_int : (p : ℤ) ∣ VKJac41 h k t y := Int.natCast_dvd.mpr hpJy
  have hpdiff : (p : ℤ) ∣ VKJac41 h k t x - VKJac41 h k t y :=
    dvd_trans (Int.ofNat_dvd.mpr hpM) hdvd
  have hpJx_int : (p : ℤ) ∣ VKJac41 h k t x := by
    have := dvd_add hpdiff hpJy_int
    simpa using this
  have hpJx : p ∣ (VKJac41 h k t x).natAbs := Int.natCast_dvd.mp hpJx_int
  have hpgcd : p ∣ Nat.gcd M (VKJac41 h k t x).natAbs := Nat.dvd_gcd hpM hpJx
  rw [hcop.gcd_eq_one] at hpgcd
  exact hp.not_dvd_one hpgcd

/-! ## Step (a): Lifting from `B(m)` to `B'(n; q^r)` -/

/-- Sum of `r - (h + j)` over `j : Fin t` equals `(r - h) * (r - h + 1) / 2` when
`h ≤ r ≤ k` and `t + h = k + 1`. -/
private theorem sum_sub_eq_tri {k h t r : ℕ} (htk : t + h = k + 1) (hhr : h ≤ r) (hrk : r ≤ k) :
    ∑ j : Fin t, (r - (h + (j : ℕ))) = (r - h) * (r - h + 1) / 2 := by
  let m := r - h
  have hmt : m < t := by omega
  have h1 : ∑ j : Fin t, (r - (h + (j : ℕ))) = ∑ j ∈ Finset.range t, (m - j) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => r - (h + j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    omega
  rw [h1]
  have hsplit : ∑ j ∈ Finset.range t, (m - j) = ∑ j ∈ Finset.range (m + 1), (m - j) := by
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun j hj hnot => ?_
    rw [Finset.mem_range] at hnot
    omega
  rw [hsplit]
  have hrev : ∑ j ∈ Finset.range (m + 1), (m - j) = ∑ j ∈ Finset.range (m + 1), j := by
    rw [← Finset.sum_range_reflect (fun j => j) (m + 1)]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    omega
  rw [hrev]
  have htri := Finset.sum_range_id (m + 1)
  simpa [Nat.add_sub_cancel, mul_comm] using htri

/-- Lifting bound `VKModMaxB k h t P q ≤ q^{(r-h)(r-h+1)/2} * VKModMaxBprime k h t (q^r)`
when `q ≥ 1` and `⌊P⌋₊ < q^r`. -/
private theorem VKModMaxB_le_lift {k h t r q : ℕ} {P : ℝ}
    (htk : t + h = k + 1) (hhr : h ≤ r) (hrk : r ≤ k) (hr1 : 1 ≤ r) (hq : 1 ≤ q)
    (hPqr : ⌊P⌋₊ < q ^ r) :
    VKModMaxB k h t P q ≤ q ^ ((r - h) * (r - h + 1) / 2) * VKModMaxBprime k h t (q ^ r) := by
  unfold VKModMaxB
  refine Finset.sup_le fun m _ => ?_
  have hqr_pos : 0 < q ^ r := pow_pos (by omega) r
  let Compat : (Fin t → Fin (q ^ r)) → Prop := fun n =>
    ∀ j : Fin t,
      (h + (j : ℕ) ≤ r → (n j : ℕ) ≡ (m j : ℕ) [MOD q ^ (h + (j : ℕ))]) ∧
      (r < h + (j : ℕ) → (n j : ℕ) = (m j : ℕ) % q ^ r)
  -- Project x ∈ B(m) to its moment residue vector n mod q^r
  let toFib : { x : Fin t → Finset.Icc 1 ⌊P⌋₊ //
      Nat.Coprime q (VKJac41 h k t (fun i => (x i : ℕ))).natAbs ∧
      ∀ j : Fin t, (∑ i : Fin t, ((x i : ℕ) ^ (h + (j : ℕ)))) ≡ (m j : ℕ) [MOD q ^ (h + (j : ℕ))] } →
      Σ n : { n : Fin t → Fin (q ^ r) // Compat n },
        { x : Fin t → Fin (q ^ r) //
          Nat.Coprime (q ^ r) (VKJac41 h k t (fun i => (x i : ℕ))).natAbs ∧
          ∀ j : Fin t, (∑ i : Fin t, ((x i : ℕ) ^ (h + (j : ℕ)))) ≡ (n.1 j : ℕ) [MOD q ^ r] } :=
    fun x =>
      let n : Fin t → Fin (q ^ r) := fun j =>
        ⟨(∑ i : Fin t, ((x.1 i : ℕ) ^ (h + (j : ℕ)))) % q ^ r, Nat.mod_lt _ hqr_pos⟩
      have hn : Compat n := by
        intro j
        have hcong := x.2.2 j
        constructor
        · intro hle
          have hdvd : q ^ (h + (j : ℕ)) ∣ q ^ r := pow_dvd_pow q hle
          exact ((Nat.mod_modEq _ (q ^ r)).of_dvd hdvd).trans hcong
        · intro hlt
          have hdvd : q ^ r ∣ q ^ (h + (j : ℕ)) := pow_dvd_pow q (by omega)
          exact hcong.of_dvd hdvd
      ⟨⟨n, hn⟩, ⟨fun i =>
          let hi := Finset.mem_Icc.mp (x.1 i).2
          ⟨(x.1 i : ℕ), lt_of_le_of_lt hi.2 hPqr⟩,
        ⟨x.2.1.pow_left r, fun j => (Nat.mod_modEq _ (q ^ r)).symm⟩⟩⟩
  have htoFib_inj : Function.Injective toFib := by
    intro x₁ x₂ hEq
    have hn_eq : (toFib x₁).1 = (toFib x₂).1 := congrArg Sigma.fst hEq
    have hx_eq : HEq (toFib x₁).2 (toFib x₂).2 := (Sigma.ext_iff.mp hEq).2
    have hval : ∀ i : Fin t, (x₁.1 i : ℕ) = (x₂.1 i : ℕ) := by
      intro i
      have h1 : ∀ (a b : { n : Fin t → Fin (q ^ r) // Compat n })
          (u : { x : Fin t → Fin (q ^ r) //
            Nat.Coprime (q ^ r) (VKJac41 h k t (fun i => (x i : ℕ))).natAbs ∧
            ∀ j : Fin t, (∑ i : Fin t, ((x i : ℕ) ^ (h + (j : ℕ)))) ≡ (a.1 j : ℕ) [MOD q ^ r] })
          (v : { x : Fin t → Fin (q ^ r) //
            Nat.Coprime (q ^ r) (VKJac41 h k t (fun i => (x i : ℕ))).natAbs ∧
            ∀ j : Fin t, (∑ i : Fin t, ((x i : ℕ) ^ (h + (j : ℕ)))) ≡ (b.1 j : ℕ) [MOD q ^ r] }),
          a = b → HEq u v → (u.1 i : ℕ) = (v.1 i : ℕ) := by
        rintro a _ u v rfl huv
        cases eq_of_heq huv
        rfl
      exact h1 (toFib x₁).1 (toFib x₂).1 (toFib x₁).2 (toFib x₂).2 hn_eq hx_eq
    apply Subtype.ext
    funext i
    exact Subtype.ext (hval i)
  -- Bound the number of compatible n by q^{(r-h)(r-h+1)/2}
  have hcompat_card :
      Fintype.card { n : Fin t → Fin (q ^ r) // Compat n } ≤ q ^ ((r - h) * (r - h + 1) / 2) := by
    let idxFun : { n : Fin t → Fin (q ^ r) // Compat n } →
        ∀ j : Fin t, Fin (q ^ (r - (h + (j : ℕ)))) := fun n j =>
      if hle : h + (j : ℕ) ≤ r then
        ⟨(n.1 j : ℕ) / q ^ (h + (j : ℕ)), by
          have hpow : q ^ (h + (j : ℕ)) * q ^ (r - (h + (j : ℕ))) = q ^ r := by
            rw [← pow_add, Nat.add_sub_of_le hle]
          rw [Nat.div_lt_iff_lt_mul (pow_pos (by omega) _), mul_comm, hpow]
          exact (n.1 j).2⟩
      else
        ⟨0, pow_pos (by omega) _⟩
    have hidx_inj : Function.Injective idxFun := by
      intro n₁ n₂ hEq
      apply Subtype.ext
      funext j
      apply Fin.ext
      by_cases hle : h + (j : ℕ) ≤ r
      · have hdiv : (n₁.1 j : ℕ) / q ^ (h + (j : ℕ)) = (n₂.1 j : ℕ) / q ^ (h + (j : ℕ)) := by
          have := congrArg Fin.val (congrFun hEq j)
          simpa [idxFun, hle] using this
        have hmod : (n₁.1 j : ℕ) % q ^ (h + (j : ℕ)) = (n₂.1 j : ℕ) % q ^ (h + (j : ℕ)) :=
          ((n₁.2 j).1 hle).trans ((n₂.2 j).1 hle).symm
        have h1 := Nat.div_add_mod (n₁.1 j : ℕ) (q ^ (h + (j : ℕ)))
        have h2 := Nat.div_add_mod (n₂.1 j : ℕ) (q ^ (h + (j : ℕ)))
        rw [← h1, ← h2, hdiv, hmod]
      · have hlt : r < h + (j : ℕ) := by omega
        rw [(n₁.2 j).2 hlt, (n₂.2 j).2 hlt]
    calc Fintype.card { n : Fin t → Fin (q ^ r) // Compat n }
        ≤ Fintype.card (∀ j : Fin t, Fin (q ^ (r - (h + (j : ℕ))))) :=
          Fintype.card_le_of_injective idxFun hidx_inj
      _ = ∏ j : Fin t, q ^ (r - (h + (j : ℕ))) := by
          simp [Fintype.card_pi]
      _ = q ^ (∑ j : Fin t, (r - (h + (j : ℕ)))) := by
          rw [Finset.prod_pow_eq_pow_sum]
      _ = q ^ ((r - h) * (r - h + 1) / 2) := by
          rw [sum_sub_eq_tri htk hhr hrk]
  -- Assemble via Fintype.card_sigma
  calc VKModCountB k h t P q (fun j => (m j : ℕ))
      ≤ Fintype.card (Σ n : { n : Fin t → Fin (q ^ r) // Compat n },
          { x : Fin t → Fin (q ^ r) //
            Nat.Coprime (q ^ r) (VKJac41 h k t (fun i => (x i : ℕ))).natAbs ∧
            ∀ j : Fin t, (∑ i : Fin t, ((x i : ℕ) ^ (h + (j : ℕ)))) ≡ (n.1 j : ℕ) [MOD q ^ r] }) :=
        Fintype.card_le_of_injective toFib htoFib_inj
    _ = ∑ n : { n : Fin t → Fin (q ^ r) // Compat n },
          VKModCountMod k h t (q ^ r) (fun j => (n.1 j : ℕ)) := by
        simp only [Fintype.card_sigma, VKModCountMod]
    _ ≤ ∑ _n : { n : Fin t → Fin (q ^ r) // Compat n }, VKModMaxBprime k h t (q ^ r) := by
        refine Finset.sum_le_sum fun n _ => VKModCountMod_le_VKModMaxBprime hqr_pos _
    _ = Fintype.card { n : Fin t → Fin (q ^ r) // Compat n } * VKModMaxBprime k h t (q ^ r) := by
        simp [Finset.sum_const, smul_eq_mul]
    _ ≤ q ^ ((r - h) * (r - h + 1) / 2) * VKModMaxBprime k h t (q ^ r) :=
        Nat.mul_le_mul_right _ hcompat_card

/-! ## Step (b): CRT multiplicativity of `VKModCountMod` -/

/-- For coprime `A, B ≥ 1`, `B'(n; A * B) ≤ B'(n; A) * B'(n; B)`. -/
private theorem VKModCountMod_mul_coprime {k h t A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hcop : Nat.Coprime A B) (n : Fin t → ℕ) :
    VKModCountMod k h t (A * B) n ≤ VKModCountMod k h t A n * VKModCountMod k h t B n := by
  have hApos : 0 < A := by omega
  have hBpos : 0 < B := by omega
  let toPair : { x : Fin t → Fin (A * B) //
      Nat.Coprime (A * B) (VKJac41 h k t (fun i => (x i : ℕ))).natAbs ∧
      ∀ j : Fin t, (∑ i : Fin t, ((x i : ℕ) ^ (h + (j : ℕ)))) ≡ n j [MOD A * B] } →
      { x : Fin t → Fin A //
        Nat.Coprime A (VKJac41 h k t (fun i => (x i : ℕ))).natAbs ∧
        ∀ j : Fin t, (∑ i : Fin t, ((x i : ℕ) ^ (h + (j : ℕ)))) ≡ n j [MOD A] } ×
      { x : Fin t → Fin B //
        Nat.Coprime B (VKJac41 h k t (fun i => (x i : ℕ))).natAbs ∧
        ∀ j : Fin t, (∑ i : Fin t, ((x i : ℕ) ^ (h + (j : ℕ)))) ≡ n j [MOD B] } :=
    fun x =>
      let xA : Fin t → Fin A := fun i => ⟨(x.1 i : ℕ) % A, Nat.mod_lt _ hApos⟩
      let xB : Fin t → Fin B := fun i => ⟨(x.1 i : ℕ) % B, Nat.mod_lt _ hBpos⟩
      have hA_cong : ∀ i : Fin t, (x.1 i : ℕ) ≡ (xA i : ℕ) [MOD A] :=
        fun i => (Nat.mod_modEq (x.1 i : ℕ) A).symm
      have hB_cong : ∀ i : Fin t, (x.1 i : ℕ) ≡ (xB i : ℕ) [MOD B] :=
        fun i => (Nat.mod_modEq (x.1 i : ℕ) B).symm
      have hcopA : Nat.Coprime A (VKJac41 h k t (fun i => (xA i : ℕ))).natAbs :=
        VKJac41_coprime_congr hA_cong (x.2.1.coprime_dvd_left (dvd_mul_right A B))
      have hcopB : Nat.Coprime B (VKJac41 h k t (fun i => (xB i : ℕ))).natAbs :=
        VKJac41_coprime_congr hB_cong (x.2.1.coprime_dvd_left (dvd_mul_left B A))
      have hsumA : ∀ j : Fin t,
          (∑ i : Fin t, ((xA i : ℕ) ^ (h + (j : ℕ)))) ≡ n j [MOD A] := by
        intro j
        have hs : (∑ i : Fin t, ((xA i : ℕ) ^ (h + (j : ℕ)))) ≡
            (∑ i : Fin t, ((x.1 i : ℕ) ^ (h + (j : ℕ)))) [MOD A] := by
          rw [← ZMod.natCast_eq_natCast_iff]
          push_cast
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1
          exact (ZMod.natCast_eq_natCast_iff _ _ A).mpr (hA_cong i).symm
        exact hs.trans ((x.2.2 j).of_dvd (dvd_mul_right A B))
      have hsumB : ∀ j : Fin t,
          (∑ i : Fin t, ((xB i : ℕ) ^ (h + (j : ℕ)))) ≡ n j [MOD B] := by
        intro j
        have hs : (∑ i : Fin t, ((xB i : ℕ) ^ (h + (j : ℕ)))) ≡
            (∑ i : Fin t, ((x.1 i : ℕ) ^ (h + (j : ℕ)))) [MOD B] := by
          rw [← ZMod.natCast_eq_natCast_iff]
          push_cast
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1
          exact (ZMod.natCast_eq_natCast_iff _ _ B).mpr (hB_cong i).symm
        exact hs.trans ((x.2.2 j).of_dvd (dvd_mul_left B A))
      (⟨xA, hcopA, hsumA⟩, ⟨xB, hcopB, hsumB⟩)
  have hinj : Function.Injective toPair := by
    intro x₁ x₂ hEq
    apply Subtype.ext
    funext i
    apply Fin.ext
    have hAeq : (x₁.1 i : ℕ) % A = (x₂.1 i : ℕ) % A :=
      congrArg Fin.val (congrFun (congrArg (fun p => p.1.1) hEq) i)
    have hBeq : (x₁.1 i : ℕ) % B = (x₂.1 i : ℕ) % B :=
      congrArg Fin.val (congrFun (congrArg (fun p => p.2.1) hEq) i)
    have hAB : (x₁.1 i : ℕ) ≡ (x₂.1 i : ℕ) [MOD A * B] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hAeq, hBeq⟩
    change (x₁.1 i : ℕ) % (A * B) = (x₂.1 i : ℕ) % (A * B) at hAB
    rwa [Nat.mod_eq_of_lt (x₁.1 i).2, Nat.mod_eq_of_lt (x₂.1 i).2] at hAB
  unfold VKModCountMod
  rw [← Fintype.card_prod]
  exact Fintype.card_le_of_injective toPair hinj

/-- Prime-power CRT factorization bound for `VKModCountMod` over a finite set of primes. -/
private theorem VKModCountMod_prod_primes {k h t : ℕ} (S : Finset ℕ) (e : ℕ → ℕ)
    (hS : ∀ p ∈ S, p.Prime) (n : Fin t → ℕ) :
    VKModCountMod k h t (∏ p ∈ S, p ^ (e p)) n ≤
      ∏ p ∈ S, VKModCountMod k h t (p ^ (e p)) n := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    unfold VKModCountMod
    have hle : Fintype.card { x : Fin t → Fin 1 //
        Nat.Coprime 1 (VKJac41 h k t (fun i => (x i : ℕ))).natAbs ∧
        ∀ j : Fin t, (∑ i : Fin t, ((x i : ℕ) ^ (h + (j : ℕ)))) ≡ n j [MOD 1] } ≤
        Fintype.card (Fin t → Fin 1) :=
      Fintype.card_subtype_le _
    simpa [Fintype.card_fun] using hle
  | @insert p S hpnot ih =>
    rw [Finset.prod_insert hpnot, Finset.prod_insert hpnot]
    have hp : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hA : 1 ≤ p ^ (e p) := Nat.one_le_pow _ _ hp.pos
    have hB : 1 ≤ ∏ q ∈ S, q ^ (e q) :=
      Finset.one_le_prod' fun q hq => Nat.one_le_pow _ _ (hS' q hq).pos
    have hcop : Nat.Coprime (p ^ (e p)) (∏ q ∈ S, q ^ (e q)) := by
      rw [Nat.coprime_prod_right_iff]
      intro q hq
      have hqp : q.Prime := hS' q hq
      have hne : p ≠ q := fun heq => hpnot (heq ▸ hq)
      exact ((Nat.coprime_primes hp hqp).mpr hne).pow (e p) (e q)
    exact le_trans (VKModCountMod_mul_coprime hA hB hcop n)
      (Nat.mul_le_mul_left _ (ih hS'))

/-! ## Step (c): Prime-power bound via Lemma 2.4 (`vk_non_singular_assembled`) -/

/-- For a prime `p` and exponent `m ≥ 1`, `B'(n; p^m) ≤ k^t` via `vk_non_singular_assembled`. -/
private theorem VKModCountMod_prime_pow_le {k h t p m : ℕ}
    (hh : 1 ≤ h) (ht1 : 1 ≤ t) (htk : t + h = k + 1) (hp : p.Prime) (hm : 1 ≤ m)
    (n : Fin t → ℕ) :
    VKModCountMod k h t (p ^ m) n ≤ k ^ t := by
  let f : Fin t → MvPolynomial (Fin t) ℤ := fun j =>
    (∑ i : Fin t, (MvPolynomial.X i : MvPolynomial (Fin t) ℤ) ^ (h + (j : ℕ))) -
      MvPolynomial.C (n j : ℤ)
  have hdeg : ∀ j : Fin t, (f j).totalDegree ≤ h + (j : ℕ) := by
    intro j
    dsimp only [f]
    refine le_trans (MvPolynomial.totalDegree_sub _ _) ?_
    rw [MvPolynomial.totalDegree_C]
    simp only [Nat.max_zero]
    refine le_trans (MvPolynomial.totalDegree_finset_sum _ _) ?_
    refine Finset.sup_le fun i _ => ?_
    refine le_trans (MvPolynomial.totalDegree_pow _ _) ?_
    rw [MvPolynomial.totalDegree_X]
    simp
  have hjac_eq : ∀ z : Fin t → ℕ,
      VKJac t f (fun i => (z i : ℤ)) = VKJac41 h k t z := by
    intro z
    unfold VKJac VKJac41
    congr 1
    ext i j
    dsimp only [f]
    rw [map_sub, MvPolynomial.pderiv_C, sub_zero, map_sum]
    have hterm : ∀ a : Fin t,
        MvPolynomial.pderiv i ((MvPolynomial.X a : MvPolynomial (Fin t) ℤ) ^ (h + (j : ℕ))) =
          if a = i then ((h + (j : ℕ) : ℕ) : MvPolynomial (Fin t) ℤ) *
            (MvPolynomial.X i : MvPolynomial (Fin t) ℤ) ^ (h + (j : ℕ) - 1) else 0 := by
      intro a
      rw [MvPolynomial.pderiv_pow]
      by_cases hai : a = i
      · subst hai
        rw [if_pos rfl, MvPolynomial.pderiv_X_self, mul_one]
      · rw [if_neg hai, MvPolynomial.pderiv_X_of_ne hai, mul_zero]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ i)]
    simp [map_mul, map_pow, map_natCast, MvPolynomial.eval_X]
  -- Embed VKModCountMod into VKNonSingularCount via the shift x_i ↦ (x_i + p^m - 1) mod p^m
  have hpm_pos : 0 < p ^ m := pow_pos hp.pos m
  let shift : { x : Fin t → Fin (p ^ m) //
      Nat.Coprime (p ^ m) (VKJac41 h k t (fun i => (x i : ℕ))).natAbs ∧
      ∀ j : Fin t, (∑ i : Fin t, ((x i : ℕ) ^ (h + (j : ℕ)))) ≡ n j [MOD p ^ m] } →
      { y : Fin t → Fin (p ^ m) //
        (∀ j : Fin t,
          (MvPolynomial.eval (fun i => ((y i : ℕ) + 1 : ℤ)) (f j)) % ((p ^ m : ℕ) : ℤ) = 0) ∧
        ¬ (p : ℤ) ∣ VKJac t f (fun i => ((y i : ℕ) + 1 : ℤ)) } := fun x =>
    let y : Fin t → Fin (p ^ m) := fun i =>
      ⟨((x.1 i : ℕ) + p ^ m - 1) % p ^ m, Nat.mod_lt _ hpm_pos⟩
    have hy_cong : ∀ i : Fin t, (y i : ℕ) + 1 ≡ (x.1 i : ℕ) [MOD p ^ m] := by
      intro i
      dsimp only [y]
      have h1 : (((x.1 i : ℕ) + p ^ m - 1) % p ^ m) + 1 ≡
          ((x.1 i : ℕ) + p ^ m - 1) + 1 [MOD p ^ m] :=
        (Nat.mod_modEq _ _).add_right 1
      have h2 : ((x.1 i : ℕ) + p ^ m - 1) + 1 = (x.1 i : ℕ) + p ^ m := by omega
      rw [h2] at h1
      exact h1.trans Nat.add_modEq_right
    ⟨y, ⟨by
      intro j
      rw [← Int.dvd_iff_emod_eq_zero, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      dsimp only [f]
      simp only [map_sub, map_sum, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C,
        Int.cast_sub, Int.cast_sum, Int.cast_pow, Int.cast_add, Int.cast_natCast, Int.cast_one]
      rw [sub_eq_zero]
      have hsum : (∑ i : Fin t, (((y i : ℕ) : ZMod (p ^ m)) + 1) ^ (h + (j : ℕ))) =
          ∑ i : Fin t, ((x.1 i : ℕ) : ZMod (p ^ m)) ^ (h + (j : ℕ)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        have := (ZMod.natCast_eq_natCast_iff ((y i : ℕ) + 1) (x.1 i : ℕ) (p ^ m)).mpr (hy_cong i)
        simpa using this
      rw [hsum]
      have hmod := (ZMod.natCast_eq_natCast_iff _ (n j) (p ^ m)).mpr (x.2.2 j)
      simpa using hmod, by
      have hjac_y : VKJac t f (fun i => ((y i : ℕ) + 1 : ℤ)) =
          VKJac41 h k t (fun i => (y i : ℕ) + 1) := by
        simpa using hjac_eq (fun i => (y i : ℕ) + 1)
      rw [hjac_y]
      have hcop_y : Nat.Coprime (p ^ m) (VKJac41 h k t (fun i => (y i : ℕ) + 1)).natAbs :=
        VKJac41_coprime_congr (fun i => (hy_cong i).symm) x.2.1
      intro hpdvd
      have hpdvd_nat : p ∣ (VKJac41 h k t (fun i => (y i : ℕ) + 1)).natAbs :=
        Int.natCast_dvd.mp hpdvd
      have hppow : p ∣ p ^ m := dvd_pow_self p (by omega)
      have hpgcd : p ∣ Nat.gcd (p ^ m) (VKJac41 h k t (fun i => (y i : ℕ) + 1)).natAbs :=
        Nat.dvd_gcd hppow hpdvd_nat
      rw [hcop_y.gcd_eq_one] at hpgcd
      exact hp.not_dvd_one hpgcd⟩⟩
  have hshift_inj : Function.Injective shift := by
    intro x₁ x₂ hEq
    apply Subtype.ext
    funext i
    apply Fin.ext
    have hy : ((x₁.1 i : ℕ) + p ^ m - 1) % p ^ m = ((x₂.1 i : ℕ) + p ^ m - 1) % p ^ m :=
      congrArg Fin.val (congrFun (congrArg Subtype.val hEq) i)
    have h1 : (x₁.1 i : ℕ) ≡ ((x₁.1 i : ℕ) + p ^ m - 1) % p ^ m + 1 [MOD p ^ m] := by
      have ha : (((x₁.1 i : ℕ) + p ^ m - 1) % p ^ m) + 1 ≡
          ((x₁.1 i : ℕ) + p ^ m - 1) + 1 [MOD p ^ m] := (Nat.mod_modEq _ _).add_right 1
      have hb : ((x₁.1 i : ℕ) + p ^ m - 1) + 1 = (x₁.1 i : ℕ) + p ^ m := by omega
      rw [hb] at ha
      exact (ha.trans Nat.add_modEq_right).symm
    have h2 : ((x₂.1 i : ℕ) + p ^ m - 1) % p ^ m + 1 ≡ (x₂.1 i : ℕ) [MOD p ^ m] := by
      have ha : (((x₂.1 i : ℕ) + p ^ m - 1) % p ^ m) + 1 ≡
          ((x₂.1 i : ℕ) + p ^ m - 1) + 1 [MOD p ^ m] := (Nat.mod_modEq _ _).add_right 1
      have hb : ((x₂.1 i : ℕ) + p ^ m - 1) + 1 = (x₂.1 i : ℕ) + p ^ m := by omega
      rw [hb] at ha
      exact ha.trans Nat.add_modEq_right
    have h12 : (x₁.1 i : ℕ) ≡ (x₂.1 i : ℕ) [MOD p ^ m] := by
      rw [hy] at h1
      exact h1.trans h2
    change (x₁.1 i : ℕ) % p ^ m = (x₂.1 i : ℕ) % p ^ m at h12
    rwa [Nat.mod_eq_of_lt (x₁.1 i).2, Nat.mod_eq_of_lt (x₂.1 i).2] at h12
  have hle_ns : VKModCountMod k h t (p ^ m) n ≤ VKNonSingularCount t f p m :=
    Fintype.card_le_of_injective shift hshift_inj
  have hns_le : VKNonSingularCount t f p m ≤ ∏ j : Fin t, (h + (j : ℕ)) :=
    vk_non_singular_assembled t f (fun j => h + (j : ℕ)) p m ht1 hp hm hdeg
  have hprod_le : ∏ j : Fin t, (h + (j : ℕ)) ≤ k ^ t := by
    calc ∏ j : Fin t, (h + (j : ℕ))
        ≤ ∏ _j : Fin t, k := Finset.prod_le_prod' fun j _ => by omega
      _ = k ^ t := by simp
  exact le_trans hle_ns (le_trans hns_le hprod_le)

/-! ## Step (d): Prime-factor count bound and final assembly -/

/-- Main modular counting bound `VKLemma41S4ModStatement` (Ford p. 35). -/
theorem vk_lemma41_s4_mod : VKLemma41S4ModStatement := by
  intro k h t s r η P R hyp q hq_supp
  obtain ⟨ht1, _, hr1, hP1, hR1, hη, hQ1, hQr, _, _, _, _⟩ :=
    vk_lemma41_s4_basic k h t s r η P R hyp
  rcases hyp with ⟨hh8, hhk, htk, _, hhr, hrk, _, hR_eq, _, _⟩
  simp only [VKS4WSupport, Finset.mem_filter] at hq_supp
  rcases hq_supp with ⟨hq_smooth, hq_gtQ⟩
  obtain ⟨hq1, hq_le_QR, hq_primes⟩ := (mem_VKSmoothSet (VKS4Q r P * R) R q).mp hq_smooth
  have hP0 : 0 < P := by linarith
  have hq_ne : q ≠ 0 := by omega
  -- Step (a): ⌊P⌋₊ < q^r, so VKModMaxB ≤ q^{(r-h)(r-h+1)/2} * VKModMaxBprime (q^r)
  have hP_lt_qr : P < ((q ^ r : ℕ) : ℝ) := by
    have hpow : (VKS4Q r P) ^ r < (q : ℝ) ^ r :=
      pow_lt_pow_left₀ hq_gtQ (by linarith) (by omega)
    rw [hQr] at hpow
    exact_mod_cast hpow
  have hfloor_lt_qr : ⌊P⌋₊ < q ^ r := by
    have h1 : (⌊P⌋₊ : ℝ) ≤ P := Nat.floor_le hP0.le
    exact_mod_cast (lt_of_le_of_lt h1 hP_lt_qr)
  have hstep_a : VKModMaxB k h t P q ≤
      q ^ ((r - h) * (r - h + 1) / 2) * VKModMaxBprime k h t (q ^ r) :=
    VKModMaxB_le_lift htk hhr hrk hr1 hq1 hfloor_lt_qr
  -- Step (b) + (c): VKModMaxBprime (q^r) ≤ (k^t)^{ω(q)}
  have hqr_fac : q ^ r = ∏ p ∈ q.primeFactors, p ^ (q.factorization p * r) := by
    have hq_fac : ∏ p ∈ q.primeFactors, p ^ (q.factorization p) = q := by
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.factorization_prod_pow_eq_self hq_ne
    conv_lhs => rw [← hq_fac]
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun p _ => by rw [pow_mul]
  have hstep_bc : VKModMaxBprime k h t (q ^ r) ≤ (k ^ t) ^ q.primeFactors.card := by
    unfold VKModMaxBprime
    refine Finset.sup_le fun n _ => ?_
    let n_nat : Fin t → ℕ := fun j => (n j : ℕ)
    change VKModCountMod k h t (q ^ r) n_nat ≤ (k ^ t) ^ q.primeFactors.card
    rw [hqr_fac]
    have hcrt := VKModCountMod_prod_primes (k := k) (h := h) (t := t) q.primeFactors
      (fun p => q.factorization p * r)
      (fun p hp => (Nat.mem_primeFactors.mp hp).1) n_nat
    refine le_trans hcrt ?_
    calc ∏ p ∈ q.primeFactors, VKModCountMod k h t (p ^ (q.factorization p * r)) n_nat
        ≤ ∏ _p ∈ q.primeFactors, k ^ t := by
          refine Finset.prod_le_prod' fun p hp => ?_
          have hpm := Nat.mem_primeFactors.mp hp
          have hfac_pos : 1 ≤ q.factorization p :=
            Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by simpa using hp))
          exact VKModCountMod_prime_pow_le (by omega) ht1 htk hpm.1
            (Nat.mul_pos hfac_pos (by omega)) _
      _ = (k ^ t) ^ q.primeFactors.card := by simp
  -- Step (d): ω(q) ≤ 2/(rη) + 2
  have homega_le : (q.primeFactors.card : ℝ) ≤ 2 * (1 / ((r : ℝ) * η) + 1) := by
    have hsqrt_le : (Real.sqrt R) ^ q.primeFactors.card ≤ (q : ℝ) := by
      have hprod_le_q : (∏ p ∈ q.primeFactors, p : ℕ) ≤ q :=
        Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd q)
      have hprod_le_q_real : ∏ p ∈ q.primeFactors, (p : ℝ) ≤ (q : ℝ) := by
        rw [← Nat.cast_prod]
        exact_mod_cast hprod_le_q
      have h1 : (Real.sqrt R) ^ q.primeFactors.card ≤ ∏ p ∈ q.primeFactors, (p : ℝ) := by
        rw [← Finset.prod_const]
        refine Finset.prod_le_prod (fun _ _ => Real.sqrt_nonneg R) fun p hp => ?_
        have hpm := Nat.mem_primeFactors.mp hp
        exact (hq_primes p hpm.1 hpm.2.1).1.le
      exact le_trans h1 hprod_le_q_real
    have hq_le_real : (q : ℝ) ≤ VKS4Q r P * R := by
      have hQR_nonneg : 0 ≤ VKS4Q r P * R := mul_nonneg (by linarith) (by linarith)
      exact le_trans (by exact_mod_cast hq_le_QR) (Nat.floor_le hQR_nonneg)
    have hlhs : (Real.sqrt R) ^ q.primeFactors.card =
        P ^ ((q.primeFactors.card : ℝ) * (η / 2)) := by
      rw [Real.sqrt_eq_rpow, hR_eq, ← Real.rpow_mul hP0.le, ← Real.rpow_natCast,
        ← Real.rpow_mul hP0.le]
      congr 1
      ring
    have hrhs : VKS4Q r P * R = P ^ (1 / (r : ℝ) + η) := by
      unfold VKS4Q
      rw [hR_eq, ← Real.rpow_add hP0]
    have hpow_le : P ^ ((q.primeFactors.card : ℝ) * (η / 2)) ≤ P ^ (1 / (r : ℝ) + η) := by
      rw [← hlhs, ← hrhs]
      exact le_trans hsqrt_le hq_le_real
    have hexp_le : (q.primeFactors.card : ℝ) * (η / 2) ≤ 1 / (r : ℝ) + η :=
      (Real.rpow_le_rpow_left_iff hP1).mp hpow_le
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
    have h2 : (q.primeFactors.card : ℝ) ≤ (1 / (r : ℝ) + η) * (2 / η) := by
      have hpos : 0 < 2 / η := div_pos (by norm_num) hη
      have hmul := mul_le_mul_of_nonneg_right hexp_le hpos.le
      have hcancel : (q.primeFactors.card : ℝ) * (η / 2) * (2 / η) = (q.primeFactors.card : ℝ) := by
        field_simp [hη.ne']
      linarith
    have h3 : (1 / (r : ℝ) + η) * (2 / η) = 2 * (1 / ((r : ℝ) * η) + 1) := by
      field_simp [hη.ne', hr_pos.ne']
      ring
    linarith
  -- Final assembly in ℝ
  have hcomb_nat : VKModMaxB k h t P q ≤
      q ^ ((r - h) * (r - h + 1) / 2) * (k ^ t) ^ q.primeFactors.card :=
    le_trans hstep_a (Nat.mul_le_mul_left _ hstep_bc)
  have hcomb_real : (VKModMaxB k h t P q : ℝ) ≤
      ((q : ℝ) ^ ((r - h) * (r - h + 1) / 2)) * (((k : ℝ) ^ t) ^ q.primeFactors.card) := by
    exact_mod_cast hcomb_nat
  have htri_cast : (((r - h) * (r - h + 1) / 2 : ℕ) : ℝ) =
      ((r : ℝ) - (h : ℝ)) * ((r : ℝ) - (h : ℝ) + 1) / 2 := by
    have heven : 2 ∣ (r - h) * (r - h + 1) := Nat.even_mul_succ_self (r - h) |>.two_dvd
    rw [Nat.cast_div heven (by norm_num)]
    push_cast [Nat.cast_sub hhr]
    ring
  have hq_pow_eq : ((q : ℝ) ^ ((r - h) * (r - h + 1) / 2)) =
      (q : ℝ) ^ (((r : ℝ) - (h : ℝ)) * ((r : ℝ) - (h : ℝ) + 1) / 2) := by
    rw [← htri_cast, Real.rpow_natCast]
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hk_pow_le : (((k : ℝ) ^ t) ^ q.primeFactors.card) ≤
      (k : ℝ) ^ (2 * (t : ℝ) * (1 / ((r : ℝ) * η) + 1)) := by
    rw [← pow_mul, ← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le hk_ge1 ?_
    push_cast
    have ht_nonneg : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    have := mul_le_mul_of_nonneg_left homega_le ht_nonneg
    linarith
  have hq_pow_nonneg : 0 ≤ (q : ℝ) ^ (((r : ℝ) - (h : ℝ)) * ((r : ℝ) - (h : ℝ) + 1) / 2) :=
    Real.rpow_nonneg (Nat.cast_nonneg q) _
  calc (VKModMaxB k h t P q : ℝ)
      ≤ ((q : ℝ) ^ ((r - h) * (r - h + 1) / 2)) * (((k : ℝ) ^ t) ^ q.primeFactors.card) := hcomb_real
    _ = (q : ℝ) ^ (((r : ℝ) - (h : ℝ)) * ((r : ℝ) - (h : ℝ) + 1) / 2) *
          (((k : ℝ) ^ t) ^ q.primeFactors.card) := by rw [hq_pow_eq]
    _ ≤ (q : ℝ) ^ (((r : ℝ) - (h : ℝ)) * ((r : ℝ) - (h : ℝ) + 1) / 2) *
          (k : ℝ) ^ (2 * (t : ℝ) * (1 / ((r : ℝ) * η) + 1)) :=
        mul_le_mul_of_nonneg_left hk_pow_le hq_pow_nonneg
    _ = (k : ℝ) ^ (2 * (t : ℝ) * (1 / ((r : ℝ) * η) + 1)) *
          (q : ℝ) ^ (((r : ℝ) - (h : ℝ)) * ((r : ℝ) - (h : ℝ) + 1) / 2) := mul_comm _ _

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
