import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.Lemma41Statement

noncomputable section

open scoped BigOperators Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-! # Ford Lemma 4.1 (`S₄` case): shared definitions and hypothesis consequences

This module provides the shared definitions, statement pins, and elementary hypothesis
consequences for the `S₄` case of Ford's Lemma 4.1 (Kevin Ford, *Vinogradov's integral and
bounds for the Riemann zeta function*, Proc. London Math. Soc. (3) 85 (2002), 565–633,
pp. 34–35; `docs/shared/notes/M02D6C2A1CBD-split-plan.md` §2.3).
-/

/-! ## Parameter `Q = P^{1/r}` and the smooth divisor support -/

/-- `Q = P^{1/r}` (Ford p. 34). -/
def VKS4Q (r : ℕ) (P : ℝ) : ℝ := P ^ ((1 : ℝ) / (r : ℝ))

/-- Support of the `q`-sum in Ford (4.8): `{q ∈ C(QR, R) : q > Q}`. -/
def VKS4WSupport (r : ℕ) (P R : ℝ) : Finset ℕ :=
  (VKSmoothSet (VKS4Q r P * R) R).filter (fun q => VKS4Q r P < (q : ℝ))

/-- Every `q ∈ VKS4WSupport r P R` lies in the pinned range `Finset.Ioc ⌊Q⌋₊ ⌊QR⌋₊`. -/
theorem VKS4WSupport_subset_Ioc {r : ℕ} {P R : ℝ} (hQ : 0 ≤ VKS4Q r P) :
    VKS4WSupport r P R ⊆ Finset.Ioc ⌊VKS4Q r P⌋₊ ⌊VKS4Q r P * R⌋₊ := by
  intro q hq
  simp only [VKS4WSupport, Finset.mem_filter] at hq
  rcases hq with ⟨hsmooth, hgt⟩
  obtain ⟨_, hle, _⟩ := (mem_VKSmoothSet (VKS4Q r P * R) R q).mp hsmooth
  refine Finset.mem_Ioc.mpr ⟨?_, hle⟩
  exact Nat.floor_lt hQ |>.mpr hgt

/-! ## Extended-system tuples `VKS4Tuple` and count `T` -/

/-- Datum `(x, y, q, p, u, v)` for the extended system in Ford p. 34 (`S₄ ≤ T`). -/
structure VKS4Tuple (t s r : ℕ) (P R : ℝ) where
  x : Fin t → VKSmoothSet P R
  y : Fin t → VKSmoothSet P R
  q : Fin (s - t) → VKS4WSupport r P R
  p : Fin (s - t) → VKS4WSupport r P R
  u : Fin (s - t) → VKSmoothSet P R
  v : Fin (s - t) → VKSmoothSet P R

instance instFintypeVKS4Tuple (t s r : ℕ) (P R : ℝ) : Fintype (VKS4Tuple t s r P R) :=
  Fintype.ofEquiv
    ((Fin t → VKSmoothSet P R) × (Fin t → VKSmoothSet P R) ×
     (Fin (s - t) → VKS4WSupport r P R) × (Fin (s - t) → VKS4WSupport r P R) ×
     (Fin (s - t) → VKSmoothSet P R) × (Fin (s - t) → VKSmoothSet P R))
    { toFun := fun ⟨x, y, q, p, u, v⟩ => ⟨x, y, q, p, u, v⟩
      invFun := fun τ => (τ.x, τ.y, τ.q, τ.p, τ.u, τ.v)
      left_inv := fun ⟨_, _, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _, _⟩ => rfl }

/-- Validity predicate for an extended-system tuple `τ : VKS4Tuple t s r P R`. -/
def VKS4Tuple.OK {t s r : ℕ} {P R : ℝ} (k h : ℕ) (τ : VKS4Tuple t s r P R) : Prop :=
  (∀ i : Fin (s - t), (τ.u i : ℕ) ∈ VKSmoothSet (P / ((τ.q i : ℕ) : ℝ)) R) ∧
  (∀ i : Fin (s - t), (τ.v i : ℕ) ∈ VKSmoothSet (P / ((τ.p i : ℕ) : ℝ)) R) ∧
  (∀ i : Fin (s - t), Nat.Coprime (τ.q i : ℕ) (VKJac41 h k t (fun a => (τ.x a : ℕ))).natAbs) ∧
  (∀ i : Fin (s - t), Nat.Coprime (τ.p i : ℕ) (VKJac41 h k t (fun a => (τ.y a : ℕ))).natAbs) ∧
  (∀ j ∈ Finset.Icc h k,
    ∑ a : Fin t, ((τ.x a : ℕ) ^ j) + ∑ i : Fin (s - t), (((τ.q i : ℕ) * (τ.u i : ℕ)) ^ j) =
      ∑ a : Fin t, ((τ.y a : ℕ) ^ j) + ∑ i : Fin (s - t), (((τ.p i : ℕ) * (τ.v i : ℕ)) ^ j))

/-- `T`: number of valid extended-system solutions (Ford p. 34). -/
def VKLemma41T (k h t s r : ℕ) (P R : ℝ) : ℕ :=
  Fintype.card { τ : VKS4Tuple t s r P R // τ.OK k h }

/-! ## Weighted-system tuples `VKWTuple`, count `W(q)` (4.7), and sum (4.8) -/

/-- Datum `(x, y, u, v)` for the weighted system (4.7) with parameter `q`. -/
structure VKWTuple (t s : ℕ) (P R : ℝ) (q : ℕ) where
  x : Fin t → VKSmoothSet P R
  y : Fin t → VKSmoothSet P R
  u : Fin (s - t) → VKSmoothSet (P / (q : ℝ)) R
  v : Fin (s - t) → VKSmoothSet (P / (q : ℝ)) R

instance instFintypeVKWTuple (t s : ℕ) (P R : ℝ) (q : ℕ) : Fintype (VKWTuple t s P R q) :=
  Fintype.ofEquiv
    ((Fin t → VKSmoothSet P R) × (Fin t → VKSmoothSet P R) ×
     (Fin (s - t) → VKSmoothSet (P / (q : ℝ)) R) × (Fin (s - t) → VKSmoothSet (P / (q : ℝ)) R))
    { toFun := fun ⟨x, y, u, v⟩ => ⟨x, y, u, v⟩
      invFun := fun τ => (τ.x, τ.y, τ.u, τ.v)
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }

/-- Validity predicate for a weighted-system tuple `τ : VKWTuple t s P R q`. -/
def VKWTuple.OK {t s : ℕ} {P R : ℝ} {q : ℕ} (k h : ℕ) (τ : VKWTuple t s P R q) : Prop :=
  Nat.Coprime q (VKJac41 h k t (fun a => (τ.x a : ℕ))).natAbs ∧
  Nat.Coprime q (VKJac41 h k t (fun a => (τ.y a : ℕ))).natAbs ∧
  (∀ j ∈ Finset.Icc h k,
    ∑ a : Fin t, ((τ.x a : ℕ) ^ j) + q ^ j * ∑ i : Fin (s - t), ((τ.u i : ℕ) ^ j) =
      ∑ a : Fin t, ((τ.y a : ℕ) ^ j) + q ^ j * ∑ i : Fin (s - t), ((τ.v i : ℕ) ^ j))

/-- `W(q)`: weighted-system solution count (Ford (4.7), p. 34). -/
def VKLemma41W (k h t s : ℕ) (P R : ℝ) (q : ℕ) : ℕ :=
  Fintype.card { τ : VKWTuple t s P R q // τ.OK k h }

/-- The sum `∑_{q ∈ VKS4WSupport} W(q)^{1/(2s-2t)}` in Ford (4.8). -/
def VKS4WSum (k h t s r : ℕ) (P R : ℝ) : ℝ :=
  ∑ q ∈ VKS4WSupport r P R,
    (VKLemma41W k h t s P R q : ℝ) ^ (1 / (2 * (s : ℝ) - 2 * (t : ℝ)))

/-! ## Congruence counts `B(m)`, `B'(n; N)` and their maxima -/

/-- `B(m)`: number of `x ∈ [1, ⌊P⌋]^t` with `(q, J(x)) = 1` and
`∑_i x_i^{h+j} ≡ m_j (mod q^{h+j})` for `0 ≤ j < t` (Ford p. 35). -/
def VKModCountB (k h t : ℕ) (P : ℝ) (q : ℕ) (m : Fin t → ℕ) : ℕ :=
  Fintype.card { x : Fin t → Finset.Icc 1 ⌊P⌋₊ //
    Nat.Coprime q (VKJac41 h k t (fun i => (x i : ℕ))).natAbs ∧
    ∀ j : Fin t, (∑ i : Fin t, ((x i : ℕ) ^ (h + (j : ℕ)))) ≡ m j [MOD q ^ (h + (j : ℕ))] }

/-- Maximum of `B(m)` over all residue vectors `m : Fin t → Fin (q^k)`. -/
def VKModMaxB (k h t : ℕ) (P : ℝ) (q : ℕ) : ℕ :=
  (Finset.univ : Finset (Fin t → Fin (q ^ k))).sup
    (fun m => VKModCountB k h t P q (fun j => (m j : ℕ)))

/-- `B'(n; N)`: number of `x ∈ (Fin N)^t` with `(N, J(x)) = 1` and
`∑_i x_i^{h+j} ≡ n_j (mod N)` for `0 ≤ j < t` (Ford p. 35). -/
def VKModCountMod (k h t N : ℕ) (n : Fin t → ℕ) : ℕ :=
  Fintype.card { x : Fin t → Fin N //
    Nat.Coprime N (VKJac41 h k t (fun i => (x i : ℕ))).natAbs ∧
    ∀ j : Fin t, (∑ i : Fin t, ((x i : ℕ) ^ (h + (j : ℕ)))) ≡ n j [MOD N] }

/-- Maximum of `B'(n; N)` over all residue vectors `n : Fin t → Fin N`. -/
def VKModMaxBprime (k h t N : ℕ) : ℕ :=
  (Finset.univ : Finset (Fin t → Fin N)).sup
    (fun n => VKModCountMod k h t N (fun j => (n j : ℕ)))

/-- Any residue vector `m : Fin t → ℕ` has `B(m) ≤ VKModMaxB` whenever `q ≥ 1` and
`t + h = k + 1`. -/
theorem VKModCountB_le_VKModMaxB {k h t q : ℕ} {P : ℝ} (htk : t + h = k + 1) (hq : 1 ≤ q)
    (m : Fin t → ℕ) : VKModCountB k h t P q m ≤ VKModMaxB k h t P q := by
  have hqk : 0 < q ^ k := pow_pos (by omega) k
  let m' : Fin t → Fin (q ^ k) := fun j => ⟨m j % q ^ k, Nat.mod_lt _ hqk⟩
  have heq : VKModCountB k h t P q m = VKModCountB k h t P q (fun j => (m' j : ℕ)) := by
    unfold VKModCountB
    refine Fintype.card_congr (Equiv.subtypeEquivRight ?_)
    intro x
    refine and_congr_right fun _ => forall_congr' fun j => ?_
    have hjle : h + (j : ℕ) ≤ k := by omega
    have hdvd : q ^ (h + (j : ℕ)) ∣ q ^ k := pow_dvd_pow q hjle
    have hmod : (m' j : ℕ) ≡ m j [MOD q ^ (h + (j : ℕ))] :=
      (Nat.mod_modEq (m j) (q ^ k)).of_dvd hdvd
    exact ⟨fun h1 => h1.trans hmod.symm, fun h1 => h1.trans hmod⟩
  rw [heq]
  exact Finset.le_sup (f := fun m : Fin t → Fin (q ^ k) =>
    VKModCountB k h t P q (fun j => (m j : ℕ))) (Finset.mem_univ m')

/-- Any residue vector `n : Fin t → ℕ` has `B'(n; N) ≤ VKModMaxBprime` whenever `N ≥ 1`. -/
theorem VKModCountMod_le_VKModMaxBprime {k h t N : ℕ} (hN : 1 ≤ N) (n : Fin t → ℕ) :
    VKModCountMod k h t N n ≤ VKModMaxBprime k h t N := by
  have hNpos : 0 < N := by omega
  let n' : Fin t → Fin N := fun j => ⟨n j % N, Nat.mod_lt _ hNpos⟩
  have heq : VKModCountMod k h t N n = VKModCountMod k h t N (fun j => (n' j : ℕ)) := by
    unfold VKModCountMod
    refine Fintype.card_congr (Equiv.subtypeEquivRight ?_)
    intro x
    refine and_congr_right fun _ => forall_congr' fun j => ?_
    have hmod : (n' j : ℕ) ≡ n j [MOD N] := Nat.mod_modEq (n j) N
    exact ⟨fun h1 => h1.trans hmod.symm, fun h1 => h1.trans hmod⟩
  rw [heq]
  exact Finset.le_sup (f := fun n : Fin t → Fin N =>
    VKModCountMod k h t N (fun j => (n j : ℕ))) (Finset.mem_univ n')

/-! ## Statement pins for the `S₄` split cards -/

/-- Elementary consequences of `VKLemma41Hyp` used throughout the `S₄` proof. -/
def VKLemma41S4BasicStatement : Prop :=
  ∀ (k h t s r : ℕ) (η P R : ℝ), VKLemma41Hyp k h t s r η P R →
    1 ≤ t ∧ 2 ≤ s ∧ 1 ≤ r ∧ 1 < P ∧ 1 < R ∧ 0 < η ∧
    1 < VKS4Q r P ∧ (VKS4Q r P) ^ r = P ∧
    (k : ℝ) < Real.sqrt R ∧ 1 ∈ VKSmoothSet P R ∧
    0 < (VKSmoothSet P R).card ∧ ((VKSmoothSet P R).card : ℝ) ≤ P

/-- Statement pin for `M02D6C2A1CBD_S4DIV`: smooth-divisor extraction `S₄ ≤ T`. -/
def VKLemma41S4ExtractStatement : Prop :=
  ∀ (k h t s r : ℕ) (η P R : ℝ), VKLemma41Hyp k h t s r η P R →
    VKLemma41S4 k h t s r P R ≤ VKLemma41T k h t s r P R

/-- Statement pin for `M02D6C2A1CBD_S4HOLDER`: Hölder bound (4.8). -/
def VKLemma41S4HolderStatement : Prop :=
  ∀ (k h t s r : ℕ) (η P R : ℝ), VKLemma41Hyp k h t s r η P R →
    (VKLemma41T k h t s r P R : ℝ) ≤
      (VKS4WSum k h t s r P R) ^ (2 * (s : ℝ) - 2 * (t : ℝ))

/-- Statement pin for `M02D6C2A1CBD_S4ZRD`: ZRD reduction for `W(q)`. -/
def VKLemma41S4ZRDStatement : Prop :=
  ∀ (k h t s r : ℕ) (η P R : ℝ), VKLemma41Hyp k h t s r η P R →
    ∀ q : ℕ, 1 ≤ q →
      VKLemma41W k h t s P R q ≤
        (VKSmoothSet P R).card ^ t * VKModMaxB k h t P q *
          VKIncompleteCount (s - t) k h (VKSmoothSet (P / (q : ℝ)) R)

/-- Statement pin for `M02D6C2A1CBD_S4MOD`: modular counting bound for `VKModMaxB`. -/
def VKLemma41S4ModStatement : Prop :=
  ∀ (k h t s r : ℕ) (η P R : ℝ), VKLemma41Hyp k h t s r η P R →
    ∀ q ∈ VKS4WSupport r P R,
      (VKModMaxB k h t P q : ℝ) ≤
        (k : ℝ) ^ (2 * (t : ℝ) * (1 / ((r : ℝ) * η) + 1)) *
          (q : ℝ) ^ (((r : ℝ) - (h : ℝ)) * ((r : ℝ) - (h : ℝ) + 1) / 2)

/-! ## Proof of `vk_lemma41_s4_basic` -/

/-- Proof of all elementary consequences of `VKLemma41Hyp` pinned in
`VKLemma41S4BasicStatement`. -/
theorem vk_lemma41_s4_basic : VKLemma41S4BasicStatement := by
  intro k h t s r η P R hyp
  rcases hyp with ⟨hh8, hhk, htk, hts, hhr, hrk, hPgt, hR_eq, hk2R, _⟩
  have ht1 : 1 ≤ t := by omega
  have hs2 : 2 ≤ s := by omega
  have hr1 : 1 ≤ r := by omega
  have h8s_gt1 : (1 : ℝ) < 8 * (s : ℝ) := by
    have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs2
    linarith
  have hP1 : 1 < P := by
    have hpow : (1 : ℝ) < (8 * (s : ℝ)) ^ 20 := one_lt_pow₀ h8s_gt1 (by norm_num)
    linarith
  have hP0 : 0 < P := by linarith
  have hk8 : (8 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 8 ≤ k by omega)
  have hR1 : 1 < R := by
    have : (1 : ℝ) < (k : ℝ) ^ 2 := by nlinarith
    linarith
  have hη : 0 < η := by
    by_contra hle
    push_neg at hle
    have hRle : R ≤ 1 := by
      rw [hR_eq]
      exact Real.rpow_le_one_of_one_le_of_nonpos hP1.le hle
    linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hQ1 : 1 < VKS4Q r P := by
    unfold VKS4Q
    exact Real.one_lt_rpow hP1 (one_div_pos.mpr hr_pos)
  have hQr : (VKS4Q r P) ^ r = P := by
    unfold VKS4Q
    rw [← Real.rpow_natCast, ← Real.rpow_mul hP0.le]
    have hrne : (r : ℝ) ≠ 0 := hr_pos.ne'
    rw [one_div_mul_cancel hrne, Real.rpow_one]
  have hksqrt : (k : ℝ) < Real.sqrt R := by
    exact Real.lt_sqrt_of_sq_lt hk2R
  have h1mem : 1 ∈ VKSmoothSet P R := by
    rw [mem_VKSmoothSet]
    refine ⟨le_rfl, ?_, fun p hp hdvd => absurd hdvd hp.not_dvd_one⟩
    exact (Nat.one_le_floor_iff P).mpr hP1.le
  have hcard_pos : 0 < (VKSmoothSet P R).card :=
    Finset.card_pos.mpr ⟨1, h1mem⟩
  have hcard_le : ((VKSmoothSet P R).card : ℝ) ≤ P := by
    have h1 : ((VKSmoothSet P R).card : ℝ) ≤ (⌊P⌋₊ : ℝ) := by
      exact_mod_cast VKSmoothSet_card_le P R
    exact le_trans h1 (Nat.floor_le hP0.le)
  exact ⟨ht1, hs2, hr1, hP1, hR1, hη, hQ1, hQr, hksqrt, h1mem, hcard_pos, hcard_le⟩

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
