import Mathlib

set_option maxHeartbeats 1600000

noncomputable section

open scoped BigOperators
open Classical Polynomial

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-- Ford's `B_s(w)`: the set of `s`-tuples over `R` with prescribed power sums `w`. -/
def VKFibre {R : Type*} [CommRing R] [Fintype R] [DecidableEq R] (s d : Nat) (w : Fin d -> R) :
    Finset (Fin s -> R) :=
  Finset.univ.filter (fun c => ∀ j : Fin d, ∑ i : Fin s, (c i) ^ ((j : Nat) + 1) = w j)

section NewtonGirard

variable {p : ℕ} [Fact p.Prime]

private def monicRootPoly {k : ℕ} (a : Fin k → ZMod p) : (ZMod p)[X] :=
  ∏ i : Fin k, (X - C (a i))

private lemma monicRootPoly_monic {k : ℕ} (a : Fin k → ZMod p) :
    (monicRootPoly a).Monic := by
  unfold monicRootPoly
  exact Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C (a i))

private lemma monicRootPoly_natDegree {k : ℕ} (a : Fin k → ZMod p) :
    (monicRootPoly a).natDegree = k := by
  unfold monicRootPoly
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C (a i))]
  simp [Polynomial.natDegree_X_sub_C]

private lemma monicRootPoly_coeff_top {k : ℕ} (a : Fin k → ZMod p) :
    (monicRootPoly a).coeff k = 1 := by
  have hlead := (monicRootPoly_monic a).leadingCoeff
  rw [Polynomial.leadingCoeff, monicRootPoly_natDegree a] at hlead
  exact hlead

private lemma monicRootPoly_eval_eq_zero {k : ℕ} (a : Fin k → ZMod p) (i : Fin k) :
    (monicRootPoly a).eval (a i) = 0 := by
  unfold monicRootPoly
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

private lemma derivative_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → (ZMod p)[X]) :
    (∏ i ∈ s, f i).derivative = ∑ i ∈ s, (∏ l ∈ s.erase i, f l) * (f i).derivative := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Polynomial.derivative_mul, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, mul_comm (f a).derivative, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hia : i ≠ a := fun h => ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hia.symm, Finset.prod_insert (by simp [ha]), mul_assoc]

private lemma monicRootPoly_erase_coeff {k : ℕ} (a : Fin k → ZMod p) (i : Fin k) :
    ∀ m : ℕ, m < k →
      (∏ l ∈ Finset.univ.erase i, (X - C (a l))).coeff (k - 1 - m) =
        ∑ j ∈ Finset.range (m + 1), (monicRootPoly a).coeff (k - (m - j)) * (a i) ^ j := by
  intro m
  induction m with
  | zero =>
    intro hk
    simp only [Nat.sub_zero, Nat.zero_add, Finset.range_one, Finset.sum_singleton, pow_zero,
      mul_one, monicRootPoly_coeff_top]
    set Q : (ZMod p)[X] := ∏ l ∈ Finset.univ.erase i, (X - C (a l))
    have hQmon : Q.Monic :=
      Polynomial.monic_prod_of_monic _ _ (fun l _ => Polynomial.monic_X_sub_C (a l))
    have hQdeg : Q.natDegree = k - 1 := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun l _ => Polynomial.monic_X_sub_C (a l))]
      simp [Polynomial.natDegree_X_sub_C, Finset.card_erase_of_mem (Finset.mem_univ i)]
    have hlead := hQmon.leadingCoeff
    rw [Polynomial.leadingCoeff, hQdeg] at hlead
    exact hlead
  | succ m ih =>
    intro hmk
    have hm : m < k := Nat.lt_of_succ_lt hmk
    set Q : (ZMod p)[X] := ∏ l ∈ Finset.univ.erase i, (X - C (a l))
    have hprod : monicRootPoly a = (X - C (a i)) * Q := by
      unfold monicRootPoly
      rw [← Finset.mul_prod_erase Finset.univ (fun l => X - C (a l)) (Finset.mem_univ i)]
    have hidx : k - 1 - m = (k - 1 - (m + 1)) + 1 := by omega
    have hcoeff : (monicRootPoly a).coeff (k - 1 - m) =
        Q.coeff (k - 1 - (m + 1)) - a i * Q.coeff (k - 1 - m) := by
      rw [hprod, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      conv_lhs => rw [hidx]
      rw [Polynomial.coeff_X_mul, ← hidx]
    have hQnext : Q.coeff (k - 1 - (m + 1)) =
        (monicRootPoly a).coeff (k - (m + 1)) + a i * Q.coeff (k - 1 - m) := by
      have hk1 : k - (m + 1) = k - 1 - m := by omega
      rw [hk1]
      rw [hcoeff]
      ring
    rw [hQnext, ih hm, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_range_succ']
    have h0 : (monicRootPoly a).coeff (k - (m + 1 - 0)) * (a i) ^ 0 =
        (monicRootPoly a).coeff (k - (m + 1)) := by simp
    rw [h0, add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    have hsub : m + 1 - (j + 1) = m - j := by omega
    rw [hsub, pow_succ']
    ring

/-- Newton–Girard recurrence for `P_a(X) = ∏ i, (X - a_i)` and `1 ≤ m ≤ k`:
`-(m : ZMod p) * P_a.coeff (k - m) = ∑ j ∈ Icc 1 m, P_a.coeff (k - (m - j)) * ∑ i, (a i)^j`. -/
private lemma newton_girard_coeff {k : ℕ} (a : Fin k → ZMod p) {m : ℕ}
    (hm1 : 1 ≤ m) (hmk : m ≤ k) :
    -(m : ZMod p) * (monicRootPoly a).coeff (k - m) =
      ∑ j ∈ Finset.Icc 1 m,
        (monicRootPoly a).coeff (k - (m - j)) * (∑ i : Fin k, (a i) ^ j) := by
  by_cases hlt : m < k
  · have hderiv : (monicRootPoly a).derivative =
        ∑ i : Fin k, ∏ l ∈ Finset.univ.erase i, (X - C (a l)) := by
      unfold monicRootPoly
      rw [derivative_finset_prod]
      apply Finset.sum_congr rfl
      intro i _
      simp
    have hLHS : ((monicRootPoly a).derivative).coeff (k - 1 - m) =
        ((k - m : ℕ) : ZMod p) * (monicRootPoly a).coeff (k - m) := by
      rw [Polynomial.coeff_derivative]
      have hidx : k - 1 - m + 1 = k - m := by omega
      have hcast : ((k - 1 - m : ℕ) : ZMod p) + 1 = ((k - m : ℕ) : ZMod p) := by
        have h : ((k - 1 - m + 1 : ℕ) : ZMod p) = ((k - m : ℕ) : ZMod p) := by
          rw [hidx]
        rwa [Nat.cast_add, Nat.cast_one] at h
      rw [hidx, mul_comm, hcast]
    have hRHS : ((monicRootPoly a).derivative).coeff (k - 1 - m) =
        ∑ i : Fin k, ∑ j ∈ Finset.range (m + 1),
          (monicRootPoly a).coeff (k - (m - j)) * (a i) ^ j := by
      rw [hderiv, Polynomial.finset_sum_coeff]
      apply Finset.sum_congr rfl
      intro i _
      exact monicRootPoly_erase_coeff a i m hlt
    have hswap :
        ∑ i : Fin k, ∑ j ∈ Finset.range (m + 1),
          (monicRootPoly a).coeff (k - (m - j)) * (a i) ^ j =
        (k : ZMod p) * (monicRootPoly a).coeff (k - m) +
          ∑ j ∈ Finset.Icc 1 m,
            (monicRootPoly a).coeff (k - (m - j)) * (∑ i : Fin k, (a i) ^ j) := by
      rw [Finset.sum_comm]
      rw [Finset.sum_range_succ']
      have h0 : ∑ i : Fin k, (monicRootPoly a).coeff (k - (m - 0)) * (a i) ^ 0 =
          (k : ZMod p) * (monicRootPoly a).coeff (k - m) := by
        simp
      rw [h0, add_comm]
      congr 1
      have hrange :
          ∑ j ∈ Finset.range m, ∑ i : Fin k,
              (monicRootPoly a).coeff (k - (m - (j + 1))) * (a i) ^ (j + 1) =
            ∑ j ∈ Finset.Icc 1 m, ∑ i : Fin k,
              (monicRootPoly a).coeff (k - (m - j)) * (a i) ^ j := by
        refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
        · intro j hj
          dsimp only
          rw [Finset.mem_range] at hj
          rw [Finset.mem_Icc]
          omega
        · intro j₁ _ j₂ _ h
          dsimp only at h
          omega
        · intro b hb
          rw [Finset.mem_Icc] at hb
          refine ⟨b - 1, ?_, ?_⟩
          · rw [Finset.mem_range]
            omega
          · dsimp only
            omega
        · intro j _
          rfl
      rw [hrange]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.mul_sum]
    have heq : ((k - m : ℕ) : ZMod p) * (monicRootPoly a).coeff (k - m) =
        (k : ZMod p) * (monicRootPoly a).coeff (k - m) +
          ∑ j ∈ Finset.Icc 1 m,
            (monicRootPoly a).coeff (k - (m - j)) * (∑ i : Fin k, (a i) ^ j) := by
      rw [← hLHS, hRHS, hswap]
    have hcast : ((k - m : ℕ) : ZMod p) = (k : ZMod p) - (m : ZMod p) := Nat.cast_sub hmk
    rw [hcast] at heq
    linear_combination heq
  · have hmeq : m = k := by omega
    subst m
    have hsum_zero : ∑ i : Fin k, (monicRootPoly a).eval (a i) = 0 :=
      Finset.sum_eq_zero (fun i _ => monicRootPoly_eval_eq_zero a i)
    have heval : ∀ i : Fin k,
        (monicRootPoly a).eval (a i) =
          ∑ j ∈ Finset.range (k + 1), (monicRootPoly a).coeff j * (a i) ^ j := by
      intro i
      rw [Polynomial.eval_eq_sum_range, monicRootPoly_natDegree]
    simp_rw [heval] at hsum_zero
    rw [Finset.sum_comm, Finset.sum_range_succ'] at hsum_zero
    have h0 : ∑ i : Fin k, (monicRootPoly a).coeff 0 * (a i) ^ 0 =
        (k : ZMod p) * (monicRootPoly a).coeff 0 := by simp
    rw [h0] at hsum_zero
    have hrange :
        ∑ j ∈ Finset.range k, ∑ i : Fin k,
            (monicRootPoly a).coeff (j + 1) * (a i) ^ (j + 1) =
          ∑ j ∈ Finset.Icc 1 k,
            (monicRootPoly a).coeff (k - (k - j)) * (∑ i : Fin k, (a i) ^ j) := by
      refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
      · intro j hj
        dsimp only
        rw [Finset.mem_range] at hj
        rw [Finset.mem_Icc]
        omega
      · intro j₁ _ j₂ _ h
        dsimp only at h
        omega
      · intro b hb
        rw [Finset.mem_Icc] at hb
        refine ⟨b - 1, ?_, ?_⟩
        · rw [Finset.mem_range]
          omega
        · dsimp only
          omega
      · intro j hj
        dsimp only
        rw [Finset.mem_range] at hj
        have hkk : k - (k - (j + 1)) = j + 1 := by omega
        rw [hkk, ← Finset.mul_sum]
    rw [hrange] at hsum_zero
    simp only [Nat.sub_self]
    linear_combination -hsum_zero

private lemma monicRootPoly_eq_of_power_sums_eq {k : ℕ} (hkp : k < p) (a b : Fin k → ZMod p)
    (hpow : ∀ j : Fin k, ∑ i : Fin k, (a i) ^ (j.val + 1) = ∑ i : Fin k, (b i) ^ (j.val + 1)) :
    monicRootPoly a = monicRootPoly b := by
  have hpow' : ∀ j : ℕ, 1 ≤ j → j ≤ k →
      ∑ i : Fin k, (a i) ^ j = ∑ i : Fin k, (b i) ^ j := by
    intro j hj1 hjk
    have h := hpow ⟨j - 1, by omega⟩
    have hj : j - 1 + 1 = j := by omega
    simpa [hj] using h
  have hcoeff_m : ∀ m : ℕ, m ≤ k →
      (monicRootPoly a).coeff (k - m) = (monicRootPoly b).coeff (k - m) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hmk
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · simp [monicRootPoly_coeff_top]
      · have hm1 : 1 ≤ m := hmpos
        have ha := newton_girard_coeff a hm1 hmk
        have hb := newton_girard_coeff b hm1 hmk
        have hsum_eq :
            ∑ j ∈ Finset.Icc 1 m,
                (monicRootPoly a).coeff (k - (m - j)) * (∑ i : Fin k, (a i) ^ j) =
              ∑ j ∈ Finset.Icc 1 m,
                (monicRootPoly b).coeff (k - (m - j)) * (∑ i : Fin k, (b i) ^ j) := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [Finset.mem_Icc] at hj
          rw [ih (m - j) (by omega) (by omega), hpow' j hj.1 (by omega)]
        have hneg : -(m : ZMod p) * (monicRootPoly a).coeff (k - m) =
            -(m : ZMod p) * (monicRootPoly b).coeff (k - m) := by
          rw [ha, hsum_eq, ← hb]
        have hmne : (m : ZMod p) ≠ 0 := by
          intro h0
          have hdvd : p ∣ m := (CharP.cast_eq_zero_iff (ZMod p) p m).mp h0
          have hle : p ≤ m := Nat.le_of_dvd hmpos hdvd
          omega
        have hmne' : -(m : ZMod p) ≠ 0 := neg_ne_zero.mpr hmne
        exact mul_left_cancel₀ hmne' hneg
  ext d
  by_cases hdk : d ≤ k
  · have h := hcoeff_m (k - d) (by omega)
    have hkd : k - (k - d) = d := by omega
    rwa [hkd] at h
  · have hda : (monicRootPoly a).natDegree < d := by
      rw [monicRootPoly_natDegree]; omega
    have hdb : (monicRootPoly b).natDegree < d := by
      rw [monicRootPoly_natDegree]; omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hda,
        Polynomial.coeff_eq_zero_of_natDegree_lt hdb]

private lemma roots_monicRootPoly {k : ℕ} (a : Fin k → ZMod p) :
    (monicRootPoly a).roots = Finset.univ.val.map a := by
  unfold monicRootPoly
  have hne : (∏ i : Fin k, (X - C (a i))) ≠ 0 :=
    (monicRootPoly_monic a).ne_zero
  rw [Polynomial.roots_prod _ _ hne]
  simp [Polynomial.roots_X_sub_C]

private lemma exists_perm_of_multiset_map_eq {k : ℕ} {α : Type*}
    (x y : Fin k → α) (h : Finset.univ.val.map x = Finset.univ.val.map y) :
    ∃ σ : Equiv.Perm (Fin k), y = x ∘ σ := by
  classical
  have hcard : ∀ v : α, Fintype.card { i : Fin k // y i = v } =
      Fintype.card { i : Fin k // x i = v } := by
    intro v
    have hcx : Fintype.card { i : Fin k // x i = v } =
        Multiset.count v (Finset.univ.val.map x) := by
      rw [Fintype.card_subtype, Finset.card_def, Multiset.count_eq_card_filter_eq,
        Multiset.filter_map]
      simp [Finset.filter_val, eq_comm]
    have hcy : Fintype.card { i : Fin k // y i = v } =
        Multiset.count v (Finset.univ.val.map y) := by
      rw [Fintype.card_subtype, Finset.card_def, Multiset.count_eq_card_filter_eq,
        Multiset.filter_map]
      simp [Finset.filter_val, eq_comm]
    rw [hcy, hcx, h]
  have heq : ∀ v : α, Nonempty ({ i : Fin k // y i = v } ≃ { i : Fin k // x i = v }) :=
    fun v => ⟨Fintype.equivOfCardEq (hcard v)⟩
  let e : ∀ v : α, { i : Fin k // y i = v } ≃ { i : Fin k // x i = v } :=
    fun v => Classical.choice (heq v)
  let σ : Equiv.Perm (Fin k) :=
    (Equiv.sigmaFiberEquiv y).symm.trans
      ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv x))
  refine ⟨σ, ?_⟩
  funext i
  have hσ : x (σ i) = y i := by
    change x ((e (y i) ⟨i, rfl⟩).1) = y i
    exact (e (y i) ⟨i, rfl⟩).2
  exact hσ.symm

end NewtonGirard

private lemma mem_vkFibre {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]
    {s d : ℕ} {w : Fin d → R} {c : Fin s → R} :
    c ∈ VKFibre s d w ↔ ∀ j : Fin d, ∑ i : Fin s, (c i) ^ ((j : Nat) + 1) = w j := by
  simp [VKFibre]

/-- Ford Lemma 3.2, step 3, item (3): `|B_d(v)| <= d!` for `d < p`. -/
theorem vkFibre_card_d (d p : Nat) [NeZero p] (hp : p.Prime) (hd : d < p) (v : Fin d -> ZMod p) :
    (VKFibre d d v).card <= Nat.factorial d := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  by_cases hne : (VKFibre d d v).Nonempty
  · obtain ⟨a, ha⟩ := hne
    have hsurj : ∀ b ∈ VKFibre d d v, ∃ σ : Equiv.Perm (Fin d), a ∘ σ = b := by
      intro b hb
      have hpow : ∀ j : Fin d, ∑ i : Fin d, (a i) ^ (j.val + 1) =
          ∑ i : Fin d, (b i) ^ (j.val + 1) := by
        intro j
        rw [mem_vkFibre.mp ha j, mem_vkFibre.mp hb j]
      have hpoly : monicRootPoly a = monicRootPoly b :=
        monicRootPoly_eq_of_power_sums_eq hd a b hpow
      have hroots : Finset.univ.val.map a = Finset.univ.val.map b := by
        rw [← roots_monicRootPoly a, ← roots_monicRootPoly b, hpoly]
      obtain ⟨σ, hσ⟩ := exists_perm_of_multiset_map_eq a b hroots
      exact ⟨σ, hσ.symm⟩
    have hsub : VKFibre d d v ⊆
        Finset.univ.image (fun σ : Equiv.Perm (Fin d) => a ∘ σ) := by
      intro b hb
      obtain ⟨σ, hσ⟩ := hsurj b hb
      exact Finset.mem_image.mpr ⟨σ, Finset.mem_univ σ, hσ⟩
    calc (VKFibre d d v).card
        ≤ (Finset.univ.image (fun σ : Equiv.Perm (Fin d) => a ∘ σ)).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Equiv.Perm (Fin d))).card := Finset.card_image_le
      _ = Nat.factorial d := by
          rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  · have hempty : VKFibre d d v = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _

/-- Ford Lemma 3.2, step 3, item (2): `|B_s(w)| <= d! * p ^ (s - d)`. -/
theorem vkFibre_card (s d p : Nat) [NeZero p] (hp : p.Prime) (hd : d < p) (hsd : d <= s)
    (w : Fin d -> ZMod p) : (VKFibre s d w).card <= Nat.factorial d * p ^ (s - d) := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  let n := s - d
  have hsn : s = d + n := by
    dsimp [n]
    omega
  rw [hsn, Nat.add_sub_cancel_left]
  let tail : (Fin (d + n) → ZMod p) → (Fin n → ZMod p) :=
    fun c k => c (Fin.natAdd d k)
  let head : (Fin (d + n) → ZMod p) → (Fin d → ZMod p) :=
    fun c i => c (Fin.castAdd n i)
  let v : (Fin n → ZMod p) → Fin d → ZMod p :=
    fun b j => w j - ∑ k : Fin n, (b k) ^ ((j : Nat) + 1)
  have hfiber : ∀ b : Fin n → ZMod p,
      ({c ∈ VKFibre (d + n) d w | tail c = b}).card ≤ Nat.factorial d := by
    intro b
    set F : Finset (Fin (d + n) → ZMod p) := {c ∈ VKFibre (d + n) d w | tail c = b}
    have hmaps : Set.MapsTo head ↑F ↑(VKFibre d d (v b)) := by
      intro c hc
      have hc' : c ∈ F := Finset.mem_coe.mp hc
      have hcS : c ∈ VKFibre (d + n) d w := (Finset.mem_filter.mp hc').1
      have hctail : tail c = b := (Finset.mem_filter.mp hc').2
      rw [Finset.mem_coe, mem_vkFibre]
      intro j
      have hS := mem_vkFibre.mp hcS j
      rw [Fin.sum_univ_add] at hS
      have htail : ∑ k : Fin n, (c (Fin.natAdd d k)) ^ ((j : Nat) + 1) =
          ∑ k : Fin n, (b k) ^ ((j : Nat) + 1) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [show c (Fin.natAdd d k) = b k from congrFun hctail k]
      rw [htail] at hS
      dsimp [v]
      linear_combination hS
    have hinj : Set.InjOn head ↑F := by
      intro c1 hc1 c2 hc2 hhead
      have hc1' : c1 ∈ F := Finset.mem_coe.mp hc1
      have hc2' : c2 ∈ F := Finset.mem_coe.mp hc2
      have hc1tail : tail c1 = b := (Finset.mem_filter.mp hc1').2
      have hc2tail : tail c2 = b := (Finset.mem_filter.mp hc2').2
      funext i
      refine Fin.addCases (motive := fun i => c1 i = c2 i) (fun i' => ?_) (fun k => ?_) i
      · have hh := congrFun hhead i'
        exact hh
      · have h1 : c1 (Fin.natAdd d k) = b k := congrFun hc1tail k
        have h2 : c2 (Fin.natAdd d k) = b k := congrFun hc2tail k
        exact h1.trans h2.symm
    have hbound : F.card ≤ (VKFibre d d (v b)).card :=
      Finset.card_le_card_of_injOn head hmaps hinj
    exact hbound.trans (vkFibre_card_d d p hp hd (v b))
  have hcard := Finset.card_eq_sum_card_fiberwise
    (s := VKFibre (d + n) d w) (t := (Finset.univ : Finset (Fin n → ZMod p)))
    (f := tail) (fun x _ => Finset.mem_univ (tail x))
  calc (VKFibre (d + n) d w).card
      = ∑ b ∈ (Finset.univ : Finset (Fin n → ZMod p)),
          ({c ∈ VKFibre (d + n) d w | tail c = b}).card := hcard
    _ ≤ ∑ b ∈ (Finset.univ : Finset (Fin n → ZMod p)), Nat.factorial d := by
        apply Finset.sum_le_sum
        intro b _
        exact hfiber b
    _ = (Finset.univ : Finset (Fin n → ZMod p)).card * Nat.factorial d := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = p ^ n * Nat.factorial d := by
        congr 1
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    _ = Nat.factorial d * p ^ n := by
        rw [mul_comm]

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
