import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.VKIntegralAux.Section3Defs

set_option maxHeartbeats 1600000

noncomputable section

open scoped BigOperators
open Classical Polynomial

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-!
# Ford §3, base case: `J_{k,k}(P) ≤ k! · P^k` via Newton–Girard identities

This module proves `VKBaseCaseStatement` (card `M02D6C2A1CAB`), corresponding to
Ford, *Vinogradov's integral and bounds for the Riemann zeta function*,
Proc. LMS 85 (2002), arXiv:1910.08209, §3 (proof of Lemma 3.5; see also (1.5)):

For every `k ≥ 1` and `P ≥ 1`,
`VKCompleteCount k k P ≤ Nat.factorial k * P ^ k`.

## Proof outline

1. For any `a : Fin k → ℚ`, form the monic degree-`k` polynomial
   `P_a(X) = ∏ i : Fin k, (X - C (a i))`.
2. Using the formal derivative `P_a'(X) = ∑ i, ∏_{l ≠ i} (X - C (a l))` and
   the coefficient recurrence of `P_a = (X - C (a i)) * P_{a,i}`, establish
   Newton's (Newton–Girard) identities relating `c_m = P_a.coeff (k - m)` and
   the power sums `p_j = ∑ i, (a i)^j`:
   `-(m : ℚ) * c_m = ∑ j ∈ Finset.Icc 1 m, c_{m - j} * p_j` for `1 ≤ m ≤ k`.
3. Deduce by strong induction on `m ≤ k` that equal power sums for `1 ≤ j ≤ k`
   force `P_a = P_b`, hence equal root multisets `Finset.univ.val.map a =
   Finset.univ.val.map b`.
4. Passing from equal multisets to a permutation `σ : Equiv.Perm (Fin k)` with
   `y = x ∘ σ`, construct an injection from the solution set of
   `VKCompleteCount k k P` into `(Fin k → Fin P) × Equiv.Perm (Fin k)`,
   yielding `VKCompleteCount k k P ≤ k! * P^k`.
-/

/-- The base-case statement for Vinogradov's integral:
`J_{k,k}(P) ≤ k! · P^k` for all `k ≥ 1`, `P ≥ 1`. -/
def VKBaseCaseStatement : Prop :=
  ∀ k P : ℕ, 1 ≤ k → 1 ≤ P → VKCompleteCount k k P ≤ Nat.factorial k * P ^ k

private def monicRootPoly {k : ℕ} (a : Fin k → ℚ) : ℚ[X] :=
  ∏ i : Fin k, (X - C (a i))

private lemma monicRootPoly_monic {k : ℕ} (a : Fin k → ℚ) :
    (monicRootPoly a).Monic := by
  unfold monicRootPoly
  exact Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C (a i))

private lemma monicRootPoly_natDegree {k : ℕ} (a : Fin k → ℚ) :
    (monicRootPoly a).natDegree = k := by
  unfold monicRootPoly
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C (a i))]
  simp [Polynomial.natDegree_X_sub_C]

private lemma monicRootPoly_coeff_top {k : ℕ} (a : Fin k → ℚ) :
    (monicRootPoly a).coeff k = 1 := by
  have hlead := (monicRootPoly_monic a).leadingCoeff
  rw [Polynomial.leadingCoeff, monicRootPoly_natDegree a] at hlead
  exact hlead

private lemma monicRootPoly_eval_eq_zero {k : ℕ} (a : Fin k → ℚ) (i : Fin k) :
    (monicRootPoly a).eval (a i) = 0 := by
  unfold monicRootPoly
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

private lemma derivative_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℚ[X]) :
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

private lemma monicRootPoly_erase_coeff {k : ℕ} (a : Fin k → ℚ) (i : Fin k) :
    ∀ m : ℕ, m < k →
      (∏ l ∈ Finset.univ.erase i, (X - C (a l))).coeff (k - 1 - m) =
        ∑ j ∈ Finset.range (m + 1), (monicRootPoly a).coeff (k - (m - j)) * (a i) ^ j := by
  intro m
  induction m with
  | zero =>
    intro hk
    simp only [Nat.sub_zero, Nat.zero_add, Finset.range_one, Finset.sum_singleton, pow_zero,
      mul_one, monicRootPoly_coeff_top]
    set Q : ℚ[X] := ∏ l ∈ Finset.univ.erase i, (X - C (a l))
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
    set Q : ℚ[X] := ∏ l ∈ Finset.univ.erase i, (X - C (a l))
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
      linarith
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
`-(m : ℚ) * P_a.coeff (k - m) = ∑ j ∈ Icc 1 m, P_a.coeff (k - (m - j)) * ∑ i, (a i)^j`. -/
private lemma newton_girard_coeff {k : ℕ} (a : Fin k → ℚ) {m : ℕ}
    (hm1 : 1 ≤ m) (hmk : m ≤ k) :
    -(m : ℚ) * (monicRootPoly a).coeff (k - m) =
      ∑ j ∈ Finset.Icc 1 m,
        (monicRootPoly a).coeff (k - (m - j)) * (∑ i : Fin k, (a i) ^ j) := by
  by_cases hlt : m < k
  · -- Case `1 ≤ m < k`: sum `monicRootPoly_erase_coeff` over `i : Fin k`
    -- and compare with `(monicRootPoly a).derivative.coeff (k - 1 - m)`.
    have hderiv : (monicRootPoly a).derivative =
        ∑ i : Fin k, ∏ l ∈ Finset.univ.erase i, (X - C (a l)) := by
      unfold monicRootPoly
      rw [derivative_finset_prod]
      apply Finset.sum_congr rfl
      intro i _
      simp
    have hLHS : ((monicRootPoly a).derivative).coeff (k - 1 - m) =
        ((k - m : ℕ) : ℚ) * (monicRootPoly a).coeff (k - m) := by
      rw [Polynomial.coeff_derivative]
      have hidx : k - 1 - m + 1 = k - m := by omega
      have hcast : ((k - 1 - m : ℕ) : ℚ) + 1 = ((k - m : ℕ) : ℚ) := by
        exact_mod_cast hidx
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
        (k : ℚ) * (monicRootPoly a).coeff (k - m) +
          ∑ j ∈ Finset.Icc 1 m,
            (monicRootPoly a).coeff (k - (m - j)) * (∑ i : Fin k, (a i) ^ j) := by
      rw [Finset.sum_comm]
      rw [Finset.sum_range_succ']
      have h0 : ∑ i : Fin k, (monicRootPoly a).coeff (k - (m - 0)) * (a i) ^ 0 =
          (k : ℚ) * (monicRootPoly a).coeff (k - m) := by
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
    have heq : ((k - m : ℕ) : ℚ) * (monicRootPoly a).coeff (k - m) =
        (k : ℚ) * (monicRootPoly a).coeff (k - m) +
          ∑ j ∈ Finset.Icc 1 m,
            (monicRootPoly a).coeff (k - (m - j)) * (∑ i : Fin k, (a i) ^ j) := by
      rw [← hLHS, hRHS, hswap]
    have hcast : ((k - m : ℕ) : ℚ) = (k : ℚ) - (m : ℚ) := Nat.cast_sub hmk
    rw [hcast] at heq
    linarith
  · -- Case `m = k`: sum `P_a(a_i) = 0` over `i : Fin k`.
    have hmeq : m = k := by omega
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
        (k : ℚ) * (monicRootPoly a).coeff 0 := by simp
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
    linarith

private lemma monicRootPoly_eq_of_power_sums_eq {k : ℕ} (a b : Fin k → ℚ)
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
        have hneg : -(m : ℚ) * (monicRootPoly a).coeff (k - m) =
            -(m : ℚ) * (monicRootPoly b).coeff (k - m) := by
          rw [ha, hsum_eq, ← hb]
        have hmne : -(m : ℚ) ≠ 0 :=
          neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
        exact mul_left_cancel₀ hmne hneg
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

private lemma roots_monicRootPoly {k : ℕ} (a : Fin k → ℚ) :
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

/-- Unconditional base case: `J_{k,k}(P) ≤ k! · P^k` for all `k, P : ℕ`. -/
theorem vk_completeCount_base_all (k P : ℕ) :
    VKCompleteCount k k P ≤ Nat.factorial k * P ^ k := by
  classical
  let Sol := { xy : (Fin k → Fin P) × (Fin k → Fin P) //
    ∀ j : Fin k, ∑ i : Fin k, ((xy.1 i).val + 1) ^ (j.val + 1) =
                   ∑ i : Fin k, ((xy.2 i).val + 1) ^ (j.val + 1) }
  have hex : ∀ t : Sol, ∃ σ : Equiv.Perm (Fin k), t.1.2 = t.1.1 ∘ σ := by
    intro t
    let f : Fin P → ℚ := fun u => ((u.val + 1 : ℕ) : ℚ)
    have hf_inj : Function.Injective f := by
      intro u v huv
      have hnat : u.val + 1 = v.val + 1 := Nat.cast_injective huv
      exact Fin.ext (by omega)
    let a : Fin k → ℚ := fun i => f (t.1.1 i)
    let b : Fin k → ℚ := fun i => f (t.1.2 i)
    have hpow : ∀ j : Fin k, ∑ i : Fin k, (a i) ^ (j.val + 1) =
        ∑ i : Fin k, (b i) ^ (j.val + 1) := by
      intro j
      have ht := t.2 j
      have hcast : ((∑ i : Fin k, ((t.1.1 i).val + 1) ^ (j.val + 1) : ℕ) : ℚ) =
          ((∑ i : Fin k, ((t.1.2 i).val + 1) ^ (j.val + 1) : ℕ) : ℚ) := by
        exact_mod_cast ht
      simpa [a, b, f] using hcast
    have hpoly : monicRootPoly a = monicRootPoly b :=
      monicRootPoly_eq_of_power_sums_eq a b hpow
    have hroots : Finset.univ.val.map a = Finset.univ.val.map b := by
      rw [← roots_monicRootPoly a, ← roots_monicRootPoly b, hpoly]
    have hmap : Finset.univ.val.map t.1.1 = Finset.univ.val.map t.1.2 := by
      apply Multiset.map_injective hf_inj
      simpa [a, b, Multiset.map_map] using hroots
    exact exists_perm_of_multiset_map_eq t.1.1 t.1.2 hmap
  let Φ : Sol → (Fin k → Fin P) × Equiv.Perm (Fin k) :=
    fun t => (t.1.1, Classical.choose (hex t))
  have hΦ_inj : Function.Injective Φ := by
    intro t₁ t₂ h
    have h1 : t₁.1.1 = t₂.1.1 :=
      congrArg (fun p : (Fin k → Fin P) × Equiv.Perm (Fin k) => p.1) h
    have hσ : Classical.choose (hex t₁) = Classical.choose (hex t₂) :=
      congrArg (fun p : (Fin k → Fin P) × Equiv.Perm (Fin k) => p.2) h
    have h2 : t₁.1.2 = t₂.1.2 := by
      rw [Classical.choose_spec (hex t₁), Classical.choose_spec (hex t₂)]
      exact congrArg₂ Function.comp h1 (congrArg DFunLike.coe hσ)
    exact Subtype.ext (Prod.ext h1 h2)
  have hcard : Fintype.card Sol ≤ Fintype.card ((Fin k → Fin P) × Equiv.Perm (Fin k)) :=
    Fintype.card_le_of_injective Φ hΦ_inj
  have hdom : Fintype.card ((Fin k → Fin P) × Equiv.Perm (Fin k)) =
      Nat.factorial k * P ^ k := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_perm, Fintype.card_fin, mul_comm]
  simpa [VKCompleteCount, Sol, hdom] using hcard

/-- Pinned base-case theorem for card `M02D6C2A1CAB`:
`∀ k P ≥ 1, VKCompleteCount k k P ≤ k! · P^k`. -/
theorem vk_completeCount_base : VKBaseCaseStatement :=
  fun k P _ _ => vk_completeCount_base_all k P

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
