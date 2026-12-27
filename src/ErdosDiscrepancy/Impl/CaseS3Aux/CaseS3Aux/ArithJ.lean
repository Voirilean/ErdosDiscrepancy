import ErdosDiscrepancy.Impl.CaseS3Aux.CaseS3Aux.Defs

noncomputable section

open scoped BigOperators Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-! # Ford Lemma 4.1 (`S₃` case): arithmetic divisor bound for `J(X)`

This module proves `vk_case3_divisor_bound` (Kevin Ford, *Vinogradov's integral and bounds
for the Riemann zeta function*, Proc. London Math. Soc. (3) 85 (2002), 565–633, Lemma 4.1,
p. 33): for any `X : Fin t → C(P, R)` with `VKJac41 h k t X ≠ 0`, the number of squarefree
`g ∈ C(P, R)` dividing `VKJac41 h k t X` is at most `(e * t^2)^(2 / η)`.
-/

set_option linter.dupNamespace false

/-- The reduced positive Jacobian `J*(X) = (∏ i, X i) * ∏_{i < j} |X j - X i|`. -/
private def vkJacStar {t : ℕ} (X : Fin t → ℕ) : ℕ :=
  (∏ i : Fin t, X i) *
    (∏ i : Fin t, ∏ j ∈ Finset.Ioi i, ((X j : ℤ) - (X i : ℤ)).natAbs)

/-- The number of strictly ordered pairs `i < j` in `Fin t` is `t * (t - 1) / 2`. -/
private theorem sum_card_Ioi_fin (t : ℕ) :
    2 * ∑ i : Fin t, (Finset.Ioi i).card = t * (t - 1) := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hlast : (Finset.Ioi (Fin.last n)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_not_mem]
      intro j hj
      rw [Finset.mem_Ioi] at hj
      exact Nat.not_lt.mpr (Nat.le_of_lt_succ j.isLt) hj
    have hcast : ∀ i : Fin n, (Finset.Ioi i.castSucc).card = (Finset.Ioi i).card + 1 := by
      intro i
      have hcard : ∀ (m : ℕ) (a : Fin m), (Finset.Ioi a).card = m - 1 - a.val := by
        intro m a
        have heq : (Finset.Ioi a).image Fin.val = Finset.Ioc a.val (m - 1) := by
          ext x
          simp only [Finset.mem_image, Finset.mem_Ioi, Finset.mem_Ioc]
          constructor
          · rintro ⟨j, hj, rfl⟩
            exact ⟨hj, Nat.le_sub_one_of_lt j.isLt⟩
          · rintro ⟨h1, h2⟩
            refine ⟨⟨x, by omega⟩, h1, rfl⟩
        rw [← Finset.card_image_of_injective _ Fin.val_injective, heq, Nat.card_Ioc]
      rw [hcard (n + 1) i.castSucc, hcard n i]
      have hv : i.castSucc.val = i.val := rfl
      rw [hv]
      omega
    simp_rw [hcast]
    rw [hlast, add_zero, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one, mul_add, ih]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring

/-- Total number of factors in `J*(X)` is `t * (t + 1) / 2`. -/
private theorem jacStar_exp_eq (t : ℕ) :
    t + ∑ i : Fin t, (Finset.Ioi i).card = t * (t + 1) / 2 := by
  have h1 := sum_card_Ioi_fin t
  have h2 : 2 * (t + ∑ i : Fin t, (Finset.Ioi i).card) = t * (t + 1) := by
    rw [mul_add, h1]
    cases t with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring
  omega

/-- Every squarefree positive integer equals the product of its prime factors. -/
private theorem prod_primeFactors_eq_of_squarefree {g : ℕ} (hg0 : g ≠ 0) (hsq : Squarefree g) :
    ∏ p ∈ g.primeFactors, p = g := by
  have hle : ∀ p, g.factorization p ≤ 1 :=
    (Nat.squarefree_iff_factorization_le_one hg0).mp hsq
  calc
    ∏ p ∈ g.primeFactors, p
        = ∏ p ∈ g.factorization.support, p ^ g.factorization p := by
          rw [Nat.support_factorization]
          refine Finset.prod_congr rfl fun p hp => ?_
          have hpos : 0 < g.factorization p := by
            rw [Nat.mem_primeFactors] at hp
            exact Nat.Prime.factorization_pos_of_dvd hp.1 hg0 hp.2.1
          have heq : g.factorization p = 1 := le_antisymm (hle p) hpos
          rw [heq, pow_one]
    _ = g.factorization.prod (fun p e => p ^ e) := rfl
    _ = g := Nat.factorization_prod_pow_eq_self hg0

/-- Every prime divisor `p > √R` of `VKJac41 h k t X` divides `vkJacStar X`. -/
private theorem prime_dvd_vkJacStar {k h t s r : ℕ} {η P R : ℝ}
    (hyp : VKLemma41Hyp k h t s r η P R)
    {X : Fin t → ℕ} {p : ℕ} (hp : p.Prime) (hpR : Real.sqrt R < (p : ℝ))
    (hdvd : (p : ℤ) ∣ VKJac41 h k t X) :
    p ∣ vkJacStar X := by
  have hbasic := vk_case3_hyp_basic hyp
  rcases hyp with ⟨hh8, hhk, htk, _, _, _, _, _, _, _⟩
  rw [VKJac41_eq_prod (by omega) htk X] at hdvd
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases hp_int.dvd_or_dvd hdvd with hd12 | hd3
  · rcases hp_int.dvd_or_dvd hd12 with hd1 | hd2
    · -- Case 1: `p` divides `∏ j, (h + j)` — impossible since `h + j ≤ k < √R < p`.
      rw [hp_int.dvd_finset_prod_iff] at hd1
      rcases hd1 with ⟨j, _, hj⟩
      have hj_nat : p ∣ h + (j : ℕ) := Int.ofNat_dvd.mp hj
      have hj_pos : 0 < h + (j : ℕ) := by omega
      have hp_le : p ≤ h + (j : ℕ) := Nat.le_of_dvd hj_pos hj_nat
      have hj_le_k : h + (j : ℕ) ≤ k := by
        have := j.isLt
        omega
      have hp_le_k : (p : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_trans hp_le hj_le_k
      linarith [hbasic.2.2.2.2.2.2.2.1]
    · -- Case 2: `p` divides `∏ i, (X i)^(h-1)`, hence `p ∣ X i ∣ vkJacStar X`.
      rw [hp_int.dvd_finset_prod_iff] at hd2
      rcases hd2 with ⟨i, _, hi⟩
      have hi' : (p : ℤ) ∣ (X i : ℤ) := hp_int.dvd_of_dvd_pow hi
      have hi_nat : p ∣ X i := Int.ofNat_dvd.mp hi'
      exact dvd_mul_of_dvd_left (dvd_trans hi_nat (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))) _
  · -- Case 3: `p` divides `∏ i, ∏ j > i, (X j - X i)`.
    rw [hp_int.dvd_finset_prod_iff] at hd3
    rcases hd3 with ⟨i, _, hi⟩
    rw [hp_int.dvd_finset_prod_iff] at hi
    rcases hi with ⟨j, hj, hij⟩
    have hij_nat : p ∣ ((X j : ℤ) - (X i : ℤ)).natAbs := Int.natCast_dvd.mp hij
    have hinner : p ∣ ∏ j' ∈ Finset.Ioi i, ((X j' : ℤ) - (X i : ℤ)).natAbs :=
      dvd_trans hij_nat (Finset.dvd_prod_of_mem _ hj)
    have houter : p ∣ ∏ i' : Fin t, ∏ j' ∈ Finset.Ioi i', ((X j' : ℤ) - (X i' : ℤ)).natAbs :=
      dvd_trans hinner (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    exact dvd_mul_of_dvd_right houter _

/-- `vkJacStar X` is positive whenever `VKJac41 h k t X ≠ 0` and all `X i ∈ VKSmoothSet P R`. -/
private theorem vkJacStar_pos {k h t : ℕ} {P R : ℝ}
    (hh : 1 ≤ h) (htk : t + h = k + 1)
    {X : Fin t → ℕ} (hX : ∀ i, X i ∈ VKSmoothSet P R) (hJ : VKJac41 h k t X ≠ 0) :
    0 < vkJacStar X := by
  rw [VKJac41_eq_prod hh htk X] at hJ
  have hprod3_ne :
      (∏ i : Fin t, ∏ j ∈ Finset.Ioi i, ((X j : ℤ) - (X i : ℤ))) ≠ 0 :=
    right_ne_zero_of_mul hJ
  unfold vkJacStar
  apply Nat.mul_pos
  · apply Finset.prod_pos
    intro i _
    exact ((mem_VKSmoothSet P R (X i)).mp (hX i)).1
  · apply Finset.prod_pos
    intro i _
    apply Finset.prod_pos
    intro j hj
    have hne : (X j : ℤ) - (X i : ℤ) ≠ 0 := by
      intro h0
      apply hprod3_ne
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      exact Finset.prod_eq_zero hj h0
    exact Int.natAbs_pos.mpr hne

/-- Upper bound `(vkJacStar X : ℝ) ≤ P ^ (t * (t + 1) / 2)`. -/
private theorem vkJacStar_le_pow {t : ℕ} {P R : ℝ} (hP0 : 0 ≤ P)
    {X : Fin t → ℕ} (hX : ∀ i, X i ∈ VKSmoothSet P R) :
    (vkJacStar X : ℝ) ≤ P ^ (t * (t + 1) / 2) := by
  have hXle : ∀ i, (X i : ℝ) ≤ P := fun i =>
    le_trans (by exact_mod_cast ((mem_VKSmoothSet P R (X i)).mp (hX i)).2.1) (Nat.floor_le hP0)
  have hdiff_le : ∀ i j, (((X j : ℤ) - (X i : ℤ)).natAbs : ℝ) ≤ P := by
    intro i j
    have hi := (mem_VKSmoothSet P R (X i)).mp (hX i)
    have hj := (mem_VKSmoothSet P R (X j)).mp (hX j)
    have habs : ((X j : ℤ) - (X i : ℤ)).natAbs ≤ ⌊P⌋₊ := by
      omega
    exact le_trans (by exact_mod_cast habs) (Nat.floor_le hP0)
  unfold vkJacStar
  push_cast
  have h1 : (∏ i : Fin t, (X i : ℝ)) ≤ P ^ t := by
    calc
      (∏ i : Fin t, (X i : ℝ)) ≤ ∏ _i : Fin t, P :=
        Finset.prod_le_prod (fun i _ => Nat.cast_nonneg _) (fun i _ => hXle i)
      _ = P ^ t := by simp
  have h2 : (∏ i : Fin t, ∏ j ∈ Finset.Ioi i, (((X j : ℤ) - (X i : ℤ)).natAbs : ℝ)) ≤
      P ^ (∑ i : Fin t, (Finset.Ioi i).card) := by
    calc
      (∏ i : Fin t, ∏ j ∈ Finset.Ioi i, (((X j : ℤ) - (X i : ℤ)).natAbs : ℝ))
          ≤ ∏ i : Fin t, ∏ _j ∈ Finset.Ioi i, P := by
            refine Finset.prod_le_prod (fun i _ => Finset.prod_nonneg fun j _ => Nat.cast_nonneg _) ?_
            intro i _
            exact Finset.prod_le_prod (fun j _ => Nat.cast_nonneg _) (fun j _ => hdiff_le i j)
      _ = ∏ i : Fin t, P ^ (Finset.Ioi i).card := by simp
      _ = P ^ (∑ i : Fin t, (Finset.Ioi i).card) := by rw [Finset.prod_pow_eq_pow_sum]
  calc
    (∏ i : Fin t, (X i : ℝ)) *
        (∏ i : Fin t, ∏ j ∈ Finset.Ioi i, (((X j : ℤ) - (X i : ℤ)).natAbs : ℝ))
      ≤ P ^ t * P ^ (∑ i : Fin t, (Finset.Ioi i).card) :=
        mul_le_mul h1 h2
          (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => Nat.cast_nonneg _)
          (pow_nonneg hP0 t)
    _ = P ^ (t + ∑ i : Fin t, (Finset.Ioi i).card) := by rw [← pow_add]
    _ = P ^ (t * (t + 1) / 2) := by rw [jacStar_exp_eq t]

/-- Chernoff-style powerset bound: for any finite set `S` with `|S| ≤ x * t²`, `t ≥ 1`, `x > 0`,
the number of subsets of `S` of size `≤ x` is at most `(e * t²)^x`. -/
private theorem card_powerset_filter_le {S : Finset ℕ} {t : ℕ} {x : ℝ}
    (ht1 : 1 ≤ t) (hx : 0 < x) (hS : (S.card : ℝ) ≤ x * (t : ℝ) ^ 2) :
    ((S.powerset.filter (fun A => (A.card : ℝ) ≤ x)).card : ℝ) ≤
      (Real.exp 1 * (t : ℝ) ^ 2) ^ x := by
  have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
  have ht2_ge1 : (1 : ℝ) ≤ (t : ℝ) ^ 2 := by nlinarith
  have ht2_pos : (0 : ℝ) < (t : ℝ) ^ 2 := by linarith
  set α : ℝ := ((t : ℝ) ^ 2)⁻¹
  have hα_pos : 0 < α := inv_pos.mpr ht2_pos
  have hα_le1 : α ≤ 1 := inv_le_one_of_one_le₀ ht2_ge1
  have hterm : ∀ A ∈ S.powerset.filter (fun A => (A.card : ℝ) ≤ x),
      (1 : ℝ) ≤ ((t : ℝ) ^ 2) ^ x * α ^ A.card := by
    intro A hA
    have hA_le : (A.card : ℝ) ≤ x := (Finset.mem_filter.mp hA).2
    have hpow : α ^ x ≤ α ^ A.card := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hα_pos hα_le1 hA_le
    have hmul : ((t : ℝ) ^ 2) ^ x * α ^ x = 1 := by
      rw [← Real.mul_rpow ht2_pos.le hα_pos.le, mul_inv_cancel₀ ht2_pos.ne', Real.one_rpow]
    calc
      (1 : ℝ) = ((t : ℝ) ^ 2) ^ x * α ^ x := hmul.symm
      _ ≤ ((t : ℝ) ^ 2) ^ x * α ^ A.card :=
        mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg ht2_pos.le x)
  have hsum_powerset : ∑ A ∈ S.powerset, α ^ A.card = (1 + α) ^ S.card := by
    have h := Finset.prod_add (fun _ : ℕ => α) (fun _ : ℕ => (1 : ℝ)) S
    simp only [Finset.prod_const, one_pow, mul_one, add_comm α 1] at h
    exact h.symm
  have hpow_exp : (1 + α) ^ S.card ≤ (Real.exp 1) ^ x := by
    have h1 : (1 + α) ^ S.card ≤ (Real.exp α) ^ S.card :=
      pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp α]) S.card
    have h2 : (Real.exp α) ^ S.card = Real.exp ((S.card : ℝ) * α) := by
      rw [← Real.exp_nat_mul]
    have h3 : (S.card : ℝ) * α ≤ x := by
      calc
        (S.card : ℝ) * α ≤ (x * (t : ℝ) ^ 2) * ((t : ℝ) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right hS hα_pos.le
        _ = x := by field_simp [ht2_pos.ne']
    have h4 : Real.exp x = (Real.exp 1) ^ x := by
      rw [Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul]
    calc
      (1 + α) ^ S.card ≤ Real.exp ((S.card : ℝ) * α) := by rwa [← h2]
      _ ≤ Real.exp x := Real.exp_le_exp.mpr h3
      _ = (Real.exp 1) ^ x := h4
  calc
    ((S.powerset.filter (fun A => (A.card : ℝ) ≤ x)).card : ℝ)
        = ∑ _A ∈ S.powerset.filter (fun A => (A.card : ℝ) ≤ x), (1 : ℝ) := by simp
    _ ≤ ∑ A ∈ S.powerset.filter (fun A => (A.card : ℝ) ≤ x),
          ((t : ℝ) ^ 2) ^ x * α ^ A.card :=
        Finset.sum_le_sum hterm
    _ ≤ ∑ A ∈ S.powerset, ((t : ℝ) ^ 2) ^ x * α ^ A.card :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun A _ _ =>
          mul_nonneg (Real.rpow_nonneg ht2_pos.le x) (pow_nonneg hα_pos.le _)
    _ = ((t : ℝ) ^ 2) ^ x * ∑ A ∈ S.powerset, α ^ A.card := by rw [← Finset.mul_sum]
    _ = ((t : ℝ) ^ 2) ^ x * (1 + α) ^ S.card := by rw [hsum_powerset]
    _ ≤ ((t : ℝ) ^ 2) ^ x * (Real.exp 1) ^ x :=
        mul_le_mul_of_nonneg_left hpow_exp (Real.rpow_nonneg ht2_pos.le x)
    _ = (Real.exp 1 * (t : ℝ) ^ 2) ^ x := by
        rw [mul_comm, ← Real.mul_rpow (Real.exp_pos 1).le ht2_pos.le]

/-- Ford Lemma 4.1 (`S₃` case, p. 33): for any `X : Fin t → C(P, R)` with `J(X) ≠ 0`,
`#{g ∈ C(P, R) : Squarefree g ∧ (g : ℤ) ∣ J(X)} ≤ (e * t²)^{2/η}`. -/
theorem vk_case3_divisor_bound :
    ∀ (k h t s r : ℕ) (η P R : ℝ), VKLemma41Hyp k h t s r η P R →
      ∀ (X : Fin t → ℕ), (∀ i, X i ∈ VKSmoothSet P R) → VKJac41 h k t X ≠ 0 →
        (((VKCase3Gset P R).filter fun (g : ℕ) => (g : ℤ) ∣ VKJac41 h k t X).card : ℝ) ≤
          (Real.exp 1 * (t : ℝ) ^ 2) ^ (2 / η) := by
  intro k h t s r η P R hyp X hX hJ
  have hbasic := vk_case3_hyp_basic hyp
  obtain ⟨ht1, _, _, _, hP1, hη, hR64, _, _⟩ := hbasic
  have hP0 : 0 < P := by linarith
  have hR_eq : R = P ^ η := hyp.2.2.2.2.2.2.2.1
  have hR_pos : 0 < R := by linarith
  have hsqrtR_eq : Real.sqrt R = P ^ (η / 2) := by
    rw [Real.sqrt_eq_rpow, hR_eq, ← Real.rpow_mul hP0.le]
    ring_nf
  have hsqrtR_pos : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR_pos
  have hJstar_pos : 0 < vkJacStar X :=
    vkJacStar_pos (by have := hyp.1; omega) hyp.2.2.1 hX hJ
  -- The set `S` of prime divisors of `J*(X)` exceeding `√R`.
  set S : Finset ℕ := (vkJacStar X).primeFactors.filter (fun p => Real.sqrt R < (p : ℝ))
  -- Step 1: Bound `|S| ≤ 2 t² / η` via `(√R)^|S| ≤ ∏_{p ∈ S} p ≤ J*(X) ≤ P^{t(t+1)/2}`.
  have hS_card : (S.card : ℝ) ≤ (2 / η) * (t : ℝ) ^ 2 := by
    have hprod_dvd : (∏ p ∈ S, p) ∣ vkJacStar X :=
      dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
        (Nat.prod_primeFactors_dvd (vkJacStar X))
    have hprod_le_Jstar : (∏ p ∈ S, (p : ℝ)) ≤ (vkJacStar X : ℝ) := by
      rw [← Nat.cast_prod]
      exact_mod_cast Nat.le_of_dvd hJstar_pos hprod_dvd
    have hsqrt_le_prod : (Real.sqrt R) ^ S.card ≤ ∏ p ∈ S, (p : ℝ) := by
      calc
        (Real.sqrt R) ^ S.card = ∏ _p ∈ S, Real.sqrt R := by simp
        _ ≤ ∏ p ∈ S, (p : ℝ) :=
          Finset.prod_le_prod (fun _ _ => hsqrtR_pos.le) (fun p hp => (Finset.mem_filter.mp hp).2.le)
    have hpow_le : P ^ ((S.card : ℝ) * (η / 2)) ≤ P ^ ((t * (t + 1) / 2 : ℕ) : ℝ) := by
      have hlhs : (Real.sqrt R) ^ S.card = P ^ ((S.card : ℝ) * (η / 2)) := by
        rw [hsqrtR_eq, ← Real.rpow_natCast, ← Real.rpow_mul hP0.le, mul_comm]
      have hrhs : P ^ ((t * (t + 1) / 2 : ℕ) : ℝ) = P ^ (t * (t + 1) / 2) :=
        Real.rpow_natCast P _
      rw [← hlhs, hrhs]
      exact le_trans hsqrt_le_prod (le_trans hprod_le_Jstar (vkJacStar_le_pow hP0.le hX))
    have hexp_le : (S.card : ℝ) * (η / 2) ≤ ((t * (t + 1) / 2 : ℕ) : ℝ) :=
      (Real.rpow_le_rpow_left_iff hP1).mp hpow_le
    have hhalf_le : ((t * (t + 1) / 2 : ℕ) : ℝ) ≤ (t : ℝ) ^ 2 := by
      have hnat : t * (t + 1) / 2 ≤ t * t := by
        have : t * (t + 1) ≤ 2 * (t * t) := by
          have : t + 1 ≤ 2 * t := by omega
          nlinarith
        omega
      calc
        ((t * (t + 1) / 2 : ℕ) : ℝ) ≤ ((t * t : ℕ) : ℝ) := by exact_mod_cast hnat
        _ = (t : ℝ) ^ 2 := by push_cast; ring
    have hSη : (S.card : ℝ) * η ≤ 2 * (t : ℝ) ^ 2 := by linarith
    calc
      (S.card : ℝ) = ((S.card : ℝ) * η) / η := by field_simp [hη.ne']
      _ ≤ (2 * (t : ℝ) ^ 2) / η := div_le_div_of_nonneg_right hSη hη.le
      _ = (2 / η) * (t : ℝ) ^ 2 := by ring
  -- Step 2: Inject `{g ∈ VKCase3Gset P R | (g : ℤ) ∣ J(X)}` into `{A ⊆ S | |A| ≤ 2/η}`
  -- via `g ↦ g.primeFactors`.
  set G := (VKCase3Gset P R).filter fun (g : ℕ) => (g : ℤ) ∣ VKJac41 h k t X
  set T := S.powerset.filter fun A => (A.card : ℝ) ≤ 2 / η
  have hmaps : ∀ g ∈ G, g.primeFactors ∈ T := by
    intro g hg
    rcases Finset.mem_filter.mp hg with ⟨hgG, hgdvd⟩
    rcases (mem_VKCase3Gset P R g).mp hgG with ⟨hgSmooth, hgSq⟩
    rcases (mem_VKSmoothSet P R g).mp hgSmooth with ⟨hg1, hgP, hgPrimes⟩
    have hg0 : g ≠ 0 := by omega
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_, ?_⟩
    · intro p hp
      rw [Nat.mem_primeFactors] at hp
      obtain ⟨hpPrime, hpg, _⟩ := hp
      have hpR : Real.sqrt R < (p : ℝ) := (hgPrimes p hpPrime hpg).1
      have hpJ : (p : ℤ) ∣ VKJac41 h k t X := dvd_trans (Int.ofNat_dvd.mpr hpg) hgdvd
      have hpJstar : p ∣ vkJacStar X := prime_dvd_vkJacStar hyp hpPrime hpR hpJ
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpPrime, hpJstar, hJstar_pos.ne'⟩, hpR⟩
    · have hprod_eq : (∏ p ∈ g.primeFactors, (p : ℝ)) = (g : ℝ) := by
        rw [← Nat.cast_prod]
        exact_mod_cast prod_primeFactors_eq_of_squarefree hg0 hgSq
      have hsqrt_le : (Real.sqrt R) ^ g.primeFactors.card ≤ P := by
        calc
          (Real.sqrt R) ^ g.primeFactors.card = ∏ _p ∈ g.primeFactors, Real.sqrt R := by simp
          _ ≤ ∏ p ∈ g.primeFactors, (p : ℝ) :=
            Finset.prod_le_prod (fun _ _ => hsqrtR_pos.le) fun p hp => by
              rw [Nat.mem_primeFactors] at hp
              exact (hgPrimes p hp.1 hp.2.1).1.le
          _ = (g : ℝ) := hprod_eq
          _ ≤ (⌊P⌋₊ : ℝ) := by exact_mod_cast hgP
          _ ≤ P := Nat.floor_le hP0.le
      have hpow_le : P ^ ((g.primeFactors.card : ℝ) * (η / 2)) ≤ P ^ (1 : ℝ) := by
        rw [Real.rpow_one]
        calc
          P ^ ((g.primeFactors.card : ℝ) * (η / 2)) = (Real.sqrt R) ^ g.primeFactors.card := by
            rw [hsqrtR_eq, ← Real.rpow_natCast, ← Real.rpow_mul hP0.le, mul_comm]
          _ ≤ P := hsqrt_le
      have hexp_le : (g.primeFactors.card : ℝ) * (η / 2) ≤ 1 :=
        (Real.rpow_le_rpow_left_iff hP1).mp hpow_le
      have hmul : (g.primeFactors.card : ℝ) * η ≤ 2 := by linarith
      exact (le_div_iff₀ hη).mpr hmul
  have hinj : Set.InjOn Nat.primeFactors (G : Set ℕ) := by
    intro g₁ hg₁ g₂ hg₂ heq
    have h1 := (mem_VKCase3Gset P R g₁).mp (Finset.mem_filter.mp hg₁).1
    have h2 := (mem_VKCase3Gset P R g₂).mp (Finset.mem_filter.mp hg₂).1
    have hg1_ne : g₁ ≠ 0 := by have := ((mem_VKSmoothSet P R g₁).mp h1.1).1; omega
    have hg2_ne : g₂ ≠ 0 := by have := ((mem_VKSmoothSet P R g₂).mp h2.1).1; omega
    rw [← prod_primeFactors_eq_of_squarefree hg1_ne h1.2,
      ← prod_primeFactors_eq_of_squarefree hg2_ne h2.2, heq]
  have hcard_le : (G.card : ℝ) ≤ (T.card : ℝ) := by
    exact_mod_cast Finset.card_le_card_of_injOn Nat.primeFactors hmaps hinj
  exact le_trans hcard_le (card_powerset_filter_le ht1 (div_pos two_pos hη) hS_card)

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
