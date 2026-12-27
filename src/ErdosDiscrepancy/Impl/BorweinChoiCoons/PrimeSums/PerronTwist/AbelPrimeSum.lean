import Mathlib

noncomputable section

open scoped BigOperators Classical

namespace ErdosDiscrepancy.Impl.BorweinChoiCoons.PrimeSums.PerronTwist

/-! ## Abel summation and prime-power removal for twisted prime reciprocal sums

Given a twisted Chebyshev bound
`‖∑_{1 ≤ n ≤ X} Λ(n) ψ(n) n^{-iτ}‖ ≤ X / (log X)^2` for all `A ≤ X ≤ B` (`4 ≤ A ≤ B`),
this module proves a uniform absolute bound
`‖∑_{A < p ≤ B, p prime} ψ(p) p^{-iτ} / p‖ ≤ C` (with `C = 7`) via finite Abel summation
with weights `w(n) = 1 / (n log n)` and elementary removal of higher prime powers `p^k` (`k ≥ 2`).
-/

private lemma one_lt_log_four : (1 : ℝ) < Real.log (4 : ℝ) := by
  have h1 : Real.exp 1 < (4 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h2 := Real.log_lt_log (Real.exp_pos 1) h1
  rwa [Real.log_exp] at h2

private lemma one_lt_log_nat {n : ℕ} (hn : 4 ≤ n) : (1 : ℝ) < Real.log (n : ℝ) := by
  have h4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact lt_of_lt_of_le one_lt_log_four (Real.log_le_log (by norm_num) h4)

private lemma dirichletChar_norm_le_one {r : ℕ} [NeZero r] (ψ : DirichletCharacter ℂ r)
    (x : ZMod r) : ‖ψ x‖ ≤ 1 := by
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx
    have hpow : (ψ u) ^ Fintype.card (ZMod r)ˣ = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
    have hnorm_pow : ‖ψ u‖ ^ Fintype.card (ZMod r)ˣ = 1 := by
      rw [← norm_pow, hpow, norm_one]
    have hcard_pos : 0 < Fintype.card (ZMod r)ˣ := Fintype.card_pos
    by_contra hgt
    push_neg at hgt
    have h1 : 1 < ‖ψ u‖ ^ Fintype.card (ZMod r)ˣ := one_lt_pow₀ hgt hcard_pos.ne'
    linarith
  · rw [ψ.map_nonunit hx, norm_zero]
    norm_num

private lemma norm_nat_cpow_neg_mul_I {n : ℕ} (hn : 1 ≤ n) (τ : ℝ) :
    ‖(n : ℂ) ^ (-(τ : ℂ) * Complex.I)‖ = 1 := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [Complex.cpow_def_of_ne_zero hn_ne, Complex.norm_eq_abs, Complex.abs_exp]
  have hlog : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log hn_pos.le]
  have hre : (Complex.log (n : ℂ) * (-(τ : ℂ) * Complex.I)).re = 0 := by
    rw [hlog]
    generalize Real.log (n : ℝ) = L
    simp [Complex.mul_re]
  rw [hre, Real.exp_zero]

private lemma sum_inv_pow_Icc_eq {p : ℝ} (hp : 1 < p) :
    ∀ B : ℕ, 1 ≤ B →
      ∑ k ∈ Finset.Icc 2 B, (1 : ℝ) / p ^ k = (1 / (p - 1)) * (1 / p - 1 / p ^ B) := by
  intro B hB
  have hp_pos : 0 < p := lt_trans zero_lt_one hp
  have hp_sub : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  induction B, hB using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    have hIcc : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : m + 1 ∉ Finset.Icc 2 m := by simp
    rw [hIcc, Finset.sum_insert hnotmem, ih]
    have hpm : p ^ m ≠ 0 := pow_ne_zero m hp_pos.ne'
    rw [pow_succ]
    field_simp [hp_pos.ne', hp_sub, hpm]
    ring

private lemma sum_inv_pow_Icc_le {p : ℕ} (hp : 2 ≤ p) (B : ℕ) :
    ∑ k ∈ Finset.Icc 2 B, (1 : ℝ) / ((p : ℝ) ^ k) ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
  have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
  have hp_pos : (0 : ℝ) < (p : ℝ) := lt_trans zero_lt_one hp_gt
  have hp_sub : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.mpr hp_gt
  by_cases hB : 1 ≤ B
  · rw [sum_inv_pow_Icc_eq hp_gt B hB]
    have h1 : 0 ≤ (1 : ℝ) / (p : ℝ) ^ B := by positivity
    have h2 : (1 / ((p : ℝ) - 1)) * (1 / (p : ℝ) - 1 / (p : ℝ) ^ B) ≤
        (1 / ((p : ℝ) - 1)) * (1 / (p : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (one_div_nonneg.mpr hp_sub.le)
    have h3 : (1 / ((p : ℝ) - 1)) * (1 / (p : ℝ)) = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
      field_simp [hp_pos.ne', hp_sub.ne']
      ring
    linarith
  · have hB0 : B = 0 := by omega
    subst hB0
    have hempty : Finset.Icc 2 0 = ∅ := by simp
    rw [hempty, Finset.sum_empty]
    positivity

private lemma sum_inv_mul_sub_one_eq :
    ∀ B : ℕ, 1 ≤ B →
      ∑ p ∈ Finset.Icc 2 B, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) = 1 - 1 / (B : ℝ) := by
  intro B hB
  induction B, hB using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    have hIcc : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : m + 1 ∉ Finset.Icc 2 m := by simp
    rw [hIcc, Finset.sum_insert hnotmem, ih]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
    push_cast
    field_simp [hm_pos.ne', hm1_pos.ne']
    ring

private lemma sum_inv_mul_sub_one_le (B : ℕ) :
    ∑ p ∈ Finset.Icc 2 B, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 := by
  by_cases hB : 1 ≤ B
  · rw [sum_inv_mul_sub_one_eq B hB]
    have h1 : (0 : ℝ) ≤ 1 / (B : ℝ) := by positivity
    linarith
  · have hB0 : B = 0 := by omega
    subst hB0
    simp

private lemma prime_power_tail_le_one (A B : ℕ) (hA : 4 ≤ A) :
    ∑ n ∈ (Finset.Ioc A B).filter (fun n => ¬ Nat.Prime n),
      ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.log (n : ℝ)) ≤ 1 := by
  set T := ((Finset.Ioc A B).filter (fun n => ¬ Nat.Prime n)).filter IsPrimePow
  have hsum_eq :
      ∑ n ∈ (Finset.Ioc A B).filter (fun n => ¬ Nat.Prime n),
        ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.log (n : ℝ)) =
      ∑ n ∈ T, ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.log (n : ℝ)) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro n hn hnotT
    have hnotpp : ¬ IsPrimePow n := by
      intro hpp
      exact hnotT (Finset.mem_filter.mpr ⟨hn, hpp⟩)
    have hΛ : ArithmeticFunction.vonMangoldt n = 0 :=
      ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnotpp
    simp [hΛ]
  rw [hsum_eq]
  have hterm_le : ∀ n ∈ T,
      ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.log (n : ℝ)) ≤ 1 / (n : ℝ) := by
    intro n hn
    have hmem : n ∈ Finset.Ioc A B := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
    have hnotp : ¬ n.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2
    have hpp : IsPrimePow n := (Finset.mem_filter.mp hn).2
    have hn4 : 4 ≤ n := by
      have := (Finset.mem_Ioc.mp hmem).1
      omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    obtain ⟨p, k, hp, hk_pos, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      subst hk1
      rw [pow_one] at hnotp
      exact hnotp hp
    have hΛ : ArithmeticFunction.vonMangoldt (p ^ k) = Real.log (p : ℝ) := by
      rw [ArithmeticFunction.vonMangoldt_apply_pow hk_pos.ne',
          ArithmeticFunction.vonMangoldt_apply_prime hp]
    have hlogpk : Real.log ((p ^ k : ℕ) : ℝ) = (k : ℝ) * Real.log (p : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow]
    have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt1
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    rw [hΛ, hlogpk]
    have hcancel :
        Real.log (p : ℝ) / (((p ^ k : ℕ) : ℝ) * ((k : ℝ) * Real.log (p : ℝ))) =
        1 / (((p ^ k : ℕ) : ℝ) * (k : ℝ)) := by
      field_simp [hn_pos.ne', hlogp_pos.ne']
      ring
    rw [hcancel]
    apply one_div_le_one_div_of_le hn_pos
    nlinarith
  have h1 : ∑ n ∈ T, ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.log (n : ℝ)) ≤
      ∑ n ∈ T, (1 : ℝ) / (n : ℝ) := Finset.sum_le_sum hterm_le
  -- Map each n ∈ T injectively to (n.minFac, n.factorization n.minFac) ∈ [2, B] × [2, B]
  let φ : ℕ → ℕ × ℕ := fun n => (n.minFac, n.factorization n.minFac)
  have hφ_prop : ∀ n ∈ T,
      (φ n).1 ^ (φ n).2 = n ∧ φ n ∈ Finset.Icc 2 B ×ˢ Finset.Icc 2 B := by
    intro n hn
    have hmem : n ∈ Finset.Ioc A B := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
    have hnotp : ¬ n.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2
    have hpp : IsPrimePow n := (Finset.mem_filter.mp hn).2
    have hnB : n ≤ B := (Finset.mem_Ioc.mp hmem).2
    obtain ⟨p, k, hp, hk_pos, hpk⟩ := (isPrimePow_nat_iff n).mp hpp
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      subst hk1
      rw [pow_one] at hpk
      exact hnotp (hpk ▸ hp)
    have hn_ne1 : n ≠ 1 := by
      have := (Finset.mem_Ioc.mp hmem).1
      omega
    have hmin_prime : n.minFac.Prime := Nat.minFac_prime hn_ne1
    have hmin_dvd : n.minFac ∣ p ^ k := hpk ▸ Nat.minFac_dvd n
    have hmin_dvd_p : n.minFac ∣ p := hmin_prime.dvd_of_dvd_pow hmin_dvd
    have hmin_eq : n.minFac = p := (Nat.prime_dvd_prime_iff_eq hmin_prime hp).mp hmin_dvd_p
    have hfac_eq : n.factorization p = k := by
      rw [← hpk, Nat.Prime.factorization_pow hp]
      simp
    have hφ_eq : φ n = (p, k) := by
      dsimp only [φ]
      rw [hmin_eq, hfac_eq]
    rw [hφ_eq]
    refine ⟨hpk, Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, ?_⟩,
      Finset.mem_Icc.mpr ⟨hk2, ?_⟩⟩⟩
    · have hp_le_pk : p ≤ p ^ k := Nat.le_self_pow hk_pos.ne' p
      omega
    · have hk_le_2k : k ≤ 2 ^ k := Nat.le_of_lt (Nat.lt_two_pow_self)
      have h2k_le_pk : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
      omega
  have hφ_inj : Set.InjOn φ T := by
    intro a ha b hb hab
    have ha' := (hφ_prop a ha).1
    have hb' := (hφ_prop b hb).1
    rw [← ha', ← hb', hab]
  have h2 : ∑ n ∈ T, (1 : ℝ) / (n : ℝ) =
      ∑ pk ∈ T.image φ, (1 : ℝ) / ((pk.1 : ℝ) ^ pk.2) := by
    rw [Finset.sum_image hφ_inj]
    apply Finset.sum_congr rfl
    intro n hn
    have hrec := (hφ_prop n hn).1
    conv_lhs => rw [← hrec]
    rw [Nat.cast_pow]
  have hsub : T.image φ ⊆ Finset.Icc 2 B ×ˢ Finset.Icc 2 B := by
    intro pk hpk
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hpk
    exact (hφ_prop n hn).2
  have h3 : ∑ pk ∈ T.image φ, (1 : ℝ) / ((pk.1 : ℝ) ^ pk.2) ≤
      ∑ pk ∈ Finset.Icc 2 B ×ˢ Finset.Icc 2 B, (1 : ℝ) / ((pk.1 : ℝ) ^ pk.2) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro pk _ _
    positivity
  have h4 : ∑ pk ∈ Finset.Icc 2 B ×ˢ Finset.Icc 2 B, (1 : ℝ) / ((pk.1 : ℝ) ^ pk.2) ≤ 1 := by
    rw [Finset.sum_product]
    calc
      ∑ p ∈ Finset.Icc 2 B, ∑ k ∈ Finset.Icc 2 B, (1 : ℝ) / ((p : ℝ) ^ k)
        ≤ ∑ p ∈ Finset.Icc 2 B, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
          apply Finset.sum_le_sum
          intro p hp
          exact sum_inv_pow_Icc_le (Finset.mem_Icc.mp hp).1 B
      _ ≤ 1 := sum_inv_mul_sub_one_le B
  linarith

private lemma abel_summation_Ioc (a : ℕ → ℂ) (w : ℕ → ℝ) (A B : ℕ) (hAB : A < B) :
    ∑ n ∈ Finset.Ioc A B, a n * (w n : ℂ) =
      (∑ n ∈ Finset.Icc 1 B, a n) * (w B : ℂ) -
      (∑ n ∈ Finset.Icc 1 A, a n) * (w (A + 1) : ℂ) +
      ∑ n ∈ Finset.Icc (A + 1) (B - 1),
        (∑ m ∈ Finset.Icc 1 n, a m) * ((w n - w (n + 1) : ℝ) : ℂ) := by
  have hB_ge : A + 1 ≤ B := hAB
  induction B, hB_ge using Nat.le_induction with
  | base =>
    have hIoc : Finset.Ioc A (A + 1) = {A + 1} := by
      ext k
      simp only [Finset.mem_Ioc, Finset.mem_singleton]
      omega
    have hIcc_empty : Finset.Icc (A + 1) (A + 1 - 1) = ∅ := by
      ext k
      simp only [Finset.mem_Icc, Finset.not_mem_empty, iff_false]
      omega
    have hIcc_step : Finset.Icc 1 (A + 1) = insert (A + 1) (Finset.Icc 1 A) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : A + 1 ∉ Finset.Icc 1 A := by simp
    rw [hIoc, hIcc_empty, hIcc_step, Finset.sum_singleton, Finset.sum_empty,
        Finset.sum_insert hnotmem]
    ring
  | succ m hm ih =>
    have hIoc_step : Finset.Ioc A (m + 1) = insert (m + 1) (Finset.Ioc A m) := by
      ext k
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    have hnotmem_Ioc : m + 1 ∉ Finset.Ioc A m := by simp
    have hIcc_sum_step : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem_Icc1 : m + 1 ∉ Finset.Icc 1 m := by simp
    have hIcc_mid_step :
        Finset.Icc (A + 1) (m + 1 - 1) = insert m (Finset.Icc (A + 1) (m - 1)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem_mid : m ∉ Finset.Icc (A + 1) (m - 1) := by
      simp only [Finset.mem_Icc, not_and, not_le]
      omega
    rw [hIoc_step, Finset.sum_insert hnotmem_Ioc, ih (by omega),
        hIcc_sum_step, Finset.sum_insert hnotmem_Icc1,
        hIcc_mid_step, Finset.sum_insert hnotmem_mid]
    push_cast
    ring

private lemma weight_diff_bound {n : ℕ} (hn : 4 ≤ n) :
    let w : ℕ → ℝ := fun m => 1 / ((m : ℝ) * Real.log (m : ℝ))
    0 ≤ w n - w (n + 1) ∧
      ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) * (w n - w (n + 1)) ≤
        4 * (1 / (Real.log (n : ℝ)) ^ 2 - 1 / (Real.log ((n + 1 : ℕ) : ℝ)) ^ 2) := by
  intro w
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n + 1 by omega)
  have hlogn_gt1 : (1 : ℝ) < Real.log (n : ℝ) := one_lt_log_nat hn
  have hlogn_pos : 0 < Real.log (n : ℝ) := lt_trans zero_lt_one hlogn_gt1
  have hlogn1_gt1 : (1 : ℝ) < Real.log ((n + 1 : ℕ) : ℝ) := one_lt_log_nat (by omega)
  have hlogn1_pos : 0 < Real.log ((n + 1 : ℕ) : ℝ) := lt_trans zero_lt_one hlogn1_gt1
  have hlog_le : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
    Real.log_le_log hn_pos (by exact_mod_cast (show n ≤ n + 1 by omega))
  have hw_nonneg : 0 ≤ w n - w (n + 1) := by
    dsimp only [w]
    apply sub_nonneg.mpr
    apply one_div_le_one_div_of_le (mul_pos hn_pos hlogn_pos)
    have hn_le : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show n ≤ n + 1 by omega)
    exact mul_le_mul hn_le hlog_le hlogn_pos.le hn1_pos.le
  refine ⟨hw_nonneg, ?_⟩
  -- Upper bound on log(n+1) - log(n) ≤ 1/n
  have hlog_diff_upper : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
    have h1 : Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ≤ ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hn1_pos hn_pos)
    rw [Real.log_div hn1_pos.ne' hn_pos.ne'] at h1
    have h2 : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = 1 / (n : ℝ) := by
      push_cast
      field_simp [hn_pos.ne']
    linarith
  -- Lower bound on log(n+1) - log(n) ≥ 1/(n+1)
  have hlog_diff_lower : 1 / ((n + 1 : ℕ) : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
    have h1 : Real.log ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤ (n : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hn_pos hn1_pos)
    rw [Real.log_div hn_pos.ne' hn1_pos.ne'] at h1
    have h2 : (n : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 = -(1 / ((n + 1 : ℕ) : ℝ)) := by
      push_cast
      field_simp [hn1_pos.ne']
    linarith
  -- Hence w(n) - w(n+1) ≤ 2 / (n * (n + 1) * log n)
  have hw_diff_upper : w n - w (n + 1) ≤ 2 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ)) := by
    set u : ℝ := (n : ℝ)
    set v : ℝ := ((n + 1 : ℕ) : ℝ)
    set lu : ℝ := Real.log (n : ℝ)
    set lv : ℝ := Real.log ((n + 1 : ℕ) : ℝ)
    have hnum : v * lv - u * lu ≤ 2 * lv := by
      have hid : v * lv - u * lu = lv + u * (lv - lu) := by
        dsimp only [u, v]
        push_cast
        ring
      have hmul : u * (lv - lu) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hlog_diff_upper hn_pos.le
        have hcancel : u * (1 / u) = 1 := by field_simp [hn_pos.ne']
        linarith
      linarith
    have hden_pos : 0 < u * lu * (v * lv) := by positivity
    have hw_eq : w n - w (n + 1) = (v * lv - u * lu) / (u * lu * (v * lv)) := by
      change 1 / (u * lu) - 1 / (v * lv) = (v * lv - u * lu) / (u * lu * (v * lv))
      rw [div_sub_div _ _ (mul_ne_zero hn_pos.ne' hlogn_pos.ne') (mul_ne_zero hn1_pos.ne' hlogn1_pos.ne')]
      ring
    rw [hw_eq]
    have hdiv := div_le_div_of_nonneg_right hnum hden_pos.le
    have hsimp : (2 * lv) / (u * lu * (v * lv)) = 2 / (u * v * lu) := by
      field_simp [hn_pos.ne', hn1_pos.ne', hlogn_pos.ne', hlogn1_pos.ne']
      ring
    linarith
  -- Multiply by n / (log n)^2 to get ≤ 2 / ((n + 1) * (log n)^3)
  have hmid1 :
      ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) * (w n - w (n + 1)) ≤
      2 / (((n + 1 : ℕ) : ℝ) * (Real.log (n : ℝ)) ^ 3) := by
    have hmul := mul_le_mul_of_nonneg_left hw_diff_upper (div_nonneg hn_pos.le (sq_nonneg (Real.log (n : ℝ))))
    have hsimp :
        ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) *
          (2 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ))) =
        2 / (((n + 1 : ℕ) : ℝ) * (Real.log (n : ℝ)) ^ 3) := by
      field_simp [hn_pos.ne', hn1_pos.ne', hlogn_pos.ne']
      ring
    linarith
  -- Lower bound 4 * (1 / (log n)^2 - 1 / (log (n+1))^2) ≥ 2 / ((n + 1) * (log n)^3)
  have hlogn1_le_2logn : Real.log ((n + 1 : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    have hinv_le1 : 1 / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast (show 1 ≤ n by omega))
    linarith
  have hmid2 :
      2 / (((n + 1 : ℕ) : ℝ) * (Real.log (n : ℝ)) ^ 3) ≤
      4 * (1 / (Real.log (n : ℝ)) ^ 2 - 1 / (Real.log ((n + 1 : ℕ) : ℝ)) ^ 2) := by
    set a := Real.log (n : ℝ)
    set b := Real.log ((n + 1 : ℕ) : ℝ)
    have hdiff_id : 1 / a ^ 2 - 1 / b ^ 2 = (b - a) * (b + a) / (a ^ 2 * b ^ 2) := by
      field_simp [hlogn_pos.ne', hlogn1_pos.ne']
      ring
    rw [hdiff_id]
    have hba_ge : 2 * a ≤ b + a := by linarith
    have hb2_le : b ^ 2 ≤ 4 * a ^ 2 := by nlinarith [hlogn_pos, hlogn1_pos, hlogn1_le_2logn]
    have hnum_ge : (1 / ((n + 1 : ℕ) : ℝ)) * (2 * a) ≤ (b - a) * (b + a) :=
      mul_le_mul hlog_diff_lower hba_ge (by positivity) (sub_nonneg.mpr hlog_le)
    have hden_le : a ^ 2 * b ^ 2 ≤ 4 * a ^ 4 := by nlinarith [sq_nonneg a, hb2_le]
    have hfrac1 :
        ((1 / ((n + 1 : ℕ) : ℝ)) * (2 * a)) / (4 * a ^ 4) ≤
        ((b - a) * (b + a)) / (a ^ 2 * b ^ 2) := by
      calc
        ((1 / ((n + 1 : ℕ) : ℝ)) * (2 * a)) / (4 * a ^ 4)
          ≤ ((1 / ((n + 1 : ℕ) : ℝ)) * (2 * a)) / (a ^ 2 * b ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
        _ ≤ ((b - a) * (b + a)) / (a ^ 2 * b ^ 2) :=
            div_le_div_of_nonneg_right hnum_ge (by positivity)
    have hsimp :
        4 * (((1 / ((n + 1 : ℕ) : ℝ)) * (2 * a)) / (4 * a ^ 4)) =
        2 / (((n + 1 : ℕ) : ℝ) * a ^ 3) := by
      field_simp [hn1_pos.ne', hlogn_pos.ne']
      ring
    linarith
  exact le_trans hmid1 hmid2

private lemma sum_telescoping_inv_log_sq (A B : ℕ) (hA : 4 ≤ A) (hAB : A < B) :
    ∑ n ∈ Finset.Icc (A + 1) (B - 1),
      (1 / (Real.log (n : ℝ)) ^ 2 - 1 / (Real.log ((n + 1 : ℕ) : ℝ)) ^ 2) ≤ 1 := by
  have hB_ge : A + 1 ≤ B := hAB
  have hsum_eq :
      ∑ n ∈ Finset.Icc (A + 1) (B - 1),
        (1 / (Real.log (n : ℝ)) ^ 2 - 1 / (Real.log ((n + 1 : ℕ) : ℝ)) ^ 2) =
      1 / (Real.log ((A + 1 : ℕ) : ℝ)) ^ 2 - 1 / (Real.log (B : ℝ)) ^ 2 := by
    induction B, hB_ge using Nat.le_induction with
    | base =>
      have hempty : Finset.Icc (A + 1) (A + 1 - 1) = ∅ := by
        ext k
        simp only [Finset.mem_Icc, Finset.not_mem_empty, iff_false]
        omega
      rw [hempty, Finset.sum_empty, sub_self]
    | succ m hm ih =>
      have hstep : Finset.Icc (A + 1) (m + 1 - 1) = insert m (Finset.Icc (A + 1) (m - 1)) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : m ∉ Finset.Icc (A + 1) (m - 1) := by
        simp only [Finset.mem_Icc, not_and, not_le]
        omega
      rw [hstep, Finset.sum_insert hnotmem, ih (by omega)]
      ring
  rw [hsum_eq]
  have hlogA1 : (1 : ℝ) < Real.log ((A + 1 : ℕ) : ℝ) := one_lt_log_nat (by omega)
  have hsq : (1 : ℝ) ≤ (Real.log ((A + 1 : ℕ) : ℝ)) ^ 2 := by nlinarith
  have h1 : 1 / (Real.log ((A + 1 : ℕ) : ℝ)) ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr hsq
  have h2 : 0 ≤ 1 / (Real.log (B : ℝ)) ^ 2 := by positivity
  linarith

/-- Uniform absolute bound for twisted prime reciprocal sums deduced from a twisted Chebyshev
bound via finite Abel summation and prime-power removal. -/
theorem twisted_prime_reciprocal_sum_le_of_chebyshev :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (r : ℕ) [NeZero r] (ψ : DirichletCharacter ℂ r) (τ : ℝ) (A B : ℕ),
        4 ≤ A → A ≤ B →
        (∀ X : ℕ, A ≤ X → X ≤ B →
          ‖∑ n ∈ Finset.Icc 1 X,
              (ArithmeticFunction.vonMangoldt n : ℂ) * ψ (n : ZMod r) *
                (n : ℂ) ^ (-(τ : ℂ) * Complex.I)‖ ≤
            (X : ℝ) / (Real.log (X : ℝ)) ^ 2) →
        ‖∑ p ∈ (Finset.Ioc A B).filter Nat.Prime,
            ψ (p : ZMod r) * (p : ℂ) ^ (-(τ : ℂ) * Complex.I) / (p : ℂ)‖ ≤ C := by
  refine ⟨7, by norm_num, ?_⟩
  intro r _ ψ τ A B hA hAB hCheb
  by_cases hEq : A = B
  · subst hEq
    simp
  have hAltB : A < B := lt_of_le_of_ne hAB hEq
  let a : ℕ → ℂ := fun n =>
    (ArithmeticFunction.vonMangoldt n : ℂ) * ψ (n : ZMod r) * (n : ℂ) ^ (-(τ : ℂ) * Complex.I)
  let w : ℕ → ℝ := fun n => 1 / ((n : ℝ) * Real.log (n : ℝ))
  -- Split ∑_{n ∈ (A, B]} a(n) w(n) into primes and non-primes
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Ioc A B) Nat.Prime
    (fun n => a n * (w n : ℂ))
  have hprime_eq :
      ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, a p * (w p : ℂ) =
      ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime,
        ψ (p : ZMod r) * (p : ℂ) ^ (-(τ : ℂ) * Complex.I) / (p : ℂ) := by
    apply Finset.sum_congr rfl
    intro p hp
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp_prime.one_lt)
    have hlogp_ne : (Real.log (p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlogp_pos.ne'
    have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
    dsimp only [a, w]
    rw [ArithmeticFunction.vonMangoldt_apply_prime hp_prime,
        Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_natCast]
    generalize (Real.log (p : ℝ) : ℂ) = L at hlogp_ne ⊢
    field_simp [hlogp_ne, hp_ne]
    ring
  have hprime_diff :
      ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime,
        ψ (p : ZMod r) * (p : ℂ) ^ (-(τ : ℂ) * Complex.I) / (p : ℂ) =
      (∑ n ∈ Finset.Ioc A B, a n * (w n : ℂ)) -
      (∑ n ∈ (Finset.Ioc A B).filter (fun n => ¬ Nat.Prime n), a n * (w n : ℂ)) := by
    rw [← hprime_eq]
    exact eq_sub_of_add_eq hsplit
  rw [hprime_diff]
  have htri :
      ‖(∑ n ∈ Finset.Ioc A B, a n * (w n : ℂ)) -
        (∑ n ∈ (Finset.Ioc A B).filter (fun n => ¬ Nat.Prime n), a n * (w n : ℂ))‖ ≤
      ‖∑ n ∈ Finset.Ioc A B, a n * (w n : ℂ)‖ +
      ‖∑ n ∈ (Finset.Ioc A B).filter (fun n => ¬ Nat.Prime n), a n * (w n : ℂ)‖ :=
    norm_sub_le _ _
  -- Bound the non-prime tail by 1
  have htail_le :
      ‖∑ n ∈ (Finset.Ioc A B).filter (fun n => ¬ Nat.Prime n), a n * (w n : ℂ)‖ ≤ 1 := by
    calc
      ‖∑ n ∈ (Finset.Ioc A B).filter (fun n => ¬ Nat.Prime n), a n * (w n : ℂ)‖
        ≤ ∑ n ∈ (Finset.Ioc A B).filter (fun n => ¬ Nat.Prime n), ‖a n * (w n : ℂ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ n ∈ (Finset.Ioc A B).filter (fun n => ¬ Nat.Prime n),
            ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.log (n : ℝ)) := by
          apply Finset.sum_le_sum
          intro n hn
          have hnA : A < n := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1
          have hn4 : 4 ≤ n := by omega
          have hn1 : 1 ≤ n := by omega
          have hΛ_nonneg : 0 ≤ ArithmeticFunction.vonMangoldt n :=
            ArithmeticFunction.vonMangoldt_nonneg
          have hw_nonneg : 0 ≤ w n := by
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
            have hlogn_pos : 0 < Real.log (n : ℝ) := lt_trans zero_lt_one (one_lt_log_nat hn4)
            dsimp only [w]
            positivity
          dsimp only [a]
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg hΛ_nonneg, Real.norm_of_nonneg hw_nonneg,
              norm_nat_cpow_neg_mul_I hn1 τ, mul_one]
          have hψ : ‖ψ (n : ZMod r)‖ ≤ 1 := dirichletChar_norm_le_one ψ (n : ZMod r)
          have hmul : ArithmeticFunction.vonMangoldt n * ‖ψ (n : ZMod r)‖ * w n ≤
              ArithmeticFunction.vonMangoldt n * 1 * w n := by
            apply mul_le_mul_of_nonneg_right _ hw_nonneg
            exact mul_le_mul_of_nonneg_left hψ hΛ_nonneg
          have hrhs : ArithmeticFunction.vonMangoldt n * 1 * w n =
              ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.log (n : ℝ)) := by
            dsimp only [w]
            ring
          linarith
      _ ≤ 1 := prime_power_tail_le_one A B hA
  -- Bound the main Abel sum by 6
  have hmain_le : ‖∑ n ∈ Finset.Ioc A B, a n * (w n : ℂ)‖ ≤ 6 := by
    rw [abel_summation_Ioc a w A B hAltB]
    have hnorm1 :
        ‖(∑ n ∈ Finset.Icc 1 B, a n) * (w B : ℂ) -
          (∑ n ∈ Finset.Icc 1 A, a n) * (w (A + 1) : ℂ) +
          ∑ n ∈ Finset.Icc (A + 1) (B - 1),
            (∑ m ∈ Finset.Icc 1 n, a m) * ((w n - w (n + 1) : ℝ) : ℂ)‖ ≤
        ‖(∑ n ∈ Finset.Icc 1 B, a n) * (w B : ℂ)‖ +
        ‖(∑ n ∈ Finset.Icc 1 A, a n) * (w (A + 1) : ℂ)‖ +
        ‖∑ n ∈ Finset.Icc (A + 1) (B - 1),
            (∑ m ∈ Finset.Icc 1 n, a m) * ((w n - w (n + 1) : ℝ) : ℂ)‖ := by
      have h1 := norm_add_le
        ((∑ n ∈ Finset.Icc 1 B, a n) * (w B : ℂ) - (∑ n ∈ Finset.Icc 1 A, a n) * (w (A + 1) : ℂ))
        (∑ n ∈ Finset.Icc (A + 1) (B - 1),
          (∑ m ∈ Finset.Icc 1 n, a m) * ((w n - w (n + 1) : ℝ) : ℂ))
      have h2 := norm_sub_le
        ((∑ n ∈ Finset.Icc 1 B, a n) * (w B : ℂ))
        ((∑ n ∈ Finset.Icc 1 A, a n) * (w (A + 1) : ℂ))
      linarith
    -- Boundary term at B: ≤ 1
    have hB_term : ‖(∑ n ∈ Finset.Icc 1 B, a n) * (w B : ℂ)‖ ≤ 1 := by
      have hB4 : 4 ≤ B := by omega
      have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
      have hlogB_gt1 : (1 : ℝ) < Real.log (B : ℝ) := one_lt_log_nat hB4
      have hlogB_pos : 0 < Real.log (B : ℝ) := lt_trans zero_lt_one hlogB_gt1
      have hwB_nonneg : 0 ≤ w B := by dsimp only [w]; positivity
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hwB_nonneg]
      have hS := hCheb B hAB le_rfl
      have hmul := mul_le_mul_of_nonneg_right hS hwB_nonneg
      have heq : ((B : ℝ) / (Real.log (B : ℝ)) ^ 2) * w B = 1 / (Real.log (B : ℝ)) ^ 3 := by
        dsimp only [w]
        field_simp [hB_pos.ne', hlogB_pos.ne']
        ring
      have hcube : (1 : ℝ) ≤ (Real.log (B : ℝ)) ^ 3 := by nlinarith
      have hle1 : 1 / (Real.log (B : ℝ)) ^ 3 ≤ 1 := (div_le_one (by positivity)).mpr hcube
      linarith
    -- Boundary term at A: ≤ 1
    have hA_term : ‖(∑ n ∈ Finset.Icc 1 A, a n) * (w (A + 1) : ℂ)‖ ≤ 1 := by
      have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (show 0 < A by omega)
      have hA1_pos : (0 : ℝ) < ((A + 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < A + 1 by omega)
      have hlogA_gt1 : (1 : ℝ) < Real.log (A : ℝ) := one_lt_log_nat hA
      have hlogA_pos : 0 < Real.log (A : ℝ) := lt_trans zero_lt_one hlogA_gt1
      have hlogA1_pos : 0 < Real.log ((A + 1 : ℕ) : ℝ) :=
        lt_trans zero_lt_one (one_lt_log_nat (by omega))
      have hwA1_nonneg : 0 ≤ w (A + 1) := by dsimp only [w]; positivity
      have hwA1_le_wA : w (A + 1) ≤ w A := by
        have hwd := (weight_diff_bound hA).1
        linarith
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hwA1_nonneg]
      have hS := hCheb A le_rfl hAB
      have h1 : ‖∑ n ∈ Finset.Icc 1 A, a n‖ * w (A + 1) ≤
          ((A : ℝ) / (Real.log (A : ℝ)) ^ 2) * w A :=
        mul_le_mul hS hwA1_le_wA hwA1_nonneg (by positivity)
      have heq : ((A : ℝ) / (Real.log (A : ℝ)) ^ 2) * w A = 1 / (Real.log (A : ℝ)) ^ 3 := by
        dsimp only [w]
        field_simp [hA_pos.ne', hlogA_pos.ne']
        ring
      have hcube : (1 : ℝ) ≤ (Real.log (A : ℝ)) ^ 3 := by nlinarith
      have hle1 : 1 / (Real.log (A : ℝ)) ^ 3 ≤ 1 := (div_le_one (by positivity)).mpr hcube
      linarith
    -- Middle sum: ≤ 4
    have hmid_term :
        ‖∑ n ∈ Finset.Icc (A + 1) (B - 1),
            (∑ m ∈ Finset.Icc 1 n, a m) * ((w n - w (n + 1) : ℝ) : ℂ)‖ ≤ 4 := by
      calc
        ‖∑ n ∈ Finset.Icc (A + 1) (B - 1),
            (∑ m ∈ Finset.Icc 1 n, a m) * ((w n - w (n + 1) : ℝ) : ℂ)‖
          ≤ ∑ n ∈ Finset.Icc (A + 1) (B - 1),
              ‖(∑ m ∈ Finset.Icc 1 n, a m) * ((w n - w (n + 1) : ℝ) : ℂ)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.Icc (A + 1) (B - 1),
              4 * (1 / (Real.log (n : ℝ)) ^ 2 - 1 / (Real.log ((n + 1 : ℕ) : ℝ)) ^ 2) := by
            apply Finset.sum_le_sum
            intro n hn
            have hn_ge : A + 1 ≤ n := (Finset.mem_Icc.mp hn).1
            have hn_le : n ≤ B - 1 := (Finset.mem_Icc.mp hn).2
            have hn4 : 4 ≤ n := by omega
            have hwd := weight_diff_bound hn4
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hwd.1]
            have hSn := hCheb n (by omega) (by omega)
            exact le_trans (mul_le_mul_of_nonneg_right hSn hwd.1) hwd.2
        _ = 4 * ∑ n ∈ Finset.Icc (A + 1) (B - 1),
              (1 / (Real.log (n : ℝ)) ^ 2 - 1 / (Real.log ((n + 1 : ℕ) : ℝ)) ^ 2) := by
            rw [Finset.mul_sum]
        _ ≤ 4 * 1 :=
            mul_le_mul_of_nonneg_left (sum_telescoping_inv_log_sq A B hA hAltB) (by norm_num)
        _ = 4 := mul_one 4
    linarith
  linarith

end ErdosDiscrepancy.Impl.BorweinChoiCoons.PrimeSums.PerronTwist
