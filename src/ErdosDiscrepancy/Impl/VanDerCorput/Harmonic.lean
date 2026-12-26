import Mathlib

/-!
# Elementary harmonic-sum bounds

Used in the van der Corput argument (Section 3 of Tao's Erdős discrepancy paper).
-/

namespace ErdosDiscrepancy.Impl.VanDerCorput

open scoped BigOperators

/-- Lower bound for a harmonic sum by a logarithm. -/
theorem sum_inv_ge_log (M N : ℕ) (hMN : M ≤ N) :
    Real.log (((N : ℝ) + 1) / ((M : ℝ) + 1)) ≤
      ∑ n ∈ Finset.Ioc M N, (1 : ℝ) / (n : ℝ) := by
  induction N, hMN using Nat.le_induction with
  | base =>
      simp [Finset.Ioc_self]
  | succ N hMN ih =>
      have hsum : ∑ n ∈ Finset.Ioc M (N + 1), (1 : ℝ) / (n : ℝ) =
          (∑ n ∈ Finset.Ioc M N, (1 : ℝ) / (n : ℝ)) +
            (1 : ℝ) / ((N + 1 : ℕ) : ℝ) := by
        rw [Finset.sum_Ioc_succ_top hMN]
      rw [hsum]
      have hN1 : ((N : ℝ) + 1) ≠ 0 := by positivity
      have hM1 : ((M : ℝ) + 1) ≠ 0 := by positivity
      have hN2 : ((N : ℝ) + 2) ≠ 0 := by positivity
      have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have hlog : Real.log (((N : ℝ) + 2) / ((M : ℝ) + 1)) =
          Real.log (((N : ℝ) + 1) / ((M : ℝ) + 1)) +
            Real.log (((N : ℝ) + 2) / ((N : ℝ) + 1)) := by
        rw [Real.log_div hN2 hM1, Real.log_div hN1 hM1, Real.log_div hN2 hN1]
        ring
      have hstep : Real.log (((N : ℝ) + 2) / ((N : ℝ) + 1)) ≤
          (1 : ℝ) / ((N : ℝ) + 1) := by
        have hxpos : 0 < ((N : ℝ) + 2) / ((N : ℝ) + 1) := by positivity
        have h := Real.log_le_sub_one_of_pos hxpos
        have hsub : ((N : ℝ) + 2) / ((N : ℝ) + 1) - 1 =
            (1 : ℝ) / ((N : ℝ) + 1) := by
          field_simp [hN1]
          ring
        linarith
      have harg : ((N : ℝ) + 1 + 1) = (N : ℝ) + 2 := by ring
      rw [harg, hlog]
      linarith

/-- Upper bound for the harmonic sum up to `N`. -/
theorem sum_inv_le_one_add_log (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · induction N, hN using Nat.le_induction with
    | base => simp
    | succ N hN ih =>
        have hsum : ∑ n ∈ Finset.Icc 1 (N + 1), (1 : ℝ) / (n : ℝ) =
            (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ)) +
              (1 : ℝ) / ((N + 1 : ℕ) : ℝ) := by
          rw [Finset.sum_Icc_succ_top (by omega)]
        rw [hsum]
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
        have hN1pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
        have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        have hstep : (1 : ℝ) / ((N : ℝ) + 1) ≤
            Real.log (((N : ℝ) + 1) / (N : ℝ)) := by
          have hxpos : 0 < (N : ℝ) / ((N : ℝ) + 1) := by positivity
          have h := Real.log_le_sub_one_of_pos hxpos
          have hsub : (N : ℝ) / ((N : ℝ) + 1) - 1 = -(1 / ((N : ℝ) + 1)) := by
            field_simp [hN1pos.ne']
          have h1 : Real.log ((N : ℝ) / ((N : ℝ) + 1)) ≤ -(1 / ((N : ℝ) + 1)) := by
            rw [hsub] at h
            exact h
          have hlog : Real.log (((N : ℝ) + 1) / (N : ℝ)) =
              -Real.log ((N : ℝ) / ((N : ℝ) + 1)) := by
            have hinv : ((N : ℝ) + 1) / (N : ℝ) =
                ((N : ℝ) / ((N : ℝ) + 1))⁻¹ := by
              field_simp [hNpos.ne', hN1pos.ne']
            rw [hinv, Real.log_inv]
          rw [hlog]
          linarith
        have hlog' : Real.log ((N : ℝ) + 1) =
            Real.log (N : ℝ) + Real.log (((N : ℝ) + 1) / (N : ℝ)) := by
          rw [Real.log_div hN1pos.ne' hNpos.ne']
          ring
        have hfin : (1 + Real.log (N : ℝ)) + Real.log (((N : ℝ) + 1) / (N : ℝ)) =
            1 + Real.log ((N : ℝ) + 1) := by
          rw [hlog']
          ring
        rw [← hfin]
        linarith

/-- The logarithmic harmonic sum over `(sqrt X, X]` is at most `2 log X` for large `X`. -/
theorem harmonic_Ioc_sqrt_le (X : ℝ) (hX : Real.exp 4 ≤ X) :
    ∑ n ∈ Finset.Ioc ⌊Real.sqrt X⌋₊ ⌊X⌋₊, (1 : ℝ) / (n : ℝ) ≤ 2 * Real.log X := by
  have hXpos : 0 < X := lt_of_lt_of_le (Real.exp_pos 4) hX
  have hX1 : (1 : ℝ) ≤ X := by
    have : (1 : ℝ) < Real.exp 4 :=
      (Real.one_lt_exp_iff).mpr (by norm_num)
    linarith
  have hlog4 : (4 : ℝ) ≤ Real.log X := by
    have h := Real.log_le_log (Real.exp_pos 4) hX
    rwa [Real.log_exp] at h
  have hN1 : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by simpa using hX1)
  have hsub : Finset.Ioc ⌊Real.sqrt X⌋₊ ⌊X⌋₊ ⊆ Finset.Icc 1 ⌊X⌋₊ := by
    intro n hn
    simp only [Finset.mem_Ioc] at hn
    simp only [Finset.mem_Icc]
    have hn1 : 1 ≤ n := by
      have : (0 : ℕ) ≤ ⌊Real.sqrt X⌋₊ := Nat.zero_le _
      omega
    exact ⟨hn1, hn.2⟩
  calc (∑ n ∈ Finset.Ioc ⌊Real.sqrt X⌋₊ ⌊X⌋₊, (1 : ℝ) / (n : ℝ))
      ≤ ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (1 : ℝ) / (n : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
        intro i _ _
        positivity
    _ ≤ 1 + Real.log ((⌊X⌋₊ : ℕ) : ℝ) := sum_inv_le_one_add_log _
    _ ≤ 1 + Real.log X := by
        have hNpos : (0 : ℝ) < ((⌊X⌋₊ : ℕ) : ℝ) := by
          exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN1)
        have hle : ((⌊X⌋₊ : ℕ) : ℝ) ≤ X := Nat.floor_le hXpos.le
        have hlog := Real.log_le_log hNpos hle
        linarith
    _ ≤ 2 * Real.log X := by linarith

/-- The logarithmic harmonic sum over `(sqrt X, X]` is at least `(1/4) log X` for large `X`. -/
theorem harmonic_Ioc_sqrt_ge (X : ℝ) (hX : Real.exp 4 ≤ X) :
    (1 / 4 : ℝ) * Real.log X ≤
      ∑ n ∈ Finset.Ioc ⌊Real.sqrt X⌋₊ ⌊X⌋₊, (1 : ℝ) / (n : ℝ) := by
  set M : ℕ := ⌊Real.sqrt X⌋₊ with hM
  set N : ℕ := ⌊X⌋₊ with hN
  have hXpos : 0 < X := lt_of_lt_of_le (Real.exp_pos 4) hX
  have hX1 : (1 : ℝ) ≤ X := by
    have : (1 : ℝ) < Real.exp 4 :=
      (Real.one_lt_exp_iff).mpr (by norm_num)
    linarith
  have hlog4 : (4 : ℝ) ≤ Real.log X := by
    have h := Real.log_le_log (Real.exp_pos 4) hX
    rwa [Real.log_exp] at h
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt X := Real.one_le_sqrt.mpr hX1
  have hsqrtle : Real.sqrt X ≤ X := by
    have hsq : (Real.sqrt X) ^ 2 = X := Real.sq_sqrt hXpos.le
    have hsqrt_nonneg : 0 ≤ Real.sqrt X := Real.sqrt_nonneg X
    nlinarith [sq_nonneg (Real.sqrt X - 1)]
  have hMN : M ≤ N := by
    rw [hM, hN]
    exact Nat.floor_mono hsqrtle
  have h1 := sum_inv_ge_log M N hMN
  have hratio : X / (2 * Real.sqrt X) ≤
      (((N : ℝ) + 1) / ((M : ℝ) + 1)) := by
    have hNge : X ≤ (N : ℝ) + 1 := le_of_lt (Nat.lt_floor_add_one X)
    have hMle : (M : ℝ) ≤ Real.sqrt X := Nat.floor_le (Real.sqrt_nonneg X)
    have hMpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    have hsqrtpos : (0 : ℝ) < Real.sqrt X := lt_of_lt_of_le zero_lt_one hsqrt1
    rw [div_le_div_iff₀ (by positivity) hMpos]
    have hmul1 : X * ((M : ℝ) + 1) ≤ ((N : ℝ) + 1) * ((M : ℝ) + 1) := by
      gcongr
    have hmul2 : ((N : ℝ) + 1) * ((M : ℝ) + 1) ≤
        ((N : ℝ) + 1) * (2 * Real.sqrt X) := by
      have : (M : ℝ) + 1 ≤ 2 * Real.sqrt X := by linarith
      gcongr
    linarith
  have hratio_pos : 0 < X / (2 * Real.sqrt X) := by positivity
  have hlog_ratio : Real.log (X / (2 * Real.sqrt X)) ≤
      Real.log (((N : ℝ) + 1) / ((M : ℝ) + 1)) := by
    apply Real.log_le_log hratio_pos hratio
  have hsqrtne : Real.sqrt X ≠ 0 := (Real.sqrt_pos.mpr hXpos).ne'
  have hlog_eval : Real.log (X / (2 * Real.sqrt X)) =
      (1 / 2 : ℝ) * Real.log X - Real.log 2 := by
    rw [Real.log_div hXpos.ne' (by positivity)]
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hsqrtne]
    rw [Real.log_sqrt hXpos.le]
    ring
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hfin : (1 / 4 : ℝ) * Real.log X ≤ Real.log (X / (2 * Real.sqrt X)) := by
    rw [hlog_eval]
    linarith
  exact le_trans hfin (le_trans hlog_ratio h1)

end ErdosDiscrepancy.Impl.VanDerCorput
