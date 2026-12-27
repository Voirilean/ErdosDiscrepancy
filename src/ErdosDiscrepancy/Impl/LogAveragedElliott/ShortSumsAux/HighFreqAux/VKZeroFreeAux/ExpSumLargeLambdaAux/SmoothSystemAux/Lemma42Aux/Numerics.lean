import Mathlib

noncomputable section

open scoped BigOperators Classical
open Real

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

set_option maxHeartbeats 2000000

/-! # Ford Lemma 4.2 (p. 36), numerical core

This module proves the numerical conjunction `vk42_numerics` used in the proof of
Ford's Lemma 4.2: Kevin Ford, *Vinogradov's integral and bounds for the Riemann zeta
function*, Proc. London Math. Soc. (3) 85 (2002), 565–633, Lemma 4.2, pp. 36–38.

Adapted from the verified partial proof draft
`docs/shared/notes/M02D6C2A1CBE/partial-proof-draft.lean`.
-/

private lemma one_sub_inv_le_pow (h : ℕ) (hh : 2 ≤ h) (m : ℕ) :
    1 - (m : ℝ) / (h : ℝ) ≤ (1 - 1 / (h : ℝ)) ^ m := by
  have hhpos : (0 : ℝ) < (h : ℝ) := by positivity
  have h1 : (-2 : ℝ) ≤ -(1 / (h : ℝ)) := by
    have : 1 / (h : ℝ) ≤ 1 := by rw [div_le_one hhpos]; exact_mod_cast (by omega : 1 ≤ h)
    linarith
  have := one_add_mul_le_pow (a := -(1 / (h : ℝ))) h1 m
  have h2 : (1 : ℝ) + (m : ℝ) * (-(1 / (h : ℝ))) = 1 - (m : ℝ) / (h : ℝ) := by ring
  have h3 : (1 : ℝ) + (-(1 / (h : ℝ))) = 1 - 1 / (h : ℝ) := by ring
  rw [h2, h3] at this
  exact this

private lemma exp_neg_le_one_sub_add_sq (x : ℝ) (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  let g : ℝ → ℝ := fun u => 1 - u + u ^ 2 / 2 - Real.exp (-u)
  have hderiv : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt g (-1 + u + Real.exp (-u)) u := by
    intro u _
    have h1 : HasDerivAt (fun u : ℝ => 1 - u) (-1) u := by
      simpa using (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)
    have h2 : HasDerivAt (fun u : ℝ => u ^ 2 / 2) u u := by
      have := (hasDerivAt_pow 2 u).div_const 2
      simpa using this
    have h3 : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-u)) u := by
      have hneg : HasDerivAt (fun u : ℝ => -u) (-1) u := by
        simpa using (hasDerivAt_id u).neg
      have := (Real.hasDerivAt_exp (-u)).comp u hneg
      simpa using this
    have := (h1.add h2).sub h3
    convert this using 1
    ring
  have hmono : MonotoneOn g (Set.Ici (0 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
    · intro u hu
      exact (hderiv u hu).continuousAt.continuousWithinAt
    · intro u hu
      exact (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [(hderiv u (interior_subset hu)).deriv]
      have := Real.add_one_le_exp (-u)
      linarith
  have hg0 : g 0 = 0 := by simp [g]
  have hle : g 0 ≤ g x := hmono (Set.left_mem_Ici) hx hx
  simp only [g] at hle hg0
  linarith

private lemma one_sub_inv_pos {h : ℕ} (hh : 2 ≤ h) : 0 < 1 - 1 / (h : ℝ) := by
  have hhpos : (0 : ℝ) < (h : ℝ) := by positivity
  have : 1 / (h : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hhpos (by norm_num)]
    nlinarith [show (2 : ℝ) ≤ h by exact_mod_cast hh]
  linarith

private lemma log_one_sub_inv_le (h : ℕ) (hh : 2 ≤ h) :
    Real.log (1 - 1 / (h : ℝ)) ≤ -1 / (h : ℝ) := by
  have hpos := one_sub_inv_pos hh
  have := Real.log_le_sub_one_of_pos hpos
  have hR : 1 - 1 / (h : ℝ) - 1 = -1 / (h : ℝ) := by ring
  linarith

private lemma neg_inv_pred_le_log_one_sub_inv (h : ℕ) (hh : 2 ≤ h) :
    -1 / ((h : ℝ) - 1) ≤ Real.log (1 - 1 / (h : ℝ)) := by
  have hhpos : (0 : ℝ) < (h : ℝ) := by positivity
  have hh1 : (0 : ℝ) < (h : ℝ) - 1 := by
    have : (2 : ℝ) ≤ h := by exact_mod_cast hh
    linarith
  have hpos := one_sub_inv_pos hh
  have hinv : (1 - 1 / (h : ℝ))⁻¹ = (h : ℝ) / ((h : ℝ) - 1) := by
    field_simp
  have hlog : Real.log ((1 - 1 / (h : ℝ))⁻¹) = - Real.log (1 - 1 / (h : ℝ)) := Real.log_inv _
  have h2 : Real.log ((1 - 1 / (h : ℝ))⁻¹) = Real.log (1 + 1 / ((h : ℝ) - 1)) := by
    rw [hinv]
    congr 1
    field_simp
  have h3 : Real.log (1 + 1 / ((h : ℝ) - 1)) ≤ 1 / ((h : ℝ) - 1) := by
    have hpos2 : 0 < 1 + 1 / ((h : ℝ) - 1) := by positivity
    have := Real.log_le_sub_one_of_pos hpos2
    have hR : 1 + 1 / ((h : ℝ) - 1) - 1 = 1 / ((h : ℝ) - 1) := by ring
    linarith
  have hthis : Real.log (1 - 1 / (h : ℝ)) = - Real.log (1 + 1 / ((h : ℝ) - 1)) := by linarith
  calc -1 / ((h : ℝ) - 1) = -(1 / ((h : ℝ) - 1)) := by ring
    _ ≤ - Real.log (1 + 1 / ((h : ℝ) - 1)) := neg_le_neg h3
    _ = Real.log (1 - 1 / (h : ℝ)) := hthis.symm

private lemma pow_le_exp_neg_div (h : ℕ) (hh : 2 ≤ h) (m : ℕ) :
    (1 - 1 / (h : ℝ)) ^ m ≤ Real.exp (-(m : ℝ) / (h : ℝ)) := by
  have halpha_pos := one_sub_inv_pos hh
  have hlog := log_one_sub_inv_le h hh
  calc (1 - 1 / (h : ℝ)) ^ m
      = (Real.exp (Real.log (1 - 1 / (h : ℝ)))) ^ m := by
          rw [Real.exp_log halpha_pos]
    _ = Real.exp ((m : ℝ) * Real.log (1 - 1 / (h : ℝ))) := by rw [Real.exp_nat_mul]
    _ ≤ Real.exp (-(m : ℝ) / (h : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
        have heq : (m : ℝ) * (-1 / (h : ℝ)) = -(m : ℝ) / (h : ℝ) := by ring
        linarith

private lemma exp_neg_div_le_pow (h : ℕ) (hh : 2 ≤ h) (m : ℕ) :
    Real.exp (-(m : ℝ) / ((h : ℝ) - 1)) ≤ (1 - 1 / (h : ℝ)) ^ m := by
  have halpha_pos := one_sub_inv_pos hh
  have hlog := neg_inv_pred_le_log_one_sub_inv h hh
  calc Real.exp (-(m : ℝ) / ((h : ℝ) - 1))
      = Real.exp ((m : ℝ) * (-1 / ((h : ℝ) - 1))) := by congr 1; ring
    _ ≤ Real.exp ((m : ℝ) * Real.log (1 - 1 / (h : ℝ))) := by
        apply Real.exp_le_exp.mpr
        have := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
        linarith
    _ = (Real.exp (Real.log (1 - 1 / (h : ℝ)))) ^ m := by rw [Real.exp_nat_mul]
    _ = (1 - 1 / (h : ℝ)) ^ m := by rw [Real.exp_log halpha_pos]

private lemma pow_le_one_sub_add_sq (h : ℕ) (hh : 2 ≤ h) (m : ℕ) :
    (1 - 1 / (h : ℝ)) ^ m ≤ 1 - (m : ℝ) / (h : ℝ) + (m : ℝ) ^ 2 / (2 * (h : ℝ) ^ 2) := by
  have hhpos : (0 : ℝ) < (h : ℝ) := by positivity
  have h1 := pow_le_exp_neg_div h hh m
  have h2 := exp_neg_le_one_sub_add_sq ((m : ℝ) / (h : ℝ)) (by positivity)
  have heq : -((m : ℝ) / (h : ℝ)) = -(m : ℝ) / (h : ℝ) := by ring
  rw [heq] at h2
  have hsq : ((m : ℝ) / (h : ℝ)) ^ 2 / 2 = (m : ℝ) ^ 2 / (2 * (h : ℝ) ^ 2) := by
    rw [div_pow]
    rw [div_div]
    rw [mul_comm (2 : ℝ)]
  linarith

private lemma log_four_le : Real.log 4 ≤ 13863 / 10000 := by
  have h : (4 : ℝ) = 2 ^ 2 := by norm_num
  rw [h, Real.log_pow]
  push_cast
  linarith [Real.log_two_lt_d9]

private lemma exp_five_div_twelve_le : Real.exp (5 / 12 : ℝ) ≤ 153 / 100 := by
  have hx0 : |(5 / 12 : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 12)]; norm_num
  have h := Real.exp_bound (x := (5 / 12 : ℝ)) hx0 (n := 3) (by norm_num)
  have hsum : (∑ m ∈ Finset.range 3, (5 / 12 : ℝ) ^ m / (m.factorial : ℝ)) ≤ 1504 / 1000 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.factorial]
  have herr : |(5 / 12 : ℝ)| ^ 3 *
      (((3 : ℕ).succ : ℝ) / (((3 : ℕ).factorial : ℝ) * (3 : ℕ))) ≤ 17 / 1000 := by
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 12)]
    norm_num [Nat.factorial]
  have h2 : Real.exp (5 / 12 : ℝ) -
      ∑ m ∈ Finset.range 3, (5 / 12 : ℝ) ^ m / (m.factorial : ℝ) ≤ 17 / 1000 :=
    le_trans (abs_le.mp h).2 herr
  linarith

private lemma exp_547_le : Real.exp (547 / 1000 : ℝ) ≤ 173 / 100 := by
  have hx0 : |(547 / 1000 : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 547 / 1000)]; norm_num
  have h := Real.exp_bound (x := (547 / 1000 : ℝ)) hx0 (n := 5) (by norm_num)
  have hsum : (∑ m ∈ Finset.range 5, (547 / 1000 : ℝ) ^ m / (m.factorial : ℝ)) ≤
      1728 / 1000 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.factorial]
  have herr : |(547 / 1000 : ℝ)| ^ 5 *
      (((5 : ℕ).succ : ℝ) / (((5 : ℕ).factorial : ℝ) * (5 : ℕ))) ≤ 2 / 1000 := by
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 547 / 1000)]
    norm_num [Nat.factorial]
  have h2 : Real.exp (547 / 1000 : ℝ) -
      ∑ m ∈ Finset.range 5, (547 / 1000 : ℝ) ^ m / (m.factorial : ℝ) ≤ 2 / 1000 :=
    le_trans (abs_le.mp h).2 herr
  linarith

private lemma exp_538_le : Real.exp (538 / 1000 : ℝ) ≤ 1715 / 1000 := by
  have hx0 : |(538 / 1000 : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 538 / 1000)]; norm_num
  have h := Real.exp_bound (x := (538 / 1000 : ℝ)) hx0 (n := 5) (by norm_num)
  have hsum : (∑ m ∈ Finset.range 5, (538 / 1000 : ℝ) ^ m / (m.factorial : ℝ)) ≤
      1713 / 1000 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.factorial]
  have herr : |(538 / 1000 : ℝ)| ^ 5 *
      (((5 : ℕ).succ : ℝ) / (((5 : ℕ).factorial : ℝ) * (5 : ℕ))) ≤ 2 / 1000 := by
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 538 / 1000)]
    norm_num [Nat.factorial]
  have h2 : Real.exp (538 / 1000 : ℝ) -
      ∑ m ∈ Finset.range 5, (538 / 1000 : ℝ) ^ m / (m.factorial : ℝ) ≤ 2 / 1000 :=
    le_trans (abs_le.mp h).2 herr
  linarith

private lemma exp_half_le : Real.exp (1 / 2 : ℝ) ≤ 5 / 3 := by
  have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have he : Real.exp 1 ≤ 25 / 9 := by
    linarith [Real.exp_one_lt_d9]
  have hsqle : Real.exp (1 / 2 : ℝ) ^ 2 ≤ (5 / 3 : ℝ) ^ 2 := by
    rw [hsq]; norm_num; linarith
  nlinarith [sq_nonneg (Real.exp (1 / 2 : ℝ) - 5 / 3)]

private lemma exp_neg_half_ge : (3 / 5 : ℝ) ≤ Real.exp (-(1 / 2)) := by
  have h := exp_half_le
  have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  rw [Real.exp_neg]
  have hinv : (Real.exp (1 / 2 : ℝ))⁻¹ ≥ (5 / 3 : ℝ)⁻¹ :=
    inv_le_inv_of_le hpos h
  have h53 : ((5 / 3 : ℝ))⁻¹ = 3 / 5 := by norm_num
  linarith

private lemma exp_99_200_le : Real.exp (99 / 200 : ℝ) ≤ 125 / 76 := by
  have hx0 : |(99 / 200 : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 99 / 200)]; norm_num
  have h := Real.exp_bound (x := (99 / 200 : ℝ)) hx0 (n := 4) (by norm_num)
  have hsum : (∑ m ∈ Finset.range 4, (99 / 200 : ℝ) ^ m / (m.factorial : ℝ)) ≤
      1638 / 1000 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.factorial]
  have herr : |(99 / 200 : ℝ)| ^ 4 *
      (((4 : ℕ).succ : ℝ) / (((4 : ℕ).factorial : ℝ) * (4 : ℕ))) ≤ 4 / 1000 := by
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 99 / 200)]
    norm_num [Nat.factorial]
  have h2 : Real.exp (99 / 200 : ℝ) -
      ∑ m ∈ Finset.range 4, (99 / 200 : ℝ) ^ m / (m.factorial : ℝ) ≤ 4 / 1000 :=
    le_trans (abs_le.mp h).2 herr
  linarith

private lemma exp_neg_99_200_ge : (608 / 1000 : ℝ) ≤ Real.exp (-(99 / 200)) := by
  have h := exp_99_200_le
  have hpos : 0 < Real.exp (99 / 200 : ℝ) := Real.exp_pos _
  rw [Real.exp_neg]
  have hinv : (125 / 76 : ℝ)⁻¹ ≤ (Real.exp (99 / 200 : ℝ))⁻¹ :=
    inv_anti₀ hpos h
  have h608 : ((125 / 76 : ℝ))⁻¹ = 608 / 1000 := by norm_num
  linarith

private lemma exp_half_le_165 : Real.exp (1 / 2 : ℝ) ≤ 165 / 100 := by
  have hx0 : |(1 / 2 : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num
  have h := Real.exp_bound (x := (1 / 2 : ℝ)) hx0 (n := 4) (by norm_num)
  have hsum : (∑ m ∈ Finset.range 4, (1 / 2 : ℝ) ^ m / (m.factorial : ℝ)) ≤
      1646 / 1000 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.factorial]
  have herr : |(1 / 2 : ℝ)| ^ 4 *
      (((4 : ℕ).succ : ℝ) / (((4 : ℕ).factorial : ℝ) * (4 : ℕ))) ≤ 4 / 1000 := by
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num [Nat.factorial]
  have h2 : Real.exp (1 / 2 : ℝ) -
      ∑ m ∈ Finset.range 4, (1 / 2 : ℝ) ^ m / (m.factorial : ℝ) ≤ 4 / 1000 :=
    le_trans (abs_le.mp h).2 herr
  linarith

private lemma exp_neg_half_ge_165 : (20 / 33 : ℝ) ≤ Real.exp (-(1 / 2)) := by
  have h := exp_half_le_165
  have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  rw [Real.exp_neg]
  have hinv : (165 / 100 : ℝ)⁻¹ ≤ (Real.exp (1 / 2 : ℝ))⁻¹ :=
    inv_anti₀ hpos h
  have h2033 : ((165 / 100 : ℝ))⁻¹ = 20 / 33 := by norm_num
  linarith

private lemma exp_1_100_le : Real.exp (1 / 100 : ℝ) ≤ 100 / 99 := by
  have h := Real.add_one_le_exp (-(1 / 100 : ℝ))
  rw [Real.exp_neg] at h
  have h' : 1 - (1 / 100 : ℝ) ≤ (Real.exp (1 / 100 : ℝ))⁻¹ := by
    have hsame : -(1 / 100 : ℝ) + 1 = 1 - 1 / 100 := by ring
    rwa [hsame] at h
  have hpos : (0 : ℝ) < 1 - 1 / 100 := by norm_num
  have hinv := inv_anti₀ hpos h'
  have hinv2 : Real.exp (1 / 100 : ℝ) ≤ (1 - (1 / 100 : ℝ))⁻¹ := by
    simpa using hinv
  have h99 : (1 - (1 / 100 : ℝ))⁻¹ = 100 / 99 := by norm_num
  rwa [h99] at hinv2

private lemma exp_51_100_le : Real.exp (51 / 100 : ℝ) ≤ 5 / 3 := by
  have hmul : Real.exp (51 / 100 : ℝ) =
      Real.exp (1 / 2 : ℝ) * Real.exp (1 / 100 : ℝ) := by
    rw [← Real.exp_add]
    congr 1
    norm_num
  rw [hmul]
  calc Real.exp (1 / 2 : ℝ) * Real.exp (1 / 100 : ℝ)
      ≤ (165 / 100 : ℝ) * (100 / 99 : ℝ) := by
        apply mul_le_mul exp_half_le_165 exp_1_100_le (Real.exp_pos _).le (by norm_num)
    _ = 5 / 3 := by norm_num

/-! ## The two numerical inequalities used in the induction -/

/-- First numerical inequality of the induction step: the constant
`k (8 j t)^2 (8 e t^2)^{2/ν}` is swallowed by `k^{4/ν}`. -/
private lemma keyA_const (k h t j : ℕ) (ν : ℝ)
    (hk : 60 ≤ k) (hhk : h ≤ k) (htk : t + h = k + 1) (h6t : 6 * t ≤ k)
    (hj2 : 2 ≤ j) (hjh : j ≤ h / 2) (hν0 : 0 < ν) (hνh : ν ≤ 2 / (h : ℝ)) :
    (k : ℝ) * (8 * ((j * t : ℕ) : ℝ)) ^ 2 * (8 * Real.exp 1 * (t : ℝ) ^ 2) ^ (2 / ν)
      ≤ (k : ℝ) ^ (4 / ν) := by
  have h51 : 51 ≤ h := by omega
  have hkpos : (0 : ℝ) < (k : ℝ) := by
    have : 0 < k := by omega
    exact_mod_cast this
  have hhpos : (0 : ℝ) < (h : ℝ) := by
    have : 0 < h := by omega
    exact_mod_cast this
  have hh51R : (51 : ℝ) ≤ (h : ℝ) := by exact_mod_cast h51
  have htpos : 1 ≤ t := by omega
  have hk_le : (k : ℝ) ≤ 6 * ((h : ℝ) - 1) / 5 := by
    have hnat : 5 * k ≤ 6 * (h - 1) := by omega
    have hR : ((5 * k : ℕ) : ℝ) ≤ ((6 * (h - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    have hh1 : ((h - 1 : ℕ) : ℝ) = (h : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ h)]; norm_num
    push_cast at hR
    rw [hh1] at hR
    linarith
  have hjR : (j : ℝ) ≤ (h : ℝ) / 2 := by
    have hnat : 2 * j ≤ h := by omega
    have hR : ((2 * j : ℕ) : ℝ) ≤ (h : ℝ) := by exact_mod_cast hnat
    push_cast at hR
    linarith
  have htR : (t : ℝ) ≤ (k : ℝ) / 6 := by
    have hnat : 6 * t ≤ k := h6t
    have hR : ((6 * t : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hnat
    push_cast at hR
    linarith
  have hjtR : ((j * t : ℕ) : ℝ) = (j : ℝ) * (t : ℝ) := by push_cast; ring
  have hjt_le : ((j * t : ℕ) : ℝ) ≤ ((h : ℝ) / 2) * ((k : ℝ) / 6) := by
    rw [hjtR]
    exact mul_le_mul hjR htR (by positivity) (by positivity)
  have hstep1 : (k : ℝ) * (8 * ((j * t : ℕ) : ℝ)) ^ 2 ≤ (h : ℝ) ^ 5 := by
    have hsq : (8 * ((j * t : ℕ) : ℝ)) ^ 2 ≤ (8 * (((h : ℝ) / 2) * ((k : ℝ) / 6))) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity) (by linarith)
    calc (k : ℝ) * (8 * ((j * t : ℕ) : ℝ)) ^ 2
        ≤ (k : ℝ) * (8 * (((h : ℝ) / 2) * ((k : ℝ) / 6))) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq hkpos.le
      _ = (4 / 9) * (h : ℝ) ^ 2 * (k : ℝ) ^ 3 := by ring
      _ ≤ (4 / 9) * (h : ℝ) ^ 2 * (6 * ((h : ℝ) - 1) / 5) ^ 3 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact pow_le_pow_left₀ (by positivity) hk_le 3
      _ = (96 / 125) * (h : ℝ) ^ 2 * ((h : ℝ) - 1) ^ 3 := by ring
      _ ≤ (96 / 125) * (h : ℝ) ^ 2 * (h : ℝ) ^ 3 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact pow_le_pow_left₀ (by linarith) (by linarith) 3
      _ = (96 / 125) * ((h : ℝ) ^ 2 * (h : ℝ) ^ 3) := by ring
      _ ≤ 1 * ((h : ℝ) ^ 2 * (h : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (h : ℝ) ^ 2 * (h : ℝ) ^ 3 := by rw [one_mul]
      _ = (h : ℝ) ^ 5 := by ring
  have hbase_ge1 : 1 ≤ (k : ℝ) * (8 * ((j * t : ℕ) : ℝ)) ^ 2 := by
    have hjt2 : (2 : ℝ) ≤ ((j * t : ℕ) : ℝ) := by
      have hn : 2 ≤ j * t := le_trans (by omega : 2 ≤ 2 * 1) (Nat.mul_le_mul hj2 htpos)
      exact_mod_cast hn
    have hk60 : (60 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith [sq_nonneg (8 * ((j * t : ℕ) : ℝ))]
  have hinv_nonneg : 0 < (1 : ℝ) / (h : ℝ) := by positivity
  have hexp_le : ν / 2 ≤ 1 / (h : ℝ) := by
    have hhν := hνh
    rw [div_eq_mul_inv] at hhν
    have h2 : (1 : ℝ) / (h : ℝ) = (h : ℝ)⁻¹ := one_div _
    rw [h2]
    nlinarith
  have h1 : ((k : ℝ) * (8 * ((j * t : ℕ) : ℝ)) ^ 2) ^ (ν / 2) ≤
      ((k : ℝ) * (8 * ((j * t : ℕ) : ℝ)) ^ 2) ^ (1 / (h : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hbase_ge1 hexp_le
  have h2 : ((k : ℝ) * (8 * ((j * t : ℕ) : ℝ)) ^ 2) ^ (1 / (h : ℝ)) ≤
      ((h : ℝ) ^ 5) ^ (1 / (h : ℝ)) := by
    apply Real.rpow_le_rpow (by positivity) hstep1 (by positivity)
  have h3 : ((h : ℝ) ^ 5) ^ (1 / (h : ℝ)) = (h : ℝ) ^ (5 / (h : ℝ)) := by
    rw [← Real.rpow_natCast (h : ℝ) 5, ← Real.rpow_mul hhpos.le]
    congr 1
    ring
  have hlogh : Real.log (h : ℝ) ≤ (h : ℝ) / 12 := by
    have hhdiv : 0 < (h : ℝ) / 51 := by positivity
    have hmul : Real.log (h : ℝ) = Real.log (51 : ℝ) + Real.log ((h : ℝ) / 51) := by
      rw [← Real.log_mul (by norm_num : (51 : ℝ) ≠ 0) (by positivity)]
      congr 1
      field_simp
    have hlog51 : Real.log (51 : ℝ) ≤ 6 * Real.log 2 := by
      have hle : (51 : ℝ) ≤ 64 := by norm_num
      have := Real.log_le_log (by norm_num : (0 : ℝ) < 51) hle
      have h64 : Real.log (64 : ℝ) = 6 * Real.log 2 := by
        have : (64 : ℝ) = 2 ^ 6 := by norm_num
        rw [this, Real.log_pow]
        norm_num
      linarith
    have hlogdiv : Real.log ((h : ℝ) / 51) ≤ (h : ℝ) / 51 - 1 := by
      have := Real.log_le_sub_one_of_pos hhdiv
      linarith
    have hlog2 : Real.log 2 ≤ 6932 / 10000 := by linarith [Real.log_two_lt_d9]
    have hcoef : (31592 / 10000 : ℝ) ≤ (h : ℝ) * (1 / 12 - 1 / 51) := by
      have h1 : ((13 / 204 : ℝ) * 51) ≤ (13 / 204 : ℝ) * (h : ℝ) :=
        mul_le_mul_of_nonneg_left hh51R (by norm_num)
      have h2 : ((13 / 204 : ℝ) * 51) = 13 / 4 := by norm_num
      have h3 : (1 / 12 - 1 / 51 : ℝ) = 13 / 204 := by norm_num
      have h4 : (31592 / 10000 : ℝ) ≤ 13 / 4 := by norm_num
      rw [h3]; linarith
    linarith
  have hpowh : (h : ℝ) ^ (5 / (h : ℝ)) ≤ 153 / 100 := by
    have hlogpow : Real.log ((h : ℝ) ^ (5 / (h : ℝ))) = (5 / (h : ℝ)) * Real.log (h : ℝ) :=
      Real.log_rpow hhpos _
    have hle : (5 / (h : ℝ)) * Real.log (h : ℝ) ≤ 5 / 12 := by
      have h2 := mul_le_mul_of_nonneg_left hlogh (by positivity : (0 : ℝ) ≤ 5 / (h : ℝ))
      have heq : (5 / (h : ℝ)) * ((h : ℝ) / 12) = 5 / 12 := by field_simp
      linarith
    calc (h : ℝ) ^ (5 / (h : ℝ))
        = Real.exp (Real.log ((h : ℝ) ^ (5 / (h : ℝ)))) :=
            (Real.exp_log (Real.rpow_pos_of_pos hhpos _)).symm
      _ = Real.exp ((5 / (h : ℝ)) * Real.log (h : ℝ)) := by rw [hlogpow]
      _ ≤ Real.exp (5 / 12) := Real.exp_le_exp.mpr hle
      _ ≤ 153 / 100 := exp_five_div_twelve_le
  have ht2 : (t : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 / 36 := by
    have ht0 : (0 : ℝ) ≤ (t : ℝ) := by positivity
    have := pow_le_pow_left₀ ht0 htR 2
    calc (t : ℝ) ^ 2 ≤ ((k : ℝ) / 6) ^ 2 := this
      _ = (k : ℝ) ^ 2 / 36 := by ring
  have he_le : Real.exp 1 ≤ 272 / 100 := by linarith [Real.exp_one_lt_d9]
  have hC : 8 * Real.exp 1 * (t : ℝ) ^ 2 ≤ (136 / 225) * (k : ℝ) ^ 2 := by
    have ht2nonneg : 0 ≤ (t : ℝ) ^ 2 := sq_nonneg _
    have h1 : 8 * Real.exp 1 * (t : ℝ) ^ 2 ≤ 8 * (272 / 100) * (t : ℝ) ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ ht2nonneg
      nlinarith [he_le]
    have h2 : 8 * (272 / 100) * (t : ℝ) ^ 2 ≤ 8 * (272 / 100) * ((k : ℝ) ^ 2 / 36) := by
      apply mul_le_mul_of_nonneg_left ht2 (by norm_num)
    have h3 : 8 * (272 / 100) * ((k : ℝ) ^ 2 / 36) = (136 / 225) * (k : ℝ) ^ 2 := by ring
    linarith
  have hbase_le : ((k : ℝ) * (8 * ((j * t : ℕ) : ℝ)) ^ 2) ^ (ν / 2) ≤
      (h : ℝ) ^ (5 / (h : ℝ)) := by
    calc ((k : ℝ) * (8 * ((j * t : ℕ) : ℝ)) ^ 2) ^ (ν / 2)
        ≤ ((k : ℝ) * (8 * ((j * t : ℕ) : ℝ)) ^ 2) ^ (1 / (h : ℝ)) := h1
      _ ≤ ((h : ℝ) ^ 5) ^ (1 / (h : ℝ)) := h2
      _ = (h : ℝ) ^ (5 / (h : ℝ)) := h3
  have hfinal : ((k : ℝ) * (8 * ((j * t : ℕ) : ℝ)) ^ 2) ^ (ν / 2) *
      (8 * Real.exp 1 * (t : ℝ) ^ 2) ≤ (k : ℝ) ^ 2 := by
    calc ((k : ℝ) * (8 * ((j * t : ℕ) : ℝ)) ^ 2) ^ (ν / 2) *
          (8 * Real.exp 1 * (t : ℝ) ^ 2)
        ≤ (h : ℝ) ^ (5 / (h : ℝ)) * (8 * Real.exp 1 * (t : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hbase_le (by positivity)
      _ ≤ (153 / 100) * (8 * Real.exp 1 * (t : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hpowh (by positivity)
      _ ≤ (153 / 100) * ((136 / 225) * (k : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hC (by norm_num)
      _ ≤ (k : ℝ) ^ 2 := by
            have hk2 : 0 ≤ (k : ℝ) ^ 2 := sq_nonneg _
            have hcoef : (153 / 100 : ℝ) * (136 / 225) ≤ 1 := by norm_num
            nlinarith [mul_le_mul_of_nonneg_right hcoef hk2]
  have hpow := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤
      ((k : ℝ) * (8 * ((j * t : ℕ) : ℝ)) ^ 2) ^ (ν / 2) *
        (8 * Real.exp 1 * (t : ℝ) ^ 2)) hfinal
      (by positivity : (0 : ℝ) ≤ 2 / ν)
  have hL : (((k : ℝ) * (8 * ((j * t : ℕ) : ℝ)) ^ 2) ^ (ν / 2) *
      (8 * Real.exp 1 * (t : ℝ) ^ 2)) ^ (2 / ν)
      = (k : ℝ) * (8 * ((j * t : ℕ) : ℝ)) ^ 2 *
        (8 * Real.exp 1 * (t : ℝ) ^ 2) ^ (2 / ν) := by
    rw [Real.mul_rpow (by positivity) (by positivity)]
    rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤
      (k : ℝ) * (8 * ((j * t : ℕ) : ℝ)) ^ 2)]
    have hcancel : ν / 2 * (2 / ν) = 1 := by field_simp
    rw [hcancel, Real.rpow_one]
  have hR : ((k : ℝ) ^ 2) ^ (2 / ν) = (k : ℝ) ^ (4 / ν) := by
    rw [← Real.rpow_natCast (k : ℝ) 2, ← Real.rpow_mul hkpos.le]
    congr 1
    field_simp
    ring
  rw [← hL, ← hR]
  exact hpow

/-- Abstract arithmetic step: if `A0 ≥ (η/t) log 4 + 2η log k`, `B0 ≥ 2 log k / h`,
`A0 ≤ δ0 (ℓ0 - B0)`, `B0 ≤ ℓ0 + δ0` and `ℓ0 ≤ log (5 δ0)`, then
`(η/t) log 4 + (2δ/h + 2η) log k ≤ δ log (5δ)` for `δ0 ≤ δ ≤ 1`. -/
private lemma keyB_arith
    (h k t : ℕ) (η δ δ0 ℓ0 A0 B0 : ℝ)
    (ht1 : 1 ≤ t) (hh1 : 1 ≤ h) (hk1 : 1 ≤ k)
    (hδ0pos : 0 < δ0) (hδ0δ : δ0 ≤ δ) (hδ1 : δ ≤ 1)
    (hlog5δ0 : ℓ0 ≤ Real.log (5 * δ0))
    (hA : (η / (t : ℝ)) * Real.log 4 + 2 * η * Real.log (k : ℝ) ≤ A0)
    (hB : 2 * Real.log (k : ℝ) / (h : ℝ) ≤ B0)
    (hAB : A0 ≤ δ0 * (ℓ0 - B0))
    (hBℓ : B0 ≤ ℓ0 + δ0) :
    (η / (t : ℝ)) * Real.log 4 + (2 * δ / (h : ℝ) + 2 * η) * Real.log (k : ℝ)
      ≤ δ * Real.log (5 * δ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh1
  have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
  have hδpos : 0 < δ := lt_of_lt_of_le hδ0pos hδ0δ
  have hδ0ne : δ0 ≠ 0 := hδ0pos.ne'
  have hδne : δ ≠ 0 := hδpos.ne'
  have hBle : 2 * Real.log (k : ℝ) / (h : ℝ) ≤ Real.log (5 * δ0) + δ0 :=
    le_trans hB (le_trans hBℓ (by linarith [hlog5δ0]))
  have hlogratio : (δ - δ0) / δ ≤ Real.log (δ / δ0) := by
    have hpos1 : 0 < δ0 / δ := by positivity
    have h := Real.log_le_sub_one_of_pos hpos1
    have hinv : Real.log (δ0 / δ) = - Real.log (δ / δ0) := by
      rw [← Real.log_inv]
      congr 1
      field_simp
    have h' : δ0 / δ - 1 = -((δ - δ0) / δ) := by field_simp; try ring
    linarith [hinv, h, h']
  have hlogδ_ge : Real.log (5 * δ0) ≤ Real.log (5 * δ) := by
    apply Real.log_le_log (by positivity)
    linarith
  have hlogcomb : Real.log (δ / δ0) = Real.log (5 * δ) - Real.log (5 * δ0) := by
    have h1 : δ / δ0 = (5 * δ) / (5 * δ0) := by
      field_simp [hδ0ne]
      ring
    rw [h1, Real.log_div (by positivity) (by positivity)]
  have hstep1 : (Real.log (5 * δ0) + δ0) * (δ - δ0) ≤
      δ * Real.log (5 * δ) - δ0 * Real.log (5 * δ0) := by
    have hsplit : δ * Real.log (5 * δ) - δ0 * Real.log (5 * δ0) =
        (δ - δ0) * Real.log (5 * δ) + δ0 * (Real.log (5 * δ) - Real.log (5 * δ0)) := by ring
    rw [hsplit]
    have h2 : (δ - δ0) * Real.log (5 * δ0) ≤ (δ - δ0) * Real.log (5 * δ) :=
      mul_le_mul_of_nonneg_left hlogδ_ge (by linarith)
    have h3 : δ0 * ((δ - δ0) / δ) ≤ δ0 * Real.log (δ / δ0) :=
      mul_le_mul_of_nonneg_left hlogratio hδ0pos.le
    have h4 : δ0 * (δ - δ0) ≤ δ0 * ((δ - δ0) / δ) := by
      apply mul_le_mul_of_nonneg_left _ hδ0pos.le
      rw [le_div_iff₀ hδpos]
      nlinarith [hδ1, hδ0δ]
    have h5 : δ0 * (Real.log (5 * δ) - Real.log (5 * δ0)) =
        δ0 * Real.log (δ / δ0) := by rw [hlogcomb]
    nlinarith [h2, h3, h4, h5]
  have hBdiff : (2 * Real.log (k : ℝ) / (h : ℝ)) * (δ - δ0) ≤
      δ * Real.log (5 * δ) - δ0 * Real.log (5 * δ0) :=
    le_trans (mul_le_mul_of_nonneg_right hBle (by linarith)) hstep1
  have hδ0part : A0 ≤ δ0 * Real.log (5 * δ0) -
      (2 * Real.log (k : ℝ) / (h : ℝ)) * δ0 := by
    have h1 : δ0 * ℓ0 ≤ δ0 * Real.log (5 * δ0) :=
      mul_le_mul_of_nonneg_left hlog5δ0 hδ0pos.le
    have h2 : (2 * Real.log (k : ℝ) / (h : ℝ)) * δ0 ≤ B0 * δ0 :=
      mul_le_mul_of_nonneg_right hB hδ0pos.le
    nlinarith [hAB, h1, h2]
  have hfinal : (η / (t : ℝ)) * Real.log 4 + 2 * η * Real.log (k : ℝ) +
      (2 * Real.log (k : ℝ) / (h : ℝ)) * δ ≤ δ * Real.log (5 * δ) := by
    nlinarith [hA, hδ0part, hBdiff]
  have hrewrite : (η / (t : ℝ)) * Real.log 4 + (2 * δ / (h : ℝ) + 2 * η) * Real.log (k : ℝ)
      = (η / (t : ℝ)) * Real.log 4 + 2 * η * Real.log (k : ℝ) +
        (2 * Real.log (k : ℝ) / (h : ℝ)) * δ := by ring
  rw [hrewrite]
  exact hfinal

private lemma log_le_52_750_mul {k : ℕ} (hk : 60 ≤ k) :
    Real.log (k : ℝ) ≤ (52 / 750 : ℝ) * (k : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by
    have : 0 < k := by omega
    exact_mod_cast this
  have hk60R : (60 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hdivpos : 0 < (k : ℝ) / 60 := by positivity
  have hmul : Real.log (k : ℝ) = Real.log 60 + Real.log ((k : ℝ) / 60) := by
    rw [← Real.log_mul (by norm_num : (60 : ℝ) ≠ 0) (by positivity)]
    congr 1
    field_simp
  have hlog60 : Real.log (60 : ℝ) ≤ 6 * Real.log 2 := by
    have h1 : Real.log (60 : ℝ) ≤ Real.log (64 : ℝ) :=
      Real.log_le_log (by norm_num) (by norm_num)
    have h64 : Real.log (64 : ℝ) = 6 * Real.log 2 := by
      have : (64 : ℝ) = 2 ^ 6 := by norm_num
      rw [this, Real.log_pow]
      norm_num
    linarith
  have hlogdiv : Real.log ((k : ℝ) / 60) ≤ (k : ℝ) / 60 - 1 := by
    have := Real.log_le_sub_one_of_pos hdivpos
    linarith
  have hlog2 : Real.log 2 ≤ 6932 / 10000 := by linarith [Real.log_two_lt_d9]
  -- `linarith` closes the linear combination
  have hcoef : (31592 / 10000 : ℝ) ≤ (52 / 750 - 1 / 60) * (k : ℝ) := by
    have hc : (52 / 750 - 1 / 60 : ℝ) = 79 / 1500 := by norm_num
    rw [hc]
    have hkm : (60 : ℝ) * (79 / 1500) ≤ (k : ℝ) * (79 / 1500) :=
      mul_le_mul_of_nonneg_right hk60R (by norm_num)
    linarith
  linarith [hmul, hlog60, hlogdiv, hlog2, hcoef]

private lemma hk_le_of (h k t : ℕ) (htk : t + h = k + 1) (h6t : 6 * t ≤ k) :
    (k : ℝ) ≤ 6 * ((h : ℝ) - 1) / 5 := by
  have hnat : 5 * k ≤ 6 * (h - 1) := by omega
  have hR : ((5 * k : ℕ) : ℝ) ≤ ((6 * (h - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
  have hh1 : ((h - 1 : ℕ) : ℝ) = (h : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ h)]; norm_num
  push_cast at hR
  rw [hh1] at hR
  linarith

set_option maxHeartbeats 2000000 in
private lemma keyB_general (k h t : ℕ) (η ν η1 : ℝ)
    (hk : 60 ≤ k) (hhk : h ≤ k) (htk : t + h = k + 1) (h6t : 6 * t ≤ k)
    (hη0 : 0 < η) (hη : η ≤ 2 / (3 * (h : ℝ)))
    (ht1 : 1 ≤ t) (h51 : 51 ≤ h)
    (hν0 : 0 < ν) (hνη : η ≤ ν) (hνη1 : ν ≤ η1)
    (hη1pos : 0 < η1) (hδ1 : η / η1 ≤ 1)
    (hcase : (h ≤ 100 ∧ (26 / 75 : ℝ) ≤ η / η1) ∨
             (100 ≤ h ∧ (343 / 1000 : ℝ) ≤ η / η1)) :
    4 * (k : ℝ) ^ (2 * (t : ℝ) * (1 / ((h : ℝ) * ν) + 1)) * (2 * ν) ^ ((t : ℝ) / ν)
      ≤ (10 * η) ^ ((t : ℝ) / η1) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by
    have : 0 < k := by omega
    exact_mod_cast this
  have hhpos : (0 : ℝ) < (h : ℝ) := by
    have : 0 < h := by omega
    exact_mod_cast this
  have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
  have hνpos : (0 : ℝ) < ν := hν0
  have hη1pos' : (0 : ℝ) < η1 := hη1pos
  have hδpos : 0 < η / η1 := div_pos hη0 hη1pos
  have h10η_pos : 0 < 10 * η := by linarith
  have h10η_lt : 10 * η < 1 := by
    have hh51R : (51 : ℝ) ≤ (h : ℝ) := by exact_mod_cast h51
    have hle : η ≤ 2 / (3 * 51 : ℝ) := by
      have : 3 * (h : ℝ) ≥ 3 * 51 := by linarith
      calc η ≤ 2 / (3 * (h : ℝ)) := hη
        _ ≤ 2 / (3 * 51 : ℝ) := by
            apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) this
    nlinarith
  have hlog4_nonneg : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hlogk_nonneg : 0 ≤ Real.log (k : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))
  have hlog10η_nonpos : Real.log (10 * η) ≤ 0 := by
    apply Real.log_nonpos (le_of_lt h10η_pos) (le_of_lt h10η_lt)
  have htwoν_pos : 0 < 2 * ν := by linarith
  have hLpos : 0 < 4 * (k : ℝ) ^ (2 * (t : ℝ) * (1 / ((h : ℝ) * ν) + 1)) *
      (2 * ν) ^ ((t : ℝ) / ν) := by positivity
  have hRpos : 0 < (10 * η) ^ ((t : ℝ) / η1) := by positivity
  -- rewrite logs
  have hlogL : Real.log (4 * (k : ℝ) ^ (2 * (t : ℝ) * (1 / ((h : ℝ) * ν) + 1)) *
      (2 * ν) ^ ((t : ℝ) / ν))
      = Real.log 4 + 2 * (t : ℝ) * (1 / ((h : ℝ) * ν) + 1) * Real.log (k : ℝ) +
        ((t : ℝ) / ν) * Real.log (2 * ν) := by
    have h1 : (4 : ℝ) ≠ 0 := by norm_num
    have h2 : (k : ℝ) ^ (2 * (t : ℝ) * (1 / ((h : ℝ) * ν) + 1)) ≠ 0 :=
      (Real.rpow_pos_of_pos hkpos _).ne'
    have h3 : (2 * ν) ^ ((t : ℝ) / ν) ≠ 0 := (Real.rpow_pos_of_pos htwoν_pos _).ne'
    rw [Real.log_mul (mul_ne_zero h1 h2) h3, Real.log_mul h1 h2]
    rw [Real.log_rpow hkpos, Real.log_rpow htwoν_pos]
  have hlogR : Real.log ((10 * η) ^ ((t : ℝ) / η1))
      = ((t : ℝ) / η1) * Real.log (10 * η) := by
    rw [Real.log_rpow h10η_pos]
  -- define G and show it is increasing on the relevant range
  set G : ℝ → ℝ := fun x =>
      (x / (t : ℝ)) * Real.log 4 + (2 / (h : ℝ) + 2 * x) * Real.log (k : ℝ) +
        Real.log (2 * x) - (x / η1) * Real.log (10 * η) with hG_def
  have hG_mono : G ν ≤ G η1 := by
    have h1 : (ν / (t : ℝ)) * Real.log 4 ≤ (η1 / (t : ℝ)) * Real.log 4 := by
      apply mul_le_mul_of_nonneg_right _ hlog4_nonneg
      exact div_le_div_of_nonneg_right hνη1 htpos.le
    have h2 : (2 / (h : ℝ) + 2 * ν) * Real.log (k : ℝ) ≤
        (2 / (h : ℝ) + 2 * η1) * Real.log (k : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ hlogk_nonneg
      nlinarith [hνη1]
    have h3 : Real.log (2 * ν) ≤ Real.log (2 * η1) := by
      apply Real.log_le_log (by linarith) (by linarith)
    have h4 : (ν / η1) * (-Real.log (10 * η)) ≤ (η1 / η1) * (-Real.log (10 * η)) := by
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      exact div_le_div_of_nonneg_right hνη1 hη1pos.le
    simp only [hG_def]
    nlinarith [h1, h2, h3, h4]
  -- the key inequality at η1 via keyB_arith
  have hGη1 : G η1 ≤ 0 := by
    -- express G η1 with δ = η / η1
    have hδeq : η1 = η / (η / η1) := by
      field_simp [hη1pos.ne']
    have hlogterm : Real.log (2 * η1) - (η1 / η1) * Real.log (10 * η)
        = - Real.log (5 * (η / η1)) := by
      have h1 : (η1 / η1) = 1 := div_self hη1pos.ne'
      have h2 : 2 * η1 = (1 / (5 * (η / η1))) * (10 * η) := by
        field_simp [hη1pos.ne', hη0.ne']
        ring
      have hpos1 : 0 < 5 * (η / η1) := by positivity
      have hpos2 : 0 < 2 * η1 := by linarith
      have hpos3 : 0 < 10 * η := by linarith
      rw [h1, h2, Real.log_mul (by positivity : (1 / (5 * (η / η1))) ≠ 0) h10η_pos.ne']
      rw [Real.log_div one_ne_zero (by positivity : (5 * (η / η1)) ≠ 0)]
      simp
    -- multiply the goal by δ > 0
    suffices hmain : (η / (t : ℝ)) * Real.log 4 +
        (2 * (η / η1) / (h : ℝ) + 2 * η) * Real.log (k : ℝ)
        ≤ (η / η1) * Real.log (5 * (η / η1)) by
      have hδpos' := hδpos
      have : (η / η1) * G η1 ≤ 0 := by
        have hGexp : (η / η1) * G η1 =
            (η / (t : ℝ)) * Real.log 4 +
              (2 * (η / η1) / (h : ℝ) + 2 * η) * Real.log (k : ℝ) -
              (η / η1) * Real.log (5 * (η / η1)) := by
          have hsplit : (η / η1) * G η1 =
              (η / η1) * ((η1 / (t : ℝ)) * Real.log 4 +
                  (2 / (h : ℝ) + 2 * η1) * Real.log (k : ℝ)) +
                (η / η1) * (Real.log (2 * η1) - (η1 / η1) * Real.log (10 * η)) := by
            simp only [hG_def]
            ring
          rw [hsplit, hlogterm]
          have hδeq' : η1 = η / (η / η1) := hδeq
          rw [hδeq']
          field_simp [hδpos.ne', hη1pos.ne']
          ring
        rw [hGexp]
        linarith
      by_contra hnot
      have : 0 < G η1 := lt_of_not_ge hnot
      have := mul_pos hδpos this
      linarith
    -- prove the scaled inequality from keyB_arith in the two cases
    rcases hcase with ⟨hle100, hδge⟩ | ⟨hge100, hδge⟩
    · -- small case
      set δ0 : ℝ := 173 / 500
      set ℓ0 : ℝ := 547 / 1000
      set B0 : ℝ := 2 * (52 / 750) * (6 / 5 - 6 / 500)
      set A0 : ℝ := (2 / 153) * (13863 / 10000) + (4 / 3) * (52 / 750) * (6 / 5 - 6 / 500)
      have hδ0le : δ0 ≤ η / η1 := by
        have h26 : (26 / 75 : ℝ) ≤ η / η1 := hδge
        have hnum : (173 / 500 : ℝ) ≤ 26 / 75 := by norm_num
        have hδ0val : δ0 = 173 / 500 := rfl
        rw [hδ0val]
        linarith
      have hδ0pos : 0 < δ0 := by positivity
      have hδle1 : η / η1 ≤ 1 := hδ1
      have hlog5δ0 : ℓ0 ≤ Real.log (5 * δ0) := by
        have hpos : 0 < 5 * δ0 := by positivity
        have h5 : 5 * δ0 = 173 / 100 := by norm_num [δ0]
        rw [h5]
        have := (Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 173 / 100)).mpr exp_547_le
        linarith
      have hlogk_le := log_le_52_750_mul hk
      have hkdivh : (k : ℝ) / (h : ℝ) ≤ 6 / 5 - 6 / 500 := by
        have hk_le := hk_le_of h k t htk h6t
        have hhle : (h : ℝ) ≤ 100 := by exact_mod_cast hle100
        rw [div_le_iff₀ hhpos]
        nlinarith [hk_le, hhpos, hhle, show (0:ℝ) ≤ h by linarith]
      have hlogk_divh : Real.log (k : ℝ) / (h : ℝ) ≤
          (52 / 750) * (6 / 5 - 6 / 500) := by
        calc Real.log (k : ℝ) / (h : ℝ)
            ≤ ((52 / 750) * (k : ℝ)) / (h : ℝ) :=
                div_le_div_of_nonneg_right hlogk_le hhpos.le
          _ = (52 / 750) * ((k : ℝ) / (h : ℝ)) := by ring
          _ ≤ (52 / 750) * (6 / 5 - 6 / 500) :=
                mul_le_mul_of_nonneg_left hkdivh (by norm_num)
      have hB : 2 * Real.log (k : ℝ) / (h : ℝ) ≤ B0 := by
        have : 2 * Real.log (k : ℝ) / (h : ℝ) = 2 * (Real.log (k : ℝ) / (h : ℝ)) := by ring
        rw [this]
        have hB0val : B0 = 2 * ((52 / 750) * (6 / 5 - 6 / 500)) := by
          simp only [B0]; ring
        rw [hB0val]
        exact mul_le_mul_of_nonneg_left hlogk_divh (by norm_num)
      have hη_le : η ≤ 2 / 153 := by
        have hh51R : (51 : ℝ) ≤ (h : ℝ) := by exact_mod_cast h51
        have h3 : 3 * (h : ℝ) ≥ 3 * 51 := by linarith
        calc η ≤ 2 / (3 * (h : ℝ)) := hη
          _ ≤ 2 / (3 * 51 : ℝ) :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity) h3
          _ = 2 / 153 := by norm_num
      have hA : (η / (t : ℝ)) * Real.log 4 + 2 * η * Real.log (k : ℝ) ≤ A0 := by
        have hinv_t : (1 : ℝ) / (t : ℝ) ≤ 1 := by
          rw [div_le_one htpos]; exact_mod_cast ht1
        have h1 : (η / (t : ℝ)) * Real.log 4 ≤ (2 / 153) * (13863 / 10000) := by
          have hηt : η / (t : ℝ) = η * ((1 : ℝ) / (t : ℝ)) := by ring
          rw [hηt]
          calc η * ((1 : ℝ) / (t : ℝ)) * Real.log 4
              = η * ((1 : ℝ) / (t : ℝ)) * Real.log 4 := rfl
            _ ≤ η * 1 * Real.log 4 := by
                  apply mul_le_mul_of_nonneg_right _ hlog4_nonneg
                  exact mul_le_mul_of_nonneg_left hinv_t hη0.le
            _ ≤ η * (13863 / 10000) := by
                  rw [mul_one]
                  exact mul_le_mul_of_nonneg_left log_four_le hη0.le
            _ ≤ (2 / 153) * (13863 / 10000) := by
                  apply mul_le_mul_of_nonneg_right hη_le (by norm_num)
        have h2 : 2 * η * Real.log (k : ℝ) ≤
            (4 / 3) * (52 / 750) * (6 / 5 - 6 / 500) := by
          have hη2 : 2 * η ≤ 2 * (2 / (3 * (h : ℝ))) := by linarith
          have hstep : 2 * η * Real.log (k : ℝ) ≤
              (2 * (2 / (3 * (h : ℝ)))) * Real.log (k : ℝ) :=
            mul_le_mul_of_nonneg_right hη2 hlogk_nonneg
          have hrew : (2 * (2 / (3 * (h : ℝ)))) * Real.log (k : ℝ)
              = (4 / 3) * (Real.log (k : ℝ) / (h : ℝ)) := by
            rw [div_eq_mul_inv, div_eq_mul_inv]
            ring
          rw [hrew] at hstep
          calc 2 * η * Real.log (k : ℝ)
              ≤ (4 / 3) * (Real.log (k : ℝ) / (h : ℝ)) := hstep
            _ ≤ (4 / 3) * ((52 / 750) * (6 / 5 - 6 / 500)) :=
                  mul_le_mul_of_nonneg_left hlogk_divh (by norm_num)
            _ = (4 / 3) * (52 / 750) * (6 / 5 - 6 / 500) := by ring
        linarith [h1, h2]
      have hAB : A0 ≤ δ0 * (ℓ0 - B0) := by norm_num [A0, B0, δ0, ℓ0]
      have hBℓ : B0 ≤ ℓ0 + δ0 := by norm_num [B0, δ0, ℓ0]
      exact keyB_arith h k t η (η / η1) δ0 ℓ0 A0 B0 ht1 (by omega) (by omega)
        hδ0pos hδ0le hδle1 hlog5δ0 hA hB hAB hBℓ
    · -- large case
      set δ0 : ℝ := 343 / 1000
      set ℓ0 : ℝ := 538 / 1000
      set B0 : ℝ := 2 * (52 / 750) * (6 / 5)
      set A0 : ℝ := (2 / (3 * 100 : ℝ)) * (13863 / 10000) +
        (4 / 3) * (52 / 750) * (6 / 5)
      have hδ0le : δ0 ≤ η / η1 := hδge
      have hδ0pos : 0 < δ0 := by positivity
      have hδle1 : η / η1 ≤ 1 := hδ1
      have hlog5δ0 : ℓ0 ≤ Real.log (5 * δ0) := by
        have h5 : 5 * δ0 = 343 / 200 := by norm_num [δ0]
        rw [h5]
        have hpos : (0 : ℝ) < 343 / 200 := by norm_num
        exact (Real.le_log_iff_exp_le hpos).mpr (by linarith [exp_538_le])
      have hlogk_le := log_le_52_750_mul hk
      have hkdivh : (k : ℝ) / (h : ℝ) ≤ 6 / 5 := by
        have hk_le := hk_le_of h k t htk h6t
        rw [div_le_iff₀ hhpos]
        nlinarith [hk_le, hhpos, show (0:ℝ) < h by linarith]
      have hlogk_divh : Real.log (k : ℝ) / (h : ℝ) ≤ (52 / 750) * (6 / 5) := by
        calc Real.log (k : ℝ) / (h : ℝ)
            ≤ ((52 / 750) * (k : ℝ)) / (h : ℝ) :=
                div_le_div_of_nonneg_right hlogk_le hhpos.le
          _ = (52 / 750) * ((k : ℝ) / (h : ℝ)) := by ring
          _ ≤ (52 / 750) * (6 / 5) :=
                mul_le_mul_of_nonneg_left hkdivh (by norm_num)
      have hB : 2 * Real.log (k : ℝ) / (h : ℝ) ≤ B0 := by
        have : 2 * Real.log (k : ℝ) / (h : ℝ) = 2 * (Real.log (k : ℝ) / (h : ℝ)) := by ring
        rw [this]
        have hB0val : B0 = 2 * ((52 / 750) * (6 / 5)) := by
          simp only [B0]; ring
        rw [hB0val]
        exact mul_le_mul_of_nonneg_left hlogk_divh (by norm_num)
      have hη_le : η ≤ 2 / (3 * 100 : ℝ) := by
        have hh100R : (100 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hge100
        have h3 : 3 * (h : ℝ) ≥ 3 * 100 := by linarith
        calc η ≤ 2 / (3 * (h : ℝ)) := hη
          _ ≤ 2 / (3 * 100 : ℝ) :=
              div_le_div_of_nonneg_left (by norm_num) (by norm_num) h3
      have hA : (η / (t : ℝ)) * Real.log 4 + 2 * η * Real.log (k : ℝ) ≤ A0 := by
        have hinv_t : (1 : ℝ) / (t : ℝ) ≤ 1 := by
          rw [div_le_one htpos]; exact_mod_cast ht1
        have h1 : (η / (t : ℝ)) * Real.log 4 ≤ (2 / (3 * 100 : ℝ)) * (13863 / 10000) := by
          have hηt : η / (t : ℝ) = η * ((1 : ℝ) / (t : ℝ)) := by ring
          rw [hηt]
          calc η * ((1 : ℝ) / (t : ℝ)) * Real.log 4
              ≤ η * 1 * Real.log 4 := by
                  apply mul_le_mul_of_nonneg_right _ hlog4_nonneg
                  exact mul_le_mul_of_nonneg_left hinv_t hη0.le
            _ ≤ η * (13863 / 10000) := by
                  rw [mul_one]
                  exact mul_le_mul_of_nonneg_left log_four_le hη0.le
            _ ≤ (2 / (3 * 100 : ℝ)) * (13863 / 10000) := by
                  apply mul_le_mul_of_nonneg_right hη_le (by norm_num)
        have h2 : 2 * η * Real.log (k : ℝ) ≤ (4 / 3) * (52 / 750) * (6 / 5) := by
          have hη2 : 2 * η ≤ 2 * (2 / (3 * (h : ℝ))) := by linarith
          have hstep : 2 * η * Real.log (k : ℝ) ≤
              (2 * (2 / (3 * (h : ℝ)))) * Real.log (k : ℝ) :=
            mul_le_mul_of_nonneg_right hη2 hlogk_nonneg
          have hrew : (2 * (2 / (3 * (h : ℝ)))) * Real.log (k : ℝ)
              = (4 / 3) * (Real.log (k : ℝ) / (h : ℝ)) := by
            rw [div_eq_mul_inv, div_eq_mul_inv]
            ring
          rw [hrew] at hstep
          calc 2 * η * Real.log (k : ℝ)
              ≤ (4 / 3) * (Real.log (k : ℝ) / (h : ℝ)) := hstep
            _ ≤ (4 / 3) * ((52 / 750) * (6 / 5)) :=
                  mul_le_mul_of_nonneg_left hlogk_divh (by norm_num)
            _ = (4 / 3) * (52 / 750) * (6 / 5) := by ring
        linarith [h1, h2]
      have hAB : A0 ≤ δ0 * (ℓ0 - B0) := by norm_num [A0, B0, δ0, ℓ0]
      have hBℓ : B0 ≤ ℓ0 + δ0 := by norm_num [B0, δ0, ℓ0]
      exact keyB_arith h k t η (η / η1) δ0 ℓ0 A0 B0 ht1 (by omega) (by omega)
        hδ0pos hδ0le hδle1 hlog5δ0 hA hB hAB hBℓ
  -- conclude the logarithmic inequality
  have hlog_le : Real.log (4 * (k : ℝ) ^ (2 * (t : ℝ) * (1 / ((h : ℝ) * ν) + 1)) *
      (2 * ν) ^ ((t : ℝ) / ν)) ≤ Real.log ((10 * η) ^ ((t : ℝ) / η1)) := by
    rw [hlogL, hlogR]
    have hνt : 0 < ν / (t : ℝ) := by positivity
    have hdiff : (Real.log 4 + 2 * (t : ℝ) * (1 / ((h : ℝ) * ν) + 1) * Real.log (k : ℝ) +
        ((t : ℝ) / ν) * Real.log (2 * ν) - ((t : ℝ) / η1) * Real.log (10 * η))
        * (ν / (t : ℝ)) = G ν := by
      simp only [hG_def]
      field_simp [htpos.ne', hνpos.ne', hη1pos'.ne', hhpos.ne']
      ring
    have hle : (Real.log 4 + 2 * (t : ℝ) * (1 / ((h : ℝ) * ν) + 1) * Real.log (k : ℝ) +
        ((t : ℝ) / ν) * Real.log (2 * ν) - ((t : ℝ) / η1) * Real.log (10 * η)) * (ν / (t : ℝ)) ≤ 0 := by
      rw [hdiff]
      exact le_trans hG_mono hGη1
    by_contra hgt
    push_neg at hgt
    have : 0 < (Real.log 4 + 2 * (t : ℝ) * (1 / ((h : ℝ) * ν) + 1) * Real.log (k : ℝ) +
        ((t : ℝ) / ν) * Real.log (2 * ν) - ((t : ℝ) / η1) * Real.log (10 * η)) * (ν / (t : ℝ)) :=
      mul_pos (sub_pos.mpr hgt) hνt
    linarith
  exact (Real.log_le_log_iff hLpos hRpos).mp hlog_le

/-! ## The bundled numerical core -/

/-- Numerical core of Ford Lemma 4.2 (pp. 36–38): the two key inequalities used in
the induction step together with the elementary exponential, logarithm and power
estimates used in Setup/Base/Step. -/
theorem vk42_numerics :
    ((∀ (k h t j : ℕ) (ν : ℝ),
          60 ≤ k → h ≤ k → t + h = k + 1 → 6 * t ≤ k → 2 ≤ j → j ≤ h / 2 →
          0 < ν → ν ≤ 2 / (h : ℝ) →
          (k : ℝ) * (8 * ((j * t : ℕ) : ℝ)) ^ 2 * (8 * Real.exp 1 * (t : ℝ) ^ 2) ^ (2 / ν)
            ≤ (k : ℝ) ^ (4 / ν)) ∧
      (∀ (k h t : ℕ) (η ν η1 : ℝ),
          60 ≤ k → h ≤ k → t + h = k + 1 → 6 * t ≤ k →
          0 < η → η ≤ 2 / (3 * (h : ℝ)) → 1 ≤ t → 51 ≤ h →
          0 < ν → η ≤ ν → ν ≤ η1 → 0 < η1 → η / η1 ≤ 1 →
          ((h ≤ 100 ∧ (26 / 75 : ℝ) ≤ η / η1) ∨ (100 ≤ h ∧ (343 / 1000 : ℝ) ≤ η / η1)) →
          4 * (k : ℝ) ^ (2 * (t : ℝ) * (1 / ((h : ℝ) * ν) + 1)) * (2 * ν) ^ ((t : ℝ) / ν)
            ≤ (10 * η) ^ ((t : ℝ) / η1)) ∧
      ((608 / 1000 : ℝ) ≤ Real.exp (-(99 / 200 : ℝ))) ∧
      ((20 / 33 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ))) ∧
      (Real.exp (51 / 100 : ℝ) ≤ 5 / 3) ∧
      (∀ k : ℕ, 60 ≤ k → Real.log (k : ℝ) ≤ (52 / 750 : ℝ) * (k : ℝ)) ∧
      (∀ (h k t : ℕ), t + h = k + 1 → 6 * t ≤ k → (k : ℝ) ≤ 6 * ((h : ℝ) - 1) / 5) ∧
      (∀ (h : ℕ), 2 ≤ h → ∀ m : ℕ,
          (1 - 1 / (h : ℝ)) ^ m ≤ 1 - (m : ℝ) / (h : ℝ) + (m : ℝ) ^ 2 / (2 * (h : ℝ) ^ 2)) ∧
      (∀ (h : ℕ), 2 ≤ h → ∀ m : ℕ,
          1 - (m : ℝ) / (h : ℝ) ≤ (1 - 1 / (h : ℝ)) ^ m) ∧
      (∀ (h : ℕ), 2 ≤ h → ∀ m : ℕ,
          Real.exp (-(m : ℝ) / ((h : ℝ) - 1)) ≤ (1 - 1 / (h : ℝ)) ^ m) ∧
      (∀ (h : ℕ), 2 ≤ h → ∀ m : ℕ,
          (1 - 1 / (h : ℝ)) ^ m ≤ Real.exp (-(m : ℝ) / (h : ℝ)))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact keyA_const
  · exact keyB_general
  · exact exp_neg_99_200_ge
  · exact exp_neg_half_ge_165
  · exact exp_51_100_le
  · exact fun k hk => log_le_52_750_mul hk
  · exact fun h k t htk h6t => hk_le_of h k t htk h6t
  · exact fun h hh m => pow_le_one_sub_add_sq h hh m
  · exact fun h hh m => one_sub_inv_le_pow h hh m
  · exact fun h hh m => exp_neg_div_le_pow h hh m
  · exact fun h hh m => pow_le_exp_neg_div h hh m

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
