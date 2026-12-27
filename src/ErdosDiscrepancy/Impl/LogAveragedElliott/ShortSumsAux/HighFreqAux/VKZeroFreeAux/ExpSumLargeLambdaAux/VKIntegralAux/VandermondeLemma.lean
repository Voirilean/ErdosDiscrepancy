import Mathlib
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.VKIntegralAux.Section3Defs

set_option maxHeartbeats 1600000

noncomputable section

open scoped BigOperators
open Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-!
# Ford Lemma 3.1: Vandermonde determinant formula for type `(d, T)` systems

This module implements card `M02D6C2A1CAC` of the `M02D6C2A1CA` split,
formalizing Lemma 3.1 of Ford, *Vinogradov's integral and bounds for the
Riemann zeta function* (Proc. LMS 85 (2002), arXiv:1910.08209, §3, p. 13).

## Main results

* `vk_jacDet_formula` — exact determinant formula for `VKJacDet k d Ψ z`
  in terms of `(2^m T)^{k-d}`, the factorial ratios `(j+d+1)!/j!`, and the
  Vandermonde product `∏_{i < i'} (z i' - z i)`.
* `vk_jacDet_ne_zero_iff` — non-vanishing criterion: for `T ≥ 1` and `Ψ` of
  type `(d, T)`, `VKJacDet k d Ψ z ≠ 0 ↔ Function.Injective z`.
* `vk_jacDet_abs_le` — absolute value upper bound when `|z i| ≤ P`.
* `VKVandermondeStatement` / `vk_vandermonde` — bundled statement verified by
  `src/Targets/M02D6C2A1CAC.lean`.
-/

/-- Helper arithmetic identity: `(l + 1) * ((d + l + 1)! / (l + 1)!) = (l + d + 1)! / l!`. -/
private lemma mul_factorial_div_succ (d l : ℕ) :
    (l + 1) * (Nat.factorial (d + l + 1) / Nat.factorial (l + 1)) =
      Nat.factorial (l + d + 1) / Nat.factorial l := by
  have hdvd1 : Nat.factorial (l + 1) ∣ Nat.factorial (d + l + 1) :=
    Nat.factorial_dvd_factorial (by omega)
  have hdvd2 : Nat.factorial l ∣ Nat.factorial (l + d + 1) :=
    Nat.factorial_dvd_factorial (by omega)
  have hpos : 0 < Nat.factorial l := Nat.factorial_pos l
  have hfac_l : (l + 1) * Nat.factorial l = Nat.factorial (l + 1) :=
    (Nat.factorial_succ l).symm
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc
    (l + 1) * (Nat.factorial (d + l + 1) / Nat.factorial (l + 1)) * Nat.factorial l
        = (Nat.factorial (d + l + 1) / Nat.factorial (l + 1)) * ((l + 1) * Nat.factorial l) := by
          ring
    _ = (Nat.factorial (d + l + 1) / Nat.factorial (l + 1)) * Nat.factorial (l + 1) := by
          rw [hfac_l]
    _ = Nat.factorial (d + l + 1) := Nat.div_mul_cancel hdvd1
    _ = Nat.factorial (l + d + 1) := by congr 1; omega
    _ = (Nat.factorial (l + d + 1) / Nat.factorial l) * Nat.factorial l :=
          (Nat.div_mul_cancel hdvd2).symm

/-- The number of strictly ordered pairs `i < i'` in `Fin n` is `n * (n - 1) / 2`. -/
private lemma sum_card_Ioi_fin (n : ℕ) :
    ∑ i : Fin n, (Finset.Ioi i).card = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have h0 : (Finset.Ioi (0 : Fin (n + 1))).card = n := by
      have hset : Finset.Ioi (0 : Fin (n + 1)) =
          Finset.univ.map ⟨Fin.succ, Fin.succ_injective n⟩ := by
        ext x
        simp only [Finset.mem_Ioi, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
          true_and]
        constructor
        · intro hx
          have hpos : 0 < x.val := hx
          refine ⟨⟨x.val - 1, by omega⟩, ?_⟩
          ext
          simp only [Fin.val_succ]
          omega
        · rintro ⟨y, rfl⟩
          exact Fin.succ_pos y
      rw [hset, Finset.card_map, Finset.card_fin]
    have hsucc : ∀ j : Fin n, (Finset.Ioi j.succ).card = (Finset.Ioi j).card := by
      intro j
      have hset : Finset.Ioi j.succ =
          (Finset.Ioi j).map ⟨Fin.succ, Fin.succ_injective n⟩ := by
        ext x
        simp only [Finset.mem_Ioi, Finset.mem_map, Function.Embedding.coeFn_mk]
        constructor
        · intro hx
          have hpos : j.val + 1 < x.val := hx
          refine ⟨⟨x.val - 1, by omega⟩, ?_, ?_⟩
          · show j.val < x.val - 1
            omega
          · ext
            simp only [Fin.val_succ]
            omega
        · rintro ⟨y, hy, rfl⟩
          exact Fin.succ_lt_succ_iff.mpr hy
      rw [hset, Finset.card_map]
    simp_rw [hsucc]
    rw [h0, ih]
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have h1 : (k + k) * (k + k - 1) = 2 * (k * (k + k - 1)) := by ring
      have h2 : (k + k + 1) * (k + k + 1 - 1) = 2 * ((k + k + 1) * k) := by
        have hsub : k + k + 1 - 1 = k + k := by omega
        rw [hsub]
        ring
      rw [h1, h2, Nat.mul_div_cancel_left _ (by norm_num),
        Nat.mul_div_cancel_left _ (by norm_num)]
      cases k with
      | zero => simp
      | succ k' =>
        have hsub : k' + 1 + (k' + 1) - 1 = 2 * k' + 1 := by omega
        rw [hsub]
        ring
    · have h1 : (2 * k + 1) * (2 * k + 1 - 1) = 2 * ((2 * k + 1) * k) := by
        have hsub : 2 * k + 1 - 1 = 2 * k := by omega
        rw [hsub]
        ring
      have h2 : (2 * k + 1 + 1) * (2 * k + 1 + 1 - 1) = 2 * ((k + 1) * (2 * k + 1)) := by
        have hsub : 2 * k + 1 + 1 - 1 = 2 * k + 1 := by omega
        rw [hsub]
        ring
      rw [h1, h2, Nat.mul_div_cancel_left _ (by norm_num),
        Nat.mul_div_cancel_left _ (by norm_num)]
      ring

/-- Ford Lemma 3.1: exact Vandermonde determinant formula for the Jacobian
`VKJacDet k d Ψ z` of a polynomial system `Ψ` of type `(d, T)` with exponent `m`. -/
theorem vk_jacDet_formula (k d m : ℕ) (T : ℤ) (Ψ : Fin k → Polynomial ℤ)
    (hΨ : ∀ j : Fin k,
      (j.val + 1 ≤ d → Ψ j = 0) ∧
        (d < j.val + 1 → (Ψ j).natDegree = j.val + 1 - d ∧
          (Ψ j).leadingCoeff =
            ((Nat.factorial (j.val + 1) / Nat.factorial (j.val + 1 - d) : ℕ) : ℤ) *
              2 ^ m * T))
    (z : Fin (k - d) → ℤ) :
    VKJacDet k d Ψ z =
      (2 ^ m * T) ^ (k - d) *
        (∏ j : Fin (k - d), ((Nat.factorial (j.val + d + 1) / Nat.factorial j.val : ℕ) : ℤ)) *
        (∏ i : Fin (k - d), ∏ i' ∈ Finset.Ioi i, (z i' - z i)) := by
  let n := k - d
  let Q : Fin n → Polynomial ℤ := fun l =>
    Polynomial.derivative (Ψ ⟨d + l.val, by have := l.isLt; omega⟩)
  let U : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun r l => (Q l).coeff r.val
  have hQdeg : ∀ l : Fin n, (Q l).natDegree ≤ l.val := by
    intro l
    have hj : d < (⟨d + l.val, by have := l.isLt; omega⟩ : Fin k).val + 1 := by
      simp only
      omega
    have hsub : d + l.val + 1 - d = l.val + 1 := by omega
    have hdeg : (Ψ ⟨d + l.val, by have := l.isLt; omega⟩).natDegree = l.val + 1 := by
      have h1 := ((hΨ ⟨d + l.val, by have := l.isLt; omega⟩).2 hj).1
      simpa only [hsub] using h1
    calc
      (Q l).natDegree ≤ (Ψ ⟨d + l.val, by have := l.isLt; omega⟩).natDegree - 1 :=
        Polynomial.natDegree_derivative_le _
      _ = l.val := by rw [hdeg]; omega
  have hM : (Matrix.of fun (i l : Fin n) => (Q l).eval (z i)) =
      Matrix.vandermonde z * U := by
    ext i l
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.vandermonde_apply, U]
    have hlt : (Q l).natDegree < n := lt_of_le_of_lt (hQdeg l) l.isLt
    rw [Polynomial.eval_eq_sum_range' hlt, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl ?_
    intro r _
    ring
  have hU_tri : U.BlockTriangular id := by
    intro r l hrl
    have hlt : l.val < r.val := hrl
    simp only [U, Matrix.of_apply]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hQdeg l) hlt)
  have hU_diag : ∀ l : Fin n,
      U l l = (2 ^ m * T) *
        ((Nat.factorial (l.val + d + 1) / Nat.factorial l.val : ℕ) : ℤ) := by
    intro l
    let j : Fin k := ⟨d + l.val, by have := l.isLt; omega⟩
    have hj : d < j.val + 1 := by
      show d < d + l.val + 1
      omega
    have hsub : j.val + 1 - d = l.val + 1 := by
      show d + l.val + 1 - d = l.val + 1
      omega
    have hpair := (hΨ j).2 hj
    have hdeg : (Ψ j).natDegree = l.val + 1 := by
      rw [hpair.1, hsub]
    have hlead : (Ψ j).coeff (l.val + 1) =
        ((Nat.factorial (d + l.val + 1) / Nat.factorial (l.val + 1) : ℕ) : ℤ) *
          2 ^ m * T := by
      have h1 : (Ψ j).coeff (l.val + 1) = (Ψ j).leadingCoeff := by
        rw [← hdeg, Polynomial.coeff_natDegree]
      rw [h1, hpair.2, hsub]
    have hnat : ((l.val + 1 : ℕ) : ℤ) *
        ((Nat.factorial (d + l.val + 1) / Nat.factorial (l.val + 1) : ℕ) : ℤ) =
        ((Nat.factorial (l.val + d + 1) / Nat.factorial l.val : ℕ) : ℤ) := by
      rw [← Nat.cast_mul, mul_factorial_div_succ d l.val]
    calc
      U l l = (Ψ j).coeff (l.val + 1) * ((l.val : ℤ) + 1) := by
        simp only [U, Matrix.of_apply, Q, j, Polynomial.coeff_derivative]
      _ = (((Nat.factorial (d + l.val + 1) / Nat.factorial (l.val + 1) : ℕ) : ℤ) *
            2 ^ m * T) * ((l.val + 1 : ℕ) : ℤ) := by
        rw [hlead]
        push_cast
        rfl
      _ = (2 ^ m * T) * (((l.val + 1 : ℕ) : ℤ) *
            ((Nat.factorial (d + l.val + 1) / Nat.factorial (l.val + 1) : ℕ) : ℤ)) := by
        ring
      _ = (2 ^ m * T) * ((Nat.factorial (l.val + d + 1) / Nat.factorial l.val : ℕ) : ℤ) := by
        rw [hnat]
  have hdet : VKJacDet k d Ψ z = (Matrix.vandermonde z).det * U.det := by
    change (Matrix.of fun (i l : Fin n) => (Q l).eval (z i)).det = _
    rw [hM, Matrix.det_mul]
  rw [hdet, Matrix.det_vandermonde, Matrix.det_of_upperTriangular hU_tri]
  simp_rw [hU_diag]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  ring

/-- Non-vanishing criterion (Ford Lemma 3.1): for a system `Ψ` of type `(d, T)`
with `T ≥ 1`, `VKJacDet k d Ψ z ≠ 0 ↔ Function.Injective z`. -/
theorem vk_jacDet_ne_zero_iff (k d : ℕ) (T : ℤ) (Ψ : Fin k → Polynomial ℤ)
    (hΨ : VKPolyType k d T Ψ) (hT : 1 ≤ T) (z : Fin (k - d) → ℤ) :
    VKJacDet k d Ψ z ≠ 0 ↔ Function.Injective z := by
  obtain ⟨m, hm⟩ := hΨ
  rw [vk_jacDet_formula k d m T Ψ hm z]
  have h1 : (2 ^ m * T) ^ (k - d) ≠ 0 := by
    apply pow_ne_zero
    have h2 : (0 : ℤ) < 2 ^ m := by positivity
    nlinarith
  have h2 : (∏ j : Fin (k - d),
      ((Nat.factorial (j.val + d + 1) / Nat.factorial j.val : ℕ) : ℤ)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j _
    have hge : Nat.factorial j.val ≤ Nat.factorial (j.val + d + 1) :=
      Nat.factorial_le (by omega)
    have hpos : 0 < Nat.factorial (j.val + d + 1) / Nat.factorial j.val :=
      Nat.div_pos hge (Nat.factorial_pos j.val)
    exact_mod_cast hpos.ne'
  have h12 : (2 ^ m * T) ^ (k - d) *
      (∏ j : Fin (k - d),
        ((Nat.factorial (j.val + d + 1) / Nat.factorial j.val : ℕ) : ℤ)) ≠ 0 :=
    mul_ne_zero h1 h2
  rw [mul_ne_zero_iff, and_iff_right h12, Finset.prod_ne_zero_iff]
  constructor
  · intro h a b hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmem : b ∈ Finset.Ioi a := Finset.mem_Ioi.mpr hlt
      have hne0 := (Finset.prod_ne_zero_iff.mp (h a (Finset.mem_univ a))) b hmem
      exact hne0 (sub_eq_zero.mpr hab.symm)
    · have hmem : a ∈ Finset.Ioi b := Finset.mem_Ioi.mpr hgt
      have hne0 := (Finset.prod_ne_zero_iff.mp (h b (Finset.mem_univ b))) a hmem
      exact hne0 (sub_eq_zero.mpr hab)
  · intro hinj i _
    rw [Finset.prod_ne_zero_iff]
    intro i' hi'
    have hlt : i < i' := Finset.mem_Ioi.mp hi'
    exact sub_ne_zero.mpr (fun heq => (ne_of_gt hlt) (hinj heq))

/-- Size bound for `VKJacDet k d Ψ z`: if `|z i| ≤ P` for all `i`, then
`|VKJacDet k d Ψ z| ≤ (2^m T)^{k-d} (k!)^k (2P)^{(k-d)(k-d-1)/2}`. -/
theorem vk_jacDet_abs_le (k d m : ℕ) (T P : ℤ) (Ψ : Fin k → Polynomial ℤ)
    (hΨ : ∀ j : Fin k,
      (j.val + 1 ≤ d → Ψ j = 0) ∧
        (d < j.val + 1 → (Ψ j).natDegree = j.val + 1 - d ∧
          (Ψ j).leadingCoeff =
            ((Nat.factorial (j.val + 1) / Nat.factorial (j.val + 1 - d) : ℕ) : ℤ) *
              2 ^ m * T))
    (hT : 0 ≤ T) (z : Fin (k - d) → ℤ) (hz : ∀ i : Fin (k - d), |z i| ≤ P) :
    |VKJacDet k d Ψ z| ≤
      (2 ^ m * T) ^ (k - d) * (Nat.factorial k : ℤ) ^ k *
        (2 * P) ^ ((k - d) * (k - d - 1) / 2) := by
  rw [vk_jacDet_formula k d m T Ψ hΨ z, abs_mul, abs_mul]
  have h1nonneg : 0 ≤ (2 ^ m * T) ^ (k - d) := by
    apply pow_nonneg
    have h2 : (0 : ℤ) ≤ 2 ^ m := by positivity
    exact mul_nonneg h2 hT
  rw [abs_of_nonneg h1nonneg]
  have hfac_nonneg : 0 ≤ ∏ j : Fin (k - d),
      ((Nat.factorial (j.val + d + 1) / Nat.factorial j.val : ℕ) : ℤ) := by
    apply Finset.prod_nonneg
    intro j _
    exact Nat.cast_nonneg _
  rw [abs_of_nonneg hfac_nonneg]
  have hfac_le : (∏ j : Fin (k - d),
      ((Nat.factorial (j.val + d + 1) / Nat.factorial j.val : ℕ) : ℤ)) ≤
      (Nat.factorial k : ℤ) ^ k := by
    have hstep1 : (∏ j : Fin (k - d),
        ((Nat.factorial (j.val + d + 1) / Nat.factorial j.val : ℕ) : ℤ)) ≤
        ∏ _j : Fin (k - d), (Nat.factorial k : ℤ) := by
      apply Finset.prod_le_prod
      · intro j _; exact Nat.cast_nonneg _
      · intro j _
        have h1 : Nat.factorial (j.val + d + 1) / Nat.factorial j.val ≤
            Nat.factorial (j.val + d + 1) := Nat.div_le_self _ _
        have h2 : Nat.factorial (j.val + d + 1) ≤ Nat.factorial k :=
          Nat.factorial_le (by have := j.isLt; omega)
        exact_mod_cast le_trans h1 h2
    rw [Finset.prod_const, Finset.card_fin] at hstep1
    have hfk : (1 : ℤ) ≤ (Nat.factorial k : ℤ) := by
      exact_mod_cast Nat.factorial_pos k
    exact le_trans hstep1 (pow_le_pow_right₀ hfk (Nat.sub_le k d))
  have hvand_le : |∏ i : Fin (k - d), ∏ i' ∈ Finset.Ioi i, (z i' - z i)| ≤
      (2 * P) ^ ((k - d) * (k - d - 1) / 2) := by
    rw [Finset.abs_prod]
    simp_rw [Finset.abs_prod]
    calc
      (∏ i : Fin (k - d), ∏ i' ∈ Finset.Ioi i, |z i' - z i|)
          ≤ ∏ i : Fin (k - d), ∏ _i' ∈ Finset.Ioi i, (2 * P) := by
            apply Finset.prod_le_prod
            · intro i _
              exact Finset.prod_nonneg (fun i' _ => abs_nonneg _)
            · intro i _
              apply Finset.prod_le_prod
              · intro i' _; exact abs_nonneg _
              · intro i' _
                have htri : |z i' - z i| ≤ |z i'| + |z i| := abs_sub (z i') (z i)
                have hzi' := hz i'
                have hzi := hz i
                linarith
      _ = ∏ i : Fin (k - d), (2 * P) ^ (Finset.Ioi i).card := by
            refine Finset.prod_congr rfl ?_
            intro i _
            rw [Finset.prod_const]
      _ = (2 * P) ^ (∑ i : Fin (k - d), (Finset.Ioi i).card) := by
            rw [Finset.prod_pow_eq_pow_sum]
      _ = (2 * P) ^ ((k - d) * (k - d - 1) / 2) := by
            rw [sum_card_Ioi_fin]
  have hmul1 : (2 ^ m * T) ^ (k - d) *
      (∏ j : Fin (k - d), ((Nat.factorial (j.val + d + 1) / Nat.factorial j.val : ℕ) : ℤ)) ≤
      (2 ^ m * T) ^ (k - d) * (Nat.factorial k : ℤ) ^ k :=
    mul_le_mul_of_nonneg_left hfac_le h1nonneg
  have hmul1_nonneg : 0 ≤ (2 ^ m * T) ^ (k - d) * (Nat.factorial k : ℤ) ^ k := by
    apply mul_nonneg h1nonneg
    exact pow_nonneg (Nat.cast_nonneg _) _
  exact mul_le_mul hmul1 hvand_le (abs_nonneg _) hmul1_nonneg

/-- Bundle of the three Ford Lemma 3.1 results for `VKJacDet`. -/
structure VKVandermondeStatement : Prop where
  vk_jacDet_formula :
    ∀ (k d m : ℕ) (T : ℤ) (Ψ : Fin k → Polynomial ℤ),
      (∀ j : Fin k,
        (j.val + 1 ≤ d → Ψ j = 0) ∧
          (d < j.val + 1 → (Ψ j).natDegree = j.val + 1 - d ∧
            (Ψ j).leadingCoeff =
              ((Nat.factorial (j.val + 1) / Nat.factorial (j.val + 1 - d) : ℕ) : ℤ) *
                2 ^ m * T)) →
      ∀ z : Fin (k - d) → ℤ,
        VKJacDet k d Ψ z =
          (2 ^ m * T) ^ (k - d) *
            (∏ j : Fin (k - d),
              ((Nat.factorial (j.val + d + 1) / Nat.factorial j.val : ℕ) : ℤ)) *
            (∏ i : Fin (k - d), ∏ i' ∈ Finset.Ioi i, (z i' - z i))
  vk_jacDet_ne_zero_iff :
    ∀ (k d : ℕ) (T : ℤ) (Ψ : Fin k → Polynomial ℤ),
      VKPolyType k d T Ψ → 1 ≤ T → ∀ z : Fin (k - d) → ℤ,
        VKJacDet k d Ψ z ≠ 0 ↔ Function.Injective z
  vk_jacDet_abs_le :
    ∀ (k d m : ℕ) (T P : ℤ) (Ψ : Fin k → Polynomial ℤ),
      (∀ j : Fin k,
        (j.val + 1 ≤ d → Ψ j = 0) ∧
          (d < j.val + 1 → (Ψ j).natDegree = j.val + 1 - d ∧
            (Ψ j).leadingCoeff =
              ((Nat.factorial (j.val + 1) / Nat.factorial (j.val + 1 - d) : ℕ) : ℤ) *
                2 ^ m * T)) →
      0 ≤ T → ∀ z : Fin (k - d) → ℤ, (∀ i : Fin (k - d), |z i| ≤ P) →
        |VKJacDet k d Ψ z| ≤
          (2 ^ m * T) ^ (k - d) * (Nat.factorial k : ℤ) ^ k *
            (2 * P) ^ ((k - d) * (k - d - 1) / 2)

/-- Main bundled theorem verified by `Targets.M02D6C2A1CAC`. -/
theorem vk_vandermonde : VKVandermondeStatement where
  vk_jacDet_formula := vk_jacDet_formula
  vk_jacDet_ne_zero_iff := vk_jacDet_ne_zero_iff
  vk_jacDet_abs_le := vk_jacDet_abs_le

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
