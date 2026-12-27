import Mathlib

/-!
# Consecutive vanishing power sums force all coordinates to vanish

If `x : Fin t → K` (`K` a field) has `t` consecutive power sums equal to zero,
`∑ i, (x i)^j = 0` for `h ≤ j ≤ h + t - 1`, and no integer `1 ≤ j ≤ h + t - 1`
vanishes in `K` (e.g. `K = ℂ`, or `K` of characteristic `p > h + t - 1`), then
`x i = 0` for all `i`.

This is the "no common zero at infinity" lemma for the Vinogradov system
`∑_i x_i^j = u_j` (`h ≤ j ≤ k`, `t = k - h + 1` variables), needed for the
0-dimensional complete intersection (Bézout) count
`J_{t,k,h}(B) ≤ k^t |B|^t` of Ford (2002), proof of Lemma 4.1, p. 34.
-/

noncomputable section

open scoped BigOperators Classical

namespace VKPowerSumInfinity

open Polynomial

variable {K : Type*} [Field K]

/-- The `l`-th elementary symmetric function of the tuple `x`. -/
private def esf {t : ℕ} (x : Fin t → K) (l : ℕ) : K :=
  (Finset.univ.val.map x).esymm l

private lemma esf_zero {t : ℕ} (x : Fin t → K) : esf x 0 = 1 := by
  unfold esf
  rw [Finset.esymm_map_val, Finset.powersetCard_zero]
  simp

private lemma esf_card {t : ℕ} (x : Fin t → K) : esf x t = ∏ i : Fin t, x i := by
  unfold esf
  rw [Finset.esymm_map_val]
  have hpc : Finset.powersetCard t (Finset.univ : Finset (Fin t)) = {Finset.univ} := by
    have hc : (Finset.univ : Finset (Fin t)).card = t := by simp
    have h := Finset.powersetCard_self (Finset.univ : Finset (Fin t))
    rwa [hc] at h
  rw [hpc]
  simp

/-- Vieta's formula for `∏ i, (T - x i)`. -/
private lemma prod_X_sub_C_eq {t : ℕ} (x : Fin t → K) :
    (∏ i : Fin t, (Polynomial.X - Polynomial.C (x i))) =
      ∑ l ∈ Finset.range (t + 1),
        (-1) ^ l * (Polynomial.C (esf x l) * Polynomial.X ^ (t - l)) := by
  have h := Multiset.prod_X_sub_X_eq_sum_esymm (Finset.univ.val.map x)
  have hc : Multiset.card (Finset.univ.val.map x) = t := by simp
  rw [hc] at h
  have h2 : (∏ i : Fin t, (Polynomial.X - Polynomial.C (x i))) =
      (((Finset.univ.val.map x).map fun a => Polynomial.X - Polynomial.C a).prod) := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map]
    rfl
  rw [h2, h]
  apply Finset.sum_congr rfl
  intro l _
  rfl

/-- Each `x i` is a root of `∏ i, (T - x i)`. -/
private lemma eval_root_prod {t : ℕ} (x : Fin t → K) (i : Fin t) :
    (∏ j : Fin t, (Polynomial.X - Polynomial.C (x j))).eval (x i) = 0 := by
  rw [Polynomial.eval_prod Finset.univ]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

/-- Evaluating Vieta's formula at `x i`. -/
private lemma eval_root_identity {t : ℕ} (x : Fin t → K) (i : Fin t) :
    ∑ l ∈ Finset.range (t + 1), (-1) ^ l * esf x l * (x i) ^ (t - l) = 0 := by
  have h := eval_root_prod x i
  rw [prod_X_sub_C_eq] at h
  have h' : (∑ l ∈ Finset.range (t + 1),
        (-1) ^ l * (Polynomial.C (esf x l) * Polynomial.X ^ (t - l))).eval (x i) = 0 := h
  rw [Polynomial.eval_finset_sum] at h'
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_neg, Polynomial.eval_one, Algebra.smul_def, Polynomial.eval_ofNat,
    Polynomial.eval_intCast] at h'
  simpa [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    mul_assoc] using h'

/-- The polynomial recurrence `(x i)^t = ∑_{l<t} (-1)^l e_{l+1} (x i)^{t-1-l}`. -/
private lemma pow_t_eq {t : ℕ} (x : Fin t → K) (i : Fin t) :
    (x i) ^ t = ∑ l ∈ Finset.range t, (-1) ^ l * esf x (l + 1) * (x i) ^ (t - (l + 1)) := by
  have h := eval_root_identity x i
  rw [Finset.sum_range_succ'] at h
  have h' : (∑ l ∈ Finset.range t,
        (-1) ^ (l + 1) * esf x (l + 1) * (x i) ^ (t - (l + 1))) + (x i) ^ t = 0 := by
    simpa [esf_zero] using h
  have h2 : (∑ l ∈ Finset.range t,
        (-1) ^ l * esf x (l + 1) * (x i) ^ (t - (l + 1))) =
      -(∑ l ∈ Finset.range t,
        (-1) ^ (l + 1) * esf x (l + 1) * (x i) ^ (t - (l + 1))) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro l _
    ring
  rw [h2]
  linear_combination h'

/-- The Newton recurrence for power sums: for `m ≥ t`,
`p_m = ∑_{l<t} (-1)^l e_{l+1} p_{m-1-l}`. -/
private lemma power_sum_recurrence {t : ℕ} (x : Fin t → K) {m : ℕ} (hm : t ≤ m) :
    (∑ i : Fin t, (x i) ^ m)
      = ∑ l ∈ Finset.range t,
          (-1) ^ l * esf x (l + 1) * (∑ i : Fin t, (x i) ^ (m - (l + 1))) := by
  calc
    ∑ i : Fin t, (x i) ^ m
        = ∑ i : Fin t, (x i) ^ (m - t) * (x i) ^ t := by
          apply Finset.sum_congr rfl
          intro i _
          rw [← pow_add]
          congr 1
          omega
    _ = ∑ i : Fin t, (x i) ^ (m - t) *
          ∑ l ∈ Finset.range t, (-1) ^ l * esf x (l + 1) * (x i) ^ (t - (l + 1)) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [pow_t_eq]
    _ = ∑ i : Fin t, ∑ l ∈ Finset.range t,
          (x i) ^ (m - t) * ((-1) ^ l * esf x (l + 1) * (x i) ^ (t - (l + 1))) := by
          simp only [Finset.mul_sum]
    _ = ∑ l ∈ Finset.range t, ∑ i : Fin t,
          (-1) ^ l * esf x (l + 1) * (x i) ^ (m - (l + 1)) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro l hl
          rw [Finset.mem_range] at hl
          apply Finset.sum_congr rfl
          intro i _
          have hpow : (x i) ^ (m - t) * (x i) ^ (t - (l + 1)) = (x i) ^ (m - (l + 1)) := by
            rw [← pow_add]
            congr 1
            omega
          calc (x i) ^ (m - t) * ((-1) ^ l * esf x (l + 1) * (x i) ^ (t - (l + 1)))
              = (-1) ^ l * esf x (l + 1) * ((x i) ^ (m - t) * (x i) ^ (t - (l + 1))) := by ring
            _ = (-1) ^ l * esf x (l + 1) * (x i) ^ (m - (l + 1)) := by rw [hpow]
    _ = ∑ l ∈ Finset.range t,
          (-1) ^ l * esf x (l + 1) * (∑ i : Fin t, (x i) ^ (m - (l + 1))) := by
          apply Finset.sum_congr rfl
          intro l _
          rw [Finset.mul_sum]

/-- The Newton identity from Mathlib, evaluated at `x`. -/
private lemma newton_identity {t : ℕ} (x : Fin t → K) {k : ℕ} (hk : 0 < k) :
    (∑ i : Fin t, (x i) ^ k)
      = (-1) ^ (k + 1) * (k : K) * esf x k
        - ∑ a ∈ (Finset.antidiagonal k).filter (fun a => a.1 ∈ Set.Ioo 0 k),
            (-1) ^ a.1 * esf x a.1 * (∑ i : Fin t, (x i) ^ a.2) := by
  have h := MvPolynomial.psum_eq_mul_esymm_sub_sum (σ := Fin t) (R := K) k hk
  have h2 := congrArg (MvPolynomial.eval x) h
  have hE : ∀ l : ℕ, MvPolynomial.eval x (MvPolynomial.esymm (Fin t) K l) = esf x l := by
    intro l
    unfold esf
    rw [MvPolynomial.esymm, Finset.esymm_map_val]
    simp only [map_sum, map_prod, MvPolynomial.eval_X]
  have hP : ∀ l : ℕ, MvPolynomial.eval x (MvPolynomial.psum (Fin t) K l)
      = ∑ i : Fin t, (x i) ^ l := by
    intro l
    simp [MvPolynomial.psum]
  simpa [hE, hP, map_sum, map_mul, map_pow, map_neg, map_one, map_natCast] using h2

/-- `Fin (n+1)` is the union of a point `i₀` and the image of `i₀.succAbove`. -/
private lemma exists_succAbove_or_eq {n : ℕ} (i₀ i : Fin (n + 1)) :
    i = i₀ ∨ ∃ j : Fin n, i₀.succAbove j = i := by
  by_cases hi : i = i₀
  · exact Or.inl hi
  · right
    have hlt : i.val ≠ i₀.val := fun hv => hi (Fin.ext hv)
    by_cases hc : i.val < i₀.val
    · refine ⟨⟨i.val, lt_of_lt_of_le hc (Nat.lt_succ_iff.mp i₀.isLt)⟩, ?_⟩
      rw [Fin.succAbove_of_castSucc_lt]
      · exact Fin.ext rfl
      · exact hc
    · have hc' : i₀.val < i.val := by omega
      refine ⟨⟨i.val - 1, by omega⟩, ?_⟩
      have h1 : i₀ < (⟨i.val - 1, by omega⟩ : Fin n).succ := by
        rw [Fin.lt_def]
        simp only [Fin.val_succ]
        omega
      rw [Fin.succAbove_of_lt_succ _ _ h1]
      exact Fin.ext (by simp only [Fin.val_succ]; omega)

/-- **Main lemma.**  `t` consecutive vanishing power sums of `t` elements of a field
(no integer `1 ≤ j ≤ h + t - 1` vanishing in the field) force all elements to vanish. -/
theorem powerSums_zero_of_consecutive (t : ℕ) :
    ∀ (h : ℕ), 1 ≤ h →
      (∀ j : ℕ, 1 ≤ j → j ≤ h + t - 1 → (j : K) ≠ 0) →
      ∀ (x : Fin t → K),
        (∀ j : ℕ, h ≤ j → j ≤ h + t - 1 → ∑ i : Fin t, (x i) ^ j = 0) →
        ∀ i, x i = 0 := by
  induction t with
  | zero => intro h _ _ x _ i; exact Fin.elim0 i
  | succ n ih =>
    intro h hh hchar x hX
    by_cases hsome : ∃ i₀ : Fin (n + 1), x i₀ = 0
    · obtain ⟨i₀, hi₀⟩ := hsome
      have hY : ∀ j : ℕ, h ≤ j → j ≤ h + n - 1 →
          ∑ i : Fin n, (x (i₀.succAbove i)) ^ j = 0 := by
        intro j hj1 hj2
        have hz := hX j (by omega) (by omega)
        rw [Fin.sum_univ_succAbove (fun i => (x i) ^ j) i₀, hi₀,
          zero_pow (by omega : j ≠ 0), zero_add] at hz
        exact hz
      have hYall : ∀ j : Fin n, x (i₀.succAbove j) = 0 :=
        ih h hh (fun j h1 h2 => hchar j h1 (by omega))
          (fun j => x (i₀.succAbove j)) hY
      intro i
      rcases exists_succAbove_or_eq i₀ i with rfl | ⟨j, rfl⟩
      · exact hi₀
      · exact hYall j
    · push_neg at hsome
      exfalso
      -- `hsome : ∀ i, x i ≠ 0`
      have hEt : esf x (n + 1) ≠ 0 := by
        rw [esf_card]
        exact Finset.prod_ne_zero_iff.mpr (fun i _ => hsome i)
      -- Forward vanishing: `p m = 0` for all `m ≥ h`
      have hfwd : ∀ m : ℕ, h ≤ m → ∑ i : Fin (n + 1), (x i) ^ m = 0 := by
        intro m
        induction m using Nat.strong_induction_on with
        | _ m ihm =>
          intro hm
          by_cases hle : m ≤ h + (n + 1) - 1
          · exact hX m hm hle
          · push_neg at hle
            have hm' : n + 1 ≤ m := by omega
            rw [power_sum_recurrence x hm']
            apply Finset.sum_eq_zero
            intro l hl
            rw [Finset.mem_range] at hl
            rw [ihm (m - (l + 1)) (by omega) (by omega)]
            ring
      -- Backward vanishing
      have hbwd : ∀ s : ℕ, s ≤ h - 1 →
          ∀ j : ℕ, h - s ≤ j → j ≤ h + n → ∑ i : Fin (n + 1), (x i) ^ j = 0 := by
        intro s
        induction s with
        | zero =>
          intro _ j hj1 hj2
          exact hfwd j (by omega)
        | succ s ihs =>
          intro hs j hj1 hj2
          by_cases hge : h - s ≤ j
          · exact ihs (by omega) j hge hj2
          · have hj : j = h - s - 1 := by omega
            have hrec := power_sum_recurrence x (m := j + n + 1) (by omega)
            have hpm : ∑ i : Fin (n + 1), (x i) ^ (j + n + 1) = 0 :=
              ihs (by omega) (j + n + 1) (by omega) (by omega)
            rw [hpm] at hrec
            rw [Finset.sum_range_succ] at hrec
            have hrest : ∑ l ∈ Finset.range n,
                (-1) ^ l * esf x (l + 1) *
                  (∑ i : Fin (n + 1), (x i) ^ (j + n + 1 - (l + 1))) = 0 := by
              apply Finset.sum_eq_zero
              intro l hl
              rw [Finset.mem_range] at hl
              have h1 : s ≤ h - 1 := by omega
              have h2 : h - s ≤ j + n + 1 - (l + 1) := by omega
              have h3 : j + n + 1 - (l + 1) ≤ h + n := by omega
              have hz : ∑ i : Fin (n + 1), (x i) ^ (j + n + 1 - (l + 1)) = 0 :=
                ihs h1 (j + n + 1 - (l + 1)) h2 h3
              rw [hz]
              ring
            rw [hrest, zero_add] at hrec
            have hjn : j + n + 1 - (n + 1) = j := by omega
            rw [hjn] at hrec
            have hcoef : (-1) ^ n * esf x (n + 1) ≠ 0 :=
              mul_ne_zero (pow_ne_zero _ (by norm_num)) hEt
            exact (mul_eq_zero.mp hrec.symm).resolve_left hcoef
      -- All power sums `p j`, `1 ≤ j ≤ h + n`, vanish
      have hall : ∀ j : ℕ, 1 ≤ j → j ≤ h + n →
          ∑ i : Fin (n + 1), (x i) ^ j = 0 := by
        intro j hj1 hj2
        have h := hbwd (h - 1) (by omega) j (by omega) hj2
        simpa using h
      -- Newton step: `esf x k = 0` for `1 ≤ k ≤ n + 1`
      have hEzero : ∀ k : ℕ, 1 ≤ k → k ≤ n + 1 → esf x k = 0 := by
        intro k
        induction k using Nat.strong_induction_on with
        | _ k ihk =>
          intro hk1 hk2
          have hid := newton_identity x (k := k) (by omega)
          have hpk : ∑ i : Fin (n + 1), (x i) ^ k = 0 := hall k hk1 (by omega)
          rw [hpk] at hid
          have hS : ∑ a ∈ (Finset.antidiagonal k).filter (fun a => a.1 ∈ Set.Ioo 0 k),
              (-1) ^ a.1 * esf x a.1 * (∑ i : Fin (n + 1), (x i) ^ a.2) = 0 := by
            apply Finset.sum_eq_zero
            intro a ha
            rw [Finset.mem_filter] at ha
            obtain ⟨haanti, haioo⟩ := ha
            rw [Set.mem_Ioo] at haioo
            rw [Finset.mem_antidiagonal] at haanti
            have h1 : esf x a.1 = 0 := ihk a.1 (by omega) (by omega) (by omega)
            rw [h1]
            ring
          rw [hS, sub_zero] at hid
          have hkK : (k : K) ≠ 0 := hchar k hk1 (by omega)
          have hsign : (-1 : K) ^ (k + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
          have hzero : (-1 : K) ^ (k + 1) * (k : K) * esf x k = 0 := hid.symm
          rcases mul_eq_zero.mp hzero with h | h
          · exfalso
            exact mul_ne_zero hsign hkK h
          · exact h
      exact hEt (hEzero (n + 1) (by omega) le_rfl)

end VKPowerSumInfinity
