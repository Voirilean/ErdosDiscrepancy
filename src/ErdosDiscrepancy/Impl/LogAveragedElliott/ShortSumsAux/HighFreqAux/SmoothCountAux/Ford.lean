import Mathlib
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.SmoothCountAux.Regimes

open scoped BigOperators Classical

noncomputable section

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-! ## Auxiliary smooth-number finset and factorization lemmas -/

private lemma nat_le_two_pow (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ]
      nlinarith [Nat.one_le_pow n 2 (by norm_num), ih]

private lemma real_log_eq_sum_factorization {n : ℕ} (hn : n ≠ 0) :
    Real.log (n : ℝ) =
      ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log (p : ℝ) := by
  have hprod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    rw [← Nat.prod_factorization_eq_prod_primeFactors (fun p e => p ^ e)]
    exact Nat.factorization_prod_pow_eq_self hn
  conv_lhs => rw [← hprod]
  push_cast
  rw [Real.log_prod n.primeFactors (fun p => (p : ℝ) ^ n.factorization p)
    (fun p hp => pow_ne_zero _ (by
      have hne : p ≠ 0 := (Nat.prime_of_mem_primeFactors hp).ne_zero
      exact_mod_cast hne))]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Real.log_pow]

private lemma min_le_rpow_mul {y z α : ℝ} (hy0 : 0 ≤ y) (hz0 : 0 ≤ z)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    min y z ≤ y ^ (1 - α) * z ^ α := by
  rcases le_total y z with hyz | hzy
  · rw [min_eq_left hyz]
    rcases eq_or_lt_of_le hy0 with rfl | hypos
    · positivity
    · have hsplit : y = y ^ (1 - α) * y ^ α := by
        rw [← Real.rpow_add hypos, sub_add_cancel, Real.rpow_one]
      conv_lhs => rw [hsplit]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy0 hyz hα0)
        (Real.rpow_nonneg hy0 _)
  · rw [min_eq_right hzy]
    rcases eq_or_lt_of_le hz0 with rfl | hzpos
    · positivity
    · have hsplit : z = z ^ (1 - α) * z ^ α := by
        rw [← Real.rpow_add hzpos, sub_add_cancel, Real.rpow_one]
      conv_lhs => rw [hsplit]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hz0 hzy (show 0 ≤ 1 - α by linarith))
        (Real.rpow_nonneg hz0 _)

def smoothFinset (x y : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => smoothPred y n)

lemma smoothCard_eq (x y : ℝ) : smoothCard x y = (smoothFinset x y).card := rfl

lemma smoothFinset_card_le_rpow {α x y : ℝ} (hα : 0 < α) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ((smoothFinset x y).card : ℝ) ≤ x ^ α * eulerAlpha α y := by
  rw [← smoothCard_eq]
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · have hempty : smoothFinset 0 y = ∅ := by
      unfold smoothFinset
      have h0 : ⌊(0 : ℝ)⌋₊ = 0 := by simp
      rw [h0]; simp
    have hsc0 : smoothCard 0 y = 0 := by
      rw [smoothCard_eq]; simp [hempty]
    rw [hsc0]
    exact mul_nonneg (Real.rpow_nonneg (le_refl 0) _) (eulerAlpha_pos hα y).le
  · exact smoothCard_le_rpow hα hxpos hy

private lemma card_pow_dvd_le_smoothCard {x y : ℝ} (hx : 0 ≤ x) {p j : ℕ}
    (hp : p.Prime) :
    (((smoothFinset x y).filter (fun n => p ^ j ∣ n)).card) ≤
      (smoothFinset (x / (p : ℝ) ^ j) y).card := by
  have hpj_rpos : (0 : ℝ) < (p : ℝ) ^ j := by
    have : (0 : ℝ) < p := by exact_mod_cast hp.pos
    positivity
  refine Finset.card_le_card_of_injOn (fun n : ℕ => n / p ^ j) ?_ ?_
  · intro n hn
    have hn' : n ∈ (smoothFinset x y).filter (fun n => p ^ j ∣ n) := by simpa using hn
    obtain ⟨hnT, hdvd⟩ := Finset.mem_filter.mp hn'
    rw [smoothFinset, Finset.mem_filter, Finset.mem_Icc] at hnT
    obtain ⟨⟨hn1, hnx⟩, hnsm⟩ := hnT
    rw [smoothFinset, Finset.mem_filter, Finset.mem_Icc]
    have hmul : p ^ j * (n / p ^ j) = n := Nat.mul_div_cancel' hdvd
    have hm1 : 1 ≤ n / p ^ j := by
      by_contra h
      have h0 : n / p ^ j = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_le h)
      rw [h0, mul_zero] at hmul
      omega
    have hm_le : n / p ^ j ≤ ⌊x / (p : ℝ) ^ j⌋₊ := by
      refine Nat.le_floor ?_
      have hnreal : (n : ℝ) ≤ x := le_trans (by exact_mod_cast hnx) (Nat.floor_le hx)
      have hmulr : (n : ℝ) = ((n / p ^ j : ℕ) : ℝ) * (p : ℝ) ^ j := by
        have := congrArg (fun k : ℕ => (k : ℝ)) hmul
        push_cast at this
        linarith [this]
      have hle_mul : ((n / p ^ j : ℕ) : ℝ) * (p : ℝ) ^ j ≤ x := by
        rw [← hmulr]; exact hnreal
      exact (le_div_iff₀ hpj_rpos).mpr hle_mul
    have hmsm : smoothPred y (n / p ^ j) := by
      intro q hq hqm
      apply hnsm q hq
      have hmdvd : n / p ^ j ∣ n := ⟨p ^ j, by rw [mul_comm]; exact hmul.symm⟩
      exact dvd_trans hqm hmdvd
    exact ⟨⟨hm1, hm_le⟩, hmsm⟩
  · intro a ha b hb hab
    have ha' : a ∈ (smoothFinset x y).filter (fun n => p ^ j ∣ n) := by simpa using ha
    have hb' : b ∈ (smoothFinset x y).filter (fun n => p ^ j ∣ n) := by simpa using hb
    obtain ⟨_, hadvd⟩ := Finset.mem_filter.mp ha'
    obtain ⟨_, hbdvd⟩ := Finset.mem_filter.mp hb'
    have h1 : p ^ j * (a / p ^ j) = a := Nat.mul_div_cancel' hadvd
    have h2 : p ^ j * (b / p ^ j) = b := Nat.mul_div_cancel' hbdvd
    change a / p ^ j = b / p ^ j at hab
    rw [← h1, ← h2, hab]

private lemma ford_k1_bound {x y α : ℝ} (hx : 0 < x) (hy2 : 2 ≤ y) (hα0 : 0 < α)
    (hαle : α ≤ 1)
    (hαdef : α = 1 - Real.log (Real.log x / Real.log y) / Real.log y)
    (hMpos : 0 < Real.log y) (hu0 : 0 < Real.log x / Real.log y) :
    (∑ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime,
        ∑ n ∈ smoothFinset x y,
          if (p : ℕ) ∣ n then Real.log (p : ℝ) else 0)
      ≤ Real.log 4 * (Real.log x / Real.log y) * x ^ α * eulerAlpha α y := by
  set S : Finset ℕ := (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime with hS_def
  set T : Finset ℕ := smoothFinset x y with hT_def
  set u : ℝ := Real.log x / Real.log y with hu_def
  have hu_eq : y ^ (1 - α) = u := by
    have h1a : 1 - α = Real.log u / Real.log y := by
      have := hαdef; dsimp [u] at this; linarith
    rw [h1a, Real.rpow_def_of_pos (by linarith)]
    have : Real.log y * (Real.log u / Real.log y) = Real.log u := by
      field_simp [hMpos.ne']
    rw [this, Real.exp_log hu0]
  have hfloor_le : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hswap : (∑ p ∈ S, ∑ n ∈ T,
        if (p : ℕ) ∣ n then Real.log (p : ℝ) else 0) =
      ∑ n ∈ T, ∑ p ∈ S, (if (p : ℕ) ∣ n then Real.log (p : ℝ) else 0) :=
    Finset.sum_comm
  have hbij : (∑ n ∈ T, ∑ p ∈ S, (if (p : ℕ) ∣ n then Real.log (p : ℝ) else 0)) =
      ∑ m ∈ T, ∑ p ∈ S,
        (if (p : ℝ) ≤ x / (m : ℝ) then Real.log (p : ℝ) else 0) := by
    have hA_sum : (∑ n ∈ T, ∑ p ∈ S, (if (p : ℕ) ∣ n then Real.log (p : ℝ) else 0)) =
        ∑ q ∈ (T.product S).filter (fun q : ℕ × ℕ => q.2 ∣ q.1),
          (if q.2 ∣ q.1 then Real.log (q.2 : ℝ) else 0) := by
      rw [← Finset.sum_product T S (fun q : ℕ × ℕ =>
        if q.2 ∣ q.1 then Real.log (q.2 : ℝ) else 0)]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases h : q.2 ∣ q.1 <;> simp [h]
    have hB_sum : (∑ m ∈ T, ∑ p ∈ S,
        (if (p : ℝ) ≤ x / (m : ℝ) then Real.log (p : ℝ) else 0)) =
        ∑ q ∈ (T.product S).filter (fun q : ℕ × ℕ => (q.2 : ℝ) ≤ x / (q.1 : ℝ)),
          (if (q.2 : ℝ) ≤ x / (q.1 : ℝ) then Real.log (q.2 : ℝ) else 0) := by
      rw [← Finset.sum_product T S (fun q : ℕ × ℕ =>
        if (q.2 : ℝ) ≤ x / (q.1 : ℝ) then Real.log (q.2 : ℝ) else 0)]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases h : (q.2 : ℝ) ≤ x / (q.1 : ℝ) <;> simp [h]
    rw [hA_sum, hB_sum]
    refine Finset.sum_bij (fun q _ => (q.1 / q.2, q.2)) ?hmem ?hinj ?hsurj ?hval
    · intro q hq
      obtain ⟨hqprod, hdvd⟩ := Finset.mem_filter.mp hq
      obtain ⟨hnT, hpS⟩ := Finset.mem_product.mp hqprod
      rw [hT_def, smoothFinset, Finset.mem_filter, Finset.mem_Icc] at hnT
      obtain ⟨⟨hn1, hnx⟩, hnsm⟩ := hnT
      have hmul : q.2 * (q.1 / q.2) = q.1 := Nat.mul_div_cancel' hdvd
      have hm1 : 1 ≤ q.1 / q.2 := by
        by_contra h
        have h0 : q.1 / q.2 = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_le h)
        rw [h0, mul_zero] at hmul
        omega
      have hmsm : smoothPred y (q.1 / q.2) := by
        intro r hr hrm
        apply hnsm r hr
        have hrvd : q.1 / q.2 ∣ q.1 := ⟨q.2, by rw [mul_comm]; exact hmul.symm⟩
        exact dvd_trans hrm hrvd
      have hmlt : q.1 / q.2 ≤ ⌊x⌋₊ := le_trans (Nat.div_le_self _ _) hnx
      have hcond : (q.2 : ℝ) ≤ x / ((q.1 / q.2 : ℕ) : ℝ) := by
        have hm_pos : (0 : ℝ) < (q.1 / q.2 : ℕ) := by exact_mod_cast hm1
        rw [le_div_iff₀ hm_pos]
        have hmulr : ((q.1 / q.2 : ℕ) : ℝ) * (q.2 : ℝ) = (q.1 : ℝ) := by
          have := congrArg (fun k : ℕ => (k : ℝ)) hmul
          push_cast at this
          linarith [this]
        have hnxr : (q.1 : ℝ) ≤ x := le_trans (by exact_mod_cast hnx) (Nat.floor_le (by linarith))
        nlinarith [hmulr, hnxr]
      rw [Finset.mem_filter]
      constructor
      · change (q.1 / q.2, q.2) ∈ T.product S
        refine Finset.mem_product.mpr ⟨?_, hpS⟩
        change q.1 / q.2 ∈ smoothFinset x y
        rw [smoothFinset, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hm1, hmlt⟩, hmsm⟩
      · exact hcond
    · intro a ha b hb hab
      obtain ⟨_, hadvd⟩ := Finset.mem_filter.mp ha
      obtain ⟨_, hbdvd⟩ := Finset.mem_filter.mp hb
      have h1 : a.2 * (a.1 / a.2) = a.1 := Nat.mul_div_cancel' hadvd
      have h2 : b.2 * (b.1 / b.2) = b.1 := Nat.mul_div_cancel' hbdvd
      have hprod := congrArg (fun q : ℕ × ℕ => q.2) hab
      have hquot := congrArg (fun q : ℕ × ℕ => q.1) hab
      simp only at hprod hquot
      apply Prod.ext
      · calc a.1 = a.2 * (a.1 / a.2) := h1.symm
          _ = b.2 * (b.1 / b.2) := by rw [hquot, hprod]
          _ = b.1 := h2
      · exact hprod
    · intro q hq
      obtain ⟨hqprod, hcond⟩ := Finset.mem_filter.mp hq
      obtain ⟨hmT, hpS⟩ := Finset.mem_product.mp hqprod
      rw [hT_def, smoothFinset, Finset.mem_filter, Finset.mem_Icc] at hmT
      obtain ⟨⟨hm1, _⟩, hmsm⟩ := hmT
      have hpprime : Nat.Prime q.2 := (Finset.mem_filter.mp hpS).2
      have hp2 : 2 ≤ q.2 := hpprime.two_le
      have hle : (q.2 : ℝ) * (q.1 : ℝ) ≤ x := by
        have hm_pos : (0 : ℝ) < (q.1 : ℝ) := by exact_mod_cast hm1
        exact (le_div_iff₀ hm_pos).mp hcond
      have hprod_le : q.2 * q.1 ≤ ⌊x⌋₊ := by
        refine Nat.le_floor ?_
        push_cast
        exact hle
      have hTmem : q.2 * q.1 ∈ T := by
        rw [hT_def, smoothFinset, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨?_, hprod_le⟩, ?_⟩
        · nlinarith [hp2, hm1]
        · intro r hr hrdvd
          rcases (Nat.Prime.dvd_mul hr).mp hrdvd with h | h
          · have hrq : r = q.2 := (Nat.prime_dvd_prime_iff_eq hr hpprime).mp h
            rw [hrq]
            exact le_trans (by exact_mod_cast (Finset.mem_Icc.mp
              (Finset.mem_filter.mp hpS).1).2) hfloor_le
          · exact hmsm r hr h
      have hdvd : q.2 ∣ q.2 * q.1 := ⟨q.1, by ring⟩
      refine ⟨(q.2 * q.1, q.2), ?_, ?_⟩
      · rw [Finset.mem_filter]
        exact ⟨Finset.mem_product.mpr ⟨hTmem, hpS⟩, hdvd⟩
      · ext
        · simp only
          exact Nat.mul_div_cancel_left q.1 hpprime.pos
        · simp
    · intro q hq
      obtain ⟨hqprod, hdvd⟩ := Finset.mem_filter.mp hq
      obtain ⟨hnT, _⟩ := Finset.mem_product.mp hqprod
      rw [hT_def, smoothFinset, Finset.mem_filter, Finset.mem_Icc] at hnT
      obtain ⟨⟨hn1, hnx⟩, _⟩ := hnT
      have hmul : q.2 * (q.1 / q.2) = q.1 := Nat.mul_div_cancel' hdvd
      have hm1 : 1 ≤ q.1 / q.2 := by
        by_contra h
        have h0 : q.1 / q.2 = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_le h)
        rw [h0, mul_zero] at hmul
        omega
      have hm_pos : (0 : ℝ) < (q.1 / q.2 : ℕ) := by exact_mod_cast hm1
      have hmulr : ((q.1 / q.2 : ℕ) : ℝ) * (q.2 : ℝ) = (q.1 : ℝ) := by
        have := congrArg (fun k : ℕ => (k : ℝ)) hmul
        push_cast at this
        linarith [this]
      have hnxr : (q.1 : ℝ) ≤ x := le_trans (by exact_mod_cast hnx) (Nat.floor_le (by linarith))
      have hcond : (q.2 : ℝ) ≤ x / (q.1 / q.2 : ℕ) := by
        rw [le_div_iff₀ hm_pos]
        nlinarith [hmulr, hnxr]
      rw [if_pos hdvd, if_pos hcond]
  have hB_bound : (∑ m ∈ T, ∑ p ∈ S,
      (if (p : ℝ) ≤ x / (m : ℝ) then Real.log (p : ℝ) else 0))
      ≤ Real.log 4 * u * x ^ α * eulerAlpha α y := by
    have hfix : ∀ m ∈ T, (∑ p ∈ S,
        (if (p : ℝ) ≤ x / (m : ℝ) then Real.log (p : ℝ) else 0))
        ≤ Real.log 4 * u * x ^ α * (m : ℝ) ^ (-α) := by
      intro m hm
      rw [hT_def, smoothFinset, Finset.mem_filter, Finset.mem_Icc] at hm
      obtain ⟨⟨hm1, _⟩, _⟩ := hm
      have hm0 : 0 < (m : ℝ) := by exact_mod_cast hm1
      have hsum_filter : (∑ p ∈ S,
          (if (p : ℝ) ≤ x / (m : ℝ) then Real.log (p : ℝ) else 0)) =
          ∑ p ∈ (Finset.filter (fun p : ℕ => (p : ℝ) ≤ x / (m : ℝ)) S), Real.log (p : ℝ) :=
        (Finset.sum_filter (p := fun p : ℕ => (p : ℝ) ≤ x / (m : ℝ))
          (f := fun p : ℕ => Real.log (p : ℝ))).symm
      rw [hsum_filter]
      set z := x / (m : ℝ)
      have hz0 : 0 ≤ z := by positivity
      have hsm_bound : (∑ p ∈ (Finset.filter (fun p : ℕ => (p : ℝ) ≤ z) S), Real.log (p : ℝ))
          ≤ ∑ p ∈ (Finset.Icc 2 ⌊min y z⌋₊).filter Nat.Prime, Real.log (p : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro p hp
          rw [Finset.mem_filter] at hp
          obtain ⟨hpS, hpz⟩ := hp
          rw [hS_def, Finset.mem_filter, Finset.mem_Icc] at hpS
          rw [Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨hpS.1.1, ?_⟩, hpS.2⟩
          refine Nat.le_floor ?_
          exact le_min (le_trans (by exact_mod_cast hpS.1.2) hfloor_le)
            (le_trans (by exact_mod_cast (Nat.le_floor hpz)) (Nat.floor_le hz0))
        · intro p hp _
          exact Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)
      have htheta := chebyshevTheta_le_real (min y z) (le_min (by linarith) hz0)
      have hmin := min_le_rpow_mul (y := y) (z := z) (α := α)
        (by linarith) hz0 hα0.le hαle
      have hzpow : z ^ α = x ^ α * (m : ℝ) ^ (-α) := by
        dsimp [z]
        rw [Real.div_rpow (by linarith) hm0.le, Real.rpow_neg hm0.le, div_eq_mul_inv]
      calc _ ≤ ∑ p ∈ (Finset.Icc 2 ⌊min y z⌋₊).filter Nat.Prime, Real.log (p : ℝ) := hsm_bound
        _ ≤ Real.log 4 * min y z := htheta
        _ ≤ Real.log 4 * (y ^ (1 - α) * z ^ α) :=
            mul_le_mul_of_nonneg_left hmin (Real.log_nonneg (by norm_num))
        _ = Real.log 4 * u * x ^ α * (m : ℝ) ^ (-α) := by
            rw [hu_eq, hzpow]
            ring
    have hsum_fix := Finset.sum_le_sum hfix
    have hsum_m : (∑ m ∈ T, Real.log 4 * u * x ^ α * (m : ℝ) ^ (-α)) =
        Real.log 4 * u * x ^ α * ∑ m ∈ T, (m : ℝ) ^ (-α) := by
      rw [Finset.mul_sum]
    rw [hsum_m] at hsum_fix
    have hT_smooth : ∀ m ∈ T, 1 ≤ m ∧ smoothPred y m := by
      intro m hm
      rw [hT_def, smoothFinset, Finset.mem_filter, Finset.mem_Icc] at hm
      exact ⟨hm.1.1, hm.2⟩
    have hpow := smooth_rpow_sum_le hα0 (by linarith) T hT_smooth
    have hcoeff_nonneg : 0 ≤ Real.log 4 * u * x ^ α := by
      have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      have : 0 ≤ x ^ α := Real.rpow_nonneg (by linarith) _
      positivity
    calc _ ≤ Real.log 4 * u * x ^ α * ∑ m ∈ T, (m : ℝ) ^ (-α) := hsum_fix
      _ ≤ Real.log 4 * u * x ^ α * eulerAlpha α y :=
          mul_le_mul_of_nonneg_left hpow hcoeff_nonneg
  rw [hswap, hbij]
  exact hB_bound

/-! ## Case B square-power sum bound and Ford's Theorem 2.2 assembly -/

private lemma geom_sum_Icc_two_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    (∑ j ∈ Finset.Icc 2 N, r ^ j) ≤ r ^ 2 / (1 - r) := by
  by_cases hN : N < 2
  · have hemp : Finset.Icc 2 N = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    have hden : 0 < 1 - r := by linarith
    positivity
  · push_neg at hN
    have hIcc : Finset.Icc 2 N = (Finset.range (N - 1)).image (fun i => i + 2) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hj; exact ⟨j - 2, by omega, by omega⟩
      · rintro ⟨i, hi, rfl⟩; omega
    have hinj : Function.Injective (fun i : ℕ => i + 2) := fun _ _ h => Nat.add_right_cancel h
    have hsum : (∑ j ∈ Finset.Icc 2 N, r ^ j) = r ^ 2 * ∑ i ∈ Finset.range (N - 1), r ^ i := by
      rw [hIcc, Finset.sum_image (fun _ _ _ _ h => hinj h), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_add, mul_comm]
    rw [hsum, geom_sum_eq (ne_of_lt hr1)]
    have hden : 0 < 1 - r := by linarith
    have hpow0 : 0 ≤ r ^ (N - 1) := pow_nonneg hr0 _
    have hgeom : (r ^ (N - 1) - 1) / (r - 1) ≤ 1 / (1 - r) := by
      have heq : (r ^ (N - 1) - 1) / (r - 1) = (1 - r ^ (N - 1)) / (1 - r) := by
        have hne1 : r - 1 ≠ 0 := by linarith
        have hne2 : 1 - r ≠ 0 := by linarith
        field_simp [hne1, hne2]
        ring
      rw [heq]
      exact div_le_div_of_nonneg_right (by linarith) hden.le
    calc r ^ 2 * ((r ^ (N - 1) - 1) / (r - 1))
        ≤ r ^ 2 * (1 / (1 - r)) := mul_le_mul_of_nonneg_left hgeom (sq_nonneg r)
      _ = r ^ 2 / (1 - r) := by ring

private lemma two_rpow_neg_two_thirds_lt : (2 : ℝ) ^ (-(2 / 3 : ℝ)) < 2 / 3 := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 / 3 : ℝ) := by positivity
  have hgt : (3 / 2 : ℝ) < (2 : ℝ) ^ (2 / 3 : ℝ) := by
    have h3 : ((3 / 2 : ℝ) ^ (3 : ℕ)) < (((2 : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ)) := by
      have hrhs : ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = 4 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      rw [hrhs]
      norm_num
    by_contra hle
    push_neg at hle
    have hpow := pow_le_pow_left₀ hpos.le hle 3
    linarith
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  rw [inv_lt_iff_one_lt_mul₀ hpos]
  linarith

private lemma ford_k2_bound {x y α : ℝ} (hx : 1 ≤ x) (hy2 : 2 ≤ y) (hαge : (2 / 3 : ℝ) ≤ α) :
    (∑ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime,
      ∑ j ∈ Finset.Icc 2 ⌊x⌋₊,
        ∑ n ∈ smoothFinset x y, if p ^ j ∣ n then Real.log (p : ℝ) else 0)
      ≤ 108 * x ^ α * eulerAlpha α y := by
  have hα0 : 0 < α := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ y := by linarith
  have hfloor2 : 2 ≤ ⌊y⌋₊ := Nat.le_floor (by exact_mod_cast hy2)
  set S : Finset ℕ := (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime with hS_def
  set T : Finset ℕ := smoothFinset x y with hT_def
  have hinner : ∀ p ∈ S,
      (∑ j ∈ Finset.Icc 2 ⌊x⌋₊, ∑ n ∈ T, if p ^ j ∣ n then Real.log (p : ℝ) else 0)
        ≤ 18 * x ^ α * eulerAlpha α y * (p : ℝ) ^ (-(7 / 6 : ℝ)) := by
    intro p hp
    rw [hS_def, Finset.mem_filter, Finset.mem_Icc] at hp
    obtain ⟨⟨hp2nat, _⟩, hp_prime⟩ := hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp2nat
    have hp0 : 0 < (p : ℝ) := by linarith
    have hlogp_nonneg : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
    set r : ℝ := (p : ℝ) ^ (-α) with hr_def
    have hr0 : 0 ≤ r := Real.rpow_nonneg hp0.le _
    have hr_le : r ≤ (2 : ℝ) ^ (-(2 / 3 : ℝ)) := by
      have h1 : (2 : ℝ) ^ (-α) ≤ (2 : ℝ) ^ (-(2 / 3 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h2 : (p : ℝ) ^ (-α) ≤ (2 : ℝ) ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith : -α ≤ 0)
      exact h2.trans h1
    have hr_lt : r < 2 / 3 := lt_of_le_of_lt hr_le two_rpow_neg_two_thirds_lt
    have hr_lt1 : r < 1 := by linarith
    have hj_term : ∀ j ∈ Finset.Icc 2 ⌊x⌋₊,
        (∑ n ∈ T, if p ^ j ∣ n then Real.log (p : ℝ) else 0)
          ≤ Real.log (p : ℝ) * (x ^ α * eulerAlpha α y) * r ^ j := by
      intro j _
      have hsum_eq : (∑ n ∈ T, if p ^ j ∣ n then Real.log (p : ℝ) else 0) =
          ((T.filter (fun n => p ^ j ∣ n)).card : ℝ) * Real.log (p : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hsum_eq]
      have hcard_nat := card_pow_dvd_le_smoothCard (x := x) (y := y) hx0 (j := j) hp_prime
      have hcard_r : ((T.filter (fun n => p ^ j ∣ n)).card : ℝ) ≤
          ((smoothFinset (x / (p : ℝ) ^ j) y).card : ℝ) := by
        exact_mod_cast hcard_nat
      have hpj_pos : (0 : ℝ) < (p : ℝ) ^ j := by positivity
      have hsmooth := smoothFinset_card_le_rpow (α := α) (x := x / (p : ℝ) ^ j) (y := y)
        hα0 (div_nonneg hx0 hpj_pos.le) hy0
      have hpow_eq : (x / (p : ℝ) ^ j) ^ α = x ^ α * r ^ j := by
        rw [Real.div_rpow hx0 hpj_pos.le, div_eq_mul_inv]
        congr 1
        rw [hr_def, Real.rpow_neg hp0.le, inv_pow]
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le, ← Real.rpow_natCast,
          ← Real.rpow_mul hp0.le, mul_comm]
      have hcard_le : ((T.filter (fun n => p ^ j ∣ n)).card : ℝ) ≤
          x ^ α * eulerAlpha α y * r ^ j := by
        calc ((T.filter (fun n => p ^ j ∣ n)).card : ℝ)
            ≤ ((smoothFinset (x / (p : ℝ) ^ j) y).card : ℝ) := hcard_r
          _ ≤ (x / (p : ℝ) ^ j) ^ α * eulerAlpha α y := hsmooth
          _ = x ^ α * eulerAlpha α y * r ^ j := by rw [hpow_eq]; ring
      calc ((T.filter (fun n => p ^ j ∣ n)).card : ℝ) * Real.log (p : ℝ)
          ≤ (x ^ α * eulerAlpha α y * r ^ j) * Real.log (p : ℝ) :=
            mul_le_mul_of_nonneg_right hcard_le hlogp_nonneg
        _ = Real.log (p : ℝ) * (x ^ α * eulerAlpha α y) * r ^ j := by ring
    have hsum_j : (∑ j ∈ Finset.Icc 2 ⌊x⌋₊,
        ∑ n ∈ T, if p ^ j ∣ n then Real.log (p : ℝ) else 0)
        ≤ Real.log (p : ℝ) * (x ^ α * eulerAlpha α y) * (3 * r ^ 2) := by
      calc (∑ j ∈ Finset.Icc 2 ⌊x⌋₊, ∑ n ∈ T, if p ^ j ∣ n then Real.log (p : ℝ) else 0)
          ≤ ∑ j ∈ Finset.Icc 2 ⌊x⌋₊, Real.log (p : ℝ) * (x ^ α * eulerAlpha α y) * r ^ j :=
            Finset.sum_le_sum hj_term
        _ = Real.log (p : ℝ) * (x ^ α * eulerAlpha α y) * ∑ j ∈ Finset.Icc 2 ⌊x⌋₊, r ^ j := by
            rw [Finset.mul_sum]
        _ ≤ Real.log (p : ℝ) * (x ^ α * eulerAlpha α y) * (r ^ 2 / (1 - r)) := by
            refine mul_le_mul_of_nonneg_left (geom_sum_Icc_two_le hr0 hr_lt1 ⌊x⌋₊) ?_
            have := (eulerAlpha_pos hα0 y).le
            have := Real.rpow_nonneg hx0 α
            positivity
        _ ≤ Real.log (p : ℝ) * (x ^ α * eulerAlpha α y) * (3 * r ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ ?_
            · rw [div_le_iff₀ (by linarith : 0 < 1 - r)]
              nlinarith [sq_nonneg r, hr_lt]
            · have := (eulerAlpha_pos hα0 y).le
              have := Real.rpow_nonneg hx0 α
              positivity
    have hlogp_le : Real.log (p : ℝ) ≤ 6 * (p : ℝ) ^ (1 / 6 : ℝ) := by
      have h := Real.log_le_rpow_div hp0.le (by norm_num : (0 : ℝ) < 1 / 6)
      linarith
    have hr2_eq : r ^ 2 = (p : ℝ) ^ (-(2 * α)) := by
      rw [hr_def, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
      congr 1; push_cast; ring
    have hpow_comb : Real.log (p : ℝ) * (3 * r ^ 2) ≤ 18 * (p : ℝ) ^ (-(7 / 6 : ℝ)) := by
      calc Real.log (p : ℝ) * (3 * r ^ 2)
          ≤ (6 * (p : ℝ) ^ (1 / 6 : ℝ)) * (3 * (p : ℝ) ^ (-(2 * α))) := by
            rw [hr2_eq]
            exact mul_le_mul_of_nonneg_right hlogp_le (by positivity)
        _ = 18 * ((p : ℝ) ^ (1 / 6 : ℝ) * (p : ℝ) ^ (-(2 * α))) := by ring
        _ = 18 * (p : ℝ) ^ ((1 / 6 : ℝ) + -(2 * α)) := by rw [← Real.rpow_add hp0]
        _ ≤ 18 * (p : ℝ) ^ (-(7 / 6 : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    calc (∑ j ∈ Finset.Icc 2 ⌊x⌋₊, ∑ n ∈ T, if p ^ j ∣ n then Real.log (p : ℝ) else 0)
        ≤ Real.log (p : ℝ) * (x ^ α * eulerAlpha α y) * (3 * r ^ 2) := hsum_j
      _ = (x ^ α * eulerAlpha α y) * (Real.log (p : ℝ) * (3 * r ^ 2)) := by ring
      _ ≤ (x ^ α * eulerAlpha α y) * (18 * (p : ℝ) ^ (-(7 / 6 : ℝ))) := by
          refine mul_le_mul_of_nonneg_left hpow_comb ?_
          exact mul_nonneg (Real.rpow_nonneg hx0 _) (eulerAlpha_pos hα0 y).le
      _ = 18 * x ^ α * eulerAlpha α y * (p : ℝ) ^ (-(7 / 6 : ℝ)) := by ring
  have hsum_S := Finset.sum_le_sum hinner
  have hS_sub : S ⊆ Finset.Icc 2 ⌊y⌋₊ := fun p hp => (Finset.mem_filter.mp hp).1
  have h76_sum : (∑ p ∈ S, (p : ℝ) ^ (-(7 / 6 : ℝ))) ≤ 6 := by
    have hle : (∑ p ∈ S, (p : ℝ) ^ (-(7 / 6 : ℝ))) ≤
        ∑ n ∈ Finset.Icc 2 ⌊y⌋₊, (n : ℝ) ^ (-(7 / 6 : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun n _ _ =>
        Real.rpow_nonneg (Nat.cast_nonneg n) _)
    have hint := sum_rpow_neg_le_of_one_lt (β := (7 / 6 : ℝ)) (by norm_num) hfloor2
    have h6 : (1 : ℝ) / ((7 / 6 : ℝ) - 1) = 6 := by norm_num
    linarith [hle, hint, h6]
  calc (∑ p ∈ S, ∑ j ∈ Finset.Icc 2 ⌊x⌋₊, ∑ n ∈ T, if p ^ j ∣ n then Real.log (p : ℝ) else 0)
      ≤ ∑ p ∈ S, 18 * x ^ α * eulerAlpha α y * (p : ℝ) ^ (-(7 / 6 : ℝ)) := hsum_S
    _ = 18 * x ^ α * eulerAlpha α y * ∑ p ∈ S, (p : ℝ) ^ (-(7 / 6 : ℝ)) := by
        rw [Finset.mul_sum]
    _ ≤ 18 * x ^ α * eulerAlpha α y * 6 := by
        refine mul_le_mul_of_nonneg_left h76_sum ?_
        have := (eulerAlpha_pos hα0 y).le
        have := Real.rpow_nonneg hx0 α
        positivity
    _ = 108 * x ^ α * eulerAlpha α y := by ring

private lemma factorization_eq_one_add_sum {n p N : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N)
    (hp : p.Prime) :
    (n.factorization p : ℝ) =
      (if p ∣ n then (1 : ℝ) else 0) +
        ∑ j ∈ Finset.Icc 2 N, (if p ^ j ∣ n then (1 : ℝ) else 0) := by
  have hn0 : n ≠ 0 := by omega
  set k := n.factorization p
  have hk_le_n : k ≤ n := by
    have h1 : k ≤ 2 ^ k := nat_le_two_pow k
    have h2 : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
    have h3 : p ^ k ≤ n := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n p)
    omega
  have hk_le_N : k ≤ N := le_trans hk_le_n hnN
  have hdvd_iff : ∀ j : ℕ, p ^ j ∣ n ↔ j ≤ k := fun j =>
    hp.pow_dvd_iff_le_factorization hn0
  have hsum_eq : (∑ j ∈ Finset.Icc 2 N, (if p ^ j ∣ n then (1 : ℝ) else 0)) =
      (((Finset.Icc 2 N).filter (fun j => j ≤ k)).card : ℝ) := by
    have hcongr : (∑ j ∈ Finset.Icc 2 N, (if p ^ j ∣ n then (1 : ℝ) else 0)) =
        ∑ j ∈ Finset.Icc 2 N, (if j ≤ k then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [hdvd_iff j]
    rw [hcongr, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum_eq]
  by_cases hk0 : k = 0
  · have hnot : ¬ p ∣ n := by
      intro hdvd
      have h1 : 1 ≤ k := (hdvd_iff 1).mp (by simpa using hdvd)
      omega
    have hemp : (Finset.Icc 2 N).filter (fun j => j ≤ k) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro j hj
      rw [Finset.mem_Icc] at hj
      omega
    rw [if_neg hnot, hemp, hk0]
    simp
  · have hk1 : 1 ≤ k := by omega
    have hdvd1 : p ∣ n := by
      have := (hdvd_iff 1).mpr hk1
      simpa using this
    have hfilt : (Finset.Icc 2 N).filter (fun j => j ≤ k) = Finset.Icc 2 k := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [if_pos hdvd1, hfilt, Nat.card_Icc]
    have hnat : (k : ℝ) = 1 + ((k + 1 - 2 : ℕ) : ℝ) := by
      have : k = 1 + (k + 1 - 2) := by omega
      exact_mod_cast this
    exact hnat

private lemma sum_log_n_decomp (x y : ℝ) :
    (∑ n ∈ smoothFinset x y, Real.log (n : ℝ)) =
      (∑ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime,
        ∑ n ∈ smoothFinset x y, if p ∣ n then Real.log (p : ℝ) else 0) +
      (∑ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime,
        ∑ j ∈ Finset.Icc 2 ⌊x⌋₊,
          ∑ n ∈ smoothFinset x y, if p ^ j ∣ n then Real.log (p : ℝ) else 0) := by
  set S : Finset ℕ := (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime with hS_def
  set T : Finset ℕ := smoothFinset x y with hT_def
  have hpoint : ∀ n ∈ T, Real.log (n : ℝ) =
      (∑ p ∈ S, if p ∣ n then Real.log (p : ℝ) else 0) +
      (∑ p ∈ S, ∑ j ∈ Finset.Icc 2 ⌊x⌋₊, if p ^ j ∣ n then Real.log (p : ℝ) else 0) := by
    intro n hn
    rw [hT_def, smoothFinset, Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨hn1, hnx⟩, hnsm⟩ := hn
    have hn0 : n ≠ 0 := by omega
    rw [real_log_eq_sum_factorization hn0]
    have hsub : n.primeFactors ⊆ S := by
      intro p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
      have hpy : (p : ℝ) ≤ y := hnsm p hp_prime hpdvd
      rw [hS_def, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hp_prime.two_le, Nat.le_floor hpy⟩, hp_prime⟩
    have hext : (∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log (p : ℝ)) =
        ∑ p ∈ S, (n.factorization p : ℝ) * Real.log (p : ℝ) := by
      refine Finset.sum_subset hsub ?_
      intro p _ hpnot
      have h0 : n.factorization p = 0 := by
        rw [← Finsupp.not_mem_support_iff, Nat.support_factorization]
        exact hpnot
      simp [h0]
    rw [hext, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    rw [factorization_eq_one_add_sum hn1 hnx hp_prime, add_mul]
    congr 1
    · by_cases h : p ∣ n <;> simp [h]
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : p ^ j ∣ n <;> simp [h]
  calc (∑ n ∈ T, Real.log (n : ℝ))
      = ∑ n ∈ T, ((∑ p ∈ S, if p ∣ n then Real.log (p : ℝ) else 0) +
          (∑ p ∈ S, ∑ j ∈ Finset.Icc 2 ⌊x⌋₊, if p ^ j ∣ n then Real.log (p : ℝ) else 0)) :=
        Finset.sum_congr rfl hpoint
    _ = (∑ n ∈ T, ∑ p ∈ S, if p ∣ n then Real.log (p : ℝ) else 0) +
        (∑ n ∈ T, ∑ p ∈ S, ∑ j ∈ Finset.Icc 2 ⌊x⌋₊, if p ^ j ∣ n then Real.log (p : ℝ) else 0) :=
        Finset.sum_add_distrib
    _ = (∑ p ∈ S, ∑ n ∈ T, if p ∣ n then Real.log (p : ℝ) else 0) +
        (∑ p ∈ S, ∑ j ∈ Finset.Icc 2 ⌊x⌋₊, ∑ n ∈ T, if p ^ j ∣ n then Real.log (p : ℝ) else 0) := by
        congr 1
        · exact Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_comm

private lemma log_x_mul_smoothCard_le_caseB {x y α : ℝ} (hx : 10 ≤ x) (hy2 : 2 ≤ y)
    (hαge : (2 / 3 : ℝ) ≤ α) (hαle : α ≤ 1)
    (hαdef : α = 1 - Real.log (Real.log x / Real.log y) / Real.log y)
    (hMpos : 0 < Real.log y) (hu0 : 0 < Real.log x / Real.log y) :
    Real.log x * smoothCard x y ≤
      (3 / 2 + Real.log 4 * (Real.log x / Real.log y) + 108) * x ^ α * eulerAlpha α y := by
  have hα0 : 0 < α := by linarith
  have hx0 : 0 < x := by linarith
  have hy0 : 0 ≤ y := by linarith
  set T : Finset ℕ := smoothFinset x y with hT_def
  have hsplit : Real.log x * smoothCard x y =
      (∑ n ∈ T, Real.log (x / (n : ℝ))) + ∑ n ∈ T, Real.log (n : ℝ) := by
    rw [← Finset.sum_add_distrib, smoothCard_eq, ← hT_def]
    have hconst : Real.log x * (T.card : ℝ) = ∑ _n ∈ T, Real.log x := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hconst]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [hT_def, smoothFinset, Finset.mem_filter, Finset.mem_Icc] at hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [Real.log_div hx0.ne' hn0]
    ring
  have hpart1 : (∑ n ∈ T, Real.log (x / (n : ℝ))) ≤ (3 / 2 : ℝ) * x ^ α * eulerAlpha α y := by
    have hterm : ∀ n ∈ T, Real.log (x / (n : ℝ)) ≤ (3 / 2 : ℝ) * x ^ α * (n : ℝ) ^ (-α) := by
      intro n hn
      rw [hT_def, smoothFinset, Finset.mem_filter, Finset.mem_Icc] at hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn.1.1
      have hdiv_pos : 0 < x / (n : ℝ) := div_pos hx0 hn0
      have hlog_eq : Real.log (x / (n : ℝ)) = (1 / α) * Real.log ((x / (n : ℝ)) ^ α) := by
        rw [Real.log_rpow hdiv_pos]
        field_simp [hα0.ne']
      have hlog_le : Real.log ((x / (n : ℝ)) ^ α) ≤ (x / (n : ℝ)) ^ α := by
        have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hdiv_pos α)
        linarith
      have hpow_nonneg : 0 ≤ (x / (n : ℝ)) ^ α := Real.rpow_nonneg hdiv_pos.le _
      have hinvα : 1 / α ≤ 3 / 2 := by
        rw [div_le_iff₀ hα0]
        linarith
      have hdiv_pow : (x / (n : ℝ)) ^ α = x ^ α * (n : ℝ) ^ (-α) := by
        rw [Real.div_rpow hx0.le hn0.le, Real.rpow_neg hn0.le, div_eq_mul_inv]
      calc Real.log (x / (n : ℝ))
          = (1 / α) * Real.log ((x / (n : ℝ)) ^ α) := hlog_eq
        _ ≤ (1 / α) * (x / (n : ℝ)) ^ α :=
            mul_le_mul_of_nonneg_left hlog_le (by positivity)
        _ ≤ (3 / 2 : ℝ) * (x / (n : ℝ)) ^ α :=
            mul_le_mul_of_nonneg_right hinvα hpow_nonneg
        _ = (3 / 2 : ℝ) * x ^ α * (n : ℝ) ^ (-α) := by rw [hdiv_pow]; ring
    have hT_smooth : ∀ n ∈ T, 1 ≤ n ∧ smoothPred y n := by
      intro n hn
      rw [hT_def, smoothFinset, Finset.mem_filter, Finset.mem_Icc] at hn
      exact ⟨hn.1.1, hn.2⟩
    calc (∑ n ∈ T, Real.log (x / (n : ℝ)))
        ≤ ∑ n ∈ T, (3 / 2 : ℝ) * x ^ α * (n : ℝ) ^ (-α) := Finset.sum_le_sum hterm
      _ = (3 / 2 : ℝ) * x ^ α * ∑ n ∈ T, (n : ℝ) ^ (-α) := by rw [Finset.mul_sum]
      _ ≤ (3 / 2 : ℝ) * x ^ α * eulerAlpha α y :=
          mul_le_mul_of_nonneg_left (smooth_rpow_sum_le hα0 hy0 T hT_smooth)
            (by positivity)
  have hpart2 : (∑ n ∈ T, Real.log (n : ℝ)) ≤
      (Real.log 4 * (Real.log x / Real.log y) + 108) * x ^ α * eulerAlpha α y := by
    rw [hT_def, sum_log_n_decomp x y]
    have hk1 := ford_k1_bound hx0 hy2 hα0 hαle hαdef hMpos hu0
    have hk2 := ford_k2_bound (x := x) (by linarith) hy2 hαge
    linarith
  rw [hsplit]
  linarith [hpart1, hpart2]

def FordSmoothCardStatement : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ x y : ℝ,
    Real.exp (Real.exp 1000000) ≤ x →
    Real.log x ≤ y →
    y ≤ x →
    smoothCard x y ≤
      K * x * Real.exp (-((Real.log x / Real.log y) * Real.log (Real.log x / Real.log y)) +
        K * (Real.log x / Real.log y))

theorem ford_smoothCard_bound : FordSmoothCardStatement := by
  obtain ⟨KB, hKBpos, hCaseB⟩ := log_eulerAlpha_caseB
  let K : ℝ := max 8 (max KB (112 * Real.exp KB))
  have hK8 : 8 ≤ K := le_max_left _ _
  have hKKB : KB ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have hK112 : 112 * Real.exp KB ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
  have hKpos : 0 < K := by linarith
  have hK1 : 1 ≤ K := by linarith
  refine ⟨K, hKpos, fun x y hxX0 hyle hyx => ?_⟩
  have hexp_ge : (1000000 : ℝ) < Real.exp 1000000 := by
    have := Real.add_one_le_exp (1000000 : ℝ)
    linarith
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hxX0
  have hlogx_ge : Real.exp 1000000 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos _) hxX0
    rwa [Real.log_exp] at h
  have hy_ge_exp : Real.exp 1000000 ≤ y := le_trans hlogx_ge hyle
  have hy0 : 0 < y := lt_of_lt_of_le (Real.exp_pos _) hy_ge_exp
  have hM : 1000000 ≤ Real.log y := by
    have h := Real.log_le_log (Real.exp_pos _) hy_ge_exp
    rwa [Real.log_exp] at h
  have hy2 : 2 ≤ y := by linarith
  have hx10 : 10 ≤ x := by linarith
  have hMpos : 0 < Real.log y := by linarith
  have hL0 : 0 < Real.log x := by linarith
  set u : ℝ := Real.log x / Real.log y with hu_def
  have hu_ge : 1 ≤ u := (one_le_div hMpos).mpr (Real.log_le_log hy0 hyx)
  have hu0 : 0 < u := div_pos hL0 hMpos
  set α : ℝ := 1 - Real.log u / Real.log y with hα_def
  have hαle : α ≤ 1 := by
    have hlogu : 0 ≤ Real.log u := Real.log_nonneg hu_ge
    have hdiv : 0 ≤ Real.log u / Real.log y := div_nonneg hlogu hMpos.le
    rw [hα_def]; linarith
  have hα0 : 0 < α := by
    have huM : u * Real.log y = Real.log x := by
      dsimp [u]; field_simp [hMpos.ne']
    have hlogL : Real.log (Real.log x) = Real.log u + Real.log (Real.log y) := by
      rw [← huM, Real.log_mul hu0.ne' hMpos.ne']
    have hlogL_le : Real.log (Real.log x) ≤ Real.log y := Real.log_le_log hL0 hyle
    have hlogM_pos : 0 < Real.log (Real.log y) := Real.log_pos (by linarith)
    have hlogu_lt : Real.log u < Real.log y := by linarith
    have hdiv_lt : Real.log u / Real.log y < 1 := (div_lt_one hMpos).mpr hlogu_lt
    rw [hα_def]; linarith
  have hxpow : x ^ α = x * Real.exp (-(u * Real.log u)) := by
    rw [Real.rpow_def_of_pos hx0]
    have hexp_eq : Real.log x * α = Real.log x + -(u * Real.log u) := by
      rw [hα_def]
      dsimp [u]
      field_simp [hMpos.ne']
      ring
    rw [hexp_eq, Real.exp_add, Real.exp_log hx0]
  by_cases hA : α < 2 / 3
  · -- Case A: direct Rankin bound
    have hrankin := smoothCard_le_rpow hα0 hx0 hy0.le
    have heuler_log := log_eulerAlpha_caseA hx10 hy2 hyle hyx hM hα0 hA hα_def
    have heuler : eulerAlpha α y ≤ Real.exp (8 * u) := by
      rw [← Real.exp_log (eulerAlpha_pos hα0 y)]
      exact Real.exp_le_exp.mpr heuler_log
    have h8u : 8 * u ≤ K * u := mul_le_mul_of_nonneg_right hK8 hu0.le
    calc smoothCard x y
        ≤ x ^ α * eulerAlpha α y := hrankin
      _ ≤ x ^ α * Real.exp (8 * u) :=
          mul_le_mul_of_nonneg_left heuler (Real.rpow_nonneg hx0.le _)
      _ = x * Real.exp (-(u * Real.log u) + 8 * u) := by
          rw [hxpow, mul_assoc, ← Real.exp_add]
      _ ≤ K * x * Real.exp (-(u * Real.log u) + K * u) := by
          have hexp_le : Real.exp (-(u * Real.log u) + 8 * u) ≤
              Real.exp (-(u * Real.log u) + K * u) :=
            Real.exp_le_exp.mpr (by linarith)
          have h1 : x * Real.exp (-(u * Real.log u) + 8 * u) ≤
              x * Real.exp (-(u * Real.log u) + K * u) :=
            mul_le_mul_of_nonneg_left hexp_le hx0.le
          have h2 : x * Real.exp (-(u * Real.log u) + K * u) ≤
              K * x * Real.exp (-(u * Real.log u) + K * u) := by
            have hKx : x ≤ K * x := by nlinarith [hK1, hx0]
            exact mul_le_mul_of_nonneg_right hKx (Real.exp_pos _).le
          exact h1.trans h2
  · -- Case B: Ford log x decomposition
    push_neg at hA
    have hmain := log_x_mul_smoothCard_le_caseB hx10 hy2 hA hαle hα_def hMpos hu0
    have hlog4 : Real.log 4 ≤ 2 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      rw [h2]
      have hgt := Real.exp_one_gt_d9
      nlinarith
    have hcoeff : 3 / 2 + Real.log 4 * u + 108 ≤ 112 * u := by
      have : Real.log 4 * u ≤ 2 * u := mul_le_mul_of_nonneg_right hlog4 hu0.le
      linarith
    have hmain2 : Real.log x * smoothCard x y ≤ 112 * u * x ^ α * eulerAlpha α y := by
      refine hmain.trans ?_
      have hpos : 0 ≤ x ^ α * eulerAlpha α y :=
        mul_nonneg (Real.rpow_nonneg hx0.le _) (eulerAlpha_pos hα0 y).le
      calc (3 / 2 + Real.log 4 * u + 108) * x ^ α * eulerAlpha α y
          = (3 / 2 + Real.log 4 * u + 108) * (x ^ α * eulerAlpha α y) := by ring
        _ ≤ (112 * u) * (x ^ α * eulerAlpha α y) := mul_le_mul_of_nonneg_right hcoeff hpos
        _ = 112 * u * x ^ α * eulerAlpha α y := by ring
    have heuler_log := hCaseB hx10 hy2 hyx hM hA hαle hα_def
    have heuler : eulerAlpha α y ≤ Real.log y * Real.exp (KB + KB * u) := by
      rw [← Real.exp_log (eulerAlpha_pos hα0 y)]
      calc Real.exp (Real.log (eulerAlpha α y))
          ≤ Real.exp (Real.log (Real.log y) + KB + KB * u) :=
            Real.exp_le_exp.mpr heuler_log
        _ = Real.exp (Real.log (Real.log y) + (KB + KB * u)) := by ring_nf
        _ = Real.log y * Real.exp (KB + KB * u) := by
            rw [Real.exp_add, Real.exp_log hMpos]
    have hlogx_eq : Real.log x = u * Real.log y := by
      dsimp [u]; field_simp [hMpos.ne']
    have hdiv : smoothCard x y ≤ 112 * Real.exp KB * x * Real.exp (-(u * Real.log u) + KB * u) := by
      rw [← mul_le_mul_left hL0]
      calc Real.log x * smoothCard x y
          ≤ 112 * u * x ^ α * eulerAlpha α y := hmain2
        _ ≤ 112 * u * x ^ α * (Real.log y * Real.exp (KB + KB * u)) := by
            refine mul_le_mul_of_nonneg_left heuler ?_
            have := Real.rpow_nonneg hx0.le α
            positivity
        _ = (u * Real.log y) * (112 * Real.exp KB * x * Real.exp (-(u * Real.log u) + KB * u)) := by
            rw [hxpow, Real.exp_add (-(u * Real.log u)) (KB * u), Real.exp_add KB (KB * u)]
            ring
        _ = Real.log x * (112 * Real.exp KB * x * Real.exp (-(u * Real.log u) + KB * u)) := by
            rw [← hlogx_eq]
    have hKBu : KB * u ≤ K * u := mul_le_mul_of_nonneg_right hKKB hu0.le
    calc smoothCard x y
        ≤ 112 * Real.exp KB * x * Real.exp (-(u * Real.log u) + KB * u) := hdiv
      _ ≤ K * x * Real.exp (-(u * Real.log u) + KB * u) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_right hK112 hx0.le
      _ ≤ K * x * Real.exp (-(u * Real.log u) + K * u) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) ?_
          positivity

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

end
