import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.Lemma51Aux.Defs

noncomputable section

open scoped BigOperators
open Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-! ### Helper lemmas for Ford (5.6) small-phase counting -/

private lemma card_Icc_neg_nat (L : ℕ) :
    ((Finset.Icc (-(L : ℤ)) (L : ℤ)).card : ℝ) = 2 * (L : ℝ) + 1 := by
  rw [Int.card_Icc]
  have h : (L : ℤ) + 1 - -(L : ℤ) = ((2 * L + 1 : ℕ) : ℤ) := by
    push_cast
    ring
  rw [h, Int.toNat_natCast]
  push_cast
  ring

/-- For fixed `m : ℤ`, at most `2 * δ / γ + 1` integers `d` satisfy `|d * γ - m| < δ`. -/
private lemma fibre_card_le (S : Finset ℤ) (δ γ : ℝ) (hδ : 0 < δ) (hγ : 0 < γ) (m : ℤ)
    (hm : ∀ d ∈ S, |(d : ℝ) * γ - (m : ℝ)| < δ) :
    (S.card : ℝ) ≤ 2 * δ / γ + 1 := by
  set a : ℤ := ⌊((m : ℝ) - δ) / γ⌋ + 1 with ha_def
  set b : ℤ := ⌊((m : ℝ) + δ) / γ⌋ with hb_def
  have hsub : S ⊆ Finset.Icc a b := by
    intro d hd
    have hlt := abs_lt.mp (hm d hd)
    have h1 : ((m : ℝ) - δ) / γ < (d : ℝ) := by
      rw [div_lt_iff₀ hγ]
      linarith
    have h2 : (d : ℝ) < ((m : ℝ) + δ) / γ := by
      rw [lt_div_iff₀ hγ]
      linarith
    rw [Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · have : ⌊((m : ℝ) - δ) / γ⌋ < d := Int.floor_lt.mpr h1
      omega
    · exact Int.le_floor.mpr (le_of_lt h2)
  have hcard_le : (S.card : ℝ) ≤ ((Finset.Icc a b).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  by_cases hab : a ≤ b
  · have hIcc : ((Finset.Icc a b).card : ℝ) = (b : ℝ) - (a : ℝ) + 1 := by
      rw [Int.card_Icc]
      have hnn : 0 ≤ b + 1 - a := by omega
      have hcast : ((b + 1 - a).toNat : ℝ) = ((b + 1 - a : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hnn
      rw [hcast]
      push_cast
      ring
    have hb_le : (b : ℝ) ≤ ((m : ℝ) + δ) / γ := Int.floor_le _
    have ha_gt : ((m : ℝ) - δ) / γ < (a : ℝ) := by
      rw [ha_def]
      push_cast
      exact Int.lt_floor_add_one _
    have hdiff : (b : ℝ) - (a : ℝ) + 1 ≤ 2 * δ / γ + 1 := by
      have hsub_eq : ((m : ℝ) + δ) / γ - ((m : ℝ) - δ) / γ = 2 * δ / γ := by
        field_simp [ne_of_gt hγ]
        ring
      linarith
    exact le_trans hcard_le (by rw [hIcc]; exact hdiff)
  · have hempty : Finset.Icc a b = ∅ := Finset.Icc_eq_empty hab
    rw [hempty, Finset.card_empty, Nat.cast_zero] at hcard_le
    have hpos : 0 ≤ 2 * δ / γ + 1 := by positivity
    exact le_trans hcard_le hpos

/-- Ford (5.6): count of `d ∈ [-⌊K⌋, ⌊K⌋]` with `‖d * γ‖ < δ`. -/
private lemma vk_count_small_phase :
    ∀ (K δ γ : ℝ), 0 ≤ K → 0 < δ → 0 < γ →
      ((Finset.Icc (-((⌊K⌋₊ : ℤ))) (⌊K⌋₊ : ℤ)).filter (fun d : ℤ =>
          VKNearestIntDist ((d : ℝ) * γ) < δ)).card
        ≤ 4 * K * δ + 2 * K * γ + 4 * δ / γ + 2 := by
  intro K δ γ hK hδ hγ
  set S : Finset ℤ := (Finset.Icc (-((⌊K⌋₊ : ℤ))) (⌊K⌋₊ : ℤ)).filter (fun d : ℤ =>
    VKNearestIntDist ((d : ℝ) * γ) < δ) with hS_def
  by_cases hδ_half : (1 : ℝ) / 2 ≤ δ
  · have hsub : S ⊆ Finset.Icc (-((⌊K⌋₊ : ℤ))) (⌊K⌋₊ : ℤ) := Finset.filter_subset _ _
    have hcard : (S.card : ℝ) ≤ 2 * (⌊K⌋₊ : ℝ) + 1 := by
      calc
        (S.card : ℝ) ≤ ((Finset.Icc (-((⌊K⌋₊ : ℤ))) (⌊K⌋₊ : ℤ)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
        _ = 2 * (⌊K⌋₊ : ℝ) + 1 := card_Icc_neg_nat ⌊K⌋₊
    have hfloor : (⌊K⌋₊ : ℝ) ≤ K := Nat.floor_le hK
    have h2K : 2 * K ≤ 4 * K * δ := by nlinarith
    have hnonneg1 : 0 ≤ 2 * K * γ := by positivity
    have hnonneg2 : 0 ≤ 4 * δ / γ := by positivity
    linarith
  · push_neg at hδ_half
    set L : ℕ := ⌊K * γ + δ⌋₊ with hL_def
    have hmaps : ∀ d ∈ S, round ((d : ℝ) * γ) ∈ Finset.Icc (-(L : ℤ)) (L : ℤ) := by
      intro d hd
      have hd_mem := Finset.mem_filter.mp hd
      have hd_Icc := Finset.mem_Icc.mp hd_mem.1
      have hd_abs : |(d : ℝ)| ≤ K := by
        have hfl : (⌊K⌋₊ : ℝ) ≤ K := Nat.floor_le hK
        have h1 : -((⌊K⌋₊ : ℝ)) ≤ (d : ℝ) := by exact_mod_cast hd_Icc.1
        have h2 : (d : ℝ) ≤ (⌊K⌋₊ : ℝ) := by exact_mod_cast hd_Icc.2
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hdγ : |(d : ℝ) * γ| ≤ K * γ := by
        rw [abs_mul, abs_of_pos hγ]
        exact mul_le_mul_of_nonneg_right hd_abs (le_of_lt hγ)
      have hdist : |(d : ℝ) * γ - (round ((d : ℝ) * γ) : ℝ)| < δ := hd_mem.2
      have hm_abs : |(round ((d : ℝ) * γ) : ℝ)| < K * γ + δ := by
        have htri := abs_sub_abs_le_abs_sub (round ((d : ℝ) * γ) : ℝ) ((d : ℝ) * γ)
        rw [abs_sub_comm] at htri
        linarith
      have hnatAbs : ((round ((d : ℝ) * γ)).natAbs : ℝ) < K * γ + δ := by
        have hcast : ((round ((d : ℝ) * γ)).natAbs : ℝ) = |(round ((d : ℝ) * γ) : ℝ)| := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        linarith
      have hle_L : (round ((d : ℝ) * γ)).natAbs ≤ L :=
        Nat.le_floor (le_of_lt hnatAbs)
      have hle_int : |round ((d : ℝ) * γ)| ≤ (L : ℤ) := by
        have : (|round ((d : ℝ) * γ)| : ℤ) = ((round ((d : ℝ) * γ)).natAbs : ℤ) :=
          Int.abs_eq_natAbs _
        omega
      exact Finset.mem_Icc.mpr (abs_le.mp hle_int)
    have hcard_fib : S.card = ∑ m ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
        (S.filter (fun d : ℤ => round ((d : ℝ) * γ) = m)).card :=
      Finset.card_eq_sum_card_fiberwise hmaps
    have hsum_le : (S.card : ℝ) ≤
        ∑ _m ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (2 * δ / γ + 1) := by
      rw [hcard_fib, Nat.cast_sum]
      refine Finset.sum_le_sum fun m _ => ?_
      refine fibre_card_le (S.filter (fun d : ℤ => round ((d : ℝ) * γ) = m)) δ γ hδ hγ m ?_
      intro d hd
      have hmf := Finset.mem_filter.mp hd
      have hdist : |(d : ℝ) * γ - (round ((d : ℝ) * γ) : ℝ)| < δ :=
        (Finset.mem_filter.mp hmf.1).2
      rwa [hmf.2] at hdist
    rw [Finset.sum_const, nsmul_eq_mul, card_Icc_neg_nat L] at hsum_le
    have hL_le : (L : ℝ) ≤ K * γ + δ := Nat.floor_le (by positivity)
    have h2L : 2 * (L : ℝ) + 1 ≤ 2 * K * γ + 2 := by linarith
    have hfac_nonneg : 0 ≤ 2 * δ / γ + 1 := by positivity
    have hmul : (2 * (L : ℝ) + 1) * (2 * δ / γ + 1) ≤ (2 * K * γ + 2) * (2 * δ / γ + 1) :=
      mul_le_mul_of_nonneg_right h2L hfac_nonneg
    have hexpand : (2 * K * γ + 2) * (2 * δ / γ + 1) =
        4 * K * δ + 2 * K * γ + 4 * δ / γ + 2 := by
      field_simp [ne_of_gt hγ]
      ring
    linarith

/-- Substituting `K = s M2^j - 1`, `γ = |γ_j|`, `δ = 1 / (2 r M^j)` yields `|D_j| ≤ VKWeight`. -/
private lemma vk_diff_card_le_weight :
    ∀ (N : ℕ), 1 ≤ N → ∀ (t : ℝ), (N : ℝ) ≤ t →
    ∀ (M : ℕ), 1 ≤ M → ∀ (M2 : ℝ), 1 ≤ M2 → M2 ≤ N →
    ∀ (r s j : ℕ), 2 ≤ r → 2 ≤ s → 1 ≤ j →
    ∀ (z : ℝ), (N : ℝ) ≤ z → z ≤ 2 * (N : ℝ) →
      ((Finset.Icc (-((⌊(s : ℝ) * M2 ^ j - 1⌋₊ : ℤ))) (⌊(s : ℝ) * M2 ^ j - 1⌋₊ : ℤ)).filter
          (fun d : ℤ => VKNearestIntDist ((d : ℝ) * |VKGamma t z j|)
            < 1 / (2 * (r : ℝ) * (M : ℝ) ^ j))).card
        ≤ VKWeight N (M : ℝ) M2 t r s j := by
  intro N hN t ht M hM M2 hM2 hM2N r s j hr hs hj z hz1 hz2
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have htpos : (0 : ℝ) < t := by linarith
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hspos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  have hzpos : (0 : ℝ) < z := by linarith
  have hM2j : (1 : ℝ) ≤ M2 ^ j := one_le_pow₀ hM2
  have hs_real : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  set K : ℝ := (s : ℝ) * M2 ^ j - 1 with hK_def
  have hK_nonneg : 0 ≤ K := by nlinarith
  have hK_le : K ≤ (s : ℝ) * M2 ^ j := by linarith
  unfold VKWeight
  rw [Nat.floor_natCast]
  refine le_min ?_ ?_
  · have hsub : (Finset.Icc (-((⌊K⌋₊ : ℤ))) (⌊K⌋₊ : ℤ)).filter
        (fun d : ℤ => VKNearestIntDist ((d : ℝ) * |VKGamma t z j|)
          < 1 / (2 * (r : ℝ) * (M : ℝ) ^ j)) ⊆
        Finset.Icc (-((⌊K⌋₊ : ℤ))) (⌊K⌋₊ : ℤ) := Finset.filter_subset _ _
    have hcard : (((Finset.Icc (-((⌊K⌋₊ : ℤ))) (⌊K⌋₊ : ℤ)).filter
        (fun d : ℤ => VKNearestIntDist ((d : ℝ) * |VKGamma t z j|)
          < 1 / (2 * (r : ℝ) * (M : ℝ) ^ j))).card : ℝ) ≤ 2 * (⌊K⌋₊ : ℝ) + 1 := by
      calc
        _ ≤ ((Finset.Icc (-((⌊K⌋₊ : ℤ))) (⌊K⌋₊ : ℤ)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
        _ = 2 * (⌊K⌋₊ : ℝ) + 1 := card_Icc_neg_nat ⌊K⌋₊
    have hfl : (⌊K⌋₊ : ℝ) ≤ K := Nat.floor_le hK_nonneg
    linarith
  · set δ : ℝ := 1 / (2 * (r : ℝ) * (M : ℝ) ^ j) with hδ_def
    set γ : ℝ := |VKGamma t z j| with hγ_def
    have hδ_pos : 0 < δ := by rw [hδ_def]; positivity
    have hγ_eq : γ = t / (2 * Real.pi * (j : ℝ) * z ^ j) := by
      rw [hγ_def, VKGamma, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos htpos, abs_of_pos (by positivity : 0 < 2 * Real.pi * (j : ℝ) * z ^ j)]
    have hγ_pos : 0 < γ := by rw [hγ_eq]; positivity
    have hcount := vk_count_small_phase K δ γ hK_nonneg hδ_pos hγ_pos
    have hterm1 : 4 * K * δ ≤ 2 * (s : ℝ) * M2 ^ j / ((r : ℝ) * (M : ℝ) ^ j) := by
      have h1 : 4 * K * δ ≤ 4 * ((s : ℝ) * M2 ^ j) * δ :=
        mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hδ_pos)
      have h2 : 4 * ((s : ℝ) * M2 ^ j) * δ = 2 * (s : ℝ) * M2 ^ j / ((r : ℝ) * (M : ℝ) ^ j) := by
        rw [hδ_def]
        have hrM : (r : ℝ) * (M : ℝ) ^ j ≠ 0 := by positivity
        field_simp [hrM]
        ring
      linarith
    have hNz : (N : ℝ) ^ j ≤ z ^ j := pow_le_pow_left₀ (le_of_lt hNpos) hz1 j
    have hz2N : z ^ j ≤ (2 * (N : ℝ)) ^ j := pow_le_pow_left₀ (le_of_lt hzpos) hz2 j
    have hγ_le : γ ≤ t / (2 * Real.pi * (j : ℝ) * (N : ℝ) ^ j) := by
      rw [hγ_eq]
      refine div_le_div_of_nonneg_left (le_of_lt htpos) (by positivity) ?_
      exact mul_le_mul_of_nonneg_left hNz (by positivity)
    have hterm2 : 2 * K * γ ≤ (s : ℝ) * t * M2 ^ j / (Real.pi * (j : ℝ) * (N : ℝ) ^ j) := by
      have h1 : 2 * K * γ ≤ 2 * ((s : ℝ) * M2 ^ j) * (t / (2 * Real.pi * (j : ℝ) * (N : ℝ) ^ j)) := by
        calc
          2 * K * γ ≤ 2 * ((s : ℝ) * M2 ^ j) * γ :=
              mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hγ_pos)
          _ ≤ 2 * ((s : ℝ) * M2 ^ j) * (t / (2 * Real.pi * (j : ℝ) * (N : ℝ) ^ j)) :=
              mul_le_mul_of_nonneg_left hγ_le (by positivity)
      have h2 : 2 * ((s : ℝ) * M2 ^ j) * (t / (2 * Real.pi * (j : ℝ) * (N : ℝ) ^ j)) =
          (s : ℝ) * t * M2 ^ j / (Real.pi * (j : ℝ) * (N : ℝ) ^ j) := by
        have hden : Real.pi * (j : ℝ) * (N : ℝ) ^ j ≠ 0 := by positivity
        field_simp [hden]
        ring
      linarith
    have hterm3 : 4 * δ / γ ≤
        4 * Real.pi * (j : ℝ) * (2 * (N : ℝ)) ^ j / ((r : ℝ) * t * (M : ℝ) ^ j) := by
      have h3_eq : 4 * δ / γ = 4 * Real.pi * (j : ℝ) * z ^ j / ((r : ℝ) * t * (M : ℝ) ^ j) := by
        rw [hδ_def, hγ_eq]
        have ht0 : t ≠ 0 := ne_of_gt htpos
        have hr0 : (r : ℝ) ≠ 0 := ne_of_gt hrpos
        have hM0 : (M : ℝ) ^ j ≠ 0 := by positivity
        have hpi0 : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
        have hj0 : (j : ℝ) ≠ 0 := ne_of_gt hjpos
        have hz0 : z ^ j ≠ 0 := by positivity
        field_simp [ht0, hr0, hM0, hpi0, hj0, hz0]
        ring
      rw [h3_eq]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hz2N (by positivity)) (by positivity)
    linarith only [hcount, hterm1, hterm2, hterm3]

theorem vk_count_bound : VKCountStatement where
  count_small_phase := vk_count_small_phase
  diff_card_le_weight := vk_diff_card_le_weight

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
