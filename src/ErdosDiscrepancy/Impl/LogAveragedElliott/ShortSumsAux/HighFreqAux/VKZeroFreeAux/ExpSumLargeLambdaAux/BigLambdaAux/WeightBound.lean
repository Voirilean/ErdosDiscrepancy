import ErdosDiscrepancy.Specs.VKBigLambda

/-! # Product bound for Ford Lemma 5.1 weights (`M02D6C2A1CD_WEIGHT`)

Proves `vk_big_weight : VKBigWeightStatement` (Ford, arXiv:1910.08209, (5.10)--(5.11), p. 45).
-/

noncomputable section

open scoped BigOperators
open Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

private lemma vk_weight_nonneg {N M1 M2 t : ℝ} {r s j : ℕ}
    (hN : 0 < N) (hM2 : 0 ≤ M2) (ht : 0 < t) :
    0 ≤ VKWeight N M1 M2 t r s j := by
  unfold VKWeight
  refine le_min ?_ ?_
  · positivity
  · positivity

private lemma vk_weight_single_bound {N : ℕ} {t M1 M2 lam : ℝ} {r s g j : ℕ}
    (hN : 2 ≤ N) (ht : t = (N : ℝ) ^ lam)
    (hM1 : M1 = VKBigM1 N) (hM2 : M2 = VKBigM2 N)
    (hj1 : 1 ≤ j) (hjg : j ≤ g)
    (hs : s ≤ 2 ^ g) (hr : 13 * g ≤ r)
    (hM2_le : M2 ≤ (⌊M1⌋₊ : ℝ)) :
    VKWeight N M1 M2 t r s j ≤
      (2 : ℝ) ^ (2 * g + 2) *
        (M2 ^ (j : ℝ) *
          (N : ℝ) ^ (-(min (min ((j : ℝ) * VKBigMu2) ((j : ℝ) - lam))
            (lam - (j : ℝ) * (1 - VKBigMu1 - VKBigMu2))))) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  have ht0 : 0 < t := by rw [ht]; exact Real.rpow_pos_of_pos hN0 lam
  have hM1_ge1 : 1 ≤ M1 := by
    rw [hM1, VKBigM1, VKBigMu1]
    exact Real.one_le_rpow hN1 (by norm_num)
  have hM1_pos : 0 < M1 := by linarith
  have hM2_ge1 : 1 ≤ M2 := by
    rw [hM2, VKBigM2, VKBigMu2]
    exact Real.one_le_rpow hN1 (by norm_num)
  have hM2_pos : 0 < M2 := by linarith
  have hM_ge1 : (1 : ℝ) ≤ (⌊M1⌋₊ : ℝ) := by
    exact_mod_cast ((Nat.one_le_floor_iff M1).mpr hM1_ge1)
  have hM_pos : (0 : ℝ) < (⌊M1⌋₊ : ℝ) := by linarith
  have hM_half : M1 / 2 ≤ (⌊M1⌋₊ : ℝ) := by
    have hlt : M1 < (⌊M1⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one M1
    linarith
  have hg1 : 1 ≤ g := le_trans hj1 hjg
  have hr_pos : (0 : ℝ) < (r : ℝ) := by
    have : 1 ≤ r := by omega
    exact_mod_cast this
  have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
  have hj_pos : (0 : ℝ) < (j : ℝ) := by linarith
  set e : ℝ :=
    min (min ((j : ℝ) * VKBigMu2) ((j : ℝ) - lam))
      (lam - (j : ℝ) * (1 - VKBigMu1 - VKBigMu2))
  set B : ℝ := M2 ^ (j : ℝ) * (N : ℝ) ^ (-e)
  have hB_eq : B = (N : ℝ) ^ ((j : ℝ) * VKBigMu2 - e) := by
    simp only [B, hM2, VKBigM2]
    rw [← Real.rpow_mul hN0.le, ← Real.rpow_add hN0, mul_comm VKBigMu2 (j : ℝ), sub_eq_add_neg]
  -- Compare each of the 3 canonical quantities with `B`.
  have h1_le_B : 1 ≤ B := by
    rw [hB_eq]
    have he1 : e ≤ (j : ℝ) * VKBigMu2 := le_trans (min_le_left _ _) (min_le_left _ _)
    exact Real.one_le_rpow hN1 (by linarith)
  have hB_pos : 0 < B := by linarith
  have h2_le_B : t * M2 ^ j / (N : ℝ) ^ j ≤ B := by
    have he2 : e ≤ (j : ℝ) - lam := le_trans (min_le_left _ _) (min_le_right _ _)
    have hpow : t * M2 ^ j / (N : ℝ) ^ j = (N : ℝ) ^ (lam + (j : ℝ) * VKBigMu2 - (j : ℝ)) := by
      rw [ht, hM2, VKBigM2, ← Real.rpow_natCast ((N : ℝ) ^ VKBigMu2) j,
        ← Real.rpow_mul hN0.le, ← Real.rpow_natCast (N : ℝ) j,
        ← Real.rpow_add hN0, ← Real.rpow_sub hN0, mul_comm VKBigMu2 (j : ℝ)]
    rw [hpow, hB_eq]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have h3_le_B : (N : ℝ) ^ j / (t * M1 ^ j) ≤ B := by
    have he3 : e ≤ lam - (j : ℝ) * (1 - VKBigMu1 - VKBigMu2) := min_le_right _ _
    have hpow : (N : ℝ) ^ j / (t * M1 ^ j) = (N : ℝ) ^ ((j : ℝ) - lam - (j : ℝ) * VKBigMu1) := by
      rw [ht, hM1, VKBigM1, ← Real.rpow_natCast ((N : ℝ) ^ VKBigMu1) j,
        ← Real.rpow_mul hN0.le, ← Real.rpow_natCast (N : ℝ) j,
        ← Real.rpow_add hN0, ← Real.rpow_sub hN0, mul_comm VKBigMu1 (j : ℝ)]
      ring_nf
    rw [hpow, hB_eq]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  -- Bound `VKWeight` by the second branch of `min`.
  refine le_trans (min_le_right _ _) ?_
  have hs_real : (s : ℝ) ≤ (2 : ℝ) ^ g := by exact_mod_cast hs
  have h2g_le : (2 : ℝ) ^ g ≤ (2 : ℝ) ^ (2 * g) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  -- Term 1: `2 * s * M2^j / (r * M^j) ≤ 2^(2g) * B`
  have hterm1 :
      2 * (s : ℝ) * M2 ^ j / ((r : ℝ) * (⌊M1⌋₊ : ℝ) ^ j) ≤ (2 : ℝ) ^ (2 * g) * B := by
    have hM2_pow : M2 ^ j ≤ (⌊M1⌋₊ : ℝ) ^ j := pow_le_pow_left₀ hM2_pos.le hM2_le j
    have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by
      have : 2 ≤ r := by omega
      exact_mod_cast this
    have h1 : 2 * (s : ℝ) ≤ (r : ℝ) * (2 : ℝ) ^ g := by
      calc 2 * (s : ℝ) ≤ (r : ℝ) * (s : ℝ) :=
            mul_le_mul_of_nonneg_right hr_ge2 (by positivity)
        _ ≤ (r : ℝ) * (2 : ℝ) ^ g :=
            mul_le_mul_of_nonneg_left hs_real hr_pos.le
    have h2 : 2 * (s : ℝ) * M2 ^ j ≤ (r : ℝ) * (2 : ℝ) ^ g * (⌊M1⌋₊ : ℝ) ^ j :=
      mul_le_mul h1 hM2_pow (by positivity) (by positivity)
    have h3 : (2 : ℝ) ^ g ≤ (2 : ℝ) ^ (2 * g) * B := by
      calc (2 : ℝ) ^ g ≤ (2 : ℝ) ^ (2 * g) := h2g_le
        _ = (2 : ℝ) ^ (2 * g) * 1 := (mul_one _).symm
        _ ≤ (2 : ℝ) ^ (2 * g) * B :=
          mul_le_mul_of_nonneg_left h1_le_B (by positivity)
    have h4 : (r : ℝ) * (2 : ℝ) ^ g * (⌊M1⌋₊ : ℝ) ^ j ≤
        (2 : ℝ) ^ (2 * g) * B * ((r : ℝ) * (⌊M1⌋₊ : ℝ) ^ j) := by
      have h4' : (r : ℝ) * (2 : ℝ) ^ g * (⌊M1⌋₊ : ℝ) ^ j ≤
          (r : ℝ) * ((2 : ℝ) ^ (2 * g) * B) * (⌊M1⌋₊ : ℝ) ^ j :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hr_pos.le) (by positivity)
      linarith
    exact (div_le_iff₀ (by positivity)).mpr (le_trans h2 h4)
  -- Term 2: `s * t * M2^j / (π * j * N^j) ≤ 2^(2g) * B`
  have hterm2 :
      (s : ℝ) * t * M2 ^ j / (Real.pi * (j : ℝ) * (N : ℝ) ^ j) ≤ (2 : ℝ) ^ (2 * g) * B := by
    have hpi_j : (1 : ℝ) ≤ Real.pi * (j : ℝ) := by
      have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
      calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
        _ ≤ Real.pi * (j : ℝ) := mul_le_mul hpi hj_ge1 (by norm_num) (by linarith)
    have hstep1 :
        (s : ℝ) * t * M2 ^ j / (Real.pi * (j : ℝ) * (N : ℝ) ^ j) ≤
          (s : ℝ) * (t * M2 ^ j / (N : ℝ) ^ j) := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have hnn : 0 ≤ (s : ℝ) * (t * M2 ^ j) * (N : ℝ) ^ j := by positivity
      calc (s : ℝ) * t * M2 ^ j * (N : ℝ) ^ j
          = ((s : ℝ) * (t * M2 ^ j) * (N : ℝ) ^ j) * 1 := by ring
        _ ≤ ((s : ℝ) * (t * M2 ^ j) * (N : ℝ) ^ j) * (Real.pi * (j : ℝ)) :=
          mul_le_mul_of_nonneg_left hpi_j hnn
        _ = (s : ℝ) * (t * M2 ^ j) * (Real.pi * (j : ℝ) * (N : ℝ) ^ j) := by ring
    calc (s : ℝ) * t * M2 ^ j / (Real.pi * (j : ℝ) * (N : ℝ) ^ j)
        ≤ (s : ℝ) * (t * M2 ^ j / (N : ℝ) ^ j) := hstep1
      _ ≤ (2 : ℝ) ^ (2 * g) * B :=
        mul_le_mul (le_trans hs_real h2g_le) h2_le_B (by positivity) (by positivity)
  -- Term 3: `4 * π * j * (2 * N)^j / (r * t * M^j) ≤ 2^(2g) * B`
  have hterm3 :
      4 * Real.pi * (j : ℝ) * (2 * (N : ℝ)) ^ j / ((r : ℝ) * t * (⌊M1⌋₊ : ℝ) ^ j) ≤
        (2 : ℝ) ^ (2 * g) * B := by
    have h4pi : 4 * Real.pi * (j : ℝ) ≤ (r : ℝ) := by
      have h4pi_le : 4 * Real.pi ≤ 13 := by linarith [Real.pi_lt_d2]
      have hrg : (13 : ℝ) * (g : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      have hjg_r : (j : ℝ) ≤ (g : ℝ) := by exact_mod_cast hjg
      calc 4 * Real.pi * (j : ℝ)
          ≤ 13 * (j : ℝ) := mul_le_mul_of_nonneg_right h4pi_le hj_pos.le
        _ ≤ 13 * (g : ℝ) := mul_le_mul_of_nonneg_left hjg_r (by norm_num)
        _ ≤ (r : ℝ) := hrg
    have hM_pow : (M1 / 2) ^ j ≤ (⌊M1⌋₊ : ℝ) ^ j := pow_le_pow_left₀ (by positivity) hM_half j
    have h2j_le : (2 : ℝ) ^ (2 * j) ≤ (2 : ℝ) ^ (2 * g) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hstep1 :
        4 * Real.pi * (j : ℝ) * (2 * (N : ℝ)) ^ j / ((r : ℝ) * t * (⌊M1⌋₊ : ℝ) ^ j) ≤
          (2 : ℝ) ^ (2 * j) * ((N : ℝ) ^ j / (t * M1 ^ j)) := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have h2N : (2 * (N : ℝ)) ^ j = (2 : ℝ) ^ j * (N : ℝ) ^ j := mul_pow 2 (N : ℝ) j
      have h2j : (2 : ℝ) ^ (2 * j) = (2 : ℝ) ^ j * (2 : ℝ) ^ j := by
        rw [two_mul, pow_add]
      have hM_pow' : M1 ^ j ≤ (2 : ℝ) ^ j * (⌊M1⌋₊ : ℝ) ^ j := by
        have := hM_pow
        rw [div_pow] at this
        exact ((div_le_iff₀ (by positivity)).mp this).trans_eq (mul_comm _ _)
      calc 4 * Real.pi * (j : ℝ) * (2 * (N : ℝ)) ^ j * (t * M1 ^ j)
          = (4 * Real.pi * (j : ℝ)) * ((2 : ℝ) ^ j * (N : ℝ) ^ j * t) * M1 ^ j := by
            rw [h2N]; ring
        _ ≤ (r : ℝ) * ((2 : ℝ) ^ j * (N : ℝ) ^ j * t) * ((2 : ℝ) ^ j * (⌊M1⌋₊ : ℝ) ^ j) := by
            refine mul_le_mul ?_ hM_pow' (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right h4pi (by positivity)
        _ = (2 : ℝ) ^ (2 * j) * (N : ℝ) ^ j * ((r : ℝ) * t * (⌊M1⌋₊ : ℝ) ^ j) := by
            rw [h2j]; ring
    calc 4 * Real.pi * (j : ℝ) * (2 * (N : ℝ)) ^ j / ((r : ℝ) * t * (⌊M1⌋₊ : ℝ) ^ j)
        ≤ (2 : ℝ) ^ (2 * j) * ((N : ℝ) ^ j / (t * M1 ^ j)) := hstep1
      _ ≤ (2 : ℝ) ^ (2 * g) * B :=
        mul_le_mul h2j_le h3_le_B (by positivity) (by positivity)
  -- Term 4: `2 ≤ 2^(2g) * B`
  have hterm4 : (2 : ℝ) ≤ (2 : ℝ) ^ (2 * g) * B := by
    have h2le : (2 : ℝ) ≤ (2 : ℝ) ^ (2 * g) := by
      have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (2 * g) := pow_le_pow_right₀ (by norm_num) (by omega)
      simpa using this
    calc (2 : ℝ) ≤ (2 : ℝ) ^ (2 * g) := h2le
      _ = (2 : ℝ) ^ (2 * g) * 1 := (mul_one _).symm
      _ ≤ (2 : ℝ) ^ (2 * g) * B := mul_le_mul_of_nonneg_left h1_le_B (by positivity)
  -- Combine all 4 terms: `4 * 2^(2g) * B = 2^(2g + 2) * B`.
  have hsum :
      2 * (s : ℝ) * M2 ^ j / ((r : ℝ) * (⌊M1⌋₊ : ℝ) ^ j) +
        (s : ℝ) * t * M2 ^ j / (Real.pi * (j : ℝ) * (N : ℝ) ^ j) +
        4 * Real.pi * (j : ℝ) * (2 * (N : ℝ)) ^ j / ((r : ℝ) * t * (⌊M1⌋₊ : ℝ) ^ j) + 2 ≤
      4 * ((2 : ℝ) ^ (2 * g) * B) := by
    linarith
  have h4eq : 4 * ((2 : ℝ) ^ (2 * g) * B) = (2 : ℝ) ^ (2 * g + 2) * B := by
    rw [pow_add]
    norm_num
    ring
  linarith

theorem vk_big_weight : VKBigWeightStatement where
  weight_prod := by
    intro N t M1 M2 lam r s h g hN ht hM1 hM2 hh hg hh1 hs hr hM2_le
    by_cases hle : h ≤ g
    · have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
      have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
      have ht0 : 0 < t := by rw [ht]; exact Real.rpow_pos_of_pos hN0 lam
      have hM2_pos : 0 < M2 := by
        rw [hM2, VKBigM2, VKBigMu2]
        exact Real.rpow_pos_of_pos hN0 _
      have hprod_le :
          ∏ j ∈ Finset.Icc h g, VKWeight N M1 M2 t r s j ≤
            ∏ j ∈ Finset.Icc h g,
              ((2 : ℝ) ^ (2 * g + 2) *
                (M2 ^ (j : ℝ) *
                  (N : ℝ) ^ (-(min (min ((j : ℝ) * VKBigMu2) ((j : ℝ) - lam))
                    (lam - (j : ℝ) * (1 - VKBigMu1 - VKBigMu2)))))) := by
        refine Finset.prod_le_prod ?_ ?_
        · intro j _
          exact vk_weight_nonneg hN0 hM2_pos.le ht0
        · intro j hj
          rw [Finset.mem_Icc] at hj
          exact vk_weight_single_bound hN ht hM1 hM2 (le_trans hh1 hj.1) hj.2 hs hr hM2_le
      refine le_trans hprod_le ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const, ← pow_mul, Finset.prod_mul_distrib]
      rw [← Real.rpow_sum_of_pos hM2_pos, ← Real.rpow_sum_of_pos hN0, Finset.sum_neg_distrib]
      have hHH :
          ∑ j ∈ Finset.Icc h g,
            min (min ((j : ℝ) * VKBigMu2) ((j : ℝ) - lam))
              (lam - (j : ℝ) * (1 - VKBigMu1 - VKBigMu2)) = VKBigHH lam := by
        rw [VKBigHH, hh, hg]
      rw [hHH, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      refine pow_le_pow_right₀ (by norm_num) ?_
      have hcard : (Finset.Icc h g).card ≤ g := by
        rw [Nat.card_Icc]
        omega
      have hg1 : 1 ≤ g := le_trans hh1 hle
      nlinarith
    · have hemp : Finset.Icc h g = ∅ := Finset.Icc_eq_empty hle
      have hHH : VKBigHH lam = 0 := by
        rw [VKBigHH, ← hh, ← hg, hemp, Finset.sum_empty]
      rw [hemp, Finset.prod_empty, Finset.sum_empty, hHH, neg_zero,
        Real.rpow_zero, Real.rpow_zero, mul_one, mul_one]
      exact one_le_pow₀ (by norm_num)

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
