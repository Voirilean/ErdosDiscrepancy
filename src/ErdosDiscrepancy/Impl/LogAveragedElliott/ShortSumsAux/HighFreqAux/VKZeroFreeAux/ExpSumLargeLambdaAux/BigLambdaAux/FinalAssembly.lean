import ErdosDiscrepancy.Specs.VKBigLambda
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.Lemma51Reduction
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.BigLambdaAux.Params
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.BigLambdaAux.SmoothCard
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.BigLambdaAux.WeightBound
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.BigLambdaAux.ExponentBound
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.BigLambdaAux.PrefactorBound

set_option maxHeartbeats 1600000

noncomputable section

open scoped BigOperators
open Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-! # Ford Lemma 5.2 (`M02D6C2A1CD_FINAL`): Final Assembly

Combines the five child lemmas of `M02D6C2A1CD` (`vk_big_lambda_params`,
`vk_big_smooth_card`, `vk_big_weight`, `vk_big_exponent`, `vk_big_prefactor`)
with Ford Lemma 5.1 (`vk_lemma51_reduction`), Ford Theorem 3
(`vk_vinogradov_integral` and `vk_vinogradov_integral_s_lower_half`), and
Ford Theorem 4 (`vk_smooth_system_bound`) to prove `vk_big_lambda_final`.
-/

private lemma sum_Icc_cast (h g : ℕ) (hhg : h ≤ g) :
    (∑ j ∈ Finset.Icc h g, (j : ℝ)) =
      (((g - h + 1 : ℕ) : ℝ) / 2) * ((h : ℝ) + (g : ℝ)) := by
  induction g with
  | zero =>
    have hh0 : h = 0 := by omega
    subst hh0
    simp
  | succ g ih =>
    by_cases hhg' : h ≤ g
    · rw [Finset.sum_Icc_succ_top (by omega), ih hhg']
      have hsub1 : ((g + 1 - h : ℕ) : ℝ) = ((g - h : ℕ) : ℝ) + 1 := by
        have : g + 1 - h = (g - h) + 1 := by omega
        rw [this]
        push_cast
        ring
      have hsub2 : ((g - h : ℕ) : ℝ) = (g : ℝ) - (h : ℝ) := Nat.cast_sub hhg'
      push_cast
      rw [hsub1, hsub2]
      ring
    · have heq : h = g + 1 := by omega
      subst heq
      simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, zero_add, Nat.cast_one]
      ring

private lemma vk_weight_nonneg {N M1 M2 t : ℝ} {r s j : ℕ}
    (hN : 0 ≤ N) (hM2 : 0 ≤ M2) (ht : 0 ≤ t) :
    0 ≤ VKWeight N M1 M2 t r s j := by
  unfold VKWeight
  apply le_min
  · positivity
  · positivity

theorem vk_big_lambda_final : VKBigFinalStatement := by
  refine ⟨?_⟩
  obtain ⟨ρ, θ, η0, hρ, hθ, hη0_pos, hη0_le, hvino⟩ := vk_vinogradov_integral
  obtain ⟨K, hKpos, hpref⟩ := vk_big_prefactor.prefactor_bound ρ θ hρ hθ
  refine ⟨3 + K, 1000 * (ρ + 1), by positivity, by positivity, ?_⟩
  intro N hN2 t htN hlam hNexp R hNR hR2N u hu0 hu1
  set lam : ℝ := Real.log t / Real.log (N : ℝ) with hlam_def
  set D : ℝ := 1000 * (ρ + 1) with hD_def
  set Efin : ℝ := 1 - 1 / (D * lam ^ 2) with hEfin_def
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hN1_lt : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN1_lt
  have ht_pos : 0 < t := lt_of_lt_of_le hNpos htN
  have ht_eq : t = (N : ℝ) ^ lam := by
    rw [Real.rpow_def_of_pos hNpos, hlam_def, mul_div_cancel₀ _ hlogN_pos.ne', Real.exp_log ht_pos]
  have hD_gt : (1000 : ℝ) < D := by rw [hD_def]; linarith only [hρ]
  have hD_pos : 0 < D := by linarith only [hD_gt]
  have hlam_pos : 0 < lam := by linarith only [hlam]
  have hDlam2_pos : 0 < D * lam ^ 2 := by positivity
  -- Parameter definitions
  set k : ℕ := VKBigK lam with hk_def
  set g : ℕ := VKBigG lam with hg_def
  set h : ℕ := VKBigH lam with hh_def
  set T : ℕ := VKBigT lam with hT_def
  set s : ℕ := VKBigS lam with hs_def
  set η : ℝ := VKBigEta lam with hη_def
  set M1 : ℝ := VKBigM1 N with hM1_def
  set M2 : ℝ := VKBigM2 N with hM2_def
  set B : Finset ℕ := VKBigB N lam with hB_def
  -- Parameter bounds from vk_big_lambda_params
  have hk129 : 129 ≤ k := vk_big_lambda_params.hk129 lam hlam
  have hk_range := vk_big_lambda_params.hk_range lam hlam
  have hg_range := vk_big_lambda_params.hg_range lam hlam
  have hs_range := vk_big_lambda_params.hs_range lam hlam
  have hs_ge : 2 ≤ s := vk_big_lambda_params.hs_ge lam hlam
  have hs_le_two_pow : (s : ℝ) ≤ (2 : ℝ) ^ g := vk_big_lambda_params.hs_le_two_pow lam hlam
  have hs_le_two_pow_nat : s ≤ 2 ^ g := by exact_mod_cast hs_le_two_pow
  have hcc := vk_big_lambda_params.hcc lam hlam
  have hcb := vk_big_lambda_params.hcb lam hlam
  have heta := vk_big_lambda_params.heta lam hlam
  have hD10 : 10 ≤ VKBigD := vk_big_lambda_params.hD
  have hN_params := vk_big_lambda_params.hN N lam hN2 hlam hNexp
  -- Choose r from Ford Theorem 3
  obtain ⟨r, hr_le, hJrk⟩ := hvino k hk129
  have hr_lo : (0.499 : ℝ) * (k : ℝ) ^ 2 ≤ (r : ℝ) :=
    vk_vinogradov_integral_s_lower_half (by omega : 1 ≤ k) hη0_le hJrk
  have hr_lo' : (499 / 1000 : ℝ) * (k : ℝ) ^ 2 ≤ (r : ℝ) := by norm_num at hr_lo ⊢; exact hr_lo
  have hr2 : 2 ≤ r := by
    have hk_r : (129 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk129
    have hr_real : (2 : ℝ) ≤ (r : ℝ) := by nlinarith only [hk_r, hr_lo']
    exact_mod_cast hr_real
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have h13g : 13 * g ≤ r := by
    have h1 : (13 : ℝ) * (g : ℝ) ≤ (r : ℝ) := by
      have hk_lo : (18 / 10 : ℝ) * lam ≤ (k : ℝ) := hk_range.1
      have hg_hi : (g : ℝ) ≤ (4 / 3 : ℝ) * lam + 1 / 2 := hg_range.2
      have hsq : ((18 / 10 : ℝ) * lam) ^ 2 ≤ (k : ℝ) ^ 2 := by
        nlinarith only [hk_lo, hlam_pos]
      nlinarith only [hsq, hr_lo', hg_hi, hlam]
    exact_mod_cast h1
  -- Smooth set B cardinality lower bound and basic properties
  have hM2_pos : 0 < M2 := by linarith only [hN_params.2.2.1]
  have hM2_exp : Real.exp (60 * lam ^ 2) ≤ M2 := by
    have h1 : (Real.exp (300 * lam ^ 2)) ^ (1 / 5 : ℝ) ≤ (N : ℝ) ^ (1 / 5 : ℝ) :=
      Real.rpow_le_rpow (Real.exp_pos _).le hNexp (by norm_num)
    rw [← Real.exp_mul] at h1
    have h2 : 300 * lam ^ 2 * (1 / 5 : ℝ) = 60 * lam ^ 2 := by ring
    rw [h2] at h1
    simpa [hM2_def, VKBigM2, VKBigMu2] using h1
  have hB_card : M2 ^ (4 / 5 : ℝ) ≤ (B.card : ℝ) :=
    vk_big_smooth_card.smooth_card lam M2 hlam hM2_exp
  have hB_card_pos : (0 : ℝ) < (B.card : ℝ) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hM2_pos _) hB_card
  have hB_ne : B.Nonempty := Finset.card_pos.mp (by exact_mod_cast hB_card_pos)
  have hB_mem : ∀ b ∈ B, 1 ≤ b ∧ (b : ℝ) ≤ M2 := by
    intro b hb
    obtain ⟨hb1, hb2, _⟩ := (mem_VKSmoothSet M2 (M2 ^ η) b).mp hb
    exact ⟨hb1, le_trans (by exact_mod_cast hb2) (Nat.floor_le hM2_pos.le)⟩
  -- Apply Ford Lemma 5.1 reduction
  have hred := vk_lemma51_reduction N (by omega) t htN k r s (by omega) hr2 hs_ge h g
    hcc.1 hcc.2.1 hcc.2.2.1 M1 M2 hN_params.1 hN_params.2.1 hN_params.2.2.1 hN_params.2.2.2.1
    B hB_ne hB_mem R hNR hR2N u hu0 hu1
  -- Common product M1 * M2 = N^(9/20)
  have hM1M2 : M1 * M2 = (N : ℝ) ^ (9 / 20 : ℝ) := by
    rw [hM1_def, hM2_def, VKBigM1, VKBigM2, VKBigMu1, VKBigMu2, ← Real.rpow_add hNpos]
    congr 1
    norm_num
  -- Bound Term 1: 2 * M1 * M2 ≤ 2 * N^Efin
  have hTerm1 : 2 * M1 * M2 ≤ 2 * (N : ℝ) ^ Efin := by
    have hDlam2_ge : (2 : ℝ) ≤ D * lam ^ 2 := by nlinarith only [hD_gt, hlam]
    have hinv_le : 1 / (D * lam ^ 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hDlam2_pos (by norm_num)]
      linarith only [hDlam2_ge]
    have hexp : (9 / 20 : ℝ) ≤ Efin := by rw [hEfin_def]; linarith only [hinv_le]
    have hpow : (N : ℝ) ^ (9 / 20 : ℝ) ≤ (N : ℝ) ^ Efin :=
      Real.rpow_le_rpow_of_exponent_le hN1 hexp
    calc
      2 * M1 * M2 = 2 * (M1 * M2) := by ring
      _ = 2 * (N : ℝ) ^ (9 / 20 : ℝ) := by rw [hM1M2]
      _ ≤ 2 * (N : ℝ) ^ Efin := by linarith only [hpow]
  -- Bound Term 2: t * (M1 * M2)^(k+1) / (k * N^k) ≤ N^Efin
  have hTerm2 : t * (M1 * M2) ^ (k + 1) / ((k : ℝ) * (N : ℝ) ^ k) ≤ (N : ℝ) ^ Efin := by
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have hNk_pos : (0 : ℝ) < (N : ℝ) ^ k := pow_pos hNpos k
    have hnum_nonneg : 0 ≤ t * (M1 * M2) ^ (k + 1) := by
      rw [hM1M2]
      positivity
    have hdiv_le :
        t * (M1 * M2) ^ (k + 1) / ((k : ℝ) * (N : ℝ) ^ k) ≤
          t * (M1 * M2) ^ (k + 1) / (N : ℝ) ^ k :=
      div_le_div_of_nonneg_left hnum_nonneg hNk_pos (le_mul_of_one_le_left hNk_pos.le hk_ge1)
    have hrhs_eq :
        t * (M1 * M2) ^ (k + 1) / (N : ℝ) ^ k =
          (N : ℝ) ^ (lam + (9 / 20 : ℝ) * ((k : ℝ) + 1) - (k : ℝ)) := by
      rw [ht_eq, hM1M2, ← Real.rpow_natCast ((N : ℝ) ^ (9 / 20 : ℝ)) (k + 1),
        ← Real.rpow_mul hNpos.le, ← Real.rpow_add hNpos,
        ← Real.rpow_natCast (N : ℝ) k, ← Real.rpow_sub hNpos]
      congr 1
      push_cast
      ring
    -- Use k = ⌊lam / (11/20) + 0.000003⌋₊, so lam / (11/20) + 0.000003 < k + 1
    have hk_floor_lt : lam / (11 / 20 : ℝ) + 0.000003 < (k : ℝ) + 1 := by
      have harg : lam / (1 - VKBigMu1 - VKBigMu2) + 0.000003 = lam / (11 / 20 : ℝ) + 0.000003 := by
        rw [VKBigMu1, VKBigMu2]
        norm_num
      rw [← harg, hk_def, VKBigK]
      exact Nat.lt_floor_add_one _
    have hexp_lt : lam + (9 / 20 : ℝ) * ((k : ℝ) + 1) - (k : ℝ) ≤ Efin := by
      have h1 : lam + (11 / 20 : ℝ) * 0.000003 < (11 / 20 : ℝ) * ((k : ℝ) + 1) := by
        have hmul := mul_lt_mul_of_pos_left hk_floor_lt (show (0 : ℝ) < 11 / 20 by norm_num)
        linarith only [hmul]
      have h2 : 1 / (D * lam ^ 2) ≤ (11 / 20 : ℝ) * 0.000003 := by
        have hDlam2_big : (20000000 / 33 : ℝ) ≤ D * lam ^ 2 := by nlinarith only [hD_gt, hlam]
        rw [div_le_iff₀ hDlam2_pos]
        linarith only [hDlam2_big]
      rw [hEfin_def]
      linarith only [h1, h2]
    calc
      t * (M1 * M2) ^ (k + 1) / ((k : ℝ) * (N : ℝ) ^ k)
          ≤ t * (M1 * M2) ^ (k + 1) / (N : ℝ) ^ k := hdiv_le
      _ = (N : ℝ) ^ (lam + (9 / 20 : ℝ) * ((k : ℝ) + 1) - (k : ℝ)) := hrhs_eq
      _ ≤ (N : ℝ) ^ Efin := Real.rpow_le_rpow_of_exponent_le hN1 hexp_lt
  -- Bound Term 3 (main term)
  have hTerm3 :
      (N : ℝ) * (M2 / (B.card : ℝ)) ^ ((1 : ℝ) / (r : ℝ)) *
        ((5 * (r : ℝ)) ^ k * M2 ^ (-(2 * s : ℤ)) *
          ((⌊M1⌋₊ : ℝ) ^ (-(2 * r : ℤ) + ((k * (k + 1) / 2 : ℕ) : ℤ))) *
          (VKCompleteCount r k ⌊M1⌋₊ : ℝ) * (VKIncompleteCount s g h B : ℝ) *
          ∏ j ∈ Finset.Icc h g, VKWeight N M1 M2 t r s j) ^
            ((1 : ℝ) / (2 * (r : ℝ) * (s : ℝ))) ≤
        K * (N : ℝ) ^ Efin := by
    -- Step 3a: (M2 / |B|)^(1/r) ≤ N^(1/(25r))
    have hB_ratio : (M2 / (B.card : ℝ)) ^ ((1 : ℝ) / (r : ℝ)) ≤ (N : ℝ) ^ (1 / (25 * (r : ℝ))) := by
      have h1 : M2 / (B.card : ℝ) ≤ M2 / M2 ^ (4 / 5 : ℝ) :=
        div_le_div_of_nonneg_left hM2_pos.le (Real.rpow_pos_of_pos hM2_pos _) hB_card
      have h2 : M2 / M2 ^ (4 / 5 : ℝ) = (N : ℝ) ^ (1 / 25 : ℝ) := by
        conv_lhs => arg 1; rw [← Real.rpow_one M2]
        rw [← Real.rpow_sub hM2_pos, hM2_def, VKBigM2, VKBigMu2, ← Real.rpow_mul hNpos.le]
        congr 1
        norm_num
      have h3 : M2 / (B.card : ℝ) ≤ (N : ℝ) ^ (1 / 25 : ℝ) := h2 ▸ h1
      calc
        (M2 / (B.card : ℝ)) ^ ((1 : ℝ) / (r : ℝ))
            ≤ ((N : ℝ) ^ (1 / 25 : ℝ)) ^ ((1 : ℝ) / (r : ℝ)) :=
          Real.rpow_le_rpow (by positivity) h3 (by positivity)
        _ = (N : ℝ) ^ (1 / (25 * (r : ℝ))) := by
          rw [← Real.rpow_mul hNpos.le]
          congr 1
          ring
    -- Step 3b: Complete count factor (Ford Theorem 3)
    have hfloorM1_ge1_nat : 1 ≤ ⌊M1⌋₊ := by exact_mod_cast hN_params.2.2.2.2.1
    have hfloorM1_pos : (0 : ℝ) < (⌊M1⌋₊ : ℝ) := by linarith only [hN_params.2.2.2.2.1]
    have hfloorM1_le : (⌊M1⌋₊ : ℝ) ≤ M1 := Nat.floor_le (by linarith only [hN_params.1])
    have hkk_div : (((k * (k + 1) / 2 : ℕ) : ℤ) : ℝ) = (k : ℝ) * ((k : ℝ) + 1) / 2 := by
      rw [Int.cast_natCast]
      have hdvd : 2 ∣ k * (k + 1) := by
        rcases Nat.even_mul_succ_self k with ⟨m, hm⟩
        exact ⟨m, by omega⟩
      have hcast : ((k * (k + 1) / 2 : ℕ) : ℝ) * 2 = ((k * (k + 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      push_cast at hcast
      linarith only [hcast]
    have hComplete_factor :
        ((⌊M1⌋₊ : ℝ) ^ (-(2 * r : ℤ) + ((k * (k + 1) / 2 : ℕ) : ℤ))) *
          (VKCompleteCount r k ⌊M1⌋₊ : ℝ) ≤
          (k : ℝ) ^ (θ * (k : ℝ) ^ 3) * (N : ℝ) ^ ((1 / 4 : ℝ) * η0 * (k : ℝ) ^ 2) := by
      have hJ := hJrk ⌊M1⌋₊ hfloorM1_ge1_nat
      have hzpow_nonneg : 0 ≤ (⌊M1⌋₊ : ℝ) ^ (-(2 * r : ℤ) + ((k * (k + 1) / 2 : ℕ) : ℤ)) :=
        zpow_nonneg hfloorM1_pos.le _
      have hmul := mul_le_mul_of_nonneg_left hJ hzpow_nonneg
      have hcomb :
          (⌊M1⌋₊ : ℝ) ^ (-(2 * r : ℤ) + ((k * (k + 1) / 2 : ℕ) : ℤ)) *
            ((k : ℝ) ^ (θ * (k : ℝ) ^ 3) *
              (⌊M1⌋₊ : ℝ) ^ (2 * (r : ℝ) - (k : ℝ) * ((k : ℝ) + 1) / 2 + η0 * (k : ℝ) ^ 2)) =
          (k : ℝ) ^ (θ * (k : ℝ) ^ 3) * (⌊M1⌋₊ : ℝ) ^ (η0 * (k : ℝ) ^ 2) := by
        rw [← mul_assoc, mul_comm ((⌊M1⌋₊ : ℝ) ^ _) ((k : ℝ) ^ _), mul_assoc,
          ← Real.rpow_intCast (⌊M1⌋₊ : ℝ) _, ← Real.rpow_add hfloorM1_pos]
        congr 2
        rw [Int.cast_add, hkk_div]
        push_cast
        ring
      have hpow_le : (⌊M1⌋₊ : ℝ) ^ (η0 * (k : ℝ) ^ 2) ≤ (N : ℝ) ^ ((1 / 4 : ℝ) * η0 * (k : ℝ) ^ 2) := by
        calc
          (⌊M1⌋₊ : ℝ) ^ (η0 * (k : ℝ) ^ 2) ≤ M1 ^ (η0 * (k : ℝ) ^ 2) :=
            Real.rpow_le_rpow hfloorM1_pos.le hfloorM1_le (by positivity)
          _ = ((N : ℝ) ^ (1 / 4 : ℝ)) ^ (η0 * (k : ℝ) ^ 2) := by rw [hM1_def, VKBigM1, VKBigMu1]
          _ = (N : ℝ) ^ ((1 / 4 : ℝ) * η0 * (k : ℝ) ^ 2) := by
            rw [← Real.rpow_mul hNpos.le]
            congr 1
            ring
      have hkpow_nonneg : 0 ≤ (k : ℝ) ^ (θ * (k : ℝ) ^ 3) := by positivity
      calc
        ((⌊M1⌋₊ : ℝ) ^ (-(2 * r : ℤ) + ((k * (k + 1) / 2 : ℕ) : ℤ))) *
            (VKCompleteCount r k ⌊M1⌋₊ : ℝ)
            ≤ (k : ℝ) ^ (θ * (k : ℝ) ^ 3) * (⌊M1⌋₊ : ℝ) ^ (η0 * (k : ℝ) ^ 2) := hcomb ▸ hmul
        _ ≤ (k : ℝ) ^ (θ * (k : ℝ) ^ 3) * (N : ℝ) ^ ((1 / 4 : ℝ) * η0 * (k : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hpow_le hkpow_nonneg
    -- Step 3c: Incomplete count (Ford Theorem 4) + Weight product
    have hIncomp :
        (VKIncompleteCount s g h B : ℝ) ≤
          Real.exp (VKBigLogC2 lam) *
            M2 ^ (2 * (s : ℝ) - ((T : ℝ) / 2) * ((h : ℝ) + (g : ℝ)) + VKBigE2 lam) := by
      have h4 := vk_smooth_system_bound g h T s
        hcb.1 hcb.2.1 hcb.2.2.1 hcb.2.2.2.1 hcb.2.2.2.2.1 hcb.2.2.2.2.2.1 hcb.2.2.2.2.2.2
        VKBigD η M2 hD10 hN_params.2.2.2.2.2.2.2 heta.2.1 heta.2.2.1 heta.2.2.2.1
        (by norm_num at heta ⊢; exact heta.2.2.2.2)
      have hexp_eq :
          2 * (s : ℝ) - ((T : ℝ) / 2) * ((h : ℝ) + (g : ℝ)) +
            (T : ℝ) * ((T : ℝ) - 1) / 2 + η * (s : ℝ) ^ 2 / (2 * (T : ℝ)) +
            (h : ℝ) * (T : ℝ) * Real.exp (-(s : ℝ) / ((h : ℝ) * (T : ℝ))) =
          2 * (s : ℝ) - ((T : ℝ) / 2) * ((h : ℝ) + (g : ℝ)) + VKBigE2 lam := by
        rw [VKBigE2, ← hh_def, ← hT_def, ← hs_def, ← hη_def]
        ring
      have hlog_eq :
          (s : ℝ) ^ 2 / (T : ℝ) +
            10.5 * (T : ℝ) * (Real.log (g : ℝ)) ^ 2 / (VKBigD * (g : ℝ) * η ^ 2) -
            (s : ℝ) * ((1 / η + (h : ℝ)) * (1 - 1 / (h : ℝ)) ^ ((s : ℝ) / (T : ℝ)) - (h : ℝ)) *
              Real.log (1 / (10 * η)) =
          VKBigLogC2 lam := by
        rw [VKBigLogC2, ← hg_def, ← hh_def, ← hT_def, ← hs_def, ← hη_def]
      rw [hexp_eq, hlog_eq] at h4
      simpa [hB_def, VKBigB, ← hM2_def, ← hη_def] using h4
    have hWeight :
        ∏ j ∈ Finset.Icc h g, VKWeight N M1 M2 t r s j ≤
          (2 : ℝ) ^ (4 * g ^ 2) *
            M2 ^ (((T : ℝ) / 2) * ((h : ℝ) + (g : ℝ))) *
            (N : ℝ) ^ (-(VKBigHH lam)) := by
      have hw := vk_big_weight.weight_prod N t M1 M2 lam r s h g hN2 ht_eq rfl rfl rfl rfl
        hcc.1 hs_le_two_pow_nat h13g hN_params.2.2.2.2.2.1
      have hsum : (∑ j ∈ Finset.Icc h g, (j : ℝ)) = ((T : ℝ) / 2) * ((h : ℝ) + (g : ℝ)) := by
        rw [sum_Icc_cast h g hcc.2.1, hT_def, VKBigT, ← hg_def, ← hh_def]
      rw [hsum] at hw
      exact hw
    have hWeight_nonneg : 0 ≤ ∏ j ∈ Finset.Icc h g, VKWeight N M1 M2 t r s j :=
      Finset.prod_nonneg (fun j _ => vk_weight_nonneg hNpos.le hM2_pos.le ht_pos.le)
    have hIncomp_weight :
        M2 ^ (-(2 * s : ℤ)) * (VKIncompleteCount s g h B : ℝ) *
          (∏ j ∈ Finset.Icc h g, VKWeight N M1 M2 t r s j) ≤
          Real.exp (VKBigLogC2 lam) * (2 : ℝ) ^ (4 * g ^ 2) *
            (N : ℝ) ^ ((1 / 5 : ℝ) * VKBigE2 lam - VKBigHH lam) := by
      have hprod :
          (VKIncompleteCount s g h B : ℝ) * (∏ j ∈ Finset.Icc h g, VKWeight N M1 M2 t r s j) ≤
            (Real.exp (VKBigLogC2 lam) *
              M2 ^ (2 * (s : ℝ) - ((T : ℝ) / 2) * ((h : ℝ) + (g : ℝ)) + VKBigE2 lam)) *
            ((2 : ℝ) ^ (4 * g ^ 2) *
              M2 ^ (((T : ℝ) / 2) * ((h : ℝ) + (g : ℝ))) *
              (N : ℝ) ^ (-(VKBigHH lam))) :=
        mul_le_mul hIncomp hWeight hWeight_nonneg (by positivity)
      have hmul := mul_le_mul_of_nonneg_left hprod (zpow_nonneg hM2_pos.le (-(2 * s : ℤ)))
      have hM2_cancel :
          M2 ^ (-(2 * s : ℤ)) *
            ((Real.exp (VKBigLogC2 lam) *
                M2 ^ (2 * (s : ℝ) - ((T : ℝ) / 2) * ((h : ℝ) + (g : ℝ)) + VKBigE2 lam)) *
              ((2 : ℝ) ^ (4 * g ^ 2) *
                M2 ^ (((T : ℝ) / 2) * ((h : ℝ) + (g : ℝ))) *
                (N : ℝ) ^ (-(VKBigHH lam)))) =
          Real.exp (VKBigLogC2 lam) * (2 : ℝ) ^ (4 * g ^ 2) *
            (N : ℝ) ^ ((1 / 5 : ℝ) * VKBigE2 lam - VKBigHH lam) := by
        have hM2_pow :
            M2 ^ (-(2 * s : ℤ)) *
              M2 ^ (2 * (s : ℝ) - ((T : ℝ) / 2) * ((h : ℝ) + (g : ℝ)) + VKBigE2 lam) *
              M2 ^ (((T : ℝ) / 2) * ((h : ℝ) + (g : ℝ))) =
            (N : ℝ) ^ ((1 / 5 : ℝ) * VKBigE2 lam) := by
          rw [← Real.rpow_intCast M2 _, ← Real.rpow_add hM2_pos, ← Real.rpow_add hM2_pos]
          have hexp :
              ((-(2 * s : ℤ) : ℤ) : ℝ) +
                (2 * (s : ℝ) - ((T : ℝ) / 2) * ((h : ℝ) + (g : ℝ)) + VKBigE2 lam) +
                ((T : ℝ) / 2) * ((h : ℝ) + (g : ℝ)) =
              VKBigE2 lam := by
            push_cast
            ring
          rw [hexp, hM2_def, VKBigM2, VKBigMu2, ← Real.rpow_mul hNpos.le]
        have hN_combine :
            (N : ℝ) ^ ((1 / 5 : ℝ) * VKBigE2 lam) * (N : ℝ) ^ (-(VKBigHH lam)) =
              (N : ℝ) ^ ((1 / 5 : ℝ) * VKBigE2 lam - VKBigHH lam) := by
          rw [← Real.rpow_add hNpos, sub_eq_add_neg]
        calc
          M2 ^ (-(2 * s : ℤ)) *
              ((Real.exp (VKBigLogC2 lam) *
                  M2 ^ (2 * (s : ℝ) - ((T : ℝ) / 2) * ((h : ℝ) + (g : ℝ)) + VKBigE2 lam)) *
                ((2 : ℝ) ^ (4 * g ^ 2) *
                  M2 ^ (((T : ℝ) / 2) * ((h : ℝ) + (g : ℝ))) *
                  (N : ℝ) ^ (-(VKBigHH lam))))
              = Real.exp (VKBigLogC2 lam) * (2 : ℝ) ^ (4 * g ^ 2) *
                  ((M2 ^ (-(2 * s : ℤ)) *
                    M2 ^ (2 * (s : ℝ) - ((T : ℝ) / 2) * ((h : ℝ) + (g : ℝ)) + VKBigE2 lam) *
                    M2 ^ (((T : ℝ) / 2) * ((h : ℝ) + (g : ℝ)))) *
                    (N : ℝ) ^ (-(VKBigHH lam))) := by ring
          _ = Real.exp (VKBigLogC2 lam) * (2 : ℝ) ^ (4 * g ^ 2) *
                (N : ℝ) ^ ((1 / 5 : ℝ) * VKBigE2 lam - VKBigHH lam) := by
            rw [hM2_pow, hN_combine]
      calc
        M2 ^ (-(2 * s : ℤ)) * (VKIncompleteCount s g h B : ℝ) *
            (∏ j ∈ Finset.Icc h g, VKWeight N M1 M2 t r s j)
            = M2 ^ (-(2 * s : ℤ)) *
                ((VKIncompleteCount s g h B : ℝ) *
                  (∏ j ∈ Finset.Icc h g, VKWeight N M1 M2 t r s j)) := by ring
        _ ≤ Real.exp (VKBigLogC2 lam) * (2 : ℝ) ^ (4 * g ^ 2) *
              (N : ℝ) ^ ((1 / 5 : ℝ) * VKBigE2 lam - VKBigHH lam) := hM2_cancel ▸ hmul
    -- Step 3d: Assemble the inner product
    set Ppref : ℝ :=
      (5 * (r : ℝ)) ^ k * (k : ℝ) ^ (θ * (k : ℝ) ^ 3) *
        Real.exp (VKBigLogC2 lam) * (2 : ℝ) ^ (4 * g ^ 2) with hPpref_def
    set Einner : ℝ :=
      (1 / 4 : ℝ) * η0 * (k : ℝ) ^ 2 + (1 / 5 : ℝ) * VKBigE2 lam - VKBigHH lam with hEinner_def
    have hPpref_nonneg : 0 ≤ Ppref := by positivity
    have hInner_nonneg :
        0 ≤ (5 * (r : ℝ)) ^ k * M2 ^ (-(2 * s : ℤ)) *
          ((⌊M1⌋₊ : ℝ) ^ (-(2 * r : ℤ) + ((k * (k + 1) / 2 : ℕ) : ℤ))) *
          (VKCompleteCount r k ⌊M1⌋₊ : ℝ) * (VKIncompleteCount s g h B : ℝ) *
          ∏ j ∈ Finset.Icc h g, VKWeight N M1 M2 t r s j := by
      have hz1 : 0 ≤ M2 ^ (-(2 * s : ℤ)) := zpow_nonneg hM2_pos.le _
      have hz2 : 0 ≤ (⌊M1⌋₊ : ℝ) ^ (-(2 * r : ℤ) + ((k * (k + 1) / 2 : ℕ) : ℤ)) :=
        zpow_nonneg hfloorM1_pos.le _
      positivity
    have hInner_le :
        (5 * (r : ℝ)) ^ k * M2 ^ (-(2 * s : ℤ)) *
          ((⌊M1⌋₊ : ℝ) ^ (-(2 * r : ℤ) + ((k * (k + 1) / 2 : ℕ) : ℤ))) *
          (VKCompleteCount r k ⌊M1⌋₊ : ℝ) * (VKIncompleteCount s g h B : ℝ) *
          ∏ j ∈ Finset.Icc h g, VKWeight N M1 M2 t r s j ≤
        Ppref * (N : ℝ) ^ Einner := by
      have hrearr :
          (5 * (r : ℝ)) ^ k * M2 ^ (-(2 * s : ℤ)) *
            ((⌊M1⌋₊ : ℝ) ^ (-(2 * r : ℤ) + ((k * (k + 1) / 2 : ℕ) : ℤ))) *
            (VKCompleteCount r k ⌊M1⌋₊ : ℝ) * (VKIncompleteCount s g h B : ℝ) *
            (∏ j ∈ Finset.Icc h g, VKWeight N M1 M2 t r s j) =
          (5 * (r : ℝ)) ^ k *
            ((((⌊M1⌋₊ : ℝ) ^ (-(2 * r : ℤ) + ((k * (k + 1) / 2 : ℕ) : ℤ))) *
              (VKCompleteCount r k ⌊M1⌋₊ : ℝ)) *
            (M2 ^ (-(2 * s : ℤ)) * (VKIncompleteCount s g h B : ℝ) *
              (∏ j ∈ Finset.Icc h g, VKWeight N M1 M2 t r s j))) := by ring
      rw [hrearr]
      have hB_nonneg : 0 ≤ M2 ^ (-(2 * s : ℤ)) * (VKIncompleteCount s g h B : ℝ) *
          (∏ j ∈ Finset.Icc h g, VKWeight N M1 M2 t r s j) := by
        have := zpow_nonneg hM2_pos.le (-(2 * s : ℤ))
        positivity
      have hprod1 :
          (((⌊M1⌋₊ : ℝ) ^ (-(2 * r : ℤ) + ((k * (k + 1) / 2 : ℕ) : ℤ))) *
              (VKCompleteCount r k ⌊M1⌋₊ : ℝ)) *
            (M2 ^ (-(2 * s : ℤ)) * (VKIncompleteCount s g h B : ℝ) *
              (∏ j ∈ Finset.Icc h g, VKWeight N M1 M2 t r s j)) ≤
          ((k : ℝ) ^ (θ * (k : ℝ) ^ 3) * (N : ℝ) ^ ((1 / 4 : ℝ) * η0 * (k : ℝ) ^ 2)) *
            (Real.exp (VKBigLogC2 lam) * (2 : ℝ) ^ (4 * g ^ 2) *
              (N : ℝ) ^ ((1 / 5 : ℝ) * VKBigE2 lam - VKBigHH lam)) :=
        mul_le_mul hComplete_factor hIncomp_weight hB_nonneg (by positivity)
      have hprod2 := mul_le_mul_of_nonneg_left hprod1 (show 0 ≤ (5 * (r : ℝ)) ^ k by positivity)
      have hN_add :
          (N : ℝ) ^ ((1 / 4 : ℝ) * η0 * (k : ℝ) ^ 2) *
            (N : ℝ) ^ ((1 / 5 : ℝ) * VKBigE2 lam - VKBigHH lam) =
          (N : ℝ) ^ Einner := by
        rw [← Real.rpow_add hNpos, hEinner_def]
        congr 1
        ring
      have hrhs :
          (5 * (r : ℝ)) ^ k *
            (((k : ℝ) ^ (θ * (k : ℝ) ^ 3) * (N : ℝ) ^ ((1 / 4 : ℝ) * η0 * (k : ℝ) ^ 2)) *
              (Real.exp (VKBigLogC2 lam) * (2 : ℝ) ^ (4 * g ^ 2) *
                (N : ℝ) ^ ((1 / 5 : ℝ) * VKBigE2 lam - VKBigHH lam))) =
          Ppref * (N : ℝ) ^ Einner := by
        rw [hPpref_def]
        calc
          (5 * (r : ℝ)) ^ k *
              (((k : ℝ) ^ (θ * (k : ℝ) ^ 3) * (N : ℝ) ^ ((1 / 4 : ℝ) * η0 * (k : ℝ) ^ 2)) *
                (Real.exp (VKBigLogC2 lam) * (2 : ℝ) ^ (4 * g ^ 2) *
                  (N : ℝ) ^ ((1 / 5 : ℝ) * VKBigE2 lam - VKBigHH lam)))
              = ((5 * (r : ℝ)) ^ k * (k : ℝ) ^ (θ * (k : ℝ) ^ 3) *
                  Real.exp (VKBigLogC2 lam) * (2 : ℝ) ^ (4 * g ^ 2)) *
                ((N : ℝ) ^ ((1 / 4 : ℝ) * η0 * (k : ℝ) ^ 2) *
                  (N : ℝ) ^ ((1 / 5 : ℝ) * VKBigE2 lam - VKBigHH lam)) := by ring
          _ = _ := by rw [hN_add]
      exact hrhs ▸ hprod2
    -- Step 3e: Raise to 1/(2rs) and apply prefactor bound
    have hInner_rpow :
        ((5 * (r : ℝ)) ^ k * M2 ^ (-(2 * s : ℤ)) *
          ((⌊M1⌋₊ : ℝ) ^ (-(2 * r : ℤ) + ((k * (k + 1) / 2 : ℕ) : ℤ))) *
          (VKCompleteCount r k ⌊M1⌋₊ : ℝ) * (VKIncompleteCount s g h B : ℝ) *
          ∏ j ∈ Finset.Icc h g, VKWeight N M1 M2 t r s j) ^
            ((1 : ℝ) / (2 * (r : ℝ) * (s : ℝ))) ≤
        K * (N : ℝ) ^ (Einner / (2 * (r : ℝ) * (s : ℝ))) := by
      have he_nonneg : 0 ≤ (1 : ℝ) / (2 * (r : ℝ) * (s : ℝ)) := by positivity
      have h1 := Real.rpow_le_rpow hInner_nonneg hInner_le he_nonneg
      rw [Real.mul_rpow hPpref_nonneg (Real.rpow_nonneg hNpos.le _),
        ← Real.rpow_mul hNpos.le] at h1
      have hPpref_le : Ppref ^ ((1 : ℝ) / (2 * (r : ℝ) * (s : ℝ))) ≤ K := by
        simpa [hPpref_def, ← hk_def, ← hg_def, ← hs_def] using
          hpref lam r s hlam rfl hr_le hr_lo'
      have hexp_eq : Einner * (1 / (2 * (r : ℝ) * (s : ℝ))) = Einner / (2 * (r : ℝ) * (s : ℝ)) := by
        ring
      rw [hexp_eq] at h1
      have hmul := mul_le_mul_of_nonneg_right hPpref_le
        (Real.rpow_nonneg hNpos.le (Einner / (2 * (r : ℝ) * (s : ℝ))))
      exact h1.trans hmul
    -- Step 3f: Combine all N-exponents and apply vk_big_exponent.net_lower
    have hExp_total :
        1 + 1 / (25 * (r : ℝ)) + Einner / (2 * (r : ℝ) * (s : ℝ)) ≤ Efin := by
      have hnet := vk_big_exponent.net_lower lam η0 hlam hη0_pos hη0_le
      have h2rs_pos : 0 < 2 * (r : ℝ) * (s : ℝ) := by positivity
      have hnum_le :
          (2 / 25 : ℝ) * (s : ℝ) + Einner ≤ -((1 / 2000 : ℝ) * lam ^ 2) := by
        rw [hEinner_def, hk_def, hs_def]
        linarith only [hnet]
      have hfrac_eq :
          1 / (25 * (r : ℝ)) + Einner / (2 * (r : ℝ) * (s : ℝ)) =
            ((2 / 25 : ℝ) * (s : ℝ) + Einner) / (2 * (r : ℝ) * (s : ℝ)) := by
        field_simp [hr_pos.ne', hs_pos.ne']
        ring
      have h2rs_le : 2 * (r : ℝ) * (s : ℝ) ≤ (1 / 2 : ℝ) * (ρ + 1) * lam ^ 4 := by
        have hk_hi : (k : ℝ) ≤ (182 / 100 : ℝ) * lam := hk_range.2
        have hk2_hi : (k : ℝ) ^ 2 ≤ ((182 / 100 : ℝ) * lam) ^ 2 := by
          have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          nlinarith only [hk_hi, hk_nn, hlam_pos]
        have hr_hi : (r : ℝ) ≤ ρ * ((182 / 100 : ℝ) * lam) ^ 2 :=
          hr_le.trans (mul_le_mul_of_nonneg_left hk2_hi hρ.le)
        have hs_hi : (s : ℝ) ≤ (556 / 10000 : ℝ) * lam ^ 2 := hs_range.2
        have hrs_hi : (r : ℝ) * (s : ℝ) ≤
            (ρ * ((182 / 100 : ℝ) * lam) ^ 2) * ((556 / 10000 : ℝ) * lam ^ 2) :=
          mul_le_mul hr_hi hs_hi hs_pos.le (by positivity)
        have hlam4_pos : 0 < lam ^ 4 := by positivity
        nlinarith only [hrs_hi, hlam4_pos, hρ]
      have hquot_le :
          1 / (D * lam ^ 2) ≤ ((1 / 2000 : ℝ) * lam ^ 2) / (2 * (r : ℝ) * (s : ℝ)) := by
        rw [div_le_div_iff₀ hDlam2_pos h2rs_pos, hD_def]
        linarith only [h2rs_le]
      have hstep1 :
          ((2 / 25 : ℝ) * (s : ℝ) + Einner) / (2 * (r : ℝ) * (s : ℝ)) ≤
            (-((1 / 2000 : ℝ) * lam ^ 2)) / (2 * (r : ℝ) * (s : ℝ)) :=
        div_le_div_of_nonneg_right hnum_le h2rs_pos.le
      have hneg :
          (-((1 / 2000 : ℝ) * lam ^ 2)) / (2 * (r : ℝ) * (s : ℝ)) =
            -(((1 / 2000 : ℝ) * lam ^ 2) / (2 * (r : ℝ) * (s : ℝ))) :=
        neg_div _ _
      rw [add_assoc, hfrac_eq, hEfin_def]
      linarith only [hstep1, hneg, hquot_le]
    -- Multiply (N) * (M2/|B|)^(1/r) * Inner^(1/(2rs))
    have hTerm3_step1 :
        (N : ℝ) * (M2 / (B.card : ℝ)) ^ ((1 : ℝ) / (r : ℝ)) *
          ((5 * (r : ℝ)) ^ k * M2 ^ (-(2 * s : ℤ)) *
            ((⌊M1⌋₊ : ℝ) ^ (-(2 * r : ℤ) + ((k * (k + 1) / 2 : ℕ) : ℤ))) *
            (VKCompleteCount r k ⌊M1⌋₊ : ℝ) * (VKIncompleteCount s g h B : ℝ) *
            ∏ j ∈ Finset.Icc h g, VKWeight N M1 M2 t r s j) ^
              ((1 : ℝ) / (2 * (r : ℝ) * (s : ℝ))) ≤
        (N : ℝ) * (N : ℝ) ^ (1 / (25 * (r : ℝ))) *
          (K * (N : ℝ) ^ (Einner / (2 * (r : ℝ) * (s : ℝ)))) := by
      have h1 :
          (N : ℝ) * (M2 / (B.card : ℝ)) ^ ((1 : ℝ) / (r : ℝ)) ≤
            (N : ℝ) * (N : ℝ) ^ (1 / (25 * (r : ℝ))) :=
        mul_le_mul_of_nonneg_left hB_ratio hNpos.le
      exact mul_le_mul h1 hInner_rpow (Real.rpow_nonneg hInner_nonneg _) (by positivity)
    have hTerm3_eq :
        (N : ℝ) * (N : ℝ) ^ (1 / (25 * (r : ℝ))) *
          (K * (N : ℝ) ^ (Einner / (2 * (r : ℝ) * (s : ℝ)))) =
        K * (N : ℝ) ^ (1 + 1 / (25 * (r : ℝ)) + Einner / (2 * (r : ℝ) * (s : ℝ))) := by
      have hN_all :
          (N : ℝ) * (N : ℝ) ^ (1 / (25 * (r : ℝ))) *
            (N : ℝ) ^ (Einner / (2 * (r : ℝ) * (s : ℝ))) =
          (N : ℝ) ^ (1 + 1 / (25 * (r : ℝ)) + Einner / (2 * (r : ℝ) * (s : ℝ))) := by
        conv_lhs => arg 1; arg 1; rw [← Real.rpow_one (N : ℝ)]
        rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
      calc
        (N : ℝ) * (N : ℝ) ^ (1 / (25 * (r : ℝ))) *
            (K * (N : ℝ) ^ (Einner / (2 * (r : ℝ) * (s : ℝ))))
            = K * ((N : ℝ) * (N : ℝ) ^ (1 / (25 * (r : ℝ))) *
                (N : ℝ) ^ (Einner / (2 * (r : ℝ) * (s : ℝ)))) := by ring
        _ = K * (N : ℝ) ^ (1 + 1 / (25 * (r : ℝ)) + Einner / (2 * (r : ℝ) * (s : ℝ))) := by
          rw [hN_all]
    calc
      (N : ℝ) * (M2 / (B.card : ℝ)) ^ ((1 : ℝ) / (r : ℝ)) *
          ((5 * (r : ℝ)) ^ k * M2 ^ (-(2 * s : ℤ)) *
            ((⌊M1⌋₊ : ℝ) ^ (-(2 * r : ℤ) + ((k * (k + 1) / 2 : ℕ) : ℤ))) *
            (VKCompleteCount r k ⌊M1⌋₊ : ℝ) * (VKIncompleteCount s g h B : ℝ) *
            ∏ j ∈ Finset.Icc h g, VKWeight N M1 M2 t r s j) ^
              ((1 : ℝ) / (2 * (r : ℝ) * (s : ℝ)))
          ≤ K * (N : ℝ) ^ (1 + 1 / (25 * (r : ℝ)) + Einner / (2 * (r : ℝ) * (s : ℝ))) :=
        hTerm3_eq ▸ hTerm3_step1
      _ ≤ K * (N : ℝ) ^ Efin :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 hExp_total) hKpos.le
  -- Combine all three terms of VKReductionRHS
  calc
    ‖∑ n ∈ Finset.Ioc N R, ((n : ℂ) + (u : ℂ)) ^ (-(t : ℂ) * Complex.I)‖
        ≤ VKReductionRHS N t M1 M2 k r s h g B := hred
    _ ≤ 2 * (N : ℝ) ^ Efin + (N : ℝ) ^ Efin + K * (N : ℝ) ^ Efin := by
      unfold VKReductionRHS
      exact add_le_add (add_le_add hTerm1 hTerm2) hTerm3
    _ = (3 + K) * (N : ℝ) ^ Efin := by ring

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
