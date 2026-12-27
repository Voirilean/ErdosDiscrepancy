import ErdosDiscrepancy.Specs.VKReduction
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.Lemma51Aux.Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.Lemma51Aux.Shift
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.Lemma51Aux.Holder
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.Lemma51Aux.Majorant

noncomputable section

open scoped BigOperators
open Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-- Ford Lemma 5.1 (p. 42), pointwise form, assembled from the `M02D6C2A1CC` split:
`vk_shift_taylor_reduction` (5.1)–(5.2), `vk_holder_counting_bound` (5.3) and
`vk_fourier_majorant` (5.4)–(5.6), together with the algebraic factorization
`VKReductionDefsStatement.rpow_factor` and the weight positivity
`VKReductionDefsStatement.weight_pos`. -/
theorem vk_lemma51_reduction : VKReductionStatement := by
  have hdefs : VKReductionDefsStatement := vk_reduction_defs
  have hshift : VKShiftStatement := vk_shift_taylor_reduction
  have hholder : VKHolderStatement := vk_holder_counting_bound
  have hmajor : VKMajorantStatement := vk_fourier_majorant
  unfold VKReductionStatement
  intro N hN t ht k r s hk hr hs h g hh hhg hgk M1 M2 hM1 hM1N hM2 hM2N B hB hBle R hR hR2 u hu hu2
  set M : ℕ := ⌊M1⌋₊ with hMdef
  have hM1nat : 1 ≤ M := by
    rw [hMdef]
    exact Nat.le_floor (by exact_mod_cast hM1)
  have hMle : (M : ℝ) ≤ (N : ℝ) := by
    rw [hMdef]
    exact le_trans (Nat.floor_le (by linarith)) (by exact_mod_cast hM1N)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hMnonneg : (0 : ℝ) ≤ (M : ℝ) := le_of_lt hMpos
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNnonneg : (0 : ℝ) ≤ (N : ℝ) := le_of_lt hNpos
  have hCnat : 1 ≤ B.card := Finset.card_pos.mpr hB
  have hCpos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast (by omega : 0 < B.card)
  have hCnonneg : (0 : ℝ) ≤ (B.card : ℝ) := le_of_lt hCpos
  have hM2pos : (0 : ℝ) < M2 := lt_of_lt_of_le zero_lt_one hM2
  have hM2nonneg : (0 : ℝ) ≤ M2 := le_of_lt hM2pos
  have htpos : (0 : ℝ) < t := lt_of_lt_of_le hNpos ht
  set W : ℝ := ∏ j ∈ Finset.Icc h g, VKWeight N M1 M2 t r s j with hWdef
  have hWnonneg : (0 : ℝ) ≤ W := by
    rw [hWdef]
    apply Finset.prod_nonneg
    intro j hj
    obtain ⟨hj1, _⟩ := Finset.mem_Icc.mp hj
    exact le_of_lt (hdefs.weight_pos (by exact_mod_cast hN : (1 : ℝ) ≤ (N : ℝ))
      (by exact_mod_cast hM1) hM2 (by linarith) hs (le_trans hh hj1))
  set P : ℝ := (B.card : ℝ) ^ (2 * s * (r - 1)) * (M : ℝ) ^ (2 * r * (s - 1)) *
      (VKCompleteCount r k M : ℝ) *
      ((5 * (r : ℝ)) ^ k * (M : ℝ) ^ (k * (k + 1) / 2) *
        (VKIncompleteCount s g h B : ℝ) * W) with hPdef
  have hJr_nonneg : (0 : ℝ) ≤ (VKCompleteCount r k M : ℝ) := Nat.cast_nonneg _
  have hJs_nonneg : (0 : ℝ) ≤ (VKIncompleteCount s g h B : ℝ) := Nat.cast_nonneg _
  have hPnonneg : (0 : ℝ) ≤ P := by
    rw [hPdef]
    have h1 : (0 : ℝ) ≤ (B.card : ℝ) ^ (2 * s * (r - 1)) := pow_nonneg hCnonneg _
    have h2 : (0 : ℝ) ≤ (M : ℝ) ^ (2 * r * (s - 1)) := pow_nonneg hMnonneg _
    have h3 : (0 : ℝ) ≤ (5 * (r : ℝ)) ^ k := pow_nonneg (by positivity) _
    have h4 : (0 : ℝ) ≤ (M : ℝ) ^ (k * (k + 1) / 2) := pow_nonneg hMnonneg _
    positivity
  set Q : ℝ := P ^ ((1 : ℝ) / (2 * (r : ℝ) * (s : ℝ))) with hQdef
  have hQnonneg : (0 : ℝ) ≤ Q := by
    rw [hQdef]
    exact Real.rpow_nonneg hPnonneg _
  have hn_ne : 2 * r * s ≠ 0 := by positivity
  have hn_pos : (0 : ℝ) < (2 * (r : ℝ) * (s : ℝ)) := by positivity
  have hQpow : Q ^ (2 * r * s) = P := by
    rw [hQdef]
    rw [← Real.rpow_natCast]
    rw [← Real.rpow_mul hPnonneg]
    have hcast : ((2 * r * s : ℕ) : ℝ) = 2 * (r : ℝ) * (s : ℝ) := by push_cast; ring
    rw [hcast]
    field_simp [show (2 * (r : ℝ) * (s : ℝ)) ≠ 0 by positivity]
  have hQ_bound : ∀ z ∈ Set.Icc (N : ℝ) (2 * (N : ℝ)),
      ‖VKPhaseSum k M t z B‖ ≤ Q := by
    intro z hz
    have hz1 : (1 : ℝ) ≤ z := le_trans (by exact_mod_cast hN) hz.1
    obtain ⟨ε, hε, hhold⟩ := hholder k r s hk hr hs M hM1nat t z hz1 B hB
    have hmaj := hmajor N hN t ht k r s hk hr hs h g hh hhg hgk M hM1nat M2 hM2 hM2N B hB hBle
      z hz.1 hz.2 ε hε
    have hW_eq : ∏ j ∈ Finset.Icc h g, VKWeight N (M : ℝ) M2 t r s j = W := by
      rw [hWdef]
      apply Finset.prod_congr rfl
      intro j hj
      unfold VKWeight
      rw [Nat.floor_natCast, hMdef]
    have hmaj' : VKT r k M s t z B ε ≤
        (5 * (r : ℝ)) ^ k * (M : ℝ) ^ (k * (k + 1) / 2) *
          (VKIncompleteCount s g h B : ℝ) * W := by
      rw [← hW_eq]
      exact hmaj
    have hstep : ‖VKPhaseSum k M t z B‖ ^ (2 * r * s) ≤ P := by
      have ha_nonneg : (0 : ℝ) ≤ (B.card : ℝ) ^ (2 * s * (r - 1)) *
          (M : ℝ) ^ (2 * r * (s - 1)) * (VKCompleteCount r k M : ℝ) := by positivity
      calc ‖VKPhaseSum k M t z B‖ ^ (2 * r * s)
          ≤ ((B.card : ℝ) ^ (2 * s * (r - 1)) * (M : ℝ) ^ (2 * r * (s - 1)) *
              (VKCompleteCount r k M : ℝ)) * VKT r k M s t z B ε := hhold
        _ ≤ ((B.card : ℝ) ^ (2 * s * (r - 1)) * (M : ℝ) ^ (2 * r * (s - 1)) *
              (VKCompleteCount r k M : ℝ)) *
              ((5 * (r : ℝ)) ^ k * (M : ℝ) ^ (k * (k + 1) / 2) *
                (VKIncompleteCount s g h B : ℝ) * W) := by
              exact mul_le_mul_of_nonneg_left hmaj' ha_nonneg
        _ = P := by rw [hPdef]
    have hpow2 : ‖VKPhaseSum k M t z B‖ ^ (2 * r * s) ≤ Q ^ (2 * r * s) := by
      rw [hQpow]; exact hstep
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hQnonneg hn_ne).mp hpow2
  have hshift_app := hshift N hN t ht k hk M1 M2 hM1 hM1N hM2 hM2N B hB hBle R hR hR2 u hu hu2
    Q hQ_bound
  -- the algebraic factorization identity
  have hfactor := hdefs.rpow_factor N k r s M B.card M2
    (VKCompleteCount r k M : ℝ) (VKIncompleteCount s g h B : ℝ) W
    hN hM1nat hCnat hr hs (by exact_mod_cast hM2 : (1 : ℝ) ≤ M2) hJr_nonneg hJs_nonneg hWnonneg
  have hfactor' : (N : ℝ) / ((M : ℝ) * (B.card : ℝ)) * Q =
      (N : ℝ) * (M2 / (B.card : ℝ)) ^ ((1 : ℝ) / (r : ℝ)) *
        ((5 * (r : ℝ)) ^ k * M2 ^ (-(2 * s : ℤ)) *
          ((M : ℝ) ^ (-(2 * r : ℤ) + ((k * (k + 1) / 2 : ℕ) : ℤ))) *
          (VKCompleteCount r k M : ℝ) * (VKIncompleteCount s g h B : ℝ) * W) ^
            ((1 : ℝ) / (2 * (r : ℝ) * (s : ℝ))) := by
    rw [hQdef, hPdef]
    exact hfactor
  -- weaken t*(M1M2)^(k+1)/((k+1)N^k) to t*(M1M2)^(k+1)/(k N^k)
  have hpow_nonneg : (0 : ℝ) ≤ (M1 * M2) ^ (k + 1) := by positivity
  have hfrac_le :
      t * (M1 * M2) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * (N : ℝ) ^ k)
        ≤ t * (M1 * M2) ^ (k + 1) / ((k : ℝ) * (N : ℝ) ^ k) := by
    apply div_le_div_of_nonneg_left
    · positivity
    · positivity
    · have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hkcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [hkcast]
      have hNk : (0 : ℝ) ≤ (N : ℝ) ^ k := pow_nonneg hNnonneg k
      exact mul_le_mul_of_nonneg_right (by linarith) hNk
  have hstuff_eq : (N : ℝ) * (M2 / (B.card : ℝ)) ^ ((1 : ℝ) / (r : ℝ)) *
        ((5 * (r : ℝ)) ^ k * M2 ^ (-(2 * s : ℤ)) *
          ((M : ℝ) ^ (-(2 * r : ℤ) + ((k * (k + 1) / 2 : ℕ) : ℤ))) *
          (VKCompleteCount r k M : ℝ) * (VKIncompleteCount s g h B : ℝ) * W) ^
            ((1 : ℝ) / (2 * (r : ℝ) * (s : ℝ))) =
      VKReductionRHS N t M1 M2 k r s h g B -
        (2 * M1 * M2 + t * (M1 * M2) ^ (k + 1) / ((k : ℝ) * (N : ℝ) ^ k)) := by
    unfold VKReductionRHS
    rw [hWdef, hMdef]
    ring_nf
  calc ‖∑ n ∈ Finset.Ioc N R, ((n : ℂ) + (u : ℂ)) ^ (-(t : ℂ) * Complex.I)‖
      ≤ (N : ℝ) / ((⌊M1⌋₊ : ℝ) * (B.card : ℝ)) * Q
          + t * (M1 * M2) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * (N : ℝ) ^ k)
          + 2 * M1 * M2 := hshift_app
    _ ≤ (N : ℝ) / ((M : ℝ) * (B.card : ℝ)) * Q
          + t * (M1 * M2) ^ (k + 1) / ((k : ℝ) * (N : ℝ) ^ k)
          + 2 * M1 * M2 := by
        have hMeq : (⌊M1⌋₊ : ℝ) = (M : ℝ) := by rw [hMdef]
        rw [hMeq]
        linarith
    _ = VKReductionRHS N t M1 M2 k r s h g B := by
        rw [hfactor', hstuff_eq]
        ring


end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
