import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.Lemma41Statement
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.HolderInterp
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.CountingToolsAux.TopCount
import ErdosDiscrepancy.Impl.CaseS3Aux.CaseS3Aux.Defs
import ErdosDiscrepancy.Impl.CaseS3Aux.CaseS3Aux.CauchySchwarz
import ErdosDiscrepancy.Impl.CaseS3Aux.CaseS3Aux.Param
import ErdosDiscrepancy.Impl.CaseS3Aux.CaseS3Aux.Convolution
import ErdosDiscrepancy.Impl.CaseS3Aux.CaseS3Aux.GSUM
import ErdosDiscrepancy.Impl.CaseS3Aux.CaseS3Aux.ArithJ
import ErdosDiscrepancy.Impl.CaseS3Aux.CaseS3Aux.ArithD
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.Lemma41Aux.CaseS3Aux.Assemble

noncomputable section

open scoped BigOperators Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-! # Ford Lemma 4.1 (`S₃` case): `S₄ ≤ S₃ → S₀ ≤ 4 S₃ → S₀ ≤ A`

Assembles the seven `CaseS3Aux` lemmas (`Defs`, `CauchySchwarz`, `Param`, `Convolution`, `GSUM`,
`ArithJ`, `ArithD`) together with Hölder interpolation (`vk_incompleteCount_interp`) and the
top-count bound (`vk_incomplete_count_top`) to prove `VKLemma41CaseS3Statement`.
-/

theorem vk_lemma41_case_s3 : VKLemma41CaseS3Statement := by
  intro k h t s r η P R hyp _hS4 hS0_le
  obtain ⟨ht1, hts, hs2, _hr1, hP1, hη, _hR64, _hksqrt, _hcard_le⟩ := vk_case3_hyp_basic hyp
  rcases hyp with ⟨hh8, hhk, htk, hts1, hhr, hrk, hPgt, hR_eq, hk2R, hcard_ge⟩
  have hyp' : VKLemma41Hyp k h t s r η P R :=
    ⟨hh8, hhk, htk, hts1, hhr, hrk, hPgt, hR_eq, hk2R, hcard_ge⟩
  set B : Finset ℕ := VKSmoothSet P R
  set C : ℝ := (B.card : ℝ)
  set S0 : ℝ := (VKIncompleteCount s k h B : ℝ)
  set Jprev : ℝ := (VKIncompleteCount (s - 1) k h B : ℝ)
  set Jt : ℝ := (VKIncompleteCount t k h B : ℝ)
  set M : ℝ :=
    (8 * (s : ℝ)) ^ 2 * ((8 * Real.exp 1 * (t : ℝ) ^ 2)) ^ (2 / η) * P ^ (1 / (r : ℝ))
  have hP0 : 0 < P := by linarith
  have hC_pos : 0 < C := lt_of_lt_of_le (Real.rpow_pos_of_pos hP0 _) hcard_ge
  have hS0_pos : 0 < S0 := by
    have hdiag : (B.card : ℝ) ^ s ≤ S0 := by
      have hnat : ((B.card ^ s : ℕ) : ℝ) ≤ (VKIncompleteCount s k h B : ℝ) := by
        exact_mod_cast VKIncompleteCount_diag_lower s k h B
      simpa [S0, Nat.cast_pow] using hnat
    exact lt_of_lt_of_le (pow_pos hC_pos s) hdiag
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hM_pos : 0 < M := by
    dsimp only [M]
    positivity
  -- Step 1: S0 ≤ (8s)^2 * I2 ≤ (8s)^2 * N2
  have h1 : S0 ≤ (8 * (s : ℝ)) ^ 2 * (VKCase3I2 k h t s r P B ⟨t, hts⟩ : ℝ) := by
    simpa [S0, VKLemma41S0, B] using vk_case3_S0_le_I2 k h t s r η P R hyp' hS0_le
  have h2 : (VKCase3I2 k h t s r P B ⟨t, hts⟩ : ℝ) ≤ (VKCase3N2 k h t s r P R B : ℝ) :=
    vk_case3_I2_le_N2 k h t s r P R B (Finset.Subset.refl B) hts
  -- Step 2: N2 ≤ (∑ Num_g^2) * (∑ L_g)
  have h3 : (VKCase3N2 k h t s r P R B : ℝ) ≤
      (∑ g ∈ VKCase3Gset P R, ((VKCase3Num P R r g : ℕ) : ℝ) ^ 2) *
      (∑ g ∈ VKCase3Gset P R, (VKCase3L k h t s g B : ℝ)) :=
    vk_case3_N2_le k h t s r P R B
  -- Step 3: Arithmetic bounds on ∑ Num_g^2 and ∑ L_g
  have h4 : (∑ g ∈ VKCase3Gset P R, ((VKCase3Num P R r g : ℕ) : ℝ) ^ 2) ≤
      (2 : ℝ) ^ (4 / η) * C * P ^ (1 / (r : ℝ)) :=
    vk_case3_num_bound k h t s r η P R hyp'
  have h5 : (∑ g ∈ VKCase3Gset P R, (VKCase3L k h t s g B : ℝ)) ≤
      Jprev * (Real.exp 1 * (t : ℝ) ^ 2) ^ (2 / η) := by
    apply vk_case3_L_sum k h t s htk hts B (VKCase3Gset P R)
      ((Real.exp 1 * (t : ℝ) ^ 2) ^ (2 / η)) (by positivity)
    intro X hX
    exact vk_case3_divisor_bound k h t s r η P R hyp' (fun i => (X i : ℕ)) (fun i => (X i).2) hX
  -- Step 4: Combine 2^(4/η) * (e t^2)^(2/η) ≤ (8 e t^2)^(2/η)
  have hconst :
      (2 : ℝ) ^ (4 / η) * (Real.exp 1 * (t : ℝ) ^ 2) ^ (2 / η) ≤
        (8 * Real.exp 1 * (t : ℝ) ^ 2) ^ (2 / η) :=
    vk_case3_const_rpow_le hη ht1
  -- Combine into S0 ≤ M * C * Jprev
  have hS0_rec : S0 ≤ M * C * Jprev := by
    have hsum1_nonneg : 0 ≤ ∑ g ∈ VKCase3Gset P R, ((VKCase3Num P R r g : ℕ) : ℝ) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsum2_nonneg : 0 ≤ ∑ g ∈ VKCase3Gset P R, (VKCase3L k h t s g B : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hN2_le : (VKCase3N2 k h t s r P R B : ℝ) ≤
        ((2 : ℝ) ^ (4 / η) * C * P ^ (1 / (r : ℝ))) *
          (Jprev * (Real.exp 1 * (t : ℝ) ^ 2) ^ (2 / η)) :=
      le_trans h3 (mul_le_mul h4 h5 hsum2_nonneg (by positivity))
    have hstep : S0 ≤ (8 * (s : ℝ)) ^ 2 *
        (((2 : ℝ) ^ (4 / η) * C * P ^ (1 / (r : ℝ))) *
          (Jprev * (Real.exp 1 * (t : ℝ) ^ 2) ^ (2 / η))) :=
      le_trans h1 (mul_le_mul_of_nonneg_left (le_trans h2 hN2_le) (sq_nonneg _))
    have hrearr :
        (8 * (s : ℝ)) ^ 2 *
          (((2 : ℝ) ^ (4 / η) * C * P ^ (1 / (r : ℝ))) *
            (Jprev * (Real.exp 1 * (t : ℝ) ^ 2) ^ (2 / η))) =
        ((8 * (s : ℝ)) ^ 2 * ((2 : ℝ) ^ (4 / η) * (Real.exp 1 * (t : ℝ) ^ 2) ^ (2 / η)) *
          P ^ (1 / (r : ℝ))) * C * Jprev := by
      ring
    rw [hrearr] at hstep
    refine le_trans hstep ?_
    have hJprev_nonneg : 0 ≤ Jprev := Nat.cast_nonneg _
    apply mul_le_mul_of_nonneg_right _ hJprev_nonneg
    apply mul_le_mul_of_nonneg_right _ hC_pos.le
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left hconst (sq_nonneg _)
  -- Step 5: Hölder interpolation J_{s-1} ≤ J_t^{1/(s-t)} * S0^{(s-t-1)/(s-t)}
  set d : ℕ := s - t
  have hd_pos_nat : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos_nat
  have hd_cast : (d : ℝ) = (s : ℝ) - (t : ℝ) := by
    exact_mod_cast Nat.cast_sub (le_of_lt hts)
  have hinterp :
      Jprev ≤ Jt ^ ((1 : ℝ) / (d : ℝ)) * S0 ^ (((d - 1 : ℕ) : ℝ) / (d : ℝ)) := by
    have h0 := vk_incompleteCount_interp k h B t (s - 1) s hhk ht1 hts (by omega) (by omega)
    have hsub1 : s - (s - 1) = 1 := by omega
    have hsub2 : s - 1 - t = d - 1 := by omega
    simpa [Jprev, Jt, S0, d, hsub1, hsub2] using h0
  -- Step 6: Top-count bound J_t ≤ k^t * C^t
  have htop : Jt ≤ (k : ℝ) ^ t * C ^ t := by
    refine vk_incomplete_count_top t k h B ht1 (by omega) hhk htk ?_
    intro b hb
    exact ((mem_VKSmoothSet P R b).mp hb).1
  have hJt_rpow : Jt ^ ((1 : ℝ) / (d : ℝ)) ≤ ((k : ℝ) ^ t * C ^ t) ^ ((1 : ℝ) / (d : ℝ)) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) htop (by positivity)
  have hJprev_le :
      Jprev ≤ ((k : ℝ) ^ t * C ^ t) ^ ((1 : ℝ) / (d : ℝ)) *
        S0 ^ (((d - 1 : ℕ) : ℝ) / (d : ℝ)) :=
    le_trans hinterp (mul_le_mul_of_nonneg_right hJt_rpow (by positivity))
  -- Step 7: Cancel S0^{(d-1)/d} and raise to the d-th power
  have hS0_split :
      S0 = S0 ^ ((1 : ℝ) / (d : ℝ)) * S0 ^ (((d - 1 : ℕ) : ℝ) / (d : ℝ)) := by
    rw [← Real.rpow_add hS0_pos]
    have hexp : (1 : ℝ) / (d : ℝ) + ((d - 1 : ℕ) : ℝ) / (d : ℝ) = 1 := by
      have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        simpa using (Nat.cast_sub (R := ℝ) hd_pos_nat)
      rw [hd1]
      field_simp [hd_pos.ne']
    rw [hexp, Real.rpow_one]
  have hS0_root :
      S0 ^ ((1 : ℝ) / (d : ℝ)) ≤ M * C * ((k : ℝ) ^ t * C ^ t) ^ ((1 : ℝ) / (d : ℝ)) := by
    have hcomb :
        S0 ^ ((1 : ℝ) / (d : ℝ)) * S0 ^ (((d - 1 : ℕ) : ℝ) / (d : ℝ)) ≤
          (M * C * ((k : ℝ) ^ t * C ^ t) ^ ((1 : ℝ) / (d : ℝ))) *
            S0 ^ (((d - 1 : ℕ) : ℝ) / (d : ℝ)) := by
      rw [← hS0_split, mul_assoc]
      exact le_trans hS0_rec (mul_le_mul_of_nonneg_left hJprev_le (by positivity))
    exact le_of_mul_le_mul_right hcomb (Real.rpow_pos_of_pos hS0_pos _)
  have hpow := Real.rpow_le_rpow (by positivity) hS0_root hd_pos.le
  have hlhs : (S0 ^ ((1 : ℝ) / (d : ℝ))) ^ (d : ℝ) = S0 := by
    rw [← Real.rpow_mul hS0_pos.le]
    have : (1 : ℝ) / (d : ℝ) * (d : ℝ) = 1 := by field_simp [hd_pos.ne']
    rw [this, Real.rpow_one]
  have hrhs :
      (M * C * ((k : ℝ) ^ t * C ^ t) ^ ((1 : ℝ) / (d : ℝ))) ^ (d : ℝ) =
        VKLemma41A k h t s r η P R := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow hM_pos.le hC_pos.le,
      ← Real.rpow_mul (by positivity)]
    have h1d : (1 : ℝ) / (d : ℝ) * (d : ℝ) = 1 := by field_simp [hd_pos.ne']
    rw [h1d, Real.rpow_one]
    unfold VKLemma41A
    rw [← hd_cast, ← Real.rpow_natCast (k : ℝ) t, ← Real.rpow_natCast C t]
    have hCs : C ^ (d : ℝ) * C ^ (t : ℝ) = C ^ (s : ℝ) := by
      rw [← Real.rpow_add hC_pos]
      congr 1
      rw [hd_cast]
      ring
    calc
      M ^ (d : ℝ) * C ^ (d : ℝ) * ((k : ℝ) ^ (t : ℝ) * C ^ (t : ℝ))
          = M ^ (d : ℝ) * (k : ℝ) ^ (t : ℝ) * (C ^ (d : ℝ) * C ^ (t : ℝ)) := by ring
      _ = M ^ (d : ℝ) * (k : ℝ) ^ (t : ℝ) * C ^ (s : ℝ) := by rw [hCs]
  rw [hlhs, hrhs] at hpow
  simpa [S0, VKLemma41S0, B] using hpow

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
