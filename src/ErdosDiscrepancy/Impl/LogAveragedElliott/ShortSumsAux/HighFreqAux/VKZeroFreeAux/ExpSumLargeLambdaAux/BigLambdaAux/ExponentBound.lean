import ErdosDiscrepancy.Specs.VKBigLambda
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.BigLambdaAux.Params

noncomputable section

open scoped BigOperators
open Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

private lemma sum_Icc_nat_cast (h g : ℕ) (hle : h ≤ g) :
    2 * (∑ j ∈ Finset.Icc h g, (j : ℝ)) =
      ((g - h + 1 : ℕ) : ℝ) * ((h : ℝ) + (g : ℝ)) := by
  induction g, hle using Nat.le_induction with
  | base =>
      simp
      ring
  | succ k hk ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hsub : ((k + 1 - h + 1 : ℕ) : ℝ) = ((k - h + 1 : ℕ) : ℝ) + 1 := by
        have hnat : k + 1 - h + 1 = (k - h + 1) + 1 := by omega
        rw [hnat]
        push_cast
        ring
      rw [mul_add, ih, hsub]
      push_cast
      rw [Nat.cast_sub hk]
      ring

private lemma H_lower_quad (lam : ℝ) (hlam : 220 ≤ lam) :
    (213 / 10000 : ℝ) * lam ^ 2 ≤
      (lam / 12) * ((31 / 12 : ℝ) * lam - 1) / 10 - 2 / 5 - 3 / 8 := by
  have h220 : 220 * lam ≤ lam ^ 2 := by nlinarith
  have h220sq : (220 : ℝ) ^ 2 ≤ lam ^ 2 := by nlinarith
  have hid :
      (lam / 12) * ((31 / 12 : ℝ) * lam - 1) / 10 - 2 / 5 - 3 / 8 =
      (31 / 1440 : ℝ) * lam ^ 2 - (1 / 120 : ℝ) * lam - 31 / 40 := by
    ring
  rw [hid]
  linarith [h220, h220sq]

private lemma H_lower_proof (lam : ℝ) (hlam : 220 ≤ lam) :
    (213 / 10000 : ℝ) * lam ^ 2 ≤ VKBigHH lam := by
  have hp := vk_big_lambda_params
  have hh := hp.hh_range lam hlam
  have hg := hp.hg_range lam hlam
  have hT := hp.hT_range lam hlam
  have hcb := hp.hcb lam hlam
  set h : ℕ := VKBigH lam
  set g : ℕ := VKBigG lam
  have hhle : h ≤ g := by omega
  have hh_mem : h ∈ Finset.Icc h g := Finset.mem_Icc.mpr ⟨le_rfl, hhle⟩
  have hg_mem : g ∈ Finset.Icc h g := Finset.mem_Icc.mpr ⟨hhle, le_rfl⟩
  have hterm :
      ∀ j ∈ Finset.Icc h g,
        (j : ℝ) / 5 - (if j = h then (2 / 5 : ℝ) else 0) -
            (if j = g then (3 / 8 : ℝ) else 0) ≤
          min (min ((j : ℝ) * VKBigMu2) ((j : ℝ) - lam))
            (lam - (j : ℝ) * (1 - VKBigMu1 - VKBigMu2)) := by
    intro j hj
    have hj_bounds := Finset.mem_Icc.mp hj
    unfold VKBigMu1 VKBigMu2
    apply le_min
    · apply le_min
      · split_ifs <;> linarith
      · by_cases hjh : j = h
        · subst hjh
          have hne : h ≠ g := by omega
          simp [hne]
          linarith [hh.1]
        · have hj1 : h + 1 ≤ j := by omega
          have hj1R : (h : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hj1
          split_ifs <;> linarith [hh.1]
    · by_cases hjg : j = g
      · subst hjg
        have hne : g ≠ h := by omega
        simp [hne]
        linarith [hg.2]
      · have hj1 : j + 1 ≤ g := by omega
        have hj1R : (j : ℝ) + 1 ≤ (g : ℝ) := by exact_mod_cast hj1
        split_ifs <;> linarith [hg.2]
  have hsum_le :
      ∑ j ∈ Finset.Icc h g,
          ((j : ℝ) / 5 - (if j = h then (2 / 5 : ℝ) else 0) -
            (if j = g then (3 / 8 : ℝ) else 0)) ≤
        VKBigHH lam := by
    unfold VKBigHH
    exact Finset.sum_le_sum hterm
  have hsum_eval :
      ∑ j ∈ Finset.Icc h g,
          ((j : ℝ) / 5 - (if j = h then (2 / 5 : ℝ) else 0) -
            (if j = g then (3 / 8 : ℝ) else 0)) =
        (∑ j ∈ Finset.Icc h g, (j : ℝ)) / 5 - 2 / 5 - 3 / 8 := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    rw [← Finset.sum_div]
    rw [Finset.sum_ite_eq' (Finset.Icc h g) h (fun _ => (2 / 5 : ℝ))]
    rw [Finset.sum_ite_eq' (Finset.Icc h g) g (fun _ => (3 / 8 : ℝ))]
    simp [hh_mem, hg_mem]
  have hclosed := sum_Icc_nat_cast h g hhle
  have hT_eq : ((g - h + 1 : ℕ) : ℝ) = (VKBigT lam : ℝ) := rfl
  have hsum_div :
      (∑ j ∈ Finset.Icc h g, (j : ℝ)) / 5 =
        (VKBigT lam : ℝ) * ((h : ℝ) + (g : ℝ)) / 10 := by
    rw [hT_eq] at hclosed
    linarith
  have hprod_ge :
      (lam / 12) * ((31 / 12 : ℝ) * lam - 1) ≤
        (VKBigT lam : ℝ) * ((h : ℝ) + (g : ℝ)) :=
    mul_le_mul hT.1 (by linarith [hh.1, hg.1]) (by linarith) (by linarith [hT.1])
  have hquad := H_lower_quad lam hlam
  linarith [hsum_le, hsum_eval, hsum_div, hprod_ge, hquad]

private lemma exp_neg_nine_div_nineteen_le :
    Real.exp (-(9 / 19 : ℝ)) ≤ 624 / 1000 := by
  have hx : (0 : ℝ) ≤ 9 / 19 := by norm_num
  have hsum := Real.sum_le_exp_of_nonneg hx 4
  simp [Finset.sum_range_succ, Nat.factorial] at hsum
  have hpoly : (1000 / 624 : ℝ) ≤ Real.exp (9 / 19) := by
    norm_num at hsum ⊢
    linarith
  rw [Real.exp_neg]
  have hpos : (0 : ℝ) < 1000 / 624 := by norm_num
  have hinv := inv_anti₀ hpos hpoly
  norm_num at hinv ⊢
  linarith

private lemma E_upper_quad (lam : ℝ) (hlam : 220 ≤ lam) :
    (1 / 4 : ℝ) * (1 / 1000 : ℝ) * ((182 / 100 : ℝ) * lam) ^ 2 +
      (1 / 5 : ℝ) *
        ((lam / 12 + 2) * (lam / 12 + 1) / 2 +
          (1 / 17 : ℝ) * (556 / 10000 : ℝ) ^ 2 * lam ^ 2 +
          ((5 / 4 : ℝ) * lam + 1 / 2) * (lam / 12 + 2) * (624 / 1000 : ℝ)) ≤
      (163 / 10000 : ℝ) * lam ^ 2 := by
  have h220 : 220 * lam ≤ lam ^ 2 := by nlinarith
  have h220sq : (220 : ℝ) ^ 2 ≤ lam ^ 2 := by nlinarith
  have hexpand :
      (1 / 4 : ℝ) * (1 / 1000 : ℝ) * ((182 / 100 : ℝ) * lam) ^ 2 +
        (1 / 5 : ℝ) *
          ((lam / 12 + 2) * (lam / 12 + 1) / 2 +
            (1 / 17 : ℝ) * (556 / 10000 : ℝ) ^ 2 * lam ^ 2 +
            ((5 / 4 : ℝ) * lam + 1 / 2) * (lam / 12 + 2) * (624 / 1000 : ℝ)) =
      203 / 625 + lam * (1711 / 5000) + lam ^ 2 * (556878437 / 38250000000) := by
    ring
  rw [hexpand]
  linarith [h220, h220sq]

private lemma E2_term2_le (lam : ℝ) (hlam : 220 ≤ lam) :
    VKBigEta lam * (VKBigS lam : ℝ) ^ 2 / (2 * (VKBigT lam : ℝ)) ≤
      (1 / 17 : ℝ) * (556 / 10000 : ℝ) ^ 2 * lam ^ 2 := by
  have hp := vk_big_lambda_params
  have hg := hp.hg_range lam hlam
  have hg293 := hp.hg_ge lam hlam
  have hT := hp.hT_range lam hlam
  have hs := hp.hs_range lam hlam
  have hG_pos : 0 < (VKBigG lam : ℝ) := by linarith [hg.1]
  have hG_293 : (293 : ℝ) ≤ (VKBigG lam : ℝ) := by exact_mod_cast hg293
  have hsqrt17 : (17 : ℝ) ≤ Real.sqrt (VKBigG lam : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hG_pos.le]
    linarith
  have hG_rpow : (VKBigG lam : ℝ) ^ (3 / 2 : ℝ) =
      (VKBigG lam : ℝ) * Real.sqrt (VKBigG lam : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hG_pos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hG_ge_lam : lam ≤ (VKBigG lam : ℝ) := by linarith [hg.1]
  have h6g32 : 102 * lam ≤ 6 * (VKBigG lam : ℝ) ^ (3 / 2 : ℝ) := by
    rw [hG_rpow]
    have hmul : lam * 17 ≤ (VKBigG lam : ℝ) * Real.sqrt (VKBigG lam : ℝ) :=
      mul_le_mul hG_ge_lam hsqrt17 (by norm_num) hG_pos.le
    linarith
  have heta_le : VKBigEta lam ≤ 1 / (102 * lam) := by
    unfold VKBigEta
    exact one_div_le_one_div_of_le (by linarith) h6g32
  have hs_sq : (VKBigS lam : ℝ) ^ 2 ≤ ((556 / 10000 : ℝ) * lam ^ 2) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hs.2 2
  have hnum : VKBigEta lam * (VKBigS lam : ℝ) ^ 2 ≤
      (1 / (102 * lam)) * ((556 / 10000 : ℝ) * lam ^ 2) ^ 2 :=
    mul_le_mul heta_le hs_sq (sq_nonneg _) (by positivity)
  have h2T_ge : lam / 6 ≤ 2 * (VKBigT lam : ℝ) := by linarith [hT.1]
  have h2T_pos : 0 < 2 * (VKBigT lam : ℝ) := by linarith [hT.1]
  have hdiv : VKBigEta lam * (VKBigS lam : ℝ) ^ 2 / (2 * (VKBigT lam : ℝ)) ≤
      (1 / (102 * lam)) * ((556 / 10000 : ℝ) * lam ^ 2) ^ 2 / (lam / 6) := by
    calc VKBigEta lam * (VKBigS lam : ℝ) ^ 2 / (2 * (VKBigT lam : ℝ))
        ≤ ((1 / (102 * lam)) * ((556 / 10000 : ℝ) * lam ^ 2) ^ 2) / (2 * (VKBigT lam : ℝ)) :=
          div_le_div_of_nonneg_right hnum h2T_pos.le
      _ ≤ ((1 / (102 * lam)) * ((556 / 10000 : ℝ) * lam ^ 2) ^ 2) / (lam / 6) :=
          div_le_div_of_nonneg_left (by positivity) (by linarith) h2T_ge
  have hsimp : (1 / (102 * lam)) * ((556 / 10000 : ℝ) * lam ^ 2) ^ 2 / (lam / 6) =
      (1 / 17 : ℝ) * (556 / 10000 : ℝ) ^ 2 * lam ^ 2 := by
    have hlam_ne : lam ≠ 0 := by linarith
    field_simp [hlam_ne]
    ring
  linarith [hdiv, hsimp]

private lemma E2_term3_le (lam : ℝ) (hlam : 220 ≤ lam) :
    (VKBigH lam : ℝ) * (VKBigT lam : ℝ) *
        Real.exp (-(VKBigS lam : ℝ) / ((VKBigH lam : ℝ) * (VKBigT lam : ℝ))) ≤
      ((5 / 4 : ℝ) * lam + 1 / 2) * (lam / 12 + 2) * (624 / 1000 : ℝ) := by
  have hp := vk_big_lambda_params
  have hh := hp.hh_range lam hlam
  have hT := hp.hT_range lam hlam
  have hT19 := hp.hT_ge lam hlam
  have hH_pos : 0 < (VKBigH lam : ℝ) := by linarith [hh.1]
  have hT_pos : 0 < (VKBigT lam : ℝ) := by linarith [hT.1]
  have hT_19 : (19 : ℝ) ≤ (VKBigT lam : ℝ) := by exact_mod_cast hT19
  have hs_ge_half : (VKBigH lam : ℝ) * ((VKBigT lam : ℝ) - 1) / 2 ≤ (VKBigS lam : ℝ) := by
    have hlt := Nat.lt_floor_add_one (VKBigSigma * (VKBigH lam : ℝ) * ((VKBigT lam : ℝ) - 1))
    have hS_cast : (VKBigS lam : ℝ) =
        (⌊VKBigSigma * (VKBigH lam : ℝ) * ((VKBigT lam : ℝ) - 1)⌋₊ : ℝ) + 1 := by
      unfold VKBigS
      push_cast
      rfl
    unfold VKBigSigma at hlt hS_cast
    linarith
  have hfrac : (9 / 19 : ℝ) ≤ (VKBigS lam : ℝ) / ((VKBigH lam : ℝ) * (VKBigT lam : ℝ)) := by
    rw [le_div_iff₀ (mul_pos hH_pos hT_pos)]
    have h1 : (9 / 19 : ℝ) * (VKBigT lam : ℝ) ≤ ((VKBigT lam : ℝ) - 1) / 2 := by linarith [hT_19]
    have h2 : (VKBigH lam : ℝ) * ((9 / 19 : ℝ) * (VKBigT lam : ℝ)) ≤
        (VKBigH lam : ℝ) * (((VKBigT lam : ℝ) - 1) / 2) :=
      mul_le_mul_of_nonneg_left h1 hH_pos.le
    linarith [hs_ge_half, h2]
  have hexp_le : Real.exp (-(VKBigS lam : ℝ) / ((VKBigH lam : ℝ) * (VKBigT lam : ℝ))) ≤
      624 / 1000 := by
    have hneg : -(VKBigS lam : ℝ) / ((VKBigH lam : ℝ) * (VKBigT lam : ℝ)) ≤ -(9 / 19 : ℝ) := by
      rw [neg_div]
      linarith [hfrac]
    exact le_trans (Real.exp_le_exp.mpr hneg) exp_neg_nine_div_nineteen_le
  have hhT_le : (VKBigH lam : ℝ) * (VKBigT lam : ℝ) ≤
      ((5 / 4 : ℝ) * lam + 1 / 2) * (lam / 12 + 2) :=
    mul_le_mul hh.2 hT.2 hT_pos.le (by linarith)
  exact mul_le_mul hhT_le hexp_le (Real.exp_pos _).le (mul_nonneg (by linarith) (by linarith))

private lemma E_upper_proof (lam η0 : ℝ) (hlam : 220 ≤ lam) (hη0_pos : 0 < η0)
    (hη0_le : η0 ≤ 0.001) :
    (1 / 4 : ℝ) * η0 * (VKBigK lam : ℝ) ^ 2 + (1 / 5 : ℝ) * VKBigE2 lam ≤
      (163 / 10000 : ℝ) * lam ^ 2 := by
  have hp := vk_big_lambda_params
  have hk := hp.hk_range lam hlam
  have hT := hp.hT_range lam hlam
  have hT19 := hp.hT_ge lam hlam
  have hT_19 : (19 : ℝ) ≤ (VKBigT lam : ℝ) := by exact_mod_cast hT19
  have hk_sq : (VKBigK lam : ℝ) ^ 2 ≤ ((182 / 100 : ℝ) * lam) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hk.2 2
  have hη0_rat : η0 ≤ 1 / 1000 := by norm_num at hη0_le ⊢; exact hη0_le
  have hterm1 : (1 / 4 : ℝ) * η0 * (VKBigK lam : ℝ) ^ 2 ≤
      (1 / 4 : ℝ) * (1 / 1000 : ℝ) * ((182 / 100 : ℝ) * lam) ^ 2 := by
    calc (1 / 4 : ℝ) * η0 * (VKBigK lam : ℝ) ^ 2
        ≤ (1 / 4 : ℝ) * (1 / 1000 : ℝ) * (VKBigK lam : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ ≤ (1 / 4 : ℝ) * (1 / 1000 : ℝ) * ((182 / 100 : ℝ) * lam) ^ 2 :=
          mul_le_mul_of_nonneg_left hk_sq (by norm_num)
  have hterm2a : (VKBigT lam : ℝ) * ((VKBigT lam : ℝ) - 1) / 2 ≤
      (lam / 12 + 2) * (lam / 12 + 1) / 2 := by
    have hmul : (VKBigT lam : ℝ) * ((VKBigT lam : ℝ) - 1) ≤ (lam / 12 + 2) * (lam / 12 + 1) :=
      mul_le_mul hT.2 (by linarith [hT.2]) (by linarith [hT_19]) (by linarith)
    linarith
  have hterm2b := E2_term2_le lam hlam
  have hterm2c := E2_term3_le lam hlam
  have hE2_le : VKBigE2 lam ≤
      (lam / 12 + 2) * (lam / 12 + 1) / 2 +
        (1 / 17 : ℝ) * (556 / 10000 : ℝ) ^ 2 * lam ^ 2 +
        ((5 / 4 : ℝ) * lam + 1 / 2) * (lam / 12 + 2) * (624 / 1000 : ℝ) := by
    unfold VKBigE2
    linarith [hterm2a, hterm2b, hterm2c]
  have hfinal_quad := E_upper_quad lam hlam
  linarith [hterm1, hE2_le, hfinal_quad]

private lemma net_lower_proof (lam η0 : ℝ) (hlam : 220 ≤ lam) (hη0_pos : 0 < η0)
    (hη0_le : η0 ≤ 0.001) :
    (1 / 2000 : ℝ) * lam ^ 2 ≤
      VKBigHH lam - (1 / 4 : ℝ) * η0 * (VKBigK lam : ℝ) ^ 2 -
        (1 / 5 : ℝ) * VKBigE2 lam - (2 / 25 : ℝ) * (VKBigS lam : ℝ) := by
  have hH := H_lower_proof lam hlam
  have hE := E_upper_proof lam η0 hlam hη0_pos hη0_le
  have hs := (vk_big_lambda_params.hs_range lam hlam).2
  have hsq : 0 ≤ lam ^ 2 := sq_nonneg lam
  linarith

theorem vk_big_exponent : VKBigExponentStatement :=
  { H_lower := fun lam hlam => H_lower_proof lam hlam
    E_upper := fun lam η0 hlam hη0_pos hη0_le => E_upper_proof lam η0 hlam hη0_pos hη0_le
    s_lower := fun lam hlam => (vk_big_lambda_params.hs_range lam hlam).1
    net_lower := fun lam η0 hlam hη0_pos hη0_le => net_lower_proof lam η0 hlam hη0_pos hη0_le }

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
