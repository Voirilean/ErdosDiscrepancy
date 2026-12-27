import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.SmoothCountAux.Upper
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.CountingToolsAux.TopCount
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.Lemma42Aux.Numerics
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.Lemma42Aux.Setup

noncomputable section

open scoped BigOperators Classical
open Real

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

set_option maxHeartbeats 2000000

/-- Elementary monotonicity: `x ↦ log (2 x) / x` is increasing on `(0, 1/2]`. -/
private lemma inv_mul_log_two_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1 / 2) :
    Real.log (2 * a) / a ≤ Real.log (2 * b) / b := by
  have hbpos : 0 < b := lt_of_lt_of_le ha hab
  have h2apos : 0 < 2 * a := by positivity
  have h2bpos : 0 < 2 * b := by positivity
  have h2a_le_one : 2 * a ≤ 1 := by linarith
  have hlog2a_nonpos : Real.log (2 * a) ≤ 0 := Real.log_nonpos h2apos.le h2a_le_one
  have hc_ge : 1 ≤ b / a := by
    rw [le_div_iff₀ ha]
    linarith
  have hcpos : 0 < b / a := by positivity
  have hlogc_nonneg : 0 ≤ Real.log (b / a) := Real.log_nonneg hc_ge
  have h2b_eq : 2 * b = (2 * a) * (b / a) := by
    field_simp [ha.ne'] <;> ring
  have hlog2b : Real.log (2 * b) = Real.log (2 * a) + Real.log (b / a) := by
    rw [h2b_eq, Real.log_mul h2apos.ne' hcpos.ne']
  have hdiff : (b / a - 1) * Real.log (2 * a) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) hlog2a_nonpos
  have hmul : (b / a) * Real.log (2 * a) ≤ Real.log (2 * b) := by
    rw [hlog2b]
    nlinarith
  have h1 : b * Real.log (2 * a) ≤ a * Real.log (2 * b) := by
    have h := mul_le_mul_of_nonneg_left hmul ha.le
    have hsimp : a * ((b / a) * Real.log (2 * a)) = b * Real.log (2 * a) := by
      field_simp [ha.ne'] <;> ring
    linarith
  rw [div_le_div_iff₀ ha hbpos]
  nlinarith [h1]

/-- `x ↦ (2 x) ^ (1/x)` is increasing on `(0, 1/2]`. -/
private lemma rpow_inv_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1 / 2) :
    (2 * a) ^ (1 / a) ≤ (2 * b) ^ (1 / b) := by
  have hbpos : 0 < b := lt_of_lt_of_le ha hab
  have h2apos : 0 < 2 * a := by positivity
  have h2bpos : 0 < 2 * b := by positivity
  have hlog_le : Real.log ((2 * a) ^ (1 / a)) ≤ Real.log ((2 * b) ^ (1 / b)) := by
    rw [Real.log_rpow h2apos, Real.log_rpow h2bpos]
    have hm := inv_mul_log_two_mono ha hab hb
    simpa [div_eq_mul_inv, mul_comm] using hm
  exact (Real.log_le_log_iff (Real.rpow_pos_of_pos h2apos _)
    (Real.rpow_pos_of_pos h2bpos _)).mp hlog_le

/-- Base case `j = 1` of Ford (4.13), Lemma 4.2 of Ford (2002). -/
theorem vk42_base :
  ∀ (k h t L : ℕ) (η P R : ℝ),
    60 ≤ k → h ≤ k → t + h = k + 1 → 6 * t ≤ k → 1 ≤ L → L ≤ h / 2 →
    0 < η → η ≤ 2 / (3 * (h : ℝ)) → 0 < P → R = P ^ η → (2 / η) ^ 3 ≤ R →
    (∀ Q : ℝ, P ^ ((1 : ℝ) / 3) ≤ Q → Q ≤ P →
      Q ^ ((1 : ℝ) / 2) ≤ ((VKSmoothSet Q R).card : ℝ)) →
  let α : ℝ := VKAlpha h
  let Pj : ℕ → ℝ := fun j => P ^ (α ^ (L - j))
  let Mj : ℕ → ℝ := fun j => P ^ (α ^ (L - j)) * R ^ (-(h : ℝ) * (1 - α ^ (L - j)))
  let η1 : ℝ := Real.log R / Real.log (Mj 1)
  let CL : ℝ := VKC k h L t η P
  ∀ M : ℝ, Mj 1 ≤ M → M ≤ Pj 1 →
    (VKIncompleteCount t k h (VKSmoothSet M R) : ℝ) ≤
      (10 * η) ^ ((t : ℝ) / η1) * CL * M ^ (t : ℝ) := by
  intro k h t L η P R hk hhk htk h6t hL1 hLh hη0 hη2 hP0 hR hR3 hcard
  dsimp only
  intro M hM1 hM2
  set η1 : ℝ := Real.log R /
    Real.log (P ^ ((VKAlpha h) ^ (L - 1)) * R ^ (-(h : ℝ) * (1 - (VKAlpha h) ^ (L - 1)))) with hη1def
  set CL : ℝ := VKC k h L t η P with hCLdef
  -- Setup estimates for Lemma 4.2
  have hs := vk42_setup k h t L η P R hk hhk htk h6t hL1 hLh hη0 hη2 hP0 hR hR3 hcard
  dsimp only at hs
  rcases hs with ⟨hh51, hP1, hR1, hlogP_pos, hlogR_eq, hk2, hR3h, hαpos, hαlt1,
    hαL, hαrange, hMjbounds, hη1pos, hηleη1, hη1le3η, hratio, hlogrange,
    hident, hCLexp, hkCL, hstrict2, hfj⟩
  -- Basic positivity and range facts
  have hM_gt1 : 1 < M := by
    obtain ⟨_, _, h1, _, _, _⟩ := hMjbounds 1 (by norm_num) hL1
    exact lt_of_lt_of_le h1 hM1
  have hMpos : 0 < M := by linarith
  have hRpos : 0 < R := by linarith
  have hlogM_pos : 0 < Real.log M := Real.log_pos hM_gt1
  have hlogR_pos : 0 < Real.log R := Real.log_pos hR1
  have hhpos : 0 < (h : ℝ) := by positivity
  have ht1 : 1 ≤ t := by omega
  have hh1 : 1 ≤ h := by omega
  have hh51R : (51 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh51
  -- η1 is at most 1/2
  have h3η_le : 3 * η ≤ 2 / (h : ℝ) := by
    have hmul3 := mul_le_mul_of_nonneg_left hη2 (by norm_num : (0 : ℝ) ≤ 3)
    have heq : (3 : ℝ) * (2 / (3 * (h : ℝ))) = 2 / (h : ℝ) := by
      field_simp [hhpos.ne'] <;> ring
    linarith
  have h2h_le_half : 2 / (h : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hhpos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hη1_le_half : η1 ≤ 1 / 2 := by linarith
  -- rpow upper bound on |C(M,R)|
  set ν : ℝ := Real.log R / Real.log M with hνdef
  have hν_lo : η ≤ ν := (hlogrange M hM1 hM2).1
  have hν_hi : ν ≤ η1 := (hlogrange M hM1 hM2).2
  have hν_pos : 0 < ν := lt_of_lt_of_le hη0 hν_lo
  let u : ℝ := Real.log M / Real.log R
  have hu_pos : 0 < u := div_pos hlogM_pos hlogR_pos
  have hu_eq : u = 1 / ν := by
    rw [show u = Real.log M / Real.log R from rfl, hνdef]
    field_simp [hlogR_pos.ne', hlogM_pos.ne'] <;> ring
  have hu_upper : u ≤ 1 / η := by
    rw [hu_eq]
    exact one_div_le_one_div_of_le hη0 hν_lo
  have h3η_pos : 0 < 3 * η := by positivity
  have h1 : 1 / (3 * η) ≤ 1 / η1 := one_div_le_one_div_of_le hη1pos hη1le3η
  have h3ηh : (3 * η) * (h : ℝ) ≤ 2 := (le_div_iff₀ hhpos).mp h3η_le
  have h2 : (h : ℝ) / 2 ≤ 1 / (3 * η) := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) h3η_pos]
    nlinarith [h3ηh]
  have h1u : 1 / η1 ≤ u := by
    rw [hu_eq]
    exact one_div_le_one_div_of_le hν_pos hν_hi
  have hu_ge_half : (h : ℝ) / 2 ≤ u := le_trans h2 (le_trans h1 h1u)
  have h2u_ge : (51 : ℝ) ≤ 2 * u := by linarith
  have h90000 : (90000 : ℝ) ≤ (2 * u) ^ 3 := by
    have hconst : (90000 : ℝ) ≤ (51 : ℝ) ^ 3 := by norm_num
    exact le_trans hconst (pow_le_pow_left₀ (by norm_num) h2u_ge 3)
  have h2u_le : 2 * u ≤ 2 / η := by
    have hmul2 := mul_le_mul_of_nonneg_left hu_upper (by norm_num : (0 : ℝ) ≤ 2)
    have heq : (2 : ℝ) * (1 / η) = 2 / η := by ring
    linarith
  have h2u3_le_R : (2 * u) ^ 3 ≤ R := by
    have h1' : (2 * u) ^ 3 ≤ (2 / η) ^ 3 :=
      pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2 * u) h2u_le 3
    exact le_trans h1' hR3
  have hcard_upper : ((VKSmoothSet (R ^ u) R).card : ℝ) ≤ R ^ u * (2 / u) ^ u := by
    simpa only [VKSmoothCardUpperStatement] using
      (vk_smooth_card_upper R u h2u3_le_R h90000 hu_pos)
  have hRu : R ^ u = M := by
    rw [Real.rpow_def_of_pos hRpos]
    have hmul : Real.log R * u = Real.log M := by
      rw [show u = Real.log M / Real.log R from rfl]
      field_simp [hlogR_pos.ne'] <;> ring
    rw [hmul, Real.exp_log hMpos]
  have h2u_eq : 2 / u = 2 * ν := by
    rw [hu_eq]
    field_simp [hν_pos.ne'] <;> ring
  have hmono : (2 * ν) ^ (1 / ν) ≤ (2 * η1) ^ (1 / η1) :=
    rpow_inv_mono hν_pos hν_hi hη1_le_half
  have hbase_le : (2 * η1) ^ (1 / η1) ≤ (10 * η) ^ (1 / η1) := by
    have h2η1_le : 2 * η1 ≤ 10 * η := by nlinarith [hη1le3η, hη0]
    exact Real.rpow_le_rpow (by positivity) h2η1_le (by positivity)
  have hcard_le : ((VKSmoothSet M R).card : ℝ) ≤ M * (10 * η) ^ (1 / η1) := by
    calc ((VKSmoothSet M R).card : ℝ)
        = ((VKSmoothSet (R ^ u) R).card : ℝ) := by rw [hRu]
      _ ≤ R ^ u * (2 / u) ^ u := hcard_upper
      _ = M * (2 * ν) ^ (1 / ν) := by rw [hRu, h2u_eq, hu_eq]
      _ ≤ M * (2 * η1) ^ (1 / η1) :=
            mul_le_mul_of_nonneg_left hmono hMpos.le
      _ ≤ M * (10 * η) ^ (1 / η1) :=
            mul_le_mul_of_nonneg_left hbase_le hMpos.le
  have hcard_pow : (((VKSmoothSet M R).card : ℝ)) ^ t ≤
      (M * (10 * η) ^ (1 / η1)) ^ t :=
    pow_le_pow_left₀ (by positivity) hcard_le t
  -- Incomplete count via `vk_incomplete_count_top`
  have hBnonneg : ∀ b ∈ VKSmoothSet M R, 1 ≤ b := by
    intro b hb
    exact ((mem_VKSmoothSet M R b).mp hb).1
  have hJ_top : (VKIncompleteCount t k h (VKSmoothSet M R) : ℝ) ≤
      (k : ℝ) ^ t * ((VKSmoothSet M R).card : ℝ) ^ t := by
    have hTop := vk_incomplete_count_top t k h (VKSmoothSet M R) ht1 hh1 hhk htk hBnonneg
    simpa only [VKIncompleteCountTopStatement] using hTop
  have hpow_rpow : ((10 * η) ^ (1 / η1)) ^ t = (10 * η) ^ ((t : ℝ) / η1) := by
    rw [← Real.rpow_natCast ((10 * η) ^ (1 / η1)) t]
    rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 10 * η)]
    congr 1
    ring
  calc (VKIncompleteCount t k h (VKSmoothSet M R) : ℝ)
      ≤ (k : ℝ) ^ t * ((VKSmoothSet M R).card : ℝ) ^ t := hJ_top
    _ ≤ (k : ℝ) ^ t * (M * (10 * η) ^ (1 / η1)) ^ t :=
          mul_le_mul_of_nonneg_left hcard_pow (by positivity)
    _ = (k : ℝ) ^ t * (M ^ t * (10 * η) ^ ((t : ℝ) / η1)) := by
          rw [mul_pow, hpow_rpow]
    _ = (10 * η) ^ ((t : ℝ) / η1) * ((k : ℝ) ^ t * M ^ t) := by ring
    _ ≤ (10 * η) ^ ((t : ℝ) / η1) * (CL * M ^ t) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hkCL (by positivity : (0 : ℝ) ≤ M ^ t))
            (by positivity : (0 : ℝ) ≤ (10 * η) ^ ((t : ℝ) / η1))
    _ = (10 * η) ^ ((t : ℝ) / η1) * CL * M ^ t := by ring
    _ = (10 * η) ^ ((t : ℝ) / η1) * CL * M ^ (t : ℝ) := by
          rw [← Real.rpow_natCast M t]

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
