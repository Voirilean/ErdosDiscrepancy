import ErdosDiscrepancy.Specs.VKBigLambda
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.BigLambdaAux.Params

noncomputable section

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

private lemma log_le_self_of_pos {x : ℝ} (hx : 0 < x) : Real.log x ≤ x := by
  linarith [Real.log_le_sub_one_of_pos hx]

private lemma log_sq_le_four_mul {x : ℝ} (hx : 1 ≤ x) : (Real.log x) ^ 2 ≤ 4 * x := by
  have hxpos : 0 < x := by linarith
  have hsqrt_pos : 0 < x ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hxpos _
  have hsq : (x ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = x := by
    rw [← Real.rpow_natCast (x ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hxpos.le]
    norm_num
  have hlog_eq : Real.log x = 2 * Real.log (x ^ (1 / 2 : ℝ)) := by
    conv_lhs => rw [← hsq]
    rw [Real.log_pow]
    norm_num
  have hlog_nonneg : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlog_le : Real.log x ≤ 2 * x ^ (1 / 2 : ℝ) := by
    rw [hlog_eq]
    linarith [log_le_self_of_pos hsqrt_pos]
  calc
    (Real.log x) ^ 2 ≤ (2 * x ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = 4 * (x ^ (1 / 2 : ℝ)) ^ (2 : ℕ) := by ring
    _ = 4 * x := by rw [hsq]

private lemma sq_le_pow_four {x : ℝ} (hx : 1 ≤ x) : x ^ 2 ≤ x ^ 4 := by
  have hx2 : 1 ≤ x ^ 2 := one_le_pow₀ hx
  calc
    x ^ 2 = x ^ 2 * 1 := by ring
    _ ≤ x ^ 2 * x ^ 2 := by gcongr
    _ = x ^ 4 := by ring

private lemma vk_big_logC2_le {lam : ℝ} (hlam : 220 ≤ lam) :
    VKBigLogC2 lam ≤ 422 * lam ^ 4 := by
  have P := vk_big_lambda_params
  have hg_range := P.hg_range lam hlam
  have hg_ge : (293 : ℝ) ≤ (VKBigG lam : ℝ) := by exact_mod_cast P.hg_ge lam hlam
  have hh_range := P.hh_range lam hlam
  have hh_ge : (275 : ℝ) ≤ (VKBigH lam : ℝ) := by exact_mod_cast P.hh_ge lam hlam
  have hT_range := P.hT_range lam hlam
  have hs_range := P.hs_range lam hlam
  have heta := P.heta lam hlam
  have hlam1 : (1 : ℝ) ≤ lam := by linarith
  have hlam_pos : 0 < lam := by linarith
  have hg_pos : (0 : ℝ) < (VKBigG lam : ℝ) := by linarith
  have hg_le : (VKBigG lam : ℝ) ≤ 2 * lam := by linarith [hg_range.2]
  have hh_le : (VKBigH lam : ℝ) ≤ 2 * lam := by linarith [hh_range.2]
  have hT_pos : (0 : ℝ) < (VKBigT lam : ℝ) := by linarith [hT_range.1]
  have hT_le : (VKBigT lam : ℝ) ≤ lam := by linarith [hT_range.2]
  have hs_nonneg : (0 : ℝ) ≤ (VKBigS lam : ℝ) := by positivity
  have hs_le : (VKBigS lam : ℝ) ≤ lam ^ 2 := by
    have : 0 ≤ lam ^ 2 := sq_nonneg lam
    linarith [hs_range.2]
  -- Term 1: s^2 / T ≤ 12 * lam^4
  have hterm1 : (VKBigS lam : ℝ) ^ 2 / (VKBigT lam : ℝ) ≤ 12 * lam ^ 4 := by
    rw [div_le_iff₀ hT_pos]
    have hs2 : (VKBigS lam : ℝ) ^ 2 ≤ lam ^ 4 := by
      calc
        (VKBigS lam : ℝ) ^ 2 ≤ (lam ^ 2) ^ 2 := by gcongr
        _ = lam ^ 4 := by ring
    have h1 : lam ^ 4 ≤ 12 * lam ^ 3 * (VKBigT lam : ℝ) := by
      calc
        lam ^ 4 = 12 * lam ^ 3 * (lam / 12) := by ring
        _ ≤ 12 * lam ^ 3 * (VKBigT lam : ℝ) := by
          gcongr
          exact hT_range.1
    have h2 : 12 * lam ^ 3 ≤ 12 * lam ^ 4 := by
      calc
        12 * lam ^ 3 = 12 * lam ^ 3 * 1 := by ring
        _ ≤ 12 * lam ^ 3 * lam := by gcongr
        _ = 12 * lam ^ 4 := by ring
    calc
      (VKBigS lam : ℝ) ^ 2 ≤ lam ^ 4 := hs2
      _ ≤ 12 * lam ^ 3 * (VKBigT lam : ℝ) := h1
      _ ≤ 12 * lam ^ 4 * (VKBigT lam : ℝ) := by gcongr
  -- Term 2: 10.5 * T * (log g)^2 / (D * g * eta^2) ≤ 404 * lam^4
  have hterm2 :
      10.5 * (VKBigT lam : ℝ) * (Real.log (VKBigG lam : ℝ)) ^ 2 /
          (VKBigD * (VKBigG lam : ℝ) * (VKBigEta lam) ^ 2) ≤ 404 * lam ^ 4 := by
    have hg32_sq : ((VKBigG lam : ℝ) ^ (3 / 2 : ℝ)) ^ (2 : ℕ) = (VKBigG lam : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast ((VKBigG lam : ℝ) ^ (3 / 2 : ℝ)) 2,
          ← Real.rpow_mul hg_pos.le]
      norm_num
      exact Real.rpow_natCast (VKBigG lam : ℝ) 3
    have hdenom :
        VKBigD * (VKBigG lam : ℝ) * (VKBigEta lam) ^ 2 =
          5 / (6 * (VKBigG lam : ℝ) ^ 2) := by
      unfold VKBigD VKBigEta
      have hg_ne : (VKBigG lam : ℝ) ≠ 0 := hg_pos.ne'
      have hpow_ne : ((VKBigG lam : ℝ) ^ (3 / 2 : ℝ)) ≠ 0 :=
        (Real.rpow_pos_of_pos hg_pos _).ne'
      field_simp [hg_ne, hpow_ne]
      rw [mul_pow, hg32_sq]
      ring
    rw [hdenom]
    have hlog2 : (Real.log (VKBigG lam : ℝ)) ^ 2 ≤ 4 * (VKBigG lam : ℝ) :=
      log_sq_le_four_mul (by linarith)
    have hrew :
        10.5 * (VKBigT lam : ℝ) * (Real.log (VKBigG lam : ℝ)) ^ 2 /
            (5 / (6 * (VKBigG lam : ℝ) ^ 2)) =
          (63 / 5 : ℝ) * (VKBigT lam : ℝ) * (Real.log (VKBigG lam : ℝ)) ^ 2 *
            (VKBigG lam : ℝ) ^ 2 := by
      rw [div_div_eq_mul_div]
      ring
    rw [hrew]
    have h1 :
        (63 / 5 : ℝ) * (VKBigT lam : ℝ) * (Real.log (VKBigG lam : ℝ)) ^ 2 *
            (VKBigG lam : ℝ) ^ 2 ≤
          (63 / 5 : ℝ) * (VKBigT lam : ℝ) * (4 * (VKBigG lam : ℝ)) *
            (VKBigG lam : ℝ) ^ 2 := by
      gcongr
    have hg3 : (VKBigG lam : ℝ) ^ 3 ≤ 8 * lam ^ 3 := by
      calc
        (VKBigG lam : ℝ) ^ 3 ≤ (2 * lam) ^ 3 := by gcongr
        _ = 8 * lam ^ 3 := by ring
    have hTg3 : (VKBigT lam : ℝ) * (VKBigG lam : ℝ) ^ 3 ≤ 8 * lam ^ 4 := by
      calc
        (VKBigT lam : ℝ) * (VKBigG lam : ℝ) ^ 3 ≤ lam * (8 * lam ^ 3) := by
          gcongr
        _ = 8 * lam ^ 4 := by ring
    have h2 :
        (63 / 5 : ℝ) * (VKBigT lam : ℝ) * (4 * (VKBigG lam : ℝ)) * (VKBigG lam : ℝ) ^ 2 =
          (252 / 5 : ℝ) * ((VKBigT lam : ℝ) * (VKBigG lam : ℝ) ^ 3) := by
      ring
    have h3 :
        (252 / 5 : ℝ) * ((VKBigT lam : ℝ) * (VKBigG lam : ℝ) ^ 3) ≤
          (252 / 5 : ℝ) * (8 * lam ^ 4) := by
      gcongr
    have hlam4_nonneg : 0 ≤ lam ^ 4 := by positivity
    linarith [h1, h2, h3]
  -- Term 3: - s * ((1/eta + h) * (1 - 1/h)^(s/T) - h) * log(1/(10*eta)) ≤ 6 * lam^4
  have hterm3 :
      -(VKBigS lam : ℝ) *
          ((1 / VKBigEta lam + (VKBigH lam : ℝ)) *
              (1 - 1 / (VKBigH lam : ℝ)) ^ ((VKBigS lam : ℝ) / (VKBigT lam : ℝ))
            - (VKBigH lam : ℝ)) *
          Real.log (1 / (10 * VKBigEta lam)) ≤ 6 * lam ^ 4 := by
    have heta_pos : 0 < VKBigEta lam := heta.1
    have hbase_nonneg : 0 ≤ 1 - 1 / (VKBigH lam : ℝ) := by
      have : 1 / (VKBigH lam : ℝ) ≤ 1 := by
        rw [div_le_one (by linarith)]
        linarith
      linarith
    have hX_nonneg :
        0 ≤ (1 / VKBigEta lam + (VKBigH lam : ℝ)) *
            (1 - 1 / (VKBigH lam : ℝ)) ^ ((VKBigS lam : ℝ) / (VKBigT lam : ℝ)) := by
      apply mul_nonneg
      · positivity
      · exact Real.rpow_nonneg hbase_nonneg _
    have hinv10eta :
        1 / (10 * VKBigEta lam) = (3 / 5 : ℝ) * (VKBigG lam : ℝ) ^ (3 / 2 : ℝ) := by
      unfold VKBigEta
      have hpow_ne : ((VKBigG lam : ℝ) ^ (3 / 2 : ℝ)) ≠ 0 :=
        (Real.rpow_pos_of_pos hg_pos _).ne'
      field_simp [hpow_ne]
      ring
    have hg32_ge_g : (VKBigG lam : ℝ) ≤ (VKBigG lam : ℝ) ^ (3 / 2 : ℝ) := by
      conv_lhs => rw [← Real.rpow_one (VKBigG lam : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h10eta_ge_one : 1 ≤ 1 / (10 * VKBigEta lam) := by
      rw [hinv10eta]
      linarith
    have hL_nonneg : 0 ≤ Real.log (1 / (10 * VKBigEta lam)) :=
      Real.log_nonneg h10eta_ge_one
    have hL_le : Real.log (1 / (10 * VKBigEta lam)) ≤ 3 * lam := by
      have h1 : 1 / (10 * VKBigEta lam) ≤ (VKBigG lam : ℝ) ^ (3 / 2 : ℝ) := by
        rw [hinv10eta]
        have : 0 ≤ (VKBigG lam : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_nonneg hg_pos.le _
        linarith
      have h2 :
          Real.log (1 / (10 * VKBigEta lam)) ≤ Real.log ((VKBigG lam : ℝ) ^ (3 / 2 : ℝ)) :=
        Real.log_le_log (by linarith) h1
      rw [Real.log_rpow hg_pos] at h2
      have h3 : Real.log (VKBigG lam : ℝ) ≤ (VKBigG lam : ℝ) := log_le_self_of_pos hg_pos
      linarith
    have hstep1 :
        -(VKBigS lam : ℝ) *
            ((1 / VKBigEta lam + (VKBigH lam : ℝ)) *
                (1 - 1 / (VKBigH lam : ℝ)) ^ ((VKBigS lam : ℝ) / (VKBigT lam : ℝ))
              - (VKBigH lam : ℝ)) *
            Real.log (1 / (10 * VKBigEta lam)) ≤
          (VKBigS lam : ℝ) * (VKBigH lam : ℝ) * Real.log (1 / (10 * VKBigEta lam)) := by
      have hdiff :
          -((1 / VKBigEta lam + (VKBigH lam : ℝ)) *
              (1 - 1 / (VKBigH lam : ℝ)) ^ ((VKBigS lam : ℝ) / (VKBigT lam : ℝ))
            - (VKBigH lam : ℝ)) ≤ (VKBigH lam : ℝ) := by
        linarith
      have hmul := mul_le_mul_of_nonneg_left hdiff hs_nonneg
      have hmul2 := mul_le_mul_of_nonneg_right hmul hL_nonneg
      linarith
    have hstep2 :
        (VKBigS lam : ℝ) * (VKBigH lam : ℝ) * Real.log (1 / (10 * VKBigEta lam)) ≤
          6 * lam ^ 4 := by
      have hsh : (VKBigS lam : ℝ) * (VKBigH lam : ℝ) ≤ lam ^ 2 * (2 * lam) := by
        gcongr
      calc
        (VKBigS lam : ℝ) * (VKBigH lam : ℝ) * Real.log (1 / (10 * VKBigEta lam))
            ≤ (lam ^ 2 * (2 * lam)) * (3 * lam) := by gcongr
        _ = 6 * lam ^ 4 := by ring
    linarith [hstep1, hstep2]
  unfold VKBigLogC2
  linarith [hterm1, hterm2, hterm3]

/-- Uniform bound for the `λ`-dependent prefactor in the Ford Lemma 5.2 assembly. -/
theorem vk_big_prefactor : VKBigPrefactorStatement := by
  refine ⟨fun ρ θ hρ hθ => ?_⟩
  refine ⟨Real.exp (10 * (40 * ρ + 16 * θ + 442)), Real.exp_pos _, ?_⟩
  intro lam r s hlam hs hr_hi hr_lo
  subst hs
  have P := vk_big_lambda_params
  have hk_range := P.hk_range lam hlam
  have hg_range := P.hg_range lam hlam
  have hs_range := P.hs_range lam hlam
  have hk_ge : (129 : ℝ) ≤ (VKBigK lam : ℝ) := by exact_mod_cast P.hk129 lam hlam
  have hlam1 : (1 : ℝ) ≤ lam := by linarith
  have hlam_pos : 0 < lam := by linarith
  have hk_pos : (0 : ℝ) < (VKBigK lam : ℝ) := by linarith
  have hk_le : (VKBigK lam : ℝ) ≤ 2 * lam := by linarith [hk_range.2]
  have hg_le : (VKBigG lam : ℝ) ≤ 2 * lam := by linarith [hg_range.2]
  have hr_pos : (0 : ℝ) < (r : ℝ) := by
    have : 0 < (499 / 1000 : ℝ) * (VKBigK lam : ℝ) ^ 2 := by positivity
    linarith
  have hs_pos : (0 : ℝ) < (VKBigS lam : ℝ) := by
    have : 0 < lam ^ 2 / 22 := by positivity
    linarith [hs_range.1]
  have h2rs_ge : (1 / 10 : ℝ) * lam ^ 4 ≤ 2 * (r : ℝ) * (VKBigS lam : ℝ) := by
    have hk2 : (18 / 10 : ℝ) ^ 2 * lam ^ 2 ≤ (VKBigK lam : ℝ) ^ 2 := by
      calc
        (18 / 10 : ℝ) ^ 2 * lam ^ 2 = ((18 / 10 : ℝ) * lam) ^ 2 := by ring
        _ ≤ (VKBigK lam : ℝ) ^ 2 := by
          gcongr
          exact hk_range.1
    have hr_ge : (499 / 1000 : ℝ) * ((18 / 10 : ℝ) ^ 2 * lam ^ 2) ≤ (r : ℝ) :=
      le_trans (by gcongr) hr_lo
    have hcoeff :
        (1 / 10 : ℝ) * lam ^ 4 ≤
          2 * ((499 / 1000 : ℝ) * ((18 / 10 : ℝ) ^ 2 * lam ^ 2)) * (lam ^ 2 / 22) := by
      have hlam4 : 0 ≤ lam ^ 4 := by positivity
      have hrew :
          2 * ((499 / 1000 : ℝ) * ((18 / 10 : ℝ) ^ 2 * lam ^ 2)) * (lam ^ 2 / 22) =
            (323352 / 2200000 : ℝ) * lam ^ 4 := by ring
      rw [hrew]
      linarith
    calc
      (1 / 10 : ℝ) * lam ^ 4
          ≤ 2 * ((499 / 1000 : ℝ) * ((18 / 10 : ℝ) ^ 2 * lam ^ 2)) * (lam ^ 2 / 22) := hcoeff
      _ ≤ 2 * (r : ℝ) * (VKBigS lam : ℝ) := by
        gcongr
        exact hs_range.1
  have h2rs_pos : 0 < 2 * (r : ℝ) * (VKBigS lam : ℝ) := by positivity
  -- Bound the four log terms by (40 * ρ + 16 * θ + 442) * lam^4
  have hlog1 : (VKBigK lam : ℝ) * Real.log (5 * (r : ℝ)) ≤ (40 * ρ + 4) * lam ^ 4 := by
    have h5r_pos : 0 < 5 * (r : ℝ) := by positivity
    have hk2 : (VKBigK lam : ℝ) ^ 2 ≤ 4 * lam ^ 2 := by
      calc
        (VKBigK lam : ℝ) ^ 2 ≤ (2 * lam) ^ 2 := by gcongr
        _ = 4 * lam ^ 2 := by ring
    have h5r_le : 5 * (r : ℝ) ≤ 20 * ρ * lam ^ 2 := by
      calc
        5 * (r : ℝ) ≤ 5 * (ρ * (VKBigK lam : ℝ) ^ 2) := by gcongr
        _ ≤ 5 * (ρ * (4 * lam ^ 2)) := by gcongr
        _ = 20 * ρ * lam ^ 2 := by ring
    have hlog5r : Real.log (5 * (r : ℝ)) ≤ (20 * ρ + 2) * lam := by
      have h1 : Real.log (5 * (r : ℝ)) ≤ Real.log (20 * ρ * lam ^ 2) :=
        Real.log_le_log h5r_pos h5r_le
      have h2 : Real.log (20 * ρ * lam ^ 2) = Real.log (20 * ρ) + 2 * Real.log lam := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
        norm_num
      have h3 : Real.log (20 * ρ) ≤ 20 * ρ := log_le_self_of_pos (by positivity)
      have h4 : Real.log lam ≤ lam := log_le_self_of_pos hlam_pos
      have h5 : 20 * ρ ≤ 20 * ρ * lam := by
        calc
          20 * ρ = 20 * ρ * 1 := by ring
          _ ≤ 20 * ρ * lam := by gcongr
      linarith [h1, h2, h3, h4, h5]
    have hmul : (VKBigK lam : ℝ) * Real.log (5 * (r : ℝ)) ≤ (2 * lam) * ((20 * ρ + 2) * lam) := by
      have hnonneg : 0 ≤ (20 * ρ + 2) * lam := by positivity
      calc
        (VKBigK lam : ℝ) * Real.log (5 * (r : ℝ))
            ≤ (VKBigK lam : ℝ) * ((20 * ρ + 2) * lam) :=
          mul_le_mul_of_nonneg_left hlog5r hk_pos.le
        _ ≤ (2 * lam) * ((20 * ρ + 2) * lam) :=
          mul_le_mul_of_nonneg_right hk_le hnonneg
    have hlam2_le : lam ^ 2 ≤ lam ^ 4 := sq_le_pow_four hlam1
    calc
      (VKBigK lam : ℝ) * Real.log (5 * (r : ℝ))
          ≤ (2 * lam) * ((20 * ρ + 2) * lam) := hmul
      _ = (40 * ρ + 4) * lam ^ 2 := by ring
      _ ≤ (40 * ρ + 4) * lam ^ 4 := by gcongr
  have hlog2 :
      θ * (VKBigK lam : ℝ) ^ 3 * Real.log (VKBigK lam : ℝ) ≤ 16 * θ * lam ^ 4 := by
    have hlogk : Real.log (VKBigK lam : ℝ) ≤ (VKBigK lam : ℝ) := log_le_self_of_pos hk_pos
    have hk4 : (VKBigK lam : ℝ) ^ 4 ≤ 16 * lam ^ 4 := by
      calc
        (VKBigK lam : ℝ) ^ 4 ≤ (2 * lam) ^ 4 := by gcongr
        _ = 16 * lam ^ 4 := by ring
    have h1 :
        θ * (VKBigK lam : ℝ) ^ 3 * Real.log (VKBigK lam : ℝ) ≤
          θ * (VKBigK lam : ℝ) ^ 4 := by
      have : 0 ≤ θ * (VKBigK lam : ℝ) ^ 3 := by positivity
      calc
        θ * (VKBigK lam : ℝ) ^ 3 * Real.log (VKBigK lam : ℝ)
            ≤ θ * (VKBigK lam : ℝ) ^ 3 * (VKBigK lam : ℝ) :=
          mul_le_mul_of_nonneg_left hlogk this
        _ = θ * (VKBigK lam : ℝ) ^ 4 := by ring
    calc
      θ * (VKBigK lam : ℝ) ^ 3 * Real.log (VKBigK lam : ℝ)
          ≤ θ * (VKBigK lam : ℝ) ^ 4 := h1
      _ ≤ θ * (16 * lam ^ 4) := by gcongr
      _ = 16 * θ * lam ^ 4 := by ring
  have hlog3 : VKBigLogC2 lam ≤ 422 * lam ^ 4 := vk_big_logC2_le hlam
  have hlog4 : ((4 * (VKBigG lam) ^ 2 : ℕ) : ℝ) * Real.log 2 ≤ 16 * lam ^ 4 := by
    have hlog2_le : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hcast : ((4 * (VKBigG lam) ^ 2 : ℕ) : ℝ) = 4 * (VKBigG lam : ℝ) ^ 2 := by
      push_cast; ring
    rw [hcast]
    have hg2 : (VKBigG lam : ℝ) ^ 2 ≤ 4 * lam ^ 2 := by
      calc
        (VKBigG lam : ℝ) ^ 2 ≤ (2 * lam) ^ 2 := by gcongr
        _ = 4 * lam ^ 2 := by ring
    have hlam2_le : lam ^ 2 ≤ lam ^ 4 := sq_le_pow_four hlam1
    calc
      4 * (VKBigG lam : ℝ) ^ 2 * Real.log 2
          ≤ 4 * (4 * lam ^ 2) * 1 := by gcongr
      _ = 16 * lam ^ 2 := by ring
      _ ≤ 16 * lam ^ 4 := by gcongr
  -- Combine into the rpow bound
  set A : ℝ :=
    ((5 * (r : ℝ)) ^ VKBigK lam) *
      ((VKBigK lam : ℝ) ^ (θ * (VKBigK lam : ℝ) ^ 3)) *
      Real.exp (VKBigLogC2 lam) *
      (2 : ℝ) ^ (4 * (VKBigG lam) ^ 2)
  have hA_pos : 0 < A := by
    dsimp only [A]
    positivity
  have hlogA : Real.log A ≤ (40 * ρ + 16 * θ + 442) * lam ^ 4 := by
    have hA_log :
        Real.log A =
          (VKBigK lam : ℝ) * Real.log (5 * (r : ℝ)) +
            θ * (VKBigK lam : ℝ) ^ 3 * Real.log (VKBigK lam : ℝ) +
            VKBigLogC2 lam +
            ((4 * (VKBigG lam) ^ 2 : ℕ) : ℝ) * Real.log 2 := by
      dsimp only [A]
      rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_pow, Real.log_rpow hk_pos, Real.log_exp, Real.log_pow]
    linarith [hA_log, hlog1, hlog2, hlog3, hlog4]
  rw [Real.rpow_def_of_pos hA_pos]
  apply Real.exp_le_exp.mpr
  rw [mul_one_div, div_le_iff₀ h2rs_pos]
  calc
    Real.log A ≤ (40 * ρ + 16 * θ + 442) * lam ^ 4 := hlogA
    _ = 10 * (40 * ρ + 16 * θ + 442) * ((1 / 10 : ℝ) * lam ^ 4) := by ring
    _ ≤ 10 * (40 * ρ + 16 * θ + 442) * (2 * (r : ℝ) * (VKBigS lam : ℝ)) := by
      gcongr

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
