import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumSmallLambda
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumMidLambda
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambda

noncomputable section

open scoped BigOperators

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-- Exponential-sum bound of Ford's Theorem 2 in existential-constant form:
there exist absolute constants `C, D > 0` such that for all `N ≥ 2`, `t ≥ N`,
`N < R ≤ 2N` and `0 < u ≤ 1`,
`‖∑_{N < n ≤ R} (n + u)^{-it}‖ ≤ C N^{1 - 1/(D (log t / log N)²)}`. -/
def VKExpSumStatement : Prop :=
  ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
    ∀ (N : ℕ), 2 ≤ N → ∀ t : ℝ, (N : ℝ) ≤ t →
      ∀ (R : ℕ), N < R → R ≤ 2 * N → ∀ u : ℝ, 0 < u → u ≤ 1 →
        ‖∑ n ∈ Finset.Ioc N R, ((n : ℂ) + (u : ℂ)) ^ (-(t : ℂ) * Complex.I)‖
          ≤ C * (N : ℝ) ^ (1 - 1 / (D * (Real.log t / Real.log N) ^ 2))

/-- Assembly of the exponential-sum bound of Ford's Theorem 2 from the three
completed range slices: `1 ≤ λ ≤ 13/5` (`vk_exp_sum_small_lambda`),
`13/5 ≤ λ ≤ 87` (`vk_exp_sum_mid_lambda`) and `λ ≥ 87`
(`vk_exp_sum_large_lambda`), where `λ = log t / log N`. -/
theorem vk_exp_sum_bound : VKExpSumStatement := by
  obtain ⟨Cs, cs, hCs, hcs, hsmall⟩ := vk_exp_sum_small_lambda
  obtain ⟨Cm, cm, hCm, hcm, hmid⟩ := vk_exp_sum_mid_lambda
  obtain ⟨Cl, Dl, hCl, hDl, hlarge⟩ := vk_exp_sum_large_lambda
  have h135sq : (0 : ℝ) < ((13 : ℝ) / 5) ^ 2 := by norm_num
  -- The common saving parameter `D` is chosen large enough that on each of the
  -- two fixed-saving ranges the required saving `1/(D λ²)` is at most the
  -- saving supplied by that slice.
  let D : ℝ := max Dl (max (1 / cs) (1 / (cm * ((13 : ℝ) / 5) ^ 2)))
  have hD : 0 < D := lt_of_lt_of_le hDl (le_max_left _ _)
  let C : ℝ := max Cs (max Cm Cl)
  have hC : 0 < C := lt_of_lt_of_le hCs (le_max_left _ _)
  have hCsC : Cs ≤ C := le_max_left _ _
  have hCmC : Cm ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hClC : Cl ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  have hDlD : Dl ≤ D := le_max_left _ _
  have hDinvcs : 1 / cs ≤ D := le_trans (le_max_left _ _) (le_max_right _ _)
  have hDinvcm : 1 / (cm * ((13 : ℝ) / 5) ^ 2) ≤ D :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨C, D, hC, hD, ?_⟩
  intro N hN t htN R hNR hR2N u hu0 hu1
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hNgt1 : (1 : ℝ) < (N : ℝ) := by linarith
  have hlogNpos : 0 < Real.log (N : ℝ) := Real.log_pos hNgt1
  have hlog_le : Real.log (N : ℝ) ≤ Real.log t := Real.log_le_log hNpos htN
  have hlam1 : (1 : ℝ) ≤ Real.log t / Real.log N := by
    rw [le_div_iff₀ hlogNpos]
    simpa using hlog_le
  have hlam_pos : 0 < Real.log t / Real.log N := lt_of_lt_of_le zero_lt_one hlam1
  have hlam2pos : 0 < (Real.log t / Real.log N) ^ 2 := by positivity
  have hDlam2pos : 0 < D * (Real.log t / Real.log N) ^ 2 := mul_pos hD hlam2pos
  -- Transport a bound with constants `C₀, c₀` to the target constants `C, D`.
  have hmono : ∀ {C₀ c₀ : ℝ}, C₀ ≤ C →
      1 / (D * (Real.log t / Real.log N) ^ 2) ≤ c₀ →
      ‖∑ n ∈ Finset.Ioc N R, ((n : ℂ) + (u : ℂ)) ^ (-(t : ℂ) * Complex.I)‖
        ≤ C₀ * (N : ℝ) ^ (1 - c₀) →
      ‖∑ n ∈ Finset.Ioc N R, ((n : ℂ) + (u : ℂ)) ^ (-(t : ℂ) * Complex.I)‖
        ≤ C * (N : ℝ) ^ (1 - 1 / (D * (Real.log t / Real.log N) ^ 2)) := by
    intro C₀ c₀ hC₀C hc₀c hbound
    have hExp : (N : ℝ) ^ (1 - c₀) ≤
        (N : ℝ) ^ (1 - 1 / (D * (Real.log t / Real.log N) ^ 2)) := by
      apply Real.rpow_le_rpow_of_exponent_le (le_of_lt hNgt1)
      linarith
    have h1 : C₀ * (N : ℝ) ^ (1 - c₀) ≤ C * (N : ℝ) ^ (1 - c₀) :=
      mul_le_mul_of_nonneg_right hC₀C (Real.rpow_nonneg (le_of_lt hNpos) _)
    have h2 : C * (N : ℝ) ^ (1 - c₀) ≤
        C * (N : ℝ) ^ (1 - 1 / (D * (Real.log t / Real.log N) ^ 2)) :=
      mul_le_mul_of_nonneg_left hExp (le_of_lt hC)
    exact le_trans hbound (le_trans h1 h2)
  by_cases hsmallcase : Real.log t / Real.log N ≤ (13 : ℝ) / 5
  · -- Range `1 ≤ λ ≤ 13/5`.
    have hdiv : 1 / (D * (Real.log t / Real.log N) ^ 2) ≤ cs := by
      rw [div_le_iff₀ hDlam2pos]
      have hmul : 1 ≤ cs * D := by
        have h := (div_le_iff₀ hcs).mp hDinvcs
        simpa [mul_comm] using h
      have hlam2 : (1 : ℝ) ≤ (Real.log t / Real.log N) ^ 2 := by nlinarith
      have hprod : 1 ≤ (cs * D) * (Real.log t / Real.log N) ^ 2 :=
        calc (1 : ℝ) = 1 * 1 := by norm_num
          _ ≤ (cs * D) * (Real.log t / Real.log N) ^ 2 :=
              mul_le_mul hmul hlam2 (by norm_num) (by linarith)
      have hgoal : 1 ≤ cs * (D * (Real.log t / Real.log N) ^ 2) := by
        simpa [mul_assoc] using hprod
      exact hgoal
    exact hmono hCsC hdiv (hsmall N hN t htN hsmallcase R hNR hR2N u hu0 hu1)
  · have hlam_ge : (13 : ℝ) / 5 ≤ Real.log t / Real.log N :=
      le_of_lt (lt_of_not_ge hsmallcase)
    by_cases hmidcase : Real.log t / Real.log N ≤ 87
    · -- Range `13/5 ≤ λ ≤ 87`.
      have hdiv : 1 / (D * (Real.log t / Real.log N) ^ 2) ≤ cm := by
        rw [div_le_iff₀ hDlam2pos]
        have hmulD : 1 ≤ D * (cm * ((13 : ℝ) / 5) ^ 2) :=
          (div_le_iff₀ (mul_pos hcm h135sq)).mp hDinvcm
        have hlam2 : ((13 : ℝ) / 5) ^ 2 ≤ (Real.log t / Real.log N) ^ 2 :=
          pow_le_pow_left₀ (by norm_num) hlam_ge 2
        have hprod : D * (cm * ((13 : ℝ) / 5) ^ 2) ≤
            cm * (D * (Real.log t / Real.log N) ^ 2) := by
          calc D * (cm * ((13 : ℝ) / 5) ^ 2) = (cm * D) * ((13 : ℝ) / 5) ^ 2 := by ring
            _ ≤ (cm * D) * (Real.log t / Real.log N) ^ 2 :=
                mul_le_mul_of_nonneg_left hlam2 (by positivity)
            _ = cm * (D * (Real.log t / Real.log N) ^ 2) := by ring
        exact le_trans hmulD hprod
      exact hmono hCmC hdiv (hmid N hN t htN hmidcase hlam_ge R hNR hR2N u hu0 hu1)
    · -- Range `λ ≥ 87`.
      have hlam_ge87 : (87 : ℝ) ≤ Real.log t / Real.log N :=
        le_of_lt (lt_of_not_ge hmidcase)
      have hdiv : 1 / (D * (Real.log t / Real.log N) ^ 2) ≤
          1 / (Dl * (Real.log t / Real.log N) ^ 2) :=
        one_div_le_one_div_of_le (mul_pos hDl hlam2pos)
          (mul_le_mul_of_nonneg_right hDlD (le_of_lt hlam2pos))
      exact hmono hClC hdiv (hlarge N hN t htN hlam_ge87 R hNR hR2N u hu0 hu1)

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
