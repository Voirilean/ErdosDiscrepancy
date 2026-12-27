import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.BigLambda
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.MidLambda

noncomputable section

open scoped BigOperators
open Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-- Assembly statement of card `M02D6C2A1CF`: a verbatim copy of the parent
statement `VKExpSumLargeLambdaStatement` of card `M02D6C2A1C` (so this module
does not import the parent file). -/
def VKExpSumLargeLambdaAuxStatement : Prop :=
  ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
    ∀ (N : ℕ), 2 ≤ N → ∀ t : ℝ, (N : ℝ) ≤ t →
      (87 : ℝ) ≤ Real.log t / Real.log N →
      ∀ (R : ℕ), N < R → R ≤ 2 * N → ∀ u : ℝ, 0 < u → u ≤ 1 →
        ‖∑ n ∈ Finset.Ioc N R, ((n : ℂ) + (u : ℂ)) ^ (-(t : ℂ) * Complex.I)‖ ≤
          C * (N : ℝ) ^ (1 - 1 / (D * (Real.log t / Real.log N) ^ 2))

/-- Assembly of the `λ ≥ 87` exponential sum bound from the mid-range bound
(Ford Lemma 5.3, card `M02D6C2A1CE`) and the large-`λ` bound (Ford Lemma 5.2,
card `M02D6C2A1CD`).  The large-`λ` range is split at `N = e^{300 λ²}`; below
that threshold the trivial bound `‖∑‖ ≤ N` suffices. -/
theorem vk_exp_sum_large_lambda_aux : VKExpSumLargeLambdaAuxStatement := by
  obtain ⟨Cmid, Dmid, hCmid_pos, hDmid_pos, hmid⟩ := vk_exp_sum_large_lambda_mid
  obtain ⟨Cbig, Dbig, hCbig_pos, hDbig_pos, hbig⟩ := vk_exp_sum_large_lambda_big
  let D : ℝ := max Dmid Dbig
  have hD_pos : 0 < D := lt_of_lt_of_le hDmid_pos (le_max_left _ _)
  let C : ℝ := max Cmid (max Cbig (Real.exp (300 / D)))
  have hC_pos : 0 < C := lt_of_lt_of_le hCmid_pos (le_max_left _ _)
  have hDmid_le : Dmid ≤ D := le_max_left _ _
  have hDbig_le : Dbig ≤ D := le_max_right _ _
  have hCmid_le : Cmid ≤ C := le_max_left _ _
  have hCbig_le : Cbig ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hCexp_le : Real.exp (300 / D) ≤ C :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  -- Monotonicity in the constants `C`, `D` (using `N ≥ 1` and `λ² > 0`).
  have mono : ∀ {C₁ D₁ : ℝ}, 0 < D₁ → D₁ ≤ D → C₁ ≤ C →
      ∀ (N : ℕ) (t : ℝ) (R : ℕ) (u : ℝ), (1 : ℝ) ≤ (N : ℝ) →
      0 < (Real.log t / Real.log N) ^ 2 →
      ‖∑ n ∈ Finset.Ioc N R, ((n : ℂ) + (u : ℂ)) ^ (-(t : ℂ) * Complex.I)‖ ≤
        C₁ * (N : ℝ) ^ (1 - 1 / (D₁ * (Real.log t / Real.log N) ^ 2)) →
      ‖∑ n ∈ Finset.Ioc N R, ((n : ℂ) + (u : ℂ)) ^ (-(t : ℂ) * Complex.I)‖ ≤
        C * (N : ℝ) ^ (1 - 1 / (D * (Real.log t / Real.log N) ^ 2)) := by
    intro C₁ D₁ hD₁pos hD₁le hC₁le N t R u hN1 hlam2 hbound
    have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
    have hden_le : D₁ * (Real.log t / Real.log N) ^ 2 ≤
        D * (Real.log t / Real.log N) ^ 2 :=
      mul_le_mul_of_nonneg_right hD₁le (le_of_lt hlam2)
    have hinv : 1 / (D * (Real.log t / Real.log N) ^ 2) ≤
        1 / (D₁ * (Real.log t / Real.log N) ^ 2) :=
      one_div_le_one_div_of_le (mul_pos hD₁pos hlam2) hden_le
    have hexp : 1 - 1 / (D₁ * (Real.log t / Real.log N) ^ 2) ≤
        1 - 1 / (D * (Real.log t / Real.log N) ^ 2) := by linarith
    have hpow : (N : ℝ) ^ (1 - 1 / (D₁ * (Real.log t / Real.log N) ^ 2)) ≤
        (N : ℝ) ^ (1 - 1 / (D * (Real.log t / Real.log N) ^ 2)) :=
      Real.rpow_le_rpow_of_exponent_le hN1 hexp
    calc ‖∑ n ∈ Finset.Ioc N R, ((n : ℂ) + (u : ℂ)) ^ (-(t : ℂ) * Complex.I)‖
        ≤ C₁ * (N : ℝ) ^ (1 - 1 / (D₁ * (Real.log t / Real.log N) ^ 2)) := hbound
      _ ≤ C * (N : ℝ) ^ (1 - 1 / (D * (Real.log t / Real.log N) ^ 2)) :=
          mul_le_mul hC₁le hpow (Real.rpow_nonneg (le_of_lt hNpos) _) (le_of_lt hC_pos)
  refine ⟨C, D, hC_pos, hD_pos, ?_⟩
  intro N hN t ht hge87 R hNR hR2N u hu hu1
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have ht1 : (1 : ℝ) < t := lt_of_lt_of_le (by exact_mod_cast (by omega : 1 < N)) ht
  have hlogt_pos : 0 < Real.log t := Real.log_pos ht1
  have hlogN_pos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlam_pos : 0 < Real.log t / Real.log N := div_pos hlogt_pos hlogN_pos
  have hlam_sq_pos : 0 < (Real.log t / Real.log N) ^ 2 := by positivity
  by_cases hcase : Real.log t / Real.log N ≤ 220
  · -- Mid range `87 ≤ λ ≤ 220`: use Ford Lemma 5.3.
    exact mono hDmid_pos hDmid_le hCmid_le N t R u (by exact_mod_cast (by omega : 1 ≤ N))
      hlam_sq_pos (hmid N hN t ht hge87 hcase R hNR hR2N u hu hu1)
  · -- Large range `λ ≥ 220`.
    have hge220 : (220 : ℝ) ≤ Real.log t / Real.log N := le_of_not_ge hcase
    by_cases hNexp : Real.exp (300 * (Real.log t / Real.log N) ^ 2) ≤ (N : ℝ)
    · -- `N ≥ e^{300 λ²}`: use Ford Lemma 5.2.
      exact mono hDbig_pos hDbig_le hCbig_le N t R u (by exact_mod_cast (by omega : 1 ≤ N))
        hlam_sq_pos (hbig N hN t ht hge220 hNexp R hNR hR2N u hu hu1)
    · -- `N < e^{300 λ²}`: trivial bound `‖∑‖ ≤ N` combined with
      -- `N^{1/(D λ²)} < exp(300/D) ≤ C`.
      push_neg at hNexp
      have htriv :
          ‖∑ n ∈ Finset.Ioc N R, ((n : ℂ) + (u : ℂ)) ^ (-(t : ℂ) * Complex.I)‖ ≤
            (N : ℝ) := by
        calc ‖∑ n ∈ Finset.Ioc N R, ((n : ℂ) + (u : ℂ)) ^ (-(t : ℂ) * Complex.I)‖
            ≤ ∑ n ∈ Finset.Ioc N R, ‖((n : ℂ) + (u : ℂ)) ^ (-(t : ℂ) * Complex.I)‖ :=
                norm_sum_le _ _
          _ = ∑ _n ∈ Finset.Ioc N R, (1 : ℝ) := by
                refine Finset.sum_congr rfl ?_
                intro n hn
                have hnN : N < n := (Finset.mem_Ioc.mp hn).1
                have hnpos_nat : 0 < n := by omega
                have hnpos : (0 : ℝ) < (n : ℝ) + u := by
                  have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos_nat
                  linarith
                have hz : ((n : ℂ) + (u : ℂ)) = (((n : ℝ) + u : ℝ) : ℂ) := by
                  push_cast
                  ring
                have hz_ne : (((n : ℝ) + u : ℝ) : ℂ) ≠ 0 := by
                  exact_mod_cast (ne_of_gt hnpos)
                rw [hz, Complex.cpow_def_of_ne_zero hz_ne]
                have hlog :
                    Complex.log (((n : ℝ) + u : ℝ) : ℂ) =
                      ((Real.log ((n : ℝ) + u) : ℝ) : ℂ) :=
                  (Complex.ofReal_log (le_of_lt hnpos)).symm
                rw [hlog]
                have hmul :
                    ((Real.log ((n : ℝ) + u) : ℝ) : ℂ) * (-(t : ℂ) * Complex.I) =
                      ((-(t * Real.log ((n : ℝ) + u)) : ℝ) : ℂ) * Complex.I := by
                  push_cast
                  ring
                rw [hmul, Complex.norm_exp_ofReal_mul_I]
          _ = ((R - N : ℕ) : ℝ) := by
                rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
          _ ≤ (N : ℝ) := by
                have hRN : R - N ≤ N := by omega
                exact_mod_cast hRN
      have ha_pos : 0 < 1 / (D * (Real.log t / Real.log N) ^ 2) := by positivity
      have hNpow_lt :
          (N : ℝ) ^ (1 / (D * (Real.log t / Real.log N) ^ 2)) <
            (Real.exp (300 * (Real.log t / Real.log N) ^ 2)) ^
              (1 / (D * (Real.log t / Real.log N) ^ 2)) :=
        Real.rpow_lt_rpow (le_of_lt hNpos) hNexp ha_pos
      have hexp_eq :
          (Real.exp (300 * (Real.log t / Real.log N) ^ 2)) ^
              (1 / (D * (Real.log t / Real.log N) ^ 2)) = Real.exp (300 / D) := by
        rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
        congr 1
        have hlam2_ne : (Real.log t / Real.log N) ^ 2 ≠ 0 := ne_of_gt hlam_sq_pos
        have hD_ne : D ≠ 0 := ne_of_gt hD_pos
        field_simp
        ring
      have hNpow_le : (N : ℝ) ^ (1 / (D * (Real.log t / Real.log N) ^ 2)) ≤ C :=
        le_trans (le_of_lt (hexp_eq ▸ hNpow_lt)) hCexp_le
      have hNeq : (N : ℝ) =
          (N : ℝ) ^ (1 / (D * (Real.log t / Real.log N) ^ 2)) *
            (N : ℝ) ^ (1 - 1 / (D * (Real.log t / Real.log N) ^ 2)) := by
        rw [← Real.rpow_add hNpos]
        have hsum : 1 / (D * (Real.log t / Real.log N) ^ 2) +
            (1 - 1 / (D * (Real.log t / Real.log N) ^ 2)) = 1 := by ring
        rw [hsum, Real.rpow_one]
      calc ‖∑ n ∈ Finset.Ioc N R, ((n : ℂ) + (u : ℂ)) ^ (-(t : ℂ) * Complex.I)‖
          ≤ (N : ℝ) := htriv
        _ = (N : ℝ) ^ (1 / (D * (Real.log t / Real.log N) ^ 2)) *
              (N : ℝ) ^ (1 - 1 / (D * (Real.log t / Real.log N) ^ 2)) := hNeq
        _ ≤ C * (N : ℝ) ^ (1 - 1 / (D * (Real.log t / Real.log N) ^ 2)) :=
            mul_le_mul_of_nonneg_right hNpow_le (Real.rpow_nonneg (le_of_lt hNpos) _)

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
