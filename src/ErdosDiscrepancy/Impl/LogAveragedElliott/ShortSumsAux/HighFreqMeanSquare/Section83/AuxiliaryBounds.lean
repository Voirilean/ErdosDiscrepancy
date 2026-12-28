import Mathlib
import SelbergSieve.Impl.GreenTao.ChenCount.TripleAmbient.Mertens
import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare.Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqHalasz
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound.Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound.HalaszProp.Shiu.MainLarge

/-!
# Auxiliary analytic bounds for MR §8.3 (`M02D7G2`)

This module proves the helper bounds needed in the MR §8.3 exceptional-set `U` estimate:
1. `validIntervals_two_pow_J_le`: `2^J ≤ C (log X)^ε` from `ValidIntervals`;
2. `validIntervals_log_P_J_ge`: `(4 / η) log log X ≤ log (P J)` from `ValidIntervals`;
3. `mrNoIntervalPrimeSum_le_log_ratio`: `mrNoIntervalPrimeSum a P Q X ≤ C (log P / log Q)`
   from `shiu_large` and `Selberg.mertens_prime_reciprocal_interval`.
-/

noncomputable section

open scoped BigOperators Classical
open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.Defs
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound.ShiuAux

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare.Section83

private lemma pow_div_factorial_le_exp {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    a ^ n / (n.factorial : ℝ) ≤ Real.exp a := by
  have h1 := Real.sum_le_exp_of_nonneg ha (n + 1)
  have hmem : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
  have hterm : a ^ n / (n.factorial : ℝ) ≤
      ∑ i ∈ Finset.range (n + 1), a ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (f := fun i => a ^ i / (i.factorial : ℝ)) (fun i _ => by positivity) hmem
  exact hterm.trans h1

private lemma validIntervals_P_mono {η X₀ : ℝ} {P Q : ℕ → ℝ} {J : ℕ}
    (hV : ValidIntervals η X₀ P Q J) :
    ∀ j : ℕ, 1 ≤ j → P 1 ≤ P j := by
  intro j hj
  induction j with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; exact le_rfl
    · have hk1 : 1 ≤ k := by omega
      have h1 : P 1 ≤ P k := ih hk1
      have h2 : P k < Q k := hV.P_lt_Q k hk1
      have h3 : Q k < P (k + 1) := hV.Q_lt_next_P k hk1
      linarith

private lemma validIntervals_factorial_sq_le_log_P {η X₀ : ℝ} {P Q : ℕ → ℝ} {J : ℕ}
    (hV : ValidIntervals η X₀ P Q J) :
    ∀ j : ℕ, 1 ≤ j → (j.factorial : ℝ) ^ 2 ≤ Real.log (P j) := by
  intro j hj
  induction j with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk
      simp only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, one_pow]
      have h10 : Real.exp 1 < 10 := by
        have := Real.exp_one_lt_d9
        linarith
      have hP1 : Real.exp 1 < P 1 := lt_trans h10 hV.P_one_gt
      have hlog := Real.log_lt_log (Real.exp_pos 1) hP1
      rw [Real.log_exp] at hlog
      exact hlog.le
    · have hk1 : 1 ≤ k := by omega
      have hih : (k.factorial : ℝ) ^ 2 ≤ Real.log (P k) := ih hk1
      have hPk_gt10 : 10 < P k := lt_of_lt_of_le hV.P_one_gt (validIntervals_P_mono hV k hk1)
      have hPk_lt_Qk : P k < Q k := hV.P_lt_Q k hk1
      have hlog_Pk_le_Qk : Real.log (P k) ≤ Real.log (Q k) :=
        Real.log_le_log (by linarith) hPk_lt_Qk.le
      have hA2 := hV.A2 (k + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hA2
      have hlog_k1_nonneg : 0 ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ k + 1 by omega))
      have h8_le : 8 * Real.log (P k) ≤
          (η / ((k + 1 : ℕ) : ℝ) ^ 2) * Real.log (P (k + 1)) := by
        linarith
      have hη_pos : 0 < η := hV.eta_pos
      have hη_lt : η < 1 / 6 := hV.eta_lt
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) ^ 2 := by positivity
      have hdiv_pos : 0 < η / ((k + 1 : ℕ) : ℝ) ^ 2 := div_pos hη_pos hk1_pos
      have h8_div : (1 : ℝ) ≤ 8 / η := by
        rw [le_div_iff₀ hη_pos]
        linarith
      have hlog_P_nonneg : 0 ≤ Real.log (P k) := by
        have := le_trans (sq_nonneg (k.factorial : ℝ)) hih
        exact this
      have hstep : ((k + 1 : ℕ) : ℝ) ^ 2 * Real.log (P k) ≤ Real.log (P (k + 1)) := by
        have hmul : ((k + 1 : ℕ) : ℝ) ^ 2 * (8 * Real.log (P k)) ≤
            η * Real.log (P (k + 1)) := by
          have := mul_le_mul_of_nonneg_left h8_le hk1_pos.le
          have hr : ((k + 1 : ℕ) : ℝ) ^ 2 * ((η / ((k + 1 : ℕ) : ℝ) ^ 2) * Real.log (P (k + 1))) =
              η * Real.log (P (k + 1)) := by
            field_simp [hk1_pos.ne']
          linarith
        have hle1 : η * (((k + 1 : ℕ) : ℝ) ^ 2 * Real.log (P k)) ≤
            ((k + 1 : ℕ) : ℝ) ^ 2 * (8 * Real.log (P k)) := by
          have h1 : η ≤ 8 := by linarith
          nlinarith [mul_nonneg hk1_pos.le hlog_P_nonneg]
        have hle2 : η * (((k + 1 : ℕ) : ℝ) ^ 2 * Real.log (P k)) ≤ η * Real.log (P (k + 1)) :=
          le_trans hle1 hmul
        exact le_of_mul_le_mul_left hle2 hη_pos
      calc (((k + 1).factorial : ℕ) : ℝ) ^ 2
          = (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ)) ^ 2 := by
              rw [Nat.factorial_succ, Nat.cast_mul]
        _ = ((k + 1 : ℕ) : ℝ) ^ 2 * (k.factorial : ℝ) ^ 2 := by ring
        _ ≤ ((k + 1 : ℕ) : ℝ) ^ 2 * Real.log (P k) :=
              mul_le_mul_of_nonneg_left hih hk1_pos.le
        _ ≤ Real.log (P (k + 1)) := hstep

/-- Bound `2^J ≤ C * (log X)^ε` from `ValidIntervals`. -/
theorem validIntervals_two_pow_J_le :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (η X₀ X : ℝ) (P Q : ℕ → ℝ) (J : ℕ),
        ValidIntervals η X₀ P Q J → Real.sqrt X ≤ X₀ → X₀ ≤ X → 10 ≤ X →
        (2 : ℝ) ^ J ≤ C * (Real.log X) ^ ε := by
  intro ε hε
  set K : ℕ := Nat.ceil (1 / (4 * ε)) + 1 with hK_def
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hinv_le : (1 : ℝ) / (4 * (K : ℝ)) ≤ ε := by
    have h1 : 1 / (4 * ε) ≤ (K : ℝ) := by
      have := Nat.le_ceil (1 / (4 * ε))
      rw [hK_def]; push_cast; linarith
    have h4ε : 0 < 4 * ε := by linarith
    have h2 : 1 ≤ 4 * ε * (K : ℝ) := by
      rw [div_le_iff₀ h4ε] at h1
      linarith
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (K : ℝ))]
    linarith
  set A : ℝ := (2 : ℝ) ^ K with hA_def
  have hA_nonneg : 0 ≤ A := by positivity
  refine ⟨Real.exp A, Real.exp_pos A, ?_⟩
  intro η X₀ X P Q J hV _ hX₀_le hX10
  have hXpos : 0 < X := by linarith
  have hlogX_gt1 : 1 < Real.log X := by
    have h10 : Real.exp 1 < 10 := by linarith [Real.exp_one_lt_d9]
    have := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h10 hX10)
    rwa [Real.log_exp] at this
  have hlogX_pos : 0 < Real.log X := by linarith
  have hfac_sq : (J.factorial : ℝ) ^ 2 ≤ Real.sqrt (Real.log X) := by
    have h1 := validIntervals_factorial_sq_le_log_P hV J hV.J_one_le
    have hPJ_gt10 : 10 < P J := lt_of_lt_of_le hV.P_one_gt (validIntervals_P_mono hV J hV.J_one_le)
    have h2 : Real.log (P J) ≤ Real.log (Q J) :=
      Real.log_le_log (by linarith) (hV.P_lt_Q J hV.J_one_le).le
    have h3 : Real.log (Q J) ≤ Real.sqrt (Real.log X₀) := by
      have hQpos : 0 < Q J := lt_trans (by linarith) (hV.P_lt_Q J hV.J_one_le)
      have := Real.log_le_log hQpos hV.Q_J_le
      rwa [Real.log_exp] at this
    have h4 : Real.sqrt (Real.log X₀) ≤ Real.sqrt (Real.log X) := by
      have hX₀_pos : 0 < X₀ := lt_of_lt_of_le (Real.sqrt_pos.mpr hXpos) (by assumption)
      exact Real.sqrt_le_sqrt (Real.log_le_log hX₀_pos hX₀_le)
    linarith
  have hfac_le : (J.factorial : ℝ) ≤ (Real.log X) ^ ((1 : ℝ) / 4) := by
    have hsq : (J.factorial : ℝ) ≤ Real.sqrt (Real.sqrt (Real.log X)) := by
      have := Real.sqrt_le_sqrt hfac_sq
      rwa [Real.sqrt_sq (Nat.cast_nonneg _)] at this
    have hrpow : Real.sqrt (Real.sqrt (Real.log X)) = (Real.log X) ^ ((1 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hlogX_pos.le]
      norm_num
    rwa [← hrpow]
  have hpowK : ((2 : ℝ) ^ J) ^ K ≤ Real.exp A * (J.factorial : ℝ) := by
    have h1 : A ^ J / (J.factorial : ℝ) ≤ Real.exp A := pow_div_factorial_le_exp hA_nonneg J
    have hfac_pos : (0 : ℝ) < (J.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos J)
    rw [div_le_iff₀ hfac_pos] at h1
    have hAJ : A ^ J = ((2 : ℝ) ^ J) ^ K := by
      rw [hA_def, ← pow_mul, ← pow_mul, mul_comm]
    rwa [hAJ] at h1
  have hpowK2 : ((2 : ℝ) ^ J) ^ K ≤ (Real.exp A * (Real.log X) ^ ε) ^ K := by
    have h1 : Real.exp A * (J.factorial : ℝ) ≤
        Real.exp A * (Real.log X) ^ ((1 : ℝ) / 4) :=
      mul_le_mul_of_nonneg_left hfac_le (Real.exp_pos A).le
    have h2 : Real.exp A ≤ (Real.exp A) ^ K := by
      have hexp1 : 1 ≤ Real.exp A := Real.one_le_exp hA_nonneg
      calc Real.exp A = (Real.exp A) ^ 1 := (pow_one _).symm
        _ ≤ (Real.exp A) ^ K := pow_le_pow_right₀ hexp1 (by omega)
    have h3 : (Real.log X) ^ ((1 : ℝ) / 4) ≤ ((Real.log X) ^ ε) ^ K := by
      rw [← Real.rpow_natCast ((Real.log X) ^ ε) K, ← Real.rpow_mul hlogX_pos.le]
      refine Real.rpow_le_rpow_of_exponent_le hlogX_gt1.le ?_
      have := mul_le_mul_of_nonneg_right hinv_le hK_pos.le
      have hl : (1 : ℝ) / (4 * (K : ℝ)) * (K : ℝ) = 1 / 4 := by
        field_simp [hK_pos.ne']; ring
      linarith
    calc ((2 : ℝ) ^ J) ^ K ≤ Real.exp A * (J.factorial : ℝ) := hpowK
      _ ≤ Real.exp A * (Real.log X) ^ ((1 : ℝ) / 4) := h1
      _ ≤ (Real.exp A) ^ K * ((Real.log X) ^ ε) ^ K :=
            mul_le_mul h2 h3 (by positivity) (by positivity)
      _ = (Real.exp A * (Real.log X) ^ ε) ^ K := (mul_pow _ _ K).symm
  have hK_ne : K ≠ 0 := by omega
  exact le_of_pow_le_pow_left₀ hK_ne (by positivity) hpowK2

/-- Lower bound `(4 / η) * log (log X) ≤ log (P J)` from `ValidIntervals`. -/
theorem validIntervals_log_P_J_ge :
    ∀ η : ℝ, 0 < η → η < 1 / 6 → ∃ X_min : ℝ, 1 < X_min ∧
      ∀ (X₀ X : ℝ) (P Q : ℕ → ℝ) (J : ℕ),
        ValidIntervals η X₀ P Q J → Real.sqrt X ≤ X₀ → X₀ ≤ X → X_min ≤ X →
        (4 / η) * Real.log (Real.log X) ≤ Real.log (P J) := by
  intro η hη0 _
  set X_min : ℝ := Real.exp (Real.exp 10) with hXmin_def
  have hXmin_gt1 : 1 < X_min := by
    rw [hXmin_def, Real.one_lt_exp_iff]
    exact Real.exp_pos 10
  refine ⟨X_min, hXmin_gt1, ?_⟩
  intro X₀ X P Q J hV hX₀_ge _ hX_ge
  have hXpos : 0 < X := lt_trans (by norm_num) (lt_of_lt_of_le hXmin_gt1 hX_ge)
  have hlogX_ge : Real.exp 10 ≤ Real.log X := by
    have := Real.log_le_log (Real.exp_pos _) hX_ge
    rwa [Real.log_exp] at this
  have hlogX_pos : 0 < Real.log X := lt_of_lt_of_le (Real.exp_pos 10) hlogX_ge
  have hloglogX_ge : 10 ≤ Real.log (Real.log X) := by
    have := Real.log_le_log (Real.exp_pos 10) hlogX_ge
    rwa [Real.log_exp] at this
  have hX₀_pos : 0 < X₀ := lt_of_lt_of_le (Real.sqrt_pos.mpr hXpos) hX₀_ge
  have hlogX₀_ge : Real.log X / 2 ≤ Real.log X₀ := by
    have h1 := Real.log_le_log (Real.sqrt_pos.mpr hXpos) hX₀_ge
    rwa [Real.log_sqrt hXpos.le] at h1
  have hlogX₀_pos : 0 < Real.log X₀ := by linarith
  have hQ_gt : Real.exp (Real.sqrt (Real.log X₀)) < Q (J + 1) := by
    by_contra hle
    push_neg at hle
    have := hV.J_greatest (J + 1) (by omega) hle
    omega
  have hlogQ_gt : Real.sqrt (Real.log X₀) < Real.log (Q (J + 1)) := by
    have := Real.log_lt_log (Real.exp_pos _) hQ_gt
    rwa [Real.log_exp] at this
  have hlogQ_ge_sqrt : Real.sqrt (Real.log X / 2) < Real.log (Q (J + 1)) :=
    lt_of_le_of_lt (Real.sqrt_le_sqrt hlogX₀_ge) hlogQ_gt
  have hloglogQ_ge : (1 / 3 : ℝ) * Real.log (Real.log X) ≤
      Real.log (Real.log (Q (J + 1))) := by
    have h1 : Real.log (Real.sqrt (Real.log X / 2)) ≤
        Real.log (Real.log (Q (J + 1))) :=
      Real.log_le_log (Real.sqrt_pos.mpr (by linarith)) hlogQ_ge_sqrt.le
    rw [Real.log_sqrt (by linarith), Real.log_div hlogX_pos.ne' (by norm_num)] at h1
    have hlog2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    linarith
  have hA1 := hV.A1 (J + 1) (by have := hV.J_one_le; omega)
  simp only [Nat.add_sub_cancel] at hA1
  have hPJ_gt10 : 10 < P J := lt_of_lt_of_le hV.P_one_gt (validIntervals_P_mono hV J hV.J_one_le)
  have hlogPJ_gt1 : 1 < Real.log (P J) := by
    have h10 : Real.exp 1 < 10 := by linarith [Real.exp_one_lt_d9]
    have := Real.log_lt_log (Real.exp_pos 1) (lt_trans h10 hPJ_gt10)
    rwa [Real.log_exp] at this
  have hden_pos : 0 < Real.log (P J) - 1 := by linarith
  have hmul : Real.log (Real.log (Q (J + 1))) ≤
      (η / (4 * ((J + 1 : ℕ) : ℝ) ^ 2)) * (Real.log (P J) - 1) :=
    (div_le_iff₀ hden_pos).mp hA1
  have hJ1_sq : (4 : ℝ) ≤ ((J + 1 : ℕ) : ℝ) ^ 2 := by
    have hJ2 : (2 : ℝ) ≤ ((J + 1 : ℕ) : ℝ) := by
      have := hV.J_one_le
      exact_mod_cast (show 2 ≤ J + 1 by omega)
    nlinarith
  have h4J_pos : 0 < 4 * ((J + 1 : ℕ) : ℝ) ^ 2 := by positivity
  have hstep : (4 * ((J + 1 : ℕ) : ℝ) ^ 2 / η) * Real.log (Real.log (Q (J + 1))) ≤
      Real.log (P J) - 1 := by
    have h1 := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 4 * ((J + 1 : ℕ) : ℝ) ^ 2 / η)
    have hr : 4 * ((J + 1 : ℕ) : ℝ) ^ 2 / η *
        (η / (4 * ((J + 1 : ℕ) : ℝ) ^ 2) * (Real.log (P J) - 1)) = Real.log (P J) - 1 := by
      field_simp [hη0.ne', h4J_pos.ne']; ring
    linarith
  have hcoef : 16 / η ≤ 4 * ((J + 1 : ℕ) : ℝ) ^ 2 / η := by
    exact div_le_div_of_nonneg_right (by linarith) hη0.le
  have hfin : (4 / η) * Real.log (Real.log X) ≤
      (4 * ((J + 1 : ℕ) : ℝ) ^ 2 / η) * Real.log (Real.log (Q (J + 1))) := by
    have h1 : (4 / η) * Real.log (Real.log X) ≤ (16 / η) * ((1 / 3 : ℝ) * Real.log (Real.log X)) := by
      have : (0 : ℝ) ≤ Real.log (Real.log X) / η := by positivity
      calc (4 / η) * Real.log (Real.log X)
          = 4 * (Real.log (Real.log X) / η) := by ring
        _ ≤ (16 / 3 : ℝ) * (Real.log (Real.log X) / η) := by linarith
        _ = (16 / η) * ((1 / 3 : ℝ) * Real.log (Real.log X)) := by ring
    have h2 : (16 / η) * ((1 / 3 : ℝ) * Real.log (Real.log X)) ≤
        (4 * ((J + 1 : ℕ) : ℝ) ^ 2 / η) * Real.log (Real.log (Q (J + 1))) :=
      mul_le_mul hcoef hloglogQ_ge (by positivity) (by positivity)
    exact le_trans h1 h2
  linarith

/-- Sieve bound `mrNoIntervalPrimeSum a P Q X ≤ C * (log P / log Q)` via `shiu_large`
and Mertens' prime reciprocal interval estimate. -/
theorem mrNoIntervalPrimeSum_le_log_ratio :
    ∃ C : ℝ, 0 < C ∧ ∃ X_min : ℝ, 10 ≤ X_min ∧
      ∀ (X P Q : ℝ) (a : ℕ → ℂ),
        X_min ≤ X → 10 ≤ P → P ≤ Q → Q ≤ X → (∀ n, ‖a n‖ ≤ 1) →
        mrNoIntervalPrimeSum a P Q X ≤ C * (Real.log P / Real.log Q) := by
  obtain ⟨Cs, hCs_pos, X₀, hX₀_ge2, hShiu⟩ := shiu_large
  obtain ⟨Cm, hCm_pos, hMert⟩ := Selberg.mertens_prime_reciprocal_interval
  set K : ℝ := 1 / 2 - Real.log (Real.log 2) + Cm / Real.log 2 + Cm / Real.log 10 with hK_def
  refine ⟨4 * Cs * Real.exp K, by positivity, max 10 X₀, le_max_left _ _, ?_⟩
  intro X P Q a hX hP10 hPQ hQX ha
  have hX10 : 10 ≤ X := le_trans (le_max_left _ _) hX
  have hXX₀ : X₀ ≤ X := le_trans (le_max_right _ _) hX
  have hXpos : 0 < X := by linarith
  have hPpos : 0 < P := by linarith
  have hQpos : 0 < Q := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog10_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hlogP_ge : Real.log 10 ≤ Real.log P := Real.log_le_log (by norm_num) hP10
  have hlogP_pos : 0 < Real.log P := lt_of_lt_of_le hlog10_pos hlogP_ge
  have hlogQ_pos : 0 < Real.log Q := lt_of_lt_of_le hlogP_pos (Real.log_le_log hPpos hPQ)
  let g : ℕ → ℝ := fun n => if n = 0 then 0 else if noPrimeFactorIn P Q n then 1 else 0
  have hg_cm : IsCompletelyMultiplicative (fun n => (g n : ℂ)) := by
    refine ⟨?_, ?_⟩
    · simp only [g, one_ne_zero, ↓reduceIte]
      have h1 : noPrimeFactorIn P Q 1 := fun p hp _ _ hdvd => hp.not_dvd_one hdvd
      simp [h1]
    · intro m n hm hn
      have hm0 : m ≠ 0 := by omega
      have hn0 : n ≠ 0 := by omega
      have hmn0 : m * n ≠ 0 := Nat.mul_ne_zero hm0 hn0
      have hiff : noPrimeFactorIn P Q (m * n) ↔ noPrimeFactorIn P Q m ∧ noPrimeFactorIn P Q n := by
        constructor
        · intro h
          exact ⟨fun p hp hPp hpQ hd => h p hp hPp hpQ (dvd_mul_of_dvd_left hd n),
                 fun p hp hPp hpQ hd => h p hp hPp hpQ (dvd_mul_of_dvd_right hd m)⟩
        · rintro ⟨hm', hn'⟩ p hp hPp hpQ hd
          rcases (Nat.Prime.dvd_mul hp).mp hd with h1 | h2
          · exact hm' p hp hPp hpQ h1
          · exact hn' p hp hPp hpQ h2
      dsimp only [g]
      rw [if_neg hmn0, if_neg hm0, if_neg hn0]
      by_cases h1 : noPrimeFactorIn P Q m <;> by_cases h2 : noPrimeFactorIn P Q n
      · rw [if_pos (hiff.mpr ⟨h1, h2⟩), if_pos h1, if_pos h2]; simp
      · rw [if_neg (fun h => h2 (hiff.mp h).2), if_pos h1, if_neg h2]; simp
      · rw [if_neg (fun h => h1 (hiff.mp h).1), if_neg h1, if_pos h2]; simp
      · rw [if_neg (fun h => h1 (hiff.mp h).1), if_neg h1, if_neg h2]; simp
  have hg01 : ∀ n : ℕ, 1 ≤ n → 0 ≤ g n ∧ g n ≤ 1 := by
    intro n hn
    dsimp only [g]
    split_ifs <;> norm_num
  have hsum_le : mrNoIntervalPrimeSum a P Q X ≤
      (2 / X) * ∑ n ∈ Finset.Icc 1 ⌊2 * X⌋₊, g n := by
    unfold mrNoIntervalPrimeSum
    have hflX : (X / 2 : ℝ) ≤ (⌊X⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one X
      linarith
    have hflX_pos : (0 : ℝ) < (⌊X⌋₊ : ℝ) := by linarith
    have hsub : (Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊).filter (fun n => noPrimeFactorIn P Q n) ⊆
        Finset.Icc 1 ⌊2 * X⌋₊ := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      rw [Finset.mem_Icc]
      have h1 : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by norm_num; linarith)
      exact ⟨le_trans h1 hn.1.1, hn.1.2⟩
    calc ∑ n ∈ (Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊).filter (fun n => noPrimeFactorIn P Q n),
            ‖a n‖ ^ 2 / (n : ℝ)
        ≤ ∑ n ∈ (Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊).filter (fun n => noPrimeFactorIn P Q n),
            (2 / X) * g n := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [Finset.mem_filter, Finset.mem_Icc] at hn
          have hn1 : 1 ≤ n := by
            have h1 : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by norm_num; linarith)
            exact le_trans h1 hn.1.1
          have hgn : g n = 1 := by
            dsimp only [g]
            rw [if_neg (by omega), if_pos hn.2]
          rw [hgn, mul_one]
          have hn_ge : X / 2 ≤ (n : ℝ) := le_trans hflX (by exact_mod_cast hn.1.1)
          have ha_sq : ‖a n‖ ^ 2 ≤ 1 := by
            have := ha n
            nlinarith [norm_nonneg (a n)]
          calc ‖a n‖ ^ 2 / (n : ℝ) ≤ 1 / (n : ℝ) :=
                div_le_div_of_nonneg_right ha_sq (by linarith)
            _ ≤ 1 / (X / 2) := one_div_le_one_div_of_le (by linarith) hn_ge
            _ = 2 / X := by ring
      _ ≤ ∑ n ∈ Finset.Icc 1 ⌊2 * X⌋₊, (2 / X) * g n := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
          intro n hn _
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          exact mul_nonneg (by positivity) (hg01 n hn1).1
      _ = (2 / X) * ∑ n ∈ Finset.Icc 1 ⌊2 * X⌋₊, g n := by
          rw [Finset.mul_sum]
  have hshiu_app := hShiu g (2 * X) hg_cm hg01 (by linarith)
  -- Bound the prime reciprocal sum `∑_{p ≤ 2X} g p / p`.
  set S_all := (Finset.Icc 2 ⌊2 * X⌋₊).filter Nat.Prime with hSall_def
  set S_PQ := (Finset.Ioc ⌊P⌋₊ ⌊Q⌋₊).filter Nat.Prime with hSPQ_def
  have hSPQ_sub : S_PQ ⊆ S_all := by
    intro p hp
    rw [hSPQ_def, Finset.mem_filter, Finset.mem_Ioc] at hp
    rw [hSall_def, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hp.2.two_le, ?_⟩, hp.2⟩
    exact le_trans hp.1.2 (Nat.floor_mono (by linarith))
  have hgp_zero_on_PQ : ∀ p ∈ S_PQ, g p = 0 := by
    intro p hp
    rw [hSPQ_def, Finset.mem_filter, Finset.mem_Ioc] at hp
    dsimp only [g]
    rw [if_neg hp.2.ne_zero, if_neg]
    intro hno
    have hPp : P ≤ (p : ℝ) := by
      have h1 : ⌊P⌋₊ + 1 ≤ p := hp.1.1
      have h2 : (⌊P⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast h1
      linarith [Nat.lt_floor_add_one P]
    have hpQ : (p : ℝ) ≤ Q := le_trans (by exact_mod_cast hp.1.2) (Nat.floor_le hQpos.le)
    exact hno p hp.2 hPp hpQ dvd_rfl
  have hprime_sum_le :
      (∑ p ∈ S_all, g p / (p : ℝ)) ≤
        (∑ p ∈ S_all, (1 : ℝ) / (p : ℝ)) - ∑ p ∈ S_PQ, (1 : ℝ) / (p : ℝ) := by
    have hsplit : ∑ p ∈ S_all, g p / (p : ℝ) =
        (∑ p ∈ S_all \ S_PQ, g p / (p : ℝ)) + ∑ p ∈ S_PQ, g p / (p : ℝ) :=
      (Finset.sum_sdiff hSPQ_sub).symm
    have hzero : ∑ p ∈ S_PQ, g p / (p : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [hgp_zero_on_PQ p hp, zero_div]
    rw [hsplit, hzero, add_zero]
    have hle1 : ∑ p ∈ S_all \ S_PQ, g p / (p : ℝ) ≤ ∑ p ∈ S_all \ S_PQ, (1 : ℝ) / (p : ℝ) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hp' := (Finset.mem_sdiff.mp hp).1
      rw [hSall_def, Finset.mem_filter, Finset.mem_Icc] at hp'
      exact div_le_div_of_nonneg_right (hg01 p (by omega)).2 (by positivity)
    have hdiff : (∑ p ∈ S_all \ S_PQ, (1 : ℝ) / (p : ℝ)) =
        (∑ p ∈ S_all, (1 : ℝ) / (p : ℝ)) - ∑ p ∈ S_PQ, (1 : ℝ) / (p : ℝ) := by
      have := Finset.sum_sdiff hSPQ_sub (f := fun p : ℕ => (1 : ℝ) / (p : ℝ))
      linarith
    linarith
  have hSall_bound : (∑ p ∈ S_all, (1 : ℝ) / (p : ℝ)) ≤
      1 / 2 + Real.log (Real.log (2 * X) / Real.log 2) + Cm / Real.log 2 := by
    have h2X_ge2 : (2 : ℝ) ≤ 2 * X := by linarith
    have hm := hMert 2 (2 * X) le_rfl h2X_ge2
    have hm_le : (∑ p ∈ (Finset.Ioc ⌊(2 : ℝ)⌋₊ ⌊2 * X⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
        Real.log (Real.log (2 * X) / Real.log 2) + Cm / Real.log 2 := by
      linarith [(abs_le.mp hm).2]
    have hfl2 : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
    rw [hfl2] at hm_le
    have h2mem : 2 ∈ S_all := by
      rw [hSall_def, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨le_rfl, Nat.le_floor (by norm_num; linarith)⟩, Nat.prime_two⟩
    have hSall_eq : S_all = insert 2 ((Finset.Ioc 2 ⌊2 * X⌋₊).filter Nat.Prime) := by
      ext p
      simp only [hSall_def, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨h2, hle⟩, hp⟩
        by_cases hp2 : p = 2
        · exact Or.inl hp2
        · exact Or.inr ⟨⟨by omega, hle⟩, hp⟩
      · rintro (rfl | ⟨⟨h2, hle⟩, hp⟩)
        · exact ⟨⟨le_rfl, Nat.le_floor (by norm_num; linarith)⟩, Nat.prime_two⟩
        · exact ⟨⟨by omega, hle⟩, hp⟩
    have h2nmem : 2 ∉ (Finset.Ioc 2 ⌊2 * X⌋₊).filter Nat.Prime := by
      simp
    rw [hSall_eq, Finset.sum_insert h2nmem]
    have h12 : (1 : ℝ) / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
    linarith
  have hSPQ_bound : Real.log (Real.log Q / Real.log P) - Cm / Real.log 10 ≤
      ∑ p ∈ S_PQ, (1 : ℝ) / (p : ℝ) := by
    have hm := hMert P Q (by linarith) hPQ
    have hm_ge : Real.log (Real.log Q / Real.log P) - Cm / Real.log P ≤
        ∑ p ∈ S_PQ, (1 : ℝ) / (p : ℝ) := by
      linarith [(abs_le.mp hm).1]
    have hCm_le : Cm / Real.log P ≤ Cm / Real.log 10 :=
      div_le_div_of_nonneg_left hCm_pos.le hlog10_pos hlogP_ge
    linarith
  have hexp_arg : (∑ p ∈ S_all, g p / (p : ℝ)) ≤
      Real.log (Real.log (2 * X)) + Real.log (Real.log P / Real.log Q) + K := by
    have hlog2X_pos : 0 < Real.log (2 * X) := Real.log_pos (by linarith)
    have hlog_div1 : Real.log (Real.log (2 * X) / Real.log 2) =
        Real.log (Real.log (2 * X)) - Real.log (Real.log 2) :=
      Real.log_div hlog2X_pos.ne' hlog2_pos.ne'
    have hlog_div2 : Real.log (Real.log Q / Real.log P) =
        -Real.log (Real.log P / Real.log Q) := by
      rw [← Real.log_inv, inv_div]
    rw [hlog_div1] at hSall_bound
    rw [hlog_div2] at hSPQ_bound
    rw [hK_def]
    linarith
  have hexp_le : Real.exp (∑ p ∈ S_all, g p / (p : ℝ)) ≤
      Real.log (2 * X) * (Real.log P / Real.log Q) * Real.exp K := by
    have hlog2X_pos : 0 < Real.log (2 * X) := Real.log_pos (by linarith)
    have hratio_pos : 0 < Real.log P / Real.log Q := div_pos hlogP_pos hlogQ_pos
    calc Real.exp (∑ p ∈ S_all, g p / (p : ℝ))
        ≤ Real.exp (Real.log (Real.log (2 * X)) + Real.log (Real.log P / Real.log Q) + K) :=
          Real.exp_le_exp.mpr hexp_arg
      _ = Real.exp (Real.log (Real.log (2 * X))) *
            Real.exp (Real.log (Real.log P / Real.log Q)) * Real.exp K := by
          rw [Real.exp_add, Real.exp_add]
      _ = Real.log (2 * X) * (Real.log P / Real.log Q) * Real.exp K := by
          rw [Real.exp_log hlog2X_pos, Real.exp_log hratio_pos]
  have hlog2X_pos : 0 < Real.log (2 * X) := Real.log_pos (by linarith)
  calc mrNoIntervalPrimeSum a P Q X
      ≤ (2 / X) * ∑ n ∈ Finset.Icc 1 ⌊2 * X⌋₊, g n := hsum_le
    _ ≤ (2 / X) * (Cs * (2 * X / Real.log (2 * X)) *
          Real.exp (∑ p ∈ S_all, g p / (p : ℝ))) :=
        mul_le_mul_of_nonneg_left hshiu_app (by positivity)
    _ ≤ (2 / X) * (Cs * (2 * X / Real.log (2 * X)) *
          (Real.log (2 * X) * (Real.log P / Real.log Q) * Real.exp K)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = 4 * Cs * Real.exp K * (Real.log P / Real.log Q) := by
        field_simp [hXpos.ne', hlog2X_pos.ne']
        ring

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare.Section83
