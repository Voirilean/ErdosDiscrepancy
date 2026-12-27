import Mathlib
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumMidLambdaAux.KusminLandau
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumMidLambdaAux.LogPhaseDiff
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumMidLambdaAux.IteratedWeyl

set_option maxHeartbeats 1600000

noncomputable section

open scoped BigOperators

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-- The `13/5 ≤ log t / log N ≤ 87` slice of the exponential-sum bound in Ford's Theorem 2:
there exist `C, c > 0` such that
`‖∑_{N < n ≤ R} (n + u)^{-it}‖ ≤ C N^{1-c}` for `N ≥ 2`, `t ≥ N`,
`13/5 ≤ log t / log N ≤ 87`, `N < R ≤ 2N` and `0 < u ≤ 1`. -/
def VKExpSumMidLambdaStatement : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (N : ℕ), 2 ≤ N → ∀ t : ℝ, (N : ℝ) ≤ t →
      Real.log t / Real.log N ≤ 87 →
      (13 : ℝ) / 5 ≤ Real.log t / Real.log N →
      ∀ (R : ℕ), N < R → R ≤ 2 * N → ∀ u : ℝ, 0 < u → u ≤ 1 →
        ‖∑ n ∈ Finset.Ioc N R,
            ((n : ℂ) + (u : ℂ)) ^ (-(t : ℂ) * Complex.I)‖
          ≤ C * (N : ℝ) ^ (1 - c)

/-- `(n + u)^{-it} = e(logPhase t u n)` for `n ≥ 1`, `u > 0`. -/
lemma cpow_eq_expPhase_logPhase {n : ℕ} {u t : ℝ} (hn : 1 ≤ n) (hu : 0 < u) :
    ((n : ℂ) + (u : ℂ)) ^ (-(t : ℂ) * Complex.I)
      = expPhase (logPhase t u n) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsum_pos : (0 : ℝ) < (n : ℝ) + u := by linarith
  have hz : ((n : ℂ) + (u : ℂ)) = (((n : ℝ) + u : ℝ) : ℂ) := by push_cast; ring
  have hz_ne : ((n : ℂ) + (u : ℂ)) ≠ 0 := by
    rw [hz]
    exact_mod_cast (ne_of_gt hsum_pos)
  rw [Complex.cpow_def_of_ne_zero hz_ne]
  have hlog : Complex.log ((n : ℂ) + (u : ℂ))
      = ((Real.log ((n : ℝ) + u) : ℝ) : ℂ) := by
    rw [hz]
    exact (Complex.ofReal_log (le_of_lt hsum_pos)).symm
  rw [hlog]
  unfold expPhase logPhase
  congr 1
  push_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp [hpi]
  ring

/-- Rewriting the exponential sum of the target in terms of `expPhase`. -/
lemma sum_cpow_eq (N R : ℕ) (t u : ℝ) (hN : 2 ≤ N) (hu : 0 < u) :
    (∑ n ∈ Finset.Ioc N R, ((n : ℂ) + (u : ℂ)) ^ (-(t : ℂ) * Complex.I))
      = ∑ n ∈ Finset.Ioc N R, expPhase (logPhase t u n) := by
  refine Finset.sum_congr rfl ?_
  intro n hn
  have hnN : N < n := (Finset.mem_Ioc.mp hn).1
  exact cpow_eq_expPhase_logPhase (by omega) hu

/-- Trivial bound for a sum of `expPhase` values over `(N, R]`. -/
lemma norm_sum_expPhase_le (f : ℝ → ℝ) (N R : ℕ) :
    ‖∑ n ∈ Finset.Ioc N R, expPhase (f n)‖ ≤ ((R - N : ℕ) : ℝ) := by
  calc
    ‖∑ n ∈ Finset.Ioc N R, expPhase (f n)‖
        ≤ ∑ n ∈ Finset.Ioc N R, ‖expPhase (f n)‖ := norm_sum_le _ _
    _ = ∑ _n ∈ Finset.Ioc N R, (1 : ℝ) := by
          refine Finset.sum_congr rfl ?_
          intro n _
          exact norm_expPhase _
    _ = ((R - N : ℕ) : ℝ) := by
          rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]

/-- The parameter `c_r = (1/(2 U_r))^{1/r}/2` used for the choice `H = ⌊c_r N^θ⌋`. -/
private def coeffC (r : ℕ) : ℝ :=
  (1 / (2 * LogPhaseDerivUpper r)) ^ ((1 : ℝ) / (r : ℝ)) / 2

private lemma coeffC_pos {r : ℕ} (hr : 1 ≤ r) : 0 < coeffC r := by
  unfold coeffC
  have hf : (0 : ℝ) < (Nat.factorial r : ℝ) := by exact_mod_cast Nat.factorial_pos r
  have hU : 0 < LogPhaseDerivUpper r := by
    unfold LogPhaseDerivUpper
    positivity
  have hbase : 0 < 1 / (2 * LogPhaseDerivUpper r) := by positivity
  have hexp : 0 < (1 : ℝ) / (r : ℝ) := by positivity
  have hpow : 0 < (1 / (2 * LogPhaseDerivUpper r)) ^ ((1 : ℝ) / (r : ℝ)) :=
    Real.rpow_pos_of_pos hbase _
  positivity

private lemma one_div_two_LogPhaseDerivUpper (r : ℕ) :
    1 / (2 * LogPhaseDerivUpper r) = Real.pi / (Nat.factorial r : ℝ) := by
  unfold LogPhaseDerivUpper
  have hf : (Nat.factorial r : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos r).ne'
  field_simp [Real.pi_ne_zero, hf]
  ring

private lemma coeffC_le_half {r : ℕ} (hr : 3 ≤ r) : coeffC r ≤ 1 / 2 := by
  unfold coeffC
  rw [one_div_two_LogPhaseDerivUpper]
  have hfact_ge : (Nat.factorial 3 : ℝ) ≤ (Nat.factorial r : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega : 3 ≤ r)
  have hfact3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
  have hpi4 : Real.pi ≤ 4 := le_of_lt Real.pi_lt_four
  have hfact_pos : (0 : ℝ) < (Nat.factorial r : ℝ) := by exact_mod_cast Nat.factorial_pos r
  have hratio_le : Real.pi / (Nat.factorial r : ℝ) ≤ 1 := by
    apply (div_le_one hfact_pos).2
    linarith
  have hratio_nonneg : 0 ≤ Real.pi / (Nat.factorial r : ℝ) := by positivity
  have hexp_nonneg : 0 ≤ (1 : ℝ) / (r : ℝ) := by positivity
  have hpow_le : (Real.pi / (Nat.factorial r : ℝ)) ^ ((1 : ℝ) / (r : ℝ)) ≤ 1 := by
    calc (Real.pi / (Nat.factorial r : ℝ)) ^ ((1 : ℝ) / (r : ℝ))
        ≤ (1 : ℝ) ^ ((1 : ℝ) / (r : ℝ)) :=
          Real.rpow_le_rpow hratio_nonneg hratio_le hexp_nonneg
      _ = 1 := Real.one_rpow _
  linarith

private lemma coeffC_ge {r : ℕ} (hr3 : 3 ≤ r) (hr87 : r ≤ 87) :
    (1 : ℝ) / 174 ≤ coeffC r := by
  unfold coeffC
  rw [one_div_two_LogPhaseDerivUpper]
  have hrpos : 0 < r := by omega
  have hrR : 0 < (r : ℝ) := by exact_mod_cast hrpos
  have hfact_pos : 0 < (Nat.factorial r : ℝ) := by exact_mod_cast Nat.factorial_pos r
  have hfact_le : (Nat.factorial r : ℝ) ≤ (r : ℝ) ^ r := by
    exact_mod_cast Nat.factorial_le_pow r
  have hrpow_pos : 0 < (r : ℝ) ^ r := pow_pos hrR r
  have hpi_ge : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hstep1 : (1 : ℝ) / (r : ℝ) ^ r ≤ 1 / (Nat.factorial r : ℝ) :=
    one_div_le_one_div_of_le hfact_pos hfact_le
  have hstep2 : (1 : ℝ) / (Nat.factorial r : ℝ) ≤ Real.pi / (Nat.factorial r : ℝ) := by
    exact div_le_div_of_nonneg_right hpi_ge hfact_pos.le
  have hratio_ge : (1 : ℝ) / (r : ℝ) ^ r ≤ Real.pi / (Nat.factorial r : ℝ) :=
    le_trans hstep1 hstep2
  have hpow_ge :
      ((1 : ℝ) / (r : ℝ) ^ r) ^ ((1 : ℝ) / (r : ℝ))
        ≤ (Real.pi / (Nat.factorial r : ℝ)) ^ ((1 : ℝ) / (r : ℝ)) := by
    apply Real.rpow_le_rpow (by positivity) hratio_ge (by positivity)
  have hleft : ((1 : ℝ) / (r : ℝ) ^ r) ^ ((1 : ℝ) / (r : ℝ)) = (1 : ℝ) / (r : ℝ) := by
    have hbase : (1 : ℝ) / (r : ℝ) ^ r = ((1 : ℝ) / (r : ℝ)) ^ r := by
      rw [one_div_pow]
    rw [hbase, ← Real.rpow_natCast]
    rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 / (r : ℝ))]
    have hmul : ((r : ℕ) : ℝ) * ((1 : ℝ) / (r : ℝ)) = 1 := by
      have hne : (r : ℝ) ≠ 0 := ne_of_gt hrR
      field_simp
    rw [hmul, Real.rpow_one]
  rw [hleft] at hpow_ge
  have hhalf : (1 : ℝ) / (r : ℝ) / 2 = 1 / (2 * (r : ℝ)) := by
    field_simp [ne_of_gt hrR]
    ring
  have hbound : 1 / (2 * (r : ℝ)) ≥ (1 : ℝ) / 174 := by
    have h : (2 : ℝ) * (r : ℝ) ≤ 174 := by
      have : 2 * r ≤ 174 := by omega
      exact_mod_cast this
    exact one_div_le_one_div_of_le (by positivity) h
  calc (1 : ℝ) / 174 ≤ 1 / (2 * (r : ℝ)) := hbound
    _ = (1 : ℝ) / (r : ℝ) / 2 := hhalf.symm
    _ ≤ (Real.pi / (Nat.factorial r : ℝ)) ^ ((1 : ℝ) / (r : ℝ)) / 2 := by
        linarith


/-- Elementary fact: log grows slower than any positive power. -/
private lemma exists_log_le_rpow {a : ℝ} (ha : 0 < a) :
    ∃ N0 : ℝ, 1 ≤ N0 ∧ ∀ x : ℝ, N0 ≤ x → Real.log x ≤ x ^ a := by
  let b : ℝ := 2 / a
  have hbpos : 0 < b := by dsimp [b]; positivity
  refine ⟨max 1 (b ^ b), le_max_left _ _, ?_⟩
  intro x hx
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hx_ge_b : b ^ b ≤ x := le_trans (le_max_right _ _) hx
  let y : ℝ := x ^ (a / 2)
  have hy_pos : 0 < y := Real.rpow_pos_of_pos hxpos _
  have hy_ge_b : b ≤ y := by
    dsimp [y]
    have hpow : (b ^ b) ^ (a / 2) ≤ x ^ (a / 2) :=
      Real.rpow_le_rpow (le_of_lt (Real.rpow_pos_of_pos hbpos b)) hx_ge_b (by positivity)
    have hleft : (b ^ b) ^ (a / 2) = b := by
      rw [← Real.rpow_mul (le_of_lt hbpos)]
      have hmul : b * (a / 2) = 1 := by
        dsimp [b]
        field_simp [ne_of_gt ha]
      rw [hmul, Real.rpow_one]
    rwa [hleft] at hpow
  have hlogy : Real.log x = b * Real.log y := by
    have hlog := Real.log_rpow hxpos (a / 2)
    dsimp [y]
    rw [hlog]
    dsimp [b]
    field_simp [ne_of_gt ha]
    ring
  have hlog_le : Real.log y ≤ y := by
    have h := Real.log_le_sub_one_of_pos hy_pos
    linarith
  have hmul_le : b * Real.log y ≤ b * y :=
    mul_le_mul_of_nonneg_left hlog_le (le_of_lt hbpos)
  have hb_le_y : b * y ≤ y * y :=
    mul_le_mul_of_nonneg_right hy_ge_b (le_of_lt hy_pos)
  have hysq : y * y = x ^ a := by
    dsimp [y]
    have h1 : x ^ (a / 2) * x ^ (a / 2) = x ^ (a / 2 + a / 2) := by
      rw [← Real.rpow_add hxpos]
    rw [h1]
    have : a / 2 + a / 2 = a := by ring
    rw [this]
  calc Real.log x = b * Real.log y := hlogy
    _ ≤ b * y := hmul_le
    _ ≤ y * y := hb_le_y
    _ = x ^ a := hysq

/-- Uniform lower bound constant for `LogPhaseDerivLower`. -/
private def Lmin : ℝ := 1 / (2 * Real.pi * (3 : ℝ) ^ 88)

private lemma Lmin_pos : 0 < Lmin := by
  unfold Lmin
  positivity

private lemma Lmin_le_LogPhaseDerivLower {r : ℕ} (hr87 : r ≤ 87) :
    Lmin ≤ LogPhaseDerivLower r := by
  unfold Lmin LogPhaseDerivLower
  have hfact_ge1 : (1 : ℝ) ≤ (Nat.factorial r : ℝ) := by
    have := Nat.factorial_pos r
    exact_mod_cast this
  have hpow_le : (3 : ℝ) ^ (r + 1) ≤ (3 : ℝ) ^ 88 := by
    apply pow_le_pow_right₀ (by norm_num)
    omega
  have hden_pos : 0 < 2 * Real.pi * (3 : ℝ) ^ (r + 1) := by positivity
  have hden_le : 2 * Real.pi * (3 : ℝ) ^ (r + 1) ≤ 2 * Real.pi * (3 : ℝ) ^ 88 := by
    nlinarith [Real.pi_pos]
  have h1 : 1 / (2 * Real.pi * (3 : ℝ) ^ 88)
      ≤ 1 / (2 * Real.pi * (3 : ℝ) ^ (r + 1)) :=
    one_div_le_one_div_of_le hden_pos hden_le
  have h2 : 1 / (2 * Real.pi * (3 : ℝ) ^ (r + 1))
      ≤ (Nat.factorial r : ℝ) / (2 * Real.pi * (3 : ℝ) ^ (r + 1)) :=
    div_le_div_of_nonneg_right hfact_ge1 (by positivity)
  exact le_trans h1 h2

private lemma list_sum_le_length_mul {H : ℕ} :
    ∀ {l : List ℕ}, (∀ h ∈ l, h ≤ H) → l.sum ≤ l.length * H := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons a l ih =>
      intro hle
      have ha : a ≤ H := hle a (by simp)
      have hl : ∀ h ∈ l, h ≤ H := fun h hh => hle h (by simp [hh])
      have hih := ih hl
      rw [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

private lemma shiftProd_le_pow {H : ℕ} {hs : List ℕ}
    (hpos : ∀ h ∈ hs, 1 ≤ h) (hle : ∀ h ∈ hs, h ≤ H) :
    shiftProd hs ≤ (H : ℝ) ^ hs.length := by
  induction hs with
  | nil => simp [shiftProd]
  | cons a l ih =>
      have ha_le : (a : ℝ) ≤ (H : ℝ) := by exact_mod_cast hle a (by simp)
      have hpos_l : ∀ h ∈ l, 1 ≤ h := fun h hh => hpos h (by simp [hh])
      have hle_l : ∀ h ∈ l, h ≤ H := fun h hh => hle h (by simp [hh])
      have hih := ih hpos_l hle_l
      have hprod_nonneg : 0 ≤ shiftProd l := shiftProd_nonneg hpos_l
      have h1 : (a : ℝ) * shiftProd l ≤ (H : ℝ) * shiftProd l :=
        mul_le_mul_of_nonneg_right ha_le hprod_nonneg
      have h2 : (H : ℝ) * shiftProd l ≤ (H : ℝ) * (H : ℝ) ^ l.length :=
        mul_le_mul_of_nonneg_left hih (Nat.cast_nonneg H)
      have h_eq : shiftProd (a :: l) = (a : ℝ) * shiftProd l := shiftProd_cons' a l
      rw [h_eq]
      calc shiftProd (a :: l) ≤ (H : ℝ) * (H : ℝ) ^ l.length := le_trans h1 h2
        _ = (H : ℝ) ^ (a :: l).length := by
            rw [List.length_cons, pow_succ]
            ring

private lemma coeffC_pow {r : ℕ} (hr : 1 ≤ r) :
    coeffC r ^ r = 1 / ((2 : ℝ) ^ (r + 1) * LogPhaseDerivUpper r) := by
  unfold coeffC
  have hU : 0 < LogPhaseDerivUpper r := by
    unfold LogPhaseDerivUpper
    have hf : (0 : ℝ) < (Nat.factorial r : ℝ) := by exact_mod_cast Nat.factorial_pos r
    positivity
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hA : 0 < 1 / (2 * LogPhaseDerivUpper r) := by positivity
  have hpow : ((1 / (2 * LogPhaseDerivUpper r)) ^ ((1 : ℝ) / (r : ℝ))) ^ r
      = 1 / (2 * LogPhaseDerivUpper r) := by
    rw [← Real.rpow_natCast]
    rw [← Real.rpow_mul (le_of_lt hA)]
    have hmul : ((1 : ℝ) / (r : ℝ)) * (r : ℝ) = 1 := by
      field_simp [ne_of_gt hrR]
    rw [hmul, Real.rpow_one]
  have hdiv : ((1 / (2 * LogPhaseDerivUpper r)) ^ ((1 : ℝ) / (r : ℝ)) / 2) ^ r
      = ((1 / (2 * LogPhaseDerivUpper r)) ^ ((1 : ℝ) / (r : ℝ))) ^ r / (2 : ℝ) ^ r := by
    rw [div_pow]
  rw [hdiv, hpow]
  have h2 : (2 : ℝ) ^ (r + 1) = (2 : ℝ) ^ r * 2 := by rw [pow_succ]
  rw [h2]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ r := pow_pos (by norm_num) r
  field_simp [ne_of_gt hU, ne_of_gt h2pos]
  ring

private lemma coeffC_pow_mul_upper_le_half {r : ℕ} (hr : 1 ≤ r) :
    coeffC r ^ r * LogPhaseDerivUpper r ≤ 1 / 2 := by
  have hU : 0 < LogPhaseDerivUpper r := by
    unfold LogPhaseDerivUpper
    have hf : (0 : ℝ) < (Nat.factorial r : ℝ) := by exact_mod_cast Nat.factorial_pos r
    positivity
  have hval : coeffC r ^ r * LogPhaseDerivUpper r = 1 / (2 : ℝ) ^ (r + 1) := by
    rw [coeffC_pow hr]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (r + 1) := pow_pos (by norm_num) _
    field_simp [ne_of_gt hU, ne_of_gt h2pos]
    ring
  rw [hval]
  have hge : (2 : ℝ) ≤ (2 : ℝ) ^ (r + 1) := by
    have h1 : (2 : ℝ) ^ (1 : ℕ) ≤ (2 : ℝ) ^ (r + 1) := by
      apply pow_le_pow_right₀ (by norm_num)
      omega
    simpa using h1
  exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hge

private lemma le_floor_of_two_le_mul {x : ℝ} (hx : 2 ≤ x) :
    x / 2 ≤ (Nat.floor x : ℝ) := by
  have h := Nat.lt_floor_add_one x
  linarith

private def cZero : ℝ := 1 / (2 : ℝ) ^ 100

private lemma cZero_pos : 0 < cZero := by
  unfold cZero
  positivity

private lemma theta_div_two_pow_ge {r : ℕ} {θ : ℝ} (hr1 : 1 ≤ r) (hr87 : r ≤ 87)
    (hθ : (1 : ℝ) / 87 ≤ θ) : (1 : ℝ) / (2 : ℝ) ^ 94 ≤ θ / (2 : ℝ) ^ r := by
  have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := pow_pos (by norm_num) r
  have h2r_le : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ 87 := by
    apply pow_le_pow_right₀ (by norm_num)
    omega
  have hθ' : (1 : ℝ) / 87 / (2 : ℝ) ^ r ≤ θ / (2 : ℝ) ^ r := by
    apply div_le_div_of_nonneg_right hθ h2r_pos.le
  have hmul_le : 87 * (2 : ℝ) ^ r ≤ (2 : ℝ) ^ 94 := by
    have h1 : 87 * (2 : ℝ) ^ r ≤ 87 * (2 : ℝ) ^ 87 := by
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) 87]
    have h2 : 87 * (2 : ℝ) ^ 87 ≤ 128 * (2 : ℝ) ^ 87 := by
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) 87]
    have h3 : (128 : ℝ) * (2 : ℝ) ^ 87 = (2 : ℝ) ^ 94 := by
      calc (128 : ℝ) * (2 : ℝ) ^ 87 = (2 : ℝ) ^ 7 * (2 : ℝ) ^ 87 := by norm_num
        _ = (2 : ℝ) ^ (7 + 87) := by rw [pow_add]
        _ = (2 : ℝ) ^ 94 := by norm_num
    linarith
  have hbase : (1 : ℝ) / (2 : ℝ) ^ 94 ≤ (1 : ℝ) / 87 / (2 : ℝ) ^ r := by
    have h1 : (1 : ℝ) / (2 : ℝ) ^ 94 ≤ 1 / (87 * (2 : ℝ) ^ r) := by
      apply one_div_le_one_div_of_le (by positivity) hmul_le
    have h2 : 1 / (87 * (2 : ℝ) ^ r) = (1 : ℝ) / 87 / (2 : ℝ) ^ r := by
      field_simp [ne_of_gt h2r_pos]
    rwa [h2] at h1
  exact le_trans hbase hθ'

private lemma ratio_r_div_two_pow_le_one (r : ℕ) :
    (r : ℝ) / (2 : ℝ) ^ r ≤ 1 := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ r := pow_pos (by norm_num) r
  have hle : (r : ℝ) ≤ (2 : ℝ) ^ r := by
    have h := Nat.lt_two_pow_self (n := r)
    exact_mod_cast le_of_lt h
  exact (div_le_one h2pos).2 hle

/-- Positive constant `1/348 = (1/174)/2`, a uniform lower bound for `c_r/2`. -/
private def cLow : ℝ := 1 / 348

private lemma cLow_pos : 0 < cLow := by
  unfold cLow
  norm_num

/-- `K = 2/√cLow`. -/
private def Kc : ℝ := 2 / Real.sqrt cLow

private lemma Kc_pos : 0 < Kc := by
  unfold Kc
  have h : 0 < Real.sqrt cLow := Real.sqrt_pos.mpr cLow_pos
  positivity

/-- Constant `D` dominating `(16/L_min) * (2/cLow)^r`. -/
private def Dc : ℝ := max 1 (16 / Lmin) * max 1 ((2 / cLow) ^ (87 : ℕ))

private lemma Dc_pos : 0 < Dc := by
  unfold Dc
  have h1 : 0 < 16 / Lmin := div_pos (by norm_num) Lmin_pos
  have h2 : 0 < (2 / cLow) ^ (87 : ℕ) :=
    pow_pos (div_pos (by norm_num) cLow_pos) _
  exact mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _))

/-- Final explicit constant for the main branch. -/
private def Cres : ℝ := 8 * 87 * max 1 Kc + 8 * Dc + 87

private lemma Cres_pos : 0 < Cres := by
  unfold Cres
  have hK : 0 < max 1 Kc := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hD : 0 < Dc := Dc_pos
  positivity

private lemma cZero_le_inv_two_pow_94 : cZero ≤ (1 : ℝ) / (2 : ℝ) ^ 94 := by
  unfold cZero
  apply one_div_le_one_div_of_le (by positivity)
  exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : 94 ≤ 100)

private lemma term1_bound {r N H : ℕ} {θ M : ℝ}
    (hr1 : 1 ≤ r) (hr87 : r ≤ 87)
    (hNpos : 0 < (N : ℝ))
    (hM0 : 0 ≤ M) (hMle : M ≤ (N : ℝ))
    (hHpos : 0 < (H : ℝ))
    (hHlow : cLow * (N : ℝ) ^ θ ≤ (H : ℝ))
    (hθ : (1 : ℝ) / 87 ≤ θ) :
    8 * (r : ℝ) * M * (2 / Real.sqrt (H : ℝ)) ^ ((1 : ℝ) / (2 : ℝ) ^ (r - 1))
      ≤ 8 * 87 * max 1 Kc * (N : ℝ) ^ (1 - cZero) := by
  have hNnat : 0 < N := by exact_mod_cast hNpos
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNnat
  have hNnonneg : (0 : ℝ) ≤ (N : ℝ) := le_of_lt hNpos
  -- Step 1: `2/√H ≤ Kc * N^{-θ/2}`
  have hsqrt_le : Real.sqrt (cLow * (N : ℝ) ^ θ) ≤ Real.sqrt (H : ℝ) :=
    Real.sqrt_le_sqrt hHlow
  have hsqrt_eq : Real.sqrt (cLow * (N : ℝ) ^ θ) = Real.sqrt cLow * (N : ℝ) ^ (θ / 2) := by
    rw [Real.sqrt_mul (le_of_lt cLow_pos)]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNnonneg]
    ring_nf
  have hden_pos : 0 < Real.sqrt cLow * (N : ℝ) ^ (θ / 2) := by
    have h1 : 0 < Real.sqrt cLow := Real.sqrt_pos.mpr cLow_pos
    have h2 : 0 < (N : ℝ) ^ (θ / 2) := Real.rpow_pos_of_pos hNpos _
    positivity
  have hsqrtH_pos : 0 < Real.sqrt (H : ℝ) := Real.sqrt_pos.mpr hHpos
  have h2sqrt : 2 / Real.sqrt (H : ℝ) ≤ Kc * (N : ℝ) ^ (-(θ / 2)) := by
    have hle : Real.sqrt cLow * (N : ℝ) ^ (θ / 2) ≤ Real.sqrt (H : ℝ) := by
      rw [← hsqrt_eq]
      exact hsqrt_le
    calc 2 / Real.sqrt (H : ℝ) ≤ 2 / (Real.sqrt cLow * (N : ℝ) ^ (θ / 2)) :=
          div_le_div_of_nonneg_left (by norm_num) hden_pos hle
      _ = Kc * (N : ℝ) ^ (-(θ / 2)) := by
          unfold Kc
          rw [Real.rpow_neg hNnonneg]
          have hNpow_ne : (N : ℝ) ^ (θ / 2) ≠ 0 :=
            ne_of_gt (Real.rpow_pos_of_pos hNpos _)
          have hsc_le : Real.sqrt cLow ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr cLow_pos)
          field_simp [hden_pos.ne', hNpow_ne, hsc_le]
  -- Step 2: raise to `a = 1/2^(r-1)`
  let a : ℝ := (1 : ℝ) / (2 : ℝ) ^ (r - 1)
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have hbase_nonneg : 0 ≤ 2 / Real.sqrt (H : ℝ) := by positivity
  have hpow_le : (2 / Real.sqrt (H : ℝ)) ^ a ≤ (Kc * (N : ℝ) ^ (-(θ / 2))) ^ a :=
    Real.rpow_le_rpow hbase_nonneg h2sqrt (le_of_lt ha_pos)
  have hKpow_le : Kc ^ a ≤ max 1 Kc := by
    by_cases hK1 : 1 ≤ Kc
    · calc Kc ^ a ≤ Kc ^ (1 : ℝ) := by
            apply Real.rpow_le_rpow_of_exponent_le hK1
            dsimp [a]
            rw [div_le_one (by positivity)]
            exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
        _ = Kc := Real.rpow_one Kc
        _ ≤ max 1 Kc := le_max_right _ _
    · have hK_le1 : Kc ≤ 1 := le_of_not_ge hK1
      have hKnn : 0 ≤ Kc := le_of_lt Kc_pos
      have hle1 : Kc ^ a ≤ 1 := by
        calc Kc ^ a ≤ (1 : ℝ) ^ a := Real.rpow_le_rpow hKnn hK_le1 (le_of_lt ha_pos)
          _ = 1 := Real.one_rpow a
      exact le_trans hle1 (le_max_left _ _)
  have hmul_rpow : (Kc * (N : ℝ) ^ (-(θ / 2))) ^ a
      = Kc ^ a * ((N : ℝ) ^ (-(θ / 2))) ^ a :=
    Real.mul_rpow (le_of_lt Kc_pos) (Real.rpow_nonneg hNnonneg _)
  have hNpow_rpow : ((N : ℝ) ^ (-(θ / 2))) ^ a = (N : ℝ) ^ (-(θ / 2) * a) := by
    rw [← Real.rpow_mul hNnonneg]
  have ha_eq : (θ / 2) * a = θ / (2 : ℝ) ^ r := by
    dsimp [a]
    have hpow2 : (2 : ℝ) * (2 : ℝ) ^ (r - 1) = (2 : ℝ) ^ r := by
      conv_rhs => rw [show r = (r - 1) + 1 from (Nat.sub_add_cancel hr1).symm]
      rw [pow_succ']
    have h1ne : (2 : ℝ) ^ r ≠ 0 := ne_of_gt (pow_pos (by norm_num) r)
    have h2ne : (2 : ℝ) ^ (r - 1) ≠ 0 := ne_of_gt (pow_pos (by norm_num) (r - 1))
    field_simp [h1ne, h2ne, hpow2]
  have hexp_ge : (1 : ℝ) / (2 : ℝ) ^ 94 ≤ (θ / 2) * a := by
    rw [ha_eq]
    exact theta_div_two_pow_ge hr1 hr87 hθ
  have hexp_neg_le : -(θ / 2) * a ≤ -((1 : ℝ) / (2 : ℝ) ^ 94) := by
    have : (θ / 2) * a ≥ (1 : ℝ) / (2 : ℝ) ^ 94 := hexp_ge
    linarith
  have hNexp_le : (N : ℝ) ^ (-(θ / 2) * a) ≤ (N : ℝ) ^ (-((1 : ℝ) / (2 : ℝ) ^ 94)) :=
    Real.rpow_le_rpow_of_exponent_le hN1 hexp_neg_le
  have hpow_final : (2 / Real.sqrt (H : ℝ)) ^ a
      ≤ max 1 Kc * (N : ℝ) ^ (-((1 : ℝ) / (2 : ℝ) ^ 94)) := by
    calc (2 / Real.sqrt (H : ℝ)) ^ a
        ≤ (Kc * (N : ℝ) ^ (-(θ / 2))) ^ a := hpow_le
      _ = Kc ^ a * ((N : ℝ) ^ (-(θ / 2))) ^ a := hmul_rpow
      _ = Kc ^ a * (N : ℝ) ^ (-(θ / 2) * a) := by rw [hNpow_rpow]
      _ ≤ (max 1 Kc) * (N : ℝ) ^ (-(θ / 2) * a) := by
            exact mul_le_mul_of_nonneg_right hKpow_le
              (Real.rpow_nonneg (le_of_lt hNpos) _)
      _ ≤ (max 1 Kc) * (N : ℝ) ^ (-((1 : ℝ) / (2 : ℝ) ^ 94)) := by
            exact mul_le_mul_of_nonneg_left hNexp_le (le_of_lt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
  -- Step 3: combine with `8 r M ≤ 8·87·N`
  have hr87R : (r : ℝ) ≤ 87 := by exact_mod_cast hr87
  have h8rM : 8 * (r : ℝ) * M ≤ 8 * 87 * (N : ℝ) := by
    have hmul : (r : ℝ) * M ≤ 87 * (N : ℝ) :=
      mul_le_mul hr87R hMle hM0 (by norm_num)
    nlinarith
  have h8rM_nonneg : 0 ≤ 8 * (r : ℝ) * M := by
    have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    positivity
  have hstep1 : 8 * (r : ℝ) * M * (2 / Real.sqrt (H : ℝ)) ^ a
      ≤ (8 * 87 * (N : ℝ)) * (max 1 Kc * (N : ℝ) ^ (-((1 : ℝ) / (2 : ℝ) ^ 94))) := by
    exact mul_le_mul h8rM hpow_final
      (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 / Real.sqrt (H : ℝ)) a)
      (by positivity)
  have hstep2 : (8 * 87 * (N : ℝ)) * (max 1 Kc * (N : ℝ) ^ (-((1 : ℝ) / (2 : ℝ) ^ 94)))
      = 8 * 87 * max 1 Kc * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-((1 : ℝ) / (2 : ℝ) ^ 94))) := by
    rw [Real.rpow_one]
    ring
  have hcombine : (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-((1 : ℝ) / (2 : ℝ) ^ 94))
      = (N : ℝ) ^ (1 - (1 : ℝ) / (2 : ℝ) ^ 94) := by
    rw [← Real.rpow_add hNpos]
    ring_nf
  have hscale : (N : ℝ) ^ (1 - (1 : ℝ) / (2 : ℝ) ^ 94) ≤ (N : ℝ) ^ (1 - cZero) := by
    apply Real.rpow_le_rpow_of_exponent_le hN1
    have := cZero_le_inv_two_pow_94
    linarith
  calc 8 * (r : ℝ) * M * (2 / Real.sqrt (H : ℝ)) ^ a
      ≤ (8 * 87 * (N : ℝ)) * (max 1 Kc * (N : ℝ) ^ (-((1 : ℝ) / (2 : ℝ) ^ 94))) := hstep1
    _ = 8 * 87 * max 1 Kc * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-((1 : ℝ) / (2 : ℝ) ^ 94))) := hstep2
    _ = 8 * 87 * max 1 Kc * (N : ℝ) ^ (1 - (1 : ℝ) / (2 : ℝ) ^ 94) := by rw [hcombine]
    _ ≤ 8 * 87 * max 1 Kc * (N : ℝ) ^ (1 - cZero) := by
          exact mul_le_mul_of_nonneg_left hscale (by positivity)

private lemma cZero_le_inv_two_pow {m : ℕ} (hm : m ≤ 100) :
    cZero ≤ (1 : ℝ) / (2 : ℝ) ^ m := by
  unfold cZero
  apply one_div_le_one_div_of_le (by positivity)
  exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm

private lemma pow_le_max_pow_87 {x : ℝ} (hx : 0 ≤ x) {r : ℕ} (hr : r ≤ 87) :
    x ^ r ≤ max 1 (x ^ 87) := by
  by_cases h1 : 1 ≤ x
  · calc x ^ r ≤ x ^ 87 := pow_le_pow_right₀ h1 hr
      _ ≤ max 1 (x ^ 87) := le_max_right _ _
  · have hx1 : x ≤ 1 := le_of_not_ge h1
    calc x ^ r ≤ 1 ^ r := pow_le_pow_left₀ hx hx1 r
      _ = 1 := one_pow r
      _ ≤ max 1 (x ^ 87) := le_max_left _ _


private lemma term2_bound {r N H : ℕ} {θ del M : ℝ}
    (hr1 : 1 ≤ r) (hr87 : r ≤ 87)
    (hNpos : 0 < (N : ℝ))
    (hM0 : 0 ≤ M) (hMle : M ≤ (N : ℝ))
    (hHpos : 0 < (H : ℝ)) (hHge1 : (1 : ℝ) ≤ (H : ℝ))
    (hHleN : (H : ℝ) ≤ (N : ℝ))
    (hlogN2 : 2 ≤ Real.log (N : ℝ))
    (hlogNsmall : Real.log (N : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ 88))
    (hHlow : cLow * (N : ℝ) ^ θ ≤ (H : ℝ))
    (hθr : θ * (r : ℝ) = del) :
    2 * (4 * M) ^ ((1 : ℝ) - 1 / (2 : ℝ) ^ r) *
      (((16 / (LogPhaseDerivLower r * (N : ℝ) ^ (-del))) *
          ((2 + Real.log (H : ℝ)) / (H : ℝ)) ^ r) ^ ((1 : ℝ) / (2 : ℝ) ^ r))
        ≤ 8 * Dc * (N : ℝ) ^ (1 - cZero) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    have hNnat : 0 < N := by exact_mod_cast hNpos
    exact_mod_cast hNnat
  have hNnonneg : (0 : ℝ) ≤ (N : ℝ) := le_of_lt hNpos
  have hLr_pos : 0 < LogPhaseDerivLower r :=
    lt_of_lt_of_le Lmin_pos (Lmin_le_LogPhaseDerivLower hr87)
  let e : ℝ := (1 : ℝ) - 1 / (2 : ℝ) ^ r
  let b : ℝ := (1 : ℝ) / (2 : ℝ) ^ r
  have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := pow_pos (by norm_num) r
  have hb_pos : 0 < b := by dsimp [b]; positivity
  have hb_le_one : b ≤ 1 := by
    dsimp [b]
    have h2r_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    exact (div_le_one h2r_pos).2 h2r_ge1
  have he_nonneg : 0 ≤ e := by dsimp [e]; linarith
  -- Step 1: bound the bracket base
  have hlogH_le : Real.log (H : ℝ) ≤ Real.log (N : ℝ) := Real.log_le_log hHpos hHleN
  have hlogH_nonneg : 0 ≤ Real.log (H : ℝ) := Real.log_nonneg hHge1
  have hnum_le : 2 + Real.log (H : ℝ) ≤ 2 * Real.log (N : ℝ) := by linarith
  have hnum_nonneg : 0 ≤ 2 + Real.log (H : ℝ) := by linarith
  have hdenH_pos : 0 < cLow * (N : ℝ) ^ θ := by
    have h1 : 0 < cLow := cLow_pos
    have h2 : 0 < (N : ℝ) ^ θ := Real.rpow_pos_of_pos hNpos θ
    positivity
  have hfrac1 : (2 + Real.log (H : ℝ)) / (H : ℝ)
      ≤ (2 * Real.log (N : ℝ)) / (H : ℝ) :=
    div_le_div_of_nonneg_right hnum_le (le_of_lt hHpos)
  have hfrac2 : (2 * Real.log (N : ℝ)) / (H : ℝ)
      ≤ (2 * Real.log (N : ℝ)) / (cLow * (N : ℝ) ^ θ) :=
    div_le_div_of_nonneg_left (by linarith) hdenH_pos hHlow
  have hfrac_eq : (2 * Real.log (N : ℝ)) / (cLow * (N : ℝ) ^ θ)
      = (2 / cLow) * Real.log (N : ℝ) * (N : ℝ) ^ (-θ) := by
    rw [Real.rpow_neg hNnonneg]
    have hNth_ne : (N : ℝ) ^ θ ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hNpos θ)
    field_simp [cLow_pos.ne', hNth_ne]
  have hfrac : (2 + Real.log (H : ℝ)) / (H : ℝ)
      ≤ (2 / cLow) * Real.log (N : ℝ) * (N : ℝ) ^ (-θ) := by
    calc (2 + Real.log (H : ℝ)) / (H : ℝ)
        ≤ (2 * Real.log (N : ℝ)) / (H : ℝ) := hfrac1
      _ ≤ (2 * Real.log (N : ℝ)) / (cLow * (N : ℝ) ^ θ) := hfrac2
      _ = (2 / cLow) * Real.log (N : ℝ) * (N : ℝ) ^ (-θ) := hfrac_eq
  have hfrac_nonneg : 0 ≤ (2 + Real.log (H : ℝ)) / (H : ℝ) :=
    div_nonneg hnum_nonneg (le_of_lt hHpos)
  have hpow_le : ((2 + Real.log (H : ℝ)) / (H : ℝ)) ^ r
      ≤ ((2 / cLow) * Real.log (N : ℝ) * (N : ℝ) ^ (-θ)) ^ r :=
    pow_le_pow_left₀ hfrac_nonneg hfrac r
  have hpow_eq : ((2 / cLow) * Real.log (N : ℝ) * (N : ℝ) ^ (-θ)) ^ r
      = (2 / cLow) ^ r * (Real.log (N : ℝ)) ^ r * ((N : ℝ) ^ (-θ)) ^ r := by
    rw [mul_pow, mul_pow]
  have hNtheta_pow : ((N : ℝ) ^ (-θ)) ^ r = (N : ℝ) ^ (-del) := by
    rw [← Real.rpow_natCast]
    rw [← Real.rpow_mul hNnonneg]
    congr 1
    linarith
  have hpowN : ((2 + Real.log (H : ℝ)) / (H : ℝ)) ^ r
      ≤ (2 / cLow) ^ r * (Real.log (N : ℝ)) ^ r * (N : ℝ) ^ (-del) := by
    calc ((2 + Real.log (H : ℝ)) / (H : ℝ)) ^ r
        ≤ ((2 / cLow) * Real.log (N : ℝ) * (N : ℝ) ^ (-θ)) ^ r := hpow_le
      _ = (2 / cLow) ^ r * (Real.log (N : ℝ)) ^ r * ((N : ℝ) ^ (-θ)) ^ r := hpow_eq
      _ = (2 / cLow) ^ r * (Real.log (N : ℝ)) ^ r * (N : ℝ) ^ (-del) := by rw [hNtheta_pow]
  have h16rho_eq : 16 / (LogPhaseDerivLower r * (N : ℝ) ^ (-del))
      = (16 / LogPhaseDerivLower r) * (N : ℝ) ^ del := by
    rw [Real.rpow_neg hNnonneg del]
    have hNdel_pos : 0 < (N : ℝ) ^ del := Real.rpow_pos_of_pos hNpos del
    field_simp [ne_of_gt hLr_pos, ne_of_gt hNdel_pos]
  have hNdel_ne : (N : ℝ) ^ del ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hNpos del)
  have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) := by linarith
  have h2c_nonneg : 0 ≤ 2 / cLow := div_nonneg (by norm_num) (le_of_lt cLow_pos)
  have hpowN_nonneg : 0 ≤ (2 / cLow) ^ r * (Real.log (N : ℝ)) ^ r * (N : ℝ) ^ (-del) := by
    have h1 : 0 ≤ (2 / cLow) ^ r := pow_nonneg h2c_nonneg r
    have h2 : 0 ≤ (Real.log (N : ℝ)) ^ r := pow_nonneg hlogN_nonneg r
    have h3 : 0 ≤ (N : ℝ) ^ (-del) := Real.rpow_nonneg (le_of_lt hNpos) _
    positivity
  have hBr_step : (16 / (LogPhaseDerivLower r * (N : ℝ) ^ (-del)))
        * ((2 + Real.log (H : ℝ)) / (H : ℝ)) ^ r
      ≤ (16 / LogPhaseDerivLower r) * (2 / cLow) ^ r * (Real.log (N : ℝ)) ^ r := by
    calc (16 / (LogPhaseDerivLower r * (N : ℝ) ^ (-del)))
          * ((2 + Real.log (H : ℝ)) / (H : ℝ)) ^ r
        = ((16 / LogPhaseDerivLower r) * (N : ℝ) ^ del)
            * ((2 + Real.log (H : ℝ)) / (H : ℝ)) ^ r := by rw [h16rho_eq]
      _ ≤ ((16 / LogPhaseDerivLower r) * (N : ℝ) ^ del)
            * ((2 / cLow) ^ r * (Real.log (N : ℝ)) ^ r * (N : ℝ) ^ (-del)) := by
            apply mul_le_mul_of_nonneg_left hpowN
            have h1 : 0 < 16 / LogPhaseDerivLower r := div_pos (by norm_num) hLr_pos
            have h2 : 0 < (N : ℝ) ^ del := Real.rpow_pos_of_pos hNpos del
            positivity
      _ = (16 / LogPhaseDerivLower r) * (2 / cLow) ^ r * (Real.log (N : ℝ)) ^ r := by
            rw [Real.rpow_neg hNnonneg del]
            have hcancel : (N : ℝ) ^ del * ((N : ℝ) ^ del)⁻¹ = 1 :=
              mul_inv_cancel₀ hNdel_ne
            calc ((16 / LogPhaseDerivLower r) * (N : ℝ) ^ del)
                  * ((2 / cLow) ^ r * (Real.log (N : ℝ)) ^ r * ((N : ℝ) ^ del)⁻¹)
                = ((16 / LogPhaseDerivLower r) * ((2 / cLow) ^ r * (Real.log (N : ℝ)) ^ r))
                    * ((N : ℝ) ^ del * ((N : ℝ) ^ del)⁻¹) := by ring
              _ = (16 / LogPhaseDerivLower r) * ((2 / cLow) ^ r * (Real.log (N : ℝ)) ^ r) := by
                    rw [hcancel, mul_one]
              _ = (16 / LogPhaseDerivLower r) * (2 / cLow) ^ r * (Real.log (N : ℝ)) ^ r := by ring
  have h16_le : 16 / LogPhaseDerivLower r ≤ 16 / Lmin :=
    div_le_div_of_nonneg_left (by norm_num) Lmin_pos (Lmin_le_LogPhaseDerivLower hr87)
  have hx_nonneg : 0 ≤ 2 / cLow := div_nonneg (by norm_num) (le_of_lt cLow_pos)
  have hx_le : (2 / cLow) ^ r ≤ max 1 ((2 / cLow) ^ (87 : ℕ)) :=
    pow_le_max_pow_87 hx_nonneg hr87
  have h16max : 16 / Lmin ≤ max 1 (16 / Lmin) := le_max_right _ _
  have hBr_le : (16 / (LogPhaseDerivLower r * (N : ℝ) ^ (-del)))
        * ((2 + Real.log (H : ℝ)) / (H : ℝ)) ^ r
      ≤ Dc * (Real.log (N : ℝ)) ^ r := by
    calc (16 / (LogPhaseDerivLower r * (N : ℝ) ^ (-del)))
          * ((2 + Real.log (H : ℝ)) / (H : ℝ)) ^ r
        ≤ (16 / LogPhaseDerivLower r) * (2 / cLow) ^ r * (Real.log (N : ℝ)) ^ r := hBr_step
      _ ≤ (16 / Lmin) * (2 / cLow) ^ r * (Real.log (N : ℝ)) ^ r := by
            have hlogpow_nonneg : 0 ≤ (Real.log (N : ℝ)) ^ r := pow_nonneg hlogN_nonneg r
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h16_le (pow_nonneg hx_nonneg r)) hlogpow_nonneg
      _ ≤ max 1 (16 / Lmin) * max 1 ((2 / cLow) ^ (87 : ℕ)) * (Real.log (N : ℝ)) ^ r := by
            have hlogpow_nonneg : 0 ≤ (Real.log (N : ℝ)) ^ r := pow_nonneg hlogN_nonneg r
            have hmax_nonneg : 0 ≤ max 1 (16 / Lmin) := by
              have := le_max_left (1 : ℝ) (16 / Lmin)
              linarith
            have hmul := mul_le_mul h16max hx_le (pow_nonneg hx_nonneg r) hmax_nonneg
            exact mul_le_mul_of_nonneg_right hmul hlogpow_nonneg
      _ = Dc * (Real.log (N : ℝ)) ^ r := rfl
  -- Step 2: take the `1/2^r` power and bound by `Dc * log N`
  have hBr_nonneg : 0 ≤ (16 / (LogPhaseDerivLower r * (N : ℝ) ^ (-del)))
        * ((2 + Real.log (H : ℝ)) / (H : ℝ)) ^ r := by
    have h1 : 0 < 16 / (LogPhaseDerivLower r * (N : ℝ) ^ (-del)) := by
      have hden : 0 < LogPhaseDerivLower r * (N : ℝ) ^ (-del) :=
        mul_pos hLr_pos (Real.rpow_pos_of_pos hNpos (-del))
      positivity
    have h2 : 0 ≤ ((2 + Real.log (H : ℝ)) / (H : ℝ)) ^ r := pow_nonneg hfrac_nonneg r
    positivity
  have hBrpow : ((16 / (LogPhaseDerivLower r * (N : ℝ) ^ (-del)))
        * ((2 + Real.log (H : ℝ)) / (H : ℝ)) ^ r) ^ b
      ≤ (Dc * (Real.log (N : ℝ)) ^ r) ^ b :=
    Real.rpow_le_rpow hBr_nonneg hBr_le (le_of_lt hb_pos)
  have hDc_ge1 : 1 ≤ Dc := by
    unfold Dc
    have h1 : 1 ≤ max 1 (16 / Lmin) := le_max_left _ _
    have h2 : 1 ≤ max 1 ((2 / cLow) ^ (87 : ℕ)) := le_max_left _ _
    calc (1 : ℝ) = 1 * 1 := by norm_num
      _ ≤ max 1 (16 / Lmin) * max 1 ((2 / cLow) ^ (87 : ℕ)) :=
          mul_le_mul h1 h2 (by norm_num) (by linarith)
  have hDcpow_le : Dc ^ b ≤ Dc := by
    calc Dc ^ b ≤ Dc ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hDc_ge1 hb_le_one
      _ = Dc := Real.rpow_one Dc
  have hlogpow_rpow : ((Real.log (N : ℝ)) ^ r) ^ b
      = (Real.log (N : ℝ)) ^ ((r : ℝ) * b) := by
    rw [← Real.rpow_natCast]
    rw [← Real.rpow_mul hlogN_nonneg]
  have hlogN1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by linarith
  have hrb_le : (r : ℝ) * b ≤ 1 := by
    dsimp [b]
    have h := ratio_r_div_two_pow_le_one r
    calc (r : ℝ) * (1 / (2 : ℝ) ^ r) = (r : ℝ) / (2 : ℝ) ^ r := by ring
      _ ≤ 1 := h
  have hlogpow_le : (Real.log (N : ℝ)) ^ ((r : ℝ) * b) ≤ Real.log (N : ℝ) := by
    calc (Real.log (N : ℝ)) ^ ((r : ℝ) * b)
        ≤ (Real.log (N : ℝ)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hlogN1 hrb_le
      _ = Real.log (N : ℝ) := Real.rpow_one _
  have hBrpow_le : ((16 / (LogPhaseDerivLower r * (N : ℝ) ^ (-del)))
        * ((2 + Real.log (H : ℝ)) / (H : ℝ)) ^ r) ^ b
      ≤ Dc * Real.log (N : ℝ) := by
    calc ((16 / (LogPhaseDerivLower r * (N : ℝ) ^ (-del)))
          * ((2 + Real.log (H : ℝ)) / (H : ℝ)) ^ r) ^ b
        ≤ (Dc * (Real.log (N : ℝ)) ^ r) ^ b := hBrpow
      _ = Dc ^ b * ((Real.log (N : ℝ)) ^ r) ^ b := by
            rw [Real.mul_rpow (le_of_lt Dc_pos) (pow_nonneg hlogN_nonneg r)]
      _ = Dc ^ b * (Real.log (N : ℝ)) ^ ((r : ℝ) * b) := by rw [hlogpow_rpow]
      _ ≤ Dc * Real.log (N : ℝ) := by
            exact mul_le_mul hDcpow_le hlogpow_le
              (Real.rpow_nonneg hlogN_nonneg _) (le_of_lt Dc_pos)
  -- Step 3: bound `(4M)^e ≤ 4 N^e`
  have h4M_nonneg : 0 ≤ 4 * M := by linarith
  have h4M_le : 4 * M ≤ 4 * (N : ℝ) := by linarith
  have hpow4_le : (4 * M) ^ e ≤ (4 * (N : ℝ)) ^ e :=
    Real.rpow_le_rpow h4M_nonneg h4M_le he_nonneg
  have h4eq : (4 * (N : ℝ)) ^ e = (4 : ℝ) ^ e * (N : ℝ) ^ e :=
    Real.mul_rpow (by norm_num) (le_of_lt hNpos)
  have h4e_le : (4 : ℝ) ^ e ≤ 4 := by
    calc (4 : ℝ) ^ e ≤ (4 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp [e]; linarith)
      _ = 4 := Real.rpow_one 4
  have hpow4_final : (4 * M) ^ e ≤ 4 * (N : ℝ) ^ e := by
    calc (4 * M) ^ e ≤ (4 * (N : ℝ)) ^ e := hpow4_le
      _ = (4 : ℝ) ^ e * (N : ℝ) ^ e := h4eq
      _ ≤ 4 * (N : ℝ) ^ e :=
          mul_le_mul_of_nonneg_right h4e_le (Real.rpow_nonneg (le_of_lt hNpos) e)
  -- Step 4: combine and absorb `log N`
  have hNe_nonneg : 0 ≤ (N : ℝ) ^ e := Real.rpow_nonneg hNnonneg e
  have hBrpow_nonneg : 0 ≤ Dc * Real.log (N : ℝ) :=
    mul_nonneg (le_of_lt Dc_pos) hlogN_nonneg
  have hstep1 : 2 * (4 * M) ^ e
        * (((16 / (LogPhaseDerivLower r * (N : ℝ) ^ (-del)))
            * ((2 + Real.log (H : ℝ)) / (H : ℝ)) ^ r) ^ b)
      ≤ 2 * (4 * (N : ℝ) ^ e) * (Dc * Real.log (N : ℝ)) := by
    have hprod := mul_le_mul hpow4_final hBrpow_le
      (Real.rpow_nonneg hBr_nonneg b) (by positivity)
    linarith
  have hstep2 : 2 * (4 * (N : ℝ) ^ e) * (Dc * Real.log (N : ℝ))
      = 8 * Dc * ((N : ℝ) ^ e * Real.log (N : ℝ)) := by ring
  have hpow_add : (N : ℝ) ^ e * Real.log (N : ℝ)
      ≤ (N : ℝ) ^ e * (N : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ 88) :=
    mul_le_mul_of_nonneg_left hlogNsmall hNe_nonneg
  have hNadd : (N : ℝ) ^ e * (N : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ 88)
      = (N : ℝ) ^ (e + (1 : ℝ) / (2 : ℝ) ^ 88) := by
    rw [← Real.rpow_add hNpos]
  have h2r_le87 : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ 87 := by
    apply pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    omega
  have hinv87 : (1 : ℝ) / (2 : ℝ) ^ 87 ≤ (1 : ℝ) / (2 : ℝ) ^ r :=
    one_div_le_one_div_of_le h2r_pos h2r_le87
  have hexp_le : e + (1 : ℝ) / (2 : ℝ) ^ 88 ≤ 1 - cZero := by
    have hcz : cZero ≤ (1 : ℝ) / (2 : ℝ) ^ 88 := cZero_le_inv_two_pow (m := 88) (by norm_num)
    dsimp [e]
    linarith
  have hNadd_le : (N : ℝ) ^ (e + (1 : ℝ) / (2 : ℝ) ^ 88) ≤ (N : ℝ) ^ (1 - cZero) :=
    Real.rpow_le_rpow_of_exponent_le hN1 hexp_le
  have hscale : 8 * Dc * ((N : ℝ) ^ e * Real.log (N : ℝ))
      ≤ 8 * Dc * (N : ℝ) ^ (1 - cZero) := by
    apply mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact le_trans hpow_add (le_trans (le_of_eq hNadd) hNadd_le)
  calc 2 * (4 * M) ^ e
        * (((16 / (LogPhaseDerivLower r * (N : ℝ) ^ (-del)))
            * ((2 + Real.log (H : ℝ)) / (H : ℝ)) ^ r) ^ b)
      ≤ 2 * (4 * (N : ℝ) ^ e) * (Dc * Real.log (N : ℝ)) := hstep1
    _ = 8 * Dc * ((N : ℝ) ^ e * Real.log (N : ℝ)) := hstep2
    _ ≤ 8 * Dc * (N : ℝ) ^ (1 - cZero) := hscale

private lemma LogPhaseDerivUpper_pos (r : ℕ) : 0 < LogPhaseDerivUpper r := by
  unfold LogPhaseDerivUpper
  have hf : (0 : ℝ) < (Nat.factorial r : ℝ) := by exact_mod_cast Nat.factorial_pos r
  positivity

/-- For `N ≥ N₀` (an absolute threshold) and parameters in the range
`13/5 ≤ log t / log N ≤ 87`, the exponential sum is bounded by `Cres * N^{1 - cZero}`. -/
private lemma large_N_bound :
    ∃ N0 : ℝ, 1 ≤ N0 ∧
      ∀ (N : ℕ) (t : ℝ) (R : ℕ) (u : ℝ),
        N0 ≤ (N : ℝ) → 2 ≤ N → (N : ℝ) ≤ t →
        Real.log t / Real.log N ≤ 87 →
        (13 : ℝ) / 5 ≤ Real.log t / Real.log N →
        N < R → R ≤ 2 * N → 0 < u → u ≤ 1 →
        ‖∑ n ∈ Finset.Ioc N R, ((n : ℂ) + (u : ℂ)) ^ (-(t : ℂ) * Complex.I)‖
          ≤ Cres * (N : ℝ) ^ (1 - cZero) := by
  obtain ⟨Nlg, hNlg1, hNlg⟩ :=
    exists_log_le_rpow (a := (1 : ℝ) / (2 : ℝ) ^ 88) (by positivity)
  let Ntheta : ℝ := (348 : ℝ) ^ (87 : ℕ)
  have hNtheta_pos : 0 < Ntheta := by dsimp [Ntheta]; positivity
  let N0 : ℝ := 1 + Real.exp 2 + Ntheta + Nlg + 3
  have hexp2_pos : 0 < Real.exp 2 := Real.exp_pos 2
  have hN0_ge1 : 1 ≤ N0 := by dsimp [N0]; linarith
  have hN0_exp : Real.exp 2 ≤ N0 := by dsimp [N0]; linarith
  have hN0_theta : Ntheta ≤ N0 := by dsimp [N0]; linarith
  have hN0_lg : Nlg ≤ N0 := by dsimp [N0]; linarith
  refine ⟨N0, hN0_ge1, ?_⟩
  intro N t R u hN0le hN ht hlam_le87 hlam_ge135 hNR hR2N hu hu1
  have hN2real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
  have hNnonneg : (0 : ℝ) ≤ (N : ℝ) := le_of_lt hNpos
  have hlogN_pos : 0 < Real.log (N : ℝ) := by
    apply Real.log_pos
    have : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
    exact this
  have hlogN_ge2 : (2 : ℝ) ≤ Real.log (N : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos 2) (le_trans hN0_exp hN0le)
    simpa [Real.log_exp] using h
  have hlogN_small : Real.log (N : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ 88) :=
    hNlg (N : ℝ) (le_trans hN0_lg hN0le)
  -- slope, rounding, and the exponents `del`, `θ`
  let lam : ℝ := Real.log t / Real.log (N : ℝ)
  have hlam_ge : (13 : ℝ) / 5 ≤ lam := hlam_ge135
  have hlam_le : lam ≤ 87 := hlam_le87
  have hlam_pos : 0 < lam := by linarith
  let r : ℕ := Nat.ceil lam
  have hr_le_ceil : lam ≤ (r : ℝ) := Nat.le_ceil lam
  have hceil_lt : (r : ℝ) < lam + 1 := Nat.ceil_lt_add_one (le_of_lt hlam_pos)
  have hr87 : r ≤ 87 := by
    change Nat.ceil lam ≤ 87
    exact (Nat.ceil_le).2 hlam_le
  have hr3 : 3 ≤ r := by
    by_contra h
    have hrle2 : r ≤ 2 := by omega
    have hlamle2 : lam ≤ 2 := le_trans hr_le_ceil (by exact_mod_cast hrle2)
    linarith
  have hr1 : 1 ≤ r := by omega
  have hrposR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  let del : ℝ := (r : ℝ) + 1 - lam
  have hdel1 : 1 ≤ del := by dsimp [del]; linarith
  have hdel2 : del < 2 := by dsimp [del]; linarith
  let θ : ℝ := del / (r : ℝ)
  have hθ1 : (1 : ℝ) / 87 ≤ θ := by
    dsimp [θ]
    have h1 : (1 : ℝ) / (r : ℝ) ≤ del / (r : ℝ) :=
      div_le_div_of_nonneg_right hdel1 (le_of_lt hrposR)
    have h2 : (1 : ℝ) / 87 ≤ (1 : ℝ) / (r : ℝ) := by
      apply one_div_le_one_div_of_le hrposR
      exact_mod_cast hr87
    exact le_trans h2 h1
  have hθ23 : θ ≤ (2 : ℝ) / 3 := by
    dsimp [θ]
    have h1 : del / (r : ℝ) ≤ 2 / (r : ℝ) :=
      div_le_div_of_nonneg_right (le_of_lt hdel2) (le_of_lt hrposR)
    have h2 : (2 : ℝ) / (r : ℝ) ≤ (2 : ℝ) / 3 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num : (0 : ℝ) < 3)
      exact_mod_cast hr3
    exact le_trans h1 h2
  have hθr : θ * (r : ℝ) = del := by
    dsimp [θ]
    field_simp [ne_of_gt hrposR]
  -- coefficient `c_r`, parameter `H`
  let c_r : ℝ := coeffC r
  have hcr_pos : 0 < c_r := coeffC_pos hr1
  have hcr_le_half : c_r ≤ 1 / 2 := coeffC_le_half hr3
  have hcr_ge : (1 : ℝ) / 174 ≤ c_r := coeffC_ge hr3 hr87
  let H : ℕ := Nat.floor (c_r * (N : ℝ) ^ θ)
  have hcN_pos : 0 < c_r * (N : ℝ) ^ θ :=
    mul_pos hcr_pos (Real.rpow_pos_of_pos hNpos θ)
  have hH_le_raw : (H : ℝ) ≤ c_r * (N : ℝ) ^ θ :=
    Nat.floor_le (le_of_lt hcN_pos)
  have hNtheta_le : Ntheta ≤ (N : ℝ) := le_trans hN0_theta hN0le
  have hpow_ge_348 : (348 : ℝ) ≤ (N : ℝ) ^ θ := by
    have h1 : (348 : ℝ) = Ntheta ^ ((1 : ℝ) / 87) := by
      dsimp [Ntheta]
      rw [← Real.rpow_natCast]
      rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 348)]
      have hmul : ((87 : ℕ) : ℝ) * ((1 : ℝ) / 87) = 1 := by norm_num
      rw [hmul, Real.rpow_one]
    rw [h1]
    have h2 : Ntheta ^ ((1 : ℝ) / 87) ≤ (N : ℝ) ^ ((1 : ℝ) / 87) :=
      Real.rpow_le_rpow (le_of_lt hNtheta_pos) hNtheta_le (by norm_num)
    have h3 : (N : ℝ) ^ ((1 : ℝ) / 87) ≤ (N : ℝ) ^ θ :=
      Real.rpow_le_rpow_of_exponent_le hN1 hθ1
    exact le_trans h2 h3
  have hcN_ge2 : 2 ≤ c_r * (N : ℝ) ^ θ := by
    have h := mul_le_mul hcr_ge hpow_ge_348 (by norm_num : (0 : ℝ) ≤ 348) (le_of_lt hcr_pos)
    norm_num at h
    exact h
  have hH_ge_half : c_r * (N : ℝ) ^ θ / 2 ≤ (H : ℝ) := le_floor_of_two_le_mul hcN_ge2
  have hH_low : cLow * (N : ℝ) ^ θ ≤ (H : ℝ) := by
    have h1 : cLow * (N : ℝ) ^ θ ≤ c_r * (N : ℝ) ^ θ / 2 := by
      have h2 : cLow ≤ c_r / 2 := by
        dsimp [cLow]
        linarith
      calc cLow * (N : ℝ) ^ θ = cLow * (N : ℝ) ^ θ := rfl
        _ ≤ (c_r / 2) * (N : ℝ) ^ θ :=
            mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (le_of_lt hNpos) θ)
        _ = c_r * (N : ℝ) ^ θ / 2 := by ring
    exact le_trans h1 hH_ge_half
  have hH_ge1 : (1 : ℝ) ≤ (H : ℝ) := by
    have hc348 : cLow * (348 : ℝ) = 1 := by dsimp [cLow]; norm_num
    calc (1 : ℝ) = cLow * 348 := hc348.symm
      _ ≤ cLow * (N : ℝ) ^ θ := mul_le_mul_of_nonneg_left hpow_ge_348 (le_of_lt cLow_pos)
      _ ≤ (H : ℝ) := hH_low
  have hH1 : 1 ≤ H := by exact_mod_cast hH_ge1
  have hH_pos : (0 : ℝ) < (H : ℝ) := lt_of_lt_of_le zero_lt_one hH_ge1
  have hH_le_N : (H : ℝ) ≤ (N : ℝ) := by
    have hNθ_le : (N : ℝ) ^ θ ≤ (N : ℝ) ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_exponent_le hN1 hθ23
    have hN23_le : (N : ℝ) ^ ((2 : ℝ) / 3) ≤ (N : ℝ) := by
      have h := Real.rpow_le_rpow_of_exponent_le hN1
        (by norm_num : (2 : ℝ) / 3 ≤ (1 : ℝ))
      simpa [Real.rpow_one] using h
    have h1 : c_r * (N : ℝ) ^ θ ≤ (1 / 2 : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 3) := by
      have h2 : c_r * (N : ℝ) ^ θ ≤ (1 / 2 : ℝ) * (N : ℝ) ^ θ :=
        mul_le_mul_of_nonneg_right hcr_le_half (Real.rpow_nonneg (le_of_lt hNpos) θ)
      have h3 : (1 / 2 : ℝ) * (N : ℝ) ^ θ ≤ (1 / 2 : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 3) :=
        mul_le_mul_of_nonneg_left hNθ_le (by norm_num)
      exact le_trans h2 h3
    calc (H : ℝ) ≤ c_r * (N : ℝ) ^ θ := hH_le_raw
      _ ≤ (1 / 2 : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 3) := h1
      _ ≤ (N : ℝ) := by nlinarith
  have hRsubN_le : R - N ≤ N := by omega
  have hM_le_N : ((R - N : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hRsubN_le
  have hM_nonneg : (0 : ℝ) ≤ ((R - N : ℕ) : ℝ) := Nat.cast_nonneg _
  -- rewrite the target sum
  have hsum_eq : (∑ n ∈ Finset.Ioc N R, ((n : ℂ) + (u : ℂ)) ^ (-(t : ℂ) * Complex.I))
      = ∑ n ∈ Finset.Ioc N R, expPhase (logPhase t u n) :=
    sum_cpow_eq N R t u hN hu
  by_cases hrH : r * H ≤ (R - N) / 2
  · -- main branch: apply the iterated Weyl bound
    have h2rH_le : 2 * (r * H) ≤ R - N := by
      have h := (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).1 hrH
      omega
    have h2rH_le_N : 2 * (r * H) ≤ N := le_trans h2rH_le hRsubN_le
    have hrH_N : (r : ℝ) * (H : ℝ) ≤ (N : ℝ) / 2 := by
      have hcast : (2 : ℝ) * ((r * H : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2rH_le_N
      rw [Nat.cast_mul] at hcast
      nlinarith
    have hprod_bound : ∀ hs : List ℕ, hs.length = r → (∀ h ∈ hs, 1 ≤ h ∧ h ≤ H) →
        shiftProd hs * LogPhaseDerivUpper r * (N : ℝ) ^ (-del) ≤ 1 / 2 := by
      intro hs hlen hmem
      have hpos : ∀ h ∈ hs, 1 ≤ h := fun h hh => (hmem h hh).1
      have hle : ∀ h ∈ hs, h ≤ H := fun h hh => (hmem h hh).2
      have hshift_le : shiftProd hs ≤ (H : ℝ) ^ r := by
        rw [← hlen]
        exact shiftProd_le_pow hpos hle
      have hHpow_le : (H : ℝ) ^ r ≤ c_r ^ r * (N : ℝ) ^ del := by
        have h1 : (H : ℝ) ^ r ≤ (c_r * (N : ℝ) ^ θ) ^ r :=
          pow_le_pow_left₀ (le_of_lt hH_pos) hH_le_raw r
        have h2 : (c_r * (N : ℝ) ^ θ) ^ r = c_r ^ r * ((N : ℝ) ^ θ) ^ r := by
          rw [mul_pow]
        have h3 : ((N : ℝ) ^ θ) ^ r = (N : ℝ) ^ del := by
          rw [← Real.rpow_natCast]
          rw [← Real.rpow_mul hNnonneg]
          congr 1
        rw [h3] at h2
        rwa [h2] at h1
      have hU_pos : 0 < LogPhaseDerivUpper r := LogPhaseDerivUpper_pos r
      have hprod_le : shiftProd hs * LogPhaseDerivUpper r * (N : ℝ) ^ (-del)
          ≤ (c_r ^ r * (N : ℝ) ^ del) * LogPhaseDerivUpper r * (N : ℝ) ^ (-del) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (le_of_lt hNpos) (-del))
        apply mul_le_mul_of_nonneg_right _ (le_of_lt hU_pos)
        exact le_trans hshift_le hHpow_le
      have hNdel_ne : (N : ℝ) ^ del ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hNpos del)
      have hval : (c_r ^ r * (N : ℝ) ^ del) * LogPhaseDerivUpper r * (N : ℝ) ^ (-del)
          = c_r ^ r * LogPhaseDerivUpper r := by
        rw [Real.rpow_neg hNnonneg del]
        calc (c_r ^ r * (N : ℝ) ^ del) * LogPhaseDerivUpper r * ((N : ℝ) ^ del)⁻¹
            = (c_r ^ r * LogPhaseDerivUpper r) * ((N : ℝ) ^ del * ((N : ℝ) ^ del)⁻¹) := by ring
          _ = c_r ^ r * LogPhaseDerivUpper r := by
                rw [mul_inv_cancel₀ hNdel_ne, mul_one]
      rw [hval] at hprod_le
      have hhalf := coeffC_pow_mul_upper_le_half hr1
      exact le_trans hprod_le hhalf
    have hρ_pos : 0 < LogPhaseDerivLower r * (N : ℝ) ^ (-del) :=
      mul_pos (lt_of_lt_of_le Lmin_pos (Lmin_le_LogPhaseDerivLower hr87))
        (Real.rpow_pos_of_pos hNpos (-del))
    let ρ : ℝ := LogPhaseDerivLower r * (N : ℝ) ^ (-del)
    have hKL : ∀ hs : List ℕ, hs.length = r → (∀ h ∈ hs, 1 ≤ h ∧ h ≤ H) →
        KLPhase (iterDelta hs (logPhase t u)) N R (shiftProd hs * ρ) := by
      intro hs hlen hmem
      have hpos : ∀ h ∈ hs, 1 ≤ h := fun h hh => (hmem h hh).1
      have hsum_le : ((hs.sum : ℕ) : ℝ) ≤ (N : ℝ) / 2 := by
        have h1 : hs.sum ≤ r * H := by
          have h := list_sum_le_length_mul (H := H) (l := hs) (fun h hh => (hmem h hh).2)
          rwa [hlen] at h
        have h2 : ((hs.sum : ℕ) : ℝ) ≤ ((r * H : ℕ) : ℝ) := by exact_mod_cast h1
        rw [Nat.cast_mul] at h2
        exact le_trans h2 hrH_N
      have hKLphase := logPhase_iterDelta_KLPhase t u (by linarith : 0 < t) hu hu1
        r hr1 N R hN hNR hR2N lam del rfl rfl hdel1 hdel2 hs hlen hpos hsum_le
        (hprod_bound hs hlen hmem)
      simpa [ρ, mul_assoc] using hKLphase
    have hW := iterated_weyl_bound (logPhase t u) N R r H hr1 hH1 hrH ρ hρ_pos hKL
    have hT1 := term1_bound hr1 hr87 hNpos hM_nonneg hM_le_N hH_pos hH_low hθ1
    have hT2 := term2_bound hr1 hr87 hNpos hM_nonneg hM_le_N hH_pos hH_ge1 hH_le_N
      hlogN_ge2 hlogN_small hH_low hθr
    have hbound_W : ‖∑ n ∈ Finset.Ioc N R, expPhase (logPhase t u n)‖
        ≤ Cres * (N : ℝ) ^ (1 - cZero) := by
      calc ‖∑ n ∈ Finset.Ioc N R, expPhase (logPhase t u n)‖
          ≤ (8 * (r : ℝ) * ((R - N : ℕ) : ℝ)
                * (2 / Real.sqrt (H : ℝ)) ^ ((1 : ℝ) / (2 : ℝ) ^ (r - 1)))
              + (2 * (4 * ((R - N : ℕ) : ℝ)) ^ ((1 : ℝ) - 1 / (2 : ℝ) ^ r)) *
                (((16 / ρ) * ((2 + Real.log (H : ℝ)) / (H : ℝ)) ^ r) ^
                  ((1 : ℝ) / (2 : ℝ) ^ r)) := hW
        _ ≤ 8 * 87 * max 1 Kc * (N : ℝ) ^ (1 - cZero)
              + 8 * Dc * (N : ℝ) ^ (1 - cZero) := by
              apply add_le_add
              · exact hT1
              · simpa [ρ] using hT2
        _ = (8 * 87 * max 1 Kc + 8 * Dc) * (N : ℝ) ^ (1 - cZero) := by ring
        _ ≤ Cres * (N : ℝ) ^ (1 - cZero) := by
              apply mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hNnonneg _)
              dsimp [Cres]
              linarith
    rw [hsum_eq]
    exact hbound_W
  · -- trivial branch: `R - N < 2 r H`
    have hnot : ¬ (r * H) * 2 ≤ R - N := by
      intro h
      apply hrH
      exact (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).2 h
    have hM_lt : R - N < (r * H) * 2 := Nat.lt_of_not_ge hnot
    have hM_lt_real : ((R - N : ℕ) : ℝ) ≤ 2 * (r : ℝ) * (H : ℝ) := by
      have hcast : ((R - N : ℕ) : ℝ) ≤ ((r * H * 2 : ℕ) : ℝ) := by exact_mod_cast (le_of_lt hM_lt)
      push_cast at hcast
      nlinarith
    have hH_bound : (H : ℝ) ≤ (1 / 2 : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 3) := by
      have hNθ_le : (N : ℝ) ^ θ ≤ (N : ℝ) ^ ((2 : ℝ) / 3) :=
        Real.rpow_le_rpow_of_exponent_le hN1 hθ23
      have h1 : c_r * (N : ℝ) ^ θ ≤ (1 / 2 : ℝ) * (N : ℝ) ^ θ :=
        mul_le_mul_of_nonneg_right hcr_le_half (Real.rpow_nonneg (le_of_lt hNpos) θ)
      have h2 : (1 / 2 : ℝ) * (N : ℝ) ^ θ ≤ (1 / 2 : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 3) :=
        mul_le_mul_of_nonneg_left hNθ_le (by norm_num)
      exact le_trans hH_le_raw (le_trans h1 h2)
    have hrcast : (r : ℝ) ≤ 87 := by exact_mod_cast hr87
    have h2rH_le : 2 * (r : ℝ) * (H : ℝ) ≤ 87 * (N : ℝ) ^ ((2 : ℝ) / 3) := by
      have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      nlinarith
    have hN23_le : (N : ℝ) ^ ((2 : ℝ) / 3) ≤ (N : ℝ) ^ (1 - cZero) := by
      apply Real.rpow_le_rpow_of_exponent_le hN1
      have hcz : cZero ≤ (1 : ℝ) / (2 : ℝ) ^ 2 := cZero_le_inv_two_pow (m := 2) (by norm_num)
      norm_num at hcz
      linarith
    have htriv : ‖∑ n ∈ Finset.Ioc N R, expPhase (logPhase t u n)‖
        ≤ Cres * (N : ℝ) ^ (1 - cZero) := by
      have hnorm := norm_sum_expPhase_le (logPhase t u) N R
      have hscale : 87 * (N : ℝ) ^ ((2 : ℝ) / 3) ≤ 87 * (N : ℝ) ^ (1 - cZero) :=
        mul_le_mul_of_nonneg_left hN23_le (by norm_num)
      have hCres_ge : 87 ≤ Cres := by
        dsimp [Cres]
        have hK : 0 ≤ 8 * 87 * max 1 Kc := by
          have hKc : 0 ≤ Kc := le_of_lt Kc_pos
          positivity
        have hD : 0 ≤ 8 * Dc := by
          have hDc : 0 ≤ Dc := le_of_lt Dc_pos
          positivity
        linarith
      calc ‖∑ n ∈ Finset.Ioc N R, expPhase (logPhase t u n)‖
          ≤ ((R - N : ℕ) : ℝ) := hnorm
        _ ≤ 2 * (r : ℝ) * (H : ℝ) := hM_lt_real
        _ ≤ 87 * (N : ℝ) ^ ((2 : ℝ) / 3) := h2rH_le
        _ ≤ 87 * (N : ℝ) ^ (1 - cZero) := hscale
        _ ≤ Cres * (N : ℝ) ^ (1 - cZero) := by
              apply mul_le_mul_of_nonneg_right hCres_ge (Real.rpow_nonneg hNnonneg _)
    rw [hsum_eq]
    exact htriv

/-- Assembly of the `13/5 ≤ log t / log N ≤ 87` slice of Ford's Theorem 2 from the
Kusmin–Landau/Weyl differencing inputs (`KusminLandau`, `LogPhaseDiff`, `IteratedWeyl`). -/
theorem vk_exp_sum_mid_lambda_aux : VKExpSumMidLambdaStatement := by
  obtain ⟨N0, hN0, hbound⟩ := large_N_bound
  refine ⟨max Cres (N0 ^ cZero), cZero, ?_, cZero_pos, ?_⟩
  · exact lt_of_lt_of_le Cres_pos (le_max_left _ _)
  intro N hN t ht hle hge R hNR hR2N u hu hu1
  have hNposR : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast (by omega : 0 < N)
  by_cases hlarge : N0 ≤ (N : ℝ)
  · have h := hbound N t R u hlarge hN ht hle hge hNR hR2N hu hu1
    calc ‖∑ n ∈ Finset.Ioc N R, ((n : ℂ) + (u : ℂ)) ^ (-(t : ℂ) * Complex.I)‖
        ≤ Cres * (N : ℝ) ^ (1 - cZero) := h
      _ ≤ max Cres (N0 ^ cZero) * (N : ℝ) ^ (1 - cZero) := by
          apply mul_le_mul_of_nonneg_right (le_max_left _ _)
          exact Real.rpow_nonneg (le_of_lt hNposR) _
  · have hNlt : (N : ℝ) < N0 := lt_of_not_ge hlarge
    have hsum : ‖∑ n ∈ Finset.Ioc N R, ((n : ℂ) + (u : ℂ)) ^ (-(t : ℂ) * Complex.I)‖
        ≤ (N : ℝ) := by
      calc ‖∑ n ∈ Finset.Ioc N R, ((n : ℂ) + (u : ℂ)) ^ (-(t : ℂ) * Complex.I)‖
          = ‖∑ n ∈ Finset.Ioc N R, expPhase (logPhase t u n)‖ := by
              rw [sum_cpow_eq N R t u hN hu]
        _ ≤ ((R - N : ℕ) : ℝ) := norm_sum_expPhase_le _ N R
        _ ≤ (N : ℝ) := by
              have hRsub : R - N ≤ N := by omega
              exact_mod_cast hRsub
    have hNpow_le : (N : ℝ) ^ cZero ≤ max Cres (N0 ^ cZero) := by
      have h1 : (N : ℝ) ^ cZero ≤ N0 ^ cZero :=
        Real.rpow_le_rpow (le_of_lt hNposR) (le_of_lt hNlt) (le_of_lt cZero_pos)
      exact le_trans h1 (le_max_right _ _)
    have hNeq : (N : ℝ) = (N : ℝ) ^ cZero * (N : ℝ) ^ (1 - cZero) := by
      rw [← Real.rpow_add hNposR]
      have hsumexp : cZero + (1 - cZero) = 1 := by ring
      rw [hsumexp, Real.rpow_one]
    calc ‖∑ n ∈ Finset.Ioc N R, ((n : ℂ) + (u : ℂ)) ^ (-(t : ℂ) * Complex.I)‖
        ≤ (N : ℝ) := hsum
      _ = (N : ℝ) ^ cZero * (N : ℝ) ^ (1 - cZero) := hNeq
      _ ≤ max Cres (N0 ^ cZero) * (N : ℝ) ^ (1 - cZero) :=
          mul_le_mul_of_nonneg_right hNpow_le (Real.rpow_nonneg (le_of_lt hNposR) _)

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

end
