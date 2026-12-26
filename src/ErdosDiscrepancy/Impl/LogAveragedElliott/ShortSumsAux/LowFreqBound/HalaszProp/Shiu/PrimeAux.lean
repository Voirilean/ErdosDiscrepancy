import Mathlib
import SelbergSieve.Impl.GreenTao.ChenCount.SiftedLower.SieveDensity.MertensFirst

/-!
# Elementary prime sums used in Shiu's Brun–Titchmarsh bound

Five estimates: `∑_{p ≤ y} log p / p ≪ log y`, `∑_{p ≤ y} 1 / log p ≪ y / (log y)²`, and
three bounds for tails and partial sums of `∑ 1/n²`.
-/

noncomputable section

open scoped Classical BigOperators

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound.ShiuAux

private theorem prime_filter_Icc_one (n : ℕ) :
    (Finset.Icc 1 n).filter Nat.Prime = (Finset.Icc 2 n).filter Nat.Prime := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨-, h⟩, hp⟩
    exact ⟨⟨hp.two_le, h⟩, hp⟩
  · rintro ⟨⟨_, h⟩, hp⟩
    exact ⟨⟨hp.one_le, h⟩, hp⟩

/-- `∑_{p ≤ y} log p / p ≤ C log y`. -/
theorem shiu_prime_log_div_sum_bound : ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 2 ≤ y →
    ∑ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ≤
      C * Real.log y := by
  obtain ⟨C, hC, h⟩ := Selberg.SieveDensity.mertens_first
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨1 + C / Real.log 2, by positivity, fun y hy => ?_⟩
  have hy0 : (0 : ℝ) ≤ y := by linarith
  have hn : 2 ≤ ⌊y⌋₊ := Nat.le_floor (by exact_mod_cast hy)
  have hsum : ∑ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)
      = Selberg.SieveDensity.mertensLogSum ⌊y⌋₊ := by
    unfold Selberg.SieveDensity.mertensLogSum
    rw [prime_filter_Icc_one]
  rw [hsum]
  have h1 := (abs_le.1 (h ⌊y⌋₊ hn)).2
  have h2 : Real.log (⌊y⌋₊ : ℝ) ≤ Real.log y :=
    Real.log_le_log (by exact_mod_cast (show 0 < ⌊y⌋₊ by omega)) (Nat.floor_le hy0)
  have h3 : Real.log 2 ≤ Real.log y := Real.log_le_log (by norm_num) hy
  have h4 : C ≤ C / Real.log 2 * Real.log y := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
    exact mul_le_mul_of_nonneg_left h3 hC.le
  rw [add_mul, one_mul]
  linarith

/-- `∑_{p ≤ y} 1 / log p ≤ C y / (log y)²`. -/
theorem shiu_prime_inv_log_sum_bound : ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 2 ≤ y →
    ∑ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime, 1 / Real.log (p : ℝ) ≤
      C * y / (Real.log y) ^ 2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  refine ⟨16 / Real.log 2 + 4 * Real.log 4, by positivity, fun y hy => ?_⟩
  have hy0 : (0 : ℝ) < y := by linarith
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  set r : ℝ := Real.sqrt y with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hy0
  have hrr : r * r = y := Real.mul_self_sqrt hy0.le
  set S := (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime with hS
  rw [← Finset.sum_filter_add_sum_filter_not S (fun p : ℕ => (p : ℝ) ≤ r)]
  -- the small primes
  have hsmall : ∑ p ∈ S.filter (fun p : ℕ => (p : ℝ) ≤ r), 1 / Real.log (p : ℝ)
      ≤ r * (1 / Real.log 2) := by
    have hterm : ∀ p ∈ S.filter (fun p : ℕ => (p : ℝ) ≤ r),
        1 / Real.log (p : ℝ) ≤ 1 / Real.log 2 := by
      intro p hp
      rw [hS, Finset.mem_filter, Finset.mem_filter] at hp
      have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.1.2.two_le
      exact one_div_le_one_div_of_le hl2 (Real.log_le_log (by norm_num) h2)
    have hcard : ((S.filter (fun p : ℕ => (p : ℝ) ≤ r)).card : ℝ) ≤ r := by
      have hsub : S.filter (fun p : ℕ => (p : ℝ) ≤ r) ⊆ Finset.Icc 1 ⌊r⌋₊ := by
        intro p hp
        rw [hS, Finset.mem_filter, Finset.mem_filter] at hp
        rw [Finset.mem_Icc]
        exact ⟨hp.1.2.one_le, Nat.le_floor hp.2⟩
      have h := Finset.card_le_card hsub
      rw [Nat.card_Icc, Nat.add_sub_cancel] at h
      exact le_trans (by exact_mod_cast h) (Nat.floor_le hr0.le)
    refine le_trans (Finset.sum_le_sum hterm) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  -- the large primes
  have hlarge : ∑ p ∈ S.filter (fun p : ℕ => ¬ (p : ℝ) ≤ r), 1 / Real.log (p : ℝ)
      ≤ 4 * Real.log 4 * y / (Real.log y) ^ 2 := by
    have hterm : ∀ p ∈ S.filter (fun p : ℕ => ¬ (p : ℝ) ≤ r),
        1 / Real.log (p : ℝ) ≤ 4 / (Real.log y) ^ 2 * Real.log (p : ℝ) := by
      intro p hp
      rw [Finset.mem_filter] at hp
      have hpr : r < (p : ℝ) := lt_of_not_le hp.2
      have hlp : Real.log y / 2 ≤ Real.log (p : ℝ) := by
        rw [← Real.log_sqrt hy0.le]
        exact Real.log_le_log hr0 hpr.le
      have hlp0 : 0 < Real.log (p : ℝ) := lt_of_lt_of_le (by positivity) hlp
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hlp0 (by positivity), one_mul]
      have h := mul_le_mul hlp hlp (by positivity) hlp0.le
      nlinarith
    have htheta : ∑ p ∈ S.filter (fun p : ℕ => ¬ (p : ℝ) ≤ r), Real.log (p : ℝ)
        ≤ y * Real.log 4 := by
      have hle : ∑ p ∈ S.filter (fun p : ℕ => ¬ (p : ℝ) ≤ r), Real.log (p : ℝ)
          ≤ Selberg.SieveDensity.chebyshevTheta ⌊y⌋₊ := by
        unfold Selberg.SieveDensity.chebyshevTheta
        rw [prime_filter_Icc_one, ← hS]
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p _ _ => ?_
        exact Real.log_natCast_nonneg p
      exact le_trans hle (le_trans (Selberg.SieveDensity.chebyshevTheta_le _)
        (mul_le_mul_of_nonneg_right (Nat.floor_le hy0.le) hl4.le))
    refine le_trans (Finset.sum_le_sum hterm) ?_
    rw [← Finset.mul_sum]
    refine le_trans (mul_le_mul_of_nonneg_left htheta (by positivity)) (le_of_eq ?_)
    ring
  -- `√y` is small compared with `y / (log y)²`
  have hsq : r * (Real.log y) ^ 2 ≤ 16 * y := by
    have hq : Real.log y ≤ 4 * Real.sqrt r := by
      have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hr0)
      rw [Real.log_sqrt hr0.le, hr, Real.log_sqrt hy0.le, ← hr] at h1
      linarith
    have hq2 : (Real.log y) ^ 2 ≤ 16 * r := by
      have h := pow_le_pow_left₀ hly.le hq 2
      rw [mul_pow, Real.sq_sqrt hr0.le] at h
      linarith
    have h := mul_le_mul_of_nonneg_left hq2 hr0.le
    nlinarith
  have hsmall' : r * (1 / Real.log 2) ≤ 16 / Real.log 2 * y / (Real.log y) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have h := mul_le_mul_of_nonneg_right hsq (show 0 ≤ 1 / Real.log 2 by positivity)
    calc r * (1 / Real.log 2) * Real.log y ^ 2 = r * Real.log y ^ 2 * (1 / Real.log 2) := by ring
      _ ≤ 16 * y * (1 / Real.log 2) := h
      _ = 16 / Real.log 2 * y := by ring
  have htot : (16 / Real.log 2 + 4 * Real.log 4) * y / (Real.log y) ^ 2
      = 16 / Real.log 2 * y / (Real.log y) ^ 2 + 4 * Real.log 4 * y / (Real.log y) ^ 2 := by
    ring
  rw [htot]
  exact add_le_add (hsmall.trans hsmall') hlarge

private theorem sum_inv_sq_Ioc {m N : ℕ} (hm : 1 ≤ m) (h : m ≤ N) :
    ∑ n ∈ Finset.Ioc m N, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / (m : ℝ) - 1 / (N : ℝ) := by
  induction N, h using Nat.le_induction with
  | base => simp
  | succ N h ih =>
    rw [Finset.sum_Ioc_succ_top h]
    have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hstep : (1 : ℝ) / ((N + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (N : ℝ) - 1 / ((N + 1 : ℕ) : ℝ) := by
      push_cast
      have h2 : 1 / (N : ℝ) - 1 / ((N : ℝ) + 1) = 1 / ((N : ℝ) * ((N : ℝ) + 1)) := by
        field_simp
      rw [h2]
      refine one_div_le_one_div_of_le (by positivity) ?_
      nlinarith
    linarith

/-- `∑_{⌊Y⌋ < n ≤ N} 1/n² ≤ 2/Y`. -/
theorem shiu_inv_sq_tail_bound : ∀ Y : ℝ, 1 ≤ Y → ∀ N : ℕ,
    ∑ n ∈ Finset.Ioc ⌊Y⌋₊ N, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 2 / Y := by
  intro Y hY N
  have hY0 : (0 : ℝ) < Y := by linarith
  have hm : 1 ≤ ⌊Y⌋₊ := Nat.le_floor (by exact_mod_cast hY)
  rcases le_total ⌊Y⌋₊ N with h | h
  · have h1 := sum_inv_sq_Ioc hm h
    have h2 : 1 / (⌊Y⌋₊ : ℝ) ≤ 2 / Y := by
      have hm' : (0 : ℝ) < (⌊Y⌋₊ : ℝ) := by exact_mod_cast hm
      have hm1 : (1 : ℝ) ≤ (⌊Y⌋₊ : ℝ) := by exact_mod_cast hm
      have hlt : Y < (⌊Y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one Y
      rw [div_le_div_iff₀ hm' hY0]
      linarith
    have h3 : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    linarith
  · rw [Finset.Ioc_eq_empty (not_lt.2 h), Finset.sum_empty]
    positivity

/-- `∑_{2 ≤ n ≤ N} 1/n² ≤ 1`. -/
theorem shiu_sum_inv_sq_le_one : ∀ N : ℕ,
    ∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 := by
  intro N
  have hset : Finset.Icc 2 N = Finset.Ioc 1 N := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [hset]
  rcases le_total 1 N with h | h
  · have h1 := sum_inv_sq_Ioc le_rfl h
    have h3 : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    rw [Nat.cast_one, div_one] at h1
    linarith
  · rw [Finset.Ioc_eq_empty (not_lt.2 h), Finset.sum_empty]
    exact zero_le_one

/-- `∑_{p ≤ N} 1/p² ≤ 1`. -/
theorem shiu_prime_inv_sq_le_one : ∀ N : ℕ,
    ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 := by
  intro N
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun n _ _ => ?_) (shiu_sum_inv_sq_le_one N)
  positivity

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound.ShiuAux
