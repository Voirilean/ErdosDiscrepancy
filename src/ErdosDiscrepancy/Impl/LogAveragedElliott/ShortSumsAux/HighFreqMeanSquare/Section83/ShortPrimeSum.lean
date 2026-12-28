import Mathlib
import SelbergSieve.Impl.GreenTao.ChenCount.TripleAmbient.Mertens
import SelbergSieve.Impl.GreenTao.ChenCount.SiftedLower.LinearSieve.FundamentalLemma.Main
import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare.Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqHalasz

/-!
# Short-interval Brun–Titchmarsh and High-Frequency `R_v` Bound for MR §8.3 (`M02D7G2`)

This module proves:
1. `card_primes_Ioc_le`: Interval Brun–Titchmarsh bound
   `#{p ∈ (M, M+N] : p prime} ≤ C · N / log N` for `N ≥ 2`, derived from
   `Selberg.fundamental_lemma_sieve` and `Selberg.mertens_prime_reciprocal_interval`.
2. `norm_mrQPoly_le_brun_titchmarsh`: Pointwise upper bound on `mrQPoly` via
   `card_primes_Ioc_le`.
3. `norm_mrRPoly_typical_le`: Pointwise high-frequency upper bound on `mrRPoly`
   for `n ↦ if HasTypicalFactors P Q J n then f n else 0`, via inclusion–exclusion
   and `high_freq_ramare_halasz`.
-/

noncomputable section

open scoped BigOperators Classical
open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.Defs
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqHalasz

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare.Section83

/-! ### Part 1: Interval Brun–Titchmarsh via the Fundamental Lemma of Sieve Theory -/

private lemma exp_le_one_add_exp_mul {M y : ℝ} (hy0 : 0 ≤ y) (hyM : y ≤ M) :
    Real.exp y ≤ 1 + Real.exp M * y := by
  rcases eq_or_lt_of_le hy0 with rfl | hypos
  · simp
  · have hcont : ContinuousOn Real.exp (Set.Icc 0 y) := Real.continuous_exp.continuousOn
    have hdiff : ∀ x ∈ Set.Ioo 0 y, HasDerivAt Real.exp (Real.exp x) x := fun x _ =>
      Real.hasDerivAt_exp x
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp hypos hcont hdiff
    rw [Real.exp_zero, sub_zero] at hslope
    have hcexp : Real.exp c ≤ Real.exp M := Real.exp_le_exp.mpr (le_trans hc.2.le hyM)
    have hdiv : (Real.exp y - 1) / y ≤ Real.exp M := by linarith
    have hmul := (div_le_iff₀ hypos).mp hdiv
    linarith

private lemma sum_inv_sq_tail_Icc (a b : ℕ) (ha : 2 ≤ a) :
    ∑ n ∈ Finset.Icc a b, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / ((a : ℝ) - 1) := by
  by_cases hab : b < a
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    have ha1 : (0 : ℝ) < (a : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
      linarith
    exact div_nonneg zero_le_one ha1.le
  · push_neg at hab
    have hstep : ∀ n ∈ Finset.Icc a b,
        (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) := by
      intro n hn
      have hn2 : 2 ≤ n := le_trans ha (Finset.mem_Icc.mp hn).1
      have hnr : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      have hn0 : (n : ℝ) ≠ 0 := by linarith
      have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
      have hsub : 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) = 1 / (((n : ℝ) - 1) * (n : ℝ)) := by
        field_simp
      rw [hsub]
      apply one_div_le_one_div_of_le (by nlinarith)
      nlinarith
    have htele : ∀ k : ℕ, a ≤ k →
        ∑ n ∈ Finset.Icc a k, (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) =
          1 / ((a : ℝ) - 1) - 1 / (k : ℝ) := by
      intro k hk
      induction k with
      | zero => omega
      | succ m ih =>
        by_cases hma : m < a
        · have hm : m + 1 = a := by omega
          rw [hm, Finset.Icc_self, Finset.sum_singleton]
        · push_neg at hma
          have hsplit : Finset.Icc a (m + 1) = insert (m + 1) (Finset.Icc a m) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnotmem : m + 1 ∉ Finset.Icc a m := by simp
          rw [hsplit, Finset.sum_insert hnotmem, ih hma]
          push_cast
          ring
    calc ∑ n ∈ Finset.Icc a b, (1 : ℝ) / (n : ℝ) ^ 2
        ≤ ∑ n ∈ Finset.Icc a b, (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) :=
          Finset.sum_le_sum hstep
      _ = 1 / ((a : ℝ) - 1) - 1 / (b : ℝ) := htele b hab
      _ ≤ 1 / ((a : ℝ) - 1) := by
          have : (0 : ℝ) ≤ 1 / (b : ℝ) := by positivity
          linarith

private lemma inv_nat_omega_condition :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ w u : ℝ, 2 ≤ w → w < u →
      (∏ q ∈ (Finset.Icc 2 ⌊u⌋₊).filter (fun q => Nat.Prime q ∧ w ≤ (q : ℝ) ∧ (q : ℝ) < u),
        (1 - (1 : ℝ) / (q : ℝ))⁻¹) ≤
        (Real.log u / Real.log w) * (1 + K / Real.log w) := by
  obtain ⟨Cm, hCm_pos, hCm⟩ := Selberg.mertens_prime_reciprocal_interval
  set C1 : ℝ := Cm + 7
  have hC1_pos : 0 < C1 := by dsimp only [C1]; linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set M : ℝ := C1 / Real.log 2
  have hM_pos : 0 < M := div_pos hC1_pos hlog2_pos
  set K : ℝ := max 1 (Real.exp M * C1)
  refine ⟨K, le_max_left _ _, ?_⟩
  intro w u hw hwu
  have hlogw_pos : 0 < Real.log w := Real.log_pos (by linarith)
  have hlogu_pos : 0 < Real.log u := Real.log_pos (by linarith)
  set S : Finset ℕ :=
    (Finset.Icc 2 ⌊u⌋₊).filter (fun q => Nat.Prime q ∧ w ≤ (q : ℝ) ∧ (q : ℝ) < u)
  have hterm_pos : ∀ q ∈ S, 0 < (1 - (1 : ℝ) / (q : ℝ))⁻¹ := by
    intro q hq
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    have h1 : (1 : ℝ) / (q : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hq2
    exact inv_pos.mpr (by linarith)
  have hprod_pos : 0 < ∏ q ∈ S, (1 - (1 : ℝ) / (q : ℝ))⁻¹ :=
    Finset.prod_pos hterm_pos
  have hlog_term : ∀ q ∈ S,
      Real.log ((1 - (1 : ℝ) / (q : ℝ))⁻¹) ≤ 1 / (q : ℝ) + 2 / (q : ℝ) ^ 2 := by
    intro q hq
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    have hpos := hterm_pos q hq
    have h1 := Real.log_le_sub_one_of_pos hpos
    have h2 : (1 - (1 : ℝ) / (q : ℝ))⁻¹ - 1 = 1 / ((q : ℝ) - 1) := by
      have hq0 : (q : ℝ) ≠ 0 := by linarith
      have hq1 : (q : ℝ) - 1 ≠ 0 := by linarith
      field_simp
    have h3 : 1 / ((q : ℝ) - 1) ≤ 1 / (q : ℝ) + 2 / (q : ℝ) ^ 2 := by
      have hdiff : 1 / (q : ℝ) + 2 / (q : ℝ) ^ 2 - 1 / ((q : ℝ) - 1) =
          ((q : ℝ) - 2) / ((q : ℝ) ^ 2 * ((q : ℝ) - 1)) := by
        have hq0 : (q : ℝ) ≠ 0 := by linarith
        have hq1 : (q : ℝ) - 1 ≠ 0 := by linarith
        field_simp; ring
      have hnn : 0 ≤ ((q : ℝ) - 2) / ((q : ℝ) ^ 2 * ((q : ℝ) - 1)) := by
        apply div_nonneg (by linarith) (by nlinarith)
      linarith
    linarith
  have hS_sub_recip :
      ∑ q ∈ S, (1 : ℝ) / (q : ℝ) ≤
        1 / w + ∑ q ∈ (Finset.Ioc ⌊w⌋₊ ⌊u⌋₊).filter Nat.Prime, (1 : ℝ) / (q : ℝ) := by
    set S1 := S.filter (fun q => q ≤ ⌊w⌋₊)
    set S2 := S.filter (fun q => ¬ q ≤ ⌊w⌋₊)
    have hpart : ∑ q ∈ S, (1 : ℝ) / (q : ℝ) =
        (∑ q ∈ S1, (1 : ℝ) / (q : ℝ)) + (∑ q ∈ S2, (1 : ℝ) / (q : ℝ)) :=
      (Finset.sum_filter_add_sum_filter_not S _ _).symm
    rw [hpart]
    have hS1_sub : S1 ⊆ {⌊w⌋₊} := by
      intro q hq
      rw [Finset.mem_singleton]
      have hqS := (Finset.mem_filter.mp hq).1
      have hq_le : q ≤ ⌊w⌋₊ := (Finset.mem_filter.mp hq).2
      have hw_le : w ≤ (q : ℝ) := (Finset.mem_filter.mp hqS).2.2.1
      have hfl_lt : w < (⌊w⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one w
      have hq_ge : ⌊w⌋₊ ≤ q := Nat.floor_le_of_le hw_le
      omega
    have hsum1 : ∑ q ∈ S1, (1 : ℝ) / (q : ℝ) ≤ 1 / w := by
      by_cases hne : S1.Nonempty
      · obtain ⟨q0, hq0⟩ := hne
        have hq0_eq : q0 = ⌊w⌋₊ := Finset.mem_singleton.mp (hS1_sub hq0)
        have hS1_eq : S1 = {⌊w⌋₊} := Finset.Subset.antisymm hS1_sub (by
          intro x hx; rw [Finset.mem_singleton] at hx; rw [hx, ← hq0_eq]; exact hq0)
        have hw_le : w ≤ (⌊w⌋₊ : ℝ) := by
          rw [← hq0_eq]; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hq0).1).2.2.1
        rw [hS1_eq, Finset.sum_singleton]
        exact one_div_le_one_div_of_le (by linarith) hw_le
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
        positivity
    have hS2_sub : S2 ⊆ (Finset.Ioc ⌊w⌋₊ ⌊u⌋₊).filter Nat.Prime := by
      intro q hq
      have hqS := (Finset.mem_filter.mp hq).1
      have hq_gt : ⌊w⌋₊ < q := Nat.lt_of_not_ge (Finset.mem_filter.mp hq).2
      have hq_hi : q ≤ ⌊u⌋₊ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hqS).1).2
      have hq_pr : q.Prime := (Finset.mem_filter.mp hqS).2.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hq_gt, hq_hi⟩, hq_pr⟩
    have hsum2 : ∑ q ∈ S2, (1 : ℝ) / (q : ℝ) ≤
        ∑ q ∈ (Finset.Ioc ⌊w⌋₊ ⌊u⌋₊).filter Nat.Prime, (1 : ℝ) / (q : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hS2_sub (fun _ _ _ => by positivity)
    linarith
  have hmert := (abs_le.mp (hCm w u hw hwu.le)).2
  have hS_sq : ∑ q ∈ S, (2 : ℝ) / (q : ℝ) ^ 2 ≤ 6 / w := by
    have hS_sub : S ⊆ Finset.Icc ⌊w⌋₊ ⌊u⌋₊ := by
      intro q hq
      have hq1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
      have hw_le : w ≤ (q : ℝ) := (Finset.mem_filter.mp hq).2.2.1
      exact Finset.mem_Icc.mpr ⟨Nat.floor_le_of_le hw_le, hq1.2⟩
    have hfl2 : 2 ≤ ⌊w⌋₊ := Nat.le_floor hw
    have h1 : ∑ q ∈ S, (2 : ℝ) / (q : ℝ) ^ 2 = 2 * ∑ q ∈ S, (1 : ℝ) / (q : ℝ) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [h1]
    have h2 : ∑ q ∈ S, (1 : ℝ) / (q : ℝ) ^ 2 ≤
        ∑ q ∈ Finset.Icc ⌊w⌋₊ ⌊u⌋₊, (1 : ℝ) / (q : ℝ) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun _ _ _ => by positivity)
    have h3 := sum_inv_sq_tail_Icc ⌊w⌋₊ ⌊u⌋₊ hfl2
    have h4 : 1 / ((⌊w⌋₊ : ℝ) - 1) ≤ 3 / w := by
      have hflr : (2 : ℝ) ≤ (⌊w⌋₊ : ℝ) := by exact_mod_cast hfl2
      have hlt : w < (⌊w⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one w
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      linarith
    have h5 : 2 * (3 / w) = 6 / w := by ring
    linarith
  have hlogw_le_w : Real.log w ≤ w := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h7_le : 7 / w ≤ 7 / Real.log w :=
    div_le_div_of_nonneg_left (by norm_num) hlogw_pos hlogw_le_w
  have hlog_prod :
      Real.log (∏ q ∈ S, (1 - (1 : ℝ) / (q : ℝ))⁻¹) ≤
        Real.log (Real.log u / Real.log w) + C1 / Real.log w := by
    rw [Real.log_prod S (fun q => (1 - (1 : ℝ) / (q : ℝ))⁻¹)
      (fun q hq => (hterm_pos q hq).ne')]
    have hsum_le : ∑ q ∈ S, Real.log ((1 - (1 : ℝ) / (q : ℝ))⁻¹) ≤
        (∑ q ∈ S, (1 : ℝ) / (q : ℝ)) + (∑ q ∈ S, (2 : ℝ) / (q : ℝ) ^ 2) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum hlog_term
    have h7w : 1 / w + 6 / w = 7 / w := by ring
    have hC1_div : Cm / Real.log w + 7 / Real.log w = C1 / Real.log w := by
      dsimp only [C1]; ring
    linarith
  have hy_le_M : C1 / Real.log w ≤ M :=
    div_le_div_of_nonneg_left hC1_pos.le hlog2_pos (Real.log_le_log (by norm_num) hw)
  have hexp_y := exp_le_one_add_exp_mul (div_nonneg hC1_pos.le hlogw_pos.le) hy_le_M
  have hK_ge : Real.exp M * C1 ≤ K := le_max_right _ _
  have hexp_K : Real.exp (C1 / Real.log w) ≤ 1 + K / Real.log w := by
    have h1 : Real.exp M * (C1 / Real.log w) = (Real.exp M * C1) / Real.log w := by ring
    have h2 : (Real.exp M * C1) / Real.log w ≤ K / Real.log w :=
      div_le_div_of_nonneg_right hK_ge hlogw_pos.le
    linarith
  calc ∏ q ∈ S, (1 - (1 : ℝ) / (q : ℝ))⁻¹
      = Real.exp (Real.log (∏ q ∈ S, (1 - (1 : ℝ) / (q : ℝ))⁻¹)) :=
        (Real.exp_log hprod_pos).symm
    _ ≤ Real.exp (Real.log (Real.log u / Real.log w) + C1 / Real.log w) :=
        Real.exp_le_exp.mpr hlog_prod
    _ = (Real.log u / Real.log w) * Real.exp (C1 / Real.log w) := by
        rw [Real.exp_add, Real.exp_log (div_pos hlogu_pos hlogw_pos)]
    _ ≤ (Real.log u / Real.log w) * (1 + K / Real.log w) :=
        mul_le_mul_of_nonneg_left hexp_K (div_pos hlogu_pos hlogw_pos).le

private lemma prod_one_sub_inv_prime_le :
    ∃ Cv : ℝ, 0 < Cv ∧ ∀ z₁ : ℕ, 4 ≤ z₁ →
      (∏ q ∈ (Finset.Ico 2 z₁).filter Nat.Prime, (1 - (1 : ℝ) / (q : ℝ))) ≤
        Cv / Real.log (z₁ : ℝ) := by
  obtain ⟨Cm, hCm_pos, hCm⟩ := Selberg.mertens_prime_reciprocal_interval
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set Cv : ℝ := 2 * Real.log 2 * Real.exp (Cm / Real.log 2)
  refine ⟨Cv, by positivity, ?_⟩
  intro z₁ hz₁
  have hterm_le : ∀ q ∈ (Finset.Ico 2 z₁).filter Nat.Prime,
      (1 - (1 : ℝ) / (q : ℝ)) ≤ Real.exp (-(1 / (q : ℝ))) := by
    intro q _
    have := Real.add_one_le_exp (-(1 / (q : ℝ)))
    linarith
  have hterm_nn : ∀ q ∈ (Finset.Ico 2 z₁).filter Nat.Prime,
      0 ≤ 1 - (1 : ℝ) / (q : ℝ) := by
    intro q hq
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1).1
    have : (1 : ℝ) / (q : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hq2
    linarith
  have hprod_exp :
      (∏ q ∈ (Finset.Ico 2 z₁).filter Nat.Prime, (1 - (1 : ℝ) / (q : ℝ))) ≤
        Real.exp (- ∑ q ∈ (Finset.Ico 2 z₁).filter Nat.Prime, (1 : ℝ) / (q : ℝ)) := by
    calc (∏ q ∈ (Finset.Ico 2 z₁).filter Nat.Prime, (1 - (1 : ℝ) / (q : ℝ)))
        ≤ ∏ q ∈ (Finset.Ico 2 z₁).filter Nat.Prime, Real.exp (-(1 / (q : ℝ))) :=
          Finset.prod_le_prod hterm_nn hterm_le
      _ = Real.exp (∑ q ∈ (Finset.Ico 2 z₁).filter Nat.Prime, -(1 / (q : ℝ))) :=
          (Real.exp_sum _ _).symm
      _ = Real.exp (- ∑ q ∈ (Finset.Ico 2 z₁).filter Nat.Prime, (1 : ℝ) / (q : ℝ)) := by
          rw [Finset.sum_neg_distrib]
  have hsub : (Finset.Ioc ⌊(2 : ℝ)⌋₊ ⌊((z₁ - 1 : ℕ) : ℝ)⌋₊).filter Nat.Prime ⊆
      (Finset.Ico 2 z₁).filter Nat.Prime := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ico, Nat.floor_natCast,
      Nat.floor_ofNat] at hq ⊢
    exact ⟨⟨by omega, by omega⟩, hq.2⟩
  have hsum_ge :
      ∑ q ∈ (Finset.Ioc ⌊(2 : ℝ)⌋₊ ⌊((z₁ - 1 : ℕ) : ℝ)⌋₊).filter Nat.Prime, (1 : ℝ) / (q : ℝ) ≤
        ∑ q ∈ (Finset.Ico 2 z₁).filter Nat.Prime, (1 : ℝ) / (q : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hz1m : (2 : ℝ) ≤ ((z₁ - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ z₁ - 1 by omega)
  have hmert := (abs_le.mp (hCm 2 ((z₁ - 1 : ℕ) : ℝ) le_rfl hz1m)).1
  have hlog_z1m_pos : 0 < Real.log ((z₁ - 1 : ℕ) : ℝ) := Real.log_pos (by linarith)
  have hlog_z1_pos : 0 < Real.log (z₁ : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < z₁ by omega))
  have hz1_sq : (z₁ : ℝ) ≤ ((z₁ - 1 : ℕ) : ℝ) ^ 2 := by
    have hnat : z₁ ≤ (z₁ - 1) ^ 2 := by
      have hsplit : z₁ = (z₁ - 1) + 1 := by omega
      have hge3 : 3 ≤ z₁ - 1 := by omega
      nlinarith
    exact_mod_cast hnat
  have hlog_ratio : Real.log (z₁ : ℝ) ≤ 2 * Real.log ((z₁ - 1 : ℕ) : ℝ) := by
    calc Real.log (z₁ : ℝ) ≤ Real.log (((z₁ - 1 : ℕ) : ℝ) ^ 2) :=
          Real.log_le_log (by positivity) hz1_sq
      _ = 2 * Real.log ((z₁ - 1 : ℕ) : ℝ) := by rw [Real.log_pow]; norm_num
  have hinv_le : 1 / Real.log ((z₁ - 1 : ℕ) : ℝ) ≤ 2 / Real.log (z₁ : ℝ) := by
    rw [div_le_div_iff₀ hlog_z1m_pos hlog_z1_pos]
    linarith
  calc (∏ q ∈ (Finset.Ico 2 z₁).filter Nat.Prime, (1 - (1 : ℝ) / (q : ℝ)))
      ≤ Real.exp (- ∑ q ∈ (Finset.Ico 2 z₁).filter Nat.Prime, (1 : ℝ) / (q : ℝ)) := hprod_exp
    _ ≤ Real.exp (-(Real.log (Real.log ((z₁ - 1 : ℕ) : ℝ) / Real.log 2) - Cm / Real.log 2)) :=
        Real.exp_le_exp.mpr (by linarith)
    _ = (Real.log 2 / Real.log ((z₁ - 1 : ℕ) : ℝ)) * Real.exp (Cm / Real.log 2) := by
        rw [neg_sub, sub_eq_add_neg, Real.exp_add, Real.exp_neg,
          Real.exp_log (div_pos hlog_z1m_pos hlog2_pos), inv_div]
        ring
    _ = Real.log 2 * Real.exp (Cm / Real.log 2) * (1 / Real.log ((z₁ - 1 : ℕ) : ℝ)) := by ring
    _ ≤ Real.log 2 * Real.exp (Cm / Real.log 2) * (2 / Real.log (z₁ : ℝ)) :=
        mul_le_mul_of_nonneg_left hinv_le (by positivity)
    _ = Cv / Real.log (z₁ : ℝ) := by dsimp only [Cv]; ring

private lemma card_multiples_Icc (K d : ℕ) (hd : 0 < d) :
    ((Finset.Icc 1 K).filter (fun n => d ∣ n)).card = K / d := by
  have hbi : (Finset.Icc 1 (K / d)).card = ((Finset.Icc 1 K).filter (fun n => d ∣ n)).card := by
    refine Finset.card_nbij (fun m : ℕ => m * d) ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_Icc] at hm
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨le_trans hm.1 (Nat.le_mul_of_pos_right m hd),
        le_trans (Nat.mul_le_mul_right d hm.2) (Nat.div_mul_le_self K d)⟩, ⟨m, mul_comm m d⟩⟩
    · intro a _ b _ hab
      exact Nat.eq_of_mul_eq_mul_right hd hab
    · intro n hn
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn
      refine ⟨n / d, ?_, Nat.div_mul_cancel hn.2⟩
      simp only [Finset.mem_coe, Finset.mem_Icc]
      refine ⟨?_, Nat.div_le_div_right hn.1.2⟩
      rw [Nat.le_div_iff_mul_le hd, one_mul]
      exact Nat.le_of_dvd (by omega) hn.2
  rw [← hbi, Nat.card_Icc]
  exact Nat.add_sub_cancel_right (K / d) 1

private lemma card_multiples_Ioc (M N d : ℕ) (hd : 0 < d) :
    ((Finset.Ioc M (M + N)).filter (fun n => d ∣ n)).card = (M + N) / d - M / d := by
  have hsdiff : (Finset.Ioc M (M + N)).filter (fun n => d ∣ n) =
      (Finset.Icc 1 (M + N)).filter (fun n => d ∣ n) \ (Finset.Icc 1 M).filter (fun n => d ∣ n) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_sdiff, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hdvd⟩
      exact ⟨⟨⟨by omega, h2⟩, hdvd⟩, fun h => by omega⟩
    · rintro ⟨⟨⟨_, h2⟩, hdvd⟩, hnot⟩
      exact ⟨⟨by by_contra hle; exact hnot ⟨⟨by omega, by omega⟩, hdvd⟩, h2⟩, hdvd⟩
  have hsub : (Finset.Icc 1 M).filter (fun n => d ∣ n) ⊆
      (Finset.Icc 1 (M + N)).filter (fun n => d ∣ n) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    exact ⟨⟨hn.1.1, by omega⟩, hn.2⟩
  rw [hsdiff, Finset.card_sdiff hsub, card_multiples_Icc (M + N) d hd, card_multiples_Icc M d hd]

private lemma abs_sub_card_multiples_Ioc (M N d : ℕ) (hd : 0 < d) :
    |((((M + N) / d - M / d : ℕ) : ℝ) - (N : ℝ) / (d : ℝ))| ≤ 2 := by
  have hle : M / d ≤ (M + N) / d := Nat.div_le_div_right (Nat.le_add_right M N)
  rw [Nat.cast_sub hle]
  have hdiv_err : ∀ K : ℕ, |((K / d : ℕ) : ℝ) - (K : ℝ) / (d : ℝ)| ≤ 1 := by
    intro K
    have hdr : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hdm : (d : ℝ) * ((K / d : ℕ) : ℝ) + ((K % d : ℕ) : ℝ) = (K : ℝ) := by
      exact_mod_cast Nat.div_add_mod K d
    have hmod : ((K % d : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast Nat.mod_lt K hd
    have heq : ((K / d : ℕ) : ℝ) - (K : ℝ) / (d : ℝ) = -(((K % d : ℕ) : ℝ) / (d : ℝ)) := by
      field_simp; linarith
    rw [heq, abs_neg, abs_of_nonneg (by positivity), div_le_one hdr]
    exact hmod.le
  have h1 := hdiv_err (M + N)
  have h2 := hdiv_err M
  have hsplit : (((M + N) / d : ℕ) : ℝ) - ((M / d : ℕ) : ℝ) - (N : ℝ) / (d : ℝ) =
      ((((M + N) / d : ℕ) : ℝ) - (((M + N : ℕ) : ℝ) / (d : ℝ))) -
      (((M / d : ℕ) : ℝ) - ((M : ℝ) / (d : ℝ))) := by
    push_cast; ring
  rw [hsplit]
  exact (abs_sub _ _).trans (by linarith)

set_option maxHeartbeats 800000 in
/-- **Interval Brun–Titchmarsh bound**:
`#{p ∈ (M, M + N] : p prime} ≤ C · N / log N` for all `M : ℕ` and `N ≥ 2`. -/
theorem card_primes_Ioc_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (M N : ℕ), 2 ≤ N →
      (((Finset.Ioc M (M + N)).filter Nat.Prime).card : ℝ) ≤
        C * (N : ℝ) / Real.log (N : ℝ) := by
  obtain ⟨K, hK1, hOmega⟩ := inv_nat_omega_condition
  obtain ⟨Cfl, hCfl_nn, u₀, hu₀, z₁₀, hz₁₀, hFL⟩ := Selberg.fundamental_lemma_sieve K hK1
  obtain ⟨Cv, hCv_pos, hCv⟩ := prod_one_sub_inv_prime_le
  -- Threshold N₀ large enough so that z₁ = ⌊N^(1/(2 u₀))⌋ ≥ max z₁₀ 4 and N^(1/2) ≤ N / log N
  set z_min : ℕ := max z₁₀ 4
  have hz_min_ge4 : 4 ≤ z_min := le_max_right _ _
  have hz_min_ge_z10 : z₁₀ ≤ z_min := le_max_left _ _
  -- Choose N₀ ≥ (2 * z_min)^(2 * u₀) and N₀ ≥ 16
  set N₀ : ℕ := max 16 (Nat.ceil (((2 * z_min : ℕ) : ℝ) ^ (2 * u₀)) + 1)
  have hN₀_ge16 : 16 ≤ N₀ := le_max_left _ _
  have hN₀_ge2 : 2 ≤ N₀ := by omega
  set C_large : ℝ := 4 * u₀ * Cv * (1 + Cfl) + 8
  set C_small : ℝ := Real.log (N₀ : ℝ)
  set C : ℝ := max C_large C_small
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hC_pos, ?_⟩
  intro M N hN2
  have hNr_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogN_pos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  by_cases hN_small : N ≤ N₀
  · -- Small N: trivially card ≤ N ≤ (log N₀) * (N / log N)
    have hcard_le : (((Finset.Ioc M (M + N)).filter Nat.Prime).card : ℝ) ≤ (N : ℝ) := by
      have h1 : ((Finset.Ioc M (M + N)).filter Nat.Prime).card ≤ (Finset.Ioc M (M + N)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      rw [Nat.card_Ioc, Nat.add_sub_cancel_left] at h1
      exact_mod_cast h1
    have hlog_le : Real.log (N : ℝ) ≤ C_small :=
      Real.log_le_log hNr_pos (by exact_mod_cast hN_small)
    have hleC : C_small ≤ C := le_max_right _ _
    have hN_le : (N : ℝ) ≤ C * (N : ℝ) / Real.log (N : ℝ) := by
      rw [le_div_iff₀ hlogN_pos]
      have : Real.log (N : ℝ) ≤ C := hlog_le.trans hleC
      nlinarith
    exact hcard_le.trans hN_le
  · push_neg at hN_small
    -- Large N > N₀: apply Selberg.fundamental_lemma_sieve with D₀ = N^(1/2), z₁ = ⌊N^(1/(2 u₀))⌋₊
    set D₀ : ℝ := (N : ℝ) ^ ((1 : ℝ) / 2)
    set z₁ : ℕ := ⌊(N : ℝ) ^ ((1 : ℝ) / (2 * u₀))⌋₊
    have hD₀_pos : 0 < D₀ := Real.rpow_pos_of_pos hNr_pos _
    have hz_pow_ge : ((2 * z_min : ℕ) : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / (2 * u₀)) := by
      have h1 : (((2 * z_min : ℕ) : ℝ) ^ (2 * u₀)) ≤ (N : ℝ) := by
        have hceil : (((2 * z_min : ℕ) : ℝ) ^ (2 * u₀)) ≤
            (Nat.ceil (((2 * z_min : ℕ) : ℝ) ^ (2 * u₀)) : ℝ) := Nat.le_ceil _
        have hN_ge : Nat.ceil (((2 * z_min : ℕ) : ℝ) ^ (2 * u₀)) + 1 ≤ N := by
          have : Nat.ceil (((2 * z_min : ℕ) : ℝ) ^ (2 * u₀)) + 1 ≤ N₀ := le_max_right _ _
          omega
        have hN_ge' : (Nat.ceil (((2 * z_min : ℕ) : ℝ) ^ (2 * u₀)) : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast (by omega : Nat.ceil (((2 * z_min : ℕ) : ℝ) ^ (2 * u₀)) ≤ N)
        exact hceil.trans hN_ge'
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ 1 / (2 * u₀))
      rw [← Real.rpow_mul (by positivity)] at h2
      have hexp : 2 * u₀ * (1 / (2 * u₀)) = 1 := by field_simp
      rw [hexp, Real.rpow_one] at h2
      exact h2
    have hz₁_ge_zmin : z_min ≤ z₁ := by
      have h1 : 2 * z_min ≤ z₁ := Nat.le_floor hz_pow_ge
      omega
    have hz₁_ge4 : 4 ≤ z₁ := le_trans hz_min_ge4 hz₁_ge_zmin
    have hz₁_ge_z10 : z₁₀ ≤ z₁ := le_trans hz_min_ge_z10 hz₁_ge_zmin
    have hz₁_le_pow : (z₁ : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / (2 * u₀)) := Nat.floor_le (by positivity)
    have hz₁_pow_le_D₀ : (z₁ : ℝ) ^ u₀ ≤ D₀ := by
      calc (z₁ : ℝ) ^ u₀ ≤ ((N : ℝ) ^ ((1 : ℝ) / (2 * u₀))) ^ u₀ :=
            Real.rpow_le_rpow (by positivity) hz₁_le_pow (by linarith)
        _ = (N : ℝ) ^ (((1 : ℝ) / (2 * u₀)) * u₀) := (Real.rpow_mul hNr_pos.le _ _).symm
        _ = D₀ := by dsimp only [D₀]; congr 1; field_simp; ring
    have hz₁_ge_half_pow : (1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / (2 * u₀)) ≤ (z₁ : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((N : ℝ) ^ ((1 : ℝ) / (2 * u₀)))
      have hge2 : (2 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / (2 * u₀)) := by
        have : (2 : ℝ) ≤ ((2 * z_min : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * z_min)
        linarith
      linarith
    have hlog_z₁_ge : Real.log (N : ℝ) / (4 * u₀) ≤ Real.log (z₁ : ℝ) := by
      have hsq : (N : ℝ) ^ ((1 : ℝ) / (4 * u₀)) ≤ (z₁ : ℝ) := by
        -- Since z₁ ≥ (1/2) N^(1/(2u₀)) and N^(1/(4u₀)) ≥ 2 (as 2*z_min ≥ 8 ≥ 4)
        have h2le : (2 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / (4 * u₀)) := by
          have h4le : (4 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / (2 * u₀)) := by
            have : (4 : ℝ) ≤ ((2 * z_min : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ 2 * z_min)
            linarith
          have hsq' : ((N : ℝ) ^ ((1 : ℝ) / (4 * u₀))) ^ 2 = (N : ℝ) ^ ((1 : ℝ) / (2 * u₀)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hNr_pos.le]
            congr 1; push_cast; ring
          nlinarith [Real.rpow_nonneg hNr_pos.le ((1 : ℝ) / (4 * u₀))]
        have hmul : (N : ℝ) ^ ((1 : ℝ) / (4 * u₀)) * (N : ℝ) ^ ((1 : ℝ) / (4 * u₀)) =
            (N : ℝ) ^ ((1 : ℝ) / (2 * u₀)) := by
          rw [← Real.rpow_add hNr_pos]; congr 1; ring
        nlinarith [Real.rpow_nonneg hNr_pos.le ((1 : ℝ) / (4 * u₀))]
      calc Real.log (N : ℝ) / (4 * u₀) = ((1 : ℝ) / (4 * u₀)) * Real.log (N : ℝ) := by ring
        _ = Real.log ((N : ℝ) ^ ((1 : ℝ) / (4 * u₀))) := (Real.log_rpow hNr_pos _).symm
        _ ≤ Real.log (z₁ : ℝ) := Real.log_le_log (Real.rpow_pos_of_pos hNr_pos _) hsq
    -- Apply Fundamental Lemma to g(d) = 1 / d
    let g : ℕ → ℝ := fun d => (1 : ℝ) / (d : ℝ)
    have hg1 : g 1 = 1 := by simp [g]
    have hgmul : ∀ a b : ℕ, Nat.Coprime a b → g (a * b) = g a * g b := by
      intro a b _; simp [g, Nat.cast_mul]; ring
    have hg_bounds : ∀ p : ℕ, Nat.Prime p → 0 ≤ g p ∧ g p < 1 := by
      intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      refine ⟨by positivity, ?_⟩
      simp only [g, one_div]
      exact inv_lt_one_of_one_lt₀ (by linarith)
    obtain ⟨lamP, _, hlamP_abs, _, hlamP_supp, _, hpt, _, hsum_lamP⟩ :=
      hFL z₁ hz₁_ge_z10 D₀ hz₁_pow_le_D₀ g hg1 hgmul hg_bounds hOmega
    -- Split primes in (M, M+N] into p < z₁ and p ≥ z₁
    set P_all := (Finset.Ioc M (M + N)).filter Nat.Prime
    set P_small := P_all.filter (fun p => p < z₁)
    set P_big := P_all.filter (fun p => ¬ p < z₁)
    have hcard_split : P_all.card = P_small.card + P_big.card :=
      (Finset.filter_card_add_filter_neg_card_eq_card _).symm
    have hsmall_le : (P_small.card : ℝ) ≤ (z₁ : ℝ) := by
      have hsub : P_small ⊆ Finset.range z₁ := by
        intro p hp
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
      have h1 : P_small.card ≤ z₁ := (Finset.card_le_card hsub).trans (by rw [Finset.card_range])
      exact_mod_cast h1
    -- For every p ∈ P_big, no prime q < z₁ divides p, so 1 ≤ ∑_{d | p} lamP d
    have hbig_pt : ∀ n ∈ Finset.Ioc M (M + N),
        (if n ∈ P_big then (1 : ℝ) else 0) ≤ ∑ d ∈ n.divisors, lamP d := by
      intro n hn
      have hn_pos : 0 < n := by
        have := (Finset.mem_Ioc.mp hn).1; omega
      have hpt_n := (hpt n hn_pos).2
      by_cases hnb : n ∈ P_big
      · rw [if_pos hnb]
        have hn_pr : n.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hnb).1).2
        have hn_ge : z₁ ≤ n := Nat.le_of_not_lt (Finset.mem_filter.mp hnb).2
        have hcond : ∀ q ∈ (Finset.Ico 2 z₁).filter (fun q => Nat.Prime q ∧ g q ≠ 0), ¬ q ∣ n := by
          intro q hq hqn
          have hq_lt : q < z₁ := (Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1).2
          have hq_pr : q.Prime := (Finset.mem_filter.mp hq).2.1
          rcases hn_pr.eq_one_or_self_of_dvd q hqn with rfl | rfl
          · exact hq_pr.ne_one rfl
          · omega
        rw [if_pos hcond] at hpt_n
        exact hpt_n
      · rw [if_neg hnb]
        by_cases hcond : ∀ q ∈ (Finset.Ico 2 z₁).filter (fun q => Nat.Prime q ∧ g q ≠ 0), ¬ q ∣ n
        · rw [if_pos hcond] at hpt_n; linarith
        · rw [if_neg hcond] at hpt_n; exact hpt_n
    -- Swap sums over n ∈ Ioc M (M+N) and d ∈ Icc 1 ⌊D₀⌋₊
    have hdiv_eq : ∀ n ∈ Finset.Ioc M (M + N),
        ∑ d ∈ n.divisors, lamP d =
          ∑ d ∈ (Finset.Icc 1 ⌊D₀⌋₊).filter (fun d => d ∣ n), lamP d := by
      intro n hn
      have hn_pos : 0 < n := by have := (Finset.mem_Ioc.mp hn).1; omega
      symm
      apply Finset.sum_subset_zero_on_sdiff
      · intro d hd
        have hd_mem := (Finset.mem_filter.mp hd).1
        have hd_dvd := (Finset.mem_filter.mp hd).2
        exact Nat.mem_divisors.mpr ⟨hd_dvd, by omega⟩
      · intro d hd
        rw [Finset.mem_sdiff] at hd
        by_contra hne
        obtain ⟨hd_pos, hd_le, _, _⟩ := hlamP_supp d hne
        have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd.1).1
        exact hd.2 (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, Nat.le_floor hd_le⟩, hd_dvd⟩)
      · intro _ _; rfl
    have hbig_sum : (P_big.card : ℝ) ≤
        ∑ d ∈ Finset.Icc 1 ⌊D₀⌋₊, lamP d * (((M + N) / d - M / d : ℕ) : ℝ) := by
      have hcard_eq : (P_big.card : ℝ) =
          ∑ n ∈ Finset.Ioc M (M + N), (if n ∈ P_big then (1 : ℝ) else 0) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 2; ext n; simp only [Finset.mem_filter, P_big, P_all]; tauto
      rw [hcard_eq]
      calc ∑ n ∈ Finset.Ioc M (M + N), (if n ∈ P_big then (1 : ℝ) else 0)
          ≤ ∑ n ∈ Finset.Ioc M (M + N), ∑ d ∈ n.divisors, lamP d :=
            Finset.sum_le_sum hbig_pt
        _ = ∑ n ∈ Finset.Ioc M (M + N),
              ∑ d ∈ (Finset.Icc 1 ⌊D₀⌋₊).filter (fun d => d ∣ n), lamP d :=
            Finset.sum_congr rfl hdiv_eq
        _ = ∑ n ∈ Finset.Ioc M (M + N),
              ∑ d ∈ Finset.Icc 1 ⌊D₀⌋₊, (if d ∣ n then lamP d else 0) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_filter _ _
        _ = ∑ d ∈ Finset.Icc 1 ⌊D₀⌋₊,
              ∑ n ∈ Finset.Ioc M (M + N), (if d ∣ n then lamP d else 0) := Finset.sum_comm
        _ = ∑ d ∈ Finset.Icc 1 ⌊D₀⌋₊, lamP d * (((M + N) / d - M / d : ℕ) : ℝ) := by
            refine Finset.sum_congr rfl fun d hd => ?_
            have hd_pos : 0 < d := by have := (Finset.mem_Icc.mp hd).1; omega
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
              card_multiples_Ioc M N d hd_pos, mul_comm]
    -- Split main term N * ∑ lamP d / d and remainder ≤ 2 D₀
    have hsplit :
        ∑ d ∈ Finset.Icc 1 ⌊D₀⌋₊, lamP d * (((M + N) / d - M / d : ℕ) : ℝ) ≤
          (N : ℝ) * (∑ d ∈ Finset.Icc 1 ⌊D₀⌋₊, lamP d * g d) + 2 * D₀ := by
      have hdecomp :
          ∑ d ∈ Finset.Icc 1 ⌊D₀⌋₊, lamP d * (((M + N) / d - M / d : ℕ) : ℝ) =
            (N : ℝ) * (∑ d ∈ Finset.Icc 1 ⌊D₀⌋₊, lamP d * g d) +
            ∑ d ∈ Finset.Icc 1 ⌊D₀⌋₊,
              lamP d * ((((M + N) / d - M / d : ℕ) : ℝ) - (N : ℝ) / (d : ℝ)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun d _ => ?_
        dsimp only [g]; ring
      rw [hdecomp]
      have herr :
          ∑ d ∈ Finset.Icc 1 ⌊D₀⌋₊,
            lamP d * ((((M + N) / d - M / d : ℕ) : ℝ) - (N : ℝ) / (d : ℝ)) ≤ 2 * D₀ := by
        calc ∑ d ∈ Finset.Icc 1 ⌊D₀⌋₊,
              lamP d * ((((M + N) / d - M / d : ℕ) : ℝ) - (N : ℝ) / (d : ℝ))
            ≤ ∑ d ∈ Finset.Icc 1 ⌊D₀⌋₊, (2 : ℝ) := by
              refine Finset.sum_le_sum fun d hd => ?_
              have hd_pos : 0 < d := by have := (Finset.mem_Icc.mp hd).1; omega
              have h1 := hlamP_abs d
              have h2 := abs_sub_card_multiples_Ioc M N d hd_pos
              calc lamP d * ((((M + N) / d - M / d : ℕ) : ℝ) - (N : ℝ) / (d : ℝ))
                  ≤ |lamP d * ((((M + N) / d - M / d : ℕ) : ℝ) - (N : ℝ) / (d : ℝ))| :=
                    le_abs_self _
                _ = |lamP d| * |((((M + N) / d - M / d : ℕ) : ℝ) - (N : ℝ) / (d : ℝ))| :=
                    abs_mul _ _
                _ ≤ 1 * 2 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
                _ = 2 := one_mul 2
          _ = ((Finset.Icc 1 ⌊D₀⌋₊).card : ℝ) * 2 := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ D₀ * 2 := by
              rw [Nat.card_Icc, Nat.add_sub_cancel_right]
              exact mul_le_mul_of_nonneg_right (Nat.floor_le hD₀_pos.le) (by norm_num)
          _ = 2 * D₀ := by ring
      linarith
    -- Bound the main term using hsum_lamP and prod_one_sub_inv_prime_le
    have hV_le : (∏ q ∈ (Finset.Ico 2 z₁).filter Nat.Prime, (1 - g q)) ≤
        Cv / Real.log (z₁ : ℝ) := hCv z₁ hz₁_ge4
    have hexp_le1 : Real.exp (-(Real.log D₀ / Real.log (z₁ : ℝ))) ≤ 1 := by
      have hlogD_nn : 0 ≤ Real.log D₀ := by
        apply Real.log_nonneg
        dsimp only [D₀]
        exact Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by positivity)
      have hlogz_pos : 0 < Real.log (z₁ : ℝ) :=
        Real.log_pos (by exact_mod_cast (show 1 < z₁ by omega))
      exact Real.exp_le_one_iff.mpr (by have := div_nonneg hlogD_nn hlogz_pos.le; linarith)
    have hmain_le :
        (N : ℝ) * (∑ d ∈ Finset.Icc 1 ⌊D₀⌋₊, lamP d * g d) ≤
          4 * u₀ * Cv * (1 + Cfl) * ((N : ℝ) / Real.log (N : ℝ)) := by
      have hlogz_pos : 0 < Real.log (z₁ : ℝ) :=
        Real.log_pos (by exact_mod_cast (show 1 < z₁ by omega))
      have hV_nonneg : 0 ≤ ∏ q ∈ (Finset.Ico 2 z₁).filter Nat.Prime, (1 - g q) := by
        apply Finset.prod_nonneg
        intro q hq
        have hq2 : (2 : ℝ) ≤ (q : ℝ) := by
          exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1).1
        dsimp only [g]
        have : (1 : ℝ) / (q : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hq2
        linarith
      have h1 : ∑ d ∈ Finset.Icc 1 ⌊D₀⌋₊, lamP d * g d ≤ (Cv / Real.log (z₁ : ℝ)) * (1 + Cfl) := by
        calc ∑ d ∈ Finset.Icc 1 ⌊D₀⌋₊, lamP d * g d
            ≤ (∏ q ∈ (Finset.Ico 2 z₁).filter Nat.Prime, (1 - g q)) *
                (1 + Cfl * Real.exp (-(Real.log D₀ / Real.log (z₁ : ℝ)))) := hsum_lamP
          _ ≤ (∏ q ∈ (Finset.Ico 2 z₁).filter Nat.Prime, (1 - g q)) * (1 + Cfl) := by
              refine mul_le_mul_of_nonneg_left ?_ hV_nonneg
              nlinarith
          _ ≤ (Cv / Real.log (z₁ : ℝ)) * (1 + Cfl) :=
              mul_le_mul_of_nonneg_right hV_le (by linarith)
      have h2 : Cv / Real.log (z₁ : ℝ) ≤ 4 * u₀ * Cv / Real.log (N : ℝ) := by
        have hdiv : 1 / Real.log (z₁ : ℝ) ≤ 4 * u₀ / Real.log (N : ℝ) := by
          rw [div_le_div_iff₀ hlogz_pos hlogN_pos]
          have := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * u₀)).mp hlog_z₁_ge
          linarith
        calc Cv / Real.log (z₁ : ℝ) = Cv * (1 / Real.log (z₁ : ℝ)) := by ring
          _ ≤ Cv * (4 * u₀ / Real.log (N : ℝ)) := mul_le_mul_of_nonneg_left hdiv hCv_pos.le
          _ = 4 * u₀ * Cv / Real.log (N : ℝ) := by ring
      calc (N : ℝ) * (∑ d ∈ Finset.Icc 1 ⌊D₀⌋₊, lamP d * g d)
          ≤ (N : ℝ) * ((4 * u₀ * Cv / Real.log (N : ℝ)) * (1 + Cfl)) :=
            mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right h2 (by linarith))) hNr_pos.le
        _ = 4 * u₀ * Cv * (1 + Cfl) * ((N : ℝ) / Real.log (N : ℝ)) := by ring
    -- Bound z₁ + 2 D₀ ≤ 3 D₀ ≤ 8 * (N / log N)
    have hz₁_le_D₀ : (z₁ : ℝ) ≤ D₀ := by
      have hz1_ge1 : (1 : ℝ) ≤ (z₁ : ℝ) := by exact_mod_cast (by omega : 1 ≤ z₁)
      calc (z₁ : ℝ) = (z₁ : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (z₁ : ℝ) ^ u₀ := Real.rpow_le_rpow_of_exponent_le hz1_ge1 (by linarith)
        _ ≤ D₀ := hz₁_pow_le_D₀
    have hD₀_le : D₀ ≤ 2 * ((N : ℝ) / Real.log (N : ℝ)) := by
      -- log N = 2 log(N^(1/2)) ≤ 2 N^(1/2) = 2 D₀, so D₀ * log N ≤ 2 D₀^2 = 2 N
      have hlogD : Real.log (N : ℝ) = 2 * Real.log D₀ := by
        dsimp only [D₀]; rw [Real.log_rpow hNr_pos]; ring
      have hlogD_le : Real.log D₀ ≤ D₀ := (Real.log_le_sub_one_of_pos hD₀_pos).trans (by linarith)
      have hD₀_sq : D₀ * D₀ = (N : ℝ) := by
        dsimp only [D₀]; rw [← Real.rpow_add hNr_pos]; norm_num
      rw [show 2 * ((N : ℝ) / Real.log (N : ℝ)) = 2 * (N : ℝ) / Real.log (N : ℝ) by ring,
        le_div_iff₀ hlogN_pos]
      nlinarith
    have htotal : (P_all.card : ℝ) ≤ C_large * ((N : ℝ) / Real.log (N : ℝ)) := by
      have hcast : (P_all.card : ℝ) = (P_small.card : ℝ) + (P_big.card : ℝ) := by
        exact_mod_cast hcard_split
      dsimp only [C_large]
      linarith
    calc (P_all.card : ℝ) ≤ C_large * ((N : ℝ) / Real.log (N : ℝ)) := htotal
      _ ≤ C * ((N : ℝ) / Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ = C * (N : ℝ) / Real.log (N : ℝ) := by ring

/-- Pointwise Brun–Titchmarsh upper bound on `mrQPoly`. -/
theorem norm_mrQPoly_le_brun_titchmarsh :
    ∃ C : ℝ, 0 < C ∧
      ∀ (H P Q : ℝ) (c : ℕ → ℂ) (v : ℕ) (t : ℝ),
        2 ≤ H → 2 ≤ P → P ≤ Q → v ∈ mrI H P Q →
        (∀ n, ‖c n‖ ≤ 1) →
        4 * H ≤ Real.exp ((v : ℝ) / H) →
        ‖mrQPoly c P Q (v : ℝ) H ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C / (H * Real.log (Real.exp ((v : ℝ) / H) / H)) := by
  obtain ⟨Cbt, hCbt_pos, hBT⟩ := card_primes_Ioc_le
  refine ⟨16 * Cbt, by positivity, ?_⟩
  intro H P Q c v t hH2 hP2 hPQ hv hc1 hYH
  set Y : ℝ := Real.exp ((v : ℝ) / H)
  have hYpos : 0 < Y := Real.exp_pos _
  have hHpos : 0 < H := by linarith
  have hY_ge8 : 8 ≤ Y := by linarith
  -- Bound the norm of mrQPoly by (1 / Y) * (# primes in [Y, Y * exp(1/H)))
  set S_p : Finset ℕ := (Finset.Icc 2 ⌊Q⌋₊).filter
    (fun p => Nat.Prime p ∧ P ≤ (p : ℝ) ∧ Y ≤ (p : ℝ) ∧ (p : ℝ) < Y * Real.exp (1 / H))
  have hmrQ_eq : mrQPoly c P Q (v : ℝ) H ((1 : ℂ) + (t : ℂ) * Complex.I) =
      ∑ p ∈ S_p, c p / (p : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I) := by
    unfold mrQPoly
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext p
    simp only [S_p, Finset.mem_filter, Y]
    have hexp_eq : Real.exp (((v : ℝ) + 1) / H) = Real.exp ((v : ℝ) / H) * Real.exp (1 / H) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_eq]
  rw [hmrQ_eq]
  have hnorm_sum :
      ‖∑ p ∈ S_p, c p / (p : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        (S_p.card : ℝ) / Y := by
    calc ‖∑ p ∈ S_p, c p / (p : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ ∑ p ∈ S_p, ‖c p / (p : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)‖ := norm_sum_le _ _
      _ ≤ ∑ _p ∈ S_p, (1 : ℝ) / Y := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp_pr : p.Prime := (Finset.mem_filter.mp hp).2.1
          have hYp : Y ≤ (p : ℝ) := (Finset.mem_filter.mp hp).2.2.2.1
          rw [norm_div, Complex.norm_natCast_cpow_of_pos hp_pr.pos]
          simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
            Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self,
            add_zero, Real.rpow_one]
          calc ‖c p‖ / (p : ℝ) ≤ 1 / (p : ℝ) :=
                div_le_div_of_nonneg_right (hc1 p) (by positivity)
            _ ≤ 1 / Y := one_div_le_one_div_of_le hYpos hYp
      _ = (S_p.card : ℝ) / Y := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  -- Embed S_p into (Ioc M (M + N)).filter Nat.Prime with M = ⌊Y⌋₊ - 1, N = ⌈Y * exp(1/H)⌉₊ - M
  set M : ℕ := ⌊Y⌋₊ - 1
  set B : ℕ := ⌈Y * Real.exp (1 / H)⌉₊
  have hflY_ge8 : 8 ≤ ⌊Y⌋₊ := Nat.le_floor hY_ge8
  have hexp_ge : 1 + 1 / H ≤ Real.exp (1 / H) := by
    have := Real.add_one_le_exp (1 / H); linarith
  have hexp_le : Real.exp (1 / H) ≤ 1 + 2 / H := by
    have h1 : 1 / H ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hH2
    have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      have he1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have h3 := exp_le_one_add_exp_mul (by positivity : (0 : ℝ) ≤ 1 / H) h1
    have h4 : 2 * (1 / H) = 2 / H := by ring
    have h1H_nn : (0 : ℝ) ≤ 1 / H := by positivity
    have hmul : Real.exp (1 / 2 : ℝ) * (1 / H) ≤ 2 * (1 / H) :=
      mul_le_mul_of_nonneg_right h2 h1H_nn
    linarith
  have hYexp_ge : Y + Y / H ≤ Y * Real.exp (1 / H) := by
    have h1 := mul_le_mul_of_nonneg_left hexp_ge hYpos.le
    have h2 : Y * (1 + 1 / H) = Y + Y / H := by ring
    linarith
  have hYexp_le : Y * Real.exp (1 / H) ≤ Y + 2 * Y / H := by
    have h1 := mul_le_mul_of_nonneg_left hexp_le hYpos.le
    have h2 : Y * (1 + 2 / H) = Y + 2 * Y / H := by ring
    linarith
  have hMB : M + 2 ≤ B := by
    have h1 : (⌊Y⌋₊ : ℝ) ≤ Y := Nat.floor_le hYpos.le
    have h2 : Y * Real.exp (1 / H) ≤ (B : ℝ) := Nat.le_ceil _
    have h3 : (4 : ℝ) ≤ Y / H := (le_div_iff₀ hHpos).mpr (by linarith)
    have h4 : ((⌊Y⌋₊ - 1 + 2 : ℕ) : ℝ) ≤ (B : ℝ) := by
      rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ ⌊Y⌋₊)]
      push_cast; linarith
    exact_mod_cast h4
  set N : ℕ := B - M
  have hN2 : 2 ≤ N := by omega
  have hMN_eq : M + N = B := by omega
  have hSp_sub : S_p ⊆ (Finset.Ioc M (M + N)).filter Nat.Prime := by
    intro p hp
    have hp_pr : p.Prime := (Finset.mem_filter.mp hp).2.1
    have hYp : Y ≤ (p : ℝ) := (Finset.mem_filter.mp hp).2.2.2.1
    have hp_hi : (p : ℝ) < Y * Real.exp (1 / H) := (Finset.mem_filter.mp hp).2.2.2.2
    have hfl_le : ⌊Y⌋₊ ≤ p := Nat.floor_le_of_le hYp
    have hp_le_B : p ≤ B := by
      have : (p : ℝ) ≤ (B : ℝ) := hp_hi.le.trans (Nat.le_ceil _)
      exact_mod_cast this
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hp_pr⟩
  have hcard_BT : (S_p.card : ℝ) ≤ Cbt * (N : ℝ) / Real.log (N : ℝ) := by
    have hle : (S_p.card : ℝ) ≤ (((Finset.Ioc M (M + N)).filter Nat.Prime).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hSp_sub
    exact hle.trans (hBT M N hN2)
  -- Compare N with Y / H: Y / H ≤ N ≤ 4 * (Y / H)
  have hN_ge : Y / H ≤ (N : ℝ) := by
    have h1 : (M : ℝ) ≤ Y := by
      have : (M : ℝ) ≤ (⌊Y⌋₊ : ℝ) := by exact_mod_cast Nat.sub_le ⌊Y⌋₊ 1
      exact this.trans (Nat.floor_le hYpos.le)
    have h2 : Y * Real.exp (1 / H) ≤ (B : ℝ) := Nat.le_ceil _
    have hN_eq : (N : ℝ) = (B : ℝ) - (M : ℝ) := by exact_mod_cast Nat.cast_sub (by omega : M ≤ B)
    linarith
  have hN_le : (N : ℝ) ≤ 4 * (Y / H) := by
    have h1 : Y - 2 < (M : ℝ) := by
      have hlt := Nat.lt_floor_add_one Y
      have hM_cast : (M : ℝ) = (⌊Y⌋₊ : ℝ) - 1 := by
        exact_mod_cast Nat.cast_sub (by omega : 1 ≤ ⌊Y⌋₊)
      linarith
    have h2 : (B : ℝ) < Y * Real.exp (1 / H) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h3 : (4 : ℝ) ≤ Y / H := (le_div_iff₀ hHpos).mpr (by linarith)
    have hN_eq : (N : ℝ) = (B : ℝ) - (M : ℝ) := by exact_mod_cast Nat.cast_sub (by omega : M ≤ B)
    have h4 : Y + 2 * Y / H + 1 - (Y - 2) = 2 * (Y / H) + 3 := by ring
    linarith
  have hlogYH_pos : 0 < Real.log (Y / H) := by
    apply Real.log_pos
    rw [one_lt_div hHpos]; linarith
  have hlogN_ge : Real.log (Y / H) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (div_pos hYpos hHpos) hN_ge
  have hlogN_pos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le hlogYH_pos hlogN_ge
  calc ‖∑ p ∈ S_p, c p / (p : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ (S_p.card : ℝ) / Y := hnorm_sum
    _ ≤ (Cbt * (N : ℝ) / Real.log (N : ℝ)) / Y :=
        div_le_div_of_nonneg_right hcard_BT hYpos.le
    _ ≤ (Cbt * (4 * (Y / H)) / Real.log (Y / H)) / Y := by
        refine div_le_div_of_nonneg_right ?_ hYpos.le
        calc Cbt * (N : ℝ) / Real.log (N : ℝ)
            ≤ Cbt * (4 * (Y / H)) / Real.log (N : ℝ) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hN_le hCbt_pos.le) hlogN_pos.le
          _ ≤ Cbt * (4 * (Y / H)) / Real.log (Y / H) :=
              div_le_div_of_nonneg_left (by positivity) hlogYH_pos hlogN_ge
    _ = 4 * Cbt / (H * Real.log (Y / H)) := by field_simp; ring
    _ ≤ 16 * Cbt / (H * Real.log (Y / H)) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)

/-! ### Part 2: Pointwise High-Frequency Bound on `mrRPoly` via Inclusion–Exclusion + Halász -/

private lemma sieveFn_keepPrime_eq_ite (P Q : ℕ → ℝ) (S : Finset ℕ) (m : ℕ) (hm : 1 ≤ m) :
    sieveFn (fun p => ∀ j ∈ S, ¬ (P j ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q j)) m =
      if ∀ j ∈ S, ¬ ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ P j ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q j
      then (1 : ℂ) else 0 := by
  unfold sieveFn
  have hiff :
      (∀ p ∈ m.primeFactors, ∀ j ∈ S, ¬ (P j ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q j)) ↔
        (∀ j ∈ S, ¬ ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ P j ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q j) := by
    constructor
    · intro hall j hj ⟨p, hpr, hdvd, hPj, hpQ⟩
      exact hall p (Nat.mem_primeFactors.mpr ⟨hpr, hdvd, by omega⟩) j hj ⟨hPj, hpQ⟩
    · intro hcond p hp j hj hpj
      exact hcond j hj ⟨p, Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_mem_primeFactors hp,
        hpj.1, hpj.2⟩
  by_cases h : ∀ j ∈ S, ¬ ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ P j ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q j
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]

private lemma indicator_hasTypicalFactors_eq_sum_sieveFn
    (P Q : ℕ → ℝ) (J m : ℕ) (hm : 1 ≤ m) :
    (if HasTypicalFactors P Q J m then (1 : ℂ) else 0) =
      ∑ S ∈ (Finset.Icc 1 J).powerset,
        (-1 : ℂ) ^ S.card *
          sieveFn (fun p => ∀ j ∈ S, ¬ (P j ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q j)) m := by
  set I : Finset ℕ := Finset.Icc 1 J
  set bad : Finset ℕ := I.filter (fun j => ¬ ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ P j ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q j)
  have hbad_sub : bad ⊆ I := Finset.filter_subset _ _
  have hrhs :
      ∑ S ∈ I.powerset,
          (-1 : ℂ) ^ S.card *
            sieveFn (fun p => ∀ j ∈ S, ¬ (P j ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q j)) m =
        ∑ S ∈ bad.powerset, (-1 : ℂ) ^ S.card := by
    have h1 :
        ∑ S ∈ I.powerset,
            (-1 : ℂ) ^ S.card *
              sieveFn (fun p => ∀ j ∈ S, ¬ (P j ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q j)) m =
          ∑ S ∈ I.powerset, if S ⊆ bad then (-1 : ℂ) ^ S.card else 0 := by
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [sieveFn_keepPrime_eq_ite P Q S m hm]
      have hiff : (∀ j ∈ S, ¬ ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ P j ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q j) ↔
          S ⊆ bad := by
        constructor
        · intro h j hj
          exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mp hS hj, h j hj⟩
        · intro h j hj
          exact (Finset.mem_filter.mp (h hj)).2
      by_cases h : S ⊆ bad
      · rw [if_pos (hiff.mpr h), if_pos h, mul_one]
      · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h, mul_zero]
    rw [h1, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun h => h.2, fun h => ⟨h.trans hbad_sub, h⟩⟩
  rw [hrhs]
  have hpow_sum : ∑ S ∈ bad.powerset, (-1 : ℂ) ^ S.card = if bad = ∅ then 1 else 0 := by
    by_cases hne : bad = ∅
    · rw [if_pos hne, hne]; simp
    · rw [if_neg hne]
      have h := Finset.prod_add (s := bad) (f := fun _ => (-1 : ℂ)) (g := fun _ => (1 : ℂ))
      have hzero : ∏ _j ∈ bad, ((-1 : ℂ) + (1 : ℂ)) = 0 := by
        obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        exact Finset.prod_eq_zero hj (by ring)
      rw [hzero] at h
      calc ∑ S ∈ bad.powerset, (-1 : ℂ) ^ S.card
          = ∑ S ∈ bad.powerset, (∏ _j ∈ S, (-1 : ℂ)) * (∏ _j ∈ bad \ S, (1 : ℂ)) := by
            refine Finset.sum_congr rfl fun S _ => ?_
            simp [Finset.prod_const]
        _ = 0 := h.symm
  rw [hpow_sum]
  have htyp_iff : HasTypicalFactors P Q J m ↔ bad = ∅ := by
    unfold HasTypicalFactors
    rw [Finset.eq_empty_iff_forall_not_mem]
    constructor
    · intro h j hj
      exact (Finset.mem_filter.mp hj).2 (h j (Finset.mem_filter.mp hj).1)
    · intro h j hj
      by_contra hnot
      exact h j (Finset.mem_filter.mpr ⟨hj, hnot⟩)
  by_cases h : HasTypicalFactors P Q J m
  · rw [if_pos h, if_pos (htyp_iff.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (htyp_iff.mpr h'))]

/-- **Pointwise high-frequency bound on `mrRPoly` for typical-factorization coefficients**:
combines inclusion–exclusion over `Finset.Icc 1 J` with `high_freq_ramare_halasz`. -/
theorem norm_mrRPoly_typical_le :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε →
      ∃ X_min : ℝ, 1 < X_min ∧
        ∀ (P Q : ℕ → ℝ) (J : ℕ) (f : ℕ → ℂ) (P_L Q_L H X t₁ t : ℝ) (v : ℕ),
          IsCompletelyMultiplicative f →
          (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) →
          X_min ≤ X →
          Real.sqrt X ≤ X * Real.exp (-((v : ℝ) / H)) →
          X * Real.exp (-((v : ℝ) / H)) ≤ X →
          2 ≤ P_L → P_L ≤ Q_L → Q_L ≤ X * Real.exp (-((v : ℝ) / H)) →
          |t₁| ≤ X → |t| ≤ X / 2 →
          (∀ u : ℝ, |u| ≤ X → primeDist f t₁ X ≤ primeDist f u X) →
          t ∈ highFreqT1 f t₁ X →
          ‖mrRPoly (fun m => if HasTypicalFactors P Q J m then f m else 0)
              P_L Q_L (v : ℝ) H X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
            C * (2 : ℝ) ^ J *
              (Real.log Q_L /
                  (Real.log X ^ ((1 : ℝ) / 6 - 1 / (3 * Real.pi) - ε) * Real.log P_L) +
                Real.log X *
                  Real.exp (-(Real.log (X * Real.exp (-((v : ℝ) / H))) / (3 * Real.log Q_L)) *
                    Real.log (Real.log (X * Real.exp (-((v : ℝ) / H))) / Real.log Q_L))) := by
  obtain ⟨Ch, hCh_pos, hCh⟩ := high_freq_ramare_halasz
  refine ⟨Ch, hCh_pos, ?_⟩
  intro ε hε
  obtain ⟨X_min, hX_min, hH⟩ := hCh ε hε
  refine ⟨X_min, hX_min, ?_⟩
  intro P Q J f P_L Q_L H X t₁ t v hf_mul hf1 hX hX'_lo hX'_hi hPL2 hPLQ hQLX' ht₁ ht hmin htT1
  set X' : ℝ := X * Real.exp (-((v : ℝ) / H))
  have hX'_ge1 : 1 ≤ X' := le_trans (by
    have h1 : (1 : ℝ) ≤ X := by linarith
    exact Real.one_le_sqrt.mpr h1) hX'_lo
  -- Rewrite mrRPoly as an alternating sum of highFreqHalaszSum over S ⊆ Icc 1 J
  have hR_eq :
      mrRPoly (fun m => if HasTypicalFactors P Q J m then f m else 0)
          P_L Q_L (v : ℝ) H X ((1 : ℂ) + (t : ℂ) * Complex.I) =
        ∑ S ∈ (Finset.Icc 1 J).powerset,
          (-1 : ℂ) ^ S.card *
            highFreqHalaszSum f
              (fun p => ∀ j ∈ S, ¬ (P j ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q j))
              P_L Q_L t X' := by
    unfold mrRPoly highFreqHalaszSum
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr (by dsimp only [X']; congr 2; ring) fun m hm => ?_
    have hm1 : 1 ≤ m := le_trans (Nat.le_floor (by simpa using hX'_ge1)) (Finset.mem_Icc.mp hm).1
    have hcpow : (m : ℂ) ^ (-(1 : ℂ) - (t : ℂ) * Complex.I) =
        ((m : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I))⁻¹ := by
      rw [show -(1 : ℂ) - (t : ℂ) * Complex.I = -((1 : ℂ) + (t : ℂ) * Complex.I) by ring]
      exact Complex.cpow_neg _ _
    have hind := indicator_hasTypicalFactors_eq_sum_sieveFn P Q J m hm1
    have hleft :
        (if HasTypicalFactors P Q J m then f m else 0) =
          (if HasTypicalFactors P Q J m then (1 : ℂ) else 0) * f m := by
      split_ifs <;> simp
    rw [hleft, hind, Finset.sum_mul, Finset.sum_div, Finset.sum_div]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [hcpow, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    ring
  rw [hR_eq]
  set B : ℝ :=
    Ch * (Real.log Q_L /
        (Real.log X ^ ((1 : ℝ) / 6 - 1 / (3 * Real.pi) - ε) * Real.log P_L) +
      Real.log X *
        Real.exp (-(Real.log X' / (3 * Real.log Q_L)) *
          Real.log (Real.log X' / Real.log Q_L)))
  calc ‖∑ S ∈ (Finset.Icc 1 J).powerset,
        (-1 : ℂ) ^ S.card *
          highFreqHalaszSum f
            (fun p => ∀ j ∈ S, ¬ (P j ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q j))
            P_L Q_L t X'‖
      ≤ ∑ S ∈ (Finset.Icc 1 J).powerset,
          ‖(-1 : ℂ) ^ S.card *
            highFreqHalaszSum f
              (fun p => ∀ j ∈ S, ¬ (P j ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q j))
              P_L Q_L t X'‖ := norm_sum_le _ _
    _ ≤ ∑ _S ∈ (Finset.Icc 1 J).powerset, B := by
        refine Finset.sum_le_sum fun S _ => ?_
        rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        exact hH f hf_mul hf1 (fun p => ∀ j ∈ S, ¬ (P j ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q j))
          X X' P_L Q_L t₁ t hX hX'_lo hX'_hi hPL2 hPLQ hQLX' ht₁ ht hmin htT1
    _ = (((Finset.Icc 1 J).powerset.card : ℕ) : ℝ) * B := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = Ch * (2 : ℝ) ^ J *
          (Real.log Q_L /
              (Real.log X ^ ((1 : ℝ) / 6 - 1 / (3 * Real.pi) - ε) * Real.log P_L) +
            Real.log X *
              Real.exp (-(Real.log X' / (3 * Real.log Q_L)) *
                Real.log (Real.log X' / Real.log Q_L))) := by
        rw [Finset.card_powerset, Nat.card_Icc, Nat.add_sub_cancel_right]
        push_cast
        dsimp only [B]
        ring

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare.Section83
