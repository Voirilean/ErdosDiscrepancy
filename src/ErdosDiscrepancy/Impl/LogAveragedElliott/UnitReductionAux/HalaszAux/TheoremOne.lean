import Mathlib
import ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux.Definitions
import ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux.MertensProduct
import ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux.TheoremOneAux.SmallL

/-!
# Granville–Soundararajan, Theorem 1 (nonnegative real case)

This file assembles the two ranges of `L = ‖F(1)‖ / log x`.

* For `L ≤ 1` this is `TheoremOneAux/SmallL.lean` (`halaszTheoremOneSmallL`).
* For `L > 1` the mean value is at most `1`, while `L (log (e^γ / L) + 12/7) ≥ 1`
  for `1 ≤ L ≤ 8`; the remaining range is absorbed by the error term using the
  Mertens bound `‖F(1)‖ ≤ ∏_{p ≤ x} (1 - 1/p)⁻¹ = e^γ log x + O(1)`.

The main result is `halaszTheoremOne : HalaszTheoremOneStatement`.
-/

noncomputable section

open scoped Classical BigOperators
open MeasureTheory Set Filter

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux

open DerivativeMeanSquare

/-- Granville–Soundararajan, Theorem 1, in the nonnegative real case: for a real
multiplicative `f` with `0 ≤ f ≤ 1`, `x ≥ 3` and `T ≥ 1`, with
`L = ‖F(1)‖ / log x`,
`(1/x) |∑_{n ≤ x} f(n)| ≤ L (log (e^γ / L) + 12/7) + C (1/T + log log x / log x)`. -/
def HalaszTheoremOneStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ f : ℕ → ℝ, IsMultiplicativeReal f →
    (∀ n : ℕ, 1 ≤ n → 0 ≤ f n ∧ f n ≤ 1) →
    ∀ x T : ℝ, 3 ≤ x → 1 ≤ T →
      let L : ℝ := ‖halaszEulerProduct (fun n => (f n : ℂ)) x 1‖ / Real.log x
      (1 / x) * |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n| ≤
        L * (Real.log (Real.exp Real.eulerMascheroniConstant / L) + 12 / 7)
          + C * (1 / T + Real.log (Real.log x) / Real.log x)

/-! ### The sharp Mertens-type bound `‖F(1)‖ ≤ ∏_{p ≤ x} (1 - 1/p)⁻¹` -/

private theorem norm_eulerProduct_one_le_primeProduct {f : ℕ → ℝ}
    (hf : ∀ n : ℕ, 1 ≤ n → 0 ≤ f n ∧ f n ≤ 1) (x : ℝ) :
    ‖halaszEulerProduct (fun n => (f n : ℂ)) x 1‖ ≤ halaszPrimeProduct x := by
  have hf' : ∀ n : ℕ, 1 ≤ n → ‖(f n : ℂ)‖ ≤ 1 := by
    intro n hn
    rw [Complex.norm_real, Real.norm_of_nonneg (hf n hn).1]
    exact (hf n hn).2
  rw [halaszEulerProduct_eq_dirichletSeries hf' x (s := 1) (by simp)]
  unfold halaszDirichletSeries halaszGenDS
  have hsum : Summable (fun n : ℕ => W x n * (n : ℝ) ^ (-(1 : ℝ))) :=
    summable_W x 1 one_pos
  have hterm : ∀ n : ℕ,
      ‖halaszTruncatedFunction (fun k => (f k : ℂ)) x n * halaszNPow n (1 : ℂ)‖
        ≤ W x n * (n : ℝ) ^ (-(1 : ℝ)) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [W_zero]
    · have hnpow : ‖halaszNPow n (1 : ℂ)‖ = (n : ℝ) ^ (-(1 : ℝ)) := by
        rw [halaszNPow_eq_cpow hn.ne', Complex.norm_eq_abs, ← Complex.ofReal_natCast,
          Complex.abs_cpow_eq_rpow_re_of_pos (Nat.cast_pos.2 hn)]
        norm_num
      rw [norm_mul, hnpow]
      exact mul_le_mul_of_nonneg_right (norm_trunc_le_W hf' x n)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hs : Summable (fun n : ℕ =>
      ‖halaszTruncatedFunction (fun k => (f k : ℂ)) x n * halaszNPow n (1 : ℂ)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hsum
  have hprod : ∑' n : ℕ, W x n * (n : ℝ) ^ (-(1 : ℝ)) = halaszPrimeProduct x := by
    rw [W_tsum_eq x 1 one_pos, halaszPrimeProduct]
    exact Finset.prod_congr rfl fun p _ => by rw [Real.rpow_neg_one]
  calc ‖∑' n : ℕ,
          halaszTruncatedFunction (fun k => (f k : ℂ)) x n * halaszNPow n (1 : ℂ)‖
      ≤ ∑' n : ℕ,
          ‖halaszTruncatedFunction (fun k => (f k : ℂ)) x n * halaszNPow n (1 : ℂ)‖ :=
        norm_tsum_le_tsum_norm hs
    _ ≤ ∑' n : ℕ, W x n * (n : ℝ) ^ (-(1 : ℝ)) := tsum_le_tsum hterm hs hsum
    _ = halaszPrimeProduct x := hprod

/-! ### Elementary estimates on `L ↦ L (γ + 12/7 - log L)` -/

/-- For `1 ≤ L ≤ 8` one has `L (γ + 12/7 - log L) ≥ 1`. -/
private lemma phi_ge_one {L : ℝ} (h1 : 1 ≤ L) (h8 : L ≤ 8) :
    1 ≤ L * (Real.eulerMascheroniConstant + 12 / 7 - Real.log L) := by
  have hγ1 := Real.one_half_lt_eulerMascheroniConstant
  have hγ2 := Real.eulerMascheroniConstant_lt_two_thirds
  have hlog2lt := Real.log_two_lt_d9
  have hlog2gt := Real.log_two_gt_d9
  have hexp1 := Real.exp_one_gt_d9
  have hLpos : 0 < L := by linarith
  by_cases hLe : L ≤ Real.exp 1
  · -- `L ≤ e`
    have hlog : Real.log L ≤ 1 := by
      have h := Real.log_le_log hLpos hLe
      rwa [Real.log_exp] at h
    have hpos : (1 : ℝ) ≤ Real.eulerMascheroniConstant + 12 / 7 - Real.log L := by linarith
    have hmul := mul_le_mul h1 hpos (by norm_num) (by linarith)
    linarith
  · push_neg at hLe
    by_cases hL4 : L ≤ 4
    · -- `e ≤ L ≤ 4`
      have hlog4 : Real.log L ≤ 7 / 5 := by
        have h1' : Real.log L ≤ Real.log 4 := Real.log_le_log hLpos hL4
        have h2' : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
          norm_num
        linarith
      have hL2 : (2 : ℝ) ≤ L := by linarith
      have hpos : 57 / 70 ≤ Real.eulerMascheroniConstant + 12 / 7 - Real.log L := by linarith
      have hmul := mul_le_mul hL2 hpos (by norm_num) (by linarith)
      linarith
    · push_neg at hL4
      -- `4 ≤ L ≤ 8`: use concavity of `log` at `8`.
      have hlog8 : Real.log 8 = 3 * Real.log 2 := by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
        norm_num
      have hc1 : (1 : ℝ) / 8
          ≤ Real.eulerMascheroniConstant + 12 / 7 - Real.log 8 := by
        rw [hlog8]
        linarith
      have hc2 : Real.eulerMascheroniConstant + 12 / 7 - Real.log 8 ≤ 1 / 2 := by
        rw [hlog8]
        linarith
      have hconc : Real.log L ≤ Real.log 8 + (L - 8) / 8 := by
        have h := Real.log_le_sub_one_of_pos (show 0 < L / 8 by positivity)
        have hmul : Real.log (L / 8) = Real.log L - Real.log 8 :=
          Real.log_div hLpos.ne' (by norm_num)
        rw [hmul] at h
        have heq : L / 8 - 1 = (L - 8) / 8 := by ring
        linarith
      have hstep : L * (Real.eulerMascheroniConstant + 12 / 7 - (Real.log 8 + (L - 8) / 8))
          ≤ L * (Real.eulerMascheroniConstant + 12 / 7 - Real.log L) := by
        refine mul_le_mul_of_nonneg_left ?_ hLpos.le
        linarith
      have hsplit : L * (Real.eulerMascheroniConstant + 12 / 7 - (Real.log 8 + (L - 8) / 8))
          = 8 * (Real.eulerMascheroniConstant + 12 / 7 - Real.log 8)
            + (8 - L) * (1 - (Real.eulerMascheroniConstant + 12 / 7 - Real.log 8)
              - (8 - L) / 8) := by
        ring
      have hs : 0 ≤ 8 - L := by linarith
      have hs4 : 8 - L ≤ 4 := by linarith
      have hfac : 0 ≤ 1 - (Real.eulerMascheroniConstant + 12 / 7 - Real.log 8)
          - (8 - L) / 8 := by linarith
      have hprod : 0 ≤ (8 - L) * (1 - (Real.eulerMascheroniConstant + 12 / 7 - Real.log 8)
          - (8 - L) / 8) := mul_nonneg hs hfac
      have h8c : 1 ≤ 8 * (Real.eulerMascheroniConstant + 12 / 7 - Real.log 8) := by
        have hm := mul_le_mul_of_nonneg_left hc1 (by norm_num : (0 : ℝ) ≤ 8)
        norm_num at hm
        exact hm
      linarith

/-- For `1 ≤ L ≤ B` with `B ≥ 1`, `L (γ + 12/7 - log L) ≥ - B log B`. -/
private lemma phi_ge_neg {B L : ℝ} (hB : 1 ≤ B) (h1 : 1 ≤ L) (hLB : L ≤ B) :
    -(B * Real.log B) ≤ L * (Real.eulerMascheroniConstant + 12 / 7 - Real.log L) := by
  have hγ : 0 ≤ Real.eulerMascheroniConstant := by
    linarith [Real.one_half_lt_eulerMascheroniConstant]
  have hLpos : 0 < L := by linarith
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg h1
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg hB
  have hlog_le : Real.log L ≤ Real.log B := Real.log_le_log hLpos hLB
  have hmul : L * Real.log L ≤ B * Real.log B :=
    mul_le_mul hLB hlog_le hlogL (by linarith)
  have hLterm : 0 ≤ L * (Real.eulerMascheroniConstant + 12 / 7) := by
    have h : 0 ≤ Real.eulerMascheroniConstant + 12 / 7 := by linarith
    positivity
  nlinarith

/-! ### Theorem 1 -/

theorem halaszTheoremOne : HalaszTheoremOneStatement := by
  obtain ⟨C1, hC1, hsmall⟩ := halaszTheoremOneSmallL
  obtain ⟨Cm, hCm, hMertens⟩ := halaszMertensProduct.1
  have hγ1 : (1 / 2 : ℝ) < Real.eulerMascheroniConstant :=
    Real.one_half_lt_eulerMascheroniConstant
  have hγ2 : Real.eulerMascheroniConstant < 2 / 3 :=
    Real.eulerMascheroniConstant_lt_two_thirds
  have hexp_lt : Real.exp Real.eulerMascheroniConstant < 8 := by
    have h1' : Real.exp Real.eulerMascheroniConstant < Real.exp 1 :=
      Real.exp_lt_exp.mpr (by linarith)
    linarith [Real.exp_one_lt_d9]
  have hden_pos : 0 < 8 - Real.exp Real.eulerMascheroniConstant := by linarith
  have hlog3_gt : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 3)]
    linarith [Real.exp_one_lt_d9]
  have hlog3_pos : 0 < Real.log 3 := by linarith
  have hloglog3_pos : 0 < Real.log (Real.log 3) := Real.log_pos hlog3_gt
  set K : ℝ := Cm / (8 - Real.exp Real.eulerMascheroniConstant) with hKdef
  set K' : ℝ := max K (Real.log 3) with hK'def
  have hK'pos : 0 < K' := lt_of_lt_of_le hlog3_pos (le_max_right _ _)
  set B : ℝ := Real.exp Real.eulerMascheroniConstant + Cm / Real.log 3 with hBdef
  have hB1 : 1 ≤ B := by
    have h1' : (1 : ℝ) ≤ Real.exp Real.eulerMascheroniConstant := by
      rw [Real.one_le_exp_iff]
      linarith
    have h2' : 0 ≤ Cm / Real.log 3 := div_nonneg hCm.le hlog3_pos.le
    rw [hBdef]
    linarith
  set C : ℝ := max C1 ((1 + B * Real.log B) * K' / Real.log (Real.log 3)) with hCdef
  have hCpos : 0 < C := lt_of_lt_of_le hC1 (le_max_left _ _)
  refine ⟨C, hCpos, ?_⟩
  intro f hfm hf x T hx hT
  dsimp only
  set L : ℝ := ‖halaszEulerProduct (fun n => (f n : ℂ)) x 1‖ / Real.log x with hLdef
  have hx0 : 0 < x := by linarith
  have hlogx_gt : 1 < Real.log x := by
    rw [Real.lt_log_iff_exp_lt hx0]
    linarith [Real.exp_one_lt_d9]
  have hlogx_pos : 0 < Real.log x := by linarith
  have hlog3_le_logx : Real.log 3 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hLnn : 0 ≤ L := by
    rw [hLdef]
    positivity
  by_cases hL1 : L ≤ 1
  · -- `L ≤ 1`: this is H09C, with `C₁ ≤ C`.
    have hsmall' : (1 / x) * |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n|
        ≤ L * (Real.log (Real.exp Real.eulerMascheroniConstant / L) + 12 / 7)
          + C1 * (1 / T + Real.log (Real.log x) / Real.log x) :=
      hsmall f hfm hf x T hx hT hL1
    have herrnn' : 0 ≤ 1 / T + Real.log (Real.log x) / Real.log x := by
      have h1' : (0 : ℝ) ≤ 1 / T := by positivity
      have h2' : 0 ≤ Real.log (Real.log x) / Real.log x :=
        div_nonneg (Real.log_nonneg hlogx_gt.le) hlogx_pos.le
      linarith
    have hCmul : C1 * (1 / T + Real.log (Real.log x) / Real.log x)
        ≤ C * (1 / T + Real.log (Real.log x) / Real.log x) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) herrnn'
    linarith
  · push_neg at hL1
    -- `L > 1`: the mean value is at most `1`.
    have hLHS : (1 / x) * |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n| ≤ 1 := by
      have hfloor : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
      have hsum_le : |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n| ≤ (⌊x⌋₊ : ℝ) := by
        calc |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n|
            ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, |f n| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) := by
              refine Finset.sum_le_sum fun n hn => ?_
              have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
              rw [abs_of_nonneg (hf n hn1).1]
              exact (hf n hn1).2
          _ = (⌊x⌋₊ : ℝ) := by
              rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
              norm_num
      calc (1 / x) * |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n|
          ≤ (1 / x) * (⌊x⌋₊ : ℝ) := by
            exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ ≤ (1 / x) * x := by
            exact mul_le_mul_of_nonneg_left hfloor (by positivity)
        _ = 1 := by field_simp
    -- The key rewriting `log (e^γ / L) = γ - log L`.
    have hlogeq : L * (Real.log (Real.exp Real.eulerMascheroniConstant / L) + 12 / 7)
        = L * (Real.eulerMascheroniConstant + 12 / 7 - Real.log L) := by
      have hLpos : 0 < L := by linarith
      rw [Real.log_div (Real.exp_ne_zero _) hLpos.ne', Real.log_exp]
      ring
    rw [hlogeq]
    -- The Mertens bound on `L`.
    have hF_le : ‖halaszEulerProduct (fun n => (f n : ℂ)) x 1‖
        ≤ Real.exp Real.eulerMascheroniConstant * Real.log x + Cm := by
      have h1' := norm_eulerProduct_one_le_primeProduct hf x
      have h2' := (abs_le.mp (hMertens x hx)).2
      linarith
    have hL_le : L ≤ Real.exp Real.eulerMascheroniConstant + Cm / Real.log x := by
      rw [hLdef, div_le_iff₀ hlogx_pos]
      have h1' : (Real.exp Real.eulerMascheroniConstant + Cm / Real.log x) * Real.log x
          = Real.exp Real.eulerMascheroniConstant * Real.log x + Cm := by
        field_simp
      linarith
    have herr_nonneg : 0 ≤ C * (1 / T + Real.log (Real.log x) / Real.log x) := by
      have h1' : (0 : ℝ) ≤ 1 / T := by positivity
      have h2' : 0 ≤ Real.log (Real.log x) / Real.log x :=
        div_nonneg (Real.log_nonneg hlogx_gt.le) hlogx_pos.le
      have h3' : (0 : ℝ) ≤ C := hCpos.le
      positivity
    by_cases hcase : K ≤ Real.log x
    · -- Large `log x`: `L ≤ 8`, so the main term already dominates `1`.
      have hKle := hcase
      rw [hKdef] at hKle
      have h1' : Cm ≤ Real.log x * (8 - Real.exp Real.eulerMascheroniConstant) :=
        (div_le_iff₀ hden_pos).mp hKle
      have h2' : Cm / Real.log x ≤ 8 - Real.exp Real.eulerMascheroniConstant := by
        rw [div_le_iff₀ hlogx_pos]
        linarith
      have hLe8 : L ≤ 8 := by linarith
      have hphi : 1 ≤ L * (Real.eulerMascheroniConstant + 12 / 7 - Real.log L) :=
        phi_ge_one hL1.le hLe8
      linarith
    · -- Bounded `log x`: the error term `log log x / log x` dominates.
      push_neg at hcase
      have hlogx_le_K' : Real.log x ≤ K' := hcase.le.trans (le_max_left _ _)
      have hL_le_B : L ≤ B := by
        have h1' : Cm / Real.log x ≤ Cm / Real.log 3 :=
          div_le_div_of_nonneg_left hCm.le hlog3_pos hlog3_le_logx
        rw [hBdef]
        linarith
      have hphi : -(B * Real.log B)
          ≤ L * (Real.eulerMascheroniConstant + 12 / 7 - Real.log L) :=
        phi_ge_neg hB1 hL1.le hL_le_B
      have hpsi : Real.log (Real.log 3) / K' ≤ Real.log (Real.log x) / Real.log x := by
        have hnum : Real.log (Real.log 3) ≤ Real.log (Real.log x) :=
          Real.log_le_log hlog3_pos hlog3_le_logx
        rw [div_le_div_iff₀ hK'pos hlogx_pos]
        exact mul_le_mul hnum hlogx_le_K' hlogx_pos.le (by linarith)
      have hCge : (1 + B * Real.log B) * K' / Real.log (Real.log 3) ≤ C :=
        le_max_right _ _
      have hstep1 : 1 + B * Real.log B ≤ C * (Real.log (Real.log 3) / K') := by
        have hpos : 0 < Real.log (Real.log 3) / K' := div_pos hloglog3_pos hK'pos
        calc 1 + B * Real.log B
            = ((1 + B * Real.log B) * K' / Real.log (Real.log 3)) *
                (Real.log (Real.log 3) / K') := by
              field_simp
          _ ≤ C * (Real.log (Real.log 3) / K') :=
              mul_le_mul_of_nonneg_right hCge hpos.le
      have hstep2 : C * (Real.log (Real.log 3) / K')
          ≤ C * (Real.log (Real.log x) / Real.log x) :=
        mul_le_mul_of_nonneg_left hpsi hCpos.le
      have hTpos : (0 : ℝ) < 1 / T := by positivity
      have hstep3 : C * (Real.log (Real.log x) / Real.log x)
          ≤ C * (1 / T + Real.log (Real.log x) / Real.log x) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hTpos.le) hCpos.le
      linarith

end ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux
