import Mathlib
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound.HalaszProp.Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound.HalaszProp.Shiu.MainLarge

/-!
# Shiu's Brun–Titchmarsh bound (GHS Lemma 2.3, `q = 1`, `κ = 1`)

`shiu_large` gives the bound for `x ≥ X₀`. For `2 ≤ x < X₀` the trivial bound `x` suffices,
since `log x ≤ log X₀` and the exponential factor is at least one.
-/

noncomputable section
open scoped Classical BigOperators
open ErdosDiscrepancy.Specs.Statements

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound

/-- GHS Lemma 2.3 (Shiu) for completely multiplicative `0 ≤ g ≤ 1`, all `x ≥ 2`. -/
theorem ghsShiu : GHSShiuStatement := by
  obtain ⟨C, hC, X₀, _hX₀, h⟩ := ShiuAux.shiu_large
  refine ⟨max C (Real.log X₀), lt_of_lt_of_le hC (le_max_left _ _), ?_⟩
  intro g x hg hg01 hx
  have hx0 : 0 < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hS : 0 ≤ ∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime, g p / (p : ℝ) := by
    refine Finset.sum_nonneg fun p hp => ?_
    have hp' := (Finset.mem_filter.mp hp).2.one_le
    exact div_nonneg (hg01 p hp').1 (Nat.cast_nonneg p)
  have hE := Real.one_le_exp hS
  have hxl : 0 ≤ x / Real.log x := (div_pos hx0 hlx).le
  by_cases hX : X₀ ≤ x
  · refine (h g x hg hg01 hX).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hxl) (Real.exp_nonneg _)
  · push_neg at hX
    have h1 : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, g n ≤ x := by
      refine (Finset.sum_le_sum fun n hn => (hg01 n (Finset.mem_Icc.mp hn).1).2).trans ?_
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one, Nat.add_sub_cancel]
      exact Nat.floor_le hx0.le
    refine h1.trans ?_
    have h2 : Real.log x ≤ max C (Real.log X₀) :=
      le_trans (Real.log_le_log hx0 hX.le) (le_max_right _ _)
    have h3 : x ≤ max C (Real.log X₀) * (x / Real.log x) := by
      rw [mul_div_assoc', le_div_iff₀ hlx, mul_comm]
      exact mul_le_mul_of_nonneg_right h2 hx0.le
    refine h3.trans (le_mul_of_one_le_right ?_ hE)
    exact mul_nonneg (le_trans hC.le (le_max_left _ _)) hxl

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound
