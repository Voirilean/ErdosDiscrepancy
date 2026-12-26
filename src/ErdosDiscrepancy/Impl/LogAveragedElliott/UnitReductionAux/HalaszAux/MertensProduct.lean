import Mathlib
import SelbergSieve.Impl.GreenTao.ChenCount.SiftedLower.SieveDensity.MertensThird
import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.Preliminaries
import ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux.Definitions

/-!
# Mertens product bounds and the nonnegative Euler-product deficit estimate

This file implements the Mertens-product and deficit comparison inputs for the
Halász mean-value theorem, following Granville–Soundararajan, *Decay of mean-values of
multiplicative functions* (`arXiv:math/9911246`), §§1 and 4, and Tao,
`arXiv:1509.05422v4`, Proposition 2.1.

* `exists_halaszPrimeProduct_mertens_bound`:
  `∏_{p ≤ x} (1 - 1/p)⁻¹ = e^γ log x + O(1)` for `x ≥ 3`, derived by exponentiating
  the logarithmic Mertens third theorem `Selberg.SieveDensity.mertens_third_log_bound`.
* `norm_halaszLocalFactor_le_deficit`: the per-prime bound
  `‖1 + ∑_{k ≥ 1} f(p^k) p^{-k}‖ ≤ (1 - 1/p)⁻¹ exp(p⁻²) exp(-(1 - f(p))/p)`
  for `0 ≤ f ≤ 1`.
* `norm_halaszEulerProduct_le_deficit`: multiplying the local estimates gives, for real
  multiplicative `f` with `0 ≤ f(n) ≤ 1` and `x ≥ 2`,
  `‖F_f(1)‖ ≤ (∏_{p ≤ x} (1 - 1/p)⁻¹) exp(∑_{p ≤ x} 1/p²) exp(-S)`
  where `S = primeRecipDeficit f x`.
* `halaszPrimeSquareSum_nonneg`, `halaszPrimeSquareSum_le_two`:
  `0 ≤ ∑_{p ≤ x} 1/p² ≤ 2`.

The bundled contract is `HalaszMertensProductStatement`, proved by
`halaszMertensProduct`.
-/

noncomputable section

open scoped Classical BigOperators

open ErdosDiscrepancy.Specs.Statements

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux

/-! ### Elementary exponential estimates -/

/-- For every real `x`, `|exp x - 1| ≤ |x| exp |x|`. -/
private theorem abs_exp_sub_one_le (x : ℝ) :
    |Real.exp x - 1| ≤ |x| * Real.exp |x| := by
  have hx0 : 0 ≤ |x| := abs_nonneg x
  have hexp_ge_one : 1 ≤ Real.exp |x| := Real.one_le_exp hx0
  have hneg_le : -|x| ≤ x := neg_abs_le x
  have hle_abs : x ≤ |x| := le_abs_self x
  have hlow : 1 - |x| ≤ Real.exp (-|x|) := by
    have := Real.add_one_le_exp (-|x|)
    linarith
  have hexp_neg_le : Real.exp (-|x|) ≤ Real.exp x := Real.exp_le_exp.mpr hneg_le
  have hexp_le : Real.exp x ≤ Real.exp |x| := Real.exp_le_exp.mpr hle_abs
  have hprod_exp_neg : Real.exp (-|x|) * Real.exp |x| = 1 := by
    rw [← Real.exp_add]
    simp
  have hmul : (1 - Real.exp (-|x|)) * Real.exp |x| = Real.exp |x| - 1 := by
    rw [sub_mul, one_mul, hprod_exp_neg]
  have hbound1 : 1 - Real.exp (-|x|) ≤ |x| := by linarith
  have hbound1' : Real.exp |x| - 1 ≤ |x| * Real.exp |x| := by
    calc Real.exp |x| - 1 = (1 - Real.exp (-|x|)) * Real.exp |x| := hmul.symm
      _ ≤ |x| * Real.exp |x| := mul_le_mul_of_nonneg_right hbound1 (Real.exp_pos _).le
  have hbound2 : 1 - Real.exp x ≤ |x| * Real.exp |x| := by
    have h2 : 1 - Real.exp x ≤ 1 - Real.exp (-|x|) := by linarith
    have h3 : |x| ≤ |x| * Real.exp |x| := by
      nth_rewrite 1 [← mul_one |x|]
      exact mul_le_mul_of_nonneg_left hexp_ge_one hx0
    linarith
  rw [abs_le]
  constructor <;> linarith

/-- If `|x| ≤ K` with `K ≥ 0`, then `|exp x - 1| ≤ K exp K`. -/
private theorem abs_exp_sub_one_le_of_abs_le {x K : ℝ} (hK : 0 ≤ K) (hx : |x| ≤ K) :
    |Real.exp x - 1| ≤ K * Real.exp K := by
  calc |Real.exp x - 1| ≤ |x| * Real.exp |x| := abs_exp_sub_one_le x
    _ ≤ K * Real.exp K := by
        exact mul_le_mul hx (Real.exp_le_exp.mpr hx) (Real.exp_pos _).le hK

/-! ### Mertens product bound -/

/-- `∏_{p ≤ x} (1 - 1/p)⁻¹` is the exponential of the logarithmic Mertens sum. -/
private theorem halaszPrimeProduct_eq_exp (x : ℝ) :
    halaszPrimeProduct x =
      Real.exp (∑ p ∈ halaszPrimes x, -Real.log (1 - (1 : ℝ) / (p : ℝ))) := by
  unfold halaszPrimeProduct
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp2 : 2 ≤ p := (mem_halaszPrimes.mp hp).1.two_le
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  have hpinv : (1 : ℝ) / (p : ℝ) ≤ (1 : ℝ) / 2 := by
    exact one_div_le_one_div_of_le (by norm_num) hpR
  have hpos : 0 < 1 - (1 : ℝ) / (p : ℝ) := by linarith
  have hqe : (p : ℝ)⁻¹ = (1 : ℝ) / (p : ℝ) := by rw [one_div]
  rw [hqe]
  rw [Real.exp_neg, Real.exp_log hpos]

/-- Mertens product bound `∏_{p ≤ x} (1 - 1/p)⁻¹ = e^γ log x + O(1)` for `x ≥ 3`,
obtained by exponentiating `Selberg.SieveDensity.mertens_third_log_bound`. -/
private theorem exists_halaszPrimeProduct_mertens_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 3 ≤ x →
      |halaszPrimeProduct x -
        Real.exp Real.eulerMascheroniConstant * Real.log x| ≤ C := by
  obtain ⟨C₀, hC₀pos, hC₀⟩ := Selberg.SieveDensity.mertens_third_log_bound
  have hlog3pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let K : ℝ := C₀ / Real.log 3
  have hKnonneg : 0 ≤ K := div_nonneg hC₀pos.le hlog3pos.le
  let C : ℝ := Real.exp Real.eulerMascheroniConstant * (C₀ * Real.exp K + 1 / 3) + 1
  refine ⟨C, ?_, ?_⟩
  · have hexpγpos : 0 < Real.exp Real.eulerMascheroniConstant := Real.exp_pos _
    have hinner : 0 ≤ C₀ * Real.exp K + 1 / 3 := by positivity
    have hprod : 0 ≤ Real.exp Real.eulerMascheroniConstant *
        (C₀ * Real.exp K + 1 / 3) := mul_nonneg hexpγpos.le hinner
    dsimp [C]
    linarith
  · intro x hx
    let z : ℕ := ⌊x⌋₊
    have hz3 : 3 ≤ z := Nat.le_floor hx
    have hzR3 : (3 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz3
    have hzpos : (0 : ℝ) < (z : ℝ) := by linarith
    have hzfloorle : (z : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hzlt : x < (z : ℝ) + 1 := Nat.lt_floor_add_one x
    have hxpos : (0 : ℝ) < x := by linarith
    have hlogzpos : 0 < Real.log (z : ℝ) := by
      apply Real.log_pos
      exact_mod_cast (show 1 < z by omega)
    have hlog3le : Real.log 3 ≤ Real.log (z : ℝ) :=
      Real.log_le_log (by norm_num) hzR3
    let A : ℝ := ∑ p ∈ (Finset.Icc 2 z).filter Nat.Prime,
      -Real.log (1 - (1 : ℝ) / (p : ℝ))
    have hA := hC₀ z hz3
    let D : ℝ := A - Real.log (Real.log (z : ℝ)) - Real.eulerMascheroniConstant
    have hDabs : |D| ≤ C₀ / Real.log (z : ℝ) := by
      simpa [D, A] using hA
    have hDleK : |D| ≤ K := by
      have hquot : C₀ / Real.log (z : ℝ) ≤ C₀ / Real.log 3 :=
        div_le_div_of_nonneg_left hC₀pos.le hlog3pos hlog3le
      linarith
    have hDexp_abs : |Real.exp D - 1| ≤ |D| * Real.exp K := by
      calc |Real.exp D - 1| ≤ |D| * Real.exp |D| := abs_exp_sub_one_le D
        _ ≤ |D| * Real.exp K :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hDleK) (abs_nonneg D)
    have hProd : halaszPrimeProduct x = Real.exp A := by
      rw [halaszPrimeProduct_eq_exp]
      congr 1
    have hAdecomp : Real.exp A =
        Real.exp Real.eulerMascheroniConstant * Real.log (z : ℝ) * Real.exp D := by
      have hAeq : A = Real.log (Real.log (z : ℝ)) + Real.eulerMascheroniConstant + D := by
        dsimp [D]
        ring
      rw [hAeq, Real.exp_add, Real.exp_add, Real.exp_log hlogzpos]
      ring
    have hlogdiff : |Real.log x - Real.log (z : ℝ)| ≤ 1 / 3 := by
      have hxz1 : 1 ≤ x / (z : ℝ) := by
        rw [one_le_div hzpos]
        exact hzfloorle
      have hdivpos : 0 < x / (z : ℝ) := div_pos hxpos hzpos
      have hlogeq : Real.log (x / (z : ℝ)) = Real.log x - Real.log (z : ℝ) :=
        Real.log_div (ne_of_gt hxpos) (ne_of_gt hzpos)
      rw [← hlogeq]
      have hnonneg : 0 ≤ Real.log (x / (z : ℝ)) := Real.log_nonneg hxz1
      have hle := Real.log_le_sub_one_of_pos hdivpos
      have hxzlt : x / (z : ℝ) ≤ 1 + 1 / (z : ℝ) := by
        have h1 : x / (z : ℝ) ≤ ((z : ℝ) + 1) / (z : ℝ) :=
          div_le_div_of_nonneg_right hzlt.le hzpos.le
        have h2 : ((z : ℝ) + 1) / (z : ℝ) = 1 + 1 / (z : ℝ) := by
          field_simp [ne_of_gt hzpos]
        linarith
      have hz3inv : 1 / (z : ℝ) ≤ 1 / 3 :=
        one_div_le_one_div_of_le (by norm_num) hzR3
      have hbound : Real.log (x / (z : ℝ)) ≤ 1 / 3 := by
        calc Real.log (x / (z : ℝ)) ≤ x / (z : ℝ) - 1 := hle
          _ ≤ 1 / (z : ℝ) := by linarith
          _ ≤ 1 / 3 := hz3inv
      rw [abs_of_nonneg hnonneg]
      exact hbound
    have hboundmain :
        |halaszPrimeProduct x - Real.exp Real.eulerMascheroniConstant * Real.log x| ≤
          Real.exp Real.eulerMascheroniConstant * (C₀ * Real.exp K + 1 / 3) := by
      have hexpγpos : 0 < Real.exp Real.eulerMascheroniConstant := Real.exp_pos _
      have hrewrite : Real.exp A - Real.exp Real.eulerMascheroniConstant * Real.log x
          = Real.exp Real.eulerMascheroniConstant *
              ((Real.log (z : ℝ) * (Real.exp D - 1)) -
                (Real.log x - Real.log (z : ℝ))) := by
        rw [hAdecomp]
        ring
      have hfirst : |Real.log (z : ℝ) * (Real.exp D - 1)| ≤ C₀ * Real.exp K := by
        rw [abs_mul, abs_of_pos hlogzpos]
        calc Real.log (z : ℝ) * |Real.exp D - 1|
            ≤ Real.log (z : ℝ) * (|D| * Real.exp K) :=
              mul_le_mul_of_nonneg_left hDexp_abs hlogzpos.le
          _ = (Real.log (z : ℝ) * |D|) * Real.exp K := by ring
          _ ≤ C₀ * Real.exp K := by
              apply mul_le_mul_of_nonneg_right _ (Real.exp_pos K).le
              calc Real.log (z : ℝ) * |D|
                  ≤ Real.log (z : ℝ) * (C₀ / Real.log (z : ℝ)) :=
                    mul_le_mul_of_nonneg_left hDabs hlogzpos.le
                _ = C₀ := by field_simp [ne_of_gt hlogzpos]
      have hsecond : |Real.log x - Real.log (z : ℝ)| ≤ 1 / 3 := hlogdiff
      rw [hProd, hrewrite, abs_mul, abs_of_pos hexpγpos]
      apply mul_le_mul_of_nonneg_left _ hexpγpos.le
      calc |(Real.log (z : ℝ) * (Real.exp D - 1)) -
              (Real.log x - Real.log (z : ℝ))|
          ≤ |Real.log (z : ℝ) * (Real.exp D - 1)| +
              |Real.log x - Real.log (z : ℝ)| := abs_sub _ _
        _ ≤ C₀ * Real.exp K + 1 / 3 := add_le_add hfirst hsecond
    have hCbound : Real.exp Real.eulerMascheroniConstant *
        (C₀ * Real.exp K + 1 / 3) ≤ C := by
      dsimp [C]
      linarith
    exact hboundmain.trans hCbound

/-! ### Local and global Euler-product bounds -/

set_option maxHeartbeats 1000000 in
/-- Per-prime local factor estimate for nonnegative functions `0 ≤ f ≤ 1`:
`‖1 + ∑_{k ≥ 1} f(p^k) p^{-k}‖ ≤ (1 - 1/p)⁻¹ exp(p⁻²) exp(-(1 - f(p))/p)`. -/
private theorem norm_halaszLocalFactor_le_deficit
    {f : ℕ → ℝ} (hf01 : ∀ n : ℕ, 1 ≤ n → 0 ≤ f n ∧ f n ≤ 1)
    {p : ℕ} (hp : 2 ≤ p) :
    ‖halaszLocalFactor (fun n => (f n : ℂ)) p 1‖ ≤
      (1 - (p : ℝ)⁻¹)⁻¹ * Real.exp (((p : ℝ) ^ 2)⁻¹) *
        Real.exp (-(1 - f p) / (p : ℝ)) := by
  let g : ℕ → ℂ := fun n => (f n : ℂ)
  have hg : ∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ 1 := by
    intro n hn
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hf01 n hn).1]
    exact (hf01 n hn).2
  have hp0 : 0 < p := by omega
  have hpR1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
  have hpR0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hpRinv : (p : ℝ)⁻¹ < 1 := (inv_lt_one₀ hpR0).mpr hpR1
  have h1m_pos : 0 < 1 - (p : ℝ)⁻¹ := by linarith
  have hApos : 0 < (1 - (p : ℝ)⁻¹)⁻¹ := inv_pos.mpr h1m_pos
  have hsumm : Summable (fun k : ℕ => ‖halaszLocalTerm g p 1 k‖) :=
    summable_halaszLocalTerm_norm hg hp (by norm_num)
  have hsumm1 : Summable (fun k : ℕ => ‖halaszLocalTerm g p 1 (k + 1)‖) :=
    (summable_nat_add_iff 1).mpr hsumm
  have hsumm2 : Summable (fun k : ℕ => ‖halaszLocalTerm g p 1 (k + 2)‖) :=
    (summable_nat_add_iff 2).mpr hsumm
  have hterm1 : ‖halaszLocalTerm g p 1 1‖ = f p / (p : ℝ) := by
    rw [halaszLocalTerm]
    simp only [one_ne_zero, if_false, halaszPrimePow, pow_one]
    rw [norm_mul]
    have hfnn : ‖g p‖ = f p := by
      have h1 : ‖g p‖ = Complex.abs (f p : ℂ) := by
        dsimp [g]
      calc ‖g p‖ = Complex.abs (f p : ℂ) := h1
        _ = |f p| := Complex.abs_ofReal _
        _ = f p := abs_of_nonneg (hf01 p (by omega)).1
    have hbase : ((p : ℝ) ^ (-(1 : ℂ).re)) = (p : ℝ)⁻¹ := by
      rw [Complex.one_re]
      exact Real.rpow_neg_one (p : ℝ)
    have hnp : ‖halaszNPow p 1‖ = (p : ℝ)⁻¹ := by
      have h := norm_halaszNPow_primePow (p := p) (k := 1) (s := 1) hp
      rw [hbase, pow_one] at h
      simpa using h
    rw [hfnn, hnp, div_eq_mul_inv]
  have hterm2 : ∀ k : ℕ,
      ‖halaszLocalTerm g p 1 (k + 2)‖ ≤ ((p : ℝ)⁻¹) ^ (k + 2) := by
    intro k
    have hbase : ((p : ℝ) ^ (-(1 : ℂ).re)) = (p : ℝ)⁻¹ := by
      rw [Complex.one_re]
      exact Real.rpow_neg_one (p : ℝ)
    have h := halaszLocalTerm_norm_le hg hp (s := 1) (by norm_num) (k + 2)
    rw [hbase] at h
    exact h
  have hr0 : 0 ≤ (p : ℝ)⁻¹ := by positivity
  have hgeom : Summable (fun k : ℕ => ((p : ℝ)⁻¹) ^ k) :=
    summable_geometric_of_lt_one hr0 hpRinv
  have hsumm_geom : Summable (fun k : ℕ => ((p : ℝ)⁻¹) ^ (k + 2)) := by
    have h := (summable_nat_add_iff 2 (f := fun k : ℕ => ((p : ℝ)⁻¹) ^ k)).mpr hgeom
    simpa using h
  have htail : ∑' k : ℕ, ‖halaszLocalTerm g p 1 (k + 2)‖ ≤
      ∑' k : ℕ, ((p : ℝ)⁻¹) ^ (k + 2) :=
    tsum_le_tsum hterm2 hsumm2 hsumm_geom
  have hgeom_val : ∑' k : ℕ, ((p : ℝ)⁻¹) ^ (k + 2) =
      1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
    have hfun : (fun k : ℕ => ((p : ℝ)⁻¹) ^ (k + 2)) =
        (fun k : ℕ => ((p : ℝ)⁻¹) ^ 2 * ((p : ℝ)⁻¹) ^ k) := by
      funext k
      rw [pow_add]
      ring
    rw [hfun, tsum_mul_left, tsum_geometric_of_lt_one hr0 hpRinv]
    have hpne : (p : ℝ) ≠ 0 := ne_of_gt hpR0
    have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have h1mne : 1 - (p : ℝ)⁻¹ ≠ 0 := ne_of_gt h1m_pos
    field_simp [hpne, hpm1, h1mne]
    ring
  have hstep1 : ‖halaszLocalFactor g p 1‖ ≤ ∑' k : ℕ, ‖halaszLocalTerm g p 1 k‖ := by
    rw [halaszLocalFactor]
    exact norm_tsum_le_tsum_norm hsumm
  have hsplit : ∑' k : ℕ, ‖halaszLocalTerm g p 1 k‖ =
      1 + f p / (p : ℝ) + ∑' k : ℕ, ‖halaszLocalTerm g p 1 (k + 2)‖ := by
    have h0 : ‖halaszLocalTerm g p 1 0‖ = 1 := by simp
    have hstep0 := tsum_eq_zero_add
      (f := fun k : ℕ => ‖halaszLocalTerm g p 1 k‖) hsumm
    have hstep1 := tsum_eq_zero_add
      (f := fun k : ℕ => ‖halaszLocalTerm g p 1 (k + 1)‖) hsumm1
    calc ∑' k : ℕ, ‖halaszLocalTerm g p 1 k‖
        = ‖halaszLocalTerm g p 1 0‖ +
            ∑' k : ℕ, ‖halaszLocalTerm g p 1 (k + 1)‖ := hstep0
      _ = 1 + ∑' k : ℕ, ‖halaszLocalTerm g p 1 (k + 1)‖ := by rw [h0]
      _ = 1 + (‖halaszLocalTerm g p 1 1‖ +
            ∑' k : ℕ, ‖halaszLocalTerm g p 1 (k + 2)‖) := by rw [hstep1]
      _ = 1 + (f p / (p : ℝ) + ∑' k : ℕ, ‖halaszLocalTerm g p 1 (k + 2)‖) := by
            rw [hterm1]
      _ = 1 + f p / (p : ℝ) + ∑' k : ℕ, ‖halaszLocalTerm g p 1 (k + 2)‖ := by ring
  have hloc1 : ‖halaszLocalFactor g p 1‖ ≤
      1 + f p / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
    have htail' : ∑' k : ℕ, ‖halaszLocalTerm g p 1 (k + 2)‖ ≤
        1 / ((p : ℝ) * ((p : ℝ) - 1)) := htail.trans_eq hgeom_val
    calc ‖halaszLocalFactor g p 1‖
        ≤ ∑' k : ℕ, ‖halaszLocalTerm g p 1 k‖ := hstep1
      _ = 1 + f p / (p : ℝ) + ∑' k : ℕ, ‖halaszLocalTerm g p 1 (k + 2)‖ := hsplit
      _ ≤ 1 + f p / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by linarith
  have hAexpr : 1 + f p / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1)) =
      (1 - (p : ℝ)⁻¹)⁻¹ - (1 - f p) / (p : ℝ) := by
    have hpne : (p : ℝ) ≠ 0 := ne_of_gt hpR0
    have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have h1mne : 1 - (p : ℝ)⁻¹ ≠ 0 := ne_of_gt h1m_pos
    field_simp [hpne, hpm1, h1mne]
    ring
  have hloc2 : ‖halaszLocalFactor g p 1‖ ≤
      (1 - (p : ℝ)⁻¹)⁻¹ - (1 - f p) / (p : ℝ) := by
    calc ‖halaszLocalFactor g p 1‖
        ≤ 1 + f p / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1)) := hloc1
      _ = (1 - (p : ℝ)⁻¹)⁻¹ - (1 - f p) / (p : ℝ) := hAexpr
  let δ : ℝ := 1 - f p
  have hδ0 : 0 ≤ δ := by
    dsimp [δ]
    linarith [(hf01 p (by omega)).2]
  have hδ1 : δ ≤ 1 := by
    dsimp [δ]
    linarith [(hf01 p (by omega)).1]
  have hAident : (1 - (p : ℝ)⁻¹)⁻¹ *
      (1 - δ * (1 - (p : ℝ)⁻¹) / (p : ℝ)) =
      (1 - (p : ℝ)⁻¹)⁻¹ - δ / (p : ℝ) := by
    have hA_mul : (1 - (p : ℝ)⁻¹)⁻¹ * (1 - (p : ℝ)⁻¹) = 1 :=
      inv_mul_cancel₀ (ne_of_gt h1m_pos)
    calc (1 - (p : ℝ)⁻¹)⁻¹ *
          (1 - δ * (1 - (p : ℝ)⁻¹) / (p : ℝ))
        = (1 - (p : ℝ)⁻¹)⁻¹ -
            ((1 - (p : ℝ)⁻¹)⁻¹ * (1 - (p : ℝ)⁻¹)) * (δ / (p : ℝ)) := by ring
      _ = (1 - (p : ℝ)⁻¹)⁻¹ - δ / (p : ℝ) := by rw [hA_mul]; ring
  have hexp1 : 1 - δ * (1 - (p : ℝ)⁻¹) / (p : ℝ) ≤
      Real.exp (-(δ * (1 - (p : ℝ)⁻¹) / (p : ℝ))) := by
    have := Real.add_one_le_exp (-(δ * (1 - (p : ℝ)⁻¹) / (p : ℝ)))
    linarith
  have hexp2 : Real.exp (-(δ * (1 - (p : ℝ)⁻¹) / (p : ℝ))) ≤
      Real.exp (((p : ℝ) ^ 2)⁻¹ - δ / (p : ℝ)) := by
    apply Real.exp_le_exp.mpr
    have hkey : δ * (1 - (p : ℝ)⁻¹) / (p : ℝ) =
        δ / (p : ℝ) - δ * ((p : ℝ) ^ 2)⁻¹ := by
      have hpne : (p : ℝ) ≠ 0 := ne_of_gt hpR0
      field_simp [hpne]
      ring
    have hnonneg : 0 ≤ ((p : ℝ) ^ 2)⁻¹ := by positivity
    have hmul : δ * ((p : ℝ) ^ 2)⁻¹ ≤ ((p : ℝ) ^ 2)⁻¹ := by
      have := mul_le_mul_of_nonneg_right hδ1 hnonneg
      simpa using this
    rw [hkey]
    linarith
  have hkey_bound :
      (1 - (p : ℝ)⁻¹)⁻¹ - δ / (p : ℝ) ≤
        (1 - (p : ℝ)⁻¹)⁻¹ * Real.exp (((p : ℝ) ^ 2)⁻¹) *
          Real.exp (-δ / (p : ℝ)) := by
    calc (1 - (p : ℝ)⁻¹)⁻¹ - δ / (p : ℝ)
        = (1 - (p : ℝ)⁻¹)⁻¹ *
            (1 - δ * (1 - (p : ℝ)⁻¹) / (p : ℝ)) := hAident.symm
      _ ≤ (1 - (p : ℝ)⁻¹)⁻¹ *
            Real.exp (-(δ * (1 - (p : ℝ)⁻¹) / (p : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp1 hApos.le
      _ ≤ (1 - (p : ℝ)⁻¹)⁻¹ *
            Real.exp (((p : ℝ) ^ 2)⁻¹ - δ / (p : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp2 hApos.le
      _ = (1 - (p : ℝ)⁻¹)⁻¹ * Real.exp (((p : ℝ) ^ 2)⁻¹) *
            Real.exp (-δ / (p : ℝ)) := by
          have hexp_split : Real.exp (((p : ℝ) ^ 2)⁻¹ - δ / (p : ℝ)) =
              Real.exp (((p : ℝ) ^ 2)⁻¹) * Real.exp (-δ / (p : ℝ)) := by
            rw [← Real.exp_add]
            congr 1
            ring
          rw [hexp_split]
          ring
  exact hloc2.trans (by simpa [g, δ] using hkey_bound)

set_option maxHeartbeats 1000000 in
/-- Euler-product deficit estimate: for real multiplicative `f` with `0 ≤ f(n) ≤ 1`
and `x ≥ 2`,
`‖F_f(1)‖ ≤ (∏_{p ≤ x} (1 - 1/p)⁻¹) exp(∑_{p ≤ x} 1/p²) exp(-S)`,
`S = primeRecipDeficit f x`. -/
private theorem norm_halaszEulerProduct_le_deficit
    {f : ℕ → ℝ} (_hfmult : IsMultiplicativeReal f)
    (hf01 : ∀ n : ℕ, 1 ≤ n → 0 ≤ f n ∧ f n ≤ 1)
    {x : ℝ} (_hx : 2 ≤ x) :
    ‖halaszEulerProduct (fun n => (f n : ℂ)) x 1‖ ≤
      halaszPrimeProduct x * Real.exp (halaszPrimeSquareSum x) *
        Real.exp (-primeRecipDeficit f x) := by
  let g : ℕ → ℂ := fun n => (f n : ℂ)
  have hnormprod : ‖halaszEulerProduct g x 1‖ =
      ∏ p ∈ halaszPrimes x, ‖halaszLocalFactor g p 1‖ := by
    rw [halaszEulerProduct, norm_prod]
  rw [hnormprod]
  have hprod_le : ∏ p ∈ halaszPrimes x, ‖halaszLocalFactor g p 1‖ ≤
      ∏ p ∈ halaszPrimes x,
        ((1 - (p : ℝ)⁻¹)⁻¹ * Real.exp (((p : ℝ) ^ 2)⁻¹) *
          Real.exp (-(1 - f p) / (p : ℝ))) := by
    refine Finset.prod_le_prod (fun p _ => norm_nonneg _) ?_
    intro p hp
    exact norm_halaszLocalFactor_le_deficit hf01 (mem_halaszPrimes.mp hp).1.two_le
  refine hprod_le.trans ?_
  have hE1 : ∏ p ∈ halaszPrimes x, Real.exp (((p : ℝ) ^ 2)⁻¹) =
      Real.exp (halaszPrimeSquareSum x) := by
    rw [← Real.exp_sum]
    rfl
  have hE2 : ∏ p ∈ halaszPrimes x, Real.exp (-(1 - f p) / (p : ℝ)) =
      Real.exp (-primeRecipDeficit f x) := by
    rw [← Real.exp_sum]
    congr 1
    have hsum : ∑ p ∈ halaszPrimes x, (-(1 - f p) / (p : ℝ)) =
        -∑ p ∈ halaszPrimes x, ((1 - f p) / (p : ℝ)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun p _ => by rw [neg_div])
    rw [hsum]
    rfl
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hE1, hE2]
  rfl

/-! ### The prime square reciprocal sum -/

/-- `∑_{p ≤ x} 1/p²` is nonnegative. -/
private theorem halaszPrimeSquareSum_nonneg (x : ℝ) : 0 ≤ halaszPrimeSquareSum x := by
  unfold halaszPrimeSquareSum
  exact Finset.sum_nonneg fun p _ => by positivity

/-- Telescoping sum `∑_{n=2}^N 1/(n(n-1)) = 1 - 1/N` for `N ≥ 2`. -/
private theorem sum_Icc_two_inv_mul_pred (N : ℕ) (hN : 2 ≤ N) :
    ∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) = 1 - 1 / (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base =>
      simp only [Finset.Icc_self, Finset.sum_singleton]
      norm_num
  | succ N hN ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ N + 1) (fun n : ℕ =>
        (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))), ih]
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hN1pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
      have hN1ne : (N : ℝ) + 1 ≠ 0 := ne_of_gt hN1pos
      have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
      rw [hcast, show (N : ℝ) + 1 - 1 = (N : ℝ) by ring]
      field_simp [hNne, hN1ne]
      ring

/-- `∑_{p ≤ x} 1/p² ≤ 2`. -/
private theorem halaszPrimeSquareSum_le_two (x : ℝ) : halaszPrimeSquareSum x ≤ 2 := by
  let N : ℕ := ⌊x⌋₊
  have h1 : halaszPrimeSquareSum x ≤
      ∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) := by
    unfold halaszPrimeSquareSum halaszPrimes
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum ?_
    intro n hn
    by_cases hprime : Nat.Prime n
    · rw [if_pos hprime]
      have hn2 : 2 ≤ n := hprime.two_le
      have hnR2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      have hpos1 : 0 < (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
      have hpos2 : 0 < (n : ℝ) ^ 2 := by positivity
      have hle : (n : ℝ) * ((n : ℝ) - 1) ≤ (n : ℝ) ^ 2 := by
        nlinarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
      have := one_div_le_one_div_of_le hpos1 hle
      simpa [one_div] using this
    · rw [if_neg hprime]
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
      have hnR2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      have hpos : 0 < ((n : ℝ) * ((n : ℝ) - 1)) := by nlinarith
      exact div_nonneg zero_le_one hpos.le
  refine h1.trans ?_
  by_cases hN : 2 ≤ N
  · have htele := sum_Icc_two_inv_mul_pred N hN
    rw [htele]
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hinv : 0 ≤ 1 / (N : ℝ) := by positivity
    linarith
  · have hempty : Finset.Icc 2 N = ∅ := by
      rw [Finset.Icc_eq_empty_iff]
      omega
    rw [hempty, Finset.sum_empty]
    norm_num

/-! ### Bundled contract -/

/-- The bundled Mertens-product / Euler-product deficit contract for the Halász
auxiliary theory:

1. `∏_{p ≤ x} (1 - 1/p)⁻¹ = e^γ log x + O(1)` for `x ≥ 3`;
2. for real multiplicative `f` with `0 ≤ f(n) ≤ 1` and `x ≥ 2`,
   `‖F_f(1)‖ ≤ (∏_{p ≤ x} (1 - 1/p)⁻¹) exp(∑_{p ≤ x} 1/p²) exp(-S)`
   with `S = primeRecipDeficit f x`;
3. `0 ≤ ∑_{p ≤ x} 1/p² ≤ 2`. -/
def HalaszMertensProductStatement : Prop :=
  (∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 3 ≤ x →
      |halaszPrimeProduct x -
        Real.exp Real.eulerMascheroniConstant * Real.log x| ≤ C) ∧
  (∀ (f : ℕ → ℝ), IsMultiplicativeReal f →
      (∀ n : ℕ, 1 ≤ n → 0 ≤ f n ∧ f n ≤ 1) →
      ∀ x : ℝ, 2 ≤ x →
        ‖halaszEulerProduct (fun n => (f n : ℂ)) x 1‖ ≤
          halaszPrimeProduct x * Real.exp (halaszPrimeSquareSum x) *
            Real.exp (-primeRecipDeficit f x)) ∧
  (∀ x : ℝ, 0 ≤ halaszPrimeSquareSum x ∧ halaszPrimeSquareSum x ≤ 2)

/-- Proof of `HalaszMertensProductStatement`. -/
theorem halaszMertensProduct : HalaszMertensProductStatement :=
  ⟨exists_halaszPrimeProduct_mertens_bound,
    fun _f hfmult hf01 _x hx => norm_halaszEulerProduct_le_deficit hfmult hf01 hx,
    fun x => ⟨halaszPrimeSquareSum_nonneg x, halaszPrimeSquareSum_le_two x⟩⟩

end ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux
