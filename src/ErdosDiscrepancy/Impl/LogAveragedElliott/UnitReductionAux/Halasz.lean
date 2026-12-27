import Mathlib
import ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.Preliminaries
import ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux.TheoremOne
import ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux.MertensProduct

/-!
# Granville--Soundararajan Corollary 1 for nonnegative multiplicative functions

This file derives the final Halász mean-value bound for nonnegative multiplicative
functions (Proposition 2.1(iii) of Tao, `arXiv:1509.05422v4`, via
Granville--Soundararajan Corollary 1, `arXiv:math/9911246`).

For real multiplicative `f` with `0 ≤ f(n) ≤ 1` and `x ≥ 16`, with
`S = primeRecipDeficit f x = ∑_{p ≤ x} (1 - f(p))/p`, the claim is
`(1/x) ∑_{n ≤ x} f(n) ≤ C ((S+1) e^{-S} + log log x / log x)`.

The proof instantiates `HalaszAux.halaszTheoremOne` with `T = log x / 2` and
bounds the quantity `L = ‖F(1)‖ / log x` using `HalaszAux.halaszMertensProduct`:
`‖F(1)‖ ≤ (e^γ log x + O(1)) e^2 e^{-S}`, hence `L ≤ A e^{-S} + B / log x`.
We then split on whether `S ≤ log log x` (so `1/log x ≤ e^{-S}` and
`L ≤ (A+B) e^{-S}`) or `S > log log x` (so `e^{-S} ≤ 1/log x` and
`L ≤ (A+B)/log x`), and use elementary bounds for
`φ(L) = L (γ + 12/7 - log L)` on each range.
-/

noncomputable section

open scoped Classical BigOperators

open ErdosDiscrepancy.Specs.Statements

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux

open HalaszAux

/-- Elementary inequality `log v / v ≤ 1` for `v ≥ 1`. -/
private lemma log_div_le_one {v : ℝ} (hv : 1 ≤ v) : Real.log v / v ≤ 1 := by
  have hvpos : 0 < v := by linarith
  have hlog := Real.log_le_sub_one_of_pos hvpos
  rw [div_le_iff₀ hvpos]
  linarith

/-- Elementary bound for `φ(L) = L (γ + 12/7 - log L)` when `L ≤ M e^{-S}`. -/
private lemma phi_bound_of_le_exp {M S L : ℝ} (hM : 0 < M) (hS : 0 ≤ S)
    (hL0 : 0 ≤ L) (hL : L ≤ M * Real.exp (-S)) :
    L * (Real.eulerMascheroniConstant + 12 / 7 - Real.log L) ≤
      M * (|Real.eulerMascheroniConstant + 12 / 7 - Real.log M| + 1) * (S + 1) *
        Real.exp (-S) := by
  set C_M : ℝ := |Real.eulerMascheroniConstant + 12 / 7 - Real.log M| with hCM
  have hCM0 : 0 ≤ C_M := abs_nonneg _
  rcases eq_or_lt_of_le hL0 with hLzero | hLpos
  · rw [← hLzero]
    simp only [zero_mul]
    have hS1 : 0 ≤ S + 1 := by linarith
    exact mul_nonneg (mul_nonneg (mul_nonneg hM.le (by positivity)) hS1)
      (Real.exp_pos _).le
  · have hv1 : 1 ≤ M * Real.exp (-S) / L := by
      rw [one_le_div hLpos]
      exact hL
    set v : ℝ := M * Real.exp (-S) / L with hv
    have hvpos : 0 < v := by linarith
    have hMe : 0 < M * Real.exp (-S) := by positivity
    have hL_eq : L = M * Real.exp (-S) / v := by
      rw [hv]
      field_simp [ne_of_gt hLpos, ne_of_gt hMe]
    have hlogv : Real.log v = Real.log M - S - Real.log L := by
      rw [hv]
      rw [Real.log_div (ne_of_gt hMe) (ne_of_gt hLpos),
        Real.log_mul hM.ne' (Real.exp_ne_zero _), Real.log_exp]
      ring
    have hkey : Real.eulerMascheroniConstant + 12 / 7 - Real.log L =
        (Real.eulerMascheroniConstant + 12 / 7 - Real.log M + S) + Real.log v := by
      rw [hlogv]
      ring
    have hc_le : Real.eulerMascheroniConstant + 12 / 7 - Real.log M + S ≤ C_M + S := by
      rw [hCM]
      have h := le_abs_self (Real.eulerMascheroniConstant + 12 / 7 - Real.log M)
      linarith
    have h1 : L * (Real.eulerMascheroniConstant + 12 / 7 - Real.log L) =
        L * (Real.eulerMascheroniConstant + 12 / 7 - Real.log M + S) + L * Real.log v := by
      rw [hkey]
      ring
    have h2 : L * (Real.eulerMascheroniConstant + 12 / 7 - Real.log M + S) ≤
        M * Real.exp (-S) * (C_M + S) := by
      calc L * (Real.eulerMascheroniConstant + 12 / 7 - Real.log M + S)
          ≤ L * (C_M + S) := mul_le_mul_of_nonneg_left hc_le hL0
        _ ≤ M * Real.exp (-S) * (C_M + S) :=
            mul_le_mul_of_nonneg_right hL (by positivity)
    have h3 : L * Real.log v ≤ M * Real.exp (-S) := by
      calc L * Real.log v = M * Real.exp (-S) * (Real.log v / v) := by
            rw [hL_eq]
            field_simp [ne_of_gt hvpos]
        _ ≤ M * Real.exp (-S) * 1 :=
            mul_le_mul_of_nonneg_left (log_div_le_one hv1) (by positivity)
        _ = M * Real.exp (-S) := by ring
    have h4 : M * Real.exp (-S) * (C_M + S) + M * Real.exp (-S) =
        M * Real.exp (-S) * (C_M + S + 1) := by ring
    have hCS : C_M + S + 1 ≤ (C_M + 1) * (S + 1) := by nlinarith
    have hMe0 : 0 ≤ M * Real.exp (-S) := by positivity
    calc L * (Real.eulerMascheroniConstant + 12 / 7 - Real.log L)
        = L * (Real.eulerMascheroniConstant + 12 / 7 - Real.log M + S) + L * Real.log v := h1
      _ ≤ M * Real.exp (-S) * (C_M + S) + M * Real.exp (-S) := by linarith [h2, h3]
      _ = M * Real.exp (-S) * (C_M + S + 1) := h4
      _ ≤ M * Real.exp (-S) * ((C_M + 1) * (S + 1)) :=
          mul_le_mul_of_nonneg_left hCS hMe0
      _ = M * (C_M + 1) * (S + 1) * Real.exp (-S) := by ring

/-- Elementary bound for `φ(L) = L (γ + 12/7 - log L)` when `L ≤ N / u`
and `1 ≤ log u`. -/
private lemma phi_bound_of_le_div {N u L : ℝ} (hN : 0 < N) (hu : 0 < u)
    (hlogu : 1 ≤ Real.log u) (hL0 : 0 ≤ L) (hL : L ≤ N / u) :
    L * (Real.eulerMascheroniConstant + 12 / 7 - Real.log L) ≤
      N * (|Real.eulerMascheroniConstant + 12 / 7 - Real.log N| + 2) *
        (Real.log u / u) := by
  have hlogunn : 0 ≤ Real.log u / u := div_nonneg (by linarith) hu.le
  rcases eq_or_lt_of_le hL0 with hLzero | hLpos
  · rw [← hLzero]
    simp only [zero_mul]
    exact mul_nonneg (mul_nonneg hN.le (by positivity)) hlogunn
  · set M : ℝ := N / u with hM
    have hMpos : 0 < M := div_pos hN hu
    have hv1 : 1 ≤ M / L := by
      rw [one_le_div hLpos]
      simpa [hM] using hL
    set v : ℝ := M / L with hv
    have hvpos : 0 < v := by linarith
    have hL_le_M : L ≤ M := by
      simpa [hM] using hL
    have hlogv : Real.log v = Real.log M - Real.log L := by
      rw [hv]
      exact Real.log_div (ne_of_gt hMpos) (ne_of_gt hLpos)
    have hkey : Real.eulerMascheroniConstant + 12 / 7 - Real.log L =
        (Real.eulerMascheroniConstant + 12 / 7 - Real.log M) + Real.log v := by
      rw [hlogv]
      ring
    have h1 : L * (Real.eulerMascheroniConstant + 12 / 7 - Real.log L) =
        L * (Real.eulerMascheroniConstant + 12 / 7 - Real.log M) + L * Real.log v := by
      rw [hkey]
      ring
    have h2 : L * (Real.eulerMascheroniConstant + 12 / 7 - Real.log M) ≤
        M * |Real.eulerMascheroniConstant + 12 / 7 - Real.log M| := by
      calc L * (Real.eulerMascheroniConstant + 12 / 7 - Real.log M)
          ≤ L * |Real.eulerMascheroniConstant + 12 / 7 - Real.log M| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) hL0
        _ ≤ M * |Real.eulerMascheroniConstant + 12 / 7 - Real.log M| :=
            mul_le_mul_of_nonneg_right hL_le_M (abs_nonneg _)
    have h3 : L * Real.log v ≤ M := by
      have hLv : L = M / v := by
        rw [hv]
        field_simp [ne_of_gt hLpos]
      calc L * Real.log v = M * (Real.log v / v) := by
            rw [hLv]
            field_simp [ne_of_gt hvpos]
        _ ≤ M * 1 := mul_le_mul_of_nonneg_left (log_div_le_one hv1) hMpos.le
        _ = M := by ring
    have hCbound : |Real.eulerMascheroniConstant + 12 / 7 - Real.log M| + 1 ≤
        (|Real.eulerMascheroniConstant + 12 / 7 - Real.log N| + 2) * Real.log u := by
      have hlogM : Real.log M = Real.log N - Real.log u := by
        rw [hM, Real.log_div hN.ne' hu.ne']
      have habs : |Real.eulerMascheroniConstant + 12 / 7 - Real.log M| ≤
          |Real.eulerMascheroniConstant + 12 / 7 - Real.log N| + Real.log u := by
        rw [hlogM]
        have hrew : Real.eulerMascheroniConstant + 12 / 7 - (Real.log N - Real.log u) =
            (Real.eulerMascheroniConstant + 12 / 7 - Real.log N) + Real.log u := by ring
        rw [hrew]
        have hlogu0 : 0 ≤ Real.log u := by linarith
        calc |(Real.eulerMascheroniConstant + 12 / 7 - Real.log N) + Real.log u|
            ≤ |Real.eulerMascheroniConstant + 12 / 7 - Real.log N| + |Real.log u| :=
              abs_add_le _ _
          _ = |Real.eulerMascheroniConstant + 12 / 7 - Real.log N| + Real.log u := by
              rw [abs_of_nonneg hlogu0]
      have h2' : Real.log u + 1 ≤ (2 : ℝ) * Real.log u := by linarith
      have habs0 : (0 : ℝ) ≤
          |Real.eulerMascheroniConstant + 12 / 7 - Real.log N| := abs_nonneg _
      have hmul : |Real.eulerMascheroniConstant + 12 / 7 - Real.log N| ≤
          |Real.eulerMascheroniConstant + 12 / 7 - Real.log N| * Real.log u := by
        calc |Real.eulerMascheroniConstant + 12 / 7 - Real.log N|
            = |Real.eulerMascheroniConstant + 12 / 7 - Real.log N| * 1 := by ring
          _ ≤ |Real.eulerMascheroniConstant + 12 / 7 - Real.log N| * Real.log u :=
              mul_le_mul_of_nonneg_left hlogu habs0
      have hgoal : |Real.eulerMascheroniConstant + 12 / 7 - Real.log N| +
          Real.log u + 1 ≤
          (|Real.eulerMascheroniConstant + 12 / 7 - Real.log N| + 2) * Real.log u := by
        linarith
      linarith
    have hMle : M * (|Real.eulerMascheroniConstant + 12 / 7 - Real.log M| + 1) ≤
        M * (|Real.eulerMascheroniConstant + 12 / 7 - Real.log N| + 2) * Real.log u := by
      calc M * (|Real.eulerMascheroniConstant + 12 / 7 - Real.log M| + 1)
          ≤ M * ((|Real.eulerMascheroniConstant + 12 / 7 - Real.log N| + 2) * Real.log u) :=
            mul_le_mul_of_nonneg_left hCbound hMpos.le
        _ = M * (|Real.eulerMascheroniConstant + 12 / 7 - Real.log N| + 2) * Real.log u := by
            ring
    calc L * (Real.eulerMascheroniConstant + 12 / 7 - Real.log L)
        = L * (Real.eulerMascheroniConstant + 12 / 7 - Real.log M) + L * Real.log v := h1
      _ ≤ M * |Real.eulerMascheroniConstant + 12 / 7 - Real.log M| + M := by
          linarith [h2, h3]
      _ = M * (|Real.eulerMascheroniConstant + 12 / 7 - Real.log M| + 1) := by ring
      _ ≤ M * (|Real.eulerMascheroniConstant + 12 / 7 - Real.log N| + 2) * Real.log u := hMle
      _ = N * (|Real.eulerMascheroniConstant + 12 / 7 - Real.log N| + 2) *
            (Real.log u / u) := by
          rw [hM]
          field_simp [hu.ne', hN.ne']

/-- Granville--Soundararajan Corollary 1 in the nonnegative real case
(Proposition 2.1(iii) of Tao, `arXiv:1509.05422v4`): for real multiplicative `f`
with `0 ≤ f(n) ≤ 1` and `x ≥ 16`,
`(1/x) ∑_{n ≤ x} f(n) ≤ C ((S+1) e^{-S} + log log x / log x)` with
`S = primeRecipDeficit f x`. -/
def HalaszNonnegStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ f : ℕ → ℝ, IsMultiplicativeReal f →
    (∀ n : ℕ, 1 ≤ n → 0 ≤ f n ∧ f n ≤ 1) →
    ∀ x : ℝ, 16 ≤ x →
      (1 / x) * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n ≤
        C * ((primeRecipDeficit f x + 1) * Real.exp (-primeRecipDeficit f x)
          + Real.log (Real.log x) / Real.log x)

theorem halaszNonneg : HalaszNonnegStatement := by
  obtain ⟨C9, hC9pos, hH09⟩ := halaszTheoremOne
  obtain ⟨⟨Cm, hCmpos, hMertens⟩, hdeficit, hsquare⟩ := halaszMertensProduct
  let A : ℝ := Real.exp (Real.eulerMascheroniConstant + 2)
  let B : ℝ := Cm * Real.exp 2
  have hApos : 0 < A := Real.exp_pos _
  have hBpos : 0 < B := by
    dsimp [B]
    exact mul_pos hCmpos (Real.exp_pos 2)
  let M : ℝ := A + B
  have hMpos : 0 < M := by
    dsimp [M]
    linarith
  let K1 : ℝ := M * (|Real.eulerMascheroniConstant + 12 / 7 - Real.log M| + 1)
  let K2 : ℝ := M * (|Real.eulerMascheroniConstant + 12 / 7 - Real.log M| + 2)
  let C : ℝ := max K1 K2 + 3 * C9 + 1
  have hK2nn : 0 ≤ K2 := by
    dsimp [K2]
    exact mul_nonneg hMpos.le (by positivity)
  have hCpos : 0 < C := by
    dsimp [C]
    have hmax : 0 ≤ max K1 K2 := le_trans hK2nn (le_max_right K1 K2)
    have h3 : 0 < 3 * C9 := by positivity
    linarith
  refine ⟨C, hCpos, ?_⟩
  intro f hfmult hf01 x hx
  have hx3 : 3 ≤ x := by linarith
  have hlog2gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog16_eq : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    norm_num
  have hlog16gt : (2 : ℝ) < Real.log 16 := by
    rw [hlog16_eq]
    linarith
  have hlogx_ge : Real.log 16 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hlogx_gt2 : 2 < Real.log x := lt_of_lt_of_le hlog16gt hlogx_ge
  have hlogxpos : 0 < Real.log x := by linarith
  have hT : 1 ≤ Real.log x / 2 := by linarith
  have hloglogx_ge1 : 1 ≤ Real.log (Real.log x) := by
    have hlog16pos : 0 < Real.log 16 := by linarith
    have hloglog16 : 1 ≤ Real.log (Real.log 16) := by
      have hexp_lt : Real.exp 1 < Real.log 16 := by
        have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
        have h2 : (0.6931471803 : ℝ) < Real.log 2 := hlog2gt
        rw [hlog16_eq]
        linarith
      have h := Real.log_le_log (Real.exp_pos 1) (le_of_lt hexp_lt)
      rwa [Real.log_exp] at h
    exact le_trans hloglog16 (Real.log_le_log hlog16pos hlogx_ge)
  set L : ℝ := ‖halaszEulerProduct (fun n => (f n : ℂ)) x 1‖ / Real.log x with hLdef
  have hL_nonneg : 0 ≤ L := by
    rw [hLdef]
    exact div_nonneg (norm_nonneg _) hlogxpos.le
  have h09 := hH09 f hfmult hf01 x (Real.log x / 2) hx3 hT
  dsimp only at h09
  rw [← hLdef] at h09
  have hsum_nonneg : 0 ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n :=
    Finset.sum_nonneg fun n hn => (hf01 n (Finset.mem_Icc.mp hn).1).1
  have habs : |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n| = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n :=
    abs_of_nonneg hsum_nonneg
  rw [habs] at h09
  have hphi_eq : L * (Real.log (Real.exp Real.eulerMascheroniConstant / L) + 12 / 7) =
      L * (Real.eulerMascheroniConstant + 12 / 7 - Real.log L) := by
    rcases eq_or_lt_of_le hL_nonneg with hL0 | hLpos
    · rw [← hL0]
      simp
    · rw [Real.log_div (Real.exp_ne_zero _) hLpos.ne', Real.log_exp]
      ring
  rw [hphi_eq] at h09
  set S : ℝ := primeRecipDeficit f x with hSdef
  have hS_nonneg : 0 ≤ S := by
    rw [hSdef]
    exact primeRecipDeficit_nonneg (fun n hn => (hf01 n hn).2) x
  have hx2 : 2 ≤ x := by linarith
  obtain ⟨hQ0, hQ2⟩ := hsquare x
  have hP := hMertens x hx3
  have hPle : halaszPrimeProduct x ≤
      Real.exp Real.eulerMascheroniConstant * Real.log x + Cm := by
    have := (abs_le.mp hP).2
    linarith
  have hF_le : ‖halaszEulerProduct (fun n => (f n : ℂ)) x 1‖ ≤
      (Real.exp Real.eulerMascheroniConstant * Real.log x + Cm) * Real.exp 2 *
        Real.exp (-S) := by
    have hdef := hdeficit f hfmult hf01 x hx2
    rw [← hSdef] at hdef
    have hQle : Real.exp (halaszPrimeSquareSum x) ≤ Real.exp 2 :=
      Real.exp_le_exp.mpr hQ2
    have hbpos : 0 ≤ Real.exp Real.eulerMascheroniConstant * Real.log x + Cm := by
      positivity
    have h1 : halaszPrimeProduct x * Real.exp (halaszPrimeSquareSum x) * Real.exp (-S)
        ≤ (Real.exp Real.eulerMascheroniConstant * Real.log x + Cm) *
            Real.exp (halaszPrimeSquareSum x) * Real.exp (-S) := by
      have := mul_le_mul_of_nonneg_right hPle (Real.exp_pos (halaszPrimeSquareSum x)).le
      exact mul_le_mul_of_nonneg_right this (Real.exp_pos (-S)).le
    have h2 : (Real.exp Real.eulerMascheroniConstant * Real.log x + Cm) *
          Real.exp (halaszPrimeSquareSum x) * Real.exp (-S)
        ≤ (Real.exp Real.eulerMascheroniConstant * Real.log x + Cm) *
            Real.exp 2 * Real.exp (-S) := by
      have := mul_le_mul_of_nonneg_left hQle hbpos
      exact mul_le_mul_of_nonneg_right this (Real.exp_pos (-S)).le
    exact hdef.trans (h1.trans h2)
  have hL_bound : L ≤ A * Real.exp (-S) + B / Real.log x := by
    rw [hLdef]
    have hdiv := div_le_div_of_nonneg_right hF_le hlogxpos.le
    refine hdiv.trans ?_
    have hlogxne : Real.log x ≠ 0 := ne_of_gt hlogxpos
    have hkey : ((Real.exp Real.eulerMascheroniConstant * Real.log x + Cm) *
        Real.exp 2 * Real.exp (-S)) / Real.log x
        = Real.exp (Real.eulerMascheroniConstant + 2) * Real.exp (-S)
          + Cm * Real.exp 2 * Real.exp (-S) / Real.log x := by
      rw [Real.exp_add]
      field_simp [hlogxne]
      ring
    rw [hkey]
    have hexpS_le_one : Real.exp (-S) ≤ 1 := by
      have h := Real.exp_le_exp.mpr (show -S ≤ 0 by linarith)
      rwa [Real.exp_zero] at h
    have hBterm : Cm * Real.exp 2 * Real.exp (-S) / Real.log x ≤ B / Real.log x := by
      have h1 : Cm * Real.exp 2 * Real.exp (-S) ≤ Cm * Real.exp 2 := by
        calc Cm * Real.exp 2 * Real.exp (-S) ≤ Cm * Real.exp 2 * 1 :=
              mul_le_mul_of_nonneg_left hexpS_le_one (by positivity)
          _ = Cm * Real.exp 2 := by ring
      exact div_le_div_of_nonneg_right h1 hlogxpos.le
    dsimp [A, B]
    linarith
  have herr_le : C9 * (1 / (Real.log x / 2) + Real.log (Real.log x) / Real.log x)
      ≤ 3 * C9 * (Real.log (Real.log x) / Real.log x) := by
    have hloglog_ge : 1 / Real.log x ≤ Real.log (Real.log x) / Real.log x :=
      div_le_div_of_nonneg_right hloglogx_ge1 hlogxpos.le
    have h2 : 2 / Real.log x ≤ 2 * (Real.log (Real.log x) / Real.log x) := by
      have hrew : 2 / Real.log x = 2 * (1 / Real.log x) := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_left hloglog_ge (by norm_num)
    have hsum : 1 / (Real.log x / 2) + Real.log (Real.log x) / Real.log x
        ≤ 3 * (Real.log (Real.log x) / Real.log x) := by
      have h1 : 1 / (Real.log x / 2) = 2 / Real.log x := by field_simp
      rw [h1]
      linarith
    calc C9 * (1 / (Real.log x / 2) + Real.log (Real.log x) / Real.log x)
        ≤ C9 * (3 * (Real.log (Real.log x) / Real.log x)) :=
          mul_le_mul_of_nonneg_left hsum hC9pos.le
      _ = 3 * C9 * (Real.log (Real.log x) / Real.log x) := by ring
  have hb_nonneg : 0 ≤ Real.log (Real.log x) / Real.log x :=
    div_nonneg (by linarith) hlogxpos.le
  have ha_nonneg : 0 ≤ (S + 1) * Real.exp (-S) := by
    have : 0 ≤ S + 1 := by linarith
    positivity
  have hK1_le_C : K1 ≤ C := by
    dsimp [C]
    have hle : K1 ≤ max K1 K2 := le_max_left K1 K2
    have h3 : 0 ≤ 3 * C9 := by positivity
    linarith
  have hK2_le_C : K2 ≤ C := by
    dsimp [C]
    have hle : K2 ≤ max K1 K2 := le_max_right K1 K2
    have h3 : 0 ≤ 3 * C9 := by positivity
    linarith
  have h3C9_le_C : 3 * C9 ≤ C := by
    dsimp [C]
    have hmax : 0 ≤ max K1 K2 := le_trans hK2nn (le_max_right K1 K2)
    linarith
  by_cases hcase : S ≤ Real.log (Real.log x)
  · -- Case 1: `S ≤ log log x`, so `1 / log x ≤ exp (-S)` and `L ≤ M exp (-S)`.
    have hone_le : 1 / Real.log x ≤ Real.exp (-S) := by
      have h := Real.exp_le_exp.mpr (show -Real.log (Real.log x) ≤ -S by linarith)
      rw [Real.exp_neg, Real.exp_log hlogxpos] at h
      simpa [one_div] using h
    have hL_M : L ≤ M * Real.exp (-S) := by
      have h1 : B / Real.log x ≤ B * Real.exp (-S) := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (by simpa [one_div] using hone_le) hBpos.le
      have h2 : A * Real.exp (-S) + B * Real.exp (-S) = M * Real.exp (-S) := by
        dsimp [M]
        ring
      linarith [hL_bound]
    have hphi_le := phi_bound_of_le_exp hMpos hS_nonneg hL_nonneg hL_M
    have hmain : L * (Real.eulerMascheroniConstant + 12 / 7 - Real.log L) ≤
        K1 * ((S + 1) * Real.exp (-S)) := by
      have hK1eq : K1 = M * (|Real.eulerMascheroniConstant + 12 / 7 - Real.log M| + 1) := rfl
      rw [hK1eq]
      calc L * (Real.eulerMascheroniConstant + 12 / 7 - Real.log L)
          ≤ M * (|Real.eulerMascheroniConstant + 12 / 7 - Real.log M| + 1) *
              (S + 1) * Real.exp (-S) := hphi_le
        _ = M * (|Real.eulerMascheroniConstant + 12 / 7 - Real.log M| + 1) *
              ((S + 1) * Real.exp (-S)) := by ring
    have hfinal : (1 / x) * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n ≤
        C * ((S + 1) * Real.exp (-S) + Real.log (Real.log x) / Real.log x) := by
      calc (1 / x) * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n
          ≤ L * (Real.eulerMascheroniConstant + 12 / 7 - Real.log L)
              + C9 * (1 / (Real.log x / 2) + Real.log (Real.log x) / Real.log x) := h09
        _ ≤ K1 * ((S + 1) * Real.exp (-S))
              + 3 * C9 * (Real.log (Real.log x) / Real.log x) := by
            linarith [hmain, herr_le]
        _ ≤ C * ((S + 1) * Real.exp (-S))
              + C * (Real.log (Real.log x) / Real.log x) := by
            have h1 := mul_le_mul_of_nonneg_right hK1_le_C ha_nonneg
            have h2 := mul_le_mul_of_nonneg_right h3C9_le_C hb_nonneg
            exact add_le_add h1 h2
        _ = C * ((S + 1) * Real.exp (-S) + Real.log (Real.log x) / Real.log x) := by
            ring
    exact hfinal
  · -- Case 2: `S > log log x`, so `exp (-S) ≤ 1 / log x` and `L ≤ M / log x`.
    push_neg at hcase
    have hexp_le : Real.exp (-S) ≤ 1 / Real.log x := by
      have h := Real.exp_le_exp.mpr (show -S ≤ -Real.log (Real.log x) by linarith)
      have hEq : Real.exp (-Real.log (Real.log x)) = 1 / Real.log x := by
        rw [Real.exp_neg, Real.exp_log hlogxpos, one_div]
      rwa [hEq] at h
    have hL_M : L ≤ M / Real.log x := by
      have h1 : A * Real.exp (-S) ≤ A / Real.log x := by
        have := mul_le_mul_of_nonneg_left hexp_le hApos.le
        simpa [mul_one_div] using this
      have h2 : A / Real.log x + B / Real.log x = M / Real.log x := by
        dsimp [M]
        field_simp
      linarith [hL_bound]
    have hphi_le := phi_bound_of_le_div hMpos hlogxpos hloglogx_ge1 hL_nonneg hL_M
    have hmain : L * (Real.eulerMascheroniConstant + 12 / 7 - Real.log L) ≤
        K2 * (Real.log (Real.log x) / Real.log x) := by
      have hK2eq : K2 = M * (|Real.eulerMascheroniConstant + 12 / 7 - Real.log M| + 2) := rfl
      rw [hK2eq]
      exact hphi_le
    have hfinal : (1 / x) * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n ≤
        C * ((S + 1) * Real.exp (-S) + Real.log (Real.log x) / Real.log x) := by
      calc (1 / x) * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n
          ≤ L * (Real.eulerMascheroniConstant + 12 / 7 - Real.log L)
              + C9 * (1 / (Real.log x / 2) + Real.log (Real.log x) / Real.log x) := h09
        _ ≤ K2 * (Real.log (Real.log x) / Real.log x)
              + 3 * C9 * (Real.log (Real.log x) / Real.log x) := by
            linarith [hmain, herr_le]
        _ ≤ C * ((S + 1) * Real.exp (-S))
              + C * (Real.log (Real.log x) / Real.log x) := by
            have h0 : 0 ≤ (S + 1) * Real.exp (-S) := ha_nonneg
            have hK2C9 : K2 + 3 * C9 ≤ C := by
              dsimp [C]
              have hle : K2 ≤ max K1 K2 := le_max_right K1 K2
              linarith
            have hsum_le : K2 * (Real.log (Real.log x) / Real.log x)
                + 3 * C9 * (Real.log (Real.log x) / Real.log x)
                ≤ C * (Real.log (Real.log x) / Real.log x) := by
              have hrew : K2 * (Real.log (Real.log x) / Real.log x)
                  + 3 * C9 * (Real.log (Real.log x) / Real.log x)
                  = (K2 + 3 * C9) * (Real.log (Real.log x) / Real.log x) := by ring
              rw [hrew]
              exact mul_le_mul_of_nonneg_right hK2C9 hb_nonneg
            have hCb_le : C * (Real.log (Real.log x) / Real.log x)
                ≤ C * ((S + 1) * Real.exp (-S))
                  + C * (Real.log (Real.log x) / Real.log x) := by
              have h3 : 0 ≤ C * ((S + 1) * Real.exp (-S)) := mul_nonneg hCpos.le h0
              calc C * (Real.log (Real.log x) / Real.log x)
                  = 0 + C * (Real.log (Real.log x) / Real.log x) := by ring
                _ ≤ C * ((S + 1) * Real.exp (-S))
                      + C * (Real.log (Real.log x) / Real.log x) :=
                    add_le_add_right h3 (C * (Real.log (Real.log x) / Real.log x))
            exact hsum_le.trans hCb_le
        _ = C * ((S + 1) * Real.exp (-S) + Real.log (Real.log x) / Real.log x) := by
            ring
    exact hfinal

end ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux
