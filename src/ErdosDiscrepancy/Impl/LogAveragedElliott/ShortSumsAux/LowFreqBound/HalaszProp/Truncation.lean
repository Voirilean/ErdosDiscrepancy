import Mathlib
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound.HalaszProp.Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound.HalaszProp.Perron
import ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux.MertensProduct
import SelbergSieve.Impl.GreenTao.ChenCount.TripleAmbient.PNT.Chebyshev
import SelbergSieve.Impl.GreenTao.ChenCount.SiftedLower.SieveDensity.MertensFirst

/-!
# GHS Lemma 2.5 and equation (2.6)

For fixed `(α, β)` the (2.5) integrand on `Re s = c₀` is the (2.3) integrand with truncated sums
on the line `Re w = c₀ - α - β/2`, so the part `T ≤ |t| ≤ U` is bounded by the quantitative Perron
error sum.  The terms far from `x` are bounded with Euler products and (2.6); for the terms near
`x` one uses that the absolute value of each Dirichlet coefficient integrates to at most `1` over
`(α, β)`, and then only counts integers.  Integer `x` is reached as a right limit.
-/

noncomputable section

open scoped Classical BigOperators Topology
open Filter MeasureTheory
open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux
open ArithmeticFunction (vonMangoldt)

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound

/-! ### Chebyshev sums and equation (2.6) -/

private lemma two_rpow_neg_le {μ : ℝ} (h0 : 0 ≤ μ) (h1 : μ ≤ 1) :
    (2 : ℝ) ^ (-μ) ≤ 1 - μ / 2 := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-Real.log 2))
    (show 0 ≤ 1 - μ by linarith) h0 (by ring)
  have h2 : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log two_pos]
    norm_num
  rw [h2, Real.exp_zero] at h
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at h
  rw [Real.rpow_def_of_pos two_pos,
    show Real.log 2 * -μ = μ * -Real.log 2 by ring]
  linarith

private lemma geom_two_le {μ : ℝ} (h0 : 0 < μ) (h1 : μ ≤ 1) (n : ℕ) :
    ∑ j ∈ Finset.range n, ((2 : ℝ) ^ (-μ)) ^ j ≤ 2 / μ := by
  set q : ℝ := (2 : ℝ) ^ (-μ) with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 - μ / 2 := two_rpow_neg_le h0.le h1
  have hsum := geom_sum_mul_neg q n
  have hnn : 0 ≤ ∑ j ∈ Finset.range n, q ^ j :=
    Finset.sum_nonneg fun j _ => pow_nonneg hq0 j
  have h2 : (∑ j ∈ Finset.range n, q ^ j) * (μ / 2) ≤ 1 := by
    calc (∑ j ∈ Finset.range n, q ^ j) * (μ / 2)
        ≤ (∑ j ∈ Finset.range n, q ^ j) * (1 - q) :=
          mul_le_mul_of_nonneg_left (by linarith) hnn
      _ = 1 - q ^ n := hsum
      _ ≤ 1 := by
          have := pow_nonneg hq0 n
          linarith
  rw [le_div_iff₀ h0]
  nlinarith

private lemma vonMangoldt_dyadic {Cψ : ℝ}
    (hψ : ∀ x : ℝ, 0 ≤ x → (∑ n ∈ Finset.Iic ⌊x⌋₊, vonMangoldt n) ≤ Cψ * x)
    {e : ℝ} (he : e ≤ 0) (J : ℕ) :
    ∑ m ∈ Finset.Ico 1 (2 ^ J), vonMangoldt m * (m : ℝ) ^ e
      ≤ 2 * Cψ * ∑ j ∈ Finset.range J, ((2 : ℝ) ^ (e + 1)) ^ j := by
  induction J with
  | zero => simp
  | succ J ih =>
    have h1 : 1 ≤ 2 ^ J := Nat.one_le_two_pow
    have h2 : 2 ^ J ≤ 2 ^ (J + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [← Finset.sum_Ico_consecutive _ h1 h2, Finset.sum_range_succ, mul_add]
    refine add_le_add ih ?_
    have hblock : ∑ m ∈ Finset.Ico (2 ^ J) (2 ^ (J + 1)), vonMangoldt m
        ≤ Cψ * (2 : ℝ) ^ (J + 1) := by
      have h := hψ ((2 : ℝ) ^ (J + 1)) (by positivity)
      have hfl : ⌊(2 : ℝ) ^ (J + 1)⌋₊ = 2 ^ (J + 1) := by
        rw [show (2 : ℝ) ^ (J + 1) = ((2 ^ (J + 1) : ℕ) : ℝ) by push_cast; ring,
          Nat.floor_natCast]
      rw [hfl] at h
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ =>
        ArithmeticFunction.vonMangoldt_nonneg) h
      intro m hm
      rw [Finset.mem_Ico] at hm
      rw [Finset.mem_Iic]
      omega
    have hpos : (0 : ℝ) < (2 : ℝ) ^ J := by positivity
    calc ∑ m ∈ Finset.Ico (2 ^ J) (2 ^ (J + 1)), vonMangoldt m * (m : ℝ) ^ e
        ≤ ∑ m ∈ Finset.Ico (2 ^ J) (2 ^ (J + 1)), vonMangoldt m * ((2 : ℝ) ^ J) ^ e := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [Finset.mem_Ico] at hm
          have hm' : (2 : ℝ) ^ J ≤ (m : ℝ) := by exact_mod_cast hm.1
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hpos hm' he)
            ArithmeticFunction.vonMangoldt_nonneg
      _ = (∑ m ∈ Finset.Ico (2 ^ J) (2 ^ (J + 1)), vonMangoldt m) * ((2 : ℝ) ^ J) ^ e := by
          rw [Finset.sum_mul]
      _ ≤ (Cψ * (2 : ℝ) ^ (J + 1)) * ((2 : ℝ) ^ J) ^ e :=
          mul_le_mul_of_nonneg_right hblock (by positivity)
      _ = 2 * Cψ * ((2 : ℝ) ^ (e + 1)) ^ J := by
          have e1 : ((2 : ℝ) ^ J) ^ e = ((2 : ℝ) ^ e) ^ J := by
            rw [← Real.rpow_natCast (2 : ℝ) J, ← Real.rpow_mul two_pos.le,
              mul_comm (J : ℝ) e, Real.rpow_mul two_pos.le, Real.rpow_natCast]
          rw [e1, Real.rpow_add two_pos, Real.rpow_one, mul_pow, pow_succ]
          ring

private lemma sum_vonMangoldt_rpow_le {Cψ : ℝ} (hCψ : 0 < Cψ)
    (hψ : ∀ x : ℝ, 0 ≤ x → (∑ n ∈ Finset.Iic ⌊x⌋₊, vonMangoldt n) ≤ Cψ * x)
    {x X lam : ℝ} (hx : 4 ≤ Real.log x) (hx0 : 0 < x) (hX : 1 ≤ X) (hXx : X ≤ x)
    (hlam : |lam| ≤ 1) (S : Finset ℕ) (hS : ∀ m ∈ S, 1 ≤ m ∧ (m : ℝ) ≤ X) :
    ∑ m ∈ S, vonMangoldt m * (m : ℝ) ^ (lam - 1)
      ≤ 4 * Cψ * X ^ (max lam 0) * (Real.log x / max 1 (|lam| * Real.log x)) := by
  set J := Nat.log 2 ⌊X⌋₊ with hJ
  have hX0 : 0 < X := by linarith
  have hfl : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by simpa using hX)
  have hlamle : lam ≤ 1 := le_trans (le_abs_self _) hlam
  have h2J : (2 : ℝ) ^ J ≤ X := by
    have h := Nat.pow_log_le_self 2 (x := ⌊X⌋₊) (by omega)
    have h' : ((2 ^ J : ℕ) : ℝ) ≤ (⌊X⌋₊ : ℝ) := by exact_mod_cast h
    push_cast at h'
    exact le_trans h' (Nat.floor_le hX0.le)
  have hsub : S ⊆ Finset.Ico 1 (2 ^ (J + 1)) := by
    intro m hm
    rw [Finset.mem_Ico]
    refine ⟨(hS m hm).1, ?_⟩
    have h1 : m ≤ ⌊X⌋₊ := Nat.le_floor (hS m hm).2
    exact lt_of_le_of_lt h1 (Nat.lt_pow_succ_log_self (by omega) _)
  have hJL : ((J + 1 : ℕ) : ℝ) ≤ 2 * Real.log x := by
    have h1 : Real.log ((2 : ℝ) ^ J) ≤ Real.log x :=
      Real.log_le_log (by positivity) (le_trans h2J hXx)
    rw [Real.log_pow] at h1
    have h2 := Real.log_two_gt_d9
    have h3 : (J : ℝ) * 0.69 ≤ Real.log x :=
      le_trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg J)) h1
    push_cast
    linarith
  have hmain : ∑ m ∈ S, vonMangoldt m * (m : ℝ) ^ (lam - 1)
      ≤ 2 * Cψ * ∑ j ∈ Finset.range (J + 1), ((2 : ℝ) ^ lam) ^ j := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ =>
      mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)) ?_
    have h := vonMangoldt_dyadic hψ (e := lam - 1) (by linarith) (J + 1)
    rwa [sub_add_cancel] at h
  set V := X ^ (max lam 0) with hV
  have hV1 : 1 ≤ V := Real.one_le_rpow hX (le_max_right _ _)
  have hterm : ∀ j ∈ Finset.range (J + 1), ((2 : ℝ) ^ lam) ^ j ≤ V := by
    intro j hj
    rw [Finset.mem_range] at hj
    have e1 : ((2 : ℝ) ^ lam) ^ j ≤ ((2 : ℝ) ^ (max lam 0)) ^ j :=
      pow_le_pow_left₀ (by positivity)
        (Real.rpow_le_rpow_of_exponent_le one_le_two (le_max_left _ _)) j
    have e2 : ((2 : ℝ) ^ (max lam 0)) ^ j ≤ ((2 : ℝ) ^ (max lam 0)) ^ J :=
      pow_le_pow_right₀ (Real.one_le_rpow one_le_two (le_max_right _ _)) (by omega)
    have e3 : ((2 : ℝ) ^ (max lam 0)) ^ J = ((2 : ℝ) ^ J) ^ (max lam 0) := by
      rw [← Real.rpow_natCast (2 : ℝ) J, ← Real.rpow_mul two_pos.le,
        mul_comm (J : ℝ), Real.rpow_mul two_pos.le, Real.rpow_natCast]
    exact le_trans e1 (le_trans e2 (e3 ▸ Real.rpow_le_rpow (by positivity) h2J
      (le_max_right _ _)))
  have hA : ∑ j ∈ Finset.range (J + 1), ((2 : ℝ) ^ lam) ^ j ≤ V * (2 * Real.log x) := by
    refine le_trans (Finset.sum_le_sum hterm) ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left hJL (by linarith)
  have hB : lam ≠ 0 → ∑ j ∈ Finset.range (J + 1), ((2 : ℝ) ^ lam) ^ j ≤ V * (2 / |lam|) := by
    intro h0
    rcases lt_or_gt_of_ne h0 with hneg | hpos
    · rw [abs_of_neg hneg]
      have h := geom_two_le (μ := -lam) (by linarith)
        (by rw [abs_of_neg hneg] at hlam; linarith) (J + 1)
      rw [neg_neg] at h
      exact le_trans h (le_mul_of_one_le_left (div_nonneg two_pos.le (by linarith)) hV1)
    · rw [abs_of_pos hpos]
      have hflip : ∑ j ∈ Finset.range (J + 1), ((2 : ℝ) ^ lam) ^ j
          = ((2 : ℝ) ^ lam) ^ J * ∑ j ∈ Finset.range (J + 1), ((2 : ℝ) ^ (-lam)) ^ j := by
        rw [← Finset.sum_range_reflect (fun j => ((2 : ℝ) ^ lam) ^ j), Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        have hne : ((2 : ℝ) ^ lam) ^ j ≠ 0 := pow_ne_zero _ (by positivity)
        rw [Real.rpow_neg two_pos.le, inv_pow, eq_mul_inv_iff_mul_eq₀ hne, ← pow_add]
        congr 1
        omega
      rw [hflip]
      refine mul_le_mul (hterm J (Finset.mem_range.2 (by omega)))
        (geom_two_le hpos (by rwa [abs_of_pos hpos] at hlam) (J + 1))
        (Finset.sum_nonneg fun _ _ => by positivity) (by linarith)
  have hkey : ∑ j ∈ Finset.range (J + 1), ((2 : ℝ) ^ lam) ^ j
      ≤ 2 * V * (Real.log x / max 1 (|lam| * Real.log x)) := by
    rcases le_total (|lam| * Real.log x) 1 with h | h
    · rw [max_eq_left h, div_one]
      linarith [hA]
    · rw [max_eq_right h]
      have h0 : lam ≠ 0 := by
        intro h0
        rw [h0, abs_zero, zero_mul] at h
        linarith
      have hl : Real.log x ≠ 0 := by linarith
      have habs : |lam| ≠ 0 := abs_ne_zero.2 h0
      have e : 2 * V * (Real.log x / (|lam| * Real.log x)) = V * (2 / |lam|) := by
        field_simp
        ring
      rw [e]
      exact hB h0
  refine le_trans hmain (le_trans (mul_le_mul_of_nonneg_left hkey (by linarith)) (le_of_eq ?_))
  ring

private lemma four_le_log {x : ℝ} (hx : 100 ≤ x) : 4 ≤ Real.log x := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have h1 := Real.exp_one_lt_d9
  have e : Real.exp 4 = Real.exp 1 ^ 4 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h2 : Real.exp 1 ^ 4 ≤ (2.7182818286 : ℝ) ^ 4 :=
    pow_le_pow_left₀ (Real.exp_pos 1).le h1.le 4
  rw [e]
  refine le_trans h2 (le_trans ?_ hx)
  norm_num

/-- GHS equation (2.6). -/
theorem ghsEq26 : GHSEq26Statement := by
  obtain ⟨Cψ, hCψ, hψ⟩ := Selberg.chebyshev_psi_linear_bound
  refine ⟨4 * Cψ, by linarith, fun y x lam hy hyx h0 h1 => ?_⟩
  have hx100 : 100 ≤ x := by nlinarith
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hXy : y ≤ x / y := by
    rw [le_div_iff₀ hy0]
    nlinarith
  have hX1 : 1 ≤ x / y := by linarith
  have hXx : x / y ≤ x := by
    rw [div_le_iff₀ hy0]
    nlinarith
  have hL := four_le_log hx100
  have h := sum_vonMangoldt_rpow_le hCψ hψ (lam := lam) hL hx0 hX1 hXx h1
    ((Finset.Icc 1 ⌊x⌋₊).filter (fun m : ℕ => y < (m : ℝ) ∧ (m : ℝ) < x / y))
    (fun m hm => by
      rw [Finset.mem_filter, Finset.mem_Icc] at hm
      exact ⟨hm.1.1, hm.2.2.le⟩)
  have e : ∀ m ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun m : ℕ => y < (m : ℝ) ∧ (m : ℝ) < x / y),
      vonMangoldt m / (m : ℝ) ^ (1 - lam) = vonMangoldt m * (m : ℝ) ^ (lam - 1) := by
    intro m _
    rw [show lam - 1 = -(1 - lam) by ring, Real.rpow_neg (Nat.cast_nonneg m), div_eq_mul_inv]
  rw [Finset.sum_congr rfl e]
  refine le_trans h (mul_le_mul_of_nonneg_left (le_min ?_ ?_) (by positivity))
  · rw [div_le_div_iff₀ (lt_of_lt_of_le one_pos (le_max_left _ _)) h0, one_mul, mul_comm]
    exact le_max_right _ _
  · exact div_le_self (by linarith) (le_max_left _ _)

/-! ### Real Dirichlet series -/

private def rconv (a b : ℕ → ℝ) (n : ℕ) : ℝ := ∑ d ∈ n.divisors, a d * b (n / d)

private lemma rconv_zero (a b : ℕ → ℝ) : rconv a b 0 = 0 := by
  simp [rconv]

private lemma rconv_nonneg {a b : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n) (n : ℕ) :
    0 ≤ rconv a b n :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (ha _) (hb _)

private lemma ofReal_rconv (a b : ℕ → ℝ) :
    (fun n => (rconv a b n : ℂ))
      = LSeries.convolution (fun n => (a n : ℂ)) (fun n => (b n : ℂ)) := by
  funext n
  rw [LSeries_convolution_apply]
  unfold rconv
  push_cast
  rfl

private lemma term_ofReal {a : ℕ → ℝ} (ha : a 0 = 0) (σ : ℝ) (n : ℕ) :
    LSeries.term (fun n => (a n : ℂ)) (σ : ℂ) n = ((a n * (n : ℝ) ^ (-σ) : ℝ) : ℂ) := by
  rw [LSeries_term_eq_mul _ (by simp [ha]), Complex.ofReal_mul,
    Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_neg, Complex.ofReal_natCast]

private lemma hasSum_rconv {a b : ℕ → ℝ} (ha : a 0 = 0) (hb : b 0 = 0) {σ A B : ℝ}
    (hA : HasSum (fun n => a n * (n : ℝ) ^ (-σ)) A)
    (hB : HasSum (fun n => b n * (n : ℝ) ^ (-σ)) B) :
    HasSum (fun n => rconv a b n * (n : ℝ) ^ (-σ)) (A * B) := by
  have h1 : LSeriesHasSum (fun n => (a n : ℂ)) (σ : ℂ) (A : ℂ) :=
    (Complex.hasSum_ofReal.2 hA).congr_fun fun n => term_ofReal ha σ n
  have h2 : LSeriesHasSum (fun n => (b n : ℂ)) (σ : ℂ) (B : ℂ) :=
    (Complex.hasSum_ofReal.2 hB).congr_fun fun n => term_ofReal hb σ n
  have h := h1.convolution h2
  rw [← ofReal_rconv] at h
  refine Complex.hasSum_ofReal.1 ?_
  rw [Complex.ofReal_mul]
  exact h.congr_fun fun n => (term_ofReal (rconv_zero a b) σ n).symm

/-! ### Euler products -/

/-- Indicator of the `y`-smooth integers. -/
private def S1 (y : ℝ) (n : ℕ) : ℝ :=
  if n ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) ≤ y then 1 else 0

/-- `n ^ (-γ)` on the `y`-rough integers. -/
private def R1 (y γ : ℝ) (n : ℕ) : ℝ := if yRough y n then (n : ℝ) ^ (-γ) else 0

private def SS (y c : ℝ) : ℝ := ∏ p ∈ halaszPrimes y, (1 - (p : ℝ) ^ (-c))⁻¹

private def RR (y σ : ℝ) : ℝ := ∑' n : ℕ, R1 y 0 n * (n : ℝ) ^ (-σ)

private lemma S1_nonneg (y : ℝ) (n : ℕ) : 0 ≤ S1 y n := by
  unfold S1
  split_ifs <;> norm_num

private lemma S1_zero (y : ℝ) : S1 y 0 = 0 := by simp [S1]

private lemma R1_nonneg (y γ : ℝ) (n : ℕ) : 0 ≤ R1 y γ n := by
  unfold R1
  split_ifs
  · positivity
  · exact le_rfl

private lemma R1_zero (y γ : ℝ) : R1 y γ 0 = 0 := by simp [R1, yRough]

private lemma cm_one : IsCompletelyMultiplicative (fun _ : ℕ => (1 : ℂ)) :=
  ⟨rfl, fun _ _ _ _ => (one_mul _).symm⟩

private lemma ghsSmall_one_eq (y : ℝ) (n : ℕ) :
    ghsSmall y (fun _ => 1) n = (S1 y n : ℂ) := by
  unfold ghsSmall S1
  split_ifs <;> simp

private lemma ghsS_one_eq (y c : ℝ) : ghsS y (fun _ => 1) (c : ℂ) = (SS y c : ℂ) := by
  unfold ghsS SS halaszPrimes
  rw [Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [one_mul, Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_cpow (Nat.cast_nonneg p), Complex.ofReal_neg, Complex.ofReal_natCast]

private lemma hasSum_S1 (y : ℝ) {c : ℝ} (hc : 0 < c) :
    HasSum (fun n => S1 y n * (n : ℝ) ^ (-c)) (SS y c) := by
  have h := ghsSmall_dirichletSummable (y := y) cm_one (fun _ _ => by simp) (s := (c : ℂ))
    (by simpa using hc)
  have h' := (Summable.of_norm h.1).hasSum
  rw [← h.2, ghsS_one_eq] at h'
  refine Complex.hasSum_ofReal.1 (h'.congr_fun fun n => ?_)
  rw [ghsSmall_one_eq, Complex.ofReal_mul, Complex.ofReal_cpow (Nat.cast_nonneg n),
    Complex.ofReal_neg, Complex.ofReal_natCast]

private lemma summable_R1 (y : ℝ) {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n => R1 y 0 n * (n : ℝ) ^ (-σ)) := by
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (R1_nonneg y 0 n) (by positivity))
    (fun n => ?_) (Real.summable_nat_rpow.2 (by linarith : -σ < -1))
  refine mul_le_of_le_one_left (by positivity) ?_
  unfold R1
  split_ifs
  · rw [neg_zero, Real.rpow_zero]
  · exact zero_le_one

private lemma hasSum_R1 (y γ : ℝ) {σ : ℝ} (h : 1 < σ + γ) :
    HasSum (fun n => R1 y γ n * (n : ℝ) ^ (-σ)) (RR y (σ + γ)) := by
  refine (summable_R1 y h).hasSum.congr_fun fun n => ?_
  unfold R1
  split_ifs with hr
  · have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hr.1
    rw [neg_zero, Real.rpow_zero, one_mul, ← Real.rpow_add hn]
    ring_nf
  · simp

private lemma zeta_le {δ : ℝ} (hδ : 0 < δ) :
    ∑' n : ℕ, (n : ℝ) ^ (-(1 + δ)) ≤ 1 + 1 / δ := by
  refine Real.tsum_le_of_sum_range_le (fun n => by positivity) fun N => ?_
  have hsub : ∑ n ∈ Finset.range N, (n : ℝ) ^ (-(1 + δ))
      ≤ ∑ n ∈ Finset.range (N + 2), (n : ℝ) ^ (-(1 + δ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      fun _ _ _ => by positivity
  refine le_trans hsub ?_
  rw [Finset.sum_range_succ', Finset.sum_range_succ', Nat.cast_zero,
    Real.zero_rpow (by linarith), add_zero, zero_add, Nat.cast_one, Real.one_rpow, add_comm]
  refine add_le_add_left ?_ 1
  have hanti : AntitoneOn (fun t : ℝ => t ^ (-(1 + δ))) (Set.Icc 1 (1 + (N : ℝ))) := by
    intro a ha b _ hab
    exact Real.rpow_le_rpow_of_nonpos (by linarith [ha.1]) hab (by linarith)
  have h := hanti.sum_le_integral
  have h' : ∑ i ∈ Finset.range N, ((i + 1 + 1 : ℕ) : ℝ) ^ (-(1 + δ))
      ≤ ∫ t in (1 : ℝ)..(1 + (N : ℝ)), t ^ (-(1 + δ)) := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) h
    push_cast
    ring_nf
  refine le_trans h' ?_
  have h0 : (0 : ℝ) ∉ Set.uIcc 1 (1 + (N : ℝ)) := by
    rw [Set.uIcc_of_le (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])]
    intro h
    linarith [h.1]
  rw [integral_rpow (Or.inr ⟨by linarith, h0⟩), Real.one_rpow,
    show -(1 + δ) + 1 = -δ by ring, div_neg, ← neg_div, neg_sub]
  refine div_le_div_of_nonneg_right ?_ hδ.le
  have : 0 ≤ (1 + (N : ℝ)) ^ (-δ) := by positivity
  linarith

set_option maxHeartbeats 2000000 in
private lemma euler_bounds :
    ∃ KS KR : ℝ, 0 < KS ∧ 0 < KR ∧ ∀ y x : ℝ, 10 ≤ y → y ^ 2 ≤ x →
      (∀ c : ℝ, 1 / 8 ≤ c → 1 - 2 / Real.log y ≤ c → SS y c ≤ KS * Real.log y) ∧
      RR y (1 + 1 / Real.log x) ≤ KR * Real.log x / Real.log y := by
  obtain ⟨CP, hCP, hP⟩ := halaszMertensProduct.1
  obtain ⟨CM, hCM, hM⟩ := Selberg.SieveDensity.mertens_first
  set g := Real.exp Real.eulerMascheroniConstant with hg
  have hg0 : 0 < g := Real.exp_pos _
  set Z := ∑' n : ℕ, (n : ℝ) ^ (-(3 / 2) : ℝ) with hZ
  have hZsum : Summable (fun n : ℕ => (n : ℝ) ^ (-(3 / 2) : ℝ)) :=
    Real.summable_nat_rpow.2 (by norm_num)
  have hZ0 : 0 ≤ Z := tsum_nonneg fun n => by positivity
  set N8 := ⌊Real.exp 8⌋₊ with hN8
  set K3 := 2 * Real.exp 2 * (1 + CM) + 16 * (Z + ((N8 + 1 : ℕ) : ℝ)) with hK3
  set κ := g / (2 * max 1 CP) with hκ
  have hκ0 : 0 < κ := div_pos hg0 (by positivity)
  refine ⟨(g + CP) * Real.exp K3, 2 / (κ * Real.exp (-(5 + CM))), by positivity,
    div_pos two_pos (mul_pos hκ0 (Real.exp_pos _)), fun y x hy hyx => ?_⟩
  have hy0 : 0 < y := by linarith
  have hx100 : 100 ≤ x := by nlinarith
  have hx0 : 0 < x := by linarith
  have hly : 1 ≤ Real.log y := by
    rw [Real.le_log_iff_exp_le hy0]
    linarith [Real.exp_one_lt_d9]
  have hly0 : 0 < Real.log y := by linarith
  have hlx : 4 ≤ Real.log x := four_le_log hx100
  have hlyx : Real.log y ≤ Real.log x := by
    refine Real.log_le_log hy0 (le_trans ?_ hyx)
    nlinarith
  have hmem : ∀ p ∈ halaszPrimes y, p.Prime ∧ (p : ℝ) ≤ y ∧ (2 : ℝ) ≤ p := by
    intro p hp
    have h := mem_halaszPrimes.1 hp
    refine ⟨h.1, ?_, by exact_mod_cast h.1.two_le⟩
    have hp' := hp
    unfold halaszPrimes at hp'
    rw [Finset.mem_filter, Finset.mem_Icc] at hp'
    exact le_trans (Nat.cast_le.2 hp'.1.2) (Nat.floor_le hy0.le)
  set Sp := ∑ p ∈ halaszPrimes y, (p : ℝ)⁻¹ with hSp
  set Pi := halaszPrimeProduct y with hPi
  have hinv : ∀ p ∈ halaszPrimes y, 0 ≤ (p : ℝ)⁻¹ ∧ (p : ℝ)⁻¹ ≤ 1 / 2 := by
    intro p hp
    have h2 := (hmem p hp).2.2
    refine ⟨by positivity, ?_⟩
    rw [one_div]
    exact inv_anti₀ two_pos h2
  have hPiexp : Pi = Real.exp (∑ p ∈ halaszPrimes y, -Real.log (1 - (p : ℝ)⁻¹)) := by
    rw [Real.exp_sum, hPi]
    unfold halaszPrimeProduct
    refine Finset.prod_congr rfl fun p hp => ?_
    have := (hinv p hp).2
    rw [Real.exp_neg, Real.exp_log (by linarith)]
  have hSpPi : Real.exp Sp ≤ Pi := by
    rw [hPiexp, hSp]
    refine Real.exp_le_exp.2 (Finset.sum_le_sum fun p hp => ?_)
    have := (hinv p hp).2
    have h := Real.log_le_sub_one_of_pos (show 0 < 1 - (p : ℝ)⁻¹ by linarith)
    linarith
  have hPiSp : Pi ≤ Real.exp (Sp + 4) := by
    rw [hPiexp]
    refine Real.exp_le_exp.2 ?_
    have hsq : halaszPrimeSquareSum y ≤ 2 := (halaszMertensProduct.2.2 y).2
    have h1 : ∑ p ∈ halaszPrimes y, -Real.log (1 - (p : ℝ)⁻¹)
        ≤ ∑ p ∈ halaszPrimes y, ((p : ℝ)⁻¹ + 2 * ((p : ℝ) ^ 2)⁻¹) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hu := hinv p hp
      have hpos : 0 < 1 - (p : ℝ)⁻¹ := by linarith
      have h := Real.log_le_sub_one_of_pos (inv_pos.2 hpos)
      rw [Real.log_inv] at h
      refine le_trans h ?_
      rw [← inv_pow, sub_le_iff_le_add]
      rw [inv_le_iff_one_le_mul₀ hpos]
      nlinarith only [mul_nonneg (sq_nonneg (p : ℝ)⁻¹)
        (show 0 ≤ 1 - 2 * (p : ℝ)⁻¹ by linarith [hu.2])]
    refine le_trans h1 ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    unfold halaszPrimeSquareSum at hsq
    rw [hSp]
    linarith
  have hPiup : Pi ≤ (g + CP) * Real.log y := by
    have h := (abs_le.1 (hP y (by linarith))).2
    have : CP ≤ CP * Real.log y := le_mul_of_one_le_right hCP.le hly
    linarith
  have hPilow : κ * Real.log y ≤ Pi := by
    have h := (abs_le.1 (hP y (by linarith))).1
    have hmax : CP ≤ max 1 CP := le_max_right _ _
    have hmax1 : (1 : ℝ) ≤ max 1 CP := le_max_left _ _
    have hPi1 : 1 ≤ Pi := by
      refine le_trans ?_ hSpPi
      exact Real.one_le_exp (Finset.sum_nonneg fun p hp => (hinv p hp).1)
    rcases le_total (2 * CP) (g * Real.log y) with hc | hc
    · have h1 : κ ≤ g / 2 := by
        rw [hκ]
        exact div_le_div_of_nonneg_left hg0.le two_pos (by linarith)
      have h2 := mul_le_mul_of_nonneg_right h1 hly0.le
      linarith
    · have h1 : κ * Real.log y ≤ 1 := by
        rw [hκ, div_mul_eq_mul_div, div_le_one (by positivity)]
        linarith
      linarith
  have hmert : ∑ p ∈ halaszPrimes y, Real.log p / (p : ℝ) ≤ Real.log y + CM := by
    have hfl : 2 ≤ ⌊y⌋₊ := Nat.le_floor (by push_cast; linarith)
    have h := (abs_le.1 (hM ⌊y⌋₊ hfl)).2
    have hset : halaszPrimes y = (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime := by
      unfold halaszPrimes
      ext p
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨by omega, h2⟩, h3⟩
      · rintro ⟨⟨_, h2⟩, h3⟩
        exact ⟨⟨h3.two_le, h2⟩, h3⟩
    have hlog : Real.log (⌊y⌋₊ : ℝ) ≤ Real.log y :=
      Real.log_le_log (by exact_mod_cast (show 0 < ⌊y⌋₊ by omega)) (Nat.floor_le hy0.le)
    rw [hset]
    unfold Selberg.SieveDensity.mertensLogSum at h
    linarith
  have hSS : ∀ c : ℝ, 1 / 8 ≤ c → 1 - 2 / Real.log y ≤ c → SS y c ≤
      (g + CP) * Real.exp K3 * Real.log y := by
    intro c hc8 hc
    have hu : ∀ p ∈ halaszPrimes y, (p : ℝ) ^ (-c) ≤ 15 / 16 := by
      intro p hp
      have h2 := (hmem p hp).2.2
      have h3 : (p : ℝ) ^ (-c) ≤ (2 : ℝ) ^ (-c) :=
        Real.rpow_le_rpow_of_nonpos two_pos h2 (by linarith)
      have h4 : (2 : ℝ) ^ (-c) ≤ (2 : ℝ) ^ (-(1 / 8) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      have h5 := two_rpow_neg_le (μ := 1 / 8) (by norm_num) (by norm_num)
      linarith
    have hSSexp : SS y c = Real.exp (∑ p ∈ halaszPrimes y, -Real.log (1 - (p : ℝ) ^ (-c))) := by
      rw [Real.exp_sum]
      unfold SS
      refine Finset.prod_congr rfl fun p hp => ?_
      have := hu p hp
      rw [Real.exp_neg, Real.exp_log (by linarith)]
    have hterm : ∀ p ∈ halaszPrimes y, -Real.log (1 - (p : ℝ) ^ (-c))
        ≤ ((p : ℝ)⁻¹ + 2 * Real.exp 2 / Real.log y * (Real.log p / (p : ℝ)))
          + 16 * ((p : ℝ) ^ (-(3 / 2) : ℝ) + if (p : ℝ) ≤ Real.exp 8 then 1 else 0) := by
      intro p hp
      obtain ⟨hpp, hpy, hp2⟩ := hmem p hp
      have hp0 : (0 : ℝ) < p := by linarith
      have hlp : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
      have hlpy : Real.log p ≤ Real.log y := Real.log_le_log hp0 hpy
      have hu1 := hu p hp
      have hu0 : (0 : ℝ) ≤ (p : ℝ) ^ (-c) := by positivity
      have hpos : 0 < 1 - (p : ℝ) ^ (-c) := by linarith
      have h1 : -Real.log (1 - (p : ℝ) ^ (-c))
          ≤ (p : ℝ) ^ (-c) + 16 * ((p : ℝ) ^ (-c)) ^ 2 := by
        have h := Real.log_le_sub_one_of_pos (inv_pos.2 hpos)
        rw [Real.log_inv] at h
        refine le_trans h ?_
        rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ hpos]
        nlinarith only [mul_nonneg (sq_nonneg ((p : ℝ) ^ (-c)))
          (show 0 ≤ 15 - 16 * (p : ℝ) ^ (-c) by linarith only [hu1])]
      have h2 : (p : ℝ) ^ (-c)
          ≤ (p : ℝ)⁻¹ + 2 * Real.exp 2 / Real.log y * (Real.log p / (p : ℝ)) := by
        have hexp : (p : ℝ) ^ (-c) = (p : ℝ)⁻¹ * Real.exp ((1 - c) * Real.log p) := by
          rw [Real.rpow_def_of_pos hp0, show (p : ℝ)⁻¹ = Real.exp (-Real.log p) by
            rw [Real.exp_neg, Real.exp_log hp0], ← Real.exp_add]
          ring_nf
        set v := 2 / Real.log y * Real.log p with hv
        have hv0 : 0 ≤ v := mul_nonneg (div_nonneg two_pos.le hly0.le) hlp
        have hv2 : v ≤ 2 := by
          rw [hv, div_mul_eq_mul_div, div_le_iff₀ hly0]
          linarith
        have huv : (1 - c) * Real.log p ≤ v :=
          mul_le_mul_of_nonneg_right (by linarith) hlp
        have hev : Real.exp v ≤ 1 + v * Real.exp 2 := by
          have h1 : 1 - v ≤ Real.exp (-v) := by
            have := Real.add_one_le_exp (-v)
            linarith
          have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos v).le
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
          have h3 : v * Real.exp v ≤ v * Real.exp 2 :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hv2) hv0
          have e : Real.exp v * (1 - v) = Real.exp v - v * Real.exp v := by ring
          rw [e] at h2
          linarith only [h2, h3]
        have hfin : Real.exp ((1 - c) * Real.log p) ≤ 1 + v * Real.exp 2 :=
          le_trans (Real.exp_le_exp.2 huv) hev
        rw [hexp]
        refine le_trans (mul_le_mul_of_nonneg_left hfin (by positivity)) (le_of_eq ?_)
        rw [hv]
        ring
      have h3 : ((p : ℝ) ^ (-c)) ^ 2
          ≤ (p : ℝ) ^ (-(3 / 2) : ℝ) + if (p : ℝ) ≤ Real.exp 8 then 1 else 0 := by
        split_ifs with h8
        · have h4 : ((p : ℝ) ^ (-c)) ^ 2 ≤ 1 := pow_le_one₀ hu0 (by linarith)
          have h5 : (0 : ℝ) ≤ (p : ℝ) ^ (-(3 / 2) : ℝ) := by positivity
          linarith
        · have hl8 : 8 < Real.log y := by
            rw [Real.lt_log_iff_exp_lt hy0]
            exact lt_of_lt_of_le (not_le.1 h8) hpy
          have hc34 : 3 / 4 ≤ c := by
            have : 2 / Real.log y ≤ 1 / 4 := by
              rw [div_le_iff₀ hly0]
              linarith
            linarith
          rw [add_zero, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
          refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
          push_cast
          linarith
      linarith
    have hsum : ∑ p ∈ halaszPrimes y, -Real.log (1 - (p : ℝ) ^ (-c)) ≤ Sp + K3 := by
      refine le_trans (Finset.sum_le_sum hterm) ?_
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.sum_add_distrib]
      have hA : 2 * Real.exp 2 / Real.log y * ∑ p ∈ halaszPrimes y, Real.log p / (p : ℝ)
          ≤ 2 * Real.exp 2 * (1 + CM) := by
        refine le_trans (mul_le_mul_of_nonneg_left hmert
          (div_nonneg (by positivity) hly0.le)) ?_
        rw [div_mul_eq_mul_div, div_le_iff₀ hly0]
        have : CM ≤ CM * Real.log y := le_mul_of_one_le_right hCM.le hly
        exact le_trans (mul_le_mul_of_nonneg_left (show Real.log y + CM ≤ (1 + CM) * Real.log y
          by linarith) (by positivity)) (le_of_eq (by ring))
      have hB : ∑ p ∈ halaszPrimes y, (p : ℝ) ^ (-(3 / 2) : ℝ) ≤ Z :=
        sum_le_tsum _ (fun _ _ => by positivity) hZsum
      have hC : ∑ p ∈ halaszPrimes y, (if (p : ℝ) ≤ Real.exp 8 then (1 : ℝ) else 0)
          ≤ ((N8 + 1 : ℕ) : ℝ) := by
        rw [Finset.sum_boole]
        have hsub : (halaszPrimes y).filter (fun p : ℕ => (p : ℝ) ≤ Real.exp 8)
            ⊆ Finset.range (N8 + 1) := by
          intro p hp
          rw [Finset.mem_filter] at hp
          rw [Finset.mem_range]
          exact Nat.lt_succ_of_le (Nat.le_floor hp.2)
        have := Finset.card_le_card hsub
        rw [Finset.card_range] at this
        exact_mod_cast this
      rw [hK3, ← hSp]
      linarith
    rw [hSSexp]
    refine le_trans (Real.exp_le_exp.2 hsum) ?_
    rw [Real.exp_add]
    refine le_trans (mul_le_mul_of_nonneg_right (le_trans hSpPi hPiup) (Real.exp_pos _).le)
      (le_of_eq ?_)
    ring
  refine ⟨hSS, ?_⟩
  set c0 := 1 + 1 / Real.log x with hc0
  have hlx0 : 0 < Real.log x := by linarith
  have hc01 : 1 < c0 := by
    have : 0 < 1 / Real.log x := by positivity
    rw [hc0]
    linarith only [this]
  have hSSlow : κ * Real.exp (-(5 + CM)) * Real.log y ≤ SS y c0 := by
    have hpc : ∀ p ∈ halaszPrimes y, (p : ℝ) ^ (-c0) ≤ 1 / 2 := by
      intro p hp
      have h2 := (hmem p hp).2.2
      have h3 : (p : ℝ) ^ (-c0) ≤ (p : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      rw [Real.rpow_neg_one] at h3
      exact le_trans h3 (hinv p hp).2
    have h1 : Real.exp (∑ p ∈ halaszPrimes y, (p : ℝ) ^ (-c0)) ≤ SS y c0 := by
      rw [Real.exp_sum]
      unfold SS
      refine Finset.prod_le_prod (fun p _ => (Real.exp_pos _).le) fun p hp => ?_
      have hp' := hpc p hp
      have h := Real.add_one_le_exp (-(p : ℝ) ^ (-c0))
      rw [show Real.exp ((p : ℝ) ^ (-c0)) = (Real.exp (-(p : ℝ) ^ (-c0)))⁻¹ by
        rw [Real.exp_neg, inv_inv]]
      exact inv_anti₀ (by linarith) (by linarith)
    have h2 : Sp - (1 + CM) ≤ ∑ p ∈ halaszPrimes y, (p : ℝ) ^ (-c0) := by
      have h3 : ∑ p ∈ halaszPrimes y, ((p : ℝ)⁻¹ - (Real.log x)⁻¹ * (Real.log p / (p : ℝ)))
          ≤ ∑ p ∈ halaszPrimes y, (p : ℝ) ^ (-c0) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp0 : (0 : ℝ) < p := by linarith [(hmem p hp).2.2]
        have e : (p : ℝ) ^ (-c0) = (p : ℝ)⁻¹ * Real.exp (-(Real.log p / Real.log x)) := by
          rw [Real.rpow_def_of_pos hp0, show (p : ℝ)⁻¹ = Real.exp (-Real.log p) by
            rw [Real.exp_neg, Real.exp_log hp0], ← Real.exp_add, hc0]
          ring_nf
        have h := Real.add_one_le_exp (-(Real.log p / Real.log x))
        rw [e]
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (by positivity))
        ring
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h3
      have h4 : (Real.log x)⁻¹ * ∑ p ∈ halaszPrimes y, Real.log p / (p : ℝ) ≤ 1 + CM := by
        refine le_trans (mul_le_mul_of_nonneg_left hmert (by positivity)) ?_
        rw [inv_mul_le_iff₀ hlx0]
        have : CM ≤ CM * Real.log x := le_mul_of_one_le_right hCM.le (by linarith)
        linarith
      rw [hSp]
      linarith
    have h5 : Pi * Real.exp (-(5 + CM)) ≤ Real.exp (Sp - (1 + CM)) := by
      refine le_trans (mul_le_mul_of_nonneg_right hPiSp (Real.exp_pos _).le) ?_
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    refine le_trans ?_ h1
    refine le_trans ?_ (Real.exp_le_exp.2 h2)
    refine le_trans (le_of_eq (by ring)) (le_trans
      (mul_le_mul_of_nonneg_right hPilow (Real.exp_pos _).le) h5)
  have hprod : SS y c0 * RR y c0 ≤ 1 + Real.log x := by
    have hR := hasSum_R1 y 0 (σ := c0) (by linarith)
    rw [add_zero] at hR
    have hS := hasSum_S1 y (c := c0) (by linarith)
    have h := hasSum_rconv (S1_zero y) (R1_zero y 0) hS hR
    have hz : Summable (fun n : ℕ => (n : ℝ) ^ (-c0)) :=
      Real.summable_nat_rpow.2 (by linarith)
    have hle : SS y c0 * RR y c0 ≤ ∑' n : ℕ, (n : ℝ) ^ (-c0) := by
      refine hasSum_le (fun n => ?_) h hz.hasSum
      by_cases hn : n = 0
      · subst hn
        rw [rconv_zero, zero_mul]
        positivity
      refine mul_le_of_le_one_left (by positivity) (le_of_eq ?_)
      have hc := ghs_convolution (y := y) cm_one (n := n) (Nat.one_le_iff_ne_zero.2 hn)
      have e : ∀ d ∈ n.divisors,
          ghsSmall y (fun _ => 1) d * ghsLarge y (fun _ => 1) (n / d)
            = ((S1 y d * R1 y 0 (n / d) : ℝ) : ℂ) := by
        intro d _
        rw [ghsSmall_one_eq, Complex.ofReal_mul]
        congr 1
        unfold ghsLarge R1
        split_ifs <;> simp
      rw [Finset.sum_congr rfl e, ← Complex.ofReal_sum] at hc
      unfold rconv
      exact_mod_cast hc.symm
    have h1 := zeta_le (δ := 1 / Real.log x) (by positivity)
    rw [one_div_one_div] at h1
    exact le_trans hle h1
  have hRR0 : 0 ≤ RR y c0 :=
    tsum_nonneg fun n => mul_nonneg (R1_nonneg y 0 n) (by positivity)
  set κ' := κ * Real.exp (-(5 + CM)) with hκ'
  have hκ'0 : 0 < κ' := mul_pos hκ0 (Real.exp_pos _)
  have h := le_trans (mul_le_mul_of_nonneg_right hSSlow hRR0) hprod
  rw [le_div_iff₀ hly0, div_mul_eq_mul_div, le_div_iff₀ hκ'0]
  have e : RR y c0 * Real.log y * κ' = κ' * Real.log y * RR y c0 := by ring
  rw [e]
  linarith only [h, hlx]

/-! ### The coefficients of the integrand -/

/-- The index set of the truncated sum `M_{y,x}`. -/
private def Fs (y x : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊x⌋₊).filter (fun m : ℕ => y < (m : ℝ) ∧ (m : ℝ) < x / y)

private def Pm (y x : ℝ) (f : ℕ → ℂ) (m : ℕ) : ℂ := if m ∈ Fs y x then lambdaEll y f m else 0

private def shiftw (g : ℕ → ℂ) (γ : ℝ) (n : ℕ) : ℂ := g n * (n : ℂ) ^ (-(γ : ℂ))

private def coefa (y x : ℝ) (f : ℕ → ℂ) (α β : ℝ) : ℕ → ℂ :=
  LSeries.convolution (ghsSmall y f)
    (LSeries.convolution (shiftw (Pm y x f) α)
      (LSeries.convolution (shiftw (Pm y x f) (α + β)) (shiftw (ghsLarge y f) (α + β))))

private def Vf (y x : ℝ) (f : ℕ → ℂ) (α β : ℝ) (w : ℂ) : ℂ :=
  ghsS y f w * (ghsLambdaSum y x f (w + (α : ℂ)) *
    (ghsLambdaSum y x f (w + (α : ℂ) + (β : ℂ)) * ghsL y f (w + (α : ℂ) + (β : ℂ))))

private def lt1 (y x : ℝ) (m : ℕ) : ℝ := if m ∈ Fs y x ∧ yRough y m then vonMangoldt m else 0

private def L1 (y x γ : ℝ) (m : ℕ) : ℝ := lt1 y x m * (m : ℝ) ^ (-γ)

private def Ms (y x σ : ℝ) : ℝ := ∑ m ∈ Fs y x, lt1 y x m * (m : ℝ) ^ (-σ)

private def maj3 (y x α β : ℝ) : ℕ → ℝ :=
  rconv (L1 y x α) (rconv (L1 y x (α + β)) (R1 y (α + β)))

private def maj (y x α β : ℝ) : ℕ → ℝ := rconv (S1 y) (maj3 y x α β)

private lemma zero_not_mem_Fs (y x : ℝ) : 0 ∉ Fs y x := by
  simp [Fs]

private lemma lt1_nonneg (y x : ℝ) (m : ℕ) : 0 ≤ lt1 y x m := by
  unfold lt1
  split_ifs
  · exact ArithmeticFunction.vonMangoldt_nonneg
  · exact le_rfl

private lemma lt1_le (y x : ℝ) (m : ℕ) : lt1 y x m ≤ vonMangoldt m := by
  unfold lt1
  split_ifs
  · exact le_rfl
  · exact ArithmeticFunction.vonMangoldt_nonneg

private lemma lt1_zero (y x : ℝ) : lt1 y x 0 = 0 := by
  simp [lt1, zero_not_mem_Fs]

private lemma L1_nonneg (y x γ : ℝ) (m : ℕ) : 0 ≤ L1 y x γ m :=
  mul_nonneg (lt1_nonneg y x m) (by positivity)

private lemma L1_zero (y x γ : ℝ) : L1 y x γ 0 = 0 := by
  simp [L1, lt1_zero]

private lemma maj3_nonneg (y x α β : ℝ) (n : ℕ) : 0 ≤ maj3 y x α β n :=
  rconv_nonneg (L1_nonneg y x α) (rconv_nonneg (L1_nonneg y x _) (R1_nonneg y _)) n

private lemma maj_nonneg (y x α β : ℝ) (n : ℕ) : 0 ≤ maj y x α β n :=
  rconv_nonneg (S1_nonneg y) (maj3_nonneg y x α β) n

private lemma norm_conv_le {a b : ℕ → ℂ} {A B : ℕ → ℝ} (ha : ∀ n, ‖a n‖ ≤ A n)
    (hb : ∀ n, ‖b n‖ ≤ B n) (n : ℕ) : ‖LSeries.convolution a b n‖ ≤ rconv A B n := by
  rw [LSeries_convolution_apply]
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun d _ => ?_)
  rw [norm_mul]
  exact mul_le_mul (ha _) (hb _) (norm_nonneg _) (le_trans (norm_nonneg _) (ha _))

private lemma norm_natCast_cpow {n : ℕ} (hn : n ≠ 0) (γ : ℝ) :
    ‖(n : ℂ) ^ (-(γ : ℂ))‖ = (n : ℝ) ^ (-γ) := by
  have h : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [Complex.norm_eq_abs, show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl,
    Complex.abs_cpow_eq_rpow_re_of_pos h, Complex.neg_re, Complex.ofReal_re]

private lemma norm_coefa_le {y x : ℝ} {f : ℕ → ℂ} (hf : IsCompletelyMultiplicative f)
    (hb : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) (α β : ℝ) (n : ℕ) :
    ‖coefa y x f α β n‖ ≤ maj y x α β n := by
  have hS : ∀ k, ‖ghsSmall y f k‖ ≤ S1 y k := by
    intro k
    unfold ghsSmall S1
    split_ifs with h
    · exact hb k (Nat.one_le_iff_ne_zero.2 h.1)
    · simp
  have hPm : ∀ (γ : ℝ) (m : ℕ), ‖shiftw (Pm y x f) γ m‖ ≤ L1 y x γ m := by
    intro γ m
    by_cases hm : m ∈ Fs y x
    · have hm0 : m ≠ 0 := fun h => zero_not_mem_Fs y x (h ▸ hm)
      unfold shiftw Pm L1
      rw [if_pos hm, norm_mul, norm_natCast_cpow hm0]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      by_cases h : lambdaEll y f m = 0
      · rw [h, norm_zero]
        exact lt1_nonneg y x m
      · unfold lt1
        rw [if_pos ⟨hm, yRough_of_lambdaEll_ne_zero h⟩]
        exact norm_lambdaEll_le_vonMangoldt hf hb m
    · unfold shiftw Pm
      rw [if_neg hm, zero_mul, norm_zero]
      exact L1_nonneg y x γ m
  have hR : ∀ k, ‖shiftw (ghsLarge y f) (α + β) k‖ ≤ R1 y (α + β) k := by
    intro k
    unfold shiftw ghsLarge R1
    split_ifs with h
    · rw [norm_mul, norm_natCast_cpow h.1]
      exact mul_le_of_le_one_left (by positivity) (hb k (Nat.one_le_iff_ne_zero.2 h.1))
    · simp
  exact norm_conv_le hS (norm_conv_le (hPm α) (norm_conv_le (hPm (α + β)) hR)) n

private lemma lshs_Pm {y x : ℝ} {f : ℕ → ℂ} (γ : ℝ) (w : ℂ) :
    LSeriesHasSum (shiftw (Pm y x f) γ) w (ghsLambdaSum y x f (w + (γ : ℂ))) := by
  have h0 : shiftw (Pm y x f) γ 0 = 0 := by
    simp [shiftw, Pm, zero_not_mem_Fs]
  have h : HasSum (LSeries.term (shiftw (Pm y x f) γ) w)
      (∑ m ∈ Fs y x, LSeries.term (shiftw (Pm y x f) γ) w m) := by
    refine hasSum_sum_of_ne_finset_zero fun m hm => ?_
    rw [LSeries_term_eq_mul _ h0]
    simp [shiftw, Pm, hm]
  unfold LSeriesHasSum
  have e : ∑ m ∈ Fs y x, LSeries.term (shiftw (Pm y x f) γ) w m
      = ghsLambdaSum y x f (w + (γ : ℂ)) := by
    unfold ghsLambdaSum
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm0 : (m : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.2 fun h => zero_not_mem_Fs y x (h ▸ hm)
    have hm' : m ∈ Fs y x := hm
    rw [LSeries_term_eq_mul _ h0]
    unfold shiftw Pm
    rw [if_pos hm', mul_assoc, ← Complex.cpow_add _ _ hm0,
      show -(γ : ℂ) + -w = -(w + (γ : ℂ)) by ring]
  rwa [e] at h

private lemma lshs_large {y : ℝ} {f : ℕ → ℂ} (hb : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1)
    (γ : ℝ) {w : ℂ} (hw : 1 < (w + (γ : ℂ)).re) :
    LSeriesHasSum (shiftw (ghsLarge y f) γ) w (ghsL y f (w + (γ : ℂ))) := by
  have h0 : shiftw (ghsLarge y f) γ 0 = 0 := by
    simp [shiftw, ghsLarge_zero]
  unfold LSeriesHasSum
  refine (ghsLarge_hasSum hb hw).congr_fun fun n => ?_
  rw [LSeries_term_eq_mul _ h0]
  by_cases hn : n = 0
  · subst hn
    simp [shiftw, ghsLarge_zero]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  unfold shiftw
  rw [mul_assoc, ← Complex.cpow_add _ _ hn0, show -(γ : ℂ) + -w = -(w + (γ : ℂ)) by ring]

private lemma coefa_hasSum {y x : ℝ} {f : ℕ → ℂ} (hf : IsCompletelyMultiplicative f)
    (hb : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) (α β : ℝ) {w : ℂ} (hw0 : 0 < w.re)
    (hw1 : 1 < w.re + α + β) :
    HasSum (fun n : ℕ => coefa y x f α β n * (n : ℂ) ^ (-w)) (Vf y x f α β w) := by
  have hs : LSeriesHasSum (ghsSmall y f) w (ghsS y f w) := by
    obtain ⟨hsumm, heq⟩ := ghsSmall_dirichletSummable (y := y) hf hb (s := w) hw0
    have h := (Summable.of_norm hsumm).hasSum
    rw [← heq] at h
    exact h.congr_fun fun n => LSeries_term_eq_mul _ (ghsSmall_zero y f) w n
  have hcast : w + (((α + β : ℝ)) : ℂ) = w + (α : ℂ) + (β : ℂ) := by push_cast; ring
  have h1 := lshs_Pm (y := y) (x := x) (f := f) α w
  have h2 := lshs_Pm (y := y) (x := x) (f := f) (α + β) w
  have h3 := lshs_large (y := y) hb (α + β) (w := w)
    (by rw [Complex.add_re, Complex.ofReal_re]; linarith)
  rw [hcast] at h2 h3
  have h : LSeriesHasSum (coefa y x f α β) w (Vf y x f α β w) :=
    hs.convolution (h1.convolution (h2.convolution h3))
  have h0 : coefa y x f α β 0 = 0 := by
    unfold coefa
    rw [LSeries_convolution_apply]
    simp
  exact h.congr_fun fun n => (LSeries_term_eq_mul _ h0 w n).symm

private lemma hasSum_L1 (y x γ σ : ℝ) :
    HasSum (fun m => L1 y x γ m * (m : ℝ) ^ (-σ)) (Ms y x (σ + γ)) := by
  have h : HasSum (fun m => L1 y x γ m * (m : ℝ) ^ (-σ))
      (∑ m ∈ Fs y x, L1 y x γ m * (m : ℝ) ^ (-σ)) := by
    refine hasSum_sum_of_ne_finset_zero fun m hm => ?_
    simp [L1, lt1, hm]
  have e : ∑ m ∈ Fs y x, L1 y x γ m * (m : ℝ) ^ (-σ) = Ms y x (σ + γ) := by
    unfold Ms L1
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm0 : (0 : ℝ) < m := by
      exact_mod_cast Nat.pos_of_ne_zero fun h => zero_not_mem_Fs y x (h ▸ hm)
    rw [mul_assoc, ← Real.rpow_add hm0]
    ring_nf
  rwa [e] at h

private lemma hasSum_maj (y x α β : ℝ) {c : ℝ} (hc : 0 < c) (h1 : 1 < c + (α + β)) :
    HasSum (fun n => maj y x α β n * (n : ℝ) ^ (-c))
      (SS y c * (Ms y x (c + α) * (Ms y x (c + (α + β)) * RR y (c + (α + β))))) := by
  refine hasSum_rconv (S1_zero y) (rconv_zero _ _) (hasSum_S1 y hc) ?_
  refine hasSum_rconv (L1_zero y x α) (rconv_zero _ _) (hasSum_L1 y x α c) ?_
  exact hasSum_rconv (L1_zero y x _) (R1_zero y _) (hasSum_L1 y x _ c)
    (hasSum_R1 y _ h1)

/-! ### The integrated coefficients -/

private lemma integral_exp_le {k b : ℝ} (hb : 0 ≤ b) :
    ∫ t in (0 : ℝ)..b, k * Real.exp (-(k * t)) ≤ 1 := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t => -Real.exp (-(k * t))) (k * Real.exp (-(k * t))) t := by
    intro t
    have h := (((hasDerivAt_id t).const_mul k).neg.exp).neg
    simp only [id_eq, mul_one] at h
    exact h.congr_deriv (by ring)
  have hc : Continuous fun t : ℝ => k * Real.exp (-(k * t)) := by
    exact continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hc.intervalIntegrable _ _)]
  have := Real.exp_pos (-(k * b))
  simp only [mul_zero, neg_zero, Real.exp_zero]
  linarith

private lemma continuous_L1 (y x : ℝ) {X : Type*} [TopologicalSpace X] {γ : X → ℝ}
    (hγ : Continuous γ) (m : ℕ) : Continuous fun p => L1 y x (γ p) m := by
  unfold L1
  by_cases hm : m = 0
  · subst hm
    simpa [lt1_zero] using continuous_const
  have h0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm
  exact continuous_const.mul (continuous_const.rpow hγ.neg fun _ => Or.inl h0)

private lemma continuous_R1 (y : ℝ) {X : Type*} [TopologicalSpace X] {γ : X → ℝ}
    (hγ : Continuous γ) (n : ℕ) : Continuous fun p => R1 y (γ p) n := by
  unfold R1
  by_cases hr : yRough y n
  · simp only [if_pos hr]
    have h0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hr.1
    exact continuous_const.rpow hγ.neg fun _ => Or.inl h0
  · simp only [if_neg hr]
    exact continuous_const

private lemma continuous_maj (y x α : ℝ) (n : ℕ) : Continuous fun β => maj y x α β n := by
  unfold maj maj3 rconv
  refine continuous_finset_sum _ fun k _ => continuous_const.mul ?_
  refine continuous_finset_sum _ fun m1 _ => (continuous_L1 y x continuous_const _).mul ?_
  exact continuous_finset_sum _ fun m2 _ =>
    (continuous_L1 y x (continuous_const.add continuous_id) _).mul
      (continuous_R1 y (continuous_const.add continuous_id) _)

private lemma maj3_rough {y x α β : ℝ} {M : ℕ} (h : maj3 y x α β M ≠ 0) : yRough y M := by
  unfold maj3 rconv at h
  obtain ⟨m1, hm1, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hne
  obtain ⟨m2, hm2, hne2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
  obtain ⟨h3, h4⟩ := mul_ne_zero_iff.1 hne2
  have hr : ∀ (γ : ℝ) (m : ℕ), L1 y x γ m ≠ 0 → yRough y m := by
    intro γ m hm
    have h := (mul_ne_zero_iff.1 hm).1
    unfold lt1 at h
    split_ifs at h with hc
    · exact hc.2
    · exact absurd rfl h
  have r1 := hr _ _ h1
  have r2 := hr _ _ h3
  have r3 : yRough y (M / m1 / m2) := by
    unfold R1 at h4
    split_ifs at h4 with hc
    · exact hc
    · exact absurd rfl h4
  have e1 : m2 * (M / m1 / m2) = M / m1 := Nat.mul_div_cancel' (Nat.mem_divisors.1 hm2).1
  have e2 : m1 * (M / m1) = M := Nat.mul_div_cancel' (Nat.mem_divisors.1 hm1).1
  have r4 : yRough y (M / m1) := e1 ▸ (yRough_mul r2.1 r3.1).2 ⟨r2, r3⟩
  exact e2 ▸ (yRough_mul r1.1 r4.1).2 ⟨r1, r4⟩

private lemma maj_le_maj3 (y x α β : ℝ) (n : ℕ) :
    maj y x α β n ≤ maj3 y x α β (n / ghsSmoothPart y n) := by
  set k0 := ghsSmoothPart y n with hk0
  have hzero : ∀ k ∈ n.divisors, k ≠ k0 → S1 y k * maj3 y x α β (n / k) = 0 := by
    intro k hk hne
    by_contra hc
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hc
    have hs : k ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∣ k → (p : ℝ) ≤ y := by
      unfold S1 at h1
      split_ifs at h1 with h
      · exact h
      · exact absurd rfl h1
    exact hne (eq_ghsSmoothPart_of_smooth_rough (Nat.mem_divisors.1 hk).1 hs (maj3_rough h2))
  unfold maj
  change ∑ d ∈ n.divisors, S1 y d * maj3 y x α β (n / d) ≤ _
  by_cases hk : k0 ∈ n.divisors
  · rw [Finset.sum_eq_single_of_mem k0 hk hzero]
    refine mul_le_of_le_one_left (maj3_nonneg y x α β _) ?_
    unfold S1
    split_ifs <;> norm_num
  · rw [Finset.sum_eq_zero fun k hkm => hzero k hkm fun h => hk (h ▸ hkm)]
    exact maj3_nonneg y x α β _

/-- The bound for `maj3` obtained from `∑_{d ∣ Q} Λ(d) = log Q`. -/
private def Yb (α β : ℝ) (M : ℕ) : ℝ :=
  ∑ m ∈ M.divisors, vonMangoldt m * (M : ℝ) ^ (-α) *
    (Real.log ((M / m : ℕ) : ℝ) * Real.exp (-(Real.log ((M / m : ℕ) : ℝ) * β)))

private lemma maj3_le_Yb (y x α β : ℝ) (M : ℕ) : maj3 y x α β M ≤ Yb α β M := by
  unfold maj3 Yb
  change ∑ m ∈ M.divisors, L1 y x α m * rconv (L1 y x (α + β)) (R1 y (α + β)) (M / m) ≤ _
  refine Finset.sum_le_sum fun m hm => ?_
  obtain ⟨hmM, hM0⟩ := Nat.mem_divisors.1 hm
  have hm0 : m ≠ 0 := fun h => hM0 (Nat.eq_zero_of_zero_dvd (h ▸ hmM))
  set Q := M / m with hQ
  have hmQ : m * Q = M := Nat.mul_div_cancel' hmM
  have hQ0 : Q ≠ 0 := fun h => hM0 (by rw [← hmQ, h, mul_zero])
  have hQr : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero hQ0
  have hmr : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm0
  have hinner : rconv (L1 y x (α + β)) (R1 y (α + β)) Q
      ≤ Real.log Q * (Q : ℝ) ^ (-(α + β)) := by
    rw [← ArithmeticFunction.vonMangoldt_sum, Finset.sum_mul]
    unfold rconv
    refine Finset.sum_le_sum fun d hd => ?_
    obtain ⟨hdQ, _⟩ := Nat.mem_divisors.1 hd
    have hd0 : d ≠ 0 := fun h => hQ0 (Nat.eq_zero_of_zero_dvd (h ▸ hdQ))
    have hQd : d * (Q / d) = Q := Nat.mul_div_cancel' hdQ
    have hQd0 : Q / d ≠ 0 := fun h => hQ0 (by rw [← hQd, h, mul_zero])
    have h1 : R1 y (α + β) (Q / d) ≤ ((Q / d : ℕ) : ℝ) ^ (-(α + β)) := by
      unfold R1
      split_ifs
      · exact le_rfl
      · positivity
    have h2 : L1 y x (α + β) d ≤ vonMangoldt d * (d : ℝ) ^ (-(α + β)) :=
      mul_le_mul_of_nonneg_right (lt1_le y x d) (by positivity)
    refine le_trans (mul_le_mul h2 h1 (R1_nonneg y _ _)
      (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))) (le_of_eq ?_)
    rw [mul_assoc, ← Real.mul_rpow (Nat.cast_nonneg d) (Nat.cast_nonneg _), ← Nat.cast_mul, hQd]
  have h1 : L1 y x α m ≤ vonMangoldt m * (m : ℝ) ^ (-α) :=
    mul_le_mul_of_nonneg_right (lt1_le y x m) (by positivity)
  refine le_trans (mul_le_mul h1 hinner
    (rconv_nonneg (L1_nonneg y x _) (R1_nonneg y _) _)
    (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))) (le_of_eq ?_)
  have e1 : (Q : ℝ) ^ (-(α + β)) = (Q : ℝ) ^ (-α) * Real.exp (-(Real.log Q * β)) := by
    rw [neg_add, Real.rpow_add hQr, Real.rpow_def_of_pos hQr (-β), mul_neg]
  have e2 : (m : ℝ) ^ (-α) * (Q : ℝ) ^ (-α) = (M : ℝ) ^ (-α) := by
    rw [← Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg _), ← Nat.cast_mul, hmQ]
  rw [e1, ← e2]
  ring

private lemma continuous_Yb (α : ℝ) (M : ℕ) : Continuous fun β => Yb α β M := by
  unfold Yb
  refine continuous_finset_sum _ fun m _ => continuous_const.mul (continuous_const.mul ?_)
  exact Real.continuous_exp.comp (continuous_const.mul continuous_id).neg

private lemma integral_maj_le (y x α : ℝ) {b : ℝ} (hb : 0 ≤ b) {n : ℕ}
    (hn : n / ghsSmoothPart y n ≠ 0) :
    ∫ β in (0 : ℝ)..b, maj y x α β n
      ≤ Real.log ((n / ghsSmoothPart y n : ℕ) : ℝ) *
        Real.exp (-(Real.log ((n / ghsSmoothPart y n : ℕ) : ℝ) * α)) := by
  set M := n / ghsSmoothPart y n with hM
  have hMr : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero hn
  have h1 : ∫ β in (0 : ℝ)..b, maj y x α β n ≤ ∫ β in (0 : ℝ)..b, Yb α β M :=
    intervalIntegral.integral_mono_on hb ((continuous_maj y x α n).intervalIntegrable _ _)
      ((continuous_Yb α M).intervalIntegrable _ _) fun β _ =>
        le_trans (maj_le_maj3 y x α β n) (maj3_le_Yb y x α β M)
  have h2 : ∫ β in (0 : ℝ)..b, Yb α β M ≤ ∑ m ∈ M.divisors, vonMangoldt m * (M : ℝ) ^ (-α) := by
    unfold Yb
    rw [intervalIntegral.integral_finset_sum]
    · refine Finset.sum_le_sum fun m _ => ?_
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_of_le_one_right
        (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)) (integral_exp_le hb)
    · intro m _
      refine (continuous_const.mul (continuous_const.mul ?_)).intervalIntegrable _ _
      exact Real.continuous_exp.comp (continuous_const.mul continuous_id).neg
  refine le_trans h1 (le_trans h2 (le_of_eq ?_))
  rw [← Finset.sum_mul, ArithmeticFunction.vonMangoldt_sum, Real.rpow_def_of_pos hMr, mul_neg]

/-! ### Counting the integers near `x` -/

private lemma sum_near_le {x T : ℝ} (hx : 100 ≤ x) (hT : 1 ≤ T) (hTx : T ≤ x)
    (N : Finset ℕ) (hN : ∀ n ∈ N, x / 2 < (n : ℝ) ∧ (n : ℝ) < 3 * x / 2) :
    ∑ n ∈ N, (if (n : ℝ) = x then 1 else min 1 (1 / (T * |Real.log (x / n)|)))
      ≤ 6 * x * Real.log x / T := by
  have hx0 : 0 < x := by linarith
  have hT0 : 0 < T := by linarith
  have hL := four_le_log hx
  set v : ℕ → ℝ := fun j => if j = 0 then 1 else 2 * x / (T * j) with hv
  set j : ℕ → ℕ := fun n => ⌊|x - (n : ℝ)|⌋₊ with hj
  set J := ⌊x / 2⌋₊ with hJ
  have hv0 : ∀ i, 0 ≤ v i := by
    intro i
    simp only [hv]
    split_ifs
    · exact zero_le_one
    · positivity
  have h1 : ∑ n ∈ N, (if (n : ℝ) = x then 1 else min 1 (1 / (T * |Real.log (x / n)|)))
      ≤ ∑ n ∈ N, v (j n) := by
    refine Finset.sum_le_sum fun n hn => ?_
    obtain ⟨hlo, hhi⟩ := hN n hn
    have hn0 : (0 : ℝ) < n := by linarith
    by_cases h0 : j n = 0
    · simp only [hv, if_pos h0]
      split_ifs
      · exact le_rfl
      · exact min_le_left _ _
    have hjr : (1 : ℝ) ≤ (j n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
    have hjle : (j n : ℝ) ≤ |x - (n : ℝ)| := Nat.floor_le (abs_nonneg _)
    have hne : (n : ℝ) ≠ x := by
      intro h
      rw [h, sub_self, abs_zero] at hjle
      linarith
    have hlog : |x - (n : ℝ)| / (2 * x) ≤ |Real.log (x / n)| := by
      rcases le_total (n : ℝ) x with h | h
      · have h2 := Real.one_sub_inv_le_log_of_pos (div_pos hx0 hn0)
        rw [inv_div] at h2
        have h3 : (x - n) / (2 * x) ≤ 1 - (n : ℝ) / x := by
          rw [one_sub_div hx0.ne']
          exact div_le_div_of_nonneg_left (by linarith) hx0 (by linarith)
        rw [abs_of_nonneg (by linarith : 0 ≤ x - (n : ℝ))]
        exact le_trans h3 (le_trans h2 (le_abs_self _))
      · have h2 := Real.one_sub_inv_le_log_of_pos (div_pos hn0 hx0)
        rw [inv_div] at h2
        have h3 : (n - x) / (2 * x) ≤ 1 - x / (n : ℝ) := by
          rw [one_sub_div hn0.ne']
          exact div_le_div_of_nonneg_left (by linarith) hn0 (by linarith)
        rw [abs_sub_comm, abs_of_nonneg (by linarith : 0 ≤ (n : ℝ) - x),
          show Real.log (x / n) = -Real.log ((n : ℝ) / x) by rw [← Real.log_inv, inv_div],
          abs_neg]
        exact le_trans h3 (le_trans h2 (le_abs_self _))
    have hlog' : (j n : ℝ) / (2 * x) ≤ |Real.log (x / n)| :=
      le_trans (div_le_div_of_nonneg_right hjle (by linarith)) hlog
    have hjpos : (0 : ℝ) < (j n : ℝ) / (2 * x) := div_pos (by linarith) (by linarith)
    rw [if_neg hne]
    simp only [hv, if_neg h0]
    refine le_trans (min_le_right _ _) ?_
    refine le_trans (one_div_le_one_div_of_le (mul_pos hT0 hjpos)
      (mul_le_mul_of_nonneg_left hlog' hT0.le)) (le_of_eq ?_)
    field_simp
  have hmaps : ∀ n ∈ N, j n ∈ Finset.range (J + 1) := by
    intro n hn
    obtain ⟨hlo, hhi⟩ := hN n hn
    rw [Finset.mem_range]
    refine Nat.lt_succ_of_le (Nat.le_floor (le_trans (Nat.floor_le (abs_nonneg _)) ?_))
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have h2 : ∑ n ∈ N, v (j n) ≤ ∑ i ∈ Finset.range (J + 1), 2 * v i := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_le_sum fun i _ => ?_
    have hfib : N.filter (fun n => j n = i) ⊆ {⌊x⌋₊ - i, ⌈x⌉₊ + i} := by
      intro n hn
      rw [Finset.mem_filter] at hn
      obtain ⟨_, hni⟩ := hn
      have h3 : (i : ℝ) ≤ |x - (n : ℝ)| := hni ▸ Nat.floor_le (abs_nonneg _)
      have h4 : |x - (n : ℝ)| < i + 1 := hni ▸ Nat.lt_floor_add_one _
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases le_or_lt (n : ℝ) x with h | h
      · left
        rw [abs_of_nonneg (by linarith : 0 ≤ x - (n : ℝ))] at h3 h4
        have h5 : n + i ≤ ⌊x⌋₊ := Nat.le_floor (by push_cast; linarith)
        have h6 : ⌊x⌋₊ < n + i + 1 := by
          rw [Nat.floor_lt hx0.le]
          push_cast
          linarith
        omega
      · right
        rw [abs_of_nonpos (by linarith : x - (n : ℝ) ≤ 0)] at h3 h4
        have h5 : ⌈x⌉₊ + i ≤ n := by
          have : ⌈x⌉₊ ≤ n - i := by
            refine Nat.ceil_le.2 ?_
            have hin : i ≤ n := by
              have : (i : ℝ) ≤ (n : ℝ) := by linarith
              exact_mod_cast this
            rw [Nat.cast_sub hin]
            linarith
          have hin : i ≤ n := by
            have : (i : ℝ) ≤ (n : ℝ) := by linarith
            exact_mod_cast this
          omega
        have h6 : n < ⌈x⌉₊ + i + 1 := by
          have h7 : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
          have : (n : ℝ) < ((⌈x⌉₊ + i + 1 : ℕ) : ℝ) := by
            push_cast
            linarith
          exact_mod_cast this
        omega
    have hcard : (N.filter (fun n => j n = i)).card ≤ 2 :=
      le_trans (Finset.card_le_card hfib) (le_trans (Finset.card_insert_le _ _) (by simp))
    have h3 : ∑ n ∈ N.filter (fun n => j n = i), v (j n)
        = ((N.filter (fun n => j n = i)).card : ℝ) * v i := by
      rw [Finset.sum_congr rfl fun n hn => by rw [(Finset.mem_filter.1 hn).2],
        Finset.sum_const, nsmul_eq_mul]
    rw [h3]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hv0 i)
  have h3 : ∑ i ∈ Finset.range (J + 1), v i ≤ 1 + 2 * x / T * (1 + Real.log x) := by
    rw [Finset.sum_range_succ', show v 0 = 1 by simp [hv], add_comm]
    refine add_le_add_left ?_ 1
    have e : ∀ i ∈ Finset.range J, v (i + 1) = 2 * x / T * ((i + 1 : ℕ) : ℝ)⁻¹ := by
      intro i _
      simp only [hv, if_neg (Nat.succ_ne_zero i)]
      rw [← div_eq_mul_inv, div_div]
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h4 : ∑ i ∈ Finset.range J, ((i + 1 : ℕ) : ℝ)⁻¹ = (harmonic J : ℝ) := by
      unfold harmonic
      push_cast
      rfl
    rw [h4]
    refine le_trans (harmonic_le_one_add_log J) (add_le_add_left ?_ 1)
    have hJ1 : 1 ≤ J := Nat.le_floor (by push_cast; linarith)
    refine Real.log_le_log (by exact_mod_cast hJ1) ?_
    exact le_trans (Nat.floor_le (by linarith)) (by linarith)
  refine le_trans h1 (le_trans h2 ?_)
  rw [← Finset.mul_sum]
  refine le_trans (mul_le_mul_of_nonneg_left h3 two_pos.le) ?_
  have hxT : 1 ≤ x / T := by
    rw [le_div_iff₀ hT0]
    linarith
  have e : 6 * x * Real.log x / T = x / T * (6 * Real.log x) := by ring
  have e2 : 2 * (1 + 2 * x / T * (1 + Real.log x))
      = 2 + x / T * (4 * (1 + Real.log x)) := by ring
  rw [e, e2]
  nlinarith [mul_le_mul_of_nonneg_right hxT (show 0 ≤ 2 * Real.log x - 4 by linarith)]

/-! ### Lemma 2.5 -/

private lemma norm_intervalIntegral_le_of {F : ℝ → ℂ} {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : Continuous g) (h : ∀ t ∈ Set.Icc a b, ‖F t‖ ≤ g t) :
    ‖∫ t in a..b, F t‖ ≤ ∫ t in a..b, g t := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  refine MeasureTheory.norm_integral_le_of_norm_le hg.integrableOn_Ioc ?_
  exact (ae_restrict_mem measurableSet_Ioc).mono fun t ht => h t (Set.Ioc_subset_Icc_self ht)

private lemma continuous_ghsS_line {y : ℝ} {f : ℕ → ℂ} (hb : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1)
    {c : ℝ} (hc : 0 < c) :
    Continuous fun t : ℝ => ghsS y f ((c : ℂ) + (t : ℂ) * Complex.I) := by
  unfold ghsS
  refine continuous_finset_prod _ fun p hp => ?_
  have hpp : p.Prime := (Finset.mem_filter.1 hp).2
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hpp.ne_zero
  refine Continuous.inv₀ ?_ fun t => ?_
  · refine continuous_const.sub (continuous_const.mul ?_)
    exact Continuous.const_cpow (by fun_prop) (Or.inl hp0)
  · have h := norm_ghsFactor_lt_one hb hpp (s := (c : ℂ) + (t : ℂ) * Complex.I) (by simpa using hc)
    intro h0
    rw [← sub_eq_zero.1 h0, norm_one] at h
    exact lt_irrefl 1 h

private lemma continuous_lambdaSum_line (y x : ℝ) (f : ℕ → ℂ) (w : ℂ) :
    Continuous fun t : ℝ => ghsLambdaSum y x f (w + (t : ℂ) * Complex.I) := by
  unfold ghsLambdaSum
  refine continuous_finset_sum _ fun m hm => continuous_const.mul ?_
  have hm0 : (m : ℂ) ≠ 0 := by
    rw [Finset.mem_filter, Finset.mem_Icc] at hm
    exact Nat.cast_ne_zero.2 (by omega)
  exact Continuous.const_cpow (by fun_prop) (Or.inl hm0)

private lemma continuous_Vf_line {y x : ℝ} {f : ℕ → ℂ} (hf : IsCompletelyMultiplicative f)
    (hb : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) (α β : ℝ) {c : ℝ} (hc : 0 < c) (h1 : 1 < c + α + β) :
    Continuous fun t : ℝ => Vf y x f α β ((c : ℂ) + (t : ℂ) * Complex.I) := by
  unfold Vf
  have e1 : ∀ t : ℝ, (c : ℂ) + (t : ℂ) * Complex.I + (α : ℂ)
      = ((c : ℂ) + (α : ℂ)) + (t : ℂ) * Complex.I := fun t => by ring
  have e2 : ∀ t : ℝ, (c : ℂ) + (t : ℂ) * Complex.I + (α : ℂ) + (β : ℂ)
      = ((c : ℂ) + (α : ℂ) + (β : ℂ)) + (t : ℂ) * Complex.I := fun t => by ring
  simp only [e2]
  simp only [e1]
  refine (continuous_ghsS_line hb hc).mul
    ((continuous_lambdaSum_line y x f ((c : ℂ) + (α : ℂ))).mul
    ((continuous_lambdaSum_line y x f ((c : ℂ) + (α : ℂ) + (β : ℂ))).mul ?_))
  refine continuous_iff_continuousAt.2 fun t => ?_
  have hre : 1 < (((c : ℂ) + (α : ℂ) + (β : ℂ)) + (t : ℂ) * Complex.I).re := by
    simpa using h1
  exact ContinuousAt.comp (g := ghsL y f)
    (f := fun t : ℝ => ((c : ℂ) + (α : ℂ) + (β : ℂ)) + (t : ℂ) * Complex.I)
    (ghsL_hasDerivAt hf hb hre).continuousAt (by fun_prop)

/-- The line integrand with `x ^ w` written as `exp (w * u)`. -/
private def Fi (y x : ℝ) (f : ℕ → ℂ) (α β c u t : ℝ) : ℂ :=
  Vf y x f α β ((c : ℂ) + (t : ℂ) * Complex.I) *
    Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ)) /
    ((c : ℂ) + (t : ℂ) * Complex.I) * Complex.I

set_option maxHeartbeats 4000000 in
/-- GHS Lemma 2.5. -/
theorem ghsLemma25 : GHSLemma25Statement := by
  obtain ⟨Cψ, hCψ, hψ⟩ := Selberg.chebyshev_psi_linear_bound
  obtain ⟨CQ, hCQ, hQ⟩ := ghsQuantitativePerron
  obtain ⟨KS, KR, hKS, hKR, hE⟩ := euler_bounds
  set KM := 4 * Cψ with hKM
  set K0 := KS * KM ^ 2 * KR with hK0
  have hKM0 : 0 < KM := by positivity
  have hK00 : 0 < K0 := by positivity
  refine ⟨2 * CQ * (32 * Real.pi * K0 * Real.exp 1 + 96), by positivity,
    fun y x T U f hy hyx hT hTx hTU hf hb => ?_⟩
  have hy0 : 0 < y := by linarith
  have hx100 : 100 ≤ x := by nlinarith
  have hx0 : 0 < x := by linarith
  have hT0 : 0 < T := by linarith
  have hU0 : 0 < U := by linarith
  have hTlex : T ≤ x := by
    refine le_trans hTx ?_
    conv_rhs => rw [← Real.rpow_one x]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  set L := Real.log x with hL
  have hL4 : 4 ≤ L := four_le_log hx100
  have hL0 : 0 < L := by linarith
  have hly : 16 / 7 ≤ Real.log y := by
    have h10 : (16 : ℝ) / 7 ≤ Real.log 10 := by
      have h : (16 : ℝ) ≤ Real.log (10 ^ 7) := by
        rw [Real.le_log_iff_exp_le (by norm_num)]
        have h1 := Real.exp_one_lt_d9
        have e : Real.exp 16 = Real.exp 1 ^ 16 := by
          rw [← Real.exp_nat_mul]
          norm_num
        rw [e]
        refine le_trans (pow_le_pow_left₀ (Real.exp_pos 1).le h1.le 16) ?_
        norm_num
      rw [Real.log_pow] at h
      push_cast at h
      linarith
    exact le_trans h10 (Real.log_le_log (by norm_num) hy)
  have hly0 : 0 < Real.log y := by linarith
  set η := 1 / Real.log y with hη
  have hη0 : 0 < η := by positivity
  have hη7 : η ≤ 7 / 16 := by
    rw [hη, div_le_iff₀ hly0]
    linarith
  have h2η : 2 / Real.log y = 2 * η := by
    rw [hη]
    ring
  set c0 := 1 + 1 / L with hc0
  have h1L : 1 / L ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hL4
  have h1L0 : 0 < 1 / L := by positivity
  set N := (Finset.range (⌊2 * x⌋₊ + 1)).filter
    (fun n : ℕ => x / 2 < (n : ℝ) ∧ (n : ℝ) < 3 * x / 2) with hNdef
  have hNmem : ∀ n ∈ N, x / 2 < (n : ℝ) ∧ (n : ℝ) < 3 * x / 2 := fun n hn =>
    (Finset.mem_filter.1 hn).2
  set u : ℕ → ℝ := fun n => if (n : ℝ) = x then 1 else min 1 (1 / (T * |Real.log (x / n)|)) with hu
  have hu0 : ∀ n, 0 ≤ u n := by
    intro n
    simp only [hu]
    split_ifs
    · exact zero_le_one
    · exact le_min zero_le_one (by positivity)
  set Mn : ℕ → ℕ := fun n => n / ghsSmoothPart y n with hMn
  have hMn0 : ∀ n ∈ N, Mn n ≠ 0 := by
    intro n hn
    have h := (hNmem n hn).1
    have hn0 : n ≠ 0 := by
      intro h0
      rw [h0, Nat.cast_zero] at h
      linarith
    exact (yRough_ghsSmoothPart_div y hn0).1
  -- the line integral for fixed `(α, β)`
  set Q : ℝ → ℝ → ℂ := fun α β =>
    (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
      ((∫ t in (-U)..U, Fi y x f α β (c0 - α - β / 2) L t) -
        ∫ t in (-T)..T, Fi y x f α β (c0 - α - β / 2) L t) with hQdef
  set g : ℝ → ℝ := fun α =>
    2 * CQ * (16 / T * (K0 * Real.exp 1 * x * L * (2 * Real.pi * L)) * Real.exp (-(L * α))
      + 16 * ∑ n ∈ N, u n * (Real.log (Mn n) * Real.exp (-(Real.log (Mn n) * α)))) with hg
  have hrange : ∀ α ∈ Set.Icc 0 η, ∀ β ∈ Set.Icc 0 (2 * η),
      1 / 8 ≤ c0 - α - β / 2 ∧ 1 - 2 / Real.log y ≤ c0 - α - β / 2 ∧ c0 - α - β / 2 ≤ 2 := by
    intro α hα β hβ
    obtain ⟨a1, a2⟩ := hα
    obtain ⟨b1, b2⟩ := hβ
    rw [h2η]
    refine ⟨by linarith, by linarith, by linarith⟩
  have hFcont : ∀ α ∈ Set.Icc 0 η, ∀ β ∈ Set.Icc 0 (2 * η),
      Continuous (Function.uncurry fun (v : ℝ) (t : ℝ) =>
        Fi y x f α β (c0 - α - β / 2) v t) := by
    intro α hα β hβ
    have hc := (hrange α hα β hβ).1
    have hc0' : 0 < c0 - α - β / 2 := by linarith
    have h1 : 1 < c0 - α - β / 2 + α + β := by
      have := hβ.1
      linarith
    have hne : ∀ t : ℝ, ((c0 - α - β / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I ≠ 0 := by
      intro t h
      have := congrArg Complex.re h
      simp at this
      linarith
    have hV := (continuous_Vf_line (y := y) (x := x) hf hb α β hc0' h1).comp
      (continuous_snd : Continuous fun p : ℝ × ℝ => p.2)
    have hw : Continuous fun p : ℝ × ℝ =>
        ((c0 - α - β / 2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I := by fun_prop
    have hexp : Continuous fun p : ℝ × ℝ => Complex.exp
        ((((c0 - α - β / 2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I) * (p.1 : ℂ)) :=
      Complex.continuous_exp.comp (hw.mul (Complex.continuous_ofReal.comp continuous_fst))
    exact ((hV.mul hexp).div hw fun p => hne p.2).mul continuous_const
  have hQg : ∀ α ∈ Set.Icc 0 η, ‖∫ β in (0 : ℝ)..(2 * η), Q α β‖ ≤ g α := by
    intro α hα
    set h : ℝ → ℝ := fun β => 2 * CQ * (16 / T * (K0 * Real.exp 1 * x * L * Real.exp (-(L * α)) *
        (2 * L ^ 2 / (1 + (β * L / 2) ^ 2))) + 16 * ∑ n ∈ N, u n * maj y x α β n) with hh
    have hden : ∀ β : ℝ, (1 : ℝ) + (β * L / 2) ^ 2 ≠ 0 := by
      intro β
      positivity
    have hcauchy : Continuous fun β : ℝ => 2 * L ^ 2 / (1 + (β * L / 2) ^ 2) :=
      continuous_const.div (by fun_prop) hden
    have hsumc : Continuous fun β : ℝ => ∑ n ∈ N, u n * maj y x α β n :=
      continuous_finset_sum _ fun n _ => continuous_const.mul (continuous_maj y x α n)
    have hhc : Continuous h := by
      simp only [hh]
      exact continuous_const.mul ((continuous_const.mul (continuous_const.mul hcauchy)).add
        (continuous_const.mul hsumc))
    have hQh : ∀ β ∈ Set.Icc 0 (2 * η), ‖Q α β‖ ≤ h β := by
      intro β hβ
      obtain ⟨hc8, hcl, hc2⟩ := hrange α hα β hβ
      obtain ⟨c, hc⟩ : ∃ c : ℝ, c = c0 - α - β / 2 := ⟨_, rfl⟩
      rw [← hc] at hc8 hcl hc2
      have hcpos : 0 < c := by linarith
      have hα0 := hα.1
      have hβ0 := hβ.1
      have h1 : 1 < c + (α + β) := by linarith
      have h1' : 1 < c + α + β := by linarith
      obtain ⟨a, ha⟩ : ∃ a : ℕ → ℂ, a = coefa y x f α β := ⟨_, rfl⟩
      obtain ⟨B, hB⟩ : ∃ B : ℝ,
          B = SS y c * (Ms y x (c + α) * (Ms y x (c + (α + β)) * RR y (c + (α + β)))) := ⟨_, rfl⟩
      have hmajB := hasSum_maj y x α β hcpos h1
      rw [← hB] at hmajB
      have hB0 : 0 ≤ B := hmajB.nonneg fun n =>
        mul_nonneg (maj_nonneg y x α β n) (by positivity)
      have hnorm : ∀ n, ‖a n‖ ≤ maj y x α β n := fun n => by
        rw [ha]
        exact norm_coefa_le hf hb α β n
      have hsumm : Summable (fun n : ℕ => ‖a n‖ * (n : ℝ) ^ (-c)) :=
        Summable.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (by positivity))
          (fun n => mul_le_mul_of_nonneg_right (hnorm n) (by positivity)) hmajB.summable
      -- bound for the size of `x ^ c * B`
      have hxB : x ^ c * B ≤ K0 * Real.exp 1 * x * L * Real.exp (-(L * α)) *
          (2 * L ^ 2 / (1 + (β * L / 2) ^ 2)) := by
        have hβ2 : |β / 2| ≤ 1 := by
          rw [abs_of_nonneg (by linarith)]
          linarith [hβ.2]
        have hXy : y ≤ x / y := by
          rw [le_div_iff₀ hy0, ← sq]
          exact hyx
        have h1y : (1 : ℝ) ≤ y := le_trans (by norm_num) hy
        have hX1 : 1 ≤ x / y := le_trans h1y hXy
        have hXx : x / y ≤ x := div_le_self hx0.le h1y
        have hFs : ∀ m ∈ Fs y x, 1 ≤ m ∧ (m : ℝ) ≤ x / y := by
          intro m hm
          unfold Fs at hm
          rw [Finset.mem_filter, Finset.mem_Icc] at hm
          exact ⟨hm.1.1, hm.2.2.le⟩
        set D := max 1 (β / 2 * L) with hD
        have hD0 : 0 < D := lt_of_lt_of_le one_pos (le_max_left _ _)
        have hMs : ∀ (σ lam : ℝ), |lam| = β / 2 → 1 - lam ≤ σ →
            Ms y x σ ≤ KM * (x / y) ^ (max lam 0) * (L / D) := by
          intro σ lam hlam hσ
          have h := sum_vonMangoldt_rpow_le hCψ hψ (x := x) (X := x / y) (lam := lam)
            (by rw [← hL]; exact hL4) hx0 hX1 hXx (by rw [hlam]; linarith [hβ.2]) (Fs y x) hFs
          rw [← hL, hlam, ← hD, ← hKM] at h
          refine le_trans ?_ h
          unfold Ms
          refine Finset.sum_le_sum fun m hm => ?_
          have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (hFs m hm).1
          exact mul_le_mul (lt1_le y x m)
            (Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)) (by positivity)
            ArithmeticFunction.vonMangoldt_nonneg
        have hM1 : Ms y x (c + α) ≤ KM * (x / y) ^ (β / 2) * (L / D) := by
          have h := hMs (c + α) (β / 2) (abs_of_nonneg (by linarith)) (by linarith)
          rwa [max_eq_left (by linarith : 0 ≤ β / 2)] at h
        have hM2 : Ms y x (c + (α + β)) ≤ KM * (L / D) := by
          have h := hMs (c + (α + β)) (-(β / 2))
            (by rw [abs_neg, abs_of_nonneg (by linarith)]) (by linarith)
          rwa [max_eq_right (by linarith : -(β / 2) ≤ 0), Real.rpow_zero, mul_one] at h
        obtain ⟨hSS, hRR⟩ := hE y x hy hyx
        have hS := hSS c hc8 hcl
        have hR : RR y (c + (α + β)) ≤ KR * L / Real.log y := by
          refine le_trans ?_ hRR
          rw [← hL, ← hc0]
          have hs0 := summable_R1 y (σ := c0) (by rw [hc0]; linarith only [h1L0])
          have hs1 := summable_R1 y (σ := c + (α + β)) h1
          refine tsum_le_tsum (fun n => ?_) hs1 hs0
          by_cases hn : n = 0
          · subst hn
            simp [R1_zero]
          have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hn1 (by rw [hc0]; rw [hc0] at hc; linarith only [hc, hα0, hβ0])) (R1_nonneg y 0 n)
        have hMs0 : ∀ σ, 0 ≤ Ms y x σ := fun σ =>
          Finset.sum_nonneg fun m _ => mul_nonneg (lt1_nonneg y x m) (by positivity)
        have hRR0 : ∀ σ, 0 ≤ RR y σ := fun σ =>
          tsum_nonneg fun n => mul_nonneg (R1_nonneg y 0 n) (by positivity)
        have hLD : 0 ≤ L / D := div_nonneg hL0.le hD0.le
        have hBle : B ≤ (KS * Real.log y) * ((KM * (x / y) ^ (β / 2) * (L / D)) *
            ((KM * (L / D)) * (KR * L / Real.log y))) := by
          rw [hB]
          refine mul_le_mul hS ?_ ?_ (mul_nonneg hKS.le hly0.le)
          · refine mul_le_mul hM1 ?_ (mul_nonneg (hMs0 _) (hRR0 _)) ?_
            · exact mul_le_mul hM2 hR (hRR0 _) (mul_nonneg hKM0.le hLD)
            · exact mul_nonneg (mul_nonneg hKM0.le
                (Real.rpow_nonneg (by linarith : 0 ≤ x / y) _)) hLD
          · exact mul_nonneg (hMs0 _) (mul_nonneg (hMs0 _) (hRR0 _))
        have hBle' : B ≤ K0 * L * (x / y) ^ (β / 2) * (L / D) ^ 2 := by
          refine le_trans hBle (le_of_eq ?_)
          rw [hK0]
          have : Real.log y ≠ 0 := hly0.ne'
          field_simp
          ring
        have hpow : x ^ c * (x / y) ^ (β / 2) ≤ Real.exp 1 * x * Real.exp (-(L * α)) := by
          have h2 : (x / y) ^ (β / 2) ≤ x ^ (β / 2) :=
            Real.rpow_le_rpow (by linarith) hXx (by linarith)
          refine le_trans (mul_le_mul_of_nonneg_left h2 (by positivity)) (le_of_eq ?_)
          rw [← Real.rpow_add hx0, Real.rpow_def_of_pos hx0, ← hL]
          have e : L * (c + β / 2) = 1 + L + -(L * α) := by
            rw [hc, hc0]
            field_simp
            ring
          rw [e, Real.exp_add, Real.exp_add, hL, Real.exp_log hx0]
        have hDsq : (L / D) ^ 2 ≤ 2 * L ^ 2 / (1 + (β * L / 2) ^ 2) := by
          rw [div_pow, div_le_div_iff₀ (pow_pos hD0 2) (by positivity)]
          have h1D : (1 : ℝ) ≤ D := le_max_left _ _
          have h2D : β * L / 2 ≤ D := by
            refine le_trans (le_of_eq (by ring)) (le_max_right _ _)
          have h3D : 0 ≤ β * L / 2 := by
            have := mul_nonneg hβ0 hL0.le
            linarith
          have h4 : (β * L / 2) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ h3D h2D 2
          have h5 : (1 : ℝ) ≤ D ^ 2 := one_le_pow₀ h1D
          have h6 : 1 + (β * L / 2) ^ 2 ≤ 2 * D ^ 2 := by linarith
          exact le_trans (mul_le_mul_of_nonneg_left h6 (sq_nonneg L)) (le_of_eq (by ring))
        refine le_trans (mul_le_mul_of_nonneg_left hBle' (by positivity)) ?_
        have e : x ^ c * (K0 * L * (x / y) ^ (β / 2) * (L / D) ^ 2)
            = K0 * L * (x ^ c * (x / y) ^ (β / 2)) * (L / D) ^ 2 := by ring
        have e' : K0 * Real.exp 1 * x * L * Real.exp (-(L * α)) *
            (2 * L ^ 2 / (1 + (β * L / 2) ^ 2))
            = K0 * L * (Real.exp 1 * x * Real.exp (-(L * α))) *
              (2 * L ^ 2 / (1 + (β * L / 2) ^ 2)) := by ring
        rw [e, e']
        exact mul_le_mul (mul_le_mul_of_nonneg_left hpow (mul_nonneg hK00.le hL0.le)) hDsq
          (sq_nonneg _) (mul_nonneg (mul_nonneg hK00.le hL0.le) (by positivity))
      obtain ⟨H, hH⟩ : ∃ H : ℝ, H = K0 * Real.exp 1 * x * L * Real.exp (-(L * α)) *
        (2 * L ^ 2 / (1 + (β * L / 2) ^ 2)) := ⟨_, rfl⟩
      rw [← hH] at hxB
      obtain ⟨Gf, hGf⟩ : ∃ Gf : ℝ → ℝ, Gf = fun x' => 2 * CQ * (16 / T * H + 16 * ∑ n ∈ N,
          maj y x α β n *
            (if (n : ℝ) = x then 1 else min 1 (1 / (T * |Real.log (x' / n)|)))) := ⟨_, rfl⟩
      obtain ⟨Qf, hQf⟩ : ∃ Qf : ℝ → ℂ, Qf = fun v => (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
          ((∫ t in (-U)..U, Fi y x f α β c v t) - ∫ t in (-T)..T, Fi y x f α β c v t) :=
        ⟨_, rfl⟩
      have hQfc : Continuous Qf := by
        have hc' := hFcont α hα β hβ
        rw [← hc] at hc'
        rw [hQf]
        exact continuous_const.mul
          ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc' _ _).sub
            (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc' _ _))
      have hfloor : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
      have hev : ∀ᶠ x' in 𝓝[>] x, ‖Qf (Real.log x')‖ ≤ Gf x' := by
        have hI : Set.Ioo x (min ((⌊x⌋₊ : ℝ) + 1) (x + 1)) ∈ 𝓝[>] x :=
          Ioo_mem_nhdsGT (lt_min hfloor (by linarith))
        refine Filter.mem_of_superset hI fun x' hx' => ?_
        obtain ⟨hx'1, hx'2⟩ := hx'
        show ‖Qf (Real.log x')‖ ≤ Gf x'
        have hx'f : x' < (⌊x⌋₊ : ℝ) + 1 := lt_of_lt_of_le hx'2 (min_le_left _ _)
        have hx'x : x' < x + 1 := lt_of_lt_of_le hx'2 (min_le_right _ _)
        have hx'0 : 0 < x' := by linarith
        have hx'n : ∀ n : ℕ, (n : ℝ) ≠ x' := by
          intro n hn
          have h1 : (⌊x⌋₊ : ℝ) < n := by
            rw [hn]
            exact lt_of_le_of_lt (Nat.floor_le hx0.le) hx'1
          have h2 : (n : ℝ) < (⌊x⌋₊ : ℝ) + 1 := by
            rw [hn]
            exact hx'f
          have h3 : ⌊x⌋₊ < n := by exact_mod_cast h1
          have h4 : n < ⌊x⌋₊ + 1 := by exact_mod_cast h2
          omega
        have hPerron := (hQ a c x' hcpos (by linarith) hx'n hsumm).1
        obtain ⟨Sx, hSx⟩ : ∃ Sx : ℂ, Sx = ∑ n ∈ Finset.Icc 1 ⌊x'⌋₊, a n := ⟨_, rfl⟩
        rw [← hSx] at hPerron
        obtain ⟨PV, hPV⟩ : ∃ PV : ℝ → ℂ, PV = fun V => (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
          ∫ t in (-V)..V, Fi y x f α β c (Real.log x') t := ⟨_, rfl⟩
        have hPVeq : ∀ V : ℝ, (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
            (∫ t in (-V)..V, ghsDirSeries a ((c : ℂ) + (t : ℂ) * Complex.I) *
              (x' : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) / ((c : ℂ) + (t : ℂ) * Complex.I) *
              Complex.I) = PV V := by
          intro V
          simp only [hPV]
          congr 1
          refine intervalIntegral.integral_congr fun t _ => ?_
          have hD : ghsDirSeries a ((c : ℂ) + (t : ℂ) * Complex.I)
              = Vf y x f α β ((c : ℂ) + (t : ℂ) * Complex.I) := by
            unfold ghsDirSeries
            rw [ha]
            exact (coefa_hasSum hf hb α β (w := (c : ℂ) + (t : ℂ) * Complex.I)
              (by simpa using hcpos) (by simpa using h1')).tsum_eq
          have hpw : (x' : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)
              = Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) * (Real.log x' : ℂ)) := by
            rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx'0.ne'),
              Complex.ofReal_log hx'0.le, mul_comm]
          unfold Fi
          rw [hD, hpw]
        obtain ⟨E, hEdef⟩ : ∃ E : ℝ → ℕ → ℝ, E = fun (V : ℝ) (n : ℕ) =>
          ‖a n‖ * (x' / n) ^ c * min 1 (1 / (V * |Real.log (x' / n)|)) := ⟨_, rfl⟩
        obtain ⟨w', hw'⟩ : ∃ w' : ℕ → ℝ, w' = fun n : ℕ => min 1 (1 / (T * |Real.log (x' / n)|)) :=
          ⟨_, rfl⟩
        obtain ⟨G1, hG1⟩ : ∃ G1 : ℕ → ℝ, G1 = fun n : ℕ => 4 / T * x' ^ c *
            (maj y x α β n * (n : ℝ) ^ (-c))
          + (if n ∈ N then 16 * (maj y x α β n * w' n) else 0) := ⟨_, rfl⟩
        have hG1sum : HasSum G1 (4 / T * x' ^ c * B + ∑ n ∈ N, 16 * (maj y x α β n * w' n)) := by
          rw [hG1]
          refine (hmajB.mul_left _).add ?_
          have h : HasSum (fun n => if n ∈ N then 16 * (maj y x α β n * w' n) else 0)
              (∑ n ∈ N, if n ∈ N then 16 * (maj y x α β n * w' n) else 0) :=
            hasSum_sum_of_ne_finset_zero fun n hn => if_neg hn
          rwa [Finset.sum_ite_mem, Finset.inter_self] at h
        have hEG : ∀ V : ℝ, T ≤ V → ∀ n, E V n ≤ G1 n := by
          intro V hTV n
          have hw'0 : 0 ≤ w' n := by
            rw [hw']
            exact le_min zero_le_one (by positivity)
          have hV0 : 0 < V := lt_of_lt_of_le hT0 hTV
          have hfirst : 0 ≤ 4 / T * x' ^ c * (maj y x α β n * (n : ℝ) ^ (-c)) :=
            mul_nonneg (mul_nonneg (by positivity) (by positivity))
              (mul_nonneg (maj_nonneg y x α β n) (by positivity))
          have hsecond : 0 ≤ (if n ∈ N then 16 * (maj y x α β n * w' n) else 0) := by
            split_ifs
            · exact mul_nonneg (by norm_num) (mul_nonneg (maj_nonneg y x α β n) hw'0)
            · exact le_rfl
          by_cases hn0 : n = 0
          · have ha0 : a n = 0 := by
              rw [hn0, ha]
              unfold coefa
              rw [LSeries_convolution_apply]
              simp
            simp only [hEdef, hG1, ha0, norm_zero, zero_mul]
            exact add_nonneg hfirst hsecond
          have hnr : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
          have hmin : min 1 (1 / (V * |Real.log (x' / n)|)) ≤ w' n := by
            simp only [hw']
            by_cases hl : |Real.log (x' / n)| = 0
            · rw [hl, mul_zero, mul_zero]
            have hl0 : 0 < |Real.log (x' / n)| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hl)
            exact min_le_min le_rfl (one_div_le_one_div_of_le (mul_pos hT0 hl0)
              (mul_le_mul_of_nonneg_right hTV hl0.le))
          have hmin0 : 0 ≤ min 1 (1 / (V * |Real.log (x' / n)|)) :=
            le_min zero_le_one (by positivity)
          by_cases hnN : n ∈ N
          · have hlo := (hNmem n hnN).1
            have hratio : x' / n ≤ 4 := by
              rw [div_le_iff₀ hnr]
              linarith
            have hpow : (x' / n) ^ c ≤ 16 := by
              refine le_trans (Real.rpow_le_rpow (by positivity) hratio hcpos.le) ?_
              refine le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hc2) (le_of_eq ?_)
              rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
              norm_num
            have h : E V n ≤ 16 * (maj y x α β n * w' n) := by
              simp only [hEdef]
              have h := mul_le_mul (mul_le_mul (hnorm n) hpow (by positivity)
                (maj_nonneg y x α β n)) hmin hmin0
                (mul_nonneg (maj_nonneg y x α β n) (by norm_num))
              exact le_trans h (le_of_eq (by ring))
            simp only [hG1, if_pos hnN]
            linarith
          · have hcases : (n : ℝ) ≤ x / 2 ∨ 3 * x / 2 ≤ (n : ℝ) := by
              by_contra hcon
              push_neg at hcon
              refine hnN (Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, hcon.1, hcon.2⟩)
              exact Nat.lt_succ_of_le (Nat.le_floor (by linarith [hcon.2]))
            have hlog : 1 / 4 ≤ |Real.log (x' / n)| := by
              rcases hcases with h | h
              · have h2 : 2 ≤ x' / n := by
                  rw [le_div_iff₀ hnr]
                  linarith
                have h3 := Real.log_le_log two_pos h2
                have h4 := Real.log_two_gt_d9
                exact le_trans (by linarith) (le_abs_self _)
              · have h2 : x' / n ≤ 3 / 4 := by
                  rw [div_le_iff₀ hnr]
                  linarith
                have h3 := Real.log_le_sub_one_of_pos (div_pos hx'0 hnr)
                exact le_trans (by linarith) (neg_le_abs _)
            have hmin4 : min 1 (1 / (V * |Real.log (x' / n)|)) ≤ 4 / T := by
              refine le_trans (min_le_right _ _) ?_
              have h1 : T / 4 ≤ V * |Real.log (x' / n)| := by
                have := mul_le_mul hTV hlog (by norm_num) hV0.le
                linarith
              refine le_trans (one_div_le_one_div_of_le (by positivity) h1) (le_of_eq ?_)
              rw [one_div_div]
            have hsplit : (x' / n) ^ c = x' ^ c * (n : ℝ) ^ (-c) := by
              rw [Real.div_rpow hx'0.le hnr.le, Real.rpow_neg hnr.le, div_eq_mul_inv]
            have h : E V n ≤ 4 / T * x' ^ c * (maj y x α β n * (n : ℝ) ^ (-c)) := by
              simp only [hEdef]
              rw [hsplit]
              have h := mul_le_mul (mul_le_mul_of_nonneg_right (hnorm n)
                (show 0 ≤ x' ^ c * (n : ℝ) ^ (-c) by positivity)) hmin4 hmin0
                (mul_nonneg (maj_nonneg y x α β n) (by positivity))
              exact le_trans h (le_of_eq (by ring))
            simp only [hG1, if_neg hnN, add_zero]
            exact h
        have hEsum : ∀ V : ℝ, T ≤ V → ∑' n, E V n
            ≤ 4 / T * x' ^ c * B + ∑ n ∈ N, 16 * (maj y x α β n * w' n) := by
          intro V hTV
          have hV0 : 0 < V := lt_of_lt_of_le hT0 hTV
          have hE0 : ∀ n, 0 ≤ E V n := fun n => by
            rw [hEdef]
            exact mul_nonneg (mul_nonneg (norm_nonneg _) (by positivity))
              (le_min zero_le_one (by positivity))
          have hs : Summable (E V) :=
            Summable.of_nonneg_of_le hE0 (hEG V hTV) hG1sum.summable
          exact hasSum_le (hEG V hTV) hs.hasSum hG1sum
        have hx'c : x' ^ c ≤ 4 * x ^ c := by
          have h1 : x' ^ c ≤ (2 * x) ^ c :=
            Real.rpow_le_rpow hx'0.le (by linarith) hcpos.le
          have h2 : (2 : ℝ) ^ c ≤ 4 := by
            refine le_trans (Real.rpow_le_rpow_of_exponent_le one_le_two hc2) (le_of_eq ?_)
            rw [show (2 : ℝ) ^ (2 : ℝ) = (2 : ℝ) ^ ((2 : ℕ) : ℝ) by norm_num,
              Real.rpow_natCast]
            norm_num
          rw [Real.mul_rpow two_pos.le hx0.le] at h1
          exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (by positivity))
        have hbound : ∀ V : ℝ, T ≤ V → ‖PV V - Sx‖
            ≤ CQ * (16 / T * H + 16 * ∑ n ∈ N, maj y x α β n * w' n) := by
          intro V hTV
          have h := hPerron V (lt_of_lt_of_le hT0 hTV)
          rw [hPVeq V] at h
          have h2 := hEsum V hTV
          simp only [hEdef] at h2
          refine le_trans h (mul_le_mul_of_nonneg_left (le_trans h2 ?_) hCQ.le)
          rw [← Finset.mul_sum]
          refine add_le_add_right ?_ _
          have h1 : x' ^ c * B ≤ 4 * H := by
            refine le_trans (mul_le_mul_of_nonneg_right hx'c hB0) ?_
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left hxB (by norm_num)
          have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 / T by positivity)
          rw [mul_assoc]
          exact le_trans h2 (le_of_eq (by ring))
        have hQPV : Qf (Real.log x') = PV U - PV T := by
          simp only [hQf, hPV]
          ring
        have hdiff : ‖PV U - PV T‖
            ≤ 2 * CQ * (16 / T * H + 16 * ∑ n ∈ N, maj y x α β n * w' n) := by
          have h1 := hbound U hTU
          have h2 := hbound T le_rfl
          have e : PV U - PV T = (PV U - Sx) - (PV T - Sx) := by ring
          rw [e]
          refine le_trans (norm_sub_le _ _) ?_
          linarith
        rw [hQPV]
        refine le_trans hdiff ?_
        simp only [hGf]
        refine mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left ?_ (maj_nonneg y x α β n))
          (by norm_num)) _) (mul_nonneg two_pos.le hCQ.le)
        simp only [hw']
        split_ifs
        · exact min_le_left _ _
        · exact le_rfl
      have hlimQ : Tendsto (fun x' => ‖Qf (Real.log x')‖) (𝓝[>] x) (𝓝 ‖Qf L‖) := by
        have h1 : ContinuousAt (fun x' => ‖Qf (Real.log x')‖) x :=
          (hQfc.continuousAt.comp (Real.continuousAt_log hx0.ne')).norm
        have h2 := h1.tendsto
        rw [← hL] at h2
        exact h2.mono_left nhdsWithin_le_nhds
      have hlimG : Tendsto Gf (𝓝[>] x) (𝓝 (Gf x)) := by
        have h1 : ContinuousAt Gf x := by
          simp only [hGf]
          refine continuousAt_const.mul (continuousAt_const.add (continuousAt_const.mul ?_))
          refine tendsto_finset_sum _ fun n hn => ?_
          refine continuousAt_const.mul ?_
          by_cases hnx : (n : ℝ) = x
          · simp only [if_pos hnx]
            exact continuousAt_const
          simp only [if_neg hnx]
          have hnr : (0 : ℝ) < n := by linarith [(hNmem n hn).1]
          have hr : x / (n : ℝ) ≠ 0 := (div_pos hx0 hnr).ne'
          have hl : Real.log (x / n) ≠ 0 := by
            refine Real.log_ne_zero_of_pos_of_ne_one (div_pos hx0 hnr) fun h => hnx ?_
            rw [div_eq_one_iff_eq hnr.ne'] at h
            exact h.symm
          have h2 : ContinuousAt (fun x' : ℝ => Real.log (x' / n)) x :=
            ContinuousAt.comp (g := Real.log) (f := fun x' : ℝ => x' / (n : ℝ))
              (Real.continuousAt_log hr) (continuousAt_id.div_const _)
          exact continuousAt_const.min (continuousAt_const.div
            (continuousAt_const.mul h2.abs) (mul_ne_zero hT0.ne' (abs_ne_zero.2 hl)))
        exact h1.tendsto.mono_left nhdsWithin_le_nhds
      have hlim : ‖Qf L‖ ≤ Gf x := le_of_tendsto_of_tendsto hlimQ hlimG hev
      have hQQ : Q α β = Qf L := by
        simp only [hQdef, hQf, ← hc]
      rw [hQQ]
      refine le_trans hlim (le_of_eq ?_)
      simp only [hGf, hh, ← hH]
      congr 2
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [mul_comm]
    refine le_trans (norm_intervalIntegral_le_of (by linarith) hhc hQh) ?_
    simp only [hh, hg]
    rw [intervalIntegral.integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg two_pos.le hCQ.le)
    have hi1 : IntervalIntegrable (fun β => 16 / T * (K0 * Real.exp 1 * x * L *
        Real.exp (-(L * α)) * (2 * L ^ 2 / (1 + (β * L / 2) ^ 2)))) volume 0 (2 * η) :=
      (continuous_const.mul (continuous_const.mul hcauchy)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun β => 16 * ∑ n ∈ N, u n * maj y x α β n) volume 0 (2 * η) :=
      (continuous_const.mul hsumc).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hi1 hi2]
    refine add_le_add ?_ ?_
    · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have harc : ∫ β in (0 : ℝ)..(2 * η), 2 * L ^ 2 / (1 + (β * L / 2) ^ 2)
          ≤ 2 * Real.pi * L := by
        have hd : ∀ β : ℝ, HasDerivAt (fun β => 4 * L * Real.arctan (β * L / 2))
            (2 * L ^ 2 / (1 + (β * L / 2) ^ 2)) β := by
          intro β
          have h := ((((hasDerivAt_id β).mul_const L).div_const 2).arctan).const_mul (4 * L)
          simp only [id_eq, one_mul] at h
          refine h.congr_deriv ?_
          field_simp
          ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun β _ => hd β)
          (hcauchy.intervalIntegrable _ _)]
        rw [zero_mul, zero_div, Real.arctan_zero, mul_zero, sub_zero]
        have h := (Real.arctan_lt_pi_div_two (2 * η * L / 2)).le
        refine le_trans (mul_le_mul_of_nonneg_left h (by linarith)) (le_of_eq (by ring))
      have hnn : 0 ≤ K0 * Real.exp 1 * x * L * Real.exp (-(L * α)) := by
        have := Real.exp_pos (-(L * α))
        positivity
      have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left harc hnn)
        (show 0 ≤ 16 / T by positivity)
      exact le_trans h (le_of_eq (by ring))
    · rw [intervalIntegral.integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [intervalIntegral.integral_finset_sum]
      · refine Finset.sum_le_sum fun n hn => ?_
        rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left (integral_maj_le y x α (by linarith) (hMn0 n hn)) (hu0 n)
      · intro n _
        exact (continuous_const.mul (continuous_maj y x α n)).intervalIntegrable _ _
  have hgc : Continuous g := by
    simp only [hg]
    refine continuous_const.mul ((continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)).add
      (continuous_const.mul (continuous_finset_sum _ fun n _ => continuous_const.mul
        (continuous_const.mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)))))
  have htail : ghsTail25 y x T U f
      = ∫ α in (0 : ℝ)..η, ∫ β in (0 : ℝ)..(2 * η), Q α β := by
    have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp [this, Complex.I_ne_zero]
    unfold ghsTail25
    rw [← intervalIntegral.integral_const_mul, ← hη, h2η]
    refine intervalIntegral.integral_congr fun α hα => ?_
    rw [Set.uIcc_of_le hη0.le] at hα
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun β hβ => ?_
    rw [Set.uIcc_of_le (by linarith)] at hβ
    have hc' := hFcont α hα β hβ
    have hFt : Continuous fun t : ℝ => Fi y x f α β (c0 - α - β / 2) L t :=
      Continuous.uncurry_left (f := fun (v : ℝ) (t : ℝ) => Fi y x f α β (c0 - α - β / 2) v t) L hc'
    have he : ∀ t : ℝ, ghsIntegrand25 y x f α β
        (((1 + 1 / Real.log x : ℝ) : ℂ) + (t : ℂ) * Complex.I) * Complex.I
        = Fi y x f α β (c0 - α - β / 2) L t := by
      intro t
      rw [← hL, ← hc0]
      set c := c0 - α - β / 2 with hc
      have e1 : (c0 : ℂ) + (t : ℂ) * Complex.I - (α : ℂ) - (β : ℂ) / 2
          = (c : ℂ) + (t : ℂ) * Complex.I := by
        rw [hc]
        push_cast
        ring
      have e2 : (c0 : ℂ) + (t : ℂ) * Complex.I + (β : ℂ) / 2
          = (c : ℂ) + (t : ℂ) * Complex.I + (α : ℂ) + (β : ℂ) := by
        rw [hc]
        push_cast
        ring
      have e3 : (c0 : ℂ) + (t : ℂ) * Complex.I - (β : ℂ) / 2
          = (c : ℂ) + (t : ℂ) * Complex.I + (α : ℂ) := by
        rw [hc]
        push_cast
        ring
      have hpw : (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)
          = Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) * (L : ℂ)) := by
        rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx0.ne'), hL,
          Complex.ofReal_log hx0.le, mul_comm]
      unfold ghsIntegrand25 Fi Vf
      rw [e1, e2, e3, hpw]
      ring
    simp only [he]
    have h1 : (∫ t in (-U)..(-T), Fi y x f α β (c0 - α - β / 2) L t)
        + (∫ t in T..U, Fi y x f α β (c0 - α - β / 2) L t)
        = (∫ t in (-U)..U, Fi y x f α β (c0 - α - β / 2) L t)
          - ∫ t in (-T)..T, Fi y x f α β (c0 - α - β / 2) L t := by
      have a1 := intervalIntegral.integral_add_adjacent_intervals
        (hFt.intervalIntegrable (μ := volume) (-U) (-T))
        (hFt.intervalIntegrable (μ := volume) (-T) T)
      have a2 := intervalIntegral.integral_add_adjacent_intervals
        (hFt.intervalIntegrable (μ := volume) (-U) T)
        (hFt.intervalIntegrable (μ := volume) T U)
      rw [← a2, ← a1]
      ring
    rw [h1]
  rw [htail]
  refine le_trans (norm_intervalIntegral_le_of hη0.le hgc hQg) ?_
  simp only [hg]
  rw [intervalIntegral.integral_const_mul]
  have hi1 : IntervalIntegrable (fun α => 16 / T * (K0 * Real.exp 1 * x * L * (2 * Real.pi * L))
      * Real.exp (-(L * α))) volume 0 η :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id).neg)).intervalIntegrable _ _
  have hcn : ∀ n : ℕ, Continuous fun α : ℝ =>
      u n * (Real.log (Mn n) * Real.exp (-(Real.log (Mn n) * α))) := fun n =>
    continuous_const.mul (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg))
  have hi2 : IntervalIntegrable (fun α => 16 * ∑ n ∈ N,
      u n * (Real.log (Mn n) * Real.exp (-(Real.log (Mn n) * α)))) volume 0 η :=
    (continuous_const.mul (continuous_finset_sum _ fun n _ => hcn n)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi1 hi2]
  have hA : ∫ α in (0 : ℝ)..η, 16 / T * (K0 * Real.exp 1 * x * L * (2 * Real.pi * L))
        * Real.exp (-(L * α))
      ≤ 32 * Real.pi * K0 * Real.exp 1 * (x * L / T) := by
    have e : (fun α => 16 / T * (K0 * Real.exp 1 * x * L * (2 * Real.pi * L))
          * Real.exp (-(L * α)))
        = fun α => (32 * Real.pi * K0 * Real.exp 1 * (x * L / T)) *
            (L * Real.exp (-(L * α))) := by
      funext α
      ring
    rw [e, intervalIntegral.integral_const_mul]
    refine mul_le_of_le_one_right ?_ (integral_exp_le hη0.le)
    have : 0 ≤ x * L / T := div_nonneg (mul_nonneg hx0.le hL0.le) hT0.le
    positivity
  have hB : ∫ α in (0 : ℝ)..η, 16 * ∑ n ∈ N,
        u n * (Real.log (Mn n) * Real.exp (-(Real.log (Mn n) * α)))
      ≤ 96 * (x * L / T) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finset_sum fun n _ => (hcn n).intervalIntegrable _ _]
    have h1 : ∑ n ∈ N, ∫ α in (0 : ℝ)..η,
          u n * (Real.log (Mn n) * Real.exp (-(Real.log (Mn n) * α)))
        ≤ ∑ n ∈ N, u n := by
      refine Finset.sum_le_sum fun n _ => ?_
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_of_le_one_right (hu0 n) (integral_exp_le hη0.le)
    have h2 := sum_near_le hx100 hT hTlex N hNmem
    rw [← hL] at h2
    refine le_trans (mul_le_mul_of_nonneg_left (le_trans h1 h2) (by norm_num)) (le_of_eq (by ring))
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add hA hB)
    (mul_nonneg two_pos.le hCQ.le)) (le_of_eq ?_)
  ring

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound
