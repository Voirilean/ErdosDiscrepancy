import Mathlib
import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Specs.LogAveragedElliott
import ErdosDiscrepancy.Impl.VanDerCorput.Harmonic
import ErdosDiscrepancy.Impl.VanDerCorput.Basic

/-!
# Normalisation step for Theorem 2.3 of `arXiv:1509.05422`

This file implements the reductions at the end of §2 of
Terence Tao, *The logarithmically averaged Chowla and Elliott conjectures
for two-point correlations*, `arXiv:1509.05422v4`:

* Using complete multiplicativity, the pair of affine forms `(a₁ n + b₁, a₂ n + b₂)`
  can be replaced by `(a n + b, a n + b + h)`, with `a = a₁ a₂`,
  `b = a₂ b₁`, `h = a₁ b₂ - a₂ b₁ ≠ 0`.
* The condition `ω ≤ x` can be strengthened to `ω ≤ x / log x`; the extra
  range `n ≤ log x` has harmonic mass `O(log log x) = o(log ω)`.
-/

set_option maxHeartbeats 1000000

noncomputable section

open scoped Classical BigOperators

open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Specs.LogAveragedElliott

namespace ErdosDiscrepancy.Impl.LogAveragedElliott

/-! ## Elementary evaluations of `evalPos` -/

private lemma evalPos_of_pos (g : ℕ → ℂ) {k : ℤ} (hk : 0 < k) :
    evalPos g k = g k.toNat := by
  simp [evalPos, hk]

private lemma evalPos_of_nonpos (g : ℕ → ℂ) {k : ℤ} (hk : k ≤ 0) :
    evalPos g k = 0 := by
  simp [evalPos, not_lt.mpr hk]

private lemma norm_evalPos_le_one (g : ℕ → ℂ)
    (hg : ∀ n : ℕ, 1 ≤ n → ‖g n‖ = 1) (k : ℤ) :
    ‖evalPos g k‖ ≤ 1 := by
  unfold evalPos
  split_ifs with hk
  · have hk0 : 0 ≤ k := le_of_lt hk
    have hkcast : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk0
    have hk1 : 1 ≤ k.toNat := by
      have : (1 : ℤ) ≤ k := by omega
      rw [← hkcast] at this
      exact_mod_cast this
    rw [hg k.toNat hk1]
  · norm_num

private lemma evalPos_mul_nat {g : ℕ → ℂ} (hg : IsCompletelyMultiplicative g)
    {m : ℕ} (hm : 1 ≤ m) {k : ℤ} (hk : 0 < k) :
    evalPos g ((m : ℤ) * k) = g m * evalPos g k := by
  have hm0 : (0 : ℤ) ≤ (m : ℤ) := by exact_mod_cast Nat.zero_le m
  have hk0 : 0 ≤ k := le_of_lt hk
  have hmpos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hpos : 0 < (m : ℤ) * k := mul_pos hmpos hk
  have htoNat : (((m : ℤ) * k).toNat) = m * k.toNat := by
    have hcast : (((((m : ℤ) * k).toNat : ℕ) : ℤ)) = ((m * k.toNat : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg (mul_nonneg hm0 hk0)]
      push_cast
      rw [Int.toNat_of_nonneg hk0]
    exact_mod_cast hcast
  have hkNat1 : 1 ≤ k.toNat := by
    have hkcast : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk0
    have : (1 : ℤ) ≤ k := by omega
    rw [← hkcast] at this
    exact_mod_cast this
  rw [evalPos_of_pos g hpos, htoNat, hg.2 m k.toNat hm hkNat1,
    evalPos_of_pos g hk]

private lemma conj_mul_self_eq_one_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    starRingEnd ℂ z * z = 1 := by
  have hmul : z * starRingEnd ℂ z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  rw [mul_comm]
  exact hmul

/-! ## Step 1: affine reduction to `a₁ = a₂ = a` and `b₂ = b + h` -/

private lemma evalPos_pair_affine
    {g₁ g₂ : ℕ → ℂ}
    (hg₁ : IsCompletelyMultiplicative g₁) (hg₂ : IsCompletelyMultiplicative g₂)
    (hunit₁ : ∀ n : ℕ, 1 ≤ n → ‖g₁ n‖ = 1)
    (hunit₂ : ∀ n : ℕ, 1 ≤ n → ‖g₂ n‖ = 1)
    {a₁ a₂ : ℕ} (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂) (b₁ b₂ : ℤ) (n : ℕ) :
    evalPos g₁ ((a₁ : ℤ) * (n : ℤ) + b₁) *
        evalPos g₂ ((a₂ : ℤ) * (n : ℤ) + b₂) =
      starRingEnd ℂ (g₁ a₂) * starRingEnd ℂ (g₂ a₁) *
        (evalPos g₁ (((a₁ * a₂ : ℕ) : ℤ) * (n : ℤ) + (a₂ : ℤ) * b₁) *
          evalPos g₂ (((a₁ * a₂ : ℕ) : ℤ) * (n : ℤ) + (a₂ : ℤ) * b₁ +
            ((a₁ : ℤ) * b₂ - (a₂ : ℤ) * b₁))) := by
  set k₁ : ℤ := (a₁ : ℤ) * (n : ℤ) + b₁ with hk₁def
  set k₂ : ℤ := (a₂ : ℤ) * (n : ℤ) + b₂ with hk₂def
  have harg1 : (((a₁ * a₂ : ℕ) : ℤ) * (n : ℤ) + (a₂ : ℤ) * b₁) =
      (a₂ : ℤ) * k₁ := by
    rw [hk₁def]; push_cast; ring
  have harg2 : (((a₁ * a₂ : ℕ) : ℤ) * (n : ℤ) + (a₂ : ℤ) * b₁ +
      ((a₁ : ℤ) * b₂ - (a₂ : ℤ) * b₁)) = (a₁ : ℤ) * k₂ := by
    rw [hk₂def]; push_cast; ring
  rcases lt_or_ge (0 : ℤ) k₁ with hk₁ | hk₁
  · rcases lt_or_ge (0 : ℤ) k₂ with hk₂ | hk₂
    · have hA : starRingEnd ℂ (g₁ a₂) * g₁ a₂ = 1 :=
        conj_mul_self_eq_one_of_norm_eq_one (hunit₁ a₂ ha₂)
      have hB : starRingEnd ℂ (g₂ a₁) * g₂ a₁ = 1 :=
        conj_mul_self_eq_one_of_norm_eq_one (hunit₂ a₁ ha₁)
      rw [harg2, harg1, evalPos_mul_nat hg₁ ha₂ hk₁, evalPos_mul_nat hg₂ ha₁ hk₂]
      calc
        evalPos g₁ k₁ * evalPos g₂ k₂
            = (starRingEnd ℂ (g₁ a₂) * g₁ a₂) *
                (starRingEnd ℂ (g₂ a₁) * g₂ a₁) *
                  (evalPos g₁ k₁ * evalPos g₂ k₂) := by rw [hA, hB]; ring
        _ = starRingEnd ℂ (g₁ a₂) * starRingEnd ℂ (g₂ a₁) *
              ((g₁ a₂ * evalPos g₁ k₁) * (g₂ a₁ * evalPos g₂ k₂)) := by ring
    · have hk₂le : k₂ ≤ 0 := hk₂
      have h2le : (a₁ : ℤ) * k₂ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast Nat.zero_le a₁) hk₂le
      have hL0 : evalPos g₂ k₂ = 0 := evalPos_of_nonpos g₂ hk₂le
      have hR0 : evalPos g₂ ((a₁ : ℤ) * k₂) = 0 := evalPos_of_nonpos g₂ h2le
      rw [harg2]
      simp [hL0, hR0]
  · have hk₁le : k₁ ≤ 0 := hk₁
    have h1le : (a₂ : ℤ) * k₁ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast Nat.zero_le a₂) hk₁le
    have hL0 : evalPos g₁ k₁ = 0 := evalPos_of_nonpos g₁ hk₁le
    have hR0 : evalPos g₁ ((a₂ : ℤ) * k₁) = 0 := evalPos_of_nonpos g₁ h1le
    rw [harg1]
    simp [hL0, hR0]

private lemma sum_affine_eq_factor
    {g₁ g₂ : ℕ → ℂ}
    (hg₁ : IsCompletelyMultiplicative g₁) (hg₂ : IsCompletelyMultiplicative g₂)
    (hunit₁ : ∀ n : ℕ, 1 ≤ n → ‖g₁ n‖ = 1)
    (hunit₂ : ∀ n : ℕ, 1 ≤ n → ‖g₂ n‖ = 1)
    {a₁ a₂ : ℕ} (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂) (b₁ b₂ : ℤ)
    (s : Finset ℕ) :
    (∑ n ∈ s, evalPos g₁ ((a₁ : ℤ) * (n : ℤ) + b₁) *
          evalPos g₂ ((a₂ : ℤ) * (n : ℤ) + b₂) / (n : ℂ)) =
      starRingEnd ℂ (g₁ a₂) * starRingEnd ℂ (g₂ a₁) *
        (∑ n ∈ s, evalPos g₁ (((a₁ * a₂ : ℕ) : ℤ) * (n : ℤ) + (a₂ : ℤ) * b₁) *
            evalPos g₂ (((a₁ * a₂ : ℕ) : ℤ) * (n : ℤ) + (a₂ : ℤ) * b₁ +
              ((a₁ : ℤ) * b₂ - (a₂ : ℤ) * b₁)) / (n : ℂ)) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro n _
  have hp := evalPos_pair_affine hg₁ hg₂ hunit₁ hunit₂ ha₁ ha₂ b₁ b₂ n
  have hp' := congrArg (fun z : ℂ => z / (n : ℂ)) hp
  calc
    evalPos g₁ ((a₁ : ℤ) * (n : ℤ) + b₁) *
          evalPos g₂ ((a₂ : ℤ) * (n : ℤ) + b₂) / (n : ℂ)
        = (starRingEnd ℂ (g₁ a₂) * starRingEnd ℂ (g₂ a₁) *
            (evalPos g₁ (((a₁ * a₂ : ℕ) : ℤ) * (n : ℤ) + (a₂ : ℤ) * b₁) *
              evalPos g₂ (((a₁ * a₂ : ℕ) : ℤ) * (n : ℤ) + (a₂ : ℤ) * b₁ +
                ((a₁ : ℤ) * b₂ - (a₂ : ℤ) * b₁)))) / (n : ℂ) := hp'
    _ = starRingEnd ℂ (g₁ a₂) * starRingEnd ℂ (g₂ a₁) *
          ((evalPos g₁ (((a₁ * a₂ : ℕ) : ℤ) * (n : ℤ) + (a₂ : ℤ) * b₁) *
              evalPos g₂ (((a₁ * a₂ : ℕ) : ℤ) * (n : ℤ) + (a₂ : ℤ) * b₁ +
                ((a₁ : ℤ) * b₂ - (a₂ : ℤ) * b₁))) / (n : ℂ)) :=
        mul_div_assoc _ _ _

/-! ## Harmonic and logarithmic estimates for Step 2 -/

private lemma sum_inv_Ioc_le_one_add_log (M K : ℕ) :
    ∑ n ∈ Finset.Ioc M K, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log (K : ℝ) := by
  have hsub : Finset.Ioc M K ⊆ Finset.Icc 1 K := by
    intro n hn
    simp only [Finset.mem_Ioc, Finset.mem_Icc] at hn ⊢
    constructor
    · omega
    · exact hn.2
  calc
    ∑ n ∈ Finset.Ioc M K, (1 : ℝ) / (n : ℝ)
        ≤ ∑ n ∈ Finset.Icc 1 K, (1 : ℝ) / (n : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
          intro i _ _
          positivity
    _ ≤ 1 + Real.log (K : ℝ) :=
        ErdosDiscrepancy.Impl.VanDerCorput.sum_inv_le_one_add_log K

private lemma norm_term_le_inv {g₁ g₂ : ℕ → ℂ}
    (hunit₁ : ∀ n : ℕ, 1 ≤ n → ‖g₁ n‖ = 1)
    (hunit₂ : ∀ n : ℕ, 1 ≤ n → ‖g₂ n‖ = 1)
    (a : ℕ) (b h : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    ‖evalPos g₁ ((a : ℤ) * (n : ℤ) + b) *
        evalPos g₂ ((a : ℤ) * (n : ℤ) + b + h) / (n : ℂ)‖ ≤
      (1 : ℝ) / (n : ℝ) := by
  have h1 := norm_evalPos_le_one g₁ hunit₁ ((a : ℤ) * (n : ℤ) + b)
  have h2 := norm_evalPos_le_one g₂ hunit₂ ((a : ℤ) * (n : ℤ) + b + h)
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hmul_le : ‖evalPos g₁ ((a : ℤ) * (n : ℤ) + b)‖ *
      ‖evalPos g₂ ((a : ℤ) * (n : ℤ) + b + h)‖ ≤ 1 := by
    have h1n := norm_nonneg (evalPos g₁ ((a : ℤ) * (n : ℤ) + b))
    have h2n := norm_nonneg (evalPos g₂ ((a : ℤ) * (n : ℤ) + b + h))
    nlinarith
  rw [norm_div, norm_mul, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right hmul_le hnpos.le

private lemma log_le_two_mul_sqrt (t : ℝ) (ht : 0 < t) :
    Real.log t ≤ 2 * Real.sqrt t := by
  have hsqrtpos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hlogt : Real.log t = 2 * Real.log (Real.sqrt t) := by
    have := Real.log_sqrt ht.le
    linarith
  have hlog_le : Real.log (Real.sqrt t) ≤ Real.sqrt t - 1 :=
    Real.log_le_sub_one_of_pos hsqrtpos
  nlinarith [Real.sqrt_nonneg t]

private lemma two_mul_log_le_of_four_le (t : ℝ) (ht : 4 ≤ t) :
    2 * Real.log t ≤ t := by
  have htpos : 0 < t := by linarith
  have hs2 : (2 : ℝ) ≤ Real.sqrt t := by
    rw [Real.le_sqrt (by norm_num) htpos.le]
    norm_num
    linarith
  have hsqrtpos : 0 < Real.sqrt t := by linarith
  have hlogt : Real.log t = 2 * Real.log (Real.sqrt t) := by
    have := Real.log_sqrt htpos.le
    linarith
  have hlog_le : Real.log (Real.sqrt t) ≤ Real.sqrt t - 1 :=
    Real.log_le_sub_one_of_pos hsqrtpos
  have hsq : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt htpos.le
  nlinarith [sq_nonneg (Real.sqrt t - 2)]

private lemma one_add_log_two_mul_le (ε L : ℝ) (hε : 0 < ε)
    (hL4 : 4 ≤ L) (hLε : 64 / ε ^ 2 ≤ L) :
    1 + Real.log (2 * L) ≤ (ε / 2) * L := by
  have hLpos : 0 < L := by linarith
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlogL : Real.log L ≤ 2 * Real.sqrt L := log_le_two_mul_sqrt L hLpos
  have hlog2L : Real.log (2 * L) = Real.log 2 + Real.log L := by
    rw [Real.log_mul (by norm_num) hLpos.ne']
  set s : ℝ := Real.sqrt L with hs
  have hs2 : (2 : ℝ) ≤ s := by
    rw [hs]
    rw [Real.le_sqrt (by norm_num) hLpos.le]
    norm_num
    linarith
  have hs8 : 8 / ε ≤ s := by
    rw [hs]
    rw [Real.le_sqrt (by positivity : (0 : ℝ) ≤ 8 / ε) hLpos.le]
    have hsq : (8 / ε) ^ 2 = 64 / ε ^ 2 := by field_simp; ring
    rw [hsq]
    exact hLε
  have hs_sq : s ^ 2 = L := by
    rw [hs]
    exact Real.sq_sqrt hLpos.le
  have hcomb : 1 + Real.log (2 * L) ≤ 3 * s := by
    rw [hlog2L]
    have h1log2 : 1 + Real.log 2 ≤ s := by linarith
    have := hlogL
    rw [hs] at this
    nlinarith
  have hs_nonneg : 0 ≤ s := by linarith
  have hmul8 : 8 ≤ s * ε := by
    have := (div_le_iff₀ hε).mp hs8
    linarith
  have hεs : 4 ≤ (ε / 2) * s := by nlinarith
  have hfour : 4 * s ≤ (ε / 2) * L := by
    calc
      4 * s ≤ ((ε / 2) * s) * s := by
        have := mul_le_mul_of_nonneg_right hεs hs_nonneg
        linarith
      _ = (ε / 2) * s ^ 2 := by ring
      _ = (ε / 2) * L := by rw [hs_sq]
  linarith

/-! ## The normalisation theorem -/

/-- End of §2 of `arXiv:1509.05422v4`: the completely multiplicative version with
`a₁ = a₂ = a`, `b₂ = b + h`, `h ≠ 0` and `ω ≤ x / log x` implies the general
completely multiplicative statement. -/
theorem normalization :
    Theorem23Statement → ElliottCompletelyMultiplicativeStatement := by
  intro h23
  intro a₁ a₂ ha₁ ha₂ b₁ b₂ hdet ε hε
  have ha_ge : 1 ≤ a₁ * a₂ := by
    simpa using Nat.mul_le_mul ha₁ ha₂
  obtain ⟨A₀, hA₀, hmain⟩ :=
    h23 (a₁ * a₂) ha_ge ((a₂ : ℤ) * b₁)
      ((a₁ : ℤ) * b₂ - (a₂ : ℤ) * b₁) hdet (ε / 2) (by positivity)
  set M : ℝ := max A₀ 4 with hM
  set B : ℝ := max (4 : ℝ) (64 / ε ^ 2) with hB
  set A : ℝ := max (max ((2 * M) ^ 2) (Real.exp 4)) (Real.exp B) with hA
  have hM4 : (4 : ℝ) ≤ M := le_max_right _ _
  have hMA0 : A₀ ≤ M := le_max_left _ _
  have hMpos : (0 : ℝ) < M := by linarith
  have hB4 : (4 : ℝ) ≤ B := le_max_left _ _
  have hBε : 64 / ε ^ 2 ≤ B := le_max_right _ _
  have hAexp4 : Real.exp 4 ≤ A := by
    have h1 : max ((2 * M) ^ 2) (Real.exp 4) ≤ A := le_max_left _ _
    exact le_trans (le_max_right _ _) h1
  have hAexpB : Real.exp B ≤ A := le_max_right _ _
  have hA_sq : (2 * M) ^ 2 ≤ A := by
    have h1 : max ((2 * M) ^ 2) (Real.exp 4) ≤ A := le_max_left _ _
    exact le_trans (le_max_left _ _) h1
  have hA_gt1 : (1 : ℝ) < A := by
    have h1 : (1 : ℝ) < Real.exp 4 := (Real.one_lt_exp_iff).mpr (by norm_num)
    linarith
  have hA0_le_A : A₀ ≤ A := by
    have : A₀ ≤ (2 * M) ^ 2 := by nlinarith [hM4, hMA0]
    linarith
  have hlogA_geB : B ≤ Real.log A := by
    have := Real.log_le_log (Real.exp_pos B) hAexpB
    rwa [Real.log_exp] at this
  have hlogA_ge4 : (4 : ℝ) ≤ Real.log A := by linarith
  refine ⟨A, hA_gt1, ?_⟩
  intro x ω hAω hωx g₁ g₂ hg₁ hg₂ hunit₁ hunit₂ hnp
  have hxpos : 0 < x := by
    have : (0 : ℝ) < A := by linarith
    exact lt_of_lt_of_le this (le_trans hAω hωx)
  have hωpos : 0 < ω := by linarith
  have hlogx_pos : 0 < Real.log x := by
    have hxA : A ≤ x := le_trans hAω hωx
    have := Real.log_le_log (by linarith : (0 : ℝ) < A) hxA
    linarith
  have hlogx_ge4 : (4 : ℝ) ≤ Real.log x := by
    have hxA : A ≤ x := le_trans hAω hωx
    have := Real.log_le_log (by linarith : (0 : ℝ) < A) hxA
    linarith
  have hlogω_geB : B ≤ Real.log ω := by
    have := Real.log_le_log (by linarith : (0 : ℝ) < A) hAω
    linarith
  have hlogω_ge4 : (4 : ℝ) ≤ Real.log ω := le_trans hB4 hlogω_geB
  have hlogω_geε : 64 / ε ^ 2 ≤ Real.log ω := le_trans hBε hlogω_geB
  -- Repackage the non-pretentiousness hypothesis at the smaller scale `A₀`.
  have hnpA0 : ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ A₀ →
      ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ A₀ * x →
        A₀ ≤ pretentiousDist g₁ χ t x := by
    intro q hqinst hq χ t ht
    haveI : NeZero q := hqinst
    have ht' : |t| ≤ A * x := by
      refine le_trans ht ?_
      exact mul_le_mul_of_nonneg_right hA0_le_A hxpos.le
    exact le_trans hA0_le_A (hnp q (le_trans hq hA0_le_A) χ t ht')
  -- The normalised summand.
  let F : ℕ → ℂ := fun n =>
    evalPos g₁ (((a₁ * a₂ : ℕ) : ℤ) * (n : ℤ) + (a₂ : ℤ) * b₁) *
      evalPos g₂ (((a₁ * a₂ : ℕ) : ℤ) * (n : ℤ) + (a₂ : ℤ) * b₁ +
        ((a₁ : ℤ) * b₂ - (a₂ : ℤ) * b₁)) / (n : ℂ)
  -- Factor relating the original sum to the normalised one.
  have hS_eq :
      (∑ n ∈ Finset.Ioc ⌊x / ω⌋₊ ⌊x⌋₊,
          evalPos g₁ ((a₁ : ℤ) * (n : ℤ) + b₁) *
            evalPos g₂ ((a₂ : ℤ) * (n : ℤ) + b₂) / (n : ℂ)) =
        starRingEnd ℂ (g₁ a₂) * starRingEnd ℂ (g₂ a₁) *
          (∑ n ∈ Finset.Ioc ⌊x / ω⌋₊ ⌊x⌋₊, F n) := by
    simpa [F] using
      sum_affine_eq_factor hg₁ hg₂ hunit₁ hunit₂ ha₁ ha₂ b₁ b₂
        (Finset.Ioc ⌊x / ω⌋₊ ⌊x⌋₊)
  have hfactor_norm : ‖starRingEnd ℂ (g₁ a₂) * starRingEnd ℂ (g₂ a₁)‖ = 1 := by
    rw [norm_mul, ErdosDiscrepancy.Impl.VanDerCorput.norm_conj_complex,
      ErdosDiscrepancy.Impl.VanDerCorput.norm_conj_complex,
      hunit₁ a₂ ha₂, hunit₂ a₁ ha₁, mul_one]
  have hS_norm_eq :
      ‖∑ n ∈ Finset.Ioc ⌊x / ω⌋₊ ⌊x⌋₊,
          evalPos g₁ ((a₁ : ℤ) * (n : ℤ) + b₁) *
            evalPos g₂ ((a₂ : ℤ) * (n : ℤ) + b₂) / (n : ℂ)‖ =
        ‖∑ n ∈ Finset.Ioc ⌊x / ω⌋₊ ⌊x⌋₊, F n‖ := by
    rw [hS_eq, norm_mul, hfactor_norm, one_mul]
  -- Key bound at `ω' = x / log x` used when `ω` is close to `x`.
  have hA0_le_ω' : A₀ ≤ x / Real.log x := by
    have hx_ge_sq : (2 * M) ^ 2 ≤ x := le_trans hA_sq (le_trans hAω hωx)
    have hsqrt_ge : 2 * M ≤ Real.sqrt x := by
      rw [Real.le_sqrt (by positivity : (0 : ℝ) ≤ 2 * M) hxpos.le]
      exact hx_ge_sq
    have hlog_le_xM : Real.log x ≤ x / M := by
      calc
        Real.log x ≤ 2 * Real.sqrt x := log_le_two_mul_sqrt x hxpos
        _ ≤ x / M := by
          rw [le_div_iff₀ hMpos]
          have hmul := mul_le_mul_of_nonneg_right hsqrt_ge (Real.sqrt_nonneg x)
          calc
            2 * Real.sqrt x * M = (2 * M) * Real.sqrt x := by ring
            _ ≤ Real.sqrt x * Real.sqrt x := hmul
            _ = x := by simpa [sq] using Real.sq_sqrt hxpos.le
    have hMlog_le_x : M * Real.log x ≤ x := by
      have := (le_div_iff₀ hMpos).mp hlog_le_xM
      simpa [mul_comm] using this
    have hlogx_nonneg : 0 ≤ Real.log x := le_of_lt hlogx_pos
    have hA0log_le : A₀ * Real.log x ≤ x := by
      have := mul_le_mul_of_nonneg_right hMA0 hlogx_nonneg
      exact le_trans this hMlog_le_x
    exact (le_div_iff₀ hlogx_pos).mpr hA0log_le
  have hω'_pos : 0 < x / Real.log x := div_pos hxpos hlogx_pos
  have hω'_le_x : x / Real.log x ≤ x := by
    rw [div_le_iff₀ hlogx_pos]
    exact le_mul_of_one_le_right hxpos.le (by linarith)
  by_cases hsmall : ω ≤ x / Real.log x
  · -- Case 1: `ω ≤ x / log x`, apply Theorem 2.3 directly.
    have hbound : ‖∑ n ∈ Finset.Ioc ⌊x / ω⌋₊ ⌊x⌋₊, F n‖ ≤
        (ε / 2) * Real.log ω := by
      have hb := hmain x ω (le_trans hA0_le_A hAω) hωx hsmall
        g₁ g₂ hg₁ hg₂ hunit₁ hunit₂ hnpA0
      simpa [F] using hb
    have hlogω_nonneg : 0 ≤ Real.log ω := by
      apply Real.log_nonneg
      linarith
    calc
      ‖∑ n ∈ Finset.Ioc ⌊x / ω⌋₊ ⌊x⌋₊,
          evalPos g₁ ((a₁ : ℤ) * (n : ℤ) + b₁) *
            evalPos g₂ ((a₂ : ℤ) * (n : ℤ) + b₂) / (n : ℂ)‖
          = ‖∑ n ∈ Finset.Ioc ⌊x / ω⌋₊ ⌊x⌋₊, F n‖ := hS_norm_eq
      _ ≤ (ε / 2) * Real.log ω := hbound
      _ ≤ ε * Real.log ω := by
        have hεhalf : ε / 2 ≤ ε := by linarith
        exact mul_le_mul_of_nonneg_right hεhalf hlogω_nonneg
  · -- Case 2: `x / log x < ω ≤ x`; split off `n ≤ log x`.
    have hlarge : x / Real.log x < ω := lt_of_not_ge hsmall
    have hxw_lt_log : x / ω < Real.log x := by
      have h1 : x < ω * Real.log x := (div_lt_iff₀ hlogx_pos).mp hlarge
      rw [div_lt_iff₀ hωpos]
      simpa [mul_comm] using h1
    have hy_le_two_L : Real.log x ≤ 2 * Real.log ω := by
      by_contra hnot
      have hgt : 2 * Real.log ω < Real.log x := lt_of_not_ge hnot
      have hx_lt : x < ω * Real.log x := (div_lt_iff₀ hlogx_pos).mp hlarge
      have hlog_lt : Real.log x < Real.log (ω * Real.log x) :=
        Real.log_lt_log hxpos hx_lt
      have hlog_mul : Real.log (ω * Real.log x) =
          Real.log ω + Real.log (Real.log x) := by
        rw [Real.log_mul hωpos.ne' hlogx_pos.ne']
      have hlog_half : Real.log (Real.log x) ≤ Real.log x / 2 := by
        have := two_mul_log_le_of_four_le (Real.log x) hlogx_ge4
        linarith
      rw [hlog_mul] at hlog_lt
      linarith
    set L0 : ℕ := ⌊x / ω⌋₊ with hL0
    set K : ℕ := ⌊Real.log x⌋₊ with hK
    set N : ℕ := ⌊x⌋₊ with hN
    have hL0_le_K : L0 ≤ K := by
      rw [hL0, hK]
      apply Nat.le_floor
      exact le_of_lt (lt_of_le_of_lt (Nat.floor_le (by positivity)) hxw_lt_log)
    have hK_le_N : K ≤ N := by
      rw [hK, hN]
      apply Nat.floor_mono
      linarith [Real.log_le_sub_one_of_pos hxpos]
    have hK_ge4 : 4 ≤ K := by
      rw [hK]
      exact Nat.le_floor (by simpa using hlogx_ge4)
    have hK_pos : 0 < K := by omega
    have hK_cast_le : (K : ℝ) ≤ Real.log x := by
      rw [hK]
      exact Nat.floor_le (le_of_lt hlogx_pos)
    have hsum_split :
        ∑ n ∈ Finset.Ioc ⌊x / ω⌋₊ ⌊x⌋₊, F n =
          (∑ n ∈ Finset.Ioc L0 K, F n) + ∑ n ∈ Finset.Ioc K N, F n := by
      rw [← hL0, ← hN]
      exact (Finset.sum_Ioc_consecutive F hL0_le_K hK_le_N).symm
    -- Bound the first (short) block `x/ω < n ≤ log x`.
    have hleft_bound :
        ‖∑ n ∈ Finset.Ioc L0 K, F n‖ ≤ (ε / 2) * Real.log ω := by
      have hterm : ‖∑ n ∈ Finset.Ioc L0 K, F n‖ ≤
          ∑ n ∈ Finset.Ioc L0 K, (1 : ℝ) / (n : ℝ) := by
        calc
          ‖∑ n ∈ Finset.Ioc L0 K, F n‖
              ≤ ∑ n ∈ Finset.Ioc L0 K, ‖F n‖ := norm_sum_le _ _
          _ ≤ ∑ n ∈ Finset.Ioc L0 K, (1 : ℝ) / (n : ℝ) := by
            refine Finset.sum_le_sum ?_
            intro n hn
            have hn1 : 1 ≤ n := by
              have := (Finset.mem_Ioc.mp hn).1
              omega
            exact norm_term_le_inv hunit₁ hunit₂ (a₁ * a₂)
              ((a₂ : ℤ) * b₁) ((a₁ : ℤ) * b₂ - (a₂ : ℤ) * b₁) hn1
      have hharm : ∑ n ∈ Finset.Ioc L0 K, (1 : ℝ) / (n : ℝ) ≤
          1 + Real.log (K : ℝ) := sum_inv_Ioc_le_one_add_log L0 K
      have hKposR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
      have hlogK : Real.log (K : ℝ) ≤ Real.log (Real.log x) :=
        Real.log_le_log hKposR hK_cast_le
      have hlogy_le : Real.log (Real.log x) ≤ Real.log (2 * Real.log ω) :=
        Real.log_le_log hlogx_pos hy_le_two_L
      have hloglog : 1 + Real.log (2 * Real.log ω) ≤ (ε / 2) * Real.log ω :=
        one_add_log_two_mul_le ε (Real.log ω) hε hlogω_ge4 hlogω_geε
      have hfinal : 1 + Real.log (K : ℝ) ≤ (ε / 2) * Real.log ω := by linarith
      exact le_trans hterm (le_trans hharm hfinal)
    -- Bound the second block `log x < n ≤ x` via Theorem 2.3 at `ω' = x / log x`.
    have hdiv_log : x / (x / Real.log x) = Real.log x := by
      field_simp [hxpos.ne', hlogx_pos.ne']
    have hright_raw :
        ‖∑ n ∈ Finset.Ioc ⌊x / (x / Real.log x)⌋₊ ⌊x⌋₊, F n‖ ≤
          (ε / 2) * Real.log (x / Real.log x) := by
      have hb := hmain x (x / Real.log x) hA0_le_ω' hω'_le_x le_rfl
        g₁ g₂ hg₁ hg₂ hunit₁ hunit₂ hnpA0
      simpa [F] using hb
    have hright_bound :
        ‖∑ n ∈ Finset.Ioc K N, F n‖ ≤ (ε / 2) * Real.log ω := by
      have hsum_eq :
          ∑ n ∈ Finset.Ioc K N, F n =
            ∑ n ∈ Finset.Ioc ⌊x / (x / Real.log x)⌋₊ ⌊x⌋₊, F n := by
        rw [hdiv_log, ← hN, ← hK]
      have hlogω' : Real.log (x / Real.log x) ≤ Real.log ω :=
        Real.log_le_log hω'_pos (le_of_lt hlarge)
      calc
        ‖∑ n ∈ Finset.Ioc K N, F n‖
            = ‖∑ n ∈ Finset.Ioc ⌊x / (x / Real.log x)⌋₊ ⌊x⌋₊, F n‖ := by
              rw [hsum_eq]
        _ ≤ (ε / 2) * Real.log (x / Real.log x) := hright_raw
        _ ≤ (ε / 2) * Real.log ω :=
            mul_le_mul_of_nonneg_left hlogω' (by positivity)
    have hnorm_bound :
        ‖∑ n ∈ Finset.Ioc ⌊x / ω⌋₊ ⌊x⌋₊, F n‖ ≤ ε * Real.log ω := by
      rw [hsum_split]
      calc
        ‖(∑ n ∈ Finset.Ioc L0 K, F n) + ∑ n ∈ Finset.Ioc K N, F n‖
            ≤ ‖∑ n ∈ Finset.Ioc L0 K, F n‖ + ‖∑ n ∈ Finset.Ioc K N, F n‖ :=
              norm_add_le _ _
        _ ≤ (ε / 2) * Real.log ω + (ε / 2) * Real.log ω :=
            add_le_add hleft_bound hright_bound
        _ = ε * Real.log ω := by ring
    calc
      ‖∑ n ∈ Finset.Ioc ⌊x / ω⌋₊ ⌊x⌋₊,
          evalPos g₁ ((a₁ : ℤ) * (n : ℤ) + b₁) *
            evalPos g₂ ((a₂ : ℤ) * (n : ℤ) + b₂) / (n : ℂ)‖
          = ‖∑ n ∈ Finset.Ioc ⌊x / ω⌋₊ ⌊x⌋₊, F n‖ := hS_norm_eq
      _ ≤ ε * Real.log ω := hnorm_bound

end ErdosDiscrepancy.Impl.LogAveragedElliott
