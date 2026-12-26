
import Mathlib
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.Defs
import SelbergSieve

/-!
# Density of numbers with typical prime factorization (MRT Lemma 2.2)

This module formalizes Lemma 2.2 of K. Matomäki, M. Radziwiłł, T. Tao,
*An averaged form of Chowla's conjecture* (`arXiv:1503.05121v3`, pp. 8–9).
-/

noncomputable section

open scoped BigOperators Classical
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.Defs

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.TypicalDensity

/-- Elementary bound `1 - 1/x ≤ log x` for `x > 0`. -/
private lemma one_sub_inv_le_log {x : ℝ} (hx : 0 < x) :
    1 - x⁻¹ ≤ Real.log x := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at h
  linarith

set_option maxHeartbeats 1000000 in
/-- Mertens' third theorem, interval form: for `10 < P < Q`,
`∏_{P ≤ p ≤ Q} (1 - 1/p) ≤ C log P / log Q`. -/
private lemma mertens_prod_interval_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (P Q : ℝ), 10 < P → P < Q →
      (∏ p ∈ (Finset.Icc 2 ⌊Q⌋₊).filter
          (fun p => Nat.Prime p ∧ P ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q),
          (1 - (1 : ℝ) / (p : ℝ))) ≤ C * (Real.log P / Real.log Q) := by
  obtain ⟨C₀, hC₀pos, hM3⟩ := Selberg.SieveDensity.mertens_third_log_bound
  let D : ℝ := -Real.log (4 / 5) + 3 * C₀ / Real.log 9
  have hDpos : 0 < D := by
    have h9 : (0 : ℝ) < Real.log 9 := Real.log_pos (by norm_num)
    have h45 : Real.log (4 / 5) < 0 := Real.log_neg (by norm_num) (by norm_num)
    have h1 : 0 < -Real.log (4 / 5) := by linarith
    have h2 : 0 ≤ 3 * C₀ / Real.log 9 := by positivity
    change 0 < -Real.log (4 / 5) + 3 * C₀ / Real.log 9
    linarith
  refine ⟨2 * Real.exp D, by positivity, ?_⟩
  intro P Q hP hPQ
  have hQ10 : 10 < Q := lt_trans hP hPQ
  have hP0 : 0 < P := by linarith
  have hQ0 : 0 < Q := by linarith
  have hlogP0 : 0 < Real.log P := Real.log_pos (by linarith)
  have hlogQ0 : 0 < Real.log Q := Real.log_pos (by linarith)
  have hlogP09 : (0.9 : ℝ) ≤ Real.log P := by
    have h := one_sub_inv_le_log hP0
    have h1 : P⁻¹ < 1 / 10 := by
      simpa [one_div] using one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 10) hP
    linarith
  have hlogQ09 : (0.9 : ℝ) ≤ Real.log Q := le_trans hlogP09 (Real.log_le_log hP0 hPQ.le)
  set A : ℕ := Nat.ceil P
  set B : ℕ := ⌊Q⌋₊
  set S : Finset ℕ := (Finset.Icc 2 ⌊Q⌋₊).filter
    (fun p => Nat.Prime p ∧ P ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q) with hSdef
  have hAceil : P ≤ (A : ℝ) := Nat.le_ceil P
  have hA10 : 10 < A := by
    have : (10 : ℝ) < (A : ℝ) := lt_of_lt_of_le hP hAceil
    exact_mod_cast this
  have hA11 : 11 ≤ A := by omega
  have hBfloor : (B : ℝ) ≤ Q := Nat.floor_le (le_of_lt hQ0)
  have hBgt : Q - 1 < (B : ℝ) := by
    have := Nat.lt_floor_add_one Q
    linarith
  have hAle : (A : ℝ) < P + 1 := Nat.ceil_lt_add_one (le_of_lt hP0)
  have hAm1_lt : ((A - 1 : ℕ) : ℝ) < P := by
    have hA1 : ((A - 1 : ℕ) : ℝ) = (A : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ A)]
      simp
    linarith
  have hAm1_ge10 : 10 ≤ A - 1 := by omega
  have hBge9 : 9 ≤ B := by
    have hq9 : (9 : ℝ) < Q - 1 := by linarith
    have : (9 : ℝ) < (B : ℝ) := lt_trans hq9 hBgt
    exact_mod_cast this.le
  have hBpos : 0 < B := by omega
  have hBposR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hBpos
  have hBne : (B : ℝ) ≠ 0 := hBposR.ne'
  -- The set of primes in `[P,Q]` equals the set of primes in the integer interval `[A,B]`.
  have hset : S = (Finset.Icc A B).filter Nat.Prime := by
    rw [hSdef]
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h2, hB⟩, hp, hPp, hpQ⟩
      refine ⟨⟨?_, hB⟩, hp⟩
      exact Nat.ceil_le.mpr hPp
    · rintro ⟨⟨hA, hB⟩, hp⟩
      refine ⟨⟨?_, hB⟩, hp, ?_, ?_⟩
      · omega
      · exact le_trans hAceil (by exact_mod_cast hA)
      · exact le_trans (by exact_mod_cast hB) hBfloor
  by_cases hAB : A ≤ B
  · -- main case: the interval contains at least one integer
    let FP : ℕ → ℝ := fun z =>
      ∑ p ∈ (Finset.Icc 2 z).filter Nat.Prime, -Real.log (1 - (1 : ℝ) / (p : ℝ))
    have hIcc_split : Finset.Icc 2 B = Finset.Icc 2 (A - 1) ∪ Finset.Icc A B := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hdisj : Disjoint ((Finset.Icc 2 (A - 1)).filter Nat.Prime)
        ((Finset.Icc A B).filter Nat.Prime) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_Icc] at hx1 hx2
      omega
    have hFPsplit : FP B = FP (A - 1) +
        ∑ p ∈ (Finset.Icc A B).filter Nat.Prime, -Real.log (1 - (1 : ℝ) / (p : ℝ)) := by
      dsimp [FP]
      rw [hIcc_split, Finset.filter_union, Finset.sum_union hdisj]
    have hFPdiff : FP B - FP (A - 1) =
        ∑ p ∈ S, -Real.log (1 - (1 : ℝ) / (p : ℝ)) := by
      rw [hFPsplit, add_sub_cancel_left, hset]
    have hB3 : 3 ≤ B := by omega
    have hAm3 : 3 ≤ A - 1 := by omega
    have hlogBpos : 0 < Real.log (B : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < B))
    have hlogAmpos : 0 < Real.log ((A - 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < A - 1))
    have h1 := (abs_le.mp (hM3 B hB3)).1
    have h2 := (abs_le.mp (hM3 (A - 1) hAm3)).2
    have hlogdiff : Real.log (Real.log (B : ℝ)) - Real.log (Real.log ((A - 1 : ℕ) : ℝ))
        = Real.log (Real.log (B : ℝ) / Real.log ((A - 1 : ℕ) : ℝ)) := by
      rw [Real.log_div hlogBpos.ne' hlogAmpos.ne']
    have hFPlower : FP B - FP (A - 1) ≥
        Real.log (Real.log (B : ℝ) / Real.log ((A - 1 : ℕ) : ℝ))
          - C₀ / Real.log (B : ℝ) - C₀ / Real.log ((A - 1 : ℕ) : ℝ) := by
      have hsub := hlogdiff
      linarith
    -- log B is close to log Q (from below), and log(A-1) ≤ log P
    have hlogBge : (4 / 5 : ℝ) * Real.log Q ≤ Real.log (B : ℝ) := by
      have hQBpos : 0 < Q / (B : ℝ) := div_pos hQ0 hBposR
      have hlogratio : Real.log (Q / (B : ℝ)) ≤ Q / (B : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos hQBpos
      have hQdiff : Q / (B : ℝ) - 1 = (Q - (B : ℝ)) / (B : ℝ) := by
        field_simp [hBne]
      have hfrac : (Q - (B : ℝ)) / (B : ℝ) ≤ 1 / (B : ℝ) := by
        apply div_le_div_of_nonneg_right _ hBposR.le
        linarith
      have hlogQminus : Real.log Q - Real.log (B : ℝ) = Real.log (Q / (B : ℝ)) := by
        rw [Real.log_div hQ0.ne' hBne]
      have hB9 : (9 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hBge9
      have hinvB : 1 / (B : ℝ) ≤ 1 / 9 := one_div_le_one_div_of_le (by norm_num) hB9
      have hlogQpos' : (1 / 9 : ℝ) ≤ (1 / 5) * Real.log Q := by nlinarith [hlogQ09]
      linarith
    have hlogAmle : Real.log ((A - 1 : ℕ) : ℝ) ≤ Real.log P := by
      apply Real.log_le_log (by exact_mod_cast (by omega : 0 < A - 1))
      exact hAm1_lt.le
    have hratio_pos : 0 < (4 / 5) * (Real.log Q / Real.log P) := by
      have : 0 < Real.log Q / Real.log P := div_pos hlogQ0 hlogP0
      positivity
    have hratio_le : (4 / 5) * (Real.log Q / Real.log P) ≤
        Real.log (B : ℝ) / Real.log ((A - 1 : ℕ) : ℝ) := by
      have hstep1 : (4 / 5) * Real.log Q / Real.log ((A - 1 : ℕ) : ℝ) ≤
          Real.log (B : ℝ) / Real.log ((A - 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right hlogBge hlogAmpos.le
      have hstep2 : (4 / 5) * Real.log Q / Real.log P ≤
          (4 / 5) * Real.log Q / Real.log ((A - 1 : ℕ) : ℝ) := by
        apply div_le_div_of_nonneg_left _ hlogAmpos hlogAmle
        positivity
      have heq : (4 / 5) * Real.log Q / Real.log P = (4 / 5) * (Real.log Q / Real.log P) := by
        ring
      linarith
    have hlogratio_lower : Real.log (Real.log (B : ℝ) / Real.log ((A - 1 : ℕ) : ℝ)) ≥
        Real.log (Real.log Q / Real.log P) + Real.log (4 / 5) := by
      have hposQ : 0 < Real.log Q / Real.log P := div_pos hlogQ0 hlogP0
      have hle := Real.log_le_log hratio_pos hratio_le
      have hmul : Real.log ((4 / 5) * (Real.log Q / Real.log P)) =
          Real.log (4 / 5) + Real.log (Real.log Q / Real.log P) :=
        Real.log_mul (by norm_num) hposQ.ne'
      linarith
    have herr : C₀ / Real.log (B : ℝ) + C₀ / Real.log ((A - 1 : ℕ) : ℝ) ≤
        2 * C₀ / Real.log 9 := by
      have hlogB9 : Real.log 9 ≤ Real.log (B : ℝ) := by
        apply Real.log_le_log (by norm_num)
        exact_mod_cast hBge9
      have hlogAm9 : Real.log 9 ≤ Real.log ((A - 1 : ℕ) : ℝ) := by
        apply Real.log_le_log (by norm_num)
        exact_mod_cast (by omega : 9 ≤ A - 1)
      have h1 : C₀ / Real.log (B : ℝ) ≤ C₀ / Real.log 9 :=
        div_le_div_of_nonneg_left hC₀pos.le (by positivity) hlogB9
      have h2 : C₀ / Real.log ((A - 1 : ℕ) : ℝ) ≤ C₀ / Real.log 9 :=
        div_le_div_of_nonneg_left hC₀pos.le (by positivity) hlogAm9
      have h3 : 2 * C₀ / Real.log 9 = C₀ / Real.log 9 + C₀ / Real.log 9 := by ring
      linarith
    have hFPbound : FP B - FP (A - 1) ≥
        Real.log (Real.log Q / Real.log P) - D := by
      have h3C : 2 * C₀ / Real.log 9 ≤ 3 * C₀ / Real.log 9 := by
        have hnonneg : 0 ≤ C₀ / Real.log 9 := by positivity
        have h2 : 2 * C₀ / Real.log 9 = 2 * (C₀ / Real.log 9) := by ring
        have h3 : 3 * C₀ / Real.log 9 = 3 * (C₀ / Real.log 9) := by ring
        linarith
      have hDdef : D = -Real.log (4 / 5) + 3 * C₀ / Real.log 9 := rfl
      linarith
    have hprodexp : (∏ p ∈ S, (1 - (1 : ℝ) / (p : ℝ))⁻¹)
        = Real.exp (∑ p ∈ S, -Real.log (1 - (1 : ℝ) / (p : ℝ))) := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpIcc : p ∈ Finset.Icc 2 ⌊Q⌋₊ := (Finset.mem_filter.mp (hSdef ▸ hp)).1
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (Finset.mem_Icc.mp hpIcc).1
      have hpos : 0 < 1 - (1 : ℝ) / (p : ℝ) := by
        have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
        linarith
      rw [← Real.exp_log (inv_pos.mpr hpos), Real.log_inv]
    have hprod_inv_ge : (Real.log Q / Real.log P) * Real.exp (-D) ≤
        ∏ p ∈ S, (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
      rw [hprodexp, ← hFPdiff]
      calc (Real.log Q / Real.log P) * Real.exp (-D)
          = Real.exp (Real.log (Real.log Q / Real.log P) - D) := by
            rw [Real.exp_sub, Real.exp_log (div_pos hlogQ0 hlogP0), Real.exp_neg,
              div_eq_mul_inv]
            ring
        _ ≤ Real.exp (FP B - FP (A - 1)) := Real.exp_le_exp.mpr hFPbound
    have hprod_pos : 0 < ∏ p ∈ S, (1 - (1 : ℝ) / (p : ℝ)) := by
      refine Finset.prod_pos fun p hp => ?_
      have hpIcc : p ∈ Finset.Icc 2 ⌊Q⌋₊ := (Finset.mem_filter.mp (hSdef ▸ hp)).1
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (Finset.mem_Icc.mp hpIcc).1
      have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
      linarith
    have hinvprod : (∏ p ∈ S, (1 - (1 : ℝ) / (p : ℝ))) =
        (∏ p ∈ S, (1 - (1 : ℝ) / (p : ℝ))⁻¹)⁻¹ := by
      rw [Finset.prod_inv_distrib, inv_inv]
    have hinvpos : 0 < (Real.log Q / Real.log P) * Real.exp (-D) := by
      have : 0 < Real.log Q / Real.log P := div_pos hlogQ0 hlogP0
      positivity
    have hprod_upper : (∏ p ∈ S, (1 - (1 : ℝ) / (p : ℝ))) ≤
        Real.exp D * (Real.log P / Real.log Q) := by
      rw [hinvprod]
      have hle := inv_anti₀ hinvpos hprod_inv_ge
      have hb_inv : ((Real.log Q / Real.log P) * Real.exp (-D))⁻¹ =
          Real.exp D * (Real.log P / Real.log Q) := by
        rw [mul_inv, inv_div, Real.exp_neg, inv_inv]
        ring
      linarith
    calc (∏ p ∈ S, (1 - (1 : ℝ) / (p : ℝ)))
        ≤ Real.exp D * (Real.log P / Real.log Q) := hprod_upper
      _ ≤ (2 * Real.exp D) * (Real.log P / Real.log Q) := by
          have hratio : 0 < Real.log P / Real.log Q := div_pos hlogP0 hlogQ0
          have hexp : 0 < Real.exp D := Real.exp_pos D
          have hle2 : Real.exp D ≤ 2 * Real.exp D := by linarith
          exact mul_le_mul_of_nonneg_right hle2 hratio.le
  · -- degenerate case: no integer in `[P,Q]`
    have hBA : B < A := by omega
    have hIcc_empty : Finset.Icc A B = ∅ := by
      rw [Finset.Icc_eq_empty_iff]
      omega
    have hprod_one : (∏ p ∈ S, (1 - (1 : ℝ) / (p : ℝ))) = 1 := by
      rw [hset, hIcc_empty]
      simp
    have hQ_lt_P1 : Q < P + 1 := by
      have h1 : (B : ℝ) + 1 ≤ (A : ℝ) := by
        have : B + 1 ≤ A := by omega
        exact_mod_cast this
      have h2 : Q < (B : ℝ) + 1 := Nat.lt_floor_add_one Q
      linarith
    have hratio_ge : (9 / 10 : ℝ) ≤ Real.log P / Real.log Q := by
      have hlogQ_le : Real.log Q ≤ (10 / 9 : ℝ) * Real.log P := by
        have hle := Real.log_le_log hQ0 hQ_lt_P1.le
        have hsplit : Real.log (P + 1) = Real.log P + Real.log (1 + P⁻¹) := by
          have hP1 : P + 1 = P * (1 + P⁻¹) := by field_simp
          rw [hP1, Real.log_mul hP0.ne' (by positivity : (1 + P⁻¹) ≠ 0)]
        have hlog1p : Real.log (1 + P⁻¹) ≤ P⁻¹ := by
          have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + P⁻¹)
          linarith
        have hinv : P⁻¹ < 1 / 10 := by
          simpa [one_div] using one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 10) hP
        have hinv_le : P⁻¹ ≤ (1 / 9) * Real.log P := by nlinarith [hlogP09]
        have h9 : (10 / 9 : ℝ) * Real.log P = Real.log P + (1 / 9) * Real.log P := by ring
        linarith
      rw [le_div_iff₀ hlogQ0]
      have h9' : (9 / 10 : ℝ) * Real.log Q ≤ Real.log P := by
        have := mul_le_mul_of_nonneg_left hlogQ_le (by norm_num : (0 : ℝ) ≤ 9 / 10)
        have heq : (9 / 10 : ℝ) * ((10 / 9 : ℝ) * Real.log P) = Real.log P := by ring
        linarith
      linarith
    rw [hprod_one]
    have hexp_ge1 : 1 ≤ Real.exp D := by
      have := Real.exp_pos D
      have := Real.add_one_le_exp D
      linarith
    have h2exp : (2 : ℝ) ≤ 2 * Real.exp D := by nlinarith
    have hprod_ineq : (2 : ℝ) * (9 / 10) ≤ (2 * Real.exp D) * (Real.log P / Real.log Q) :=
      mul_le_mul h2exp hratio_ge (by norm_num) (by positivity)
    linarith

/-- Number of multiples of `d` in `{1, …, N}` is `N / d`. -/
private lemma card_Icc_filter_dvd (N d : ℕ) :
    ((Finset.Icc 1 N).filter (fun n => d ∣ n)).card = N / d := by
  have hbij : ((Finset.Icc 1 N).filter (fun n => d ∣ n)).card =
      ((Finset.range N).filter (fun e => d ∣ e + 1)).card := by
    refine Finset.card_bij (fun n _ => n - 1) ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hn ⊢
      obtain ⟨⟨hn1, hnN⟩, hdvd⟩ := hn
      refine ⟨by omega, ?_⟩
      have : n - 1 + 1 = n := by omega
      rwa [this]
    · intro n₁ hn₁ n₂ hn₂ heq
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn₁ hn₂
      simp only at heq
      omega
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_range] at he
      refine ⟨e + 1, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨by omega, by omega⟩, he.2⟩
      · simp only
        omega
  rw [hbij]
  simpa using Nat.card_multiples N d

/-- Interchange the divisor sum over `n ≤ N`. -/
private lemma sum_divisors_swap (N : ℕ) (f : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, f d
      = ∑ d ∈ Finset.Icc 1 N, f d * ((N / d : ℕ) : ℝ) := by
  have h1 : ∀ n ∈ Finset.Icc 1 N,
      ∑ d ∈ n.divisors, f d = ∑ d ∈ Finset.Icc 1 N, if d ∣ n then f d else 0 := by
    intro n hn
    rw [← Finset.sum_filter]
    congr 1
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨hdvd, hne⟩
      obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
      refine ⟨⟨?_, ?_⟩, hdvd⟩
      · exact Nat.pos_of_dvd_of_pos hdvd (by omega)
      · exact le_trans (Nat.le_of_dvd (by omega) hdvd) hnN
    · rintro ⟨⟨hd1, hdN⟩, hdvd⟩
      obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
      exact ⟨hdvd, by omega⟩
  calc ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, f d
      = ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 N,
          (if d ∣ n then f d else 0) := Finset.sum_congr rfl h1
    _ = ∑ d ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          (if d ∣ n then f d else 0) := Finset.sum_comm
    _ = ∑ d ∈ Finset.Icc 1 N, f d * ((N / d : ℕ) : ℝ) := by
        refine Finset.sum_congr rfl fun d hd => ?_
        have hsum : ∑ n ∈ Finset.Icc 1 N, (if d ∣ n then f d else 0)
            = f d * (((Finset.Icc 1 N).filter fun n => d ∣ n).card : ℝ) := by
          rw [← Finset.sum_filter]
          simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
        rw [hsum, card_Icc_filter_dvd N d]

set_option maxHeartbeats 4000000 in
/-- Sieve upper bound for numbers with no prime factor in `[P,Q]` (the fundamental
lemma of sieve theory at level `√X`, plus Mertens' third theorem). -/
private lemma sieve_count_le :
    ∃ C : ℝ, 0 < C ∧ ∃ X₁ : ℝ, 1 ≤ X₁ ∧
      ∀ (X P Q : ℝ), X₁ ≤ X → 10 < P → P < Q →
        Q ≤ Real.exp (Real.sqrt (Real.log X)) →
        (((Finset.Icc 1 ⌊X⌋₊).filter
            (fun n => ∀ p : ℕ, Nat.Prime p → P ≤ (p : ℝ) → (p : ℝ) ≤ Q → ¬ p ∣ n)).card : ℝ)
          ≤ C * (Real.log P / Real.log Q) * X := by
  obtain ⟨Cprod, hCprodpos, hProdBound⟩ := mertens_prod_interval_le
  obtain ⟨K, hK1, hKdim⟩ := Selberg.SieveDensity.shifted_prime_dimension_condition
  obtain ⟨Cfl, hCfl0, u₀, hu₀2, z₁₀, hz₁₀2, hFL⟩ :=
    Selberg.fundamental_lemma_sieve K hK1
  let T : ℝ := max (max (4 * u₀) (Real.log z₁₀)) 1
  have hT1 : 1 ≤ T := le_max_right _ _
  have hT4u : 4 * u₀ ≤ T := le_trans (le_max_left _ _) (le_max_left _ _)
  have hTlog : Real.log z₁₀ ≤ T := le_trans (le_max_right _ _) (le_max_left _ _)
  have hTpos : 0 < T := by linarith
  have hu₀pos : 0 < u₀ := by linarith
  have hz₁₀pos : 0 < z₁₀ := by omega
  have hz₁₀posR : (0 : ℝ) < z₁₀ := by exact_mod_cast hz₁₀pos
  let X₁ : ℝ := max 4 (Real.exp (T ^ 2))
  refine ⟨Cprod * (1 + Cfl) + 2, ?_, X₁, ?_, ?_⟩
  · nlinarith [hCprodpos, hCfl0]
  · exact le_trans (by norm_num : (1 : ℝ) ≤ 4) (le_max_left _ _)
  intro X P Q hX hP hPQ hQexp
  have hX4 : 4 ≤ X := le_trans (le_max_left _ _) hX
  have hXexp : Real.exp (T ^ 2) ≤ X := le_trans (le_max_right _ _) hX
  have hXpos : 0 < X := by linarith
  have hlogXge : T ^ 2 ≤ Real.log X := by
    have := Real.log_le_log (Real.exp_pos (T ^ 2)) hXexp
    simpa [Real.log_exp] using this
  have hlogXpos : 0 < Real.log X := by nlinarith
  let t : ℝ := Real.sqrt (Real.log X)
  have ht_nonneg : 0 ≤ t := Real.sqrt_nonneg _
  have ht_sq : t ^ 2 = Real.log X := Real.sq_sqrt hlogXpos.le
  have ht_ge : T ≤ t := by
    have h := Real.sqrt_le_sqrt hlogXge
    have hTsq : Real.sqrt (T ^ 2) = T := Real.sqrt_sq hTpos.le
    linarith
  have ht1 : 1 ≤ t := le_trans hT1 ht_ge
  have htpos : 0 < t := by linarith
  have hlogP0 : 0 < Real.log P := Real.log_pos (by linarith)
  have hlogQ0 : 0 < Real.log Q := Real.log_pos (by linarith)
  have hlogP09 : (0.9 : ℝ) ≤ Real.log P := by
    have h := one_sub_inv_le_log (by linarith : (0 : ℝ) < P)
    have h1 : P⁻¹ < 1 / 10 := by
      simpa [one_div] using one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 10) hP
    linarith
  -- the interval cutoff `z₁` and the sieve level `D₀ = √X`
  let z₁ : ℕ := max (⌊Q⌋₊ + 1) z₁₀
  have hz₁_le : z₁₀ ≤ z₁ := le_max_right _ _
  have hz₁_ge2 : 2 ≤ z₁ := le_trans hz₁₀2 hz₁_le
  have hQ_lt_z₁ : Q < (z₁ : ℝ) := by
    have h1 : ((⌊Q⌋₊ + 1 : ℕ) : ℝ) ≤ (z₁ : ℝ) := by
      exact_mod_cast le_max_left (⌊Q⌋₊ + 1) z₁₀
    have h2 : Q < ((⌊Q⌋₊ + 1 : ℕ) : ℝ) := by
      have h3 : Q < (⌊Q⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one Q
      push_cast
      linarith
    linarith
  have hz₁_le_exp : (z₁ : ℝ) ≤ Real.exp (2 * t) := by
    have hz₁cast : (z₁ : ℝ) = max (((⌊Q⌋₊ + 1 : ℕ) : ℝ)) (z₁₀ : ℝ) := by
      dsimp [z₁]
      push_cast
      rfl
    rw [hz₁cast]
    have hfloor_le : ((⌊Q⌋₊ : ℕ) : ℝ) ≤ Q := Nat.floor_le (by linarith)
    have hexpt1 : 1 ≤ Real.exp t := Real.one_le_exp ht_nonneg
    have hQle : Q ≤ Real.exp t := hQexp
    have h1 : ((⌊Q⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * Real.exp t := by
      push_cast
      linarith
    have hz₁₀_le : (z₁₀ : ℝ) ≤ Real.exp t := by
      have h := Real.exp_le_exp.mpr (le_trans hTlog ht_ge)
      rwa [Real.exp_log hz₁₀posR] at h
    have hexpt_ge2 : (2 : ℝ) ≤ Real.exp t := by
      have h := Real.add_one_le_exp 1
      have h' : Real.exp 1 ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith)
      linarith
    have h2e : 2 * Real.exp t ≤ Real.exp (2 * t) := by
      calc 2 * Real.exp t ≤ Real.exp t * Real.exp t := by
            nlinarith [Real.exp_pos t]
        _ = Real.exp (t + t) := (Real.exp_add t t).symm
        _ = Real.exp (2 * t) := by ring_nf
    exact max_le (h1.trans h2e) (hz₁₀_le.trans (by linarith [hexpt1]))
  let D₀ : ℝ := Real.sqrt X
  have hD₀ge1 : 1 ≤ D₀ := by
    dsimp [D₀]
    exact Real.one_le_sqrt.mpr (by linarith)
  have hD₀pos : 0 < D₀ := lt_of_lt_of_le zero_lt_one hD₀ge1
  have hD₀eq : D₀ = Real.exp (t ^ 2 / 2) := by
    dsimp [D₀]
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hXpos, ← ht_sq]
    congr 1
    ring
  have hz₁_u : (z₁ : ℝ) ^ u₀ ≤ D₀ := by
    have hz₁pos : (0 : ℝ) < z₁ := by exact_mod_cast (by omega : 0 < z₁)
    calc (z₁ : ℝ) ^ u₀ ≤ (Real.exp (2 * t)) ^ u₀ :=
          Real.rpow_le_rpow hz₁pos.le hz₁_le_exp hu₀pos.le
      _ = Real.exp (2 * t * u₀) := by
          rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
      _ ≤ Real.exp (t ^ 2 / 2) := by
          apply Real.exp_le_exp.mpr
          nlinarith [ht_ge, hT4u, ht_nonneg, hu₀pos]
      _ = D₀ := hD₀eq.symm
  -- the sieve weight function `g` supported on primes in `[P,Q]`
  let w : ℕ → ℝ := fun p => if P ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q then (1 : ℝ) / (p : ℝ) else 0
  let g : ℕ → ℝ := fun n => ∏ p ∈ n.primeFactors, w p
  have hg1 : g 1 = 1 := by simp [g]
  have hw_prime : ∀ p : ℕ, Nat.Prime p → g p = w p := by
    intro p hp
    simp [g, hp.primeFactors]
  have hgmul : ∀ a b : ℕ, Nat.Coprime a b → g (a * b) = g a * g b := by
    intro a b hab
    by_cases ha0 : a = 0
    · subst a
      have hb : b = 1 := by simpa using hab
      subst hb
      simp [g]
    by_cases hb0 : b = 0
    · subst b
      have ha : a = 1 := by simpa [Nat.gcd_zero_right] using hab
      subst ha
      simp [g]
    have hpf : (a * b).primeFactors = a.primeFactors ∪ b.primeFactors :=
      Nat.primeFactors_mul ha0 hb0
    have hdisj : Disjoint a.primeFactors b.primeFactors := by
      rw [Finset.disjoint_left]
      intro p hpa hpb
      have hp : Nat.Prime p := Nat.prime_of_mem_primeFactors hpa
      have hpdva : p ∣ a := Nat.dvd_of_mem_primeFactors hpa
      have hpdvb : p ∣ b := Nat.dvd_of_mem_primeFactors hpb
      have hp1 : p ∣ 1 := by
        rw [← hab]
        exact Nat.dvd_gcd hpdva hpdvb
      exact hp.ne_one (Nat.dvd_one.mp hp1)
    dsimp [g]
    rw [hpf, Finset.prod_union hdisj]
  have hgprime : ∀ p : ℕ, Nat.Prime p → 0 ≤ g p ∧ g p < 1 := by
    intro p hp
    rw [hw_prime p hp]
    dsimp [w]
    split_ifs with h
    · have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
      constructor
      · positivity
      · rw [div_lt_one hp0]
        exact_mod_cast hp.one_lt
    · exact ⟨by norm_num, by norm_num⟩
  -- the dimension condition follows from the shifted-prime version in the dependency
  have hdim : ∀ (w' u : ℝ), 2 ≤ w' → w' < u →
      (∏ q ∈ (Finset.Icc 2 ⌊u⌋₊).filter
          (fun q => Nat.Prime q ∧ w' ≤ (q : ℝ) ∧ (q : ℝ) < u),
          (1 - g q)⁻¹) ≤
        (Real.log u / Real.log w') * (1 + K / Real.log w') := by
    intro w' u hw hwu
    let Tset : Finset ℕ := (Finset.Icc 2 ⌊u⌋₊).filter
      (fun q => Nat.Prime q ∧ w' ≤ (q : ℝ) ∧ (q : ℝ) < u)
    let Aset : Finset ℕ := Tset.filter (fun q => P ≤ (q : ℝ) ∧ (q : ℝ) ≤ Q)
    let Bset : Finset ℕ := (Finset.Icc 3 ⌊u⌋₊).filter
      (fun q => Nat.Prime q ∧ w' ≤ (q : ℝ) ∧ (q : ℝ) < u)
    have hAset_ge3 : ∀ q ∈ Aset, 3 ≤ q := by
      intro q hq
      have hqT : q ∈ Tset := (Finset.mem_filter.mp hq).1
      have hPq : P ≤ (q : ℝ) := (Finset.mem_filter.mp hq).2.1
      have h10 : (10 : ℝ) < (q : ℝ) := lt_of_lt_of_le hP hPq
      have h10' : 10 < q := by exact_mod_cast h10
      omega
    have hA : (∏ q ∈ Tset, (1 - g q)⁻¹) =
        ∏ q ∈ Aset, (1 - (1 : ℝ) / (q : ℝ))⁻¹ := by
      have hcongr : ∀ q ∈ Tset,
          (1 - g q)⁻¹ = if P ≤ (q : ℝ) ∧ (q : ℝ) ≤ Q then (1 - (1 : ℝ)/(q : ℝ))⁻¹ else 1 := by
        intro q hq
        have hqp : Nat.Prime q := (Finset.mem_filter.mp hq).2.1
        rw [hw_prime q hqp]
        dsimp [w]
        by_cases hc : P ≤ (q : ℝ) ∧ (q : ℝ) ≤ Q
        · simp [hc]
        · simp [hc]
      calc (∏ q ∈ Tset, (1 - g q)⁻¹)
          = ∏ q ∈ Tset, (if P ≤ (q : ℝ) ∧ (q : ℝ) ≤ Q then
              (1 - (1 : ℝ)/(q : ℝ))⁻¹ else 1) := Finset.prod_congr rfl hcongr
        _ = (∏ q ∈ Tset.filter (fun q : ℕ => P ≤ (q : ℝ) ∧ (q : ℝ) ≤ Q),
                (1 - (1 : ℝ)/(q : ℝ))⁻¹) *
              ∏ q ∈ Tset.filter (fun q : ℕ => ¬(P ≤ (q : ℝ) ∧ (q : ℝ) ≤ Q)), (1 : ℝ) := by
              rw [Finset.prod_ite]
        _ = ∏ q ∈ Aset, (1 - (1 : ℝ)/(q : ℝ))⁻¹ := by
              simp [Aset]
    have hAB : Aset ⊆ Bset := by
      intro q hq
      have hqT : q ∈ Tset := (Finset.mem_filter.mp hq).1
      have hPq : P ≤ (q : ℝ) ∧ (q : ℝ) ≤ Q := (Finset.mem_filter.mp hq).2
      simp only [Bset, Finset.mem_filter, Finset.mem_Icc]
      have hq3 : 3 ≤ q := hAset_ge3 q hq
      have hqmem := (Finset.mem_filter.mp hqT)
      simp only [Tset, Finset.mem_filter, Finset.mem_Icc] at hqmem
      obtain ⟨⟨h2, hqu⟩, hqp, hwq, hqu'⟩ := hqmem
      exact ⟨⟨hq3, hqu⟩, hqp, hwq, hqu'⟩
    have hfac_le : ∀ q ∈ Aset,
        (1 - (1 : ℝ)/(q : ℝ))⁻¹ ≤ (1 - (1 : ℝ)/((q : ℝ) - 1))⁻¹ := by
      intro q hq
      have hq3 : 3 ≤ q := hAset_ge3 q hq
      have hq3R : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
      have hqm_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
      have ha_pos : 0 < 1 - (1 : ℝ)/((q : ℝ) - 1) := by
        have h2 : (2 : ℝ) ≤ (q : ℝ) - 1 := by linarith
        have : (1 : ℝ)/((q : ℝ) - 1) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) h2
        linarith
      have hle : 1 - (1 : ℝ)/((q : ℝ) - 1) ≤ 1 - (1 : ℝ)/(q : ℝ) := by
        have hdiv : (1 : ℝ)/(q : ℝ) ≤ 1/((q : ℝ) - 1) :=
          one_div_le_one_div_of_le hqm_pos (by linarith)
        linarith
      exact inv_anti₀ ha_pos hle
    have hprod1 : (∏ q ∈ Aset, (1 - (1 : ℝ)/(q : ℝ))⁻¹) ≤
        ∏ q ∈ Aset, (1 - (1 : ℝ)/((q : ℝ) - 1))⁻¹ :=
      Finset.prod_le_prod (fun q hq => inv_nonneg.mpr (by
        have hq3 : 3 ≤ q := hAset_ge3 q hq
        have hq3R : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
        have h2 : (2 : ℝ) ≤ (q : ℝ) := by linarith
        have : (1 : ℝ)/(q : ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) h2
        linarith)) hfac_le
    have hprod2 : (∏ q ∈ Aset, (1 - (1 : ℝ)/((q : ℝ) - 1))⁻¹) ≤
        ∏ q ∈ Bset, (1 - (1 : ℝ)/((q : ℝ) - 1))⁻¹ := by
      let f : ℕ → ℝ := fun q => (1 - (1 : ℝ)/((q : ℝ) - 1))⁻¹
      have hf_ge1 : ∀ q ∈ Bset, 1 ≤ f q := by
        intro q hqB
        have hqB' := Finset.mem_filter.mp hqB
        have hq3 : 3 ≤ q := (Finset.mem_Icc.mp hqB'.1).1
        have hq3R : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
        have ha_pos : 0 < 1 - (1 : ℝ)/((q : ℝ) - 1) := by
          have h2 : (2 : ℝ) ≤ (q : ℝ) - 1 := by linarith
          have : (1 : ℝ)/((q : ℝ) - 1) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) h2
          linarith
        have hle1 : 1 - (1 : ℝ)/((q : ℝ) - 1) ≤ 1 := by
          have hnn : 0 ≤ (1 : ℝ)/((q : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
          linarith
        rw [show f q = (1 - (1 : ℝ)/((q : ℝ) - 1))⁻¹ from rfl, one_le_inv₀ ha_pos]
        exact hle1
      let g' : ℕ → ℝ := fun q => if q ∈ Aset then f q else 1
      have hg'0 : ∀ q ∈ Bset, 0 ≤ g' q := by
        intro q hqB
        by_cases hqA : q ∈ Aset
        · simp only [g', hqA, if_true]
          have h1 := hf_ge1 q hqB
          linarith
        · simp [g', hqA]
      have hg'le : ∀ q ∈ Bset, g' q ≤ f q := by
        intro q hqB
        by_cases hqA : q ∈ Aset
        · simp [g', hqA]
        · simp only [g', hqA, if_false]
          exact hf_ge1 q hqB
      have hleft : ∏ q ∈ Bset, g' q = ∏ q ∈ Aset, f q := by
        rw [← Finset.prod_subset hAB (fun x hx hxnot => by simp [g', hxnot])]
        exact Finset.prod_congr rfl fun q hq => by simp [g', hq]
      calc ∏ q ∈ Aset, f q = ∏ q ∈ Bset, g' q := hleft.symm
        _ ≤ ∏ q ∈ Bset, f q := Finset.prod_le_prod hg'0 hg'le
        _ = ∏ q ∈ Bset, (1 - (1 : ℝ)/((q : ℝ) - 1))⁻¹ := rfl
    have hK := hKdim w' u hw hwu
    calc (∏ q ∈ Tset, (1 - g q)⁻¹)
        = ∏ q ∈ Aset, (1 - (1 : ℝ)/(q : ℝ))⁻¹ := hA
      _ ≤ ∏ q ∈ Aset, (1 - (1 : ℝ)/((q : ℝ) - 1))⁻¹ := hprod1
      _ ≤ ∏ q ∈ Bset, (1 - (1 : ℝ)/((q : ℝ) - 1))⁻¹ := hprod2
      _ = ∏ q ∈ (Finset.Icc 3 ⌊u⌋₊).filter
            (fun q => Nat.Prime q ∧ w' ≤ (q : ℝ) ∧ (q : ℝ) < u),
            (1 - (1 : ℝ)/((q : ℝ) - 1))⁻¹ := rfl
      _ ≤ (Real.log u / Real.log w') * (1 + K / Real.log w') := hK
  obtain ⟨lamP, lamM, hPabs, hMabs, hPsupp, hMsupp, hpoint, hsumM, hsumP⟩ :=
    hFL z₁ hz₁_le D₀ hz₁_u g hg1 hgmul hgprime hdim
  let N : ℕ := ⌊X⌋₊
  let SX : Finset ℕ := (Finset.Icc 1 N).filter
    (fun n => ∀ p : ℕ, Nat.Prime p → P ≤ (p : ℝ) → (p : ℝ) ≤ Q → ¬ p ∣ n)
  have hcond_iff : ∀ n : ℕ, 0 < n →
      ((∀ p : ℕ, Nat.Prime p → P ≤ (p : ℝ) → (p : ℝ) ≤ Q → ¬ p ∣ n) ↔
       (∀ q ∈ (Finset.Ico 2 z₁).filter (fun q => Nat.Prime q ∧ g q ≠ 0), ¬ q ∣ n)) := by
    intro n hn
    constructor
    · intro H q hq
      simp only [Finset.mem_filter, Finset.mem_Ico] at hq
      obtain ⟨⟨hq2, hqz⟩, hqp, hgne⟩ := hq
      have hwp : g q = w q := hw_prime q hqp
      have hwq : w q ≠ 0 := by rwa [hwp] at hgne
      have hPQq : P ≤ (q : ℝ) ∧ (q : ℝ) ≤ Q := by
        by_contra hc
        exact hwq (by simp [w, hc])
      exact H q hqp hPQq.1 hPQq.2
    · intro H p hp hPp hpQ
      have hp2 : 2 ≤ p := hp.two_le
      have hpzr : (p : ℝ) < (z₁ : ℝ) := lt_of_le_of_lt hpQ hQ_lt_z₁
      have hpz : p < z₁ := by exact_mod_cast hpzr
      have hgne : g p ≠ 0 := by
        rw [hw_prime p hp]
        have hw : w p = (1 : ℝ)/(p : ℝ) := by simp [w, hPp, hpQ]
        rw [hw]
        have : (0 : ℝ) < p := by exact_mod_cast hp.pos
        positivity
      have hmem : p ∈ (Finset.Ico 2 z₁).filter (fun q => Nat.Prime q ∧ g q ≠ 0) := by
        simp only [Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨hp2, hpz⟩, hp, hgne⟩
      exact H p hmem
  have hpoint_bound : ∀ n ∈ Finset.Icc 1 N,
      (if n ∈ SX then (1 : ℝ) else 0) ≤ ∑ d ∈ n.divisors, lamP d := by
    intro n hn
    have hn_pos : 0 < n := by
      have := (Finset.mem_Icc.mp hn).1; omega
    have hpt := hpoint n hn_pos
    by_cases hmem : n ∈ SX
    · have hcond : ∀ q ∈ (Finset.Ico 2 z₁).filter (fun q => Nat.Prime q ∧ g q ≠ 0), ¬ q ∣ n :=
        (hcond_iff n hn_pos).mp (Finset.mem_filter.mp hmem).2
      have hle := hpt.2
      rw [if_pos hcond] at hle
      simpa [hmem] using hle
    · by_cases hcond : ∀ q ∈ (Finset.Ico 2 z₁).filter (fun q => Nat.Prime q ∧ g q ≠ 0), ¬ q ∣ n
      · have hmem' : n ∈ SX := by
          rw [Finset.mem_filter]
          exact ⟨hn, (hcond_iff n hn_pos).mpr hcond⟩
        exact absurd hmem' hmem
      · have hle := hpt.2
        rw [if_neg hcond] at hle
        simpa [hmem] using hle
  have hcard_le : (SX.card : ℝ) ≤
      ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, lamP d := by
    have hcard : (SX.card : ℝ) =
        ∑ n ∈ Finset.Icc 1 N, (if n ∈ SX then (1 : ℝ) else 0) := by
      have hPdef : ∀ n : ℕ, n ∈ SX ↔
          (n ∈ Finset.Icc 1 N ∧
            (∀ p : ℕ, Nat.Prime p → P ≤ (p : ℝ) → (p : ℝ) ≤ Q → ¬ p ∣ n)) := by
        intro n
        rw [show SX = (Finset.Icc 1 N).filter
            (fun n => ∀ p : ℕ, Nat.Prime p → P ≤ (p : ℝ) → (p : ℝ) ≤ Q → ¬ p ∣ n) from rfl]
        simp
      have hcardNat : SX.card =
          ∑ n ∈ Finset.Icc 1 N, if n ∈ SX then 1 else 0 := by
        rw [show SX = (Finset.Icc 1 N).filter
            (fun n => ∀ p : ℕ, Nat.Prime p → P ≤ (p : ℝ) → (p : ℝ) ≤ Q → ¬ p ∣ n) from rfl]
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn' : 1 ≤ n ∧ n ≤ N := Finset.mem_Icc.mp hn
        have hiff : n ∈ SX ↔
            (∀ p : ℕ, Nat.Prime p → P ≤ (p : ℝ) → (p : ℝ) ≤ Q → ¬ p ∣ n) := by
          rw [hPdef]
          simp [hn]
        by_cases h : (∀ p : ℕ, Nat.Prime p → P ≤ (p : ℝ) → (p : ℝ) ≤ Q → ¬ p ∣ n)
        · simp [h, hiff, hn']
        · simp [h, hiff, hn']
      rw [hcardNat]
      push_cast
      rfl
    rw [hcard]
    exact Finset.sum_le_sum hpoint_bound
  have hstep1 : (SX.card : ℝ) ≤
      ∑ d ∈ Finset.Icc 1 N, lamP d * ((N / d : ℕ) : ℝ) := by
    rw [← sum_divisors_swap N lamP]
    exact hcard_le
  have hD₀_le_N : D₀ ≤ (N : ℝ) := by
    have hsq : D₀ ^ 2 = X := by dsimp [D₀]; exact Real.sq_sqrt hXpos.le
    have hge2 : (2 : ℝ) ≤ D₀ := by
      dsimp [D₀]
      exact (Real.le_sqrt (by norm_num) hXpos.le).mpr (by norm_num; linarith)
    have hleX : D₀ ≤ X - 1 := by nlinarith
    have hfloor : X < (N : ℝ) + 1 := Nat.lt_floor_add_one X
    linarith
  have hterm : ∀ d ∈ Finset.Icc 1 N,
      lamP d * ((N / d : ℕ) : ℝ) ≤ lamP d * (X / (d : ℝ)) + 2 * |lamP d| := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have hNleX : (N : ℝ) ≤ X := Nat.floor_le (le_of_lt hXpos)
    have hdivle : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := Nat.cast_div_le
    have hNd_le : (N : ℝ) / (d : ℝ) ≤ X / (d : ℝ) :=
      div_le_div_of_nonneg_right hNleX hdpos.le
    have hdiff : X / (d : ℝ) - ((N / d : ℕ) : ℝ) ≤ 2 := by
      have hXltN : X < (N : ℝ) + 1 := Nat.lt_floor_add_one X
      have h1 : X / (d : ℝ) - (N : ℝ) / (d : ℝ) = (X - (N : ℝ)) / (d : ℝ) := by
        field_simp [hdpos.ne']
      have h2 : (X - (N : ℝ)) / (d : ℝ) < 1 := by
        rw [div_lt_one hdpos]
        have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
        linarith
      have hk1 : (N : ℝ) / (d : ℝ) < ((N / d : ℕ) : ℝ) + 1 := by
        rw [div_lt_iff₀ hdpos]
        have hdecomp := Nat.div_add_mod N d
        have hmod : N % d < d := Nat.mod_lt N (by omega : 0 < d)
        have hdecomp' : N = (N / d) * d + N % d := by
          rw [Nat.mul_comm d (N / d)] at hdecomp
          exact hdecomp.symm
        have hcast : (N : ℝ) = ((N / d : ℕ) : ℝ) * (d : ℝ) + ((N % d : ℕ) : ℝ) := by
          exact_mod_cast hdecomp'
        have hmodR : ((N % d : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast hmod
        nlinarith
      linarith
    have hbase : lamP d * ((N / d : ℕ) : ℝ) ≤
        lamP d * (X / (d : ℝ)) + |lamP d| * (X / (d : ℝ) - ((N / d : ℕ) : ℝ)) := by
      rcases le_or_lt 0 (lamP d) with hc | hc
      · have h1 : lamP d * ((N / d : ℕ) : ℝ) ≤ lamP d * (X / (d : ℝ)) :=
          mul_le_mul_of_nonneg_left (le_trans hdivle hNd_le) hc
        have hnn : 0 ≤ X / (d : ℝ) - ((N / d : ℕ) : ℝ) := by linarith
        have h2 : 0 ≤ |lamP d| * (X / (d : ℝ) - ((N / d : ℕ) : ℝ)) :=
          mul_nonneg (abs_nonneg _) hnn
        linarith
      · have h1 : lamP d * (X / (d : ℝ)) + |lamP d| * (X / (d : ℝ) - ((N / d : ℕ) : ℝ))
            = lamP d * ((N / d : ℕ) : ℝ) := by
          rw [abs_of_neg hc]
          ring
        linarith
    have habs1 : |lamP d| * (X / (d : ℝ) - ((N / d : ℕ) : ℝ)) ≤ 2 * |lamP d| := by
      calc |lamP d| * (X / (d : ℝ) - ((N / d : ℕ) : ℝ))
          ≤ |lamP d| * 2 := mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
        _ = 2 * |lamP d| := by ring
    linarith
  have hsubD : Finset.Icc 1 ⌊D₀⌋₊ ⊆ Finset.Icc 1 N := by
    intro d hd
    rw [Finset.mem_Icc] at hd ⊢
    refine ⟨hd.1, ?_⟩
    have hD₀_le_X : D₀ ≤ X := le_trans hD₀_le_N (Nat.floor_le hXpos.le)
    exact le_trans hd.2 (Nat.floor_mono hD₀_le_X)
  have hterm_eq : ∀ d ∈ Finset.Icc 1 N,
      lamP d * (X / (d : ℝ)) = X * (lamP d * g d) := by
    intro d hd
    by_cases hzero : lamP d = 0
    · simp [hzero]
    · have hsupp := hPsupp d hzero
      obtain ⟨hdpos, hdle, hsq, hprimes⟩ := hsupp
      have hdposR : (0 : ℝ) < d := by exact_mod_cast hdpos
      have hgd : g d = 1 / (d : ℝ) := by
        dsimp [g]
        have hw_eq : ∀ p ∈ d.primeFactors, w p = (1 : ℝ) / (p : ℝ) := by
          intro p hp
          have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
          have hgne : g p ≠ 0 := (hprimes p hpprime (Nat.dvd_of_mem_primeFactors hp)).2
          have hwne : w p ≠ 0 := by rwa [hw_prime p hpprime] at hgne
          have hPQp : P ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q := by
            by_contra hc
            exact hwne (by simp [w, hc])
          simp [w, hPQp.1, hPQp.2]
        have hstep : ∀ p ∈ d.primeFactors, (1 : ℝ)/(p : ℝ) = ((p : ℝ))⁻¹ := by
          intro p hp
          rw [one_div]
        rw [Finset.prod_congr rfl hw_eq, Finset.prod_congr rfl hstep,
          Finset.prod_inv_distrib, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq,
          one_div]
      have : lamP d * (X / (d : ℝ)) = X * (lamP d * (1 / (d : ℝ))) := by
        field_simp [hdposR.ne']
        ring
      rw [this, hgd]
  have hsum_support : ∑ d ∈ Finset.Icc 1 N, lamP d * (X / (d : ℝ)) =
      X * ∑ d ∈ Finset.Icc 1 ⌊D₀⌋₊, lamP d * g d := by
    calc ∑ d ∈ Finset.Icc 1 N, lamP d * (X / (d : ℝ))
        = ∑ d ∈ Finset.Icc 1 N, X * (lamP d * g d) := Finset.sum_congr rfl hterm_eq
      _ = X * ∑ d ∈ Finset.Icc 1 N, lamP d * g d := by rw [Finset.mul_sum]
      _ = X * ∑ d ∈ Finset.Icc 1 ⌊D₀⌋₊, lamP d * g d := by
            congr 1
            symm
            apply Finset.sum_subset hsubD
            intro d hdN hdnot
            have hzero : lamP d = 0 := by
              by_contra hne
              have hs := hPsupp d hne
              obtain ⟨hdpos, hdle, _, _⟩ := hs
              have hdlefloor : d ≤ ⌊D₀⌋₊ :=
                (Nat.le_floor_iff (le_of_lt hD₀pos)).mpr hdle
              exact hdnot (Finset.mem_Icc.mpr ⟨by omega, hdlefloor⟩)
            simp [hzero]
  have herr_le : ∑ d ∈ Finset.Icc 1 N, 2 * |lamP d| ≤ 2 * D₀ := by
    have h0 : ∑ d ∈ Finset.Icc 1 N, 2 * |lamP d| =
        2 * ∑ d ∈ Finset.Icc 1 N, |lamP d| := by rw [Finset.mul_sum]
    rw [h0]
    have hsum_abs : ∑ d ∈ Finset.Icc 1 N, |lamP d| =
        ∑ d ∈ Finset.Icc 1 ⌊D₀⌋₊, |lamP d| := by
      symm
      apply Finset.sum_subset hsubD
      intro d hdN hdnot
      have hzero : lamP d = 0 := by
        by_contra hne
        have hs := hPsupp d hne
        obtain ⟨hdpos, hdle, _, _⟩ := hs
        have hdlefloor : d ≤ ⌊D₀⌋₊ :=
          (Nat.le_floor_iff (le_of_lt hD₀pos)).mpr hdle
        exact hdnot (Finset.mem_Icc.mpr ⟨by omega, hdlefloor⟩)
      simp [hzero]
    rw [hsum_abs]
    calc 2 * ∑ d ∈ Finset.Icc 1 ⌊D₀⌋₊, |lamP d|
        ≤ 2 * ∑ d ∈ Finset.Icc 1 ⌊D₀⌋₊, (1 : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact Finset.sum_le_sum fun d _ => hPabs d
      _ = 2 * (⌊D₀⌋₊ : ℝ) := by simp
      _ ≤ 2 * D₀ := by
          have := Nat.floor_le (le_of_lt hD₀pos)
          linarith
  have hsum_ineq : ∑ d ∈ Finset.Icc 1 N, lamP d * ((N / d : ℕ) : ℝ) ≤
      X * ∑ d ∈ Finset.Icc 1 ⌊D₀⌋₊, lamP d * g d + 2 * D₀ := by
    calc ∑ d ∈ Finset.Icc 1 N, lamP d * ((N / d : ℕ) : ℝ)
        ≤ ∑ d ∈ Finset.Icc 1 N, (lamP d * (X / (d : ℝ)) + 2 * |lamP d|) :=
          Finset.sum_le_sum hterm
      _ = (∑ d ∈ Finset.Icc 1 N, lamP d * (X / (d : ℝ))) +
            ∑ d ∈ Finset.Icc 1 N, 2 * |lamP d| := Finset.sum_add_distrib
      _ ≤ X * ∑ d ∈ Finset.Icc 1 ⌊D₀⌋₊, lamP d * g d + 2 * D₀ := by
          rw [hsum_support]; linarith [herr_le]
  let SQ : Finset ℕ := (Finset.Icc 2 ⌊Q⌋₊).filter
    (fun p => Nat.Prime p ∧ P ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q)
  let PAll : ℝ := ∏ q ∈ (Finset.Ico 2 z₁).filter Nat.Prime, (1 - g q)
  have hPAll_eq : PAll = ∏ p ∈ SQ, (1 - (1 : ℝ)/(p : ℝ)) := by
    let Tset : Finset ℕ := (Finset.Ico 2 z₁).filter Nat.Prime
    have hcongr : ∀ q ∈ Tset, (1 - g q) =
        if P ≤ (q : ℝ) ∧ (q : ℝ) ≤ Q then (1 - (1 : ℝ)/(q : ℝ)) else 1 := by
      intro q hq
      have hqp : Nat.Prime q := (Finset.mem_filter.mp hq).2
      rw [hw_prime q hqp]
      dsimp [w]
      by_cases hc : P ≤ (q : ℝ) ∧ (q : ℝ) ≤ Q
      · simp [hc]
      · simp [hc]
    have h1 : PAll = ∏ q ∈ Tset.filter (fun q : ℕ => P ≤ (q : ℝ) ∧ (q : ℝ) ≤ Q),
        (1 - (1 : ℝ)/(q : ℝ)) := by
      dsimp [PAll]
      rw [Finset.prod_congr rfl hcongr, Finset.prod_ite]
      simp
    have hset : Tset.filter (fun q : ℕ => P ≤ (q : ℝ) ∧ (q : ℝ) ≤ Q) = SQ := by
      ext q
      dsimp only [Tset, SQ]
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨⟨h2, hqz⟩, hqp⟩, hPq, hqQ⟩
        exact ⟨⟨h2, (Nat.le_floor_iff (by linarith)).mpr hqQ⟩, hqp, hPq, hqQ⟩
      · rintro ⟨⟨h2, hqfloor⟩, hqp, hPq, hqQ⟩
        have hqQ' : (q : ℝ) ≤ Q := (Nat.le_floor_iff (by linarith : (0:ℝ) ≤ Q)).mp hqfloor
        have hqz : q < z₁ := by
          have : (q : ℝ) < (z₁ : ℝ) := lt_of_le_of_lt hqQ' hQ_lt_z₁
          exact_mod_cast this
        exact ⟨⟨⟨h2, hqz⟩, hqp⟩, hPq, hqQ⟩
    rw [h1, hset]
  have hProdBound' : PAll ≤ Cprod * (Real.log P / Real.log Q) := by
    rw [hPAll_eq]
    exact hProdBound P Q hP hPQ
  have hFLbound : ∑ d ∈ Finset.Icc 1 ⌊D₀⌋₊, lamP d * g d ≤
      Cprod * (Real.log P / Real.log Q) * (1 + Cfl) := by
    have hexp_le : Real.exp (-(Real.log D₀ / Real.log (z₁ : ℝ))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hlogD₀ : 0 ≤ Real.log D₀ := Real.log_nonneg hD₀ge1
      have hlogz₁ : 0 < Real.log (z₁ : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < z₁))
      have : 0 ≤ Real.log D₀ / Real.log (z₁ : ℝ) := div_nonneg hlogD₀ hlogz₁.le
      linarith
    have hprod_nonneg : 0 ≤ PAll := by
      dsimp [PAll]
      refine Finset.prod_nonneg fun q hq => ?_
      have hqprime : Nat.Prime q := (Finset.mem_filter.mp hq).2
      have hgq := hgprime q hqprime
      linarith [hgq.1, hgq.2]
    calc ∑ d ∈ Finset.Icc 1 ⌊D₀⌋₊, lamP d * g d
        ≤ PAll * (1 + Cfl * Real.exp (-(Real.log D₀ / Real.log (z₁ : ℝ)))) := hsumP
      _ ≤ PAll * (1 + Cfl) := by
          apply mul_le_mul_of_nonneg_left _ hprod_nonneg
          have hCterm : Cfl * Real.exp (-(Real.log D₀ / Real.log (z₁ : ℝ))) ≤ Cfl := by
            have := mul_le_mul_of_nonneg_left hexp_le hCfl0
            simpa using this
          linarith
      _ ≤ (Cprod * (Real.log P / Real.log Q)) * (1 + Cfl) :=
          mul_le_mul_of_nonneg_right hProdBound' (by linarith [hCfl0])
      _ = Cprod * (Real.log P / Real.log Q) * (1 + Cfl) := by ring
  have hlogQ_le_t : Real.log Q ≤ t := by
    have hQpos : 0 < Q := by linarith
    have h := Real.log_le_log hQpos hQexp
    simpa [t] using h
  have hratio_lower : (9 / 10 : ℝ) / t ≤ Real.log P / Real.log Q := by
    have h9 : (9 / 10 : ℝ) ≤ Real.log P := by linarith [hlogP09]
    calc (9 / 10 : ℝ) / t ≤ (9 / 10 : ℝ) / Real.log Q :=
          div_le_div_of_nonneg_left (by norm_num) hlogQ0 hlogQ_le_t
      _ ≤ Real.log P / Real.log Q := div_le_div_of_nonneg_right h9 hlogQ0.le
  have hlogX_le_half : Real.log X ≤ X / 2 := by
    have hy : (2 : ℝ) ≤ Real.sqrt X :=
      (Real.le_sqrt (by norm_num) hXpos.le).mpr (by norm_num; linarith)
    have hlogsqrt : Real.log (Real.sqrt X) ≤ Real.sqrt X - 1 :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hXpos)
    have hlog_eq : Real.log X = 2 * Real.log (Real.sqrt X) := by
      have hsq : Real.sqrt X ^ 2 = X := Real.sq_sqrt hXpos.le
      calc Real.log X = Real.log (Real.sqrt X ^ 2) := by rw [hsq]
        _ = 2 * Real.log (Real.sqrt X) := by rw [Real.log_pow]; norm_num
    have hsq' : Real.sqrt X ^ 2 = X := Real.sq_sqrt hXpos.le
    nlinarith [hlogsqrt, hlog_eq, hy, hsq']
  have ht_le_sqrt : t ≤ (9 / 10) * Real.sqrt X := by
    have h := (Real.sqrt_le_iff (x := Real.log X) (y := (9 / 10) * Real.sqrt X)).mpr
      ⟨by positivity, by
        rw [mul_pow, Real.sq_sqrt hXpos.le]
        nlinarith [hlogX_le_half]⟩
    exact h
  have hD_le : D₀ ≤ X * (Real.log P / Real.log Q) := by
    have h1 : D₀ ≤ X * ((9 / 10) / t) := by
      dsimp [D₀]
      have htmp : Real.sqrt X ≤ (X * (9 / 10)) / t := by
        rw [le_div_iff₀ htpos]
        have := mul_le_mul_of_nonneg_right ht_le_sqrt (Real.sqrt_nonneg X)
        nlinarith [Real.sq_sqrt hXpos.le]
      have heq : (X * (9 / 10)) / t = X * ((9 / 10) / t) := by
        field_simp [htpos.ne']
      linarith
    have h2 : X * ((9 / 10) / t) ≤ X * (Real.log P / Real.log Q) :=
      mul_le_mul_of_nonneg_left hratio_lower hXpos.le
    linarith
  have hmain : (SX.card : ℝ) ≤ Cprod * (1 + Cfl) * X * (Real.log P / Real.log Q) + 2 * D₀ := by
    calc (SX.card : ℝ) ≤ ∑ d ∈ Finset.Icc 1 N, lamP d * ((N / d : ℕ) : ℝ) := hstep1
      _ ≤ X * ∑ d ∈ Finset.Icc 1 ⌊D₀⌋₊, lamP d * g d + 2 * D₀ := hsum_ineq
      _ ≤ X * (Cprod * (Real.log P / Real.log Q) * (1 + Cfl)) + 2 * D₀ := by
          have := mul_le_mul_of_nonneg_left hFLbound hXpos.le
          linarith
      _ = Cprod * (1 + Cfl) * X * (Real.log P / Real.log Q) + 2 * D₀ := by ring
  calc (SX.card : ℝ) ≤ Cprod * (1 + Cfl) * X * (Real.log P / Real.log Q) + 2 * D₀ := hmain
    _ ≤ Cprod * (1 + Cfl) * X * (Real.log P / Real.log Q) +
          2 * (X * (Real.log P / Real.log Q)) := by
        linarith [hD_le]
    _ = (Cprod * (1 + Cfl) + 2) * (Real.log P / Real.log Q) * X := by ring

/-- `1 ≤ log 10`. -/
private lemma one_le_log_ten : (1 : ℝ) ≤ Real.log 10 := by
  have h10 : (0 : ℝ) < 10 := by norm_num
  have hsq : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt h10.le
  have hge2 : (2 : ℝ) ≤ Real.sqrt 10 :=
    (Real.le_sqrt (by norm_num) h10.le).mpr (by norm_num)
  have hpos : 0 < Real.sqrt 10 := by linarith
  have h1 := one_sub_inv_le_log hpos
  have hinv : (Real.sqrt 10)⁻¹ ≤ 1 / 2 := by
    have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hge2
    simpa [one_div] using this
  have hlog_eq : Real.log 10 = 2 * Real.log (Real.sqrt 10) := by
    calc Real.log 10 = Real.log (Real.sqrt 10 ^ 2) := by rw [hsq]
      _ = 2 * Real.log (Real.sqrt 10) := by rw [Real.log_pow]; norm_num
  linarith

private lemma logQ1_ge_one {P₁ Q₁ : ℝ} (hP : 10 < P₁) (hPQ : P₁ < Q₁) :
    (1 : ℝ) ≤ Real.log Q₁ :=
  le_trans one_le_log_ten (Real.log_le_log (by norm_num) (by linarith))

private lemma mrtP_ge_P₁ {P₁ Q₁ : ℝ} (hP : 10 < P₁) (hPQ : P₁ < Q₁) :
    ∀ j : ℕ, 1 ≤ j → P₁ ≤ mrtP P₁ Q₁ j := by
  intro j hj
  have hP0 : 0 < P₁ := by linarith
  have hL1 : 1 ≤ Real.log Q₁ := logQ1_ge_one hP hPQ
  have hA0 : 0 ≤ Real.log P₁ := Real.log_nonneg (by linarith : 1 ≤ P₁)
  rcases eq_or_lt_of_le hj with rfl | hj2
  · simp [mrtP_one]
  · rw [mrtP_of_two_le hj2, ← Real.exp_log hP0]
    apply Real.exp_le_exp.mpr
    have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    have hbase1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hpow1 : (1 : ℝ) ≤ (j : ℝ) ^ (4 * j) := one_le_pow₀ hbase1
    have hpow2 : (1 : ℝ) ≤ (Real.log Q₁) ^ (j - 1) := one_le_pow₀ hL1
    have hprod1 : (1 : ℝ) ≤ (j : ℝ) ^ (4 * j) * (Real.log Q₁) ^ (j - 1) := by
      have := mul_le_mul hpow1 hpow2 (by norm_num : (0 : ℝ) ≤ 1)
        (by positivity : (0 : ℝ) ≤ (j : ℝ) ^ (4 * j))
      simpa using this
    have := mul_le_mul_of_nonneg_right hprod1 hA0
    simpa [one_mul] using this

private lemma mrtQ_ge_Q₁ {P₁ Q₁ : ℝ} (hP : 10 < P₁) (hPQ : P₁ < Q₁) :
    ∀ j : ℕ, 1 ≤ j → Q₁ ≤ mrtQ P₁ Q₁ j := by
  intro j hj
  have hQ0 : 0 < Q₁ := by linarith
  have hLpos : 0 < Real.log Q₁ := Real.log_pos (by linarith)
  have hL1 : 1 ≤ Real.log Q₁ := logQ1_ge_one hP hPQ
  rcases eq_or_lt_of_le hj with rfl | hj2
  · simp [mrtQ_one]
  · have hmain : Real.log Q₁ ≤ (j : ℝ) ^ (4 * j + 2) * (Real.log Q₁) ^ j := by
      have hbase1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      have hpow1 : (1 : ℝ) ≤ (j : ℝ) ^ (4 * j + 2) := one_le_pow₀ hbase1
      have hLpow : (1 : ℝ) ≤ (Real.log Q₁) ^ (j - 1) := one_le_pow₀ hL1
      have hLpowj : Real.log Q₁ ≤ (Real.log Q₁) ^ j := by
        calc Real.log Q₁ = Real.log Q₁ * 1 := by ring
          _ ≤ Real.log Q₁ * (Real.log Q₁) ^ (j - 1) :=
              mul_le_mul_of_nonneg_left hLpow hLpos.le
          _ = (Real.log Q₁) ^ j := by
              conv_rhs => rw [show j = (j - 1) + 1 by omega]
              rw [pow_succ]
              ring
      calc Real.log Q₁ ≤ (Real.log Q₁) ^ j := hLpowj
        _ = 1 * (Real.log Q₁) ^ j := by ring
        _ ≤ (j : ℝ) ^ (4 * j + 2) * (Real.log Q₁) ^ j :=
            mul_le_mul_of_nonneg_right hpow1 (by positivity)
    calc Q₁ = Real.exp (Real.log Q₁) := (Real.exp_log hQ0).symm
      _ ≤ Real.exp ((j : ℝ) ^ (4 * j + 2) * (Real.log Q₁) ^ j) :=
          Real.exp_le_exp.mpr hmain
      _ = mrtQ P₁ Q₁ j := by rw [mrtQ_of_two_le hj2]

private lemma mrtP_lt_mrtQ {P₁ Q₁ : ℝ} (hP : 10 < P₁) (hPQ : P₁ < Q₁) :
    ∀ j : ℕ, 1 ≤ j → mrtP P₁ Q₁ j < mrtQ P₁ Q₁ j := by
  intro j hj
  rcases eq_or_lt_of_le hj with rfl | hj2
  · simpa using hPQ
  · rw [mrtP_of_two_le hj2, mrtQ_of_two_le hj2]
    apply Real.exp_lt_exp.mpr
    have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hLpos : 0 < Real.log Q₁ := Real.log_pos (by linarith)
    have hApos : 0 < Real.log P₁ := Real.log_pos (by linarith)
    have hAltL : Real.log P₁ < Real.log Q₁ := Real.log_lt_log (by linarith) hPQ
    have hsq : (1 : ℝ) ≤ (j : ℝ) ^ 2 := one_le_pow₀ hj1
    have hLle : Real.log Q₁ ≤ (j : ℝ) ^ 2 * Real.log Q₁ := by
      calc Real.log Q₁ = 1 * Real.log Q₁ := by ring
        _ ≤ (j : ℝ) ^ 2 * Real.log Q₁ := mul_le_mul_of_nonneg_right hsq hLpos.le
    have hA_lt : Real.log P₁ < (j : ℝ) ^ 2 * Real.log Q₁ := lt_of_lt_of_le hAltL hLle
    have hpowpos : 0 < (j : ℝ) ^ (4 * j) := pow_pos hjpos _
    have hLpowpos : 0 < (Real.log Q₁) ^ (j - 1) := pow_pos hLpos _
    have hCpos : 0 < (j : ℝ) ^ (4 * j) * (Real.log Q₁) ^ (j - 1) :=
      mul_pos hpowpos hLpowpos
    have hLaj : (Real.log Q₁) ^ j = (Real.log Q₁) ^ (j - 1) * Real.log Q₁ := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega]
      rw [pow_succ]
    have hjaj : (j : ℝ) ^ (4 * j + 2) = (j : ℝ) ^ (4 * j) * (j : ℝ) ^ 2 := by
      rw [pow_add]
    rw [hLaj, hjaj]
    calc (j : ℝ) ^ (4 * j) * (Real.log Q₁) ^ (j - 1) * Real.log P₁
        < (j : ℝ) ^ (4 * j) * (Real.log Q₁) ^ (j - 1) * ((j : ℝ) ^ 2 * Real.log Q₁) :=
          mul_lt_mul_of_pos_left hA_lt hCpos
      _ = (j : ℝ) ^ (4 * j) * (j : ℝ) ^ 2 * ((Real.log Q₁) ^ (j - 1) * Real.log Q₁) := by
          ring

private lemma mrtQ_mono {P₁ Q₁ : ℝ} (hP : 10 < P₁) (hPQ : P₁ < Q₁) :
    ∀ {j k : ℕ}, 1 ≤ j → j ≤ k → mrtQ P₁ Q₁ j ≤ mrtQ P₁ Q₁ k := by
  intro j k hj hjk
  have hL1 : 1 ≤ Real.log Q₁ := logQ1_ge_one hP hPQ
  rcases eq_or_lt_of_le hj with rfl | hj2
  · exact mrtQ_ge_Q₁ hP hPQ k (le_trans (by omega) hjk)
  · have hk2 : 2 ≤ k := le_trans hj2 hjk
    rw [mrtQ_of_two_le hj2, mrtQ_of_two_le hk2]
    apply Real.exp_le_exp.mpr
    have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    have hjkR : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
    have hexp_le : 4 * j + 2 ≤ 4 * k + 2 := by omega
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have hpow_le : (j : ℝ) ^ (4 * j + 2) ≤ (k : ℝ) ^ (4 * k + 2) := by
      calc (j : ℝ) ^ (4 * j + 2) ≤ (k : ℝ) ^ (4 * j + 2) :=
            pow_le_pow_left₀ hjpos.le hjkR _
        _ ≤ (k : ℝ) ^ (4 * k + 2) := pow_le_pow_right₀ hk1 hexp_le
    have hLpow_le : (Real.log Q₁) ^ j ≤ (Real.log Q₁) ^ k :=
      pow_le_pow_right₀ hL1 hjk
    have h1 : 0 ≤ (j : ℝ) ^ (4 * j + 2) := by positivity
    have h2 : 0 ≤ (Real.log Q₁) ^ j := by positivity
    exact mul_le_mul hpow_le hLpow_le h2 (by positivity)

private lemma log_mrtP_div_log_mrtQ {P₁ Q₁ : ℝ} (hP : 10 < P₁) (hPQ : P₁ < Q₁) :
    ∀ j : ℕ, 1 ≤ j →
      Real.log (mrtP P₁ Q₁ j) / Real.log (mrtQ P₁ Q₁ j)
        = (Real.log P₁ / Real.log Q₁) / (j : ℝ) ^ 2 := by
  intro j hj
  have hPpos : 0 < P₁ := by linarith
  have hQpos : 0 < Q₁ := by linarith
  have hApos : 0 < Real.log P₁ := Real.log_pos (by linarith)
  have hLpos : 0 < Real.log Q₁ := Real.log_pos (by linarith)
  rcases eq_or_lt_of_le hj with rfl | hj2
  · simp [mrtP_one, mrtQ_one]
  · rw [mrtP_of_two_le hj2, mrtQ_of_two_le hj2, Real.log_exp, Real.log_exp]
    have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    have hLpow_pos : 0 < (Real.log Q₁) ^ (j - 1) := pow_pos hLpos _
    have hLaj : (Real.log Q₁) ^ j = (Real.log Q₁) ^ (j - 1) * Real.log Q₁ := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega]
      rw [pow_succ]
    have hjaj : (j : ℝ) ^ (4 * j + 2) = (j : ℝ) ^ (4 * j) * (j : ℝ) ^ 2 := by
      rw [pow_add]
    rw [hLaj, hjaj]
    field_simp [hApos.ne', hLpos.ne', hLpow_pos.ne', hjpos.ne']
    ring

private lemma mrtJ_one_le {P₁ Q₁ X₀ : ℝ}
    (hQ : Q₁ ≤ Real.exp (Real.sqrt (Real.log X₀))) :
    1 ≤ mrtJ P₁ Q₁ X₀ := by
  classical
  have hB : 1 ≤ Nat.ceil (Real.exp (Real.sqrt (Real.log X₀))) + 1 := by omega
  have hpred : mrtQ P₁ Q₁ 1 ≤ Real.exp (Real.sqrt (Real.log X₀)) := by
    simpa using hQ
  dsimp [mrtJ]
  exact Nat.le_findGreatest hB hpred

private lemma mrtQ_mrtJ_le {P₁ Q₁ X₀ : ℝ}
    (hQ : Q₁ ≤ Real.exp (Real.sqrt (Real.log X₀))) :
    mrtQ P₁ Q₁ (mrtJ P₁ Q₁ X₀) ≤ Real.exp (Real.sqrt (Real.log X₀)) := by
  classical
  have hB : 1 ≤ Nat.ceil (Real.exp (Real.sqrt (Real.log X₀))) + 1 := by omega
  have hpred : mrtQ P₁ Q₁ 1 ≤ Real.exp (Real.sqrt (Real.log X₀)) := by
    simpa using hQ
  dsimp [mrtJ]
  exact Nat.findGreatest_spec
    (P := fun j => mrtQ P₁ Q₁ j ≤ Real.exp (Real.sqrt (Real.log X₀))) hB hpred

/-- `∑_{j=1}^J 1/j² ≤ 2`. -/
private lemma sum_inv_sq_Icc_le_two (J : ℕ) :
    ∑ j ∈ Finset.Icc 1 J, (1 : ℝ) / (j : ℝ) ^ 2 ≤ 2 := by
  rcases Nat.eq_zero_or_pos J with hJ | hJ
  · subst J
    simp
  · have strong : ∀ n : ℕ, 1 ≤ n →
        ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / (j : ℝ) ^ 2 ≤ 2 - 1 / (n : ℝ) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base =>
          norm_num
      | succ n hn ih =>
          have hIcc : Finset.Icc 1 (n + 1) = Finset.Icc 1 n ∪ {n + 1} := by
            ext x
            simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]
            omega
          have hnot : n + 1 ∉ Finset.Icc 1 n := by
            simp only [Finset.mem_Icc]; omega
          rw [hIcc, Finset.sum_union (Finset.disjoint_singleton_right.mpr hnot)]
          simp only [Finset.sum_singleton]
          have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          have hn1pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
          have hstep : (1 : ℝ) / ((n : ℝ) + 1) ^ 2 ≤ 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) := by
            have h1 : (1 : ℝ) / ((n : ℝ) + 1) ^ 2 ≤ 1 / ((n : ℝ) * ((n : ℝ) + 1)) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith
            have h2 : (1 : ℝ) / ((n : ℝ) * ((n : ℝ) + 1)) =
                1 / (n : ℝ) - 1 / ((n : ℝ) + 1) := by
              field_simp [hnpos.ne', hn1pos.ne']
            linarith
          have hcalc : 2 - 1 / (n : ℝ) + 1 / ((n : ℝ) + 1) ^ 2 ≤ 2 - 1 / ((n : ℝ) + 1) := by
            linarith
          have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
          rw [hcast]
          linarith
    exact le_trans (strong J hJ) (by
      have hpos : 0 < (J : ℝ) := by exact_mod_cast hJ
      have : 0 ≤ 1 / (J : ℝ) := by positivity
      linarith)

/-- MRT Lemma 2.2 (`arXiv:1503.05121v3`, pp. 8–9): for `10 < P₁ < Q₁ ≤ X`,
`√X ≤ X₀ ≤ X` and `Q₁ ≤ exp(√(log X₀))`, the number of `1 ≤ n ≤ X` without a
prime factor in some interval `[P_j, Q_j]` (`1 ≤ j ≤ J`) is `≪ (log P₁ / log Q₁) X`. -/
def TypicalDensityStatement : Prop := by
  classical
  exact
    ∃ C : ℝ, 0 < C ∧ ∃ X₁ : ℝ, 1 ≤ X₁ ∧
      ∀ (X P₁ Q₁ X₀ : ℝ),
        X₁ ≤ X → 10 < P₁ → P₁ < Q₁ → Q₁ ≤ X →
        Real.sqrt X ≤ X₀ → X₀ ≤ X →
        Q₁ ≤ Real.exp (Real.sqrt (Real.log X₀)) →
        (((Finset.Icc 1 ⌊X⌋₊).filter
            (fun n => ¬ HasTypicalFactors (mrtP P₁ Q₁) (mrtQ P₁ Q₁)
              (mrtJ P₁ Q₁ X₀) n)).card : ℝ)
          ≤ C * (Real.log P₁ / Real.log Q₁) * X

/-- MRT Lemma 2.2. -/
theorem typical_factorization_density : TypicalDensityStatement := by
  classical
  obtain ⟨C₂, hC₂pos, X₂, hX₂1, hSieve⟩ := sieve_count_le
  refine ⟨2 * C₂, by positivity, max X₂ 4, ?_, ?_⟩
  · exact le_trans (by norm_num : (1 : ℝ) ≤ 4) (le_max_right _ _)
  intro X P₁ Q₁ X₀ hX hP1 hPQ1 hQ1X hsqrtX hX0X hQexp
  have hX2 : X₂ ≤ X := le_trans (le_max_left _ _) hX
  have hX4 : 4 ≤ X := le_trans (le_max_right _ _) hX
  have hXpos : 0 < X := by linarith
  have hP1pos : 0 < P₁ := by linarith
  have hQ1pos : 0 < Q₁ := by linarith
  have hlogP1 : 0 < Real.log P₁ := Real.log_pos (by linarith)
  have hlogQ1 : 0 < Real.log Q₁ := Real.log_pos (by linarith)
  -- `X₀ > 0` and `X₀ > 1` follow from the lower bound `10 < Q₁ ≤ exp(√(log X₀))`
  have hX0pos : 0 < X₀ := lt_of_lt_of_le (Real.sqrt_pos.mpr hXpos) hsqrtX
  have hX0_gt1 : 1 < X₀ := by
    have h1 : (1 : ℝ) < Real.exp (Real.sqrt (Real.log X₀)) := by linarith
    have h2 : Real.exp 0 < Real.exp (Real.sqrt (Real.log X₀)) := by simpa using h1
    have h3 : (0 : ℝ) < Real.sqrt (Real.log X₀) := by
      have := (Real.exp_lt_exp).mp h2
      simpa using this
    have h4 : 0 < Real.log X₀ := Real.sqrt_pos.mp h3
    exact (Real.log_pos_iff hX0pos.le).mp h4
  let P : ℕ → ℝ := mrtP P₁ Q₁
  let Q : ℕ → ℝ := mrtQ P₁ Q₁
  let J : ℕ := mrtJ P₁ Q₁ X₀
  have hJ1 : 1 ≤ J := by
    dsimp [J]
    exact mrtJ_one_le hQexp
  have hQJ : Q J ≤ Real.exp (Real.sqrt (Real.log X₀)) := by
    dsimp [J, Q]
    exact mrtQ_mrtJ_le hQexp
  have hQexpX : Real.exp (Real.sqrt (Real.log X₀)) ≤
      Real.exp (Real.sqrt (Real.log X)) := by
    apply Real.exp_le_exp.mpr
    apply Real.sqrt_le_sqrt
    exact Real.log_le_log hX0pos hX0X
  let Scomp : Finset ℕ := (Finset.Icc 1 ⌊X⌋₊).filter
    (fun n => ¬ HasTypicalFactors P Q J n)
  let Nj : ℕ → Finset ℕ := fun j => (Finset.Icc 1 ⌊X⌋₊).filter
    (fun n => ∀ p : ℕ, Nat.Prime p → P j ≤ (p : ℝ) → (p : ℝ) ≤ Q j → ¬ p ∣ n)
  change (Scomp.card : ℝ) ≤ (2 * C₂) * (Real.log P₁ / Real.log Q₁) * X
  have hsubset : Scomp ⊆ (Finset.Icc 1 J).biUnion Nj := by
    intro n hn
    have hnIcc : n ∈ Finset.Icc 1 ⌊X⌋₊ := (Finset.mem_filter.mp hn).1
    have hnot : ¬ HasTypicalFactors P Q J n := (Finset.mem_filter.mp hn).2
    rw [Finset.mem_biUnion]
    by_contra hnone
    push_neg at hnone
    apply hnot
    intro j hj
    have hnj : n ∉ Nj j := hnone j hj
    have hcond : ¬ (∀ p : ℕ, Nat.Prime p → P j ≤ (p : ℝ) → (p : ℝ) ≤ Q j → ¬ p ∣ n) := by
      intro hc
      exact hnj (Finset.mem_filter.mpr ⟨hnIcc, hc⟩)
    push_neg at hcond
    obtain ⟨p, hp, hPp, hpQ, hdiv⟩ := hcond
    exact ⟨p, hp, hdiv, hPp, hpQ⟩
  have hNj_le : ∀ j ∈ Finset.Icc 1 J,
      ((Nj j).card : ℝ) ≤ C₂ * (Real.log (P j) / Real.log (Q j)) * X := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjJ : j ≤ J := (Finset.mem_Icc.mp hj).2
    have hP10 : 10 < P j := by
      dsimp [P]
      exact lt_of_lt_of_le hP1 (mrtP_ge_P₁ hP1 hPQ1 j hj1)
    have hPQj : P j < Q j := by
      dsimp [P, Q]
      exact mrtP_lt_mrtQ hP1 hPQ1 j hj1
    have hQj_le : Q j ≤ Real.exp (Real.sqrt (Real.log X)) := by
      have hle : Q j ≤ Q J := by
        dsimp [Q]
        exact mrtQ_mono hP1 hPQ1 hj1 hjJ
      exact le_trans (le_trans hle hQJ) hQexpX
    dsimp [Nj, P, Q]
    exact hSieve X (mrtP P₁ Q₁ j) (mrtQ P₁ Q₁ j) hX2 hP10 hPQj hQj_le
  have hcard_union : (Scomp.card : ℝ) ≤
      ∑ j ∈ Finset.Icc 1 J, ((Nj j).card : ℝ) := by
    have h1 : Scomp.card ≤ ((Finset.Icc 1 J).biUnion Nj).card :=
      Finset.card_le_card hsubset
    have h2 : ((Finset.Icc 1 J).biUnion Nj).card ≤
        ∑ j ∈ Finset.Icc 1 J, (Nj j).card := Finset.card_biUnion_le
    exact_mod_cast (le_trans h1 h2)
  have hsum_le : (Scomp.card : ℝ) ≤
      ∑ j ∈ Finset.Icc 1 J, C₂ * (Real.log (P j) / Real.log (Q j)) * X :=
    le_trans hcard_union (Finset.sum_le_sum hNj_le)
  have hsum_formula : ∑ j ∈ Finset.Icc 1 J,
        C₂ * (Real.log (P j) / Real.log (Q j)) * X
      = C₂ * (Real.log P₁ / Real.log Q₁) * X *
          ∑ j ∈ Finset.Icc 1 J, (1 : ℝ) / (j : ℝ) ^ 2 := by
    have hterm : ∀ j ∈ Finset.Icc 1 J,
        C₂ * (Real.log (P j) / Real.log (Q j)) * X
          = C₂ * (Real.log P₁ / Real.log Q₁) * X * ((1 : ℝ) / (j : ℝ) ^ 2) := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hlog := log_mrtP_div_log_mrtQ hP1 hPQ1 j hj1
      dsimp [P, Q] at hlog ⊢
      rw [hlog]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hcoef_nonneg : 0 ≤ C₂ * (Real.log P₁ / Real.log Q₁) * X := by
    have hratio : 0 ≤ Real.log P₁ / Real.log Q₁ := div_nonneg hlogP1.le hlogQ1.le
    have hC2 : 0 ≤ C₂ := le_of_lt hC₂pos
    have hX0 : 0 ≤ X := le_of_lt hXpos
    positivity
  calc (Scomp.card : ℝ)
      ≤ C₂ * (Real.log P₁ / Real.log Q₁) * X *
          ∑ j ∈ Finset.Icc 1 J, (1 : ℝ) / (j : ℝ) ^ 2 := by
        rw [← hsum_formula]
        exact hsum_le
    _ ≤ C₂ * (Real.log P₁ / Real.log Q₁) * X * 2 :=
        mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le_two J) hcoef_nonneg
    _ = (2 * C₂) * (Real.log P₁ / Real.log Q₁) * X := by ring

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.TypicalDensity
