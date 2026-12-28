import Mathlib
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare.Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare.PrimeLargeValue.WellSpaced
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.SmoothCountAux.Regimes

/-!
# MR §4 Lemmas 8 and 11 (prime large-value theorem and Halász inequality for primes)

This module proves `DirichletLargeValueStatement → PrimeLargeValueStatement` for card `M02D7C2`:
- `prime_poly_large_value`: MR Lemma 8 (`PrimePolyLargeValueStatement`), deduced from
  `WellSpacedLargeValueStatement` (MR Lemma 7) by raising the prime Dirichlet polynomial
  `mrPrimeDyadicPoly a P t` to the power `k = ⌈log T / log P⌉` (or `k = 1` when `P > T`),
  bounding ordered prime factorizations by `k!`, and applying Chebyshev's bound
  `chebyshevTheta_le_real` to `∑_{P ≤ p ≤ 2P} p⁻²`.
- `halasz_primes`: MR Lemma 11 (`HalaszPrimesStatement`), proved via Cauchy–Schwarz on the
  `p⁻¹`-weighted prime Dirichlet polynomial `mrPrimeDyadicPoly`.
-/

noncomputable section

open scoped BigOperators Classical
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare

private def primeDyadicFinset (P : ℝ) : Finset ℕ :=
  (Finset.Icc 2 ⌊2 * P⌋₊).filter
    (fun p => Nat.Prime p ∧ P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * P)

private lemma mem_primeDyadicFinset {P : ℝ} {p : ℕ} (hp : p ∈ primeDyadicFinset P) :
    Nat.Prime p ∧ P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * P ∧ 2 ≤ p := by
  simp only [primeDyadicFinset, Finset.mem_filter, Finset.mem_Icc] at hp
  exact ⟨hp.2.1, hp.2.2.1, hp.2.2.2, hp.1.1⟩

private lemma mrPrimeDyadicPoly_eq (a : ℕ → ℂ) (P t : ℝ) :
    mrPrimeDyadicPoly a P t =
      ∑ p ∈ primeDyadicFinset P,
        a p / (p : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I) := by
  rfl

private lemma card_well_spaced_le (T : ℝ) (S : Finset ℝ) (hT : 0 ≤ T)
    (hS_bd : ∀ t ∈ S, |t| ≤ T)
    (hS_sep : ∀ t ∈ S, ∀ r ∈ S, t ≠ r → 1 ≤ |t - r|) :
    (S.card : ℝ) ≤ 2 * T + 1 :=
  PrimeLargeValue.card_well_spaced_le T S hT hS_bd hS_sep

private lemma norm_natCast_cpow_one_add_mul_I (n : ℕ) (hn : 0 < n) (t : ℝ) :
    ‖(n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)‖ = (n : ℝ) := by
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [Complex.norm_natCast_cpow_of_pos hn]
  simp [Real.rpow_one]

private lemma inv_natCast_cpow_one_add_mul_I (n : ℕ) (hn : 0 < n) (t : ℝ) :
    ((n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I))⁻¹ =
      (n : ℂ)⁻¹ * Complex.exp (((-t : ℝ) : ℂ) * (Real.log (n : ℝ) : ℂ) * Complex.I) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Complex.cpow_def_of_ne_zero hn_ne]
  rw [← Complex.exp_neg]
  have hlog : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log hn_pos.le]
  rw [hlog]
  have hexp_inv : (n : ℂ)⁻¹ = Complex.exp (-(Real.log (n : ℝ) : ℂ)) := by
    rw [Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hn_pos, Complex.ofReal_natCast]
  rw [hexp_inv, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-! ## Part 1: Halász inequality for primes (MR Lemma 11) -/

private lemma sum_log_div_sq_le_two (P : ℝ) (hP : 2 ≤ P) :
    ∑ p ∈ primeDyadicFinset P, Real.log (p : ℝ) / (p : ℝ) ^ 2 ≤ 2 := by
  have hPpos : 0 < P := by linarith
  have hterm : ∀ p ∈ primeDyadicFinset P, Real.log (p : ℝ) / (p : ℝ) ^ 2 ≤ 1 / P := by
    intro p hp
    rcases mem_primeDyadicFinset hp with ⟨_, hPl, hp2P, hp2⟩
    have hppos : (0 : ℝ) < (p : ℝ) := by positivity
    have hlogp : Real.log (p : ℝ) ≤ P := by
      have h1 : Real.log (p : ℝ) ≤ Real.log (2 * P) := Real.log_le_log hppos hp2P
      have h2 : Real.log (2 * P) = Real.log 2 + Real.log P :=
        Real.log_mul (by norm_num) hPpos.ne'
      have h3 : Real.log 2 ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
      have h4 : Real.log P ≤ P - 1 := Real.log_le_sub_one_of_pos hPpos
      linarith
    have hsq : P ^ 2 ≤ (p : ℝ) ^ 2 := by nlinarith
    calc Real.log (p : ℝ) / (p : ℝ) ^ 2
        ≤ P / P ^ 2 := by
          apply div_le_div₀ hPpos.le hlogp (by positivity) hsq
      _ = 1 / P := by field_simp; ring
  have hsum : ∑ p ∈ primeDyadicFinset P, Real.log (p : ℝ) / (p : ℝ) ^ 2 ≤
      ((primeDyadicFinset P).card : ℝ) * (1 / P) := by
    calc ∑ p ∈ primeDyadicFinset P, Real.log (p : ℝ) / (p : ℝ) ^ 2
        ≤ ∑ _p ∈ primeDyadicFinset P, (1 / P) := Finset.sum_le_sum hterm
      _ = ((primeDyadicFinset P).card : ℝ) * (1 / P) := by
          simp
  have hcard_le : ((primeDyadicFinset P).card : ℝ) ≤ 2 * P := by
    have hsub : primeDyadicFinset P ⊆ Finset.Icc 2 ⌊2 * P⌋₊ := Finset.filter_subset _ _
    have hc1 : (primeDyadicFinset P).card ≤ (Finset.Icc 2 ⌊2 * P⌋₊).card :=
      Finset.card_le_card hsub
    have hc2 : (Finset.Icc 2 ⌊2 * P⌋₊).card ≤ ⌊2 * P⌋₊ := by
      rw [Nat.card_Icc]
      omega
    have hc3 : ((primeDyadicFinset P).card : ℝ) ≤ (⌊2 * P⌋₊ : ℝ) := by
      exact_mod_cast hc1.trans hc2
    exact hc3.trans (Nat.floor_le (by linarith))
  calc ∑ p ∈ primeDyadicFinset P, Real.log (p : ℝ) / (p : ℝ) ^ 2
      ≤ ((primeDyadicFinset P).card : ℝ) * (1 / P) := hsum
    _ ≤ (2 * P) * (1 / P) := by
        exact mul_le_mul_of_nonneg_right hcard_le (by positivity)
    _ = 2 := by field_simp

private lemma halasz_primes : HalaszPrimesStatement := by
  refine ⟨17, by norm_num, ?_⟩
  intro a P T S hP hT hS_bd hS_sep
  have hPpos : 0 < P := by linarith
  have hTpos : 0 < T := by linarith
  set I := primeDyadicFinset P
  set E : ℝ := ∑ p ∈ I, ‖a p‖ ^ 2 / Real.log (p : ℝ)
  have hE_nonneg : 0 ≤ E := by
    apply Finset.sum_nonneg
    intro p hp
    rcases mem_primeDyadicFinset hp with ⟨_, _, _, hp2⟩
    have hlogpos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
    positivity
  have hpt : ∀ t ∈ S, ‖mrPrimeDyadicPoly a P t‖ ^ 2 ≤ 2 * E := by
    intro t _
    have htri : ‖mrPrimeDyadicPoly a P t‖ ≤
        ∑ p ∈ I, (‖a p‖ / Real.sqrt (Real.log (p : ℝ))) *
          (Real.sqrt (Real.log (p : ℝ)) / (p : ℝ)) := by
      rw [mrPrimeDyadicPoly_eq]
      calc ‖∑ p ∈ I, a p / (p : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)‖
          ≤ ∑ p ∈ I, ‖a p / (p : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)‖ :=
            norm_sum_le _ _
        _ = ∑ p ∈ I, (‖a p‖ / Real.sqrt (Real.log (p : ℝ))) *
              (Real.sqrt (Real.log (p : ℝ)) / (p : ℝ)) := by
            apply Finset.sum_congr rfl
            intro p hp
            rcases mem_primeDyadicFinset hp with ⟨_, _, _, hp2⟩
            have hp0 : 0 < p := by omega
            have hlogpos : 0 < Real.log (p : ℝ) :=
              Real.log_pos (by exact_mod_cast (by omega : 1 < p))
            have hsqne : Real.sqrt (Real.log (p : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hlogpos).ne'
            rw [norm_div, norm_natCast_cpow_one_add_mul_I p hp0 t]
            field_simp [hsqne]
    have hcs : (∑ p ∈ I, (‖a p‖ / Real.sqrt (Real.log (p : ℝ))) *
          (Real.sqrt (Real.log (p : ℝ)) / (p : ℝ))) ^ 2 ≤
        (∑ p ∈ I, (‖a p‖ / Real.sqrt (Real.log (p : ℝ))) ^ 2) *
          (∑ p ∈ I, (Real.sqrt (Real.log (p : ℝ)) / (p : ℝ)) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq I _ _
    have hL : ∑ p ∈ I, (‖a p‖ / Real.sqrt (Real.log (p : ℝ))) ^ 2 = E := by
      apply Finset.sum_congr rfl
      intro p hp
      rcases mem_primeDyadicFinset hp with ⟨_, _, _, hp2⟩
      have hlogpos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
      rw [div_pow, Real.sq_sqrt hlogpos.le]
    have hR : ∑ p ∈ I, (Real.sqrt (Real.log (p : ℝ)) / (p : ℝ)) ^ 2 =
        ∑ p ∈ I, Real.log (p : ℝ) / (p : ℝ) ^ 2 := by
      apply Finset.sum_congr rfl
      intro p hp
      rcases mem_primeDyadicFinset hp with ⟨_, _, _, hp2⟩
      have hlogpos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
      rw [div_pow, Real.sq_sqrt hlogpos.le]
    have hsq_le : ‖mrPrimeDyadicPoly a P t‖ ^ 2 ≤
        (∑ p ∈ I, (‖a p‖ / Real.sqrt (Real.log (p : ℝ))) *
          (Real.sqrt (Real.log (p : ℝ)) / (p : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    calc ‖mrPrimeDyadicPoly a P t‖ ^ 2
        ≤ E * (∑ p ∈ I, Real.log (p : ℝ) / (p : ℝ) ^ 2) := by
          rw [← hL, ← hR]; exact hsq_le.trans hcs
      _ ≤ E * 2 := mul_le_mul_of_nonneg_left (sum_log_div_sq_le_two P hP) hE_nonneg
      _ = 2 * E := by ring
  have hsum_S : ∑ t ∈ S, ‖mrPrimeDyadicPoly a P t‖ ^ 2 ≤ (2 * (S.card : ℝ)) * E := by
    calc ∑ t ∈ S, ‖mrPrimeDyadicPoly a P t‖ ^ 2
        ≤ ∑ _t ∈ S, (2 * E) := Finset.sum_le_sum hpt
      _ = (2 * (S.card : ℝ)) * E := by simp [mul_comm, mul_assoc]
  set D : ℝ := Real.log T ^ ((2 : ℝ) / 3) * Real.log (Real.log T) ^ ((1 : ℝ) / 3)
  have hsecond_nonneg : 0 ≤ (S.card : ℝ) * P * Real.exp (-Real.log P / D) * Real.log T ^ 2 := by
    positivity
  have hcoef : 2 * (S.card : ℝ) ≤
      17 * (P + (S.card : ℝ) * P * Real.exp (-Real.log P / D) * Real.log T ^ 2) := by
    by_cases hTsmall : T ≤ Real.exp 2
    · have hcard : (S.card : ℝ) ≤ 2 * T + 1 := card_well_spaced_le T S hTpos.le hS_bd hS_sep
      have hexp2 : Real.exp 2 < 8 := by
        have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
        have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
          rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (1 : ℝ)]
      have hcard17 : (S.card : ℝ) ≤ 17 := by linarith
      nlinarith
    · push_neg at hTsmall
      have hlogT : 2 < Real.log T := by
        have := Real.log_lt_log (Real.exp_pos 2) hTsmall
        rwa [Real.log_exp] at this
      have hloglogT : (1 / 2 : ℝ) < Real.log (Real.log T) := by
        have h1 : Real.log 2 < Real.log (Real.log T) := Real.log_lt_log (by norm_num) hlogT
        linarith [Real.log_two_gt_d9]
      have hlogT_pos : 0 < Real.log T := by linarith
      have hloglogT_pos : 0 < Real.log (Real.log T) := by linarith
      have hD_pos : 0 < D := by positivity
      have hD_cube : D ^ 3 = Real.log T ^ 2 * Real.log (Real.log T) := by
        dsimp only [D]
        rw [mul_pow, ← Real.rpow_natCast (Real.log T ^ ((2 : ℝ) / 3)) 3,
          ← Real.rpow_natCast (Real.log (Real.log T) ^ ((1 : ℝ) / 3)) 3,
          ← Real.rpow_mul hlogT_pos.le, ← Real.rpow_mul hloglogT_pos.le]
        norm_num
      have hD_gt1 : 1 < D := by
        have hcube_gt1 : 1 < D ^ 3 := by
          rw [hD_cube]
          nlinarith
        nlinarith [sq_nonneg (D - 1), mul_pos hD_pos hD_pos]
      have hlogP_pos : 0 < Real.log P := Real.log_pos (by linarith)
      have hdiv_le : Real.log P / D ≤ Real.log P := by
        exact div_le_self hlogP_pos.le hD_gt1.le
      have hexp_ge : P⁻¹ ≤ Real.exp (-Real.log P / D) := by
        have h1 : -Real.log P ≤ -Real.log P / D := by
          rw [neg_div]; linarith
        calc P⁻¹ = Real.exp (-Real.log P) := by
              rw [Real.exp_neg, Real.exp_log hPpos]
          _ ≤ Real.exp (-Real.log P / D) := Real.exp_le_exp.mpr h1
      have hPexp_ge1 : 1 ≤ P * Real.exp (-Real.log P / D) := by
        calc (1 : ℝ) = P * P⁻¹ := by field_simp
          _ ≤ P * Real.exp (-Real.log P / D) := mul_le_mul_of_nonneg_left hexp_ge hPpos.le
      have hlogT_sq : 4 ≤ Real.log T ^ 2 := by nlinarith
      have hterm_ge : 4 * (S.card : ℝ) ≤
          (S.card : ℝ) * P * Real.exp (-Real.log P / D) * Real.log T ^ 2 := by
        have hS0 : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
        calc 4 * (S.card : ℝ)
            = (S.card : ℝ) * 1 * 4 := by ring
          _ ≤ (S.card : ℝ) * (P * Real.exp (-Real.log P / D)) * Real.log T ^ 2 := by
              have h1 : (S.card : ℝ) * 1 ≤ (S.card : ℝ) * (P * Real.exp (-Real.log P / D)) :=
                mul_le_mul_of_nonneg_left hPexp_ge1 hS0
              exact mul_le_mul h1 hlogT_sq (by norm_num) (by positivity)
          _ = (S.card : ℝ) * P * Real.exp (-Real.log P / D) * Real.log T ^ 2 := by ring
      nlinarith
  exact hsum_S.trans (mul_le_mul_of_nonneg_right hcoef hE_nonneg)

/-! ## Part 2: Prime large-value theorem (MR Lemma 8) -/

/-- Chebyshev upper bound on `∑_{P ≤ p ≤ 2P} p⁻²`. -/
private lemma sum_inv_sq_primeDyadic_le (P : ℝ) (hP : 2 ≤ P) :
    ∑ p ∈ primeDyadicFinset P, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 3 / (P * Real.log P) := by
  have hPpos : 0 < P := by linarith
  have hlogP_pos : 0 < Real.log P := Real.log_pos (by linarith)
  have hcheb := chebyshevTheta_le_real (2 * P) (by linarith)
  have hsub : primeDyadicFinset P ⊆ (Finset.Icc 2 ⌊2 * P⌋₊).filter Nat.Prime := by
    intro p hp
    simp only [primeDyadicFinset, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨hp.1, hp.2.1⟩
  have hcard_log : ((primeDyadicFinset P).card : ℝ) * Real.log P ≤ Real.log 4 * (2 * P) := by
    calc ((primeDyadicFinset P).card : ℝ) * Real.log P
        = ∑ _p ∈ primeDyadicFinset P, Real.log P := by simp
      _ ≤ ∑ p ∈ primeDyadicFinset P, Real.log (p : ℝ) := by
          apply Finset.sum_le_sum
          intro p hp
          exact Real.log_le_log hPpos (mem_primeDyadicFinset hp).2.1
      _ ≤ ∑ p ∈ (Finset.Icc 2 ⌊2 * P⌋₊).filter Nat.Prime, Real.log (p : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro p hp _
          simp only [Finset.mem_filter, Finset.mem_Icc] at hp
          exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
      _ ≤ Real.log 4 * (2 * P) := hcheb
  have h2log4 : Real.log 4 * 2 ≤ 3 := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
    linarith [Real.log_two_lt_d9]
  have hcard_le : ((primeDyadicFinset P).card : ℝ) ≤ 3 * P / Real.log P := by
    rw [le_div_iff₀ hlogP_pos]
    nlinarith
  calc ∑ p ∈ primeDyadicFinset P, (1 : ℝ) / (p : ℝ) ^ 2
      ≤ ∑ _p ∈ primeDyadicFinset P, (1 : ℝ) / P ^ 2 := by
        apply Finset.sum_le_sum
        intro p hp
        have hPl := (mem_primeDyadicFinset hp).2.1
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    _ = ((primeDyadicFinset P).card : ℝ) * (1 / P ^ 2) := by simp
    _ ≤ (3 * P / Real.log P) * (1 / P ^ 2) :=
        mul_le_mul_of_nonneg_right hcard_le (by positivity)
    _ = 3 / (P * Real.log P) := by field_simp; ring

private def primeTupleFibre (P : ℝ) (k n : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k => primeDyadicFinset P).filter
    (fun f => (∏ i : Fin k, f i) = n)

private def primePowCoeff (a : ℕ → ℂ) (P : ℝ) (k n : ℕ) : ℂ :=
  ∑ f ∈ primeTupleFibre P k n, ∏ i : Fin k, a (f i)

/-- Every `n` has at most `k!` ordered factorizations into `k` primes. -/
private lemma card_primeTupleFibre_le_factorial (P : ℝ) (k n : ℕ) :
    (primeTupleFibre P k n).card ≤ Nat.factorial k := by
  by_cases hne : (primeTupleFibre P k n).Nonempty
  · rcases hne with ⟨f₀, hf₀⟩
    have hf₀_mem : ∀ i : Fin k, f₀ i ∈ primeDyadicFinset P := by
      simp only [primeTupleFibre, Finset.mem_filter, Fintype.mem_piFinset] at hf₀
      exact hf₀.1
    have hf₀_prod : (∏ i : Fin k, f₀ i) = n := by
      simp only [primeTupleFibre, Finset.mem_filter] at hf₀
      exact hf₀.2
    have hsub : primeTupleFibre P k n ⊆
        Finset.univ.image (fun σ : Equiv.Perm (Fin k) => f₀ ∘ σ) := by
      intro f hf
      simp only [primeTupleFibre, Finset.mem_filter, Fintype.mem_piFinset] at hf
      have hperm_f : (List.ofFn f).Perm n.primeFactorsList := by
        apply Nat.primeFactorsList_unique
        · rw [List.prod_ofFn]; exact hf.2
        · intro p hp
          rw [List.mem_ofFn] at hp
          rcases hp with ⟨i, rfl⟩
          exact (mem_primeDyadicFinset (hf.1 i)).1
      have hperm_f₀ : (List.ofFn f₀).Perm n.primeFactorsList := by
        apply Nat.primeFactorsList_unique
        · rw [List.prod_ofFn]; exact hf₀_prod
        · intro p hp
          rw [List.mem_ofFn] at hp
          rcases hp with ⟨i, rfl⟩
          exact (mem_primeDyadicFinset (hf₀_mem i)).1
      have hperm : (List.ofFn f).Perm (List.ofFn f₀) := hperm_f.trans hperm_f₀.symm
      have hfib_card : ∀ y : ℕ,
          Fintype.card {i : Fin k // f i = y} = Fintype.card {i : Fin k // f₀ i = y} := by
        intro y
        have hcnt := hperm.count_eq (a := y)
        have hc : ∀ g : Fin k → ℕ,
            Fintype.card {i : Fin k // g i = y} = (List.ofFn g).count y := by
          intro g
          rw [List.count, List.countP_eq_length_filter]
          rw [Fintype.card_subtype]
          have h1 : (Finset.univ.filter (fun i : Fin k => g i = y)).card =
              ((List.finRange k).filter (fun i => decide (g i = y))).length := by
            rw [← List.toFinset_card_of_nodup ((List.nodup_finRange k).filter _)]
            congr 1
            ext i
            simp
          rw [h1, List.ofFn_eq_map, List.filter_map, List.length_map]
          rfl
        rw [hc f, hc f₀, hcnt]
      let e : Equiv.Perm (Fin k) :=
        (Equiv.sigmaFiberEquiv f).symm.trans
          ((Equiv.sigmaCongrRight fun y => Fintype.equivOfCardEq (hfib_card y)).trans
            (Equiv.sigmaFiberEquiv f₀))
      rw [Finset.mem_image]
      refine ⟨e, Finset.mem_univ _, ?_⟩
      funext i
      have hi : f₀ (e i) = f i := by
        dsimp only [e, Equiv.trans_apply, Equiv.sigmaFiberEquiv, Equiv.sigmaCongrRight]
        exact (Fintype.equivOfCardEq (hfib_card (f i)) ⟨i, rfl⟩).2
      exact hi
    calc (primeTupleFibre P k n).card
        ≤ (Finset.univ.image (fun σ : Equiv.Perm (Fin k) => f₀ ∘ σ)).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Equiv.Perm (Fin k))).card := Finset.card_image_le
      _ = Nat.factorial k := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

private lemma mrPrimeDyadicPoly_pow_eq_mrDirPoly (a : ℕ → ℂ) (P t : ℝ) (k : ℕ) :
    (mrPrimeDyadicPoly a P t) ^ k =
      mrDirPoly (fun n => primePowCoeff a P k n / (n : ℂ)) ⌊(2 * P) ^ k⌋₊ (-t) := by
  set I := primeDyadicFinset P
  set N := ⌊(2 * P) ^ k⌋₊
  have hmaps : ∀ f ∈ Fintype.piFinset (fun _ : Fin k => I),
      (∏ i : Fin k, f i) ∈ Finset.Icc 1 N := by
    intro f hf
    rw [Fintype.mem_piFinset] at hf
    rw [Finset.mem_Icc]
    constructor
    · exact Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ =>
        ((mem_primeDyadicFinset (hf i)).1).ne_zero)
    · apply Nat.le_floor
      rw [Nat.cast_prod]
      calc ∏ i : Fin k, (f i : ℝ)
          ≤ ∏ _i : Fin k, (2 * P) := by
            apply Finset.prod_le_prod
            · intro i _; exact Nat.cast_nonneg _
            · intro i _; exact (mem_primeDyadicFinset (hf i)).2.2.1
        _ = (2 * P) ^ k := by simp
  rw [mrPrimeDyadicPoly_eq, Finset.sum_pow']
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  unfold mrDirPoly
  apply Finset.sum_congr rfl
  intro n hn
  rw [Finset.mem_Icc] at hn
  have hn_pos : 0 < n := by omega
  have hterm : ∀ f ∈ primeTupleFibre P k n,
      (∏ i : Fin k, a (f i) / (f i : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)) =
        (∏ i : Fin k, a (f i)) / (n : ℂ) *
          Complex.exp (((-t : ℝ) : ℂ) * (Real.log (n : ℝ) : ℂ) * Complex.I) := by
    intro f hf
    simp only [primeTupleFibre, Finset.mem_filter, Fintype.mem_piFinset] at hf
    have hprod_eq : (∏ i : Fin k, (f i : ℝ)) = (n : ℝ) := by
      rw [← Nat.cast_prod, hf.2]
    have hlog_eq : ∑ i : Fin k, Real.log (f i : ℝ) = Real.log (n : ℝ) := by
      rw [← hprod_eq, Real.log_prod]
      intro i _
      exact Nat.cast_ne_zero.mpr ((mem_primeDyadicFinset (hf.1 i)).1).ne_zero
    calc ∏ i : Fin k, a (f i) / (f i : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)
        = ∏ i : Fin k, (a (f i) * (f i : ℂ)⁻¹ *
            Complex.exp (((-t : ℝ) : ℂ) * (Real.log (f i : ℝ) : ℂ) * Complex.I)) := by
          apply Finset.prod_congr rfl
          intro i _
          have hfi_pos : 0 < f i := ((mem_primeDyadicFinset (hf.1 i)).1).pos
          rw [div_eq_mul_inv, inv_natCast_cpow_one_add_mul_I (f i) hfi_pos t]
          ring
      _ = (∏ i : Fin k, a (f i)) * (∏ i : Fin k, (f i : ℂ)⁻¹) *
            (∏ i : Fin k, Complex.exp (((-t : ℝ) : ℂ) * (Real.log (f i : ℝ) : ℂ) * Complex.I)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      _ = (∏ i : Fin k, a (f i)) / (n : ℂ) *
            Complex.exp (((-t : ℝ) : ℂ) * (Real.log (n : ℝ) : ℂ) * Complex.I) := by
          have hinv : (∏ i : Fin k, (f i : ℂ)⁻¹) = (n : ℂ)⁻¹ := by
            rw [Finset.prod_inv_distrib, ← Nat.cast_prod, hf.2]
          rw [← Complex.exp_sum, hinv, div_eq_mul_inv]
          congr 2
          rw [← hlog_eq]
          push_cast
          rw [Finset.mul_sum, Finset.sum_mul]
  change ∑ f ∈ primeTupleFibre P k n,
      (∏ i : Fin k, a (f i) / (f i : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)) =
    primePowCoeff a P k n / (n : ℂ) *
      Complex.exp (((-t : ℝ) : ℂ) * (Real.log (n : ℝ) : ℂ) * Complex.I)
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Finset.sum_div]
  rfl

private lemma sum_norm_primePowCoeff_div_sq_le (a : ℕ → ℂ) (P : ℝ) (k : ℕ)
    (ha : ∀ p : ℕ, p.Prime → ‖a p‖ ≤ 1) :
    ∑ n ∈ Finset.Icc 1 ⌊(2 * P) ^ k⌋₊, ‖primePowCoeff a P k n / (n : ℂ)‖ ^ 2 ≤
      (Nat.factorial k : ℝ) * (∑ p ∈ primeDyadicFinset P, (1 : ℝ) / (p : ℝ) ^ 2) ^ k := by
  set I := primeDyadicFinset P
  set N := ⌊(2 * P) ^ k⌋₊
  have hmaps : ∀ f ∈ Fintype.piFinset (fun _ : Fin k => I),
      (∏ i : Fin k, f i) ∈ Finset.Icc 1 N := by
    intro f hf
    rw [Fintype.mem_piFinset] at hf
    rw [Finset.mem_Icc]
    constructor
    · exact Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ =>
        ((mem_primeDyadicFinset (hf i)).1).ne_zero)
    · apply Nat.le_floor
      rw [Nat.cast_prod]
      calc ∏ i : Fin k, (f i : ℝ)
          ≤ ∏ _i : Fin k, (2 * P) := by
            apply Finset.prod_le_prod
            · intro i _; exact Nat.cast_nonneg _
            · intro i _; exact (mem_primeDyadicFinset (hf i)).2.2.1
        _ = (2 * P) ^ k := by simp
  have hterm : ∀ n ∈ Finset.Icc 1 N,
      ‖primePowCoeff a P k n / (n : ℂ)‖ ^ 2 ≤
        (Nat.factorial k : ℝ) *
          ∑ f ∈ primeTupleFibre P k n, (∏ i : Fin k, (1 : ℝ) / (f i : ℝ) ^ 2) := by
    intro n _
    have hnorm : ‖primePowCoeff a P k n‖ ≤ ((primeTupleFibre P k n).card : ℝ) := by
      unfold primePowCoeff
      calc ‖∑ f ∈ primeTupleFibre P k n, ∏ i : Fin k, a (f i)‖
          ≤ ∑ f ∈ primeTupleFibre P k n, ‖∏ i : Fin k, a (f i)‖ := norm_sum_le _ _
        _ ≤ ∑ _f ∈ primeTupleFibre P k n, (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro f hf
            simp only [primeTupleFibre, Finset.mem_filter, Fintype.mem_piFinset] at hf
            rw [norm_prod]
            exact Finset.prod_le_one (fun i _ => norm_nonneg _)
              (fun i _ => ha (f i) (mem_primeDyadicFinset (hf.1 i)).1)
        _ = ((primeTupleFibre P k n).card : ℝ) := by simp
    have hcard_fac : ((primeTupleFibre P k n).card : ℝ) ≤ (Nat.factorial k : ℝ) := by
      exact_mod_cast card_primeTupleFibre_le_factorial P k n
    have hsq : ‖primePowCoeff a P k n‖ ^ 2 ≤
        (Nat.factorial k : ℝ) * ((primeTupleFibre P k n).card : ℝ) := by
      have h1 : ‖primePowCoeff a P k n‖ ^ 2 ≤ ((primeTupleFibre P k n).card : ℝ) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      nlinarith [Nat.cast_nonneg (α := ℝ) (primeTupleFibre P k n).card]
    have hfibre_sum : ∑ f ∈ primeTupleFibre P k n, (∏ i : Fin k, (1 : ℝ) / (f i : ℝ) ^ 2) =
        ((primeTupleFibre P k n).card : ℝ) / (n : ℝ) ^ 2 := by
      have heq : ∀ f ∈ primeTupleFibre P k n,
          (∏ i : Fin k, (1 : ℝ) / (f i : ℝ) ^ 2) = 1 / (n : ℝ) ^ 2 := by
        intro f hf
        simp only [primeTupleFibre, Finset.mem_filter] at hf
        rw [Finset.prod_div_distrib, Finset.prod_const_one, Finset.prod_pow, ← Nat.cast_prod, hf.2]
      rw [Finset.sum_congr rfl heq]
      simp [div_eq_mul_inv]
    rw [hfibre_sum, norm_div, Complex.norm_natCast, div_pow, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hsq (sq_nonneg _)
  calc ∑ n ∈ Finset.Icc 1 N, ‖primePowCoeff a P k n / (n : ℂ)‖ ^ 2
      ≤ ∑ n ∈ Finset.Icc 1 N,
          (Nat.factorial k : ℝ) *
            ∑ f ∈ primeTupleFibre P k n, (∏ i : Fin k, (1 : ℝ) / (f i : ℝ) ^ 2) :=
        Finset.sum_le_sum hterm
    _ = (Nat.factorial k : ℝ) *
          ∑ n ∈ Finset.Icc 1 N,
            ∑ f ∈ primeTupleFibre P k n, (∏ i : Fin k, (1 : ℝ) / (f i : ℝ) ^ 2) := by
        rw [Finset.mul_sum]
    _ = (Nat.factorial k : ℝ) *
          ∑ f ∈ Fintype.piFinset (fun _ : Fin k => I),
            ∏ i : Fin k, (1 : ℝ) / (f i : ℝ) ^ 2 := by
        congr 1
        exact Finset.sum_fiberwise_of_maps_to hmaps _
    _ = (Nat.factorial k : ℝ) * (∑ p ∈ I, (1 : ℝ) / (p : ℝ) ^ 2) ^ k := by
        rw [Finset.sum_pow']

private lemma log_432_lt_seven : Real.log 432 < 7 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have he1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he7 : (2.7 : ℝ) ^ (7 : ℕ) < Real.exp 7 := by
    rw [show (7 : ℝ) = (7 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    exact pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
  have hnum : (432 : ℝ) < (2.7 : ℝ) ^ (7 : ℕ) := by norm_num
  linarith

private lemma prime_poly_factorial_bound (P T : ℝ) (k : ℕ)
    (hP : 2 ≤ P) (hT : Real.exp (Real.exp 21) < T)
    (hk_ge3 : 3 ≤ k) (hk_lt : (k : ℝ) < Real.log T / Real.log P + 1)
    (hx_gt2 : 2 < Real.log T / Real.log P) :
    6 * (k : ℝ) * (Nat.factorial k : ℝ) * 12 ^ k ≤
      3456 * Real.exp ((2 * Real.log T / Real.log P) * Real.log (Real.log T)) := by
  set x : ℝ := Real.log T / Real.log P
  have hlogP_pos : 0 < Real.log P := Real.log_pos (by linarith)
  have hlogT_gt : Real.exp 21 < Real.log T := by
    have := Real.log_lt_log (Real.exp_pos _) hT
    rwa [Real.log_exp] at this
  have hlogT_pos : 0 < Real.log T := lt_trans (Real.exp_pos 21) hlogT_gt
  have hloglogT_gt21 : 21 < Real.log (Real.log T) := by
    have := Real.log_lt_log (Real.exp_pos 21) hlogT_gt
    rwa [Real.log_exp] at this
  have hlogP_gt_half : (1 / 2 : ℝ) < Real.log P := by
    have h1 : Real.log 2 ≤ Real.log P := Real.log_le_log (by norm_num) hP
    linarith [Real.log_two_gt_d9]
  have hx_lt_2logT : x < 2 * Real.log T := by
    dsimp only [x]
    rw [div_lt_iff₀ hlogP_pos]
    nlinarith
  have hk_lt_32x : (k : ℝ) < (3 / 2 : ℝ) * x := by linarith
  have hk_lt_3logT : (k : ℝ) < 3 * Real.log T := by linarith
  have hk_ge1 : 1 ≤ k := by omega
  have h6k_le : 6 * (k : ℝ) * (Nat.factorial k : ℝ) * 12 ^ k ≤ (144 * (k : ℝ)) ^ k := by
    have h6_le : (6 : ℝ) ≤ 6 ^ k := by
      calc (6 : ℝ) = 6 ^ (1 : ℕ) := by norm_num
        _ ≤ 6 ^ k := pow_le_pow_right₀ (by norm_num) hk_ge1
    have hk_le_2k : (k : ℝ) ≤ 2 ^ k := by
      exact_mod_cast Nat.lt_two_pow_self.le
    have hfk_le_kk : (Nat.factorial k : ℝ) ≤ (k : ℝ) ^ k := by
      exact_mod_cast Nat.factorial_le_pow k
    calc 6 * (k : ℝ) * (Nat.factorial k : ℝ) * 12 ^ k
        ≤ 6 ^ k * 2 ^ k * (k : ℝ) ^ k * 12 ^ k := by
          have h1 : 6 * (k : ℝ) ≤ 6 ^ k * 2 ^ k :=
            mul_le_mul h6_le hk_le_2k (Nat.cast_nonneg _) (by positivity)
          have h2 : 6 * (k : ℝ) * (Nat.factorial k : ℝ) ≤ 6 ^ k * 2 ^ k * (k : ℝ) ^ k :=
            mul_le_mul h1 hfk_le_kk (Nat.cast_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (144 * (k : ℝ)) ^ k := by
          rw [← mul_pow, ← mul_pow, ← mul_pow]; ring_nf
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlog144k : Real.log (144 * (k : ℝ)) < (4 / 3 : ℝ) * Real.log (Real.log T) := by
    have h1 : Real.log (144 * (k : ℝ)) < Real.log (432 * Real.log T) :=
      Real.log_lt_log (by positivity) (by linarith)
    rw [Real.log_mul (by norm_num) hlogT_pos.ne'] at h1
    linarith [log_432_lt_seven]
  have hpow_exp : (144 * (k : ℝ)) ^ k ≤
      Real.exp ((2 * Real.log T / Real.log P) * Real.log (Real.log T)) := by
    rw [← Real.rpow_natCast (144 * (k : ℝ)) k, Real.rpow_def_of_pos (by positivity)]
    apply Real.exp_le_exp.mpr
    have hprod_lt : (k : ℝ) * Real.log (144 * (k : ℝ)) <
        ((3 / 2 : ℝ) * x) * ((4 / 3 : ℝ) * Real.log (Real.log T)) := by
      apply mul_lt_mul' hk_lt_32x.le hlog144k
        (Real.log_nonneg (by
          have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge1
          linarith))
        (by positivity)
    have hsimp : ((3 / 2 : ℝ) * x) * ((4 / 3 : ℝ) * Real.log (Real.log T)) =
        (2 * Real.log T / Real.log P) * Real.log (Real.log T) := by
      dsimp only [x]; ring
    linarith
  calc 6 * (k : ℝ) * (Nat.factorial k : ℝ) * 12 ^ k
      ≤ (144 * (k : ℝ)) ^ k := h6k_le
    _ ≤ Real.exp ((2 * Real.log T / Real.log P) * Real.log (Real.log T)) := hpow_exp
    _ ≤ 3456 * Real.exp ((2 * Real.log T / Real.log P) * Real.log (Real.log T)) := by
        nlinarith [Real.exp_pos ((2 * Real.log T / Real.log P) * Real.log (Real.log T))]

private lemma prime_poly_factor_bound (P T : ℝ) (k : ℕ)
    (hP : 2 ≤ P) (hk_ge1 : 1 ≤ k)
    (hTN : T + (2 * P) ^ k ≤ 2 * (2 * P) ^ k)
    (hlog2N : Real.log (2 * (2 * P) ^ k) ≤ 3 * (k : ℝ) * Real.log P) :
    (T + (2 * P) ^ k) * Real.log (2 * (2 * P) ^ k) *
        (Nat.factorial k : ℝ) * (3 / (P * Real.log P)) ^ k ≤
      6 * (k : ℝ) * (Nat.factorial k : ℝ) * 12 ^ k := by
  have hPpos : 0 < P := by linarith
  have hlogP_pos : 0 < Real.log P := Real.log_pos (by linarith)
  have hA : (T + (2 * P) ^ k) * Real.log (2 * (2 * P) ^ k) ≤
      (2 * (2 * P) ^ k) * (3 * (k : ℝ) * Real.log P) :=
    mul_le_mul hTN hlog2N (Real.log_nonneg (by
      have : (1 : ℝ) ≤ (2 * P) ^ k := one_le_pow₀ (by linarith)
      linarith)) (by positivity)
  have hB : (2 * (2 * P) ^ k) * (3 * (k : ℝ) * Real.log P) *
        (Nat.factorial k : ℝ) * (3 / (P * Real.log P)) ^ k =
      6 * (k : ℝ) * (Nat.factorial k : ℝ) * 6 ^ k / (Real.log P) ^ (k - 1) := by
    rw [mul_pow, div_pow, mul_pow]
    have hpow_split : Real.log P ^ k = Real.log P * Real.log P ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
      ring
    rw [hpow_split]
    have hP_ne : P ^ k ≠ 0 := by positivity
    have hlogP_ne : Real.log P ≠ 0 := hlogP_pos.ne'
    have hlogPk_ne : Real.log P ^ (k - 1) ≠ 0 := by positivity
    have h6 : (2 : ℝ) ^ k * (3 : ℝ) ^ k = (6 : ℝ) ^ k := by rw [← mul_pow]; norm_num
    field_simp [hP_ne, hlogP_ne, hlogPk_ne]
    linear_combination 6 * (k : ℝ) * (Nat.factorial k : ℝ) * P ^ k * Real.log P *
      Real.log P ^ (k - 1) * h6
  have hlogP_half : (1 / 2 : ℝ) ^ k ≤ Real.log P ^ (k - 1) := by
    have hlogP_gt : (1 / 2 : ℝ) ≤ Real.log P := by
      have h1 : Real.log 2 ≤ Real.log P := Real.log_le_log (by norm_num) hP
      linarith [Real.log_two_gt_d9]
    calc (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ (k - 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.sub_le k 1)
      _ ≤ Real.log P ^ (k - 1) := pow_le_pow_left₀ (by norm_num) hlogP_gt (k - 1)
  have hC' : 6 * (k : ℝ) * (Nat.factorial k : ℝ) * 6 ^ k / (Real.log P) ^ (k - 1) ≤
      6 * (k : ℝ) * (Nat.factorial k : ℝ) * 12 ^ k := by
    rw [div_le_iff₀ (by positivity)]
    have h12 : (12 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = (6 : ℝ) ^ k := by rw [← mul_pow]; norm_num
    calc 6 * (k : ℝ) * (Nat.factorial k : ℝ) * 6 ^ k
        = 6 * (k : ℝ) * (Nat.factorial k : ℝ) * 12 ^ k * (1 / 2 : ℝ) ^ k := by
          linear_combination -6 * (k : ℝ) * (Nat.factorial k : ℝ) * h12
      _ ≤ 6 * (k : ℝ) * (Nat.factorial k : ℝ) * 12 ^ k * Real.log P ^ (k - 1) :=
          mul_le_mul_of_nonneg_left hlogP_half (by positivity)
  calc (T + (2 * P) ^ k) * Real.log (2 * (2 * P) ^ k) *
        (Nat.factorial k : ℝ) * (3 / (P * Real.log P)) ^ k
      ≤ (2 * (2 * P) ^ k) * (3 * (k : ℝ) * Real.log P) *
          (Nat.factorial k : ℝ) * (3 / (P * Real.log P)) ^ k := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg _)
    _ = 6 * (k : ℝ) * (Nat.factorial k : ℝ) * 6 ^ k / (Real.log P) ^ (k - 1) := hB
    _ ≤ 6 * (k : ℝ) * (Nat.factorial k : ℝ) * 12 ^ k := hC'

set_option maxHeartbeats 600000 in
private lemma prime_poly_large_value (hW : WellSpacedLargeValueStatement) :
    PrimePolyLargeValueStatement := by
  rcases hW with ⟨C₇, hC₇_pos, hW⟩
  set T₀ : ℝ := Real.exp (Real.exp 21)
  set C : ℝ := max (max (27 * C₇) (3456 * C₇)) (2 * T₀ + 1)
  have hC_pos : 0 < C := by
    apply lt_of_lt_of_le (show (0 : ℝ) < 27 * C₇ by positivity)
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  refine ⟨C, hC_pos, ?_⟩
  intro a P T V S hP hT hV ha hS_bd hS_sep hS_lv
  have hPpos : 0 < P := by linarith
  have hTpos : 0 < T := by linarith
  have hVpos : 0 < V := by linarith
  have hlogP_pos : 0 < Real.log P := Real.log_pos (by linarith)
  have hlogT_gt1 : 1 < Real.log T := by
    have he1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have h1 := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le he1 hT)
    rwa [Real.log_exp] at h1
  have hlogT_pos : 0 < Real.log T := by linarith
  have hloglogT_pos : 0 < Real.log (Real.log T) := Real.log_pos hlogT_gt1
  have hTv_ge1 : 1 ≤ T ^ ((2 * Real.log V) / Real.log P) := by
    apply Real.one_le_rpow (by linarith)
    exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hV)) hlogP_pos.le
  have hexp_ge1 : 1 ≤ Real.exp ((2 * Real.log T / Real.log P) * Real.log (Real.log T)) := by
    rw [Real.one_le_exp_iff]
    positivity
  have hVsq_ge1 : 1 ≤ V ^ 2 := by nlinarith
  -- Helper: apply `hW` to the `k`-th power of `mrPrimeDyadicPoly`.
  have hpow_bound : ∀ k : ℕ, 1 ≤ k →
      (S.card : ℝ) ≤
        C₇ * V ^ (2 * k) * (T + (2 * P) ^ k) * Real.log (2 * (2 * P) ^ k) *
          (Nat.factorial k : ℝ) * (3 / (P * Real.log P)) ^ k := by
    intro k hk
    set N := ⌊(2 * P) ^ k⌋₊
    have h2Pk_ge4 : (4 : ℝ) ≤ (2 * P) ^ k := by
      calc (4 : ℝ) = 4 ^ (1 : ℕ) := by norm_num
        _ ≤ (2 * P) ^ (1 : ℕ) := by norm_num; linarith
        _ ≤ (2 * P) ^ k := pow_le_pow_right₀ (by linarith) hk
    have hN_ge1 : 1 ≤ N := by
      exact Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr (by linarith)).ne'
    have hN_le : (N : ℝ) ≤ (2 * P) ^ k := Nat.floor_le (by positivity)
    set S' : Finset ℝ := S.image Neg.neg
    have hS'_bd : ∀ t ∈ S', |t| ≤ T := by
      intro t ht
      rcases Finset.mem_image.mp ht with ⟨u, hu, rfl⟩
      rw [abs_neg]; exact hS_bd u hu
    have hS'_sep : ∀ t ∈ S', ∀ r ∈ S', t ≠ r → 1 ≤ |t - r| := by
      intro t ht r hr hne
      rcases Finset.mem_image.mp ht with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp hr with ⟨v, hv, rfl⟩
      have huv : u ≠ v := fun h => hne (by rw [h])
      have : |-u - -v| = |u - v| := by
        rw [show -u - -v = -(u - v) by ring, abs_neg]
      rw [this]
      exact hS_sep u hu v hv huv
    have hW_app := hW (fun n => primePowCoeff a P k n / (n : ℂ)) N T S' hN_ge1 (by linarith)
      hS'_bd hS'_sep
    have hsum_eq : ∑ t ∈ S', ‖mrDirPoly (fun n => primePowCoeff a P k n / (n : ℂ)) N t‖ ^ 2 =
        ∑ t ∈ S, ‖mrPrimeDyadicPoly a P t‖ ^ (2 * k) := by
      rw [Finset.sum_image (fun x _ y _ h => neg_inj.mp h)]
      apply Finset.sum_congr rfl
      intro t _
      rw [← mrPrimeDyadicPoly_pow_eq_mrDirPoly a P t k, norm_pow, ← pow_mul, mul_comm]
    have hLHS : (S.card : ℝ) / V ^ (2 * k) ≤
        ∑ t ∈ S, ‖mrPrimeDyadicPoly a P t‖ ^ (2 * k) := by
      calc (S.card : ℝ) / V ^ (2 * k)
          = ∑ _t ∈ S, (V⁻¹) ^ (2 * k) := by
            rw [Finset.sum_const, nsmul_eq_mul, inv_pow, div_eq_mul_inv]
        _ ≤ ∑ t ∈ S, ‖mrPrimeDyadicPoly a P t‖ ^ (2 * k) := by
            apply Finset.sum_le_sum
            intro t ht
            exact pow_le_pow_left₀ (by positivity) (hS_lv t ht) (2 * k)
    have hL2 : ∑ n ∈ Finset.Icc 1 N, ‖primePowCoeff a P k n / (n : ℂ)‖ ^ 2 ≤
        (Nat.factorial k : ℝ) * (3 / (P * Real.log P)) ^ k := by
      calc ∑ n ∈ Finset.Icc 1 N, ‖primePowCoeff a P k n / (n : ℂ)‖ ^ 2
          ≤ (Nat.factorial k : ℝ) *
              (∑ p ∈ primeDyadicFinset P, (1 : ℝ) / (p : ℝ) ^ 2) ^ k :=
            sum_norm_primePowCoeff_div_sq_le a P k ha
        _ ≤ (Nat.factorial k : ℝ) * (3 / (P * Real.log P)) ^ k := by
            apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
            exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity)
              (sum_inv_sq_primeDyadic_le P hP) k
    have hTN_le : T + (N : ℝ) ≤ T + (2 * P) ^ k := by linarith
    have hlogN_le : Real.log (2 * (N : ℝ)) ≤ Real.log (2 * (2 * P) ^ k) :=
      Real.log_le_log (by positivity) (by linarith)
    have hcomb : (S.card : ℝ) / V ^ (2 * k) ≤
        C₇ * (T + (2 * P) ^ k) * Real.log (2 * (2 * P) ^ k) *
          ((Nat.factorial k : ℝ) * (3 / (P * Real.log P)) ^ k) := by
      calc (S.card : ℝ) / V ^ (2 * k)
          ≤ ∑ t ∈ S', ‖mrDirPoly (fun n => primePowCoeff a P k n / (n : ℂ)) N t‖ ^ 2 := by
            rw [hsum_eq]; exact hLHS
        _ ≤ C₇ * (T + (N : ℝ)) * Real.log (2 * (N : ℝ)) *
              ∑ n ∈ Finset.Icc 1 N, ‖primePowCoeff a P k n / (n : ℂ)‖ ^ 2 := hW_app
        _ ≤ C₇ * (T + (2 * P) ^ k) * Real.log (2 * (2 * P) ^ k) *
              ((Nat.factorial k : ℝ) * (3 / (P * Real.log P)) ^ k) := by
            have h1 : C₇ * (T + (N : ℝ)) ≤ C₇ * (T + (2 * P) ^ k) :=
              mul_le_mul_of_nonneg_left hTN_le hC₇_pos.le
            have h2 : C₇ * (T + (N : ℝ)) * Real.log (2 * (N : ℝ)) ≤
                C₇ * (T + (2 * P) ^ k) * Real.log (2 * (2 * P) ^ k) := by
              apply mul_le_mul h1 hlogN_le
              · exact Real.log_nonneg (by
                  have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge1
                  linarith)
              · positivity
            exact mul_le_mul h2 hL2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
              (mul_nonneg (by positivity) (Real.log_nonneg (by linarith)))
    rw [div_le_iff₀ (by positivity)] at hcomb
    linarith
  -- Case split on `T < P`, `T ≤ T₀`, and `P ≤ T ∧ T₀ < T`.
  by_cases hTP : T < P
  · have h1 := hpow_bound 1 le_rfl
    have hTN : T + (2 * P) ^ (1 : ℕ) ≤ 3 * P := by simp; linarith
    have hlog4P : Real.log (2 * (2 * P) ^ (1 : ℕ)) ≤ 3 * Real.log P := by
      have h2P : 2 * (2 * P) ^ (1 : ℕ) = 4 * P := by ring
      rw [h2P, Real.log_mul (by norm_num) hPpos.ne']
      have h4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
      have hlog2 : Real.log 2 ≤ Real.log P := Real.log_le_log (by norm_num) hP
      linarith
    have h27 : (S.card : ℝ) ≤ 27 * C₇ * V ^ 2 := by
      have hmul : C₇ * V ^ (2 * 1) * (T + (2 * P) ^ (1 : ℕ)) *
            Real.log (2 * (2 * P) ^ (1 : ℕ)) * (Nat.factorial 1 : ℝ) *
            (3 / (P * Real.log P)) ^ (1 : ℕ) ≤ 27 * C₇ * V ^ 2 := by
        have hstep : C₇ * V ^ (2 * 1) * (T + (2 * P) ^ (1 : ℕ)) *
              Real.log (2 * (2 * P) ^ (1 : ℕ)) ≤
            C₇ * V ^ 2 * (3 * P) * (3 * Real.log P) := by
          have ha1 : C₇ * V ^ (2 * 1) * (T + (2 * P) ^ (1 : ℕ)) ≤
              C₇ * V ^ 2 * (3 * P) := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_left hTN (by positivity)
          exact mul_le_mul ha1 hlog4P (Real.log_nonneg (by simp; linarith)) (by positivity)
        have hfac : (Nat.factorial 1 : ℝ) = 1 := by norm_num
        have hpow1 : (3 / (P * Real.log P)) ^ (1 : ℕ) = 3 / (P * Real.log P) := pow_one _
        rw [hfac, mul_one, hpow1]
        calc C₇ * V ^ (2 * 1) * (T + (2 * P) ^ (1 : ℕ)) *
              Real.log (2 * (2 * P) ^ (1 : ℕ)) * (3 / (P * Real.log P))
            ≤ C₇ * V ^ 2 * (3 * P) * (3 * Real.log P) * (3 / (P * Real.log P)) :=
              mul_le_mul_of_nonneg_right hstep (by positivity)
          _ = 27 * C₇ * V ^ 2 := by field_simp; ring
      exact h1.trans hmul
    have hC_ge : 27 * C₇ ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
    calc (S.card : ℝ) ≤ 27 * C₇ * V ^ 2 := h27
      _ ≤ C * V ^ 2 := mul_le_mul_of_nonneg_right hC_ge (by positivity)
      _ = C * 1 * V ^ 2 * 1 := by ring
      _ ≤ C * T ^ ((2 * Real.log V) / Real.log P) * V ^ 2 *
            Real.exp ((2 * Real.log T / Real.log P) * Real.log (Real.log T)) := by
          have h1' : C * 1 ≤ C * T ^ ((2 * Real.log V) / Real.log P) :=
            mul_le_mul_of_nonneg_left hTv_ge1 hC_pos.le
          have h2' : C * 1 * V ^ 2 ≤ C * T ^ ((2 * Real.log V) / Real.log P) * V ^ 2 :=
            mul_le_mul_of_nonneg_right h1' (by positivity)
          exact mul_le_mul h2' hexp_ge1 (by norm_num) (by positivity)
  · push_neg at hTP
    by_cases hTsmall : T ≤ T₀
    · have hcard : (S.card : ℝ) ≤ 2 * T + 1 := card_well_spaced_le T S hTpos.le hS_bd hS_sep
      have hC_ge : 2 * T₀ + 1 ≤ C := le_max_right _ _
      calc (S.card : ℝ) ≤ 2 * T + 1 := hcard
        _ ≤ 2 * T₀ + 1 := by linarith
        _ ≤ C := hC_ge
        _ = C * 1 * 1 * 1 := by ring
        _ ≤ C * T ^ ((2 * Real.log V) / Real.log P) * V ^ 2 *
              Real.exp ((2 * Real.log T / Real.log P) * Real.log (Real.log T)) := by
            have h1' : C * 1 ≤ C * T ^ ((2 * Real.log V) / Real.log P) :=
              mul_le_mul_of_nonneg_left hTv_ge1 hC_pos.le
            have h2' : C * 1 * 1 ≤ C * T ^ ((2 * Real.log V) / Real.log P) * V ^ 2 :=
              mul_le_mul h1' hVsq_ge1 (by norm_num) (by positivity)
            exact mul_le_mul h2' hexp_ge1 (by norm_num) (by positivity)
    · push_neg at hTsmall
      set x : ℝ := Real.log T / Real.log P
      have hx_ge1 : 1 ≤ x := by
        rw [one_le_div hlogP_pos]
        exact Real.log_le_log hPpos hTP
      set k : ℕ := Nat.ceil x
      have hk_ge1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
      have hx_le_k : x ≤ (k : ℝ) := Nat.le_ceil x
      have hk_lt_x1 : (k : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
      have hTk : T ≤ P ^ k := by
        have h1 : Real.log T ≤ Real.log (P ^ k) := by
          rw [Real.log_pow]
          have : Real.log T = x * Real.log P := by
            dsimp only [x]; field_simp
          nlinarith
        exact (Real.log_le_log_iff hTpos (by positivity)).mp h1
      have hTN : T + (2 * P) ^ k ≤ 2 * (2 * P) ^ k := by
        have hPk : P ^ k ≤ (2 * P) ^ k := pow_le_pow_left₀ hPpos.le (by linarith) k
        linarith
      have hlog2N : Real.log (2 * (2 * P) ^ k) ≤ 3 * (k : ℝ) * Real.log P := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
          Real.log_mul (by norm_num) hPpos.ne']
        have hlog2 : Real.log 2 ≤ Real.log P := Real.log_le_log (by norm_num) hP
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge1
        nlinarith
      have hV2k : V ^ (2 * k) ≤ T ^ ((2 * Real.log V) / Real.log P) * V ^ 2 := by
        have h1 : V ^ (2 * k) = Real.exp ((2 * (k : ℝ)) * Real.log V) := by
          rw [← Real.rpow_natCast V (2 * k), Real.rpow_def_of_pos hVpos]
          push_cast; ring_nf
        have h2 : T ^ ((2 * Real.log V) / Real.log P) * V ^ 2 =
            Real.exp ((2 * (x + 1)) * Real.log V) := by
          rw [Real.rpow_def_of_pos hTpos, ← Real.rpow_natCast V 2, Real.rpow_def_of_pos hVpos,
            ← Real.exp_add]
          congr 1
          dsimp only [x]
          push_cast
          field_simp
          ring
        rw [h1, h2]
        apply Real.exp_le_exp.mpr
        have hlogV : 0 ≤ Real.log V := Real.log_nonneg hV
        nlinarith
      have hmain_step : (S.card : ℝ) ≤
          C₇ * (T ^ ((2 * Real.log V) / Real.log P) * V ^ 2) *
            (6 * (k : ℝ) * (Nat.factorial k : ℝ) * 12 ^ k) := by
        have h0 := hpow_bound k hk_ge1
        have hfactor := prime_poly_factor_bound P T k hP hk_ge1 hTN hlog2N
        calc (S.card : ℝ)
            ≤ C₇ * V ^ (2 * k) *
                ((T + (2 * P) ^ k) * Real.log (2 * (2 * P) ^ k) *
                  (Nat.factorial k : ℝ) * (3 / (P * Real.log P)) ^ k) := by
              linarith
          _ ≤ C₇ * (T ^ ((2 * Real.log V) / Real.log P) * V ^ 2) *
                (6 * (k : ℝ) * (Nat.factorial k : ℝ) * 12 ^ k) := by
              have h1 : C₇ * V ^ (2 * k) ≤
                  C₇ * (T ^ ((2 * Real.log V) / Real.log P) * V ^ 2) :=
                mul_le_mul_of_nonneg_left hV2k hC₇_pos.le
              have hlog_nonneg : 0 ≤ Real.log (2 * (2 * P) ^ k) :=
                Real.log_nonneg (by
                  have : (1 : ℝ) ≤ (2 * P) ^ k := one_le_pow₀ (by linarith)
                  linarith)
              have hLHS_nonneg : 0 ≤ (T + (2 * P) ^ k) * Real.log (2 * (2 * P) ^ k) *
                  (Nat.factorial k : ℝ) * (3 / (P * Real.log P)) ^ k :=
                mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hlog_nonneg)
                  (Nat.cast_nonneg _)) (by positivity)
              exact mul_le_mul h1 hfactor hLHS_nonneg (by positivity)
      -- Now bound `6 * k * k! * 12^k` by `3456 * exp(2 x log log T)`.
      have hfac_bound : 6 * (k : ℝ) * (Nat.factorial k : ℝ) * 12 ^ k ≤
          3456 * Real.exp ((2 * Real.log T / Real.log P) * Real.log (Real.log T)) := by
        by_cases hk2 : k ≤ 2
        · have hk_le : (k : ℝ) ≤ 2 := by exact_mod_cast hk2
          have hfk_le : (Nat.factorial k : ℝ) ≤ 2 := by
            have : Nat.factorial k ≤ Nat.factorial 2 := Nat.factorial_le hk2
            exact_mod_cast this
          have h12k : (12 : ℝ) ^ k ≤ 144 := by
            calc (12 : ℝ) ^ k ≤ 12 ^ (2 : ℕ) := pow_le_pow_right₀ (by norm_num) hk2
              _ = 144 := by norm_num
          have hprod : 6 * (k : ℝ) * (Nat.factorial k : ℝ) * 12 ^ k ≤ 3456 := by
            have h1 : 6 * (k : ℝ) ≤ 12 := by linarith
            have h2 : 6 * (k : ℝ) * (Nat.factorial k : ℝ) ≤ 24 := by
              have : (0 : ℝ) ≤ (Nat.factorial k : ℝ) := Nat.cast_nonneg _
              nlinarith
            have h3 : 6 * (k : ℝ) * (Nat.factorial k : ℝ) * 12 ^ k ≤ 24 * 144 :=
              mul_le_mul h2 h12k (by positivity) (by norm_num)
            linarith
          have h3456 : (3456 : ℝ) ≤ 3456 * Real.exp ((2 * Real.log T / Real.log P) * Real.log (Real.log T)) := by
            nlinarith
          exact hprod.trans h3456
        · push_neg at hk2
          have hx_gt2 : 2 < x := by
            by_contra hle
            push_neg at hle
            have : k ≤ 2 := Nat.ceil_le.mpr hle
            omega
          exact prime_poly_factorial_bound P T k hP hTsmall hk2 hk_lt_x1 hx_gt2
      have hC_ge : 3456 * C₇ ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
      have hTv_nonneg : 0 ≤ T ^ ((2 * Real.log V) / Real.log P) := by positivity
      have hexp_nonneg : 0 ≤ Real.exp ((2 * Real.log T / Real.log P) * Real.log (Real.log T)) :=
        (Real.exp_pos _).le
      calc (S.card : ℝ)
          ≤ C₇ * (T ^ ((2 * Real.log V) / Real.log P) * V ^ 2) *
              (3456 * Real.exp ((2 * Real.log T / Real.log P) * Real.log (Real.log T))) :=
            hmain_step.trans (mul_le_mul_of_nonneg_left hfac_bound
              (mul_nonneg hC₇_pos.le (mul_nonneg hTv_nonneg (sq_nonneg V))))
        _ = (3456 * C₇) * T ^ ((2 * Real.log V) / Real.log P) * V ^ 2 *
              Real.exp ((2 * Real.log T / Real.log P) * Real.log (Real.log T)) := by ring
        _ ≤ C * T ^ ((2 * Real.log V) / Real.log P) * V ^ 2 *
              Real.exp ((2 * Real.log T / Real.log P) * Real.log (Real.log T)) := by
            have h1 : (3456 * C₇) * T ^ ((2 * Real.log V) / Real.log P) ≤
                C * T ^ ((2 * Real.log V) / Real.log P) :=
              mul_le_mul_of_nonneg_right hC_ge hTv_nonneg
            have h2 : (3456 * C₇) * T ^ ((2 * Real.log V) / Real.log P) * V ^ 2 ≤
                C * T ^ ((2 * Real.log V) / Real.log P) * V ^ 2 :=
              mul_le_mul_of_nonneg_right h1 (sq_nonneg V)
            exact mul_le_mul_of_nonneg_right h2 hexp_nonneg

/-- Proof of `DirichletLargeValueStatement → PrimeLargeValueStatement` (card `M02D7C2`). -/
theorem prime_large_value :
    DirichletLargeValueStatement → PrimeLargeValueStatement := by
  rintro ⟨_, hW, _, _⟩
  exact ⟨prime_poly_large_value hW, halasz_primes⟩

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare
