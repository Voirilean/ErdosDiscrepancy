import Mathlib
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare.Defs

/-!
# MR §8.3 helper: Subset-restricted Buchstab / Ramaré decomposition (MR Lemma 12 on `E ⊆ [-T, T]`)

The target signature of `M02D7G2` provides MR Lemma 12 integrated over the full interval `[-T, T]`,
whereas MR §8.3 requires integrating the Ramaré decomposition over the measurable subset
`E = U ∩ T₁ ∩ [-T, T]`. This module proves the subset-restricted version directly from
`DirichletMeanValueStatement` (part of `DirichletLargeValueStatement`).
-/

noncomputable section

set_option maxHeartbeats 800000

open scoped BigOperators Classical
open MeasureTheory
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.Defs
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare.Section83

/-- Mean-value theorem for Dirichlet polynomials `∑_{n=1}^N d n / n^{1+it}`,
derived from `DirichletMeanValueStatement`. -/
lemma dirPoly_one_add_it_mean_value
    (hMVT : DirichletMeanValueStatement) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (d : ℕ → ℂ) (N : ℕ) (T : ℝ), 1 ≤ N → 1 ≤ T →
        (∫ t in (-T)..T,
            ‖∑ n ∈ Finset.Icc 1 N, d n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) ≤
          C * (T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖d n‖ ^ 2 / (n : ℝ) ^ 2 := by
  obtain ⟨C, hC_pos, hC⟩ := hMVT
  refine ⟨C, hC_pos, ?_⟩
  intro d N T hN hT
  let a : ℕ → ℂ := fun n => d n / (n : ℂ)
  have hpoly : ∀ t : ℝ,
      (∑ n ∈ Finset.Icc 1 N, d n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)) =
        mrDirPoly a N (-t) := by
    intro t
    unfold mrDirPoly
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    rw [div_eq_mul_inv, Complex.cpow_def_of_ne_zero hn_ne, ← Complex.exp_neg]
    have hlog : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_log hn_pos.le]
    rw [hlog]
    have hexp_inv : (n : ℂ)⁻¹ = Complex.exp (-(Real.log (n : ℝ) : ℂ)) := by
      rw [Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hn_pos, Complex.ofReal_natCast]
    have hsplit : Complex.exp (-((Real.log (n : ℝ) : ℂ) * ((1 : ℂ) + (t : ℂ) * Complex.I))) =
        (n : ℂ)⁻¹ * Complex.exp (((-t : ℝ) : ℂ) * (Real.log (n : ℝ) : ℂ) * Complex.I) := by
      rw [hexp_inv, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hsplit]
    dsimp only [a]
    rw [div_eq_mul_inv]
    ring
  have hint_eq :
      (∫ t in (-T)..T,
          ‖∑ n ∈ Finset.Icc 1 N, d n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) =
        ∫ t in (-T)..T, ‖mrDirPoly a N t‖ ^ 2 := by
    have h1 : (∫ t in (-T)..T,
          ‖∑ n ∈ Finset.Icc 1 N, d n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) =
        ∫ t in (-T)..T, ‖mrDirPoly a N (-t)‖ ^ 2 := by
      congr 1; ext t; rw [hpoly t]
    rw [h1, intervalIntegral.integral_comp_neg (f := fun t => ‖mrDirPoly a N t‖ ^ 2)]
    simp
  rw [hint_eq]
  have hbound := hC a N T hN hT
  have hsum_eq : ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 =
      ∑ n ∈ Finset.Icc 1 N, ‖d n‖ ^ 2 / (n : ℝ) ^ 2 := by
    refine Finset.sum_congr rfl fun n hn => ?_
    dsimp only [a]
    rw [norm_div, Complex.norm_natCast, div_pow]
  rwa [hsum_eq] at hbound

private lemma continuous_finset_dirPoly (S : Finset ℕ) (d : ℕ → ℂ) :
    Continuous fun t : ℝ =>
      ∑ n ∈ S, d n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I) := by
  refine continuous_finset_sum _ fun n _ => ?_
  by_cases hn0 : n = 0
  · subst hn0
    have hzero : (fun t : ℝ => d 0 / ((0 : ℕ) : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)) =
        fun _ => 0 := by
      funext t
      have hs : ((1 : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
        intro h; have hre := congrArg Complex.re h; simp at hre
      rw [show ((0 : ℕ) : ℂ) = 0 from Nat.cast_zero, Complex.zero_cpow hs, div_zero]
    rw [hzero]; exact continuous_const
  · have hn' : (n : ℂ) ≠ 0 := by simpa using hn0
    have hlin : Continuous fun t : ℝ =>
        ((1 : ℂ) + (t : ℂ) * Complex.I) * Complex.log (n : ℂ) :=
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).mul continuous_const
    have hEq : (fun t : ℝ => d n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)) =
        fun t : ℝ => d n / Complex.exp (((1 : ℂ) + (t : ℂ) * Complex.I) * Complex.log (n : ℂ)) := by
      funext t; rw [Complex.cpow_def_of_ne_zero hn', mul_comm (Complex.log (n : ℂ))]
    rw [hEq]
    exact continuous_const.div (Complex.continuous_exp.comp hlin) (fun _ => Complex.exp_ne_zero _)

private lemma continuous_mrQPoly (c : ℕ → ℂ) (P Q v H : ℝ) :
    Continuous fun t : ℝ => mrQPoly c P Q v H ((1 : ℂ) + (t : ℂ) * Complex.I) := by
  unfold mrQPoly
  exact continuous_finset_dirPoly _ c

private lemma continuous_mrRPoly (b : ℕ → ℂ) (P Q v H X : ℝ) :
    Continuous fun t : ℝ => mrRPoly b P Q v H X ((1 : ℂ) + (t : ℂ) * Complex.I) := by
  unfold mrRPoly
  have hEq : (fun t : ℝ =>
      ∑ m ∈ Finset.Icc ⌊X * Real.exp (-(v / H))⌋₊ ⌊2 * X * Real.exp (-(v / H))⌋₊,
        b m / (m : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I) / ((countPrimesIn P Q m : ℂ) + 1)) =
      fun t : ℝ =>
        ∑ m ∈ Finset.Icc ⌊X * Real.exp (-(v / H))⌋₊ ⌊2 * X * Real.exp (-(v / H))⌋₊,
          (b m / ((countPrimesIn P Q m : ℂ) + 1)) /
            (m : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I) := by
    funext t
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  rw [hEq]
  exact continuous_finset_dirPoly _ _

private lemma exp_sub_one_le_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp u - 1 ≤ 2 * u := by
  have h := Real.exp_bound (x := u) (n := 2) (by rw [abs_of_nonneg hu0]; linarith)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one] at h
  have habs : |u| = u := abs_of_nonneg hu0
  rw [habs] at h
  have h1 := (abs_le.mp (h (by norm_num))).2
  have h2 : u ^ 2 * ((Nat.succ 2 : ℝ) / ((Nat.factorial 2 : ℝ) * (2 : ℝ))) ≤ u := by
    norm_num; nlinarith
  linarith

private lemma sum_prime_inv_sq_tail_le (P : ℝ) (hP : 4 < P) (Q : ℝ) :
    ∑ p ∈ (Finset.Icc 2 ⌊Q⌋₊).filter (fun p => Nat.Prime p ∧ P ≤ (p : ℝ)),
      (1 : ℝ) / (p : ℝ) ^ 2 ≤ 2 / P := by
  set S := (Finset.Icc 2 ⌊Q⌋₊).filter (fun p => Nat.Prime p ∧ P ≤ (p : ℝ))
  have hP0 : 0 < P := by linarith
  by_cases hS : S = ∅
  · rw [hS, Finset.sum_empty]; positivity
  set a : ℕ := Nat.ceil P with ha_def
  have ha_ge : 4 ≤ a := by
    have : (4 : ℝ) < (a : ℝ) := lt_of_lt_of_le hP (Nat.le_ceil P)
    exact_mod_cast this.le
  have hsub : S ⊆ Finset.Icc a (max a ⌊Q⌋₊) := by
    intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hp
    rw [Finset.mem_Icc]
    exact ⟨Nat.ceil_le.mpr hp.2.2, hp.1.2.trans (le_max_right _ _)⟩
  have hle1 : ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2 ≤
      ∑ k ∈ Finset.Icc a (max a ⌊Q⌋₊), (1 : ℝ) / (k : ℝ) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have htel : ∀ b : ℕ, a ≤ b →
      ∑ k ∈ Finset.Icc a b, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / ((a : ℝ) - 1) := by
    intro b hab
    have hstep : ∀ k ∈ Finset.Icc a b,
        (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) := by
      intro k hk
      have hk4 : (4 : ℝ) ≤ (k : ℝ) := by
        have : 4 ≤ k := le_trans ha_ge (Finset.mem_Icc.mp hk).1
        exact_mod_cast this
      have hk0 : (0 : ℝ) < (k : ℝ) := by linarith
      have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
      have hdiff : 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) = 1 / (((k : ℝ) - 1) * (k : ℝ)) := by
        field_simp [hk0.ne', hk1.ne']
      rw [hdiff]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have hsum_tel : ∀ m : ℕ,
        ∑ k ∈ Finset.Icc a (a + m), (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) =
          1 / ((a : ℝ) - 1) - 1 / ((a + m : ℕ) : ℝ) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hIcc : Finset.Icc a (a + (m + 1)) =
            insert (a + (m + 1)) (Finset.Icc a (a + m)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnotmem : a + (m + 1) ∉ Finset.Icc a (a + m) := by
          simp only [Finset.mem_Icc]; omega
        rw [hIcc, Finset.sum_insert hnotmem, ih]
        have hcast : ((a + (m + 1) : ℕ) : ℝ) - 1 = ((a + m : ℕ) : ℝ) := by
          push_cast; ring
        rw [hcast]; ring
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hab
    calc ∑ k ∈ Finset.Icc a (a + m), (1 : ℝ) / (k : ℝ) ^ 2
        ≤ ∑ k ∈ Finset.Icc a (a + m), (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) :=
          Finset.sum_le_sum hstep
      _ = 1 / ((a : ℝ) - 1) - 1 / ((a + m : ℕ) : ℝ) := hsum_tel m
      _ ≤ 1 / ((a : ℝ) - 1) := by
          have : (0 : ℝ) ≤ 1 / ((a + m : ℕ) : ℝ) := by positivity
          linarith
  have hle2 := hle1.trans (htel (max a ⌊Q⌋₊) (le_max_left _ _))
  have ha_sub : P / 2 ≤ (a : ℝ) - 1 := by
    have haP : P ≤ (a : ℝ) := Nat.le_ceil P
    linarith
  have hle3 : 1 / ((a : ℝ) - 1) ≤ 2 / P := by
    have h1 : 1 / ((a : ℝ) - 1) ≤ 1 / (P / 2) :=
      one_div_le_one_div_of_le (by linarith) ha_sub
    have h2 : 1 / (P / 2) = 2 / P := by field_simp
    linarith
  exact hle2.trans hle3

private lemma card_sq_prime_div_le (P Q X : ℝ) (hP : 4 < P) (hX : 1 ≤ X) :
    (((Finset.Icc 1 ⌊4 * X⌋₊).filter (fun n =>
        ∃ p : ℕ, p.Prime ∧ P ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q ∧ p ^ 2 ∣ n)).card : ℝ) ≤
      8 * X / P := by
  set Pr := (Finset.Icc 2 ⌊Q⌋₊).filter (fun p => Nat.Prime p ∧ P ≤ (p : ℝ))
  set B := (Finset.Icc 1 ⌊4 * X⌋₊).filter (fun n =>
      ∃ p : ℕ, p.Prime ∧ P ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q ∧ p ^ 2 ∣ n)
  have hsub : B ⊆ Pr.biUnion (fun p => (Finset.Icc 1 ⌊4 * X⌋₊).filter (fun n => p ^ 2 ∣ n)) := by
    intro n hn
    simp only [B, Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨hnI, p, hp, hPp, hpQ, hp2⟩ := hn
    rw [Finset.mem_biUnion]
    refine ⟨p, ?_, ?_⟩
    · simp only [Pr, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hp.two_le, Nat.le_floor hpQ⟩, hp, hPp⟩
    · simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨hnI, hp2⟩
  have hcard1 : (B.card : ℝ) ≤
      ∑ p ∈ Pr, (((Finset.Icc 1 ⌊4 * X⌋₊).filter (fun n => p ^ 2 ∣ n)).card : ℝ) := by
    have h1 : B.card ≤ (Pr.biUnion (fun p =>
        (Finset.Icc 1 ⌊4 * X⌋₊).filter (fun n => p ^ 2 ∣ n))).card := Finset.card_le_card hsub
    have h2 := Finset.card_biUnion_le (s := Pr)
      (t := fun p => (Finset.Icc 1 ⌊4 * X⌋₊).filter (fun n => p ^ 2 ∣ n))
    exact_mod_cast h1.trans h2
  have hcard_each : ∀ p ∈ Pr,
      (((Finset.Icc 1 ⌊4 * X⌋₊).filter (fun n => p ^ 2 ∣ n)).card : ℝ) ≤
        4 * X / (p : ℝ) ^ 2 := by
    intro p hp
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2.1
    have hp2_pos : 0 < p ^ 2 := pow_pos hp_prime.pos 2
    have hmaps : Set.MapsTo (fun n => n / p ^ 2)
        (((Finset.Icc 1 ⌊4 * X⌋₊).filter (fun n => p ^ 2 ∣ n) : Finset ℕ) : Set ℕ)
        ((Finset.Icc 1 (⌊4 * X⌋₊ / p ^ 2) : Finset ℕ) : Set ℕ) := by
      intro n hn
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      obtain ⟨⟨hn1, hnle⟩, hdvd⟩ := hn
      refine ⟨?_, Nat.div_le_div_right hnle⟩
      have hge : p ^ 2 ≤ n := Nat.le_of_dvd (by omega) hdvd
      exact Nat.div_pos hge hp2_pos
    have hinj : Set.InjOn (fun n => n / p ^ 2)
        (((Finset.Icc 1 ⌊4 * X⌋₊).filter (fun n => p ^ 2 ∣ n) : Finset ℕ) : Set ℕ) := by
      intro n1 hn1 n2 hn2 heq
      simp only [Finset.mem_coe, Finset.mem_filter] at hn1 hn2
      have h1 := Nat.mul_div_cancel' hn1.2
      have h2 := Nat.mul_div_cancel' hn2.2
      dsimp only at heq
      rw [← h1, ← h2, heq]
    have hc := Finset.card_le_card_of_injOn (fun n => n / p ^ 2) hmaps hinj
    rw [Nat.card_Icc, Nat.add_sub_cancel_right] at hc
    have hcR : (((Finset.Icc 1 ⌊4 * X⌋₊).filter (fun n => p ^ 2 ∣ n)).card : ℝ) ≤
        ((⌊4 * X⌋₊ / p ^ 2 : ℕ) : ℝ) := by exact_mod_cast hc
    have hdiv : ((⌊4 * X⌋₊ / p ^ 2 : ℕ) : ℝ) ≤ (⌊4 * X⌋₊ : ℝ) / ((p ^ 2 : ℕ) : ℝ) :=
      Nat.cast_div_le
    have hfl : (⌊4 * X⌋₊ : ℝ) ≤ 4 * X := Nat.floor_le (by linarith)
    have hdiv2 : (⌊4 * X⌋₊ : ℝ) / ((p ^ 2 : ℕ) : ℝ) ≤ 4 * X / (p : ℝ) ^ 2 := by
      push_cast
      exact div_le_div_of_nonneg_right hfl (by positivity)
    exact hcR.trans (hdiv.trans hdiv2)
  calc (B.card : ℝ)
      ≤ ∑ p ∈ Pr, (((Finset.Icc 1 ⌊4 * X⌋₊).filter (fun n => p ^ 2 ∣ n)).card : ℝ) := hcard1
    _ ≤ ∑ p ∈ Pr, (4 * X / (p : ℝ) ^ 2) := Finset.sum_le_sum hcard_each
    _ = 4 * X * ∑ p ∈ Pr, (1 : ℝ) / (p : ℝ) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
    _ ≤ 4 * X * (2 / P) := mul_le_mul_of_nonneg_left (sum_prime_inv_sq_tail_le P hP Q) (by linarith)
    _ = 8 * X / P := by ring

private lemma countPrimesIn_eq_card_filter (P Q : ℝ) (n : ℕ) :
    countPrimesIn P Q n =
      (n.primeFactors.filter (fun p : ℕ => P ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q)).card := by
  unfold countPrimesIn
  symm
  refine Finset.card_nbij (fun p : ℕ => (p : ℝ)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter] at hp ⊢
    refine ⟨?_, hp.2⟩
    exact Finset.mem_sup.mpr ⟨p, hp.1, Finset.mem_singleton_self (p : ℝ)⟩
  · intro p1 _ p2 _ heq
    exact Nat.cast_injective heq
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter] at hx
    rcases hx with ⟨hx1, hx2⟩
    obtain ⟨p, hp, hxp⟩ := Finset.mem_sup.mp hx1
    change x ∈ ({(p : ℝ)} : Finset ℝ) at hxp
    rw [Finset.mem_singleton] at hxp
    subst hxp
    exact ⟨p, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hp, hx2⟩), rfl⟩

set_option maxHeartbeats 2400000 in
/-- **Subset-restricted MR Lemma 12 (Buchstab/Ramaré decomposition on `E ⊆ [-T, T]`)**. -/
theorem subset_buchstab_decomposition
    (hMVT : DirichletMeanValueStatement) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (H P Q X T : ℝ) (a b c : ℕ → ℂ) (E : Set ℝ),
        1 ≤ H → 1 ≤ P → P ≤ Q → Q ≤ X → 1 ≤ T → 1 ≤ X →
        MeasurableSet E → E ⊆ Set.Icc (-T) T →
        (∀ n, ‖a n‖ ≤ 1) → (∀ n, ‖b n‖ ≤ 1) → (∀ n, ‖c n‖ ≤ 1) →
        (∀ (m p : ℕ), p.Prime → P ≤ (p : ℝ) → (p : ℝ) ≤ Q → ¬ p ∣ m →
          a (m * p) = b m * c p) →
        (∫ t in E,
            ‖∑ n ∈ Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊,
                a n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) ≤
          C * (((H * Real.log (Q / P) + 1) *
                ∑ v ∈ mrI H P Q,
                  ∫ t in E,
                    ‖mrQPoly c P Q (v : ℝ) H ((1 : ℂ) + (t : ℂ) * Complex.I) *
                      mrRPoly b P Q (v : ℝ) H X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2)
              + ((T + X) / X) * (mrNoIntervalPrimeSum a P Q X + 1 / H + 1 / P + Q / X)) := by
  obtain ⟨Cm, hCm_pos, hCm⟩ := dirPoly_one_add_it_mean_value hMVT
  refine ⟨max 64 (10000 * Cm), by positivity, ?_⟩
  intro H P Q X T a b c E hH1 hP1 hPQ hQX hT1 hX1 hEm hEsub ha1 hb1 hc1 hmul
  set C0 : ℝ := max 64 (10000 * Cm)
  have hC0_ge_64 : 64 ≤ C0 := le_max_left _ _
  have hC0_ge_Cm : 10000 * Cm ≤ C0 := le_max_right _ _
  have hXpos : 0 < X := by linarith
  have hPpos : 0 < P := by linarith
  have hHpos : 0 < H := by linarith
  have hQpos : 0 < Q := by linarith
  have hmain_nonneg : 0 ≤ (H * Real.log (Q / P) + 1) *
      ∑ v ∈ mrI H P Q,
        ∫ t in E,
          ‖mrQPoly c P Q (v : ℝ) H ((1 : ℂ) + (t : ℂ) * Complex.I) *
            mrRPoly b P Q (v : ℝ) H X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 := by
    have hlogQP : 0 ≤ Real.log (Q / P) := Real.log_nonneg ((one_le_div hPpos).mpr hPQ)
    refine mul_nonneg (by nlinarith) ?_
    exact Finset.sum_nonneg fun v _ =>
      MeasureTheory.setIntegral_nonneg hEm fun t _ => sq_nonneg _
  have herr_terms_nonneg :
      0 ≤ mrNoIntervalPrimeSum a P Q X ∧ 0 ≤ 1 / H ∧ 0 ≤ 1 / P ∧ 0 ≤ Q / X := by
    refine ⟨?_, by positivity, by positivity, by positivity⟩
    unfold mrNoIntervalPrimeSum
    exact Finset.sum_nonneg fun n _ => by positivity
  -- Helper: bound ∫_E ‖∑_{n ∈ Icc 1 N} d n / n^{1+it}‖^2 by ∫_{-T}^T
  have hE_le_T : ∀ (d : ℕ → ℂ) (N : ℕ), 1 ≤ N →
      (∫ t in E, ‖∑ n ∈ Finset.Icc 1 N, d n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) ≤
        Cm * (T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖d n‖ ^ 2 / (n : ℝ) ^ 2 := by
    intro d N hN
    have hcont : Continuous fun t : ℝ =>
        ‖∑ n ∈ Finset.Icc 1 N, d n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 :=
      (continuous_finset_dirPoly (Finset.Icc 1 N) d).norm.pow 2
    have hIntIcc : IntegrableOn (fun t : ℝ =>
        ‖∑ n ∈ Finset.Icc 1 N, d n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2)
        (Set.Icc (-T) T) volume := hcont.continuousOn.integrableOn_Icc
    have h1 : (∫ t in E, ‖∑ n ∈ Finset.Icc 1 N, d n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) ≤
        ∫ t in Set.Icc (-T) T, ‖∑ n ∈ Finset.Icc 1 N, d n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 :=
      MeasureTheory.setIntegral_mono_set hIntIcc
        (Filter.Eventually.of_forall fun _ => sq_nonneg _) hEsub.eventuallyLE
    have h2 : (∫ t in Set.Icc (-T) T,
          ‖∑ n ∈ Finset.Icc 1 N, d n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) =
        ∫ t in (-T)..T,
          ‖∑ n ∈ Finset.Icc 1 N, d n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T),
          MeasureTheory.integral_Icc_eq_integral_Ioc]
    exact (h1.trans_eq h2).trans (hCm d N T hN hT1)
  -- Helper: trivial bound on the LHS via MVT
  have htriv :
      (∫ t in E, ‖∑ n ∈ Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊,
          a n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) ≤
        16 * Cm * ((T + X) / X) := by
    let d : ℕ → ℂ := fun n => if ⌊X⌋₊ ≤ n then a n else 0
    have hN1 : 1 ≤ ⌊2 * X⌋₊ := Nat.le_floor (by norm_num; linarith)
    have hflX : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by norm_num; linarith)
    have hsum_eq : ∀ t : ℝ,
        (∑ n ∈ Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊,
            a n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)) =
          ∑ n ∈ Finset.Icc 1 ⌊2 * X⌋₊,
            d n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I) := by
      intro t
      have hsub : Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊ ⊆ Finset.Icc 1 ⌊2 * X⌋₊ := by
        intro n hn; rw [Finset.mem_Icc] at hn ⊢; exact ⟨by omega, hn.2⟩
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun n hn => ?_
        dsimp only [d]; rw [if_pos (Finset.mem_Icc.mp hn).1]
      · intro n hn hnot
        rw [Finset.mem_Icc] at hn hnot
        dsimp only [d]; rw [if_neg (by omega)]; simp
    have hint_eq :
        (∫ t in E, ‖∑ n ∈ Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊,
            a n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) =
          ∫ t in E, ‖∑ n ∈ Finset.Icc 1 ⌊2 * X⌋₊,
            d n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 := by
      congr 1; ext t; rw [hsum_eq t]
    rw [hint_eq]
    have hbd := hE_le_T d ⌊2 * X⌋₊ hN1
    have hcoeff : ∑ n ∈ Finset.Icc 1 ⌊2 * X⌋₊, ‖d n‖ ^ 2 / (n : ℝ) ^ 2 ≤ 8 / X := by
      have hX_half : X / 2 ≤ (⌊X⌋₊ : ℝ) := by
        by_cases hX2 : X < 2
        · have : (1 : ℝ) ≤ (⌊X⌋₊ : ℝ) := by exact_mod_cast hflX
          linarith
        · push_neg at hX2
          have := Nat.lt_floor_add_one X
          linarith
      have hterm : ∀ n ∈ Finset.Icc 1 ⌊2 * X⌋₊,
          ‖d n‖ ^ 2 / (n : ℝ) ^ 2 ≤ 4 / X ^ 2 := by
        intro n _
        dsimp only [d]
        split_ifs with hge
        · have hn_ge : X / 2 ≤ (n : ℝ) := hX_half.trans (by exact_mod_cast hge)
          have h1 : ‖a n‖ ^ 2 ≤ 1 := by nlinarith [ha1 n, norm_nonneg (a n)]
          have hsq : X ^ 2 / 4 ≤ (n : ℝ) ^ 2 := by nlinarith
          calc ‖a n‖ ^ 2 / (n : ℝ) ^ 2 ≤ 1 / (X ^ 2 / 4) :=
                div_le_div₀ zero_le_one h1 (by positivity) hsq
            _ = 4 / X ^ 2 := by field_simp
        · simp; positivity
      calc ∑ n ∈ Finset.Icc 1 ⌊2 * X⌋₊, ‖d n‖ ^ 2 / (n : ℝ) ^ 2
          ≤ ∑ _n ∈ Finset.Icc 1 ⌊2 * X⌋₊, (4 / X ^ 2) := Finset.sum_le_sum hterm
        _ = (⌊2 * X⌋₊ : ℝ) * (4 / X ^ 2) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel_right, nsmul_eq_mul]
        _ ≤ (2 * X) * (4 / X ^ 2) :=
            mul_le_mul_of_nonneg_right (Nat.floor_le (by linarith)) (by positivity)
        _ = 8 / X := by field_simp; ring
    have hTN : T + (⌊2 * X⌋₊ : ℝ) ≤ 2 * (T + X) := by
      have : (⌊2 * X⌋₊ : ℝ) ≤ 2 * X := Nat.floor_le (by linarith)
      linarith
    calc (∫ t in E, ‖∑ n ∈ Finset.Icc 1 ⌊2 * X⌋₊,
            d n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2)
        ≤ Cm * (T + (⌊2 * X⌋₊ : ℝ)) * ∑ n ∈ Finset.Icc 1 ⌊2 * X⌋₊, ‖d n‖ ^ 2 / (n : ℝ) ^ 2 := hbd
      _ ≤ Cm * (2 * (T + X)) * (8 / X) := by
          have h1 : Cm * (T + (⌊2 * X⌋₊ : ℝ)) ≤ Cm * (2 * (T + X)) :=
            mul_le_mul_of_nonneg_left hTN hCm_pos.le
          exact mul_le_mul h1 hcoeff (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = 16 * Cm * ((T + X) / X) := by ring
  -- Trivial regime: if P ≤ 4 or H ≤ 2 or X / 4 ≤ Q, then 1/H + 1/P + Q/X ≥ 1/4
  by_cases htriv_case : P ≤ 4 ∨ H ≤ 2 ∨ X / 4 ≤ Q
  · have hge_quarter : (1 : ℝ) / 4 ≤
        mrNoIntervalPrimeSum a P Q X + 1 / H + 1 / P + Q / X := by
      rcases htriv_case with hP4 | hH2 | hQX4
      · have : (1 : ℝ) / 4 ≤ 1 / P := one_div_le_one_div_of_le hPpos hP4
        linarith
      · have : (1 : ℝ) / 2 ≤ 1 / H := one_div_le_one_div_of_le hHpos hH2
        linarith
      · have : (1 : ℝ) / 4 ≤ Q / X := by rw [le_div_iff₀ hXpos]; linarith
        linarith
    have hTX_pos : 0 ≤ (T + X) / X := by positivity
    calc (∫ t in E, ‖∑ n ∈ Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊,
            a n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2)
        ≤ 16 * Cm * ((T + X) / X) := htriv
      _ ≤ (64 * Cm) * (((T + X) / X) *
            (mrNoIntervalPrimeSum a P Q X + 1 / H + 1 / P + Q / X)) := by
          have := mul_le_mul_of_nonneg_left hge_quarter hTX_pos
          nlinarith
      _ ≤ C0 * (((T + X) / X) *
            (mrNoIntervalPrimeSum a P Q X + 1 / H + 1 / P + Q / X)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ C0 * (((H * Real.log (Q / P) + 1) *
            ∑ v ∈ mrI H P Q,
              ∫ t in E,
                ‖mrQPoly c P Q (v : ℝ) H ((1 : ℂ) + (t : ℂ) * Complex.I) *
                  mrRPoly b P Q (v : ℝ) H X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2)
            + ((T + X) / X) * (mrNoIntervalPrimeSum a P Q X + 1 / H + 1 / P + Q / X)) := by
          have hadd :
              ((T + X) / X) * (mrNoIntervalPrimeSum a P Q X + 1 / H + 1 / P + Q / X) ≤
                ((H * Real.log (Q / P) + 1) *
                  ∑ v ∈ mrI H P Q,
                    ∫ t in E,
                      ‖mrQPoly c P Q (v : ℝ) H ((1 : ℂ) + (t : ℂ) * Complex.I) *
                        mrRPoly b P Q (v : ℝ) H X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2)
                  + ((T + X) / X) * (mrNoIntervalPrimeSum a P Q X + 1 / H + 1 / P + Q / X) :=
            le_add_of_nonneg_left hmain_nonneg
          exact mul_le_mul_of_nonneg_left hadd (by positivity)
  -- Main regime: 4 < P, 2 < H, Q < X / 4 (hence 16 < X)
  push_neg at htriv_case
  obtain ⟨hP4, hH2, hQX4⟩ := htriv_case
  have hX16 : 16 < X := by linarith
  have hN4_ge1 : 1 ≤ ⌊4 * X⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hX_half_fl : X / 2 ≤ (⌊X⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one X; linarith
  -- Define the three subsets of S_main = Icc ⌊X⌋₊ ⌊2*X⌋₊
  set S_main : Finset ℕ := Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊
  let hasSqPrime (n : ℕ) : Prop :=
    ∃ p : ℕ, p.Prime ∧ P ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q ∧ p ^ 2 ∣ n
  set S_0 : Finset ℕ := S_main.filter (fun n => noPrimeFactorIn P Q n)
  set S_sq : Finset ℕ := S_main.filter (fun n => ¬ noPrimeFactorIn P Q n ∧ hasSqPrime n)
  set S_good : Finset ℕ := S_main.filter (fun n => ¬ noPrimeFactorIn P Q n ∧ ¬ hasSqPrime n)
  -- Coefficients of the 4 pieces: E_0 (from S_0), E_sq (from S_sq), M (from Q*R), E_diff (S_good - Q*R)
  let d0 : ℕ → ℂ := fun n => if n ∈ S_0 then a n else 0
  let dsq : ℕ → ℂ := fun n => if n ∈ S_sq then a n else 0
  -- Coefficient of n^{-s} in ∑_{v ∈ mrI H P Q} Q_{v,H}(s) R_{v,H}(s)
  let Pset (v : ℕ) : Finset ℕ :=
    (Finset.Icc 2 ⌊Q⌋₊).filter (fun p =>
      Nat.Prime p ∧ P ≤ (p : ℝ) ∧
        Real.exp ((v : ℝ) / H) ≤ (p : ℝ) ∧ (p : ℝ) < Real.exp (((v : ℝ) + 1) / H))
  let Mset (v : ℕ) : Finset ℕ :=
    Finset.Icc ⌊X * Real.exp (-((v : ℝ) / H))⌋₊ ⌊2 * X * Real.exp (-((v : ℝ) / H))⌋₊
  let qrCoeff (n : ℕ) : ℂ :=
    ∑ v ∈ mrI H P Q,
      ∑ p ∈ (Pset v).filter (fun p => p ∣ n ∧ n / p ∈ Mset v),
        c p * b (n / p) / ((countPrimesIn P Q (n / p) : ℂ) + 1)
  let ddiff : ℕ → ℂ := fun n => (if n ∈ S_good then a n else 0) - qrCoeff n
  -- Key properties of Pset v and Mset v
  have hMset_range : ∀ v ∈ mrI H P Q, ∀ p ∈ Pset v, ∀ m ∈ Mset v,
      1 ≤ m ∧ X / 2 ≤ (m * p : ℝ) ∧ (m * p : ℝ) ≤ 4 * X ∧
      X - Q ≤ (m * p : ℝ) ∧ (m * p : ℝ) ≤ 2 * X + 4 * X / H := by
    intro v _ p hp m hm
    simp only [Pset, Finset.mem_filter, Finset.mem_Icc] at hp
    simp only [Mset, Finset.mem_Icc] at hm
    obtain ⟨⟨hp2, hpQ_fl⟩, hp_pr, hPp, hlo_p, hhi_p⟩ := hp
    have hpQ : (p : ℝ) ≤ Q := by
      have h1 : (p : ℝ) ≤ (⌊Q⌋₊ : ℝ) := by exact_mod_cast hpQ_fl
      exact h1.trans (Nat.floor_le hQpos.le)
    have hev_le_Q : Real.exp ((v : ℝ) / H) ≤ Q := hlo_p.trans hpQ
    have hXev_gt4 : 4 < X * Real.exp (-((v : ℝ) / H)) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos _)]
      linarith
    have hm1 : 1 ≤ m := le_trans (Nat.le_floor (by linarith)) hm.1
    have hm_lo : X * Real.exp (-((v : ℝ) / H)) - 1 < (m : ℝ) := by
      have h1 := Nat.lt_floor_add_one (X * Real.exp (-((v : ℝ) / H)))
      have h2 : (⌊X * Real.exp (-((v : ℝ) / H))⌋₊ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm.1
      linarith
    have hm_hi : (m : ℝ) ≤ 2 * X * Real.exp (-((v : ℝ) / H)) :=
      (by exact_mod_cast hm.2 : (m : ℝ) ≤ (⌊2 * X * Real.exp (-((v : ℝ) / H))⌋₊ : ℝ)).trans
        (Nat.floor_le (by positivity))
    have hmp_lo : X - Q ≤ (m : ℝ) * (p : ℝ) := by
      have h1 : (X * Real.exp (-((v : ℝ) / H)) - 1) * Real.exp ((v : ℝ) / H) ≤
          (m : ℝ) * (p : ℝ) := by
        have hm0 : 0 ≤ X * Real.exp (-((v : ℝ) / H)) - 1 := by linarith
        exact mul_le_mul hm_lo.le hlo_p (Real.exp_pos _).le (by linarith)
      have h2 : (X * Real.exp (-((v : ℝ) / H)) - 1) * Real.exp ((v : ℝ) / H) =
          X - Real.exp ((v : ℝ) / H) := by
        rw [sub_mul, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, one_mul]
      linarith
    have h1H_le : 1 / H ≤ 1 / 2 := by
      rw [one_div_le_one_div hHpos (by norm_num)]; linarith
    have hexp1H : Real.exp (1 / H) ≤ 1 + 2 / H := by
      have h1 := exp_sub_one_le_two_mul (by positivity : (0 : ℝ) ≤ 1 / H) h1H_le
      have h2 : 2 * (1 / H) = 2 / H := by ring
      linarith
    have hmp_hi : (m : ℝ) * (p : ℝ) ≤ 2 * X + 4 * X / H := by
      have h1 : (m : ℝ) * (p : ℝ) ≤
          (2 * X * Real.exp (-((v : ℝ) / H))) * Real.exp (((v : ℝ) + 1) / H) :=
        mul_le_mul hm_hi hhi_p.le (by positivity) (by positivity)
      have h2 : (2 * X * Real.exp (-((v : ℝ) / H))) * Real.exp (((v : ℝ) + 1) / H) =
          2 * X * Real.exp (1 / H) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2; ring
      have h3 : 2 * X * Real.exp (1 / H) ≤ 2 * X * (1 + 2 / H) :=
        mul_le_mul_of_nonneg_left hexp1H (by linarith)
      have h4 : 2 * X * (1 + 2 / H) = 2 * X + 4 * X / H := by ring
      linarith
    refine ⟨hm1, ?_, ?_, ?_, ?_⟩
    · push_cast; linarith
    · push_cast
      have : 4 * X / H ≤ 2 * X := by
        rw [div_le_iff₀ hHpos]; nlinarith
      linarith
    · push_cast; exact hmp_lo
    · push_cast; exact hmp_hi
  -- Rewrite ∑_{v ∈ mrI H P Q} Q_{v,H}(1+it) * R_{v,H}(1+it) as a Dirichlet polynomial over Icc 1 ⌊4*X⌋₊
  have hQR_eq : ∀ t : ℝ,
      (∑ v ∈ mrI H P Q,
          mrQPoly c P Q (v : ℝ) H ((1 : ℂ) + (t : ℂ) * Complex.I) *
            mrRPoly b P Q (v : ℝ) H X ((1 : ℂ) + (t : ℂ) * Complex.I)) =
        ∑ n ∈ Finset.Icc 1 ⌊4 * X⌋₊,
          qrCoeff n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I) := by
    intro t
    set s : ℂ := (1 : ℂ) + (t : ℂ) * Complex.I
    have hstep1 : ∀ v ∈ mrI H P Q,
        mrQPoly c P Q (v : ℝ) H s * mrRPoly b P Q (v : ℝ) H X s =
          ∑ n ∈ Finset.Icc 1 ⌊4 * X⌋₊,
            (∑ p ∈ (Pset v).filter (fun p => p ∣ n ∧ n / p ∈ Mset v),
              c p * b (n / p) / ((countPrimesIn P Q (n / p) : ℂ) + 1)) / (n : ℂ) ^ s := by
      intro v hv
      unfold mrQPoly mrRPoly
      rw [Finset.sum_mul]
      have hinner : ∑ p ∈ Pset v,
          (c p / (p : ℂ) ^ s) *
            (∑ m ∈ Mset v, b m / (m : ℂ) ^ s / ((countPrimesIn P Q m : ℂ) + 1)) =
          ∑ p ∈ Pset v, ∑ m ∈ Mset v,
            (c p * b m / ((countPrimesIn P Q m : ℂ) + 1)) / ((m * p : ℕ) : ℂ) ^ s := by
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hpr := (Finset.mem_filter.mp hp).2.1
        have hm1 := (hMset_range v hv p hp m hm).1
        have hcpow : ((m * p : ℕ) : ℂ) ^ s = (m : ℂ) ^ s * (p : ℂ) ^ s := by
          rw [Nat.cast_mul, ← Complex.ofReal_natCast m, ← Complex.ofReal_natCast p,
              Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg p)]
        rw [hcpow]
        ring
      rw [hinner]
      -- Swap to sum over n = m * p ∈ Icc 1 ⌊4 * X⌋₊
      have hrhs : ∑ n ∈ Finset.Icc 1 ⌊4 * X⌋₊,
          (∑ p ∈ (Pset v).filter (fun p => p ∣ n ∧ n / p ∈ Mset v),
            c p * b (n / p) / ((countPrimesIn P Q (n / p) : ℂ) + 1)) / (n : ℂ) ^ s =
          ∑ n ∈ Finset.Icc 1 ⌊4 * X⌋₊,
            ∑ p ∈ (Pset v).filter (fun p => p ∣ n ∧ n / p ∈ Mset v),
              (c p * b (n / p) / ((countPrimesIn P Q (n / p) : ℂ) + 1)) / (n : ℂ) ^ s := by
        refine Finset.sum_congr rfl fun n _ => Finset.sum_div _ _ _
      rw [hrhs]
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_nbij (fun pm => ⟨pm.2 * pm.1, pm.1⟩) ?_ ?_ ?_ ?_
      · intro ⟨p, m⟩ hpm
        simp only [Finset.mem_sigma] at hpm
        have hpr := (Finset.mem_filter.mp hpm.1).2.1
        have hr := hMset_range v hv p hpm.1 m hpm.2
        simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter]
        refine ⟨⟨?_, Nat.le_floor (by exact_mod_cast hr.2.2.1)⟩,
          hpm.1, dvd_mul_left p m, ?_⟩
        · have : 1 ≤ m * p := Nat.mul_pos hr.1 hpr.pos
          exact this
        · rw [Nat.mul_div_cancel m hpr.pos]; exact hpm.2
      · intro ⟨p1, m1⟩ h1 ⟨p2, m2⟩ h2 heq
        simp only [Sigma.mk.inj_iff] at heq
        obtain ⟨hprod, hp_eq⟩ := heq
        have hp_eq' : p1 = p2 := eq_of_heq hp_eq
        subst hp_eq'
        have hpr := (Finset.mem_filter.mp (Finset.mem_sigma.mp h1).1).2.1
        have hm_eq : m1 = m2 := Nat.eq_of_mul_eq_mul_right hpr.pos hprod
        subst hm_eq; rfl
      · intro ⟨n, p⟩ hnp
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter] at hnp
        obtain ⟨_, hpv, hpn, hmM⟩ := hnp
        refine ⟨⟨p, n / p⟩, ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_sigma]; exact ⟨hpv, hmM⟩
        · simp only [Sigma.mk.inj_iff, heq_eq_eq, and_true]
          exact Nat.div_mul_cancel hpn
      · intro ⟨p, m⟩ hpm
        simp only [Finset.mem_sigma] at hpm
        have hpr := (Finset.mem_filter.mp hpm.1).2.1
        simp only [Nat.mul_div_cancel m hpr.pos]
    calc ∑ v ∈ mrI H P Q, mrQPoly c P Q (v : ℝ) H s * mrRPoly b P Q (v : ℝ) H X s
        = ∑ v ∈ mrI H P Q, ∑ n ∈ Finset.Icc 1 ⌊4 * X⌋₊,
            (∑ p ∈ (Pset v).filter (fun p => p ∣ n ∧ n / p ∈ Mset v),
              c p * b (n / p) / ((countPrimesIn P Q (n / p) : ℂ) + 1)) / (n : ℂ) ^ s :=
          Finset.sum_congr rfl hstep1
      _ = ∑ n ∈ Finset.Icc 1 ⌊4 * X⌋₊, ∑ v ∈ mrI H P Q,
            (∑ p ∈ (Pset v).filter (fun p => p ∣ n ∧ n / p ∈ Mset v),
              c p * b (n / p) / ((countPrimesIn P Q (n / p) : ℂ) + 1)) / (n : ℂ) ^ s :=
          Finset.sum_comm
      _ = ∑ n ∈ Finset.Icc 1 ⌊4 * X⌋₊, qrCoeff n / (n : ℂ) ^ s := by
          refine Finset.sum_congr rfl fun n _ => ?_
          dsimp only [qrCoeff]; rw [Finset.sum_div]
  -- Pointwise decomposition: main sum = Q*R + E_0 + E_sq + E_diff
  have hdecomp : ∀ t : ℝ,
      (∑ n ∈ S_main, a n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)) =
        (∑ v ∈ mrI H P Q,
          mrQPoly c P Q (v : ℝ) H ((1 : ℂ) + (t : ℂ) * Complex.I) *
            mrRPoly b P Q (v : ℝ) H X ((1 : ℂ) + (t : ℂ) * Complex.I)) +
        (∑ n ∈ Finset.Icc 1 ⌊4 * X⌋₊, d0 n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)) +
        (∑ n ∈ Finset.Icc 1 ⌊4 * X⌋₊, dsq n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)) +
        (∑ n ∈ Finset.Icc 1 ⌊4 * X⌋₊, ddiff n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)) := by
    intro t
    rw [hQR_eq t]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hsub : S_main ⊆ Finset.Icc 1 ⌊4 * X⌋₊ := by
      intro n hn; rw [Finset.mem_Icc] at hn ⊢
      exact ⟨le_trans (Nat.le_floor (by norm_num; linarith)) hn.1,
        le_trans hn.2 (Nat.floor_mono (by linarith))⟩
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun n hn => ?_
      dsimp only [d0, dsq, ddiff]
      have hpart : (if n ∈ S_0 then a n else 0) + (if n ∈ S_sq then a n else 0) +
          (if n ∈ S_good then a n else 0) = a n := by
        simp only [S_0, S_sq, S_good, Finset.mem_filter, hn, true_and]
        by_cases h1 : noPrimeFactorIn P Q n
        · simp [h1]
        · by_cases h2 : hasSqPrime n <;> simp [h1, h2]
      calc a n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)
          = ((if n ∈ S_0 then a n else 0) + (if n ∈ S_sq then a n else 0) +
              (if n ∈ S_good then a n else 0)) / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I) := by
            rw [hpart]
        _ = _ := by ring
    · intro n _ hnot
      have h0 : n ∉ S_0 := fun h => hnot (Finset.mem_filter.mp h).1
      have hsq : n ∉ S_sq := fun h => hnot (Finset.mem_filter.mp h).1
      have hgd : n ∉ S_good := fun h => hnot (Finset.mem_filter.mp h).1
      dsimp only [d0, dsq, ddiff]
      simp only [h0, hsq, hgd, ↓reduceIte, zero_sub]
      ring
  -- Pointwise norm-squared bound: ‖A + B + C + D‖^2 ≤ 4 (‖A‖^2 + ‖B‖^2 + ‖C‖^2 + ‖D‖^2)
  have hsq4 : ∀ z1 z2 z3 z4 : ℂ,
      ‖z1 + z2 + z3 + z4‖ ^ 2 ≤ 4 * (‖z1‖ ^ 2 + ‖z2‖ ^ 2 + ‖z3‖ ^ 2 + ‖z4‖ ^ 2) := by
    intro z1 z2 z3 z4
    have htri : ‖z1 + z2 + z3 + z4‖ ≤ ‖z1‖ + ‖z2‖ + ‖z3‖ + ‖z4‖ := by
      calc ‖z1 + z2 + z3 + z4‖ ≤ ‖z1 + z2 + z3‖ + ‖z4‖ := norm_add_le _ _
        _ ≤ ‖z1 + z2‖ + ‖z3‖ + ‖z4‖ := by linarith [norm_add_le (z1 + z2) z3]
        _ ≤ ‖z1‖ + ‖z2‖ + ‖z3‖ + ‖z4‖ := by linarith [norm_add_le z1 z2]
    have h0 : 0 ≤ ‖z1 + z2 + z3 + z4‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖z1‖ - ‖z2‖), sq_nonneg (‖z1‖ - ‖z3‖), sq_nonneg (‖z1‖ - ‖z4‖),
      sq_nonneg (‖z2‖ - ‖z3‖), sq_nonneg (‖z2‖ - ‖z4‖), sq_nonneg (‖z3‖ - ‖z4‖)]
  -- Bound the main term via Cauchy-Schwarz over v ∈ mrI H P Q
  have hcard_I : ((mrI H P Q).card : ℝ) ≤ 2 * (H * Real.log (Q / P) + 1) := by
    unfold mrI
    rw [Nat.card_Icc]
    have hlo_le : ⌊H * Real.log P⌋₊ ≤ ⌊H * Real.log Q⌋₊ :=
      Nat.floor_mono (mul_le_mul_of_nonneg_left (Real.log_le_log hPpos hPQ) hHpos.le)
    have hcast : ((⌊H * Real.log Q⌋₊ + 1 - ⌊H * Real.log P⌋₊ : ℕ) : ℝ) =
        (⌊H * Real.log Q⌋₊ : ℝ) + 1 - (⌊H * Real.log P⌋₊ : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    rw [hcast]
    have h1 : (⌊H * Real.log Q⌋₊ : ℝ) ≤ H * Real.log Q :=
      Nat.floor_le (mul_nonneg hHpos.le (Real.log_nonneg (hP1.trans hPQ)))
    have h2 : H * Real.log P - 1 < (⌊H * Real.log P⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one (H * Real.log P); linarith
    have hlog : Real.log (Q / P) = Real.log Q - Real.log P :=
      Real.log_div hQpos.ne' hPpos.ne'
    have hlog_nn : 0 ≤ H * (Real.log Q - Real.log P) :=
      mul_nonneg hHpos.le (sub_nonneg.mpr (Real.log_le_log hPpos hPQ))
    rw [hlog]; linarith
  have hCS_QR : ∀ t : ℝ,
      ‖∑ v ∈ mrI H P Q,
          mrQPoly c P Q (v : ℝ) H ((1 : ℂ) + (t : ℂ) * Complex.I) *
            mrRPoly b P Q (v : ℝ) H X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 ≤
        2 * (H * Real.log (Q / P) + 1) *
          ∑ v ∈ mrI H P Q,
            ‖mrQPoly c P Q (v : ℝ) H ((1 : ℂ) + (t : ℂ) * Complex.I) *
              mrRPoly b P Q (v : ℝ) H X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 := by
    intro t
    have htri := norm_sum_le (mrI H P Q) (fun v =>
      mrQPoly c P Q (v : ℝ) H ((1 : ℂ) + (t : ℂ) * Complex.I) *
        mrRPoly b P Q (v : ℝ) H X ((1 : ℂ) + (t : ℂ) * Complex.I))
    have hcs := sq_sum_le_card_mul_sum_sq (s := mrI H P Q) (f := fun v =>
      ‖mrQPoly c P Q (v : ℝ) H ((1 : ℂ) + (t : ℂ) * Complex.I) *
        mrRPoly b P Q (v : ℝ) H X ((1 : ℂ) + (t : ℂ) * Complex.I)‖)
    have hsq1 : ‖∑ v ∈ mrI H P Q,
        mrQPoly c P Q (v : ℝ) H ((1 : ℂ) + (t : ℂ) * Complex.I) *
          mrRPoly b P Q (v : ℝ) H X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 ≤
        ((mrI H P Q).card : ℝ) * ∑ v ∈ mrI H P Q,
          ‖mrQPoly c P Q (v : ℝ) H ((1 : ℂ) + (t : ℂ) * Complex.I) *
            mrRPoly b P Q (v : ℝ) H X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs
    exact hsq1.trans (mul_le_mul_of_nonneg_right hcard_I
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  -- Now bound the L2 norms of d0, dsq, ddiff!
  -- (1) d0 bound
  have hd0_L2 : ∑ n ∈ Finset.Icc 1 ⌊4 * X⌋₊, ‖d0 n‖ ^ 2 / (n : ℝ) ^ 2 ≤
      (2 / X) * mrNoIntervalPrimeSum a P Q X := by
    have hsub : S_0 ⊆ Finset.Icc 1 ⌊4 * X⌋₊ := by
      intro n hn
      have h1 := (Finset.mem_filter.mp hn).1
      rw [Finset.mem_Icc] at h1 ⊢
      exact ⟨le_trans (Nat.le_floor (by norm_num; linarith)) h1.1,
        le_trans h1.2 (Nat.floor_mono (by linarith))⟩
    rw [← Finset.sum_subset hsub]
    · unfold mrNoIntervalPrimeSum
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn => ?_
      dsimp only [d0]; rw [if_pos hn]
      have hnI := (Finset.mem_filter.mp hn).1
      have hn_ge : X / 2 ≤ (n : ℝ) := hX_half_fl.trans (by exact_mod_cast (Finset.mem_Icc.mp hnI).1)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
      calc ‖a n‖ ^ 2 / (n : ℝ) ^ 2 = (1 / (n : ℝ)) * (‖a n‖ ^ 2 / (n : ℝ)) := by ring
        _ ≤ (2 / X) * (‖a n‖ ^ 2 / (n : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have h1 : 1 / (n : ℝ) ≤ 1 / (X / 2) := one_div_le_one_div_of_le (by linarith) hn_ge
            have h2 : 1 / (X / 2) = 2 / X := by field_simp
            linarith
    · intro n _ hnot; dsimp only [d0]; rw [if_neg hnot]; simp
  -- (2) dsq bound
  have hdsq_L2 : ∑ n ∈ Finset.Icc 1 ⌊4 * X⌋₊, ‖dsq n‖ ^ 2 / (n : ℝ) ^ 2 ≤ 32 / (X * P) := by
    have hsub : S_sq ⊆ Finset.Icc 1 ⌊4 * X⌋₊ := by
      intro n hn
      have h1 := (Finset.mem_filter.mp hn).1
      rw [Finset.mem_Icc] at h1 ⊢
      exact ⟨le_trans (Nat.le_floor (by norm_num; linarith)) h1.1,
        le_trans h1.2 (Nat.floor_mono (by linarith))⟩
    rw [← Finset.sum_subset hsub]
    · have hterm : ∀ n ∈ S_sq, ‖dsq n‖ ^ 2 / (n : ℝ) ^ 2 ≤ 4 / X ^ 2 := by
        intro n hn
        dsimp only [dsq]; rw [if_pos hn]
        have hnI := (Finset.mem_filter.mp hn).1
        have hn_ge : X / 2 ≤ (n : ℝ) := hX_half_fl.trans (by exact_mod_cast (Finset.mem_Icc.mp hnI).1)
        have h1 : ‖a n‖ ^ 2 ≤ 1 := by nlinarith [ha1 n, norm_nonneg (a n)]
        calc ‖a n‖ ^ 2 / (n : ℝ) ^ 2 ≤ 1 / (X ^ 2 / 4) :=
              div_le_div₀ zero_le_one h1 (by positivity) (by nlinarith)
          _ = 4 / X ^ 2 := by field_simp
      have hsq_sub : S_sq ⊆ (Finset.Icc 1 ⌊4 * X⌋₊).filter (fun n => hasSqPrime n) := by
        intro n hn
        rw [Finset.mem_filter]
        exact ⟨hsub hn, (Finset.mem_filter.mp hn).2.2⟩
      have hcard1 : (S_sq.card : ℝ) ≤
          (((Finset.Icc 1 ⌊4 * X⌋₊).filter (fun n => hasSqPrime n)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsq_sub
      have hcard : (S_sq.card : ℝ) ≤ 8 * X / P :=
        hcard1.trans (card_sq_prime_div_le P Q X hP4 hX1)
      calc ∑ n ∈ S_sq, ‖dsq n‖ ^ 2 / (n : ℝ) ^ 2
          ≤ ∑ _n ∈ S_sq, (4 / X ^ 2) := Finset.sum_le_sum hterm
        _ = (S_sq.card : ℝ) * (4 / X ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (8 * X / P) * (4 / X ^ 2) := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 32 / (X * P) := by field_simp; ring
    · intro n _ hnot; dsimp only [dsq]; rw [if_neg hnot]; simp
  -- (3) ddiff bound:
  -- First, for every n ≥ 1, ‖qrCoeff n‖ ≤ 1
  have hqr_norm : ∀ n : ℕ, 1 ≤ n → ‖qrCoeff n‖ ≤ 1 := by
    intro n hn1
    dsimp only [qrCoeff]
    -- Every prime p belongs to at most one Pset v, and every p ∈ Pset v dividing n
    -- is in n.primeFactors.filter (P ≤ p ≤ Q)
    set PF : Finset ℕ := n.primeFactors.filter (fun p => P ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q)
    have hdisj : (mrI H P Q : Set ℕ).PairwiseDisjoint
        (fun v => (Pset v).filter (fun p => p ∣ n ∧ n / p ∈ Mset v)) := by
      intro v1 _ v2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Pset, Finset.mem_filter] at hp1 hp2
      have hlo1 := hp1.1.2.2.2.1
      have hhi1 := hp1.1.2.2.2.2
      have hlo2 := hp2.1.2.2.2.1
      have hhi2 := hp2.1.2.2.2.2
      have hv1 : (v1 : ℝ) < (v2 : ℝ) + 1 := by
        have := Real.exp_lt_exp.mp (lt_of_le_of_lt hlo1 hhi2)
        have := (div_lt_div_iff_of_pos_right hHpos).mp this
        linarith
      have hv2 : (v2 : ℝ) < (v1 : ℝ) + 1 := by
        have := Real.exp_lt_exp.mp (lt_of_le_of_lt hlo2 hhi1)
        have := (div_lt_div_iff_of_pos_right hHpos).mp this
        linarith
      have : v1 < v2 + 1 := by exact_mod_cast hv1
      have : v2 < v1 + 1 := by exact_mod_cast hv2
      omega
    have hUsub : (mrI H P Q).biUnion
        (fun v => (Pset v).filter (fun p => p ∣ n ∧ n / p ∈ Mset v)) ⊆ PF := by
      intro p hp
      rw [Finset.mem_biUnion] at hp
      obtain ⟨v, _, hp'⟩ := hp
      simp only [Pset, Finset.mem_filter, Finset.mem_Icc] at hp'
      obtain ⟨⟨⟨_, hpQ_fl⟩, hpr, hPp, _, _⟩, hpn, _⟩ := hp'
      have hpQ : (p : ℝ) ≤ Q := (by exact_mod_cast hpQ_fl : (p : ℝ) ≤ (⌊Q⌋₊ : ℝ)).trans
        (Nat.floor_le hQpos.le)
      simp only [PF, Finset.mem_filter, Nat.mem_primeFactors]
      exact ⟨⟨hpr, hpn, by omega⟩, hPp, hpQ⟩
    have hterm_le : ∀ p ∈ PF,
        ‖c p * b (n / p) / ((countPrimesIn P Q (n / p) : ℂ) + 1)‖ ≤ 1 / (PF.card : ℝ) := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hpr : p.Prime := (Nat.mem_primeFactors.mp hp'.1).1
      have hpn : p ∣ n := (Nat.mem_primeFactors.mp hp'.1).2.1
      have hcard_le : PF.card ≤ countPrimesIn P Q (n / p) + 1 := by
        rw [countPrimesIn_eq_card_filter]
        have hsub_pf : PF ⊆ insert p ((n / p).primeFactors.filter (fun q : ℕ => P ≤ (q : ℝ) ∧ (q : ℝ) ≤ Q)) := by
          intro q hq
          by_cases hqp : q = p
          · subst hqp; exact Finset.mem_insert_self _ _
          · apply Finset.mem_insert_of_mem
            simp only [PF, Finset.mem_filter, Nat.mem_primeFactors] at hq ⊢
            obtain ⟨⟨hqr, hqn, _⟩, hPq, hqQ⟩ := hq
            have hdiv : q ∣ n / p := by
              have hmul_eq : p * (n / p) = n := Nat.mul_div_cancel' hpn
              rw [← hmul_eq] at hqn
              rcases (Nat.Prime.dvd_mul hqr).mp hqn with h | h
              · exact absurd ((Nat.prime_dvd_prime_iff_eq hqr hpr).mp h) hqp
              · exact h
            have hnp_ne : n / p ≠ 0 := by
              intro hz
              have hmul_eq : p * (n / p) = n := Nat.mul_div_cancel' hpn
              rw [hz, mul_zero] at hmul_eq; omega
            exact ⟨⟨hqr, hdiv, hnp_ne⟩, hPq, hqQ⟩
        exact (Finset.card_le_card hsub_pf).trans (Finset.card_insert_le _ _)
      have hPF_pos : 0 < (PF.card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨p, hp⟩
      rw [norm_div, norm_mul]
      have hnum : ‖c p‖ * ‖b (n / p)‖ ≤ 1 := by
        calc ‖c p‖ * ‖b (n / p)‖ ≤ 1 * 1 :=
              mul_le_mul (hc1 p) (hb1 (n / p)) (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have hden : ‖(countPrimesIn P Q (n / p) : ℂ) + 1‖ = (countPrimesIn P Q (n / p) : ℝ) + 1 := by
        have hcast : ((countPrimesIn P Q (n / p) : ℂ) + 1) =
            (((countPrimesIn P Q (n / p) : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
        rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [hden]
      have hden_ge : (PF.card : ℝ) ≤ (countPrimesIn P Q (n / p) : ℝ) + 1 := by
        exact_mod_cast hcard_le
      exact div_le_div₀ zero_le_one hnum hPF_pos hden_ge
    calc ‖∑ v ∈ mrI H P Q, ∑ p ∈ (Pset v).filter (fun p => p ∣ n ∧ n / p ∈ Mset v),
            c p * b (n / p) / ((countPrimesIn P Q (n / p) : ℂ) + 1)‖
        = ‖∑ p ∈ (mrI H P Q).biUnion
            (fun v => (Pset v).filter (fun p => p ∣ n ∧ n / p ∈ Mset v)),
            c p * b (n / p) / ((countPrimesIn P Q (n / p) : ℂ) + 1)‖ := by
          rw [Finset.sum_biUnion hdisj]
      _ ≤ ∑ p ∈ (mrI H P Q).biUnion
            (fun v => (Pset v).filter (fun p => p ∣ n ∧ n / p ∈ Mset v)),
            ‖c p * b (n / p) / ((countPrimesIn P Q (n / p) : ℂ) + 1)‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ PF, ‖c p * b (n / p) / ((countPrimesIn P Q (n / p) : ℂ) + 1)‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hUsub fun _ _ _ => norm_nonneg _
      _ ≤ ∑ _p ∈ PF, (1 / (PF.card : ℝ)) := Finset.sum_le_sum hterm_le
      _ ≤ 1 := by
          rw [Finset.sum_const, nsmul_eq_mul]
          by_cases hPF0 : PF.card = 0
          · simp [hPF0]
          · have hpos : (PF.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hPF0
            field_simp [hpos]
  -- Second, for n ∈ S_good with X + 2*X/H < n and n ≤ ⌊2*X⌋₊, ddiff n = 0!
  have hddiff_zero_interior : ∀ n ∈ S_good, X + 2 * X / H < (n : ℝ) → ddiff n = 0 := by
    intro n hn hgt
    have hn_main : n ∈ S_main := (Finset.mem_filter.mp hn).1
    have hnot0 : ¬ noPrimeFactorIn P Q n := (Finset.mem_filter.mp hn).2.1
    have hnotsq : ¬ hasSqPrime n := (Finset.mem_filter.mp hn).2.2
    have hn1 : 1 ≤ n := le_trans (Nat.le_floor (by norm_num; linarith)) (Finset.mem_Icc.mp hn_main).1
    set PF : Finset ℕ := n.primeFactors.filter (fun p => P ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q)
    have hPF_pos : 0 < PF.card := by
      apply Finset.card_pos.mpr
      unfold noPrimeFactorIn at hnot0
      push_neg at hnot0
      obtain ⟨p, hpr, hPp, hpQ, hpn⟩ := hnot0
      exact ⟨p, Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr, hpn, by omega⟩, hPp, hpQ⟩⟩
    -- Every p ∈ PF belongs to a unique v ∈ mrI H P Q, and n / p ∈ Mset v!
    have hbiU_eq : (mrI H P Q).biUnion
        (fun v => (Pset v).filter (fun p => p ∣ n ∧ n / p ∈ Mset v)) = PF := by
      apply Finset.Subset.antisymm
      · intro p hp
        rw [Finset.mem_biUnion] at hp
        obtain ⟨v, _, hp'⟩ := hp
        simp only [Pset, Finset.mem_filter, Finset.mem_Icc] at hp'
        obtain ⟨⟨⟨_, hpQ_fl⟩, hpr, hPp, _, _⟩, hpn, _⟩ := hp'
        have hpQ : (p : ℝ) ≤ Q := (by exact_mod_cast hpQ_fl : (p : ℝ) ≤ (⌊Q⌋₊ : ℝ)).trans
          (Nat.floor_le hQpos.le)
        exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr, hpn, by omega⟩, hPp, hpQ⟩
      · intro p hp
        simp only [PF, Finset.mem_filter, Nat.mem_primeFactors] at hp
        obtain ⟨⟨hpr, hpn, _⟩, hPp, hpQ⟩ := hp
        set v : ℕ := ⌊H * Real.log (p : ℝ)⌋₊
        have hv_mem : v ∈ mrI H P Q := by
          unfold mrI; rw [Finset.mem_Icc]
          exact ⟨Nat.floor_mono (mul_le_mul_of_nonneg_left (Real.log_le_log hPpos hPp) hHpos.le),
            Nat.floor_mono (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hpQ) hHpos.le)⟩
        have hv_lo : Real.exp ((v : ℝ) / H) ≤ (p : ℝ) := by
          have h1 : (v : ℝ) ≤ H * Real.log (p : ℝ) :=
            Nat.floor_le (mul_nonneg hHpos.le (Real.log_nonneg (by linarith)))
          have h2 : (v : ℝ) / H ≤ Real.log (p : ℝ) := (div_le_iff₀ hHpos).mpr (by linarith)
          calc Real.exp ((v : ℝ) / H) ≤ Real.exp (Real.log (p : ℝ)) := Real.exp_le_exp.mpr h2
            _ = (p : ℝ) := Real.exp_log (by linarith)
        have hv_hi : (p : ℝ) < Real.exp (((v : ℝ) + 1) / H) := by
          have h1 : H * Real.log (p : ℝ) < (v : ℝ) + 1 := Nat.lt_floor_add_one _
          have h2 : Real.log (p : ℝ) < ((v : ℝ) + 1) / H := (lt_div_iff₀ hHpos).mpr (by linarith)
          calc (p : ℝ) = Real.exp (Real.log (p : ℝ)) := (Real.exp_log (by linarith)).symm
            _ < Real.exp (((v : ℝ) + 1) / H) := Real.exp_lt_exp.mpr h2
        have hnp_M : n / p ∈ Mset v := by
          simp only [Mset, Finset.mem_Icc]
          have hnp_real : ((n / p : ℕ) : ℝ) = (n : ℝ) / (p : ℝ) :=
            Nat.cast_div hpn (Nat.cast_ne_zero.mpr hpr.ne_zero)
          constructor
          · apply Nat.floor_le_of_le
            rw [hnp_real, le_div_iff₀ (by linarith : (0 : ℝ) < (p : ℝ))]
            have h1H_le : 1 / H ≤ 1 / 2 := by rw [one_div_le_one_div hHpos (by norm_num)]; linarith
            have hexp1H : Real.exp (1 / H) ≤ 1 + 2 / H := by
              have h1 := exp_sub_one_le_two_mul (by positivity : (0 : ℝ) ≤ 1 / H) h1H_le
              have h2 : 2 * (1 / H) = 2 / H := by ring
              linarith
            have hprod : X * Real.exp (-((v : ℝ) / H)) * (p : ℝ) ≤ X + 2 * X / H := by
              have h1 : X * Real.exp (-((v : ℝ) / H)) * (p : ℝ) ≤
                  X * Real.exp (-((v : ℝ) / H)) * Real.exp (((v : ℝ) + 1) / H) :=
                mul_le_mul_of_nonneg_left hv_hi.le (by positivity)
              have h2 : X * Real.exp (-((v : ℝ) / H)) * Real.exp (((v : ℝ) + 1) / H) =
                  X * Real.exp (1 / H) := by
                rw [mul_assoc, ← Real.exp_add]; congr 2; ring
              have h3 : X * Real.exp (1 / H) ≤ X * (1 + 2 / H) :=
                mul_le_mul_of_nonneg_left hexp1H hXpos.le
              have h4 : X * (1 + 2 / H) = X + 2 * X / H := by ring
              linarith
            linarith
          · apply Nat.le_floor
            rw [hnp_real, div_le_iff₀ (by linarith : (0 : ℝ) < (p : ℝ))]
            have hn_le : (n : ℝ) ≤ 2 * X :=
              (by exact_mod_cast (Finset.mem_Icc.mp hn_main).2 : (n : ℝ) ≤ (⌊2 * X⌋₊ : ℝ)).trans
                (Nat.floor_le (by linarith))
            have h1 : 2 * X = 2 * X * Real.exp (-((v : ℝ) / H)) * Real.exp ((v : ℝ) / H) := by
              rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
            calc (n : ℝ) ≤ 2 * X := hn_le
              _ = 2 * X * Real.exp (-((v : ℝ) / H)) * Real.exp ((v : ℝ) / H) := h1
              _ ≤ 2 * X * Real.exp (-((v : ℝ) / H)) * (p : ℝ) :=
                mul_le_mul_of_nonneg_left hv_lo (by positivity)
        rw [Finset.mem_biUnion]
        refine ⟨v, hv_mem, Finset.mem_filter.mpr ⟨?_, hpn, hnp_M⟩⟩
        simp only [Pset, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hpr.two_le, Nat.le_floor hpQ⟩, hpr, hPp, hv_lo, hv_hi⟩
    have hdisj : (mrI H P Q : Set ℕ).PairwiseDisjoint
        (fun v => (Pset v).filter (fun p => p ∣ n ∧ n / p ∈ Mset v)) := by
      intro v1 _ v2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Pset, Finset.mem_filter] at hp1 hp2
      have hv1 : (v1 : ℝ) < (v2 : ℝ) + 1 := by
        have := Real.exp_lt_exp.mp (lt_of_le_of_lt hp1.1.2.2.2.1 hp2.1.2.2.2.2)
        have := (div_lt_div_iff_of_pos_right hHpos).mp this; linarith
      have hv2 : (v2 : ℝ) < (v1 : ℝ) + 1 := by
        have := Real.exp_lt_exp.mp (lt_of_le_of_lt hp2.1.2.2.2.1 hp1.1.2.2.2.2)
        have := (div_lt_div_iff_of_pos_right hHpos).mp this; linarith
      have : v1 < v2 + 1 := by exact_mod_cast hv1
      have : v2 < v1 + 1 := by exact_mod_cast hv2
      omega
    have hqr_eq_a : qrCoeff n = a n := by
      dsimp only [qrCoeff]
      rw [← Finset.sum_biUnion hdisj, hbiU_eq]
      have hterm : ∀ p ∈ PF,
          c p * b (n / p) / ((countPrimesIn P Q (n / p) : ℂ) + 1) = a n / (PF.card : ℂ) := by
        intro p hp
        simp only [PF, Finset.mem_filter, Nat.mem_primeFactors] at hp
        obtain ⟨⟨hpr, hpn, _⟩, hPp, hpQ⟩ := hp
        have hnot_p_np : ¬ p ∣ n / p := by
          intro hdvd
          apply hnotsq
          refine ⟨p, hpr, hPp, hpQ, ?_⟩
          have h1 : p * p ∣ p * (n / p) := mul_dvd_mul_left p hdvd
          rwa [Nat.mul_div_cancel' hpn, ← sq] at h1
        have ha_eq : c p * b (n / p) = a n := by
          have := hmul (n / p) p hpr hPp hpQ hnot_p_np
          rw [Nat.div_mul_cancel hpn] at this
          rw [mul_comm, ← this]
        have hcnt : countPrimesIn P Q (n / p) + 1 = PF.card := by
          rw [countPrimesIn_eq_card_filter]
          have hnotmem : p ∉ (n / p).primeFactors.filter (fun q : ℕ => P ≤ (q : ℝ) ∧ (q : ℝ) ≤ Q) := by
            simp only [Finset.mem_filter, Nat.mem_primeFactors]
            intro h; exact hnot_p_np h.1.2.1
          have hEq : PF = insert p ((n / p).primeFactors.filter (fun q : ℕ => P ≤ (q : ℝ) ∧ (q : ℝ) ≤ Q)) := by
            ext q
            simp only [PF, Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_insert]
            constructor
            · rintro ⟨⟨hqr, hqn, _⟩, hPq, hqQ⟩
              by_cases hqp : q = p
              · exact Or.inl hqp
              · refine Or.inr ⟨⟨hqr, ?_, ?_⟩, hPq, hqQ⟩
                · have hmul_eq : p * (n / p) = n := Nat.mul_div_cancel' hpn
                  rw [← hmul_eq] at hqn
                  rcases (Nat.Prime.dvd_mul hqr).mp hqn with h | h
                  · exact absurd ((Nat.prime_dvd_prime_iff_eq hqr hpr).mp h) hqp
                  · exact h
                · intro hz; have := Nat.mul_div_cancel' hpn; rw [hz, mul_zero] at this; omega
            · rintro (rfl | ⟨⟨hqr, hqnp, _⟩, hPq, hqQ⟩)
              · exact ⟨⟨hpr, hpn, by omega⟩, hPp, hpQ⟩
              · exact ⟨⟨hqr, dvd_trans hqnp (Nat.div_dvd_of_dvd hpn), by omega⟩, hPq, hqQ⟩
          rw [hEq, Finset.card_insert_of_not_mem hnotmem]
        rw [ha_eq]
        have hcast : ((countPrimesIn P Q (n / p) : ℂ) + 1) = (PF.card : ℂ) := by
          exact_mod_cast hcnt
        rw [hcast]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      have hPF_ne : (PF.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hPF_ne]
    dsimp only [ddiff]
    rw [if_pos hn, hqr_eq_a, sub_self]
  -- Support of ddiff inside Icc 1 ⌊4*X⌋₊: every nonzero n has n ≥ X/2 and falls in one of 4 small sets
  have hddiff_L2 : ∑ n ∈ Finset.Icc 1 ⌊4 * X⌋₊, ‖ddiff n‖ ^ 2 / (n : ℝ) ^ 2 ≤
      (16 / X) * (8 / P + 5 * (Q / X) + 8 / H) := by
    set B_sq : Finset ℕ := (Finset.Icc 1 ⌊4 * X⌋₊).filter (fun n => hasSqPrime n)
    set B_lo : Finset ℕ := (Finset.Icc ⌊X - Q⌋₊ ⌊X⌋₊)
    set B_mid : Finset ℕ := (Finset.Icc ⌊X⌋₊ ⌊X + 2 * X / H⌋₊)
    set B_hi : Finset ℕ := (Finset.Icc ⌊2 * X⌋₊ ⌊2 * X + 4 * X / H⌋₊)
    set B_all : Finset ℕ := B_sq ∪ B_lo ∪ B_mid ∪ B_hi
    have hsupp : ∀ n ∈ Finset.Icc 1 ⌊4 * X⌋₊, ddiff n ≠ 0 →
        n ∈ B_all ∧ X / 2 ≤ (n : ℝ) := by
      intro n hn hne
      have hqr_or_good : n ∈ S_good ∨ qrCoeff n ≠ 0 := by
        by_contra h
        push_neg at h
        apply hne
        dsimp only [ddiff]; rw [if_neg h.1, h.2, sub_zero]
      have hn_ge_half : X / 2 ≤ (n : ℝ) := by
        rcases hqr_or_good with hgd | hqr
        · exact hX_half_fl.trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hgd).1).1)
        · dsimp only [qrCoeff] at hqr
          obtain ⟨v, hv, hsum_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hqr
          obtain ⟨p, hp, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
          simp only [Finset.mem_filter] at hp
          have hr := hMset_range v hv p hp.1 (n / p) hp.2.2
          have hmul_eq : (n / p) * p = n := Nat.div_mul_cancel hp.2.1
          rw [← hmul_eq, Nat.cast_mul]; exact hr.2.1
      refine ⟨?_, hn_ge_half⟩
      by_cases hsq : hasSqPrime n
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hn, hsq⟩)))
      by_cases hgd : n ∈ S_good
      · -- Must have (n : ℝ) ≤ X + 2 * X / H
        have hle : (n : ℝ) ≤ X + 2 * X / H := by
          by_contra hgt; push_neg at hgt
          exact hne (hddiff_zero_interior n hgd hgt)
        have hmem_mid : n ∈ B_mid := by
          rw [Finset.mem_Icc]
          exact ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hgd).1).1, Nat.le_floor hle⟩
        exact Finset.mem_union_left _ (Finset.mem_union_right _ hmem_mid)
      · -- Not in S_good and not hasSqPrime, so qrCoeff n ≠ 0
        have hqr : qrCoeff n ≠ 0 := by
          intro hz; apply hne; dsimp only [ddiff]; rw [if_neg hgd, hz, sub_zero]
        dsimp only [qrCoeff] at hqr
        obtain ⟨v, hv, hsum_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hqr
        obtain ⟨p, hp, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
        simp only [Finset.mem_filter] at hp
        have hr := hMset_range v hv p hp.1 (n / p) hp.2.2
        have hmul_eq : (n / p) * p = n := Nat.div_mul_cancel hp.2.1
        have hn_lo : X - Q ≤ (n : ℝ) := by rw [← hmul_eq, Nat.cast_mul]; exact hr.2.2.2.1
        have hn_hi : (n : ℝ) ≤ 2 * X + 4 * X / H := by
          rw [← hmul_eq, Nat.cast_mul]; exact hr.2.2.2.2
        -- Also n has a prime factor p ∈ [P, Q], so ¬ noPrimeFactorIn P Q n
        have hnot0 : ¬ noPrimeFactorIn P Q n := by
          intro h0
          simp only [Pset, Finset.mem_filter, Finset.mem_Icc] at hp
          have hpQ : (p : ℝ) ≤ Q := (by exact_mod_cast hp.1.1.2 : (p : ℝ) ≤ (⌊Q⌋₊ : ℝ)).trans
            (Nat.floor_le hQpos.le)
          exact h0 p hp.1.2.1 hp.1.2.2.1 hpQ hp.2.1
        -- Since n ∉ S_good, ¬ noPrimeFactorIn, ¬ hasSqPrime, we must have n ∉ S_main!
        have hnot_main : n ∉ S_main := by
          intro hm; exact hgd (Finset.mem_filter.mpr ⟨hm, hnot0, hsq⟩)
        rw [Finset.mem_Icc] at hnot_main
        by_cases hlt : n < ⌊X⌋₊
        · have hmem_lo : n ∈ B_lo := by
            rw [Finset.mem_Icc]
            exact ⟨Nat.floor_le_of_le hn_lo, by omega⟩
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hmem_lo))
        · have hgt2 : ⌊2 * X⌋₊ < n := by omega
          have hmem_hi : n ∈ B_hi := by
            rw [Finset.mem_Icc]
            exact ⟨by omega, Nat.le_floor hn_hi⟩
          exact Finset.mem_union_right _ hmem_hi
    -- Bound each term on support by 16 / X^2 (since ‖ddiff n‖ ≤ 2 and n ≥ X/2)
    have hterm_all : ∀ n ∈ Finset.Icc 1 ⌊4 * X⌋₊,
        ‖ddiff n‖ ^ 2 / (n : ℝ) ^ 2 ≤ if n ∈ B_all then 16 / X ^ 2 else 0 := by
      intro n hn
      rcases eq_or_ne (ddiff n) 0 with hne | hne
      · rw [hne, norm_zero, zero_pow two_ne_zero, zero_div]
        split_ifs <;> positivity
      · obtain ⟨hmem, hge⟩ := hsupp n hn hne
        rw [if_pos hmem]
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have hnorm2 : ‖ddiff n‖ ≤ 2 := by
          dsimp only [ddiff]
          calc ‖(if n ∈ S_good then a n else 0) - qrCoeff n‖
              ≤ ‖if n ∈ S_good then a n else 0‖ + ‖qrCoeff n‖ := norm_sub_le _ _
            _ ≤ 1 + 1 := by
                have h1 : ‖if n ∈ S_good then a n else 0‖ ≤ 1 := by
                  split_ifs; exact ha1 n; simp
                linarith [hqr_norm n hn1]
            _ = 2 := by norm_num
        have hsq4' : ‖ddiff n‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (ddiff n)]
        calc ‖ddiff n‖ ^ 2 / (n : ℝ) ^ 2 ≤ 4 / (X ^ 2 / 4) :=
              div_le_div₀ (by norm_num) hsq4' (by positivity) (by nlinarith)
          _ = 16 / X ^ 2 := by field_simp; norm_num
    -- Bound B_all.card
    have hcard_sq : (B_sq.card : ℝ) ≤ 8 * X / P := card_sq_prime_div_le P Q X hP4 hX1
    have hcard_lo : (B_lo.card : ℝ) ≤ Q + 2 := by
      dsimp only [B_lo]; rw [Nat.card_Icc]
      have hle : ⌊X - Q⌋₊ ≤ ⌊X⌋₊ := Nat.floor_mono (by linarith)
      have hcast : ((⌊X⌋₊ + 1 - ⌊X - Q⌋₊ : ℕ) : ℝ) = (⌊X⌋₊ : ℝ) + 1 - (⌊X - Q⌋₊ : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      rw [hcast]
      have h1 : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le hXpos.le
      have h2 : X - Q - 1 < (⌊X - Q⌋₊ : ℝ) := by have := Nat.lt_floor_add_one (X - Q); linarith
      linarith
    have hcard_mid : (B_mid.card : ℝ) ≤ 2 * X / H + 2 := by
      dsimp only [B_mid]; rw [Nat.card_Icc]
      have hle : ⌊X⌋₊ ≤ ⌊X + 2 * X / H⌋₊ := Nat.floor_mono (by linarith [show 0 ≤ 2 * X / H by positivity])
      have hcast : ((⌊X + 2 * X / H⌋₊ + 1 - ⌊X⌋₊ : ℕ) : ℝ) =
          (⌊X + 2 * X / H⌋₊ : ℝ) + 1 - (⌊X⌋₊ : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      rw [hcast]
      have h1 : (⌊X + 2 * X / H⌋₊ : ℝ) ≤ X + 2 * X / H := Nat.floor_le (by positivity)
      have h2 : X - 1 < (⌊X⌋₊ : ℝ) := by have := Nat.lt_floor_add_one X; linarith
      linarith
    have hcard_hi : (B_hi.card : ℝ) ≤ 4 * X / H + 2 := by
      dsimp only [B_hi]; rw [Nat.card_Icc]
      have hle : ⌊2 * X⌋₊ ≤ ⌊2 * X + 4 * X / H⌋₊ := Nat.floor_mono (by linarith [show 0 ≤ 4 * X / H by positivity])
      have hcast : ((⌊2 * X + 4 * X / H⌋₊ + 1 - ⌊2 * X⌋₊ : ℕ) : ℝ) =
          (⌊2 * X + 4 * X / H⌋₊ : ℝ) + 1 - (⌊2 * X⌋₊ : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      rw [hcast]
      have h1 : (⌊2 * X + 4 * X / H⌋₊ : ℝ) ≤ 2 * X + 4 * X / H := Nat.floor_le (by positivity)
      have h2 : 2 * X - 1 < (⌊2 * X⌋₊ : ℝ) := by have := Nat.lt_floor_add_one (2 * X); linarith
      linarith
    have hcard_all : (B_all.card : ℝ) ≤ 8 * X / P + 5 * Q + 8 * X / H := by
      have hu1 : B_all.card ≤ B_sq.card + B_lo.card + B_mid.card + B_hi.card := by
        dsimp only [B_all]
        have h1 := Finset.card_union_le (B_sq ∪ B_lo ∪ B_mid) B_hi
        have h2 := Finset.card_union_le (B_sq ∪ B_lo) B_mid
        have h3 := Finset.card_union_le B_sq B_lo
        omega
      have huR : (B_all.card : ℝ) ≤
          (B_sq.card : ℝ) + (B_lo.card : ℝ) + (B_mid.card : ℝ) + (B_hi.card : ℝ) := by
        exact_mod_cast hu1
      have h6_le_4Q : (6 : ℝ) ≤ 4 * Q := by linarith
      have h8H : 2 * X / H + 4 * X / H ≤ 8 * X / H := by
        have h0 : 0 ≤ 2 * X / H := by positivity
        have hEq : 8 * X / H - (2 * X / H + 4 * X / H) = 2 * X / H := by ring
        linarith
      linarith
    calc ∑ n ∈ Finset.Icc 1 ⌊4 * X⌋₊, ‖ddiff n‖ ^ 2 / (n : ℝ) ^ 2
        ≤ ∑ n ∈ Finset.Icc 1 ⌊4 * X⌋₊, (if n ∈ B_all then 16 / X ^ 2 else 0) :=
          Finset.sum_le_sum hterm_all
      _ = (((Finset.Icc 1 ⌊4 * X⌋₊).filter (fun n => n ∈ B_all)).card : ℝ) * (16 / X ^ 2) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (B_all.card : ℝ) * (16 / X ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast Finset.card_le_card (fun n hn => (Finset.mem_filter.mp hn).2)
      _ ≤ (8 * X / P + 5 * Q + 8 * X / H) * (16 / X ^ 2) :=
          mul_le_mul_of_nonneg_right hcard_all (by positivity)
      _ = (16 / X) * (8 / P + 5 * (Q / X) + 8 / H) := by field_simp; ring
  -- Combine all 4 integrals over E!
  have hInt_cont : ∀ f : ℝ → ℝ, Continuous f → IntegrableOn f E volume := fun f hf =>
    (hf.continuousOn.integrableOn_Icc).mono_set hEsub
  have hInt_LHS : IntegrableOn (fun t : ℝ =>
      ‖∑ n ∈ S_main, a n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) E volume :=
    hInt_cont _ ((continuous_finset_dirPoly S_main a).norm.pow 2)
  have hInt_QR : IntegrableOn (fun t : ℝ =>
      2 * (H * Real.log (Q / P) + 1) *
        ∑ v ∈ mrI H P Q,
          ‖mrQPoly c P Q (v : ℝ) H ((1 : ℂ) + (t : ℂ) * Complex.I) *
            mrRPoly b P Q (v : ℝ) H X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) E volume := by
    apply hInt_cont
    refine continuous_const.mul (continuous_finset_sum _ fun v _ => ?_)
    exact ((continuous_mrQPoly c P Q (v : ℝ) H).mul
      (continuous_mrRPoly b P Q (v : ℝ) H X)).norm.pow 2
  have hInt_d0 : IntegrableOn (fun t : ℝ =>
      ‖∑ n ∈ Finset.Icc 1 ⌊4 * X⌋₊, d0 n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) E volume :=
    hInt_cont _ ((continuous_finset_dirPoly _ d0).norm.pow 2)
  have hInt_dsq : IntegrableOn (fun t : ℝ =>
      ‖∑ n ∈ Finset.Icc 1 ⌊4 * X⌋₊, dsq n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) E volume :=
    hInt_cont _ ((continuous_finset_dirPoly _ dsq).norm.pow 2)
  have hInt_ddiff : IntegrableOn (fun t : ℝ =>
      ‖∑ n ∈ Finset.Icc 1 ⌊4 * X⌋₊, ddiff n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) E volume :=
    hInt_cont _ ((continuous_finset_dirPoly _ ddiff).norm.pow 2)
  have hpt : ∀ t : ℝ,
      ‖∑ n ∈ S_main, a n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 ≤
        4 * (2 * (H * Real.log (Q / P) + 1) *
              ∑ v ∈ mrI H P Q,
                ‖mrQPoly c P Q (v : ℝ) H ((1 : ℂ) + (t : ℂ) * Complex.I) *
                  mrRPoly b P Q (v : ℝ) H X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 +
            ‖∑ n ∈ Finset.Icc 1 ⌊4 * X⌋₊, d0 n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 +
            ‖∑ n ∈ Finset.Icc 1 ⌊4 * X⌋₊, dsq n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 +
            ‖∑ n ∈ Finset.Icc 1 ⌊4 * X⌋₊, ddiff n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) := by
    intro t
    rw [hdecomp t]
    have h1 := hsq4
      (∑ v ∈ mrI H P Q,
        mrQPoly c P Q (v : ℝ) H ((1 : ℂ) + (t : ℂ) * Complex.I) *
          mrRPoly b P Q (v : ℝ) H X ((1 : ℂ) + (t : ℂ) * Complex.I))
      (∑ n ∈ Finset.Icc 1 ⌊4 * X⌋₊, d0 n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I))
      (∑ n ∈ Finset.Icc 1 ⌊4 * X⌋₊, dsq n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I))
      (∑ n ∈ Finset.Icc 1 ⌊4 * X⌋₊, ddiff n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I))
    linarith [hCS_QR t]
  have hint_mono :
      (∫ t in E, ‖∑ n ∈ S_main, a n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) ≤
        4 * ((2 * (H * Real.log (Q / P) + 1) *
              ∑ v ∈ mrI H P Q,
                ∫ t in E,
                  ‖mrQPoly c P Q (v : ℝ) H ((1 : ℂ) + (t : ℂ) * Complex.I) *
                    mrRPoly b P Q (v : ℝ) H X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) +
            (∫ t in E, ‖∑ n ∈ Finset.Icc 1 ⌊4 * X⌋₊,
                d0 n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) +
            (∫ t in E, ‖∑ n ∈ Finset.Icc 1 ⌊4 * X⌋₊,
                dsq n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) +
            (∫ t in E, ‖∑ n ∈ Finset.Icc 1 ⌊4 * X⌋₊,
                ddiff n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2)) := by
    have hInt12 : IntegrableOn (fun t : ℝ =>
        2 * (H * Real.log (Q / P) + 1) *
          ∑ v ∈ mrI H P Q,
            ‖mrQPoly c P Q (v : ℝ) H ((1 : ℂ) + (t : ℂ) * Complex.I) *
              mrRPoly b P Q (v : ℝ) H X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 +
        ‖∑ n ∈ Finset.Icc 1 ⌊4 * X⌋₊, d0 n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) E volume :=
      hInt_QR.add hInt_d0
    have hInt123 : IntegrableOn (fun t : ℝ =>
        2 * (H * Real.log (Q / P) + 1) *
          ∑ v ∈ mrI H P Q,
            ‖mrQPoly c P Q (v : ℝ) H ((1 : ℂ) + (t : ℂ) * Complex.I) *
              mrRPoly b P Q (v : ℝ) H X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 +
        ‖∑ n ∈ Finset.Icc 1 ⌊4 * X⌋₊, d0 n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 +
        ‖∑ n ∈ Finset.Icc 1 ⌊4 * X⌋₊, dsq n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) E volume :=
      hInt12.add hInt_dsq
    have h1 := MeasureTheory.setIntegral_mono_on hInt_LHS
      ((hInt123.add hInt_ddiff).const_mul 4)
      hEm (fun t _ => hpt t)
    rw [MeasureTheory.integral_mul_left] at h1
    simp only [Pi.add_apply] at h1
    rw [MeasureTheory.integral_add hInt123 hInt_ddiff,
        MeasureTheory.integral_add hInt12 hInt_dsq,
        MeasureTheory.integral_add hInt_QR hInt_d0,
        MeasureTheory.integral_mul_left,
        MeasureTheory.integral_finset_sum] at h1
    · exact h1
    · intro v _
      exact hInt_cont _ (((continuous_mrQPoly c P Q (v : ℝ) H).mul
        (continuous_mrRPoly b P Q (v : ℝ) H X)).norm.pow 2)
  have hT4X : T + (⌊4 * X⌋₊ : ℝ) ≤ 4 * (T + X) := by
    have : (⌊4 * X⌋₊ : ℝ) ≤ 4 * X := Nat.floor_le (by linarith)
    linarith
  have hI0 : (∫ t in E, ‖∑ n ∈ Finset.Icc 1 ⌊4 * X⌋₊,
      d0 n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) ≤
      8 * Cm * ((T + X) / X) * mrNoIntervalPrimeSum a P Q X := by
    have h1 := hE_le_T d0 ⌊4 * X⌋₊ hN4_ge1
    have h2 : Cm * (T + (⌊4 * X⌋₊ : ℝ)) ≤ Cm * (4 * (T + X)) :=
      mul_le_mul_of_nonneg_left hT4X hCm_pos.le
    calc _ ≤ Cm * (4 * (T + X)) * ((2 / X) * mrNoIntervalPrimeSum a P Q X) :=
          h1.trans (mul_le_mul h2 hd0_L2 (Finset.sum_nonneg fun _ _ => by positivity) (by positivity))
      _ = 8 * Cm * ((T + X) / X) * mrNoIntervalPrimeSum a P Q X := by ring
  have hIsq : (∫ t in E, ‖∑ n ∈ Finset.Icc 1 ⌊4 * X⌋₊,
      dsq n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) ≤
      128 * Cm * ((T + X) / X) * (1 / P) := by
    have h1 := hE_le_T dsq ⌊4 * X⌋₊ hN4_ge1
    have h2 : Cm * (T + (⌊4 * X⌋₊ : ℝ)) ≤ Cm * (4 * (T + X)) :=
      mul_le_mul_of_nonneg_left hT4X hCm_pos.le
    calc _ ≤ Cm * (4 * (T + X)) * (32 / (X * P)) :=
          h1.trans (mul_le_mul h2 hdsq_L2 (Finset.sum_nonneg fun _ _ => by positivity) (by positivity))
      _ = 128 * Cm * ((T + X) / X) * (1 / P) := by field_simp; ring
  have hIdiff : (∫ t in E, ‖∑ n ∈ Finset.Icc 1 ⌊4 * X⌋₊,
      ddiff n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) ≤
      64 * Cm * ((T + X) / X) * (8 / P + 5 * (Q / X) + 8 / H) := by
    have h1 := hE_le_T ddiff ⌊4 * X⌋₊ hN4_ge1
    have h2 : Cm * (T + (⌊4 * X⌋₊ : ℝ)) ≤ Cm * (4 * (T + X)) :=
      mul_le_mul_of_nonneg_left hT4X hCm_pos.le
    calc _ ≤ Cm * (4 * (T + X)) * ((16 / X) * (8 / P + 5 * (Q / X) + 8 / H)) :=
          h1.trans (mul_le_mul h2 hddiff_L2 (Finset.sum_nonneg fun _ _ => by positivity) (by positivity))
      _ = 64 * Cm * ((T + X) / X) * (8 / P + 5 * (Q / X) + 8 / H) := by ring
  have hTX_pos : 0 ≤ (T + X) / X := by positivity
  have hsum_err :
      4 * ((∫ t in E, ‖∑ n ∈ Finset.Icc 1 ⌊4 * X⌋₊,
              d0 n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) +
           (∫ t in E, ‖∑ n ∈ Finset.Icc 1 ⌊4 * X⌋₊,
              dsq n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) +
           (∫ t in E, ‖∑ n ∈ Finset.Icc 1 ⌊4 * X⌋₊,
              ddiff n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2)) ≤
        C0 * (((T + X) / X) *
          (mrNoIntervalPrimeSum a P Q X + 1 / H + 1 / P + Q / X)) := by
    have h1 : 4 * (8 * Cm * ((T + X) / X) * mrNoIntervalPrimeSum a P Q X +
          128 * Cm * ((T + X) / X) * (1 / P) +
          64 * Cm * ((T + X) / X) * (8 / P + 5 * (Q / X) + 8 / H)) ≤
        10000 * Cm * (((T + X) / X) *
          (mrNoIntervalPrimeSum a P Q X + 1 / H + 1 / P + Q / X)) := by
      have hdiff :
          10000 * Cm * (((T + X) / X) *
            (mrNoIntervalPrimeSum a P Q X + 1 / H + 1 / P + Q / X)) -
          4 * (8 * Cm * ((T + X) / X) * mrNoIntervalPrimeSum a P Q X +
            128 * Cm * ((T + X) / X) * (1 / P) +
            64 * Cm * ((T + X) / X) * (8 / P + 5 * (Q / X) + 8 / H)) =
          Cm * ((T + X) / X) *
            (9968 * mrNoIntervalPrimeSum a P Q X + 7952 * (1 / H) +
              7440 * (1 / P) + 8720 * (Q / X)) := by ring
      have hnn : 0 ≤ Cm * ((T + X) / X) *
            (9968 * mrNoIntervalPrimeSum a P Q X + 7952 * (1 / H) +
              7440 * (1 / P) + 8720 * (Q / X)) :=
        mul_nonneg (mul_nonneg hCm_pos.le hTX_pos)
          (by linarith [herr_terms_nonneg.1, herr_terms_nonneg.2.1,
            herr_terms_nonneg.2.2.1, herr_terms_nonneg.2.2.2])
      linarith
    have h2 : 10000 * Cm * (((T + X) / X) *
          (mrNoIntervalPrimeSum a P Q X + 1 / H + 1 / P + Q / X)) ≤
        C0 * (((T + X) / X) *
          (mrNoIntervalPrimeSum a P Q X + 1 / H + 1 / P + Q / X)) :=
      mul_le_mul_of_nonneg_right hC0_ge_Cm
        (mul_nonneg hTX_pos (by linarith [herr_terms_nonneg.1, herr_terms_nonneg.2.1,
          herr_terms_nonneg.2.2.1, herr_terms_nonneg.2.2.2]))
    linarith
  have hmain_le : 8 * ((H * Real.log (Q / P) + 1) *
      ∑ v ∈ mrI H P Q,
        ∫ t in E,
          ‖mrQPoly c P Q (v : ℝ) H ((1 : ℂ) + (t : ℂ) * Complex.I) *
            mrRPoly b P Q (v : ℝ) H X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) ≤
      C0 * ((H * Real.log (Q / P) + 1) *
        ∑ v ∈ mrI H P Q,
          ∫ t in E,
            ‖mrQPoly c P Q (v : ℝ) H ((1 : ℂ) + (t : ℂ) * Complex.I) *
              mrRPoly b P Q (v : ℝ) H X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith) hmain_nonneg
  linarith

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare.Section83
