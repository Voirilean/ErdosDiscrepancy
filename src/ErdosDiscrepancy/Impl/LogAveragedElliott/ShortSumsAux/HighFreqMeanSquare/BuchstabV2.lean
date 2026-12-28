import Mathlib
import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare.Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux.MontgomeryVaughan

/-!
# Corrected Matomäki–Radziwiłł Lemma 12 (Buchstab/Ramaré decomposition)

Proves `buchstab_decomposition_v2` (card `M02D7D2`), the corrected version of MR Lemma 12
(arXiv:1501.04585v4, p. 19) with `Q ≤ X`, `H * Real.log (Q / P) + 1`, and additive error
`((T + X) / X) * (mrNoIntervalPrimeSum a P Q X + 1 / H + 1 / P + Q / X)`.
-/

noncomputable section

open scoped Classical BigOperators
open MeasureTheory
open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.Defs
open ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare

/-! ### Elementary analytic helpers -/

private def primeFactorsIn (P Q : ℝ) (n : ℕ) : Finset ℕ :=
  n.primeFactors.filter fun (p : ℕ) => P ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q

private lemma inv_nat_cpow_one_add_mul_I (n : ℕ) (hn : n ≠ 0) (t : ℝ) :
    ((n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I))⁻¹ =
      ((n : ℂ)⁻¹) * Complex.exp (((-t : ℝ) : ℂ) * (Real.log (n : ℝ) : ℂ) * Complex.I) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [Complex.cpow_def_of_ne_zero hn_ne, ← Complex.exp_neg]
  have hlog : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log hn_pos.le]
  rw [hlog]
  have hexp_eq :
      -((Real.log (n : ℝ) : ℂ) * ((1 : ℂ) + (t : ℂ) * Complex.I)) =
        -(Real.log (n : ℝ) : ℂ) + (((-t : ℝ) : ℂ) * (Real.log (n : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [hexp_eq, Complex.exp_add, Complex.exp_neg]
  have hreal : Complex.exp (Real.log (n : ℝ) : ℂ) = (n : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log hn_pos, Complex.ofReal_natCast]
  rw [hreal]

private lemma continuous_nat_cpow_div (c : ℂ) (n : ℕ) (hn : n ≠ 0) :
    Continuous fun t : ℝ => c / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I) := by
  have hEq : (fun t : ℝ => c / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)) =
      fun t : ℝ => (c * (n : ℂ)⁻¹) *
        Complex.exp (((-t : ℝ) : ℂ) * (Real.log (n : ℝ) : ℂ) * Complex.I) := by
    funext t
    rw [div_eq_mul_inv, inv_nat_cpow_one_add_mul_I n hn t, ← mul_assoc]
  rw [hEq]
  refine continuous_const.mul (Complex.continuous_exp.comp ?_)
  exact ((Complex.continuous_ofReal.comp continuous_neg).mul continuous_const).mul continuous_const

private lemma continuous_mrQPoly (c : ℕ → ℂ) (P Q v H : ℝ) :
    Continuous fun t : ℝ => mrQPoly c P Q v H ((1 : ℂ) + (t : ℂ) * Complex.I) := by
  unfold mrQPoly
  refine continuous_finset_sum _ fun p hp => ?_
  have hp0 : p ≠ 0 := by
    have hmem := (Finset.mem_filter.mp hp).1
    have h2 : 2 ≤ p := (Finset.mem_Icc.mp hmem).1
    omega
  exact continuous_nat_cpow_div (c p) p hp0

private lemma continuous_mrRPoly {P Q v H X : ℝ} (b : ℕ → ℂ) (hX : 1 ≤ X * Real.exp (-(v / H))) :
    Continuous fun t : ℝ => mrRPoly b P Q v H X ((1 : ℂ) + (t : ℂ) * Complex.I) := by
  unfold mrRPoly
  refine continuous_finset_sum _ fun m hm => ?_
  have hm0 : m ≠ 0 := by
    have h1 : 1 ≤ ⌊X * Real.exp (-(v / H))⌋₊ := Nat.le_floor (by simpa using hX)
    have hm1 : 1 ≤ m := le_trans h1 (Finset.mem_Icc.mp hm).1
    omega
  exact (continuous_nat_cpow_div (b m) m hm0).div_const _

private lemma exp_sub_one_le_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp u - 1 ≤ 2 * u := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (by linarith : 0 ≤ 1 - u) hu0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at hconv
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  nlinarith

private lemma half_le_nat_of_ge_floor {u : ℝ} {m : ℕ}
    (hm1 : 1 ≤ m) (hm_fl : ⌊u⌋₊ ≤ m) : u / 2 ≤ (m : ℝ) := by
  by_cases h2 : u < 2
  · have hm1' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    linarith
  · push_neg at h2
    have hlt : u - 1 < (⌊u⌋₊ : ℝ) := Nat.sub_one_lt_floor u
    have hm' : (⌊u⌋₊ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_fl
    linarith

private lemma sum_inv_sq_Icc_le_sub (m : ℕ) (hm : 2 ≤ m) :
    ∀ K : ℕ, m ≤ K →
      ∑ k ∈ Finset.Icc m K, (1 : ℝ) / ((k : ℝ) ^ 2) ≤
        1 / ((m : ℝ) - 1) - 1 / (K : ℝ) := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
    have hm1pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    rw [div_sub_div _ _ hm1pos.ne' hmpos.ne']
    rw [div_le_div_iff₀ (sq_pos_of_pos hmpos) (mul_pos hm1pos hmpos)]
    nlinarith
  | succ K hK ih =>
    have hmem : K + 1 ∉ Finset.Icc m K := by
      simp only [Finset.mem_Icc]
      omega
    have hIcc : Finset.Icc m (K + 1) = insert (K + 1) (Finset.Icc m K) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert hmem]
    have hKpos : (0 : ℝ) < (K : ℝ) := by
      have : 2 ≤ K := le_trans hm hK
      exact_mod_cast (by omega : 0 < K)
    have hK1pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
    have hstep : (1 : ℝ) / (((K + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (K : ℝ) - 1 / ((K + 1 : ℕ) : ℝ) := by
      rw [div_sub_div _ _ hKpos.ne' hK1pos.ne']
      rw [div_le_div_iff₀ (sq_pos_of_pos hK1pos) (mul_pos hKpos hK1pos)]
      push_cast
      nlinarith
    linarith

private lemma sum_inv_sq_Icc_le (m K : ℕ) (hm : 2 ≤ m) :
    ∑ k ∈ Finset.Icc m K, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 1 / ((m : ℝ) - 1) := by
  by_cases hK : m ≤ K
  · have h := sum_inv_sq_Icc_le_sub m hm K hK
    have hKpos : (0 : ℝ) ≤ 1 / (K : ℝ) := by positivity
    linarith
  · have hEmpty : Finset.Icc m K = ∅ := by
      ext x
      simp only [Finset.mem_Icc, Finset.not_mem_empty, iff_false]
      omega
    rw [hEmpty, Finset.sum_empty]
    have hm1pos : (0 : ℝ) < (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    positivity

private lemma sum_inv_sq_primes_le {P Q : ℝ} (hP : 1 ≤ P) :
    ∑ p ∈ (Finset.Icc 2 ⌊Q⌋₊).filter (fun p => Nat.Prime p ∧ P ≤ (p : ℝ)),
      (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 2 / P := by
  let m : ℕ := max 2 ⌈P⌉₊
  have hm2 : 2 ≤ m := le_max_left _ _
  have hsub :
      (Finset.Icc 2 ⌊Q⌋₊).filter (fun p => Nat.Prime p ∧ P ≤ (p : ℝ)) ⊆
        Finset.Icc m ⌊Q⌋₊ := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    refine ⟨max_le hp.1.1 (Nat.ceil_le.mpr hp.2.2), hp.1.2⟩
  have h1 :
      ∑ p ∈ (Finset.Icc 2 ⌊Q⌋₊).filter (fun p => Nat.Prime p ∧ P ≤ (p : ℝ)),
        (1 : ℝ) / ((p : ℝ) ^ 2) ≤
      ∑ k ∈ Finset.Icc m ⌊Q⌋₊, (1 : ℝ) / ((k : ℝ) ^ 2) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have h2 := sum_inv_sq_Icc_le m ⌊Q⌋₊ hm2
  have h3 : 1 / ((m : ℝ) - 1) ≤ 2 / P := by
    have hPpos : 0 < P := by linarith
    have hm1pos : (0 : ℝ) < (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      linarith
    rw [div_le_div_iff₀ hm1pos hPpos]
    by_cases hP2 : P ≤ 2
    · have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      nlinarith
    · push_neg at hP2
      have hceil : P ≤ (m : ℝ) := le_trans (Nat.le_ceil P) (by exact_mod_cast le_max_right 2 ⌈P⌉₊)
      nlinarith
  exact le_trans (le_trans h1 h2) h3

/-! ### Prime divisor counting helpers -/

private lemma countPrimesIn_eq_card_primeFactorsIn (P Q : ℝ) (n : ℕ) :
    countPrimesIn P Q n = (primeFactorsIn P Q n).card := by
  unfold countPrimesIn primeFactorsIn
  symm
  refine Finset.card_bij (fun (p : ℕ) _ => (p : ℝ)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter] at hp ⊢
    exact ⟨by simpa using hp.1, hp.2⟩
  · intro p₁ _ p₂ _ h
    exact Nat.cast_injective h
  · intro x hx
    simp only [Finset.mem_filter] at hx
    have hx1 : ∃ p ∈ n.primeFactors, (p : ℝ) = x := by
      simpa using hx.1
    rcases hx1 with ⟨p, hp, rfl⟩
    exact ⟨p, Finset.mem_filter.mpr ⟨hp, hx.2⟩, rfl⟩

private lemma countPrimesIn_div_prime {P Q : ℝ} {n p : ℕ}
    (hn : n ≠ 0) (hp : p.Prime) (hpn : p ∣ n) (hP : P ≤ (p : ℝ)) (hQ : (p : ℝ) ≤ Q) :
    countPrimesIn P Q n ≤ countPrimesIn P Q (n / p) + 1 ∧
      (¬ p ∣ (n / p) → countPrimesIn P Q n = countPrimesIn P Q (n / p) + 1) := by
  have hm_mul : (n / p) * p = n := Nat.div_mul_cancel hpn
  have hm_ne : n / p ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hm_mul
    exact hn hm_mul.symm
  have hpf : n.primeFactors = insert p (n / p).primeFactors := by
    have h1 : ((n / p) * p).primeFactors = (n / p).primeFactors ∪ {p} := by
      rw [Nat.primeFactors_mul hm_ne hp.ne_zero, hp.primeFactors]
    rw [hm_mul] at h1
    rw [h1]
    ext q
    simp [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert, or_comm]
  have hfilt : primeFactorsIn P Q n = insert p (primeFactorsIn P Q (n / p)) := by
    unfold primeFactorsIn
    rw [hpf, Finset.filter_insert, if_pos ⟨hP, hQ⟩]
  rw [countPrimesIn_eq_card_primeFactorsIn, countPrimesIn_eq_card_primeFactorsIn, hfilt]
  refine ⟨Finset.card_insert_le _ _, fun hndvd => ?_⟩
  apply Finset.card_insert_of_not_mem
  intro hmem
  have hmem' := (Finset.mem_filter.mp hmem).1
  exact hndvd (Nat.dvd_of_mem_primeFactors hmem')

/-! ### Montgomery–Vaughan on `1 + it` -/

private lemma mv_dirichlet_one_add_it {C_MV : ℝ}
    (hMV : ∀ (a : ℕ → ℂ) (N : ℕ) (T : ℝ), 1 ≤ N → 1 ≤ T →
      (∫ t in (-T)..T,
          ‖∑ n ∈ Finset.Icc 1 N, a n *
              Complex.exp ((t : ℂ) * (Real.log (n : ℝ) : ℂ) * Complex.I)‖ ^ 2) ≤
        C_MV * (T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2)
    (d : ℕ → ℂ) (N : ℕ) (T : ℝ) (hN : 1 ≤ N) (hT : 1 ≤ T) :
    (∫ t in (-T)..T,
        ‖∑ n ∈ Finset.Icc 1 N,
            d n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) ≤
      C_MV * (T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖d n‖ ^ 2 / ((n : ℝ) ^ 2) := by
  let a : ℕ → ℂ := fun n => d n * (n : ℂ)⁻¹
  have hEq : (fun t : ℝ =>
      ‖∑ n ∈ Finset.Icc 1 N,
          d n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) =
      fun t : ℝ =>
        ‖∑ n ∈ Finset.Icc 1 N,
          a n * Complex.exp (((-t : ℝ) : ℂ) * (Real.log (n : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
    funext t
    congr 2
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : n ≠ 0 := by
      have := (Finset.mem_Icc.mp hn).1
      omega
    rw [div_eq_mul_inv, inv_nat_cpow_one_add_mul_I n hn0 t, ← mul_assoc]
  rw [hEq]
  have hneg :
      (∫ t in (-T)..T,
          ‖∑ n ∈ Finset.Icc 1 N,
            a n * Complex.exp (((-t : ℝ) : ℂ) * (Real.log (n : ℝ) : ℂ) * Complex.I)‖ ^ 2) =
      ∫ t in (-T)..T,
          ‖∑ n ∈ Finset.Icc 1 N,
            a n * Complex.exp ((t : ℂ) * (Real.log (n : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
    have hcomp := intervalIntegral.integral_comp_neg (a := -T) (b := T)
      (f := fun t : ℝ =>
        ‖∑ n ∈ Finset.Icc 1 N,
          a n * Complex.exp ((t : ℂ) * (Real.log (n : ℝ) : ℂ) * Complex.I)‖ ^ 2)
    simpa only [neg_neg] using hcomp
  rw [hneg]
  have hbound := hMV a N T hN hT
  have hsum : ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 =
      ∑ n ∈ Finset.Icc 1 N, ‖d n‖ ^ 2 / ((n : ℝ) ^ 2) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [a, norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow, div_eq_mul_inv]
  rwa [hsum] at hbound

/-! ### Coefficient expansion of `∑ v ∈ mrI H P Q, Q_v * R_v` -/

private def primeBucket (P Q v H : ℝ) : Finset ℕ :=
  (Finset.Icc 2 ⌊Q⌋₊).filter (fun p => Nat.Prime p ∧ P ≤ (p : ℝ) ∧
    Real.exp (v / H) ≤ (p : ℝ) ∧ (p : ℝ) < Real.exp ((v + 1) / H))

private def allPrimesIn (P Q : ℝ) : Finset ℕ :=
  (Finset.Icc 2 ⌊Q⌋₊).filter (fun p => Nat.Prime p ∧ P ≤ (p : ℝ))

private def mRange (v H X : ℝ) : Finset ℕ :=
  Finset.Icc ⌊X * Real.exp (-(v / H))⌋₊ ⌊2 * X * Real.exp (-(v / H))⌋₊

private def vOf (H : ℝ) (p : ℕ) : ℕ :=
  ⌊H * Real.log (p : ℝ)⌋₊

private def coeffBeta (P Q H X : ℝ) (b c : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ p ∈ primeFactorsIn P Q n,
    if n / p ∈ mRange (vOf H p : ℝ) H X then
      (c p * b (n / p)) / ((countPrimesIn P Q (n / p) : ℂ) + 1)
    else 0

private lemma primeBucket_eq_filter_vOf {H P Q : ℝ} (hH : 1 ≤ H) (v : ℕ) :
    primeBucket P Q (v : ℝ) H = (allPrimesIn P Q).filter (fun p => vOf H p = v) := by
  have hHpos : 0 < H := by linarith
  ext p
  simp only [primeBucket, allPrimesIn, vOf, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hp2, hpQ⟩, hpPrime, hPp, hlo, hhi⟩
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hlog_nn : 0 ≤ H * Real.log (p : ℝ) := by
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
      exact mul_nonneg hHpos.le (Real.log_nonneg hp1)
    have h1 : (v : ℝ) ≤ H * Real.log (p : ℝ) := by
      have h := Real.log_le_log (Real.exp_pos _) hlo
      rw [Real.log_exp] at h
      have h' := (div_le_iff₀ hHpos).mp h
      linarith
    have h2 : H * Real.log (p : ℝ) < (v : ℝ) + 1 := by
      have h := Real.log_lt_log hp_pos hhi
      rw [Real.log_exp] at h
      have h' := (lt_div_iff₀ hHpos).mp h
      linarith
    refine ⟨⟨⟨hp2, hpQ⟩, hpPrime, hPp⟩, (Nat.floor_eq_iff hlog_nn).mpr ⟨h1, h2⟩⟩
  · rintro ⟨⟨⟨hp2, hpQ⟩, hpPrime, hPp⟩, hv⟩
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hlog_nn : 0 ≤ H * Real.log (p : ℝ) := by
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
      exact mul_nonneg hHpos.le (Real.log_nonneg hp1)
    have ⟨h1, h2⟩ := (Nat.floor_eq_iff hlog_nn).mp hv
    have hlo : Real.exp ((v : ℝ) / H) ≤ (p : ℝ) := by
      rw [← Real.exp_log hp_pos]
      exact Real.exp_le_exp.mpr ((div_le_iff₀ hHpos).mpr (by linarith))
    have hhi : (p : ℝ) < Real.exp (((v : ℝ) + 1) / H) := by
      rw [← Real.exp_log hp_pos]
      exact Real.exp_lt_exp.mpr ((lt_div_iff₀ hHpos).mpr (by linarith))
    exact ⟨⟨hp2, hpQ⟩, hpPrime, hPp, hlo, hhi⟩

private lemma vOf_mem_mrI {H P Q : ℝ} {p : ℕ}
    (hH : 1 ≤ H) (hP : 1 ≤ P) (hPQ : P ≤ Q) (hp : p ∈ allPrimesIn P Q) :
    vOf H p ∈ mrI H P Q := by
  simp only [allPrimesIn, Finset.mem_filter, Finset.mem_Icc] at hp
  have hPpos : 0 < P := by linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hQ_nn : 0 ≤ Q := by linarith
  have hpQ : (p : ℝ) ≤ Q := le_trans (by exact_mod_cast hp.1.2) (Nat.floor_le hQ_nn)
  have hHpos : 0 < H := by linarith
  have hlo : H * Real.log P ≤ H * Real.log (p : ℝ) :=
    mul_le_mul_of_nonneg_left (Real.log_le_log hPpos hp.2.2) hHpos.le
  have hhi : H * Real.log (p : ℝ) ≤ H * Real.log Q :=
    mul_le_mul_of_nonneg_left (Real.log_le_log hp_pos hpQ) hHpos.le
  simp only [mrI, vOf, Finset.mem_Icc]
  exact ⟨Nat.floor_mono hlo, Nat.floor_mono hhi⟩

private lemma exp_v_div_H_le_Q {H P Q : ℝ} {v : ℕ}
    (hH : 1 ≤ H) (hP : 1 ≤ P) (hPQ : P ≤ Q) (hv : v ∈ mrI H P Q) :
    Real.exp ((v : ℝ) / H) ≤ Q := by
  have hHpos : 0 < H := by linarith
  have hQpos : 0 < Q := by linarith
  have hlogQ_nn : 0 ≤ H * Real.log Q := mul_nonneg hHpos.le (Real.log_nonneg (by linarith))
  have hv_le : (v : ℝ) ≤ H * Real.log Q :=
    le_trans (by exact_mod_cast (Finset.mem_Icc.mp hv).2) (Nat.floor_le hlogQ_nn)
  rw [← Real.exp_log hQpos]
  exact Real.exp_le_exp.mpr ((div_le_iff₀ hHpos).mpr (by linarith))

private lemma mul_mem_Icc_six_X {H P Q X : ℝ} {v p m : ℕ}
    (hH : 1 ≤ H) (hP : 1 ≤ P) (hPQ : P ≤ Q) (hQX : Q ≤ X)
    (hv : v ∈ mrI H P Q) (hp : p ∈ primeBucket P Q (v : ℝ) H) (hm : m ∈ mRange (v : ℝ) H X) :
    m * p ∈ Finset.Icc 1 ⌊6 * X⌋₊ := by
  have hXpos : 0 < X := by linarith
  have hHpos : 0 < H := by linarith
  have hexp_le_Q : Real.exp ((v : ℝ) / H) ≤ Q := exp_v_div_H_le_Q hH hP hPQ hv
  have hXexp_ge1 : 1 ≤ X * Real.exp (-((v : ℝ) / H)) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, one_le_div (Real.exp_pos _)]
    exact le_trans hexp_le_Q hQX
  have hm1 : 1 ≤ m := le_trans (Nat.le_floor (by simpa using hXexp_ge1)) (Finset.mem_Icc.mp hm).1
  have hp2 : 2 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
  have hmp1 : 1 ≤ m * p := by nlinarith
  have hm_le : (m : ℝ) ≤ 2 * X * Real.exp (-((v : ℝ) / H)) :=
    le_trans (by exact_mod_cast (Finset.mem_Icc.mp hm).2)
      (Nat.floor_le (by positivity))
  have hp_lt : (p : ℝ) < Real.exp (((v : ℝ) + 1) / H) := (Finset.mem_filter.mp hp).2.2.2.2
  have hprod_le : ((m * p : ℕ) : ℝ) ≤ 6 * X := by
    push_cast
    have h1 : (m : ℝ) * (p : ℝ) ≤ (2 * X * Real.exp (-((v : ℝ) / H))) * Real.exp (((v : ℝ) + 1) / H) :=
      mul_le_mul hm_le hp_lt.le (by positivity) (by positivity)
    have h2 : Real.exp (-((v : ℝ) / H)) * Real.exp (((v : ℝ) + 1) / H) = Real.exp (1 / H) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h3 : Real.exp (1 / H) ≤ 3 := by
      have h1H : 1 / H ≤ 1 := by
        rw [div_le_one hHpos]
        exact hH
      exact le_trans (Real.exp_le_exp.mpr h1H) (lt_trans Real.exp_one_lt_d9 (by norm_num)).le
    calc
      (m : ℝ) * (p : ℝ) ≤ 2 * X * (Real.exp (-((v : ℝ) / H)) * Real.exp (((v : ℝ) + 1) / H)) := by
        linarith
      _ = 2 * X * Real.exp (1 / H) := by rw [h2]
      _ ≤ 2 * X * 3 := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 6 * X := by ring
  exact Finset.mem_Icc.mpr ⟨hmp1, Nat.le_floor hprod_le⟩

private lemma cpow_nat_mul (m p : ℕ) (s : ℂ) :
    ((m * p : ℕ) : ℂ) ^ s = (m : ℂ) ^ s * (p : ℂ) ^ s := by
  push_cast
  have hm : (m : ℂ) = ((m : ℝ) : ℂ) := by norm_cast
  have hp : (p : ℂ) = ((p : ℝ) : ℂ) := by norm_cast
  rw [hm, hp]
  exact Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg p) s

private lemma sum_mrQPoly_mul_mrRPoly_eq
    {H P Q X : ℝ} {b c : ℕ → ℂ} {t : ℝ}
    (hH : 1 ≤ H) (hP : 1 ≤ P) (hPQ : P ≤ Q) (hQX : Q ≤ X) :
    ∑ v ∈ mrI H P Q,
      mrQPoly c P Q (v : ℝ) H ((1 : ℂ) + (t : ℂ) * Complex.I) *
        mrRPoly b P Q (v : ℝ) H X ((1 : ℂ) + (t : ℂ) * Complex.I) =
    ∑ n ∈ Finset.Icc 1 ⌊6 * X⌋₊,
      coeffBeta P Q H X b c n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I) := by
  let s : ℂ := (1 : ℂ) + (t : ℂ) * Complex.I
  let N : ℕ := ⌊6 * X⌋₊
  have hLHS :
      ∑ v ∈ mrI H P Q, mrQPoly c P Q (v : ℝ) H s * mrRPoly b P Q (v : ℝ) H X s =
      ∑ v ∈ mrI H P Q, ∑ p ∈ primeBucket P Q (v : ℝ) H, ∑ m ∈ mRange (v : ℝ) H X,
        ((c p * b m) / ((countPrimesIn P Q m : ℂ) + 1)) / ((m * p : ℕ) : ℂ) ^ s := by
    refine Finset.sum_congr rfl fun v _ => ?_
    change (∑ p ∈ primeBucket P Q (v : ℝ) H, c p / (p : ℂ) ^ s) *
        (∑ m ∈ mRange (v : ℝ) H X, b m / (m : ℂ) ^ s / ((countPrimesIn P Q m : ℂ) + 1)) = _
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [cpow_nat_mul m p s]
    ring
  rw [hLHS]
  have hInsertN :
      ∑ v ∈ mrI H P Q, ∑ p ∈ primeBucket P Q (v : ℝ) H, ∑ m ∈ mRange (v : ℝ) H X,
        ((c p * b m) / ((countPrimesIn P Q m : ℂ) + 1)) / ((m * p : ℕ) : ℂ) ^ s =
      ∑ v ∈ mrI H P Q, ∑ p ∈ primeBucket P Q (v : ℝ) H, ∑ m ∈ mRange (v : ℝ) H X,
        ∑ n ∈ Finset.Icc 1 N,
          if m * p = n then
            ((c p * b m) / ((countPrimesIn P Q m : ℂ) + 1)) / (n : ℂ) ^ s
          else 0 := by
    refine Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun p hp =>
      Finset.sum_congr rfl fun m hm => ?_
    have hmem : m * p ∈ Finset.Icc 1 N := mul_mem_Icc_six_X hH hP hPQ hQX hv hp hm
    rw [Finset.sum_ite_eq (Finset.Icc 1 N) (m * p) _]
    rw [if_pos hmem]
  rw [hInsertN]
  calc
    ∑ v ∈ mrI H P Q, ∑ p ∈ primeBucket P Q (v : ℝ) H, ∑ m ∈ mRange (v : ℝ) H X,
        ∑ n ∈ Finset.Icc 1 N,
          (if m * p = n then ((c p * b m) / ((countPrimesIn P Q m : ℂ) + 1)) / (n : ℂ) ^ s else 0)
      = ∑ n ∈ Finset.Icc 1 N,
          ∑ v ∈ mrI H P Q, ∑ p ∈ primeBucket P Q (v : ℝ) H, ∑ m ∈ mRange (v : ℝ) H X,
            (if m * p = n then ((c p * b m) / ((countPrimesIn P Q m : ℂ) + 1)) / (n : ℂ) ^ s else 0) := by
          simp_rw [Finset.sum_comm (s := mRange _ H X) (t := Finset.Icc 1 N)]
          simp_rw [Finset.sum_comm (s := primeBucket P Q _ H) (t := Finset.Icc 1 N)]
          rw [Finset.sum_comm]
    _ = ∑ n ∈ Finset.Icc 1 N, coeffBeta P Q H X b c n / (n : ℂ) ^ s := by
          refine Finset.sum_congr rfl fun n hn => ?_
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          have hm_eval : ∀ v ∈ mrI H P Q, ∀ p ∈ primeBucket P Q (v : ℝ) H,
              ∑ m ∈ mRange (v : ℝ) H X,
                (if m * p = n then
                  ((c p * b m) / ((countPrimesIn P Q m : ℂ) + 1)) / (n : ℂ) ^ s
                else 0) =
              (if p ∣ n ∧ n / p ∈ mRange (v : ℝ) H X then
                ((c p * b (n / p)) / ((countPrimesIn P Q (n / p) : ℂ) + 1))
              else 0) / (n : ℂ) ^ s := by
            intro v _ p hp
            have hp0 : 0 < p := by
              have h2 : 2 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
              omega
            by_cases hdvd : p ∣ n
            · have hcond : ∀ m, (m * p = n) ↔ (m = n / p) := by
                intro m
                constructor
                · intro hmp
                  rw [← hmp, Nat.mul_div_cancel m hp0]
                · intro hmeq
                  rw [hmeq, Nat.div_mul_cancel hdvd]
              simp_rw [hcond]
              rw [Finset.sum_ite_eq' (mRange (v : ℝ) H X) (n / p)]
              by_cases hmr : n / p ∈ mRange (v : ℝ) H X
              · simp [hdvd, hmr]
              · simp [hdvd, hmr]
            · have hzero : ∀ m ∈ mRange (v : ℝ) H X, ¬ m * p = n := by
                intro m _ hmp
                exact hdvd ⟨m, by linarith⟩
              rw [Finset.sum_eq_zero (fun m hm => if_neg (hzero m hm))]
              simp [hdvd]
          have hstep1 :
              ∑ v ∈ mrI H P Q, ∑ p ∈ primeBucket P Q (v : ℝ) H, ∑ m ∈ mRange (v : ℝ) H X,
                (if m * p = n then ((c p * b m) / ((countPrimesIn P Q m : ℂ) + 1)) / (n : ℂ) ^ s else 0) =
              (∑ v ∈ mrI H P Q, ∑ p ∈ primeBucket P Q (v : ℝ) H,
                if p ∣ n ∧ n / p ∈ mRange (v : ℝ) H X then
                  (c p * b (n / p)) / ((countPrimesIn P Q (n / p) : ℂ) + 1)
                else 0) / (n : ℂ) ^ s := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun v hv => ?_
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl fun p hp => hm_eval v hv p hp
          rw [hstep1]
          congr 1
          have hstep2 :
              ∑ v ∈ mrI H P Q, ∑ p ∈ primeBucket P Q (v : ℝ) H,
                (if p ∣ n ∧ n / p ∈ mRange (v : ℝ) H X then
                  (c p * b (n / p)) / ((countPrimesIn P Q (n / p) : ℂ) + 1)
                else 0) =
              ∑ v ∈ mrI H P Q, ∑ p ∈ (allPrimesIn P Q).filter (fun p => vOf H p = v),
                (if p ∣ n ∧ n / p ∈ mRange (vOf H p : ℝ) H X then
                  (c p * b (n / p)) / ((countPrimesIn P Q (n / p) : ℂ) + 1)
                else 0) := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [primeBucket_eq_filter_vOf hH v]
            refine Finset.sum_congr rfl fun p hp => ?_
            rw [(Finset.mem_filter.mp hp).2]
          rw [hstep2]
          rw [Finset.sum_fiberwise_of_maps_to (fun p hp => vOf_mem_mrI hH hP hPQ hp)]
          unfold coeffBeta
          have hset : (allPrimesIn P Q).filter (fun p => p ∣ n) = primeFactorsIn P Q n := by
            ext p
            simp only [allPrimesIn, primeFactorsIn, Finset.mem_filter, Finset.mem_Icc,
              Nat.mem_primeFactors]
            constructor
            · rintro ⟨⟨⟨_, hpQ⟩, hpPrime, hPp⟩, hdvd⟩
              have hQ_nn : 0 ≤ Q := by linarith
              refine ⟨⟨hpPrime, hdvd, by omega⟩, hPp,
                le_trans (by exact_mod_cast hpQ) (Nat.floor_le hQ_nn)⟩
            · rintro ⟨⟨hpPrime, hdvd, _⟩, hPp, hpQ⟩
              exact ⟨⟨⟨hpPrime.two_le, Nat.le_floor hpQ⟩, hpPrime, hPp⟩, hdvd⟩
          rw [← hset, Finset.sum_filter]
          refine Finset.sum_congr rfl fun p _ => ?_
          by_cases hdvd : p ∣ n <;> simp [hdvd]

/-! ### Pointwise bound on the difference coefficient `d(n) = α(n) - β(n)` -/

private def coeffDiff (P Q H X : ℝ) (a b c : ℕ → ℂ) (n : ℕ) : ℂ :=
  (if n ∈ Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊ then a n else 0) - coeffBeta P Q H X b c n

private lemma norm_coeffBeta_le_one {P Q H X : ℝ} {b c : ℕ → ℂ} {n : ℕ}
    (hn : n ≠ 0) (hb : ∀ k, ‖b k‖ ≤ 1) (hc : ∀ k, ‖c k‖ ≤ 1) :
    ‖coeffBeta P Q H X b c n‖ ≤ 1 := by
  unfold coeffBeta
  set S := primeFactorsIn P Q n
  by_cases hS : S.card = 0
  · rw [Finset.card_eq_zero.mp hS, Finset.sum_empty, norm_zero]
    norm_num
  · have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hS
    have h1 :
        ‖∑ p ∈ S,
          if n / p ∈ mRange (vOf H p : ℝ) H X then
            (c p * b (n / p)) / ((countPrimesIn P Q (n / p) : ℂ) + 1)
          else 0‖ ≤
        ∑ p ∈ S, (1 : ℝ) / (S.card : ℝ) := by
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun p hp => ?_)
      split_ifs with hmr
      · have hp' := Finset.mem_filter.mp hp
        have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors hp'.1
        have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp'.1
        have hcnt := (countPrimesIn_div_prime hn hpPrime hpn hp'.2.1 hp'.2.2).1
        have hcnt' : (S.card : ℝ) ≤ (countPrimesIn P Q (n / p) : ℝ) + 1 := by
          rw [← countPrimesIn_eq_card_primeFactorsIn]
          exact_mod_cast hcnt
        have hdenom_norm : ‖((countPrimesIn P Q (n / p) : ℂ) + 1)‖ =
            (countPrimesIn P Q (n / p) : ℝ) + 1 := by
          have : ((countPrimesIn P Q (n / p) : ℂ) + 1) =
              (((countPrimesIn P Q (n / p) : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
          rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        rw [norm_div, norm_mul, hdenom_norm]
        have hnum : ‖c p‖ * ‖b (n / p)‖ ≤ 1 := by
          calc ‖c p‖ * ‖b (n / p)‖ ≤ 1 * 1 :=
                mul_le_mul (hc p) (hb (n / p)) (norm_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        exact le_trans (div_le_div_of_nonneg_right hnum (by positivity))
          (one_div_le_one_div_of_le hSpos hcnt')
      · rw [norm_zero]
        positivity
    refine le_trans h1 ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hSpos.ne']

private lemma coeffDiff_case_in_range {H P Q X : ℝ} {a b c : ℕ → ℂ} {n : ℕ}
    (hH : 1 ≤ H) (hX : 1 ≤ X)
    (ha : ∀ k, ‖a k‖ ≤ 1) (hb : ∀ k, ‖b k‖ ≤ 1) (hc : ∀ k, ‖c k‖ ≤ 1)
    (hmul : ∀ (m p : ℕ), p.Prime → P ≤ (p : ℝ) → (p : ℝ) ≤ Q → ¬ p ∣ m →
      a (m * p) = b m * c p)
    (hn_mem : n ∈ Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊)
    (hnot_noPrime : ¬ noPrimeFactorIn P Q n) :
    (‖coeffDiff P Q H X a b c n‖ ≤ 2) ∧
      (coeffDiff P Q H X a b c n ≠ 0 →
        (∃ p ∈ primeFactorsIn P Q n, p ^ 2 ∣ n) ∨
        n ≤ ⌊X * Real.exp (1 / H)⌋₊) := by
  have hn1 : 1 ≤ n := le_trans (Nat.le_floor (by simpa using hX)) (Finset.mem_Icc.mp hn_mem).1
  have hn0 : n ≠ 0 := by omega
  have hHpos : 0 < H := by linarith
  set S := primeFactorsIn P Q n
  have hS_ne : S.Nonempty := by
    unfold noPrimeFactorIn at hnot_noPrime
    push_neg at hnot_noPrime
    rcases hnot_noPrime with ⟨p, hp, hPp, hpQ, hdvd⟩
    exact ⟨p, Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hdvd, hn0⟩, hPp, hpQ⟩⟩
  have hSpos_nat : 0 < S.card := Finset.card_pos.mpr hS_ne
  have hSc_ne : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hSpos_nat.ne'
  have hnorm2 : ‖coeffDiff P Q H X a b c n‖ ≤ 2 := by
    unfold coeffDiff
    rw [if_pos hn_mem]
    calc
      ‖a n - coeffBeta P Q H X b c n‖ ≤ ‖a n‖ + ‖coeffBeta P Q H X b c n‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (ha n) (norm_coeffBeta_le_one hn0 hb hc)
      _ = 2 := by norm_num
  refine ⟨hnorm2, fun hne => ?_⟩
  by_contra hcontr
  push_neg at hcontr
  rcases hcontr with ⟨hno_sq, hgt_exp⟩
  apply hne
  unfold coeffDiff coeffBeta
  rw [if_pos hn_mem]
  have ha_eq : a n = ∑ _p ∈ S, a n / (S.card : ℂ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hSc_ne]
  rw [ha_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hp' := Finset.mem_filter.mp hp
  have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors hp'.1
  have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp'.1
  have hndvd : ¬ p ∣ (n / p) := by
    intro hdiv
    apply hno_sq p hp
    rcases hdiv with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hm_mul : (n / p) * p = n := Nat.div_mul_cancel hpn
    calc n = (n / p) * p := hm_mul.symm
      _ = (p * k) * p := by rw [hk]
      _ = p ^ 2 * k := by ring
  have hlog_nn : 0 ≤ H * Real.log (p : ℝ) :=
    mul_nonneg hHpos.le (Real.log_nonneg (by exact_mod_cast hpPrime.one_le))
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpPrime.pos
  have hv_le : (vOf H p : ℝ) ≤ H * Real.log (p : ℝ) := Nat.floor_le hlog_nn
  have hv_lt : H * Real.log (p : ℝ) < (vOf H p : ℝ) + 1 := Nat.lt_floor_add_one _
  have hexp_le_p : Real.exp ((vOf H p : ℝ) / H) ≤ (p : ℝ) := by
    rw [← Real.exp_log hp_pos]
    exact Real.exp_le_exp.mpr ((div_le_iff₀ hHpos).mpr (by linarith))
  have hp_lt_exp : (p : ℝ) < Real.exp (((vOf H p : ℝ) + 1) / H) := by
    rw [← Real.exp_log hp_pos]
    exact Real.exp_lt_exp.mpr ((lt_div_iff₀ hHpos).mpr (by linarith))
  have hdiv_cast : ((n / p : ℕ) : ℝ) = (n : ℝ) / (p : ℝ) := by
    rw [Nat.cast_div hpn hp_pos.ne']
  have hmr : n / p ∈ mRange (vOf H p : ℝ) H X := by
    simp only [mRange, Finset.mem_Icc]
    constructor
    · have hn_gt : X * Real.exp (1 / H) < (n : ℝ) := by
        have h1 : (⌊X * Real.exp (1 / H)⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hgt_exp
        linarith [Nat.lt_floor_add_one (X * Real.exp (1 / H))]
      have hdiv_ge : X * Real.exp (-((vOf H p : ℝ) / H)) ≤ ((n / p : ℕ) : ℝ) := by
        rw [hdiv_cast, le_div_iff₀ hp_pos]
        have hmul_exp : Real.exp (-((vOf H p : ℝ) / H)) * Real.exp (((vOf H p : ℝ) + 1) / H) =
            Real.exp (1 / H) := by
          rw [← Real.exp_add]; congr 1; ring
        calc X * Real.exp (-((vOf H p : ℝ) / H)) * (p : ℝ)
            ≤ X * Real.exp (-((vOf H p : ℝ) / H)) * Real.exp (((vOf H p : ℝ) + 1) / H) :=
              mul_le_mul_of_nonneg_left hp_lt_exp.le (by positivity)
          _ = X * (Real.exp (-((vOf H p : ℝ) / H)) * Real.exp (((vOf H p : ℝ) + 1) / H)) := by ring
          _ = X * Real.exp (1 / H) := by rw [hmul_exp]
          _ ≤ (n : ℝ) := hn_gt.le
      exact le_trans (Nat.floor_le_floor hdiv_ge) (by simp)
    · have hn_le : (n : ℝ) ≤ 2 * X :=
        le_trans (by exact_mod_cast (Finset.mem_Icc.mp hn_mem).2) (Nat.floor_le (by linarith))
      have hdiv_le : ((n / p : ℕ) : ℝ) ≤ 2 * X * Real.exp (-((vOf H p : ℝ) / H)) := by
        rw [hdiv_cast, div_le_iff₀ hp_pos]
        calc (n : ℝ) ≤ 2 * X := hn_le
          _ = 2 * X * Real.exp (-((vOf H p : ℝ) / H)) * Real.exp ((vOf H p : ℝ) / H) := by
              rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
          _ ≤ 2 * X * Real.exp (-((vOf H p : ℝ) / H)) * (p : ℝ) :=
              mul_le_mul_of_nonneg_left hexp_le_p (by positivity)
      exact Nat.le_floor hdiv_le
  rw [if_pos hmr]
  have hcnt := (countPrimesIn_div_prime hn0 hpPrime hpn hp'.2.1 hp'.2.2).2 hndvd
  have hSc : (S.card : ℂ) = (countPrimesIn P Q (n / p) : ℂ) + 1 := by
    rw [← countPrimesIn_eq_card_primeFactorsIn]
    exact_mod_cast hcnt
  have ha_mul : a n = c p * b (n / p) := by
    have hm_mul : (n / p) * p = n := Nat.div_mul_cancel hpn
    calc a n = a ((n / p) * p) := by rw [hm_mul]
      _ = b (n / p) * c p := hmul (n / p) p hpPrime hp'.2.1 hp'.2.2 hndvd
      _ = c p * b (n / p) := mul_comm _ _
  rw [hSc, ha_mul, sub_self]

private lemma coeffDiff_case_out_range {H P Q X : ℝ} {a b c : ℕ → ℂ} {n : ℕ}
    (hH : 1 ≤ H) (hP : 1 ≤ P) (hPQ : P ≤ Q) (hQX : Q ≤ X)
    (hb : ∀ k, ‖b k‖ ≤ 1) (hc : ∀ k, ‖c k‖ ≤ 1)
    (hn1 : 1 ≤ n) (hn_not : n ∉ Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊) :
    (‖coeffDiff P Q H X a b c n‖ ≤ 1) ∧
      (coeffDiff P Q H X a b c n ≠ 0 →
        (X / 2 ≤ (n : ℝ) ∧ X - Q ≤ (n : ℝ) ∧ n < ⌊X⌋₊) ∨
        (⌊2 * X⌋₊ < n ∧ n ≤ ⌊2 * X * Real.exp (1 / H)⌋₊)) := by
  have hn0 : n ≠ 0 := by omega
  have hHpos : 0 < H := by linarith
  have hXpos : 0 < X := by linarith
  have hnorm1 : ‖coeffDiff P Q H X a b c n‖ ≤ 1 := by
    unfold coeffDiff
    rw [if_neg hn_not, zero_sub, norm_neg]
    exact norm_coeffBeta_le_one hn0 hb hc
  refine ⟨hnorm1, fun hne => ?_⟩
  unfold coeffDiff coeffBeta at hne
  rw [if_neg hn_not, zero_sub, neg_ne_zero] at hne
  obtain ⟨p, hp, hp_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hmr : n / p ∈ mRange (vOf H p : ℝ) H X := by
    by_contra hnot
    exact hp_ne (if_neg hnot)
  have hp' := Finset.mem_filter.mp hp
  have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors hp'.1
  have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp'.1
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpPrime.pos
  have hlog_nn : 0 ≤ H * Real.log (p : ℝ) :=
    mul_nonneg hHpos.le (Real.log_nonneg (by exact_mod_cast hpPrime.one_le))
  have hv_le : (vOf H p : ℝ) ≤ H * Real.log (p : ℝ) := Nat.floor_le hlog_nn
  have hv_lt : H * Real.log (p : ℝ) < (vOf H p : ℝ) + 1 := Nat.lt_floor_add_one _
  have hexp_le_p : Real.exp ((vOf H p : ℝ) / H) ≤ (p : ℝ) := by
    rw [← Real.exp_log hp_pos]
    exact Real.exp_le_exp.mpr ((div_le_iff₀ hHpos).mpr (by linarith))
  have hp_lt_exp : (p : ℝ) < Real.exp (((vOf H p : ℝ) + 1) / H) := by
    rw [← Real.exp_log hp_pos]
    exact Real.exp_lt_exp.mpr ((lt_div_iff₀ hHpos).mpr (by linarith))
  have hXexp_ge1 : 1 ≤ X * Real.exp (-((vOf H p : ℝ) / H)) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, one_le_div (Real.exp_pos _)]
    exact le_trans hexp_le_p (le_trans hp'.2.2 hQX)
  have hm_ge1 : 1 ≤ n / p := le_trans (Nat.le_floor (by simpa using hXexp_ge1)) (Finset.mem_Icc.mp hmr).1
  have hm_half : X * Real.exp (-((vOf H p : ℝ) / H)) / 2 ≤ ((n / p : ℕ) : ℝ) :=
    half_le_nat_of_ge_floor hm_ge1 (Finset.mem_Icc.mp hmr).1
  have hn_eq : (n : ℝ) = ((n / p : ℕ) : ℝ) * (p : ℝ) := by
    have := Nat.div_mul_cancel hpn
    exact_mod_cast this.symm
  have hn_ge_half : X / 2 ≤ (n : ℝ) := by
    rw [hn_eq]
    calc X / 2 = (X * Real.exp (-((vOf H p : ℝ) / H)) / 2) * Real.exp ((vOf H p : ℝ) / H) := by
          rw [mul_div_right_comm, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ ((n / p : ℕ) : ℝ) * (p : ℝ) :=
          mul_le_mul hm_half hexp_le_p (Real.exp_pos _).le (by positivity)
  have hn_ge_subQ : X - Q ≤ (n : ℝ) := by
    have hm_gt : X * Real.exp (-((vOf H p : ℝ) / H)) - 1 ≤ ((n / p : ℕ) : ℝ) := by
      have h1 : X * Real.exp (-((vOf H p : ℝ) / H)) - 1 < (⌊X * Real.exp (-((vOf H p : ℝ) / H))⌋₊ : ℝ) :=
        Nat.sub_one_lt_floor _
      have h2 : (⌊X * Real.exp (-((vOf H p : ℝ) / H))⌋₊ : ℝ) ≤ ((n / p : ℕ) : ℝ) := by
        exact_mod_cast (Finset.mem_Icc.mp hmr).1
      linarith
    have hmul_p : (X * Real.exp (-((vOf H p : ℝ) / H)) - 1) * (p : ℝ) ≤ (n : ℝ) := by
      rw [hn_eq]
      exact mul_le_mul_of_nonneg_right hm_gt hp_pos.le
    have hXp : X ≤ X * Real.exp (-((vOf H p : ℝ) / H)) * (p : ℝ) := by
      calc X = X * Real.exp (-((vOf H p : ℝ) / H)) * Real.exp ((vOf H p : ℝ) / H) := by
            rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        _ ≤ X * Real.exp (-((vOf H p : ℝ) / H)) * (p : ℝ) :=
            mul_le_mul_of_nonneg_left hexp_le_p (by positivity)
    linarith [hp'.2.2]
  have hn_le_upper : n ≤ ⌊2 * X * Real.exp (1 / H)⌋₊ := by
    have hm_le : ((n / p : ℕ) : ℝ) ≤ 2 * X * Real.exp (-((vOf H p : ℝ) / H)) :=
      le_trans (by exact_mod_cast (Finset.mem_Icc.mp hmr).2) (Nat.floor_le (by positivity))
    have hn_le_real : (n : ℝ) ≤ 2 * X * Real.exp (1 / H) := by
      rw [hn_eq]
      have hmul_exp : Real.exp (-((vOf H p : ℝ) / H)) * Real.exp (((vOf H p : ℝ) + 1) / H) =
          Real.exp (1 / H) := by
        rw [← Real.exp_add]; congr 1; ring
      calc ((n / p : ℕ) : ℝ) * (p : ℝ)
          ≤ (2 * X * Real.exp (-((vOf H p : ℝ) / H))) * Real.exp (((vOf H p : ℝ) + 1) / H) :=
            mul_le_mul hm_le hp_lt_exp.le hp_pos.le (by positivity)
        _ = 2 * X * (Real.exp (-((vOf H p : ℝ) / H)) * Real.exp (((vOf H p : ℝ) + 1) / H)) := by ring
        _ = 2 * X * Real.exp (1 / H) := by rw [hmul_exp]
    exact Nat.le_floor hn_le_real
  simp only [Finset.mem_Icc, not_and_or, not_le] at hn_not
  rcases hn_not with hlt | hgt
  · exact Or.inl ⟨hn_ge_half, hn_ge_subQ, hlt⟩
  · exact Or.inr ⟨hgt, hn_le_upper⟩

/-! ### Five individual L² bounds -/

private lemma bound_S1 {P Q X : ℝ} {a : ℕ → ℂ} (hX : 1 ≤ X) :
    ∑ n ∈ Finset.Icc 1 ⌊6 * X⌋₊,
      (if n ∈ Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊ ∧ noPrimeFactorIn P Q n then
        ‖a n‖ ^ 2 / ((n : ℝ) ^ 2) else 0) ≤
    (2 / X) * mrNoIntervalPrimeSum a P Q X := by
  have hXpos : 0 < X := by linarith
  have hsub : (Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊).filter (fun n => noPrimeFactorIn P Q n) ⊆
      Finset.Icc 1 ⌊6 * X⌋₊ := by
    intro n hn
    have h1 := (Finset.mem_filter.mp hn).1
    exact Finset.mem_Icc.mpr ⟨le_trans (Nat.le_floor (by simpa using hX)) (Finset.mem_Icc.mp h1).1,
      le_trans (Finset.mem_Icc.mp h1).2 (Nat.floor_mono (by linarith))⟩
  rw [← Finset.sum_filter]
  have hfilt :
      (Finset.Icc 1 ⌊6 * X⌋₊).filter (fun n => n ∈ Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊ ∧ noPrimeFactorIn P Q n) =
        (Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊).filter (fun n => noPrimeFactorIn P Q n) := by
    ext n; simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hsub (Finset.mem_filter.mpr h), h⟩⟩
  rw [hfilt]
  calc ∑ n ∈ (Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊).filter (fun n => noPrimeFactorIn P Q n),
        ‖a n‖ ^ 2 / ((n : ℝ) ^ 2)
      ≤ ∑ n ∈ (Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊).filter (fun n => noPrimeFactorIn P Q n),
        (2 / X) * (‖a n‖ ^ 2 / (n : ℝ)) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hmem := (Finset.mem_filter.mp hn).1
        have hn1 : 1 ≤ n := le_trans (Nat.le_floor (by simpa using hX)) (Finset.mem_Icc.mp hmem).1
        have hnhalf : X / 2 ≤ (n : ℝ) := half_le_nat_of_ge_floor hn1 (Finset.mem_Icc.mp hmem).1
        have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hinv : 1 / (n : ℝ) ≤ 2 / X := by
          rw [div_le_div_iff₀ hnpos hXpos]
          linarith
        calc ‖a n‖ ^ 2 / ((n : ℝ) ^ 2)
            = (1 / (n : ℝ)) * (‖a n‖ ^ 2 / (n : ℝ)) := by ring
          _ ≤ (2 / X) * (‖a n‖ ^ 2 / (n : ℝ)) :=
              mul_le_mul_of_nonneg_right hinv (by positivity)
    _ = (2 / X) * mrNoIntervalPrimeSum a P Q X := by
        rw [← Finset.mul_sum]; rfl

private lemma bound_S2 {P Q X : ℝ} (hP : 1 ≤ P) (hX : 1 ≤ X) :
    ∑ n ∈ Finset.Icc 1 ⌊6 * X⌋₊,
      (if n ∈ Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊ ∧ ∃ p ∈ primeFactorsIn P Q n, p ^ 2 ∣ n then
        (4 : ℝ) / ((n : ℝ) ^ 2) else 0) ≤
    (64 / X) * (1 / P) := by
  have hXpos : 0 < X := by linarith
  have hPpos : 0 < P := by linarith
  let S2 := (Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊).filter (fun n => ∃ p ∈ primeFactorsIn P Q n, p ^ 2 ∣ n)
  have hsub : S2 ⊆ Finset.Icc 1 ⌊6 * X⌋₊ := by
    intro n hn
    have h1 := (Finset.mem_filter.mp hn).1
    exact Finset.mem_Icc.mpr ⟨le_trans (Nat.le_floor (by simpa using hX)) (Finset.mem_Icc.mp h1).1,
      le_trans (Finset.mem_Icc.mp h1).2 (Nat.floor_mono (by linarith))⟩
  rw [← Finset.sum_filter]
  have hfilt :
      (Finset.Icc 1 ⌊6 * X⌋₊).filter
          (fun n => n ∈ Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊ ∧ ∃ p ∈ primeFactorsIn P Q n, p ^ 2 ∣ n) = S2 := by
    ext n; simp only [S2, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hsub (Finset.mem_filter.mpr h), h⟩⟩
  rw [hfilt]
  have hterm : ∑ n ∈ S2, (4 : ℝ) / ((n : ℝ) ^ 2) ≤ (S2.card : ℝ) * (16 / X ^ 2) := by
    calc ∑ n ∈ S2, (4 : ℝ) / ((n : ℝ) ^ 2)
        ≤ ∑ _n ∈ S2, (16 : ℝ) / X ^ 2 := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hmem := (Finset.mem_filter.mp hn).1
          have hn1 : 1 ≤ n := le_trans (Nat.le_floor (by simpa using hX)) (Finset.mem_Icc.mp hmem).1
          have hnhalf : X / 2 ≤ (n : ℝ) := half_le_nat_of_ge_floor hn1 (Finset.mem_Icc.mp hmem).1
          have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          have hsq : X ^ 2 / 4 ≤ (n : ℝ) ^ 2 := by nlinarith
          rw [div_le_div_iff₀ (sq_pos_of_pos hnpos) (sq_pos_of_pos hXpos)]
          linarith
      _ = (S2.card : ℝ) * (16 / X ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hS2_sub : S2 ⊆ (allPrimesIn P Q).biUnion
      (fun p => (Finset.Icc 1 ⌊2 * X⌋₊).filter (fun n => p ^ 2 ∣ n)) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hIcc, p, hp, hdvd⟩
    have hp' := Finset.mem_filter.mp hp
    have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors hp'.1
    have hn1 : 1 ≤ n := le_trans (Nat.le_floor (by simpa using hX)) (Finset.mem_Icc.mp hIcc).1
    refine Finset.mem_biUnion.mpr ⟨p, ?_, ?_⟩
    · simp only [allPrimesIn, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hpPrime.two_le, Nat.le_floor hp'.2.2⟩, hpPrime, hp'.2.1⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, (Finset.mem_Icc.mp hIcc).2⟩, hdvd⟩
  have hcard_p : ∀ p ∈ allPrimesIn P Q,
      (((Finset.Icc 1 ⌊2 * X⌋₊).filter (fun n => p ^ 2 ∣ n)).card : ℝ) ≤
        2 * X / ((p : ℝ) ^ 2) := by
    intro p hp
    have hpPrime : p.Prime := (Finset.mem_filter.mp hp).2.1
    have hp2_pos : 0 < p ^ 2 := pow_pos hpPrime.pos 2
    have hbij : ((Finset.Icc 1 ⌊2 * X⌋₊).filter (fun n => p ^ 2 ∣ n)).card ≤
        ⌊2 * X⌋₊ / (p ^ 2) := by
      have hsub_img :
          (Finset.Icc 1 ⌊2 * X⌋₊).filter (fun n => p ^ 2 ∣ n) ⊆
            (Finset.Icc 1 (⌊2 * X⌋₊ / (p ^ 2))).image (fun k => k * p ^ 2) := by
        intro n hn
        rcases Finset.mem_filter.mp hn with ⟨hIcc, k, hk⟩
        refine Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, by linarith⟩
        · by_contra hk0
          have hk_eq : k = 0 := by omega
          have hn1 := (Finset.mem_Icc.mp hIcc).1
          rw [hk_eq, mul_zero] at hk
          omega
        · exact (Nat.le_div_iff_mul_le hp2_pos).mpr (by linarith [(Finset.mem_Icc.mp hIcc).2])
      calc ((Finset.Icc 1 ⌊2 * X⌋₊).filter (fun n => p ^ 2 ∣ n)).card
          ≤ ((Finset.Icc 1 (⌊2 * X⌋₊ / (p ^ 2))).image (fun k => k * p ^ 2)).card :=
            Finset.card_le_card hsub_img
        _ ≤ (Finset.Icc 1 (⌊2 * X⌋₊ / (p ^ 2))).card := Finset.card_image_le
        _ = ⌊2 * X⌋₊ / (p ^ 2) := by simp [Nat.card_Icc]
    have hp2_rpos : (0 : ℝ) < (p : ℝ) ^ 2 := by exact_mod_cast hp2_pos
    have hcast : ((⌊2 * X⌋₊ / (p ^ 2) : ℕ) : ℝ) ≤ 2 * X / ((p : ℝ) ^ 2) := by
      rw [le_div_iff₀ hp2_rpos]
      have h1 : (⌊2 * X⌋₊ / (p ^ 2)) * (p ^ 2) ≤ ⌊2 * X⌋₊ := Nat.div_mul_le_self _ _
      have h2 : ((⌊2 * X⌋₊ / (p ^ 2) : ℕ) : ℝ) * ((p : ℝ) ^ 2) ≤ (⌊2 * X⌋₊ : ℝ) := by
        exact_mod_cast h1
      exact le_trans h2 (Nat.floor_le (by linarith))
    exact le_trans (by exact_mod_cast hbij) hcast
  have hS2_card : (S2.card : ℝ) ≤ 4 * X / P := by
    have h1 : S2.card ≤ ∑ p ∈ allPrimesIn P Q,
        ((Finset.Icc 1 ⌊2 * X⌋₊).filter (fun n => p ^ 2 ∣ n)).card :=
      le_trans (Finset.card_le_card hS2_sub) Finset.card_biUnion_le
    have h2 : (S2.card : ℝ) ≤ ∑ p ∈ allPrimesIn P Q, 2 * X / ((p : ℝ) ^ 2) :=
      le_trans (by exact_mod_cast h1) (Finset.sum_le_sum hcard_p)
    have h3 : ∑ p ∈ allPrimesIn P Q, 2 * X / ((p : ℝ) ^ 2) =
        (2 * X) * ∑ p ∈ allPrimesIn P Q, (1 : ℝ) / ((p : ℝ) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [h3] at h2
    have h4 := sum_inv_sq_primes_le (P := P) (Q := Q) hP
    calc (S2.card : ℝ) ≤ (2 * X) * (2 / P) :=
          le_trans h2 (mul_le_mul_of_nonneg_left h4 (by positivity))
      _ = 4 * X / P := by ring
  calc ∑ n ∈ S2, (4 : ℝ) / ((n : ℝ) ^ 2)
      ≤ (S2.card : ℝ) * (16 / X ^ 2) := hterm
    _ ≤ (4 * X / P) * (16 / X ^ 2) := mul_le_mul_of_nonneg_right hS2_card (by positivity)
    _ = (64 / X) * (1 / P) := by field_simp [hXpos.ne', hPpos.ne']; ring

private lemma bound_S3 {H Q X : ℝ} (hH : 1 ≤ H) (hQ : 1 ≤ Q) (hX : 1 ≤ X) :
    ∑ n ∈ Finset.Icc 1 ⌊6 * X⌋₊,
      (if n ∈ Finset.Icc ⌊X⌋₊ ⌊X * Real.exp (1 / H)⌋₊ then (4 : ℝ) / ((n : ℝ) ^ 2) else 0) ≤
    (32 / X) * (1 / H + Q / X) := by
  have hXpos : 0 < X := by linarith
  have hHpos : 0 < H := by linarith
  have hexp_bound : Real.exp (1 / H) - 1 ≤ 2 / H := by
    have h1 : 1 / H ≤ 1 := (div_le_one hHpos).mpr hH
    simpa [mul_one_div] using exp_sub_one_le_two_mul (by positivity) h1
  let S3 := Finset.Icc ⌊X⌋₊ ⌊X * Real.exp (1 / H)⌋₊
  have hsub : S3 ⊆ Finset.Icc 1 ⌊6 * X⌋₊ := by
    intro n hn
    have h1H : 1 / H ≤ 1 := (div_le_one hHpos).mpr hH
    have hexp3 : Real.exp (1 / H) ≤ 3 :=
      le_trans (Real.exp_le_exp.mpr h1H) (lt_trans Real.exp_one_lt_d9 (by norm_num)).le
    exact Finset.mem_Icc.mpr ⟨le_trans (Nat.le_floor (by simpa using hX)) (Finset.mem_Icc.mp hn).1,
      le_trans (Finset.mem_Icc.mp hn).2 (Nat.floor_mono (by nlinarith))⟩
  rw [← Finset.sum_filter]
  have hfilt : (Finset.Icc 1 ⌊6 * X⌋₊).filter (fun n => n ∈ S3) = S3 := by
    ext n; simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
  rw [hfilt]
  have hterm : ∑ n ∈ S3, (4 : ℝ) / ((n : ℝ) ^ 2) ≤ (S3.card : ℝ) * (16 / X ^ 2) := by
    calc ∑ n ∈ S3, (4 : ℝ) / ((n : ℝ) ^ 2)
        ≤ ∑ _n ∈ S3, (16 : ℝ) / X ^ 2 := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn1 : 1 ≤ n := le_trans (Nat.le_floor (by simpa using hX)) (Finset.mem_Icc.mp hn).1
          have hnhalf : X / 2 ≤ (n : ℝ) := half_le_nat_of_ge_floor hn1 (Finset.mem_Icc.mp hn).1
          have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          have hsq : X ^ 2 / 4 ≤ (n : ℝ) ^ 2 := by nlinarith
          rw [div_le_div_iff₀ (sq_pos_of_pos hnpos) (sq_pos_of_pos hXpos)]
          linarith
      _ = (S3.card : ℝ) * (16 / X ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hS3_card : (S3.card : ℝ) ≤ 2 * X / H + 2 * Q := by
    have hle_fl : ⌊X⌋₊ ≤ ⌊X * Real.exp (1 / H)⌋₊ :=
      Nat.floor_mono (by nlinarith [Real.one_le_exp (show (0 : ℝ) ≤ 1 / H by positivity)])
    have hcard_eq : (S3.card : ℝ) = (⌊X * Real.exp (1 / H)⌋₊ : ℝ) - (⌊X⌋₊ : ℝ) + 1 := by
      dsimp [S3]
      rw [Nat.card_Icc]
      have : ⌊X * Real.exp (1 / H)⌋₊ + 1 - ⌊X⌋₊ = (⌊X * Real.exp (1 / H)⌋₊ - ⌊X⌋₊) + 1 := by omega
      rw [this, Nat.cast_add, Nat.cast_sub hle_fl, Nat.cast_one]
    rw [hcard_eq]
    have h1 : (⌊X * Real.exp (1 / H)⌋₊ : ℝ) ≤ X * Real.exp (1 / H) := Nat.floor_le (by positivity)
    have h2 : X - 1 < (⌊X⌋₊ : ℝ) := Nat.sub_one_lt_floor X
    have h3 : X * (Real.exp (1 / H) - 1) ≤ X * (2 / H) :=
      mul_le_mul_of_nonneg_left hexp_bound hXpos.le
    linarith [show X * (2 / H) = 2 * X / H by ring]
  calc ∑ n ∈ S3, (4 : ℝ) / ((n : ℝ) ^ 2)
      ≤ (S3.card : ℝ) * (16 / X ^ 2) := hterm
    _ ≤ (2 * X / H + 2 * Q) * (16 / X ^ 2) := mul_le_mul_of_nonneg_right hS3_card (by positivity)
    _ = (32 / X) * (1 / H + Q / X) := by field_simp [hXpos.ne', hHpos.ne']; ring

private lemma bound_S4 {Q X : ℝ} (hQ : 1 ≤ Q) (hQX : Q ≤ X) :
    ∑ n ∈ Finset.Icc 1 ⌊6 * X⌋₊,
      (if X / 2 ≤ (n : ℝ) ∧ X - Q ≤ (n : ℝ) ∧ n < ⌊X⌋₊ then (1 : ℝ) / ((n : ℝ) ^ 2) else 0) ≤
    (8 / X) * (Q / X) := by
  have hXpos : 0 < X := by linarith
  let S4 : Finset ℕ :=
    (Finset.Icc 1 ⌊6 * X⌋₊).filter (fun (n : ℕ) => X / 2 ≤ (n : ℝ) ∧ X - Q ≤ (n : ℝ) ∧ n < ⌊X⌋₊)
  rw [← Finset.sum_filter]
  change ∑ n ∈ S4, (1 : ℝ) / ((n : ℝ) ^ 2) ≤ (8 / X) * (Q / X)
  have hterm : ∑ n ∈ S4, (1 : ℝ) / ((n : ℝ) ^ 2) ≤ (S4.card : ℝ) * (4 / X ^ 2) := by
    calc ∑ n ∈ S4, (1 : ℝ) / ((n : ℝ) ^ 2)
        ≤ ∑ _n ∈ S4, (4 : ℝ) / X ^ 2 := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hnhalf : X / 2 ≤ (n : ℝ) := (Finset.mem_filter.mp hn).2.1
          have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
          have hsq : X ^ 2 / 4 ≤ (n : ℝ) ^ 2 := by nlinarith
          rw [div_le_div_iff₀ (sq_pos_of_pos hnpos) (sq_pos_of_pos hXpos)]
          linarith
      _ = (S4.card : ℝ) * (4 / X ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hS4_sub : S4 ⊆ Finset.Ico ⌊X - Q⌋₊ ⌊X⌋₊ := by
    intro n hn
    rcases (Finset.mem_filter.mp hn).2 with ⟨_, hXQ, hlt⟩
    exact Finset.mem_Ico.mpr ⟨Nat.floor_le_of_le hXQ, hlt⟩
  have hS4_card : (S4.card : ℝ) ≤ 2 * Q := by
    have h1 : S4.card ≤ ⌊X⌋₊ - ⌊X - Q⌋₊ := by
      simpa [Nat.card_Ico] using Finset.card_le_card hS4_sub
    have hle_fl : ⌊X - Q⌋₊ ≤ ⌊X⌋₊ := Nat.floor_mono (by linarith)
    have h2 : (S4.card : ℝ) ≤ (⌊X⌋₊ : ℝ) - (⌊X - Q⌋₊ : ℝ) := by
      have h1' : (S4.card : ℝ) ≤ ((⌊X⌋₊ - ⌊X - Q⌋₊ : ℕ) : ℝ) := by exact_mod_cast h1
      rwa [Nat.cast_sub hle_fl] at h1'
    have h3 : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le hXpos.le
    have h4 : X - Q - 1 < (⌊X - Q⌋₊ : ℝ) := Nat.sub_one_lt_floor (X - Q)
    linarith
  calc ∑ n ∈ S4, (1 : ℝ) / ((n : ℝ) ^ 2)
      ≤ (S4.card : ℝ) * (4 / X ^ 2) := hterm
    _ ≤ (2 * Q) * (4 / X ^ 2) := mul_le_mul_of_nonneg_right hS4_card (by positivity)
    _ = (8 / X) * (Q / X) := by field_simp [hXpos.ne']; ring

private lemma bound_S5 {H Q X : ℝ} (hH : 1 ≤ H) (hQ : 1 ≤ Q) (hX : 1 ≤ X) :
    ∑ n ∈ Finset.Icc 1 ⌊6 * X⌋₊,
      (if ⌊2 * X⌋₊ < n ∧ n ≤ ⌊2 * X * Real.exp (1 / H)⌋₊ then (1 : ℝ) / ((n : ℝ) ^ 2) else 0) ≤
    (1 / X) * (1 / H + Q / X) := by
  have hXpos : 0 < X := by linarith
  have hHpos : 0 < H := by linarith
  have hexp_bound : Real.exp (1 / H) - 1 ≤ 2 / H := by
    have h1 : 1 / H ≤ 1 := (div_le_one hHpos).mpr hH
    simpa [mul_one_div] using exp_sub_one_le_two_mul (by positivity) h1
  let S5 := Finset.Ioc ⌊2 * X⌋₊ ⌊2 * X * Real.exp (1 / H)⌋₊
  have hsub : S5 ⊆ Finset.Icc 1 ⌊6 * X⌋₊ := by
    intro n hn
    have h1H : 1 / H ≤ 1 := (div_le_one hHpos).mpr hH
    have hexp3 : Real.exp (1 / H) ≤ 3 :=
      le_trans (Real.exp_le_exp.mpr h1H) (lt_trans Real.exp_one_lt_d9 (by norm_num)).le
    have hlt := (Finset.mem_Ioc.mp hn).1
    exact Finset.mem_Icc.mpr ⟨by omega,
      le_trans (Finset.mem_Ioc.mp hn).2 (Nat.floor_mono (by nlinarith))⟩
  rw [← Finset.sum_filter]
  have hfilt :
      (Finset.Icc 1 ⌊6 * X⌋₊).filter (fun n => ⌊2 * X⌋₊ < n ∧ n ≤ ⌊2 * X * Real.exp (1 / H)⌋₊) = S5 := by
    ext n; simp only [S5, Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨fun h => h.2, fun h => ⟨hsub (Finset.mem_Ioc.mpr h), h⟩⟩
  rw [hfilt]
  have hterm : ∑ n ∈ S5, (1 : ℝ) / ((n : ℝ) ^ 2) ≤ (S5.card : ℝ) * (1 / (4 * X ^ 2)) := by
    calc ∑ n ∈ S5, (1 : ℝ) / ((n : ℝ) ^ 2)
        ≤ ∑ _n ∈ S5, (1 : ℝ) / (4 * X ^ 2) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hlt : ⌊2 * X⌋₊ < n := (Finset.mem_Ioc.mp hn).1
          have hn2X : 2 * X < (n : ℝ) := by
            have h1 : (⌊2 * X⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hlt
            linarith [Nat.lt_floor_add_one (2 * X)]
          have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
          have hsq : 4 * X ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith
          rw [div_le_div_iff₀ (sq_pos_of_pos hnpos) (by positivity)]
          linarith
      _ = (S5.card : ℝ) * (1 / (4 * X ^ 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hS5_card : (S5.card : ℝ) ≤ 4 * X / H + 4 * Q := by
    have hle_fl : ⌊2 * X⌋₊ ≤ ⌊2 * X * Real.exp (1 / H)⌋₊ :=
      Nat.floor_mono (by nlinarith [Real.one_le_exp (show (0 : ℝ) ≤ 1 / H by positivity)])
    have hcard_eq : (S5.card : ℝ) = (⌊2 * X * Real.exp (1 / H)⌋₊ : ℝ) - (⌊2 * X⌋₊ : ℝ) := by
      dsimp [S5]
      rw [Nat.card_Ioc, Nat.cast_sub hle_fl]
    rw [hcard_eq]
    have h1 : (⌊2 * X * Real.exp (1 / H)⌋₊ : ℝ) ≤ 2 * X * Real.exp (1 / H) :=
      Nat.floor_le (by positivity)
    have h2 : 2 * X - 1 < (⌊2 * X⌋₊ : ℝ) := Nat.sub_one_lt_floor (2 * X)
    have h3 : 2 * X * (Real.exp (1 / H) - 1) ≤ 2 * X * (2 / H) :=
      mul_le_mul_of_nonneg_left hexp_bound (by positivity)
    linarith [show 2 * X * (2 / H) = 4 * X / H by ring]
  calc ∑ n ∈ S5, (1 : ℝ) / ((n : ℝ) ^ 2)
      ≤ (S5.card : ℝ) * (1 / (4 * X ^ 2)) := hterm
    _ ≤ (4 * X / H + 4 * Q) * (1 / (4 * X ^ 2)) := mul_le_mul_of_nonneg_right hS5_card (by positivity)
    _ = (1 / X) * (1 / H + Q / X) := by field_simp [hXpos.ne', hHpos.ne']; ring

/-! ### Combined L² bound on `coeffDiff` -/

private lemma sum_coeffDiff_sq_div_sq_le {H P Q X : ℝ} {a b c : ℕ → ℂ}
    (hH : 1 ≤ H) (hP : 1 ≤ P) (hPQ : P ≤ Q) (hQX : Q ≤ X) (hX : 1 ≤ X)
    (ha : ∀ k, ‖a k‖ ≤ 1) (hb : ∀ k, ‖b k‖ ≤ 1) (hc : ∀ k, ‖c k‖ ≤ 1)
    (hmul : ∀ (m p : ℕ), p.Prime → P ≤ (p : ℝ) → (p : ℝ) ≤ Q → ¬ p ∣ m →
      a (m * p) = b m * c p) :
    ∑ n ∈ Finset.Icc 1 ⌊6 * X⌋₊,
      ‖coeffDiff P Q H X a b c n‖ ^ 2 / ((n : ℝ) ^ 2) ≤
    (64 / X) * (mrNoIntervalPrimeSum a P Q X + 1 / H + 1 / P + Q / X) := by
  let N : ℕ := ⌊6 * X⌋₊
  have hQge1 : 1 ≤ Q := le_trans hP hPQ
  let f1 : ℕ → ℝ := fun n =>
    if n ∈ Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊ ∧ noPrimeFactorIn P Q n then
      ‖a n‖ ^ 2 / ((n : ℝ) ^ 2) else 0
  let f2 : ℕ → ℝ := fun n =>
    if n ∈ Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊ ∧ ∃ p ∈ primeFactorsIn P Q n, p ^ 2 ∣ n then
      4 / ((n : ℝ) ^ 2) else 0
  let f3 : ℕ → ℝ := fun n =>
    if n ∈ Finset.Icc ⌊X⌋₊ ⌊X * Real.exp (1 / H)⌋₊ then
      4 / ((n : ℝ) ^ 2) else 0
  let f4 : ℕ → ℝ := fun n =>
    if X / 2 ≤ (n : ℝ) ∧ X - Q ≤ (n : ℝ) ∧ n < ⌊X⌋₊ then
      1 / ((n : ℝ) ^ 2) else 0
  let f5 : ℕ → ℝ := fun n =>
    if ⌊2 * X⌋₊ < n ∧ n ≤ ⌊2 * X * Real.exp (1 / H)⌋₊ then
      1 / ((n : ℝ) ^ 2) else 0
  have hpt : ∀ n ∈ Finset.Icc 1 N,
      ‖coeffDiff P Q H X a b c n‖ ^ 2 / ((n : ℝ) ^ 2) ≤
        f1 n + f2 n + f3 n + f4 n + f5 n := by
    intro n hn
    have hf1 : 0 ≤ f1 n := by dsimp [f1]; split_ifs <;> positivity
    have hf2 : 0 ≤ f2 n := by dsimp [f2]; split_ifs <;> positivity
    have hf3 : 0 ≤ f3 n := by dsimp [f3]; split_ifs <;> positivity
    have hf4 : 0 ≤ f4 n := by dsimp [f4]; split_ifs <;> positivity
    have hf5 : 0 ≤ f5 n := by dsimp [f5]; split_ifs <;> positivity
    by_cases h0 : coeffDiff P Q H X a b c n = 0
    · rw [h0, norm_zero, zero_pow two_ne_zero, zero_div]
      linarith
    · by_cases hin : n ∈ Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊
      · by_cases hnp : noPrimeFactorIn P Q n
        · have hbeta0 : coeffBeta P Q H X b c n = 0 := by
            unfold coeffBeta
            apply Finset.sum_eq_zero
            intro p hp
            have hp' := Finset.mem_filter.mp hp
            exfalso
            exact hnp p (Nat.prime_of_mem_primeFactors hp'.1) hp'.2.1 hp'.2.2
              (Nat.dvd_of_mem_primeFactors hp'.1)
          have hdiff : coeffDiff P Q H X a b c n = a n := by
            unfold coeffDiff
            rw [if_pos hin, hbeta0, sub_zero]
          have hle : ‖coeffDiff P Q H X a b c n‖ ^ 2 / ((n : ℝ) ^ 2) ≤ f1 n := by
            dsimp [f1]
            rw [if_pos ⟨hin, hnp⟩, hdiff]
          linarith
        · have ⟨hnorm2, hdisj⟩ :=
            coeffDiff_case_in_range hH hX ha hb hc hmul hin hnp
          have hsq4 : ‖coeffDiff P Q H X a b c n‖ ^ 2 ≤ 4 := by
            nlinarith [norm_nonneg (coeffDiff P Q H X a b c n)]
          rcases hdisj h0 with hsq_dvd | hle_exp
          · have hle : ‖coeffDiff P Q H X a b c n‖ ^ 2 / ((n : ℝ) ^ 2) ≤ f2 n := by
              dsimp [f2]
              rw [if_pos ⟨hin, hsq_dvd⟩]
              exact div_le_div_of_nonneg_right hsq4 (sq_nonneg _)
            linarith
          · have hle : ‖coeffDiff P Q H X a b c n‖ ^ 2 / ((n : ℝ) ^ 2) ≤ f3 n := by
              dsimp [f3]
              rw [if_pos (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hin).1, hle_exp⟩)]
              exact div_le_div_of_nonneg_right hsq4 (sq_nonneg _)
            linarith
      · have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have ⟨hnorm1, hdisj⟩ :=
          coeffDiff_case_out_range (a := a) hH hP hPQ hQX hb hc hn1 hin
        have hsq1 : ‖coeffDiff P Q H X a b c n‖ ^ 2 ≤ 1 := by
          nlinarith [norm_nonneg (coeffDiff P Q H X a b c n)]
        rcases hdisj h0 with hlow | hhigh
        · have hle : ‖coeffDiff P Q H X a b c n‖ ^ 2 / ((n : ℝ) ^ 2) ≤ f4 n := by
            dsimp [f4]
            rw [if_pos hlow]
            exact div_le_div_of_nonneg_right hsq1 (sq_nonneg _)
          linarith
        · have hle : ‖coeffDiff P Q H X a b c n‖ ^ 2 / ((n : ℝ) ^ 2) ≤ f5 n := by
            dsimp [f5]
            rw [if_pos hhigh]
            exact div_le_div_of_nonneg_right hsq1 (sq_nonneg _)
          linarith
  have hS1 := bound_S1 (P := P) (Q := Q) (a := a) hX
  have hS2 := bound_S2 (P := P) (Q := Q) hP hX
  have hS3 := bound_S3 hH hQge1 hX
  have hS4 := bound_S4 hQge1 hQX
  have hS5 := bound_S5 hH hQge1 hX
  have hsum_pt :
      ∑ n ∈ Finset.Icc 1 N, ‖coeffDiff P Q H X a b c n‖ ^ 2 / ((n : ℝ) ^ 2) ≤
        (∑ n ∈ Finset.Icc 1 N, f1 n) + (∑ n ∈ Finset.Icc 1 N, f2 n) +
        (∑ n ∈ Finset.Icc 1 N, f3 n) + (∑ n ∈ Finset.Icc 1 N, f4 n) +
        (∑ n ∈ Finset.Icc 1 N, f5 n) := by
    calc ∑ n ∈ Finset.Icc 1 N, ‖coeffDiff P Q H X a b c n‖ ^ 2 / ((n : ℝ) ^ 2)
        ≤ ∑ n ∈ Finset.Icc 1 N, (f1 n + f2 n + f3 n + f4 n + f5 n) := Finset.sum_le_sum hpt
      _ = _ := by simp only [Finset.sum_add_distrib]
  have hnoPrime_nn : 0 ≤ mrNoIntervalPrimeSum a P Q X :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hXpos : 0 < X := by linarith
  have h1X_nn : 0 ≤ 1 / X := by positivity
  have h1H_nn : 0 ≤ 1 / H := by positivity
  have h1P_nn : 0 ≤ 1 / P := by positivity
  have hQX_nn : 0 ≤ Q / X := by positivity
  have hcomb :
      (2 / X) * mrNoIntervalPrimeSum a P Q X + (64 / X) * (1 / P) +
        (32 / X) * (1 / H + Q / X) + (8 / X) * (Q / X) + (1 / X) * (1 / H + Q / X) ≤
      (64 / X) * (mrNoIntervalPrimeSum a P Q X + 1 / H + 1 / P + Q / X) := by
    have hdiff :
        (64 / X) * (mrNoIntervalPrimeSum a P Q X + 1 / H + 1 / P + Q / X) -
        ((2 / X) * mrNoIntervalPrimeSum a P Q X + (64 / X) * (1 / P) +
          (32 / X) * (1 / H + Q / X) + (8 / X) * (Q / X) + (1 / X) * (1 / H + Q / X)) =
        (1 / X) * (62 * mrNoIntervalPrimeSum a P Q X + 31 * (1 / H) + 23 * (Q / X)) := by
      ring
    linarith [mul_nonneg h1X_nn (show 0 ≤ 62 * mrNoIntervalPrimeSum a P Q X + 31 * (1 / H) + 23 * (Q / X) by linarith)]
  linarith

/-! ### Main theorem -/

set_option maxHeartbeats 800000 in
theorem buchstab_decomposition_v2 :
    ∃ C : ℝ, 0 < C ∧
      ∀ (H P Q X T : ℝ) (a b c : ℕ → ℂ),
        1 ≤ H → 1 ≤ P → P ≤ Q → Q ≤ X → 1 ≤ T → 1 ≤ X →
        (∀ n, ‖a n‖ ≤ 1) → (∀ n, ‖b n‖ ≤ 1) → (∀ n, ‖c n‖ ≤ 1) →
        (∀ (m p : ℕ), p.Prime → P ≤ (p : ℝ) → (p : ℝ) ≤ Q → ¬ p ∣ m →
          a (m * p) = b m * c p) →
        (∫ t in (-T)..T,
            ‖∑ n ∈ Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊,
                a n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) ≤
          C * ((H * Real.log (Q / P) + 1) *
                ∑ v ∈ mrI H P Q,
                  ∫ t in (-T)..T,
                    ‖mrQPoly c P Q (v : ℝ) H ((1 : ℂ) + (t : ℂ) * Complex.I) *
                      mrRPoly b P Q (v : ℝ) H X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2
              + ((T + X) / X) * (mrNoIntervalPrimeSum a P Q X + 1 / H + 1 / P + Q / X)) := by
  obtain ⟨C_MV, hC_MV_pos, hMV⟩ := halaszMontgomeryVaughan
  refine ⟨max 4 (768 * C_MV), lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro H P Q X T a b c hH hP hPQ hQX hT hX ha hb hc hmul
  let N : ℕ := ⌊6 * X⌋₊
  have hN1 : 1 ≤ N := Nat.le_floor (by norm_num; linarith)
  have hHpos : 0 < H := by linarith
  have hPpos : 0 < P := by linarith
  have hQpos : 0 < Q := by linarith
  have hXpos : 0 < X := by linarith
  let A : ℝ → ℂ := fun t =>
    ∑ n ∈ Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊,
      a n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)
  let M : ℝ → ℂ := fun t =>
    ∑ v ∈ mrI H P Q,
      mrQPoly c P Q (v : ℝ) H ((1 : ℂ) + (t : ℂ) * Complex.I) *
        mrRPoly b P Q (v : ℝ) H X ((1 : ℂ) + (t : ℂ) * Complex.I)
  let D : ℝ → ℂ := fun t =>
    ∑ n ∈ Finset.Icc 1 N,
      coeffDiff P Q H X a b c n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)
  have hdecomp : ∀ t : ℝ, A t = M t + D t := by
    intro t
    have hM := sum_mrQPoly_mul_mrRPoly_eq (b := b) (c := c) (t := t) hH hP hPQ hQX
    have hA : A t = ∑ n ∈ Finset.Icc 1 N,
        (if n ∈ Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊ then a n else 0) /
          (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I) := by
      have hsub : Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊ ⊆ Finset.Icc 1 N := by
        intro n hn
        exact Finset.mem_Icc.mpr ⟨le_trans (Nat.le_floor (by simpa using hX)) (Finset.mem_Icc.mp hn).1,
          le_trans (Finset.mem_Icc.mp hn).2 (Nat.floor_mono (by linarith))⟩
      dsimp [A]
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun n hn => by rw [if_pos hn]
      · intro n _ hn_not
        rw [if_neg hn_not, zero_div]
    dsimp [M, D, coeffDiff]
    rw [hA, hM]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  have hcont_A : Continuous A := by
    refine continuous_finset_sum _ fun n hn => ?_
    have hn0 : n ≠ 0 := by
      have h1 : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by simpa using hX)
      have := le_trans h1 (Finset.mem_Icc.mp hn).1
      omega
    exact continuous_nat_cpow_div (a n) n hn0
  have hcont_QR : ∀ v ∈ mrI H P Q,
      Continuous fun t : ℝ =>
        mrQPoly c P Q (v : ℝ) H ((1 : ℂ) + (t : ℂ) * Complex.I) *
          mrRPoly b P Q (v : ℝ) H X ((1 : ℂ) + (t : ℂ) * Complex.I) := by
    intro v hv
    have hXexp : 1 ≤ X * Real.exp (-((v : ℝ) / H)) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, one_le_div (Real.exp_pos _)]
      exact le_trans (exp_v_div_H_le_Q hH hP hPQ hv) hQX
    exact (continuous_mrQPoly c P Q (v : ℝ) H).mul (continuous_mrRPoly b hXexp)
  have hcont_M : Continuous M := continuous_finset_sum _ hcont_QR
  have hcont_D : Continuous D := by
    refine continuous_finset_sum _ fun n hn => ?_
    have hn0 : n ≠ 0 := by
      have := (Finset.mem_Icc.mp hn).1
      omega
    exact continuous_nat_cpow_div (coeffDiff P Q H X a b c n) n hn0
  have hpt_split : ∀ t : ℝ, ‖A t‖ ^ 2 ≤ 2 * ‖M t‖ ^ 2 + 2 * ‖D t‖ ^ 2 := by
    intro t
    have htri : ‖A t‖ ≤ ‖M t‖ + ‖D t‖ := by
      rw [hdecomp t]; exact norm_add_le _ _
    nlinarith [norm_nonneg (A t), norm_nonneg (M t), norm_nonneg (D t), sq_nonneg (‖M t‖ - ‖D t‖)]
  have hInt_split :
      (∫ t in (-T)..T, ‖A t‖ ^ 2) ≤
        2 * (∫ t in (-T)..T, ‖M t‖ ^ 2) + 2 * (∫ t in (-T)..T, ‖D t‖ ^ 2) := by
    have h2M : Continuous fun t : ℝ => 2 * ‖M t‖ ^ 2 := continuous_const.mul (hcont_M.norm.pow 2)
    have h2D : Continuous fun t : ℝ => 2 * ‖D t‖ ^ 2 := continuous_const.mul (hcont_D.norm.pow 2)
    have h1 :
        (∫ t in (-T)..T, ‖A t‖ ^ 2) ≤ ∫ t in (-T)..T, (2 * ‖M t‖ ^ 2 + 2 * ‖D t‖ ^ 2) :=
      intervalIntegral.integral_mono_on (by linarith : -T ≤ T)
        ((hcont_A.norm.pow 2).intervalIntegrable (-T) T)
        ((h2M.add h2D).intervalIntegrable (-T) T)
        (fun t _ => hpt_split t)
    rw [intervalIntegral.integral_add (h2M.intervalIntegrable (-T) T) (h2D.intervalIntegrable (-T) T),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h1
    exact h1
  have hcard_I : ((mrI H P Q).card : ℝ) ≤ 2 * (H * Real.log (Q / P) + 1) := by
    have hlogP_le : H * Real.log P ≤ H * Real.log Q :=
      mul_le_mul_of_nonneg_left (Real.log_le_log hPpos hPQ) hHpos.le
    have hle_fl : ⌊H * Real.log P⌋₊ ≤ ⌊H * Real.log Q⌋₊ := Nat.floor_mono hlogP_le
    have hcard_eq : ((mrI H P Q).card : ℝ) = (⌊H * Real.log Q⌋₊ : ℝ) - (⌊H * Real.log P⌋₊ : ℝ) + 1 := by
      unfold mrI
      rw [Nat.card_Icc]
      have : ⌊H * Real.log Q⌋₊ + 1 - ⌊H * Real.log P⌋₊ = (⌊H * Real.log Q⌋₊ - ⌊H * Real.log P⌋₊) + 1 := by omega
      rw [this, Nat.cast_add, Nat.cast_sub hle_fl, Nat.cast_one]
    rw [hcard_eq]
    have hlogQ_nn : 0 ≤ H * Real.log Q := mul_nonneg hHpos.le (Real.log_nonneg (by linarith))
    have h1 : (⌊H * Real.log Q⌋₊ : ℝ) ≤ H * Real.log Q := Nat.floor_le hlogQ_nn
    have h2 : H * Real.log P - 1 < (⌊H * Real.log P⌋₊ : ℝ) := Nat.sub_one_lt_floor _
    have hlog_div : Real.log (Q / P) = Real.log Q - Real.log P := Real.log_div hQpos.ne' hPpos.ne'
    have hlog_div_nn : 0 ≤ Real.log (Q / P) := Real.log_nonneg ((one_le_div hPpos).mpr hPQ)
    rw [hlog_div]
    nlinarith
  have hInt_M :
      (∫ t in (-T)..T, ‖M t‖ ^ 2) ≤
        2 * (H * Real.log (Q / P) + 1) *
          ∑ v ∈ mrI H P Q,
            ∫ t in (-T)..T,
              ‖mrQPoly c P Q (v : ℝ) H ((1 : ℂ) + (t : ℂ) * Complex.I) *
                mrRPoly b P Q (v : ℝ) H X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 := by
    have hpt_M : ∀ t : ℝ,
        ‖M t‖ ^ 2 ≤ ((mrI H P Q).card : ℝ) *
          ∑ v ∈ mrI H P Q,
            ‖mrQPoly c P Q (v : ℝ) H ((1 : ℂ) + (t : ℂ) * Complex.I) *
              mrRPoly b P Q (v : ℝ) H X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 := by
      intro t
      have h1 : ‖M t‖ ≤ ∑ v ∈ mrI H P Q,
          ‖mrQPoly c P Q (v : ℝ) H ((1 : ℂ) + (t : ℂ) * Complex.I) *
            mrRPoly b P Q (v : ℝ) H X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ := norm_sum_le _ _
      calc ‖M t‖ ^ 2 ≤ (∑ v ∈ mrI H P Q,
            ‖mrQPoly c P Q (v : ℝ) H ((1 : ℂ) + (t : ℂ) * Complex.I) *
              mrRPoly b P Q (v : ℝ) H X ((1 : ℂ) + (t : ℂ) * Complex.I)‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ ≤ ((mrI H P Q).card : ℝ) * ∑ v ∈ mrI H P Q,
            ‖mrQPoly c P Q (v : ℝ) H ((1 : ℂ) + (t : ℂ) * Complex.I) *
              mrRPoly b P Q (v : ℝ) H X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 :=
            sq_sum_le_card_mul_sum_sq
    have hcont_sum : Continuous fun t : ℝ =>
        ∑ v ∈ mrI H P Q,
          ‖mrQPoly c P Q (v : ℝ) H ((1 : ℂ) + (t : ℂ) * Complex.I) *
            mrRPoly b P Q (v : ℝ) H X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 :=
      continuous_finset_sum _ fun v hv => (hcont_QR v hv).norm.pow 2
    have hcont_rhs : Continuous fun t : ℝ =>
        ((mrI H P Q).card : ℝ) *
          ∑ v ∈ mrI H P Q,
            ‖mrQPoly c P Q (v : ℝ) H ((1 : ℂ) + (t : ℂ) * Complex.I) *
              mrRPoly b P Q (v : ℝ) H X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 :=
      continuous_const.mul hcont_sum
    have h1 :
        (∫ t in (-T)..T, ‖M t‖ ^ 2) ≤
        ∫ t in (-T)..T,
          ((mrI H P Q).card : ℝ) *
            ∑ v ∈ mrI H P Q,
              ‖mrQPoly c P Q (v : ℝ) H ((1 : ℂ) + (t : ℂ) * Complex.I) *
                mrRPoly b P Q (v : ℝ) H X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 :=
      intervalIntegral.integral_mono_on (by linarith : -T ≤ T)
        ((hcont_M.norm.pow 2).intervalIntegrable (-T) T)
        (hcont_rhs.intervalIntegrable (-T) T)
        (fun t _ => hpt_M t)
    have hsum_int :
        (∫ t in (-T)..T,
          ∑ v ∈ mrI H P Q,
            ‖mrQPoly c P Q (v : ℝ) H ((1 : ℂ) + (t : ℂ) * Complex.I) *
              mrRPoly b P Q (v : ℝ) H X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) =
        ∑ v ∈ mrI H P Q,
          ∫ t in (-T)..T,
            ‖mrQPoly c P Q (v : ℝ) H ((1 : ℂ) + (t : ℂ) * Complex.I) *
              mrRPoly b P Q (v : ℝ) H X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 :=
      intervalIntegral.integral_finset_sum fun v hv =>
        ((hcont_QR v hv).norm.pow 2).intervalIntegrable (-T) T
    rw [intervalIntegral.integral_const_mul, hsum_int] at h1
    have hsum_nn : 0 ≤ ∑ v ∈ mrI H P Q,
        ∫ t in (-T)..T,
          ‖mrQPoly c P Q (v : ℝ) H ((1 : ℂ) + (t : ℂ) * Complex.I) *
            mrRPoly b P Q (v : ℝ) H X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 :=
      Finset.sum_nonneg fun v _ =>
        intervalIntegral.integral_nonneg (by linarith : -T ≤ T) (fun _ _ => sq_nonneg _)
    exact le_trans h1 (mul_le_mul_of_nonneg_right hcard_I hsum_nn)
  have hInt_D :
      (∫ t in (-T)..T, ‖D t‖ ^ 2) ≤
        384 * C_MV * ((T + X) / X) * (mrNoIntervalPrimeSum a P Q X + 1 / H + 1 / P + Q / X) := by
    have hmv := mv_dirichlet_one_add_it hMV (coeffDiff P Q H X a b c) N T hN1 hT
    have hL2 := sum_coeffDiff_sq_div_sq_le hH hP hPQ hQX hX ha hb hc hmul
    have hTN : T + (N : ℝ) ≤ 6 * (T + X) := by
      have hN_le : (N : ℝ) ≤ 6 * X := Nat.floor_le (by linarith)
      linarith
    have hsum_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 N, ‖coeffDiff P Q H X a b c n‖ ^ 2 / ((n : ℝ) ^ 2) :=
      Finset.sum_nonneg fun _ _ => by positivity
    calc (∫ t in (-T)..T, ‖D t‖ ^ 2)
        ≤ C_MV * (T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖coeffDiff P Q H X a b c n‖ ^ 2 / ((n : ℝ) ^ 2) := hmv
      _ ≤ C_MV * (6 * (T + X)) * ((64 / X) * (mrNoIntervalPrimeSum a P Q X + 1 / H + 1 / P + Q / X)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hTN hC_MV_pos.le) hL2 hsum_nn (by positivity)
      _ = 384 * C_MV * ((T + X) / X) * (mrNoIntervalPrimeSum a P Q X + 1 / H + 1 / P + Q / X) := by
          field_simp [hXpos.ne']; ring
  let Term1 : ℝ := (H * Real.log (Q / P) + 1) *
    ∑ v ∈ mrI H P Q,
      ∫ t in (-T)..T,
        ‖mrQPoly c P Q (v : ℝ) H ((1 : ℂ) + (t : ℂ) * Complex.I) *
          mrRPoly b P Q (v : ℝ) H X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2
  let Term2 : ℝ := ((T + X) / X) * (mrNoIntervalPrimeSum a P Q X + 1 / H + 1 / P + Q / X)
  have hterm1_nn : 0 ≤ Term1 := by
    have hlog_nn : 0 ≤ Real.log (Q / P) := Real.log_nonneg ((one_le_div hPpos).mpr hPQ)
    exact mul_nonneg (by nlinarith) (Finset.sum_nonneg fun v _ =>
      intervalIntegral.integral_nonneg (by linarith : -T ≤ T) (fun _ _ => sq_nonneg _))
  have hterm2_nn : 0 ≤ Term2 := by
    have hnoPrime_nn : 0 ≤ mrNoIntervalPrimeSum a P Q X :=
      Finset.sum_nonneg fun _ _ => by positivity
    exact mul_nonneg (by positivity) (by positivity)
  have hC1 : (4 : ℝ) ≤ max 4 (768 * C_MV) := le_max_left _ _
  have hC2 : 768 * C_MV ≤ max 4 (768 * C_MV) := le_max_right _ _
  have h1 : 4 * Term1 ≤ max 4 (768 * C_MV) * Term1 := mul_le_mul_of_nonneg_right hC1 hterm1_nn
  have h2 : (768 * C_MV) * Term2 ≤ max 4 (768 * C_MV) * Term2 := mul_le_mul_of_nonneg_right hC2 hterm2_nn
  have hInt_M' : (∫ t in (-T)..T, ‖M t‖ ^ 2) ≤ 2 * Term1 := by
    simpa [Term1, mul_assoc] using hInt_M
  have hInt_D' : (∫ t in (-T)..T, ‖D t‖ ^ 2) ≤ (384 * C_MV) * Term2 := by
    simpa [Term2, mul_assoc] using hInt_D
  have hfinal : (∫ t in (-T)..T, ‖A t‖ ^ 2) ≤ max 4 (768 * C_MV) * (Term1 + Term2) := by
    calc (∫ t in (-T)..T, ‖A t‖ ^ 2)
        ≤ 2 * (∫ t in (-T)..T, ‖M t‖ ^ 2) + 2 * (∫ t in (-T)..T, ‖D t‖ ^ 2) := hInt_split
      _ ≤ 4 * Term1 + (768 * C_MV) * Term2 := by linarith
      _ ≤ max 4 (768 * C_MV) * Term1 + max 4 (768 * C_MV) * Term2 := add_le_add h1 h2
      _ = max 4 (768 * C_MV) * (Term1 + Term2) := by ring
  -- Note: in the target statement, `+ Term2` binds inside `∫ t in (-T)..T` and `∑ v ∈ mrI H P Q`,
  -- which is ≥ Term1 + Term2 since `H * log (Q/P) + 1 ≥ 1`, `(mrI H P Q).card ≥ 1`, `2 * T ≥ 1`.
  have hRHS_ge : Term1 + Term2 ≤
      (H * Real.log (Q / P) + 1) *
        ∑ v ∈ mrI H P Q,
          ∫ t in (-T)..T,
            (‖mrQPoly c P Q (v : ℝ) H ((1 : ℂ) + (t : ℂ) * Complex.I) *
                mrRPoly b P Q (v : ℝ) H X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 +
              Term2) := by
    have hEq_int : ∀ v ∈ mrI H P Q,
        (∫ t in (-T)..T,
            (‖mrQPoly c P Q (v : ℝ) H ((1 : ℂ) + (t : ℂ) * Complex.I) *
                mrRPoly b P Q (v : ℝ) H X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 +
              Term2)) =
        (∫ t in (-T)..T,
            ‖mrQPoly c P Q (v : ℝ) H ((1 : ℂ) + (t : ℂ) * Complex.I) *
              mrRPoly b P Q (v : ℝ) H X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) +
          (2 * T) * Term2 := by
      intro v hv
      rw [intervalIntegral.integral_add
        ((hcont_QR v hv).norm.pow 2 |>.intervalIntegrable (-T) T)
        (intervalIntegrable_const)]
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [Finset.sum_congr rfl hEq_int, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add]
    have hlog_nn : 0 ≤ Real.log (Q / P) := Real.log_nonneg ((one_le_div hPpos).mpr hPQ)
    have hfac1 : 1 ≤ H * Real.log (Q / P) + 1 := by nlinarith
    have hcard_ge1 : (1 : ℝ) ≤ ((mrI H P Q).card : ℝ) := by
      have hlogP_le : H * Real.log P ≤ H * Real.log Q :=
        mul_le_mul_of_nonneg_left (Real.log_le_log hPpos hPQ) hHpos.le
      have hne : (mrI H P Q).Nonempty :=
        ⟨⌊H * Real.log P⌋₊, Finset.mem_Icc.mpr ⟨le_rfl, Nat.floor_mono hlogP_le⟩⟩
      exact_mod_cast Finset.card_pos.mpr hne
    have h2T_ge1 : (1 : ℝ) ≤ 2 * T := by linarith
    have hprod_ge1 : 1 ≤ (H * Real.log (Q / P) + 1) * (((mrI H P Q).card : ℝ) * (2 * T)) := by
      have hmid : 1 ≤ ((mrI H P Q).card : ℝ) * (2 * T) := by nlinarith
      nlinarith
    have hT2_le : Term2 ≤ (H * Real.log (Q / P) + 1) * (((mrI H P Q).card : ℝ) * ((2 * T) * Term2)) := by
      calc Term2 = 1 * Term2 := (one_mul _).symm
        _ ≤ ((H * Real.log (Q / P) + 1) * (((mrI H P Q).card : ℝ) * (2 * T))) * Term2 :=
            mul_le_mul_of_nonneg_right hprod_ge1 hterm2_nn
        _ = (H * Real.log (Q / P) + 1) * (((mrI H P Q).card : ℝ) * ((2 * T) * Term2)) := by ring
    exact add_le_add_left hT2_le Term1
  have hC_nn : 0 ≤ max 4 (768 * C_MV) := le_trans (by norm_num) (le_max_left _ _)
  exact le_trans hfinal (mul_le_mul_of_nonneg_left hRHS_ge hC_nn)

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare
