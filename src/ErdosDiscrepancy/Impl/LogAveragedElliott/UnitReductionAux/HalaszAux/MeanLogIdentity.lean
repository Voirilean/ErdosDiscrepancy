import Mathlib
import ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux.Definitions
import ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux.PNTError

/-!
# Granville–Soundararajan, Lemma 2.1

For a multiplicative `f` with `|f n| ≤ 1` and `S y = ∑_{n ≤ y} f n`,

`|S x| ≤ (x / log x) ∫_2^x |S y| / y² dy + C x / log x` for `x ≥ 3`.

The proof follows §2 of Granville–Soundararajan, *Decay of mean values of multiplicative
functions*: expand `∑ f n log n` with the von Mangoldt function, use multiplicativity at the
primes, and use partial summation with the prime number theorem with error term.
-/

open scoped BigOperators
open MeasureTheory
open ArithmeticFunction (vonMangoldt vonMangoldt_sum vonMangoldt_apply_prime vonMangoldt_apply_pow
  vonMangoldt_eq_zero_iff vonMangoldt_le_log vonMangoldt_nonneg)
open ErdosDiscrepancy.Specs.Statements

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux

/-- **Granville–Soundararajan, Lemma 2.1**, inequality (2.1). -/
def HalaszMeanLogStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ f : ℕ → ℂ, IsMultiplicative f → (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) →
    ∀ x : ℝ, 3 ≤ x →
      ‖halaszPartialSum f x‖ ≤
        x / Real.log x * (∫ y in (2:ℝ)..x, ‖halaszPartialSum f y‖ / y ^ 2)
          + C * x / Real.log x

namespace MeanLog

/-- `|S m|` for a natural number `m`. -/
noncomputable def g (f : ℕ → ℂ) (m : ℕ) : ℝ := ‖∑ n ∈ Finset.Icc 1 m, f n‖

/-- Chebyshev's `ψ` at a natural number. -/
noncomputable def psi (M : ℕ) : ℝ := ∑ n ∈ Finset.Icc 1 M, vonMangoldt n

/-! ### Elementary sums -/

lemma sum_log_sub_le (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (Real.log N - Real.log n) ≤ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rcases Nat.eq_zero_or_pos N with h0 | hN
    · subst h0; simp
    have hN' : (0:ℝ) < N := by exact_mod_cast hN
    rw [Finset.sum_Icc_succ_top (by omega)]
    have h1 : Real.log ((N+1 : ℕ):ℝ) - Real.log N ≤ 1 / N := by
      rw [← Real.log_div (by positivity) hN'.ne']
      have := Real.log_le_sub_one_of_pos (show (0:ℝ) < ((N+1:ℕ):ℝ)/N by positivity)
      refine this.trans (le_of_eq ?_)
      push_cast
      field_simp
    have h2 : ∑ n ∈ Finset.Icc 1 N, (Real.log ((N+1:ℕ):ℝ) - Real.log n)
        = ∑ n ∈ Finset.Icc 1 N, (Real.log N - Real.log n)
          + N * (Real.log ((N+1:ℕ):ℝ) - Real.log N) := by
      rw [show (N:ℝ) * (Real.log ((N+1:ℕ):ℝ) - Real.log N)
          = ∑ _n ∈ Finset.Icc 1 N, (Real.log ((N+1:ℕ):ℝ) - Real.log N) by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun n _ => by ring
    rw [h2, sub_self, add_zero]
    have h3 : (N:ℝ) * (Real.log ((N+1:ℕ):ℝ) - Real.log N) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left h1 hN'.le
      rwa [mul_one_div_cancel hN'.ne'] at this
    have h4 : (((N+1 : ℕ)) : ℝ) = N + 1 := by push_cast; ring
    linarith

lemma sum_divisors_swap {M : Type*} [AddCommMonoid M] (N : ℕ) (F : ℕ → ℕ → M) :
    ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, F d (n / d)
      = ∑ d ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 (N / d), F d m := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun a _ => ⟨a.2, a.1 / a.2⟩) (fun b _ => ⟨b.1 * b.2, b.1⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n, d⟩ h
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at h ⊢
    obtain ⟨⟨hn1, hnN⟩, hdn, _⟩ := h
    have hd : 0 < d := Nat.pos_of_dvd_of_pos hdn (by omega)
    have hdle : d ≤ n := Nat.le_of_dvd (by omega) hdn
    exact ⟨⟨hd, hdle.trans hnN⟩, (Nat.one_le_div_iff hd).2 hdle, Nat.div_le_div_right hnN⟩
  · rintro ⟨d, m⟩ h
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at h ⊢
    obtain ⟨⟨hd1, hdN⟩, hm1, hmN⟩ := h
    have hmul : m * d ≤ N := (Nat.le_div_iff_mul_le (by omega)).1 hmN
    have hpos : 0 < d * m := Nat.mul_pos (by omega) (by omega)
    exact ⟨⟨hpos, by rw [Nat.mul_comm]; exact hmul⟩, dvd_mul_right _ _, hpos.ne'⟩
  · rintro ⟨n, d⟩ h
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at h
    obtain ⟨_, hdn, _⟩ := h
    simp [Nat.mul_div_cancel' hdn]
  · rintro ⟨d, m⟩ h
    simp only [Finset.mem_sigma, Finset.mem_Icc] at h
    simp [Nat.mul_div_cancel_left m (show 0 < d by omega)]
  · rintro ⟨n, d⟩ _
    rfl

lemma sum_hyperbola_comm {M : Type*} [AddCommMonoid M] (N : ℕ) (F : ℕ → ℕ → M) :
    ∑ d ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 (N / d), F d n
      = ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 (N / n), F d n := by
  refine Finset.sum_comm' fun d n => ?_
  simp only [Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hd1, hdN⟩, hn1, hn⟩
    have h := (Nat.le_div_iff_mul_le (by omega : 0 < d)).1 hn
    have hnN : n ≤ N := le_trans (Nat.le_mul_of_pos_right n (by omega)) h
    refine ⟨⟨hd1, (Nat.le_div_iff_mul_le (by omega)).2 ?_⟩, hn1, hnN⟩
    rwa [Nat.mul_comm]
  · rintro ⟨⟨hd1, hd⟩, hn1, hnN⟩
    have h := (Nat.le_div_iff_mul_le (by omega : 0 < n)).1 hd
    have hdN : d ≤ N := le_trans (Nat.le_mul_of_pos_right d (by omega)) h
    refine ⟨⟨hd1, hdN⟩, hn1, (Nat.le_div_iff_mul_le (by omega)).2 ?_⟩
    rwa [Nat.mul_comm]

lemma abel_sum (u : ℕ → ℝ) (hu : u 0 = 0) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (u n - u (n-1)) / n
      = u N / N + ∑ n ∈ Finset.Ico 1 N, u n * (1 / (n:ℝ) - 1 / ((n:ℝ) + 1)) := by
  induction N with
  | zero => simp [hu]
  | succ N ih =>
    rcases Nat.eq_zero_or_pos N with h0 | hN
    · subst h0; simp [hu]
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Ico_succ_top (by omega), ih,
      Nat.add_sub_cancel]
    push_cast
    ring

lemma sum_inv_log_sq_le {x : ℝ} (hx : 3 ≤ x) (N : ℕ) (hN : 1 ≤ N) (hNx : (N:ℝ) ≤ x) :
    ∑ n ∈ Finset.Icc 1 N, 1 / ((n:ℝ) * Real.log (2*x/n) ^ 2)
      ≤ 1 + 2 / Real.log (2*x/N) := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, one_mul, div_one]
    have h1 : 1 ≤ Real.log (2*x) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have := Real.exp_one_lt_d9
      linarith
    have h2 : 1 / Real.log (2*x) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact one_le_pow₀ h1
    have h3 : 0 ≤ 2 / Real.log (2*x) := div_nonneg (by norm_num) (by linarith)
    linarith
  | succ N hN ih =>
    have hNx' : (N:ℝ) ≤ x := le_trans (by exact_mod_cast Nat.le_succ N) hNx
    have hNpos : (0:ℝ) < N := by exact_mod_cast hN
    have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
    rw [Finset.sum_Icc_succ_top (by omega)]
    refine le_trans (add_le_add_right (ih hNx') _) ?_
    push_cast at hNx ⊢
    have hx0 : (0:ℝ) < x := by linarith
    have hq : 2 ≤ 2*x/((N:ℝ)+1) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have ha0 : 0 < Real.log (2*x/((N:ℝ)+1)) := Real.log_pos (by linarith)
    have hq' : 2 ≤ 2*x/(N:ℝ) := by
      rw [le_div_iff₀ hNpos]
      linarith
    have hb0 : 0 < Real.log (2*x/(N:ℝ)) := Real.log_pos (by linarith)
    have h1 : 1 ≤ (Real.log (2*x/(N:ℝ)) - Real.log (2*x/((N:ℝ)+1))) * ((N:ℝ)+1) := by
      have h := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < ((N:ℝ)+1)/N by positivity)
      have e1 : 1 - (((N:ℝ)+1)/N)⁻¹ = 1/((N:ℝ)+1) := by
        rw [inv_div]
        field_simp
      have e2 : Real.log (((N:ℝ)+1)/N)
          = Real.log (2*x/(N:ℝ)) - Real.log (2*x/((N:ℝ)+1)) := by
        rw [← Real.log_div (by positivity) (by positivity)]
        congr 1
        field_simp
        ring
      rw [e1, e2, div_le_iff₀ (by positivity)] at h
      exact h
    have hb2 : Real.log (2*x/(N:ℝ)) ≤ 2 * Real.log (2*x/((N:ℝ)+1)) := by
      have e : 2 * Real.log (2*x/((N:ℝ)+1)) = Real.log ((2*x/((N:ℝ)+1))^2) := by
        rw [Real.log_pow]
        norm_num
      rw [e]
      refine Real.log_le_log (by positivity) ?_
      rw [div_pow, div_le_div_iff₀ hNpos (by positivity)]
      have h2 : ((N:ℝ)+1)^2 ≤ 2*x*N := by
        have h3 : ((N:ℝ)+1) * ((N:ℝ)+1) ≤ x * (2*N) :=
          mul_le_mul hNx (by linarith) (by positivity) hx0.le
        nlinarith
      have h4 := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 2*x by positivity)
      nlinarith
    have key : 1 / (((N:ℝ)+1) * Real.log (2*x/((N:ℝ)+1)) ^ 2)
        ≤ 2 / Real.log (2*x/((N:ℝ)+1)) - 2 / Real.log (2*x/(N:ℝ)) := by
      rw [div_sub_div _ _ ha0.ne' hb0.ne',
        div_le_div_iff₀ (by positivity) (mul_pos ha0 hb0)]
      have h5 := mul_le_mul_of_nonneg_left h1
        (show (0:ℝ) ≤ 2 * Real.log (2*x/((N:ℝ)+1)) ^ 2 by positivity)
      have h6 := mul_le_mul_of_nonneg_left hb2 ha0.le
      nlinarith [h5, h6]
    linarith

/-! ### The prime number theorem input -/

lemma psi_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 1 ≤ y → |psi ⌊y⌋₊ - y| ≤ C * y / Real.log (2*y) ^ 2 := by
  obtain ⟨C₀, hC₀, h⟩ := halaszPNTError
  refine ⟨max (4*C₀) 16, lt_of_lt_of_le (by norm_num) (le_max_right _ _), fun y hy => ?_⟩
  have hl2 : 0 < Real.log (2*y) := Real.log_pos (by linarith)
  have hy0 : 0 < y := by linarith
  rcases le_or_lt 3 y with h3 | h3
  · have hly : 0 < Real.log y := Real.log_pos (by linarith)
    have h1 : Real.log (2*y) ≤ 2 * Real.log y := by
      rw [Real.log_mul (by norm_num) hy0.ne', two_mul]
      exact add_le_add_right (Real.log_le_log (by norm_num) (by linarith)) _
    have h2 : Real.log (2*y)^2 ≤ 4 * Real.log y^2 := by
      have := pow_le_pow_left₀ hl2.le h1 2
      linarith [this, show (2 * Real.log y)^2 = 4 * Real.log y^2 by ring]
    refine (h y h3).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc C₀ * y * Real.log (2*y)^2 ≤ C₀ * y * (4 * Real.log y^2) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (4 * C₀) * y * Real.log y^2 := by ring
      _ ≤ max (4*C₀) 16 * y * Real.log y^2 := by
          gcongr
          exact le_max_left _ _
  · have hM : ⌊y⌋₊ ≤ 2 := by
      have : ⌊y⌋₊ < 3 := (Nat.floor_lt hy0.le).2 (by exact_mod_cast h3)
      omega
    have hpsi0 : 0 ≤ psi ⌊y⌋₊ := Finset.sum_nonneg fun _ _ => vonMangoldt_nonneg
    have hpsi2 : psi ⌊y⌋₊ ≤ 2 := by
      have hlog2 : Real.log 2 ≤ 1 := by
        have := Real.log_two_lt_d9
        linarith
      have h1 : psi ⌊y⌋₊ ≤ ∑ _n ∈ Finset.Icc 1 ⌊y⌋₊, (1:ℝ) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hn2 : n ≤ 2 := (Finset.mem_Icc.1 hn).2.trans hM
        have hn1 := (Finset.mem_Icc.1 hn).1
        exact vonMangoldt_le_log.trans (le_trans
          (Real.log_le_log (by exact_mod_cast hn1) (by exact_mod_cast hn2)) hlog2)
      refine h1.trans ?_
      simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
      exact_mod_cast hM
    have h6 : Real.log (2*y) ≤ 2 := by
      rw [Real.log_le_iff_le_exp (by linarith)]
      have h1 : (2.7:ℝ) ≤ Real.exp 1 := by
        have := Real.exp_one_gt_d9
        linarith
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith
    have h4 : Real.log (2*y)^2 ≤ 4 := by nlinarith
    have habs : |psi ⌊y⌋₊ - y| ≤ 4 := abs_le.2 ⟨by linarith, by linarith⟩
    refine habs.trans ?_
    rw [le_div_iff₀ (by positivity)]
    have h16 : (16:ℝ) ≤ max (4*C₀) 16 := le_max_right _ _
    have h7 := mul_le_mul h16 hy zero_le_one (le_trans (by norm_num) h16)
    linarith

/-! ### Multiplicativity at the primes and at the prime powers -/

lemma norm_sum_prime_le (f : ℕ → ℂ) (hf : IsMultiplicative f)
    (hb : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) {p : ℕ} (hp : p.Prime) (M : ℕ) :
    ‖∑ m ∈ Finset.Icc 1 M, f (p * m)‖
      ≤ ‖∑ m ∈ Finset.Icc 1 M, f m‖ + 2 * ((M / p : ℕ) : ℝ) := by
  have hsplit : ∑ m ∈ Finset.Icc 1 M, f (p * m)
      = f p * (∑ m ∈ Finset.Icc 1 M, f m)
        + ∑ m ∈ Finset.Icc 1 M, (f (p*m) - f p * f m) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => by ring
  have herr : ‖∑ m ∈ Finset.Icc 1 M, (f (p*m) - f p * f m)‖
      ≤ ∑ m ∈ Finset.Icc 1 M, if p ∣ m then (2:ℝ) else 0 := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
    have hm1 : 1 ≤ m := (Finset.mem_Icc.1 hm).1
    split_ifs with h
    · have h1 : ‖f (p*m)‖ ≤ 1 := hb _ (Nat.mul_pos hp.pos (by omega))
      have h2 : ‖f p * f m‖ ≤ 1 := by
        rw [norm_mul]
        exact mul_le_one₀ (hb p hp.one_lt.le) (norm_nonneg _) (hb m hm1)
      exact (norm_sub_le _ _).trans (by linarith)
    · rw [hf.2 p m hp.one_lt.le hm1 ((Nat.Prime.coprime_iff_not_dvd hp).2 h)]
      simp
  have hcount : (∑ m ∈ Finset.Icc 1 M, if p ∣ m then (2:ℝ) else 0)
      = 2 * ((M / p : ℕ) : ℝ) := by
    have hI : Finset.Icc 1 M = Finset.Ioc 0 M := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_Ioc]
      omega
    rw [← Finset.sum_filter, Finset.sum_const, hI, Nat.Ioc_filter_dvd_card_eq_div,
      nsmul_eq_mul, mul_comm]
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ (herr.trans hcount.le))
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hb p hp.one_lt.le)

lemma prime_sum_le (N : ℕ) :
    ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log p / (p:ℝ)^2
      ≤ 2 * ∑' n : ℕ, 1 / (n:ℝ)^(3/2:ℝ) := by
  have hs : Summable (fun n : ℕ => 1 / (n:ℝ)^(3/2:ℝ)) :=
    Real.summable_one_div_nat_rpow.2 (by norm_num)
  have h1 : ∀ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
      Real.log p / (p:ℝ)^2 ≤ 2 * (1 / (p:ℝ)^(3/2:ℝ)) := by
    intro p hp
    have hp0 : (0:ℝ) < p := by exact_mod_cast (Finset.mem_filter.1 hp).2.pos
    have hsq : 0 < Real.sqrt p := Real.sqrt_pos.2 hp0
    have hlog : Real.log p ≤ 2 * Real.sqrt p := by
      have := Real.log_le_sub_one_of_pos hsq
      rw [Real.log_sqrt hp0.le] at this
      linarith
    have hpow : (p:ℝ)^(3/2:ℝ) = (p:ℝ)^2 / Real.sqrt p := by
      rw [Real.sqrt_eq_rpow, show (3/2:ℝ) = 2 - 1/2 by norm_num, Real.rpow_sub hp0]
      norm_num
    rw [hpow, one_div_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hlog (by positivity)
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact sum_le_tsum _ (fun i _ => by positivity) hs

lemma comp_sum_le (N : ℕ) :
    ∑ d ∈ (Finset.Icc 1 N).filter (fun d => ¬ d.Prime), vonMangoldt d / (d:ℝ)
      ≤ 2 * ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log p / (p:ℝ)^2 := by
  set P := (Finset.Icc 1 N).filter Nat.Prime with hP
  set A := (Finset.Icc 1 N).filter (fun d => ¬ d.Prime ∧ IsPrimePow d) with hA
  have h1 : ∑ d ∈ (Finset.Icc 1 N).filter (fun d => ¬ d.Prime), vonMangoldt d / (d:ℝ)
      = ∑ d ∈ A, vonMangoldt d / (d:ℝ) := by
    refine (Finset.sum_subset ?_ ?_).symm
    · intro d hd
      rw [hA, Finset.mem_filter] at hd
      exact Finset.mem_filter.2 ⟨hd.1, hd.2.1⟩
    · intro d hd hdA
      rw [Finset.mem_filter] at hd
      have : ¬ IsPrimePow d := fun h => hdA (by
        rw [hA, Finset.mem_filter]
        exact ⟨hd.1, hd.2, h⟩)
      rw [vonMangoldt_eq_zero_iff.2 this, zero_div]
  have h2 : A ⊆ (P ×ˢ Finset.Icc 2 N).image (fun q => q.1 ^ q.2) := by
    intro d hd
    rw [hA, Finset.mem_filter, Finset.mem_Icc] at hd
    obtain ⟨⟨_, hdN⟩, hnp, hpp⟩ := hd
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff d).1 hpp
    have hk2 : 2 ≤ k := by
      rcases Nat.lt_or_ge k 2 with h | h
      · have : k = 1 := by omega
        subst this
        exact absurd (by rwa [pow_one]) hnp
      · exact h
    have hpN : p ≤ N := (Nat.le_self_pow (by omega) p).trans hdN
    have hkN : k ≤ N := by
      have h3 : k < p ^ k := Nat.lt_pow_self hp.one_lt
      omega
    refine Finset.mem_image.2 ⟨(p, k), Finset.mem_product.2 ⟨?_, ?_⟩, rfl⟩
    · rw [hP, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hp.one_lt.le, hpN⟩, hp⟩
    · exact Finset.mem_Icc.2 ⟨hk2, hkN⟩
  have hnn : ∀ d : ℕ, 0 ≤ vonMangoldt d / (d:ℝ) := fun d =>
    div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _)
  rw [h1]
  refine (Finset.sum_le_sum_of_subset_of_nonneg h2 (fun d _ _ => hnn d)).trans ?_
  refine (Finset.sum_image_le_of_nonneg (fun d _ => hnn d)).trans ?_
  rw [Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  have hpp : p.Prime := (Finset.mem_filter.1 hp).2
  have hp0 : (0:ℝ) < p := by exact_mod_cast hpp.pos
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hpp.two_le
  have hr : (1:ℝ)/p ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hp2
  have hr0 : (0:ℝ) ≤ 1/p := by positivity
  have hterm : ∀ k ∈ Finset.Icc 2 N,
      vonMangoldt (p ^ k) / (((p ^ k : ℕ)) : ℝ) = Real.log p * (1/(p:ℝ))^k := by
    intro k hk
    have hk0 : k ≠ 0 := by
      have := (Finset.mem_Icc.1 hk).1
      omega
    rw [vonMangoldt_apply_pow hk0, vonMangoldt_apply_prime hpp, one_div_pow]
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hgeom : ∑ k ∈ Finset.Icc 2 N, (1/(p:ℝ))^k ≤ 2 * (1/(p:ℝ))^2 := by
    have hI : Finset.Icc 2 N = Finset.Ico 2 (N+1) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [hI]
    refine (geom_sum_Ico_le_of_lt_one hr0 (by linarith)).trans ?_
    rw [div_le_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ 2 * (1 - 1/p) by linarith)
      (sq_nonneg (1/(p:ℝ)))
    linarith
  refine (mul_le_mul_of_nonneg_left hgeom (Real.log_natCast_nonneg p)).trans (le_of_eq ?_)
  rw [one_div_pow]
  ring

/-! ### Properties of `g` -/

lemma g_le (f : ℕ → ℂ) (hb : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) (m : ℕ) : g f m ≤ m := by
  refine (norm_sum_le _ _).trans ?_
  have : ∑ n ∈ Finset.Icc 1 m, ‖f n‖ ≤ ∑ _n ∈ Finset.Icc 1 m, (1:ℝ) :=
    Finset.sum_le_sum fun n hn => hb n (Finset.mem_Icc.1 hn).1
  refine this.trans (le_of_eq ?_)
  simp

lemma abs_delta (f : ℕ → ℂ) (hb : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    |g f n - g f (n-1)| ≤ 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n-1, by omega⟩
  rw [Nat.add_sub_cancel]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [Finset.sum_Icc_succ_top (by omega), add_sub_cancel_left]
  exact hb _ hn

lemma g_telescope (f : ℕ → ℂ) (M : ℕ) :
    g f M = ∑ n ∈ Finset.Icc 1 M, (g f n - g f (n-1)) := by
  induction M with
  | zero => simp [g]
  | succ M ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ← ih, Nat.add_sub_cancel]
    ring

lemma g_div_sq_le_one (f : ℕ → ℂ) (hb : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) {y : ℝ} (hy : 1 ≤ y) :
    g f ⌊y⌋₊ / y^2 ≤ 1 := by
  rw [div_le_one (by positivity)]
  calc g f ⌊y⌋₊ ≤ (⌊y⌋₊ : ℝ) := g_le f hb _
    _ ≤ y := Nat.floor_le (by linarith)
    _ ≤ y^2 := le_self_pow₀ hy two_ne_zero

lemma integrable_g (f : ℕ → ℂ) (hb : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) {a b : ℝ} (ha : 1 ≤ a)
    (hab : a ≤ b) : IntervalIntegrable (fun y => g f ⌊y⌋₊ / y^2) volume a b := by
  refine (intervalIntegrable_const (c := (1:ℝ))).mono_fun' ?_ ?_
  · have hm : Measurable (fun y : ℝ => g f ⌊y⌋₊) :=
      (measurable_from_nat (f := g f)).comp Nat.measurable_floor
    exact (hm.div (measurable_id.pow_const 2)).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_uIoc).2 (Filter.Eventually.of_forall fun y hy => ?_)
    rw [Set.uIoc_of_le hab] at hy
    have hy1 : 1 ≤ y := le_of_lt (lt_of_le_of_lt ha hy.1)
    have h0 : 0 ≤ g f ⌊y⌋₊ / y^2 := div_nonneg (norm_nonneg _) (sq_nonneg _)
    change ‖g f ⌊y⌋₊ / y^2‖ ≤ 1
    rw [Real.norm_of_nonneg h0]
    exact g_div_sq_le_one f hb hy1

lemma integral_piece (f : ℕ → ℂ) {n : ℕ} (hn : 1 ≤ n) :
    ∫ y in (n:ℝ)..((n:ℝ)+1), g f ⌊y⌋₊ / y^2 = g f n * (1/(n:ℝ) - 1/((n:ℝ)+1)) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have h1 : ∫ y in (n:ℝ)..((n:ℝ)+1), g f ⌊y⌋₊ / y^2
      = ∫ y in (n:ℝ)..((n:ℝ)+1), g f n * y ^ (-2 : ℤ) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(Set.countable_singleton ((n:ℝ)+1)).ae_not_mem volume] with y hy hmem
    rw [Set.uIoc_of_le (by linarith)] at hmem
    have hfl : ⌊y⌋₊ = n := by
      rw [Nat.floor_eq_iff (by linarith [hmem.1])]
      exact ⟨hmem.1.le, lt_of_le_of_ne hmem.2 hy⟩
    rw [hfl, zpow_neg, div_eq_mul_inv]
    norm_cast
  have h2 : (-2 : ℤ) ≠ -1 := by norm_num
  have h3 : (0:ℝ) ∉ Set.uIcc (n:ℝ) ((n:ℝ)+1) := by
    rw [Set.uIcc_of_le (by linarith)]
    exact fun h => absurd h.1 (not_le.2 hn0)
  rw [h1, intervalIntegral.integral_const_mul, integral_zpow (Or.inr ⟨h2, h3⟩)]
  have e : (-2 : ℤ) + 1 = -1 := by norm_num
  rw [e, zpow_neg_one, zpow_neg_one]
  push_cast
  ring

lemma sum_le_integral (f : ℕ → ℂ) (hb : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) {x : ℝ} (hx : 3 ≤ x)
    {N : ℕ} (hN : 1 ≤ N) (hNx : (N:ℝ) ≤ x) :
    ∑ n ∈ Finset.Ico 1 N, g f n * (1/(n:ℝ) - 1/((n:ℝ)+1))
      ≤ 1 + ∫ y in (2:ℝ)..x, g f ⌊y⌋₊ / y^2 := by
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have h1 : ∑ n ∈ Finset.Ico 1 N, g f n * (1/(n:ℝ) - 1/((n:ℝ)+1))
      = ∫ y in (1:ℝ)..(N:ℝ), g f ⌊y⌋₊ / y^2 := by
    have hint : ∀ k ∈ Set.Ico 1 N,
        IntervalIntegrable (fun y => g f ⌊y⌋₊ / y^2) volume (k:ℝ) ((k+1 : ℕ) : ℝ) := by
      intro k hk
      exact integrable_g f hb (by exact_mod_cast hk.1) (by exact_mod_cast Nat.le_succ k)
    have h := intervalIntegral.sum_integral_adjacent_intervals_Ico (a := fun k : ℕ => (k:ℝ))
      hN hint
    simp only [Nat.cast_one] at h
    rw [← h]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Nat.cast_add, Nat.cast_one]
    exact (integral_piece f (Finset.mem_Ico.1 hn).1).symm
  rw [h1]
  have h2 : ∫ y in (1:ℝ)..(N:ℝ), g f ⌊y⌋₊ / y^2 ≤ ∫ y in (1:ℝ)..x, g f ⌊y⌋₊ / y^2 :=
    intervalIntegral.integral_mono_interval le_rfl hN1 hNx
      (Filter.Eventually.of_forall fun y => div_nonneg (norm_nonneg _) (sq_nonneg _))
      (integrable_g f hb le_rfl (by linarith))
  have h3 : (∫ y in (1:ℝ)..2, g f ⌊y⌋₊ / y^2) + (∫ y in (2:ℝ)..x, g f ⌊y⌋₊ / y^2)
      = ∫ y in (1:ℝ)..x, g f ⌊y⌋₊ / y^2 :=
    intervalIntegral.integral_add_adjacent_intervals
      (integrable_g f hb le_rfl (by norm_num)) (integrable_g f hb (by norm_num) (by linarith))
  have h4 : ∫ y in (1:ℝ)..2, g f ⌊y⌋₊ / y^2 ≤ 1 := by
    have h := intervalIntegral.integral_mono_on (by norm_num : (1:ℝ) ≤ 2)
      (integrable_g f hb le_rfl (by norm_num)) intervalIntegrable_const
      (fun y (hy : y ∈ Set.Icc (1:ℝ) 2) => g_div_sq_le_one f hb hy.1)
    refine h.trans (le_of_eq ?_)
    rw [intervalIntegral.integral_const]
    norm_num
  linarith

end MeanLog

open MeanLog

/-- **Granville–Soundararajan, Lemma 2.1**. -/
theorem halaszMeanLog : HalaszMeanLogStatement := by
  obtain ⟨C₁, hC₁, hpsi⟩ := psi_bound
  set T : ℝ := ∑' n : ℕ, 1 / (n:ℝ)^(3/2:ℝ) with hT
  have hT0 : 0 ≤ T := tsum_nonneg fun n => by positivity
  refine ⟨4*C₁ + 8*T + 3, by positivity, fun f hf hb x hx => ?_⟩
  have hpart : ∀ y : ℝ, ‖halaszPartialSum f y‖ = g f ⌊y⌋₊ := fun y => rfl
  simp only [hpart]
  set N := ⌊x⌋₊ with hNdef
  have hN3 : 3 ≤ N := Nat.le_floor (by exact_mod_cast hx)
  have hNx : (N:ℝ) ≤ x := Nat.floor_le (by linarith)
  have hNpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  set I := ∫ y in (2:ℝ)..x, g f ⌊y⌋₊ / y^2 with hI
  have h1 : g f N * Real.log x ≤ ‖∑ n ∈ Finset.Icc 1 N, f n * (Real.log n : ℂ)‖ + x := by
    have hsplit : (∑ n ∈ Finset.Icc 1 N, f n) * (Real.log x : ℂ)
        = ∑ n ∈ Finset.Icc 1 N, f n * (Real.log n : ℂ)
          + ∑ n ∈ Finset.Icc 1 N, f n * ((Real.log x - Real.log n : ℝ) : ℂ) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun n _ => by push_cast; ring
    have hrest : ‖∑ n ∈ Finset.Icc 1 N, f n * ((Real.log x - Real.log n : ℝ) : ℂ)‖ ≤ x := by
      have hle : ∀ n ∈ Finset.Icc 1 N, ‖f n * ((Real.log x - Real.log n : ℝ) : ℂ)‖
          ≤ Real.log x - Real.log n := by
        intro n hn
        have hn1 := (Finset.mem_Icc.1 hn).1
        have hnx : (n:ℝ) ≤ x := le_trans (by exact_mod_cast (Finset.mem_Icc.1 hn).2) hNx
        have hnonneg : 0 ≤ Real.log x - Real.log n :=
          sub_nonneg.2 (Real.log_le_log (by exact_mod_cast hn1) hnx)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnonneg]
        exact mul_le_of_le_one_left hnonneg (hb n hn1)
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hle).trans ?_)
      have hsum : ∑ n ∈ Finset.Icc 1 N, (Real.log x - Real.log n)
          = N * (Real.log x - Real.log N)
            + ∑ n ∈ Finset.Icc 1 N, (Real.log N - Real.log n) := by
        rw [show (N:ℝ) * (Real.log x - Real.log N)
            = ∑ _n ∈ Finset.Icc 1 N, (Real.log x - Real.log N) by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun n _ => by ring
      have hmain : (N:ℝ) * (Real.log x - Real.log N) ≤ x - N := by
        have h := Real.log_le_sub_one_of_pos (show 0 < x / N from div_pos (by linarith) hNpos)
        rw [Real.log_div (by linarith) hNpos.ne'] at h
        have := mul_le_mul_of_nonneg_left h hNpos.le
        have e : (N:ℝ) * (x / N - 1) = x - N := by field_simp
        linarith
      have := sum_log_sub_le N
      linarith
    have hnorm : ‖(∑ n ∈ Finset.Icc 1 N, f n) * (Real.log x : ℂ)‖ = g f N * Real.log x := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlogx.le]
      rfl
    rw [← hnorm, hsplit]
    exact (norm_add_le _ _).trans (add_le_add_left hrest _)
  have hL : ∑ n ∈ Finset.Icc 1 N, f n * (Real.log n : ℂ)
      = ∑ d ∈ Finset.Icc 1 N, (vonMangoldt d : ℂ) * ∑ m ∈ Finset.Icc 1 (N / d), f (d * m) := by
    simp_rw [Finset.mul_sum]
    rw [← sum_divisors_swap N (fun d m => (vonMangoldt d : ℂ) * f (d * m))]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← vonMangoldt_sum, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd), mul_comm]
  have h3 : ‖∑ n ∈ Finset.Icc 1 N, f n * (Real.log n : ℂ)‖
      ≤ ∑ d ∈ Finset.Icc 1 N, vonMangoldt d * g f (N / d) + 8 * N * T := by
    rw [hL]
    refine (norm_sum_le _ _).trans ?_
    have hd : ∀ d ∈ Finset.Icc 1 N,
        ‖(vonMangoldt d : ℂ) * ∑ m ∈ Finset.Icc 1 (N / d), f (d * m)‖
          ≤ vonMangoldt d * g f (N / d)
            + (if d.Prime then 2 * (N:ℝ) * (Real.log d / (d:ℝ)^2)
                else (N:ℝ) * (vonMangoldt d / d)) := by
      intro d hd
      have hd1 := (Finset.mem_Icc.1 hd).1
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
      split_ifs with hp
      · have h := norm_sum_prime_le f hf hb hp (N / d)
        rw [vonMangoldt_apply_prime hp]
        have hl : 0 ≤ Real.log d := Real.log_natCast_nonneg d
        have hc : (((N / d / d : ℕ)) : ℝ) ≤ (N:ℝ) / (d:ℝ)^2 := by
          rw [Nat.div_div_eq_div_mul]
          refine Nat.cast_div_le.trans (le_of_eq ?_)
          push_cast
          ring
        have h' : ‖∑ m ∈ Finset.Icc 1 (N / d), f (d * m)‖
            ≤ g f (N/d) + 2 * ((N:ℝ)/(d:ℝ)^2) := by
          refine h.trans ?_
          unfold g
          linarith
        refine (mul_le_mul_of_nonneg_left h' hl).trans (le_of_eq ?_)
        ring
      · have h' : ‖∑ m ∈ Finset.Icc 1 (N / d), f (d * m)‖ ≤ (N:ℝ)/d := by
          refine (norm_sum_le _ _).trans ?_
          have : ∑ m ∈ Finset.Icc 1 (N / d), ‖f (d * m)‖
              ≤ ∑ _m ∈ Finset.Icc 1 (N / d), (1:ℝ) :=
            Finset.sum_le_sum fun m hm => hb _ (Nat.mul_pos hd1 (Finset.mem_Icc.1 hm).1)
          refine this.trans ?_
          simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
          exact Nat.cast_div_le
        have hg : 0 ≤ g f (N/d) := norm_nonneg _
        refine (mul_le_mul_of_nonneg_left (h'.trans (le_add_of_nonneg_left hg))
          vonMangoldt_nonneg).trans (le_of_eq ?_)
        ring
    refine (Finset.sum_le_sum hd).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_ite, ← Finset.mul_sum, ← Finset.mul_sum]
    have hP := prime_sum_le N
    have hQ := comp_sum_le N
    rw [← hT] at hP
    have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg _
    have : 2 * (N:ℝ) * (∑ d ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log d / (d:ℝ)^2)
        + N * (∑ d ∈ (Finset.Icc 1 N).filter (fun d => ¬ d.Prime), vonMangoldt d / d)
          ≤ 8 * N * T := by
      have a1 := mul_le_mul_of_nonneg_left hP (show (0:ℝ) ≤ 2 * N by positivity)
      have a2 := mul_le_mul_of_nonneg_left
        (hQ.trans (mul_le_mul_of_nonneg_left hP zero_le_two)) hN0
      linarith
    linarith
  have h4 : ∑ d ∈ Finset.Icc 1 N, vonMangoldt d * g f (N / d)
      = ∑ n ∈ Finset.Icc 1 N, (g f n - g f (n-1)) * psi (N / n) := by
    calc ∑ d ∈ Finset.Icc 1 N, vonMangoldt d * g f (N / d)
        = ∑ d ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 (N / d),
            vonMangoldt d * (g f n - g f (n-1)) := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [← Finset.mul_sum, ← g_telescope]
      _ = ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 (N / n),
            vonMangoldt d * (g f n - g f (n-1)) :=
          sum_hyperbola_comm N (fun d n => vonMangoldt d * (g f n - g f (n-1)))
      _ = ∑ n ∈ Finset.Icc 1 N, (g f n - g f (n-1)) * psi (N / n) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [← Finset.sum_mul, mul_comm]
          rfl
  have h5 : ∑ n ∈ Finset.Icc 1 N, (g f n - g f (n-1)) * psi (N / n)
      ≤ x * ∑ n ∈ Finset.Icc 1 N, (g f n - g f (n-1)) / n
        + C₁ * x * ∑ n ∈ Finset.Icc 1 N, 1 / ((n:ℝ) * Real.log (2*x/n)^2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun n hn => ?_
    have hn1 := (Finset.mem_Icc.1 hn).1
    have hnx : (n:ℝ) ≤ x := le_trans (by exact_mod_cast (Finset.mem_Icc.1 hn).2) hNx
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn1
    have hy : 1 ≤ x / n := (one_le_div hn0).2 hnx
    have hfl : ⌊x / n⌋₊ = N / n := by rw [Nat.floor_div_nat]
    have h := hpsi (x/n) hy
    rw [hfl] at h
    have hδ : |g f n - g f (n-1)| ≤ 1 := abs_delta f hb hn1
    have hsplit : (g f n - g f (n-1)) * psi (N/n)
        = (g f n - g f (n-1)) * (x/n) + (g f n - g f (n-1)) * (psi (N/n) - x/n) := by ring
    have herr : (g f n - g f (n-1)) * (psi (N/n) - x/n)
        ≤ C₁ * (x/n) / Real.log (2*(x/n))^2 := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hδ).trans h
    rw [hsplit]
    refine add_le_add (le_of_eq (by ring)) (herr.trans (le_of_eq ?_))
    rw [← mul_div_assoc 2 x]
    ring
  have h6 : ∑ n ∈ Finset.Icc 1 N, (g f n - g f (n-1)) / n ≤ 2 + I := by
    rw [abel_sum (g f) (by simp [g]) N]
    have a1 : g f N / N ≤ 1 := (div_le_one hNpos).2 (g_le f hb N)
    have a2 := sum_le_integral f hb hx (show 1 ≤ N by omega) hNx
    rw [← hI] at a2
    linarith
  have h7 : ∑ n ∈ Finset.Icc 1 N, 1 / ((n:ℝ) * Real.log (2*x/n)^2) ≤ 4 := by
    refine (sum_inv_log_sq_le hx N (by omega) hNx).trans ?_
    have hq : 2 ≤ 2*x/(N:ℝ) := by
      rw [le_div_iff₀ hNpos]
      linarith
    have hl : Real.log 2 ≤ Real.log (2*x/N) := Real.log_le_log (by norm_num) hq
    have hl2 := Real.log_two_gt_d9
    have : 2 / Real.log (2*x/N) ≤ 3 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith
  have key : g f N * Real.log x ≤ x * I + (4*C₁ + 8*T + 3) * x := by
    have a1 := mul_le_mul_of_nonneg_left h6 (show (0:ℝ) ≤ x by linarith)
    have a2 := mul_le_mul_of_nonneg_left h7 (show (0:ℝ) ≤ C₁ * x from
      mul_nonneg hC₁.le (by linarith))
    have a3 : 8 * (N:ℝ) * T ≤ 8 * x * T :=
      mul_le_mul_of_nonneg_right (by linarith) hT0
    linarith
  have e : x / Real.log x * I + (4*C₁+8*T+3) * x / Real.log x
      = (x * I + (4*C₁+8*T+3)*x) / Real.log x := by ring
  rw [e, le_div_iff₀ hlogx]
  exact key

end ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux
