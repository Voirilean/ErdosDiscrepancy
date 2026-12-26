import Mathlib
import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.Preliminaries

/-!
# Halász auxiliary definitions

Definitions and elementary properties for the Halász mean-value theorem, following
Granville--Soundararajan, *Decay of mean-values of multiplicative functions*
(`arXiv:math/9911246`), §1 and §4.

For a multiplicative function `f` and a real cutoff `x`, the paper considers the
truncated multiplicative function `f̃`, defined on prime powers by
`f̃(p^k) = f(p^k)` for `p ≤ x` and `f̃(p^k) = 0` for `p > x`, and the finite Euler product
`F(s) = ∏_{p ≤ x} (1 + f(p) p^{-s} + f(p^2) p^{-2s} + ...)`.
We formalise the finite Euler product, the truncated function, the associated Dirichlet
series, partial sums and sup norms, and prove that the Euler product equals the
Dirichlet series of the truncated function on `Re s > 0`, together with the basic
multiplicativity, norm bound and differentiability properties.
-/

noncomputable section

open scoped Classical BigOperators
open ErdosDiscrepancy.Specs.Statements

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux

/-- The primes `p ≤ x` (as a `Finset ℕ`). -/
def halaszPrimes (x : ℝ) : Finset ℕ :=
  (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime

/-- Membership in `halaszPrimes x`: `p` is a prime with `p ≤ x`. -/
theorem mem_halaszPrimes {x : ℝ} {p : ℕ} :
    p ∈ halaszPrimes x ↔ Nat.Prime p ∧ (p : ℝ) ≤ x := by
  unfold halaszPrimes
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h2, hle⟩, hp⟩
    refine ⟨hp, ?_⟩
    have hx0 : 0 ≤ x := by
      have hpos : 0 < ⌊x⌋₊ := lt_of_lt_of_le (by norm_num : (0 : ℕ) < 2)
        (le_trans hp.two_le hle)
      have hx1 : 1 ≤ x := Nat.floor_pos.mp hpos
      linarith
    exact (Nat.le_floor_iff hx0).mp hle
  · rintro ⟨hp, hx⟩
    have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg p) hx
    refine ⟨⟨hp.two_le, ?_⟩, hp⟩
    exact (Nat.le_floor_iff hx0).mpr hx

/-- The prime power `p^k`. -/
def halaszPrimePow (p k : ℕ) : ℕ := p ^ k

/-- The `n`-th Dirichlet kernel `n^{-s}` (with value `0` at `n = 0`, matching the convention
that all Dirichlet series are indexed by positive integers). -/
def halaszNPow (n : ℕ) (s : ℂ) : ℂ :=
  if n = 0 then 0 else (n : ℂ) ^ (-s)

@[simp] theorem halaszNPow_zero (s : ℂ) : halaszNPow 0 s = 0 := by
  simp [halaszNPow]

@[simp] theorem halaszNPow_one (s : ℂ) : halaszNPow 1 s = 1 := by
  simp [halaszNPow]

@[simp] theorem halaszNPow_eq_cpow {n : ℕ} (hn : n ≠ 0) (s : ℂ) :
    halaszNPow n s = (n : ℂ) ^ (-s) := by
  simp [halaszNPow, hn]

/-- The `k`-th term `f(p^k) p^{-ks}` of the local Euler factor (`1` for `k = 0`). -/
def halaszLocalTerm (f : ℕ → ℂ) (p : ℕ) (s : ℂ) (k : ℕ) : ℂ :=
  if k = 0 then 1 else f (halaszPrimePow p k) * halaszNPow (halaszPrimePow p k) s

/-- The local Euler factor `1 + ∑_{k ≥ 1} f(p^k) p^{-ks}`. -/
def halaszLocalFactor (f : ℕ → ℂ) (p : ℕ) (s : ℂ) : ℂ :=
  ∑' k : ℕ, halaszLocalTerm f p s k

/-- The finite Euler product `F(s) = ∏_{p ≤ x} (1 + ∑_{k ≥ 1} f(p^k) p^{-ks})`. -/
def halaszEulerProduct (f : ℕ → ℂ) (x : ℝ) (s : ℂ) : ℂ :=
  ∏ p ∈ halaszPrimes x, halaszLocalFactor f p s

/-- Multiplicative truncation of `f` to the primes in a finite set `P`:
`f_P(n) = ∏_{p^k || n, p ∈ P} f(p^k)` if every prime divisor of `n` lies in `P`,
and `0` otherwise. -/
def truncatedBy (P : Finset ℕ) (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n = 0 then 0
  else if ∀ p ∈ n.primeFactors, p ∈ P then
    ∏ p ∈ n.primeFactors, f (p ^ n.factorization p)
  else 0

/-- The truncated multiplicative function `f̃` of Granville--Soundararajan §4:
`f̃(p^k) = f(p^k)` for `p ≤ x` and `f̃(p^k) = 0` for `p > x`, extended multiplicatively. -/
def halaszTruncatedFunction (f : ℕ → ℂ) (x : ℝ) (n : ℕ) : ℂ :=
  truncatedBy (halaszPrimes x) f n

/-- The general Dirichlet series `∑_{n ≥ 1} a(n) n^{-s}` (the `n = 0` term is `0`). -/
def halaszGenDS (a : ℕ → ℂ) (s : ℂ) : ℂ :=
  ∑' n : ℕ, a n * halaszNPow n s

/-- The Dirichlet series of the truncated function `f̃` associated with `f` and `x`. -/
def halaszDirichletSeries (f : ℕ → ℂ) (x : ℝ) (s : ℂ) : ℂ :=
  halaszGenDS (halaszTruncatedFunction f x) s

/-- The partial sum `∑_{n ≤ y} f(n)` (`n ≥ 1`). -/
def halaszPartialSum (f : ℕ → ℂ) (y : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n

/-- The sup norm `sup_{|t| ≤ T} |∑_{n ≥ 1} a(n) n^{-(σ + it)}|`. -/
def halaszSupNorm (a : ℕ → ℂ) (σ T : ℝ) : ℝ :=
  ⨆ t ∈ Set.Icc (-T) T, ‖halaszGenDS a ((σ : ℂ) + (t : ℂ) * Complex.I)‖

/-- The sup norm of an arbitrary complex function `A` on the vertical segment
`σ + i[-T,T]`. -/
def halaszSupNormFun (A : ℂ → ℂ) (σ T : ℝ) : ℝ :=
  ⨆ t ∈ Set.Icc (-T) T, ‖A ((σ : ℂ) + (t : ℂ) * Complex.I)‖

/-- The Mertens-type product `∏_{p ≤ x} (1 - 1/p)^{-1}`. -/
def halaszPrimeProduct (x : ℝ) : ℝ :=
  ∏ p ∈ halaszPrimes x, (1 - (p : ℝ)⁻¹)⁻¹

/-- The prime square reciprocal sum `∑_{p ≤ x} 1/p²`. -/
def halaszPrimeSquareSum (x : ℝ) : ℝ :=
  ∑ p ∈ halaszPrimes x, ((p : ℝ) ^ 2)⁻¹

/-! ### The Dirichlet term and local Euler factors -/

/-- One term `a(n) n^{-s}` of a Dirichlet series. -/
def halaszDirichletTerm (a : ℕ → ℂ) (s : ℂ) (n : ℕ) : ℂ :=
  a n * halaszNPow n s

theorem halaszGenDS_eq_tsum (a : ℕ → ℂ) (s : ℂ) :
    halaszGenDS a s = ∑' n : ℕ, halaszDirichletTerm a s n := rfl

@[simp] theorem halaszLocalTerm_zero (f : ℕ → ℂ) (p : ℕ) (s : ℂ) :
    halaszLocalTerm f p s 0 = 1 := by
  simp [halaszLocalTerm]

@[simp] theorem halaszLocalTerm_succ (f : ℕ → ℂ) (p : ℕ) (s : ℂ) (k : ℕ) :
    halaszLocalTerm f p s (k + 1) =
      f (halaszPrimePow p (k + 1)) * halaszNPow (halaszPrimePow p (k + 1)) s := by
  simp [halaszLocalTerm]

theorem norm_halaszNPow_of_pos {n : ℕ} (hn : 0 < n) (s : ℂ) :
    ‖halaszNPow n s‖ = (n : ℝ) ^ (-s.re) := by
  rw [halaszNPow_eq_cpow (Nat.ne_of_gt hn), Complex.norm_eq_abs]
  simpa using Complex.abs_cpow_eq_rpow_re_of_pos (x := (n : ℝ)) (Nat.cast_pos.mpr hn) (-s)

theorem norm_halaszNPow_primePow {p k : ℕ} (hp : 2 ≤ p) (s : ℂ) :
    ‖halaszNPow (p ^ k) s‖ = ((p : ℝ) ^ (-s.re)) ^ k := by
  have hp0 : 0 < p := by omega
  have hpos : 0 < p ^ k := pow_pos hp0 k
  rw [norm_halaszNPow_of_pos hpos]
  have hpk : ((p ^ k : ℕ) : ℝ) = (p : ℝ) ^ k := by norm_num [Nat.cast_pow]
  have hpnonneg : (0 : ℝ) ≤ (p : ℝ) := by positivity
  rw [hpk]
  calc
    ((p : ℝ) ^ k) ^ (-s.re)
        = ((p : ℝ) ^ (k : ℝ)) ^ (-s.re) := by rw [Real.rpow_natCast]
    _ = (p : ℝ) ^ ((k : ℝ) * (-s.re)) :=
          (Real.rpow_mul hpnonneg (k : ℝ) (-s.re)).symm
    _ = (p : ℝ) ^ ((-s.re) * (k : ℝ)) := by rw [mul_comm]
    _ = ((p : ℝ) ^ (-s.re)) ^ (k : ℝ) := Real.rpow_mul hpnonneg (-s.re) (k : ℝ)
    _ = ((p : ℝ) ^ (-s.re)) ^ k := Real.rpow_natCast _ _

theorem halaszLocalTerm_norm_le {f : ℕ → ℂ} (hf : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1)
    {p : ℕ} (hp : 2 ≤ p) {s : ℂ} (_hs : 0 < s.re) (k : ℕ) :
    ‖halaszLocalTerm f p s k‖ ≤ ((p : ℝ) ^ (-s.re)) ^ k := by
  by_cases hk : k = 0
  · subst hk
    simp [halaszLocalTerm]
  · have hk1 : 1 ≤ k := by omega
    rw [halaszLocalTerm, if_neg hk]
    simp only [halaszPrimePow]
    rw [norm_mul, norm_halaszNPow_primePow hp s]
    have hpk1 : 1 ≤ p ^ k := Nat.succ_le_of_lt (pow_pos (by omega : 0 < p) k)
    have hfbound : ‖f (p ^ k)‖ ≤ 1 := hf (p ^ k) hpk1
    have hnonneg : 0 ≤ ((p : ℝ) ^ (-s.re)) ^ k := by positivity
    calc
      ‖f (p ^ k)‖ * ((p : ℝ) ^ (-s.re)) ^ k
          ≤ 1 * ((p : ℝ) ^ (-s.re)) ^ k :=
            mul_le_mul_of_nonneg_right hfbound hnonneg
      _ = ((p : ℝ) ^ (-s.re)) ^ k := one_mul _

theorem summable_halaszLocalTerm_norm {f : ℕ → ℂ}
    (hf : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) {p : ℕ} (hp : 2 ≤ p) {s : ℂ}
    (hs : 0 < s.re) :
    Summable (fun k : ℕ => ‖halaszLocalTerm f p s k‖) := by
  let r : ℝ := (p : ℝ) ^ (-s.re)
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hrpos : 0 < r := Real.rpow_pos_of_pos hp0 (-s.re)
  have hrlt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
  have hgeom : Summable (fun k : ℕ => r ^ k) :=
    summable_geometric_of_norm_lt_one (x := r) (by
      rw [Real.norm_eq_abs, abs_of_pos hrpos]
      exact hrlt)
  refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) ?_ hgeom
  intro k
  simpa [r] using halaszLocalTerm_norm_le hf hp hs k

theorem summable_halaszLocalTerm {f : ℕ → ℂ}
    (hf : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) {p : ℕ} (hp : 2 ≤ p) {s : ℂ}
    (hs : 0 < s.re) :
    Summable (fun k : ℕ => halaszLocalTerm f p s k) :=
  (summable_norm_iff).mp (summable_halaszLocalTerm_norm hf hp hs)

theorem halaszNPow_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (s : ℂ) :
    halaszNPow (m * n) s = halaszNPow m s * halaszNPow n s := by
  have hmn : m * n ≠ 0 := Nat.mul_ne_zero hm hn
  rw [halaszNPow_eq_cpow hmn, halaszNPow_eq_cpow hm, halaszNPow_eq_cpow hn]
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hmn : ((m * n : ℕ) : ℂ) ≠ 0) (-s),
    Complex.cpow_def_of_ne_zero (by exact_mod_cast hm : (m : ℂ) ≠ 0) (-s),
    Complex.cpow_def_of_ne_zero (by exact_mod_cast hn : (n : ℂ) ≠ 0) (-s)]
  have hlog : Complex.log (((m * n : ℕ) : ℂ)) = Complex.log (m : ℂ) + Complex.log (n : ℂ) := by
    have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hm_cast : (m : ℂ) = ((m : ℝ) : ℂ) := by norm_num
    have hn_cast : (n : ℂ) = ((n : ℝ) : ℂ) := by norm_num
    have hcast : (((m * n : ℕ) : ℂ)) = ((m : ℝ) : ℂ) * ((n : ℝ) : ℂ) := by
      push_cast
      ring
    have hlog_n : Complex.log (((n : ℝ) : ℂ)) = ((Real.log (n : ℝ) : ℝ) : ℂ) :=
      (Complex.ofReal_log (le_of_lt hnpos)).symm
    have hlog_m : Complex.log (((m : ℝ) : ℂ)) = ((Real.log (m : ℝ) : ℝ) : ℂ) :=
      (Complex.ofReal_log (le_of_lt hmpos)).symm
    calc
      Complex.log (((m * n : ℕ) : ℂ))
          = Complex.log (((m : ℝ) : ℂ) * ((n : ℝ) : ℂ)) := by rw [hcast]
      _ = ((Real.log (m : ℝ) : ℝ) : ℂ) + Complex.log (((n : ℝ) : ℂ)) :=
            Complex.log_ofReal_mul hmpos (x := ((n : ℝ) : ℂ)) (by exact_mod_cast hn)
      _ = ((Real.log (m : ℝ) : ℝ) : ℂ) + ((Real.log (n : ℝ) : ℝ) : ℂ) := by rw [hlog_n]
      _ = Complex.log (m : ℂ) + Complex.log (n : ℂ) := by
            rw [hm_cast, hn_cast, ← hlog_m, ← hlog_n]
  rw [hlog, add_mul, Complex.exp_add]

/-! ### Arithmetic reindexing lemmas for adding one prime -/

theorem factorization_prime_pow {q : ℕ} (hq : Nat.Prime q) (a p : ℕ) :
    (q ^ a).factorization p = if p = q then a else 0 := by
  rw [Nat.factorization_pow, hq.factorization]
  simp only [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hpq : p = q
  · subst hpq
    simp
  · have hqp : q ≠ p := Ne.symm hpq
    simp [hpq, hqp]

theorem factorization_prime_pow_self {q : ℕ} (hq : Nat.Prime q) (a : ℕ) :
    (q ^ a).factorization q = a := by
  rw [factorization_prime_pow hq]
  simp

theorem prime_pow_factorization_dvd {q : ℕ} (hq : Nat.Prime q) {n : ℕ} (hn : n ≠ 0) :
    q ^ (n.factorization q) ∣ n := by
  have hd0 : q ^ (n.factorization q) ≠ 0 := pow_ne_zero _ hq.ne_zero
  rw [← Nat.factorization_le_iff_dvd hd0 hn]
  rw [Finsupp.le_def]
  intro p
  by_cases hpq : p = q
  · subst hpq
    rw [factorization_prime_pow_self hq]
  · rw [factorization_prime_pow hq]
    simp [hpq]

theorem div_prime_pow_factorization_ne_zero {q : ℕ} (hq : Nat.Prime q) {n : ℕ}
    (hn : n ≠ 0) : n / q ^ (n.factorization q) ≠ 0 := by
  intro h
  have hdvd := prime_pow_factorization_dvd hq hn
  have hmul := Nat.div_mul_cancel hdvd
  rw [h, zero_mul] at hmul
  exact hn hmul.symm

theorem factorization_div_prime_pow_factorization {q : ℕ} (hq : Nat.Prime q) {n : ℕ}
    (hn : n ≠ 0) : (n / q ^ (n.factorization q)).factorization q = 0 := by
  rw [Nat.factorization_div (prime_pow_factorization_dvd hq hn)]
  simp only [Finsupp.tsub_apply]
  rw [factorization_prime_pow_self hq, Nat.sub_self]

theorem not_dvd_div_prime_pow_factorization {q : ℕ} (hq : Nat.Prime q) {n : ℕ}
    (hn : n ≠ 0) : ¬ q ∣ n / q ^ (n.factorization q) := by
  have hm0 := div_prime_pow_factorization_ne_zero hq hn
  have hfac := factorization_div_prime_pow_factorization hq hn
  intro hdvd
  have hge := (Nat.Prime.dvd_iff_one_le_factorization hq hm0).mp hdvd
  rw [hfac] at hge
  omega

theorem mul_prime_pow_factorization_decomp {q : ℕ} (hq : Nat.Prime q) {n : ℕ}
    (hn : n ≠ 0) : (n / q ^ (n.factorization q)) * q ^ (n.factorization q) = n :=
  Nat.div_mul_cancel (prime_pow_factorization_dvd hq hn)

/-! ### Elementary properties of the truncation -/

theorem truncatedBy_eq_of_smooth (P : Finset ℕ) (f : ℕ → ℂ) {n : ℕ}
    (hn0 : n ≠ 0) (hP : ∀ p ∈ n.primeFactors, p ∈ P) :
    truncatedBy P f n = ∏ p ∈ n.primeFactors, f (p ^ n.factorization p) := by
  unfold truncatedBy
  rw [if_neg hn0, if_pos hP]

theorem truncatedBy_eq_zero_of_not_smooth (P : Finset ℕ) (f : ℕ → ℂ) {n : ℕ}
    (h : n = 0 ∨ ∃ p ∈ n.primeFactors, p ∉ P) :
    truncatedBy P f n = 0 := by
  by_cases hn : n = 0
  · simp [truncatedBy, hn]
  · rcases h with h0 | ⟨p, hp, hpP⟩
    · exact absurd h0 hn
    · have hnot : ¬ (∀ q ∈ n.primeFactors, q ∈ P) := fun hq => hpP (hq p hp)
      unfold truncatedBy
      rw [if_neg hn, if_neg hnot]

theorem truncatedBy_zero (P : Finset ℕ) (f : ℕ → ℂ) : truncatedBy P f 0 = 0 := by
  simp [truncatedBy]

theorem truncatedBy_one (P : Finset ℕ) (f : ℕ → ℂ) : truncatedBy P f 1 = 1 := by
  have h : (1 : ℕ).primeFactors = ∅ := by simp
  simp [truncatedBy, h]

theorem truncatedBy_ne_zero_smooth {P : Finset ℕ} {f : ℕ → ℂ} {n : ℕ}
    (h : truncatedBy P f n ≠ 0) : n ≠ 0 ∧ ∀ p ∈ n.primeFactors, p ∈ P := by
  unfold truncatedBy at h
  split_ifs at h with hn0 hP
  · exact absurd rfl h
  · exact ⟨hn0, hP⟩
  · exact absurd rfl h

theorem truncatedBy_eq_of_subset {P Q : Finset ℕ} (hPQ : P ⊆ Q) (f : ℕ → ℂ) {n : ℕ}
    (hn0 : n ≠ 0) (hP : ∀ p ∈ n.primeFactors, p ∈ P) :
    truncatedBy Q f n = truncatedBy P f n := by
  have hQ : ∀ p ∈ n.primeFactors, p ∈ Q := fun p hp => hPQ (hP p hp)
  rw [truncatedBy_eq_of_smooth Q f hn0 hQ, truncatedBy_eq_of_smooth P f hn0 hP]

theorem truncatedBy_isMultiplicative (P : Finset ℕ) (f : ℕ → ℂ) :
    IsMultiplicative (truncatedBy P f) := by
  constructor
  · exact truncatedBy_one P f
  · intro m n hm hn hcop
    have hm0 : m ≠ 0 := by omega
    have hn0 : n ≠ 0 := by omega
    have hmn0 : m * n ≠ 0 := Nat.mul_ne_zero hm0 hn0
    by_cases hsm : ∀ p ∈ m.primeFactors, p ∈ P
    · by_cases hsn : ∀ p ∈ n.primeFactors, p ∈ P
      · have hmnP : ∀ p ∈ (m * n).primeFactors, p ∈ P := by
          intro p hp
          rw [Nat.primeFactors_mul hm0 hn0] at hp
          rcases Finset.mem_union.mp hp with hp | hp
          · exact hsm p hp
          · exact hsn p hp
        have hdisj : Disjoint m.primeFactors n.primeFactors := hcop.disjoint_primeFactors
        have hmfacP : ∀ p ∈ m.primeFactors, (m * n).factorization p = m.factorization p := by
          intro p hp
          have hpPrime : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
          have hndvd : ¬ p ∣ n := by
            intro hdvd
            have hpIn : p ∈ n.primeFactors :=
              Nat.mem_primeFactors.mpr ⟨hpPrime, hdvd, hn0⟩
            exact Finset.disjoint_left.mp hdisj hp hpIn
          have hzero : n.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hndvd
          rw [Nat.factorization_mul hm0 hn0, Finsupp.add_apply, hzero, add_zero]
        have hnfacP : ∀ p ∈ n.primeFactors, (m * n).factorization p = n.factorization p := by
          intro p hp
          have hpPrime : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
          have hndvd : ¬ p ∣ m := by
            intro hdvd
            have hpIn : p ∈ m.primeFactors :=
              Nat.mem_primeFactors.mpr ⟨hpPrime, hdvd, hm0⟩
            exact Finset.disjoint_right.mp hdisj hp hpIn
          have hzero : m.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hndvd
          rw [Nat.factorization_mul hm0 hn0, Finsupp.add_apply, hzero, zero_add]
        have hmn := truncatedBy_eq_of_smooth P f hmn0 hmnP
        have hmm := truncatedBy_eq_of_smooth P f hm0 hsm
        have hnn := truncatedBy_eq_of_smooth P f hn0 hsn
        rw [hmn, hmm, hnn, Nat.primeFactors_mul hm0 hn0, Finset.prod_union hdisj]
        congr 1
        · refine Finset.prod_congr rfl fun p hp => ?_
          rw [hmfacP p hp]
        · refine Finset.prod_congr rfl fun p hp => ?_
          rw [hnfacP p hp]
      · have hbad : ∃ p ∈ n.primeFactors, p ∉ P := by
          by_contra hcon
          push_neg at hcon
          exact hsn hcon
        obtain ⟨p, hp, hpP⟩ := hbad
        have hmnbad : ∃ q ∈ (m * n).primeFactors, q ∉ P := by
          refine ⟨p, ?_, hpP⟩
          rw [Nat.primeFactors_mul hm0 hn0]
          exact Finset.mem_union_right _ hp
        rw [truncatedBy_eq_zero_of_not_smooth P f (Or.inr hmnbad),
          truncatedBy_eq_zero_of_not_smooth P f (Or.inr ⟨p, hp, hpP⟩), mul_zero]
    · have hbad : ∃ p ∈ m.primeFactors, p ∉ P := by
        by_contra hcon
        push_neg at hcon
        exact hsm hcon
      obtain ⟨p, hp, hpP⟩ := hbad
      have hmnbad : ∃ q ∈ (m * n).primeFactors, q ∉ P := by
        refine ⟨p, ?_, hpP⟩
        rw [Nat.primeFactors_mul hm0 hn0]
        exact Finset.mem_union_left _ hp
      rw [truncatedBy_eq_zero_of_not_smooth P f (Or.inr hmnbad),
        truncatedBy_eq_zero_of_not_smooth P f (Or.inr ⟨p, hp, hpP⟩), zero_mul]

theorem truncatedBy_norm_le {P : Finset ℕ} {f : ℕ → ℂ}
    (hf : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) :
    ∀ n : ℕ, 1 ≤ n → ‖truncatedBy P f n‖ ≤ 1 := by
  intro n hn
  by_cases hsm : n ≠ 0 ∧ ∀ p ∈ n.primeFactors, p ∈ P
  · rw [truncatedBy_eq_of_smooth P f hsm.1 hsm.2]
    rw [norm_prod]
    calc
      ∏ p ∈ n.primeFactors, ‖f (p ^ n.factorization p)‖
          ≤ ∏ _p ∈ n.primeFactors, (1 : ℝ) := by
            refine Finset.prod_le_prod (fun p hp => norm_nonneg _) ?_
            intro p hp
            have hpprime : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
            have hpos : 1 ≤ p ^ n.factorization p := Nat.one_le_pow _ _ hpprime.pos
            exact hf (p ^ n.factorization p) hpos
      _ = 1 := by simp
  · by_cases hn0 : n = 0
    · simp [truncatedBy, hn0]
    · have hnot : ¬ (∀ p ∈ n.primeFactors, p ∈ P) := fun hP => hsm ⟨hn0, hP⟩
      rw [truncatedBy, if_neg hn0, if_neg hnot, norm_zero]
      norm_num

theorem halaszTruncatedFunction_isMultiplicative (f : ℕ → ℂ) (x : ℝ) :
    IsMultiplicative (halaszTruncatedFunction f x) :=
  truncatedBy_isMultiplicative (halaszPrimes x) f

theorem halaszTruncatedFunction_norm_le {f : ℕ → ℂ} (x : ℝ)
    (hf : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) :
    ∀ n : ℕ, 1 ≤ n → ‖halaszTruncatedFunction f x n‖ ≤ 1 :=
  truncatedBy_norm_le (P := halaszPrimes x) hf

theorem halaszTruncatedFunction_eq_of_le {f : ℕ → ℂ} (x : ℝ) (hf : IsMultiplicative f)
    {n : ℕ} (hn : 1 ≤ n) (hx : (n : ℝ) ≤ x) :
    halaszTruncatedFunction f x n = f n := by
  have hn0 : n ≠ 0 := by omega
  have hP : ∀ p ∈ n.primeFactors, p ∈ halaszPrimes x := by
    intro p hp
    have hmem := Nat.mem_primeFactors.mp hp
    exact mem_halaszPrimes.mpr ⟨hmem.1, le_trans (Nat.cast_le.mpr (Nat.le_of_dvd (by omega) hmem.2.1)) hx⟩
  rw [halaszTruncatedFunction, truncatedBy_eq_of_smooth _ f hn0 hP]
  exact (multiplicative_prod_primeFactors hf hn).symm

theorem halaszLocalTerm_eq_of_ne_zero (f : ℕ → ℂ) (p : ℕ) (s : ℂ) {k : ℕ}
    (hk : k ≠ 0) :
    halaszLocalTerm f p s k = f (halaszPrimePow p k) * halaszNPow (halaszPrimePow p k) s := by
  simp [halaszLocalTerm, hk]

theorem truncatedBy_insert_of_not_dvd {P : Finset ℕ} {q : ℕ} (hq : Nat.Prime q)
    (hqP : q ∉ P) (f : ℕ → ℂ) {m : ℕ} (hm : m ≠ 0) (hqm : ¬ q ∣ m) :
    truncatedBy (insert q P) f m = truncatedBy P f m := by
  by_cases hsm : ∀ p ∈ m.primeFactors, p ∈ P
  · rw [truncatedBy_eq_of_smooth (insert q P) f hm
        (fun p hp => Finset.mem_insert_of_mem (hsm p hp)),
      truncatedBy_eq_of_smooth P f hm hsm]
  · have hbad : ∃ p ∈ m.primeFactors, p ∉ P := by
      by_contra hcon
      push_neg at hcon
      exact hsm hcon
    obtain ⟨p, hp, hpP⟩ := hbad
    have hpq : p ≠ q := by
      intro hpq
      subst hpq
      exact hqm (Nat.mem_primeFactors.mp hp).2.1
    have hnot : p ∉ insert q P := by
      simp [hpP, hpq]
    rw [truncatedBy_eq_zero_of_not_smooth (insert q P) f (Or.inr ⟨p, hp, hnot⟩),
      truncatedBy_eq_zero_of_not_smooth P f (Or.inr ⟨p, hp, hpP⟩)]

theorem truncatedBy_insert_mul {P : Finset ℕ} {q : ℕ} (hq : Nat.Prime q)
    (hqP : q ∉ P) (f : ℕ → ℂ) {m a : ℕ} (hm : m ≠ 0) (hqm : ¬ q ∣ m) :
    truncatedBy (insert q P) f (m * q ^ a) =
      truncatedBy P f m * (if a = 0 then 1 else f (q ^ a)) := by
  cases a with
  | zero =>
      simp only [pow_zero, Nat.mul_one, if_true, mul_one]
      exact truncatedBy_insert_of_not_dvd hq hqP f hm hqm
  | succ b =>
      have hqpow0 : q ^ (b + 1) ≠ 0 := pow_ne_zero _ hq.ne_zero
      have hn0 : m * q ^ (b + 1) ≠ 0 := Nat.mul_ne_zero hm hqpow0
      have hqnotmem : q ∉ m.primeFactors := by
        intro hmem
        exact hqm (Nat.mem_primeFactors.mp hmem).2.1
      have hdisj : Disjoint m.primeFactors ({q} : Finset ℕ) := by
        rw [Finset.disjoint_singleton_right]
        exact hqnotmem
      have hfacq : (m * q ^ (b + 1)).factorization q = b + 1 := by
        rw [Nat.factorization_mul hm hqpow0, Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd hqm, zero_add,
          factorization_prime_pow_self hq]
      have hfac_other : ∀ p ∈ m.primeFactors,
          (m * q ^ (b + 1)).factorization p = m.factorization p := by
        intro p hp
        have hpq : p ≠ q := by
          intro hpq
          subst hpq
          exact hqnotmem hp
        rw [Nat.factorization_mul hm hqpow0, Finsupp.add_apply, factorization_prime_pow hq,
          if_neg hpq, add_zero]
      have hpf : (m * q ^ (b + 1)).primeFactors = m.primeFactors ∪ {q} := by
        rw [Nat.primeFactors_mul hm hqpow0, Nat.primeFactors_pow q (by omega),
          hq.primeFactors]
      by_cases hsm : ∀ p ∈ m.primeFactors, p ∈ P
      · have hsm' : ∀ p ∈ (m * q ^ (b + 1)).primeFactors, p ∈ insert q P := by
          intro p hp
          rw [hpf] at hp
          rcases Finset.mem_union.mp hp with hp | hp
          · exact Finset.mem_insert_of_mem (hsm p hp)
          · rw [Finset.mem_singleton] at hp
            rw [hp]
            exact Finset.mem_insert_self q P
        rw [truncatedBy_eq_of_smooth (insert q P) f hn0 hsm',
          truncatedBy_eq_of_smooth P f hm hsm]
        have hprod := Finset.prod_union hdisj
          (f := fun p => f (p ^ (m * q ^ (b + 1)).factorization p))
        rw [hpf, hprod]
        congr 1
        · refine Finset.prod_congr rfl fun p hp => ?_
          simp only
          rw [hfac_other p hp]
        · simp [hfacq]
      · have hbad : ∃ p ∈ m.primeFactors, p ∉ P := by
          by_contra hcon
          push_neg at hcon
          exact hsm hcon
        obtain ⟨p, hp, hpP⟩ := hbad
        have hpq : p ≠ q := by
          intro hpq
          subst hpq
          exact hqnotmem hp
        have hp_dvd_n : p ∣ m * q ^ (b + 1) := by
          have hdvdm : p ∣ m := (Nat.mem_primeFactors.mp hp).2.1
          exact dvd_mul_of_dvd_left hdvdm _
        have hp_prime : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
        have hp_n : p ∈ (m * q ^ (b + 1)).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd_n, hn0⟩
        have hp_not : p ∉ insert q P := by simp [hpP, hpq]
        rw [truncatedBy_eq_zero_of_not_smooth (insert q P) f (Or.inr ⟨p, hp_n, hp_not⟩),
          truncatedBy_eq_zero_of_not_smooth P f (Or.inr ⟨p, hp, hpP⟩), zero_mul]

theorem halaszDirichletTerm_truncatedBy_insert_mul {P : Finset ℕ} {q : ℕ}
    (hq : Nat.Prime q) (hqP : q ∉ P) (f : ℕ → ℂ) (s : ℂ) {m a : ℕ}
    (hm : m ≠ 0) (hqm : ¬ q ∣ m) :
    halaszDirichletTerm (truncatedBy (insert q P) f) s (m * q ^ a) =
      halaszDirichletTerm (truncatedBy P f) s m * halaszLocalTerm f q s a := by
  unfold halaszDirichletTerm
  rw [truncatedBy_insert_mul hq hqP f hm hqm]
  rw [halaszNPow_mul hm (pow_ne_zero a hq.ne_zero)]
  by_cases ha : a = 0
  · subst ha
    simp [halaszLocalTerm]
  · rw [halaszLocalTerm_eq_of_ne_zero f q s ha]
    simp only [halaszPrimePow, ha, if_false]
    ring


/-! ### The finite Euler product equals the Dirichlet series of the truncation -/

set_option maxHeartbeats 2000000 in
theorem summable_dirichletTerm_truncatedBy_and_eulerProduct {P : Finset ℕ}
    (hP : ∀ p ∈ P, Nat.Prime p) {f : ℕ → ℂ}
    (hf : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) {s : ℂ} (hs : 0 < s.re) :
    Summable (fun n : ℕ => ‖halaszDirichletTerm (truncatedBy P f) s n‖) ∧
      ∏ p ∈ P, halaszLocalFactor f p s = halaszGenDS (truncatedBy P f) s := by
  classical
  revert hP
  refine Finset.induction_on P ?base ?step
  · intro hP
    have hTzero : ∀ n : ℕ, n ≠ 1 → truncatedBy (∅ : Finset ℕ) f n = 0 := by
      intro n hn1
      by_cases hn0 : n = 0
      · simp [truncatedBy, hn0]
      · have hne' : n.primeFactors ≠ ∅ := by
          intro hempty
          rcases (Nat.primeFactors_eq_empty.mp hempty) with h | h
          · exact hn0 h
          · exact hn1 h
        have hne : n.primeFactors.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne'
        obtain ⟨p, hp⟩ := hne
        exact truncatedBy_eq_zero_of_not_smooth ∅ f (Or.inr ⟨p, hp, by simp⟩)
    constructor
    · have hzero : ∀ n ∉ ({1} : Finset ℕ),
          ‖halaszDirichletTerm (truncatedBy (∅ : Finset ℕ) f) s n‖ = 0 := by
        intro n hn
        have hn1 : n ≠ 1 := by simpa using hn
        have hT0 : truncatedBy (∅ : Finset ℕ) f n = 0 := hTzero n hn1
        simp [halaszDirichletTerm, hT0]
      exact summable_of_ne_finset_zero hzero
    · rw [Finset.prod_empty, halaszGenDS_eq_tsum]
      have hterm : ∀ n : ℕ, n ≠ 1 →
          halaszDirichletTerm (truncatedBy (∅ : Finset ℕ) f) s n = 0 := by
        intro n hn
        simp [halaszDirichletTerm, hTzero n hn]
      rw [tsum_eq_single 1 hterm]
      simp [halaszDirichletTerm, truncatedBy_one]
  · intro q P hqP ih hP
    have hq : Nat.Prime q := hP q (Finset.mem_insert_self q P)
    have hP' : ∀ p ∈ P, Nat.Prime p := fun p hp => hP p (Finset.mem_insert_of_mem hp)
    obtain ⟨hTPsum, hprodP⟩ := ih hP'
    let tp : ℕ → ℂ := fun n => halaszDirichletTerm (truncatedBy P f) s n
    let lq : ℕ → ℂ := fun a => halaszLocalTerm f q s a
    let tp' : ℕ → ℂ := fun n => halaszDirichletTerm (truncatedBy (insert q P) f) s n
    have hTPsum' : Summable (fun n : ℕ => ‖tp n‖) := hTPsum
    have hqnorm : Summable (fun a : ℕ => ‖lq a‖) :=
      summable_halaszLocalTerm_norm hf hq.two_le hs
    have hqsum : Summable lq := summable_halaszLocalTerm hf hq.two_le hs
    have hFnorm : Summable (fun x : ℕ × ℕ => ‖tp x.1‖ * ‖lq x.2‖) :=
      Summable.mul_of_nonneg hTPsum' hqnorm (fun _ => norm_nonneg _)
        (fun _ => norm_nonneg _)
    have hFsum : Summable (fun x : ℕ × ℕ => tp x.1 * lq x.2) := by
      refine (summable_norm_iff).mp ?_
      simpa [norm_mul] using hFnorm
    let D : Set (ℕ × ℕ) := {x | x.1 ≠ 0 ∧ ¬ q ∣ x.1}
    have hsuppD : Function.support (fun x : ℕ × ℕ => tp x.1 * lq x.2) ⊆ D := by
      rintro ⟨m, a⟩ hx
      simp only [Function.mem_support] at hx
      have htpne : tp m ≠ 0 := by
        intro h
        exact hx (by simp [h])
      have hTne : truncatedBy P f m ≠ 0 := by
        intro h
        exact htpne (by simp [tp, halaszDirichletTerm, h])
      obtain ⟨hm0, hsmooth⟩ := truncatedBy_ne_zero_smooth hTne
      refine ⟨hm0, ?_⟩
      intro hqdiv
      exact hqP (hsmooth q (Nat.mem_primeFactors.mpr ⟨hq, hqdiv, hm0⟩))
    let g : D → ℕ := fun x => x.1.1 * q ^ x.1.2
    have hfac_q_of_prod : ∀ (m a : ℕ), m ≠ 0 → ¬ q ∣ m →
        (m * q ^ a).factorization q = a := by
      intro m a hm hqm
      rw [Nat.factorization_mul hm (pow_ne_zero a hq.ne_zero), Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hqm, zero_add, factorization_prime_pow_self hq]
    have hg_inj : Function.Injective g := by
      intro x y hxy
      have hx0 : x.1.1 ≠ 0 := x.2.1
      have hxa : ¬ q ∣ x.1.1 := x.2.2
      have hy0 : y.1.1 ≠ 0 := y.2.1
      have hya : ¬ q ∣ y.1.1 := y.2.2
      have ha : x.1.2 = y.1.2 := by
        rw [← hfac_q_of_prod x.1.1 x.1.2 hx0 hxa,
          ← hfac_q_of_prod y.1.1 y.1.2 hy0 hya]
        exact congrArg (fun n : ℕ => n.factorization q) hxy
      have hm : x.1.1 = y.1.1 := by
        have hqpowpos : 0 < q ^ x.1.2 := pow_pos hq.pos _
        have h := hxy
        change x.1.1 * q ^ x.1.2 = y.1.1 * q ^ y.1.2 at h
        rw [← ha] at h
        exact Nat.eq_of_mul_eq_mul_right hqpowpos h
      exact Subtype.ext (Prod.ext hm ha)
    have hrange : ∀ n : ℕ, n ≠ 0 → ∃ x : D, g x = n := by
      intro n hn
      let m := n / q ^ n.factorization q
      have hm0 : m ≠ 0 := div_prime_pow_factorization_ne_zero hq hn
      have hqm : ¬ q ∣ m := not_dvd_div_prime_pow_factorization hq hn
      refine ⟨⟨(m, n.factorization q), hm0, hqm⟩, ?_⟩
      exact mul_prime_pow_factorization_decomp hq hn
    have hsupptp' : Function.support tp' ⊆ Set.range g := by
      intro n hn
      have hTne : truncatedBy (insert q P) f n ≠ 0 := by
        intro h
        exact hn (by simp [tp', halaszDirichletTerm, h])
      have hn0 : n ≠ 0 := (truncatedBy_ne_zero_smooth hTne).1
      exact hrange n hn0
    have hrel : ∀ x : D, tp x.1.1 * lq x.1.2 = tp' (g x) := by
      intro x
      symm
      exact halaszDirichletTerm_truncatedBy_insert_mul hq hqP f s x.2.1 x.2.2
    have hsum_eq : ∑' (x : ℕ × ℕ), tp x.1 * lq x.2 = ∑' n : ℕ, tp' n := by
      have h1 := tsum_subtype_eq_of_support_subset (s := D)
        (f := fun x : ℕ × ℕ => tp x.1 * lq x.2) hsuppD
      have h2 : ∑' x : D, tp x.1.1 * lq x.1.2 = ∑' x : D, tp' (g x) :=
        tsum_congr (fun x => hrel x)
      have h3 : ∑' x : D, tp' (g x) = ∑' n : ℕ, tp' n :=
        Function.Injective.tsum_eq hg_inj hsupptp'
      have h1' : ∑' (x : ℕ × ℕ), tp x.1 * lq x.2 =
          ∑' x : D, tp x.1.1 * lq x.1.2 := h1.symm
      rw [h1', h2, h3]
    constructor
    · have hDsum : Summable (fun x : D => tp x.1.1 * lq x.1.2) := hFsum.subtype D
      have hDsum' : Summable (fun x : D => tp' (g x)) := by
        have hEq : (fun x : D => tp' (g x)) = (fun x : D => tp x.1.1 * lq x.1.2) := by
          funext x
          exact (hrel x).symm
        rw [hEq]
        exact hDsum
      have hzero : ∀ n ∉ Set.range g, tp' n = 0 := by
        intro n hn
        by_contra hne
        exact hn (hsupptp' hne)
      have hsumm' : Summable tp' := (Function.Injective.summable_iff hg_inj hzero).mp hDsum'
      exact (summable_norm_iff).mpr hsumm'
    · have hprod_insert : ∏ p ∈ insert q P, halaszLocalFactor f p s =
          (∏ p ∈ P, halaszLocalFactor f p s) * halaszLocalFactor f q s := by
        rw [Finset.prod_insert (f := fun p => halaszLocalFactor f p s) hqP, mul_comm]
      rw [hprod_insert, hprodP]
      rw [halaszGenDS_eq_tsum (truncatedBy P f) s,
        halaszGenDS_eq_tsum (truncatedBy (insert q P) f) s]
      have hmul : (∑' n : ℕ, tp n) * (∑' a : ℕ, lq a) =
          ∑' x : ℕ × ℕ, tp x.1 * lq x.2 :=
        tsum_mul_tsum_of_summable_norm hTPsum' hqnorm
      change (∑' n : ℕ, tp n) * (∑' a : ℕ, lq a) = ∑' n : ℕ, tp' n
      rw [hmul, hsum_eq]

/-! ### Differentiability of the local factors and of the finite Euler product -/

theorem halaszNPow_primePow_eq_exp {p : ℕ} (hp : 0 < p) (k : ℕ) (z : ℂ) :
    halaszNPow (p ^ k) z = Complex.exp ((-z) * ((k : ℂ) * (Real.log p : ℂ))) := by
  have hpk : p ^ k ≠ 0 := pow_ne_zero k (Nat.ne_of_gt hp)
  rw [halaszNPow_eq_cpow hpk,
    Complex.cpow_def_of_ne_zero (by exact_mod_cast hpk : ((p ^ k : ℕ) : ℂ) ≠ 0) (-z)]
  have hlog : Complex.log (((p ^ k : ℕ) : ℂ)) = (k : ℂ) * (Real.log p : ℂ) := by
    have hcast : (((p ^ k : ℕ) : ℂ)) = (((p ^ k : ℕ) : ℝ) : ℂ) := by norm_num
    rw [hcast, ← Complex.ofReal_log (Nat.cast_nonneg _), Nat.cast_pow, Real.log_pow]
    push_cast
    ring
  rw [hlog]
  congr 1
  ring

theorem hasDerivAt_halaszNPow_primePow {p : ℕ} (hp : 0 < p) (k : ℕ) (z : ℂ) :
    HasDerivAt (fun w : ℂ => halaszNPow (p ^ k) w)
      (halaszNPow (p ^ k) z * (-((k : ℂ) * (Real.log p : ℂ)))) z := by
  let L : ℂ := (k : ℂ) * (Real.log p : ℂ)
  have hlin : HasDerivAt (fun w : ℂ => (-w) * L) (-L) z := by
    have h := ((hasDerivAt_id z).neg).mul_const L
    have h' : (-(1 : ℂ)) * L = -L := by ring
    simpa [h'] using h
  have hexp : HasDerivAt (fun w : ℂ => Complex.exp ((-w) * L))
      (Complex.exp ((-z) * L) * (-L)) z := hlin.cexp
  have hfun : (fun w : ℂ => halaszNPow (p ^ k) w) =
      fun w : ℂ => Complex.exp ((-w) * L) := by
    funext w
    exact halaszNPow_primePow_eq_exp hp k w
  rw [hfun]
  rw [halaszNPow_primePow_eq_exp hp k z]
  exact hexp

theorem hasDerivAt_halaszLocalTerm {f : ℕ → ℂ} {p : ℕ} (hp : 0 < p) (k : ℕ) (z : ℂ) :
    HasDerivAt (fun w : ℂ => halaszLocalTerm f p w k)
      (if k = 0 then 0 else f (p ^ k) *
        (halaszNPow (p ^ k) z * (-((k : ℂ) * (Real.log p : ℂ))))) z := by
  by_cases hk : k = 0
  · subst hk
    simpa [halaszLocalTerm] using (hasDerivAt_const (x := z) (c := (1 : ℂ)))
  · have hfun : (fun w : ℂ => halaszLocalTerm f p w k) =
        fun w : ℂ => f (p ^ k) * halaszNPow (p ^ k) w := by
      funext w
      simp [halaszLocalTerm_eq_of_ne_zero f p w hk, halaszPrimePow]
    rw [hfun]
    have hder := (hasDerivAt_halaszNPow_primePow (p := p) hp k z).const_mul (f (p ^ k))
    simpa [hk] using hder

theorem norm_deriv_halaszLocalTerm_le {f : ℕ → ℂ}
    (hf : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) {p : ℕ} (hp : 2 ≤ p) {δ : ℝ} (_hδ : 0 < δ)
    {z : ℂ} (hz : δ < z.re) (k : ℕ) :
    ‖(if k = 0 then 0 else f (p ^ k) *
        (halaszNPow (p ^ k) z * (-((k : ℂ) * (Real.log p : ℂ)))))‖
      ≤ Real.log p * ((k : ℝ) * ((p : ℝ) ^ (-δ)) ^ k) := by
  by_cases hk : k = 0
  · subst hk
    simp
  · rw [if_neg hk]
    have hp0 : 0 < p := by omega
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
    have hp1le : (1 : ℝ) ≤ (p : ℝ) := le_of_lt hp1
    have hfnorm : ‖f (p ^ k)‖ ≤ 1 :=
      hf (p ^ k) (Nat.succ_le_of_lt (pow_pos hp0 k))
    have hnpnorm : ‖halaszNPow (p ^ k) z‖ = ((p : ℝ) ^ (-z.re)) ^ k :=
      norm_halaszNPow_primePow hp z
    have hcompnorm : ‖(k : ℂ) * (Real.log p : ℂ)‖ = (k : ℝ) * Real.log p := by
      rw [norm_mul]
      have hk_norm : ‖(k : ℂ)‖ = (k : ℝ) := by simp
      have hlognorm : ‖(Real.log p : ℂ)‖ = Real.log p := by
        rw [Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.log_nonneg hp1le)]
      rw [hk_norm, hlognorm]
    have hbasele : (p : ℝ) ^ (-z.re) ≤ (p : ℝ) ^ (-δ) :=
      le_of_lt (Real.rpow_lt_rpow_of_exponent_lt hp1 (by linarith))
    have hpow : ((p : ℝ) ^ (-z.re)) ^ k ≤ ((p : ℝ) ^ (-δ)) ^ k :=
      pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _) hbasele k
    have hlognonneg : 0 ≤ Real.log p := Real.log_nonneg hp1le
    have hknonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    calc
      ‖f (p ^ k) * (halaszNPow (p ^ k) z * (-((k : ℂ) * (Real.log p : ℂ))))‖
          = ‖f (p ^ k)‖ * (((p : ℝ) ^ (-z.re)) ^ k * ((k : ℝ) * Real.log p)) := by
            rw [norm_mul, norm_mul, norm_neg, hnpnorm, hcompnorm]
      _ ≤ 1 * (((p : ℝ) ^ (-z.re)) ^ k * ((k : ℝ) * Real.log p)) :=
            mul_le_mul_of_nonneg_right hfnorm (by positivity)
      _ = ((p : ℝ) ^ (-z.re)) ^ k * ((k : ℝ) * Real.log p) := by ring
      _ ≤ ((p : ℝ) ^ (-δ)) ^ k * ((k : ℝ) * Real.log p) :=
            mul_le_mul_of_nonneg_right hpow (mul_nonneg hknonneg hlognonneg)
      _ = Real.log p * ((k : ℝ) * ((p : ℝ) ^ (-δ)) ^ k) := by ring

theorem halaszLocalFactor_differentiableOn {f : ℕ → ℂ}
    (hf : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) {p : ℕ} (hp : 2 ≤ p) :
    DifferentiableOn ℂ (fun s : ℂ => halaszLocalFactor f p s) {s : ℂ | 0 < s.re} := by
  intro z₀ hz₀
  have hz0pos : 0 < z₀.re := hz₀
  let δ : ℝ := z₀.re / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let t : Set ℂ := {z : ℂ | δ < z.re}
  have ht_open : IsOpen t := by
    dsimp [t]
    exact isOpen_lt continuous_const Complex.continuous_re
  have ht_conn : IsPreconnected t := by
    have hconv : Convex ℝ t := by
      intro x hx y hy a b ha hb hab
      simp only [t, Set.mem_setOf_eq] at hx hy ⊢
      have hre : (a • x + b • y).re = a * x.re + b * y.re := by
        simp [Complex.add_re, Complex.real_smul]
      rw [hre]
      have hδx : δ < x.re := hx
      have hδy : δ < y.re := hy
      have hp1 : 0 ≤ a * (x.re - δ) := mul_nonneg ha (by linarith)
      have hp2 : 0 ≤ b * (y.re - δ) := mul_nonneg hb (by linarith)
      have hpos : 0 < a * (x.re - δ) + b * (y.re - δ) := by
        rcases eq_or_lt_of_le ha with ha0 | hapos
        · subst ha0
          have hb1 : b = 1 := by linarith
          subst hb1
          simpa using sub_pos.mpr hδy
        · have hlt : 0 < a * (x.re - δ) := mul_pos hapos (sub_pos.mpr hδx)
          exact lt_of_lt_of_le hlt (le_add_of_nonneg_right hp2)
      nlinarith
    exact hconv.isPreconnected
  let g : ℕ → ℂ → ℂ := fun k z => halaszLocalTerm f p z k
  let g' : ℕ → ℂ → ℂ := fun k z =>
    if k = 0 then 0 else f (p ^ k) *
      (halaszNPow (p ^ k) z * (-((k : ℂ) * (Real.log p : ℂ))))
  let R : ℝ := (p : ℝ) ^ (-δ)
  let u : ℕ → ℝ := fun k => Real.log p * ((k : ℝ) * R ^ k)
  have hp0 : 0 < p := by omega
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
  have hRpos : 0 < R := Real.rpow_pos_of_pos (by positivity) _
  have hRlt : R < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
  have hgeom : Summable (fun k : ℕ => (k : ℝ) * R ^ k) := by
    have h := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (r := R) (by
      rw [Real.norm_eq_abs, abs_of_pos hRpos]
      exact hRlt)
    simpa [pow_one] using h
  have hu : Summable u := by
    have h := Summable.mul_left (Real.log p) hgeom
    simpa [u] using h
  have hz₀t : z₀ ∈ t := by dsimp [t, δ]; linarith
  have hderiv : HasDerivAt (fun z : ℂ => ∑' k : ℕ, g k z) (∑' k : ℕ, g' k z₀) z₀ :=
    hasDerivAt_tsum_of_isPreconnected (u := u) hu ht_open ht_conn
      (fun k z _ => hasDerivAt_halaszLocalTerm (p := p) hp0 k z)
      (fun k z hz => by
        have hz' : δ < z.re := by simpa [t] using hz
        simpa [g', u, R] using norm_deriv_halaszLocalTerm_le hf hp hδ hz' k)
      hz₀t
      (by
        have h := summable_halaszLocalTerm (f := f) hf hp hz0pos
        simpa [g] using h)
      hz₀t
  have hderiv' : HasDerivAt (fun s : ℂ => halaszLocalFactor f p s)
      (∑' k : ℕ, g' k z₀) z₀ := by
    simpa [halaszLocalFactor, g] using hderiv
  exact hderiv'.differentiableAt.differentiableWithinAt

theorem halaszEulerProduct_differentiableOn {f : ℕ → ℂ}
    (hf : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) (x : ℝ) :
    DifferentiableOn ℂ (fun s : ℂ => halaszEulerProduct f x s) {s : ℂ | 0 < s.re} := by
  classical
  have hloc : ∀ p ∈ halaszPrimes x,
      DifferentiableOn ℂ (fun s : ℂ => halaszLocalFactor f p s) {s : ℂ | 0 < s.re} := by
    intro p hp
    exact halaszLocalFactor_differentiableOn hf ((mem_halaszPrimes.mp hp).1.two_le)
  simpa [halaszEulerProduct] using
    DifferentiableOn.finset_prod (s := {s : ℂ | 0 < s.re})
      (u := halaszPrimes x) (f := fun p s => halaszLocalFactor f p s) hloc

theorem halaszLocalFactor_eq_one_add_tsum {f : ℕ → ℂ}
    (hf : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) {p : ℕ} (hp : 2 ≤ p) {s : ℂ} (hs : 0 < s.re) :
    halaszLocalFactor f p s =
      1 + ∑' k : ℕ, f (p ^ (k + 1)) * halaszNPow (p ^ (k + 1)) s := by
  have hsum := summable_halaszLocalTerm hf hp hs
  unfold halaszLocalFactor
  rw [tsum_eq_zero_add hsum]
  simp [halaszLocalTerm_succ, halaszPrimePow]

theorem summable_halaszDirichletTerm_norm {f : ℕ → ℂ}
    (hf : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) (x : ℝ) {s : ℂ} (hs : 0 < s.re) :
    Summable (fun n : ℕ => ‖halaszDirichletTerm (halaszTruncatedFunction f x) s n‖) := by
  have hP : ∀ p ∈ halaszPrimes x, Nat.Prime p :=
    fun p hp => (mem_halaszPrimes.mp hp).1
  exact (summable_dirichletTerm_truncatedBy_and_eulerProduct (P := halaszPrimes x)
    hP hf hs).1

theorem summable_halaszDirichletSeries {f : ℕ → ℂ}
    (hf : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) (x : ℝ) {s : ℂ} (hs : 0 < s.re) :
    Summable (fun n : ℕ => halaszDirichletTerm (halaszTruncatedFunction f x) s n) :=
  (summable_norm_iff).mp (summable_halaszDirichletTerm_norm hf x hs)

theorem halaszEulerProduct_eq_dirichletSeries {f : ℕ → ℂ}
    (hf : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) (x : ℝ) {s : ℂ} (hs : 0 < s.re) :
    halaszEulerProduct f x s = halaszDirichletSeries f x s := by
  have hP : ∀ p ∈ halaszPrimes x, Nat.Prime p :=
    fun p hp => (mem_halaszPrimes.mp hp).1
  exact (summable_dirichletTerm_truncatedBy_and_eulerProduct (P := halaszPrimes x)
    hP hf hs).2

theorem halaszDirichletSeries_differentiableOn {f : ℕ → ℂ}
    (hf : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) (x : ℝ) :
    DifferentiableOn ℂ (fun s : ℂ => halaszDirichletSeries f x s) {s : ℂ | 0 < s.re} :=
  (halaszEulerProduct_differentiableOn hf x).congr
    (fun _s hs => (halaszEulerProduct_eq_dirichletSeries hf x hs).symm)

/-- The bundled elementary contract for the Halász auxiliary definitions:
local-factor expansion, absolute convergence of the truncated Dirichlet series,
the Euler product = Dirichlet series identity on `Re s > 0`, differentiability
of both sides, multiplicativity and norm bounds for the truncation, and
agreement of the truncation with `f` below the cutoff. -/
def HalaszDefinitionsStatement : Prop :=
  (∀ (f : ℕ → ℂ), (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) →
      ∀ (p : ℕ), 2 ≤ p → ∀ s : ℂ, 0 < s.re →
        halaszLocalFactor f p s =
          1 + ∑' k : ℕ, f (p ^ (k + 1)) * halaszNPow (p ^ (k + 1)) s) ∧
  (∀ (f : ℕ → ℂ), (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) →
      ∀ (x : ℝ) (s : ℂ), 0 < s.re →
        Summable (fun n : ℕ =>
          ‖halaszDirichletTerm (halaszTruncatedFunction f x) s n‖)) ∧
  (∀ (f : ℕ → ℂ), (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) →
      ∀ (x : ℝ) (s : ℂ), 0 < s.re →
        halaszEulerProduct f x s = halaszDirichletSeries f x s) ∧
  (∀ (f : ℕ → ℂ), (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) → ∀ x : ℝ,
      DifferentiableOn ℂ (fun s : ℂ => halaszEulerProduct f x s) {s : ℂ | 0 < s.re}) ∧
  (∀ (f : ℕ → ℂ), (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) → ∀ x : ℝ,
      DifferentiableOn ℂ (fun s : ℂ => halaszDirichletSeries f x s) {s : ℂ | 0 < s.re}) ∧
  (∀ (f : ℕ → ℂ) (x : ℝ), IsMultiplicative (halaszTruncatedFunction f x)) ∧
  (∀ (f : ℕ → ℂ), (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) → ∀ x : ℝ,
      ∀ n : ℕ, 1 ≤ n → ‖halaszTruncatedFunction f x n‖ ≤ 1) ∧
  (∀ (f : ℕ → ℂ) (x : ℝ), IsMultiplicative f → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x →
      halaszTruncatedFunction f x n = f n)

/-- Proof of `HalaszDefinitionsStatement`. -/
theorem halaszDefinitions : HalaszDefinitionsStatement := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf p hp s hs
    exact halaszLocalFactor_eq_one_add_tsum hf hp hs
  · intro f hf x s hs
    exact summable_halaszDirichletTerm_norm hf x hs
  · intro f hf x s hs
    exact halaszEulerProduct_eq_dirichletSeries hf x hs
  · intro f hf x
    exact halaszEulerProduct_differentiableOn hf x
  · intro f hf x
    exact halaszDirichletSeries_differentiableOn hf x
  · intro f x
    exact halaszTruncatedFunction_isMultiplicative f x
  · intro f hf x n hn
    exact halaszTruncatedFunction_norm_le x hf n hn
  · intro f x hf n hn hx
    exact halaszTruncatedFunction_eq_of_le x hf hn hx

end ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux
