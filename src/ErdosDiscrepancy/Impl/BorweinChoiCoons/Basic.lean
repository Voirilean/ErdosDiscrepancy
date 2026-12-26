import Mathlib
import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Impl.BorweinChoiCoons.Basic.Inequality

/-!
# Section 4 vocabulary (Borwein–Choi–Coons analysis)

Shared definitions and elementary properties for §4 of Tao, *The Erdős discrepancy problem*
(`arXiv:1509.05363`): the squared pretentious distance `pret1`, completely multiplicative
functions with prescribed prime values, the factorisation `g = χ̃ · n^{it} · h`, and the
Granville–Soundararajan triangle inequality.
-/

noncomputable section

open scoped BigOperators Classical
open ErdosDiscrepancy.Specs.Statements

namespace ErdosDiscrepancy.Impl.BorweinChoiCoons

/-- Primes up to `Y`. -/
def primesTo (Y : ℝ) : Finset ℕ := (Finset.Icc 2 ⌊Y⌋₊).filter Nat.Prime

/-- `∑_{p ≤ Y} (1 - Re f(p)) / p`. -/
def pret1 (f : ℕ → ℂ) (Y : ℝ) : ℝ := ∑ p ∈ primesTo Y, (1 - (f p).re) / (p : ℝ)

/-- The completely multiplicative function with prime values `v`. -/
def ofPrimes (v : ℕ → ℂ) (n : ℕ) : ℂ := n.factorization.prod fun p e => v p ^ e

theorem ofPrimes_one (v : ℕ → ℂ) : ofPrimes v 1 = 1 := by
  simp [ofPrimes]

theorem ofPrimes_mul (v : ℕ → ℂ) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ofPrimes v (m * n) = ofPrimes v m * ofPrimes v n := by
  have hm0 : m ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  unfold ofPrimes
  rw [Nat.factorization_mul hm0 hn0, Finsupp.prod_add_index]
  · intro a _; exact pow_zero _
  · intro a _ b₁ b₂; exact pow_add _ _ _

theorem ofPrimes_prime {v : ℕ → ℂ} {p : ℕ} (hp : p.Prime) : ofPrimes v p = v p := by
  unfold ofPrimes
  rw [Nat.Prime.factorization hp]
  simp

theorem ofPrimes_isCompletelyMultiplicative (v : ℕ → ℂ) :
    IsCompletelyMultiplicative (ofPrimes v) :=
  ⟨ofPrimes_one v, fun _ _ hm hn => ofPrimes_mul v hm hn⟩

theorem prime_of_factorization_ne_zero {n p : ℕ} (h : n.factorization p ≠ 0) :
    p.Prime ∧ p ∣ n := by
  have h' : p ∈ n.primeFactors := by
    rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr h
  exact ⟨Nat.prime_of_mem_primeFactors h', Nat.dvd_of_mem_primeFactors h'⟩

theorem ofPrimes_norm_one {v : ℕ → ℂ} (hv : ∀ p : ℕ, p.Prime → ‖v p‖ = 1)
    {n : ℕ} (_hn : 1 ≤ n) : ‖ofPrimes v n‖ = 1 := by
  unfold ofPrimes
  rw [Finsupp.prod, norm_prod]
  refine Finset.prod_eq_one fun p hp => ?_
  have h := prime_of_factorization_ne_zero (Finsupp.mem_support_iff.mp hp)
  rw [norm_pow, hv p h.1, one_pow]

/-- Completely multiplicative functions agreeing at primes agree on positive integers. -/
theorem cm_ext {a b : ℕ → ℂ} (ha : IsCompletelyMultiplicative a)
    (hb : IsCompletelyMultiplicative b) (h : ∀ p : ℕ, p.Prime → a p = b p) :
    ∀ n : ℕ, 1 ≤ n → a n = b n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases h1 : n = 1
    · rw [h1, ha.1, hb.1]
    have hp := Nat.minFac_prime h1
    obtain ⟨m, hm⟩ := Nat.minFac_dvd n
    have hm1 : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · rw [h0, mul_zero] at hm; omega
      · exact h0
    have hlt : m < n := by
      have h2 := Nat.mul_le_mul_right m hp.two_le
      omega
    have e := ih m hlt hm1
    have e1 := ha.2 _ _ hp.one_le hm1
    have e2 := hb.2 _ _ hp.one_le hm1
    rw [← hm] at e1 e2
    rw [e1, e2, h _ hp, e]

/-- Prime values of `χ̃`. -/
def tildeVal (g : ℕ → ℂ) {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (p : ℕ) : ℂ :=
  if p ∣ q then g p * (p : ℂ) ^ (-(t : ℂ) * Complex.I) else χ (p : ZMod q)

/-- Prime values of `h`. -/
def hVal (g : ℕ → ℂ) {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (p : ℕ) : ℂ :=
  if p ∣ q then 1
  else g p * starRingEnd ℂ (χ (p : ZMod q)) * (p : ℂ) ^ (-(t : ℂ) * Complex.I)

/-- The modified character `χ̃`. -/
def tildeChi (g : ℕ → ℂ) {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) : ℕ → ℂ :=
  ofPrimes (tildeVal g χ t)

/-- The factor `h` in `g = χ̃ · n^{it} · h`. -/
def hFac (g : ℕ → ℂ) {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) : ℕ → ℂ :=
  ofPrimes (hVal g χ t)

theorem tildeChi_isCompletelyMultiplicative (g : ℕ → ℂ) {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) : IsCompletelyMultiplicative (tildeChi g χ t) :=
  ofPrimes_isCompletelyMultiplicative _

theorem hFac_isCompletelyMultiplicative (g : ℕ → ℂ) {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) : IsCompletelyMultiplicative (hFac g χ t) :=
  ofPrimes_isCompletelyMultiplicative _

theorem norm_natCast_cpow_it {p : ℕ} (hp : 0 < p) (s : ℂ) (hs : s.re = 0) :
    ‖(p : ℂ) ^ s‖ = 1 := by
  rw [Complex.norm_eq_abs, ← Complex.ofReal_natCast,
    Complex.abs_cpow_eq_rpow_re_of_pos (by exact_mod_cast hp), hs, Real.rpow_zero]

theorem re_neg_it (t : ℝ) : (-(t : ℂ) * Complex.I).re = 0 := by
  simp [Complex.mul_re]

theorem norm_chi_prime {q : ℕ} (χ : DirichletCharacter ℂ q) {p : ℕ} (hp : p.Prime)
    (hpq : ¬ p ∣ q) : ‖χ (p : ZMod q)‖ = 1 := by
  have hq : q ≠ 0 := by rintro rfl; exact hpq (dvd_zero p)
  haveI : NeZero q := ⟨hq⟩
  have hc : p.Coprime q := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpq
  have h := DirichletCharacter.unit_norm_eq_one χ (ZMod.unitOfCoprime p hc)
  rwa [ZMod.coe_unitOfCoprime] at h

theorem chi_prime_of_dvd {q : ℕ} (χ : DirichletCharacter ℂ q) {p : ℕ} (hp : p.Prime)
    (hpq : p ∣ q) : χ (p : ZMod q) = 0 := by
  refine MulChar.map_nonunit χ ?_
  rw [ZMod.isUnit_iff_coprime]
  exact fun h => (Nat.Prime.coprime_iff_not_dvd hp).mp h hpq

theorem tildeChi_norm_one {g : ℕ → ℂ} (hg : ∀ n : ℕ, 1 ≤ n → ‖g n‖ = 1)
    {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ‖tildeChi g χ t n‖ = 1 := by
  refine ofPrimes_norm_one (fun p hp => ?_) hn
  unfold tildeVal
  split_ifs with h
  · rw [norm_mul, hg p hp.one_le, norm_natCast_cpow_it hp.pos _ (re_neg_it t), one_mul]
  · exact norm_chi_prime χ hp h

theorem hFac_norm_one {g : ℕ → ℂ} (hg : ∀ n : ℕ, 1 ≤ n → ‖g n‖ = 1)
    {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ‖hFac g χ t n‖ = 1 := by
  refine ofPrimes_norm_one (fun p hp => ?_) hn
  unfold hVal
  split_ifs with h
  · exact norm_one
  · rw [norm_mul, norm_mul, hg p hp.one_le, RCLike.norm_conj, norm_chi_prime χ hp h,
      norm_natCast_cpow_it hp.pos _ (re_neg_it t), one_mul, one_mul]

theorem tildeChi_prime_of_not_dvd {g : ℕ → ℂ} {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ)
    {p : ℕ} (hp : ¬ p ∣ q) (hpprime : p.Prime) : tildeChi g χ t p = χ (p : ZMod q) := by
  rw [tildeChi, ofPrimes_prime hpprime, tildeVal, if_neg hp]

theorem tildeChi_prime_of_dvd {g : ℕ → ℂ} {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ)
    {p : ℕ} (hp : p ∣ q) (hpprime : p.Prime) :
    tildeChi g χ t p = g p * (p : ℂ) ^ (-(t : ℂ) * Complex.I) := by
  rw [tildeChi, ofPrimes_prime hpprime, tildeVal, if_pos hp]

theorem hFac_prime_of_dvd {g : ℕ → ℂ} {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ)
    {p : ℕ} (hp : p ∣ q) : hFac g χ t p = 1 := by
  unfold hFac ofPrimes
  rw [Finsupp.prod]
  refine Finset.prod_eq_one fun r hr => ?_
  have h := prime_of_factorization_ne_zero (Finsupp.mem_support_iff.mp hr)
  rw [hVal, if_pos (h.2.trans hp), one_pow]

theorem hFac_prime_of_not_dvd {g : ℕ → ℂ} {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ)
    {p : ℕ} (hp : ¬ p ∣ q) (hpprime : p.Prime) :
    hFac g χ t p =
      g p * starRingEnd ℂ (χ (p : ZMod q)) * (p : ℂ) ^ (-(t : ℂ) * Complex.I) := by
  rw [hFac, ofPrimes_prime hpprime, hVal, if_neg hp]

theorem factorization_eq {g : ℕ → ℂ} (hg : IsCompletelyMultiplicative g)
    (_hgunit : ∀ n : ℕ, 1 ≤ n → ‖g n‖ = 1) {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ)
    {n : ℕ} (hn : 1 ≤ n) :
    g n = tildeChi g χ t n * (n : ℂ) ^ ((t : ℂ) * Complex.I) * hFac g χ t n := by
  have hb : IsCompletelyMultiplicative (fun n : ℕ =>
      tildeChi g χ t n * (n : ℂ) ^ ((t : ℂ) * Complex.I) * hFac g χ t n) := by
    refine ⟨?_, fun a b ha hb => ?_⟩
    · simp only [(tildeChi_isCompletelyMultiplicative g χ t).1,
        (hFac_isCompletelyMultiplicative g χ t).1, Nat.cast_one, Complex.one_cpow, mul_one]
    · simp only [(tildeChi_isCompletelyMultiplicative g χ t).2 a b ha hb,
        (hFac_isCompletelyMultiplicative g χ t).2 a b ha hb, Nat.cast_mul,
        Complex.natCast_mul_natCast_cpow]
      ring
  refine cm_ext hg hb (fun p hp => ?_) n hn
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hcancel : (p : ℂ) ^ (-(t : ℂ) * Complex.I) * (p : ℂ) ^ ((t : ℂ) * Complex.I) = 1 := by
    rw [← Complex.cpow_add _ _ hp0, neg_mul, neg_add_cancel, Complex.cpow_zero]
  by_cases h : p ∣ q
  · rw [tildeChi_prime_of_dvd χ t h hp, hFac_prime_of_dvd χ t h, mul_one, mul_assoc,
      hcancel, mul_one]
  · rw [tildeChi_prime_of_not_dvd χ t h hp, hFac_prime_of_not_dvd χ t h hp]
    have hχ : χ (p : ZMod q) * starRingEnd ℂ (χ (p : ZMod q)) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_abs, ← Complex.norm_eq_abs,
        norm_chi_prime χ hp h]
      simp
    calc g p = g p * (χ (p : ZMod q) * starRingEnd ℂ (χ (p : ZMod q))) *
          ((p : ℂ) ^ (-(t : ℂ) * Complex.I) * (p : ℂ) ^ ((t : ℂ) * Complex.I)) := by
          rw [hχ, hcancel, mul_one, mul_one]
      _ = _ := by ring

theorem pretentiousDist_eq_pret1 (g : ℕ → ℂ) {q : ℕ} (χ : DirichletCharacter ℂ q) (t X : ℝ) :
    pretentiousDist g χ t X = pret1 (fun p => g p * starRingEnd ℂ (χ (p : ZMod q)) *
      (p : ℂ) ^ (-(t : ℂ) * Complex.I)) X := rfl

theorem mem_primesTo {p : ℕ} {Y : ℝ} (h : p ∈ primesTo Y) : p.Prime ∧ (p : ℝ) ≤ Y := by
  obtain ⟨h1, hp⟩ := Finset.mem_filter.mp h
  refine ⟨hp, ?_⟩
  exact (Nat.le_floor_iff' hp.ne_zero).mp (Finset.mem_Icc.mp h1).2

theorem pret1_mono {f : ℕ → ℂ} {Y Z : ℝ} (hYZ : Y ≤ Z)
    (hf : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Z → (f p).re ≤ 1) : pret1 f Y ≤ pret1 f Z := by
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p hp _ => ?_)
  · exact Finset.filter_subset_filter _ (Finset.Icc_subset_Icc le_rfl (Nat.floor_mono hYZ))
  · have h := mem_primesTo hp
    exact div_nonneg (by have := hf p h.1 h.2; linarith) (Nat.cast_nonneg _)

theorem pretentious_triangle {f₁ f₂ : ℕ → ℂ} {Y : ℝ}
    (h₁ : ∀ p ∈ primesTo Y, ‖f₁ p‖ ≤ 1) (h₂ : ∀ p ∈ primesTo Y, ‖f₂ p‖ ≤ 1) :
    pret1 (fun p => f₁ p * starRingEnd ℂ (f₂ p)) Y ≤ 2 * pret1 f₁ Y + 2 * pret1 f₂ Y := by
  unfold pret1
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [mul_div_assoc', mul_div_assoc', ← add_div]
  exact div_le_div_of_nonneg_right (re_mul_conj_le (h₁ p hp) (h₂ p hp)) (Nat.cast_nonneg _)

theorem hFac_pret1_le {g : ℕ → ℂ} {q : ℕ} (χ : DirichletCharacter ℂ q) (t X : ℝ) :
    pret1 (hFac g χ t) X ≤ pretentiousDist g χ t X := by
  rw [pretentiousDist_eq_pret1]
  unfold pret1
  refine Finset.sum_le_sum fun p hp => ?_
  have hpp := (mem_primesTo hp).1
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  by_cases h : p ∣ q
  · rw [hFac_prime_of_dvd χ t h]
    simp only [chi_prime_of_dvd χ hpp h, map_zero, mul_zero, zero_mul, Complex.zero_re,
      Complex.one_re]
    norm_num
  · rw [hFac_prime_of_not_dvd χ t h hpp]

end ErdosDiscrepancy.Impl.BorweinChoiCoons
