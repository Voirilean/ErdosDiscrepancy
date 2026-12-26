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

/-! ### Shared sums and residue classes used by cards M04C–M04H -/

/-- `∑_{n ≥ 1} ‖∑_{1 ≤ m ≤ H} f (n + m)‖² / n^{1 + 1/log X}`. The `n = 0` term is `0`. -/
def Wsum (f : ℕ → ℂ) (X : ℝ) (H : ℕ) : ℝ :=
  ∑' n : ℕ, ‖∑ m ∈ Finset.Icc 1 H, f (n + m)‖ ^ 2 / (n : ℝ) ^ (1 + 1 / Real.log X)

/-- `∑_{n ≥ 1, n ≡ b (mod r)} h n / n^{1 + 1/log X}`. The `n = 0` term is `0`. -/
def classSum (h : ℕ → ℂ) (X : ℝ) (r b : ℕ) : ℂ :=
  ∑' n : ℕ, if n % r = b % r then h n / (((n : ℝ) ^ (1 + 1 / Real.log X) : ℝ) : ℂ) else 0

/-- The class `a (mod q^k)` is good: for every prime `p ∣ q` (with `q ≠ 0`, see `goodClass_iff`),
no `a + m` with `1 ≤ m ≤ 2 * H` is divisible by `p^k`. -/
def GoodClass (q k H a : ℕ) : Prop :=
  ∀ p ∈ q.primeFactors, ∀ m ∈ Finset.Icc 1 (2 * H), ¬ p ^ k ∣ a + m

instance (q k H a : ℕ) : Decidable (GoodClass q k H a) := by
  unfold GoodClass; infer_instance

theorem goodClass_iff {q : ℕ} (hq : q ≠ 0) (k H a : ℕ) :
    GoodClass q k H a ↔
      ∀ p : ℕ, p.Prime → p ∣ q → ∀ m ∈ Finset.Icc 1 (2 * H), ¬ p ^ k ∣ a + m := by
  unfold GoodClass
  constructor
  · intro h p hp hpq
    exact h p (Nat.mem_primeFactors.mpr ⟨hp, hpq, hq⟩)
  · intro h p hp
    have h' := Nat.mem_primeFactors.mp hp
    exact h p h'.1 h'.2.1

theorem goodClass_one (k H a : ℕ) : GoodClass 1 k H a := by
  simp [GoodClass]

theorem summable_logWeight {X : ℝ} (hX : 1 < X) :
    Summable (fun n : ℕ => 1 / (n : ℝ) ^ (1 + 1 / Real.log X)) := by
  apply Real.summable_one_div_nat_rpow.mpr
  have h := Real.log_pos hX
  have : 0 < 1 / Real.log X := by positivity
  linarith

theorem Wsum_nonneg (f : ℕ → ℂ) (X : ℝ) (H : ℕ) : 0 ≤ Wsum f X H :=
  tsum_nonneg fun n => by positivity

theorem Wsum_summable {f : ℕ → ℂ} (hf : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) {X : ℝ} (hX : 1 < X)
    (H : ℕ) : Summable (fun n : ℕ =>
      ‖∑ m ∈ Finset.Icc 1 H, f (n + m)‖ ^ 2 / (n : ℝ) ^ (1 + 1 / Real.log X)) := by
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    ((summable_logWeight hX).mul_left ((H : ℝ) ^ 2))
  have hb : ‖∑ m ∈ Finset.Icc 1 H, f (n + m)‖ ≤ (H : ℝ) := by
    calc ‖∑ m ∈ Finset.Icc 1 H, f (n + m)‖ ≤ ∑ m ∈ Finset.Icc 1 H, ‖f (n + m)‖ := norm_sum_le _ _
      _ ≤ ∑ _m ∈ Finset.Icc 1 H, (1 : ℝ) := by
          refine Finset.sum_le_sum fun m hm => hf _ ?_
          have := (Finset.mem_Icc.mp hm).1
          omega
      _ = (H : ℝ) := by simp
  rw [mul_one_div]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hb 2) (by positivity)

theorem Wsum_congr {f g : ℕ → ℂ} (hfg : ∀ n : ℕ, 1 ≤ n → f n = g n) (X : ℝ) (H : ℕ) :
    Wsum f X H = Wsum g X H := by
  unfold Wsum
  refine tsum_congr fun n => ?_
  have : ∑ m ∈ Finset.Icc 1 H, f (n + m) = ∑ m ∈ Finset.Icc 1 H, g (n + m) :=
    Finset.sum_congr rfl fun m hm => hfg _ (by have := (Finset.mem_Icc.mp hm).1; omega)
  rw [this]

theorem classSum_summable {h : ℕ → ℂ} (hh : ∀ n : ℕ, 1 ≤ n → ‖h n‖ ≤ 1) {X : ℝ} (hX : 1 < X)
    (r b : ℕ) : Summable (fun n : ℕ =>
      if n % r = b % r then h n / (((n : ℝ) ^ (1 + 1 / Real.log X) : ℝ) : ℂ) else 0) := by
  refine Summable.of_norm_bounded _ (summable_logWeight hX) fun n => ?_
  split_ifs
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hne : (1 + 1 / Real.log X) ≠ 0 := by
        have := Real.log_pos hX
        positivity
      rw [Nat.cast_zero, Real.zero_rpow hne, Complex.ofReal_zero, div_zero, norm_zero, div_zero]
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_right (hh n hn) (by positivity)
  · rw [norm_zero]
    positivity

theorem classSum_mod (h : ℕ → ℂ) (X : ℝ) (r b : ℕ) :
    classSum h X r (b % r) = classSum h X r b := by
  simp [classSum, Nat.mod_mod]

theorem classSum_one (h : ℕ → ℂ) (X : ℝ) (b : ℕ) : classSum h X 1 b = classSum h X 1 1 := by
  simp [classSum, Nat.mod_one]

/-! ### Uniform forms of the §4 estimates

The locked targets of cards M04C, M04E and M04G choose their constants after the data, which the
assembly M04H cannot use. Those cards therefore first prove the uniform statement below (lemma name
as indicated) and then obtain their target signature from it with the `*_of_uniform` lemma. M04H
uses only the uniform forms. -/

/-- Uniform Lemma 4.1: the threshold `X₁` depends only on `r`, `δ`, `A`.
Card M04C proves `t_bound_uniform : TBoundUniform`. -/
def TBoundUniform : Prop :=
  ∀ (r : ℕ) [NeZero r] (δ A : ℝ), 0 < δ → δ ≤ 1 / 2 → 1 ≤ A →
    ∃ X₁ : ℝ, 3 ≤ X₁ ∧
      ∀ g : ℕ → ℂ, IsCompletelyMultiplicative g → (∀ n : ℕ, 1 ≤ n → ‖g n‖ = 1) →
      ∀ (q q' : ℕ) [NeZero q] [NeZero q'] (χ : DirichletCharacter ℂ q)
        (χ' : DirichletCharacter ℂ q'), q ∣ r → q' ∣ r →
      ∀ X : ℝ, X₁ ≤ X → ∀ t t' : ℝ,
        |t'| ≤ A * X ^ δ → |t| ≤ A * X →
        pretentiousDist g χ' t' (X ^ δ) ≤ A →
        pretentiousDist g χ t X ≤ A →
        |t| ≤ (A + 1) * X ^ δ

open MeasureTheory in
/-- Uniform weighted second moment: the event `E` is chosen before `q`, `χ`, `t`.
Card M04C proves `weighted_moment_uniform : WeightedMomentUniform`. -/
def WeightedMomentUniform.{u} : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (g : Ω → ℕ → ℂ),
    (∀ n : ℕ, 1 ≤ n → Measurable (fun ω => g ω n)) →
    (∀ (ω : Ω) (n : ℕ), 1 ≤ n → ‖g ω n‖ = 1) →
    (∀ᵐ ω ∂μ, IsCompletelyMultiplicative (g ω)) →
    ∀ (A C X δ ε : ℝ) (H : ℕ), 0 ≤ A → 0 < C → 3 ≤ X → 0 < δ → δ ≤ 1 / 2 → 0 < ε → ε < 1 →
      1 ≤ H → (H : ℝ) ^ 2 * δ ≤ 1 → (H : ℝ) ^ 2 * A ≤ X ^ δ → (H : ℝ) ^ 2 ≤ Real.log X →
      (∀ n : ℕ, 1 ≤ n → ∫ ω, ‖∑ j ∈ Finset.Icc 1 n, g ω j‖ ^ 2 ∂μ ≤ C ^ 2) →
      ∃ E : Set Ω, MeasurableSet E ∧ μ Eᶜ ≤ ENNReal.ofReal ε ∧
        ∀ ω ∈ E, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ),
          |t| ≤ A * X ^ δ →
          (1 / (H : ℝ)) * ∑ H' ∈ Finset.Icc (H + 1) (2 * H),
              Wsum (fun n => tildeChi (g ω) χ t n * hFac (g ω) χ t n) X H'
            ≤ ((32 * C ^ 2 + 96) / ε) * Real.log X

/-- Uniform equidistribution of `h`: `K₁` depends only on `A`, and `K₂`, `K₃` only on `q`, `k`,
`A`. Card M04E proves `equidistribution_uniform : EquidistributionUniform`. -/
def EquidistributionUniform : Prop :=
  ∀ A : ℝ, 1 ≤ A →
    ∃ K₁ : ℝ, 0 < K₁ ∧ ∀ (q : ℕ) [NeZero q] (k : ℕ), 1 ≤ k →
      ∃ K₂ K₃ : ℝ, 0 ≤ K₂ ∧ 0 ≤ K₃ ∧
        ∀ g : ℕ → ℂ, IsCompletelyMultiplicative g → (∀ n : ℕ, 1 ≤ n → ‖g n‖ = 1) →
        ∀ (χ : DirichletCharacter ℂ q) (t X : ℝ), 3 ≤ X → pret1 (hFac g χ t) X ≤ A →
          (∀ r : ℕ, r ∣ q ^ k → ∀ b : ℕ,
              ‖classSum (hFac g χ t) X r b
                  - Complex.ofReal ((1 : ℝ) / (r : ℝ)) * classSum (hFac g χ t) X 1 1‖
                ≤ K₂ * Real.exp (K₃ * Real.sqrt (Real.log (Real.log X)))) ∧
          K₁ * Real.log X ≤ ‖classSum (hFac g χ t) X 1 1‖

/-- Uniform contradiction: `H₀` depends only on `q` and `K'`.
Card M04G proves `contra_false_uniform : ContraFalseUniform`. -/
def ContraFalseUniform : Prop :=
  ∀ (q : ℕ) [NeZero q] (K' : ℝ), 0 ≤ K' →
    ∃ H₀ : ℕ, 1 ≤ H₀ ∧
      ∀ g : ℕ → ℂ, IsCompletelyMultiplicative g → (∀ n : ℕ, 1 ≤ n → ‖g n‖ = 1) →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ (t : ℝ) (H k : ℕ),
        H₀ ≤ H → 1 ≤ k →
        2 * (H : ℝ) * (q : ℝ) ≤ (2 ^ k : ℝ) →
        4 * (H : ℝ) ≤ ((q ^ k : ℕ) : ℝ) →
        (1 / ((q ^ k : ℕ) : ℝ)) *
            ∑ a ∈ (Finset.Icc 1 (q ^ k)).filter (fun a => GoodClass q k H a),
              (1 / (H : ℝ)) * ∑ H' ∈ Finset.Icc (H + 1) (2 * H),
                  ‖∑ m ∈ Finset.Icc 1 H', tildeChi g χ t (a + m)‖ ^ 2
          ≤ K' →
        False

/-- The signature of target M04C (Lemma 4.1) follows from the uniform form. -/
theorem t_bound_of_uniform (hu : TBoundUniform)
    {g : ℕ → ℂ} (hg : IsCompletelyMultiplicative g)
    (hgunit : ∀ n : ℕ, 1 ≤ n → ‖g n‖ = 1)
    {q q' r : ℕ} [NeZero q] [NeZero q'] [NeZero r]
    (χ : DirichletCharacter ℂ q) (χ' : DirichletCharacter ℂ q')
    (hrq : q ∣ r) (hrq' : q' ∣ r)
    {δ A : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (hA : 1 ≤ A) :
    ∃ X₁ : ℝ, 3 ≤ X₁ ∧ ∀ X : ℝ, X₁ ≤ X → ∀ t t' : ℝ,
      |t'| ≤ A * X ^ δ → |t| ≤ A * X →
      pretentiousDist g χ' t' (X ^ δ) ≤ A →
      pretentiousDist g χ t X ≤ A →
      |t| ≤ (A + 1) * X ^ δ := by
  obtain ⟨X₁, hX₁, h⟩ := hu r δ A hδ hδ2 hA
  exact ⟨X₁, hX₁, fun X hX t t' h1 h2 h3 h4 =>
    h g hg hgunit q q' χ χ' hrq hrq' X hX t t' h1 h2 h3 h4⟩

open MeasureTheory in
/-- The signature of target M04C (weighted moment) follows from the uniform form. -/
theorem weighted_moment_of_uniform.{u} (hu : WeightedMomentUniform.{u})
    {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (g : Ω → ℕ → ℂ)
    (hgmeas : ∀ n : ℕ, 1 ≤ n → Measurable (fun ω => g ω n))
    (hgunit : ∀ (ω : Ω) (n : ℕ), 1 ≤ n → ‖g ω n‖ = 1)
    (hgcm : ∀ᵐ ω ∂μ, IsCompletelyMultiplicative (g ω))
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ)
    {A C X δ ε : ℝ} {H : ℕ}
    (hA : 0 ≤ A) (hC : 0 < C) (hX : 3 ≤ X) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (hε : 0 < ε) (hε2 : ε < 1) (hH : 1 ≤ H)
    (hδH : (H : ℝ) ^ 2 * δ ≤ 1) (hHA : (H : ℝ) ^ 2 * A ≤ X ^ δ)
    (hXH : (H : ℝ) ^ 2 ≤ Real.log X)
    (ht : |t| ≤ A * X ^ δ)
    (hL2 : ∀ n : ℕ, 1 ≤ n → ∫ ω, ‖∑ j ∈ Finset.Icc 1 n, g ω j‖ ^ 2 ∂μ ≤ C ^ 2) :
    ∃ E : Set Ω, MeasurableSet E ∧ μ Eᶜ ≤ ENNReal.ofReal ε ∧
      ∀ ω ∈ E,
        (1 / (H : ℝ)) * ∑ H' ∈ Finset.Icc (H + 1) (2 * H),
            Wsum (fun n => tildeChi (g ω) χ t n * hFac (g ω) χ t n) X H'
          ≤ ((32 * C ^ 2 + 96) / ε) * Real.log X := by
  obtain ⟨E, hE, hμ, h⟩ :=
    hu μ g hgmeas hgunit hgcm A C X δ ε H hA hC hX hδ hδ2 hε hε2 hH hδH hHA hXH hL2
  exact ⟨E, hE, hμ, fun ω hω => h ω hω q χ t ht⟩

/-- The signature of target M04E follows from the uniform form: its `K₂` may depend on `X`. -/
theorem equidistribution_of_uniform (hu : EquidistributionUniform)
    {g : ℕ → ℂ} (hg : IsCompletelyMultiplicative g)
    (hgunit : ∀ n : ℕ, 1 ≤ n → ‖g n‖ = 1)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ)
    {X A : ℝ} {k : ℕ} (hX : 3 ≤ X) (hk : 1 ≤ k) (hA : 1 ≤ A)
    (hgap : pret1 (hFac g χ t) X ≤ A) :
    ∃ K₁ K₂ : ℝ, 0 < K₁ ∧ 0 ≤ K₂ ∧
      (∀ r : ℕ, r ∣ q ^ k → ∀ b : ℕ,
          ‖classSum (hFac g χ t) X r b
              - Complex.ofReal ((1 : ℝ) / (r : ℝ)) * classSum (hFac g χ t) X 1 1‖
            ≤ K₂ * Real.exp (Real.sqrt (Real.log (Real.log X)))) ∧
      K₁ * Real.log X ≤ ‖classSum (hFac g χ t) X 1 1‖ := by
  obtain ⟨K₁, hK₁, h1⟩ := hu A hA
  obtain ⟨K₂, K₃, hK₂, _, h2⟩ := h1 q k hk
  have h3 := h2 g hg hgunit χ t X hX hgap
  refine ⟨K₁, K₂ * Real.exp ((K₃ - 1) * Real.sqrt (Real.log (Real.log X))), hK₁,
    mul_nonneg hK₂ (Real.exp_pos _).le, fun r hr b => (h3.1 r hr b).trans (le_of_eq ?_), h3.2⟩
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- The signature of target M04G follows from the uniform form. -/
theorem contra_false_of_uniform (hu : ContraFalseUniform)
    {g : ℕ → ℂ} (hg : IsCompletelyMultiplicative g)
    (hgunit : ∀ n : ℕ, 1 ≤ n → ‖g n‖ = 1)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive) (t : ℝ)
    {K' : ℝ} (hK' : 0 ≤ K') :
    ∃ H₀ : ℕ, 1 ≤ H₀ ∧ ∀ H k : ℕ, ∀ X : ℝ,
      H₀ ≤ H → 1 ≤ k → 3 ≤ X →
      2 * (H : ℝ) * (q : ℝ) ≤ (2 ^ k : ℝ) →
      4 * (H : ℝ) ≤ ((q ^ k : ℕ) : ℝ) →
      (1 / ((q ^ k : ℕ) : ℝ)) *
          ∑ a ∈ (Finset.Icc 1 (q ^ k)).filter (fun a => GoodClass q k H a),
            (1 / (H : ℝ)) * ∑ H' ∈ Finset.Icc (H + 1) (2 * H),
                ‖∑ m ∈ Finset.Icc 1 H', tildeChi g χ t (a + m)‖ ^ 2
        ≤ K' →
      False := by
  obtain ⟨H₀, hH₀, h⟩ := hu q K' hK'
  exact ⟨H₀, hH₀, fun H k _ hH hk _ h2 h4 hle => h g hg hgunit χ hprim t H k hH hk h2 h4 hle⟩

end ErdosDiscrepancy.Impl.BorweinChoiCoons
