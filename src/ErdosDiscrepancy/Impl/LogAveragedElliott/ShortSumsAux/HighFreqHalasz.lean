import Mathlib
import SelbergSieve.Impl.GreenTao.ChenCount.TripleAmbient.Mertens
import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.DistanceLowerBound
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.ComplexHalasz
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.SmoothCount

noncomputable section

set_option maxHeartbeats 800000

open scoped BigOperators Classical Real
open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.Defs
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

lemma isCompletelyMultiplicative_mul {f g : ℕ → ℂ}
    (hf : IsCompletelyMultiplicative f) (hg : IsCompletelyMultiplicative g) :
    IsCompletelyMultiplicative (fun n => f n * g n) := by
  refine ⟨by simp [hf.1, hg.1], ?_⟩
  intro m n hm hn
  change f (m * n) * g (m * n) = (f m * g m) * (f n * g n)
  rw [hf.2 m n hm hn, hg.2 m n hm hn]
  ring

lemma sieveFn_mul_apply (keepPrime : ℕ → Prop) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    sieveFn keepPrime (m * n) = sieveFn keepPrime m * sieveFn keepPrime n :=
  (sieveFn_basic keepPrime).2.1.2 m n hm hn

lemma norm_sieveFn_le_one (keepPrime : ℕ → Prop) (n : ℕ) :
    ‖sieveFn keepPrime n‖ ≤ 1 := by
  rcases (sieveFn_basic keepPrime).2.2.1 n with h | h <;> simp [h]

lemma mul_sieveFn_one_bounded {f : ℕ → ℂ} (hf1 : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1)
    (keepPrime : ℕ → Prop) :
    ∀ n : ℕ, 1 ≤ n → ‖f n * sieveFn keepPrime n‖ ≤ 1 := by
  intro n hn
  rw [norm_mul]
  calc ‖f n‖ * ‖sieveFn keepPrime n‖ ≤ 1 * 1 :=
        mul_le_mul (hf1 n hn) (norm_sieveFn_le_one keepPrime n) (norm_nonneg _) (by norm_num)
    _ = 1 := one_mul 1

lemma sieveFn_one_apply (keepPrime : ℕ → Prop) : sieveFn keepPrime 1 = 1 :=
  (sieveFn_basic keepPrime).1

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-- The prime `p` lies in the interval `[P,Q]`. -/
def rangePrime (P Q : ℝ) (p : ℕ) : Prop :=
  P ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q

lemma factorization_prime_pow_mul {p : ℕ} (hp : Nat.Prime p) (e q : ℕ) :
    (p ^ e).factorization q = if q = p then e else 0 := by
  rw [Nat.factorization_pow, hp.factorization]
  by_cases hqp : q = p
  · subst hqp
    simp
  · simp [Finsupp.single_apply, hqp, Ne.symm hqp]

lemma factorization_prod_prime_pow (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (e : ℕ → ℕ) (q : ℕ) :
    (∏ p ∈ S, p ^ e p).factorization q = if q ∈ S then e q else 0 := by
  classical
  revert hS
  refine Finset.induction_on_max S ?_ ?_
  · intro hS
    simp [Nat.factorization_one]
  · intro a S haS ih hS
    have ha : Nat.Prime a := hS a (Finset.mem_insert_self a S)
    have hS' : ∀ p ∈ S, Nat.Prime p := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have ih' := ih hS'
    have hprod_ne : (∏ p ∈ S, p ^ e p) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hS' p hp).ne_zero
    have haS' : a ∉ S := fun hmem => absurd (haS a hmem) (lt_irrefl a)
    rw [Finset.prod_insert haS', Nat.factorization_mul (pow_ne_zero _ ha.ne_zero) hprod_ne]
    rw [Finsupp.add_apply, factorization_prime_pow_mul ha (e a) q, ih']
    by_cases hqa : q = a
    · subst hqa
      simp [haS']
    · simp [hqa]

lemma nat_eq_prod_primeFactors_factorization {n : ℕ} (hn : n ≠ 0) :
    n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
  calc n = n.factorization.prod (fun p e => p ^ e) :=
        (Nat.factorization_prod_pow_eq_self hn).symm
    _ = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
        rw [Finsupp.prod_of_support_subset (n.factorization)
          (by rw [Nat.support_factorization]) (fun p e => p ^ e) (by intro p hp; simp)]

/-- Predicate: every prime factor of `n` lies in `[P,Q]`. -/
def inPrimeRange (P Q : ℝ) (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → rangePrime P Q p

/-- Predicate: no prime factor of `n` lies in `[P,Q]`. -/
def outPrimeRange (P Q : ℝ) (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → ¬ rangePrime P Q p

/-- The `[P,Q]`-part of `n`: the product of the prime powers `p ^ v_p(n)` over primes
`p ∈ [P,Q]`. -/
def inRangePart (P Q : ℝ) (n : ℕ) : ℕ := by
  classical
  exact ∏ p ∈ n.primeFactors.filter (fun p => rangePrime P Q p), p ^ n.factorization p

/-- The complementary part of `n` (primes outside `[P,Q]`). -/
def outRangePart (P Q : ℝ) (n : ℕ) : ℕ := by
  classical
  exact ∏ p ∈ n.primeFactors.filter (fun p => ¬ rangePrime P Q p), p ^ n.factorization p

lemma inRangePart_mul_outRangePart (P Q : ℝ) {n : ℕ} (hn : n ≠ 0) :
    inRangePart P Q n * outRangePart P Q n = n := by
  classical
  unfold inRangePart outRangePart
  rw [Finset.prod_filter_mul_prod_filter_not (n.primeFactors)
    (fun p => rangePrime P Q p) (fun p => p ^ n.factorization p)]
  exact (nat_eq_prod_primeFactors_factorization hn).symm

lemma one_le_inRangePart (P Q : ℝ) (n : ℕ) : 1 ≤ inRangePart P Q n := by
  classical
  unfold inRangePart
  exact Finset.one_le_prod' fun p hp =>
    Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

lemma one_le_outRangePart (P Q : ℝ) (n : ℕ) : 1 ≤ outRangePart P Q n := by
  classical
  unfold outRangePart
  exact Finset.one_le_prod' fun p hp =>
    Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

lemma inPrimeRange_inRangePart (P Q : ℝ) (n : ℕ) : inPrimeRange P Q (inRangePart P Q n) := by
  classical
  intro p hp hpdvd
  unfold inRangePart at hpdvd
  have hpdvd' : p ∣ (n.primeFactors.filter (fun p => rangePrime P Q p)).prod
      (fun a => a ^ n.factorization a) := hpdvd
  obtain ⟨a, ha, hpa⟩ :=
    (Prime.dvd_finset_prod_iff (p := p) hp.prime (g := fun a => a ^ n.factorization a)).mp hpdvd'
  have ha' := Finset.mem_filter.mp ha
  have hap : a.Prime := Nat.prime_of_mem_primeFactors ha'.1
  have hpa_eq : p = a := by
    have h := (Nat.dvd_prime hap).mp (hp.dvd_of_dvd_pow hpa)
    rcases h with h1 | h2
    · exact absurd h1 hp.ne_one
    · exact h2
  rw [hpa_eq]
  exact ha'.2

lemma outPrimeRange_outRangePart (P Q : ℝ) (n : ℕ) : outPrimeRange P Q (outRangePart P Q n) := by
  classical
  intro p hp hpdvd hrange
  unfold outRangePart at hpdvd
  have hpdvd' : p ∣ (n.primeFactors.filter (fun p => ¬ rangePrime P Q p)).prod
      (fun a => a ^ n.factorization a) := hpdvd
  obtain ⟨a, ha, hpa⟩ :=
    (Prime.dvd_finset_prod_iff (p := p) hp.prime (g := fun a => a ^ n.factorization a)).mp hpdvd'
  have ha' := Finset.mem_filter.mp ha
  have hap : a.Prime := Nat.prime_of_mem_primeFactors ha'.1
  have hpa_eq : p = a := by
    have h := (Nat.dvd_prime hap).mp (hp.dvd_of_dvd_pow hpa)
    rcases h with h1 | h2
    · exact absurd h1 hp.ne_one
    · exact h2
  rw [hpa_eq] at hrange
  exact ha'.2 hrange

lemma inPrimeRange_iff_primeFactors (P Q : ℝ) {n : ℕ} (hn : n ≠ 0) :
    inPrimeRange P Q n ↔ ∀ p ∈ n.primeFactors, rangePrime P Q p := by
  constructor
  · intro h p hp
    exact h p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
  · intro h p hp hpn
    exact h p (Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩)

lemma outPrimeRange_iff_primeFactors (P Q : ℝ) {n : ℕ} (hn : n ≠ 0) :
    outPrimeRange P Q n ↔ ∀ p ∈ n.primeFactors, ¬ rangePrime P Q p := by
  constructor
  · intro h p hp
    exact h p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
  · intro h p hp hpn
    exact h p (Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩)

lemma factorization_inRangePart (P Q : ℝ) {n : ℕ} (hn : n ≠ 0) (q : ℕ) :
    (inRangePart P Q n).factorization q =
      if rangePrime P Q q then n.factorization q else 0 := by
  classical
  unfold inRangePart
  rw [factorization_prod_prime_pow _
    (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)]
  by_cases hqP : q.Prime
  · by_cases hqr : rangePrime P Q q
    · rw [if_pos hqr]
      by_cases hmem : q ∈ n.primeFactors.filter (fun p => rangePrime P Q p)
      · simp [hmem]
      · rw [if_neg hmem]
        have hnd : ¬ q ∣ n := by
          intro hd
          exact hmem (Finset.mem_filter.mpr
            ⟨Nat.mem_primeFactors.mpr ⟨hqP, hd, hn⟩, hqr⟩)
        rw [Nat.factorization_eq_zero_of_not_dvd hnd]
    · rw [if_neg hqr]
      have hmem : q ∉ n.primeFactors.filter (fun p => rangePrime P Q p) := by
        intro h
        exact hqr (Finset.mem_filter.mp h).2
      simp [hmem]
  · have hmem : q ∉ n.primeFactors.filter (fun p => rangePrime P Q p) := by
      intro h
      exact hqP (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1)
    by_cases hqr : rangePrime P Q q
    · rw [if_pos hqr, if_neg hmem]
      exact ((Nat.factorization_eq_zero_iff n q).mpr (Or.inl hqP)).symm
    · simp [hmem, hqr]

lemma factorization_outRangePart (P Q : ℝ) {n : ℕ} (hn : n ≠ 0) (q : ℕ) :
    (outRangePart P Q n).factorization q =
      if ¬ rangePrime P Q q then n.factorization q else 0 := by
  classical
  unfold outRangePart
  rw [factorization_prod_prime_pow _
    (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)]
  by_cases hqP : q.Prime
  · by_cases hqr : rangePrime P Q q
    · rw [if_neg (not_not.mpr hqr)]
      have hmem : q ∉ n.primeFactors.filter (fun p => ¬ rangePrime P Q p) := by
        intro h
        exact (Finset.mem_filter.mp h).2 hqr
      simp [hmem]
    · rw [if_pos hqr]
      by_cases hmem : q ∈ n.primeFactors.filter (fun p => ¬ rangePrime P Q p)
      · simp [hmem]
      · rw [if_neg hmem]
        have hnd : ¬ q ∣ n := by
          intro hd
          exact hmem (Finset.mem_filter.mpr
            ⟨Nat.mem_primeFactors.mpr ⟨hqP, hd, hn⟩, hqr⟩)
        rw [Nat.factorization_eq_zero_of_not_dvd hnd]
  · have hmem : q ∉ n.primeFactors.filter (fun p => ¬ rangePrime P Q p) := by
      intro h
      exact hqP (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1)
    by_cases hqr : rangePrime P Q q
    · simp [hmem, hqr]
    · rw [if_pos hqr, if_neg hmem]
      exact ((Nat.factorization_eq_zero_iff n q).mpr (Or.inl hqP)).symm



lemma sieveFn_apply (k : ℕ → Prop) (n : ℕ) :
    sieveFn k n = if ∀ p ∈ n.primeFactors, k p then 1 else 0 := by
  classical
  rfl

/-- The prime-sieve predicate restricted to primes outside `[P,Q]`. -/
def keepPrimeOut (P Q : ℝ) (keepPrime : ℕ → Prop) (p : ℕ) : Prop :=
  keepPrime p ∧ ¬ rangePrime P Q p

lemma countPrimesIn_eq_filter (P Q : ℝ) (n : ℕ) :
    countPrimesIn P Q n =
      (n.primeFactors.filter (fun p : ℕ => P ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q)).card := by
  classical
  unfold countPrimesIn
  rw [← Finset.card_image_of_injective _ (Nat.cast_injective (R := ℝ))]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_image, Finset.bind_def, Finset.pure_def,
    Finset.mem_sup, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, h⟩
    exact ⟨a, ⟨ha, h⟩, rfl⟩
  · rintro ⟨a, ⟨ha, h⟩, rfl⟩
    exact ⟨⟨a, ha, rfl⟩, h⟩

lemma countPrimesIn_eq_zero_of_outPrimeRange {P Q : ℝ} {n : ℕ}
    (h : outPrimeRange P Q n) : countPrimesIn P Q n = 0 := by
  classical
  rw [countPrimesIn_eq_filter, Finset.card_eq_zero]
  apply Finset.filter_eq_empty_iff.mpr
  intro p hp
  exact h p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)

lemma countPrimesIn_eq_card_of_inPrimeRange {P Q : ℝ} {n : ℕ}
    (h : inPrimeRange P Q n) : countPrimesIn P Q n = n.primeFactors.card := by
  classical
  rw [countPrimesIn_eq_filter]
  congr 1
  apply Finset.filter_true_of_mem
  intro p hp
  exact h p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)

lemma countPrimesIn_mul_of_outPrimeRange {P Q : ℝ} {m n : ℕ}
    (hm : m ≠ 0) (hn : n ≠ 0) (hout : outPrimeRange P Q m) :
    countPrimesIn P Q (n * m) = countPrimesIn P Q n := by
  classical
  rw [countPrimesIn_eq_filter, countPrimesIn_eq_filter]
  rw [Nat.primeFactors_mul hn hm]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨hp | hp, hr⟩
    · exact ⟨hp, hr⟩
    · exact absurd hr (hout p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))
  · rintro ⟨hp, hr⟩
    exact ⟨Or.inl hp, hr⟩

lemma sieveFn_keepPrimeOut_eq {P Q : ℝ} (keepPrime : ℕ → Prop) {n : ℕ} (hn : 1 ≤ n) :
    sieveFn (keepPrimeOut P Q keepPrime) n =
      if outPrimeRange P Q n then sieveFn keepPrime n else 0 := by
  classical
  by_cases hout : outPrimeRange P Q n
  · rw [if_pos hout]
    have hiff : (∀ p ∈ n.primeFactors, keepPrimeOut P Q keepPrime p) ↔
        (∀ p ∈ n.primeFactors, keepPrime p) := by
      constructor
      · intro h p hp; exact (h p hp).1
      · intro h p hp
        exact ⟨h p hp, hout p (Nat.prime_of_mem_primeFactors hp)
          (Nat.dvd_of_mem_primeFactors hp)⟩
    rw [sieveFn_apply, sieveFn_apply]
    by_cases hh : ∀ p ∈ n.primeFactors, keepPrime p
    · rw [if_pos (hiff.mpr hh), if_pos hh]
    · rw [if_neg (fun h => hh (hiff.mp h)), if_neg hh]
  · rw [if_neg hout]
    have hnot : ¬ ∀ p ∈ n.primeFactors, keepPrimeOut P Q keepPrime p := by
      intro h
      apply hout
      intro p hp hpn hrange
      have hmem : p ∈ n.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩
      exact (h p hmem).2 hrange
    rw [sieveFn_apply, if_neg hnot]

lemma inRangePart_mul_eq_left (P Q : ℝ) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hin : inPrimeRange P Q a) (hout : outPrimeRange P Q b) :
    inRangePart P Q (a * b) = a := by
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have hab0 : a * b ≠ 0 := Nat.mul_ne_zero ha0 hb0
  have hin0 : inRangePart P Q (a * b) ≠ 0 := by
    have := one_le_inRangePart P Q (a * b); omega
  refine Nat.eq_of_factorization_eq hin0 ha0 (fun q => ?_)
  rw [factorization_inRangePart P Q hab0 q]
  by_cases hqP : q.Prime
  · by_cases hqr : rangePrime P Q q
    · rw [if_pos hqr]
      rw [Nat.factorization_mul ha0 hb0, Finsupp.add_apply]
      by_cases hbdiv : q ∣ b
      · exact absurd hqr (hout q hqP hbdiv)
      · rw [Nat.factorization_eq_zero_of_not_dvd hbdiv, add_zero]
    · rw [if_neg hqr]
      symm
      by_cases hadiv : q ∣ a
      · exact absurd (hin q hqP hadiv) hqr
      · exact Nat.factorization_eq_zero_of_not_dvd hadiv
  · have habfac : (a * b).factorization q = 0 :=
      (Nat.factorization_eq_zero_iff (a * b) q).mpr (Or.inl hqP)
    have hafac : a.factorization q = 0 :=
      (Nat.factorization_eq_zero_iff a q).mpr (Or.inl hqP)
    by_cases hqr : rangePrime P Q q <;> simp [hqr, habfac, hafac]

lemma outRangePart_mul_eq_right (P Q : ℝ) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hin : inPrimeRange P Q a) (hout : outPrimeRange P Q b) :
    outRangePart P Q (a * b) = b := by
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have hab0 : a * b ≠ 0 := Nat.mul_ne_zero ha0 hb0
  have h := inRangePart_mul_outRangePart P Q hab0
  rw [inRangePart_mul_eq_left P Q ha hb hin hout] at h
  exact Nat.mul_left_cancel (Nat.pos_of_ne_zero ha0) h


/-- The exponent `-(1 + it)` used in the Halász sum. -/
def halaszExp (t : ℝ) : ℂ := -(1 : ℂ) - (t : ℂ) * Complex.I

/-- The outer factor `g_J(n₁) f(n₁) n₁^{-(1+it)} / (ω_{[P,Q]}(n₁)+1)`. -/
def halaszOuter (f : ℕ → ℂ) (keepPrime : ℕ → Prop) (P Q t : ℝ) (n : ℕ) : ℂ :=
  sieveFn keepPrime n * f n * (n : ℂ) ^ (halaszExp t) /
    ((countPrimesIn P Q n : ℂ) + 1)

/-- The restricted inner factor
`1_{p ∣ n ⇒ (keepPrime p ∧ p ∉ [P,Q])} f(n) n^{-(1+it)}`. -/
def halaszInner (f : ℕ → ℂ) (keepPrime : ℕ → Prop) (P Q t : ℝ) (n : ℕ) : ℂ :=
  sieveFn (keepPrimeOut P Q keepPrime) n * f n * (n : ℂ) ^ (halaszExp t)

lemma cpow_mul_nat (n₁ n₂ : ℕ) (e : ℂ) :
    (((n₁ * n₂ : ℕ) : ℂ) ^ e) = ((n₁ : ℂ) ^ e) * ((n₂ : ℂ) ^ e) := by
  have h : ((n₁ * n₂ : ℕ) : ℂ) = ((n₁ : ℝ) : ℂ) * ((n₂ : ℝ) : ℂ) := by push_cast; ring
  rw [h]
  exact Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg n₁) (Nat.cast_nonneg n₂) e

lemma halaszOuter_mul_halaszInner {P Q : ℝ} {f : ℕ → ℂ}
    (hf : IsCompletelyMultiplicative f) (keepPrime : ℕ → Prop) (t : ℝ)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hin : inPrimeRange P Q a) (hout : outPrimeRange P Q b) :
    halaszOuter f keepPrime P Q t a * halaszInner f keepPrime P Q t b =
      sieveFn keepPrime (a * b) * f (a * b) * ((a * b : ℕ) : ℂ) ^ (halaszExp t) /
        ((countPrimesIn P Q (a * b) : ℂ) + 1) := by
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have hsieves : sieveFn keepPrime (a * b) =
      sieveFn keepPrime a * sieveFn keepPrime b :=
    (sieveFn_basic keepPrime).2.1.2 a b ha hb
  have hfprod : f (a * b) = f a * f b := hf.2 a b ha hb
  have hcount := countPrimesIn_mul_of_outPrimeRange (P := P) (Q := Q) (m := b) (n := a)
    hb0 ha0 hout
  have hinner : sieveFn (keepPrimeOut P Q keepPrime) b = sieveFn keepPrime b := by
    have := sieveFn_keepPrimeOut_eq (P := P) (Q := Q) keepPrime hb
    rw [if_pos hout] at this
    exact this
  rw [halaszOuter, halaszInner, hsieves, hfprod, cpow_mul_nat, hcount, ← hinner]
  ring

lemma sum_Icc_eq_sum_admissible (A B : ℕ) (hA : 1 ≤ A) (P Q : ℝ) (G : ℕ → ℂ) :
    ∑ n ∈ Finset.Icc A B, G n =
      ∑ pr ∈ ((Finset.Icc 1 B) ×ˢ (Finset.Icc 1 B)).filter
          (fun pr : ℕ × ℕ =>
            inPrimeRange P Q pr.1 ∧ outPrimeRange P Q pr.2 ∧
              A ≤ pr.1 * pr.2 ∧ pr.1 * pr.2 ≤ B),
        G (pr.1 * pr.2) := by
  classical
  let s : Finset ℕ := Finset.Icc A B
  let t : Finset (ℕ × ℕ) :=
    ((Finset.Icc 1 B) ×ˢ (Finset.Icc 1 B)).filter
      (fun pr : ℕ × ℕ =>
        inPrimeRange P Q pr.1 ∧ outPrimeRange P Q pr.2 ∧
          A ≤ pr.1 * pr.2 ∧ pr.1 * pr.2 ≤ B)
  refine Finset.sum_nbij (fun n : ℕ => (inRangePart P Q n, outRangePart P Q n)) ?_ ?_ ?_ ?_
  · -- maps into t
    intro n hn
    have hnA : A ≤ n := (Finset.mem_Icc.mp hn).1
    have hnB : n ≤ B := (Finset.mem_Icc.mp hn).2
    have hn0 : n ≠ 0 := by omega
    have hprod := inRangePart_mul_outRangePart P Q hn0
    have h1 : 1 ≤ inRangePart P Q n := one_le_inRangePart P Q n
    have h2 : 1 ≤ outRangePart P Q n := one_le_outRangePart P Q n
    have hle1 : inRangePart P Q n ≤ n := by
      calc inRangePart P Q n ≤ inRangePart P Q n * outRangePart P Q n :=
            Nat.le_mul_of_pos_right _ (by have := h2; omega)
        _ = n := hprod
    have hle2 : outRangePart P Q n ≤ n := by
      calc outRangePart P Q n ≤ inRangePart P Q n * outRangePart P Q n :=
            Nat.le_mul_of_pos_left _ (by have := h1; omega)
        _ = n := hprod
    have hmemP : (inRangePart P Q n, outRangePart P Q n) ∈
        (Finset.Icc 1 B) ×ˢ (Finset.Icc 1 B) := by
      apply Finset.mem_product.mpr
      exact ⟨Finset.mem_Icc.mpr ⟨h1, le_trans hle1 hnB⟩,
        Finset.mem_Icc.mpr ⟨h2, le_trans hle2 hnB⟩⟩
    refine Finset.mem_filter.mpr ⟨hmemP, ?_, ?_, ?_, ?_⟩
    · exact inPrimeRange_inRangePart P Q n
    · exact outPrimeRange_outRangePart P Q n
    · rw [hprod]; exact hnA
    · rw [hprod]; exact hnB
  · -- injective
    intro x hx y hy hxy
    have hx0 : x ≠ 0 := by have := (Finset.mem_Icc.mp hx).1; omega
    have hy0 : y ≠ 0 := by have := (Finset.mem_Icc.mp hy).1; omega
    have hxprod := inRangePart_mul_outRangePart P Q hx0
    have hyprod := inRangePart_mul_outRangePart P Q hy0
    have h1 : inRangePart P Q x = inRangePart P Q y := congrArg Prod.fst hxy
    have h2 : outRangePart P Q x = outRangePart P Q y := congrArg Prod.snd hxy
    rw [← hxprod, ← hyprod, h1, h2]
  · -- surjective
    intro pr hpr
    simp only [Finset.mem_coe] at hpr
    change pr ∈ ((Finset.Icc 1 B) ×ˢ (Finset.Icc 1 B)).filter
      (fun pr : ℕ × ℕ => inPrimeRange P Q pr.1 ∧ outPrimeRange P Q pr.2 ∧
        A ≤ pr.1 * pr.2 ∧ pr.1 * pr.2 ≤ B) at hpr
    rw [Finset.mem_filter] at hpr
    obtain ⟨hprP, hin, hout, hA', hB'⟩ := hpr
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hprP
    have hpr1 : 1 ≤ pr.1 := (Finset.mem_Icc.mp h1).1
    have hpr2 : 1 ≤ pr.2 := (Finset.mem_Icc.mp h2).1
    refine ⟨pr.1 * pr.2, Finset.mem_Icc.mpr ⟨hA', hB'⟩, ?_⟩
    refine Prod.ext ?_ ?_
    · exact inRangePart_mul_eq_left P Q hpr1 hpr2 hin hout
    · exact outRangePart_mul_eq_right P Q hpr1 hpr2 hin hout
  · -- summand equality
    intro n hn
    have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
    rw [inRangePart_mul_outRangePart P Q hn0]


lemma norm_nat_cpow_neg_mul_I {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    ‖(n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ = 1 := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have e : (n : ℂ) = ((n : ℝ) : ℂ) := by simp
  rw [Complex.norm_eq_abs, e, Complex.abs_cpow_eq_rpow_re_of_pos hnpos]
  have hre : (-(t : ℂ) * Complex.I).re = 0 := by simp [Complex.mul_re]
  rw [hre, Real.rpow_zero]

lemma re_ge_neg_one_of_norm_le_one {z : ℂ} (hz : ‖z‖ ≤ 1) : -1 ≤ z.re := by
  have h := Complex.abs_re_le_abs z
  rw [← Complex.norm_eq_abs] at h
  have := (abs_le.mp h).1
  linarith

lemma primeDist_diff_le (g : ℕ → ℂ) (hg1 : ∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ 1)
    (u : ℝ) {X X' : ℝ} (hX'2 : 2 ≤ X') (hX'X : X' ≤ X) :
    primeDist g u X - primeDist g u X' ≤
      2 * ∑ p ∈ (Finset.Ioc ⌊X'⌋₊ ⌊X⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
  classical
  unfold primeDist
  set k : ℕ := ⌊X'⌋₊ with hk_def
  set m : ℕ := ⌊X⌋₊ with hm_def
  have hkm : k ≤ m := Nat.floor_le_floor hX'X
  have hk2 : 2 ≤ k := Nat.le_floor (by exact_mod_cast hX'2)
  have hunion : (Finset.Icc 2 m).filter Nat.Prime =
      ((Finset.Icc 2 k).filter Nat.Prime) ∪ ((Finset.Ioc k m).filter Nat.Prime) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h2p, hpm⟩, hp⟩
      by_cases hpk : p ≤ k
      · exact Or.inl ⟨⟨h2p, hpk⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, hpm⟩, hp⟩
    · intro h
      rcases h with ⟨⟨h2p, hpk⟩, hp⟩ | ⟨⟨hkp, hpm⟩, hp⟩
      · exact ⟨⟨h2p, le_trans hpk hkm⟩, hp⟩
      · exact ⟨⟨le_trans hk2 (le_of_lt hkp), hpm⟩, hp⟩
  have hdisj : Disjoint ((Finset.Icc 2 k).filter Nat.Prime)
      ((Finset.Ioc k m).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_filter, Finset.mem_Icc] at hp1
    rw [Finset.mem_filter, Finset.mem_Ioc] at hp2
    omega
  rw [hunion, Finset.sum_union hdisj]
  have hsub : (∑ p ∈ (Finset.Icc 2 k).filter Nat.Prime,
        (1 - (g p * (p : ℂ) ^ (-(u : ℂ) * Complex.I)).re) / (p : ℝ)) +
      (∑ p ∈ (Finset.Ioc k m).filter Nat.Prime,
        (1 - (g p * (p : ℂ) ^ (-(u : ℂ) * Complex.I)).re) / (p : ℝ)) -
      (∑ p ∈ (Finset.Icc 2 k).filter Nat.Prime,
        (1 - (g p * (p : ℂ) ^ (-(u : ℂ) * Complex.I)).re) / (p : ℝ)) =
      ∑ p ∈ (Finset.Ioc k m).filter Nat.Prime,
        (1 - (g p * (p : ℂ) ^ (-(u : ℂ) * Complex.I)).re) / (p : ℝ) := by ring
  rw [hsub]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  have hp' : p.Prime := (Finset.mem_filter.mp hp).2
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp'.pos
  have hnorm : ‖g p * (p : ℂ) ^ (-(u : ℂ) * Complex.I)‖ ≤ 1 := by
    rw [norm_mul, norm_nat_cpow_neg_mul_I hp'.one_le u, mul_one]
    exact hg1 p hp'.one_le
  have hre := re_ge_neg_one_of_norm_le_one hnorm
  have h1 : 1 - (g p * (p : ℂ) ^ (-(u : ℂ) * Complex.I)).re ≤ 2 := by linarith
  have h2 : (1 - (g p * (p : ℂ) ^ (-(u : ℂ) * Complex.I)).re) / (p : ℝ) ≤
      2 * (1 / (p : ℝ)) := by
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right h1 hp_pos.le
  exact h2

lemma sum_prime_recip_Ioc_le {C_M : ℝ}
    (hMert : ∀ a b : ℝ, 2 ≤ a → a ≤ b →
      |∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) -
          Real.log (Real.log b / Real.log a)| ≤ C_M / Real.log a)
    {X X' : ℝ} (hX'2 : 2 ≤ X') (hXroot : Real.sqrt X ≤ X') (hX'X : X' ≤ X) :
    ∑ p ∈ (Finset.Ioc ⌊X'⌋₊ ⌊X⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      Real.log 2 + C_M / Real.log X' := by
  have hXpos : 0 < X := by
    have : 0 ≤ Real.sqrt X := Real.sqrt_nonneg X
    linarith
  have hX'pos : 0 < X' := by linarith
  have hlogX'pos : 0 < Real.log X' := Real.log_pos (by linarith)
  have hlogXpos : 0 < Real.log X := Real.log_pos (by linarith)
  have hsqrt_pos : 0 < Real.sqrt X := Real.sqrt_pos.mpr hXpos
  have hlog_sqrt : Real.log (Real.sqrt X) = Real.log X / 2 := Real.log_sqrt hXpos.le
  have hlogX_le : Real.log X ≤ 2 * Real.log X' := by
    have := Real.log_le_log hsqrt_pos hXroot
    rw [hlog_sqrt] at this
    linarith
  have hratio_pos : 0 < Real.log X / Real.log X' := div_pos hlogXpos hlogX'pos
  have hratio_le : Real.log X / Real.log X' ≤ 2 := by
    rw [div_le_iff₀ hlogX'pos]
    linarith
  have hlog_le : Real.log (Real.log X / Real.log X') ≤ Real.log 2 :=
    Real.log_le_log hratio_pos hratio_le
  have hm := hMert X' X hX'2 hX'X
  have hup : ∑ p ∈ (Finset.Ioc ⌊X'⌋₊ ⌊X⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) -
      Real.log (Real.log X / Real.log X') ≤ C_M / Real.log X' := (abs_le.mp hm).2
  linarith

lemma primeDist_lower_transfer {C_M : ℝ}
    (hMert : ∀ a b : ℝ, 2 ≤ a → a ≤ b →
      |∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) -
          Real.log (Real.log b / Real.log a)| ≤ C_M / Real.log a)
    {g : ℕ → ℂ} (hg1 : ∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ 1)
    (u : ℝ) {X X' : ℝ} (hX'2 : 2 ≤ X') (hXroot : Real.sqrt X ≤ X') (hX'X : X' ≤ X) :
    primeDist g u X - 2 * (Real.log 2 + C_M / Real.log X') ≤ primeDist g u X' := by
  have hdiff := primeDist_diff_le g hg1 u hX'2 hX'X
  have hsum := sum_prime_recip_Ioc_le hMert hX'2 hXroot hX'X
  linarith

lemma norm_nat_cpow_halaszExp (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    ‖(n : ℂ) ^ (halaszExp t)‖ = 1 / (n : ℝ) := by
  have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsplit : halaszExp t = (-(t : ℂ) * Complex.I) + (-1 : ℂ) := by
    unfold halaszExp; ring
  rw [hsplit, Complex.cpow_add _ _ hne, Complex.cpow_neg_one]
  rw [norm_mul, norm_nat_cpow_neg_mul_I hn t, norm_inv, Complex.norm_natCast, one_mul, one_div]

lemma norm_halaszInner_le {P Q t : ℝ} {f : ℕ → ℂ} (hf1 : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1)
    (keepPrime : ℕ → Prop) {n : ℕ} (hn : 1 ≤ n) :
    ‖halaszInner f keepPrime P Q t n‖ ≤ 1 / (n : ℝ) := by
  unfold halaszInner
  rw [norm_mul, norm_mul]
  have hs : ‖sieveFn (keepPrimeOut P Q keepPrime) n‖ ≤ 1 := norm_sieveFn_le_one _ n
  have hf : ‖f n‖ ≤ 1 := hf1 n hn
  have hp : ‖(n : ℂ) ^ (halaszExp t)‖ = 1 / (n : ℝ) := norm_nat_cpow_halaszExp n hn t
  rw [hp]
  have h1 : 0 ≤ 1 / (n : ℝ) := by positivity
  calc ‖sieveFn (keepPrimeOut P Q keepPrime) n‖ * ‖f n‖ * (1 / (n : ℝ))
      ≤ 1 * 1 * (1 / (n : ℝ)) := by gcongr
    _ = 1 / (n : ℝ) := by ring

lemma conditional_sum_norm_le {A B : ℕ} {X' Y : ℝ} {k : ℕ} {inner : ℕ → ℂ}
    (hA : A = ⌊X'⌋₊) (hB : B = ⌊2 * X'⌋₊) (hY : Y = X' / (k : ℝ)) (hk : 1 ≤ k)
    (hX'2 : 2 ≤ X') (hY2 : 2 ≤ Y)
    (hinner : ∀ n : ℕ, 1 ≤ n → ‖inner n‖ ≤ 1 / (n : ℝ)) :
    ‖∑ n ∈ Finset.Icc 1 B, if A ≤ k * n ∧ k * n ≤ B then inner n else 0‖ ≤
      ‖∑ n ∈ Finset.Icc ⌊Y⌋₊ ⌊2 * Y⌋₊, inner n‖ + 2 * (k : ℝ) / X' := by
  classical
  set S : Finset ℕ := (Finset.Icc 1 B).filter (fun n => A ≤ k * n ∧ k * n ≤ B) with hS_def
  set F : Finset ℕ := Finset.Icc ⌊Y⌋₊ ⌊2 * Y⌋₊ with hF_def
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hX'pos : 0 < X' := by linarith
  have hYpos : 0 < Y := by rw [hY]; positivity
  have hfloorY_ge2 : 2 ≤ ⌊Y⌋₊ := Nat.le_floor (by exact_mod_cast hY2)
  have hsum_cond : ∑ n ∈ Finset.Icc 1 B,
        (if A ≤ k * n ∧ k * n ≤ B then inner n else 0) = ∑ n ∈ S, inner n := by
    rw [hS_def]
    exact (Finset.sum_filter (fun n => A ≤ k * n ∧ k * n ≤ B) inner).symm
  rw [hsum_cond]
  have hS_sub_F : S ⊆ F := by
    intro n hn
    rw [hS_def, Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨hn1, hnB⟩, hAn, hBn⟩ := hn
    rw [hF_def, Finset.mem_Icc]
    constructor
    · have hAle : (A : ℝ) ≤ (k : ℝ) * (n : ℝ) := by exact_mod_cast hAn
      have hAfloor : X' - 1 < (A : ℝ) := by rw [hA]; exact Nat.sub_one_lt_floor X'
      have hlt : X' - 1 < (k : ℝ) * (n : ℝ) := by linarith
      have hdiv : X' / (k : ℝ) - 1 / (k : ℝ) < (n : ℝ) := by
        have h := div_lt_div_of_pos_right hlt hkpos
        rw [sub_div, mul_div_cancel_left₀ _ hkpos.ne'] at h
        exact h
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have h1k_le : 1 / (k : ℝ) ≤ 1 := by
        rw [div_le_one hkpos]; exact hk1
      have hYlt : Y < ((n + 1 : ℕ) : ℝ) := by
        push_cast; rw [hY]; linarith
      have hfloor_lt : ⌊Y⌋₊ < n + 1 := (Nat.floor_lt (a := Y) (n := n + 1) hYpos.le).mpr hYlt
      omega
    · have hBfloor : (B : ℝ) ≤ 2 * X' := by
        rw [hB]; exact Nat.floor_le (by positivity)
      have hkn : (k : ℝ) * (n : ℝ) ≤ 2 * X' := by
        have h := hBn
        have : ((k * n : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast h
        push_cast at this
        linarith
      have hn2Y : (n : ℝ) ≤ 2 * Y := by
        rw [hY]
        calc (n : ℝ) ≤ 2 * X' / (k : ℝ) := by
              rw [le_div_iff₀ hkpos]; linarith
          _ = 2 * (X' / (k : ℝ)) := by field_simp
      exact Nat.le_floor hn2Y
  have hF_minus_S : F \ S ⊆ {⌊Y⌋₊} := by
    intro n hn
    rw [Finset.mem_sdiff] at hn
    obtain ⟨hnF, hnS⟩ := hn
    rw [hF_def, Finset.mem_Icc] at hnF
    obtain ⟨hnlo, hnhi⟩ := hnF
    rw [Finset.mem_singleton]
    by_contra hne
    have hn_gt_Y : Y < (n : ℝ) := by
      have : ⌊Y⌋₊ + 1 ≤ n := by omega
      calc Y < (⌊Y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one Y
        _ ≤ (n : ℝ) := by exact_mod_cast this
    apply hnS
    rw [hS_def, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, ?_⟩, ?_, ?_⟩
    · -- n ≤ B
      have hle2Y : (n : ℝ) ≤ 2 * Y := by
        exact le_trans (by exact_mod_cast hnhi) (Nat.floor_le (by positivity))
      have hkn2X : ((k * n : ℕ) : ℝ) ≤ 2 * X' := by
        push_cast
        rw [hY] at hle2Y
        calc (k : ℝ) * (n : ℝ) ≤ (k : ℝ) * (2 * (X' / (k : ℝ))) :=
              mul_le_mul_of_nonneg_left hle2Y hkpos.le
          _ = 2 * X' := by field_simp [hkpos.ne']
      have hknB : k * n ≤ B := by
        rw [hB]; exact Nat.le_floor hkn2X
      have hk1n : n ≤ k * n := Nat.le_mul_of_pos_left n (by omega)
      omega
    · -- A ≤ k*n
      have hAle : (A : ℝ) ≤ X' := by
        rw [hA]; exact Nat.floor_le hX'pos.le
      have hknY : X' < (k : ℝ) * (n : ℝ) := by
        calc X' = (k : ℝ) * Y := by rw [hY]; field_simp [hkpos.ne']
          _ < (k : ℝ) * (n : ℝ) := mul_lt_mul_of_pos_left hn_gt_Y hkpos
      have : (A : ℝ) ≤ (k : ℝ) * (n : ℝ) := le_of_lt (lt_of_le_of_lt hAle hknY)
      exact_mod_cast this
    · -- k*n ≤ B
      have hle2Y : (n : ℝ) ≤ 2 * Y := by
        exact le_trans (by exact_mod_cast hnhi) (Nat.floor_le (by positivity))
      have hkn2X : ((k * n : ℕ) : ℝ) ≤ 2 * X' := by
        push_cast
        rw [hY] at hle2Y
        calc (k : ℝ) * (n : ℝ) ≤ (k : ℝ) * (2 * (X' / (k : ℝ))) :=
              mul_le_mul_of_nonneg_left hle2Y hkpos.le
          _ = 2 * X' := by field_simp [hkpos.ne']
      rw [hB]; exact Nat.le_floor hkn2X
  have hboundary : ‖∑ n ∈ F \ S, inner n‖ ≤ 2 * (k : ℝ) / X' := by
    have h1 : ‖∑ n ∈ F \ S, inner n‖ ≤ ∑ n ∈ F \ S, ‖inner n‖ := norm_sum_le _ _
    have h2 : ∑ n ∈ F \ S, ‖inner n‖ ≤ 2 * (k : ℝ) / X' := by
      by_cases hmem : ⌊Y⌋₊ ∈ F \ S
      · have hset : F \ S = {⌊Y⌋₊} := by
          apply Finset.Subset.antisymm hF_minus_S
          exact Finset.singleton_subset_iff.mpr hmem
        rw [hset, Finset.sum_singleton]
        have hm_ge : Y / 2 ≤ ((⌊Y⌋₊ : ℕ) : ℝ) := by
          have hlt : Y - 1 < ((⌊Y⌋₊ : ℕ) : ℝ) := Nat.sub_one_lt_floor Y
          linarith
        have hm_pos : (0 : ℝ) < ((⌊Y⌋₊ : ℕ) : ℝ) := by
          have : 1 ≤ ⌊Y⌋₊ := by omega
          exact_mod_cast this
        calc ‖inner ⌊Y⌋₊‖ ≤ 1 / ((⌊Y⌋₊ : ℕ) : ℝ) := hinner _ (by omega)
          _ ≤ 2 / Y := by
              have := one_div_le_one_div_of_le (by positivity : 0 < Y / 2) hm_ge
              rw [show (Y / 2) = Y / 2 from rfl] at this
              have h2Y : 1 / (Y / 2) = 2 / Y := by field_simp [hYpos.ne']
              rwa [h2Y] at this
          _ = 2 * (k : ℝ) / X' := by
              rw [hY]; field_simp [hkpos.ne', hX'pos.ne']
      · have hempty : F \ S = ∅ := by
          rw [Finset.eq_empty_iff_forall_not_mem]
          intro x hx
          have hx' := hF_minus_S hx
          rw [Finset.mem_singleton] at hx'
          exact hmem (hx' ▸ hx)
        rw [hempty]
        simp only [Finset.sum_empty, norm_zero]
        positivity
    linarith
  have hsdiff := Finset.sum_sdiff hS_sub_F (f := inner)
  have hS_eq : ∑ n ∈ S, inner n = (∑ n ∈ F, inner n) - (∑ n ∈ F \ S, inner n) := by
    rw [← hsdiff]; ring
  calc ‖∑ n ∈ S, inner n‖
      = ‖(∑ n ∈ F, inner n) - (∑ n ∈ F \ S, inner n)‖ := by rw [hS_eq]
    _ ≤ ‖∑ n ∈ F, inner n‖ + ‖∑ n ∈ F \ S, inner n‖ := norm_sub_le _ _
    _ ≤ ‖∑ n ∈ F, inner n‖ + 2 * (k : ℝ) / X' := by linarith

lemma halasz_inner_bound {C_H : ℝ}
    (hHalasz : ∀ f : ℕ → ℂ, IsCompletelyMultiplicative f →
      (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) →
      ∀ x Y t T M₀ : ℝ, 3 ≤ Y → Y ≤ x → x ≤ Y ^ 4 → 1 ≤ T → 0 ≤ M₀ →
        (∀ y : ℝ, |y - t| ≤ 2 * T → M₀ ≤ primeDist f y x) →
        ‖∑ n ∈ Finset.Icc ⌊Y⌋₊ ⌊2 * Y⌋₊,
            f n * (n : ℂ) ^ (-(1 : ℂ) - (t : ℂ) * Complex.I)‖ ≤
          C_H * ((M₀ + 1) * Real.exp (-M₀) + 1 / T + Real.log (Real.log x) / Real.log Y))
    {f : ℕ → ℂ} (hf : IsCompletelyMultiplicative f)
    (hf1 : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) {P Q t T M₀ X' Y : ℝ}
    (keepPrime : ℕ → Prop)
    (h3Y : 3 ≤ Y) (hYx : Y ≤ X') (hxY4 : X' ≤ Y ^ 4) (hT1 : 1 ≤ T) (hM0 : 0 ≤ M₀)
    (hdist : ∀ y : ℝ, |y - t| ≤ 2 * T →
      M₀ ≤ primeDist (fun n : ℕ => f n * sieveFn (keepPrimeOut P Q keepPrime) n) y X') :
    ‖∑ n ∈ Finset.Icc ⌊Y⌋₊ ⌊2 * Y⌋₊, halaszInner f keepPrime P Q t n‖ ≤
      C_H * ((M₀ + 1) * Real.exp (-M₀) + 1 / T + Real.log (Real.log X') / Real.log Y) := by
  classical
  let g : ℕ → ℂ := fun n => f n * sieveFn (keepPrimeOut P Q keepPrime) n
  have hg : IsCompletelyMultiplicative g := isCompletelyMultiplicative_mul hf (sieveFn_basic (keepPrimeOut P Q keepPrime)).2.1
  have hg1 : ∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ 1 :=
    mul_sieveFn_one_bounded hf1 (keepPrimeOut P Q keepPrime)
  have hsum_eq : ∑ n ∈ Finset.Icc ⌊Y⌋₊ ⌊2 * Y⌋₊, halaszInner f keepPrime P Q t n =
      ∑ n ∈ Finset.Icc ⌊Y⌋₊ ⌊2 * Y⌋₊,
        g n * (n : ℂ) ^ (-(1 : ℂ) - (t : ℂ) * Complex.I) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold halaszInner halaszExp
    simp only [g]
    ring
  rw [hsum_eq]
  exact hHalasz g hg hg1 X' Y t T M₀ h3Y hYx hxY4 hT1 hM0 hdist

lemma inPrimeRange_prime_iff_rangePrime {P Q : ℝ} {p : ℕ} (hp : p.Prime) :
    inPrimeRange P Q p ↔ rangePrime P Q p := by
  constructor
  · intro h
    exact h p hp (dvd_refl p)
  · intro h q hq hqp
    have hqp' : q = p := by
      have h := (Nat.dvd_prime hp).mp hqp
      rcases h with h1 | h2
      · exact absurd h1 hq.ne_one
      · exact h2
    rw [hqp']
    exact h

lemma inPrimeRange_one (P Q : ℝ) : inPrimeRange P Q 1 := by
  intro p hp hp1
  have hp_eq : p = 1 := Nat.dvd_one.mp hp1
  exact absurd hp_eq hp.ne_one

lemma sum_inRange_one_div_le_primeProduct {P Q : ℝ} (hP2 : 2 ≤ P) (hPQ : P ≤ Q) (B : ℕ) :
    ∑ n ∈ (Finset.Icc 1 B).filter (fun n : ℕ => inPrimeRange P Q n), (1 : ℝ) / (n : ℝ) ≤
      primeProduct P Q := by
  classical
  have hQpos : 0 ≤ Q := by linarith
  have hQ2 : 2 ≤ Q := le_trans hP2 hPQ
  have hceil2 : 2 ≤ ⌈P⌉₊ := by
    have h2ceil : ⌈(2 : ℝ)⌉₊ = 2 := by norm_num
    rw [← h2ceil]
    exact Nat.ceil_mono hP2
  let f : ℕ →*₀ ℝ :=
    { toFun := fun n => if n = 0 then 0 else if inPrimeRange P Q n then (n : ℝ)⁻¹ else 0
      map_one' := by simp [inPrimeRange_one]
      map_zero' := by simp
      map_mul' := by
        intro m n
        by_cases hm0 : m = 0
        · subst hm0; simp
        by_cases hn0 : n = 0
        · subst hn0; simp
        have hmul0 : m * n ≠ 0 := Nat.mul_ne_zero hm0 hn0
        have hiff : inPrimeRange P Q (m * n) ↔ inPrimeRange P Q m ∧ inPrimeRange P Q n := by
          constructor
          · intro h
            refine ⟨?_, ?_⟩
            · intro p hp hpm
              exact h p hp (dvd_trans hpm (Nat.dvd_mul_right m n))
            · intro p hp hpn
              exact h p hp (dvd_trans hpn (Nat.dvd_mul_left n m))
          · rintro ⟨hm, hn⟩ p hp hpmn
            rcases (hp.dvd_mul).mp hpmn with hpm | hpn
            · exact hm p hp hpm
            · exact hn p hp hpn
        by_cases hm : inPrimeRange P Q m
        · by_cases hn : inPrimeRange P Q n
          · have hmn : inPrimeRange P Q (m * n) := hiff.mpr ⟨hm, hn⟩
            simp [hm0, hn0, hmul0, hm, hn, hmn, Nat.cast_mul, mul_inv]
            ring
          · have hmn : ¬ inPrimeRange P Q (m * n) := fun h => hn (hiff.mp h).2
            simp [hm0, hn0, hmul0, hm, hn, hmn]
        · have hmn : ¬ inPrimeRange P Q (m * n) := fun h => hm (hiff.mp h).1
          simp [hm0, hn0, hmul0, hm, hmn] }
  have hf_nonneg : ∀ n : ℕ, 0 ≤ f n := by
    intro n
    by_cases hn : n = 0
    · simp [f, hn]
    · by_cases h : inPrimeRange P Q n
      · simp [f, hn, h]
      · simp [f, hn, h]
  have hfprime : ∀ p : ℕ, Nat.Prime p → ‖(f.toMonoidHom : ℕ → ℝ) p‖ < 1 := by
    intro p hp
    have hp0 : p ≠ 0 := hp.ne_zero
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    change ‖f p‖ < 1
    by_cases h : inPrimeRange P Q p
    · have hfp : f p = (p : ℝ)⁻¹ := by simp [f, hp0, h]
      rw [hfp, Real.norm_of_nonneg (by positivity)]
      exact inv_lt_one_of_one_lt₀ hp1
    · have hfp : f p = 0 := by simp [f, hp0, h]
      rw [hfp, norm_zero]
      norm_num
  obtain ⟨_, hHas⟩ :=
    EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
      (f := f.toMonoidHom) (fun {p} hp => hfprime p hp) (⌊Q⌋₊ + 1)
  have hset : (⌊Q⌋₊ + 1).primesBelow = (Finset.Icc 2 ⌊Q⌋₊).filter Nat.Prime := by
    ext p
    simp only [Nat.primesBelow, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h2.two_le, by omega⟩, h2⟩
    · rintro ⟨⟨_, h1⟩, h2⟩
      exact ⟨by omega, h2⟩
  rw [hset] at hHas
  have hmem_iff : ∀ p : ℕ, p.Prime → (rangePrime P Q p ↔ (⌈P⌉₊ ≤ p ∧ p ≤ ⌊Q⌋₊)) := by
    intro p hp
    constructor
    · rintro ⟨hP, hQ⟩
      exact ⟨(Nat.ceil_le (a := P) (n := p)).mpr hP, Nat.le_floor hQ⟩
    · rintro ⟨hP, hQ⟩
      exact ⟨(Nat.ceil_le (a := P) (n := p)).mp hP,
        (Nat.le_floor_iff hQpos).mp hQ⟩
  have hprod_eq : ∏ p ∈ (Finset.Icc 2 ⌊Q⌋₊).filter Nat.Prime,
        (1 - (f.toMonoidHom : ℕ → ℝ) p)⁻¹ = primeProduct P Q := by
    unfold primeProduct
    have hS_filter : ((Finset.Icc 2 ⌊Q⌋₊).filter Nat.Prime).filter
          (fun p => rangePrime P Q p) = (Finset.Icc ⌈P⌉₊ ⌊Q⌋₊).filter Nat.Prime := by
      ext p
      constructor
      · intro hp
        rw [Finset.mem_filter] at hp
        obtain ⟨hp1, hrange⟩ := hp
        rw [Finset.mem_filter] at hp1
        obtain ⟨hpIcc, hprime⟩ := hp1
        rw [Finset.mem_Icc] at hpIcc
        have hrange' := (hmem_iff p hprime).mp hrange
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hrange', hprime⟩
      · intro hp
        rw [Finset.mem_filter] at hp
        obtain ⟨hpIcc, hprime⟩ := hp
        rw [Finset.mem_Icc] at hpIcc
        have hrange := (hmem_iff p hprime).mpr hpIcc
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hprime.two_le, hpIcc.2⟩, hprime⟩, hrange⟩
    have hcongr : ∏ p ∈ (Finset.Icc 2 ⌊Q⌋₊).filter Nat.Prime,
          (1 - (f.toMonoidHom : ℕ → ℝ) p)⁻¹ =
        ∏ p ∈ (Finset.Icc 2 ⌊Q⌋₊).filter Nat.Prime,
          (if rangePrime P Q p then (1 - (1 : ℝ) / (p : ℝ))⁻¹ else 1) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hprime : p.Prime := (Finset.mem_filter.mp hp).2
      have hp0 : p ≠ 0 := hprime.ne_zero
      by_cases hr : rangePrime P Q p
      · have hin : inPrimeRange P Q p := (inPrimeRange_prime_iff_rangePrime hprime).mpr hr
        have hfp : (f.toMonoidHom : ℕ → ℝ) p = (p : ℝ)⁻¹ := by
          change f p = (p : ℝ)⁻¹
          simp [f, hp0, hin]
        rw [if_pos hr, hfp]
        congr 1
        rw [one_div]
      · have hnot : ¬ inPrimeRange P Q p := fun h =>
          hr ((inPrimeRange_prime_iff_rangePrime hprime).mp h)
        have hfp : (f.toMonoidHom : ℕ → ℝ) p = 0 := by
          change f p = 0
          simp [f, hp0, hnot]
        rw [if_neg hr, hfp]
        simp
    rw [hcongr, ← Finset.prod_filter, hS_filter]
  rw [hprod_eq] at hHas
  have hsum_eq : ∑ n ∈ (Finset.Icc 1 B).filter (fun n : ℕ => inPrimeRange P Q n),
        (1 : ℝ) / (n : ℝ) =
      ∑ n ∈ (Finset.Icc 1 B).filter (fun n : ℕ => inPrimeRange P Q n), f n := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn' := (Finset.mem_filter.mp hn)
    have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn'.1).1; omega
    have hfn : f n = (n : ℝ)⁻¹ := by simp [f, hn0, hn'.2]
    rw [hfn, one_div]
  have hmem_smooth : ∀ n ∈ (Finset.Icc 1 B).filter (fun n : ℕ => inPrimeRange P Q n),
      n ∈ (⌊Q⌋₊ + 1).smoothNumbers := by
    intro n hn
    have hrange : inPrimeRange P Q n := (Finset.mem_filter.mp hn).2
    rw [Nat.mem_smoothNumbers']
    intro p hp hpn
    have hr := hrange p hp hpn
    have hpQ : p ≤ ⌊Q⌋₊ := Nat.le_floor hr.2
    omega
  rw [hsum_eq]
  rw [← Finset.sum_subtype_of_mem (fun n => f n) hmem_smooth]
  exact sum_le_hasSum _ (fun i _ => hf_nonneg i) hHas


lemma sum_Ioc_add_Ioc' {M : Type*} [AddCommMonoid M] (f : ℕ → M) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    ∑ n ∈ Finset.Ioc a c, f n = ∑ n ∈ Finset.Ioc a b, f n + ∑ n ∈ Finset.Ioc b c, f n := by
  classical
  have hunion : Finset.Ioc a c = Finset.Ioc a b ∪ Finset.Ioc b c := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Ioc a b) (Finset.Ioc b c) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [Finset.mem_Ioc] at h1 h2
    omega
  rw [hunion, Finset.sum_union hdisj]

lemma sum_Ioc_dyadic_decomp {M : Type*} [AddCommMonoid M] (f : ℕ → M) (A B : ℕ) (hA : 1 ≤ A) :
    ∃ K : ℕ, (∀ j < K, A * 2 ^ j < B) ∧
      ∑ n ∈ Finset.Ioc A B, f n =
        ∑ j ∈ Finset.range K, ∑ n ∈ Finset.Ioc (A * 2 ^ j) (min (A * 2 ^ (j + 1)) B), f n := by
  classical
  by_cases hBA : B ≤ A
  · refine ⟨0, by intro j hj; omega, ?_⟩
    simp [Finset.Ioc_eq_empty_iff.mpr (not_lt.mpr hBA)]
  · push_neg at hBA
    have hex : ∃ K : ℕ, B ≤ A * 2 ^ K := by
      refine ⟨B, ?_⟩
      have h1 : B ≤ 2 ^ B := le_of_lt Nat.lt_two_pow_self
      calc B ≤ 1 * 2 ^ B := by omega
        _ ≤ A * 2 ^ B := Nat.mul_le_mul_right _ hA
    let K := Nat.find hex
    have hK_ge : B ≤ A * 2 ^ K := Nat.find_spec hex
    have hlt : ∀ j < K, A * 2 ^ j < B := fun j hj => lt_of_not_ge (Nat.find_min hex hj)
    refine ⟨K, hlt, ?_⟩
    have hstep : ∀ m ≤ K,
        ∑ n ∈ Finset.Ioc A (min (A * 2 ^ m) B), f n =
          ∑ j ∈ Finset.range m,
            ∑ n ∈ Finset.Ioc (A * 2 ^ j) (min (A * 2 ^ (j + 1)) B), f n := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hm)]
        have hle1 : A ≤ min (A * 2 ^ m) B :=
          le_min (Nat.le_mul_of_pos_right A (by positivity)) hBA.le
        have hle2 : min (A * 2 ^ m) B ≤ min (A * 2 ^ (m + 1)) B :=
          min_le_min_right B (Nat.mul_le_mul_left A
            (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m)))
        have hmin_eq : min (A * 2 ^ m) B = A * 2 ^ m := min_eq_left (hlt m hm).le
        rw [hmin_eq]
        have hle1' : A ≤ A * 2 ^ m := Nat.le_mul_of_pos_right A (by positivity)
        have hle2' : A * 2 ^ m ≤ min (A * 2 ^ (m + 1)) B := by rwa [← hmin_eq]
        rw [← sum_Ioc_add_Ioc' f hle1' hle2']
    have hK := hstep K le_rfl
    rwa [min_eq_right hK_ge] at hK


lemma smooth_exp_le {Q X' Y : ℝ} (hQ2 : 2 ≤ Q) (hQX' : Q ≤ X') (hX'2 : 2 ≤ X')
    (hY : X' ^ ((3 : ℝ) / 4) ≤ Y) :
    Real.exp (-(Real.log Y / (2 * Real.log Q)) * Real.log (Real.log Y / Real.log Q)) ≤
      Real.exp 8 * Real.exp (-(1 / 3 : ℝ) * (Real.log X' / Real.log Q) *
        Real.log (Real.log X' / Real.log Q)) := by
  have hX'pos : 0 < X' := by linarith
  have hQpos : 0 < Q := by linarith
  have hlogQpos : 0 < Real.log Q := Real.log_pos (by linarith)
  have hlogX'pos : 0 < Real.log X' := Real.log_pos (by linarith)
  have hYpos : 0 < Y := by
    have : 0 < X' ^ ((3 : ℝ) / 4) := Real.rpow_pos_of_pos hX'pos _
    linarith
  have hlogY_ge : (3 / 4 : ℝ) * Real.log X' ≤ Real.log Y := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hX'pos ((3 : ℝ) / 4)) hY
    rwa [Real.log_rpow hX'pos] at h
  set v : ℝ := Real.log X' / Real.log Q with hv_def
  set u : ℝ := Real.log Y / Real.log Q with hu_def
  have hu_ge : (3 / 4 : ℝ) * v ≤ u := by
    rw [hv_def, hu_def]
    have h := div_le_div_of_nonneg_right hlogY_ge hlogQpos.le
    calc (3 / 4 : ℝ) * (Real.log X' / Real.log Q)
        = ((3 / 4 : ℝ) * Real.log X') / Real.log Q := by ring
      _ ≤ Real.log Y / Real.log Q := h
  have hv_ge1 : 1 ≤ v := by
    rw [hv_def]
    exact (one_le_div hlogQpos).mpr (Real.log_le_log hQpos hQX')
  have hu_pos : 0 < u := by
    have : (0 : ℝ) < (3 / 4) * v := by nlinarith
    linarith
  by_cases hv13 : v ≤ 4 / 3
  · -- small v: crude bounds
    have hLHS_le : -(1 / 2 : ℝ) * u * Real.log u ≤ 1 / 2 := by
      by_cases hu1 : 1 ≤ u
      · have hlogu : 0 ≤ Real.log u := Real.log_nonneg hu1
        have : 0 ≤ u * Real.log u := mul_nonneg (by linarith) hlogu
        nlinarith
      · push_neg at hu1
        have hu34 : (3 / 4 : ℝ) ≤ u := by nlinarith
        have hloginv : Real.log u ≥ 1 - 1 / u := by
          have h := Real.log_le_sub_one_of_pos (show 0 < 1 / u by positivity)
          rw [Real.log_div one_ne_zero hu_pos.ne'] at h
          rw [Real.log_one] at h
          linarith
        have hulogu : u - 1 ≤ u * Real.log u := by
          have := mul_le_mul_of_nonneg_left hloginv (by linarith : (0 : ℝ) ≤ u)
          have hcancel : u * (1 - 1 / u) = u - 1 := by
            field_simp [hu_pos.ne']
          linarith
        nlinarith
    have hE_ge : Real.exp (-1) ≤
        Real.exp (-(1 / 3 : ℝ) * v * Real.log v) := by
      apply Real.exp_le_exp.mpr
      have hlogv_nonneg : 0 ≤ Real.log v := Real.log_nonneg hv_ge1
      have hlogv_le : Real.log v ≤ 1 / 3 := by
        have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < v)
        linarith
      have hprod : v * Real.log v ≤ 4 / 9 := by
        nlinarith
      nlinarith
    have hLHS_exp := Real.exp_le_exp.mpr hLHS_le
    calc Real.exp (-(Real.log Y / (2 * Real.log Q)) * Real.log (Real.log Y / Real.log Q))
        = Real.exp (-(1 / 2 : ℝ) * u * Real.log u) := by rw [hu_def]; ring_nf
      _ ≤ Real.exp (1 / 2) := hLHS_exp
      _ ≤ Real.exp 8 * Real.exp (-1) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by norm_num)
      _ ≤ Real.exp 8 * Real.exp (-(1 / 3 : ℝ) * v * Real.log v) :=
          mul_le_mul_of_nonneg_left hE_ge (Real.exp_pos 8).le
      _ = Real.exp 8 * Real.exp (-(1 / 3 : ℝ) * v * Real.log v) := rfl
  · push_neg at hv13
    -- large v: compare exponents
    have hu0_ge1 : 1 ≤ (3 / 4 : ℝ) * v := by nlinarith
    have hmono : ((3 / 4 : ℝ) * v) * Real.log ((3 / 4 : ℝ) * v) ≤ u * Real.log u := by
      have hule : (3 / 4 : ℝ) * v ≤ u := hu_ge
      have hlu : Real.log ((3 / 4 : ℝ) * v) ≤ Real.log u :=
        Real.log_le_log (by linarith) hule
      have hl0 : 0 ≤ Real.log ((3 / 4 : ℝ) * v) := Real.log_nonneg hu0_ge1
      exact mul_le_mul hule hlu hl0 (by linarith)
    have hid : -(1 / 2 : ℝ) * u * Real.log u ≤
        -(1 / 2 : ℝ) * ((3 / 4 : ℝ) * v) * Real.log ((3 / 4 : ℝ) * v) := by
      nlinarith
    have h43 : Real.log (4 / 3) ≤ 1 / 3 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
      linarith
    have hrewrite : (1 / 3 : ℝ) * v * Real.log v -
        (1 / 2 : ℝ) * ((3 / 4 : ℝ) * v) * Real.log ((3 / 4 : ℝ) * v) =
        v * ((3 / 8 : ℝ) * Real.log (4 / 3) - (1 / 24 : ℝ) * Real.log v) := by
      have hlog_split : Real.log ((3 / 4 : ℝ) * v) = Real.log (3 / 4) + Real.log v := by
        rw [Real.log_mul (by norm_num) (by linarith : v ≠ 0)]
      have hlog34 : Real.log (3 / 4 : ℝ) = - Real.log (4 / 3) := by
        rw [show (3 / 4 : ℝ) = (4 / 3)⁻¹ by norm_num, Real.log_inv]
      rw [hlog_split, hlog34]
      ring
    have hh : (1 / 3 : ℝ) * v * Real.log v -
        (1 / 2 : ℝ) * ((3 / 4 : ℝ) * v) * Real.log ((3 / 4 : ℝ) * v) ≤ 8 := by
      rw [hrewrite]
      by_cases hv64 : v ≤ 64
      · have hbracket : (3 / 8 : ℝ) * Real.log (4 / 3) - (1 / 24 : ℝ) * Real.log v ≤
            (3 / 8 : ℝ) * (1 / 3) := by
          have hlv : 0 ≤ Real.log v := Real.log_nonneg hv_ge1
          nlinarith
        have hstep : v * ((3 / 8 : ℝ) * Real.log (4 / 3) - (1 / 24 : ℝ) * Real.log v) ≤
            v * ((3 / 8 : ℝ) * (1 / 3)) :=
          mul_le_mul_of_nonneg_left hbracket (by linarith only [hv_ge1])
        have hstep2 : v * ((3 / 8 : ℝ) * (1 / 3)) ≤ 64 * ((3 / 8 : ℝ) * (1 / 3)) :=
          mul_le_mul_of_nonneg_right hv64 (by positivity)
        nlinarith
      · have hv64' : (64 : ℝ) < v := lt_of_not_ge hv64
        have hlog64 : Real.log (64 : ℝ) = 6 * Real.log 2 := by
          rw [show (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) by norm_num, Real.log_pow]
          norm_num
        have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
        have hlogv : 3 < Real.log v := by
          have hlt := Real.log_lt_log (by norm_num : (0 : ℝ) < 64) hv64'
          rw [hlog64] at hlt
          linarith
        have hbracket : (3 / 8 : ℝ) * Real.log (4 / 3) - (1 / 24 : ℝ) * Real.log v ≤ 0 := by
          have h1 : (3 / 8 : ℝ) * Real.log (4 / 3) ≤ 1 / 8 := by nlinarith only [h43]
          nlinarith only [h1, hlogv]
        have hneg : v * ((3 / 8 : ℝ) * Real.log (4 / 3) - (1 / 24 : ℝ) * Real.log v) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith only [hv_ge1]) hbracket
        linarith
    have hexp : Real.exp (-(1 / 2 : ℝ) * u * Real.log u) ≤
        Real.exp (8 - (1 / 3 : ℝ) * v * Real.log v) := by
      apply Real.exp_le_exp.mpr
      linarith only [hid, hh]
    calc Real.exp (-(Real.log Y / (2 * Real.log Q)) * Real.log (Real.log Y / Real.log Q))
        = Real.exp (-(1 / 2 : ℝ) * u * Real.log u) := by
            congr 1
            rw [hu_def]
            ring
      _ ≤ Real.exp (8 - (1 / 3 : ℝ) * v * Real.log v) := hexp
      _ = Real.exp 8 * Real.exp (-(1 / 3 : ℝ) * v * Real.log v) := by
          rw [sub_eq_add_neg, Real.exp_add]
          congr 1
          ring


lemma outer_smooth_bound {C_sm : ℝ} (hCsm : 0 ≤ C_sm)
    (hSmooth : ∀ Y Q : ℝ, 2 ≤ Y → 2 ≤ Q →
      smoothCountSum Y Q ≤ C_sm * (1 / (Real.log Y) ^ 2 +
        Real.exp (-(Real.log Y / (2 * Real.log Q)) * Real.log (Real.log Y / Real.log Q))))
    {P Q X' : ℝ} {B : ℕ}
    (hP2 : 2 ≤ P) (hPQ : P ≤ Q) (hQX' : Q ≤ X') (hX'2 : 2 ≤ X') (hB : B = ⌊2 * X'⌋₊)
    (hX'big : 4 ≤ X') (hlogX' : 4 ≤ Real.log X') :
    ∑ n ∈ (Finset.Ioc ⌊X' ^ ((3 : ℝ) / 4)⌋₊ B).filter
        (fun n : ℕ => inPrimeRange P Q n), (1 : ℝ) / (n : ℝ) ≤
      C_sm * (16 / (3 * Real.log X') + 3 * Real.exp 8 * Real.log X' *
        Real.exp (-(1 / 3 : ℝ) * (Real.log X' / Real.log Q) *
          Real.log (Real.log X' / Real.log Q))) + (4 / 3) / Real.log X' := by
  classical
  have hQ2 : 2 ≤ Q := le_trans hP2 hPQ
  have hX'pos : 0 < X' := by linarith
  have hlogX'pos : 0 < Real.log X' := Real.log_pos (by linarith)
  have hlogQpos : 0 < Real.log Q := Real.log_pos (by linarith)
  set Y0 : ℝ := X' ^ ((3 : ℝ) / 4) with hY0_def
  set N0 : ℕ := ⌊Y0⌋₊ with hN0_def
  set A : ℕ := N0 + 1 with hA_def
  have hY0pos : 0 < Y0 := Real.rpow_pos_of_pos hX'pos _
  have hAt : Y0 < (A : ℝ) := by
    rw [hA_def, hN0_def]
    push_cast
    exact Nat.lt_floor_add_one Y0
  have hlogY0 : Real.log Y0 = (3 / 4 : ℝ) * Real.log X' := by
    rw [hY0_def, Real.log_rpow hX'pos]
  have hY0_ge2 : 2 ≤ Y0 := by
    have h4 : (4 : ℝ) ≤ X' := by linarith
    have hmono := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 4) h4 (by norm_num : (0:ℝ) ≤ 3/4)
    have h43 : (4 : ℝ) ^ ((3 : ℝ) / 4) = 2 ^ ((3 : ℝ) / 2) := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 2]
      rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
      norm_num
    have hge2 : (2 : ℝ) ≤ (4 : ℝ) ^ ((3 : ℝ) / 4) := by
      rw [h43]
      calc (2 : ℝ) = 2 ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ 2 ^ ((3 : ℝ) / 2) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    exact le_trans hge2 hmono
  have hA_le_B : A ≤ B := by
    rw [hB]
    apply Nat.le_floor
    have h1 : Y0 ≤ X' := by
      rw [hY0_def]
      calc X' ^ ((3 : ℝ) / 4) ≤ X' ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = X' := Real.rpow_one X'
    have hN0le : (N0 : ℝ) ≤ Y0 := Nat.floor_le hY0pos.le
    have hAreal : (A : ℝ) = (N0 : ℝ) + 1 := by simp [A]
    linarith
  -- Split the range into the singleton `{A}` and `Ioc A B`.
  have hIoc_split : Finset.Ioc N0 B = insert A (Finset.Ioc A B) := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_insert]
    omega
  have hA_not_mem : A ∉ Finset.Ioc A B := by simp
  have hfilter_split : (Finset.Ioc N0 B).filter (fun n : ℕ => inPrimeRange P Q n) =
      (if inPrimeRange P Q A then {A} else ∅) ∪
        (Finset.Ioc A B).filter (fun n : ℕ => inPrimeRange P Q n) := by
    ext n
    simp only [hIoc_split, Finset.mem_filter, Finset.mem_insert, Finset.mem_union,
      Finset.mem_singleton]
    by_cases h : n = A
    · subst h
      by_cases hA : inPrimeRange P Q A <;> simp [hA]
    · by_cases hA : inPrimeRange P Q A <;> simp [h, hA]
  have hsingle_le : (if inPrimeRange P Q A then (1 : ℝ) / (A : ℝ) else 0) ≤
      (4 / 3 : ℝ) / Real.log X' := by
    by_cases hAin : inPrimeRange P Q A
    · rw [if_pos hAin]
      have hApos : (0 : ℝ) < (A : ℝ) := by linarith
      have hle1 : 1 / (A : ℝ) ≤ 1 / Y0 := one_div_le_one_div_of_le hY0pos hAt.le
      have hlog_le : Real.log X' ≤ (4 / 3 : ℝ) * Y0 := by
        rw [hY0_def]
        have h := Real.log_le_rpow_div hX'pos.le (by norm_num : (0 : ℝ) < 3 / 4)
        calc Real.log X' ≤ X' ^ ((3 : ℝ) / 4) / (3 / 4) := h
          _ = (4 / 3 : ℝ) * X' ^ ((3 : ℝ) / 4) := by field_simp; ring
      have hlog_le' : Real.log X' ≤ (4 / 3 : ℝ) * (A : ℝ) := by linarith
      rw [div_le_div_iff₀ hApos hlogX'pos]
      nlinarith only [hlog_le']
    · rw [if_neg hAin]
      positivity
  -- Now handle `Ioc A B` by the dyadic decomposition.
  let f : ℕ → ℝ := fun n => if inPrimeRange P Q n then (1 : ℝ) / (n : ℝ) else 0
  obtain ⟨K, hKlt, hdecomp⟩ := sum_Ioc_dyadic_decomp f A B (by omega : 1 ≤ A)
  have hdyadic_sum : ∑ n ∈ (Finset.Ioc A B).filter (fun n : ℕ => inPrimeRange P Q n),
        (1 : ℝ) / (n : ℝ) = ∑ j ∈ Finset.range K,
          ∑ n ∈ Finset.Ioc (A * 2 ^ j) (min (A * 2 ^ (j + 1)) B),
            (if inPrimeRange P Q n then (1 : ℝ) / (n : ℝ) else 0) := by
    rw [Finset.sum_filter]
    exact hdecomp
  -- Block estimate
  have hblock_le : ∀ j ∈ Finset.range K,
      ∑ n ∈ Finset.Ioc (A * 2 ^ j) (min (A * 2 ^ (j + 1)) B),
          (if inPrimeRange P Q n then (1 : ℝ) / (n : ℝ) else 0) ≤
        C_sm * (1 / (Real.log Y0) ^ 2 +
          Real.exp 8 * Real.exp (-(1 / 3 : ℝ) * (Real.log X' / Real.log Q) *
            Real.log (Real.log X' / Real.log Q))) := by
    intro j hj
    set Yj : ℕ := A * 2 ^ j with hYj_def
    set y : ℝ := (Yj : ℝ) with hy_def
    have hy_gt : Y0 < y := by
      have hAY : (A : ℝ) ≤ y := by
        rw [hy_def, hYj_def]
        exact_mod_cast (Nat.le_mul_of_pos_right A (by positivity : 0 < 2 ^ j))
      linarith
    have hy2 : 2 ≤ y := le_trans hY0_ge2 hy_gt.le
    -- block subset of Icc y (2y)
    have hsub : Finset.Ioc Yj (min (A * 2 ^ (j + 1)) B) ⊆ Finset.Icc Yj (2 * Yj) := by
      intro n hn
      rw [Finset.mem_Ioc] at hn
      rw [Finset.mem_Icc]
      constructor
      · omega
      · have hmin : min (A * 2 ^ (j + 1)) B ≤ A * 2 ^ (j + 1) := min_le_left _ _
        have hpow : A * 2 ^ (j + 1) = 2 * Yj := by
          rw [hYj_def, pow_succ]
          ring
        omega
    have hstep1 : ∑ n ∈ Finset.Ioc Yj (min (A * 2 ^ (j + 1)) B),
          (if inPrimeRange P Q n then (1 : ℝ) / (n : ℝ) else 0) ≤
        ∑ n ∈ Finset.Icc Yj (2 * Yj),
          (if inPrimeRange P Q n then (1 : ℝ) / (n : ℝ) else 0) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro n hn _
      split_ifs <;> positivity
    have hstep2 : ∑ n ∈ Finset.Icc Yj (2 * Yj),
          (if inPrimeRange P Q n then (1 : ℝ) / (n : ℝ) else 0) ≤
        smoothCountSum y Q := by
      unfold smoothCountSum
      have hceil : ⌈y⌉₊ = Yj := by rw [hy_def, Nat.ceil_natCast]
      have hfloor : ⌊2 * y⌋₊ = 2 * Yj := by
        rw [hy_def]
        have : 2 * (Yj : ℝ) = ((2 * Yj : ℕ) : ℝ) := by push_cast; ring
        rw [this, Nat.floor_natCast]
      rw [hceil, hfloor]
      refine Finset.sum_le_sum fun n hn => ?_
      by_cases hIn : inPrimeRange P Q n
      · rw [if_pos hIn, if_pos (fun p hp hpn => (hIn p hp hpn).2)]
      · rw [if_neg hIn]
        split_ifs <;> positivity
    have hS := hSmooth y Q hy2 hQ2
    have hlogy_ge : (3 / 4 : ℝ) * Real.log X' ≤ Real.log y := by
      rw [← hlogY0]
      exact Real.log_le_log hY0pos hy_gt.le
    have hinv_le : 1 / (Real.log y) ^ 2 ≤ 1 / (Real.log Y0) ^ 2 := by
      have hlogY0pos : 0 < Real.log Y0 := by linarith
      have hlogypos : 0 < Real.log y := Real.log_pos (by linarith)
      have hsq : (Real.log Y0) ^ 2 ≤ (Real.log y) ^ 2 := by
        apply pow_le_pow_left₀ hlogY0pos.le (Real.log_le_log hY0pos hy_gt.le)
      exact one_div_le_one_div_of_le (by positivity) hsq
    have hexp_le := smooth_exp_le (Q := Q) (X' := X') (Y := y)
      hQ2 hQX' hX'2 hy_gt.le
    calc ∑ n ∈ Finset.Ioc (A * 2 ^ j) (min (A * 2 ^ (j + 1)) B),
          (if inPrimeRange P Q n then (1 : ℝ) / (n : ℝ) else 0)
        ≤ smoothCountSum y Q := le_trans hstep1 hstep2
      _ ≤ C_sm * (1 / (Real.log y) ^ 2 +
            Real.exp (-(Real.log y / (2 * Real.log Q)) *
              Real.log (Real.log y / Real.log Q))) := hS
      _ ≤ C_sm * (1 / (Real.log Y0) ^ 2 +
            Real.exp 8 * Real.exp (-(1 / 3 : ℝ) * (Real.log X' / Real.log Q) *
              Real.log (Real.log X' / Real.log Q))) := by
          apply mul_le_mul_of_nonneg_left _ hCsm
          have hnonneg1 : 0 ≤ 1 / (Real.log Y0) ^ 2 := by positivity
          have hexp_pos : 0 ≤ Real.exp (-(Real.log y / (2 * Real.log Q)) *
              Real.log (Real.log y / Real.log Q)) := (Real.exp_pos _).le
          linarith
  -- Bound K.
  have hK_bound : (K : ℝ) ≤ 3 * Real.log X' := by
    by_cases hK0 : K = 0
    · subst hK0
      simp only [Nat.cast_zero]
      linarith
    · have hKpos : 0 < K := Nat.pos_of_ne_zero hK0
      have hlast := hKlt (K - 1) (Nat.sub_lt hKpos (by norm_num))
      have hlast_real : (A : ℝ) * (2 : ℝ) ^ (K - 1) ≤ (B : ℝ) := by
        have := hlast.le
        -- convert Nat inequality
        have hcast : ((A * 2 ^ (K - 1) : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast this
        simpa [Nat.cast_mul, Nat.cast_pow] using hcast
      have hBle : (B : ℝ) ≤ 2 * X' := by rw [hB]; exact Nat.floor_le (by positivity)
      have hA_gt : Y0 < (A : ℝ) := hAt
      have h2pow_lt : (2 : ℝ) ^ (K - 1) ≤ 2 * X' / (A : ℝ) := by
        rw [le_div_iff₀ (by linarith : (0 : ℝ) < (A : ℝ))]
        nlinarith
      have hA_gt_Y0 : Y0 < (A : ℝ) := hAt
      have hratio_lt : 2 * X' / (A : ℝ) ≤ 2 * X' / Y0 := by
        exact div_le_div_of_nonneg_left (by positivity) hY0pos hAt.le
      have h2pow_le : (2 : ℝ) ^ (K - 1) ≤ 2 * X' / Y0 := le_trans h2pow_lt hratio_lt
      have h2pow_pos : 0 < (2 : ℝ) ^ (K - 1) := by positivity
      have hlog_lt : Real.log ((2 : ℝ) ^ (K - 1)) ≤ Real.log (2 * X' / Y0) :=
        Real.log_le_log h2pow_pos h2pow_le
      have hleft : Real.log ((2 : ℝ) ^ (K - 1)) = ((K - 1 : ℕ) : ℝ) * Real.log 2 := by
        rw [Real.log_pow]
      have hright : Real.log (2 * X' / Y0) = Real.log 2 + (1 / 4 : ℝ) * Real.log X' := by
        have hY0pow : X' / Y0 = X' ^ (1 / 4 : ℝ) := by
          rw [hY0_def]
          rw [show X' / X' ^ ((3 : ℝ) / 4) = X' ^ (1 : ℝ) / X' ^ ((3 : ℝ) / 4) by rw [Real.rpow_one]]
          rw [← Real.rpow_sub hX'pos]
          norm_num
        have hdiv : 2 * X' / Y0 = 2 * (X' / Y0) := by field_simp
        rw [hdiv, Real.log_mul (by norm_num) (by positivity), hY0pow, Real.log_rpow hX'pos]
      have hKsub : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
        simpa using Nat.cast_sub (show 1 ≤ K by omega)
      have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hineq : ((K : ℝ) - 1) * Real.log 2 ≤ Real.log 2 + (1 / 4 : ℝ) * Real.log X' := by
        rw [← hKsub, ← hleft, ← hright]
        exact hlog_lt
      have hineq2 : (K : ℝ) * Real.log 2 ≤ 2 * Real.log 2 + (1 / 4 : ℝ) * Real.log X' := by
        linarith
      have hineq3 : (K : ℝ) * (1 / 2) ≤ (K : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_left hlog2_gt.le (by positivity)
      have hineq4 : (K : ℝ) ≤ 3 * Real.log X' := by nlinarith
      exact hineq4
  -- Sum the blocks.
  have hsum_blocks : ∑ j ∈ Finset.range K,
      ∑ n ∈ Finset.Ioc (A * 2 ^ j) (min (A * 2 ^ (j + 1)) B),
        (if inPrimeRange P Q n then (1 : ℝ) / (n : ℝ) else 0) ≤
      (K : ℝ) * (C_sm * (1 / (Real.log Y0) ^ 2 +
        Real.exp 8 * Real.exp (-(1 / 3 : ℝ) * (Real.log X' / Real.log Q) *
          Real.log (Real.log X' / Real.log Q)))) := by
    calc ∑ j ∈ Finset.range K, _
        ≤ ∑ _j ∈ Finset.range K, (C_sm * (1 / (Real.log Y0) ^ 2 +
            Real.exp 8 * Real.exp (-(1 / 3 : ℝ) * (Real.log X' / Real.log Q) *
              Real.log (Real.log X' / Real.log Q)))) :=
            Finset.sum_le_sum hblock_le
      _ = (K : ℝ) * (C_sm * (1 / (Real.log Y0) ^ 2 +
            Real.exp 8 * Real.exp (-(1 / 3 : ℝ) * (Real.log X' / Real.log Q) *
              Real.log (Real.log X' / Real.log Q)))) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  -- Combine and simplify.
  have hK_nonneg : (0 : ℝ) ≤ (K : ℝ) := by positivity
  have hF_nonneg : 0 ≤ C_sm * (1 / (Real.log Y0) ^ 2 +
      Real.exp 8 * Real.exp (-(1 / 3 : ℝ) * (Real.log X' / Real.log Q) *
        Real.log (Real.log X' / Real.log Q))) := by
    apply mul_nonneg hCsm
    have h1 : 0 ≤ 1 / (Real.log Y0) ^ 2 := by positivity
    have h2 : 0 ≤ Real.exp 8 * Real.exp (-(1 / 3 : ℝ) * (Real.log X' / Real.log Q) *
        Real.log (Real.log X' / Real.log Q)) := by positivity
    linarith
  have hdyadic_le : ∑ n ∈ (Finset.Ioc A B).filter (fun n : ℕ => inPrimeRange P Q n),
        (1 : ℝ) / (n : ℝ) ≤
      C_sm * (16 / (3 * Real.log X') + 3 * Real.exp 8 * Real.log X' *
        Real.exp (-(1 / 3 : ℝ) * (Real.log X' / Real.log Q) *
          Real.log (Real.log X' / Real.log Q))) := by
    set E : ℝ := Real.exp (-(1 / 3 : ℝ) * (Real.log X' / Real.log Q) *
      Real.log (Real.log X' / Real.log Q)) with hE_def
    rw [hdyadic_sum]
    have hlogX'ne : Real.log X' ≠ 0 := hlogX'pos.ne'
    have h1 : 1 / (Real.log Y0) ^ 2 = 16 / (9 * (Real.log X') ^ 2) := by
      rw [hlogY0]
      field_simp
      ring
    have hfinal : (3 * Real.log X') * (C_sm * (1 / (Real.log Y0) ^ 2 +
        Real.exp 8 * E)) =
        C_sm * (16 / (3 * Real.log X') + 3 * Real.exp 8 * Real.log X' * E) := by
      rw [h1]
      field_simp [hlogX'ne]
      ring
    have hstep : ∑ j ∈ Finset.range K,
        ∑ n ∈ Finset.Ioc (A * 2 ^ j) (min (A * 2 ^ (j + 1)) B),
          (if inPrimeRange P Q n then (1 : ℝ) / (n : ℝ) else 0) ≤
        (K : ℝ) * (C_sm * (1 / (Real.log Y0) ^ 2 + Real.exp 8 * E)) := by
      simpa [E] using hsum_blocks
    calc ∑ j ∈ Finset.range K,
          ∑ n ∈ Finset.Ioc (A * 2 ^ j) (min (A * 2 ^ (j + 1)) B),
            (if inPrimeRange P Q n then (1 : ℝ) / (n : ℝ) else 0)
        ≤ (K : ℝ) * (C_sm * (1 / (Real.log Y0) ^ 2 + Real.exp 8 * E)) := hstep
      _ ≤ (3 * Real.log X') * (C_sm * (1 / (Real.log Y0) ^ 2 + Real.exp 8 * E)) :=
          mul_le_mul_of_nonneg_right hK_bound (by
            apply mul_nonneg hCsm
            have h1' : 0 ≤ 1 / (Real.log Y0) ^ 2 := by positivity
            have h2' : 0 ≤ Real.exp 8 * E := by positivity
            linarith)
      _ = C_sm * (16 / (3 * Real.log X') + 3 * Real.exp 8 * Real.log X' * E) := hfinal
      _ = C_sm * (16 / (3 * Real.log X') + 3 * Real.exp 8 * Real.log X' *
          Real.exp (-(1 / 3 : ℝ) * (Real.log X' / Real.log Q) *
            Real.log (Real.log X' / Real.log Q))) := by rw [← hE_def]
  have htotal := add_le_add hsingle_le hdyadic_le
  have horig : ∑ n ∈ (Finset.Ioc N0 B).filter (fun n : ℕ => inPrimeRange P Q n),
        (1 : ℝ) / (n : ℝ) =
      (if inPrimeRange P Q A then (1 : ℝ) / (A : ℝ) else 0) +
        ∑ n ∈ (Finset.Ioc A B).filter (fun n : ℕ => inPrimeRange P Q n),
          (1 : ℝ) / (n : ℝ) := by
    rw [hfilter_split]
    by_cases hA : inPrimeRange P Q A
    · rw [if_pos hA]
      rw [Finset.sum_union]
      · rw [Finset.sum_singleton]
        simp [hA, one_div]
      · rw [Finset.disjoint_left]
        intro x hx hy
        rw [Finset.mem_singleton] at hx
        subst hx
        exact hA_not_mem (Finset.mem_filter.mp hy).1
    · rw [if_neg hA]
      simp [hA]
  rw [horig]
  calc (if inPrimeRange P Q A then (1 : ℝ) / (A : ℝ) else 0) +
        ∑ n ∈ (Finset.Ioc A B).filter (fun n : ℕ => inPrimeRange P Q n),
          (1 : ℝ) / (n : ℝ)
      ≤ (4 / 3 : ℝ) / Real.log X' +
          C_sm * (16 / (3 * Real.log X') + 3 * Real.exp 8 * Real.log X' *
            Real.exp (-(1 / 3 : ℝ) * (Real.log X' / Real.log Q) *
              Real.log (Real.log X' / Real.log Q))) := htotal
    _ = C_sm * (16 / (3 * Real.log X') + 3 * Real.exp 8 * Real.log X' *
            Real.exp (-(1 / 3 : ℝ) * (Real.log X' / Real.log Q) *
              Real.log (Real.log X' / Real.log Q))) + (4 / 3 : ℝ) / Real.log X' := by ring


lemma conditional_harmonic_le_eight {A B : ℕ} {X' Y : ℝ} {k : ℕ}
    (hA : A = ⌊X'⌋₊) (hB : B = ⌊2 * X'⌋₊) (hY : Y = X' / (k : ℝ))
    (hk : 1 ≤ k) (hX'2 : 2 ≤ X') :
    ∑ n ∈ Finset.Icc 1 B,
        (if A ≤ k * n ∧ k * n ≤ B then (1 : ℝ) / (n : ℝ) else 0) ≤ 8 := by
  classical
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hX'pos : 0 < X' := by linarith
  set S : Finset ℕ := (Finset.Icc 1 B).filter (fun n => A ≤ k * n ∧ k * n ≤ B) with hS_def
  have hsum_eq : ∑ n ∈ Finset.Icc 1 B,
        (if A ≤ k * n ∧ k * n ≤ B then (1 : ℝ) / (n : ℝ) else 0) =
      ∑ n ∈ S, (1 : ℝ) / (n : ℝ) := by
    rw [hS_def]
    exact (Finset.sum_filter (fun n => A ≤ k * n ∧ k * n ≤ B) (fun n => (1 : ℝ)/(n:ℝ))).symm
  rw [hsum_eq]
  have hS_sub : S ⊆ Finset.Icc 1 (⌊2 * Y⌋₊) := by
    intro n hn
    rw [hS_def, Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨hn1, hnB⟩, hAn, hBn⟩ := hn
    rw [Finset.mem_Icc]
    refine ⟨hn1, ?_⟩
    have hBfloor : (B : ℝ) ≤ 2 * X' := by rw [hB]; exact Nat.floor_le (by positivity)
    have hkn : (k : ℝ) * (n : ℝ) ≤ 2 * X' := by
      have h : ((k * n : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast hBn
      push_cast at h
      linarith
    have hn2Y : (n : ℝ) ≤ 2 * Y := by
      rw [hY]
      calc (n : ℝ) ≤ 2 * X' / (k : ℝ) := by
            rw [le_div_iff₀ hkpos]; linarith
        _ = 2 * (X' / (k : ℝ)) := by field_simp
    exact Nat.le_floor hn2Y
  have hcard_nat : S.card ≤ ⌊2 * Y⌋₊ := by
    have h := Finset.card_le_card hS_sub
    rw [Nat.card_Icc] at h
    simpa using h
  by_cases hY2 : 2 ≤ Y
  · have hterm : ∀ n ∈ S, (1 : ℝ) / (n : ℝ) ≤ 2 / Y := by
      intro n hn
      rw [hS_def, Finset.mem_filter, Finset.mem_Icc] at hn
      obtain ⟨⟨hn1, _⟩, hAn, _⟩ := hn
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hAle : (A : ℝ) ≤ (k : ℝ) * (n : ℝ) := by exact_mod_cast hAn
      have hAfloor : X' - 1 < (A : ℝ) := by rw [hA]; exact Nat.sub_one_lt_floor X'
      have hlt : X' - 1 < (k : ℝ) * (n : ℝ) := by linarith
      have hdiv : X' / (k : ℝ) - 1 / (k : ℝ) < (n : ℝ) := by
        have h := div_lt_div_of_pos_right hlt hkpos
        rwa [sub_div, mul_div_cancel_left₀ _ hkpos.ne'] at h
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have h1k_le : 1 / (k : ℝ) ≤ 1 := by rw [div_le_one hkpos]; exact hk1
      have hn_ge : Y / 2 ≤ (n : ℝ) := by
        rw [← hY] at hdiv
        have hlt1 : Y - 1 < (n : ℝ) := by linarith [hdiv, h1k_le]
        linarith [hY2, hlt1]
      have hle : 1 / (n : ℝ) ≤ 1 / (Y / 2) :=
        one_div_le_one_div_of_le (by linarith) hn_ge
      have h2Y : 1 / (Y / 2) = 2 / Y := by field_simp [show Y ≠ 0 by linarith]
      linarith
    have hsum_le : ∑ n ∈ S, (1 : ℝ) / (n : ℝ) ≤ (S.card : ℝ) * (2 / Y) := by
      calc ∑ n ∈ S, (1 : ℝ) / (n : ℝ) ≤ ∑ _n ∈ S, (2 / Y) := Finset.sum_le_sum hterm
        _ = (S.card : ℝ) * (2 / Y) := by rw [Finset.sum_const, nsmul_eq_mul]
    calc ∑ n ∈ S, (1 : ℝ) / (n : ℝ) ≤ (S.card : ℝ) * (2 / Y) := hsum_le
      _ ≤ (2 * Y) * (2 / Y) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have hfloor_le : (⌊2 * Y⌋₊ : ℝ) ≤ 2 * Y := Nat.floor_le (by linarith)
          have : (S.card : ℝ) ≤ (⌊2 * Y⌋₊ : ℝ) := by exact_mod_cast hcard_nat
          linarith
      _ = 4 := by field_simp [show Y ≠ 0 by linarith]; ring
      _ ≤ 8 := by norm_num
  · push_neg at hY2
    have hYpos : 0 < Y := by rw [hY]; positivity
    have hfloor_lt : ⌊2 * Y⌋₊ < 4 := by
      have h0 : 0 ≤ 2 * Y := by linarith
      have h4 : 2 * Y < ((4 : ℕ) : ℝ) := by push_cast; linarith
      exact (Nat.floor_lt (a := 2 * Y) (n := 4) h0).mpr h4
    have hcard_le3 : S.card ≤ 3 := by omega
    have hcard_real : (S.card : ℝ) ≤ 3 := by exact_mod_cast hcard_le3
    have hterm1 : ∀ n ∈ S, (1 : ℝ) / (n : ℝ) ≤ 1 := by
      intro n hn
      rw [hS_def, Finset.mem_filter, Finset.mem_Icc] at hn
      have hn1 : 1 ≤ n := hn.1.1
      have hnpos : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      rw [div_le_one (by linarith)]
      exact hnpos
    have hsum_le : ∑ n ∈ S, (1 : ℝ) / (n : ℝ) ≤ (S.card : ℝ) := by
      calc ∑ n ∈ S, (1 : ℝ) / (n : ℝ) ≤ ∑ _n ∈ S, (1 : ℝ) := Finset.sum_le_sum hterm1
        _ = (S.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith


lemma exists_log_pow_le_rpow {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    ∃ X0 : ℝ, 1 < X0 ∧ ∀ x : ℝ, X0 ≤ x → (Real.log x) ^ a ≤ x ^ δ := by
  set η : ℝ := δ / (2 * a) with hη_def
  have hη : 0 < η := by positivity
  set K : ℝ := η ^ (-a) with hK_def
  have hKpos : 0 < K := Real.rpow_pos_of_pos hη _
  have hKinv : K = 1 / η ^ a := by
    rw [hK_def, Real.rpow_neg hη.le, one_div]
  set X0 : ℝ := max 2 (K ^ (2 / δ) + 1) with hX0_def
  have hX02 : 2 ≤ X0 := le_max_left _ _
  refine ⟨X0, lt_of_lt_of_le (by norm_num : (1:ℝ) < 2) hX02, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := by linarith
  have hxpos : 0 < x := by linarith
  have hlog_nonneg : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hlog_le : Real.log x ≤ x ^ η / η := Real.log_le_rpow_div hxpos.le hη
  have hpow_le : (Real.log x) ^ a ≤ (x ^ η / η) ^ a :=
    Real.rpow_le_rpow hlog_nonneg hlog_le ha.le
  have hxa : (x ^ η / η) ^ a = x ^ (δ / 2) / η ^ a := by
    rw [Real.div_rpow (Real.rpow_nonneg hxpos.le η) hη.le a,
      ← Real.rpow_mul hxpos.le η a]
    have hηa : η * a = δ / 2 := by
      rw [hη_def]; field_simp [ha.ne']; ring
    rw [hηa]
  have hK_base_le : K ^ (2 / δ) ≤ x := by
    have h : K ^ (2 / δ) + 1 ≤ X0 := le_max_right _ _
    linarith
  have hxK : K ≤ x ^ (δ / 2) := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hKpos.le (2 / δ)) hK_base_le
      (by positivity : (0 : ℝ) ≤ δ / 2)
    have hleft : (K ^ (2 / δ)) ^ (δ / 2) = K := by
      rw [← Real.rpow_mul hKpos.le (2 / δ) (δ / 2)]
      have : (2 / δ) * (δ / 2) = 1 := by field_simp [hδ.ne']
      rw [this, Real.rpow_one]
    rwa [hleft] at h
  calc (Real.log x) ^ a ≤ (x ^ η / η) ^ a := hpow_le
    _ = x ^ (δ / 2) / η ^ a := hxa
    _ = x ^ (δ / 2) * K := by
        rw [hKinv]; field_simp
    _ ≤ x ^ (δ / 2) * x ^ (δ / 2) :=
        mul_le_mul_of_nonneg_left hxK (Real.rpow_nonneg hxpos.le _)
    _ = x ^ δ := by
        rw [← Real.rpow_add hxpos]
        ring_nf

lemma exists_log_mul_rpow_le {d K : ℝ} (hd : 0 < d) (hK : 0 ≤ K) :
    ∃ Y0 : ℝ, 1 < Y0 ∧ ∀ y : ℝ, Y0 ≤ y → K * Real.log y * y ^ (-d) ≤ 1 := by
  set A : ℝ := K * (2 / d) + 1 with hA_def
  have hApos : 0 < A := by rw [hA_def]; positivity
  set Y0 : ℝ := max 2 (A ^ (2 / d) + 1) with hY0_def
  have hY02 : 2 ≤ Y0 := le_max_left _ _
  refine ⟨Y0, lt_of_lt_of_le (by norm_num : (1:ℝ) < 2) hY02, fun y hy => ?_⟩
  have hy1 : 1 ≤ y := by linarith
  have hypos : 0 < y := by linarith
  have hlog_nonneg : 0 ≤ Real.log y := Real.log_nonneg hy1
  have hlog_le : Real.log y ≤ y ^ (d / 2) / (d / 2) :=
    Real.log_le_rpow_div hypos.le (by positivity)
  have hlog_le' : Real.log y ≤ (2 / d) * y ^ (d / 2) := by
    have hd2 : 0 < d / 2 := by positivity
    have h := (le_div_iff₀ hd2).mp hlog_le
    have hmul := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 2 / d)
    have heq1 : (Real.log y * (d / 2)) * (2 / d) = Real.log y := by
      field_simp [hd.ne']
    have heq2 : y ^ (d / 2) * (2 / d) = (2 / d) * y ^ (d / 2) := by ring
    linarith
  have hA_le : A ≤ y ^ (d / 2) := by
    have hbase : A ^ (2 / d) ≤ y := by
      have h : A ^ (2 / d) + 1 ≤ Y0 := le_max_right _ _
      linarith
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hApos.le (2 / d)) hbase
      (by positivity : (0 : ℝ) ≤ d / 2)
    have hleft : (A ^ (2 / d)) ^ (d / 2) = A := by
      rw [← Real.rpow_mul hApos.le (2 / d) (d / 2)]
      have : (2 / d) * (d / 2) = 1 := by field_simp [hd.ne']
      rw [this, Real.rpow_one]
    rwa [hleft] at h
  have hbound : K * Real.log y * y ^ (-d) ≤ (A - 1) * y ^ (-(d / 2)) := by
    have hyneg_pos : 0 < y ^ (-d) := Real.rpow_pos_of_pos hypos _
    have hstep : K * Real.log y * y ^ (-d) ≤ K * ((2 / d) * y ^ (d / 2)) * y ^ (-d) := by
      have hmul := mul_le_mul_of_nonneg_left hlog_le' hK
      have hmul2 := mul_le_mul_of_nonneg_right hmul (show 0 ≤ y ^ (-d) by positivity)
      simpa [mul_assoc] using hmul2
    have hrhs : K * ((2 / d) * y ^ (d / 2)) * y ^ (-d) = (A - 1) * y ^ (-(d / 2)) := by
      have hA1 : A - 1 = K * (2 / d) := by rw [hA_def]; ring
      rw [hA1]
      have hpow_mul : y ^ (d / 2) * y ^ (-d) = y ^ (-(d / 2)) := by
        rw [← Real.rpow_add hypos]
        congr 1; ring
      calc K * ((2 / d) * y ^ (d / 2)) * y ^ (-d)
          = (K * (2 / d)) * (y ^ (d / 2) * y ^ (-d)) := by ring
        _ = (K * (2 / d)) * y ^ (-(d / 2)) := by rw [hpow_mul]
    linarith
  have hyneg_le : y ^ (-(d / 2)) ≤ 1 / A := by
    have hypospow : 0 < y ^ (d / 2) := Real.rpow_pos_of_pos hypos _
    have h1 : 1 / y ^ (d / 2) ≤ 1 / A :=
      one_div_le_one_div_of_le hApos hA_le
    have h2 : y ^ (-(d / 2)) = 1 / y ^ (d / 2) := by
      rw [Real.rpow_neg hypos.le, one_div]
    rwa [h2]
  have hAle1 : A - 1 ≤ A := by linarith
  have hA1_nonneg : 0 ≤ A - 1 := by
    rw [hA_def]
    have : 0 ≤ K * (2 / d) := mul_nonneg hK (by positivity)
    linarith
  calc K * Real.log y * y ^ (-d) ≤ (A - 1) * y ^ (-(d / 2)) := hbound
    _ ≤ (A - 1) * (1 / A) := by
        exact mul_le_mul_of_nonneg_left hyneg_le hA1_nonneg
    _ ≤ A * (1 / A) := mul_le_mul_of_nonneg_right hAle1 (by positivity)
    _ = 1 := by field_simp [hApos.ne']


end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqHalasz

open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-- The Ramaré-weighted, prime-sieve-twisted Halász sum of MRT Lemma A.5. -/
def highFreqHalaszSum (f : ℕ → ℂ) (keepPrime : ℕ → Prop) (P Q t X' : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc ⌊X'⌋₊ ⌊2 * X'⌋₊,
    sieveFn keepPrime n * f n * (n : ℂ) ^ (-(1 : ℂ) - (t : ℂ) * Complex.I) /
      ((countPrimesIn P Q n : ℂ) + 1)

/-- MRT Lemma A.5 (arXiv:1503.05121v3, Appendix A, p. 24). -/
def HighFreqHalaszStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε →
    ∃ X_min : ℝ, 1 < X_min ∧
      ∀ (f : ℕ → ℂ), IsCompletelyMultiplicative f →
        (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) →
        ∀ (keepPrime : ℕ → Prop) (X X' P Q t₁ t : ℝ),
          X_min ≤ X → Real.sqrt X ≤ X' → X' ≤ X → 2 ≤ P → P ≤ Q → Q ≤ X' →
          |t₁| ≤ X → |t| ≤ X / 2 →
          (∀ u : ℝ, |u| ≤ X → primeDist f t₁ X ≤ primeDist f u X) →
          ((1 / 8 : ℝ) * Real.log (Real.log X) ≤ primeDist f t₁ X ∨
            Real.log X ^ ((1 : ℝ) / 16) < |t - t₁|) →
          ‖highFreqHalaszSum f keepPrime P Q t X'‖ ≤
            C * (Real.log Q /
                (Real.log X ^ ((1 : ℝ) / 6 - 1 / (3 * Real.pi) - ε) * Real.log P) +
              Real.log X * Real.exp (-(Real.log X' / (3 * Real.log Q)) *
                Real.log (Real.log X' / Real.log Q)))

lemma norm_highFreqHalaszSum_le_four {f : ℕ → ℂ}
    (hf1 : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) (keepPrime : ℕ → Prop)
    {P Q t X' : ℝ} (hX'2 : 2 ≤ X') :
    ‖highFreqHalaszSum f keepPrime P Q t X'‖ ≤ 4 := by
  unfold highFreqHalaszSum
  set A : ℕ := ⌊X'⌋₊ with hA_def
  set B : ℕ := ⌊2 * X'⌋₊ with hB_def
  have hsum_le : ‖∑ n ∈ Finset.Icc A B,
        sieveFn keepPrime n * f n * (n : ℂ) ^ (-(1 : ℂ) - (t : ℂ) * Complex.I) /
          ((countPrimesIn P Q n : ℂ) + 1)‖ ≤ ∑ n ∈ Finset.Icc A B, (1 : ℝ) / (n : ℝ) := by
    refine le_trans (norm_sum_le _ _) ?_
    refine Finset.sum_le_sum fun n hn => ?_
    rw [Finset.mem_Icc] at hn
    have hn1 : 1 ≤ n := by
      have hA1 : 1 ≤ A := by
        rw [hA_def]
        exact Nat.le_floor (by simpa using (show (1 : ℝ) ≤ X' by linarith))
      omega
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    rw [norm_div, norm_mul, norm_mul]
    have hs : ‖sieveFn keepPrime n‖ ≤ 1 := norm_sieveFn_le_one keepPrime n
    have hf : ‖f n‖ ≤ 1 := hf1 n hn1
    have hcp : ‖(n : ℂ) ^ (-(1 : ℂ) - (t : ℂ) * Complex.I)‖ = 1 / (n : ℝ) := by
      have hsplit : -(1 : ℂ) - (t : ℂ) * Complex.I =
          (-(t : ℂ) * Complex.I) + (-1 : ℂ) := by ring
      have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hsplit, Complex.cpow_add _ _ hne, Complex.cpow_neg_one]
      rw [norm_mul, norm_nat_cpow_neg_mul_I hn1 t, norm_inv, Complex.norm_natCast, one_mul,
        one_div]
    have hden : (1 : ℝ) ≤ ‖(countPrimesIn P Q n : ℂ) + 1‖ := by
      have hcast : (countPrimesIn P Q n : ℂ) + 1 = ((countPrimesIn P Q n + 1 : ℕ) : ℂ) := by
        push_cast; ring
      rw [hcast, Complex.norm_natCast]
      have : (1 : ℝ) ≤ ((countPrimesIn P Q n + 1 : ℕ) : ℝ) := by
        exact_mod_cast (Nat.succ_le_succ (Nat.zero_le _))
      exact this
    rw [hcp]
    have hnum_nonneg : 0 ≤ ‖sieveFn keepPrime n‖ * ‖f n‖ * (1 / (n : ℝ)) := by positivity
    calc ‖sieveFn keepPrime n‖ * ‖f n‖ * (1 / (n : ℝ)) /
          ‖(countPrimesIn P Q n : ℂ) + 1‖
        ≤ ‖sieveFn keepPrime n‖ * ‖f n‖ * (1 / (n : ℝ)) := by
            rw [div_le_iff₀ (by linarith : (0 : ℝ) < ‖(countPrimesIn P Q n : ℂ) + 1‖)]
            calc ‖sieveFn keepPrime n‖ * ‖f n‖ * (1 / (n : ℝ))
                = ‖sieveFn keepPrime n‖ * ‖f n‖ * (1 / (n : ℝ)) * 1 := by ring
              _ ≤ ‖sieveFn keepPrime n‖ * ‖f n‖ * (1 / (n : ℝ)) *
                    ‖(countPrimesIn P Q n : ℂ) + 1‖ :=
                  mul_le_mul_of_nonneg_left hden hnum_nonneg
      _ ≤ 1 * 1 * (1 / (n : ℝ)) := by
            gcongr
      _ = 1 / (n : ℝ) := by ring
  refine le_trans hsum_le ?_
  -- harmonic bound over Icc A B
  have hA1 : 1 ≤ A := by
    rw [hA_def]
    exact Nat.le_floor (by simpa using (show (1 : ℝ) ≤ X' by linarith))
  have hA_ge : X'/2 ≤ (A : ℝ) := by
    have h : X' - 1 < (A : ℝ) := by rw [hA_def]; exact Nat.sub_one_lt_floor X'
    linarith
  have hB_le : (B : ℝ) ≤ 2 * X' := by
    rw [hB_def]; exact Nat.floor_le (by positivity)
  have hcard : ((Finset.Icc A B).card : ℝ) ≤ 2 * X' := by
    have h : (Finset.Icc A B).card ≤ B := by
      rw [Nat.card_Icc]; omega
    have h' : ((Finset.Icc A B).card : ℝ) ≤ (B : ℝ) := by exact_mod_cast h
    linarith
  have hterm : ∀ n ∈ Finset.Icc A B, (1 : ℝ) / (n : ℝ) ≤ 2 / X' := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hnA : X' / 2 ≤ (n : ℝ) := le_trans hA_ge (by exact_mod_cast hn.1)
    have hle : 1 / (n : ℝ) ≤ 1 / (X' / 2) :=
      one_div_le_one_div_of_le (by linarith) hnA
    have h2X' : 1 / (X' / 2) = 2 / X' := by field_simp [show X' ≠ 0 by linarith]
    linarith
  calc ∑ n ∈ Finset.Icc A B, (1 : ℝ) / (n : ℝ)
      ≤ ∑ _n ∈ Finset.Icc A B, (2 / X') := Finset.sum_le_sum hterm
    _ = ((Finset.Icc A B).card : ℝ) * (2 / X') := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * X') * (2 / X') := by
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 4 := by field_simp [show X' ≠ 0 by linarith]; ring


lemma norm_halaszOuter_le {P Q t : ℝ} {f : ℕ → ℂ} (hf1 : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1)
    (keepPrime : ℕ → Prop) {n : ℕ} (hn : 1 ≤ n) :
    ‖halaszOuter f keepPrime P Q t n‖ ≤ 1 / (n : ℝ) := by
  unfold halaszOuter
  rw [norm_div, norm_mul, norm_mul]
  have hs : ‖sieveFn keepPrime n‖ ≤ 1 := norm_sieveFn_le_one keepPrime n
  have hf : ‖f n‖ ≤ 1 := hf1 n hn
  have hp : ‖(n : ℂ) ^ (halaszExp t)‖ = 1 / (n : ℝ) := norm_nat_cpow_halaszExp n hn t
  rw [hp]
  have hden : (1 : ℝ) ≤ ‖(countPrimesIn P Q n : ℂ) + 1‖ := by
    have hcast : (countPrimesIn P Q n : ℂ) + 1 = ((countPrimesIn P Q n + 1 : ℕ) : ℂ) := by
      push_cast; ring
    rw [hcast, Complex.norm_natCast]
    exact_mod_cast (Nat.succ_le_succ (Nat.zero_le _))
  have hnum_nonneg : 0 ≤ ‖sieveFn keepPrime n‖ * ‖f n‖ * (1 / (n : ℝ)) := by positivity
  have hnum_le : ‖sieveFn keepPrime n‖ * ‖f n‖ * (1 / (n : ℝ)) ≤ 1 / (n : ℝ) := by
    calc ‖sieveFn keepPrime n‖ * ‖f n‖ * (1 / (n : ℝ))
        ≤ 1 * 1 * (1 / (n : ℝ)) := by gcongr
      _ = 1 / (n : ℝ) := by ring
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < ‖(countPrimesIn P Q n : ℂ) + 1‖)]
  calc ‖sieveFn keepPrime n‖ * ‖f n‖ * (1 / (n : ℝ))
      = ‖sieveFn keepPrime n‖ * ‖f n‖ * (1 / (n : ℝ)) * 1 := by ring
    _ ≤ ‖sieveFn keepPrime n‖ * ‖f n‖ * (1 / (n : ℝ)) *
          ‖(countPrimesIn P Q n : ℂ) + 1‖ :=
        mul_le_mul_of_nonneg_left hden hnum_nonneg
    _ ≤ (1 / (n : ℝ)) * ‖(countPrimesIn P Q n : ℂ) + 1‖ := by
        exact mul_le_mul_of_nonneg_right hnum_le (norm_nonneg _)

lemma halasz_scale_conditions {X' : ℝ} (hX'81 : 81 ≤ X') {n₁ : ℕ} (hn1 : 1 ≤ n₁)
    (hnN : (n₁ : ℝ) ≤ X' ^ ((3 : ℝ) / 4)) :
    3 ≤ X' / (n₁ : ℝ) ∧ X' / (n₁ : ℝ) ≤ X' ∧ X' ≤ (X' / (n₁ : ℝ)) ^ (4 : ℕ) := by
  have hnpos : (0 : ℝ) < (n₁ : ℝ) := by exact_mod_cast (show 0 < n₁ by omega)
  have hX'pos : 0 < X' := by linarith
  have hdiv_ge : X' ^ ((1 : ℝ) / 4) ≤ X' / (n₁ : ℝ) := by
    have h1 : X' / X' ^ ((3 : ℝ) / 4) ≤ X' / (n₁ : ℝ) :=
      div_le_div_of_nonneg_left hX'pos.le hnpos hnN
    have h2 : X' / X' ^ ((3 : ℝ) / 4) = X' ^ ((1 : ℝ) / 4) := by
      calc X' / X' ^ ((3 : ℝ) / 4) = X' ^ (1 : ℝ) / X' ^ ((3 : ℝ) / 4) := by
            rw [Real.rpow_one]
        _ = X' ^ ((1 : ℝ) - (3 : ℝ) / 4) := (Real.rpow_sub hX'pos 1 ((3 : ℝ) / 4)).symm
        _ = X' ^ ((1 : ℝ) / 4) := by norm_num
    rwa [h2] at h1
  have h3q : (3 : ℝ) ≤ X' ^ ((1 : ℝ) / 4) := by
    have h3eq : ((3 : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) = 3 := by
      rw [← Real.rpow_natCast (3 : ℝ) 4, ← Real.rpow_mul (by norm_num)]
      norm_num
    have h81 : ((3 : ℝ) ^ (4 : ℕ)) ≤ X' := by norm_num; linarith
    calc (3 : ℝ) = ((3 : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) := h3eq.symm
      _ ≤ X' ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) h81 (by positivity)
  have hYge3 : 3 ≤ X' / (n₁ : ℝ) := le_trans h3q hdiv_ge
  have hYleX : X' / (n₁ : ℝ) ≤ X' := by
    have : (1 : ℝ) ≤ (n₁ : ℝ) := by exact_mod_cast hn1
    exact div_le_self hX'pos.le this
  have hX'leY4 : X' ≤ (X' / (n₁ : ℝ)) ^ (4 : ℕ) := by
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hX'pos.le _) hdiv_ge 4
    have heq : (X' ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = X' := by
      rw [← Real.rpow_natCast]
      rw [← Real.rpow_mul hX'pos.le]
      norm_num
    rwa [heq] at hpow
  exact ⟨hYge3, hYleX, hX'leY4⟩

lemma rpow_one_sixteenth_le_self {X : ℝ} (hX : 1 ≤ X) :
    Real.log X ^ ((1 : ℝ) / 16) ≤ X := by
  have hlog_nonneg : 0 ≤ Real.log X := Real.log_nonneg hX
  have hlog_le : Real.log X ≤ X := by
    have h := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < X)
    linarith
  have hpow1 : Real.log X ^ ((1 : ℝ) / 16) ≤ X ^ ((1 : ℝ) / 16) :=
    Real.rpow_le_rpow hlog_nonneg hlog_le (by positivity)
  have hpow2 : X ^ ((1 : ℝ) / 16) ≤ X ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
  simpa [Real.rpow_one] using le_trans hpow1 hpow2

lemma T_ge_one {X : ℝ} (h : (4 : ℝ) ^ 16 ≤ Real.log X) :
    1 ≤ Real.log X ^ ((1 : ℝ) / 16) / 4 := by
  have hlogpos : 0 < Real.log X := by nlinarith [h]
  have h4eq : ((4 : ℝ) ^ (16 : ℕ)) ^ ((1 : ℝ) / 16) = 4 := by
    rw [← Real.rpow_natCast (4 : ℝ) 16, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hpow : (4 : ℝ) ≤ Real.log X ^ ((1 : ℝ) / 16) := by
    calc (4 : ℝ) = ((4 : ℝ) ^ (16 : ℕ)) ^ ((1 : ℝ) / 16) := h4eq.symm
      _ ≤ (Real.log X) ^ ((1 : ℝ) / 16) :=
          Real.rpow_le_rpow (by positivity) h (by positivity)
  linarith


theorem high_freq_ramare_halasz : HighFreqHalaszStatement := by
  unfold HighFreqHalaszStatement
  have hCH := complex_halasz_interval
  unfold ComplexHalaszIntervalStatement at hCH
  obtain ⟨C_H, hCH_pos, hHalasz⟩ := hCH
  have hSm := smooth_count
  unfold SmoothCountStatement at hSm
  obtain ⟨C_sm, hCsm_pos, hSmooth⟩ := hSm
  have hPr := prime_product_ratio
  unfold PrimeProductRatioStatement at hPr
  obtain ⟨C_prod, hCprod_pos, hProd⟩ := hPr
  obtain ⟨C_M, hCM_pos, hMert⟩ := Selberg.mertens_prime_reciprocal_interval
  let C : ℝ := max 4 (100 * C_H * C_prod + 1000 * C_sm * Real.exp 8 + 1000)
  have hC_ge4 : 4 ≤ C := le_max_left _ _
  have hC_dom : 100 * C_H * C_prod + 1000 * C_sm * Real.exp 8 + 1000 ≤ C :=
    le_max_right 4 _
  have hC_pos : 0 < C := by linarith
  refine ⟨C, hC_pos, fun ε hε => ?_⟩
  by_cases hεbig : (1 / 6 - 1 / (3 * Real.pi)) ≤ ε
  · refine ⟨4, by norm_num, ?_⟩
    intro f hf hf1 keepPrime X X' P Q t₁ t hX hroot hX'X hP2 hPQ hQX' ht1 ht htmin hbranch
    have hsqrt2 : (2 : ℝ) ≤ Real.sqrt X := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]
      norm_num
      linarith
    have hX'2 : 2 ≤ X' := le_trans hsqrt2 hroot
    have hsum_bound := norm_highFreqHalaszSum_le_four (P := P) (Q := Q) (t := t) hf1 keepPrime hX'2
    have hlogXpos : 0 < Real.log X := Real.log_pos (by linarith)
    have hlogX1 : (1 : ℝ) ≤ Real.log X := by
      have he1 : Real.exp 1 ≤ X := by
        have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
        linarith
      have := Real.log_le_log (Real.exp_pos 1) he1
      rwa [Real.log_exp] at this
    have hlogPpos : 0 < Real.log P := Real.log_pos (by linarith)
    have hlogQge : Real.log P ≤ Real.log Q := Real.log_le_log (by linarith) hPQ
    have hcexp_nonpos : (1 / 6 : ℝ) - 1 / (3 * Real.pi) - ε ≤ 0 := by linarith
    have hpow_le_one : Real.log X ^ ((1 / 6 : ℝ) - 1 / (3 * Real.pi) - ε) ≤ 1 := by
      have h := Real.rpow_le_rpow_of_exponent_le hlogX1 hcexp_nonpos
      rwa [Real.rpow_zero] at h
    have hden_pos : 0 < Real.log X ^ ((1 / 6 : ℝ) - 1 / (3 * Real.pi) - ε) * Real.log P :=
      mul_pos (Real.rpow_pos_of_pos hlogXpos _) hlogPpos
    have hden_le : Real.log X ^ ((1 / 6 : ℝ) - 1 / (3 * Real.pi) - ε) * Real.log P ≤
        Real.log P := by
      nlinarith only [hpow_le_one, hlogPpos, hlogPpos]
    have hfirst_ge1 : (1 : ℝ) ≤ Real.log Q /
        (Real.log X ^ ((1 / 6 : ℝ) - 1 / (3 * Real.pi) - ε) * Real.log P) := by
      rw [le_div_iff₀ hden_pos]
      linarith only [hden_le, hlogQge]
    have hsecond_nonneg : 0 ≤ Real.log X * Real.exp (-(Real.log X' / (3 * Real.log Q)) *
        Real.log (Real.log X' / Real.log Q)) := by positivity
    have hAB : (1 : ℝ) ≤ Real.log Q /
        (Real.log X ^ ((1 / 6 : ℝ) - 1 / (3 * Real.pi) - ε) * Real.log P) +
        Real.log X * Real.exp (-(Real.log X' / (3 * Real.log Q)) *
          Real.log (Real.log X' / Real.log Q)) := by linarith
    calc ‖highFreqHalaszSum f keepPrime P Q t X'‖ ≤ 4 := hsum_bound
      _ ≤ C := hC_ge4
      _ ≤ C * (Real.log Q /
            (Real.log X ^ ((1 / 6 : ℝ) - 1 / (3 * Real.pi) - ε) * Real.log P) +
            Real.log X * Real.exp (-(Real.log X' / (3 * Real.log Q)) *
              Real.log (Real.log X' / Real.log Q))) := by
          nlinarith only [hC_pos, hAB]
  · push_neg at hεbig
    set c0 : ℝ := (1 / 6 : ℝ) - 1 / (3 * Real.pi) with hc0_def
    set ε' : ℝ := min (ε / 8) (1 / 100) with hε'_def
    have hε'pos : 0 < ε' := by
      rw [hε'_def]
      exact lt_min (by linarith) (by norm_num)
    have hε'le8 : ε' ≤ ε / 8 := by rw [hε'_def]; exact min_le_left _ _
    have hε'le100 : ε' ≤ 1 / 100 := by rw [hε'_def]; exact min_le_right _ _
    set c : ℝ := c0 - ε with hc_def
    clear_value c0 ε' c
    have hc_pos : 0 < c := by rw [hc_def]; linarith
    have hc0_lt : c0 < 1 / 16 := by
      rw [hc0_def]
      have hpi_lt : Real.pi < 16 / 5 := by nlinarith only [Real.pi_lt_3141593]
      have hpi_pos : 0 < Real.pi := Real.pi_pos
      have hfrac : (5 : ℝ) / 48 < 1 / (3 * Real.pi) := by
        rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 3 * Real.pi)]
        have heq : (5 / 48 : ℝ) * (3 * Real.pi) = (5 / 16) * Real.pi := by ring
        rw [heq]
        nlinarith only [hpi_lt]
      linarith
    have hc_lt : c < 1 / 16 := by rw [hc_def]; linarith
    have hc0_gt : (1 : ℝ) / 18 < c0 := by
      rw [hc0_def]
      have hpi_gt : 3 < Real.pi := Real.pi_gt_three
      have hfrac : 1 / (3 * Real.pi) < 1 / 9 := by
        have hpos : 0 < 3 * Real.pi := by positivity
        rw [div_lt_iff₀ hpos]
        have heq : (1 / 9 : ℝ) * (3 * Real.pi) = Real.pi / 3 := by field_simp; ring
        rw [heq]
        linarith
      linarith
    have hc1_pos : 0 < c0 - 2 * ε' := by
      have h2 : 2 * ε' < 1 / 18 := by
        have h2a : 2 * ε' ≤ 2 * (1 / 100 : ℝ) := by linarith only [hε'le100]
        have h2b : 2 * (1 / 100 : ℝ) < 1 / 18 := by norm_num
        linarith only [h2a, h2b]
      linarith only [h2, hc0_gt]
    have hc1_gt_c : c < c0 - 2 * ε' := by rw [hc_def]; nlinarith only [hε'le8, hε]
    set d : ℝ := ε - 2 * ε' with hd_def
    clear_value d
    have hd_pos : 0 < d := by rw [hd_def]; nlinarith [hε'le8, hε]
    have hDval : c0 - 2 * ε' = c + d := by rw [hc_def, hd_def]; ring
    have hDistDef := distance_lower_bound ε' hε'pos
    unfold DistanceLowerBoundStatement at hDistDef
    obtain ⟨X_D, hXD_gt1, hDist⟩ := hDistDef
    set K1 : ℝ := 2 * Real.exp (c * Real.log 2) with hK1_def
    have hK1_nonneg : 0 ≤ K1 := by positivity
    obtain ⟨Y1, hY1_gt, hAbs1⟩ := exists_log_mul_rpow_le (d := d) hd_pos hK1_nonneg
    clear_value K1
    set K2 : ℝ := 4 * Real.exp (c * Real.log 2) with hK2_def
    have hK2_nonneg : 0 ≤ K2 := by positivity
    have h1mc_pos : 0 < 1 - c := by linarith
    obtain ⟨Y2, hY2_gt, hAbs2⟩ := exists_log_mul_rpow_le (d := 1 - c) h1mc_pos hK2_nonneg
    clear_value K2
    obtain ⟨Xb, hXb_gt, hLogPow⟩ := exists_log_pow_le_rpow (a := c) hc_pos
      (by norm_num : (0 : ℝ) < 1 / 8)
    set Xcomp : ℝ := (2 * Real.log 2 + 2 * C_M / Real.log 2) / ε' + Real.log 2 with hXcomp_def
    let Lreq : ℝ := max (max (Real.exp Xcomp)
      (max (Real.exp (2 * Y1)) (Real.exp (2 * Y2)))) ((4 : ℝ) ^ 16)
    let X_min : ℝ := max 6561 (max (Real.exp Lreq)
      (max Xb (max ((Real.exp 4) ^ 2) X_D)))
    have hXmin_gt1 : 1 < X_min := by
      have h1 : (1 : ℝ) < 6561 := by norm_num
      have h2 : 6561 ≤ X_min := le_max_left _ _
      linarith
    refine ⟨X_min, hXmin_gt1, ?_⟩
    intro f hf hf1 keepPrime X X' P Q t₁ t hX hroot hX'X hP2 hPQ hQX' ht1 ht htmin hT1branch
    have h6561X : 6561 ≤ X := le_trans (le_max_left _ _) hX
    have hExpLreq_le : Real.exp Lreq ≤ X := by
      have h1 : Real.exp Lreq ≤ max (Real.exp Lreq) (max Xb (max ((Real.exp 4)^2) X_D)) :=
        le_max_left _ _
      have h2 : max (Real.exp Lreq) (max Xb (max ((Real.exp 4)^2) X_D)) ≤ X_min :=
        le_max_right _ _
      exact le_trans (le_trans h1 h2) hX
    have hXb_le_X : Xb ≤ X := by
      have h1 : Xb ≤ max Xb (max ((Real.exp 4)^2) X_D) := le_max_left _ _
      have h2 : max Xb (max ((Real.exp 4)^2) X_D) ≤ X_min :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      exact le_trans (le_trans h1 h2) hX
    have hExp4_le_X : (Real.exp 4)^2 ≤ X := by
      have h1 : (Real.exp 4)^2 ≤ max ((Real.exp 4)^2) X_D := le_max_left _ _
      have h2 : max ((Real.exp 4)^2) X_D ≤ X_min :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
      exact le_trans (le_trans h1 h2) hX
    have hXD_le_X : X_D ≤ X := by
      have h1 : X_D ≤ max ((Real.exp 4)^2) X_D := le_max_right _ _
      have h2 : max ((Real.exp 4)^2) X_D ≤ X_min :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
      exact le_trans (le_trans h1 h2) hX
    have hlogX_ge_Lreq : Lreq ≤ Real.log X := by
      have h := Real.log_le_log (Real.exp_pos Lreq) hExpLreq_le
      rwa [Real.log_exp] at h
    have hlogX_ge_4poly : ((4 : ℝ) ^ 16) ≤ Real.log X :=
      le_trans (le_max_right _ _) hlogX_ge_Lreq
    have hX'81 : 81 ≤ X' := by
      have h81 : 81 ≤ Real.sqrt X := by
        rw [Real.le_sqrt (by norm_num) (by linarith)]
        norm_num
        linarith [h6561X]
      exact le_trans h81 hroot
    have hX'2 : 2 ≤ X' := by linarith
    have hX'pos : 0 < X' := by linarith
    have hXpos : 0 < X := by linarith
    have hlogXpos : 0 < Real.log X := Real.log_pos (by linarith)
    have hlogX'pos : 0 < Real.log X' := Real.log_pos (by linarith)
    have hlogX1 : (1 : ℝ) ≤ Real.log X := by
      have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ 16 := by norm_num
      linarith
    have hlogX'_ge_half : Real.log X / 2 ≤ Real.log X' := by
      have hsqrtpos : 0 < Real.sqrt X := Real.sqrt_pos.mpr hXpos
      have h := Real.log_le_log hsqrtpos hroot
      rw [Real.log_sqrt hXpos.le] at h
      linarith
    have hlogX'_ge4 : 4 ≤ Real.log X' := by
      have hexp4_le_sqrt : Real.exp 4 ≤ Real.sqrt X := by
        rw [Real.le_sqrt (Real.exp_pos 4).le (by linarith : (0 : ℝ) ≤ X)]
        exact hExp4_le_X
      have h := Real.log_le_log (Real.exp_pos 4) (le_trans hexp4_le_sqrt hroot)
      rwa [Real.log_exp] at h
    have hlog2_lt1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    have hlog2_le_half : Real.log 2 ≤ Real.log X / 2 := by
      have hX4 : (4 : ℝ) ≤ Real.log X := by
        have h4 : (4 : ℝ) ≤ (4 : ℝ) ^ 16 := by norm_num
        linarith
      have hlt : Real.log 2 ≤ 1 := le_of_lt hlog2_lt1
      linarith only [hX4, hlt]
    have hlogX_le_two : Real.log X ≤ 2 * Real.log X' := by linarith only [hlogX'_ge_half]
    have hExpXcomp_le : Real.exp Xcomp ≤ Lreq :=
      le_trans (le_max_left _ _) (le_max_left _ _)
    have hExpY1_le : Real.exp (2 * Y1) ≤ Lreq :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
    have hExpY2_le : Real.exp (2 * Y2) ≤ Lreq :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
    have hloglogX_ge_Xcomp : Xcomp ≤ Real.log (Real.log X) := by
      have h : Real.exp Xcomp ≤ Real.log X := le_trans hExpXcomp_le hlogX_ge_Lreq
      have := Real.log_le_log (Real.exp_pos Xcomp) h
      rwa [Real.log_exp] at this
    have hLogX_ge_2Y1 : 2 * Y1 ≤ Real.log X := by
      have h : Real.exp (2 * Y1) ≤ Real.log X := le_trans hExpY1_le hlogX_ge_Lreq
      have hge : 2 * Y1 ≤ Real.exp (2 * Y1) := by
        have := Real.add_one_le_exp (2 * Y1); linarith
      linarith only [h, hge]
    have hLogX_ge_2Y2 : 2 * Y2 ≤ Real.log X := by
      have h : Real.exp (2 * Y2) ≤ Real.log X := le_trans hExpY2_le hlogX_ge_Lreq
      have hge : 2 * Y2 ≤ Real.exp (2 * Y2) := by
        have := Real.add_one_le_exp (2 * Y2); linarith
      linarith only [h, hge]
    have hY1_le_logX' : Y1 ≤ Real.log X' := by linarith only [hLogX_ge_2Y1, hlogX'_ge_half]
    have hY2_le_logX' : Y2 ≤ Real.log X' := by linarith only [hLogX_ge_2Y2, hlogX'_ge_half]
    have hloglogX'_ge : Real.log (Real.log X) - Real.log 2 ≤ Real.log (Real.log X') := by
      have hrat_pos : 0 < Real.log X / Real.log X' := div_pos hlogXpos hlogX'pos
      have hrat_le : Real.log X / Real.log X' ≤ 2 := by
        rw [div_le_iff₀ hlogX'pos]
        linarith only [hlogX_le_two]
      have hlog_le := Real.log_le_log hrat_pos hrat_le
      have hdiv : Real.log (Real.log X / Real.log X') =
          Real.log (Real.log X) - Real.log (Real.log X') :=
        Real.log_div hlogXpos.ne' hlogX'pos.ne'
      linarith only [hlog_le, hdiv]
    have hloglogX'_ge_Xcomp :
        (2 * Real.log 2 + 2 * C_M / Real.log 2) / ε' ≤ Real.log (Real.log X') := by
      have h := hloglogX_ge_Xcomp
      rw [hXcomp_def] at h
      linarith
    clear_value Xcomp
    have hCMlog_le : 2 * C_M / Real.log X' ≤ 2 * C_M / Real.log 2 := by
      have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlog2_le : Real.log 2 ≤ Real.log X' := Real.log_le_log (by norm_num) hX'2
      rw [div_le_div_iff₀ hlogX'pos hlog2pos]
      have hCpos : 0 < C_M := hCM_pos
      nlinarith only [hlog2_le, hCpos]
    have htransfer_req : 2 * Real.log 2 + 2 * C_M / Real.log X' ≤
        ε' * Real.log (Real.log X') := by
      have h1 := mul_le_mul_of_nonneg_left hloglogX'_ge_Xcomp hε'pos.le
      have h2 : ε' * ((2 * Real.log 2 + 2 * C_M / Real.log 2) / ε') =
          2 * Real.log 2 + 2 * C_M / Real.log 2 := by
        field_simp [hε'pos.ne']; ring
      rw [h2] at h1
      linarith
    set T : ℝ := Real.log X ^ ((1 : ℝ) / 16) / 4 with hT_def
    have hTpos : 0 < T := by
      rw [hT_def]
      exact div_pos (Real.rpow_pos_of_pos hlogXpos _) (by norm_num)
    have hTge1 : 1 ≤ T := by
      rw [hT_def]; exact T_ge_one hlogX_ge_4poly
    set M1 : ℝ := (c0 - 2 * ε') * Real.log (Real.log X') with hM1_def
    have hM1_nonneg : 0 ≤ M1 := by
      rw [hM1_def]
      have hloglog_nonneg : 0 ≤ Real.log (Real.log X') := by
        exact Real.log_nonneg (by linarith)
      exact mul_nonneg (le_of_lt hc1_pos) hloglog_nonneg
    have hloglogX'_nonneg : 0 ≤ Real.log (Real.log X') := by
      exact Real.log_nonneg (by linarith)
    have hdistX' : ∀ u : ℝ, |u - t| ≤ 2 * T →
        M1 ≤ primeDist (fun n : ℕ => f n * sieveFn (keepPrimeOut P Q keepPrime) n) u X' := by
      intro u hu
      have huX : |u| ≤ X := by
        have h1 : |u| ≤ |u - t| + |t| := by
          have h := abs_add_le (u - t) t
          have heq : (u - t) + t = u := by ring
          rwa [heq] at h
        have h2T : 2 * T ≤ X / 2 := by
          have h2Teq : 2 * T = Real.log X ^ ((1 : ℝ) / 16) / 2 := by rw [hT_def]; ring
          rw [h2Teq]
          have hle := rpow_one_sixteenth_le_self (by linarith : (1 : ℝ) ≤ X)
          linarith
        linarith [hu, ht, h1, h2T]
      have hbranch_u : (1 / 8 : ℝ) * Real.log (Real.log X) ≤ primeDist f t₁ X ∨
          Real.log X ^ ((1 : ℝ) / 16) / 2 < |u - t₁| := by
        rcases hT1branch with h1 | h2
        · exact Or.inl h1
        · right
          have htri : |u - t₁| ≥ |t - t₁| - |u - t| := by
            have h := abs_add_le (t - u) (u - t₁)
            have heq : (t - u) + (u - t₁) = t - t₁ := by ring
            rw [heq] at h
            have hcomm : |t - u| = |u - t| := abs_sub_comm t u
            linarith
          have h2T : 2 * T = Real.log X ^ ((1 : ℝ) / 16) / 2 := by rw [hT_def]; ring
          linarith [htri, h2, hu, h2T]
      have hDistU := hDist f hf hf1 (keepPrimeOut P Q keepPrime) t₁ u X
        hXD_le_X ht1 huX htmin hbranch_u
      have hDistU' : (c0 - ε') * Real.log (Real.log X) ≤
          primeDist (fun n : ℕ => f n * sieveFn (keepPrimeOut P Q keepPrime) n) u X := by
        simpa [hc0_def] using hDistU
      have hg1 : ∀ n : ℕ, 1 ≤ n →
          ‖(fun n : ℕ => f n * sieveFn (keepPrimeOut P Q keepPrime) n) n‖ ≤ 1 :=
        mul_sieveFn_one_bounded hf1 (keepPrimeOut P Q keepPrime)
      have htr := primeDist_lower_transfer hMert hg1 u hX'2 hroot hX'X
      have hloglog_le : Real.log (Real.log X') ≤ Real.log (Real.log X) := by
        have hlog_le : Real.log X' ≤ Real.log X := Real.log_le_log hX'pos hX'X
        exact Real.log_le_log hlogX'pos hlog_le
      have hstep1 : (c0 - 2 * ε') * Real.log (Real.log X') ≤
          (c0 - ε') * Real.log (Real.log X) - 2 * (Real.log 2 + C_M / Real.log X') := by
        have h2 : (c0 - ε') * Real.log (Real.log X') ≤
            (c0 - ε') * Real.log (Real.log X) :=
          mul_le_mul_of_nonneg_left hloglog_le (by linarith only [hc1_pos, hε'pos])
        have h3 : 2 * (Real.log 2 + C_M / Real.log X') ≤ ε' * Real.log (Real.log X') := by
          have heq : 2 * (Real.log 2 + C_M / Real.log X') =
              2 * Real.log 2 + 2 * C_M / Real.log X' := by ring
          rw [heq]; exact htransfer_req
        have h1 : (c0 - 2 * ε') * Real.log (Real.log X') =
            (c0 - ε') * Real.log (Real.log X') - ε' * Real.log (Real.log X') := by ring
        rw [h1]
        linarith only [h2, h3]
      have hstep2 : (c0 - ε') * Real.log (Real.log X) - 2 * (Real.log 2 + C_M / Real.log X') ≤
          primeDist (fun n : ℕ => f n * sieveFn (keepPrimeOut P Q keepPrime) n) u X' := by
        calc (c0 - ε') * Real.log (Real.log X) - 2 * (Real.log 2 + C_M / Real.log X')
            ≤ primeDist (fun n : ℕ => f n * sieveFn (keepPrimeOut P Q keepPrime) n) u X -
                2 * (Real.log 2 + C_M / Real.log X') := by linarith only [hDistU']
          _ ≤ primeDist (fun n : ℕ => f n * sieveFn (keepPrimeOut P Q keepPrime) n) u X' := htr
      rw [hM1_def]
      exact le_trans hstep1 hstep2
    clear_value T M1
    have hTerm1 : (M1 + 1) * Real.exp (-M1) ≤ (Real.log X) ^ (-c) := by
      have hlog4_ge1 : (1 : ℝ) ≤ Real.log 4 := by
        have h4 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
        have h := Real.log_le_log (Real.exp_pos 1) h4
        simpa using h
      have hloglogX'_ge1 : 1 ≤ Real.log (Real.log X') :=
        le_trans hlog4_ge1 (Real.log_le_log (by norm_num : (0 : ℝ) < 4) hlogX'_ge4)
      have hM1le : M1 + 1 ≤ 2 * Real.log (Real.log X') := by
        have hc1lt1 : c0 - 2 * ε' ≤ 1 := by
          have h16 : (1 / 16 : ℝ) ≤ 1 := by norm_num
          nlinarith only [hc0_lt, hε'pos, h16]
        rw [hM1_def]
        nlinarith only [hc1lt1, hloglogX'_ge1, hc1_pos]
      have hloglogX_le : Real.log (Real.log X) ≤ Real.log (Real.log X') + Real.log 2 := by
        linarith [hloglogX'_ge]
      have hexp_le : c * Real.log (Real.log X) - M1 ≤
          c * Real.log 2 - d * Real.log (Real.log X') := by
        have hcpos := hc_pos
        have hd_eq : c0 - 2 * ε' = c + d := hDval
        rw [hM1_def, hd_eq]
        nlinarith only [hloglogX_le, hc_pos]
      have hprod_le : (M1 + 1) * Real.exp (c * Real.log (Real.log X) - M1) ≤
          2 * Real.log (Real.log X') *
            Real.exp (c * Real.log 2 - d * Real.log (Real.log X')) := by
        have h1 := Real.exp_le_exp.mpr hexp_le
        have h2 : 0 ≤ Real.exp (c * Real.log (Real.log X) - M1) := (Real.exp_pos _).le
        have h3 : 0 ≤ 2 * Real.log (Real.log X') := by linarith
        exact mul_le_mul hM1le h1 h2 h3
      have hK1_bound : 2 * Real.log (Real.log X') *
          Real.exp (c * Real.log 2 - d * Real.log (Real.log X')) ≤ 1 := by
        have hexp_split : Real.exp (c * Real.log 2 - d * Real.log (Real.log X')) =
            Real.exp (c * Real.log 2) * (Real.log X') ^ (-d) := by
          rw [sub_eq_add_neg, Real.exp_add]
          congr 1
          rw [Real.rpow_def_of_pos hlogX'pos]
          ring_nf
        rw [hexp_split]
        have heq : 2 * Real.log (Real.log X') *
            (Real.exp (c * Real.log 2) * (Real.log X') ^ (-d)) =
            K1 * Real.log (Real.log X') * (Real.log X') ^ (-d) := by
          rw [hK1_def]; ring
        rw [heq]
        have h := hAbs1 (Real.log X') hY1_le_logX'
        simpa [← hK1_def] using h
      have hpos_pow : 0 < (Real.log X) ^ c := Real.rpow_pos_of_pos hlogXpos c
      rw [show (Real.log X) ^ (-c) = 1 / (Real.log X) ^ c by
        rw [Real.rpow_neg hlogXpos.le, one_div]]
      rw [le_div_iff₀ hpos_pow]
      have hpow_eq : (Real.log X) ^ c = Real.exp (c * Real.log (Real.log X)) := by
        rw [Real.rpow_def_of_pos hlogXpos]
        congr 1; ring
      rw [hpow_eq]
      calc (M1 + 1) * Real.exp (-M1) * Real.exp (c * Real.log (Real.log X))
          = (M1 + 1) * Real.exp (c * Real.log (Real.log X) - M1) := by
              rw [mul_assoc, ← Real.exp_add]
              congr 2; ring
        _ ≤ 2 * Real.log (Real.log X') *
              Real.exp (c * Real.log 2 - d * Real.log (Real.log X')) := hprod_le
        _ ≤ 1 := hK1_bound
    have hTerm2 : 1 / T ≤ 4 * (Real.log X) ^ (-c) := by
      have hpowpos : 0 < Real.log X ^ ((1 : ℝ) / 16) := Real.rpow_pos_of_pos hlogXpos _
      have h1 : 1 / T = 4 / Real.log X ^ ((1 : ℝ) / 16) := by
        rw [hT_def]; field_simp
      rw [h1]
      rw [show (Real.log X) ^ (-c) = 1 / (Real.log X) ^ c by
        rw [Real.rpow_neg hlogXpos.le, one_div]]
      have hle : (Real.log X) ^ c ≤ Real.log X ^ ((1 : ℝ) / 16) :=
        Real.rpow_le_rpow_of_exponent_le hlogX1 hc_lt.le
      have hle' : 1 / Real.log X ^ ((1 : ℝ) / 16) ≤ 1 / (Real.log X) ^ c :=
        one_div_le_one_div_of_le (Real.rpow_pos_of_pos hlogXpos c) hle
      have h4 := mul_le_mul_of_nonneg_left hle' (by norm_num : (0 : ℝ) ≤ 4)
      calc 4 / Real.log X ^ ((1 : ℝ) / 16)
          = 4 * (1 / Real.log X ^ ((1 : ℝ) / 16)) := by ring
        _ ≤ 4 * (1 / (Real.log X) ^ c) := h4
    have hTerm3 : 4 * Real.log (Real.log X') / Real.log X' ≤ (Real.log X) ^ (-c) := by
      have hpos_pow : 0 < (Real.log X) ^ c := Real.rpow_pos_of_pos hlogXpos c
      rw [show (Real.log X) ^ (-c) = 1 / (Real.log X) ^ c by
        rw [Real.rpow_neg hlogXpos.le, one_div]]
      rw [le_div_iff₀ hpos_pow]
      have hlogX_le2 : Real.log X ≤ 2 * Real.log X' := by linarith
      have hpow_le : (Real.log X) ^ c ≤ (2 * Real.log X') ^ c :=
        Real.rpow_le_rpow hlogXpos.le hlogX_le2 hc_pos.le
      have h2pow : (2 * Real.log X') ^ c = Real.exp (c * Real.log 2) * (Real.log X') ^ c := by
        rw [Real.mul_rpow (by norm_num) hlogX'pos.le]
        congr 1
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        ring_nf
      have hrewrite : Real.log (Real.log X') / Real.log X' * (Real.log X') ^ c =
          Real.log (Real.log X') * (Real.log X') ^ (-(1 - c)) := by
        have h1 : (Real.log X') ^ c / Real.log X' = (Real.log X') ^ (-(1 - c)) := by
          have hsub := Real.rpow_sub hlogX'pos c 1
          rw [Real.rpow_one] at hsub
          rw [← hsub]
          congr 1; ring
        calc Real.log (Real.log X') / Real.log X' * (Real.log X') ^ c
            = Real.log (Real.log X') * ((Real.log X') ^ c / Real.log X') := by ring
          _ = Real.log (Real.log X') * (Real.log X') ^ (-(1 - c)) := by rw [h1]
      calc 4 * Real.log (Real.log X') / Real.log X' * (Real.log X) ^ c
          ≤ 4 * Real.log (Real.log X') / Real.log X' *
              (Real.exp (c * Real.log 2) * (Real.log X') ^ c) := by
              rw [h2pow] at hpow_le
              exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = K2 * (Real.log (Real.log X') / Real.log X' * (Real.log X') ^ c) := by
              rw [hK2_def]; ring
        _ = K2 * Real.log (Real.log X') * (Real.log X') ^ (-(1 - c)) := by
              rw [hrewrite]; ring
        _ ≤ 1 := by
              have h := hAbs2 (Real.log X') hY2_le_logX'
              simpa [← hK2_def] using h
    have hKunif_le : (M1 + 1) * Real.exp (-M1) + 1 / T +
        4 * Real.log (Real.log X') / Real.log X' ≤ 6 * (Real.log X) ^ (-c) := by
      linarith only [hTerm1, hTerm2, hTerm3]
    set N0 : ℕ := ⌊X' ^ ((3 : ℝ) / 4)⌋₊ with hN0_def
    set A : ℕ := ⌊X'⌋₊ with hA_def
    set B : ℕ := ⌊2 * X'⌋₊ with hB_def
    have hA1 : 1 ≤ A := by
      rw [hA_def]
      exact Nat.le_floor (by simpa using (show (1 : ℝ) ≤ X' by linarith))
    have hN0_le_real : (N0 : ℝ) ≤ X' ^ ((3 : ℝ) / 4) := by
      rw [hN0_def]; exact Nat.floor_le (Real.rpow_nonneg hX'pos.le _)
    have hN0_le_B : N0 ≤ B := by
      have hle : (N0 : ℝ) ≤ X' ^ ((3 : ℝ) / 4) := hN0_le_real
      have hleX : X' ^ ((3 : ℝ) / 4) ≤ X' := by
        calc X' ^ ((3 : ℝ) / 4) ≤ X' ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          _ = X' := Real.rpow_one X'
      have hBge : X' ≤ (B : ℝ) := by
        rw [hB_def]
        have hfloor : 2 * X' - 1 < (⌊2 * X'⌋₊ : ℝ) := Nat.sub_one_lt_floor (2 * X')
        linarith
      exact_mod_cast (le_trans hle (le_trans hleX hBge))
    clear_value N0 A B
    let Adm : ℕ × ℕ → Prop := fun pr =>
      inPrimeRange P Q pr.1 ∧ outPrimeRange P Q pr.2 ∧ A ≤ pr.1 * pr.2 ∧ pr.1 * pr.2 ≤ B
    have hHF_eq : highFreqHalaszSum f keepPrime P Q t X' =
        ∑ n ∈ Finset.Icc A B, halaszOuter f keepPrime P Q t n := by
      unfold highFreqHalaszSum halaszOuter halaszExp
      rw [hA_def, hB_def]
    have hsum_double : ∑ n ∈ Finset.Icc A B, halaszOuter f keepPrime P Q t n =
        ∑ n₁ ∈ Finset.Icc 1 B, ∑ n₂ ∈ Finset.Icc 1 B,
          if Adm (n₁, n₂) then halaszOuter f keepPrime P Q t (n₁ * n₂) else 0 := by
      rw [sum_Icc_eq_sum_admissible A B hA1 P Q (fun n => halaszOuter f keepPrime P Q t n)]
      rw [Finset.sum_filter, Finset.sum_product]
    have hnorm_sum : ‖highFreqHalaszSum f keepPrime P Q t X'‖ ≤
        ∑ n₁ ∈ Finset.Icc 1 B,
          ‖∑ n₂ ∈ Finset.Icc 1 B,
            if Adm (n₁, n₂) then halaszOuter f keepPrime P Q t (n₁ * n₂) else 0‖ := by
      rw [hHF_eq, hsum_double]
      exact norm_sum_le _ _
    have hinner_bound : ∀ n₁ ∈ Finset.Icc 1 B,
        ‖∑ n₂ ∈ Finset.Icc 1 B,
            if Adm (n₁, n₂) then halaszOuter f keepPrime P Q t (n₁ * n₂) else 0‖ ≤
          if inPrimeRange P Q n₁ then
            (1 / (n₁ : ℝ)) * (if n₁ ≤ N0 then
              C_H * (6 * (Real.log X) ^ (-c)) + 2 * (n₁ : ℝ) / X' else 8)
          else 0 := by
      intro n₁ hn1B
      have hn1_1 : 1 ≤ n₁ := (Finset.mem_Icc.mp hn1B).1
      by_cases hin : inPrimeRange P Q n₁
      · rw [if_pos hin]
        have hfactor : ∀ n₂ ∈ Finset.Icc 1 B,
            (if Adm (n₁, n₂) then halaszOuter f keepPrime P Q t (n₁ * n₂) else 0) =
            halaszOuter f keepPrime P Q t n₁ *
              (if Adm (n₁, n₂) then halaszInner f keepPrime P Q t n₂ else 0) := by
          intro n₂ hn2
          have hn2_1 : 1 ≤ n₂ := (Finset.mem_Icc.mp hn2).1
          by_cases hAdm : Adm (n₁, n₂)
          · rw [if_pos hAdm, if_pos hAdm]
            exact (halaszOuter_mul_halaszInner hf keepPrime t hn1_1 hn2_1 hAdm.1 hAdm.2.1).symm
          · rw [if_neg hAdm, if_neg hAdm, mul_zero]
        have hinner_eq : ∑ n₂ ∈ Finset.Icc 1 B,
              (if Adm (n₁, n₂) then halaszOuter f keepPrime P Q t (n₁ * n₂) else 0) =
            halaszOuter f keepPrime P Q t n₁ *
              ∑ n₂ ∈ Finset.Icc 1 B,
                (if Adm (n₁, n₂) then halaszInner f keepPrime P Q t n₂ else 0) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl hfactor
        rw [hinner_eq, norm_mul]
        have houter_le : ‖halaszOuter f keepPrime P Q t n₁‖ ≤ 1 / (n₁ : ℝ) :=
          norm_halaszOuter_le hf1 keepPrime hn1_1
        have hinner_sum_le : ‖∑ n₂ ∈ Finset.Icc 1 B,
              (if Adm (n₁, n₂) then halaszInner f keepPrime P Q t n₂ else 0)‖ ≤
            if n₁ ≤ N0 then C_H * (6 * (Real.log X) ^ (-c)) + 2 * (n₁ : ℝ) / X' else 8 := by
          by_cases hnN : n₁ ≤ N0
          · rw [if_pos hnN]
            have hAdm_iff : ∀ n₂ ∈ Finset.Icc 1 B,
                (if Adm (n₁, n₂) then halaszInner f keepPrime P Q t n₂ else 0) =
                (if A ≤ n₁ * n₂ ∧ n₁ * n₂ ≤ B then halaszInner f keepPrime P Q t n₂ else 0) := by
              intro n₂ hn2
              have hn2_1 : 1 ≤ n₂ := (Finset.mem_Icc.mp hn2).1
              by_cases hnum : A ≤ n₁ * n₂ ∧ n₁ * n₂ ≤ B
              · by_cases hout : outPrimeRange P Q n₂
                · have hAdm : Adm (n₁, n₂) := ⟨hin, hout, hnum⟩
                  rw [if_pos hAdm, if_pos hnum]
                · have hsin : sieveFn (keepPrimeOut P Q keepPrime) n₂ = 0 := by
                    rw [sieveFn_keepPrimeOut_eq (P := P) (Q := Q) keepPrime hn2_1, if_neg hout]
                  have hinner0 : halaszInner f keepPrime P Q t n₂ = 0 := by
                    unfold halaszInner; rw [hsin]; ring
                  have hnotAdm : ¬ Adm (n₁, n₂) := by
                    rintro ⟨_, hout', _⟩; exact hout hout'
                  rw [if_neg hnotAdm, if_pos hnum, hinner0]
              · have hnotAdm : ¬ Adm (n₁, n₂) := by
                  rintro ⟨_, _, hA', hB'⟩; exact hnum ⟨hA', hB'⟩
                rw [if_neg hnotAdm, if_neg hnum]
            have hsum_eq : ∑ n₂ ∈ Finset.Icc 1 B,
                (if Adm (n₁, n₂) then halaszInner f keepPrime P Q t n₂ else 0) =
                ∑ n₂ ∈ Finset.Icc 1 B,
                  (if A ≤ n₁ * n₂ ∧ n₁ * n₂ ≤ B then halaszInner f keepPrime P Q t n₂ else 0) :=
              Finset.sum_congr rfl hAdm_iff
            rw [hsum_eq]
            have hn1_le_cast : (n₁ : ℝ) ≤ X' ^ ((3 : ℝ) / 4) := by
              have : (n₁ : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast hnN
              exact le_trans this hN0_le_real
            have hsc := halasz_scale_conditions hX'81 hn1_1 hn1_le_cast
            have h3Y : 3 ≤ X' / (n₁ : ℝ) := hsc.1
            have hYle : X' / (n₁ : ℝ) ≤ X' := hsc.2.1
            have hY4 : X' ≤ (X' / (n₁ : ℝ)) ^ (4 : ℕ) := hsc.2.2
            have hcond := conditional_sum_norm_le (A := A) (B := B) (X' := X')
              (Y := X' / (n₁ : ℝ)) (k := n₁) (inner := halaszInner f keepPrime P Q t)
              hA_def hB_def rfl hn1_1 hX'2 (by linarith)
              (fun n hn => norm_halaszInner_le hf1 keepPrime hn)
            have hfull := halasz_inner_bound (C_H := C_H) hHalasz hf hf1 keepPrime
              h3Y hYle hY4 hTge1 hM1_nonneg hdistX'
            have hlogY_ge : Real.log X' / 4 ≤ Real.log (X' / (n₁ : ℝ)) := by
              have hposn : 0 < (n₁ : ℝ) := by exact_mod_cast (show 0 < n₁ by omega)
              have hn_le_pow : (n₁ : ℝ) ≤ X' ^ ((3 : ℝ) / 4) := hn1_le_cast
              have hlog_n_le : Real.log (n₁ : ℝ) ≤ (3 / 4 : ℝ) * Real.log X' := by
                have h := Real.log_le_log hposn hn_le_pow
                rwa [Real.log_rpow hX'pos] at h
              have hlogY_eq : Real.log (X' / (n₁ : ℝ)) = Real.log X' - Real.log (n₁ : ℝ) := by
                rw [Real.log_div hX'pos.ne' hposn.ne']
              rw [hlogY_eq]; linarith
            have hlogY_pos : 0 < Real.log (X' / (n₁ : ℝ)) := by linarith
            have hquot_le : Real.log (Real.log X') / Real.log (X' / (n₁ : ℝ)) ≤
                4 * Real.log (Real.log X') / Real.log X' := by
              have h1 : 1 / Real.log (X' / (n₁ : ℝ)) ≤ 4 / Real.log X' := by
                have := one_div_le_one_div_of_le (by linarith : 0 < Real.log X' / 4) hlogY_ge
                have h4 : 1 / (Real.log X' / 4) = 4 / Real.log X' := by field_simp
                linarith
              calc Real.log (Real.log X') / Real.log (X' / (n₁ : ℝ))
                  = Real.log (Real.log X') * (1 / Real.log (X' / (n₁ : ℝ))) := by ring
                _ ≤ Real.log (Real.log X') * (4 / Real.log X') :=
                    mul_le_mul_of_nonneg_left h1 hloglogX'_nonneg
                _ = 4 * Real.log (Real.log X') / Real.log X' := by ring
            have hfullK : ‖∑ n ∈ Finset.Icc ⌊X' / (n₁ : ℝ)⌋₊ ⌊2 * (X' / (n₁ : ℝ))⌋₊,
                halaszInner f keepPrime P Q t n‖ ≤ C_H * (6 * (Real.log X) ^ (-c)) := by
              calc ‖∑ n ∈ Finset.Icc ⌊X' / (n₁ : ℝ)⌋₊ ⌊2 * (X' / (n₁ : ℝ))⌋₊,
                    halaszInner f keepPrime P Q t n‖
                  ≤ C_H * ((M1 + 1) * Real.exp (-M1) + 1 / T +
                      Real.log (Real.log X') / Real.log (X' / (n₁ : ℝ))) := hfull
                _ ≤ C_H * (6 * (Real.log X) ^ (-c)) := by
                    apply mul_le_mul_of_nonneg_left _ hCH_pos.le
                    have := hKunif_le
                    linarith
            calc ‖∑ n₂ ∈ Finset.Icc 1 B,
                    (if A ≤ n₁ * n₂ ∧ n₁ * n₂ ≤ B then halaszInner f keepPrime P Q t n₂ else 0)‖
                ≤ ‖∑ n ∈ Finset.Icc ⌊X' / (n₁ : ℝ)⌋₊ ⌊2 * (X' / (n₁ : ℝ))⌋₊,
                      halaszInner f keepPrime P Q t n‖ + 2 * (n₁ : ℝ) / X' := hcond
              _ ≤ C_H * (6 * (Real.log X) ^ (-c)) + 2 * (n₁ : ℝ) / X' := by
                    linarith [hfullK]
          · rw [if_neg hnN]
            have hsum_eq : ∑ n₂ ∈ Finset.Icc 1 B,
                (if Adm (n₁, n₂) then halaszInner f keepPrime P Q t n₂ else 0) =
                ∑ n₂ ∈ Finset.Icc 1 B,
                  (if A ≤ n₁ * n₂ ∧ n₁ * n₂ ≤ B then halaszInner f keepPrime P Q t n₂ else 0) := by
              refine Finset.sum_congr rfl fun n₂ hn2 => ?_
              have hn2_1 : 1 ≤ n₂ := (Finset.mem_Icc.mp hn2).1
              by_cases hnum : A ≤ n₁ * n₂ ∧ n₁ * n₂ ≤ B
              · by_cases hout : outPrimeRange P Q n₂
                · have hAdm : Adm (n₁, n₂) := ⟨hin, hout, hnum⟩
                  rw [if_pos hAdm, if_pos hnum]
                · have hsin : sieveFn (keepPrimeOut P Q keepPrime) n₂ = 0 := by
                    rw [sieveFn_keepPrimeOut_eq (P := P) (Q := Q) keepPrime hn2_1, if_neg hout]
                  have hinner0 : halaszInner f keepPrime P Q t n₂ = 0 := by
                    unfold halaszInner; rw [hsin]; ring
                  have hnotAdm : ¬ Adm (n₁, n₂) := by
                    rintro ⟨_, hout', _⟩; exact hout hout'
                  rw [if_neg hnotAdm, if_pos hnum, hinner0]
              · have hnotAdm : ¬ Adm (n₁, n₂) := by
                  rintro ⟨_, _, hA', hB'⟩; exact hnum ⟨hA', hB'⟩
                rw [if_neg hnotAdm, if_neg hnum]
            rw [hsum_eq]
            refine le_trans ?_ (conditional_harmonic_le_eight (A := A) (B := B) (X' := X')
              (Y := X' / (n₁ : ℝ)) (k := n₁) hA_def hB_def rfl hn1_1 hX'2)
            refine le_trans (norm_sum_le _ _) ?_
            refine Finset.sum_le_sum fun n₂ hn2 => ?_
            by_cases hnum : A ≤ n₁ * n₂ ∧ n₁ * n₂ ≤ B
            · rw [if_pos hnum, if_pos hnum]
              exact norm_halaszInner_le hf1 keepPrime (Finset.mem_Icc.mp hn2).1
            · rw [if_neg hnum, if_neg hnum, norm_zero]
        exact mul_le_mul houter_le hinner_sum_le (norm_nonneg _) (by positivity)
      · rw [if_neg hin]
        have hzero : ∑ n₂ ∈ Finset.Icc 1 B,
            (if Adm (n₁, n₂) then halaszOuter f keepPrime P Q t (n₁ * n₂) else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro n₂ hn2
          have hnotAdm : ¬ Adm (n₁, n₂) := fun h => hin h.1
          rw [if_neg hnotAdm]
        rw [hzero, norm_zero]
    -- Sum over n₁: split by n₁ ≤ N0
    have hsum_bounds : ∑ n₁ ∈ Finset.Icc 1 B,
        ‖∑ n₂ ∈ Finset.Icc 1 B,
          if Adm (n₁, n₂) then halaszOuter f keepPrime P Q t (n₁ * n₂) else 0‖ ≤
        C_H * (6 * (Real.log X) ^ (-c)) * (C_prod * (Real.log Q / Real.log P)) +
          2 * (N0 : ℝ) / X' +
          8 * (C_sm * (16 / (3 * Real.log X') + 3 * Real.exp 8 * Real.log X' *
            Real.exp (-(1 / 3 : ℝ) * (Real.log X' / Real.log Q) *
              Real.log (Real.log X' / Real.log Q))) + (4 / 3) / Real.log X') := by
      let F : ℕ → ℝ := fun n₁ =>
        ‖∑ n₂ ∈ Finset.Icc 1 B,
          if Adm (n₁, n₂) then halaszOuter f keepPrime P Q t (n₁ * n₂) else 0‖
      have hF_nonneg : ∀ n₁, 0 ≤ F n₁ := fun _ => norm_nonneg _
      have hstepA : ∑ n₁ ∈ Finset.Icc 1 B, F n₁ =
          ∑ n₁ ∈ (Finset.Icc 1 B).filter (fun n₁ => inPrimeRange P Q n₁), F n₁ := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro n₁ hn1
        by_cases hin : inPrimeRange P Q n₁
        · rw [if_pos hin]
        · rw [if_neg hin]
          have hzero : ∑ n₂ ∈ Finset.Icc 1 B,
              (if Adm (n₁, n₂) then halaszOuter f keepPrime P Q t (n₁ * n₂) else 0) = 0 := by
            apply Finset.sum_eq_zero
            intro n₂ hn2
            have hnotAdm : ¬ Adm (n₁, n₂) := fun h => hin h.1
            rw [if_neg hnotAdm]
          dsimp [F]
          simp [hzero]
      rw [hstepA]
      set Sall : Finset ℕ := (Finset.Icc 1 B).filter (fun n₁ => inPrimeRange P Q n₁) with hSall_def
      set SA : Finset ℕ := Sall.filter (fun n₁ => n₁ ≤ N0) with hSA_def
      set SB : Finset ℕ := Sall.filter (fun n₁ => ¬ n₁ ≤ N0) with hSB_def
      have hsplit : ∑ n₁ ∈ Sall, F n₁ = ∑ n₁ ∈ SA, F n₁ + ∑ n₁ ∈ SB, F n₁ := by
        dsimp [SA, SB]
        exact (Finset.sum_filter_add_sum_filter_not Sall (fun n₁ => n₁ ≤ N0) F).symm
      rw [hsplit]
      have hA_bound : ∑ n₁ ∈ SA, F n₁ ≤
          C_H * (6 * (Real.log X) ^ (-c)) * (C_prod * (Real.log Q / Real.log P)) +
            2 * (N0 : ℝ) / X' := by
        have hterm : ∀ n₁ ∈ SA, F n₁ ≤
            (1 / (n₁ : ℝ)) * (C_H * (6 * (Real.log X) ^ (-c))) + 2 / X' := by
          intro n₁ hn1
          have hn1B : n₁ ∈ Finset.Icc 1 B := by
            have := (Finset.mem_filter.mp hn1).1
            exact (Finset.mem_filter.mp this).1
          have hn1in : inPrimeRange P Q n₁ := by
            have := (Finset.mem_filter.mp hn1).1
            exact (Finset.mem_filter.mp this).2
          have hn1le : n₁ ≤ N0 := (Finset.mem_filter.mp hn1).2
          have hb := hinner_bound n₁ hn1B
          rw [if_pos hn1in, if_pos hn1le] at hb
          calc F n₁ ≤ (1 / (n₁ : ℝ)) *
                (C_H * (6 * (Real.log X) ^ (-c)) + 2 * (n₁ : ℝ) / X') := hb
            _ = (1 / (n₁ : ℝ)) * (C_H * (6 * (Real.log X) ^ (-c))) + 2 / X' := by
                have hn1ne : (n₁ : ℝ) ≠ 0 := by
                  have hn1ge : 1 ≤ n₁ :=
                    (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn1).1).1).1
                  exact_mod_cast (show n₁ ≠ 0 by omega)
                field_simp [hn1ne]
        calc ∑ n₁ ∈ SA, F n₁
            ≤ ∑ n₁ ∈ SA,
                ((1 / (n₁ : ℝ)) * (C_H * (6 * (Real.log X) ^ (-c))) + 2 / X') :=
                Finset.sum_le_sum hterm
          _ = (C_H * (6 * (Real.log X) ^ (-c))) * ∑ n₁ ∈ SA, (1 / (n₁ : ℝ)) +
                2 * (SA.card : ℝ) / X' := by
              rw [Finset.sum_add_distrib]
              have hsum1 : ∑ n₁ ∈ SA,
                  (1 / (n₁ : ℝ)) * (C_H * (6 * (Real.log X) ^ (-c))) =
                  (C_H * (6 * (Real.log X) ^ (-c))) * ∑ n₁ ∈ SA, (1 / (n₁ : ℝ)) := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun n _ => by ring
              have hsum2 : ∑ _n₁ ∈ SA, (2 / X') = 2 * (SA.card : ℝ) / X' := by
                rw [Finset.sum_const, nsmul_eq_mul]
                ring
              rw [hsum1, hsum2]
          _ ≤ (C_H * (6 * (Real.log X) ^ (-c))) * primeProduct P Q +
                2 * (N0 : ℝ) / X' := by
              have hcard_le : (SA.card : ℝ) ≤ (N0 : ℝ) := by
                have hsub : SA ⊆ Finset.Icc 1 N0 := by
                  intro n hn
                  have hnS : n ∈ Sall := (Finset.mem_filter.mp hn).1
                  have hnN : n ≤ N0 := (Finset.mem_filter.mp hn).2
                  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hnS).1).1
                  exact Finset.mem_Icc.mpr ⟨hn1, hnN⟩
                have hcard := Finset.card_le_card hsub
                rw [Nat.card_Icc] at hcard
                have : SA.card ≤ N0 := by simpa using hcard
                exact_mod_cast this
              have hSA_eq : ∑ n₁ ∈ SA, (1 / (n₁ : ℝ)) ≤ primeProduct P Q := by
                have hsub : SA ⊆ (Finset.Icc 1 N0).filter (fun n => inPrimeRange P Q n) := by
                  intro n hn
                  have hnS : n ∈ Sall := (Finset.mem_filter.mp hn).1
                  have hnN : n ≤ N0 := (Finset.mem_filter.mp hn).2
                  rw [Finset.mem_filter]
                  refine ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hnS).1).1, hnN⟩, ?_⟩
                  exact (Finset.mem_filter.mp hnS).2
                have hsup : (Finset.Icc 1 N0).filter (fun n => inPrimeRange P Q n) ⊆ SA := by
                  intro n hn
                  rw [Finset.mem_filter] at hn
                  rw [Finset.mem_Icc] at hn
                  have hnB : n ∈ Finset.Icc 1 B :=
                    Finset.mem_Icc.mpr ⟨hn.1.1, le_trans hn.1.2 hN0_le_B⟩
                  rw [hSA_def]
                  exact Finset.mem_filter.mpr
                    ⟨Finset.mem_filter.mpr ⟨hnB, hn.2⟩, hn.1.2⟩
                have heq : SA = (Finset.Icc 1 N0).filter (fun n => inPrimeRange P Q n) :=
                  Finset.Subset.antisymm hsub hsup
                rw [heq]
                exact sum_inRange_one_div_le_primeProduct hP2 hPQ N0
              have hcoef_nonneg : 0 ≤ C_H * (6 * (Real.log X) ^ (-c)) := by positivity
              have hmain := mul_le_mul_of_nonneg_left hSA_eq hcoef_nonneg
              have h2 : 2 * (SA.card : ℝ) / X' ≤ 2 * (N0 : ℝ) / X' := by gcongr
              linarith only [hmain, h2]
          _ ≤ (C_H * (6 * (Real.log X) ^ (-c))) * (C_prod * (Real.log Q / Real.log P)) +
                2 * (N0 : ℝ) / X' := by
              have h1 : primeProduct P Q ≤ C_prod * (Real.log Q / Real.log P) := by
                have h0 := hProd P Q hP2 hPQ
                simpa [mul_div_assoc] using h0
              have hcoef_nonneg : 0 ≤ C_H * (6 * (Real.log X) ^ (-c)) := by positivity
              have h2 := mul_le_mul_of_nonneg_left h1 hcoef_nonneg
              exact add_le_add_right h2 _
      have hB_bound : ∑ n₁ ∈ SB, F n₁ ≤
          8 * (C_sm * (16 / (3 * Real.log X') + 3 * Real.exp 8 * Real.log X' *
            Real.exp (-(1 / 3 : ℝ) * (Real.log X' / Real.log Q) *
              Real.log (Real.log X' / Real.log Q))) + (4 / 3) / Real.log X') := by
        have hterm : ∀ n₁ ∈ SB, F n₁ ≤ 8 * (1 / (n₁ : ℝ)) := by
          intro n₁ hn1
          have hn1B : n₁ ∈ Finset.Icc 1 B := by
            have := (Finset.mem_filter.mp hn1).1
            exact (Finset.mem_filter.mp this).1
          have hn1in : inPrimeRange P Q n₁ := by
            have := (Finset.mem_filter.mp hn1).1
            exact (Finset.mem_filter.mp this).2
          have hn1gt : ¬ n₁ ≤ N0 := (Finset.mem_filter.mp hn1).2
          have hb := hinner_bound n₁ hn1B
          rw [if_pos hn1in, if_neg hn1gt] at hb
          calc F n₁ ≤ (1 / (n₁ : ℝ)) * 8 := hb
            _ = 8 * (1 / (n₁ : ℝ)) := by ring
        calc ∑ n₁ ∈ SB, F n₁ ≤ ∑ n₁ ∈ SB, 8 * (1 / (n₁ : ℝ)) := Finset.sum_le_sum hterm
          _ = 8 * ∑ n₁ ∈ SB, (1 / (n₁ : ℝ)) := by rw [Finset.mul_sum]
          _ ≤ 8 * ∑ n ∈ (Finset.Ioc N0 B).filter (fun n => inPrimeRange P Q n), (1 / (n : ℝ)) := by
              apply mul_le_mul_of_nonneg_left _ (by norm_num)
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
              · intro n hn
                have hnS : n ∈ Sall := (Finset.mem_filter.mp hn).1
                have hnNgt : ¬ n ≤ N0 := (Finset.mem_filter.mp hn).2
                have hnIcc := (Finset.mem_Icc.mp (Finset.mem_filter.mp hnS).1)
                have hnB : n ≤ B := hnIcc.2
                have hn1 : 1 ≤ n := hnIcc.1
                have hngt : N0 < n := by omega
                rw [Finset.mem_filter, Finset.mem_Ioc]
                exact ⟨⟨hngt, hnB⟩, (Finset.mem_filter.mp hnS).2⟩
              · intro n hn _
                positivity
          _ ≤ 8 * (C_sm * (16 / (3 * Real.log X') + 3 * Real.exp 8 * Real.log X' *
                Real.exp (-(1 / 3 : ℝ) * (Real.log X' / Real.log Q) *
                  Real.log (Real.log X' / Real.log Q))) + (4 / 3) / Real.log X') := by
              apply mul_le_mul_of_nonneg_left _ (by norm_num)
              rw [hN0_def]
              exact outer_smooth_bound hCsm_pos.le hSmooth hP2 hPQ hQX' hX'2 hB_def
                (le_trans (by norm_num : (4 : ℝ) ≤ 81) hX'81) hlogX'_ge4
      linarith only [hA_bound, hB_bound]
    clear hHalasz hSmooth hProd hMert hf hf1 hT1branch hDist hdistX'
    -- Final absorption into the target RHS
    set Aterm : ℝ := Real.log Q /
      (Real.log X ^ ((1 / 6 : ℝ) - 1 / (3 * Real.pi) - ε) * Real.log P) with hAterm_def
    set Eterm : ℝ := Real.exp (-(1 / 3 : ℝ) * (Real.log X' / Real.log Q) *
      Real.log (Real.log X' / Real.log Q)) with hEterm_def
    set Bterm : ℝ := Real.log X * Eterm with hBterm_def
    have hlogQpos : 0 < Real.log Q := Real.log_pos (by linarith)
    have hlogPpos : 0 < Real.log P := Real.log_pos (by linarith)
    have hlogQge : Real.log P ≤ Real.log Q := Real.log_le_log (by linarith) hPQ
    have hAterm_eq : Aterm =
        (Real.log Q / Real.log P) * (Real.log X) ^ (-c) := by
      rw [hAterm_def]
      have hceq : ((1 / 6 : ℝ) - 1 / (3 * Real.pi)) - ε = c := by
        rw [hc_def, hc0_def]
      rw [hceq]
      have hpowne : (Real.log X) ^ c ≠ 0 := (Real.rpow_pos_of_pos hlogXpos c).ne'
      have hneg : (Real.log X) ^ (-c) = 1 / (Real.log X) ^ c := by
        rw [Real.rpow_neg hlogXpos.le]
        exact (one_div _).symm
      rw [hneg]
      field_simp [hlogPpos.ne', hpowne] <;> try ring <;> simp
    have hAterm_def' : Aterm = Real.log Q / (Real.log X ^ c * Real.log P) := by
      rw [hAterm_def]
      have hceq' : ((1 / 6 : ℝ) - 1 / (3 * Real.pi)) - ε = c := by
        rw [hc_def, hc0_def]
      rw [hceq']
    have hAterm_nonneg : 0 ≤ Aterm := by
      rw [hAterm_eq]; positivity
    have hBterm_nonneg : 0 ≤ Bterm := by
      rw [hBterm_def, hEterm_def]; positivity
    have hratio_ge_one : (1 : ℝ) ≤ Real.log Q / Real.log P :=
      (one_le_div hlogPpos).mpr hlogQge
    have hlogXpow_ge_inv : (Real.log X) ^ (-c) ≤ Aterm := by
      rw [hAterm_eq]
      have := mul_le_mul_of_nonneg_right hratio_ge_one (Real.rpow_nonneg hlogXpos.le (-c))
      simpa using this
    have hBterm_exp : Real.log X' * Eterm ≤ Bterm := by
      rw [hBterm_def]
      have hlogX'_le : Real.log X' ≤ Real.log X := Real.log_le_log hX'pos hX'X
      exact mul_le_mul_of_nonneg_right hlogX'_le (Real.exp_pos _).le
    have hEgoal : Real.exp (-(Real.log X' / (3 * Real.log Q)) *
          Real.log (Real.log X' / Real.log Q)) = Eterm := by
      rw [hEterm_def]
      congr 1
      ring
    clear_value Aterm Eterm Bterm
    -- boundary term
    have hBoundary : 2 * (N0 : ℝ) / X' ≤ 2 * Aterm := by
      have hdiv_le : (N0 : ℝ) / X' ≤ X' ^ (-(1 : ℝ) / 4) := by
        have h1 : (N0 : ℝ) / X' ≤ X' ^ ((3 : ℝ) / 4) / X' :=
          div_le_div_of_nonneg_right hN0_le_real hX'pos.le
        have heq : X' ^ ((3 : ℝ) / 4) / X' = X' ^ (-(1 : ℝ) / 4) := by
          have hsub := Real.rpow_sub hX'pos ((3 : ℝ) / 4) (1 : ℝ)
          rw [Real.rpow_one] at hsub
          rw [← hsub]
          congr 1; norm_num
        rwa [heq] at h1
      have hXpow_ge : X ^ ((1 : ℝ) / 8) ≤ X' ^ ((1 : ℝ) / 4) := by
        calc X ^ ((1 : ℝ) / 8) = (X ^ ((1 : ℝ) / 2)) ^ ((1 : ℝ) / 4) := by
              rw [← Real.rpow_mul hXpos.le]
              norm_num
          _ = (Real.sqrt X) ^ ((1 : ℝ) / 4) := by rw [Real.sqrt_eq_rpow]
          _ ≤ X' ^ ((1 : ℝ) / 4) :=
              Real.rpow_le_rpow (Real.sqrt_nonneg X) hroot (by positivity)
      have hneg_le : X' ^ (-(1 : ℝ) / 4) ≤ X ^ (-(1 : ℝ) / 8) := by
        have hx1 : X' ^ (-(1 : ℝ) / 4) = 1 / X' ^ ((1 : ℝ) / 4) := by
          rw [show (-(1 : ℝ) / 4) = -((1 : ℝ) / 4) by ring, Real.rpow_neg hX'pos.le]
          exact (one_div _).symm
        have hx2 : X ^ (-(1 : ℝ) / 8) = 1 / X ^ ((1 : ℝ) / 8) := by
          rw [show (-(1 : ℝ) / 8) = -((1 : ℝ) / 8) by ring, Real.rpow_neg hXpos.le]
          exact (one_div _).symm
        rw [hx1, hx2]
        exact one_div_le_one_div_of_le (by positivity) hXpow_ge
      have hlogpow_le := hLogPow X hXb_le_X
      have hinv_le : X ^ (-(1 : ℝ) / 8) ≤ (Real.log X) ^ (-c) := by
        have hx2 : X ^ (-(1 : ℝ) / 8) = 1 / X ^ ((1 : ℝ) / 8) := by
          rw [show (-(1 : ℝ) / 8) = -((1 : ℝ) / 8) by ring, Real.rpow_neg hXpos.le]
          exact (one_div _).symm
        have hx3 : (Real.log X) ^ (-c) = 1 / (Real.log X) ^ c := by
          rw [Real.rpow_neg hlogXpos.le]
          exact (one_div _).symm
        rw [hx2, hx3]
        exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hlogXpos c) hlogpow_le
      have hle : X' ^ (-(1 : ℝ) / 4) ≤ Aterm :=
        le_trans (le_trans hneg_le hinv_le) hlogXpow_ge_inv
      have h2a := mul_le_mul_of_nonneg_left hdiv_le (by norm_num : (0:ℝ) ≤ 2)
      have h2b := mul_le_mul_of_nonneg_left hle (by norm_num : (0:ℝ) ≤ 2)
      calc 2 * (N0 : ℝ) / X' = 2 * ((N0 : ℝ) / X') := by ring
        _ ≤ 2 * X' ^ (-(1 : ℝ) / 4) := h2a
        _ ≤ 2 * Aterm := h2b
    -- region A main piece
    have hRegA_le : C_H * (6 * (Real.log X) ^ (-c)) *
        (C_prod * (Real.log Q / Real.log P)) ≤
        (6 * C_H * C_prod) * Aterm := by
      have h6 : C_H * (6 * (Real.log X) ^ (-c)) * (C_prod * (Real.log Q / Real.log P)) =
          (6 * C_H * C_prod) * ((Real.log Q / Real.log P) * (Real.log X) ^ (-c)) := by ring
      rw [h6, ← hAterm_eq]
    -- region B pieces
    have hvector : 8 * (C_sm * (16 / (3 * Real.log X') + 3 * Real.exp 8 * Real.log X' * Eterm) +
        (4 / 3) / Real.log X') ≤
        (2 * ((128 / 3 : ℝ) * C_sm + 32 / 3)) * Aterm +
          (24 * C_sm * Real.exp 8) * Bterm := by
      have hlogX'_le : Real.log X' ≤ Real.log X := Real.log_le_log hX'pos hX'X
      have hinv_logX'_le : 1 / Real.log X' ≤ 2 / Real.log X := by
        have hpos : 0 < Real.log X' := hlogX'pos
        have hle : Real.log X / 2 ≤ Real.log X' := hlogX'_ge_half
        have h1 : 1 / Real.log X' ≤ 1 / (Real.log X / 2) :=
          one_div_le_one_div_of_le (by linarith) hle
        have h2 : 1 / (Real.log X / 2) = 2 / Real.log X := by field_simp
        linarith
      have hinv_logX_le : 1 / Real.log X ≤ (Real.log X) ^ (-c) := by
        have hpow_le : (Real.log X) ^ (-(1 : ℝ)) ≤ (Real.log X) ^ (-c) := by
          apply Real.rpow_le_rpow_of_exponent_le hlogX1
          linarith
        have h1 : (1 : ℝ) / Real.log X = (Real.log X) ^ (-(1 : ℝ)) := by
          rw [Real.rpow_neg hlogXpos.le, Real.rpow_one]
          exact one_div (Real.log X)
        rw [h1]; exact hpow_le
      calc 8 * (C_sm * (16 / (3 * Real.log X') + 3 * Real.exp 8 * Real.log X' * Eterm) +
            (4 / 3) / Real.log X')
          = (128 / 3) * C_sm / Real.log X' + (24 * C_sm * Real.exp 8) * (Real.log X' * Eterm) +
              (32 / 3) / Real.log X' := by ring
        _ ≤ (128 / 3) * C_sm * (2 / Real.log X) +
              (24 * C_sm * Real.exp 8) * Bterm +
              (32 / 3) * (2 / Real.log X) := by
              have h1 : (128 / 3) * C_sm / Real.log X' ≤ (128 / 3) * C_sm * (2 / Real.log X) := by
                have := mul_le_mul_of_nonneg_left hinv_logX'_le
                  (by positivity : (0 : ℝ) ≤ (128 / 3) * C_sm)
                calc (128 / 3) * C_sm / Real.log X' =
                      (128 / 3) * C_sm * (1 / Real.log X') := by ring
                  _ ≤ _ := this
              have h2 : (32 / 3) / Real.log X' ≤ (32 / 3) * (2 / Real.log X) := by
                have := mul_le_mul_of_nonneg_left hinv_logX'_le (by norm_num : (0:ℝ) ≤ 32 / 3)
                calc (32 / 3) / Real.log X' = (32 / 3) * (1 / Real.log X') := by ring
                  _ ≤ _ := this
              have h3 : (24 * C_sm * Real.exp 8) * (Real.log X' * Eterm) ≤
                  (24 * C_sm * Real.exp 8) * Bterm :=
                mul_le_mul_of_nonneg_left hBterm_exp (by positivity)
              linarith
        _ ≤ (2 * ((128 / 3 : ℝ) * C_sm + 32 / 3)) * Aterm +
              (24 * C_sm * Real.exp 8) * Bterm := by
              have h1 : (128 / 3) * C_sm * (2 / Real.log X) ≤
                  (2 * ((128 / 3) * C_sm)) * Aterm := by
                calc (128 / 3) * C_sm * (2 / Real.log X)
                    = (2 * ((128 / 3) * C_sm)) * (1 / Real.log X) := by ring
                  _ ≤ (2 * ((128 / 3) * C_sm)) * ((Real.log X) ^ (-c)) :=
                      mul_le_mul_of_nonneg_left hinv_logX_le (by positivity)
                  _ ≤ (2 * ((128 / 3) * C_sm)) * Aterm :=
                      mul_le_mul_of_nonneg_left hlogXpow_ge_inv (by positivity)
              have h2 : (32 / 3) * (2 / Real.log X) ≤ (2 * (32 / 3)) * Aterm := by
                calc (32 / 3) * (2 / Real.log X) = (2 * (32 / 3)) * (1 / Real.log X) := by ring
                  _ ≤ (2 * (32 / 3)) * ((Real.log X) ^ (-c)) :=
                      mul_le_mul_of_nonneg_left hinv_logX_le (by norm_num)
                  _ ≤ (2 * (32 / 3)) * Aterm :=
                      mul_le_mul_of_nonneg_left hlogXpow_ge_inv (by norm_num)
              linarith
    have hC_total : 6 * C_H * C_prod + 2 + 2 * ((128 / 3 : ℝ) * C_sm + 32 / 3) ≤ C := by
      have he8 : (1 : ℝ) ≤ Real.exp 8 := Real.one_le_exp (by norm_num)
      have hAcoef : 6 * C_H * C_prod ≤ 100 * C_H * C_prod := by
        nlinarith only [hCH_pos, hCprod_pos]
      have hBcoef : 2 + 2 * ((128 / 3 : ℝ) * C_sm + 32 / 3) ≤
          1000 * C_sm * Real.exp 8 + 1000 := by
        nlinarith only [hCsm_pos, he8]
      linarith only [hC_dom, hAcoef, hBcoef]
    have hCoef2 : 24 * C_sm * Real.exp 8 ≤ C := by
      have he8 : (1 : ℝ) ≤ Real.exp 8 := Real.one_le_exp (by norm_num)
      have hle : 24 * C_sm * Real.exp 8 ≤ 1000 * C_sm * Real.exp 8 := by
        nlinarith only [hCsm_pos, he8]
      have hprod_nonneg : 0 ≤ 100 * C_H * C_prod := by positivity
      linarith only [hC_dom, hle, hprod_nonneg]
    have htotal_le : C_H * (6 * (Real.log X) ^ (-c)) *
        (C_prod * (Real.log Q / Real.log P)) + 2 * (N0 : ℝ) / X' +
        8 * (C_sm * (16 / (3 * Real.log X') + 3 * Real.exp 8 * Real.log X' * Eterm) +
          (4 / 3) / Real.log X') ≤ C * (Aterm + Bterm) := by
      have hsum : C_H * (6 * (Real.log X) ^ (-c)) *
          (C_prod * (Real.log Q / Real.log P)) + 2 * (N0 : ℝ) / X' +
          8 * (C_sm * (16 / (3 * Real.log X') + 3 * Real.exp 8 * Real.log X' * Eterm) +
            (4 / 3) / Real.log X') ≤
          (6 * C_H * C_prod) * Aterm + 2 * Aterm +
            ((2 * ((128 / 3 : ℝ) * C_sm + 32 / 3)) * Aterm +
              (24 * C_sm * Real.exp 8) * Bterm) := by
        linarith [hRegA_le, hBoundary, hvector]
      refine le_trans hsum ?_
      have hre : (6 * C_H * C_prod) * Aterm + 2 * Aterm +
            ((2 * ((128 / 3 : ℝ) * C_sm + 32 / 3)) * Aterm +
              (24 * C_sm * Real.exp 8) * Bterm) =
          (6 * C_H * C_prod + 2 + 2 * ((128 / 3 : ℝ) * C_sm + 32 / 3)) * Aterm +
            (24 * C_sm * Real.exp 8) * Bterm := by ring
      rw [hre]
      have h1 := mul_le_mul_of_nonneg_right hC_total hAterm_nonneg
      have h2 := mul_le_mul_of_nonneg_right hCoef2 hBterm_nonneg
      calc (6 * C_H * C_prod + 2 + 2 * ((128 / 3 : ℝ) * C_sm + 32 / 3)) * Aterm +
            (24 * C_sm * Real.exp 8) * Bterm
          ≤ C * Aterm + C * Bterm := by linarith
        _ = C * (Aterm + Bterm) := by ring
    have hfinal := le_trans (le_trans hnorm_sum hsum_bounds) htotal_le
    rw [hEgoal, ← hAterm_def', ← hBterm_def]
    exact hfinal

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqHalasz
