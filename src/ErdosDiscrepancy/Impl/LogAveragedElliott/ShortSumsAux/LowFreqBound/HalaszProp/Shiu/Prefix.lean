import Mathlib

/-!
# Greedy prefix decomposition (Shiu (5.2))

For `1 ≤ z` and `1 ≤ n` we write `n = b * d`, where `b` is the largest divisor of `n` with `b ≤ z`
all of whose prime factors are smaller than all prime factors of `n / b`.  If `d ≠ 1`, then
multiplying `b` by the full power of the least prime factor of `d` exceeds `z`.
-/

noncomputable section

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound.ShiuAux

open scoped Classical

/-- Divisors `b ≤ z` of `n` whose prime factors are all smaller than those of `n / b`. -/
def shiuPrefixSet (z : ℝ) (n : ℕ) : Finset ℕ :=
  n.divisors.filter (fun b => (b : ℝ) ≤ z ∧
    ∀ p : ℕ, p.Prime → p ∣ b → ∀ q : ℕ, q.Prime → q ∣ n / b → p < q)

lemma one_mem_shiuPrefixSet {z : ℝ} {n : ℕ} (hz : 1 ≤ z) (hn : 1 ≤ n) :
    1 ∈ shiuPrefixSet z n := by
  simp only [shiuPrefixSet, Finset.mem_filter, Nat.mem_divisors]
  refine ⟨⟨one_dvd n, by omega⟩, by simpa using hz, ?_⟩
  intro p hp hp1
  exact absurd (Nat.dvd_one.1 hp1) hp.ne_one

/-- Greedy prefix decomposition: `n = b * d` with `b ≤ z`, the primes of `b` below the primes of
`d`, and, unless `d = 1`, `b * q ^ v_q(n) > z` for the least prime factor `q` of `d`. -/
theorem shiuPrefix_spec (z : ℝ) (n : ℕ) (hz : 1 ≤ z) (hn : 1 ≤ n) :
    ∃ b d : ℕ,
      b ∣ n ∧ b * d = n ∧ 1 ≤ b ∧ (b : ℝ) ≤ z ∧
      (∀ p q : ℕ, p.Prime → p ∣ b → q.Prime → q ∣ d → p < q) ∧
      (d = 1 ∨ (b * (Nat.minFac d) ^ n.factorization (Nat.minFac d) > z ∧
                Nat.Prime (Nat.minFac d) ∧ Nat.minFac d ∣ d ∧
                ∀ q : ℕ, q.Prime → q ∣ d → Nat.minFac d ≤ q ∧
                  (Nat.minFac d) ^ n.factorization (Nat.minFac d) ∣ n)) := by
  have hne : (shiuPrefixSet z n).Nonempty := ⟨1, one_mem_shiuPrefixSet hz hn⟩
  obtain ⟨b, hbmem, hbmax⟩ : ∃ b ∈ shiuPrefixSet z n, ∀ c ∈ shiuPrefixSet z n, c ≤ b :=
    ⟨_, Finset.max'_mem _ hne, fun c hc => Finset.le_max' _ c hc⟩
  have hb' := hbmem
  simp only [shiuPrefixSet, Finset.mem_filter, Nat.mem_divisors] at hb'
  obtain ⟨⟨hbn, hn0⟩, hbz, hbp⟩ := hb'
  have hb1 : 1 ≤ b := Nat.pos_of_dvd_of_pos hbn (by omega)
  obtain ⟨d, hd⟩ := hbn
  have hdiv : n / b = d := by rw [hd]; exact Nat.mul_div_cancel_left d hb1
  refine ⟨b, d, ⟨d, hd⟩, hd.symm, hb1, hbz, ?_, ?_⟩
  · intro p q hp hpb hq hqd
    exact hbp p hp hpb q hq (hdiv.symm ▸ hqd)
  · by_cases h1 : d = 1
    · exact Or.inl h1
    right
    have hd0 : d ≠ 0 := by
      intro h
      rw [h, mul_zero] at hd
      omega
    have hr : (Nat.minFac d).Prime := Nat.minFac_prime h1
    have hrd : Nat.minFac d ∣ d := Nat.minFac_dvd d
    have hmin : ∀ q : ℕ, q.Prime → q ∣ d → Nat.minFac d ≤ q :=
      fun q hq hqd => Nat.minFac_le_of_dvd hq.two_le hqd
    generalize Nat.minFac d = r at hr hrd hmin ⊢
    have hrdn : r ∣ n / b := hdiv.symm ▸ hrd
    have hrb : ¬ r ∣ b := fun h => lt_irrefl r (hbp r hr h r hr hrdn)
    have hfac : n.factorization r = d.factorization r := by
      rw [hd, Nat.factorization_mul (by omega) hd0, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hrb, zero_add]
    have hk1 : 1 ≤ n.factorization r := by
      rw [hfac]
      exact hr.factorization_pos_of_dvd hd0 hrd
    have hrkd : r ^ n.factorization r ∣ d := (hr.pow_dvd_iff_le_factorization hd0).2 hfac.le
    have hdn : d ∣ n := ⟨b, by rw [hd, mul_comm]⟩
    have hrkn : r ^ n.factorization r ∣ n := hrkd.trans hdn
    have hmax : ∀ q : ℕ, q.Prime → ¬ q ^ (d.factorization q + 1) ∣ d := by
      intro q hq h
      have := (hq.pow_dvd_iff_le_factorization hd0).1 h
      omega
    have hmaxr : ¬ r ^ (n.factorization r + 1) ∣ d := by
      rw [hfac]
      exact hmax r hr
    generalize n.factorization r = k at hk1 hrkd hrkn hmaxr ⊢
    have hbig : z < (b : ℝ) * (r : ℝ) ^ k := by
      by_contra hle
      push_neg at hle
      have hmem : b * r ^ k ∈ shiuPrefixSet z n := by
        simp only [shiuPrefixSet, Finset.mem_filter, Nat.mem_divisors]
        obtain ⟨e, he⟩ := hrkd
        have hbe : n = b * r ^ k * e := by rw [hd, he, mul_assoc]
        have hdiv' : n / (b * r ^ k) = e := by
          have hpos : 0 < b * r ^ k := Nat.mul_pos hb1 (pow_pos hr.pos k)
          exact Nat.div_eq_of_eq_mul_right hpos hbe
        refine ⟨⟨⟨e, hbe⟩, hn0⟩, by push_cast; exact hle, ?_⟩
        intro p hp hpb q hq hqe
        rw [hdiv'] at hqe
        have hqd : q ∣ d := he.symm ▸ hqe.mul_left _
        have hrq : r ≤ q := hmin q hq hqd
        have hne' : q ≠ r := by
          intro h
          obtain ⟨f, hf⟩ := hqe
          rw [h] at hf
          exact hmaxr ⟨f, by rw [he, hf]; ring⟩
        have hrq' : r < q := lt_of_le_of_ne hrq (Ne.symm hne')
        rcases (Nat.Prime.dvd_mul hp).1 hpb with h | h
        · exact (hbp p hp h r hr hrdn).trans hrq'
        · have hpr : p = r := (Nat.prime_dvd_prime_iff_eq hp hr).1 (hp.dvd_of_dvd_pow h)
          rw [hpr]
          exact hrq'
      have h2 := hbmax _ hmem
      have h3 : 1 < r ^ k := Nat.one_lt_pow (by omega) hr.one_lt
      have h4 : b * 1 < b * r ^ k := Nat.mul_lt_mul_of_pos_left h3 hb1
      omega
    exact ⟨by exact_mod_cast hbig, hr, hrd, fun q hq hqd => ⟨hmin q hq hqd, hrkn⟩⟩

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound.ShiuAux
