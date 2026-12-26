import Mathlib
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MinorArc.Defs
import SelbergSieve.Impl.GreenTao.PrimeTuples.TupleCount.Main
import SelbergSieve.Impl.GreenTao.SingularSeries.Convergence
import SelbergSieve.Impl.GreenTao.LocalSieve.DensityProduct

/-!
The sieve upper bound for prime pairs `p + q = N` (MRT, arXiv:1503.05121v3, footnote 5;
Montgomery–Vaughan, Multiplicative Number Theory, Theorem 3.13).

The bound comes from the Green–Tao prime tuple estimate `Selberg.prime_tuple_count_le`
applied to the pair of linear forms `n`, `N - n`, together with the estimate
`𝔖 ≤ N / φ(N)` of the singular series when `N` is even. When `N` is odd the family is not
regular at `q = 2`, but then there is at most one prime pair with `p ≥ 3`.
-/

noncomputable section

open scoped Classical BigOperators

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MinorArc

/-- Slopes of the two linear forms `n` and `N - n`. -/
private abbrev pa : Fin 2 → ℤ := ![1, -1]

/-- Constant terms of the two linear forms `n` and `N - n`. -/
private abbrev pb (N : ℕ) : Fin 2 → ℤ := ![0, (N : ℤ)]

private theorem pair_formValue (N : ℕ) (n : ℤ) :
    Selberg.formValue pa (pb N) n = n * ((N : ℤ) - n) := by
  simp only [Selberg.formValue, Fin.prod_univ_two, pa, pb, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons]
  ring

/-- For `N` even every prime has a residue class where both forms are coprime to it. -/
private theorem pair_density_prime_pos {N : ℕ} (hN : 2 ∣ N) (p : ℕ) (hp : p.Prime) :
    0 < Selberg.density pa (pb N) p := by
  rw [Selberg.density_pos_iff _ _ _ hp.one_lt.le]
  have hp1 : p ≠ 1 := hp.ne_one
  have key : ∀ n : ℕ, n < p → ¬ (p : ℤ) ∣ (n : ℤ) * ((N : ℤ) - n) →
      (Selberg.localClasses pa (pb N) p).Nonempty := by
    intro n hn hdvd
    refine ⟨n, ?_⟩
    rw [Selberg.localClasses, Finset.mem_filter, Finset.mem_range]
    refine ⟨hn, ?_⟩
    rw [pair_formValue, hp.coprime_iff_not_dvd]
    exact fun h => hdvd (Int.natCast_dvd.2 h)
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have hone : ¬ (p : ℤ) ∣ 1 := by
    intro h
    have h' : p ∣ 1 := by exact_mod_cast h
    exact hp.not_dvd_one h'
  by_cases hpN : p ∣ N
  · refine key 1 hp.one_lt ?_
    rw [Nat.cast_one, one_mul]
    intro h
    have hNZ : (p : ℤ) ∣ (N : ℤ) := by exact_mod_cast hpN
    exact hone (by simpa using dvd_sub hNZ h)
  · have hp2 : p ≠ 2 := fun h => hpN (h ▸ hN)
    have hp3 : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
    have htwo : ¬ (p : ℤ) ∣ 2 := by
      intro h
      have h' : p ∣ 2 := by exact_mod_cast h
      exact absurd (Nat.le_of_dvd two_pos h') (not_le.2 hp3)
    by_cases h1 : (p : ℤ) ∣ (N : ℤ) - 1
    · refine key 2 hp3 ?_
      rw [Nat.cast_two]
      intro h
      rcases hpZ.dvd_or_dvd h with h2 | h2
      · exact htwo h2
      · have h3 := dvd_sub h1 h2
        have h4 : ((N : ℤ) - 1) - ((N : ℤ) - 2) = 1 := by ring
        rw [h4] at h3
        exact hone h3
    · refine key 1 hp.one_lt ?_
      rwa [Nat.cast_one, one_mul]

/-- For `N ≥ 1` even the pair of forms is regular in the sense of Green and Tao. -/
private theorem pair_regular {N : ℕ} (hN : 2 ∣ N) (hN0 : N ≠ 0) :
    Selberg.Regular pa (pb N) := by
  have hNZ : (N : ℤ) ≠ 0 := by exact_mod_cast hN0
  refine ⟨one_le_two, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [pa]
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · simpa [pa, pb] using hNZ
    · simpa [pa, pb] using hNZ
    · exact (hij rfl).elim
  · intro q hq
    have key : ∀ q : ℕ, 1 ≤ q → 0 < Selberg.density pa (pb N) q := by
      intro q
      induction q using Nat.recOnPosPrimePosCoprime with
      | hp p n hp' hn =>
        intro _
        rw [Selberg.density_pow pa (pb N) hp'.pos hn]
        exact pair_density_prime_pos hN p hp'
      | h0 => intro h; exact absurd h (by norm_num)
      | h1 => intro _; rw [Selberg.density_one]; exact one_pos
      | h a b ha hb hab iha ihb =>
        intro _
        rw [Selberg.density_mul pa (pb N) hab]
        exact mul_pos (iha (by omega)) (ihb (by omega))
    exact key q hq

/-- The local factor of the pair at a prime `p` is at most `p / (p - 1)` when `p ∣ N`
and at most `1` otherwise. -/
private theorem pair_eulerFactor_le {N : ℕ} (hN : 2 ∣ N) (p : Nat.Primes) :
    Selberg.eulerFactor pa (pb N) p ≤
      if p.val ∣ N then (p.val : ℝ) / ((p.val : ℝ) - 1) else 1 := by
  have hp : p.val.Prime := p.property
  have hp1 : (1 : ℝ) < p.val := by exact_mod_cast hp.one_lt
  have hp0 : (p.val : ℝ) ≠ 0 := by positivity
  have hpm : (p.val : ℝ) - 1 ≠ 0 := (sub_pos.2 hp1).ne'
  have hfac : (0 : ℝ) < 1 - 1 / (p.val : ℝ) := by
    rw [sub_pos, div_lt_one (by positivity)]
    exact hp1
  unfold Selberg.eulerFactor
  split_ifs with hpN
  · have hdens : Selberg.density pa (pb N) p.val = 1 - 1 / (p.val : ℝ) := by
      have h : Selberg.localClasses pa (pb N) p.val =
          (Finset.range p.val).filter p.val.Coprime := by
        unfold Selberg.localClasses
        refine Finset.filter_congr fun n _ => ?_
        rw [pair_formValue, hp.coprime_iff_not_dvd, hp.coprime_iff_not_dvd]
        have hNZ : (p.val : ℤ) ∣ (N : ℤ) := by exact_mod_cast hpN
        have hpZ : Prime (p.val : ℤ) := Nat.prime_iff_prime_int.1 hp
        apply not_congr
        rw [← Int.natCast_dvd]
        constructor
        · intro h
          have h' : (p.val : ℤ) ∣ (n : ℤ) := by
            rcases hpZ.dvd_or_dvd h with h1 | h1
            · exact h1
            · simpa using dvd_sub hNZ h1
          exact_mod_cast h'
        · intro h
          have h' : (p.val : ℤ) ∣ (n : ℤ) := by exact_mod_cast h
          exact dvd_mul_of_dvd_left h' _
      unfold Selberg.density
      rw [h, ← Nat.totient_eq_card_coprime, Nat.totient_prime hp, Nat.cast_sub hp.one_lt.le,
        Nat.cast_one]
      field_simp
    rw [hdens]
    have h : (1 - 1 / (p.val : ℝ)) / (1 - 1 / (p.val : ℝ)) ^ 2
        = (p.val : ℝ) / ((p.val : ℝ) - 1) := by
      rw [div_eq_div_iff (pow_pos hfac 2).ne' hpm]
      field_simp
      ring
    exact h.le
  · have hp2 : p.val ≠ 2 := fun h => hpN (h ▸ hN)
    have hp3 : 2 < p.val := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
    have hunit : ∀ z : ℤ, z ≠ 0 → z.natAbs < p.val → (z : ZMod p.val) ≠ 0 := by
      intro z hz hlt h
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd] at h
      exact absurd (Nat.le_of_dvd (Int.natAbs_pos.2 hz) h) (not_le.2 hlt)
    have hdet : ((N : ℤ) : ZMod p.val) ≠ 0 := by
      intro h
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
      exact hpN (by exact_mod_cast h)
    have hdens := Selberg.density_at_good_prime pa (pb N) p hp3
      (fun i => by
        fin_cases i
        · exact hunit 1 one_ne_zero (by simpa using hp.one_lt)
        · exact hunit (-1) (by norm_num) (by simpa using hp.one_lt))
      (fun i j hij => by
        fin_cases i <;> fin_cases j
        · exact (hij rfl).elim
        · simpa [pa, pb] using hdet
        · simpa [pa, pb] using hdet
        · exact (hij rfl).elim)
    rw [hdens, div_le_one (pow_pos hfac 2), Nat.cast_two]
    have h : (1 - 1 / (p.val : ℝ)) ^ 2 = 1 - 2 / (p.val : ℝ) + (1 / (p.val : ℝ)) ^ 2 := by ring
    rw [h]
    exact le_add_of_nonneg_right (sq_nonneg _)

/-- `∏_{p ∣ N} p / (p - 1) = N / φ(N)`. -/
private theorem prod_primeFactors_div_eq {N : ℕ} (hN : 0 < N) :
    ∏ p ∈ N.primeFactors, (p : ℝ) / ((p : ℝ) - 1) = (N : ℝ) / (Nat.totient N : ℝ) := by
  have h := Nat.totient_mul_prod_primeFactors N
  have hcast : ((∏ p ∈ N.primeFactors, (p - 1) : ℕ) : ℝ)
      = ∏ p ∈ N.primeFactors, ((p : ℝ) - 1) := by
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_lt.le, Nat.cast_one]
  have h' : (Nat.totient N : ℝ) * ∏ p ∈ N.primeFactors, (p : ℝ)
      = (N : ℝ) * ∏ p ∈ N.primeFactors, ((p : ℝ) - 1) := by
    rw [← hcast, ← Nat.cast_prod, ← Nat.cast_mul, ← Nat.cast_mul, h]
  have hden : ∏ p ∈ N.primeFactors, ((p : ℝ) - 1) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun p hp => ?_
    have : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    exact (sub_pos.2 this).ne'
  have htot : (Nat.totient N : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.2 hN).ne'
  rw [Finset.prod_div_distrib, div_eq_div_iff hden htot, mul_comm, h']

/-- The singular series of the pair `n`, `N - n` is at most `N / φ(N)` for even `N`. -/
private theorem pair_singularSeries_le {N : ℕ} (hN : 2 ∣ N) (hN0 : N ≠ 0) :
    Selberg.singularSeries pa (pb N) ≤ (N : ℝ) / (Nat.totient N : ℝ) := by
  have hreg := pair_regular hN hN0
  have hprod := (Selberg.singular_series_convergence pa (pb N) hreg).2.1
  set S : Finset Nat.Primes := N.primeFactors.subtype Nat.Prime with hS
  have hSprod : ∏ p ∈ S, (p.val : ℝ) / ((p.val : ℝ) - 1) = (N : ℝ) / (Nat.totient N : ℝ) := by
    rw [← prod_primeFactors_div_eq (Nat.pos_of_ne_zero hN0)]
    exact Finset.prod_subtype_of_mem (fun q : ℕ => (q : ℝ) / ((q : ℝ) - 1))
      (fun q hq => Nat.prime_of_mem_primeFactors hq)
  refine le_of_tendsto hprod ?_
  filter_upwards [Filter.eventually_ge_atTop S] with s hs
  have hmem : ∀ p : Nat.Primes, p ∈ S ↔ p.val ∣ N := by
    intro p
    have hmp : p ∈ S ↔ p.val ∈ N.primeFactors := Finset.mem_subtype
    rw [hmp, Nat.mem_primeFactors]
    exact ⟨fun h => h.2.1, fun h => ⟨p.property, h, hN0⟩⟩
  have hfilter : s.filter (fun p : Nat.Primes => p.val ∣ N) = S := by
    ext p
    rw [Finset.mem_filter, hmem]
    exact ⟨fun h => h.2, fun h => ⟨hs ((hmem p).2 h), h⟩⟩
  calc ∏ p ∈ s, Selberg.eulerFactor pa (pb N) p
      ≤ ∏ p ∈ s, (if p.val ∣ N then (p.val : ℝ) / ((p.val : ℝ) - 1) else 1) :=
        Finset.prod_le_prod (fun p _ => (Selberg.eulerFactor_pos pa (pb N) hreg p).le)
          (fun p _ => pair_eulerFactor_le hN p)
    _ = ∏ p ∈ S, (p.val : ℝ) / ((p.val : ℝ) - 1) := by
        rw [← Finset.prod_filter, hfilter]
    _ = (N : ℝ) / (Nat.totient N : ℝ) := hSprod

/-- **Prime-pair upper bound** (MRT footnote 5, Montgomery–Vaughan Theorem 3.13). -/
theorem prime_pair_upper : PrimePairUpperStatement := by
  obtain ⟨C₀, R₀, hC₀, hcount⟩ := Selberg.prime_tuple_count_le 2 one_le_two
  refine ⟨4 * C₀ + 3 * Real.log ((R₀ : ℝ) + 1) ^ 2 + 4, by positivity, ?_⟩
  intro P hP N hN2 hNP
  have hP0 : (0 : ℝ) < P := by linarith
  have hlogP : 0 < Real.log P := Real.log_pos (by linarith)
  have hlog2 : (0 : ℝ) < Real.log P ^ 2 := pow_pos hlogP 2
  have hN0 : N ≠ 0 := by omega
  have htot : 0 < (Nat.totient N : ℝ) := by
    exact_mod_cast Nat.totient_pos.2 (by omega : 0 < N)
  set D : ℝ := (N : ℝ) / (Nat.totient N : ℝ) with hD
  have hD1 : 1 ≤ D := by
    rw [hD, one_le_div htot]
    exact_mod_cast Nat.totient_le N
  set T : ℝ := P / Real.log P ^ 2 with hT
  have hT0 : 0 ≤ T := div_nonneg hP0.le hlog2.le
  have hrhs : ∀ C : ℝ, C * D * P / Real.log P ^ 2 = C * (D * T) := by
    intro C
    rw [hT]
    ring
  rw [hrhs]
  have hDT : T ≤ D * T := le_mul_of_one_le_left hT0 hD1
  have hsq : 0 ≤ Real.log ((R₀ : ℝ) + 1) ^ 2 := sq_nonneg _
  have hlast : ∀ x : ℝ, x ≤ (4 * C₀ + 3 * Real.log ((R₀ : ℝ) + 1) ^ 2 + 4) * T →
      x ≤ (4 * C₀ + 3 * Real.log ((R₀ : ℝ) + 1) ^ 2 + 4) * (D * T) := fun x hx =>
    hx.trans (mul_le_mul_of_nonneg_left hDT (by positivity))
  have hfloor : ((⌊4 * P⌋₊ : ℕ) : ℝ) ≤ 4 * P := Nat.floor_le (by linarith)
  have hNfloor : N ≤ ⌊4 * P⌋₊ := Nat.le_floor hNP
  by_cases hNeven : 2 ∣ N
  · by_cases hM : R₀ ≤ ⌊4 * P⌋₊
    · have hheight : Selberg.HeightLE pa (pb N) ⌊4 * P⌋₊ := by
        intro i
        have h1 : 1 ≤ ⌊4 * P⌋₊ := le_trans (by omega) hNfloor
        fin_cases i
        · exact ⟨by simpa [pa] using h1, by simp [pb]⟩
        · exact ⟨by simpa [pa] using h1, by simpa [pb] using hNfloor⟩
      have hc := hcount _ hM pa (pb N) (pair_regular hNeven hN0) hheight
      have hsub : primePairCount P N ≤
          ((Finset.Icc 1 ⌊4 * P⌋₊).filter (Selberg.PrimeTuple pa (pb N))).card := by
        unfold primePairCount
        refine Finset.card_le_card fun p hp => ?_
        rw [Finset.mem_filter] at hp
        obtain ⟨-, hpp, hpN, hqp⟩ := hp
        rw [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨hpp.one_lt.le, le_trans hpN.le hNfloor⟩, hpp.pos, ![p, N - p], ?_, ?_⟩
        · intro i
          fin_cases i
          · simpa using hpp
          · simpa using hqp
        · rw [pair_formValue, Fin.prod_univ_two]
          simp [Nat.cast_sub hpN.le]
      have hMpos : P ≤ ((⌊4 * P⌋₊ : ℕ) : ℝ) := by
        have := Nat.lt_floor_add_one (4 * P)
        linarith
      have hlogM : Real.log P ≤ Real.log ((⌊4 * P⌋₊ : ℕ) : ℝ) := Real.log_le_log hP0 hMpos
      have hSS := pair_singularSeries_le hNeven hN0
      have hSS0 : 0 ≤ Selberg.singularSeries pa (pb N) :=
        (Selberg.singular_series_convergence pa (pb N)
          (pair_regular hNeven hN0)).2.2.le
      have hbound : C₀ * Selberg.singularSeries pa (pb N) * ((⌊4 * P⌋₊ : ℕ) : ℝ)
            / Real.log ((⌊4 * P⌋₊ : ℕ) : ℝ) ^ 2
          ≤ C₀ * D * (4 * P) / Real.log P ^ 2 := by
        refine div_le_div₀ (by positivity) ?_ hlog2 (pow_le_pow_left₀ hlogP.le hlogM 2)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hSS hC₀.le) hfloor (Nat.cast_nonneg _)
          (by positivity)
      have h4 : C₀ * D * (4 * P) / Real.log P ^ 2 = 4 * C₀ * (D * T) := by
        rw [hT]
        ring
      calc (primePairCount P N : ℝ)
          ≤ 4 * C₀ * (D * T) := by
            rw [← h4]
            exact le_trans (by exact_mod_cast hsub) (hc.trans hbound)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · refine hlast _ ?_
      have hPR : P ≤ (R₀ : ℝ) + 1 := by
        have h1 := Nat.lt_floor_add_one (4 * P)
        have h2 : ((⌊4 * P⌋₊ : ℕ) : ℝ) + 1 ≤ (R₀ : ℝ) := by
          exact_mod_cast Nat.lt_of_not_le hM
        linarith
      have hcard : (primePairCount P N : ℝ) ≤ 3 * P := by
        have h1 : primePairCount P N ≤ ⌊2 * P⌋₊ := by
          unfold primePairCount
          refine le_trans (Finset.card_le_card (t := Finset.Icc 1 ⌊2 * P⌋₊) fun p hp => ?_)
            (by simp)
          rw [Finset.mem_filter, Finset.mem_Icc] at hp
          rw [Finset.mem_Icc]
          exact ⟨hp.2.1.one_lt.le, hp.1.2⟩
        have h2 : (primePairCount P N : ℝ) ≤ 2 * P :=
          le_trans (by exact_mod_cast h1) (Nat.floor_le (by linarith))
        linarith
      have hlogR : Real.log P ^ 2 ≤ Real.log ((R₀ : ℝ) + 1) ^ 2 :=
        pow_le_pow_left₀ hlogP.le (Real.log_le_log hP0 hPR) 2
      have h3 : 3 * P = 3 * Real.log P ^ 2 * T := by
        rw [hT, mul_assoc, mul_div_cancel₀ _ hlog2.ne']
      calc (primePairCount P N : ℝ) ≤ 3 * Real.log P ^ 2 * T := h3 ▸ hcard
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hT0
  · refine hlast _ ?_
    have hcard : primePairCount P N ≤ 1 := by
      unfold primePairCount
      refine le_trans (Finset.card_le_card (t := {N - 2}) fun p hp => ?_) (by simp)
      rw [Finset.mem_filter, Finset.mem_Icc] at hp
      obtain ⟨⟨hPp, -⟩, hpp, hpN, hqp⟩ := hp
      have hp3 : 3 ≤ p := by
        have h : (3 : ℝ) ≤ (p : ℝ) := le_trans hP (le_trans (Nat.le_ceil P) (by exact_mod_cast hPp))
        exact_mod_cast h
      rw [Finset.mem_singleton]
      rcases hpp.eq_two_or_odd with h | h
      · omega
      rcases hqp.eq_two_or_odd with h' | h'
      · omega
      · exact absurd (Nat.dvd_of_mod_eq_zero (by omega)) hNeven
    have h4 : Real.log P ^ 2 ≤ 4 * P := by
      have h1 : Real.log P ≤ 2 * Real.sqrt P := by
        have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hP0)
        rw [Real.log_sqrt hP0.le] at h2
        linarith
      have h3 := pow_le_pow_left₀ hlogP.le h1 2
      rw [mul_pow, Real.sq_sqrt hP0.le] at h3
      linarith
    have h5 : (1 : ℝ) ≤ 4 * T := by
      rw [hT, ← mul_div_assoc, one_le_div hlog2]
      exact h4
    calc (primePairCount P N : ℝ) ≤ 1 := by exact_mod_cast hcard
      _ ≤ 4 * T := h5
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hT0

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MinorArc
