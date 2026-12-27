import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MinorArc.Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MinorArc.PrimePairUpper

/-!
# Four-prime representation bound (MRT arXiv:1503.05121v3, footnote 5)

Group the quadruples by the sum `M = p₁ + p₂`: their number is at most `∑_M r(M)²`, where `r(M)`
is the number of prime pairs with sum `M`. The sieve bound gives `r(M) ≪ (M/φ(M)) P / log² P`,
and `∑_{M ≤ N} (M/φ(M))² ≪ N` follows by expanding the Euler product.
-/

noncomputable section
open scoped Classical BigOperators

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MinorArc

private lemma qr_ratio_sq (M : ℕ) (hM : 1 ≤ M) :
    ((M : ℝ) / (Nat.totient M : ℝ)) ^ 2
      = ∏ p ∈ M.primeFactors, (1 + (2 * (p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2) := by
  have hφ0 : 0 < Nat.totient M :=
    Nat.pos_of_ne_zero (by rw [Ne, Nat.totient_eq_zero]; omega)
  have hφ : (0 : ℝ) < Nat.totient M := by exact_mod_cast hφ0
  have hp1 : ∀ p ∈ M.primeFactors, (0 : ℝ) < (p : ℝ) - 1 := by
    intro p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    linarith
  have hden : (0 : ℝ) < ∏ p ∈ M.primeFactors, ((p : ℝ) - 1) := Finset.prod_pos hp1
  have h := congrArg (fun k : ℕ => (k : ℝ)) (Nat.totient_mul_prod_primeFactors M)
  simp only [Nat.cast_mul, Nat.cast_prod] at h
  have h' : ∏ p ∈ M.primeFactors, ((p - 1 : ℕ) : ℝ) = ∏ p ∈ M.primeFactors, ((p : ℝ) - 1) :=
    Finset.prod_congr rfl fun p hp => Nat.cast_pred (Nat.prime_of_mem_primeFactors hp).pos
  rw [h'] at h
  have e : (M : ℝ) / (Nat.totient M : ℝ) = ∏ p ∈ M.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
    rw [Finset.prod_div_distrib, div_eq_div_iff hφ.ne' hden.ne']
    linear_combination (-1 : ℝ) * h
  rw [e, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun p hp => ?_
  have := (hp1 p hp).ne'
  field_simp
  ring

private lemma qr_sum_ratio_sq (N : ℕ) :
    ∑ M ∈ Finset.Icc 1 N, ((M : ℝ) / (Nat.totient M : ℝ)) ^ 2 ≤ Real.exp 16 * N := by
  obtain ⟨h, hh⟩ : ∃ h : ℕ → ℝ, ∀ p : ℕ, h p = (2 * (p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2 :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨Pr, hPr⟩ : ∃ Pr : Finset ℕ, Pr = (Finset.Icc 1 N).filter Nat.Prime := ⟨_, rfl⟩
  have hmem : ∀ p ∈ Pr, p.Prime := by
    intro p hp
    rw [hPr, Finset.mem_filter] at hp
    exact hp.2
  have hh0 : ∀ p ∈ Pr, 0 ≤ h p := by
    intro p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hmem p hp).two_le
    rw [hh]
    exact div_nonneg (by linarith) (sq_nonneg _)
  have step1 : ∀ M ∈ Finset.Icc 1 N, ((M : ℝ) / (Nat.totient M : ℝ)) ^ 2
      = ∑ t ∈ Pr.powerset, if t ⊆ M.primeFactors then ∏ p ∈ t, h p else 0 := by
    intro M hM
    have hM1 := Finset.mem_Icc.mp hM
    rw [qr_ratio_sq M hM1.1]
    simp_rw [← hh]
    rw [Finset.prod_one_add, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext t
    rw [Finset.mem_powerset, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · intro ht
      refine ⟨fun p hp => ?_, ht⟩
      have hp' := ht hp
      have hpr := Nat.prime_of_mem_primeFactors hp'
      rw [hPr, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hpr.one_le, (Nat.le_of_mem_primeFactors hp').trans hM1.2⟩, hpr⟩
    · exact fun ht => ht.2
  have step2 : ∀ t ∈ Pr.powerset,
      (∑ M ∈ Finset.Icc 1 N, if t ⊆ M.primeFactors then ∏ p ∈ t, h p else 0)
        ≤ (N : ℝ) * ∏ p ∈ t, h p / p := by
    intro t ht
    rw [Finset.mem_powerset] at ht
    have htpr : ∀ p ∈ t, p.Prime := fun p hp => hmem p (ht hp)
    have hH : 0 ≤ ∏ p ∈ t, h p := Finset.prod_nonneg fun p hp => hh0 p (ht hp)
    have hcard : (((Finset.Icc 1 N).filter fun M => t ⊆ M.primeFactors).card : ℝ)
        ≤ (N : ℝ) / ∏ p ∈ t, (p : ℝ) := by
      have hsub : (Finset.Icc 1 N).filter (fun M => t ⊆ M.primeFactors)
          ⊆ (Finset.Ioc 0 N).filter (fun M => (∏ p ∈ t, p) ∣ M) := by
        intro M hM
        rw [Finset.mem_filter, Finset.mem_Icc] at hM
        rw [Finset.mem_filter, Finset.mem_Ioc]
        exact ⟨⟨by omega, hM.1.2⟩, Finset.prod_primes_dvd M (fun p hp => (htpr p hp).prime)
          fun p hp => Nat.dvd_of_mem_primeFactors (hM.2 hp)⟩
      have h1 := Finset.card_le_card hsub
      rw [Nat.Ioc_filter_dvd_card_eq_div] at h1
      calc (((Finset.Icc 1 N).filter fun M => t ⊆ M.primeFactors).card : ℝ)
          ≤ ((N / ∏ p ∈ t, p : ℕ) : ℝ) := by exact_mod_cast h1
        _ ≤ (N : ℝ) / ((∏ p ∈ t, p : ℕ) : ℝ) := Nat.cast_div_le
        _ = (N : ℝ) / ∏ p ∈ t, (p : ℝ) := by rw [Nat.cast_prod]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.prod_div_distrib]
    refine (mul_le_mul_of_nonneg_right hcard hH).trans_eq ?_
    ring
  have hbound : ∀ p ∈ Pr, h p / p ≤ 8 * ((p : ℝ) ^ 2)⁻¹ := by
    intro p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hmem p hp).two_le
    have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hp0 : (0 : ℝ) < p := by linarith
    rw [hh, div_div, ← div_eq_mul_inv,
      div_le_div_iff₀ (mul_pos (pow_pos h1 2) hp0) (pow_pos hp0 2)]
    have h3 : (0 : ℝ) ≤ 6 * (p : ℝ) ^ 2 - 15 * p + 8 := by nlinarith
    nlinarith [mul_nonneg hp0.le h3]
  have hprod : ∏ p ∈ Pr, (1 + h p / p) ≤ Real.exp 16 := by
    calc ∏ p ∈ Pr, (1 + h p / p) ≤ ∏ p ∈ Pr, Real.exp (h p / p) := by
          refine Finset.prod_le_prod (fun p hp => ?_) (fun p _ => ?_)
          · have := div_nonneg (hh0 p hp) (Nat.cast_nonneg (α := ℝ) p)
            linarith
          · rw [add_comm]; exact Real.add_one_le_exp _
      _ = Real.exp (∑ p ∈ Pr, h p / p) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp 16 := by
          refine Real.exp_le_exp.mpr ((Finset.sum_le_sum hbound).trans ?_)
          rw [← Finset.mul_sum]
          have hsub : Pr ⊆ Finset.Ioo 0 (N + 1) := by
            intro p hp
            rw [hPr, Finset.mem_filter, Finset.mem_Icc] at hp
            rw [Finset.mem_Ioo]
            omega
          have h1 : ∑ p ∈ Pr, ((p : ℝ) ^ 2)⁻¹ ≤ 2 := by
            refine (Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun i _ _ => by positivity)).trans ?_
            have := sum_Ioo_inv_sq_le (α := ℝ) 0 (N + 1)
            simpa using this
          linarith
  calc ∑ M ∈ Finset.Icc 1 N, ((M : ℝ) / (Nat.totient M : ℝ)) ^ 2
      = ∑ M ∈ Finset.Icc 1 N, ∑ t ∈ Pr.powerset,
          if t ⊆ M.primeFactors then ∏ p ∈ t, h p else 0 := Finset.sum_congr rfl step1
    _ = ∑ t ∈ Pr.powerset, ∑ M ∈ Finset.Icc 1 N,
          if t ⊆ M.primeFactors then ∏ p ∈ t, h p else 0 := Finset.sum_comm
    _ ≤ ∑ t ∈ Pr.powerset, (N : ℝ) * ∏ p ∈ t, h p / p := Finset.sum_le_sum step2
    _ = (N : ℝ) * ∏ p ∈ Pr, (1 + h p / p) := by rw [← Finset.mul_sum, Finset.prod_one_add]
    _ ≤ (N : ℝ) * Real.exp 16 := mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg N)
    _ = Real.exp 16 * N := mul_comm _ _

theorem prime_quad_rep : PrimeQuadRepStatement := by
  obtain ⟨C1, hC1, h1⟩ := prime_pair_upper
  refine ⟨4 * Real.exp 16 * C1 ^ 2, by positivity, ?_⟩
  intro P hP n
  have hP0 : (0 : ℝ) ≤ P := by linarith
  obtain ⟨R, hR⟩ : ∃ R : Finset ℕ, R = Finset.Icc (Nat.ceil P) ⌊2 * P⌋₊ := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : Finset (ℕ × ℕ),
      A = (R ×ˢ R).filter (fun x => x.1.Prime ∧ x.2.Prime) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℕ × ℕ → ℤ, ∀ x, s x = (x.1 : ℤ) + (x.2 : ℤ) := ⟨_, fun _ => rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℤ → ℕ, ∀ M, r M = (A.filter (fun x => s x = M)).card :=
    ⟨_, fun _ => rfl⟩
  have hmemA : ∀ x : ℕ × ℕ, x ∈ A ↔ (x.1 ∈ R ∧ x.2 ∈ R) ∧ (x.1.Prime ∧ x.2.Prime) := by
    intro x
    rw [hA, Finset.mem_filter, Finset.mem_product]
  have e : primeQuadSet P n = (A ×ˢ A).filter (fun y => s y.1 - s y.2 = n) := by
    unfold primeQuadSet
    ext y
    simp only [Finset.product_eq_sprod, Finset.mem_filter, Finset.mem_product, hmemA, hs, hR]
    constructor
    · rintro ⟨⟨⟨a, b⟩, c, d⟩, pa, pb, pc, pd, hsum⟩
      exact ⟨⟨⟨⟨a, b⟩, pa, pb⟩, ⟨c, d⟩, pc, pd⟩, by omega⟩
    · rintro ⟨⟨⟨⟨a, b⟩, pa, pb⟩, ⟨c, d⟩, pc, pd⟩, hsum⟩
      exact ⟨⟨⟨a, b⟩, c, d⟩, pa, pb, pc, pd, by omega⟩
  have hcard : (primeQuadSet P n).card = ∑ M ∈ A.image s, r M * r (M - n) := by
    rw [e, Finset.card_eq_sum_card_fiberwise (f := fun y => s y.1) (t := A.image s)]
    · refine Finset.sum_congr rfl fun M _ => ?_
      rw [hr, hr, ← Finset.card_product]
      congr 1
      ext y
      simp only [Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨⟨h1', h2'⟩, h3⟩, h4⟩
        exact ⟨⟨h1', h4⟩, h2', by omega⟩
      · rintro ⟨⟨h1', h4⟩, h2', h5⟩
        exact ⟨⟨⟨h1', h2'⟩, by omega⟩, h4⟩
    · intro y hy
      rw [Finset.mem_filter, Finset.mem_product] at hy
      exact Finset.mem_image_of_mem s hy.1.1
  have hzero : ∀ M, r M ≠ 0 → M ∈ A.image s := by
    intro M hM
    rw [hr] at hM
    obtain ⟨x, hx⟩ := Finset.card_ne_zero.mp hM
    rw [Finset.mem_filter] at hx
    exact Finset.mem_image.mpr ⟨x, hx.1, hx.2⟩
  have hshift : ∑ M ∈ A.image s, r (M - n) ^ 2 ≤ ∑ M ∈ A.image s, r M ^ 2 := by
    have himg : ∑ M ∈ (A.image s).image (fun M => M - n), r M ^ 2
        = ∑ M ∈ A.image s, r (M - n) ^ 2 :=
      Finset.sum_image (fun a _ b _ hab => by omega)
    rw [← himg]
    refine Finset.sum_le_sum_of_ne_zero fun M _ hM => hzero M ?_
    intro h0
    exact hM (by rw [h0]; rfl)
  have hsq : (primeQuadSet P n).card ≤ ∑ M ∈ A.image s, r M ^ 2 := by
    have h2 : 2 * (primeQuadSet P n).card ≤ 2 * ∑ M ∈ A.image s, r M ^ 2 := by
      rw [hcard, Finset.mul_sum]
      calc ∑ M ∈ A.image s, 2 * (r M * r (M - n))
          ≤ ∑ M ∈ A.image s, (r M ^ 2 + r (M - n) ^ 2) := by
            refine Finset.sum_le_sum fun M _ => ?_
            rw [← mul_assoc]
            exact two_mul_le_add_sq _ _
        _ = ∑ M ∈ A.image s, r M ^ 2 + ∑ M ∈ A.image s, r (M - n) ^ 2 :=
            Finset.sum_add_distrib
        _ ≤ 2 * ∑ M ∈ A.image s, r M ^ 2 := by omega
    omega
  have hlog : 0 < Real.log P := Real.log_pos (by linarith)
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = C1 * (P / (Real.log P) ^ 2) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hK]; exact mul_nonneg hC1.le (div_nonneg hP0 (sq_nonneg _))
  have hS : ∀ M ∈ A.image s, (M.toNat ∈ Finset.Icc 1 ⌊4 * P⌋₊ ∧ (M.toNat : ℤ) = M) ∧
      (r M : ℝ) ≤ K * ((M.toNat : ℝ) / (Nat.totient M.toNat : ℝ)) := by
    intro M hM
    obtain ⟨x, hx, hxM⟩ := Finset.mem_image.mp hM
    obtain ⟨⟨hx1, hx2⟩, hp1, hp2⟩ := (hmemA x).mp hx
    have hN : M.toNat = x.1 + x.2 := by rw [← hxM, hs]; omega
    have hb : ∀ p ∈ R, (p : ℝ) ≤ 2 * P := by
      intro p hp
      rw [hR, Finset.mem_Icc] at hp
      exact le_trans (by exact_mod_cast hp.2) (Nat.floor_le (by linarith))
    have hN4 : ((x.1 + x.2 : ℕ) : ℝ) ≤ 4 * P := by
      push_cast
      linarith [hb _ hx1, hb _ hx2]
    have hN2 : 2 ≤ x.1 + x.2 := by
      have := hp1.two_le
      omega
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hN, Finset.mem_Icc]
      exact ⟨by omega, Nat.le_floor hN4⟩
    · rw [hN, ← hxM, hs]; push_cast; ring
    · have hle : r M ≤ primePairCount P (x.1 + x.2) := by
        rw [hr]
        unfold primePairCount
        refine Finset.card_le_card_of_injOn (fun y => y.1) (fun y hy => ?_)
          (fun y hy y' hy' hyy => ?_)
        · rw [Finset.mem_filter] at hy
          obtain ⟨⟨hy1, _⟩, q1, q2⟩ := (hmemA y).mp hy.1
          have hsum : y.1 + y.2 = x.1 + x.2 := by
            have := hy.2
            rw [hs, ← hxM, hs] at this
            omega
          have h2 := q2.two_le
          show y.1 ∈ (Finset.Icc ⌈P⌉₊ ⌊2 * P⌋₊).filter
            (fun p => p.Prime ∧ p < x.1 + x.2 ∧ (x.1 + x.2 - p).Prime)
          rw [Finset.mem_filter, ← hR]
          refine ⟨hy1, q1, by omega, ?_⟩
          have : x.1 + x.2 - y.1 = y.2 := by omega
          rw [this]; exact q2
        · rw [Finset.coe_filter] at hy hy'
          have a1 := hy.2
          have a2 := hy'.2
          rw [hs] at a1 a2
          have hyy' : y.1 = y'.1 := hyy
          exact Prod.ext hyy' (by omega)
      have h3 := h1 P hP (x.1 + x.2) hN2 hN4
      rw [hN]
      refine le_trans (by exact_mod_cast hle) (h3.trans_eq ?_)
      rw [hK]; ring
  have hmain : ((primeQuadSet P n).card : ℝ) ≤ K ^ 2 * (Real.exp 16 * (4 * P)) := by
    calc ((primeQuadSet P n).card : ℝ) ≤ ∑ M ∈ A.image s, (r M : ℝ) ^ 2 := by
          exact_mod_cast hsq
      _ ≤ ∑ M ∈ A.image s, K ^ 2 * ((M.toNat : ℝ) / (Nat.totient M.toNat : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum fun M hM => ?_
          rw [← mul_pow]
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) (hS M hM).2 2
      _ = K ^ 2 * ∑ m ∈ (A.image s).image Int.toNat,
            ((m : ℝ) / (Nat.totient m : ℝ)) ^ 2 := by
          have himg : ∑ m ∈ (A.image s).image Int.toNat,
                ((m : ℝ) / (Nat.totient m : ℝ)) ^ 2
              = ∑ M ∈ A.image s, ((M.toNat : ℝ) / (Nat.totient M.toNat : ℝ)) ^ 2 := by
            refine Finset.sum_image fun a ha b hb hab => ?_
            have h1' := (hS a ha).1.2
            have h2' := (hS b hb).1.2
            rw [← h1', ← h2', hab]
          rw [← Finset.mul_sum, himg]
      _ ≤ K ^ 2 * ∑ m ∈ Finset.Icc 1 ⌊4 * P⌋₊, ((m : ℝ) / (Nat.totient m : ℝ)) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg K)
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_)
            (fun _ _ _ => sq_nonneg _)
          obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp hm
          exact (hS M hM).1.1
      _ ≤ K ^ 2 * (Real.exp 16 * (4 * P)) := by
          refine mul_le_mul_of_nonneg_left ((qr_sum_ratio_sq _).trans ?_) (sq_nonneg K)
          exact mul_le_mul_of_nonneg_left (Nat.floor_le (by linarith)) (Real.exp_nonneg _)
  refine hmain.trans_eq ?_
  rw [hK]
  ring

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MinorArc
