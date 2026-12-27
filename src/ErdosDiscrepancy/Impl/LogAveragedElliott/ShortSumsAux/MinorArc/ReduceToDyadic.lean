import Mathlib
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MinorArc.Defs

/-!
# Reduction of the minor arc integral to dyadic block sums

Matomäki–Radziwiłł–Tao, arXiv:1503.05121v3, §3, pp. 11–13: the corrected Ramaré
identity (3.2), interchange of summation and integration, dyadic decomposition of the
prime set, and removal of the `p ∣ m` terms.
-/

noncomputable section
open scoped BigOperators Classical
open MeasureTheory
open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Specs.LogAveragedElliott
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.Defs

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MinorArc

private lemma reduce_countPrimesIn_eq (P Q : ℝ) (n : ℕ) :
    countPrimesIn P Q n =
      (n.primeFactors.filter fun p : ℕ => P ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q).card := by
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

private lemma reduce_norm_stdExp (β : ℝ) : ‖stdExp β‖ = 1 := by
  unfold stdExp
  exact Complex.norm_exp_ofReal_mul_I _

private lemma reduce_norm_window {H : ℝ} (hH : 0 ≤ H) {θ : ℝ → ℂ} (hθ : ∀ x : ℝ, ‖θ x‖ ≤ 1)
    (y : ℝ) : ‖thetaWindow H θ y‖ ≤ H := by
  unfold thetaWindow
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun x _ => hθ x).trans ?_
  rw [one_mul, sub_sub_cancel, abs_of_nonneg hH]

/-- Interchange of the short sum and the integral. -/
private lemma reduce_integral_eq (X H W : ℝ) (hH : 0 ≤ H) (g : ℕ → ℂ) (α : ℝ) (θ : ℝ → ℂ)
    (hθm : Measurable θ) (hθ : ∀ x : ℝ, ‖θ x‖ ≤ 1) :
    minorIntegral X H W g α θ =
      ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
        (if minorS X H W n then g n * stdExp ((n : ℝ) * α) else 0) * thetaWindow H θ n := by
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℂ,
      c = fun n => if minorS X H W n then g n * stdExp ((n : ℝ) * α) else 0 := ⟨_, rfl⟩
  have hcS : ∀ n, c n ≠ 0 → minorS X H W n := by
    intro n h
    by_contra hn
    exact h (by rw [hc]; exact if_neg hn)
  have hpt : ∀ x : ℝ, θ x * shortMinorSum X H W g α x =
      ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
        (Set.Icc ((n : ℝ) - H) n).indicator (fun t => θ t * c n) x := by
    intro x
    have h1 : shortMinorSum X H W g α x = ∑ n ∈ Finset.Icc (Nat.ceil x) ⌊x + H⌋₊, c n := by
      unfold shortMinorSum
      rw [hc]
    have h2 : ∑ n ∈ Finset.Icc (Nat.ceil x) ⌊x + H⌋₊, c n =
        ∑ n ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun n : ℕ => x ∈ Set.Icc ((n : ℝ) - H) n), c n := by
      rw [← Finset.sum_filter_of_ne (s := Finset.Icc (Nat.ceil x) ⌊x + H⌋₊)
          (p := minorS X H W) (fun n _ h => hcS n h),
        ← Finset.sum_filter_of_ne
          (s := (Finset.Icc 1 ⌊X⌋₊).filter (fun n : ℕ => x ∈ Set.Icc ((n : ℝ) - H) n))
          (p := minorS X H W) (fun n _ h => hcS n h)]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext n
      simp only [Finset.mem_filter, Finset.mem_Icc, Set.mem_Icc]
      refine and_congr_left fun hS => ?_
      have hn1 : 1 ≤ n := hS.1
      have hnX : n ≤ ⌊X⌋₊ := Nat.le_floor hS.2.1
      rw [Nat.ceil_le, Nat.le_floor_iff' (by omega : n ≠ 0)]
      constructor
      · rintro ⟨h3, h4⟩
        exact ⟨⟨hn1, hnX⟩, by linarith, h3⟩
      · rintro ⟨_, h3, h4⟩
        exact ⟨h4, by linarith⟩
    rw [h1, h2, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Set.indicator_apply]
    split_ifs with h
    · rfl
    · rw [mul_zero]
  have hint : ∀ n : ℕ, IntegrableOn θ (Set.Icc ((n : ℝ) - H) n) := by
    intro n
    exact Measure.integrableOn_of_bounded (M := 1)
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) hθm.aestronglyMeasurable
      (ae_of_all _ hθ)
  unfold minorIntegral
  simp_rw [hpt]
  rw [integral_finset_sum]
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [integral_indicator measurableSet_Icc, integral_mul_right, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : (n : ℝ) - H ≤ n)]
    unfold thetaWindow
    rw [hc, mul_comm]
  · intro n _
    exact (integrable_indicator_iff measurableSet_Icc).2 ((hint n).mul_const _)

private lemma reduce_reindex (S : Finset ℕ) (hS : ∀ p ∈ S, 0 < p) (N : ℕ) (F : ℕ → ℕ → ℂ) :
    ∑ n ∈ Finset.Icc 1 N, ∑ p ∈ S.filter (fun p => p ∣ n), F n p =
      ∑ p ∈ S, ∑ m ∈ Finset.Icc 1 (N / p), F (m * p) p := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Finset.sum_filter]
  have hp0 := hS p hp
  have himg : (Finset.Icc 1 N).filter (fun n => p ∣ n) =
      (Finset.Icc 1 (N / p)).image (fun m => m * p) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, hpn⟩
      exact ⟨n / p, ⟨Nat.div_pos (Nat.le_of_dvd h1 hpn) hp0, Nat.div_le_div_right h2⟩,
        Nat.div_mul_cancel hpn⟩
    · rintro ⟨m, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨Nat.mul_pos h1 hp0, (Nat.le_div_iff_mul_le hp0).1 h2⟩, Nat.dvd_mul_left p m⟩
  rw [himg, Finset.sum_image]
  intro a _ b _ h
  exact Nat.eq_of_mul_eq_mul_right hp0 h

set_option maxHeartbeats 1000000 in
theorem dyadic_reduction : DyadicReductionStatement := by
  refine ⟨2, by norm_num, ?_⟩
  intro X H W hs g hg hg1 α θ hθm hθ _
  have hX : (0 : ℝ) ≤ X := by linarith [hs.1]
  have hH : (0 : ℝ) ≤ H := by linarith [hs.2.1]
  have hW10 : (10 : ℝ) ≤ W := hs.2.2.1
  have hW : (0 : ℝ) ≤ W := by linarith
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌊X⌋₊ := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℕ,
      c = fun m => countPrimesIn (minorP1 W) (minorQ1 H W) m := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℕ → ℂ, F = fun n p =>
      if minorS' X H W n then
        g n * stdExp ((n : ℝ) * α) * thetaWindow H θ n *
          (((1 : ℝ) / ((if p ∣ n / p then (0 : ℝ) else 1) + (c (n / p) : ℝ)) : ℝ) : ℂ)
      else 0 := ⟨_, rfl⟩
  have hbook := dyadic_bookkeeping
  have hcover := hbook.2.1 H W hs.2.1 hW10 hs.2.2.2.1 hs.2.2.2.2.1
  have hblock := hbook.2.2 H W hs.2.1 hW10 hs.2.2.2.1 hs.2.2.2.2.1
  -- Ramaré identity
  have h1 : ∀ n ∈ Finset.Icc 1 N,
      (if minorS X H W n then g n * stdExp ((n : ℝ) * α) else 0) * thetaWindow H θ n =
        ∑ p ∈ (minorPrimes H W).filter (fun p => p ∣ n), F n p := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hnX : (n : ℝ) ≤ X :=
      le_trans (by exact_mod_cast (hN ▸ hn.2 : n ≤ ⌊X⌋₊)) (Nat.floor_le hX)
    have h2 : (if minorS X H W n then g n * stdExp ((n : ℝ) * α) else 0) * thetaWindow H θ n =
        g n * stdExp ((n : ℝ) * α) * thetaWindow H θ n *
          (((if minorS X H W n then (1 : ℝ) else 0) : ℝ) : ℂ) := by
      split_ifs <;> simp
    rw [h2, ramare_identity X H W hs n hn.1 hnX, hF, hc]
    by_cases hS' : minorS' X H W n
    · simp only [if_pos hS']
      rw [Complex.ofReal_sum, Finset.mul_sum]
    · simp only [if_neg hS', Complex.ofReal_zero, mul_zero, Finset.sum_const_zero]
  rw [reduce_integral_eq X H W hH g α θ hθm hθ, ← hN, Finset.sum_congr rfl h1,
    reduce_reindex _ (fun p hp => (Finset.mem_filter.1 hp).2.pos) N F]
  -- dyadic decomposition
  have hdisj : Set.PairwiseDisjoint (↑(dyadicActiveIndex H W) : Set ℕ)
      (fun j => dyadicBlockPrimes ((2 : ℝ) ^ j) (minorP1 W) (minorQ1 H W)) := by
    have key : ∀ j ∈ dyadicActiveIndex H W, ∀ k ∈ dyadicActiveIndex H W, j < k →
        ∀ p ∈ dyadicBlockPrimes ((2 : ℝ) ^ j) (minorP1 W) (minorQ1 H W),
          p ∉ dyadicBlockPrimes ((2 : ℝ) ^ k) (minorP1 W) (minorQ1 H W) := by
      intro j hj k hk hjk p hpj hpk
      have hj1 : 1 ≤ j := by
        unfold dyadicActiveIndex dyadicIndex at hj
        exact (Finset.mem_Icc.1 (Finset.mem_filter.1 hj).1).1
      obtain ⟨hpr, _, _, _, hhi⟩ := hblock j hj p hpj
      obtain ⟨_, _, _, hlo, _⟩ := hblock k hk p hpk
      have h3 : (2 : ℝ) * 2 ^ j ≤ 2 ^ k := by
        rw [← pow_succ']
        exact pow_le_pow_right₀ (by norm_num) hjk
      have h4 : (p : ℝ) = 2 ^ k := le_antisymm (hhi.trans h3) hlo
      have h5 : p = 2 ^ k := by exact_mod_cast h4
      have h6 := Nat.Prime.eq_one_of_pow (h5 ▸ hpr)
      omega
    intro j hj k hk hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hpj hpk
    rcases lt_or_gt_of_ne hne with h | h
    · exact key j hj k hk h p hpj hpk
    · exact key k hk j hj h p hpk hpj
  have hsplit : minorPrimes H W = (dyadicActiveIndex H W).biUnion
      (fun j => dyadicBlockPrimes ((2 : ℝ) ^ j) (minorP1 W) (minorQ1 H W)) := by
    ext p
    rw [← hcover p]
    unfold dyadicCover
    rfl
  rw [hsplit, Finset.sum_biUnion hdisj]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  -- a single block
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (2 : ℝ) ^ j := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Finset ℕ,
      B = dyadicBlockPrimes P (minorP1 W) (minorQ1 H W) := ⟨_, rfl⟩
  rw [← hP, ← hB]
  have hP0 : 0 < P := by rw [hP]; positivity
  have hP1 : 1 ≤ P := by rw [hP]; exact one_le_pow₀ (by norm_num)
  have hBmem : ∀ p ∈ B, p.Prime ∧ minorP1 W ≤ (p : ℝ) ∧ (p : ℝ) ≤ minorQ1 H W ∧
      P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * P := by
    intro p hp
    rw [hB, hP] at hp
    rw [hP]
    exact hblock j hj p hp
  -- the main term
  obtain ⟨τ, hτ⟩ : ∃ τ : ℕ → Prop, τ = fun m => ∀ i ∈ Finset.Icc 2 (minorJ X H W),
      ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ mrtP (minorP1 W) (minorQ1 H W) i ≤ (q : ℝ) ∧
        (q : ℝ) ≤ mrtQ (minorP1 W) (minorQ1 H W) i := ⟨_, rfl⟩
  obtain ⟨coef, hcoef⟩ : ∃ coef : ℕ → ℂ, coef = fun m =>
      if τ m then g m * (((1 : ℝ) / (1 + (c m : ℝ)) : ℝ) : ℂ) else 0 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℕ → ℂ, t = fun (m p : ℕ) =>
      g p * stdExp (((m : ℝ) * (p : ℝ)) * α) * thetaWindow H θ ((m : ℝ) * (p : ℝ)) := ⟨_, rfl⟩
  have hcoef1 : ∀ m : ℕ, 1 ≤ m → ‖coef m‖ ≤ 1 := by
    intro m hm
    rw [hcoef]
    dsimp only
    split_ifs
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have h3 : (1 : ℝ) / (1 + (c m : ℝ)) ≤ 1 := by
        have h4 : (0 : ℝ) ≤ (c m : ℝ) := Nat.cast_nonneg _
        rw [div_le_one (by linarith)]
        linarith
      exact mul_le_one₀ (hg1 m hm) (by positivity) h3
    · rw [norm_zero]
      exact zero_le_one
  -- the typical-factorization condition does not see the prime from the block
  have hS'iff : ∀ p ∈ B, ∀ m ∈ Finset.Icc 1 (N / p), (minorS' X H W (m * p) ↔ τ m) := by
    intro p hp m hm
    obtain ⟨hpr, hPp, hpQ, _, _⟩ := hBmem p hp
    rw [Finset.mem_Icc] at hm
    have hmpN : m * p ≤ N := (Nat.le_div_iff_mul_le hpr.pos).1 hm.2
    have hmpX : ((m * p : ℕ) : ℝ) ≤ X :=
      le_trans (by exact_mod_cast (hN ▸ hmpN : m * p ≤ ⌊X⌋₊)) (Nat.floor_le hX)
    have hmp1 : 1 ≤ m * p := Nat.mul_pos hm.1 hpr.pos
    have hlogW : 1 ≤ Real.log W := by
      refine (Real.le_log_iff_exp_le (by linarith)).2 ?_
      have := Real.exp_one_lt_d9
      linarith
    have hP1log : Real.log (minorP1 W) = 200 * Real.log W := by
      unfold minorP1
      rw [Real.log_pow]
      norm_num
    have hP1pos : 0 < minorP1 W := by
      unfold minorP1
      exact pow_pos (by linarith) _
    have hQ1pos : 0 < minorQ1 H W := lt_of_lt_of_le hP1pos (hPp.trans hpQ)
    have hlogP1 : 1 < Real.log (minorP1 W) := by
      rw [hP1log]
      linarith
    have hlogQ1 : 1 ≤ Real.log (minorQ1 H W) := by
      have := Real.log_le_log hP1pos (hPp.trans hpQ)
      linarith
    have hbig : ∀ i ∈ Finset.Icc 2 (minorJ X H W), ∀ q : ℕ,
        mrtP (minorP1 W) (minorQ1 H W) i ≤ (q : ℝ) → p < q := by
      intro i hi q hq
      rw [Finset.mem_Icc] at hi
      have h3 : (p : ℝ) < mrtP (minorP1 W) (minorQ1 H W) i := by
        unfold mrtP
        rw [if_neg (by omega)]
        refine lt_of_le_of_lt hpQ ?_
        rw [← Real.exp_log hQ1pos]
        refine Real.exp_lt_exp.2 ?_
        rw [Real.log_exp]
        have h4 : (1 : ℝ) ≤ (i : ℝ) ^ (4 * i) :=
          one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ i))
        have h5 : Real.log (minorQ1 H W) ≤ (Real.log (minorQ1 H W)) ^ (i - 1) := by
          have := pow_le_pow_right₀ hlogQ1 (show 1 ≤ i - 1 by omega)
          rwa [pow_one] at this
        have h6 : Real.log (minorQ1 H W) ≤
            (i : ℝ) ^ (4 * i) * (Real.log (minorQ1 H W)) ^ (i - 1) := by
          refine h5.trans (le_mul_of_one_le_left (pow_nonneg (by linarith) _) h4)
        calc Real.log (minorQ1 H W) < Real.log (minorQ1 H W) * Real.log (minorP1 W) :=
              lt_mul_of_one_lt_right (by linarith) hlogP1
          _ ≤ _ := mul_le_mul_of_nonneg_right h6 (by linarith)
      exact_mod_cast lt_of_lt_of_le h3 hq
    rw [hτ]
    constructor
    · rintro ⟨_, _, h3⟩ i hi
      obtain ⟨q, hq, hqd, hq1, hq2⟩ := h3 i hi
      have hpq := hbig i hi q hq1
      refine ⟨q, hq, ?_, hq1, hq2⟩
      rcases (Nat.Prime.dvd_mul hq).1 hqd with h | h
      · exact h
      · have := (Nat.prime_dvd_prime_iff_eq hq hpr).1 h
        omega
    · intro h3
      refine ⟨hmp1, hmpX, fun i hi => ?_⟩
      obtain ⟨q, hq, hqd, hq1, hq2⟩ := h3 i hi
      exact ⟨q, hq, Dvd.dvd.mul_right hqd p, hq1, hq2⟩
  obtain ⟨M, hM⟩ : ∃ M : ℂ,
      M = ∑ p ∈ B, ∑ m ∈ Finset.Icc 1 (N / p), coef m * t m p := ⟨_, rfl⟩
  -- the replacement error
  have herr : ‖(∑ p ∈ B, ∑ m ∈ Finset.Icc 1 (N / p), F (m * p) p) - M‖ ≤ 2 * (H * X / P) := by
    have hterm : ∀ p ∈ B, ∀ m ∈ Finset.Icc 1 (N / p),
        ‖F (m * p) p - coef m * t m p‖ ≤ if p ∣ m then H else 0 := by
      intro p hp m hm
      obtain ⟨hpr, hPp, hpQ, _, _⟩ := hBmem p hp
      have hm1 := (Finset.mem_Icc.1 hm).1
      have hiff := hS'iff p hp m hm
      have hdiv : m * p / p = m := Nat.mul_div_cancel m hpr.pos
      have hcast : ((m * p : ℕ) : ℝ) = (m : ℝ) * (p : ℝ) := by push_cast; rfl
      rw [hF, hcoef, ht]
      dsimp only
      rw [hdiv]
      by_cases hτm : τ m
      · rw [if_pos (hiff.2 hτm), if_pos hτm, hg.2 m p hm1 hpr.one_lt.le, hcast]
        have h3 : g m * g p * stdExp ((m : ℝ) * (p : ℝ) * α) *
              thetaWindow H θ ((m : ℝ) * (p : ℝ)) *
              (((1 : ℝ) / ((if p ∣ m then (0 : ℝ) else 1) + (c m : ℝ)) : ℝ) : ℂ) -
            g m * (((1 : ℝ) / (1 + (c m : ℝ)) : ℝ) : ℂ) *
              (g p * stdExp ((m : ℝ) * (p : ℝ) * α) * thetaWindow H θ ((m : ℝ) * (p : ℝ))) =
            (g m * g p * stdExp ((m : ℝ) * (p : ℝ) * α) *
              thetaWindow H θ ((m : ℝ) * (p : ℝ))) *
              (((1 : ℝ) / ((if p ∣ m then (0 : ℝ) else 1) + (c m : ℝ)) -
                1 / (1 + (c m : ℝ)) : ℝ) : ℂ) := by
          rw [Complex.ofReal_sub]
          ring
        rw [h3]
        by_cases hpm : p ∣ m
        · rw [if_pos hpm, if_pos hpm, zero_add]
          have hc1 : 1 ≤ c m := by
            rw [hc]
            dsimp only
            rw [reduce_countPrimesIn_eq]
            exact Finset.card_pos.2 ⟨p, Finset.mem_filter.2
              ⟨Nat.mem_primeFactors.2 ⟨hpr, hpm, by omega⟩, hPp, hpQ⟩⟩
          have hc1' : (1 : ℝ) ≤ (c m : ℝ) := by exact_mod_cast hc1
          have h4 : |1 / (c m : ℝ) - 1 / (1 + (c m : ℝ))| ≤ 1 := by
            have h5 : 1 / (1 + (c m : ℝ)) ≤ 1 / (c m : ℝ) :=
              one_div_le_one_div_of_le (by linarith) (by linarith)
            have h6 : 1 / (c m : ℝ) ≤ 1 := by
              rw [div_le_one (by linarith)]
              exact hc1'
            have h7 : 0 ≤ 1 / (1 + (c m : ℝ)) := by positivity
            rw [abs_of_nonneg (by linarith)]
            linarith
          have h8 : ‖g m * g p * stdExp ((m : ℝ) * (p : ℝ) * α) *
              thetaWindow H θ ((m : ℝ) * (p : ℝ))‖ ≤ H := by
            rw [norm_mul, norm_mul, norm_mul, reduce_norm_stdExp, mul_one]
            have h9 : ‖g m‖ * ‖g p‖ ≤ 1 :=
              mul_le_one₀ (hg1 m hm1) (norm_nonneg _) (hg1 p hpr.one_lt.le)
            have := mul_le_mul h9 (reduce_norm_window hH hθ ((m : ℝ) * (p : ℝ)))
              (norm_nonneg _) zero_le_one
            rwa [one_mul] at this
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have := mul_le_mul h8 h4 (abs_nonneg _) hH
          rwa [mul_one] at this
        · rw [if_neg hpm, if_neg hpm, sub_self, Complex.ofReal_zero, mul_zero, norm_zero]
      · rw [if_neg (fun h => hτm (hiff.1 h)), if_neg hτm, zero_mul, sub_zero, norm_zero]
        split_ifs
        · exact hH
        · exact le_rfl
    have hcount : ∀ p ∈ B, ∑ m ∈ Finset.Icc 1 (N / p), (if p ∣ m then H else 0) ≤
        H * (X / P / P) := by
      intro p hp
      obtain ⟨hpr, _, _, hPp, _⟩ := hBmem p hp
      have h3 : (Finset.Icc 1 (N / p)).filter (fun m => p ∣ m) =
          (Finset.Ioc 0 (N / p)).filter (fun m => p ∣ m) := by
        congr 1
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, h3,
        Nat.Ioc_filter_dvd_card_eq_div, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ hH
      have h4 : ((N : ℝ)) ≤ X := hN ▸ Nat.floor_le hX
      calc ((N / p / p : ℕ) : ℝ) ≤ ((N / p : ℕ) : ℝ) / (p : ℝ) := Nat.cast_div_le
        _ ≤ (N : ℝ) / (p : ℝ) / (p : ℝ) :=
            div_le_div_of_nonneg_right Nat.cast_div_le (Nat.cast_nonneg p)
        _ ≤ X / P / P := by
            have h5 : (N : ℝ) / (p : ℝ) ≤ X / P :=
              div_le_div₀ hX h4 hP0 hPp
            exact div_le_div₀ (div_nonneg hX hP0.le) h5 hP0 hPp
    have hBcard : (B.card : ℝ) ≤ 2 * P := by
      have h3 : B ⊆ Finset.Icc (2 ^ j) (2 ^ (j + 1)) := by
        intro p hp
        obtain ⟨_, _, _, h4, h5⟩ := hBmem p hp
        rw [hP] at h4 h5
        rw [← pow_succ'] at h5
        exact Finset.mem_Icc.2 ⟨by exact_mod_cast h4, by exact_mod_cast h5⟩
      have h6 := Finset.card_le_card h3
      rw [Nat.card_Icc] at h6
      have h7 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      have h8 : B.card ≤ 2 * 2 ^ j := by
        have h9 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ']
        omega
      have h10 : (B.card : ℝ) ≤ ((2 * 2 ^ j : ℕ) : ℝ) := by exact_mod_cast h8
      rw [hP]
      exact_mod_cast h10
    rw [hM, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have h11 : ∀ p ∈ B, ‖∑ m ∈ Finset.Icc 1 (N / p), F (m * p) p -
        ∑ m ∈ Finset.Icc 1 (N / p), coef m * t m p‖ ≤ H * (X / P / P) := by
      intro p hp
      rw [← Finset.sum_sub_distrib]
      exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (hterm p hp)).trans (hcount p hp))
    refine (Finset.sum_le_sum h11).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have h12 : 0 ≤ H * (X / P / P) :=
      mul_nonneg hH (div_nonneg (div_nonneg hX hP0.le) hP0.le)
    refine (mul_le_mul_of_nonneg_right hBcard h12).trans (le_of_eq ?_)
    field_simp
    ring
  -- the main term is bounded by `T_P`
  have hmain : ‖M‖ ≤ dyadicT X H W g α θ P := by
    have h3 : M = ∑ m ∈ Finset.Icc 1 ⌊X / P⌋₊, coef m * blockB X H g α θ B m := by
      have h4 : ∀ p ∈ B, ∑ m ∈ Finset.Icc 1 (N / p), coef m * t m p =
          ∑ m ∈ Finset.Icc 1 ⌊X / P⌋₊,
            if (m : ℝ) * (p : ℝ) ≤ X then coef m * t m p else 0 := by
        intro p hp
        obtain ⟨hpr, _, _, hPp, _⟩ := hBmem p hp
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext m
        rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc]
        have h5 : m ≤ N / p ↔ (m : ℝ) * (p : ℝ) ≤ X := by
          rw [Nat.le_div_iff_mul_le hpr.pos, hN, Nat.le_floor_iff hX]
          push_cast
          rfl
        constructor
        · rintro ⟨h6, h7⟩
          have h8 := h5.1 h7
          refine ⟨⟨h6, Nat.le_floor ?_⟩, h8⟩
          rw [le_div_iff₀ hP0]
          exact le_trans (mul_le_mul_of_nonneg_left hPp (Nat.cast_nonneg m)) h8
        · rintro ⟨⟨h6, _⟩, h8⟩
          exact ⟨h6, h5.2 h8⟩
      rw [hM, Finset.sum_congr rfl h4, Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      unfold blockB
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [ht]
      split_ifs
      · rfl
      · rw [mul_zero]
    rw [h3]
    unfold dyadicT
    rw [← hB]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hcoef1 m (Finset.mem_Icc.1 hm).1)
  have h13 := norm_le_norm_add_norm_sub' (∑ p ∈ B, ∑ m ∈ Finset.Icc 1 (N / p), F (m * p) p) M
  linarith

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MinorArc
