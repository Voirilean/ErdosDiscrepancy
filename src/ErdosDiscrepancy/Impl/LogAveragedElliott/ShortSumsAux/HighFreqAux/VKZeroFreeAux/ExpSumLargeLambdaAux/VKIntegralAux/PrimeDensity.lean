import Mathlib
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.VKIntegralAux.Section3Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux.PNTError

set_option maxHeartbeats 1600000

noncomputable section

open scoped BigOperators
open Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-!
# Short-interval prime density from the explicit PNT (Ford Lemma 2.1 input)

This module proves `VKPrimeDensityStatement` from the explicit prime number
theorem `halaszPNTError` (`ψ(x) = x + O(x / log² x)`):
1. `vk_prime_short_interval`: there exists `X₀ ≥ 1` such that for all `x ≥ X₀`
   and `1 / log x ≤ δ ≤ 1 / 2`, the interval `(x, (1 + δ)x]` contains at least
   `δ x / (2 log x)` primes.
2. `vk_prime_short_interval_k3`: for `k ≥ 129`, `1 / (3 log k) ≤ ω ≤ 1 / 2`,
   and `x ≥ max(X₀, exp(1.5 + 1.5 / ω), (200 / ω) k³ log k)`, the interval
   `(x, (1 + ω)x]` contains at least `8 k³` primes.
-/

/-- The bundled short-interval prime density statement consumed by Ford §3. -/
def VKPrimeDensityStatement : Prop :=
  ∃ X₀ : ℝ, 1 ≤ X₀ ∧
    (∀ x δ : ℝ, X₀ ≤ x → 1 / Real.log x ≤ δ → δ ≤ 1 / 2 →
      δ * x / (2 * Real.log x) ≤ (VKPi ((1 + δ) * x) : ℝ) - (VKPi x : ℝ)) ∧
    (∀ (k : ℕ) (ω x : ℝ), 129 ≤ k →
      1 / (3 * Real.log (k : ℝ)) ≤ ω → ω ≤ 1 / 2 →
      max X₀ (max (Real.exp (1.5 + 1.5 / ω))
        ((200 / ω) * (k : ℝ) ^ 3 * Real.log (k : ℝ))) ≤ x →
      8 * k ^ 3 ≤ VKPi ((1 + ω) * x) - VKPi x)

namespace PrimeDensityAux

/-- `VKPi y - VKPi x` equals the number of primes in `(⌊x⌋₊, ⌊y⌋₊]`. -/
lemma vkPi_sub_eq_card_filter_Ioc {x y : ℝ} (hxy : x ≤ y) :
    VKPi y - VKPi x = ((Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime).card := by
  have hfl : ⌊x⌋₊ ≤ ⌊y⌋₊ := Nat.floor_mono hxy
  simp only [VKPi, Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  have hunion : (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime ∪
      (Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime =
      (Finset.range (⌊y⌋₊ + 1)).filter Nat.Prime := by
    ext n
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    constructor
    · rintro (⟨h1, hp⟩ | ⟨⟨_, h2⟩, hp⟩)
      · exact ⟨by omega, hp⟩
      · exact ⟨by omega, hp⟩
    · rintro ⟨h1, hp⟩
      by_cases h2 : n < ⌊x⌋₊ + 1
      · exact Or.inl ⟨h2, hp⟩
      · exact Or.inr ⟨⟨by omega, by omega⟩, hp⟩
  have hdisj : Disjoint ((Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime)
      ((Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at h1 h2
    omega
  rw [← hunion, Finset.card_union_of_disjoint hdisj, Nat.add_sub_cancel_left]

/-- `VKPi` is monotone. -/
lemma vkPi_mono {x y : ℝ} (hxy : x ≤ y) : VKPi x ≤ VKPi y := by
  unfold VKPi
  exact Nat.monotone_primeCounting (Nat.floor_mono hxy)

/-- Sum of `Λ(n)` over `n ∈ (a, b]` equals `ψ(b) - ψ(a)`. -/
lemma sum_vonMangoldt_Ioc {a b : ℕ} (hab : a ≤ b) :
    ∑ n ∈ Finset.Ioc a b, ArithmeticFunction.vonMangoldt n =
      (∑ n ∈ Finset.Icc 1 b, ArithmeticFunction.vonMangoldt n) -
      (∑ n ∈ Finset.Icc 1 a, ArithmeticFunction.vonMangoldt n) := by
  have hunion : Finset.Icc 1 a ∪ Finset.Ioc a b = Finset.Icc 1 b := by
    ext n
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint (Finset.Icc 1 a) (Finset.Ioc a b) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
    omega
  rw [← hunion, Finset.sum_union hdisj]
  ring

/-- Upper bound on the prime-power (`k ≥ 2`) contribution to `ψ(N)`:
`∑_{1 ≤ n ≤ N, ¬ n.Prime} Λ(n) ≤ √N · log N`. -/
lemma sum_vonMangoldt_nonprime_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Prime),
      ArithmeticFunction.vonMangoldt n ≤ Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
  let S := (Finset.Icc 1 N).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)
  have hEq : ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Prime),
      ArithmeticFunction.vonMangoldt n =
      ∑ n ∈ S, ArithmeticFunction.vonMangoldt n := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro n hn
      simp only [S, Finset.mem_filter] at hn ⊢
      exact ⟨hn.1, hn.2.2⟩
    · intro n hn hnotS
      simp only [S, Finset.mem_filter] at hn hnotS
      have hnotpp : ¬ IsPrimePow n := fun hpp => hnotS ⟨hn.1, hpp, hn.2⟩
      simp [ArithmeticFunction.vonMangoldt_apply, hnotpp]
  rw [hEq]
  have hmaps : ∀ n ∈ S, n.minFac ∈ Finset.Icc 2 (Nat.sqrt N) := by
    intro n hn
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    obtain ⟨⟨_, hnN⟩, hpp, hnp⟩ := hn
    rw [isPrimePow_nat_iff] at hpp
    obtain ⟨p, k, hp, hkpos, hpk⟩ := hpp
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      rw [hk1, pow_one] at hpk
      exact hnp (hpk ▸ hp)
    have hmin : n.minFac = p := by
      rw [← hpk]
      have h1 : p ^ k ≠ 1 := by
        have := Nat.one_lt_pow (by omega : k ≠ 0) hp.one_lt
        omega
      have hdiv : (p ^ k).minFac ∣ p ^ k := Nat.minFac_dvd (p ^ k)
      have hmp : (p ^ k).minFac.Prime := Nat.minFac_prime h1
      have hdvd : (p ^ k).minFac ∣ p := hmp.dvd_of_dvd_pow hdiv
      exact (Nat.prime_dvd_prime_iff_eq hmp hp).mp hdvd
    rw [hmin]
    refine ⟨hp.two_le, Nat.le_sqrt.mpr ?_⟩
    calc p * p = p ^ 2 := by ring
      _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
      _ = n := hpk
      _ ≤ N := hnN
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber : ∀ p ∈ Finset.Icc 2 (Nat.sqrt N),
      ∑ n ∈ S.filter (fun n => n.minFac = p), ArithmeticFunction.vonMangoldt n ≤
        Real.log (N : ℝ) := by
    intro p hp
    rw [Finset.mem_Icc] at hp
    by_cases hprime : p.Prime
    · have hsub : S.filter (fun n => n.minFac = p) ⊆
          (Finset.Icc 2 (Nat.log p N)).image (fun k => p ^ k) := by
        intro n hn
        simp only [S, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image] at hn ⊢
        obtain ⟨⟨⟨_, hnN⟩, hpp, hnp⟩, hmin⟩ := hn
        rw [isPrimePow_nat_iff] at hpp
        obtain ⟨q, k, hq, hkpos, hqk⟩ := hpp
        have hk2 : 2 ≤ k := by
          by_contra hlt
          have hk1 : k = 1 := by omega
          rw [hk1, pow_one] at hqk
          exact hnp (hqk ▸ hq)
        have hqp : q = p := by
          have h1 : q ^ k ≠ 1 := by
            have := Nat.one_lt_pow (by omega : k ≠ 0) hq.one_lt
            omega
          have hmp : (q ^ k).minFac.Prime := Nat.minFac_prime h1
          have hdvd : (q ^ k).minFac ∣ q := hmp.dvd_of_dvd_pow (Nat.minFac_dvd (q ^ k))
          have heq : (q ^ k).minFac = q := (Nat.prime_dvd_prime_iff_eq hmp hq).mp hdvd
          rw [← hqk] at hmin
          exact heq.symm.trans hmin
        subst hqp
        refine ⟨k, ⟨hk2, ?_⟩, hqk⟩
        exact Nat.le_log_of_pow_le hprime.one_lt (hqk.symm ▸ hnN)
      have hterm : ∀ n ∈ S.filter (fun n => n.minFac = p),
          ArithmeticFunction.vonMangoldt n = Real.log (p : ℝ) := by
        intro n hn
        simp only [S, Finset.mem_filter] at hn
        rw [ArithmeticFunction.vonMangoldt_apply, if_pos hn.1.2.1, hn.2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      have hcard : (S.filter (fun n => n.minFac = p)).card ≤ Nat.log p N := by
        calc (S.filter (fun n => n.minFac = p)).card
            ≤ ((Finset.Icc 2 (Nat.log p N)).image (fun k => p ^ k)).card :=
              Finset.card_le_card hsub
          _ ≤ (Finset.Icc 2 (Nat.log p N)).card := Finset.card_image_le
          _ ≤ Nat.log p N := by
              rw [Nat.card_Icc]
              omega
      have hlogp_nn : 0 ≤ Real.log (p : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega))
      calc ((S.filter (fun n => n.minFac = p)).card : ℝ) * Real.log (p : ℝ)
          ≤ (Nat.log p N : ℝ) * Real.log (p : ℝ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hlogp_nn
        _ = Real.log ((p : ℝ) ^ (Nat.log p N)) := by rw [Real.log_pow]
        _ ≤ Real.log (N : ℝ) := by
            refine Real.log_le_log (pow_pos (by exact_mod_cast hprime.pos) _) ?_
            exact_mod_cast Nat.pow_log_le_self p (by omega : N ≠ 0)
    · have hempty : S.filter (fun n => n.minFac = p) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro n hn hmin
        simp only [S, Finset.mem_filter] at hn
        have hn1 : n ≠ 1 := by
          intro h1
          rw [h1] at hn
          exact not_isPrimePow_one hn.2.1
        have hmp : n.minFac.Prime := Nat.minFac_prime hn1
        rw [hmin] at hmp
        exact hprime hmp
      rw [hempty, Finset.sum_empty]
      exact Real.log_nonneg (by exact_mod_cast hN)
  calc ∑ p ∈ Finset.Icc 2 (Nat.sqrt N),
        ∑ n ∈ S.filter (fun n => n.minFac = p), ArithmeticFunction.vonMangoldt n
      ≤ ∑ _p ∈ Finset.Icc 2 (Nat.sqrt N), Real.log (N : ℝ) :=
        Finset.sum_le_sum hfiber
    _ = ((Finset.Icc 2 (Nat.sqrt N)).card : ℝ) * Real.log (N : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg (by exact_mod_cast hN))
        have hc : (Finset.Icc 2 (Nat.sqrt N)).card ≤ Nat.sqrt N := by
          rw [Nat.card_Icc]; omega
        calc ((Finset.Icc 2 (Nat.sqrt N)).card : ℝ)
            ≤ (Nat.sqrt N : ℝ) := by exact_mod_cast hc
          _ ≤ Real.sqrt (N : ℝ) := by
              rw [Real.le_sqrt (by positivity) (by positivity), sq]
              exact_mod_cast Nat.sqrt_le N

/-- Elementary bound `log x ≤ 8 * x ^ (1/8)` for `x > 0`. -/
lemma log_le_eight_rpow_one_eighth {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 8 * x ^ ((1 : ℝ) / 8) := by
  have h1 : Real.log (x ^ ((1 : ℝ) / 8)) ≤ x ^ ((1 : ℝ) / 8) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx _)
  rw [Real.log_rpow hx] at h1
  linarith

/-- Monotonicity of `t / log t` on `[e, ∞)`: if `Real.exp 1 ≤ y` and `y ≤ x`,
then `y / log y ≤ x / log x`. -/
lemma div_log_mono {y x : ℝ} (hy : Real.exp 1 ≤ y) (hyx : y ≤ x) :
    y / Real.log y ≤ x / Real.log x := by
  have hy_pos : 0 < y := lt_of_lt_of_le (Real.exp_pos 1) hy
  have hx_pos : 0 < x := lt_of_lt_of_le hy_pos hyx
  have hly_ge : 1 ≤ Real.log y := by
    have := Real.log_le_log (Real.exp_pos 1) hy
    rwa [Real.log_exp] at this
  have hly_pos : 0 < Real.log y := by linarith
  have hlx_pos : 0 < Real.log x := lt_of_lt_of_le hly_pos (Real.log_le_log hy_pos hyx)
  have hlog_div : Real.log (x / y) ≤ x / y - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hx_pos hy_pos)
  rw [Real.log_div hx_pos.ne' hy_pos.ne'] at hlog_div
  have hxy_sub_nn : 0 ≤ x / y - 1 := by
    rw [sub_nonneg, one_le_div hy_pos]
    exact hyx
  have hmul : x / y - 1 ≤ (x / y - 1) * Real.log y :=
    le_mul_of_one_le_right hxy_sub_nn hly_ge
  have hlogx_le : Real.log x ≤ (x / y) * Real.log y := by linarith
  rw [div_le_div_iff₀ hly_pos hlx_pos]
  have h1 : y * Real.log x ≤ y * ((x / y) * Real.log y) :=
    mul_le_mul_of_nonneg_left hlogx_le hy_pos.le
  have h2 : y * ((x / y) * Real.log y) = x * Real.log y := by
    field_simp
  linarith

end PrimeDensityAux

open PrimeDensityAux

/-- Short-interval prime density from `halaszPNTError` (Ford Lemma 2.1 input). -/
theorem vk_prime_short_interval :
    ∃ X₀ : ℝ, 1 ≤ X₀ ∧
      ∀ x δ : ℝ, X₀ ≤ x → 1 / Real.log x ≤ δ → δ ≤ 1 / 2 →
        δ * x / (2 * Real.log x) ≤ (VKPi ((1 + δ) * x) : ℝ) - (VKPi x : ℝ) := by
  obtain ⟨C, hC_pos, hPNT⟩ :=
    ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux.halaszPNTError
  refine ⟨max (Real.exp (25 * C + 4)) ((2000 : ℝ) ^ 4), ?_, ?_⟩
  · exact le_trans (by norm_num : (1 : ℝ) ≤ (2000 : ℝ) ^ 4) (le_max_right _ _)
  · intro x δ hx hδ_lo hδ_hi
    have hx_exp : Real.exp (25 * C + 4) ≤ x := le_trans (le_max_left _ _) hx
    have hx_pow : (2000 : ℝ) ^ 4 ≤ x := le_trans (le_max_right _ _) hx
    have hx_ge3 : (3 : ℝ) ≤ x := by linarith [show (3 : ℝ) ≤ (2000 : ℝ) ^ 4 by norm_num]
    have hx_pos : 0 < x := by linarith
    have hlx_ge : 25 * C + 4 ≤ Real.log x := by
      have := Real.log_le_log (Real.exp_pos _) hx_exp
      rwa [Real.log_exp] at this
    have hlx_ge4 : 4 ≤ Real.log x := by linarith
    have hlx_pos : 0 < Real.log x := by linarith
    have hδ_pos : 0 < δ := lt_of_lt_of_le (div_pos one_pos hlx_pos) hδ_lo
    set y : ℝ := (1 + δ) * x with hy_def
    have hxy : x ≤ y := by nlinarith
    have hy_le : y ≤ (3 / 2 : ℝ) * x := by nlinarith
    have hy_ge3 : (3 : ℝ) ≤ y := le_trans hx_ge3 hxy
    have hy_pos : 0 < y := by linarith
    have hly_ge_lx : Real.log x ≤ Real.log y := Real.log_le_log hx_pos hxy
    have hly_pos : 0 < Real.log y := lt_of_lt_of_le hlx_pos hly_ge_lx
    have hly_le : Real.log y ≤ (5 / 4 : ℝ) * Real.log x := by
      have h1 : Real.log y = Real.log (1 + δ) + Real.log x := by
        rw [hy_def, Real.log_mul (by linarith) hx_pos.ne']
      have h2 : Real.log (1 + δ) ≤ δ := by
        have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + δ)
        linarith
      linarith
    -- Step 1: Lower bound on ψ(y) - ψ(x) from halaszPNTError
    have hPNTx := hPNT x hx_ge3
    have hPNTy := hPNT y hy_ge3
    rw [abs_le] at hPNTx hPNTy
    have hψ_diff : δ * x - (5 / 2 : ℝ) * C * x / (Real.log x) ^ 2 ≤
        (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ArithmeticFunction.vonMangoldt n) -
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n) := by
      have herr_y : C * y / (Real.log y) ^ 2 ≤ (3 / 2 : ℝ) * C * x / (Real.log x) ^ 2 := by
        have hsq : (Real.log x) ^ 2 ≤ (Real.log y) ^ 2 :=
          pow_le_pow_left₀ hlx_pos.le hly_ge_lx 2
        calc C * y / (Real.log y) ^ 2
            ≤ C * y / (Real.log x) ^ 2 :=
              div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hlx_pos) hsq
          _ ≤ C * ((3 / 2 : ℝ) * x) / (Real.log x) ^ 2 := by
              refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
              exact mul_le_mul_of_nonneg_left hy_le hC_pos.le
          _ = (3 / 2 : ℝ) * C * x / (Real.log x) ^ 2 := by ring
      have hy_sub : y - x = δ * x := by rw [hy_def]; ring
      have hsum_err : (3 / 2 : ℝ) * C * x / (Real.log x) ^ 2 + C * x / (Real.log x) ^ 2 =
          (5 / 2 : ℝ) * C * x / (Real.log x) ^ 2 := by ring
      linarith
    -- Step 2: Split ψ(y) - ψ(x) into primes and non-primes in (⌊x⌋₊, ⌊y⌋₊]
    have hfl : ⌊x⌋₊ ≤ ⌊y⌋₊ := Nat.floor_mono hxy
    have hsum_Ioc := sum_vonMangoldt_Ioc hfl
    have hsplit : ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, ArithmeticFunction.vonMangoldt n =
        (∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime,
          ArithmeticFunction.vonMangoldt n) +
        (∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter (fun n => ¬ n.Prime),
          ArithmeticFunction.vonMangoldt n) := by
      rw [Finset.sum_filter_add_sum_filter_not]
    -- Step 3: Upper bound on prime contribution
    have hprime_ub :
        ∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime,
          ArithmeticFunction.vonMangoldt n ≤
        ((VKPi y : ℝ) - (VKPi x : ℝ)) * Real.log y := by
      have hterm : ∀ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime,
          ArithmeticFunction.vonMangoldt n ≤ Real.log y := by
        intro n hn
        simp only [Finset.mem_filter, Finset.mem_Ioc] at hn
        rw [ArithmeticFunction.vonMangoldt_apply_prime hn.2]
        refine Real.log_le_log (by exact_mod_cast hn.2.pos) ?_
        exact le_trans (by exact_mod_cast hn.1.2 : (n : ℝ) ≤ (⌊y⌋₊ : ℝ))
          (Nat.floor_le hy_pos.le)
      calc ∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime,
            ArithmeticFunction.vonMangoldt n
          ≤ ∑ _n ∈ (Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime, Real.log y :=
            Finset.sum_le_sum hterm
        _ = (((Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime).card : ℝ) * Real.log y := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((VKPi y : ℝ) - (VKPi x : ℝ)) * Real.log y := by
            rw [← vkPi_sub_eq_card_filter_Ioc hxy, Nat.cast_sub (vkPi_mono hxy)]
    -- Step 4: Upper bound on non-prime contribution
    have hfl_y_pos : 1 ≤ ⌊y⌋₊ := (Nat.one_le_floor_iff y).mpr (by linarith)
    have hnonprime_ub :
        ∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter (fun n => ¬ n.Prime),
          ArithmeticFunction.vonMangoldt n ≤ Real.sqrt y * Real.log y := by
      have hsub : (Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter (fun n => ¬ n.Prime) ⊆
          (Finset.Icc 1 ⌊y⌋₊).filter (fun n => ¬ n.Prime) := by
        intro n hn
        simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hn ⊢
        exact ⟨⟨by omega, hn.1.2⟩, hn.2⟩
      calc ∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter (fun n => ¬ n.Prime),
            ArithmeticFunction.vonMangoldt n
          ≤ ∑ n ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun n => ¬ n.Prime),
            ArithmeticFunction.vonMangoldt n :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
        _ ≤ Real.sqrt (⌊y⌋₊ : ℝ) * Real.log (⌊y⌋₊ : ℝ) :=
            sum_vonMangoldt_nonprime_le ⌊y⌋₊ hfl_y_pos
        _ ≤ Real.sqrt y * Real.log y := by
            have hfy : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy_pos.le
            have hfy_pos : (0 : ℝ) < (⌊y⌋₊ : ℝ) := by exact_mod_cast hfl_y_pos
            exact mul_le_mul (Real.sqrt_le_sqrt hfy)
              (Real.log_le_log hfy_pos hfy)
              (Real.log_nonneg (by exact_mod_cast hfl_y_pos))
              (Real.sqrt_nonneg y)
    -- Step 5: Combine and divide by log y
    have hcomb : δ * x - (5 / 2 : ℝ) * C * x / (Real.log x) ^ 2 -
        Real.sqrt y * Real.log y ≤ ((VKPi y : ℝ) - (VKPi x : ℝ)) * Real.log y := by
      linarith
    -- Error term 1: (5/2) C x / (log x)^2 ≤ (1/10) δ x * (log y / log x)
    have herr1 : (5 / 2 : ℝ) * C * x / (Real.log x) ^ 2 ≤
        (1 / 10 : ℝ) * (δ * x / Real.log x) * Real.log y := by
      have h1 : (5 / 2 : ℝ) * C ≤ (1 / 10 : ℝ) * Real.log x := by linarith
      have h2 : (5 / 2 : ℝ) * C * x / (Real.log x) ^ 2 ≤
          ((1 / 10 : ℝ) * Real.log x) * x / (Real.log x) ^ 2 := by
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
        exact mul_le_mul_of_nonneg_right h1 hx_pos.le
      have h3 : ((1 / 10 : ℝ) * Real.log x) * x / (Real.log x) ^ 2 =
          (1 / 10 : ℝ) * (x / Real.log x) := by
        field_simp; ring
      have h4 : (1 / 10 : ℝ) * (x / Real.log x) ≤
          (1 / 10 : ℝ) * (δ * x / Real.log x) * Real.log y := by
        have hδy : 1 ≤ δ * Real.log y := by
          calc (1 : ℝ) = (1 / Real.log x) * Real.log x := by field_simp
            _ ≤ δ * Real.log y :=
              mul_le_mul hδ_lo hly_ge_lx hlx_pos.le hδ_pos.le
        have hnn : 0 ≤ (1 / 10 : ℝ) * (x / Real.log x) := by positivity
        calc (1 / 10 : ℝ) * (x / Real.log x)
            = (1 / 10 : ℝ) * (x / Real.log x) * 1 := by ring
          _ ≤ (1 / 10 : ℝ) * (x / Real.log x) * (δ * Real.log y) :=
              mul_le_mul_of_nonneg_left hδy hnn
          _ = (1 / 10 : ℝ) * (δ * x / Real.log x) * Real.log y := by ring
      linarith
    -- Error term 2: sqrt y ≤ (1/10) * (δ x / log x)
    have herr2 : Real.sqrt y ≤ (1 / 10 : ℝ) * (δ * x / Real.log x) := by
      have hx14_ge : (2000 : ℝ) ≤ x ^ ((1 : ℝ) / 4) := by
        have h := Real.rpow_le_rpow (by positivity) hx_pow (by positivity : (0 : ℝ) ≤ 1 / 4)
        have h2000 : ((2000 : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) = 2000 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
        linarith
      have hlog_sq : (Real.log x) ^ 2 ≤ 64 * x ^ ((1 : ℝ) / 4) := by
        have hl8 := log_le_eight_rpow_one_eighth hx_pos
        have hsq := pow_le_pow_left₀ hlx_pos.le hl8 2
        have hrpow : (x ^ ((1 : ℝ) / 8)) ^ 2 = x ^ ((1 : ℝ) / 4) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
          norm_num
        rw [mul_pow, hrpow] at hsq
        linarith
      have hsqrt_y : Real.sqrt y ≤ 2 * Real.sqrt x := by
        calc Real.sqrt y ≤ Real.sqrt (4 * x) := Real.sqrt_le_sqrt (by linarith)
          _ = Real.sqrt 4 * Real.sqrt x := Real.sqrt_mul (by norm_num) x
          _ = 2 * Real.sqrt x := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hsqrt_eq : Real.sqrt x = x ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow x
      have hx_14_sq : x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 4) = x ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_add hx_pos]
        norm_num
      have h20 : 20 * (Real.log x) ^ 2 ≤ Real.sqrt x := by
        have h1 : 20 * (Real.log x) ^ 2 ≤ 1280 * x ^ ((1 : ℝ) / 4) := by linarith
        have h2 : 1280 * x ^ ((1 : ℝ) / 4) ≤ 2000 * x ^ ((1 : ℝ) / 4) := by
          have : 0 ≤ x ^ ((1 : ℝ) / 4) := Real.rpow_nonneg hx_pos.le _
          linarith
        have h3 : 2000 * x ^ ((1 : ℝ) / 4) ≤ x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_right hx14_ge (Real.rpow_nonneg hx_pos.le _)
        rw [hsqrt_eq]
        linarith
      have hbase : Real.sqrt y ≤ (1 / 10 : ℝ) * (x / (Real.log x) ^ 2) := by
        rw [mul_div_assoc', le_div_iff₀ (sq_pos_of_pos hlx_pos)]
        have h1 : Real.sqrt y * (Real.log x) ^ 2 ≤ (2 * Real.sqrt x) * (Real.log x) ^ 2 :=
          mul_le_mul_of_nonneg_right hsqrt_y (sq_nonneg _)
        have h2 : (2 * Real.sqrt x) * (Real.log x) ^ 2 =
            (1 / 10 : ℝ) * Real.sqrt x * (20 * (Real.log x) ^ 2) := by ring
        have h3 : (1 / 10 : ℝ) * Real.sqrt x * (20 * (Real.log x) ^ 2) ≤
            (1 / 10 : ℝ) * Real.sqrt x * Real.sqrt x :=
          mul_le_mul_of_nonneg_left h20 (by positivity)
        have h4 : (1 / 10 : ℝ) * Real.sqrt x * Real.sqrt x = (1 / 10 : ℝ) * x := by
          rw [mul_assoc, Real.mul_self_sqrt hx_pos.le]
        linarith
      have hstep : (1 / 10 : ℝ) * (x / (Real.log x) ^ 2) ≤
          (1 / 10 : ℝ) * (δ * x / Real.log x) := by
        have h1 : x / (Real.log x) ^ 2 = (1 / Real.log x) * (x / Real.log x) := by
          field_simp; left; ring
        have h2 : δ * x / Real.log x = δ * (x / Real.log x) := by ring
        rw [h1, h2]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hδ_lo (by positivity)) (by norm_num)
      linarith
    have herr2' : Real.sqrt y * Real.log y ≤
        (1 / 10 : ℝ) * (δ * x / Real.log x) * Real.log y :=
      mul_le_mul_of_nonneg_right herr2 hly_pos.le
    -- Main term: (4/5) * (δ x / log x) * log y ≤ δ x
    have hmain : (4 / 5 : ℝ) * (δ * x / Real.log x) * Real.log y ≤ δ * x := by
      have h1 : (4 / 5 : ℝ) * (δ * x / Real.log x) * Real.log y ≤
          (4 / 5 : ℝ) * (δ * x / Real.log x) * ((5 / 4 : ℝ) * Real.log x) :=
        mul_le_mul_of_nonneg_left hly_le (by positivity)
      have h2 : (4 / 5 : ℝ) * (δ * x / Real.log x) * ((5 / 4 : ℝ) * Real.log x) = δ * x := by
        field_simp
      linarith
    have hfinal_mul : (δ * x / (2 * Real.log x)) * Real.log y ≤
        ((VKPi y : ℝ) - (VKPi x : ℝ)) * Real.log y := by
      have hhalf : (δ * x / (2 * Real.log x)) * Real.log y =
          (1 / 2 : ℝ) * (δ * x / Real.log x) * Real.log y := by ring
      have hnn : 0 ≤ (δ * x / Real.log x) * Real.log y := by positivity
      rw [hhalf]
      linarith
    exact le_of_mul_le_mul_right hfinal_mul hly_pos

/-- Corollary in the exact form consumed by `VKLemma32Statement` / `VKLemma34Statement`:
for `k ≥ 129`, `1/(3 log k) ≤ ω ≤ 1/2`, and
`x ≥ max(X₀, exp(1.5 + 1.5/ω), (200/ω) k³ log k)`,
the interval `(x, (1 + ω)x]` contains at least `8 k³` primes. -/
theorem vk_prime_short_interval_k3
    {X₀ : ℝ}
    (hbase : ∀ x δ : ℝ, X₀ ≤ x → 1 / Real.log x ≤ δ → δ ≤ 1 / 2 →
      δ * x / (2 * Real.log x) ≤ (VKPi ((1 + δ) * x) : ℝ) - (VKPi x : ℝ))
    (k : ℕ) (ω x : ℝ) (hk : 129 ≤ k)
    (hω_lo : 1 / (3 * Real.log (k : ℝ)) ≤ ω) (hω_hi : ω ≤ 1 / 2)
    (hx : max X₀ (max (Real.exp (1.5 + 1.5 / ω))
      ((200 / ω) * (k : ℝ) ^ 3 * Real.log (k : ℝ))) ≤ x) :
    8 * k ^ 3 ≤ VKPi ((1 + ω) * x) - VKPi x := by
  have hk_real : (129 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hlogk_ge1 : 1 ≤ Real.log (k : ℝ) := by
    have he3 : Real.exp 1 ≤ (k : ℝ) := le_trans Real.exp_one_lt_d9.le (by linarith)
    have := Real.log_le_log (Real.exp_pos 1) he3
    rwa [Real.log_exp] at this
  have hlogk_pos : 0 < Real.log (k : ℝ) := by linarith
  have hω_pos : 0 < ω := lt_of_lt_of_le (by positivity) hω_lo
  have hx_X0 : X₀ ≤ x := le_trans (le_max_left _ _) hx
  have hx_exp : Real.exp (1.5 + 1.5 / ω) ≤ x :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hx)
  set y : ℝ := (200 / ω) * (k : ℝ) ^ 3 * Real.log (k : ℝ) with hy_def
  have hx_y : y ≤ x :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hx)
  have hlogx_ge : 1.5 + 1.5 / ω ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hx_exp
    rwa [Real.log_exp] at this
  have h1_div_logx : 1 / Real.log x ≤ ω := by
    have hlx_pos : 0 < Real.log x := by
      have : 0 < 1.5 / ω := by positivity
      linarith
    rw [div_le_iff₀ hlx_pos]
    have h1 : (1 : ℝ) < 1.5 * ω + 1.5 := by linarith
    have h2 : ω * (1.5 + 1.5 / ω) = 1.5 * ω + 1.5 := by field_simp
    have h3 : ω * (1.5 + 1.5 / ω) ≤ ω * Real.log x :=
      mul_le_mul_of_nonneg_left hlogx_ge hω_pos.le
    linarith
  have hpi := hbase x ω hx_X0 h1_div_logx hω_hi
  -- Lower bound y ≥ exp 1
  have hy_ge_e : Real.exp 1 ≤ y := by
    have h200 : (400 : ℝ) ≤ 200 / ω := by
      rw [le_div_iff₀ hω_pos]
      linarith
    have hk3 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ (by linarith)
    have hy400 : (400 : ℝ) ≤ y := by
      rw [hy_def]
      calc (400 : ℝ) = 400 * 1 * 1 := by ring
        _ ≤ (200 / ω) * (k : ℝ) ^ 3 * Real.log (k : ℝ) :=
            mul_le_mul (mul_le_mul h200 hk3 (by positivity) (by positivity))
              hlogk_ge1 (by positivity) (by positivity)
    exact le_trans Real.exp_one_lt_d9.le (by linarith)
  have hy_pos : 0 < y := lt_of_lt_of_le (Real.exp_pos 1) hy_ge_e
  have hlogy_pos : 0 < Real.log y := by
    have := Real.log_le_log (Real.exp_pos 1) hy_ge_e
    rw [Real.log_exp] at this
    linarith
  -- Upper bound y ≤ k^7, so log y ≤ 7 log k
  have hy_le_k7 : y ≤ (k : ℝ) ^ 7 := by
    have h1 : 200 / ω ≤ 600 * Real.log (k : ℝ) := by
      rw [div_le_iff₀ hω_pos]
      have hmul := mul_le_mul_of_nonneg_left hω_lo (show (0 : ℝ) ≤ 600 * Real.log (k : ℝ) by positivity)
      have hsimp : 600 * Real.log (k : ℝ) * (1 / (3 * Real.log (k : ℝ))) = 200 := by
        field_simp; ring
      linarith
    have hlogk_le_k : Real.log (k : ℝ) ≤ (k : ℝ) :=
      le_trans (Real.log_le_sub_one_of_pos hk_pos) (by linarith)
    have h600 : (600 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    rw [hy_def]
    calc (200 / ω) * (k : ℝ) ^ 3 * Real.log (k : ℝ)
        ≤ (600 * Real.log (k : ℝ)) * (k : ℝ) ^ 3 * Real.log (k : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ hlogk_pos.le
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 600 * (k : ℝ) ^ 3 * (Real.log (k : ℝ)) ^ 2 := by ring
      _ ≤ (k : ℝ) ^ 2 * (k : ℝ) ^ 3 * (k : ℝ) ^ 2 := by
          refine mul_le_mul ?_ (pow_le_pow_left₀ hlogk_pos.le hlogk_le_k 2)
            (sq_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right h600 (by positivity)
      _ = (k : ℝ) ^ 7 := by ring
  have hlogy_le : Real.log y ≤ 7 * Real.log (k : ℝ) := by
    calc Real.log y ≤ Real.log ((k : ℝ) ^ 7) := Real.log_le_log hy_pos hy_le_k7
      _ = 7 * Real.log (k : ℝ) := by rw [Real.log_pow]; norm_num
  -- Use monotonicity of t / log t: y / log y ≤ x / log x
  have hmono := div_log_mono hy_ge_e hx_y
  -- Show 8 * k^3 ≤ ω * y / (2 * log y) ≤ ω * x / (2 * log x)
  have h8k3_le : (8 * (k : ℝ) ^ 3) ≤ ω * x / (2 * Real.log x) := by
    have hstep1 : 8 * (k : ℝ) ^ 3 ≤ ω * y / (2 * Real.log y) := by
      rw [le_div_iff₀ (by positivity : 0 < 2 * Real.log y)]
      have hωy : ω * y = 200 * (k : ℝ) ^ 3 * Real.log (k : ℝ) := by
        rw [hy_def]; field_simp
      rw [hωy]
      have h1 : 8 * (k : ℝ) ^ 3 * (2 * Real.log y) ≤
          8 * (k : ℝ) ^ 3 * (2 * (7 * Real.log (k : ℝ))) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h2 : 8 * (k : ℝ) ^ 3 * (2 * (7 * Real.log (k : ℝ))) =
          112 * (k : ℝ) ^ 3 * Real.log (k : ℝ) := by ring
      have h3 : 0 ≤ (k : ℝ) ^ 3 * Real.log (k : ℝ) := by positivity
      linarith
    have hstep2 : ω * y / (2 * Real.log y) ≤ ω * x / (2 * Real.log x) := by
      have e1 : ω * y / (2 * Real.log y) = (ω / 2) * (y / Real.log y) := by ring
      have e2 : ω * x / (2 * Real.log x) = (ω / 2) * (x / Real.log x) := by ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_left hmono (by positivity)
    exact le_trans hstep1 hstep2
  have hreal_bound : ((8 * k ^ 3 : ℕ) : ℝ) ≤ ((VKPi ((1 + ω) * x) - VKPi x : ℕ) : ℝ) := by
    rw [Nat.cast_sub (vkPi_mono (by nlinarith : x ≤ (1 + ω) * x))]
    push_cast
    exact le_trans h8k3_le hpi
  exact_mod_cast hreal_bound

/-- Main theorem for card `M02D6C2A1CAD`: short-interval prime density from the
explicit PNT. -/
theorem vk_primeDensity : VKPrimeDensityStatement := by
  obtain ⟨X₀, hX₀, hbase⟩ := vk_prime_short_interval
  exact ⟨X₀, hX₀, hbase, fun k ω x hk hω_lo hω_hi hx =>
    vk_prime_short_interval_k3 hbase k ω x hk hω_lo hω_hi hx⟩

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
