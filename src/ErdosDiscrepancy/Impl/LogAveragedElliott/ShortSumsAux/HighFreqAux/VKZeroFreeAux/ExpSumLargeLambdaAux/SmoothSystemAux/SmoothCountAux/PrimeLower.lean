import Mathlib
import SelbergSieve.Impl.GreenTao.ChenCount.SiftedLower.SieveDensity.MertensFirst
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.Defs

/-!
# Elementary Chebyshev bounds for the functions `θ`, `ψ` and `π`

This file provides explicit elementary bounds for Chebyshev's functions
`θ(N) = ∑_{p ≤ N} log p`, `ψ(N) = ∑_{p^k ≤ N} log p` and the prime counting
function `π(N) = #{p ≤ N}`.  The bounds are proved by the classical elementary
route (central binomial coefficients, Kummer's theorem and `ψ - θ ≤ √N log N`)
and are used downstream in Ford's Lemma 2.3 and inequality (4.11).

The file implements §2 of `docs/shared/notes/M02D6C2A1CBB-maintenance-plan.md`
(card `FIX_M02D6C2A1CBB_PI`).
-/

noncomputable section

open scoped BigOperators Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-! ## The Chebyshev functions `θ` and `ψ` -/

/-- Chebyshev's first function `θ(N) = ∑_{p ≤ N} log p`. -/
noncomputable def vkTheta (N : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ)

/-- Chebyshev's second function `ψ(N) = ∑_{p^k ≤ N} log p`, written as
`∑_{p ≤ N} ⌊log_p N⌋ log p`. -/
noncomputable def vkPsi (N : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (Nat.log p N : ℝ) * Real.log (p : ℝ)

/-- `vkTheta` is definitionally Selberg's `chebyshevTheta`. -/
theorem vkTheta_eq_chebyshevTheta (N : ℕ) :
    vkTheta N = Selberg.SieveDensity.chebyshevTheta N := rfl

/-- `log p ≥ 0` for a prime `p`. -/
private lemma prime_log_nonneg {p : ℕ} (hp : Nat.Prime p) : 0 ≤ Real.log (p : ℝ) :=
  Real.log_nonneg (by exact_mod_cast hp.one_lt.le)

theorem vkTheta_nonneg (N : ℕ) : 0 ≤ vkTheta N := by
  unfold vkTheta
  exact Finset.sum_nonneg fun p hp => prime_log_nonneg (Finset.mem_filter.mp hp).2

theorem vkTheta_mono {M N : ℕ} (h : M ≤ N) : vkTheta M ≤ vkTheta N := by
  unfold vkTheta
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, le_trans hp.1.2 h⟩, hp.2⟩
  · intro p hpN _
    exact prime_log_nonneg (Finset.mem_filter.mp hpN).2

theorem vkPsi_nonneg (N : ℕ) : 0 ≤ vkPsi N := by
  unfold vkPsi
  exact Finset.sum_nonneg fun p hp =>
    mul_nonneg (Nat.cast_nonneg _) (prime_log_nonneg (Finset.mem_filter.mp hp).2)

theorem vkPsi_mono {M N : ℕ} (h : M ≤ N) : vkPsi M ≤ vkPsi N := by
  unfold vkPsi
  have hsub : (Finset.Icc 1 M).filter Nat.Prime ⊆ (Finset.Icc 1 N).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, le_trans hp.1.2 h⟩, hp.2⟩
  calc ∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime, (Nat.log p M : ℝ) * Real.log (p : ℝ)
      ≤ ∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime, (Nat.log p N : ℝ) * Real.log (p : ℝ) := by
        refine Finset.sum_le_sum ?_
        intro p hp
        have hpPrime : Nat.Prime p := (Finset.mem_filter.mp hp).2
        refine mul_le_mul_of_nonneg_right ?_ (prime_log_nonneg hpPrime)
        exact_mod_cast Nat.log_mono_right (b := p) h
    _ ≤ ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (Nat.log p N : ℝ) * Real.log (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hpN _ =>
          mul_nonneg (Nat.cast_nonneg _) (prime_log_nonneg (Finset.mem_filter.mp hpN).2))

/-! ## Upper bounds for `θ` -/

/-- Chebyshev's elementary upper bound `θ(N) ≤ N log 4` (Erdős's proof). -/
theorem vkTheta_le (N : ℕ) : vkTheta N ≤ (N : ℝ) * Real.log 4 :=
  Selberg.SieveDensity.chebyshevTheta_le N

/-- `θ(N) ≤ π(N) log N` for `N ≥ 2`. -/
theorem vkTheta_le_card_mul_log (N : ℕ) (hN : 2 ≤ N) :
    vkTheta N ≤ (((Finset.Icc 1 N).filter Nat.Prime).card : ℝ) * Real.log (N : ℝ) := by
  unfold vkTheta
  calc ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ)
      ≤ ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (N : ℝ) := by
        refine Finset.sum_le_sum ?_
        intro p hp
        obtain ⟨hpIcc, hpPrime⟩ := Finset.mem_filter.mp hp
        have hpN : p ≤ N := (Finset.mem_Icc.mp hpIcc).2
        have hppos : 0 < (p : ℝ) := by exact_mod_cast hpPrime.pos
        have hNpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
        exact Real.log_le_log hppos (by exact_mod_cast hpN)
    _ = (((Finset.Icc 1 N).filter Nat.Prime).card : ℝ) * Real.log (N : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-! ## Binomial coefficient estimates -/

/-- `4^n ≤ (2n+1) C(2n,n)`: the central binomial coefficient is the largest
binomial coefficient. -/
private lemma four_pow_le_two_mul_add_one_mul_choose (n : ℕ) :
    4 ^ n ≤ (2 * n + 1) * Nat.choose (2 * n) n := by
  have hsum := Nat.sum_range_choose (2 * n)
  have hle : ∑ m ∈ Finset.range (2 * n + 1), Nat.choose (2 * n) m ≤
      (2 * n + 1) * Nat.choose (2 * n) n := by
    calc ∑ m ∈ Finset.range (2 * n + 1), Nat.choose (2 * n) m
        ≤ ∑ _m ∈ Finset.range (2 * n + 1), Nat.choose (2 * n) n := by
          refine Finset.sum_le_sum ?_
          intro m _
          have hmid : (2 * n) / 2 = n := by omega
          simpa [hmid] using Nat.choose_le_middle m (2 * n)
      _ = (2 * n + 1) * Nat.choose (2 * n) n := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hpow : 2 ^ (2 * n) = 4 ^ n := by
    rw [pow_mul]
    norm_num
  calc 4 ^ n = 2 ^ (2 * n) := hpow.symm
    _ = ∑ m ∈ Finset.range (2 * n + 1), Nat.choose (2 * n) m := hsum.symm
    _ ≤ _ := hle

/-- `4^n ≤ (n+1) C(2n+1,n)`. -/
private lemma four_pow_le_succ_mul_choose (n : ℕ) :
    4 ^ n ≤ (n + 1) * Nat.choose (2 * n + 1) n := by
  have hsum := Nat.sum_range_choose (2 * n + 1)
  have hle : ∑ m ∈ Finset.range (2 * n + 2), Nat.choose (2 * n + 1) m ≤
      (2 * n + 2) * Nat.choose (2 * n + 1) n := by
    calc ∑ m ∈ Finset.range (2 * n + 2), Nat.choose (2 * n + 1) m
        ≤ ∑ _m ∈ Finset.range (2 * n + 2), Nat.choose (2 * n + 1) n := by
          refine Finset.sum_le_sum ?_
          intro m _
          have hmid : (2 * n + 1) / 2 = n := by omega
          simpa [hmid] using Nat.choose_le_middle m (2 * n + 1)
      _ = (2 * n + 2) * Nat.choose (2 * n + 1) n := by
          rw [Finset.sum_const, Finset.card_range]
          ring
  rw [hsum] at hle
  have hpow : 2 ^ (2 * n + 1) = 2 * 4 ^ n := by
    have h2n : 2 * n + 1 = 1 + 2 * n := by omega
    rw [h2n, pow_add]
    norm_num
    rw [pow_mul]
    norm_num
  rw [hpow] at hle
  have h : (2 * n + 2) * Nat.choose (2 * n + 1) n =
      2 * ((n + 1) * Nat.choose (2 * n + 1) n) := by ring
  rw [h] at hle
  exact Nat.le_of_mul_le_mul_left hle (by norm_num : 0 < 2)

/-- `log C(2n,n) ≥ 2n log 2 - log(2n+1)`. -/
private lemma log_choose_two_mul_ge (n : ℕ) (hn : 1 ≤ n) :
    2 * (n : ℝ) * Real.log 2 - Real.log ((2 * n + 1 : ℕ) : ℝ) ≤
      Real.log (Nat.choose (2 * n) n : ℝ) := by
  have hchoose_pos : (0 : ℝ) < (Nat.choose (2 * n) n : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : n ≤ 2 * n)
  have hle : (4 : ℝ) ^ n ≤ ((2 * n + 1 : ℕ) : ℝ) * (Nat.choose (2 * n) n : ℝ) := by
    exact_mod_cast four_pow_le_two_mul_add_one_mul_choose n
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
  have hlog := Real.log_le_log h4pos hle
  rw [Real.log_pow, Real.log_mul (by positivity) hchoose_pos.ne'] at hlog
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]
    norm_num
  push_cast at hlog ⊢
  rw [hlog4] at hlog
  linarith

/-- Write a `p`-adic valuation as the number of powers `p^i` dividing `k`. -/
private lemma padicValNat_eq_card_pow_dvd {p k b : ℕ} (hp : Nat.Prime p) (hk : 0 < k)
    (hb : Nat.log p k < b) :
    padicValNat p k = ((Finset.Ico 1 b).filter (fun i => p ^ i ∣ k)).card := by
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  have hfin : FiniteMultiplicity p k := Nat.finiteMultiplicity_iff.2 ⟨hp.ne_one, hk⟩
  have h1 := Nat.emultiplicity_eq_card_pow_dvd (m := p) (n := k) (b := b) hp.ne_one hk hb
  rw [hfin.emultiplicity_eq_multiplicity] at h1
  rw [padicValNat_def hk]
  exact WithTop.coe_inj.mp h1

/-- Kummer's theorem: the `p`-adic valuation of `C(n,k)` counts the carries in
the addition of `k` and `n-k` in base `p`. -/
private lemma padicValNat_choose_eq_card {p n k b : ℕ} (hp : Nat.Prime p) (hk : k ≤ n)
    (hb : Nat.log p n < b) :
    padicValNat p (n.choose k) =
      ((Finset.Ico 1 b).filter (fun i => p ^ i ≤ k % p ^ i + (n - k) % p ^ i)).card := by
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  have hfin : FiniteMultiplicity p (n.choose k) :=
    Nat.finiteMultiplicity_iff.2 ⟨hp.ne_one, Nat.choose_pos hk⟩
  have h1 := hp.emultiplicity_choose hk hb
  rw [hfin.emultiplicity_eq_multiplicity] at h1
  rw [padicValNat_def (Nat.choose_pos hk)]
  exact WithTop.coe_inj.mp h1

/-- `padicValNat p 0 = 0`. -/
private lemma padicValNat_zero (p : ℕ) : padicValNat p 0 = 0 := by
  simp [padicValNat]

/-- The key `p`-adic inequality: `v_p(k * C(n,k)) ≤ ⌊log_p n⌋` for `k ≤ n`. -/
private lemma padicValNat_mul_choose_le_log {p n k : ℕ} (hp : Nat.Prime p) (hk : k ≤ n) :
    padicValNat p (k * n.choose k) ≤ Nat.log p n := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · rw [zero_mul, padicValNat_zero]
    exact Nat.zero_le _
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  have hk0 : k ≠ 0 := hkpos.ne'
  have hC0 : n.choose k ≠ 0 := (Nat.choose_pos hk).ne'
  have hadd : padicValNat p (k * n.choose k) =
      padicValNat p k + padicValNat p (n.choose k) := by
    have h := congrArg (fun f : ℕ →₀ ℕ => f p) (Nat.factorization_mul hk0 hC0)
    simp only [Finsupp.add_apply] at h
    rw [← Nat.factorization_def (k * n.choose k) hp, h,
      Nat.factorization_def k hp, Nat.factorization_def (n.choose k) hp]
  set b := Nat.log p n + 1 with hb_def
  have hb : Nat.log p n < b := by omega
  have hbk : Nat.log p k < b := by
    have := Nat.log_mono_right (b := p) hk
    omega
  have hkcard := padicValNat_eq_card_pow_dvd hp hkpos hbk
  have hCcard := padicValNat_choose_eq_card hp hk hb
  rw [hadd, hkcard, hCcard]
  set A := (Finset.Ico 1 b).filter (fun i => p ^ i ∣ k) with hA
  set B := (Finset.Ico 1 b).filter (fun i => p ^ i ≤ k % p ^ i + (n - k) % p ^ i) with hB
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hiA hiB
    simp only [A, B, Finset.mem_filter] at hiA hiB
    obtain ⟨_, hdvd⟩ := hiA
    obtain ⟨_, hle⟩ := hiB
    have hmod : k % p ^ i = 0 := Nat.mod_eq_zero_of_dvd hdvd
    rw [hmod, zero_add] at hle
    have := Nat.mod_lt (n - k) (pow_pos hp.pos i)
    omega
  calc A.card + B.card = (A ∪ B).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ (Finset.Ico 1 b).card :=
        Finset.card_le_card
          (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    _ = Nat.log p n := by
        rw [Nat.card_Ico]
        omega

/-- Factorization form of `padicValNat_mul_choose_le_log`. -/
private lemma factorization_mul_choose_le_log {q n k : ℕ} (hq : Nat.Prime q) (hk : k ≤ n) :
    (k * n.choose k).factorization q ≤ Nat.log q n := by
  rw [Nat.factorization_def _ hq]
  exact padicValNat_mul_choose_le_log hq hk

/-- A binomial coefficient has `p`-adic valuation at most `⌊log_p n⌋`. -/
private lemma padicValNat_choose_le_log {p n k : ℕ} (hp : Nat.Prime p) :
    padicValNat p (n.choose k) ≤ Nat.log p n := by
  rw [← Nat.factorization_def _ hp]
  exact Nat.factorization_choose_le_log

/-- If all prime exponents of `M` are bounded by those in the definition of
`vkPsi N`, then `log M ≤ vkPsi N`. -/
private lemma log_le_vkPsi_of_factorization_le {M N : ℕ} (hM : M ≠ 0)
    (h : ∀ q : ℕ, Nat.Prime q → M.factorization q ≤ Nat.log q N) :
    Real.log (M : ℝ) ≤ vkPsi N := by
  have hsupp : M.factorization.support ⊆ (Finset.Icc 1 N).filter Nat.Prime := by
    intro q hq
    have hqne : M.factorization q ≠ 0 := Finsupp.mem_support_iff.mp hq
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hq
    obtain ⟨hqprime, _, _⟩ := hq
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqprime.one_le, ?_⟩, hqprime⟩
    by_contra hgt
    push_neg at hgt
    have hlog0 : Nat.log q N = 0 := by
      rw [Nat.log_eq_zero_iff]
      exact Or.inl hgt
    have hle := h q hqprime
    rw [hlog0] at hle
    exact hqne (Nat.eq_zero_of_le_zero hle)
  have hlogM : Real.log (M : ℝ) =
      ∑ q ∈ M.factorization.support, (M.factorization q : ℝ) * Real.log (q : ℝ) := by
    conv_lhs => rw [show M = ∏ q ∈ M.factorization.support, q ^ M.factorization q from
      (Nat.factorization_prod_pow_eq_self hM).symm]
    rw [Nat.cast_prod, Real.log_prod]
    · refine Finset.sum_congr rfl ?_
      intro q hq
      rw [Nat.cast_pow, Real.log_pow]
    · intro q hq
      rw [Nat.support_factorization, Nat.mem_primeFactors] at hq
      rw [Nat.cast_pow]
      exact pow_ne_zero _ (by exact_mod_cast hq.1.ne_zero)
  calc Real.log (M : ℝ)
      = ∑ q ∈ M.factorization.support, (M.factorization q : ℝ) * Real.log (q : ℝ) := hlogM
    _ ≤ ∑ q ∈ M.factorization.support, (Nat.log q N : ℝ) * Real.log (q : ℝ) := by
        refine Finset.sum_le_sum ?_
        intro q hq
        have hqprime : Nat.Prime q := (Finset.mem_filter.mp (hsupp hq)).2
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast h q hqprime) (prime_log_nonneg hqprime)
    _ ≤ ∑ q ∈ (Finset.Icc 1 N).filter Nat.Prime, (Nat.log q N : ℝ) * Real.log (q : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsupp (fun q hq _ =>
          mul_nonneg (Nat.cast_nonneg _) (prime_log_nonneg (Finset.mem_filter.mp hq).2))
    _ = vkPsi N := rfl

/-! ### The lower bounds for `ψ` -/

/-- The core lower bound for `ψ` at odd arguments: for `n ≥ 2`, the integer
`M = n(n+1) C(2n+1,n)` has all prime exponents bounded by `⌊log_p(2n+1)⌋`, and
`n * 4^n ≤ M`. -/
private lemma log_mul_four_pow_le_vkPsi (n : ℕ) (hn : 2 ≤ n) :
    Real.log ((n : ℝ) * (4 : ℝ) ^ n) ≤ vkPsi (2 * n + 1) := by
  set N := 2 * n + 1 with hN
  set C := N.choose n with hC
  set M := n * (n + 1) * C with hM
  have hnpos : 0 < n := by omega
  have hCpos : 0 < C := Nat.choose_pos (by omega : n ≤ N)
  have hMne : M ≠ 0 := by positivity
  have hfact : ∀ q : ℕ, Nat.Prime q → M.factorization q ≤ Nat.log q N := by
    intro q hq
    have hcop : Nat.Coprime n (n + 1) := by
      rw [Nat.coprime_self_add_right]
      exact Nat.coprime_one_right n
    have hlcm : n * (n + 1) = Nat.lcm n (n + 1) := (hcop.lcm_eq_mul).symm
    have h1 : M.factorization q =
        (n * (n + 1)).factorization q + C.factorization q := by
      rw [hM]
      have h := congrArg (fun f : ℕ →₀ ℕ => f q)
        (Nat.factorization_mul (by positivity : n * (n + 1) ≠ 0) hCpos.ne')
      simpa only [Finsupp.add_apply] using h
    have h2 : (n * (n + 1)).factorization q =
        max (n.factorization q) ((n + 1).factorization q) := by
      rw [hlcm, Nat.factorization_lcm hnpos.ne' (by positivity : n + 1 ≠ 0)]
      rfl
    have hA : (n * N.choose n).factorization q ≤ Nat.log q N :=
      factorization_mul_choose_le_log hq (by omega : n ≤ N)
    have hB : ((n + 1) * N.choose (n + 1)).factorization q ≤ Nat.log q N :=
      factorization_mul_choose_le_log hq (by omega : n + 1 ≤ N)
    have hA' : n.factorization q + C.factorization q ≤ Nat.log q N := by
      have h := hA
      rw [← hC, Nat.factorization_mul hnpos.ne' hCpos.ne', Finsupp.add_apply] at h
      exact h
    have hB' : (n + 1).factorization q + C.factorization q ≤ Nat.log q N := by
      have h := hB
      rw [Nat.choose_symm_half n, ← hC, Nat.factorization_mul (by positivity) hCpos.ne',
        Finsupp.add_apply] at h
      exact h
    rw [h1, h2]
    have hmax : max (n.factorization q) ((n + 1).factorization q) + C.factorization q =
        max (n.factorization q + C.factorization q)
          ((n + 1).factorization q + C.factorization q) := by
      omega
    rw [hmax]
    exact max_le hA' hB'
  have hlogM := log_le_vkPsi_of_factorization_le hMne hfact
  have h4 : 4 ^ n ≤ (n + 1) * C := by
    have h2 := four_pow_le_succ_mul_choose n
    rw [hC]
    exact h2
  have hle : n * 4 ^ n ≤ M := by
    calc n * 4 ^ n ≤ n * ((n + 1) * C) := Nat.mul_le_mul_left n h4
      _ = M := by rw [hM]; ring
  have hlog_le : Real.log ((n : ℝ) * (4 : ℝ) ^ n) ≤ Real.log (M : ℝ) := by
    have hpos : (0 : ℝ) < (n : ℝ) * (4 : ℝ) ^ n := by positivity
    have hle' : ((n : ℝ) * (4 : ℝ) ^ n) ≤ (M : ℝ) := by exact_mod_cast hle
    exact Real.log_le_log hpos hle'
  exact le_trans hlog_le hlogM

/-- `(2n+1) log 2 ≤ ψ(2n+1)` for `n ≥ 2`. -/
private lemma vkPsi_ge_odd (n : ℕ) (hn : 2 ≤ n) :
    ((2 * n + 1 : ℕ) : ℝ) * Real.log 2 ≤ vkPsi (2 * n + 1) := by
  have hbase := log_mul_four_pow_le_vkPsi n hn
  have hbase' : Real.log (n : ℝ) + (n : ℝ) * (2 * Real.log 2) ≤ vkPsi (2 * n + 1) := by
    have h := hbase
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h
    have h4 : Real.log ((4 : ℝ)) = 2 * Real.log 2 := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h4, Real.log_pow]
      norm_num
    rw [h4] at h
    exact h
  have hpow : (2 : ℝ) ^ (2 * n + 1) ≤ (n : ℝ) * (4 : ℝ) ^ n := by
    have h1 : (2 : ℝ) ^ (2 * n + 1) = 2 * (4 : ℝ) ^ n := by
      have h2n : 2 * n + 1 = 1 + 2 * n := by omega
      rw [h2n, pow_add]
      norm_num
      rw [pow_mul]
      norm_num
    rw [h1]
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h4 : (0 : ℝ) ≤ (4 : ℝ) ^ n := by positivity
    nlinarith
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
  have hlog4 : Real.log ((4 : ℝ)) = 2 * Real.log 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]
    norm_num
  rw [hlog4] at hlog
  have hcast : ((2 * n + 1 : ℕ) : ℝ) = 2 * (n : ℝ) + 1 := by push_cast; ring
  rw [hcast] at hlog ⊢
  linarith

/-- Strengthened odd bound: `(2n+2) log 2 ≤ ψ(2n+1)` for `n ≥ 4`. -/
private lemma vkPsi_ge_odd_succ (n : ℕ) (hn : 4 ≤ n) :
    ((2 * n + 2 : ℕ) : ℝ) * Real.log 2 ≤ vkPsi (2 * n + 1) := by
  have hbase := log_mul_four_pow_le_vkPsi n (by omega)
  have hbase' : Real.log (n : ℝ) + (n : ℝ) * (2 * Real.log 2) ≤ vkPsi (2 * n + 1) := by
    have h := hbase
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h
    have h4 : Real.log ((4 : ℝ)) = 2 * Real.log 2 := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h4, Real.log_pow]
      norm_num
    rw [h4] at h
    exact h
  have hpow : (2 : ℝ) ^ (2 * n + 2) ≤ (n : ℝ) * (4 : ℝ) ^ n := by
    have h1 : (2 : ℝ) ^ (2 * n + 2) = 4 * (4 : ℝ) ^ n := by
      have h2n : 2 * n + 2 = 2 + 2 * n := by omega
      rw [h2n, pow_add]
      norm_num
      rw [pow_mul]
      norm_num
    rw [h1]
    have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h4 : (0 : ℝ) ≤ (4 : ℝ) ^ n := by positivity
    nlinarith
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
  have hlog4 : Real.log ((4 : ℝ)) = 2 * Real.log 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]
    norm_num
  rw [hlog4] at hlog
  have hcast : ((2 * n + 2 : ℕ) : ℝ) = 2 * (n : ℝ) + 2 := by push_cast; ring
  rw [hcast] at hlog ⊢
  linarith

/-- Even bound: `(2k) log 2 ≤ ψ(2k)` for `k ≥ 5`. -/
private lemma vkPsi_ge_even (k : ℕ) (hk : 5 ≤ k) :
    ((2 * k : ℕ) : ℝ) * Real.log 2 ≤ vkPsi (2 * k) := by
  set n := k - 1 with hn
  have hn4 : 4 ≤ n := by omega
  have hodd := vkPsi_ge_odd_succ n hn4
  have hmono : vkPsi (2 * n + 1) ≤ vkPsi (2 * k) := vkPsi_mono (by omega)
  have hcast : ((2 * n + 2 : ℕ) : ℝ) = ((2 * k : ℕ) : ℝ) := by
    have h : 2 * n + 2 = 2 * k := by omega
    rw [h]
  rw [hcast] at hodd
  exact le_trans hodd hmono

/-- `log (m!)` written as a prime sum over `S = primes ≤ N` for any `N ≥ m`. -/
private lemma sum_padicVal_factorial_eq (m N : ℕ) (h : m ≤ N) :
    ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
        ((padicValNat p m.factorial : ℝ) * Real.log (p : ℝ)) =
      Real.log (m.factorial : ℝ) := by
  rw [Selberg.SieveDensity.log_factorial_eq_sum_primes m]
  refine (Finset.sum_subset ?_ ?_).symm
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, le_trans hp.1.2 h⟩, hp.2⟩
  · intro p hpN hpnot
    obtain ⟨hpIcc, hpPrime⟩ := Finset.mem_filter.mp hpN
    have hpNotLe : ¬ p ≤ m := by
      intro hle
      exact hpnot (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hpIcc).1, hle⟩, hpPrime⟩)
    have hndvd : ¬ p ∣ m.factorial := by
      rw [hpPrime.dvd_factorial]
      omega
    rw [padicValNat.eq_zero_of_not_dvd hndvd]
    simp

/-- The factorial identity for the `p`-adic valuation of `C(2n,n)`. -/
private lemma padicValNat_factorial_choose (p n : ℕ) (hp : Nat.Prime p) :
    padicValNat p (2 * n).factorial =
      padicValNat p (Nat.choose (2 * n) n) + 2 * padicValNat p n.factorial := by
  have hfac := Nat.choose_mul_factorial_mul_factorial (n := 2 * n) (k := n) (by omega)
  have hsub : 2 * n - n = n := by omega
  rw [hsub] at hfac
  have hC0 : Nat.choose (2 * n) n ≠ 0 := (Nat.choose_pos (by omega : n ≤ 2 * n)).ne'
  have hF0 : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  have hstep1 : ((Nat.choose (2 * n) n * n.factorial) * n.factorial).factorization =
      (Nat.choose (2 * n) n * n.factorial).factorization + n.factorial.factorization :=
    Nat.factorization_mul (mul_ne_zero hC0 hF0) hF0
  have hstep2 : (Nat.choose (2 * n) n * n.factorial).factorization =
      (Nat.choose (2 * n) n).factorization + n.factorial.factorization :=
    Nat.factorization_mul hC0 hF0
  have hfacF : (Nat.choose (2 * n) n * n.factorial * n.factorial).factorization =
      ((2 * n).factorial).factorization := congrArg Nat.factorization hfac
  have hval : ((Nat.choose (2 * n) n * n.factorial * n.factorial).factorization) p =
      (((2 * n).factorial).factorization) p := by
    rw [hfacF]
  have hval1 : ((Nat.choose (2 * n) n * n.factorial * n.factorial).factorization) p =
      ((Nat.choose (2 * n) n * n.factorial).factorization) p +
        (n.factorial.factorization) p := by
    have h := congrArg (fun f : ℕ →₀ ℕ => f p) hstep1
    simpa only [Finsupp.add_apply] using h
  have hval2 : ((Nat.choose (2 * n) n * n.factorial).factorization) p =
      ((Nat.choose (2 * n) n).factorization) p + (n.factorial.factorization) p := by
    have h := congrArg (fun f : ℕ →₀ ℕ => f p) hstep2
    simpa only [Finsupp.add_apply] using h
  rw [hval1, hval2] at hval
  rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp, Nat.factorization_def _ hp] at hval
  linarith

/-- The central binomial coefficient bound `log C(2n,n) ≤ ψ(2n)`. -/
private lemma log_choose_le_vkPsi (n : ℕ) :
    Real.log (Nat.choose (2 * n) n : ℝ) ≤ vkPsi (2 * n) := by
  have hfac := Nat.choose_mul_factorial_mul_factorial (n := 2 * n) (k := n) (by omega)
  have hsub : 2 * n - n = n := by omega
  rw [hsub] at hfac
  have hcastfac : (Nat.choose (2 * n) n : ℝ) * (n.factorial : ℝ) * (n.factorial : ℝ) =
      ((2 * n).factorial : ℝ) := by exact_mod_cast hfac
  have hlogfac : Real.log ((2 * n).factorial : ℝ) =
      Real.log (Nat.choose (2 * n) n : ℝ) + 2 * Real.log (n.factorial : ℝ) := by
    rw [← hcastfac]
    have hC : (Nat.choose (2 * n) n : ℝ) ≠ 0 := by
      have hpos := Nat.choose_pos (show n ≤ 2 * n by omega)
      exact_mod_cast hpos.ne'
    have hF : (n.factorial : ℝ) ≠ 0 := by positivity
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hC hF]
    ring
  have h2 := sum_padicVal_factorial_eq (2 * n) (2 * n) le_rfl
  have h1 := sum_padicVal_factorial_eq n (2 * n) (by omega)
  have hlogC : Real.log (Nat.choose (2 * n) n : ℝ) =
      Real.log ((2 * n).factorial : ℝ) - 2 * Real.log (n.factorial : ℝ) := by
    linarith [hlogfac]
  rw [hlogC, ← h2, ← h1, Finset.mul_sum, ← Finset.sum_sub_distrib]
  unfold vkPsi
  refine Finset.sum_le_sum ?_
  intro p hp
  have hpPrime : Nat.Prime p := (Finset.mem_filter.mp hp).2
  have hlogp : 0 ≤ Real.log (p : ℝ) := prime_log_nonneg hpPrime
  have hid := padicValNat_factorial_choose p n hpPrime
  have hcoef : (padicValNat p (2 * n).factorial : ℝ) * Real.log (p : ℝ) -
      2 * ((padicValNat p n.factorial : ℝ) * Real.log (p : ℝ)) =
      (padicValNat p (Nat.choose (2 * n) n) : ℝ) * Real.log (p : ℝ) := by
    have : (padicValNat p (2 * n).factorial : ℝ) =
        (padicValNat p (Nat.choose (2 * n) n) : ℝ) +
          2 * (padicValNat p n.factorial : ℝ) := by exact_mod_cast hid
    rw [this]
    ring
  rw [hcoef]
  have hle := padicValNat_choose_le_log (p := p) (n := 2 * n) (k := n) hpPrime
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hlogp

/-- `2n log 2 - log(2n+1) ≤ ψ(2n)` for `n ≥ 1`. -/
theorem vkPsi_lower_log (n : ℕ) (hn : 1 ≤ n) :
    2 * (n : ℝ) * Real.log 2 - Real.log ((2 * n + 1 : ℕ) : ℝ) ≤ vkPsi (2 * n) :=
  le_trans (log_choose_two_mul_ge n hn) (log_choose_le_vkPsi n)

/-- `log 19 < 3`. -/
private lemma log_nineteen_lt_three : Real.log (19 : ℝ) < 3 := by
  have hlt : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h1 : Real.log (19 : ℝ) = 4 * Real.log 2 + Real.log (19 / 16) := by
    have h : (19 : ℝ) = (2 : ℝ) ^ 4 * (19 / 16) := by norm_num
    rw [h, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    norm_num
  have h2 : Real.log (19 / 16) ≤ 19 / 16 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  linarith

/-- The exact elementary lower bound for `ψ`: `2n log 2 - 3 ≤ ψ(2n)` for `n ≥ 1`. -/
theorem vkPsi_lower (n : ℕ) (hn : 1 ≤ n) :
    2 * (n : ℝ) * Real.log 2 - 3 ≤ vkPsi (2 * n) := by
  by_cases h9 : n ≤ 9
  · have h1 := vkPsi_lower_log n hn
    have hlog_le : Real.log ((2 * n + 1 : ℕ) : ℝ) ≤ 3 := by
      have hle19 : ((2 * n + 1 : ℕ) : ℝ) ≤ 19 := by
        exact_mod_cast (by omega : 2 * n + 1 ≤ 19)
      exact le_of_lt (lt_of_le_of_lt (Real.log_le_log (by positivity) hle19) log_nineteen_lt_three)
    linarith
  · push_neg at h9
    have heven := vkPsi_ge_even n (by omega : 5 ≤ n)
    have heven' : 2 * (n : ℝ) * Real.log 2 ≤ vkPsi (2 * n) := by
      have h := heven
      push_cast at h
      linarith
    linarith

/-! ## The difference `ψ - θ` is at most `√N log N` -/

theorem vkPsi_sub_vkTheta_le (N : ℕ) (hN : 2 ≤ N) :
    vkPsi N - vkTheta N ≤ Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
  classical
  set S := (Finset.Icc 1 N).filter Nat.Prime with hS_def
  set A := S.filter (fun p => p * p ≤ N) with hA_def
  have hAsub : A ⊆ S := Finset.filter_subset _ _
  have hdecomp : vkPsi N - vkTheta N =
      ∑ p ∈ S, ((Nat.log p N : ℝ) - 1) * Real.log (p : ℝ) := by
    unfold vkPsi vkTheta
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro p hp
    ring
  have hzero : ∀ p ∈ S, p ∉ A → ((Nat.log p N : ℝ) - 1) * Real.log (p : ℝ) = 0 := by
    intro p hpS hpA
    have hpPrime : Nat.Prime p := (Finset.mem_filter.mp hpS).2
    have hpN : p ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hpS).1).2
    have hnot : ¬ p * p ≤ N := by
      intro h
      exact hpA (Finset.mem_filter.mpr ⟨hpS, h⟩)
    have hlt : N < p * p := lt_of_not_ge hnot
    have hlog : Nat.log p N = 1 := by
      rw [Nat.log_eq_iff (Or.inl (by norm_num : (1 : ℕ) ≠ 0))]
      constructor
      · simpa using hpN
      · simpa [pow_two] using hlt
    rw [hlog]
    norm_num
  have hsum_eq : ∑ p ∈ S, ((Nat.log p N : ℝ) - 1) * Real.log (p : ℝ) =
      ∑ p ∈ A, ((Nat.log p N : ℝ) - 1) * Real.log (p : ℝ) :=
    (Finset.sum_subset hAsub hzero).symm
  rw [hdecomp, hsum_eq]
  have hterm : ∀ p ∈ A, ((Nat.log p N : ℝ) - 1) * Real.log (p : ℝ) ≤ Real.log (N : ℝ) := by
    intro p hpA
    obtain ⟨hpS, hpp⟩ := Finset.mem_filter.mp hpA
    obtain ⟨hpIcc, hpPrime⟩ := Finset.mem_filter.mp hpS
    have hpN : p ≤ N := (Finset.mem_Icc.mp hpIcc).2
    have hlogp : 0 ≤ Real.log (p : ℝ) := prime_log_nonneg hpPrime
    have hpow_le : p ^ Nat.log p N ≤ N := Nat.pow_log_le_self p (by omega)
    have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpPrime.pos
    have hlog_le : Real.log ((p : ℝ) ^ Nat.log p N) ≤ Real.log (N : ℝ) := by
      refine Real.log_le_log (pow_pos hppos _) ?_
      exact_mod_cast hpow_le
    rw [Real.log_pow] at hlog_le
    nlinarith
  calc ∑ p ∈ A, ((Nat.log p N : ℝ) - 1) * Real.log (p : ℝ)
      ≤ ∑ p ∈ A, Real.log (N : ℝ) := Finset.sum_le_sum hterm
    _ = (A.card : ℝ) * Real.log (N : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
        have hAcard : (A.card : ℝ) ≤ Real.sqrt (N : ℝ) := by
          have hsub : A ⊆ Finset.Icc 1 ⌊Real.sqrt (N : ℝ)⌋₊ := by
            intro p hpA
            obtain ⟨hpS, hpp⟩ := Finset.mem_filter.mp hpA
            obtain ⟨hpIcc, _hpPrime⟩ := Finset.mem_filter.mp hpS
            have h1 : 1 ≤ p := (Finset.mem_Icc.mp hpIcc).1
            have hsq : (p : ℝ) ^ 2 ≤ (N : ℝ) := by
              have hcast : (p : ℝ) * (p : ℝ) ≤ (N : ℝ) := by exact_mod_cast hpp
              simpa [pow_two] using hcast
            have hle : (p : ℝ) ≤ Real.sqrt (N : ℝ) :=
              (Real.le_sqrt (by positivity) (by positivity)).mpr hsq
            exact Finset.mem_Icc.mpr ⟨h1, Nat.le_floor hle⟩
          have hcard := Finset.card_le_card hsub
          rw [Nat.card_Icc] at hcard
          have hfloor : ((⌊Real.sqrt (N : ℝ)⌋₊ : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) :=
            Nat.floor_le (Real.sqrt_nonneg _)
          have hcard' : A.card ≤ ⌊Real.sqrt (N : ℝ)⌋₊ := by omega
          calc (A.card : ℝ) ≤ (⌊Real.sqrt (N : ℝ)⌋₊ : ℝ) := by exact_mod_cast hcard'
            _ ≤ Real.sqrt (N : ℝ) := hfloor
        have hlogN : 0 ≤ Real.log (N : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
        exact mul_le_mul_of_nonneg_right hAcard hlogN

/-! ## The lower bounds for `θ` -/

/-- A quadratic comparison for `log (N+1)`, proved by induction from `N = 4`. -/
private lemma log_succ_le_quadratic (N : ℕ) (hN : 4 ≤ N) :
    Real.log ((N + 1 : ℕ) : ℝ) ≤ (N : ℝ) * Real.log 2 / 2 + 4 - 2 * Real.log 2 := by
  induction N, hN using Nat.le_induction with
  | base =>
      have h : Real.log ((4 + 1 : ℕ) : ℝ) ≤ 4 := by
        have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((4 + 1 : ℕ) : ℝ) by norm_num)
        norm_num at h ⊢
        exact h
      have harith : ((4 : ℕ) : ℝ) * Real.log 2 / 2 + 4 - 2 * Real.log 2 = 4 := by
        push_cast
        ring
      rw [harith]
      exact h
  | succ k hk ih =>
      have hlog2 : Real.log 2 / 2 > 1 / 5 := by
        have h := Real.log_two_gt_d9
        linarith
      have hstep : Real.log (((k + 1) + 1 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) ≤
          1 / ((k : ℝ) + 1) := by
        have harg : (((k + 1) + 1 : ℕ) : ℝ) =
            ((k + 1 : ℕ) : ℝ) * (1 + 1 / ((k + 1 : ℕ) : ℝ)) := by
          have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp
        rw [harg, Real.log_mul (by positivity) (by positivity)]
        have hpos : 0 < 1 + 1 / ((k + 1 : ℕ) : ℝ) := by positivity
        have hlog := Real.log_le_sub_one_of_pos hpos
        have hsub : 1 + 1 / ((k + 1 : ℕ) : ℝ) - 1 = 1 / ((k + 1 : ℕ) : ℝ) := by ring
        rw [hsub] at hlog
        push_cast at hlog ⊢
        linarith
      have hle5 : 1 / ((k : ℝ) + 1) ≤ 1 / 5 := by
        have h5 : (5 : ℝ) ≤ (k : ℝ) + 1 := by
          exact_mod_cast (by omega : 5 ≤ k + 1)
        exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 5) h5
      have harith : ((k + 1 : ℕ) : ℝ) * Real.log 2 / 2 + 4 - 2 * Real.log 2 =
          ((k : ℝ) * Real.log 2 / 2 + 4 - 2 * Real.log 2) + Real.log 2 / 2 := by
        push_cast
        ring
      rw [harith]
      linarith

/-- The lower bound for `θ`: `N log 2 / 2 - 4 - √N log N ≤ θ(N)` for `N ≥ 4`. -/
theorem vkTheta_lower (N : ℕ) (hN : 4 ≤ N) :
    (N : ℝ) * Real.log 2 / 2 - 4 - Real.sqrt (N : ℝ) * Real.log (N : ℝ) ≤ vkTheta N := by
  set n := N / 2 with hn
  have h2n_le : 2 * n ≤ N := by omega
  have hN_le : N ≤ 2 * n + 2 := by omega
  have hn1 : 1 ≤ n := by omega
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpsi_le : vkPsi (2 * n) ≤ vkPsi N := vkPsi_mono h2n_le
  have hdiff := vkPsi_sub_vkTheta_le N (by omega : 2 ≤ N)
  have hlow := vkPsi_lower_log n hn1
  have hlog_le : Real.log ((2 * n + 1 : ℕ) : ℝ) ≤ Real.log ((N + 1 : ℕ) : ℝ) := by
    refine Real.log_le_log (by positivity) ?_
    exact_mod_cast (by omega : 2 * n + 1 ≤ N + 1)
  have hnum := log_succ_le_quadratic N hN
  have h2n_cast : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; ring
  have h2n_ge : (N : ℝ) - 2 ≤ 2 * (n : ℝ) := by
    have h : (N : ℝ) ≤ ((2 * n + 2 : ℕ) : ℝ) := by exact_mod_cast hN_le
    push_cast at h
    linarith
  have hmul := mul_le_mul_of_nonneg_right h2n_ge hlog2pos.le
  have hlow'' : ((2 * n : ℕ) : ℝ) * Real.log 2 - Real.log ((2 * n + 1 : ℕ) : ℝ) ≤
      vkPsi (2 * n) := by
    rw [h2n_cast]
    exact hlow
  have hmid1 : (N : ℝ) * Real.log 2 / 2 - 4 ≤
      ((2 * n : ℕ) : ℝ) * Real.log 2 - Real.log ((2 * n + 1 : ℕ) : ℝ) := by
    nlinarith [hmul, hlog_le, hnum]
  have hmid : (N : ℝ) * Real.log 2 / 2 - 4 ≤ vkPsi (2 * n) := le_trans hmid1 hlow''
  have hfinal : vkPsi (2 * n) - Real.sqrt (N : ℝ) * Real.log (N : ℝ) ≤ vkTheta N := by
    linarith [hpsi_le, hdiff]
  linarith

/-! ## The lower bound for the prime counting function -/

/-- `log N ≤ 4 N^{1/4}`. -/
private lemma log_le_four_mul_rpow_quarter (N : ℕ) (hN : 1 ≤ N) :
    Real.log (N : ℝ) ≤ 4 * (N : ℝ) ^ (1 / 4 : ℝ) := by
  have hx : (0 : ℝ) ≤ (N : ℝ) := by positivity
  have hε : (0 : ℝ) < 1 / 4 := by norm_num
  have h := Real.log_le_rpow_div hx hε
  calc Real.log (N : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) / (1 / 4) := h
    _ = 4 * (N : ℝ) ^ (1 / 4 : ℝ) := by ring

/-- `√N log N ≤ 4 N^{3/4}`. -/
private lemma sqrt_mul_log_le (N : ℕ) (hN : 1 ≤ N) :
    Real.sqrt (N : ℝ) * Real.log (N : ℝ) ≤ 4 * (N : ℝ) ^ (3 / 4 : ℝ) := by
  have hx : (0 : ℝ) < (N : ℝ) := by positivity
  have h := log_le_four_mul_rpow_quarter N hN
  have hsqrt : Real.sqrt (N : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
  rw [hsqrt]
  have hmul := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hx.le (1 / 2))
  calc (N : ℝ) ^ (1 / 2 : ℝ) * Real.log (N : ℝ)
      ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (4 * (N : ℝ) ^ (1 / 4 : ℝ)) := hmul
    _ = 4 * ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) := by ring
    _ = 4 * (N : ℝ) ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_add hx]
        norm_num

/-- The main numerical inequality: `4 + √N log N ≤ N log 2 / 4` for `N ≥ 60^10`. -/
private lemma four_add_sqrt_mul_log_le (N : ℕ) (hN : 1 ≤ N) (hNbig : 60 ^ 10 ≤ N) :
    4 + Real.sqrt (N : ℝ) * Real.log (N : ℝ) ≤ (N : ℝ) * Real.log 2 / 4 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlog := sqrt_mul_log_le N hN
  have h40le : (40 : ℕ) ^ 4 ≤ N := le_trans (by norm_num) hNbig
  have h40Rpow : ((40 : ℝ)) ^ 4 ≤ (N : ℝ) := by
    have h : ((40 : ℕ) ^ 4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h40le
    push_cast at h ⊢
    simpa using h
  have h40R : (40 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    have hcalc : (40 : ℝ) = ((40 : ℝ) ^ 4) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast (40 : ℝ) 4]
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 40)]
      norm_num
    rw [hcalc]
    exact Real.rpow_le_rpow (by positivity) h40Rpow (by norm_num)
  set x := (N : ℝ) ^ (1 / 4 : ℝ) with hx_def
  have hx4 : x ^ 4 = (N : ℝ) := by
    rw [hx_def, ← Real.rpow_natCast ((N : ℝ) ^ (1 / 4 : ℝ)) 4]
    rw [← Real.rpow_mul hNpos.le]
    norm_num
  have hx3 : x ^ 3 = (N : ℝ) ^ (3 / 4 : ℝ) := by
    rw [hx_def, ← Real.rpow_natCast ((N : ℝ) ^ (1 / 4 : ℝ)) 3]
    rw [← Real.rpow_mul hNpos.le]
    norm_num
  have hx40pow : (40 : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) h40R 3
  have hl2 : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hx3nonneg : 0 ≤ x ^ 3 := by positivity
  have hmain : 4 + 4 * x ^ 3 ≤ x ^ 4 * Real.log 2 / 4 := by
    have hx4eq : x ^ 4 = x * x ^ 3 := by ring
    have h1 : (40 : ℝ) * x ^ 3 ≤ x ^ 4 := by
      rw [hx4eq]
      exact mul_le_mul_of_nonneg_right h40R hx3nonneg
    have h2 : (40 : ℝ) * x ^ 3 * (0.69 / 4) ≤ x ^ 4 * (Real.log 2 / 4) := by
      calc (40 : ℝ) * x ^ 3 * (0.69 / 4) ≤ (40 : ℝ) * x ^ 3 * (Real.log 2 / 4) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            linarith
        _ = ((40 : ℝ) * x ^ 3) * (Real.log 2 / 4) := by ring
        _ ≤ x ^ 4 * (Real.log 2 / 4) := mul_le_mul_of_nonneg_right h1 (by linarith [Real.log_two_gt_d9])
    have h3 : (4 : ℝ) + 4 * x ^ 3 ≤ 40 * x ^ 3 * (0.69 / 4) := by
      have h40c : (40 : ℝ) ^ 3 = 64000 := by norm_num
      nlinarith [hx40pow, h40c]
    linarith
  have htri : 4 + Real.sqrt (N : ℝ) * Real.log (N : ℝ) ≤ 4 + 4 * (N : ℝ) ^ (3 / 4 : ℝ) := by
    linarith
  calc 4 + Real.sqrt (N : ℝ) * Real.log (N : ℝ)
      ≤ 4 + 4 * (N : ℝ) ^ (3 / 4 : ℝ) := htri
    _ = 4 + 4 * x ^ 3 := by rw [hx3]
    _ ≤ x ^ 4 * Real.log 2 / 4 := hmain
    _ = (N : ℝ) * Real.log 2 / 4 := by rw [hx4]

/-- The prime counting lower bound `π(N) ≥ (log 2 / 4) N / log N` for `N ≥ 60^10`. -/
theorem vkPi_lower (N : ℕ) (hN : 60 ^ 10 ≤ N) :
    Real.log 2 * (N : ℝ) / 4 / Real.log (N : ℝ) ≤
      (((Finset.Icc 1 N).filter Nat.Prime).card : ℝ) := by
  have hN1 : 1 ≤ N := le_trans (by norm_num) hN
  have hN4 : 4 ≤ N := le_trans (by norm_num) hN
  have hN2 : 2 ≤ N := by omega
  have hlogpos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  set c : ℕ := ((Finset.Icc 1 N).filter Nat.Prime).card with hc
  have hθlow := vkTheta_lower N hN4
  have hθup := vkTheta_le_card_mul_log N hN2
  have hkey := four_add_sqrt_mul_log_le N hN1 hN
  have hlow : (N : ℝ) * Real.log 2 / 4 ≤ (c : ℝ) * Real.log (N : ℝ) := by
    have h : (N : ℝ) * Real.log 2 / 2 - 4 - Real.sqrt (N : ℝ) * Real.log (N : ℝ) ≤
        (c : ℝ) * Real.log (N : ℝ) := le_trans hθlow hθup
    linarith
  calc Real.log 2 * (N : ℝ) / 4 / Real.log (N : ℝ)
      = ((N : ℝ) * Real.log 2 / 4) / Real.log (N : ℝ) := by ring
    _ ≤ (c : ℝ) := (div_le_iff₀ hlogpos).mpr hlow
    _ = (((Finset.Icc 1 N).filter Nat.Prime).card : ℝ) := by rw [hc]

/-- `4 + 2 √N log N ≤ N log 2 / 4` for `N ≥ 60^10`. -/
private lemma four_add_two_sqrt_mul_log_le (N : ℕ) (hN : 60 ^ 10 ≤ N) :
    4 + 2 * (Real.sqrt (N : ℝ) * Real.log (N : ℝ)) ≤ (N : ℝ) * Real.log 2 / 4 := by
  have hN1 : 1 ≤ N := le_trans (by norm_num) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlog := sqrt_mul_log_le N hN1
  have h50le : (50 : ℕ) ^ 4 ≤ N := le_trans (by norm_num) hN
  have h50Rpow : ((50 : ℝ)) ^ 4 ≤ (N : ℝ) := by
    have h : ((50 : ℕ) ^ 4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h50le
    push_cast at h ⊢
    simpa using h
  have h50R : (50 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    have hcalc : (50 : ℝ) = ((50 : ℝ) ^ 4) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast (50 : ℝ) 4]
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 50)]
      norm_num
    rw [hcalc]
    exact Real.rpow_le_rpow (by positivity) h50Rpow (by norm_num)
  set x := (N : ℝ) ^ (1 / 4 : ℝ) with hx_def
  have hx4 : x ^ 4 = (N : ℝ) := by
    rw [hx_def, ← Real.rpow_natCast ((N : ℝ) ^ (1 / 4 : ℝ)) 4]
    rw [← Real.rpow_mul hNpos.le]
    norm_num
  have hx3 : x ^ 3 = (N : ℝ) ^ (3 / 4 : ℝ) := by
    rw [hx_def, ← Real.rpow_natCast ((N : ℝ) ^ (1 / 4 : ℝ)) 3]
    rw [← Real.rpow_mul hNpos.le]
    norm_num
  have hx50pow : (50 : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) h50R 3
  have hl2 : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hx3nonneg : 0 ≤ x ^ 3 := by positivity
  have hmain : 4 + 8 * x ^ 3 ≤ x ^ 4 * Real.log 2 / 4 := by
    have hx4eq : x ^ 4 = x * x ^ 3 := by ring
    have h1 : (50 : ℝ) * x ^ 3 ≤ x ^ 4 := by
      rw [hx4eq]
      exact mul_le_mul_of_nonneg_right h50R hx3nonneg
    have h2 : (50 : ℝ) * x ^ 3 * (0.69 / 4) ≤ x ^ 4 * (Real.log 2 / 4) := by
      calc (50 : ℝ) * x ^ 3 * (0.69 / 4) ≤ (50 : ℝ) * x ^ 3 * (Real.log 2 / 4) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            linarith
        _ = ((50 : ℝ) * x ^ 3) * (Real.log 2 / 4) := by ring
        _ ≤ x ^ 4 * (Real.log 2 / 4) := mul_le_mul_of_nonneg_right h1 (by linarith [Real.log_two_gt_d9])
    have h3 : (4 : ℝ) + 8 * x ^ 3 ≤ 50 * x ^ 3 * (0.69 / 4) := by
      have h50c : (50 : ℝ) ^ 3 = 125000 := by norm_num
      nlinarith [hx50pow, h50c]
    linarith
  have htri : 4 + 2 * (Real.sqrt (N : ℝ) * Real.log (N : ℝ)) ≤
      4 + 8 * (N : ℝ) ^ (3 / 4 : ℝ) := by linarith
  calc 4 + 2 * (Real.sqrt (N : ℝ) * Real.log (N : ℝ))
      ≤ 4 + 8 * (N : ℝ) ^ (3 / 4 : ℝ) := htri
    _ = 4 + 8 * x ^ 3 := by rw [hx3]
    _ ≤ x ^ 4 * Real.log 2 / 4 := hmain
    _ = (N : ℝ) * Real.log 2 / 4 := by rw [hx4]

/-- Intermediate form of the prime counting lower bound:
`(N log 2 / 2 - 4 - √N log N) / log N ≤ π(N)`. -/
private lemma vkPi_lower_aux (N : ℕ) (hN : 60 ^ 10 ≤ N) :
    ((N : ℝ) * Real.log 2 / 2 - 4 - Real.sqrt (N : ℝ) * Real.log (N : ℝ)) /
        Real.log (N : ℝ) ≤
      (((Finset.Icc 1 N).filter Nat.Prime).card : ℝ) := by
  have hN2 : 2 ≤ N := le_trans (by norm_num) hN
  have hN4 : 4 ≤ N := le_trans (by norm_num) hN
  have hlogpos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have h := le_trans (vkTheta_lower N hN4) (vkTheta_le_card_mul_log N hN2)
  exact (div_le_iff₀ hlogpos).mpr h

/-- Interval form of the prime counting lower bound: for `R ≥ 60^10` there are at
least `(log 2 / 4) R / log R` primes in `(√R, R]`. -/
theorem vkPi_interval_lower (R : ℕ) (hR : 60 ^ 10 ≤ R) :
    Real.log 2 * (R : ℝ) / 4 / Real.log (R : ℝ) ≤
      (((Finset.Ioc ⌊Real.sqrt (R : ℝ)⌋₊ R).filter Nat.Prime).card : ℝ) := by
  have hR1 : 1 ≤ R := le_trans (by norm_num) hR
  have hR4 : 4 ≤ R := le_trans (by norm_num) hR
  have hRpos : (0 : ℝ) < (R : ℝ) := by positivity
  have hlogpos : 0 < Real.log (R : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  set s := ⌊Real.sqrt (R : ℝ)⌋₊ with hs
  have hs_le_sqrt : (s : ℝ) ≤ Real.sqrt (R : ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (R : ℝ) := by
    rw [Real.le_sqrt zero_le_one (by positivity)]
    exact_mod_cast (show 1 ≤ R by omega)
  have hsqrtR : Real.sqrt (R : ℝ) ≤ (R : ℝ) := by
    calc Real.sqrt (R : ℝ) ≤ Real.sqrt (R : ℝ) * Real.sqrt (R : ℝ) := by nlinarith
      _ = (R : ℝ) := Real.mul_self_sqrt (by positivity)
  have hs_le_R : s ≤ R := by
    have h : (s : ℝ) ≤ (R : ℝ) := le_trans hs_le_sqrt hsqrtR
    exact_mod_cast h
  -- decompose `π(R) = π(s) + |primes in (s, R]|`
  have hsplit : (((Finset.Icc 1 R).filter Nat.Prime).card : ℝ) =
      (((Finset.Icc 1 s).filter Nat.Prime).card : ℝ) +
        (((Finset.Ioc s R).filter Nat.Prime).card : ℝ) := by
    have hunion : (Finset.Icc 1 R).filter Nat.Prime =
        ((Finset.Icc 1 s).filter Nat.Prime) ∪ ((Finset.Ioc s R).filter Nat.Prime) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]
      constructor
      · rintro ⟨⟨hp1, hpR⟩, hpp⟩
        by_cases hps : p ≤ s
        · exact Or.inl ⟨⟨hp1, hps⟩, hpp⟩
        · exact Or.inr ⟨⟨by omega, hpR⟩, hpp⟩
      · rintro (⟨⟨hp1, hps⟩, hpp⟩ | ⟨⟨hps, hpR⟩, hpp⟩)
        · exact ⟨⟨hp1, le_trans hps hs_le_R⟩, hpp⟩
        · exact ⟨⟨by omega, hpR⟩, hpp⟩
    have hdisj : Disjoint ((Finset.Icc 1 s).filter Nat.Prime)
        ((Finset.Ioc s R).filter Nat.Prime) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp1 hp2
      omega
    rw [hunion, Finset.card_union_of_disjoint hdisj, Nat.cast_add]
  have hpi_s : (((Finset.Icc 1 s).filter Nat.Prime).card : ℝ) ≤ Real.sqrt (R : ℝ) := by
    have hcard : ((Finset.Icc 1 s).filter Nat.Prime).card ≤ s := by
      calc ((Finset.Icc 1 s).filter Nat.Prime).card ≤ (Finset.Icc 1 s).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
        _ = s := by rw [Nat.card_Icc]; omega
    have hcast : (((Finset.Icc 1 s).filter Nat.Prime).card : ℝ) ≤ (s : ℝ) := by
      exact_mod_cast hcard
    exact le_trans hcast hs_le_sqrt
  have haux := vkPi_lower_aux R hR
  have hpiR : (R : ℝ) * Real.log 2 / 2 - 4 - Real.sqrt (R : ℝ) * Real.log (R : ℝ) ≤
      (((Finset.Icc 1 R).filter Nat.Prime).card : ℝ) * Real.log (R : ℝ) :=
    (div_le_iff₀ hlogpos).mp haux
  have hkey := four_add_two_sqrt_mul_log_le R hR
  have hlogR_nonneg : 0 ≤ Real.log (R : ℝ) := le_of_lt hlogpos
  have hinterval : (((Finset.Ioc s R).filter Nat.Prime).card : ℝ) * Real.log (R : ℝ) =
      (((Finset.Icc 1 R).filter Nat.Prime).card : ℝ) * Real.log (R : ℝ) -
        (((Finset.Icc 1 s).filter Nat.Prime).card : ℝ) * Real.log (R : ℝ) := by
    rw [hsplit]
    ring
  have hgoal : (R : ℝ) * Real.log 2 / 4 ≤
      (((Finset.Ioc s R).filter Nat.Prime).card : ℝ) * Real.log (R : ℝ) := by
    rw [hinterval]
    nlinarith [hpiR, hpi_s, hlogR_nonneg, hkey]
  calc Real.log 2 * (R : ℝ) / 4 / Real.log (R : ℝ)
      = ((R : ℝ) * Real.log 2 / 4) / Real.log (R : ℝ) := by ring
    _ ≤ (((Finset.Ioc ⌊Real.sqrt (R : ℝ)⌋₊ R).filter Nat.Prime).card : ℝ) :=
        (div_le_iff₀ hlogpos).mpr hgoal

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
