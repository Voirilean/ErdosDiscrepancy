import Mathlib
import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound.Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound.PrimeSum
import SelbergSieve.Impl.GreenTao.ChenCount.TripleAmbient.PNT.Chebyshev
import ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux.MeanLogIdentity

noncomputable section
open scoped BigOperators Classical
open MeasureTheory
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.Defs
open ErdosDiscrepancy.Specs.Statements

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound

/-- `h` viewed as an arithmetic function, with value `0` at `0`. -/
noncomputable def toArith (h : ℕ → ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else h n, by simp⟩

@[simp] theorem toArith_apply_of_ne_zero (h : ℕ → ℂ) {n : ℕ} (hn : n ≠ 0) :
    toArith h n = h n := by
  simp [toArith, hn]

@[simp] theorem toArith_zero (h : ℕ → ℂ) : toArith h 0 = 0 := by
  simp [toArith]

/-- `g = h * μ`, the Dirichlet convolution of the completely multiplicative `h`
with the Möbius function. -/
noncomputable def gCM (h : ℕ → ℂ) : ArithmeticFunction ℂ :=
  toArith h * (ArithmeticFunction.moebius : ArithmeticFunction ℂ)

theorem gCM_isMultiplicative {h : ℕ → ℂ} (hcm : IsCompletelyMultiplicative h) :
    (gCM h).IsMultiplicative := by
  have hH : (toArith h).IsMultiplicative := by
    refine ⟨?_, ?_⟩
    · simp [hcm.1]
    · intro m n hcop
      by_cases hm0 : m = 0
      · subst hm0
        have hn1 : n = 1 := (Nat.coprime_zero_left n).mp hcop
        subst hn1
        simp
      by_cases hn0 : n = 0
      · subst hn0
        have hm1 : m = 1 := (Nat.coprime_zero_right m).mp hcop
        subst hm1
        simp
      have hmpos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      have hnpos : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      have hmn0 : m * n ≠ 0 := Nat.mul_ne_zero hm0 hn0
      simp only [toArith_apply_of_ne_zero h hm0, toArith_apply_of_ne_zero h hn0,
        toArith_apply_of_ne_zero h hmn0]
      exact hcm.2 m n hmpos hnpos
  exact hH.mul ArithmeticFunction.isMultiplicative_moebius.intCast

theorem gCM_mul_zeta_eq {h : ℕ → ℂ} : gCM h * (ArithmeticFunction.zeta : ArithmeticFunction ℂ) = toArith h := by
  have hmz : ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℂ) *
      (ArithmeticFunction.zeta : ArithmeticFunction ℂ) = 1 := by
    have hZ := ArithmeticFunction.moebius_mul_coe_zeta
    have h := congrArg (fun f : ArithmeticFunction ℤ => (f : ArithmeticFunction ℂ)) hZ
    simpa using h
  unfold gCM
  rw [mul_assoc, hmz, mul_one]

theorem gCM_z_apply (h : ℕ → ℂ) {n : ℕ} (hn : n ≠ 0) :
    (ArithmeticFunction.zeta : ArithmeticFunction ℂ) n = 1 := by
  change ((ArithmeticFunction.zeta n : ℕ) : ℂ) = 1
  rw [ArithmeticFunction.zeta_apply]
  simp [hn]

theorem gCM_sum_divisors {h : ℕ → ℂ} {n : ℕ} (hn : n ≠ 0) :
    h n = ∑ d ∈ n.divisors, gCM h d := by
  have h1 : (gCM h * (ArithmeticFunction.zeta : ArithmeticFunction ℂ)) n = toArith h n := by
    rw [gCM_mul_zeta_eq]
  rw [ArithmeticFunction.mul_apply] at h1
  have hsum : (∑ x ∈ n.divisorsAntidiagonal, gCM h x.1 * (ArithmeticFunction.zeta : ArithmeticFunction ℂ) x.2)
      = ∑ d ∈ n.divisors, gCM h d := by
    rw [Nat.sum_divisorsAntidiagonal (fun a b => (gCM h) a * (ArithmeticFunction.zeta : ArithmeticFunction ℂ) b)]
    refine Finset.sum_congr rfl fun d hd => ?_
    obtain ⟨hdvd, -⟩ := Nat.mem_divisors.mp hd
    have hpos : 0 < n := Nat.pos_of_ne_zero hn
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hpos
    have hne : n / d ≠ 0 := by
      intro h0
      have : n = d * (n / d) := (Nat.mul_div_cancel' hdvd).symm
      rw [h0, mul_zero] at this
      exact hn this
    rw [gCM_z_apply h hne, mul_one]
  rw [hsum] at h1
  simpa [toArith_apply_of_ne_zero h hn] using h1.symm


theorem gCM_one {h : ℕ → ℂ} (hcm : IsCompletelyMultiplicative h) : gCM h 1 = 1 := by
  have h1 := gCM_sum_divisors (h := h) (n := 1) one_ne_zero
  simpa [hcm.1] using h1.symm

theorem gCM_prime_pow_sum {h : ℕ → ℂ} (hcm : IsCompletelyMultiplicative h)
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    h (p ^ k) = ∑ j ∈ Finset.range (k + 1), gCM h (p ^ j) := by
  have hne : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
  have h1 := gCM_sum_divisors (h := h) hne
  rw [Nat.divisors_prime_pow hp k] at h1
  rw [Finset.sum_map] at h1
  simpa using h1

theorem gCM_prime_pow {h : ℕ → ℂ} (hcm : IsCompletelyMultiplicative h)
    {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 1 ≤ k) :
    gCM h (p ^ k) = h (p ^ k) - h (p ^ (k - 1)) := by
  have hk' : (k - 1) + 1 = k := Nat.sub_add_cancel hk
  have hsum := gCM_prime_pow_sum hcm hp k
  have hsum' := gCM_prime_pow_sum hcm hp (k - 1)
  have hsplit : ∑ j ∈ Finset.range (k + 1), gCM h (p ^ j)
      = h (p ^ (k - 1)) + gCM h (p ^ k) := by
    calc ∑ j ∈ Finset.range (k + 1), gCM h (p ^ j)
        = ∑ j ∈ Finset.range k, gCM h (p ^ j) + gCM h (p ^ k) :=
          Finset.sum_range_succ _ k
      _ = ∑ j ∈ Finset.range ((k - 1) + 1), gCM h (p ^ j) + gCM h (p ^ k) := by
          rw [hk']
      _ = h (p ^ (k - 1)) + gCM h (p ^ k) := by rw [← hsum']
  have hpoweq : h (p ^ k) = h (p ^ (k - 1)) + gCM h (p ^ k) := by
    rw [← hsplit, ← hsum]
  have hsub : h (p ^ k) - h (p ^ (k - 1)) = gCM h (p ^ k) := by
    rw [hpoweq, add_sub_cancel_left]
  exact hsub.symm


theorem hcm_pow {h : ℕ → ℂ} (hcm : IsCompletelyMultiplicative h) {p : ℕ} (hp1 : 1 ≤ p) :
    ∀ k : ℕ, h (p ^ k) = (h p) ^ k := by
  intro k
  induction k with
  | zero => simpa using hcm.1
  | succ k ih =>
      calc h (p ^ (k + 1)) = h (p ^ k * p) := by rw [pow_succ]
        _ = h (p ^ k) * h p := hcm.2 (p ^ k) p (by have := pow_pos (show 0 < p by omega) k; omega) hp1
        _ = (h p) ^ k * h p := by rw [ih]
        _ = (h p) ^ (k + 1) := by rw [pow_succ]

theorem gCM_prime_pow_formula {h : ℕ → ℂ} (hcm : IsCompletelyMultiplicative h)
    {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 1 ≤ k) :
    gCM h (p ^ k) = (h p) ^ (k - 1) * (h p - 1) := by
  rw [gCM_prime_pow hcm hp hk, hcm_pow hcm hp.one_le k, hcm_pow hcm hp.one_le (k - 1)]
  nth_rewrite 1 [show k = (k - 1) + 1 by omega]
  rw [pow_succ]
  ring

theorem norm_gCM_prime_pow_le_two {h : ℕ → ℂ} (hcm : IsCompletelyMultiplicative h)
    (h1 : ∀ n : ℕ, 1 ≤ n → ‖h n‖ ≤ 1)
    {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 1 ≤ k) :
    ‖gCM h (p ^ k)‖ ≤ 2 := by
  rw [gCM_prime_pow_formula hcm hp hk, norm_mul, norm_pow]
  have hhp : ‖h p‖ ≤ 1 := h1 p hp.one_le
  have hpow : ‖h p‖ ^ (k - 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) hhp
  have hdiff : ‖h p - 1‖ ≤ 2 := by
    calc ‖h p - 1‖ ≤ ‖h p‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 2 := by rw [norm_one]; linarith
  nlinarith [norm_nonneg (h p), norm_nonneg (h p - 1), hpow, hdiff]


lemma factorization_prime_pow_apply {p : ℕ} (hp : p.Prime) (j q : ℕ) :
    (p ^ j).factorization q = if q = p then j else 0 := by
  rw [Nat.factorization_pow]
  rw [Nat.Prime.factorization hp]
  by_cases hq : q = p
  · subst hq
    simp
  · have hqp : p ≠ q := fun h => hq h.symm
    simp [Finsupp.single_apply, hqp]
    rw [if_neg hq]

lemma factorization_split_prime {p : ℕ} (hp : p.Prime) {m : ℕ} (hm : 1 ≤ m) :
    ∃ j r : ℕ, m = p ^ j * r ∧ ¬ p ∣ r ∧ j = m.factorization p ∧ r = m / p ^ j := by
  have hm0 : m ≠ 0 := by omega
  let j := m.factorization p
  let r := m / p ^ j
  have hle : (p ^ j).factorization ≤ m.factorization := by
    intro q
    rw [factorization_prime_pow_apply hp]
    by_cases hq : q = p
    · subst hq; simp [j]
    · simp [hq]
  have hdvd : p ^ j ∣ m := (Nat.factorization_le_iff_dvd (pow_ne_zero j hp.ne_zero) hm0).mp hle
  have hmul : p ^ j * r = m := Nat.mul_div_cancel' hdvd
  have hpr : ¬ p ∣ r := by
    intro hpr
    have hr0 : r ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hmul
      omega
    have hpj : (p ^ j * r).factorization p = (p ^ j).factorization p + r.factorization p := by
      rw [Nat.factorization_mul (pow_ne_zero j hp.ne_zero) hr0]
      rfl
    rw [factorization_prime_pow_apply hp, if_pos rfl] at hpj
    have h1 : 1 ≤ r.factorization p := (hp.dvd_iff_one_le_factorization hr0).mp hpr
    have hjm : m.factorization p = j := by simp [j]
    rw [hmul, hjm] at hpj
    omega
  exact ⟨j, r, hmul.symm, hpr, rfl, rfl⟩

theorem gCM_prime_pow_mul_norm_le_two {h : ℕ → ℂ} (hcm : IsCompletelyMultiplicative h)
    (h1 : ∀ n : ℕ, 1 ≤ n → ‖h n‖ ≤ 1)
    {p : ℕ} (hp : p.Prime) {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    ‖gCM h (p ^ k * m)‖ ≤ 2 * ‖gCM h m‖ := by
  obtain ⟨j, r, hmr, hpr, hjdef, hrdef⟩ := factorization_split_prime hp hm
  have hm0 : m ≠ 0 := by omega
  have hr1 : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    rw [hr0, mul_zero] at hmr
    omega
  have hcopr : Nat.Coprime p r := (hp.coprime_iff_not_dvd).mpr hpr
  have hcopj : Nat.Coprime (p ^ j) r := hcopr.pow_left j
  have hcopkj : Nat.Coprime (p ^ (k + j)) r := hcopr.pow_left (k + j)
  have hmj : gCM h m = gCM h (p ^ j) * gCM h r := by
    rw [hmr]
    exact (gCM_isMultiplicative hcm).2 hcopj
  have hpk : p ^ k * m = p ^ (k + j) * r := by
    rw [hmr, ← mul_assoc, ← pow_add]
  have hmul : gCM h (p ^ k * m) = gCM h (p ^ (k + j)) * gCM h r := by
    rw [hpk]
    exact (gCM_isMultiplicative hcm).2 hcopkj
  by_cases hj0 : j = 0
  · subst j
    simp only [hj0, pow_zero, one_mul, add_zero] at hmj hmul hpk ⊢
    rw [gCM_one hcm, one_mul] at hmj
    rw [hmul, norm_mul]
    have hnorm : ‖gCM h (p ^ k)‖ ≤ 2 := norm_gCM_prime_pow_le_two hcm h1 hp hk
    have hrnorm : 0 ≤ ‖gCM h r‖ := norm_nonneg _
    calc ‖gCM h (p ^ k)‖ * ‖gCM h r‖ ≤ 2 * ‖gCM h r‖ :=
          mul_le_mul_of_nonneg_right hnorm hrnorm
      _ = 2 * ‖gCM h m‖ := by rw [hmj]
  · have hjk : 1 ≤ j := by omega
    have hkadd : 1 ≤ k + j := by omega
    have hformk := gCM_prime_pow_formula hcm hp hkadd
    have hformj := gCM_prime_pow_formula hcm hp hjk
    have hpow_norm : ‖(h p) ^ (k + j - 1)‖ ≤ ‖(h p) ^ (j - 1)‖ := by
      rw [norm_pow, norm_pow]
      have hhp : ‖h p‖ ≤ 1 := h1 p hp.one_le
      have hnonneg : 0 ≤ ‖h p‖ := norm_nonneg _
      have hexp : j - 1 ≤ k + j - 1 := by omega
      exact pow_le_pow_of_le_one hnonneg hhp hexp
    have hle : ‖gCM h (p ^ (k + j))‖ ≤ ‖gCM h (p ^ j)‖ := by
      rw [hformk, hformj, norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right hpow_norm (norm_nonneg _)
    rw [hmul, norm_mul]
    calc ‖gCM h (p ^ (k + j))‖ * ‖gCM h r‖
        ≤ ‖gCM h (p ^ j)‖ * ‖gCM h r‖ :=
          mul_le_mul_of_nonneg_right hle (norm_nonneg _)
      _ = ‖gCM h (p ^ j) * gCM h r‖ := by rw [norm_mul]
      _ = ‖gCM h m‖ := by rw [← hmj]
      _ ≤ 2 * ‖gCM h m‖ := by
          have := norm_nonneg (gCM h m); linarith


lemma nat_eq_prod_primeFactors_factorization {n : ℕ} (hn : n ≠ 0) :
    n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
  calc n = n.factorization.prod (fun p e => p ^ e) :=
        (Nat.factorization_prod_pow_eq_self hn).symm
    _ = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
        rw [Finsupp.prod_of_support_subset (n.factorization)
          (by rw [Nat.support_factorization]) (fun p e => p ^ e) (by intro p hp; simp)]

theorem arith_prod_pairwise {f : ArithmeticFunction ℂ} (hf : f.IsMultiplicative)
    {ι : Type*} {s : Finset ι} {a : ι → ℕ}
    (ha1 : ∀ i ∈ s, 1 ≤ a i)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (a i) (a j)) :
    f (∏ i ∈ s, a i) = ∏ i ∈ s, f (a i) := by
  classical
  revert ha1 hcop
  let p : Finset ι → Prop := fun t =>
    (∀ i ∈ t, 1 ≤ a i) → (∀ i ∈ t, ∀ j ∈ t, i ≠ j → Nat.Coprime (a i) (a j)) →
      f (∏ i ∈ t, a i) = ∏ i ∈ t, f (a i)
  change p s
  refine Finset.induction_on s ?_ ?_
  · intro ha1 hcop
    simpa using hf.map_one
  · intro x s hx ih ha1 hcop
    have ha1s : ∀ i ∈ s, 1 ≤ a i := fun i hi => ha1 i (Finset.mem_insert_of_mem hi)
    have hcops : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (a i) (a j) :=
      fun i hi j hj hij => hcop i (Finset.mem_insert_of_mem hi)
        j (Finset.mem_insert_of_mem hj) hij
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    have hcopx : Nat.Coprime (a x) (∏ i ∈ s, a i) := by
      apply Nat.Coprime.prod_right
      intro i hi
      exact hcop x (Finset.mem_insert_self x s) i (Finset.mem_insert_of_mem hi)
        (fun hxi => hx (hxi ▸ hi))
    rw [hf.2 hcopx, ih ha1s hcops]

theorem gCM_eq_prod_primeFactors {h : ℕ → ℂ} (hcm : IsCompletelyMultiplicative h)
    {n : ℕ} (hn : 1 ≤ n) :
    gCM h n = ∏ p ∈ n.primeFactors, gCM h (p ^ n.factorization p) := by
  have hn0 : n ≠ 0 := by omega
  conv_lhs => rw [nat_eq_prod_primeFactors_factorization hn0]
  apply arith_prod_pairwise (gCM_isMultiplicative hcm)
  · intro p hp
    have hpprime : p.Prime := (Nat.mem_primeFactors.mp hp).1
    exact Nat.one_le_pow _ _ (by have := hpprime.two_le; omega)
  · intro p hp q hq hpq
    have hpprime : p.Prime := (Nat.mem_primeFactors.mp hp).1
    have hqprime : q.Prime := (Nat.mem_primeFactors.mp hq).1
    have hnot : ¬ p ∣ q := fun hdvd => by
      have heq : p = q := (Nat.prime_dvd_prime_iff_eq hpprime hqprime).mp hdvd
      exact hpq heq
    have hcop : Nat.Coprime p q := (hpprime.coprime_iff_not_dvd).mpr hnot
    exact (hcop.pow_left (n.factorization p)).pow_right (n.factorization q)

theorem norm_gCM_eq_prod_primeFactors {h : ℕ → ℂ} (hcm : IsCompletelyMultiplicative h)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖gCM h n‖ = ∏ p ∈ n.primeFactors, ‖gCM h (p ^ n.factorization p)‖ := by
  rw [gCM_eq_prod_primeFactors hcm hn, norm_prod]

theorem norm_gCM_le_self {h : ℕ → ℂ} (hcm : IsCompletelyMultiplicative h)
    (h1 : ∀ n : ℕ, 1 ≤ n → ‖h n‖ ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    ‖gCM h n‖ ≤ (n : ℝ) := by
  rw [norm_gCM_eq_prod_primeFactors hcm hn]
  have hn0 : n ≠ 0 := by omega
  have hprod : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p := by
    have := nat_eq_prod_primeFactors_factorization hn0
    have hcast : (n : ℝ) = ((∏ p ∈ n.primeFactors, p ^ n.factorization p : ℕ) : ℝ) := by
      exact_mod_cast this
    rw [hcast]
    push_cast
    rfl
  rw [hprod]
  apply Finset.prod_le_prod
  · intro p hp
    exact norm_nonneg _
  · intro p hp
    have hpprime : p.Prime := (Nat.mem_primeFactors.mp hp).1
    have hpk : 1 ≤ p ^ n.factorization p := Nat.one_le_pow _ _ (by have := hpprime.two_le; omega)
    -- Need `‖G(p^k)‖ ≤ p^k`; handle k=0 separately.
    by_cases hk0 : n.factorization p = 0
    · simp [hk0, gCM_one hcm]
    · have hk1 : 1 ≤ n.factorization p := by omega
      have hbound : ‖gCM h (p ^ n.factorization p)‖ ≤ 2 :=
        norm_gCM_prime_pow_le_two hcm h1 hpprime hk1
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpprime.two_le
      have hppow_ge : (2 : ℝ) ≤ (p : ℝ) ^ n.factorization p := by
        have hp1 : (1 : ℝ) ≤ (p : ℝ) := by linarith
        calc (2 : ℝ) ≤ (p : ℝ) := hp2
          _ = (p : ℝ) ^ 1 := by rw [pow_one]
          _ ≤ (p : ℝ) ^ n.factorization p := pow_le_pow_right₀ hp1 hk1
      exact hbound.trans hppow_ge


lemma one_div_log_le_three_halves {m : ℕ} (hm : 2 ≤ m) :
    1 / Real.log (m : ℝ) ≤ (3 : ℝ) / 2 := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlog2 : (2 : ℝ) / 3 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    norm_num at this ⊢
    linarith
  have hlogm : (2 : ℝ) / 3 ≤ Real.log (m : ℝ) :=
    le_trans hlog2 (Real.log_le_log (by norm_num) hmR)
  have hpos : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
  rw [div_le_iff₀ hpos]
  nlinarith

lemma sum_inv_log_le {N : ℕ} (hN : 65536 ≤ N) :
    ∑ m ∈ Finset.Icc 2 (N - 1), (1 : ℝ) / Real.log (m : ℝ) ≤
      5 * (N : ℝ) / Real.log (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogNpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  let M : ℕ := Nat.sqrt N
  have hM2 : 2 ≤ M := by
    have h4 : 2 * 2 ≤ N := by omega
    have h : 2 ≤ Nat.sqrt N := Nat.le_sqrt.mpr h4
    simpa [M] using h
  have hMN : M + 1 ≤ N := by
    have hMle : M ≤ N := by simpa [M] using Nat.sqrt_le_self N
    have hMlt : M < N := by
      have hN2' : (2 : ℕ) ≤ N := by omega
      have hNsq : N < N ^ 2 := by nlinarith
      have h := (Nat.sqrt_lt' (m := N) (n := N)).mpr hNsq
      simpa [M] using h
    omega
  have hIccIco : Finset.Icc 2 (N - 1) = Finset.Ico 2 N := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hIccIco]
  have hsplit : ∑ m ∈ Finset.Ico 2 N, (1 : ℝ) / Real.log (m : ℝ)
      = (∑ m ∈ Finset.Ico 2 (M + 1), (1 : ℝ) / Real.log (m : ℝ))
        + ∑ m ∈ Finset.Ico (M + 1) N, (1 : ℝ) / Real.log (m : ℝ) := by
    have hcon := Finset.sum_Ico_consecutive (fun m : ℕ => (1 : ℝ) / Real.log (m : ℝ))
      (show 2 ≤ M + 1 by omega) hMN
    linarith
  rw [hsplit]
  have hMle_sqrt : (M : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have h := Nat.sqrt_le N
    simp only [M, pow_two]
    exact_mod_cast h
  have hNlt_sq : N < (M + 1) ^ 2 := by
    have h := (Nat.sqrt_lt (m := N) (n := M + 1)).mp (by omega : Nat.sqrt N < M + 1)
    simpa [M, pow_two] using h
  have hfirst : ∑ m ∈ Finset.Ico 2 (M + 1), (1 : ℝ) / Real.log (m : ℝ) ≤ (3 : ℝ) / 2 * M := by
    calc ∑ m ∈ Finset.Ico 2 (M + 1), (1 : ℝ) / Real.log (m : ℝ)
        ≤ ∑ _m ∈ Finset.Ico 2 (M + 1), ((3 : ℝ) / 2) := by
          apply Finset.sum_le_sum
          intro m hm
          rw [Finset.mem_Ico] at hm
          exact one_div_log_le_three_halves hm.1
      _ = ((Finset.Ico 2 (M + 1)).card : ℝ) * ((3 : ℝ) / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M : ℝ) * ((3 : ℝ) / 2) := by
          apply mul_le_mul_of_nonneg_right _ (by norm_num)
          rw [Nat.card_Ico]
          have hle : M + 1 - 2 ≤ M := by omega
          exact_mod_cast hle
      _ = (3 : ℝ) / 2 * (M : ℝ) := by ring
  have hsecond : ∑ m ∈ Finset.Ico (M + 1) N, (1 : ℝ) / Real.log (m : ℝ)
      ≤ 2 * (N : ℝ) / Real.log (N : ℝ) := by
    have hterm : ∀ m ∈ Finset.Ico (M + 1) N,
        (1 : ℝ) / Real.log (m : ℝ) ≤ 2 / Real.log (N : ℝ) := by
      intro m hm
      rw [Finset.mem_Ico] at hm
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hmsqrt : Real.sqrt (N : ℝ) < (m : ℝ) := by
        rw [Real.sqrt_lt' hmpos]
        have hle : (M + 1 : ℕ) ≤ m := hm.1
        have hleR : ((M + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hle
        have hsq : ((M + 1 : ℕ) : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by
          have hnonneg : (0 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by positivity
          nlinarith
        have hNlt : (N : ℝ) < ((M + 1 : ℕ) : ℝ) ^ 2 := by
          exact_mod_cast hNlt_sq
        exact lt_of_lt_of_le hNlt hsq
      have hloglt : Real.log (Real.sqrt (N : ℝ)) < Real.log (m : ℝ) :=
        Real.log_lt_log (Real.sqrt_pos.mpr hNpos) hmsqrt
      rw [Real.log_sqrt (le_of_lt hNpos)] at hloglt
      have hmlogpos : 0 < Real.log (m : ℝ) := by linarith
      rw [div_le_div_iff₀ hmlogpos hlogNpos]
      nlinarith
    calc ∑ m ∈ Finset.Ico (M + 1) N, (1 : ℝ) / Real.log (m : ℝ)
        ≤ ∑ _m ∈ Finset.Ico (M + 1) N, (2 / Real.log (N : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = ((N - (M + 1) : ℕ) : ℝ) * (2 / Real.log (N : ℝ)) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (2 / Real.log (N : ℝ)) := by
          have hcard : ((N - (M + 1) : ℕ) : ℝ) ≤ (N : ℝ) := by
            exact_mod_cast Nat.sub_le N (M + 1)
          have hnonneg : 0 ≤ 2 / Real.log (N : ℝ) := by positivity
          exact mul_le_mul_of_nonneg_right hcard hnonneg
      _ = 2 * (N : ℝ) / Real.log (N : ℝ) := by ring
  have hfirst_bound : ∑ m ∈ Finset.Ico 2 (M + 1), (1 : ℝ) / Real.log (m : ℝ)
      ≤ 3 * (N : ℝ) / Real.log (N : ℝ) := by
    have hlog_le : Real.log (N : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
      have h := Real.log_le_rpow_div (le_of_lt hNpos) (by norm_num : (0 : ℝ) < 1 / 2)
      have hsqrt : (N : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt (N : ℝ) := (Real.sqrt_eq_rpow (N : ℝ)).symm
      rw [hsqrt] at h
      norm_num at h
      linarith
    have hstep : (3 : ℝ) / 2 * (M : ℝ) ≤ (3 : ℝ) / 2 * Real.sqrt (N : ℝ) :=
      mul_le_mul_of_nonneg_left hMle_sqrt (by norm_num)
    have hsqrt_bound : (3 : ℝ) / 2 * Real.sqrt (N : ℝ)
        ≤ 3 * (N : ℝ) / Real.log (N : ℝ) := by
      rw [le_div_iff₀ hlogNpos]
      nlinarith [Real.sqrt_pos.mpr hNpos, hlog_le, Real.sq_sqrt (le_of_lt hNpos)]
    exact le_trans (le_trans hfirst hstep) hsqrt_bound
  calc ∑ m ∈ Finset.Ico 2 (M + 1), (1 : ℝ) / Real.log (m : ℝ)
          + ∑ m ∈ Finset.Ico (M + 1) N, (1 : ℝ) / Real.log (m : ℝ)
      ≤ 3 * (N : ℝ) / Real.log (N : ℝ) + 2 * (N : ℝ) / Real.log (N : ℝ) :=
        add_le_add hfirst_bound hsecond
    _ = 5 * (N : ℝ) / Real.log (N : ℝ) := by ring


noncomputable def aCM (h : ℕ → ℂ) (n : ℕ) : ℝ := ‖gCM h n‖

noncomputable def SCM (h : ℕ → ℂ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, aCM h n / (n : ℝ)

lemma aCM_nonneg (h : ℕ → ℂ) (n : ℕ) : 0 ≤ aCM h n := norm_nonneg _

lemma aCM_one {h : ℕ → ℂ} (hcm : IsCompletelyMultiplicative h) : aCM h 1 = 1 := by
  simp [aCM, gCM_one hcm]

lemma SCM_ge_one {h : ℕ → ℂ} (hcm : IsCompletelyMultiplicative h) {N : ℕ} (hN : 1 ≤ N) :
    (1 : ℝ) ≤ SCM h N := by
  have hmem : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_refl 1, hN⟩
  have hnonneg : ∀ n ∈ Finset.Icc 1 N, 0 ≤ aCM h n / (n : ℝ) := by
    intro n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp hn).1
    exact div_nonneg (aCM_nonneg h n) hnpos.le
  have hsingle : aCM h 1 / (1 : ℝ) = 1 := by
    rw [aCM_one hcm]; norm_num
  have hle := Finset.single_le_sum hnonneg hmem
  simpa [hsingle] using hle

lemma sum_vonMangoldt_Icc_eq_Iic (k : ℕ) :
    ∑ d ∈ Finset.Icc 1 k, ArithmeticFunction.vonMangoldt d =
      ∑ d ∈ Finset.Iic k, ArithmeticFunction.vonMangoldt d := by
  have hsub : Finset.Icc 1 k ⊆ Finset.Iic k := by
    intro x hx
    exact Finset.mem_Iic.mpr (Finset.mem_Icc.mp hx).2
  refine Finset.sum_subset hsub ?_
  intro x hx hxnot
  have hxle : x ≤ k := Finset.mem_Iic.mp hx
  have hxlt : x < 1 := by
    by_contra h
    push_neg at h
    exact hxnot (Finset.mem_Icc.mpr ⟨h, hxle⟩)
  have hx0 : x = 0 := by omega
  subst x
  simp [ArithmeticFunction.vonMangoldt]

lemma sum_log_eq_divisor_sum {h : ℕ → ℂ} (hcm : IsCompletelyMultiplicative h) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, aCM h n * Real.log (n : ℝ) =
      ∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d *
        ∑ m ∈ Finset.Icc 1 (N / d), aCM h (d * m) := by
  calc ∑ n ∈ Finset.Icc 1 N, aCM h n * Real.log (n : ℝ)
      = ∑ n ∈ Finset.Icc 1 N, aCM h n * ∑ d ∈ n.divisors, ArithmeticFunction.vonMangoldt d := by
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [ArithmeticFunction.vonMangoldt_sum]
      _ = ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors,
            aCM h n * ArithmeticFunction.vonMangoldt d := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.mul_sum]
      _ = ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors,
            aCM h (d * (n / d)) * ArithmeticFunction.vonMangoldt d := by
        refine Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun d hd => ?_
        have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
        rw [Nat.mul_div_cancel' hdvd]
      _ = ∑ d ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 (N / d),
            aCM h (d * m) * ArithmeticFunction.vonMangoldt d :=
        ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux.MeanLog.sum_divisors_swap
          N (fun d m => aCM h (d * m) * ArithmeticFunction.vonMangoldt d)
      _ = ∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d *
            ∑ m ∈ Finset.Icc 1 (N / d), aCM h (d * m) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        ring

lemma sum_aCM_prime_pow_mul_le {h : ℕ → ℂ} (hcm : IsCompletelyMultiplicative h)
    (h1 : ∀ n : ℕ, 1 ≤ n → ‖h n‖ ≤ 1) {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 1 ≤ k)
    (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 (N / p ^ k), aCM h (p ^ k * m) ≤
      2 * ∑ m ∈ Finset.Icc 1 (N / p ^ k), aCM h m := by
  calc ∑ m ∈ Finset.Icc 1 (N / p ^ k), aCM h (p ^ k * m)
      ≤ ∑ m ∈ Finset.Icc 1 (N / p ^ k), 2 * aCM h m := by
        apply Finset.sum_le_sum
        intro m hm
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        exact gCM_prime_pow_mul_norm_le_two hcm h1 hp hk hm1
    _ = 2 * ∑ m ∈ Finset.Icc 1 (N / p ^ k), aCM h m := by
        rw [Finset.mul_sum]

lemma sum_log_le_psi {Cψ : ℝ}
    (hCψ : ∀ x : ℝ, 0 ≤ x →
      ∑ n ∈ Finset.Iic ⌊x⌋₊, ArithmeticFunction.vonMangoldt n ≤ Cψ * x)
    (hCψnn : 0 ≤ Cψ)
    {h : ℕ → ℂ} (hcm : IsCompletelyMultiplicative h)
    (h1 : ∀ n : ℕ, 1 ≤ n → ‖h n‖ ≤ 1) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, aCM h n * Real.log (n : ℝ) ≤
      2 * Cψ * (N : ℝ) * SCM h N := by
  rw [sum_log_eq_divisor_sum hcm N]
  have hstep : ∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d *
        ∑ m ∈ Finset.Icc 1 (N / d), aCM h (d * m) ≤
      2 * ∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d *
        ∑ m ∈ Finset.Icc 1 (N / d), aCM h m := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro d hd
    by_cases hpp : IsPrimePow d
    · obtain ⟨p, k, hp, hkpos, hpk⟩ := (isPrimePow_nat_iff d).mp hpp
      have hk : 1 ≤ k := hkpos
      have hsum := sum_aCM_prime_pow_mul_le hcm h1 hp hk N
      have hval : d = p ^ k := hpk.symm
      rw [hval]
      calc ArithmeticFunction.vonMangoldt (p ^ k) *
            ∑ m ∈ Finset.Icc 1 (N / p ^ k), aCM h (p ^ k * m)
          ≤ ArithmeticFunction.vonMangoldt (p ^ k) *
              (2 * ∑ m ∈ Finset.Icc 1 (N / p ^ k), aCM h m) :=
            mul_le_mul_of_nonneg_left hsum ArithmeticFunction.vonMangoldt_nonneg
        _ = 2 * (ArithmeticFunction.vonMangoldt (p ^ k) *
              ∑ m ∈ Finset.Icc 1 (N / p ^ k), aCM h m) := by ring
    · have hzero : ArithmeticFunction.vonMangoldt d = 0 :=
        ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp
      simp [hzero]
  refine le_trans hstep ?_
  have hswap : ∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d *
        ∑ m ∈ Finset.Icc 1 (N / d), aCM h m
      = ∑ m ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 (N / m),
          ArithmeticFunction.vonMangoldt d * aCM h m := by
    have hcomm := ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux.MeanLog.sum_hyperbola_comm
      N (fun d m => ArithmeticFunction.vonMangoldt d * aCM h m)
    -- rewrite LHS to match h
    calc ∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d *
          ∑ m ∈ Finset.Icc 1 (N / d), aCM h m
        = ∑ d ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 (N / d),
            ArithmeticFunction.vonMangoldt d * aCM h m := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.mul_sum]
      _ = ∑ m ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 (N / m),
            ArithmeticFunction.vonMangoldt d * aCM h m := hcomm
  have hfinal : ∑ m ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 (N / m),
        ArithmeticFunction.vonMangoldt d * aCM h m ≤
      Cψ * (N : ℝ) * SCM h N := by
    calc ∑ m ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 (N / m),
          ArithmeticFunction.vonMangoldt d * aCM h m
        ≤ ∑ m ∈ Finset.Icc 1 N, (Cψ * (N : ℝ) / (m : ℝ)) * aCM h m := by
          apply Finset.sum_le_sum
          intro m hm
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
          have hpsi := hCψ ((N / m : ℕ) : ℝ) (by positivity)
          have hfloor : ⌊((N / m : ℕ) : ℝ)⌋₊ = N / m := by simp
          rw [hfloor] at hpsi
          have hsumψ : ∑ d ∈ Finset.Icc 1 (N / m), ArithmeticFunction.vonMangoldt d ≤
              Cψ * ((N / m : ℕ) : ℝ) := by
            rw [sum_vonMangoldt_Icc_eq_Iic]
            exact hpsi
          have hdivcast : ((N / m : ℕ) : ℝ) ≤ (N : ℝ) / (m : ℝ) := by
            rw [le_div_iff₀ hmpos]
            have h := Nat.div_mul_le_self N m
            have hcast : ((N / m : ℕ) : ℝ) * (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast h
            simpa [mul_comm] using hcast
          rw [← Finset.sum_mul]
          apply mul_le_mul_of_nonneg_right _ (aCM_nonneg h m)
          calc ∑ d ∈ Finset.Icc 1 (N / m), ArithmeticFunction.vonMangoldt d
              ≤ Cψ * ((N / m : ℕ) : ℝ) := hsumψ
            _ ≤ Cψ * ((N : ℝ) / (m : ℝ)) := mul_le_mul_of_nonneg_left hdivcast hCψnn
            _ = Cψ * (N : ℝ) / (m : ℝ) := by ring
      _ = Cψ * (N : ℝ) * SCM h N := by
          rw [SCM, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          ring
  rw [hswap]
  calc 2 * ∑ m ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 (N / m),
        ArithmeticFunction.vonMangoldt d * aCM h m
      ≤ 2 * (Cψ * (N : ℝ) * SCM h N) := mul_le_mul_of_nonneg_left hfinal (by norm_num)
    _ = 2 * Cψ * (N : ℝ) * SCM h N := by ring


lemma sum_log_div_eq (a : ℕ → ℝ) :
    ∀ N : ℕ, 1 ≤ N →
      ∑ n ∈ Finset.Icc 1 N, a n * Real.log ((N : ℝ) / (n : ℝ)) =
        ∑ m ∈ Finset.Icc 1 (N - 1),
          (∑ n ∈ Finset.Icc 1 m, a n) * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
      simp
  | succ N hN ih =>
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hN1pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N + 1)
      have hN1 : (N + 1) - 1 = N := by omega
      have hsplit : ∑ n ∈ Finset.Icc 1 (N + 1),
          a n * Real.log (((N + 1 : ℕ) : ℝ) / (n : ℝ))
          = (∑ n ∈ Finset.Icc 1 N, a n * Real.log (((N + 1 : ℕ) : ℝ) / (n : ℝ)))
            + a (N + 1) * Real.log (((N + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) := by
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1)]
      rw [hsplit]
      have hlast : a (N + 1) * Real.log (((N + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) = 0 := by
        rw [div_self (ne_of_gt hN1pos), Real.log_one, mul_zero]
      rw [hlast, add_zero]
      have hshift : ∑ n ∈ Finset.Icc 1 N,
          a n * Real.log (((N + 1 : ℕ) : ℝ) / (n : ℝ))
          = ∑ n ∈ Finset.Icc 1 N,
              (a n * Real.log ((N : ℝ) / (n : ℝ))
                + a n * Real.log (((N + 1 : ℕ) : ℝ) / (N : ℝ))) := by
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
        have hlogeq : Real.log (((N + 1 : ℕ) : ℝ) / (n : ℝ))
            = Real.log ((N : ℝ) / (n : ℝ)) + Real.log (((N + 1 : ℕ) : ℝ) / (N : ℝ)) := by
          rw [Real.log_div (by positivity) (ne_of_gt hnpos),
            Real.log_div (by positivity) (ne_of_gt hnpos),
            Real.log_div (by positivity) (ne_of_gt hNpos)]
          push_cast
          ring
        rw [hlogeq, mul_add]
      rw [hshift, Finset.sum_add_distrib, ← Finset.sum_mul, ih, hN1]
      conv_rhs => rw [show N = (N - 1) + 1 by omega]
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ (N - 1) + 1)]
      rw [show N - 1 + 1 = N by omega]
      push_cast
      rw [Real.log_div (by positivity) (ne_of_gt hNpos)]


noncomputable def ACM (h : ℕ → ℂ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, aCM h n

lemma SCM_mono {h : ℕ → ℂ} {m N : ℕ} (hmN : m ≤ N) :
    SCM h m ≤ SCM h N := by
  rw [SCM, SCM]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.Icc_subset_Icc_right hmN
  · intro n hn hnnot
    have hnpos : (0 : ℝ) < (n : ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp hn).1
    exact div_nonneg (aCM_nonneg h n) hnpos.le

lemma exp_ten_le_65536 : Real.exp 10 ≤ 65536 := by
  have h1 : Real.exp 1 ≤ 3 := by
    have := Real.exp_one_lt_d9
    linarith
  have hpow : (Real.exp 1) ^ 10 ≤ (3 : ℝ) ^ 10 :=
    pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) h1 10
  have hexp : Real.exp 10 = (Real.exp 1) ^ 10 := by
    have h := Real.exp_nat_mul (1 : ℝ) 10
    simpa using h
  rw [hexp]
  have h3 : (3 : ℝ) ^ 10 ≤ 65536 := by norm_num
  exact le_trans hpow h3

set_option maxHeartbeats 1000000 in
theorem hr_bound :
    ∃ K : ℝ, 0 < K ∧
      ∀ (h : ℕ → ℂ), IsCompletelyMultiplicative h →
        (∀ n : ℕ, 1 ≤ n → ‖h n‖ ≤ 1) →
        ∀ N : ℕ, 2 ≤ N →
          ACM h N ≤ K * (N : ℝ) / Real.log (N : ℝ) * SCM h N := by
  obtain ⟨Cψ, hCψpos, hCψ⟩ := Selberg.chebyshev_psi_linear_bound
  let K : ℝ := max 10000000000 (8 * Cψ + 8)
  have hKbig : (10000000000 : ℝ) ≤ K := le_max_left _ _
  have hKC : 8 * Cψ + 8 ≤ K := le_max_right _ _
  have hKpos : 0 < K := lt_of_lt_of_le (by norm_num) hKbig
  refine ⟨K, hKpos, ?_⟩
  intro h hcm h1 N
  induction N using Nat.strong_induction_on with
  | h N ih =>
      intro hN
      have hN1 : 1 ≤ N := by omega
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hlogNpos : 0 < Real.log (N : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < N))
      by_cases hsmall : N < 65536
      · -- base range
        have hA_le : ACM h N ≤ (N : ℝ) ^ 2 := by
          rw [ACM]
          calc ∑ n ∈ Finset.Icc 1 N, aCM h n
              ≤ ∑ _n ∈ Finset.Icc 1 N, (N : ℝ) := by
                apply Finset.sum_le_sum
                intro n hn
                have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
                have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
                have hle := norm_gCM_le_self hcm h1 hn1
                have hleN : ((n : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnN
                exact le_trans hle hleN
            _ = (N : ℝ) ^ 2 := by
                rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
                have hcard : (N + 1 - 1 : ℕ) = N := by omega
                rw [hcard]
                push_cast
                ring
        have hSge : (1 : ℝ) ≤ SCM h N := SCM_ge_one hcm hN1
        have hNle : (N : ℝ) ≤ 65535 := by exact_mod_cast (by omega : N ≤ 65535)
        have hlog_le : Real.log (N : ℝ) ≤ (N : ℝ) := by
          have h := Real.log_le_sub_one_of_pos hNpos
          linarith
        have hNK : (N : ℝ) * Real.log (N : ℝ) ≤ K := by
          have hsq : (N : ℝ) * (N : ℝ) ≤ (65535 : ℝ) ^ 2 := by nlinarith
          have hK65535 : (65535 : ℝ) ^ 2 ≤ K := by
            have hbig := hKbig
            norm_num at hbig ⊢
            linarith
          nlinarith
        have hdiv_ge : (1 : ℝ) ≤ (N : ℝ) / Real.log (N : ℝ) := by
          rw [le_div_iff₀ hlogNpos]
          linarith
        have hScm_nonneg : 0 ≤ SCM h N := le_trans zero_le_one hSge
        calc ACM h N ≤ (N : ℝ) ^ 2 := hA_le
          _ = (N : ℝ) * (N : ℝ) := by ring
          _ ≤ (K / Real.log (N : ℝ)) * (N : ℝ) := by
            have hKdiv : (N : ℝ) ≤ K / Real.log (N : ℝ) := by
              rw [le_div_iff₀ hlogNpos]
              -- need N*logN ≤ K
              exact hNK
            exact mul_le_mul_of_nonneg_right hKdiv (le_of_lt hNpos)
          _ = K * (N : ℝ) / Real.log (N : ℝ) := by ring
          _ ≤ K * (N : ℝ) / Real.log (N : ℝ) * SCM h N := by
            have hnonneg : 0 ≤ K * (N : ℝ) / Real.log (N : ℝ) := by positivity
            nlinarith
      · -- main induction range
        have hNge : 65536 ≤ N := by omega
        have hlogN_ge10 : 10 ≤ Real.log (N : ℝ) := by
          rw [Real.le_log_iff_exp_le hNpos]
          exact le_trans exp_ten_le_65536 (by exact_mod_cast hNge)
        have hSge : (1 : ℝ) ≤ SCM h N := SCM_ge_one hcm hN1
        have hScm_nonneg : 0 ≤ SCM h N := le_trans zero_le_one hSge
        have hT := sum_log_le_psi hCψ (le_of_lt hCψpos) hcm h1 N
        have hR_eq : ∑ n ∈ Finset.Icc 1 N, aCM h n * Real.log ((N : ℝ) / (n : ℝ))
            = ∑ m ∈ Finset.Icc 1 (N - 1),
                (∑ n ∈ Finset.Icc 1 m, aCM h n) *
                  (Real.log (((m + 1 : ℕ) : ℝ)) - Real.log (m : ℝ)) :=
          sum_log_div_eq (fun n => aCM h n) N hN1
        have hA1 : ∑ n ∈ Finset.Icc 1 1, aCM h n = 1 := by
          rw [Finset.Icc_self, Finset.sum_singleton, aCM_one hcm]
        have hR_split :
            ∑ m ∈ Finset.Icc 1 (N - 1),
                (∑ n ∈ Finset.Icc 1 m, aCM h n) *
                  (Real.log (((m + 1 : ℕ) : ℝ)) - Real.log (m : ℝ))
            = (∑ m ∈ Finset.Icc 1 1, (∑ n ∈ Finset.Icc 1 m, aCM h n) *
                  (Real.log (((m + 1 : ℕ) : ℝ)) - Real.log (m : ℝ)))
              + ∑ m ∈ Finset.Icc 2 (N - 1),
                  (∑ n ∈ Finset.Icc 1 m, aCM h n) *
                    (Real.log (((m + 1 : ℕ) : ℝ)) - Real.log (m : ℝ)) := by
          have hsplit2 : Finset.Icc 1 (N - 1)
              = insert 1 (Finset.Icc 2 (N - 1)) := by
            ext x
            simp only [Finset.mem_Icc, Finset.mem_insert]
            omega
          rw [hsplit2, Finset.sum_insert (by
            simp only [Finset.mem_Icc]
            omega)]
          simp only [Finset.Icc_self, Finset.sum_singleton]
        have hR_one :
            ∑ m ∈ Finset.Icc 1 1, (∑ n ∈ Finset.Icc 1 m, aCM h n) *
              (Real.log (((m + 1 : ℕ) : ℝ)) - Real.log (m : ℝ)) ≤ Real.log 2 := by
          rw [Finset.Icc_self, Finset.sum_singleton]
          simp only [hA1]
          have hlog1 : Real.log ((1 : ℕ) : ℝ) = 0 := by simp
          rw [show (((1 : ℕ) + 1 : ℕ) : ℝ) = (2 : ℝ) by norm_num, hlog1, sub_zero, one_mul]
        have hR_main :
            ∑ m ∈ Finset.Icc 2 (N - 1),
                (∑ n ∈ Finset.Icc 1 m, aCM h n) *
                  (Real.log (((m + 1 : ℕ) : ℝ)) - Real.log (m : ℝ))
            ≤ K * SCM h N * (5 * (N : ℝ) / Real.log (N : ℝ)) := by
          have hterm : ∀ m ∈ Finset.Icc 2 (N - 1),
              (∑ n ∈ Finset.Icc 1 m, aCM h n) *
                (Real.log (((m + 1 : ℕ) : ℝ)) - Real.log (m : ℝ))
              ≤ K * SCM h N * ((1 : ℝ) / Real.log (m : ℝ)) := by
            intro m hm
            obtain ⟨hm2, hmN1⟩ := Finset.mem_Icc.mp hm
            have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
            have hmlogpos : 0 < Real.log (m : ℝ) :=
              Real.log_pos (by exact_mod_cast (by omega : 1 < m))
            have hmN : m < N := by omega
            have hih := ih m hmN (by omega : 2 ≤ m)
            have hSm := SCM_mono (h := h) (by omega : m ≤ N)
            have hlogdiff : Real.log (((m + 1 : ℕ) : ℝ)) - Real.log (m : ℝ) ≤ 1 / (m : ℝ) := by
              rw [← Real.log_div (by positivity) (ne_of_gt hmpos)]
              have harg : (((m + 1 : ℕ) : ℝ) / (m : ℝ)) = 1 + 1 / (m : ℝ) := by
                push_cast
                field_simp [ne_of_gt hmpos]
              rw [harg]
              have hle := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / (m : ℝ) by positivity)
              have hsimpl : 1 + 1 / (m : ℝ) - 1 = 1 / (m : ℝ) := by ring
              linarith
            have hlogdiff_nonneg : 0 ≤
                Real.log (((m + 1 : ℕ) : ℝ)) - Real.log (m : ℝ) := by
              apply sub_nonneg.mpr
              apply Real.log_le_log hmpos
              exact_mod_cast Nat.le_succ m
            have hA_nonneg : 0 ≤ ∑ n ∈ Finset.Icc 1 m, aCM h n :=
              Finset.sum_nonneg fun n _ => aCM_nonneg h n
            have hrhs_nonneg : 0 ≤ K * (m : ℝ) / Real.log (m : ℝ) * SCM h m := by
              have hKnn : 0 ≤ K := le_of_lt hKpos
              have hSnn : 0 ≤ SCM h m := by
                have := SCM_ge_one hcm (by omega : 1 ≤ m)
                linarith
              positivity
            have hstep1 : (∑ n ∈ Finset.Icc 1 m, aCM h n) *
                (Real.log (((m + 1 : ℕ) : ℝ)) - Real.log (m : ℝ))
                ≤ (K * (m : ℝ) / Real.log (m : ℝ) * SCM h m) * (1 / (m : ℝ)) :=
              mul_le_mul hih hlogdiff hlogdiff_nonneg hrhs_nonneg
            have hstep2 : (K * (m : ℝ) / Real.log (m : ℝ) * SCM h m) * (1 / (m : ℝ))
                = K * SCM h m / Real.log (m : ℝ) := by
              field_simp [ne_of_gt hmpos, ne_of_gt hmlogpos]
              ring
            have hstep3 : K * SCM h m / Real.log (m : ℝ) ≤ K * SCM h N / Real.log (m : ℝ) := by
              apply div_le_div_of_nonneg_right _ hmlogpos.le
              exact mul_le_mul_of_nonneg_left hSm (le_of_lt hKpos)
            have hstep4 : K * SCM h N / Real.log (m : ℝ)
                = K * SCM h N * (1 / Real.log (m : ℝ)) := by ring
            calc (∑ n ∈ Finset.Icc 1 m, aCM h n) *
                  (Real.log (((m + 1 : ℕ) : ℝ)) - Real.log (m : ℝ))
                ≤ (K * (m : ℝ) / Real.log (m : ℝ) * SCM h m) * (1 / (m : ℝ)) := hstep1
              _ = K * SCM h m / Real.log (m : ℝ) := hstep2
              _ ≤ K * SCM h N / Real.log (m : ℝ) := hstep3
              _ = K * SCM h N * (1 / Real.log (m : ℝ)) := hstep4
          calc ∑ m ∈ Finset.Icc 2 (N - 1),
                (∑ n ∈ Finset.Icc 1 m, aCM h n) *
                  (Real.log (((m + 1 : ℕ) : ℝ)) - Real.log (m : ℝ))
              ≤ ∑ m ∈ Finset.Icc 2 (N - 1), K * SCM h N * (1 / Real.log (m : ℝ)) :=
                Finset.sum_le_sum hterm
            _ = K * SCM h N * ∑ m ∈ Finset.Icc 2 (N - 1), (1 : ℝ) / Real.log (m : ℝ) := by
                rw [Finset.mul_sum]
            _ ≤ K * SCM h N * (5 * (N : ℝ) / Real.log (N : ℝ)) := by
                apply mul_le_mul_of_nonneg_left (sum_inv_log_le hNge)
                exact mul_nonneg (le_of_lt hKpos) hScm_nonneg
        have hR_bound : ∑ n ∈ Finset.Icc 1 N, aCM h n * Real.log ((N : ℝ) / (n : ℝ))
            ≤ Real.log 2 + K * SCM h N * (5 * (N : ℝ) / Real.log (N : ℝ)) := by
          rw [hR_eq, hR_split]
          exact add_le_add hR_one hR_main
        have hTR : ACM h N * Real.log (N : ℝ)
            = (∑ n ∈ Finset.Icc 1 N, aCM h n * Real.log (n : ℝ))
              + ∑ n ∈ Finset.Icc 1 N, aCM h n * Real.log ((N : ℝ) / (n : ℝ)) := by
          rw [ACM, Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun n hn => ?_
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
          have hlog : Real.log ((N : ℝ) / (n : ℝ)) =
              Real.log (N : ℝ) - Real.log (n : ℝ) :=
            Real.log_div (ne_of_gt hNpos) (ne_of_gt hnpos)
          rw [hlog]
          ring
        have hlog2_le : Real.log 2 ≤ 1 := by
          have := Real.log_two_lt_d9
          norm_num at this
          linarith
        have hNS_ge_one : (1 : ℝ) ≤ (N : ℝ) * SCM h N := by
          have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
          nlinarith
        have h5log : 5 / Real.log (N : ℝ) ≤ (1 : ℝ) / 2 := by
          rw [div_le_iff₀ hlogNpos]
          linarith
        have hCψle : 2 * Cψ ≤ K / 4 := by
          linarith [hCψpos, hKC]
        have hKquarter : (1 : ℝ) ≤ K / 4 := by
          linarith [hKbig]
        have hnonneg_NS : 0 ≤ (N : ℝ) * SCM h N :=
          mul_nonneg (le_of_lt hNpos) hScm_nonneg
        have hcombine : 2 * Cψ * (N : ℝ) * SCM h N +
              (Real.log 2 + K * SCM h N * (5 * (N : ℝ) / Real.log (N : ℝ)))
            ≤ K * (N : ℝ) * SCM h N := by
          have h1 : 2 * Cψ * (N : ℝ) * SCM h N ≤ (K / 4) * ((N : ℝ) * SCM h N) := by
            have hx := mul_le_mul_of_nonneg_right hCψle hnonneg_NS
            calc 2 * Cψ * (N : ℝ) * SCM h N
                = (2 * Cψ) * ((N : ℝ) * SCM h N) := by ring
              _ ≤ (K / 4) * ((N : ℝ) * SCM h N) := hx
          have h2 : Real.log 2 ≤ (N : ℝ) * SCM h N := le_trans hlog2_le hNS_ge_one
          have h3 : K * SCM h N * (5 * (N : ℝ) / Real.log (N : ℝ))
              ≤ (K / 2) * ((N : ℝ) * SCM h N) := by
            have hKSN : 0 ≤ K * SCM h N := mul_nonneg (le_of_lt hKpos) hScm_nonneg
            have hmul := mul_le_mul_of_nonneg_left h5log hKSN
            calc K * SCM h N * (5 * (N : ℝ) / Real.log (N : ℝ))
                = (K * SCM h N * (5 / Real.log (N : ℝ))) * (N : ℝ) := by ring
              _ ≤ (K * SCM h N * ((1 : ℝ) / 2)) * (N : ℝ) := by
                  apply mul_le_mul_of_nonneg_right _ (le_of_lt hNpos)
                  exact hmul
              _ = (K / 2) * ((N : ℝ) * SCM h N) := by ring
          have h4 : (K / 4) * ((N : ℝ) * SCM h N) + ((N : ℝ) * SCM h N +
                (K / 2) * ((N : ℝ) * SCM h N)) ≤ K * (N : ℝ) * SCM h N := by
            have hcoef : K / 4 + (1 + K / 2) ≤ K := by linarith [hKquarter]
            have hx := mul_le_mul_of_nonneg_right hcoef hnonneg_NS
            calc (K / 4) * ((N : ℝ) * SCM h N) + ((N : ℝ) * SCM h N +
                  (K / 2) * ((N : ℝ) * SCM h N))
                = (K / 4 + (1 + K / 2)) * ((N : ℝ) * SCM h N) := by ring
              _ ≤ K * (N : ℝ) * SCM h N := by
                  simpa [mul_assoc] using hx
          exact le_trans (add_le_add h1 (add_le_add h2 h3)) h4
        have hfinal_log : ACM h N * Real.log (N : ℝ) ≤ K * (N : ℝ) * SCM h N := by
          rw [hTR]
          exact le_trans (add_le_add hT hR_bound) hcombine
        calc ACM h N = (ACM h N * Real.log (N : ℝ)) / Real.log (N : ℝ) := by
              field_simp [ne_of_gt hlogNpos]
          _ ≤ (K * (N : ℝ) * SCM h N) / Real.log (N : ℝ) :=
              div_le_div_of_nonneg_right hfinal_log hlogNpos.le
          _ = K * (N : ℝ) / Real.log (N : ℝ) * SCM h N := by ring


noncomputable def bCM (h : ℕ → ℂ) (n : ℕ) : ℝ := aCM h n / (n : ℝ)

lemma bCM_one {h : ℕ → ℂ} (hcm : IsCompletelyMultiplicative h) : bCM h 1 = 1 := by
  simp [bCM, aCM_one hcm]

lemma bCM_nonneg {h : ℕ → ℂ} {n : ℕ} (hn : 1 ≤ n) : 0 ≤ bCM h n := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  exact div_nonneg (aCM_nonneg h n) hnpos.le

lemma bCM_prime_pow_formula {h : ℕ → ℂ} (hcm : IsCompletelyMultiplicative h)
    {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 1 ≤ k) :
    bCM h (p ^ k) =
      ‖h p - 1‖ / (p : ℝ) * (‖h p‖ / (p : ℝ)) ^ (k - 1) := by
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p from hp.pos)
  have hform := gCM_prime_pow_formula hcm hp hk
  rw [bCM, aCM, hform, norm_mul, norm_pow]
  have hcast : (((p ^ k : ℕ) : ℝ)) = (p : ℝ) ^ k := by push_cast; ring
  rw [hcast]
  have hkpow : (p : ℝ) ^ k = (p : ℝ) ^ (k - 1) * (p : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel hk]
  rw [hkpow]
  field_simp [ne_of_gt hp0]
  ring

lemma geom_range_le_inv {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (M : ℕ) :
    ∑ j ∈ Finset.range M, q ^ j ≤ 1 / (1 - q) := by
  have hpos : 0 < 1 - q := by linarith
  have hkey : (1 - q) * ∑ j ∈ Finset.range M, q ^ j = 1 - q ^ M := by
    induction M with
    | zero => simp
    | succ M ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        ring
  have hqM : 0 ≤ q ^ M := pow_nonneg hq0 M
  have h1 : (1 - q) * ∑ j ∈ Finset.range M, q ^ j ≤ 1 := by
    rw [hkey]; linarith
  rw [le_div_iff₀ hpos]
  linarith

set_option maxHeartbeats 1000000 in
lemma local_factor_le_exp {h : ℕ → ℂ} (hcm : IsCompletelyMultiplicative h)
    (h1 : ∀ n : ℕ, 1 ≤ n → ‖h n‖ ≤ 1) {p : ℕ} (hp : p.Prime) (M : ℕ) :
    ∑ k ∈ Finset.range (M + 1), bCM h (p ^ k)
      ≤ Real.exp (‖h p - 1‖ / (p : ℝ) + 4 / (p : ℝ) ^ 2) := by
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  set c : ℝ := ‖h p - 1‖
  set r : ℝ := ‖h p‖
  have hc0 : 0 ≤ c := norm_nonneg _
  have hc2 : c ≤ 2 := by
    calc c = ‖h p - 1‖ := rfl
      _ ≤ ‖h p‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by
          rw [norm_one]
          linarith [h1 p hp.one_le]
      _ = 2 := by norm_num
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr1 : r ≤ 1 := h1 p hp.one_le
  let q : ℝ := r / (p : ℝ)
  have hq0 : 0 ≤ q := div_nonneg hr0 hp0.le
  have hq1 : q < 1 := by
    have hqle : q ≤ 1 / (p : ℝ) := div_le_div_of_nonneg_right hr1 hp0.le
    have hlt : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  have hsum_formula : ∑ k ∈ Finset.range (M + 1), bCM h (p ^ k)
      = 1 + (c / (p : ℝ)) * ∑ j ∈ Finset.range M, q ^ j := by
    rw [Finset.sum_range_succ']
    have h0 : bCM h (p ^ 0) = 1 := by simpa using bCM_one hcm
    rw [h0, add_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hform := bCM_prime_pow_formula hcm hp (k := j + 1) (by omega)
    simpa [c, r, q, Nat.add_sub_cancel] using hform
  have hqle : q ≤ 1 / (p : ℝ) := div_le_div_of_nonneg_right hr1 hp0.le
  have hinv_bound : 1 / (1 - q) ≤ 1 + 2 / (p : ℝ) := by
    have hden : 0 < 1 - q := by linarith
    have hmul : (p : ℝ) ≤ (1 - q) * ((p : ℝ) + 2) := by
      have h1' : (1 - q) ≥ 1 - 1 / (p : ℝ) := by linarith
      have h2' : 0 ≤ (p : ℝ) + 2 := by linarith
      have hprod : (1 - 1 / (p : ℝ)) * ((p : ℝ) + 2) = (p : ℝ) + 1 - 2 / (p : ℝ) := by
        field_simp [ne_of_gt hp0]
        ring
      have h3' : (p : ℝ) + 1 - 2 / (p : ℝ) ≥ (p : ℝ) := by
        have hle : 2 / (p : ℝ) ≤ 1 := (div_le_one hp0).mpr hp2
        linarith
      nlinarith
    have hR : (1 + 2 / (p : ℝ)) = ((p : ℝ) + 2) / (p : ℝ) := by
      field_simp [ne_of_gt hp0]
    rw [hR, div_le_div_iff₀ hden hp0]
    linarith
  calc ∑ k ∈ Finset.range (M + 1), bCM h (p ^ k)
      = 1 + (c / (p : ℝ)) * ∑ j ∈ Finset.range M, q ^ j := hsum_formula
    _ ≤ 1 + (c / (p : ℝ)) * (1 + 2 / (p : ℝ)) := by
        apply add_le_add_left
        apply mul_le_mul_of_nonneg_left _ (div_nonneg hc0 hp0.le)
        exact le_trans (geom_range_le_inv hq0 hq1 M) hinv_bound
    _ = 1 + c / (p : ℝ) + 2 * c / (p : ℝ) ^ 2 := by
        field_simp [ne_of_gt hp0]
        ring
    _ ≤ 1 + c / (p : ℝ) + 4 / (p : ℝ) ^ 2 := by
        have hsq : 0 < (p : ℝ) ^ 2 := by positivity
        have hle : 2 * c / (p : ℝ) ^ 2 ≤ 4 / (p : ℝ) ^ 2 := by
          apply div_le_div_of_nonneg_right _ hsq.le
          linarith
        linarith
    _ = 1 + (c / (p : ℝ) + 4 / (p : ℝ) ^ 2) := by ring
    _ = 1 + (‖h p - 1‖ / (p : ℝ) + 4 / (p : ℝ) ^ 2) := by rfl
    _ ≤ Real.exp (‖h p - 1‖ / (p : ℝ) + 4 / (p : ℝ) ^ 2) := by
        have hnn : 0 ≤ ‖h p - 1‖ / (p : ℝ) + 4 / (p : ℝ) ^ 2 := by positivity
        linarith [Real.add_one_le_exp (‖h p - 1‖ / (p : ℝ) + 4 / (p : ℝ) ^ 2)]


lemma bCM_prod_primeFactors {h : ℕ → ℂ} (hcm : IsCompletelyMultiplicative h)
    (h1 : ∀ n : ℕ, 1 ≤ n → ‖h n‖ ≤ 1) {n : ℕ} (hn1 : 1 ≤ n) :
    bCM h n = ∏ p ∈ n.primeFactors, bCM h (p ^ n.factorization p) := by
  have hn0 : n ≠ 0 := by omega
  have hprodA := norm_gCM_eq_prod_primeFactors hcm hn1
  have hprodN := nat_eq_prod_primeFactors_factorization hn0
  have hcast : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p := by
    have h := congrArg (fun x : ℕ => (x : ℝ)) hprodN
    simpa [Nat.cast_prod, Nat.cast_pow] using h
  rw [bCM, aCM, hprodA, hcast, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [bCM, aCM]
  have hcast2 : (((p ^ n.factorization p : ℕ) : ℝ)) = (p : ℝ) ^ n.factorization p := by
    push_cast; ring
  rw [hcast2]

noncomputable def primeSet (N : ℕ) : Finset ℕ :=
  (Finset.Icc 2 N).filter Nat.Prime

lemma bCM_eq_prod_primeSet {h : ℕ → ℂ} (hcm : IsCompletelyMultiplicative h)
    (h1 : ∀ n : ℕ, 1 ≤ n → ‖h n‖ ≤ 1) {n N : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    bCM h n = ∏ p ∈ primeSet N, bCM h (p ^ n.factorization p) := by
  have hsub : n.primeFactors ⊆ primeSet N := by
    intro p hp
    obtain ⟨hpprime, hpdvd, -⟩ := Nat.mem_primeFactors.mp hp
    have hp2 : 2 ≤ p := hpprime.two_le
    have hpN : p ≤ N := le_trans (Nat.le_of_dvd (by omega) hpdvd) hnN
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp2, hpN⟩, hpprime⟩
  rw [bCM_prod_primeFactors hcm h1 hn1]
  refine Finset.prod_subset hsub ?_
  intro p hpP hpnot
  have hpprime : p.Prime := (Finset.mem_filter.mp hpP).2
  have hnotdvd : ¬ p ∣ n := by
    intro hdvd
    exact hpnot (Nat.mem_primeFactors.mpr ⟨hpprime, hdvd, by omega⟩)
  rw [Nat.factorization_eq_zero_of_not_dvd hnotdvd]
  simpa using bCM_one hcm

lemma sum_telescope_inv : ∀ N : ℕ, 2 ≤ N →
    ∑ n ∈ Finset.Icc 2 N, ((1 : ℝ) / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ))
      = 1 - 1 / (N : ℝ) := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ N hN ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ N + 1)]
      rw [ih]
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hN1pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N + 1)
      have hcast : (((N + 1 - 1 : ℕ)) : ℝ) = (N : ℝ) := by
        have : N + 1 - 1 = N := by omega
        rw [this]
      rw [hcast]
      push_cast
      field_simp [ne_of_gt hNpos, ne_of_gt hN1pos]
      ring

lemma sum_primeSet_inv_sq_le_one (N : ℕ) :
    ∑ p ∈ primeSet N, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 := by
  have hsub : primeSet N ⊆ Finset.Icc 2 N := by
    intro p hp
    exact (Finset.mem_filter.mp hp).1
  have hnonneg : ∀ p ∈ Finset.Icc 2 N, p ∉ primeSet N → 0 ≤ (1 : ℝ)/(p:ℝ)^2 := by
    intro p _ _; positivity
  have h1 : ∑ p ∈ primeSet N, (1 : ℝ)/(p:ℝ)^2 ≤ ∑ n ∈ Finset.Icc 2 N, (1 : ℝ)/(n:ℝ)^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub hnonneg
  have h2 : ∑ n ∈ Finset.Icc 2 N, (1 : ℝ)/(n:ℝ)^2
      ≤ ∑ n ∈ Finset.Icc 2 N, ((1 : ℝ)/((n - 1 : ℕ):ℝ) - 1/(n:ℝ)) := by
    apply Finset.sum_le_sum
    intro n hn
    obtain ⟨hn2, -⟩ := Finset.mem_Icc.mp hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hnm1pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
    rw [hcast]
    have hdenpos : 0 < (n : ℝ) - 1 := by linarith
    have hle : 1 / ((n : ℝ) * ((n : ℝ) - 1)) ≥ 1 / (n : ℝ)^2 := by
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    have hdiff : 1 / ((n : ℝ) - 1) - 1/(n:ℝ) = 1 / ((n : ℝ) * ((n : ℝ) - 1)) := by
      field_simp [ne_of_gt hnpos, ne_of_gt hdenpos]
      ring
    rw [hdiff]
    exact hle
  have h3 : ∑ n ∈ Finset.Icc 2 N, ((1 : ℝ)/((n - 1 : ℕ):ℝ) - 1/(n:ℝ)) ≤ 1 := by
    rcases lt_or_ge N 2 with hlt | hge
    · have hempty : Finset.Icc 2 N = ∅ := Finset.Icc_eq_empty_of_lt hlt
      rw [hempty]; simp
    · rw [sum_telescope_inv N hge]
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have : 0 ≤ 1 / (N : ℝ) := by positivity
      linarith
  exact le_trans h1 (le_trans h2 h3)

set_option maxHeartbeats 2000000 in
lemma SCM_le_exp_primeSum {h : ℕ → ℂ} (hcm : IsCompletelyMultiplicative h)
    (h1 : ∀ n : ℕ, 1 ≤ n → ‖h n‖ ≤ 1) (N : ℕ) (hN : 2 ≤ N) :
    SCM h N ≤ Real.exp (∑ p ∈ primeSet N, ‖h p - 1‖ / (p : ℝ) + 4) := by
  let P : Finset ℕ := primeSet N
  have hP : ∀ p ∈ P, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hP2 : ∀ p ∈ P, 2 ≤ p := fun p hp => (hP p hp).two_le
  let Q : Type := {p : ℕ // p ∈ P}
  let efun : ℕ → (Q → ℕ) := fun n p => n.factorization p.1
  let T : Finset (Q → ℕ) := Fintype.piFinset (fun _ : Q => Finset.range (N + 1))
  have hinj : ∀ x ∈ Finset.Icc 1 N, ∀ y ∈ Finset.Icc 1 N, efun x = efun y → x = y := by
    intro x hx y hy heq
    have hx1 : 1 ≤ x := (Finset.mem_Icc.mp hx).1
    have hxN : x ≤ N := (Finset.mem_Icc.mp hx).2
    have hy1 : 1 ≤ y := (Finset.mem_Icc.mp hy).1
    have hyN : y ≤ N := (Finset.mem_Icc.mp hy).2
    apply Nat.eq_of_factorization_eq (by omega) (by omega)
    intro q
    by_cases hqprime : Nat.Prime q
    · by_cases hqN : q ≤ N
      · have hq2 : 2 ≤ q := hqprime.two_le
        have hqmem : q ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq2, hqN⟩, hqprime⟩
        have hqQ : (⟨q, hqmem⟩ : Q) = ⟨q, hqmem⟩ := rfl
        have h := congrFun heq ⟨q, hqmem⟩
        simpa [efun] using h
      · have hqx : ¬ q ∣ x := by
          intro hdvd
          have : q ≤ x := Nat.le_of_dvd (by omega) hdvd
          omega
        have hqy : ¬ q ∣ y := by
          intro hdvd
          have : q ≤ y := Nat.le_of_dvd (by omega) hdvd
          omega
        rw [Nat.factorization_eq_zero_of_not_dvd hqx, Nat.factorization_eq_zero_of_not_dvd hqy]
    · rw [(Nat.factorization_eq_zero_iff x q).mpr (Or.inl hqprime),
          (Nat.factorization_eq_zero_iff y q).mpr (Or.inl hqprime)]
  have hmemT : ∀ n ∈ Finset.Icc 1 N, efun n ∈ T := by
    intro n hn
    rw [Fintype.mem_piFinset]
    intro p
    rw [Finset.mem_range]
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
    have hlt := Nat.factorization_lt p.1 (by omega : n ≠ 0)
    have hlt' : n.factorization p.1 < N + 1 := by omega
    simpa [efun] using hlt' 
  have hterm_image : ∀ n ∈ Finset.Icc 1 N,
      bCM h n = ∏ p : Q, bCM h (p.1 ^ efun n p) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
    have h1' := bCM_eq_prod_primeSet hcm h1 hn1 hnN
    have h2' : (∏ p ∈ P, bCM h (p ^ n.factorization p))
        = ∏ p : Q, bCM h (p.1 ^ n.factorization p.1) :=
      Finset.prod_subtype P (fun x => Iff.rfl) (fun p : ℕ => bCM h (p ^ n.factorization p))
    calc bCM h n = ∏ p ∈ P, bCM h (p ^ n.factorization p) := h1'
      _ = ∏ p : Q, bCM h (p.1 ^ efun n p) := by simpa [P, efun] using h2'
  have hnonneg_term : ∀ e ∈ T, 0 ≤ ∏ p : Q, bCM h (p.1 ^ e p) := by
    intro e he
    apply Finset.prod_nonneg
    intro p hp
    apply bCM_nonneg
    exact Nat.one_le_pow _ _ (by have := hP2 p.1 p.2; omega)
  have hsum1 : ∑ n ∈ Finset.Icc 1 N, bCM h n
      = ∑ e ∈ Finset.image efun (Finset.Icc 1 N), ∏ p : Q, bCM h (p.1 ^ e p) := by
    have himg := Finset.sum_image (f := fun e : Q → ℕ => ∏ p : Q, bCM h (p.1 ^ e p))
      (g := efun) (s := Finset.Icc 1 N) hinj
    calc ∑ n ∈ Finset.Icc 1 N, bCM h n
        = ∑ n ∈ Finset.Icc 1 N, ∏ p : Q, bCM h (p.1 ^ efun n p) :=
          Finset.sum_congr rfl fun n hn => hterm_image n hn
      _ = ∑ e ∈ Finset.image efun (Finset.Icc 1 N), ∏ p : Q, bCM h (p.1 ^ e p) := himg.symm
  have hsubset_image : Finset.image efun (Finset.Icc 1 N) ⊆ T := by
    intro e he
    rw [Finset.mem_image] at he
    obtain ⟨n, hn, rfl⟩ := he
    exact hmemT n hn
  have hsum2 : ∑ e ∈ Finset.image efun (Finset.Icc 1 N), ∏ p : Q, bCM h (p.1 ^ e p)
      ≤ ∑ e ∈ T, ∏ p : Q, bCM h (p.1 ^ e p) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsubset_image
      (fun e heT heNot => hnonneg_term e heT)
  have hprod_sum : ∑ e ∈ T, ∏ p : Q, bCM h (p.1 ^ e p)
      = ∏ p : Q, ∑ k ∈ Finset.range (N + 1), bCM h (p.1 ^ k) := by
    have h := Finset.prod_univ_sum (t := fun _ : Q => Finset.range (N + 1))
      (f := fun (p : Q) (k : ℕ) => bCM h (p.1 ^ k))
    exact h.symm
  have hlocal : ∏ p : Q, ∑ k ∈ Finset.range (N + 1), bCM h (p.1 ^ k)
      ≤ ∏ p : Q, Real.exp (‖h p.1 - 1‖ / (p.1 : ℝ) + 4 / (p.1 : ℝ) ^ 2) := by
    apply Finset.prod_le_prod
    · intro p hp
      apply Finset.sum_nonneg
      intro k hk
      apply bCM_nonneg
      exact Nat.one_le_pow _ _ (by have := hP2 p.1 p.2; omega)
    · intro p hp
      exact local_factor_le_exp hcm h1 (hP p.1 p.2) N
  have hexp_prod : ∏ p : Q, Real.exp (‖h p.1 - 1‖ / (p.1 : ℝ) + 4 / (p.1 : ℝ) ^ 2)
      = Real.exp (∑ p : Q, (‖h p.1 - 1‖ / (p.1 : ℝ) + 4 / (p.1 : ℝ) ^ 2)) := by
    rw [Real.exp_sum]
  have hsum_over_Q : ∑ p : Q, (‖h p.1 - 1‖ / (p.1 : ℝ) + 4 / (p.1 : ℝ) ^ 2)
      = (∑ p ∈ P, ‖h p - 1‖ / (p : ℝ)) + 4 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 := by
    have hsubq : (∑ p ∈ P, (‖h p - 1‖ / (p : ℝ) + 4 / (p : ℝ) ^ 2))
        = ∑ p : Q, (‖h p.1 - 1‖ / (p.1 : ℝ) + 4 / (p.1 : ℝ) ^ 2) :=
      Finset.sum_subtype (p := fun x : ℕ => x ∈ P) P (fun x => Iff.rfl)
        (fun p : ℕ => ‖h p - 1‖ / (p : ℝ) + 4 / (p : ℝ) ^ 2)
    rw [← hsubq, Finset.sum_add_distrib]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    ring
  have hsq_le := sum_primeSet_inv_sq_le_one N
  have hfinal_exp : ∑ p : Q, (‖h p.1 - 1‖ / (p.1 : ℝ) + 4 / (p.1 : ℝ) ^ 2)
      ≤ (∑ p ∈ P, ‖h p - 1‖ / (p : ℝ)) + 4 := by
    rw [hsum_over_Q]
    nlinarith
  calc SCM h N ≤ ∑ e ∈ Finset.image efun (Finset.Icc 1 N), ∏ p : Q, bCM h (p.1 ^ e p) := by
        rw [show SCM h N = ∑ n ∈ Finset.Icc 1 N, bCM h n from by simp [SCM, bCM]]
        exact le_of_eq hsum1
    _ ≤ ∑ e ∈ T, ∏ p : Q, bCM h (p.1 ^ e p) := hsum2
    _ = ∏ p : Q, ∑ k ∈ Finset.range (N + 1), bCM h (p.1 ^ k) := hprod_sum
    _ ≤ ∏ p : Q, Real.exp (‖h p.1 - 1‖ / (p.1 : ℝ) + 4 / (p.1 : ℝ) ^ 2) := hlocal
    _ = Real.exp (∑ p : Q, (‖h p.1 - 1‖ / (p.1 : ℝ) + 4 / (p.1 : ℝ) ^ 2)) := hexp_prod
    _ ≤ Real.exp ((∑ p ∈ P, ‖h p - 1‖ / (p : ℝ)) + 4) := Real.exp_le_exp.mpr hfinal_exp
    _ = Real.exp ((∑ p ∈ primeSet N, ‖h p - 1‖ / (p : ℝ)) + 4) := rfl




lemma norm_exp_mul_I_sub_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |a - b| := by
  let g : ℝ → ℂ := fun x => Complex.exp ((x : ℂ) * Complex.I)
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivWithinAt g (Complex.exp ((x : ℂ) * Complex.I) * Complex.I) (Set.uIcc a b) x := by
    intro x hx
    have h1 : HasDerivAt (fun y : ℝ => (y : ℂ) * Complex.I) Complex.I x := by
      have hcast : HasDerivAt (fun y : ℝ => (y : ℂ)) (1 : ℂ) x := by
        simpa using Complex.ofRealCLM.hasDerivAt (x := x)
      simpa using hcast.mul_const Complex.I
    have h2 : HasDerivAt (fun y : ℝ => Complex.exp ((y : ℂ) * Complex.I))
        (Complex.exp ((x : ℂ) * Complex.I) * Complex.I) x :=
      h1.cexp
    exact h2.hasDerivWithinAt
  have hbound : ∀ x ∈ Set.uIcc a b, ‖Complex.exp ((x : ℂ) * Complex.I) * Complex.I‖ ≤ 1 := by
    intro x hx
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one]
  have hconv : Convex ℝ (Set.uIcc a b) := convex_uIcc a b
  have hmem_a : a ∈ Set.uIcc a b := Set.left_mem_uIcc
  have hmem_b : b ∈ Set.uIcc a b := Set.right_mem_uIcc
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound hconv hmem_b hmem_a
  have hsub : a - b = -(b - a) := by ring
  -- h: ‖g a - g b‖? orientation: x=b y=a gives ‖g a - g b‖ ≤ 1*‖a-b‖
  simpa [g, Real.norm_eq_abs, abs_sub_comm] using h

lemma log_sub_log_le_inv {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (htn : (n : ℝ) ≤ t) (ht : t ≤ (n : ℝ) + 1) :
    |Real.log t - Real.log (n : ℝ)| ≤ 1 / (n : ℝ) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have htpos : 0 < t := lt_of_lt_of_le hnpos htn
  have hle : Real.log t - Real.log (n : ℝ) = Real.log (t / (n : ℝ)) := by
    rw [Real.log_div (ne_of_gt htpos) (ne_of_gt hnpos)]
  have hratio_pos : 0 < t / (n : ℝ) := div_pos htpos hnpos
  have hrge1 : 1 ≤ t / (n : ℝ) := by
    rw [one_le_div hnpos]; exact htn
  have hnonneg : 0 ≤ Real.log t - Real.log (n : ℝ) := by
    rw [hle]; exact Real.log_nonneg hrge1
  rw [abs_of_nonneg hnonneg, hle]
  have hlog := Real.log_le_sub_one_of_pos hratio_pos
  have hdiv : t / (n : ℝ) - 1 = (t - (n : ℝ)) / (n : ℝ) := by
    field_simp [ne_of_gt hnpos]
  rw [hdiv] at hlog
  have hnum : t - (n : ℝ) ≤ 1 := by linarith
  have hdiv2 : (t - (n : ℝ)) / (n : ℝ) ≤ 1 / (n : ℝ) :=
    div_le_div_of_nonneg_right hnum hnpos.le
  exact le_trans hlog hdiv2

lemma norm_cpow_nat (n : ℕ) (hn : 1 ≤ n) (r : ℂ) :
    ‖(n : ℂ) ^ r‖ = (n : ℝ) ^ r.re := by
  have hpos : 0 < n := by omega
  simpa using Complex.norm_natCast_cpow_of_pos hpos r


lemma cpow_eq_exp_log (x : ℝ) (hx : 0 < x) (r : ℂ) :
    (x : ℂ) ^ r = Complex.exp ((Real.log x : ℝ) * r) := by
  have hxne : (x : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hx)
  rw [Complex.cpow_def_of_ne_zero hxne]
  congr 1
  rw [Complex.ofReal_log hx.le]

lemma hasDerivAt_cpow_real (t : ℝ) (ht : 0 < t) (r : ℂ) :
    HasDerivAt (fun x : ℝ => (x : ℂ) ^ r) (r * (t : ℂ) ^ (r - 1)) t := by
  have hmem : (t : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr ht
  have hcpow : HasDerivAt (fun z : ℂ => z ^ r) (r * (t : ℂ) ^ (r - 1)) (t : ℂ) :=
    (Complex.hasStrictDerivAt_cpow_const hmem).hasDerivAt
  have hcast : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) t := by
    simpa using Complex.ofRealCLM.hasDerivAt (x := t)
  simpa [Function.comp_def] using hcpow.comp t hcast

lemma norm_cpow_real_pos (x : ℝ) (hx : 0 < x) (r : ℂ) :
    ‖(x : ℂ) ^ r‖ = x ^ r.re := by
  have h := Complex.abs_cpow_eq_rpow_re_of_pos hx r
  simpa [Complex.norm_eq_abs] using h

lemma integral_cpow_one_to (N : ℕ) (hN : 1 ≤ N) (r : ℂ) (hr : r.re = 0) :
    ∫ t in (1 : ℝ)..(N : ℝ), (t : ℂ) ^ r = ((N : ℂ) ^ (r + 1) - 1) / (r + 1) := by
  have h := integral_cpow (a := (1 : ℝ)) (b := (N : ℝ)) (r := r) (Or.inl (by linarith [hr]))
  have h1 : ((1 : ℝ) : ℂ) ^ (r + 1) = 1 := by norm_num
  simpa [h1] using h

lemma norm_cpow_diff_le_log (n : ℕ) (hn : 1 ≤ n) (t : ℝ) (htn : (n : ℝ) ≤ t)
    (ht : t ≤ (n : ℝ) + 1) (α : ℝ) :
    ‖(n : ℂ) ^ ((α : ℂ) * Complex.I) - (t : ℂ) ^ ((α : ℂ) * Complex.I)‖ ≤ |α| / (n : ℝ) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have htpos : 0 < t := lt_of_lt_of_le hnpos htn
  let r : ℂ := (α : ℂ) * Complex.I
  have hrre : r.re = 0 := by simp [r]
  have hnform : (n : ℂ) ^ r = Complex.exp (((α * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
    rw [show (n : ℂ) = ((n : ℝ) : ℂ) by simp, cpow_eq_exp_log (n : ℝ) hnpos r]
    congr 1
    simp only [r]
    push_cast
    ring
  have htform : (t : ℂ) ^ r = Complex.exp (((α * Real.log t : ℝ) : ℂ) * Complex.I) := by
    rw [show (t : ℂ) = ((t : ℝ) : ℂ) by simp, cpow_eq_exp_log t htpos r]
    congr 1
    simp only [r]
    push_cast
    ring
  rw [hnform, htform]
  calc ‖Complex.exp (((α * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((α * Real.log t : ℝ) : ℂ) * Complex.I)‖
      ≤ |α * Real.log (n : ℝ) - α * Real.log t| := norm_exp_mul_I_sub_le _ _
    _ = |α| * |Real.log t - Real.log (n : ℝ)| := by
        rw [show α * Real.log (n : ℝ) - α * Real.log t =
            -(α * (Real.log t - Real.log (n : ℝ))) by ring,
          abs_neg, abs_mul]
    _ ≤ |α| * (1 / (n : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg α)
        exact log_sub_log_le_inv hn htn ht
    _ = |α| / (n : ℝ) := by ring


lemma sum_inv_Icc_two_le_log : ∀ N : ℕ, 2 ≤ N →
    ∑ n ∈ Finset.Icc 2 (N - 1), (1 : ℝ) / (n : ℝ) ≤ Real.log ((N - 1 : ℕ) : ℝ) := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hNm1pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < N - 1)
      have hsplit : Finset.Icc 2 ((N + 1) - 1) = insert N (Finset.Icc 2 (N - 1)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hsplit, Finset.sum_insert (by simp; omega)]
      have hterm : (1 : ℝ) / (N : ℝ) ≤ Real.log ((N : ℝ) / ((N - 1 : ℕ) : ℝ)) := by
        have hx : (0 : ℝ) < (N : ℝ) / ((N - 1 : ℕ) : ℝ) := div_pos hNpos hNm1pos
        have h := Real.one_sub_inv_le_log_of_pos hx
        have hinv : ((N : ℝ) / ((N - 1 : ℕ) : ℝ))⁻¹ = ((N - 1 : ℕ) : ℝ) / (N : ℝ) := by
          field_simp [ne_of_gt hNpos, ne_of_gt hNm1pos]
        have hone : (1 : ℝ) - (1 : ℝ) / (N : ℝ) = ((N - 1 : ℕ) : ℝ) / (N : ℝ) := by
          have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ N)]; simp
          rw [hcast]
          field_simp [ne_of_gt hNpos]
        rw [hinv] at h
        have h2 : (1 : ℝ) / (N : ℝ) = 1 - ((N - 1 : ℕ) : ℝ) / (N : ℝ) := by
          have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ N)]; simp
          rw [hcast]
          field_simp [ne_of_gt hNpos]
        rw [h2]
        convert h using 1
      have hlogsplit : Real.log ((N : ℝ) / ((N - 1 : ℕ) : ℝ))
          = Real.log (N : ℝ) - Real.log (((N - 1 : ℕ)) : ℝ) :=
        Real.log_div (ne_of_gt hNpos) (ne_of_gt hNm1pos)
      rw [hlogsplit] at hterm
      have hgoal : Real.log ((N + 1 - 1 : ℕ) : ℝ) = Real.log (N : ℝ) := by
        have : N + 1 - 1 = N := by omega
        rw [this]
      rw [hgoal]
      have hcast_prev : Real.log ((N - 1 : ℕ) : ℝ) = Real.log (N : ℝ) - Real.log ((N : ℝ)/((N - 1 : ℕ) : ℝ)) := by
        rw [Real.log_div (ne_of_gt hNpos) (ne_of_gt hNm1pos)]
        ring
      -- We need combine ih: sum ≤ log(N-1), plus term ≤ log N - log(N-1)
      have hprev := ih
      linarith

lemma sum_inv_Icc_one_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 (N - 1), (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  rcases eq_or_lt_of_le hN with rfl | hNgt
  · simp
  · have hN2 : 2 ≤ N := by omega
    have hlogNpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hsplit : Finset.Icc 1 (N - 1) = insert 1 (Finset.Icc 2 (N - 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have h2 := sum_inv_Icc_two_le_log N hN2
    have hterm1 : (1 : ℝ) / ((1 : ℕ) : ℝ) = 1 := by norm_num
    rw [hterm1]
    have hle_log : Real.log (((N - 1 : ℕ)) : ℝ) ≤ Real.log (N : ℝ) := by
      apply Real.log_le_log (by exact_mod_cast (by omega : 0 < N - 1))
      exact_mod_cast (by omega : N - 1 ≤ N)
    linarith


lemma osc_sum_nat (N : ℕ) (hN : 1 ≤ N) (α : ℝ) :
    ‖(∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ ((α : ℂ) * Complex.I)) -
      (N : ℂ) ^ (1 + (α : ℂ) * Complex.I) / (1 + (α : ℂ) * Complex.I)‖
      ≤ 2 + |α| * (1 + Real.log (N : ℝ)) := by
  let r : ℂ := (α : ℂ) * Complex.I
  have hr : r.re = 0 := by simp [r]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hden : (1 + r) ≠ 0 := by
    intro h0
    have hre : (1 + r).re = 0 := by rw [h0]; simp
    have hre1 : (1 + r).re = 1 := by simp [r]
    linarith
  -- integral formula
  have hInt : ∫ t in (1 : ℝ)..(N : ℝ), (t : ℂ) ^ r =
      ((N : ℂ) ^ (r + 1) - 1) / (r + 1) :=
    integral_cpow_one_to N hN r hr
  have hInt' : ∫ t in (1 : ℝ)..(N : ℝ), (t : ℂ) ^ r =
      ((N : ℂ) ^ (1 + r) - 1) / (1 + r) := by
    have h := hInt
    rw [show r + 1 = 1 + r by ring] at h
    exact h
  -- sum of adjacent integrals
  have hsum_int : ∑ n ∈ Finset.Icc 1 (N - 1),
      (∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), (t : ℂ) ^ r)
      = ∫ t in (1 : ℝ)..(N : ℝ), (t : ℂ) ^ r := by
    have hIcc : Finset.Icc 1 (N - 1) = Finset.Ico 1 N := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [hIcc]
    have hint : ∀ k ∈ Set.Ico 1 N,
        IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ r) volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
      intro k hk
      exact intervalIntegral.intervalIntegrable_cpow (Or.inl (le_of_eq hr.symm))
    have h := intervalIntegral.sum_integral_adjacent_intervals_Ico
      (f := fun t : ℝ => (t : ℂ) ^ r) (μ := volume) (a := fun k : ℕ => (k : ℝ))
      (m := 1) (n := N) (by omega) hint
    simpa using h
  -- pointwise error bound
  have herr : ∀ n ∈ Finset.Icc 1 (N - 1),
      ‖(n : ℂ) ^ r - ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), (t : ℂ) ^ r‖
        ≤ |α| / (n : ℝ) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hlen : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    have hconst_int : ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), ((n : ℂ) ^ r) = (n : ℂ) ^ r := by
      rw [intervalIntegral.integral_const]
      have hsub : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by
        rw [hlen]; ring
      rw [hsub]
      simp
    have hIntSub : (n : ℂ) ^ r - ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), (t : ℂ) ^ r
        = ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ),
            (((n : ℂ) ^ r) - (t : ℂ) ^ r) := by
      calc (n : ℂ) ^ r - ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), (t : ℂ) ^ r
          = (∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), ((n : ℂ) ^ r))
              - ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), (t : ℂ) ^ r := by rw [hconst_int]
        _ = ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ),
              (((n : ℂ) ^ r) - (t : ℂ) ^ r) := by
            rw [intervalIntegral.integral_sub
              (f := fun _ : ℝ => (n : ℂ) ^ r) (g := fun t : ℝ => (t : ℂ) ^ r)
              (intervalIntegrable_const (c := (n : ℂ) ^ r))
              (intervalIntegral.intervalIntegrable_cpow (Or.inl (le_of_eq hr.symm)))]
    rw [hIntSub]
    calc ‖∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), (((n : ℂ) ^ r) - (t : ℂ) ^ r)‖
        ≤ (|α| / (n : ℝ)) * |((n + 1 : ℕ) : ℝ) - (n : ℝ)| := by
          apply intervalIntegral.norm_integral_le_of_norm_le_const
          intro t ht
          have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by rw [hlen]; linarith
          have ht' : t ∈ Set.Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ) := by
            rwa [Set.uIoc_of_le hle] at ht
          have htn : (n : ℝ) ≤ t := le_of_lt ht'.1
          have htup : t ≤ (n : ℝ) + 1 := by rw [← hlen]; exact ht'.2
          exact norm_cpow_diff_le_log n hn1 t htn htup α
      _ = |α| / (n : ℝ) := by
          have hsub : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by rw [hlen]; ring
          rw [hsub, abs_one, mul_one]
  -- decomposition identity
  have hsplitS : (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ r)
      = (∑ n ∈ Finset.Icc 1 (N - 1), (n : ℂ) ^ r) + (N : ℂ) ^ r := by
    have hNeq : N = (N - 1) + 1 := by omega
    conv_lhs => rw [hNeq]
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ (N - 1) + 1)]
    rw [show N - 1 + 1 = N by omega]
  have hSp_eq : (∑ n ∈ Finset.Icc 1 (N - 1), (n : ℂ) ^ r)
      = (∑ n ∈ Finset.Icc 1 (N - 1),
          ((n : ℂ) ^ r - ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), (t : ℂ) ^ r))
        + ((N : ℂ) ^ (1 + r) - 1) / (1 + r) := by
    have hsum_int' := hsum_int
    rw [hInt'] at hsum_int'
    have hdecomp : ∑ n ∈ Finset.Icc 1 (N - 1), (n : ℂ) ^ r
        = ∑ n ∈ Finset.Icc 1 (N - 1),
            (((n : ℂ) ^ r - ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), (t : ℂ) ^ r)
              + ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), (t : ℂ) ^ r) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      ring
    rw [hdecomp, Finset.sum_add_distrib, hsum_int']
  have hdecomp_final : (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ r) -
        (N : ℂ) ^ (1 + r) / (1 + r)
      = ((N : ℂ) ^ r - 1 / (1 + r)) +
        ∑ n ∈ Finset.Icc 1 (N - 1),
          ((n : ℂ) ^ r - ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), (t : ℂ) ^ r) := by
    rw [hsplitS, hSp_eq]
    field_simp [hden]
    ring
  -- norm of leading term
  have hnorm_fN : ‖(N : ℂ) ^ r‖ = 1 := by
    have h := norm_cpow_nat N hN r
    rw [h, hr]; simp
  have hden_norm : 1 ≤ ‖(1 + r : ℂ)‖ := by
    have hre : (1 + r).re = 1 := by simp [r]
    calc (1 : ℝ) = |(1 + r).re| := by rw [hre]; simp
      _ ≤ ‖(1 + r : ℂ)‖ := by
          rw [Complex.norm_eq_abs]
          exact Complex.abs_re_le_abs (1 + r)
  have hnorm_inv : ‖(1 : ℂ) / (1 + r)‖ ≤ 1 := by
    rw [norm_div, norm_one]
    exact div_le_one_of_le₀ hden_norm (norm_nonneg _)
  have hlead : ‖(N : ℂ) ^ r - 1 / (1 + r)‖ ≤ 2 := by
    have hdiv : (1 : ℂ) / (1 + r) = 1 / (1 + r) := by simp
    rw [← hdiv]
    calc ‖(N : ℂ) ^ r - (1 : ℂ) / (1 + r)‖
        ≤ ‖(N : ℂ) ^ r‖ + ‖(1 : ℂ) / (1 + r)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (le_of_eq hnorm_fN) hnorm_inv
      _ = 2 := by norm_num
  -- final bound
  have hsumerr : ∑ n ∈ Finset.Icc 1 (N - 1),
      ‖(n : ℂ) ^ r - ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), (t : ℂ) ^ r‖
      ≤ |α| * (1 + Real.log (N : ℝ)) := by
    calc ∑ n ∈ Finset.Icc 1 (N - 1),
          ‖(n : ℂ) ^ r - ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), (t : ℂ) ^ r‖
        ≤ ∑ n ∈ Finset.Icc 1 (N - 1), |α| / (n : ℝ) :=
          Finset.sum_le_sum herr
      _ = |α| * ∑ n ∈ Finset.Icc 1 (N - 1), (1 : ℝ) / (n : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          ring
      _ ≤ |α| * (1 + Real.log (N : ℝ)) := by
          apply mul_le_mul_of_nonneg_left (sum_inv_Icc_one_le hN)
          exact abs_nonneg α
  rw [hdecomp_final]
  calc ‖((N : ℂ) ^ r - 1 / (1 + r)) +
        ∑ n ∈ Finset.Icc 1 (N - 1),
          ((n : ℂ) ^ r - ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), (t : ℂ) ^ r)‖
      ≤ ‖(N : ℂ) ^ r - 1 / (1 + r)‖ +
          ‖∑ n ∈ Finset.Icc 1 (N - 1),
            ((n : ℂ) ^ r - ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), (t : ℂ) ^ r)‖ :=
        norm_add_le _ _
    _ ≤ 2 + ∑ n ∈ Finset.Icc 1 (N - 1),
          ‖(n : ℂ) ^ r - ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), (t : ℂ) ^ r‖ := by
        apply add_le_add hlead
        exact norm_sum_le _ _
    _ ≤ 2 + |α| * (1 + Real.log (N : ℝ)) := by linarith


lemma norm_cpow_one_add_sub_le (r : ℂ) (hr : (1 + r).re = 1)
    {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    ‖(x : ℂ) ^ (1 + r) - (y : ℂ) ^ (1 + r)‖
      ≤ ‖1 + r‖ * max x y * |Real.log x - Real.log y| := by
  have hxpos : (0 : ℝ) < x := by linarith
  have hypos : (0 : ℝ) < y := by linarith
  let g : ℝ → ℂ := fun s => Complex.exp ((s : ℂ) * (1 + r))
  have hderiv : ∀ s ∈ Set.uIcc (Real.log y) (Real.log x),
      HasDerivWithinAt g ((1 + r) * Complex.exp ((s : ℂ) * (1 + r)))
        (Set.uIcc (Real.log y) (Real.log x)) s := by
    intro s hs
    have hcast : HasDerivAt (fun t : ℝ => (t : ℂ) * (1 + r)) (1 + r) s := by
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) s := by
        simpa using Complex.ofRealCLM.hasDerivAt (x := s)
      simpa using h1.mul_const (1 + r)
    have h2 : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * (1 + r)))
        (Complex.exp ((s : ℂ) * (1 + r)) * (1 + r)) s := hcast.cexp
    have h3 : HasDerivAt g ((1 + r) * Complex.exp ((s : ℂ) * (1 + r))) s := by
      simpa [g, mul_comm] using h2
    exact h3.hasDerivWithinAt
  have hbound : ∀ s ∈ Set.uIcc (Real.log y) (Real.log x),
      ‖(1 + r) * Complex.exp ((s : ℂ) * (1 + r))‖ ≤ ‖1 + r‖ * max x y := by
    intro s hs
    rw [norm_mul]
    have hnormexp : ‖Complex.exp ((s : ℂ) * (1 + r))‖ = Real.exp s := by
      rw [Complex.norm_eq_abs, Complex.abs_exp]
      have hre : ((s : ℂ) * (1 + r)).re = s := by
        simp [Complex.mul_re, hr]
      rw [hre]
    rw [hnormexp]
    have hmem := Set.mem_uIcc.mp hs
    have hsle : s ≤ Real.log (max x y) := by
      have hmax_ge : max x y ≤ max x y := le_rfl
      have hlogx : Real.log x ≤ Real.log (max x y) :=
        Real.log_le_log hxpos (le_max_left x y)
      have hlogy : Real.log y ≤ Real.log (max x y) :=
        Real.log_le_log hypos (le_max_right x y)
      rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact le_trans h2 hlogx
      · exact le_trans h2 hlogy
    have hexp_le : Real.exp s ≤ max x y := by
      calc Real.exp s ≤ Real.exp (Real.log (max x y)) := Real.exp_le_exp.mpr hsle
        _ = max x y := Real.exp_log (by positivity)
    apply mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _)
  have hconv : Convex ℝ (Set.uIcc (Real.log y) (Real.log x)) := convex_uIcc _ _
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound hconv
    Set.left_mem_uIcc Set.right_mem_uIcc
  -- h : ‖g (log x) - g (log y)‖ ≤ ‖1+r‖*max x y * ‖log x - log y‖
  have hxform : (x : ℂ) ^ (1 + r) = g (Real.log x) := by
    simpa [g, mul_comm] using cpow_eq_exp_log x hxpos (1 + r)
  have hyform : (y : ℂ) ^ (1 + r) = g (Real.log y) := by
    simpa [g, mul_comm] using cpow_eq_exp_log y hypos (1 + r)
  rw [hxform, hyform]
  simpa [Real.norm_eq_abs] using h

lemma osc_sum_real (z : ℝ) (hz : 1 ≤ z) (α : ℝ) :
    ‖(∑ n ∈ Finset.Icc 1 ⌊z⌋₊, (n : ℂ) ^ ((α : ℂ) * Complex.I)) -
      (z : ℂ) ^ (1 + (α : ℂ) * Complex.I) / (1 + (α : ℂ) * Complex.I)‖
      ≤ 4 + |α| * (1 + Real.log z) := by
  let N : ℕ := ⌊z⌋₊
  have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hz)
  have hzpos : (0 : ℝ) < z := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hNzle : (N : ℝ) ≤ z := Nat.floor_le (le_of_lt hzpos)
  have hzNlt : z < (N : ℝ) + 1 := Nat.lt_floor_add_one z
  let r : ℂ := (α : ℂ) * Complex.I
  have hr : r.re = 0 := by simp [r]
  have hdenre : (1 + r).re = 1 := by simp [r]
  have hden : (1 + r) ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp [hdenre] at this
  have hN_bound := osc_sum_nat N hN1 α
  have hlogN_le : Real.log (N : ℝ) ≤ Real.log z := Real.log_le_log hNpos hNzle
  have hNpart : ‖(∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ r) -
      (N : ℂ) ^ (1 + r) / (1 + r)‖ ≤ 2 + |α| * (1 + Real.log z) := by
    refine le_trans hN_bound ?_
    have : |α| * (1 + Real.log (N : ℝ)) ≤ |α| * (1 + Real.log z) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg α)
      linarith
    linarith
  have hden_norm_ge_one : 1 ≤ ‖(1 + r : ℂ)‖ := by
    have hre_le : (1 + r).re ≤ ‖(1 + r : ℂ)‖ := by
      rw [Complex.norm_eq_abs]
      calc (1 + r).re ≤ |(1 + r).re| := le_abs_self _
        _ ≤ Complex.abs (1 + r) := Complex.abs_re_le_abs _
    simpa [hdenre] using hre_le
  have hden_norm_pos : 0 < ‖(1 + r : ℂ)‖ := lt_of_lt_of_le zero_lt_one hden_norm_ge_one
  have hlogdiff_abs : |Real.log z - Real.log (N : ℝ)| ≤ 1 / (N : ℝ) := by
    have hge1 : 1 ≤ z / (N : ℝ) := by rw [one_le_div hNpos]; exact hNzle
    have hdivpos : 0 < z / (N : ℝ) := by positivity
    have hlogeq : Real.log z - Real.log (N : ℝ) = Real.log (z / (N : ℝ)) := by
      rw [Real.log_div (ne_of_gt hzpos) (ne_of_gt hNpos)]
    have hnonneg : 0 ≤ Real.log z - Real.log (N : ℝ) := by
      rw [hlogeq]; exact Real.log_nonneg hge1
    rw [abs_of_nonneg hnonneg, hlogeq]
    have hle := Real.log_le_sub_one_of_pos hdivpos
    have hratio : z / (N : ℝ) - 1 = (z - (N : ℝ)) / (N : ℝ) := by
      field_simp [ne_of_gt hNpos]
    rw [hratio] at hle
    have hnumle : z - (N : ℝ) ≤ 1 := by linarith
    exact le_trans hle (div_le_div_of_nonneg_right hnumle hNpos.le)
  have hdiff : ‖(N : ℂ) ^ (1 + r) / (1 + r) - (z : ℂ) ^ (1 + r) / (1 + r)‖ ≤ 2 := by
    rw [← sub_div, norm_div]
    have hnum := norm_cpow_one_add_sub_le (r := r) hdenre (x := (N : ℝ)) (y := z)
      (by exact_mod_cast hN1) hz
    have hnum2 : ‖(N : ℂ) ^ (1 + r) - (z : ℂ) ^ (1 + r)‖ ≤ ‖1 + r‖ * 2 := by
      calc ‖(N : ℂ) ^ (1 + r) - (z : ℂ) ^ (1 + r)‖
          ≤ ‖1 + r‖ * max (N : ℝ) z * |Real.log (N : ℝ) - Real.log z| := hnum
        _ = ‖1 + r‖ * z * |Real.log z - Real.log (N : ℝ)| := by
            rw [max_eq_right hNzle, abs_sub_comm]
        _ ≤ ‖1 + r‖ * z * (1 / (N : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg (norm_nonneg _) (le_of_lt hzpos))
            exact hlogdiff_abs
        _ = ‖1 + r‖ * (z / (N : ℝ)) := by ring
        _ ≤ ‖1 + r‖ * 2 := by
            apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
            rw [div_le_iff₀ hNpos]
            have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
            linarith
    rw [div_le_iff₀ hden_norm_pos]
    linarith
  have hdecomp_eq :
      (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ r) - (z : ℂ) ^ (1 + r) / (1 + r)
        = ((∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ r) - (N : ℂ) ^ (1 + r) / (1 + r))
          + ((N : ℂ) ^ (1 + r) / (1 + r) - (z : ℂ) ^ (1 + r) / (1 + r)) := by
    simp only [div_eq_mul_inv]
    ring
  calc ‖(∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ r) - (z : ℂ) ^ (1 + r) / (1 + r)‖
      = ‖((∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ r) - (N : ℂ) ^ (1 + r) / (1 + r))
          + ((N : ℂ) ^ (1 + r) / (1 + r) - (z : ℂ) ^ (1 + r) / (1 + r))‖ := by
          rw [hdecomp_eq]
    _ ≤ ‖(∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ r) - (N : ℂ) ^ (1 + r) / (1 + r)‖
          + ‖(N : ℂ) ^ (1 + r) / (1 + r) - (z : ℂ) ^ (1 + r) / (1 + r)‖ :=
        norm_add_le _ _
    _ ≤ (2 + |α| * (1 + Real.log z)) + 2 := add_le_add hNpart hdiff
    _ = 4 + |α| * (1 + Real.log z) := by ring



lemma natCast_cpow_mul {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (s : ℂ) :
    (((m * n : ℕ) : ℂ) ^ s) = (m : ℂ) ^ s * (n : ℂ) ^ s := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hmnpos : (0 : ℝ) < ((m * n : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_pos (by omega) (by omega))
  have hcastmul : ((m * n : ℕ) : ℂ) = ((m : ℝ) : ℂ) * ((n : ℝ) : ℂ) := by
    push_cast; ring
  have hlhs : (((m : ℝ) * (n : ℝ) : ℝ) : ℂ) ^ s
      = Complex.exp (((Real.log ((m : ℝ) * (n : ℝ)) : ℝ) : ℂ) * s) :=
    cpow_eq_exp_log ((m : ℝ) * (n : ℝ)) (by positivity) s
  have hmform : (m : ℂ) ^ s
      = Complex.exp (((Real.log (m : ℝ) : ℝ) : ℂ) * s) := by
    simpa using cpow_eq_exp_log (m : ℝ) hmpos s
  have hnform : (n : ℂ) ^ s
      = Complex.exp (((Real.log (n : ℝ) : ℝ) : ℂ) * s) := by
    simpa using cpow_eq_exp_log (n : ℝ) hnpos s
  have hcastprod : (((m : ℝ) * (n : ℝ) : ℝ) : ℂ) = ((m : ℝ) : ℂ) * ((n : ℝ) : ℂ) := by
    push_cast; ring
  calc (((m * n : ℕ) : ℂ) ^ s)
      = ((((m : ℝ) * (n : ℝ) : ℝ) : ℂ) ^ s) := by rw [hcastmul, hcastprod]
    _ = Complex.exp (((Real.log ((m : ℝ) * (n : ℝ)) : ℝ) : ℂ) * s) := hlhs
    _ = Complex.exp ((((Real.log (m : ℝ) + Real.log (n : ℝ)) : ℝ) : ℂ) * s) := by
        rw [Real.log_mul (ne_of_gt hmpos) (ne_of_gt hnpos)]
    _ = Complex.exp ((((Real.log (m : ℝ) : ℝ) : ℂ) * s) + (((Real.log (n : ℝ) : ℝ) : ℂ) * s)) := by
        congr 1; push_cast; ring
    _ = Complex.exp (((Real.log (m : ℝ) : ℝ) : ℂ) * s) *
          Complex.exp (((Real.log (n : ℝ) : ℝ) : ℂ) * s) := Complex.exp_add _ _
    _ = (m : ℂ) ^ s * (n : ℂ) ^ s := by rw [← hmform, ← hnform]

noncomputable def rExp (α : ℝ) : ℂ := (α : ℂ) * Complex.I

noncomputable def Msum (α : ℝ) (z : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 ⌊z⌋₊, (m : ℂ) ^ rExp α

noncomputable def Tsum (h : ℕ → ℂ) (α : ℝ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, h n * (n : ℂ) ^ rExp α

set_option maxHeartbeats 1000000 in
lemma Tsum_eq_sum_GCM {h : ℕ → ℂ} (hcm : IsCompletelyMultiplicative h)
    (α : ℝ) (N : ℕ) :
    Tsum h α N = ∑ d ∈ Finset.Icc 1 N, gCM h d * (d : ℂ) ^ rExp α *
      Msum α ((N : ℝ) / (d : ℝ)) := by
  let r : ℂ := rExp α
  calc Tsum h α N
      = ∑ n ∈ Finset.Icc 1 N, (∑ d ∈ n.divisors, gCM h d) * (n : ℂ) ^ r := by
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have hn0 : n ≠ 0 := by omega
        rw [gCM_sum_divisors (h := h) hn0]
    _ = ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, gCM h d * (n : ℂ) ^ r := by
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [Finset.sum_mul]
    _ = ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors,
          gCM h d * (((d * (n / d) : ℕ) : ℂ) ^ r) := by
        refine Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun d hd => ?_
        have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
        rw [Nat.mul_div_cancel' hdvd]
    _ = ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors,
          gCM h d * ((d : ℂ) ^ r * ((n / d : ℕ) : ℂ) ^ r) := by
        refine Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun d hd => ?_
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have hn0 : n ≠ 0 := by omega
        have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
        have hd1 : 1 ≤ d := by
          have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
          omega
        have hnd1 : 1 ≤ n / d := by
          by_contra h0
          have hlt : n / d < 1 := Nat.lt_of_not_le h0
          have hzero : n / d = 0 := Nat.lt_one_iff.mp hlt
          have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
          rw [hzero, mul_zero] at hmul
          omega
        rw [natCast_cpow_mul hd1 hnd1 r]
    _ = ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors,
          gCM h d * (d : ℂ) ^ r * ((n / d : ℕ) : ℂ) ^ r := by
        refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun d _ => ?_
        ring
    _ = ∑ d ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 (N / d),
          gCM h d * (d : ℂ) ^ r * (m : ℂ) ^ r :=
        ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux.MeanLog.sum_divisors_swap
          N (fun d m => gCM h d * (d : ℂ) ^ r * (m : ℂ) ^ r)
    _ = ∑ d ∈ Finset.Icc 1 N, gCM h d * (d : ℂ) ^ r *
          Msum α ((N : ℝ) / (d : ℝ)) := by
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [← Finset.mul_sum]
        congr 1
        unfold Msum
        rw [Nat.floor_div_eq_div N d]


lemma hasDerivAt_log_log {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun x : ℝ => Real.log (Real.log x))
      ((t * Real.log t)⁻¹) t := by
  have htpos : 0 < t := by linarith
  have hlogpos : 0 < Real.log t := Real.log_pos ht
  have h1 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log (ne_of_gt htpos)
  have h2 : HasDerivAt Real.log (Real.log t)⁻¹ (Real.log t) :=
    Real.hasDerivAt_log (ne_of_gt hlogpos)
  have hcomp := h2.comp t h1
  have heq : (Real.log t)⁻¹ * t⁻¹ = (t * Real.log t)⁻¹ := by
    field_simp [ne_of_gt htpos, ne_of_gt hlogpos]
    ring
  simpa only [Function.comp_apply, heq] using hcomp

lemma integral_inv_mul_log {D N : ℝ} (hD : 1 < D) (hDN : D ≤ N) :
    ∫ t in D..N, (1 : ℝ) / (t * Real.log t) = Real.log (Real.log N) - Real.log (Real.log D) := by
  have hDpos : 0 < D := by linarith
  have hNpos : 0 < N := by linarith
  have hlogDpos : 0 < Real.log D := Real.log_pos hD
  have hlogNpos : 0 < Real.log N := Real.log_pos (lt_of_lt_of_le hD hDN)
  have hcont : ContinuousOn (fun t : ℝ => (1 : ℝ) / (t * Real.log t)) (Set.Icc D N) := by
    apply ContinuousOn.div continuousOn_const
    · apply ContinuousOn.mul continuousOn_id
      apply Real.continuousOn_log.mono
      intro x hx
      have hx0 : 0 < x := by linarith [hx.1, hD]
      exact ne_of_gt hx0
    · intro x hx
      have hxpos : 0 < x := by linarith [hx.1, hD]
      have hxlog : 0 < Real.log x := Real.log_pos (by linarith [hx.1, hD])
      positivity
  have hcont' : ContinuousOn (fun t : ℝ => (1 : ℝ) / (t * Real.log t)) (Set.uIcc D N) := by
    rwa [Set.uIcc_of_le hDN]
  have hint : IntervalIntegrable (fun t : ℝ => (1 : ℝ) / (t * Real.log t)) volume D N :=
    hcont'.intervalIntegrable
  have hderiv : ∀ x ∈ Set.uIcc D N,
      HasDerivAt (fun t : ℝ => Real.log (Real.log t)) ((1 : ℝ) / (x * Real.log x)) x := by
    intro x hx
    have hx1 : 1 < x := by
      have hmem := Set.mem_uIcc.mp hx
      rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · linarith
      · linarith
    have h := hasDerivAt_log_log hx1
    convert h using 1
    field_simp
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simpa using h

lemma sum_tail_inv_mul_log_le {D N : ℕ} (hD : 2 ≤ D) (hDN : D ≤ N) :
    ∑ m ∈ Finset.Icc D (N - 1), (1 : ℝ) / ((m : ℝ) * Real.log (m : ℝ))
      ≤ 1 / ((D : ℝ) * Real.log (D : ℝ)) +
          (Real.log (Real.log (N : ℝ)) - Real.log (Real.log (D : ℝ))) := by
  have hD2R : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hDpos : (0 : ℝ) < (D : ℝ) := by linarith
  have hDlogpos : 0 < Real.log (D : ℝ) := Real.log_pos (by linarith)
  let f : ℝ → ℝ := fun t => (1 : ℝ) / (t * Real.log t)
  have hf_nonneg : ∀ t : ℝ, 1 ≤ t → 0 ≤ f t := by
    intro t ht
    have htpos : 0 < t := by linarith
    have hlog : 0 ≤ Real.log t := Real.log_nonneg ht
    have hden : 0 ≤ t * Real.log t := mul_nonneg (le_of_lt htpos) hlog
    exact div_nonneg zero_le_one hden
  have hf_anti : AntitoneOn f (Set.Icc (D : ℝ) (N : ℝ)) := by
    intro x hx y hy hxy
    have hxpos : 0 < x := lt_of_lt_of_le hDpos hx.1
    have hypos : 0 < y := lt_of_lt_of_le hxpos hxy
    have hxlog : 0 < Real.log x := Real.log_pos (by linarith [hx.1])
    have hylog : 0 < Real.log y := Real.log_pos (by linarith [hy.1])
    have hlog_le : Real.log x ≤ Real.log y := Real.log_le_log hxpos hxy
    have hmul_le : x * Real.log x ≤ y * Real.log y := by nlinarith
    have hxden : 0 < x * Real.log x := mul_pos hxpos hxlog
    exact one_div_le_one_div_of_le hxden hmul_le
  have hsub : Finset.Icc D (N - 1) ⊆ insert D (Finset.Ico (D + 1) (N + 1)) := by
    intro x hx
    simp only [Finset.mem_Icc] at hx
    simp only [Finset.mem_insert, Finset.mem_Ico]
    omega
  have hle1 : ∑ m ∈ Finset.Icc D (N - 1), f (m : ℝ)
      ≤ ∑ m ∈ insert D (Finset.Ico (D + 1) (N + 1)), f (m : ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro m hm hmnot
    simp only [Finset.mem_insert, Finset.mem_Ico] at hm
    have hm1 : 1 ≤ m := by omega
    exact hf_nonneg (m : ℝ) (by exact_mod_cast hm1)
  have hinsert : ∑ m ∈ insert D (Finset.Ico (D + 1) (N + 1)), f (m : ℝ)
      = f (D : ℝ) + ∑ i ∈ Finset.range (N - D), f ((D : ℝ) + ((i + 1 : ℕ) : ℝ)) := by
    have hnotmem : D ∉ Finset.Ico (D + 1) (N + 1) := by simp
    rw [Finset.sum_insert hnotmem]
    congr 1
    rw [Finset.sum_Ico_eq_sum_range (fun m : ℕ => f (m : ℝ)) (D + 1) (N + 1)]
    have hcard : N + 1 - (D + 1) = N - D := by omega
    rw [hcard]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    push_cast
    ring
  have hint_le : ∑ i ∈ Finset.range (N - D), f ((D : ℝ) + ((i + 1 : ℕ) : ℝ))
      ≤ ∫ x in (D : ℝ)..(N : ℝ), f x := by
    have hset : (D : ℝ) + ((N - D : ℕ) : ℝ) = (N : ℝ) := by
      rw [Nat.cast_sub hDN]; ring
    have h := AntitoneOn.sum_le_integral (x₀ := (D : ℝ)) (a := N - D) (f := f)
      (by
        have hset' : (D : ℝ) + ((N - D : ℕ) : ℝ) = (N : ℝ) := hset
        rw [hset']
        exact hf_anti)
    simpa [hset, add_comm, add_left_comm, add_assoc] using h
  have hintegral := integral_inv_mul_log (D := (D : ℝ)) (N := (N : ℝ))
    (by linarith) (by exact_mod_cast hDN)
  have hfD : f (D : ℝ) = 1 / ((D : ℝ) * Real.log (D : ℝ)) := rfl
  calc ∑ m ∈ Finset.Icc D (N - 1), (1 : ℝ) / ((m : ℝ) * Real.log (m : ℝ))
      = ∑ m ∈ Finset.Icc D (N - 1), f (m : ℝ) := rfl
    _ ≤ ∑ m ∈ insert D (Finset.Ico (D + 1) (N + 1)), f (m : ℝ) := hle1
    _ = f (D : ℝ) + ∑ i ∈ Finset.range (N - D), f ((D : ℝ) + ((i + 1 : ℕ) : ℝ)) := hinsert
    _ ≤ f (D : ℝ) + ∫ x in (D : ℝ)..(N : ℝ), f x := add_le_add_left hint_le _
    _ = 1 / ((D : ℝ) * Real.log (D : ℝ)) +
          (Real.log (Real.log (N : ℝ)) - Real.log (Real.log (D : ℝ))) := by
        rw [hfD, hintegral]


lemma cpow_div_real {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (s : ℂ) :
    (((x / y : ℝ) : ℂ) ^ s) = (x : ℂ) ^ s / (y : ℂ) ^ s := by
  have hxpos : (0 : ℝ) < x := by linarith
  have hypos : (0 : ℝ) < y := by linarith
  have hxypos : (0 : ℝ) < x / y := div_pos hxpos hypos
  have hcast : (((x / y : ℝ)) : ℂ) = (x : ℂ) / (y : ℂ) := by
    push_cast; ring
  have hxform : (x : ℂ) ^ s = Complex.exp (((Real.log x : ℝ) : ℂ) * s) :=
    cpow_eq_exp_log x hxpos s
  have hyform : (y : ℂ) ^ s = Complex.exp (((Real.log y : ℝ) : ℂ) * s) :=
    cpow_eq_exp_log y hypos s
  have hxyform : (((x / y : ℝ) : ℂ)) ^ s
      = Complex.exp (((Real.log (x / y) : ℝ) : ℂ) * s) :=
    cpow_eq_exp_log (x / y) hxypos s
  rw [hxyform, hxform, hyform, Real.log_div (ne_of_gt hxpos) (ne_of_gt hypos)]
  rw [← Complex.exp_sub]
  congr 1
  push_cast
  ring

lemma natCast_div_cpow (N d : ℕ) (hN : 1 ≤ N) (hd : 1 ≤ d) (s : ℂ) :
    ((((N : ℝ) / (d : ℝ) : ℝ) : ℂ) ^ s) = (N : ℂ) ^ s / (d : ℂ) ^ s := by
  have h := cpow_div_real (x := (N : ℝ)) (y := (d : ℝ))
    (by exact_mod_cast hN) (by exact_mod_cast hd) s
  simpa using h

lemma cpow_mul_div_one_add {N d : ℕ} (hN : 1 ≤ N) (hd : 1 ≤ d) (r : ℂ) :
    (d : ℂ) ^ r * (((N : ℝ) / (d : ℝ) : ℝ) : ℂ) ^ (1 + r)
      = (N : ℂ) ^ (1 + r) / (d : ℂ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hdiv := natCast_div_cpow N d hN hd (1 + r)
  have hdne : (d : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hdpos)
  have hsub : (d : ℂ) ^ r / (d : ℂ) ^ (1 + r) = (d : ℂ)⁻¹ := by
    rw [← Complex.cpow_sub r (1 + r) hdne]
    have : r - (1 + r) = -1 := by ring
    rw [this]
    simpa using Complex.cpow_neg (d : ℂ) 1
  calc (d : ℂ) ^ r * (((N : ℝ) / (d : ℝ) : ℝ) : ℂ) ^ (1 + r)
      = (d : ℂ) ^ r * ((N : ℂ) ^ (1 + r) / (d : ℂ) ^ (1 + r)) := by rw [hdiv]
    _ = (N : ℂ) ^ (1 + r) * ((d : ℂ) ^ r / (d : ℂ) ^ (1 + r)) := by ring
    _ = (N : ℂ) ^ (1 + r) * (d : ℂ)⁻¹ := by rw [hsub]
    _ = (N : ℂ) ^ (1 + r) / (d : ℂ) := by ring


lemma norm_natCast_rExp {n : ℕ} (hn : 1 ≤ n) (α : ℝ) :
    ‖(n : ℂ) ^ rExp α‖ = 1 := by
  have h := norm_cpow_nat n hn (rExp α)
  have hr : (rExp α).re = 0 := by simp [rExp]
  rw [h, hr]
  simp

lemma norm_Msum_le (α : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    ‖Msum α z‖ ≤ z := by
  unfold Msum
  let k : ℕ := ⌊z⌋₊
  calc ‖∑ m ∈ Finset.Icc 1 k, (m : ℂ) ^ rExp α‖
      ≤ ∑ m ∈ Finset.Icc 1 k, ‖(m : ℂ) ^ rExp α‖ := norm_sum_le _ _
    _ = ∑ _m ∈ Finset.Icc 1 k, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro m hm
        exact norm_natCast_rExp (Finset.mem_Icc.mp hm).1 α
    _ = (k : ℝ) := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
        congr 1
    _ ≤ z := Nat.floor_le hz

lemma Msum_zero (z : ℝ) : Msum 0 z = (⌊z⌋₊ : ℂ) := by
  unfold Msum
  have hr : rExp (0 : ℝ) = 0 := by simp [rExp]
  calc ∑ m ∈ Finset.Icc 1 ⌊z⌋₊, (m : ℂ) ^ rExp 0
      = ∑ m ∈ Finset.Icc 1 ⌊z⌋₊, (1 : ℂ) := by
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [hr, Complex.cpow_zero]
    _ = (⌊z⌋₊ : ℂ) := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        have hcast : (((⌊z⌋₊ + 1 - 1 : ℕ)) : ℂ) = (⌊z⌋₊ : ℂ) := by
          congr 1
        rw [hcast, mul_one]

lemma sum_Ioc_div_eq (a : ℕ → ℝ) : ∀ {D N : ℕ}, 1 ≤ D → D ≤ N →
    (∑ d ∈ Finset.Ioc D N, a d / (d : ℝ))
      = (∑ n ∈ Finset.Icc 1 N, a n) / (N : ℝ)
        - (∑ n ∈ Finset.Icc 1 D, a n) / (D : ℝ)
        + ∑ m ∈ Finset.Icc D (N - 1),
            (∑ n ∈ Finset.Icc 1 m, a n) *
              ((1 : ℝ) / (m : ℝ) - 1 / ((m : ℝ) + 1)) := by
  intro D N hD hDN
  induction N, hDN using Nat.le_induction with
  | base =>
      have hIoc : Finset.Ioc D D = ∅ := Finset.Ioc_self D
      have hIcc : Finset.Icc D (D - 1) = ∅ := by
        ext x
        simp only [Finset.mem_Icc, Finset.not_mem_empty, iff_false]
        omega
      rw [hIoc, hIcc, Finset.sum_empty, Finset.sum_empty]
      ring
  | succ N hDN ih =>
      have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hN1pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N + 1)
      have hsplit : Finset.Ioc D (N + 1) = insert (N + 1) (Finset.Ioc D N) := by
        ext x
        simp only [Finset.mem_Ioc, Finset.mem_insert]
        omega
      have hnotmem : N + 1 ∉ Finset.Ioc D N := by simp
      rw [hsplit, Finset.sum_insert hnotmem]
      have hIcc_succ : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem2 : N + 1 ∉ Finset.Icc 1 N := by simp
      rw [hIcc_succ, Finset.sum_insert hnotmem2]
      have hsub : (N + 1) - 1 = N := by omega
      rw [hsub]
      have hNsplit : N = (N - 1) + 1 := by omega
      have hsplit_sum : ∑ m ∈ Finset.Icc D N,
            (∑ n ∈ Finset.Icc 1 m, a n) * ((1 : ℝ) / (m : ℝ) - 1 / ((m : ℝ) + 1))
          = (∑ m ∈ Finset.Icc D (N - 1),
              (∑ n ∈ Finset.Icc 1 m, a n) * ((1 : ℝ) / (m : ℝ) - 1 / ((m : ℝ) + 1)))
            + (∑ n ∈ Finset.Icc 1 N, a n) * ((1 : ℝ) / (N : ℝ) - 1 / ((N : ℝ) + 1)) := by
        conv_lhs => rw [hNsplit]
        rw [Finset.sum_Icc_succ_top (by omega : D ≤ (N - 1) + 1)]
        rw [show N - 1 + 1 = N by omega]
      rw [hsplit_sum]
      have hsum_prev := ih
      -- Note left has a(N+1)/(N+1) + old LHS
      rw [hsum_prev]
      push_cast
      field_simp [ne_of_gt hDpos, ne_of_gt hNpos, ne_of_gt hN1pos]
      ring


lemma exp_twenty_le_ten_pow_twelve : Real.exp 20 ≤ (10 : ℝ) ^ 12 := by
  have h20 : Real.exp 20 = (Real.exp 10) ^ 2 := by
    have h := Real.exp_nat_mul (10 : ℝ) 2
    norm_num at h
    simpa using h
  rw [h20]
  have h10 := exp_ten_le_65536
  have hsq : (Real.exp 10) ^ 2 ≤ (65536 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (le_of_lt (Real.exp_pos 10)) h10 2
  have hnum : (65536 : ℝ) ^ 2 ≤ (10 : ℝ) ^ 12 := by norm_num
  exact le_trans hsq hnum

set_option maxHeartbeats 2000000 in
lemma cutoff_bounds {N : ℕ} {α : ℝ}
    (hN : 10 ^ 12 ≤ N) (ha_sqrt : |α| ≤ Real.sqrt (N : ℝ))
    (ha_log : |α| ≤ Real.log (N : ℝ))
    (hlog_alpha : Real.log (1 + |α|) ≤ Real.log (N : ℝ) / 4) :
    let a : ℝ := |α|
    let D : ℕ := ⌊(N : ℝ) / (1 + a)⌋₊
    Real.log (N : ℝ) ≥ 20 ∧ 0 < Real.log (N : ℝ) ∧
      0 < (D : ℝ) ∧ 65536 ≤ D ∧ D ≤ N ∧
      (N : ℝ) / (D : ℝ) ≤ 2 * (1 + a) ∧
      (2 * Real.log (N : ℝ)) / 5 ≤ Real.log (D : ℝ) ∧
      a ≤ 2 * ((N : ℝ) / Real.log (N : ℝ)) := by
  intro a D
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hNgt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hlogNpos : 0 < Real.log (N : ℝ) := Real.log_pos hNgt1
  have hlogNge10 : 10 ≤ Real.log (N : ℝ) := by
    rw [Real.le_log_iff_exp_le hNpos]
    exact le_trans exp_ten_le_65536 (by exact_mod_cast (by omega : 65536 ≤ N))
  have hlogNge20 : 20 ≤ Real.log (N : ℝ) := by
    rw [Real.le_log_iff_exp_le hNpos]
    calc Real.exp 20 ≤ (10 : ℝ) ^ 12 := exp_twenty_le_ten_pow_twelve
      _ ≤ (N : ℝ) := by exact_mod_cast hN
  have hsqrtN_ge : (1000000 : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (le_of_lt hNpos)]
    have h := (show ((1000000 : ℝ) ^ 2) ≤ (N : ℝ) by
      norm_num
      exact_mod_cast hN)
    exact h
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := by linarith
  have ha_nonneg : 0 ≤ a := abs_nonneg α
  have h1a_pos : 0 < 1 + a := by linarith
  -- D facts
  have hD_le_Y : (D : ℝ) ≤ (N : ℝ) / (1 + a) := by
    exact Nat.floor_le (div_nonneg (le_of_lt hNpos) (le_of_lt h1a_pos))
  have hY_lt_D1 : (N : ℝ) / (1 + a) < (D : ℝ) + 1 := Nat.lt_floor_add_one _
  have h1a_le : 1 + a ≤ 2 * Real.sqrt (N : ℝ) := by
    nlinarith
  have hY_ge : Real.sqrt (N : ℝ) / 2 ≤ (N : ℝ) / (1 + a) := by
    have h1 : (N : ℝ) / (2 * Real.sqrt (N : ℝ)) ≤ (N : ℝ) / (1 + a) :=
      div_le_div_of_nonneg_left (le_of_lt hNpos) (by positivity) h1a_le
    have h2 : (N : ℝ) / (2 * Real.sqrt (N : ℝ)) = Real.sqrt (N : ℝ) / 2 := by
      field_simp [ne_of_gt hsqrtN_pos]
      nlinarith [Real.sq_sqrt (le_of_lt hNpos)]
    rwa [h2] at h1
  have hD_ge_halfY : (N : ℝ) / (2 * (1 + a)) ≤ (D : ℝ) := by
    have hYbig : (2 : ℝ) ≤ (N : ℝ) / (1 + a) := by
      have : (500000 : ℝ) ≤ Real.sqrt (N : ℝ) / 2 := by linarith
      linarith
    have hYhalf : (N : ℝ) / (2 * (1 + a)) = ((N : ℝ) / (1 + a)) / 2 := by
      field_simp [ne_of_gt h1a_pos, ne_of_gt hNpos]
      ring
    rw [hYhalf]
    linarith
  have hD_ge_sqrt4 : Real.sqrt (N : ℝ) / 4 ≤ (D : ℝ) := by
    have h1 : Real.sqrt (N : ℝ) / 4 ≤ (N : ℝ) / (2 * (1 + a)) := by
      have h := div_le_div_of_nonneg_left (show 0 ≤ (N : ℝ) / 2 by positivity)
        (by positivity : 0 < 1 + a) (show 1 + a ≤ 1 + Real.sqrt (N : ℝ) by linarith)
      -- cleaner: use h1a_le and N relation
      have hbase : (N : ℝ) / (2 * (2 * Real.sqrt (N : ℝ))) ≤ (N : ℝ) / (2 * (1 + a)) := by
        apply div_le_div_of_nonneg_left (le_of_lt hNpos)
        · positivity
        · nlinarith
      have heq : (N : ℝ) / (2 * (2 * Real.sqrt (N : ℝ))) = Real.sqrt (N : ℝ) / 4 := by
        field_simp [ne_of_gt hsqrtN_pos]
        nlinarith [Real.sq_sqrt (le_of_lt hNpos)]
      linarith
    linarith
  have hD_pos : 0 < (D : ℝ) := by linarith
  have hD_ge : 65536 ≤ D := by
    have hR : (65536 : ℝ) ≤ (D : ℝ) := by
      have : (250000 : ℝ) ≤ Real.sqrt (N : ℝ) / 4 := by linarith
      linarith
    exact_mod_cast hR
  have hD_le_N : D ≤ N := by
    have hle : (D : ℝ) ≤ (N : ℝ) := by
      have h := le_trans hD_le_Y (div_le_self (le_of_lt hNpos) (by linarith : 1 ≤ 1 + a))
      exact h
    exact_mod_cast hle
  have hND_le : (N : ℝ) / (D : ℝ) ≤ 2 * (1 + a) := by
    rw [div_le_iff₀ hD_pos]
    have h := hD_ge_halfY
    have : (N : ℝ) ≤ (2 * (1 + a)) * (D : ℝ) := by
      have := mul_le_mul_of_nonneg_right hD_ge_halfY (by positivity : 0 ≤ 2 * (1 + a))
      field_simp [ne_of_gt h1a_pos] at this
      linarith
    linarith
  have hlogD_ge : (2 * Real.log (N : ℝ)) / 5 ≤ Real.log (D : ℝ) := by
    have hlog2le1 : Real.log 2 ≤ 1 := by
      have hlt := Real.log_two_lt_d9
      norm_num at hlt
      linarith
    have hlog4 : Real.log (4 : ℝ) ≤ 2 := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      rw [h4, Real.log_pow]
      norm_num
      linarith [hlog2le1]
    have hlelog : Real.log (Real.sqrt (N : ℝ) / 4) ≤ Real.log (D : ℝ) := by
      apply Real.log_le_log (by positivity)
      exact hD_ge_sqrt4
    have hlogval : Real.log (Real.sqrt (N : ℝ) / 4)
        = Real.log (N : ℝ) / 2 - Real.log 4 := by
      rw [Real.log_div (ne_of_gt hsqrtN_pos) (by norm_num)]
      rw [Real.log_sqrt (le_of_lt hNpos)]
    rw [hlogval] at hlelog
    have : Real.log (N : ℝ) / 2 - Real.log 4 ≥ (2 * Real.log (N : ℝ)) / 5 := by
      linarith
    linarith
  have ha_le_div : a ≤ 2 * ((N : ℝ) / Real.log (N : ℝ)) := by
    have hsqrt_le_div : Real.sqrt (N : ℝ) ≤ 2 * ((N : ℝ) / Real.log (N : ℝ)) := by
      rw [← mul_div_assoc, le_div_iff₀ hlogNpos]
      have hlog_le : Real.log (N : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
        have h := Real.log_le_rpow_div (le_of_lt hNpos) (by norm_num : (0 : ℝ) < 1 / 2)
        have hsqrt : (N : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt (N : ℝ) :=
          (Real.sqrt_eq_rpow (N : ℝ)).symm
        rw [hsqrt] at h
        norm_num at h
        linarith
      -- sqrtN * logN ≤ 2 * N
      have hprod := mul_le_mul_of_nonneg_left hlog_le (le_of_lt hsqrtN_pos)
      have hsq := Real.mul_self_sqrt (le_of_lt hNpos)
      nlinarith
    exact le_trans ha_sqrt hsqrt_le_div
  exact ⟨hlogNge20, hlogNpos, hD_pos, hD_ge, hD_le_N, hND_le, hlogD_ge, ha_le_div⟩




lemma N_mul_Gsum_sub_Tsum_zero_bound {h : ℕ → ℂ} (hcm : IsCompletelyMultiplicative h)
    (N : ℕ) :
    ‖((N : ℂ) * ∑ d ∈ Finset.Icc 1 N, gCM h d / (d : ℂ)) - Tsum h 0 N‖
      ≤ ACM h N := by
  have hmul : (N : ℂ) * ∑ d ∈ Finset.Icc 1 N, gCM h d / (d : ℂ)
      = ∑ d ∈ Finset.Icc 1 N, gCM h d * ((N : ℂ) / (d : ℂ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    ring
  have hT : Tsum h 0 N =
      ∑ d ∈ Finset.Icc 1 N, gCM h d * (⌊(N : ℝ) / (d : ℝ)⌋₊ : ℂ) := by
    rw [Tsum_eq_sum_GCM hcm 0 N]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Msum_zero]
    have hr0 : rExp (0 : ℝ) = 0 := by simp [rExp]
    rw [hr0, Complex.cpow_zero]
    ring
  rw [hmul, hT, ← Finset.sum_sub_distrib]
  calc ‖∑ d ∈ Finset.Icc 1 N,
        (gCM h d * ((N : ℂ) / (d : ℂ)) - gCM h d * (⌊(N : ℝ) / (d : ℝ)⌋₊ : ℂ))‖
      ≤ ∑ d ∈ Finset.Icc 1 N, ‖gCM h d * ((N : ℂ) / (d : ℂ)) -
          gCM h d * (⌊(N : ℝ) / (d : ℝ)⌋₊ : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ d ∈ Finset.Icc 1 N, aCM h d := by
        apply Finset.sum_le_sum
        intro d hd
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
        have hN1 : 1 ≤ N := le_trans hd1 (Finset.mem_Icc.mp hd).2
        have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
        have hxpos : (0 : ℝ) ≤ (N : ℝ) / (d : ℝ) := by positivity
        have hfloor_le : (⌊(N : ℝ) / (d : ℝ)⌋₊ : ℝ) ≤ (N : ℝ) / (d : ℝ) :=
          Nat.floor_le hxpos
        have hfloor_lt : (N : ℝ) / (d : ℝ) < (⌊(N : ℝ) / (d : ℝ)⌋₊ : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        have hdiff_abs : |(N : ℝ) / (d : ℝ) - (⌊(N : ℝ) / (d : ℝ)⌋₊ : ℝ)| ≤ 1 := by
          rw [abs_le]
          constructor <;> linarith
        have hnormdiff : ‖(N : ℂ) / (d : ℂ) - (⌊(N : ℝ) / (d : ℝ)⌋₊ : ℂ)‖ ≤ 1 := by
          have hcast : (N : ℂ) / (d : ℂ) = (((N : ℝ) / (d : ℝ) : ℝ) : ℂ) := by
            push_cast
            ring
          rw [hcast, show (((N : ℝ) / (d : ℝ) : ℝ) : ℂ) - (⌊(N : ℝ) / (d : ℝ)⌋₊ : ℂ)
              = ((((N : ℝ) / (d : ℝ) - (⌊(N : ℝ) / (d : ℝ)⌋₊ : ℝ)) : ℝ) : ℂ) by push_cast; ring]
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact hdiff_abs
        rw [show gCM h d * ((N : ℂ) / (d : ℂ)) - gCM h d * (⌊(N : ℝ) / (d : ℝ)⌋₊ : ℂ)
            = gCM h d * ((N : ℂ) / (d : ℂ) - (⌊(N : ℝ) / (d : ℝ)⌋₊ : ℂ)) by ring]
        rw [norm_mul, aCM]
        exact mul_le_of_le_one_right (norm_nonneg _) hnormdiff
    _ = ACM h N := rfl




set_option maxHeartbeats 2000000 in
lemma tail_sum_aCM_div_le {h : ℕ → ℂ} {N D : ℕ} {a B K : ℝ}
    (hD2 : 2 ≤ D) (hDle : D ≤ N)
    (hNpos : 0 < (N : ℝ)) (hlogNpos : 0 < Real.log (N : ℝ))
    (hDlogpos : 0 < Real.log (D : ℝ))
    (hlogDge : (2 / 5 : ℝ) * Real.log (N : ℝ) ≤ Real.log (D : ℝ))
    (hKpos : 0 < K) (hB1 : 1 ≤ B) (ha_nonneg : 0 ≤ a)
    (hlogND_le : Real.log ((N : ℝ) / (D : ℝ)) ≤ 1 + Real.log (1 + a))
    (hA_bound : ∀ m : ℕ, 2 ≤ m → m ≤ N →
      ACM h m ≤ K * (m : ℝ) / Real.log (m : ℝ) * B) :
    (∑ d ∈ Finset.Ioc D N, aCM h d / (d : ℝ))
      ≤ 20 * K * B * (1 + Real.log (1 + a)) / Real.log (N : ℝ) := by
  let L : ℝ := 1 + Real.log (1 + a)
  have hLge1 : 1 ≤ L := by
    unfold L
    have : 0 ≤ Real.log (1 + a) := Real.log_nonneg (by linarith)
    linarith
  have hBnonneg : 0 ≤ B := by linarith
  have hKnonneg : 0 ≤ K := le_of_lt hKpos
  have hDpos : 0 < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hid := sum_Ioc_div_eq (fun d => aCM h d) (D := D) (N := N) (by omega) hDle
  have hA_NN : ACM h N / (N : ℝ) ≤ K * B / Real.log (N : ℝ) := by
    have hAnn := hA_bound N (by omega) le_rfl
    have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
    calc ACM h N / (N : ℝ) ≤ (K * (N : ℝ) / Real.log (N : ℝ) * B) / (N : ℝ) :=
          div_le_div_of_nonneg_right hAnn hNpos.le
      _ = K * B / Real.log (N : ℝ) := by
          field_simp [hNne, ne_of_gt hlogNpos]
          ring
  have hA_DD : ACM h D / (D : ℝ) ≤ (5 / 2 : ℝ) * (K * B) / Real.log (N : ℝ) := by
    have hAd := hA_bound D (by omega) hDle
    calc ACM h D / (D : ℝ) ≤ (K * (D : ℝ) / Real.log (D : ℝ) * B) / (D : ℝ) :=
          div_le_div_of_nonneg_right hAd hDpos.le
      _ = K * B / Real.log (D : ℝ) := by
          have hDne : (D : ℝ) ≠ 0 := ne_of_gt hDpos
          field_simp [hDne, ne_of_gt hDlogpos]
          ring
      _ ≤ K * B / ((2 / 5 : ℝ) * Real.log (N : ℝ)) := by
          apply div_le_div_of_nonneg_left
          · exact mul_nonneg hKnonneg hBnonneg
          · positivity
          · exact hlogDge
      _ = (5 / 2 : ℝ) * (K * B) / Real.log (N : ℝ) := by
          field_simp [ne_of_gt hlogNpos]
          ring
  have hSumTerm : ∑ m ∈ Finset.Icc D (N - 1),
        (∑ n ∈ Finset.Icc 1 m, aCM h n) *
          ((1 : ℝ) / (m : ℝ) - 1 / ((m : ℝ) + 1))
      ≤ K * B * (1 / ((D : ℝ) * Real.log (D : ℝ)) +
          (Real.log (Real.log (N : ℝ)) - Real.log (Real.log (D : ℝ)))) := by
    have hterm : ∀ m ∈ Finset.Icc D (N - 1),
        (∑ n ∈ Finset.Icc 1 m, aCM h n) *
          ((1 : ℝ) / (m : ℝ) - 1 / ((m : ℝ) + 1))
        ≤ K * B * ((1 : ℝ) / ((m : ℝ) * Real.log (m : ℝ))) := by
      intro m hm
      obtain ⟨hmD, hmN1⟩ := Finset.mem_Icc.mp hm
      have hm2 : 2 ≤ m := le_trans hD2 hmD
      have hmN : m ≤ N := by omega
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hmlogpos : 0 < Real.log (m : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < m))
      have hAc := hA_bound m hm2 hmN
      have hdiff_eq : (1 : ℝ) / (m : ℝ) - 1 / ((m : ℝ) + 1)
          = 1 / ((m : ℝ) * ((m : ℝ) + 1)) := by
        field_simp [ne_of_gt hmpos]
      have hdiff_nonneg : 0 ≤ (1 : ℝ) / (m : ℝ) - 1 / ((m : ℝ) + 1) := by
        rw [hdiff_eq]; positivity
      have h2 : (K * (m : ℝ) / Real.log (m : ℝ) * B) *
            ((1 : ℝ) / (m : ℝ) - 1 / ((m : ℝ) + 1))
          = K * B * (1 / (((m : ℝ) + 1) * Real.log (m : ℝ))) := by
        rw [hdiff_eq]
        field_simp [ne_of_gt hmpos, ne_of_gt hmlogpos]
        ring
      have h3 : K * B * (1 / (((m : ℝ) + 1) * Real.log (m : ℝ)))
          ≤ K * B * (1 / ((m : ℝ) * Real.log (m : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hKnonneg hBnonneg)
        apply one_div_le_one_div_of_le
        · positivity
        · have hm1 : (0 : ℝ) ≤ (m : ℝ) := le_of_lt hmpos
          nlinarith [hmlogpos]
      calc (∑ n ∈ Finset.Icc 1 m, aCM h n) *
            ((1 : ℝ) / (m : ℝ) - 1 / ((m : ℝ) + 1))
          ≤ (K * (m : ℝ) / Real.log (m : ℝ) * B) *
              ((1 : ℝ) / (m : ℝ) - 1 / ((m : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right hAc hdiff_nonneg
        _ = K * B * (1 / (((m : ℝ) + 1) * Real.log (m : ℝ))) := h2
        _ ≤ K * B * (1 / ((m : ℝ) * Real.log (m : ℝ))) := h3
    calc ∑ m ∈ Finset.Icc D (N - 1),
          (∑ n ∈ Finset.Icc 1 m, aCM h n) *
            ((1 : ℝ) / (m : ℝ) - 1 / ((m : ℝ) + 1))
        ≤ ∑ m ∈ Finset.Icc D (N - 1), K * B * ((1 : ℝ) / ((m : ℝ) * Real.log (m : ℝ))) :=
          Finset.sum_le_sum hterm
      _ = K * B * ∑ m ∈ Finset.Icc D (N - 1), (1 : ℝ) / ((m : ℝ) * Real.log (m : ℝ)) := by
          rw [Finset.mul_sum]
      _ ≤ K * B * (1 / ((D : ℝ) * Real.log (D : ℝ)) +
            (Real.log (Real.log (N : ℝ)) - Real.log (Real.log (D : ℝ)))) := by
          apply mul_le_mul_of_nonneg_left (sum_tail_inv_mul_log_le hD2 hDle)
          exact mul_nonneg hKnonneg hBnonneg
  have hfD : 1 / ((D : ℝ) * Real.log (D : ℝ)) ≤ (5 / 2 : ℝ) / Real.log (N : ℝ) := by
    have hDge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 1 ≤ D)
    calc 1 / ((D : ℝ) * Real.log (D : ℝ)) ≤ 1 / Real.log (D : ℝ) := by
          apply one_div_le_one_div_of_le hDlogpos
          nlinarith
      _ ≤ 1 / ((2 / 5 : ℝ) * Real.log (N : ℝ)) := by
          apply one_div_le_one_div_of_le
          · positivity
          · exact hlogDge
      _ = (5 / 2 : ℝ) / Real.log (N : ℝ) := by
          field_simp [ne_of_gt hlogNpos]
  have hloglog : Real.log (Real.log (N : ℝ)) - Real.log (Real.log (D : ℝ))
      ≤ (5 / 2 : ℝ) * L / Real.log (N : ℝ) := by
    have hlogDleN : Real.log (D : ℝ) ≤ Real.log (N : ℝ) := by
      apply Real.log_le_log hDpos
      exact_mod_cast hDle
    have hratio_pos : 0 < Real.log (N : ℝ) / Real.log (D : ℝ) := by positivity
    have hlogeq : Real.log (Real.log (N : ℝ)) - Real.log (Real.log (D : ℝ))
        = Real.log (Real.log (N : ℝ) / Real.log (D : ℝ)) := by
      rw [Real.log_div (ne_of_gt hlogNpos) (ne_of_gt hDlogpos)]
    rw [hlogeq]
    have h1 : Real.log (Real.log (N : ℝ) / Real.log (D : ℝ))
        ≤ Real.log (N : ℝ) / Real.log (D : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos hratio_pos
    have h2 : Real.log (N : ℝ) / Real.log (D : ℝ) - 1
        = (Real.log (N : ℝ) - Real.log (D : ℝ)) / Real.log (D : ℝ) := by
      field_simp [ne_of_gt hDlogpos]
    have h3 : Real.log (N : ℝ) - Real.log (D : ℝ) ≤ L := by
      have := hlogND_le
      rwa [Real.log_div (ne_of_gt hNpos) (ne_of_gt hDpos)] at this
    have h4 : (Real.log (N : ℝ) - Real.log (D : ℝ)) / Real.log (D : ℝ)
        ≤ L / ((2 / 5 : ℝ) * Real.log (N : ℝ)) := by
      rw [div_le_div_iff₀ hDlogpos (by positivity)]
      have hdiffnn : 0 ≤ Real.log (N : ℝ) - Real.log (D : ℝ) := by linarith
      have hprod := mul_le_mul h3 hlogDge (by positivity : (0 : ℝ) ≤ 2 / 5 * Real.log (N : ℝ)) (by positivity : 0 ≤ L)
      nlinarith [hprod]
    have h5 : L / ((2 / 5 : ℝ) * Real.log (N : ℝ)) = (5 / 2 : ℝ) * L / Real.log (N : ℝ) := by
      field_simp [ne_of_gt hlogNpos]
      ring
    linarith
  have hcoeff_nonneg : 0 ≤ K * B := mul_nonneg hKnonneg hBnonneg
  have hSumBound : ∑ m ∈ Finset.Icc D (N - 1),
        (∑ n ∈ Finset.Icc 1 m, aCM h n) *
          ((1 : ℝ) / (m : ℝ) - 1 / ((m : ℝ) + 1))
      ≤ K * B * ((11 / 2 : ℝ) * L / Real.log (N : ℝ)) := by
    have h1 := hSumTerm
    have h2 := add_le_add hfD hloglog
    have h3 := mul_le_mul_of_nonneg_left h2 hcoeff_nonneg
    have h4 : K * B * ((5 / 2 : ℝ) / Real.log (N : ℝ) + (5 / 2 : ℝ) * L / Real.log (N : ℝ))
        ≤ K * B * ((11 / 2 : ℝ) * L / Real.log (N : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ hcoeff_nonneg
      have hL1 : (5 / 2 : ℝ) / Real.log (N : ℝ) ≤ (5 / 2 : ℝ) * L / Real.log (N : ℝ) := by
        apply div_le_div_of_nonneg_right _ hlogNpos.le
        simpa using mul_le_mul_of_nonneg_left hLge1 (by norm_num : (0 : ℝ) ≤ 5 / 2)
      have hLnonneg : 0 ≤ L := by linarith
      have hL2 : (5 / 2 : ℝ) ≤ (5 / 2 : ℝ) * L :=
        by simpa using mul_le_mul_of_nonneg_left hLge1 (by norm_num : (0 : ℝ) ≤ 5 / 2)
      calc (5 / 2 : ℝ) / Real.log (N : ℝ) + (5 / 2 : ℝ) * L / Real.log (N : ℝ)
          = ((5 / 2 : ℝ) + (5 / 2 : ℝ) * L) / Real.log (N : ℝ) := by
            field_simp [ne_of_gt hlogNpos]
        _ ≤ ((11 / 2 : ℝ) * L) / Real.log (N : ℝ) := by
            apply div_le_div_of_nonneg_right _ hlogNpos.le
            linarith
        _ = (11 / 2 : ℝ) * L / Real.log (N : ℝ) := by ring
    linarith
  calc ∑ d ∈ Finset.Ioc D N, aCM h d / (d : ℝ)
      = ACM h N / (N : ℝ) - ACM h D / (D : ℝ) +
          ∑ m ∈ Finset.Icc D (N - 1),
            (∑ n ∈ Finset.Icc 1 m, aCM h n) *
              ((1 : ℝ) / (m : ℝ) - 1 / ((m : ℝ) + 1)) := hid
    _ ≤ K * B / Real.log (N : ℝ) + ((5 / 2 : ℝ) * (K * B) / Real.log (N : ℝ)) +
          K * B * ((11 / 2 : ℝ) * L / Real.log (N : ℝ)) := by
        have hfirst : ACM h N / (N : ℝ) - ACM h D / (D : ℝ) ≤
            K * B / Real.log (N : ℝ) + ((5 / 2 : ℝ) * (K * B) / Real.log (N : ℝ)) := by
          have hADnn : 0 ≤ ACM h D / (D : ℝ) := by
            apply div_nonneg _ hDpos.le
            exact Finset.sum_nonneg fun n _ => aCM_nonneg h n
          linarith
        linarith
    _ ≤ 20 * K * B * L / Real.log (N : ℝ) := by
        have hX : 0 ≤ K * B / Real.log (N : ℝ) := div_nonneg hcoeff_nonneg hlogNpos.le
        have hY : 0 ≤ K * B * L / Real.log (N : ℝ) := by
          apply div_nonneg _ hlogNpos.le
          exact mul_nonneg hcoeff_nonneg (by linarith)
        have hXleY : K * B / Real.log (N : ℝ) ≤ K * B * L / Real.log (N : ℝ) := by
          apply div_le_div_of_nonneg_right _ hlogNpos.le
          exact le_mul_of_one_le_right hcoeff_nonneg hLge1
        have hcoefL : (1 + 5 / 2 + (11 / 2 : ℝ)) ≤ 20 := by norm_num
        calc K * B / Real.log (N : ℝ) + ((5 / 2 : ℝ) * (K * B) / Real.log (N : ℝ)) +
              K * B * ((11 / 2 : ℝ) * L / Real.log (N : ℝ))
            = (1 + 5 / 2) * (K * B / Real.log (N : ℝ)) +
              (11 / 2) * (K * B * L / Real.log (N : ℝ)) := by ring
          _ ≤ (1 + 5 / 2) * (K * B * L / Real.log (N : ℝ)) +
              (11 / 2) * (K * B * L / Real.log (N : ℝ)) := by
              have h := mul_le_mul_of_nonneg_left hXleY (by norm_num : (0 : ℝ) ≤ 1 + 5 / 2)
              linarith
          _ = (1 + 5 / 2 + 11 / 2 : ℝ) * (K * B * L / Real.log (N : ℝ)) := by ring
          _ ≤ 20 * (K * B * L / Real.log (N : ℝ)) :=
              mul_le_mul_of_nonneg_right hcoefL hY
          _ = 20 * K * B * L / Real.log (N : ℝ) := by ring



set_option maxHeartbeats 8000000 in
theorem gs_renorm_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ (h : ℕ → ℂ), IsCompletelyMultiplicative h →
        (∀ n : ℕ, 1 ≤ n → ‖h n‖ ≤ 1) →
        ∀ (N : ℕ) (α : ℝ) (B : ℝ),
          10 ^ 12 ≤ N →
          |α| ≤ Real.sqrt (N : ℝ) →
          |α| ≤ Real.log (N : ℝ) →
          Real.log (1 + |α|) ≤ Real.log (N : ℝ) / 4 →
          1 ≤ B → SCM h N ≤ B →
          ‖Tsum h α N - (N : ℂ) ^ rExp α / (1 + rExp α) * Tsum h 0 N‖
            ≤ C * (N : ℝ) / Real.log (N : ℝ) * B * (1 + Real.log (1 + |α|)) := by
  obtain ⟨Kraw, hKrawpos, hHRraw⟩ := hr_bound
  let K : ℝ := max Kraw 1
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hKge1 : 1 ≤ K := le_max_right _ _
  have hKgeKraw : Kraw ≤ K := le_max_left _ _
  have hHR : ∀ (h : ℕ → ℂ), IsCompletelyMultiplicative h →
      (∀ n : ℕ, 1 ≤ n → ‖h n‖ ≤ 1) →
      ∀ N : ℕ, 2 ≤ N → ACM h N ≤ K * (N : ℝ) / Real.log (N : ℝ) * SCM h N := by
    intro h hcm h1 N hN2
    have hh := hHRraw h hcm h1 N hN2
    have hSCMnn : 0 ≤ SCM h N := le_trans zero_le_one (SCM_ge_one hcm (by omega : 1 ≤ N))
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hlogpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hnonneg : 0 ≤ (N : ℝ) / Real.log (N : ℝ) * SCM h N := by positivity
    have hR1 : Kraw * (N : ℝ) / Real.log (N : ℝ) * SCM h N
        = Kraw * ((N : ℝ) / Real.log (N : ℝ) * SCM h N) := by ring
    have hR2 : K * (N : ℝ) / Real.log (N : ℝ) * SCM h N
        = K * ((N : ℝ) / Real.log (N : ℝ) * SCM h N) := by ring
    calc ACM h N ≤ Kraw * (N : ℝ) / Real.log (N : ℝ) * SCM h N := hh
      _ = Kraw * ((N : ℝ) / Real.log (N : ℝ) * SCM h N) := hR1
      _ ≤ K * ((N : ℝ) / Real.log (N : ℝ) * SCM h N) :=
          mul_le_mul_of_nonneg_right hKgeKraw hnonneg
      _ = K * (N : ℝ) / Real.log (N : ℝ) * SCM h N := hR2.symm
  let Cgs : ℝ := 1000 * (K + 1) * (K + 1)
  have hCgspos : 0 < Cgs := by positivity
  refine ⟨Cgs, hCgspos, ?_⟩
  intro h hcm h1 N α B hNge hsqrt hlog_alpha ha hB1 hSCM
  let a : ℝ := |α|
  let D : ℕ := ⌊(N : ℝ) / (1 + a)⌋₊
  let r : ℂ := rExp α
  let L : ℝ := 1 + Real.log (1 + a)
  let Z : ℝ := K * B * ((N : ℝ) / Real.log (N : ℝ))
  have ha_nonneg : 0 ≤ a := abs_nonneg α
  have hLge1 : 1 ≤ L := by
    unfold L
    have : 0 ≤ Real.log (1 + a) := Real.log_nonneg (by linarith)
    linarith
  have hcut := cutoff_bounds (N := N) (α := α) hNge hsqrt hlog_alpha (by simpa [a] using ha)
  obtain ⟨hlogNge20, hlogNpos, hDpos, hDge0, hDleN0, hNDle0, hlogDge0, ha_div⟩ := hcut
  have hDpos : 0 < (D : ℝ) := by simpa [D, a] using hDpos
  have hDge : 65536 ≤ D := by simpa [D, a] using hDge0
  have hDleN : D ≤ N := by simpa [D, a] using hDleN0
  have hNDle : (N : ℝ) / (D : ℝ) ≤ 2 * (1 + a) := by simpa [D, a] using hNDle0
  have hlogDge : (2 / 5 : ℝ) * Real.log (N : ℝ) ≤ Real.log (D : ℝ) := by
    have h := hlogDge0
    have hEqD : (D : ℝ) = ⌊(N : ℝ) / (1 + |α|)⌋₊ := by simp [D, a]
    have hEq2 : (2 * Real.log (N : ℝ)) / 5 = (2 / 5 : ℝ) * Real.log (N : ℝ) := by ring
    simpa [hEqD, hEq2] using h
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hDposN : 0 < D := by exact_mod_cast hDpos
  have hDlogpos : 0 < Real.log (D : ℝ) := by linarith [hlogDge, hlogNpos]
  have hBnonneg : 0 ≤ B := by linarith
  have hKnonneg : 0 ≤ K := le_of_lt hKpos
  have hNne : (N : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hNpos)
  have hDne : (D : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hDpos)
  have hr : r.re = 0 := by simp [r, rExp]
  have hdenre : (1 + r).re = 1 := by simp [r, rExp]
  have hden : (1 + r) ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp [hdenre] at this
  have hden_norm_one : 1 ≤ ‖(1 + r : ℂ)‖ := by
    have hre_le : (1 + r).re ≤ ‖(1 + r : ℂ)‖ := by
      rw [Complex.norm_eq_abs]
      calc (1 + r).re ≤ |(1 + r).re| := le_abs_self _
        _ ≤ Complex.abs (1 + r) := Complex.abs_re_le_abs _
    simpa [hdenre] using hre_le
  have hZnonneg : 0 ≤ Z := by
    unfold Z
    have : 0 ≤ (N : ℝ) / Real.log (N : ℝ) := by positivity
    exact mul_nonneg (mul_nonneg hKnonneg hBnonneg) this
  have hZge : (N : ℝ) / Real.log (N : ℝ) ≤ Z := by
    unfold Z
    have hKB : (1 : ℝ) ≤ K * B := by nlinarith
    have hNl : 0 ≤ (N : ℝ) / Real.log (N : ℝ) := by positivity
    nlinarith
  have hA_bound : ∀ m : ℕ, 2 ≤ m → m ≤ N →
      ACM h m ≤ K * (m : ℝ) / Real.log (m : ℝ) * B := by
    intro m hm2 hmN
    have hlogpos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hSm := SCM_mono (h := h) hmN
    have h1' : K * (m : ℝ) / Real.log (m : ℝ) * SCM h m ≤
        K * (m : ℝ) / Real.log (m : ℝ) * B := by
      apply mul_le_mul_of_nonneg_left (le_trans hSm hSCM)
      positivity
    exact le_trans (hHR h hcm h1 m hm2) h1'
  have hACM_D : ACM h D ≤ K * (D : ℝ) / Real.log (D : ℝ) * B :=
    hA_bound D (by omega) hDleN
  have hACM_N : ACM h N ≤ K * (N : ℝ) / Real.log (N : ℝ) * B :=
    hA_bound N (by omega) le_rfl
  have hACMD_tight : ACM h D ≤
      K * B * ((5 / 2 : ℝ) * (N : ℝ) / ((1 + a) * Real.log (N : ℝ))) := by
    have hDdiv : (D : ℝ) / Real.log (D : ℝ) ≤
        (5 / 2 : ℝ) * (N : ℝ) / ((1 + a) * Real.log (N : ℝ)) := by
      have h1 : (D : ℝ) / Real.log (D : ℝ) ≤
          ((N : ℝ) / (1 + a)) / Real.log (D : ℝ) :=
        div_le_div_of_nonneg_right (Nat.floor_le (by positivity : (0 : ℝ) ≤ (N : ℝ) / (1 + a)))
          hDlogpos.le
      have h2 : ((N : ℝ) / (1 + a)) / Real.log (D : ℝ) ≤
          ((N : ℝ) / (1 + a)) / ((2 / 5 : ℝ) * Real.log (N : ℝ)) := by
        apply div_le_div_of_nonneg_left
        · positivity
        · positivity
        · exact hlogDge
      have h3 : ((N : ℝ) / (1 + a)) / ((2 / 5 : ℝ) * Real.log (N : ℝ))
          = (5 / 2 : ℝ) * (N : ℝ) / ((1 + a) * Real.log (N : ℝ)) := by
        field_simp [ne_of_gt (by positivity : (0 : ℝ) < 1 + a), ne_of_gt hlogNpos]
        ring
      exact le_trans (le_trans h1 h2) (le_of_eq h3)
    calc ACM h D ≤ K * (D : ℝ) / Real.log (D : ℝ) * B := hACM_D
      _ = K * B * ((D : ℝ) / Real.log (D : ℝ)) := by ring
      _ ≤ K * B * ((5 / 2 : ℝ) * (N : ℝ) / ((1 + a) * Real.log (N : ℝ))) :=
          mul_le_mul_of_nonneg_left hDdiv (mul_nonneg hKnonneg hBnonneg)
  have hlogND_le : Real.log ((N : ℝ) / (D : ℝ)) ≤ L := by
    have hpos : 0 < (N : ℝ) / (D : ℝ) := by positivity
    have h1 := Real.log_le_log hpos hNDle
    have hlog2le1 : Real.log 2 ≤ 1 := by
      have hlt := Real.log_two_lt_d9
      norm_num at hlt
      linarith
    have h2 : Real.log (2 * (1 + a)) = Real.log 2 + Real.log (1 + a) := by
      rw [Real.log_mul (by norm_num) (by positivity)]
    have h3 : Real.log 2 + Real.log (1 + a) ≤ L := by
      unfold L
      linarith
    calc Real.log ((N : ℝ) / (D : ℝ)) ≤ Real.log (2 * (1 + a)) := h1
      _ = Real.log 2 + Real.log (1 + a) := h2
      _ ≤ L := h3
  -- D-part log sum
  have hlogDsum :
      ∑ d ∈ Finset.Icc 1 D, aCM h d * Real.log ((D : ℝ) / (d : ℝ))
        ≤ Real.log 2 + 5 * K * B * ((D : ℝ) / Real.log (D : ℝ)) := by
    rw [sum_log_div_eq (fun n => aCM h n) D (by omega : 1 ≤ D)]
    have hDsplit : Finset.Icc 1 (D - 1) = insert 1 (Finset.Icc 2 (D - 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hDsplit, Finset.sum_insert (by simp)]
    have hterm1 : (∑ n ∈ Finset.Icc 1 1, aCM h n) *
        (Real.log (((1 + 1 : ℕ) : ℝ)) - Real.log ((1 : ℕ) : ℝ)) = Real.log 2 := by
      rw [Finset.Icc_self, Finset.sum_singleton, aCM_one hcm]
      norm_num [Real.log_one]
    rw [hterm1]
    have hrest : ∑ m ∈ Finset.Icc 2 (D - 1),
          (∑ n ∈ Finset.Icc 1 m, aCM h n) *
            (Real.log (((m + 1 : ℕ) : ℝ)) - Real.log (m : ℝ))
        ≤ 5 * K * B * ((D : ℝ) / Real.log (D : ℝ)) := by
      have hterm : ∀ m ∈ Finset.Icc 2 (D - 1),
          (∑ n ∈ Finset.Icc 1 m, aCM h n) *
            (Real.log (((m + 1 : ℕ) : ℝ)) - Real.log (m : ℝ))
          ≤ K * B * ((1 : ℝ) / Real.log (m : ℝ)) := by
        intro m hm
        obtain ⟨hm2, hmD1⟩ := Finset.mem_Icc.mp hm
        have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        have hmlogpos : 0 < Real.log (m : ℝ) :=
          Real.log_pos (by exact_mod_cast (by omega : 1 < m))
        have hmN : m ≤ N := by omega
        have hAc := hA_bound m hm2 hmN
        have hlogdiff : Real.log (((m + 1 : ℕ) : ℝ)) - Real.log (m : ℝ) ≤ 1 / (m : ℝ) := by
          rw [← Real.log_div (by positivity) (ne_of_gt hmpos)]
          have harg : (((m + 1 : ℕ) : ℝ) / (m : ℝ)) = 1 + 1 / (m : ℝ) := by
            push_cast
            field_simp [ne_of_gt hmpos]
          rw [harg]
          have hle := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / (m : ℝ) by positivity)
          have hsimpl : 1 + 1 / (m : ℝ) - 1 = 1 / (m : ℝ) := by ring
          linarith
        have hlogdiff_nonneg : 0 ≤ Real.log (((m + 1 : ℕ) : ℝ)) - Real.log (m : ℝ) := by
          apply sub_nonneg.mpr
          apply Real.log_le_log hmpos
          exact_mod_cast Nat.le_succ m
        have hrhs_nonneg : 0 ≤ K * (m : ℝ) / Real.log (m : ℝ) * B := by
          have : 0 ≤ (m : ℝ) / Real.log (m : ℝ) := by positivity
          positivity
        have h1 := mul_le_mul hAc hlogdiff hlogdiff_nonneg hrhs_nonneg
        have h2 : (K * (m : ℝ) / Real.log (m : ℝ) * B) * (1 / (m : ℝ))
            = K * B * (1 / Real.log (m : ℝ)) := by
          field_simp [ne_of_gt hmpos, ne_of_gt hmlogpos]
          ring
        exact le_trans h1 (le_of_eq h2)
      calc ∑ m ∈ Finset.Icc 2 (D - 1),
            (∑ n ∈ Finset.Icc 1 m, aCM h n) *
              (Real.log (((m + 1 : ℕ) : ℝ)) - Real.log (m : ℝ))
          ≤ ∑ m ∈ Finset.Icc 2 (D - 1), K * B * ((1 : ℝ) / Real.log (m : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = K * B * ∑ m ∈ Finset.Icc 2 (D - 1), (1 : ℝ) / Real.log (m : ℝ) := by
            rw [Finset.mul_sum]
        _ ≤ K * B * (5 * (D : ℝ) / Real.log (D : ℝ)) := by
            apply mul_le_mul_of_nonneg_left (sum_inv_log_le hDge)
            exact mul_nonneg hKnonneg hBnonneg
        _ = 5 * K * B * ((D : ℝ) / Real.log (D : ℝ)) := by ring
    linarith
  -- P0 and combined sum bounds
  let P0 : ℝ := K * B * ((5 / 2 : ℝ) * (N : ℝ) / ((1 + a) * Real.log (N : ℝ)))
  have hP0eqZ : P0 = (5 / 2 : ℝ) * Z / (1 + a) := by
    unfold P0 Z
    field_simp [ne_of_gt (by positivity : (0 : ℝ) < 1 + a)]
    ring
  have hP0_nonneg : 0 ≤ P0 := by
    rw [hP0eqZ]
    have hden : 0 < 1 + a := by linarith
    positivity
  have hsum_logN_tight :
      ∑ d ∈ Finset.Icc 1 D, aCM h d * Real.log ((N : ℝ) / (d : ℝ))
        ≤ L * P0 + Real.log 2 + 5 * P0 := by
    have hcopy : ∑ d ∈ Finset.Icc 1 D, aCM h d * Real.log ((N : ℝ) / (d : ℝ))
        = Real.log ((N : ℝ) / (D : ℝ)) * ACM h D
          + ∑ d ∈ Finset.Icc 1 D, aCM h d * Real.log ((D : ℝ) / (d : ℝ)) := by
      rw [ACM]
      calc ∑ d ∈ Finset.Icc 1 D, aCM h d * Real.log ((N : ℝ) / (d : ℝ))
          = ∑ d ∈ Finset.Icc 1 D,
              (aCM h d * Real.log ((N : ℝ) / (D : ℝ)) +
                aCM h d * Real.log ((D : ℝ) / (d : ℝ))) := by
            refine Finset.sum_congr rfl fun d hd => ?_
            have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
            have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
            have hlogeq : Real.log ((N : ℝ) / (d : ℝ))
                = Real.log ((N : ℝ) / (D : ℝ)) + Real.log ((D : ℝ) / (d : ℝ)) := by
              rw [Real.log_div (ne_of_gt hNpos) (ne_of_gt hdpos),
                Real.log_div (ne_of_gt hNpos) (ne_of_gt hDpos),
                Real.log_div (ne_of_gt hDpos) (ne_of_gt hdpos)]
              ring
            rw [hlogeq]; ring
        _ = (∑ d ∈ Finset.Icc 1 D, aCM h d * Real.log ((N : ℝ) / (D : ℝ)))
              + ∑ d ∈ Finset.Icc 1 D, aCM h d * Real.log ((D : ℝ) / (d : ℝ)) :=
            Finset.sum_add_distrib
        _ = Real.log ((N : ℝ) / (D : ℝ)) * (∑ d ∈ Finset.Icc 1 D, aCM h d)
              + ∑ d ∈ Finset.Icc 1 D, aCM h d * Real.log ((D : ℝ) / (d : ℝ)) := by
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ => ?_
            ring
    rw [hcopy]
    have h1 : Real.log ((N : ℝ) / (D : ℝ)) * ACM h D ≤ L * P0 := by
      have hACDnn : 0 ≤ ACM h D := Finset.sum_nonneg fun n _ => aCM_nonneg h n
      have hmul := mul_le_mul hlogND_le hACMD_tight hACDnn
        (le_trans (by positivity : (0 : ℝ) ≤ L) (by linarith))
      exact hmul
    have h2 : ∑ d ∈ Finset.Icc 1 D, aCM h d * Real.log ((D : ℝ) / (d : ℝ))
        ≤ Real.log 2 + 5 * P0 := by
      have hDdiv' : (D : ℝ) / Real.log (D : ℝ) ≤
          (5 / 2 : ℝ) * (N : ℝ) / ((1 + a) * Real.log (N : ℝ)) := by
        have h1 : (D : ℝ) / Real.log (D : ℝ) ≤
            ((N : ℝ) / (1 + a)) / Real.log (D : ℝ) :=
          div_le_div_of_nonneg_right (Nat.floor_le (by positivity : (0 : ℝ) ≤ (N : ℝ) / (1 + a)))
            hDlogpos.le
        have h2 : ((N : ℝ) / (1 + a)) / Real.log (D : ℝ) ≤
            ((N : ℝ) / (1 + a)) / ((2 / 5 : ℝ) * Real.log (N : ℝ)) := by
          apply div_le_div_of_nonneg_left
          · positivity
          · positivity
          · exact hlogDge
        have h3 : ((N : ℝ) / (1 + a)) / ((2 / 5 : ℝ) * Real.log (N : ℝ))
            = (5 / 2 : ℝ) * (N : ℝ) / ((1 + a) * Real.log (N : ℝ)) := by
          field_simp [ne_of_gt (by positivity : (0 : ℝ) < 1 + a), ne_of_gt hlogNpos]
          ring
        exact le_trans (le_trans h1 h2) (le_of_eq h3)
      have hm := mul_le_mul_of_nonneg_left hDdiv' (show 0 ≤ 5 * K * B by positivity)
      have hP0eq : P0 = K * B * ((5 / 2 : ℝ) * (N : ℝ) / ((1 + a) * Real.log (N : ℝ))) := rfl
      have hm' : 5 * K * B * ((D : ℝ) / Real.log (D : ℝ)) ≤ 5 * P0 := by
        calc 5 * K * B * ((D : ℝ) / Real.log (D : ℝ))
            ≤ 5 * K * B * ((5 / 2 : ℝ) * (N : ℝ) / ((1 + a) * Real.log (N : ℝ))) := hm
          _ = 5 * P0 := by rw [hP0eq]; ring
      linarith
    linarith
  -- a * P0 bound
  have haP0 : a * P0 ≤ (5 / 2 : ℝ) * Z := by
    rw [hP0eqZ, mul_comm a, div_mul_eq_mul_div]
    have hden : 0 < 1 + a := by linarith
    rw [div_le_iff₀ hden]
    have hX : 0 ≤ (5 / 2 : ℝ) * Z := by positivity
    nlinarith
  have hSumLogA : a * (∑ d ∈ Finset.Icc 1 D, aCM h d * Real.log ((N : ℝ) / (d : ℝ)))
      ≤ 20 * Z * L := by
    have hmul := mul_le_mul_of_nonneg_left hsum_logN_tight ha_nonneg
    have hrhs : a * (L * P0 + Real.log 2 + 5 * P0)
        = L * (a * P0) + a * Real.log 2 + 5 * (a * P0) := by ring
    have hlog2le1 : Real.log 2 ≤ 1 := by
      have hlt := Real.log_two_lt_d9
      norm_num at hlt
      linarith
    have ha_le_2Z : a ≤ 2 * Z := by
      calc a ≤ 2 * ((N : ℝ) / Real.log (N : ℝ)) := ha_div
        _ ≤ 2 * Z := by nlinarith [hZge]
    have halog2 : a * Real.log 2 ≤ 2 * Z := by
      calc a * Real.log 2 ≤ a * 1 := mul_le_mul_of_nonneg_left hlog2le1 ha_nonneg
        _ = a := mul_one a
        _ ≤ 2 * Z := ha_le_2Z
    have h1 : L * (a * P0) ≤ L * ((5 / 2 : ℝ) * Z) :=
      mul_le_mul_of_nonneg_left haP0 (by linarith)
    have h3 : 5 * (a * P0) ≤ 5 * ((5 / 2 : ℝ) * Z) :=
      mul_le_mul_of_nonneg_left haP0 (by norm_num)
    calc a * (∑ d ∈ Finset.Icc 1 D, aCM h d * Real.log ((N : ℝ) / (d : ℝ)))
        ≤ a * (L * P0 + Real.log 2 + 5 * P0) := hmul
      _ = L * (a * P0) + a * Real.log 2 + 5 * (a * P0) := hrhs
      _ ≤ L * ((5 / 2 : ℝ) * Z) + 2 * Z + 5 * ((5 / 2 : ℝ) * Z) := by linarith
      _ ≤ 20 * Z * L := by
          have hZL : Z ≤ Z * L := le_mul_of_one_le_right hZnonneg hLge1
          have hrew : L * ((5 / 2 : ℝ) * Z) + 2 * Z + 5 * ((5 / 2 : ℝ) * Z)
              = (5 / 2 : ℝ) * (Z * L) + (29 / 2 : ℝ) * Z := by ring
          rw [hrew]
          have h1 : (29 / 2 : ℝ) * Z ≤ (29 / 2 : ℝ) * (Z * L) :=
            mul_le_mul_of_nonneg_left hZL (by norm_num)
          have h2 : (0 : ℝ) ≤ Z * L := le_trans hZnonneg hZL
          linarith
  have hCMDa : (4 + a) * ACM h D ≤ 10 * Z * L := by
    have hratio : (4 + a) / (1 + a) ≤ 4 := by
      have hden : 0 < 1 + a := by linarith
      rw [div_le_iff₀ hden]
      linarith
    calc (4 + a) * ACM h D
        ≤ (4 + a) * P0 := by
          simpa [P0] using mul_le_mul_of_nonneg_left hACMD_tight (by positivity : 0 ≤ 4 + a)
      _ = ((4 + a) / (1 + a)) * ((5 / 2 : ℝ) * Z) := by
          rw [hP0eqZ]
          have hden : 0 < 1 + a := by linarith
          field_simp [ne_of_gt hden]
          ring
      _ ≤ 4 * ((5 / 2 : ℝ) * Z) := by
          apply mul_le_mul_of_nonneg_right hratio
          positivity
      _ = 10 * Z := by ring
      _ ≤ 10 * Z * L := by
          have hZ1 : Z ≤ Z * L := le_mul_of_one_le_right hZnonneg hLge1
          linarith
  -- E1 bound and D error
  have hE1_bound :
      ∑ d ∈ Finset.Icc 1 D, aCM h d * (4 + a * (1 + Real.log ((N : ℝ) / (d : ℝ))))
        ≤ 30 * Z * L := by
    have halg : ∑ d ∈ Finset.Icc 1 D,
          aCM h d * (4 + a * (1 + Real.log ((N : ℝ) / (d : ℝ))))
        = (4 + a) * ACM h D
          + a * ∑ d ∈ Finset.Icc 1 D, aCM h d * Real.log ((N : ℝ) / (d : ℝ)) := by
      rw [ACM]
      calc ∑ d ∈ Finset.Icc 1 D,
            aCM h d * (4 + a * (1 + Real.log ((N : ℝ) / (d : ℝ))))
          = ∑ d ∈ Finset.Icc 1 D,
              ((4 + a) * aCM h d + a * (aCM h d * Real.log ((N : ℝ) / (d : ℝ)))) := by
            refine Finset.sum_congr rfl fun d _ => ?_
            ring
        _ = (4 + a) * ∑ d ∈ Finset.Icc 1 D, aCM h d
              + a * ∑ d ∈ Finset.Icc 1 D, aCM h d * Real.log ((N : ℝ) / (d : ℝ)) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    rw [halg]
    calc (4 + a) * ACM h D
          + a * ∑ d ∈ Finset.Icc 1 D, aCM h d * Real.log ((N : ℝ) / (d : ℝ))
        ≤ 10 * Z * L + 20 * Z * L := add_le_add hCMDa hSumLogA
      _ = 30 * Z * L := by ring
  have hD_error :
      ‖(∑ d ∈ Finset.Icc 1 D, gCM h d * (d : ℂ) ^ r * Msum α ((N : ℝ) / (d : ℝ)))
        - (N : ℂ) ^ (1 + r) / (1 + r) *
            ∑ d ∈ Finset.Icc 1 D, gCM h d / (d : ℂ)‖ ≤ 30 * Z * L := by
    have hterm_main : ∀ d ∈ Finset.Icc 1 D,
        (N : ℂ) ^ (1 + r) / (1 + r) * (gCM h d / (d : ℂ))
          = gCM h d * (d : ℂ) ^ r *
              ((((N : ℝ) / (d : ℝ) : ℝ) : ℂ) ^ (1 + r) / (1 + r)) := by
      intro d hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hN1 : 1 ≤ N := by omega
      have hhelp := cpow_mul_div_one_add (N := N) (d := d) hN1 hd1 r
      calc (N : ℂ) ^ (1 + r) / (1 + r) * (gCM h d / (d : ℂ))
          = gCM h d * ((N : ℂ) ^ (1 + r) / (d : ℂ)) / (1 + r) := by
            have hdposR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
            have hdne' : (d : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hdposR)
            field_simp [hden, hdne']
            ring
        _ = gCM h d * ((d : ℂ) ^ r * ((((N : ℝ) / (d : ℝ) : ℝ) : ℂ) ^ (1 + r))) / (1 + r) := by
            rw [← hhelp]
        _ = gCM h d * (d : ℂ) ^ r *
              ((((N : ℝ) / (d : ℝ) : ℝ) : ℂ) ^ (1 + r) / (1 + r)) := by
            field_simp [hden]
            ring
    have hEq :
        (∑ d ∈ Finset.Icc 1 D, gCM h d * (d : ℂ) ^ r * Msum α ((N : ℝ) / (d : ℝ)))
          - (N : ℂ) ^ (1 + r) / (1 + r) *
              ∑ d ∈ Finset.Icc 1 D, gCM h d / (d : ℂ)
        = ∑ d ∈ Finset.Icc 1 D, gCM h d * (d : ℂ) ^ r *
            (Msum α ((N : ℝ) / (d : ℝ)) -
              ((((N : ℝ) / (d : ℝ) : ℝ) : ℂ) ^ (1 + r) / (1 + r))) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [hterm_main d hd]
      ring
    rw [hEq]
    calc ‖∑ d ∈ Finset.Icc 1 D, gCM h d * (d : ℂ) ^ r *
          (Msum α ((N : ℝ) / (d : ℝ)) -
            ((((N : ℝ) / (d : ℝ) : ℝ) : ℂ) ^ (1 + r) / (1 + r)))‖
        ≤ ∑ d ∈ Finset.Icc 1 D, ‖gCM h d * (d : ℂ) ^ r *
            (Msum α ((N : ℝ) / (d : ℝ)) -
              ((((N : ℝ) / (d : ℝ) : ℝ) : ℂ) ^ (1 + r) / (1 + r)))‖ := norm_sum_le _ _
      _ ≤ ∑ d ∈ Finset.Icc 1 D, aCM h d * (4 + a * (1 + Real.log ((N : ℝ) / (d : ℝ)))) := by
          apply Finset.sum_le_sum
          intro d hd
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
          have hdD : d ≤ D := (Finset.mem_Icc.mp hd).2
          have hdN : d ≤ N := by omega
          have hdposR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
          have hz1 : (1 : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
            rw [le_div_iff₀ hdposR]
            simpa using (show (d : ℝ) ≤ (N : ℝ) by exact_mod_cast hdN)
          have hosc := osc_sum_real ((N : ℝ) / (d : ℝ)) hz1 α
          have hosc' : ‖Msum α ((N : ℝ) / (d : ℝ)) -
                ((((N : ℝ) / (d : ℝ) : ℝ) : ℂ) ^ (1 + r) / (1 + r))‖
              ≤ 4 + a * (1 + Real.log ((N : ℝ) / (d : ℝ))) := by
            simpa [Msum, r, rExp] using hosc
          calc ‖gCM h d * (d : ℂ) ^ r *
                (Msum α ((N : ℝ) / (d : ℝ)) -
                  ((((N : ℝ) / (d : ℝ) : ℝ) : ℂ) ^ (1 + r) / (1 + r)))‖
              = aCM h d * ‖Msum α ((N : ℝ) / (d : ℝ)) -
                  ((((N : ℝ) / (d : ℝ) : ℝ) : ℂ) ^ (1 + r) / (1 + r))‖ := by
                rw [norm_mul, norm_mul, norm_natCast_rExp hd1 α, aCM]
                ring
            _ ≤ aCM h d * (4 + a * (1 + Real.log ((N : ℝ) / (d : ℝ)))) := by
                apply mul_le_mul_of_nonneg_left hosc' (aCM_nonneg h d)
      _ ≤ 30 * Z * L := hE1_bound
  -- tail bound
  have htail := tail_sum_aCM_div_le (h := h) (N := N) (D := D) (a := a) (B := B) (K := K)
    (by omega : 2 ≤ D) hDleN hNpos hlogNpos hDlogpos hlogDge hKpos hB1 ha_nonneg hlogND_le hA_bound
  have htail' : ∑ d ∈ Finset.Ioc D N, aCM h d / (d : ℝ) ≤ 20 * K * B * L / Real.log (N : ℝ) := by
    simpa [L] using htail
  have hTailN : (N : ℝ) * (∑ d ∈ Finset.Ioc D N, aCM h d / (d : ℝ)) ≤ 20 * Z * L := by
    have htailnn : 0 ≤ ∑ d ∈ Finset.Ioc D N, aCM h d / (d : ℝ) := by
      apply Finset.sum_nonneg
      intro d hd
      have hd1 : 1 ≤ d := by
        have := (Finset.mem_Ioc.mp hd).1
        omega
      have hdposR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      exact div_nonneg (aCM_nonneg h d) hdposR.le
    calc (N : ℝ) * (∑ d ∈ Finset.Ioc D N, aCM h d / (d : ℝ))
        ≤ (N : ℝ) * (20 * K * B * L / Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_left htail' hNpos.le
      _ = 20 * Z * L := by unfold Z; field_simp [ne_of_gt hlogNpos]; ring
  have hTail_error :
      ‖(∑ d ∈ Finset.Ioc D N, gCM h d * (d : ℂ) ^ r * Msum α ((N : ℝ) / (d : ℝ)))
        - (N : ℂ) ^ (1 + r) / (1 + r) *
            ∑ d ∈ Finset.Ioc D N, gCM h d / (d : ℂ)‖ ≤ 40 * Z * L := by
    have hActual : ‖∑ d ∈ Finset.Ioc D N, gCM h d * (d : ℂ) ^ r * Msum α ((N : ℝ) / (d : ℝ))‖
        ≤ (N : ℝ) * (∑ d ∈ Finset.Ioc D N, aCM h d / (d : ℝ)) := by
      calc ‖∑ d ∈ Finset.Ioc D N, gCM h d * (d : ℂ) ^ r * Msum α ((N : ℝ) / (d : ℝ))‖
          ≤ ∑ d ∈ Finset.Ioc D N,
              ‖gCM h d * (d : ℂ) ^ r * Msum α ((N : ℝ) / (d : ℝ))‖ := norm_sum_le _ _
        _ ≤ ∑ d ∈ Finset.Ioc D N, aCM h d * ((N : ℝ) / (d : ℝ)) := by
            apply Finset.sum_le_sum
            intro d hd
            have hdD : D < d := (Finset.mem_Ioc.mp hd).1
            have hdN : d ≤ N := (Finset.mem_Ioc.mp hd).2
            have hd1 : 1 ≤ d := by omega
            have hdposR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
            have hz0 : (0 : ℝ) ≤ (N : ℝ) / (d : ℝ) := by positivity
            calc ‖gCM h d * (d : ℂ) ^ r * Msum α ((N : ℝ) / (d : ℝ))‖
                = aCM h d * ‖Msum α ((N : ℝ) / (d : ℝ))‖ := by
                  rw [norm_mul, norm_mul, norm_natCast_rExp hd1 α, aCM]; ring
              _ ≤ aCM h d * ((N : ℝ) / (d : ℝ)) := by
                  apply mul_le_mul_of_nonneg_left (norm_Msum_le α hz0) (aCM_nonneg h d)
        _ = (N : ℝ) * (∑ d ∈ Finset.Ioc D N, aCM h d / (d : ℝ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun d hd => ?_
            have hdD : D < d := (Finset.mem_Ioc.mp hd).1
            have hdposR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
            field_simp [ne_of_gt hdposR]
            ring
    have hMain : ‖(N : ℂ) ^ (1 + r) / (1 + r) *
          ∑ d ∈ Finset.Ioc D N, gCM h d / (d : ℂ)‖
        ≤ (N : ℝ) * (∑ d ∈ Finset.Ioc D N, aCM h d / (d : ℝ)) := by
      have hsumNorm : ‖∑ d ∈ Finset.Ioc D N, gCM h d / (d : ℂ)‖
          ≤ ∑ d ∈ Finset.Ioc D N, aCM h d / (d : ℝ) := by
        calc ‖∑ d ∈ Finset.Ioc D N, gCM h d / (d : ℂ)‖
            ≤ ∑ d ∈ Finset.Ioc D N, ‖gCM h d / (d : ℂ)‖ := norm_sum_le _ _
          _ = ∑ d ∈ Finset.Ioc D N, aCM h d / (d : ℝ) := by
              refine Finset.sum_congr rfl fun d hd => ?_
              have hdD : D < d := (Finset.mem_Ioc.mp hd).1
              have hdposR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
              rw [norm_div, aCM]
              congr 1
              exact Complex.norm_natCast _
      have hscale : ‖(N : ℂ) ^ (1 + r) / (1 + r)‖ ≤ (N : ℝ) := by
        rw [norm_div]
        have hNpow : ‖(N : ℂ) ^ (1 + r)‖ = (N : ℝ) := by
          have h := norm_cpow_nat N (by omega : 1 ≤ N) (1 + r)
          rw [h, hdenre]
          simp
        rw [hNpow]
        exact div_le_self (le_of_lt hNpos) hden_norm_one
      calc ‖(N : ℂ) ^ (1 + r) / (1 + r) * ∑ d ∈ Finset.Ioc D N, gCM h d / (d : ℂ)‖
          = ‖(N : ℂ) ^ (1 + r) / (1 + r)‖ *
              ‖∑ d ∈ Finset.Ioc D N, gCM h d / (d : ℂ)‖ := norm_mul _ _
        _ ≤ (N : ℝ) * (∑ d ∈ Finset.Ioc D N, aCM h d / (d : ℝ)) :=
            mul_le_mul hscale hsumNorm (norm_nonneg _) hNpos.le
    calc ‖(∑ d ∈ Finset.Ioc D N, gCM h d * (d : ℂ) ^ r * Msum α ((N : ℝ) / (d : ℝ)))
          - (N : ℂ) ^ (1 + r) / (1 + r) * ∑ d ∈ Finset.Ioc D N, gCM h d / (d : ℂ)‖
        ≤ ‖∑ d ∈ Finset.Ioc D N, gCM h d * (d : ℂ) ^ r * Msum α ((N : ℝ) / (d : ℝ))‖
          + ‖(N : ℂ) ^ (1 + r) / (1 + r) * ∑ d ∈ Finset.Ioc D N, gCM h d / (d : ℂ)‖ :=
          norm_sub_le _ _
      _ ≤ 2 * ((N : ℝ) * (∑ d ∈ Finset.Ioc D N, aCM h d / (d : ℝ))) := by linarith
      _ ≤ 2 * (20 * Z * L) := mul_le_mul_of_nonneg_left hTailN (by norm_num)
      _ = 40 * Z * L := by ring
  -- main scalar comparison
  have hmain_error :
      ‖(N : ℂ) ^ (1 + r) / (1 + r) * (∑ d ∈ Finset.Icc 1 N, gCM h d / (d : ℂ))
        - (N : ℂ) ^ r / (1 + r) * Tsum h 0 N‖ ≤ Z := by
    have hNpow : (N : ℂ) ^ (1 + r) = (N : ℂ) ^ r * (N : ℂ) := by
      rw [show (1 + r) = r + 1 by ring, Complex.cpow_add r 1 hNne, Complex.cpow_one]
    have heq : (N : ℂ) ^ (1 + r) / (1 + r) * (∑ d ∈ Finset.Icc 1 N, gCM h d / (d : ℂ))
        - (N : ℂ) ^ r / (1 + r) * Tsum h 0 N
        = (N : ℂ) ^ r / (1 + r) *
            ((N : ℂ) * (∑ d ∈ Finset.Icc 1 N, gCM h d / (d : ℂ)) - Tsum h 0 N) := by
      rw [hNpow]
      field_simp [hden]
      ring
    rw [heq]
    have hscal : ‖(N : ℂ) ^ r / (1 + r)‖ ≤ 1 := by
      rw [norm_div]
      have hrN : ‖(N : ℂ) ^ r‖ = 1 := by
        have h := norm_cpow_nat N (by omega : 1 ≤ N) r
        rw [h, hr]; simp
      rw [hrN]
      exact div_le_one_of_le₀ hden_norm_one (norm_nonneg _)
    have hX := N_mul_Gsum_sub_Tsum_zero_bound (h := h) hcm N
    have hXle : ‖(N : ℂ) * (∑ d ∈ Finset.Icc 1 N, gCM h d / (d : ℂ)) - Tsum h 0 N‖ ≤ Z := by
      have hle := le_trans hX hACM_N
      have hZeq : K * (N : ℝ) / Real.log (N : ℝ) * B = Z := by unfold Z; ring
      rwa [hZeq] at hle
    calc ‖(N : ℂ) ^ r / (1 + r) *
          ((N : ℂ) * (∑ d ∈ Finset.Icc 1 N, gCM h d / (d : ℂ)) - Tsum h 0 N)‖
        = ‖(N : ℂ) ^ r / (1 + r)‖ *
            ‖(N : ℂ) * (∑ d ∈ Finset.Icc 1 N, gCM h d / (d : ℂ)) - Tsum h 0 N‖ := norm_mul _ _
      _ ≤ 1 * Z := mul_le_mul hscal hXle (norm_nonneg _) (by norm_num)
      _ = Z := by ring
  -- split sums and assemble
  have hsplit : Finset.Icc 1 N = Finset.Icc 1 D ∪ Finset.Ioc D N := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 D) (Finset.Ioc D N) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Icc] at hx1
    simp only [Finset.mem_Ioc] at hx2
    omega
  have hTsplit : Tsum h α N =
      (∑ d ∈ Finset.Icc 1 D, gCM h d * (d : ℂ) ^ r * Msum α ((N : ℝ) / (d : ℝ)))
      + ∑ d ∈ Finset.Ioc D N, gCM h d * (d : ℂ) ^ r * Msum α ((N : ℝ) / (d : ℝ)) := by
    rw [Tsum_eq_sum_GCM hcm α N, hsplit, Finset.sum_union hdisj]
  have hMsplit :
      (N : ℂ) ^ (1 + r) / (1 + r) * (∑ d ∈ Finset.Icc 1 N, gCM h d / (d : ℂ))
        = (N : ℂ) ^ (1 + r) / (1 + r) * (∑ d ∈ Finset.Icc 1 D, gCM h d / (d : ℂ))
          + (N : ℂ) ^ (1 + r) / (1 + r) * (∑ d ∈ Finset.Ioc D N, gCM h d / (d : ℂ)) := by
    rw [hsplit, Finset.sum_union hdisj, mul_add]
  have hdecomp : Tsum h α N - (N : ℂ) ^ r / (1 + r) * Tsum h 0 N
      = ((∑ d ∈ Finset.Icc 1 D, gCM h d * (d : ℂ) ^ r * Msum α ((N : ℝ) / (d : ℝ)))
          - (N : ℂ) ^ (1 + r) / (1 + r) * (∑ d ∈ Finset.Icc 1 D, gCM h d / (d : ℂ)))
        + ((∑ d ∈ Finset.Ioc D N, gCM h d * (d : ℂ) ^ r * Msum α ((N : ℝ) / (d : ℝ)))
          - (N : ℂ) ^ (1 + r) / (1 + r) * (∑ d ∈ Finset.Ioc D N, gCM h d / (d : ℂ)))
        + ((N : ℂ) ^ (1 + r) / (1 + r) * (∑ d ∈ Finset.Icc 1 N, gCM h d / (d : ℂ))
          - (N : ℂ) ^ r / (1 + r) * Tsum h 0 N) := by
    rw [hTsplit, hMsplit]
    ring
  -- final norm estimate
  have hfinal_bound : ‖Tsum h α N - (N : ℂ) ^ r / (1 + r) * Tsum h 0 N‖ ≤ 71 * Z * L := by
    rw [hdecomp]
    have h1 := norm_add_le
      (((∑ d ∈ Finset.Icc 1 D, gCM h d * (d : ℂ) ^ r * Msum α ((N : ℝ) / (d : ℝ)))
          - (N : ℂ) ^ (1 + r) / (1 + r) * (∑ d ∈ Finset.Icc 1 D, gCM h d / (d : ℂ)))
        + ((∑ d ∈ Finset.Ioc D N, gCM h d * (d : ℂ) ^ r * Msum α ((N : ℝ) / (d : ℝ)))
          - (N : ℂ) ^ (1 + r) / (1 + r) * (∑ d ∈ Finset.Ioc D N, gCM h d / (d : ℂ))))
      ((N : ℂ) ^ (1 + r) / (1 + r) * (∑ d ∈ Finset.Icc 1 N, gCM h d / (d : ℂ))
          - (N : ℂ) ^ r / (1 + r) * Tsum h 0 N)
    have h2 := norm_add_le
      ((∑ d ∈ Finset.Icc 1 D, gCM h d * (d : ℂ) ^ r * Msum α ((N : ℝ) / (d : ℝ)))
          - (N : ℂ) ^ (1 + r) / (1 + r) * (∑ d ∈ Finset.Icc 1 D, gCM h d / (d : ℂ)))
      ((∑ d ∈ Finset.Ioc D N, gCM h d * (d : ℂ) ^ r * Msum α ((N : ℝ) / (d : ℝ)))
          - (N : ℂ) ^ (1 + r) / (1 + r) * (∑ d ∈ Finset.Ioc D N, gCM h d / (d : ℂ)))
    have h3 := hD_error
    have h4 := hTail_error
    have h5 := hmain_error
    have h6 : Z ≤ Z * L := le_mul_of_one_le_right hZnonneg hLge1
    have htri : ‖((∑ d ∈ Finset.Icc 1 D, gCM h d * (d : ℂ) ^ r * Msum α ((N : ℝ) / (d : ℝ)))
          - (N : ℂ) ^ (1 + r) / (1 + r) * (∑ d ∈ Finset.Icc 1 D, gCM h d / (d : ℂ)))
        + ((∑ d ∈ Finset.Ioc D N, gCM h d * (d : ℂ) ^ r * Msum α ((N : ℝ) / (d : ℝ)))
          - (N : ℂ) ^ (1 + r) / (1 + r) * (∑ d ∈ Finset.Ioc D N, gCM h d / (d : ℂ)))
        + ((N : ℂ) ^ (1 + r) / (1 + r) * (∑ d ∈ Finset.Icc 1 N, gCM h d / (d : ℂ))
          - (N : ℂ) ^ r / (1 + r) * Tsum h 0 N)‖ ≤ 30 * Z * L + 40 * Z * L + Z := by
      linarith [h1, h2, h3, h4, h5]
    calc ‖((∑ d ∈ Finset.Icc 1 D, gCM h d * (d : ℂ) ^ r * Msum α ((N : ℝ) / (d : ℝ)))
          - (N : ℂ) ^ (1 + r) / (1 + r) * (∑ d ∈ Finset.Icc 1 D, gCM h d / (d : ℂ)))
        + ((∑ d ∈ Finset.Ioc D N, gCM h d * (d : ℂ) ^ r * Msum α ((N : ℝ) / (d : ℝ)))
          - (N : ℂ) ^ (1 + r) / (1 + r) * (∑ d ∈ Finset.Ioc D N, gCM h d / (d : ℂ)))
        + ((N : ℂ) ^ (1 + r) / (1 + r) * (∑ d ∈ Finset.Icc 1 N, gCM h d / (d : ℂ))
          - (N : ℂ) ^ r / (1 + r) * Tsum h 0 N)‖
        ≤ 30 * Z * L + 40 * Z * L + Z := htri
      _ = 70 * (Z * L) + Z := by ring
      _ ≤ 71 * (Z * L) := by linarith [h6]
      _ = 71 * Z * L := by ring
  -- absorb constants
  have hCgs_bound : 71 * Z * L ≤ Cgs * (N : ℝ) / Real.log (N : ℝ) * B * L := by
    have h71K : 71 * K ≤ Cgs := by
      dsimp [Cgs]
      nlinarith [hKge1]
    have hNl : 0 ≤ (N : ℝ) / Real.log (N : ℝ) := by positivity
    have hBL : 0 ≤ B * L := mul_nonneg hBnonneg (by linarith)
    have hmul := mul_le_mul_of_nonneg_right h71K (mul_nonneg hNl hBL)
    have hZeq : Z = K * B * ((N : ℝ) / Real.log (N : ℝ)) := rfl
    calc 71 * Z * L = (71 * K) * ((N : ℝ) / Real.log (N : ℝ) * (B * L)) := by
          rw [hZeq]; ring
      _ ≤ Cgs * ((N : ℝ) / Real.log (N : ℝ) * (B * L)) := hmul
      _ = Cgs * (N : ℝ) / Real.log (N : ℝ) * B * L := by ring
  calc ‖Tsum h α N - (N : ℂ) ^ r / (1 + r) * Tsum h 0 N‖
      ≤ 71 * Z * L := hfinal_bound
    _ ≤ Cgs * (N : ℝ) / Real.log (N : ℝ) * B * L := hCgs_bound
    _ = Cgs * (N : ℝ) / Real.log (N : ℝ) * B * (1 + Real.log (1 + |α|)) := by
        simp [L, a]


noncomputable def twist (P Q : ℕ → ℝ) (I : Finset ℕ) (f : ℕ → ℂ) (t₁ : ℝ) (n : ℕ) : ℂ :=
  gSubset P Q I n * f n * (n : ℂ) ^ (-(t₁ : ℂ) * Complex.I)

lemma twist_isCompletelyMultiplicative (P Q : ℕ → ℝ) (I : Finset ℕ) (f : ℕ → ℂ)
    (t₁ : ℝ) (hcm : IsCompletelyMultiplicative f) :
    IsCompletelyMultiplicative (twist P Q I f t₁) := by
  constructor
  · simp [twist, gSubset_one, hcm.1, Complex.one_cpow]
  · intro m n hm hn
    have hpow := natCast_cpow_mul hm hn (-(t₁ : ℂ) * Complex.I)
    have hmul := gSubset_mul (P := P) (Q := Q) (I := I) (m := m) (n := n) hm hn
    simp only [twist]
    rw [hpow, hmul, hcm.2 m n hm hn]
    ring

lemma twist_norm_le_one (P Q : ℕ → ℝ) (I : Finset ℕ) (f : ℕ → ℂ) (t₁ : ℝ)
    (hf1 : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    ‖twist P Q I f t₁ n‖ ≤ 1 := by
  unfold twist
  rw [norm_mul, norm_mul]
  have hg : ‖gSubset P Q I n‖ ≤ 1 := gSubset_norm_le_one P Q I n
  have hf : ‖f n‖ ≤ 1 := hf1 n hn
  have hpow : ‖(n : ℂ) ^ (-(t₁ : ℂ) * Complex.I)‖ = 1 := by
    have hpos : 0 < n := by omega
    have h := Complex.norm_natCast_cpow_of_pos hpos (-(t₁ : ℂ) * Complex.I)
    rw [h]
    have hre : (-(t₁ : ℂ) * Complex.I).re = 0 := by
      simp [Complex.mul_re]
    rw [hre]
    simp
  rw [hpow]
  nlinarith [norm_nonneg (gSubset P Q I n), norm_nonneg (f n)]

lemma Tsum_twist_eq_floor (P Q : ℕ → ℝ) (I : Finset ℕ) (f : ℕ → ℂ) (t₁ t X : ℝ) :
    Tsum (twist P Q I f t₁) (t₁ - t) ⌊X⌋₊ = subsetSummatory P Q I f t X := by
  unfold Tsum subsetSummatory
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hnne : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hpow : (n : ℂ) ^ (-(t₁ : ℂ) * Complex.I) * (n : ℂ) ^ rExp (t₁ - t)
      = (n : ℂ) ^ (-(t : ℂ) * Complex.I) := by
    rw [rExp, ← Complex.cpow_add _ _ hnne]
    congr 1
    push_cast
    ring
  simp only [twist]
  calc gSubset P Q I n * f n * (n : ℂ) ^ (-(t₁ : ℂ) * Complex.I)
        * (n : ℂ) ^ rExp (t₁ - t)
      = gSubset P Q I n * f n *
          ((n : ℂ) ^ (-(t₁ : ℂ) * Complex.I) * (n : ℂ) ^ rExp (t₁ - t)) := by ring
    _ = gSubset P Q I n * f n * (n : ℂ) ^ (-(t : ℂ) * Complex.I) := by rw [hpow]
    _ = gSubset P Q I n * (f n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)) := by ring

lemma Tsum_twist_zero_floor (P Q : ℕ → ℝ) (I : Finset ℕ) (f : ℕ → ℂ) (t₁ X : ℝ) :
    Tsum (twist P Q I f t₁) 0 ⌊X⌋₊ = subsetSummatory P Q I f t₁ X := by
  unfold Tsum subsetSummatory
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hnne : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hr0 : rExp (0 : ℝ) = 0 := by simp [rExp]
  simp only [twist]
  rw [hr0, Complex.cpow_zero, mul_one]
  ring


lemma rpow_inv16_le_div8 {y : ℝ} (hy : 0 < y) (hlog : 100 ≤ Real.log y) :
    y ^ (1 / 16 : ℝ) ≤ y / 8 := by
  have hlog8 : Real.log 8 ≤ 7 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8 by norm_num)
    linarith
  have hcomp : Real.log y / 16 ≤ Real.log y - Real.log 8 := by
    linarith
  calc y ^ (1 / 16 : ℝ) = Real.exp (Real.log y * (1 / 16 : ℝ)) :=
        Real.rpow_def_of_pos hy _
    _ = Real.exp (Real.log y / 16) := by ring_nf
    _ ≤ Real.exp (Real.log y - Real.log 8) := Real.exp_le_exp.mpr hcomp
    _ = y / 8 := by
        rw [Real.exp_sub, Real.exp_log hy, Real.exp_log (by norm_num : (0 : ℝ) < 8)]

lemma exp_div_ge_six {H : ℝ} (hH : 38400 ≤ H) :
    6 * H ≤ Real.exp (H / 40) := by
  have h0 : 0 ≤ H / 40 := by linarith
  have h1 : 1 + (H / 40) / 2 ≤ Real.exp ((H / 40) / 2) := by
    simpa [add_comm] using Real.add_one_le_exp ((H / 40) / 2)
  have h2 : Real.exp (H / 40) = (Real.exp ((H / 40) / 2)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1; norm_num; ring
  have hpos : 0 ≤ Real.exp ((H / 40) / 2) := le_of_lt (Real.exp_pos _)
  have hsq : (1 + (H / 40) / 2) ^ 2 ≤ (Real.exp ((H / 40) / 2)) ^ 2 := by
    exact pow_le_pow_left₀ (by linarith) h1 2
  rw [h2]
  nlinarith

lemma norm_subsetSummatory_le_floor (P Q : ℕ → ℝ) (I : Finset ℕ) (f : ℕ → ℂ) (t X : ℝ)
    (hf1 : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) :
    ‖subsetSummatory P Q I f t X‖ ≤ (⌊X⌋₊ : ℝ) := by
  unfold subsetSummatory
  calc ‖∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
        gSubset P Q I n * (f n * (n : ℂ) ^ (-(t : ℂ) * Complex.I))‖
      ≤ ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
          ‖gSubset P Q I n * (f n * (n : ℂ) ^ (-(t : ℂ) * Complex.I))‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro n hn
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        rw [norm_mul]
        have hg : ‖gSubset P Q I n‖ ≤ 1 := gSubset_norm_le_one P Q I n
        have hft : ‖f n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ≤ 1 := by
          rw [norm_mul]
          have hpow : ‖(n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ = 1 := by
            have h := Complex.norm_natCast_cpow_of_pos (by omega : 0 < n) (-(t : ℂ) * Complex.I)
            rw [h]
            have hre : (-(t : ℂ) * Complex.I).re = 0 := by simp [Complex.mul_re]
            rw [hre]; simp
          rw [hpow, mul_one]
          exact hf1 n hn1
        nlinarith [norm_nonneg (gSubset P Q I n), norm_nonneg (f n * (n : ℂ) ^ (-(t : ℂ) * Complex.I))]
    _ = ((Finset.Icc 1 ⌊X⌋₊).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ = (⌊X⌋₊ : ℝ) := by
        rw [Nat.card_Icc]
        congr 1

lemma norm_cpow_floor_sub {X : ℝ} (hX1 : 1 ≤ X) (α : ℝ) :
    ‖((⌊X⌋₊ : ℕ) : ℂ) ^ rExp α - (X : ℂ) ^ rExp α‖
      ≤ |α| / (⌊X⌋₊ : ℝ) := by
  let N : ℕ := ⌊X⌋₊
  have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hX1)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hXpos : (0 : ℝ) < X := by linarith
  have hNX : (N : ℝ) ≤ X := Nat.floor_le (le_of_lt hXpos)
  have hXlt : X < (N : ℝ) + 1 := Nat.lt_floor_add_one X
  have hNform : ((N : ℕ) : ℂ) ^ rExp α
      = Complex.exp ((((α * Real.log (N : ℝ)) : ℝ) : ℂ) * Complex.I) := by
    have h : ((N : ℂ)) = (((N : ℝ) : ℂ)) := by simp
    rw [h, cpow_eq_exp_log (N : ℝ) hNpos (rExp α)]
    congr 1
    simp [rExp]
    ring
  have hXform : (X : ℂ) ^ rExp α
      = Complex.exp ((((α * Real.log X) : ℝ) : ℂ) * Complex.I) := by
    have h : (X : ℂ) = ((X : ℝ) : ℂ) := by simp
    rw [h, cpow_eq_exp_log X hXpos (rExp α)]
    congr 1
    simp [rExp]
    ring
  rw [hNform, hXform]
  have hbound := norm_exp_mul_I_sub_le (α * Real.log (N : ℝ)) (α * Real.log X)
  have hlogdiff : |α * Real.log (N : ℝ) - α * Real.log X| ≤ |α| / (N : ℝ) := by
    have hlt : Real.log X - Real.log (N : ℝ) = Real.log (X / (N : ℝ)) := by
      rw [Real.log_div (ne_of_gt hXpos) (ne_of_gt hNpos)]
    have hge1 : 1 ≤ X / (N : ℝ) := by rw [one_le_div hNpos]; exact hNX
    have hpos : 0 < X / (N : ℝ) := div_pos hXpos hNpos
    have hlog_nonneg : 0 ≤ Real.log (X / (N : ℝ)) := Real.log_nonneg hge1
    have hlog_le : Real.log (X / (N : ℝ)) ≤ X / (N : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos hpos
    have hhalf : X / (N : ℝ) - 1 ≤ 1 / (N : ℝ) := by
      rw [div_sub_one hNpos.ne']
      rw [div_le_div_iff_of_pos_right hNpos] at *
      linarith
    have habs : |Real.log (N : ℝ) - Real.log X| ≤ 1 / (N : ℝ) := by
      rw [abs_sub_comm]
      have : |Real.log X - Real.log (N : ℝ)| = Real.log (X / (N : ℝ)) := by
        rw [hlt, abs_of_nonneg hlog_nonneg]
      rw [this]
      linarith
    calc |α * Real.log (N : ℝ) - α * Real.log X|
        = |α * (Real.log (N : ℝ) - Real.log X)| := by ring_nf
      _ = |α| * |Real.log (N : ℝ) - Real.log X| := abs_mul _ _
      _ ≤ |α| * (1 / (N : ℝ)) := mul_le_mul_of_nonneg_left habs (abs_nonneg α)
      _ = |α| / (N : ℝ) := by ring
  exact le_trans hbound hlogdiff


def RenormalizationStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (η X₀ X t₁ t : ℝ) (P Q : ℕ → ℝ) (J : ℕ) (f : ℕ → ℂ) (I : Finset ℕ),
      ValidIntervals η X₀ P Q J →
      Real.sqrt X ≤ X₀ →
      X₀ ≤ X →
      IsCompletelyMultiplicative f →
      (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) →
      -X ≤ t₁ →
      t₁ ≤ X →
      primeDist f t₁ X < (1 / 8 : ℝ) * Real.log (Real.log X) →
      I ⊆ Finset.Icc 1 J →
      |t - t₁| ≤ (Real.log X) ^ (1 / 16 : ℝ) →
      ‖subsetSummatory P Q I f t X -
          (X : ℂ) ^ (Complex.I * (t₁ - t)) / (1 + Complex.I * (t₁ - t)) *
            subsetSummatory P Q I f t₁ X‖ ≤
        C * X / (Real.log X) ^ (1 / 10 : ℝ)

set_option maxHeartbeats 8000000 in
theorem renormalization : RenormalizationStatement := by
  obtain ⟨C_gs, hCgspos, hgs⟩ := gs_renorm_bound
  obtain ⟨C_ps, hCpspos, hps⟩ := primeSumBound
  let T : ℝ := Real.exp (Real.exp (Real.exp 100))
  let C : ℝ := max (2 * (Real.log T) ^ (1 / 10 : ℝ))
    (max (4 * C_gs * Real.exp (C_ps + 4)) 100)
  have hC_small : 2 * (Real.log T) ^ (1 / 10 : ℝ) ≤ C := le_max_left _ _
  have hC_abs0 : 4 * C_gs * Real.exp (C_ps + 4) ≤ C :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hC_ge100 : 100 ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  have hCpos : 0 < C := lt_of_lt_of_le (by norm_num) hC_ge100
  refine ⟨C, hCpos, ?_⟩
  intro η X₀ X t₁ t P Q J f I hV hsqrtX hX0X hfcm hf1 ht1lo ht1hi hpd hI htdiff
  -- X > 1 from validity of intervals
  have hQ1gt10 : 10 < Q 1 := by
    have hP1 : 10 < P 1 := hV.P_one_gt
    have hPQ : P 1 < Q 1 := hV.P_lt_Q 1 (by norm_num)
    linarith
  have hexpQ1 : Q 1 ≤ Real.exp (Real.sqrt (Real.log X₀)) := hV.Q_one_le
  have hsqrtlog_pos : 0 < Real.sqrt (Real.log X₀) := by
    by_contra h
    have hsle : Real.sqrt (Real.log X₀) ≤ 0 := le_of_not_gt h
    have hle : Real.exp (Real.sqrt (Real.log X₀)) ≤ 1 := by
      calc Real.exp (Real.sqrt (Real.log X₀)) ≤ Real.exp 0 := Real.exp_le_exp.mpr hsle
        _ = 1 := by rw [Real.exp_zero]
    linarith
  have hlogX0_pos : 0 < Real.log X₀ := by
    have h := Real.sqrt_pos.mp hsqrtlog_pos
    exact h
  have hX0nonneg : 0 ≤ X₀ := le_trans (Real.sqrt_nonneg X) hsqrtX
  have hX0gt1 : 1 < X₀ := (Real.log_pos_iff hX0nonneg).mp hlogX0_pos
  have hXgt1 : 1 < X := lt_of_lt_of_le hX0gt1 hX0X
  have hXpos : (0 : ℝ) < X := by linarith
  have hlogXpos : 0 < Real.log X := Real.log_pos hXgt1
  have hpd_nonneg : 0 ≤ primeDist f t₁ X := primeDist_nonneg hf1 t₁ X
  have hloglogXpos : 0 < Real.log (Real.log X) := by nlinarith
  have hlogX_gt1 : 1 < Real.log X := (Real.log_pos_iff (le_of_lt hlogXpos)).mp hloglogXpos
  by_cases hXsmall : X ≤ T
  · -- small X: trivial bound
    have hlogT_pos : 0 < Real.log T := by
      have hTgt1 : 1 < T := by
        change (1 : ℝ) < Real.exp (Real.exp (Real.exp 100))
        have h1 : (0 : ℝ) < Real.exp (Real.exp 100) := Real.exp_pos _
        have := Real.add_one_le_exp (Real.exp (Real.exp 100))
        linarith
      exact Real.log_pos hTgt1
    have hlogle : Real.log X ≤ Real.log T := Real.log_le_log hXpos hXsmall
    have hpowle : (Real.log X) ^ (1 / 10 : ℝ) ≤ (Real.log T) ^ (1 / 10 : ℝ) :=
      Real.rpow_le_rpow (le_of_lt hlogXpos) hlogle (by norm_num)
    have hCge2 : 2 * (Real.log X) ^ (1 / 10 : ℝ) ≤ C := by
      have := mul_le_mul_of_nonneg_left hpowle (by norm_num : (0 : ℝ) ≤ 2)
      linarith
    have hpowpos : 0 < (Real.log X) ^ (1 / 10 : ℝ) :=
      Real.rpow_pos_of_pos hlogXpos _
    have hSt_norm : ‖subsetSummatory P Q I f t X‖ ≤ (⌊X⌋₊ : ℝ) :=
      norm_subsetSummatory_le_floor P Q I f t X hf1
    have hS1_norm : ‖subsetSummatory P Q I f t₁ X‖ ≤ (⌊X⌋₊ : ℝ) :=
      norm_subsetSummatory_le_floor P Q I f t₁ X hf1
    have hflo_le_X : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le (le_of_lt hXpos)
    have hmain_norm :
        ‖(X : ℂ) ^ (Complex.I * (t₁ - t)) / (1 + Complex.I * (t₁ - t))‖ ≤ 1 := by
      change ‖(X : ℂ) ^ (Complex.I * ((t₁ : ℂ) - (t : ℂ))) /
          (1 + Complex.I * ((t₁ : ℂ) - (t : ℂ)))‖ ≤ 1
      let zc : ℂ := Complex.I * ((t₁ : ℂ) - (t : ℂ))
      have hzre : zc.re = 0 := by
        unfold zc
        simp [Complex.mul_re]
      have hnum : ‖(X : ℂ) ^ zc‖ = 1 := by
        have h := Complex.abs_cpow_eq_rpow_re_of_pos hXpos zc
        rw [Complex.norm_eq_abs, h, hzre]
        simp
      have hden_ge : 1 ≤ ‖(1 + zc : ℂ)‖ := by
        have hre : (1 + zc).re = 1 := by
          unfold zc
          simp [Complex.mul_re]
        have h := Complex.abs_re_le_abs (1 + zc)
        rw [Complex.norm_eq_abs]
        calc (1 : ℝ) = |(1 + zc).re| := by rw [hre]; simp
          _ ≤ Complex.abs (1 + zc) := h
      rw [norm_div, hnum]
      exact div_le_one_of_le₀ hden_ge (norm_nonneg _)
    have hdiff_bound :
        ‖subsetSummatory P Q I f t X -
            (X : ℂ) ^ (Complex.I * (t₁ - t)) / (1 + Complex.I * (t₁ - t)) *
              subsetSummatory P Q I f t₁ X‖ ≤ 2 * X := by
      calc ‖subsetSummatory P Q I f t X -
            (X : ℂ) ^ (Complex.I * (t₁ - t)) / (1 + Complex.I * (t₁ - t)) *
              subsetSummatory P Q I f t₁ X‖
          ≤ ‖subsetSummatory P Q I f t X‖ +
              ‖(X : ℂ) ^ (Complex.I * (t₁ - t)) / (1 + Complex.I * (t₁ - t)) *
                subsetSummatory P Q I f t₁ X‖ := norm_sub_le _ _
        _ ≤ (⌊X⌋₊ : ℝ) + 1 * (⌊X⌋₊ : ℝ) := by
            apply add_le_add hSt_norm
            rw [norm_mul]
            exact mul_le_mul hmain_norm hS1_norm (norm_nonneg _) zero_le_one
        _ ≤ X + X := by linarith
        _ = 2 * X := by ring
    have hrhs : 2 * X ≤ C * X / (Real.log X) ^ (1 / 10 : ℝ) := by
      rw [le_div_iff₀ hpowpos]
      have h := mul_le_mul_of_nonneg_right hCge2 (le_of_lt hXpos)
      nlinarith
    exact le_trans hdiff_bound hrhs
  · -- large X
    have hXT : T ≤ X := le_of_not_ge hXsmall
    let N : ℕ := ⌊X⌋₊
    let α : ℝ := t₁ - t
    let a : ℝ := |α|
    have ha_nonneg : 0 ≤ a := abs_nonneg α
    let y : ℝ := Real.log X
    let H : ℝ := Real.log y
    have hTpos : 0 < T := Real.exp_pos _
    have hTgt1 : 1 < T := by
      change (1 : ℝ) < Real.exp (Real.exp (Real.exp 100))
      have h1 : (0 : ℝ) < Real.exp (Real.exp 100) := Real.exp_pos _
      have := Real.add_one_le_exp (Real.exp (Real.exp 100))
      linarith
    have hTlog : Real.log T = Real.exp (Real.exp 100) := by
      change Real.log (Real.exp (Real.exp (Real.exp 100))) = Real.exp (Real.exp 100)
      rw [Real.log_exp]
    have hXTlog : Real.log T ≤ y := Real.log_le_log hTpos hXT
    have hy_ge : Real.exp (Real.exp 100) ≤ y := by
      rw [← hTlog]; exact hXTlog
    have hypos : 0 < y := lt_of_lt_of_le (Real.exp_pos _) hy_ge
    have hHge : Real.exp 100 ≤ H := by
      have hmono := Real.log_le_log (Real.exp_pos (Real.exp 100)) hy_ge
      simpa [Real.log_exp] using hmono
    have hexp100_ge_38400 : (38400 : ℝ) ≤ Real.exp 100 := by
      have he10 : (11 : ℝ) ≤ Real.exp 10 := by
        have := Real.add_one_le_exp 10
        linarith
      have he100 : Real.exp 100 = (Real.exp 10) ^ 10 := by
        have h := Real.exp_nat_mul (10 : ℝ) 10
        norm_num at h
        simpa using h
      rw [he100]
      have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 11) he10 10
      norm_num at hp ⊢
      linarith
    have hHge38400 : 38400 ≤ H := le_trans hexp100_ge_38400 hHge
    have hHge1 : 1 ≤ H := by linarith
    -- N facts
    have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast (le_of_lt hXgt1))
    have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hNleX : (N : ℝ) ≤ X := Nat.floor_le (le_of_lt hXpos)
    have hXltN1 : X < (N : ℝ) + 1 := Nat.lt_floor_add_one X
    have hexp30_ge : (2 * 10 ^ 12 : ℝ) ≤ Real.exp 30 := by
      have he1 : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 27 / 10) he1 30
      have he30 : Real.exp 30 = (Real.exp 1) ^ 30 := by
        have hh := Real.exp_nat_mul (1 : ℝ) 30
        norm_num at hh
        simpa using hh
      rw [he30]
      have hnum : (2 * 10 ^ 12 : ℝ) ≤ (27 / 10 : ℝ) ^ 30 := by norm_num
      exact le_trans hnum h
    have hTge30 : Real.exp 30 ≤ T := by
      change Real.exp 30 ≤ Real.exp (Real.exp (Real.exp 100))
      apply Real.exp_le_exp.mpr
      have h100 : (30 : ℝ) ≤ Real.exp 100 := by
        have := Real.add_one_le_exp 100
        linarith
      exact le_trans h100 (by linarith [Real.add_one_le_exp (Real.exp 100)])
    have hXhalfN : X / 2 ≤ (N : ℝ) := by
      have hXge2 : (2 : ℝ) ≤ X := by
        have h1 : (2 : ℝ) ≤ Real.exp 30 := le_trans (by norm_num) hexp30_ge
        linarith [le_trans hTge30 hXT]
      nlinarith [hXltN1, hXge2]
    have hNge_real : ((10 ^ 12 : ℕ) : ℝ) ≤ (N : ℝ) := by
      have hTle : Real.exp 30 ≤ X := le_trans hTge30 hXT
      have hhalf : Real.exp 30 / 2 ≤ X / 2 := by
        apply div_le_div_of_nonneg_right hTle (by norm_num)
      have : (10 ^ 12 : ℝ) ≤ X / 2 := by
        calc (10 ^ 12 : ℝ) ≤ (2 * 10 ^ 12 : ℝ) / 2 := by norm_num
          _ ≤ Real.exp 30 / 2 := by linarith
          _ ≤ X / 2 := hhalf
      have hfinN : (10 ^ 12 : ℝ) ≤ (N : ℝ) := le_trans this hXhalfN
      norm_num at hfinN ⊢
      exact hfinN
    have hNge : 10 ^ 12 ≤ N := by exact_mod_cast hNge_real
    have hlogN_ge : y / 2 ≤ Real.log (N : ℝ) := by
      have hNgeXhalf : X / 2 ≤ (N : ℝ) := hXhalfN
      have hposX2 : 0 < X / 2 := by positivity
      have h1 : Real.log (X / 2) ≤ Real.log (N : ℝ) :=
        Real.log_le_log hposX2 hNgeXhalf
      have h2 : Real.log (X / 2) = y - Real.log 2 := by
        rw [Real.log_div (ne_of_gt hXpos) (by norm_num : (2 : ℝ) ≠ 0)]
      have h3 : Real.log 2 ≤ y / 2 := by
        have hlog2 : Real.log 2 ≤ 1 := by
          have := Real.log_two_lt_d9; norm_num at this; linarith
        have hexp2 : (2 : ℝ) ≤ Real.exp (Real.exp 100) := by
          have h100 : (1 : ℝ) ≤ Real.exp 100 := by
            have := Real.add_one_le_exp 100; linarith
          have h := Real.add_one_le_exp (Real.exp 100)
          linarith
        have hy2 : (2 : ℝ) ≤ y := le_trans hexp2 hy_ge
        linarith
      linarith
    have hlogNpos : 0 < Real.log (N : ℝ) := by linarith
    have hNdivLog_le : (N : ℝ) / Real.log (N : ℝ) ≤ 2 * X / y := by
      have h1 : (N : ℝ) / Real.log (N : ℝ) ≤ X / Real.log (N : ℝ) :=
        div_le_div_of_nonneg_right hNleX (le_of_lt hlogNpos)
      have h2 : X / Real.log (N : ℝ) ≤ X / (y / 2) := by
        apply div_le_div_of_nonneg_left (le_of_lt hXpos)
        · linarith
        · exact hlogN_ge
      have h3 : X / (y / 2) = 2 * X / y := by
        field_simp [ne_of_gt hypos]
        ring
      linarith
    -- alpha facts
    have ha_eq : a = |t - t₁| := by
      unfold a α
      rw [abs_sub_comm]
    have ha_le_rpow16 : a ≤ y ^ (1 / 16 : ℝ) := by
      have h := htdiff
      rw [ha_eq]
      simpa [y] using h
    have hy_rpow_div8 : y ^ (1 / 16 : ℝ) ≤ y / 8 := by
      apply rpow_inv16_le_div8 hypos
      linarith [hHge38400]
    have ha_le_div8 : a ≤ y / 8 := le_trans ha_le_rpow16 hy_rpow_div8
    have ha_le_logN4 : a ≤ Real.log (N : ℝ) / 4 := by
      linarith [ha_le_div8, hlogN_ge]
    have ha_sqrtN : |α| ≤ Real.sqrt (N : ℝ) := by
      have h1 : Real.log (N : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
        have h := Real.log_le_rpow_div (le_of_lt hNposR) (by norm_num : (0 : ℝ) < 1 / 2)
        have hsq : (N : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt (N : ℝ) :=
          (Real.sqrt_eq_rpow (N : ℝ)).symm
        rw [hsq] at h
        have hdiv : Real.sqrt (N : ℝ) / (1 / 2 : ℝ) = 2 * Real.sqrt (N : ℝ) := by
          field_simp
          ring
        rwa [hdiv] at h
      have hsqrtnn : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
      have hlogN4 : Real.log (N : ℝ) / 4 ≤ Real.sqrt (N : ℝ) := by linarith
      exact le_trans (by simpa [a] using ha_le_logN4) hlogN4
    have ha_logN : |α| ≤ Real.log (N : ℝ) := by
      have := ha_le_logN4
      have hlogNpos' := hlogNpos
      have hann : 0 ≤ a := abs_nonneg α
      show |α| ≤ Real.log (N : ℝ)
      have : a = |α| := rfl
      linarith
    have hlog1a : Real.log (1 + |α|) ≤ Real.log (N : ℝ) / 4 := by
      have hle : Real.log (1 + |α|) ≤ |α| := by
        have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + |α| by positivity)
        linarith
      linarith
    -- H and L bounds
    let L : ℝ := 1 + Real.log (1 + a)
    have hLge1 : 1 ≤ L := by
      unfold L
      have : 0 ≤ Real.log (1 + a) := Real.log_nonneg (by linarith)
      linarith
    have hlog1a_le2H : Real.log (1 + a) ≤ 2 * H := by
      have hlog2le1 : Real.log 2 ≤ 1 := by
        have := Real.log_two_lt_d9; norm_num at this; linarith
      have h1a_le : 1 + a ≤ 2 * y ^ (1 / 16 : ℝ) := by
        have hyge1 : (1 : ℝ) ≤ y := by
          have hexp2 : (2 : ℝ) ≤ Real.exp (Real.exp 100) := by
            have h100 : (1 : ℝ) ≤ Real.exp 100 := by
              have := Real.add_one_le_exp 100; linarith
            have h := Real.add_one_le_exp (Real.exp 100)
            linarith
          linarith [le_trans hexp2 hy_ge]
        have hyr : (1 : ℝ) ≤ y ^ (1 / 16 : ℝ) := Real.one_le_rpow hyge1 (by norm_num)
        linarith [ha_le_rpow16]
      have hlog_le := Real.log_le_log (show (0 : ℝ) < 1 + a by linarith) h1a_le
      have hlog_rhs : Real.log (2 * y ^ (1 / 16 : ℝ)) = Real.log 2 + (1 / 16) * H := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hypos]
      rw [hlog_rhs] at hlog_le
      have hH1 : (1 : ℝ) ≤ H := hHge1
      linarith
    have hL_le : L ≤ 3 * H := by
      unfold L
      linarith
    have hy_rpow_ge : 6 * H ≤ y ^ (1 / 40 : ℝ) := by
      have hexp := exp_div_ge_six hHge38400
      have hydef : y ^ (1 / 40 : ℝ) = Real.exp (H * (1 / 40)) := by
        rw [Real.rpow_def_of_pos hypos]
      have harg : H * (1 / 40 : ℝ) = H / 40 := by ring
      rw [hydef, harg]
      exact hexp
    have hL_le_y : L ≤ y ^ (1 / 40 : ℝ) := by linarith [hL_le, hy_rpow_ge]
    -- twist and prime-sum bound
    let hTw : ℕ → ℂ := twist P Q I f t₁
    have hTwcm : IsCompletelyMultiplicative hTw :=
      twist_isCompletelyMultiplicative P Q I f t₁ hfcm
    have hTwnorm : ∀ n : ℕ, 1 ≤ n → ‖hTw n‖ ≤ 1 :=
      fun n hn => twist_norm_le_one P Q I f t₁ hf1 hn
    have hprimeSum :
        ∑ p ∈ primeSet N, ‖hTw p - 1‖ / (p : ℝ)
          ≤ (7 / 8 : ℝ) * Real.log (Real.log X) + C_ps := by
      have hpsX := hps η X₀ X t₁ P Q J f I hV hsqrtX hX0X hfcm hf1 ht1lo ht1hi hpd hI
      have hEqSum :
          (∑ p ∈ primeSet N, ‖hTw p - 1‖ / (p : ℝ)) =
            ∑ p ∈ (Finset.Icc 2 ⌊X⌋₊).filter Nat.Prime,
              ‖1 - f p * (p : ℂ) ^ (-(t₁ : ℂ) * Complex.I) * gSubset P Q I p‖ / (p : ℝ) := by
        simp only [N, primeSet]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hval : hTw p = f p * (p : ℂ) ^ (-(t₁ : ℂ) * Complex.I) * gSubset P Q I p := by
          unfold hTw twist
          ring
        rw [hval, norm_sub_rev]
      rw [hEqSum]
      exact hpsX
    let Bsf : ℝ := Real.exp ((∑ p ∈ primeSet N, ‖hTw p - 1‖ / (p : ℝ)) + 4)
    have hBsel : SCM hTw N ≤ Bsf :=
      SCM_le_exp_primeSum hTwcm hTwnorm N (by omega)
    have hBge1 : 1 ≤ Bsf := by
      unfold Bsf
      have hsum_nonneg :
          0 ≤ ∑ p ∈ primeSet N, ‖hTw p - 1‖ / (p : ℝ) := by
        apply Finset.sum_nonneg
        intro p hp
        have hpp : p ∈ Finset.Icc 2 N :=
          (Finset.mem_filter.mp (by simpa [primeSet] using hp)).1
        have hp2 : 2 ≤ p := (Finset.mem_Icc.mp hpp).1
        have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
        exact div_nonneg (norm_nonneg _) hpR.le
      have h := Real.add_one_le_exp ((∑ p ∈ primeSet N, ‖hTw p - 1‖ / (p : ℝ)) + 4)
      linarith
    have hBsf_le : Bsf ≤ Real.exp (C_ps + 4) * y ^ (7 / 8 : ℝ) := by
      have hydef : Real.log y = Real.log (Real.log X) := rfl
      have h1 : Real.exp ((∑ p ∈ primeSet N, ‖hTw p - 1‖ / (p : ℝ)) + 4)
          ≤ Real.exp ((7 / 8 : ℝ) * Real.log (Real.log X) + C_ps + 4) :=
        Real.exp_le_exp.mpr (by linarith [hprimeSum])
      have h2 : Real.exp ((7 / 8 : ℝ) * Real.log (Real.log X) + C_ps + 4)
          = Real.exp (C_ps + 4) * Real.exp ((7 / 8 : ℝ) * Real.log y) := by
        rw [show (7 / 8 : ℝ) * Real.log (Real.log X) + C_ps + 4
            = (C_ps + 4) + (7 / 8 : ℝ) * Real.log y by
              rw [← hydef]; ring,
          Real.exp_add]
      have h3 : Real.exp ((7 / 8 : ℝ) * Real.log y) = y ^ (7 / 8 : ℝ) := by
        rw [Real.rpow_def_of_pos hypos]
        congr 1; ring
      unfold Bsf
      calc Real.exp ((∑ p ∈ primeSet N, ‖hTw p - 1‖ / (p : ℝ)) + 4)
          ≤ Real.exp ((7 / 8 : ℝ) * Real.log (Real.log X) + C_ps + 4) := h1
        _ = Real.exp (C_ps + 4) * Real.exp ((7 / 8 : ℝ) * Real.log y) := h2
        _ = Real.exp (C_ps + 4) * y ^ (7 / 8 : ℝ) := by rw [h3]
    -- apply GS renormalization bound
    have hgs_apply := hgs (twist P Q I f t₁) hTwcm hTwnorm N α Bsf
      hNge ha_sqrtN ha_logN hlog1a hBge1 hBsel
    rw [Tsum_twist_eq_floor P Q I f t₁ t X, Tsum_twist_zero_floor P Q I f t₁ X] at hgs_apply
    have hgs_apply' : ‖subsetSummatory P Q I f t X -
          (N : ℂ) ^ rExp α / (1 + rExp α) * subsetSummatory P Q I f t₁ X‖
        ≤ C_gs * (N : ℝ) / Real.log (N : ℝ) * Bsf * L := by
      simpa [α, a, L] using hgs_apply
    -- main factor comparison
    have hz_eq : Complex.I * ((t₁ : ℂ) - (t : ℂ)) = rExp α := by
      unfold rExp α
      rw [show (t₁ : ℂ) - (t : ℂ) = ((t₁ - t : ℝ) : ℂ) by push_cast; ring]
      ring
    have hmain_diff :
        ‖(N : ℂ) ^ rExp α / (1 + rExp α) * subsetSummatory P Q I f t₁ X -
          (X : ℂ) ^ (Complex.I * ((t₁ : ℂ) - (t : ℂ))) /
            (1 + Complex.I * ((t₁ : ℂ) - (t : ℂ))) *
            subsetSummatory P Q I f t₁ X‖ ≤ a := by
      rw [hz_eq]
      have hEq : (N : ℂ) ^ rExp α / (1 + rExp α) * subsetSummatory P Q I f t₁ X -
            (X : ℂ) ^ rExp α / (1 + rExp α) * subsetSummatory P Q I f t₁ X
          = ((N : ℂ) ^ rExp α / (1 + rExp α) - (X : ℂ) ^ rExp α / (1 + rExp α)) *
            subsetSummatory P Q I f t₁ X := by ring
      have hS0norm : ‖subsetSummatory P Q I f t₁ X‖ ≤ (N : ℝ) := by
        simpa [N] using norm_subsetSummatory_le_floor P Q I f t₁ X hf1
      have hden_z : 1 ≤ ‖(1 + rExp α : ℂ)‖ := by
        have hre : (1 + rExp α).re = 1 := by simp [rExp]
        have h := Complex.abs_re_le_abs (1 + rExp α)
        rw [Complex.norm_eq_abs]
        calc (1 : ℝ) = |(1 + rExp α).re| := by rw [hre]; simp
          _ ≤ Complex.abs (1 + rExp α) := h
      have hAB : ‖(N : ℂ) ^ rExp α / (1 + rExp α) - (X : ℂ) ^ rExp α / (1 + rExp α)‖
          ≤ a / (N : ℝ) := by
        rw [← sub_div, norm_div]
        have hp := norm_cpow_floor_sub (X := X) (le_of_lt hXgt1) α
        have hnum : ‖(N : ℂ) ^ rExp α - (X : ℂ) ^ rExp α‖ ≤ a / (N : ℝ) := by
          simpa [N, a] using hp
        calc ‖(N : ℂ) ^ rExp α - (X : ℂ) ^ rExp α‖ / ‖(1 + rExp α : ℂ)‖
            ≤ ‖(N : ℂ) ^ rExp α - (X : ℂ) ^ rExp α‖ :=
              div_le_self (norm_nonneg _) hden_z
          _ ≤ a / (N : ℝ) := hnum
      rw [hEq, norm_mul]
      have hann : 0 ≤ a := abs_nonneg α
      calc ‖(N : ℂ) ^ rExp α / (1 + rExp α) - (X : ℂ) ^ rExp α / (1 + rExp α)‖ *
            ‖subsetSummatory P Q I f t₁ X‖
          ≤ (a / (N : ℝ)) * (N : ℝ) :=
            mul_le_mul hAB hS0norm (norm_nonneg _) (div_nonneg hann (le_of_lt hNposR))
        _ = a := by field_simp [ne_of_gt hNposR]
    -- absorption bounds
    have hGS_bound :
        C_gs * (N : ℝ) / Real.log (N : ℝ) * Bsf * L
          ≤ (C / 2) * X / y ^ (1 / 10 : ℝ) := by
      let X1 : ℝ := (N : ℝ) / Real.log (N : ℝ)
      let E : ℝ := Real.exp (C_ps + 4)
      let y78 : ℝ := y ^ (7 / 8 : ℝ)
      have hE_nonneg : 0 ≤ E := le_of_lt (Real.exp_pos _)
      have hy_nonneg : 0 ≤ y := le_of_lt hypos
      have hy78_nonneg : 0 ≤ y78 := Real.rpow_nonneg hy_nonneg _
      have hX1_nonneg : 0 ≤ X1 := by
        unfold X1
        positivity
      have hprod1 : X1 * Bsf ≤ (2 * X / y) * (E * y78) := by
        exact mul_le_mul hNdivLog_le hBsf_le (by positivity) (by positivity)
      have hprod2 : C_gs * (X1 * Bsf) * L ≤ C_gs * ((2 * X / y) * (E * y78)) * L := by
        have h1 := mul_le_mul_of_nonneg_left hprod1 (le_of_lt hCgspos)
        exact mul_le_mul_of_nonneg_right h1 (by linarith [hLge1])
      have hstep1 : C_gs * ((2 * X / y) * (E * y78)) * L
          = (2 * C_gs * E) * X * ((y78 * L) / y) := by
        field_simp [ne_of_gt hypos]
        ring
      have hdiv_le : (y78 * L) / y ≤ (y78 * y ^ (1 / 40 : ℝ)) / y := by
        apply div_le_div_of_nonneg_right _ (le_of_lt hypos)
        exact mul_le_mul_of_nonneg_left hL_le_y hy78_nonneg
      have hpowfold : y78 * y ^ (1 / 40 : ℝ) = y ^ (9 / 10 : ℝ) := by
        unfold y78
        rw [← Real.rpow_add hypos]
        congr 1
        norm_num
      have hpowdiv : y ^ (9 / 10 : ℝ) / y = (y ^ (1 / 10 : ℝ))⁻¹ := by
        calc y ^ (9 / 10 : ℝ) / y = y ^ (9 / 10 : ℝ) / y ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = y ^ ((9 / 10 : ℝ) - 1) := (Real.rpow_sub hypos _ _).symm
          _ = y ^ (-(1 / 10) : ℝ) := by congr 1; norm_num
          _ = (y ^ (1 / 10 : ℝ))⁻¹ := Real.rpow_neg hy_nonneg _
      have hcoef : 2 * C_gs * E ≤ C / 2 := by
        have h := hC_abs0
        linarith
      have hinv_nonneg : 0 ≤ (y ^ (1 / 10 : ℝ))⁻¹ := by
        exact inv_nonneg.mpr (le_of_lt (Real.rpow_pos_of_pos hypos _))
      have hfin :
          (2 * C_gs * E) * X * ((y78 * y ^ (1 / 40 : ℝ)) / y)
            ≤ (C / 2) * X * (y ^ (1 / 10 : ℝ))⁻¹ := by
        rw [hpowfold, hpowdiv]
        have h1 : (2 * C_gs * E) * X ≤ (C / 2) * X := by
          apply mul_le_mul_of_nonneg_right hcoef (le_of_lt hXpos)
        exact mul_le_mul h1 le_rfl hinv_nonneg (by positivity)
      calc C_gs * (N : ℝ) / Real.log (N : ℝ) * Bsf * L
          = C_gs * (X1 * Bsf) * L := by unfold X1; ring
        _ ≤ C_gs * ((2 * X / y) * (E * y78)) * L := hprod2
        _ = (2 * C_gs * E) * X * ((y78 * L) / y) := hstep1
        _ ≤ (2 * C_gs * E) * X * ((y78 * y ^ (1 / 40 : ℝ)) / y) := by
            apply mul_le_mul_of_nonneg_left hdiv_le
            positivity
        _ ≤ (C / 2) * X * (y ^ (1 / 10 : ℝ))⁻¹ := hfin
        _ = (C / 2) * X / y ^ (1 / 10 : ℝ) := by ring_nf
    have ha_target : a ≤ (C / 2) * X / y ^ (1 / 10 : ℝ) := by
      have hlogy_le_y : H ≤ y := by
        have h := Real.log_le_sub_one_of_pos hypos
        unfold H
        linarith
      have hy_rpow_le_X : y ^ (13 / 80 : ℝ) ≤ X := by
        rw [Real.rpow_def_of_pos hypos]
        have hlogy_nonneg : 0 ≤ Real.log y := le_of_lt (Real.log_pos (by linarith))
        have hmul : Real.log y * (13 / 80 : ℝ) ≤ Real.log y * 1 :=
          mul_le_mul_of_nonneg_left (by norm_num) hlogy_nonneg
        simp at hmul
        have hle : Real.log y * (13 / 80 : ℝ) ≤ y := by linarith
        calc Real.exp (Real.log y * (13 / 80 : ℝ)) ≤ Real.exp y := Real.exp_le_exp.mpr hle
          _ = X := by rw [show y = Real.log X from rfl, Real.exp_log hXpos]
      have hpow10pos : 0 < y ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos hypos _
      have hprod : a * y ^ (1 / 10 : ℝ) ≤ y ^ (13 / 80 : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_right ha_le_rpow16 (le_of_lt hpow10pos)
        have h2 : y ^ (1 / 16 : ℝ) * y ^ (1 / 10 : ℝ) = y ^ (13 / 80 : ℝ) := by
          rw [← Real.rpow_add hypos]
          congr 1; norm_num
        rwa [h2] at h1
      have ha_le_div : a ≤ X / y ^ (1 / 10 : ℝ) := by
        rw [le_div_iff₀ hpow10pos]
        exact le_trans hprod hy_rpow_le_X
      have hhalfC : (1 : ℝ) ≤ C / 2 := by linarith
      calc a ≤ X / y ^ (1 / 10 : ℝ) := ha_le_div
        _ ≤ (C / 2) * (X / y ^ (1 / 10 : ℝ)) := by
            have hXn : 0 ≤ X / y ^ (1 / 10 : ℝ) := by positivity
            exact le_mul_of_one_le_left hXn hhalfC
        _ = (C / 2) * X / y ^ (1 / 10 : ℝ) := by ring
    -- assemble
    let S0 : ℂ := subsetSummatory P Q I f t₁ X
    let St : ℂ := subsetSummatory P Q I f t X
    let GSMain : ℂ := (N : ℂ) ^ rExp α / (1 + rExp α) * S0
    let Target : ℂ := (X : ℂ) ^ (Complex.I * (t₁ - t)) / (1 + Complex.I * (t₁ - t)) * S0
    have htri :
        ‖St - Target‖ ≤ ‖St - GSMain‖ + ‖GSMain - Target‖ := by
      have hEq : St - Target = (St - GSMain) + (GSMain - Target) := by ring
      rw [hEq]
      exact norm_add_le _ _
    have hb1 : ‖St - GSMain‖ ≤ C_gs * (N : ℝ) / Real.log (N : ℝ) * Bsf * L := by
      simpa [St, GSMain, S0] using hgs_apply'
    have hb2 : ‖GSMain - Target‖ ≤ a := by
      simpa [GSMain, Target, S0] using hmain_diff
    have hfinal_large :
        ‖St - Target‖ ≤ C * X / y ^ (1 / 10 : ℝ) := by
      calc ‖St - Target‖
          ≤ ‖St - GSMain‖ + ‖GSMain - Target‖ := htri
        _ ≤ C_gs * (N : ℝ) / Real.log (N : ℝ) * Bsf * L + a := add_le_add hb1 hb2
        _ ≤ (C / 2) * X / y ^ (1 / 10 : ℝ) + (C / 2) * X / y ^ (1 / 10 : ℝ) :=
            add_le_add hGS_bound ha_target
        _ = C * X / y ^ (1 / 10 : ℝ) := by ring
    simpa [St, Target, S0, y] using hfinal_large

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound
