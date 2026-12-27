import Mathlib
import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.Preliminaries
import ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux.Definitions
import ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux.PNTError
import ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux.MertensProduct
import ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux.MaximumPrinciple
import ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux.DerivativeMeanSquare

noncomputable section

open scoped Classical BigOperators Real ComplexConjugate
open MeasureTheory Set Filter Topology
open ArithmeticFunction (moebius)
open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux
open ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

namespace ComplexDerivativeMeanSquare

open ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux.DerivativeMeanSquare

/-! ### The completely multiplicative companion and the truncations -/

/-- The completely multiplicative function with the values `f p` at the primes. -/
def cgc (f : ℕ → ℂ) (n : ℕ) : ℂ := n.factorization.prod fun p k => (f p) ^ k

lemma cgc_one (f : ℕ → ℂ) : cgc f 1 = 1 := by simp [cgc]

lemma cgc_mul (f : ℕ → ℂ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    cgc f (m * n) = cgc f m * cgc f n := by
  unfold cgc
  rw [Nat.factorization_mul hm hn,
    Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]

lemma cgc_prime_pow (f : ℕ → ℂ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    cgc f (p ^ k) = (f p) ^ k := by
  unfold cgc
  rw [hp.factorization_pow, Finsupp.prod_single_index]
  exact pow_zero _

lemma cgc_norm_le {f : ℕ → ℂ} (hf : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) (n : ℕ) :
    ‖cgc f n‖ ≤ 1 := by
  unfold cgc Finsupp.prod
  rw [norm_prod]
  refine Finset.prod_le_one (fun _ _ => norm_nonneg _) fun p hp => ?_
  have hp' : p.Prime := by
    rw [Nat.support_factorization] at hp
    exact Nat.prime_of_mem_primeFactors hp
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (hf p hp'.one_le)

/-- The truncated function of `f`. -/
def cFt (f : ℕ → ℂ) (x : ℝ) (n : ℕ) : ℂ := halaszTruncatedFunction f x n

/-- The truncated completely multiplicative function. -/
def cGt (f : ℕ → ℂ) (x : ℝ) (n : ℕ) : ℂ := halaszTruncatedFunction (cgc f) x n

lemma norm_cFt_le_W {f : ℕ → ℂ} (hf : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) (x : ℝ) (n : ℕ) :
    ‖cFt f x n‖ ≤ W x n :=
  norm_trunc_le_W hf x n

lemma norm_cGt_le_W {f : ℕ → ℂ} (hf : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) (x : ℝ) (n : ℕ) :
    ‖cGt f x n‖ ≤ W x n :=
  norm_trunc_le_W (fun k _ => cgc_norm_le hf k) x n

lemma cFt_zero (f : ℕ → ℂ) (x : ℝ) : cFt f x 0 = 0 := by
  simp [cFt, halaszTruncatedFunction, truncatedBy_zero]

lemma cGt_zero (f : ℕ → ℂ) (x : ℝ) : cGt f x 0 = 0 := by
  simp [cGt, halaszTruncatedFunction, truncatedBy_zero]

lemma cGt_eq (f : ℕ → ℂ) (x : ℝ) {n : ℕ} (hn : n ≠ 0) :
    cGt f x n = if (∀ p ∈ n.primeFactors, p ∈ halaszPrimes x) then cgc f n else 0 := by
  unfold cGt halaszTruncatedFunction
  split_ifs with h
  · rw [truncatedBy_eq_of_smooth _ _ hn h,
      Finset.prod_congr rfl (fun p hp => cgc_prime_pow f (Nat.prime_of_mem_primeFactors hp) _)]
    rw [cgc, Finsupp.prod, Nat.support_factorization]
  · refine truncatedBy_eq_zero_of_not_smooth _ _ (Or.inr ?_)
    by_contra hc
    push_neg at hc
    exact h hc

lemma cGt_one (f : ℕ → ℂ) (x : ℝ) : cGt f x 1 = 1 := by
  rw [cGt_eq f x one_ne_zero, if_pos (by simp), cgc_one]

lemma cGt_mul (f : ℕ → ℂ) (x : ℝ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    cGt f x (m * n) = cGt f x m * cGt f x n := by
  rw [cGt_eq f x (mul_ne_zero hm hn), cGt_eq f x hm, cGt_eq f x hn, Nat.primeFactors_mul hm hn,
    cgc_mul f hm hn]
  simp only [Finset.forall_mem_union]
  by_cases h1 : ∀ p ∈ m.primeFactors, p ∈ halaszPrimes x
  · by_cases h2 : ∀ p ∈ n.primeFactors, p ∈ halaszPrimes x
    · rw [if_pos ⟨h1, h2⟩, if_pos h1, if_pos h2]
    · rw [if_neg (fun h => h2 h.2), if_neg h2, mul_zero]
  · rw [if_neg (fun h => h1 h.1), if_neg h1, zero_mul]

/-! ### The factorisation `F = H G` -/

/-- `cFt` as an arithmetic function. -/
def cFa (f : ℕ → ℂ) (x : ℝ) : ArithmeticFunction ℂ := ⟨fun n => cFt f x n, cFt_zero f x⟩

/-- `cGt` as an arithmetic function. -/
def cGa (f : ℕ → ℂ) (x : ℝ) : ArithmeticFunction ℂ := ⟨fun n => cGt f x n, cGt_zero f x⟩

/-- The Dirichlet inverse of `cGt`. -/
def cUa (f : ℕ → ℂ) (x : ℝ) : ArithmeticFunction ℂ :=
  ⟨fun n => (moebius n : ℂ) * cGt f x n, by simp [cGt_zero]⟩

/-- The quotient `H = F / G`. -/
def cHa (f : ℕ → ℂ) (x : ℝ) : ArithmeticFunction ℂ := cFa f x * cUa f x

lemma cUa_mul_cGa (f : ℕ → ℂ) (x : ℝ) : cUa f x * cGa f x = 1 := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [ArithmeticFunction.mul_apply]
  have e : ∑ p ∈ n.divisorsAntidiagonal, cUa f x p.1 * cGa f x p.2 =
      (∑ d ∈ n.divisors, (moebius d : ℂ)) * cGt f x n := by
    rw [Finset.sum_mul, ← Nat.sum_divisorsAntidiagonal (fun a _ => (moebius a : ℂ) * cGt f x n)]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' := Nat.mem_divisorsAntidiagonal.mp hp
    have h0 : p.1 * p.2 ≠ 0 := by
      rw [hp'.1]
      exact hn
    have h1 : p.1 ≠ 0 := left_ne_zero_of_mul h0
    have h2 : p.2 ≠ 0 := right_ne_zero_of_mul h0
    show (moebius p.1 : ℂ) * cGt f x p.1 * cGt f x p.2 = (moebius p.1 : ℂ) * cGt f x n
    rw [mul_assoc, ← cGt_mul f x h1 h2, hp'.1]
  rw [e]
  have hm : (∑ d ∈ n.divisors, (moebius d : ℂ)) = if n = 1 then 1 else 0 := by
    have h := congrArg (fun F : ArithmeticFunction ℤ => F n)
      ArithmeticFunction.moebius_mul_coe_zeta
    simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
    exact_mod_cast h
  rw [hm, ArithmeticFunction.one_apply]
  split_ifs with h1
  · rw [h1, cGt_one, one_mul]
  · rw [zero_mul]

lemma cHa_mul_cGa (f : ℕ → ℂ) (x : ℝ) : cHa f x * cGa f x = cFa f x := by
  rw [cHa, mul_assoc, cUa_mul_cGa, mul_one]

lemma isMult_of_c (g : ℕ → ℂ) (h0 : g 0 = 0) (h : IsMultiplicative g) :
    ArithmeticFunction.IsMultiplicative (⟨g, h0⟩ : ArithmeticFunction ℂ) := by
  refine ⟨h.1, fun {m n} hc => ?_⟩
  show g (m * n) = g m * g n
  rcases eq_or_ne m 0 with rfl | hm
  · rw [zero_mul, h0, zero_mul]
  rcases eq_or_ne n 0 with rfl | hn
  · rw [mul_zero, h0, mul_zero]
  exact h.2 m n (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn) hc

lemma cHa_isMultiplicative {f : ℕ → ℂ} (hf : IsMultiplicative f) (x : ℝ) :
    ArithmeticFunction.IsMultiplicative (cHa f x) := by
  have hF : ArithmeticFunction.IsMultiplicative (cFa f x) :=
    isMult_of_c _ _ (halaszTruncatedFunction_isMultiplicative f x)
  have hU : ArithmeticFunction.IsMultiplicative (cUa f x) := by
    refine isMult_of_c _ _ ⟨?_, fun m n hm hn hc => ?_⟩
    · show (moebius 1 : ℂ) * cGt f x 1 = 1
      rw [ArithmeticFunction.moebius_apply_one, Int.cast_one, one_mul, cGt_one]
    · show (moebius (m * n) : ℂ) * cGt f x (m * n) =
        ((moebius m : ℂ) * cGt f x m) * ((moebius n : ℂ) * cGt f x n)
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc,
        cGt_mul f x (by omega) (by omega), Int.cast_mul]
      ring
  exact hF.mul hU

lemma cHa_isMultiplicative_fun {f : ℕ → ℂ} (hf : IsMultiplicative f) (x : ℝ) :
    IsMultiplicative (fun n => cHa f x n) := by
  have hmul := cHa_isMultiplicative hf x
  refine ⟨hmul.1, fun m n hm hn hc => ?_⟩
  exact hmul.map_mul_of_coprime hc

lemma cFt_prime_pow (f : ℕ → ℂ) (x : ℝ) {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : k ≠ 0) :
    cFt f x (p ^ k) = if p ∈ halaszPrimes x then f (p ^ k) else 0 := by
  have hpf : (p ^ k).primeFactors = {p} := Nat.primeFactors_prime_pow hk hp
  have hn : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
  unfold cFt halaszTruncatedFunction
  split_ifs with h
  · rw [truncatedBy_eq_of_smooth _ _ hn (by
      intro q hq
      rw [hpf, Finset.mem_singleton] at hq
      rw [hq]
      exact h), hpf, Finset.prod_singleton, hp.factorization_pow, Finsupp.single_eq_same]
  · refine truncatedBy_eq_zero_of_not_smooth _ _ (Or.inr ⟨p, ?_, h⟩)
    rw [hpf]
    exact Finset.mem_singleton_self p

lemma cHa_prime_pow (f : ℕ → ℂ) (x : ℝ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    cHa f x (p ^ (k + 1)) = cFt f x (p ^ (k + 1)) - cGt f x p * cFt f x (p ^ k) := by
  rw [cHa, mul_comm, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b => cUa f x a * cFa f x b),
    Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ', Finset.sum_range_succ']
  have hz : ∑ j ∈ Finset.range k,
      cUa f x (p ^ (j + 1 + 1)) * cFa f x (p ^ (k + 1) / p ^ (j + 1 + 1)) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hμ : moebius (p ^ (j + 1 + 1)) = 0 := by
      rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega), if_neg (by omega)]
    show (moebius (p ^ (j + 1 + 1)) : ℂ) * cGt f x (p ^ (j + 1 + 1)) * _ = 0
    rw [hμ, Int.cast_zero, zero_mul, zero_mul]
  rw [hz, zero_add]
  show (moebius (p ^ (0 + 1)) : ℂ) * cGt f x (p ^ (0 + 1)) * cFt f x (p ^ (k + 1) / p ^ (0 + 1)) +
      (moebius (p ^ 0) : ℂ) * cGt f x (p ^ 0) * cFt f x (p ^ (k + 1) / p ^ 0) = _
  have hd : p ^ (k + 1) / p = p ^ k := by
    rw [pow_succ, Nat.mul_div_cancel _ hp.pos]
  rw [zero_add, pow_one, pow_zero, ArithmeticFunction.moebius_apply_prime hp,
    ArithmeticFunction.moebius_apply_one, cGt_one, Nat.div_one, hd]
  push_cast
  ring

lemma cGt_prime (f : ℕ → ℂ) (x : ℝ) {p : ℕ} (hp : p.Prime) :
    cGt f x p = if p ∈ halaszPrimes x then f p else 0 := by
  rw [cGt_eq f x hp.ne_zero, hp.primeFactors]
  have e : cgc f p = f p := by
    have h := cgc_prime_pow f hp 1
    rwa [pow_one, pow_one] at h
  simp only [Finset.mem_singleton, forall_eq, e]

lemma norm_cHa_prime_pow {f : ℕ → ℂ} (hf : IsMultiplicative f)
    (hf1 : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) (x : ℝ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ‖cHa f x (p ^ (k + 1))‖ ≤ 2 ∧ cHa f x p = 0 := by
  have h1 : cHa f x p = 0 := by
    have h := cHa_prime_pow f x hp 0
    rw [zero_add, pow_one, pow_zero] at h
    have hF1 : cFt f x 1 = 1 := (halaszTruncatedFunction_isMultiplicative f x).1
    have hFp : cFt f x p = cGt f x p := by
      have h2 := cFt_prime_pow f x hp one_ne_zero
      rw [pow_one] at h2
      rw [h2, cGt_prime f x hp]
    rw [h, hF1, hFp, mul_one, sub_self]
  refine ⟨?_, h1⟩
  rw [cHa_prime_pow f x hp k]
  by_cases hm : p ∈ halaszPrimes x
  · have hk1 : cFt f x (p ^ (k + 1)) = f (p ^ (k + 1)) := by
      rw [cFt_prime_pow f x hp (Nat.succ_ne_zero k), if_pos hm]
    have hk2 : cGt f x p = f p := by rw [cGt_prime f x hp, if_pos hm]
    have hk3 : cFt f x (p ^ k) = f (p ^ k) := by
      rcases eq_or_ne k 0 with rfl | hk
      · rw [pow_zero]
        change halaszTruncatedFunction f x 1 = f 1
        rw [(halaszTruncatedFunction_isMultiplicative f x).1, hf.1]
      · rw [cFt_prime_pow f x hp hk, if_pos hm]
    rw [hk1, hk2, hk3]
    have ha : ‖f (p ^ (k + 1))‖ ≤ 1 := hf1 _ (Nat.one_le_pow _ _ hp.pos)
    have hb : ‖f p‖ ≤ 1 := hf1 p hp.one_le
    have hc : ‖f (p ^ k)‖ ≤ 1 := hf1 _ (Nat.one_le_pow _ _ hp.pos)
    calc
      ‖f (p ^ (k + 1)) - f p * f (p ^ k)‖
          ≤ ‖f (p ^ (k + 1))‖ + ‖f p * f (p ^ k)‖ := norm_sub_le _ _
      _ = ‖f (p ^ (k + 1))‖ + ‖f p‖ * ‖f (p ^ k)‖ := by rw [norm_mul]
      _ ≤ 1 + 1 * 1 := by gcongr
      _ = 2 := by norm_num
  · have hFt1 : cFt f x (p ^ (k + 1)) = 0 := by
      rw [cFt_prime_pow f x hp (Nat.succ_ne_zero k), if_neg hm]
    have hGt : cGt f x p = 0 := by rw [cGt_prime f x hp, if_neg hm]
    rw [hFt1, hGt, zero_mul, sub_zero, norm_zero]
    norm_num

/-! ### Absolute convergence of the quotient coefficients -/

lemma summable_truncatedBy_norm_le_two {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    {a : ℕ → ℂ} (hp0 : ∀ p : ℕ, Nat.Prime p → a p = 0)
    (ha2 : ∀ p : ℕ, Nat.Prime p → ∀ e : ℕ, 1 ≤ e → ‖a (p ^ e)‖ ≤ 2)
    {s : ℝ} (hs : 0 < s) :
    Summable (fun n : ℕ => ‖truncatedBy P a n‖ * (n : ℝ) ^ (-s)) ∧
      ∑' n : ℕ, ‖truncatedBy P a n‖ * (n : ℝ) ^ (-s) ≤
        ∏ p ∈ P, (1 + 2 * ((p : ℝ) ^ (-s)) ^ 2 * (1 - (p : ℝ) ^ (-s))⁻¹) := by
  classical
  revert hP
  refine Finset.induction_on P ?base ?step
  · intro hP
    have hzero : ∀ n : ℕ, n ≠ 1 →
        ‖truncatedBy (∅ : Finset ℕ) a n‖ * (n : ℝ) ^ (-s) = 0 := by
      intro n hn1
      by_cases hn0 : n = 0
      · subst hn0
        simp [truncatedBy_zero]
      · have hne' : n.primeFactors ≠ ∅ := by
          intro hempty
          rcases (Nat.primeFactors_eq_empty.mp hempty) with h | h
          · exact hn0 h
          · exact hn1 h
        obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hne'
        have hz : truncatedBy (∅ : Finset ℕ) a n = 0 :=
          truncatedBy_eq_zero_of_not_smooth ∅ a (Or.inr ⟨p, hp, by simp⟩)
        simp [hz]
    refine ⟨summable_of_ne_finset_zero (s := ({1} : Finset ℕ)) (by
      intro n hn
      exact hzero n (by simpa using hn)), ?_⟩
    rw [Finset.prod_empty]
    have hsum_eq : ∑' n : ℕ, ‖truncatedBy (∅ : Finset ℕ) a n‖ * (n : ℝ) ^ (-s) = 1 := by
      rw [tsum_eq_single 1 (fun n hn => hzero n hn)]
      simp [truncatedBy_one]
    rw [hsum_eq]
  · intro q P hqP ih hP
    have hq : Nat.Prime q := hP q (Finset.mem_insert_self q P)
    have hP' : ∀ p ∈ P, Nat.Prime p := fun p hp => hP p (Finset.mem_insert_of_mem hp)
    obtain ⟨hFsum, hFbound⟩ := ih hP'
    let F : ℕ → ℝ := fun m => ‖truncatedBy P a m‖ * (m : ℝ) ^ (-s)
    let L : ℕ → ℂ := fun e => if e = 0 then 1 else a (q ^ e)
    let G : ℕ → ℝ := fun e => ‖L e‖ * (((q ^ e : ℕ) : ℝ) ^ (-s))
    let H : ℕ → ℝ := fun n => ‖truncatedBy (insert q P) a n‖ * (n : ℝ) ^ (-s)
    let r : ℝ := (q : ℝ) ^ (-s)
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
    have hq1 : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
    have hr0 : 0 ≤ r := Real.rpow_nonneg hq0.le _
    have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq1 (by linarith)
    have hqpow : ∀ e : ℕ, (((q ^ e : ℕ) : ℝ) ^ (-s)) = r ^ e := by
      intro e
      rw [Nat.cast_pow]
      have hq_nonneg : (0 : ℝ) ≤ (q : ℝ) := hq0.le
      rw [← Real.rpow_natCast (q : ℝ), ← Real.rpow_mul hq_nonneg, mul_comm,
        Real.rpow_mul hq_nonneg, Real.rpow_natCast]
    have hG_bound : ∀ e : ℕ,
        G e ≤ (if e = 0 then (1 : ℝ) else 0) + (if e ≤ 1 then 0 else 2 * r ^ e) := by
      intro e
      dsimp only [G, L]
      rcases e with _ | _ | e
      · simp [hqpow]
      · simp [hp0 q hq]
      · have h1 : ‖a (q ^ (e + 2))‖ ≤ 2 := ha2 q hq (e + 2) (by omega)
        have h2 : 0 ≤ ((q ^ (e + 2) : ℕ) : ℝ) ^ (-s) :=
          Real.rpow_nonneg (Nat.cast_nonneg _) _
        calc
          ‖a (q ^ (e + 2))‖ * (((q ^ (e + 2) : ℕ) : ℝ) ^ (-s))
              ≤ 2 * (((q ^ (e + 2) : ℕ) : ℝ) ^ (-s)) :=
                mul_le_mul_of_nonneg_right h1 h2
          _ = 2 * r ^ (e + 2) := by rw [hqpow]
          _ = (if (e + 2) = 0 then (1 : ℝ) else 0) +
                (if e + 2 ≤ 1 then 0 else 2 * r ^ (e + 2)) := by simp
    have hdom_sum : Summable (fun e : ℕ =>
        (if e = 0 then (1 : ℝ) else 0) + (if e ≤ 1 then 0 else 2 * r ^ e)) := by
      have h1 : Summable (fun e : ℕ => (if e = 0 then (1 : ℝ) else 0)) :=
        summable_of_ne_finset_zero (s := ({0} : Finset ℕ)) (by intro e he; simp at he; simp [he])
      have h2 : Summable (fun e : ℕ => if e ≤ 1 then (0 : ℝ) else 2 * r ^ e) := by
        refine Summable.of_nonneg_of_le (fun e => by split_ifs <;> positivity) (fun e => ?_)
          ((summable_geometric_of_lt_one hr0 hr1).mul_left 2)
        split_ifs with he
        · exact mul_nonneg (by norm_num) (pow_nonneg hr0 e)
        · exact le_rfl
      exact h1.add h2
    have hG_nonneg : ∀ e, 0 ≤ G e := fun e =>
      mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hGsum : Summable G :=
      Summable.of_nonneg_of_le hG_nonneg hG_bound hdom_sum
    have hGtsum : ∑' e : ℕ, G e ≤ 1 + 2 * r ^ 2 * (1 - r)⁻¹ := by
      have hBsum : Summable (fun e : ℕ =>
          (if e = 0 then (1 : ℝ) else 0) + (if e ≤ 1 then 0 else 2 * r ^ e)) := hdom_sum
      have h1 : ∑' e : ℕ, G e ≤ ∑' e : ℕ,
          ((if e = 0 then (1 : ℝ) else 0) + (if e ≤ 1 then 0 else 2 * r ^ e)) :=
        tsum_le_tsum hG_bound hGsum hBsum
      have hsplit := sum_add_tsum_nat_add 2 hBsum
      have hB0 : (fun e : ℕ => (if e = 0 then (1 : ℝ) else 0) +
          (if e ≤ 1 then 0 else 2 * r ^ e)) 0 = 1 := by simp
      have hB1 : (fun e : ℕ => (if e = 0 then (1 : ℝ) else 0) +
          (if e ≤ 1 then 0 else 2 * r ^ e)) 1 = 0 := by simp
      let B : ℕ → ℝ := fun e => (if e = 0 then (1 : ℝ) else 0) +
          (if e ≤ 1 then 0 else 2 * r ^ e)
      have htail : ∑' e : ℕ, B (e + 2) = 2 * r ^ 2 * (1 - r)⁻¹ := by
        have hfun : (fun e : ℕ => B (e + 2)) = fun e : ℕ => 2 * r ^ 2 * r ^ e := by
          funext e
          dsimp only [B]
          have h1 : e + 2 ≠ 0 := by omega
          have h2 : ¬ (e + 2 ≤ 1) := by omega
          simp [h1, h2, pow_add]
          ring
        rw [hfun, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
      have hB_tsum : ∑' e : ℕ, B e = 1 + 2 * r ^ 2 * (1 - r)⁻¹ := by
        have hsp := sum_add_tsum_nat_add 2 hBsum
        have hrange : ∑ i ∈ Finset.range 2, B i = 1 := by
          rw [Finset.sum_range_succ, Finset.sum_range_one]
          dsimp only [B]
          norm_num
        rw [← hsp, hrange, htail]
      exact h1.trans (le_of_eq hB_tsum)
    -- now the insertion reindexing
    let D : Set (ℕ × ℕ) := {x | x.1 ≠ 0 ∧ ¬ q ∣ x.1}
    let gg : D → ℕ := fun x => x.1.1 * q ^ x.1.2
    have hfac_q_of_prod : ∀ (m a : ℕ), m ≠ 0 → ¬ q ∣ m →
        (m * q ^ a).factorization q = a := by
      intro m a hm hqm
      rw [Nat.factorization_mul hm (pow_ne_zero a hq.ne_zero), Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hqm, zero_add, factorization_prime_pow_self hq]
    have hgg_inj : Function.Injective gg := by
      intro x y hxy
      have hx0 : x.1.1 ≠ 0 := x.2.1
      have hxa : ¬ q ∣ x.1.1 := x.2.2
      have hy0 : y.1.1 ≠ 0 := y.2.1
      have hya : ¬ q ∣ y.1.1 := y.2.2
      have ha : x.1.2 = y.1.2 := by
        rw [← hfac_q_of_prod x.1.1 x.1.2 hx0 hxa,
          ← hfac_q_of_prod y.1.1 y.1.2 hy0 hya]
        exact congrArg (fun n : ℕ => n.factorization q) hxy
      have hm : x.1.1 = y.1.1 := by
        have hqpowpos : 0 < q ^ x.1.2 := pow_pos hq.pos _
        have h := hxy
        change x.1.1 * q ^ x.1.2 = y.1.1 * q ^ y.1.2 at h
        rw [← ha] at h
        exact Nat.eq_of_mul_eq_mul_right hqpowpos h
      exact Subtype.ext (Prod.ext hm ha)
    have hrel : ∀ x : D, F x.1.1 * G x.1.2 = H (gg x) := by
      intro x
      obtain ⟨⟨m, e⟩, hm0, hqm⟩ := x
      dsimp only [F, G, H, gg, L]
      rw [truncatedBy_insert_mul hq hqP a hm0 hqm, norm_mul, Nat.cast_mul,
        Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg (q ^ e))]
      ring_nf
    have hsupp : Function.support H ⊆ Set.range gg := by
      intro n hn
      have hne : H n ≠ 0 := hn
      dsimp only [H] at hne
      by_cases hn0 : n = 0
      · subst hn0
        simp [truncatedBy_zero] at hne
      · have hTne : truncatedBy (insert q P) a n ≠ 0 := by
          intro h
          simp [h] at hne
        have hsmooth := (truncatedBy_ne_zero_smooth hTne).2
        let m := n / q ^ n.factorization q
        have hm0 : m ≠ 0 := div_prime_pow_factorization_ne_zero hq hn0
        have hqm : ¬ q ∣ m := not_dvd_div_prime_pow_factorization hq hn0
        refine ⟨⟨(m, n.factorization q), hm0, hqm⟩, ?_⟩
        show n / q ^ n.factorization q * q ^ n.factorization q = n
        exact mul_prime_pow_factorization_decomp hq hn0
    have hFGsum : Summable (fun x : ℕ × ℕ => F x.1 * G x.2) :=
      Summable.mul_of_nonneg hFsum hGsum
        (fun _ => mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        (fun _ => hG_nonneg _)
    have hDsum : Summable (fun x : D => F x.1.1 * G x.1.2) := hFGsum.subtype D
    have hDsum' : Summable (fun x : D => H (gg x)) := by
      refine hDsum.congr fun x => ?_
      exact hrel x
    have hsumH : Summable H :=
      (Function.Injective.summable_iff hgg_inj (by
        intro n hn
        by_contra hne
        exact hn (hsupp hne))).mp hDsum'
    refine ⟨hsumH, ?_⟩
    have htsum_eq : ∑' n : ℕ, H n = ∑' x : D, F x.1.1 * G x.1.2 := by
      have h1 : ∑' x : D, H (gg x) = ∑' n : ℕ, H n :=
        Function.Injective.tsum_eq hgg_inj hsupp
      rw [← h1]
      exact tsum_congr (fun x => (hrel x).symm)
    rw [htsum_eq]
    have hDle : ∑' x : D, F x.1.1 * G x.1.2 ≤ ∑' x : ℕ × ℕ, F x.1 * G x.2 := by
      rw [tsum_subtype D (fun x : ℕ × ℕ => F x.1 * G x.2)]
      refine tsum_le_tsum (fun x => ?_) (hFGsum.indicator D) hFGsum
      by_cases hx : x ∈ D
      · simp [hx]
      · simp [hx]
        exact mul_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
          (hG_nonneg x.2)
    have hprod : (∑' m : ℕ, F m) * ∑' e : ℕ, G e = ∑' x : ℕ × ℕ, F x.1 * G x.2 := by
      refine tsum_mul_tsum_of_summable_norm ?_ ?_
      · refine hFsum.congr fun m => ?_
        rw [Real.norm_of_nonneg]
        exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg m) _)
      · refine hGsum.congr fun e => ?_
        rw [Real.norm_of_nonneg]
        exact hG_nonneg e
    refine le_trans hDle ?_
    rw [← hprod]
    have hF_nonneg : 0 ≤ ∑' m : ℕ, F m := tsum_nonneg fun m =>
      mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg m) _)
    have hG_nonneg_tsum : 0 ≤ ∑' e : ℕ, G e := tsum_nonneg hG_nonneg
    have hprod_nonneg : 0 ≤ ∏ p ∈ P, (1 + 2 * ((p : ℝ) ^ (-s)) ^ 2 * (1 - (p : ℝ) ^ (-s))⁻¹) := by
      refine Finset.prod_nonneg fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP' p hp).two_le
      have hps : 0 < (p : ℝ) ^ (-s) := Real.rpow_pos_of_pos (by linarith) _
      have hplt : (p : ℝ) ^ (-s) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
      have hinv : 0 ≤ (1 - (p : ℝ) ^ (-s))⁻¹ := inv_nonneg.mpr (by linarith)
      positivity
    calc
      (∑' m : ℕ, F m) * ∑' e : ℕ, G e
          ≤ (∏ p ∈ P, (1 + 2 * ((p : ℝ) ^ (-s)) ^ 2 * (1 - (p : ℝ) ^ (-s))⁻¹)) * ∑' e : ℕ, G e :=
            mul_le_mul_of_nonneg_right hFbound hG_nonneg_tsum
      _ ≤ (∏ p ∈ P, (1 + 2 * ((p : ℝ) ^ (-s)) ^ 2 * (1 - (p : ℝ) ^ (-s))⁻¹)) *
            (1 + 2 * r ^ 2 * (1 - r)⁻¹) :=
            mul_le_mul_of_nonneg_left hGtsum hprod_nonneg
      _ = ∏ p ∈ insert q P, (1 + 2 * ((p : ℝ) ^ (-s)) ^ 2 * (1 - (p : ℝ) ^ (-s))⁻¹) := by
            rw [Finset.prod_insert hqP]
            simp only [r]
            ring

lemma cHa_zero (f : ℕ → ℂ) (x : ℝ) : cHa f x 0 = 0 := by
  simp [cHa]

lemma cHa_one {f : ℕ → ℂ} (hf : IsMultiplicative f) (x : ℝ) : cHa f x 1 = 1 := by
  have hmul := cHa_isMultiplicative hf x
  exact hmul.1

lemma cHa_prime_pow_eq_zero_of_not_mem (f : ℕ → ℂ) (x : ℝ) {p : ℕ} (hp : p.Prime)
    {e : ℕ} (he : 1 ≤ e) (hpP : p ∉ halaszPrimes x) : cHa f x (p ^ e) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
  rw [cHa_prime_pow f x hp k]
  have h1 : cFt f x (p ^ (k + 1)) = 0 := by
    rw [cFt_prime_pow f x hp (Nat.succ_ne_zero k), if_neg hpP]
  have h2 : cGt f x p = 0 := by rw [cGt_prime f x hp, if_neg hpP]
  rw [h1, h2, zero_mul, sub_zero]

lemma cHa_eq_truncatedBy {f : ℕ → ℂ} (hf : IsMultiplicative f) (x : ℝ) (n : ℕ) :
    truncatedBy (halaszPrimes x) (fun k => cHa f x k) n = cHa f x n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [truncatedBy_zero, cHa_zero]
  rcases eq_or_ne n 1 with rfl | hn1
  · rw [truncatedBy_one, cHa_one hf x]
  have hn1le : 1 ≤ n := by omega
  have hP : ∀ p ∈ n.primeFactors, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors hp
  by_cases hsm : ∀ p ∈ n.primeFactors, p ∈ halaszPrimes x
  · rw [truncatedBy_eq_of_smooth _ _ hn0 hsm]
    have hmult := cHa_isMultiplicative_fun hf x
    rw [multiplicative_prod_primeFactors hmult hn1le]
  · have hbad : ∃ p ∈ n.primeFactors, p ∉ halaszPrimes x := by
      by_contra hcon
      push_neg at hcon
      exact hsm hcon
    obtain ⟨p, hp, hpP⟩ := hbad
    have htr : truncatedBy (halaszPrimes x) (fun k => cHa f x k) n = 0 := by
      refine truncatedBy_eq_zero_of_not_smooth _ _ (Or.inr ⟨p, hp, hpP⟩)
    rw [htr]
    have hmult := cHa_isMultiplicative_fun hf x
    have hprod := multiplicative_prod_primeFactors hmult hn1le
    rw [hprod]
    have hk : n.factorization p ≠ 0 := by
      have : p ∈ n.factorization.support := by
        rwa [Nat.support_factorization]
      exact Finsupp.mem_support_iff.mp this
    have he : 1 ≤ n.factorization p := Nat.one_le_iff_ne_zero.mpr hk
    exact (Finset.prod_eq_zero (f := fun p => cHa f x (p ^ n.factorization p)) hp
      (cHa_prime_pow_eq_zero_of_not_mem f x
        (Nat.prime_of_mem_primeFactors hp) he hpP)).symm

lemma local_factor_c_le_exp_five {p : ℕ} (hp : Nat.Prime p) :
    1 + 2 * ((p : ℝ) ^ (-(3 / 4 : ℝ))) ^ 2 * (1 - (p : ℝ) ^ (-(3 / 4 : ℝ)))⁻¹ ≤
      Real.exp (5 * (p : ℝ) ^ (-(3 / 2 : ℝ))) := by
  let r : ℝ := (p : ℝ) ^ (-(3 / 4 : ℝ))
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hr0 : 0 ≤ r := Real.rpow_nonneg hp0.le _
  have hr35 : r ≤ 3 / 5 := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by norm_num) ?_
    have h1 : r ^ 4 = (p : ℝ) ^ (-3 : ℝ) := by
      dsimp [r]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
      norm_num
    have h2 : (p : ℝ) ^ (-3 : ℝ) ≤ (2 : ℝ) ^ (-3 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by norm_num)
    have h3 : (2 : ℝ) ^ (-3 : ℝ) = 1 / 8 := by
      rw [Real.rpow_neg (by norm_num), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
      norm_num
    rw [h1]
    refine le_trans h2 ?_
    rw [h3]
    norm_num
  have hr1 : r < 1 := by linarith
  have h4 : (1 - r)⁻¹ ≤ 5 / 2 := by
    have h5 : (2 / 5 : ℝ) ≤ 1 - r := by linarith
    have h6 := inv_anti₀ (by norm_num : (0 : ℝ) < 2 / 5) h5
    refine le_trans h6 ?_
    norm_num
  have h5 : 2 * (1 - r)⁻¹ ≤ 5 := by linarith
  have h6 : 2 * r ^ 2 * (1 - r)⁻¹ ≤ 5 * r ^ 2 := by nlinarith [sq_nonneg r]
  have h7 : r ^ 2 = (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
    norm_num
  have h8 := Real.add_one_le_exp (5 * r ^ 2)
  calc
    1 + 2 * ((p : ℝ) ^ (-(3 / 4 : ℝ))) ^ 2 * (1 - (p : ℝ) ^ (-(3 / 4 : ℝ)))⁻¹
        = 1 + 2 * r ^ 2 * (1 - r)⁻¹ := by rfl
    _ ≤ 1 + 5 * r ^ 2 := by linarith
    _ ≤ Real.exp (5 * r ^ 2) := by linarith [h8]
    _ = Real.exp (5 * (p : ℝ) ^ (-(3 / 2 : ℝ))) := by rw [h7]

lemma Ha_sum_le_complex :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℕ → ℂ, IsMultiplicative f →
      (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) → ∀ x : ℝ,
      Summable (fun n : ℕ => ‖cHa f x n‖ * (n : ℝ) ^ (-(3 / 4 : ℝ))) ∧
      ∑' n : ℕ, ‖cHa f x n‖ * (n : ℝ) ^ (-(3 / 4 : ℝ)) ≤ C := by
  let C3 : ℝ := ∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ))
  have hC3sum : Summable (fun n : ℕ => (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
    refine Real.summable_nat_rpow.mpr ?_
    norm_num
  have hC3nonneg : 0 ≤ C3 := tsum_nonneg fun n =>
    Real.rpow_nonneg (Nat.cast_nonneg n) _
  refine ⟨Real.exp (5 * C3), Real.exp_pos _, fun f hf hf1 x => ?_⟩
  have hP : ∀ p ∈ halaszPrimes x, Nat.Prime p := fun p hp => (mem_halaszPrimes.mp hp).1
  have hp0 : ∀ p : ℕ, Nat.Prime p → (fun k => cHa f x k) p = 0 :=
    fun p hp => (norm_cHa_prime_pow hf hf1 x hp 0).2
  have ha2 : ∀ p : ℕ, Nat.Prime p → ∀ e : ℕ, 1 ≤ e →
      ‖(fun k => cHa f x k) (p ^ e)‖ ≤ 2 := by
    intro p hp e he
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
    exact (norm_cHa_prime_pow hf hf1 x hp k).1
  obtain ⟨hsumT, hboundT⟩ := summable_truncatedBy_norm_le_two hP hp0 ha2
    (s := (3 / 4 : ℝ)) (by norm_num)
  have heq : (fun n : ℕ => ‖cHa f x n‖ * (n : ℝ) ^ (-(3 / 4 : ℝ))) =
      (fun n : ℕ => ‖truncatedBy (halaszPrimes x) (fun k => cHa f x k) n‖ *
        (n : ℝ) ^ (-(3 / 4 : ℝ))) := by
    funext n
    rw [cHa_eq_truncatedBy hf x n]
  have hsum : Summable (fun n : ℕ => ‖cHa f x n‖ * (n : ℝ) ^ (-(3 / 4 : ℝ))) := by
    rw [heq]
    exact hsumT
  refine ⟨hsum, ?_⟩
  have htsum_eq : ∑' n : ℕ, ‖cHa f x n‖ * (n : ℝ) ^ (-(3 / 4 : ℝ)) =
      ∑' n : ℕ, ‖truncatedBy (halaszPrimes x) (fun k => cHa f x k) n‖ *
        (n : ℝ) ^ (-(3 / 4 : ℝ)) := by rw [heq]
  rw [htsum_eq]
  refine le_trans hboundT ?_
  have hprod_le : ∏ p ∈ halaszPrimes x,
      (1 + 2 * ((p : ℝ) ^ (-(3 / 4 : ℝ))) ^ 2 * (1 - (p : ℝ) ^ (-(3 / 4 : ℝ)))⁻¹) ≤
      ∏ p ∈ halaszPrimes x, Real.exp (5 * (p : ℝ) ^ (-(3 / 2 : ℝ))) := by
    refine Finset.prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
    · have hp' := hP p hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp'.two_le
      have hps : 0 < (p : ℝ) ^ (-(3 / 4 : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
      have hplt : (p : ℝ) ^ (-(3 / 4 : ℝ)) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by norm_num)
      have hinv : 0 ≤ (1 - (p : ℝ) ^ (-(3 / 4 : ℝ)))⁻¹ := inv_nonneg.mpr (by linarith)
      positivity
    · exact local_factor_c_le_exp_five (hP p hp)
  refine le_trans hprod_le ?_
  rw [← Real.exp_sum]
  refine Real.exp_le_exp.mpr ?_
  have hsum_le : ∑ p ∈ halaszPrimes x, (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤ C3 :=
    sum_le_tsum _ (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) _) hC3sum
  rw [show (∑ p ∈ halaszPrimes x, 5 * (p : ℝ) ^ (-(3 / 2 : ℝ))) =
      5 * ∑ p ∈ halaszPrimes x, (p : ℝ) ^ (-(3 / 2 : ℝ)) by
    rw [Finset.mul_sum]]
  nlinarith [hsum_le]
open LSeries.notation in
lemma conv_cHa_cGt (f : ℕ → ℂ) (x : ℝ) : (⇑(cHa f x) ⍟ cGt f x) = cFt f x := by
  funext n
  rw [LSeries.convolution_def]
  have h := congrArg (fun F : ArithmeticFunction ℂ => F n) (cHa_mul_cGa f x)
  simp only [ArithmeticFunction.mul_apply] at h
  exact h

/-- `c(n) = g(n) Λ(n)`. -/
def ccf (f : ℕ → ℂ) (x : ℝ) (n : ℕ) : ℂ := cGt f x n * (ArithmeticFunction.vonMangoldt n : ℂ)

lemma norm_ccf_le {f : ℕ → ℂ} (hf01 : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) (x : ℝ) (n : ℕ) :
    ‖ccf f x n‖ ≤ Real.log n := by
  rw [ccf, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  refine le_trans (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg
    (le_trans (norm_cGt_le_W hf01 x n) (W_le_one x n)))
    ArithmeticFunction.vonMangoldt_le_log

open LSeries.notation in
lemma conv_ccf_cGt (f : ℕ → ℂ) (x : ℝ) : (ccf f x ⍟ cGt f x) = LSeries.logMul (cGt f x) := by
  funext n
  rw [LSeries.convolution_def]
  show ∑ p ∈ n.divisorsAntidiagonal, ccf f x p.1 * cGt f x p.2 = Complex.log n * cGt f x n
  have e : ∑ p ∈ n.divisorsAntidiagonal, ccf f x p.1 * cGt f x p.2 =
      (∑ d ∈ n.divisors, (ArithmeticFunction.vonMangoldt d : ℂ)) * cGt f x n := by
    rw [Finset.sum_mul, ← Nat.sum_divisorsAntidiagonal
      (fun a _ => (ArithmeticFunction.vonMangoldt a : ℂ) * cGt f x n)]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' := Nat.mem_divisorsAntidiagonal.mp hp
    have h0 : p.1 * p.2 ≠ 0 := by
      rw [hp'.1]
      exact hp'.2
    have h1 : p.1 ≠ 0 := left_ne_zero_of_mul h0
    have h2 : p.2 ≠ 0 := right_ne_zero_of_mul h0
    rw [ccf, mul_right_comm, ← cGt_mul f x h1 h2, hp'.1, mul_comm]
  rw [e, ← Complex.ofReal_sum, ArithmeticFunction.vonMangoldt_sum, ← Complex.natCast_log]

lemma summable_cHa (f : ℕ → ℂ) (x : ℝ)
    (hH : Summable (fun n : ℕ => ‖cHa f x n‖ * (n : ℝ) ^ (-(3 / 4) : ℝ))) (s : ℂ)
    (hs : 3 / 4 ≤ s.re) : LSeriesSummable (⇑(cHa f x)) s := by
  refine LSeriesSummable_of_norm_le _ s _ hH
    (fun n => mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) _))
    fun n hn => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.pos_of_ne_zero hn) (by linarith)

open LSeries.notation in
lemma deriv_formula_c {f : ℕ → ℂ} (hf1 : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) (x : ℝ)
    (hH : Summable (fun n : ℕ => ‖cHa f x n‖ * (n : ℝ) ^ (-(3 / 4) : ℝ))) {s : ℂ}
    (hs : 1 < s.re) :
    deriv (halaszEulerProduct f x) s =
      -(LSeries (LSeries.logMul (⇑(cHa f x))) s) * LSeries (cGt f x) s -
        LSeries (cFt f x) s * LSeries (ccf f x) s := by
  have hF : ∀ z : ℂ, 0 < z.re →
      halaszEulerProduct f x z = LSeries (cFt f x) z := fun z hz => by
    rw [halaszEulerProduct_eq_dirichletSeries hf1 x hz, LSeries_eq_genDS _ (cFt_zero f x)]
    rfl
  have hHs : ∀ z : ℂ, 3 / 4 ≤ z.re → LSeriesSummable (⇑(cHa f x)) z := summable_cHa f x hH
  have hGs : ∀ z : ℂ, 0 < z.re → LSeriesSummable (cGt f x) z :=
    fun z hz => summable_of_W _ x (norm_cGt_le_W hf1 x) z hz
  have hFG : ∀ z : ℂ, 3 / 4 < z.re →
      LSeries (cFt f x) z = LSeries (⇑(cHa f x)) z * LSeries (cGt f x) z := fun z hz => by
    rw [← conv_cHa_cGt f x, LSeries_convolution' (hHs z hz.le) (hGs z (by linarith))]
  have habsH : LSeries.abscissaOfAbsConv (⇑(cHa f x)) < s.re :=
    abscissa_le_of _ (3 / 4) (fun y hy => hHs y (by rw [Complex.ofReal_re]; exact hy.le))
      (by linarith)
  have habsG : LSeries.abscissaOfAbsConv (cGt f x) < s.re :=
    abscissa_le_of _ 0 (fun y hy => hGs y (by rw [Complex.ofReal_re]; exact hy)) (by linarith)
  have hopen : IsOpen {z : ℂ | 3 / 4 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hmem : s ∈ {z : ℂ | 3 / 4 < z.re} := by
    show 3 / 4 < s.re
    linarith
  have heq : halaszEulerProduct f x =ᶠ[𝓝 s]
      fun z => LSeries (⇑(cHa f x)) z * LSeries (cGt f x) z := by
    refine Filter.eventuallyEq_of_mem (hopen.mem_nhds hmem) fun z hz => ?_
    have hz' : 3 / 4 < z.re := hz
    rw [hF z (by linarith), hFG z hz']
  have hd := (LSeries_hasDerivAt habsH).mul (LSeries_hasDerivAt habsG)
  rw [heq.deriv_eq, hd.deriv, hFG s (by linarith)]
  have hc : LSeriesSummable (ccf f x) s := by
    have hsum := summable_log_rpow s.re hs
    refine LSeriesSummable_of_norm_le _ s _ hsum
      (fun n => mul_nonneg (Real.log_natCast_nonneg n)
        (Real.rpow_nonneg (Nat.cast_nonneg n) _))
      fun n _ => mul_le_mul_of_nonneg_right (norm_ccf_le hf1 x n)
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hGlog : LSeries (LSeries.logMul (cGt f x)) s =
      LSeries (ccf f x) s * LSeries (cGt f x) s := by
    rw [← conv_ccf_cGt f x, LSeries_convolution' hc (hGs s (by linarith))]
  rw [hGlog]
  ring

lemma norm_ccf_le_vonMangoldt {f : ℕ → ℂ} (hf01 : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) (x : ℝ)
    (n : ℕ) : ‖ccf f x n‖ ≤ ArithmeticFunction.vonMangoldt n := by
  rw [ccf, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg
    (le_trans (norm_cGt_le_W hf01 x n) (W_le_one x n))

lemma norm_sum_ccf_le {f : ℕ → ℂ} (hf01 : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) (x : ℝ) (M : ℕ)
    (hM : 1 ≤ M) : ‖∑ n ∈ Finset.Icc 1 M, ccf f x n‖ ≤
      psi (min M ⌊x⌋₊) + Real.sqrt M * Real.log M := by
  refine le_trans (norm_sum_le _ _) ?_
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 M) Nat.Prime]
  refine add_le_add ?_ (le_trans (Finset.sum_le_sum fun n _ => norm_ccf_le_vonMangoldt hf01 x n)
    (sum_vonMangoldt_composite M hM))
  have e : ∑ n ∈ (Finset.Icc 1 M).filter Nat.Prime, ‖ccf f x n‖ =
      ∑ n ∈ (Finset.Icc 1 (min M ⌊x⌋₊)).filter Nat.Prime, ‖ccf f x n‖ := by
    symm
    refine Finset.sum_subset (fun n hn => ?_) (fun n hn hn' => ?_)
    · simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      exact ⟨⟨hn.1.1, le_trans hn.1.2 (min_le_left _ _)⟩, hn.2⟩
    · simp only [Finset.mem_filter, Finset.mem_Icc] at hn hn'
      have h0 : ¬ (n : ℝ) ≤ x := fun h =>
        hn' ⟨⟨hn.1.1, le_min hn.1.2 (Nat.le_floor h)⟩, hn.2⟩
      rw [ccf, cGt_prime f x hn.2, if_neg (fun h => h0 (mem_halaszPrimes.mp h).2), zero_mul,
        norm_zero]
  rw [e]
  refine le_trans (Finset.sum_le_sum fun n _ => norm_ccf_le_vonMangoldt hf01 x n) ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
lemma Q_bound_complex : ∃ CQ : ℝ, 0 < CQ ∧ ∀ f : ℕ → ℂ,
    (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) → ∀ x α : ℝ, 3 ≤ x → 0 < α →
      (∀ N : ℕ, ∑ M ∈ Finset.Ico 1 N, ‖∑ n ∈ Finset.Icc 1 M, ccf f x n‖ ^ 2 *
          (M : ℝ) ^ (-(2 * (1 + α) + 1)) ≤ (1 - x ^ (-(2 * α))) / (2 * α) + CQ) ∧
      Tendsto (fun N : ℕ => ‖∑ n ∈ Finset.Icc 1 N, ccf f x n‖ ^ 2 *
          (N : ℝ) ^ (-(2 * (1 + α)))) atTop (𝓝 0) := by
  obtain ⟨Cp, hCp, hpsi⟩ := psi_bound
  set C5 : ℝ := 2 * Cp + 4 * Cp ^ 2 with hC5
  have hC50 : 0 ≤ C5 := by positivity
  have hS1 := S1_nonneg
  have hS2 := S2_nonneg
  refine ⟨3 / 2 + 5 * C5 + 2 * (1 + 4 * Cp) * S1 + S2, by positivity,
    fun f hf01 x α hx hα => ?_⟩
  set X := ⌊x⌋₊ with hXd
  have hX3 : 3 ≤ X := Nat.le_floor (by exact_mod_cast hx)
  have hXx : (X : ℝ) ≤ x := Nat.floor_le (by linarith)
  -- the size of `ψ(min M X) / M`
  have ha1 : ∀ M : ℕ, 1 ≤ M → psi (min M X) / M ≤ 1 + 4 * Cp := by
    intro M hM
    have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
    rw [div_le_iff₀ hM0]
    refine le_trans (hpsi _) ?_
    rw [mul_comm (1 + 4 * Cp)]
    refine mul_le_mul (by exact_mod_cast min_le_left M X)
      (add_le_add le_rfl (div_log_sq_le hCp.le _)) ?_ hM0.le
    exact add_nonneg zero_le_one (div_nonneg hCp.le (sq_nonneg _))
  have ha0 : ∀ M : ℕ, 0 ≤ psi (min M X) / M := fun M =>
    div_nonneg (psi_nonneg _) (Nat.cast_nonneg M)
  have hsq : ∀ k : ℕ, (psi k / k) ^ 2 ≤ 1 + C5 / Real.log k ^ 2 := by
    intro k
    have h0 : 0 ≤ psi k / k := div_nonneg (psi_nonneg _) (Nat.cast_nonneg k)
    set e := Cp / Real.log k ^ 2 with he
    have he0 : 0 ≤ e := div_nonneg hCp.le (sq_nonneg _)
    have h1 : psi k / k ≤ 1 + e := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [Nat.cast_zero, div_zero]
        linarith
      rw [div_le_iff₀ (by exact_mod_cast hk), mul_comm]
      exact hpsi k
    have h2 : e ^ 2 ≤ 4 * Cp ^ 2 / Real.log k ^ 2 := by
      have h3 := mul_le_mul_of_nonneg_right (div_log_sq_le hCp.le k) he0
      rw [← he, ← sq] at h3
      refine le_trans h3 (le_of_eq ?_)
      rw [he]
      ring
    have h4 : C5 / Real.log k ^ 2 = 2 * e + 4 * Cp ^ 2 / Real.log k ^ 2 := by
      rw [hC5, he]
      ring
    refine le_trans (pow_le_pow_left₀ h0 h1 2) ?_
    rw [h4]
    nlinarith
  have hPhi : ∀ M : ℕ, 1 ≤ M → ‖∑ n ∈ Finset.Icc 1 M, ccf f x n‖ ≤
      (M : ℝ) * (psi (min M X) / M + Real.log M / Real.sqrt M) := by
    intro M hM
    have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
    refine le_trans (norm_sum_ccf_le hf01 x M hM) (le_of_eq ?_)
    have hs0 : Real.sqrt M ≠ 0 := (Real.sqrt_pos.mpr hM0).ne'
    have hss := Real.mul_self_sqrt hM0.le
    have h1 : (M : ℝ) * (Real.log M / Real.sqrt M) = Real.sqrt M * Real.log M := by
      rw [mul_div_assoc', div_eq_iff hs0]
      linear_combination -(Real.log M) * hss
    rw [mul_add, h1, mul_div_cancel₀ _ hM0.ne', hXd]
  refine ⟨fun N => ?_, ?_⟩
  · have hterm : ∀ M ∈ Finset.Ico 1 N, ‖∑ n ∈ Finset.Icc 1 M, ccf f x n‖ ^ 2 *
          (M : ℝ) ^ (-(2 * (1 + α) + 1)) ≤
        (psi (min M X) / M) ^ 2 * (M : ℝ) ^ (-(1 + 2 * α)) +
          (2 * (1 + 4 * Cp)) * (Real.log M * (M : ℝ) ^ (-(3 / 2) : ℝ)) +
          Real.log M ^ 2 * (M : ℝ) ^ (-2 : ℝ) := by
      intro M hM
      have hM1 : 1 ≤ M := (Finset.mem_Ico.mp hM).1
      have hM0 : (0 : ℝ) < M := by exact_mod_cast hM1
      have hM1' : (1 : ℝ) ≤ M := by exact_mod_cast hM1
      set a := psi (min M X) / M with had
      set b := Real.log M / Real.sqrt M with hbd
      have hb0 : 0 ≤ b := div_nonneg (Real.log_natCast_nonneg M) (Real.sqrt_nonneg _)
      have h1 : ‖∑ n ∈ Finset.Icc 1 M, ccf f x n‖ ^ 2 * (M : ℝ) ^ (-(2 * (1 + α) + 1)) ≤
          (a + b) ^ 2 * (M : ℝ) ^ (-(1 + 2 * α)) := by
        have h2 := pow_le_pow_left₀ (norm_nonneg _) (hPhi M hM1) 2
        refine le_trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hM0.le _))
          (le_of_eq ?_)
        have h3 : (M : ℝ) ^ 2 * (M : ℝ) ^ (-(2 * (1 + α) + 1)) = (M : ℝ) ^ (-(1 + 2 * α)) := by
          rw [← Real.rpow_natCast (M : ℝ) 2, ← Real.rpow_add hM0]
          congr 1
          push_cast
          ring
        rw [mul_pow, mul_right_comm, h3, mul_comm]
      have h4 : (M : ℝ) ^ (-(1 + 2 * α)) ≤ (M : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hM1' (by linarith)
      have hsqrt : Real.sqrt M = (M : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
      have h5 : b * (M : ℝ) ^ (-1 : ℝ) = Real.log M * (M : ℝ) ^ (-(3 / 2) : ℝ) := by
        rw [hbd, hsqrt, div_eq_mul_inv, ← Real.rpow_neg hM0.le, mul_assoc,
          ← Real.rpow_add hM0]
        norm_num
      have h6 : b ^ 2 * (M : ℝ) ^ (-1 : ℝ) = Real.log M ^ 2 * (M : ℝ) ^ (-2 : ℝ) := by
        rw [hbd, div_pow, Real.sq_sqrt hM0.le, div_eq_mul_inv, ← Real.rpow_neg_one, mul_assoc,
          ← Real.rpow_add hM0]
        norm_num
      have h7 : (2 * a * b) * (M : ℝ) ^ (-(1 + 2 * α)) ≤
          (2 * (1 + 4 * Cp)) * (Real.log M * (M : ℝ) ^ (-(3 / 2) : ℝ)) := by
        rw [← h5, ← mul_assoc]
        refine mul_le_mul ?_ h4 (Real.rpow_nonneg hM0.le _) (mul_nonneg (by positivity) hb0)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (ha1 M hM1) (by norm_num)) hb0
      have h8 : b ^ 2 * (M : ℝ) ^ (-(1 + 2 * α)) ≤ Real.log M ^ 2 * (M : ℝ) ^ (-2 : ℝ) := by
        rw [← h6]
        exact mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
      have h9 : (a + b) ^ 2 * (M : ℝ) ^ (-(1 + 2 * α)) =
          a ^ 2 * (M : ℝ) ^ (-(1 + 2 * α)) + (2 * a * b) * (M : ℝ) ^ (-(1 + 2 * α)) +
            b ^ 2 * (M : ℝ) ^ (-(1 + 2 * α)) := by ring
      linarith
    refine le_trans (Finset.sum_le_sum hterm) ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hB1 : ∑ M ∈ Finset.Ico 1 N, Real.log M * (M : ℝ) ^ (-(3 / 2) : ℝ) ≤ S1 :=
      sum_le_tsum _ (fun n _ => mul_nonneg (Real.log_natCast_nonneg n)
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)) summable_S1
    have hB2 : ∑ M ∈ Finset.Ico 1 N, Real.log M ^ 2 * (M : ℝ) ^ (-2 : ℝ) ≤ S2 :=
      sum_le_tsum _ (fun n _ => mul_nonneg (sq_nonneg _)
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)) summable_S2
    set g : ℕ → ℝ := fun M => (psi (min M X) / M) ^ 2 * (M : ℝ) ^ (-(1 + 2 * α)) with hg
    have hg0 : ∀ M, 0 ≤ g M := fun M =>
      mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg M) _)
    set Y := max N X with hY
    have hXY : X ≤ Y := le_max_right _ _
    have hA : ∑ M ∈ Finset.Ico 1 N, g M ≤
        ∑ M ∈ Finset.Icc 1 X, g M + ∑ M ∈ Finset.Ioc X Y, g M := by
      rw [← Finset.sum_union]
      · refine Finset.sum_le_sum_of_subset_of_nonneg (fun M hM => ?_) (fun i _ _ => hg0 i)
        rw [Finset.mem_Ico] at hM
        rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
        have := le_max_left N X
        omega
      · rw [Finset.disjoint_left]
        intro M h1 h2
        rw [Finset.mem_Icc] at h1
        rw [Finset.mem_Ioc] at h2
        omega
    set P : ℝ := (1 - x ^ (-(2 * α))) / (2 * α) with hP
    have hlow : ∑ M ∈ Finset.Icc 1 X, g M ≤ 1 + P + 4 * C5 := by
      have h1 : ∀ M ∈ Finset.Icc 1 X, g M ≤
          (M : ℝ) ^ (-(1 + 2 * α)) + C5 * ((M : ℝ) * Real.log M ^ 2)⁻¹ := by
        intro M hM
        have hM' := Finset.mem_Icc.mp hM
        have hM0 : (0 : ℝ) < M := by exact_mod_cast hM'.1
        have hM1' : (1 : ℝ) ≤ M := by exact_mod_cast hM'.1
        simp only [hg]
        rw [min_eq_left hM'.2]
        refine le_trans (mul_le_mul_of_nonneg_right (hsq M) (Real.rpow_nonneg hM0.le _)) ?_
        rw [add_mul, one_mul]
        refine add_le_add le_rfl ?_
        have h4 : (M : ℝ) ^ (-(1 + 2 * α)) ≤ (M : ℝ)⁻¹ := by
          rw [← Real.rpow_neg_one]
          exact Real.rpow_le_rpow_of_exponent_le hM1' (by linarith)
        refine le_trans (mul_le_mul_of_nonneg_left h4 (div_nonneg hC50 (sq_nonneg _)))
          (le_of_eq ?_)
        rw [mul_inv]
        ring
      refine le_trans (Finset.sum_le_sum h1) ?_
      have hsplit : Finset.Icc 1 X = insert 1 (Finset.Ioc 1 X) := by
        ext n
        simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]
        omega
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have h2 : ∑ M ∈ Finset.Icc 1 X, (M : ℝ) ^ (-(1 + 2 * α)) ≤ 1 + P := by
        rw [hsplit, Finset.sum_insert (by simp), Nat.cast_one, Real.one_rpow]
        refine add_le_add le_rfl ?_
        have h3 := sum_rpow_Ioc (2 * α) (by linarith) 1 X le_rfl (by omega)
        rw [Nat.cast_one, Real.one_rpow] at h3
        refine le_trans h3 ?_
        rw [hP]
        refine div_le_div_of_nonneg_right ?_ (by linarith)
        have h4 : x ^ (-(2 * α)) ≤ (X : ℝ) ^ (-(2 * α)) :=
          Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (by omega : 0 < X)) hXx (by linarith)
        linarith
      have h5 : ∑ M ∈ Finset.Icc 1 X, ((M : ℝ) * Real.log M ^ 2)⁻¹ ≤ 4 := by
        rw [hsplit, Finset.sum_insert (by simp), Nat.cast_one, Real.log_one,
          zero_pow two_ne_zero, mul_zero, inv_zero, zero_add]
        exact sum_inv_log_sq X
      have h6 := mul_le_mul_of_nonneg_left h5 hC50
      linarith
    have hhigh : ∑ M ∈ Finset.Ioc X Y, g M ≤ (1 + C5) / 2 := by
      have hX0 : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
      have hlX : 1 ≤ Real.log X := one_le_log_of_three_le (by exact_mod_cast hX3)
      have hCX : (psi X / X) ^ 2 ≤ 1 + C5 := by
        refine le_trans (hsq X) (add_le_add le_rfl ?_)
        have h1 : (1 : ℝ) ≤ Real.log X ^ 2 := one_le_pow₀ hlX
        rw [div_le_iff₀ (by linarith)]
        exact le_mul_of_one_le_right hC50 h1
      have h1 : ∀ M ∈ Finset.Ioc X Y, g M =
          (psi X / X) ^ 2 * (X : ℝ) ^ 2 * (M : ℝ) ^ (-(1 + (2 + 2 * α))) := by
        intro M hM
        have hM' := Finset.mem_Ioc.mp hM
        have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
        simp only [hg]
        rw [min_eq_right hM'.1.le]
        have h2 : (M : ℝ) ^ (-(1 + (2 + 2 * α))) =
            (M : ℝ) ^ (-(1 + 2 * α)) * ((M : ℝ) ^ 2)⁻¹ := by
          rw [← Real.rpow_natCast (M : ℝ) 2, ← Real.rpow_neg hM0.le, ← Real.rpow_add hM0]
          congr 1
          push_cast
          ring
        rw [h2]
        have hM2 : (M : ℝ) ≠ 0 := hM0.ne'
        have hX2 : (X : ℝ) ≠ 0 := hX0.ne'
        field_simp
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
      have h2 := sum_rpow_Ioc (2 + 2 * α) (by linarith) X Y (by omega) hXY
      have h3 : ((X : ℝ) ^ (-(2 + 2 * α)) - (Y : ℝ) ^ (-(2 + 2 * α))) / (2 + 2 * α) ≤
          (X : ℝ) ^ (-(2 + 2 * α)) / 2 := by
        refine le_trans (div_le_div_of_nonneg_right
          (sub_le_self _ (Real.rpow_nonneg (Nat.cast_nonneg Y) _)) (by linarith)) ?_
        exact div_le_div_of_nonneg_left (Real.rpow_nonneg hX0.le _) two_pos (by linarith)
      refine le_trans (mul_le_mul_of_nonneg_left (le_trans h2 h3)
        (mul_nonneg (sq_nonneg _) (sq_nonneg _))) ?_
      have h4 : (X : ℝ) ^ 2 * (X : ℝ) ^ (-(2 + 2 * α)) ≤ 1 := by
        rw [← Real.rpow_natCast (X : ℝ) 2, ← Real.rpow_add hX0]
        refine Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ X)) ?_
        push_cast
        linarith
      have h5 := mul_le_mul hCX h4
        (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hX0.le _)) (by linarith)
      have e : (psi X / X) ^ 2 * (X : ℝ) ^ 2 * ((X : ℝ) ^ (-(2 + 2 * α)) / 2) =
          (psi X / X) ^ 2 * ((X : ℝ) ^ 2 * (X : ℝ) ^ (-(2 + 2 * α))) / 2 := by ring
      rw [e]
      linarith
    have h7 := mul_le_mul_of_nonneg_left hB1 (show 0 ≤ 2 * (1 + 4 * Cp) by positivity)
    linarith
  · have hbound : ∀ N : ℕ, 1 ≤ N → ‖∑ n ∈ Finset.Icc 1 N, ccf f x n‖ ^ 2 *
        (N : ℝ) ^ (-(2 * (1 + α))) ≤ (3 + 4 * Cp) ^ 2 * (N : ℝ) ^ (-(2 * α)) := by
      intro N hN
      have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
      have hs0 : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN0
      have hb : Real.log N / Real.sqrt N ≤ 2 := by
        rw [div_le_iff₀ hs0]
        have h1 := Real.log_le_self hs0.le
        rw [Real.log_sqrt hN0.le] at h1
        linarith
      have h1 : ‖∑ n ∈ Finset.Icc 1 N, ccf f x n‖ ≤ (N : ℝ) * (3 + 4 * Cp) := by
        refine le_trans (hPhi N hN) (mul_le_mul_of_nonneg_left ?_ hN0.le)
        linarith [ha1 N hN]
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      refine le_trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hN0.le _))
        (le_of_eq ?_)
      have h3 : (N : ℝ) ^ 2 * (N : ℝ) ^ (-(2 * (1 + α))) = (N : ℝ) ^ (-(2 * α)) := by
        rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_add hN0]
        congr 1
        push_cast
        ring
      rw [mul_pow, mul_right_comm, h3, mul_comm]
    have hlim : Tendsto (fun N : ℕ => (3 + 4 * Cp) ^ 2 * (N : ℝ) ^ (-(2 * α))) atTop
        (𝓝 ((3 + 4 * Cp) ^ 2 * 0)) :=
      ((tendsto_rpow_neg_atTop (by linarith : 0 < 2 * α)).comp
        tendsto_natCast_atTop_atTop).const_mul _
    rw [mul_zero] at hlim
    refine squeeze_zero' (Eventually.of_forall fun N =>
      mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg N) _)) ?_ hlim
    exact (eventually_ge_atTop 1).mono fun N hN => hbound N hN

lemma halaszSupNorm_le_of_bound {A : ℂ → ℂ} {σ T B : ℝ} (hB : 0 ≤ B)
    (h : ∀ t ∈ Set.Icc (-T) T, ‖A ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ B) :
    halaszSupNormFun A σ T ≤ B := by
  unfold halaszSupNormFun
  refine (ciSup_le_iff ?_).mpr fun t => ?_
  · refine ⟨B, ?_⟩
    rintro _ ⟨t, rfl⟩
    dsimp only
    by_cases ht : t ∈ Set.Icc (-T) T
    · rw [ciSup_pos ht]; exact h t ht
    · rw [show (⨆ (_ : t ∈ Set.Icc (-T) T), ‖A ((σ : ℂ) + (t : ℂ) * Complex.I)‖) = 0 by simp [ht]]
      exact hB
  · dsimp only
    by_cases ht : t ∈ Set.Icc (-T) T
    · rw [ciSup_pos ht]; exact h t ht
    · rw [show (⨆ (_ : t ∈ Set.Icc (-T) T), ‖A ((σ : ℂ) + (t : ℂ) * Complex.I)‖) = 0 by simp [ht]]
      exact hB

lemma halaszSupNorm_bddAbove_of_bound {A : ℂ → ℂ} {σ T B : ℝ} (hB : 0 ≤ B)
    (h : ∀ t ∈ Set.Icc (-T) T, ‖A ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ B) :
    BddAbove (Set.range fun t => ⨆ (_ : t ∈ Set.Icc (-T) T), ‖A ((σ : ℂ) + (t : ℂ) * Complex.I)‖) := by
  refine ⟨B, ?_⟩
  rintro _ ⟨t, rfl⟩
  dsimp only
  by_cases ht : t ∈ Set.Icc (-T) T
  · rw [ciSup_pos ht]; exact h t ht
  · rw [show (⨆ (_ : t ∈ Set.Icc (-T) T), ‖A ((σ : ℂ) + (t : ℂ) * Complex.I)‖) = 0 by simp [ht]]
    exact hB

lemma le_halaszSupNorm_of_mem {A : ℂ → ℂ} {σ T y : ℝ} (hy : y ∈ Set.Icc (-T) T)
    (hbdd : BddAbove (Set.range fun t => ⨆ (_ : t ∈ Set.Icc (-T) T), ‖A ((σ : ℂ) + (t : ℂ) * Complex.I)‖)) :
    ‖A ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ halaszSupNormFun A σ T := by
  unfold halaszSupNormFun
  have hinner : (fun t => ⨆ (_ : t ∈ Set.Icc (-T) T), ‖A ((σ : ℂ) + (t : ℂ) * Complex.I)‖) y =
      ‖A ((σ : ℂ) + (y : ℂ) * Complex.I)‖ := by
    dsimp only
    exact ciSup_pos hy
  rw [← hinner]
  exact le_ciSup hbdd y

end ComplexDerivativeMeanSquare

open ComplexDerivativeMeanSquare
open ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux.DerivativeMeanSquare

/-- Granville–Soundararajan, Lemma 3.2 (complex case): the mean square of `F'(s)/s` on the
line `Re s = 1 + α` for the Euler product `F` of a `1`-bounded multiplicative function
`f : ℕ → ℂ` over the primes `p ≤ x`, with the main term controlled by
`sup_{|y| ≤ T} ‖F(1+α+iy)‖`. -/
def ComplexDerivativeMeanSquareStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ f : ℕ → ℂ, IsMultiplicative f →
    (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) →
    ∀ x T α : ℝ, 3 ≤ x → 1 ≤ T → 0 < α → α ≤ 1 →
      let F : ℂ → ℂ := halaszEulerProduct f x
      let s : ℝ → ℂ := fun y => ((1 + α : ℝ) : ℂ) + (y : ℂ) * Complex.I
      let m : ℝ := min (Real.log x) (1 / α)
      MeasureTheory.Integrable (fun y : ℝ => ‖deriv F (s y) / s y‖ ^ 2) ∧
      (1 / (2 * Real.pi)) * ∫ y : ℝ, ‖deriv F (s y) / s y‖ ^ 2 ≤
        (halaszSupNormFun F (1 + α) T) ^ 2 * ((1 - x ^ (-(2 * α))) / (2 * α))
          + C * (1 / T + m ^ 3 / T ^ 2 + m ^ 2)

set_option maxHeartbeats 2000000 in
theorem complex_derivative_mean_square : ComplexDerivativeMeanSquareStatement := by
  obtain ⟨CW, hCW, hW⟩ := W_bound
  obtain ⟨CL, hCL, hWL⟩ := W_log_bound
  obtain ⟨CH, hCH, hHa⟩ := Ha_sum_le_complex
  obtain ⟨CQ, hCQ, hQ⟩ := Q_bound_complex
  have hK := K0_pos
  have hS2 := S2_nonneg
  set Cv : ℝ := 16 * K0 * CW with hCv
  have hCv0 : 0 ≤ Cv := by positivity
  set C : ℝ := CW ^ 2 * CQ + CW * (4 * CH) + CW * (4 * CH) * CQ + CW * (4 * CH) * Cv +
    (4 * CH) ^ 2 * Cv + 4 * K0 * (S2 + CL) + 1 with hC
  have hC0 : 0 < C := by
    rw [hC]
    refine add_pos_of_nonneg_of_pos ?_ one_pos
    positivity
  refine ⟨C, hC0, fun f hf hf1 x T α hx hT hα hα1 => ?_⟩
  intro F s m
  have hT0 : 0 < T := by linarith
  have hL1 : 1 ≤ Real.log x := one_le_log_of_three_le hx
  have hm1 : 1 ≤ m := le_min hL1 (by rw [le_div_iff₀ hα]; linarith)
  have hm0 : 0 ≤ m := by linarith
  obtain ⟨σ, hσd⟩ : ∃ σ : ℝ, σ = 1 + α := ⟨_, rfl⟩
  have hσ1 : 1 < σ := by linarith
  have hσ0 : 0 < σ := by linarith
  have hsσ : ∀ y, s y = (σ : ℂ) + (y : ℂ) * Complex.I := fun y => by rw [hσd]
  have hsre : ∀ y, (s y).re = σ := fun y => by rw [hsσ]; simp
  have hFt1 : ∀ n, ‖cFt f x n‖ ≤ 1 := fun n => le_trans (norm_cFt_le_W hf1 x n) (W_le_one x n)
  have hGt1 : ∀ n, ‖cGt f x n‖ ≤ 1 := fun n => le_trans (norm_cGt_le_W hf1 x n) (W_le_one x n)
  have hrpow : ∀ (n : ℕ) (e : ℝ), 0 ≤ (n : ℝ) ^ e := fun n e =>
    Real.rpow_nonneg (Nat.cast_nonneg n) e
  -- the series for `F`
  have hF : ∀ z : ℂ, 0 < z.re → F z = LSeries (cFt f x) z := fun z hz => by
    show halaszEulerProduct f x z = _
    rw [halaszEulerProduct_eq_dirichletSeries hf1 x hz, LSeries_eq_genDS _ (cFt_zero f x)]
    rfl
  have hFts : ∀ z : ℂ, 0 < z.re → LSeriesSummable (cFt f x) z :=
    fun z hz => summable_of_W _ x (norm_cFt_le_W hf1 x) z hz
  -- `Msum` bounds `‖F‖` everywhere and is bounded by `CW * m`
  obtain ⟨Msum, hMsumd⟩ : ∃ Msum : ℝ, Msum = ∑' n : ℕ, ‖cFt f x n‖ * (n : ℝ) ^ (-σ) := ⟨_, rfl⟩
  have hbF : Summable (fun n : ℕ => ‖cFt f x n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (summable_W x σ hσ0)
    rw [norm_coeff]
    exact mul_le_mul_of_nonneg_right (norm_cFt_le_W hf1 x n) (hrpow n _)
  have hMsum0 : 0 ≤ Msum := hMsumd ▸ tsum_nonneg fun n => mul_nonneg (norm_nonneg _) (hrpow n _)
  have hMsum_le : Msum ≤ CW * m := by
    have h1 := hW x hx α hα (by linarith)
    refine le_trans ?_ h1
    rw [hMsumd, hσd]
    refine tsum_le_tsum (fun n => mul_le_mul_of_nonneg_right (norm_cFt_le_W hf1 x n) (hrpow n _))
      ?_ (summable_W x _ (by linarith))
    rw [← hσd]
    exact hbF.congr fun n => norm_coeff _ _ _
  have hF_sum_le : ∀ y : ℝ, ‖F (s y)‖ ≤ Msum := by
    intro y
    rw [hF _ (by rw [hsre]; exact hσ0), LSeries_eq_genDS _ (cFt_zero f x), hsσ,
      genDS_line _ (cFt_zero f x)]
    refine le_trans (norm_tsum_osc_le _ hbF y) (le_of_eq ?_)
    rw [hMsumd]
    exact tsum_congr fun n => norm_coeff _ _ _
  -- the sup norm `M = sup_{|y| ≤ T} ‖F(1+α+iy)‖`
  obtain ⟨M, hMd⟩ : ∃ M : ℝ, M = halaszSupNormFun F (1 + α) T := ⟨_, rfl⟩
  have hMbdd : BddAbove (Set.range fun t =>
      ⨆ (_ : t ∈ Set.Icc (-T) T), ‖F (((1 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖) :=
    halaszSupNorm_bddAbove_of_bound hMsum0 (fun t _ => hF_sum_le t)
  have hM_le_sum : M ≤ Msum := by
    rw [hMd]
    exact halaszSupNorm_le_of_bound hMsum0 (fun t _ => hF_sum_le t)
  have hM0 : 0 ≤ M := by
    have h0mem : (0 : ℝ) ∈ Set.Icc (-T) T := by
      rw [Set.mem_Icc]; constructor <;> linarith
    have hle := le_halaszSupNorm_of_mem (A := F) (σ := 1 + α) (T := T) h0mem hMbdd
    rw [← hMd] at hle
    exact le_trans (norm_nonneg _) hle
  have hM_le : M ≤ CW * m := le_trans hM_le_sum hMsum_le
  have hFle : ∀ y : ℝ, |y| ≤ T → ‖F (s y)‖ ≤ M := by
    intro y hy
    have hyI : y ∈ Set.Icc (-T) T := by
      rw [Set.mem_Icc]; exact abs_le.mp hy
    have hle := le_halaszSupNorm_of_mem (A := F) (σ := 1 + α) (T := T) hyI hMbdd
    rw [← hMd] at hle
    have hs : (s y) = (((1 + α : ℝ) : ℂ) + (y : ℂ) * Complex.I) := rfl
    rw [hs]
    exact hle
  -- the series for `G`, `L(c)` and `F'`
  have hc0 : ccf f x 0 = 0 := by rw [ccf, cGt_zero, zero_mul]
  have hbG : Summable (fun n : ℕ => ‖cGt f x n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (summable_W x σ hσ0)
    rw [norm_coeff]
    exact mul_le_mul_of_nonneg_right (norm_cGt_le_W hf1 x n) (hrpow n _)
  have hbc : Summable (fun n : ℕ => ‖ccf f x n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      (summable_log_rpow σ hσ1)
    rw [norm_coeff]
    exact mul_le_mul_of_nonneg_right (norm_ccf_le hf1 x n) (hrpow n _)
  obtain ⟨bD, hbDd⟩ : ∃ bD : ℕ → ℂ, bD = fun n =>
      LSeries.logMul (cFt f x) n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ) := ⟨_, rfl⟩
  have hlogF : ∀ n : ℕ, ‖LSeries.logMul (cFt f x) n‖ = Real.log n * ‖cFt f x n‖ := fun n => by
    rw [LSeries.logMul, norm_mul, ← Complex.natCast_log, Complex.norm_real,
      Real.norm_of_nonneg (Real.log_natCast_nonneg n)]
  have hbDn : ∀ n : ℕ, ‖bD n‖ = Real.log n * ‖cFt f x n‖ * (n : ℝ) ^ (-σ) := fun n => by
    rw [hbDd]
    show ‖LSeries.logMul (cFt f x) n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ)‖ = _
    rw [norm_coeff, hlogF]
  have hbD : Summable (fun n => ‖bD n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      (summable_log_rpow σ hσ1)
    rw [hbDn]
    refine mul_le_mul_of_nonneg_right ?_ (hrpow n _)
    exact mul_le_of_le_one_right (Real.log_natCast_nonneg n) (hFt1 n)
  have hbD0 : bD 0 = 0 := by
    rw [← norm_eq_zero, hbDn, Nat.cast_zero, Real.log_zero, zero_mul, zero_mul]
  obtain ⟨G, hGd⟩ : ∃ G : ℝ → ℂ, G = fun y =>
      ∑' n, (cGt f x n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ)) * osc y n := ⟨_, rfl⟩
  obtain ⟨Lc, hLd⟩ : ∃ Lc : ℝ → ℂ, Lc = fun y =>
      ∑' n, (ccf f x n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ)) * osc y n := ⟨_, rfl⟩
  obtain ⟨D, hDd⟩ : ∃ D : ℝ → ℂ, D = fun y => ∑' n, bD n * osc y n := ⟨_, rfl⟩
  have hGc : Continuous G := hGd ▸ continuous_tsum_osc _ hbG
  have hLcc : Continuous Lc := hLd ▸ continuous_tsum_osc _ hbc
  have hDc : Continuous D := hDd ▸ continuous_tsum_osc _ hbD
  have hGL : ∀ y, LSeries (cGt f x) (s y) = G y := fun y => by
    rw [hGd, LSeries_eq_genDS _ (cGt_zero f x), hsσ, genDS_line _ (cGt_zero f x)]
  have hLL : ∀ y, LSeries (ccf f x) (s y) = Lc y := fun y => by
    rw [hLd, LSeries_eq_genDS _ hc0, hsσ, genDS_line _ hc0]
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hderivD : ∀ y, ‖deriv F (s y)‖ = ‖D y‖ := by
    intro y
    have hmem : s y ∈ {z : ℂ | 0 < z.re} := by
      show 0 < (s y).re
      rw [hsre]
      exact hσ0
    have heq : F =ᶠ[𝓝 (s y)] LSeries (cFt f x) :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hmem) fun z hz => hF z hz
    have habs : LSeries.abscissaOfAbsConv (cFt f x) < (s y).re :=
      abscissa_le_of _ 0 (fun u hu => hFts u (by rw [Complex.ofReal_re]; exact hu))
        (by rw [hsre]; exact hσ0)
    have h0 : LSeries.logMul (cFt f x) 0 = 0 := by
      rw [LSeries.logMul, cFt_zero, mul_zero]
    rw [heq.deriv_eq, (LSeries_hasDerivAt habs).deriv, norm_neg, LSeries_eq_genDS _ h0, hsσ,
      genDS_line _ h0, hDd, hbDd]
  have hHbound : ∀ y, ‖LSeries (LSeries.logMul (⇑(cHa f x))) (s y)‖ ≤ 4 * CH := by
    intro y
    refine le_trans (tsum_of_norm_bounded ((hHa f hf hf1 x).1.mul_left 4).hasSum fun n => ?_) ?_
    · rcases eq_or_ne n 0 with rfl | hn
      · rw [LSeries.term_zero, norm_zero]
        exact mul_nonneg (by norm_num) (mul_nonneg (norm_nonneg _) (hrpow 0 _))
      have hn0 : 0 < n := Nat.pos_of_ne_zero hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
      rw [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_natCast_cpow_of_pos hn0, hsre,
        div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg n), LSeries.logMul, norm_mul,
        ← Complex.natCast_log, Complex.norm_real,
        Real.norm_of_nonneg (Real.log_natCast_nonneg n)]
      have h1 := log_le_rpow_quarter n
      have h2 : (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (-σ) ≤ (n : ℝ) ^ (-(3 / 4) : ℝ) := by
        rw [← Real.rpow_add (by linarith)]
        exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      refine le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) (hrpow n _)) ?_
      have e : 4 * (n : ℝ) ^ (1 / 4 : ℝ) * ‖cHa f x n‖ * (n : ℝ) ^ (-σ) =
          4 * (‖cHa f x n‖ * ((n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (-σ))) := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
        (by norm_num)
    · rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (hHa f hf hf1 x).2 (by norm_num)
  have hboundK : ∀ (K : ℝ) (y : ℝ), ‖F (s y)‖ ≤ K →
      ‖deriv F (s y)‖ ≤ 4 * CH * ‖G y‖ + K * ‖Lc y‖ := by
    intro K y hK
    have h := deriv_formula_c hf1 x (hHa f hf hf1 x).1 (s := s y) (by rw [hsre]; exact hσ1)
    have e : deriv F (s y) = -(LSeries (LSeries.logMul (⇑(cHa f x))) (s y)) * G y -
        F (s y) * Lc y := by
      rw [← hGL, ← hLL, hF _ (by rw [hsre]; exact hσ0)]
      exact h
    rw [e]
    refine le_trans (norm_sub_le _ _) ?_
    rw [norm_mul, norm_mul, norm_neg]
    exact add_le_add (mul_le_mul_of_nonneg_right (hHbound y) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right hK (norm_nonneg _))
  -- the three mean squares
  have hnorm : ∀ y, ‖s y‖ ^ 2 = σ ^ 2 + y ^ 2 := fun y => by
    rw [hsσ, Complex.norm_eq_abs, Complex.sq_abs, Complex.normSq_add_mul_I]
  have hden : ∀ y : ℝ, 0 < σ ^ 2 + y ^ 2 := fun y =>
    add_pos_of_pos_of_nonneg (pow_pos hσ0 2) (sq_nonneg y)
  set h : ℝ → ℝ := fun y => ‖deriv F (s y) / s y‖ ^ 2 with hhd
  have hh : ∀ y, h y = ‖deriv F (s y)‖ ^ 2 * (σ ^ 2 + y ^ 2)⁻¹ := fun y => by
    simp only [hhd]
    rw [norm_div, div_pow, hnorm, div_eq_mul_inv]
  have hh0 : ∀ y, 0 ≤ h y := fun y => sq_nonneg _
  set v : ℝ → ℝ := fun y => ‖G y‖ ^ 2 * (σ ^ 2 + y ^ 2)⁻¹ with hvd
  set u : ℝ → ℝ := fun y => ‖Lc y‖ ^ 2 * (σ ^ 2 + y ^ 2)⁻¹ with hud
  have hcauchy := integrable_cauchy σ hσ0
  have hdom : ∀ (E : ℝ → ℂ) (B : ℝ), Continuous E → (∀ y, ‖E y‖ ≤ B) →
      Integrable (fun y => ‖E y‖ ^ 2 * (σ ^ 2 + y ^ 2)⁻¹) := by
    intro E B hE hB
    refine (hcauchy.const_mul (B ^ 2)).mono'
      ((hE.norm.pow 2).aestronglyMeasurable.mul hcauchy.aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (hden y).le))]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hB y) 2)
      (inv_nonneg.mpr (hden y).le)
  have hGmax : ∀ y, ‖G y‖ ≤ ∑' n : ℕ, ‖cGt f x n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ)‖ := fun y => by
    rw [hGd]
    exact norm_tsum_osc_le _ hbG y
  have hLmax : ∀ y, ‖Lc y‖ ≤ ∑' n : ℕ, ‖ccf f x n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ)‖ := fun y => by
    rw [hLd]
    exact norm_tsum_osc_le _ hbc y
  have hvint : Integrable v := hdom G _ hGc hGmax
  have huint : Integrable u := hdom Lc _ hLcc hLmax
  have hdcont : Continuous (fun y => deriv F (s y)) := by
    have hFd : DifferentiableOn ℂ F {z : ℂ | 0 < z.re} :=
      halaszEulerProduct_differentiableOn hf1 x
    refine (hFd.analyticOnNhd hopen).deriv.continuousOn.comp_continuous ?_ (fun y => ?_)
    · show Continuous (fun y : ℝ => ((1 + α : ℝ) : ℂ) + (y : ℂ) * Complex.I)
      fun_prop
    · show 0 < (s y).re
      rw [hsre]
      exact hσ0
  have hhint : Integrable h := by
    have h1 := hdom (fun y => deriv F (s y))
      (4 * CH * (∑' n : ℕ, ‖cGt f x n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ)‖) +
        Msum * (∑' n : ℕ, ‖ccf f x n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ)‖)) hdcont
      (fun y => le_trans (hboundK Msum y (hF_sum_le y)) (add_le_add
        (mul_le_mul_of_nonneg_left (hGmax y) (by positivity))
        (mul_le_mul_of_nonneg_left (hLmax y) hMsum0)))
    exact h1.congr (Eventually.of_forall fun y => (hh y).symm)
  refine ⟨hhint, ?_⟩
  set P : ℝ := (1 - x ^ (-(2 * α))) / (2 * α) with hPd
  -- `∫ u`
  have huQ : ∫ y, u y ≤ 2 * π * (P + CQ) := by
    have hq := hQ f hf1 x α hx hα
    have h1 := plancherel_le (ccf f x) hc0 σ (P + CQ) hσ1.le hbc
      (fun N => by rw [hσd]; exact hq.1 N) (by rw [hσd]; exact hq.2)
    simp only [hud, hLd]
    exact h1
  have hu0 : 0 ≤ ∫ y, u y := integral_nonneg fun y =>
    mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (hden y).le)
  -- `∫ v`
  have hvle : ∫ y, v y ≤ Cv * m := by
    obtain ⟨b, hbd⟩ : ∃ b : ℕ → ℂ, b = fun n => cGt f x n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ) :=
      ⟨_, rfl⟩
    have hb0 : b 0 = 0 := by rw [hbd]; simp [cGt_zero]
    have hbs : Summable (fun n => ‖b n‖) := by rw [hbd]; exact hbG
    have hZ := hW x hx (2 * α) (by linarith) (by linarith)
    have hZs := summable_W x (1 + 2 * α) (by linarith)
    have hb2 : ∀ n : ℕ, ‖b n‖ ^ 2 ≤ W x n * (n : ℝ) ^ (-(2 * σ)) := by
      intro n
      rw [hbd]
      show ‖cGt f x n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ)‖ ^ 2 ≤ _
      rw [norm_coeff, mul_pow]
      have h1 : ((n : ℝ) ^ (-σ)) ^ 2 = (n : ℝ) ^ (-(2 * σ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
        congr 1
        push_cast
        ring
      rw [h1]
      refine mul_le_mul_of_nonneg_right ?_ (hrpow n _)
      have h2 : ‖cGt f x n‖ ^ 2 ≤ ‖cGt f x n‖ := by
        rw [sq]
        exact mul_le_of_le_one_left (norm_nonneg _) (hGt1 n)
      exact le_trans h2 (norm_cGt_le_W hf1 x n)
    have hb3 : ∀ n : ℕ, ‖b n‖ ^ 2 ≤ W x n * (n : ℝ) ^ (-(1 + 2 * α)) := by
      intro n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [hb0, norm_zero, W_zero, zero_mul, zero_pow two_ne_zero]
      refine le_trans (hb2 n) (mul_le_mul_of_nonneg_left ?_ (W_nonneg x n))
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
    have hb4 : ∀ n : ℕ, ‖b n‖ ^ 2 * n ≤ W x n * (n : ℝ) ^ (-(1 + 2 * α)) := by
      intro n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [hb0, norm_zero, W_zero, zero_mul, zero_pow two_ne_zero, zero_mul]
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      refine le_trans (mul_le_mul_of_nonneg_right (hb2 n) (Nat.cast_nonneg n)) (le_of_eq ?_)
      have h1 : (n : ℝ) ^ (-(2 * σ)) * (n : ℝ) = (n : ℝ) ^ (-(1 + 2 * α)) := by
        nth_rewrite 2 [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn0]
        congr 1
        rw [hσd]
        ring
      rw [mul_assoc, h1]
    have hbs2 : Summable (fun n => ‖b n‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hb3 hZs
    have hbsn : Summable (fun n : ℕ => ‖b n‖ ^ 2 * n) :=
      Summable.of_nonneg_of_le (fun _ => mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) hb4 hZs
    have hZm : ∑' n : ℕ, W x n * (n : ℝ) ^ (-(1 + 2 * α)) ≤ CW * m := by
      refine le_trans hZ (mul_le_mul_of_nonneg_left (min_le_min le_rfl ?_) hCW.le)
      exact one_div_le_one_div_of_le hα (by linarith)
    have hMV : ∀ c, ∫ y in (c - 1)..(c + 1), ‖G y‖ ^ 2 ≤ K0 * (CW * m + CW * m) := by
      intro c
      have h1 := mv_tsum b hb0 hbs hbs2 hbsn 1 c le_rfl
      have e : G = fun y => ∑' n, b n * osc y n := by rw [hGd, hbd]
      rw [e]
      refine le_trans h1 (mul_le_mul_of_nonneg_left ?_ hK.le)
      rw [one_mul]
      exact add_le_add (le_trans (tsum_le_tsum hb3 hbs2 hZs) hZm)
        (le_trans (tsum_le_tsum hb4 hbsn hZs) hZm)
    have hvle1 : ∀ y, v y ≤ ‖G y‖ ^ 2 / (1 + y ^ 2) := by
      intro y
      simp only [hvd]
      rw [div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) (sq_nonneg _)
      have := one_le_pow₀ (n := 2) hσ1.le
      linarith
    have hpos := unit_bound G hGc _ hMV v hvint hvle1
    have hneg := unit_bound (fun y => G (-y)) (hGc.comp continuous_neg) _ (mv_neg G _ 1 hMV)
      (fun y => v (-y)) hvint.comp_neg (fun y => by
        have := hvle1 (-y)
        rwa [neg_sq] at this)
    rw [integral_split v hvint 0, neg_zero, intervalIntegral.integral_same, add_zero, hCv]
    have e : 16 * K0 * CW * m = 4 * (K0 * (CW * m + CW * m)) + 4 * (K0 * (CW * m + CW * m)) := by
      ring
    rw [e]
    exact add_le_add hneg hpos
  have hv0 : 0 ≤ ∫ y, v y := integral_nonneg fun y =>
    mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (hden y).le)
  -- the tails
  obtain ⟨BT, hBT⟩ : ∃ BT : ℝ, BT = K0 * (T * S2 + CL * m ^ 3) := ⟨_, rfl⟩
  have hMVD : ∀ c, ∫ y in (c - T)..(c + T), ‖D y‖ ^ 2 ≤ BT := by
    intro c
    have hZ := hWL x hx (2 * α) (by linarith) (by linarith)
    have hb2 : ∀ n : ℕ, ‖bD n‖ ^ 2 =
        Real.log n ^ 2 * ‖cFt f x n‖ ^ 2 * (n : ℝ) ^ (-(2 * σ)) := by
      intro n
      rw [hbDn, mul_pow, mul_pow]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
      congr 1
      push_cast
      ring
    have hFsq : ∀ n, ‖cFt f x n‖ ^ 2 ≤ W x n := fun n => by
      have h2 : ‖cFt f x n‖ ^ 2 ≤ ‖cFt f x n‖ := by
        rw [sq]
        exact mul_le_of_le_one_left (norm_nonneg _) (hFt1 n)
      exact le_trans h2 (norm_cFt_le_W hf1 x n)
    have hb3 : ∀ n : ℕ, ‖bD n‖ ^ 2 ≤ Real.log n ^ 2 * (n : ℝ) ^ (-2 : ℝ) := by
      intro n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [hbD0, norm_zero, zero_pow two_ne_zero]
        exact mul_nonneg (sq_nonneg _) (hrpow 0 _)
      rw [hb2]
      refine mul_le_mul (mul_le_of_le_one_right (sq_nonneg _)
        (le_trans (hFsq n) (W_le_one x n))) ?_ (hrpow n _) (sq_nonneg _)
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
    have hb4 : ∀ n : ℕ, ‖bD n‖ ^ 2 * n ≤
        W x n * Real.log n ^ 2 * (n : ℝ) ^ (-(1 + 2 * α)) := by
      intro n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [hbD0, norm_zero, W_zero, zero_pow two_ne_zero, zero_mul, zero_mul, zero_mul]
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have h1 : (n : ℝ) ^ (-(2 * σ)) * (n : ℝ) = (n : ℝ) ^ (-(1 + 2 * α)) := by
        nth_rewrite 2 [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn0]
        congr 1
        rw [hσd]
        ring
      rw [hb2, mul_assoc, h1, mul_comm (W x n)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hFsq n) (sq_nonneg _)) (hrpow n _)
    have hbs2 : Summable (fun n => ‖bD n‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hb3 summable_S2
    have hbsn : Summable (fun n : ℕ => ‖bD n‖ ^ 2 * n) :=
      Summable.of_nonneg_of_le (fun _ => mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) hb4 hZ.1
    have h1 := mv_tsum bD hbD0 hbD hbs2 hbsn T c hT
    have h2 : ∑' n, ‖bD n‖ ^ 2 ≤ S2 := tsum_le_tsum hb3 hbs2 summable_S2
    have h3 : ∑' n : ℕ, ‖bD n‖ ^ 2 * n ≤ CL * m ^ 3 := by
      refine le_trans (tsum_le_tsum hb4 hbsn hZ.1) (le_trans hZ.2 ?_)
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ (min_le_min le_rfl ?_) 3) hCL.le
      · exact le_min (by linarith) (by positivity)
      · exact one_div_le_one_div_of_le hα (by linarith)
    rw [hDd, hBT]
    exact le_trans h1 (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left h2 hT0.le) h3) hK.le)
  have hhD : ∀ y, T ≤ |y| → h y ≤ ‖D y‖ ^ 2 / y ^ 2 := by
    intro y hy
    have hy0 : 0 < y ^ 2 := by
      have : 0 < |y| := lt_of_lt_of_le hT0 hy
      rw [← sq_abs]
      exact pow_pos this 2
    rw [hh, hderivD, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left (inv_anti₀ hy0 ?_) (sq_nonneg _)
    linarith [sq_nonneg σ]
  have htpos : ∫ y in Ioi T, h y ≤ 2 * BT / T ^ 2 :=
    tail_bound D hDc BT T hT hMVD h hhint fun y hy => hhD y (le_trans hy (le_abs_self y))
  have htneg : ∫ y in Ioi T, h (-y) ≤ 2 * BT / T ^ 2 := by
    refine tail_bound (fun y => D (-y)) (hDc.comp continuous_neg) BT T hT (mv_neg D BT T hMVD)
      (fun y => h (-y)) hhint.comp_neg fun y hy => ?_
    have := hhD (-y) (by rw [abs_neg]; exact le_trans hy (le_abs_self y))
    rwa [neg_sq] at this
  -- the middle range
  set A : ℝ := M ^ 2 + M * (4 * CH) with hA
  set B : ℝ := M * (4 * CH) + (4 * CH) ^ 2 with hB
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  have hmid : ∫ y in (-T)..T, h y ≤ A * (∫ y, u y) + B * (∫ y, v y) := by
    have hsum : Integrable (fun y => A * u y + B * v y) :=
      (huint.const_mul A).add (hvint.const_mul B)
    have h1 : ∀ y, |y| ≤ T → h y ≤ A * u y + B * v y := by
      intro y hy
      have h2 : ‖deriv F (s y)‖ ^ 2 ≤ A * ‖Lc y‖ ^ 2 + B * ‖G y‖ ^ 2 := by
        refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (hboundK M y (hFle y hy)) 2) ?_
        have h3 := two_mul_le_add_sq ‖G y‖ ‖Lc y‖
        have h4 : 0 ≤ M * (4 * CH) := by positivity
        have h5 := mul_le_mul_of_nonneg_left h3 h4
        rw [hA, hB]
        nlinarith [h5]
      rw [hh]
      refine le_trans (mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr (hden y).le))
        (le_of_eq ?_)
      simp only [hud, hvd]
      ring
    have h6 : ∫ y in (-T)..T, h y ≤ ∫ y in (-T)..T, (A * u y + B * v y) :=
      intervalIntegral.integral_mono_on (by linarith) hhint.intervalIntegrable
        hsum.intervalIntegrable fun y hy => h1 y (abs_le.mpr hy)
    refine le_trans h6 ?_
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine le_trans (setIntegral_le_integral hsum
      (Eventually.of_forall fun y => add_nonneg
        (mul_nonneg hA0 (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (hden y).le)))
        (mul_nonneg hB0 (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (hden y).le))))) (le_of_eq ?_)
    rw [integral_add (huint.const_mul A) (hvint.const_mul B), integral_mul_left,
      integral_mul_left]
  -- assembly
  have hP0 : 0 ≤ P := by
    have h1 : x ^ (-(2 * α)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    exact div_nonneg (by linarith) (by linarith)
  have hPm : P ≤ m := by
    refine le_min ?_ ?_
    · rw [hPd, div_le_iff₀ (by linarith)]
      have h1 := Real.add_one_le_exp (-(2 * α) * Real.log x)
      rw [mul_comm (-(2 * α)), ← Real.rpow_def_of_pos (by linarith : 0 < x)] at h1
      linarith
    · rw [hPd]
      have h1 : 0 ≤ x ^ (-(2 * α)) := Real.rpow_nonneg (by linarith) _
      rw [div_le_div_iff₀ (by linarith) hα]
      nlinarith
  have htotal : ∫ y, h y ≤ A * (2 * π * (P + CQ)) + B * (Cv * m) + 4 * BT / T ^ 2 := by
    rw [integral_split h hhint T]
    have h1 := le_trans hmid (add_le_add (mul_le_mul_of_nonneg_left huQ hA0)
      (mul_le_mul_of_nonneg_left hvle hB0))
    refine le_trans (add_le_add (add_le_add htneg h1) htpos) (le_of_eq ?_)
    ring
  have hmain : (1 / (2 * π)) * ∫ y, h y ≤ A * (P + CQ) + B * (Cv * m) + 4 * BT / T ^ 2 := by
    have hπ1 : 1 ≤ 2 * π := by linarith [Real.two_le_pi]
    have hπ0 : 0 < 2 * π := by linarith
    have hrest : 0 ≤ B * (Cv * m) + 4 * BT / T ^ 2 := by
      have hBT0 : 0 ≤ BT := by
        rw [hBT]
        positivity
      positivity
    have h1 : B * (Cv * m) + 4 * BT / T ^ 2 ≤
        (B * (Cv * m) + 4 * BT / T ^ 2) * (2 * π) := le_mul_of_one_le_right hrest hπ1
    rw [one_div, inv_mul_le_iff₀ hπ0]
    have e : 2 * π * (A * (P + CQ) + B * (Cv * m) + 4 * BT / T ^ 2) =
        A * (2 * π * (P + CQ)) + (B * (Cv * m) + 4 * BT / T ^ 2) * (2 * π) := by ring
    rw [e]
    refine le_trans htotal ?_
    rw [add_assoc]
    exact add_le_add le_rfl h1
  refine le_trans hmain ?_
  have hm2 : m ≤ m ^ 2 := le_self_pow₀ hm1 two_ne_zero
  have t1 : A * (P + CQ) ≤ M ^ 2 * P +
      (CW ^ 2 * CQ + CW * (4 * CH) + CW * (4 * CH) * CQ) * m ^ 2 := by
    have e : A * (P + CQ) = M ^ 2 * P + M ^ 2 * CQ + (4 * CH) * (M * P) +
        (4 * CH) * CQ * M := by
      rw [hA]
      ring
    have h1 : M ^ 2 * CQ ≤ CW ^ 2 * CQ * m ^ 2 := by
      have h := pow_le_pow_left₀ hM0 hM_le 2
      rw [mul_pow] at h
      refine le_trans (mul_le_mul_of_nonneg_right h hCQ.le) (le_of_eq (by ring))
    have h2 : (4 * CH) * (M * P) ≤ CW * (4 * CH) * m ^ 2 := by
      have h := mul_le_mul hM_le hPm hP0 (by positivity)
      refine le_trans (mul_le_mul_of_nonneg_left h (by positivity)) (le_of_eq (by ring))
    have h3 : (4 * CH) * CQ * M ≤ CW * (4 * CH) * CQ * m ^ 2 := by
      have h := le_trans hM_le (mul_le_mul_of_nonneg_left hm2 hCW.le)
      refine le_trans (mul_le_mul_of_nonneg_left h (by positivity)) (le_of_eq (by ring))
    rw [e]
    nlinarith only [h1, h2, h3]
  have t2 : B * (Cv * m) ≤ (CW * (4 * CH) * Cv + (4 * CH) ^ 2 * Cv) * m ^ 2 := by
    have h1 : B ≤ CW * m * (4 * CH) + (4 * CH) ^ 2 := by
      rw [hB]
      exact add_le_add (mul_le_mul_of_nonneg_right hM_le (by positivity)) le_rfl
    refine le_trans (mul_le_mul_of_nonneg_right h1 (mul_nonneg hCv0 hm0)) ?_
    have h2 : (4 * CH) ^ 2 * Cv * m ≤ (4 * CH) ^ 2 * Cv * m ^ 2 :=
      mul_le_mul_of_nonneg_left hm2 (mul_nonneg (sq_nonneg _) hCv0)
    have e : (CW * m * (4 * CH) + (4 * CH) ^ 2) * (Cv * m) =
        CW * (4 * CH) * Cv * m ^ 2 + (4 * CH) ^ 2 * Cv * m := by ring
    rw [e, add_mul]
    exact add_le_add le_rfl h2
  have t3 : 4 * BT / T ^ 2 ≤ 4 * K0 * (S2 + CL) * (1 / T + m ^ 3 / T ^ 2) := by
    have e : 4 * BT / T ^ 2 = 4 * K0 * S2 * (1 / T) + 4 * K0 * CL * (m ^ 3 / T ^ 2) := by
      rw [hBT]
      field_simp
      ring
    have h1 : 0 ≤ 1 / T := by positivity
    have h2 : 0 ≤ m ^ 3 / T ^ 2 := by positivity
    rw [e]
    have h3 := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hK.le) hCL.le) h1
    have h4 := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hK.le) hS2) h2
    nlinarith only [h3, h4]
  have hfinal : (CW ^ 2 * CQ + CW * (4 * CH) + CW * (4 * CH) * CQ) * m ^ 2 +
      (CW * (4 * CH) * Cv + (4 * CH) ^ 2 * Cv) * m ^ 2 +
      4 * K0 * (S2 + CL) * (1 / T + m ^ 3 / T ^ 2) ≤
      C * (1 / T + m ^ 3 / T ^ 2 + m ^ 2) := by
    have h1 : 0 ≤ 1 / T + m ^ 3 / T ^ 2 := by positivity
    have h2 : CW ^ 2 * CQ + CW * (4 * CH) + CW * (4 * CH) * CQ + CW * (4 * CH) * Cv +
        (4 * CH) ^ 2 * Cv ≤ C := by
      have : 0 ≤ 4 * K0 * (S2 + CL) := by positivity
      rw [hC]
      linarith
    have h3 : 4 * K0 * (S2 + CL) ≤ C := by
      have : 0 ≤ CW ^ 2 * CQ + CW * (4 * CH) + CW * (4 * CH) * CQ + CW * (4 * CH) * Cv +
          (4 * CH) ^ 2 * Cv := by positivity
      rw [hC]
      linarith
    have h4 := mul_le_mul_of_nonneg_right h2 (sq_nonneg m)
    have h5 := mul_le_mul_of_nonneg_right h3 h1
    refine le_trans (le_of_eq ?_) (le_trans (add_le_add h4 h5) (le_of_eq ?_))
    · ring
    · ring
  rw [← hMd]
  refine le_trans (add_le_add (add_le_add t1 t2) t3)
    (le_trans (le_of_eq ?_) (add_le_add (le_refl (M ^ 2 * P)) hfinal))
  ring


end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
