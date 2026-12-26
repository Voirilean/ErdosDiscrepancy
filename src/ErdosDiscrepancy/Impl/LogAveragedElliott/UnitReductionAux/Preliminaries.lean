import Mathlib
import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Specs.LogAveragedElliott

/-!
# Preliminaries for Proposition 2.1 of Tao, `arXiv:1509.05422v4`

This file collects the basic real-valued notation and the multiplicative
factorisation `g = |g| · u` used in the proof of Proposition 2.1 of
Terence Tao, *The logarithmically averaged Chowla and Elliott conjectures for
two-point correlations*, `arXiv:1509.05422v4`.
-/

noncomputable section

open scoped Classical BigOperators

open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Specs.LogAveragedElliott

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux

/-- Real-valued multiplicative functions on the positive integers:
`f 1 = 1` and `f (m n) = f m * f n` whenever `(m, n) = 1`. -/
def IsMultiplicativeReal (f : ℕ → ℝ) : Prop :=
  f 1 = 1 ∧ ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → Nat.Coprime m n → f (m * n) = f m * f n

/-- Evaluate a real-valued arithmetic function `f : ℕ → ℝ` at `k : ℤ`, returning `0` when
`k ≤ 0`. -/
def evalPosReal (f : ℕ → ℝ) (k : ℤ) : ℝ :=
  if 0 < k then f k.toNat else 0

/-- The prime reciprocal deficit `S(x) = ∑_{p ≤ x} (1 - f(p))/p` of `arXiv:1509.05422`
(cf. (1.6) and the proof of Proposition 2.1). -/
def primeRecipDeficit (f : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime, (1 - f p) / (p : ℝ)

theorem IsMultiplicativeReal.one {f : ℕ → ℝ} (hf : IsMultiplicativeReal f) : f 1 = 1 :=
  hf.1

theorem IsMultiplicativeReal.mul {f : ℕ → ℝ} (hf : IsMultiplicativeReal f)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hcop : Nat.Coprime m n) :
    f (m * n) = f m * f n :=
  hf.2 m n hm hn hcop

/-- `evalPosReal f` agrees with `f` on positive natural numbers. -/
theorem evalPosReal_natCast (f : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    evalPosReal f (n : ℤ) = f n := by
  have hpos : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn
  simp [evalPosReal, hpos]

/-- `evalPosReal f` vanishes on nonpositive integers. -/
theorem evalPosReal_of_nonpos (f : ℕ → ℝ) {k : ℤ} (hk : k ≤ 0) :
    evalPosReal f k = 0 := by
  simp [evalPosReal, not_lt.mpr hk]

/-- The prime reciprocal deficit is nonnegative when `f ≤ 1` on primes. -/
theorem primeRecipDeficit_nonneg {f : ℕ → ℝ} (hf : ∀ n : ℕ, 1 ≤ n → f n ≤ 1) (x : ℝ) :
    0 ≤ primeRecipDeficit f x := by
  unfold primeRecipDeficit
  refine Finset.sum_nonneg fun p hp => ?_
  have hprime : Nat.Prime p := (Finset.mem_filter.mp hp).2
  have hpPos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hprime.pos
  exact div_nonneg (by linarith [hf p hprime.one_le]) hpPos.le

/-- Factorization of a bounded multiplicative function into a nonnegative real
multiplicative function and a unimodular multiplicative function:
`g = |g| · u` with `f(n) = |g(n)| ∈ [0,1]` and `u(n) ∈ S¹` (`arXiv:1509.05422`,
proof of Proposition 2.1). -/
def FactorizationStatement : Prop :=
  ∀ (g : ℕ → ℂ), IsMultiplicative g → (∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ 1) →
    ∃ (f : ℕ → ℝ) (u : ℕ → ℂ),
      IsMultiplicativeReal f ∧ IsMultiplicative u ∧
        (∀ n : ℕ, 1 ≤ n → 0 ≤ f n ∧ f n ≤ 1) ∧
        (∀ n : ℕ, 1 ≤ n → ‖u n‖ = 1) ∧
        (∀ n : ℕ, 1 ≤ n → f n = ‖g n‖) ∧
        (∀ n : ℕ, 1 ≤ n → g n = (f n : ℂ) * u n)

/-- First reduction of Proposition 2.1 of `arXiv:1509.05422`: the logarithmic
Elliott statement for `g₁` taking values in `S¹` and `g₂` merely bounded. -/
def ElliottUnitFirstStatement : Prop :=
  ∀ (a₁ a₂ : ℕ), 1 ≤ a₁ → 1 ≤ a₂ →
  ∀ (b₁ b₂ : ℤ), (a₁ : ℤ) * b₂ - (a₂ : ℤ) * b₁ ≠ 0 →
  ∀ (ε : ℝ), 0 < ε →
    ∃ A : ℝ, 1 < A ∧
      ∀ (x ω : ℝ), A ≤ ω → ω ≤ x →
      ∀ (g₁ g₂ : ℕ → ℂ),
        IsMultiplicative g₁ → IsMultiplicative g₂ →
        (∀ n : ℕ, 1 ≤ n → ‖g₁ n‖ = 1) → (∀ n : ℕ, 1 ≤ n → ‖g₂ n‖ ≤ 1) →
        (∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ A →
          ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ A * x →
            A ≤ pretentiousDist g₁ χ t x) →
        ‖∑ n ∈ Finset.Ioc ⌊x / ω⌋₊ ⌊x⌋₊,
            evalPos g₁ ((a₁ : ℤ) * (n : ℤ) + b₁) *
            evalPos g₂ ((a₂ : ℤ) * (n : ℤ) + b₂) / (n : ℂ)‖ ≤
          ε * Real.log ω

/-- A multiplicative function is multiplicative over a finite set of pairwise coprime
positive integers `a x`. -/
theorem multiplicative_prod_of_pairwise_coprime {g : ℕ → ℂ} (hg : IsMultiplicative g)
    {s : Finset ℕ} {a : ℕ → ℕ} (hpos : ∀ x ∈ s, 1 ≤ a x)
    (hcop : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → Nat.Coprime (a x) (a y)) :
    g (∏ x ∈ s, a x) = ∏ x ∈ s, g (a x) := by
  revert hpos hcop
  refine Finset.induction_on s ?_ ?_
  · intro _ _
    simpa using hg.1
  · intro x s hx ih hpos hcop
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    have hx1 : 1 ≤ a x := hpos x (Finset.mem_insert_self x s)
    have hpos' : ∀ y ∈ s, 1 ≤ a y := fun y hy => hpos y (Finset.mem_insert_of_mem hy)
    have hcop' : ∀ y ∈ s, ∀ z ∈ s, y ≠ z → Nat.Coprime (a y) (a z) :=
      fun y hy z hz hyz => hcop y (Finset.mem_insert_of_mem hy) z (Finset.mem_insert_of_mem hz) hyz
    have hs1 : 1 ≤ ∏ y ∈ s, a y := by
      have h0 : 0 < ∏ y ∈ s, a y :=
        Finset.prod_pos fun y hy => lt_of_lt_of_le Nat.zero_lt_one (hpos' y hy)
      omega
    have hcop_prod : Nat.Coprime (a x) (∏ y ∈ s, a y) := by
      refine Nat.Coprime.prod_right fun y hy => ?_
      exact hcop x (Finset.mem_insert_self x s) y (Finset.mem_insert_of_mem hy)
        (fun hxy => hx (hxy ▸ hy))
    rw [hg.2 (a x) (∏ y ∈ s, a y) hx1 hs1 hcop_prod, ih hpos' hcop']

/-- Prime factorisation formula for a multiplicative function on positive integers. -/
theorem multiplicative_prod_primeFactors {g : ℕ → ℂ} (hg : IsMultiplicative g)
    {n : ℕ} (hn : 1 ≤ n) :
    g n = ∏ p ∈ n.primeFactors, g (p ^ n.factorization p) := by
  have hn0 : n ≠ 0 := by omega
  have hprod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    rw [← Nat.prod_factorization_eq_prod_primeFactors (fun p e => p ^ e)]
    exact Nat.factorization_prod_pow_eq_self hn0
  have hmain := multiplicative_prod_of_pairwise_coprime hg
    (s := n.primeFactors) (a := fun p => p ^ n.factorization p)
    (by
      intro p hp
      exact pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)
    (by
      intro p hp q hq hpq
      have hpp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
      have hqq : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
      have hpc : Nat.Coprime p q := (Nat.coprime_primes hpp hqq).mpr hpq
      exact Nat.Coprime.pow _ _ hpc)
  rwa [hprod] at hmain

/-- The unimodular factor `g(p^e) / |g(p^e)|`, set to `1` when `g(p^e) = 0`. -/
def primePowerUnit (g : ℕ → ℂ) (p e : ℕ) : ℂ :=
  if g (p ^ e) = 0 then 1 else g (p ^ e) / (‖g (p ^ e)‖ : ℂ)

/-- The multiplicative extension of the prescribed prime-power values
`p^e ↦ primePowerUnit g p e`. -/
def multiplicativeUnit (g : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∏ p ∈ n.primeFactors, primePowerUnit g p (n.factorization p)

theorem norm_primePowerUnit (g : ℕ → ℂ) (p e : ℕ) :
    ‖primePowerUnit g p e‖ = 1 := by
  unfold primePowerUnit
  split_ifs with h
  · simp
  · rw [norm_div]
    have hnorm : ‖g (p ^ e)‖ ≠ 0 := norm_ne_zero_iff.mpr h
    have hcast : ‖(‖g (p ^ e)‖ : ℂ)‖ = ‖g (p ^ e)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    rw [hcast, div_self hnorm]

theorem mul_primePowerUnit_eq (g : ℕ → ℂ) (p e : ℕ) :
    ((‖g (p ^ e)‖ : ℝ) : ℂ) * primePowerUnit g p e = g (p ^ e) := by
  unfold primePowerUnit
  by_cases h : g (p ^ e) = 0
  · simp [h]
  · rw [if_neg h]
    have hnorm : ((‖g (p ^ e)‖ : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (norm_ne_zero_iff.mpr h : ‖g (p ^ e)‖ ≠ 0)
    rw [mul_div_cancel₀ _ hnorm]

theorem multiplicativeUnit_one (g : ℕ → ℂ) : multiplicativeUnit g 1 = 1 := by
  simp [multiplicativeUnit]

theorem multiplicativeUnit_mul {g : ℕ → ℂ} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hcop : Nat.Coprime m n) :
    multiplicativeUnit g (m * n) = multiplicativeUnit g m * multiplicativeUnit g n := by
  have hm0 : m ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  have hdisj : Disjoint m.primeFactors n.primeFactors := hcop.disjoint_primeFactors
  unfold multiplicativeUnit
  rw [Nat.primeFactors_mul hm0 hn0, Finset.prod_union hdisj]
  congr 1
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hnotmem : p ∉ n.primeFactors := Finset.disjoint_left.mp hdisj hp
    have hmem : p ∉ n.factorization.support := by rwa [Nat.support_factorization]
    have hzero : n.factorization p = 0 := by
      by_contra hne
      exact hmem ((Finsupp.mem_support_iff).mpr hne)
    rw [Nat.factorization_mul hm0 hn0]
    simp [hzero]
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hnotmem : p ∉ m.primeFactors := Finset.disjoint_right.mp hdisj hp
    have hmem : p ∉ m.factorization.support := by rwa [Nat.support_factorization]
    have hzero : m.factorization p = 0 := by
      by_contra hne
      exact hmem ((Finsupp.mem_support_iff).mpr hne)
    rw [Nat.factorization_mul hm0 hn0]
    simp [hzero]

theorem multiplicativeUnit_isMultiplicative (g : ℕ → ℂ) :
    IsMultiplicative (multiplicativeUnit g) :=
  ⟨multiplicativeUnit_one g, fun _ _ hm hn hcop => multiplicativeUnit_mul hm hn hcop⟩

theorem norm_multiplicativeUnit (g : ℕ → ℂ) (n : ℕ) :
    ‖multiplicativeUnit g n‖ = 1 := by
  unfold multiplicativeUnit
  rw [norm_prod]
  exact Finset.prod_eq_one fun p _ => norm_primePowerUnit g p _

theorem eq_norm_mul_multiplicativeUnit {g : ℕ → ℂ} (hg : IsMultiplicative g)
    {n : ℕ} (hn : 1 ≤ n) :
    g n = ((‖g n‖ : ℝ) : ℂ) * multiplicativeUnit g n := by
  have hgprod : g n = ∏ p ∈ n.primeFactors, g (p ^ n.factorization p) :=
    multiplicative_prod_primeFactors hg hn
  have hnorm : ‖g n‖ = ∏ p ∈ n.primeFactors, ‖g (p ^ n.factorization p)‖ := by
    rw [hgprod]
    exact norm_prod _ _
  rw [hnorm, hgprod, Complex.ofReal_prod]
  unfold multiplicativeUnit
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p _ => (mul_primePowerUnit_eq g p (n.factorization p)).symm

/-- Proposition 2.1(i) of `arXiv:1509.05422`: every bounded multiplicative function
factors as `g = |g| · u` with `|g|` real multiplicative in `[0,1]` and `u` unimodular
multiplicative. -/
theorem factorization : FactorizationStatement := by
  intro g hg hb
  refine ⟨fun n => ‖g n‖, multiplicativeUnit g, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · change ‖g 1‖ = 1
      rw [hg.1]
      simp
    · intro m n hm hn hcop
      change ‖g (m * n)‖ = ‖g m‖ * ‖g n‖
      rw [hg.2 m n hm hn hcop, norm_mul]
  · exact multiplicativeUnit_isMultiplicative g
  · intro n hn
    exact ⟨norm_nonneg (g n), hb n hn⟩
  · intro n _
    exact norm_multiplicativeUnit g n
  · intro n _
    rfl
  · intro n hn
    exact eq_norm_mul_multiplicativeUnit hg hn

end ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux
