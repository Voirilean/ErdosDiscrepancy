import ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.Preliminaries

/-!
# Finite random `±1` multiplicative rounding

This file formalises the probabilistic construction in the proof of
Proposition 2.1 of Terence Tao, *The logarithmically averaged Chowla and
Elliott conjectures for two-point correlations*, `arXiv:1509.05422v4`.

Given a real multiplicative function `f : ℕ → ℝ` with `0 ≤ f n ≤ 1`, we
construct a finitely supported random multiplicative function `h` taking
values in `{−1, +1}`, whose values at distinct prime powers are jointly
independent signs with mean `f (p ^ j)`.  Consequently `E[h n] = f n` for
all `n ≤ N`.
-/

noncomputable section

open scoped Classical BigOperators

open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Specs.LogAveragedElliott

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux

/-- A natural number `k` is a prime power if `k = p ^ e` for a prime `p`
and an exponent `e ≥ 1`. -/
def IsPrimePowerNat (k : ℕ) : Prop :=
  ∃ p : ℕ, Nat.Prime p ∧ ∃ e : ℕ, 1 ≤ e ∧ p ^ e = k

lemma IsPrimePowerNat.two_le {k : ℕ} (hk : IsPrimePowerNat k) : 2 ≤ k := by
  rcases hk with ⟨p, hp, e, he, rfl⟩
  have hp2 : 2 ≤ p := hp.two_le
  have hp_le : p ≤ p ^ e := Nat.le_self_pow (by omega : e ≠ 0) p
  omega

lemma isPrimePowerNat_prime_pow {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    IsPrimePowerNat (p ^ e) :=
  ⟨p, hp, e, he, rfl⟩

/-- The real sign encoded by a Boolean value. -/
def bitSign (b : Bool) : ℝ :=
  if b then 1 else -1

/-- The Bernoulli weight at a prime power `k`, with mean `f k`; coordinates
that are not prime powers receive the uniform weight `1 / 2` and carry no
information. -/
def bitWeight (f : ℕ → ℝ) (k : ℕ) (b : Bool) : ℝ :=
  if IsPrimePowerNat k then
    if b then (1 + f k) / 2 else (1 - f k) / 2
  else
    1 / 2

/-- The weight of a sign pattern `ω : Fin N → Bool`; coordinate `i` encodes
the value at the integer `i + 1`. -/
def roundingWeight (f : ℕ → ℝ) (N : ℕ) (ω : Fin N → Bool) : ℝ :=
  ∏ i : Fin N, bitWeight f (i.val + 1) (ω i)

/-- The prescribed random value at an integer `k`: at a prime power `k ≤ N`
it is the sign encoded by coordinate `k - 1`, and otherwise (or above the
truncation `N`) it is `1`. -/
def primePowerRoundingValue (N : ℕ) (ω : Fin N → Bool) (k : ℕ) : ℝ :=
  if hk : IsPrimePowerNat k ∧ k ≤ N then
    bitSign (ω ⟨k - 1, by
      have hk2 : 2 ≤ k := IsPrimePowerNat.two_le hk.1
      omega⟩)
  else
    1

/-- The multiplicative extension of `primePowerRoundingValue`. -/
def roundingFun (N : ℕ) (ω : Fin N → Bool) (n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors, primePowerRoundingValue N ω (p ^ n.factorization p)

lemma bitSign_pm_one (b : Bool) : bitSign b = 1 ∨ bitSign b = -1 := by
  cases b <;> simp [bitSign]

lemma bitWeight_nonneg {f : ℕ → ℝ}
    (hf : ∀ n : ℕ, 1 ≤ n → 0 ≤ f n ∧ f n ≤ 1) {k : ℕ} (hk : 1 ≤ k) (b : Bool) :
    0 ≤ bitWeight f k b := by
  have hkf := hf k hk
  cases b
  · simp [bitWeight]
    split_ifs with hpp
    · linarith [hkf.1, hkf.2]
    · norm_num
  · simp [bitWeight]
    split_ifs with hpp
    · linarith [hkf.1, hkf.2]
    · norm_num

lemma bitWeight_sum (f : ℕ → ℝ) (k : ℕ) :
    bitWeight f k true + bitWeight f k false = 1 := by
  by_cases h : IsPrimePowerNat k
  · simp [bitWeight, h]
    ring
  · simp [bitWeight, h]
    norm_num

lemma bitWeight_mul_sign (f : ℕ → ℝ) (k : ℕ) :
    bitWeight f k true * bitSign true + bitWeight f k false * bitSign false =
      if IsPrimePowerNat k then f k else 0 := by
  by_cases h : IsPrimePowerNat k
  · simp [bitWeight, bitSign, h]
    ring
  · simp [bitWeight, bitSign, h]

lemma primePowerRoundingValue_pm_one (N : ℕ) (ω : Fin N → Bool) (k : ℕ) :
    primePowerRoundingValue N ω k = 1 ∨ primePowerRoundingValue N ω k = -1 := by
  unfold primePowerRoundingValue
  split_ifs with hk
  · exact bitSign_pm_one _
  · left; rfl

/-- Generic product-sum formula over all Boolean functions on `Fin N`. -/
lemma sum_fun_prod {N : ℕ} (g : Fin N → Bool → ℝ) :
    (∑ ω : Fin N → Bool, ∏ i : Fin N, g i (ω i)) =
      ∏ i : Fin N, (g i true + g i false) := by
  classical
  have h := Finset.prod_univ_sum
    (t := fun _ : Fin N => (Finset.univ : Finset Bool)) (f := g)
  rw [Fintype.piFinset_univ] at h
  simpa using h.symm

lemma sum_roundingWeight (f : ℕ → ℝ) (N : ℕ) :
    (∑ ω : Fin N → Bool, roundingWeight f N ω) = 1 := by
  unfold roundingWeight
  rw [sum_fun_prod]
  simp [bitWeight_sum]

/-- Expectation of a product of signs at a finite set `S` of prime-power
coordinates. -/
lemma sum_roundingWeight_mul_prod_sign {f : ℕ → ℝ} {N : ℕ}
    (S : Finset (Fin N)) (hS : ∀ i ∈ S, IsPrimePowerNat (i.val + 1)) :
    (∑ ω : Fin N → Bool,
        roundingWeight f N ω * ∏ i ∈ S, bitSign (ω i)) =
      ∏ i ∈ S, f (i.val + 1) := by
  classical
  have hpointwise : ∀ ω : Fin N → Bool,
      roundingWeight f N ω * ∏ i ∈ S, bitSign (ω i) =
        ∏ i : Fin N,
          (bitWeight f (i.val + 1) (ω i) *
            if i ∈ S then bitSign (ω i) else 1) := by
    intro ω
    have hmem : (∏ i : Fin N, if i ∈ S then bitSign (ω i) else 1) =
        ∏ i ∈ S, bitSign (ω i) := by
      rw [Finset.prod_ite_mem]
      simp
    unfold roundingWeight
    rw [← hmem, ← Finset.prod_mul_distrib]
  calc
    (∑ ω : Fin N → Bool,
        roundingWeight f N ω * ∏ i ∈ S, bitSign (ω i))
        = ∑ ω : Fin N → Bool,
            ∏ i : Fin N,
              (bitWeight f (i.val + 1) (ω i) *
                if i ∈ S then bitSign (ω i) else 1) := by
          simp_rw [hpointwise]
    _ = ∏ i : Fin N,
          (bitWeight f (i.val + 1) true * (if i ∈ S then bitSign true else 1) +
            bitWeight f (i.val + 1) false * (if i ∈ S then bitSign false else 1)) := by
          exact sum_fun_prod
            (fun i b => bitWeight f (i.val + 1) b *
              (if i ∈ S then bitSign b else 1))
    _ = ∏ i : Fin N, (if i ∈ S then f (i.val + 1) else 1) := by
          refine Finset.prod_congr rfl ?_
          intro i hi
          by_cases h : i ∈ S
          · simp [h, bitWeight_mul_sign, hS i h]
          · simp [h, bitWeight_sum]
    _ = ∏ i ∈ S, f (i.val + 1) := by
          rw [Finset.prod_ite_mem]
          simp


/-- Multiplicative extension of arbitrary prescribed values `v` at prime powers:
`n ↦ ∏_{p^e || n} v (p^e)`. -/
def multiplicativeRealFromPrimePowers (v : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors, v (p ^ n.factorization p)

lemma multiplicativeRealFromPrimePowers_one (v : ℕ → ℝ) :
    multiplicativeRealFromPrimePowers v 1 = 1 := by
  simp [multiplicativeRealFromPrimePowers]

lemma multiplicativeRealFromPrimePowers_mul (v : ℕ → ℝ) {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hcop : Nat.Coprime m n) :
    multiplicativeRealFromPrimePowers v (m * n) =
      multiplicativeRealFromPrimePowers v m * multiplicativeRealFromPrimePowers v n := by
  have hm0 : m ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  have hdisj : Disjoint m.primeFactors n.primeFactors := hcop.disjoint_primeFactors
  unfold multiplicativeRealFromPrimePowers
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

lemma roundingFun_isMultiplicative (N : ℕ) (ω : Fin N → Bool) :
    IsMultiplicativeReal (roundingFun N ω) :=
  ⟨multiplicativeRealFromPrimePowers_one _,
   fun _ _ hm hn hcop => multiplicativeRealFromPrimePowers_mul _ hm hn hcop⟩

lemma prod_pm_one {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    (hg : ∀ i ∈ s, g i = 1 ∨ g i = -1) :
    (∏ i ∈ s, g i) = 1 ∨ (∏ i ∈ s, g i) = -1 := by
  classical
  revert hg
  refine Finset.induction_on s ?_ ?_
  · intro hg
    simp
  · intro a s ha ih hg
    rw [Finset.prod_insert ha]
    have hga := hg a (Finset.mem_insert_self a s)
    have ih' := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    rcases hga with h1 | h1 <;> rcases ih' with h2 | h2 <;> simp [h1, h2]

lemma roundingFun_pm_one (N : ℕ) (ω : Fin N → Bool) (n : ℕ) :
    roundingFun N ω n = 1 ∨ roundingFun N ω n = -1 := by
  unfold roundingFun
  refine prod_pm_one _ _ ?_
  intro p hp
  exact primePowerRoundingValue_pm_one N ω _

lemma factorization_primePower_dvd {n p : ℕ} (hp : p ∈ n.primeFactors) :
    p ^ n.factorization p ∣ n := by
  have hn0 : n ≠ 0 := (Nat.mem_primeFactors.mp hp).2.2
  have hprod : ∏ q ∈ n.primeFactors, q ^ n.factorization q = n := by
    rw [← Nat.prod_factorization_eq_prod_primeFactors (fun q e => q ^ e)]
    exact Nat.factorization_prod_pow_eq_self hn0
  have hdvd : p ^ n.factorization p ∣ ∏ q ∈ n.primeFactors, q ^ n.factorization q :=
    Finset.dvd_prod_of_mem (fun q => q ^ n.factorization q) hp
  rwa [hprod] at hdvd

lemma factorization_pos_of_mem_primeFactors {n p : ℕ} (hp : p ∈ n.primeFactors) :
    1 ≤ n.factorization p := by
  rcases Nat.mem_primeFactors.mp hp with ⟨hpp, hpdvd, hn0⟩
  have hne : n.factorization p ≠ 0 := by
    intro h0
    rcases (Nat.factorization_eq_zero_iff n p).mp h0 with h | h | h
    · exact h hpp
    · exact h hpdvd
    · exact hn0 h
  omega

lemma factorization_primePower_le {n p : ℕ} (hp : p ∈ n.primeFactors) :
    p ^ n.factorization p ≤ n :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hp).2.2)
    (factorization_primePower_dvd hp)

lemma primePowerRoundingValue_eq_bitSign {N : ℕ} (ω : Fin N → Bool) {k : ℕ}
    (hk : IsPrimePowerNat k) (hkN : k ≤ N) :
    primePowerRoundingValue N ω k =
      bitSign (ω ⟨k - 1, by have := IsPrimePowerNat.two_le hk; omega⟩) := by
  simp [primePowerRoundingValue, hk, hkN]

lemma roundingFun_primePower {N : ℕ} (ω : Fin N → Bool) {p e : ℕ}
    (hp : p.Prime) (he : 1 ≤ e) (heN : p ^ e ≤ N) :
    roundingFun N ω (p ^ e) =
      bitSign (ω ⟨p ^ e - 1, by
        have hp2 : 2 ≤ p := hp.two_le
        have hp_le : p ≤ p ^ e := Nat.le_self_pow (by omega : e ≠ 0) p
        omega⟩) := by
  have hfac : (p ^ e).factorization p = e := by
    rw [Nat.factorization_pow, Nat.Prime.factorization hp]
    simp
  unfold roundingFun
  rw [Nat.primeFactors_prime_pow (by omega : e ≠ 0) hp, Finset.prod_singleton, hfac]
  exact primePowerRoundingValue_eq_bitSign ω (isPrimePowerNat_prime_pow hp he) heN

lemma roundingFun_of_isPrimePower {N : ℕ} (ω : Fin N → Bool) {k : ℕ}
    (hk : IsPrimePowerNat k) (hkN : k ≤ N) :
    roundingFun N ω k =
      bitSign (ω ⟨k - 1, by have := IsPrimePowerNat.two_le hk; omega⟩) := by
  rcases hk with ⟨p, hp, e, he, rfl⟩
  exact roundingFun_primePower ω hp he hkN

lemma roundingFun_coord_eq_bitSign {N : ℕ} (ω : Fin N → Bool) (i : Fin N)
    (hi : IsPrimePowerNat (i.val + 1)) :
    roundingFun N ω (i.val + 1) = bitSign (ω i) := by
  have hle : i.val + 1 ≤ N := by omega
  have h := roundingFun_of_isPrimePower (N := N) ω hi hle
  have hidx : (⟨i.val + 1 - 1, by have := IsPrimePowerNat.two_le hi; omega⟩ : Fin N) = i := by
    ext
    simp
  rw [h, hidx]

/-- The coordinate in `Fin N` associated to a prime power `p ^ ν_p(n)`
dividing `n ≤ N`. -/
def factorizationCoord (n N : ℕ) (hnN : n ≤ N)
    (p : {p : ℕ // p ∈ n.primeFactors}) : Fin N :=
  ⟨p.val ^ n.factorization p.val - 1, by
    have hp := p.prop
    have hprime : p.val.Prime := (Nat.mem_primeFactors.mp hp).1
    have hle : p.val ^ n.factorization p.val ≤ n := factorization_primePower_le hp
    have hpowpos : 0 < p.val ^ n.factorization p.val := pow_pos hprime.pos _
    omega⟩

lemma factorizationCoord_succ (n N : ℕ) (hnN : n ≤ N)
    (p : {p : ℕ // p ∈ n.primeFactors}) :
    (factorizationCoord n N hnN p).val + 1 = p.val ^ n.factorization p.val := by
  have hp := p.prop
  have hprime : p.val.Prime := (Nat.mem_primeFactors.mp hp).1
  have hpowpos : 0 < p.val ^ n.factorization p.val := pow_pos hprime.pos _
  simp [factorizationCoord]
  omega

lemma factorizationCoord_injective (n N : ℕ) (hnN : n ≤ N) :
    Function.Injective (factorizationCoord n N hnN) := by
  intro a b hab
  apply Subtype.ext
  have hval := congrArg Fin.val hab
  have hsucc_a := factorizationCoord_succ n N hnN a
  have hsucc_b := factorizationCoord_succ n N hnN b
  have hpow : a.val ^ n.factorization a.val = b.val ^ n.factorization b.val := by
    rw [← hsucc_a, ← hsucc_b, hval]
  have hap : a.val.Prime := (Nat.mem_primeFactors.mp a.prop).1
  have hbp : b.val.Prime := (Nat.mem_primeFactors.mp b.prop).1
  have hae : n.factorization a.val ≠ 0 := by
    have := factorization_pos_of_mem_primeFactors a.prop
    omega
  have hdiv : a.val ∣ b.val ^ n.factorization b.val := by
    rw [← hpow]
    exact dvd_pow_self a.val hae
  have hdvd : a.val ∣ b.val := hap.dvd_of_dvd_pow hdiv
  exact (Nat.prime_dvd_prime_iff_eq hap hbp).mp hdvd

lemma factorizationCoord_isPrimePower (n N : ℕ) (hnN : n ≤ N)
    (p : {p : ℕ // p ∈ n.primeFactors}) :
    IsPrimePowerNat ((factorizationCoord n N hnN p).val + 1) := by
  rw [factorizationCoord_succ]
  exact isPrimePowerNat_prime_pow (Nat.mem_primeFactors.mp p.prop).1
    (factorization_pos_of_mem_primeFactors p.prop)

lemma roundingFun_eq_prod_bitSign {N n : ℕ} (hnN : n ≤ N)
    (ω : Fin N → Bool) :
    roundingFun N ω n =
      ∏ i ∈ n.primeFactors.attach.image (factorizationCoord n N hnN),
        bitSign (ω i) := by
  classical
  let φ := factorizationCoord n N hnN
  unfold roundingFun
  refine Finset.prod_bij
    (s := n.primeFactors)
    (t := n.primeFactors.attach.image φ)
    (f := fun p => primePowerRoundingValue N ω (p ^ n.factorization p))
    (g := fun i => bitSign (ω i))
    (i := fun p hp => φ ⟨p, hp⟩) ?_ ?_ ?_ ?_
  · intro p hp
    exact Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩
  · intro p hp q hq heq
    have hpq := factorizationCoord_injective n N hnN heq
    exact congrArg Subtype.val hpq
  · intro b hb
    rw [Finset.mem_image] at hb
    rcases hb with ⟨a, ha, rfl⟩
    exact ⟨a.val, a.prop, rfl⟩
  · intro p hp
    have hk : IsPrimePowerNat (p ^ n.factorization p) :=
      isPrimePowerNat_prime_pow (Nat.mem_primeFactors.mp hp).1
        (factorization_pos_of_mem_primeFactors hp)
    have hle : p ^ n.factorization p ≤ N :=
      (factorization_primePower_le hp).trans hnN
    change primePowerRoundingValue N ω (p ^ n.factorization p) =
      bitSign (ω (φ ⟨p, hp⟩))
    rw [primePowerRoundingValue_eq_bitSign ω hk hle]
    have hidx : (⟨p ^ n.factorization p - 1, by
        have hk2 := IsPrimePowerNat.two_le hk; omega⟩ : Fin N) = φ ⟨p, hp⟩ := by
      ext
      rfl
    rw [hidx]

lemma multiplicative_prod_primeFactors_real {f : ℕ → ℝ} (hf : IsMultiplicativeReal f)
    {n : ℕ} (hn : 1 ≤ n) :
    f n = ∏ p ∈ n.primeFactors, f (p ^ n.factorization p) := by
  let fc : ℕ → ℂ := fun k => (f k : ℂ)
  have hfc : IsMultiplicative fc := by
    constructor
    · change (f 1 : ℂ) = 1
      rw [hf.one]
      norm_num
    · intro m n hm hn hcop
      change (f (m * n) : ℂ) = (f m : ℂ) * (f n : ℂ)
      rw [hf.mul hm hn hcop]
      push_cast
      rfl
  have h := multiplicative_prod_primeFactors hfc hn
  apply Complex.ofReal_injective
  push_cast
  exact h

lemma prod_f_over_factorizationCoords {f : ℕ → ℝ} (hf : IsMultiplicativeReal f)
    {n N : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) :
    (∏ i ∈ n.primeFactors.attach.image (factorizationCoord n N hnN), f (i.val + 1)) =
      f n := by
  classical
  let φ := factorizationCoord n N hnN
  rw [multiplicative_prod_primeFactors_real hf hn]
  refine (Finset.prod_bij
    (s := n.primeFactors)
    (t := n.primeFactors.attach.image φ)
    (f := fun p => f (p ^ n.factorization p))
    (g := fun i => f (i.val + 1))
    (i := fun p hp => φ ⟨p, hp⟩) ?_ ?_ ?_ ?_).symm
  · intro p hp
    exact Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩
  · intro p hp q hq heq
    exact congrArg Subtype.val (factorizationCoord_injective n N hnN heq)
  · intro b hb
    rw [Finset.mem_image] at hb
    rcases hb with ⟨a, ha, rfl⟩
    exact ⟨a.val, a.prop, rfl⟩
  · intro p hp
    have hsucc := factorizationCoord_succ n N hnN ⟨p, hp⟩
    dsimp [φ]
    rw [hsucc]

theorem mean_roundingFun {f : ℕ → ℝ} (hf : IsMultiplicativeReal f) {N n : ℕ}
    (hn : 1 ≤ n) (hnN : n ≤ N) :
    (∑ ω : Fin N → Bool, roundingWeight f N ω * roundingFun N ω n) = f n := by
  classical
  have hT : ∀ i ∈ n.primeFactors.attach.image (factorizationCoord n N hnN),
      IsPrimePowerNat (i.val + 1) := by
    intro i hi
    rw [Finset.mem_image] at hi
    rcases hi with ⟨a, ha, rfl⟩
    exact factorizationCoord_isPrimePower n N hnN a
  calc
    (∑ ω : Fin N → Bool, roundingWeight f N ω * roundingFun N ω n)
        = ∑ ω : Fin N → Bool,
            roundingWeight f N ω *
              ∏ i ∈ n.primeFactors.attach.image (factorizationCoord n N hnN),
                bitSign (ω i) := by
          refine Finset.sum_congr rfl ?_
          intro ω _
          rw [roundingFun_eq_prod_bitSign hnN ω]
    _ = ∏ i ∈ n.primeFactors.attach.image (factorizationCoord n N hnN),
          f (i.val + 1) := sum_roundingWeight_mul_prod_sign _ hT
    _ = f n := prod_f_over_factorizationCoords hf hn hnN

/-- A finite probabilistic model of a multiplicative `{−1,+1}`-valued function
on `Fin N → Bool` whose prime-power coordinates are independent signs with
prescribed mean `f`. -/
structure RandomRoundingModel (N : ℕ) (f : ℕ → ℝ) where
  weight : (Fin N → Bool) → ℝ
  h : (Fin N → Bool) → ℕ → ℝ
  weight_nonneg : ∀ ω : Fin N → Bool, 0 ≤ weight ω
  weight_sum_one : (∑ ω : Fin N → Bool, weight ω) = 1
  h_multiplicative : ∀ ω : Fin N → Bool, IsMultiplicativeReal (h ω)
  h_pm_one : ∀ (ω : Fin N → Bool) (n : ℕ), 1 ≤ n → h ω n = 1 ∨ h ω n = -1
  h_coord_independent : ∀ S : Finset (Fin N),
    (∀ i ∈ S, IsPrimePowerNat (i.val + 1)) →
      (∑ ω : Fin N → Bool, weight ω * ∏ i ∈ S, h ω (i.val + 1)) =
        ∏ i ∈ S, f (i.val + 1)
  h_primePower_mean : ∀ (p j : ℕ), p.Prime → 1 ≤ j → p ^ j ≤ N →
    (∑ ω : Fin N → Bool, weight ω * h ω (p ^ j)) = f (p ^ j)

/-- The probabilistic rounding statement of Proposition 2.1(ii) of
`arXiv:1509.05422v4`. -/
def RandomRoundingStatement : Prop :=
  ∀ (N : ℕ) (f : ℕ → ℝ),
    IsMultiplicativeReal f →
    (∀ n : ℕ, 1 ≤ n → 0 ≤ f n ∧ f n ≤ 1) →
    ∃ model : RandomRoundingModel N f,
      ∀ n : ℕ, 1 ≤ n → n ≤ N →
        (∑ ω : Fin N → Bool, model.weight ω * model.h ω n) = f n

theorem randomRounding : RandomRoundingStatement := by
  intro N f hf hf01
  let model : RandomRoundingModel N f :=
    { weight := roundingWeight f N
      h := roundingFun N
      weight_nonneg := fun ω => by
        unfold roundingWeight
        exact Finset.prod_nonneg fun i hi =>
          bitWeight_nonneg hf01 (by omega : 1 ≤ i.val + 1) (ω i)
      weight_sum_one := sum_roundingWeight f N
      h_multiplicative := fun ω => roundingFun_isMultiplicative N ω
      h_pm_one := fun ω n _ => roundingFun_pm_one N ω n
      h_coord_independent := fun S hS => by
        have hprod : ∀ ω : Fin N → Bool,
            (∏ i ∈ S, roundingFun N ω (i.val + 1)) =
              ∏ i ∈ S, bitSign (ω i) := by
          intro ω
          refine Finset.prod_congr rfl ?_
          intro i hi
          exact roundingFun_coord_eq_bitSign ω i (hS i hi)
        calc
          (∑ ω : Fin N → Bool,
              roundingWeight f N ω * ∏ i ∈ S, roundingFun N ω (i.val + 1))
              = ∑ ω : Fin N → Bool,
                  roundingWeight f N ω * ∏ i ∈ S, bitSign (ω i) := by
                refine Finset.sum_congr rfl ?_
                intro ω _
                rw [hprod ω]
          _ = ∏ i ∈ S, f (i.val + 1) :=
                sum_roundingWeight_mul_prod_sign S hS
      h_primePower_mean := fun p j hp hj hjN => by
        have hle : 1 ≤ p ^ j := Nat.one_le_pow j p hp.pos
        exact mean_roundingFun hf hle hjN }
  refine ⟨model, ?_⟩
  intro n hn hnN
  exact mean_roundingFun hf hn hnN

end ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux
