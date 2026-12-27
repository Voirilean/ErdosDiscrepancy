import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.Defs

noncomputable section

open scoped BigOperators Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-! # Ford Lemma 4.1: statement pin with the corrected `A`-term constant

This module pins the statement of Ford's Lemma 4.1 (Kevin Ford, *Vinogradov's integral and
bounds for the Riemann zeta function*, Proc. London Math. Soc. (3) 85 (2002), 565–633,
arXiv:1910.08209, p. 30) together with the definitions (squarefree kernel `s₀`, the divisor
relation `x D(Q) y` of p. 30, the Jacobian `J(x)` of (4.2)) and the four-class decomposition
used in the proof (pp. 30–35).

The `A`-term constant is `(8 * e * t^2)^{2/η}` instead of the printed `(2^{2t^2})^{2/η}`: the
proof on p. 33 gives `S₀ ≤ (8s)^2 (8 e t^2)^{2/η} |C(P,R)| P^{1/r} J_{s-1,k,h}(C(P,R))`, and
the replacement `8 e t^2 ≤ 2^{2 t^2}` only holds for `t ≥ 2`; the case `t = k - h + 1 = 1`
(i.e. `h = k`) is allowed by the hypotheses of Lemma 4.1.  See
`docs/shared/notes/M02D6C2A1CBD-statement-constant-fix.md` for the full analysis.

This is a statement-only module (maintenance card `FIX_M02D6C2A1CBD_CONST`); the proof of
`VKLemma41Statement` is the task of card `M02D6C2A1CBD`.
-/

/-! ## The squarefree kernel `s₀` -/

/-- `s₀(n)`: the squarefree kernel (radical) of `n`, i.e. the product of the distinct primes
dividing `n`.  By convention `s₀(0) = 1` (the empty product). -/
def VKSqfreeKernel (n : ℕ) : ℕ := n.factorization.support.prod id

theorem VKSqfreeKernel_pos (n : ℕ) : 0 < VKSqfreeKernel n := by
  unfold VKSqfreeKernel
  apply Finset.prod_pos
  intro p hp
  exact (Nat.prime_of_mem_primeFactors (by simpa using hp)).pos

theorem VKSqfreeKernel_dvd (n : ℕ) : VKSqfreeKernel n ∣ n := by
  simpa [VKSqfreeKernel] using Nat.prod_primeFactors_dvd n

/-- The factorization of the squarefree kernel: its `p`-adic valuation is `1` exactly for
the primes dividing `n` and `0` otherwise. -/
theorem VKSqfreeKernel_factorization (n p : ℕ) :
    (VKSqfreeKernel n).factorization p =
      if p ∈ n.factorization.support then 1 else 0 := by
  classical
  unfold VKSqfreeKernel
  rw [Nat.factorization_prod (g := id)]
  · rw [Finsupp.finset_sum_apply]
    have h1 : ∀ x ∈ n.factorization.support,
        (id x : ℕ).factorization p = if x = p then 1 else 0 := by
      intro x hx
      have hx' : x.Prime := Nat.prime_of_mem_primeFactors (by simpa using hx)
      rw [id, Nat.Prime.factorization hx']
      simp [Finsupp.single_apply]
    rw [Finset.sum_congr rfl h1]
    simp
  · intro x hx
    exact (Nat.prime_of_mem_primeFactors (by simpa using hx)).ne_zero

theorem VKSqfreeKernel_squarefree (n : ℕ) : Squarefree (VKSqfreeKernel n) := by
  rw [Nat.squarefree_iff_factorization_le_one (VKSqfreeKernel_pos n).ne']
  intro p
  rw [VKSqfreeKernel_factorization]
  split_ifs <;> omega

/-- `p ∣ m ↔ v_p(m) ≠ 0` for a prime `p` and a nonzero `m`. -/
private theorem dvd_iff_factorization_ne_zero {m p : ℕ} (hp : p.Prime) (hm : m ≠ 0) :
    p ∣ m ↔ m.factorization p ≠ 0 := by
  constructor
  · intro h h0
    rw [Nat.factorization_eq_zero_iff] at h0
    rcases h0 with h0 | h0 | h0
    · exact h0 hp
    · exact h0 h
    · exact hm h0
  · intro h
    by_contra hc
    exact h (by rw [Nat.factorization_eq_zero_iff]; exact Or.inr (Or.inl hc))

/-- For a prime `p` and a nonzero `n`, `p` divides the squarefree kernel of `n` iff `p`
divides `n`.  (The nonzero hypothesis is necessary: `s₀(0) = 1` while every prime divides
`0`.) -/
theorem prime_dvd_VKSqfreeKernel {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    p ∣ VKSqfreeKernel n ↔ p ∣ n := by
  have hk : VKSqfreeKernel n ≠ 0 := (VKSqfreeKernel_pos n).ne'
  rw [dvd_iff_factorization_ne_zero hp hk, dvd_iff_factorization_ne_zero hp hn,
    VKSqfreeKernel_factorization]
  by_cases h : n.factorization p = 0
  · have hnot : p ∉ n.factorization.support := Finsupp.not_mem_support_iff.mpr h
    rw [if_neg hnot]
    simp [h]
  · have hmem : p ∈ n.factorization.support := Finsupp.mem_support_iff.mpr h
    rw [if_pos hmem]
    simp [h]

/-- Divisibility of squarefree kernels characterises inclusion of sets of prime divisors
(for nonzero integers). -/
theorem VKSqfreeKernel_dvd_iff {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    VKSqfreeKernel a ∣ VKSqfreeKernel b ↔ ∀ p : ℕ, p.Prime → p ∣ a → p ∣ b := by
  constructor
  · intro h p hp hpa
    exact (prime_dvd_VKSqfreeKernel hp hb).1
      (dvd_trans ((prime_dvd_VKSqfreeKernel hp ha).2 hpa) h)
  · intro h
    have hka : VKSqfreeKernel a ≠ 0 := (VKSqfreeKernel_pos a).ne'
    have hkb : VKSqfreeKernel b ≠ 0 := (VKSqfreeKernel_pos b).ne'
    rw [← Nat.factorization_le_iff_dvd hka hkb, Finsupp.le_def]
    intro p
    rw [VKSqfreeKernel_factorization, VKSqfreeKernel_factorization]
    by_cases hp : p.Prime
    · by_cases hmb : p ∈ b.factorization.support
      · have hle : (if p ∈ a.factorization.support then (1 : ℕ) else 0) ≤ 1 := by
          split_ifs <;> omega
        rw [if_pos hmb]
        exact hle
      · have hpb : ¬ p ∣ b := by
          intro hd
          exact hmb (by rw [Finsupp.mem_support_iff]; exact (dvd_iff_factorization_ne_zero hp hb).1 hd)
        have hpa : ¬ p ∣ a := fun hd => hpb (h p hp hd)
        have hma : p ∉ a.factorization.support := by
          rw [Finsupp.mem_support_iff]
          exact fun hc => hpa ((dvd_iff_factorization_ne_zero hp ha).2 hc)
        rw [if_neg hmb, if_neg hma]
    · have hmb : p ∉ b.factorization.support := by
        intro hmem
        exact hp (Nat.prime_of_mem_primeFactors (by simpa using hmem))
      have hma : p ∉ a.factorization.support := by
        intro hmem
        exact hp (Nat.prime_of_mem_primeFactors (by simpa using hmem))
      rw [if_neg hmb, if_neg hma]

/-! ## The divisor relation `x D(Q) y` (Ford, p. 30) -/

/-- Ford's relation `x D(Q) y` (p. 30): there is a divisor `d` of `x` with `d ≤ Q` such that
`s₀(x/d)` divides `s₀(y)`.  Here `y` is the integer `J(x)` (the Jacobian (4.2)). -/
def VKDvdRel (Q : ℝ) (x : ℕ) (y : ℤ) : Prop :=
  ∃ d : ℕ, d ∣ x ∧ (d : ℝ) ≤ Q ∧ VKSqfreeKernel (x / d) ∣ VKSqfreeKernel y.natAbs

/-! ## The Jacobian `J(x)` of (4.2) -/

/-- The Jacobian `J(x) = det ((h+j) x_i^{h+j-1})_{0 ≤ i,j < t}` of Ford (4.2), an integer
(times the `t!` convention of the paper's displayed determinant). -/
def VKJac41 (h k t : ℕ) (x : Fin t → ℕ) : ℤ :=
  Matrix.det (fun i j : Fin t =>
    (((h + (j : ℕ) : ℕ) : ℤ) * ((x i : ℤ) ^ (h + (j : ℕ) - 1))))

/-- Vandermonde factorisation of `J(x)` (for `t + h = k + 1`):
`J(x) = (∏_j (h+j)) (∏_i x_i^{h-1}) ∏_{i<j} (x_j - x_i)`. -/
theorem VKJac41_eq_prod {h k t : ℕ} (hh : 1 ≤ h) (htk : t + h = k + 1) (x : Fin t → ℕ) :
    VKJac41 h k t x =
      (∏ j : Fin t, ((h + (j : ℕ) : ℕ) : ℤ)) *
        (∏ i : Fin t, (x i : ℤ) ^ (h - 1)) *
        (∏ i : Fin t, ∏ j ∈ Finset.Ioi i, ((x j : ℤ) - (x i : ℤ))) := by
  have hM : (fun i j : Fin t =>
        (((h + (j : ℕ) : ℕ) : ℤ) * ((x i : ℤ) ^ (h + (j : ℕ) - 1))))
      = Matrix.diagonal (fun i : Fin t => (x i : ℤ) ^ (h - 1)) *
          Matrix.vandermonde (fun i : Fin t => (x i : ℤ)) *
          Matrix.diagonal (fun j : Fin t => ((h + (j : ℕ) : ℕ) : ℤ)) := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.vandermonde_apply]
    have hexp : h + (j : ℕ) - 1 = (h - 1) + (j : ℕ) := by omega
    rw [hexp, pow_add]
    ring
  rw [VKJac41, hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
    Matrix.det_vandermonde]
  ring

/-- `J(x) ≠ 0` for pairwise distinct positive entries (and `2 ≤ h`, `t + h = k + 1`). -/
theorem VKJac41_ne_zero {h k t : ℕ} {x : Fin t → ℕ} (hh : 2 ≤ h) (htk : t + h = k + 1)
    (hpos : ∀ i, 0 < x i) (hinj : Function.Injective x) : VKJac41 h k t x ≠ 0 := by
  rw [VKJac41_eq_prod (by omega) htk x]
  rw [mul_ne_zero_iff, mul_ne_zero_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [Finset.prod_ne_zero_iff]
    intro j _
    exact_mod_cast (show (h + (j : ℕ) : ℕ) ≠ 0 by omega)
  · rw [Finset.prod_ne_zero_iff]
    intro i _
    exact pow_ne_zero _ (by exact_mod_cast (Nat.pos_iff_ne_zero.mp (hpos i)))
  · rw [Finset.prod_ne_zero_iff]
    intro i _
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    have hij : (i : ℕ) < (j : ℕ) := by simpa using hj
    have hne : x i ≠ x j := by
      intro hEq
      exact (ne_of_lt hij) (by simpa using congrArg Fin.val (hinj hEq))
    have hsub : (x j : ℤ) - (x i : ℤ) ≠ 0 := by
      intro h0
      exact hne (by exact_mod_cast (sub_eq_zero.mp h0).symm)
    exact hsub

/-! ## Truncation `x ↦ (x_1, …, x_t)` -/

/-- The first `t` coordinates of a tuple `x : Fin s → ℕ`, padded with zeros if `t > s`. -/
def VKPrefix (s t : ℕ) (x : Fin s → ℕ) : Fin t → ℕ :=
  fun i => if h : (i : ℕ) < s then x ⟨(i : ℕ), h⟩ else 0

/-! ## The classes `S₁, S₂, S₃` of Ford (pp. 30–35) and the counts `S₀, …, S₄` -/

/-- `S₁`: some coordinate of `x` or `y` is `≤ P^{1/5}`. -/
def VKClassS1 (s : ℕ) (P : ℝ) (x y : Fin s → ℕ) : Prop :=
  ∃ i : Fin s, (x i : ℝ) ≤ P ^ ((1 : ℝ) / 5) ∨ (y i : ℝ) ≤ P ^ ((1 : ℝ) / 5)

/-- `S₂`: two of the first `t` coordinates of `x` coincide, or likewise for `y`. -/
def VKClassS2 (t s : ℕ) (x y : Fin s → ℕ) : Prop :=
  ∃ i j : Fin s, (i : ℕ) < (j : ℕ) ∧ (j : ℕ) < t ∧ (x i = x j ∨ y i = y j)

/-- The existential condition defining the class `S₃`: some coordinate `i ≥ t` satisfies
`x_i D(P^{1/r}) J(x)` or `y_i D(P^{1/r}) J(y)`. -/
def VKExistsDvd (k h t s r : ℕ) (P : ℝ) (x y : Fin s → ℕ) : Prop :=
  ∃ i : Fin s, t ≤ (i : ℕ) ∧
    (VKDvdRel (P ^ ((1 : ℝ) / (r : ℝ))) (x i) (VKJac41 h k t (VKPrefix s t x)) ∨
      VKDvdRel (P ^ ((1 : ℝ) / (r : ℝ))) (y i) (VKJac41 h k t (VKPrefix s t y)))

/-- `S₃`: `(x,y)` is in none of `S₁`, `S₂`, and some coordinate `i ≥ t` satisfies the
divisor relation of Ford p. 30. -/
def VKClassS3 (k h t s r : ℕ) (P : ℝ) (x y : Fin s → ℕ) : Prop :=
  ¬ VKClassS1 s P x y ∧ ¬ VKClassS2 t s x y ∧ VKExistsDvd k h t s r P x y

/-- Solutions `(x, y)` of the incomplete Vinogradov system with all coordinates in `B`
which additionally satisfy a class predicate `p`. -/
def VKSolAux (s k h : ℕ) (B : Finset ℕ)
    (p : (Fin s → ℕ) → (Fin s → ℕ) → Prop) : ℕ :=
  Fintype.card { xy : (Fin s → B) × (Fin s → B) //
    (∀ j ∈ Finset.Icc h k,
      ∑ i : Fin s, ((xy.1 i : ℕ) ^ j) = ∑ i : Fin s, ((xy.2 i : ℕ) ^ j)) ∧
    p (fun i => (xy.1 i : ℕ)) (fun i => (xy.2 i : ℕ)) }

/-- `S₀ = J_{s,k,h}(C(P,R))`: all solutions. -/
def VKLemma41S0 (s k h : ℕ) (P R : ℝ) : ℕ :=
  VKIncompleteCount s k h (VKSmoothSet P R)

/-- `S₁`: solutions in the class `S₁`. -/
def VKLemma41S1 (k h t s r : ℕ) (P R : ℝ) : ℕ :=
  VKSolAux s k h (VKSmoothSet P R) (fun x y => VKClassS1 s P x y)

/-- `S₂`: solutions outside `S₁` belonging to the class `S₂`. -/
def VKLemma41S2 (k h t s r : ℕ) (P R : ℝ) : ℕ :=
  VKSolAux s k h (VKSmoothSet P R) (fun x y => ¬ VKClassS1 s P x y ∧ VKClassS2 t s x y)

/-- `S₃`: solutions in the class `S₃`. -/
def VKLemma41S3 (k h t s r : ℕ) (P R : ℝ) : ℕ :=
  VKSolAux s k h (VKSmoothSet P R) (fun x y => VKClassS3 k h t s r P x y)

/-- `S₄`: solutions outside `S₁`, `S₂` and the `S₃` existential. -/
def VKLemma41S4 (k h t s r : ℕ) (P R : ℝ) : ℕ :=
  VKSolAux s k h (VKSmoothSet P R)
    (fun x y => ¬ VKClassS1 s P x y ∧ ¬ VKClassS2 t s x y ∧
      ¬ VKExistsDvd k h t s r P x y)

/-! ## The hypotheses, the two bounds `A` and `B`, and the statement -/

/-- Hypotheses (4.3) of Ford's Lemma 4.1 (p. 30), together with the standing assumptions
`R = P^η`, `k^2 < R`, `P^{1/2} ≤ |C(P,R)|` used in §4. -/
def VKLemma41Hyp (k h t s r : ℕ) (η P R : ℝ) : Prop :=
  8 ≤ h ∧ h ≤ k ∧ t + h = k + 1 ∧ t + 1 ≤ s ∧ h ≤ r ∧ r ≤ k ∧
    (8 * (s : ℝ)) ^ 20 < P ∧ R = P ^ η ∧ (k : ℝ) ^ 2 < R ∧
    P ^ ((1 : ℝ) / 2) ≤ ((VKSmoothSet P R).card : ℝ)

/-- The `A`-term of Lemma 4.1 with the corrected constant `(8 * e * t^2)^{2/η}` (instead of
the printed `(2^{2t^2})^{2/η}`, which is not derivable from the proof when `t = 1`). -/
def VKLemma41A (k h t s r : ℕ) (η P R : ℝ) : ℝ :=
  ((8 * (s : ℝ)) ^ 2 * ((8 * Real.exp 1 * (t : ℝ) ^ 2)) ^ (2 / η) * P ^ (1 / (r : ℝ))) ^
      ((s : ℝ) - (t : ℝ)) *
    (k : ℝ) ^ (t : ℝ) * ((VKSmoothSet P R).card : ℝ) ^ (s : ℝ)

/-- The `B`-term of Lemma 4.1 (unchanged from p. 30). -/
def VKLemma41B (k h t s r : ℕ) (η P R : ℝ) : ℝ :=
  4 * (k : ℝ) ^ (2 * (t : ℝ) * (1 / ((r : ℝ) * η) + 1)) *
    ((VKSmoothSet P R).card : ℝ) ^ (t : ℝ) *
    (P ^ (1 / (r : ℝ)) * R) ^ (((r : ℝ) - (h : ℝ)) * ((r : ℝ) - (h : ℝ) + 1) / 2) *
    (∑ q ∈ Finset.Ioc ⌊P ^ (1 / (r : ℝ))⌋₊ ⌊P ^ (1 / (r : ℝ)) * R⌋₊,
      (VKIncompleteCount (s - t) k h (VKSmoothSet (P / (q : ℝ)) R) : ℝ) ^
        (1 / (2 * (s : ℝ) - 2 * (t : ℝ)))) ^
      (2 * (s : ℝ) - 2 * (t : ℝ))

/-- Ford Lemma 4.1 (p. 30) with the corrected `A`-term constant `(8 * e * t^2)^{2/η}`:
for `k ≥ h ≥ 8`, `t + h = k + 1`, `s ≥ t + 1`, `h ≤ r ≤ k`, `P > (8s)^20`, `R = P^η > k²`
and `|C(P,R)| ≥ P^{1/2}`, one has `J_{s,k,h}(C(P,R)) ≤ max {A, B}`. -/
def VKLemma41Statement : Prop :=
  ∀ (k h t s r : ℕ) (η P R : ℝ), VKLemma41Hyp k h t s r η P R →
    (VKIncompleteCount s k h (VKSmoothSet P R) : ℝ) ≤
      max (VKLemma41A k h t s r η P R) (VKLemma41B k h t s r η P R)

/-! ## The four intermediate statement pins used by a split of `M02D6C2A1CBD` -/

/-- Basic definitions and lemmas for Lemma 4.1: the squarefree-kernel lemmas, the
Vandermonde factorisation and nonvanishing of `J(x)`, and the partition
`S₀ = S₁ + S₂ + S₃ + S₄` of the solution set. -/
def VKLemma41DefsStatement : Prop :=
  (∀ n : ℕ, 0 < VKSqfreeKernel n) ∧
  (∀ n : ℕ, VKSqfreeKernel n ∣ n) ∧
  (∀ n : ℕ, Squarefree (VKSqfreeKernel n)) ∧
  (∀ p n : ℕ, p.Prime → n ≠ 0 → (p ∣ VKSqfreeKernel n ↔ p ∣ n)) ∧
  (∀ a b : ℕ, a ≠ 0 → b ≠ 0 →
    (VKSqfreeKernel a ∣ VKSqfreeKernel b ↔ ∀ p : ℕ, p.Prime → p ∣ a → p ∣ b)) ∧
  (∀ (h k t : ℕ) (x : Fin t → ℕ), 1 ≤ h → t + h = k + 1 →
    VKJac41 h k t x =
      (∏ j : Fin t, ((h + (j : ℕ) : ℕ) : ℤ)) *
        (∏ i : Fin t, (x i : ℤ) ^ (h - 1)) *
        (∏ i : Fin t, ∏ j ∈ Finset.Ioi i, ((x j : ℤ) - (x i : ℤ)))) ∧
  (∀ (h k t : ℕ) (x : Fin t → ℕ), 2 ≤ h → t + h = k + 1 →
    (∀ i, 0 < x i) → Function.Injective x → VKJac41 h k t x ≠ 0) ∧
  (∀ (k h t s r : ℕ) (P R : ℝ),
    VKLemma41S0 s k h P R =
      VKLemma41S1 k h t s r P R + VKLemma41S2 k h t s r P R +
        VKLemma41S3 k h t s r P R + VKLemma41S4 k h t s r P R)

/-- Small-variation elimination (Ford (4.3), pp. 30–31): after removing `S₁` and `S₂`,
`S₀ ≤ 4 max(S₃, S₄)`. -/
def VKLemma41SmallVarStatement : Prop :=
  ∀ (k h t s r : ℕ) (η P R : ℝ), VKLemma41Hyp k h t s r η P R →
    (VKLemma41S0 s k h P R : ℝ) ≤
      4 * max (VKLemma41S3 k h t s r P R : ℝ) (VKLemma41S4 k h t s r P R : ℝ)

/-- The `S₃` case (Ford pp. 31–34) with the corrected constant: if `S₄ ≤ S₃` and
`S₀ ≤ 4 S₃`, then `S₀ ≤ A`. -/
def VKLemma41CaseS3Statement : Prop :=
  ∀ (k h t s r : ℕ) (η P R : ℝ), VKLemma41Hyp k h t s r η P R →
    VKLemma41S4 k h t s r P R ≤ VKLemma41S3 k h t s r P R →
    (VKLemma41S0 s k h P R : ℝ) ≤ 4 * (VKLemma41S3 k h t s r P R : ℝ) →
    (VKLemma41S0 s k h P R : ℝ) ≤ VKLemma41A k h t s r η P R

/-- The `S₄` case (Ford pp. 34–35): if `S₃ < S₄` and `S₀ ≤ 4 S₄`, then `S₀ ≤ B`. -/
def VKLemma41CaseS4Statement : Prop :=
  ∀ (k h t s r : ℕ) (η P R : ℝ), VKLemma41Hyp k h t s r η P R →
    VKLemma41S3 k h t s r P R < VKLemma41S4 k h t s r P R →
    (VKLemma41S0 s k h P R : ℝ) ≤ 4 * (VKLemma41S4 k h t s r P R : ℝ) →
    (VKLemma41S0 s k h P R : ℝ) ≤ VKLemma41B k h t s r η P R


/-! ## The partition `S₀ = S₁ + S₂ + S₃ + S₄` -/

set_option maxHeartbeats 2000000 in
/-- All the elementary ingredients of the statement pin of Lemma 4.1 (`VKLemma41DefsStatement`),
proved: the squarefree-kernel lemmas, the Vandermonde factorisation and nonvanishing of
`J(x)`, and the partition `S₀ = S₁ + S₂ + S₃ + S₄`. -/
theorem vk_lemma41Defs : VKLemma41DefsStatement := by
  refine ⟨VKSqfreeKernel_pos, VKSqfreeKernel_dvd, VKSqfreeKernel_squarefree, ?_, ?_, ?_, ?_, ?_⟩
  · intro p n hp hn
    exact prime_dvd_VKSqfreeKernel hp hn
  · intro a b ha hb
    exact VKSqfreeKernel_dvd_iff ha hb
  · intro h k t x hh htk
    exact VKJac41_eq_prod hh htk x
  · intro h k t x hh htk hpos hinj
    exact VKJac41_ne_zero hh htk hpos hinj
  · intro k h t s r P R
    classical
    unfold VKLemma41S0 VKLemma41S1 VKLemma41S2 VKLemma41S3 VKLemma41S4
    unfold VKIncompleteCount VKSolAux VKClassS3
    simp only [Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro a _
    by_cases hA : VKClassS1 s P (fun i => (a.1 i : ℕ)) (fun i => (a.2 i : ℕ)) <;>
      by_cases hB : VKClassS2 t s (fun i => (a.1 i : ℕ)) (fun i => (a.2 i : ℕ)) <;>
      by_cases hC : VKExistsDvd k h t s r P (fun i => (a.1 i : ℕ)) (fun i => (a.2 i : ℕ)) <;>
      simp [hA, hB, hC]

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
