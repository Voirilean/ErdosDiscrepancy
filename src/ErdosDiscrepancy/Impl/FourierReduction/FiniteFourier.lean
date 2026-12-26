import Mathlib
import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Impl.FourierReduction.CMFSpace

/-!
# Finite Fourier reduction on `(ZMod M)^r`

This module proves `ErdosDiscrepancy.Impl.FourierReduction.finite_fourier_reduction`,
the finite Fourier-analytic construction in Section 2 (`\ref{fourier-sec}`) of
Terence Tao, *The Erdős discrepancy problem*, Discrete Analysis 2016:1
(`arXiv:1509.05363`).

Given a complex Hilbert space `H`, a unit-norm sequence `f : ℕ → H` with bounded
homogeneous-progression sums `‖∑_{j=1}^n f(jd)‖ ≤ C`, and `X ≥ 1`, we choose a modulus
`M > X` with `r X^3 / M ≤ 2C + 1`, where `r` is the number of primes up to `X`.
On the finite abelian group `G = (ZMod M)^r` we set `F(x) = f(∏ p_i^{x_i})`, form its
finite Fourier transform, and obtain a probability distribution `p(ξ) = ‖F̂(ξ)‖²` on `G`.
The Plancherel identity and an estimate separating good and exceptional shifts show that
the random completely multiplicative function `g_ξ` with `g_ξ(p_i) = stdAddChar (ξ_i)`
satisfies `∫ ‖∑_{j=1}^n g(j)‖² ≤ (C + 1)²` for all `n ≤ X`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false

open scoped BigOperators
open MeasureTheory

noncomputable section

namespace FourierScratch

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (M : ℕ) [NeZero M]

def chi (ξ x : ι → ZMod M) : ℂ := ∏ i : ι, ZMod.stdAddChar (x i * ξ i)

lemma norm_stdAddChar (a : ZMod M) : ‖ZMod.stdAddChar a‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  have h : (ZMod.toCircle a : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := (ZMod.toCircle a).2
  rw [Metric.mem_sphere, dist_zero_right] at h
  exact h

lemma chi_zero_right (ξ : ι → ZMod M) : chi M ξ 0 = 1 := by
  simp [chi]

lemma chi_add_right (ξ x y : ι → ZMod M) :
    chi M ξ (x + y) = chi M ξ x * chi M ξ y := by
  simp only [chi, Pi.add_apply, add_mul]
  have hfac : ∀ i : ι, ZMod.stdAddChar (x i * ξ i + y i * ξ i)
      = ZMod.stdAddChar (x i * ξ i) * ZMod.stdAddChar (y i * ξ i) :=
    fun i => AddChar.map_add_eq_mul' ZMod.stdAddChar _ _
  simp_rw [hfac]
  have hmul : ∏ i : ι, (ZMod.stdAddChar (x i * ξ i) * ZMod.stdAddChar (y i * ξ i))
      = (∏ i : ι, ZMod.stdAddChar (x i * ξ i)) *
          ∏ i : ι, ZMod.stdAddChar (y i * ξ i) := by
    simpa using (Finset.prod_mul_distrib (s := Finset.univ)
      (f := fun i => ZMod.stdAddChar (x i * ξ i))
      (g := fun i => ZMod.stdAddChar (y i * ξ i)))
  rw [hmul]

lemma chi_norm (ξ x : ι → ZMod M) : ‖chi M ξ x‖ = 1 := by
  rw [chi, norm_prod]
  refine Finset.prod_eq_one fun i _ => ?_
  exact norm_stdAddChar M _

lemma chi_neg_right (ξ x : ι → ZMod M) : chi M ξ (-x) = (chi M ξ x)⁻¹ := by
  have h : chi M ξ (-x) * chi M ξ x = 1 := by
    rw [← chi_add_right, neg_add_cancel, chi_zero_right]
  exact eq_inv_of_mul_eq_one_left h

lemma star_stdAddChar (a : ZMod M) : star (ZMod.stdAddChar a) = ZMod.stdAddChar (-a) := by
  have hnorm := norm_stdAddChar M a
  have hinv : (ZMod.stdAddChar a)⁻¹ = star (ZMod.stdAddChar a) := by
    rw [Complex.star_def, ← Complex.inv_eq_conj hnorm]
  rw [← hinv, ← AddChar.map_neg_eq_inv]

lemma chi_star (ξ x : ι → ZMod M) : star (chi M ξ x) = chi M ξ (-x) := by
  simp only [chi, star_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [star_stdAddChar, Pi.neg_apply, neg_mul]

lemma sum_chi (z : ι → ZMod M) :
    ∑ ξ : ι → ZMod M, chi M ξ z
      = if z = 0 then (Fintype.card (ι → ZMod M) : ℂ) else 0 := by
  have hsum : ∑ ξ : ι → ZMod M, chi M ξ z
      = ∏ i : ι, ∑ a : ZMod M, ZMod.stdAddChar (z i * a) := by
    simp only [chi]
    rw [Finset.prod_univ_sum (fun _ => Finset.univ)
      (fun (i : ι) (a : ZMod M) => ZMod.stdAddChar (z i * a))]
    simp
  rw [hsum]
  by_cases hz : z = 0
  · subst hz
    have hfac : ∀ i : ι, ∑ a : ZMod M, ZMod.stdAddChar ((0 : ι → ZMod M) i * a)
        = (M : ℂ) := by
      intro i
      simp [ZMod.card]
    simp_rw [hfac]
    rw [Finset.prod_const]
    simp [Fintype.card_fun, ZMod.card]
  · push_neg at hz
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
    have hzero : ∑ a : ZMod M, ZMod.stdAddChar (z i * a) = 0 := by
      have hne : ZMod.stdAddChar.mulShift (z i) ≠ 1 := by
        intro h
        have h1 : (ZMod.stdAddChar.mulShift (z i)) (1 : ZMod M) =
            (1 : AddChar (ZMod M) ℂ) (1 : ZMod M) := by
          rw [h]
        have h2 : ZMod.stdAddChar (z i) = ZMod.stdAddChar (0 : ZMod M) := by
          simpa [AddChar.mulShift_apply] using h1
        exact hi (ZMod.injective_stdAddChar h2)
      simpa [AddChar.mulShift_apply] using AddChar.sum_eq_zero_of_ne_one hne
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero]
    simp [hz]

end FourierScratch

namespace FourierScratch

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (M : ℕ) [NeZero M]

set_option linter.unusedSectionVars false

lemma sum_chi_star_mul (x y : ι → ZMod M) :
    ∑ ξ : ι → ZMod M, star (chi M ξ x) * chi M ξ y
      = if x = y then (Fintype.card (ι → ZMod M) : ℂ) else 0 := by
  have h : ∀ ξ : ι → ZMod M, star (chi M ξ x) * chi M ξ y = chi M ξ (y - x) := by
    intro ξ
    rw [chi_star, ← chi_add_right]
    congr 1
    abel
  simp_rw [h]
  rw [sum_chi]
  have hxy : (y - x = 0) ↔ (x = y) := by
    constructor
    · intro h0; exact (sub_eq_zero.mp h0).symm
    · intro h0; exact sub_eq_zero.mpr h0.symm
  by_cases hcase : x = y
  · have hne : y - x = 0 := sub_eq_zero.mpr hcase.symm
    simp [hcase, hne]
  · have hne : y - x ≠ 0 := fun h0 => hcase (sub_eq_zero.mp h0).symm
    simp [hcase, hne]

lemma card_G_pos : 0 < Fintype.card (ι → ZMod M) := by
  haveI : Nonempty (ι → ZMod M) := ⟨fun _ => 0⟩
  exact Fintype.card_pos

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def fhat (F : (ι → ZMod M) → H) (ξ : ι → ZMod M) : H :=
  ((Fintype.card (ι → ZMod M) : ℂ)⁻¹) •
    ∑ x : ι → ZMod M, chi M ξ (-x) • F x

theorem plancherel (F : (ι → ZMod M) → H) :
    ∑ ξ : ι → ZMod M, ‖fhat M F ξ‖ ^ 2
      = ((Fintype.card (ι → ZMod M) : ℝ)⁻¹) * ∑ x : ι → ZMod M, ‖F x‖ ^ 2 := by
  set n : ℕ := Fintype.card (ι → ZMod M)
  have hnpos : 0 < n := card_G_pos M
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hnpos.ne'
  let V : (ι → ZMod M) → H := fun ξ => ∑ x : ι → ZMod M, chi M ξ (-x) • F x
  have hfhat_eq : ∀ ξ, fhat M F ξ = ((n : ℂ)⁻¹) • V ξ := by intro ξ; rfl
  have hnorm : ∀ ξ : ι → ZMod M,
      ‖fhat M F ξ‖ ^ 2 = ((n : ℝ)⁻¹) ^ 2 * ‖V ξ‖ ^ 2 := by
    intro ξ
    rw [hfhat_eq ξ, norm_smul, mul_pow, norm_inv]
    have hcast : ‖(n : ℂ)‖ = (n : ℝ) := Complex.norm_natCast n
    rw [hcast]
  have hV_inner : ∀ ξ : ι → ZMod M,
      inner (V ξ) (V ξ) =
        ∑ x : ι → ZMod M, ∑ y : ι → ZMod M,
          (star (chi M ξ (-x)) * chi M ξ (-y)) * inner (F x) (F y) := by
    intro ξ
    simp only [V]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [inner_smul_left, inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [inner_smul_right]
    simp only [Complex.star_def]
    ac_rfl
  have hdiag : ∀ x : ι → ZMod M,
      ∑ y : ι → ZMod M, (if x = y then (n : ℂ) else 0) * inner (F x) (F y)
        = (n : ℂ) * inner (F x) (F x) := by
    intro x
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy
      have hxy : ¬ x = y := fun h => hy h.symm
      simp [hxy]
    · intro hx
      simp at hx
  have hinner_sum :
      ∑ ξ : ι → ZMod M, inner (V ξ) (V ξ)
        = (n : ℂ) * ∑ x : ι → ZMod M, inner (F x) (F x) := by
    simp_rw [hV_inner]
    rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    rw [← hdiag x]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_mul]
    have horth : ∑ ξ : ι → ZMod M, star (chi M ξ (-x)) * chi M ξ (-y)
        = if x = y then (n : ℂ) else 0 := by
      have := sum_chi_star_mul M (-x) (-y)
      simpa [n, neg_inj] using this
    rw [horth]
  have hreal : ∑ ξ : ι → ZMod M, ‖V ξ‖ ^ 2 = (n : ℝ) * ∑ x : ι → ZMod M, ‖F x‖ ^ 2 := by
    have htermV : ∀ ξ : ι → ZMod M, ‖V ξ‖ ^ 2 = Complex.re (inner (V ξ) (V ξ)) := by
      intro ξ
      exact (norm_sq_eq_inner (𝕜 := ℂ) (V ξ)).trans (RCLike.re_to_complex)
    have htermF : ∀ x : ι → ZMod M, ‖F x‖ ^ 2 = Complex.re (inner (F x) (F x)) := by
      intro x
      exact (norm_sq_eq_inner (𝕜 := ℂ) (F x)).trans (RCLike.re_to_complex)
    simp_rw [htermV]
    have hsumre : ∑ ξ : ι → ZMod M, Complex.re (inner (V ξ) (V ξ))
        = Complex.re (∑ ξ : ι → ZMod M, inner (V ξ) (V ξ)) :=
      (Complex.re_sum (Finset.univ) (fun ξ => inner (V ξ) (V ξ))).symm
    have hnc : (n : ℂ) = ((n : ℝ) : ℂ) := by norm_cast
    rw [hsumre, hinner_sum, hnc, Complex.re_ofReal_mul, Complex.re_sum]
    simp_rw [← htermF]
  calc
    ∑ ξ : ι → ZMod M, ‖fhat M F ξ‖ ^ 2
        = ∑ ξ : ι → ZMod M, (((n : ℝ)⁻¹) ^ 2 * ‖V ξ‖ ^ 2) := by
          simp_rw [hnorm]
    _ = ((n : ℝ)⁻¹) ^ 2 * ∑ ξ : ι → ZMod M, ‖V ξ‖ ^ 2 := by
          rw [Finset.mul_sum]
    _ = ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * ∑ x : ι → ZMod M, ‖F x‖ ^ 2) := by
          rw [hreal]
    _ = ((n : ℝ)⁻¹) * ∑ x : ι → ZMod M, ‖F x‖ ^ 2 := by
          field_simp [hnR]
          ring

end FourierScratch

namespace FourierScratch

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (M : ℕ) [NeZero M]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma sum_eq_sum_sub {G : Type*} [AddCommGroup G] [Fintype G]
    {β : Type*} [AddCommMonoid β] (f : G → β) (a : G) :
    ∑ x : G, f x = ∑ z : G, f (z - a) := by
  refine Fintype.sum_equiv (Equiv.addRight a) (fun x => f x) (fun z => f (z - a)) ?_
  intro x
  simp

lemma chi_neg_shift (ξ y z : ι → ZMod M) :
    chi M ξ (-(z - y)) = chi M ξ y * chi M ξ (-z) := by
  rw [← chi_add_right]
  congr 1
  abel

lemma fhat_sum_shift {J : Type*} (F : (ι → ZMod M) → H) (s : Finset J)
    (y : J → ι → ZMod M) (ξ : ι → ZMod M) :
    fhat M (fun x => ∑ j ∈ s, F (x + y j)) ξ
      = (∑ j ∈ s, chi M ξ (y j)) • fhat M F ξ := by
  set n : ℕ := Fintype.card (ι → ZMod M)
  have hshift : ∀ j : J,
      ∑ x : ι → ZMod M, chi M ξ (-x) • F (x + y j)
        = chi M ξ (y j) • ∑ z : ι → ZMod M, chi M ξ (-z) • F z := by
    intro j
    calc
      ∑ x : ι → ZMod M, chi M ξ (-x) • F (x + y j)
          = ∑ z : ι → ZMod M, chi M ξ (-(z - y j)) • F z := by
            rw [sum_eq_sum_sub (fun x => chi M ξ (-x) • F (x + y j)) (y j)]
            simp only [sub_add_cancel]
      _ = ∑ z : ι → ZMod M, chi M ξ (y j) • (chi M ξ (-z) • F z) := by
            simp_rw [chi_neg_shift, mul_smul]
      _ = chi M ξ (y j) • ∑ z : ι → ZMod M, chi M ξ (-z) • F z := by
            rw [Finset.smul_sum]
  simp only [fhat]
  have h1 : ∑ x : ι → ZMod M, chi M ξ (-x) • (∑ j ∈ s, F (x + y j))
      = ∑ j ∈ s, chi M ξ (y j) • ∑ z : ι → ZMod M, chi M ξ (-z) • F z := by
    calc
      ∑ x : ι → ZMod M, chi M ξ (-x) • (∑ j ∈ s, F (x + y j))
          = ∑ x : ι → ZMod M, ∑ j ∈ s, chi M ξ (-x) • F (x + y j) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.smul_sum]
      _ = ∑ j ∈ s, ∑ x : ι → ZMod M, chi M ξ (-x) • F (x + y j) := by
              rw [Finset.sum_comm]
      _ = ∑ j ∈ s, chi M ξ (y j) • ∑ z : ι → ZMod M, chi M ξ (-z) • F z := by
              simp_rw [hshift]
  rw [h1, ← Finset.sum_smul, smul_smul, smul_smul, mul_comm]

theorem avg_shift_eq_sum {J : Type*} (F : (ι → ZMod M) → H) (s : Finset J)
    (y : J → ι → ZMod M) :
    ((Fintype.card (ι → ZMod M) : ℝ)⁻¹) *
        ∑ x : ι → ZMod M, ‖∑ j ∈ s, F (x + y j)‖ ^ 2
      = ∑ ξ : ι → ZMod M,
          ‖∑ j ∈ s, chi M ξ (y j)‖ ^ 2 * ‖fhat M F ξ‖ ^ 2 := by
  let S : (ι → ZMod M) → H := fun x => ∑ j ∈ s, F (x + y j)
  calc
    ((Fintype.card (ι → ZMod M) : ℝ)⁻¹) * ∑ x : ι → ZMod M, ‖S x‖ ^ 2
        = ∑ ξ : ι → ZMod M, ‖fhat M S ξ‖ ^ 2 := (plancherel M S).symm
    _ = ∑ ξ : ι → ZMod M,
          ‖(∑ j ∈ s, chi M ξ (y j)) • fhat M F ξ‖ ^ 2 := by
        refine Finset.sum_congr rfl fun ξ _ => ?_
        rw [fhat_sum_shift]
    _ = ∑ ξ : ι → ZMod M,
          ‖∑ j ∈ s, chi M ξ (y j)‖ ^ 2 * ‖fhat M F ξ‖ ^ 2 := by
        refine Finset.sum_congr rfl fun ξ _ => ?_
        rw [norm_smul, mul_pow]

end FourierScratch

namespace ArithScratch

open FourierScratch

variable (X : ℕ)

/-- The primes up to `X`. -/
def primesLE (X : ℕ) : Finset ℕ := (Finset.Icc 2 X).filter Nat.Prime

lemma mem_primesLE {p : ℕ} :
    p ∈ primesLE X ↔ Nat.Prime p ∧ p ≤ X := by
  constructor
  · intro h
    rw [primesLE, Finset.mem_filter] at h
    exact ⟨h.2, (Finset.mem_Icc.mp h.1).2⟩
  · intro h
    rw [primesLE, Finset.mem_filter]
    exact ⟨Finset.mem_Icc.mpr ⟨h.1.two_le, h.2⟩, h.1⟩

/-- The finite type of primes up to `X`. -/
abbrev primesT (X : ℕ) : Type := {p : ℕ // p ∈ primesLE X}

variable {X}

lemma prime_of_mem_primesT (p : primesT X) : Nat.Prime p.1 :=
  ((mem_primesLE X).mp p.2).1

lemma le_X_of_mem_primesT (p : primesT X) : p.1 ≤ X :=
  ((mem_primesLE X).mp p.2).2

variable (M : ℕ) [NeZero M]

/-- The multiplicative factor `d_x = ∏_{p ≤ X} p^{x_p}`. -/
def dfac (x : primesT X → ZMod M) : ℕ :=
  ∏ p : primesT X, p.1 ^ (x p).val

/-- The map `F(x) = f(d_x)` on `(Z/MZ)^r`. -/
def Fval {H : Type*} (f : ℕ → H) (x : primesT X → ZMod M) : H :=
  f (dfac M x)

/-- The valuation vector `π(j) = (v_p(j))_{p ≤ X}` modulo `M`. -/
def piV (j : ℕ) : primesT X → ZMod M :=
  fun p => (j.factorization p.1 : ZMod M)

/-- The "good" set of shifts `x` where no coordinate wraps for `j ≤ n`. -/
def Good (n : ℕ) (x : primesT X → ZMod M) : Prop :=
  ∀ p : primesT X, ∀ j ∈ Finset.Icc 1 n,
    (x p).val + j.factorization p.1 < M

lemma dfac_pos (x : primesT X → ZMod M) : 0 < dfac M x := by
  unfold dfac
  refine Finset.prod_pos fun p _ => ?_
  exact pow_pos (prime_of_mem_primesT p).pos _

lemma one_le_dfac (x : primesT X → ZMod M) : 1 ≤ dfac M x :=
  dfac_pos M x

lemma factorization_lt_M (hXM : X < M) {j p : ℕ} (hj0 : j ≠ 0) (hjX : j ≤ X) :
    j.factorization p < M :=
  lt_of_lt_of_le (Nat.factorization_lt p hj0) (le_trans hjX hXM.le)

lemma prod_pow_factorization_eq (j : ℕ) (hj0 : j ≠ 0) (hjX : j ≤ X) :
    ∏ p : primesT X, p.1 ^ j.factorization p.1 = j := by
  have hsub : j.primeFactors ⊆ primesLE X := by
    intro p hp
    obtain ⟨hpprime, hpdvd, hjne⟩ := Nat.mem_primeFactors.mp hp
    rw [mem_primesLE]
    refine ⟨hpprime, ?_⟩
    exact le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hj0) hpdvd) hjX
  have hprod1 : ∏ p : primesT X, p.1 ^ j.factorization p.1
      = ∏ p ∈ primesLE X, p ^ j.factorization p := by
    rw [← Finset.prod_coe_sort (primesLE X) (fun p => p ^ j.factorization p)]
  rw [hprod1]
  rw [← Finset.prod_subset hsub (fun p hp hpnot => by
    have hnotdvd : ¬ p ∣ j := by
      intro hdvd
      exact hpnot (Nat.mem_primeFactors.mpr ⟨((mem_primesLE X).mp hp).1, hdvd, hj0⟩)
    exact by rw [Nat.factorization_eq_zero_of_not_dvd hnotdvd, pow_zero])]
  rw [← Nat.prod_factorization_eq_prod_primeFactors (fun p e => p ^ e)]
  exact Nat.factorization_prod_pow_eq_self hj0

lemma val_add_piV (hXM : X < M) {n : ℕ} (hnX : n ≤ X)
    (x : primesT X → ZMod M) (hgood : Good M n x) {j : ℕ}
    (hj : j ∈ Finset.Icc 1 n) (p : primesT X) :
    (x p + piV M j p).val = (x p).val + j.factorization p.1 := by
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
  have hjX : j ≤ X := le_trans hjn hnX
  have hj0 : j ≠ 0 := by omega
  have hltp : j.factorization p.1 < M := factorization_lt_M M hXM hj0 hjX
  rw [ZMod.val_add, piV, ZMod.val_natCast_of_lt hltp]
  rw [Nat.mod_eq_of_lt (hgood p j hj)]

variable {H : Type*} [NormedAddCommGroup H]

lemma Fval_norm_one (f : ℕ → H) (hf : ∀ n : ℕ, 1 ≤ n → ‖f n‖ = 1)
    (x : primesT X → ZMod M) : ‖Fval M f x‖ = 1 :=
  hf (dfac M x) (one_le_dfac M x)

lemma Fval_app_piV (hXM : X < M) (f : ℕ → H)
    (x : primesT X → ZMod M) {n : ℕ} (hnX : n ≤ X)
    (hgood : Good M n x) {j : ℕ} (hj : j ∈ Finset.Icc 1 n) :
    Fval M f (x + piV M j) = f (dfac M x * j) := by
  unfold Fval
  congr 1
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
  have hjX : j ≤ X := le_trans hjn hnX
  have hj0 : j ≠ 0 := by omega
  calc dfac M (x + piV M j)
      = ∏ p : primesT X, p.1 ^ ((x p).val + j.factorization p.1) := by
          unfold dfac
          refine Finset.prod_congr rfl fun p _ => ?_
          rw [Pi.add_apply, val_add_piV M hXM hnX x hgood hj p]
    _ = (∏ p : primesT X, p.1 ^ (x p).val) *
          (∏ p : primesT X, p.1 ^ j.factorization p.1) := by
          have hpow : ∀ p : primesT X, p.1 ^ ((x p).val + j.factorization p.1)
              = p.1 ^ (x p).val * p.1 ^ j.factorization p.1 :=
            fun p => pow_add (p.1) (x p).val (j.factorization p.1)
          simp_rw [hpow]
          simpa using (Finset.prod_mul_distrib (s := Finset.univ)
            (f := fun p : primesT X => p.1 ^ (x p).val)
            (g := fun p : primesT X => p.1 ^ j.factorization p.1))
    _ = dfac M x * j := by
          rw [prod_pow_factorization_eq j hj0 hjX]
          rfl

/-- The exceptional set of shifts `x` where some coordinate wraps. -/
def Bad (X : ℕ) (M : ℕ) [NeZero M] (n : ℕ) : Finset (primesT X → ZMod M) := by
  classical
  exact Finset.univ.filter (fun x => ¬ Good M n x)

/-- The set of `x` whose `p`-coordinate is in the top `X` residues modulo `M`. -/
def BadCoord (X : ℕ) (M : ℕ) [NeZero M] (p : primesT X) : Finset (primesT X → ZMod M) := by
  classical
  exact Finset.univ.filter (fun x => M - X ≤ (x p).val)

lemma mem_Bad {n : ℕ} {x : primesT X → ZMod M} :
    x ∈ Bad X M n ↔ ¬ Good M n x := by
  simp [Bad]

lemma mem_BadCoord {p : primesT X} {x : primesT X → ZMod M} :
    x ∈ BadCoord X M p ↔ M - X ≤ (x p).val := by
  simp [BadCoord]

lemma bad_subset_biUnion (hXM : X < M) {n : ℕ} (hnX : n ≤ X) :
    Bad X M n ⊆ Finset.univ.biUnion (fun p : primesT X => BadCoord X M p) := by
  intro x hx
  simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  unfold Good at hx
  push_neg at hx
  obtain ⟨p, j, hj, hnot⟩ := hx
  rw [Finset.mem_biUnion]
  refine ⟨p, Finset.mem_univ p, ?_⟩
  simp only [BadCoord, Finset.mem_filter, Finset.mem_univ, true_and]
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hjX : j ≤ X := le_trans (Finset.mem_Icc.mp hj).2 hnX
  have hj0 : j ≠ 0 := by omega
  have hfact : j.factorization p.1 ≤ X := by
    have hlt := Nat.factorization_lt p.1 hj0
    omega
  omega

lemma card_badCoord_mul_le (hXM : X < M) (p : primesT X) :
    (BadCoord X M p).card * M ≤ X * M ^ (Fintype.card (primesT X)) := by
  classical
  let β := {q : primesT X // q ≠ p} → ZMod M
  let e : {x : primesT X → ZMod M // x ∈ BadCoord X M p} → Fin X × β := fun x =>
    (⟨M - 1 - (x.1 p).val, by
        have hx : M - X ≤ (x.1 p).val := by
          have hx' := x.2
          simp only [BadCoord, Finset.mem_filter, Finset.mem_univ, true_and] at hx'
          exact hx'
        have hv := ZMod.val_lt (x.1 p)
        omega⟩,
      fun q => x.1 q.1)
  have hinj : Function.Injective e := by
    intro x y hxy
    apply Subtype.ext
    funext q
    by_cases hq : q = p
    · subst hq
      have hfst : (e x).1 = (e y).1 := congrArg Prod.fst hxy
      have hval : (x.1 q).val = (y.1 q).val := by
        have := congrArg Fin.val hfst
        dsimp [e] at this
        have hxlt := ZMod.val_lt (x.1 q)
        have hylt := ZMod.val_lt (y.1 q)
        omega
      exact ZMod.val_injective M hval
    · have hsnd : (e x).2 = (e y).2 := congrArg Prod.snd hxy
      exact congrFun hsnd ⟨q, hq⟩
  have hle : Fintype.card {x : primesT X → ZMod M // x ∈ BadCoord X M p}
      ≤ Fintype.card (Fin X × β) := Fintype.card_le_of_injective e hinj
  have hL : Fintype.card {x : primesT X → ZMod M // x ∈ BadCoord X M p}
      = (BadCoord X M p).card := Fintype.card_coe (BadCoord X M p)
  rw [hL] at hle
  have hcardβ : Fintype.card β = M ^ (Fintype.card (primesT X) - 1) := by
    rw [Fintype.card_fun, ZMod.card]
    congr 1
    rw [Fintype.card_subtype]
    have hp_mem : p ∈ (Finset.univ : Finset (primesT X)) := Finset.mem_univ p
    have hfilt : Finset.filter (fun q : primesT X => q ≠ p)
        (Finset.univ : Finset (primesT X)) = Finset.univ.erase p :=
      Finset.filter_ne' Finset.univ p
    rw [hfilt, Finset.card_erase_of_mem hp_mem, Finset.card_univ]
  rw [Fintype.card_prod, Fintype.card_fin, hcardβ] at hle
  have hr : 1 ≤ Fintype.card (primesT X) := Fintype.card_pos_iff.mpr ⟨p⟩
  have hpow : M ^ (Fintype.card (primesT X) - 1) * M = M ^ Fintype.card (primesT X) := by
    rw [← pow_succ, Nat.sub_add_cancel hr]
  calc (BadCoord X M p).card * M
      ≤ (X * M ^ (Fintype.card (primesT X) - 1)) * M := Nat.mul_le_mul_right M hle
    _ = X * (M ^ (Fintype.card (primesT X) - 1) * M) := by rw [Nat.mul_assoc]
    _ = X * M ^ Fintype.card (primesT X) := by rw [hpow]

lemma card_bad_mul_le (hXM : X < M) {n : ℕ} (hnX : n ≤ X) :
    (Bad X M n).card * M ≤
      (Fintype.card (primesT X) : ℕ) * X * M ^ Fintype.card (primesT X) := by
  have hsub := bad_subset_biUnion (X := X) (M := M) hXM hnX
  have hcard_le : (Bad X M n).card ≤ ∑ p : primesT X, (BadCoord X M p).card := by
    calc (Bad X M n).card
        ≤ (Finset.univ.biUnion (fun p : primesT X => BadCoord X M p)).card :=
            Finset.card_le_card hsub
      _ ≤ ∑ p : primesT X, (BadCoord X M p).card := by
            simpa using (Finset.card_biUnion_le
              (s := (Finset.univ : Finset (primesT X)))
              (t := fun p => BadCoord X M p))
  calc (Bad X M n).card * M
      ≤ (∑ p : primesT X, (BadCoord X M p).card) * M :=
          Nat.mul_le_mul_right M hcard_le
    _ = ∑ p : primesT X, (BadCoord X M p).card * M := by
          rw [Finset.sum_mul]
    _ ≤ ∑ p : primesT X, X * M ^ Fintype.card (primesT X) :=
          Finset.sum_le_sum (fun p _ => card_badCoord_mul_le (X := X) (M := M) hXM p)
    _ = (Fintype.card (primesT X) : ℕ) * X * M ^ Fintype.card (primesT X) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id]
          ring

variable {C : ℝ} {f : ℕ → H}

lemma norm_sum_F_le_good (hXM : X < M) {n : ℕ} (hnX : n ≤ X) (hn1 : 1 ≤ n)
    (hdisc : ∀ n d : ℕ, 1 ≤ n → 1 ≤ d →
      ‖∑ j ∈ Finset.Icc 1 n, f (j * d)‖ ≤ C)
    (x : primesT X → ZMod M) (hgood : Good M n x) :
    ‖∑ j ∈ Finset.Icc 1 n, Fval M f (x + piV M j)‖ ≤ C := by
  have hcongr : ∑ j ∈ Finset.Icc 1 n, Fval M f (x + piV M j)
      = ∑ j ∈ Finset.Icc 1 n, f (j * dfac M x) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Fval_app_piV (X := X) (M := M) hXM f x hnX hgood hj, mul_comm]
  rw [hcongr]
  exact hdisc n (dfac M x) hn1 (one_le_dfac M x)

lemma norm_sum_F_le_bad (hf : ∀ n : ℕ, 1 ≤ n → ‖f n‖ = 1)
    {n : ℕ} (hn1 : 1 ≤ n) (hnX : n ≤ X) (x : primesT X → ZMod M) :
    ‖∑ j ∈ Finset.Icc 1 n, Fval M f (x + piV M j)‖ ≤ (X : ℝ) := by
  calc ‖∑ j ∈ Finset.Icc 1 n, Fval M f (x + piV M j)‖
      ≤ ∑ j ∈ Finset.Icc 1 n, ‖Fval M f (x + piV M j)‖ := norm_sum_le _ _
    _ = ∑ _j ∈ Finset.Icc 1 n, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          exact Fval_norm_one M f hf _
    _ = (n : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hc : (Finset.Icc 1 n).card = n := by
            rw [Nat.card_Icc]; omega
          rw [hc]; norm_num
    _ ≤ (X : ℝ) := by exact_mod_cast hnX

lemma sq_norm_sum_F_le_good (hXM : X < M)
    (hdisc : ∀ n d : ℕ, 1 ≤ n → 1 ≤ d →
      ‖∑ j ∈ Finset.Icc 1 n, f (j * d)‖ ≤ C)
    {n : ℕ} (hn1 : 1 ≤ n) (hnX : n ≤ X) (x : primesT X → ZMod M)
    (hgood : Good M n x) :
    ‖∑ j ∈ Finset.Icc 1 n, Fval M f (x + piV M j)‖ ^ 2 ≤ C ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _)
    (norm_sum_F_le_good M hXM hnX hn1 hdisc x hgood) 2

lemma sq_norm_sum_F_le_bad (hf : ∀ n : ℕ, 1 ≤ n → ‖f n‖ = 1)
    {n : ℕ} (hn1 : 1 ≤ n) (hnX : n ≤ X) (x : primesT X → ZMod M) :
    ‖∑ j ∈ Finset.Icc 1 n, Fval M f (x + piV M j)‖ ^ 2 ≤ (X : ℝ) ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _) (norm_sum_F_le_bad M hf hn1 hnX x) 2

lemma card_G_real :
    (Fintype.card (primesT X → ZMod M) : ℝ)
      = (M : ℝ) ^ Fintype.card (primesT X) := by
  rw [Fintype.card_fun, ZMod.card]
  norm_cast

lemma sum_sq_le (hXM : X < M) (hf : ∀ n : ℕ, 1 ≤ n → ‖f n‖ = 1)
    (hdisc : ∀ n d : ℕ, 1 ≤ n → 1 ≤ d →
      ‖∑ j ∈ Finset.Icc 1 n, f (j * d)‖ ≤ C)
    {n : ℕ} (hn1 : 1 ≤ n) (hnX : n ≤ X) :
    ∑ x : primesT X → ZMod M,
        ‖∑ j ∈ Finset.Icc 1 n, Fval M f (x + piV M j)‖ ^ 2
      ≤ (M : ℝ) ^ Fintype.card (primesT X) * C ^ 2
        + (X : ℝ) ^ 2 * ((Bad X M n).card : ℝ) := by
  classical
  let G := primesT X → ZMod M
  let S : G → ℝ := fun x => ‖∑ j ∈ Finset.Icc 1 n, Fval M f (x + piV M j)‖ ^ 2
  have hsplit : ∑ x : G, S x
      = (∑ x ∈ Finset.univ.filter (fun x : G => Good M n x), S x)
        + ∑ x ∈ Finset.univ.filter (fun x : G => ¬ Good M n x), S x :=
    (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset G)
      (fun x => Good M n x) S).symm
  have hgood_sum : ∑ x ∈ Finset.univ.filter (fun x : G => Good M n x), S x
      ≤ (Fintype.card G : ℝ) * C ^ 2 := by
    calc ∑ x ∈ Finset.univ.filter (fun x : G => Good M n x), S x
        ≤ ∑ _x ∈ Finset.univ.filter (fun x : G => Good M n x), C ^ 2 := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hg : Good M n x := (Finset.mem_filter.mp hx).2
          exact sq_norm_sum_F_le_good M hXM hdisc hn1 hnX x hg
      _ = ((Finset.univ.filter (fun x : G => Good M n x)).card : ℝ) * C ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card G : ℝ) * C ^ 2 := by
          have hcard : (Finset.univ.filter (fun x : G => Good M n x)).card
              ≤ Fintype.card G := by
            rw [← Finset.card_univ]
            exact Finset.card_le_card (Finset.filter_subset _ _)
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (sq_nonneg C)
  have hbad_sum : ∑ x ∈ Finset.univ.filter (fun x : G => ¬ Good M n x), S x
      ≤ (X : ℝ) ^ 2 * ((Bad X M n).card : ℝ) := by
    have hfilter : (Finset.univ.filter (fun x : G => ¬ Good M n x)) = Bad X M n := by
      ext x
      simp [Bad]
    rw [hfilter]
    calc ∑ x ∈ Bad X M n, S x
        ≤ ∑ _x ∈ Bad X M n, (X : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun x hx => ?_
          exact sq_norm_sum_F_le_bad M hf hn1 hnX x
      _ = ((Bad X M n).card : ℝ) * (X : ℝ) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (X : ℝ) ^ 2 * ((Bad X M n).card : ℝ) := by ring
  calc ∑ x : G, S x
      = (∑ x ∈ Finset.univ.filter (fun x : G => Good M n x), S x)
        + ∑ x ∈ Finset.univ.filter (fun x : G => ¬ Good M n x), S x := hsplit
    _ ≤ (Fintype.card G : ℝ) * C ^ 2 + (X : ℝ) ^ 2 * ((Bad X M n).card : ℝ) :=
          add_le_add hgood_sum hbad_sum
    _ = (M : ℝ) ^ Fintype.card (primesT X) * C ^ 2
          + (X : ℝ) ^ 2 * ((Bad X M n).card : ℝ) := by rw [card_G_real]

lemma averaged_bound (hX1 : 1 ≤ X) (hXM : X < M)
    (hf : ∀ n : ℕ, 1 ≤ n → ‖f n‖ = 1)
    (hdisc : ∀ n d : ℕ, 1 ≤ n → 1 ≤ d →
      ‖∑ j ∈ Finset.Icc 1 n, f (j * d)‖ ≤ C)
    {n : ℕ} (hn1 : 1 ≤ n) (hnX : n ≤ X) :
    ((Fintype.card (primesT X → ZMod M) : ℝ)⁻¹) *
        ∑ x : primesT X → ZMod M,
          ‖∑ j ∈ Finset.Icc 1 n, Fval M f (x + piV M j)‖ ^ 2
      ≤ C ^ 2 + (Fintype.card (primesT X) : ℝ) * (X : ℝ) ^ 3 / (M : ℝ) := by
  have hm_pos : (0 : ℝ) < (M : ℝ) := by
    have hMnat : 0 < M := lt_of_lt_of_le (by omega) hXM.le
    exact_mod_cast hMnat
  have hmr_pos : (0 : ℝ) < (M : ℝ) ^ Fintype.card (primesT X) :=
    pow_pos hm_pos _
  have hsum := sum_sq_le (X := X) (M := M) (C := C) (f := f) hXM hf hdisc hn1 hnX
  have hbadR : ((Bad X M n).card : ℝ) * (M : ℝ)
      ≤ (Fintype.card (primesT X) : ℝ) * (X : ℝ) *
          (M : ℝ) ^ Fintype.card (primesT X) := by
    have hnat := card_bad_mul_le (X := X) (M := M) hXM hnX
    exact_mod_cast hnat
  rw [card_G_real]
  have hdiv : ((Bad X M n).card : ℝ) / (M : ℝ) ^ Fintype.card (primesT X)
      ≤ (Fintype.card (primesT X) : ℝ) * (X : ℝ) / (M : ℝ) := by
    rw [div_le_div_iff₀ hmr_pos hm_pos]
    simpa [mul_assoc] using hbadR
  calc ((M : ℝ) ^ Fintype.card (primesT X))⁻¹ *
        ∑ x : primesT X → ZMod M,
          ‖∑ j ∈ Finset.Icc 1 n, Fval M f (x + piV M j)‖ ^ 2
      ≤ ((M : ℝ) ^ Fintype.card (primesT X))⁻¹ *
          ((M : ℝ) ^ Fintype.card (primesT X) * C ^ 2
            + (X : ℝ) ^ 2 * ((Bad X M n).card : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hmr_pos.le)
    _ = C ^ 2 + (X : ℝ) ^ 2 *
          (((Bad X M n).card : ℝ) / (M : ℝ) ^ Fintype.card (primesT X)) := by
          field_simp [hmr_pos.ne']
          ring
    _ ≤ C ^ 2 + (X : ℝ) ^ 2 *
          ((Fintype.card (primesT X) : ℝ) * (X : ℝ) / (M : ℝ)) := by
          gcongr
    _ = C ^ 2 + (Fintype.card (primesT X) : ℝ) * (X : ℝ) ^ 3 / (M : ℝ) := by
          field_simp [hm_pos.ne']
          ring

end ArithScratch

namespace AssemblyScratch

open FourierScratch ArithScratch
open ErdosDiscrepancy.Impl.FourierReduction
open ErdosDiscrepancy.Specs.Statements
open scoped BigOperators ENNReal

variable {X : ℕ} {M : ℕ} [NeZero M]

/-- The completely multiplicative function with `g(p) = stdAddChar (ξ p)` for `p ≤ X`
and `g(p) = 1` for primes `p > X`. -/
def gξ (ξ : primesT X → ZMod M) : ℕ → ℂ :=
  fun n => ∏ p : primesT X, (ZMod.stdAddChar (ξ p)) ^ (n.factorization p.1)

lemma gξ_one (ξ : primesT X → ZMod M) : gξ ξ 1 = 1 := by
  simp [gξ]

lemma gξ_mul (ξ : primesT X → ZMod M) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    gξ ξ (m * n) = gξ ξ m * gξ ξ n := by
  simp only [gξ]
  have hfac : ∀ p : primesT X,
      (m * n).factorization p.1 = m.factorization p.1 + n.factorization p.1 := by
    intro p
    rw [Nat.factorization_mul (by omega) (by omega)]
    rfl
  simp_rw [hfac, pow_add]
  have hmul : ∏ p : primesT X,
        ((ZMod.stdAddChar (ξ p)) ^ m.factorization p.1 *
          (ZMod.stdAddChar (ξ p)) ^ n.factorization p.1)
      = (∏ p : primesT X, (ZMod.stdAddChar (ξ p)) ^ m.factorization p.1) *
        ∏ p : primesT X, (ZMod.stdAddChar (ξ p)) ^ n.factorization p.1 := by
    simpa using (Finset.prod_mul_distrib (s := Finset.univ)
      (f := fun p : primesT X => (ZMod.stdAddChar (ξ p)) ^ m.factorization p.1)
      (g := fun p : primesT X => (ZMod.stdAddChar (ξ p)) ^ n.factorization p.1))
  rw [hmul]

lemma gξ_isCompletelyMultiplicative (ξ : primesT X → ZMod M) :
    IsCompletelyMultiplicative (gξ ξ) :=
  ⟨gξ_one ξ, fun m n hm hn => gξ_mul ξ hm hn⟩

lemma gξ_norm (ξ : primesT X → ZMod M) (n : ℕ) : ‖gξ ξ n‖ = 1 := by
  simp only [gξ]
  rw [norm_prod]
  refine Finset.prod_eq_one fun p _ => ?_
  rw [norm_pow]
  simp [FourierScratch.norm_stdAddChar]

/-- The `CMF` associated to the frequency `ξ`. -/
def cmfOf (ξ : primesT X → ZMod M) : CMF :=
  cmfMk (gξ ξ) (gξ_isCompletelyMultiplicative ξ) (fun n _ => gξ_norm ξ n)

lemma AddChar.map_nsmul' {A B : Type*} [AddMonoid A] [Monoid B]
    (ψ : AddChar A B) (n : ℕ) (a : A) : ψ (n • a) = (ψ a) ^ n := by
  induction n with
  | zero =>
      simpa using ψ.map_zero_eq_one'
  | succ k ih =>
      rw [succ_nsmul]
      calc ψ (k • a + a) = ψ (k • a) * ψ a := AddChar.map_add_eq_mul' ψ (k • a) a
        _ = ψ a ^ k * ψ a := by rw [ih]
        _ = ψ a ^ (k + 1) := by rw [pow_succ]

lemma gξ_eq_chi_piV (ξ : primesT X → ZMod M) {j : ℕ} (hj1 : 1 ≤ j) (hjX : j ≤ X) :
    gξ ξ j = chi M ξ (piV M j) := by
  simp only [gξ, chi, piV]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [← AddChar.map_nsmul' (ZMod.stdAddChar) (j.factorization p.1) (ξ p)]
  congr 1
  rw [nsmul_eq_mul]

lemma cmfOf_apply (ξ : primesT X → ZMod M) {j : ℕ} (hj : 1 ≤ j) :
    (cmfOf ξ).1 j = gξ ξ j :=
  cmfMk_apply (gξ ξ) (gξ_isCompletelyMultiplicative ξ)
    (fun n _ => gξ_norm ξ n) hj

lemma cmfSum_cmfOf (ξ : primesT X → ZMod M) {n : ℕ} (hnX : n ≤ X) :
    cmfSum n (cmfOf ξ) = ∑ j ∈ Finset.Icc 1 n, chi M ξ (piV M j) := by
  unfold cmfSum
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hjX : j ≤ X := le_trans (Finset.mem_Icc.mp hj).2 hnX
  rw [cmfOf_apply ξ hj1, gξ_eq_chi_piV ξ hj1 hjX]

lemma cmfSumSq_cmfOf (ξ : primesT X → ZMod M) {n : ℕ} (hnX : n ≤ X) :
    cmfSumSq n (cmfOf ξ)
      = ‖∑ j ∈ Finset.Icc 1 n, chi M ξ (piV M j)‖ ^ 2 := by
  unfold cmfSumSq
  rw [cmfSum_cmfOf ξ hnX]

section MeasurePart

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {X M : ℕ} [NeZero M]

/-- The finite probability measure on `CMF` built from the Fourier weights. -/
def nu0 (X M : ℕ) [NeZero M] (f : ℕ → H) : Measure CMF :=
  ∑ ξ : primesT X → ZMod M,
    ENNReal.ofReal (‖fhat M (Fval M f) ξ‖ ^ 2) • Measure.dirac (cmfOf ξ)

lemma sum_pweight_eq_one (f : ℕ → H) (hf : ∀ n : ℕ, 1 ≤ n → ‖f n‖ = 1) :
    ∑ ξ : primesT X → ZMod M, ‖fhat M (Fval M f) ξ‖ ^ 2 = 1 := by
  rw [plancherel M (Fval M f)]
  have hnorm : ∀ x : primesT X → ZMod M, ‖Fval M f x‖ ^ 2 = 1 := by
    intro x
    rw [Fval_norm_one M f hf]
    norm_num
  simp_rw [hnorm]
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hpos : (0 : ℝ) < Fintype.card (primesT X → ZMod M) := by
    exact_mod_cast card_G_pos (ι := primesT X) M
  field_simp [hpos.ne']

lemma nu0_univ (f : ℕ → H) (hf : ∀ n : ℕ, 1 ≤ n → ‖f n‖ = 1) :
    nu0 X M f Set.univ = 1 := by
  unfold nu0
  rw [Measure.finset_sum_apply (Finset.univ)
    (fun ξ : primesT X → ZMod M =>
      ENNReal.ofReal (‖fhat M (Fval M f) ξ‖ ^ 2) • Measure.dirac (cmfOf ξ))
    Set.univ]
  have hterm : ∀ ξ : primesT X → ZMod M,
      (ENNReal.ofReal (‖fhat M (Fval M f) ξ‖ ^ 2) • Measure.dirac (cmfOf ξ)) Set.univ
        = ENNReal.ofReal (‖fhat M (Fval M f) ξ‖ ^ 2) := by
    intro ξ
    rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ]
    simp
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun ξ _ => sq_nonneg _)]
  rw [sum_pweight_eq_one (X := X) (M := M) f hf]
  simp

lemma integrable_cmfSumSq_dirac (n : ℕ) (a : CMF) :
    Integrable (cmfSumSq n) (Measure.dirac a) := by
  have hcont : Continuous (cmfSumSq n) := continuous_cmfSumSq n
  have hbdd : ∀ g : CMF, ‖cmfSumSq n g‖ ≤ (n : ℝ) ^ 2 := by
    intro g
    have hcs : ‖cmfSum n g‖ ≤ (n : ℝ) := by
      calc ‖cmfSum n g‖ = ‖∑ j ∈ Finset.Icc 1 n, g.1 j‖ := rfl
        _ ≤ ∑ j ∈ Finset.Icc 1 n, ‖g.1 j‖ := norm_sum_le _ _
        _ = ∑ _j ∈ Finset.Icc 1 n, (1 : ℝ) := by
              refine Finset.sum_congr rfl fun j hj => ?_
              exact g.2.2.2 j (Finset.mem_Icc.mp hj).1
        _ = (n : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              have hc : (Finset.Icc 1 n).card = n := by
                rw [Nat.card_Icc]; omega
              rw [hc]; norm_num
    have hnonneg := cmfSumSq_nonneg n g
    rw [Real.norm_of_nonneg hnonneg, cmfSumSq]
    exact pow_le_pow_left₀ (norm_nonneg _) hcs 2
  refine MeasureTheory.Integrable.mono' (μ := Measure.dirac a)
    (g := fun _ : CMF => (n : ℝ) ^ 2)
    (integrable_const ((n : ℝ) ^ 2)) hcont.measurable.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun g => hbdd g

lemma integral_cmfSumSq (f : ℕ → H) (n : ℕ) :
    ∫ g : CMF, cmfSumSq n g ∂(nu0 X M f)
      = ∑ ξ : primesT X → ZMod M,
          ‖fhat M (Fval M f) ξ‖ ^ 2 * cmfSumSq n (cmfOf ξ) := by
  unfold nu0
  rw [MeasureTheory.integral_finset_sum_measure (s := Finset.univ)
    (μ := fun ξ : primesT X → ZMod M =>
      ENNReal.ofReal (‖fhat M (Fval M f) ξ‖ ^ 2) • Measure.dirac (cmfOf ξ))
    (f := cmfSumSq n) ?_]
  · refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [MeasureTheory.integral_smul_measure, MeasureTheory.integral_dirac]
    simp only [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]
  · intro ξ _
    exact (integrable_cmfSumSq_dirac n (cmfOf ξ)).smul_measure (by simp)

end MeasurePart

end AssemblyScratch


namespace ErdosDiscrepancy.Impl.FourierReduction

open MeasureTheory
open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Impl.FourierReduction
open FourierScratch ArithScratch AssemblyScratch

universe u

theorem finite_fourier_reduction
    (C : ℝ) (hC : 0 ≤ C)
    (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (f : ℕ → H)
    (hf : ∀ n : ℕ, 1 ≤ n → ‖f n‖ = 1)
    (hdisc : ∀ n d : ℕ, 1 ≤ n → 1 ≤ d → ‖∑ j ∈ Finset.Icc 1 n, f (j * d)‖ ≤ C)
    (X : ℕ) (hX : 1 ≤ X) :
    ∃ ν : ProbabilityMeasure CMF,
      ∀ n : ℕ, 1 ≤ n → n ≤ X →
        (∫ g : CMF, cmfSumSq n g ∂(ν : Measure CMF)) ≤ (C + 1) ^ 2 := by
  classical
  let r : ℕ := Fintype.card (primesT X)
  let B : ℝ := 2 * C + 1
  have hBpos : 0 < B := by
    unfold B
    linarith
  obtain ⟨M0, hM0⟩ := exists_nat_gt ((r : ℝ) * (X : ℝ) ^ 3 / B)
  let M : ℕ := max (X + 1) M0
  have hXM : X < M := by
    have hle : X + 1 ≤ M := le_max_left _ _
    omega
  have hMpos : 0 < M := by omega
  haveI : NeZero M := ⟨by omega⟩
  have hrM : ((r : ℝ) * (X : ℝ) ^ 3) / (B : ℝ) < (M : ℝ) := by
    have hle : (M0 : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast (le_max_right (X + 1) M0)
    exact lt_of_lt_of_le hM0 hle
  have hratio : (r : ℝ) * (X : ℝ) ^ 3 / (M : ℝ) ≤ B := by
    have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
    rw [div_le_iff₀ hMposR]
    have hmul : (r : ℝ) * (X : ℝ) ^ 3 < (M : ℝ) * B := by
      have := mul_lt_mul_of_pos_right hrM hBpos
      rwa [div_mul_cancel₀ _ hBpos.ne'] at this
    rw [mul_comm (M : ℝ) B] at hmul
    linarith
  have hprob : nu0 X M f Set.univ = 1 := nu0_univ (X := X) (M := M) f hf
  let ν : ProbabilityMeasure CMF := ⟨nu0 X M f, by
    rw [isProbabilityMeasure_iff]
    exact hprob⟩
  refine ⟨ν, ?_⟩
  intro n hn1 hnX
  change (∫ g : CMF, cmfSumSq n g ∂(nu0 X M f)) ≤ (C + 1) ^ 2
  rw [integral_cmfSumSq (X := X) (M := M) f n]
  have hre : ∑ ξ : primesT X → ZMod M,
        ‖fhat M (Fval M f) ξ‖ ^ 2 * cmfSumSq n (cmfOf ξ)
      = ∑ ξ : primesT X → ZMod M,
          ‖∑ j ∈ Finset.Icc 1 n, chi M ξ (piV M j)‖ ^ 2
            * ‖fhat M (Fval M f) ξ‖ ^ 2 := by
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [cmfSumSq_cmfOf (X := X) (M := M) ξ hnX]
    ring
  rw [hre]
  rw [← avg_shift_eq_sum (M := M) (F := Fval M f)
      (s := Finset.Icc 1 n) (y := fun j => piV M j)]
  have havg := averaged_bound (X := X) (M := M) (C := C) (f := f)
    hX hXM hf hdisc hn1 hnX
  refine le_trans havg ?_
  have hratio' : (Fintype.card (primesT X) : ℝ) * (X : ℝ) ^ 3 / (M : ℝ) ≤ B := by
    simpa [r] using hratio
  calc C ^ 2 + (Fintype.card (primesT X) : ℝ) * (X : ℝ) ^ 3 / (M : ℝ)
      ≤ C ^ 2 + B := by linarith
    _ = (C + 1) ^ 2 := by
        unfold B
        ring

end ErdosDiscrepancy.Impl.FourierReduction
