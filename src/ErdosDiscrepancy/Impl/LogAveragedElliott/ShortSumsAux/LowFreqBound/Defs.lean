import Mathlib
import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.Defs

/-!
# Low-frequency pointwise bound: auxiliary definitions

This module implements the definitions and elementary ingredients for the
low-frequency bound in Appendix A of Matomäki–Radziwiłł–Tao,
*An averaged form of Chowla's conjecture* (`arXiv:1503.05121v3`, pp. 24–27),
together with Lemma 5 of Matomäki–Radziwiłł,
*Multiplicative functions in short intervals* (`arXiv:1501.04585v4`, p. 15).

Main objects:
- `gSubset P Q I n`: the completely multiplicative factor `g_I` of MR Lemma 5;
- `subsetDirPoly`, `subsetSummatory`: the associated Dirichlet polynomial and
  summatory function;
- `LowFreqBoundStatement`: MRT eq. (A.7);
- `LowFreqDefsStatement`: complete multiplicativity of `gSubset`, the
  inclusion–exclusion identity, and MRT Lemma A.8.
-/

noncomputable section

open scoped BigOperators Classical
open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.Defs

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound

/-- The completely multiplicative factor `g_I` of Matomäki–Radziwiłł Lemma 5:
`g_I(n) = 1` when `n ≠ 0` has no prime factor in any interval `[P j, Q j]`
with `j ∈ I`, and `0` otherwise. At `n = 0` we set `g_I(0) = 0`. -/
def gSubset (P Q : ℕ → ℝ) (I : Finset ℕ) (n : ℕ) : ℂ :=
  if n = 0 then 0
  else if ∀ j ∈ I, ∀ p : ℕ, p.Prime → p ∣ n → ¬ (P j ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q j) then 1
  else 0

/-- The Dirichlet polynomial `∑_{X ≤ n ≤ 2X} g_I(n) f(n) n^{-s}`
(unfiltered over `Finset.Icc ⌊X⌋₊ ⌊2X⌋₊`). -/
def subsetDirPoly (P Q : ℕ → ℝ) (I : Finset ℕ) (f : ℕ → ℂ) (s : ℂ) (X : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊, gSubset P Q I n * (f n / (n : ℂ) ^ s)

/-- The summatory function `∑_{n ≤ X} g_I(n) f(n) n^{-it}`. -/
def subsetSummatory (P Q : ℕ → ℝ) (I : Finset ℕ) (f : ℕ → ℂ) (t X : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, gSubset P Q I n * (f n * (n : ℂ) ^ (-(t : ℂ) * Complex.I))

/-- The low-frequency pointwise bound (MRT eq. (A.7), Appendix A, p. 24):
for `f` completely multiplicative and 1-bounded, `t₁ ∈ [-X, X]` with
`M(f; X) < (1/8) log log X`, and `M = inf_{|u| ≤ X} M(f; u) ≥ 0`, one has
for `|t| ≤ X/2`, `|t - t₁| ≤ (log X)^{1/16}`,
`‖F(1 + it)‖ ≤ C (exp(-M/2)/(1 + |t - t₁|) + (log X)^{-1/16})`. -/
def LowFreqBoundStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (η X₀ X M t₁ : ℝ) (P Q : ℕ → ℝ) (J : ℕ) (f : ℕ → ℂ),
      ValidIntervals η X₀ P Q J →
      Real.sqrt X ≤ X₀ → X₀ ≤ X →
      IsCompletelyMultiplicative f →
      (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) →
      -X ≤ t₁ → t₁ ≤ X →
      primeDist f t₁ X < (1 / 8 : ℝ) * Real.log (Real.log X) →
      0 ≤ M →
      (∀ u : ℝ, |u| ≤ X → M ≤ primeDist f u X) →
      ∀ t : ℝ, |t| ≤ X / 2 → |t - t₁| ≤ (Real.log X) ^ (1 / 16 : ℝ) →
        ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ≤
          C * (Real.exp (-(M / 2)) / (1 + |t - t₁|) +
            (Real.log X) ^ (-(1 / 16 : ℝ)))

/-- Bundled elementary contract for the low-frequency definitions:
complete multiplicativity of `gSubset`, the inclusion–exclusion identity
`dirPolyTypical = ∑_{I ⊆ {1,...,J}} (-1)^{#I} subsetDirPoly I`, and
MRT Lemma A.8 `e^α + e^{-α} - 2 cos θ ≤ e^{√(α² + θ²)}`. -/
def LowFreqDefsStatement : Prop :=
  (∀ (P Q : ℕ → ℝ) (I : Finset ℕ), IsCompletelyMultiplicative (gSubset P Q I)) ∧
  (∀ (P Q : ℕ → ℝ) (J : ℕ) (f : ℕ → ℂ) (s : ℂ) (X : ℝ),
      (1 ≤ X ∨ s ≠ 0) →
      dirPolyTypical P Q J f s X =
        ∑ I ∈ (Finset.Icc 1 J).powerset,
          (-1 : ℂ) ^ I.card * subsetDirPoly P Q I f s X) ∧
  (∀ α θ : ℝ,
      Real.exp α + Real.exp (-α) - 2 * Real.cos θ ≤
        Real.exp (Real.sqrt (α ^ 2 + θ ^ 2)))

/-! ### Basic properties of `gSubset` -/

theorem gSubset_zero (P Q : ℕ → ℝ) (I : Finset ℕ) : gSubset P Q I 0 = 0 := by
  simp [gSubset]

theorem gSubset_one (P Q : ℕ → ℝ) (I : Finset ℕ) : gSubset P Q I 1 = 1 := by
  unfold gSubset
  rw [if_neg one_ne_zero]
  have h : (∀ j ∈ I, ∀ p : ℕ, p.Prime → p ∣ 1 → ¬ (P j ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q j)) := by
    intro j _ p hp hpdvd
    exact (hp.not_dvd_one hpdvd).elim
  rw [if_pos h]

theorem gSubset_eq_zero_or_one (P Q : ℕ → ℝ) (I : Finset ℕ) (n : ℕ) :
    gSubset P Q I n = 0 ∨ gSubset P Q I n = 1 := by
  unfold gSubset
  split_ifs <;> simp

theorem gSubset_eq_one_iff {P Q : ℕ → ℝ} {I : Finset ℕ} {n : ℕ} (hn : n ≠ 0) :
    gSubset P Q I n = 1 ↔
      ∀ j ∈ I, ∀ p : ℕ, p.Prime → p ∣ n → ¬ (P j ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q j) := by
  simp [gSubset, hn]

theorem gSubset_eq_zero_iff {P Q : ℕ → ℝ} {I : Finset ℕ} {n : ℕ} (hn : n ≠ 0) :
    gSubset P Q I n = 0 ↔
      ∃ j ∈ I, ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ P j ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q j := by
  unfold gSubset
  rw [if_neg hn]
  split_ifs with h
  · simp only [one_ne_zero, false_iff]
    rintro ⟨j, hj, p, hp, hpdiv, hP, hQ⟩
    exact (h j hj p hp hpdiv) ⟨hP, hQ⟩
  · simp only [true_iff]
    push_neg at h
    simpa using h

theorem gSubset_norm_le_one (P Q : ℕ → ℝ) (I : Finset ℕ) (n : ℕ) :
    ‖gSubset P Q I n‖ ≤ 1 := by
  rcases gSubset_eq_zero_or_one P Q I n with h | h <;> simp [h]

theorem gSubset_apply_prime {P Q : ℕ → ℝ} {I : Finset ℕ} {p : ℕ} (hp : p.Prime) :
    gSubset P Q I p = 1 ↔
      ∀ j ∈ I, ¬ (P j ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q j) := by
  rw [gSubset_eq_one_iff hp.ne_zero]
  constructor
  · intro h j hj
    exact h j hj p hp (dvd_refl p)
  · intro h j hj q hq hqdvd
    have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqdvd
    subst hqp
    exact h j hj

theorem gSubset_mono {P Q : ℕ → ℝ} {I J : Finset ℕ} (hIJ : I ⊆ J) (n : ℕ)
    (h : gSubset P Q J n = 1) : gSubset P Q I n = 1 := by
  by_cases hn : n = 0
  · subst hn
    simp [gSubset] at h
  · rw [gSubset_eq_one_iff hn] at h ⊢
    exact fun j hj => h j (hIJ hj)

theorem gSubset_eq_zero_of_prime_dvd {P Q : ℕ → ℝ} {I : Finset ℕ} {n p j : ℕ}
    (hj : j ∈ I) (hp : p.Prime) (hpdiv : p ∣ n)
    (hP : P j ≤ (p : ℝ)) (hQ : (p : ℝ) ≤ Q j) :
    gSubset P Q I n = 0 := by
  by_cases hn : n = 0
  · subst hn
    simp [gSubset]
  · exact (gSubset_eq_zero_iff hn).mpr ⟨j, hj, p, hp, hpdiv, hP, hQ⟩

theorem gSubset_mul {P Q : ℕ → ℝ} {I : Finset ℕ} {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    gSubset P Q I (m * n) = gSubset P Q I m * gSubset P Q I n := by
  have hm0 : m ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  have hmn0 : m * n ≠ 0 := Nat.mul_ne_zero hm0 hn0
  rcases gSubset_eq_zero_or_one P Q I m with hm1 | hm1
  · rw [hm1, zero_mul]
    obtain ⟨j, hj, p, hp, hpdiv, hP, hQ⟩ := (gSubset_eq_zero_iff hm0).mp hm1
    exact (gSubset_eq_zero_iff hmn0).mpr
      ⟨j, hj, p, hp, dvd_mul_of_dvd_left hpdiv n, hP, hQ⟩
  · rcases gSubset_eq_zero_or_one P Q I n with hn1 | hn1
    · rw [hn1, mul_zero]
      obtain ⟨j, hj, p, hp, hpdiv, hP, hQ⟩ := (gSubset_eq_zero_iff hn0).mp hn1
      exact (gSubset_eq_zero_iff hmn0).mpr
        ⟨j, hj, p, hp, dvd_mul_of_dvd_right hpdiv m, hP, hQ⟩
    · rw [hm1, hn1, mul_one]
      rw [gSubset_eq_one_iff hm0] at hm1
      rw [gSubset_eq_one_iff hn0] at hn1
      rw [gSubset_eq_one_iff hmn0]
      intro j hj p hp hpdiv hle
      rcases (Nat.Prime.dvd_mul hp).mp hpdiv with hpm | hpn
      · exact (hm1 j hj p hp hpm) hle
      · exact (hn1 j hj p hp hpn) hle

theorem gSubset_isCompletelyMultiplicative (P Q : ℕ → ℝ) (I : Finset ℕ) :
    IsCompletelyMultiplicative (gSubset P Q I) :=
  ⟨gSubset_one P Q I, fun m n hm hn => gSubset_mul (m := m) (n := n) hm hn⟩

/-! ### Inclusion–exclusion (MR Lemma 5) -/

theorem prod_gSubset_singleton (P Q : ℕ → ℝ) (I : Finset ℕ) {n : ℕ} (hn : n ≠ 0) :
    (∏ j ∈ I, gSubset P Q {j} n) = gSubset P Q I n := by
  rcases gSubset_eq_zero_or_one P Q I n with h0 | h1
  · obtain ⟨j, hj, p, hp, hpdiv, hP, hQ⟩ := (gSubset_eq_zero_iff hn).mp h0
    rw [h0]
    exact Finset.prod_eq_zero hj ((gSubset_eq_zero_iff hn).mpr
      ⟨j, Finset.mem_singleton_self j, p, hp, hpdiv, hP, hQ⟩)
  · rw [h1]
    refine Finset.prod_eq_one fun j hj => ?_
    refine (gSubset_eq_one_iff hn).mpr ?_
    intro j' hj' p hp hpdiv hle
    have hj'eq : j' = j := Finset.mem_singleton.mp hj'
    rw [hj'eq] at hle
    exact ((gSubset_eq_one_iff hn).mp h1 j hj p hp hpdiv) hle

theorem prod_one_sub_gSubset (P Q : ℕ → ℝ) (J : ℕ) {n : ℕ} (hn : n ≠ 0) :
    (∏ j ∈ Finset.Icc 1 J, (1 - gSubset P Q {j} n)) =
      if HasTypicalFactors P Q J n then (1 : ℂ) else 0 := by
  by_cases H : HasTypicalFactors P Q J n
  · rw [if_pos H]
    refine Finset.prod_eq_one fun j hj => ?_
    obtain ⟨p, hp, hpdiv, hP, hQ⟩ := H j hj
    have hzj : gSubset P Q {j} n = 0 :=
      (gSubset_eq_zero_iff hn).mpr ⟨j, Finset.mem_singleton_self j, p, hp, hpdiv, hP, hQ⟩
    rw [hzj]
    simp
  · rw [if_neg H]
    unfold HasTypicalFactors at H
    push_neg at H
    obtain ⟨j, hj, Hj⟩ := H
    have h1j : gSubset P Q {j} n = 1 := by
      refine (gSubset_eq_one_iff hn).mpr ?_
      intro j' hj' p hp hpdiv hle
      have hj'eq : j' = j := Finset.mem_singleton.mp hj'
      have hP : P j ≤ (p : ℝ) := by
        have := hle.1
        rwa [hj'eq] at this
      have hQ : (p : ℝ) ≤ Q j := by
        have := hle.2
        rwa [hj'eq] at this
      exact (not_lt_of_ge hQ) (Hj p hp hpdiv hP)
    exact Finset.prod_eq_zero hj (by rw [h1j]; simp)

theorem sum_hasTypicalFactors_eq_sum_gSubset_gen (P Q : ℕ → ℝ) (J : ℕ)
    (a : ℕ → ℂ) (S : Finset ℕ) (ha0 : ∀ n ∈ S, n = 0 → a n = 0) :
    ∑ n ∈ S, (if HasTypicalFactors P Q J n then a n else 0) =
      ∑ I ∈ (Finset.Icc 1 J).powerset,
        (-1 : ℂ) ^ I.card * ∑ n ∈ S, gSubset P Q I n * a n := by
  calc
    ∑ n ∈ S, (if HasTypicalFactors P Q J n then a n else 0)
        = ∑ n ∈ S, (∏ j ∈ Finset.Icc 1 J, (1 - gSubset P Q {j} n)) * a n := by
          refine Finset.sum_congr rfl fun n hn => ?_
          by_cases hn0 : n = 0
          · subst hn0
            simp [ha0 0 hn rfl]
          · rw [prod_one_sub_gSubset P Q J hn0]
            split_ifs <;> simp
    _ = ∑ n ∈ S, (∑ I ∈ (Finset.Icc 1 J).powerset,
            (-1 : ℂ) ^ I.card * ∏ j ∈ I, gSubset P Q {j} n) * a n := by
          refine Finset.sum_congr rfl fun n _ => ?_
          congr 1
          rw [Finset.prod_sub]
          refine Finset.sum_congr rfl fun I _ => ?_
          simp
    _ = ∑ I ∈ (Finset.Icc 1 J).powerset,
          (-1 : ℂ) ^ I.card * ∑ n ∈ S, gSubset P Q I n * a n := by
          calc
            ∑ n ∈ S, (∑ I ∈ (Finset.Icc 1 J).powerset,
                (-1 : ℂ) ^ I.card * ∏ j ∈ I, gSubset P Q {j} n) * a n
                = ∑ n ∈ S, ∑ I ∈ (Finset.Icc 1 J).powerset,
                    ((-1 : ℂ) ^ I.card * ∏ j ∈ I, gSubset P Q {j} n) * a n := by
                  refine Finset.sum_congr rfl fun n _ => ?_
                  rw [Finset.sum_mul]
            _ = ∑ I ∈ (Finset.Icc 1 J).powerset, ∑ n ∈ S,
                    ((-1 : ℂ) ^ I.card * ∏ j ∈ I, gSubset P Q {j} n) * a n :=
                  Finset.sum_comm
            _ = ∑ I ∈ (Finset.Icc 1 J).powerset,
                  (-1 : ℂ) ^ I.card * ∑ n ∈ S, gSubset P Q I n * a n := by
                  refine Finset.sum_congr rfl fun I _ => ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun n hn => ?_
                  by_cases hn0 : n = 0
                  · subst hn0
                    simp [ha0 0 hn rfl]
                  · rw [prod_gSubset_singleton P Q I hn0]
                    ring

theorem sum_hasTypicalFactors_eq_sum_gSubset (P Q : ℕ → ℝ) (J : ℕ)
    (a : ℕ → ℂ) (S : Finset ℕ) (hS : ∀ n ∈ S, n ≠ 0) :
    ∑ n ∈ S, (if HasTypicalFactors P Q J n then a n else 0) =
      ∑ I ∈ (Finset.Icc 1 J).powerset,
        (-1 : ℂ) ^ I.card * ∑ n ∈ S, gSubset P Q I n * a n :=
  sum_hasTypicalFactors_eq_sum_gSubset_gen P Q J a S
    (fun n hn hn0 => (hS n hn hn0).elim)

theorem dirPolyTypical_eq_sum_subsetDirPoly (P Q : ℕ → ℝ) (J : ℕ)
    (f : ℕ → ℂ) (s : ℂ) (X : ℝ) (hX : 1 ≤ X) :
    dirPolyTypical P Q J f s X =
      ∑ I ∈ (Finset.Icc 1 J).powerset,
        (-1 : ℂ) ^ I.card * subsetDirPoly P Q I f s X := by
  let S : Finset ℕ := Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊
  have hS : ∀ n ∈ S, n ≠ 0 := by
    intro n hn
    obtain ⟨hlo, _⟩ := Finset.mem_Icc.mp hn
    have h1 : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by simpa using hX)
    omega
  have h := sum_hasTypicalFactors_eq_sum_gSubset P Q J
    (fun n => f n / (n : ℂ) ^ s) S hS
  have hL : dirPolyTypical P Q J f s X =
      ∑ n ∈ S, (if HasTypicalFactors P Q J n then f n / (n : ℂ) ^ s else 0) := by
    simp only [dirPolyTypical, S]
    rw [Finset.sum_filter]
  rw [hL]
  simpa only [subsetDirPoly, S] using h

theorem dirPolyTypical_eq_sum_subsetDirPoly_of_ne_zero (P Q : ℕ → ℝ) (J : ℕ)
    (f : ℕ → ℂ) (s : ℂ) (X : ℝ) (hs : s ≠ 0) :
    dirPolyTypical P Q J f s X =
      ∑ I ∈ (Finset.Icc 1 J).powerset,
        (-1 : ℂ) ^ I.card * subsetDirPoly P Q I f s X := by
  let S : Finset ℕ := Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊
  have ha0 : ∀ n ∈ S, n = 0 → f n / (n : ℂ) ^ s = 0 := by
    intro n _ hn
    subst hn
    have h0 : ((0 : ℕ) : ℂ) = 0 := by norm_num
    rw [h0, Complex.zero_cpow hs]
    simp
  have h := sum_hasTypicalFactors_eq_sum_gSubset_gen P Q J
    (fun n => f n / (n : ℂ) ^ s) S ha0
  have hL : dirPolyTypical P Q J f s X =
      ∑ n ∈ S, (if HasTypicalFactors P Q J n then f n / (n : ℂ) ^ s else 0) := by
    simp only [dirPolyTypical, S]
    rw [Finset.sum_filter]
  rw [hL]
  simpa only [subsetDirPoly, S] using h

theorem dirPolyTypical_eq_sum_subsetDirPoly_of_one_le_or_ne_zero (P Q : ℕ → ℝ) (J : ℕ)
    (f : ℕ → ℂ) (s : ℂ) (X : ℝ) (h : 1 ≤ X ∨ s ≠ 0) :
    dirPolyTypical P Q J f s X =
      ∑ I ∈ (Finset.Icc 1 J).powerset,
        (-1 : ℂ) ^ I.card * subsetDirPoly P Q I f s X := by
  rcases h with hX | hs
  · exact dirPolyTypical_eq_sum_subsetDirPoly P Q J f s X hX
  · exact dirPolyTypical_eq_sum_subsetDirPoly_of_ne_zero P Q J f s X hs

theorem sum_typical_summatory_eq (P Q : ℕ → ℝ) (J : ℕ)
    (f : ℕ → ℂ) (t X : ℝ) :
    ∑ n ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun n => HasTypicalFactors P Q J n),
        f n * (n : ℂ) ^ (-(t : ℂ) * Complex.I) =
      ∑ I ∈ (Finset.Icc 1 J).powerset,
        (-1 : ℂ) ^ I.card * subsetSummatory P Q I f t X := by
  have hS : ∀ n ∈ Finset.Icc 1 ⌊X⌋₊, n ≠ 0 := by
    intro n hn
    obtain ⟨hlo, _⟩ := Finset.mem_Icc.mp hn
    omega
  have h := sum_hasTypicalFactors_eq_sum_gSubset P Q J
    (fun n => f n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)) (Finset.Icc 1 ⌊X⌋₊) hS
  rw [Finset.sum_filter]
  simpa only [subsetSummatory] using h

/-! ### MRT Lemma A.8 -/

theorem exp_ge_two_mul {u : ℝ} (hu : 0 ≤ u) : 2 * u ≤ Real.exp u := by
  have h2 : 0 ≤ 1 + u / 2 := by positivity
  have h1 : 1 + u / 2 ≤ Real.exp (u / 2) := by
    have := Real.add_one_le_exp (u / 2)
    linarith
  have h3 : (1 + u / 2) ^ 2 ≤ (Real.exp (u / 2)) ^ 2 :=
    pow_le_pow_left₀ h2 h1 2
  have h4 : (Real.exp (u / 2)) ^ 2 = Real.exp u := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have h5 : 2 * u ≤ (1 + u / 2) ^ 2 := by
    nlinarith [sq_nonneg (u / 2 - 1)]
  linarith

theorem exp_sqrt_add_le (a θ : ℝ) :
    Real.exp |a| + θ ^ 2 ≤ Real.exp (Real.sqrt (a ^ 2 + θ ^ 2)) := by
  rcases eq_or_ne θ 0 with rfl | hθ
  · have h : a ^ 2 + (0 : ℝ) ^ 2 = a ^ 2 := by ring
    rw [h, Real.sqrt_sq_eq_abs]
    simp
  · have hθ2 : 0 < θ ^ 2 := by positivity
    let F : ℝ → ℝ := fun s => Real.exp (Real.sqrt (a ^ 2 + s))
    let F' : ℝ → ℝ := fun s =>
      Real.exp (Real.sqrt (a ^ 2 + s)) / (2 * Real.sqrt (a ^ 2 + s))
    have hcont : ContinuousOn F (Set.Icc 0 (θ ^ 2)) := by
      apply Continuous.continuousOn
      unfold F
      fun_prop
    have hderiv : ∀ s ∈ Set.Ioo 0 (θ ^ 2), HasDerivAt F (F' s) s := by
      intro s hs
      have hs0 : 0 < s := hs.1
      have hpos : 0 < a ^ 2 + s := by positivity
      have hinner : HasDerivAt (fun x : ℝ => a ^ 2 + x) 1 s := by
        simpa using (hasDerivAt_const (x := s) (a ^ 2)).add (hasDerivAt_id s)
      have hsqrt : HasDerivAt (fun x : ℝ => Real.sqrt (a ^ 2 + x))
          (1 / (2 * Real.sqrt (a ^ 2 + s))) s := by
        simpa using hinner.sqrt (ne_of_gt hpos)
      have hexp : HasDerivAt (fun x : ℝ => Real.exp x)
          (Real.exp (Real.sqrt (a ^ 2 + s))) (Real.sqrt (a ^ 2 + s)) :=
        Real.hasDerivAt_exp _
      have := hexp.comp s hsqrt
      convert this using 1
      unfold F'
      field_simp [ne_of_gt (Real.sqrt_pos.mpr hpos)]
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F F' hθ2 hcont hderiv
    have hcpos : 0 < c := hc.1
    have hu : 0 < Real.sqrt (a ^ 2 + c) := Real.sqrt_pos.mpr (by positivity)
    have hF'c : 1 ≤ F' c := by
      unfold F'
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.sqrt (a ^ 2 + c))]
      have := exp_ge_two_mul (le_of_lt hu)
      linarith
    have hslope' : 1 ≤ (F (θ ^ 2) - F 0) / θ ^ 2 := by
      rw [sub_zero] at hslope
      rw [← hslope]
      exact hF'c
    have hdiff : θ ^ 2 ≤ F (θ ^ 2) - F 0 := by
      have h' := (le_div_iff₀ hθ2).mp hslope'
      simpa using h'
    have hF0 : F 0 = Real.exp |a| := by
      unfold F
      have : a ^ 2 + 0 = a ^ 2 := by ring
      rw [this, Real.sqrt_sq_eq_abs]
    rw [hF0] at hdiff
    unfold F at hdiff
    linarith

theorem lemmaA8 (α θ : ℝ) :
    Real.exp α + Real.exp (-α) - 2 * Real.cos θ ≤
      Real.exp (Real.sqrt (α ^ 2 + θ ^ 2)) := by
  have hcos : 1 - θ ^ 2 / 2 ≤ Real.cos θ := Real.one_sub_sq_div_two_le_cos
  have hterm : Real.exp α + Real.exp (-α) - 2 ≤ Real.exp |α| := by
    rcases le_total 0 α with hα | hα
    · rw [abs_of_nonneg hα]
      have h1 : Real.exp (-α) ≤ 2 := by
        have hle : Real.exp (-α) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
        rw [Real.exp_zero] at hle
        linarith
      linarith
    · rw [abs_of_nonpos hα]
      have h1 : Real.exp α ≤ 2 := by
        have hle : Real.exp α ≤ Real.exp 0 := Real.exp_le_exp.mpr hα
        rw [Real.exp_zero] at hle
        linarith
      linarith
  have hmain := exp_sqrt_add_le α θ
  calc
    Real.exp α + Real.exp (-α) - 2 * Real.cos θ
        ≤ Real.exp α + Real.exp (-α) - 2 * (1 - θ ^ 2 / 2) := by linarith
    _ = (Real.exp α + Real.exp (-α) - 2) + θ ^ 2 := by ring
    _ ≤ Real.exp |α| + θ ^ 2 := by linarith
    _ ≤ Real.exp (Real.sqrt (α ^ 2 + θ ^ 2)) := hmain

/-- Proof of `LowFreqDefsStatement`. -/
theorem lowFreqDefs : LowFreqDefsStatement := by
  refine ⟨?_, ?_, ?_⟩
  · intro P Q I
    exact gSubset_isCompletelyMultiplicative P Q I
  · intro P Q J f s X h
    exact dirPolyTypical_eq_sum_subsetDirPoly_of_one_le_or_ne_zero P Q J f s X h
  · intro α θ
    exact lemmaA8 α θ

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound
