import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.Defs

noncomputable section
open scoped BigOperators Classical
open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.Defs

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-- The completely multiplicative prime-sieve indicator `g(n) = 1` iff every prime factor of `n`
satisfies `keepPrime` (the function `g_J` of Matomäki–Radziwiłł–Tao, arXiv:1503.05121v3,
Appendix A). -/
def sieveFn (keepPrime : ℕ → Prop) (n : ℕ) : ℂ := by
  classical
  exact if ∀ p ∈ n.primeFactors, keepPrime p then 1 else 0

/-- Basic properties of `sieveFn`: completely multiplicative, `{0,1}`-valued and `1`-bounded. -/
def SieveFnBasicStatement : Prop :=
  ∀ keepPrime : ℕ → Prop,
    sieveFn keepPrime 1 = 1 ∧
    IsCompletelyMultiplicative (sieveFn keepPrime) ∧
    (∀ n : ℕ, ‖sieveFn keepPrime n‖ = 0 ∨ ‖sieveFn keepPrime n‖ = 1) ∧
    (∀ n : ℕ, 1 ≤ n → ‖sieveFn keepPrime n‖ ≤ 1)

/-- MRT Lemma A.4(i) (arXiv:1503.05121v3, p. 22, eq. (A.3)): multiplying by the prime-sieve
function at most halves the prime distance. -/
def SieveDistanceStatement : Prop :=
  ∀ (f : ℕ → ℂ), IsCompletelyMultiplicative f →
    (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) →
    ∀ (keepPrime : ℕ → Prop) (t X : ℝ), 0 < X →
      (1 / 2 : ℝ) * primeDist f t X ≤
        primeDist (fun n => f n * sieveFn keepPrime n) t X

private lemma sieveFn_one (keepPrime : ℕ → Prop) : sieveFn keepPrime 1 = 1 := by
  classical
  unfold sieveFn
  rw [Nat.primeFactors_one]
  simp

private lemma sieveFn_mul (keepPrime : ℕ → Prop) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    sieveFn keepPrime (m * n) = sieveFn keepPrime m * sieveFn keepPrime n := by
  classical
  have hm0 : m ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  have hcond : (∀ p ∈ m.primeFactors ∪ n.primeFactors, keepPrime p) ↔
      (∀ p ∈ m.primeFactors, keepPrime p) ∧ (∀ p ∈ n.primeFactors, keepPrime p) := by
    constructor
    · intro H
      exact ⟨fun p hp => H p (Finset.mem_union_left _ hp),
        fun p hp => H p (Finset.mem_union_right _ hp)⟩
    · rintro ⟨H1, H2⟩ p hp
      rcases Finset.mem_union.mp hp with hp | hp
      · exact H1 p hp
      · exact H2 p hp
  unfold sieveFn
  rw [Nat.primeFactors_mul hm0 hn0]
  by_cases h1 : ∀ p ∈ m.primeFactors, keepPrime p
  · by_cases h2 : ∀ p ∈ n.primeFactors, keepPrime p
    · have h12 : ∀ p ∈ m.primeFactors ∪ n.primeFactors, keepPrime p := hcond.mpr ⟨h1, h2⟩
      rw [if_pos h12, if_pos h1, if_pos h2]
      norm_num
    · have h12 : ¬ ∀ p ∈ m.primeFactors ∪ n.primeFactors, keepPrime p :=
        fun H => h2 (hcond.mp H).2
      rw [if_neg h12, if_pos h1, if_neg h2]
      ring
  · have h12 : ¬ ∀ p ∈ m.primeFactors ∪ n.primeFactors, keepPrime p :=
      fun H => h1 (hcond.mp H).1
    rw [if_neg h12, if_neg h1]
    ring

private lemma sieveFn_eq_one_or_zero (keepPrime : ℕ → Prop) (n : ℕ) :
    sieveFn keepPrime n = 1 ∨ sieveFn keepPrime n = 0 := by
  classical
  unfold sieveFn
  split_ifs <;> simp

private lemma sieveFn_repr (keepPrime : ℕ → Prop) (n : ℕ) :
    sieveFn keepPrime n = if ∀ p ∈ n.primeFactors, keepPrime p then 1 else 0 := by
  rfl

theorem sieveFn_basic : SieveFnBasicStatement := by
  intro keepPrime
  refine ⟨sieveFn_one keepPrime, ⟨sieveFn_one keepPrime, ?_⟩, ?_, ?_⟩
  · intro m n hm hn
    exact sieveFn_mul keepPrime hm hn
  · intro n
    rcases sieveFn_eq_one_or_zero keepPrime n with h | h <;> simp [h]
  · intro n _
    rcases sieveFn_eq_one_or_zero keepPrime n with h | h <;> simp [h]

theorem sieve_distance : SieveDistanceStatement := by
  intro f hf hf_bound keepPrime t X hX
  classical
  unfold primeDist
  set S : Finset ℕ := (Finset.Icc 2 ⌊X⌋₊).filter Nat.Prime with hS
  have hterm : ∀ p ∈ S,
      (1 - (f p * (p : ℂ) ^ (-(t : ℂ) * Complex.I)).re) / (p : ℝ) ≤
        2 * ((1 - ((f p * sieveFn keepPrime p) *
          (p : ℂ) ^ (-(t : ℂ) * Complex.I)).re) / (p : ℝ)) := by
    intro p hp
    have hpPrime : p.Prime := (Finset.mem_filter.mp hp).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpPrime.pos
    have hpNe : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpPrime.ne_zero
    have hpow : ‖(p : ℂ) ^ (-(t : ℂ) * Complex.I)‖ = 1 := by
      rw [Complex.cpow_def_of_ne_zero hpNe, ← Complex.ofReal_natCast,
        ← Complex.ofReal_log hp_pos.le, Complex.norm_eq_abs, Complex.abs_exp]
      have hre0 : ∀ r : ℝ, ((r : ℂ) * (-(t : ℂ) * Complex.I)).re = 0 := fun r => by
        simp [Complex.mul_re]
      rw [hre0, Real.exp_zero]
    have hfnorm : ‖f p‖ ≤ 1 := hf_bound p hpPrime.one_le
    have hz_norm : ‖f p * (p : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ≤ 1 := by
      rw [norm_mul, hpow, mul_one]
      exact hfnorm
    have hz_abs : |(f p * (p : ℂ) ^ (-(t : ℂ) * Complex.I)).re| ≤ 1 := by
      have h1 : |(f p * (p : ℂ) ^ (-(t : ℂ) * Complex.I)).re| ≤
          ‖f p * (p : ℂ) ^ (-(t : ℂ) * Complex.I)‖ := by
        rw [Complex.norm_eq_abs]
        exact Complex.abs_re_le_abs _
      exact h1.trans hz_norm
    have hz_le : (f p * (p : ℂ) ^ (-(t : ℂ) * Complex.I)).re ≤ 1 := (abs_le.mp hz_abs).2
    have hz_ge : -1 ≤ (f p * (p : ℂ) ^ (-(t : ℂ) * Complex.I)).re := (abs_le.mp hz_abs).1
    have hg : sieveFn keepPrime p = if keepPrime p then 1 else 0 := by
      rw [sieveFn_repr]
      rw [hpPrime.primeFactors]
      simp
    have hmul : (f p * sieveFn keepPrime p) * (p : ℂ) ^ (-(t : ℂ) * Complex.I)
        = (f p * (p : ℂ) ^ (-(t : ℂ) * Complex.I)) * sieveFn keepPrime p := by ring
    have hpoint : 1 - (f p * (p : ℂ) ^ (-(t : ℂ) * Complex.I)).re ≤
        2 * (1 - ((f p * (p : ℂ) ^ (-(t : ℂ) * Complex.I)) * sieveFn keepPrime p).re) := by
      by_cases hkp : keepPrime p
      · have hg1 : sieveFn keepPrime p = 1 := by rw [hg]; simp [hkp]
        rw [hg1]
        simp only [map_one, mul_one]
        linarith
      · have hg0 : sieveFn keepPrime p = 0 := by rw [hg]; simp [hkp]
        rw [hg0]
        simp only [mul_zero, Complex.zero_re]
        linarith
    have hpoint' : 1 - (f p * (p : ℂ) ^ (-(t : ℂ) * Complex.I)).re ≤
        2 * (1 - ((f p * sieveFn keepPrime p) *
          (p : ℂ) ^ (-(t : ℂ) * Complex.I)).re) := by
      rw [hmul]
      exact hpoint
    calc
      (1 - (f p * (p : ℂ) ^ (-(t : ℂ) * Complex.I)).re) / (p : ℝ)
          ≤ (2 * (1 - ((f p * sieveFn keepPrime p) *
              (p : ℂ) ^ (-(t : ℂ) * Complex.I)).re)) / (p : ℝ) :=
            div_le_div_of_nonneg_right hpoint' hp_pos.le
      _ = 2 * ((1 - ((f p * sieveFn keepPrime p) *
              (p : ℂ) ^ (-(t : ℂ) * Complex.I)).re) / (p : ℝ)) := by
            ring
  calc
    (1 / 2 : ℝ) * ∑ p ∈ S,
        (1 - (f p * (p : ℂ) ^ (-(t : ℂ) * Complex.I)).re) / (p : ℝ)
        ≤ (1 / 2 : ℝ) * ∑ p ∈ S,
            2 * ((1 - ((f p * sieveFn keepPrime p) *
              (p : ℂ) ^ (-(t : ℂ) * Complex.I)).re) / (p : ℝ)) := by
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by norm_num)
    _ = ∑ p ∈ S,
          (1 - ((f p * sieveFn keepPrime p) *
            (p : ℂ) ^ (-(t : ℂ) * Complex.I)).re) / (p : ℝ) := by
          rw [← Finset.mul_sum]
          ring

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
