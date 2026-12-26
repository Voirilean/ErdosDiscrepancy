import Mathlib
import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Impl.LogAveragedElliott.CMReduction.CMExt

/-!
# The Möbius factor of a sequence

Second step of Proposition 2.2 of Tao, *The logarithmically averaged Chowla and Elliott
conjectures for two-point correlations* (`arXiv:1509.05422v4`): every `g : ℕ → ℂ` factors as the
Dirichlet convolution `g = cmExt g * hFac g`, where `hFac g = (μ · cmExt g) * g`.
-/

noncomputable section

open scoped BigOperators

open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Impl.LogAveragedElliott.CMReduction.CMExt

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.CMReduction.Factorization

/-- `cmExt g` as an arithmetic function (vanishing at `0`). -/
def cAF (g : ℕ → ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else cmExt g n, by simp⟩

/-- `g` as an arithmetic function (vanishing at `0`). -/
def gAF (g : ℕ → ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else g n, by simp⟩

/-- The Möbius function with complex values. -/
def muAF : ArithmeticFunction ℂ :=
  ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℂ)

/-- The Möbius factor as an arithmetic function. -/
def hAF (g : ℕ → ℂ) : ArithmeticFunction ℂ := muAF.pmul (cAF g) * gAF g

/-- The Möbius factor `h` with `g = cmExt g * h` (Dirichlet convolution). -/
def hFac (g : ℕ → ℂ) (n : ℕ) : ℂ := hAF g n

theorem cAF_apply (g : ℕ → ℂ) (n : ℕ) : cAF g n = if n = 0 then 0 else cmExt g n := rfl

theorem gAF_apply (g : ℕ → ℂ) (n : ℕ) : gAF g n = if n = 0 then 0 else g n := rfl

theorem muAF_apply (n : ℕ) : muAF n = (ArithmeticFunction.moebius n : ℂ) := rfl

/-- `μ · cmExt g` is the Dirichlet inverse of `cmExt g`. -/
theorem cAF_mul_inv (g : ℕ → ℂ) : cAF g * muAF.pmul (cAF g) = 1 := by
  ext n
  rw [mul_comm, ArithmeticFunction.mul_apply]
  have h : ∀ x ∈ n.divisorsAntidiagonal,
      (muAF.pmul (cAF g)) x.1 * cAF g x.2 = muAF x.1 * cAF g n := by
    intro x hx
    obtain ⟨hx, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    have h1 : x.1 ≠ 0 := by
      rintro h; rw [h, zero_mul] at hx; exact hn hx.symm
    have h2 : x.2 ≠ 0 := by
      rintro h; rw [h, mul_zero] at hx; exact hn hx.symm
    rw [ArithmeticFunction.pmul_apply, mul_assoc]
    congr 1
    simp only [cAF_apply, h1, h2, hn, if_false]
    rw [← cmExt_mul g _ _ (Nat.one_le_iff_ne_zero.mpr h1) (Nat.one_le_iff_ne_zero.mpr h2), hx]
  rw [Finset.sum_congr rfl h, ← Finset.sum_mul,
    Nat.sum_divisorsAntidiagonal (fun i _ => muAF i)]
  have hz : ∑ i ∈ n.divisors, muAF i = (1 : ArithmeticFunction ℂ) n := by
    rw [← ArithmeticFunction.coe_mul_zeta_apply, muAF,
      ArithmeticFunction.coe_moebius_mul_coe_zeta]
  rw [hz, ArithmeticFunction.one_apply]
  by_cases h1 : n = 1
  · subst h1
    simp [cAF_apply, cmExt_apply_one]
  · simp [h1]

theorem hFac_apply (g : ℕ → ℂ) (n : ℕ) :
    hFac g n = ∑ d ∈ n.divisors,
      (ArithmeticFunction.moebius d : ℂ) * cmExt g d * g (n / d) := by
  unfold hFac hAF
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun i j => (muAF.pmul (cAF g)) i * gAF g j)]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
  have hdn : n / d ≠ 0 := by
    have h := Nat.mem_divisors.mp hd
    exact (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero h.2) h.1)
      (Nat.pos_of_ne_zero hd0)).ne'
  rw [ArithmeticFunction.pmul_apply, muAF_apply, cAF_apply, gAF_apply, if_neg hd0, if_neg hdn]

/-- The convolution identity `g = cmExt g * hFac g` on positive integers. -/
theorem fac_conv (g : ℕ → ℂ) (n : ℕ) (hn : 1 ≤ n) :
    g n = ∑ d ∈ n.divisors, cmExt g d * hFac g (n / d) := by
  have h : cAF g * hAF g = gAF g := by
    unfold hAF
    rw [← mul_assoc, cAF_mul_inv, one_mul]
  have h' := congrArg (fun f : ArithmeticFunction ℂ => f n) h
  have hn0 : n ≠ 0 := by omega
  simp only [ArithmeticFunction.mul_apply] at h'
  rw [gAF_apply, if_neg hn0] at h'
  rw [← h', Nat.sum_divisorsAntidiagonal (fun i j => cAF g i * hAF g j)]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
  rw [cAF_apply, if_neg hd0]
  rfl

theorem fac_apply_one (g : ℕ → ℂ) (hg1 : g 1 = 1) : hFac g 1 = 1 := by
  rw [hFac_apply, Nat.divisors_one, Finset.sum_singleton]
  simp [cmExt_apply_one, hg1]

theorem fac_prime_pow (g : ℕ → ℂ) (p : ℕ) (hp : Nat.Prime p) (j : ℕ) :
    hFac g (p ^ (j + 1)) = g (p ^ (j + 1)) - g p * g (p ^ j) := by
  rw [hFac_apply, Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ',
    Finset.sum_range_succ']
  have h0 : ∀ i ∈ Finset.range j,
      (ArithmeticFunction.moebius (p ^ (i + 1 + 1)) : ℂ) * cmExt g (p ^ (i + 1 + 1)) *
        g (p ^ (j + 1) / p ^ (i + 1 + 1)) = 0 := by
    intro i _
    rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega), if_neg (by omega)]
    simp
  rw [Finset.sum_eq_zero h0]
  have h1 : p ^ (j + 1) / p ^ (0 + 1) = p ^ j := by
    rw [zero_add, pow_one, pow_succ, Nat.mul_div_cancel _ hp.pos]
  rw [h1, zero_add, zero_add, pow_one, pow_zero, Nat.div_one,
    ArithmeticFunction.moebius_apply_prime hp, ArithmeticFunction.moebius_apply_one,
    cmExt_prime g p hp, cmExt_apply_one]
  push_cast
  ring

theorem fac_prime (g : ℕ → ℂ) (p : ℕ) (hp : Nat.Prime p) (hg1 : g 1 = 1) : hFac g p = 0 := by
  have h := fac_prime_pow g p hp 0
  simp only [zero_add, pow_one, pow_zero, hg1, mul_one, sub_self] at h
  exact h

theorem fac_norm_prime_pow (g : ℕ → ℂ) (hg : ∀ n : ℕ, 1 ≤ n → ‖g n‖ = 1)
    (p : ℕ) (hp : Nat.Prime p) (j : ℕ) (hj : 2 ≤ j) : ‖hFac g (p ^ j)‖ ≤ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rw [fac_prime_pow g p hp]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, hg _ (Nat.one_le_pow _ _ hp.pos), hg p hp.one_le,
    hg _ (Nat.one_le_pow _ _ hp.pos)]
  norm_num

theorem fac_norm_le (g : ℕ → ℂ) (hg : ∀ n : ℕ, 1 ≤ n → ‖g n‖ = 1) (n : ℕ) (hn : 1 ≤ n) :
    ‖hFac g n‖ ≤ (n : ℝ) := by
  rw [hFac_apply]
  refine (norm_sum_le _ _).trans ?_
  have h : ∀ d ∈ n.divisors,
      ‖(ArithmeticFunction.moebius d : ℂ) * cmExt g d * g (n / d)‖ ≤ 1 := by
    intro d hd
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    have hnd : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd hn (Nat.mem_divisors.mp hd).1) hd0
    rw [norm_mul, norm_mul, cmExt_norm g hg d hd0, hg _ hnd, mul_one, mul_one,
      ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  refine (Finset.sum_le_sum h).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast Nat.card_divisors_le_self n

theorem fac_mult (g : ℕ → ℂ) (hg : IsMultiplicative g) : IsMultiplicative (hFac g) := by
  have hgAF : (gAF g).IsMultiplicative := by
    rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
    refine ⟨by rw [gAF_apply, if_neg one_ne_zero, hg.1], fun {m n} hm hn hmn => ?_⟩
    rw [gAF_apply, gAF_apply, gAF_apply, if_neg hm, if_neg hn, if_neg (mul_ne_zero hm hn)]
    exact hg.2 m n (Nat.one_le_iff_ne_zero.mpr hm) (Nat.one_le_iff_ne_zero.mpr hn) hmn
  have hcAF : (cAF g).IsMultiplicative := by
    rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
    refine ⟨by rw [cAF_apply, if_neg one_ne_zero, cmExt_apply_one], fun {m n} hm hn _ => ?_⟩
    rw [cAF_apply, cAF_apply, cAF_apply, if_neg hm, if_neg hn, if_neg (mul_ne_zero hm hn)]
    exact cmExt_mul g m n (Nat.one_le_iff_ne_zero.mpr hm) (Nat.one_le_iff_ne_zero.mpr hn)
  have hmu : muAF.IsMultiplicative := ArithmeticFunction.isMultiplicative_moebius.intCast
  have h : (hAF g).IsMultiplicative := (hmu.pmul hcAF).mul hgAF
  exact ⟨h.1, fun m n _ _ hmn => h.2 hmn⟩

end ErdosDiscrepancy.Impl.LogAveragedElliott.CMReduction.Factorization
