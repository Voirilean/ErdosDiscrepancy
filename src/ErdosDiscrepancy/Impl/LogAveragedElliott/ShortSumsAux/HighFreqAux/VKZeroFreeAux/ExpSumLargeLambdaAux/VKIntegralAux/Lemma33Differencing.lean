import Mathlib
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.VKIntegralAux.Section3Defs

set_option maxHeartbeats 1600000

noncomputable section

open scoped BigOperators
open Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-!
# Ford Lemma 3.3: one difference step `L_s → K_s`

This module formalizes Lemma 3.3 of K. Ford, *Vinogradov's integral and bounds
for the Riemann zeta function* (Proc. LMS 85 (2002), arXiv:1910.08209, pp. 18–19).

Given a polynomial system `Φ` of type `(d, T)` with `d ≤ k - 2`, we bound the
congruence-restricted count `L_s(P, Q; Φ; p, q, r)` by splitting into the
diagonal part `U_0` (`w_i = z_i` for some `i`) and the off-diagonal part `U_1`
(`w_i ≠ z_i` for every `i`). Using discrete Fourier orthogonality on
`(Fin k → ZMod M)` for a sufficiently large modulus `M`, Hölder's inequality
controls `U_0` and Cauchy–Schwarz together with polynomial shift-differencing
`Υ_j(z) = Φ_j(z + h p^r) - Φ_j(z)` controls `U_1`.
-/

/-- Pinned statement of Ford Lemma 3.3 (card `M02D6C2A1CAF`). -/
def VKLemma33Statement : Prop :=
  ∀ (k s d r p q : ℕ) (T : ℤ) (Φ : Fin k → Polynomial ℤ) (P Q : ℝ),
    d ≤ s → 2 ≤ r → r ≤ k → d + 2 ≤ k → 1 ≤ q → Nat.Prime p →
    1 ≤ T → VKPolyType k d T Φ → 1 ≤ P → 0 ≤ Q →
    ∃ (T' : ℤ) (Υ : Fin k → Polynomial ℤ),
      1 ≤ T' ∧ T ≤ T' ∧ (T' : ℝ) ≤ P * (T : ℝ) ∧ VKPolyType k (d + 1) T' Υ ∧
      (VKCountL k s P Q Φ p q r : ℝ) ≤
        (2 * P) ^ k *
          max ((k : ℝ) ^ k * (VKCompleteCount s k ⌊Q⌋₊ : ℝ))
              (2 * ((p : ℝ) ^ (r * k))⁻¹ *
                Real.sqrt ((VKCompleteCount s k ⌊Q⌋₊ : ℝ) *
                  (VKCountK k s P Q Υ (p * q) : ℝ)))

/-! ### Section 1: Polynomial shift-differencing and `VKPolyType` -/

/-- The shift-differenced system `Υ_j(z) = Φ_j(z + c) - Φ_j(z)` for `j > d + 1`
and `0` for `j ≤ d + 1`. -/
def vkShiftDiffPoly (k d : ℕ) (Φ : Fin k → Polynomial ℤ) (c : ℤ) :
    Fin k → Polynomial ℤ :=
  fun j =>
    if j.val + 1 ≤ d + 1 then 0
    else (Φ j).comp (Polynomial.X + Polynomial.C c) - Φ j

private lemma coeff_X_add_C_pow_sub_X_pow (i m : ℕ) (c : ℤ) :
    ((Polynomial.X + Polynomial.C c) ^ i - Polynomial.X ^ i).coeff m =
      if m < i then (Nat.choose i m : ℤ) * c ^ (i - m) else 0 := by
  rw [add_pow, Polynomial.coeff_sub, Polynomial.finset_sum_coeff]
  have hterm : ∀ l ∈ Finset.range (i + 1),
      (Polynomial.X ^ l * Polynomial.C c ^ (i - l) * ((i.choose l : ℕ) : Polynomial ℤ)).coeff m =
        if l = m then (i.choose l : ℤ) * c ^ (i - l) else 0 := by
    intro l _
    have hnat : ((i.choose l : ℕ) : Polynomial ℤ) = Polynomial.C (i.choose l : ℤ) := by
      simp
    rw [← Polynomial.C_pow, hnat, mul_assoc, ← Polynomial.C_mul,
      mul_comm (Polynomial.X ^ l), Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases h : l = m
    · subst h; simp [mul_comm]
    · simp [h, Ne.symm h]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp only [Finset.mem_range, Polynomial.coeff_X_pow]
  by_cases hlt : m < i
  · have hlt1 : m < i + 1 := by omega
    have hne : i ≠ m := by omega
    simp [hlt, hlt1, hne, Ne.symm hne]
  · by_cases heq : m = i
    · subst heq
      simp
    · have hge : ¬ m < i + 1 := by omega
      have hne : i ≠ m := by omega
      simp [hlt, hge, hne, Ne.symm hne]

private lemma coeff_comp_X_add_C_sub (P : Polynomial ℤ) (c : ℤ) (m : ℕ) :
    (P.comp (Polynomial.X + Polynomial.C c) - P).coeff m =
      ∑ i ∈ Finset.range (P.natDegree + 1),
        P.coeff i * (if m < i then (Nat.choose i m : ℤ) * c ^ (i - m) else 0) := by
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow P]
  rw [Polynomial.sum_comp, ← Finset.sum_sub_distrib, Polynomial.finset_sum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
    ← mul_sub, Polynomial.coeff_C_mul, coeff_X_add_C_pow_sub_X_pow]

private lemma natDegree_and_leadingCoeff_comp_X_add_C_sub
    (P : Polynomial ℤ) (c : ℤ) (hdeg : 1 ≤ P.natDegree) (hP : P.leadingCoeff ≠ 0)
    (hc : c ≠ 0) :
    (P.comp (Polynomial.X + Polynomial.C c) - P).natDegree = P.natDegree - 1 ∧
      (P.comp (Polynomial.X + Polynomial.C c) - P).leadingCoeff =
        (P.natDegree : ℤ) * c * P.leadingCoeff := by
  set n := P.natDegree
  set Q := P.comp (Polynomial.X + Polynomial.C c) - P
  have hcoeff_ge : ∀ m, n ≤ m → Q.coeff m = 0 := by
    intro m hm
    rw [coeff_comp_X_add_C_sub]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' : i < n + 1 := Finset.mem_range.mp hi
    have hnot : ¬ m < i := by omega
    simp [hnot]
  have hcoeff_pred : Q.coeff (n - 1) = (n : ℤ) * c * P.leadingCoeff := by
    rw [coeff_comp_X_add_C_sub, Finset.sum_range_succ]
    have hinit : ∑ i ∈ Finset.range n,
        P.coeff i * (if n - 1 < i then (Nat.choose i (n - 1) : ℤ) * c ^ (i - (n - 1)) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi' : i < n := Finset.mem_range.mp hi
      have hnot : ¬ n - 1 < i := by omega
      simp [hnot]
    rw [hinit, zero_add]
    have hlt : n - 1 < n := by omega
    have hsub : n - (n - 1) = 1 := by omega
    have hch : Nat.choose n (n - 1) = n := by
      rw [← Nat.choose_symm (by omega : n - 1 ≤ n), hsub]
      exact Nat.choose_one_right n
    rw [if_pos hlt, hch, hsub, pow_one]
    change P.coeff P.natDegree * ((n : ℤ) * c) = (n : ℤ) * c * P.leadingCoeff
    rw [← Polynomial.leadingCoeff]
    ring
  have hne : Q.coeff (n - 1) ≠ 0 := by
    rw [hcoeff_pred]
    have hn0 : (n : ℤ) ≠ 0 := by omega
    exact mul_ne_zero (mul_ne_zero hn0 hc) hP
  have hQdeg_le : Q.natDegree ≤ n - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    exact hcoeff_ge m (by omega)
  have hQdeg_ge : n - 1 ≤ Q.natDegree := Polynomial.le_natDegree_of_ne_zero hne
  have hQdeg : Q.natDegree = n - 1 := le_antisymm hQdeg_le hQdeg_ge
  refine ⟨hQdeg, ?_⟩
  rw [Polynomial.leadingCoeff, hQdeg, hcoeff_pred]

private lemma factorial_div_mul_eq (a b : ℕ) (hb : 1 ≤ b) (hba : b ≤ a) :
    b * (Nat.factorial a / Nat.factorial b) = Nat.factorial a / Nat.factorial (b - 1) := by
  have hdvd1 : Nat.factorial b ∣ Nat.factorial a := Nat.factorial_dvd_factorial hba
  have hdvd2 : Nat.factorial (b - 1) ∣ Nat.factorial a :=
    Nat.factorial_dvd_factorial (by omega)
  have hfac : b * Nat.factorial (b - 1) = Nat.factorial b := by
    cases b with
    | zero => omega
    | succ b' => simp [Nat.factorial_succ]
  have hpos : 0 < Nat.factorial (b - 1) := Nat.factorial_pos _
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc
    b * (Nat.factorial a / Nat.factorial b) * Nat.factorial (b - 1)
        = (Nat.factorial a / Nat.factorial b) * (b * Nat.factorial (b - 1)) := by ring
    _ = (Nat.factorial a / Nat.factorial b) * Nat.factorial b := by rw [hfac]
    _ = Nat.factorial a := Nat.div_mul_cancel hdvd1
    _ = (Nat.factorial a / Nat.factorial (b - 1)) * Nat.factorial (b - 1) :=
      (Nat.div_mul_cancel hdvd2).symm

private lemma vkShiftDiffPoly_type {k d : ℕ} {T c : ℤ} {Φ : Fin k → Polynomial ℤ}
    (hT : 1 ≤ T) (hc : 1 ≤ c) (hΦ : VKPolyType k d T Φ) :
    VKPolyType k (d + 1) (c * T) (vkShiftDiffPoly k d Φ c) := by
  rcases hΦ with ⟨m, hm⟩
  refine ⟨m, fun j => ⟨?_, ?_⟩⟩
  · intro hj
    simp [vkShiftDiffPoly, hj]
  · intro hj
    have hnot : ¬ j.val + 1 ≤ d + 1 := by omega
    have hgt : d < j.val + 1 := by omega
    obtain ⟨hdeg, hlc⟩ := (hm j).2 hgt
    have hdeg1 : 1 ≤ (Φ j).natDegree := by omega
    have hlc_ne : (Φ j).leadingCoeff ≠ 0 := by
      rw [hlc]
      have hfac_pos : 0 < Nat.factorial (j.val + 1) / Nat.factorial (j.val + 1 - d) := by
        have hdvd : Nat.factorial (j.val + 1 - d) ∣ Nat.factorial (j.val + 1) :=
          Nat.factorial_dvd_factorial (by omega)
        have hpos : 0 < Nat.factorial (j.val + 1) := Nat.factorial_pos _
        have hpos' : 0 < Nat.factorial (j.val + 1 - d) := Nat.factorial_pos _
        exact Nat.div_pos (Nat.le_of_dvd hpos hdvd) hpos'
      have h1 : ((Nat.factorial (j.val + 1) / Nat.factorial (j.val + 1 - d) : ℕ) : ℤ) ≠ 0 := by
        omega
      have h2 : (2 : ℤ) ^ m ≠ 0 := by positivity
      have h3 : T ≠ 0 := by omega
      exact mul_ne_zero (mul_ne_zero h1 h2) h3
    have hc_ne : c ≠ 0 := by omega
    obtain ⟨hQdeg, hQlc⟩ :=
      natDegree_and_leadingCoeff_comp_X_add_C_sub (Φ j) c hdeg1 hlc_ne hc_ne
    simp only [vkShiftDiffPoly, hnot, ↓reduceIte]
    refine ⟨by omega, ?_⟩
    rw [hQlc, hdeg, hlc]
    have hsub : j.val + 1 - d - 1 = j.val + 1 - (d + 1) := by omega
    have hfac_eq := factorial_div_mul_eq (j.val + 1) (j.val + 1 - d) (by omega) (by omega)
    rw [hsub] at hfac_eq
    have hfac_int :
        ((j.val + 1 - d : ℕ) : ℤ) *
            ((Nat.factorial (j.val + 1) / Nat.factorial (j.val + 1 - d) : ℕ) : ℤ) =
          ((Nat.factorial (j.val + 1) / Nat.factorial (j.val + 1 - (d + 1)) : ℕ) : ℤ) := by
      exact_mod_cast hfac_eq
    calc
      ((j.val + 1 - d : ℕ) : ℤ) * c *
          (((Nat.factorial (j.val + 1) / Nat.factorial (j.val + 1 - d) : ℕ) : ℤ) * 2 ^ m * T)
          = (((j.val + 1 - d : ℕ) : ℤ) *
              ((Nat.factorial (j.val + 1) / Nat.factorial (j.val + 1 - d) : ℕ) : ℤ)) *
              2 ^ m * (c * T) := by ring
      _ = ((Nat.factorial (j.val + 1) / Nat.factorial (j.val + 1 - (d + 1)) : ℕ) : ℤ) *
            2 ^ m * (c * T) := by rw [hfac_int]

private lemma vkShiftDiff_const_of_le {k d : ℕ} {T : ℤ} {Φ : Fin k → Polynomial ℤ}
    (hΦ : VKPolyType k d T Φ) (c : ℤ) (j : Fin k) (hj : j.val + 1 ≤ d + 1) :
    ∃ C : ℤ, ∀ z : ℤ, (Φ j).eval (z + c) - (Φ j).eval z = C := by
  rcases hΦ with ⟨m, hm⟩
  by_cases hle : j.val + 1 ≤ d
  · have hzero : Φ j = 0 := (hm j).1 hle
    refine ⟨0, fun z => by simp [hzero]⟩
  · have hgt : d < j.val + 1 := by omega
    have hdeg : (Φ j).natDegree = 1 := by
      have := ((hm j).2 hgt).1
      omega
    have heq : Φ j = Polynomial.C ((Φ j).coeff 0) + Polynomial.C ((Φ j).coeff 1) * Polynomial.X := by
      conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow (Φ j), hdeg]
      simp [Finset.sum_range_succ]
    refine ⟨(Φ j).coeff 1 * c, fun z => ?_⟩
    conv_lhs => rw [heq]
    simp
    ring

/-! ### Section 2: Discrete Fourier orthogonality on `Fin k → ZMod M` -/

private def vkChar (M : ℕ) (a : ZMod M) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℝ) / (M : ℝ)))

private lemma vkChar_zero (M : ℕ) : vkChar M 0 = 1 := by
  simp [vkChar]

private lemma vkChar_norm (M : ℕ) (a : ZMod M) : ‖vkChar M a‖ = 1 := by
  unfold vkChar
  have h : (2 * Real.pi * Complex.I * ((a.val : ℝ) / (M : ℝ))) =
      (((2 * Real.pi * ((a.val : ℝ) / (M : ℝ))) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma vkChar_add (M : ℕ) [NeZero M] (a b : ZMod M) :
    vkChar M (a + b) = vkChar M a * vkChar M b := by
  unfold vkChar
  rw [← Complex.exp_add]
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hmod : (a + b).val = (a.val + b.val) % M := ZMod.val_add a b
  have hdiv : (a.val + b.val) = M * ((a.val + b.val) / M) + (a.val + b.val) % M :=
    (Nat.div_add_mod _ _).symm
  set q : ℕ := (a.val + b.val) / M
  have hreal : ((a + b).val : ℝ) / (M : ℝ) =
      ((a.val : ℝ) / (M : ℝ) + (b.val : ℝ) / (M : ℝ)) - (q : ℝ) := by
    rw [hmod, ← add_div, eq_sub_iff_add_eq]
    have hdivR : (a.val : ℝ) + (b.val : ℝ) =
        (M : ℝ) * (q : ℝ) + (((a.val + b.val) % M : ℕ) : ℝ) := by
      exact_mod_cast hdiv
    rw [div_add' _ _ _ hM, div_eq_div_iff hM hM]
    rw [hdivR]; ring
  have hrealC : (((a + b).val : ℝ) : ℂ) / ((M : ℝ) : ℂ) =
      (((a.val : ℝ) : ℂ) / ((M : ℝ) : ℂ) + ((b.val : ℝ) : ℂ) / ((M : ℝ) : ℂ)) - (q : ℂ) := by
    exact_mod_cast hreal
  have hexp :
      2 * Real.pi * Complex.I * ((((a + b).val : ℝ) : ℂ) / ((M : ℝ) : ℂ)) =
        (2 * Real.pi * Complex.I * ((((a.val : ℝ) : ℂ) / ((M : ℝ) : ℂ))) +
         2 * Real.pi * Complex.I * ((((b.val : ℝ) : ℂ) / ((M : ℝ) : ℂ)))) +
        ((-(q : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hrealC]
    push_cast
    ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma vkChar_neg (M : ℕ) [NeZero M] (a : ZMod M) :
    vkChar M (-a) = starRingEnd ℂ (vkChar M a) := by
  have hmul : vkChar M (-a) * vkChar M a = 1 := by
    rw [← vkChar_add, neg_add_cancel, vkChar_zero]
  have hstar : starRingEnd ℂ (vkChar M a) * vkChar M a = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, vkChar_norm]
    norm_num
  have hne : vkChar M a ≠ 0 := by
    intro h0
    have := vkChar_norm M a
    rw [h0, norm_zero] at this
    norm_num at this
  exact mul_right_cancel₀ hne (hmul.trans hstar.symm)

private lemma vkChar_nat_mul (M : ℕ) [NeZero M] (n : ℕ) (c : ZMod M) :
    vkChar M ((n : ZMod M) * c) = (vkChar M c) ^ n := by
  induction n with
  | zero => simp [vkChar_zero]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, vkChar_add, ih, pow_succ]

private lemma sum_vkChar_mul (M : ℕ) [NeZero M] (c : ZMod M) :
    ∑ a : ZMod M, vkChar M (a * c) = if c = 0 then (M : ℂ) else 0 := by
  by_cases hc : c = 0
  · subst hc
    simp [vkChar_zero]
  · simp only [hc, ↓reduceIte]
    have hMpos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
    have hbij : ∑ a : ZMod M, vkChar M (a * c) =
        ∑ n ∈ Finset.range M, (vkChar M c) ^ n := by
      cases M with
      | zero => exact absurd rfl (NeZero.ne 0)
      | succ m =>
        rw [← Fin.sum_univ_eq_sum_range (fun n => (vkChar (m + 1) c) ^ n)]
        refine Finset.sum_congr rfl fun (i : ZMod (m + 1)) _ => ?_
        have hi : i = ((i.val : ℕ) : ZMod (m + 1)) := (ZMod.natCast_zmod_val i).symm
        conv_lhs => rw [hi]
        exact vkChar_nat_mul (m + 1) i.val c
    rw [hbij]
    have hζ_ne : vkChar M c ≠ 1 := by
      intro h1
      unfold vkChar at h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨n, hn⟩
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdiv : (((c.val : ℝ) : ℂ) / ((M : ℝ) : ℂ)) = (n : ℂ) := by
        apply mul_left_cancel₀ h2pi
        calc
          2 * Real.pi * Complex.I * (((c.val : ℝ) : ℂ) / ((M : ℝ) : ℂ))
              = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
          _ = 2 * Real.pi * Complex.I * (n : ℂ) := by ring
      have hdivR : (c.val : ℝ) / (M : ℝ) = (n : ℝ) := by exact_mod_cast hdiv
      have hcval_pos : 0 < c.val := by
        by_contra h0
        have : c.val = 0 := by omega
        exact hc ((ZMod.val_eq_zero c).mp this)
      have hcval_lt : c.val < M := ZMod.val_lt c
      have hgt0 : (0 : ℝ) < (n : ℝ) := by
        rw [← hdivR]; positivity
      have hlt1 : (n : ℝ) < 1 := by
        rw [← hdivR]
        rw [div_lt_one (by exact_mod_cast hMpos)]
        exact_mod_cast hcval_lt
      have hn_pos : (0 : ℤ) < n := by exact_mod_cast hgt0
      have hn_lt : n < (1 : ℤ) := by exact_mod_cast hlt1
      omega
    rw [geom_sum_eq hζ_ne]
    have hpow : (vkChar M c) ^ M = 1 := by
      rw [← vkChar_nat_mul]
      simp [vkChar_zero]
    rw [hpow, sub_self, zero_div]

private def vkVecChar (M : ℕ) {k : ℕ} (α : Fin k → ZMod M) (v : Fin k → ℤ) : ℂ :=
  ∏ j : Fin k, vkChar M (α j * (v j : ZMod M))

private lemma vkVecChar_zero (M : ℕ) {k : ℕ} (α : Fin k → ZMod M) :
    vkVecChar M α 0 = 1 := by
  simp [vkVecChar, vkChar_zero]

private lemma vkVecChar_norm (M : ℕ) {k : ℕ} (α : Fin k → ZMod M) (v : Fin k → ℤ) :
    ‖vkVecChar M α v‖ = 1 := by
  unfold vkVecChar
  rw [norm_prod]
  exact Finset.prod_eq_one fun j _ => vkChar_norm M _

private lemma vkVecChar_add (M : ℕ) [NeZero M] {k : ℕ} (α : Fin k → ZMod M) (u v : Fin k → ℤ) :
    vkVecChar M α (u + v) = vkVecChar M α u * vkVecChar M α v := by
  simp only [vkVecChar, Pi.add_apply, Int.cast_add, mul_add, vkChar_add, Finset.prod_mul_distrib]

private lemma vkVecChar_neg_arg (M : ℕ) [NeZero M] {k : ℕ} (α : Fin k → ZMod M) (v : Fin k → ℤ) :
    vkVecChar M α (-v) = starRingEnd ℂ (vkVecChar M α v) := by
  simp only [vkVecChar, Pi.neg_apply, Int.cast_neg, mul_neg, vkChar_neg, map_prod]

private lemma vkVecChar_neg_freq (M : ℕ) [NeZero M] {k : ℕ} (α : Fin k → ZMod M) (v : Fin k → ℤ) :
    vkVecChar M (-α) v = starRingEnd ℂ (vkVecChar M α v) := by
  simp only [vkVecChar, Pi.neg_apply, neg_mul, vkChar_neg, map_prod]

private lemma vkVecChar_sub (M : ℕ) [NeZero M] {k : ℕ} (α : Fin k → ZMod M) (u v : Fin k → ℤ) :
    vkVecChar M α (u - v) = vkVecChar M α u * starRingEnd ℂ (vkVecChar M α v) := by
  rw [sub_eq_add_neg, vkVecChar_add, vkVecChar_neg_arg]

private lemma zmod_intCast_eq_zero_iff_of_natAbs_lt {M : ℕ} (x : ℤ) (hx : x.natAbs < M) :
    (x : ZMod M) = 0 ↔ x = 0 := by
  constructor
  · intro h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    have hdvd : M ∣ x.natAbs := Int.natCast_dvd.mp h
    have h0 : x.natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hx
    exact Int.natAbs_eq_zero.mp h0
  · intro h; simp [h]

private lemma sum_vkVecChar_eq (M : ℕ) [NeZero M] {k : ℕ} (v : Fin k → ℤ)
    (hv : ∀ j : Fin k, (v j).natAbs < M) :
    ∑ α : Fin k → ZMod M, vkVecChar M α v =
      if (∀ j : Fin k, v j = 0) then ((M : ℂ) ^ k) else 0 := by
  have hprod : ∑ α : Fin k → ZMod M, vkVecChar M α v =
      ∏ j : Fin k, ∑ a : ZMod M, vkChar M (a * (v j : ZMod M)) := by
    simpa [vkVecChar] using
      (Fintype.prod_sum (fun (j : Fin k) (a : ZMod M) => vkChar M (a * (v j : ZMod M)))).symm
  rw [hprod]
  by_cases hall : ∀ j : Fin k, v j = 0
  · simp only [hall, ↓reduceIte]
    have hterm : ∀ j : Fin k, ∑ a : ZMod M, vkChar M (a * (0 : ZMod M)) = (M : ℂ) := by
      intro j; rw [sum_vkChar_mul]; simp
    simp [hterm, vkChar_zero]
  · simp only [hall, ↓reduceIte]
    push_neg at hall
    rcases hall with ⟨j₀, hj₀⟩
    refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
    rw [sum_vkChar_mul]
    have hne : (v j₀ : ZMod M) ≠ 0 := by
      intro h0
      exact hj₀ ((zmod_intCast_eq_zero_iff_of_natAbs_lt (v j₀) (hv j₀)).mp h0)
    simp [hne]

/-! ### Section 3: Finite Hölder, power-mean, and Cauchy–Schwarz inequalities -/

private lemma holder_pow_k {ι : Type*} (s : Finset ι) (k : ℕ) (hk : 2 ≤ k)
    (a b : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) :
    (∑ i ∈ s, a i ^ (k - 1) * b i) ^ k ≤
      (∑ i ∈ s, a i ^ k * b i) ^ (k - 1) * (∑ i ∈ s, b i) := by
  set A := ∑ i ∈ s, a i ^ k * b i
  set B := ∑ i ∈ s, b i
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun i hi => mul_nonneg (pow_nonneg (ha i hi) _) (hb i hi)
  have hB0 : 0 ≤ B := Finset.sum_nonneg hb
  by_cases hB : B = 0
  · have hb0 : ∀ i ∈ s, b i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hb).mp hB
    have hL : ∑ i ∈ s, a i ^ (k - 1) * b i = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hb0 i hi, mul_zero]
    rw [hL, zero_pow (by omega), hB, mul_zero]
  by_cases hA : A = 0
  · have hab0 : ∀ i ∈ s, a i ^ k * b i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i hi =>
        mul_nonneg (pow_nonneg (ha i hi) _) (hb i hi)).mp hA
    have hL : ∑ i ∈ s, a i ^ (k - 1) * b i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rcases mul_eq_zero.mp (hab0 i hi) with h1 | h2
      · have : a i = 0 := pow_eq_zero h1
        rw [this, zero_pow (by omega), zero_mul]
      · rw [h2, mul_zero]
    rw [hL, zero_pow (by omega), hA, zero_pow (by omega), zero_mul]
  have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA)
  have hBpos : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hB)
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  set w1 : ℝ := ((k - 1 : ℕ) : ℝ) / (k : ℝ)
  set w2 : ℝ := 1 / (k : ℝ)
  have hw1 : 0 ≤ w1 := by positivity
  have hw2 : 0 ≤ w2 := by positivity
  have hwsum : w1 + w2 = 1 := by
    simp only [w1, w2]
    rw [← add_div]
    have hkn : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega)
    rw [hkn, div_self hkpos.ne']
  have hpt : ∀ i ∈ s,
      (a i ^ (k - 1) * b i) / (A ^ w1 * B ^ w2) ≤
        w1 * (a i ^ k * b i / A) + w2 * (b i / B) := by
    intro i hi
    have hu : 0 ≤ a i ^ k * b i / A :=
      div_nonneg (mul_nonneg (pow_nonneg (ha i hi) _) (hb i hi)) hA0
    have hv : 0 ≤ b i / B := div_nonneg (hb i hi) hB0
    have ham := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 hu hv hwsum
    refine le_trans (le_of_eq ?_) ham
    rw [Real.div_rpow (mul_nonneg (pow_nonneg (ha i hi) _) (hb i hi)) hA0,
      Real.div_rpow (hb i hi) hB0,
      Real.mul_rpow (pow_nonneg (ha i hi) _) (hb i hi)]
    have ha_pow : (a i ^ k) ^ w1 = a i ^ (k - 1) := by
      rw [← Real.rpow_natCast (a i) k, ← Real.rpow_mul (ha i hi)]
      have hmul : (k : ℝ) * w1 = ((k - 1 : ℕ) : ℝ) := by
        simp only [w1]; field_simp [hkpos.ne']
      rw [hmul, Real.rpow_natCast]
    have hb_pow : b i ^ w1 * b i ^ w2 = b i := by
      by_cases hbi : b i = 0
      · rw [hbi, Real.zero_rpow (by
          simp only [w1]
          have : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
            have : 1 ≤ k - 1 := by omega
            exact_mod_cast this
          exact (div_pos this hkpos).ne'), zero_mul]
      · rw [← Real.rpow_add (lt_of_le_of_ne (hb i hi) (Ne.symm hbi)), hwsum, Real.rpow_one]
    rw [ha_pow]
    calc
      a i ^ (k - 1) * b i / (A ^ w1 * B ^ w2)
          = a i ^ (k - 1) * (b i ^ w1 * b i ^ w2) / (A ^ w1 * B ^ w2) := by rw [hb_pow]
      _ = (a i ^ (k - 1) * b i ^ w1 / A ^ w1) * (b i ^ w2 / B ^ w2) := by ring
  have hsum : (∑ i ∈ s, a i ^ (k - 1) * b i) / (A ^ w1 * B ^ w2) ≤ 1 := by
    rw [Finset.sum_div]
    calc
      ∑ i ∈ s, (a i ^ (k - 1) * b i) / (A ^ w1 * B ^ w2)
          ≤ ∑ i ∈ s, (w1 * (a i ^ k * b i / A) + w2 * (b i / B)) := Finset.sum_le_sum hpt
      _ = w1 * (∑ i ∈ s, a i ^ k * b i / A) + w2 * (∑ i ∈ s, b i / B) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = w1 * (A / A) + w2 * (B / B) := by rw [← Finset.sum_div, ← Finset.sum_div]
      _ = w1 + w2 := by rw [div_self hApos.ne', div_self hBpos.ne', mul_one, mul_one]
      _ = 1 := hwsum
  have hden : 0 < A ^ w1 * B ^ w2 := mul_pos (Real.rpow_pos_of_pos hApos _) (Real.rpow_pos_of_pos hBpos _)
  have h1 : ∑ i ∈ s, a i ^ (k - 1) * b i ≤ A ^ w1 * B ^ w2 := (div_le_one hden).mp hsum
  have hL0 : 0 ≤ ∑ i ∈ s, a i ^ (k - 1) * b i :=
    Finset.sum_nonneg fun i hi => mul_nonneg (pow_nonneg (ha i hi) _) (hb i hi)
  calc
    (∑ i ∈ s, a i ^ (k - 1) * b i) ^ k
        ≤ (A ^ w1 * B ^ w2) ^ k := pow_le_pow_left₀ hL0 h1 k
    _ = (A ^ w1) ^ k * (B ^ w2) ^ k := mul_pow _ _ _
    _ = A ^ (k - 1) * B := by
        rw [← Real.rpow_natCast (A ^ w1) k, ← Real.rpow_mul hA0,
          ← Real.rpow_natCast (B ^ w2) k, ← Real.rpow_mul hB0]
        have h1' : w1 * (k : ℝ) = ((k - 1 : ℕ) : ℝ) := by
          simp only [w1]; field_simp [hkpos.ne']
        have h2' : w2 * (k : ℝ) = 1 := by
          simp only [w2]; field_simp [hkpos.ne']
        rw [h1', h2', Real.rpow_natCast, Real.rpow_one]

private lemma sum_pow_le_card_pow_mul_sum {ι : Type*} (s : Finset ι) (k : ℕ) (hk : 1 ≤ k)
    (a : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) :
    (∑ i ∈ s, a i) ^ k ≤ (s.card : ℝ) ^ (k - 1) * ∑ i ∈ s, a i ^ k := by
  by_cases hs : s.card = 0
  · have hempty : s = ∅ := Finset.card_eq_zero.mp hs
    subst hempty
    simp [zero_pow (by omega : k ≠ 0)]
  have hcard : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hs
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ k) := convexOn_pow k
  have hj := hconv.map_sum_le (t := s) (w := fun _ => (s.card : ℝ)⁻¹) (p := a)
    (fun _ _ => by positivity)
    (by simp [mul_inv_cancel₀ hcard.ne'])
    (fun i hi => ha i hi)
  simp only [smul_eq_mul] at hj
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hj
  rw [mul_pow, inv_pow] at hj
  have hmul := mul_le_mul_of_nonneg_left hj (pow_nonneg hcard.le k)
  have hL : (s.card : ℝ) ^ k * (((s.card : ℝ) ^ k)⁻¹ * (∑ i ∈ s, a i) ^ k) =
      (∑ i ∈ s, a i) ^ k := by
    field_simp [hcard.ne']
  have hR : (s.card : ℝ) ^ k * ((s.card : ℝ)⁻¹ * ∑ i ∈ s, a i ^ k) =
      (s.card : ℝ) ^ (k - 1) * ∑ i ∈ s, a i ^ k := by
    have hpow : (s.card : ℝ) ^ k = (s.card : ℝ) ^ (k - 1) * (s.card : ℝ) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
    rw [hpow, mul_assoc, ← mul_assoc (s.card : ℝ), mul_inv_cancel₀ hcard.ne', one_mul]
  linarith

private lemma cauchy_schwarz_weighted {ι : Type*} (s : Finset ι)
    (a b : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) :
    ∑ i ∈ s, a i * b i ≤
      Real.sqrt (∑ i ∈ s, a i ^ 2 * b i) * Real.sqrt (∑ i ∈ s, b i) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => a i * Real.sqrt (b i))
    (fun i => Real.sqrt (b i))
  have hL : ∑ i ∈ s, (a i * Real.sqrt (b i)) * Real.sqrt (b i) = ∑ i ∈ s, a i * b i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mul_assoc, Real.mul_self_sqrt (hb i hi)]
  have hR1 : ∑ i ∈ s, (a i * Real.sqrt (b i)) ^ 2 = ∑ i ∈ s, a i ^ 2 * b i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mul_pow, Real.sq_sqrt (hb i hi)]
  have hR2 : ∑ i ∈ s, (Real.sqrt (b i)) ^ 2 = ∑ i ∈ s, b i := by
    refine Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hb i hi)
  rw [hL, hR1, hR2] at hcs
  have hsum0 : 0 ≤ ∑ i ∈ s, a i * b i := Finset.sum_nonneg fun i hi => mul_nonneg (ha i hi) (hb i hi)
  have h1 : 0 ≤ ∑ i ∈ s, a i ^ 2 * b i :=
    Finset.sum_nonneg fun i hi => mul_nonneg (sq_nonneg _) (hb i hi)
  calc
    ∑ i ∈ s, a i * b i = Real.sqrt ((∑ i ∈ s, a i * b i) ^ 2) := (Real.sqrt_sq hsum0).symm
    _ ≤ Real.sqrt ((∑ i ∈ s, a i ^ 2 * b i) * (∑ i ∈ s, b i)) := Real.sqrt_le_sqrt hcs
    _ = Real.sqrt (∑ i ∈ s, a i ^ 2 * b i) * Real.sqrt (∑ i ∈ s, b i) := Real.sqrt_mul h1 _

/-! ### Section 4: Fourier representations and main proof of Ford Lemma 3.3 -/

private lemma natAbs_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)

private lemma card_filter_eq_sum_vkVecChar {ι : Type*} [Fintype ι] {k : ℕ}
    (M : ℕ) [NeZero M] (S : Finset ι) (v : ι → Fin k → ℤ)
    (hv : ∀ x ∈ S, ∀ j : Fin k, (v x j).natAbs < M) :
    ((M : ℂ) ^ k) * ((S.filter (fun x => ∀ j : Fin k, v x j = 0)).card : ℂ) =
      ∑ α : Fin k → ZMod M, ∑ x ∈ S, vkVecChar M α (v x) := by
  rw [Finset.sum_comm]
  have hterm : ∀ x ∈ S, ∑ α : Fin k → ZMod M, vkVecChar M α (v x) =
      if (∀ j : Fin k, v x j = 0) then ((M : ℂ) ^ k) else 0 :=
    fun x hx => sum_vkVecChar_eq M (v x) (hv x hx)
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Choose a modulus `M ≥ 1` strictly larger than all coordinate sums appearing
in `VKCountL`, `VKCountK`, and `VKCompleteCount`. -/
private def vkModulus (k s N Qn p q : ℕ) (Φ : Fin k → Polynomial ℤ) : ℕ :=
  let maxΦ := ∑ j : Fin k, ∑ z : Fin N, ((Φ j).eval (((z.val + 1 : ℕ) : ℤ))).natAbs
  let maxX := (p * q + 1) ^ k * (Qn + 1) ^ k * s
  2 * k * (maxΦ + 1) + 2 * (maxX + 1) + 1

private lemma vkModulus_pos (k s N Qn p q : ℕ) (Φ : Fin k → Polynomial ℤ) :
    0 < vkModulus k s N Qn p q Φ := by
  unfold vkModulus; dsimp only; omega

private lemma natAbs_eval_le_maxΦ {k N : ℕ} (Φ : Fin k → Polynomial ℤ)
    (j : Fin k) (z : Fin N) :
    ((Φ j).eval (((z.val + 1 : ℕ) : ℤ))).natAbs ≤
      ∑ j' : Fin k, ∑ z' : Fin N, ((Φ j').eval (((z'.val + 1 : ℕ) : ℤ))).natAbs := by
  refine le_trans ?_ (Finset.single_le_sum (f := fun j' : Fin k =>
      ∑ z' : Fin N, ((Φ j').eval (((z'.val + 1 : ℕ) : ℤ))).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
  exact Finset.single_le_sum (f := fun z' : Fin N =>
      ((Φ j).eval (((z'.val + 1 : ℕ) : ℤ))).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ z)

private lemma natAbs_pow_sum_le {k s Qn p q : ℕ} (j : Fin k) (x : Fin s → Fin Qn) :
    (((p * q : ℕ) : ℤ) ^ (j.val + 1) *
      ∑ i : Fin s, (((x i).val + 1 : ℕ) : ℤ) ^ (j.val + 1)).natAbs ≤
      (p * q + 1) ^ k * (Qn + 1) ^ k * s := by
  have hj : j.val + 1 ≤ k := j.isLt
  have h1 : (((p * q : ℕ) : ℤ) ^ (j.val + 1)).natAbs ≤ (p * q + 1) ^ k := by
    rw [Int.natAbs_pow, Int.natAbs_ofNat]
    calc
      (p * q) ^ (j.val + 1) ≤ (p * q + 1) ^ (j.val + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (p * q + 1) ^ k := Nat.pow_le_pow_right (by omega) hj
  have h2 : (∑ i : Fin s, (((x i).val + 1 : ℕ) : ℤ) ^ (j.val + 1)).natAbs ≤ (Qn + 1) ^ k * s := by
    calc
      (∑ i : Fin s, (((x i).val + 1 : ℕ) : ℤ) ^ (j.val + 1)).natAbs
          ≤ ∑ i : Fin s, ((((x i).val + 1 : ℕ) : ℤ) ^ (j.val + 1)).natAbs :=
            natAbs_sum_le _ _
      _ ≤ ∑ _i : Fin s, (Qn + 1) ^ k := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [Int.natAbs_pow, Int.natAbs_ofNat]
            have hxi : (x i).val + 1 ≤ Qn + 1 := by have := (x i).isLt; omega
            calc
              ((x i).val + 1) ^ (j.val + 1) ≤ (Qn + 1) ^ (j.val + 1) :=
                Nat.pow_le_pow_left hxi _
              _ ≤ (Qn + 1) ^ k := Nat.pow_le_pow_right (by omega) hj
      _ = s * (Qn + 1) ^ k := by simp
      _ = (Qn + 1) ^ k * s := mul_comm _ _
  rw [Int.natAbs_mul]
  calc
    (((p * q : ℕ) : ℤ) ^ (j.val + 1)).natAbs *
        (∑ i : Fin s, (((x i).val + 1 : ℕ) : ℤ) ^ (j.val + 1)).natAbs
        ≤ (p * q + 1) ^ k * ((Qn + 1) ^ k * s) := Nat.mul_le_mul h1 h2
    _ = (p * q + 1) ^ k * (Qn + 1) ^ k * s := by ring

private lemma natAbs_L_vec_lt {k s N Qn p q : ℕ} (Φ : Fin k → Polynomial ℤ)
    (t : ((Fin k → Fin N) × (Fin k → Fin N)) × ((Fin s → Fin Qn) × (Fin s → Fin Qn)))
    (j : Fin k) :
    ((∑ i : Fin k, ((Φ j).eval (((t.1.1 i).val + 1 : ℕ) : ℤ) -
                    (Φ j).eval (((t.1.2 i).val + 1 : ℕ) : ℤ))) +
      ((p * q : ℕ) : ℤ) ^ (j.val + 1) *
        (∑ i : Fin s, ((((t.2.1 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1) -
                       (((t.2.2 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1)))).natAbs <
      vkModulus k s N Qn p q Φ := by
  set maxΦ := ∑ j' : Fin k, ∑ z' : Fin N, ((Φ j').eval (((z'.val + 1 : ℕ) : ℤ))).natAbs
  set maxX := (p * q + 1) ^ k * (Qn + 1) ^ k * s
  have h1 : (∑ i : Fin k, ((Φ j).eval (((t.1.1 i).val + 1 : ℕ) : ℤ) -
      (Φ j).eval (((t.1.2 i).val + 1 : ℕ) : ℤ))).natAbs ≤ 2 * k * maxΦ := by
    calc
      _ ≤ ∑ i : Fin k, ((Φ j).eval (((t.1.1 i).val + 1 : ℕ) : ℤ) -
            (Φ j).eval (((t.1.2 i).val + 1 : ℕ) : ℤ)).natAbs := natAbs_sum_le _ _
      _ ≤ ∑ _i : Fin k, (maxΦ + maxΦ) := by
            refine Finset.sum_le_sum fun i _ => ?_
            calc
              _ ≤ ((Φ j).eval (((t.1.1 i).val + 1 : ℕ) : ℤ)).natAbs +
                    ((Φ j).eval (((t.1.2 i).val + 1 : ℕ) : ℤ)).natAbs := Int.natAbs_sub_le _ _
              _ ≤ maxΦ + maxΦ := Nat.add_le_add (natAbs_eval_le_maxΦ Φ j _)
                    (natAbs_eval_le_maxΦ Φ j _)
      _ = k * (maxΦ + maxΦ) := by simp
      _ = 2 * k * maxΦ := by ring
  have h2 : (((p * q : ℕ) : ℤ) ^ (j.val + 1) *
      (∑ i : Fin s, ((((t.2.1 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1) -
                     (((t.2.2 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1)))).natAbs ≤ 2 * maxX := by
    rw [Finset.sum_sub_distrib, mul_sub]
    calc
      _ ≤ (((p * q : ℕ) : ℤ) ^ (j.val + 1) *
            ∑ i : Fin s, (((t.2.1 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1)).natAbs +
          (((p * q : ℕ) : ℤ) ^ (j.val + 1) *
            ∑ i : Fin s, (((t.2.2 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1)).natAbs :=
          Int.natAbs_sub_le _ _
      _ ≤ maxX + maxX := Nat.add_le_add (natAbs_pow_sum_le j t.2.1) (natAbs_pow_sum_le j t.2.2)
      _ = 2 * maxX := by ring
  have h3 : 2 * k * maxΦ ≤ 2 * k * (maxΦ + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
  calc
    _ ≤ (∑ i : Fin k, ((Φ j).eval (((t.1.1 i).val + 1 : ℕ) : ℤ) -
          (Φ j).eval (((t.1.2 i).val + 1 : ℕ) : ℤ))).natAbs +
        (((p * q : ℕ) : ℤ) ^ (j.val + 1) *
          (∑ i : Fin s, ((((t.2.1 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1) -
                         (((t.2.2 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1)))).natAbs :=
        Int.natAbs_add_le _ _
    _ ≤ 2 * k * maxΦ + 2 * maxX := Nat.add_le_add h1 h2
    _ < vkModulus k s N Qn p q Φ := by
        change 2 * k * maxΦ + 2 * maxX < 2 * k * (maxΦ + 1) + 2 * (maxX + 1) + 1
        omega

private lemma natAbs_X_vec_lt {k s N Qn p q : ℕ} (Φ : Fin k → Polynomial ℤ)
    (xy : (Fin s → Fin Qn) × (Fin s → Fin Qn)) (j : Fin k) :
    (((p * q : ℕ) : ℤ) ^ (j.val + 1) *
      (∑ i : Fin s, ((((xy.1 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1) -
                     (((xy.2 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1)))).natAbs <
      vkModulus k s N Qn p q Φ := by
  set maxX := (p * q + 1) ^ k * (Qn + 1) ^ k * s
  have h2 : (((p * q : ℕ) : ℤ) ^ (j.val + 1) *
      (∑ i : Fin s, ((((xy.1 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1) -
                     (((xy.2 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1)))).natAbs ≤ 2 * maxX := by
    rw [Finset.sum_sub_distrib, mul_sub]
    calc
      _ ≤ (((p * q : ℕ) : ℤ) ^ (j.val + 1) *
            ∑ i : Fin s, (((xy.1 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1)).natAbs +
          (((p * q : ℕ) : ℤ) ^ (j.val + 1) *
            ∑ i : Fin s, (((xy.2 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1)).natAbs :=
          Int.natAbs_sub_le _ _
      _ ≤ maxX + maxX := Nat.add_le_add (natAbs_pow_sum_le j xy.1) (natAbs_pow_sum_le j xy.2)
      _ = 2 * maxX := by ring
  unfold vkModulus
  dsimp only
  omega

/-- Auxiliary modulus big enough for both `Φ` and any shift-difference `Υ` with
`h * p^r < N` (since each `Υ_j(z)` is a difference of two values of `Φ_j` in
`[1, N]`, so `2 * vkModulus` suffices!). -/
private def vkBigModulus (k s N Qn p q : ℕ) (Φ : Fin k → Polynomial ℤ) : ℕ :=
  2 * vkModulus k s N Qn p q Φ

private lemma vkBigModulus_pos (k s N Qn p q : ℕ) (Φ : Fin k → Polynomial ℤ) :
    0 < vkBigModulus k s N Qn p q Φ := by
  have := vkModulus_pos k s N Qn p q Φ
  unfold vkBigModulus; omega

/-- Main theorem: Ford Lemma 3.3 (`VKLemma33Statement`). -/
theorem vk_lemma33_differencing : VKLemma33Statement := by
  intro k s d r p q T Φ P Q _hds hr2 hrk hdk hq hp hT hΦ hP hQ
  have hk2 : 2 ≤ k := by omega
  have hk1 : 1 ≤ k := by omega
  have hp_pos : 0 < p := hp.pos
  have hpr_pos : 0 < p ^ r := Nat.pow_pos hp_pos
  have hpq_ne : ((p * q : ℕ) : ℤ) ≠ 0 := by
    have : 0 < p * q := Nat.mul_pos hp_pos (by omega)
    omega
  set N : ℕ := ⌊P⌋₊
  set Qn : ℕ := ⌊Q⌋₊
  set M : ℕ := vkBigModulus k s N Qn p q Φ
  have hM_def : M = 2 * vkModulus k s N Qn p q Φ := rfl
  haveI : NeZero M := ⟨(vkBigModulus_pos k s N Qn p q Φ).ne'⟩
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (vkBigModulus_pos k s N Qn p q Φ)
  have hMkpos : (0 : ℝ) < (M : ℝ) ^ k := pow_pos hMpos k
  have hNP : (N : ℝ) ≤ P := Nat.floor_le (by linarith)
  -- Exponential sums on `Fin k → ZMod M`
  let fSum : (Fin k → ZMod M) → ℂ := fun α =>
    ∑ x : Fin Qn, vkVecChar M α
      (fun j => ((p * q : ℕ) : ℤ) ^ (j.val + 1) * (((x.val + 1 : ℕ) : ℤ) ^ (j.val + 1)))
  let fPow : (Fin k → ZMod M) → ℝ := fun α => (‖fSum α‖ ^ 2) ^ s
  have hfPow_nonneg : ∀ α, 0 ≤ fPow α := fun α => pow_nonneg (sq_nonneg _) s
  -- Helper: `(fPow α : ℂ) = ∑ xy, vkVecChar M α (pq-weighted x^j - y^j)`
  have hfPow_eq : ∀ α : Fin k → ZMod M,
      (fPow α : ℂ) =
        ∑ xy : (Fin s → Fin Qn) × (Fin s → Fin Qn),
          vkVecChar M α (fun j => ((p * q : ℕ) : ℤ) ^ (j.val + 1) *
            ∑ i : Fin s, ((((xy.1 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1) -
                          (((xy.2 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1))) := by
    intro α
    have hnormSq : ((‖fSum α‖ ^ 2 : ℝ) : ℂ) = fSum α * starRingEnd ℂ (fSum α) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h1 : (fPow α : ℂ) = (fSum α) ^ s * (starRingEnd ℂ (fSum α)) ^ s := by
      simp only [fPow, Complex.ofReal_pow, hnormSq, mul_pow]
    rw [h1]
    have hpow1 : (fSum α) ^ s =
        ∑ x : Fin s → Fin Qn, ∏ i : Fin s,
          vkVecChar M α (fun j => ((p * q : ℕ) : ℤ) ^ (j.val + 1) *
            (((x i).val + 1 : ℕ) : ℤ) ^ (j.val + 1)) := by
      rw [Fintype.sum_pow]
    have hpow2 : (starRingEnd ℂ (fSum α)) ^ s =
        ∑ y : Fin s → Fin Qn, ∏ i : Fin s,
          starRingEnd ℂ (vkVecChar M α (fun j => ((p * q : ℕ) : ℤ) ^ (j.val + 1) *
            (((y i).val + 1 : ℕ) : ℤ) ^ (j.val + 1))) := by
      rw [← map_pow, hpow1, map_sum]
      refine Finset.sum_congr rfl fun y _ => map_prod _ _ _
    rw [hpow1, hpow2, Fintype.sum_mul_sum, ← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun xy _ => ?_
    rw [← Finset.prod_mul_distrib]
    have hprod_char : ∀ (g : Fin s → Fin k → ℤ),
        ∏ i : Fin s, vkVecChar M α (g i) = vkVecChar M α (fun j => ∑ i : Fin s, g i j) := by
      intro g
      simp only [vkVecChar]
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun j _ => ?_
      induction (Finset.univ : Finset (Fin s)) using Finset.cons_induction with
      | empty => simp [vkChar_zero]
      | cons a t ha ih =>
        rw [Finset.prod_cons, Finset.sum_cons, Int.cast_add, mul_add, vkChar_add, ih]
    calc
      (∏ i : Fin s,
          vkVecChar M α (fun j => ((p * q : ℕ) : ℤ) ^ (j.val + 1) *
            (((xy.1 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1)) *
          starRingEnd ℂ (vkVecChar M α (fun j => ((p * q : ℕ) : ℤ) ^ (j.val + 1) *
            (((xy.2 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1))))
          = ∏ i : Fin s, vkVecChar M α
              (fun j => ((p * q : ℕ) : ℤ) ^ (j.val + 1) *
                ((((xy.1 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1) -
                 (((xy.2 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1))) := by
              refine Finset.prod_congr rfl fun i _ => ?_
              rw [← vkVecChar_sub]
              congr 1; funext j; simp only [Pi.sub_apply]; ring
      _ = vkVecChar M α (fun j => ∑ i : Fin s, ((p * q : ℕ) : ℤ) ^ (j.val + 1) *
            ((((xy.1 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1) -
             (((xy.2 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1))) := hprod_char _
      _ = _ := by
            congr 1; funext j; rw [← Finset.mul_sum]
  -- Fourier identity for `J = VKCompleteCount s k Qn`
  have hJ_fourier : (M : ℝ) ^ k * (VKCompleteCount s k Qn : ℝ) = ∑ α : Fin k → ZMod M, fPow α := by
    have hC : ((M : ℂ) ^ k) * (VKCompleteCount s k Qn : ℂ) =
        ∑ α : Fin k → ZMod M, (fPow α : ℂ) := by
      have hcard : VKCompleteCount s k Qn =
          (Finset.univ.filter (fun xy : (Fin s → Fin Qn) × (Fin s → Fin Qn) =>
            ∀ j : Fin k, ((p * q : ℕ) : ℤ) ^ (j.val + 1) *
              (∑ i : Fin s, ((((xy.1 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1) -
                             (((xy.2 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1))) = 0)).card := by
        unfold VKCompleteCount
        rw [Fintype.card_subtype]
        congr 1; ext xy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h j
          have hj := h j
          have hsub : ∑ i : Fin s, ((((xy.1 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1) -
              (((xy.2 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1)) = 0 := by
            rw [Finset.sum_sub_distrib, sub_eq_zero]
            exact_mod_cast hj
          rw [hsub, mul_zero]
        · intro h j
          have hj := h j
          have hpow_ne : ((p * q : ℕ) : ℤ) ^ (j.val + 1) ≠ 0 := pow_ne_zero _ hpq_ne
          have hsub := (mul_eq_zero.mp hj).resolve_left hpow_ne
          rw [Finset.sum_sub_distrib, sub_eq_zero] at hsub
          exact_mod_cast hsub
      rw [hcard]
      rw [card_filter_eq_sum_vkVecChar M Finset.univ _ (fun xy _ j => by
        have hlt := natAbs_X_vec_lt (N := N) (p := p) (q := q) Φ xy j
        exact lt_of_lt_of_le hlt (by rw [hM_def]; omega))]
      refine Finset.sum_congr rfl fun α _ => (hfPow_eq α).symm
    exact_mod_cast hC
  -- Now define `I_sum α` for `L_s`
  let ISum : (Fin k → ZMod M) → ℝ := fun α =>
    ∑ c : Fin (p ^ r),
      ‖∑ z ∈ Finset.univ.filter (fun z : Fin N => (z.val + 1) % (p ^ r) = c.val),
          vkVecChar M α (fun j => (Φ j).eval (((z.val + 1 : ℕ) : ℤ)))‖ ^ 2
  have hISum_nonneg : ∀ α, 0 ≤ ISum α := fun α => Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- Pair set `P_cong` of `(z, w) : Fin N × Fin N` with `z.val + 1 ≡ w.val + 1 [MOD p^r]`
  let Pcong : Finset (Fin N × Fin N) :=
    Finset.univ.filter (fun zw => (zw.1.val + 1) ≡ (zw.2.val + 1) [MOD p ^ r])
  have hISum_eq : ∀ α : Fin k → ZMod M,
      (ISum α : ℂ) = ∑ zw ∈ Pcong,
        vkVecChar M α (fun j => (Φ j).eval (((zw.1.val + 1 : ℕ) : ℤ)) -
                                (Φ j).eval (((zw.2.val + 1 : ℕ) : ℤ))) := by
    intro α
    simp only [ISum, Complex.ofReal_sum]
    have hcls : ∀ c : Fin (p ^ r),
        ((‖∑ z ∈ Finset.univ.filter (fun z : Fin N => (z.val + 1) % (p ^ r) = c.val),
            vkVecChar M α (fun j => (Φ j).eval (((z.val + 1 : ℕ) : ℤ)))‖ ^ 2 : ℝ) : ℂ) =
          ∑ zw ∈ Pcong.filter (fun zw => (zw.1.val + 1) % (p ^ r) = c.val),
            vkVecChar M α (fun j => (Φ j).eval (((zw.1.val + 1 : ℕ) : ℤ)) -
                                    (Φ j).eval (((zw.2.val + 1 : ℕ) : ℤ))) := by
      intro c
      set S := Finset.univ.filter (fun z : Fin N => (z.val + 1) % (p ^ r) = c.val)
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
      rw [← Finset.sum_product']
      have hset : S ×ˢ S = Pcong.filter (fun zw => (zw.1.val + 1) % (p ^ r) = c.val) := by
        ext ⟨z, w⟩
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, S, Pcong,
          Nat.ModEq]
        constructor
        · rintro ⟨hz, hw⟩; exact ⟨hz.trans hw.symm, hz⟩
        · rintro ⟨hzw, hz⟩; exact ⟨hz, hzw.symm.trans hz⟩
      rw [hset]
      refine Finset.sum_congr rfl fun zw _ => ?_
      rw [← vkVecChar_sub]
      rfl
    simp_rw [hcls]
    rw [← Finset.sum_biUnion]
    · congr 1
      ext ⟨z, w⟩
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      constructor
      · rintro ⟨_, hzw, _⟩; exact hzw
      · intro hzw
        exact ⟨⟨(z.val + 1) % (p ^ r), Nat.mod_lt _ hpr_pos⟩, hzw, rfl⟩
    · intro c1 _ c2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro zw h1 h2
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2
      exact hne (Fin.ext (h1'.symm.trans h2'))
  -- Fourier identity for `L = VKCountL k s P Q Φ p q r`
  have hL_fourier : (M : ℝ) ^ k * (VKCountL k s P Q Φ p q r : ℝ) =
      ∑ α : Fin k → ZMod M, ISum α ^ k * fPow α := by
    have hC : ((M : ℂ) ^ k) * (VKCountL k s P Q Φ p q r : ℂ) =
        ∑ α : Fin k → ZMod M, ((ISum α : ℂ) ^ k) * (fPow α : ℂ) := by
      let S_L : Finset (((Fin k → Fin N) × (Fin k → Fin N)) × ((Fin s → Fin Qn) × (Fin s → Fin Qn))) :=
        Finset.univ.filter (fun t => ∀ i : Fin k, (t.1.1 i).val + 1 ≡ (t.1.2 i).val + 1 [MOD p ^ r])
      have hcard : VKCountL k s P Q Φ p q r =
          (S_L.filter (fun t => ∀ j : Fin k,
            (∑ i : Fin k, ((Φ j).eval (((t.1.1 i).val + 1 : ℕ) : ℤ) -
                           (Φ j).eval (((t.1.2 i).val + 1 : ℕ) : ℤ))) +
            ((p * q : ℕ) : ℤ) ^ (j.val + 1) *
              (∑ i : Fin s, ((((t.2.1 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1) -
                             (((t.2.2 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1))) = 0)).card := by
        unfold VKCountL VKCountLCond
        rw [Fintype.card_subtype]
        congr 1; ext t
        simp [S_L, Finset.mem_filter]
      rw [hcard]
      rw [card_filter_eq_sum_vkVecChar M S_L _ (fun t _ j => by
        have hlt := natAbs_L_vec_lt (p := p) (q := q) Φ t j
        exact lt_of_lt_of_le hlt (by rw [hM_def]; omega))]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [hISum_eq α, hfPow_eq α]
      -- Expand `(∑ zw ∈ Pcong, ...)^k * (∑ xy, ...)`
      let eP : ((Fin k → Fin N) × (Fin k → Fin N)) ≃ (Fin k → Fin N × Fin N) :=
        { toFun := fun zw i => (zw.1 i, zw.2 i)
          invFun := fun f => (fun i => (f i).1, fun i => (f i).2)
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun _ => rfl }
      have hpowI : (∑ zw ∈ Pcong,
          vkVecChar M α (fun j => (Φ j).eval (((zw.1.val + 1 : ℕ) : ℤ)) -
                                  (Φ j).eval (((zw.2.val + 1 : ℕ) : ℤ)))) ^ k =
          ∑ zw ∈ Finset.univ.filter (fun zw : (Fin k → Fin N) × (Fin k → Fin N) =>
              ∀ i : Fin k, (zw.1 i).val + 1 ≡ (zw.2 i).val + 1 [MOD p ^ r]),
            vkVecChar M α (fun j => ∑ i : Fin k,
              ((Φ j).eval (((zw.1 i).val + 1 : ℕ) : ℤ) -
               (Φ j).eval (((zw.2 i).val + 1 : ℕ) : ℤ))) := by
        rw [Finset.sum_pow']
        refine Finset.sum_bij (fun f _ => eP.symm f) ?_ ?_ ?_ ?_
        · intro f hf
          simp only [Fintype.mem_piFinset, Pcong, Finset.mem_filter, Finset.mem_univ,
            true_and] at hf ⊢
          exact hf
        · intro f1 _ f2 _ h
          exact eP.symm.injective h
        · intro zw hzw
          refine ⟨eP zw, ?_, eP.left_inv zw⟩
          simp only [Fintype.mem_piFinset, Pcong, Finset.mem_filter, Finset.mem_univ,
            true_and] at hzw ⊢
          exact hzw
        · intro f _
          simp only [eP, Equiv.coe_fn_symm_mk, vkVecChar]
          rw [Finset.prod_comm]
          refine Finset.prod_congr rfl fun j _ => ?_
          induction (Finset.univ : Finset (Fin k)) using Finset.cons_induction with
          | empty => simp [vkChar_zero]
          | cons a t ha ih =>
            rw [Finset.prod_cons, Finset.sum_cons, Int.cast_add, mul_add, vkChar_add, ih]
      rw [hpowI, Finset.sum_mul_sum, ← Finset.sum_product']
      have hprod_eq : (Finset.univ.filter (fun zw : (Fin k → Fin N) × (Fin k → Fin N) =>
            ∀ i : Fin k, (zw.1 i).val + 1 ≡ (zw.2 i).val + 1 [MOD p ^ r])) ×ˢ
            (Finset.univ : Finset ((Fin s → Fin Qn) × (Fin s → Fin Qn))) = S_L := by
        ext ⟨zw, xy⟩
        simp [S_L]
      rw [hprod_eq]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← vkVecChar_add]
      rfl
    exact_mod_cast hC
  -- Split solutions of `VKCountL` into `U_0` (`∃ i, z i = w i`) and `U_1` (`∀ i, z i ≠ w i`)
  let SolL := Finset.univ.filter (fun t : ((Fin k → Fin N) × (Fin k → Fin N)) ×
      ((Fin s → Fin Qn) × (Fin s → Fin Qn)) => VKCountLCond k s N Qn Φ p q r t)
  let U0set := SolL.filter (fun t => ∃ i : Fin k, t.1.1 i = t.1.2 i)
  let U1set := SolL.filter (fun t => ∀ i : Fin k, t.1.1 i ≠ t.1.2 i)
  have hL_eq_card : VKCountL k s P Q Φ p q r = SolL.card := by
    unfold VKCountL
    rw [Fintype.card_subtype]
  have hL_split : VKCountL k s P Q Φ p q r = U0set.card + U1set.card := by
    rw [hL_eq_card, ← Finset.card_union_of_disjoint]
    · congr 1; ext t
      simp only [U0set, U1set, Finset.mem_union, Finset.mem_filter]
      by_cases h : ∃ i : Fin k, t.1.1 i = t.1.2 i
      · simp [h]
      · have h' : ∀ i : Fin k, t.1.1 i ≠ t.1.2 i := by push_neg at h; exact h
        simp [h, h']
    · rw [Finset.disjoint_left]
      intro t h0 h1
      rcases (Finset.mem_filter.mp h0).2 with ⟨i, hi⟩
      exact (Finset.mem_filter.mp h1).2 i hi
  -- Case split on `U0set.card ≥ U1set.card` vs `U1set.card > U0set.card`
  by_cases hcase : U1set.card ≤ U0set.card
  · -- Case 1: `U_0 ≥ U_1`
    -- Witness `Υ` with shift `c = 1` (gives `T' = T`, always valid!)
    have hΥ1 : VKPolyType k (d + 1) T (vkShiftDiffPoly k d Φ 1) := by
      simpa using vkShiftDiffPoly_type hT (by omega : (1 : ℤ) ≤ 1) hΦ
    refine ⟨T, vkShiftDiffPoly k d Φ 1, hT, le_refl T, ?_, hΥ1, ?_⟩
    · have hTpos : (0 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ T)
      nlinarith
    -- It suffices to prove `L ≤ (2 * P) ^ k * ((k : ℝ) ^ k * J)`
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left _ _) (pow_nonneg (by linarith) k))
    -- Bound `U0set.card` by union over `i₀ : Fin k`
    have hU0_union : U0set.card ≤ ∑ i₀ : Fin k,
        (SolL.filter (fun t => t.1.1 i₀ = t.1.2 i₀)).card := by
      have hsub : U0set ⊆ Finset.univ.biUnion (fun i₀ : Fin k =>
          SolL.filter (fun t => t.1.1 i₀ = t.1.2 i₀)) := by
        intro t ht
        rcases Finset.mem_filter.mp ht with ⟨htL, ⟨i₀, hi₀⟩⟩
        exact Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ _, Finset.mem_filter.mpr ⟨htL, hi₀⟩⟩
      exact le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    -- For each fixed `i₀`, Fourier identity gives `M^k * card = N * ∑ α, I_sum α ^ (k - 1) * fPow α`
    have hU0_i0 : ∀ i₀ : Fin k,
        (M : ℝ) ^ k * ((SolL.filter (fun t => t.1.1 i₀ = t.1.2 i₀)).card : ℝ) =
          (N : ℝ) * ∑ α : Fin k → ZMod M, ISum α ^ (k - 1) * fPow α := by
      intro i₀
      have hC : ((M : ℂ) ^ k) * ((SolL.filter (fun t => t.1.1 i₀ = t.1.2 i₀)).card : ℂ) =
          (N : ℂ) * ∑ α : Fin k → ZMod M, ((ISum α : ℂ) ^ (k - 1)) * (fPow α : ℂ) := by
        let S_i0 : Finset (((Fin k → Fin N) × (Fin k → Fin N)) ×
            ((Fin s → Fin Qn) × (Fin s → Fin Qn))) :=
          Finset.univ.filter (fun t =>
            t.1.1 i₀ = t.1.2 i₀ ∧
            ∀ i : Fin k, (t.1.1 i).val + 1 ≡ (t.1.2 i).val + 1 [MOD p ^ r])
        have hflt : SolL.filter (fun t => t.1.1 i₀ = t.1.2 i₀) =
            S_i0.filter (fun t => ∀ j : Fin k,
              (∑ i : Fin k, ((Φ j).eval (((t.1.1 i).val + 1 : ℕ) : ℤ) -
                             (Φ j).eval (((t.1.2 i).val + 1 : ℕ) : ℤ))) +
              ((p * q : ℕ) : ℤ) ^ (j.val + 1) *
                (∑ i : Fin s, ((((t.2.1 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1) -
                               (((t.2.2 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1))) = 0) := by
          ext t
          simp only [SolL, S_i0, VKCountLCond, Finset.mem_filter, Finset.mem_univ, true_and]
          tauto
        rw [hflt]
        rw [card_filter_eq_sum_vkVecChar M S_i0 _ (fun t _ j => by
          have hlt := natAbs_L_vec_lt (p := p) (q := q) Φ t j
          exact lt_of_lt_of_le hlt (by rw [hM_def]; omega))]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [hISum_eq α, hfPow_eq α]
        -- Bijection between `S_i0`'s first factor and `Fin N × (Fin K'.card → Pcong)`
        let K' := (Finset.univ : Finset (Fin k)).erase i₀
        have hK'_card : K'.card = k - 1 := by
          simp [K']
        have hpowI : (N : ℂ) * (∑ zw ∈ Pcong,
            vkVecChar M α (fun j => (Φ j).eval (((zw.1.val + 1 : ℕ) : ℤ)) -
                                    (Φ j).eval (((zw.2.val + 1 : ℕ) : ℤ)))) ^ (k - 1) =
            ∑ zw ∈ Finset.univ.filter (fun zw : (Fin k → Fin N) × (Fin k → Fin N) =>
                zw.1 i₀ = zw.2 i₀ ∧
                ∀ i : Fin k, (zw.1 i).val + 1 ≡ (zw.2 i).val + 1 [MOD p ^ r]),
              vkVecChar M α (fun j => ∑ i : Fin k,
                ((Φ j).eval (((zw.1 i).val + 1 : ℕ) : ℤ) -
                 (Φ j).eval (((zw.2 i).val + 1 : ℕ) : ℤ))) := by
          have hcardN : (N : ℂ) = ∑ _z0 : Fin N, (1 : ℂ) := by simp
          rw [← hK'_card, Finset.sum_pow', hcardN, Finset.sum_mul]
          simp only [one_mul]
          rw [← Finset.sum_product']
          -- Map `(z0, f : Fin K'.card → Fin N × Fin N)` to `(z, w)`
          let eK : Fin K'.card ≃ { x : Fin k // x ∈ K' } := K'.equivFin.symm
          let toZW : Fin N × (Fin K'.card → Fin N × Fin N) → (Fin k → Fin N) × (Fin k → Fin N) :=
            fun p0 =>
              (fun i => if h : i ∈ K' then (p0.2 (eK.symm ⟨i, h⟩)).1 else p0.1,
               fun i => if h : i ∈ K' then (p0.2 (eK.symm ⟨i, h⟩)).2 else p0.1)
          refine Finset.sum_bij (fun p0 _ => toZW p0) ?_ ?_ ?_ ?_
          · intro ⟨z0, f⟩ hp0
            simp only [Finset.mem_product, Finset.mem_univ, Fintype.mem_piFinset, true_and,
              Pcong, Finset.mem_filter] at hp0 ⊢
            refine ⟨?_, ?_⟩
            · have hni : i₀ ∉ K' := Finset.not_mem_erase i₀ _
              simp [toZW, hni]
            · intro i
              by_cases hi : i ∈ K'
              · simpa [toZW, hi] using hp0 (eK.symm ⟨i, hi⟩)
              · simp only [toZW, hi, ↓reduceDIte]; rfl
          · intro ⟨z1, f1⟩ _ ⟨z2, f2⟩ _ h
            have hz : z1 = z2 := by
              have h1 := congrFun (congrArg Prod.fst h) i₀
              have hni : i₀ ∉ K' := Finset.not_mem_erase i₀ _
              simpa [toZW, hni] using h1
            have hf : f1 = f2 := by
              funext m
              have h1 := congrFun (congrArg Prod.fst h) (eK m).1
              have h2 := congrFun (congrArg Prod.snd h) (eK m).1
              have hm : (eK m).1 ∈ K' := (eK m).2
              simp only [toZW, hm, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply] at h1 h2
              exact Prod.ext h1 h2
            exact Prod.ext hz hf
          · intro zw hzw
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hzw
            refine ⟨(zw.1 i₀, fun m => (zw.1 (eK m).1, zw.2 (eK m).1)), ?_, ?_⟩
            · simp only [Finset.mem_product, Finset.mem_univ, Fintype.mem_piFinset, true_and,
                Pcong, Finset.mem_filter]
              intro m; exact hzw.2 (eK m).1
            · apply Prod.ext <;> funext i
              · by_cases hi : i ∈ K'
                · simp only [toZW, hi, ↓reduceDIte, Equiv.apply_symm_apply]
                · have : i = i₀ := by
                    simp only [K', Finset.mem_erase, Finset.mem_univ, and_true, not_not] at hi
                    exact hi
                  subst this; simp [toZW, hi]
              · by_cases hi : i ∈ K'
                · simp only [toZW, hi, ↓reduceDIte, Equiv.apply_symm_apply]
                · have : i = i₀ := by
                    simp only [K', Finset.mem_erase, Finset.mem_univ, and_true, not_not] at hi
                    exact hi
                  subst this; simp [toZW, hi, hzw.1]
          · intro ⟨z0, f⟩ _
            simp only [vkVecChar]
            rw [Finset.prod_comm]
            refine Finset.prod_congr rfl fun j _ => ?_
            have hsum_eq : ∑ i : Fin k,
                ((Φ j).eval ((((toZW (z0, f)).1 i).val + 1 : ℕ) : ℤ) -
                 (Φ j).eval ((((toZW (z0, f)).2 i).val + 1 : ℕ) : ℤ)) =
                ∑ m : Fin K'.card, ((Φ j).eval (((f m).1.val + 1 : ℕ) : ℤ) -
                                    (Φ j).eval (((f m).2.val + 1 : ℕ) : ℤ)) := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
              have hni : i₀ ∉ K' := Finset.not_mem_erase i₀ _
              have h0 : (Φ j).eval ((((toZW (z0, f)).1 i₀).val + 1 : ℕ) : ℤ) -
                  (Φ j).eval ((((toZW (z0, f)).2 i₀).val + 1 : ℕ) : ℤ) = 0 := by
                simp [toZW, hni]
              rw [h0, zero_add]
              change ∑ i ∈ K', _ = _
              rw [← Finset.sum_attach K']
              change ∑ x : { x : Fin k // x ∈ K' }, _ = _
              rw [← Equiv.sum_comp eK]
              refine Finset.sum_congr rfl fun m _ => ?_
              have hm : (eK m).1 ∈ K' := (eK m).2
              simp only [toZW, hm, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
            rw [hsum_eq]
            induction (Finset.univ : Finset (Fin K'.card)) using Finset.cons_induction with
            | empty => simp [vkChar_zero]
            | cons a t ha ih =>
              rw [Finset.prod_cons, Finset.sum_cons, Int.cast_add, mul_add, vkChar_add, ih]
        rw [← mul_assoc, hpowI, Finset.sum_mul_sum, ← Finset.sum_product']
        have hprod_eq : (Finset.univ.filter (fun zw : (Fin k → Fin N) × (Fin k → Fin N) =>
              zw.1 i₀ = zw.2 i₀ ∧
              ∀ i : Fin k, (zw.1 i).val + 1 ≡ (zw.2 i).val + 1 [MOD p ^ r])) ×ˢ
              (Finset.univ : Finset ((Fin s → Fin Qn) × (Fin s → Fin Qn))) = S_i0 := by
          ext ⟨zw, xy⟩; simp [S_i0]
        rw [hprod_eq]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← vkVecChar_add]; rfl
      exact_mod_cast hC
    -- Combine: `M^k * L ≤ 2 * k * N * ∑ α, I_sum α ^ (k - 1) * fPow α`
    have hL_le_2U0 : (VKCountL k s P Q Φ p q r : ℝ) ≤ 2 * (U0set.card : ℝ) := by
      exact_mod_cast (by omega : VKCountL k s P Q Φ p q r ≤ 2 * U0set.card)
    have hMkL_le : (M : ℝ) ^ k * (VKCountL k s P Q Φ p q r : ℝ) ≤
        2 * (k : ℝ) * (N : ℝ) * ∑ α : Fin k → ZMod M, ISum α ^ (k - 1) * fPow α := by
      have hU0_R : (M : ℝ) ^ k * (U0set.card : ℝ) ≤
          (k : ℝ) * (N : ℝ) * ∑ α : Fin k → ZMod M, ISum α ^ (k - 1) * fPow α := by
        calc
          (M : ℝ) ^ k * (U0set.card : ℝ)
              ≤ (M : ℝ) ^ k * ∑ i₀ : Fin k, ((SolL.filter (fun t => t.1.1 i₀ = t.1.2 i₀)).card : ℝ) := by
                refine mul_le_mul_of_nonneg_left ?_ hMkpos.le
                exact_mod_cast hU0_union
          _ = ∑ i₀ : Fin k, (M : ℝ) ^ k * ((SolL.filter (fun t => t.1.1 i₀ = t.1.2 i₀)).card : ℝ) := by
                rw [Finset.mul_sum]
          _ = ∑ _i₀ : Fin k, (N : ℝ) * ∑ α : Fin k → ZMod M, ISum α ^ (k - 1) * fPow α := by
                refine Finset.sum_congr rfl fun i₀ _ => hU0_i0 i₀
          _ = (k : ℝ) * ((N : ℝ) * ∑ α : Fin k → ZMod M, ISum α ^ (k - 1) * fPow α) := by
                simp
          _ = (k : ℝ) * (N : ℝ) * ∑ α : Fin k → ZMod M, ISum α ^ (k - 1) * fPow α := by ring
      calc
        (M : ℝ) ^ k * (VKCountL k s P Q Φ p q r : ℝ)
            ≤ (M : ℝ) ^ k * (2 * (U0set.card : ℝ)) := mul_le_mul_of_nonneg_left hL_le_2U0 hMkpos.le
        _ = 2 * ((M : ℝ) ^ k * (U0set.card : ℝ)) := by ring
        _ ≤ 2 * ((k : ℝ) * (N : ℝ) * ∑ α : Fin k → ZMod M, ISum α ^ (k - 1) * fPow α) :=
            mul_le_mul_of_nonneg_left hU0_R (by norm_num)
        _ = 2 * (k : ℝ) * (N : ℝ) * ∑ α : Fin k → ZMod M, ISum α ^ (k - 1) * fPow α := by ring
    -- Apply Hölder (`holder_pow_k`)
    have hHolder := holder_pow_k Finset.univ k hk2 ISum fPow
      (fun α _ => hISum_nonneg α) (fun α _ => hfPow_nonneg α)
    rw [← hL_fourier, ← hJ_fourier] at hHolder
    set Lr : ℝ := (VKCountL k s P Q Φ p q r : ℝ)
    set Jr : ℝ := (VKCompleteCount s k Qn : ℝ)
    by_cases hL0 : Lr = 0
    · rw [hL0]; positivity
    have hLpos : 0 < Lr := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hL0)
    have hpow_le : ((M : ℝ) ^ k * Lr) ^ k ≤
        (2 * (k : ℝ) * (N : ℝ)) ^ k * (((M : ℝ) ^ k * Lr) ^ (k - 1) * ((M : ℝ) ^ k * Jr)) := by
      calc
        ((M : ℝ) ^ k * Lr) ^ k
            ≤ (2 * (k : ℝ) * (N : ℝ) * ∑ α : Fin k → ZMod M, ISum α ^ (k - 1) * fPow α) ^ k :=
              pow_le_pow_left₀ (mul_nonneg hMkpos.le hLpos.le) hMkL_le k
        _ = (2 * (k : ℝ) * (N : ℝ)) ^ k * (∑ α : Fin k → ZMod M, ISum α ^ (k - 1) * fPow α) ^ k :=
              mul_pow _ _ _
        _ ≤ (2 * (k : ℝ) * (N : ℝ)) ^ k * (((M : ℝ) ^ k * Lr) ^ (k - 1) * ((M : ℝ) ^ k * Jr)) :=
              mul_le_mul_of_nonneg_left hHolder (pow_nonneg (by positivity) k)
    have hcancel : (M : ℝ) ^ k * Lr ≤ (2 * (k : ℝ) * (N : ℝ)) ^ k * ((M : ℝ) ^ k * Jr) := by
      have hfac_pos : 0 < ((M : ℝ) ^ k * Lr) ^ (k - 1) := pow_pos (mul_pos hMkpos hLpos) _
      have hrewrite : ∀ x : ℝ, x ^ k = x ^ (k - 1) * x := fun x => by
        conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ]
      rw [hrewrite ((M : ℝ) ^ k * Lr)] at hpow_le
      have hpow_le' : ((M : ℝ) ^ k * Lr) ^ (k - 1) * ((M : ℝ) ^ k * Lr) ≤
          ((M : ℝ) ^ k * Lr) ^ (k - 1) * ((2 * (k : ℝ) * (N : ℝ)) ^ k * ((M : ℝ) ^ k * Jr)) := by
        linarith
      exact le_of_mul_le_mul_left hpow_le' hfac_pos
    have hL_bound : Lr ≤ (2 * (k : ℝ) * (N : ℝ)) ^ k * Jr := by
      have : (M : ℝ) ^ k * Lr ≤ (M : ℝ) ^ k * ((2 * (k : ℝ) * (N : ℝ)) ^ k * Jr) := by linarith
      exact le_of_mul_le_mul_left this hMkpos
    calc
      Lr ≤ (2 * (k : ℝ) * (N : ℝ)) ^ k * Jr := hL_bound
      _ ≤ (2 * (k : ℝ) * P) ^ k * Jr := by
            refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ k) (Nat.cast_nonneg _)
            nlinarith
      _ = (2 * P) ^ k * ((k : ℝ) ^ k * Jr) := by
            have : 2 * (k : ℝ) * P = (2 * P) * (k : ℝ) := by ring
            rw [this, mul_pow]; ring
  · -- Case 2: `U_1 > U_0`
    push_neg at hcase
    have hU1_pos : 0 < U1set.card := lt_of_le_of_lt (Nat.zero_le _) hcase
    set H : ℕ := N / (p ^ r)
    have hH_pos : 0 < H := by
      obtain ⟨t, ht⟩ := Finset.card_pos.mp hU1_pos
      rcases Finset.mem_filter.mp ht with ⟨htL, hne⟩
      have hcong := ((Finset.mem_filter.mp htL).2).1 ⟨0, by omega⟩
      have hne0 := hne ⟨0, by omega⟩
      set a := (t.1.1 ⟨0, by omega⟩).val
      set b := (t.1.2 ⟨0, by omega⟩).val
      have ha : a < N := (t.1.1 ⟨0, by omega⟩).isLt
      have hb : b < N := (t.1.2 ⟨0, by omega⟩).isLt
      have hab : a ≠ b := fun h => hne0 (Fin.ext h)
      have hdvd : p ^ r ∣ (max a b - min a b) := by
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · rw [max_eq_right hlt.le, min_eq_left hlt.le]
          have h1 : (b + 1) - (a + 1) = b - a := by omega
          rw [← h1]
          exact (Nat.modEq_iff_dvd' (by omega)).mp hcong
        · rw [max_eq_left hgt.le, min_eq_right hgt.le]
          have h1 : (a + 1) - (b + 1) = a - b := by omega
          rw [← h1]
          exact (Nat.modEq_iff_dvd' (by omega)).mp hcong.symm
      have hdiff_pos : 0 < max a b - min a b := by omega
      have hle_diff : p ^ r ≤ max a b - min a b := Nat.le_of_dvd hdiff_pos hdvd
      have hpr_le_N : p ^ r ≤ N := by omega
      exact Nat.div_pos hpr_le_N hpr_pos
    -- Define `gStar α h` for `h ∈ Icc 1 H`
    let gStar : (Fin k → ZMod M) → ℕ → ℂ := fun α h =>
      ∑ z ∈ Finset.univ.filter (fun z : Fin N => z.val + h * p ^ r < N),
        vkVecChar M α (fun j => (Φ j).eval (((z.val + 1 + h * p ^ r : ℕ) : ℤ)) -
                                (Φ j).eval (((z.val + 1 : ℕ) : ℤ)))
    let DSum : (Fin k → ZMod M) → ℂ := fun α =>
      ∑ h ∈ Finset.Icc 1 H, (gStar α h + gStar (-α) h)
    -- Off-diagonal congruence pairs `Poff`
    let Poff : Finset (Fin N × Fin N) :=
      Pcong.filter (fun zw => zw.1 ≠ zw.2)
    have hDSum_eq : ∀ α : Fin k → ZMod M,
        DSum α = ∑ zw ∈ Poff,
          vkVecChar M α (fun j => (Φ j).eval (((zw.1.val + 1 : ℕ) : ℤ)) -
                                  (Φ j).eval (((zw.2.val + 1 : ℕ) : ℤ))) := by
      intro α
      -- Split `Poff` into `z > w` (gives `gStar α h`) and `z < w` (gives `gStar (-α) h`)
      let Pgt := Poff.filter (fun zw => zw.2.val < zw.1.val)
      let Plt := Poff.filter (fun zw => zw.1.val < zw.2.val)
      have hPoff_union : Poff = Pgt ∪ Plt := by
        ext ⟨z, w⟩
        simp only [Pgt, Plt, Finset.mem_union, Finset.mem_filter, Poff]
        constructor
        · intro ⟨h1, h2⟩
          rcases lt_or_gt_of_ne (fun h => h2 (Fin.ext h)) with hlt | hgt
          · exact Or.inr ⟨⟨h1, h2⟩, hlt⟩
          · exact Or.inl ⟨⟨h1, h2⟩, hgt⟩
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      have hPoff_disj : Disjoint Pgt Plt := by
        rw [Finset.disjoint_left]
        intro zw h1 h2
        have a1 := (Finset.mem_filter.mp h1).2
        have a2 := (Finset.mem_filter.mp h2).2
        omega
      rw [hPoff_union, Finset.sum_union hPoff_disj]
      simp only [DSum, Finset.sum_add_distrib]
      congr 1
      · -- `∑ h ∈ Icc 1 H, gStar α h = ∑ zw ∈ Pgt, ...`
        rw [Finset.sum_sigma']
        refine Finset.sum_bij
          (fun hz hhz => (⟨hz.2.val + hz.1 * p ^ r,
              (Finset.mem_filter.mp (Finset.mem_sigma.mp hhz).2).2⟩, hz.2))
          ?_ ?_ ?_ ?_
        · intro ⟨h, z⟩ hhz
          rcases Finset.mem_sigma.mp hhz with ⟨hh, hz⟩
          have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
          simp only [Pgt, Poff, Pcong, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · change (z.val + h * p ^ r + 1) ≡ (z.val + 1) [MOD p ^ r]
            have : z.val + h * p ^ r + 1 = (z.val + 1) + h * p ^ r := by ring
            rw [this, Nat.ModEq, Nat.add_mul_mod_self_right]
          · intro heq
            have : z.val + h * p ^ r = z.val := congrArg Fin.val heq
            have : 0 < h * p ^ r := Nat.mul_pos (by omega) hpr_pos
            omega
          · have : 0 < h * p ^ r := Nat.mul_pos (by omega) hpr_pos
            omega
        · intro ⟨h1, z1⟩ _ ⟨h2, z2⟩ _ heq
          have hz : z1 = z2 := congrArg Prod.snd heq
          subst hz
          have hv : z1.val + h1 * p ^ r = z1.val + h2 * p ^ r :=
            congrArg (fun x => x.1.val) heq
          have hh : h1 = h2 := Nat.eq_of_mul_eq_mul_right hpr_pos (by omega)
          subst hh; rfl
        · intro ⟨z, w⟩ hzw
          simp only [Pgt, Poff, Pcong, Finset.mem_filter, Finset.mem_univ, true_and] at hzw
          rcases hzw with ⟨⟨hmod, _⟩, hlt⟩
          have hdvd : p ^ r ∣ z.val - w.val := by
            have h1 : (z.val + 1) - (w.val + 1) = z.val - w.val := by omega
            rw [← h1]
            exact (Nat.modEq_iff_dvd' (by omega)).mp hmod.symm
          set h := (z.val - w.val) / p ^ r
          have hmul : h * p ^ r = z.val - w.val := by
            rw [mul_comm]; exact Nat.mul_div_cancel' hdvd
          have hh1 : 1 ≤ h := by
            apply Nat.pos_of_ne_zero
            intro h0
            rw [h0, zero_mul] at hmul
            have : w.val < z.val := hlt
            omega
          have hhH : h ≤ H := by
            apply (Nat.le_div_iff_mul_le hpr_pos).mpr
            rw [hmul]; have := z.isLt; omega
          have hwlt : w.val + h * p ^ r < N := by
            have hlt' : w.val < z.val := hlt
            have hzlt' : z.val < N := z.isLt
            rw [hmul]; omega
          refine ⟨⟨h, w⟩, ?_, ?_⟩
          · exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hh1, hhH⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwlt⟩⟩
          · apply Prod.ext
            · apply Fin.ext; dsimp only; rw [hmul]; omega
            · rfl
        · intro ⟨h, z⟩ _
          congr 1; funext j
          dsimp only
          have : z.val + h * p ^ r + 1 = z.val + 1 + h * p ^ r := by ring
          rw [this]
      · -- `∑ h ∈ Icc 1 H, gStar (-α) h = ∑ zw ∈ Plt, ...`
        rw [Finset.sum_sigma']
        refine Finset.sum_bij
          (fun hz hhz => (hz.2, ⟨hz.2.val + hz.1 * p ^ r,
              (Finset.mem_filter.mp (Finset.mem_sigma.mp hhz).2).2⟩))
          ?_ ?_ ?_ ?_
        · intro ⟨h, z⟩ hhz
          rcases Finset.mem_sigma.mp hhz with ⟨hh, hz⟩
          have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
          simp only [Plt, Poff, Pcong, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · change (z.val + 1) ≡ (z.val + h * p ^ r + 1) [MOD p ^ r]
            have : z.val + h * p ^ r + 1 = (z.val + 1) + h * p ^ r := by ring
            rw [this, Nat.ModEq, Nat.add_mul_mod_self_right]
          · intro heq
            have : z.val = z.val + h * p ^ r := congrArg Fin.val heq
            have : 0 < h * p ^ r := Nat.mul_pos (by omega) hpr_pos
            omega
          · have : 0 < h * p ^ r := Nat.mul_pos (by omega) hpr_pos
            omega
        · intro ⟨h1, z1⟩ _ ⟨h2, z2⟩ _ heq
          have hz : z1 = z2 := congrArg Prod.fst heq
          subst hz
          have hv : z1.val + h1 * p ^ r = z1.val + h2 * p ^ r :=
            congrArg (fun x => x.2.val) heq
          have hh : h1 = h2 := Nat.eq_of_mul_eq_mul_right hpr_pos (by omega)
          subst hh; rfl
        · intro ⟨z, w⟩ hzw
          simp only [Plt, Poff, Pcong, Finset.mem_filter, Finset.mem_univ, true_and] at hzw
          rcases hzw with ⟨⟨hmod, _⟩, hlt⟩
          have hdvd : p ^ r ∣ w.val - z.val := by
            have h1 : (w.val + 1) - (z.val + 1) = w.val - z.val := by omega
            rw [← h1]
            exact (Nat.modEq_iff_dvd' (by omega)).mp hmod
          set h := (w.val - z.val) / p ^ r
          have hmul : h * p ^ r = w.val - z.val := by
            rw [mul_comm]; exact Nat.mul_div_cancel' hdvd
          have hh1 : 1 ≤ h := by
            apply Nat.pos_of_ne_zero
            intro h0
            rw [h0, zero_mul] at hmul
            have : z.val < w.val := hlt
            omega
          have hhH : h ≤ H := by
            apply (Nat.le_div_iff_mul_le hpr_pos).mpr
            rw [hmul]; have := w.isLt; omega
          have hzlt : z.val + h * p ^ r < N := by
            have hlt' : z.val < w.val := hlt
            have hwlt' : w.val < N := w.isLt
            rw [hmul]; omega
          refine ⟨⟨h, z⟩, ?_, ?_⟩
          · exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hh1, hhH⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzlt⟩⟩
          · apply Prod.ext
            · rfl
            · apply Fin.ext; dsimp only; rw [hmul]; omega
        · intro ⟨h, z⟩ _
          rw [vkVecChar_neg_freq, ← vkVecChar_neg_arg]
          congr 1; funext j
          dsimp only
          simp only [Pi.neg_apply]
          have : z.val + h * p ^ r + 1 = z.val + 1 + h * p ^ r := by ring
          rw [this]; ring
    -- Fourier identity for `U_1`
    have hU1_fourier : ((M : ℂ) ^ k) * (U1set.card : ℂ) =
        ∑ α : Fin k → ZMod M, (DSum α) ^ k * (fPow α : ℂ) := by
      let S_1 : Finset (((Fin k → Fin N) × (Fin k → Fin N)) × ((Fin s → Fin Qn) × (Fin s → Fin Qn))) :=
        Finset.univ.filter (fun t =>
          ∀ i : Fin k, (t.1.1 i).val + 1 ≡ (t.1.2 i).val + 1 [MOD p ^ r] ∧ t.1.1 i ≠ t.1.2 i)
      have hflt : U1set = S_1.filter (fun t => ∀ j : Fin k,
          (∑ i : Fin k, ((Φ j).eval (((t.1.1 i).val + 1 : ℕ) : ℤ) -
                         (Φ j).eval (((t.1.2 i).val + 1 : ℕ) : ℤ))) +
          ((p * q : ℕ) : ℤ) ^ (j.val + 1) *
            (∑ i : Fin s, ((((t.2.1 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1) -
                           (((t.2.2 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1))) = 0) := by
        ext t
        simp only [U1set, SolL, S_1, VKCountLCond, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨fun i => ⟨h1 i, h3 i⟩, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨fun i => (h1 i).1, h2⟩, fun i => (h1 i).2⟩
      rw [hflt]
      rw [card_filter_eq_sum_vkVecChar M S_1 _ (fun t _ j => by
        have hlt := natAbs_L_vec_lt (p := p) (q := q) Φ t j
        exact lt_of_lt_of_le hlt (by rw [hM_def]; omega))]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [hDSum_eq α, hfPow_eq α]
      let eP : ((Fin k → Fin N) × (Fin k → Fin N)) ≃ (Fin k → Fin N × Fin N) :=
        { toFun := fun zw i => (zw.1 i, zw.2 i)
          invFun := fun f => (fun i => (f i).1, fun i => (f i).2)
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun _ => rfl }
      have hpowD : (∑ zw ∈ Poff,
          vkVecChar M α (fun j => (Φ j).eval (((zw.1.val + 1 : ℕ) : ℤ)) -
                                  (Φ j).eval (((zw.2.val + 1 : ℕ) : ℤ)))) ^ k =
          ∑ zw ∈ Finset.univ.filter (fun zw : (Fin k → Fin N) × (Fin k → Fin N) =>
              ∀ i : Fin k, (zw.1 i).val + 1 ≡ (zw.2 i).val + 1 [MOD p ^ r] ∧ zw.1 i ≠ zw.2 i),
            vkVecChar M α (fun j => ∑ i : Fin k,
              ((Φ j).eval (((zw.1 i).val + 1 : ℕ) : ℤ) -
               (Φ j).eval (((zw.2 i).val + 1 : ℕ) : ℤ))) := by
        rw [Finset.sum_pow']
        refine Finset.sum_bij (fun f _ => eP.symm f) ?_ ?_ ?_ ?_
        · intro f hf
          simp only [Fintype.mem_piFinset, Poff, Pcong, Finset.mem_filter, Finset.mem_univ,
            true_and] at hf ⊢
          exact hf
        · intro f1 _ f2 _ h
          exact eP.symm.injective h
        · intro zw hzw
          refine ⟨eP zw, ?_, eP.left_inv zw⟩
          simp only [Fintype.mem_piFinset, Poff, Pcong, Finset.mem_filter, Finset.mem_univ,
            true_and] at hzw ⊢
          exact hzw
        · intro f _
          simp only [eP, Equiv.coe_fn_symm_mk, vkVecChar]
          rw [Finset.prod_comm]
          refine Finset.prod_congr rfl fun j _ => ?_
          induction (Finset.univ : Finset (Fin k)) using Finset.cons_induction with
          | empty => simp [vkChar_zero]
          | cons a t ha ih =>
            rw [Finset.prod_cons, Finset.sum_cons, Int.cast_add, mul_add, vkChar_add, ih]
      rw [hpowD, Finset.sum_mul_sum, ← Finset.sum_product']
      have hprod_eq : (Finset.univ.filter (fun zw : (Fin k → Fin N) × (Fin k → Fin N) =>
            ∀ i : Fin k, (zw.1 i).val + 1 ≡ (zw.2 i).val + 1 [MOD p ^ r] ∧ zw.1 i ≠ zw.2 i)) ×ˢ
            (Finset.univ : Finset ((Fin s → Fin Qn) × (Fin s → Fin Qn))) = S_1 := by
        ext ⟨zw, xy⟩; simp [S_1]
      rw [hprod_eq]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← vkVecChar_add]; rfl
    -- Bound `‖gStar (-α) h‖ = ‖gStar α h‖`
    have hgStar_neg : ∀ α h, ‖gStar (-α) h‖ = ‖gStar α h‖ := by
      intro α h
      have hconj : gStar (-α) h = starRingEnd ℂ (gStar α h) := by
        simp only [gStar, map_sum]
        refine Finset.sum_congr rfl fun z _ => vkVecChar_neg_freq M α _
      rw [hconj]
      exact norm_star _
    -- Bound `‖DSum α‖ ^ k ≤ 2 ^ k * H ^ (k - 1) * ∑ h ∈ Icc 1 H, ‖gStar α h‖ ^ k`
    have hDSum_bound : ∀ α, ‖DSum α‖ ^ k ≤
        (2 : ℝ) ^ k * (H : ℝ) ^ (k - 1) * ∑ h ∈ Finset.Icc 1 H, ‖gStar α h‖ ^ k := by
      intro α
      have h1 : ‖DSum α‖ ≤ 2 * ∑ h ∈ Finset.Icc 1 H, ‖gStar α h‖ := by
        calc
          ‖DSum α‖ ≤ ∑ h ∈ Finset.Icc 1 H, ‖gStar α h + gStar (-α) h‖ := norm_sum_le _ _
          _ ≤ ∑ h ∈ Finset.Icc 1 H, (‖gStar α h‖ + ‖gStar (-α) h‖) :=
              Finset.sum_le_sum fun h _ => norm_add_le _ _
          _ = ∑ h ∈ Finset.Icc 1 H, (2 * ‖gStar α h‖) := by
              refine Finset.sum_congr rfl fun h _ => by rw [hgStar_neg]; ring
          _ = 2 * ∑ h ∈ Finset.Icc 1 H, ‖gStar α h‖ := by rw [← Finset.mul_sum]
      have h2 := sum_pow_le_card_pow_mul_sum (Finset.Icc 1 H) k hk1 (fun h => ‖gStar α h‖)
        (fun _ _ => norm_nonneg _)
      have hcardH : (Finset.Icc 1 H).card = H := by simp
      rw [hcardH] at h2
      calc
        ‖DSum α‖ ^ k ≤ (2 * ∑ h ∈ Finset.Icc 1 H, ‖gStar α h‖) ^ k :=
          pow_le_pow_left₀ (norm_nonneg _) h1 k
        _ = (2 : ℝ) ^ k * (∑ h ∈ Finset.Icc 1 H, ‖gStar α h‖) ^ k := mul_pow _ _ _
        _ ≤ (2 : ℝ) ^ k * ((H : ℝ) ^ (k - 1) * ∑ h ∈ Finset.Icc 1 H, ‖gStar α h‖ ^ k) :=
          mul_le_mul_of_nonneg_left h2 (pow_nonneg (by norm_num) k)
        _ = (2 : ℝ) ^ k * (H : ℝ) ^ (k - 1) * ∑ h ∈ Finset.Icc 1 H, ‖gStar α h‖ ^ k := by ring
    -- Pick `h₀ ∈ Icc 1 H` maximizing `∑ α, ‖gStar α h‖ ^ k * fPow α`
    have hIcc_ne : (Finset.Icc 1 H).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, hH_pos⟩⟩
    obtain ⟨h₀, hh₀_mem, hh₀_max⟩ :=
      Finset.exists_max_image (Finset.Icc 1 H)
        (fun h => ∑ α : Fin k → ZMod M, ‖gStar α h‖ ^ k * fPow α) hIcc_ne
    have hh₀_ge : 1 ≤ h₀ := (Finset.mem_Icc.mp hh₀_mem).1
    have hh₀_le : h₀ ≤ H := (Finset.mem_Icc.mp hh₀_mem).2
    -- Construct `T'` and `Υ` for `c = h₀ * p ^ r`
    set c : ℤ := ((h₀ * p ^ r : ℕ) : ℤ)
    have hc1 : 1 ≤ c := by
      have : 1 ≤ h₀ * p ^ r := Nat.mul_pos (by omega) hpr_pos
      show (1 : ℤ) ≤ ((h₀ * p ^ r : ℕ) : ℤ)
      exact_mod_cast this
    have hcP : (c : ℝ) ≤ P := by
      have hleN : h₀ * p ^ r ≤ N := (Nat.le_div_iff_mul_le hpr_pos).mp hh₀_le
      have hleNR : (c : ℝ) ≤ (N : ℝ) := by
        show (((h₀ * p ^ r : ℕ) : ℤ) : ℝ) ≤ (N : ℝ)
        push_cast
        exact_mod_cast hleN
      exact le_trans hleNR hNP
    set Υ := vkShiftDiffPoly k d Φ c
    have hΥ_type : VKPolyType k (d + 1) (c * T) Υ := vkShiftDiffPoly_type hT hc1 hΦ
    refine ⟨c * T, Υ, by nlinarith, by nlinarith, ?_, hΥ_type, ?_⟩
    · have hTpos : (0 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ T)
      push_cast
      nlinarith
    -- Now prove the `U_1` upper bound via Cauchy–Schwarz and `K_s(P, Q; Υ; p * q)`
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) (pow_nonneg (by linarith) k))
    -- Step A: `M^k * U_1 ≤ 2^k * H^k * ∑ α, ‖gStar α h₀‖ ^ k * fPow α`
    have hU1_le_max : (M : ℝ) ^ k * (U1set.card : ℝ) ≤
        (2 : ℝ) ^ k * (H : ℝ) ^ k * ∑ α : Fin k → ZMod M, ‖gStar α h₀‖ ^ k * fPow α := by
      have hnorm : (M : ℝ) ^ k * (U1set.card : ℝ) = ‖((M : ℂ) ^ k) * (U1set.card : ℂ)‖ := by
        rw [norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
      rw [hnorm, hU1_fourier]
      calc
        ‖∑ α : Fin k → ZMod M, (DSum α) ^ k * (fPow α : ℂ)‖
            ≤ ∑ α : Fin k → ZMod M, ‖(DSum α) ^ k * (fPow α : ℂ)‖ := norm_sum_le _ _
        _ = ∑ α : Fin k → ZMod M, ‖DSum α‖ ^ k * fPow α := by
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hfPow_nonneg α)]
        _ ≤ ∑ α : Fin k → ZMod M,
              ((2 : ℝ) ^ k * (H : ℝ) ^ (k - 1) * ∑ h ∈ Finset.Icc 1 H, ‖gStar α h‖ ^ k) * fPow α := by
            refine Finset.sum_le_sum fun α _ =>
              mul_le_mul_of_nonneg_right (hDSum_bound α) (hfPow_nonneg α)
        _ = (2 : ℝ) ^ k * (H : ℝ) ^ (k - 1) *
              ∑ h ∈ Finset.Icc 1 H, ∑ α : Fin k → ZMod M, ‖gStar α h‖ ^ k * fPow α := by
            simp_rw [mul_assoc, ← Finset.mul_sum]
            congr 1; congr 1
            simp_rw [Finset.sum_mul]
            exact Finset.sum_comm
        _ ≤ (2 : ℝ) ^ k * (H : ℝ) ^ (k - 1) *
              ∑ _h ∈ Finset.Icc 1 H, ∑ α : Fin k → ZMod M, ‖gStar α h₀‖ ^ k * fPow α := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h hh => hh₀_max h hh)
              (by positivity)
        _ = (2 : ℝ) ^ k * (H : ℝ) ^ k * ∑ α : Fin k → ZMod M, ‖gStar α h₀‖ ^ k * fPow α := by
            rw [Finset.sum_const, nsmul_eq_mul]
            have hcardH : (Finset.Icc 1 H).card = H := by simp
            rw [hcardH]
            have hHpow : (H : ℝ) ^ (k - 1) * (H : ℝ) = (H : ℝ) ^ k := by
              conv_rhs => rw [← Nat.sub_add_cancel hk1, pow_succ]
            calc
              (2 : ℝ) ^ k * (H : ℝ) ^ (k - 1) * ((H : ℝ) * ∑ α, ‖gStar α h₀‖ ^ k * fPow α)
                  = (2 : ℝ) ^ k * ((H : ℝ) ^ (k - 1) * (H : ℝ)) * ∑ α, ‖gStar α h₀‖ ^ k * fPow α := by ring
              _ = _ := by rw [hHpow]
    -- Step B: `‖gStar α h₀‖ = ‖gUps α‖` where `gUps` uses `Υ` instead of `Φ(z+c)-Φ(z)`
    let Zsub : Finset (Fin N) := Finset.univ.filter (fun z : Fin N => z.val + h₀ * p ^ r < N)
    let gUps : (Fin k → ZMod M) → ℂ := fun α =>
      ∑ z ∈ Zsub, vkVecChar M α (fun j => (Υ j).eval (((z.val + 1 : ℕ) : ℤ)))
    have hgStar_eq_gUps : ∀ α : Fin k → ZMod M, ‖gStar α h₀‖ = ‖gUps α‖ := by
      intro α
      -- For `j.val + 1 ≤ d + 1`, `Φ_j(z+c) - Φ_j(z) = C_j` is constant in `z`.
      have hconst : ∀ j : Fin k, ∃ Cj : ℤ,
          ∀ z : ℤ, (Φ j).eval (z + c) - (Φ j).eval z = (Υ j).eval z + Cj := by
        intro j
        by_cases hj : j.val + 1 ≤ d + 1
        · obtain ⟨Cj, hCj⟩ := vkShiftDiff_const_of_le hΦ c j hj
          refine ⟨Cj, fun z => ?_⟩
          simp [Υ, vkShiftDiffPoly, hj, hCj z]
        · refine ⟨0, fun z => ?_⟩
          simp [Υ, vkShiftDiffPoly, hj, Polynomial.eval_sub, Polynomial.eval_comp]
      choose Cvec hCvec using hconst
      have hfac : gStar α h₀ = vkVecChar M α Cvec * gUps α := by
        simp only [gStar, gUps, Zsub, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [← vkVecChar_add]
        congr 1; funext j
        have hzc : (((z.val + 1 + h₀ * p ^ r : ℕ) : ℤ)) = (((z.val + 1 : ℕ) : ℤ)) + c := by
          simp only [c]; push_cast; ring
        rw [hzc, hCvec j]
        simp only [Pi.add_apply]; ring
      rw [hfac, norm_mul, vkVecChar_norm, one_mul]
    -- Step C: `∑ α, (‖gUps α‖ ^ 2) ^ k * fPow α ≤ M^k * VKCountK k s P Q Υ (p * q)`
    have hgUps_le_K : ∑ α : Fin k → ZMod M, (‖gUps α‖ ^ k) ^ 2 * fPow α ≤
        (M : ℝ) ^ k * (VKCountK k s P Q Υ (p * q) : ℝ) := by
      -- First prove the exact Fourier count for `Zsub`-restricted `VKCountKCond`
      let S_sub : Finset (((Fin k → Fin N) × (Fin k → Fin N)) ×
          ((Fin s → Fin Qn) × (Fin s → Fin Qn))) :=
        Finset.univ.filter (fun t => (∀ i : Fin k, t.1.1 i ∈ Zsub) ∧ (∀ i : Fin k, t.1.2 i ∈ Zsub))
      have hsub_fourier : ((M : ℂ) ^ k) *
          ((S_sub.filter (fun t => VKCountKCond k s N Qn Υ (p * q) t)).card : ℂ) =
          ∑ α : Fin k → ZMod M, (((‖gUps α‖ ^ k) ^ 2 : ℝ) : ℂ) * (fPow α : ℂ) := by
        have hflt_eq : S_sub.filter (fun t => VKCountKCond k s N Qn Υ (p * q) t) =
            S_sub.filter (fun t => ∀ j : Fin k,
              (∑ i : Fin k, ((Υ j).eval (((t.1.1 i).val + 1 : ℕ) : ℤ) -
                             (Υ j).eval (((t.1.2 i).val + 1 : ℕ) : ℤ))) +
              ((p * q : ℕ) : ℤ) ^ (j.val + 1) *
                (∑ i : Fin s, ((((t.2.1 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1) -
                               (((t.2.2 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1))) = 0) := by
          ext t; simp [VKCountKCond]
        rw [hflt_eq]
        rw [card_filter_eq_sum_vkVecChar M S_sub _]
        · refine Finset.sum_congr rfl fun α _ => ?_
          rw [hfPow_eq α]
          have hnorm2k : (((‖gUps α‖ ^ k) ^ 2 : ℝ) : ℂ) =
              (gUps α) ^ k * (starRingEnd ℂ (gUps α)) ^ k := by
            have hsq : ((‖gUps α‖ ^ 2 : ℝ) : ℂ) = gUps α * starRingEnd ℂ (gUps α) := by
              rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
            have hpow : (‖gUps α‖ ^ k) ^ 2 = (‖gUps α‖ ^ 2) ^ k := by ring
            rw [hpow, Complex.ofReal_pow, hsq, mul_pow]
          rw [hnorm2k]
          have hpow1 : (gUps α) ^ k =
              ∑ z ∈ (Fintype.piFinset (fun _ : Fin k => Zsub)),
                vkVecChar M α (fun j => ∑ i : Fin k, (Υ j).eval (((z i).val + 1 : ℕ) : ℤ)) := by
            rw [Finset.sum_pow']
            refine Finset.sum_congr rfl fun z _ => ?_
            simp only [vkVecChar]
            rw [Finset.prod_comm]
            refine Finset.prod_congr rfl fun j _ => ?_
            induction (Finset.univ : Finset (Fin k)) using Finset.cons_induction with
            | empty => simp [vkChar_zero]
            | cons a t ha ih =>
              rw [Finset.prod_cons, Finset.sum_cons, Int.cast_add, mul_add, vkChar_add, ih]
          have hpow2 : (starRingEnd ℂ (gUps α)) ^ k =
              ∑ w ∈ (Fintype.piFinset (fun _ : Fin k => Zsub)),
                starRingEnd ℂ (vkVecChar M α
                  (fun j => ∑ i : Fin k, (Υ j).eval (((w i).val + 1 : ℕ) : ℤ))) := by
            rw [← map_pow, hpow1, map_sum]
          rw [hpow1, hpow2, Finset.sum_mul_sum, ← Finset.sum_product',
            Finset.sum_mul_sum, ← Finset.sum_product']
          have hset : ((Fintype.piFinset (fun _ : Fin k => Zsub)) ×ˢ
                (Fintype.piFinset (fun _ : Fin k => Zsub))) ×ˢ
                (Finset.univ : Finset ((Fin s → Fin Qn) × (Fin s → Fin Qn))) = S_sub := by
            ext ⟨⟨z, w⟩, xy⟩
            simp [S_sub, Fintype.mem_piFinset]
          rw [hset]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [← vkVecChar_sub, ← vkVecChar_add]
          congr 1; funext j
          simp only [Pi.add_apply, Pi.sub_apply, ← Finset.sum_sub_distrib]
        · -- Bound each coordinate of `VKCountKCond ... Υ` by `M = 2 * vkModulus`
          intro t ht j
          have ht1 := (Finset.mem_filter.mp ht).2.1
          have ht2 := (Finset.mem_filter.mp ht).2.2
          set maxΦ := ∑ j' : Fin k, ∑ z' : Fin N, ((Φ j').eval (((z'.val + 1 : ℕ) : ℤ))).natAbs
          set maxX := (p * q + 1) ^ k * (Qn + 1) ^ k * s
          have hΥ_eval_le : ∀ z : Fin N, z ∈ Zsub →
              ((Υ j).eval (((z.val + 1 : ℕ) : ℤ))).natAbs ≤ 2 * maxΦ := by
            intro z hz
            by_cases hj : j.val + 1 ≤ d + 1
            · simp [Υ, vkShiftDiffPoly, hj]
            · simp only [Υ, vkShiftDiffPoly, hj, ↓reduceIte, Polynomial.eval_sub,
                Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
              have hzlt : z.val + h₀ * p ^ r < N := (Finset.mem_filter.mp hz).2
              let z' : Fin N := ⟨z.val + h₀ * p ^ r, hzlt⟩
              have hzc : (((z.val + 1 : ℕ) : ℤ)) + c = (((z'.val + 1 : ℕ) : ℤ)) := by
                simp only [c, z']; push_cast; ring
              rw [hzc]
              calc
                ((Φ j).eval (((z'.val + 1 : ℕ) : ℤ)) - (Φ j).eval (((z.val + 1 : ℕ) : ℤ))).natAbs
                    ≤ ((Φ j).eval (((z'.val + 1 : ℕ) : ℤ))).natAbs +
                      ((Φ j).eval (((z.val + 1 : ℕ) : ℤ))).natAbs := Int.natAbs_sub_le _ _
                _ ≤ maxΦ + maxΦ := Nat.add_le_add (natAbs_eval_le_maxΦ Φ j z')
                      (natAbs_eval_le_maxΦ Φ j z)
                _ = 2 * maxΦ := by ring
          have h1 : (∑ i : Fin k, ((Υ j).eval (((t.1.1 i).val + 1 : ℕ) : ℤ) -
              (Υ j).eval (((t.1.2 i).val + 1 : ℕ) : ℤ))).natAbs ≤ 4 * k * maxΦ := by
            calc
              _ ≤ ∑ i : Fin k, ((Υ j).eval (((t.1.1 i).val + 1 : ℕ) : ℤ) -
                    (Υ j).eval (((t.1.2 i).val + 1 : ℕ) : ℤ)).natAbs := natAbs_sum_le _ _
              _ ≤ ∑ _i : Fin k, (2 * maxΦ + 2 * maxΦ) := by
                    refine Finset.sum_le_sum fun i _ => ?_
                    calc
                      _ ≤ ((Υ j).eval (((t.1.1 i).val + 1 : ℕ) : ℤ)).natAbs +
                            ((Υ j).eval (((t.1.2 i).val + 1 : ℕ) : ℤ)).natAbs := Int.natAbs_sub_le _ _
                      _ ≤ 2 * maxΦ + 2 * maxΦ :=
                            Nat.add_le_add (hΥ_eval_le _ (ht1 i)) (hΥ_eval_le _ (ht2 i))
              _ = k * (2 * maxΦ + 2 * maxΦ) := by simp
              _ = 4 * k * maxΦ := by ring
          have h2 : (((p * q : ℕ) : ℤ) ^ (j.val + 1) *
              (∑ i : Fin s, ((((t.2.1 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1) -
                             (((t.2.2 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1)))).natAbs ≤ 2 * maxX := by
            rw [Finset.sum_sub_distrib, mul_sub]
            calc
              _ ≤ (((p * q : ℕ) : ℤ) ^ (j.val + 1) *
                    ∑ i : Fin s, (((t.2.1 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1)).natAbs +
                  (((p * q : ℕ) : ℤ) ^ (j.val + 1) *
                    ∑ i : Fin s, (((t.2.2 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1)).natAbs :=
                  Int.natAbs_sub_le _ _
              _ ≤ maxX + maxX := Nat.add_le_add (natAbs_pow_sum_le j t.2.1) (natAbs_pow_sum_le j t.2.2)
              _ = 2 * maxX := by ring
          have h3 : 4 * k * maxΦ ≤ 2 * (2 * k * (maxΦ + 1)) := by
            have := Nat.mul_le_mul_left (4 * k) (Nat.le_succ maxΦ)
            linarith
          calc
            _ ≤ (∑ i : Fin k, ((Υ j).eval (((t.1.1 i).val + 1 : ℕ) : ℤ) -
                  (Υ j).eval (((t.1.2 i).val + 1 : ℕ) : ℤ))).natAbs +
                (((p * q : ℕ) : ℤ) ^ (j.val + 1) *
                  (∑ i : Fin s, ((((t.2.1 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1) -
                                 (((t.2.2 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1)))).natAbs :=
                Int.natAbs_add_le _ _
            _ ≤ 4 * k * maxΦ + 2 * maxX := Nat.add_le_add h1 h2
            _ < M := by
                rw [hM_def]
                change 4 * k * maxΦ + 2 * maxX < 2 * (2 * k * (maxΦ + 1) + 2 * (maxX + 1) + 1)
                omega
      have hsub_R : (M : ℝ) ^ k *
          ((S_sub.filter (fun t => VKCountKCond k s N Qn Υ (p * q) t)).card : ℝ) =
          ∑ α : Fin k → ZMod M, (‖gUps α‖ ^ k) ^ 2 * fPow α := by
        exact_mod_cast hsub_fourier
      rw [← hsub_R]
      refine mul_le_mul_of_nonneg_left ?_ hMkpos.le
      have hcard_le : (S_sub.filter (fun t => VKCountKCond k s N Qn Υ (p * q) t)).card ≤
          VKCountK k s P Q Υ (p * q) := by
        unfold VKCountK
        rw [Fintype.card_subtype]
        exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
      exact_mod_cast hcard_le
    -- Step D: Cauchy–Schwarz and assemble final bound
    have hCS := cauchy_schwarz_weighted Finset.univ (fun α => ‖gUps α‖ ^ k) fPow
      (fun α _ => pow_nonneg (norm_nonneg _) k) (fun α _ => hfPow_nonneg α)
    have hsum_eq : ∑ α : Fin k → ZMod M, ‖gStar α h₀‖ ^ k * fPow α =
        ∑ α : Fin k → ZMod M, ‖gUps α‖ ^ k * fPow α := by
      refine Finset.sum_congr rfl fun α _ => by rw [hgStar_eq_gUps]
    have hCS_bound : ∑ α : Fin k → ZMod M, ‖gStar α h₀‖ ^ k * fPow α ≤
        (M : ℝ) ^ k * Real.sqrt ((VKCompleteCount s k Qn : ℝ) * (VKCountK k s P Q Υ (p * q) : ℝ)) := by
      rw [hsum_eq]
      calc
        ∑ α : Fin k → ZMod M, ‖gUps α‖ ^ k * fPow α
            ≤ Real.sqrt (∑ α : Fin k → ZMod M, (‖gUps α‖ ^ k) ^ 2 * fPow α) *
              Real.sqrt (∑ α : Fin k → ZMod M, fPow α) := hCS
        _ ≤ Real.sqrt ((M : ℝ) ^ k * (VKCountK k s P Q Υ (p * q) : ℝ)) *
            Real.sqrt ((M : ℝ) ^ k * (VKCompleteCount s k Qn : ℝ)) := by
            rw [← hJ_fourier]
            exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hgUps_le_K) (Real.sqrt_nonneg _)
        _ = (Real.sqrt ((M : ℝ) ^ k) * Real.sqrt (VKCountK k s P Q Υ (p * q) : ℝ)) *
            (Real.sqrt ((M : ℝ) ^ k) * Real.sqrt (VKCompleteCount s k Qn : ℝ)) := by
            rw [Real.sqrt_mul hMkpos.le, Real.sqrt_mul hMkpos.le]
        _ = (Real.sqrt ((M : ℝ) ^ k) * Real.sqrt ((M : ℝ) ^ k)) *
            (Real.sqrt (VKCompleteCount s k Qn : ℝ) * Real.sqrt (VKCountK k s P Q Υ (p * q) : ℝ)) := by
            ring
        _ = (M : ℝ) ^ k * Real.sqrt ((VKCompleteCount s k Qn : ℝ) * (VKCountK k s P Q Υ (p * q) : ℝ)) := by
            rw [Real.mul_self_sqrt hMkpos.le, ← Real.sqrt_mul (Nat.cast_nonneg _)]
    have hU1_bound : (U1set.card : ℝ) ≤
        (2 : ℝ) ^ k * (H : ℝ) ^ k *
          Real.sqrt ((VKCompleteCount s k Qn : ℝ) * (VKCountK k s P Q Υ (p * q) : ℝ)) := by
      have h1 : (M : ℝ) ^ k * (U1set.card : ℝ) ≤
          (M : ℝ) ^ k * ((2 : ℝ) ^ k * (H : ℝ) ^ k *
            Real.sqrt ((VKCompleteCount s k Qn : ℝ) * (VKCountK k s P Q Υ (p * q) : ℝ))) := by
        calc
          (M : ℝ) ^ k * (U1set.card : ℝ)
              ≤ (2 : ℝ) ^ k * (H : ℝ) ^ k * ∑ α : Fin k → ZMod M, ‖gStar α h₀‖ ^ k * fPow α :=
                hU1_le_max
          _ ≤ (2 : ℝ) ^ k * (H : ℝ) ^ k *
                ((M : ℝ) ^ k * Real.sqrt ((VKCompleteCount s k Qn : ℝ) *
                  (VKCountK k s P Q Υ (p * q) : ℝ))) :=
                mul_le_mul_of_nonneg_left hCS_bound (by positivity)
          _ = _ := by ring
      exact le_of_mul_le_mul_left h1 hMkpos
    have hL_le_2U1 : (VKCountL k s P Q Φ p q r : ℝ) ≤ 2 * (U1set.card : ℝ) := by
      exact_mod_cast (by omega : VKCountL k s P Q Φ p q r ≤ 2 * U1set.card)
    have hH_le : (H : ℝ) ≤ P / ((p : ℝ) ^ r) := by
      have hmul : H * p ^ r ≤ N := Nat.div_mul_le_self N (p ^ r)
      have hmulR : (H : ℝ) * (p : ℝ) ^ r ≤ (N : ℝ) := by exact_mod_cast hmul
      have hprR : (0 : ℝ) < (p : ℝ) ^ r := by positivity
      exact (le_div_iff₀ hprR).mpr (le_trans hmulR hNP)
    calc
      (VKCountL k s P Q Φ p q r : ℝ)
          ≤ 2 * (U1set.card : ℝ) := hL_le_2U1
      _ ≤ 2 * ((2 : ℝ) ^ k * (H : ℝ) ^ k *
            Real.sqrt ((VKCompleteCount s k Qn : ℝ) * (VKCountK k s P Q Υ (p * q) : ℝ))) :=
            mul_le_mul_of_nonneg_left hU1_bound (by norm_num)
      _ ≤ 2 * ((2 : ℝ) ^ k * (P / (p : ℝ) ^ r) ^ k *
            Real.sqrt ((VKCompleteCount s k Qn : ℝ) * (VKCountK k s P Q Υ (p * q) : ℝ))) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hH_le k) (by positivity))
                (Real.sqrt_nonneg _)) (by norm_num)
      _ = (2 * P) ^ k *
            (2 * ((p : ℝ) ^ (r * k))⁻¹ *
              Real.sqrt ((VKCompleteCount s k Qn : ℝ) * (VKCountK k s P Q Υ (p * q) : ℝ))) := by
            rw [div_pow, ← pow_mul, mul_pow]
            ring

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
