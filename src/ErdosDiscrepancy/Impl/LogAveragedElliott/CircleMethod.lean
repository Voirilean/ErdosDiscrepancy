import Mathlib
import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Specs.LogAveragedElliott

/-!
# Lemma 3.6 of `arXiv:1509.05422` (circle method estimate)

The estimate is proved with a constant that depends only on `h`, for all `H` large in terms of
`ε`.  The unimodular coefficients `c p` and the residue class `r p` modulo `a` attached to the
prime `p` are arbitrary (`circle_method_general`).

* `circle_method_dilated` is the case `r p = p * b` of the paper, with exceptional set
  `XiH a b h` (frequencies `-(b+h)η/a - hξ/H`).
* `circle_method_fixed_residue` is the case `r p = b`, with exceptional set `XiH a 0 h`
  (frequencies `-hη/a - hξ/H`).
* `circle_method : CircleMethodStatement` is the form used in Theorem 2.3.
-/

noncomputable section

open scoped Classical BigOperators ComplexConjugate
open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Specs.LogAveragedElliott

namespace ErdosDiscrepancy.Impl.LogAveragedElliott

namespace CircleMethod

/-! ### Primes in `P_H` -/

/-- Chebyshev-type bounds for the number and the reciprocal sum of the primes in `P_H`. -/
lemma primesPH_bounds (ε : ℝ) (hε : 0 < ε) (H : ℕ) (hH2 : 2 ≤ H) (hH : 4 / ε ^ 4 ≤ (H : ℝ)) :
    ((primesPH ε H).card : ℝ) * Real.log H ≤ 2 * Real.log 4 * (ε ^ 2 * H) ∧
      ∑ p ∈ primesPH ε H, (1 : ℝ) / (p : ℝ) ≤ 4 * Real.log 4 / Real.log H := by
  have hHr : (2 : ℝ) ≤ H := by exact_mod_cast hH2
  have hHpos : (0 : ℝ) < H := by linarith
  have hMpos : 0 < ε ^ 2 * (H : ℝ) := by positivity
  have hL : 0 < Real.log H := Real.log_pos (by linarith)
  have hmem : ∀ p ∈ primesPH ε H,
      p.Prime ∧ ε ^ 2 * (H : ℝ) / 2 ≤ (p : ℝ) ∧ p ≤ ⌊ε ^ 2 * (H : ℝ)⌋₊ := by
    intro p hp
    rw [primesPH, Finset.mem_filter, Finset.mem_Icc] at hp
    exact ⟨hp.2, Nat.ceil_le.mp hp.1.1, hp.1.2⟩
  have hsqrt : Real.sqrt H ≤ ε ^ 2 * (H : ℝ) / 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    have h4 : 4 ≤ (H : ℝ) * ε ^ 4 :=
      (div_le_iff₀ (by positivity : (0 : ℝ) < ε ^ 4)).mp hH
    have e : (ε ^ 2 * (H : ℝ) / 2) ^ 2 = ((H : ℝ) * ε ^ 4) * H / 4 := by ring
    rw [e]
    nlinarith
  have hlogp : ∀ p ∈ primesPH ε H, Real.log H / 2 ≤ Real.log p := by
    intro p hp
    rw [← Real.log_sqrt hHpos.le]
    exact Real.log_le_log (Real.sqrt_pos.mpr hHpos) (le_trans hsqrt (hmem p hp).2.1)
  have hsum : ∑ p ∈ primesPH ε H, Real.log p ≤ ε ^ 2 * (H : ℝ) * Real.log 4 := by
    have hsub : primesPH ε H ⊆
        (Finset.range (⌊ε ^ 2 * (H : ℝ)⌋₊ + 1)).filter Nat.Prime := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le (hmem p hp).2.2, (hmem p hp).1⟩
    have hle : ∏ p ∈ primesPH ε H, p ≤ 4 ^ ⌊ε ^ 2 * (H : ℝ)⌋₊ := by
      refine le_trans ?_ (primorial_le_4_pow _)
      exact Finset.prod_le_prod_of_subset_of_one_le' hsub
        fun p hp _ => (Finset.mem_filter.mp hp).2.one_lt.le
    have hler : ∏ p ∈ primesPH ε H, (p : ℝ) ≤ (4 : ℝ) ^ ⌊ε ^ 2 * (H : ℝ)⌋₊ := by
      have h := (Nat.cast_le (α := ℝ)).mpr hle
      rwa [Nat.cast_prod, Nat.cast_pow, Nat.cast_ofNat] at h
    have hpos : 0 < ∏ p ∈ primesPH ε H, (p : ℝ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast (hmem p hp).1.pos
    have hlog := Real.log_le_log hpos hler
    rw [Real.log_prod _ _ (fun p hp => by exact_mod_cast (hmem p hp).1.pos.ne'),
      Real.log_pow] at hlog
    refine hlog.trans ?_
    exact mul_le_mul_of_nonneg_right (Nat.floor_le hMpos.le) (Real.log_nonneg (by norm_num))
  have hcard : ((primesPH ε H).card : ℝ) * Real.log H ≤ 2 * Real.log 4 * (ε ^ 2 * H) := by
    have h1 := Finset.card_nsmul_le_sum (primesPH ε H) (fun p => Real.log p)
      (Real.log H / 2) hlogp
    rw [nsmul_eq_mul] at h1
    nlinarith
  refine ⟨hcard, ?_⟩
  have h1 : ∑ p ∈ primesPH ε H, (1 : ℝ) / (p : ℝ) ≤
      (primesPH ε H).card • (2 / (ε ^ 2 * (H : ℝ))) := by
    refine Finset.sum_le_card_nsmul _ _ _ fun p hp => ?_
    have hp2 := (hmem p hp).2.1
    have e : (2 : ℝ) / (ε ^ 2 * (H : ℝ)) = 1 / (ε ^ 2 * (H : ℝ) / 2) := by
      field_simp
    rw [e]
    exact one_div_le_one_div_of_le (by positivity) hp2
  rw [nsmul_eq_mul] at h1
  refine h1.trans ?_
  rw [← mul_div_assoc, div_le_div_iff₀ hMpos hL]
  nlinarith

/-! ### Fourier analysis on `ZMod H` -/

lemma sum_stdAddChar_mul {N : ℕ} [NeZero N] (t : ZMod N) :
    ∑ x : ZMod N, ZMod.stdAddChar (x * t) = if t = 0 then (N : ℂ) else 0 := by
  rw [AddChar.sum_mulShift t (ZMod.isPrimitive_stdAddChar N), ZMod.card]
  split_ifs <;> simp

lemma stdAddChar_intCast {N : ℕ} [NeZero N] (n : ℤ) :
    ZMod.stdAddChar ((n : ℤ) : ZMod N) = stdExp ((n : ℝ) / (N : ℝ)) := by
  rw [ZMod.stdAddChar_coe, stdExp]
  congr 1
  push_cast
  ring

lemma stdExp_add (s t : ℝ) : stdExp s * stdExp t = stdExp (s + t) := by
  simp only [stdExp]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma norm_stdExp (t : ℝ) : ‖stdExp t‖ = 1 := by
  rw [stdExp, Complex.norm_exp_ofReal_mul_I]

lemma norm_stdAddChar {N : ℕ} [NeZero N] (x : ZMod N) : ‖ZMod.stdAddChar x‖ = 1 := by
  rw [← ZMod.natCast_zmod_val x, ← Int.cast_natCast (R := ZMod N) x.val, stdAddChar_intCast,
    norm_stdExp]

variable {H : ℕ} [NeZero H]

/-- Normalised Fourier coefficient on `ZMod H`. -/
def fcoeff (f : ZMod H → ℂ) (ξ : ZMod H) : ℂ :=
  (H : ℂ)⁻¹ * ∑ m : ZMod H, f m * ZMod.stdAddChar (-(ξ * m))

lemma natCast_H_ne_zero : (H : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne H

lemma fcoeff_inversion (f : ZMod H → ℂ) (j : ZMod H) :
    ∑ ξ : ZMod H, fcoeff f ξ * ZMod.stdAddChar (ξ * j) = f j := by
  have key : ∀ m : ZMod H,
      ∑ ξ : ZMod H, (H : ℂ)⁻¹ * (f m * ZMod.stdAddChar (-(ξ * m))) * ZMod.stdAddChar (ξ * j)
        = (H : ℂ)⁻¹ * f m * ∑ ξ : ZMod H, ZMod.stdAddChar (ξ * (j - m)) := by
    intro m
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    have e : ZMod.stdAddChar (ξ * (j - m)) =
        ZMod.stdAddChar (-(ξ * m)) * ZMod.stdAddChar (ξ * j) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    rw [e]
    ring
  simp only [fcoeff, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [key, sum_stdAddChar_mul, sub_eq_zero, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true]
  field_simp [natCast_H_ne_zero (H := H)]

lemma fcoeff_parseval (f : ZMod H → ℂ) :
    ∑ ξ : ZMod H, ‖fcoeff f ξ‖ ^ 2 = (H : ℝ)⁻¹ * ∑ m : ZMod H, ‖f m‖ ^ 2 := by
  have hconj : ∀ ξ : ZMod H, conj (fcoeff f ξ) =
      (H : ℂ)⁻¹ * ∑ m : ZMod H, conj (f m) * ZMod.stdAddChar (ξ * m) := by
    intro ξ
    simp only [fcoeff, map_mul, map_inv₀, map_natCast, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← AddChar.map_neg_eq_conj, neg_neg]
  have hc : ∑ ξ : ZMod H, fcoeff f ξ * conj (fcoeff f ξ)
      = (H : ℂ)⁻¹ * ∑ m : ZMod H, f m * conj (f m) := by
    calc ∑ ξ : ZMod H, fcoeff f ξ * conj (fcoeff f ξ)
        = ∑ ξ : ZMod H, fcoeff f ξ *
            ((H : ℂ)⁻¹ * ∑ m : ZMod H, conj (f m) * ZMod.stdAddChar (ξ * m)) :=
          Finset.sum_congr rfl fun ξ _ => by rw [hconj ξ]
      _ = (H : ℂ)⁻¹ * ∑ m : ZMod H, conj (f m) *
            ∑ ξ : ZMod H, fcoeff f ξ * ZMod.stdAddChar (ξ * m) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun ξ _ => by ring
      _ = (H : ℂ)⁻¹ * ∑ m : ZMod H, f m * conj (f m) := by
          congr 1
          exact Finset.sum_congr rfl fun m _ => by rw [fcoeff_inversion, mul_comm]
  simp only [Complex.mul_conj'] at hc
  apply Complex.ofReal_injective
  push_cast
  exact hc

lemma sum_norm_fcoeff_mul_le (f₁ f₂ : ZMod H → ℂ) (h₁ : ∀ m, ‖f₁ m‖ ≤ 1)
    (h₂ : ∀ m, ‖f₂ m‖ ≤ 1) (t : ZMod H) :
    ∑ ξ : ZMod H, ‖fcoeff f₁ ξ‖ * ‖fcoeff f₂ (-(ξ + t))‖ ≤ 1 := by
  have hbound : ∀ f : ZMod H → ℂ, (∀ m, ‖f m‖ ≤ 1) → ∑ ξ : ZMod H, ‖fcoeff f ξ‖ ^ 2 ≤ 1 := by
    intro f hf
    rw [fcoeff_parseval]
    have hs : ∑ m : ZMod H, ‖f m‖ ^ 2 ≤ (H : ℝ) := by
      have h := Finset.sum_le_card_nsmul Finset.univ (fun m => ‖f m‖ ^ 2) 1
        (fun m _ => pow_le_one₀ (norm_nonneg _) (hf m))
      simpa [ZMod.card] using h
    have hH : (0 : ℝ) < H := by
      exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne H)
    rw [inv_mul_le_iff₀ hH, mul_one]
    exact hs
  have hshift : ∑ ξ : ZMod H, ‖fcoeff f₂ (-(ξ + t))‖ ^ 2
      = ∑ ξ : ZMod H, ‖fcoeff f₂ ξ‖ ^ 2 :=
    Equiv.sum_comp ((Equiv.addRight t).trans (Equiv.neg (ZMod H)))
      (fun ξ => ‖fcoeff f₂ ξ‖ ^ 2)
  have hamgm : ∀ ξ : ZMod H, ‖fcoeff f₁ ξ‖ * ‖fcoeff f₂ (-(ξ + t))‖
      ≤ (‖fcoeff f₁ ξ‖ ^ 2 + ‖fcoeff f₂ (-(ξ + t))‖ ^ 2) / 2 := by
    intro ξ
    nlinarith [sq_nonneg (‖fcoeff f₁ ξ‖ - ‖fcoeff f₂ (-(ξ + t))‖)]
  refine (Finset.sum_le_sum fun ξ _ => hamgm ξ).trans ?_
  rw [← Finset.sum_div, Finset.sum_add_distrib, hshift]
  have a1 := hbound f₁ h₁
  have a2 := hbound f₂ h₂
  linarith

lemma norm_fcoeff_le (f : ZMod H → ℂ) (hf : ∀ m, ‖f m‖ ≤ 1) (ξ : ZMod H) : ‖fcoeff f ξ‖ ≤ 1 := by
  have hH : (0 : ℝ) < H := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne H)
  have hs : ‖∑ m : ZMod H, f m * ZMod.stdAddChar (-(ξ * m))‖ ≤ (H : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    have h := Finset.sum_le_card_nsmul Finset.univ
      (fun m => ‖f m * ZMod.stdAddChar (-(ξ * m))‖) 1 (fun m _ => by
        dsimp only
        rw [norm_mul, norm_stdAddChar, mul_one]
        exact hf m)
    simpa [ZMod.card] using h
  rw [fcoeff, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hH, mul_one]
  exact hs

/-! ### Representatives in `[1, H]` -/

/-- The representative in `[1, H]` of a residue class mod `H`. -/
def rep (x : ZMod H) : ℕ := if x.val = 0 then H else x.val

lemma one_le_rep (x : ZMod H) : 1 ≤ rep x := by
  unfold rep
  split_ifs with h
  · exact Nat.pos_of_ne_zero (NeZero.ne H)
  · exact Nat.pos_of_ne_zero h

lemma rep_le (x : ZMod H) : rep x ≤ H := by
  unfold rep
  split_ifs
  · exact le_rfl
  · exact (ZMod.val_lt x).le

lemma natCast_rep (x : ZMod H) : ((rep x : ℕ) : ZMod H) = x := by
  unfold rep
  split_ifs with h
  · rw [ZMod.natCast_self, (ZMod.val_eq_zero x).mp h]
  · exact ZMod.natCast_zmod_val x

lemma rep_natCast {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ H) : rep ((j : ℕ) : ZMod H) = j := by
  unfold rep
  rw [ZMod.val_natCast]
  rcases lt_or_eq_of_le h2 with h | h
  · rw [Nat.mod_eq_of_lt h, if_neg (by omega)]
  · subst h
    simp

lemma sum_Icc_eq_sum_zmod (F : ZMod H → ℂ) :
    ∑ j ∈ Finset.Icc 1 H, F ((j : ℕ) : ZMod H) = ∑ x : ZMod H, F x := by
  refine Finset.sum_bij' (fun j _ => ((j : ℕ) : ZMod H)) (fun x _ => rep x)
    (fun _ _ => Finset.mem_univ _)
    (fun x _ => Finset.mem_Icc.mpr ⟨one_le_rep x, rep_le x⟩)
    (fun j hj => ?_) (fun x _ => natCast_rep x) (fun _ _ => rfl)
  rw [Finset.mem_Icc] at hj
  exact rep_natCast hj.1 hj.2

/-! ### The periodic sum -/

/-- The frequency `η / a` seen in `ZMod H`. -/
def shiftH (a : ℕ) (η : ZMod a) : ZMod H := ((η.val * (H / a) : ℕ) : ZMod H)

lemma stdAddChar_cast (a : ℕ) [NeZero a] (hdvd : a ∣ H) (x : ZMod H) (η : ZMod a) :
    ZMod.stdAddChar (η * ZMod.castHom hdvd (ZMod a) x)
      = ZMod.stdAddChar (x * shiftH (H := H) a η) := by
  have hcx : ZMod.castHom hdvd (ZMod a) x = ((x.val : ℕ) : ZMod a) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    rw [map_natCast]
  have h1 : η * ZMod.castHom hdvd (ZMod a) x = (((η.val * x.val : ℕ) : ℤ) : ZMod a) := by
    rw [hcx]
    push_cast
    rw [ZMod.natCast_zmod_val]
  have h2 : x * shiftH (H := H) a η = (((x.val * (η.val * (H / a)) : ℕ) : ℤ) : ZMod H) := by
    unfold shiftH
    rw [Int.cast_natCast, Nat.cast_mul x.val, ZMod.natCast_zmod_val]
  rw [h1, h2, stdAddChar_intCast, stdAddChar_intCast]
  congr 1
  have ha : (a : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne a
  have hH : (H : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne H
  push_cast [Nat.cast_div hdvd ha]
  field_simp
  ring

lemma sum_stdAddChar_mul_periodic (f₁ f₂ : ZMod H → ℂ) (q t : ZMod H) :
    ∑ x : ZMod H, ZMod.stdAddChar (x * t) * (f₁ x * f₂ (x + q))
      = (H : ℂ) * ∑ ξ : ZMod H, fcoeff f₁ ξ * fcoeff f₂ (-(ξ + t)) *
          ZMod.stdAddChar (-(q * (ξ + t))) := by
  have hshift : ∀ ξ : ZMod H,
      ∑ x : ZMod H, ZMod.stdAddChar (x * (ξ + t)) * f₂ (x + q)
        = (H : ℂ) * (fcoeff f₂ (-(ξ + t)) * ZMod.stdAddChar (-(q * (ξ + t)))) := by
    intro ξ
    have h1 : ∑ x : ZMod H, ZMod.stdAddChar (x * (ξ + t)) * f₂ (x + q)
        = ∑ m : ZMod H, ZMod.stdAddChar ((m - q) * (ξ + t)) * f₂ m := by
      refine Fintype.sum_equiv (Equiv.addRight q) _ _ fun x => ?_
      simp
    rw [h1, fcoeff, ← mul_assoc (H : ℂ), ← mul_assoc (H : ℂ),
      mul_inv_cancel₀ (natCast_H_ne_zero (H := H)), one_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    have e : ZMod.stdAddChar ((m - q) * (ξ + t)) =
        ZMod.stdAddChar (-(-(ξ + t) * m)) * ZMod.stdAddChar (-(q * (ξ + t))) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    rw [e]
    ring
  calc ∑ x : ZMod H, ZMod.stdAddChar (x * t) * (f₁ x * f₂ (x + q))
      = ∑ x : ZMod H, ∑ ξ : ZMod H,
          fcoeff f₁ ξ * (ZMod.stdAddChar (x * (ξ + t)) * f₂ (x + q)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        conv_lhs => rw [← fcoeff_inversion f₁ x]
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ξ _ => ?_
        have e : ZMod.stdAddChar (x * (ξ + t)) =
            ZMod.stdAddChar (x * t) * ZMod.stdAddChar (ξ * x) := by
          rw [← AddChar.map_add_eq_mul]
          congr 1
          ring
        rw [e]
        ring
    _ = ∑ ξ : ZMod H, fcoeff f₁ ξ *
          ∑ x : ZMod H, ZMod.stdAddChar (x * (ξ + t)) * f₂ (x + q) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun ξ _ => (Finset.mul_sum _ _ _).symm
    _ = (H : ℂ) * ∑ ξ : ZMod H, fcoeff f₁ ξ * fcoeff f₂ (-(ξ + t)) *
          ZMod.stdAddChar (-(q * (ξ + t))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ξ _ => ?_
        rw [hshift ξ]
        ring

lemma periodic_fourier (a : ℕ) [NeZero a] (hdvd : a ∣ H) (f₁ f₂ : ZMod H → ℂ) (b : ℤ)
    (q : ZMod H) :
    ∑ x : ZMod H,
        (if ZMod.castHom hdvd (ZMod a) x = (b : ZMod a) then f₁ x * f₂ (x + q) else 0)
      = ((H : ℂ) / (a : ℂ)) * ∑ η : ZMod a, ZMod.stdAddChar (-(η * (b : ZMod a))) *
          ∑ ξ : ZMod H, fcoeff f₁ ξ * fcoeff f₂ (-(ξ + shiftH (H := H) a η)) *
            ZMod.stdAddChar (-(q * (ξ + shiftH (H := H) a η))) := by
  have ha : (a : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne a
  have hind : ∀ x : ZMod H,
      (if ZMod.castHom hdvd (ZMod a) x = (b : ZMod a) then f₁ x * f₂ (x + q) else 0)
        = (a : ℂ)⁻¹ * ∑ η : ZMod a, ZMod.stdAddChar (-(η * (b : ZMod a))) *
            (ZMod.stdAddChar (x * shiftH (H := H) a η) * (f₁ x * f₂ (x + q))) := by
    intro x
    have hs : ∑ η : ZMod a, ZMod.stdAddChar (-(η * (b : ZMod a))) *
          ZMod.stdAddChar (x * shiftH (H := H) a η)
        = if ZMod.castHom hdvd (ZMod a) x = (b : ZMod a) then (a : ℂ) else 0 := by
      have := sum_stdAddChar_mul (ZMod.castHom hdvd (ZMod a) x - (b : ZMod a))
      simp only [sub_eq_zero] at this
      rw [← this]
      refine Finset.sum_congr rfl fun η _ => ?_
      rw [← stdAddChar_cast a hdvd x η, ← AddChar.map_add_eq_mul]
      congr 1
      ring
    simp only [← mul_assoc (ZMod.stdAddChar (-(_ * (b : ZMod a))))]
    rw [← Finset.sum_mul, hs]
    split_ifs
    · rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
    · simp
  rw [Finset.sum_congr rfl fun x _ => hind x, ← Finset.mul_sum, Finset.sum_comm]
  simp only [← Finset.mul_sum, sum_stdAddChar_mul_periodic]
  rw [div_eq_mul_inv, mul_comm (H : ℂ), mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun η _ => by ring

/-! ### Removing the constraint `j + ph ∈ [1, H]` -/

lemma card_bad_le (H : ℕ) (d : ℤ) :
    ((Finset.Icc 1 H).filter
        (fun j : ℕ => ¬(1 ≤ (j : ℤ) + d ∧ (j : ℤ) + d ≤ (H : ℤ)))).card ≤ d.natAbs := by
  rcases le_or_lt 0 d with hd | hd
  · refine le_trans (Finset.card_le_card (t := Finset.Ioc (H - d.natAbs) H) fun j hj => ?_) ?_
    · rw [Finset.mem_filter, Finset.mem_Icc] at hj
      rw [Finset.mem_Ioc]
      omega
    · rw [Nat.card_Ioc]
      omega
  · refine le_trans (Finset.card_le_card (t := Finset.Icc 1 d.natAbs) fun j hj => ?_) ?_
    · rw [Finset.mem_filter, Finset.mem_Icc] at hj
      rw [Finset.mem_Icc]
      omega
    · rw [Nat.card_Icc]
      omega

lemma norm_truncated_sub_periodic_le (a : ℕ) (b d : ℤ) (x₁ x₂ : ℕ → ℂ)
    (h₁ : ∀ j : ℕ, 1 ≤ j → ‖x₁ j‖ ≤ 1) (h₂ : ∀ j : ℕ, 1 ≤ j → ‖x₂ j‖ ≤ 1) :
    ‖(∑ j ∈ Finset.Icc 1 H,
          if (1 ≤ (j : ℤ) + d ∧ (j : ℤ) + d ≤ (H : ℤ)) ∧ Int.ModEq (a : ℤ) (j : ℤ) b
          then x₁ j * x₂ (((j : ℤ) + d).toNat) else 0)
        - ∑ j ∈ Finset.Icc 1 H,
            if Int.ModEq (a : ℤ) (j : ℤ) b
            then x₁ (rep ((j : ℕ) : ZMod H)) * x₂ (rep (((j : ℕ) : ZMod H) + (d : ZMod H)))
            else 0‖ ≤ (d.natAbs : ℝ) := by
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (Finset.sum_le_sum (g := fun j : ℕ =>
    if ¬(1 ≤ (j : ℤ) + d ∧ (j : ℤ) + d ≤ (H : ℤ)) then (1 : ℝ) else 0) fun j hj => ?_) ?_
  · rw [Finset.mem_Icc] at hj
    have hr1 : rep ((j : ℕ) : ZMod H) = j := rep_natCast hj.1 hj.2
    by_cases hin : 1 ≤ (j : ℤ) + d ∧ (j : ℤ) + d ≤ (H : ℤ)
    · have hcast : ((j : ℕ) : ZMod H) + (d : ZMod H) = ((((j : ℤ) + d).toNat : ℕ) : ZMod H) := by
        have e : ((((j : ℤ) + d).toNat : ℕ) : ℤ) = (j : ℤ) + d := Int.toNat_of_nonneg (by omega)
        rw [← Int.cast_natCast (R := ZMod H) (((j : ℤ) + d).toNat), e]
        push_cast
        ring
      have hr2 : rep (((j : ℕ) : ZMod H) + (d : ZMod H)) = ((j : ℤ) + d).toNat := by
        rw [hcast]
        exact rep_natCast (by omega) (by omega)
      rw [hr1, hr2]
      simp only [hin, and_self, true_and, not_true, if_false, sub_self, norm_zero, le_refl]
    · dsimp only
      rw [if_neg (fun h => hin h.1), if_pos hin, zero_sub, norm_neg]
      split_ifs
      · rw [norm_mul]
        exact mul_le_one₀ (h₁ _ (one_le_rep _)) (norm_nonneg _) (h₂ _ (one_le_rep _))
      · simp
  · rw [Finset.sum_boole]
    exact_mod_cast card_bad_le H d

end CircleMethod

open CircleMethod

/-! ### Lemma 3.6 with arbitrary coefficients and residue classes -/

/-- **Lemma 3.6** of `arXiv:1509.05422` (circle method estimate) for arbitrary unimodular
coefficients `c p` and residue classes `r p` modulo `a`.  `Ξ` is any set of frequencies outside
of which the exponential sum is at most `ε² / log H`. -/
theorem circle_method_general (a : ℕ) (h : ℤ) (ha : 1 ≤ a) (ε : ℝ) (hε : 0 < ε) (H : ℕ)
    (hH : max 2 (4 / ε ^ 4) ≤ (H : ℝ)) (hdvd : a ∣ H)
    (c : ℕ → ℂ) (r : ℕ → ℤ) (hcn : ∀ p ∈ primesPH ε H, ‖c p‖ = 1)
    (x₁ x₂ : ℕ → ℂ)
    (hx₁ : ∀ j : ℕ, 1 ≤ j → ‖x₁ j‖ ≤ 1) (hx₂ : ∀ j : ℕ, 1 ≤ j → ‖x₂ j‖ ≤ 1)
    (Ξ : Finset (ZMod H))
    (hΞ : ∀ η : ZMod a, ∀ ξ : ZMod H, ξ ∉ Ξ →
      ‖∑ p ∈ primesPH ε H, (c p / (p : ℂ)) *
          stdExp (-(((r p + h * p : ℤ) : ℝ) * (η.val : ℝ)) / (a : ℝ)
            - (h : ℝ) * (p : ℝ) * (ξ.val : ℝ) / (H : ℝ))‖ ≤ ε ^ 2 / Real.log H) :
    ‖∑ p ∈ primesPH ε H, (c p / (p : ℂ)) *
        ∑ j ∈ Finset.Icc 1 H,
          if (1 ≤ (j : ℤ) + (p : ℤ) * h ∧ (j : ℤ) + (p : ℤ) * h ≤ (H : ℤ)) ∧
              Int.ModEq (a : ℤ) (j : ℤ) (r p)
          then x₁ j * x₂ (((j : ℤ) + (p : ℤ) * h).toNat)
          else 0‖ ≤
      (2 * Real.log 4 * (h.natAbs : ℝ) + 4 * Real.log 4 + 1) *
        (ε ^ 2 + ∑ ξ ∈ Ξ, (1 / (H : ℝ)) * ‖∑ j ∈ Finset.Icc 1 H,
            x₁ j * stdExp (-(j : ℝ) * (ξ.val : ℝ) / (H : ℝ))‖) *
        (H : ℝ) / Real.log (H : ℝ) := by
  have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hH2r : (2 : ℝ) ≤ H := le_trans (le_max_left _ _) hH
  have hH2 : 2 ≤ H := by exact_mod_cast hH2r
  haveI : NeZero H := ⟨by omega⟩
  haveI : NeZero a := ⟨by omega⟩
  have hHpos : (0 : ℝ) < H := by linarith
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hL : 0 < Real.log H := Real.log_pos (by linarith)
  obtain ⟨hcard, hrec⟩ := primesPH_bounds ε hε H hH2 (le_trans (le_max_right _ _) hH)
  have hprime : ∀ p ∈ primesPH ε H, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hc : ∀ p ∈ primesPH ε H, ‖c p / (p : ℂ)‖ = 1 / (p : ℝ) := by
    intro p hp
    rw [norm_div, hcn p hp, Complex.norm_natCast]
  set f₁ : ZMod H → ℂ := fun x => x₁ (rep x) with hf₁
  set f₂ : ZMod H → ℂ := fun x => x₂ (rep x) with hf₂
  have hf1 : ∀ m, ‖f₁ m‖ ≤ 1 := fun m => hx₁ _ (one_le_rep m)
  have hf2 : ∀ m, ‖f₂ m‖ ≤ 1 := fun m => hx₂ _ (one_le_rep m)
  set T : ℕ → ℂ := fun p => ∑ j ∈ Finset.Icc 1 H,
      if (1 ≤ (j : ℤ) + (p : ℤ) * h ∧ (j : ℤ) + (p : ℤ) * h ≤ (H : ℤ)) ∧
          Int.ModEq (a : ℤ) (j : ℤ) (r p)
      then x₁ j * x₂ (((j : ℤ) + (p : ℤ) * h).toNat) else 0 with hT
  set P : ℕ → ℂ := fun p => ∑ x : ZMod H,
      if ZMod.castHom hdvd (ZMod a) x = ((r p : ℤ) : ZMod a)
      then f₁ x * f₂ (x + (((p : ℤ) * h : ℤ) : ZMod H)) else 0 with hP
  -- boundary error
  have hTP : ∀ p : ℕ, ‖T p - P p‖ ≤ (p : ℝ) * (h.natAbs : ℝ) := by
    intro p
    have e : P p = ∑ j ∈ Finset.Icc 1 H,
        if Int.ModEq (a : ℤ) (j : ℤ) (r p)
        then x₁ (rep ((j : ℕ) : ZMod H)) *
          x₂ (rep (((j : ℕ) : ZMod H) + ((((p : ℤ) * h : ℤ)) : ZMod H)))
        else 0 := by
      simp only [hP]
      rw [← sum_Icc_eq_sum_zmod]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine if_congr ?_ rfl rfl
      rw [map_natCast, ← ZMod.intCast_eq_intCast_iff, Int.cast_natCast]
    rw [e]
    refine (norm_truncated_sub_periodic_le a (r p) ((p : ℤ) * h) x₁ x₂ hx₁ hx₂).trans ?_
    rw [Int.natAbs_mul, Int.natAbs_ofNat, Nat.cast_mul]
  have herr : ‖∑ p ∈ primesPH ε H, (c p / (p : ℂ)) * (T p - P p)‖
      ≤ ((primesPH ε H).card : ℝ) * (h.natAbs : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    have h1 := Finset.sum_le_card_nsmul (primesPH ε H)
      (fun p => ‖(c p / (p : ℂ)) * (T p - P p)‖) (h.natAbs : ℝ) (fun p hp => by
        have hp0 : (0 : ℝ) < p := by exact_mod_cast (hprime p hp).pos
        dsimp only
        rw [norm_mul, hc p hp]
        refine (mul_le_mul_of_nonneg_left (hTP p) (by positivity)).trans (le_of_eq ?_)
        field_simp)
    rwa [nsmul_eq_mul] at h1
  -- main term
  set E : ZMod a → ZMod H → ℂ := fun η ξ => ∑ p ∈ primesPH ε H, (c p / (p : ℂ)) *
      stdExp (-(((r p + h * p : ℤ) : ℝ) * (η.val : ℝ)) / (a : ℝ)
        - (h : ℝ) * (p : ℝ) * (ξ.val : ℝ) / (H : ℝ)) with hE
  have hchar : ∀ (p : ℕ) (η : ZMod a) (ξ : ZMod H),
      ZMod.stdAddChar (-(η * ((r p : ℤ) : ZMod a))) *
        ZMod.stdAddChar (-((((p : ℤ) * h : ℤ) : ZMod H) * (ξ + shiftH (H := H) a η)))
        = stdExp (-(((r p + h * p : ℤ) : ℝ) * (η.val : ℝ)) / (a : ℝ)
            - (h : ℝ) * (p : ℝ) * (ξ.val : ℝ) / (H : ℝ)) := by
    intro p η ξ
    have e1 : -(η * ((r p : ℤ) : ZMod a))
        = ((-((η.val : ℤ) * r p) : ℤ) : ZMod a) := by
      rw [Int.cast_neg, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    have e2 : -((((p : ℤ) * h : ℤ) : ZMod H) * (ξ + shiftH (H := H) a η))
        = ((-((p : ℤ) * h * ((ξ.val : ℤ) + ((η.val * (H / a) : ℕ) : ℤ))) : ℤ) : ZMod H) := by
      unfold shiftH
      simp only [Int.cast_neg, Int.cast_mul, Int.cast_add, Int.cast_natCast,
        ZMod.natCast_zmod_val]
    rw [e1, e2, stdAddChar_intCast, stdAddChar_intCast, stdExp_add]
    congr 1
    have haR' : (a : ℝ) ≠ 0 := haR.ne'
    have hHR' : (H : ℝ) ≠ 0 := hHpos.ne'
    push_cast [Nat.cast_div hdvd haR']
    field_simp
    ring
  have hmain : ∑ p ∈ primesPH ε H, (c p / (p : ℂ)) * P p
      = ((H : ℂ) / (a : ℂ)) * ∑ η : ZMod a,
          ∑ ξ : ZMod H, fcoeff f₁ ξ * fcoeff f₂ (-(ξ + shiftH (H := H) a η)) * E η ξ := by
    have e : ∀ p : ℕ, (c p / (p : ℂ)) * P p = ((H : ℂ) / (a : ℂ)) * ∑ η : ZMod a,
          ∑ ξ : ZMod H, fcoeff f₁ ξ * fcoeff f₂ (-(ξ + shiftH (H := H) a η)) *
            ((c p / (p : ℂ)) *
              stdExp (-(((r p + h * p : ℤ) : ℝ) * (η.val : ℝ)) / (a : ℝ)
                - (h : ℝ) * (p : ℝ) * (ξ.val : ℝ) / (H : ℝ))) := by
      intro p
      simp only [hP]
      rw [periodic_fourier a hdvd f₁ f₂ (r p), mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun η _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [← hchar p η ξ]
      ring
    simp only [e, hE, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun η _ => ?_
    exact Finset.sum_comm
  have hEbound : ∀ η ξ, ‖E η ξ‖ ≤ 4 * Real.log 4 / Real.log H := by
    intro η ξ
    refine le_trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => le_of_eq ?_)) hrec
    rw [norm_mul, hc p hp, norm_stdExp, mul_one]
  set W : ℝ := ∑ ξ ∈ Ξ, ‖fcoeff f₁ ξ‖ with hW
  have hinner : ∀ η : ZMod a,
      ‖∑ ξ : ZMod H, fcoeff f₁ ξ * fcoeff f₂ (-(ξ + shiftH (H := H) a η)) * E η ξ‖
        ≤ ε ^ 2 / Real.log H + 4 * Real.log 4 / Real.log H * W := by
    intro η
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ ξ : ZMod H,
        ‖fcoeff f₁ ξ * fcoeff f₂ (-(ξ + shiftH (H := H) a η)) * E η ξ‖
          ≤ ε ^ 2 / Real.log H *
              (‖fcoeff f₁ ξ‖ * ‖fcoeff f₂ (-(ξ + shiftH (H := H) a η))‖)
            + (if ξ ∈ Ξ then 4 * Real.log 4 / Real.log H * ‖fcoeff f₁ ξ‖ else 0) := by
      intro ξ
      rw [norm_mul, norm_mul]
      have n1 := norm_nonneg (fcoeff f₁ ξ)
      have n2 := norm_nonneg (fcoeff f₂ (-(ξ + shiftH (H := H) a η)))
      have hε' : 0 ≤ ε ^ 2 / Real.log H := by positivity
      split_ifs with hξ
      · have h1 : ‖fcoeff f₁ ξ‖ * ‖fcoeff f₂ (-(ξ + shiftH (H := H) a η))‖ * ‖E η ξ‖
            ≤ ‖fcoeff f₁ ξ‖ * 1 * (4 * Real.log 4 / Real.log H) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (norm_fcoeff_le f₂ hf2 _) n1) (hEbound _ _)
            (norm_nonneg _) (by positivity)
        have h2 : 0 ≤ ε ^ 2 / Real.log H *
            (‖fcoeff f₁ ξ‖ * ‖fcoeff f₂ (-(ξ + shiftH (H := H) a η))‖) := by positivity
        linarith
      · rw [add_zero, mul_comm (ε ^ 2 / Real.log H)]
        exact mul_le_mul_of_nonneg_left (hΞ η ξ hξ) (mul_nonneg n1 n2)
    refine (Finset.sum_le_sum fun ξ _ => hterm ξ).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter,
      ← Finset.mul_sum]
    refine add_le_add ?_ le_rfl
    have h1 := sum_norm_fcoeff_mul_le f₁ f₂ hf1 hf2 (shiftH (H := H) a η)
    have hε' : 0 ≤ ε ^ 2 / Real.log H := by positivity
    exact (mul_le_mul_of_nonneg_left h1 hε').trans (le_of_eq (mul_one _))
  have hmainle : ‖∑ p ∈ primesPH ε H, (c p / (p : ℂ)) * P p‖
      ≤ (H : ℝ) / Real.log H * (ε ^ 2 + 4 * Real.log 4 * W) := by
    rw [hmain, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
    have h1 : ‖∑ η : ZMod a,
          ∑ ξ : ZMod H, fcoeff f₁ ξ * fcoeff f₂ (-(ξ + shiftH (H := H) a η)) * E η ξ‖
        ≤ (a : ℝ) * (ε ^ 2 / Real.log H + 4 * Real.log 4 / Real.log H * W) := by
      refine (norm_sum_le _ _).trans ?_
      have h2 := Finset.sum_le_card_nsmul Finset.univ (fun η : ZMod a =>
          ‖∑ ξ : ZMod H, fcoeff f₁ ξ * fcoeff f₂ (-(ξ + shiftH (H := H) a η)) * E η ξ‖)
          (ε ^ 2 / Real.log H + 4 * Real.log 4 / Real.log H * W) (fun η _ => hinner η)
      rw [Finset.card_univ, ZMod.card, nsmul_eq_mul] at h2
      exact h2
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq ?_)
    have haR' : (a : ℝ) ≠ 0 := haR.ne'
    field_simp
    ring
  -- assembly
  have hsplit : ∑ p ∈ primesPH ε H, (c p / (p : ℂ)) * T p
      = ∑ p ∈ primesPH ε H, (c p / (p : ℂ)) * (T p - P p)
        + ∑ p ∈ primesPH ε H, (c p / (p : ℂ)) * P p := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  have hWeq : ∑ ξ ∈ Ξ, (1 / (H : ℝ)) * ‖∑ j ∈ Finset.Icc 1 H,
        x₁ j * stdExp (-(j : ℝ) * (ξ.val : ℝ) / (H : ℝ))‖ = W := by
    refine Finset.sum_congr rfl fun ξ _ => ?_
    have e : ∑ j ∈ Finset.Icc 1 H, x₁ j * stdExp (-(j : ℝ) * (ξ.val : ℝ) / (H : ℝ))
        = ∑ m : ZMod H, f₁ m * ZMod.stdAddChar (-(ξ * m)) := by
      rw [← sum_Icc_eq_sum_zmod]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_Icc] at hj
      have e1 : -(ξ * ((j : ℕ) : ZMod H)) = ((-((ξ.val : ℤ) * (j : ℤ)) : ℤ) : ZMod H) := by
        rw [Int.cast_neg, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val]
      simp only [hf₁]
      rw [rep_natCast hj.1 hj.2, e1, stdAddChar_intCast]
      congr 2
      push_cast
      ring
    rw [e, fcoeff, norm_mul, norm_inv, Complex.norm_natCast, one_div]
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun _ _ => norm_nonneg _
  show ‖∑ p ∈ primesPH ε H, (c p / (p : ℂ)) * T p‖ ≤ _
  rw [hsplit, hWeq]
  refine (norm_add_le _ _).trans ((add_le_add herr hmainle).trans ?_)
  have hbd : ((primesPH ε H).card : ℝ) * (h.natAbs : ℝ)
      ≤ (H : ℝ) / Real.log H * (2 * Real.log 4 * (h.natAbs : ℝ) * ε ^ 2) := by
    have h1 : ((primesPH ε H).card : ℝ) ≤ 2 * Real.log 4 * (ε ^ 2 * H) / Real.log H := by
      rw [le_div_iff₀ hL]
      exact hcard
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (le_of_eq ?_)
    ring
  have hfinal : (H : ℝ) / Real.log H * (2 * Real.log 4 * (h.natAbs : ℝ) * ε ^ 2)
        + (H : ℝ) / Real.log H * (ε ^ 2 + 4 * Real.log 4 * W)
      ≤ (2 * Real.log 4 * (h.natAbs : ℝ) + 4 * Real.log 4 + 1) * (ε ^ 2 + W) *
          (H : ℝ) / Real.log H := by
    have hq : 0 ≤ (H : ℝ) / Real.log H := by positivity
    have e : (2 * Real.log 4 * (h.natAbs : ℝ) + 4 * Real.log 4 + 1) * (ε ^ 2 + W) *
          (H : ℝ) / Real.log H
        = (H : ℝ) / Real.log H *
          ((2 * Real.log 4 * (h.natAbs : ℝ) + 4 * Real.log 4 + 1) * (ε ^ 2 + W)) := by ring
    rw [e, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hq
    have k1 : 0 ≤ 2 * Real.log 4 * (h.natAbs : ℝ) * W := by positivity
    have k2 : 0 ≤ 4 * Real.log 4 * ε ^ 2 := by positivity
    nlinarith
  exact (add_le_add hbd le_rfl).trans hfinal

/-! ### The two residue classes of interest -/

/-- Outside `XiH a b h` the sum `S_H` is small at every frequency `-(b+h)η/a - hξ/H`. -/
lemma norm_SH_lt_of_not_mem_XiH (a : ℕ) (b h : ℤ) (ε : ℝ) (H : ℕ) [NeZero H] (g₁ g₂ : ℕ → ℂ)
    (η : ZMod a) (ξ : ZMod H) (hξ : ξ ∉ XiH a b h ε H g₁ g₂) :
    ‖SH ε H g₁ g₂ (-(((b + h : ℤ) : ℝ) * ((η.val : ℕ) : ℝ)) / (a : ℝ)
        - (h : ℝ) * ((ξ.val : ℕ) : ℝ) / (H : ℝ))‖ < ε ^ 2 / Real.log H := by
  by_contra hcon
  push_neg at hcon
  refine hξ ?_
  rw [XiH, Finset.mem_image]
  refine ⟨ξ.val, ?_, ZMod.natCast_zmod_val ξ⟩
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_range.mpr (ZMod.val_lt ξ), η, hcon⟩

/-- Lemma 3.6 as in `arXiv:1509.05422`: the residue class is `p * b`, and the exceptional set is
`XiH a b h`.  (The paper's coefficients are the conjugates `conj (g₁ p * g₂ p)`; apply this to
the conjugated functions.) -/
theorem circle_method_dilated (a : ℕ) (b h : ℤ) (ha : 1 ≤ a) (ε : ℝ) (hε : 0 < ε) (H : ℕ)
    (hH : max 2 (4 / ε ^ 4) ≤ (H : ℝ)) (hdvd : a ∣ H)
    (g₁ g₂ : ℕ → ℂ)
    (hg₁ : ∀ n : ℕ, 1 ≤ n → ‖g₁ n‖ = 1) (hg₂ : ∀ n : ℕ, 1 ≤ n → ‖g₂ n‖ = 1)
    (x₁ x₂ : ℕ → ℂ)
    (hx₁ : ∀ j : ℕ, 1 ≤ j → ‖x₁ j‖ ≤ 1) (hx₂ : ∀ j : ℕ, 1 ≤ j → ‖x₂ j‖ ≤ 1) :
    ‖∑ p ∈ primesPH ε H, ((g₁ p * g₂ p) / (p : ℂ)) *
        ∑ j ∈ Finset.Icc 1 H,
          if (1 ≤ (j : ℤ) + (p : ℤ) * h ∧ (j : ℤ) + (p : ℤ) * h ≤ (H : ℤ)) ∧
              Int.ModEq (a : ℤ) (j : ℤ) ((p : ℤ) * b)
          then x₁ j * x₂ (((j : ℤ) + (p : ℤ) * h).toNat)
          else 0‖ ≤
      (2 * Real.log 4 * (h.natAbs : ℝ) + 4 * Real.log 4 + 1) *
        (ε ^ 2 + ∑ ξ ∈ XiH a b h ε H g₁ g₂, (1 / (H : ℝ)) * ‖∑ j ∈ Finset.Icc 1 H,
            x₁ j * stdExp (-(j : ℝ) * (ξ.val : ℝ) / (H : ℝ))‖) *
        (H : ℝ) / Real.log (H : ℝ) := by
  have hH2r : (2 : ℝ) ≤ H := le_trans (le_max_left _ _) hH
  have hH2 : 2 ≤ H := by exact_mod_cast hH2r
  haveI : NeZero H := ⟨by omega⟩
  refine circle_method_general a h ha ε hε H hH hdvd (fun p => g₁ p * g₂ p)
    (fun p => (p : ℤ) * b) (fun p hp => ?_) x₁ x₂ hx₁ hx₂ _ (fun η ξ hξ => ?_)
  · have h1 : 1 ≤ p := (Finset.mem_filter.mp hp).2.one_lt.le
    rw [norm_mul, hg₁ p h1, hg₂ p h1, mul_one]
  · have e : ∑ p ∈ primesPH ε H, ((g₁ p * g₂ p) / (p : ℂ)) *
          stdExp (-((((p : ℤ) * b + h * p : ℤ) : ℝ) * (η.val : ℝ)) / (a : ℝ)
            - (h : ℝ) * (p : ℝ) * (ξ.val : ℝ) / (H : ℝ))
        = SH ε H g₁ g₂ (-(((b + h : ℤ) : ℝ) * ((η.val : ℕ) : ℝ)) / (a : ℝ)
            - (h : ℝ) * ((ξ.val : ℕ) : ℝ) / (H : ℝ)) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      congr 2
      push_cast
      ring
    rw [e]
    exact (norm_SH_lt_of_not_mem_XiH a b h ε H g₁ g₂ η ξ hξ).le

/-- The same estimate for the residue class `b` (independent of `p`), with exceptional set
`XiH a 0 h`. -/
theorem circle_method_fixed_residue (a : ℕ) (b h : ℤ) (ha : 1 ≤ a) (ε : ℝ) (hε : 0 < ε) (H : ℕ)
    (hH : max 2 (4 / ε ^ 4) ≤ (H : ℝ)) (hdvd : a ∣ H)
    (g₁ g₂ : ℕ → ℂ)
    (hg₁ : ∀ n : ℕ, 1 ≤ n → ‖g₁ n‖ = 1) (hg₂ : ∀ n : ℕ, 1 ≤ n → ‖g₂ n‖ = 1)
    (x₁ x₂ : ℕ → ℂ)
    (hx₁ : ∀ j : ℕ, 1 ≤ j → ‖x₁ j‖ ≤ 1) (hx₂ : ∀ j : ℕ, 1 ≤ j → ‖x₂ j‖ ≤ 1) :
    ‖∑ p ∈ primesPH ε H, ((g₁ p * g₂ p) / (p : ℂ)) *
        ∑ j ∈ Finset.Icc 1 H,
          if (1 ≤ (j : ℤ) + (p : ℤ) * h ∧ (j : ℤ) + (p : ℤ) * h ≤ (H : ℤ)) ∧
              Int.ModEq (a : ℤ) (j : ℤ) b
          then x₁ j * x₂ (((j : ℤ) + (p : ℤ) * h).toNat)
          else 0‖ ≤
      (2 * Real.log 4 * (h.natAbs : ℝ) + 4 * Real.log 4 + 1) *
        (ε ^ 2 + ∑ ξ ∈ XiH a 0 h ε H g₁ g₂, (1 / (H : ℝ)) * ‖∑ j ∈ Finset.Icc 1 H,
            x₁ j * stdExp (-(j : ℝ) * (ξ.val : ℝ) / (H : ℝ))‖) *
        (H : ℝ) / Real.log (H : ℝ) := by
  have hH2r : (2 : ℝ) ≤ H := le_trans (le_max_left _ _) hH
  have hH2 : 2 ≤ H := by exact_mod_cast hH2r
  haveI : NeZero H := ⟨by omega⟩
  refine circle_method_general a h ha ε hε H hH hdvd (fun p => g₁ p * g₂ p)
    (fun _ => b) (fun p hp => ?_) x₁ x₂ hx₁ hx₂ _ (fun η ξ hξ => ?_)
  · have h1 : 1 ≤ p := (Finset.mem_filter.mp hp).2.one_lt.le
    rw [norm_mul, hg₁ p h1, hg₂ p h1, mul_one]
  · have e : ∑ p ∈ primesPH ε H, ((g₁ p * g₂ p) / (p : ℂ)) *
          stdExp (-(((b + h * p : ℤ) : ℝ) * (η.val : ℝ)) / (a : ℝ)
            - (h : ℝ) * (p : ℝ) * (ξ.val : ℝ) / (H : ℝ))
        = stdExp (-((b : ℝ) * (η.val : ℝ)) / (a : ℝ)) *
          SH ε H g₁ g₂ (-(((0 + h : ℤ) : ℝ) * ((η.val : ℕ) : ℝ)) / (a : ℝ)
            - (h : ℝ) * ((ξ.val : ℕ) : ℝ) / (H : ℝ)) := by
      rw [SH, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [mul_left_comm, stdExp_add]
      congr 2
      push_cast
      ring
    rw [e, norm_mul, norm_stdExp, one_mul]
    exact (norm_SH_lt_of_not_mem_XiH a 0 h ε H g₁ g₂ η ξ hξ).le

/-! ### The card target -/

/-- **Lemma 3.6** of `arXiv:1509.05422`, in the form of `CircleMethodStatement`. -/
theorem circle_method : CircleMethodStatement := by
  intro a b h ha _hh
  have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  refine ⟨2 * Real.log 4 * (h.natAbs : ℝ) + 4 * Real.log 4 + 1, by positivity,
    fun ε hε => ?_⟩
  refine ⟨max 2 (4 / ε ^ 4), le_trans (by norm_num) (le_max_left _ _), ?_⟩
  intro H hH hdvd g₁ g₂ hg₁ hg₂ x₁ x₂ hx₁ hx₂
  rw [Finset.mul_sum]
  exact circle_method_dilated a b h ha ε hε H hH hdvd g₁ g₂ hg₁ hg₂ x₁ x₂ hx₁ hx₂

end ErdosDiscrepancy.Impl.LogAveragedElliott
