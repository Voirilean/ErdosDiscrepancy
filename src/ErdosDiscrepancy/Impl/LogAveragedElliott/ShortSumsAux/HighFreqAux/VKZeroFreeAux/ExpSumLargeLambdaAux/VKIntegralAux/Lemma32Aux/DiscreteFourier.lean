import Mathlib

/-!
# Discrete Fourier toolkit for Ford's Lemma 3.2, step 3 (card `FIX_M02D6C2A1CAE_S34B_FOURIER`)

This module is part B of 2 of the auxiliary API for card `FIX_M02D6C2A1CAE_S34B`
(Ford, *Vinogradov's integral and bounds for the Riemann zeta function*,
Proc. London Math. Soc. 85 (2002), arXiv:1910.08209, Lemma 3.2 and its proof,
pp. 14-18; the step treated here is pp. 15-16).  Part A is
`FIX_M02D6C2A1CAE_S34B_NEWTON` (`Lemma32Aux/NewtonFibre.lean`).

Ford's step 3 integrates over the torus `T^k` with the Haar measure.  For the
*finite* counts `S_3(p)`, `S_4(c,p)` of Lemma 3.2 the Haar measure is replaced by
the normalised average over `tau ∈ Finset.range N`, which is legitimate as soon as
`N` exceeds twice every integer occurring in the equations; the content of this file
is exactly that dictionary:

* `VKExp N m = exp (2 * pi * I * m / N)`, the `N`-th roots of unity;
* `vkExp_add`, `vkExp_norm`, `vkExp_eq_one_iff`, `vkExp_orthogonality_zero`,
  `vkExp_orthogonality`: the root-of-unity filter (character orthogonality);
* `vk_parseval`: discrete Parseval for `f : Int -> Complex` supported in
  `{-B, ..., B}` with `2 * B < N`;
* `vk_indicator`: the indicator-function form of the root-of-unity filter;
* `vk_amgm_real`, `vk_amgm_complex`: the AM-GM inequality in the form used in
  Ford's step (4).

Only `Mathlib` is imported; `Targets.*` is never imported.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedVariables false

noncomputable section

open scoped BigOperators
open Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-- `e_N(m) = exp (2 pi i m / N)`. -/
noncomputable def VKExp (N : Nat) (m : Int) : Complex :=
  Complex.exp (2 * Real.pi * Complex.I * ((m : Complex) / (N : Complex)))

theorem vkExp_add (N : Nat) (a b : Int) : VKExp N (a + b) = VKExp N a * VKExp N b := by
  unfold VKExp
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem vkExp_norm (N : Nat) (m : Int) : Complex.abs (VKExp N m) = 1 := by
  have h : VKExp N m = Complex.exp ((2 * Real.pi * ((m : Real) / (N : Real)) : Real) * Complex.I) := by
    unfold VKExp
    congr 1
    push_cast
    ring
  rw [h, ← Complex.norm_eq_abs, Complex.norm_exp_ofReal_mul_I]

theorem vkExp_eq_one_iff (N : Nat) (m : Int) (hN : 0 < N) (hm : Int.natAbs m < N) :
    VKExp N m = 1 <-> m = 0 := by
  constructor
  · intro h
    rw [VKExp, Complex.exp_eq_one_iff] at h
    obtain ⟨n, hn⟩ := h
    have hNc : (N : Complex) ≠ 0 := by
      exact_mod_cast (Nat.pos_iff_ne_zero.mp hN)
    have h1 : (m : Complex) / (N : Complex) = (n : Complex) := by
      apply mul_left_cancel₀ Complex.two_pi_I_ne_zero
      rw [hn]
      ring
    have h2 : (m : Complex) = (n : Complex) * (N : Complex) := by
      calc (m : Complex) = ((m : Complex) / (N : Complex)) * (N : Complex) := by
            field_simp
        _ = (n : Complex) * (N : Complex) := by rw [h1]
    have h3 : m = n * (N : Int) := by
      exact_mod_cast h2
    have hnat : Int.natAbs m = Int.natAbs n * N := by
      rw [h3, Int.natAbs_mul, Int.natAbs_ofNat]
    have hlt : N * Int.natAbs n < N * 1 := by
      rw [Nat.mul_one, Nat.mul_comm N (Int.natAbs n), ← hnat]
      exact hm
    have hnlt : Int.natAbs n < 1 := Nat.lt_of_mul_lt_mul_left hlt
    have hn0 : n = 0 := Int.natAbs_eq_zero.mp (Nat.lt_one_iff.mp hnlt)
    rw [h3, hn0]
    simp
  · intro h
    rw [h]
    simp [VKExp]

theorem vkExp_orthogonality_zero (N : Nat) (hN : 0 < N) :
    (∑ tau ∈ Finset.range N, VKExp N ((tau : Int) * 0)) = (N : Complex) := by
  simp [VKExp]

theorem vkExp_orthogonality (N : Nat) (hN : 0 < N) (m : Int) (hm : m != 0)
    (hmN : Int.natAbs m < N) :
    (∑ tau ∈ Finset.range N, VKExp N ((tau : Int) * m)) = 0 := by
  have hm' : m ≠ 0 := by simpa using hm
  have hpow : ∀ tau : Nat, VKExp N ((tau : Int) * m) = (VKExp N m) ^ tau := by
    intro tau
    unfold VKExp
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [Finset.sum_congr rfl (fun tau _ => hpow tau)]
  have hne : VKExp N m ≠ 1 := by
    intro h
    exact hm' ((vkExp_eq_one_iff N m hN hmN).mp h)
  have hNc : (N : Complex) ≠ 0 := by
    exact_mod_cast (Nat.pos_iff_ne_zero.mp hN)
  have hrN : (VKExp N m) ^ N = 1 := by
    rw [← hpow N]
    unfold VKExp
    rw [Complex.exp_eq_one_iff]
    refine ⟨m, ?_⟩
    push_cast
    field_simp
    ring
  rw [geom_sum_eq hne N, hrN]
  simp

/-- Discrete Parseval for `f : Int -> Complex` supported in `{-B, ..., B}` with `2 * B < N`. -/
theorem vk_parseval (N B : Nat) (hB : 2 * B < N) (f : Int -> Complex)
    (hf : forall m, f m != 0 -> Int.natAbs m <= B) :
    (∑ tau ∈ Finset.range N,
        Complex.abs (∑ m ∈ Finset.Icc (-(B : Int)) B, f m * VKExp N ((tau : Int) * m)) ^ 2
      = (N : Complex) * ∑ m ∈ Finset.Icc (-(B : Int)) B, Complex.abs (f m) ^ 2) := by
  classical
  have hN : 0 < N := by omega
  have hstar : ∀ x : Int, star (VKExp N x) = VKExp N (-x) := by
    intro x
    have hnorm : ‖VKExp N x‖ = 1 := by
      rw [Complex.norm_eq_abs]
      exact vkExp_norm N x
    rw [Complex.star_def, ← Complex.inv_eq_conj hnorm]
    have hmul : VKExp N (-x) * VKExp N x = 1 := by
      rw [← vkExp_add, neg_add_cancel]
      simp [VKExp]
    exact inv_eq_of_mul_eq_one_left hmul
  have hsq : ∀ z : Complex, ((Complex.abs z ^ 2 : Real) : Complex) = z * star z := by
    intro z
    rw [Complex.sq_abs, ← Complex.mul_conj z, Complex.star_def]
  have hτ : ∀ tau : Nat,
      (∑ m ∈ Finset.Icc (-(B : Int)) B, f m * VKExp N ((tau : Int) * m)) *
          star (∑ m ∈ Finset.Icc (-(B : Int)) B, f m * VKExp N ((tau : Int) * m))
        = ∑ m ∈ Finset.Icc (-(B : Int)) B, ∑ m' ∈ Finset.Icc (-(B : Int)) B,
            f m * star (f m') * VKExp N ((tau : Int) * (m - m')) := by
    intro tau
    rw [star_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun m' _ => ?_))
    rw [star_mul', hstar]
    have hadd : VKExp N ((tau : Int) * m) * VKExp N (-((tau : Int) * m')) =
        VKExp N ((tau : Int) * (m - m')) := by
      rw [← vkExp_add]
      congr 1
      ring
    rw [← hadd]
    ring
  have hinner : ∀ m ∈ Finset.Icc (-(B : Int)) B, ∀ m' ∈ Finset.Icc (-(B : Int)) B,
      ∑ tau ∈ Finset.range N, VKExp N ((tau : Int) * (m - m'))
        = if m = m' then (N : Complex) else 0 := by
    intro m hm m' hm'
    by_cases hmm : m = m'
    · subst hmm
      simpa using vkExp_orthogonality_zero N hN
    · rw [if_neg hmm]
      have hb : Int.natAbs m ≤ B := by
        have hm2 := hm
        rw [Finset.mem_Icc] at hm2
        rcases Int.natAbs_eq m with h | h
        · have h2 : (m.natAbs : Int) ≤ (B : Int) := by rw [← h]; exact hm2.2
          exact_mod_cast h2
        · have h' : -(B : Int) ≤ -(m.natAbs : Int) := by rw [← h]; exact hm2.1
          have h2 : (m.natAbs : Int) ≤ (B : Int) := by omega
          exact_mod_cast h2
      have hb' : Int.natAbs m' ≤ B := by
        have hm2 := hm'
        rw [Finset.mem_Icc] at hm2
        rcases Int.natAbs_eq m' with h | h
        · have h2 : (m'.natAbs : Int) ≤ (B : Int) := by rw [← h]; exact hm2.2
          exact_mod_cast h2
        · have h' : -(B : Int) ≤ -(m'.natAbs : Int) := by rw [← h]; exact hm2.1
          have h2 : (m'.natAbs : Int) ≤ (B : Int) := by omega
          exact_mod_cast h2
      have hle : Int.natAbs (m - m') ≤ 2 * B := by
        calc Int.natAbs (m - m') ≤ Int.natAbs m + Int.natAbs m' := Int.natAbs_sub_le m m'
          _ ≤ B + B := Nat.add_le_add hb hb'
          _ = 2 * B := by ring
      have hlt : Int.natAbs (m - m') < N := lt_of_le_of_lt hle hB
      have hne0 : m - m' ≠ 0 := sub_ne_zero.mpr hmm
      have hne : (m - m') != 0 := by simpa using hne0
      exact vkExp_orthogonality N hN (m - m') hne hlt
  have hmain : ∑ tau ∈ Finset.range N,
        (∑ m ∈ Finset.Icc (-(B : Int)) B, f m * VKExp N ((tau : Int) * m)) *
          star (∑ m ∈ Finset.Icc (-(B : Int)) B, f m * VKExp N ((tau : Int) * m))
      = (N : Complex) * ∑ m ∈ Finset.Icc (-(B : Int)) B, f m * star (f m) := by
    rw [Finset.sum_congr rfl (fun tau _ => hτ tau)]
    calc ∑ tau ∈ Finset.range N, ∑ m ∈ Finset.Icc (-(B : Int)) B,
          ∑ m' ∈ Finset.Icc (-(B : Int)) B,
            f m * star (f m') * VKExp N ((tau : Int) * (m - m'))
        = ∑ m ∈ Finset.Icc (-(B : Int)) B, ∑ tau ∈ Finset.range N,
            ∑ m' ∈ Finset.Icc (-(B : Int)) B,
              f m * star (f m') * VKExp N ((tau : Int) * (m - m')) := Finset.sum_comm
      _ = ∑ m ∈ Finset.Icc (-(B : Int)) B, ∑ m' ∈ Finset.Icc (-(B : Int)) B,
            ∑ tau ∈ Finset.range N,
              f m * star (f m') * VKExp N ((tau : Int) * (m - m')) := by
            refine Finset.sum_congr rfl (fun m _ => Finset.sum_comm)
      _ = ∑ m ∈ Finset.Icc (-(B : Int)) B, ∑ m' ∈ Finset.Icc (-(B : Int)) B,
            f m * star (f m') * ∑ tau ∈ Finset.range N, VKExp N ((tau : Int) * (m - m')) := by
            refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun m' _ => ?_))
            rw [Finset.mul_sum]
      _ = ∑ m ∈ Finset.Icc (-(B : Int)) B, ∑ m' ∈ Finset.Icc (-(B : Int)) B,
            f m * star (f m') * (if m = m' then (N : Complex) else 0) := by
            refine Finset.sum_congr rfl (fun m hm => Finset.sum_congr rfl (fun m' hm' => ?_))
            rw [hinner m hm m' hm']
      _ = ∑ m ∈ Finset.Icc (-(B : Int)) B, f m * star (f m) * (N : Complex) := by
            refine Finset.sum_congr rfl (fun m hm => ?_)
            rw [Finset.sum_eq_single m]
            · simp
            · intro m' hm' hne
              rw [if_neg (Ne.symm hne)]
              ring
            · intro hnot
              exact absurd hm hnot
      _ = (N : Complex) * ∑ m ∈ Finset.Icc (-(B : Int)) B, f m * star (f m) := by
            rw [← Finset.sum_mul]
            ring
  have hL : ((∑ tau ∈ Finset.range N,
        Complex.abs (∑ m ∈ Finset.Icc (-(B : Int)) B, f m * VKExp N ((tau : Int) * m)) ^ 2
          : Real) : Complex)
      = ∑ tau ∈ Finset.range N,
          (∑ m ∈ Finset.Icc (-(B : Int)) B, f m * VKExp N ((tau : Int) * m)) *
            star (∑ m ∈ Finset.Icc (-(B : Int)) B, f m * VKExp N ((tau : Int) * m)) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl (fun tau _ => ?_)
    exact hsq _
  have hR : ((∑ m ∈ Finset.Icc (-(B : Int)) B, Complex.abs (f m) ^ 2 : Real) : Complex)
      = ∑ m ∈ Finset.Icc (-(B : Int)) B, f m * star (f m) := by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl (fun m _ => hsq (f m))
  rw [hL, hR, hmain]

/-- The root-of-unity filter. -/
theorem vk_indicator (N B : Nat) (hB : 2 * B < N) (m : Int) (hm : Int.natAbs m <= B) :
    ((N : Complex)⁻¹ * ∑ tau ∈ Finset.range N, VKExp N ((tau : Int) * m)) =
      if m = 0 then 1 else 0 := by
  have hN : 0 < N := by omega
  have hNc : (N : Complex) ≠ 0 := by
    exact_mod_cast (Nat.pos_iff_ne_zero.mp hN)
  by_cases h : m = 0
  · subst h
    rw [if_pos rfl, vkExp_orthogonality_zero N hN]
    exact inv_mul_cancel₀ hNc
  · rw [if_neg h]
    have hlt : Int.natAbs m < N := by omega
    have hm' : m != 0 := by simpa using h
    rw [vkExp_orthogonality N hN m hm' hlt]
    simp

/-- AM-GM in the form needed for Ford's step (4). -/
theorem vk_amgm_real (s : Nat) (a : Fin s -> Real) (hs : 0 < s) (ha : forall i, 0 <= a i) :
    (∏ i, a i) <= (∑ i, (a i) ^ (s : Nat)) / (s : Real) := by
  have hs' : (s : Real) ≠ 0 := by
    exact_mod_cast (Nat.pos_iff_ne_zero.mp hs)
  have hmem : ∀ i ∈ (Finset.univ : Finset (Fin s)), (0 : Real) ≤ (s : Real)⁻¹ :=
    fun _ _ => by positivity
  have hsum : ∑ i ∈ (Finset.univ : Finset (Fin s)), (s : Real)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ hs'
  have hz : ∀ i ∈ (Finset.univ : Finset (Fin s)), (0 : Real) ≤ (a i) ^ (s : Nat) :=
    fun i _ => pow_nonneg (ha i) s
  have h := Real.geom_mean_le_arith_mean_weighted (s := (Finset.univ : Finset (Fin s)))
    (fun _ => (s : Real)⁻¹) (fun i => (a i) ^ (s : Nat)) hmem hsum hz
  have hL : (∏ i ∈ (Finset.univ : Finset (Fin s)), ((a i) ^ (s : Nat)) ^ ((s : Real)⁻¹))
      = ∏ i : Fin s, a i := by
    refine Finset.prod_congr rfl (fun i _ => ?_)
    exact Real.pow_rpow_inv_natCast (ha i) (Nat.pos_iff_ne_zero.mp hs)
  have hR : (∑ i ∈ (Finset.univ : Finset (Fin s)), (s : Real)⁻¹ * (a i) ^ (s : Nat))
      = (∑ i : Fin s, (a i) ^ (s : Nat)) / (s : Real) := by
    rw [← Finset.mul_sum, div_eq_inv_mul]
  rw [hL, hR] at h
  exact h

theorem vk_amgm_complex (s : Nat) (z : Fin s -> Complex) (hs : 0 < s) :
    (∏ i, Complex.abs (z i) ^ 2) <= (∑ i, Complex.abs (z i) ^ (2 * s)) / (s : Real) := by
  have h := vk_amgm_real s (fun i => Complex.abs (z i) ^ 2) hs (fun i => by positivity)
  simpa only [pow_mul] using h

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
