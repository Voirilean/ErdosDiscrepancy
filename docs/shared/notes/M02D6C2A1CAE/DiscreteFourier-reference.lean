/-!
# Reference implementation of card `FIX_M02D6C2A1CAE_S34B_FOURIER`

This file is a **complete, compiling** (`lake lean`, Lean 4.16.0 / Mathlib) reference
implementation of the module that card `FIX_M02D6C2A1CAE_S34B_FOURIER` asks for, namely
`src/ErdosDiscrepancy/Impl/LogAveragedElliott/ShortSumsAux/HighFreqAux/VKZeroFreeAux/
ExpSumLargeLambdaAux/VKIntegralAux/Lemma32Aux/DiscreteFourier.lean`.
It was developed and verified in the session of card `FIX_M02D6C2A1CAE_S34B` (see
`S3ToS4-proofplan.md` in this directory) and can be pasted verbatim into that module.
It contains no `sorry`/`axiom`/`native_decide` and imports only `Mathlib`.

The declarations are exactly the API required by the card description and its target
`src/Targets/FIX_M02D6C2A1CAE_S34B_FOURIER.lean`:

* `VKExp N m = exp (2 π i m / N)`;
* `vkExp_add`, `vkExp_norm`, `vkExp_eq_one_iff`, `vkExp_orthogonality_zero`,
  `vkExp_orthogonality` (root-of-unity filter), `vk_parseval` (discrete Parseval for
  `f : ℤ → ℂ` supported in `{-B,…,B}` with `2 * B < N`), `vk_indicator`,
  `vk_amgm_real`, `vk_amgm_complex`.

These are the finite substitutes for Ford's integrals over `T^k` in step 3 of the proof
of Lemma 3.2 (arXiv:1910.08209, pp. 15-16): the normalised average over
`τ ∈ Finset.range N` replaces the Haar measure as soon as `N` exceeds twice every
integer occurring in the equations.

Notes on the implementation (Mathlib names that matter):
`Complex.abs_exp`, `Real.exp_eq_one_iff`, `Complex.exp_eq_one_iff`, `Complex.exp_nat_mul`,
`Complex.exp_conj`, `Complex.conj_ofReal`, `Complex.conj_I`, `Complex.ofReal_mul`,
`Complex.ofReal_div`, `Complex.ofReal_neg`, `Complex.ofReal_pow`, `Complex.ofReal_ofNat`,
`Complex.ofReal_add`, `Complex.sq_abs`, `Complex.mul_conj`,
`Real.geom_mean_le_arith_mean`, `Finset.sum_mul_sum`, `Finset.sum_comm`, `Finset.mul_sum`,
`Finset.sum_eq_single`.  (There is no `Finset.geom_sum_eq` in this Mathlib; the geometric
series is proved by hand in `geom_sum_aux`.)
-/

import Mathlib

noncomputable section

open scoped BigOperators
open Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux


/-- `e_N(m) = exp (2 π i m / N)`. -/
def VKExp (N : ℕ) (m : ℤ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) / (N : ℂ)))

private lemma vkExp_ofReal (N : ℕ) (m : ℤ) :
    VKExp N m = Complex.exp (2 * Real.pi * Complex.I * (Complex.ofReal ((m : ℝ) / (N : ℝ)))) := by
  unfold VKExp
  congr 2
  rw [Complex.ofReal_div]
  congr 1 <;> norm_cast

theorem vkExp_add (N : ℕ) (a b : ℤ) : VKExp N (a + b) = VKExp N a * VKExp N b := by
  unfold VKExp
  rw [Int.cast_add, add_div, mul_add, Complex.exp_add]

theorem vkExp_norm (N : ℕ) (m : ℤ) : Complex.abs (VKExp N m) = 1 := by
  rw [vkExp_ofReal, Complex.abs_exp, Real.exp_eq_one_iff]
  have h2 : (2 * Real.pi * Complex.I * (Complex.ofReal ((m : ℝ) / (N : ℝ)))).re = 0 := by
    have h3 : (2 * Real.pi * Complex.I * (Complex.ofReal ((m : ℝ) / (N : ℝ))))
        = Complex.I * (((2 * Real.pi : ℝ) : ℂ) * Complex.ofReal ((m : ℝ) / (N : ℝ))) := by
      have h4 : ((2 * Real.pi : ℝ) : ℂ) = (2 : ℂ) * ((Real.pi : ℝ) : ℂ) := by
        rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
      rw [h4]
      ring
    rw [h3]
    simp [Complex.mul_re]
  exact h2

theorem vkExp_eq_one_iff (N : ℕ) (m : ℤ) (hN : 0 < N) (hm : Int.natAbs m < N) :
    VKExp N m = 1 ↔ m = 0 := by
  constructor
  · intro h
    rw [vkExp_ofReal, Complex.exp_eq_one_iff] at h
    obtain ⟨n, hn⟩ := h
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      refine mul_ne_zero ?_ Complex.I_ne_zero
      have h0 : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      exact_mod_cast h0
    have h2 : Complex.ofReal ((m : ℝ) / (N : ℝ)) = (n : ℂ) := by
      refine mul_left_cancel₀ hpi ?_
      rw [hn]
      ring
    have h3 : (m : ℝ) / (N : ℝ) = (n : ℝ) := by
      have hre := congrArg Complex.re h2
      simpa using hre
    have hNm : (m : ℤ) = (N : ℤ) * n := by
      have hN0 : ((N : ℝ)) ≠ 0 := by exact_mod_cast hN.ne'
      have h4 := (div_eq_iff hN0).mp h3
      have h5 : (m : ℝ) = ((N : ℤ) * n : ℤ) := by rw [h4]; push_cast; ring
      exact_mod_cast h5
    by_contra hmn
    have hn0 : n ≠ 0 := by
      rintro rfl
      simp [hNm] at hmn
    have h1 : Int.natAbs m = N * Int.natAbs n := by rw [hNm, Int.natAbs_mul]; simp
    have h2le : 1 ≤ Int.natAbs n := Int.natAbs_pos.mpr hn0
    have h3le : N * 1 ≤ N * Int.natAbs n := Nat.mul_le_mul (le_refl N) h2le
    rw [h1] at hm
    omega
  · intro h
    subst h
    simp [VKExp]

theorem vkExp_orthogonality_zero (N : ℕ) (hN : 0 < N) :
    (∑ τ ∈ Finset.range N, VKExp N ((τ : ℤ) * 0)) = (N : ℂ) := by
  simp [VKExp]

private lemma geom_sum_aux (r : ℂ) (N : ℕ) :
    (1 - r) * (∑ τ ∈ Finset.range N, r ^ τ) = 1 - r ^ N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ, mul_add, ih]
    ring

private lemma geom_sum_eq_zero {r : ℂ} (hr : r ≠ 1) {N : ℕ} (hrN : r ^ N = 1) :
    (∑ τ ∈ Finset.range N, r ^ τ) = 0 := by
  have h := geom_sum_aux r N
  rw [hrN] at h
  have h1 : (1 - r) * (∑ τ ∈ Finset.range N, r ^ τ) = 0 := by
    rw [h]
    simp
  have h2 : (1 - r) ≠ 0 := sub_ne_zero.mpr (Ne.symm hr)
  have h3 := mul_eq_zero.mp h1
  rcases h3 with h4 | h4
  · exact absurd h4 h2
  · exact h4

theorem vkExp_orthogonality (N : ℕ) (hN : 0 < N) (m : ℤ) (hm : m ≠ 0)
    (hmN : Int.natAbs m < N) : (∑ τ ∈ Finset.range N, VKExp N ((τ : ℤ) * m)) = 0 := by
  have hpow : ∀ τ : ℕ, VKExp N ((τ : ℤ) * m) = (VKExp N m) ^ τ := by
    intro τ
    unfold VKExp
    have h : (((τ : ℤ) * m : ℤ) : ℂ) = ((τ : ℕ) : ℂ) * ((m : ℤ) : ℂ) := by push_cast; ring
    have h2 : (2 * Real.pi * Complex.I * (((τ : ℕ) : ℂ) * ((m : ℤ) : ℂ) / (N : ℂ)))
        = ((τ : ℕ) : ℂ) * (2 * Real.pi * Complex.I * (((m : ℤ) : ℂ) / (N : ℂ))) := by ring
    rw [h, h2, Complex.exp_nat_mul]
  have hrN : (VKExp N m) ^ N = 1 := by
    have h1 : (VKExp N m) ^ N = VKExp N ((N : ℤ) * m) := (hpow N).symm
    rw [h1, vkExp_ofReal]
    have h2 : (((N : ℤ) * m : ℤ) : ℝ) / (N : ℝ) = ((m : ℤ) : ℝ) := by
      have hc : ((N : ℝ)) ≠ 0 := by exact_mod_cast hN.ne'
      field_simp
    rw [h2]
    have h3 : (2 * Real.pi * Complex.I * (Complex.ofReal ((m : ℤ) : ℝ)))
        = ((m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [h3]
    exact Complex.exp_eq_one_iff.mpr ⟨m, by ring⟩
  have hr : VKExp N m ≠ 1 := by
    intro h
    have := (vkExp_eq_one_iff N m hN hmN).mp h
    exact hm this
  rw [Finset.sum_congr rfl (fun τ _ => hpow τ)]
  exact geom_sum_eq_zero hr hrN

theorem vk_indicator (N B : ℕ) (hB : 2 * B < N) (m : ℤ) (hm : Int.natAbs m ≤ B) :
    ((N : ℂ)⁻¹ * ∑ τ ∈ Finset.range N, VKExp N ((τ : ℤ) * m)) = if m = 0 then 1 else 0 := by
  by_cases h : m = 0
  · subst h
    rw [vkExp_orthogonality_zero N (by omega)]
    exact inv_mul_cancel₀ (by exact_mod_cast (show 0 < N by omega).ne')
  · rw [if_neg h]
    rw [vkExp_orthogonality N (by omega) m h (by omega)]
    simp

private lemma coe_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    ((∑ i ∈ s, g i : ℝ) : ℂ) = ∑ i ∈ s, ((g i : ℝ) : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih, ← Complex.ofReal_add]

private lemma abs_sq_eq (z : ℂ) : ((Complex.abs z ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z := by
  rw [Complex.sq_abs, ← Complex.mul_conj]

private lemma conj_vkExp (N : ℕ) (m : ℤ) : (starRingEnd ℂ) (VKExp N m) = VKExp N (-m) := by
  have h1 : VKExp N m * VKExp N (-m) = 1 := by
    rw [← vkExp_add, add_neg_cancel]
    simp [VKExp]
  have h3 : VKExp N m * (starRingEnd ℂ) (VKExp N m) = 1 := by
    have h4 := abs_sq_eq (VKExp N m)
    rw [vkExp_norm, one_pow, Complex.ofReal_one] at h4
    exact h4.symm
  have hz : VKExp N m ≠ 0 := by
    intro h0
    rw [h0] at h1
    simp at h1
  exact mul_left_cancel₀ hz (by rw [h1]; exact h3)

theorem vk_parseval (N B : ℕ) (hB : 2 * B < N) (f : ℤ → ℂ)
    (hf : ∀ m, f m ≠ 0 → Int.natAbs m ≤ B) :
    (∑ τ ∈ Finset.range N,
        Complex.abs (∑ m ∈ Finset.Icc (-(B : ℤ)) B, f m * VKExp N ((τ : ℤ) * m)) ^ 2
      = (N : ℂ) * ∑ m ∈ Finset.Icc (-(B : ℤ)) B, Complex.abs (f m) ^ 2) := by
  classical
  set S : Finset ℤ := Finset.Icc (-(B : ℤ)) B with hS
  have hmem : ∀ m ∈ S, Int.natAbs m ≤ B := by
    intro m hm
    rw [hS, Finset.mem_Icc] at hm
    omega
  have hterm : ∀ (τ : ℕ) (m m' : ℤ), m ∈ S → m' ∈ S →
      (f m * VKExp N ((τ : ℤ) * m)) * (starRingEnd ℂ) (f m' * VKExp N ((τ : ℤ) * m'))
        = f m * (starRingEnd ℂ) (f m') * VKExp N ((τ : ℤ) * (m - m')) := by
    intro τ m m' _ _
    have h1 : VKExp N ((τ : ℤ) * m) * VKExp N (-((τ : ℤ) * m'))
        = VKExp N ((τ : ℤ) * (m - m')) := by
      rw [← vkExp_add]
      congr 1
      ring
    rw [map_mul, conj_vkExp]
    linear_combination (f m * (starRingEnd ℂ) (f m')) * h1
  have hkey : ∀ τ : ℕ,
      ((Complex.abs (∑ m ∈ S, f m * VKExp N ((τ : ℤ) * m)) ^ 2 : ℝ) : ℂ)
        = ∑ m ∈ S, ∑ m' ∈ S,
            f m * (starRingEnd ℂ) (f m') * VKExp N ((τ : ℤ) * (m - m')) := by
    intro τ
    rw [abs_sq_eq, map_sum, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun m' hm' => hterm τ m m' hm hm'
  have horth : ∀ m m' : ℤ, m ∈ S → m' ∈ S →
      (∑ τ ∈ Finset.range N, VKExp N ((τ : ℤ) * (m - m')))
        = if m = m' then (N : ℂ) else 0 := by
    intro m m' hm hm'
    by_cases h : m = m'
    · subst h
      have h1 : (∑ τ ∈ Finset.range N, VKExp N ((τ : ℤ) * (m - m)))
          = ∑ τ ∈ Finset.range N, VKExp N ((τ : ℤ) * 0) := by rw [sub_self]
      rw [h1, if_pos rfl, vkExp_orthogonality_zero N (by omega)]
    · rw [if_neg h]
      rw [vkExp_orthogonality N (by omega) _ (sub_ne_zero.mpr h)]
      have h1 := hmem m hm
      have h2 := hmem m' hm'
      omega
  have hstep : (∑ τ ∈ Finset.range N,
      ((Complex.abs (∑ m ∈ S, f m * VKExp N ((τ : ℤ) * m)) ^ 2 : ℝ) : ℂ))
      = ∑ τ ∈ Finset.range N, ∑ m ∈ S, ∑ m' ∈ S,
          f m * (starRingEnd ℂ) (f m') * VKExp N ((τ : ℤ) * (m - m')) :=
    Finset.sum_congr rfl (fun τ _ => hkey τ)
  have hswap : (∑ τ ∈ Finset.range N,
        ∑ m ∈ S, ∑ m' ∈ S, f m * (starRingEnd ℂ) (f m') * VKExp N ((τ : ℤ) * (m - m')))
      = ∑ m ∈ S, ∑ m' ∈ S, f m * (starRingEnd ℂ) (f m')
          * (∑ τ ∈ Finset.range N, VKExp N ((τ : ℤ) * (m - m'))) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m' _
    rw [← Finset.mul_sum]
  have hfinal : (∑ m ∈ S, ∑ m' ∈ S,
      f m * (starRingEnd ℂ) (f m') * (∑ τ ∈ Finset.range N, VKExp N ((τ : ℤ) * (m - m'))))
      = (N : ℂ) * ∑ m ∈ S, ((Complex.abs (f m) ^ 2 : ℝ) : ℂ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    have h1 : (∑ m' ∈ S, f m * (starRingEnd ℂ) (f m')
        * (∑ τ ∈ Finset.range N, VKExp N ((τ : ℤ) * (m - m'))))
        = f m * (starRingEnd ℂ) (f m) * (N : ℂ) := by
      have h2 : ∀ m' ∈ S, f m * (starRingEnd ℂ) (f m')
          * (∑ τ ∈ Finset.range N, VKExp N ((τ : ℤ) * (m - m')))
          = if m = m' then f m * (starRingEnd ℂ) (f m') * (N : ℂ) else 0 := by
        intro m' hm'
        rw [horth m m' hm hm']
        split_ifs with h
        · rfl
        · ring
      have h3 : (∑ m' ∈ S, f m * (starRingEnd ℂ) (f m')
          * (∑ τ ∈ Finset.range N, VKExp N ((τ : ℤ) * (m - m'))))
          = ∑ m' ∈ S, (if m = m' then f m * (starRingEnd ℂ) (f m') * (N : ℂ) else 0) :=
        Finset.sum_congr rfl (fun m' hm' => h2 m' hm')
      have h4 : (∑ m' ∈ S, (if m = m' then f m * (starRingEnd ℂ) (f m') * (N : ℂ) else 0))
          = f m * (starRingEnd ℂ) (f m) * (N : ℂ) := by
        have h5 := Finset.sum_eq_single
          (f := fun m' => if m = m' then f m * (starRingEnd ℂ) (f m') * (N : ℂ) else 0) m
          (fun b hb hne => by dsimp only; rw [if_neg (Ne.symm hne)]) (fun h => absurd hm h)
        dsimp only at h5
        rw [if_pos rfl] at h5
        exact h5
      exact h3.trans h4
    rw [h1, ← abs_sq_eq (f m)]
    ring
  rw [coe_sum, coe_sum]
  exact hstep.trans (hswap.trans hfinal)

theorem vk_amgm_real (s : ℕ) (a : Fin s → ℝ) (hs : 0 < s) (ha : ∀ i, 0 ≤ a i) :
    (∏ i, a i) ≤ (∑ i, (a i) ^ (s : ℕ)) / (s : ℝ) := by
  have hnonneg : 0 ≤ ∏ i, a i := Finset.prod_nonneg (fun i _ => ha i)
  have hcard : (∑ _i : Fin s, (1 : ℝ)) = (s : ℝ) := by simp
  have h := Real.geom_mean_le_arith_mean (Finset.univ : Finset (Fin s)) (fun _ => (1 : ℝ))
    (fun i => (a i) ^ (s : ℕ)) (fun i _ => zero_le_one) (by rw [hcard]; exact_mod_cast hs)
    (fun i _ => pow_nonneg (ha i) s)
  simp only [Real.rpow_one, hcard, one_mul] at h
  rw [Finset.prod_pow] at h
  have hkey : ((∏ i, a i) ^ (s : ℕ)) ^ ((s : ℝ)⁻¹) = ∏ i, a i := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnonneg,
      mul_inv_cancel₀ (by exact_mod_cast hs.ne'), Real.rpow_one]
  rw [hkey] at h
  exact h

theorem vk_amgm_complex (s : ℕ) (z : Fin s → ℂ) (hs : 0 < s) :
    (∏ i, Complex.abs (z i) ^ 2) ≤ (∑ i, Complex.abs (z i) ^ (2 * s)) / (s : ℝ) := by
  have h := vk_amgm_real s (fun i => Complex.abs (z i) ^ 2) hs (fun i => sq_nonneg _)
  have hpow : ∀ i : Fin s, (Complex.abs (z i) ^ 2) ^ (s : ℕ) = Complex.abs (z i) ^ (2 * s) := by
    intro i
    rw [pow_mul]
  simp only [hpow] at h
  exact h


end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
