import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.Lemma41Statement

noncomputable section

open scoped BigOperators Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-! # Ford Lemma 4.1 (`S₃` case): shared definitions and hypothesis consequences

This module provides the shared definitions, statement pins, and elementary
hypothesis consequences for the `S₃` case of Ford's Lemma 4.1 (Kevin Ford,
*Vinogradov's integral and bounds for the Riemann zeta function*,
Proc. London Math. Soc. (3) 85 (2002), 565–633, pp. 31–34;
`docs/shared/notes/M02D6C2A1CBD-split-plan.md` §2.2).
-/

/-! ## The squarefree set `Gset` and the divisor counts `#_g` -/

/-- `Gset = {g ∈ C(P,R) : μ²(g) = 1}`: the squarefree elements of `C(P,R)`
(Ford p. 32). -/
def VKCase3Gset (P R : ℝ) : Finset ℕ :=
  (VKSmoothSet P R).filter (fun g => Squarefree g)

/-- Every element of `Gset` lies in `C(P,R)`. -/
theorem vk_case3_gset_subset (P R : ℝ) : VKCase3Gset P R ⊆ VKSmoothSet P R :=
  Finset.filter_subset _ _

/-- `#_g = #{(d,w) : d ∈ C(P^{1/r},R), w ∈ C(P/d,R), s₀(w) = g}` (Ford p. 32). -/
def VKCase3Num (P R : ℝ) (r : ℕ) (g : ℕ) : ℕ :=
  ∑ d ∈ VKSmoothSet (P ^ ((1 : ℝ) / (r : ℝ))) R,
    ((VKSmoothSet (P / (d : ℝ)) R).filter (fun w => VKSqfreeKernel w = g)).card

/-! ## The convolution-side count `L_g` for the `(s-1)`-system -/

/-- `L_g`: pairs of `(s-1)`-tuples in `B` solving the incomplete system whose
first `t` coordinates both have nonzero Jacobian divisible by `g`. -/
def VKCase3L (k h t s : ℕ) (g : ℕ) (B : Finset ℕ) : ℕ :=
  Fintype.card { xy : (Fin (s - 1) → B) × (Fin (s - 1) → B) //
    (∀ j ∈ Finset.Icc h k,
      ∑ i : Fin (s - 1), ((xy.1 i : ℕ) ^ j) = ∑ i : Fin (s - 1), ((xy.2 i : ℕ) ^ j)) ∧
    VKJac41 h k t (VKPrefix (s - 1) t (fun i => (xy.1 i : ℕ))) ≠ 0 ∧
    VKJac41 h k t (VKPrefix (s - 1) t (fun i => (xy.2 i : ℕ))) ≠ 0 ∧
    (g : ℤ) ∣ VKJac41 h k t (VKPrefix (s - 1) t (fun i => (xy.1 i : ℕ))) ∧
    (g : ℤ) ∣ VKJac41 h k t (VKPrefix (s - 1) t (fun i => (xy.2 i : ℕ))) }

/-! ## Moment-vector range and the counts `I₂` and `N₂` -/

/-- A bound for all moments `∑_i x_i^j` of tuples in `B^s`, `j ≤ k`. -/
def VKCase3ValBound (s k : ℕ) (P : ℝ) (B : Finset ℕ) : ℕ :=
  s * (max (max (B.sup id) ⌊P⌋₊) 1) ^ k

/-- The finite range of moment vectors `v : Fin t → ℕ` in which the counts
`a(v)` and `a'(v)` are supported. -/
def VKCase3ValFinset (t s k : ℕ) (P : ℝ) (B : Finset ℕ) : Finset (Fin t → ℕ) :=
  (Finset.univ : Finset (Fin t → Fin (VKCase3ValBound s k P B + 1))).image
    (fun f j => (f j : ℕ))

/-- `a(v)`: number of `s`-tuples in `B` with moment vector `v` whose `i`-th
coordinate satisfies `x_i D(P^{1/r}) J(x_{<t})` with `J(x_{<t}) ≠ 0`. -/
def VKCase3ACount (k h t s r : ℕ) (P : ℝ) (B : Finset ℕ) (i : Fin s)
    (v : Fin t → ℕ) : ℕ :=
  Fintype.card { x : Fin s → B //
    (∀ j : Fin t, ∑ a : Fin s, ((x a : ℕ) ^ (h + (j : ℕ))) = v j) ∧
    VKJac41 h k t (VKPrefix s t (fun a => (x a : ℕ))) ≠ 0 ∧
    VKDvdRel (P ^ ((1 : ℝ) / (r : ℝ))) (x i : ℕ)
      (VKJac41 h k t (VKPrefix s t (fun a => (x a : ℕ)))) }

/-- `I₂ = ∑_v a(v)^2` (the Cauchy–Schwarz loss in Ford p. 31).
For `t ≥ s` the quantity is never used (both `PARAM` and `CS` assume
`t < s` via `VKLemma41Hyp`); we set it to `0` there so that all definitions
are total and the unguarded statements of the sibling cards remain true. -/
def VKCase3I2 (k h t s r : ℕ) (P : ℝ) (B : Finset ℕ) (i : Fin s) : ℕ :=
  if t < s then
    ∑ v ∈ VKCase3ValFinset t s k P B, (VKCase3ACount k h t s r P B i v) ^ 2
  else 0

/-- Parametrised tuples `(X, u, d, w)` of Ford p. 32: `X ∈ B^t`, `u ∈ B^{s-t-1}`,
`d ∈ C(P^{1/r}, R)` and `w ∈ C(P/d, R)`. -/
abbrev VKCase3Param (t s r : ℕ) (P R : ℝ) (B : Finset ℕ) :=
  (Fin t → B) × (Fin (s - t - 1) → B) ×
    (Σ d : VKSmoothSet (P ^ ((1 : ℝ) / (r : ℝ))) R, VKSmoothSet (P / (d : ℝ)) R)

/-- `a'(v)`: number of parametrised tuples with target moment vector `v`,
with `J(X) ≠ 0` and `s₀(w) ∈ Gset` dividing `J(X)`. -/
def VKCase3N2Count (k h t s r : ℕ) (P R : ℝ) (B : Finset ℕ)
    (v : Fin t → ℕ) : ℕ :=
  Fintype.card { τ : VKCase3Param t s r P R B //
    VKJac41 h k t (fun a => (τ.1 a : ℕ)) ≠ 0 ∧
    VKSqfreeKernel (τ.2.2.2 : ℕ) ∈ VKCase3Gset P R ∧
    ((VKSqfreeKernel (τ.2.2.2 : ℕ) : ℕ) : ℤ) ∣
      VKJac41 h k t (fun a => (τ.1 a : ℕ)) ∧
    ∀ j : Fin t,
      (∑ a : Fin t, ((τ.1 a : ℕ) ^ (h + (j : ℕ)))) +
        (∑ a : Fin (s - t - 1), ((τ.2.1 a : ℕ) ^ (h + (j : ℕ)))) +
        ((((τ.2.2.1 : ℕ) * (τ.2.2.2 : ℕ))) ^ (h + (j : ℕ))) = v j }

/-- `N₂ = ∑_v a'(v)^2`.  For `t ≥ s` the quantity is set to `0`: the `CONV`
target has no `t < s` hypothesis, and with `t ≥ s` the `s-1`-tuples of `L_g`
no longer match the `t`-tuples of `N₂` (the inequality fails for unguarded
`N₂`, e.g. `t = s = 2`, `h = 1`). -/
def VKCase3N2 (k h t s r : ℕ) (P R : ℝ) (B : Finset ℕ) : ℕ :=
  if t < s then
    ∑ v ∈ VKCase3ValFinset t s k P B, (VKCase3N2Count k h t s r P R B v) ^ 2
  else 0

/-! ## Elementary consequences of `VKLemma41Hyp` -/

/-- Elementary consequences of `VKLemma41Hyp` used throughout the `S₃` proof. -/
def VKCase3HypBasicStatement : Prop :=
  ∀ (k h t s r : ℕ) (η P R : ℝ), VKLemma41Hyp k h t s r η P R →
    1 ≤ t ∧ t < s ∧ 2 ≤ s ∧ 1 ≤ r ∧ 1 < P ∧ 0 < η ∧ 64 < R ∧
      (k : ℝ) < Real.sqrt R ∧ ((VKSmoothSet P R).card : ℝ) ≤ P

theorem vk_case3_hyp_basic : VKCase3HypBasicStatement := by
  intro k h t s r η P R hyp
  rcases hyp with ⟨hh8, hhk, htk, hts, hhr, hrk, hPgt, hR_eq, hk2R, _⟩
  have ht1 : 1 ≤ t := by omega
  have hts' : t < s := by omega
  have hs2 : 2 ≤ s := by omega
  have hr1 : 1 ≤ r := by omega
  have h8s_gt1 : (1 : ℝ) < 8 * (s : ℝ) := by
    have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs2
    linarith
  have hP1 : 1 < P := by
    have hpow : (1 : ℝ) < (8 * (s : ℝ)) ^ 20 := one_lt_pow₀ h8s_gt1 (by norm_num)
    linarith
  have hP0 : 0 < P := by linarith
  have hk8 : (8 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 8 ≤ k by omega)
  have hR1 : 1 < R := by
    have : (1 : ℝ) < (k : ℝ) ^ 2 := by nlinarith
    linarith
  have hη : 0 < η := by
    by_contra hle
    push_neg at hle
    have hRle : R ≤ 1 := by
      rw [hR_eq]
      exact Real.rpow_le_one_of_one_le_of_nonpos hP1.le hle
    linarith
  have hksqrt : (k : ℝ) < Real.sqrt R := Real.lt_sqrt_of_sq_lt hk2R
  have hR64 : 64 < R := by
    have hk2 : (64 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    linarith
  have hcard_le : ((VKSmoothSet P R).card : ℝ) ≤ P := by
    have h1 : ((VKSmoothSet P R).card : ℝ) ≤ (⌊P⌋₊ : ℝ) := by
      exact_mod_cast VKSmoothSet_card_le P R
    exact le_trans h1 (Nat.floor_le hP0.le)
  exact ⟨ht1, hts', hs2, hr1, hP1, hη, hR64, hksqrt, hcard_le⟩

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
