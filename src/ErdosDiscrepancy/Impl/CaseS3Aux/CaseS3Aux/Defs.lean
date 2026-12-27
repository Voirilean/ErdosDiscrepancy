import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.Lemma41Statement

noncomputable section

open scoped BigOperators Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-! # Ford Lemma 4.1 (`S₃` case): shared definitions and hypothesis consequences

This module defines the shared objects used across the `S₃` case of Ford's Lemma 4.1
(Kevin Ford, *Vinogradov's integral and bounds for the Riemann zeta function*,
Proc. London Math. Soc. (3) 85 (2002), 565–633, pp. 31–34):

- `VKCase3Gset P R`: squarefree integers in `C(P, R)`.
- `VKCase3DWSet P R r g` and `VKCase3Num P R r g`: admissible `(d, w)` pairs with
  `d ∈ C(P^{1/r}, R)`, `w ∈ C(P, R)`, `s₀(w) = g`, and `d * w ∈ C(P, R)`.
- `VKCase3I2`: the Cauchy–Schwarz count `I₂(i₀)` of solution pairs `(x, y) ∈ B^s × B^s`
  with nonvanishing prefix Jacobian and the divisor relation at coordinate `i₀`.
- `VKCase3N2`: the parametrized count `N₂` over tuples `(g, X, u, d, w)`.
- `VKCase3L`: the `ℓ²`-norm squared `L_g` of the `(X, u)`-sum for fixed `g`.
- `vk_case3_hyp_basic`: elementary consequences of `VKLemma41Hyp`.
-/

/-! ## Squarefree smooth set `Gset` -/

/-- `Gset = {g ∈ C(P, R) : Squarefree g}`: squarefree integers in `C(P, R)`. -/
def VKCase3Gset (P R : ℝ) : Finset ℕ :=
  (VKSmoothSet P R).filter Squarefree

/-- Every element of `VKCase3Gset P R` lies in `VKSmoothSet P R`. -/
theorem vk_case3_gset_subset (P R : ℝ) : VKCase3Gset P R ⊆ VKSmoothSet P R :=
  Finset.filter_subset _ _

/-- Membership characterization for `VKCase3Gset P R`. -/
theorem mem_VKCase3Gset (P R : ℝ) (g : ℕ) :
    g ∈ VKCase3Gset P R ↔ g ∈ VKSmoothSet P R ∧ Squarefree g := by
  simp [VKCase3Gset]

/-! ## Admissible `(d, w)` pairs and `#_g` -/

/-- Admissible pairs `(d, w)` with `d ∈ C(P^{1/r}, R)`, `w ∈ C(P, R)`,
squarefree kernel `s₀(w) = g`, and product `d * w ∈ C(P, R)`. -/
def VKCase3DWSet (P R : ℝ) (r g : ℕ) : Finset (ℕ × ℕ) :=
  ((VKSmoothSet (P ^ ((1 : ℝ) / (r : ℝ))) R) ×ˢ (VKSmoothSet P R)).filter fun dw =>
    VKSqfreeKernel dw.2 = g ∧ dw.1 * dw.2 ∈ VKSmoothSet P R

/-- `#_g`: the number of admissible `(d, w)` pairs with `s₀(w) = g`. -/
def VKCase3Num (P R : ℝ) (r g : ℕ) : ℕ :=
  (VKCase3DWSet P R r g).card

/-! ## The `I₂` count after Cauchy–Schwarz -/

/-- The single-tuple condition for `I₂(i₀)`: the prefix Jacobian `J(x₀, …, x_{t-1})` is
nonzero and coordinate `x_{i₀}` satisfies Ford's divisor relation `x_{i₀} D(P^{1/r}) J(x)`. -/
def VKCase3TuplePred (k h t s r : ℕ) (P : ℝ) (i₀ : Fin s) (x : Fin s → ℕ) : Prop :=
  VKJac41 h k t (VKPrefix s t x) ≠ 0 ∧
    VKDvdRel (P ^ ((1 : ℝ) / (r : ℝ))) (x i₀) (VKJac41 h k t (VKPrefix s t x))

/-- `I₂(i₀)`: the number of solutions `(x, y) ∈ B^s × B^s` of the incomplete Vinogradov
system where both `x` and `y` satisfy `VKCase3TuplePred` at coordinate `i₀`. -/
def VKCase3I2 (k h t s r : ℕ) (P : ℝ) (B : Finset ℕ) (i₀ : Fin s) : ℕ :=
  VKSolAux s k h B (fun x y =>
    VKCase3TuplePred k h t s r P i₀ x ∧ VKCase3TuplePred k h t s r P i₀ y)

/-! ## The parametrized count `N₂` -/

/-- Ambient finite type for parametrized tuples `(g, X, u, d, w)`. -/
abbrev VKCase3ParamType (t s r : ℕ) (P R : ℝ) (B : Finset ℕ) : Type :=
  (VKCase3Gset P R) × (Fin t → B) × (Fin (s - t - 1) → B) ×
    (VKSmoothSet (P ^ ((1 : ℝ) / (r : ℝ))) R) × (VKSmoothSet P R)

/-- Validity predicate for a parametrized tuple `(g, X, u, d, w)`. -/
def VKCase3ParamPred (k h t s r : ℕ) (P R : ℝ) (B : Finset ℕ)
    (p : VKCase3ParamType t s r P R B) : Prop :=
  VKJac41 h k t (fun i => (p.2.1 i : ℕ)) ≠ 0 ∧
    ((p.1 : ℕ) : ℤ) ∣ VKJac41 h k t (fun i => (p.2.1 i : ℕ)) ∧
    VKSqfreeKernel (p.2.2.2.2 : ℕ) = (p.1 : ℕ) ∧
    (p.2.2.2.1 : ℕ) * (p.2.2.2.2 : ℕ) ∈ VKSmoothSet P R

/-- The `j`-th power sum of a parametrized tuple `(g, X, u, d, w)`. -/
def VKCase3ParamPowSum {t s r : ℕ} {P R : ℝ} {B : Finset ℕ}
    (p : VKCase3ParamType t s r P R B) (j : ℕ) : ℕ :=
  (∑ i : Fin t, ((p.2.1 i : ℕ) ^ j)) +
    (∑ i : Fin (s - t - 1), ((p.2.2.1 i : ℕ) ^ j)) +
    ((p.2.2.2.1 : ℕ) * (p.2.2.2.2 : ℕ)) ^ j

/-- `N₂`: the number of pairs of valid parametrized tuples `(g, X, u, d, w)` having the
same `j`-th power sums for all `h ≤ j ≤ k`. -/
def VKCase3N2 (k h t s r : ℕ) (P R : ℝ) (B : Finset ℕ) : ℕ :=
  Fintype.card { pq : VKCase3ParamType t s r P R B × VKCase3ParamType t s r P R B //
    VKCase3ParamPred k h t s r P R B pq.1 ∧
    VKCase3ParamPred k h t s r P R B pq.2 ∧
    ∀ j ∈ Finset.Icc h k, VKCase3ParamPowSum pq.1 j = VKCase3ParamPowSum pq.2 j }

/-! ## The `L_g` count for fixed `g` -/

/-- `L_g`: the number of pairs `((X₁, u₁), (X₂, u₂))` of `(t, s - t - 1)`-tuples in `B`
with `J(X₁) ≠ 0`, `J(X₂) ≠ 0`, `g ∣ J(X₁)`, `g ∣ J(X₂)`, and equal `j`-th power sums for
all `h ≤ j ≤ k`. -/
def VKCase3L (k h t s g : ℕ) (B : Finset ℕ) : ℕ :=
  Fintype.card
    { pq : ((Fin t → B) × (Fin (s - t - 1) → B)) × ((Fin t → B) × (Fin (s - t - 1) → B)) //
      VKJac41 h k t (fun i => (pq.1.1 i : ℕ)) ≠ 0 ∧
      (g : ℤ) ∣ VKJac41 h k t (fun i => (pq.1.1 i : ℕ)) ∧
      VKJac41 h k t (fun i => (pq.2.1 i : ℕ)) ≠ 0 ∧
      (g : ℤ) ∣ VKJac41 h k t (fun i => (pq.2.1 i : ℕ)) ∧
      ∀ j ∈ Finset.Icc h k,
        (∑ i : Fin t, ((pq.1.1 i : ℕ) ^ j)) + (∑ i : Fin (s - t - 1), ((pq.1.2 i : ℕ) ^ j)) =
        (∑ i : Fin t, ((pq.2.1 i : ℕ) ^ j)) + (∑ i : Fin (s - t - 1), ((pq.2.2 i : ℕ) ^ j)) }

/-! ## Elementary consequences of `VKLemma41Hyp` -/

/-- Elementary parameter consequences of `VKLemma41Hyp k h t s r η P R` used throughout
the `S₃` case. -/
theorem vk_case3_hyp_basic {k h t s r : ℕ} {η P R : ℝ}
    (hyp : VKLemma41Hyp k h t s r η P R) :
    1 ≤ t ∧ t < s ∧ 2 ≤ s ∧ 1 ≤ r ∧ 1 < P ∧ 0 < η ∧ 64 < R ∧
      (k : ℝ) < Real.sqrt R ∧ ((VKSmoothSet P R).card : ℝ) ≤ P := by
  rcases hyp with ⟨hh8, hhk, htk, hts, hhr, hrk, hPgt, hR_eq, hk2R, _⟩
  have ht1 : 1 ≤ t := by omega
  have hts_lt : t < s := by omega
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
  have hR64 : (64 : ℝ) < R := by
    have : (64 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    linarith
  have hη : 0 < η := by
    by_contra hle
    push_neg at hle
    have hRle : R ≤ 1 := by
      rw [hR_eq]
      exact Real.rpow_le_one_of_one_le_of_nonpos hP1.le hle
    linarith
  have hksqrt : (k : ℝ) < Real.sqrt R := Real.lt_sqrt_of_sq_lt hk2R
  have hcard_le : ((VKSmoothSet P R).card : ℝ) ≤ P := by
    have h1 : ((VKSmoothSet P R).card : ℝ) ≤ (⌊P⌋₊ : ℝ) := by
      exact_mod_cast VKSmoothSet_card_le P R
    exact le_trans h1 (Nat.floor_le hP0.le)
  exact ⟨ht1, hts_lt, hs2, hr1, hP1, hη, hR64, hksqrt, hcard_le⟩

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
