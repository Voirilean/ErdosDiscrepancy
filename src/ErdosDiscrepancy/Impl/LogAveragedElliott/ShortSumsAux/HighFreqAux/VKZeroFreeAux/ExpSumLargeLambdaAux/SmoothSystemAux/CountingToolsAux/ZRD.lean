import Mathlib

/-!
# Ford Proposition ZRD (Zero Representation Dominates), p. 12

This file provides `VKZRDStatement` and its proof `vk_zrd`.

Statement source: Kevin Ford, *Vinogradov's integral and bounds for the Riemann zeta
function*, Proc. London Math. Soc. (3) 85 (2002), 565–633, Proposition ZRD (p. 12).
Proof: Ford's finite Cauchy–Schwarz argument.  For `v : Fin n → ℤ` let `N v` be the
number of `x ∈ B` with `(f_j(x))_j = v`.  Then
`I(f; w; B) = ∑_{v ∈ B.image φ} N v * N (v - w)` and `I(f; 0; B) = ∑_v N v^2`;
termwise AM–GM gives `2 N v * N (v - w) ≤ N v^2 + N (v - w)^2` and the shifted `ℓ²`
mass `∑_v N (v - w)^2` equals `∑_v N v^2` because `N` vanishes off `B.image φ`.
-/

noncomputable section

open scoped BigOperators Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-- Ford, Proposition ZRD (p. 12): on a finite set `α` carrying finite-valued
functions `f_j : α → ℤ`, the number of ordered pairs `(x, y) ∈ B × B` with
`f_j(x) - f_j(y) = w_j` for all `j` is at most the number of pairs with `f_j(x) = f_j(y)`
for all `j`. -/
def VKZRDStatement : Prop :=
  ∀ (n : ℕ) (α : Type) [Fintype α] [DecidableEq α]
    (f : Fin n → α → ℤ) (B : Finset α) (w : Fin n → ℤ),
    Fintype.card { xy : α × α //
        xy.1 ∈ B ∧ xy.2 ∈ B ∧ ∀ j : Fin n, f j xy.1 - f j xy.2 = w j } ≤
      Fintype.card { xy : α × α //
        xy.1 ∈ B ∧ xy.2 ∈ B ∧ ∀ j : Fin n, f j xy.1 - f j xy.2 = 0 }

theorem vk_zrd : VKZRDStatement := by
  intro n α _ _ f B w
  classical
  let φ : α → (Fin n → ℤ) := fun x j => f j x
  let N : (Fin n → ℤ) → ℕ := fun v => (B.filter (fun x => φ x = v)).card
  let V : Finset (Fin n → ℤ) := B.image φ
  have N_zero : ∀ v, v ∉ V → N v = 0 := by
    intro v hv
    have hempty : B.filter (fun x => φ x = v) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x hx hfx
      exact hv (Finset.mem_image.mpr ⟨x, hx, hfx⟩)
    simp [N, hempty]
  have count : ∀ z : Fin n → ℤ,
      Fintype.card { xy : α × α //
        xy.1 ∈ B ∧ xy.2 ∈ B ∧ ∀ j : Fin n, f j xy.1 - f j xy.2 = z j }
      = ∑ v ∈ V, N v * N (v - z) := by
    intro z
    rw [Fintype.card_subtype]
    set T : Finset (α × α) := {xy : α × α | xy.1 ∈ B ∧ xy.2 ∈ B ∧
      ∀ j : Fin n, f j xy.1 - f j xy.2 = z j} with hT
    have hTmem : ∀ xy : α × α, xy ∈ T ↔
        xy.1 ∈ B ∧ xy.2 ∈ B ∧ ∀ j : Fin n, f j xy.1 - f j xy.2 = z j := by
      intro xy
      simp [hT]
    have hmaps : Set.MapsTo (fun xy : α × α => φ xy.1) (↑T : Set (α × α))
        (↑V : Set (Fin n → ℤ)) := by
      intro xy hxy
      exact Finset.mem_image.mpr ⟨xy.1, ((hTmem xy).mp hxy).1, rfl⟩
    have h := Finset.card_eq_sum_card_fiberwise (s := T)
      (f := fun xy : α × α => φ xy.1) (t := V) hmaps
    rw [h]
    apply Finset.sum_congr rfl
    intro v hv
    have hfib : T.filter (fun xy : α × α => φ xy.1 = v)
        = (B.filter (fun x => φ x = v)) ×ˢ (B.filter (fun y => φ y = v - z)) := by
      ext xy
      simp only [Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨hxT, hφx⟩
        obtain ⟨hx, hy, heq⟩ := (hTmem xy).mp hxT
        refine ⟨⟨hx, hφx⟩, ⟨hy, ?_⟩⟩
        funext j
        have hj : f j xy.1 - f j xy.2 = z j := heq j
        have hvj : φ xy.1 j = v j := congrFun hφx j
        simp only [φ, Pi.sub_apply] at hvj ⊢
        omega
      · rintro ⟨⟨hx, hφx⟩, ⟨hy, hφy⟩⟩
        refine ⟨(hTmem xy).mpr ⟨hx, hy, ?_⟩, hφx⟩
        intro j
        have h1 : φ xy.1 j = v j := congrFun hφx j
        have h2 : φ xy.2 j = (v - z) j := congrFun hφy j
        simp only [φ, Pi.sub_apply] at h1 h2 ⊢
        omega
    rw [hfib, Finset.card_product]
  have hw := count w
  have h0 : Fintype.card { xy : α × α //
        xy.1 ∈ B ∧ xy.2 ∈ B ∧ ∀ j : Fin n, f j xy.1 - f j xy.2 = (0 : ℤ) }
      = ∑ v ∈ V, N v * N v := by
    have := count (0 : Fin n → ℤ)
    simpa using this
  rw [hw, h0]
  have step : ∀ v : Fin n → ℤ,
      2 * (N v * N (v - w)) ≤ N v * N v + N (v - w) * N (v - w) := by
    intro v
    have h : ((N v : ℤ) - (N (v - w) : ℤ)) ^ 2 ≥ 0 := sq_nonneg _
    have hcast : (2 * (N v * N (v - w)) : ℤ) ≤
        (N v * N v + N (v - w) * N (v - w) : ℤ) := by
      push_cast
      nlinarith
    exact_mod_cast hcast
  have hA : 2 * (∑ v ∈ V, N v * N (v - w)) ≤
      (∑ v ∈ V, N v * N v) + ∑ v ∈ V, N (v - w) * N (v - w) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum (fun v _ => step v)
  have hW : ∑ v ∈ V, N (v - w) * N (v - w) ≤ ∑ v ∈ V, N v * N v := by
    set W : Finset (Fin n → ℤ) := V.image (fun v => v - w) with hWdef
    have hinj : ∀ x ∈ V, ∀ y ∈ V,
        (fun v : Fin n → ℤ => v - w) x = (fun v => v - w) y → x = y := by
      intro x _ y _ hxy
      have h2 : x - w + w = y - w + w := congrArg (fun u => u + w) hxy
      simpa using h2
    have heq : ∑ u ∈ W, N u * N u = ∑ v ∈ V, N (v - w) * N (v - w) := by
      rw [hWdef]
      exact Finset.sum_image hinj
    rw [← heq]
    have h1 : ∑ u ∈ W, N u * N u ≤ ∑ u ∈ V ∪ W, N u * N u :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
        (fun u _ _ => Nat.zero_le _)
    have h2 : ∑ u ∈ V ∪ W, N u * N u = ∑ u ∈ V, N u * N u := by
      have hunion : V ∪ W = V ∪ (W \ V) := by
        ext u; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
      have hzero : ∑ u ∈ W \ V, N u * N u = 0 := by
        apply Finset.sum_eq_zero
        intro u hu
        rw [Finset.mem_sdiff] at hu
        rw [N_zero u hu.2]
        simp
      rw [hunion, Finset.sum_union Finset.disjoint_sdiff, hzero, add_zero]
    linarith
  omega

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
