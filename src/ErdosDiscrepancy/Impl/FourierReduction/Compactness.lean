import Mathlib
import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Impl.FourierReduction.CMFSpace

/-!
# Weak compactness of probability measures on `CMF` (Prokhorov special case)

This file formalizes the compactness step in Tao, *The Erdős discrepancy problem*
(Discrete Analysis 2016:1, arXiv:1509.05363), Section 2 (`\ref{fourier-sec}`):

Given probability measures `ν k` on the compact metrizable space `CMF` whose
`cmfSumSq n`-integrals are bounded for `n ≤ X k` with `X k → ∞`, we extract a
limit probability measure `νlim` satisfying the same bound for all `n`.

The proof follows the classical route: Banach–Alaoglu in the weak-* topology
provides a cluster point `Λ` of the integral functionals on bounded continuous
functions; a Riesz–Markov–Kakutani content construction (implemented here for
compact Hausdorff spaces) produces the representing Borel probability measure.
-/

noncomputable section

open scoped Classical BigOperators ENNReal NNReal BoundedContinuousFunction
open MeasureTheory Filter Topology
open ErdosDiscrepancy.Specs.Statements

namespace ErdosDiscrepancy.Impl.FourierReduction

/-! ## Auxiliary order/filter lemmas -/

lemma clusterPt_mem_of_closed {X : Type*} [TopologicalSpace X] {x : X} {F : Filter X}
    (h : ClusterPt x F) {C : Set X} (hC : IsClosed C) (hCF : C ∈ F) : x ∈ C := by
  have h' : ClusterPt x (𝓟 C) := h.mono ((Filter.le_principal_iff).mpr hCF)
  have hx : x ∈ closure C := mem_closure_iff_clusterPt.mpr h'
  rwa [hC.closure_eq] at hx

lemma exists_pos_one_sub_div_le {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ a / (1 - δ) ≤ b := by
  by_cases ha0 : a = 0
  · refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
    have hb : 0 ≤ b := by linarith
    rw [ha0]
    simpa using hb
  · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hbpos : 0 < b := lt_trans hapos hab
    have h2b : 0 < 2 * b := by linarith
    have hba : 0 < b - a := by linarith
    refine ⟨(b - a) / (2 * b), ?_, ?_, ?_⟩
    · exact div_pos hba h2b
    · rw [div_lt_one h2b]
      linarith
    · have hδlt1 : (b - a) / (2 * b) < 1 := by
        rw [div_lt_one h2b]
        linarith
      have h1 : 0 < 1 - (b - a) / (2 * b) := by linarith
      rw [div_le_iff₀ h1]
      have heq : b * (1 - (b - a) / (2 * b)) = (a + b) / 2 := by
        field_simp [hbpos.ne']
        ring
      rw [heq]
      linarith

/-! ## The Riesz content attached to a positive linear functional -/

section RieszContent

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X]

/-- The content value `c K = inf {Λ f : 0 ≤ f and f ≥ 1 on K}` on compact subsets. -/
def contentOfFun (Λ : (X →ᵇ ℝ) →L[ℝ] ℝ) (K : TopologicalSpace.Compacts X) : ℝ≥0 :=
  sInf { r : ℝ≥0 | ∃ f : X →ᵇ ℝ,
    (∀ x, 0 ≤ f x) ∧ (∀ x ∈ (K : Set X), 1 ≤ f x) ∧ r = (Λ f).toNNReal }

lemma contentOfFun_set_nonempty (Λ : (X →ᵇ ℝ) →L[ℝ] ℝ) (K : TopologicalSpace.Compacts X) :
    { r : ℝ≥0 | ∃ f : X →ᵇ ℝ,
      (∀ x, 0 ≤ f x) ∧ (∀ x ∈ (K : Set X), 1 ≤ f x) ∧ r = (Λ f).toNNReal }.Nonempty :=
  ⟨(Λ (BoundedContinuousFunction.const X 1)).toNNReal,
    BoundedContinuousFunction.const X 1,
    fun x => by simp,
    fun x _ => by simp,
    rfl⟩

lemma contentOfFun_le {Λ : (X →ᵇ ℝ) →L[ℝ] ℝ} {K : TopologicalSpace.Compacts X}
    {f : X →ᵇ ℝ} (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x ∈ (K : Set X), 1 ≤ f x) :
    contentOfFun Λ K ≤ (Λ f).toNNReal :=
  csInf_le ⟨0, fun _ _ => zero_le _⟩ ⟨f, hf0, hf1, rfl⟩

lemma contentOfFun_exists_lt_add (Λ : (X →ᵇ ℝ) →L[ℝ] ℝ)
    (K : TopologicalSpace.Compacts X) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ f : X →ᵇ ℝ, (∀ x, 0 ≤ f x) ∧ (∀ x ∈ (K : Set X), 1 ≤ f x) ∧
      (Λ f).toNNReal < contentOfFun Λ K + ε := by
  have hne := contentOfFun_set_nonempty Λ K
  have hlt : contentOfFun Λ K < contentOfFun Λ K + ε := lt_add_of_pos_right _ hε
  obtain ⟨r, hr, hrlt⟩ := exists_lt_of_csInf_lt hne hlt
  obtain ⟨f, hf0, hf1, rfl⟩ := hr
  exact ⟨f, hf0, hf1, hrlt⟩

lemma contentOfFun_mono (Λ : (X →ᵇ ℝ) →L[ℝ] ℝ) {K₁ K₂ : TopologicalSpace.Compacts X}
    (h : (K₁ : Set X) ⊆ K₂) : contentOfFun Λ K₁ ≤ contentOfFun Λ K₂ := by
  refine le_csInf (contentOfFun_set_nonempty Λ K₂) ?_
  rintro r ⟨f, hf0, hf1, rfl⟩
  exact contentOfFun_le hf0 (fun x hx => hf1 x (h hx))

lemma contentOfFun_sup_le (Λ : (X →ᵇ ℝ) →L[ℝ] ℝ)
    (hpos : ∀ f : X →ᵇ ℝ, (∀ x, 0 ≤ f x) → 0 ≤ Λ f)
    (K₁ K₂ : TopologicalSpace.Compacts X) :
    contentOfFun Λ (K₁ ⊔ K₂) ≤ contentOfFun Λ K₁ + contentOfFun Λ K₂ := by
  refine le_of_forall_pos_le_add ?_
  intro ε hε
  have hε2 : (0 : ℝ≥0) < ε / 2 := half_pos hε
  obtain ⟨f₁, hf₁0, hf₁1, hlt₁⟩ := contentOfFun_exists_lt_add Λ K₁ hε2
  obtain ⟨f₂, hf₂0, hf₂1, hlt₂⟩ := contentOfFun_exists_lt_add Λ K₂ hε2
  have hsum : contentOfFun Λ (K₁ ⊔ K₂) ≤ (Λ (f₁ + f₂)).toNNReal := by
    refine contentOfFun_le ?_ ?_
    · intro x
      simp only [BoundedContinuousFunction.coe_add, Pi.add_apply]
      exact add_nonneg (hf₁0 x) (hf₂0 x)
    · intro x hx
      rw [TopologicalSpace.Compacts.coe_sup] at hx
      simp only [BoundedContinuousFunction.coe_add, Pi.add_apply]
      rcases hx with hx | hx
      · exact le_trans (hf₁1 x hx) (le_add_of_nonneg_right (hf₂0 x))
      · exact le_trans (hf₂1 x hx) (le_add_of_nonneg_left (hf₁0 x))
  have hto : (Λ (f₁ + f₂)).toNNReal = (Λ f₁).toNNReal + (Λ f₂).toNNReal := by
    rw [map_add, Real.toNNReal_add (hpos f₁ hf₁0) (hpos f₂ hf₂0)]
  calc contentOfFun Λ (K₁ ⊔ K₂)
      ≤ (Λ (f₁ + f₂)).toNNReal := hsum
    _ = (Λ f₁).toNNReal + (Λ f₂).toNNReal := hto
    _ ≤ (contentOfFun Λ K₁ + ε / 2) + (contentOfFun Λ K₂ + ε / 2) :=
        (add_lt_add hlt₁ hlt₂).le
    _ = (contentOfFun Λ K₁ + contentOfFun Λ K₂) + (ε / 2 + ε / 2) := by
        simp only [add_assoc, add_left_comm, add_comm]
    _ = contentOfFun Λ K₁ + contentOfFun Λ K₂ + ε := by rw [add_halves]

/-- Convert a compactly supported nonnegative continuous function to a real-valued
bounded continuous function. -/
def ccToBCF (g : CompactlySupportedContinuousMap X ℝ≥0) : X →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun x => ((g x : ℝ≥0) : ℝ), continuous_subtype_val.comp g.continuous⟩

@[simp] lemma ccToBCF_apply (g : CompactlySupportedContinuousMap X ℝ≥0) (x : X) :
    ccToBCF g x = (g x : ℝ) :=
  BoundedContinuousFunction.mkOfCompact_apply _ x

lemma contentOfFun_sup_disjoint (Λ : (X →ᵇ ℝ) →L[ℝ] ℝ)
    (hpos : ∀ f : X →ᵇ ℝ, (∀ x, 0 ≤ f x) → 0 ≤ Λ f)
    {K₁ K₂ : TopologicalSpace.Compacts X} (hdisj : Disjoint (K₁ : Set X) K₂) :
    contentOfFun Λ (K₁ ⊔ K₂) = contentOfFun Λ K₁ + contentOfFun Λ K₂ := by
  refine le_antisymm (contentOfFun_sup_le Λ hpos K₁ K₂) ?_
  refine le_of_forall_pos_le_add ?_
  intro ε hε
  obtain ⟨g, hg0, hg1, hlt⟩ := contentOfFun_exists_lt_add Λ (K₁ ⊔ K₂) hε
  obtain ⟨f₀, f₁, hf₀, hf₁, hfsum⟩ :=
    exists_continuous_add_one_of_isCompact_nnreal (X := X) K₁.isCompact K₂.isCompact
      isCompact_univ hdisj (Set.subset_univ _)
  let h₀ : X →ᵇ ℝ := ccToBCF f₀
  let h₁ : X →ᵇ ℝ := ccToBCF f₁
  have hh₀0 : ∀ x, 0 ≤ h₀ x := fun x => by
    rw [ccToBCF_apply]; exact NNReal.coe_nonneg _
  have hh₁0 : ∀ x, 0 ≤ h₁ x := fun x => by
    rw [ccToBCF_apply]; exact NNReal.coe_nonneg _
  have hsum_point : ∀ x, h₀ x + h₁ x = 1 := by
    intro x
    have hx := hfsum (Set.mem_univ x)
    simp only [Pi.add_apply, Pi.one_apply] at hx
    rw [ccToBCF_apply, ccToBCF_apply]
    exact_mod_cast hx
  have hh₀_one : ∀ x ∈ (K₁ : Set X), h₀ x = 1 := by
    intro x hx
    have := hf₀ hx
    rw [ccToBCF_apply]
    exact_mod_cast this
  have hh₁_one : ∀ x ∈ (K₂ : Set X), h₁ x = 1 := by
    intro x hx
    have := hf₁ hx
    rw [ccToBCF_apply]
    exact_mod_cast this
  let u₀ : X →ᵇ ℝ := h₀ * g
  let u₁ : X →ᵇ ℝ := h₁ * g
  have hu₀0 : ∀ x, 0 ≤ u₀ x := fun x => by
    rw [BoundedContinuousFunction.mul_apply]
    exact mul_nonneg (hh₀0 x) (hg0 x)
  have hu₁0 : ∀ x, 0 ≤ u₁ x := fun x => by
    rw [BoundedContinuousFunction.mul_apply]
    exact mul_nonneg (hh₁0 x) (hg0 x)
  have hu₀1 : ∀ x ∈ (K₁ : Set X), 1 ≤ u₀ x := by
    intro x hx
    have hx' : x ∈ ((K₁ ⊔ K₂ : TopologicalSpace.Compacts X) : Set X) := by
      rw [TopologicalSpace.Compacts.coe_sup]
      exact Or.inl hx
    rw [BoundedContinuousFunction.mul_apply, hh₀_one x hx, one_mul]
    exact hg1 x hx'
  have hu₁1 : ∀ x ∈ (K₂ : Set X), 1 ≤ u₁ x := by
    intro x hx
    have hx' : x ∈ ((K₁ ⊔ K₂ : TopologicalSpace.Compacts X) : Set X) := by
      rw [TopologicalSpace.Compacts.coe_sup]
      exact Or.inr hx
    rw [BoundedContinuousFunction.mul_apply, hh₁_one x hx, one_mul]
    exact hg1 x hx'
  have hc1 : contentOfFun Λ K₁ ≤ (Λ u₀).toNNReal := contentOfFun_le hu₀0 hu₀1
  have hc2 : contentOfFun Λ K₂ ≤ (Λ u₁).toNNReal := contentOfFun_le hu₁0 hu₁1
  have hsplit : u₀ + u₁ = g := by
    apply BoundedContinuousFunction.ext
    intro x
    simp only [BoundedContinuousFunction.coe_add, Pi.add_apply]
    rw [BoundedContinuousFunction.mul_apply, BoundedContinuousFunction.mul_apply,
      ← add_mul, hsum_point x, one_mul]
  have hto : (Λ u₀).toNNReal + (Λ u₁).toNNReal = (Λ g).toNNReal := by
    rw [← Real.toNNReal_add (hpos u₀ hu₀0) (hpos u₁ hu₁0), ← map_add, ← hsplit]
  calc contentOfFun Λ K₁ + contentOfFun Λ K₂
      ≤ (Λ u₀).toNNReal + (Λ u₁).toNNReal := add_le_add hc1 hc2
    _ = (Λ g).toNNReal := hto
    _ ≤ contentOfFun Λ (K₁ ⊔ K₂) + ε := le_of_lt hlt

/-- The content of compact sets associated to a positive linear functional. -/
def contentOfFunContent (Λ : (X →ᵇ ℝ) →L[ℝ] ℝ)
    (hpos : ∀ f : X →ᵇ ℝ, (∀ x, 0 ≤ f x) → 0 ≤ Λ f) : Content X where
  toFun := contentOfFun Λ
  mono' := fun _ _ h => contentOfFun_mono Λ h
  sup_disjoint' := fun K₁ K₂ hdisj _ _ => contentOfFun_sup_disjoint Λ hpos hdisj
  sup_le' := fun K₁ K₂ => contentOfFun_sup_le Λ hpos K₁ K₂

lemma exists_compact_interior_subset {K : Set X} (hK : IsCompact K) {U : Set X}
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ K' : TopologicalSpace.Compacts X,
      K ⊆ interior (K' : Set X) ∧ (K' : Set X) ⊆ U := by
  have hclosed : IsClosed Uᶜ := hU.isClosed_compl
  have hdisj : Disjoint K Uᶜ := by
    rw [Set.disjoint_left]
    intro x hx hxU
    exact hxU (hKU hx)
  obtain ⟨V, W, hVo, hWo, hKV, hUcW, hVW⟩ :=
    normal_separation hK.isClosed hclosed hdisj
  refine ⟨⟨closure V, isClosed_closure.isCompact⟩, ?_, ?_⟩
  · exact subset_trans hKV (interior_maximal subset_closure hVo)
  · have hVWc : V ⊆ Wᶜ := fun x hx hxW => Set.disjoint_left.mp hVW hx hxW
    have hclWc : closure V ⊆ Wᶜ := closure_minimal hVWc hWo.isClosed_compl
    have hWcU : Wᶜ ⊆ U := by
      intro x hx
      by_contra hxU
      exact hx (hUcW hxU)
    exact subset_trans hclWc hWcU

lemma contentOfFun_regular (Λ : (X →ᵇ ℝ) →L[ℝ] ℝ)
    (hpos : ∀ f : X →ᵇ ℝ, (∀ x, 0 ≤ f x) → 0 ≤ Λ f) :
    (contentOfFunContent Λ hpos).ContentRegular := by
  intro K
  refine le_antisymm ?_ ?_
  · refine le_iInf fun K' => le_iInf fun hK' => ?_
    exact ENNReal.coe_le_coe.mpr (contentOfFun_mono Λ (subset_trans hK' interior_subset))
  · refine ENNReal.le_of_forall_pos_le_add ?_
    intro ε hε _
    have hε2 : (0 : ℝ≥0) < ε / 2 := half_pos hε
    obtain ⟨f, hf0, hf1, hflt⟩ := contentOfFun_exists_lt_add Λ K hε2
    let C : ℝ≥0 := contentOfFun Λ K
    let A : ℝ≥0 := (Λ f).toNNReal
    have hA_lt : (A : ℝ) < ((C + ε : ℝ≥0) : ℝ) := by
      have h1 : (A : ℝ) < ((C + ε / 2 : ℝ≥0) : ℝ) := by
        exact_mod_cast hflt
      have h2 : ((C + ε / 2 : ℝ≥0) : ℝ) ≤ ((C + ε : ℝ≥0) : ℝ) := by
        have hle : C + ε / 2 ≤ C + ε := by
          have hhalf_le : ε / 2 ≤ ε := by
            rw [div_le_iff₀ (by norm_num : (0 : ℝ≥0) < 2)]
            simpa using le_mul_of_one_le_right (zero_le ε)
              (show (1 : ℝ≥0) ≤ 2 by norm_num)
          exact add_le_add_left hhalf_le C
        exact_mod_cast hle
      exact lt_of_lt_of_le h1 h2
    have hA_nonneg : 0 ≤ (A : ℝ) := NNReal.coe_nonneg A
    obtain ⟨δ, hδpos, hδlt, hδbound⟩ := exists_pos_one_sub_div_le hA_nonneg hA_lt
    let U : Set X := {x | 1 - δ < f x}
    have hUo : IsOpen U := isOpen_Ioi.preimage f.continuous
    have hKU : (K : Set X) ⊆ U := fun x hx => by
      have := hf1 x hx
      show 1 - δ < f x
      linarith
    obtain ⟨K', hKint, hK'U⟩ := exists_compact_interior_subset K.isCompact hUo hKU
    have h1δpos : 0 < 1 - δ := by linarith
    let h : X →ᵇ ℝ := ((1 - δ)⁻¹) • f
    have hh0 : ∀ x, 0 ≤ h x := fun x => by
      simp only [h, BoundedContinuousFunction.coe_smul, Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr h1δpos.le) (hf0 x)
    have hh1 : ∀ x ∈ (K' : Set X), 1 ≤ h x := by
      intro x hx
      have hxU : x ∈ U := hK'U hx
      have hfx : 1 - δ ≤ f x := le_of_lt hxU
      simp only [h, BoundedContinuousFunction.coe_smul, Pi.smul_apply, smul_eq_mul]
      calc (1 : ℝ) = (1 - δ)⁻¹ * (1 - δ) := by field_simp
        _ ≤ (1 - δ)⁻¹ * f x := by
          exact mul_le_mul_of_nonneg_left hfx (inv_nonneg.mpr h1δpos.le)
    have hcK' : contentOfFun Λ K' ≤ (Λ h).toNNReal := contentOfFun_le hh0 hh1
    have hΛh_eq : Λ h = (1 - δ)⁻¹ * Λ f := by
      change Λ (((1 - δ)⁻¹) • f) = _
      rw [ContinuousLinearMap.map_smul]
      simp [smul_eq_mul]
    have hΛh_le : Λ h ≤ ((C + ε : ℝ≥0) : ℝ) := by
      rw [hΛh_eq]
      have hcoef : (A : ℝ) = Λ f := by
        exact Real.coe_toNNReal (Λ f) (hpos f hf0)
      rw [← hcoef]
      calc (1 - δ)⁻¹ * (A : ℝ) = (A : ℝ) / (1 - δ) := by
            rw [div_eq_mul_inv, mul_comm]
        _ ≤ ((C + ε : ℝ≥0) : ℝ) := hδbound
    have hΛh_nn : (Λ h).toNNReal ≤ C + ε := by
      have hcoe : (((C + ε : ℝ≥0) : ℝ)).toNNReal = C + ε := by
        rw [Real.toNNReal_of_nonneg (NNReal.coe_nonneg _)]
        rfl
      rw [← hcoe]
      exact Real.toNNReal_le_toNNReal hΛh_le
    have hi1 : (⨅ K' : TopologicalSpace.Compacts X,
          ⨅ (_ : (K : Set X) ⊆ interior (K' : Set X)),
            ((contentOfFun Λ K' : ℝ≥0) : ℝ≥0∞)) ≤
        (⨅ (_ : (K : Set X) ⊆ interior (K' : Set X)),
            ((contentOfFun Λ K' : ℝ≥0) : ℝ≥0∞)) :=
      iInf_le (fun K' : TopologicalSpace.Compacts X =>
        ⨅ (_ : (K : Set X) ⊆ interior (K' : Set X)),
          ((contentOfFun Λ K' : ℝ≥0) : ℝ≥0∞)) K'
    have hi2 : (⨅ (_ : (K : Set X) ⊆ interior (K' : Set X)),
          ((contentOfFun Λ K' : ℝ≥0) : ℝ≥0∞)) ≤
        ((contentOfFun Λ K' : ℝ≥0) : ℝ≥0∞) :=
      iInf_le (fun _ : (K : Set X) ⊆ interior (K' : Set X) =>
        ((contentOfFun Λ K' : ℝ≥0) : ℝ≥0∞)) hKint
    calc (⨅ K' : TopologicalSpace.Compacts X,
          ⨅ (_ : (K : Set X) ⊆ interior (K' : Set X)),
            ((contentOfFunContent Λ hpos).toFun K' : ℝ≥0∞))
        ≤ ((contentOfFun Λ K' : ℝ≥0) : ℝ≥0∞) := by
          have : (⨅ K' : TopologicalSpace.Compacts X,
              ⨅ (_ : (K : Set X) ⊆ interior (K' : Set X)),
                ((contentOfFunContent Λ hpos).toFun K' : ℝ≥0∞)) =
              (⨅ K' : TopologicalSpace.Compacts X,
                ⨅ (_ : (K : Set X) ⊆ interior (K' : Set X)),
                  ((contentOfFun Λ K' : ℝ≥0) : ℝ≥0∞)) := rfl
          rw [this]
          exact hi1.trans hi2
      _ ≤ ((C + ε : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_le_coe.mpr (hcK'.trans hΛh_nn)
      _ = ((contentOfFun Λ K : ℝ≥0) : ℝ≥0∞) + (ε : ℝ≥0∞) := by
          rw [ENNReal.coe_add]

/-- The content is a probability measure when `Λ` is unital. -/
lemma contentOfFun_measure_univ (Λ : (X →ᵇ ℝ) →L[ℝ] ℝ)
    (hpos : ∀ f : X →ᵇ ℝ, (∀ x, 0 ≤ f x) → 0 ≤ Λ f)
    (hunit : Λ (1 : X →ᵇ ℝ) = 1) :
    (contentOfFunContent Λ hpos).measure (Set.univ : Set X) = 1 := by
  have hreg := contentOfFun_regular Λ hpos
  have hmeasure_top : (contentOfFunContent Λ hpos).measure (Set.univ : Set X) =
      ((contentOfFun Λ (⊤ : TopologicalSpace.Compacts X) : ℝ≥0) : ℝ≥0∞) := by
    rw [← TopologicalSpace.Compacts.coe_top]
    exact Content.measure_eq_content_of_regular (contentOfFunContent Λ hpos) hreg ⊤
  have hctop : contentOfFun Λ (⊤ : TopologicalSpace.Compacts X) = 1 := by
    refine le_antisymm ?_ ?_
    · have := contentOfFun_le (Λ := Λ) (K := (⊤ : TopologicalSpace.Compacts X))
        (f := (1 : X →ᵇ ℝ)) (by intro x; simp) (by
          intro x _
          rw [BoundedContinuousFunction.coe_one, Pi.one_apply])
      rw [hunit, Real.toNNReal_one] at this
      exact this
    · refine le_csInf (contentOfFun_set_nonempty Λ ⊤) ?_
      rintro r ⟨f, hf0, hf1, rfl⟩
      have hfge : ∀ x, (1 : ℝ) ≤ f x := by
        intro x
        have hx : x ∈ ((⊤ : TopologicalSpace.Compacts X) : Set X) := by
          rw [TopologicalSpace.Compacts.coe_top]
          exact Set.mem_univ x
        exact hf1 x hx
      have hdiff_nonneg : ∀ x, 0 ≤ (f - 1 : X →ᵇ ℝ) x := by
        intro x
        simp only [BoundedContinuousFunction.coe_sub, Pi.sub_apply]
        simp [hfge x]
      have hΛsub : 0 ≤ Λ (f - 1) := hpos _ hdiff_nonneg
      have hsub : Λ (f - 1) = Λ f - 1 := by
        rw [map_sub]
        simp [hunit]
      have hΛf : (1 : ℝ) ≤ Λ f := by linarith
      have hto := Real.toNNReal_le_toNNReal hΛf
      rwa [Real.toNNReal_one] at hto
  rw [hmeasure_top, hctop]
  norm_num

end RieszContent

end ErdosDiscrepancy.Impl.FourierReduction

namespace ErdosDiscrepancy.Impl.FourierReduction

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X]

variable (Λ : (X →ᵇ ℝ) →L[ℝ] ℝ)
  (hpos : ∀ f : X →ᵇ ℝ, (∀ x, 0 ≤ f x) → 0 ≤ Λ f)
  (hunit : Λ (1 : X →ᵇ ℝ) = 1)

lemma contentOfFun_measure_compacts (K : TopologicalSpace.Compacts X) :
    (contentOfFunContent Λ hpos).measure (K : Set X) =
      ((contentOfFun Λ K : ℝ≥0) : ℝ≥0∞) :=
  Content.measure_eq_content_of_regular (contentOfFunContent Λ hpos)
    (contentOfFun_regular Λ hpos) K

lemma contentOfFun_le_measure_open {K : TopologicalSpace.Compacts X} {U : Set X}
    (hU : IsOpen U) (hKU : (K : Set X) ⊆ U) :
    ((contentOfFun Λ K : ℝ≥0) : ℝ≥0∞) ≤ (contentOfFunContent Λ hpos).measure U := by
  rw [Content.measure_apply _ hU.measurableSet, Content.outerMeasure_of_isOpen _ U hU]
  exact Content.le_innerContent _ K ⟨U, hU⟩ hKU

lemma sum_ge_floor (N : ℕ) (hN : 1 ≤ N) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (N : ℝ) * t - 1 ≤
      ((Finset.filter (fun i : ℕ => (i : ℝ) / (N : ℝ) ≤ t) (Finset.Icc 1 N)).card : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  set k := Nat.floor ((N : ℝ) * t)
  have hk_le_N : k ≤ N := by
    have hle : (N : ℝ) * t ≤ (N : ℝ) := by nlinarith
    calc k ≤ Nat.floor (N : ℝ) := Nat.floor_mono hle
      _ = N := Nat.floor_natCast N
  have hsub : Finset.Icc 1 k ⊆
      Finset.filter (fun i : ℕ => (i : ℝ) / (N : ℝ) ≤ t) (Finset.Icc 1 N) := by
    intro i hi
    rw [Finset.mem_filter, Finset.mem_Icc] at *
    rcases hi with ⟨hi1, hik⟩
    refine ⟨⟨hi1, hik.trans hk_le_N⟩, ?_⟩
    have hik' : (i : ℝ) ≤ (k : ℝ) := by exact_mod_cast hik
    have hk_le : (k : ℝ) ≤ (N : ℝ) * t := Nat.floor_le (mul_nonneg hNpos.le ht0)
    have hle : (i : ℝ) ≤ (N : ℝ) * t := le_trans hik' hk_le
    rw [div_le_iff₀ hNpos]
    simpa [mul_comm] using hle
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hcard
  have hcard' : k ≤ (Finset.filter (fun i : ℕ => (i : ℝ) / (N : ℝ) ≤ t)
      (Finset.Icc 1 N)).card := by
    simpa using hcard
  have hfloor : (N : ℝ) * t < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hk_real : k ≤ (Finset.filter (fun i : ℕ => (i : ℝ) / (N : ℝ) ≤ t)
      (Finset.Icc 1 N)).card := hcard'
  have hk_real' : (k : ℝ) ≤
      ((Finset.filter (fun i : ℕ => (i : ℝ) / (N : ℝ) ≤ t)
        (Finset.Icc 1 N)).card : ℝ) := by exact_mod_cast hk_real
  linarith

lemma lambda_le_measure_open (hunit : Λ (1 : X →ᵇ ℝ) = 1) {U : Set X} (hU : IsOpen U) {g : X →ᵇ ℝ}
    (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1) (hvan : ∀ x ∉ U, g x = 0) :
    Λ g ≤ ((contentOfFunContent Λ hpos).measure U).toReal := by
  haveI hprob : IsProbabilityMeasure (contentOfFunContent Λ hpos).measure :=
    ⟨contentOfFun_measure_univ Λ hpos hunit⟩
  refine le_of_forall_pos_le_add ?_
  intro ε hε
  obtain ⟨N, hNgt⟩ := exists_nat_gt (2 / ε)
  have hNreal_pos : (0 : ℝ) < (N : ℝ) := lt_trans (by positivity) hNgt
  have hN1 : 1 ≤ N := by
    have : 0 < N := by exact_mod_cast hNreal_pos
    exact this
  have hNreal : (0 : ℝ) < (N : ℝ) := hNreal_pos
  let K : ℕ → TopologicalSpace.Compacts X := fun i =>
    ⟨{x | (i : ℝ) / (N : ℝ) ≤ g x},
      (isClosed_le continuous_const g.continuous).isCompact⟩
  let εN : ℝ≥0 := 1 / (N : ℝ≥0)
  have hεNpos : 0 < εN := by
    simp only [εN]
    exact div_pos zero_lt_one (by exact_mod_cast hN1)
  let gi : ℕ → X →ᵇ ℝ := fun i =>
    if h : i ∈ Finset.Icc 1 N then
      Classical.choose (contentOfFun_exists_lt_add Λ (K i) hεNpos)
    else 0
  have hgi_spec : ∀ i ∈ Finset.Icc 1 N,
      (∀ x, 0 ≤ gi i x) ∧ (∀ x ∈ (K i : Set X), 1 ≤ gi i x) ∧
        (Λ (gi i)).toNNReal < contentOfFun Λ (K i) + εN := by
    intro i hi
    simp only [gi, dif_pos hi]
    exact Classical.choose_spec (contentOfFun_exists_lt_add Λ (K i) hεNpos)
  have hg_pointwise : ∀ x : X,
      g x ≤ (1 / (N : ℝ)) * (∑ i ∈ Finset.Icc 1 N, gi i x) + 1 / (N : ℝ) := by
    intro x
    set t := g x with ht_def
    have ht0 : 0 ≤ t := hg0 x
    have ht1 : t ≤ 1 := hg1 x
    have hcount := sum_ge_floor N hN1 t ht0 ht1
    have hsum_ge : ((Finset.filter (fun i : ℕ => (i : ℝ) / (N : ℝ) ≤ t)
        (Finset.Icc 1 N)).card : ℝ) ≤ ∑ i ∈ Finset.Icc 1 N, gi i x := by
      have hcard_eq : ((Finset.filter (fun i : ℕ => (i : ℝ) / (N : ℝ) ≤ t)
          (Finset.Icc 1 N)).card : ℝ) =
          ∑ i ∈ Finset.Icc 1 N, (if (i : ℝ) / (N : ℝ) ≤ t then (1 : ℝ) else 0) := by
        rw [Finset.sum_boole]
      rw [hcard_eq]
      refine Finset.sum_le_sum fun i hi => ?_
      split_ifs with hcond
      · have hx : x ∈ (K i : Set X) := hcond
        exact (hgi_spec i hi).2.1 x hx
      · exact (hgi_spec i hi).1 x
    have hmul : (N : ℝ) * t ≤ (∑ i ∈ Finset.Icc 1 N, gi i x) + 1 := by linarith
    rw [one_div]
    calc t = (N : ℝ)⁻¹ * ((N : ℝ) * t) := by field_simp [hNreal.ne']
      _ ≤ (N : ℝ)⁻¹ * ((∑ i ∈ Finset.Icc 1 N, gi i x) + 1) := by
          exact mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hNreal.le)
      _ = (N : ℝ)⁻¹ * (∑ i ∈ Finset.Icc 1 N, gi i x) + (N : ℝ)⁻¹ := by ring
  let Gsum : X →ᵇ ℝ := ∑ i ∈ Finset.Icc 1 N, gi i
  let F : X →ᵇ ℝ := ((1 / (N : ℝ)) • Gsum) + ((1 / (N : ℝ)) • (1 : X →ᵇ ℝ))
  have hF_apply : ∀ x : X, F x = (1 / (N : ℝ)) * (∑ i ∈ Finset.Icc 1 N, gi i x) + 1 / (N : ℝ) := by
    intro x
    simp only [F, Gsum, BoundedContinuousFunction.coe_add, Pi.add_apply,
      BoundedContinuousFunction.coe_smul, Pi.smul_apply, smul_eq_mul,
      BoundedContinuousFunction.coe_sum, Finset.sum_apply]
    simp [BoundedContinuousFunction.coe_one]
  have hg_le_F : ∀ x, g x ≤ F x := fun x => by
    rw [hF_apply]
    exact hg_pointwise x
  have hΛ_le : Λ g ≤ Λ F := by
    have hdiff : ∀ x, 0 ≤ (F - g) x := by
      intro x
      simp only [BoundedContinuousFunction.coe_sub, Pi.sub_apply]
      linarith [hg_le_F x]
    have h := hpos (F - g) hdiff
    rw [map_sub] at h
    linarith
  have hΛF : Λ F = (1 / (N : ℝ)) * (∑ i ∈ Finset.Icc 1 N, Λ (gi i)) + 1 / (N : ℝ) := by
    simp only [F, map_add, ContinuousLinearMap.map_smul, map_sum]
    rw [map_sum]
    simp [hunit, smul_eq_mul]
  have hKsub : ∀ i ∈ Finset.Icc 1 N, (K i : Set X) ⊆ U := by
    intro i hi x hx
    by_contra hxU
    have hgx : g x = 0 := hvan x hxU
    have hle : (i : ℝ) / (N : ℝ) ≤ 0 := by
      have hx' : (i : ℝ) / (N : ℝ) ≤ g x := hx
      simpa [hgx] using hx'
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hipos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hi1)
    have hposdiv : (0 : ℝ) < (i : ℝ) / (N : ℝ) := div_pos hipos hNreal
    linarith
  have hterm : ∀ i ∈ Finset.Icc 1 N,
      Λ (gi i) ≤ ((contentOfFunContent Λ hpos).measure U).toReal + 1 / (N : ℝ) := by
    intro i hi
    have hlt := (hgi_spec i hi).2.2
    have hnn : 0 ≤ Λ (gi i) := hpos (gi i) (hgi_spec i hi).1
    have hreal_lt : Λ (gi i) < ((contentOfFun Λ (K i) : ℝ≥0) : ℝ) + 1 / (N : ℝ) := by
      have hcoe : ((Λ (gi i)).toNNReal : ℝ) = Λ (gi i) := Real.coe_toNNReal _ hnn
      have hcoele : ((contentOfFun Λ (K i) + εN : ℝ≥0) : ℝ) =
          ((contentOfFun Λ (K i) : ℝ≥0) : ℝ) + 1 / (N : ℝ) := by
        rw [NNReal.coe_add]
        simp [εN]
      have hlt' : ((Λ (gi i)).toNNReal : ℝ) <
          ((contentOfFun Λ (K i) + εN : ℝ≥0) : ℝ) := by
        exact_mod_cast hlt
      linarith
    have hcomp_le : ((contentOfFun Λ (K i) : ℝ≥0) : ℝ) ≤
        ((contentOfFunContent Λ hpos).measure U).toReal := by
      have hENN := contentOfFun_le_measure_open Λ hpos (hU := hU) (hKU := hKsub i hi)
      have hto := ENNReal.toReal_mono (measure_ne_top _ U) hENN
      simpa [ENNReal.coe_toReal] using hto
    linarith
  have hsum_terms : ∑ i ∈ Finset.Icc 1 N, Λ (gi i) ≤
      (N : ℝ) * (((contentOfFunContent Λ hpos).measure U).toReal + 1 / (N : ℝ)) := by
    calc ∑ i ∈ Finset.Icc 1 N, Λ (gi i)
        ≤ ∑ i ∈ Finset.Icc 1 N,
            (((contentOfFunContent Λ hpos).measure U).toReal + 1 / (N : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = ((Finset.Icc 1 N).card : ℝ) *
            (((contentOfFunContent Λ hpos).measure U).toReal + 1 / (N : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (N : ℝ) * (((contentOfFunContent Λ hpos).measure U).toReal + 1 / (N : ℝ)) := by
          congr 1
          rw [Nat.card_Icc]
          simp
  have hΛg_bound : Λ g ≤ ((contentOfFunContent Λ hpos).measure U).toReal + 2 / (N : ℝ) := by
    calc Λ g ≤ Λ F := hΛ_le
      _ = (1 / (N : ℝ)) * (∑ i ∈ Finset.Icc 1 N, Λ (gi i)) + 1 / (N : ℝ) := hΛF
      _ ≤ (1 / (N : ℝ)) *
            ((N : ℝ) * (((contentOfFunContent Λ hpos).measure U).toReal + 1 / (N : ℝ))) +
            1 / (N : ℝ) := by
          gcongr
      _ = ((contentOfFunContent Λ hpos).measure U).toReal + 2 / (N : ℝ) := by
          field_simp [hNreal.ne']
          ring
  have h2N_le : 2 / (N : ℝ) ≤ ε := by
    have h2 : (2 : ℝ) < (N : ℝ) * ε := by
      rw [div_lt_iff₀ hε] at hNgt
      linarith
    rw [div_le_iff₀ hNreal]
    linarith
  linarith

end ErdosDiscrepancy.Impl.FourierReduction

namespace ErdosDiscrepancy.Impl.FourierReduction

section IntegralIdentityAux

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X]

variable (Λ : (X →ᵇ ℝ) →L[ℝ] ℝ)
  (hpos : ∀ f : X →ᵇ ℝ, (∀ x, 0 ≤ f x) → 0 ≤ Λ f)
  (hunit : Λ (1 : X →ᵇ ℝ) = 1)

include hpos hunit in
lemma contentOfFun_top : contentOfFun Λ (⊤ : TopologicalSpace.Compacts X) = 1 := by
  refine le_antisymm ?_ ?_
  · have := contentOfFun_le (Λ := Λ) (K := (⊤ : TopologicalSpace.Compacts X))
      (f := (1 : X →ᵇ ℝ)) (by intro x; simp) (by
        intro x _
        rw [BoundedContinuousFunction.coe_one, Pi.one_apply])
    rw [hunit, Real.toNNReal_one] at this
    exact this
  · refine le_csInf (contentOfFun_set_nonempty Λ ⊤) ?_
    rintro r ⟨f, hf0, hf1, rfl⟩
    have hfge : ∀ x, (1 : ℝ) ≤ f x := by
      intro x
      have hx : x ∈ ((⊤ : TopologicalSpace.Compacts X) : Set X) := by
        rw [TopologicalSpace.Compacts.coe_top]
        exact Set.mem_univ x
      exact hf1 x hx
    have hdiff_nonneg : ∀ x, 0 ≤ (f - 1 : X →ᵇ ℝ) x := by
      intro x
      simp only [BoundedContinuousFunction.coe_sub, Pi.sub_apply]
      simp [hfge x]
    have hΛsub : 0 ≤ Λ (f - 1) := hpos _ hdiff_nonneg
    have hsub : Λ (f - 1) = Λ f - 1 := by
      rw [ContinuousLinearMap.map_sub]
      simp [hunit]
    have hΛf : (1 : ℝ) ≤ Λ f := by linarith
    have hto := Real.toNNReal_le_toNNReal hΛf
    rwa [Real.toNNReal_one] at hto

lemma exists_zero_one_separating {s t : Set X} (hs : IsClosed s) (ht : IsClosed t)
    (hdisj : Disjoint s t) :
    ∃ g : X →ᵇ ℝ, (∀ x, 0 ≤ g x) ∧ (∀ x, g x ≤ 1) ∧
      (∀ x ∈ s, g x = 0) ∧ (∀ x ∈ t, g x = 1) := by
  obtain ⟨φ, hφs, hφt, hφr⟩ := exists_continuous_zero_one_of_isClosed hs ht hdisj
  refine ⟨BoundedContinuousFunction.mkOfCompact φ, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [BoundedContinuousFunction.mkOfCompact_apply]
    exact (hφr x).1
  · intro x
    rw [BoundedContinuousFunction.mkOfCompact_apply]
    exact (hφr x).2
  · intro x hx
    rw [BoundedContinuousFunction.mkOfCompact_apply]
    exact hφs hx
  · intro x hx
    rw [BoundedContinuousFunction.mkOfCompact_apply]
    exact hφt hx

/-- The compact superlevel set `{x | i / N ≤ f x}`. -/
def compactLevel (f : X →ᵇ ℝ) (N i : ℕ) : TopologicalSpace.Compacts X :=
  ⟨{x | (i : ℝ) / (N : ℝ) ≤ f x},
    (isClosed_le continuous_const f.continuous).isCompact⟩

/-- The open strict superlevel set `{x | (i - 1) / N < f x}`. -/
def openLevel (f : X →ᵇ ℝ) (N i : ℕ) : Set X :=
  {x | ((i : ℝ) - 1) / (N : ℝ) < f x}

lemma openLevel_isOpen (f : X →ᵇ ℝ) (N i : ℕ) : IsOpen (openLevel f N i) :=
  isOpen_lt continuous_const f.continuous

lemma compactLevel_subset_openLevel (f : X →ᵇ ℝ) {N : ℕ} (hN : 1 ≤ N) (i : ℕ) :
    (compactLevel f N i : Set X) ⊆ openLevel f N i := by
  intro x hx
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hx' : (i : ℝ) / (N : ℝ) ≤ f x := hx
  show ((i : ℝ) - 1) / (N : ℝ) < f x
  have : ((i : ℝ) - 1) / (N : ℝ) < (i : ℝ) / (N : ℝ) := by
    rw [div_lt_div_iff₀ hNpos hNpos]
    · nlinarith
  linarith

lemma compactLevel_zero (f : X →ᵇ ℝ) (hf0 : ∀ x, 0 ≤ f x) (N : ℕ) :
    compactLevel f N 0 = ⊤ := by
  apply TopologicalSpace.Compacts.ext
  rw [TopologicalSpace.Compacts.coe_top]
  ext x
  simp only [compactLevel, TopologicalSpace.Compacts.coe_mk, Set.mem_setOf_eq,
    Set.mem_univ, iff_true]
  simp [hf0 x]

lemma sum_ite_K_le (N : ℕ) (hN : 1 ≤ N) (t : ℝ) (ht0 : 0 ≤ t) :
    (∑ i ∈ Finset.Icc 1 N,
      (if (i : ℝ) / (N : ℝ) ≤ t then (1 : ℝ) else 0)) ≤ (N : ℝ) * t := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  rw [Finset.sum_boole]
  set k := Nat.floor ((N : ℝ) * t)
  have hsub : Finset.filter (fun i : ℕ => (i : ℝ) / (N : ℝ) ≤ t) (Finset.Icc 1 N) ⊆
      Finset.Icc 1 k := by
    intro i hi
    rw [Finset.mem_filter, Finset.mem_Icc] at hi
    rcases hi with ⟨⟨hi1, _hiN⟩, hcond⟩
    rw [Finset.mem_Icc]
    refine ⟨hi1, ?_⟩
    have hle : (i : ℝ) ≤ (N : ℝ) * t := by
      have := (div_le_iff₀ hNpos).mp hcond
      linarith
    exact Nat.le_floor hle
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hcard
  have hcard' : (Finset.filter (fun i : ℕ => (i : ℝ) / (N : ℝ) ≤ t)
      (Finset.Icc 1 N)).card ≤ k := by
    simpa using hcard
  have hk : (k : ℝ) ≤ (N : ℝ) * t := Nat.floor_le (mul_nonneg hNpos.le ht0)
  exact le_trans (by exact_mod_cast hcard') hk

lemma sum_ite_V_le (N : ℕ) (hN : 1 ≤ N) (t : ℝ) (ht0 : 0 ≤ t) :
    (∑ i ∈ Finset.Icc 1 N,
      (if ((i : ℝ) - 1) / (N : ℝ) < t then (1 : ℝ) else 0)) ≤ (N : ℝ) * t + 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  rw [Finset.sum_boole]
  set k := Nat.floor ((N : ℝ) * t)
  have hsub : Finset.filter (fun i : ℕ => ((i : ℝ) - 1) / (N : ℝ) < t) (Finset.Icc 1 N) ⊆
      Finset.Icc 1 (k + 1) := by
    intro i hi
    rw [Finset.mem_filter, Finset.mem_Icc] at hi
    rcases hi with ⟨⟨hi1, _hiN⟩, hcond⟩
    rw [Finset.mem_Icc]
    refine ⟨hi1, ?_⟩
    have hlt : (i : ℝ) - 1 < (N : ℝ) * t := by
      have := (div_lt_iff₀ hNpos).mp hcond
      linarith
    have hklt : (N : ℝ) * t < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    by_contra hgt
    have hge : k + 1 < i := by omega
    have hge2 : k + 2 ≤ i := by omega
    have hge2' : ((k : ℝ) + 2) ≤ (i : ℝ) := by exact_mod_cast hge2
    linarith
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hcard
  have hcard' : (Finset.filter (fun i : ℕ => ((i : ℝ) - 1) / (N : ℝ) < t)
      (Finset.Icc 1 N)).card ≤ k + 1 := by
    simpa using hcard
  have hk : (k : ℝ) ≤ (N : ℝ) * t := Nat.floor_le (mul_nonneg hNpos.le ht0)
  have hcard'' : ((Finset.filter (fun i : ℕ => ((i : ℝ) - 1) / (N : ℝ) < t)
      (Finset.Icc 1 N)).card : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hcard'
  linarith

lemma exists_urysohn_family (f : X →ᵇ ℝ) (N : ℕ) :
    ∃ gi : ℕ → X →ᵇ ℝ, ∀ i ∈ Finset.Icc 1 N,
      (∀ x, 0 ≤ gi i x) ∧ (∀ x, gi i x ≤ 1) ∧
      (∀ x, (i : ℝ) / (N : ℝ) ≤ f x → gi i x = 1) ∧
      (∀ x, ¬ (((i : ℝ) - 1) / (N : ℝ) < f x) → gi i x = 0) := by
  have h : ∀ i : ℕ, ∃ g : X →ᵇ ℝ,
      i ∈ Finset.Icc 1 N →
        (∀ x, 0 ≤ g x) ∧ (∀ x, g x ≤ 1) ∧
        (∀ x, (i : ℝ) / (N : ℝ) ≤ f x → g x = 1) ∧
        (∀ x, ¬ (((i : ℝ) - 1) / (N : ℝ) < f x) → g x = 0) := by
    intro i
    by_cases hi : i ∈ Finset.Icc 1 N
    · have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hiN : i ≤ N := (Finset.mem_Icc.mp hi).2
      have hN1 : 1 ≤ N := le_trans hi1 hiN
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
      let s : Set X := {x | ¬ (((i : ℝ) - 1) / (N : ℝ) < f x)}
      let t : Set X := {x | (i : ℝ) / (N : ℝ) ≤ f x}
      have hs : IsClosed s := by
        have hopen : IsOpen {x | ((i : ℝ) - 1) / (N : ℝ) < f x} :=
          isOpen_lt continuous_const f.continuous
        exact hopen.isClosed_compl
      have ht : IsClosed t := isClosed_le continuous_const f.continuous
      have hdisj : Disjoint s t := by
        rw [Set.disjoint_left]
        intro x hxs hxt
        apply hxs
        have hxle : (i : ℝ) / (N : ℝ) ≤ f x := hxt
        have hlt : ((i : ℝ) - 1) / (N : ℝ) < (i : ℝ) / (N : ℝ) := by
          rw [div_lt_div_iff₀ hNpos hNpos]
          · nlinarith
        linarith
      obtain ⟨g, hg0, hg1, hgs, hgt⟩ := exists_zero_one_separating hs ht hdisj
      refine ⟨g, fun _ => ⟨hg0, hg1, ?_, ?_⟩⟩
      · intro x hx
        exact hgt x hx
      · intro x hx
        exact hgs x hx
    · exact ⟨0, fun hmem => absurd hmem hi⟩
  choose gi hgi using h
  exact ⟨gi, fun i hi => hgi i hi⟩

lemma pointwise_ite_le_gsum {f : X →ᵇ ℝ} {N : ℕ} {gi : ℕ → X →ᵇ ℝ}
    (hgi : ∀ i ∈ Finset.Icc 1 N,
      (∀ x, 0 ≤ gi i x) ∧ (∀ x, gi i x ≤ 1) ∧
      (∀ x, (i : ℝ) / (N : ℝ) ≤ f x → gi i x = 1) ∧
      (∀ x, ¬ (((i : ℝ) - 1) / (N : ℝ) < f x) → gi i x = 0))
    (x : X) :
    (∑ i ∈ Finset.Icc 1 N, (if (i : ℝ) / (N : ℝ) ≤ f x then (1 : ℝ) else 0)) ≤
      ∑ i ∈ Finset.Icc 1 N, gi i x := by
  refine Finset.sum_le_sum fun i hi => ?_
  split_ifs with hc
  · rw [(hgi i hi).2.2.1 x hc]
  · exact (hgi i hi).1 x

lemma pointwise_gsum_le_ite {f : X →ᵇ ℝ} {N : ℕ} {gi : ℕ → X →ᵇ ℝ}
    (hgi : ∀ i ∈ Finset.Icc 1 N,
      (∀ x, 0 ≤ gi i x) ∧ (∀ x, gi i x ≤ 1) ∧
      (∀ x, (i : ℝ) / (N : ℝ) ≤ f x → gi i x = 1) ∧
      (∀ x, ¬ (((i : ℝ) - 1) / (N : ℝ) < f x) → gi i x = 0))
    (x : X) :
    (∑ i ∈ Finset.Icc 1 N, gi i x) ≤
      ∑ i ∈ Finset.Icc 1 N, (if ((i : ℝ) - 1) / (N : ℝ) < f x then (1 : ℝ) else 0) := by
  refine Finset.sum_le_sum fun i hi => ?_
  split_ifs with hc
  · exact (hgi i hi).2.1 x
  · rw [(hgi i hi).2.2.2 x hc]

lemma sum_Icc_pred_eq (g : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ∑ i ∈ Finset.Icc 1 N, g (i - 1) = g 0 + ∑ i ∈ Finset.Icc 1 (N - 1), g i := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
      have h1 : ∑ i ∈ Finset.Icc 1 (N + 1), g (i - 1) =
          ∑ i ∈ Finset.Icc 1 N, g (i - 1) + g N := by
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1)]
        simp
      have h2 : ∑ i ∈ Finset.Icc 1 N, g i =
          ∑ i ∈ Finset.Icc 1 (N - 1), g i + g N := by
        conv_lhs => rw [show N = (N - 1) + 1 by omega]
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ (N - 1) + 1)]
        rw [Nat.sub_add_cancel hN]
      rw [h1, ih, show N + 1 - 1 = N by omega, h2]
      ring

end IntegralIdentityAux

end ErdosDiscrepancy.Impl.FourierReduction

namespace ErdosDiscrepancy.Impl.FourierReduction

section IntegralIdentityMain

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X]

variable (Λ : (X →ᵇ ℝ) →L[ℝ] ℝ)
  (hpos : ∀ f : X →ᵇ ℝ, (∀ x, 0 ≤ f x) → 0 ≤ Λ f)

lemma le_of_forall_nat_add {a b : ℝ}
    (h : ∀ N : ℕ, 1 ≤ N → a ≤ b + 2 / (N : ℝ)) : a ≤ b := by
  refine le_of_forall_pos_le_add ?_
  intro ε hε
  obtain ⟨N, hNgt⟩ := exists_nat_gt (2 / ε)
  have hNreal : (0 : ℝ) < (N : ℝ) := lt_trans (by positivity) hNgt
  have hN1 : 1 ≤ N := by
    have : 0 < N := by exact_mod_cast hNreal
    exact this
  have h2N : 2 / (N : ℝ) ≤ ε := by
    have h2 : (2 : ℝ) < (N : ℝ) * ε := by
      rw [div_lt_iff₀ hε] at hNgt
      linarith
    rw [div_le_iff₀ hNreal]
    linarith
  linarith [h N hN1]

lemma pointwise_s_le_f {f : X →ᵇ ℝ} {N : ℕ} (hN : 1 ≤ N) (hf0 : ∀ x, 0 ≤ f x) (x : X) :
    (1 / (N : ℝ)) * (∑ i ∈ Finset.Icc 1 N,
      (if (i : ℝ) / (N : ℝ) ≤ f x then (1 : ℝ) else 0)) ≤ f x := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hsum := sum_ite_K_le N hN (f x) (hf0 x)
  rw [one_div]
  calc (N : ℝ)⁻¹ * (∑ i ∈ Finset.Icc 1 N,
        (if (i : ℝ) / (N : ℝ) ≤ f x then (1 : ℝ) else 0))
      ≤ (N : ℝ)⁻¹ * ((N : ℝ) * f x) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hNpos.le)
    _ = f x := by field_simp [hNpos.ne']

lemma pointwise_f_le_s_add {f : X →ᵇ ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) (x : X) :
    f x ≤ (1 / (N : ℝ)) * (∑ i ∈ Finset.Icc 1 N,
      (if (i : ℝ) / (N : ℝ) ≤ f x then (1 : ℝ) else 0)) + 1 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hlow := sum_ge_floor N hN (f x) (hf0 x) (hf1 x)
  have hsum_eq : (∑ i ∈ Finset.Icc 1 N,
      (if (i : ℝ) / (N : ℝ) ≤ f x then (1 : ℝ) else 0)) =
      ((Finset.filter (fun i : ℕ => (i : ℝ) / (N : ℝ) ≤ f x)
        (Finset.Icc 1 N)).card : ℝ) := by
    rw [Finset.sum_boole]
  have hlow_sum : (N : ℝ) * f x - 1 ≤
      ∑ i ∈ Finset.Icc 1 N, (if (i : ℝ) / (N : ℝ) ≤ f x then (1 : ℝ) else 0) := by
    rw [hsum_eq]
    exact hlow
  have hmul : (N : ℝ) * f x ≤
      (∑ i ∈ Finset.Icc 1 N,
        (if (i : ℝ) / (N : ℝ) ≤ f x then (1 : ℝ) else 0)) + 1 := by linarith
  rw [one_div]
  calc f x = (N : ℝ)⁻¹ * ((N : ℝ) * f x) := by field_simp [hNpos.ne']
    _ ≤ (N : ℝ)⁻¹ * ((∑ i ∈ Finset.Icc 1 N,
          (if (i : ℝ) / (N : ℝ) ≤ f x then (1 : ℝ) else 0)) + 1) :=
        mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hNpos.le)
    _ = (N : ℝ)⁻¹ * (∑ i ∈ Finset.Icc 1 N,
          (if (i : ℝ) / (N : ℝ) ≤ f x then (1 : ℝ) else 0)) + (N : ℝ)⁻¹ := by ring

lemma pointwise_f_le_gsum_add {f : X →ᵇ ℝ} {N : ℕ} (hN : 1 ≤ N)
    {gi : ℕ → X →ᵇ ℝ}
    (hgi : ∀ i ∈ Finset.Icc 1 N,
      (∀ x, 0 ≤ gi i x) ∧ (∀ x, gi i x ≤ 1) ∧
      (∀ x, (i : ℝ) / (N : ℝ) ≤ f x → gi i x = 1) ∧
      (∀ x, ¬ (((i : ℝ) - 1) / (N : ℝ) < f x) → gi i x = 0))
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) (x : X) :
    f x ≤ (1 / (N : ℝ)) * (∑ i ∈ Finset.Icc 1 N, gi i x) + 1 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hlow := sum_ge_floor N hN (f x) (hf0 x) (hf1 x)
  have hsum_eq : (∑ i ∈ Finset.Icc 1 N,
      (if (i : ℝ) / (N : ℝ) ≤ f x then (1 : ℝ) else 0)) =
      ((Finset.filter (fun i : ℕ => (i : ℝ) / (N : ℝ) ≤ f x)
        (Finset.Icc 1 N)).card : ℝ) := by
    rw [Finset.sum_boole]
  have hlow_sum : (N : ℝ) * f x - 1 ≤
      ∑ i ∈ Finset.Icc 1 N, (if (i : ℝ) / (N : ℝ) ≤ f x then (1 : ℝ) else 0) := by
    rw [hsum_eq]
    exact hlow
  have hle_g := pointwise_ite_le_gsum hgi x
  have hmul : (N : ℝ) * f x ≤ (∑ i ∈ Finset.Icc 1 N, gi i x) + 1 := by linarith
  rw [one_div]
  calc f x = (N : ℝ)⁻¹ * ((N : ℝ) * f x) := by field_simp [hNpos.ne']
    _ ≤ (N : ℝ)⁻¹ * ((∑ i ∈ Finset.Icc 1 N, gi i x) + 1) :=
        mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hNpos.le)
    _ = (N : ℝ)⁻¹ * (∑ i ∈ Finset.Icc 1 N, gi i x) + (N : ℝ)⁻¹ := by ring

lemma pointwise_gsum_le_f_add {f : X →ᵇ ℝ} {N : ℕ} (hN : 1 ≤ N)
    {gi : ℕ → X →ᵇ ℝ}
    (hgi : ∀ i ∈ Finset.Icc 1 N,
      (∀ x, 0 ≤ gi i x) ∧ (∀ x, gi i x ≤ 1) ∧
      (∀ x, (i : ℝ) / (N : ℝ) ≤ f x → gi i x = 1) ∧
      (∀ x, ¬ (((i : ℝ) - 1) / (N : ℝ) < f x) → gi i x = 0))
    (hf0 : ∀ x, 0 ≤ f x) (x : X) :
    (∑ i ∈ Finset.Icc 1 N, gi i x) ≤ (N : ℝ) * f x + 1 := by
  have h1 := pointwise_gsum_le_ite hgi x
  have h2 := sum_ite_V_le N hN (f x) (hf0 x)
  exact le_trans h1 h2

lemma integral_K_ite_sum (hunit : Λ (1 : X →ᵇ ℝ) = 1)
    (f : X →ᵇ ℝ) (N : ℕ) :
    ∫ x, (∑ i ∈ Finset.Icc 1 N,
      (if (i : ℝ) / (N : ℝ) ≤ f x then (1 : ℝ) else 0))
        ∂(contentOfFunContent Λ hpos).measure =
      ∑ i ∈ Finset.Icc 1 N,
        ((contentOfFun Λ (compactLevel f N i) : ℝ≥0) : ℝ) := by
  haveI hprob : IsProbabilityMeasure (contentOfFunContent Λ hpos).measure :=
    ⟨contentOfFun_measure_univ Λ hpos hunit⟩
  have hfun : (fun x => ∑ i ∈ Finset.Icc 1 N,
        (if (i : ℝ) / (N : ℝ) ≤ f x then (1 : ℝ) else 0)) =
      fun x => ∑ i ∈ Finset.Icc 1 N,
        (((compactLevel f N i : TopologicalSpace.Compacts X) : Set X).indicator
          (fun _ => (1 : ℝ))) x := by
    funext x
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hx : (i : ℝ) / (N : ℝ) ≤ f x
    · rw [if_pos hx]
      have hmem : x ∈ ((compactLevel f N i : TopologicalSpace.Compacts X) : Set X) := hx
      simp [Set.indicator_of_mem hmem]
    · rw [if_neg hx]
      have hmem : x ∉ ((compactLevel f N i : TopologicalSpace.Compacts X) : Set X) := hx
      simp [Set.indicator_of_not_mem hmem]
  rw [hfun, integral_finset_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_indicator_const (1 : ℝ)
      (compactLevel f N i).isCompact.isClosed.measurableSet]
    simp [contentOfFun_measure_compacts Λ hpos (compactLevel f N i), ENNReal.coe_toReal]
  · intro i _
    exact (integrable_const (μ := (contentOfFunContent Λ hpos).measure) (1 : ℝ)).indicator
      (compactLevel f N i).isCompact.isClosed.measurableSet

include hpos in
lemma lambda_gi_le_level_bound (hunit : Λ (1 : X →ᵇ ℝ) = 1)
    {f : X →ᵇ ℝ} {N i : ℕ} (hi : i ∈ Finset.Icc 1 N) {gi : ℕ → X →ᵇ ℝ}
    (hgi : ∀ j ∈ Finset.Icc 1 N,
      (∀ x, 0 ≤ gi j x) ∧ (∀ x, gi j x ≤ 1) ∧
      (∀ x, (j : ℝ) / (N : ℝ) ≤ f x → gi j x = 1) ∧
      (∀ x, ¬ (((j : ℝ) - 1) / (N : ℝ) < f x) → gi j x = 0)) :
    Λ (gi i) ≤
      ((contentOfFun Λ (compactLevel f N (i - 1)) : ℝ≥0) : ℝ) := by
  haveI hprob : IsProbabilityMeasure (contentOfFunContent Λ hpos).measure :=
    ⟨contentOfFun_measure_univ Λ hpos hunit⟩
  have hN1 : 1 ≤ N := le_trans (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have h1 : Λ (gi i) ≤ ((contentOfFunContent Λ hpos).measure (openLevel f N i)).toReal := by
    refine lambda_le_measure_open Λ hpos hunit (openLevel_isOpen f N i)
      (hgi i hi).1 (hgi i hi).2.1 ?_
    intro x hx
    exact (hgi i hi).2.2.2 x hx
  have hVsub : openLevel f N i ⊆ (compactLevel f N (i - 1) : Set X) := by
    intro x hx
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hcast : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by
      rw [Nat.cast_sub hi1]
      simp
    show ((i - 1 : ℕ) : ℝ) / (N : ℝ) ≤ f x
    rw [hcast]
    exact le_of_lt hx
  have hmono : (contentOfFunContent Λ hpos).measure (openLevel f N i) ≤
      (contentOfFunContent Λ hpos).measure (compactLevel f N (i - 1)) :=
    measure_mono hVsub
  have hto := ENNReal.toReal_mono
    (measure_ne_top (contentOfFunContent Λ hpos).measure (compactLevel f N (i - 1))) hmono
  have hcomp := contentOfFun_measure_compacts Λ hpos (compactLevel f N (i - 1))
  have hto' : ((contentOfFunContent Λ hpos).measure (compactLevel f N (i - 1))).toReal =
      ((contentOfFun Λ (compactLevel f N (i - 1)) : ℝ≥0) : ℝ) := by
    rw [hcomp, ENNReal.coe_toReal]
  linarith

include hpos in
lemma lambda_le_gsum_add (hunit : Λ (1 : X →ᵇ ℝ) = 1) {f : X →ᵇ ℝ} {N : ℕ}
    (hN : 1 ≤ N) {gi : ℕ → X →ᵇ ℝ}
    (hgi : ∀ i ∈ Finset.Icc 1 N,
      (∀ x, 0 ≤ gi i x) ∧ (∀ x, gi i x ≤ 1) ∧
      (∀ x, (i : ℝ) / (N : ℝ) ≤ f x → gi i x = 1) ∧
      (∀ x, ¬ (((i : ℝ) - 1) / (N : ℝ) < f x) → gi i x = 0))
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    Λ f ≤ (1 / (N : ℝ)) * (∑ i ∈ Finset.Icc 1 N, Λ (gi i)) + 1 / (N : ℝ) := by
  let Gsum : X →ᵇ ℝ := ∑ i ∈ Finset.Icc 1 N, gi i
  let F : X →ᵇ ℝ := ((1 / (N : ℝ)) • Gsum) + ((1 / (N : ℝ)) • (1 : X →ᵇ ℝ))
  have hF_apply : ∀ x : X, F x =
      (1 / (N : ℝ)) * (∑ i ∈ Finset.Icc 1 N, gi i x) + 1 / (N : ℝ) := by
    intro x
    simp only [F, Gsum, BoundedContinuousFunction.coe_add, Pi.add_apply,
      BoundedContinuousFunction.coe_smul, Pi.smul_apply, smul_eq_mul,
      BoundedContinuousFunction.coe_sum, Finset.sum_apply, BoundedContinuousFunction.coe_one]
    simp
  have hdiff : ∀ x, 0 ≤ (F - f) x := by
    intro x
    simp only [BoundedContinuousFunction.coe_sub, Pi.sub_apply]
    rw [hF_apply]
    linarith [pointwise_f_le_gsum_add hN hgi hf0 hf1 x]
  have h := hpos (F - f) hdiff
  rw [ContinuousLinearMap.map_sub] at h
  have hFval : Λ F = (1 / (N : ℝ)) * (∑ i ∈ Finset.Icc 1 N, Λ (gi i)) + 1 / (N : ℝ) := by
    change Λ (((1 / (N : ℝ)) • Gsum) + ((1 / (N : ℝ)) • (1 : X →ᵇ ℝ))) =
      (1 / (N : ℝ)) * (∑ i ∈ Finset.Icc 1 N, Λ (gi i)) + 1 / (N : ℝ)
    rw [map_add, ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul]
    have hG : Λ Gsum = ∑ i ∈ Finset.Icc 1 N, Λ (gi i) := by
      change Λ (∑ i ∈ Finset.Icc 1 N, gi i) = _
      rw [map_sum]
    rw [hG, hunit]
    simp [smul_eq_mul]
  linarith

lemma integral_f_le_level_sum_add (hunit : Λ (1 : X →ᵇ ℝ) = 1) (f : X →ᵇ ℝ)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) {N : ℕ} (hN : 1 ≤ N) :
    ∫ x, f x ∂(contentOfFunContent Λ hpos).measure ≤
      (1 / (N : ℝ)) * (∑ i ∈ Finset.Icc 1 N,
        ((contentOfFun Λ (compactLevel f N i) : ℝ≥0) : ℝ)) + 1 / (N : ℝ) := by
  haveI hprob : IsProbabilityMeasure (contentOfFunContent Λ hpos).measure :=
    ⟨contentOfFun_measure_univ Λ hpos hunit⟩
  have hSint : Integrable (fun x => ∑ i ∈ Finset.Icc 1 N,
      (if (i : ℝ) / (N : ℝ) ≤ f x then (1 : ℝ) else 0))
      (contentOfFunContent Λ hpos).measure := by
    have hfun : (fun x => ∑ i ∈ Finset.Icc 1 N,
        (if (i : ℝ) / (N : ℝ) ≤ f x then (1 : ℝ) else 0)) =
        fun x => ∑ i ∈ Finset.Icc 1 N,
          (((compactLevel f N i : TopologicalSpace.Compacts X) : Set X).indicator
            (fun _ => (1 : ℝ))) x := by
      funext x
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hx : (i : ℝ) / (N : ℝ) ≤ f x
      · rw [if_pos hx]
        have hmem : x ∈ ((compactLevel f N i : TopologicalSpace.Compacts X) : Set X) := hx
        simp [Set.indicator_of_mem hmem]
      · rw [if_neg hx]
        have hmem : x ∉ ((compactLevel f N i : TopologicalSpace.Compacts X) : Set X) := hx
        simp [Set.indicator_of_not_mem hmem]
    rw [hfun]
    refine integrable_finset_sum _ fun i _ => ?_
    exact (integrable_const (μ := (contentOfFunContent Λ hpos).measure) (1 : ℝ)).indicator
      (compactLevel f N i).isCompact.isClosed.measurableSet
  have h_f_le : ∀ x, f x ≤
      (1 / (N : ℝ)) * (∑ i ∈ Finset.Icc 1 N,
        (if (i : ℝ) / (N : ℝ) ≤ f x then (1 : ℝ) else 0)) + 1 / (N : ℝ) :=
    fun x => pointwise_f_le_s_add hN hf0 hf1 x
  have hmono := integral_mono (f.integrable (contentOfFunContent Λ hpos).measure)
    (Integrable.add (Integrable.const_mul hSint (1 / (N : ℝ))) (integrable_const (μ := (contentOfFunContent Λ hpos).measure) (1 / (N : ℝ)))) h_f_le
  have hrhs : ∫ x, ((1 / (N : ℝ)) * (∑ i ∈ Finset.Icc 1 N,
      (if (i : ℝ) / (N : ℝ) ≤ f x then (1 : ℝ) else 0)) + 1 / (N : ℝ))
      ∂(contentOfFunContent Λ hpos).measure =
      (1 / (N : ℝ)) * (∑ i ∈ Finset.Icc 1 N,
        ((contentOfFun Λ (compactLevel f N i) : ℝ≥0) : ℝ)) + 1 / (N : ℝ) := by
    rw [integral_add (Integrable.const_mul hSint _) (integrable_const (μ := (contentOfFunContent Λ hpos).measure) (1 / (N : ℝ)))]
    have hsmul : (fun x => (1 / (N : ℝ)) * (∑ i ∈ Finset.Icc 1 N,
        (if (i : ℝ) / (N : ℝ) ≤ f x then (1 : ℝ) else 0))) =
        fun x => (1 / (N : ℝ)) • (∑ i ∈ Finset.Icc 1 N,
          (if (i : ℝ) / (N : ℝ) ≤ f x then (1 : ℝ) else 0)) := by
      funext x; simp [smul_eq_mul]
    rw [hsmul, integral_smul, integral_K_ite_sum Λ hpos hunit f N]
    simp [smul_eq_mul, integral_const, measure_univ]
  rw [← hrhs]
  exact hmono

lemma integral_f_ge_level_sum (hunit : Λ (1 : X →ᵇ ℝ) = 1) (f : X →ᵇ ℝ)
    (hf0 : ∀ x, 0 ≤ f x) {N : ℕ} (hN : 1 ≤ N) :
    (1 / (N : ℝ)) * (∑ i ∈ Finset.Icc 1 N,
      ((contentOfFun Λ (compactLevel f N i) : ℝ≥0) : ℝ)) ≤
      ∫ x, f x ∂(contentOfFunContent Λ hpos).measure := by
  haveI hprob : IsProbabilityMeasure (contentOfFunContent Λ hpos).measure :=
    ⟨contentOfFun_measure_univ Λ hpos hunit⟩
  have hSint : Integrable (fun x => ∑ i ∈ Finset.Icc 1 N,
      (if (i : ℝ) / (N : ℝ) ≤ f x then (1 : ℝ) else 0))
      (contentOfFunContent Λ hpos).measure := by
    have hfun : (fun x => ∑ i ∈ Finset.Icc 1 N,
        (if (i : ℝ) / (N : ℝ) ≤ f x then (1 : ℝ) else 0)) =
        fun x => ∑ i ∈ Finset.Icc 1 N,
          (((compactLevel f N i : TopologicalSpace.Compacts X) : Set X).indicator
            (fun _ => (1 : ℝ))) x := by
      funext x
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hx : (i : ℝ) / (N : ℝ) ≤ f x
      · rw [if_pos hx]
        have hmem : x ∈ ((compactLevel f N i : TopologicalSpace.Compacts X) : Set X) := hx
        simp [Set.indicator_of_mem hmem]
      · rw [if_neg hx]
        have hmem : x ∉ ((compactLevel f N i : TopologicalSpace.Compacts X) : Set X) := hx
        simp [Set.indicator_of_not_mem hmem]
    rw [hfun]
    refine integrable_finset_sum _ fun i _ => ?_
    exact (integrable_const (μ := (contentOfFunContent Λ hpos).measure) (1 : ℝ)).indicator
      (compactLevel f N i).isCompact.isClosed.measurableSet
  have h_s_le_f : ∀ x, (1 / (N : ℝ)) * (∑ i ∈ Finset.Icc 1 N,
      (if (i : ℝ) / (N : ℝ) ≤ f x then (1 : ℝ) else 0)) ≤ f x :=
    fun x => pointwise_s_le_f hN hf0 x
  have hmono := integral_mono (Integrable.const_mul hSint (1 / (N : ℝ)))
    (f.integrable (contentOfFunContent Λ hpos).measure) h_s_le_f
  have hlhs : ∫ x, (1 / (N : ℝ)) * (∑ i ∈ Finset.Icc 1 N,
      (if (i : ℝ) / (N : ℝ) ≤ f x then (1 : ℝ) else 0))
      ∂(contentOfFunContent Λ hpos).measure =
      (1 / (N : ℝ)) * (∑ i ∈ Finset.Icc 1 N,
        ((contentOfFun Λ (compactLevel f N i) : ℝ≥0) : ℝ)) := by
    have hsmul : (fun x => (1 / (N : ℝ)) * (∑ i ∈ Finset.Icc 1 N,
        (if (i : ℝ) / (N : ℝ) ≤ f x then (1 : ℝ) else 0))) =
        fun x => (1 / (N : ℝ)) • (∑ i ∈ Finset.Icc 1 N,
          (if (i : ℝ) / (N : ℝ) ≤ f x then (1 : ℝ) else 0)) := by
      funext x; simp [smul_eq_mul]
    rw [hsmul, integral_smul, integral_K_ite_sum Λ hpos hunit f N]
    simp [smul_eq_mul]
  rw [← hlhs]
  exact hmono

lemma integral_le_lambda (hunit : Λ (1 : X →ᵇ ℝ) = 1) (f : X →ᵇ ℝ)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    ∫ x, f x ∂(contentOfFunContent Λ hpos).measure ≤ Λ f := by
  haveI hprob : IsProbabilityMeasure (contentOfFunContent Λ hpos).measure :=
    ⟨contentOfFun_measure_univ Λ hpos hunit⟩
  refine le_of_forall_nat_add ?_
  intro N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  obtain ⟨gi, hgi⟩ := exists_urysohn_family (X := X) f N
  have h_int_le := integral_f_le_level_sum_add Λ hpos hunit f hf0 hf1 hN
  have hc_le_gi : ∀ i ∈ Finset.Icc 1 N,
      ((contentOfFun Λ (compactLevel f N i) : ℝ≥0) : ℝ) ≤ Λ (gi i) := by
    intro i hi
    have hc := contentOfFun_le (Λ := Λ) (K := compactLevel f N i) (f := gi i)
      ((hgi i hi).1) (by
        intro x hx
        rw [(hgi i hi).2.2.1 x hx])
    have hnn : 0 ≤ Λ (gi i) := hpos (gi i) (hgi i hi).1
    have hcoe : ((Λ (gi i)).toNNReal : ℝ) = Λ (gi i) := Real.coe_toNNReal _ hnn
    have hcast : ((contentOfFun Λ (compactLevel f N i) : ℝ≥0) : ℝ) ≤
        ((Λ (gi i)).toNNReal : ℝ) := by
      exact_mod_cast hc
    linarith
  have hc_sum_le : (1 / (N : ℝ)) * (∑ i ∈ Finset.Icc 1 N,
      ((contentOfFun Λ (compactLevel f N i) : ℝ≥0) : ℝ)) ≤
      (1 / (N : ℝ)) * (∑ i ∈ Finset.Icc 1 N, Λ (gi i)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Finset.sum_le_sum hc_le_gi
  have hsum_gi_le : (∑ i ∈ Finset.Icc 1 N, Λ (gi i)) ≤ (N : ℝ) * Λ f + 1 := by
    have hpoint_g : ∀ x, (∑ i ∈ Finset.Icc 1 N, gi i x) ≤ (N : ℝ) * f x + 1 :=
      fun x => pointwise_gsum_le_f_add hN hgi hf0 x
    have hle_pos : Λ (∑ i ∈ Finset.Icc 1 N, gi i) ≤ Λ ((N : ℝ) • f + (1 : X →ᵇ ℝ)) := by
      have hdiff : ∀ x : X, 0 ≤ (((N : ℝ) • f + (1 : X →ᵇ ℝ)) -
          (∑ i ∈ Finset.Icc 1 N, gi i)) x := by
        intro x
        simp only [BoundedContinuousFunction.coe_sub, BoundedContinuousFunction.coe_add,
          BoundedContinuousFunction.coe_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul, BoundedContinuousFunction.coe_sum, Finset.sum_apply,
          BoundedContinuousFunction.coe_one, Pi.one_apply]
        linarith [hpoint_g x]
      have h := hpos _ hdiff
      rw [ContinuousLinearMap.map_sub] at h
      linarith
    have hval : Λ ((N : ℝ) • f + (1 : X →ᵇ ℝ)) = (N : ℝ) * Λ f + 1 := by
      rw [map_add]
      simp [ContinuousLinearMap.map_smul, hunit, smul_eq_mul]
    have hsumval : Λ (∑ i ∈ Finset.Icc 1 N, gi i) = ∑ i ∈ Finset.Icc 1 N, Λ (gi i) := by
      rw [map_sum]
    linarith
  have h1 : (1 / (N : ℝ)) * (∑ i ∈ Finset.Icc 1 N,
      ((contentOfFun Λ (compactLevel f N i) : ℝ≥0) : ℝ)) ≤ Λ f + 1 / (N : ℝ) := by
    calc (1 / (N : ℝ)) * (∑ i ∈ Finset.Icc 1 N,
          ((contentOfFun Λ (compactLevel f N i) : ℝ≥0) : ℝ))
        ≤ (1 / (N : ℝ)) * (∑ i ∈ Finset.Icc 1 N, Λ (gi i)) := hc_sum_le
      _ ≤ (1 / (N : ℝ)) * ((N : ℝ) * Λ f + 1) := by
          exact mul_le_mul_of_nonneg_left hsum_gi_le (by positivity)
      _ = Λ f + 1 / (N : ℝ) := by
          field_simp [hNpos.ne']; ring
  calc ∫ x, f x ∂(contentOfFunContent Λ hpos).measure
      ≤ (1 / (N : ℝ)) * (∑ i ∈ Finset.Icc 1 N,
          ((contentOfFun Λ (compactLevel f N i) : ℝ≥0) : ℝ)) + 1 / (N : ℝ) := h_int_le
    _ ≤ (Λ f + 1 / (N : ℝ)) + 1 / (N : ℝ) := by linarith
    _ = Λ f + 2 / (N : ℝ) := by ring

lemma lambda_le_integral (hunit : Λ (1 : X →ᵇ ℝ) = 1) (f : X →ᵇ ℝ)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    Λ f ≤ ∫ x, f x ∂(contentOfFunContent Λ hpos).measure := by
  haveI hprob : IsProbabilityMeasure (contentOfFunContent Λ hpos).measure :=
    ⟨contentOfFun_measure_univ Λ hpos hunit⟩
  refine le_of_forall_nat_add ?_
  intro N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  obtain ⟨gi, hgi⟩ := exists_urysohn_family (X := X) f N
  have hΛ_le := lambda_le_gsum_add Λ hpos hunit hN hgi hf0 hf1
  have hterm : ∀ i ∈ Finset.Icc 1 N, Λ (gi i) ≤
      ((contentOfFun Λ (compactLevel f N (i - 1)) : ℝ≥0) : ℝ) :=
    fun i hi => lambda_gi_le_level_bound Λ hpos hunit hi hgi
  have hsum_le_pred : (∑ i ∈ Finset.Icc 1 N, Λ (gi i)) ≤
      ∑ i ∈ Finset.Icc 1 N,
        ((contentOfFun Λ (compactLevel f N (i - 1)) : ℝ≥0) : ℝ) :=
    Finset.sum_le_sum hterm
  let gval : ℕ → ℝ := fun j => ((contentOfFun Λ (compactLevel f N j) : ℝ≥0) : ℝ)
  have hpred := sum_Icc_pred_eq gval hN
  have hg0 : gval 0 = 1 := by
    simp only [gval]
    rw [compactLevel_zero f hf0 N, contentOfFun_top Λ hpos hunit]
    simp
  have hsplitN : (∑ i ∈ Finset.Icc 1 N, gval i) =
      (∑ i ∈ Finset.Icc 1 (N - 1), gval i) + gval N := by
    conv_lhs => rw [show N = (N - 1) + 1 by omega]
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ (N - 1) + 1)]
    rw [Nat.sub_add_cancel hN]
  have hpred_le : (∑ i ∈ Finset.Icc 1 N, gval (i - 1)) ≤
      1 + ∑ i ∈ Finset.Icc 1 N, gval i := by
    rw [hpred, hg0]
    have hle : (∑ i ∈ Finset.Icc 1 (N - 1), gval i) ≤
        ∑ i ∈ Finset.Icc 1 N, gval i := by
      rw [hsplitN]
      have hnonneg : 0 ≤ gval N := NNReal.coe_nonneg _
      linarith
    linarith
  have hsum_pred_le : (∑ i ∈ Finset.Icc 1 N, Λ (gi i)) ≤
      1 + ∑ i ∈ Finset.Icc 1 N, gval i :=
    le_trans hsum_le_pred hpred_le
  have h_int_ge := integral_f_ge_level_sum Λ hpos hunit f hf0 hN
  calc Λ f ≤ (1 / (N : ℝ)) * (∑ i ∈ Finset.Icc 1 N, Λ (gi i)) + 1 / (N : ℝ) := hΛ_le
    _ ≤ (1 / (N : ℝ)) * (1 + ∑ i ∈ Finset.Icc 1 N, gval i) + 1 / (N : ℝ) := by
        gcongr
    _ = (1 / (N : ℝ)) * (∑ i ∈ Finset.Icc 1 N, gval i) + 2 / (N : ℝ) := by
        field_simp [hNpos.ne']; ring
    _ ≤ ∫ x, f x ∂(contentOfFunContent Λ hpos).measure + 2 / (N : ℝ) := by
        linarith [h_int_ge]

lemma integral_eq_lambda (hunit : Λ (1 : X →ᵇ ℝ) = 1) (f : X →ᵇ ℝ) :
    ∫ x, f x ∂(contentOfFunContent Λ hpos).measure = Λ f := by
  haveI hprob : IsProbabilityMeasure (contentOfFunContent Λ hpos).measure :=
    ⟨contentOfFun_measure_univ Λ hpos hunit⟩
  by_cases hC0 : ‖f‖ = 0
  · have hfzero : f = 0 := norm_eq_zero.mp hC0
    subst hfzero
    simp
  · have hCpos : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg f) (Ne.symm hC0)
    let C : ℝ := ‖f‖
    have h2Cpos : (0 : ℝ) < 2 * C := by positivity
    let g : X →ᵇ ℝ := ((2 * C)⁻¹) • (f + C • (1 : X →ᵇ ℝ))
    have hg0 : ∀ x, 0 ≤ g x := by
      intro x
      have hb := f.norm_coe_le_norm x
      rw [Real.norm_eq_abs] at hb
      have hfx : -(C) ≤ f x := by
        have := (abs_le.mp hb).1
        exact this
      simp only [g, BoundedContinuousFunction.coe_smul, Pi.smul_apply, smul_eq_mul,
        BoundedContinuousFunction.coe_add, Pi.add_apply, BoundedContinuousFunction.coe_one,
        Pi.one_apply, mul_one]
      have : 0 ≤ f x + C := by linarith
      exact mul_nonneg (inv_nonneg.mpr h2Cpos.le) this
    have hg1 : ∀ x, g x ≤ 1 := by
      intro x
      have hb := f.norm_coe_le_norm x
      rw [Real.norm_eq_abs] at hb
      have hfx : f x ≤ C := (abs_le.mp hb).2
      simp only [g, BoundedContinuousFunction.coe_smul, Pi.smul_apply, smul_eq_mul,
        BoundedContinuousFunction.coe_add, Pi.add_apply, BoundedContinuousFunction.coe_one,
        Pi.one_apply, mul_one]
      have hdiv : (2 * C)⁻¹ * (f x + C) = (f x + C) / (2 * C) := by ring
      rw [hdiv, div_le_one h2Cpos]
      linarith
    have h_eq : ∫ x, g x ∂(contentOfFunContent Λ hpos).measure = Λ g :=
      le_antisymm (integral_le_lambda Λ hpos hunit g hg0 hg1)
        (lambda_le_integral Λ hpos hunit g hg0 hg1)
    have h_int_lin : ∫ x, g x ∂(contentOfFunContent Λ hpos).measure =
        (2 * C)⁻¹ * (∫ x, f x ∂(contentOfFunContent Λ hpos).measure + C) := by
      have hsmul : (fun x => g x) = fun x => (2 * C)⁻¹ • (f x + C) := by
        funext x
        simp only [g, BoundedContinuousFunction.coe_smul, Pi.smul_apply, smul_eq_mul,
          BoundedContinuousFunction.coe_add, Pi.add_apply, BoundedContinuousFunction.coe_one,
          Pi.one_apply, mul_one, smul_eq_mul]
      rw [hsmul, integral_smul]
      have h1 : ∫ x : X, (f x + C) ∂(contentOfFunContent Λ hpos).measure =
          ∫ x, f x ∂(contentOfFunContent Λ hpos).measure + C := by
        have hfc : (fun x : X => f x + C) = fun x => (f + BoundedContinuousFunction.const X C) x := by
          funext x; simp
        rw [hfc, BoundedContinuousFunction.integral_add_const]
        simp [measure_univ]
      rw [h1]
      simp [smul_eq_mul]
    have hΛ_lin : Λ g = (2 * C)⁻¹ * (Λ f + C) := by
      have hsmul : g = (2 * C)⁻¹ • (f + C • (1 : X →ᵇ ℝ)) := rfl
      rw [hsmul, ContinuousLinearMap.map_smul]
      have h1 : Λ (f + C • (1 : X →ᵇ ℝ)) = Λ f + C := by
        rw [map_add]
        have h2 : Λ (C • (1 : X →ᵇ ℝ)) = C := by
          rw [ContinuousLinearMap.map_smul, hunit]
          simp [smul_eq_mul]
        rw [h2]
      rw [h1]
      simp [smul_eq_mul]
    have h' : ∫ x, f x ∂(contentOfFunContent Λ hpos).measure + C = Λ f + C := by
      have := h_eq
      rw [h_int_lin, hΛ_lin] at this
      have hcancel := congrArg (fun t : ℝ => (2 * C) * t) this
      field_simp [h2Cpos.ne'] at hcancel
      linarith
    linarith

end IntegralIdentityMain

end ErdosDiscrepancy.Impl.FourierReduction

namespace ErdosDiscrepancy.Impl.FourierReduction

section LimitProbabilityMeasure

open scoped BoundedContinuousFunction

/-- The integral functional against a probability measure on `CMF`. -/
noncomputable def probIntegralCLM (μ : Measure CMF) [IsProbabilityMeasure μ] :
    (CMF →ᵇ ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ x, f x ∂μ
      map_add' := by
        intro f g
        simpa [BoundedContinuousFunction.coe_add] using
          integral_add (f.integrable μ) (g.integrable μ)
      map_smul' := by
        intro c f
        have h : (∫ x, (c • f) x ∂μ) = c • ∫ x, f x ∂μ := by
          have := integral_smul (μ := μ) c (f : CMF → ℝ)
          simpa [BoundedContinuousFunction.coe_smul] using this
        simpa using h }
    1
    (by
      intro f
      have := f.norm_integral_le_norm μ
      simpa using this)

@[simp] lemma probIntegralCLM_apply (μ : Measure CMF) [IsProbabilityMeasure μ]
    (f : CMF →ᵇ ℝ) : probIntegralCLM μ f = ∫ x, f x ∂μ :=
  LinearMap.mkContinuous_apply _ _ _ _

theorem exists_limit_probabilityMeasure
    (B : ℝ) (ν : ℕ → ProbabilityMeasure CMF) (X : ℕ → ℕ)
    (hX : Tendsto X atTop atTop)
    (h : ∀ k n : ℕ, 1 ≤ n → n ≤ X k →
      (∫ g : CMF, cmfSumSq n g ∂(ν k : Measure CMF)) ≤ B) :
    ∃ νlim : ProbabilityMeasure CMF,
      ∀ n : ℕ, 1 ≤ n →
        (∫ g : CMF, cmfSumSq n g ∂(νlim : Measure CMF)) ≤ B := by
  let φ : ℕ → WeakDual ℝ (CMF →ᵇ ℝ) := fun k =>
    WeakDual.toNormedDual.symm (probIntegralCLM (ν k : Measure CMF))
  have hφ_apply : ∀ k (f : (CMF →ᵇ ℝ)), φ k f = ∫ x, f x ∂(ν k : Measure CMF) := by
    intro k f
    change (WeakDual.toNormedDual (φ k)) f = _
    rw [show WeakDual.toNormedDual (φ k) = probIntegralCLM (ν k : Measure CMF) from
      LinearEquiv.apply_symm_apply WeakDual.toNormedDual _]
    rfl
  have hφ_mem : ∀ k, φ k ∈ (WeakDual.toNormedDual ⁻¹'
      Metric.closedBall (0 : NormedSpace.Dual ℝ (CMF →ᵇ ℝ)) 1) := by
    intro k
    have hnorm : ‖probIntegralCLM (ν k : Measure CMF)‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) ?_
      intro f
      have := f.norm_integral_le_norm (ν k : Measure CMF)
      simpa using this
    change WeakDual.toNormedDual (φ k) ∈
      Metric.closedBall (0 : NormedSpace.Dual ℝ (CMF →ᵇ ℝ)) 1
    rw [show WeakDual.toNormedDual (φ k) = probIntegralCLM (ν k : Measure CMF) from
      LinearEquiv.apply_symm_apply WeakDual.toNormedDual _]
    simpa [Metric.mem_closedBall, dist_eq_norm] using hnorm
  have hScompact : IsCompact (WeakDual.toNormedDual ⁻¹'
      Metric.closedBall (0 : NormedSpace.Dual ℝ (CMF →ᵇ ℝ)) 1) :=
    WeakDual.isCompact_closedBall (𝕜 := ℝ) (E := (CMF →ᵇ ℝ)) (0 : NormedSpace.Dual ℝ (CMF →ᵇ ℝ)) 1
  have hleave : Filter.map φ Filter.atTop ≤
      𝓟 (WeakDual.toNormedDual ⁻¹'
        Metric.closedBall (0 : NormedSpace.Dual ℝ (CMF →ᵇ ℝ)) 1) := by
    rw [Filter.map_le_iff_le_comap, Filter.comap_principal, Filter.le_principal_iff]
    have huniv : φ ⁻¹' (WeakDual.toNormedDual ⁻¹'
        Metric.closedBall (0 : NormedSpace.Dual ℝ (CMF →ᵇ ℝ)) 1) = Set.univ := by
      ext k
      simp only [Set.mem_preimage, Set.mem_univ, iff_true]
      exact hφ_mem k
    rw [huniv]
    exact Filter.univ_mem
  obtain ⟨Λw, _hΛwS, hcl⟩ :=
    hScompact.exists_clusterPt (f := Filter.map φ Filter.atTop) hleave
  let Λ : (CMF →ᵇ ℝ) →L[ℝ] ℝ := WeakDual.toNormedDual Λw
  have hΛ_apply : ∀ f : (CMF →ᵇ ℝ), Λ f = Λw f := fun f => by
    simp [Λ, WeakDual.toNormedDual_apply]
  have hΛ_one : Λ (1 : (CMF →ᵇ ℝ)) = 1 := by
    have hclosed : IsClosed {ψ : WeakDual ℝ (CMF →ᵇ ℝ) | ψ (1 : (CMF →ᵇ ℝ)) = 1} :=
      isClosed_eq (WeakDual.eval_continuous (1 : (CMF →ᵇ ℝ))) continuous_const
    have hmem : {ψ : WeakDual ℝ (CMF →ᵇ ℝ) | ψ (1 : (CMF →ᵇ ℝ)) = 1} ∈ Filter.map φ Filter.atTop := by
      rw [Filter.mem_map]
      have hpre : φ ⁻¹' {ψ : WeakDual ℝ (CMF →ᵇ ℝ) | ψ (1 : (CMF →ᵇ ℝ)) = 1} = Set.univ := by
        ext k
        simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_univ, iff_true]
        rw [hφ_apply]
        simp only [BoundedContinuousFunction.coe_one, Pi.one_apply]
        rw [integral_const, measure_univ]
        norm_num
      rw [hpre]
      exact Filter.univ_mem
    have := clusterPt_mem_of_closed hcl hclosed hmem
    simpa [hΛ_apply] using this
  have hΛ_pos : ∀ f : (CMF →ᵇ ℝ), (∀ x, 0 ≤ f x) → 0 ≤ Λ f := by
    intro f hf
    have hclosed : IsClosed {ψ : WeakDual ℝ (CMF →ᵇ ℝ) | 0 ≤ ψ f} :=
      isClosed_le continuous_const (WeakDual.eval_continuous f)
    have hmem : {ψ : WeakDual ℝ (CMF →ᵇ ℝ) | 0 ≤ ψ f} ∈ Filter.map φ Filter.atTop := by
      rw [Filter.mem_map]
      have hpre : φ ⁻¹' {ψ : WeakDual ℝ (CMF →ᵇ ℝ) | 0 ≤ ψ f} = Set.univ := by
        ext k
        simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_univ, iff_true]
        rw [hφ_apply]
        exact integral_nonneg hf
      rw [hpre]
      exact Filter.univ_mem
    have := clusterPt_mem_of_closed hcl hclosed hmem
    simpa [hΛ_apply] using this
  let μmeas : Measure CMF := (contentOfFunContent Λ hΛ_pos).measure
  haveI hμprob : IsProbabilityMeasure μmeas :=
    ⟨contentOfFun_measure_univ Λ hΛ_pos hΛ_one⟩
  let μlim : ProbabilityMeasure CMF := ⟨μmeas, hμprob⟩
  refine ⟨μlim, ?_⟩
  intro n hn
  let fn : (CMF →ᵇ ℝ) := BoundedContinuousFunction.mkOfCompact
    ⟨cmfSumSq n, continuous_cmfSumSq n⟩
  have hfn_apply : ∀ x, fn x = cmfSumSq n x := fun x => by
    change (BoundedContinuousFunction.mkOfCompact
      (⟨cmfSumSq n, continuous_cmfSumSq n⟩ : C(CMF, ℝ))) x = cmfSumSq n x
    rw [BoundedContinuousFunction.mkOfCompact_apply]
    rfl
  have hev : ∀ᶠ k in Filter.atTop, φ k fn ≤ B := by
    have hXev : ∀ᶠ k in Filter.atTop, n ≤ X k := (tendsto_atTop.mp hX) n
    filter_upwards [hXev] with k hk
    rw [hφ_apply]
    have hint : (∫ x, fn x ∂(ν k : Measure CMF)) =
        ∫ g, cmfSumSq n g ∂(ν k : Measure CMF) := by
      congr 1
    rw [hint]
    exact h k n hn hk
  have hCclosed : IsClosed {ψ : WeakDual ℝ (CMF →ᵇ ℝ) | ψ fn ≤ B} :=
    isClosed_le (WeakDual.eval_continuous fn) continuous_const
  have hCmem : {ψ : WeakDual ℝ (CMF →ᵇ ℝ) | ψ fn ≤ B} ∈ Filter.map φ Filter.atTop := by
    rw [Filter.mem_map]
    exact hev
  have hΛw_le : Λw fn ≤ B := clusterPt_mem_of_closed hcl hCclosed hCmem
  have hΛ_le : Λ fn ≤ B := by simpa [hΛ_apply] using hΛw_le
  have hint := integral_eq_lambda Λ hΛ_pos hΛ_one fn
  change (∫ g : CMF, cmfSumSq n g ∂μmeas) ≤ B
  have hint' : (∫ g : CMF, cmfSumSq n g ∂μmeas) = ∫ x, fn x ∂μmeas := by
    congr 1
  rw [hint', hint]
  exact hΛ_le

end LimitProbabilityMeasure

end ErdosDiscrepancy.Impl.FourierReduction
