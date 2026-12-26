import Mathlib

/-!
# Complexification of a real or complex Hilbert space

This file implements `ErdosDiscrepancy.Impl.FourierReduction.exists_complexification`,
the auxiliary lemma used in Tao, *The Erdős discrepancy problem*, Discrete Analysis 2016:1
(`arXiv:1509.05363`), Section 2 (`\ref{fourier-sec}`), where one reduces Theorem 1.1 to the
case of a complex Hilbert space: "By complexifying `H` if necessary, we may take `H` to be
a complex Hilbert space."

Given a complete inner product space `H` over a `RCLike` field `𝕜`, we first view `H` as a
real Hilbert space via `InnerProductSpace.rclikeToReal`.  Then `Hc := WithLp 2 (H × H)`
with the `ℓ²` norm is a complex Hilbert space: with `J (x, y) = (-y, x)`, complex scalar
multiplication is `(a + b i) • (x, y) = (a • x - b • y, b • x + a • y)`, and the complex
inner product is
`⟪z, w⟫_ℂ = ⟪z, w⟫_ℝ + i * ⟪J z, w⟫_ℝ`.
The map `ι x = (x, 0)` is additive and isometric.
-/

set_option linter.unusedSectionVars false

noncomputable section
open scoped InnerProductSpace ComplexConjugate
open RCLike

universe u

namespace ErdosDiscrepancy.Impl.FourierReduction

section RealComplexification

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

local notation "W" => WithLp 2 (H × H)

lemma withLp_ext' {x y : W} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  apply (WithLp.equiv 2 (H × H)).injective
  exact Prod.ext h1 h2

/-- The real-linear complex structure `J(x, y) = (-y, x)` on `W = H × H`. -/
def complexJ (w : W) : W :=
  (WithLp.equiv 2 (H × H)).symm (-w.snd, w.fst)

@[simp] lemma complexJ_fst (w : W) : (complexJ w).fst = -w.snd := rfl
@[simp] lemma complexJ_snd (w : W) : (complexJ w).snd = w.fst := rfl

@[simp] lemma complexJ_add (x y : W) : complexJ (x + y) = complexJ x + complexJ y := by
  apply withLp_ext' <;> simp [complexJ] <;> abel

@[simp] lemma complexJ_smul (r : ℝ) (x : W) : complexJ (r • x) = r • complexJ x := by
  apply withLp_ext' <;> simp [complexJ]

@[simp] lemma complexJ_neg (x : W) : complexJ (-x) = -complexJ x := by
  apply withLp_ext' <;> simp [complexJ]

@[simp] lemma complexJ_J (x : W) : complexJ (complexJ x) = -x := by
  apply withLp_ext' <;> simp [complexJ]

/-- Complex scalar multiplication on `H × H`. -/
def complexSMul (c : ℂ) (w : W) : W :=
  c.re • w + c.im • complexJ w

@[simp] lemma complexSMul_fst (c : ℂ) (w : W) :
    (complexSMul c w).fst = c.re • w.fst - c.im • w.snd := by
  simp [complexSMul, complexJ, sub_eq_add_neg] <;> abel

@[simp] lemma complexSMul_snd (c : ℂ) (w : W) :
    (complexSMul c w).snd = c.im • w.fst + c.re • w.snd := by
  simp [complexSMul, complexJ] <;> abel

instance instSMulComplex : SMul ℂ W := ⟨complexSMul⟩

lemma complex_smul_def (c : ℂ) (w : W) : c • w = complexSMul c w := rfl

instance instMulActionComplex : MulAction ℂ W where
  one_smul w := by
    change complexSMul 1 w = w
    simp [complexSMul]
  mul_smul c d w := by
    change complexSMul (c * d) w = complexSMul c (complexSMul d w)
    apply withLp_ext' <;>
      simp [complexSMul_fst, complexSMul_snd, Complex.mul_re, Complex.mul_im,
        smul_sub, smul_add, sub_smul, add_smul, smul_smul] <;> abel

instance instDistribMulActionComplex : DistribMulAction ℂ W where
  smul_zero c := by
    change complexSMul c 0 = 0
    apply withLp_ext' <;> simp [complexSMul_fst, complexSMul_snd]
  smul_add c x y := by
    change complexSMul c (x + y) = complexSMul c x + complexSMul c y
    apply withLp_ext' <;> simp [complexSMul_fst, complexSMul_snd, smul_add] <;> abel

instance instModuleComplex : Module ℂ W where
  add_smul c d x := by
    change complexSMul (c + d) x = complexSMul c x + complexSMul d x
    apply withLp_ext' <;> simp [complexSMul_fst, complexSMul_snd, add_smul] <;> abel
  zero_smul x := by
    change complexSMul 0 x = 0
    apply withLp_ext' <;> simp [complexSMul_fst, complexSMul_snd]

@[simp] lemma inner_complexJ_self (z : W) : ⟪z, complexJ z⟫_ℝ = 0 := by
  rw [show ⟪z, complexJ z⟫_ℝ = ⟪z.fst, -z.snd⟫_ℝ + ⟪z.snd, z.fst⟫_ℝ by
    simp [complexJ]]
  rw [inner_neg_right, real_inner_comm z.snd z.fst]
  simp

@[simp] lemma inner_complexJ_left_self (z : W) : ⟪complexJ z, z⟫_ℝ = 0 := by
  rw [← real_inner_comm (complexJ z) z]
  exact inner_complexJ_self z

lemma inner_complexJ_antisymm (z w : W) :
    ⟪complexJ z, w⟫_ℝ = - ⟪complexJ w, z⟫_ℝ := by
  rw [show ⟪complexJ z, w⟫_ℝ = -⟪z.snd, w.fst⟫_ℝ + ⟪z.fst, w.snd⟫_ℝ by
    simp [complexJ]]
  rw [show ⟪complexJ w, z⟫_ℝ = -⟪w.snd, z.fst⟫_ℝ + ⟪w.fst, z.snd⟫_ℝ by
    simp [complexJ]]
  rw [real_inner_comm z.snd w.fst, real_inner_comm z.fst w.snd]
  ring

@[simp] lemma norm_complexJ (z : W) : ‖complexJ z‖ = ‖z‖ := by
  rw [WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2]
  congr 1
  simp [complexJ]
  ring

@[simp] lemma norm_complexSMul (c : ℂ) (z : W) : ‖complexSMul c z‖ = ‖c‖ * ‖z‖ := by
  have horth : ⟪c.re • z, c.im • complexJ z⟫_ℝ = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, inner_complexJ_self, mul_zero, mul_zero]
  have hsq : ‖complexSMul c z‖ ^ 2 = (‖c‖ * ‖z‖) ^ 2 := by
    change ‖c.re • z + c.im • complexJ z‖ ^ 2 = (‖c‖ * ‖z‖) ^ 2
    rw [norm_add_sq_real, horth, norm_smul, norm_smul, norm_complexJ]
    have hnormc : ‖c‖ ^ 2 = c.re ^ 2 + c.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    simp only [Real.norm_eq_abs, sq_abs, mul_pow, hnormc]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

instance instNormedSpaceComplex : NormedSpace ℂ W :=
  NormedSpace.mk (fun c z => by
    change ‖complexSMul c z‖ ≤ ‖c‖ * ‖z‖
    rw [norm_complexSMul])

/-- The complex inner product on the complexification `W = H × H`. -/
def complexInner : Inner ℂ W where
  inner z w := (⟪z, w⟫_ℝ : ℂ) + Complex.I * (⟪complexJ z, w⟫_ℝ : ℂ)

instance instInnerComplex : Inner ℂ W := complexInner

instance instInnerProductSpaceComplex : InnerProductSpace ℂ W where
  norm_sq_eq_inner z := by
    change ‖z‖ ^ 2 = (((⟪z, z⟫_ℝ : ℝ) : ℂ) + Complex.I * ((⟪complexJ z, z⟫_ℝ : ℝ) : ℂ)).re
    have hzz : ⟪z, z⟫_ℝ = ‖z‖ ^ 2 := real_inner_self_eq_norm_sq z
    have hJ : ⟪complexJ z, z⟫_ℝ = 0 := inner_complexJ_left_self z
    rw [hzz, hJ]
    simp
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  conj_symm z w := by
    change (starRingEnd ℂ) (((⟪w, z⟫_ℝ : ℝ) : ℂ) + Complex.I * ((⟪complexJ w, z⟫_ℝ : ℝ) : ℂ)) =
      ((⟪z, w⟫_ℝ : ℝ) : ℂ) + Complex.I * ((⟪complexJ z, w⟫_ℝ : ℝ) : ℂ)
    rw [inner_complexJ_antisymm w z, real_inner_comm w z]
    simp [map_add, map_mul, sub_eq_add_neg, mul_comm]
    ring
  add_left x y z := by
    change (((⟪x + y, z⟫_ℝ : ℝ) : ℂ) + Complex.I * ((⟪complexJ (x + y), z⟫_ℝ : ℝ) : ℂ)) =
      ((((⟪x, z⟫_ℝ : ℝ) : ℂ) + Complex.I * ((⟪complexJ x, z⟫_ℝ : ℝ) : ℂ)) +
        (((⟪y, z⟫_ℝ : ℝ) : ℂ) + Complex.I * ((⟪complexJ y, z⟫_ℝ : ℝ) : ℂ)))
    simp [inner_add_left, complexJ_add, mul_add, add_assoc, add_left_comm, add_comm]
  smul_left x y r := by
    have h1 : ⟪complexSMul r x, y⟫_ℝ =
        r.re * ⟪x, y⟫_ℝ + r.im * ⟪complexJ x, y⟫_ℝ := by
      simp [complexSMul, inner_add_left, real_inner_smul_left]
      ring
    have h2 : ⟪complexJ (complexSMul r x), y⟫_ℝ =
        r.re * ⟪complexJ x, y⟫_ℝ - r.im * ⟪x, y⟫_ℝ := by
      simp [complexSMul, complexJ_add, complexJ_smul, complexJ_J, complexJ_neg,
        inner_add_left, inner_neg_left, real_inner_smul_left]
      ring
    change (((⟪complexSMul r x, y⟫_ℝ : ℝ) : ℂ) +
        Complex.I * ((⟪complexJ (complexSMul r x), y⟫_ℝ : ℝ) : ℂ)) =
      (starRingEnd ℂ) r *
        (((⟪x, y⟫_ℝ : ℝ) : ℂ) + Complex.I * ((⟪complexJ x, y⟫_ℝ : ℝ) : ℂ))
    rw [h1, h2]
    apply Complex.ext <;>
      simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im] <;> ring

end RealComplexification


/-- Every real or complex Hilbert space `H` admits an additive isometry into a complex
Hilbert space at the same universe level: explicitly, `H × H` with the `ℓ²` norm and the
standard complex structure. -/
theorem exists_complexification
    (𝕜 : Type) [RCLike 𝕜] (H : Type u)
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] :
    ∃ (Hc : Type u) (_ : NormedAddCommGroup Hc) (_ : InnerProductSpace ℂ Hc)
      (_ : CompleteSpace Hc) (ι : H → Hc),
      (∀ x y : H, ι (x + y) = ι x + ι y) ∧ (∀ x : H, ‖ι x‖ = ‖x‖) := by
  letI : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal 𝕜 H
  refine ⟨WithLp 2 (H × H), inferInstance, inferInstance, inferInstance,
    fun x => (WithLp.equiv 2 (H × H)).symm (x, 0), ?_, ?_⟩
  · intro x y
    apply withLp_ext' <;> simp
  · intro x
    exact WithLp.norm_equiv_symm_fst 2 H H x

end ErdosDiscrepancy.Impl.FourierReduction
