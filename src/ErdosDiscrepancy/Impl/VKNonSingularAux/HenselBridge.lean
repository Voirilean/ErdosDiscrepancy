import Mathlib
import ErdosDiscrepancy.Impl.VKNonSingularAux.Taylor

/-!
# Pinned definitions and mod `p ^ s` to mod `p` Hensel bridge

This file provides the pinned definitions `VKJac`, `VKNonSingularCount`,
`VKNonSingularStatement`, `VKNonSingularZModCount`, `VKNonSingularModPrimeStatement`
and proves `vk_non_singular_mod_prime : VKNonSingularModPrimeStatement`.

For `p` prime and `s ≥ 1`, non-singular solutions of `f₁(x) ≡ … ≡ f_d(x) ≡ 0 (mod p ^ s)`
with `p ∤ det(∂_i f_j(x))` are in bijection with non-singular solutions over `ZMod p`
via inductive Hensel lifting from `p ^ m` to `p ^ (m + 1)` using `vk_taylor`.
-/

noncomputable section

open scoped BigOperators Classical
open Matrix

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

def VKJac (d : ℕ) (f : Fin d → MvPolynomial (Fin d) ℤ) (x : Fin d → ℤ) : ℤ :=
  Matrix.det (fun i j : Fin d => MvPolynomial.eval x (MvPolynomial.pderiv i (f j)))

def VKNonSingularCount (d : ℕ) (f : Fin d → MvPolynomial (Fin d) ℤ) (p s : ℕ) : ℕ :=
  Fintype.card { x : Fin d → Fin (p ^ s) //
    (∀ j : Fin d,
      (MvPolynomial.eval (fun i => ((x i : ℕ) + 1 : ℤ)) (f j)) % ((p ^ s : ℕ) : ℤ) = 0) ∧
    ¬ (p : ℤ) ∣ VKJac d f (fun i => ((x i : ℕ) + 1 : ℤ)) }

def VKNonSingularStatement : Prop :=
  ∀ (d : ℕ) (f : Fin d → MvPolynomial (Fin d) ℤ) (kk : Fin d → ℕ) (p s : ℕ),
    1 ≤ d → p.Prime → 1 ≤ s → (∀ j : Fin d, (f j).totalDegree ≤ kk j) →
    VKNonSingularCount d f p s ≤ ∏ j : Fin d, kk j

def VKNonSingularZModCount (d : ℕ) (f : Fin d → MvPolynomial (Fin d) ℤ) (p : ℕ) [Fact p.Prime] : ℕ :=
  Fintype.card { a : Fin d → ZMod p //
    (∀ j : Fin d, MvPolynomial.eval a
      (MvPolynomial.map (Int.castRingHom (ZMod p)) (f j)) = 0) ∧
    Matrix.det (Matrix.of fun i j : Fin d =>
      MvPolynomial.eval a (MvPolynomial.pderiv i
        (MvPolynomial.map (Int.castRingHom (ZMod p)) (f j)))) ≠ 0 }

def VKNonSingularModPrimeStatement : Prop :=
  ∀ (d : ℕ) (f : Fin d → MvPolynomial (Fin d) ℤ) (p s : ℕ) [Fact p.Prime],
    1 ≤ d → 1 ≤ s →
    VKNonSingularCount d f p s = VKNonSingularZModCount d f p

/-! ### Helper lemmas for evaluation and Jacobians modulo `p ^ m` -/

private lemma ringHom_map_eval₂ {R S T : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring T]
    {d : ℕ} (φ : R →+* S) (ψ : S →+* T) (x : Fin d → S) (g : MvPolynomial (Fin d) R) :
    ψ (MvPolynomial.eval₂ φ x g) = MvPolynomial.eval₂ (ψ.comp φ) (fun i => ψ (x i)) g := by
  induction g using MvPolynomial.induction_on with
  | h_C a => simp
  | h_add p q hp hq => simp [hp, hq]
  | h_X p i hp => simp [hp]

private lemma eval_intCast_zmod {d n : ℕ} (g : MvPolynomial (Fin d) ℤ) (x : Fin d → ℤ) :
    ((MvPolynomial.eval x g : ℤ) : ZMod n) =
      MvPolynomial.eval (fun i => (x i : ZMod n))
        (MvPolynomial.map (Int.castRingHom (ZMod n)) g) := by
  rw [MvPolynomial.eval_map]
  change (Int.castRingHom (ZMod n)) (MvPolynomial.eval₂ (RingHom.id ℤ) x g) =
    MvPolynomial.eval₂ (Int.castRingHom (ZMod n)) (fun i => (Int.castRingHom (ZMod n)) (x i)) g
  rw [ringHom_map_eval₂]
  rfl

private lemma pderiv_eval_intCast_zmod {d n : ℕ} (g : MvPolynomial (Fin d) ℤ) (x : Fin d → ℤ)
    (i : Fin d) :
    ((MvPolynomial.eval x (MvPolynomial.pderiv i g) : ℤ) : ZMod n) =
      MvPolynomial.eval (fun k => (x k : ZMod n))
        (MvPolynomial.pderiv i (MvPolynomial.map (Int.castRingHom (ZMod n)) g)) := by
  rw [MvPolynomial.pderiv_map, eval_intCast_zmod]

private lemma jac_intCast_zmod {d n : ℕ} (f : Fin d → MvPolynomial (Fin d) ℤ) (x : Fin d → ℤ) :
    ((VKJac d f x : ℤ) : ZMod n) =
      Matrix.det (Matrix.of fun i j : Fin d =>
        MvPolynomial.eval (fun k => (x k : ZMod n))
          (MvPolynomial.pderiv i (MvPolynomial.map (Int.castRingHom (ZMod n)) (f j)))) := by
  unfold VKJac
  change (Int.castRingHom (ZMod n))
      (Matrix.det (fun i j : Fin d => MvPolynomial.eval x (MvPolynomial.pderiv i (f j)))) = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  exact pderiv_eval_intCast_zmod (f j) x i

private lemma eval_mod_eq_zero_iff_zmod {d n : ℕ} (g : MvPolynomial (Fin d) ℤ) (x : Fin d → ℤ) :
    (MvPolynomial.eval x g) % (n : ℤ) = 0 ↔
      MvPolynomial.eval (fun i => (x i : ZMod n))
        (MvPolynomial.map (Int.castRingHom (ZMod n)) g) = 0 := by
  rw [← eval_intCast_zmod, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.dvd_iff_emod_eq_zero]

private lemma not_dvd_jac_iff_zmod {d p : ℕ} (f : Fin d → MvPolynomial (Fin d) ℤ) (x : Fin d → ℤ) :
    ¬ (p : ℤ) ∣ VKJac d f x ↔
      Matrix.det (Matrix.of fun i j : Fin d =>
        MvPolynomial.eval (fun k => (x k : ZMod p))
          (MvPolynomial.pderiv i (MvPolynomial.map (Int.castRingHom (ZMod p)) (f j)))) ≠ 0 := by
  rw [← jac_intCast_zmod, ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- Non-singular solutions modulo `p ^ m` (for `m ≥ 1`), with the Jacobian condition
stated directly modulo `p`. -/
private def NonSingMod (d : ℕ) (f : Fin d → MvPolynomial (Fin d) ℤ) (p m : ℕ)
    (hm : 1 ≤ m) :=
  { a : Fin d → ZMod (p ^ m) //
    (∀ j : Fin d,
      MvPolynomial.eval a (MvPolynomial.map (Int.castRingHom (ZMod (p ^ m))) (f j)) = 0) ∧
    Matrix.det (Matrix.of fun i j : Fin d =>
      MvPolynomial.eval
        (fun k => ZMod.castHom (dvd_pow_self p (Nat.one_le_iff_ne_zero.mp hm)) (ZMod p) (a k))
        (MvPolynomial.pderiv i (MvPolynomial.map (Int.castRingHom (ZMod p)) (f j)))) ≠ 0 }

private instance nonSingMod_fintype {d p m : ℕ} {f : Fin d → MvPolynomial (Fin d) ℤ}
    {hm : 1 ≤ m} [Fact p.Prime] : Fintype (NonSingMod d f p m hm) := by
  haveI : NeZero (p ^ m) := ⟨pow_ne_zero m (Fact.out : p.Prime).ne_zero⟩
  unfold NonSingMod
  infer_instance

private lemma eval_zmod_castHom {d m n : ℕ} (hmn : n ∣ m)
    (g : MvPolynomial (Fin d) ℤ) (a : Fin d → ZMod m) :
    ZMod.castHom hmn (ZMod n)
      (MvPolynomial.eval a (MvPolynomial.map (Int.castRingHom (ZMod m)) g)) =
    MvPolynomial.eval (fun i => ZMod.castHom hmn (ZMod n) (a i))
      (MvPolynomial.map (Int.castRingHom (ZMod n)) g) := by
  rw [MvPolynomial.eval_map, MvPolynomial.eval_map, ringHom_map_eval₂]
  have hcomp : (ZMod.castHom hmn (ZMod n)).comp (Int.castRingHom (ZMod m)) =
      Int.castRingHom (ZMod n) := by
    ext
    simp
  rw [hcomp]

/-- Bijection `Fin n ≃ ZMod n` via `x ↦ (x : ℕ) + 1`, for `n > 0`. -/
private def finAddOneEquivZMod (n : ℕ) [NeZero n] : Fin n ≃ ZMod n where
  toFun x := ((x : ℕ) : ZMod n) + 1
  invFun a := ⟨(a - 1).val, ZMod.val_lt (a - 1)⟩
  left_inv x := by
    ext
    simp [ZMod.val_natCast_of_lt x.isLt]
  right_inv a := by
    simp

private lemma vkNonSingularCount_eq_card_nonSingMod
    (d : ℕ) (f : Fin d → MvPolynomial (Fin d) ℤ) (p s : ℕ) [Fact p.Prime] (hs : 1 ≤ s) :
    VKNonSingularCount d f p s = Fintype.card (NonSingMod d f p s hs) := by
  haveI : NeZero (p ^ s) := ⟨pow_ne_zero s (Fact.out : p.Prime).ne_zero⟩
  unfold VKNonSingularCount NonSingMod
  let e : (Fin d → Fin (p ^ s)) ≃ (Fin d → ZMod (p ^ s)) :=
    Equiv.piCongrRight (fun _ => finAddOneEquivZMod (p ^ s))
  refine Fintype.card_congr (Equiv.subtypeEquiv e ?_)
  intro x
  have he : ∀ i : Fin d, e x i = (((x i : ℕ) + 1 : ℤ) : ZMod (p ^ s)) := by
    intro i
    simp [e, finAddOneEquivZMod]
  have he_p : ∀ i : Fin d,
      ZMod.castHom (dvd_pow_self p (Nat.one_le_iff_ne_zero.mp hs)) (ZMod p) (e x i) =
        (((x i : ℕ) + 1 : ℤ) : ZMod p) := by
    intro i
    rw [he i, map_intCast]
  constructor
  · rintro ⟨hf, hj⟩
    refine ⟨fun j => ?_, ?_⟩
    · have h1 := (eval_mod_eq_zero_iff_zmod (n := p ^ s) (f j)
        (fun i => ((x i : ℕ) + 1 : ℤ))).mp (hf j)
      simpa [he] using h1
    · have h2 := (not_dvd_jac_iff_zmod (p := p) f (fun i => ((x i : ℕ) + 1 : ℤ))).mp hj
      simpa [he_p] using h2
  · rintro ⟨hf, hj⟩
    refine ⟨fun j => ?_, ?_⟩
    · apply (eval_mod_eq_zero_iff_zmod (n := p ^ s) (f j)
        (fun i => ((x i : ℕ) + 1 : ℤ))).mpr
      simpa [he] using hf j
    · apply (not_dvd_jac_iff_zmod (p := p) f (fun i => ((x i : ℕ) + 1 : ℤ))).mpr
      simpa [he_p] using hj

private lemma card_nonSingMod_one_eq_zmodCount
    (d : ℕ) (f : Fin d → MvPolynomial (Fin d) ℤ) (p : ℕ) [Fact p.Prime] :
    Fintype.card (NonSingMod d f p 1 le_rfl) = VKNonSingularZModCount d f p := by
  unfold NonSingMod VKNonSingularZModCount
  have h1 : p ∣ p ^ 1 := by simp
  have h2 : p ^ 1 ∣ p := by simp
  let e0 : ZMod (p ^ 1) ≃ ZMod p :=
    { toFun := ZMod.castHom h1 (ZMod p)
      invFun := ZMod.castHom h2 (ZMod (p ^ 1))
      left_inv := fun a => by
        have hc : (ZMod.castHom h2 (ZMod (p ^ 1))).comp (ZMod.castHom h1 (ZMod p)) =
            RingHom.id (ZMod (p ^ 1)) := by
          rw [ZMod.castHom_comp]
          exact ZMod.castHom_self
        exact RingHom.congr_fun hc a
      right_inv := fun a => by
        have hc : (ZMod.castHom h1 (ZMod p)).comp (ZMod.castHom h2 (ZMod (p ^ 1))) =
            RingHom.id (ZMod p) := by
          rw [ZMod.castHom_comp]
          exact ZMod.castHom_self
        exact RingHom.congr_fun hc a }
  let e : (Fin d → ZMod (p ^ 1)) ≃ (Fin d → ZMod p) :=
    Equiv.piCongrRight (fun _ => e0)
  refine Fintype.card_congr (Equiv.subtypeEquiv e ?_)
  intro a
  have hcond : ∀ j : Fin d,
      MvPolynomial.eval a (MvPolynomial.map (Int.castRingHom (ZMod (p ^ 1))) (f j)) = 0 ↔
      MvPolynomial.eval (e a) (MvPolynomial.map (Int.castRingHom (ZMod p)) (f j)) = 0 := by
    intro j
    constructor
    · intro h
      have := congrArg (ZMod.castHom h1 (ZMod p)) h
      rw [eval_zmod_castHom h1, map_zero] at this
      exact this
    · intro h
      have := congrArg (ZMod.castHom h2 (ZMod (p ^ 1))) h
      rw [eval_zmod_castHom h2, map_zero] at this
      have ha : (fun i => ZMod.castHom h2 (ZMod (p ^ 1)) (e a i)) = a := by
        ext i
        exact e0.left_inv (a i)
      rw [ha] at this
      exact this
  constructor
  · rintro ⟨hf, hj⟩
    exact ⟨fun j => (hcond j).mp (hf j), hj⟩
  · rintro ⟨hf, hj⟩
    exact ⟨fun j => (hcond j).mpr (hf j), hj⟩

/-! ### Hensel lifting step from `p ^ m` to `p ^ (m + 1)` -/

private lemma card_nonSingMod_succ
    (d : ℕ) (f : Fin d → MvPolynomial (Fin d) ℤ) (p m : ℕ) [Fact p.Prime] (hm : 1 ≤ m) :
    Fintype.card (NonSingMod d f p (m + 1) (Nat.le_succ_of_le hm)) =
      Fintype.card (NonSingMod d f p m hm) := by
  have hp : p.Prime := Fact.out
  have hp_pos : 0 < p := hp.pos
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  haveI : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero (m + 1) hp.ne_zero⟩
  have hdvd_succ : p ^ m ∣ p ^ (m + 1) := pow_dvd_pow p (Nat.le_succ m)
  have hdvd_m : p ∣ p ^ m := dvd_pow_self p (Nat.one_le_iff_ne_zero.mp hm)
  have hdvd_m1 : p ∣ p ^ (m + 1) := dvd_pow_self p (Nat.succ_ne_zero m)
  let red : ZMod (p ^ (m + 1)) →+* ZMod (p ^ m) := ZMod.castHom hdvd_succ (ZMod (p ^ m))
  let proj : NonSingMod d f p (m + 1) (Nat.le_succ_of_le hm) → NonSingMod d f p m hm :=
    fun b =>
      ⟨fun i => red (b.1 i),
        ⟨fun j => by
          have h := congrArg red (b.2.1 j)
          rw [eval_zmod_castHom hdvd_succ, map_zero] at h
          exact h,
         by
          have hcomp : ∀ k : Fin d,
              ZMod.castHom hdvd_m (ZMod p) (red (b.1 k)) =
                ZMod.castHom hdvd_m1 (ZMod p) (b.1 k) := by
            intro k
            change ((ZMod.castHom hdvd_m (ZMod p)).comp red) (b.1 k) = _
            rw [ZMod.castHom_comp]
          simpa [hcomp] using b.2.2⟩⟩
  refine Fintype.card_of_bijective (f := proj) ?_
  -- Show `proj` is bijective by proving every `a` has a unique lift `b` with `proj b = a`.
  have hexists_unique : ∀ a : NonSingMod d f p m hm, ∃! b, proj b = a := by
    intro a
    -- Integer representative `y` of `a`
    let y : Fin d → ℤ := fun i => ((a.1 i).val : ℤ)
    have hy_mod : ∀ i : Fin d, (y i : ZMod (p ^ m)) = a.1 i := by
      intro i
      simp [y]
    have hy_p : ∀ i : Fin d,
        (y i : ZMod p) = ZMod.castHom hdvd_m (ZMod p) (a.1 i) := by
      intro i
      rw [← hy_mod i, map_intCast]
    -- `p ^ m ∣ f_j(y)` so `f_j(y) = p ^ m * q j`
    have hfy_dvd : ∀ j : Fin d, ((p ^ m : ℕ) : ℤ) ∣ MvPolynomial.eval y (f j) := by
      intro j
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, eval_intCast_zmod]
      simpa [hy_mod] using a.2.1 j
    let q : Fin d → ℤ := fun j => Classical.choose (hfy_dvd j)
    have hq : ∀ j : Fin d, MvPolynomial.eval y (f j) = ((p ^ m : ℕ) : ℤ) * q j :=
      fun j => Classical.choose_spec (hfy_dvd j)
    -- Jacobian matrix `J` over the field `ZMod p`
    let J : Matrix (Fin d) (Fin d) (ZMod p) :=
      Matrix.of fun i j : Fin d =>
        MvPolynomial.eval (fun k => (y k : ZMod p))
          (MvPolynomial.pderiv i (MvPolynomial.map (Int.castRingHom (ZMod p)) (f j)))
    have hJ_det : J.det ≠ 0 := by
      simpa [J, hy_p] using a.2.2
    have hJ_unit : IsUnit J.det := isUnit_iff_ne_zero.mpr hJ_det
    have hJ_inv_mul : J⁻¹ * J = 1 := Matrix.nonsing_inv_mul J hJ_unit
    have hJ_mul_inv : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv J hJ_unit
    -- Helper: for any integer direction `h`, `f_j(y + p^m h) ≡ 0 (mod p^{m+1})` iff
    -- `(h mod p) ᵥ* J = -(q mod p)`.
    have hlift_iff : ∀ h : Fin d → ℤ,
        (∀ j : Fin d,
          MvPolynomial.eval (fun i => ((y i + ((p ^ m : ℕ) : ℤ) * h i : ℤ) : ZMod (p ^ (m + 1))))
            (MvPolynomial.map (Int.castRingHom (ZMod (p ^ (m + 1)))) (f j)) = 0) ↔
        (fun i => (h i : ZMod p)) = (fun j => -(q j : ZMod p)) ᵥ* J⁻¹ := by
      intro h
      have hpow_ne : ((p ^ m : ℕ) : ℤ) ≠ 0 := by positivity
      have hpow_sq : ((p ^ (m + 1) : ℕ) : ℤ) ∣ ((p ^ m : ℕ) : ℤ) ^ 2 := by
        refine ⟨((p ^ (m - 1) : ℕ) : ℤ), ?_⟩
        norm_cast
        rw [← pow_add, ← pow_mul]
        congr 1
        omega
      have hstep : ∀ j : Fin d,
          MvPolynomial.eval (fun i => ((y i + ((p ^ m : ℕ) : ℤ) * h i : ℤ) : ZMod (p ^ (m + 1))))
            (MvPolynomial.map (Int.castRingHom (ZMod (p ^ (m + 1)))) (f j)) = 0 ↔
          ((fun i => (h i : ZMod p)) ᵥ* J) j = -(q j : ZMod p) := by
        intro j
        rw [← eval_intCast_zmod, ZMod.intCast_zmod_eq_zero_iff_dvd]
        obtain ⟨r, hr⟩ := vk_taylor ℤ d (f j) y h ((p ^ m : ℕ) : ℤ)
        rw [hr, hq j]
        have hr_dvd : ((p ^ (m + 1) : ℕ) : ℤ) ∣ ((p ^ m : ℕ) : ℤ) ^ 2 * r :=
          dvd_mul_of_dvd_left hpow_sq r
        rw [dvd_add_left hr_dvd]
        have hfac : ((p ^ m : ℕ) : ℤ) * q j +
            ((p ^ m : ℕ) : ℤ) *
              (∑ i : Fin d, h i * MvPolynomial.eval y (MvPolynomial.pderiv i (f j))) =
            ((p ^ m : ℕ) : ℤ) *
              (q j + ∑ i : Fin d, h i * MvPolynomial.eval y (MvPolynomial.pderiv i (f j))) := by
          ring
        rw [hfac]
        have hpm1 : ((p ^ (m + 1) : ℕ) : ℤ) = ((p ^ m : ℕ) : ℤ) * (p : ℤ) := by
          push_cast [pow_succ]
          ring
        rw [hpm1, mul_dvd_mul_iff_left hpow_ne, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        have hsum :
            (∑ i : Fin d, (h i : ZMod p) *
              ((MvPolynomial.eval y (MvPolynomial.pderiv i (f j)) : ℤ) : ZMod p)) =
            ((fun i => (h i : ZMod p)) ᵥ* J) j := by
          simp only [Matrix.vecMul, dotProduct, J, Matrix.of_apply]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [pderiv_eval_intCast_zmod]
        rw [hsum, add_eq_zero_iff_eq_neg']
      constructor
      · intro hf
        have hv : (fun i => (h i : ZMod p)) ᵥ* J = (fun j => -(q j : ZMod p)) := by
          ext j
          exact (hstep j).mp (hf j)
        calc
          (fun i => (h i : ZMod p))
              = (fun i => (h i : ZMod p)) ᵥ* 1 := (Matrix.vecMul_one _).symm
          _ = (fun i => (h i : ZMod p)) ᵥ* (J * J⁻¹) := by rw [hJ_mul_inv]
          _ = ((fun i => (h i : ZMod p)) ᵥ* J) ᵥ* J⁻¹ := (Matrix.vecMul_vecMul _ _ _).symm
          _ = (fun j => -(q j : ZMod p)) ᵥ* J⁻¹ := by rw [hv]
      · intro hsol j
        apply (hstep j).mpr
        have hv : (fun i => (h i : ZMod p)) ᵥ* J = (fun j => -(q j : ZMod p)) := by
          rw [hsol, Matrix.vecMul_vecMul, hJ_inv_mul, Matrix.vecMul_one]
        exact congrFun hv j
    -- Construct the unique lift `b0`
    let h0_mod : Fin d → ZMod p := (fun j => -(q j : ZMod p)) ᵥ* J⁻¹
    let h0 : Fin d → ℤ := fun i => ((h0_mod i).val : ℤ)
    have hh0_mod : (fun i => (h0 i : ZMod p)) = h0_mod := by
      ext i
      simp [h0]
    let b0_val : Fin d → ZMod (p ^ (m + 1)) :=
      fun i => ((y i + ((p ^ m : ℕ) : ℤ) * h0 i : ℤ) : ZMod (p ^ (m + 1)))
    have hb0_red : ∀ i : Fin d, red (b0_val i) = a.1 i := by
      intro i
      dsimp only [b0_val]
      rw [map_intCast]
      push_cast
      have hpm0 : ((p : ZMod (p ^ m)) ^ m) = 0 := by
        rw [← Nat.cast_pow, ZMod.natCast_self]
      rw [hpm0, zero_mul, add_zero, hy_mod i]
    have hb0_p : ∀ i : Fin d,
        ZMod.castHom hdvd_m1 (ZMod p) (b0_val i) =
          ZMod.castHom hdvd_m (ZMod p) (a.1 i) := by
      intro i
      have hcomp : ZMod.castHom hdvd_m1 (ZMod p) (b0_val i) =
          ZMod.castHom hdvd_m (ZMod p) (red (b0_val i)) := by
        change _ = ((ZMod.castHom hdvd_m (ZMod p)).comp red) (b0_val i)
        rw [ZMod.castHom_comp]
      rw [hcomp, hb0_red i]
    let b0 : NonSingMod d f p (m + 1) (Nat.le_succ_of_le hm) :=
      ⟨b0_val,
        ⟨(hlift_iff h0).mpr hh0_mod,
         by simpa [hb0_p] using a.2.2⟩⟩
    refine ⟨b0, ?_, ?_⟩
    · apply Subtype.ext
      ext i
      exact hb0_red i
    · intro b hb
      -- Any `b` with `proj b = a` has `b.1 i = y i + p^m * h i` for some `h : Fin d → ℤ`.
      have hb_dvd : ∀ i : Fin d, ((p ^ m : ℕ) : ℤ) ∣ (((b.1 i).val : ℤ) - y i) := by
        intro i
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        have hbi : red (b.1 i) = a.1 i := congrFun (congrArg Subtype.val hb) i
        have hval : ((b.1 i).val : ZMod (p ^ m)) = red (b.1 i) := by
          rw [← map_natCast red (b.1 i).val, ZMod.natCast_zmod_val]
        rw [hval, hbi, hy_mod i, sub_self]
      let h : Fin d → ℤ := fun i => Classical.choose (hb_dvd i)
      have hh : ∀ i : Fin d, (((b.1 i).val : ℤ)) = y i + ((p ^ m : ℕ) : ℤ) * h i := by
        intro i
        have spec := Classical.choose_spec (hb_dvd i)
        linarith
      have hb_eq : ∀ i : Fin d,
          b.1 i = ((y i + ((p ^ m : ℕ) : ℤ) * h i : ℤ) : ZMod (p ^ (m + 1))) := by
        intro i
        rw [← hh i]
        simp
      have hh_mod : (fun i => (h i : ZMod p)) = h0_mod := by
        apply (hlift_iff h).mp
        intro j
        have hfun :
            (fun i => ((y i + ((p ^ m : ℕ) : ℤ) * h i : ℤ) : ZMod (p ^ (m + 1)))) = b.1 :=
          funext (fun i => (hb_eq i).symm)
        rw [hfun]
        exact b.2.1 j
      apply Subtype.ext
      ext i
      rw [hb_eq i]
      dsimp only [b0, b0_val]
      have hdiff : (p : ℤ) ∣ (h i - h0 i) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [congrFun hh_mod i, congrFun hh0_mod i, sub_self]
      have hdiff_mul : ((p ^ (m + 1) : ℕ) : ℤ) ∣
          ((y i + ((p ^ m : ℕ) : ℤ) * h i) - (y i + ((p ^ m : ℕ) : ℤ) * h0 i)) := by
        have heq : (y i + ((p ^ m : ℕ) : ℤ) * h i) - (y i + ((p ^ m : ℕ) : ℤ) * h0 i) =
            ((p ^ m : ℕ) : ℤ) * (h i - h0 i) := by ring
        rw [heq]
        have hpm1 : ((p ^ (m + 1) : ℕ) : ℤ) = ((p ^ m : ℕ) : ℤ) * (p : ℤ) := by
          push_cast [pow_succ]
          ring
        rw [hpm1]
        exact mul_dvd_mul_left _ hdiff
      rw [← sub_eq_zero]
      have hsub : ((y i + ((p ^ m : ℕ) : ℤ) * h i : ℤ) : ZMod (p ^ (m + 1))) -
          ((y i + ((p ^ m : ℕ) : ℤ) * h0 i : ℤ) : ZMod (p ^ (m + 1))) =
          (((y i + ((p ^ m : ℕ) : ℤ) * h i) - (y i + ((p ^ m : ℕ) : ℤ) * h0 i) : ℤ) :
            ZMod (p ^ (m + 1))) := by
        push_cast
        ring
      rw [hsub, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact hdiff_mul
  constructor
  · intro b₁ b₂ h12
    obtain ⟨b, _, huniq⟩ := hexists_unique (proj b₁)
    rw [huniq b₁ rfl, huniq b₂ h12.symm]
  · intro a
    obtain ⟨b, hb, _⟩ := hexists_unique a
    exact ⟨b, hb⟩

/-- By induction on `s ≥ 1`, `Fintype.card (NonSingMod d f p s hs)` is independent of `s`. -/
private lemma card_nonSingMod_eq_one
    (d : ℕ) (f : Fin d → MvPolynomial (Fin d) ℤ) (p : ℕ) [Fact p.Prime] :
    ∀ s : ℕ, ∀ hs : 1 ≤ s,
      Fintype.card (NonSingMod d f p s hs) = Fintype.card (NonSingMod d f p 1 le_rfl)
  | 0, hs => absurd hs (by omega)
  | 1, _ => rfl
  | m + 2, _ => by
      rw [card_nonSingMod_succ d f p (m + 1) (Nat.succ_le_succ (Nat.zero_le m))]
      exact card_nonSingMod_eq_one d f p (m + 1) (Nat.succ_le_succ (Nat.zero_le m))

theorem vk_non_singular_mod_prime : VKNonSingularModPrimeStatement := by
  intro d f p s _ _ hs
  rw [vkNonSingularCount_eq_card_nonSingMod d f p s hs,
      card_nonSingMod_eq_one d f p s hs,
      card_nonSingMod_one_eq_zmodCount d f p]

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

end
