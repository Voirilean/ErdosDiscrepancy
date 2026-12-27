import Mathlib
import ErdosDiscrepancy.Impl.VKNonSingularAux.Eliminant
import ErdosDiscrepancy.Impl.VKNonSingularAux.FormalIFT

/-!
# Mod-`p` non-singular zero bound via eliminant and perturbation

This file provides `VKModPCountStatement` and its proof `vk_mod_p_count`.

Statement source: `docs/shared/notes/M02D6C2A1CBC_WOOLEY-plan.md`, item 5
(`VKModPCountStatement`), the mod-`p` counting step in the elementary route to
Ford's Lemma 2.4 (Wooley's lemma), following Matoušek, *Polynomials* (Math++
lecture notes), Theorem 9.2 and Lemma 9.3, and Chen–Kayal–Wigderson, §5.

For a prime `p`, polynomials `f_j ∈ F_p[x_1,…,x_d]` with `1 ≤ kk j` and
`deg f_j ≤ kk j`, the number of common zeros `a ∈ (F_p)^d` at which the
Jacobian determinant `det(∂_i f_j(a))` is nonzero is at most `∏ j, kk j`.

Proof route (item 5 of the plan):
* If there are at most one such zero, the bound is trivial since `∏ kk j ≥ 1`.
* Otherwise lift each non-singular zero `a` to an exact power-series solution
  `α a ∈ PowerSeries (ZMod p)^d` via the formal implicit function theorem
  (`vk_formal_ift`).
* Choose a linear polynomial `π` over `R = PowerSeries (ZMod p)` whose values
  at the lifts `α a` are pairwise distinct.  Concretely, choose `ξ ∈ R`
  avoiding the finitely many roots of the separation polynomials
  `∑ i, (α a i - α a' i) X^i`; this is possible because `R` is an infinite
  integral domain.
* Apply the eliminant lemma (`vk_eliminant`) over the fraction field
  `K = FractionRing R` to obtain a nonzero `h ∈ K[y, z]` with
  `h(f, π) = 0` and `deg_z h ≤ ∏ kk j`; clear denominators to `h' ∈ R[y, z]`.
* Perturb the right-hand side by `δ ∈ (X^M R)^d`, chosen so that a nonzero
  `z`-coefficient of `h'` remains nonzero after substituting `δ`.  Existence
  uses injectivity of variable scaling `y_i ↦ X^M y_i` (proved over the
  fraction field) and nonvanishing of nonzero polynomials over the infinite
  domain `R`, together with `MvPolynomial.funext`.
* The formal IFT uniqueness part gives new lifts `β a ≡ α a (mod X^M)`, hence
  the values `π(β a)` remain pairwise distinct.  They are roots of the
  nonzero univariate polynomial `h'(δ, z)` of degree at most `∏ kk j`, so the
  root bound over the integral domain `R` yields the desired count.
-/


noncomputable section

open scoped BigOperators Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-! ### Auxiliary lemmas for the mod-p non-singular zero bound -/

private lemma vk_powerSeries_infinite (p : ℕ) [Fact p.Prime] :
    Infinite (PowerSeries (ZMod p)) := by
  haveI : Nontrivial (ZMod p) := ZMod.nontrivial p
  refine Infinite.of_injective (fun n : ℕ => (PowerSeries.X : PowerSeries (ZMod p)) ^ n) ?_
  intro m n hmn
  by_contra hmn'
  have hcoeff := congrArg (PowerSeries.coeff (ZMod p) m) hmn
  rw [PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow] at hcoeff
  simp [hmn'] at hcoeff

private lemma vk_exists_eval_ne_zero {A : Type*} [CommRing A] [IsDomain A] [Infinite A]
    {d : ℕ} {c : MvPolynomial (Fin d) A} (hc : c ≠ 0) :
    ∃ ε : Fin d → A, MvPolynomial.eval ε c ≠ 0 := by
  by_contra h
  push_neg at h
  exact hc (MvPolynomial.funext (p := c) (q := 0) (fun x => by simp [h x]))

private lemma vk_coeff_X_pow_mul_eq_zero {A : Type*} [CommRing A] {m n : ℕ}
    (h : n < m) (ψ : PowerSeries A) :
    PowerSeries.coeff A n ((PowerSeries.X : PowerSeries A) ^ m * ψ) = 0 := by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hsum : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
  have hne : p.1 ≠ m := by omega
  rw [PowerSeries.coeff_X_pow, if_neg hne, zero_mul]

private lemma vk_totalDegree_map_le {R S : Type*} [CommSemiring R] [CommSemiring S]
    {σ : Type*} (φ : R →+* S) (p : MvPolynomial σ R) :
    (MvPolynomial.map φ p).totalDegree ≤ p.totalDegree := by
  rw [MvPolynomial.totalDegree_eq, MvPolynomial.totalDegree_eq]
  refine Finset.sup_le fun m hm => ?_
  exact Finset.le_sup (f := fun m : σ →₀ ℕ => (Finsupp.toMultiset m).card)
    (MvPolynomial.support_map_subset φ p hm)

private lemma vk_degreeOf_map_le {R S : Type*} [CommSemiring R] [CommSemiring S]
    {σ : Type*} (φ : R →+* S) (i : σ) (p : MvPolynomial σ R) :
    MvPolynomial.degreeOf i (MvPolynomial.map φ p) ≤ MvPolynomial.degreeOf i p := by
  rw [MvPolynomial.degreeOf_le_iff]
  intro m hm
  exact (MvPolynomial.degreeOf_le_iff.mp le_rfl) m (MvPolynomial.support_map_subset φ p hm)

private lemma vk_degreeOf_rename_equiv {R : Type*} [CommSemiring R]
    {σ τ : Type*} [DecidableEq σ] [DecidableEq τ]
    (e : σ ≃ τ) (i : τ) (p : MvPolynomial σ R) :
    MvPolynomial.degreeOf i (MvPolynomial.rename (⇑e) p) = MvPolynomial.degreeOf (e.symm i) p := by
  apply le_antisymm
  · rw [MvPolynomial.degreeOf_le_iff]
    intro m hm
    rw [MvPolynomial.support_rename_of_injective e.injective] at hm
    obtain ⟨m0, hm0, rfl⟩ := Finset.mem_image.mp hm
    rw [Finsupp.mapDomain_equiv_apply]
    exact (MvPolynomial.degreeOf_le_iff (n := e.symm i) (f := p)
      (d := MvPolynomial.degreeOf (e.symm i) p)).mp le_rfl m0 hm0
  · rw [MvPolynomial.degreeOf_le_iff]
    intro m hm
    have hm' : Finsupp.mapDomain (⇑e) m ∈ (MvPolynomial.rename (⇑e) p).support := by
      rw [MvPolynomial.support_rename_of_injective e.injective]
      exact Finset.mem_image.mpr ⟨m, hm, rfl⟩
    have h := (MvPolynomial.degreeOf_le_iff (n := i)
      (f := MvPolynomial.rename (⇑e) p)
      (d := MvPolynomial.degreeOf i (MvPolynomial.rename (⇑e) p))).mp le_rfl _ hm'
    rw [Finsupp.mapDomain_equiv_apply] at h
    exact h

private lemma vk_eval_aeval {R : Type*} [CommSemiring R] {σ τ : Type*}
    (A : σ → MvPolynomial τ R) (β : τ → R) (p : MvPolynomial σ R) :
    MvPolynomial.eval β (MvPolynomial.aeval A p) =
      MvPolynomial.eval (fun i => MvPolynomial.eval β (A i)) p := by
  induction p using MvPolynomial.induction_on with
  | h_C a => simp
  | h_add p q hp hq =>
      calc
        MvPolynomial.eval β (MvPolynomial.aeval A (p + q))
            = MvPolynomial.eval β (MvPolynomial.aeval A p + MvPolynomial.aeval A q) := by
                rw [map_add]
        _ = MvPolynomial.eval β (MvPolynomial.aeval A p) +
              MvPolynomial.eval β (MvPolynomial.aeval A q) := by rw [MvPolynomial.eval_add]
        _ = MvPolynomial.eval (fun j => MvPolynomial.eval β (A j)) p +
              MvPolynomial.eval (fun j => MvPolynomial.eval β (A j)) q := by rw [hp, hq]
        _ = MvPolynomial.eval (fun j => MvPolynomial.eval β (A j)) (p + q) := by
              rw [MvPolynomial.eval_add]
  | h_X p i hp =>
      calc
        MvPolynomial.eval β (MvPolynomial.aeval A (p * MvPolynomial.X i))
            = MvPolynomial.eval β (MvPolynomial.aeval A p * A i) := by
                rw [map_mul, MvPolynomial.aeval_X]
        _ = MvPolynomial.eval β (MvPolynomial.aeval A p) * MvPolynomial.eval β (A i) := by
                rw [MvPolynomial.eval_mul]
        _ = MvPolynomial.eval (fun j => MvPolynomial.eval β (A j)) p *
              MvPolynomial.eval β (A i) := by rw [hp]
        _ = MvPolynomial.eval (fun j => MvPolynomial.eval β (A j)) (p * MvPolynomial.X i) := by
                rw [MvPolynomial.eval_mul, MvPolynomial.eval_X]

private lemma vk_map_aeval {R K : Type*} [CommSemiring R] [CommSemiring K] (φ : R →+* K)
    {σ τ : Type*} (A : σ → MvPolynomial τ R) (p : MvPolynomial σ R) :
    MvPolynomial.map φ (MvPolynomial.aeval A p) =
      MvPolynomial.aeval (fun i => MvPolynomial.map φ (A i)) (MvPolynomial.map φ p) := by
  let g : σ → MvPolynomial τ K := fun i => MvPolynomial.map φ (A i)
  induction p using MvPolynomial.induction_on with
  | h_C a => simp
  | h_add p q hp hq =>
      calc
        MvPolynomial.map φ (MvPolynomial.aeval A (p + q))
            = MvPolynomial.map φ (MvPolynomial.aeval A p + MvPolynomial.aeval A q) := by
                rw [map_add]
        _ = MvPolynomial.map φ (MvPolynomial.aeval A p) +
              MvPolynomial.map φ (MvPolynomial.aeval A q) := by rw [map_add]
        _ = MvPolynomial.aeval g (MvPolynomial.map φ p) +
              MvPolynomial.aeval g (MvPolynomial.map φ q) := by rw [hp, hq]
        _ = MvPolynomial.aeval g (MvPolynomial.map φ p + MvPolynomial.map φ q) := by
              rw [map_add]
        _ = MvPolynomial.aeval g (MvPolynomial.map φ (p + q)) := by
              have hmap : MvPolynomial.map φ (p + q) =
                  MvPolynomial.map φ p + MvPolynomial.map φ q := map_add _ _ _
              rw [hmap, map_add]
  | h_X p i hp =>
      calc
        MvPolynomial.map φ (MvPolynomial.aeval A (p * MvPolynomial.X i))
            = MvPolynomial.map φ (MvPolynomial.aeval A p * A i) := by
                rw [map_mul, MvPolynomial.aeval_X]
        _ = MvPolynomial.map φ (MvPolynomial.aeval A p) * MvPolynomial.map φ (A i) := by
                rw [map_mul]
        _ = MvPolynomial.aeval g (MvPolynomial.map φ p) * g i := by rw [hp]
        _ = MvPolynomial.aeval g (MvPolynomial.map φ p * MvPolynomial.X i) := by
                rw [map_mul, MvPolynomial.aeval_X]
        _ = MvPolynomial.aeval g (MvPolynomial.map φ (p * MvPolynomial.X i)) := by
                have hmap : MvPolynomial.map φ (p * MvPolynomial.X i) =
                    MvPolynomial.map φ p * MvPolynomial.X i := by
                  rw [map_mul, MvPolynomial.map_X]
                rw [hmap, map_mul, MvPolynomial.aeval_X]

private lemma vk_clear_denominators {R K : Type*} [CommRing R] [IsDomain R] [CommRing K]
    [Algebra R K] [IsFractionRing R K] {n : ℕ} (h : MvPolynomial (Fin n) K) :
    ∃ (s : R) (h' : MvPolynomial (Fin n) R), s ≠ 0 ∧
      MvPolynomial.map (algebraMap R K) h' = MvPolynomial.C (algebraMap R K s) * h := by
  classical
  have hdata : ∀ m : h.support, ∃ p : R × nonZeroDivisors R,
      h.coeff m.1 * algebraMap R K (p.2 : R) = algebraMap R K p.1 :=
    fun m => IsLocalization.surj (nonZeroDivisors R) (h.coeff m.1)
  let dat : h.support → R × nonZeroDivisors R := fun m => Classical.choose (hdata m)
  have hdat : ∀ m : h.support, h.coeff m.1 * algebraMap R K ((dat m).2 : R) =
      algebraMap R K (dat m).1 := fun m => Classical.choose_spec (hdata m)
  let y : h.support → R := fun m => ((dat m).2 : R)
  let x : h.support → R := fun m => (dat m).1
  have hy_ne : ∀ m, y m ≠ 0 := fun m =>
    mem_nonZeroDivisors_iff_ne_zero.mp (dat m).2.2
  let s : R := ∏ m : h.support, y m
  have hs_ne : s ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun m _ => hy_ne m)
  let h' : MvPolynomial (Fin n) R :=
    ∑ m : h.support, MvPolynomial.monomial m.1 (x m * ∏ m' ∈ (Finset.univ.erase m), y m')
  refine ⟨s, h', hs_ne, ?_⟩
  ext u
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul]
  by_cases hu : u ∈ h.support
  · let m0 : h.support := ⟨u, hu⟩
    have hcoeff_h' : MvPolynomial.coeff u h' =
        x m0 * ∏ m' ∈ (Finset.univ.erase m0), y m' := by
      dsimp only [h']
      rw [MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single m0]
      · rw [MvPolynomial.coeff_monomial, if_pos rfl]
      · intro m _ hm
        rw [MvPolynomial.coeff_monomial]
        have hne : m.1 ≠ u := by
          intro hEq
          exact hm (Subtype.ext hEq)
        rw [if_neg hne]
      · intro hnot
        exact absurd (Finset.mem_univ m0) hnot
    rw [hcoeff_h', map_mul, map_prod]
    have hsm : algebraMap R K s =
        algebraMap R K (y m0) *
          ∏ m' ∈ (Finset.univ.erase m0), algebraMap R K (y m') := by
      dsimp [s]
      rw [map_prod]
      rw [Finset.mul_prod_erase (h.support.attach)
        (fun m => algebraMap R K (y m)) (Finset.mem_attach h.support m0)]
    rw [hsm]
    have hm0 := hdat m0
    rw [← hm0]
    ring
  · have hcoeff_h' : MvPolynomial.coeff u h' = 0 := by
      dsimp only [h']
      rw [MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [MvPolynomial.coeff_monomial]
      have hne : m.1 ≠ u := by
        intro hEq
        exact hu (hEq ▸ m.2)
      rw [if_neg hne]
    rw [hcoeff_h', map_zero]
    have hcoeff_h : h.coeff u = 0 := by
      by_contra hne
      exact hu ((MvPolynomial.mem_support_iff).mpr hne)
    rw [hcoeff_h, mul_zero]

private lemma vk_scaling_injective {R K : Type*} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] (hφ : Function.Injective (algebraMap R K)) (a : R) (ha : a ≠ 0) {d : ℕ} :
    Function.Injective (fun p : MvPolynomial (Fin d) R =>
      MvPolynomial.aeval (fun i : Fin d => MvPolynomial.C a * MvPolynomial.X i) p) := by
  let T : MvPolynomial (Fin d) R →ₐ[R] MvPolynomial (Fin d) R :=
    MvPolynomial.aeval (fun i : Fin d => MvPolynomial.C a * MvPolynomial.X i)
  let aK : K := algebraMap R K a
  have haK : aK ≠ 0 := by
    intro h
    have h' : algebraMap R K a = 0 := h
    have h0 : algebraMap R K a = algebraMap R K 0 := by
      rw [h', (algebraMap R K).map_zero]
    exact ha (hφ h0)
  let TK : MvPolynomial (Fin d) K →ₐ[K] MvPolynomial (Fin d) K :=
    MvPolynomial.aeval (fun i : Fin d => MvPolynomial.C aK * MvPolynomial.X i)
  let SK : MvPolynomial (Fin d) K →ₐ[K] MvPolynomial (Fin d) K :=
    MvPolynomial.aeval (fun i : Fin d => MvPolynomial.C aK⁻¹ * MvPolynomial.X i)
  have hST : SK.comp TK = AlgHom.id K (MvPolynomial (Fin d) K) := by
    apply MvPolynomial.algHom_ext
    intro i
    change SK (TK (MvPolynomial.X i)) = MvPolynomial.X i
    dsimp only [TK, SK]
    rw [MvPolynomial.aeval_X, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
    rw [MvPolynomial.algebraMap_eq]
    have hcoef : (MvPolynomial.C aK : MvPolynomial (Fin d) K) *
        MvPolynomial.C aK⁻¹ = 1 := by
      rw [← MvPolynomial.C_mul, mul_inv_cancel₀ haK, MvPolynomial.C_1]
    rw [← mul_assoc, hcoef, one_mul]
  have hTK_inj : Function.Injective TK := by
    intro p q hpq
    have hcongr := congrArg SK hpq
    have h1 : SK (TK p) = p := by simpa using (show (SK.comp TK) p = (AlgHom.id K _) p by rw [hST])
    have h2 : SK (TK q) = q := by simpa using (show (SK.comp TK) q = (AlgHom.id K _) q by rw [hST])
    rw [← h1, ← h2, hcongr]
  have hrel : ∀ p : MvPolynomial (Fin d) R,
      MvPolynomial.map (algebraMap R K) (T p) =
        TK (MvPolynomial.map (algebraMap R K) p) := by
    intro p
    have hmain := vk_map_aeval (algebraMap R K) (fun i : Fin d => MvPolynomial.C a * MvPolynomial.X i) p
    simpa [T, TK, aK, MvPolynomial.map_C, MvPolynomial.map_X] using hmain
  have hmapinj : Function.Injective (MvPolynomial.map (algebraMap R K) :
      MvPolynomial (Fin d) R → MvPolynomial (Fin d) K) :=
    MvPolynomial.map_injective _ hφ
  intro p q hpq
  have hTpq : T p = T q := hpq
  apply hmapinj
  apply hTK_inj
  rw [← hrel p, ← hrel q, hTpq]

private lemma vk_eval_finSuccEquiv {R : Type*} [CommSemiring R] {d : ℕ}
    (s : Fin d → R) (y : R) (p : MvPolynomial (Fin (d + 1)) R) :
    MvPolynomial.eval (Fin.cons y s) p =
      Polynomial.eval y (Polynomial.map (MvPolynomial.eval s)
        ((MvPolynomial.finSuccEquiv R d) p)) := by
  induction p using MvPolynomial.induction_on with
  | h_C a =>
      rw [MvPolynomial.finSuccEquiv_apply]
      simp
  | h_add p q hp hq => simp [hp, hq]
  | h_X p i hp =>
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [hp, MvPolynomial.finSuccEquiv_X_zero]
      · simp [hp, MvPolynomial.finSuccEquiv_X_succ]


/-- The mod-`p` non-singular zero bound: for `p` prime, `d ≥ 1`, polynomials
`f_j` of total degree at most `kk j` (with `kk j ≥ 1`), the number of common
zeros in `(F_p)^d` with nonzero Jacobian determinant is at most `∏ kk j`. -/
def VKModPCountStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (d : ℕ)
    (f : Fin d → MvPolynomial (Fin d) (ZMod p)) (kk : Fin d → ℕ),
    1 ≤ d → (∀ j, 1 ≤ kk j) → (∀ j, (f j).totalDegree ≤ kk j) →
    Fintype.card { a : Fin d → ZMod p //
      (∀ j, MvPolynomial.eval a (f j) = 0) ∧
      (Matrix.det (Matrix.of fun i j : Fin d =>
        MvPolynomial.eval a (MvPolynomial.pderiv i (f j)))) ≠ 0 }
      ≤ ∏ j : Fin d, kk j

/-- Bound on the number of non-singular common zeros modulo a prime `p` by
`∏ kk j`, the product of the degree bounds (Matoušek Lemma 9.3 plus formal
implicit function theorem; item 5 of the plan). -/
theorem vk_mod_p_count : VKModPCountStatement := by
  intro p hpinst d f kk hd hkk hf
  classical
  let Fp := ZMod p
  let R := PowerSeries Fp
  let K := FractionRing R
  haveI : IsDomain Fp := inferInstance
  haveI hRdomain : IsDomain R := inferInstance
  haveI hRinf : Infinite R := vk_powerSeries_infinite p
  haveI hKnontriv : Nontrivial R := inferInstance
  have hφinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  let φ : R →+* K := algebraMap R K
  let S := { a : Fin d → Fp // (∀ j, MvPolynomial.eval a (f j) = 0) ∧
      Matrix.det (Matrix.of fun i j : Fin d =>
        MvPolynomial.eval a (MvPolynomial.pderiv i (f j))) ≠ 0 }
  change Fintype.card S ≤ ∏ j : Fin d, kk j
  by_cases hNsmall : Fintype.card S ≤ 1
  · have hD1 : 1 ≤ ∏ j : Fin d, kk j := by
      exact Finset.one_le_prod' (fun j _ => hkk j)
    exact le_trans hNsmall hD1
  · have hN2 : 2 ≤ Fintype.card S := by
      have hlt : 1 < Fintype.card S := Nat.lt_of_not_le hNsmall
      omega
    -- exact lifts of each non-singular solution modulo `p`
    have hαexists : ∀ a : S, ∃ α : Fin d → R,
        (∀ i, PowerSeries.constantCoeff Fp (α i) = a.1 i) ∧
        (∀ j, MvPolynomial.eval₂ (PowerSeries.C Fp) α (f j) = 0) := by
      intro a
      have hjac : IsUnit (Matrix.det (Matrix.of fun i j : Fin d =>
          MvPolynomial.eval a.1 (MvPolynomial.pderiv i (f j)))) :=
        isUnit_iff_ne_zero.mpr a.2.2
      exact (vk_formal_ift).1 Fp d f a.1 hjac (fun _ : Fin d => (0 : R))
        (fun j => by simp [a.2.1 j])
    let α : S → Fin d → R := fun a => Classical.choose (hαexists a)
    have hα_const : ∀ a i, PowerSeries.constantCoeff Fp (α a i) = a.1 i :=
      fun a i => (Classical.choose_spec (hαexists a)).1 i
    have hα_eval : ∀ a j, MvPolynomial.eval₂ (PowerSeries.C Fp) (α a) (f j) = 0 :=
      fun a j => (Classical.choose_spec (hαexists a)).2 j
    -- polynomial separating two lifts
    let Ppol : S → S → Polynomial R := fun a a' =>
      ∑ i : Fin d, Polynomial.monomial (i : ℕ) (α a i - α a' i)
    have hPne : ∀ a a' : S, a ≠ a' → Ppol a a' ≠ 0 := by
      intro a a' hne hzero
      have hdiff : ∃ i : Fin d, a.1 i ≠ a'.1 i := by
        by_contra h
        push_neg at h
        exact hne (Subtype.ext (funext fun i => h i))
      obtain ⟨i, hi⟩ := hdiff
      have hcoefi : α a i - α a' i ≠ 0 := by
        intro h0
        have hc := congrArg (PowerSeries.constantCoeff Fp) h0
        simp only [map_sub, hα_const a i, hα_const a' i, map_zero] at hc
        exact hi (sub_eq_zero.mp hc)
      have hcoeff : (Ppol a a').coeff (i : ℕ) = α a i - α a' i := by
        dsimp [Ppol]
        rw [Polynomial.finset_sum_coeff]
        rw [Finset.sum_eq_single i]
        · rw [Polynomial.coeff_monomial, if_pos rfl]
        · intro j _ hj
          rw [Polynomial.coeff_monomial]
          have hji : ((j : Fin d) : ℕ) ≠ ((i : Fin d) : ℕ) := by
            intro hEq
            exact hj (Fin.ext hEq)
          rw [if_neg hji]
        · intro hnot
          exact absurd (Finset.mem_univ i) hnot
      have hc0 : (Ppol a a').coeff (i : ℕ) = 0 := by
        rw [hzero, Polynomial.coeff_zero]
      exact hcoefi (hcoeff.symm.trans hc0)
    let bad : Finset R := (Finset.univ : Finset (S × S)).biUnion fun q =>
      if hq : q.1 ≠ q.2 then
        (Polynomial.finite_setOf_isRoot (hPne q.1 q.2 hq)).toFinset
      else ∅
    have hbadfin : (↑bad : Set R).Finite := bad.finite_toSet
    obtain ⟨ξ, hξ⟩ := hbadfin.exists_not_mem
    have hξ_P : ∀ a a' : S, a ≠ a' → Polynomial.eval ξ (Ppol a a') ≠ 0 := by
      intro a a' hne heval
      have hroot : (Ppol a a').IsRoot ξ := heval
      have hmem_bad : ξ ∈ bad := by
        refine Finset.mem_biUnion.mpr ⟨(a, a'), Finset.mem_univ _, ?_⟩
        rw [dif_pos hne]
        exact (Set.Finite.mem_toFinset _).mpr hroot
      exact hξ hmem_bad
    -- the linear projection π
    let πR : MvPolynomial (Fin d) R :=
      ∑ i : Fin d, MvPolynomial.C (ξ ^ (i : ℕ)) * MvPolynomial.X i
    have hπR_deg : πR.totalDegree ≤ 1 := by
      dsimp [πR]
      refine MvPolynomial.totalDegree_finsetSum_le ?_
      intro i _
      calc
        (MvPolynomial.C (ξ ^ (i : ℕ)) * MvPolynomial.X i).totalDegree
            ≤ (MvPolynomial.C (ξ ^ (i : ℕ))).totalDegree +
                (MvPolynomial.X i).totalDegree := MvPolynomial.totalDegree_mul _ _
        _ = 1 := by
          rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
    have eval_pi : ∀ β : Fin d → R,
        MvPolynomial.eval β πR = ∑ i : Fin d, ξ ^ (i : ℕ) * β i := by
      intro β
      dsimp [πR]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    -- pairwise distinct evaluations of π at the lifts α a
    have htα_ne : ∀ a a' : S, a ≠ a' →
        MvPolynomial.eval (α a) πR ≠ MvPolynomial.eval (α a') πR := by
      intro a a' hne heq
      have h0 : MvPolynomial.eval (α a) πR - MvPolynomial.eval (α a') πR = 0 :=
        sub_eq_zero.mpr heq
      have hdiff : MvPolynomial.eval (α a) πR - MvPolynomial.eval (α a') πR =
          Polynomial.eval ξ (Ppol a a') := by
        rw [eval_pi (α a), eval_pi (α a')]
        have hPev : Polynomial.eval ξ (Ppol a a') =
            ∑ i : Fin d, (α a i - α a' i) * ξ ^ (i : ℕ) := by
          dsimp [Ppol]
          rw [Polynomial.eval_finset_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Polynomial.eval_monomial]
        rw [hPev, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [hdiff] at h0
      exact hξ_P a a' hne h0
    -- map the polynomials to R and K
    let fR : Fin d → MvPolynomial (Fin d) R :=
      fun j => MvPolynomial.map (PowerSeries.C Fp) (f j)
    let F : Fin d → MvPolynomial (Fin d) K :=
      fun j => MvPolynomial.map φ (fR j)
    let πK : MvPolynomial (Fin d) K := MvPolynomial.map φ πR
    have hfR_deg : ∀ j, (fR j).totalDegree ≤ kk j := fun j =>
      (vk_totalDegree_map_le (PowerSeries.C Fp) (f j)).trans (hf j)
    have hF_deg : ∀ j, (F j).totalDegree ≤ kk j := fun j =>
      (vk_totalDegree_map_le φ (fR j)).trans (hfR_deg j)
    have hπK_deg : πK.totalDegree ≤ 1 :=
      (vk_totalDegree_map_le φ πR).trans hπR_deg
    -- eliminant identity over K
    obtain ⟨h, hh_ne, hh_eval, hh_deg⟩ :=
      vk_eliminant K d F πK kk hd hkk hF_deg hπK_deg
    -- clear denominators
    obtain ⟨s, h', hs_ne, hmap_h'⟩ := vk_clear_denominators (R := R) (K := K) h
    have hmapinj_d : Function.Injective (MvPolynomial.map φ :
        MvPolynomial (Fin d) R → MvPolynomial (Fin d) K) :=
      MvPolynomial.map_injective φ hφinj
    have hmapinj_d1 : Function.Injective (MvPolynomial.map φ :
        MvPolynomial (Fin (d + 1)) R → MvPolynomial (Fin (d + 1)) K) :=
      MvPolynomial.map_injective φ hφinj
    have hφs_ne : algebraMap R K s ≠ 0 := by
      intro h0
      apply hs_ne
      have h0' : algebraMap R K s = algebraMap R K (0 : R) := by
        rw [h0, map_zero]
      exact hφinj h0'
    have hCs_ne : MvPolynomial.C (algebraMap R K s) ≠
        (0 : MvPolynomial (Fin (d + 1)) K) := by
      rw [MvPolynomial.C_ne_zero]
      exact hφs_ne
    have hh'_ne : h' ≠ 0 := by
      intro hzero
      have h1 : MvPolynomial.C (algebraMap R K s) * h = 0 := by
        rw [← hmap_h', hzero, map_zero]
      have h2 : h = 0 := (mul_eq_zero.mp h1).resolve_left hCs_ne
      exact hh_ne h2
    have hh'_deg : MvPolynomial.degreeOf (Fin.last d) h' ≤ ∏ j : Fin d, kk j := by
      rw [MvPolynomial.degreeOf_le_iff]
      intro m hm
      have hm_map : m ∈ (MvPolynomial.map φ h').support := by
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
        intro hzero
        have hzero' : φ (MvPolynomial.coeff m h') = φ 0 := by rw [hzero, map_zero]
        exact (MvPolynomial.mem_support_iff.mp hm) (hφinj hzero')
      have hm_Cmul : m ∈ (MvPolynomial.C (algebraMap R K s) * h).support := by
        rw [← hmap_h']
        exact hm_map
      have hm_h : m ∈ h.support := by
        rw [MvPolynomial.mem_support_iff] at hm_Cmul ⊢
        rw [MvPolynomial.coeff_C_mul] at hm_Cmul
        intro hcoeff
        exact hm_Cmul (by rw [hcoeff, mul_zero])
      exact (MvPolynomial.degreeOf_le_iff.mp hh_deg) m hm_h
    -- transfer the eliminant identity back to R
    let A : Fin (d + 1) → MvPolynomial (Fin d) R := Fin.snoc fR πR
    have hsnoc_map : Fin.snoc F πK =
        (fun i : Fin (d + 1) => MvPolynomial.map φ (A i)) := by
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp [F, πK, A, Fin.snoc_last]
      · intro j
        simp [F, A, Fin.snoc_castSucc]
    have hmap_aeval_eq : MvPolynomial.map φ
        (MvPolynomial.aeval A h') =
        MvPolynomial.aeval (Fin.snoc F πK) (MvPolynomial.map φ h') := by
      rw [hsnoc_map]
      exact vk_map_aeval φ A h'
    have haeval' : MvPolynomial.aeval A h' = 0 := by
      apply hmapinj_d
      rw [hmap_aeval_eq, hmap_h']
      rw [map_mul, hh_eval, mul_zero, map_zero]
    -- reindex the last variable to 0 for finSuccEquiv
    let e : Fin (d + 1) ≃ Fin (d + 1) :=
      finSuccEquivLast.trans (finSuccEquiv d).symm
    have he_last : e (Fin.last d) = 0 := by
      change (finSuccEquiv d).symm (finSuccEquivLast (Fin.last d)) = 0
      rw [finSuccEquivLast_last, ← finSuccEquiv_zero (n := d)]
      exact Equiv.symm_apply_apply (finSuccEquiv d) 0
    have he_castSucc : ∀ j : Fin d, e j.castSucc = j.succ := by
      intro j
      change (finSuccEquiv d).symm (finSuccEquivLast j.castSucc) = j.succ
      rw [finSuccEquivLast_castSucc, ← finSuccEquiv_succ (n := d) (m := j)]
      exact Equiv.symm_apply_apply (finSuccEquiv d) j.succ
    let h'' : MvPolynomial (Fin (d + 1)) R := MvPolynomial.rename (⇑e) h'
    have hh''_ne : h'' ≠ 0 := by
      intro h0
      have h1 : (MvPolynomial.renameEquiv R e) h' = 0 := by
        simpa [h'', MvPolynomial.renameEquiv_apply] using h0
      have h2 : h' = 0 := by
        have := congrArg (MvPolynomial.renameEquiv R e).symm h1
        simpa using this
      exact hh'_ne h2
    let Qfull : Polynomial (MvPolynomial (Fin d) R) :=
      MvPolynomial.finSuccEquiv R d h''
    have hQ_ne : Qfull ≠ 0 := by
      intro h0
      apply hh''_ne
      have := congrArg (MvPolynomial.finSuccEquiv R d).symm h0
      simpa [Qfull] using this
    have hQ_deg : Qfull.natDegree ≤ ∏ j : Fin d, kk j := by
      have h1 : Qfull.natDegree = MvPolynomial.degreeOf (0 : Fin (d + 1)) h'' := by
        dsimp [Qfull]
        rw [MvPolynomial.natDegree_finSuccEquiv]
      rw [h1]
      have h2 : MvPolynomial.degreeOf (0 : Fin (d + 1)) h'' =
          MvPolynomial.degreeOf (e.symm 0) h' := by
        dsimp [h'']
        exact vk_degreeOf_rename_equiv e 0 h'
      rw [h2]
      have hsymm0 : e.symm 0 = Fin.last d := by
        rw [← he_last, e.symm_apply_apply]
      rw [hsymm0]
      exact hh'_deg
    -- leading nonzero coefficient in z
    have hsupp_ne : Qfull.support.Nonempty := Polynomial.support_nonempty.mpr hQ_ne
    let l0 : ℕ := Classical.choose hsupp_ne
    have hl0_mem : l0 ∈ Qfull.support := Classical.choose_spec hsupp_ne
    let c0 : MvPolynomial (Fin d) R := Qfull.coeff l0
    have hc0_ne : c0 ≠ 0 := (Polynomial.mem_support_iff).mp hl0_mem
    -- separation threshold M
    let tα : S → R := fun a => MvPolynomial.eval (α a) πR
    have hex_coeff : ∀ a a' : S, a ≠ a' → ∃ n : ℕ,
        PowerSeries.coeff Fp n (tα a - tα a') ≠ 0 := by
      intro a a' hne
      by_contra h
      push_neg at h
      apply htα_ne a a' hne
      apply PowerSeries.ext
      intro n
      have hsub := h n
      have hsub' : PowerSeries.coeff Fp n (tα a) -
          PowerSeries.coeff Fp n (tα a') = 0 := by
        simpa using hsub
      exact sub_eq_zero.mp hsub'
    let sepIdx : S × S → ℕ := fun q =>
      if h : q.1 ≠ q.2 then Classical.choose (hex_coeff q.1 q.2 h) else 0
    have hsepIdx : ∀ a a' : S, (h : a ≠ a') →
        PowerSeries.coeff Fp (sepIdx (a, a')) (tα a - tα a') ≠ 0 := by
      intro a a' h
      dsimp [sepIdx]
      rw [dif_pos h]
      exact Classical.choose_spec (hex_coeff a a' h)
    let M : ℕ := 1 + (Finset.univ : Finset (S × S)).sup sepIdx
    have hM_pos : 1 ≤ M := by dsimp [M]; omega
    have hM_gt : ∀ a a' : S, a ≠ a' → sepIdx (a, a') < M := by
      intro a a' _
      have hle : sepIdx (a, a') ≤ (Finset.univ : Finset (S × S)).sup sepIdx :=
        Finset.le_sup (f := sepIdx) (Finset.mem_univ (a, a'))
      dsimp [M]; omega
    -- choose ε so that the coefficient c0 does not vanish after scaling
    let xpow : R := (PowerSeries.X : R) ^ M
    have hxpow_ne : xpow ≠ 0 := by
      dsimp [xpow]
      have hX : (PowerSeries.X : R) ≠ 0 := PowerSeries.X_ne_zero
      exact pow_ne_zero M hX
    have hT_inj := vk_scaling_injective (R := R) (K := K) hφinj xpow hxpow_ne (d := d)
    let Tfun : MvPolynomial (Fin d) R → MvPolynomial (Fin d) R :=
      fun q => MvPolynomial.aeval (fun i : Fin d => MvPolynomial.C xpow * MvPolynomial.X i) q
    have hTc0_ne : Tfun c0 ≠ 0 := by
      intro h0
      apply hc0_ne
      apply hT_inj
      simpa [Tfun] using h0
    obtain ⟨ε, hε⟩ := vk_exists_eval_ne_zero hTc0_ne
    have hε' : MvPolynomial.eval (fun i : Fin d => xpow * ε i) c0 ≠ 0 := by
      have h2 : (fun i : Fin d => MvPolynomial.eval ε (MvPolynomial.C xpow * MvPolynomial.X i)) =
          (fun i : Fin d => xpow * ε i) := by
        funext i
        rw [MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      have h := vk_eval_aeval (A := fun i : Fin d => MvPolynomial.C xpow * MvPolynomial.X i)
        (β := ε) (p := c0)
      rw [show MvPolynomial.eval ε (Tfun c0) =
          MvPolynomial.eval ε (MvPolynomial.aeval
            (fun i : Fin d => MvPolynomial.C xpow * MvPolynomial.X i) c0) from rfl] at hε
      rw [h2] at h
      rw [← h]
      exact hε
    let δ : Fin d → R := fun i => xpow * ε i
    have hδ_c0 : MvPolynomial.eval δ c0 ≠ 0 := hε'
    have hδ_const : ∀ j : Fin d, PowerSeries.constantCoeff Fp (δ j) = 0 := by
      intro j
      have hX0 : PowerSeries.constantCoeff Fp (xpow) = 0 := by
        dsimp [xpow]
        rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_X_pow]
        simp [show (0 : ℕ) ≠ M by omega]
      dsimp [δ]
      rw [map_mul, hX0, zero_mul]
    have hδ_coeff_zero : ∀ i n, n < M → PowerSeries.coeff Fp n (δ i) = 0 := by
      intro i n hn
      dsimp [δ, xpow]
      exact vk_coeff_X_pow_mul_eq_zero hn (ε i)
    have hδ_rhs : ∀ a : S, ∀ j : Fin d,
        PowerSeries.constantCoeff Fp (δ j) = MvPolynomial.eval a.1 (f j) := by
      intro a j
      rw [hδ_const j, a.2.1 j]
    -- lifts of the solutions with right-hand side δ
    have hβexists : ∀ a : S, ∃ β : Fin d → R,
        (∀ i, PowerSeries.constantCoeff Fp (β i) = a.1 i) ∧
        (∀ j, MvPolynomial.eval₂ (PowerSeries.C Fp) β (f j) = δ j) := by
      intro a
      have hjac : IsUnit (Matrix.det (Matrix.of fun i j : Fin d =>
          MvPolynomial.eval a.1 (MvPolynomial.pderiv i (f j)))) :=
        isUnit_iff_ne_zero.mpr a.2.2
      exact (vk_formal_ift).1 Fp d f a.1 hjac δ (hδ_rhs a)
    let β : S → Fin d → R := fun a => Classical.choose (hβexists a)
    have hβ_const : ∀ a i, PowerSeries.constantCoeff Fp (β a i) = a.1 i :=
      fun a i => (Classical.choose_spec (hβexists a)).1 i
    have hβ_eval : ∀ a j, MvPolynomial.eval₂ (PowerSeries.C Fp) (β a) (f j) = δ j :=
      fun a j => (Classical.choose_spec (hβexists a)).2 j
    have hβ_agree : ∀ a : S, ∀ i n, n < M →
        PowerSeries.coeff Fp n (β a i) = PowerSeries.coeff Fp n (α a i) := by
      intro a i n hn
      have hjac : IsUnit (Matrix.det (Matrix.of fun i j : Fin d =>
          MvPolynomial.eval a.1 (MvPolynomial.pderiv i (f j)))) :=
        isUnit_iff_ne_zero.mpr a.2.2
      exact (vk_formal_ift).2 Fp d f a.1 hjac M δ (fun _ : Fin d => (0 : R))
        (fun j n' hn' => by rw [hδ_coeff_zero j n' hn']; simp)
        (β a) (α a) (hβ_const a) (hα_const a) (hβ_eval a) (hα_eval a) i n hn
    have hβπ_agree : ∀ a : S, ∀ n, n < M →
        PowerSeries.coeff Fp n (MvPolynomial.eval (β a) πR) =
          PowerSeries.coeff Fp n (MvPolynomial.eval (α a) πR) := by
      intro a n hn
      have hsub : MvPolynomial.eval (β a) πR - MvPolynomial.eval (α a) πR =
          ∑ i : Fin d, ξ ^ (i : ℕ) * (β a i - α a i) := by
        rw [eval_pi (β a), eval_pi (α a), ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      have hcoeff_sub : PowerSeries.coeff Fp n
          (MvPolynomial.eval (β a) πR - MvPolynomial.eval (α a) πR) = 0 := by
        rw [hsub]
        simp only [map_sum]
        apply Finset.sum_eq_zero
        intro i _
        rw [PowerSeries.coeff_mul]
        apply Finset.sum_eq_zero
        intro q hq
        have hqsum : q.1 + q.2 = n := Finset.mem_antidiagonal.mp hq
        have hq2 : q.2 < M := by omega
        have hdiff : PowerSeries.coeff Fp q.2 (β a i - α a i) = 0 := by
          simp only [map_sub, hβ_agree a i q.2 hq2, sub_self]
        rw [hdiff, mul_zero]
      have hcoeff_sub' : PowerSeries.coeff Fp n (MvPolynomial.eval (β a) πR) -
          PowerSeries.coeff Fp n (MvPolynomial.eval (α a) πR) = 0 := by
        simpa using hcoeff_sub
      exact sub_eq_zero.mp hcoeff_sub'
    -- distinctness of the new values
    have htβ_ne : ∀ a a' : S, a ≠ a' →
        MvPolynomial.eval (β a) πR ≠ MvPolynomial.eval (β a') πR := by
      intro a a' hne heq
      let v := sepIdx (a, a')
      have hvM : v < M := hM_gt a a' hne
      have hαdiff : PowerSeries.coeff Fp v
          (MvPolynomial.eval (α a) πR - MvPolynomial.eval (α a') πR) ≠ 0 := by
        have h := hsepIdx a a' hne
        simpa [tα] using h
      have hβa := hβπ_agree a v hvM
      have hβa' := hβπ_agree a' v hvM
      have heqcoeff : PowerSeries.coeff Fp v (MvPolynomial.eval (β a) πR) =
          PowerSeries.coeff Fp v (MvPolynomial.eval (β a') πR) := by rw [heq]
      apply hαdiff
      have hzero : PowerSeries.coeff Fp v (MvPolynomial.eval (α a) πR) -
          PowerSeries.coeff Fp v (MvPolynomial.eval (α a') πR) = 0 := by
        rw [← hβa, ← hβa', heqcoeff, sub_self]
      simpa using hzero
    -- final univariate polynomial in z
    let E : Polynomial R :=
      Polynomial.map (MvPolynomial.eval δ) Qfull
    have hE_coeff : E.coeff l0 ≠ 0 := by
      dsimp [E]
      rw [Polynomial.coeff_map]
      exact hδ_c0
    have hE_ne : E ≠ 0 := by
      intro h0
      rw [h0, Polynomial.coeff_zero] at hE_coeff
      exact hE_coeff rfl
    have hE_deg : E.natDegree ≤ ∏ j : Fin d, kk j := by
      dsimp [E]
      exact (Polynomial.natDegree_map_le (f := MvPolynomial.eval δ)
        (p := Qfull)).trans hQ_deg
    have hE_root : ∀ a : S, E.eval (MvPolynomial.eval (β a) πR) = 0 := by
      intro a
      let t : R := MvPolynomial.eval (β a) πR
      have hcomp : (Fin.cons t δ) ∘ (⇑e) = Fin.snoc δ t := by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp [t, he_last, Fin.cons_zero, Fin.snoc_last]
        · intro j
          simp [he_castSucc, Fin.cons_succ, Fin.snoc_castSucc]
      have hA : (fun i : Fin (d + 1) =>
          MvPolynomial.eval (β a) (A i)) = Fin.snoc δ t := by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp [t, A, Fin.snoc_last]
        · intro j
          simp only [A, Fin.snoc_castSucc]
          rw [show fR j = MvPolynomial.map (PowerSeries.C Fp) (f j) from rfl,
            MvPolynomial.eval_map]
          exact hβ_eval a j
      have heval_zero : MvPolynomial.eval (Fin.snoc δ t) h' = 0 := by
        rw [← hA, ← vk_eval_aeval A (β a) h', haeval']
        rfl
      have h1 : MvPolynomial.eval (Fin.cons t δ) h'' =
          MvPolynomial.eval (Fin.snoc δ t) h' := by
        dsimp [h'']
        rw [MvPolynomial.eval_rename, hcomp]
      have h2 : MvPolynomial.eval (Fin.cons t δ) h'' = E.eval t := by
        dsimp [E, Qfull]
        rw [vk_eval_finSuccEquiv δ t h'']
      rw [← h2, h1, heval_zero]
    -- root bound
    have htinj : Function.Injective (fun a : S => MvPolynomial.eval (β a) πR) := by
      intro a a' h
      by_contra hne
      exact htβ_ne a a' hne h
    have hsubset : (Finset.univ.image (fun a : S => MvPolynomial.eval (β a) πR)) ⊆
        E.roots.toFinset := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨a, _, rfl⟩ := hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hE_ne]
      exact hE_root a
    have hcard1 : Fintype.card S ≤ E.roots.toFinset.card := by
      have hcardimg : (Finset.univ.image (fun a : S => MvPolynomial.eval (β a) πR)).card =
          Fintype.card S := by
        rw [Finset.card_image_of_injective _ htinj, Finset.card_univ]
      rw [← hcardimg]
      exact Finset.card_le_card hsubset
    have hcard2 : E.roots.toFinset.card ≤ E.roots.card := Multiset.toFinset_card_le _
    have hcard3 : E.roots.card ≤ E.natDegree := Polynomial.card_roots' E
    exact le_trans hcard1 (le_trans hcard2 (le_trans hcard3 hE_deg))

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

end
