import Mathlib

/-!
# Wooley's Lemma 1 (non-vanishing of a non-trivial polynomial on a sublattice)

Reference: T. D. Wooley, *A note on simultaneous congruences*, J. Number Theory 58
(1996), 288–297, Lemma 1: if `F ∈ ℤ[y_1, …, y_t]` is non-trivial and `n ≠ 0`, then there
is `a ∈ ℤ^t` with `F(n a) ≠ 0`.  Wooley uses it to deform the generic eliminant in
Lemma 2 of that paper (see `docs/shared/notes/M02D6C2A1CBC-counting-tools-split-plan.md`
and `docs/shared/papers/Wooley1996-SimultaneousCongruences.pdf`).

Proof formalized here: if a polynomial over `ℤ` vanishes on the grid `(n ℤ)^t`, then it
is zero.  Induction on `t` with `MvPolynomial.finSuccEquiv`: for each `t`-tuple `a'`
the univariate polynomial `(finSuccEquiv F).map (eval (n·a'))` vanishes on the infinite
set `n ℤ`, hence is zero (Mathlib `Polynomial.eq_zero_of_infinite_isRoot`), so every
coefficient of `finSuccEquiv F` vanishes on `(n ℤ)^t` and the induction hypothesis
applies.
-/

noncomputable section

open scoped BigOperators Classical

namespace WooleyLemma1

private lemma vanishes_on_grid_eq_zero :
    ∀ (t : ℕ) {n : ℤ}, n ≠ 0 → ∀ F : MvPolynomial (Fin t) ℤ,
      (∀ a : Fin t → ℤ, MvPolynomial.eval (fun i => n * a i) F = 0) → F = 0 := by
  intro t
  induction t with
  | zero =>
    intro n hn F hF
    have h := hF (fun i => Fin.elim0 i)
    have hval : MvPolynomial.eval (fun i : Fin 0 => n * Fin.elim0 i) F = F.coeff 0 := by
      rw [MvPolynomial.eval_eq]
      have hprod : ∀ d : Fin 0 →₀ ℕ,
          (∏ i ∈ d.support, (fun i : Fin 0 => n * Fin.elim0 i) i ^ d i) = 1 := by
        intro d
        apply Finset.prod_eq_one
        intro i _
        exact Fin.elim0 i
      simp only [hprod, mul_one]
      rw [Finset.sum_eq_single (0 : Fin 0 →₀ ℕ)]
      · intro b _ hb
        exact absurd (by ext i; exact Fin.elim0 i : b = 0) hb
      · intro h
        by_contra hc
        exact h (MvPolynomial.mem_support_iff.mpr hc)
    rw [hval] at h
    have h0 : MvPolynomial.isEmptyRingEquiv ℤ (Fin 0) F = 0 := by
      rw [MvPolynomial.isEmptyRingEquiv_eq_coeff_zero]
      exact h
    exact (MvPolynomial.isEmptyRingEquiv ℤ (Fin 0)).injective (by simpa using h0)
  | succ t ih =>
    intro n hn F hF
    set G : Polynomial (MvPolynomial (Fin t) ℤ) := MvPolynomial.finSuccEquiv ℤ t F with hG
    have hcoeff : ∀ i : ℕ, G.coeff i = 0 := by
      intro i
      apply ih hn
      intro a'
      set φ : MvPolynomial (Fin t) ℤ →+* ℤ := MvPolynomial.eval (fun j => n * a' j) with hφ
      have hq : ∀ c : ℤ, (G.map φ).eval (n * c) = 0 := by
        intro c
        have h1 : (G.map φ).eval (n * c) = Polynomial.eval₂ φ (n * c) G :=
          Polynomial.eval_map _ _
        rw [h1]
        have h2 : n * c = φ (MvPolynomial.C (n * c)) := by
          simp [hφ]
        rw [h2, Polynomial.eval₂_at_apply]
        have hev := MvPolynomial.eval_polynomial_eval_finSuccEquiv
          (x := fun j => n * a' j) F (MvPolynomial.C (n * c))
        rw [← hG] at hev
        have h3 : MvPolynomial.eval (fun j => n * a' j)
              (Polynomial.eval (MvPolynomial.C (n * c)) G)
            = MvPolynomial.eval (Fin.cases (n * c) (fun j => n * a' j)) F := by
          simpa using hev
        have h4 : MvPolynomial.eval (Fin.cases (n * c) (fun j => n * a' j)) F
            = MvPolynomial.eval (fun i => n * (Fin.cases c a' i)) F := by
          have hfun : (fun i => Fin.cases (n * c) (fun j => n * a' j) i)
              = (fun i => n * Fin.cases c a' i) := by
            funext i
            cases i using Fin.cases with
            | zero => simp
            | succ j => simp
          rw [hfun]
        rw [h4] at h3
        rw [h3, hF (Fin.cases c a')]
      have hinf : Set.Infinite {x : ℤ | (G.map φ).IsRoot x} := by
        apply Set.Infinite.mono (s := (fun c : ℤ => n * c) '' Set.univ)
        · rintro x ⟨c, -, rfl⟩
          exact hq c
        · exact Set.Infinite.image (f := fun c : ℤ => n * c) (s := Set.univ)
            (fun a _ b _ h => mul_left_cancel₀ hn h) Set.infinite_univ
      have hzero : G.map φ = 0 := Polynomial.eq_zero_of_infinite_isRoot _ hinf
      have hc : (G.map φ).coeff i = 0 := by rw [hzero]; simp
      rw [Polynomial.coeff_map] at hc
      exact hc
    have hG0 : G = 0 := by
      apply Polynomial.ext
      intro i
      exact hcoeff i
    have : MvPolynomial.finSuccEquiv ℤ t F = 0 := hG0
    exact (MvPolynomial.finSuccEquiv ℤ t).injective (by simpa using this)

/-- Wooley's Lemma 1 (p. 2 of Wooley 1996): a non-trivial `F ∈ ℤ[y_1,…,y_t]` does not
vanish on the whole sublattice `(n ℤ)^t` for `n ≠ 0`. -/
theorem wooley_lemma1 {t : ℕ} (F : MvPolynomial (Fin t) ℤ) (hF : F ≠ 0) {n : ℤ} (hn : n ≠ 0) :
    ∃ a : Fin t → ℤ, MvPolynomial.eval (fun i => n * a i) F ≠ 0 := by
  by_contra h
  push_neg at h
  exact hF (vanishes_on_grid_eq_zero t hn F h)

end WooleyLemma1
