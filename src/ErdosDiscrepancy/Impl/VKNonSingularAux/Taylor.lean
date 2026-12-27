import Mathlib

/-!
# First-order Taylor expansion for multivariate polynomials

This file provides `VKTaylorStatement` and its proof `vk_taylor`.

Statement source: `docs/shared/notes/M02D6C2A1CBC_WOOLEY-plan.md`, "Exact statement
pins" (`VKTaylorStatement`), item 1 of the elementary route to Ford's Lemma 2.4
(Wooley's lemma), following Matoušek, *Polynomials* (Mathematics++ lecture notes),
§9.2 / Theorem 9.2 (see also Chen–Kayal–Wigderson, §5).

For a commutative ring `S`, a polynomial `f ∈ S[X₁,…,X_d]`, points `y, h : Fin d → S`
and `t : S` there is `r : S` with
`f(y + t • h) = f(y) + t * ∑ i, h i * (∂_i f)(y) + t ^ 2 * r`.

Proof: induction on `f` via `MvPolynomial.induction_on` (cases `C`, `+`, `* X i`).
The additive case adds the two remainders.  For a product, `eval (y + t h) (f * g)`
multiplies the two first-order expansions; the terms of order `≥ 3` in `t` are
absorbed into `t ^ 2 * r`, and the linear coefficient matches because
`∂_i (f * g) = ∂_i f * g + f * ∂_i g` (`MvPolynomial.pderiv_mul`).
No field structure or invertibility of `2` is used: everything works over an
arbitrary commutative ring.
-/

noncomputable section

open scoped BigOperators Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-- First-order Taylor expansion for `MvPolynomial` over an arbitrary commutative
ring: expanding `f` around `y` in the direction `h` with parameter `t` leaves a
remainder divisible by `t ^ 2`. -/
def VKTaylorStatement : Prop :=
  ∀ (S : Type) [CommRing S] (d : ℕ) (f : MvPolynomial (Fin d) S)
    (y h : Fin d → S) (t : S),
    ∃ r : S,
      MvPolynomial.eval (fun i => y i + t * h i) f =
        MvPolynomial.eval y f +
          t * (∑ i : Fin d, h i * MvPolynomial.eval y (MvPolynomial.pderiv i f)) +
          t ^ 2 * r

/-- A single polynomial satisfies the first-order Taylor expansion property. -/
private def VKTaylorAt {S : Type} [CommRing S] {d : ℕ} (f : MvPolynomial (Fin d) S) : Prop :=
  ∀ (y h : Fin d → S) (t : S),
    ∃ r : S,
      MvPolynomial.eval (fun i => y i + t * h i) f =
        MvPolynomial.eval y f +
          t * (∑ i : Fin d, h i * MvPolynomial.eval y (MvPolynomial.pderiv i f)) +
          t ^ 2 * r

private lemma vkTaylorAt_C {S : Type} [CommRing S] {d : ℕ} (a : S) :
    VKTaylorAt (MvPolynomial.C a : MvPolynomial (Fin d) S) := by
  intro y h t
  refine ⟨0, ?_⟩
  simp [MvPolynomial.pderiv_C]

private lemma vkTaylorAt_X {S : Type} [CommRing S] {d : ℕ} (n : Fin d) :
    VKTaylorAt (MvPolynomial.X n : MvPolynomial (Fin d) S) := by
  intro y h t
  refine ⟨0, ?_⟩
  have hsum : ∑ i : Fin d, h i * MvPolynomial.eval y (MvPolynomial.pderiv i (MvPolynomial.X n))
      = h n := by
    rw [Finset.sum_eq_single n]
    · simp [MvPolynomial.pderiv_X_self]
    · intro i _ hi
      simp [MvPolynomial.pderiv_X_of_ne (Ne.symm hi)]
    · intro hn
      exact absurd (Finset.mem_univ n) hn
  rw [hsum]
  simp [MvPolynomial.eval_X]

private lemma vkTaylorAt_add {S : Type} [CommRing S] {d : ℕ}
    {f g : MvPolynomial (Fin d) S} (hf : VKTaylorAt f) (hg : VKTaylorAt g) :
    VKTaylorAt (f + g) := by
  intro y h t
  obtain ⟨rf, hrf⟩ := hf y h t
  obtain ⟨rg, hrg⟩ := hg y h t
  refine ⟨rf + rg, ?_⟩
  have hsum : ∑ i : Fin d, h i * MvPolynomial.eval y (MvPolynomial.pderiv i (f + g))
      = (∑ i : Fin d, h i * MvPolynomial.eval y (MvPolynomial.pderiv i f))
        + ∑ i : Fin d, h i * MvPolynomial.eval y (MvPolynomial.pderiv i g) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by
      rw [Derivation.map_add, MvPolynomial.eval_add]
      ring)
  rw [MvPolynomial.eval_add, hrf, hrg, MvPolynomial.eval_add, hsum]
  ring

private lemma vkTaylorAt_mul {S : Type} [CommRing S] {d : ℕ}
    {f g : MvPolynomial (Fin d) S} (hf : VKTaylorAt f) (hg : VKTaylorAt g) :
    VKTaylorAt (f * g) := by
  intro y h t
  obtain ⟨rf, hrf⟩ := hf y h t
  obtain ⟨rg, hrg⟩ := hg y h t
  have hstep : ∀ i : Fin d, h i * MvPolynomial.eval y (MvPolynomial.pderiv i (f * g))
      = h i * MvPolynomial.eval y (MvPolynomial.pderiv i f) * MvPolynomial.eval y g
        + MvPolynomial.eval y f * (h i * MvPolynomial.eval y (MvPolynomial.pderiv i g)) := by
    intro i
    rw [MvPolynomial.pderiv_mul, MvPolynomial.eval_add, MvPolynomial.eval_mul,
      MvPolynomial.eval_mul]
    ring
  have hsum : ∑ i : Fin d, h i * MvPolynomial.eval y (MvPolynomial.pderiv i (f * g))
      = (∑ i : Fin d, h i * MvPolynomial.eval y (MvPolynomial.pderiv i f)) *
          MvPolynomial.eval y g
        + MvPolynomial.eval y f *
          ∑ i : Fin d, h i * MvPolynomial.eval y (MvPolynomial.pderiv i g) := by
    rw [Finset.sum_congr rfl (fun i _ => hstep i), Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum]
  refine ⟨rf * MvPolynomial.eval y g + rg * MvPolynomial.eval y f
      + (∑ i : Fin d, h i * MvPolynomial.eval y (MvPolynomial.pderiv i f)) *
          (∑ i : Fin d, h i * MvPolynomial.eval y (MvPolynomial.pderiv i g))
      + t * (rf * (∑ i : Fin d, h i * MvPolynomial.eval y (MvPolynomial.pderiv i g))
          + rg * (∑ i : Fin d, h i * MvPolynomial.eval y (MvPolynomial.pderiv i f)))
      + t ^ 2 * (rf * rg), ?_⟩
  rw [MvPolynomial.eval_mul, hrf, hrg, MvPolynomial.eval_mul, hsum]
  ring

theorem vk_taylor : VKTaylorStatement := by
  intro S _ d f
  change VKTaylorAt f
  induction f using MvPolynomial.induction_on with
  | h_C a => exact vkTaylorAt_C a
  | h_add p q hp hq => exact vkTaylorAt_add hp hq
  | h_X p n hp => exact vkTaylorAt_mul hp (vkTaylorAt_X n)

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

end
