import ErdosDiscrepancy.Impl.VKNonSingularAux.Eliminant
import ErdosDiscrepancy.Impl.VKNonSingularAux.FormalIFT
import ErdosDiscrepancy.Impl.VKNonSingularAux.HenselBridge
import ErdosDiscrepancy.Impl.VKNonSingularAux.ModPCount

/-!
# Sink assembly: proof of `VKNonSingularStatement`

This file assembles the proof of `vk_non_singular : VKNonSingularStatement`
(Ford, arXiv:1910.08209, Lemma 2.4; T. D. Wooley, *A note on simultaneous
congruences*, J. Number Theory 58 (1996) 288--297), following
`docs/shared/notes/M02D6C2A1CBC_WOOLEY-plan.md`, item 6.

Given `d ≥ 1`, `f_j ∈ ℤ[x_1,…,x_d]`, `deg f_j ≤ kk_j`, `p` prime and `s ≥ 1`:

* If some `kk j = 0`, then `f j` is a constant polynomial, so every partial
  derivative of `f j` vanishes, the Jacobian matrix has a zero column and its
  determinant is identically zero.  Hence the non-singular count is `0` while
  `∏ kk j = 0`.
* Otherwise all `kk j ≥ 1`; the Hensel bridge `vk_non_singular_mod_prime`
  identifies the mod-`p^s` count with the `ZMod p` count of the mapped
  polynomials `fP j = map (Int.castRingHom (ZMod p)) (f j)`, whose total
  degrees are still bounded by `kk j`, and `vk_mod_p_count` gives the bound.
-/

noncomputable section

open scoped BigOperators Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-- Mapping coefficients along a ring homomorphism does not increase the total
degree of a multivariate polynomial. -/
private lemma vk_map_totalDegree_le {R S : Type*} [CommSemiring R] [CommSemiring S]
    {σ : Type*} (φ : R →+* S) (p : MvPolynomial σ R) :
    (MvPolynomial.map φ p).totalDegree ≤ p.totalDegree := by
  rw [MvPolynomial.totalDegree_eq, MvPolynomial.totalDegree_eq]
  refine Finset.sup_le fun m hm => ?_
  exact Finset.le_sup (f := fun m : σ →₀ ℕ => (Finsupp.toMultiset m).card)
    (MvPolynomial.support_map_subset φ p hm)

/-- Ford's Lemma 2.4 (Wooley's non-singular count): the number of non-singular
common zeros of `f_1, …, f_d` modulo `p ^ s` is at most `∏ j, kk j` when
`deg f_j ≤ kk j`. -/
theorem vk_non_singular : VKNonSingularStatement := by
  intro d f kk p s hd hprime hs hf
  classical
  by_cases hzero : ∃ j : Fin d, kk j = 0
  · obtain ⟨j0, hj0⟩ := hzero
    -- The right-hand side vanishes.
    have hprod : (∏ j : Fin d, kk j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j0) hj0
    rw [hprod]
    -- `f j0` is a constant, so the Jacobian determinant vanishes identically.
    have hdeg0 : (f j0).totalDegree = 0 :=
      le_antisymm (hj0 ▸ hf j0) (Nat.zero_le _)
    have hfj_eq : f j0 = MvPolynomial.C ((f j0).coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0
    have hJac0 : ∀ x : Fin d → ℤ, VKJac d f x = 0 := by
      intro x
      unfold VKJac
      refine Matrix.det_eq_zero_of_column_eq_zero j0 fun i => ?_
      rw [hfj_eq, MvPolynomial.pderiv_C]
      exact map_zero _
    -- Hence there are no non-singular solutions.
    have hempty : IsEmpty { x : Fin d → Fin (p ^ s) //
        (∀ j : Fin d,
          (MvPolynomial.eval (fun i => ((x i : ℕ) + 1 : ℤ)) (f j)) %
            ((p ^ s : ℕ) : ℤ) = 0) ∧
        ¬ (p : ℤ) ∣ VKJac d f (fun i => ((x i : ℕ) + 1 : ℤ)) } := by
      refine ⟨fun x => x.2.2 ?_⟩
      rw [hJac0 (fun i => ((x.1 i : ℕ) + 1 : ℤ))]
      exact dvd_zero _
    have hcard : VKNonSingularCount d f p s = 0 := by
      rw [VKNonSingularCount]
      exact Fintype.card_eq_zero_iff.mpr hempty
    rw [hcard]
  · -- All `kk j ≥ 1`.
    push_neg at hzero
    have hkk : ∀ j : Fin d, 1 ≤ kk j := fun j => by
      have hj := hzero j
      omega
    haveI : Fact p.Prime := ⟨hprime⟩
    -- Hensel bridge: the mod `p ^ s` count equals the mod `p` count.
    rw [vk_non_singular_mod_prime d f p s hd hs]
    -- Apply the mod-`p` bound to the mapped polynomials.
    let fP : Fin d → MvPolynomial (Fin d) (ZMod p) :=
      fun j => MvPolynomial.map (Int.castRingHom (ZMod p)) (f j)
    have hfP : ∀ j : Fin d, (fP j).totalDegree ≤ kk j := fun j =>
      (vk_map_totalDegree_le (Int.castRingHom (ZMod p)) (f j)).trans (hf j)
    simpa [VKNonSingularZModCount, fP] using vk_mod_p_count p d fP kk hd hkk hfP

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

end
