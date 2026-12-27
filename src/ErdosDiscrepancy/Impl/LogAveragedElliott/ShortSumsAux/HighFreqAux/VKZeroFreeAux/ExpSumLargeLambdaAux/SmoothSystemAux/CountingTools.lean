import Mathlib
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.CountingToolsAux.ZRD
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.CountingToolsAux.TopCount
import ErdosDiscrepancy.Impl.VKNonSingularAux.HenselBridge
import ErdosDiscrepancy.Impl.VKNonSingularAux.ModPCount

/-!
# Counting tools: Ford Proposition ZRD, Ford Lemma 2.4 (Wooley) and the bound
`J_{t,k,h}(B) ≤ k ^ t * |B| ^ t`

This file is the single sink of the counting-tools decomposition of card
`M02D6C2A1CBC`.  It collects the three independent statements of
`docs/shared/notes/M02D6C2A1CBC-counting-tools-split-plan.md` §2:

* `VKZRDStatement` (`CountingToolsAux/ZRD.lean`, Ford Proposition ZRD, p. 12);
* `VKNonSingularStatement` (Wooley's lemma = Ford Lemma 2.4, p. 11), assembled here
  from the components in `VKNonSingularAux/`: `Taylor` (first-order Taylor),
  `Eliminant` (Matoušek Lemma 9.3), `FormalIFT` (formal implicit function theorem
  over power series), `HenselBridge` (mod `p ^ s` ↔ mod `p` bridge) and
  `ModPCount` (mod `p` count via eliminant + perturbation);
* `VKIncompleteCountTopStatement` (`CountingToolsAux/TopCount.lean`,
  `J_{t,k,h}(B) ≤ k ^ t * |B| ^ t`, Ford Lemma 4.1 proof, p. 34).

Their conjunction is `VKCountingToolsStatement`.
-/

noncomputable section

open scoped BigOperators Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-- `MvPolynomial.map` does not increase the total degree. -/
private lemma vkCountingTools_totalDegree_map_le {R S : Type*} [CommSemiring R] [CommSemiring S]
    {σ : Type*} (f : R →+* S) (p : MvPolynomial σ R) :
    (MvPolynomial.map f p).totalDegree ≤ p.totalDegree := by
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le (fun m hm => ?_)
  exact MvPolynomial.le_totalDegree (MvPolynomial.support_map_subset f p hm)

/-- Assembly of Ford's Lemma 2.4 (Wooley's non-singular count bound) from the
mod-`p` count and the mod-`p ^ s` ↔ mod-`p` Hensel bridge. -/
theorem vk_non_singular_assembled : VKNonSingularStatement := by
  intro d f kk p s hd hp hs hdeg
  classical
  by_cases hzero : ∃ j : Fin d, kk j = 0
  · -- Some `kk j` vanishes: the product is zero and there is no non-singular zero.
    obtain ⟨j0, hj0⟩ := hzero
    have hprod : (∏ j : Fin d, kk j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j0) hj0
    have hcard0 : VKNonSingularCount d f p s = 0 := by
      show Fintype.card { x : Fin d → Fin (p ^ s) //
        (∀ j : Fin d,
          (MvPolynomial.eval (fun i => ((x i : ℕ) + 1 : ℤ)) (f j)) %
            ((p ^ s : ℕ) : ℤ) = 0) ∧
        ¬ (p : ℤ) ∣ VKJac d f (fun i => ((x i : ℕ) + 1 : ℤ)) } = 0
      rw [Fintype.card_eq_zero_iff]
      refine ⟨fun x => ?_⟩
      have hdeg0 : (f j0).totalDegree = 0 := by
        have := hdeg j0
        rw [hj0] at this
        exact Nat.le_zero.mp this
      have hconst : f j0 = MvPolynomial.C (MvPolynomial.coeff 0 (f j0)) :=
        MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0
      have hcol : ∀ i : Fin d,
          MvPolynomial.eval (fun i => ((x.1 i : ℕ) + 1 : ℤ))
            (MvPolynomial.pderiv i (f j0)) = 0 := by
        intro i
        rw [hconst, MvPolynomial.pderiv_C, map_zero]
      have hdet : VKJac d f (fun i => ((x.1 i : ℕ) + 1 : ℤ)) = 0 := by
        unfold VKJac
        exact Matrix.det_eq_zero_of_column_eq_zero j0 hcol
      exact x.2.2 (by rw [hdet]; exact dvd_zero _)
    rw [hcard0, hprod]
  · -- All `kk j` are positive: reduce to the `ZMod p` count and apply the mod-`p` bound.
    push_neg at hzero
    haveI : Fact p.Prime := ⟨hp⟩
    rw [vk_non_singular_mod_prime d f p s hd hs]
    let fP : Fin d → MvPolynomial (Fin d) (ZMod p) :=
      fun j => MvPolynomial.map (Int.castRingHom (ZMod p)) (f j)
    have hkk' : ∀ j : Fin d, 1 ≤ kk j := fun j => Nat.one_le_iff_ne_zero.mpr (hzero j)
    have hdegP : ∀ j : Fin d, (fP j).totalDegree ≤ kk j := by
      intro j
      exact (vkCountingTools_totalDegree_map_le _ _).trans (hdeg j)
    exact vk_mod_p_count p d fP kk hd hkk' hdegP

/-- The counting-tools conjunction of Ford, Proposition ZRD (p. 12), Lemma 2.4 (p. 11,
Wooley) and the bound `J_{t,k,h}(B) ≤ k ^ t * |B| ^ t` of the proof of Lemma 4.1
(p. 34). -/
def VKCountingToolsStatement : Prop :=
  VKZRDStatement ∧ VKNonSingularStatement ∧ VKIncompleteCountTopStatement

theorem vk_counting_tools : VKCountingToolsStatement :=
  ⟨vk_zrd, vk_non_singular_assembled, vk_incomplete_count_top⟩

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

end
