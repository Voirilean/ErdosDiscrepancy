/-!
# Machine-checked counterexample to the original pin of `FIX_M02D6C2A1CAE_S34`

The statement `OldS3ToS4Statement` below is the **verbatim** statement pinned by the
maintenance card `FIX_M02D6C2A1CAE_S34` (i.e. `VKS3ToS4Statement` of
`docs/shared/notes/M02D6C2A1CAE/S3ToS4.lean` *before* the 2026-12-27 correction):
it quantifies over all `q : ℕ` and is therefore **false**, because Ford's Lemma 3.2
(arXiv:1910.08209, p. 14) assumes `q` to be a *positive* integer and the step-3
argument (p. 15) starts from `∑_{i=1}^s (x_i^j - y_i^j) = 0` for `1 ≤ j ≤ d`, which
needs `q^j ≠ 0`.

The counterexample is `k = 2`, `s = 2`, `d = 1`, `P = 1`, `Q = 3`, `T = 1`,
`Ψ = (0, 2X)`, `q = 0`, `p = 3`:

* `VKS3Count 2 2 1 1 3 CEPsi 0 3 = 81` (proved `≥ 81` in `ce_s3_lower`);
* `VKS4Count 2 2 1 1 3 CEPsi 0 3 c = 1` for every `c < 3` (proved `≤ 1` in
  `ce_s4_upper`);
* so the right-hand side is `1! * 3^(2*2-1) * 1 = 27 < 81`.

`ce_counterexample : ¬ OldS3ToS4Statement` is fully machine checked; it depends only
on `propext`, `Classical.choice` and `Quot.sound` (no `sorry`, no extra axiom).
This file is a *document*, not a mainline module: it is not imported anywhere.
-/

import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.VKIntegralAux.Lemma32Aux.Defs

set_option maxHeartbeats 1600000

noncomputable section

open scoped BigOperators
open Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-- `Ψ = (0, 2X)`: a system of type `(1,1)` with `m = 0`. -/
def CEPsi : Fin 2 → Polynomial ℤ := ![0, Polynomial.C 2 * Polynomial.X]

private lemma floor_eq_one {a : ℝ} (h1 : (1 : ℝ) ≤ a) (h2 : a < 2) : (⌊a⌋₊ : ℕ) = 1 := by
  have h0 : 0 ≤ a := le_trans (zero_le_one) h1
  have hn1 : ((1 : ℕ) : ℝ) ≤ a := by simpa using h1
  have hn2 : a < ((2 : ℕ) : ℝ) := by simpa using h2
  refine le_antisymm ?_ ((Nat.le_floor_iff h0).mpr hn1)
  exact Nat.lt_succ_iff.mp ((Nat.floor_lt h0).mpr hn2)

lemma ce_fP : (⌊(1 : ℝ)⌋₊ : ℕ) = 1 := by norm_num
lemma ce_fQ : (⌊(3 : ℝ)⌋₊ : ℕ) = 3 := by norm_num
lemma ce_pos : 0 < (⌊(1 : ℝ)⌋₊ : ℕ) := by rw [ce_fP]; exact Nat.succ_pos 0

/-- The only element of `Fin 2 → Fin ⌊1⌋₊`, i.e. `z = (1,1)`. -/
def CEz : Fin 2 → Fin ⌊(1 : ℝ)⌋₊ := fun _ => ⟨0, ce_pos⟩

/-- The pinned statement of card `FIX_M02D6C2A1CAE_S34` as originally published
(i.e. *without* the hypothesis `1 ≤ q`). -/
def OldS3ToS4Statement : Prop :=
  ∀ (k s d : ℕ) (P Q : ℝ) (T : ℤ) (Ψ : Fin k → Polynomial ℤ) (q p : ℕ),
    d + 1 ≤ s → d < p → p.Prime → 0 ≤ P → 0 ≤ Q →
    VKPolyType k d T Ψ →
    VKS3Count k s d P Q Ψ q p ≤
      Nat.factorial d * p ^ (2 * s - d) *
        ((Finset.range p).sup (fun c => VKS4Count k s d P Q Ψ q p c))

lemma ce_polyType : VKPolyType 2 1 1 CEPsi := by
  refine ⟨0, fun j => ?_⟩
  fin_cases j
  · exact ⟨fun _ => rfl, fun h => absurd h (by decide)⟩
  · refine ⟨fun h => absurd h (by decide), fun _ => ⟨?_, ?_⟩⟩
    · simp [CEPsi]
    · show (Polynomial.C (2 : ℤ) * Polynomial.X).leadingCoeff = (2 : ℤ)
      unfold Polynomial.leadingCoeff
      have hdeg : (Polynomial.C (2 : ℤ) * Polynomial.X).natDegree = 1 := by simp
      rw [hdeg]
      simp

lemma ce_jacFirst (z : Fin 2 → ℤ) : VKJacFirst 2 1 CEPsi z = 2 := by
  simp [VKJacFirst, VKJacDet, CEPsi, Matrix.det_fin_one_of]

/-- `S₃(p) ≥ 81`: take `z = w = (1,1)` and let `x, y` range freely over `[1,3]²`. -/
lemma ce_s3_lower : 81 ≤ VKS3Count 2 2 1 1 3 CEPsi 0 3 := by
  unfold VKS3Count
  have hcard : Fintype.card ((Fin 2 → Fin ⌊(3 : ℝ)⌋₊) × (Fin 2 → Fin ⌊(3 : ℝ)⌋₊)) = 81 := by
    rw [ce_fQ]; decide
  rw [← hcard]
  refine Fintype.card_le_of_injective
    (fun xy : (Fin 2 → Fin ⌊(3 : ℝ)⌋₊) × (Fin 2 → Fin ⌊(3 : ℝ)⌋₊) =>
      ⟨((CEz, CEz), xy), by
        refine ⟨?_, ?_⟩
        · intro j
          fin_cases j <;> simp [VKCountKCond, CEPsi, CEz]
        · intro hdv
          simp only [ce_jacFirst] at hdv
          norm_num at hdv⟩) ?_
  · intro a b hab
    exact congrArg (fun t => t.2) (congrArg Subtype.val hab)

/-- `S₄(c,p) ≤ 1` for every `c < 3`: the whole ambient type has cardinality `1`. -/
lemma ce_s4_upper (c : ℕ) (hc : c < 3) : VKS4Count 2 2 1 1 3 CEPsi 0 3 c ≤ 1 := by
  unfold VKS4Count
  refine le_trans (Fintype.card_subtype_le _) ?_
  have hN : (⌊((3 : ℝ) + ((c : ℕ) : ℝ)) / ((3 : ℕ) : ℝ)⌋₊ : ℕ) = 1 := by
    have hc2 : c = 0 ∨ c = 1 ∨ c = 2 := by omega
    rcases hc2 with rfl | rfl | rfl
    · exact floor_eq_one (by norm_num) (by norm_num)
    · exact floor_eq_one (by norm_num) (by norm_num)
    · exact floor_eq_one (by norm_num) (by norm_num)
  have hcard : Fintype.card
      (((Fin 2 → Fin ⌊(1 : ℝ)⌋₊) × (Fin 2 → Fin ⌊(1 : ℝ)⌋₊)) ×
        ((Fin 2 → Fin ⌊((3 : ℝ) + ((c : ℕ) : ℝ)) / ((3 : ℕ) : ℝ)⌋₊) ×
          (Fin 2 → Fin ⌊((3 : ℝ) + ((c : ℕ) : ℝ)) / ((3 : ℕ) : ℝ)⌋₊))) ≤ 1 := by
    rw [ce_fP, hN]
    decide
  exact hcard

/-- The pinned statement of `FIX_M02D6C2A1CAE_S34` is **false**. -/
theorem ce_counterexample : ¬ OldS3ToS4Statement := by
  intro h
  have h1 := h 2 2 1 1 3 1 CEPsi 0 3 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ce_polyType
  have hsup : ((Finset.range 3).sup (fun c => VKS4Count 2 2 1 1 3 CEPsi 0 3 c)) ≤ 1 := by
    refine Finset.sup_le fun c hc => ?_
    exact ce_s4_upper c (Finset.mem_range.mp hc)
  have htop : VKS3Count 2 2 1 1 3 CEPsi 0 3 ≤ 27 := by
    calc VKS3Count 2 2 1 1 3 CEPsi 0 3
        ≤ Nat.factorial 1 * 3 ^ (2 * 2 - 1) *
            ((Finset.range 3).sup (fun c => VKS4Count 2 2 1 1 3 CEPsi 0 3 c)) := h1
      _ ≤ Nat.factorial 1 * 3 ^ (2 * 2 - 1) * 1 := Nat.mul_le_mul_left _ hsup
      _ = 27 := by norm_num
  linarith [ce_s3_lower]

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

section AxiomCheck
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
#print axioms ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.ce_counterexample
end AxiomCheck
