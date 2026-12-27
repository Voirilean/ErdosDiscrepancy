import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.Lemma42Statement
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.Lemma42Aux.Numerics
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.Lemma42Aux.Setup
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.Lemma42Aux.Base
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.Lemma42Aux.Step

noncomputable section

open scoped BigOperators Classical
open Real

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

set_option maxHeartbeats 2000000

/-- Ford Lemma 4.2: the induction on `j` of (4.13) assembled from the base case
`vk42_base` and the induction step `vk42_step`. -/
theorem vk_lemma42 : VKLemma42Statement := by
  intro k h t L η P R hk hhk htk h6t hL1 hLh hη0 hη2 hP0 hR hR3 hcard
  let α : ℝ := VKAlpha h
  let Pj : ℕ → ℝ := fun j => P ^ (α ^ (L - j))
  let Mj : ℕ → ℝ := fun j => P ^ (α ^ (L - j)) * R ^ (-(h : ℝ) * (1 - α ^ (L - j)))
  let η1 : ℝ := Real.log R / Real.log (Mj 1)
  let CL : ℝ := VKC k h L t η P
  have hsetup := vk42_setup k h t L η P R hk hhk htk h6t hL1 hLh hη0 hη2 hP0 hR hR3 hcard
  dsimp only at hsetup
  rcases hsetup with ⟨hh51, hP1, hR1, hlogP_pos, hlogR_eq, hk2, hR3h, hαpos, hαlt1,
    hαL, hαrange, hMjbounds, hη1pos, hηleη1, hη1le3η, hratio, hlogrange,
    hident, hCLexp, hkCL, hstrict2, hfj⟩
  have hbase := vk42_base k h t L η P R hk hhk htk h6t hL1 hLh hη0 hη2 hP0 hR hR3 hcard
  dsimp only at hbase
  have hstep := vk42_step k h t L η P R hk hhk htk h6t hL1 hLh hη0 hη2 hP0 hR hR3 hcard
  dsimp only at hstep
  let IHs : ℕ → Prop := fun j =>
    ∀ M : ℝ, Mj j ≤ M → M ≤ Pj j →
      (VKIncompleteCount (t * j) k h (VKSmoothSet M R) : ℝ) ≤
        (10 * η) ^ ((t : ℝ) * (j : ℝ) / η1) * CL *
          (Real.exp 2 * R) ^ ((t : ℝ) / 2 * (j : ℝ) * ((j : ℝ) - 1)) *
          M ^ (2 * (j : ℝ) * (t : ℝ) - ((t : ℝ) / 2) * ((h : ℝ) + (k : ℝ)) +
            VKDelta h t j)
  have key : ∀ j : ℕ, 1 ≤ j → j ≤ L → IHs j := by
    intro j hj1
    induction j, hj1 using Nat.le_induction with
    | base =>
      intro hL
      intro M hM1 hM2
      have hb := hbase M hM1 hM2
      have hE1 : 2 * (1 : ℝ) * (t : ℝ) - ((t : ℝ) / 2) * ((h : ℝ) + (k : ℝ)) +
          VKDelta h t 1 = (t : ℝ) := by
        unfold VKDelta VKAlpha
        rw [show (((1 : ℕ) : ℝ)) = (1 : ℝ) by norm_num, Real.rpow_one]
        have hkR : (k : ℝ) = (t : ℝ) + (h : ℝ) - 1 := by
          have htkR : (t : ℝ) + (h : ℝ) = (k : ℝ) + 1 := by exact_mod_cast htk
          linarith
        have hhne : (h : ℝ) ≠ 0 := by
          have : 0 < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
          positivity
        rw [hkR]
        field_simp [hhne]
        ring
      have hb' : (VKIncompleteCount t k h (VKSmoothSet M R) : ℝ) ≤
          (10 * η) ^ ((t : ℝ) / η1) * CL * M ^ (t : ℝ) := hb
      rw [Nat.mul_one]
      have hE1' : 2 * ((1 : ℕ) : ℝ) * (t : ℝ) - ((t : ℝ) / 2) * ((h : ℝ) + (k : ℝ)) +
          VKDelta h t 1 = (t : ℝ) := by simpa using hE1
      have hz : (t : ℝ) / 2 * ((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) - 1) = (0 : ℝ) := by norm_num
      rw [hE1', hz, Real.rpow_zero, mul_one]
      simpa only [Nat.cast_one, mul_one] using hb'
    | succ m hm ih =>
      intro hmL
      have hmL' : m ≤ L := by omega
      intro M hM1 hM2
      refine hstep (m + 1) (by omega) hmL M hM1 hM2 ?_
      intro M' h1 h2
      have h1' : Mj m ≤ M' := h1
      have h2' : M' ≤ Pj m := h2
      exact ih hmL' M' h1' h2' 
  -- evaluate at j = L, M = P
  have hPjL : Pj L = P := by
    simp [Pj]
  have hMjL : Mj L = P := by
    simp [Mj]
  have hres := key L hL1 le_rfl P (by rw [hMjL]) (by rw [hPjL])
  -- the `η1` identity: `1/η1 = (1/η + h) α^{L-1} - h`
  have hlogMj1 : Real.log (Mj 1) =
      Real.log P * (α ^ (L - 1) - (h : ℝ) * η * (1 - α ^ (L - 1))) := by
    have hRpos : 0 < R := by linarith
    have hPpos : 0 < P := hP0
    dsimp only [Mj]
    rw [Real.log_mul (Real.rpow_pos_of_pos hPpos _).ne' (Real.rpow_pos_of_pos hRpos _).ne']
    rw [Real.log_rpow hPpos, Real.log_rpow hRpos, hlogR_eq]
    ring
  have hden_ne : α ^ (L - 1) - (h : ℝ) * η * (1 - α ^ (L - 1)) ≠ 0 := by
    have hlogMj1pos : 0 < Real.log (Mj 1) :=
      Real.log_pos (hMjbounds 1 (by norm_num) hL1).2.2.1
    have hprod : Real.log P * (α ^ (L - 1) - (h : ℝ) * η * (1 - α ^ (L - 1))) ≠ 0 := by
      rw [← hlogMj1]
      exact ne_of_gt hlogMj1pos
    exact (mul_ne_zero_iff.mp hprod).2
  have hη1_eq : η1 = η / (α ^ (L - 1) - (h : ℝ) * η * (1 - α ^ (L - 1))) := by
    dsimp only [η1]
    rw [hlogMj1]
    have hlogPne : Real.log P ≠ 0 := ne_of_gt hlogP_pos
    rw [hlogR_eq]
    field_simp [hlogPne, hden_ne]
    ring
  have hinv : 1 / η1 = (1 / η + (h : ℝ)) * α ^ (L - 1) - (h : ℝ) := by
    rw [hη1_eq]
    field_simp [hη0.ne', hden_ne]
    ring
  have hreal : (VKAlpha h) ^ ((L : ℝ) - 1) = α ^ (L - 1) := by
    have hcast : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
      rw [Nat.cast_sub hL1]
      norm_num
    rw [← hcast, Real.rpow_natCast]
  have hinv' : 1 / η1 = (1 / η + (h : ℝ)) * VKAlpha h ^ ((L : ℝ) - 1) - (h : ℝ) := by
    rw [hinv, hreal]
  rw [div_eq_mul_inv, ← one_div, hinv'] at hres
  rw [Nat.mul_comm L t]
  exact hres

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
