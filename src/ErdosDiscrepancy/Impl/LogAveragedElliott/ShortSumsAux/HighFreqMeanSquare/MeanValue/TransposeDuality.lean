import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare.Defs

open scoped BigOperators

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare

/-- Matomäki–Radziwiłł, §4, Lemma 10: the forward squared norm bound
also holds for the transpose. -/
theorem dirichlet_transpose_duality : DualityPrincipleStatement := by
  intro m n x D hD hforward b
  let y : Fin n → ℂ := fun j => ∑ i : Fin m, b i * x i j
  let a : Fin n → ℂ := fun j => starRingEnd ℂ (y j)
  let z : Fin m → ℂ := fun i => ∑ j : Fin n, a j * x i j
  let Y : ℝ := ∑ j, ‖y j‖ ^ 2
  let B : ℝ := ∑ i, ‖b i‖ ^ 2
  let Z : ℝ := ∑ i, ‖z i‖ ^ 2
  have hY : 0 ≤ Y := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hZY : Z ≤ D * Y := by
    have ha (j : Fin n) : ‖a j‖ = ‖y j‖ := by
      change ‖star (y j)‖ = ‖y j‖
      exact norm_star _
    simpa only [Z, z, Y, ha] using hforward a
  have hpair : (∑ i, b i * z i) = (Y : ℂ) := by
    calc
      (∑ i, b i * z i) = ∑ i : Fin m, ∑ j : Fin n, a j * (b i * x i j) := by
        simp only [z, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j, a j * y j := by
        rw [Finset.sum_comm]
        simp only [y, Finset.mul_sum]
      _ = (Y : ℂ) := by
        simp only [Y, Complex.ofReal_sum]
        apply Finset.sum_congr rfl
        intro j _
        dsimp only [a]
        rw [mul_comm, Complex.mul_conj]
        apply congrArg Complex.ofReal
        change Complex.normSq (y j) = (Real.sqrt (Complex.normSq (y j))) ^ 2
        exact (Real.sq_sqrt (Complex.normSq_nonneg _)).symm
  have htriangle : Y ≤ ∑ i, ‖b i‖ * ‖z i‖ := by
    simpa only [hpair, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hY, norm_mul]
      using (norm_sum_le Finset.univ (fun i => b i * z i))
  have hCS : (∑ i, ‖b i‖ * ‖z i‖) ^ 2 ≤ B * Z := by
    dsimp [B, Z]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hsq : Y ^ 2 ≤ B * (D * Y) := by
    calc
      Y ^ 2 ≤ (∑ i, ‖b i‖ * ‖z i‖) ^ 2 :=
        pow_le_pow_left₀ hY htriangle 2
      _ ≤ B * Z := hCS
      _ ≤ B * (D * Y) := mul_le_mul_of_nonneg_left hZY hB
  change Y ≤ D * B
  rcases hY.eq_or_lt with hzero | hpos
  · rw [← hzero]
    exact mul_nonneg hD hB
  · apply (mul_le_mul_right hpos).mp
    calc
      Y * Y = Y ^ 2 := by ring
      _ ≤ B * (D * Y) := hsq
      _ = D * B * Y := by ring

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare
