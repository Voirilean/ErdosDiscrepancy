import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.FinalAssembly

noncomputable section

open scoped BigOperators Classical

namespace ErdosDiscrepancy.Impl.BorweinChoiCoons.PrimeSums

/-- Statement of card `M04B1A1`: the `λ ≥ 220` Vinogradov–Korobov exponential sum bound
(Ford Theorem 2 / Lemma 5.2 with existential constants `C, D`), verbatim copy of the
parent card `M04B1A`'s `VKExpSumLargeLambdaStatement`. -/
def VKExpSumLargeLambdaAuxStatement : Prop :=
  ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
    ∀ (N : ℕ), 2 ≤ N → ∀ t : ℝ, (N : ℝ) ≤ t →
      (220 : ℝ) ≤ Real.log t / Real.log N →
      ∀ (R : ℕ), N < R → R ≤ 2 * N → ∀ u : ℝ, 0 < u → u ≤ 1 →
        ‖∑ n ∈ Finset.Ioc N R, ((n : ℂ) + (u : ℂ)) ^ (-(t : ℂ) * Complex.I)‖
          ≤ C * (N : ℝ) ^ (1 - 1 / (D * (Real.log t / Real.log N) ^ 2))

/-- Proof of the `λ ≥ 220` exponential sum bound in the `BorweinChoiCoons` namespace,
obtained by restricting the mainline `λ ≥ 87` bound from card `M02D6C2A1CF`
(`vk_exp_sum_large_lambda_aux`). -/
theorem vk_exp_sum_large_lambda_aux : VKExpSumLargeLambdaAuxStatement := by
  obtain ⟨C, D, hC, hD, h⟩ :=
    ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.vk_exp_sum_large_lambda_aux
  refine ⟨C, D, hC, hD, ?_⟩
  intro N hN t ht hlam R hNR hR2N u hu hu1
  exact h N hN t ht (by linarith) R hNR hR2N u hu hu1

end ErdosDiscrepancy.Impl.BorweinChoiCoons.PrimeSums
