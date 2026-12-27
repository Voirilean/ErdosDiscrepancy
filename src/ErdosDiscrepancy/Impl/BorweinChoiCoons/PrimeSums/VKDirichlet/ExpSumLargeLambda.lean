import ErdosDiscrepancy.Impl.BorweinChoiCoons.PrimeSums.VKDirichlet.ExpSumLargeLambdaAux

noncomputable section

open scoped BigOperators Classical

namespace ErdosDiscrepancy.Impl.BorweinChoiCoons.PrimeSums

/-- Statement of card `M04B1A`: the `λ ≥ 220` Vinogradov–Korobov exponential sum bound
(Ford Theorem 2 / Lemma 5.2 with existential constants `C, D`). -/
def VKExpSumLargeLambdaStatement : Prop :=
  ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
    ∀ (N : ℕ), 2 ≤ N → ∀ t : ℝ, (N : ℝ) ≤ t →
      (220 : ℝ) ≤ Real.log t / Real.log N →
      ∀ (R : ℕ), N < R → R ≤ 2 * N → ∀ u : ℝ, 0 < u → u ≤ 1 →
        ‖∑ n ∈ Finset.Ioc N R, ((n : ℂ) + (u : ℂ)) ^ (-(t : ℂ) * Complex.I)‖
          ≤ C * (N : ℝ) ^ (1 - 1 / (D * (Real.log t / Real.log N) ^ 2))

/-- Proof of the `λ ≥ 220` exponential sum bound in the `BorweinChoiCoons` namespace,
obtained directly from card `M04B1A1` (`vk_exp_sum_large_lambda_aux`). -/
theorem vk_exp_sum_large_lambda : VKExpSumLargeLambdaStatement :=
  vk_exp_sum_large_lambda_aux

end ErdosDiscrepancy.Impl.BorweinChoiCoons.PrimeSums
