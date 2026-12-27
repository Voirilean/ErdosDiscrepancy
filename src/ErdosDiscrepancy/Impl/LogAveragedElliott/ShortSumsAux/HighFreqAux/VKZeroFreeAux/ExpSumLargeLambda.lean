import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.FinalAssembly

noncomputable section

open scoped BigOperators

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-- The `λ = log t / log N ≥ 87` exponential-sum bound of Ford's Theorem 2
(arXiv:1910.08209), in existential-constant form: there exist absolute
`C, D > 0` such that
`‖∑_{N < n ≤ R} (n + u)^{-it}‖ ≤ C N^{1 - 1/(D λ²)}` for all `N ≥ 2`,
`t ≥ N` with `λ ≥ 87`, `N < R ≤ 2N` and `0 < u ≤ 1`.
This is the statement pinned for card `M02D6C2A1C`, a verbatim copy of
`VKExpSumLargeLambdaAuxStatement` from the child assembly
`ExpSumLargeLambdaAux.FinalAssembly`. -/
def VKExpSumLargeLambdaStatement : Prop :=
  ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
    ∀ (N : ℕ), 2 ≤ N → ∀ t : ℝ, (N : ℝ) ≤ t →
      (87 : ℝ) ≤ Real.log t / Real.log N →
      ∀ (R : ℕ), N < R → R ≤ 2 * N → ∀ u : ℝ, 0 < u → u ≤ 1 →
        ‖∑ n ∈ Finset.Ioc N R, ((n : ℂ) + (u : ℂ)) ^ (-(t : ℂ) * Complex.I)‖ ≤
          C * (N : ℝ) ^ (1 - 1 / (D * (Real.log t / Real.log N) ^ 2))

/-- Assembly of the `λ ≥ 87` exponential-sum bound of Ford's Theorem 2 from the
completed child assembly `vk_exp_sum_large_lambda_aux` in
`ExpSumLargeLambdaAux.FinalAssembly` (card `M02D6C2A1CF`). -/
theorem vk_exp_sum_large_lambda : VKExpSumLargeLambdaStatement :=
  vk_exp_sum_large_lambda_aux

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
