import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare.MeanValue.DirPolyDerivative

noncomputable section

open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare

theorem verify_m02d7b2b2 (a : ℕ → ℂ) (N : ℕ) (L : ℝ)
    (hL : 0 < L) (x : ℝ) :
    ∃ d : ℝ, HasDerivAt (fun t => ‖mrDirPoly a N t‖ ^ 2) d x ∧
      |d| ≤ L * ‖mrDirPoly a N x‖ ^ 2 +
        L⁻¹ * ‖mrDirPoly (fun n => a n * ((Real.log (n : ℝ) : ℂ) * Complex.I)) N x‖ ^ 2 :=
  mrDirPoly_norm_sq_deriv_bound a N L hL x
