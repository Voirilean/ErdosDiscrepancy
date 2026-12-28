import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare.Main

/-!
# Mean-square Dirichlet polynomial bound on `T₁` (MR Proposition 1 / MRT Appendix A)

Public wrapper for `M02D7`: the `T₁` mean-square bound of Matomäki–Radziwiłł,
*Multiplicative functions in short intervals*, arXiv:1501.04585v4, §§4–8, as
adapted to complex 1-bounded completely multiplicative functions in
Matomäki–Radziwiłł–Tao, arXiv:1503.05121v3, Appendix A, Proposition A.3.
The definitions and statement pins live in `HighFreqMeanSquare/Defs.lean`;
the assembly from the `T_j` and `U` bounds is `highFreqMeanSquareMain` in
`HighFreqMeanSquare/Main.lean`.
-/

noncomputable section

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare

open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.Defs

theorem high_freq_mean_square : HighFreqMeanSquareStatement :=
  highFreqMeanSquareMain.1

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare
