import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.SmoothCountAux.Regimes

open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

theorem verify_m02d6f2 : CaseARegimeStatement ∧ CaseBRegimeStatement :=
  ⟨log_eulerAlpha_caseA, log_eulerAlpha_caseB⟩
