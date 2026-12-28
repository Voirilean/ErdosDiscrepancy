import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Impl.LogAveragedElliott.Main

open ErdosDiscrepancy.Specs.Statements

theorem verify_m02_log_averaged_elliott : LogAveragedElliottStatement :=
  ErdosDiscrepancy.Impl.LogAveragedElliott.log_averaged_elliott
