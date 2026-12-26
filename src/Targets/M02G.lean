import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Specs.LogAveragedElliott
import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Specs.LogAveragedElliott
import ErdosDiscrepancy.Impl.LogAveragedElliott.EntropyDecrement

open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Specs.LogAveragedElliott

theorem verify_m02g_entropy_decrement :
    EntropyDecrementStatement ∧ WeakUniformStatement :=
  ⟨ErdosDiscrepancy.Impl.LogAveragedElliott.entropy_decrement,
   ErdosDiscrepancy.Impl.LogAveragedElliott.weak_uniform⟩

