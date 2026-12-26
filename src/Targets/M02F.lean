import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Specs.LogAveragedElliott
import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Specs.LogAveragedElliott
import ErdosDiscrepancy.Impl.LogAveragedElliott.PrimeAveraging

open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Specs.LogAveragedElliott

theorem verify_m02f_prime_averaging :
    Prop26Statement ∧ Prop26DiscretizedStatement :=
  ⟨ErdosDiscrepancy.Impl.LogAveragedElliott.prop26,
   ErdosDiscrepancy.Impl.LogAveragedElliott.prop26_discretized⟩

