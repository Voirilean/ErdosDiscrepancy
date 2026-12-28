import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Specs.LogAveragedElliott
import ErdosDiscrepancy.Specs.ShortSumsAssembly
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsBlock
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsMertens
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAssembly

/-!
# Proposition 2.4 (`arXiv:1509.05422v4`) from three independent sub-obligations

This module is the reduction proof for card `M02D`: it combines

* `ShortSumsBlock.single_block_estimate : SingleBlockStatement` (`M02D9`),
* `ShortSumsMertens.mertens_transfer : MertensTransferStatement` (`M02D10`), and
* `ShortSumsAssembly.assembly_from_blocks : AssemblyFromBlocksStatement` (`M02D11`)

into the locked target `ErdosDiscrepancy.Specs.LogAveragedElliott.Prop24Statement`.
-/

open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Specs.LogAveragedElliott
open ErdosDiscrepancy.Specs.ShortSumsAssembly

namespace ErdosDiscrepancy.Impl.LogAveragedElliott

theorem prop24 : Prop24Statement :=
  ShortSumsAssembly.assembly_from_blocks
    ShortSumsBlock.single_block_estimate
    ShortSumsMertens.mertens_transfer

end ErdosDiscrepancy.Impl.LogAveragedElliott
