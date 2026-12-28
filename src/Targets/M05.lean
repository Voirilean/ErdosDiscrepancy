import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Impl.MultiplicativeSums.Main

open ErdosDiscrepancy.Specs.Statements

theorem verify_m05_multiplicative_sums :
    MultiplicativeVanDerCorputStatement → BoundedMultiplicativeSumsStatement :=
  ErdosDiscrepancy.Impl.MultiplicativeSums.bounded_multiplicative_sums_of_van_der_corput
