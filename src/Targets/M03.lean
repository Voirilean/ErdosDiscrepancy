import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Impl.VanDerCorput.Main

open ErdosDiscrepancy.Specs.Statements

universe u

theorem verify_m03_van_der_corput :
    LogAveragedElliottStatement → VanDerCorputPretentiousStatement.{u} :=
  ErdosDiscrepancy.Impl.VanDerCorput.van_der_corput_of_elliott.{u}

theorem verify_m03_mult_van_der_corput :
    LogAveragedElliottStatement → MultiplicativeVanDerCorputStatement :=
  ErdosDiscrepancy.Impl.VanDerCorput.mult_van_der_corput_of_elliott
