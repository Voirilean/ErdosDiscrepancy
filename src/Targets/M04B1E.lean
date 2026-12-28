import ErdosDiscrepancy.Impl.BorweinChoiCoons.PrimeSums.VKDirichlet.LogDeriv

open scoped BigOperators Classical
open ErdosDiscrepancy.Impl.BorweinChoiCoons.PrimeSums

theorem verify_m04b1e (r : ℕ) [NeZero r] :
    VKDirichletLogDerivStatement r :=
  vk_dirichlet_log_deriv r
