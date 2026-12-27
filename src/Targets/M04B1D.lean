import ErdosDiscrepancy.Impl.BorweinChoiCoons.PrimeSums.VKDirichlet.ZeroFreeRegion

open scoped BigOperators Classical
open ErdosDiscrepancy.Impl.BorweinChoiCoons.PrimeSums

theorem verify_m04b1d (r : ℕ) [NeZero r] :
    VKDirichletZeroFreeStatement r :=
  vk_dirichlet_zero_free_region r
