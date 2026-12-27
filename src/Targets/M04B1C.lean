import ErdosDiscrepancy.Impl.BorweinChoiCoons.PrimeSums.VKDirichlet.DirichletGrowth

open scoped BigOperators Classical
open ErdosDiscrepancy.Impl.BorweinChoiCoons.PrimeSums

theorem verify_m04b1c (r : ℕ) [NeZero r] :
    VKDirichletGrowthStatement r ∧ VKDirichletStripStatement r :=
  vk_dirichlet_growth r
