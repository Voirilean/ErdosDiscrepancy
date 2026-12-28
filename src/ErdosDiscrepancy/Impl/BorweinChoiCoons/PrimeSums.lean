import ErdosDiscrepancy.Impl.BorweinChoiCoons.PrimeSums.VKDirichlet
import ErdosDiscrepancy.Impl.BorweinChoiCoons.PrimeSums.PerronTwist

open scoped BigOperators Classical

namespace ErdosDiscrepancy.Impl.BorweinChoiCoons

open ErdosDiscrepancy.Impl.BorweinChoiCoons.PrimeSums

/-- Lower bound for Dirichlet-character-twisted prime reciprocal sums over the interval
`(exp((log Z)^(2/3 + ε)), Z^δ]` uniformly for `Z^δ ≤ |τ| ≤ Z`, assembling the
Vinogradov–Korobov zero-free region and logarithmic-derivative bound (`M04B1`) with the
truncated Perron contour shift and Mertens assembly (`M04B2`). -/
theorem prime_sum_lower (r : ℕ) [NeZero r] {δ ε : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (hε : 0 < ε) (hε2 : ε < 1 / 3) :
    ∃ c X₀ : ℝ, 0 < c ∧ 3 ≤ X₀ ∧
      ∀ Z : ℝ, X₀ ≤ Z →
        ∀ ψ : DirichletCharacter ℂ r, ∀ τ : ℝ,
          Z ^ δ ≤ |τ| → |τ| ≤ Z →
            c * Real.log (Real.log Z) ≤
              ∑ p ∈ (Finset.Ioc ⌊Real.exp ((Real.log Z) ^ (2 / 3 + ε))⌋₊ ⌊Z ^ δ⌋₊).filter
                Nat.Prime,
                (1 - (ψ p * (p : ℂ) ^ (-(τ : ℂ) * Complex.I)).re) / (p : ℝ) :=
  prime_sum_lower_of_vk r hδ hδ2 hε hε2 (vk_dirichlet_zero_free r)

end ErdosDiscrepancy.Impl.BorweinChoiCoons
