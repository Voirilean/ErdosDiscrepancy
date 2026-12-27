import ErdosDiscrepancy.Impl.BorweinChoiCoons.PrimeSums.PerronTwist.ContourShiftVK
import ErdosDiscrepancy.Specs.Statements

open scoped BigOperators Classical
open ErdosDiscrepancy.Impl.BorweinChoiCoons.PrimeSums.PerronTwist

theorem verify_m04b2b_contour_shift_vk (r : ℕ) [NeZero r] {δ ε : ℝ}
    (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (hε : 0 < ε) (hε2 : ε < 1 / 3)
    (hVK : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ k : ℕ,
      ∀ (ψ : DirichletCharacter ℂ r) (s : ℂ),
        10 ≤ |s.im| →
        1 - c / ((Real.log |s.im|) ^ ((2 : ℝ) / 3) *
            (Real.log (Real.log |s.im|)) ^ ((1 : ℝ) / 3)) ≤ s.re →
        s.re ≤ 3 →
          DirichletCharacter.LFunction ψ s ≠ 0 ∧
            ‖deriv (DirichletCharacter.LFunction ψ) s /
              DirichletCharacter.LFunction ψ s‖ ≤ C * (Real.log (|s.im| + 2)) ^ k) :
    ∃ X₀ : ℝ, 3 ≤ X₀ ∧
      ∀ Z : ℝ, X₀ ≤ Z →
        ∀ ψ : DirichletCharacter ℂ r, ∀ τ : ℝ,
          Z ^ δ ≤ |τ| → |τ| ≤ Z →
            ∀ X : ℕ, ⌊Real.exp ((Real.log Z) ^ (2 / 3 + ε))⌋₊ ≤ X → X ≤ ⌊Z ^ δ⌋₊ →
              ‖(1 / (2 * (Real.pi : ℂ))) *
                ∫ t in (-(Real.sqrt (X : ℝ)))..(Real.sqrt (X : ℝ)),
                  (-(deriv (DirichletCharacter.LFunction ψ)
                      (((1 + 1 / Real.log (X : ℝ) : ℝ) : ℂ) + ((t + τ : ℝ) : ℂ) * Complex.I) /
                    DirichletCharacter.LFunction ψ
                      (((1 + 1 / Real.log (X : ℝ) : ℝ) : ℂ) + ((t + τ : ℝ) : ℂ) * Complex.I))) *
                    (X : ℂ) ^ (((1 + 1 / Real.log (X : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
                    (((1 + 1 / Real.log (X : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
                (X : ℝ) / (2 * (Real.log (X : ℝ)) ^ 2) :=
  twisted_perron_integral_bound_of_vk r hδ hδ2 hε hε2 hVK
