import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.Lemma42Aux.Numerics

open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

theorem verify_m02d6c2a1cbe_num :
  (
  (∀ (k h t j : ℕ) (ν : ℝ),
      60 ≤ k → h ≤ k → t + h = k + 1 → 6 * t ≤ k → 2 ≤ j → j ≤ h / 2 →
      0 < ν → ν ≤ 2 / (h : ℝ) →
      (k : ℝ) * (8 * ((j * t : ℕ) : ℝ)) ^ 2 * (8 * Real.exp 1 * (t : ℝ) ^ 2) ^ (2 / ν)
        ≤ (k : ℝ) ^ (4 / ν)) ∧
  (∀ (k h t : ℕ) (η ν η1 : ℝ),
      60 ≤ k → h ≤ k → t + h = k + 1 → 6 * t ≤ k →
      0 < η → η ≤ 2 / (3 * (h : ℝ)) → 1 ≤ t → 51 ≤ h →
      0 < ν → η ≤ ν → ν ≤ η1 → 0 < η1 → η / η1 ≤ 1 →
      ((h ≤ 100 ∧ (26 / 75 : ℝ) ≤ η / η1) ∨ (100 ≤ h ∧ (343 / 1000 : ℝ) ≤ η / η1)) →
      4 * (k : ℝ) ^ (2 * (t : ℝ) * (1 / ((h : ℝ) * ν) + 1)) * (2 * ν) ^ ((t : ℝ) / ν)
        ≤ (10 * η) ^ ((t : ℝ) / η1)) ∧
  ((608 / 1000 : ℝ) ≤ Real.exp (-(99 / 200 : ℝ))) ∧
  ((20 / 33 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ))) ∧
  (Real.exp (51 / 100 : ℝ) ≤ 5 / 3) ∧
  (∀ k : ℕ, 60 ≤ k → Real.log (k : ℝ) ≤ (52 / 750 : ℝ) * (k : ℝ)) ∧
  (∀ (h k t : ℕ), t + h = k + 1 → 6 * t ≤ k → (k : ℝ) ≤ 6 * ((h : ℝ) - 1) / 5) ∧
  (∀ (h : ℕ), 2 ≤ h → ∀ m : ℕ,
      (1 - 1 / (h : ℝ)) ^ m ≤ 1 - (m : ℝ) / (h : ℝ) + (m : ℝ) ^ 2 / (2 * (h : ℝ) ^ 2)) ∧
  (∀ (h : ℕ), 2 ≤ h → ∀ m : ℕ,
      1 - (m : ℝ) / (h : ℝ) ≤ (1 - 1 / (h : ℝ)) ^ m) ∧
  (∀ (h : ℕ), 2 ≤ h → ∀ m : ℕ,
      Real.exp (-(m : ℝ) / ((h : ℝ) - 1)) ≤ (1 - 1 / (h : ℝ)) ^ m) ∧
  (∀ (h : ℕ), 2 ≤ h → ∀ m : ℕ,
      (1 - 1 / (h : ℝ)) ^ m ≤ Real.exp (-(m : ℝ) / (h : ℝ)))
) :=
  vk42_numerics
