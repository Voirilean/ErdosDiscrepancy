import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.Lemma42Aux.Setup

open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

theorem verify_m02d6c2a1cbe_setup :
  ∀ (k h t L : ℕ) (η P R : ℝ),
    60 ≤ k → h ≤ k → t + h = k + 1 → 6 * t ≤ k → 1 ≤ L → L ≤ h / 2 →
    0 < η → η ≤ 2 / (3 * (h : ℝ)) → 0 < P → R = P ^ η → (2 / η) ^ 3 ≤ R →
    (∀ Q : ℝ, P ^ ((1 : ℝ) / 3) ≤ Q → Q ≤ P →
      Q ^ ((1 : ℝ) / 2) ≤ ((VKSmoothSet Q R).card : ℝ)) →
  let α : ℝ := VKAlpha h
  let Pj : ℕ → ℝ := fun j => P ^ (α ^ (L - j))
  let Mj : ℕ → ℝ := fun j => P ^ (α ^ (L - j)) * R ^ (-(h : ℝ) * (1 - α ^ (L - j)))
  let η1 : ℝ := Real.log R / Real.log (Mj 1)
  let CL : ℝ := VKC k h L t η P
  (51 ≤ h ∧
  1 < P ∧ 1 < R ∧ 0 < Real.log P ∧ Real.log R = η * Real.log P ∧
  (k : ℝ) ^ 2 < R ∧ (3 * (h : ℝ)) ^ 3 ≤ R ∧
  0 < α ∧ α < 1 ∧
  (3 / 5 : ℝ) ≤ α ^ L ∧
  (∀ j : ℕ, 1 ≤ j → j ≤ L →
      (3 / 5 : ℝ) ≤ α ^ (L - j) ∧ α ^ (L - j) ≤ 1) ∧
  (∀ j : ℕ, 1 ≤ j → j ≤ L →
      (8 * ((L * t : ℕ) : ℝ)) ^ 20 < Mj j ∧
      (8 * ((j * t : ℕ) : ℝ)) ^ 20 < Mj j ∧
      1 < Mj j ∧ Mj j ≤ Pj j ∧ Pj j ≤ P ∧ P ^ ((1 : ℝ) / 3) ≤ Mj j) ∧
  0 < η1 ∧ η ≤ η1 ∧ η1 ≤ 3 * η ∧
  ((h ≤ 100 ∧ (26 / 75 : ℝ) ≤ η / η1) ∨
     (100 ≤ h ∧ (343 / 1000 : ℝ) ≤ η / η1)) ∧
  (∀ M : ℝ, Mj 1 ≤ M → M ≤ Pj 1 →
      η ≤ Real.log R / Real.log M ∧ Real.log R / Real.log M ≤ η1) ∧
  (∀ j : ℕ, 2 ≤ j → j ≤ L →
      (Pj j) ^ α = Pj (j - 1) ∧ (Mj j) ^ α / R = Mj (j - 1)) ∧
  (∀ j : ℕ, 2 ≤ j → j ≤ L →
      Real.exp ((t : ℝ) * VKE k h L j η P) ≤ CL) ∧
  (k : ℝ) ^ t ≤ CL ∧
  (2 ≤ L → (k : ℝ) ^ t < Real.exp ((t : ℝ) * VKE k h L 2 η P)) ∧
  (∀ j : ℕ, 2 ≤ j → j ≤ L →
      0 ≤ (j : ℝ) - ((j : ℝ) - 1) / (h : ℝ) - (h : ℝ) * (1 - α ^ j) ∧
      (j : ℝ) - ((j : ℝ) - 1) / (h : ℝ) - (h : ℝ) * (1 - α ^ j)
        ≤ ((j : ℝ) ^ 2 - (j : ℝ)) / (2 * (h : ℝ)))
  ) :=
  vk42_setup
