import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.Lemma42Aux.Step

open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

theorem verify_m02d6c2a1cbe_step :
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
  ∀ (j : ℕ), 2 ≤ j → j ≤ L → ∀ M : ℝ, Mj j ≤ M → M ≤ Pj j →
    ((∀ M' : ℝ, Mj (j - 1) ≤ M' → M' ≤ Pj (j - 1) →
        (VKIncompleteCount (t * (j - 1)) k h (VKSmoothSet M' R) : ℝ) ≤
          (10 * η) ^ ((t : ℝ) * (((j - 1 : ℕ) : ℝ)) / η1) * CL *
            (Real.exp 2 * R) ^
              ((t : ℝ) / 2 * (((j - 1 : ℕ) : ℝ)) * (((j - 1 : ℕ) : ℝ) - 1)) *
            M' ^ (2 * (((j - 1 : ℕ) : ℝ)) * (t : ℝ) - ((t : ℝ) / 2) * ((h : ℝ) + (k : ℝ)) +
              VKDelta h t (j - 1))) →
      (VKIncompleteCount (t * j) k h (VKSmoothSet M R) : ℝ) ≤
        (10 * η) ^ ((t : ℝ) * (j : ℝ) / η1) * CL *
          (Real.exp 2 * R) ^ ((t : ℝ) / 2 * (j : ℝ) * ((j : ℝ) - 1)) *
          M ^ (2 * (j : ℝ) * (t : ℝ) - ((t : ℝ) / 2) * ((h : ℝ) + (k : ℝ)) +
            VKDelta h t j)) :=
  vk42_step
