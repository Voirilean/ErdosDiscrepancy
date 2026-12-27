import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.Lemma41
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.Lemma41Statement
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.Lemma42Aux.Numerics
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.Lemma42Aux.Setup
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.Lemma42Aux.SumEstimate
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.SmoothCountAux.Upper

noncomputable section

open scoped BigOperators Classical
open Real

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

set_option maxHeartbeats 4000000

/-- Ford Lemma 2.3 in the form used in the induction step: if `ν = log R / log M` and
`η ≤ ν ≤ 3η`, `η ≤ 2/(3h)`, `51 ≤ h`, `(2/η)^3 ≤ R`, then `|C(M,R)| ≤ M (2ν)^{1/ν}`. -/
private lemma smooth_card_le_nu
    (h : ℕ) {η ν M R : ℝ} (hh51 : 51 ≤ h) (hη0 : 0 < η) (hη_le : η ≤ ν)
    (hη2 : η ≤ 2 / (3 * (h : ℝ))) (hν_le_3η : ν ≤ 3 * η)
    (hM : 0 < M) (hR : 1 < R) (hνdef : ν = Real.log R / Real.log M)
    (hR3 : (2 / η) ^ 3 ≤ R) :
    ((VKSmoothSet M R).card : ℝ) ≤ M * (2 * ν) ^ (1 / ν) := by
  have hRpos : 0 < R := by linarith
  have hlogR : 0 < Real.log R := Real.log_pos hR
  have hν0 : 0 < ν := lt_of_lt_of_le hη0 hη_le
  have hlogM : 0 < Real.log M := by
    rw [hνdef] at hν0
    rcases lt_trichotomy (Real.log M) 0 with hlt | heq | hgt
    · have := div_neg_of_pos_of_neg hlogR hlt
      linarith
    · rw [heq, div_zero] at hν0
      exact absurd hν0 (lt_irrefl 0)
    · exact hgt
  let u : ℝ := Real.log M / Real.log R
  have hu_eq : u = 1 / ν := by
    dsimp [u]
    rw [hνdef]
    field_simp
  have hu0 : 0 < u := by rw [hu_eq]; positivity
  have h2ν_le : 2 / ν ≤ 2 / η := by
    have h1 : (1 : ℝ) / ν ≤ 1 / η := by
      apply one_div_le_one_div_of_le hη0 hη_le
    calc (2 : ℝ) / ν = 2 * (1 / ν) := by ring
      _ ≤ 2 * (1 / η) := by linarith
      _ = 2 / η := by ring
  have hν_pos : 0 < ν := hν0
  have h2ν_pos : 0 < 2 / ν := by positivity
  have h2ν3_le : (2 * u) ^ 3 ≤ R := by
    rw [hu_eq]
    have : (2 : ℝ) * (1 / ν) = 2 / ν := by ring
    rw [this]
    exact le_trans (pow_le_pow_left₀ h2ν_pos.le h2ν_le 3) hR3
  have hh2 : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast (by omega : 2 ≤ h)
  have h2ν_ge_h : (h : ℝ) ≤ 2 / ν := by
    have h1 : (1 : ℝ) / (3 * η) ≤ 1 / ν := by
      apply one_div_le_one_div_of_le (by positivity) hν_le_3η
    have h2 : (h : ℝ) ≤ 2 / (3 * η) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 3 * η)]
      have hm := mul_le_mul_of_nonneg_left hη2 (by positivity : (0 : ℝ) ≤ 3 * (h : ℝ))
      have hsimp : 3 * (h : ℝ) * η ≤ 3 * (h : ℝ) * (2 / (3 * (h : ℝ))) := hm
      have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
      have heq : 3 * (h : ℝ) * (2 / (3 * (h : ℝ))) = 2 := by field_simp
      have hgoal : 3 * (h : ℝ) * η ≤ 2 := by linarith
      linarith
    calc (h : ℝ) ≤ 2 / (3 * η) := h2
      _ = 2 * (1 / (3 * η)) := by ring
      _ ≤ 2 * (1 / ν) := by linarith
      _ = 2 / ν := by ring
  have h90000 : (90000 : ℝ) ≤ (2 * u) ^ 3 := by
    rw [hu_eq]
    have : (2 : ℝ) * (1 / ν) = 2 / ν := by ring
    rw [this]
    have hpow : (h : ℝ) ^ 3 ≤ (2 / ν) ^ 3 := pow_le_pow_left₀ (by positivity) h2ν_ge_h 3
    have h51 : (51 : ℝ) ^ 3 ≤ (h : ℝ) ^ 3 := by
      apply pow_le_pow_left₀ (by norm_num)
      exact_mod_cast hh51
    norm_num at h51
    linarith
  have hcard := vk_smooth_card_upper R u h2ν3_le h90000 hu0
  have hRu : R ^ u = M := by
    have hmul : Real.log R * u = Real.log M := by
      dsimp [u]
      field_simp
    rw [Real.rpow_def_of_pos hRpos, hmul, Real.exp_log hM]
  have h2u : (2 : ℝ) / u = 2 * ν := by
    rw [hu_eq]
    field_simp
  have huu : u = 1 / ν := hu_eq
  rw [hRu, h2u, huu] at hcard
  exact hcard



set_option maxHeartbeats 4000000

/-- The exponent `E` in the `q`-sum of the `B`-branch lies in `[-5/8, -1/2]`. -/
private lemma E_range
    (h j : ℕ) (hh : 2 ≤ h) (hj : 2 ≤ j)
    (hjh : (j : ℝ) ≤ (h : ℝ) / 2)
    (hpow_sq : ∀ m : ℕ, (1 - 1 / (h : ℝ)) ^ m ≤ 1 - (m : ℝ) / (h : ℝ) + (m : ℝ) ^ 2 / (2 * (h : ℝ) ^ 2))
    (hone_sub : ∀ m : ℕ, 1 - (m : ℝ) / (h : ℝ) ≤ (1 - 1 / (h : ℝ)) ^ m) :
    -(5 / 8 : ℝ) ≤ -1 + (h : ℝ) * (1 - (VKAlpha h) ^ (j - 1)) / (2 * ((j : ℝ) - 1)) ∧
    -1 + (h : ℝ) * (1 - (VKAlpha h) ^ (j - 1)) / (2 * ((j : ℝ) - 1)) ≤ -(1 / 2 : ℝ) := by
  have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  have hαdef : VKAlpha h = 1 - 1 / (h : ℝ) := rfl
  have hjm1_pos : 0 < (j : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    linarith
  have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ j)]
    norm_num
  have hα0 : 0 ≤ (VKAlpha h) ^ (j - 1) := by
    have := (VKAlpha_pos hh).le
    positivity
  constructor
  · -- lower bound
    have hsq := hpow_sq (j - 1)
    rw [hcast, ← hαdef] at hsq
    have hY1 : (j : ℝ) - 1 - ((j : ℝ) - 1) ^ 2 / (2 * (h : ℝ)) ≤
        (h : ℝ) * (1 - (VKAlpha h) ^ (j - 1)) := by
      have hm := mul_le_mul_of_nonneg_left hsq hhpos.le
      have hsimp : (h : ℝ) * (1 - ((j : ℝ) - 1) / (h : ℝ) + ((j : ℝ) - 1) ^ 2 / (2 * (h : ℝ) ^ 2))
          = (h : ℝ) - ((j : ℝ) - 1) + ((j : ℝ) - 1) ^ 2 / (2 * (h : ℝ)) := by
        field_simp
        ring
      have hm2 : (h : ℝ) * (VKAlpha h) ^ (j - 1)
          ≤ (h : ℝ) - ((j : ℝ) - 1) + ((j : ℝ) - 1) ^ 2 / (2 * (h : ℝ)) := by
        rw [← hsimp]
        exact hm
      have hring : (h : ℝ) * (1 - (VKAlpha h) ^ (j - 1))
          = (h : ℝ) - (h : ℝ) * (VKAlpha h) ^ (j - 1) := by ring
      linarith
    have h2 : ((j : ℝ) - 1) ^ 2 / (2 * (h : ℝ)) ≤ ((j : ℝ) - 1) / 4 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (h : ℝ))]
      have hjle : (j : ℝ) - 1 ≤ (h : ℝ) / 2 := by linarith
      nlinarith [hjm1_pos]
    have hbound : (3 / 4 : ℝ) * ((j : ℝ) - 1) ≤ (j : ℝ) - 1 - ((j : ℝ) - 1) ^ 2 / (2 * (h : ℝ)) := by
      linarith
    have hY : (3 / 4 : ℝ) * ((j : ℝ) - 1) ≤ (h : ℝ) * (1 - (VKAlpha h) ^ (j - 1)) :=
      le_trans hbound hY1
    have hgoal : (3 / 8 : ℝ) ≤ (h : ℝ) * (1 - (VKAlpha h) ^ (j - 1)) / (2 * ((j : ℝ) - 1)) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ((j : ℝ) - 1))]
      nlinarith
    linarith
  · -- upper bound
    have hsub := hone_sub (j - 1)
    rw [hcast, ← hαdef] at hsub
    have hY : (h : ℝ) * (1 - (VKAlpha h) ^ (j - 1)) ≤ (j : ℝ) - 1 := by
      have hm := mul_le_mul_of_nonneg_left hsub hhpos.le
      have hsimp : (h : ℝ) * (1 - ((j : ℝ) - 1) / (h : ℝ)) = (h : ℝ) - ((j : ℝ) - 1) := by
        field_simp
      linarith
    have hgoal : (h : ℝ) * (1 - (VKAlpha h) ^ (j - 1)) / (2 * ((j : ℝ) - 1)) ≤ (1 / 2 : ℝ) := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ((j : ℝ) - 1))]
      nlinarith
    linarith

/-- The target exponent `2jt - (t/2)(h+k) + Δ_j` simplifies to `t(2j - h + hα^j)`. -/
private lemma E_j_formula (k h t j : ℕ) (htk : t + h = k + 1) :
    2 * (j : ℝ) * (t : ℝ) - ((t : ℝ) / 2) * ((h : ℝ) + (k : ℝ)) + VKDelta h t j
      = (t : ℝ) * (2 * (j : ℝ) - (h : ℝ) + (h : ℝ) * (VKAlpha h) ^ j) := by
  have hk : (k : ℝ) = (t : ℝ) + (h : ℝ) - 1 := by
    have h' : (t : ℝ) + (h : ℝ) = (k : ℝ) + 1 := by exact_mod_cast htk
    linarith
  rw [VKDelta, Real.rpow_natCast, hk]
  ring

/-- `Mtj + t(j-1)/h = E_j - t f_j`, where `f_j = j - (j-1)/h - h(1-α^j)`. -/
private lemma E_j_sub_f (k h t j : ℕ) (hh : 1 ≤ h) (htk : t + h = k + 1) :
    (t : ℝ) * (j : ℝ) + (t : ℝ) * ((j : ℝ) - 1) / (h : ℝ)
      = (2 * (j : ℝ) * (t : ℝ) - ((t : ℝ) / 2) * ((h : ℝ) + (k : ℝ)) + VKDelta h t j)
        - (t : ℝ) * ((j : ℝ) - ((j : ℝ) - 1) / (h : ℝ) - (h : ℝ) * (1 - (VKAlpha h) ^ j)) := by
  have hhne : (h : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
    positivity
  rw [E_j_formula k h t j htk]
  field_simp
  ring

/-- `(h - 1) α^{j-1} = h α^j`. -/
private lemma pred_mul_alpha (h j : ℕ) (hh : 1 ≤ h) (hj : 1 ≤ j) :
    ((h : ℝ) - 1) * (VKAlpha h) ^ (j - 1) = (h : ℝ) * (VKAlpha h) ^ j := by
  have hj' : j = (j - 1) + 1 := by omega
  conv_rhs => rw [hj']
  rw [pow_succ]
  have hhne : (h : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
    positivity
  unfold VKAlpha
  field_simp
  ring

/-- The exponent `E_{j-1}` of the induction hypothesis is `-2 t (j-1) E`. -/
private lemma E_jm1_eq (k h t j : ℕ) (htk : t + h = k + 1) (hh : 2 ≤ h) (hj : 2 ≤ j) :
    2 * (((j - 1 : ℕ) : ℝ)) * (t : ℝ) - ((t : ℝ) / 2) * ((h : ℝ) + (k : ℝ)) +
        VKDelta h t (j - 1)
      = -(2 * ((t : ℝ) * ((j : ℝ) - 1)) *
          (-1 + (h : ℝ) * (1 - (VKAlpha h) ^ (j - 1)) / (2 * ((j : ℝ) - 1)))) := by
  have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ j)]
    norm_num
  have hhne : (h : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
    positivity
  have hjm1ne : (j : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 2 ≤ j)
    linarith
  rw [E_j_formula k h t (j - 1) htk, hcast]
  field_simp
  ring

/-- Exponent identity for the `M`-factor of the `B`-branch. -/
private lemma B_M_exponent (k h t j : ℕ) (htk : t + h = k + 1) (hh : 2 ≤ h) (hj : 2 ≤ j) :
    (t : ℝ) + 2 * ((t : ℝ) * ((j : ℝ) - 1)) *
        (-(-1 + (h : ℝ) * (1 - (VKAlpha h) ^ (j - 1)) / (2 * ((j : ℝ) - 1)))
          + ((-1 + (h : ℝ) * (1 - (VKAlpha h) ^ (j - 1)) / (2 * ((j : ℝ) - 1))) + 1) / (h : ℝ))
      = 2 * (j : ℝ) * (t : ℝ) - ((t : ℝ) / 2) * ((h : ℝ) + (k : ℝ)) + VKDelta h t j := by
  have hhne : (h : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
    positivity
  have hjm1ne : (j : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    linarith
  rw [E_j_formula k h t j htk]
  set A : ℝ := (VKAlpha h) ^ (j - 1) with hAdef
  have hpowj : (VKAlpha h) ^ j = A * VKAlpha h := by
    have hj' : j = (j - 1) + 1 := by omega
    conv_lhs => rw [hj']
    rw [pow_succ]
  rw [hpowj]
  have hVK : VKAlpha h = 1 - 1 / (h : ℝ) := rfl
  rw [hVK]
  field_simp
  ring


/-- Power simplification for the `B`-branch: for `d, Q, M, R, h > 0`,
`(Q^{1/d} * M^{-E} * (e R^{1/2} M^{(E+1)/h}))^d
 = Q M^{-Ed} (e² R)^{d/2} M^{d(E+1)/h}`. -/
private lemma B_pow_generic
    (d Q M R E h : ℝ)
    (hQ : 0 < Q) (hM : 0 < M) (hR : 0 < R) (hd : 0 < d) (hh : 0 < h) :
    (Q ^ (1 / d) * M ^ (-E) * (Real.exp 1 * R ^ ((1 : ℝ) / 2) * M ^ ((E + 1) / h))) ^ d
      = Q * M ^ (-E * d) * (Real.exp 2 * R) ^ (d / 2) * M ^ (d * ((E + 1) / h)) := by
  have hdne : d ≠ 0 := hd.ne'
  have hQ1 : 0 ≤ Q ^ (1 / d) := Real.rpow_nonneg hQ.le _
  have hM1 : 0 ≤ M ^ (-E) := Real.rpow_nonneg hM.le _
  have hR1 : 0 ≤ R ^ ((1 : ℝ) / 2) := Real.rpow_nonneg hR.le _
  have hMe : 0 ≤ M ^ ((E + 1) / h) := Real.rpow_nonneg hM.le _
  have hexp1 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  have hinner : 0 ≤ Real.exp 1 * R ^ ((1 : ℝ) / 2) * M ^ ((E + 1) / h) :=
    mul_nonneg (mul_nonneg hexp1 hR1) hMe
  have hprod1 : 0 ≤ Q ^ (1 / d) * M ^ (-E) := mul_nonneg hQ1 hM1
  rw [Real.mul_rpow hprod1 hinner, Real.mul_rpow hQ1 hM1,
      Real.mul_rpow (mul_nonneg hexp1 hR1) hMe, Real.mul_rpow hexp1 hR1]
  have h1 : (Q ^ (1 / d)) ^ d = Q := by
    rw [← Real.rpow_mul hQ.le]
    have : (1 / d) * d = 1 := by field_simp
    rw [this, Real.rpow_one]
  have h2 : (M ^ (-E)) ^ d = M ^ (-E * d) := by
    rw [← Real.rpow_mul hM.le]
  have h3 : (M ^ ((E + 1) / h)) ^ d = M ^ (d * ((E + 1) / h)) := by
    rw [← Real.rpow_mul hM.le]
    congr 1
    ring
  have h4 : (Real.exp 1) ^ d = Real.exp d := by
    rw [← Real.exp_mul (1 : ℝ) d, one_mul]
  have h5 : (R ^ ((1 : ℝ) / 2)) ^ d = R ^ (d / 2) := by
    rw [← Real.rpow_mul hR.le]
    congr 1
    ring
  have h6 : Real.exp d = (Real.exp 2) ^ (d / 2) := by
    rw [← Real.exp_mul (2 : ℝ) (d / 2)]
    congr 1
    ring
  have h7 : (Real.exp 2) ^ (d / 2) * R ^ (d / 2) = (Real.exp 2 * R) ^ (d / 2) := by
    rw [Real.mul_rpow (Real.exp_pos 2).le hR.le]
  rw [h1, h2, h3, h4, h5, h6, h7]
  ring


/-- Induction step of Ford Lemma 4.2, (4.13) at `j-1` implies (4.13) at `j`. -/
theorem vk42_step :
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
            VKDelta h t j)) := by
  intro k h t L η P R hk hhk htk h6t hL1 hLh hη0 hη2 hP0 hR hR3 hcard
  intro α Pj Mj η1 CL j hj2 hjL M hMj hMP ih
  have hsetup := vk42_setup k h t L η P R hk hhk htk h6t hL1 hLh hη0 hη2 hP0 hR hR3 hcard
  rcases hsetup with ⟨hh51, hP1, hR1, hlogP, hlogR_eq, hk2, hR_3h, hαpos, hαlt1, hαL,
      hαrange, hMjb, hη1_pos, hη_le_η1, hη1_le_3η, hratio, hlog_range, hident, hCL_exp,
      hk_le_CL, hstrict2, hfj⟩
  have hαdef : α = VKAlpha h := rfl
  have hpow_sq := (vk42_numerics).2.2.2.2.2.2.2.1
  have hone_sub := (vk42_numerics).2.2.2.2.2.2.2.2.1
  have hPjdef : ∀ i : ℕ, Pj i = P ^ (α ^ (L - i)) := fun i => rfl
  have hMjdef : ∀ i : ℕ, Mj i = P ^ (α ^ (L - i)) * R ^ (-(h : ℝ) * (1 - α ^ (L - i))) := fun i => rfl
  have hη1def : η1 = Real.log R / Real.log (Mj 1) := rfl
  have hh2 : 2 ≤ h := by omega
  have hhpos : (0:ℝ) < (h:ℝ) := by exact_mod_cast (by omega : 0 < h)
  have ht1 : 1 ≤ t := by omega
  have htpos : (0:ℝ) < (t:ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hkpos : (0:ℝ) < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hRpos : 0 < R := by linarith only [hR1]
  have hlogRpos : 0 < Real.log R := Real.log_pos hR1
  have ht_dummy : True := trivial
  have hαrange' : ∀ i : ℕ, 1 ≤ i → i ≤ L → (3/5:ℝ) ≤ α ^ (L - i) ∧ α ^ (L - i) ≤ 1 := by
    intro i hi1 hiL
    exact hαrange i hi1 hiL
  have hMjb' : ∀ i : ℕ, 1 ≤ i → i ≤ L →
      (8 * ((L * t : ℕ) : ℝ)) ^ 20 < Mj i ∧
      (8 * ((i * t : ℕ) : ℝ)) ^ 20 < Mj i ∧
      1 < Mj i ∧ Mj i ≤ Pj i ∧ Pj i ≤ P ∧ P ^ ((1 : ℝ) / 3) ≤ Mj i := by
    intro i hi1 hiL
    exact hMjb i hi1 hiL
  have hident' : ∀ i : ℕ, 2 ≤ i → i ≤ L →
      (Pj i) ^ α = Pj (i - 1) ∧ (Mj i) ^ α / R = Mj (i - 1) := by
    intro i hi2 hiL
    exact hident i hi2 hiL
  have hfj' : ∀ i : ℕ, 2 ≤ i → i ≤ L →
      0 ≤ (i : ℝ) - ((i : ℝ) - 1) / (h : ℝ) - (h : ℝ) * (1 - α ^ i) ∧
      (i : ℝ) - ((i : ℝ) - 1) / (h : ℝ) - (h : ℝ) * (1 - α ^ i)
        ≤ ((i : ℝ) ^ 2 - (i : ℝ)) / (2 * (h : ℝ)) := by
    intro i hi2 hiL
    exact hfj i hi2 hiL
  have hCL_exp' : ∀ i : ℕ, 2 ≤ i → i ≤ L → Real.exp ((t : ℝ) * VKE k h L i η P) ≤ CL := by
    intro i hi2 hiL
    exact hCL_exp i hi2 hiL
  have hαpos' : 0 < α := hαpos
  have hαlt1' : α < 1 := hαlt1
  have hαL' : (3 / 5 : ℝ) ≤ α ^ L := hαL
  have hk2' : (k : ℝ) ^ 2 < R := hk2
  -- `M` lies in the smooth range and above `Mj j > 1`
  obtain ⟨h8Lt_lt, h8jt_lt, h1Mj, hMj_le_Pj, hPj_le_P, hP13_le_Mj⟩ := hMjb' j (by omega) hjL
  have hM1 : 1 < M := lt_of_lt_of_le h1Mj hMj
  have hMpos : 0 < M := by linarith only [hM1]
  have hlogMpos : 0 < Real.log M := Real.log_pos hM1
  have hM_le_P : M ≤ P := le_trans hMP hPj_le_P
  have hP13_le_M : P ^ ((1 : ℝ) / 3) ≤ M := le_trans hP13_le_Mj hMj
  -- `ν = log R / log M`
  let ν : ℝ := Real.log R / Real.log M
  have hνpos : 0 < ν := div_pos hlogRpos hlogMpos
  have hη_le_ν : η ≤ ν := by
    dsimp only [ν]
    rw [hlogR_eq, le_div_iff₀ hlogMpos]
    have hlogM_le_logP : Real.log M ≤ Real.log P := Real.log_le_log hMpos hM_le_P
    exact mul_le_mul_of_nonneg_left hlogM_le_logP hη0.le
  -- `Mj` is increasing in its index
  have hMj_eq : ∀ i : ℕ, 1 ≤ i → i ≤ L →
      Mj i = P ^ (α ^ (L - i) - (h : ℝ) * η * (1 - α ^ (L - i))) := by
    intro i hi1 hiL
    rw [hMjdef i, hR]
    have h1 : (P ^ η) ^ (-(h : ℝ) * (1 - α ^ (L - i)))
        = P ^ (η * (-(h : ℝ) * (1 - α ^ (L - i)))) := by
      rw [← Real.rpow_mul hP0.le]
    rw [h1, ← Real.rpow_add hP0]
    congr 1
    ring
  have hMj1_le_Mjj : Mj 1 ≤ Mj j := by
    have hA1 : α ^ (L - 1) ≤ α ^ (L - j) := by
      apply pow_le_pow_of_le_one hαpos'.le hαlt1'.le
      omega
    have hEmono : α ^ (L - 1) - (h : ℝ) * η * (1 - α ^ (L - 1))
        ≤ α ^ (L - j) - (h : ℝ) * η * (1 - α ^ (L - j)) := by
      have hprod : (h : ℝ) * η * (1 - α ^ (L - j)) ≤ (h : ℝ) * η * (1 - α ^ (L - 1)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity : (0 : ℝ) ≤ (h : ℝ) * η)
        linarith only [hA1]
      linarith only [hA1, hprod]
    rw [hMj_eq 1 (by norm_num) hL1, hMj_eq j (by omega) hjL]
    exact Real.rpow_le_rpow_of_exponent_le hP1.le hEmono
  have hMj1_le_M : Mj 1 ≤ M := le_trans hMj1_le_Mjj hMj
  have h1Mj1 : 1 < Mj 1 := (hMjb' 1 (by norm_num) hL1).2.2.1
  have hlogMj1pos : 0 < Real.log (Mj 1) := Real.log_pos h1Mj1
  have hlogMj1_le_logM : Real.log (Mj 1) ≤ Real.log M :=
    Real.log_le_log (lt_trans zero_lt_one h1Mj1) hMj1_le_M
  have hν_le_η1 : ν ≤ η1 := by
    dsimp only [ν, η1]
    exact div_le_div_of_nonneg_left hlogRpos.le hlogMj1pos hlogMj1_le_logM
  have hν_le_3η : ν ≤ 3 * η := le_trans hν_le_η1 hη1_le_3η
  -- Ford Lemma 2.3: `|C(M,R)| ≤ M (2ν)^{1/ν}`
  have hcardM : ((VKSmoothSet M R).card : ℝ) ≤ M * (2 * ν) ^ (1 / ν) :=
    smooth_card_le_nu h hh51 hη0 hη_le_ν hη2 hν_le_3η hMpos hR1 rfl hR3
  -- Apply Ford Lemma 4.1 with `s = t j`, `r = h`, `η = ν`, `P = M`
  have h41hyp : VKLemma41Hyp k h t (t * j) h ν M R := by
    refine ⟨by omega, hhk, htk, ?_, le_rfl, hhk, ?_, ?_, hk2', ?_⟩
    · have h1 : t * 2 ≤ t * j := Nat.mul_le_mul_left t hj2
      omega
    · have h := h8jt_lt
      rw [Nat.mul_comm j t] at h
      exact lt_of_lt_of_le h hMj
    · dsimp only [ν]
      rw [Real.rpow_def_of_pos hMpos]
      have hmul : Real.log M * (Real.log R / Real.log M) = Real.log R := by
        field_simp
      rw [hmul, Real.exp_log hRpos]
    · exact hcard M hP13_le_M hM_le_P
  have h41 := vk_lemma41 k h t (t * j) h ν M R h41hyp
  -- ## The A-branch
  let sr : ℝ := (t : ℝ) * (j : ℝ)
  let X : ℝ := (8 * sr) ^ 2 * (8 * Real.exp 1 * (t : ℝ) ^ 2) ^ (2 / ν)
  let f_j : ℝ := (j : ℝ) - ((j : ℝ) - 1) / (h : ℝ) - (h : ℝ) * (1 - α ^ j)
  let E_j : ℝ := 2 * (j : ℝ) * (t : ℝ) - ((t : ℝ) / 2) * ((h : ℝ) + (k : ℝ)) + VKDelta h t j
  let T : ℝ := (10 * η) ^ ((t : ℝ) * (j : ℝ) / η1) * CL *
      (Real.exp 2 * R) ^ ((t : ℝ) / 2 * (j : ℝ) * ((j : ℝ) - 1)) * M ^ E_j
  have hsr_cast : (((t * j : ℕ)) : ℝ) = sr := by dsimp [sr]; push_cast; ring
  have hsr_sub : sr - (t : ℝ) = (t : ℝ) * ((j : ℝ) - 1) := by dsimp [sr]; ring
  have hj2r : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
  have hs_sub_nonneg : 0 ≤ sr - (t : ℝ) := by
    rw [hsr_sub]
    exact mul_nonneg htpos.le (by linarith only [hj2r])
  have hEsub : sr + (sr - (t : ℝ)) / (h : ℝ) = E_j - (t : ℝ) * f_j := by
    have h := E_j_sub_f k h t j (by omega : 1 ≤ h) htk
    rw [hsr_sub]
    dsimp [sr, E_j, f_j]
    exact h
  have hν_le_2h : ν ≤ 2 / (h : ℝ) := by
    have h1 : 3 * η ≤ 2 / (h : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hη2 (by norm_num : (0 : ℝ) ≤ 3)
      have heq : 3 * (2 / (3 * (h : ℝ))) = 2 / (h : ℝ) := by
        field_simp
        ring
      linarith only [hm, heq]
    linarith only [h1, hν_le_3η]
  have hCLpos : 0 < CL := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have hkpow1 : (1 : ℝ) ≤ (k : ℝ) ^ t := one_le_pow₀ hk1
    linarith only [hkpow1, hk_le_CL]
  have hAdef : VKLemma41A k h t (t * j) h ν M R
      = ((X * M ^ (1 / (h : ℝ))) ^ (sr - (t : ℝ))) * (k : ℝ) ^ (t : ℝ) *
          ((VKSmoothSet M R).card : ℝ) ^ sr := by
    unfold VKLemma41A
    rw [hsr_cast]
  -- keyA: `X ≤ k^{4/ν - 1}`
  have hkeyA := (vk42_numerics).1 k h t j ν hk hhk htk h6t hj2 (by omega : j ≤ h / 2)
    hνpos hν_le_2h
  have hjt_cast : (((j * t : ℕ)) : ℝ) = sr := by dsimp [sr]; push_cast; ring
  rw [hjt_cast] at hkeyA
  have hXle : X ≤ (k : ℝ) ^ (4 / ν - 1) := by
    have hkA : (k : ℝ) * X ≤ (k : ℝ) ^ (4 / ν) := by
      calc (k : ℝ) * X = ((k : ℝ) * (8 * sr) ^ 2) * (8 * Real.exp 1 * (t : ℝ) ^ 2) ^ (2 / ν) := by
            dsimp [X]; ring
        _ ≤ (k : ℝ) ^ (4 / ν) := hkeyA
    rw [Real.rpow_sub hkpos, Real.rpow_one]
    rw [le_div_iff₀ hkpos]
    rw [mul_comm X (k : ℝ)]
    exact hkA
  have hXnonneg : 0 ≤ X := by
    dsimp [X]
    apply mul_nonneg
    · positivity
    · exact Real.rpow_nonneg (by positivity) _
  have hMpow_nonneg : 0 ≤ M ^ (1 / (h : ℝ)) := Real.rpow_nonneg hMpos.le _
  -- (2ν)^{t/ν} ≤ (10η)^{t/η1} from keyB
  have hkeyB := (vk42_numerics).2.1 k h t η ν η1 hk hhk htk h6t hη0 hη2 ht1 hh51
    hνpos hη_le_ν hν_le_η1 hη1_pos (by rw [div_le_one hη1_pos]; exact hη_le_η1) hratio
  have hkpow_ge1 : (1 : ℝ) ≤ 4 * (k : ℝ) ^ (2 * (t : ℝ) * (1 / ((h : ℝ) * ν) + 1)) := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have hexp : 0 ≤ 2 * (t : ℝ) * (1 / ((h : ℝ) * ν) + 1) := by positivity
    have h1 : (1 : ℝ) ≤ (k : ℝ) ^ (2 * (t : ℝ) * (1 / ((h : ℝ) * ν) + 1)) :=
      Real.one_le_rpow hk1 hexp
    linarith only [h1]
  have h2ν_le : (2 * ν) ^ ((t : ℝ) / ν) ≤ (10 * η) ^ ((t : ℝ) / η1) := by
    calc (2 * ν) ^ ((t : ℝ) / ν) = 1 * (2 * ν) ^ ((t : ℝ) / ν) := by ring
      _ ≤ (4 * (k : ℝ) ^ (2 * (t : ℝ) * (1 / ((h : ℝ) * ν) + 1))) * (2 * ν) ^ ((t : ℝ) / ν) := by
          exact mul_le_mul_of_nonneg_right hkpow_ge1 (Real.rpow_nonneg (by positivity) _)
      _ ≤ (10 * η) ^ ((t : ℝ) / η1) := hkeyB
  have hνchain : (2 * ν) ^ (sr / ν) ≤ (10 * η) ^ (sr / η1) := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 * ν) _)
      h2ν_le (by positivity : (0 : ℝ) ≤ (j : ℝ))
    have hL : ((2 * ν) ^ ((t : ℝ) / ν)) ^ (j : ℝ) = (2 * ν) ^ (sr / ν) := by
      rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * ν)]
      congr 1
      dsimp [sr]
      field_simp [hνpos.ne']
    have hR : ((10 * η) ^ ((t : ℝ) / η1)) ^ (j : ℝ) = (10 * η) ^ (sr / η1) := by
      rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 10 * η)]
      congr 1
      dsimp [sr]
      field_simp [hη1_pos.ne']
    rw [hL, hR] at hpow
    exact hpow
  -- exponent of `k`: `(4/ν - 1)(sr-t) + t = 4(sr-t)/ν - t(j-2) ≤ 4(sr-t)/ν`
  have hkexp_step : ((4 / ν - 1) * (sr - (t : ℝ))) + (t : ℝ) ≤ 4 * (sr - (t : ℝ)) / ν := by
    have h1 : ((4 / ν - 1) * (sr - (t : ℝ))) + (t : ℝ)
        = 4 * (sr - (t : ℝ)) / ν - (t : ℝ) * ((j : ℝ) - 2) := by
      rw [hsr_sub]; field_simp [hνpos.ne']; ring
    rw [h1]
    have h2 : 0 ≤ (t : ℝ) * ((j : ℝ) - 2) := mul_nonneg htpos.le (by linarith only [hj2r])
    linarith only [h2]
  -- bound `M^{-t f_j}`
  have hfk := hfj' j hj2 hjL
  have hfk0 : 0 ≤ f_j := by simpa [f_j] using hfk.1
  have hfk_up : f_j ≤ ((j : ℝ) ^ 2 - (j : ℝ)) / (2 * (h : ℝ)) := by simpa [f_j] using hfk.2
  have htf_nonneg : 0 ≤ (t : ℝ) * f_j := mul_nonneg htpos.le hfk0
  have hAexp_range := hαrange' j (by omega) hjL
  have hAexp_pos : 0 < α ^ (L - j) := lt_of_lt_of_le (by norm_num) hAexp_range.1
  have hMpow_le : M ^ (-((t : ℝ) * f_j)) ≤ (Mj j) ^ (-((t : ℝ) * f_j)) :=
    Real.rpow_le_rpow_of_nonpos (lt_trans zero_lt_one h1Mj) hMj (by linarith only [htf_nonneg])
  have hMjpow : (Mj j) ^ (-((t : ℝ) * f_j))
      = P ^ (-((t : ℝ) * f_j) * α ^ (L - j)) *
          R ^ ((h : ℝ) * ((t : ℝ) * f_j) * (1 - α ^ (L - j))) := by
    rw [hMjdef j]
    rw [Real.mul_rpow (Real.rpow_nonneg hP0.le _) (Real.rpow_nonneg hRpos.le _)]
    rw [← Real.rpow_mul hP0.le, ← Real.rpow_mul hRpos.le]
    congr 1
    · ring
    · ring
  have hRexp_le : (h : ℝ) * ((t : ℝ) * f_j) * (1 - α ^ (L - j))
      ≤ (t : ℝ) / 2 * (j : ℝ) * ((j : ℝ) - 1) := by
    have hhle : (h : ℝ) * f_j ≤ ((j : ℝ) ^ 2 - (j : ℝ)) / 2 := by
      have hm := mul_le_mul_of_nonneg_left hfk_up hhpos.le
      have hsimp : (h : ℝ) * (((j : ℝ) ^ 2 - (j : ℝ)) / (2 * (h : ℝ)))
          = ((j : ℝ) ^ 2 - (j : ℝ)) / 2 := by field_simp; ring
      rw [hsimp] at hm
      exact hm
    have hA1 : 1 - α ^ (L - j) ≤ 1 := by linarith only [hAexp_range.1]
    have hhtf_nonneg : 0 ≤ (h : ℝ) * ((t : ℝ) * f_j) := by positivity
    calc (h : ℝ) * ((t : ℝ) * f_j) * (1 - α ^ (L - j))
        ≤ (h : ℝ) * ((t : ℝ) * f_j) * 1 := mul_le_mul_of_nonneg_left hA1 hhtf_nonneg
      _ = (t : ℝ) * ((h : ℝ) * f_j) := by ring
      _ ≤ (t : ℝ) * (((j : ℝ) ^ 2 - (j : ℝ)) / 2) :=
            mul_le_mul_of_nonneg_left hhle htpos.le
      _ = (t : ℝ) / 2 * (j : ℝ) * ((j : ℝ) - 1) := by ring
  have hRpow_le : R ^ ((h : ℝ) * ((t : ℝ) * f_j) * (1 - α ^ (L - j)))
      ≤ R ^ ((t : ℝ) / 2 * (j : ℝ) * ((j : ℝ) - 1)) :=
    Real.rpow_le_rpow_of_exponent_le hR1.le hRexp_le
  have hMjpow_le : (Mj j) ^ (-((t : ℝ) * f_j))
      ≤ P ^ (-((t : ℝ) * f_j) * α ^ (L - j)) *
          R ^ ((t : ℝ) / 2 * (j : ℝ) * ((j : ℝ) - 1)) := by
    rw [hMjpow]
    exact mul_le_mul_of_nonneg_left hRpow_le (Real.rpow_nonneg hP0.le _)
  have hMneg_le : M ^ (-((t : ℝ) * f_j))
      ≤ P ^ (-((t : ℝ) * f_j) * α ^ (L - j)) *
          R ^ ((t : ℝ) / 2 * (j : ℝ) * ((j : ℝ) - 1)) :=
    le_trans hMpow_le hMjpow_le
  -- `1/ν ≤ α^{L-j}/η`
  have hlogM_le_A : Real.log M ≤ α ^ (L - j) * Real.log P := by
    have hlogPj : Real.log (Pj j) = α ^ (L - j) * Real.log P := by
      rw [hPjdef j, Real.log_rpow hP0]
    rw [← hlogPj]
    exact Real.log_le_log hMpos hMP
  have hν_ge : η / α ^ (L - j) ≤ ν := by
    dsimp only [ν]
    rw [hlogR_eq, div_le_div_iff₀ hAexp_pos hlogMpos]
    have hm := mul_le_mul_of_nonneg_left hlogM_le_A hη0.le
    calc η * Real.log M ≤ η * (α ^ (L - j) * Real.log P) := hm
      _ = η * Real.log P * α ^ (L - j) := by ring
  have hνinv_le : 1 / ν ≤ α ^ (L - j) / η := by
    have h1 := one_div_le_one_div_of_le (div_pos hη0 hAexp_pos) hν_ge
    have h2 : 1 / (η / α ^ (L - j)) = α ^ (L - j) / η := by field_simp
    linarith only [h1, h2]
  have hkexp_le : 4 * (sr - (t : ℝ)) / ν ≤ 4 * (sr - (t : ℝ)) * α ^ (L - j) / η := by
    have hm := mul_le_mul_of_nonneg_left hνinv_le
      (by positivity : (0 : ℝ) ≤ 4 * (sr - (t : ℝ)))
    calc 4 * (sr - (t : ℝ)) / ν = 4 * (sr - (t : ℝ)) * (1 / ν) := by ring
      _ ≤ 4 * (sr - (t : ℝ)) * (α ^ (L - j) / η) := hm
      _ = 4 * (sr - (t : ℝ)) * α ^ (L - j) / η := by ring
  have hkpow_le : (k : ℝ) ^ (4 * (sr - (t : ℝ)) / ν)
      ≤ (k : ℝ) ^ (4 * (sr - (t : ℝ)) * α ^ (L - j) / η) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ k)) hkexp_le
  -- combine `k` and `P` powers into `exp (t * VKE)`
  have hkP_exp : (k : ℝ) ^ (4 * (sr - (t : ℝ)) * α ^ (L - j) / η) *
      P ^ (-((t : ℝ) * f_j) * α ^ (L - j)) = Real.exp ((t : ℝ) * VKE k h L j η P) := by
    rw [Real.rpow_def_of_pos hkpos, Real.rpow_def_of_pos hP0, ← Real.exp_add]
    congr 1
    have hcastL : (L : ℝ) - (j : ℝ) = ((L - j : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : j ≤ L)]
    rw [VKE, hcastL, Real.rpow_natCast]
    have hαpow : (VKAlpha h) ^ (L - j) = α ^ (L - j) := by rw [hαdef]
    rw [hαpow]
    dsimp [f_j, sr]
    rw [hsr_sub]
    field_simp [hη0.ne', hhpos.ne']
    ring
  have hA_bound : VKLemma41A k h t (t * j) h ν M R ≤ T := by
    have hMfacE : 0 ≤ M ^ E_j := Real.rpow_nonneg hMpos.le _
    have hETnonneg : 0 ≤ (10 * η) ^ (sr / η1) := Real.rpow_nonneg (by positivity) _
    have hstep1 : (X * M ^ (1 / (h : ℝ))) ^ (sr - (t : ℝ))
        ≤ (k : ℝ) ^ ((4 / ν - 1) * (sr - (t : ℝ))) * M ^ ((sr - (t : ℝ)) / (h : ℝ)) := by
      rw [Real.mul_rpow hXnonneg hMpow_nonneg]
      have h1 : X ^ (sr - (t : ℝ)) ≤ ((k : ℝ) ^ (4 / ν - 1)) ^ (sr - (t : ℝ)) :=
        Real.rpow_le_rpow hXnonneg hXle hs_sub_nonneg
      have h1' : ((k : ℝ) ^ (4 / ν - 1)) ^ (sr - (t : ℝ)) =
          (k : ℝ) ^ ((4 / ν - 1) * (sr - (t : ℝ))) := by
        rw [← Real.rpow_mul hkpos.le]
      have h1'' : X ^ (sr - (t : ℝ)) ≤ (k : ℝ) ^ ((4 / ν - 1) * (sr - (t : ℝ))) := by
        rw [← h1']
        exact h1
      have hMrew : (M ^ (1 / (h : ℝ))) ^ (sr - (t : ℝ)) = M ^ ((sr - (t : ℝ)) / (h : ℝ)) := by
        rw [← Real.rpow_mul hMpos.le]
        congr 1
        ring
      rw [hMrew]
      exact mul_le_mul_of_nonneg_right h1'' (Real.rpow_nonneg hMpos.le _)
    have hcardpow : ((VKSmoothSet M R).card : ℝ) ^ sr ≤ M ^ sr * (2 * ν) ^ (sr / ν) := by
      have h1 : ((VKSmoothSet M R).card : ℝ) ^ sr ≤ (M * (2 * ν) ^ (1 / ν)) ^ sr :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hcardM (by dsimp [sr]; positivity)
      have h2 : (M * (2 * ν) ^ (1 / ν)) ^ sr = M ^ sr * ((2 * ν) ^ (1 / ν)) ^ sr := by
        rw [Real.mul_rpow hMpos.le (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 * ν) _)]
      have h3 : ((2 * ν) ^ (1 / ν)) ^ sr = (2 * ν) ^ (sr / ν) := by
        rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * ν)]
        congr 1
        field_simp [hνpos.ne']
      calc
        ((VKSmoothSet M R).card : ℝ) ^ sr ≤ (M * (2 * ν) ^ (1 / ν)) ^ sr := h1
        _ = M ^ sr * ((2 * ν) ^ (1 / ν)) ^ sr := h2
        _ = M ^ sr * (2 * ν) ^ (sr / ν) := by rw [h3]
    have hA1 : VKLemma41A k h t (t * j) h ν M R
        ≤ ((k : ℝ) ^ ((4 / ν - 1) * (sr - (t : ℝ))) * M ^ ((sr - (t : ℝ)) / (h : ℝ))) *
            (k : ℝ) ^ (t : ℝ) * (M ^ sr * (2 * ν) ^ (sr / ν)) := by
      rw [hAdef]
      exact mul_le_mul
        (mul_le_mul hstep1 le_rfl (by positivity) (by positivity))
        hcardpow (by positivity) (by positivity)
    have hkcombine : (k : ℝ) ^ ((4 / ν - 1) * (sr - (t : ℝ))) * (k : ℝ) ^ (t : ℝ)
        = (k : ℝ) ^ ((4 / ν - 1) * (sr - (t : ℝ)) + (t : ℝ)) := by
      rw [← Real.rpow_add hkpos]
    have hkstep : (k : ℝ) ^ ((4 / ν - 1) * (sr - (t : ℝ)) + (t : ℝ))
        ≤ (k : ℝ) ^ (4 * (sr - (t : ℝ)) / ν) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ k)) hkexp_step
    have hMsplit : M ^ (sr + (sr - (t : ℝ)) / (h : ℝ)) = M ^ E_j * M ^ (-((t : ℝ) * f_j)) := by
      rw [← Real.rpow_add hMpos]
      rw [hEsub]
      ring_nf
    have hA2 : VKLemma41A k h t (t * j) h ν M R
        ≤ (10 * η) ^ (sr / η1) * (k : ℝ) ^ (4 * (sr - (t : ℝ)) / ν) * M ^ E_j *
            M ^ (-((t : ℝ) * f_j)) := by
      calc
        VKLemma41A k h t (t * j) h ν M R
            ≤ ((k : ℝ) ^ ((4 / ν - 1) * (sr - (t : ℝ))) * M ^ ((sr - (t : ℝ)) / (h : ℝ))) *
                (k : ℝ) ^ (t : ℝ) * (M ^ sr * (2 * ν) ^ (sr / ν)) := hA1
        _ = ((k : ℝ) ^ ((4 / ν - 1) * (sr - (t : ℝ))) * (k : ℝ) ^ (t : ℝ)) *
              (M ^ sr * M ^ ((sr - (t : ℝ)) / (h : ℝ))) * (2 * ν) ^ (sr / ν) := by ring
        _ = (k : ℝ) ^ ((4 / ν - 1) * (sr - (t : ℝ)) + (t : ℝ)) *
              M ^ (sr + (sr - (t : ℝ)) / (h : ℝ)) * (2 * ν) ^ (sr / ν) := by
            rw [hkcombine, ← Real.rpow_add hMpos]
        _ ≤ (k : ℝ) ^ (4 * (sr - (t : ℝ)) / ν) * M ^ (sr + (sr - (t : ℝ)) / (h : ℝ)) *
              (10 * η) ^ (sr / η1) := by
            have hMpos' : 0 ≤ M ^ (sr + (sr - (t : ℝ)) / (h : ℝ)) := Real.rpow_nonneg hMpos.le _
            have h1 : (k : ℝ) ^ ((4 / ν - 1) * (sr - (t : ℝ)) + (t : ℝ)) *
                M ^ (sr + (sr - (t : ℝ)) / (h : ℝ)) ≤
                (k : ℝ) ^ (4 * (sr - (t : ℝ)) / ν) * M ^ (sr + (sr - (t : ℝ)) / (h : ℝ)) :=
              mul_le_mul_of_nonneg_right hkstep hMpos'
            exact mul_le_mul h1 hνchain (Real.rpow_nonneg (by positivity) _)
              (mul_nonneg (Real.rpow_nonneg hkpos.le _) hMpos')
        _ = (10 * η) ^ (sr / η1) * (k : ℝ) ^ (4 * (sr - (t : ℝ)) / ν) * M ^ E_j *
              M ^ (-((t : ℝ) * f_j)) := by
            rw [hMsplit]
            ring
    calc
      VKLemma41A k h t (t * j) h ν M R
          ≤ (10 * η) ^ (sr / η1) * (k : ℝ) ^ (4 * (sr - (t : ℝ)) / ν) * M ^ E_j *
              M ^ (-((t : ℝ) * f_j)) := hA2
      _ ≤ (10 * η) ^ (sr / η1) * (k : ℝ) ^ (4 * (sr - (t : ℝ)) * α ^ (L - j) / η) * M ^ E_j *
            (P ^ (-((t : ℝ) * f_j) * α ^ (L - j)) *
              R ^ ((t : ℝ) / 2 * (j : ℝ) * ((j : ℝ) - 1))) := by
          have hkMle : (k : ℝ) ^ (4 * (sr - (t : ℝ)) / ν) * M ^ (-((t : ℝ) * f_j)) ≤
              (k : ℝ) ^ (4 * (sr - (t : ℝ)) * α ^ (L - j) / η) *
                (P ^ (-((t : ℝ) * f_j) * α ^ (L - j)) *
                  R ^ ((t : ℝ) / 2 * (j : ℝ) * ((j : ℝ) - 1))) :=
            mul_le_mul hkpow_le hMneg_le (Real.rpow_nonneg hMpos.le _) (Real.rpow_nonneg hkpos.le _)
          have hfac : 0 ≤ (10 * η) ^ (sr / η1) * M ^ E_j := mul_nonneg hETnonneg hMfacE
          calc
            (10 * η) ^ (sr / η1) * (k : ℝ) ^ (4 * (sr - (t : ℝ)) / ν) * M ^ E_j *
                M ^ (-((t : ℝ) * f_j))
                = ((10 * η) ^ (sr / η1) * M ^ E_j) *
                    ((k : ℝ) ^ (4 * (sr - (t : ℝ)) / ν) * M ^ (-((t : ℝ) * f_j))) := by ring
            _ ≤ ((10 * η) ^ (sr / η1) * M ^ E_j) *
                  ((k : ℝ) ^ (4 * (sr - (t : ℝ)) * α ^ (L - j) / η) *
                    (P ^ (-((t : ℝ) * f_j) * α ^ (L - j)) *
                      R ^ ((t : ℝ) / 2 * (j : ℝ) * ((j : ℝ) - 1)))) :=
                mul_le_mul_of_nonneg_left hkMle hfac
            _ = (10 * η) ^ (sr / η1) * (k : ℝ) ^ (4 * (sr - (t : ℝ)) * α ^ (L - j) / η) * M ^ E_j *
                  (P ^ (-((t : ℝ) * f_j) * α ^ (L - j)) *
                    R ^ ((t : ℝ) / 2 * (j : ℝ) * ((j : ℝ) - 1))) := by ring
      _ = (10 * η) ^ (sr / η1) * ((k : ℝ) ^ (4 * (sr - (t : ℝ)) * α ^ (L - j) / η) *
            P ^ (-((t : ℝ) * f_j) * α ^ (L - j))) * M ^ E_j *
            R ^ ((t : ℝ) / 2 * (j : ℝ) * ((j : ℝ) - 1)) := by ring
      _ = (10 * η) ^ (sr / η1) * Real.exp ((t : ℝ) * VKE k h L j η P) * M ^ E_j *
            R ^ ((t : ℝ) / 2 * (j : ℝ) * ((j : ℝ) - 1)) := by rw [hkP_exp]
      _ ≤ (10 * η) ^ (sr / η1) * CL * M ^ E_j *
            (Real.exp 2 * R) ^ ((t : ℝ) / 2 * (j : ℝ) * ((j : ℝ) - 1)) := by
          have hexp_le := hCL_exp' j hj2 hjL
          have hRfac : 0 ≤ R ^ ((t : ℝ) / 2 * (j : ℝ) * ((j : ℝ) - 1)) :=
            Real.rpow_nonneg hRpos.le _
          have hx_nonneg : 0 ≤ (t : ℝ) / 2 * (j : ℝ) * ((j : ℝ) - 1) := by
            apply mul_nonneg
            · apply mul_nonneg
              · positivity
              · positivity
            · linarith only [hj2r]
          have h2 : R ^ ((t : ℝ) / 2 * (j : ℝ) * ((j : ℝ) - 1))
              ≤ (Real.exp 2 * R) ^ ((t : ℝ) / 2 * (j : ℝ) * ((j : ℝ) - 1)) := by
            apply Real.rpow_le_rpow hRpos.le _ hx_nonneg
            have hexp1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
            have hexp2 : (1 : ℝ) < Real.exp 2 := by
              rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
              have hp : 0 < Real.exp 1 := Real.exp_pos 1
              nlinarith only [hexp1, hp]
            calc
              R = 1 * R := by ring
              _ ≤ Real.exp 2 * R := mul_le_mul_of_nonneg_right hexp2.le hRpos.le
          have hER : Real.exp ((t : ℝ) * VKE k h L j η P) *
              R ^ ((t : ℝ) / 2 * (j : ℝ) * ((j : ℝ) - 1)) ≤
              CL * (Real.exp 2 * R) ^ ((t : ℝ) / 2 * (j : ℝ) * ((j : ℝ) - 1)) :=
            mul_le_mul hexp_le h2 hRfac hCLpos.le
          have hfac : 0 ≤ (10 * η) ^ (sr / η1) * M ^ E_j := mul_nonneg hETnonneg hMfacE
          calc
            (10 * η) ^ (sr / η1) * Real.exp ((t : ℝ) * VKE k h L j η P) * M ^ E_j *
                R ^ ((t : ℝ) / 2 * (j : ℝ) * ((j : ℝ) - 1))
                = ((10 * η) ^ (sr / η1) * M ^ E_j) *
                    (Real.exp ((t : ℝ) * VKE k h L j η P) *
                      R ^ ((t : ℝ) / 2 * (j : ℝ) * ((j : ℝ) - 1))) := by ring
            _ ≤ ((10 * η) ^ (sr / η1) * M ^ E_j) *
                  (CL * (Real.exp 2 * R) ^ ((t : ℝ) / 2 * (j : ℝ) * ((j : ℝ) - 1))) :=
                mul_le_mul_of_nonneg_left hER hfac
            _ = (10 * η) ^ (sr / η1) * CL * M ^ E_j *
                  (Real.exp 2 * R) ^ ((t : ℝ) / 2 * (j : ℝ) * ((j : ℝ) - 1)) := by ring
      _ = T := by
          dsimp [T, sr]
          ring
  -- ## The B-branch
  let jm1 : ℝ := ((j - 1 : ℕ) : ℝ)
  have hjm1_eq : jm1 = (j : ℝ) - 1 := by
    dsimp [jm1]
    rw [Nat.cast_sub (by omega : 1 ≤ j)]
    norm_num
  have hjm1_pos : 0 < jm1 := by
    rw [hjm1_eq]
    linarith only [hj2r]
  have ht_le_tj : t ≤ t * j := by
    have h1 : t * 1 ≤ t * j := Nat.mul_le_mul_left t (by omega : 1 ≤ j)
    simpa using h1
  have hsub_nat : t * j - t = t * (j - 1) := by
    have hj' : j = (j - 1) + 1 := by omega
    conv_lhs => rw [hj']
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hExp_eq : 2 * (((t * j : ℕ)) : ℝ) - 2 * (t : ℝ) = 2 * (t : ℝ) * ((j : ℝ) - 1) := by
    rw [hsr_cast]
    dsimp [sr]
    ring
  let E : ℝ := -1 + (h : ℝ) * (1 - α ^ (j - 1)) / (2 * ((j : ℝ) - 1))
  let den : ℝ := 2 * (t : ℝ) * ((j : ℝ) - 1)
  let κ : ℝ := 1 / den
  let Qpref : ℝ := (10 * η) ^ ((t : ℝ) * jm1 / η1) * CL *
      (Real.exp 2 * R) ^ ((t : ℝ) / 2 * jm1 * (jm1 - 1))
  let Ejm1 : ℝ := 2 * jm1 * (t : ℝ) - ((t : ℝ) / 2) * ((h : ℝ) + (k : ℝ)) + VKDelta h t (j - 1)
  let S : ℝ := ∑ q ∈ Finset.Ioc ⌊M ^ ((1 : ℝ) / (h : ℝ))⌋₊ ⌊M ^ ((1 : ℝ) / (h : ℝ)) * R⌋₊,
      (VKIncompleteCount (t * (j - 1)) k h (VKSmoothSet (M / (q : ℝ)) R) : ℝ) ^ κ
  have hjm1_ne : jm1 ≠ 0 := hjm1_pos.ne'
  have hden_pos : 0 < den := by
    dsimp [den]
    have hjm1r : 0 < (j : ℝ) - 1 := by linarith only [hj2r]
    exact mul_pos (mul_pos (by norm_num) htpos) hjm1r
  have hden_ne : den ≠ 0 := hden_pos.ne'
  have hκpos : 0 < κ := by
    dsimp [κ]
    positivity
  have hκnonneg : 0 ≤ κ := hκpos.le
  have hBdef : VKLemma41B k h t (t * j) h ν M R
      = 4 * (k : ℝ) ^ (2 * (t : ℝ) * (1 / ((h : ℝ) * ν) + 1)) *
          ((VKSmoothSet M R).card : ℝ) ^ (t : ℝ) * S ^ den := by
    unfold VKLemma41B
    rw [hsub_nat, hExp_eq]
    have hzero : (((h : ℝ) - (h : ℝ)) * ((h : ℝ) - (h : ℝ) + 1) / 2) = 0 := by ring
    simp only [hzero, Real.rpow_zero, mul_one]
    rfl
  have hBfactor : 4 * (k : ℝ) ^ (2 * (t : ℝ) * (1 / ((h : ℝ) * ν) + 1)) *
      ((VKSmoothSet M R).card : ℝ) ^ (t : ℝ) ≤
      M ^ (t : ℝ) * (10 * η) ^ ((t : ℝ) / η1) := by
    have hcard_t : ((VKSmoothSet M R).card : ℝ) ^ (t : ℝ) ≤
        M ^ (t : ℝ) * (2 * ν) ^ ((t : ℝ) / ν) := by
      have h1 : ((VKSmoothSet M R).card : ℝ) ^ (t : ℝ) ≤
          (M * (2 * ν) ^ (1 / ν)) ^ (t : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hcardM (by positivity)
      have h2 : (M * (2 * ν) ^ (1 / ν)) ^ (t : ℝ) =
          M ^ (t : ℝ) * ((2 * ν) ^ (1 / ν)) ^ (t : ℝ) := by
        rw [Real.mul_rpow hMpos.le (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 * ν) _)]
      have h3 : ((2 * ν) ^ (1 / ν)) ^ (t : ℝ) = (2 * ν) ^ ((t : ℝ) / ν) := by
        rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * ν)]
        congr 1
        field_simp [hνpos.ne']
      rw [h2, h3] at h1
      exact h1
    have hkA_nonneg : 0 ≤ 4 * (k : ℝ) ^ (2 * (t : ℝ) * (1 / ((h : ℝ) * ν) + 1)) :=
      mul_nonneg (by norm_num) (Real.rpow_nonneg hkpos.le _)
    calc 4 * (k : ℝ) ^ (2 * (t : ℝ) * (1 / ((h : ℝ) * ν) + 1)) *
          ((VKSmoothSet M R).card : ℝ) ^ (t : ℝ)
        ≤ 4 * (k : ℝ) ^ (2 * (t : ℝ) * (1 / ((h : ℝ) * ν) + 1)) *
            (M ^ (t : ℝ) * (2 * ν) ^ ((t : ℝ) / ν)) :=
          mul_le_mul_of_nonneg_left hcard_t hkA_nonneg
      _ = M ^ (t : ℝ) * (4 * (k : ℝ) ^ (2 * (t : ℝ) * (1 / ((h : ℝ) * ν) + 1)) *
            (2 * ν) ^ ((t : ℝ) / ν)) := by ring
      _ ≤ M ^ (t : ℝ) * (10 * η) ^ ((t : ℝ) / η1) :=
          mul_le_mul_of_nonneg_left hkeyB (Real.rpow_nonneg hMpos.le _)
  -- interval membership for the `q`-sum
  have hq_interval : ∀ q ∈ Finset.Ioc ⌊M ^ ((1 : ℝ) / (h : ℝ))⌋₊ ⌊M ^ ((1 : ℝ) / (h : ℝ)) * R⌋₊,
      Mj (j - 1) ≤ M / (q : ℝ) ∧ M / (q : ℝ) ≤ Pj (j - 1) ∧ 0 < (q : ℝ) := by
    intro q hq
    rw [Finset.mem_Ioc] at hq
    obtain ⟨hqa, hqb⟩ := hq
    set a0 : ℕ := ⌊M ^ ((1 : ℝ) / (h : ℝ))⌋₊ with ha0
    have hXpos : 0 < M ^ ((1 : ℝ) / (h : ℝ)) := Real.rpow_pos_of_pos hMpos _
    have hXge1 : 1 ≤ M ^ ((1 : ℝ) / (h : ℝ)) :=
      Real.one_le_rpow (le_of_lt hM1) (by positivity)
    have ha0_ge1 : 1 ≤ a0 := Nat.le_floor (by simpa using hXge1)
    have hq2 : 2 ≤ q := by omega
    have hqpos : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    have hq_gt : M ^ ((1 : ℝ) / (h : ℝ)) < (q : ℝ) := by
      have hlt : M ^ ((1 : ℝ) / (h : ℝ)) < (a0 : ℝ) + 1 := by
        simpa [a0] using Nat.lt_floor_add_one (M ^ ((1 : ℝ) / (h : ℝ)))
      have hle : (a0 : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast (show a0 + 1 ≤ q by omega)
      linarith only [hlt, hle]
    have hq_le : (q : ℝ) ≤ M ^ ((1 : ℝ) / (h : ℝ)) * R := by
      have hb : (⌊M ^ ((1 : ℝ) / (h : ℝ)) * R⌋₊ : ℝ) ≤
          M ^ ((1 : ℝ) / (h : ℝ)) * R := Nat.floor_le (by positivity)
      have hqb' : (q : ℝ) ≤ ⌊M ^ ((1 : ℝ) / (h : ℝ)) * R⌋₊ := by exact_mod_cast hqb
      linarith only [hb, hqb']
    have hαv : α = 1 - 1 / (h : ℝ) := rfl
    have hMdiv : M / M ^ ((1 : ℝ) / (h : ℝ)) = M ^ α := by
      calc M / M ^ ((1 : ℝ) / (h : ℝ)) = M ^ (1 : ℝ) / M ^ ((1 : ℝ) / (h : ℝ)) := by
            rw [Real.rpow_one]
        _ = M ^ ((1 : ℝ) - (1 : ℝ) / (h : ℝ)) := by rw [← Real.rpow_sub hMpos]
        _ = M ^ α := by rw [hαv]
    have hMB_eq : M / (M ^ ((1 : ℝ) / (h : ℝ)) * R) = M ^ α / R := by
      rw [← div_div, hMdiv]
    have hlow : Mj (j - 1) ≤ M / (q : ℝ) := by
      have h1 : M / (M ^ ((1 : ℝ) / (h : ℝ)) * R) ≤ M / (q : ℝ) :=
        div_le_div_of_nonneg_left hMpos.le hqpos hq_le
      have h2 : (Mj j) ^ α ≤ M ^ α :=
        Real.rpow_le_rpow (by linarith) hMj hαpos'.le
      have h3 : (Mj j) ^ α / R = Mj (j - 1) := (hident' j hj2 hjL).2
      calc Mj (j - 1) = (Mj j) ^ α / R := h3.symm
        _ ≤ M ^ α / R := div_le_div_of_nonneg_right h2 hRpos.le
        _ = M / (M ^ ((1 : ℝ) / (h : ℝ)) * R) := hMB_eq.symm
        _ ≤ M / (q : ℝ) := h1
    have hup : M / (q : ℝ) ≤ Pj (j - 1) := by
      have h1 : M / (q : ℝ) ≤ M / M ^ ((1 : ℝ) / (h : ℝ)) :=
        div_le_div_of_nonneg_left hMpos.le hXpos (le_of_lt hq_gt)
      have h2 : M ^ α ≤ (Pj j) ^ α := Real.rpow_le_rpow hMpos.le hMP hαpos'.le
      have h3 : (Pj j) ^ α = Pj (j - 1) := (hident' j hj2 hjL).1
      calc M / (q : ℝ) ≤ M / M ^ ((1 : ℝ) / (h : ℝ)) := h1
        _ = M ^ α := hMdiv
        _ ≤ (Pj j) ^ α := h2
        _ = Pj (j - 1) := h3
    exact ⟨hlow, hup, hqpos⟩
  -- bounds on `E`
  have hj2h : 2 * j ≤ h := by omega
  have hjh : (j : ℝ) ≤ (h : ℝ) / 2 := by
    have h1 : ((2 * j : ℕ) : ℝ) ≤ (h : ℝ) := by exact_mod_cast hj2h
    push_cast at h1
    linarith only [h1]
  have hErange : -(5 / 8 : ℝ) ≤ E ∧ E ≤ -(1 / 2 : ℝ) := by
    have hEr := E_range h j hh2 hj2 hjh (hpow_sq h hh2) (hone_sub h hh2)
    have hαv : α = VKAlpha h := hαdef
    simpa [E, hαv] using hEr
  have hEjm1_rel : Ejm1 = -den * E := by
    have hEj := E_jm1_eq k h t j htk hh2 hj2
    have hαv : α = VKAlpha h := hαdef
    calc Ejm1 = -(2 * ((t : ℝ) * ((j : ℝ) - 1)) * E) := by
          simpa [Ejm1, jm1, E, hαv] using hEj
      _ = -den * E := by
          dsimp [den]
          ring
  have hQpref_nonneg : 0 ≤ Qpref := by
    dsimp [Qpref]
    apply mul_nonneg
    · apply mul_nonneg
      · exact Real.rpow_nonneg (by positivity) _
      · exact hCLpos.le
    · exact Real.rpow_nonneg (by positivity) _
  -- pointwise estimate for the summands
  have hterm : ∀ q ∈ Finset.Ioc ⌊M ^ ((1 : ℝ) / (h : ℝ))⌋₊ ⌊M ^ ((1 : ℝ) / (h : ℝ)) * R⌋₊,
      (VKIncompleteCount (t * (j - 1)) k h (VKSmoothSet (M / (q : ℝ)) R) : ℝ) ^ κ
        ≤ (Qpref ^ κ * M ^ (-E)) * (q : ℝ) ^ E := by
    intro q hq
    obtain ⟨hlo, hup, hqpos⟩ := hq_interval q hq
    have hIH := ih (M / (q : ℝ)) hlo hup
    have hIH' : (VKIncompleteCount (t * (j - 1)) k h (VKSmoothSet (M / (q : ℝ)) R) : ℝ)
        ≤ Qpref * (M / (q : ℝ)) ^ Ejm1 := by
      simpa [Qpref, Ejm1, jm1] using hIH
    have h1 : (VKIncompleteCount (t * (j - 1)) k h (VKSmoothSet (M / (q : ℝ)) R) : ℝ) ^ κ
        ≤ (Qpref * (M / (q : ℝ)) ^ Ejm1) ^ κ :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hIH' hκnonneg
    have h2 : (Qpref * (M / (q : ℝ)) ^ Ejm1) ^ κ =
        Qpref ^ κ * ((M / (q : ℝ)) ^ Ejm1) ^ κ :=
      Real.mul_rpow hQpref_nonneg (Real.rpow_nonneg (div_nonneg hMpos.le hqpos.le) _)
    have hMq_nonneg : 0 ≤ M / (q : ℝ) := div_nonneg hMpos.le hqpos.le
    have h3 : ((M / (q : ℝ)) ^ Ejm1) ^ κ = M ^ (-E) * (q : ℝ) ^ E := by
      rw [← Real.rpow_mul hMq_nonneg]
      have hexp : Ejm1 * κ = -E := by
        rw [hEjm1_rel]
        dsimp [κ]
        field_simp [hden_ne]
        ring
      rw [hexp, Real.div_rpow hMpos.le hqpos.le, Real.rpow_neg hqpos.le E, div_inv_eq_mul]
    calc (VKIncompleteCount (t * (j - 1)) k h (VKSmoothSet (M / (q : ℝ)) R) : ℝ) ^ κ
        ≤ (Qpref * (M / (q : ℝ)) ^ Ejm1) ^ κ := h1
      _ = Qpref ^ κ * ((M / (q : ℝ)) ^ Ejm1) ^ κ := h2
      _ = Qpref ^ κ * (M ^ (-E) * (q : ℝ) ^ E) := by rw [h3]
      _ = (Qpref ^ κ * M ^ (-E)) * (q : ℝ) ^ E := by ring
  have hS_nonneg : 0 ≤ S := by
    dsimp [S]
    exact Finset.sum_nonneg (fun q hq => Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hsum_le : S ≤
      Qpref ^ κ * M ^ (-E) * (Real.exp 1 * R ^ ((1 : ℝ) / 2) * M ^ ((E + 1) / (h : ℝ))) := by
    have hsum1 : S ≤ ∑ q ∈ Finset.Ioc ⌊M ^ ((1 : ℝ) / (h : ℝ))⌋₊
        ⌊M ^ ((1 : ℝ) / (h : ℝ)) * R⌋₊, (Qpref ^ κ * M ^ (-E)) * (q : ℝ) ^ E := by
      dsimp [S]
      exact Finset.sum_le_sum hterm
    have hsum2 : (∑ q ∈ Finset.Ioc ⌊M ^ ((1 : ℝ) / (h : ℝ))⌋₊
        ⌊M ^ ((1 : ℝ) / (h : ℝ)) * R⌋₊, (Qpref ^ κ * M ^ (-E)) * (q : ℝ) ^ E) =
        (Qpref ^ κ * M ^ (-E)) * ∑ q ∈ Finset.Ioc ⌊M ^ ((1 : ℝ) / (h : ℝ))⌋₊
          ⌊M ^ ((1 : ℝ) / (h : ℝ)) * R⌋₊, (q : ℝ) ^ E := by
      rw [Finset.mul_sum]
    have hsum3 := vk42_sum h j M R E (by omega) hj2 (le_of_lt hM1) (le_of_lt hR1)
      hErange.1 hErange.2
    have hc_nonneg : 0 ≤ Qpref ^ κ * M ^ (-E) :=
      mul_nonneg (Real.rpow_nonneg hQpref_nonneg _) (Real.rpow_nonneg hMpos.le _)
    calc S ≤ ∑ q ∈ Finset.Ioc ⌊M ^ ((1 : ℝ) / (h : ℝ))⌋₊
          ⌊M ^ ((1 : ℝ) / (h : ℝ)) * R⌋₊, (Qpref ^ κ * M ^ (-E)) * (q : ℝ) ^ E := hsum1
      _ = (Qpref ^ κ * M ^ (-E)) * ∑ q ∈ Finset.Ioc ⌊M ^ ((1 : ℝ) / (h : ℝ))⌋₊
            ⌊M ^ ((1 : ℝ) / (h : ℝ)) * R⌋₊, (q : ℝ) ^ E := hsum2
      _ ≤ (Qpref ^ κ * M ^ (-E)) *
            (Real.exp 1 * R ^ ((1 : ℝ) / 2) * M ^ ((E + 1) / (h : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum3 hc_nonneg
      _ = Qpref ^ κ * M ^ (-E) * (Real.exp 1 * R ^ ((1 : ℝ) / 2) * M ^ ((E + 1) / (h : ℝ))) := by
          ring
  have hS_pow_le : S ^ den ≤
      (Qpref ^ κ * M ^ (-E) * (Real.exp 1 * R ^ ((1 : ℝ) / 2) * M ^ ((E + 1) / (h : ℝ)))) ^ den :=
    Real.rpow_le_rpow hS_nonneg hsum_le hden_pos.le
  have hQpref_pos : 0 < Qpref := by
    dsimp [Qpref]
    have hA : 0 < (10 * η) ^ ((t : ℝ) * jm1 / η1) :=
      Real.rpow_pos_of_pos (by positivity) _
    have hC : 0 < (Real.exp 2 * R) ^ ((t : ℝ) / 2 * jm1 * (jm1 - 1)) :=
      Real.rpow_pos_of_pos (by positivity) _
    exact mul_pos (mul_pos hA hCLpos) hC
  have hWval : (Qpref ^ (1 / den) * M ^ (-E) *
      (Real.exp 1 * R ^ ((1 : ℝ) / 2) * M ^ ((E + 1) / (h : ℝ)))) ^ den
      = Qpref * M ^ (-E * den) * (Real.exp 2 * R) ^ (den / 2) *
          M ^ (den * ((E + 1) / (h : ℝ))) :=
    B_pow_generic den Qpref M R E (h : ℝ) hQpref_pos hMpos hRpos hden_pos hhpos
  have hEjm1'_eq : -E * den = Ejm1 := by
    rw [hEjm1_rel]; ring
  have hden_half : den / 2 = (t : ℝ) * ((j : ℝ) - 1) := by
    dsimp [den]; ring
  have hWval' : (Qpref ^ κ * M ^ (-E) *
      (Real.exp 1 * R ^ ((1 : ℝ) / 2) * M ^ ((E + 1) / (h : ℝ)))) ^ den
      = Qpref * M ^ Ejm1 * (Real.exp 2 * R) ^ ((t : ℝ) * ((j : ℝ) - 1)) *
          M ^ (den * ((E + 1) / (h : ℝ))) := by
    have h1 : (1 : ℝ) / den = κ := rfl
    rw [h1, hEjm1'_eq, hden_half] at hWval
    exact hWval
  have hMexp_final : (t : ℝ) + Ejm1 + den * ((E + 1) / (h : ℝ)) = E_j := by
    have hBm := B_M_exponent k h t j htk hh2 hj2
    have hEform : E = -1 + (h : ℝ) * (1 - (VKAlpha h) ^ (j - 1)) / (2 * ((j : ℝ) - 1)) := by
      dsimp [E]
    have hBm' : (t : ℝ) + 2 * (t : ℝ) * ((j : ℝ) - 1) * (-E + (E + 1) / (h : ℝ)) = E_j := by
      rw [hEform]
      convert hBm using 2 <;> ring
    rw [hEjm1_rel]
    dsimp [den]
    have halg : (t : ℝ) + -(2 * (t : ℝ) * ((j : ℝ) - 1)) * E +
        2 * (t : ℝ) * ((j : ℝ) - 1) * ((E + 1) / (h : ℝ))
        = (t : ℝ) + 2 * (t : ℝ) * ((j : ℝ) - 1) * (-E + (E + 1) / (h : ℝ)) := by ring
    rw [halg]
    exact hBm'
  have h10exp_final : (t : ℝ) / η1 + (t : ℝ) * jm1 / η1 = (t : ℝ) * (j : ℝ) / η1 := by
    rw [hjm1_eq]
    field_simp [hη1_pos.ne']
    ring
  have hRexp_final : (t : ℝ) * ((j : ℝ) - 1) + (t : ℝ) / 2 * jm1 * (jm1 - 1)
      = (t : ℝ) / 2 * (j : ℝ) * ((j : ℝ) - 1) := by
    rw [hjm1_eq]
    ring
  have hB_bound : VKLemma41B k h t (t * j) h ν M R ≤ T := by
    have hMfacA : 0 ≤ M ^ (t : ℝ) * (10 * η) ^ ((t : ℝ) / η1) :=
      mul_nonneg (Real.rpow_nonneg hMpos.le _) (Real.rpow_nonneg (by positivity) _)
    have hStep1 : VKLemma41B k h t (t * j) h ν M R
        ≤ (M ^ (t : ℝ) * (10 * η) ^ ((t : ℝ) / η1)) * S ^ den := by
      rw [hBdef]
      exact mul_le_mul_of_nonneg_right hBfactor (Real.rpow_nonneg hS_nonneg _)
    have hStep2 : (M ^ (t : ℝ) * (10 * η) ^ ((t : ℝ) / η1)) * S ^ den
        ≤ (M ^ (t : ℝ) * (10 * η) ^ ((t : ℝ) / η1)) *
            (Qpref ^ κ * M ^ (-E) *
              (Real.exp 1 * R ^ ((1 : ℝ) / 2) * M ^ ((E + 1) / (h : ℝ)))) ^ den :=
      mul_le_mul_of_nonneg_left hS_pow_le hMfacA
    have hStep3 : (M ^ (t : ℝ) * (10 * η) ^ ((t : ℝ) / η1)) *
        (Qpref ^ κ * M ^ (-E) *
          (Real.exp 1 * R ^ ((1 : ℝ) / 2) * M ^ ((E + 1) / (h : ℝ)))) ^ den
        = M ^ (t : ℝ) * (10 * η) ^ ((t : ℝ) / η1) * (Qpref * M ^ Ejm1 *
            (Real.exp 2 * R) ^ ((t : ℝ) * ((j : ℝ) - 1)) *
              M ^ (den * ((E + 1) / (h : ℝ)))) := by
      rw [hWval']
    have hStep4 : M ^ (t : ℝ) * (10 * η) ^ ((t : ℝ) / η1) * (Qpref * M ^ Ejm1 *
            (Real.exp 2 * R) ^ ((t : ℝ) * ((j : ℝ) - 1)) *
              M ^ (den * ((E + 1) / (h : ℝ))))
        = T := by
      dsimp only [T, E_j]
      rw [show Qpref = (10 * η) ^ ((t : ℝ) * jm1 / η1) * CL *
          (Real.exp 2 * R) ^ ((t : ℝ) / 2 * jm1 * (jm1 - 1)) from rfl, hjm1_eq]
      have h10 : (10 * η) ^ ((t : ℝ) / η1) * (10 * η) ^ ((t : ℝ) * ((j : ℝ) - 1) / η1)
          = (10 * η) ^ ((t : ℝ) * (j : ℝ) / η1) := by
        rw [← Real.rpow_add (by positivity : (0 : ℝ) < 10 * η)]
        congr 1
        ring
      have hRR : (Real.exp 2 * R) ^ ((t : ℝ) * ((j : ℝ) - 1)) *
          (Real.exp 2 * R) ^ ((t : ℝ) / 2 * ((j : ℝ) - 1) * (((j : ℝ) - 1) - 1))
          = (Real.exp 2 * R) ^ ((t : ℝ) / 2 * (j : ℝ) * ((j : ℝ) - 1)) := by
        rw [← Real.rpow_add (by positivity : (0 : ℝ) < Real.exp 2 * R)]
        congr 1
        ring
      have hMexp : M ^ (t : ℝ) * M ^ Ejm1 * M ^ (den * ((E + 1) / (h : ℝ)))
          = M ^ (2 * (j : ℝ) * (t : ℝ) - ((t : ℝ) / 2) * ((h : ℝ) + (k : ℝ)) +
              VKDelta h t j) := by
        rw [← Real.rpow_add hMpos, ← Real.rpow_add hMpos, hMexp_final]
      calc M ^ (t : ℝ) * (10 * η) ^ ((t : ℝ) / η1) *
              (((10 * η) ^ ((t : ℝ) * ((j : ℝ) - 1) / η1) * CL *
                (Real.exp 2 * R) ^ ((t : ℝ) / 2 * ((j : ℝ) - 1) * (((j : ℝ) - 1) - 1))) *
                M ^ Ejm1 * (Real.exp 2 * R) ^ ((t : ℝ) * ((j : ℝ) - 1)) *
                M ^ (den * ((E + 1) / (h : ℝ))))
          = (10 * η) ^ ((t : ℝ) / η1) * ((10 * η) ^ ((t : ℝ) * ((j : ℝ) - 1) / η1)) * CL *
              ((Real.exp 2 * R) ^ ((t : ℝ) * ((j : ℝ) - 1)) *
                (Real.exp 2 * R) ^ ((t : ℝ) / 2 * ((j : ℝ) - 1) * (((j : ℝ) - 1) - 1))) *
              (M ^ (t : ℝ) * M ^ Ejm1 * M ^ (den * ((E + 1) / (h : ℝ)))) := by ring
        _ = (10 * η) ^ ((t : ℝ) * (j : ℝ) / η1) * CL *
              (Real.exp 2 * R) ^ ((t : ℝ) / 2 * (j : ℝ) * ((j : ℝ) - 1)) *
              M ^ (2 * (j : ℝ) * (t : ℝ) - ((t : ℝ) / 2) * ((h : ℝ) + (k : ℝ)) +
                VKDelta h t j) := by
            rw [h10, hRR, hMexp]
    calc VKLemma41B k h t (t * j) h ν M R
        ≤ (M ^ (t : ℝ) * (10 * η) ^ ((t : ℝ) / η1)) * S ^ den := hStep1
      _ ≤ (M ^ (t : ℝ) * (10 * η) ^ ((t : ℝ) / η1)) *
            (Qpref ^ κ * M ^ (-E) *
              (Real.exp 1 * R ^ ((1 : ℝ) / 2) * M ^ ((E + 1) / (h : ℝ)))) ^ den := hStep2
      _ = M ^ (t : ℝ) * (10 * η) ^ ((t : ℝ) / η1) * (Qpref * M ^ Ejm1 *
            (Real.exp 2 * R) ^ ((t : ℝ) * ((j : ℝ) - 1)) *
              M ^ (den * ((E + 1) / (h : ℝ)))) := hStep3
      _ = T := hStep4

  have hmax : VKLemma41A k h t (t * j) h ν M R ⊔ VKLemma41B k h t (t * j) h ν M R ≤ T :=
    max_le hA_bound hB_bound
  exact le_trans h41 hmax


end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
