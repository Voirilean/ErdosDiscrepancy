import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.VKIntegralAux.Section3Defs

set_option maxHeartbeats 1600000

noncomputable section

open Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-!
# Uniform deficit decay `δ₀(k, r, Δ)` for `k ≥ 129`

This module proves `VKDeficitDecayStatement`, the uniform deficit decay estimate
replacing Ford, *Vinogradov's integral and bounds for the Riemann zeta function*
(Proc. LMS 85 (2002), arXiv:1910.08209), Lemma 3.6 and Appendix Program 1 for
all `k ≥ 129`.

For every `k ≥ 129` and `0.001 k² ≤ Δ ≤ 0.5 k²`, choosing `r = k` when `Δ ≤ k`
and `r = ⌊k - Δ/k + 1⌋₊` when `Δ > k` yields:
* `4 ≤ r ≤ k` and Ford's condition (3.11) `φ*(k, r, Δ) ≥ 1 / (k + 1)`;
* `j = VKJ k r Δ` satisfies `2 ≤ j`, `10 j ≤ 9 r`, and
  `(j - 1)(j - 2) ≤ 2Δ - (k - r)(k - r + 1)`;
* `Δ (1 - 2 / k) ≤ VKDelta0 k r Δ ≤ Δ (1 - 1 / k)`.
-/

/-- The uniform deficit decay statement of card `M02D6C2A1CAI`, valid for all
`k ≥ 129` and `0.001 k² ≤ Δ ≤ 0.5 k²`. -/
def VKDeficitDecayStatement : Prop :=
  ∀ (k : ℕ), 129 ≤ k →
    ∀ (Δ : ℝ), (0.001 : ℝ) * (k : ℝ) ^ 2 ≤ Δ → Δ ≤ (0.5 : ℝ) * (k : ℝ) ^ 2 →
      ∃ r : ℕ, 4 ≤ r ∧ r ≤ k ∧
        (1 : ℝ) / ((k : ℝ) + 1) ≤
          2 * (k : ℝ) / (2 * (r : ℝ) * (k : ℝ) + 2 * Δ -
            ((k - r : ℕ) : ℝ) * ((k - r + 1 : ℕ) : ℝ)) ∧
        2 ≤ VKJ k r Δ ∧
        10 * VKJ k r Δ ≤ 9 * r ∧
        ((VKJ k r Δ - 1 : ℕ) : ℝ) * ((VKJ k r Δ - 2 : ℕ) : ℝ) ≤
          2 * Δ - ((k - r : ℕ) : ℝ) * ((k - r + 1 : ℕ) : ℝ) ∧
        Δ * (1 - 2 / (k : ℝ)) ≤ VKDelta0 k r Δ ∧
        VKDelta0 k r Δ ≤ Δ * (1 - 1 / (k : ℝ))

section Helpers

private def vkY (k r : ℕ) (Δ : ℝ) : ℝ :=
  2 * Δ - ((k - r : ℕ) : ℝ) * ((k - r + 1 : ℕ) : ℝ)

private def vkPhiStar (k r : ℕ) (Δ : ℝ) : ℝ :=
  2 * (k : ℝ) / (2 * (r : ℝ) * (k : ℝ) + vkY k r Δ)

private lemma vk_poly_id {k r : ℕ} (hrk : r ≤ k) (Δ : ℝ) :
    (k : ℝ) ^ 2 + (k : ℝ) + (r : ℝ) ^ 2 - (r : ℝ) - 2 * Δ =
      2 * (r : ℝ) * (k : ℝ) - vkY k r Δ := by
  unfold vkY
  have hsub : ((k - r : ℕ) : ℝ) = (k : ℝ) - (r : ℝ) := Nat.cast_sub hrk
  have hsub1 : ((k - r + 1 : ℕ) : ℝ) = (k : ℝ) - (r : ℝ) + 1 := by
    push_cast [hsub]
    rfl
  rw [hsub, hsub1]
  ring

private lemma vkDelta0_eq {k r : ℕ} (hrk : r ≤ k) (Δ : ℝ)
    (hden : 0 < 2 * (r : ℝ) * (k : ℝ) + vkY k r Δ) :
    VKDelta0 k r Δ =
      Δ - 2 * (k : ℝ) * vkY k r Δ / (2 * (r : ℝ) * (k : ℝ) + vkY k r Δ) +
        (VKPhiRec k r Δ (VKJ k r Δ) (VKJ k r Δ - 1) - vkPhiStar k r Δ) / 2 *
          (2 * (r : ℝ) * (k : ℝ) - vkY k r Δ) := by
  unfold VKDelta0
  dsimp only
  set φ1 := VKPhiRec k r Δ (VKJ k r Δ) (VKJ k r Δ - 1)
  have hpoly := vk_poly_id hrk Δ
  have hden_ne : 2 * (r : ℝ) * (k : ℝ) + vkY k r Δ ≠ 0 := hden.ne'
  have hlin : Δ * (1 - φ1) - (k : ℝ) + φ1 / 2 * ((k : ℝ) ^ 2 + (k : ℝ) + (r : ℝ) ^ 2 - (r : ℝ)) =
      Δ - (k : ℝ) + φ1 / 2 * (2 * (r : ℝ) * (k : ℝ) - vkY k r Δ) := by
    have hpoly' : (k : ℝ) ^ 2 + (k : ℝ) + (r : ℝ) ^ 2 - (r : ℝ) =
        2 * (r : ℝ) * (k : ℝ) - vkY k r Δ + 2 * Δ := by
      linarith [hpoly]
    rw [hpoly']
    ring
  rw [hlin]
  unfold vkPhiStar
  field_simp [hden_ne]
  ring

private lemma vkPhiRec_step_sub {k r j n : ℕ} (hk : 0 < k) (hr : 0 < r) (hrk : r ≤ k) (Δ : ℝ)
    (hden : 0 < 2 * (r : ℝ) * (k : ℝ) + vkY k r Δ) :
    VKPhiRec k r Δ j (n + 1) - vkPhiStar k r Δ =
      ((2 * (r : ℝ) * (k : ℝ) - vkY k r Δ +
          ((j - (n + 1) : ℕ) : ℝ) ^ 2 - ((j - (n + 1) : ℕ) : ℝ)) /
        (4 * (k : ℝ) * (r : ℝ))) * (VKPhiRec k r Δ j n - vkPhiStar k r Δ) +
      ((((j - (n + 1) : ℕ) : ℝ) ^ 2 - ((j - (n + 1) : ℕ) : ℝ)) /
        (4 * (k : ℝ) * (r : ℝ))) * vkPhiStar k r Δ := by
  simp only [VKPhiRec]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden0 : 2 * (r : ℝ) * (k : ℝ) + vkY k r Δ ≠ 0 := hden.ne'
  have hpoly := vk_poly_id hrk Δ
  set J : ℝ := ((j - (n + 1) : ℕ) : ℝ)
  have hnum : (k : ℝ) ^ 2 + (k : ℝ) + (r : ℝ) ^ 2 - (r : ℝ) + J ^ 2 - J - 2 * Δ =
      2 * (r : ℝ) * (k : ℝ) - vkY k r Δ + J ^ 2 - J := by
    linarith [hpoly]
  rw [hnum]
  unfold vkPhiStar
  field_simp [hk0, hr0, hden0]
  ring

private lemma vkPhiRec_bounds {k r j : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) (hrk : r ≤ k)
    (hj : 2 ≤ j) (Δ : ℝ)
    (hy0 : 0 ≤ vkY k r Δ)
    (hpos : 0 ≤ 2 * (r : ℝ) * (k : ℝ) - vkY k r Δ)
    (hjy : ((j - 1 : ℕ) : ℝ) * ((j - 2 : ℕ) : ℝ) ≤ vkY k r Δ) :
    ∀ n : ℕ, n ≤ j - 1 →
      0 ≤ VKPhiRec k r Δ j n - vkPhiStar k r Δ ∧
        VKPhiRec k r Δ j n - vkPhiStar k r Δ ≤
          (1 / (r : ℝ) - vkPhiStar k r Δ) / (2 : ℝ) ^ n +
            vkPhiStar k r Δ / (4 * (k : ℝ) * (r : ℝ)) *
              (2 * ((j - n : ℕ) : ℝ) ^ 2 + 2 * ((j - n : ℕ) : ℝ) + 4) := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hden : 0 < 2 * (r : ℝ) * (k : ℝ) + vkY k r Δ := by nlinarith
  have hφstar_pos : 0 < vkPhiStar k r Δ := by
    unfold vkPhiStar
    exact div_pos (by positivity) hden
  intro n
  induction n with
  | zero =>
    intro _
    simp only [VKPhiRec, pow_zero, div_one, Nat.sub_zero]
    have hθ0_nonneg : 0 ≤ 1 / (r : ℝ) - vkPhiStar k r Δ := by
      unfold vkPhiStar
      rw [sub_nonneg, div_le_div_iff₀ hden hrR]
      nlinarith
    have hterm_nonneg :
        0 ≤ vkPhiStar k r Δ / (4 * (k : ℝ) * (r : ℝ)) *
          (2 * (j : ℝ) ^ 2 + 2 * (j : ℝ) + 4) := by
      positivity
    exact ⟨hθ0_nonneg, by linarith⟩
  | succ n ih =>
    intro hn
    have hn' : n ≤ j - 1 := by omega
    obtain ⟨hθ_nonneg, hθ_le⟩ := ih hn'
    have hstep := vkPhiRec_step_sub (j := j) (n := n) (show 0 < k by omega) (show 0 < r by omega) hrk Δ hden
    rw [hstep]
    set Jnat : ℕ := j - (n + 1)
    set J : ℝ := (Jnat : ℝ)
    have hJ_ge1 : 1 ≤ Jnat := by omega
    have hJ_le : Jnat ≤ j - 1 := by omega
    have hJ_succ : j - n = Jnat + 1 := by omega
    have hJ_ge1_R : (1 : ℝ) ≤ J := Nat.one_le_cast.mpr hJ_ge1
    have hJ_le_R : J ≤ ((j - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hJ_le
    have hJ2_nonneg : 0 ≤ J ^ 2 - J := by nlinarith
    have hJ2_le_y : J ^ 2 - J ≤ vkY k r Δ := by
      have hjm2 : ((j - 2 : ℕ) : ℝ) = ((j - 1 : ℕ) : ℝ) - 1 := by
        have h1 : j - 1 = (j - 2) + 1 := by omega
        have h2 : ((j - 1 : ℕ) : ℝ) = ((j - 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h1
        linarith
      have hprod : J ^ 2 - J ≤ ((j - 1 : ℕ) : ℝ) * ((j - 2 : ℕ) : ℝ) := by
        rw [hjm2]
        nlinarith
      linarith
    set c : ℝ := (2 * (r : ℝ) * (k : ℝ) - vkY k r Δ + J ^ 2 - J) / (4 * (k : ℝ) * (r : ℝ))
    have hc_nonneg : 0 ≤ c := by
      apply div_nonneg
      · linarith
      · positivity
    have hc_le_half : c ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    constructor
    · have h1 : 0 ≤ c * (VKPhiRec k r Δ j n - vkPhiStar k r Δ) := mul_nonneg hc_nonneg hθ_nonneg
      have h2 : 0 ≤ ((J ^ 2 - J) / (4 * (k : ℝ) * (r : ℝ))) * vkPhiStar k r Δ := by positivity
      linarith
    · have hmul : c * (VKPhiRec k r Δ j n - vkPhiStar k r Δ) ≤
          (1 / 2) * (VKPhiRec k r Δ j n - vkPhiStar k r Δ) :=
        mul_le_mul_of_nonneg_right hc_le_half hθ_nonneg
      have hjn_cast : ((j - n : ℕ) : ℝ) = J + 1 := by
        rw [hJ_succ]
        push_cast
        rfl
      rw [hjn_cast] at hθ_le
      have hcomb :
          (1 / 2) * ((1 / (r : ℝ) - vkPhiStar k r Δ) / (2 : ℝ) ^ n +
              vkPhiStar k r Δ / (4 * (k : ℝ) * (r : ℝ)) *
                (2 * (J + 1) ^ 2 + 2 * (J + 1) + 4)) +
            ((J ^ 2 - J) / (4 * (k : ℝ) * (r : ℝ))) * vkPhiStar k r Δ =
          (1 / (r : ℝ) - vkPhiStar k r Δ) / (2 : ℝ) ^ (n + 1) +
            vkPhiStar k r Δ / (4 * (k : ℝ) * (r : ℝ)) * (2 * J ^ 2 + 2 * J + 4) := by
        rw [pow_succ]
        ring
      linarith

private lemma vkJ_spec_of_exists {k r j0 : ℕ} (Δ : ℝ)
    (hj0_ge : 2 ≤ j0) (hj0_le : j0 ≤ 9 * r / 10)
    (hj0_y : ((j0 - 1 : ℕ) : ℝ) * ((j0 - 2 : ℕ) : ℝ) ≤ vkY k r Δ) :
    j0 ≤ VKJ k r Δ ∧
      2 ≤ VKJ k r Δ ∧
      10 * VKJ k r Δ ≤ 9 * r ∧
      ((VKJ k r Δ - 1 : ℕ) : ℝ) * ((VKJ k r Δ - 2 : ℕ) : ℝ) ≤ vkY k r Δ := by
  let P : ℕ → Prop := fun j =>
    2 ≤ j ∧ ((j - 1 : ℕ) : ℝ) * ((j - 2 : ℕ) : ℝ) ≤
      2 * Δ - ((k - r : ℕ) : ℝ) * ((k - r + 1 : ℕ) : ℝ)
  have hP0 : P j0 := ⟨hj0_ge, hj0_y⟩
  have hle : j0 ≤ Nat.findGreatest P (9 * r / 10) :=
    Nat.le_findGreatest hj0_le hP0
  have hbound : Nat.findGreatest P (9 * r / 10) ≤ 9 * r / 10 :=
    Nat.findGreatest_le _
  have hspec : P (Nat.findGreatest P (9 * r / 10)) :=
    Nat.findGreatest_spec (P := P) hj0_le hP0
  change j0 ≤ Nat.findGreatest P (9 * r / 10) ∧
    2 ≤ Nat.findGreatest P (9 * r / 10) ∧
    10 * Nat.findGreatest P (9 * r / 10) ≤ 9 * r ∧
    ((Nat.findGreatest P (9 * r / 10) - 1 : ℕ) : ℝ) *
      ((Nat.findGreatest P (9 * r / 10) - 2 : ℕ) : ℝ) ≤
      2 * Δ - ((k - r : ℕ) : ℝ) * ((k - r + 1 : ℕ) : ℝ)
  refine ⟨hle, by omega, by omega, hspec.2⟩

end Helpers

/-- Uniform deficit decay `δ₀(k, r, Δ)` for all `k ≥ 129` and
`0.001 k² ≤ Δ ≤ 0.5 k²` (replacing Ford Lemma 3.6 and Program 1). -/
theorem vk_deficit_decay : VKDeficitDecayStatement := by
  intro k hk Δ hΔ_lo hΔ_hi
  have hkR : (129 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  by_cases hsmall : Δ ≤ (k : ℝ)
  · -- Case 1: `Δ ≤ k`, take `r = k`.
    refine ⟨k, by omega, le_refl k, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- Condition (3.11)
      have hsub : k - k = 0 := Nat.sub_self k
      simp only [hsub, Nat.cast_zero, zero_add, Nat.cast_one, zero_mul, sub_zero]
      rw [div_le_div_iff₀ (by positivity) (by nlinarith)]
      nlinarith
    · -- `2 ≤ VKJ k k Δ`
      have hy : vkY k k Δ = 2 * Δ := by
        unfold vkY
        simp
      have hJ := vkJ_spec_of_exists (k := k) (r := k) (j0 := 2) Δ
        (le_refl 2) (by omega) (by rw [hy]; norm_num; nlinarith)
      exact hJ.2.1
    · -- `10 * VKJ k k Δ ≤ 9 * k`
      have hy : vkY k k Δ = 2 * Δ := by unfold vkY; simp
      have hJ := vkJ_spec_of_exists (k := k) (r := k) (j0 := 2) Δ
        (le_refl 2) (by omega) (by rw [hy]; norm_num; nlinarith)
      exact hJ.2.2.1
    · -- `(j - 1)(j - 2) ≤ 2Δ - (k-k)(k-k+1)`
      have hy : vkY k k Δ = 2 * Δ := by unfold vkY; simp
      have hJ := vkJ_spec_of_exists (k := k) (r := k) (j0 := 2) Δ
        (le_refl 2) (by omega) (by rw [hy]; norm_num; nlinarith)
      exact hJ.2.2.2
    · -- Lower bound: `Δ * (1 - 2 / k) ≤ VKDelta0 k k Δ`
      have hy : vkY k k Δ = 2 * Δ := by unfold vkY; simp
      have hΔ_pos : 0 < Δ := by nlinarith
      have hden : 0 < 2 * (k : ℝ) * (k : ℝ) + vkY k k Δ := by rw [hy]; nlinarith
      have hpos : 0 ≤ 2 * (k : ℝ) * (k : ℝ) - vkY k k Δ := by rw [hy]; nlinarith
      have hJ := vkJ_spec_of_exists (k := k) (r := k) (j0 := 2) Δ
        (le_refl 2) (by omega) (by rw [hy]; norm_num; nlinarith)
      have hθ := (vkPhiRec_bounds (show 1 ≤ k by omega) (show 1 ≤ k by omega) (le_refl k)
        hJ.2.1 Δ (by rw [hy]; linarith) hpos hJ.2.2.2 (VKJ k k Δ - 1) (le_refl _)).1
      rw [vkDelta0_eq (le_refl k) Δ hden]
      have hterm : 0 ≤ (VKPhiRec k k Δ (VKJ k k Δ) (VKJ k k Δ - 1) - vkPhiStar k k Δ) / 2 *
          (2 * (k : ℝ) * (k : ℝ) - vkY k k Δ) := by
        nlinarith
      have hmain : 2 * (k : ℝ) * vkY k k Δ / (2 * (k : ℝ) * (k : ℝ) + vkY k k Δ) ≤
          2 * Δ / (k : ℝ) := by
        rw [div_le_div_iff₀ hden hk_pos, hy]
        nlinarith
      have : Δ * (1 - 2 / (k : ℝ)) = Δ - 2 * Δ / (k : ℝ) := by ring
      linarith
    · -- Upper bound: `VKDelta0 k k Δ ≤ Δ * (1 - 1 / k)`
      have hy : vkY k k Δ = 2 * Δ := by unfold vkY; simp
      have hΔ_ge16 : (16 : ℝ) ≤ Δ := by nlinarith
      have hden : 0 < 2 * (k : ℝ) * (k : ℝ) + vkY k k Δ := by rw [hy]; nlinarith
      have hpos : 0 ≤ 2 * (k : ℝ) * (k : ℝ) - vkY k k Δ := by rw [hy]; nlinarith
      have hJ := vkJ_spec_of_exists (k := k) (r := k) (j0 := 2) Δ
        (le_refl 2) (by omega) (by rw [hy]; norm_num; nlinarith)
      have hθ_ub := (vkPhiRec_bounds (show 1 ≤ k by omega) (show 1 ≤ k by omega) (le_refl k)
        hJ.2.1 Δ (by rw [hy]; linarith) hpos hJ.2.2.2 (VKJ k k Δ - 1) (le_refl _)).2
      have hJsub : VKJ k k Δ - (VKJ k k Δ - 1) = 1 := by omega
      rw [hJsub] at hθ_ub
      have hpow2 : (2 : ℝ) ≤ (2 : ℝ) ^ (VKJ k k Δ - 1) := by
        have h1 : 1 ≤ VKJ k k Δ - 1 := by omega
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := by ring
          _ ≤ (2 : ℝ) ^ (VKJ k k Δ - 1) :=
              pow_le_pow_right₀ (by norm_num) h1
      have hθ0_eq : 1 / (k : ℝ) - vkPhiStar k k Δ = Δ / ((k : ℝ) * ((k : ℝ) ^ 2 + Δ)) := by
        unfold vkPhiStar
        rw [hy]
        have hk0 : (k : ℝ) ≠ 0 := hk_pos.ne'
        have hd0 : (k : ℝ) ^ 2 + Δ ≠ 0 := by nlinarith
        have hd2 : 2 * (k : ℝ) * (k : ℝ) + 2 * Δ ≠ 0 := by nlinarith
        field_simp [hk0, hd0, hd2]
        ring
      have hθ0_nonneg : 0 ≤ 1 / (k : ℝ) - vkPhiStar k k Δ := by
        rw [hθ0_eq]; positivity
      have hdiv_pow : (1 / (k : ℝ) - vkPhiStar k k Δ) / (2 : ℝ) ^ (VKJ k k Δ - 1) ≤
          (1 / (k : ℝ) - vkPhiStar k k Δ) / 2 :=
        div_le_div_of_nonneg_left hθ0_nonneg (by norm_num) hpow2
      have hφ_eq : vkPhiStar k k Δ / (4 * (k : ℝ) * (k : ℝ)) *
          (2 * ((1 : ℕ) : ℝ) ^ 2 + 2 * ((1 : ℕ) : ℝ) + 4) =
          2 / ((k : ℝ) * ((k : ℝ) ^ 2 + Δ)) := by
        unfold vkPhiStar
        rw [hy]
        have hk0 : (k : ℝ) ≠ 0 := hk_pos.ne'
        have hd0 : (k : ℝ) ^ 2 + Δ ≠ 0 := by nlinarith
        have hd2 : 2 * (k : ℝ) * (k : ℝ) + 2 * Δ ≠ 0 := by nlinarith
        push_cast
        field_simp [hk0, hd0, hd2]
        ring
      have hθ1_le : VKPhiRec k k Δ (VKJ k k Δ) (VKJ k k Δ - 1) - vkPhiStar k k Δ ≤
          Δ / ((k : ℝ) * ((k : ℝ) ^ 2 + Δ)) := by
        have h1 : (1 / (k : ℝ) - vkPhiStar k k Δ) / 2 +
            2 / ((k : ℝ) * ((k : ℝ) ^ 2 + Δ)) ≤
            Δ / ((k : ℝ) * ((k : ℝ) ^ 2 + Δ)) := by
          rw [hθ0_eq]
          have hd_pos : 0 < (k : ℝ) * ((k : ℝ) ^ 2 + Δ) := by nlinarith
          rw [div_div]
          have h2 : Δ / ((k : ℝ) * ((k : ℝ) ^ 2 + Δ) * 2) + 2 / ((k : ℝ) * ((k : ℝ) ^ 2 + Δ)) =
              (Δ / 2 + 2) / ((k : ℝ) * ((k : ℝ) ^ 2 + Δ)) := by
            field_simp [hd_pos.ne']
            ring
          rw [h2]
          exact div_le_div_of_nonneg_right (by linarith) hd_pos.le
        linarith
      rw [vkDelta0_eq (le_refl k) Δ hden]
      have hmul : (VKPhiRec k k Δ (VKJ k k Δ) (VKJ k k Δ - 1) - vkPhiStar k k Δ) / 2 *
          (2 * (k : ℝ) * (k : ℝ) - vkY k k Δ) ≤
          (Δ / ((k : ℝ) * ((k : ℝ) ^ 2 + Δ))) / 2 * (2 * (k : ℝ) * (k : ℝ) - vkY k k Δ) := by
        have : 0 ≤ (2 * (k : ℝ) * (k : ℝ) - vkY k k Δ) / 2 := by linarith
        nlinarith
      have hexact : Δ - 2 * (k : ℝ) * vkY k k Δ / (2 * (k : ℝ) * (k : ℝ) + vkY k k Δ) +
          (Δ / ((k : ℝ) * ((k : ℝ) ^ 2 + Δ))) / 2 * (2 * (k : ℝ) * (k : ℝ) - vkY k k Δ) =
          Δ * (1 - 1 / (k : ℝ)) := by
        rw [hy]
        have hk0 : (k : ℝ) ≠ 0 := hk_pos.ne'
        have hd0 : (k : ℝ) ^ 2 + Δ ≠ 0 := by nlinarith
        have hd2 : 2 * (k : ℝ) * (k : ℝ) + 2 * Δ ≠ 0 := by nlinarith
        field_simp [hk0, hd0, hd2]
        ring
      linarith
  · -- Case 2: `k < Δ ≤ 0.5 k²`, take `r = ⌊k - Δ/k + 1⌋₊`.
    push_neg at hsmall
    set r : ℕ := ⌊(k : ℝ) - Δ / (k : ℝ) + 1⌋₊ with hr_def
    have hΔ_div_le : Δ / (k : ℝ) ≤ (k : ℝ) / 2 := by
      rw [div_le_div_iff₀ hk_pos (by norm_num)]
      nlinarith
    have hΔ_div_gt1 : (1 : ℝ) < Δ / (k : ℝ) := by
      rw [lt_div_iff₀ hk_pos]
      linarith
    have harg_nonneg : 0 ≤ (k : ℝ) - Δ / (k : ℝ) + 1 := by linarith
    have hr_le_real : (r : ℝ) ≤ (k : ℝ) - Δ / (k : ℝ) + 1 := Nat.floor_le harg_nonneg
    have hr_gt_real : (k : ℝ) - Δ / (k : ℝ) < (r : ℝ) := by
      have := Nat.lt_floor_add_one ((k : ℝ) - Δ / (k : ℝ) + 1)
      rw [← hr_def] at this
      linarith
    have hr_ge_half : (k : ℝ) / 2 ≤ (r : ℝ) := by linarith
    have hr_ge_65 : 65 ≤ r := by
      have : (64 : ℝ) < (r : ℝ) := by linarith
      exact_mod_cast (show (64 : ℕ) < r by exact_mod_cast this)
    have hr_ge4 : 4 ≤ r := by omega
    have hr_le_k : r ≤ k := by
      have : (r : ℝ) < (k : ℝ) := by linarith
      exact le_of_lt (by exact_mod_cast this)
    have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
    -- Set `t = k - r`.
    set t : ℝ := ((k - r : ℕ) : ℝ)
    have ht_eq : t = (k : ℝ) - (r : ℝ) := Nat.cast_sub hr_le_k
    have ht_nonneg : 0 ≤ t := by positivity
    have ht_lt : t < Δ / (k : ℝ) := by linarith
    have ht_ge : Δ / (k : ℝ) - 1 ≤ t := by linarith
    have hkt_ge : Δ - (k : ℝ) ≤ (k : ℝ) * t := by
      have := mul_le_mul_of_nonneg_left ht_ge hk_pos.le
      have hmul : (k : ℝ) * (Δ / (k : ℝ) - 1) = Δ - (k : ℝ) := by
        field_simp [hk_pos.ne']
      linarith
    have hkt_lt : (k : ℝ) * t < Δ := by
      have := mul_lt_mul_of_pos_left ht_lt hk_pos
      have hmul : (k : ℝ) * (Δ / (k : ℝ)) = Δ := mul_div_cancel₀ Δ hk_pos.ne'
      linarith
    -- Bounds on `y = vkY k r Δ = 2Δ - t(t+1)`.
    have hy_eq : vkY k r Δ = 2 * Δ - t * (t + 1) := by
      unfold vkY
      have h1 : ((k - r + 1 : ℕ) : ℝ) = t + 1 := by push_cast; rfl
      rw [h1]
    have hy_le : vkY k r Δ ≤ 2 * Δ := by rw [hy_eq]; nlinarith
    have ht_sq_le : t ^ 2 ≤ 0.5 * Δ := by
      have h1 : (k : ℝ) ^ 2 * t ^ 2 ≤ Δ ^ 2 := by nlinarith
      nlinarith
    have hy_ge : 1.5 * Δ - Δ / (k : ℝ) ≤ vkY k r Δ := by
      rw [hy_eq]
      nlinarith
    have hy_ge_182 : (182 : ℝ) ≤ vkY k r Δ := by
      have : Δ / (k : ℝ) ≤ 0.5 * Δ / 64 := by
        rw [div_le_div_iff₀ hk_pos (by norm_num)]
        nlinarith
      nlinarith
    have hy_nonneg : 0 ≤ vkY k r Δ := by linarith
    have hden_pos : 0 < 2 * (r : ℝ) * (k : ℝ) + vkY k r Δ := by nlinarith
    have hden_le : 2 * (r : ℝ) * (k : ℝ) + vkY k r Δ ≤ 2 * (k : ℝ) * ((k : ℝ) + 1) := by
      rw [hy_eq]
      have : (r : ℝ) = (k : ℝ) - t := by linarith
      rw [this]
      nlinarith
    have hpos : 0 ≤ 2 * (r : ℝ) * (k : ℝ) - vkY k r Δ := by
      rw [← vk_poly_id hr_le_k Δ]
      nlinarith
    have hJ := vkJ_spec_of_exists (k := k) (r := r) (j0 := 15) Δ
      (by omega) (by omega) (by norm_num; linarith)
    refine ⟨r, hr_ge4, hr_le_k, ?_, hJ.2.1, hJ.2.2.1, hJ.2.2.2, ?_, ?_⟩
    · -- Condition (3.11)
      have : 2 * (r : ℝ) * (k : ℝ) + 2 * Δ - ((k - r : ℕ) : ℝ) * ((k - r + 1 : ℕ) : ℝ) =
          2 * (r : ℝ) * (k : ℝ) + vkY k r Δ := by
        unfold vkY; ring
      rw [this, div_le_div_iff₀ (by positivity) hden_pos]
      linarith
    · -- Lower bound: `Δ * (1 - 2 / k) ≤ VKDelta0 k r Δ`
      have hθ_nonneg := (vkPhiRec_bounds (show 1 ≤ k by omega) (show 1 ≤ r by omega) hr_le_k
        hJ.2.1 Δ hy_nonneg hpos hJ.2.2.2 (VKJ k r Δ - 1) (le_refl _)).1
      rw [vkDelta0_eq hr_le_k Δ hden_pos]
      have hterm : 0 ≤ (VKPhiRec k r Δ (VKJ k r Δ) (VKJ k r Δ - 1) - vkPhiStar k r Δ) / 2 *
          (2 * (r : ℝ) * (k : ℝ) - vkY k r Δ) :=
        mul_nonneg (div_nonneg hθ_nonneg (by norm_num)) hpos
      have hmain : 2 * (k : ℝ) * vkY k r Δ / (2 * (r : ℝ) * (k : ℝ) + vkY k r Δ) ≤
          2 * Δ / (k : ℝ) := by
        rw [div_le_div_iff₀ hden_pos hk_pos]
        have hpoly_id : Δ * (2 * (r : ℝ) * (k : ℝ) + vkY k r Δ) - (k : ℝ) ^ 2 * vkY k r Δ =
            ((k : ℝ) * t - Δ) ^ 2 + (Δ - t ^ 2) * Δ + ((k : ℝ) ^ 2 - Δ) * t := by
          rw [hy_eq]
          have : (r : ℝ) = (k : ℝ) - t := by linarith
          rw [this]
          ring
        have hge0 : 0 ≤ Δ * (2 * (r : ℝ) * (k : ℝ) + vkY k r Δ) - (k : ℝ) ^ 2 * vkY k r Δ := by
          rw [hpoly_id]
          have h1 : 0 ≤ ((k : ℝ) * t - Δ) ^ 2 := sq_nonneg _
          have h2 : 0 ≤ (Δ - t ^ 2) * Δ := mul_nonneg (by linarith) (by linarith)
          have h3 : 0 ≤ ((k : ℝ) ^ 2 - Δ) * t := mul_nonneg (by linarith) ht_nonneg
          linarith
        have hrew : 2 * (k : ℝ) * vkY k r Δ * (k : ℝ) = 2 * ((k : ℝ) ^ 2 * vkY k r Δ) := by ring
        linarith
      have : Δ * (1 - 2 / (k : ℝ)) = Δ - 2 * Δ / (k : ℝ) := by ring
      linarith
    · -- Upper bound: `VKDelta0 k r Δ ≤ Δ * (1 - 1 / k)`
      have hθ_ub := (vkPhiRec_bounds (show 1 ≤ k by omega) (show 1 ≤ r by omega) hr_le_k
        hJ.2.1 Δ hy_nonneg hpos hJ.2.2.2 (VKJ k r Δ - 1) (le_refl _)).2
      have hJsub : VKJ k r Δ - (VKJ k r Δ - 1) = 1 := by omega
      rw [hJsub] at hθ_ub
      have hpow14 : (16384 : ℝ) ≤ (2 : ℝ) ^ (VKJ k r Δ - 1) := by
        have h1 : 14 ≤ VKJ k r Δ - 1 := by omega
        calc (16384 : ℝ) = (2 : ℝ) ^ 14 := by norm_num
          _ ≤ (2 : ℝ) ^ (VKJ k r Δ - 1) := pow_le_pow_right₀ (by norm_num) h1
      have hθ0_eq : 1 / (r : ℝ) - vkPhiStar k r Δ =
          vkY k r Δ / ((r : ℝ) * (2 * (r : ℝ) * (k : ℝ) + vkY k r Δ)) := by
        unfold vkPhiStar
        field_simp [hr_pos.ne', hden_pos.ne']
        ring
      have hθ0_nonneg : 0 ≤ 1 / (r : ℝ) - vkPhiStar k r Δ := by
        rw [hθ0_eq]; positivity
      have hdiv_pow : (1 / (r : ℝ) - vkPhiStar k r Δ) / (2 : ℝ) ^ (VKJ k r Δ - 1) ≤
          (1 / (r : ℝ) - vkPhiStar k r Δ) / 16384 :=
        div_le_div_of_nonneg_left hθ0_nonneg (by norm_num) hpow14
      have hA_le : ((1 / (r : ℝ) - vkPhiStar k r Δ) / 16384) / 2 *
          (2 * (r : ℝ) * (k : ℝ) - vkY k r Δ) ≤ 0.01 * Δ / (k : ℝ) := by
        rw [hθ0_eq]
        have hfrac : (2 * (r : ℝ) * (k : ℝ) - vkY k r Δ) /
            (2 * (r : ℝ) * (k : ℝ) + vkY k r Δ) ≤ 1 := by
          rw [div_le_one hden_pos]
          linarith
        have hrew : (vkY k r Δ / ((r : ℝ) * (2 * (r : ℝ) * (k : ℝ) + vkY k r Δ)) / 16384) / 2 *
            (2 * (r : ℝ) * (k : ℝ) - vkY k r Δ) =
            (vkY k r Δ / (32768 * (r : ℝ))) *
              ((2 * (r : ℝ) * (k : ℝ) - vkY k r Δ) / (2 * (r : ℝ) * (k : ℝ) + vkY k r Δ)) := by
          rw [div_div, div_div, div_mul_eq_mul_div, div_mul_div_comm]
          congr 1
          ring
        rw [hrew]
        have h1 : (vkY k r Δ / (32768 * (r : ℝ))) *
            ((2 * (r : ℝ) * (k : ℝ) - vkY k r Δ) / (2 * (r : ℝ) * (k : ℝ) + vkY k r Δ)) ≤
            vkY k r Δ / (32768 * (r : ℝ)) := by
          simpa [mul_one] using
            mul_le_mul_of_nonneg_left hfrac (div_nonneg hy_nonneg (by positivity))
        have h2 : vkY k r Δ / (32768 * (r : ℝ)) ≤ 0.01 * Δ / (k : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hk_pos]
          have hΔ0 : 0 ≤ Δ := by linarith
          have h2a : vkY k r Δ * (k : ℝ) ≤ 2 * Δ * (k : ℝ) :=
            mul_le_mul_of_nonneg_right hy_le hk_pos.le
          have h2b : 0.01 * Δ * (32768 * ((k : ℝ) / 2)) ≤ 0.01 * Δ * (32768 * (r : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          have h2c : 2 * Δ * (k : ℝ) ≤ 0.01 * Δ * (32768 * ((k : ℝ) / 2)) := by
            have hΔk : 0 ≤ Δ * (k : ℝ) := mul_nonneg hΔ0 hk_pos.le
            linarith
          linarith
        linarith
      have hB_le : (vkPhiStar k r Δ / (4 * (k : ℝ) * (r : ℝ)) *
            (2 * ((1 : ℕ) : ℝ) ^ 2 + 2 * ((1 : ℕ) : ℝ) + 4)) / 2 *
          (2 * (r : ℝ) * (k : ℝ) - vkY k r Δ) ≤ 0.1 * Δ / (k : ℝ) := by
        unfold vkPhiStar
        push_cast
        have hfrac : (2 * (r : ℝ) * (k : ℝ) - vkY k r Δ) /
            (2 * (r : ℝ) * (k : ℝ) + vkY k r Δ) ≤ 1 := by
          rw [div_le_one hden_pos]
          linarith
        have hrew : (2 * (k : ℝ) / (2 * (r : ℝ) * (k : ℝ) + vkY k r Δ) / (4 * (k : ℝ) * (r : ℝ)) *
              (2 * (1 : ℝ) ^ 2 + 2 * (1 : ℝ) + 4)) / 2 *
            (2 * (r : ℝ) * (k : ℝ) - vkY k r Δ) =
            (2 / (r : ℝ)) *
              ((2 * (r : ℝ) * (k : ℝ) - vkY k r Δ) / (2 * (r : ℝ) * (k : ℝ) + vkY k r Δ)) := by
          field_simp [hk_pos.ne', hr_pos.ne', hden_pos.ne']
          ring
        rw [hrew]
        have h1 : (2 / (r : ℝ)) *
            ((2 * (r : ℝ) * (k : ℝ) - vkY k r Δ) / (2 * (r : ℝ) * (k : ℝ) + vkY k r Δ)) ≤
            2 / (r : ℝ) := by
          simpa [mul_one] using
            mul_le_mul_of_nonneg_left hfrac (div_nonneg (by norm_num) hr_pos.le)
        have h2 : 2 / (r : ℝ) ≤ 0.1 * Δ / (k : ℝ) := by
          rw [div_le_div_iff₀ hr_pos hk_pos]
          have h2a : 0.1 * (k : ℝ) * ((k : ℝ) / 2) ≤ 0.1 * Δ * (r : ℝ) :=
            mul_le_mul (by linarith) hr_ge_half (by positivity) (by linarith)
          have h2b : 2 * (k : ℝ) ≤ 0.1 * (k : ℝ) * ((k : ℝ) / 2) := by
            have h3 : (2 : ℝ) ≤ 0.05 * (k : ℝ) := by linarith
            have h4 := mul_le_mul_of_nonneg_right h3 hk_pos.le
            linarith
          linarith
        linarith
      have herr_le : (VKPhiRec k r Δ (VKJ k r Δ) (VKJ k r Δ - 1) - vkPhiStar k r Δ) / 2 *
          (2 * (r : ℝ) * (k : ℝ) - vkY k r Δ) ≤ 0.11 * Δ / (k : ℝ) := by
        have hsum_θ : VKPhiRec k r Δ (VKJ k r Δ) (VKJ k r Δ - 1) - vkPhiStar k r Δ ≤
            (1 / (r : ℝ) - vkPhiStar k r Δ) / 16384 +
              vkPhiStar k r Δ / (4 * (k : ℝ) * (r : ℝ)) *
                (2 * ((1 : ℕ) : ℝ) ^ 2 + 2 * ((1 : ℕ) : ℝ) + 4) := by
          linarith
        have h1 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsum_θ (by norm_num : (0 : ℝ) ≤ 2)) hpos
        have hadd : ((1 / (r : ℝ) - vkPhiStar k r Δ) / 16384 +
              vkPhiStar k r Δ / (4 * (k : ℝ) * (r : ℝ)) *
                (2 * ((1 : ℕ) : ℝ) ^ 2 + 2 * ((1 : ℕ) : ℝ) + 4)) / 2 *
            (2 * (r : ℝ) * (k : ℝ) - vkY k r Δ) =
            ((1 / (r : ℝ) - vkPhiStar k r Δ) / 16384) / 2 * (2 * (r : ℝ) * (k : ℝ) - vkY k r Δ) +
            (vkPhiStar k r Δ / (4 * (k : ℝ) * (r : ℝ)) *
              (2 * ((1 : ℕ) : ℝ) ^ 2 + 2 * ((1 : ℕ) : ℝ) + 4)) / 2 *
            (2 * (r : ℝ) * (k : ℝ) - vkY k r Δ) := by
          ring
        have hcoef : 0.01 * Δ / (k : ℝ) + 0.1 * Δ / (k : ℝ) = 0.11 * Δ / (k : ℝ) := by ring
        linarith
      have hmain_ge : 1.4 * Δ / (k : ℝ) ≤
          2 * (k : ℝ) * vkY k r Δ / (2 * (r : ℝ) * (k : ℝ) + vkY k r Δ) := by
        rw [div_le_div_iff₀ hk_pos hden_pos]
        have hΔ0 : 0 ≤ Δ := by linarith
        have h1 : 1.4 * Δ * (2 * (r : ℝ) * (k : ℝ) + vkY k r Δ) ≤
            1.4 * Δ * (2 * (k : ℝ) * ((k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hden_le (by positivity)
        have h2 : 1.4 * Δ * (2 * (k : ℝ) * ((k : ℝ) + 1)) ≤
            2 * (k : ℝ) * (1.5 * Δ - Δ / (k : ℝ)) * (k : ℝ) := by
          have hmul : 2 * (k : ℝ) * (1.5 * Δ - Δ / (k : ℝ)) * (k : ℝ) =
              3 * (k : ℝ) ^ 2 * Δ - 2 * (k : ℝ) * Δ := by
            field_simp [hk_pos.ne']
            ring
          rw [hmul]
          have hdiff : (3 * (k : ℝ) ^ 2 * Δ - 2 * (k : ℝ) * Δ) -
              1.4 * Δ * (2 * (k : ℝ) * ((k : ℝ) + 1)) =
              Δ * (k : ℝ) * (0.2 * (k : ℝ) - 4.8) := by
            ring
          have hpos_diff : 0 ≤ Δ * (k : ℝ) * (0.2 * (k : ℝ) - 4.8) :=
            mul_nonneg (mul_nonneg hΔ0 hk_pos.le) (by linarith)
          linarith
        have h3 : 2 * (k : ℝ) * (1.5 * Δ - Δ / (k : ℝ)) * (k : ℝ) ≤
            2 * (k : ℝ) * vkY k r Δ * (k : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy_ge (by positivity)) hk_pos.le
        linarith
      rw [vkDelta0_eq hr_le_k Δ hden_pos]
      have hsub_eq : Δ * (1 - 1 / (k : ℝ)) = Δ - Δ / (k : ℝ) := by ring
      have hcoef : 1.4 * Δ / (k : ℝ) - 0.11 * Δ / (k : ℝ) - Δ / (k : ℝ) =
          0.29 * (Δ / (k : ℝ)) := by ring
      have hΔk : 0 ≤ Δ / (k : ℝ) := div_nonneg (by linarith) hk_pos.le
      linarith

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
