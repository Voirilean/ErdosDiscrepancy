import Mathlib
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.VKIntegralAux.Section3Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.VKIntegralAux.NewtonBase
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.VKIntegralAux.PrimeDensity
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.VKIntegralAux.Lemma35Iteration
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.VKIntegralAux.DeficitDecay

set_option maxHeartbeats 1600000

noncomputable section

open scoped BigOperators
open Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-!
# Assembly of `VKVinogradovIntegralAuxStatement` (Ford Theorem 3, second part)

This module is the single sink of the `M02D6C2A1CA` split (card `M02D6C2A1CAJ`).
It assembles:
* `vk_primeDensity` (`PrimeDensity.lean`, card `M02D6C2A1CAD`),
* `vk_deficit_decay` (`DeficitDecay.lean`, card `M02D6C2A1CAI`), and
* `vk_lemma35_iteration` (`Lemma35Iteration.lean`, card `M02D6C2A1CAH`),
to prove `vk_vinogradov_integral_aux : VKVinogradovIntegralAuxStatement`:
there exist `ρ > 0`, `θ > 0`, `0 < η ≤ 0.001` such that for every `k ≥ 129`,
there exists `s ≤ ρ k²` with
`J_{s,k}(P) ≤ k^{θ k³} P^{2s - k(k+1)/2 + η k²}`
for all positive integers `P ≥ 1`.
-/

section Helpers

private lemma three_le_log_of_ge_129 {k : ℕ} (hk : 129 ≤ k) :
    (3 : ℝ) ≤ Real.log (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  rw [Real.le_log_iff_exp_le hk_pos]
  have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h3]
  have hpow : (Real.exp 1) ^ 3 ≤ (3 : ℝ) ^ 3 :=
    pow_le_pow_left₀ (Real.exp_pos 1).le he 3
  have hkR : (129 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  linarith [show (3 : ℝ) ^ 3 = 27 by norm_num]

private def vkStepR (k : ℕ) (hk : 129 ≤ k) (d : ℝ) : ℕ :=
  if h : (0.001 : ℝ) * (k : ℝ) ^ 2 ≤ d ∧ d ≤ (0.5 : ℝ) * (k : ℝ) ^ 2 then
    Classical.choose (vk_deficit_decay k hk d h.1 h.2)
  else k

private def vkDeltaSeq (k : ℕ) (hk : 129 ≤ k) : ℕ → ℝ
  | 0 => (1 / 2 : ℝ) * (k : ℝ) ^ 2 * (1 - 1 / (k : ℝ))
  | 1 => (1 / 2 : ℝ) * (k : ℝ) ^ 2 * (1 - 1 / (k : ℝ))
  | m + 2 =>
      VKDelta0 k (vkStepR k hk (vkDeltaSeq k hk (m + 1))) (vkDeltaSeq k hk (m + 1))

private def vkRSeq (k : ℕ) (hk : 129 ≤ k) (m : ℕ) : ℕ :=
  vkStepR k hk (vkDeltaSeq k hk m)

private lemma vkDeltaSeq_step (k : ℕ) (hk : 129 ≤ k) (m : ℕ) (hm : 1 ≤ m) :
    vkDeltaSeq k hk (m + 1) = VKDelta0 k (vkRSeq k hk m) (vkDeltaSeq k hk m) := by
  cases m with
  | zero => omega
  | succ m' => rfl

private lemma vkStepR_spec (k : ℕ) (hk : 129 ≤ k) (d : ℝ)
    (hlo : (0.001 : ℝ) * (k : ℝ) ^ 2 ≤ d) (hhi : d ≤ (0.5 : ℝ) * (k : ℝ) ^ 2) :
    let r := vkStepR k hk d
    4 ≤ r ∧ r ≤ k ∧
      (1 : ℝ) / ((k : ℝ) + 1) ≤
        2 * (k : ℝ) / (2 * (r : ℝ) * (k : ℝ) + 2 * d -
          ((k - r : ℕ) : ℝ) * ((k - r + 1 : ℕ) : ℝ)) ∧
      2 ≤ VKJ k r d ∧
      10 * VKJ k r d ≤ 9 * r ∧
      ((VKJ k r d - 1 : ℕ) : ℝ) * ((VKJ k r d - 2 : ℕ) : ℝ) ≤
        2 * d - ((k - r : ℕ) : ℝ) * ((k - r + 1 : ℕ) : ℝ) ∧
      d * (1 - 2 / (k : ℝ)) ≤ VKDelta0 k r d ∧
      VKDelta0 k r d ≤ d * (1 - 1 / (k : ℝ)) := by
  have h : (0.001 : ℝ) * (k : ℝ) ^ 2 ≤ d ∧ d ≤ (0.5 : ℝ) * (k : ℝ) ^ 2 := ⟨hlo, hhi⟩
  simpa only [vkStepR, dif_pos h] using
    Classical.choose_spec (vk_deficit_decay k hk d hlo hhi)

private lemma vkDeltaSeq_exists_small (k : ℕ) (hk : 129 ≤ k) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ 9 * k + 1 ∧
      vkDeltaSeq k hk m ≤ (0.001 : ℝ) * (k : ℝ) ^ 2 := by
  by_contra hno
  push_neg at hno
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have h1_sub_nonneg : (0 : ℝ) ≤ 1 - 1 / (k : ℝ) := by
    have : 1 / (k : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ k)) hk_pos.le
    linarith
  have h1_sub_le_one : 1 - 1 / (k : ℝ) ≤ 1 := by
    have : 0 ≤ 1 / (k : ℝ) := by positivity
    linarith
  have hind : ∀ m : ℕ, 1 ≤ m → m ≤ 9 * k + 1 →
      vkDeltaSeq k hk m ≤ (0.5 : ℝ) * (k : ℝ) ^ 2 * (1 - 1 / (k : ℝ)) ^ (m - 1) ∧
      vkDeltaSeq k hk m ≤ (0.5 : ℝ) * (k : ℝ) ^ 2 := by
    intro m
    induction m with
    | zero => intro h0; omega
    | succ m ih =>
      intro _ hm_le
      cases m with
      | zero =>
        simp only [Nat.zero_add, vkDeltaSeq, Nat.sub_self, pow_zero, mul_one]
        have h1 : (1 / 2 : ℝ) * (k : ℝ) ^ 2 * (1 - 1 / (k : ℝ)) ≤ (0.5 : ℝ) * (k : ℝ) ^ 2 := by
          have : (1 / 2 : ℝ) * (k : ℝ) ^ 2 * (1 - 1 / (k : ℝ)) ≤ (1 / 2 : ℝ) * (k : ℝ) ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left h1_sub_le_one (by positivity)
          linarith
        exact ⟨h1, h1⟩
      | succ m' =>
        set m := m' + 1
        have hm1 : 1 ≤ m := Nat.succ_pos m'
        have hm_le' : m ≤ 9 * k + 1 := by omega
        obtain ⟨hih_pow, hih_half⟩ := ih hm1 hm_le'
        have hlo : (0.001 : ℝ) * (k : ℝ) ^ 2 ≤ vkDeltaSeq k hk m := (hno m hm1 hm_le').le
        have hspec := vkStepR_spec k hk (vkDeltaSeq k hk m) hlo hih_half
        rw [vkDeltaSeq_step k hk m hm1]
        have hstep_le : VKDelta0 k (vkRSeq k hk m) (vkDeltaSeq k hk m) ≤
            vkDeltaSeq k hk m * (1 - 1 / (k : ℝ)) := hspec.2.2.2.2.2.2.2
        have hpow_bound : VKDelta0 k (vkRSeq k hk m) (vkDeltaSeq k hk m) ≤
            (0.5 : ℝ) * (k : ℝ) ^ 2 * (1 - 1 / (k : ℝ)) ^ (m + 1 - 1) := by
          calc VKDelta0 k (vkRSeq k hk m) (vkDeltaSeq k hk m)
              ≤ vkDeltaSeq k hk m * (1 - 1 / (k : ℝ)) := hstep_le
            _ ≤ ((0.5 : ℝ) * (k : ℝ) ^ 2 * (1 - 1 / (k : ℝ)) ^ (m - 1)) * (1 - 1 / (k : ℝ)) :=
                mul_le_mul_of_nonneg_right hih_pow h1_sub_nonneg
            _ = (0.5 : ℝ) * (k : ℝ) ^ 2 * ((1 - 1 / (k : ℝ)) ^ (m - 1) * (1 - 1 / (k : ℝ))) := by
                ring
            _ = (0.5 : ℝ) * (k : ℝ) ^ 2 * (1 - 1 / (k : ℝ)) ^ (m + 1 - 1) := by
                have hexp : m - 1 + 1 = m + 1 - 1 := by omega
                rw [← pow_succ, hexp]
        have hhalf_bound : VKDelta0 k (vkRSeq k hk m) (vkDeltaSeq k hk m) ≤
            (0.5 : ℝ) * (k : ℝ) ^ 2 := by
          have hpow_le1 : (1 - 1 / (k : ℝ)) ^ (m + 1 - 1) ≤ 1 :=
            pow_le_one₀ h1_sub_nonneg h1_sub_le_one
          calc VKDelta0 k (vkRSeq k hk m) (vkDeltaSeq k hk m)
              ≤ (0.5 : ℝ) * (k : ℝ) ^ 2 * (1 - 1 / (k : ℝ)) ^ (m + 1 - 1) := hpow_bound
            _ ≤ (0.5 : ℝ) * (k : ℝ) ^ 2 * 1 :=
                mul_le_mul_of_nonneg_left hpow_le1 (by positivity)
            _ = (0.5 : ℝ) * (k : ℝ) ^ 2 := mul_one _
        exact ⟨hpow_bound, hhalf_bound⟩
  have hlast := (hind (9 * k + 1) (by omega) le_rfl).1
  have hgt := hno (9 * k + 1) (by omega) le_rfl
  -- Bound `(1 - 1/k)^(9k) ≤ exp(-9) ≤ 1/512`.
  have hexp_step : 1 - 1 / (k : ℝ) ≤ Real.exp (-(1 / (k : ℝ))) := by
    have := Real.add_one_le_exp (-(1 / (k : ℝ)))
    linarith
  have hpow_exp : (1 - 1 / (k : ℝ)) ^ (9 * k) ≤ Real.exp (-9) := by
    calc (1 - 1 / (k : ℝ)) ^ (9 * k)
        ≤ (Real.exp (-(1 / (k : ℝ)))) ^ (9 * k) :=
          pow_le_pow_left₀ h1_sub_nonneg hexp_step (9 * k)
      _ = Real.exp (((9 * k : ℕ) : ℝ) * (-(1 / (k : ℝ)))) := by
          rw [← Real.exp_nat_mul]
      _ = Real.exp (-9) := by
          congr 1
          push_cast
          field_simp [hk_pos.ne']
  have hexp_m9 : Real.exp (-9) ≤ (1 / 512 : ℝ) := by
    rw [Real.exp_neg]
    have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h512 : (512 : ℝ) ≤ Real.exp 9 := by
      have h9 : Real.exp 9 = (Real.exp 1) ^ 9 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [h9]
      calc (512 : ℝ) = (2 : ℝ) ^ 9 := by norm_num
        _ ≤ (Real.exp 1) ^ 9 := pow_le_pow_left₀ (by norm_num) h2_le_e 9
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h512
  have hfinal : vkDeltaSeq k hk (9 * k + 1) ≤ (0.5 : ℝ) * (k : ℝ) ^ 2 * (1 / 512 : ℝ) := by
    have hsub : 9 * k + 1 - 1 = 9 * k := by omega
    rw [hsub] at hlast
    exact hlast.trans (mul_le_mul_of_nonneg_left (hpow_exp.trans hexp_m9) (by positivity))
  have hk2_pos : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  nlinarith

private lemma vkCn_prod_bound (k N : ℕ) (ω V : ℝ) (Δ : ℕ → ℝ)
    (hk : 1 ≤ k) (hω : 0 ≤ ω) (hV : 1 ≤ V) (hN : N ≤ 10 * k)
    (hdec : ∀ m : ℕ, 1 ≤ m → m < N → Δ (m + 1) ≤ Δ m) :
    ∀ m : ℕ, 1 ≤ m → m ≤ N →
      VKCn k (1 + ω) V Δ m ≤
        (Nat.factorial k : ℝ) *
          ((k : ℝ) ^ (3 * k)) ^ (m - 1) *
          (1 + ω) ^ ((((m - 1) * (41 * k ^ 2) : ℕ) : ℝ)) *
          V ^ (((k + 1 : ℕ) : ℝ) * (Δ 1 - Δ m)) := by
  intro m
  induction m with
  | zero => intro h0; omega
  | succ m ih =>
    intro _ hmN
    cases m with
    | zero =>
      simp only [Nat.zero_add, VKCn, Nat.sub_self, pow_zero, mul_one, zero_mul,
        Nat.cast_zero, Real.rpow_zero, sub_self, mul_zero]
      exact le_rfl
    | succ m' =>
      set m := m' + 1
      have hm1 : 1 ≤ m := Nat.succ_pos m'
      have hmltN : m < N := by omega
      have hIH := ih hm1 hmltN.le
      have hΔ_step : 0 ≤ Δ m - Δ (m + 1) := sub_nonneg.mpr (hdec m hm1 hmltN)
      have h1ω : (1 : ℝ) ≤ 1 + ω := by linarith
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hA_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ (3 * k) * (1 + ω) ^ ((4 * k * m + k ^ 2 : ℕ) : ℝ) :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ hk1)
          (Real.one_le_rpow h1ω (Nat.cast_nonneg _))
      have hB_ge1 : (1 : ℝ) ≤ V ^ (((k + 1 : ℕ) : ℝ) * (Δ m - Δ (m + 1))) :=
        Real.one_le_rpow hV (mul_nonneg (Nat.cast_nonneg _) hΔ_step)
      have hmax_le :
          max ((k : ℝ) ^ (3 * k) * (1 + ω) ^ ((4 * k * m + k ^ 2 : ℕ) : ℝ))
              (V ^ (((k + 1 : ℕ) : ℝ) * (Δ m - Δ (m + 1)))) ≤
            ((k : ℝ) ^ (3 * k) * (1 + ω) ^ ((4 * k * m + k ^ 2 : ℕ) : ℝ)) *
              V ^ (((k + 1 : ℕ) : ℝ) * (Δ m - Δ (m + 1))) := by
        refine max_le ?_ ?_
        · exact le_mul_of_one_le_right (by linarith) hB_ge1
        · exact le_mul_of_one_le_left (by linarith) hA_ge1
      have hexp_le : ((4 * k * m + k ^ 2 : ℕ) : ℝ) ≤ ((41 * k ^ 2 : ℕ) : ℝ) := by
        have hnat : 4 * k * m + k ^ 2 ≤ 41 * k ^ 2 := by
          have hm_le : m ≤ 10 * k := by omega
          calc 4 * k * m + k ^ 2
              ≤ 4 * k * (10 * k) + k ^ 2 :=
                Nat.add_le_add_right (Nat.mul_le_mul_left (4 * k) hm_le) (k ^ 2)
            _ = 41 * k ^ 2 := by ring
        exact_mod_cast hnat
      have hω_step : (1 + ω) ^ ((4 * k * m + k ^ 2 : ℕ) : ℝ) ≤
          (1 + ω) ^ ((41 * k ^ 2 : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h1ω hexp_le
      have hA_le : (k : ℝ) ^ (3 * k) * (1 + ω) ^ ((4 * k * m + k ^ 2 : ℕ) : ℝ) ≤
          (k : ℝ) ^ (3 * k) * (1 + ω) ^ ((41 * k ^ 2 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hω_step (by positivity)
      have hstep_eq : VKCn k (1 + ω) V Δ (m + 1) =
          VKCn k (1 + ω) V Δ m *
            max ((k : ℝ) ^ (3 * k) * (1 + ω) ^ ((4 * k * m + k ^ 2 : ℕ) : ℝ))
                (V ^ (((k + 1 : ℕ) : ℝ) * (Δ m - Δ (m + 1)))) := rfl
      rw [hstep_eq]
      calc VKCn k (1 + ω) V Δ m *
              max ((k : ℝ) ^ (3 * k) * (1 + ω) ^ ((4 * k * m + k ^ 2 : ℕ) : ℝ))
                  (V ^ (((k + 1 : ℕ) : ℝ) * (Δ m - Δ (m + 1))))
          ≤ ((Nat.factorial k : ℝ) * ((k : ℝ) ^ (3 * k)) ^ (m - 1) *
              (1 + ω) ^ ((((m - 1) * (41 * k ^ 2) : ℕ) : ℝ)) *
              V ^ (((k + 1 : ℕ) : ℝ) * (Δ 1 - Δ m))) *
            (((k : ℝ) ^ (3 * k) * (1 + ω) ^ ((41 * k ^ 2 : ℕ) : ℝ)) *
              V ^ (((k + 1 : ℕ) : ℝ) * (Δ m - Δ (m + 1)))) := by
            refine mul_le_mul hIH
              (hmax_le.trans (mul_le_mul_of_nonneg_right hA_le (by positivity)))
              (le_max_of_le_left (by positivity)) ?_
            positivity
        _ = (Nat.factorial k : ℝ) *
              (((k : ℝ) ^ (3 * k)) ^ (m - 1) * (k : ℝ) ^ (3 * k)) *
              ((1 + ω) ^ ((((m - 1) * (41 * k ^ 2) : ℕ) : ℝ)) *
                (1 + ω) ^ ((41 * k ^ 2 : ℕ) : ℝ)) *
              (V ^ (((k + 1 : ℕ) : ℝ) * (Δ 1 - Δ m)) *
                V ^ (((k + 1 : ℕ) : ℝ) * (Δ m - Δ (m + 1)))) := by ring
        _ = (Nat.factorial k : ℝ) *
              ((k : ℝ) ^ (3 * k)) ^ (m + 1 - 1) *
              (1 + ω) ^ ((((m + 1 - 1) * (41 * k ^ 2) : ℕ) : ℝ)) *
              V ^ (((k + 1 : ℕ) : ℝ) * (Δ 1 - Δ (m + 1))) := by
            have hpow1 : ((k : ℝ) ^ (3 * k)) ^ (m - 1) * (k : ℝ) ^ (3 * k) =
                ((k : ℝ) ^ (3 * k)) ^ (m + 1 - 1) := by
              rw [← pow_succ, show m - 1 + 1 = m + 1 - 1 by omega]
            have hpow2 : (1 + ω) ^ ((((m - 1) * (41 * k ^ 2) : ℕ) : ℝ)) *
                (1 + ω) ^ ((41 * k ^ 2 : ℕ) : ℝ) =
                (1 + ω) ^ ((((m + 1 - 1) * (41 * k ^ 2) : ℕ) : ℝ)) := by
              rw [← Real.rpow_add (by linarith : (0 : ℝ) < 1 + ω)]
              congr 1
              have hnat : (m - 1) * (41 * k ^ 2) + 41 * k ^ 2 = (m + 1 - 1) * (41 * k ^ 2) := by
                have : m - 1 + 1 = m + 1 - 1 := by omega
                calc (m - 1) * (41 * k ^ 2) + 41 * k ^ 2
                    = (m - 1 + 1) * (41 * k ^ 2) := by ring
                  _ = (m + 1 - 1) * (41 * k ^ 2) := by rw [this]
              exact_mod_cast hnat
            have hpow3 : V ^ (((k + 1 : ℕ) : ℝ) * (Δ 1 - Δ m)) *
                V ^ (((k + 1 : ℕ) : ℝ) * (Δ m - Δ (m + 1))) =
                V ^ (((k + 1 : ℕ) : ℝ) * (Δ 1 - Δ (m + 1))) := by
              rw [← Real.rpow_add (by linarith : (0 : ℝ) < V)]
              congr 1
              ring
            rw [hpow1, hpow2, hpow3]

end Helpers

/-! ### Main theorem: Ford Theorem 3 (second part) -/

/-- Main theorem of card `M02D6C2A1CAJ` (single sink of the `M02D6C2A1CA` split):
proves `VKVinogradovIntegralAuxStatement`. -/
theorem vk_vinogradov_integral_aux : VKVinogradovIntegralAuxStatement := by
  obtain ⟨X₀, hX₀, _, hprime_k3⟩ := vk_primeDensity
  have hlogX₀_nonneg : 0 ≤ Real.log X₀ := Real.log_nonneg hX₀
  refine ⟨10, 132 + Real.log X₀, 0.001, by norm_num, by linarith, by norm_num, le_rfl, ?_⟩
  intro k hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hlogk_ge3 : (3 : ℝ) ≤ Real.log (k : ℝ) := three_le_log_of_ge_129 hk
  have hlogk_pos : (0 : ℝ) < Real.log (k : ℝ) := by linarith
  -- Choose `ω = 1 / (3 log k)` and `V = max(X₀, exp(1.5 + 1.5/ω), (200/ω) k³ log k)`.
  let ω : ℝ := 1 / (3 * Real.log (k : ℝ))
  have hω_pos : 0 < ω := by positivity
  have hω_lo : 1 / (3 * Real.log (k : ℝ)) ≤ ω := le_rfl
  have hω_hi : ω ≤ 1 / 2 := by
    dsimp only [ω]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  let V : ℝ := max X₀ (max (Real.exp (1.5 + 1.5 / ω))
    ((200 / ω) * (k : ℝ) ^ 3 * Real.log (k : ℝ)))
  have hV_ge_X₀ : X₀ ≤ V := le_max_left _ _
  have hV_ge1 : 1 ≤ V := hX₀.trans hV_ge_X₀
  have hV_pos : 0 < V := by linarith
  have hV_exp : Real.exp (1.5 + 1.5 / ω) ≤ V :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hV_200 : (200 / ω) * (k : ℝ) ^ 3 * Real.log (k : ℝ) ≤ V :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hV_18 : (18 / ω) * (k : ℝ) ^ 3 * Real.log (k : ℝ) ≤ V := by
    have h18_le_200 : (18 / ω) * (k : ℝ) ^ 3 * Real.log (k : ℝ) ≤
        (200 / ω) * (k : ℝ) ^ 3 * Real.log (k : ℝ) := by
      refine mul_le_mul_of_nonneg_right ?_ hlogk_pos.le
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact div_le_div_of_nonneg_right (by norm_num) hω_pos.le
    exact h18_le_200.trans hV_200
  have hPi : ∀ M : ℝ, V ≤ M → (8 * k ^ 3 : ℕ) ≤ VKPi ((1 + ω) * M) - VKPi M :=
    fun M hM => hprime_k3 k ω M hk hω_lo hω_hi hM
  -- Choose stopping index `N`: the least `m ≥ 1` with `vkDeltaSeq k hk m ≤ 0.001 k²`.
  have hex : ∃ m : ℕ, 1 ≤ m ∧ vkDeltaSeq k hk m ≤ (0.001 : ℝ) * (k : ℝ) ^ 2 := by
    obtain ⟨m, hm1, _, hsmall⟩ := vkDeltaSeq_exists_small k hk
    exact ⟨m, hm1, hsmall⟩
  let N : ℕ := Nat.find hex
  have hN_spec : 1 ≤ N ∧ vkDeltaSeq k hk N ≤ (0.001 : ℝ) * (k : ℝ) ^ 2 := Nat.find_spec hex
  have hN1 : 1 ≤ N := hN_spec.1
  have hΔN_small : vkDeltaSeq k hk N ≤ (0.001 : ℝ) * (k : ℝ) ^ 2 := hN_spec.2
  have hN_le : N ≤ 9 * k + 1 := by
    obtain ⟨m, hm1, hmle, hsmall⟩ := vkDeltaSeq_exists_small k hk
    exact (Nat.find_min' hex ⟨hm1, hsmall⟩).trans hmle
  have hN_le_10k : N ≤ 10 * k := by omega
  have hN_le_k2 : N ≤ k ^ 2 := by nlinarith
  have hgt_before : ∀ m : ℕ, 1 ≤ m → m < N →
      (0.001 : ℝ) * (k : ℝ) ^ 2 < vkDeltaSeq k hk m := by
    intro m hm1 hmlt
    by_contra hle
    push_neg at hle
    exact Nat.find_min hex hmlt ⟨hm1, hle⟩
  -- Prove `vkDeltaSeq k hk m ≤ 0.5 k²` and `0 ≤ vkDeltaSeq k hk m` for `1 ≤ m ≤ N`.
  have hΔ_bounds : ∀ m : ℕ, 1 ≤ m → m ≤ N →
      0 ≤ vkDeltaSeq k hk m ∧ vkDeltaSeq k hk m ≤ (0.5 : ℝ) * (k : ℝ) ^ 2 := by
    intro m
    induction m with
    | zero => intro h0; omega
    | succ m ih =>
      intro _ hmN
      cases m with
      | zero =>
        simp only [Nat.zero_add, vkDeltaSeq]
        have h1_nonneg : (0 : ℝ) ≤ 1 - 1 / (k : ℝ) := by
          have : 1 / (k : ℝ) ≤ 1 := div_le_one_of_le₀ hk1 hk_pos.le
          linarith
        have h1_le1 : 1 - 1 / (k : ℝ) ≤ 1 := by
          have : 0 ≤ 1 / (k : ℝ) := by positivity
          linarith
        constructor
        · positivity
        · have : (1 / 2 : ℝ) * (k : ℝ) ^ 2 * (1 - 1 / (k : ℝ)) ≤ (1 / 2 : ℝ) * (k : ℝ) ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left h1_le1 (by positivity)
          linarith
      | succ m' =>
        set m := m' + 1
        have hm1 : 1 ≤ m := Nat.succ_pos m'
        have hmltN : m < N := by omega
        have hhi := (ih hm1 hmltN.le).2
        have hlo := (hgt_before m hm1 hmltN).le
        have hspec := vkStepR_spec k hk (vkDeltaSeq k hk m) hlo hhi
        rw [vkDeltaSeq_step k hk m hm1]
        have h2k : (0 : ℝ) ≤ 1 - 2 / (k : ℝ) := by
          have : 2 / (k : ℝ) ≤ 1 :=
            div_le_one_of_le₀ (by exact_mod_cast (by omega : 2 ≤ k)) hk_pos.le
          linarith
        have h1k : 1 - 1 / (k : ℝ) ≤ 1 := by
          have : 0 ≤ 1 / (k : ℝ) := by positivity
          linarith
        constructor
        · exact (mul_nonneg (ih hm1 hmltN.le).1 h2k).trans
            hspec.2.2.2.2.2.2.1
        · calc VKDelta0 k (vkRSeq k hk m) (vkDeltaSeq k hk m)
              ≤ vkDeltaSeq k hk m * (1 - 1 / (k : ℝ)) := hspec.2.2.2.2.2.2.2
            _ ≤ vkDeltaSeq k hk m * 1 :=
                mul_le_mul_of_nonneg_left h1k (by linarith [hlo, show (0 : ℝ) ≤ 0.001 * (k : ℝ) ^ 2 by positivity])
            _ = vkDeltaSeq k hk m := mul_one _
            _ ≤ (0.5 : ℝ) * (k : ℝ) ^ 2 := hhi
  -- Verify all step hypotheses of `vk_lemma35_iteration`.
  have hstep35 : ∀ m : ℕ, 1 ≤ m → m < N →
      4 ≤ vkRSeq k hk m ∧ vkRSeq k hk m ≤ k ∧
      0 ≤ 2 * vkDeltaSeq k hk m -
        ((k - vkRSeq k hk m : ℕ) : ℝ) * ((k - vkRSeq k hk m + 1 : ℕ) : ℝ) ∧
      1 / ((k : ℝ) + 1) ≤
        2 * (k : ℝ) / (2 * (vkRSeq k hk m : ℝ) * (k : ℝ) + 2 * vkDeltaSeq k hk m -
          ((k - vkRSeq k hk m : ℕ) : ℝ) * ((k - vkRSeq k hk m + 1 : ℕ) : ℝ)) ∧
      vkDeltaSeq k hk (m + 1) = VKDelta0 k (vkRSeq k hk m) (vkDeltaSeq k hk m) := by
    intro m hm1 hmltN
    have hlo := (hgt_before m hm1 hmltN).le
    have hhi := (hΔ_bounds m hm1 hmltN.le).2
    have hspec := vkStepR_spec k hk (vkDeltaSeq k hk m) hlo hhi
    have hy0 : 0 ≤ 2 * vkDeltaSeq k hk m -
        ((k - vkRSeq k hk m : ℕ) : ℝ) * ((k - vkRSeq k hk m + 1 : ℕ) : ℝ) := by
      have hnn : (0 : ℝ) ≤ ((VKJ k (vkRSeq k hk m) (vkDeltaSeq k hk m) - 1 : ℕ) : ℝ) *
          ((VKJ k (vkRSeq k hk m) (vkDeltaSeq k hk m) - 2 : ℕ) : ℝ) := by positivity
      exact hnn.trans hspec.2.2.2.2.2.1
    exact ⟨hspec.1, hspec.2.1, hy0, hspec.2.2.1, vkDeltaSeq_step k hk m hm1⟩
  have hdec : ∀ m : ℕ, 1 ≤ m → m < N → vkDeltaSeq k hk (m + 1) ≤ vkDeltaSeq k hk m := by
    intro m hm1 hmltN
    have hlo := (hgt_before m hm1 hmltN).le
    have hhi := (hΔ_bounds m hm1 hmltN.le).2
    have hspec := vkStepR_spec k hk (vkDeltaSeq k hk m) hlo hhi
    rw [vkDeltaSeq_step k hk m hm1]
    have h1k : 1 - 1 / (k : ℝ) ≤ 1 := by
      have : 0 ≤ 1 / (k : ℝ) := by positivity
      linarith
    calc VKDelta0 k (vkRSeq k hk m) (vkDeltaSeq k hk m)
        ≤ vkDeltaSeq k hk m * (1 - 1 / (k : ℝ)) := hspec.2.2.2.2.2.2.2
      _ ≤ vkDeltaSeq k hk m * 1 :=
          mul_le_mul_of_nonneg_left h1k (by linarith [hlo, show (0 : ℝ) ≤ 0.001 * (k : ℝ) ^ 2 by positivity])
      _ = vkDeltaSeq k hk m := mul_one _
  -- Bound `log V ≤ (7 + log X₀) log k`.
  have hlogV_le : Real.log V ≤ (7 + Real.log X₀) * Real.log (k : ℝ) := by
    have h1 : Real.log X₀ ≤ (7 + Real.log X₀) * Real.log (k : ℝ) := by nlinarith
    have h2 : Real.log (Real.exp (1.5 + 1.5 / ω)) ≤ (7 + Real.log X₀) * Real.log (k : ℝ) := by
      rw [Real.log_exp]
      have h15 : 1.5 / ω = 4.5 * Real.log (k : ℝ) := by
        dsimp only [ω]
        field_simp [hlogk_pos.ne']
        ring
      rw [h15]
      nlinarith
    have h3 : Real.log ((200 / ω) * (k : ℝ) ^ 3 * Real.log (k : ℝ)) ≤
        (7 + Real.log X₀) * Real.log (k : ℝ) := by
      have harg_pos : 0 < (200 / ω) * (k : ℝ) ^ 3 * Real.log (k : ℝ) := by positivity
      have harg_le : (200 / ω) * (k : ℝ) ^ 3 * Real.log (k : ℝ) ≤ (k : ℝ) ^ 7 := by
        have h200 : (200 / ω) * (k : ℝ) ^ 3 * Real.log (k : ℝ) =
            600 * (k : ℝ) ^ 3 * (Real.log (k : ℝ)) ^ 2 := by
          dsimp only [ω]
          field_simp [hlogk_pos.ne']
          ring
        rw [h200]
        have hlog_le_k : Real.log (k : ℝ) ≤ (k : ℝ) := by
          linarith [Real.log_le_sub_one_of_pos hk_pos]
        have h600 : (600 : ℝ) ≤ (k : ℝ) ^ 2 := by
          have hkR : (129 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          nlinarith
        calc 600 * (k : ℝ) ^ 3 * (Real.log (k : ℝ)) ^ 2
            ≤ (k : ℝ) ^ 2 * (k : ℝ) ^ 3 * (k : ℝ) ^ 2 := by
              refine mul_le_mul ?_ (pow_le_pow_left₀ hlogk_pos.le hlog_le_k 2)
                (sq_nonneg _) (by positivity)
              exact mul_le_mul_of_nonneg_right h600 (by positivity)
          _ = (k : ℝ) ^ 7 := by ring
      calc Real.log ((200 / ω) * (k : ℝ) ^ 3 * Real.log (k : ℝ))
          ≤ Real.log ((k : ℝ) ^ 7) := Real.log_le_log harg_pos harg_le
        _ = 7 * Real.log (k : ℝ) := by rw [Real.log_pow]; norm_num
        _ ≤ (7 + Real.log X₀) * Real.log (k : ℝ) := by nlinarith
    dsimp only [V]
    rcases le_total X₀ (max (Real.exp (1.5 + 1.5 / ω))
        ((200 / ω) * (k : ℝ) ^ 3 * Real.log (k : ℝ))) with hle | hge
    · rw [max_eq_right hle]
      rcases le_total (Real.exp (1.5 + 1.5 / ω))
          ((200 / ω) * (k : ℝ) ^ 3 * Real.log (k : ℝ)) with hle2 | hge2
      · rw [max_eq_right hle2]; exact h3
      · rw [max_eq_left hge2]; exact h2
    · rw [max_eq_left hge]; exact h1
  -- Bound `VKCn k (1 + ω) V (vkDeltaSeq k hk) N ≤ k^((132 + log X₀) k³)`.
  have hCN_le : VKCn k (1 + ω) V (vkDeltaSeq k hk) N ≤
      (k : ℝ) ^ ((132 + Real.log X₀) * (k : ℝ) ^ 3) := by
    have hprod := vkCn_prod_bound k N ω V (vkDeltaSeq k hk) (by omega) hω_pos.le hV_ge1
      hN_le_10k hdec N hN1 le_rfl
    have hfact : (Nat.factorial k : ℝ) ≤ (k : ℝ) ^ ((k : ℝ) ^ 3) := by
      have hf : (Nat.factorial k : ℝ) ≤ (k : ℝ) ^ k := by
        exact_mod_cast Nat.factorial_le_pow k
      rw [← Real.rpow_natCast] at hf
      have hk_le_k3 : (k : ℝ) ≤ (k : ℝ) ^ 3 := by
        have hkR : (129 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        nlinarith
      exact hf.trans (Real.rpow_le_rpow_of_exponent_le hk1 hk_le_k3)
    have hpowk : ((k : ℝ) ^ (3 * k)) ^ (N - 1) ≤ (k : ℝ) ^ ((k : ℝ) ^ 3) := by
      rw [← pow_mul, ← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le hk1 ?_
      have hnat : 3 * k * (N - 1) ≤ k ^ 3 := by
        have h1 : N - 1 ≤ 9 * k := by omega
        calc 3 * k * (N - 1) ≤ 3 * k * (9 * k) := Nat.mul_le_mul_left (3 * k) h1
          _ = 27 * k ^ 2 := by ring
          _ ≤ k * k ^ 2 := Nat.mul_le_mul_right (k ^ 2) (by omega)
          _ = k ^ 3 := by ring
      exact_mod_cast hnat
    have hpowω : (1 + ω) ^ ((((N - 1) * (41 * k ^ 2) : ℕ) : ℝ)) ≤
        (k : ℝ) ^ (123 * (k : ℝ) ^ 3) := by
      have h1ω_le : 1 + ω ≤ Real.exp ω := by linarith [Real.add_one_le_exp ω]
      calc (1 + ω) ^ ((((N - 1) * (41 * k ^ 2) : ℕ) : ℝ))
          ≤ (Real.exp ω) ^ ((((N - 1) * (41 * k ^ 2) : ℕ) : ℝ)) :=
            Real.rpow_le_rpow (by linarith) h1ω_le (Nat.cast_nonneg _)
        _ = Real.exp (ω * (((N - 1) * (41 * k ^ 2) : ℕ) : ℝ)) := by
            rw [← Real.exp_mul]
        _ ≤ Real.exp (123 * (k : ℝ) ^ 3 * Real.log (k : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            have hN1_le : ((N - 1 : ℕ) : ℝ) ≤ 9 * (k : ℝ) := by
              exact_mod_cast (by omega : N - 1 ≤ 9 * k)
            have hnum : (((N - 1) * (41 * k ^ 2) : ℕ) : ℝ) ≤ 369 * (k : ℝ) ^ 3 := by
              push_cast
              nlinarith
            have hmul : ω * (((N - 1) * (41 * k ^ 2) : ℕ) : ℝ) ≤
                123 * (k : ℝ) ^ 3 / Real.log (k : ℝ) := by
              have h1 : ω * (((N - 1) * (41 * k ^ 2) : ℕ) : ℝ) ≤ ω * (369 * (k : ℝ) ^ 3) :=
                mul_le_mul_of_nonneg_left hnum hω_pos.le
              have h2 : ω * (369 * (k : ℝ) ^ 3) = 123 * (k : ℝ) ^ 3 / Real.log (k : ℝ) := by
                dsimp only [ω]
                field_simp [hlogk_pos.ne']
                ring
              linarith
            have hdiv : 123 * (k : ℝ) ^ 3 / Real.log (k : ℝ) ≤
                123 * (k : ℝ) ^ 3 * Real.log (k : ℝ) := by
              rw [div_le_iff₀ hlogk_pos]
              have hsq : (1 : ℝ) ≤ Real.log (k : ℝ) * Real.log (k : ℝ) := by nlinarith
              nlinarith [show (0 : ℝ) ≤ 123 * (k : ℝ) ^ 3 by positivity]
            exact hmul.trans hdiv
        _ = (k : ℝ) ^ (123 * (k : ℝ) ^ 3) := by
            rw [Real.rpow_def_of_pos hk_pos]
            congr 1
            ring
    have hpowV : V ^ (((k + 1 : ℕ) : ℝ) * (vkDeltaSeq k hk 1 - vkDeltaSeq k hk N)) ≤
        (k : ℝ) ^ ((7 + Real.log X₀) * (k : ℝ) ^ 3) := by
      have hΔ1_le : vkDeltaSeq k hk 1 ≤ (0.5 : ℝ) * (k : ℝ) ^ 2 :=
        (hΔ_bounds 1 le_rfl hN1).2
      have hΔN_nonneg : 0 ≤ vkDeltaSeq k hk N := (hΔ_bounds N hN1 le_rfl).1
      have hexp_V : ((k + 1 : ℕ) : ℝ) * (vkDeltaSeq k hk 1 - vkDeltaSeq k hk N) ≤ (k : ℝ) ^ 3 := by
        have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
          push_cast
          linarith
        have hdiff_le : vkDeltaSeq k hk 1 - vkDeltaSeq k hk N ≤ (0.5 : ℝ) * (k : ℝ) ^ 2 := by
          linarith
        calc ((k + 1 : ℕ) : ℝ) * (vkDeltaSeq k hk 1 - vkDeltaSeq k hk N)
            ≤ (2 * (k : ℝ)) * ((0.5 : ℝ) * (k : ℝ) ^ 2) := by
              by_cases hnn : 0 ≤ vkDeltaSeq k hk 1 - vkDeltaSeq k hk N
              · exact mul_le_mul hk1_le hdiff_le hnn (by positivity)
              · push_neg at hnn
                have : ((k + 1 : ℕ) : ℝ) * (vkDeltaSeq k hk 1 - vkDeltaSeq k hk N) ≤ 0 :=
                  mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hnn.le
                linarith [show (0 : ℝ) ≤ (2 * (k : ℝ)) * ((0.5 : ℝ) * (k : ℝ) ^ 2) by positivity]
          _ = (k : ℝ) ^ 3 := by ring
      calc V ^ (((k + 1 : ℕ) : ℝ) * (vkDeltaSeq k hk 1 - vkDeltaSeq k hk N))
          ≤ V ^ ((k : ℝ) ^ 3) := Real.rpow_le_rpow_of_exponent_le hV_ge1 hexp_V
        _ = Real.exp (Real.log V * (k : ℝ) ^ 3) := Real.rpow_def_of_pos hV_pos _
        _ ≤ Real.exp (((7 + Real.log X₀) * Real.log (k : ℝ)) * (k : ℝ) ^ 3) := by
            refine Real.exp_le_exp.mpr ?_
            exact mul_le_mul_of_nonneg_right hlogV_le (by positivity)
        _ = (k : ℝ) ^ ((7 + Real.log X₀) * (k : ℝ) ^ 3) := by
            rw [Real.rpow_def_of_pos hk_pos]
            congr 1
            ring
    calc VKCn k (1 + ω) V (vkDeltaSeq k hk) N
        ≤ (Nat.factorial k : ℝ) *
            ((k : ℝ) ^ (3 * k)) ^ (N - 1) *
            (1 + ω) ^ ((((N - 1) * (41 * k ^ 2) : ℕ) : ℝ)) *
            V ^ (((k + 1 : ℕ) : ℝ) * (vkDeltaSeq k hk 1 - vkDeltaSeq k hk N)) := hprod
      _ ≤ (k : ℝ) ^ ((k : ℝ) ^ 3) * (k : ℝ) ^ ((k : ℝ) ^ 3) *
            (k : ℝ) ^ (123 * (k : ℝ) ^ 3) * (k : ℝ) ^ ((7 + Real.log X₀) * (k : ℝ) ^ 3) := by
          refine mul_le_mul ?_ hpowV (by positivity) (by positivity)
          refine mul_le_mul ?_ hpowω (by positivity) (by positivity)
          exact mul_le_mul hfact hpowk (by positivity) (by positivity)
      _ = (k : ℝ) ^ ((132 + Real.log X₀) * (k : ℝ) ^ 3) := by
          rw [← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos]
          congr 1
          ring
  -- Conclude with `s = N * k ≤ 10 k²`.
  refine ⟨N * k, ?_, ?_⟩
  · have hs : N * k ≤ 10 * k ^ 2 := by
      calc N * k ≤ (10 * k) * k := Nat.mul_le_mul_right k hN_le_10k
        _ = 10 * k ^ 2 := by ring
    exact_mod_cast hs
  · intro P hP
    have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
    have h35 := vk_lemma35_iteration k N ω V (vkDeltaSeq k hk) (vkRSeq k hk)
      (by omega) hN1 hN_le_k2 hω_lo hω_hi hV_exp hV_18 hPi rfl hstep35 (P : ℝ) hP1
    rw [Nat.floor_natCast] at h35
    have hP_exp :
        (P : ℝ) ^ (2 * ((N * k : ℕ) : ℝ) - (k : ℝ) * ((k : ℝ) + 1) / 2 + vkDeltaSeq k hk N) ≤
          (P : ℝ) ^ (2 * ((N * k : ℕ) : ℝ) - (k : ℝ) * ((k : ℝ) + 1) / 2 +
            (0.001 : ℝ) * (k : ℝ) ^ 2) :=
      Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)
    calc (VKCompleteCount (N * k) k P : ℝ)
        ≤ VKCn k (1 + ω) V (vkDeltaSeq k hk) N *
            (P : ℝ) ^ (2 * ((N * k : ℕ) : ℝ) - (k : ℝ) * ((k : ℝ) + 1) / 2 +
              vkDeltaSeq k hk N) := h35
      _ ≤ (k : ℝ) ^ ((132 + Real.log X₀) * (k : ℝ) ^ 3) *
            (P : ℝ) ^ (2 * ((N * k : ℕ) : ℝ) - (k : ℝ) * ((k : ℝ) + 1) / 2 +
              (0.001 : ℝ) * (k : ℝ) ^ 2) :=
          mul_le_mul hCN_le hP_exp (Real.rpow_nonneg (by positivity) _) (by positivity)

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
