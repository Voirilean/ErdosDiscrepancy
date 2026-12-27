import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.Lemma42Aux.Numerics

noncomputable section

open scoped BigOperators Classical
open Real

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

set_option maxHeartbeats 4000000

private lemma one_sub_pow_ge_quad (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ j : ℕ, 2 ≤ j → 1 - (j : ℝ) * x + ((j : ℝ) - 1) * x ^ 2 ≤ (1 - x) ^ j := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
      norm_num
      ring_nf
      exact le_rfl
  | succ j hj ih =>
      have hxle : 0 ≤ 1 - x := by linarith
      have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
      rw [pow_succ (1 - x) j]
      have hmul := mul_le_mul_of_nonneg_right ih hxle
      have hnonneg : 0 ≤ ((j : ℝ) - 1) * x ^ 2 * (1 - x) := by
        have hj1 : 0 ≤ (j : ℝ) - 1 := by
          have : (2:ℝ) ≤ (j:ℝ) := by exact_mod_cast hj
          linarith
        exact mul_nonneg (mul_nonneg hj1 (sq_nonneg x)) hxle
      have hkey : 1 - ((j + 1 : ℕ) : ℝ) * x + (((j + 1 : ℕ) : ℝ) - 1) * x ^ 2
          ≤ (1 - (j : ℝ) * x + ((j : ℝ) - 1) * x ^ 2) * (1 - x) := by
        rw [hcast]
        nlinarith [hnonneg]
      exact le_trans hkey hmul

private lemma pow_alpha_ge_quad (h : ℕ) (hh : 2 ≤ h) (j : ℕ) (hj : 2 ≤ j) :
    1 - (j : ℝ) / (h : ℝ) + ((j : ℝ) - 1) / (h : ℝ) ^ 2 ≤ (VKAlpha h) ^ j := by
  have hhpos : 0 < (h:ℝ) := by positivity
  have hx0 : 0 ≤ 1/(h:ℝ) := by positivity
  have hx1 : 1/(h:ℝ) ≤ 1 := by
    rw [div_le_one hhpos]
    exact_mod_cast (show 1 ≤ h by omega)
  have hq := one_sub_pow_ge_quad (1/(h:ℝ)) hx0 hx1 j hj
  have hEq : (1:ℝ) - 1/(h:ℝ) = VKAlpha h := by rw [VKAlpha]
  rw [hEq] at hq
  have h1 : (j:ℝ)*(1/(h:ℝ)) = (j:ℝ)/(h:ℝ) := by ring
  have h2 : ((j:ℝ)-1)*(1/(h:ℝ))^2 = ((j:ℝ)-1)/(h:ℝ)^2 := by
    field_simp [hhpos.ne']
  rwa [h1, h2] at hq

private lemma f_bounds (h : ℕ) (hh : 2 ≤ h) (j : ℕ) (hj : 2 ≤ j)
    (hpow_sq : ∀ m : ℕ,
      (1 - 1/(h:ℝ))^m ≤ 1 - (m:ℝ)/(h:ℝ) + (m:ℝ)^2/(2*(h:ℝ)^2)) :
    0 ≤ (j:ℝ) - ((j:ℝ)-1)/(h:ℝ) - (h:ℝ)*(1 - (VKAlpha h)^j) ∧
    (j:ℝ) - ((j:ℝ)-1)/(h:ℝ) - (h:ℝ)*(1 - (VKAlpha h)^j)
      ≤ ((j:ℝ)^2 - (j:ℝ))/(2*(h:ℝ)) := by
  have hhpos : 0 < (h:ℝ) := by positivity
  constructor
  · have hquad := pow_alpha_ge_quad h hh j hj
    have h1 : (h:ℝ)*(1 - (VKAlpha h)^j) ≤ (h:ℝ)*((j:ℝ)/(h:ℝ) - ((j:ℝ)-1)/(h:ℝ)^2) := by
      apply mul_le_mul_of_nonneg_left _ hhpos.le
      linarith
    have h2 : (h:ℝ)*((j:ℝ)/(h:ℝ) - ((j:ℝ)-1)/(h:ℝ)^2) = (j:ℝ) - ((j:ℝ)-1)/(h:ℝ) := by
      field_simp [hhpos.ne']; ring
    linarith
  · have hle0 : (VKAlpha h)^j ≤ 1 - (j:ℝ)/(h:ℝ) + (j:ℝ)^2/(2*(h:ℝ)^2) := by
      rw [VKAlpha]; exact hpow_sq j
    have h1 : (h:ℝ)*((j:ℝ)/(h:ℝ) - (j:ℝ)^2/(2*(h:ℝ)^2)) ≤ (h:ℝ)*(1 - (VKAlpha h)^j) := by
      apply mul_le_mul_of_nonneg_left _ hhpos.le
      linarith
    have h2 : (h:ℝ)*((j:ℝ)/(h:ℝ) - (j:ℝ)^2/(2*(h:ℝ)^2)) = (j:ℝ) - (j:ℝ)^2/(2*(h:ℝ)) := by
      field_simp [hhpos.ne']; ring
    have hcomb : (j:ℝ) - (j:ℝ)^2/(2*(h:ℝ)) ≤ (h:ℝ)*(1 - (VKAlpha h)^j) := by linarith
    have hjm : (2:ℝ) ≤ (j:ℝ) := by exact_mod_cast hj
    have hkey : (j:ℝ) - ((j:ℝ)-1)/(h:ℝ) - ((j:ℝ)^2 - (j:ℝ))/(2*(h:ℝ))
        = (j:ℝ) - (j:ℝ)^2/(2*(h:ℝ)) + ((2:ℝ)-(j:ℝ))/(2*(h:ℝ)) := by
      field_simp [hhpos.ne']; ring
    have hterm : ((2:ℝ)-(j:ℝ))/(2*(h:ℝ)) ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg
      · linarith
      · positivity
    linarith

private lemma alpha_pow_range (h : ℕ) (hh : 51 ≤ h)
    (L : ℕ) (hL1 : 1 ≤ L) (hLh : L ≤ h / 2)
    (hexp51 : Real.exp (51 / 100 : ℝ) ≤ 5 / 3)
    (hexp_neg_div : ∀ (h : ℕ), 2 ≤ h → ∀ m : ℕ,
      Real.exp (-(m : ℝ) / ((h : ℝ) - 1)) ≤ (1 - 1 / (h : ℝ)) ^ m) :
    (3 / 5 : ℝ) ≤ (VKAlpha h) ^ L ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ L →
      (3 / 5 : ℝ) ≤ (VKAlpha h) ^ (L - j) ∧ (VKAlpha h) ^ (L - j) ≤ 1 := by
  have hh2 : 2 ≤ h := by omega
  have hh51r : (51 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hα0 : 0 ≤ VKAlpha h := (VKAlpha_pos hh2).le
  have hα1 : VKAlpha h ≤ 1 := (VKAlpha_lt_one hh2).le
  have h345 : (3 / 5 : ℝ) ≤ Real.exp (-(51 / 100 : ℝ)) := by
    have hpos : 0 < Real.exp (51 / 100 : ℝ) := Real.exp_pos _
    have hinv := (inv_le_inv₀ (by norm_num : (0:ℝ) < 5 / 3) hpos).mpr hexp51
    rw [Real.exp_neg]
    have h53 : (3 / 5 : ℝ) = (5 / 3 : ℝ)⁻¹ := by norm_num
    rw [h53]
    exact hinv
  have hratio : (L : ℝ) / ((h : ℝ) - 1) ≤ 51 / 100 := by
    have hh1pos : 0 < (h : ℝ) - 1 := by linarith
    rw [div_le_iff₀ hh1pos]
    have h2L : 2 * L ≤ h := by omega
    have h2Lr : 2 * (L : ℝ) ≤ (h : ℝ) := by exact_mod_cast h2L
    nlinarith
  have hexp_le : Real.exp (-(L : ℝ) / ((h : ℝ) - 1)) ≤ (VKAlpha h) ^ L := by
    have hh' := hexp_neg_div h hh2 L
    have hEq : (1 : ℝ) - 1 / (h : ℝ) = VKAlpha h := by rw [VKAlpha]
    rwa [hEq] at hh'
  have hmono : Real.exp (-(51 / 100 : ℝ)) ≤ Real.exp (-(L : ℝ) / ((h : ℝ) - 1)) := by
    apply Real.exp_le_exp.mpr
    have hneg := neg_le_neg hratio
    rw [neg_div]
    exact hneg
  have hαL : (3 / 5 : ℝ) ≤ (VKAlpha h) ^ L := le_trans (le_trans h345 hmono) hexp_le
  refine ⟨hαL, ?_⟩
  intro j hj1 hjL
  have hsub : L - j ≤ L := Nat.sub_le L j
  have h1 : (VKAlpha h) ^ L ≤ (VKAlpha h) ^ (L - j) :=
    pow_le_pow_of_le_one hα0 hα1 hsub
  have h2 : (VKAlpha h) ^ (L - j) ≤ 1 := pow_le_one₀ hα0 hα1
  exact ⟨le_trans hαL h1, h2⟩

private lemma smooth_Mj_eq (h : ℕ) (η P R A : ℝ) (hP0 : 0 < P) (hR : R = P ^ η) :
    P ^ A * R ^ (-(h : ℝ) * (1 - A)) = P ^ (A - (h : ℝ) * η * (1 - A)) := by
  calc P ^ A * R ^ (-(h : ℝ) * (1 - A))
      = P ^ A * (P ^ η) ^ (-(h : ℝ) * (1 - A)) := by rw [hR]
    _ = P ^ A * P ^ (η * (-(h : ℝ) * (1 - A))) := by
          rw [← Real.rpow_mul hP0.le]
    _ = P ^ (A + η * (-(h : ℝ) * (1 - A))) := by
          rw [← Real.rpow_add hP0]
    _ = P ^ (A - (h : ℝ) * η * (1 - A)) := by congr 1; ring

private lemma E1_bounds (h L : ℕ) (η : ℝ)
    (hh : 51 ≤ h) (hL1 : 1 ≤ L) (hLh : L ≤ h / 2)
    (hη0 : 0 < η) (hηh : (h : ℝ) * η ≤ 2 / 3)
    (hexp99 : (608 / 1000 : ℝ) ≤ Real.exp (-(99 / 200 : ℝ)))
    (hexpHalf : (20 / 33 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)))
    (hexp_neg_div : ∀ (h : ℕ), 2 ≤ h → ∀ m : ℕ,
      Real.exp (-(m : ℝ) / ((h : ℝ) - 1)) ≤ (1 - 1 / (h : ℝ)) ^ m)
    (hA5 : (3 / 5 : ℝ) ≤ (VKAlpha h) ^ (L - 1))
    (hA1 : (VKAlpha h) ^ (L - 1) ≤ 1) :
    (1 / 3 : ℝ) ≤ (VKAlpha h) ^ (L - 1) - (h : ℝ) * η * (1 - (VKAlpha h) ^ (L - 1)) ∧
    (VKAlpha h) ^ (L - 1) - (h : ℝ) * η * (1 - (VKAlpha h) ^ (L - 1)) ≤ 1 ∧
    ((h ≤ 100 ∧ (26 / 75 : ℝ) ≤
        (VKAlpha h) ^ (L - 1) - (h : ℝ) * η * (1 - (VKAlpha h) ^ (L - 1))) ∨
      (100 ≤ h ∧ (343 / 1000 : ℝ) ≤
        (VKAlpha h) ^ (L - 1) - (h : ℝ) * η * (1 - (VKAlpha h) ^ (L - 1)))) := by
  have hh2 : 2 ≤ h := by omega
  have hh51r : (51:ℝ) ≤ (h:ℝ) := by exact_mod_cast hh
  have hhpos : 0 < (h:ℝ) := by positivity
  have hh1pos : 0 < (h:ℝ) - 1 := by linarith
  set A : ℝ := (VKAlpha h) ^ (L - 1) with hAdef
  set E : ℝ := A - (h:ℝ) * η * (1 - A) with hEdef
  have hA1' : A ≤ 1 := hA1
  have hA5' : (3/5:ℝ) ≤ A := hA5
  have hη_nonneg : 0 ≤ (h:ℝ) * η := by positivity
  have h1A : 0 ≤ 1 - A := by linarith
  have hlin : (5 * A - 2) / 3 ≤ E := by
    have hmul : (h:ℝ) * η * (1 - A) ≤ (2/3) * (1 - A) := by
      have := mul_le_mul_of_nonneg_right hηh h1A
      linarith
    rw [hEdef]
    nlinarith
  have hE_low : (1/3:ℝ) ≤ E := by nlinarith [hlin, hA5']
  have hE_up : E ≤ 1 := by
    have hmul : 0 ≤ (h:ℝ) * η * (1 - A) := mul_nonneg hη_nonneg h1A
    rw [hEdef]; linarith
  have hm : ((L - 1 : ℕ) : ℝ) = (L:ℝ) - 1 := by
    simpa using Nat.cast_sub hL1
  have h2L : 2 * L ≤ h := by omega
  have h2Lr : 2 * (L:ℝ) ≤ (h:ℝ) := by exact_mod_cast h2L
  refine ⟨hE_low, hE_up, ?_⟩
  by_cases hle : h ≤ 100
  · left
    refine ⟨hle, ?_⟩
    have hh100 : (h:ℝ) ≤ 100 := by exact_mod_cast hle
    have hratio1 : ((L - 1 : ℕ) : ℝ)/((h:ℝ)-1) ≤ 99/200 := by
      rw [hm, div_le_iff₀ hh1pos]
      nlinarith
    have hA_ge : (608/1000:ℝ) ≤ A := by
      have h1 : Real.exp (-(99/200:ℝ)) ≤ Real.exp (-((L-1:ℕ):ℝ)/((h:ℝ)-1)) := by
        apply Real.exp_le_exp.mpr
        have hneg := neg_le_neg hratio1
        rw [neg_div]
        exact hneg
      have h2 : Real.exp (-((L-1:ℕ):ℝ)/((h:ℝ)-1)) ≤ A := by
        have hh' := hexp_neg_div h hh2 (L - 1)
        have hEq : (1:ℝ) - 1/(h:ℝ) = VKAlpha h := by rw [VKAlpha]
        rw [hEq] at hh'
        exact hh'
      exact le_trans (le_trans hexp99 h1) h2
    nlinarith [hlin, hA_ge]
  · right
    have hge : 100 ≤ h := by omega
    refine ⟨hge, ?_⟩
    have h100 : (100:ℝ) ≤ (h:ℝ) := by exact_mod_cast hge
    have hratio2 : ((L - 1 : ℕ) : ℝ)/((h:ℝ)-1) ≤ 1/2 := by
      rw [hm, div_le_iff₀ hh1pos]
      nlinarith
    have hA_ge : (20/33:ℝ) ≤ A := by
      have h1 : Real.exp (-(1/2:ℝ)) ≤ Real.exp (-((L-1:ℕ):ℝ)/((h:ℝ)-1)) := by
        apply Real.exp_le_exp.mpr
        have hneg := neg_le_neg hratio2
        rw [neg_div]
        exact hneg
      have h2 : Real.exp (-((L-1:ℕ):ℝ)/((h:ℝ)-1)) ≤ A := by
        have hh' := hexp_neg_div h hh2 (L - 1)
        have hEq : (1:ℝ) - 1/(h:ℝ) = VKAlpha h := by rw [VKAlpha]
        rw [hEq] at hh'
        exact hh'
      exact le_trans (le_trans hexpHalf h1) h2
    have hnum : (343/1000:ℝ) ≤ 34/99 := by norm_num
    have h34 : 34/99 ≤ E := by nlinarith [hlin, hA_ge]
    linarith

private lemma VKAlpha_mul (h : ℕ) (hhpos : 0 < (h:ℝ)) :
    (h:ℝ) * VKAlpha h = (h:ℝ) - 1 := by
  rw [VKAlpha, mul_sub, mul_one, mul_one_div_cancel hhpos.ne']

private lemma Mj_rpow_bounds (h : ℕ) (η P R A : ℝ)
    (hhpos : 0 < (h:ℝ)) (hη0 : 0 < η) (hηh : (h:ℝ)*η ≤ 2/3)
    (hP1 : 1 < P) (hR1 : 1 < R) (hR : R = P^η)
    (hA5 : (3/5:ℝ) ≤ A) (hA1 : A ≤ 1) :
    P ^ ((1:ℝ)/3) ≤ P^A * R^(-(h:ℝ)*(1-A)) ∧
    P^A * R^(-(h:ℝ)*(1-A)) ≤ P^A ∧
    P^A ≤ P ∧
    1 < P^A * R^(-(h:ℝ)*(1-A)) := by
  have hP0 : 0 < P := by linarith
  have h1A : 0 ≤ 1 - A := by linarith
  have hηh' : 0 ≤ (h:ℝ)*η := by positivity
  have hM_eq : P^A * R^(-(h:ℝ)*(1-A)) = P ^ (A - (h:ℝ)*η*(1-A)) :=
    smooth_Mj_eq h η P R A hP0 hR
  have hE : (1:ℝ)/3 ≤ A - (h:ℝ)*η*(1-A) := by
    have hmul : (h:ℝ)*η*(1-A) ≤ (2/3)*(1-A) := by
      have := mul_le_mul_of_nonneg_right hηh h1A
      linarith
    nlinarith [hA5, hmul]
  have hP13 : P ^ ((1:ℝ)/3) ≤ P ^ (A - (h:ℝ)*η*(1-A)) :=
    Real.rpow_le_rpow_of_exponent_le hP1.le hE
  have hle1 : R ^ (-(h:ℝ)*(1-A)) ≤ 1 := by
    have hz : -(h:ℝ)*(1-A) ≤ 0 := by nlinarith
    have h' := Real.rpow_le_rpow_of_exponent_le hR1.le hz
    rwa [Real.rpow_zero] at h'
  have hM_le : P^A * R^(-(h:ℝ)*(1-A)) ≤ P^A := by
    have hpowpos : 0 ≤ P^A := (Real.rpow_pos_of_pos hP0 A).le
    have := mul_le_mul_of_nonneg_left hle1 hpowpos
    simpa using this
  have hPA_le : P^A ≤ P := by
    have h' := Real.rpow_le_rpow_of_exponent_le hP1.le hA1
    rwa [Real.rpow_one] at h'
  have h1M : 1 < P^A * R^(-(h:ℝ)*(1-A)) := by
    have h1P13 : (1:ℝ) < P ^ ((1:ℝ)/3) := Real.one_lt_rpow hP1 (by norm_num)
    rw [hM_eq]
    exact lt_of_lt_of_le h1P13 hP13
  refine ⟨?_, hM_le, hPA_le, h1M⟩
  rw [hM_eq]
  exact hP13

private lemma Pj_pow_eq (h L j : ℕ) (P : ℝ) (hP0 : 0 < P)
    (hhpos : 0 < (h:ℝ)) (hj1 : 1 ≤ j) (hjL : j ≤ L) :
    ((P ^ ((VKAlpha h) ^ (L - j))) ^ (VKAlpha h))
      = P ^ ((VKAlpha h) ^ (L - (j - 1))) := by
  calc (P ^ ((VKAlpha h) ^ (L - j))) ^ (VKAlpha h)
      = P ^ ((VKAlpha h) ^ (L - j) * (VKAlpha h)) := by
          rw [← Real.rpow_mul hP0.le]
    _ = P ^ ((VKAlpha h) ^ (L - j + 1)) := by
          rw [← pow_succ]
    _ = P ^ ((VKAlpha h) ^ (L - (j - 1))) := by
          rw [show L - j + 1 = L - (j - 1) by omega]

private lemma Mj_pow_eq (h L j : ℕ) (η P R : ℝ)
    (hP0 : 0 < P) (hη0 : 0 < η) (hR : R = P ^ η) (hR0 : 0 < R)
    (hhpos : 0 < (h:ℝ)) (hh2 : 2 ≤ h) (hj1 : 1 ≤ j) (hjL : j ≤ L) :
    ((P ^ ((VKAlpha h) ^ (L - j)) * R ^ (-(h:ℝ) * (1 - (VKAlpha h) ^ (L - j)))) ^ (VKAlpha h)) / R
      = P ^ ((VKAlpha h) ^ (L - (j - 1))) * R ^ (-(h:ℝ) * (1 - (VKAlpha h) ^ (L - (j - 1)))) := by
  set A : ℝ := (VKAlpha h) ^ (L - j) with hAdef
  set B : ℝ := (VKAlpha h) ^ (L - (j - 1)) with hBdef
  have hαpos : 0 < VKAlpha h := VKAlpha_pos hh2
  have hApos : 0 < P^A := Real.rpow_pos_of_pos hP0 A
  have hRpos : 0 < R := hR0
  have he_pos : 0 < R ^ (-(h:ℝ)*(1-A)) := Real.rpow_pos_of_pos hRpos _
  have hB : B = A * VKAlpha h := by
    rw [hBdef, hAdef]
    rw [← pow_succ]
    congr 1
    omega
  have hαh : (h:ℝ) * VKAlpha h = (h:ℝ) - 1 := VKAlpha_mul h hhpos
  have hexp_eq : (-(h:ℝ)*(1-A)) * VKAlpha h + (-1) = -(h:ℝ)*(1 - A*VKAlpha h) := by
    nlinarith [hαh]
  calc ((P^A * R ^ (-(h:ℝ)*(1-A))) ^ (VKAlpha h)) / R
      = ((P^A) ^ (VKAlpha h) * (R ^ (-(h:ℝ)*(1-A))) ^ (VKAlpha h)) / R := by
          rw [Real.mul_rpow hApos.le he_pos.le]
    _ = (P ^ (A * VKAlpha h) * R ^ ((-(h:ℝ)*(1-A)) * VKAlpha h)) / R := by
          rw [← Real.rpow_mul hP0.le, ← Real.rpow_mul hRpos.le]
    _ = P ^ (A * VKAlpha h) * R ^ ((-(h:ℝ)*(1-A)) * VKAlpha h) * R ^ (-1 : ℝ) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one]
    _ = P ^ (A * VKAlpha h) * R ^ ((-(h:ℝ)*(1-A)) * VKAlpha h + (-1 : ℝ)) := by
          rw [mul_assoc, ← Real.rpow_add hRpos]
    _ = P ^ (A * VKAlpha h) * R ^ (-(h:ℝ)*(1 - A*VKAlpha h)) := by
          rw [hexp_eq]
    _ = P ^ B * R ^ (-(h:ℝ)*(1 - B)) := by
          rw [← hB]

private lemma eight_mul_lt_P13
    (k h t L : ℕ) (η P R : ℝ)
    (hk : 60 ≤ k) (hh : 51 ≤ h) (hhk : h ≤ k) (htk : t + h = k + 1) (h6t : 6 * t ≤ k)
    (hL1 : 1 ≤ L) (hLh : L ≤ h / 2)
    (hη0 : 0 < η) (hη2 : η ≤ 2/(3*(h:ℝ)))
    (hP1 : 1 < P) (hP0 : 0 < P) (hR : R = P^η) (hR1 : 1 < R) (hR3 : (2/η)^3 ≤ R)
    (hkle : ∀ (h k t : ℕ), t + h = k + 1 → 6 * t ≤ k → (k:ℝ) ≤ 6*((h:ℝ)-1)/5) :
    (8 * ((L * t : ℕ) : ℝ)) ^ 20 < P ^ ((1:ℝ)/3) := by
  have hh51r : (51:ℝ) ≤ (h:ℝ) := by exact_mod_cast hh
  have hhpos : 0 < (h:ℝ) := by positivity
  have ht_le : (t:ℝ) ≤ ((h:ℝ)-1)/5 := by
    have hcast : (t:ℝ) + (h:ℝ) = (k:ℝ) + 1 := by
      have := htk
      have h' : ((t + h : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) := by rw [this]
      push_cast at h'
      exact h'
    have hbk := hkle h k t htk h6t
    linarith
  have hLle : (L:ℝ) ≤ (h:ℝ)/2 := by
    have h2L : 2*L ≤ h := by omega
    have h' : 2*(L:ℝ) ≤ (h:ℝ) := by exact_mod_cast h2L
    linarith
  have ht_nonneg : 0 ≤ (t:ℝ) := by
    have ht1 : 1 ≤ t := by omega
    exact_mod_cast (show 0 ≤ t by omega)
  have hN_le : 8 * ((L*t:ℕ):ℝ) ≤ (h:ℝ)^2 := by
    calc 8 * ((L*t:ℕ):ℝ) = 8 * (L:ℝ) * (t:ℝ) := by push_cast; ring
      _ ≤ 8 * ((h:ℝ)/2) * (((h:ℝ)-1)/5) := by
            apply mul_le_mul (by linarith) ht_le (by positivity) (by positivity)
      _ = (4/5) * ((h:ℝ)*((h:ℝ)-1)) := by ring
      _ ≤ (h:ℝ)^2 := by nlinarith
  have hN_nonneg : 0 ≤ 8 * ((L*t:ℕ):ℝ) := by positivity
  have hN_pow : (8 * ((L*t:ℕ):ℝ))^20 ≤ (h:ℝ)^40 := by
    calc (8 * ((L*t:ℕ):ℝ))^20 ≤ ((h:ℝ)^2)^20 := pow_le_pow_left₀ hN_nonneg hN_le 20
      _ = (h:ℝ)^40 := by rw [← pow_mul]
  have hN_strict : (h:ℝ)^40 < (3*(h:ℝ))^75 := by
    have h1 : (h:ℝ)^40 ≤ (h:ℝ)^75 := pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ h) (by norm_num)
    have h2 : (h:ℝ)^75 < (3*(h:ℝ))^75 := by
      apply pow_lt_pow_left₀ _ (by positivity) (by norm_num : (75:ℕ) ≠ 0)
      nlinarith
    linarith
  have hmul : (h:ℝ) * η ≤ 2/3 := by
    have h' := mul_le_mul_of_nonneg_left hη2 hhpos.le
    have hsimp : (h:ℝ)*(2/(3*(h:ℝ))) = 2/3 := by
      field_simp [hhpos.ne']; ring
    linarith
  have h75η : 75 * η ≤ 1 := by
    have h51η : (51:ℝ)*η ≤ (h:ℝ)*η := mul_le_mul_of_nonneg_right hh51r hη0.le
    have h153 : 153 * η ≤ 2 := by nlinarith [hmul, h51η]
    nlinarith [h153, hη0]
  have h75inv : (75:ℝ) ≤ 1/η := by
    rw [le_div_iff₀ hη0]
    linarith
  have h75_le_inv : (3*(h:ℝ))^75 ≤ (3*(h:ℝ))^(1/η) := by
    rw [← Real.rpow_natCast (3*(h:ℝ)) 75]
    apply Real.rpow_le_rpow_of_exponent_le _ h75inv
    nlinarith
  have h3h_le_div : 3*(h:ℝ) ≤ 2/η := by
    rw [le_div_iff₀ hη0]
    nlinarith [hmul]
  have h3h_le_pow : (3*(h:ℝ))^(1/η) ≤ (2/η)^(1/η) := by
    apply Real.rpow_le_rpow (by positivity) h3h_le_div (by positivity)
  have hEq : ((2/η)^3)^(1/(3*η)) = (2/η)^(1/η) := by
    have hmulr := Real.rpow_mul (x := 2/η) (by positivity : (0:ℝ) ≤ 2/η) ((3:ℕ):ℝ) (1/(3*η))
    have hexp : ((3:ℕ):ℝ) * (1/(3*η)) = 1/η := by
      push_cast
      field_simp [hη0.ne']
    calc ((2/η)^3)^(1/(3*η)) = ((2/η)^((3:ℕ):ℝ))^(1/(3*η)) := by rw [Real.rpow_natCast]
      _ = (2/η)^(((3:ℕ):ℝ)*(1/(3*η))) := hmulr.symm
      _ = (2/η)^(1/η) := by rw [hexp]
  have hR_pow : ((2/η)^3)^(1/(3*η)) ≤ R^(1/(3*η)) := by
    apply Real.rpow_le_rpow (by positivity) hR3 (by positivity)
  have hP13_eq : P ^ ((1:ℝ)/3) = R ^ (1/(3*η)) := by
    have hmulr := Real.rpow_mul (x := P) (by linarith : (0:ℝ) ≤ P) η (1/(3*η))
    have hexp : η * (1/(3*η)) = 1/3 := by
      field_simp [hη0.ne']; ring
    calc P ^ ((1:ℝ)/3) = P ^ (η * (1/(3*η))) := by rw [hexp]
      _ = (P^η)^(1/(3*η)) := hmulr
      _ = R^(1/(3*η)) := by rw [← hR]
  calc (8 * ((L * t : ℕ) : ℝ)) ^ 20
      ≤ (h:ℝ)^40 := hN_pow
    _ < (3*(h:ℝ))^75 := hN_strict
    _ ≤ (3*(h:ℝ))^(1/η) := h75_le_inv
    _ ≤ (2/η)^(1/η) := h3h_le_pow
    _ = ((2/η)^3)^(1/(3*η)) := hEq.symm
    _ ≤ R^(1/(3*η)) := hR_pow
    _ = P ^ ((1:ℝ)/3) := hP13_eq.symm

private lemma VKE_two (k h L : ℕ) (η P : ℝ) (hhpos : 0 < (h:ℝ)) (hL2 : 2 ≤ L) :
    VKE k h L 2 η P = (VKAlpha h) ^ (L - 2) * (4 * Real.log (k:ℝ) / η) := by
  unfold VKE
  have hbr : ((2:ℕ):ℝ) - (((2:ℕ):ℝ)-1)/(h:ℝ) - (h:ℝ) +
      (h:ℝ) * VKAlpha h ^ ((2:ℕ):ℝ) = 0 := by
    rw [show VKAlpha h ^ ((2:ℕ):ℝ) = VKAlpha h ^ 2 from Real.rpow_natCast _ _]
    unfold VKAlpha
    push_cast
    field_simp [hhpos.ne']
    ring
  have hLcast : (L:ℝ) - ((2:ℕ):ℝ) = ((L - 2 : ℕ):ℝ) := by
    rw [Nat.cast_sub hL2]
  rw [hbr]
  have h21 : ((2:ℕ):ℝ) - 1 = 1 := by norm_num
  rw [h21]
  simp only [mul_one, zero_mul, sub_zero]
  rw [hLcast, Real.rpow_natCast]

private lemma VKE_two_gt_log (k h L : ℕ) (η P : ℝ)
    (hh : 51 ≤ h) (hk : 60 ≤ k) (hL2 : 2 ≤ L)
    (hη0 : 0 < η) (hη2 : η ≤ 2/(3*(h:ℝ)))
    (hA : (3/5:ℝ) ≤ (VKAlpha h)^(L-2)) :
    Real.log (k:ℝ) < VKE k h L 2 η P := by
  have hhpos : 0 < (h:ℝ) := by positivity
  rw [VKE_two k h L η P hhpos hL2]
  have hlogk : 0 < Real.log (k:ℝ) := by
    apply Real.log_pos
    exact_mod_cast (show 1 < k by omega)
  have hη_le : η ≤ 1 := by
    have hh51r : (51:ℝ) ≤ (h:ℝ) := by exact_mod_cast hh
    have h3h : (2:ℝ) ≤ 3*(h:ℝ) := by linarith
    have hle1 : 2/(3*(h:ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    linarith
  have h1η : 1 ≤ 1/η := by
    rw [le_div_iff₀ hη0]
    linarith
  have hdiv : Real.log (k:ℝ) ≤ Real.log (k:ℝ) / η := by
    rw [le_div_iff₀ hη0]
    nlinarith [hlogk, hη_le]
  have hcoef_nonneg : 0 ≤ 4 * Real.log (k:ℝ) / η := by positivity
  have hAterm : (3/5) * (4 * Real.log (k:ℝ) / η) ≤
      (VKAlpha h)^(L-2) * (4 * Real.log (k:ℝ) / η) :=
    mul_le_mul_of_nonneg_right hA hcoef_nonneg
  have h2 : Real.log (k:ℝ) < (3/5) * (4 * Real.log (k:ℝ) / η) := by
    have hEq : (3/5) * (4 * Real.log (k:ℝ) / η) = (12/5) * (Real.log (k:ℝ) / η) := by ring
    rw [hEq]
    nlinarith [hdiv, hlogk]
  exact lt_of_lt_of_le h2 hAterm

private lemma VKC_exp_le (k h L t j : ℕ) (η P : ℝ)
    (hj2 : 2 ≤ j) (hjL : j ≤ L) :
    Real.exp ((t:ℝ) * VKE k h L j η P) ≤ VKC k h L t η P := by
  have hLnot : ¬ L ≤ 1 := by omega
  have hmem : j ∈ Finset.Icc 2 L := Finset.mem_Icc.mpr ⟨hj2, hjL⟩
  rw [VKC]
  rw [dif_neg hLnot]
  exact Finset.le_sup' (fun j => Real.exp ((t : ℝ) * VKE k h L j η P)) hmem

private lemma P_R_basic (k h t L : ℕ) (η P R : ℝ)
    (hk : 60 ≤ k) (hh : 51 ≤ h) (hhk : h ≤ k) (htk : t + h = k + 1) (h6t : 6 * t ≤ k)
    (hL1 : 1 ≤ L) (hLh : L ≤ h / 2)
    (hη0 : 0 < η) (hη2 : η ≤ 2 / (3 * (h:ℝ)))
    (hP0 : 0 < P) (hR : R = P ^ η) (hR3 : (2 / η) ^ 3 ≤ R)
    (hkle : ∀ (h k t : ℕ), t + h = k + 1 → 6 * t ≤ k → (k:ℝ) ≤ 6*((h:ℝ)-1)/5) :
    1 < P ∧ 1 < R ∧ 0 < Real.log P ∧ Real.log R = η * Real.log P ∧
    (k:ℝ)^2 < R ∧ (3*(h:ℝ))^3 ≤ R := by
  have hhpos : 0 < (h:ℝ) := by positivity
  have hh51r : (51:ℝ) ≤ (h:ℝ) := by exact_mod_cast hh
  have hη_lt2 : η < 2 := by
    have hle : 2/(3*(h:ℝ)) < 2 := by
      rw [div_lt_iff₀ (by positivity : (0:ℝ) < 3*(h:ℝ))]
      nlinarith
    linarith
  have h2η_gt1 : (1:ℝ) < 2/η := by
    rw [one_lt_div hη0]
    exact hη_lt2
  have hR1 : 1 < R := by
    have h1 : (1:ℝ) < (2/η)^3 := by
      have h0 : (0:ℝ) ≤ 1 := by norm_num
      have := pow_lt_pow_left₀ h2η_gt1 h0 (by norm_num : (3:ℕ) ≠ 0)
      simpa using this
    exact lt_of_lt_of_le h1 hR3
  have hP1 : 1 < P := by
    by_contra hnot
    push_neg at hnot
    have hp := Real.rpow_le_rpow hP0.le hnot hη0.le
    rw [Real.one_rpow] at hp
    have : R ≤ 1 := by linarith [hR ▸ hp]
    linarith
  have hlogP : 0 < Real.log P := Real.log_pos hP1
  have hlogR_eq : Real.log R = η * Real.log P := by
    rw [hR, Real.log_rpow hP0]
  have h3h_le : 3*(h:ℝ) ≤ 2/η := by
    rw [le_div_iff₀ hη0]
    have h' := mul_le_mul_of_nonneg_left hη2 (by positivity : (0:ℝ) ≤ 3*(h:ℝ))
    have hsimp : (3*(h:ℝ)) * (2/(3*(h:ℝ))) = 2 := by field_simp [hhpos.ne']
    linarith
  have hR_3h : (3*(h:ℝ))^3 ≤ R := by
    have h1 : (3*(h:ℝ))^3 ≤ (2/η)^3 := pow_le_pow_left₀ (by positivity) h3h_le 3
    exact le_trans h1 hR3
  have hk2 : (k:ℝ)^2 < R := by
    have hk_le := hkle h k t htk h6t
    have hk_nonneg : (0:ℝ) ≤ (k:ℝ) := by positivity
    have h1 : (k:ℝ)^2 ≤ (6*((h:ℝ)-1)/5)^2 := pow_le_pow_left₀ hk_nonneg hk_le 2
    have h2 : (6*((h:ℝ)-1)/5)^2 < (3*(h:ℝ))^3 := by nlinarith
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 hR_3h)
  exact ⟨hP1, hR1, hlogP, hlogR_eq, hk2, hR_3h⟩

theorem vk42_setup :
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
  ) := by
  intro k h t L η P R hk hhk htk h6t hL1 hLh hη0 hη2 hP0 hR hR3 hcard
  dsimp only
  let Pj : ℕ → ℝ := fun j => P ^ ((VKAlpha h) ^ (L - j))
  let Mj : ℕ → ℝ := fun j => P ^ ((VKAlpha h) ^ (L - j)) *
    R ^ (-(h : ℝ) * (1 - (VKAlpha h) ^ (L - j)))
  let η1 : ℝ := Real.log R / Real.log (Mj 1)
  let CL : ℝ := VKC k h L t η P
  change (51 ≤ h ∧
  1 < P ∧ 1 < R ∧ 0 < Real.log P ∧ Real.log R = η * Real.log P ∧
  (k : ℝ) ^ 2 < R ∧ (3 * (h : ℝ)) ^ 3 ≤ R ∧
  0 < VKAlpha h ∧ VKAlpha h < 1 ∧
  (3 / 5 : ℝ) ≤ (VKAlpha h) ^ L ∧
  (∀ j : ℕ, 1 ≤ j → j ≤ L →
      (3 / 5 : ℝ) ≤ (VKAlpha h) ^ (L - j) ∧ (VKAlpha h) ^ (L - j) ≤ 1) ∧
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
      (Pj j) ^ (VKAlpha h) = Pj (j - 1) ∧ (Mj j) ^ (VKAlpha h) / R = Mj (j - 1)) ∧
  (∀ j : ℕ, 2 ≤ j → j ≤ L →
      Real.exp ((t : ℝ) * VKE k h L j η P) ≤ CL) ∧
  (k : ℝ) ^ t ≤ CL ∧
  (2 ≤ L → (k : ℝ) ^ t < Real.exp ((t : ℝ) * VKE k h L 2 η P)) ∧
  (∀ j : ℕ, 2 ≤ j → j ≤ L →
      0 ≤ (j : ℝ) - ((j : ℝ) - 1) / (h : ℝ) - (h : ℝ) * (1 - (VKAlpha h) ^ j) ∧
      (j : ℝ) - ((j : ℝ) - 1) / (h : ℝ) - (h : ℝ) * (1 - (VKAlpha h) ^ j)
        ≤ ((j : ℝ) ^ 2 - (j : ℝ)) / (2 * (h : ℝ)))) 
  obtain ⟨hkeyA, hkeyB, hexp99, hexpHalf, hexp51, hlogk_le, hkle, hpow_sq,
    hone_sub, hexp_neg_div, hpow_exp⟩ := vk42_numerics
  have hh51 : 51 ≤ h := by omega
  have hh2 : 2 ≤ h := by omega
  have hhpos : 0 < (h:ℝ) := by positivity
  have ht1 : 1 ≤ t := by omega
  have htpos : 0 < (t:ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hηh : (h:ℝ) * η ≤ 2/3 := by
    have h' := mul_le_mul_of_nonneg_left hη2 hhpos.le
    have hsimp : (h:ℝ)*(2/(3*(h:ℝ))) = 2/3 := by field_simp [hhpos.ne']; ring
    linarith
  obtain ⟨hP1, hR1, hlogP, hlogR_eq, hk2, hR_3h⟩ :=
    P_R_basic k h t L η P R hk hh51 hhk htk h6t hL1 hLh hη0 hη2 hP0 hR hR3 hkle
  have hRpos : 0 < R := by linarith
  have hlogR_pos : 0 < Real.log R := Real.log_pos hR1
  have hαpos : 0 < VKAlpha h := VKAlpha_pos hh2
  have hαlt1 : VKAlpha h < 1 := VKAlpha_lt_one hh2
  obtain ⟨hαL, hαjrange⟩ := alpha_pow_range h hh51 L hL1 hLh hexp51 hexp_neg_div
  have hMj_bounds : ∀ j : ℕ, 1 ≤ j → j ≤ L →
      (8 * ((L*t:ℕ):ℝ))^20 < Mj j ∧
      (8 * ((j*t:ℕ):ℝ))^20 < Mj j ∧
      1 < Mj j ∧ Mj j ≤ Pj j ∧ Pj j ≤ P ∧ P^((1:ℝ)/3) ≤ Mj j := by
    intro j hj1 hjL
    have hAr := hαjrange j hj1 hjL
    obtain ⟨hP13_le, hM_le_PA, hPA_le_P, h1_lt_M⟩ :=
      Mj_rpow_bounds h η P R ((VKAlpha h)^(L-j)) hhpos hη0 hηh hP1 hR1 hR hAr.1 hAr.2
    have h8L : (8 * ((L*t:ℕ):ℝ))^20 < P^((1:ℝ)/3) :=
      eight_mul_lt_P13 k h t L η P R hk hh51 hhk htk h6t hL1 hLh hη0 hη2 hP1 hP0 hR hR1 hR3 hkle
    have h8Llt : (8 * ((L*t:ℕ):ℝ))^20 < Mj j := lt_of_lt_of_le h8L hP13_le
    have h8jle : (8 * ((j*t:ℕ):ℝ))^20 ≤ (8 * ((L*t:ℕ):ℝ))^20 := by
      have hjt : j*t ≤ L*t := Nat.mul_le_mul_right t hjL
      have hcast : ((j*t:ℕ):ℝ) ≤ ((L*t:ℕ):ℝ) := by exact_mod_cast hjt
      have hle : 8 * ((j*t:ℕ):ℝ) ≤ 8 * ((L*t:ℕ):ℝ) := by linarith
      exact pow_le_pow_left₀ (by positivity) hle 20
    refine ⟨h8Llt, lt_of_le_of_lt h8jle h8Llt, h1_lt_M, hM_le_PA, hPA_le_P, hP13_le⟩
  let A1 : ℝ := (VKAlpha h)^(L-1)
  let E1 : ℝ := A1 - (h:ℝ)*η*(1 - A1)
  have hA1r : (3/5:ℝ) ≤ A1 ∧ A1 ≤ 1 := by
    have h' := hαjrange 1 (by norm_num) hL1
    exact h'
  obtain ⟨hE1_low0, hE1_up0, hE1_case0⟩ :=
    E1_bounds h L η hh51 hL1 hLh hη0 hηh hexp99 hexpHalf hexp_neg_div hA1r.1 hA1r.2
  have hE1_low : (1/3:ℝ) ≤ E1 := hE1_low0
  have hE1_up : E1 ≤ 1 := hE1_up0
  have hE1_case : (h ≤ 100 ∧ (26/75:ℝ) ≤ E1) ∨ (100 ≤ h ∧ (343/1000:ℝ) ≤ E1) := hE1_case0
  have hE1_pos : 0 < E1 := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/3) hE1_low
  have hE1_le : E1 ≤ 1 := hE1_up
  have hMj1_eq : Mj 1 = P ^ E1 := by
    show P ^ ((VKAlpha h) ^ (L-1)) * R ^ (-(h:ℝ)*(1 - (VKAlpha h)^(L-1))) = P ^ E1
    exact smooth_Mj_eq h η P R A1 hP0 hR
  have hlogM1 : Real.log (Mj 1) = E1 * Real.log P := by
    rw [hMj1_eq, Real.log_rpow hP0]
  have hη1_eq : η1 = η / E1 := by
    show Real.log R / Real.log (Mj 1) = η / E1
    rw [hlogR_eq, hlogM1]
    field_simp [hlogP.ne', hE1_pos.ne']
    ring
  have hη1_pos : 0 < η1 := by rw [hη1_eq]; positivity
  have hη_le_η1 : η ≤ η1 := by
    rw [hη1_eq, le_div_iff₀ hE1_pos]
    nlinarith [hE1_le, hη0]
  have hη1_le_3η : η1 ≤ 3*η := by
    rw [hη1_eq, div_le_iff₀ hE1_pos]
    have hm := mul_le_mul_of_nonneg_left hE1_low (by positivity : (0:ℝ) ≤ 3*η)
    have h3 : (3*η)*(1/3) = η := by ring
    rwa [h3] at hm
  have hratio_eq : η / η1 = E1 := by
    rw [hη1_eq]
    field_simp [hη0.ne', hE1_pos.ne']
  have hratio_case : (h ≤ 100 ∧ (26/75:ℝ) ≤ η/η1) ∨ (100 ≤ h ∧ (343/1000:ℝ) ≤ η/η1) := by
    rcases hE1_case with ⟨hle, hgt⟩ | ⟨hge, hgt⟩
    · left; exact ⟨hle, by rw [hratio_eq]; exact hgt⟩
    · right; exact ⟨hge, by rw [hratio_eq]; exact hgt⟩
  obtain ⟨_, _, h1Mj1, hMj1_le_Pj1, hPj1_le_P, hP13_le_Mj1⟩ := hMj_bounds 1 (by norm_num) hL1
  have hlog_range : ∀ M : ℝ, Mj 1 ≤ M → M ≤ Pj 1 →
      η ≤ Real.log R / Real.log M ∧ Real.log R / Real.log M ≤ η1 := by
    intro M hM1 hM2
    have hM_gt1 : 1 < M := lt_of_lt_of_le h1Mj1 hM1
    have hMpos : 0 < M := by linarith
    have hlogM_pos : 0 < Real.log M := Real.log_pos hM_gt1
    have hM_le_P : M ≤ P := le_trans hM2 hPj1_le_P
    have hlogM_le_logP : Real.log M ≤ Real.log P := Real.log_le_log hMpos hM_le_P
    have hMj1_pos : 0 < Mj 1 := by linarith
    have hlogMj1_pos : 0 < Real.log (Mj 1) := Real.log_pos h1Mj1
    have hlogMj1_le_logM : Real.log (Mj 1) ≤ Real.log M := Real.log_le_log hMj1_pos hM1
    constructor
    · rw [hlogR_eq, le_div_iff₀ hlogM_pos]
      exact mul_le_mul_of_nonneg_left hlogM_le_logP hη0.le
    · show Real.log R / Real.log M ≤ Real.log R / Real.log (Mj 1)
      exact div_le_div_of_nonneg_left hlogR_pos.le hlogMj1_pos hlogMj1_le_logM
  have hident : ∀ j : ℕ, 2 ≤ j → j ≤ L →
      (Pj j)^(VKAlpha h) = Pj (j-1) ∧ (Mj j)^(VKAlpha h) / R = Mj (j-1) := by
    intro j hj2 hjL
    have hj1 : 1 ≤ j := by omega
    constructor
    · exact Pj_pow_eq h L j P hP0 hhpos hj1 hjL
    · exact Mj_pow_eq h L j η P R hP0 hη0 hR hRpos hhpos hh2 hj1 hjL
  have hCL_exp : ∀ j : ℕ, 2 ≤ j → j ≤ L →
      Real.exp ((t:ℝ)*VKE k h L j η P) ≤ CL := by
    intro j hj2 hjL
    exact VKC_exp_le k h L t j η P hj2 hjL
  have hstrict2 : 2 ≤ L → (k:ℝ)^t < Real.exp ((t:ℝ)*VKE k h L 2 η P) := by
    intro hL2
    have hAr2 := hαjrange 2 (by norm_num) hL2
    have hVKEgt := VKE_two_gt_log k h L η P hh51 hk hL2 hη0 hη2 hAr2.1
    have hkpow : (k:ℝ)^t = Real.exp ((t:ℝ)*Real.log (k:ℝ)) := by
      rw [← Real.rpow_natCast (k:ℝ) t, Real.rpow_def_of_pos (by positivity : (0:ℝ) < k)]
      rw [mul_comm]
    rw [hkpow]
    apply Real.exp_lt_exp.mpr
    exact mul_lt_mul_of_pos_left hVKEgt htpos
  have hk_le_CL : (k:ℝ)^t ≤ CL := by
    by_cases hLle1 : L ≤ 1
    · have hCLval : CL = (k:ℝ)^(t:ℝ) := by
        show VKC k h L t η P = (k:ℝ)^(t:ℝ)
        rw [VKC, dif_pos hLle1]
      rw [hCLval, ← Real.rpow_natCast (k:ℝ) t]
    · have hL2 : 2 ≤ L := by omega
      exact le_trans (hstrict2 hL2).le (hCL_exp 2 (by norm_num) hL2)
  have hfj : ∀ j : ℕ, 2 ≤ j → j ≤ L →
      0 ≤ (j : ℝ) - ((j : ℝ) - 1) / (h : ℝ) - (h : ℝ) * (1 - (VKAlpha h) ^ j) ∧
      (j : ℝ) - ((j : ℝ) - 1) / (h : ℝ) - (h : ℝ) * (1 - (VKAlpha h) ^ j)
        ≤ ((j : ℝ) ^ 2 - (j : ℝ)) / (2 * (h : ℝ)) := by
    intro j hj2 hjL
    exact f_bounds h hh2 j hj2 (hpow_sq h hh2)
  refine ⟨hh51, hP1, hR1, hlogP, hlogR_eq, hk2, hR_3h, hαpos, hαlt1, hαL,
    hαjrange, hMj_bounds, hη1_pos, hη_le_η1, hη1_le_3η, hratio_case, hlog_range,
    hident, hCL_exp, hk_le_CL, hstrict2, hfj⟩

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
