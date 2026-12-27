import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.SmoothCount
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.Lemma42
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.Lemma43
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.HolderInterp

noncomputable section

open scoped BigOperators Classical
open Real

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

set_option maxHeartbeats 4000000

/-! ## Elementary numerical estimates for the final assembly of Ford Theorem 4 -/

/-- Taylor lower bound `-log(1-x) ≥ x + x^2/2 + ... + x^6/6` on `[0,1)`. -/
private lemma vkFA_neg_log_one_sub_ge_sum6 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    x + x^2/2 + x^3/3 + x^4/4 + x^5/5 + x^6/6 ≤ -Real.log (1 - x) := by
  let F : ℝ → ℝ := fun t => -Real.log (1 - t) -
    (t + t^2/2 + t^3/3 + t^4/4 + t^5/5 + t^6/6)
  have hderiv : ∀ t ∈ Set.Icc (0:ℝ) x, HasDerivAt F (t^6/(1-t)) t := by
    intro t ht
    have ht1 : 0 < 1 - t := by linarith [ht.2]
    have hlog : HasDerivAt (fun u : ℝ => -Real.log (1 - u)) (1/(1-t)) t := by
      have hlin : HasDerivAt (fun u : ℝ => 1 - u) (-1) t := by
        simpa using (hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)
      have hcomp := (Real.hasDerivAt_log (x := 1 - t) ht1.ne').comp t hlin
      have hneg := hcomp.neg
      convert hneg using 1
      field_simp [ht1.ne']
    have hpoly : HasDerivAt (fun u : ℝ => u + u^2/2 + u^3/3 + u^4/4 + u^5/5 + u^6/6)
        (1 + t + t^2 + t^3 + t^4 + t^5) t := by
      have h1 : HasDerivAt (fun u : ℝ => u) 1 t := hasDerivAt_id t
      have h2 : HasDerivAt (fun u : ℝ => u^2/2) t t := by
        simpa using (hasDerivAt_pow 2 t).div_const 2
      have h3 : HasDerivAt (fun u : ℝ => u^3/3) (t^2) t := by
        simpa using (hasDerivAt_pow 3 t).div_const 3
      have h4 : HasDerivAt (fun u : ℝ => u^4/4) (t^3) t := by
        simpa using (hasDerivAt_pow 4 t).div_const 4
      have h5 : HasDerivAt (fun u : ℝ => u^5/5) (t^4) t := by
        simpa using (hasDerivAt_pow 5 t).div_const 5
      have h6 : HasDerivAt (fun u : ℝ => u^6/6) (t^5) t := by
        simpa using (hasDerivAt_pow 6 t).div_const 6
      have hsum := ((((h1.add h2).add h3).add h4).add h5).add h6
      convert hsum using 1
    have hsub := hlog.sub hpoly
    convert hsub using 1
    field_simp [ht1.ne']
    ring
  have hmono : MonotoneOn F (Set.Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc (0:ℝ) x)
    · intro t ht
      exact (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hderiv t (interior_subset ht)).deriv]
      have htm := (interior_subset ht)
      have ht1 : 0 < 1 - t := by linarith [htm.2]
      exact div_nonneg (pow_nonneg (by linarith [htm.1]) 6) ht1.le
  have h0 : (0:ℝ) ∈ Set.Icc 0 x := ⟨le_rfl, hx0⟩
  have hx : x ∈ Set.Icc 0 x := ⟨hx0, le_rfl⟩
  have hle := hmono h0 hx hx0
  have hle' : 0 ≤ -Real.log (1 - x) - (x + x^2/2 + x^3/3 + x^4/4 + x^5/5 + x^6/6) := by
    simpa [F] using hle
  linarith

/-- The elementary estimate `1 + (1-x) log(1-x)/x ≤ (589/1000)x` for `0 < x ≤ 0.408`. -/
private lemma vkFA_f_one_sub_log_le {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 408/1000) :
    1 + (1 - x) * Real.log (1 - x) / x ≤ (589/1000) * x := by
  have hxlt1 : x < 1 := by linarith
  have hlog := vkFA_neg_log_one_sub_ge_sum6 hx0.le hxlt1
  have hcoef : 0 < (1 - x)/x := by
    apply div_pos (by linarith) hx0
  have h1 := mul_le_mul_of_nonneg_left hlog hcoef.le
  have hL : (1 - x)/x * (x + x^2/2 + x^3/3 + x^4/4 + x^5/5 + x^6/6)
      = (1 - x) * (1 + x/2 + x^2/3 + x^3/4 + x^4/5 + x^5/6) := by
    field_simp [hx0.ne']
    ring
  have hR : (1 - x)/x * (-Real.log (1 - x)) = -((1 - x) * Real.log (1 - x) / x) := by
    field_simp [hx0.ne']
  rw [hL, hR] at h1
  have hlin : 1 + (1 - x) * Real.log (1 - x) / x ≤
      1 - (1 - x) * (1 + x/2 + x^2/3 + x^3/4 + x^4/5 + x^5/6) := by
    linarith
  have hpoly : 1 - (1 - x) * (1 + x/2 + x^2/3 + x^3/4 + x^4/5 + x^5/6)
      = x * (1/2 + x/6 + x^2/12 + x^3/20 + x^4/30 + x^5/6) := by ring
  rw [hpoly] at hlin
  have hx2 : x^2 ≤ (408/1000)^2 := pow_le_pow_left₀ hx0.le hx1 2
  have hx3 : x^3 ≤ (408/1000)^3 := pow_le_pow_left₀ hx0.le hx1 3
  have hx4 : x^4 ≤ (408/1000)^4 := pow_le_pow_left₀ hx0.le hx1 4
  have hx5 : x^5 ≤ (408/1000)^5 := pow_le_pow_left₀ hx0.le hx1 5
  have hQ : (1/2 : ℝ) + x/6 + x^2/12 + x^3/20 + x^4/30 + x^5/6 ≤ 589/1000 := by
    nlinarith [hx1, hx2, hx3, hx4, hx5]
  have := mul_le_mul_of_nonneg_left hQ hx0.le
  linarith

/-- Numerical conversion of the Lemma 4.3 bound: the two main terms fit below
`10.5 log² k/(D k η²)`. -/
private lemma vkFA_E_numeric_bound (k h : ℕ) (D η : ℝ)
    (hk : 60 ≤ k) (hh54 : 54 ≤ h) (hhk : h ≤ k) (hD : 10 ≤ D)
    (hηpos : 0 < η)
    (h18 : 18 / (k : ℝ) ≤ 4 * Real.log (k : ℝ) / (D * (k : ℝ) ^ 2 * η))
    (h04 : 4 * Real.log (k : ℝ) / (D * (k : ℝ) ^ 2 * η) ≤ 0.4) :
    (4 * Real.log (k : ℝ) / η) *
      (1 + (h : ℝ) * ((589/1000 : ℝ) *
        (4 * Real.log (k : ℝ) / (D * (k : ℝ) ^ 2 * η * (1 - 1 / (h : ℝ)))))) ≤
      10.5 * (Real.log (k : ℝ)) ^ 2 / (D * (k : ℝ) * η ^ 2) := by
  have hkpos : (0:ℝ) < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hhpos : (0:ℝ) < (h:ℝ) := by exact_mod_cast (by omega : 0 < h)
  have h54R : (54:ℝ) ≤ (h:ℝ) := by exact_mod_cast hh54
  have hDpos : (0:ℝ) < D := by linarith
  have hLk_pos : 0 < Real.log (k:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  set Lk : ℝ := Real.log (k:ℝ)
  have hden_pos : 0 < D * (k:ℝ)^2 * η := by positivity
  have hmul := (le_div_iff₀ hden_pos).mp h18
  have hDkη_le : D * (k:ℝ) * η ≤ (2/9) * Lk := by
    have hmul2 : (18 / (k:ℝ)) * (D * (k:ℝ)^2 * η) * (k:ℝ) ≤ (4 * Lk) * (k:ℝ) := by
      have htmp := mul_le_mul_of_nonneg_right hmul (le_of_lt hkpos)
      simpa using htmp
    have heq : (18 / (k:ℝ)) * (D * (k:ℝ)^2 * η) * (k:ℝ) = 18 * D * (k:ℝ)^2 * η := by
      field_simp [hkpos.ne']; ring
    rw [heq] at hmul2
    have h2 : (D * (k:ℝ) * η) * (18 * (k:ℝ)) ≤ ((2/9) * Lk) * (18 * (k:ℝ)) := by
      have hL : (D * (k:ℝ) * η) * (18 * (k:ℝ)) = 18 * D * (k:ℝ)^2 * η := by ring
      have hR : ((2/9) * Lk) * (18 * (k:ℝ)) = 4 * Lk * (k:ℝ) := by ring
      rw [hL, hR]; exact hmul2
    exact (mul_le_mul_right (by positivity : (0:ℝ) < 18 * (k:ℝ))).mp h2
  let Base : ℝ := Lk^2 / (D * (k:ℝ) * η^2)
  have hBase_nonneg : 0 ≤ Base := by
    apply div_nonneg (sq_nonneg _)
    positivity
  have hαpos : 0 < (1 - 1 / (h:ℝ)) := by
    have h1 : (1:ℝ)/(h:ℝ) ≤ 1/54 := by
      rw [div_le_div_iff₀ hhpos (by norm_num)]; linarith
    linarith
  have hαinv_le : (1:ℝ)/(1 - 1/(h:ℝ)) ≤ 54/53 := by
    have heq : (1:ℝ)/(1 - 1/(h:ℝ)) = (h:ℝ)/((h:ℝ)-1) := by
      have hh1 : (h:ℝ) - 1 ≠ 0 := by linarith
      field_simp [hhpos.ne', hh1]
    rw [heq]
    have hh1pos : (0:ℝ) < (h:ℝ)-1 := by linarith
    have hfrac : (h:ℝ)/((h:ℝ)-1) = 1 + 1/((h:ℝ)-1) := by
      field_simp [hh1pos.ne']
    rw [hfrac]
    have hle : (1:ℝ)/((h:ℝ)-1) ≤ 1/53 := by
      rw [div_le_div_iff₀ hh1pos (by norm_num)]; linarith
    linarith
  have hterm1 : 4 * Lk / η ≤ (8/9) * Base := by
    have heq : 4 * Lk / η = (4 * D * (k:ℝ) * η / Lk) * Base := by
      simp only [Base]
      field_simp [hLk_pos.ne', hηpos.ne', hDpos.ne', hkpos.ne']
      ring
    rw [heq]
    apply mul_le_mul_of_nonneg_right _ hBase_nonneg
    rw [div_le_iff₀ hLk_pos]
    linarith [hDkη_le]
  have hx_bound : (h:ℝ) * (4 * Lk / (D * (k:ℝ)^2 * η * (1 - 1/(h:ℝ))))
      ≤ 4 * (54/53) * (Lk / (D * (k:ℝ) * η)) := by
    have heq : (h:ℝ) * (4 * Lk / (D * (k:ℝ)^2 * η * (1 - 1/(h:ℝ))))
        = 4 * ((h:ℝ)/(k:ℝ)) * ((1:ℝ)/(1 - 1/(h:ℝ))) * (Lk / (D * (k:ℝ) * η)) := by
      have hα : (1:ℝ)/(1 - 1/(h:ℝ)) = (h:ℝ)/((h:ℝ)-1) := by
        have hh1 : (h:ℝ) - 1 ≠ 0 := by linarith
        field_simp [hhpos.ne', hh1]
      rw [hα]
      have hh1 : (h:ℝ) - 1 ≠ 0 := by linarith
      field_simp [hhpos.ne', hh1, hηpos.ne', hDpos.ne', hkpos.ne']
      ring
    rw [heq]
    have hfrac1 : (h:ℝ)/(k:ℝ) ≤ 1 := by
      rw [div_le_one hkpos]
      exact_mod_cast hhk
    have hprod : 4 * ((h:ℝ)/(k:ℝ)) * ((1:ℝ)/(1 - 1/(h:ℝ)))
        ≤ 4 * 1 * (54/53) := by
      have hstep := mul_le_mul hfrac1 hαinv_le (by positivity) (by norm_num : (0:ℝ) ≤ 1)
      nlinarith [hstep]
    have hQnonneg : 0 ≤ Lk / (D * (k:ℝ) * η) := by positivity
    calc 4 * ((h:ℝ)/(k:ℝ)) * ((1:ℝ)/(1 - 1/(h:ℝ))) * (Lk / (D * (k:ℝ) * η))
        ≤ (4 * 1 * (54/53)) * (Lk / (D * (k:ℝ) * η)) :=
          mul_le_mul_of_nonneg_right hprod hQnonneg
      _ = 4 * (54/53) * (Lk / (D * (k:ℝ) * η)) := by ring
  have hterm2 : (4 * Lk / η) * ((h:ℝ) * ((589/1000 : ℝ) * (4 * Lk / (D * (k:ℝ)^2 * η * (1 - 1/(h:ℝ))))))
      ≤ 16 * (589/1000 : ℝ) * (54/53) * Base := by
    have hrew : (4 * Lk / η) * ((h:ℝ) * ((589/1000 : ℝ) * (4 * Lk / (D * (k:ℝ)^2 * η * (1 - 1/(h:ℝ))))))
        = ((4 * Lk / η) * (589/1000 : ℝ)) * ((h:ℝ) * (4 * Lk / (D * (k:ℝ)^2 * η * (1 - 1/(h:ℝ))))) := by ring
    rw [hrew]
    have hfac_nonneg : 0 ≤ (4 * Lk / η) * (589/1000 : ℝ) := by positivity
    have hstep := mul_le_mul_of_nonneg_left hx_bound hfac_nonneg
    refine le_trans hstep ?_
    have heq : ((4 * Lk / η) * (589/1000 : ℝ)) * (4 * (54/53) * (Lk / (D * (k:ℝ) * η)))
        = 16 * (589/1000 : ℝ) * (54/53) * Base := by
      simp only [Base]
      field_simp [hηpos.ne', hLk_pos.ne', hDpos.ne', hkpos.ne']
      ring
    rw [heq]
  calc (4 * Lk / η) *
      (1 + (h:ℝ) * ((589/1000 : ℝ) * (4 * Lk / (D * (k:ℝ)^2 * η * (1 - 1/(h:ℝ))))))
      = (4 * Lk / η) + (4 * Lk / η) * ((h:ℝ) * ((589/1000 : ℝ) * (4 * Lk / (D * (k:ℝ)^2 * η * (1 - 1/(h:ℝ)))))) := by ring
    _ ≤ (8/9) * Base + 16 * (589/1000 : ℝ) * (54/53) * Base := add_le_add hterm1 hterm2
    _ = ((8/9) + 16 * (589/1000 : ℝ) * (54/53)) * Base := by ring
    _ ≤ 10.5 * Base := by
        apply mul_le_mul_of_nonneg_right _ hBase_nonneg
        norm_num
    _ = 10.5 * (Real.log (k:ℝ))^2 / (D * (k:ℝ) * η^2) := by simp only [Base, Lk]; ring

/-- Bound on `VKE`: combining Lemma 4.3 with the elementary inequality
`1 + (1-x) log(1-x)/x ≤ (589/1000) x` and the numerical conversion. -/
private lemma vkFA_E_bound (k h N j : ℕ) (D η P : ℝ)
    (hk : 60 ≤ k) (hh54 : 54 ≤ h) (hhk : h ≤ k) (hD : 10 ≤ D)
    (hPexp : Real.exp (D * (k:ℝ)^2) ≤ P) (hηpos : 0 < η)
    (h18 : 18 / (k:ℝ) ≤ 4 * Real.log (k:ℝ) / (D * (k:ℝ)^2 * η))
    (h04 : 4 * Real.log (k:ℝ) / (D * (k:ℝ)^2 * η) ≤ 0.4)
    (hj2 : 2 ≤ j) (hjN : j ≤ N) :
    VKE k h N j η P ≤
      10.5 * (Real.log (k:ℝ))^2 / (D * (k:ℝ) * η^2) := by
  have hkpos : (0:ℝ) < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hhpos : (0:ℝ) < (h:ℝ) := by exact_mod_cast (by omega : 0 < h)
  have h54R : (54:ℝ) ≤ (h:ℝ) := by exact_mod_cast hh54
  have hDpos : (0:ℝ) < D := by linarith
  have h2h : 2 ≤ h := by omega
  have h2k : 2 ≤ k := by omega
  have hP1 : 1 ≤ P := by
    have hExp : (1:ℝ) ≤ Real.exp (D * (k:ℝ)^2) :=
      Real.one_le_exp (by positivity)
    exact le_trans hExp hPexp
  have hPpos : 0 < P := lt_of_lt_of_le (Real.exp_pos _) hPexp
  have hApos : 0 < D * (k:ℝ)^2 := by positivity
  have hlogP_ge : D * (k:ℝ)^2 ≤ Real.log P := by
    have h := Real.log_le_log (Real.exp_pos (D * (k:ℝ)^2)) hPexp
    rwa [Real.log_exp] at h
  have hαpos : 0 < VKAlpha h := VKAlpha_pos h2h
  have hαlt : VKAlpha h < 1 := VKAlpha_lt_one h2h
  have hαhalf : (1/2:ℝ) ≤ VKAlpha h := by
    unfold VKAlpha
    have h1 : (1:ℝ)/(h:ℝ) ≤ 1/2 := by
      rw [div_le_div_iff₀ hhpos (by norm_num)]; linarith
    linarith
  have hαinv2 : (1:ℝ)/VKAlpha h ≤ 2 := by
    rw [div_le_iff₀ hαpos]; linarith
  have hαinv5453 : (1:ℝ)/VKAlpha h ≤ 54/53 := by
    have heq : (1:ℝ)/VKAlpha h = (h:ℝ)/((h:ℝ)-1) := by
      unfold VKAlpha
      have hh1 : (h:ℝ) - 1 ≠ 0 := by linarith
      field_simp [hhpos.ne', hh1]
    rw [heq]
    have hh1pos : (0:ℝ) < (h:ℝ) - 1 := by linarith
    have hfrac : (h:ℝ)/((h:ℝ)-1) = 1 + 1/((h:ℝ)-1) := by
      field_simp [hh1pos.ne']
    rw [hfrac]
    have hle : (1:ℝ)/((h:ℝ)-1) ≤ 1/53 := by
      rw [div_le_div_iff₀ hh1pos (by norm_num)]; linarith
    linarith
  let Lk : ℝ := Real.log (k:ℝ)
  have hLk_pos : 0 < Lk := by
    dsimp only [Lk]
    exact Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  let w : ℝ := 4 * Lk / (D * (k:ℝ)^2 * η * VKAlpha h)
  have hBeq : w = (4 * Lk / (D * (k:ℝ)^2 * η)) * (1 / VKAlpha h) := by
    dsimp only [w]
    field_simp [hαpos.ne', hηpos.ne', hkpos.ne', hDpos.ne']
  have hB0 : 0 ≤ 4 * Lk / (D * (k:ℝ)^2 * η) := by
    apply div_nonneg (by linarith) (by positivity)
  have hw_lt1 : w < 1 := by
    rw [hBeq]
    have h1 := mul_le_mul_of_nonneg_left hαinv2 hB0
    have h2 : (4 * Lk / (D * (k:ℝ)^2 * η)) * 2 ≤ 0.4 * 2 :=
      mul_le_mul_of_nonneg_right h04 (by norm_num)
    linarith
  have hw_le : w ≤ 408/1000 := by
    rw [hBeq]
    have h1 : (4 * Lk / (D * (k:ℝ)^2 * η)) * (1 / VKAlpha h)
        ≤ (4 * Lk / (D * (k:ℝ)^2 * η)) * (54/53) :=
      mul_le_mul_of_nonneg_left hαinv5453 hB0
    have h2 : (4 * Lk / (D * (k:ℝ)^2 * η)) * (54/53) ≤ 0.4 * (54/53) :=
      mul_le_mul_of_nonneg_right h04 (by norm_num)
    have h3 : (0.4:ℝ) * (54/53) ≤ 408/1000 := by norm_num
    linarith
  have hw_pos : 0 < w := by
    dsimp only [w]
    exact div_pos (by linarith) (mul_pos (mul_pos (mul_pos hDpos (pow_pos hkpos 2)) hηpos) hαpos)
  have hf := vkFA_f_one_sub_log_le (x := w) hw_pos hw_le
  have hE43 := vk_lemma43 k h N η P (D * (k:ℝ)^2) h2h h2k hP1 hηpos hApos hlogP_ge hw_lt1 j hj2 hjN
  have hmlog : (h:ℝ) * (1 + (1 - w) * Real.log (1 - w) / w)
      ≤ (h:ℝ) * ((589/1000:ℝ) * w) :=
    mul_le_mul_of_nonneg_left hf (by linarith)
  have hinside : 1 + (h:ℝ) * (1 + (1 - w) * Real.log (1 - w) / w)
      ≤ 1 + (h:ℝ) * ((589/1000:ℝ) * w) := by linarith
  have hstep : VKE k h N j η P ≤
      (4 * Lk / η) * (1 + (h:ℝ) * ((589/1000:ℝ) *
        (4 * Lk / (D * (k:ℝ)^2 * η * VKAlpha h)))) := by
    calc VKE k h N j η P
        ≤ (4 * Lk / η) * (1 + (h:ℝ) * (1 + (1 - w) * Real.log (1 - w) / w)) := hE43
      _ ≤ (4 * Lk / η) * (1 + (h:ℝ) * ((589/1000:ℝ) * w)) :=
          mul_le_mul_of_nonneg_left hinside (by positivity)
      _ = (4 * Lk / η) * (1 + (h:ℝ) * ((589/1000:ℝ) *
            (4 * Lk / (D * (k:ℝ)^2 * η * VKAlpha h)))) := by dsimp only [w]
  exact le_trans hstep (vkFA_E_numeric_bound k h D η hk hh54 hhk hD hηpos h18 h04)

/-- Bound on `VKC` for `N ≥ 2`: every `exp(t VKE)` is at most
`exp(10.5 t log² k/(D k η²))`. -/
private lemma vkFA_C_bound (k h N t : ℕ) (D η P : ℝ)
    (hk : 60 ≤ k) (hh54 : 54 ≤ h) (hhk : h ≤ k) (hD : 10 ≤ D)
    (hPexp : Real.exp (D * (k:ℝ)^2) ≤ P) (hηpos : 0 < η)
    (h18 : 18 / (k:ℝ) ≤ 4 * Real.log (k:ℝ) / (D * (k:ℝ)^2 * η))
    (h04 : 4 * Real.log (k:ℝ) / (D * (k:ℝ)^2 * η) ≤ 0.4)
    (ht1 : 1 ≤ t) (hN2 : 2 ≤ N) :
    VKC k h N t η P ≤
      Real.exp (10.5 * (t:ℝ) * (Real.log (k:ℝ))^2 / (D * (k:ℝ) * η^2)) := by
  have hNnot : ¬ N ≤ 1 := by omega
  simp only [VKC, dif_neg hNnot]
  apply Finset.sup'_le
  intro j hj
  rw [Finset.mem_Icc] at hj
  have hE := vkFA_E_bound k h N j D η P hk hh54 hhk hD hPexp hηpos h18 h04 hj.1 hj.2
  rw [Real.exp_le_exp]
  have htR : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  calc (t:ℝ) * VKE k h N j η P
      ≤ (t:ℝ) * (10.5 * (Real.log (k:ℝ))^2 / (D * (k:ℝ) * η^2)) :=
        mul_le_mul_of_nonneg_left hE htR.le
    _ = 10.5 * (t:ℝ) * (Real.log (k:ℝ))^2 / (D * (k:ℝ) * η^2) := by ring


/-! ## The main quantities in the final assembly -/

/-- The logarithmic constant `10.5 t log² k/(D k η²)`. -/
private def vkFA_C (k t : ℕ) (D η : ℝ) : ℝ :=
  10.5 * (t : ℝ) * (Real.log (k : ℝ)) ^ 2 / (D * (k : ℝ) * η ^ 2)

/-- The factor `a_N = t N ((1/η+h) α^{N-1} - h)` in the `(10η)` power. -/
private def vkFA_a (h t N : ℕ) (η : ℝ) : ℝ :=
  (t : ℝ) * (N : ℝ) * ((1 / η + (h : ℝ)) * (VKAlpha h) ^ ((N : ℝ) - 1) - (h : ℝ))

/-- The factor `p_N = (t/2) N(N-1)` in the `(e² R)` power. -/
private def vkFA_p (t N : ℕ) : ℝ :=
  (t : ℝ) / 2 * (N : ℝ) * ((N : ℝ) - 1)

/-- The factor `q_N = 2Nt - (t/2)(h+k) + Δ_N` in the `P` power. -/
private def vkFA_q (k h t N : ℕ) : ℝ :=
  2 * (N : ℝ) * (t : ℝ) - ((t : ℝ) / 2) * ((h : ℝ) + (k : ℝ)) + VKDelta h t N

/-- The right-hand bound after applying Lemma 4.2 at `L` and replacing `C_L` by its
`exp(10.5 t log² k/(D k η²))` estimate. -/
private def vkFA_B (k h t N : ℕ) (D η P : ℝ) : ℝ :=
  (10 * η) ^ (vkFA_a h t N η) * Real.exp (vkFA_C k t D η) *
    (Real.exp 2 * P ^ η) ^ (vkFA_p t N) * P ^ (vkFA_q k h t N)

/-- The target right-hand side of `VKSmoothSystemStatement`. -/
private def vkFA_T (k h t s : ℕ) (D η P : ℝ) : ℝ :=
  Real.exp ((s : ℝ) ^ 2 / (t : ℝ) + vkFA_C k t D η -
      (s : ℝ) * ((1 / η + (h : ℝ)) * (VKAlpha h) ^ ((s : ℝ) / (t : ℝ)) - (h : ℝ)) *
        Real.log (1 / (10 * η))) *
    P ^ (2 * (s : ℝ) - ((t : ℝ) / 2) * ((h : ℝ) + (k : ℝ)) +
      (t : ℝ) * ((t : ℝ) - 1) / 2 + η * (s : ℝ) ^ 2 / (2 * (t : ℝ)) +
      (h : ℝ) * (t : ℝ) * Real.exp (-(s : ℝ) / ((h : ℝ) * (t : ℝ))))

private lemma vkFA_B_pos (k h t N : ℕ) (D η P : ℝ)
    (hPpos : 0 < P) (hηpos : 0 < η) : 0 < vkFA_B k h t N D η P := by
  have h10ηpos : 0 < 10 * η := by linarith
  have hRpos : 0 < P ^ η := Real.rpow_pos_of_pos hPpos η
  have hExp2Rpos : 0 < Real.exp 2 * P ^ η := mul_pos (Real.exp_pos 2) hRpos
  simp only [vkFA_B]
  exact mul_pos
    (mul_pos
      (mul_pos (Real.rpow_pos_of_pos h10ηpos _) (Real.exp_pos _))
      (Real.rpow_pos_of_pos hExp2Rpos _))
    (Real.rpow_pos_of_pos hPpos _)

private lemma vkFA_T_pos (k h t s : ℕ) (D η P : ℝ) (hPpos : 0 < P) :
    0 < vkFA_T k h t s D η P := by
  simp only [vkFA_T]
  exact mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hPpos _)

private lemma vkFA_log_B (k h t N : ℕ) (D η P : ℝ)
    (hPpos : 0 < P) (hηpos : 0 < η) :
    Real.log (vkFA_B k h t N D η P) =
      vkFA_a h t N η * Real.log (10 * η) + vkFA_C k t D η +
        vkFA_p t N * (2 + η * Real.log P) + vkFA_q k h t N * Real.log P := by
  have h10ηpos : 0 < 10 * η := by linarith
  have hRpos : 0 < P ^ η := Real.rpow_pos_of_pos hPpos η
  have hExp2Rpos : 0 < Real.exp 2 * P ^ η := mul_pos (Real.exp_pos 2) hRpos
  have hb1 : 0 < (10 * η) ^ (vkFA_a h t N η) := Real.rpow_pos_of_pos h10ηpos _
  have hb2 : 0 < Real.exp (vkFA_C k t D η) := Real.exp_pos _
  have hb3 : 0 < (Real.exp 2 * P ^ η) ^ (vkFA_p t N) := Real.rpow_pos_of_pos hExp2Rpos _
  have hb4 : 0 < P ^ (vkFA_q k h t N) := Real.rpow_pos_of_pos hPpos _
  have hlogE : Real.log (Real.exp 2 * P ^ η) = 2 + η * Real.log P := by
    rw [Real.log_mul (by norm_num : (Real.exp 2) ≠ 0) (ne_of_gt hRpos),
      Real.log_exp, Real.log_rpow hPpos]
  simp only [vkFA_B]
  rw [Real.log_mul (mul_ne_zero (mul_ne_zero (ne_of_gt hb1) (ne_of_gt hb2)) (ne_of_gt hb3))
      (ne_of_gt hb4)]
  rw [Real.log_mul (mul_ne_zero (ne_of_gt hb1) (ne_of_gt hb2)) (ne_of_gt hb3)]
  rw [Real.log_mul (ne_of_gt hb1) (ne_of_gt hb2)]
  rw [Real.log_rpow h10ηpos, Real.log_exp, Real.log_rpow hExp2Rpos,
    Real.log_rpow hPpos, hlogE]
  try ring

private lemma vkFA_log_T (k h t s : ℕ) (D η P : ℝ) (hPpos : 0 < P) :
    Real.log (vkFA_T k h t s D η P) =
      ((s : ℝ) ^ 2 / (t : ℝ) + vkFA_C k t D η -
        (s : ℝ) * ((1 / η + (h : ℝ)) * (VKAlpha h) ^ ((s : ℝ) / (t : ℝ)) - (h : ℝ)) *
          Real.log (1 / (10 * η))) +
      (2 * (s : ℝ) - ((t : ℝ) / 2) * ((h : ℝ) + (k : ℝ)) +
        (t : ℝ) * ((t : ℝ) - 1) / 2 + η * (s : ℝ) ^ 2 / (2 * (t : ℝ)) +
        (h : ℝ) * (t : ℝ) * Real.exp (-(s : ℝ) / ((h : ℝ) * (t : ℝ)))) *
        Real.log P := by
  simp only [vkFA_T]
  rw [Real.log_mul (ne_of_gt (Real.exp_pos _))
    (ne_of_gt (Real.rpow_pos_of_pos hPpos _)), Real.log_exp, Real.log_rpow hPpos]

/-- The logarithmic convex-combination comparison at the heart of the final assembly. -/
private lemma vkFA_log_comb_le
    (k h t s L u : ℕ) (D η P w0 w1 : ℝ)
    (hk : 60 ≤ k) (hh54 : 54 ≤ h) (hhk : h ≤ k) (hD : 10 ≤ D)
    (hPexp : Real.exp (D * (k : ℝ) ^ 2) ≤ P) (hηpos : 0 < η)
    (h10η_le : 10 * η ≤ 1)
    (hL1 : 1 ≤ L) (hsdecomp : L * t + u = s) (hu_lt : u < t)
    (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1) (hwsum : w0 + w1 = 1)
    (hNsum : w0 * (L : ℝ) + w1 * ((L + 1 : ℕ) : ℝ) = (s : ℝ) / (t : ℝ)) :
    w0 * Real.log (vkFA_B k h t L D η P) +
      w1 * Real.log (vkFA_B k h t (L + 1) D η P) ≤
      Real.log (vkFA_T k h t s D η P) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hDpos : 0 < D := by linarith
  have hPpos : 0 < P := lt_of_lt_of_le (Real.exp_pos _) hPexp
  have hP1 : 1 ≤ P := by
    have hExp : (1 : ℝ) ≤ Real.exp (D * (k : ℝ) ^ 2) := Real.one_le_exp (by positivity)
    exact le_trans hExp hPexp
  have h2h : 2 ≤ h := by omega
  have hαpos : 0 < VKAlpha h := VKAlpha_pos h2h
  have hαlt : VKAlpha h < 1 := VKAlpha_lt_one h2h
  have h10ηpos : 0 < 10 * η := by linarith
  have hlogP_nonneg : 0 ≤ Real.log P := Real.log_nonneg hP1
  have hlog_inv_nonneg : 0 ≤ Real.log (1 / (10 * η)) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ h10ηpos]
    linarith
  have hlog_inv_eq : Real.log (1 / (10 * η)) = -Real.log (10 * η) := by
    rw [one_div, Real.log_inv]
  have hL1cast : ((L + 1 : ℕ) : ℝ) = (L : ℝ) + 1 := by push_cast; ring
  have hNsum' : w0 * (L : ℝ) + w1 * ((L : ℝ) + 1) = (s : ℝ) / (t : ℝ) := by
    simpa [hL1cast] using hNsum
  have hscast : (s : ℝ) = (L : ℝ) * (t : ℝ) + (u : ℝ) := by
    have h := congrArg (fun n : ℕ => (n : ℝ)) hsdecomp
    push_cast at h
    linarith
  have hsdiv : (s : ℝ) / (t : ℝ) = (L : ℝ) + (u : ℝ) / (t : ℝ) := by
    rw [hscast]
    field_simp [htpos.ne']
    try ring
  have hw0' : w0 = 1 - w1 := by linarith
  have hw1_eq : w1 = (u : ℝ) / (t : ℝ) := by
    have h := hNsum'
    rw [hw0'] at h
    have hsimp : (1 - w1) * (L : ℝ) + w1 * ((L : ℝ) + 1) = (L : ℝ) + w1 := by ring
    rw [hsimp, hsdiv] at h
    linarith
  -- the three coefficient comparisons
  have hApow : s * ((1 / η + (h : ℝ)) * VKAlpha h ^ ((s : ℝ) / (t : ℝ)) - (h : ℝ)) ≤
      w0 * vkFA_a h t L η + w1 * vkFA_a h t (L + 1) η := by
    have hu_nonneg : (0 : ℝ) ≤ (u : ℝ) / (t : ℝ) := by positivity
    have hpow1 : VKAlpha h ^ ((s : ℝ) / (t : ℝ)) ≤ VKAlpha h ^ ((L : ℝ) - 1) := by
      apply Real.rpow_le_rpow_of_exponent_ge hαpos hαlt.le
      linarith [hsdiv, hu_nonneg]
    have hpow2 : VKAlpha h ^ ((s : ℝ) / (t : ℝ)) ≤ VKAlpha h ^ ((L : ℝ)) := by
      apply Real.rpow_le_rpow_of_exponent_ge hαpos hαlt.le
      linarith [hsdiv, hu_nonneg]
    have hsum_pow :
        (w0 * (L : ℝ) + w1 * ((L : ℝ) + 1)) * VKAlpha h ^ ((s : ℝ) / (t : ℝ)) ≤
          w0 * (L : ℝ) * VKAlpha h ^ ((L : ℝ) - 1) +
            w1 * ((L : ℝ) + 1) * VKAlpha h ^ ((L : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hpow1 (mul_nonneg hw0 (by positivity : (0 : ℝ) ≤ (L : ℝ)))
      have h2 := mul_le_mul_of_nonneg_left hpow2 (mul_nonneg hw1 (by positivity : (0 : ℝ) ≤ (L : ℝ) + 1))
      nlinarith [h1, h2]
    have hgpos : 0 < 1 / η + (h : ℝ) := by positivity
    have ha0 : vkFA_a h t L η =
        (t : ℝ) * (L : ℝ) * ((1 / η + (h : ℝ)) * VKAlpha h ^ ((L : ℝ) - 1) - (h : ℝ)) := rfl
    have ha1 : vkFA_a h t (L + 1) η =
        (t : ℝ) * ((L : ℝ) + 1) * ((1 / η + (h : ℝ)) * VKAlpha h ^ ((L : ℝ)) - (h : ℝ)) := by
      simp only [vkFA_a, hL1cast]
      have hexp : (L : ℝ) + 1 - 1 = (L : ℝ) := by ring
      rw [hexp]
    have hLHS_eq : w0 * vkFA_a h t L η + w1 * vkFA_a h t (L + 1) η =
        (t : ℝ) * ((1 / η + (h : ℝ)) *
            (w0 * (L : ℝ) * VKAlpha h ^ ((L : ℝ) - 1) +
              w1 * ((L : ℝ) + 1) * VKAlpha h ^ ((L : ℝ))) -
          (h : ℝ) * (w0 * (L : ℝ) + w1 * ((L : ℝ) + 1))) := by
      rw [ha0, ha1]
      ring
    calc s * ((1 / η + (h : ℝ)) * VKAlpha h ^ ((s : ℝ) / (t : ℝ)) - (h : ℝ))
        = (t : ℝ) * (((1 / η + (h : ℝ)) * VKAlpha h ^ ((s : ℝ) / (t : ℝ)) - (h : ℝ)) *
              ((s : ℝ) / (t : ℝ))) := by
          field_simp [htpos.ne']
          ring
      _ = (t : ℝ) * ((1 / η + (h : ℝ)) *
              ((w0 * (L : ℝ) + w1 * ((L : ℝ) + 1)) * VKAlpha h ^ ((s : ℝ) / (t : ℝ))) -
            (h : ℝ) * (w0 * (L : ℝ) + w1 * ((L : ℝ) + 1))) := by
          rw [hNsum']; ring
      _ ≤ (t : ℝ) * ((1 / η + (h : ℝ)) *
              (w0 * (L : ℝ) * VKAlpha h ^ ((L : ℝ) - 1) +
                w1 * ((L : ℝ) + 1) * VKAlpha h ^ ((L : ℝ))) -
            (h : ℝ) * (w0 * (L : ℝ) + w1 * ((L : ℝ) + 1))) := by
          apply mul_le_mul_of_nonneg_left _ htpos.le
          have hm := mul_le_mul_of_nonneg_left hsum_pow hgpos.le
          nlinarith [hm]
      _ = w0 * vkFA_a h t L η + w1 * vkFA_a h t (L + 1) η := by
          rw [hLHS_eq]
  have hPsum : 2 * (w0 * vkFA_p t L + w1 * vkFA_p t (L + 1)) ≤ (s : ℝ) ^ 2 / (t : ℝ) := by
    have hp0 : vkFA_p t L = (t : ℝ) / 2 * (L : ℝ) * ((L : ℝ) - 1) := rfl
    have hp1 : vkFA_p t (L + 1) = (t : ℝ) / 2 * ((L : ℝ) + 1) * (L : ℝ) := by
      simp only [vkFA_p, hL1cast]
      have hexp : (L : ℝ) + 1 - 1 = (L : ℝ) := by ring
      rw [hexp]
    have hexpr : w0 * (L : ℝ) * ((L : ℝ) - 1) + w1 * ((L : ℝ) + 1) * (L : ℝ) =
        ((s : ℝ) / (t : ℝ)) ^ 2 - w1 ^ 2 - (L : ℝ) := by
      have hEq : w0 * (L : ℝ) * ((L : ℝ) - 1) + w1 * ((L : ℝ) + 1) * (L : ℝ) =
          (w0 * (L : ℝ) + w1 * ((L : ℝ) + 1)) ^ 2 - w1 ^ 2 - (L : ℝ) := by
        rw [hw0']; ring
      rw [hEq, hNsum']
    have hEle : w0 * (L : ℝ) * ((L : ℝ) - 1) + w1 * ((L : ℝ) + 1) * (L : ℝ) ≤
        ((s : ℝ) / (t : ℝ)) ^ 2 := by
      rw [hexpr]
      nlinarith [sq_nonneg w1, (Nat.cast_nonneg L : (0:ℝ) ≤ (L:ℝ))]
    have hEq2 : 2 * (w0 * vkFA_p t L + w1 * vkFA_p t (L + 1)) =
        (t : ℝ) * (w0 * (L : ℝ) * ((L : ℝ) - 1) + w1 * ((L : ℝ) + 1) * (L : ℝ)) := by
      rw [hp0, hp1]; ring
    rw [hEq2]
    calc (t : ℝ) * (w0 * (L : ℝ) * ((L : ℝ) - 1) + w1 * ((L : ℝ) + 1) * (L : ℝ))
        ≤ (t : ℝ) * ((s : ℝ) / (t : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left hEle htpos.le
      _ = (s : ℝ) ^ 2 / (t : ℝ) := by field_simp [htpos.ne']; ring
  have hPsum_half : w0 * vkFA_p t L + w1 * vkFA_p t (L + 1) ≤ (s : ℝ) ^ 2 / (2 * (t : ℝ)) := by
    have : (s : ℝ) ^ 2 / (2 * (t : ℝ)) = ((s : ℝ) ^ 2 / (t : ℝ)) / 2 := by
      rw [div_div, mul_comm]
    rw [this]
    linarith [hPsum]
  have hΔbound : w0 * VKDelta h t L + w1 * VKDelta h t (L + 1) ≤
      (t : ℝ) * ((t : ℝ) - 1) / 2 +
        (h : ℝ) * (t : ℝ) * Real.exp (-(s : ℝ) / ((h : ℝ) * (t : ℝ))) := by
    have hpow_succ : VKAlpha h ^ (((L + 1 : ℕ) : ℝ)) =
        VKAlpha h ^ ((L : ℝ)) * VKAlpha h := by
      rw [hL1cast, Real.rpow_add hαpos, Real.rpow_one]
    have hLpow_le : VKAlpha h ^ ((L : ℝ)) ≤ Real.exp (-(L : ℝ) / (h : ℝ)) := by
      rw [Real.rpow_natCast]
      have hαle : VKAlpha h ≤ Real.exp (-(1 / (h : ℝ))) := by
        have hexp := Real.add_one_le_exp (-(1 / (h : ℝ)))
        have heq : -(1 / (h : ℝ)) + 1 = 1 - 1 / (h : ℝ) := by ring
        rw [heq] at hexp
        exact hexp
      calc VKAlpha h ^ L ≤ (Real.exp (-(1 / (h : ℝ)))) ^ L :=
            pow_le_pow_left₀ hαpos.le hαle L
        _ = Real.exp ((L : ℝ) * (-(1 / (h : ℝ)))) := by
            rw [← Real.exp_nat_mul]
        _ = Real.exp (-(L : ℝ) / (h : ℝ)) := by congr 1; ring
    have hu_frac_nonneg : 0 ≤ (u : ℝ) / ((h : ℝ) * (t : ℝ)) := by positivity
    have hu_frac_le_one : (u : ℝ) / ((h : ℝ) * (t : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity : (0 : ℝ) < (h : ℝ) * (t : ℝ))]
      have hu_le_t : (u : ℝ) ≤ (t : ℝ) := by exact_mod_cast (le_of_lt hu_lt)
      have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast (by omega : 1 ≤ h)
      nlinarith [hu_le_t, hh1, htpos]
    have hlin_le : 1 - (u : ℝ) / ((h : ℝ) * (t : ℝ)) ≤
        Real.exp (-((u : ℝ) / ((h : ℝ) * (t : ℝ)))) := by
      have h := Real.add_one_le_exp (-((u : ℝ) / ((h : ℝ) * (t : ℝ))))
      linarith
    have hlin_nonneg : 0 ≤ 1 - (u : ℝ) / ((h : ℝ) * (t : ℝ)) := by linarith
    have hprod_le : VKAlpha h ^ ((L : ℝ)) * (1 - (u : ℝ) / ((h : ℝ) * (t : ℝ))) ≤
        Real.exp (-(L : ℝ) / (h : ℝ)) *
          Real.exp (-((u : ℝ) / ((h : ℝ) * (t : ℝ)))) :=
      mul_le_mul hLpow_le hlin_le hlin_nonneg (Real.exp_pos _).le
    have hexp_eq : Real.exp (-(L : ℝ) / (h : ℝ)) *
          Real.exp (-((u : ℝ) / ((h : ℝ) * (t : ℝ)))) =
        Real.exp (-(s : ℝ) / ((h : ℝ) * (t : ℝ))) := by
      rw [← Real.exp_add]
      congr 1
      field_simp [hhpos.ne', htpos.ne']
      rw [hscast]
      ring
    have hαlin : w0 * VKAlpha h ^ ((L : ℝ)) + w1 * VKAlpha h ^ (((L + 1 : ℕ) : ℝ)) =
        VKAlpha h ^ ((L : ℝ)) * (1 - (u : ℝ) / ((h : ℝ) * (t : ℝ))) := by
      rw [hpow_succ, hw0', hw1_eq]
      have hαval : VKAlpha h = 1 - 1 / (h : ℝ) := rfl
      rw [hαval]
      field_simp [hhpos.ne', htpos.ne']
      ring
    have hpowbound : w0 * VKAlpha h ^ ((L : ℝ)) + w1 * VKAlpha h ^ (((L + 1 : ℕ) : ℝ)) ≤
        Real.exp (-(s : ℝ) / ((h : ℝ) * (t : ℝ))) := by
      rw [hαlin]
      exact le_trans hprod_le (le_of_eq hexp_eq)
    simp only [VKDelta]
    calc w0 * ((t : ℝ) * ((t : ℝ) - 1) / 2 + (h : ℝ) * (t : ℝ) * VKAlpha h ^ ((L : ℝ))) +
          w1 * ((t : ℝ) * ((t : ℝ) - 1) / 2 +
            (h : ℝ) * (t : ℝ) * VKAlpha h ^ (((L + 1 : ℕ) : ℝ)))
        = ((t : ℝ) * ((t : ℝ) - 1) / 2) * (w0 + w1) +
            (h : ℝ) * (t : ℝ) * (w0 * VKAlpha h ^ ((L : ℝ)) +
              w1 * VKAlpha h ^ (((L + 1 : ℕ) : ℝ))) := by ring
      _ ≤ ((t : ℝ) * ((t : ℝ) - 1) / 2) * (w0 + w1) +
            (h : ℝ) * (t : ℝ) * Real.exp (-(s : ℝ) / ((h : ℝ) * (t : ℝ))) := by
          have hm := mul_le_mul_of_nonneg_left hpowbound (by positivity : (0 : ℝ) ≤ (h : ℝ) * (t : ℝ))
          linarith
      _ = (t : ℝ) * ((t : ℝ) - 1) / 2 +
            (h : ℝ) * (t : ℝ) * Real.exp (-(s : ℝ) / ((h : ℝ) * (t : ℝ))) := by
          rw [hwsum]; ring
  have hq0 : vkFA_q k h t L =
      2 * (L : ℝ) * (t : ℝ) - ((t : ℝ) / 2) * ((h : ℝ) + (k : ℝ)) + VKDelta h t L := rfl
  have hq1 : vkFA_q k h t (L + 1) =
      2 * ((L : ℝ) + 1) * (t : ℝ) - ((t : ℝ) / 2) * ((h : ℝ) + (k : ℝ)) +
        VKDelta h t (L + 1) := by
    simp only [vkFA_q, hL1cast]
  have hQcomb_eq : w0 * vkFA_q k h t L + w1 * vkFA_q k h t (L + 1) =
      2 * (s : ℝ) - ((t : ℝ) / 2) * ((h : ℝ) + (k : ℝ)) +
        (w0 * VKDelta h t L + w1 * VKDelta h t (L + 1)) := by
    rw [hq0, hq1]
    have hsumt : (w0 * (L : ℝ) + w1 * ((L : ℝ) + 1)) * (t : ℝ) = (s : ℝ) := by
      rw [hNsum']; field_simp [htpos.ne']
    have h2s : w0 * ((L : ℝ) * (t : ℝ)) + w1 * (((L : ℝ) + 1) * (t : ℝ)) = (s : ℝ) := by
      calc w0 * ((L : ℝ) * (t : ℝ)) + w1 * (((L : ℝ) + 1) * (t : ℝ))
          = (w0 * (L : ℝ) + w1 * ((L : ℝ) + 1)) * (t : ℝ) := by ring
        _ = s := hsumt
    calc w0 * (2 * (L : ℝ) * (t : ℝ) - (t : ℝ) / 2 * ((h : ℝ) + (k : ℝ)) + VKDelta h t L)
          + w1 * (2 * ((L : ℝ) + 1) * (t : ℝ) - (t : ℝ) / 2 * ((h : ℝ) + (k : ℝ)) +
              VKDelta h t (L + 1))
        = 2 * (w0 * ((L : ℝ) * (t : ℝ)) + w1 * (((L : ℝ) + 1) * (t : ℝ)))
            - ((t : ℝ) / 2 * ((h : ℝ) + (k : ℝ))) * (w0 + w1)
            + (w0 * VKDelta h t L + w1 * VKDelta h t (L + 1)) := by ring
      _ = 2 * (s : ℝ) - ((t : ℝ) / 2) * ((h : ℝ) + (k : ℝ))
            + (w0 * VKDelta h t L + w1 * VKDelta h t (L + 1)) := by
            rw [h2s, hwsum]; ring
  have hQsum : η * (w0 * vkFA_p t L + w1 * vkFA_p t (L + 1)) +
        (w0 * vkFA_q k h t L + w1 * vkFA_q k h t (L + 1)) ≤
      2 * (s : ℝ) - ((t : ℝ) / 2) * ((h : ℝ) + (k : ℝ)) +
        (t : ℝ) * ((t : ℝ) - 1) / 2 + η * (s : ℝ) ^ 2 / (2 * (t : ℝ)) +
        (h : ℝ) * (t : ℝ) * Real.exp (-(s : ℝ) / ((h : ℝ) * (t : ℝ))) := by
    rw [hQcomb_eq]
    have hPη := mul_le_mul_of_nonneg_left hPsum_half hηpos.le
    have hPη' : η * (w0 * vkFA_p t L + w1 * vkFA_p t (L + 1)) ≤
        η * (s : ℝ) ^ 2 / (2 * (t : ℝ)) := by
      have heq : η * ((s : ℝ) ^ 2 / (2 * (t : ℝ))) = η * (s : ℝ) ^ 2 / (2 * (t : ℝ)) := by ring
      rwa [heq] at hPη
    linarith [hΔbound, hPη']
  -- assemble the logarithms
  have hB1 := vkFA_log_B k h t L D η P hPpos hηpos
  have hB2 := vkFA_log_B k h t (L + 1) D η P hPpos hηpos
  have hlog_alg : w0 * Real.log (vkFA_B k h t L D η P) +
        w1 * Real.log (vkFA_B k h t (L + 1) D η P) =
      (w0 * vkFA_a h t L η + w1 * vkFA_a h t (L + 1) η) * Real.log (10 * η) +
        vkFA_C k t D η + 2 * (w0 * vkFA_p t L + w1 * vkFA_p t (L + 1)) +
        (η * (w0 * vkFA_p t L + w1 * vkFA_p t (L + 1)) +
          (w0 * vkFA_q k h t L + w1 * vkFA_q k h t (L + 1))) * Real.log P := by
    rw [hB1, hB2]
    rw [hw0']
    ring
  have hAlog : (w0 * vkFA_a h t L η + w1 * vkFA_a h t (L + 1) η) * Real.log (10 * η) ≤
      -(s * ((1 / η + (h : ℝ)) * VKAlpha h ^ ((s : ℝ) / (t : ℝ)) - (h : ℝ))) *
        Real.log (1 / (10 * η)) := by
    have hA := mul_le_mul_of_nonneg_right hApow hlog_inv_nonneg
    have hlog10 : Real.log (10 * η) = -Real.log (1 / (10 * η)) := by
      rw [hlog_inv_eq]; ring
    rw [hlog10]
    nlinarith [hA]
  have hQlog := mul_le_mul_of_nonneg_right hQsum hlogP_nonneg
  rw [hlog_alg]
  rw [vkFA_log_T k h t s D η P hPpos]
  linarith [hAlog, hPsum, hQlog]

/-- Ford Theorem 4 (final assembly): the incomplete Vinogradov count over the smooth
system `C(P, P^η)` satisfies the bound of `VKSmoothSystemStatement`. -/
theorem vk_smooth_system_bound : VKSmoothSystemStatement := by
  intro k h t s hk h9 hhk2 htk ht1 h2ts hsht D η P hD hPexp hηgt hηle h18 h04
  have h6t : 6 * t ≤ k := by omega
  have hh54 : 54 ≤ h := by omega
  have hhk : h ≤ k := by omega
  have h2h : 2 ≤ h := by omega
  have h2k : 2 ≤ k := by omega
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hDpos : 0 < D := by linarith
  have hLk_pos : 0 < Real.log (k : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have hPpos : 0 < P := lt_of_lt_of_le (Real.exp_pos _) hPexp
  have hP1 : 1 ≤ P :=
    le_trans (Real.one_le_exp (by positivity : (0 : ℝ) ≤ D * (k : ℝ) ^ 2)) hPexp
  have hηpos : 0 < η := by
    have h2 : (0 : ℝ) < 2 / (k : ℝ) ^ 3 := by positivity
    linarith [hηgt]
  have hη2 : η ≤ 2 / (3 * (h : ℝ)) := by
    have h1 : (1 : ℝ) / (2 * (k : ℝ)) ≤ 2 / (3 * (h : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hhkR : (h : ℝ) ≤ (k : ℝ) := by exact_mod_cast hhk
      nlinarith
    exact le_trans hηle h1
  have h10η_le : 10 * η ≤ 1 := by
    have hle' : (1 : ℝ) / (2 * (k : ℝ)) ≤ 1 / 10 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hk60R : (60 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith
    linarith [hηle, hle']
  let R : ℝ := P ^ η
  have hRpos : 0 < R := by dsimp only [R]; exact Real.rpow_pos_of_pos hPpos η
  have hlogR : Real.log R = η * Real.log P := by
    dsimp only [R]; rw [Real.log_rpow hPpos]
  -- Step 1: `R = P^η ≥ (2/η)^3` from (1.10).
  have hηDk2_ge : 10 * Real.log (k : ℝ) ≤ D * (k : ℝ) ^ 2 * η := by
    have hden : (0 : ℝ) < D * (k : ℝ) ^ 2 * η := by positivity
    have hm := (div_le_iff₀ hden).mp h04
    nlinarith [hm]
  have hk10_le_R : (k : ℝ) ^ 10 ≤ R := by
    have hExp10 : Real.exp (10 * Real.log (k : ℝ)) = (k : ℝ) ^ 10 := by
      rw [show (10 : ℝ) * Real.log (k : ℝ) =
          ((10 : ℕ) : ℝ) * Real.log (k : ℝ) by norm_num]
      rw [Real.exp_nat_mul, Real.exp_log hkpos]
      try norm_num
    have h2 : Real.exp (D * (k : ℝ) ^ 2 * η) ≤ R := by
      dsimp only [R]
      have hpow := Real.rpow_le_rpow
        (le_of_lt (Real.exp_pos (D * (k : ℝ) ^ 2))) hPexp hηpos.le
      have heq : (Real.exp (D * (k : ℝ) ^ 2)) ^ η = Real.exp (D * (k : ℝ) ^ 2 * η) := by
        rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
      rwa [heq] at hpow
    calc (k : ℝ) ^ 10 = Real.exp (10 * Real.log (k : ℝ)) := hExp10.symm
      _ ≤ Real.exp (D * (k : ℝ) ^ 2 * η) := Real.exp_le_exp.mpr hηDk2_ge
      _ ≤ R := h2
  have hk9_lt : (2 / η) ^ 3 < (k : ℝ) ^ 9 := by
    have hk3pos : (0 : ℝ) < (k : ℝ) ^ 3 := by positivity
    have h2lt : (2 : ℝ) < η * (k : ℝ) ^ 3 := by
      have h := hηgt
      rw [div_lt_iff₀ hk3pos] at h
      linarith [h]
    have h2ηlt : 2 / η < (k : ℝ) ^ 3 := by
      rw [div_lt_iff₀ hηpos]
      linarith [h2lt]
    have hnonneg : 0 ≤ 2 / η := by positivity
    calc (2 / η) ^ 3 < ((k : ℝ) ^ 3) ^ 3 :=
          pow_lt_pow_left₀ h2ηlt hnonneg (by norm_num : (3 : ℕ) ≠ 0)
      _ = (k : ℝ) ^ 9 := by ring
  have hR3 : (2 / η) ^ 3 ≤ R := by
    have h9le : (k : ℝ) ^ 9 ≤ (k : ℝ) ^ 10 := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      calc (k : ℝ) ^ 9 = (k : ℝ) ^ 9 * 1 := by ring
        _ ≤ (k : ℝ) ^ 9 * (k : ℝ) := mul_le_mul_of_nonneg_left hk1 (by positivity)
        _ = (k : ℝ) ^ 10 := by ring
    exact le_trans hk9_lt.le (le_trans h9le hk10_le_R)
  have hcard : ∀ Q : ℝ, P ^ ((1 : ℝ) / 3) ≤ Q → Q ≤ P →
      Q ^ ((1 : ℝ) / 2) ≤ ((VKSmoothSet Q R).card : ℝ) := by
    intro Q hQ1 hQ2
    exact (vk_smooth_card_bounds.2 k D η P Q hk hD hPexp hηgt hηle h18 h04 hQ1 hQ2)
  -- Step 2: Euclidean division `s = L t + u`.
  let L : ℕ := s / t
  let u : ℕ := s % t
  have hsdecomp : L * t + u = s := by
    have h := Nat.div_add_mod s t
    rw [Nat.mul_comm t (s / t)] at h
    simpa only [L, u] using h
  have hu_lt : u < t := by
    have h := Nat.mod_lt s (by omega : 0 < t)
    simpa only [u] using h
  have hL1 : 1 ≤ L := by
    have hpos : 0 < t := by omega
    have hm : 1 * t ≤ s := by omega
    have h := (Nat.le_div_iff_mul_le hpos).mpr hm
    simpa only [L] using h
  have hL2 : 2 ≤ L := by
    have hpos : 0 < t := by omega
    have hm : 2 * t ≤ s := h2ts
    have h := (Nat.le_div_iff_mul_le hpos).mpr hm
    simpa only [L] using h
  have hLh : L ≤ h / 2 := by
    have h := Nat.div_le_of_le_mul (m := s) (n := h / 2) (k := t)
      (by rw [Nat.mul_comm]; exact hsht)
    simpa only [L] using h
  -- Step 3: Lemma 4.2 at any `2 ≤ N ≤ h/2`, with `C_N` replaced by its bound.
  have h42_bound : ∀ N : ℕ, 2 ≤ N → N ≤ h / 2 →
      (VKIncompleteCount (N * t) k h (VKSmoothSet P R) : ℝ) ≤ vkFA_B k h t N D η P := by
    intro N hN2 hNh
    have hN1 : 1 ≤ N := by omega
    have h42 := vk_lemma42 k h t N η P R hk hhk htk h6t hN1 hNh hηpos hη2 hPpos rfl hR3 hcard
    have hC := vkFA_C_bound k h N t D η P hk hh54 hhk hD hPexp hηpos h18 h04 ht1 hN2
    calc (VKIncompleteCount (N * t) k h (VKSmoothSet P R) : ℝ)
        ≤ (10 * η) ^ (vkFA_a h t N η) * VKC k h N t η P *
            (Real.exp 2 * R) ^ (vkFA_p t N) * P ^ (vkFA_q k h t N) := by
          simpa only [vkFA_a, vkFA_p, vkFA_q] using h42
      _ ≤ (10 * η) ^ (vkFA_a h t N η) *
            Real.exp (10.5 * (t : ℝ) * (Real.log (k : ℝ)) ^ 2 /
              (D * (k : ℝ) * η ^ 2)) *
            (Real.exp 2 * R) ^ (vkFA_p t N) * P ^ (vkFA_q k h t N) := by
          gcongr
      _ = vkFA_B k h t N D η P := by
          simp only [vkFA_B, vkFA_C, R]
  have hJL : (VKIncompleteCount (L * t) k h (VKSmoothSet P R) : ℝ) ≤
      vkFA_B k h t L D η P := h42_bound L hL2 hLh
  have hBpos : ∀ N : ℕ, 0 < vkFA_B k h t N D η P :=
    fun N => vkFA_B_pos k h t N D η P hPpos hηpos
  have hTpos : 0 < vkFA_T k h t s D η P := vkFA_T_pos k h t s D η P hPpos
  -- Case `u = 0`: `s = L t` and no interpolation is needed.
  by_cases hu0 : u = 0
  · have hs_eq : s = L * t := by omega
    have hJ : (VKIncompleteCount s k h (VKSmoothSet P R) : ℝ) ≤
        vkFA_B k h t L D η P := by
      rw [hs_eq]
      exact hJL
    have hscast : (s : ℝ) = (L : ℝ) * (t : ℝ) := by
      have h := congrArg (fun n : ℕ => (n : ℝ)) hs_eq
      push_cast at h
      linarith [h]
    have hNsum0 : (1 : ℝ) * (L : ℝ) + 0 * ((L + 1 : ℕ) : ℝ) = (s : ℝ) / (t : ℝ) := by
      rw [hscast]
      field_simp [htpos.ne']
    have hlog := vkFA_log_comb_le k h t s L u D η P 1 0 hk hh54 hhk hD hPexp hηpos h10η_le
      hL1 hsdecomp hu_lt (by norm_num) (by norm_num) (by norm_num) hNsum0
    simp only [one_mul, zero_mul, zero_add, add_zero] at hlog
    have hB_le_T : vkFA_B k h t L D η P ≤ vkFA_T k h t s D η P := by
      refine (Real.log_le_log_iff (hBpos L) hTpos).mp ?_
      exact hlog
    exact le_trans hJ hB_le_T
  · -- Case `u > 0`: Hölder interpolation between `L t` and `(L + 1) t`.
    have hu1 : 1 ≤ u := by omega
    have hL1h : L + 1 ≤ h / 2 := by
      have hlt : L * t < (h / 2) * t := by
        have : L * t + 1 ≤ (h / 2) * t := by omega
        omega
      have hLlt : L < h / 2 := by
        by_contra hcon
        have hge : h / 2 ≤ L := by omega
        have hm : (h / 2) * t ≤ L * t := Nat.mul_le_mul_right t hge
        omega
      omega
    have hJ1 : (VKIncompleteCount ((L + 1) * t) k h (VKSmoothSet P R) : ℝ) ≤
        vkFA_B k h t (L + 1) D η P := h42_bound (L + 1) (by omega) hL1h
    have hb_eq : (L + 1) * t = L * t + t := by ring
    have h1a : 1 ≤ L * t := Nat.mul_pos (by omega) (by omega)
    have hab : L * t < (L + 1) * t := by
      rw [hb_eq]; omega
    have has_le : L * t ≤ s := by omega
    have hsb : s ≤ (L + 1) * t := by
      rw [hb_eq]; omega
    have hH := vk_incompleteCount_interp k h (VKSmoothSet P R) (L * t) s ((L + 1) * t)
      hhk h1a hab has_le hsb
    have hden : ((L + 1) * t - L * t : ℕ) = t := by
      rw [hb_eq]; omega
    have hnum1 : ((L + 1) * t - s : ℕ) = t - u := by omega
    have hnum2 : (s - L * t : ℕ) = u := by omega
    rw [hden, hnum1, hnum2] at hH
    let w0 : ℝ := ((t - u : ℕ) : ℝ) / (t : ℝ)
    let w1 : ℝ := (u : ℝ) / (t : ℝ)
    have hH' : (VKIncompleteCount s k h (VKSmoothSet P R) : ℝ) ≤
        (VKIncompleteCount (L * t) k h (VKSmoothSet P R) : ℝ) ^ w0 *
          (VKIncompleteCount ((L + 1) * t) k h (VKSmoothSet P R) : ℝ) ^ w1 := hH
    have hw0 : 0 ≤ w0 := by
      dsimp only [w0]
      exact div_nonneg (Nat.cast_nonneg _) htpos.le
    have hw1 : 0 ≤ w1 := by
      dsimp only [w1]
      exact div_nonneg (Nat.cast_nonneg _) htpos.le
    have htu : ((t - u : ℕ) : ℝ) + (u : ℝ) = (t : ℝ) := by
      have h : (t - u) + u = t := Nat.sub_add_cancel (le_of_lt hu_lt)
      exact_mod_cast h
    have hsubcast : ((t - u : ℕ) : ℝ) = (t : ℝ) - (u : ℝ) := by linarith
    have hwsum : w0 + w1 = 1 := by
      dsimp only [w0, w1]
      rw [← add_div, htu, div_self htpos.ne']
    have hL1cast : ((L + 1 : ℕ) : ℝ) = (L : ℝ) + 1 := by push_cast; ring
    have hscast : (s : ℝ) = (L : ℝ) * (t : ℝ) + (u : ℝ) := by
      have h := congrArg (fun n : ℕ => (n : ℝ)) hsdecomp
      push_cast at h
      linarith [h]
    have hNsum : w0 * (L : ℝ) + w1 * ((L + 1 : ℕ) : ℝ) = (s : ℝ) / (t : ℝ) := by
      dsimp only [w0, w1]
      rw [hsubcast, hL1cast]
      field_simp [htpos.ne']
      rw [hscast]; ring
    have hlogineq := vkFA_log_comb_le k h t s L u D η P w0 w1 hk hh54 hhk hD hPexp hηpos
      h10η_le hL1 hsdecomp hu_lt hw0 hw1 hwsum hNsum
    have hstep_ab :
        (VKIncompleteCount (L * t) k h (VKSmoothSet P R) : ℝ) ^ w0 *
            (VKIncompleteCount ((L + 1) * t) k h (VKSmoothSet P R) : ℝ) ^ w1 ≤
          (vkFA_B k h t L D η P) ^ w0 * (vkFA_B k h t (L + 1) D η P) ^ w1 := by
      apply mul_le_mul
      · exact Real.rpow_le_rpow (Nat.cast_nonneg _) hJL hw0
      · exact Real.rpow_le_rpow (Nat.cast_nonneg _) hJ1 hw1
      · exact Real.rpow_nonneg (Nat.cast_nonneg _) w1
      · exact Real.rpow_nonneg (le_of_lt (hBpos L)) _
    have hWpos : 0 < (vkFA_B k h t L D η P) ^ w0 *
        (vkFA_B k h t (L + 1) D η P) ^ w1 :=
      mul_pos (Real.rpow_pos_of_pos (hBpos L) _)
        (Real.rpow_pos_of_pos (hBpos (L + 1)) _)
    have hlogW : Real.log ((vkFA_B k h t L D η P) ^ w0 *
          (vkFA_B k h t (L + 1) D η P) ^ w1) =
        w0 * Real.log (vkFA_B k h t L D η P) +
          w1 * Real.log (vkFA_B k h t (L + 1) D η P) := by
      rw [Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos (hBpos L) _))
          (ne_of_gt (Real.rpow_pos_of_pos (hBpos (L + 1)) _)),
        Real.log_rpow (hBpos L), Real.log_rpow (hBpos (L + 1))]
    have hWT : (vkFA_B k h t L D η P) ^ w0 * (vkFA_B k h t (L + 1) D η P) ^ w1 ≤
        vkFA_T k h t s D η P := by
      refine (Real.log_le_log_iff hWpos hTpos).mp ?_
      rw [hlogW]
      exact hlogineq
    exact le_trans hH' (le_trans hstep_ab hWT)

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
