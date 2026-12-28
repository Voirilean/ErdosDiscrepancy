import Mathlib
import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare.Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare.MeanValue.ContinuousMean

/-!
# MR §8.1 core bound for `T₁` (`j = 1`)

Proves the `T₁` mean-square bound with an **absolute** constant `C_core` whenever
any of the following holds for `η' ∈ (0, 1/6)` with `η' ≤ η`:
1. `H₁' ≤ 2` (direct `dirichlet_mean_value` bound);
2. `η' ≤ 2 / 13 ∨ 1 / α₁' ≤ T / (X / Q 1)` (unweighted Cauchy–Schwarz on `QR`);
3. `1 ≤ (α₁')² * log (Q 1)` (weighted Cauchy–Schwarz with weights `exp(-α₁' v / H₁')`).

This covers all cases of MR §8.1 except the corner `2/13 < η < 1/6 ∧ α₁² log Q₁ < 1 ∧ T < X / (α₁ Q₁)`,
and at `η' = 2 / 13` also immediately yields the `T₁(2/13)` part of that corner.
-/

noncomputable section

set_option maxHeartbeats 1600000

open scoped BigOperators Classical
open MeasureTheory
open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.Defs
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare

/-! ### Elementary geometric-sum & continuity helpers -/

private lemma geom_sum_Icc_gt_one {r : ℝ} (hr : 1 < r) (a b : ℕ) :
    ∑ v ∈ Finset.Icc a b, r ^ v ≤ r ^ (b + 1) / (r - 1) := by
  have hrpos : 0 < r := by linarith
  have hrm1 : 0 < r - 1 := by linarith
  have hsub : Finset.Icc a b ⊆ Finset.range (b + 1) := by
    intro v hv
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hv).2)
  have hle1 : ∑ v ∈ Finset.Icc a b, r ^ v ≤ ∑ v ∈ Finset.range (b + 1), r ^ v :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hrpos.le _
  rw [geom_sum_eq hr.ne'] at hle1
  have hle2 : (r ^ (b + 1) - 1) / (r - 1) ≤ r ^ (b + 1) / (r - 1) :=
    div_le_div_of_nonneg_right (by linarith) hrm1.le
  exact hle1.trans hle2

private lemma geom_sum_Icc_lt_one {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (a b : ℕ) :
    ∑ v ∈ Finset.Icc a b, r ^ v ≤ r ^ a / (1 - r) := by
  have h1mr : 0 < 1 - r := by linarith
  by_cases hab : a ≤ b
  · have hshift : ∑ v ∈ Finset.Icc a b, r ^ v =
        r ^ a * ∑ k ∈ Finset.range (b - a + 1), r ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun v _ => v - a) ?_ ?_ ?_ ?_
      · intro v hv
        dsimp only
        have := Finset.mem_Icc.mp hv
        exact Finset.mem_range.mpr (by omega)
      · intro v₁ hv₁ v₂ hv₂ h
        dsimp only at h
        have h1 := (Finset.mem_Icc.mp hv₁).1
        have h2 := (Finset.mem_Icc.mp hv₂).1
        omega
      · intro k hk
        have hk' := Finset.mem_range.mp hk
        exact ⟨k + a, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
      · intro v hv
        dsimp only
        have h1 := (Finset.mem_Icc.mp hv).1
        rw [← pow_add, show a + (v - a) = v by omega]
    rw [hshift, geom_sum_eq hr1.ne]
    have hneg : (r ^ (b - a + 1) - 1) / (r - 1) = (1 - r ^ (b - a + 1)) / (1 - r) := by
      have hne1 : r - 1 ≠ 0 := by linarith
      have hne2 : 1 - r ≠ 0 := by linarith
      field_simp [hne1, hne2]
      ring
    rw [hneg]
    have hpow_nn : 0 ≤ r ^ (b - a + 1) := pow_nonneg hr0.le _
    have hle : (1 - r ^ (b - a + 1)) / (1 - r) ≤ 1 / (1 - r) :=
      div_le_div_of_nonneg_right (by linarith) h1mr.le
    calc r ^ a * ((1 - r ^ (b - a + 1)) / (1 - r))
        ≤ r ^ a * (1 / (1 - r)) := mul_le_mul_of_nonneg_left hle (pow_nonneg hr0.le _)
      _ = r ^ a / (1 - r) := by ring
  · have hemp : Finset.Icc a b = ∅ := Finset.Icc_eq_empty hab
    rw [hemp, Finset.sum_empty]
    exact div_nonneg (pow_nonneg hr0.le _) h1mr.le

private lemma one_sub_exp_neg_ge_half {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    x / 2 ≤ 1 - Real.exp (-x) := by
  have hexp_ge : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hexp_le2 : Real.exp x ≤ 2 := by
    have h1 : Real.exp x ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr hx1
    have h2 : Real.exp (1 / 2) ≤ 2 := by
      have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
        rw [sq, ← Real.exp_add]; norm_num
      have he1 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2)]
    exact h1.trans h2
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  rw [Real.exp_neg]
  have h1 : x / Real.exp x ≤ 1 - (Real.exp x)⁻¹ := by
    rw [div_le_iff₀ hexp_pos]
    have hmul : (1 - (Real.exp x)⁻¹) * Real.exp x = Real.exp x - 1 := by
      field_simp [hexp_pos.ne']
    rw [hmul]; linarith
  have h2 : x / 2 ≤ x / Real.exp x :=
    div_le_div_of_nonneg_left hx0 hexp_pos hexp_le2
  exact h2.trans h1

private lemma exp_one_le_three : Real.exp 1 ≤ 3 := by
  linarith [Real.exp_one_lt_d9]

private lemma log_ten_gt_9_4 : (9 : ℝ) / 4 < Real.log 10 := by
  have hexp : Real.exp (9 / 4) < 10 := by
    have h1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    have h9 : Real.exp (9 / 4) ^ 4 = Real.exp 9 := by
      rw [← Real.exp_nat_mul]; norm_num
    have he9 : Real.exp 9 = Real.exp 1 ^ 9 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hpow : Real.exp 1 ^ 9 < (2.72 : ℝ) ^ 9 := by gcongr
    have h272 : (2.72 : ℝ) ^ 9 < 10 ^ 4 := by norm_num
    have hlt4 : Real.exp (9 / 4) ^ 4 < 10 ^ 4 := by linarith
    by_contra hge
    push_neg at hge
    have : (10 : ℝ) ^ 4 ≤ Real.exp (9 / 4) ^ 4 := pow_le_pow_left₀ (by norm_num) hge 4
    linarith
  rw [← Real.log_exp (9 / 4)]
  exact Real.log_lt_log (Real.exp_pos _) hexp

private lemma continuous_mrQPoly_fl (c : ℕ → ℂ) (P Q v H : ℝ) :
    Continuous fun t : ℝ => mrQPoly c P Q v H ((1 : ℂ) + (t : ℂ) * Complex.I) := by
  unfold mrQPoly
  refine continuous_finset_sum _ fun p hp => ?_
  have hp2 : 2 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have hlin : Continuous fun t : ℝ =>
      ((1 : ℂ) + (t : ℂ) * Complex.I) * Complex.log (p : ℂ) :=
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).mul continuous_const
  have hEq : (fun t : ℝ => c p / (p : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)) =
      fun t : ℝ => c p / Complex.exp (((1 : ℂ) + (t : ℂ) * Complex.I) * Complex.log (p : ℂ)) := by
    funext t
    rw [Complex.cpow_def_of_ne_zero hp0, mul_comm (Complex.log (p : ℂ))]
  rw [hEq]
  exact continuous_const.div (Complex.continuous_exp.comp hlin) (fun _ => Complex.exp_ne_zero _)

private lemma continuous_mrRPoly_fl (b : ℕ → ℂ) (P Q v H X : ℝ) :
    Continuous fun t : ℝ => mrRPoly b P Q v H X ((1 : ℂ) + (t : ℂ) * Complex.I) := by
  unfold mrRPoly
  refine continuous_finset_sum _ fun m _ => ?_
  by_cases hm0 : m = 0
  · subst hm0
    have hzero : (fun t : ℝ =>
        b 0 / ((0 : ℕ) : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I) /
          ((countPrimesIn P Q 0 : ℂ) + 1)) = fun _ => 0 := by
      funext t
      have hs : ((1 : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
        intro h; have hre := congrArg Complex.re h; simp at hre
      rw [show ((0 : ℕ) : ℂ) = 0 from Nat.cast_zero, Complex.zero_cpow hs, div_zero, zero_div]
    rw [hzero]; exact continuous_const
  · have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm0
    have hlin : Continuous fun t : ℝ =>
        ((1 : ℂ) + (t : ℂ) * Complex.I) * Complex.log (m : ℂ) :=
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).mul continuous_const
    have hEq : (fun t : ℝ =>
        b m / (m : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I) / ((countPrimesIn P Q m : ℂ) + 1)) =
        fun t : ℝ =>
          b m / Complex.exp (((1 : ℂ) + (t : ℂ) * Complex.I) * Complex.log (m : ℂ)) /
            ((countPrimesIn P Q m : ℂ) + 1) := by
      funext t
      rw [Complex.cpow_def_of_ne_zero hm', mul_comm (Complex.log (m : ℂ))]
    rw [hEq]
    exact (continuous_const.div (Complex.continuous_exp.comp hlin)
      (fun _ => Complex.exp_ne_zero _)).div_const _

private lemma measurableSet_mrTjSet_fl (f : ℕ → ℂ) (P Q : ℕ → ℝ) (η : ℝ) (j : ℕ) :
    MeasurableSet (mrTjSet f P Q η j) := by
  unfold mrTjSet
  have h1 : MeasurableSet {t : ℝ |
      ∀ v ∈ mrI (mrH (P 1) (Q 1) η j) (P j) (Q j),
        ‖mrQPoly f (P j) (Q j) (v : ℝ) (mrH (P 1) (Q 1) η j)
            ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          Real.exp (-(mrAlpha η j * (v : ℝ) / mrH (P 1) (Q 1) η j))} := by
    rw [Set.setOf_forall]
    refine MeasurableSet.iInter fun v => ?_
    rw [Set.setOf_forall]
    refine MeasurableSet.iInter fun _ => ?_
    exact (isClosed_le (continuous_mrQPoly_fl f (P j) (Q j) (v : ℝ) (mrH (P 1) (Q 1) η j)).norm
      continuous_const).measurableSet
  have h2 : MeasurableSet {t : ℝ |
      ∀ i ∈ Finset.Icc 1 (j - 1),
        ∃ v ∈ mrI (mrH (P 1) (Q 1) η i) (P i) (Q i),
          Real.exp (-(mrAlpha η i * (v : ℝ) / mrH (P 1) (Q 1) η i)) <
            ‖mrQPoly f (P i) (Q i) (v : ℝ) (mrH (P 1) (Q 1) η i)
                ((1 : ℂ) + (t : ℂ) * Complex.I)‖} := by
    rw [Set.setOf_forall]
    refine MeasurableSet.iInter fun i => ?_
    rw [Set.setOf_forall]
    refine MeasurableSet.iInter fun _ => ?_
    rw [Set.setOf_exists]
    refine MeasurableSet.iUnion fun v => ?_
    by_cases hv : v ∈ mrI (mrH (P 1) (Q 1) η i) (P i) (Q i)
    · simpa [hv] using (isOpen_lt continuous_const
        (continuous_mrQPoly_fl f (P i) (Q i) (v : ℝ) (mrH (P 1) (Q 1) η i)).norm).measurableSet
    · simp [hv]
  exact h1.inter h2

/-- Direct `dirichlet_mean_value` bound on `mrRPoly b P Q v H X (1 + it)`. -/
private lemma mrRPoly_mean_square_le
    {C_MV : ℝ} (hCMV_pos : 0 < C_MV)
    (hMV : ∀ (a : ℕ → ℂ) (N : ℕ) (T : ℝ), 1 ≤ N → 1 ≤ T →
      (∫ t in (-T)..T, ‖mrDirPoly a N t‖ ^ 2) ≤
        C_MV * (T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2)
    (b : ℕ → ℂ) (P Q v H X T : ℝ)
    (hb : ∀ n, ‖b n‖ ≤ 1) (hT : 1 ≤ T)
    (hM_ge4 : 4 ≤ X * Real.exp (-(v / H))) :
    (∫ t in (-T)..T,
        ‖mrRPoly b P Q v H X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) ≤
      8 * C_MV * (T / X * Real.exp (v / H) + 2) := by
  set M : ℝ := X * Real.exp (-(v / H))
  have hM_pos : 0 < M := by linarith
  have hX_pos : 0 < X := by
    have hM_def : M = X * Real.exp (-(v / H)) := rfl
    nlinarith [hM_def, hM_pos, Real.exp_pos (-(v / H))]
  set N : ℕ := ⌊2 * M⌋₊
  have hN_ge1 : 1 ≤ N := Nat.le_floor (by norm_num; linarith)
  have hN_le : (N : ℝ) ≤ 2 * M := Nat.floor_le (by linarith)
  let a : ℕ → ℂ := fun m =>
    if m ∈ Finset.Icc ⌊M⌋₊ N then
      b m / (m : ℂ) / ((countPrimesIn P Q m : ℂ) + 1)
    else 0
  have hnorm_eq : ∀ t : ℝ,
      ‖mrRPoly b P Q v H X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ = ‖mrDirPoly a N (-t)‖ := by
    intro t
    unfold mrRPoly mrDirPoly
    have hsub : Finset.Icc ⌊M⌋₊ N ⊆ Finset.Icc 1 N := by
      intro m hm
      have h1 : 1 ≤ ⌊M⌋₊ := Nat.le_floor (by norm_num; linarith)
      exact Finset.mem_Icc.mpr ⟨le_trans h1 (Finset.mem_Icc.mp hm).1, (Finset.mem_Icc.mp hm).2⟩
    have hsum_eq : ∑ m ∈ Finset.Icc 1 N,
          a m * Complex.exp (((-t : ℝ) : ℂ) * (Real.log (m : ℝ) : ℂ) * Complex.I) =
        ∑ m ∈ Finset.Icc ⌊M⌋₊ N,
          b m / (m : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I) / ((countPrimesIn P Q m : ℂ) + 1) := by
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun m hm => ?_
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (hsub hm)).1
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
        have hm_ne : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
        simp only [a, if_pos hm]
        rw [Complex.cpow_def_of_ne_zero hm_ne]
        have hlog : Complex.log (m : ℂ) = (Real.log (m : ℝ) : ℂ) := by
          rw [← Complex.ofReal_natCast, Complex.ofReal_log hm_pos.le]
        rw [hlog]
        have hcp : Complex.exp ((Real.log (m : ℝ) : ℂ) * ((1 : ℂ) + (t : ℂ) * Complex.I)) =
            (m : ℂ) * Complex.exp ((t : ℂ) * (Real.log (m : ℝ) : ℂ) * Complex.I) := by
          rw [mul_add, mul_one, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hm_pos,
              Complex.ofReal_natCast]
          congr 2; ring
        rw [hcp]
        have hexp_inv : Complex.exp (((-t : ℝ) : ℂ) * (Real.log (m : ℝ) : ℂ) * Complex.I) =
            (Complex.exp ((t : ℂ) * (Real.log (m : ℝ) : ℂ) * Complex.I))⁻¹ := by
          rw [← Complex.exp_neg]; congr 1; push_cast; ring
        rw [hexp_inv]
        have hne_exp : Complex.exp ((t : ℂ) * (Real.log (m : ℝ) : ℂ) * Complex.I) ≠ 0 :=
          Complex.exp_ne_zero _
        have hden_ne : ((countPrimesIn P Q m : ℂ) + 1) ≠ 0 := by
          intro h
          have hre := congrArg Complex.re h
          simp at hre
          linarith [Nat.cast_nonneg (α := ℝ) (countPrimesIn P Q m)]
        simp only [div_eq_mul_inv, mul_inv]
        ring
      · intro m _ hmnot
        simp only [a, if_neg hmnot, zero_mul]
    rw [show 2 * X * Real.exp (-(v / H)) = 2 * M by simp only [M]; ring]
    rw [hsum_eq]
  have hint_eq : (∫ t in (-T)..T,
        ‖mrRPoly b P Q v H X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) =
      ∫ t in (-T)..T, ‖mrDirPoly a N t‖ ^ 2 := by
    have h1 : (fun t : ℝ => ‖mrRPoly b P Q v H X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) =
        fun t : ℝ => ‖mrDirPoly a N (-t)‖ ^ 2 := by
      funext t; rw [hnorm_eq t]
    rw [h1, intervalIntegral.integral_comp_neg (f := fun t => ‖mrDirPoly a N t‖ ^ 2)]
    simp
  rw [hint_eq]
  have hmv := hMV a N T hN_ge1 hT
  have hsum_le : ∑ m ∈ Finset.Icc 1 N, ‖a m‖ ^ 2 ≤ 8 / M := by
    have hterm : ∀ m ∈ Finset.Icc 1 N, ‖a m‖ ^ 2 ≤ 4 / M ^ 2 := by
      intro m _
      by_cases hc : m ∈ Finset.Icc ⌊M⌋₊ N
      · simp only [a, if_pos hc, norm_div, div_pow]
        have hbm : ‖b m‖ ^ 2 ≤ 1 := by
          have := hb m; nlinarith [norm_nonneg (b m)]
        have hden : (1 : ℝ) ≤ ‖(countPrimesIn P Q m : ℂ) + 1‖ ^ 2 := by
          have hnorm : ‖(countPrimesIn P Q m : ℂ) + 1‖ = ((countPrimesIn P Q m : ℝ) + 1) := by
            have h1 : (countPrimesIn P Q m : ℂ) + 1 = ((countPrimesIn P Q m + 1 : ℕ) : ℂ) := by
              push_cast; ring
            rw [h1, Complex.norm_natCast]; push_cast; rfl
          rw [hnorm]
          nlinarith [Nat.cast_nonneg (α := ℝ) (countPrimesIn P Q m)]
        have hm_ge : M / 2 ≤ (m : ℝ) := by
          have h1 : (⌊M⌋₊ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hc).1
          have h2 : M - 1 < (⌊M⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one M]
          linarith
        have hsq : (M / 2) ^ 2 ≤ ‖(m : ℂ)‖ ^ 2 := by
          rw [Complex.norm_natCast]
          exact pow_le_pow_left₀ (by linarith) hm_ge 2
        calc ‖b m‖ ^ 2 / ‖(m : ℂ)‖ ^ 2 / ‖(countPrimesIn P Q m : ℂ) + 1‖ ^ 2
            ≤ ‖b m‖ ^ 2 / ‖(m : ℂ)‖ ^ 2 := div_le_self (by positivity) hden
          _ ≤ 1 / (M / 2) ^ 2 := div_le_div₀ (by norm_num) hbm (by positivity) hsq
          _ = 4 / M ^ 2 := by field_simp [hM_pos.ne']; ring
      · simp only [a, if_neg hc, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
        positivity
    calc ∑ m ∈ Finset.Icc 1 N, ‖a m‖ ^ 2
        ≤ ∑ _m ∈ Finset.Icc 1 N, (4 / M ^ 2) := Finset.sum_le_sum hterm
      _ = ((Finset.Icc 1 N).card : ℝ) * (4 / M ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = (N : ℝ) * (4 / M ^ 2) := by rw [Nat.card_Icc, Nat.add_sub_cancel]
      _ ≤ (2 * M) * (4 / M ^ 2) := mul_le_mul_of_nonneg_right hN_le (by positivity)
      _ = 8 / M := by field_simp [hM_pos.ne']; ring
  have hTM : (T + (N : ℝ)) * (8 / M) ≤ 8 * (T / X * Real.exp (v / H) + 2) := by
    have h1 : T + (N : ℝ) ≤ T + 2 * M := by linarith
    have h2 : (T + 2 * M) * (8 / M) = 8 * (T / M + 2) := by field_simp [hM_pos.ne']; ring
    have h3 : T / M = T / X * Real.exp (v / H) := by
      simp only [M, Real.exp_neg]
      field_simp [hX_pos.ne', (Real.exp_pos (v / H)).ne']
    rw [h3] at h2
    calc (T + (N : ℝ)) * (8 / M) ≤ (T + 2 * M) * (8 / M) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 8 * (T / X * Real.exp (v / H) + 2) := h2
  calc (∫ t in (-T)..T, ‖mrDirPoly a N t‖ ^ 2)
      ≤ C_MV * (T + (N : ℝ)) * ∑ m ∈ Finset.Icc 1 N, ‖a m‖ ^ 2 := hmv
    _ ≤ C_MV * (T + (N : ℝ)) * (8 / M) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = C_MV * ((T + (N : ℝ)) * (8 / M)) := by ring
    _ ≤ C_MV * (8 * (T / X * Real.exp (v / H) + 2)) :=
        mul_le_mul_of_nonneg_left hTM hCMV_pos.le
    _ = 8 * C_MV * (T / X * Real.exp (v / H) + 2) := by ring

/-- Direct `dirichlet_mean_value` bound on `dirPolyTypical P Q J f (1+it) X`. -/
private lemma dirPolyTypical_mean_square_le_fl
    {C_MV : ℝ} (hCMV_pos : 0 < C_MV)
    (hMV : ∀ (a : ℕ → ℂ) (N : ℕ) (T : ℝ), 1 ≤ N → 1 ≤ T →
      (∫ t in (-T)..T, ‖mrDirPoly a N t‖ ^ 2) ≤
        C_MV * (T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2)
    (P Q : ℕ → ℝ) (J : ℕ) (f : ℕ → ℂ) (X T : ℝ)
    (hX : 4 ≤ X) (hT1 : 1 ≤ T) (hTX : T ≤ X / 2)
    (hfBound : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) :
    (∫ t in (-T)..T, ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2) ≤
      24 * C_MV := by
  set N : ℕ := ⌊2 * X⌋₊
  have hN_ge1 : 1 ≤ N := Nat.le_floor (by norm_num; linarith)
  have hN_le : (N : ℝ) ≤ 2 * X := Nat.floor_le (by linarith)
  let a : ℕ → ℂ := fun n =>
    if n ∈ Finset.Icc ⌊X⌋₊ N ∧ HasTypicalFactors P Q J n then f n / (n : ℂ) else 0
  have hnorm_eq : ∀ t : ℝ,
      ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ = ‖mrDirPoly a N (-t)‖ := by
    intro t
    unfold dirPolyTypical mrDirPoly
    have hsub : (Finset.Icc ⌊X⌋₊ N).filter (HasTypicalFactors P Q J) ⊆ Finset.Icc 1 N := by
      intro n hn
      have hmem := (Finset.mem_filter.mp hn).1
      have h1 : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by norm_num; linarith)
      exact Finset.mem_Icc.mpr ⟨le_trans h1 (Finset.mem_Icc.mp hmem).1, (Finset.mem_Icc.mp hmem).2⟩
    have hsum_eq : ∑ n ∈ Finset.Icc 1 N,
          a n * Complex.exp (((-t : ℝ) : ℂ) * (Real.log (n : ℝ) : ℂ) * Complex.I) =
        ∑ n ∈ (Finset.Icc ⌊X⌋₊ N).filter (HasTypicalFactors P Q J),
          f n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I) := by
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun n hn => ?_
        have hn' := Finset.mem_filter.mp hn
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (hsub hn)).1
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
        have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
        simp only [a, if_pos hn']
        rw [Complex.cpow_def_of_ne_zero hn_ne]
        have hlog : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
          rw [← Complex.ofReal_natCast, Complex.ofReal_log hn_pos.le]
        rw [hlog]
        have hcp : Complex.exp ((Real.log (n : ℝ) : ℂ) * ((1 : ℂ) + (t : ℂ) * Complex.I)) =
            (n : ℂ) * Complex.exp ((t : ℂ) * (Real.log (n : ℝ) : ℂ) * Complex.I) := by
          rw [mul_add, mul_one, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hn_pos,
              Complex.ofReal_natCast]
          congr 2; ring
        rw [hcp]
        have hexp_inv : Complex.exp (((-t : ℝ) : ℂ) * (Real.log (n : ℝ) : ℂ) * Complex.I) =
            (Complex.exp ((t : ℂ) * (Real.log (n : ℝ) : ℂ) * Complex.I))⁻¹ := by
          rw [← Complex.exp_neg]; congr 1; push_cast; ring
        rw [hexp_inv]
        have hne_exp := Complex.exp_ne_zero ((t : ℂ) * (Real.log (n : ℝ) : ℂ) * Complex.I)
        field_simp [hn_ne, hne_exp]
      · intro n _ hnnot
        have : ¬ (n ∈ Finset.Icc ⌊X⌋₊ N ∧ HasTypicalFactors P Q J n) := by
          intro h; exact hnnot (Finset.mem_filter.mpr h)
        simp only [a, if_neg this, zero_mul]
    rw [hsum_eq]
  have hint_eq : (∫ t in (-T)..T,
        ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2) =
      ∫ t in (-T)..T, ‖mrDirPoly a N t‖ ^ 2 := by
    have h1 : (fun t : ℝ => ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2) =
        fun t : ℝ => ‖mrDirPoly a N (-t)‖ ^ 2 := by
      funext t; rw [hnorm_eq t]
    rw [h1, intervalIntegral.integral_comp_neg (f := fun t => ‖mrDirPoly a N t‖ ^ 2)]
    simp
  rw [hint_eq]
  have hmv := hMV a N T hN_ge1 hT1
  have hsum_le : ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 ≤ 8 / X := by
    have hterm : ∀ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 ≤ 4 / X ^ 2 := by
      intro n hn
      by_cases hc : n ∈ Finset.Icc ⌊X⌋₊ N ∧ HasTypicalFactors P Q J n
      · simp only [a, if_pos hc, norm_div, Complex.norm_natCast, div_pow]
        have hfn : ‖f n‖ ^ 2 ≤ 1 := by
          have := hfBound n (Finset.mem_Icc.mp hn).1
          nlinarith [norm_nonneg (f n)]
        have hn_ge : X / 2 ≤ (n : ℝ) := by
          have h1 : (⌊X⌋₊ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hc.1).1
          have h2 : X - 1 < (⌊X⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one X]
          linarith
        have hsq : (X / 2) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hn_ge 2
        calc ‖f n‖ ^ 2 / (n : ℝ) ^ 2 ≤ 1 / (X / 2) ^ 2 :=
              div_le_div₀ (by norm_num) hfn (by positivity) hsq
          _ = 4 / X ^ 2 := by field_simp [show X ≠ 0 by linarith]; ring
      · simp only [a, if_neg hc, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
        positivity
    calc ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2
        ≤ ∑ _n ∈ Finset.Icc 1 N, (4 / X ^ 2) := Finset.sum_le_sum hterm
      _ = ((Finset.Icc 1 N).card : ℝ) * (4 / X ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = (N : ℝ) * (4 / X ^ 2) := by rw [Nat.card_Icc, Nat.add_sub_cancel]
      _ ≤ (2 * X) * (4 / X ^ 2) := mul_le_mul_of_nonneg_right hN_le (by positivity)
      _ = 8 / X := by field_simp [show X ≠ 0 by linarith]; ring
  have hTN : T + (N : ℝ) ≤ 3 * X := by linarith
  calc (∫ t in (-T)..T, ‖mrDirPoly a N t‖ ^ 2)
      ≤ C_MV * (T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := hmv
    _ ≤ C_MV * (3 * X) * (8 / X) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hTN hCMV_pos.le) hsum_le
          (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = 24 * C_MV := by field_simp [show X ≠ 0 by linarith]; ring

/-- Key algebraic identity: `H₁² * log Q₁ * P₁^{-2 α₁} = 1 / H₁`. -/
private lemma mrH_sq_log_mul_rpow_eq_inv {P₁ Q₁ η' : ℝ}
    (hP1 : 1 < P₁) (hQ1 : 1 < Q₁) (hη'0 : 0 < η') (hη'6 : η' < 1 / 6) :
    (mrH P₁ Q₁ η' 1) ^ 2 * Real.log Q₁ * P₁ ^ (-(2 * mrAlpha η' 1)) =
      1 / mrH P₁ Q₁ η' 1 := by
  have hP1pos : 0 < P₁ := by linarith
  have hlogQ1 : 0 < Real.log Q₁ := Real.log_pos hQ1
  have hH1_eq : mrH P₁ Q₁ η' 1 = P₁ ^ ((1 : ℝ) / 6 - η') / Real.log Q₁ ^ ((1 : ℝ) / 3) := by
    simp [mrH]
  have hH1_pos : 0 < mrH P₁ Q₁ η' 1 := by rw [hH1_eq]; positivity
  have hα_eq : 2 * mrAlpha η' 1 = 3 * ((1 : ℝ) / 6 - η') := by
    unfold mrAlpha; push_cast; ring
  have hcube : (mrH P₁ Q₁ η' 1) ^ 3 * Real.log Q₁ * P₁ ^ (-(2 * mrAlpha η' 1)) = 1 := by
    rw [hH1_eq, div_pow, ← Real.rpow_natCast (P₁ ^ _), ← Real.rpow_mul hP1pos.le,
        ← Real.rpow_natCast (Real.log Q₁ ^ _), ← Real.rpow_mul hlogQ1.le]
    have hexp1 : ((1 : ℝ) / 3) * (3 : ℕ) = 1 := by norm_num
    rw [hexp1, Real.rpow_one, div_mul_cancel₀ _ hlogQ1.ne', hα_eq]
    rw [← Real.rpow_add hP1pos]
    have hzero : ((1 : ℝ) / 6 - η') * (3 : ℕ) + -(3 * ((1 : ℝ) / 6 - η')) = 0 := by
      push_cast; ring
    rw [hzero, Real.rpow_zero]
  rw [eq_div_iff hH1_pos.ne']
  calc (mrH P₁ Q₁ η' 1) ^ 2 * Real.log Q₁ * P₁ ^ (-(2 * mrAlpha η' 1)) * mrH P₁ Q₁ η' 1
      = (mrH P₁ Q₁ η' 1) ^ 3 * Real.log Q₁ * P₁ ^ (-(2 * mrAlpha η' 1)) := by ring
    _ = 1 := hcube

/-- Weighted Cauchy–Schwarz for finite complex sums:
`‖∑_{v ∈ I} z_v‖² ≤ (∑_{v ∈ I} w_v) * (∑_{v ∈ I} w_v⁻¹ * ‖z_v‖²)` for `w_v > 0`. -/
private lemma norm_sum_sq_le_weighted {ι : Type*} (s : Finset ι) (z : ι → ℂ) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 < w i) :
    ‖∑ i ∈ s, z i‖ ^ 2 ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, (w i)⁻¹ * ‖z i‖ ^ 2 := by
  have h1 : ‖∑ i ∈ s, z i‖ ≤ ∑ i ∈ s, Real.sqrt (w i) * (‖z i‖ / Real.sqrt (w i)) := by
    calc ‖∑ i ∈ s, z i‖ ≤ ∑ i ∈ s, ‖z i‖ := norm_sum_le s z
      _ = ∑ i ∈ s, Real.sqrt (w i) * (‖z i‖ / Real.sqrt (w i)) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hpos : 0 < Real.sqrt (w i) := Real.sqrt_pos.mpr (hw i hi)
          field_simp [hpos.ne']
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun i => Real.sqrt (w i)) (fun i => ‖z i‖ / Real.sqrt (w i))
  have hsq1 : ∑ i ∈ s, Real.sqrt (w i) ^ 2 = ∑ i ∈ s, w i :=
    Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hw i hi).le
  have hsq2 : ∑ i ∈ s, (‖z i‖ / Real.sqrt (w i)) ^ 2 = ∑ i ∈ s, (w i)⁻¹ * ‖z i‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [div_pow, Real.sq_sqrt (hw i hi).le, div_eq_inv_mul]
  rw [hsq1, hsq2] at hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans hcs

/-! ### Extracted main-term helpers for `T₁(η')` -/

private lemma unweighted_geom_comb_bound
    (H₁ α₁ X T P₁ Q₁ : ℝ)
    (hX_pos : 0 < X) (hT1 : 1 ≤ T)
    (hP1_gt10 : 10 < P₁) (hP1_lt_Q1 : P₁ < Q₁) (hlogQ1_gt : 1 < Real.log Q₁)
    (hH1_gt2 : 2 < H₁) (hα1_pos : 0 < α₁) (hα1_lt : α₁ < 1 / 4)
    (halg : H₁ ^ 2 * Real.log Q₁ * P₁ ^ (-(2 * α₁)) = 1 / H₁)
    (hα_inv_le : 1 / α₁ ≤ 52 * (T / (X / Q₁) + 1)) :
    ((mrI H₁ P₁ Q₁).card : ℝ) *
      ((T / X) * (∑ v ∈ mrI H₁ P₁ Q₁, Real.exp ((1 - 2 * α₁) / H₁) ^ v) +
        2 * (∑ v ∈ mrI H₁ P₁ Q₁, Real.exp (-(2 * α₁ / H₁)) ^ v)) ≤
      636 * (T / (X / Q₁) + 1) * (1 / H₁) := by
  have hH1_pos : 0 < H₁ := by linarith
  have hQ1_gt10 : 10 < Q₁ := by linarith
  have hcard : ((mrI H₁ P₁ Q₁).card : ℝ) ≤ 2 * H₁ * Real.log Q₁ := by
    have h1 : ((mrI H₁ P₁ Q₁).card : ℝ) ≤ H₁ * Real.log Q₁ + 1 := by
      simp only [mrI]; rw [Nat.card_Icc]
      have hle : ⌊H₁ * Real.log P₁⌋₊ ≤ ⌊H₁ * Real.log Q₁⌋₊ :=
        Nat.floor_mono (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hP1_lt_Q1.le) hH1_pos.le)
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      have hfl : (⌊H₁ * Real.log Q₁⌋₊ : ℝ) ≤ H₁ * Real.log Q₁ := Nat.floor_le (by positivity)
      linarith [Nat.cast_nonneg (α := ℝ) ⌊H₁ * Real.log P₁⌋₊]
    nlinarith only [h1, hH1_gt2, hlogQ1_gt]
  have h1m2α : 0 < 1 - 2 * α₁ := by linarith
  have hgeom1 : (∑ v ∈ mrI H₁ P₁ Q₁, Real.exp ((1 - 2 * α₁) / H₁) ^ v) ≤
      6 * H₁ * Q₁ * P₁ ^ (-(2 * α₁)) := by
    have hr_gt1 : 1 < Real.exp ((1 - 2 * α₁) / H₁) :=
      Real.one_lt_exp_iff.mpr (by positivity)
    have hg := geom_sum_Icc_gt_one hr_gt1 ⌊H₁ * Real.log P₁⌋₊ ⌊H₁ * Real.log Q₁⌋₊
    have hden : 1 / (2 * H₁) ≤ Real.exp ((1 - 2 * α₁) / H₁) - 1 := by
      have h1 : (1 - 2 * α₁) / H₁ ≤ Real.exp ((1 - 2 * α₁) / H₁) - 1 := by
        linarith [Real.add_one_le_exp ((1 - 2 * α₁) / H₁)]
      have h2 : 1 / (2 * H₁) ≤ (1 - 2 * α₁) / H₁ := by
        rw [div_le_div_iff₀ (by positivity) hH1_pos]; nlinarith only [hα1_lt, hH1_pos]
      exact h2.trans h1
    have hnum : Real.exp ((1 - 2 * α₁) / H₁) ^ (⌊H₁ * Real.log Q₁⌋₊ + 1) ≤
        3 * (Q₁ * P₁ ^ (-(2 * α₁))) := by
      rw [← Real.exp_nat_mul]
      have hfl : ((⌊H₁ * Real.log Q₁⌋₊ + 1 : ℕ) : ℝ) ≤ H₁ * Real.log Q₁ + 1 := by
        push_cast; linarith [Nat.floor_le (show 0 ≤ H₁ * Real.log Q₁ by positivity)]
      have hexp_le : ((⌊H₁ * Real.log Q₁⌋₊ + 1 : ℕ) : ℝ) * ((1 - 2 * α₁) / H₁) ≤
          (1 - 2 * α₁) * Real.log Q₁ + 1 := by
        have h1 := mul_le_mul_of_nonneg_right hfl (show 0 ≤ (1 - 2 * α₁) / H₁ by positivity)
        have h2 : (H₁ * Real.log Q₁ + 1) * ((1 - 2 * α₁) / H₁) =
            (1 - 2 * α₁) * Real.log Q₁ + (1 - 2 * α₁) / H₁ := by
          field_simp [hH1_pos.ne']; ring
        have h3 : (1 - 2 * α₁) / H₁ ≤ 1 := by rw [div_le_one hH1_pos]; linarith
        linarith
      have hPQ : Q₁ ^ (1 - 2 * α₁) ≤ Q₁ * P₁ ^ (-(2 * α₁)) := by
        rw [show (1 - 2 * α₁ : ℝ) = 1 + (-(2 * α₁)) by ring, Real.rpow_add (by linarith),
            Real.rpow_one]
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        rw [Real.rpow_neg (by linarith), Real.rpow_neg (by linarith)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _)
          (Real.rpow_le_rpow (by linarith) hP1_lt_Q1.le (by linarith))
      calc Real.exp (((⌊H₁ * Real.log Q₁⌋₊ + 1 : ℕ) : ℝ) * ((1 - 2 * α₁) / H₁))
          ≤ Real.exp ((1 - 2 * α₁) * Real.log Q₁ + 1) := Real.exp_le_exp.mpr hexp_le
        _ = Real.exp 1 * Real.exp ((1 - 2 * α₁) * Real.log Q₁) := by rw [Real.exp_add]; ring
        _ = Real.exp 1 * Q₁ ^ (1 - 2 * α₁) := by
            rw [Real.rpow_def_of_pos (by linarith)]; congr 2; ring
        _ ≤ 3 * (Q₁ * P₁ ^ (-(2 * α₁))) :=
            mul_le_mul exp_one_le_three hPQ (by positivity) (by norm_num)
    calc (∑ v ∈ mrI H₁ P₁ Q₁, Real.exp ((1 - 2 * α₁) / H₁) ^ v)
        ≤ Real.exp ((1 - 2 * α₁) / H₁) ^ (⌊H₁ * Real.log Q₁⌋₊ + 1) /
            (Real.exp ((1 - 2 * α₁) / H₁) - 1) := hg
      _ ≤ (3 * (Q₁ * P₁ ^ (-(2 * α₁)))) / (1 / (2 * H₁)) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = 6 * H₁ * Q₁ * P₁ ^ (-(2 * α₁)) := by field_simp [hH1_pos.ne']; ring
  have hgeom2 : (∑ v ∈ mrI H₁ P₁ Q₁, Real.exp (-(2 * α₁ / H₁)) ^ v) ≤
      3 * (H₁ / α₁) * P₁ ^ (-(2 * α₁)) := by
    have hr_lt1 : Real.exp (-(2 * α₁ / H₁)) < 1 :=
      Real.exp_lt_one_iff.mpr (by rw [neg_lt_zero]; positivity)
    have hg := geom_sum_Icc_lt_one (Real.exp_pos _) hr_lt1
      ⌊H₁ * Real.log P₁⌋₊ ⌊H₁ * Real.log Q₁⌋₊
    have hden : α₁ / H₁ ≤ 1 - Real.exp (-(2 * α₁ / H₁)) := by
      have hx1 : 2 * α₁ / H₁ ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hH1_pos (by norm_num)]; nlinarith only [hα1_lt, hH1_gt2]
      have hge := one_sub_exp_neg_ge_half (by positivity : 0 ≤ 2 * α₁ / H₁) hx1
      have heq : 2 * α₁ / H₁ / 2 = α₁ / H₁ := by ring
      linarith only [hge, heq]
    have hnum : Real.exp (-(2 * α₁ / H₁)) ^ ⌊H₁ * Real.log P₁⌋₊ ≤ 3 * P₁ ^ (-(2 * α₁)) := by
      rw [← Real.exp_nat_mul]
      have hfl : H₁ * Real.log P₁ - 1 ≤ (⌊H₁ * Real.log P₁⌋₊ : ℝ) := by
        linarith [Nat.lt_floor_add_one (H₁ * Real.log P₁)]
      have hexp_le : (⌊H₁ * Real.log P₁⌋₊ : ℝ) * (-(2 * α₁ / H₁)) ≤
          -(2 * α₁) * Real.log P₁ + 1 := by
        have h1 : (H₁ * Real.log P₁ - 1) * (2 * α₁ / H₁) ≤
            (⌊H₁ * Real.log P₁⌋₊ : ℝ) * (2 * α₁ / H₁) :=
          mul_le_mul_of_nonneg_right hfl (by positivity)
        have h2 : (H₁ * Real.log P₁ - 1) * (2 * α₁ / H₁) =
            2 * α₁ * Real.log P₁ - 2 * α₁ / H₁ := by field_simp [hH1_pos.ne']; ring
        have h3 : 2 * α₁ / H₁ ≤ 1 := by rw [div_le_one hH1_pos]; linarith
        linarith
      calc Real.exp ((⌊H₁ * Real.log P₁⌋₊ : ℝ) * (-(2 * α₁ / H₁)))
          ≤ Real.exp (-(2 * α₁) * Real.log P₁ + 1) := Real.exp_le_exp.mpr hexp_le
        _ = Real.exp 1 * Real.exp (-(2 * α₁) * Real.log P₁) := by rw [Real.exp_add]; ring
        _ = Real.exp 1 * P₁ ^ (-(2 * α₁)) := by
            rw [Real.rpow_def_of_pos (by linarith)]; congr 2; ring
        _ ≤ 3 * P₁ ^ (-(2 * α₁)) :=
            mul_le_mul_of_nonneg_right exp_one_le_three (by positivity)
    calc (∑ v ∈ mrI H₁ P₁ Q₁, Real.exp (-(2 * α₁ / H₁)) ^ v)
        ≤ Real.exp (-(2 * α₁ / H₁)) ^ ⌊H₁ * Real.log P₁⌋₊ /
            (1 - Real.exp (-(2 * α₁ / H₁))) := hg
      _ ≤ (3 * P₁ ^ (-(2 * α₁))) / (α₁ / H₁) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = 3 * (H₁ / α₁) * P₁ ^ (-(2 * α₁)) := by field_simp [hH1_pos.ne', hα1_pos.ne']; ring
  have h1 : (T / X) * (6 * H₁ * Q₁ * P₁ ^ (-(2 * α₁))) +
      2 * (3 * (H₁ / α₁) * P₁ ^ (-(2 * α₁))) =
      (6 * (T / (X / Q₁)) + 6 * (1 / α₁)) * (H₁ * P₁ ^ (-(2 * α₁))) := by
    field_simp [hX_pos.ne', hα1_pos.ne', (show Q₁ ≠ 0 by linarith)]; ring
  have h2 : 6 * (T / (X / Q₁)) + 6 * (1 / α₁) ≤ 318 * (T / (X / Q₁) + 1) := by linarith
  have hinner : (T / X) * (∑ v ∈ mrI H₁ P₁ Q₁, Real.exp ((1 - 2 * α₁) / H₁) ^ v) +
      2 * (∑ v ∈ mrI H₁ P₁ Q₁, Real.exp (-(2 * α₁ / H₁)) ^ v) ≤
      (T / X) * (6 * H₁ * Q₁ * P₁ ^ (-(2 * α₁))) + 2 * (3 * (H₁ / α₁) * P₁ ^ (-(2 * α₁))) := by
    have ha := mul_le_mul_of_nonneg_left hgeom1 (by positivity : 0 ≤ T / X)
    have hb := mul_le_mul_of_nonneg_left hgeom2 (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  have hinner_nn : 0 ≤ (T / X) * (∑ v ∈ mrI H₁ P₁ Q₁, Real.exp ((1 - 2 * α₁) / H₁) ^ v) +
      2 * (∑ v ∈ mrI H₁ P₁ Q₁, Real.exp (-(2 * α₁ / H₁)) ^ v) := by
    have h1n : 0 ≤ ∑ v ∈ mrI H₁ P₁ Q₁, Real.exp ((1 - 2 * α₁) / H₁) ^ v :=
      Finset.sum_nonneg fun _ _ => by positivity
    have h2n : 0 ≤ ∑ v ∈ mrI H₁ P₁ Q₁, Real.exp (-(2 * α₁ / H₁)) ^ v :=
      Finset.sum_nonneg fun _ _ => by positivity
    positivity
  calc ((mrI H₁ P₁ Q₁).card : ℝ) *
        ((T / X) * (∑ v ∈ mrI H₁ P₁ Q₁, Real.exp ((1 - 2 * α₁) / H₁) ^ v) +
          2 * (∑ v ∈ mrI H₁ P₁ Q₁, Real.exp (-(2 * α₁ / H₁)) ^ v))
      ≤ (2 * H₁ * Real.log Q₁) *
          ((T / X) * (6 * H₁ * Q₁ * P₁ ^ (-(2 * α₁))) +
            2 * (3 * (H₁ / α₁) * P₁ ^ (-(2 * α₁)))) :=
        mul_le_mul hcard hinner hinner_nn (by positivity)
    _ = (6 * (T / (X / Q₁)) + 6 * (1 / α₁)) *
          (2 * (H₁ ^ 2 * Real.log Q₁ * P₁ ^ (-(2 * α₁)))) := by rw [h1]; ring
    _ = (6 * (T / (X / Q₁)) + 6 * (1 / α₁)) * (2 * (1 / H₁)) := by rw [halg]
    _ ≤ (318 * (T / (X / Q₁) + 1)) * (2 * (1 / H₁)) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = 636 * (T / (X / Q₁) + 1) * (1 / H₁) := by ring

private lemma first_level_unweighted_main_bound
    (C_MV H₁ α₁ X T P₁ Q₁ : ℝ) (Q_fn R_fn : ℕ → ℝ → ℂ) (S : Set ℝ)
    (hCMV_pos : 0 < C_MV) (hX_pos : 0 < X) (hT1 : 1 ≤ T)
    (hP1_gt10 : 10 < P₁) (hP1_lt_Q1 : P₁ < Q₁) (hlogQ1_gt : 1 < Real.log Q₁)
    (hH1_gt2 : 2 < H₁) (hα1_pos : 0 < α₁) (hα1_lt : α₁ < 1 / 4)
    (halg : H₁ ^ 2 * Real.log Q₁ * P₁ ^ (-(2 * α₁)) = 1 / H₁)
    (hS_meas : MeasurableSet S)
    (hQ_cont : ∀ v, Continuous (Q_fn v))
    (hR_cont : ∀ v, Continuous (R_fn v))
    (hS_Q : ∀ t ∈ S, ∀ v ∈ mrI H₁ P₁ Q₁,
      ‖Q_fn v t‖ ≤ Real.exp (-(α₁ * (v : ℝ) / H₁)))
    (hRv_int : ∀ v ∈ mrI H₁ P₁ Q₁,
      (∫ t in (-T)..T, ‖R_fn v t‖ ^ 2) ≤
        8 * C_MV * (T / X * Real.exp ((v : ℝ) / H₁) + 2))
    (hα_inv_le : 1 / α₁ ≤ 52 * (T / (X / Q₁) + 1)) :
    2 * (∫ t in (-T)..T,
        if t ∈ S then ‖∑ v ∈ mrI H₁ P₁ Q₁, Q_fn v t * R_fn v t‖ ^ 2 else 0) ≤
      12000 * C_MV * (T / (X / Q₁) + 1) * (1 / H₁) := by
  have hH1_pos : 0 < H₁ := by linarith
  have hcont_QR : Continuous fun t : ℝ => ∑ v ∈ mrI H₁ P₁ Q₁, Q_fn v t * R_fn v t :=
    continuous_finset_sum _ fun v _ => (hQ_cont v).mul (hR_cont v)
  have hint_tj_QR : IntervalIntegrable (fun t : ℝ =>
      if t ∈ S then ‖∑ v ∈ mrI H₁ P₁ Q₁, Q_fn v t * R_fn v t‖ ^ 2 else 0) volume (-T) T := by
    have hfun : (fun t : ℝ =>
        if t ∈ S then ‖∑ v ∈ mrI H₁ P₁ Q₁, Q_fn v t * R_fn v t‖ ^ 2 else 0) =
        S.indicator (fun t : ℝ => ‖∑ v ∈ mrI H₁ P₁ Q₁, Q_fn v t * R_fn v t‖ ^ 2) := by
      funext t; simp [Set.indicator]
    rw [hfun]
    have hc := hcont_QR.norm.pow 2
    exact ⟨(hc.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator hS_meas,
      (hc.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator hS_meas⟩
  have hpt : ∀ t : ℝ,
      (if t ∈ S then ‖∑ v ∈ mrI H₁ P₁ Q₁, Q_fn v t * R_fn v t‖ ^ 2 else 0) ≤
      ((mrI H₁ P₁ Q₁).card : ℝ) * ∑ v ∈ mrI H₁ P₁ Q₁,
        Real.exp (-(2 * α₁ * ((v : ℝ) / H₁))) * ‖R_fn v t‖ ^ 2 := by
    intro t; split_ifs with ht
    · have hcs := sq_sum_le_card_mul_sum_sq (s := mrI H₁ P₁ Q₁)
        (f := fun v => ‖Q_fn v t * R_fn v t‖)
      have htri : ‖∑ v ∈ mrI H₁ P₁ Q₁, Q_fn v t * R_fn v t‖ ^ 2 ≤
          (∑ v ∈ mrI H₁ P₁ Q₁, ‖Q_fn v t * R_fn v t‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      refine (htri.trans hcs).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      refine Finset.sum_le_sum fun v hv => ?_
      rw [norm_mul, mul_pow]
      have hQv_sq : ‖Q_fn v t‖ ^ 2 ≤ Real.exp (-(2 * α₁ * ((v : ℝ) / H₁))) := by
        calc _ ≤ (Real.exp (-(α₁ * (v : ℝ) / H₁))) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (hS_Q t ht v hv) 2
          _ = Real.exp (-(2 * α₁ * ((v : ℝ) / H₁))) := by
              rw [sq, ← Real.exp_add]; congr 1; ring
      exact mul_le_mul_of_nonneg_right hQv_sq (sq_nonneg _)
    · exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => by positivity)
  have hint_v : ∀ v ∈ mrI H₁ P₁ Q₁, IntervalIntegrable (fun t : ℝ =>
      Real.exp (-(2 * α₁ * ((v : ℝ) / H₁))) * ‖R_fn v t‖ ^ 2) volume (-T) T :=
    fun v _ => (continuous_const.mul ((hR_cont v).norm.pow 2)).intervalIntegrable (-T) T
  have hint_rhs : IntervalIntegrable (fun t : ℝ =>
      ((mrI H₁ P₁ Q₁).card : ℝ) * ∑ v ∈ mrI H₁ P₁ Q₁,
        Real.exp (-(2 * α₁ * ((v : ℝ) / H₁))) * ‖R_fn v t‖ ^ 2) volume (-T) T :=
    (continuous_const.mul (continuous_finset_sum _ fun v _ =>
      continuous_const.mul ((hR_cont v).norm.pow 2))).intervalIntegrable (-T) T
  have hint_le := intervalIntegral.integral_mono_on (by linarith : -T ≤ T) hint_tj_QR hint_rhs (fun t _ => hpt t)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finset_sum hint_v] at hint_le
  have hsum_step :
      (∑ v ∈ mrI H₁ P₁ Q₁, ∫ t in (-T)..T,
        Real.exp (-(2 * α₁ * ((v : ℝ) / H₁))) * ‖R_fn v t‖ ^ 2) ≤
      8 * C_MV * ((T / X) * (∑ v ∈ mrI H₁ P₁ Q₁, Real.exp ((1 - 2 * α₁) / H₁) ^ v) +
        2 * (∑ v ∈ mrI H₁ P₁ Q₁, Real.exp (-(2 * α₁ / H₁)) ^ v)) := by
    have hterm : ∀ v ∈ mrI H₁ P₁ Q₁,
        (∫ t in (-T)..T, Real.exp (-(2 * α₁ * ((v : ℝ) / H₁))) * ‖R_fn v t‖ ^ 2) ≤
        8 * C_MV * ((T / X) * Real.exp ((1 - 2 * α₁) / H₁) ^ v +
          2 * Real.exp (-(2 * α₁ / H₁)) ^ v) := by
      intro v hv
      rw [intervalIntegral.integral_const_mul]
      have h1 := mul_le_mul_of_nonneg_left (hRv_int v hv)
        (Real.exp_pos (-(2 * α₁ * ((v : ℝ) / H₁)))).le
      have he1 : Real.exp (-(2 * α₁ * ((v : ℝ) / H₁))) * Real.exp ((v : ℝ) / H₁) =
          Real.exp ((1 - 2 * α₁) / H₁) ^ v := by
        rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; ring
      have he2 : Real.exp (-(2 * α₁ * ((v : ℝ) / H₁))) = Real.exp (-(2 * α₁ / H₁)) ^ v := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      calc _ ≤ Real.exp (-(2 * α₁ * ((v : ℝ) / H₁))) *
            (8 * C_MV * (T / X * Real.exp ((v : ℝ) / H₁) + 2)) := h1
        _ = 8 * C_MV * ((T / X) * (Real.exp (-(2 * α₁ * ((v : ℝ) / H₁))) * Real.exp ((v : ℝ) / H₁)) +
            2 * Real.exp (-(2 * α₁ * ((v : ℝ) / H₁)))) := by ring
        _ = 8 * C_MV * ((T / X) * Real.exp ((1 - 2 * α₁) / H₁) ^ v +
            2 * Real.exp (-(2 * α₁ / H₁)) ^ v) := by rw [he1, he2]
    calc ∑ v ∈ mrI H₁ P₁ Q₁, ∫ t in (-T)..T,
          Real.exp (-(2 * α₁ * ((v : ℝ) / H₁))) * ‖R_fn v t‖ ^ 2
        ≤ ∑ v ∈ mrI H₁ P₁ Q₁, 8 * C_MV * ((T / X) * Real.exp ((1 - 2 * α₁) / H₁) ^ v +
            2 * Real.exp (-(2 * α₁ / H₁)) ^ v) := Finset.sum_le_sum hterm
      _ = 8 * C_MV * ((T / X) * (∑ v ∈ mrI H₁ P₁ Q₁, Real.exp ((1 - 2 * α₁) / H₁) ^ v) +
          2 * (∑ v ∈ mrI H₁ P₁ Q₁, Real.exp (-(2 * α₁ / H₁)) ^ v)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hcomb := unweighted_geom_comb_bound H₁ α₁ X T P₁ Q₁ hX_pos hT1 hP1_gt10 hP1_lt_Q1
    hlogQ1_gt hH1_gt2 hα1_pos hα1_lt halg hα_inv_le
  have hstep1 := hint_le.trans (mul_le_mul_of_nonneg_left hsum_step (Nat.cast_nonneg _))
  have hstep2 := mul_le_mul_of_nonneg_left hstep1 (by norm_num : (0 : ℝ) ≤ 2)
  have hstep3 := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ 16 * C_MV)
  have hQ1_pos : 0 < Q₁ := by linarith
  have hnn : 0 ≤ C_MV * (T / (X / Q₁) + 1) * (1 / H₁) := by positivity
  calc 2 * (∫ t in (-T)..T,
          if t ∈ S then ‖∑ v ∈ mrI H₁ P₁ Q₁, Q_fn v t * R_fn v t‖ ^ 2 else 0)
      ≤ 2 * (((mrI H₁ P₁ Q₁).card : ℝ) *
          (8 * C_MV * ((T / X) * (∑ v ∈ mrI H₁ P₁ Q₁, Real.exp ((1 - 2 * α₁) / H₁) ^ v) +
            2 * (∑ v ∈ mrI H₁ P₁ Q₁, Real.exp (-(2 * α₁ / H₁)) ^ v)))) := hstep2
    _ = (16 * C_MV) * (((mrI H₁ P₁ Q₁).card : ℝ) *
          ((T / X) * (∑ v ∈ mrI H₁ P₁ Q₁, Real.exp ((1 - 2 * α₁) / H₁) ^ v) +
            2 * (∑ v ∈ mrI H₁ P₁ Q₁, Real.exp (-(2 * α₁ / H₁)) ^ v))) := by ring
    _ ≤ (16 * C_MV) * (636 * (T / (X / Q₁) + 1) * (1 / H₁)) := hstep3
    _ ≤ 12000 * C_MV * (T / (X / Q₁) + 1) * (1 / H₁) := by
        have hL : (16 * C_MV) * (636 * (T / (X / Q₁) + 1) * (1 / H₁)) =
            10176 * (C_MV * (T / (X / Q₁) + 1) * (1 / H₁)) := by ring
        have hR : 12000 * C_MV * (T / (X / Q₁) + 1) * (1 / H₁) =
            12000 * (C_MV * (T / (X / Q₁) + 1) * (1 / H₁)) := by ring
        linarith only [hnn, hL, hR]

private lemma weighted_geom_comb_bound
    (H₁ α₁ X T P₁ Q₁ : ℝ)
    (hX_pos : 0 < X) (hT1 : 1 ≤ T)
    (hP1_gt10 : 10 < P₁) (hP1_lt_Q1 : P₁ < Q₁) (hlogQ1_gt : 1 < Real.log Q₁)
    (hH1_gt2 : 2 < H₁) (hα1_pos : 0 < α₁) (hα1_lt : α₁ < 1 / 4)
    (halg : H₁ ^ 2 * Real.log Q₁ * P₁ ^ (-(2 * α₁)) = 1 / H₁)
    (hα_log : 1 ≤ α₁ ^ 2 * Real.log Q₁) :
    (∑ v ∈ mrI H₁ P₁ Q₁, Real.exp (-(α₁ / H₁)) ^ v) *
      ((T / X) * (∑ v ∈ mrI H₁ P₁ Q₁, Real.exp ((1 - α₁) / H₁) ^ v) +
        2 * (∑ v ∈ mrI H₁ P₁ Q₁, Real.exp (-(α₁ / H₁)) ^ v)) ≤
      108 * (T / (X / Q₁) + 1) * (1 / H₁) := by
  have hH1_pos : 0 < H₁ := by linarith
  have hQ1_gt10 : 10 < Q₁ := by linarith
  have hW_le : (∑ v ∈ mrI H₁ P₁ Q₁, Real.exp (-(α₁ / H₁)) ^ v) ≤
      6 * (H₁ / α₁) * P₁ ^ (-α₁) := by
    have hr_lt1 : Real.exp (-(α₁ / H₁)) < 1 :=
      Real.exp_lt_one_iff.mpr (by rw [neg_lt_zero]; positivity)
    have hg := geom_sum_Icc_lt_one (Real.exp_pos _) hr_lt1
      ⌊H₁ * Real.log P₁⌋₊ ⌊H₁ * Real.log Q₁⌋₊
    have hden : α₁ / (2 * H₁) ≤ 1 - Real.exp (-(α₁ / H₁)) := by
      have hx1 : α₁ / H₁ ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hH1_pos (by norm_num)]; nlinarith only [hα1_lt, hH1_gt2]
      have hge := one_sub_exp_neg_ge_half (by positivity : 0 ≤ α₁ / H₁) hx1
      have heq : α₁ / H₁ / 2 = α₁ / (2 * H₁) := by ring
      linarith only [hge, heq]
    have hnum : Real.exp (-(α₁ / H₁)) ^ ⌊H₁ * Real.log P₁⌋₊ ≤ 3 * P₁ ^ (-α₁) := by
      rw [← Real.exp_nat_mul]
      have hfl : H₁ * Real.log P₁ - 1 ≤ (⌊H₁ * Real.log P₁⌋₊ : ℝ) := by
        linarith [Nat.lt_floor_add_one (H₁ * Real.log P₁)]
      have hexp_le : (⌊H₁ * Real.log P₁⌋₊ : ℝ) * (-(α₁ / H₁)) ≤
          -α₁ * Real.log P₁ + 1 := by
        have h1 : (H₁ * Real.log P₁ - 1) * (α₁ / H₁) ≤
            (⌊H₁ * Real.log P₁⌋₊ : ℝ) * (α₁ / H₁) :=
          mul_le_mul_of_nonneg_right hfl (by positivity)
        have h2 : (H₁ * Real.log P₁ - 1) * (α₁ / H₁) =
            α₁ * Real.log P₁ - α₁ / H₁ := by field_simp [hH1_pos.ne']; ring
        have h3 : α₁ / H₁ ≤ 1 := by rw [div_le_one hH1_pos]; linarith
        linarith
      calc Real.exp ((⌊H₁ * Real.log P₁⌋₊ : ℝ) * (-(α₁ / H₁)))
          ≤ Real.exp (-α₁ * Real.log P₁ + 1) := Real.exp_le_exp.mpr hexp_le
        _ = Real.exp 1 * Real.exp (-α₁ * Real.log P₁) := by rw [Real.exp_add]; ring
        _ = Real.exp 1 * P₁ ^ (-α₁) := by
            rw [Real.rpow_def_of_pos (by linarith)]; congr 2; ring
        _ ≤ 3 * P₁ ^ (-α₁) :=
            mul_le_mul_of_nonneg_right exp_one_le_three (by positivity)
    calc (∑ v ∈ mrI H₁ P₁ Q₁, Real.exp (-(α₁ / H₁)) ^ v)
        ≤ Real.exp (-(α₁ / H₁)) ^ ⌊H₁ * Real.log P₁⌋₊ / (1 - Real.exp (-(α₁ / H₁))) := hg
      _ ≤ (3 * P₁ ^ (-α₁)) / (α₁ / (2 * H₁)) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = 6 * (H₁ / α₁) * P₁ ^ (-α₁) := by field_simp [hH1_pos.ne', hα1_pos.ne']; ring
  have h1mα : 0 < 1 - α₁ := by linarith
  have hgeom1 : (∑ v ∈ mrI H₁ P₁ Q₁, Real.exp ((1 - α₁) / H₁) ^ v) ≤
      6 * H₁ * Q₁ * P₁ ^ (-α₁) := by
    have hr_gt1 : 1 < Real.exp ((1 - α₁) / H₁) :=
      Real.one_lt_exp_iff.mpr (by positivity)
    have hg := geom_sum_Icc_gt_one hr_gt1 ⌊H₁ * Real.log P₁⌋₊ ⌊H₁ * Real.log Q₁⌋₊
    have hden : 1 / (2 * H₁) ≤ Real.exp ((1 - α₁) / H₁) - 1 := by
      have h1 : (1 - α₁) / H₁ ≤ Real.exp ((1 - α₁) / H₁) - 1 := by
        linarith [Real.add_one_le_exp ((1 - α₁) / H₁)]
      have h2 : 1 / (2 * H₁) ≤ (1 - α₁) / H₁ := by
        rw [div_le_div_iff₀ (by positivity) hH1_pos]; nlinarith only [hα1_lt, hH1_pos]
      exact h2.trans h1
    have hnum : Real.exp ((1 - α₁) / H₁) ^ (⌊H₁ * Real.log Q₁⌋₊ + 1) ≤
        3 * (Q₁ * P₁ ^ (-α₁)) := by
      rw [← Real.exp_nat_mul]
      have hfl : ((⌊H₁ * Real.log Q₁⌋₊ + 1 : ℕ) : ℝ) ≤ H₁ * Real.log Q₁ + 1 := by
        push_cast; linarith [Nat.floor_le (show 0 ≤ H₁ * Real.log Q₁ by positivity)]
      have hexp_le : ((⌊H₁ * Real.log Q₁⌋₊ + 1 : ℕ) : ℝ) * ((1 - α₁) / H₁) ≤
          (1 - α₁) * Real.log Q₁ + 1 := by
        have h1 := mul_le_mul_of_nonneg_right hfl (show 0 ≤ (1 - α₁) / H₁ by positivity)
        have h2 : (H₁ * Real.log Q₁ + 1) * ((1 - α₁) / H₁) =
            (1 - α₁) * Real.log Q₁ + (1 - α₁) / H₁ := by
          field_simp [hH1_pos.ne']; ring
        have h3 : (1 - α₁) / H₁ ≤ 1 := by rw [div_le_one hH1_pos]; linarith
        linarith
      have hPQ : Q₁ ^ (1 - α₁) ≤ Q₁ * P₁ ^ (-α₁) := by
        rw [show (1 - α₁ : ℝ) = 1 + (-α₁) by ring, Real.rpow_add (by linarith),
            Real.rpow_one]
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        rw [Real.rpow_neg (by linarith), Real.rpow_neg (by linarith)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _)
          (Real.rpow_le_rpow (by linarith) hP1_lt_Q1.le hα1_pos.le)
      calc Real.exp (((⌊H₁ * Real.log Q₁⌋₊ + 1 : ℕ) : ℝ) * ((1 - α₁) / H₁))
          ≤ Real.exp ((1 - α₁) * Real.log Q₁ + 1) := Real.exp_le_exp.mpr hexp_le
        _ = Real.exp 1 * Real.exp ((1 - α₁) * Real.log Q₁) := by rw [Real.exp_add]; ring
        _ = Real.exp 1 * Q₁ ^ (1 - α₁) := by
            rw [Real.rpow_def_of_pos (by linarith)]; congr 2; ring
        _ ≤ 3 * (Q₁ * P₁ ^ (-α₁)) :=
            mul_le_mul exp_one_le_three hPQ (by positivity) (by norm_num)
    calc (∑ v ∈ mrI H₁ P₁ Q₁, Real.exp ((1 - α₁) / H₁) ^ v)
        ≤ Real.exp ((1 - α₁) / H₁) ^ (⌊H₁ * Real.log Q₁⌋₊ + 1) /
            (Real.exp ((1 - α₁) / H₁) - 1) := hg
      _ ≤ (3 * (Q₁ * P₁ ^ (-α₁))) / (1 / (2 * H₁)) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = 6 * H₁ * Q₁ * P₁ ^ (-α₁) := by field_simp [hH1_pos.ne']; ring
  have hP_sq : P₁ ^ (-α₁) * P₁ ^ (-α₁) = P₁ ^ (-(2 * α₁)) := by
    rw [← Real.rpow_add (by linarith)]; congr 1; ring
  have hH1_P : H₁ ^ 2 * P₁ ^ (-(2 * α₁)) = 1 / (H₁ * Real.log Q₁) := by
    have hlogne : Real.log Q₁ ≠ 0 := by linarith
    calc H₁ ^ 2 * P₁ ^ (-(2 * α₁))
        = (H₁ ^ 2 * Real.log Q₁ * P₁ ^ (-(2 * α₁))) / Real.log Q₁ := by
          field_simp [hlogne]; ring
      _ = (1 / H₁) / Real.log Q₁ := by rw [halg]
      _ = 1 / (H₁ * Real.log Q₁) := by rw [div_div]
  have hα1_log_ge1 : 1 ≤ α₁ * Real.log Q₁ := by nlinarith only [hα_log, hα1_pos, hα1_lt]
  have h1 : (6 * (H₁ / α₁) * P₁ ^ (-α₁)) *
      ((T / X) * (6 * H₁ * Q₁ * P₁ ^ (-α₁)) + 2 * (6 * (H₁ / α₁) * P₁ ^ (-α₁))) =
      (36 * (T / (X / Q₁)) / (α₁ * Real.log Q₁) +
        72 / (α₁ ^ 2 * Real.log Q₁)) * (1 / H₁) := by
    have hPmul : (6 * (H₁ / α₁) * P₁ ^ (-α₁)) *
        ((T / X) * (6 * H₁ * Q₁ * P₁ ^ (-α₁)) + 2 * (6 * (H₁ / α₁) * P₁ ^ (-α₁))) =
        (36 * (T / (X / Q₁)) / α₁ + 72 / α₁ ^ 2) *
          (H₁ ^ 2 * (P₁ ^ (-α₁) * P₁ ^ (-α₁))) := by
      field_simp [hX_pos.ne', hα1_pos.ne', (show Q₁ ≠ 0 by linarith)]; ring
    rw [hPmul, hP_sq, hH1_P]
    have hlogne : Real.log Q₁ ≠ 0 := by linarith
    field_simp [hH1_pos.ne', hα1_pos.ne', hlogne]; ring
  have h2a : 36 * (T / (X / Q₁)) / (α₁ * Real.log Q₁) ≤ 36 * (T / (X / Q₁)) :=
    div_le_self (by positivity) hα1_log_ge1
  have h2b : 72 / (α₁ ^ 2 * Real.log Q₁) ≤ 72 :=
    div_le_self (by norm_num) hα_log
  have h2 : 36 * (T / (X / Q₁)) / (α₁ * Real.log Q₁) +
      72 / (α₁ ^ 2 * Real.log Q₁) ≤ 108 * (T / (X / Q₁) + 1) := by
    have hTXQ_nn : 0 ≤ T / (X / Q₁) := by positivity
    linarith only [h2a, h2b, hTXQ_nn]
  have hinner : (T / X) * (∑ v ∈ mrI H₁ P₁ Q₁, Real.exp ((1 - α₁) / H₁) ^ v) +
      2 * (∑ v ∈ mrI H₁ P₁ Q₁, Real.exp (-(α₁ / H₁)) ^ v) ≤
      (T / X) * (6 * H₁ * Q₁ * P₁ ^ (-α₁)) + 2 * (6 * (H₁ / α₁) * P₁ ^ (-α₁)) := by
    have ha := mul_le_mul_of_nonneg_left hgeom1 (by positivity : 0 ≤ T / X)
    have hb := mul_le_mul_of_nonneg_left hW_le (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  have hW_nn : 0 ≤ ∑ v ∈ mrI H₁ P₁ Q₁, Real.exp (-(α₁ / H₁)) ^ v :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hS1_nn : 0 ≤ ∑ v ∈ mrI H₁ P₁ Q₁, Real.exp ((1 - α₁) / H₁) ^ v :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hinner_nn : 0 ≤ (T / X) * (∑ v ∈ mrI H₁ P₁ Q₁, Real.exp ((1 - α₁) / H₁) ^ v) +
      2 * (∑ v ∈ mrI H₁ P₁ Q₁, Real.exp (-(α₁ / H₁)) ^ v) := by positivity
  calc (∑ v ∈ mrI H₁ P₁ Q₁, Real.exp (-(α₁ / H₁)) ^ v) *
        ((T / X) * (∑ v ∈ mrI H₁ P₁ Q₁, Real.exp ((1 - α₁) / H₁) ^ v) +
          2 * (∑ v ∈ mrI H₁ P₁ Q₁, Real.exp (-(α₁ / H₁)) ^ v))
      ≤ (6 * (H₁ / α₁) * P₁ ^ (-α₁)) *
          ((T / X) * (6 * H₁ * Q₁ * P₁ ^ (-α₁)) +
            2 * (6 * (H₁ / α₁) * P₁ ^ (-α₁))) :=
        mul_le_mul hW_le hinner hinner_nn (by positivity)
    _ = (36 * (T / (X / Q₁)) / (α₁ * Real.log Q₁) +
          72 / (α₁ ^ 2 * Real.log Q₁)) * (1 / H₁) := h1
    _ ≤ (108 * (T / (X / Q₁) + 1)) * (1 / H₁) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = 108 * (T / (X / Q₁) + 1) * (1 / H₁) := by ring

private lemma first_level_weighted_main_bound
    (C_MV H₁ α₁ X T P₁ Q₁ : ℝ) (Q_fn R_fn : ℕ → ℝ → ℂ) (S : Set ℝ)
    (hCMV_pos : 0 < C_MV) (hX_pos : 0 < X) (hT1 : 1 ≤ T)
    (hP1_gt10 : 10 < P₁) (hP1_lt_Q1 : P₁ < Q₁) (hlogQ1_gt : 1 < Real.log Q₁)
    (hH1_gt2 : 2 < H₁) (hα1_pos : 0 < α₁) (hα1_lt : α₁ < 1 / 4)
    (halg : H₁ ^ 2 * Real.log Q₁ * P₁ ^ (-(2 * α₁)) = 1 / H₁)
    (hS_meas : MeasurableSet S)
    (hQ_cont : ∀ v, Continuous (Q_fn v))
    (hR_cont : ∀ v, Continuous (R_fn v))
    (hS_Q : ∀ t ∈ S, ∀ v ∈ mrI H₁ P₁ Q₁,
      ‖Q_fn v t‖ ≤ Real.exp (-(α₁ * (v : ℝ) / H₁)))
    (hRv_int : ∀ v ∈ mrI H₁ P₁ Q₁,
      (∫ t in (-T)..T, ‖R_fn v t‖ ^ 2) ≤
        8 * C_MV * (T / X * Real.exp ((v : ℝ) / H₁) + 2))
    (hα_log : 1 ≤ α₁ ^ 2 * Real.log Q₁) :
    2 * (∫ t in (-T)..T,
        if t ∈ S then ‖∑ v ∈ mrI H₁ P₁ Q₁, Q_fn v t * R_fn v t‖ ^ 2 else 0) ≤
      12000 * C_MV * (T / (X / Q₁) + 1) * (1 / H₁) := by
  have hH1_pos : 0 < H₁ := by linarith
  have hcont_QR : Continuous fun t : ℝ => ∑ v ∈ mrI H₁ P₁ Q₁, Q_fn v t * R_fn v t :=
    continuous_finset_sum _ fun v _ => (hQ_cont v).mul (hR_cont v)
  have hint_tj_QR : IntervalIntegrable (fun t : ℝ =>
      if t ∈ S then ‖∑ v ∈ mrI H₁ P₁ Q₁, Q_fn v t * R_fn v t‖ ^ 2 else 0) volume (-T) T := by
    have hfun : (fun t : ℝ =>
        if t ∈ S then ‖∑ v ∈ mrI H₁ P₁ Q₁, Q_fn v t * R_fn v t‖ ^ 2 else 0) =
        S.indicator (fun t : ℝ => ‖∑ v ∈ mrI H₁ P₁ Q₁, Q_fn v t * R_fn v t‖ ^ 2) := by
      funext t; simp [Set.indicator]
    rw [hfun]
    have hc := hcont_QR.norm.pow 2
    exact ⟨(hc.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator hS_meas,
      (hc.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator hS_meas⟩
  have hW_nn : 0 ≤ ∑ v ∈ mrI H₁ P₁ Q₁, Real.exp (-(α₁ / H₁)) ^ v :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hpt : ∀ t : ℝ,
      (if t ∈ S then ‖∑ v ∈ mrI H₁ P₁ Q₁, Q_fn v t * R_fn v t‖ ^ 2 else 0) ≤
      (∑ v ∈ mrI H₁ P₁ Q₁, Real.exp (-(α₁ / H₁)) ^ v) * ∑ v ∈ mrI H₁ P₁ Q₁,
        Real.exp (-(α₁ * ((v : ℝ) / H₁))) * ‖R_fn v t‖ ^ 2 := by
    intro t; split_ifs with ht
    · have hw := norm_sum_sq_le_weighted (mrI H₁ P₁ Q₁)
        (fun v => Q_fn v t * R_fn v t)
        (fun v => Real.exp (-(α₁ / H₁)) ^ v)
        (fun v _ => pow_pos (Real.exp_pos _) v)
      refine hw.trans (mul_le_mul_of_nonneg_left ?_ hW_nn)
      refine Finset.sum_le_sum fun v hv => ?_
      rw [norm_mul, mul_pow]
      have hQv_sq : ‖Q_fn v t‖ ^ 2 ≤ Real.exp (-(2 * α₁ * ((v : ℝ) / H₁))) := by
        calc _ ≤ (Real.exp (-(α₁ * (v : ℝ) / H₁))) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (hS_Q t ht v hv) 2
          _ = Real.exp (-(2 * α₁ * ((v : ℝ) / H₁))) := by
              rw [sq, ← Real.exp_add]; congr 1; ring
      have hinv_eq : (Real.exp (-(α₁ / H₁)) ^ v)⁻¹ * Real.exp (-(2 * α₁ * ((v : ℝ) / H₁))) =
          Real.exp (-(α₁ * ((v : ℝ) / H₁))) := by
        rw [← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_add]; congr 1; ring
      calc (Real.exp (-(α₁ / H₁)) ^ v)⁻¹ * (‖Q_fn v t‖ ^ 2 * ‖R_fn v t‖ ^ 2)
          ≤ (Real.exp (-(α₁ / H₁)) ^ v)⁻¹ *
            (Real.exp (-(2 * α₁ * ((v : ℝ) / H₁))) * ‖R_fn v t‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQv_sq (sq_nonneg _)) (by positivity)
        _ = ((Real.exp (-(α₁ / H₁)) ^ v)⁻¹ * Real.exp (-(2 * α₁ * ((v : ℝ) / H₁)))) *
              ‖R_fn v t‖ ^ 2 := by ring
        _ = Real.exp (-(α₁ * ((v : ℝ) / H₁))) * ‖R_fn v t‖ ^ 2 := by rw [hinv_eq]
    · exact mul_nonneg hW_nn (Finset.sum_nonneg fun _ _ => by positivity)
  have hint_v : ∀ v ∈ mrI H₁ P₁ Q₁, IntervalIntegrable (fun t : ℝ =>
      Real.exp (-(α₁ * ((v : ℝ) / H₁))) * ‖R_fn v t‖ ^ 2) volume (-T) T :=
    fun v _ => (continuous_const.mul ((hR_cont v).norm.pow 2)).intervalIntegrable (-T) T
  have hint_rhs : IntervalIntegrable (fun t : ℝ =>
      (∑ v ∈ mrI H₁ P₁ Q₁, Real.exp (-(α₁ / H₁)) ^ v) * ∑ v ∈ mrI H₁ P₁ Q₁,
        Real.exp (-(α₁ * ((v : ℝ) / H₁))) * ‖R_fn v t‖ ^ 2) volume (-T) T :=
    (continuous_const.mul (continuous_finset_sum _ fun v _ =>
      continuous_const.mul ((hR_cont v).norm.pow 2))).intervalIntegrable (-T) T
  have hint_le := intervalIntegral.integral_mono_on (by linarith : -T ≤ T) hint_tj_QR hint_rhs (fun t _ => hpt t)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finset_sum hint_v] at hint_le
  have hsum_step :
      (∑ v ∈ mrI H₁ P₁ Q₁, ∫ t in (-T)..T,
        Real.exp (-(α₁ * ((v : ℝ) / H₁))) * ‖R_fn v t‖ ^ 2) ≤
      8 * C_MV * ((T / X) * (∑ v ∈ mrI H₁ P₁ Q₁, Real.exp ((1 - α₁) / H₁) ^ v) +
        2 * (∑ v ∈ mrI H₁ P₁ Q₁, Real.exp (-(α₁ / H₁)) ^ v)) := by
    have hterm : ∀ v ∈ mrI H₁ P₁ Q₁,
        (∫ t in (-T)..T, Real.exp (-(α₁ * ((v : ℝ) / H₁))) * ‖R_fn v t‖ ^ 2) ≤
        8 * C_MV * ((T / X) * Real.exp ((1 - α₁) / H₁) ^ v +
          2 * Real.exp (-(α₁ / H₁)) ^ v) := by
      intro v hv
      rw [intervalIntegral.integral_const_mul]
      have h1 := mul_le_mul_of_nonneg_left (hRv_int v hv)
        (Real.exp_pos (-(α₁ * ((v : ℝ) / H₁)))).le
      have he1 : Real.exp (-(α₁ * ((v : ℝ) / H₁))) * Real.exp ((v : ℝ) / H₁) =
          Real.exp ((1 - α₁) / H₁) ^ v := by
        rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; ring
      have he2 : Real.exp (-(α₁ * ((v : ℝ) / H₁))) = Real.exp (-(α₁ / H₁)) ^ v := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      calc _ ≤ Real.exp (-(α₁ * ((v : ℝ) / H₁))) *
            (8 * C_MV * (T / X * Real.exp ((v : ℝ) / H₁) + 2)) := h1
        _ = 8 * C_MV * ((T / X) * (Real.exp (-(α₁ * ((v : ℝ) / H₁))) * Real.exp ((v : ℝ) / H₁)) +
            2 * Real.exp (-(α₁ * ((v : ℝ) / H₁)))) := by ring
        _ = 8 * C_MV * ((T / X) * Real.exp ((1 - α₁) / H₁) ^ v +
            2 * Real.exp (-(α₁ / H₁)) ^ v) := by rw [he1, he2]
    calc ∑ v ∈ mrI H₁ P₁ Q₁, ∫ t in (-T)..T,
          Real.exp (-(α₁ * ((v : ℝ) / H₁))) * ‖R_fn v t‖ ^ 2
        ≤ ∑ v ∈ mrI H₁ P₁ Q₁, 8 * C_MV * ((T / X) * Real.exp ((1 - α₁) / H₁) ^ v +
            2 * Real.exp (-(α₁ / H₁)) ^ v) := Finset.sum_le_sum hterm
      _ = 8 * C_MV * ((T / X) * (∑ v ∈ mrI H₁ P₁ Q₁, Real.exp ((1 - α₁) / H₁) ^ v) +
          2 * (∑ v ∈ mrI H₁ P₁ Q₁, Real.exp (-(α₁ / H₁)) ^ v)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hcomb := weighted_geom_comb_bound H₁ α₁ X T P₁ Q₁ hX_pos hT1 hP1_gt10 hP1_lt_Q1
    hlogQ1_gt hH1_gt2 hα1_pos hα1_lt halg hα_log
  have hstep1 := hint_le.trans (mul_le_mul_of_nonneg_left hsum_step hW_nn)
  have hstep2 := mul_le_mul_of_nonneg_left hstep1 (by norm_num : (0 : ℝ) ≤ 2)
  have hstep3 := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ 16 * C_MV)
  have hQ1_pos : 0 < Q₁ := by linarith
  have hnn : 0 ≤ C_MV * (T / (X / Q₁) + 1) * (1 / H₁) := by positivity
  calc 2 * (∫ t in (-T)..T,
          if t ∈ S then ‖∑ v ∈ mrI H₁ P₁ Q₁, Q_fn v t * R_fn v t‖ ^ 2 else 0)
      ≤ 2 * ((∑ v ∈ mrI H₁ P₁ Q₁, Real.exp (-(α₁ / H₁)) ^ v) *
          (8 * C_MV * ((T / X) * (∑ v ∈ mrI H₁ P₁ Q₁, Real.exp ((1 - α₁) / H₁) ^ v) +
            2 * (∑ v ∈ mrI H₁ P₁ Q₁, Real.exp (-(α₁ / H₁)) ^ v)))) := hstep2
    _ = (16 * C_MV) * ((∑ v ∈ mrI H₁ P₁ Q₁, Real.exp (-(α₁ / H₁)) ^ v) *
          ((T / X) * (∑ v ∈ mrI H₁ P₁ Q₁, Real.exp ((1 - α₁) / H₁) ^ v) +
            2 * (∑ v ∈ mrI H₁ P₁ Q₁, Real.exp (-(α₁ / H₁)) ^ v))) := by ring
    _ ≤ (16 * C_MV) * (108 * (T / (X / Q₁) + 1) * (1 / H₁)) := hstep3
    _ ≤ 12000 * C_MV * (T / (X / Q₁) + 1) * (1 / H₁) := by
        have hL : (16 * C_MV) * (108 * (T / (X / Q₁) + 1) * (1 / H₁)) =
            1728 * (C_MV * (T / (X / Q₁) + 1) * (1 / H₁)) := by ring
        have hR : 12000 * C_MV * (T / (X / Q₁) + 1) * (1 / H₁) =
            12000 * (C_MV * (T / (X / Q₁) + 1) * (1 / H₁)) := by ring
        linarith only [hnn, hL, hR]

/-! ### Main core bound for `T₁(η')` -/

theorem first_level_core_bound
    (hRamare : ∃ C_R : ℝ, 0 < C_R ∧
      ∀ (H P Q X T : ℝ) (a b c : ℕ → ℂ),
        1 ≤ H → 2 ≤ P → P ≤ Q → 4 * Q ≤ X → 1 ≤ T → 1 ≤ X →
        (∀ n, ‖a n‖ ≤ 1) → (∀ n, ‖b n‖ ≤ 1) → (∀ n, ‖c n‖ ≤ 1) →
        (∀ (m p : ℕ), p.Prime → P ≤ (p : ℝ) → (p : ℝ) ≤ Q → ¬ p ∣ m →
          a (m * p) = b m * c p) →
        (∫ t in (-T)..T,
            ‖(∑ n ∈ Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊,
                a n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)) -
              ∑ v ∈ mrI H P Q,
                mrQPoly c P Q (v : ℝ) H ((1 : ℂ) + (t : ℂ) * Complex.I) *
                  mrRPoly b P Q (v : ℝ) H X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) ≤
          C_R * ((T + X) / X) * (mrNoIntervalPrimeSum a P Q X + 1 / H + 1 / P + Q / X)) :
    ∃ C_core : ℝ, 0 < C_core ∧
      ∀ (η η' X₀ X T : ℝ) (P Q : ℕ → ℝ) (J : ℕ) (f : ℕ → ℂ) (t₁ : ℝ),
        0 < η → η < 1 / 6 → 0 < η' → η' ≤ η →
        ValidIntervals η X₀ P Q J →
        Real.sqrt X ≤ X₀ → X₀ ≤ X → Real.exp 10000 ≤ X →
        1 ≤ T → T ≤ X / 2 →
        IsCompletelyMultiplicative f →
        (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) →
        (mrH (P 1) (Q 1) η' 1 ≤ 2 ∨
          η' ≤ 2 / 13 ∨
          1 / mrAlpha η' 1 ≤ T / (X / Q 1) ∨
          1 ≤ (mrAlpha η' 1) ^ 2 * Real.log (Q 1)) →
        (∫ t in (-T)..T,
            if t ∈ mrTjSet f P Q η' 1 ∧ t ∈ highFreqT1 f t₁ X then
              ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2
            else 0) ≤
          C_core * (T / (X / Q 1) + 1) *
            (Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η) +
              Real.log X ^ (-(1 / 50 : ℝ))) := by
  obtain ⟨C_MV, hCMV_pos, hMV⟩ := dirichlet_mean_value
  obtain ⟨C_R, hCR_pos, hR⟩ := hRamare
  refine ⟨max (48 * C_MV) (12 * C_R + 12000 * C_MV), by positivity, ?_⟩
  intro η η' X₀ X T P Q J f t₁ hη0 hη6 hη'0 hη'_le hVal hSqrtX hX₀X hXmin hT1 hTX
    hfMult hfBound hCase
  have hη'6 : η' < 1 / 6 := lt_of_le_of_lt hη'_le hη6
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos 10000) hXmin
  have hX_ge4 : 4 ≤ X := by linarith [hXmin, Real.add_one_le_exp (10000 : ℝ)]
  have hlogX_ge : 10000 ≤ Real.log X := by
    rw [← Real.log_exp 10000]; exact Real.log_le_log (Real.exp_pos _) hXmin
  have hX₀_pos : 0 < X₀ := lt_of_lt_of_le (Real.sqrt_pos.mpr hX_pos) hSqrtX
  have hlogX₀_le : Real.log X₀ ≤ Real.log X := Real.log_le_log hX₀_pos hX₀X
  have hP1_gt10 : 10 < P 1 := hVal.P_one_gt
  have hP1_lt_Q1 : P 1 < Q 1 := hVal.P_lt_Q 1 le_rfl
  have hQ1_gt10 : 10 < Q 1 := lt_trans hP1_gt10 hP1_lt_Q1
  have hlogP1_gt : (9 : ℝ) / 4 < Real.log (P 1) :=
    lt_trans log_ten_gt_9_4 (Real.log_lt_log (by norm_num) hP1_gt10)
  have hlogQ1_gt : (9 : ℝ) / 4 < Real.log (Q 1) :=
    lt_trans log_ten_gt_9_4 (Real.log_lt_log (by norm_num) hQ1_gt10)
  have hQ1_le_QJ : Q 1 ≤ Q J := by
    have hmono : ∀ n : ℕ, 1 ≤ n → Q 1 ≤ Q n := by
      intro n hn
      induction n with
      | zero => omega
      | succ k ih =>
        rcases eq_or_lt_of_le hn with h | h
        · have : k = 0 := by omega
          subst this; exact le_rfl
        · have hk1 : 1 ≤ k := by omega
          exact (ih hk1).trans ((hVal.Q_lt_next_P k hk1).le.trans (hVal.P_lt_Q (k + 1) (by omega)).le)
    exact hmono J hVal.J_one_le
  have h4Q1_le_X : 4 * Q 1 ≤ X := by
    have hQJ_exp : Q J ≤ Real.exp (Real.sqrt (Real.log X)) :=
      hVal.Q_J_le.trans (Real.exp_le_exp.mpr (Real.sqrt_le_sqrt hlogX₀_le))
    have hsqrt_le : Real.sqrt (Real.log X) ≤ Real.log X / 100 := by
      rw [Real.sqrt_le_iff]; exact ⟨by positivity, by nlinarith⟩
    have h4_le : 4 ≤ Real.exp (Real.log X / 2) :=
      (by linarith : (4 : ℝ) ≤ Real.log X / 2 + 1).trans (Real.add_one_le_exp _)
    have hprod : 4 * Real.exp (Real.sqrt (Real.log X)) ≤
        Real.exp (Real.log X / 2) * Real.exp (Real.log X / 100) :=
      mul_le_mul h4_le (Real.exp_le_exp.mpr hsqrt_le) (Real.exp_pos _).le (Real.exp_pos _).le
    rw [← Real.exp_add] at hprod
    calc 4 * Q 1 ≤ 4 * Q J := by linarith
      _ ≤ 4 * Real.exp (Real.sqrt (Real.log X)) := by linarith
      _ ≤ Real.exp (Real.log X / 2 + Real.log X / 100) := hprod
      _ ≤ Real.exp (Real.log X) := Real.exp_le_exp.mpr (by linarith)
      _ = X := Real.exp_log hX_pos
  set H₁ : ℝ := mrH (P 1) (Q 1) η' 1
  set α₁ : ℝ := mrAlpha η' 1
  have hH1_eq : H₁ = (P 1) ^ ((1 : ℝ) / 6 - η') / Real.log (Q 1) ^ ((1 : ℝ) / 3) := by
    simp [H₁, mrH]
  have hH1_pos : 0 < H₁ := by rw [hH1_eq]; positivity
  have hα1_pos : 0 < α₁ := by unfold α₁ mrAlpha; push_cast; linarith
  have hα1_lt : α₁ < 1 / 4 := by unfold α₁ mrAlpha; push_cast; linarith
  have hinvH1_le : 1 / H₁ ≤ Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η) := by
    rw [hH1_eq, one_div_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  have hQ1X_le : Q 1 / X ≤ Real.log X ^ (-(1 / 50 : ℝ)) := by
    have hQJ_exp : Q J ≤ Real.exp (Real.sqrt (Real.log X)) :=
      hVal.Q_J_le.trans (Real.exp_le_exp.mpr (Real.sqrt_le_sqrt hlogX₀_le))
    have hsqrt_le : Real.sqrt (Real.log X) ≤ Real.log X / 50 := by
      rw [Real.sqrt_le_iff]; exact ⟨by positivity, by nlinarith⟩
    have hQ1_le_X50 : Q 1 ≤ X ^ ((1 : ℝ) / 50) := by
      calc Q 1 ≤ Q J := hQ1_le_QJ
        _ ≤ Real.exp (Real.sqrt (Real.log X)) := hQJ_exp
        _ ≤ Real.exp (Real.log X / 50) := Real.exp_le_exp.mpr hsqrt_le
        _ = X ^ ((1 : ℝ) / 50) := by rw [Real.rpow_def_of_pos hX_pos]; ring_nf
    have hlogX_le_X : Real.log X ≤ X ^ (49 : ℝ) := by
      have h1 : Real.log X ≤ X := by linarith [Real.log_le_sub_one_of_pos hX_pos]
      calc Real.log X ≤ X := h1
        _ = X ^ (1 : ℝ) := (Real.rpow_one X).symm
        _ ≤ X ^ (49 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hfinal : X ^ ((1 : ℝ) / 50) / X ≤ Real.log X ^ (-(1 / 50 : ℝ)) := by
      rw [Real.rpow_neg (by linarith : 0 ≤ Real.log X), div_le_iff₀ hX_pos]
      have h1 : Real.log X ^ ((1 : ℝ) / 50) ≤ X ^ ((49 : ℝ) / 50) := by
        have := Real.rpow_le_rpow (by linarith : 0 ≤ Real.log X) hlogX_le_X (by positivity : (0 : ℝ) ≤ 1 / 50)
        have h49 : (49 : ℝ) * ((1 : ℝ) / 50) = (49 : ℝ) / 50 := by norm_num
        rwa [← Real.rpow_mul hX_pos.le, h49] at this
      have h2 : X ^ ((1 : ℝ) / 50) * Real.log X ^ ((1 : ℝ) / 50) ≤ X := by
        calc X ^ ((1 : ℝ) / 50) * Real.log X ^ ((1 : ℝ) / 50)
            ≤ X ^ ((1 : ℝ) / 50) * X ^ ((49 : ℝ) / 50) :=
              mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hX_pos.le _)
          _ = X ^ ((1 : ℝ) / 50 + (49 : ℝ) / 50) := (Real.rpow_add hX_pos _ _).symm
          _ = X := by norm_num
      rw [inv_mul_eq_div, le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _)]
      exact h2
    exact (div_le_div_of_nonneg_right hQ1_le_X50 hX_pos.le).trans hfinal
  set A : ℝ := Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η)
  set B : ℝ := Real.log X ^ (-(1 / 50 : ℝ))
  set F : ℝ := T / (X / Q 1) + 1
  have hF_def : F = T / (X / Q 1) + 1 := rfl
  have hA_nn : 0 ≤ A := by positivity
  have hB_pos : 0 < B := Real.rpow_pos_of_pos (by linarith) _
  have hF_ge1 : 1 ≤ F := by
    change 1 ≤ T / (X / Q 1) + 1
    have : 0 ≤ T / (X / Q 1) := by positivity
    linarith
  have h1P1_le_A : 1 / P 1 ≤ A := by
    have hlog1 : 1 ≤ Real.log (Q 1) ^ ((1 : ℝ) / 3) :=
      Real.one_le_rpow (by linarith) (by positivity)
    have hPpow : (P 1) ^ ((1 : ℝ) / 6 - η) ≤ P 1 := by
      calc (P 1) ^ ((1 : ℝ) / 6 - η) ≤ (P 1) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = P 1 := Real.rpow_one _
    exact div_le_div₀ (by positivity) hlog1 (by positivity) hPpow
  -- Case split on H₁ ≤ 2 vs 2 < H₁
  by_cases hH1_le2 : H₁ ≤ 2
  · have hcont_sq : Continuous fun t : ℝ =>
        ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2 :=
      (continuous_dirPolyTypical_line P Q J f X).norm.pow 2
    have hint_lhs : IntervalIntegrable (fun t : ℝ =>
        if t ∈ mrTjSet f P Q η' 1 ∧ t ∈ highFreqT1 f t₁ X then
          ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2
        else 0) volume (-T) T := by
      have hfun : (fun t : ℝ =>
          if t ∈ mrTjSet f P Q η' 1 ∧ t ∈ highFreqT1 f t₁ X then
            ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2
          else 0) =
          (mrTjSet f P Q η' 1 ∩ highFreqT1 f t₁ X).indicator
            (fun t : ℝ => ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2) := by
        funext t; simp [Set.indicator, Set.mem_inter_iff]
      rw [hfun]
      have hm := (measurableSet_mrTjSet_fl f P Q η' 1).inter (measurableSet_highFreqT1 f t₁ X)
      exact ⟨(hcont_sq.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator hm,
        (hcont_sq.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator hm⟩
    have hmono := intervalIntegral.integral_mono_on (by linarith : -T ≤ T) hint_lhs
      (hcont_sq.intervalIntegrable (-T) T) (fun t _ => by split_ifs; exact le_rfl; positivity)
    have hdmv := dirPolyTypical_mean_square_le_fl hCMV_pos hMV P Q J f X T hX_ge4 hT1 hTX hfBound
    have hhalf : (1 : ℝ) / 2 ≤ A + B := by
      have : (1 : ℝ) / 2 ≤ 1 / H₁ := one_div_le_one_div_of_le hH1_pos hH1_le2
      linarith
    calc (∫ t in (-T)..T, _) ≤ 24 * C_MV := hmono.trans hdmv
      _ = (48 * C_MV) * 1 * (1 / 2) := by ring
      _ ≤ (48 * C_MV) * F * (A + B) := by gcongr
      _ ≤ max (48 * C_MV) (12 * C_R + 12000 * C_MV) * F * (A + B) := by
          gcongr; exact le_max_left _ _
  · push_neg at hH1_le2
    have hCase' : η' ≤ 2 / 13 ∨ 1 / α₁ ≤ T / (X / Q 1) ∨ 1 ≤ α₁ ^ 2 * Real.log (Q 1) := by
      rcases hCase with h | h
      · exact absurd h (not_le.mpr hH1_le2)
      · exact h
    -- Ramaré decomposition at level j = 1 with H₁
    let a : ℕ → ℂ := fun n => if 1 ≤ n ∧ HasTypicalFactors P Q J n then f n else 0
    let b₁ : ℕ → ℂ := fun n => if 1 ≤ n ∧ HasTypicalFactorsExcept P Q J 1 n then f n else 0
    let c : ℕ → ℂ := fun n => if 1 ≤ n then f n else 0
    have ha_bd : ∀ n, ‖a n‖ ≤ 1 := by
      intro n; simp only [a]; split_ifs with h
      · exact hfBound n h.1
      · simp
    have hb₁_bd : ∀ n, ‖b₁ n‖ ≤ 1 := by
      intro n; simp only [b₁]; split_ifs with h
      · exact hfBound n h.1
      · simp
    have hc_bd : ∀ n, ‖c n‖ ≤ 1 := by
      intro n; simp only [c]; split_ifs with h
      · exact hfBound n h
      · simp
    have hQ_lt_P_of_gt : ∀ i : ℕ, 1 < i → Q 1 < P i := by
      intro i hi
      have hrec : ∀ k : ℕ, 2 ≤ k → Q 1 < P k := by
        intro k hk
        induction k with
        | zero => omega
        | succ m ih =>
          rcases eq_or_lt_of_le hk with h | h
          · have : m = 1 := by omega
            subst this; exact hVal.Q_lt_next_P 1 le_rfl
          · have hm2 : 2 ≤ m := by omega
            exact (ih hm2).trans ((hVal.P_lt_Q m (by omega)).trans (hVal.Q_lt_next_P m (by omega)))
      exact hrec i (by omega)
    have hfac : ∀ (m p : ℕ), p.Prime → P 1 ≤ (p : ℝ) → (p : ℝ) ≤ Q 1 → ¬ p ∣ m →
        a (m * p) = b₁ m * c p := by
      intro m p hp hpP hpQ _hndvd
      by_cases hm0 : m = 0
      · subst hm0; simp [a, b₁]
      · have hm1 : 1 ≤ m := by omega
        have hp1 : 1 ≤ p := hp.one_le
        have hmp1 : 1 ≤ m * p := Nat.mul_pos hm1 hp1
        have hiff : HasTypicalFactors P Q J (m * p) ↔ HasTypicalFactorsExcept P Q J 1 m := by
          constructor
          · intro htyp i hi hi1
            obtain ⟨q, hq, hqmp, hqP, hqQ⟩ := htyp i hi
            have hqp : q ≠ p := by
              intro heq; subst heq
              have := hQ_lt_P_of_gt i (by have := (Finset.mem_Icc.mp hi).1; omega)
              linarith
            rcases hq.dvd_mul.mp hqmp with hqm | hqp_dvd
            · exact ⟨q, hq, hqm, hqP, hqQ⟩
            · exact absurd ((Nat.dvd_prime hp).mp hqp_dvd |>.resolve_left hq.ne_one) hqp
          · intro hex i hi
            by_cases hi1 : i = 1
            · subst hi1; exact ⟨p, hp, dvd_mul_left p m, hpP, hpQ⟩
            · obtain ⟨q, hq, hqm, hqP, hqQ⟩ := hex i hi hi1
              exact ⟨q, hq, dvd_mul_of_dvd_left hqm p, hqP, hqQ⟩
        simp only [a, b₁, c, hmp1, hm1, hp1, true_and, if_pos trivial]
        by_cases hcond : HasTypicalFactorsExcept P Q J 1 m
        · rw [if_pos (hiff.mpr hcond), if_pos hcond]
          exact hfMult.2 m p hm1 hp1
        · rw [if_neg (fun h => hcond (hiff.mp h)), if_neg hcond, zero_mul]
    have hF_eq : ∀ t : ℝ,
        dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X =
        ∑ n ∈ Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊, a n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I) := by
      intro t
      unfold dirPolyTypical
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := le_trans (Nat.le_floor (by norm_num; linarith)) (Finset.mem_Icc.mp hn).1
      simp only [a, hn1, true_and]; split_ifs <;> simp
    have hQ_eq_c : ∀ (v : ℕ) (t : ℝ),
        mrQPoly c (P 1) (Q 1) (v : ℝ) H₁ ((1 : ℂ) + (t : ℂ) * Complex.I) =
        mrQPoly f (P 1) (Q 1) (v : ℝ) H₁ ((1 : ℂ) + (t : ℂ) * Complex.I) := by
      intro v t; unfold mrQPoly
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp1 : 1 ≤ p := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1; omega
      simp [c, hp1]
    have hno_zero : mrNoIntervalPrimeSum a (P 1) (Q 1) X = 0 := by
      unfold mrNoIntervalPrimeSum
      refine Finset.sum_eq_zero fun n hn => ?_
      have hno := (Finset.mem_filter.mp hn).2
      have hnot : ¬ HasTypicalFactors P Q J n := by
        intro htyp
        obtain ⟨p, hp, hpn, hpP, hpQ⟩ := htyp 1 (Finset.mem_Icc.mpr ⟨le_rfl, hVal.J_one_le⟩)
        exact hno p hp hpP hpQ hpn
      simp [a, hnot]
    set I₁ := mrI H₁ (P 1) (Q 1)
    let QR : ℝ → ℂ := fun t =>
      ∑ v ∈ I₁,
        mrQPoly c (P 1) (Q 1) (v : ℝ) H₁ ((1 : ℂ) + (t : ℂ) * Complex.I) *
          mrRPoly b₁ (P 1) (Q 1) (v : ℝ) H₁ X ((1 : ℂ) + (t : ℂ) * Complex.I)
    have hcont_QR : Continuous QR :=
      continuous_finset_sum _ fun v _ =>
        (continuous_mrQPoly_fl c (P 1) (Q 1) (v : ℝ) H₁).mul
          (continuous_mrRPoly_fl b₁ (P 1) (Q 1) (v : ℝ) H₁ X)
    -- Split integral into 2*(error) + 2*(main)
    have hsplit_int :
        (∫ t in (-T)..T,
            if t ∈ mrTjSet f P Q η' 1 ∧ t ∈ highFreqT1 f t₁ X then
              ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2
            else 0) ≤
        2 * (∫ t in (-T)..T,
            ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X - QR t‖ ^ 2) +
        2 * (∫ t in (-T)..T,
            if t ∈ mrTjSet f P Q η' 1 then ‖QR t‖ ^ 2 else 0) := by
      have hpt : ∀ t : ℝ,
          (if t ∈ mrTjSet f P Q η' 1 ∧ t ∈ highFreqT1 f t₁ X then
            ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2
          else 0) ≤
          2 * ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X - QR t‖ ^ 2 +
          2 * (if t ∈ mrTjSet f P Q η' 1 then ‖QR t‖ ^ 2 else 0) := by
        intro t; split_ifs with h1 h2
        · have htri : ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ≤
              ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X - QR t‖ + ‖QR t‖ := by
            simpa [sub_add_cancel] using
              norm_add_le (dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X - QR t) (QR t)
          nlinarith [sq_nonneg (‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X - QR t‖ - ‖QR t‖),
            norm_nonneg (dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X)]
        · exact absurd h1.1 h2
        · positivity
        · positivity
      have hint_lhs : IntervalIntegrable (fun t : ℝ =>
          if t ∈ mrTjSet f P Q η' 1 ∧ t ∈ highFreqT1 f t₁ X then
            ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2
          else 0) volume (-T) T := by
        have hcont_sq := (continuous_dirPolyTypical_line P Q J f X).norm.pow 2
        have hfun : (fun t : ℝ =>
            if t ∈ mrTjSet f P Q η' 1 ∧ t ∈ highFreqT1 f t₁ X then
              ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2
            else 0) =
            (mrTjSet f P Q η' 1 ∩ highFreqT1 f t₁ X).indicator
              (fun t : ℝ => ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2) := by
          funext t; simp [Set.indicator, Set.mem_inter_iff]
        rw [hfun]
        have hm := (measurableSet_mrTjSet_fl f P Q η' 1).inter (measurableSet_highFreqT1 f t₁ X)
        exact ⟨(hcont_sq.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator hm,
          (hcont_sq.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator hm⟩
      have hint_err : IntervalIntegrable (fun t : ℝ =>
          2 * ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X - QR t‖ ^ 2) volume (-T) T :=
        (continuous_const.mul
          (((continuous_dirPolyTypical_line P Q J f X).sub hcont_QR).norm.pow 2)).intervalIntegrable (-T) T
      have hint_main : IntervalIntegrable (fun t : ℝ =>
          2 * (if t ∈ mrTjSet f P Q η' 1 then ‖QR t‖ ^ 2 else 0)) volume (-T) T := by
        have hfun : (fun t : ℝ => 2 * (if t ∈ mrTjSet f P Q η' 1 then ‖QR t‖ ^ 2 else 0)) =
            (mrTjSet f P Q η' 1).indicator (fun t : ℝ => 2 * ‖QR t‖ ^ 2) := by
          funext t; simp [Set.indicator]
        rw [hfun]
        have hc : Continuous (fun t : ℝ => 2 * ‖QR t‖ ^ 2) :=
          continuous_const.mul (hcont_QR.norm.pow 2)
        have hm := measurableSet_mrTjSet_fl f P Q η' 1
        exact ⟨(hc.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator hm,
          (hc.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator hm⟩
      have hle := intervalIntegral.integral_mono_on (by linarith : -T ≤ T) hint_lhs
        (hint_err.add hint_main) (fun t _ => hpt t)
      rw [intervalIntegral.integral_add hint_err hint_main,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hle
      exact hle
    -- Part A: Ramaré error bound
    have herr_bound :
        2 * (∫ t in (-T)..T,
            ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X - QR t‖ ^ 2) ≤
        12 * C_R * F * (A + B) := by
      have hR_app := hR H₁ (P 1) (Q 1) X T a b₁ c
        (by linarith) (by linarith) hP1_lt_Q1.le h4Q1_le_X hT1 (by linarith)
        ha_bd hb₁_bd hc_bd hfac
      rw [hno_zero, zero_add] at hR_app
      have hfn_eq : (fun t : ℝ =>
          ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X - QR t‖ ^ 2) =
          fun t : ℝ =>
            ‖(∑ n ∈ Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊,
                a n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)) -
              ∑ v ∈ I₁,
                mrQPoly c (P 1) (Q 1) (v : ℝ) H₁ ((1 : ℂ) + (t : ℂ) * Complex.I) *
                  mrRPoly b₁ (P 1) (Q 1) (v : ℝ) H₁ X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 := by
        funext t; rw [hF_eq t]
      rw [hfn_eq]
      have hTX_le : (T + X) / X ≤ 2 * F := by
        have h1 : T / X ≤ T / (X / Q 1) := by
          rw [div_div_eq_mul_div, div_le_div_iff₀ hX_pos hX_pos]
          exact mul_le_mul_of_nonneg_right (by nlinarith only [hT1, hQ1_gt10]) hX_pos.le
        have h2 : (T + X) / X = T / X + 1 := by field_simp [hX_pos.ne']
        have hpos : 0 ≤ T / (X / Q 1) := by positivity
        change (T + X) / X ≤ 2 * (T / (X / Q 1) + 1)
        rw [h2]; linarith
      have hsum_le : 1 / H₁ + 1 / P 1 + Q 1 / X ≤ 2 * (A + B) := by linarith
      have hsum_nn : 0 ≤ 1 / H₁ + 1 / P 1 + Q 1 / X := by positivity
      calc 2 * (∫ t in (-T)..T, _)
          ≤ 2 * (C_R * ((T + X) / X) * (1 / H₁ + 1 / P 1 + Q 1 / X)) :=
            mul_le_mul_of_nonneg_left hR_app (by norm_num)
        _ ≤ 2 * (C_R * (2 * F) * (2 * (A + B))) := by gcongr
        _ = 8 * C_R * F * (A + B) := by ring
        _ ≤ 12 * C_R * F * (A + B) := by
            have hnn : 0 ≤ C_R * F * (A + B) := by positivity
            linarith
    -- Helper: per-v mean-square bound for mrRPoly b₁
    have hRv_int : ∀ v ∈ I₁,
        (∫ t in (-T)..T,
            ‖mrRPoly b₁ (P 1) (Q 1) (v : ℝ) H₁ X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) ≤
        8 * C_MV * (T / X * Real.exp ((v : ℝ) / H₁) + 2) := by
      intro v hv
      apply mrRPoly_mean_square_le hCMV_pos hMV b₁ (P 1) (Q 1) (v : ℝ) H₁ X T hb₁_bd hT1
      have hv_le : (v : ℝ) / H₁ ≤ Real.log (Q 1) := by
        rw [div_le_iff₀ hH1_pos, mul_comm (Real.log (Q 1)) H₁]
        exact (Nat.cast_le.mpr (Finset.mem_Icc.mp hv).2).trans
          (Nat.floor_le (mul_nonneg hH1_pos.le (by linarith : 0 ≤ Real.log (Q 1))))
      have hexp_ge : 1 / Q 1 ≤ Real.exp (-((v : ℝ) / H₁)) := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (Real.exp_pos _) (by
          calc Real.exp ((v : ℝ) / H₁) ≤ Real.exp (Real.log (Q 1)) := Real.exp_le_exp.mpr hv_le
            _ = Q 1 := Real.exp_log (by linarith : 0 < Q 1))
      calc (4 : ℝ) ≤ X / Q 1 := by rw [le_div_iff₀ (by linarith : 0 < Q 1)]; linarith
        _ = X * (1 / Q 1) := by ring
        _ ≤ X * Real.exp (-((v : ℝ) / H₁)) := mul_le_mul_of_nonneg_left hexp_ge hX_pos.le
    -- Part B: Main term bound, split into unweighted (2a) vs weighted (2b)
    have hmain_bound :
        2 * (∫ t in (-T)..T, if t ∈ mrTjSet f P Q η' 1 then ‖QR t‖ ^ 2 else 0) ≤
        12000 * C_MV * F * A := by
      have halg := mrH_sq_log_mul_rpow_eq_inv (by linarith : 1 < P 1) (by linarith : 1 < Q 1) hη'0 hη'6
      have hS_meas : MeasurableSet (mrTjSet f P Q η' 1) := measurableSet_mrTjSet_fl f P Q η' 1
      have hS_Q : ∀ t ∈ mrTjSet f P Q η' 1, ∀ v ∈ mrI H₁ (P 1) (Q 1),
          ‖mrQPoly c (P 1) (Q 1) (v : ℝ) H₁ ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
            Real.exp (-(α₁ * (v : ℝ) / H₁)) := fun t ht v hv => by
        rw [hQ_eq_c v t]; exact ht.1 v hv
      have hQ_cont : ∀ v : ℕ, Continuous fun t : ℝ =>
          mrQPoly c (P 1) (Q 1) (v : ℝ) H₁ ((1 : ℂ) + (t : ℂ) * Complex.I) :=
        fun v => continuous_mrQPoly_fl c (P 1) (Q 1) (v : ℝ) H₁
      have hR_cont : ∀ v : ℕ, Continuous fun t : ℝ =>
          mrRPoly b₁ (P 1) (Q 1) (v : ℝ) H₁ X ((1 : ℂ) + (t : ℂ) * Complex.I) :=
        fun v => continuous_mrRPoly_fl b₁ (P 1) (Q 1) (v : ℝ) H₁ X
      have hstep_H1 :
          2 * (∫ t in (-T)..T, if t ∈ mrTjSet f P Q η' 1 then ‖QR t‖ ^ 2 else 0) ≤
          12000 * C_MV * F * (1 / H₁) := by
        rcases hCase' with hη'_small | hT_large | hα_log
        · have hα_inv_le : 1 / α₁ ≤ 52 * (T / (X / Q 1) + 1) := by
            have hα_ge : (1 : ℝ) / 52 ≤ α₁ := by unfold α₁ mrAlpha; push_cast; linarith
            have h1 : 1 / α₁ ≤ 52 := by rw [div_le_iff₀ hα1_pos]; linarith
            have h2 : 0 ≤ T / (X / Q 1) := by positivity
            nlinarith
          exact first_level_unweighted_main_bound C_MV H₁ α₁ X T (P 1) (Q 1)
            (fun v t => mrQPoly c (P 1) (Q 1) (v : ℝ) H₁ ((1 : ℂ) + (t : ℂ) * Complex.I))
            (fun v t => mrRPoly b₁ (P 1) (Q 1) (v : ℝ) H₁ X ((1 : ℂ) + (t : ℂ) * Complex.I))
            (mrTjSet f P Q η' 1) hCMV_pos hX_pos hT1 hP1_gt10 hP1_lt_Q1 (by linarith)
            hH1_le2 hα1_pos hα1_lt halg hS_meas hQ_cont hR_cont hS_Q hRv_int hα_inv_le
        · have hα_inv_le : 1 / α₁ ≤ 52 * (T / (X / Q 1) + 1) := by
            have : 0 ≤ T / (X / Q 1) := by positivity
            linarith
          exact first_level_unweighted_main_bound C_MV H₁ α₁ X T (P 1) (Q 1)
            (fun v t => mrQPoly c (P 1) (Q 1) (v : ℝ) H₁ ((1 : ℂ) + (t : ℂ) * Complex.I))
            (fun v t => mrRPoly b₁ (P 1) (Q 1) (v : ℝ) H₁ X ((1 : ℂ) + (t : ℂ) * Complex.I))
            (mrTjSet f P Q η' 1) hCMV_pos hX_pos hT1 hP1_gt10 hP1_lt_Q1 (by linarith)
            hH1_le2 hα1_pos hα1_lt halg hS_meas hQ_cont hR_cont hS_Q hRv_int hα_inv_le
        · exact first_level_weighted_main_bound C_MV H₁ α₁ X T (P 1) (Q 1)
            (fun v t => mrQPoly c (P 1) (Q 1) (v : ℝ) H₁ ((1 : ℂ) + (t : ℂ) * Complex.I))
            (fun v t => mrRPoly b₁ (P 1) (Q 1) (v : ℝ) H₁ X ((1 : ℂ) + (t : ℂ) * Complex.I))
            (mrTjSet f P Q η' 1) hCMV_pos hX_pos hT1 hP1_gt10 hP1_lt_Q1 (by linarith)
            hH1_le2 hα1_pos hα1_lt halg hS_meas hQ_cont hR_cont hS_Q hRv_int hα_log
      exact hstep_H1.trans (mul_le_mul_of_nonneg_left hinvH1_le (by positivity))
    -- Combine Part A and Part B
    have htotal : 12 * C_R * F * (A + B) + 12000 * C_MV * F * A ≤
        (12 * C_R + 12000 * C_MV) * F * (A + B) := by
      have hnn : 0 ≤ 12000 * C_MV * F * B := by positivity
      linarith
    have hfinal : (12 * C_R + 12000 * C_MV) * F * (A + B) ≤
        max (48 * C_MV) (12 * C_R + 12000 * C_MV) * F * (A + B) := by
      gcongr; exact le_max_right _ _
    exact (hsplit_int.trans (add_le_add herr_bound hmain_bound)).trans (htotal.trans hfinal)

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare
