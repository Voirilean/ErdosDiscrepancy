import Mathlib
import ErdosDiscrepancy.Specs.MajorArcAux
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.ParsevalBound

set_option maxHeartbeats 2000000

noncomputable section
open scoped BigOperators Classical
open MeasureTheory

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MajorArc.ThmA2

open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.Defs
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.ParsevalAux

/-- Norm of `n^{1+it}` for positive integer `n`. -/
lemma norm_natCast_cpow_line (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    ‖(n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)‖ = (n : ℝ) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hcast : ((n : ℂ)) = (((n : ℝ)) : ℂ) := by norm_num
  rw [Complex.norm_eq_abs, hcast, Complex.abs_cpow_eq_rpow_re_of_pos hnpos]
  have hre : ((1 : ℂ) + (t : ℂ) * Complex.I).re = 1 := by simp
  rw [hre, Real.rpow_one]

lemma complex_re_le_norm_local (z : ℂ) : z.re ≤ ‖z‖ := by
  simpa [Complex.norm_eq_abs] using Complex.re_le_abs z

/-- Monotonicity of `primeDist` in the scale `X`. -/
lemma primeDist_mono_local {f : ℕ → ℂ}
    (hf : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) (u : ℝ) {X Y : ℝ} (hXY : X ≤ Y) :
    primeDist f u X ≤ primeDist f u Y := by
  unfold primeDist
  set s : Finset ℕ := (Finset.Icc 2 ⌊X⌋₊).filter Nat.Prime
  set t : Finset ℕ := (Finset.Icc 2 ⌊Y⌋₊).filter Nat.Prime
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro p hp
    simp only [s, t, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, le_trans hp.1.2 (Nat.floor_mono hXY)⟩, hp.2⟩
  · intro p hp hpnot
    have hp2 : 2 ≤ p := by
      simp only [t, Finset.mem_filter, Finset.mem_Icc] at hp
      exact hp.1.1
    have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hp1 : 1 ≤ p := by omega
    have hz : ((f p) * (p : ℂ) ^ (-(u : ℂ) * Complex.I)).re ≤ 1 := by
      have hnorm : ‖(f p) * (p : ℂ) ^ (-(u : ℂ) * Complex.I)‖ ≤ 1 := by
        have h1 : ‖f p‖ ≤ 1 := hf p hp1
        have h2 : ‖(p : ℂ) ^ (-(u : ℂ) * Complex.I)‖ = 1 := by
          have hcast : ((p : ℂ)) = (((p : ℝ)) : ℂ) := by norm_num
          rw [Complex.norm_eq_abs, hcast, Complex.abs_cpow_eq_rpow_re_of_pos hppos]
          have hre : (-(u : ℂ) * Complex.I).re = 0 := by simp
          rw [hre, Real.rpow_zero]
        calc ‖f p * (p : ℂ) ^ (-(u : ℂ) * Complex.I)‖
            = ‖f p‖ * ‖(p : ℂ) ^ (-(u : ℂ) * Complex.I)‖ := norm_mul _ _
          _ = ‖f p‖ * 1 := by rw [h2]
          _ = ‖f p‖ := by ring
          _ ≤ 1 := h1
      exact le_trans (complex_re_le_norm_local _) hnorm
    exact div_nonneg (by linarith) hppos.le

/-- Splitting an `Icc` sum at an intermediate point `c`, subtracting the overlap. -/
lemma sum_Icc_split_local (g : ℕ → ℂ) {a c b : ℕ} (hac : a ≤ c) (hcb : c ≤ b) :
    ∑ n ∈ Finset.Icc a b, g n =
      (∑ n ∈ Finset.Icc a c, g n) + (∑ n ∈ Finset.Icc c b, g n) - g c := by
  have hunion : Finset.Icc a b = Finset.Icc a c ∪ Finset.Icc c b := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_union]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hnc : n ≤ c
      · exact Or.inl ⟨h1, hnc⟩
      · exact Or.inr ⟨by omega, h2⟩
    · rintro (h | h)
      · exact ⟨h.1, le_trans h.2 hcb⟩
      · exact ⟨le_trans hac h.1, h.2⟩
  have hinter : Finset.Icc a c ∩ Finset.Icc c b = {c} := by
    ext n
    simp only [Finset.mem_inter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_, h1⟩, ⟨h2, _⟩⟩
      omega
    · rintro rfl
      exact ⟨⟨hac, le_rfl⟩, ⟨le_rfl, hcb⟩⟩
  have h := Finset.sum_union_inter (s₁ := Finset.Icc a c) (s₂ := Finset.Icc c b) (f := g)
  rw [← hunion, hinter, Finset.sum_singleton] at h
  simpa using congrArg (fun x => x - g c) h

/-- The weighted sum over `Icc ⌊X⌋ ⌊2X⌋` is `dirPolyTypical`. -/
lemma sum_Icc_typical_eq_local (P Q : ℕ → ℝ) (J : ℕ) (f : ℕ → ℂ) (s : ℂ)
    (X : ℝ) (hX : 1 ≤ X) :
    (∑ n ∈ Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊,
      (if 1 ≤ n ∧ HasTypicalFactors P Q J n then f n / (n : ℂ) ^ s else 0)) =
      dirPolyTypical P Q J f s X := by
  unfold dirPolyTypical
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn1 : 1 ≤ n := by
    rw [Finset.mem_Icc] at hn
    have hfloor : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by simpa using hX)
    omega
  simp [hn1]

/-- Decomposition of `APoly` for the truncated typical sequence into two `dirPolyTypical`
polynomials at scales `X` and `2X`, minus the boundary term at `⌊2X⌋`. -/
lemma dPoly_typical_eq_local (P Q : ℕ → ℝ) (J : ℕ) (f : ℕ → ℂ) (X t : ℝ) (hX : 10 ≤ X) :
    APoly (fun n => if 1 ≤ n ∧ HasTypicalFactors P Q J n then f n else 0) X t =
      dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X
      + dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) (2 * X)
      - (if 1 ≤ ⌊2 * X⌋₊ ∧ HasTypicalFactors P Q J ⌊2 * X⌋₊ then
          f ⌊2 * X⌋₊ / ((⌊2 * X⌋₊ : ℕ) : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)
        else 0) := by
  have hX0 : 0 ≤ X := by linarith
  have hX1 : 1 ≤ X := by linarith
  set s : ℂ := (1 : ℂ) + (t : ℂ) * Complex.I with hs
  set a : ℕ → ℂ := fun n => if 1 ≤ n ∧ HasTypicalFactors P Q J n then f n else 0 with ha
  have hdiv : ∀ n : ℕ, a n / (n : ℂ) ^ s =
      (if 1 ≤ n ∧ HasTypicalFactors P Q J n then f n / (n : ℂ) ^ s else 0) := by
    intro n
    simp only [ha]
    split_ifs <;> simp
  have hac : ⌊X⌋₊ ≤ ⌊2 * X⌋₊ := Nat.floor_mono (by linarith : X ≤ 2 * X)
  have hcb : ⌊2 * X⌋₊ ≤ ⌊4 * X⌋₊ := Nat.floor_mono (by linarith : 2 * X ≤ 4 * X)
  have h4floor : ⌊2 * (2 * X)⌋₊ = ⌊4 * X⌋₊ := by
    congr 1
    ring
  change dPoly a X s = _
  unfold dPoly
  rw [sum_Icc_split_local (fun n => a n / (n : ℂ) ^ s) hac hcb]
  simp_rw [hdiv]
  rw [sum_Icc_typical_eq_local P Q J f s X hX1]
  have hsecond : (∑ n ∈ Finset.Icc ⌊2 * X⌋₊ ⌊4 * X⌋₊,
      (if 1 ≤ n ∧ HasTypicalFactors P Q J n then f n / (n : ℂ) ^ s else 0)) =
      dirPolyTypical P Q J f s (2 * X) := by
    rw [← h4floor]
    exact sum_Icc_typical_eq_local P Q J f s (2 * X) (by linarith)
  rw [hsecond]

/-- Continuity of `APoly a X` for `X ≥ 1`. -/
lemma continuous_APoly_local (a : ℕ → ℂ) (X : ℝ) (hX : 1 ≤ X) :
    Continuous (APoly a X) := by
  unfold APoly dPoly
  refine continuous_finset_sum _ fun n hn => ?_
  have hn0 : (n : ℂ) ≠ 0 := by
    rw [Finset.mem_Icc] at hn
    have h1 : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by simpa using hX)
    exact Nat.cast_ne_zero.2 (by omega)
  refine continuous_const.div (Continuous.const_cpow (by fun_prop) (Or.inl hn0)) fun t => ?_
  rw [Ne, Complex.cpow_eq_zero_iff]
  exact fun h => hn0 h.1

/-- Continuity of `dirPolyTypical` along `1 + it`. -/
lemma continuous_dirPolyTypical_local (P Q : ℕ → ℝ) (J : ℕ) (f : ℕ → ℂ) (X : ℝ) :
    Continuous fun t : ℝ => dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X := by
  unfold dirPolyTypical
  refine continuous_finset_sum _ fun n _ => ?_
  by_cases hn0 : n = 0
  · subst hn0
    have hzero : (fun t : ℝ => f 0 / ((0 : ℕ) : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)) = fun _ => 0 := by
      funext t
      have hs : ((1 : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
        intro h
        have hre := congrArg Complex.re h
        simp at hre
      rw [show ((0 : ℕ) : ℂ) = 0 from Nat.cast_zero, Complex.zero_cpow hs, div_zero]
    rw [hzero]
    exact continuous_const
  · have hn' : (n : ℂ) ≠ 0 := by simpa using hn0
    have hlin : Continuous fun t : ℝ =>
        ((1 : ℂ) + (t : ℂ) * Complex.I) * Complex.log (n : ℂ) := by
      have h1 : Continuous fun t : ℝ => ((1 : ℂ) + (t : ℂ) * Complex.I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      exact h1.mul continuous_const
    have hEq : (fun t : ℝ => f n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)) =
        fun t : ℝ => f n / Complex.exp (((1 : ℂ) + (t : ℂ) * Complex.I) * Complex.log (n : ℂ)) := by
      funext t
      rw [Complex.cpow_def_of_ne_zero hn', mul_comm (Complex.log (n : ℂ))]
    rw [hEq]
    exact continuous_const.div (Complex.continuous_exp.comp hlin) (fun _ => Complex.exp_ne_zero _)

/-- Continuity of the single boundary term. -/
lemma continuous_boundaryTerm_local (P Q : ℕ → ℝ) (J : ℕ) (f : ℕ → ℂ) (N : ℕ) :
    Continuous fun t : ℝ =>
      (if 1 ≤ N ∧ HasTypicalFactors P Q J N then
        f N / (N : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I) else 0) := by
  by_cases hN : 1 ≤ N ∧ HasTypicalFactors P Q J N
  · simp only [hN, if_true]
    have hN0 : (N : ℂ) ≠ 0 := by
      have : 0 < N := by omega
      exact Nat.cast_ne_zero.2 (by omega)
    refine continuous_const.div (Continuous.const_cpow (by fun_prop) (Or.inl hN0)) fun t => ?_
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h => hN0 h.1
  · simp only [hN, if_false]
    exact continuous_const

/-- Pointwise squared-norm bound for the boundary term. -/
lemma boundary_term_sq_le_local (P Q : ℕ → ℝ) (J : ℕ) (f : ℕ → ℂ)
    (hf : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) (N : ℕ) (hN : 1 ≤ N) (t : ℝ) :
    ‖(if 1 ≤ N ∧ HasTypicalFactors P Q J N then
        f N / (N : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I) else 0)‖ ^ 2
      ≤ 1 / (N : ℝ) ^ 2 := by
  by_cases h : 1 ≤ N ∧ HasTypicalFactors P Q J N
  · rw [if_pos h, norm_div, norm_natCast_cpow_line N h.1 t]
    have hden : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
    have hfN : ‖f N‖ ^ 2 ≤ 1 := by
      have h1 : ‖f N‖ ≤ 1 := hf N h.1
      nlinarith [norm_nonneg (f N)]
    rw [div_pow]
    exact div_le_div_of_nonneg_right hfN (le_of_lt hden)
  · rw [if_neg h]
    simp only [norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
    positivity

/-- Integral bound for the single boundary term on `[-T, T]`. -/
lemma boundary_integral_le_local (P Q : ℕ → ℝ) (J : ℕ) (f : ℕ → ℂ)
    (hf : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) (N : ℕ) (hN : 1 ≤ N)
    {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in (-T)..T,
      ‖(if 1 ≤ N ∧ HasTypicalFactors P Q J N then
        f N / (N : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I) else 0)‖ ^ 2
      ≤ 2 * T / (N : ℝ) ^ 2 := by
  have hcont := (continuous_boundaryTerm_local P Q J f N).norm.pow 2
  have hint : IntervalIntegrable
      (fun t : ℝ => ‖(if 1 ≤ N ∧ HasTypicalFactors P Q J N then
        f N / (N : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I) else 0)‖ ^ 2)
      volume (-T) T := hcont.intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono_on (by linarith : -T ≤ T) hint
    intervalIntegrable_const (fun t _ => boundary_term_sq_le_local P Q J f hf N hN t)
  have hconst : (∫ t in (-T)..T, (1 / (N : ℝ) ^ 2)) = 2 * T / (N : ℝ) ^ 2 := by
    rw [intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  rw [← hconst]
  exact hmono


/-- **MRT Theorem A.2 from Proposition A.3.** -/
theorem thm_a2_from_prop_a3 (hA3 : PropA3Statement) : ThmA2Statement := by
  obtain ⟨CA, hCApos, hA3main⟩ := hA3
  obtain ⟨Cp, hCppos, hPmain⟩ := ParsevalBound.parseval_short_interval_bound
  refine ⟨Cp * (12 * CA + 12), mul_pos hCppos (by linarith), ?_⟩
  intro η hη0 hη16
  obtain ⟨XA, hXA10, hA3η⟩ := hA3main η hη0 hη16
  refine ⟨XA, hXA10, ?_⟩
  intro X₀ X h M P Q J f hValid hsqrt2 hX₀X hXmin hh1 hhX hcm hf1 hM0 hdist
  have hX10 : 10 ≤ X := le_trans hXA10 hXmin
  have hXpos : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hhpos : 0 < h := by linarith
  have hP1gt : 10 < P 1 := hValid.P_one_gt
  have hQ1gt : 10 < Q 1 := lt_trans hP1gt (hValid.P_lt_Q 1 le_rfl)
  have hP1pos : 0 < P 1 := by linarith
  have hQ1pos : 0 < Q 1 := by linarith
  have hlogQpos : 0 < Real.log (Q 1) := Real.log_pos (by linarith)
  have hlogXpos : 0 < Real.log X := Real.log_pos (by linarith)
  have hlogXge1 : 1 ≤ Real.log X := by
    have hexp : Real.exp 1 ≤ X := by
      have h := Real.exp_one_lt_d9
      linarith
    exact (Real.le_log_iff_exp_le hXpos).mpr hexp
  let B : ℝ := (Real.log (Q 1)) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η)
      + (Real.log X) ^ (-(1 / 50 : ℝ))
  let B2 : ℝ := (Real.log (Q 1)) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η)
      + (Real.log (2 * X)) ^ (-(1 / 50 : ℝ))
  let Eexp : ℝ := Real.exp (-M)
  let K0 : ℝ := Eexp + (Q 1 / h + 1) * B
  have hterm1_nonneg : 0 ≤ (Real.log (Q 1)) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η) := by
    refine div_nonneg (Real.rpow_nonneg hlogQpos.le _) ?_
    exact (Real.rpow_pos_of_pos hP1pos _).le
  have hB_nonneg : 0 ≤ B := by
    have h2 : 0 ≤ (Real.log X) ^ (-(1 / 50 : ℝ)) := Real.rpow_nonneg hlogXpos.le _
    simp only [B]
    linarith
  have hB2_le_B : B2 ≤ B := by
    have hlog_le : Real.log X ≤ Real.log (2 * X) := Real.log_le_log hXpos (by linarith)
    have hpow_le : (Real.log (2 * X)) ^ (-(1 / 50 : ℝ)) ≤ (Real.log X) ^ (-(1 / 50 : ℝ)) := by
      exact Real.rpow_le_rpow_of_exponent_nonpos hlogXpos hlog_le (by norm_num)
    simp only [B, B2]
    linarith
  have hB2_nonneg : 0 ≤ B2 := by
    have hlog2pos : 0 < Real.log (2 * X) := by
      have := Real.log_le_log hXpos (by linarith : X ≤ 2 * X)
      linarith
    have h2 : 0 ≤ (Real.log (2 * X)) ^ (-(1 / 50 : ℝ)) := Real.rpow_nonneg hlog2pos.le _
    simp only [B2]
    linarith
  have h_invX_le_B : 1 / X ≤ B := by
    have h1 : 1 / X ≤ 1 / Real.log X := by
      apply one_div_le_one_div_of_le hlogXpos
      have hlogle : Real.log X ≤ X := by
        have := Real.log_le_sub_one_of_pos hXpos
        linarith
      linarith
    have h2 : 1 / Real.log X ≤ (Real.log X) ^ (-(1 / 50 : ℝ)) := by
      rw [Real.rpow_neg hlogXpos.le, ← one_div]
      apply one_div_le_one_div_of_le ?_ ?_
      · exact Real.rpow_pos_of_pos hlogXpos _
      · calc (Real.log X) ^ ((1 : ℝ) / 50) ≤ (Real.log X) ^ (1 : ℝ) := by
              exact Real.rpow_le_rpow_of_exponent_le hlogXge1 (by norm_num)
          _ = Real.log X := Real.rpow_one _
    calc 1 / X ≤ 1 / Real.log X := h1
      _ ≤ (Real.log X) ^ (-(1 / 50 : ℝ)) := h2
      _ ≤ B := by
          have hle : (Real.log X) ^ (-(1 / 50 : ℝ)) ≤
              (Real.log (Q 1)) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η)
                + (Real.log X) ^ (-(1 / 50 : ℝ)) := by
            linarith [hterm1_nonneg]
          simpa [B] using hle
  have hK0_nonneg : 0 ≤ K0 := by
    have hQdiv : 0 ≤ Q 1 / h := div_nonneg hQ1pos.le hhpos.le
    have hcoef : 0 ≤ Q 1 / h + 1 := by linarith
    have hmul : 0 ≤ (Q 1 / h + 1) * B := mul_nonneg hcoef hB_nonneg
    have hE : 0 ≤ Eexp := (Real.exp_pos (-M)).le
    simp only [K0]
    linarith
  have hB_le_K0 : B ≤ K0 := by
    have hQdiv : 0 ≤ Q 1 / h := div_nonneg hQ1pos.le hhpos.le
    have hcoef : 1 ≤ Q 1 / h + 1 := by linarith
    have hmul : 1 * B ≤ (Q 1 / h + 1) * B := mul_le_mul_of_nonneg_right hcoef hB_nonneg
    have hE : 0 ≤ Eexp := (Real.exp_pos (-M)).le
    simp only [K0]
    linarith
  let a : ℕ → ℂ := fun n => if 1 ≤ n ∧ HasTypicalFactors P Q J n then f n else 0
  have ha_bound : ∀ n : ℕ, ‖a n‖ ≤ 1 := by
    intro n
    simp only [a]
    split_ifs with hn
    · exact hf1 n hn.1
    · simp
  have hprimeX : ∀ u : ℝ, |u| ≤ X → M ≤ primeDist f u X :=
    fun u hu => hdist u (le_trans hu (by linarith))
  have hprime2X : ∀ u : ℝ, |u| ≤ 2 * X → M ≤ primeDist f u (2 * X) := by
    intro u hu
    exact le_trans (hdist u hu) (primeDist_mono_local hf1 u (by linarith : X ≤ 2 * X))
  have hAX : ∀ T : ℝ, 1 ≤ T →
      (∫ t in (-T)..T, ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2)
        ≤ CA * (Eexp + (T * Q 1 / X + 1) * B) := by
    intro T hT
    have hcall := hA3η X₀ X T M P Q J f hValid
      (le_trans (Real.sqrt_le_sqrt (by linarith : X ≤ 2 * X)) hsqrt2)
      hX₀X hXmin hT hcm hf1 hM0 hprimeX
    have hdiv : T / (X / Q 1) = T * Q 1 / X := by
      field_simp [hXpos.ne', hQ1pos.ne']
    rw [hdiv] at hcall
    simpa [B, Eexp] using hcall
  have hA2X : ∀ T : ℝ, 1 ≤ T →
      (∫ t in (-T)..T, ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) (2 * X)‖ ^ 2)
        ≤ CA * (Eexp + (T * Q 1 / (2 * X) + 1) * B2) := by
    intro T hT
    have hcall := hA3η X₀ (2 * X) T M P Q J f hValid hsqrt2
      (by linarith : X₀ ≤ 2 * X)
      (by linarith : XA ≤ 2 * X)
      hT hcm hf1 hM0 hprime2X
    have hdiv : T / ((2 * X) / Q 1) = T * Q 1 / (2 * X) := by
      field_simp [hXpos.ne', hQ1pos.ne']
    rw [hdiv] at hcall
    simpa [B2, Eexp] using hcall
  let N : ℕ := ⌊2 * X⌋₊
  have hN_ge_X : X ≤ (N : ℝ) := by
    have hlt : 2 * X < (N : ℝ) + 1 := by
      simp only [N]
      exact Nat.lt_floor_add_one (2 * X)
    linarith
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) ≤ (N : ℝ) := by linarith
    exact_mod_cast this
  let Ebd : ℝ → ℂ := fun t =>
    if 1 ≤ N ∧ HasTypicalFactors P Q J N then
      f N / (N : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I) else 0
  have hidentity : ∀ t : ℝ, APoly a X t =
      dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X
      + dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) (2 * X) - Ebd t := by
    intro t
    exact dPoly_typical_eq_local P Q J f X t hX10
  have hpoint : ∀ t : ℝ, ‖APoly a X t‖ ^ 2 ≤
      3 * (‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2
          + ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) (2 * X)‖ ^ 2
          + ‖Ebd t‖ ^ 2) := by
    intro t
    rw [hidentity t]
    set x : ℝ := ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖
    set y : ℝ := ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) (2 * X)‖
    set z : ℝ := ‖Ebd t‖
    have hxy : ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X
          + dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) (2 * X) - Ebd t‖
        ≤ x + y + z := by
      have htri : ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X
            + dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) (2 * X) - Ebd t‖
          ≤ ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X
              + dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) (2 * X)‖ + ‖Ebd t‖ :=
        norm_sub_le _ _
      have htri2 := norm_add_le
        (dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X)
        (dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) (2 * X))
      have hx : ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ = x := rfl
      have hy : ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) (2 * X)‖ = y := rfl
      have hz : ‖Ebd t‖ = z := rfl
      linarith [htri, htri2, hx, hy, hz]
    have hsq : ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X
          + dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) (2 * X) - Ebd t‖ ^ 2
        ≤ (x + y + z) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hxy 2
    have h3 : (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by
      nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]
    exact hsq.trans h3
  have hcontA : Continuous (APoly a X) := continuous_APoly_local a X hX1
  have hcontDX : Continuous fun t : ℝ =>
      ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2 :=
    (continuous_dirPolyTypical_local P Q J f X).norm.pow 2
  have hcontDY : Continuous fun t : ℝ =>
      ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) (2 * X)‖ ^ 2 :=
    (continuous_dirPolyTypical_local P Q J f (2 * X)).norm.pow 2
  have hcontE : Continuous fun t : ℝ => ‖Ebd t‖ ^ 2 :=
    (continuous_boundaryTerm_local P Q J f N).norm.pow 2
  have hIntBound : ∀ T : ℝ, 1 ≤ T →
      (∫ t in (-T)..T, ‖APoly a X t‖ ^ 2) ≤
        3 * (CA * (Eexp + (T * Q 1 / X + 1) * B)
           + CA * (Eexp + (T * Q 1 / (2 * X) + 1) * B2)
           + 2 * T / X ^ 2) := by
    intro T hT
    have hT0 : 0 ≤ T := by linarith
    have hmono : (∫ t in (-T)..T, ‖APoly a X t‖ ^ 2) ≤
        ∫ t in (-T)..T, 3 * (‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2
          + ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) (2 * X)‖ ^ 2
          + ‖Ebd t‖ ^ 2) := by
      refine intervalIntegral.integral_mono_on (by linarith) ?_ ?_ ?_
      · exact (hcontA.norm.pow 2).intervalIntegrable _ _
      · exact (continuous_const.mul ((hcontDX.add hcontDY).add hcontE)).intervalIntegrable _ _
      · intro t _
        exact hpoint t
    have hDXint : IntervalIntegrable
        (fun t : ℝ => ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2)
        volume (-T) T := hcontDX.intervalIntegrable _ _
    have hDYint : IntervalIntegrable
        (fun t : ℝ => ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) (2 * X)‖ ^ 2)
        volume (-T) T := hcontDY.intervalIntegrable _ _
    have hEint : IntervalIntegrable (fun t : ℝ => ‖Ebd t‖ ^ 2) volume (-T) T :=
      hcontE.intervalIntegrable _ _
    have hsumint : (∫ t in (-T)..T, 3 * (‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2
          + ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) (2 * X)‖ ^ 2
          + ‖Ebd t‖ ^ 2)) =
        3 * ((∫ t in (-T)..T, ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2)
          + (∫ t in (-T)..T, ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) (2 * X)‖ ^ 2)
          + (∫ t in (-T)..T, ‖Ebd t‖ ^ 2)) := by
      rw [intervalIntegral.integral_const_mul]
      rw [intervalIntegral.integral_add (hDXint.add hDYint) hEint]
      rw [intervalIntegral.integral_add hDXint hDYint]
    have hDXle := hAX T hT
    have hDYle := hA2X T hT
    have hEle : (∫ t in (-T)..T, ‖Ebd t‖ ^ 2) ≤ 2 * T / (N : ℝ) ^ 2 :=
      boundary_integral_le_local P Q J f hf1 N hN1 hT0
    have hN2pos : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
    have hX2pos : (0 : ℝ) < X ^ 2 := by positivity
    have hNge2 : X ^ 2 ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ hXpos.le hN_ge_X 2
    have hEle' : 2 * T / (N : ℝ) ^ 2 ≤ 2 * T / X ^ 2 := by
      rw [div_le_div_iff₀ hN2pos hX2pos]
      exact mul_le_mul_of_nonneg_left hNge2 (by linarith only [hT])
    calc (∫ t in (-T)..T, ‖APoly a X t‖ ^ 2)
        ≤ ∫ t in (-T)..T, 3 * (‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2
            + ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) (2 * X)‖ ^ 2
            + ‖Ebd t‖ ^ 2) := hmono
      _ = 3 * ((∫ t in (-T)..T, ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2)
            + (∫ t in (-T)..T, ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) (2 * X)‖ ^ 2)
            + (∫ t in (-T)..T, ‖Ebd t‖ ^ 2)) := hsumint
      _ ≤ 3 * (CA * (Eexp + (T * Q 1 / X + 1) * B)
            + CA * (Eexp + (T * Q 1 / (2 * X) + 1) * B2)
            + 2 * T / (N : ℝ) ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 3)
          linarith
      _ ≤ 3 * (CA * (Eexp + (T * Q 1 / X + 1) * B)
            + CA * (Eexp + (T * Q 1 / (2 * X) + 1) * B2)
            + 2 * T / X ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 3)
          linarith
  let M' : ℝ := (12 * CA + 12) * K0
  have hM'_nonneg : 0 ≤ M' := by
    have hc : 0 ≤ 12 * CA + 12 := by linarith
    simp only [M']
    exact mul_nonneg hc hK0_nonneg
  have hFirst : (∫ t in (-(X / h))..(X / h), ‖APoly a X t‖ ^ 2) ≤ M' := by
    have hT1 : 1 ≤ X / h := by
      rw [le_div_iff₀ hhpos]
      linarith
    have hI := hIntBound (X / h) hT1
    have hcoef1 : (X / h) * Q 1 / X = Q 1 / h := by
      field_simp [hXpos.ne', hhpos.ne']
      ring
    have hcoef2 : (X / h) * Q 1 / (2 * X) = Q 1 / (2 * h) := by
      field_simp [hXpos.ne', hhpos.ne']
      ring
    rw [hcoef1, hcoef2] at hI
    have hcoef2le : Q 1 / (2 * h) ≤ Q 1 / h := by
      rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * h) hhpos]
      nlinarith [mul_pos hQ1pos hhpos]
    have hsec_le : CA * (Eexp + (Q 1 / (2 * h) + 1) * B2) ≤ CA * K0 := by
      apply mul_le_mul_of_nonneg_left _ hCApos.le
      have hcoefnonneg : 0 ≤ Q 1 / (2 * h) + 1 := by
        have : 0 ≤ Q 1 / (2 * h) := div_nonneg hQ1pos.le (by positivity)
        linarith
      have hmulB : (Q 1 / (2 * h) + 1) * B2 ≤ (Q 1 / (2 * h) + 1) * B :=
        mul_le_mul_of_nonneg_left hB2_le_B hcoefnonneg
      have hmulB2 : (Q 1 / (2 * h) + 1) * B ≤ (Q 1 / h + 1) * B := by
        apply mul_le_mul_of_nonneg_right _ hB_nonneg
        linarith
      have h1 := add_le_add_left (hmulB.trans hmulB2) Eexp
      simpa [K0] using h1
    have hbd_eq : 2 * (X / h) / X ^ 2 = 2 * (1 / (h * X)) := by
      field_simp [hXpos.ne', hhpos.ne']
      ring
    have hbd_le : 2 * (X / h) / X ^ 2 ≤ 2 * K0 := by
      rw [hbd_eq]
      have h1 : 1 / (h * X) ≤ 1 / X := by
        apply one_div_le_one_div_of_le hXpos
        nlinarith [hXpos, hh1]
      have h2 : 1 / (h * X) ≤ K0 := le_trans (le_trans h1 h_invX_le_B) hB_le_K0
      nlinarith
    have hfirst_eq : CA * (Eexp + (Q 1 / h + 1) * B) = CA * K0 := by simp [K0]
    have hcore : CA * (Eexp + (Q 1 / h + 1) * B)
        + CA * (Eexp + (Q 1 / (2 * h) + 1) * B2)
        + 2 * (X / h) / X ^ 2 ≤ CA * K0 + CA * K0 + 2 * K0 := by
      rw [hfirst_eq]
      have h2 := add_le_add_left hsec_le (CA * K0)
      linarith
    calc (∫ t in (-(X / h))..(X / h), ‖APoly a X t‖ ^ 2)
        ≤ 3 * (CA * (Eexp + (Q 1 / h + 1) * B)
            + CA * (Eexp + (Q 1 / (2 * h) + 1) * B2)
            + 2 * (X / h) / X ^ 2) := hI
      _ ≤ 3 * (CA * K0 + CA * K0 + 2 * K0) := by
          apply mul_le_mul_of_nonneg_left hcore (by norm_num : (0 : ℝ) ≤ 3)
      _ = (6 * CA + 6) * K0 := by ring
      _ ≤ (12 * CA + 12) * K0 := by
          have hcoef : 6 * CA + 6 ≤ 12 * CA + 12 := by linarith
          exact mul_le_mul_of_nonneg_right hcoef hK0_nonneg
      _ = M' := by simp [M']
  have hSecond : ∀ T : ℝ, X / h ≤ T →
      (X / (h * T)) * (∫ t in (-2 * T)..(2 * T), ‖APoly a X t‖ ^ 2) ≤ M' := by
    intro T hTge
    have hT1 : 1 ≤ X / h := by
      rw [le_div_iff₀ hhpos]
      linarith
    have hTpos : 0 < T := by linarith
    have hU1 : 1 ≤ 2 * T := by linarith
    have hI := hIntBound (2 * T) hU1
    have hneg : -(2 * T) = -2 * T := by ring
    rw [hneg] at hI
    set r : ℝ := X / (h * T) with hrdef
    have hXT : X ≤ T * h := by
      have := (div_le_iff₀ hhpos).mp hTge
      linarith
    have hr_nonneg : 0 ≤ r := by
      have hden : 0 < h * T := by positivity
      exact div_nonneg hXpos.le hden.le
    have hr_le_one : r ≤ 1 := by
      rw [hrdef]
      rw [div_le_one (by positivity : (0 : ℝ) < h * T)]
      linarith
    have hcoef1_eq : r * (2 * T * Q 1 / X) = 2 * Q 1 / h := by
      rw [hrdef]
      field_simp [hXpos.ne', hhpos.ne', hTpos.ne']
      ring
    have hA1 : r * (Eexp + (2 * T * Q 1 / X + 1) * B) ≤ 2 * K0 := by
      have hcoef1 : r * (2 * T * Q 1 / X + 1) ≤ 2 * Q 1 / h + 1 := by
        rw [mul_add, hcoef1_eq]
        have hr1 : r * 1 ≤ 1 := by simpa using hr_le_one
        linarith
      have hE_le : r * Eexp ≤ Eexp := by
        have hE : 0 ≤ Eexp := (Real.exp_pos (-M)).le
        calc r * Eexp ≤ 1 * Eexp := mul_le_mul_of_nonneg_right hr_le_one hE
          _ = Eexp := one_mul _
      have hBterm : r * ((2 * T * Q 1 / X + 1) * B) ≤ (2 * Q 1 / h + 1) * B := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hcoef1 hB_nonneg
      have hcoef2nonneg : 0 ≤ 2 * Q 1 / h + 1 := by
        have : 0 ≤ 2 * Q 1 / h := div_nonneg (by positivity) hhpos.le
        linarith
      have hmid : Eexp + (2 * Q 1 / h + 1) * B ≤ 2 * K0 := by
        have hQdiv : 0 ≤ Q 1 / h := div_nonneg hQ1pos.le hhpos.le
        have hcoefle : 2 * Q 1 / h + 1 ≤ 2 * (Q 1 / h + 1) := by
          have hsame : 2 * Q 1 / h = 2 * (Q 1 / h) := by ring
          rw [hsame]
          linarith
        have hmulB : (2 * Q 1 / h + 1) * B ≤ 2 * (Q 1 / h + 1) * B := by
          have := mul_le_mul_of_nonneg_right hcoefle hB_nonneg
          simpa [mul_assoc] using this
        have hE2 : Eexp ≤ 2 * Eexp := by nlinarith [Real.exp_pos (-M)]
        have hK : 2 * K0 = 2 * Eexp + 2 * (Q 1 / h + 1) * B := by
          simp only [K0]; ring
        rw [hK]
        linarith [hmulB, hE2]
      rw [mul_add]
      linarith [hE_le, hBterm, hmid]
    have hA2 : r * (Eexp + (2 * T * Q 1 / (2 * X) + 1) * B2) ≤ K0 := by
      have hcoef_eq : 2 * T * Q 1 / (2 * X) = T * Q 1 / X := by
        field_simp [hXpos.ne']
        ring
      rw [hcoef_eq]
      have hcoef2 : r * (T * Q 1 / X + 1) ≤ Q 1 / h + 1 := by
        have hceq : r * (T * Q 1 / X) = Q 1 / h := by
          rw [hrdef]
          field_simp [hXpos.ne', hhpos.ne', hTpos.ne']
          ring
        rw [mul_add, hceq]
        have hr1 : r * 1 ≤ 1 := by simpa using hr_le_one
        have hQdiv : 0 ≤ Q 1 / h := div_nonneg hQ1pos.le hhpos.le
        linarith
      have hE_le : r * Eexp ≤ Eexp := by
        have hE : 0 ≤ Eexp := (Real.exp_pos (-M)).le
        calc r * Eexp ≤ 1 * Eexp := mul_le_mul_of_nonneg_right hr_le_one hE
          _ = Eexp := one_mul _
      have hcoefnonneg : 0 ≤ Q 1 / h + 1 := by
        have : 0 ≤ Q 1 / h := div_nonneg hQ1pos.le hhpos.le
        linarith
      have hBterm : r * ((T * Q 1 / X + 1) * B2) ≤ (Q 1 / h + 1) * B := by
        rw [← mul_assoc]
        have hstep1 : r * (T * Q 1 / X + 1) * B2 ≤ (Q 1 / h + 1) * B2 :=
          mul_le_mul_of_nonneg_right hcoef2 hB2_nonneg
        have hstep2 : (Q 1 / h + 1) * B2 ≤ (Q 1 / h + 1) * B :=
          mul_le_mul_of_nonneg_left hB2_le_B hcoefnonneg
        exact hstep1.trans hstep2
      rw [mul_add]
      have hmid : Eexp + (Q 1 / h + 1) * B = K0 := by simp [K0]
      linarith [hE_le, hBterm, hmid]
    have hbd_eq : r * (2 * (2 * T) / X ^ 2) = 4 / (h * X) := by
      rw [hrdef]
      field_simp [hXpos.ne', hhpos.ne', hTpos.ne']
      ring
    have hA3 : r * (2 * (2 * T) / X ^ 2) ≤ 4 * K0 := by
      rw [hbd_eq]
      have h1 : 1 / (h * X) ≤ 1 / X := by
        apply one_div_le_one_div_of_le hXpos
        nlinarith [hXpos, hh1]
      have h2 : 1 / (h * X) ≤ K0 := le_trans (le_trans h1 h_invX_le_B) hB_le_K0
      have h4 : (4 : ℝ) / (h * X) = 4 * (1 / (h * X)) := by ring
      rw [h4]
      exact mul_le_mul_of_nonneg_left h2 (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left hI hr_nonneg
    have hrearr : r * (3 * (CA * (Eexp + (2 * T * Q 1 / X + 1) * B)
          + CA * (Eexp + (2 * T * Q 1 / (2 * X) + 1) * B2)
          + 2 * (2 * T) / X ^ 2))
        = 3 * (CA * (r * (Eexp + (2 * T * Q 1 / X + 1) * B))
          + CA * (r * (Eexp + (2 * T * Q 1 / (2 * X) + 1) * B2))
          + r * (2 * (2 * T) / X ^ 2)) := by ring
    have hstep : r * (3 * (CA * (Eexp + (2 * T * Q 1 / X + 1) * B)
          + CA * (Eexp + (2 * T * Q 1 / (2 * X) + 1) * B2)
          + 2 * (2 * T) / X ^ 2))
        ≤ 3 * (CA * (2 * K0) + CA * K0 + 4 * K0) := by
      rw [hrearr]
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 3)
      have h1 : CA * (r * (Eexp + (2 * T * Q 1 / X + 1) * B)) ≤ CA * (2 * K0) :=
        mul_le_mul_of_nonneg_left hA1 hCApos.le
      have h2 : CA * (r * (Eexp + (2 * T * Q 1 / (2 * X) + 1) * B2)) ≤ CA * K0 :=
        mul_le_mul_of_nonneg_left hA2 hCApos.le
      linarith [h1, h2, hA3]
    have hfinal := le_trans hmul hstep
    have hscale : 3 * (CA * (2 * K0) + CA * K0 + 4 * K0) ≤ M' := by
      have hval : 3 * (CA * (2 * K0) + CA * K0 + 4 * K0) = (9 * CA + 12) * K0 := by ring
      rw [hval]
      have hcoef : 9 * CA + 12 ≤ 12 * CA + 12 := by linarith
      have hmm := mul_le_mul_of_nonneg_right hcoef hK0_nonneg
      exact hmm
    exact le_trans hfinal hscale
  have hP := hPmain X h a M' hX10 hh1 hhX ha_bound hM'_nonneg hFirst hSecond
  have hP' : (1 / X) * (∫ x in X..(2 * X),
      ‖ParsevalAux.shortAvg
        (fun n => if 1 ≤ n ∧ HasTypicalFactors P Q J n then f n else 0) h x‖ ^ 2) ≤ Cp * M' := by
    simpa [a] using hP
  refine hP'.trans (le_of_eq ?_)
  simp only [M', K0, B, Eexp]
  ring

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MajorArc.ThmA2
