import Mathlib
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.ParsevalAux.Core

/-!
# The weighted tail bound in the Parseval argument

`(X²/h²) ∫_{-T}^{T} |A(1+it)|² w(t)² dt ≪ M` with `w(t) = min (h/X) (1/(1+|t|))`, under the two
mean-value hypotheses of MR Lemma 14 (MRT, Appendix A).
-/

noncomputable section
open scoped BigOperators Classical
open MeasureTheory

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.ParsevalAux

/-- The weighted tail bound: the weighted mean square of `A(1+it)` over any range `[-T, T]` is
controlled by the two mean-value hypotheses of the Parseval bound. -/
def WeightedTailStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (X h : ℝ) (a : ℕ → ℂ) (M : ℝ),
      10 ≤ X → 1 ≤ h → h ≤ X → (∀ n, ‖a n‖ ≤ 1) → 0 ≤ M →
      (∫ t in (-(X / h))..(X / h), ‖APoly a X t‖ ^ 2) ≤ M →
      (∀ T : ℝ, X / h ≤ T →
        (X / (h * T)) * (∫ t in (-2 * T)..(2 * T), ‖APoly a X t‖ ^ 2) ≤ M) →
      ∀ T : ℝ, 0 ≤ T →
        (X ^ 2 / h ^ 2) * (∫ t in (-T)..T, ‖APoly a X t‖ ^ 2 * pweight X h t ^ 2) ≤ C * M

private lemma APoly_continuous (a : ℕ → ℂ) (X : ℝ) : Continuous (APoly a X) := by
  have h : Continuous fun t : ℝ => ∑ n ∈ Finset.Icc ⌊X⌋₊ ⌊4 * X⌋₊,
      a n / (n : ℂ) ^ (1 + (t : ℂ) * Complex.I) := by
    refine continuous_finset_sum _ fun n _ => ?_
    have hne : ∀ t : ℝ, 1 + (t : ℂ) * Complex.I ≠ 0 := by
      intro t ht
      have := congrArg Complex.re ht
      simp at this
    rcases eq_or_ne n 0 with rfl | hn
    · have : (fun t : ℝ => a 0 / ((0 : ℕ) : ℂ) ^ (1 + (t : ℂ) * Complex.I)) = fun _ => 0 := by
        funext t
        rw [Nat.cast_zero, Complex.zero_cpow (hne t), div_zero]
      rw [this]
      exact continuous_const
    · have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
      refine continuous_const.div ?_ fun t => ?_
      · exact Continuous.const_cpow (by fun_prop) (Or.inl hn')
      · exact (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (hne t)).2 hn'
  exact h

private lemma pweight_continuous (X h : ℝ) : Continuous (pweight X h) := by
  unfold pweight
  refine continuous_const.min (continuous_const.div (by fun_prop) fun t => ?_)
  have := abs_nonneg t
  positivity

private lemma pweight_nonneg {X h : ℝ} (hX : 0 ≤ X) (hh : 0 ≤ h) (t : ℝ) : 0 ≤ pweight X h t := by
  unfold pweight
  exact le_min (div_nonneg hh hX) (by positivity)

theorem weighted_tail_bound : WeightedTailStatement := by
  refine ⟨3, by norm_num, fun X h a M hX hh hhX _ hM h1 h2 T hT => ?_⟩
  have hX0 : 0 < X := by linarith
  have hh0 : 0 < h := by linarith
  set T0 : ℝ := X / h with hT0
  have hT0pos : 0 < T0 := div_pos hX0 hh0
  set f : ℝ → ℝ := fun t => ‖APoly a X t‖ ^ 2 with hf
  set g : ℝ → ℝ := fun t => ‖APoly a X t‖ ^ 2 * pweight X h t ^ 2 with hg
  have hfc : Continuous f := (APoly_continuous a X).norm.pow 2
  have hgc : Continuous g := hfc.mul ((pweight_continuous X h).pow 2)
  have hfi : ∀ u v : ℝ, IntervalIntegrable f volume u v := fun u v => hfc.intervalIntegrable u v
  have hgi : ∀ u v : ℝ, IntervalIntegrable g volume u v := fun u v => hgc.intervalIntegrable u v
  have hf0 : ∀ t, 0 ≤ f t := fun t => sq_nonneg _
  have hg0 : ∀ t, 0 ≤ g t := fun t => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  -- the central range
  have hcentral : (∫ t in (-T0)..T0, g t) ≤ (h / X) ^ 2 * M := by
    have hle : (∫ t in (-T0)..T0, g t) ≤ ∫ t in (-T0)..T0, (h / X) ^ 2 * f t := by
      refine intervalIntegral.integral_mono_on (by linarith) (hgi _ _)
        ((hfi _ _).const_mul _) fun t _ => ?_
      show f t * pweight X h t ^ 2 ≤ (h / X) ^ 2 * f t
      rw [mul_comm ((h / X) ^ 2)]
      refine mul_le_mul_of_nonneg_left ?_ (hf0 t)
      exact pow_le_pow_left₀ (pweight_nonneg hX0.le hh0.le t) (min_le_left _ _) 2
    rw [intervalIntegral.integral_const_mul] at hle
    exact le_trans hle (mul_le_mul_of_nonneg_left h1 (sq_nonneg _))
  -- one dyadic shell
  have hshell : ∀ S : ℝ, T0 ≤ S →
      (∫ t in (-(2 * S))..(-S), g t) + (∫ t in S..(2 * S), g t) ≤ M * h / (X * S) := by
    intro S hS
    have hS0 : 0 < S := lt_of_lt_of_le hT0pos hS
    have hpt : ∀ t : ℝ, S ≤ |t| → g t ≤ (1 / S ^ 2) * f t := by
      intro t ht
      show f t * pweight X h t ^ 2 ≤ (1 / S ^ 2) * f t
      rw [mul_comm (1 / S ^ 2)]
      refine mul_le_mul_of_nonneg_left ?_ (hf0 t)
      have h3 : pweight X h t ≤ 1 / S := by
        refine le_trans (min_le_right _ _) (one_div_le_one_div_of_le hS0 (by linarith))
      have h4 := pow_le_pow_left₀ (pweight_nonneg hX0.le hh0.le t) h3 2
      rwa [div_pow, one_pow] at h4
    have hL : (∫ t in (-(2 * S))..(-S), g t) ≤ (1 / S ^ 2) * ∫ t in (-(2 * S))..(-S), f t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by linarith) (hgi _ _) ((hfi _ _).const_mul _)
        fun t ht => hpt t ?_
      rw [abs_of_nonpos (by linarith [ht.2])]
      linarith [ht.2]
    have hR : (∫ t in S..(2 * S), g t) ≤ (1 / S ^ 2) * ∫ t in S..(2 * S), f t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by linarith) (hgi _ _) ((hfi _ _).const_mul _)
        fun t ht => hpt t ?_
      exact le_trans ht.1 (le_abs_self t)
    have hmid : 0 ≤ ∫ t in (-S)..S, f t :=
      intervalIntegral.integral_nonneg (by linarith) fun t _ => hf0 t
    have hsum : (∫ t in (-(2 * S))..(-S), f t) + (∫ t in S..(2 * S), f t) ≤
        ∫ t in (-2 * S)..(2 * S), f t := by
      have e1 := intervalIntegral.integral_add_adjacent_intervals (hfi (-2 * S) (-S)) (hfi (-S) S)
      have e2 := intervalIntegral.integral_add_adjacent_intervals (hfi (-2 * S) S) (hfi S (2 * S))
      have e3 : (-(2 * S)) = -2 * S := by ring
      rw [e3]
      linarith
    have h5 := h2 S hS
    have h6 : (∫ t in (-2 * S)..(2 * S), f t) ≤ M * (h * S) / X := by
      have h7 : 0 < X / (h * S) := div_pos hX0 (mul_pos hh0 hS0)
      have h8 : (∫ t in (-2 * S)..(2 * S), f t) ≤ M / (X / (h * S)) := by
        rw [le_div_iff₀ h7, mul_comm]
        exact h5
      rwa [div_div_eq_mul_div] at h8
    calc (∫ t in (-(2 * S))..(-S), g t) + (∫ t in S..(2 * S), g t)
        ≤ (1 / S ^ 2) * ((∫ t in (-(2 * S))..(-S), f t) + (∫ t in S..(2 * S), f t)) := by
          rw [mul_add]
          exact add_le_add hL hR
      _ ≤ (1 / S ^ 2) * (M * (h * S) / X) :=
          mul_le_mul_of_nonneg_left (le_trans hsum h6) (by positivity)
      _ = M * h / (X * S) := by
          field_simp
          ring
  -- induction over dyadic scales
  have hind : ∀ N : ℕ, (∫ t in (-(2 ^ N * T0))..(2 ^ N * T0), g t) ≤
      (h / X) ^ 2 * M * (3 - 2 / 2 ^ N) := by
    intro N
    induction N with
    | zero =>
      have e : (3 : ℝ) - 2 / 2 ^ 0 = 1 := by norm_num
      rw [e, mul_one, pow_zero, one_mul]
      exact hcentral
    | succ N ih =>
      set S : ℝ := 2 ^ N * T0 with hS
      have hSge : T0 ≤ S := le_mul_of_one_le_left hT0pos.le (one_le_pow₀ (by norm_num))
      have e2 : (2 : ℝ) ^ (N + 1) * T0 = 2 * S := by rw [hS, pow_succ]; ring
      rw [e2]
      have e3 := intervalIntegral.integral_add_adjacent_intervals (hgi (-(2 * S)) (-S))
        (hgi (-S) S)
      have e4 := intervalIntegral.integral_add_adjacent_intervals (hgi (-(2 * S)) S)
        (hgi S (2 * S))
      have h3 := hshell S hSge
      have e5 : M * h / (X * S) = (h / X) ^ 2 * M * (1 / 2 ^ N) := by
        rw [hS, hT0]
        field_simp
        ring
      have e6 : (h / X) ^ 2 * M * (3 - 2 / 2 ^ (N + 1)) =
          (h / X) ^ 2 * M * (3 - 2 / 2 ^ N) + (h / X) ^ 2 * M * (1 / 2 ^ N) := by
        rw [pow_succ]
        ring
      rw [e6]
      linarith
  -- conclusion
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (T / T0) (show (1 : ℝ) < 2 by norm_num)
  have hTN : T ≤ 2 ^ N * T0 := by
    rw [div_lt_iff₀ hT0pos] at hN
    exact hN.le
  have hmono : (∫ t in (-T)..T, g t) ≤ ∫ t in (-(2 ^ N * T0))..(2 ^ N * T0), g t :=
    intervalIntegral.integral_mono_interval (by linarith) (by linarith) hTN
      (Filter.Eventually.of_forall hg0) (hgi _ _)
  have hfinal : (∫ t in (-T)..T, g t) ≤ (h / X) ^ 2 * M * 3 := by
    refine le_trans hmono (le_trans (hind N) (mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (sq_nonneg _) hM)))
    have : (0 : ℝ) ≤ 2 / 2 ^ N := by positivity
    linarith
  calc X ^ 2 / h ^ 2 * (∫ t in (-T)..T, g t)
      ≤ X ^ 2 / h ^ 2 * ((h / X) ^ 2 * M * 3) :=
        mul_le_mul_of_nonneg_left hfinal (by positivity)
    _ = 3 * M := by
        field_simp
        ring

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.ParsevalAux
