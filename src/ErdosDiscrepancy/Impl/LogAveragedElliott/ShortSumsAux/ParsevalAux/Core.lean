import Mathlib
import SelbergSieve.Impl.GreenTao.ChenCount.SiftedLower.BFI.BombieriVinogradov.SiegelWalfisz.Perron.Kernel
import SelbergSieve.Impl.GreenTao.ChenCount.SiftedLower.BFI.BombieriVinogradov.SiegelWalfisz.Perron.KernelAtOne

noncomputable section
open scoped BigOperators Classical
open MeasureTheory

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.ParsevalAux

/-- The Dirichlet polynomial `∑_{X ≤ n ≤ 4X} a n / n^s` (MR Lemma 14 `A(s)`). -/
def dPoly (a : ℕ → ℂ) (X : ℝ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc ⌊X⌋₊ ⌊4 * X⌋₊, a n / (n : ℂ) ^ s

/-- `A(1+it)` in MR Lemma 14 / MRT Appendix A. -/
def APoly (a : ℕ → ℂ) (X t : ℝ) : ℂ :=
  dPoly a X (1 + (t : ℂ) * Complex.I)

/-- The short sum `∑_{x < n ≤ x+h} a n`. -/
def shortSum (a : ℕ → ℂ) (h x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, a n

/-- `(1/h) ∑_{x < n ≤ x+h} a n`. -/
def shortAvg (a : ℕ → ℂ) (h x : ℝ) : ℂ := (h : ℂ)⁻¹ * shortSum a h x

/-- Weight `w(t) = min (h/X) (1/(1+|t|))`. -/
def pweight (X h t : ℝ) : ℝ := min (h / X) (1 / (1 + |t|))

/-- The Parseval bound statement (MR Lemma 14 / MRT Appendix A). -/
def ParsevalBoundStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (X h : ℝ) (a : ℕ → ℂ) (M : ℝ),
      10 ≤ X → 1 ≤ h → h ≤ X → (∀ n, ‖a n‖ ≤ 1) → 0 ≤ M →
      (∫ t in (-(X / h))..(X / h), ‖APoly a X t‖ ^ 2) ≤ M →
      (∀ T : ℝ, X / h ≤ T →
        (X / (h * T)) * (∫ t in (-2 * T)..(2 * T), ‖APoly a X t‖ ^ 2) ≤ M) →
      (1 / X) * (∫ x in X..(2 * X), ‖shortAvg a h x‖ ^ 2) ≤ C * M

/-- `J_T(y) = (1/(2π)) ∫_{-T}^T y^{1+it}/(1+it) dt`. -/
def perronJ (T y : ℝ) : ℂ :=
  (1 / (2 * (Real.pi : ℂ))) *
    ∫ t in (-T)..T,
      (y : ℂ) ^ (1 + (t : ℂ) * Complex.I) / (1 + (t : ℂ) * Complex.I)

/-- The combined truncated Perron kernel bound. -/
def PerronJBoundStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (T y : ℝ), 1 ≤ T → 0 < y →
    ‖perronJ T y - (if 1 < y then (1 : ℂ) else 0)‖ ≤
      C * y * (1 + min (1 : ℝ) (1 / (T * |Real.log y|)))

theorem perronJ_bound : PerronJBoundStatement := by
  obtain ⟨C₀, hC₀, hbound⟩ := Selberg.perron_kernel_bound
  refine ⟨C₀ + 2, by linarith, ?_⟩
  intro T y hT hy
  have hTpos : 0 < T := by linarith
  rcases eq_or_ne y 1 with rfl | hy1
  · -- `y = 1`: use the special value `perron_kernel_at_one` at `c = 1`.
    have hat := Selberg.perron_kernel_at_one 1 T one_pos hTpos
    have hperron : perronJ T 1 = (1 / (2 * (Real.pi : ℂ))) *
        (∫ t in (-T)..T, (1 / ((1 : ℂ) + (t : ℂ) * Complex.I))) := by
      simp [perronJ]
    have hat' : ‖(1 / (2 * (Real.pi : ℂ))) *
        (∫ t in (-T)..T, (1 / ((1 : ℂ) + (t : ℂ) * Complex.I))) - (1 / 2 : ℂ)‖
          ≤ 1 / T := by
      simpa using hat
    have hmain : ‖perronJ T 1‖ ≤ 3 / 2 := by
      rw [hperron]
      have htri : ‖(1 / (2 * (Real.pi : ℂ))) *
            (∫ t in (-T)..T, (1 / ((1 : ℂ) + (t : ℂ) * Complex.I)))‖ ≤
          ‖(1 / (2 * (Real.pi : ℂ))) *
            (∫ t in (-T)..T, (1 / ((1 : ℂ) + (t : ℂ) * Complex.I))) - (1 / 2 : ℂ)‖
            + ‖(1 / 2 : ℂ)‖ := by
        have h := norm_add_le
          ((1 / (2 * (Real.pi : ℂ))) *
              (∫ t in (-T)..T, (1 / ((1 : ℂ) + (t : ℂ) * Complex.I))) - (1 / 2 : ℂ))
          (1 / 2 : ℂ)
        have heq : ((1 / (2 * (Real.pi : ℂ))) *
              (∫ t in (-T)..T, (1 / ((1 : ℂ) + (t : ℂ) * Complex.I))) - (1 / 2 : ℂ)) +
              (1 / 2 : ℂ) =
            (1 / (2 * (Real.pi : ℂ))) *
              (∫ t in (-T)..T, (1 / ((1 : ℂ) + (t : ℂ) * Complex.I))) := by ring
        rwa [heq] at h
      have hnorm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      have hT1 : 1 / T ≤ 1 := by
        rw [div_le_one hTpos]
        linarith
      calc ‖(1 / (2 * (Real.pi : ℂ))) *
            (∫ t in (-T)..T, (1 / ((1 : ℂ) + (t : ℂ) * Complex.I)))‖
          ≤ ‖(1 / (2 * (Real.pi : ℂ))) *
            (∫ t in (-T)..T, (1 / ((1 : ℂ) + (t : ℂ) * Complex.I))) - (1 / 2 : ℂ)‖
            + ‖(1 / 2 : ℂ)‖ := htri
        _ ≤ 1 / T + 1 / 2 := by linarith
        _ ≤ 3 / 2 := by linarith
    have hgoal : (C₀ + 2) * 1 * (1 + min (1 : ℝ) (1 / (T * |Real.log 1|))) = C₀ + 2 := by
      simp
    rw [hgoal]
    have hif : (if (1 : ℝ) < 1 then (1 : ℂ) else 0) = 0 := by norm_num
    rw [hif, sub_zero]
    linarith
  · -- `y ≠ 1`: apply `perron_kernel_bound` with `c = 1`.
    have h := hbound y 1 T hy hy1 one_pos hTpos
    have h' : ‖perronJ T y - (if 1 < y then (1 : ℂ) else 0)‖ ≤
        C₀ * y * min 1 (1 / (T * |Real.log y|)) := by
      simpa [perronJ, Real.rpow_one] using h
    have hm0 : 0 ≤ min (1 : ℝ) (1 / (T * |Real.log y|)) := by
      have hL : 0 < |Real.log y| := abs_pos.2 (Real.log_ne_zero_of_pos_of_ne_one hy hy1)
      have : 0 ≤ 1 / (T * |Real.log y|) := by positivity
      exact le_min zero_le_one this
    have hmono : C₀ * y * min 1 (1 / (T * |Real.log y|)) ≤
        (C₀ + 2) * y * (1 + min 1 (1 / (T * |Real.log y|))) := by
      have hm1 : min (1 : ℝ) (1 / (T * |Real.log y|)) ≤
          1 + min (1 : ℝ) (1 / (T * |Real.log y|)) := by linarith
      have h1 : C₀ * y * min 1 (1 / (T * |Real.log y|)) ≤
          C₀ * y * (1 + min 1 (1 / (T * |Real.log y|))) :=
        mul_le_mul_of_nonneg_left hm1 (mul_nonneg hC₀ hy.le)
      have h2 : C₀ * y ≤ (C₀ + 2) * y := by nlinarith
      have h3 : (C₀ * y) * (1 + min 1 (1 / (T * |Real.log y|))) ≤
          ((C₀ + 2) * y) * (1 + min 1 (1 / (T * |Real.log y|))) :=
        mul_le_mul_of_nonneg_right h2 (by linarith)
      exact h1.trans h3
    exact h'.trans hmono

/-- The truncated Perron integral for the averaged short sum. -/
def perronIntegral (a : ℕ → ℂ) (X h T x : ℝ) : ℂ :=
  (1 / (2 * (Real.pi : ℂ))) *
    ∫ t in (-T)..T,
      APoly a X t *
        ((((x + h : ℝ) : ℂ) ^ (1 + (t : ℂ) * Complex.I) -
          (x : ℂ) ^ (1 + (t : ℂ) * Complex.I)) /
        ((h : ℂ) * (1 + (t : ℂ) * Complex.I)))

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.ParsevalAux
