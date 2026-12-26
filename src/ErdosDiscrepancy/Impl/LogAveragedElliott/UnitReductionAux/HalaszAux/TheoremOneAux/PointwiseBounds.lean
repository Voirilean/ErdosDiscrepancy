import Mathlib
import ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.Preliminaries
import ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux.DerivativeMeanSquare

/-!
# Granville–Soundararajan §4: pointwise bounds for the truncated Euler product

Estimates (4.1) and (4.2) of A. Granville and K. Soundararajan, *Decay of mean-values of
multiplicative functions*, for `F(s) = ∏_{p ≤ x} (1 + ∑_{k ≥ 1} f(p^k) p^{-ks})` with
`0 ≤ f ≤ 1`, together with the Mertens bound `‖F(1)‖ ≪ log x`.
-/

noncomputable section

open scoped Classical BigOperators
open Set

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux

open DerivativeMeanSquare

/-- Pointwise bounds for the truncated Euler product: `‖F(1+α)‖ ≤ 1 + 1/α`, the bound
`‖F(1+α)‖ ≤ ‖F(1)‖ + C (α/T) log x` of (4.2), and `‖F(1)‖ ≤ C log x`. -/
def GSPointwiseBoundsStatement : Prop :=
  (∀ f : ℕ → ℝ, IsMultiplicativeReal f → (∀ n : ℕ, 1 ≤ n → 0 ≤ f n ∧ f n ≤ 1) →
    ∀ x α : ℝ, 3 ≤ x → 0 < α →
      ‖halaszEulerProduct (fun n => (f n : ℂ)) x ((1 + α : ℝ) : ℂ)‖ ≤ 1 + 1 / α) ∧
  (∃ C : ℝ, 0 < C ∧ ∀ f : ℕ → ℝ, IsMultiplicativeReal f →
    (∀ n : ℕ, 1 ≤ n → 0 ≤ f n ∧ f n ≤ 1) →
    ∀ x T α : ℝ, 3 ≤ x → 1 ≤ T → 0 ≤ α → α ≤ 1 →
      ‖halaszEulerProduct (fun n => (f n : ℂ)) x ((1 + α : ℝ) : ℂ)‖
        ≤ ‖halaszEulerProduct (fun n => (f n : ℂ)) x 1‖ + C * (α / T) * Real.log x) ∧
  (∃ C : ℝ, 0 < C ∧ ∀ f : ℕ → ℝ, IsMultiplicativeReal f →
    (∀ n : ℕ, 1 ≤ n → 0 ≤ f n ∧ f n ≤ 1) →
    ∀ x : ℝ, 3 ≤ x →
      ‖halaszEulerProduct (fun n => (f n : ℂ)) x 1‖ ≤ C * Real.log x)

private theorem norm_coe_le_one {f : ℕ → ℝ} (hf : ∀ n : ℕ, 1 ≤ n → 0 ≤ f n ∧ f n ≤ 1) :
    ∀ n : ℕ, 1 ≤ n → ‖(f n : ℂ)‖ ≤ 1 := by
  intro n hn
  rw [Complex.norm_real, Real.norm_of_nonneg (hf n hn).1]
  exact (hf n hn).2

/-- `‖F(1+α)‖ ≤ 1 + 1/α`. -/
theorem gs_norm_eulerProduct_le {f : ℕ → ℝ} (hf : ∀ n : ℕ, 1 ≤ n → 0 ≤ f n ∧ f n ≤ 1)
    (x : ℝ) {α : ℝ} (hα : 0 < α) :
    ‖halaszEulerProduct (fun n => (f n : ℂ)) x ((1 + α : ℝ) : ℂ)‖ ≤ 1 + 1 / α := by
  rw [halaszEulerProduct_eq_dirichletSeries (norm_coe_le_one hf) x
    (s := ((1 + α : ℝ) : ℂ)) (by rw [Complex.ofReal_re]; linarith)]
  unfold halaszDirichletSeries halaszGenDS
  have hsum : Summable (fun n : ℕ => (n : ℝ) ^ (-(1 + α))) :=
    Real.summable_nat_rpow.2 (by linarith)
  have hterm : ∀ n : ℕ,
      ‖halaszTruncatedFunction (fun k => (f k : ℂ)) x n * halaszNPow n ((1 + α : ℝ) : ℂ)‖
        ≤ (n : ℝ) ^ (-(1 + α)) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [halaszNPow_zero, mul_zero, norm_zero]
      exact Real.rpow_nonneg (Nat.cast_nonneg _) _
    · have hnpow : ‖halaszNPow n ((1 + α : ℝ) : ℂ)‖ = (n : ℝ) ^ (-(1 + α)) := by
        rw [halaszNPow_eq_cpow hn.ne', Complex.norm_eq_abs, ← Complex.ofReal_natCast,
          Complex.abs_cpow_eq_rpow_re_of_pos (Nat.cast_pos.2 hn), Complex.neg_re,
          Complex.ofReal_re]
      rw [norm_mul, hnpow]
      exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (halaszTruncatedFunction_norm_le x (norm_coe_le_one hf) n hn)
  have hs : Summable (fun n : ℕ =>
      ‖halaszTruncatedFunction (fun k => (f k : ℂ)) x n * halaszNPow n ((1 + α : ℝ) : ℂ)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hsum
  exact ((norm_tsum_le_tsum_norm hs).trans (tsum_le_tsum hterm hs hsum)).trans
    (tsum_rpow_le α hα)

/-- The truncated function takes nonnegative real values. -/
private theorem Ft_eq_norm {f : ℕ → ℝ} (hf : ∀ n : ℕ, 1 ≤ n → 0 ≤ f n ∧ f n ≤ 1)
    (x : ℝ) (n : ℕ) : Ft f x n = ((‖Ft f x n‖ : ℝ) : ℂ) := by
  have h : ∃ r : ℝ, 0 ≤ r ∧ Ft f x n = (r : ℂ) := by
    unfold Ft halaszTruncatedFunction truncatedBy
    split_ifs with h0 h1
    · exact ⟨0, le_rfl, by simp⟩
    · refine ⟨∏ p ∈ n.primeFactors, f (p ^ n.factorization p), ?_, by push_cast; rfl⟩
      refine Finset.prod_nonneg fun p hp => (hf _ ?_).1
      exact Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos
    · exact ⟨0, le_rfl, by simp⟩
  obtain ⟨r, hr, he⟩ := h
  rw [he, Complex.norm_real, Real.norm_of_nonneg hr]

private theorem summable_Ft_div {f : ℕ → ℝ} (hf : ∀ n : ℕ, 1 ≤ n → 0 ≤ f n ∧ f n ≤ 1)
    (x : ℝ) : Summable (fun n : ℕ => ‖Ft f x n‖ / (n : ℝ)) := by
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    (summable_W x 1 one_pos)
  rw [Real.rpow_neg_one, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (norm_Ft_le_W hf x n) (Nat.cast_nonneg _)

/-- `‖F(1)‖ = ∑ f̃(n) / n`. -/
private theorem norm_eulerProduct_one {f : ℕ → ℝ}
    (hf : ∀ n : ℕ, 1 ≤ n → 0 ≤ f n ∧ f n ≤ 1) (x : ℝ) :
    ‖halaszEulerProduct (fun n => (f n : ℂ)) x 1‖ = ∑' n : ℕ, ‖Ft f x n‖ / (n : ℝ) := by
  rw [halaszEulerProduct_eq_dirichletSeries (norm_coe_le_one hf) x (s := 1) (by simp)]
  unfold halaszDirichletSeries halaszGenDS
  have hterm : ∀ n : ℕ,
      halaszTruncatedFunction (fun k => (f k : ℂ)) x n * halaszNPow n 1
        = ((‖Ft f x n‖ / (n : ℝ) : ℝ) : ℂ) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · change Ft f x n * _ = _
      rw [halaszNPow_eq_cpow hn.ne', Complex.cpow_neg_one]
      conv_lhs => rw [Ft_eq_norm hf x n]
      push_cast
      rw [div_eq_mul_inv]
  rw [tsum_congr hterm, ← Complex.ofReal_tsum, Complex.norm_real,
    Real.norm_of_nonneg (tsum_nonneg fun n => by positivity)]

/-- `‖F(1)‖ ≪ log x`. -/
theorem gs_norm_eulerProduct_one_le : ∃ C : ℝ, 0 < C ∧ ∀ f : ℕ → ℝ,
    (∀ n : ℕ, 1 ≤ n → 0 ≤ f n ∧ f n ≤ 1) → ∀ x : ℝ, 3 ≤ x →
      ‖halaszEulerProduct (fun n => (f n : ℂ)) x 1‖ ≤ C * Real.log x := by
  obtain ⟨C, hC, hP⟩ := primeProduct_le
  refine ⟨C, hC, fun f hf x hx => ?_⟩
  rw [norm_eulerProduct_one hf x]
  have h2 : ∑' n : ℕ, W x n * (n : ℝ) ^ (-(1 : ℝ)) = halaszPrimeProduct x := by
    rw [W_tsum_eq x 1 one_pos, halaszPrimeProduct]
    exact Finset.prod_congr rfl fun p _ => by rw [Real.rpow_neg_one]
  refine le_trans (tsum_le_tsum (fun n => ?_) (summable_Ft_div hf x)
    (summable_W x 1 one_pos)) (h2 ▸ hP x hx)
  rw [Real.rpow_neg_one, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (norm_Ft_le_W hf x n) (Nat.cast_nonneg _)

/-- Estimate (4.2): `‖F(1+α)‖ ≤ ‖F(1)‖ + C (α/T) log x`. -/
theorem gs_norm_eulerProduct_le_one_add : ∃ C : ℝ, 0 < C ∧ ∀ f : ℕ → ℝ,
    (∀ n : ℕ, 1 ≤ n → 0 ≤ f n ∧ f n ≤ 1) → ∀ x T α : ℝ, 3 ≤ x → 1 ≤ T → 0 ≤ α → α ≤ 1 →
      ‖halaszEulerProduct (fun n => (f n : ℂ)) x ((1 + α : ℝ) : ℂ)‖
        ≤ ‖halaszEulerProduct (fun n => (f n : ℂ)) x 1‖ + C * (α / T) * Real.log x := by
  obtain ⟨C, hC, hmax⟩ := halaszMaximumPrinciple
  obtain ⟨C1, hC1, hone⟩ := gs_norm_eulerProduct_one_le
  refine ⟨C * C1, mul_pos hC hC1, fun f hf x T α hx hT hα0 hα1 => ?_⟩
  have ha : Summable (fun n : ℕ => ‖Ft f x n‖ / (n : ℝ)) := summable_Ft_div hf x
  have hF1 := norm_eulerProduct_one hf x
  have hF1le := hone f hf x hx
  have hF1nn : 0 ≤ ‖halaszEulerProduct (fun n => (f n : ℂ)) x 1‖ := norm_nonneg _
  have hsup : halaszSupNorm (Ft f x) 1 (2 * T)
      ≤ ‖halaszEulerProduct (fun n => (f n : ℂ)) x 1‖ := by
    unfold halaszSupNorm
    refine Real.iSup_le (fun t => Real.iSup_le (fun _ => ?_) hF1nn) hF1nn
    rw [hF1]
    exact MaximumPrinciple.norm_genDS_le ha 1 t le_rfl
  have hval : ‖halaszEulerProduct (fun n => (f n : ℂ)) x ((1 + α : ℝ) : ℂ)‖
      ≤ halaszSupNorm (Ft f x) (1 + α) T := by
    have h0 : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith, by linarith⟩
    have h := MaximumPrinciple.norm_genDS_le_supNorm ha (σ := 1 + α) (by linarith) h0
    rw [Complex.ofReal_zero, zero_mul, add_zero] at h
    rw [halaszEulerProduct_eq_dirichletSeries (norm_coe_le_one hf) x
      (s := ((1 + α : ℝ) : ℂ)) (by rw [Complex.ofReal_re]; linarith)]
    exact h
  have h := hmax (Ft f x) ha T α hT hα0 hα1
  rw [← hF1] at h
  have hαT : 0 ≤ α / T := div_nonneg hα0 (by linarith)
  have h2 : C * (α / T) * ‖halaszEulerProduct (fun n => (f n : ℂ)) x 1‖
      ≤ C * C1 * (α / T) * Real.log x := by
    have := mul_le_mul_of_nonneg_left hF1le (mul_nonneg hC.le hαT)
    linarith [show C * (α / T) * (C1 * Real.log x) = C * C1 * (α / T) * Real.log x by ring]
  linarith

/-- Granville–Soundararajan §4, (4.1) and (4.2). -/
theorem gsPointwiseBounds : GSPointwiseBoundsStatement := by
  obtain ⟨C2, hC2, h2⟩ := gs_norm_eulerProduct_le_one_add
  obtain ⟨C3, hC3, h3⟩ := gs_norm_eulerProduct_one_le
  exact ⟨fun f _ hf x α _ hα => gs_norm_eulerProduct_le hf x hα,
    ⟨C2, hC2, fun f _ hf => h2 f hf⟩, ⟨C3, hC3, fun f _ hf => h3 f hf⟩⟩

end ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux
