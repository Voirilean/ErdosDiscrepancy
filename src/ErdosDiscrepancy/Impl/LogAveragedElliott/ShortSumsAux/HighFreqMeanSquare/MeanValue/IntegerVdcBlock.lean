import Mathlib
import ErdosDiscrepancy.Specs.IntegerHalaszAux
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumMidLambdaAux.KusminLandau
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumMidLambdaAux.LogPhaseDiff

/-!
# Blockwise van der Corput bound for integer exponential sums (card `M02D7B2C1`)

We prove `IntegerVdCBlockStatement` (see `ErdosDiscrepancy.Specs.IntegerHalaszAux`):
for `θ ≥ 1` and `1 ≤ A`, `2A ≤ B ≤ 2A + 1`, writing `M = B - A`,

* in the *slow* regime `2θ ≤ A` one has `‖∑_{A < n ≤ B} n^{iθ}‖ ≪ M / θ`;
* in the *fast* regime `A < 2θ` one has `‖∑_{A < n ≤ B} n^{iθ}‖ ≪ √M + √θ + √(M log (2M))`.

The proof follows Matomäki–Radziwiłł, *Multiplicative functions in short intervals*
(arXiv:1501.04585, Lemma 9) and Iwaniec–Kowalski, *Analytic Number Theory*, Theorem 9.6.
Writing `n^{iθ} = e(g n)` with `g x = (θ / 2π) log x = logPhase (-θ) 0 x`, the slow case is the
Kusmin–Landau first derivative test (`kusmin_landau` of
`HighFreqAux/VKZeroFreeAux/ExpSumMidLambdaAux/KusminLandau.lean`) applied with
`ρ = θ / (2π B)`, while the fast case is Weyl differencing (`weyl_differencing`, same file) with
`H = min ⌊M/2⌋ ⌊π M² / (2θ)⌋`, each shifted sum being bounded by Kusmin–Landau applied to the
difference phase `δ_d g` with `ρ_d = θ d / (2π B²)`.
-/

set_option maxHeartbeats 4000000

noncomputable section

open scoped BigOperators Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare

open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-! ### A harmonic sum bound -/

/-- The pointwise estimate `1/(i+2) ≤ log (i+2) - log (i+1)`. -/
lemma one_div_le_log_sub_log (i : ℕ) :
    (1 : ℝ) / (((i : ℝ) + 1) + 1) ≤ Real.log (((i : ℝ) + 1) + 1) - Real.log ((i : ℝ) + 1) := by
  have h1 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < ((i : ℝ) + 1) + 1 := by positivity
  have hlog : Real.log (((i : ℝ) + 1) / (((i : ℝ) + 1) + 1))
      ≤ ((i : ℝ) + 1) / (((i : ℝ) + 1) + 1) - 1 := Real.log_le_sub_one_of_pos (div_pos h1 h2)
  rw [Real.log_div (ne_of_gt h1) (ne_of_gt h2)] at hlog
  have hval : ((i : ℝ) + 1) / (((i : ℝ) + 1) + 1) - 1 = -(1 : ℝ) / (((i : ℝ) + 1) + 1) := by
    field_simp [(ne_of_gt h2)]
  rw [hval, neg_div] at hlog
  linarith

/-- Telescoping of the logarithm. -/
lemma sum_log_telem (n : ℕ) :
    ∑ i ∈ Finset.range n, (Real.log (((i : ℝ) + 1) + 1) - Real.log ((i : ℝ) + 1))
      = Real.log ((n : ℝ) + 1) := by
  have key : ∀ i : ℕ, Real.log (((i : ℝ) + 1) + 1) - Real.log ((i : ℝ) + 1)
      = (fun j : ℕ => Real.log ((j : ℝ) + 1)) (i + 1) - (fun j : ℕ => Real.log ((j : ℝ) + 1)) i := by
    intro i
    have hcast : (((i + 1 : ℕ) : ℝ) + 1) = ((i : ℝ) + 1) + 1 := by push_cast; ring
    show Real.log (((i : ℝ) + 1) + 1) - Real.log ((i : ℝ) + 1)
        = Real.log (((i + 1 : ℕ) : ℝ) + 1) - Real.log ((i : ℝ) + 1)
    rw [hcast]
  calc ∑ i ∈ Finset.range n, (Real.log (((i : ℝ) + 1) + 1) - Real.log ((i : ℝ) + 1))
      = ∑ i ∈ Finset.range n,
          ((fun j : ℕ => Real.log ((j : ℝ) + 1)) (i + 1)
            - (fun j : ℕ => Real.log ((j : ℝ) + 1)) i) :=
        Finset.sum_congr rfl (fun i _ => key i)
    _ = (fun j : ℕ => Real.log ((j : ℝ) + 1)) n - (fun j : ℕ => Real.log ((j : ℝ) + 1)) 0 :=
        Finset.sum_range_sub (fun j : ℕ => Real.log ((j : ℝ) + 1)) n
    _ = Real.log ((n : ℝ) + 1) := by simp

/-- The classical bound `∑_{k ≤ n} 1/(k+1) ≤ 1 + log (n+1)`. -/
lemma harmonic_range (n : ℕ) :
    ∑ k ∈ Finset.range n, (1 : ℝ) / (((k + 1 : ℕ) : ℝ)) ≤ 1 + Real.log ((n : ℝ) + 1) := by
  cases n with
  | zero => simp
  | succ m =>
      rw [Finset.sum_range_succ']
      have h0 : (1 : ℝ) / (((0 + 1 : ℕ) : ℝ)) = 1 := by norm_num
      rw [h0]
      calc (∑ k ∈ Finset.range m, (1 : ℝ) / (((k + 1 + 1 : ℕ) : ℝ))) + 1
          = (∑ k ∈ Finset.range m, (1 : ℝ) / (((k : ℝ) + 1) + 1)) + 1 := by
            refine congrArg (fun t => t + (1 : ℝ)) (Finset.sum_congr rfl ?_)
            intro k _
            rw [show (((k + 1 + 1 : ℕ) : ℝ)) = ((k : ℝ) + 1) + 1 from by push_cast; ring]
        _ ≤ (∑ k ∈ Finset.range m,
              (Real.log (((k : ℝ) + 1) + 1) - Real.log ((k : ℝ) + 1))) + 1 := by
            refine add_le_add_right (Finset.sum_le_sum ?_) _
            intro k _
            exact one_div_le_log_sub_log k
        _ = (Real.log ((m : ℝ) + 1)) + 1 := by rw [sum_log_telem]
        _ = (1 : ℝ) + Real.log ((m : ℝ) + 1) := by ring
        _ ≤ (1 : ℝ) + Real.log (((m + 1 : ℕ) : ℝ) + 1) := by
          apply add_le_add_left _ (1 : ℝ)
          apply Real.log_le_log (by positivity : (0 : ℝ) < (m : ℝ) + 1) _
          have hcast : (((m + 1 : ℕ) : ℝ) + 1) = ((m : ℝ) + 1) + 1 := by push_cast; ring
          rw [hcast]
          linarith

/-- The harmonic sum bound in the form used by Weyl differencing. -/
lemma harmonic_bound {H : ℕ} (hH : 1 ≤ H) :
    ∑ d ∈ Finset.Icc 1 (H - 1), (1 : ℝ) / (d : ℝ) ≤ 1 + Real.log (H : ℝ) := by
  have himg : Finset.Icc 1 (H - 1)
      = Finset.image (fun d : ℕ => d + 1) (Finset.range (H - 1)) := by
    ext d
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨d - 1, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨by omega, by omega⟩
  have hlog : Real.log (((H - 1 : ℕ) : ℝ) + 1) = Real.log (H : ℝ) := by
    rw [Nat.cast_sub hH]
    congr 1
    ring
  calc ∑ d ∈ Finset.Icc 1 (H - 1), (1 : ℝ) / (d : ℝ)
      = ∑ d ∈ Finset.image (fun d : ℕ => d + 1) (Finset.range (H - 1)), (1 : ℝ) / (d : ℝ) := by
        rw [himg]
    _ = ∑ x ∈ Finset.range (H - 1), (1 : ℝ) / (((x + 1 : ℕ) : ℝ)) :=
        Finset.sum_image (f := fun d : ℕ => (1 : ℝ) / (d : ℝ)) (g := fun d : ℕ => d + 1)
          (by
            intro x _ y _ hxy
            dsimp only at hxy
            omega)
    _ ≤ 1 + Real.log (((H - 1 : ℕ) : ℝ) + 1) := harmonic_range (H - 1)
    _ = 1 + Real.log (H : ℝ) := by rw [hlog]

/-! ### The integer phase `x ↦ (θ/2π) log x` -/

/-- `logPhase (-θ) 0` is the phase `x ↦ (θ/2π) log x`. -/
lemma intPhase_apply (θ : ℝ) (x : ℝ) :
    logPhase (-θ) 0 x = (θ / (2 * Real.pi)) * Real.log x := by
  simp only [logPhase]
  ring

/-- Rewriting `exp (i θ x)` as `expPhase`. -/
lemma exp_int_eq_expPhase (θ : ℝ) (x : ℝ) :
    Complex.exp ((θ : ℂ) * (x : ℂ) * Complex.I)
      = expPhase ((θ / (2 * Real.pi)) * x) := by
  unfold expPhase
  congr 1
  push_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp [hpi]
  ring

/-- Rewriting the exponential sum of the target in terms of `expPhase`. -/
lemma int_sum_eq (θ : ℝ) (A B : ℕ) :
    (∑ n ∈ Finset.Ioc A B, Complex.exp ((θ : ℂ) * ((Real.log (n : ℝ) : ℂ)) * Complex.I))
      = ∑ n ∈ Finset.Ioc A B, expPhase (logPhase (-θ) 0 n) := by
  refine Finset.sum_congr rfl ?_
  intro n _
  rw [intPhase_apply]
  exact exp_int_eq_expPhase θ _

/-- The derivative of the integer phase. -/
lemma deriv_intPhase {θ x : ℝ} (hx : 0 < x) :
    deriv (logPhase (-θ) 0) x = (θ / (2 * Real.pi)) * x⁻¹ := by
  rw [deriv_logPhase (by simpa using hx : 0 < x + 0)]
  have h : x + 0 = x := by ring
  rw [h]
  ring

lemma differentiableAt_intPhase {θ y : ℝ} (hy : 0 < y) :
    DifferentiableAt ℝ (logPhase (-θ) 0) y :=
  (hasDerivAt_logPhase (t := -θ) (u := 0) (by simpa using hy : 0 < y + 0)).differentiableAt

/-- The derivative of a shifted difference of the integer phase. -/
lemma abs_deriv_delta_intPhase {θ : ℝ} {d : ℕ} {x : ℝ} (hθ : 0 < θ) (hx : 0 < x) :
    |deriv (delta d (logPhase (-θ) 0)) x|
      = (θ * (d : ℝ)) / (2 * Real.pi * (x * (x + (d : ℝ)))) := by
  have hxd : (0 : ℝ) < x + (d : ℝ) := by positivity
  have hval : deriv (delta d (logPhase (-θ) 0)) x
      = -((θ * (d : ℝ)) / (2 * Real.pi * (x * (x + (d : ℝ))))) := by
    rw [deriv_delta (differentiableAt_intPhase hxd) (differentiableAt_intPhase hx)]
    rw [deriv_intPhase hxd, deriv_intPhase hx]
    have hne1 : x + (d : ℝ) ≠ 0 := ne_of_gt hxd
    have hne2 : x ≠ 0 := ne_of_gt hx
    field_simp [hne1, hne2, Real.pi_ne_zero] <;> ring
  rw [hval, abs_neg, abs_of_nonneg (by positivity)]

/-- Conjugation of the phase exponential. -/
lemma starRingEnd_expPhase (y : ℝ) : starRingEnd ℂ (expPhase y) = expPhase (-y) := by
  have hconv : Complex.exp (y * (2 * Real.pi * Complex.I))
      = Complex.exp (((2 * Real.pi * y : ℝ) : ℂ) * Complex.I) := by
    congr 1
    push_cast
    ring
  unfold expPhase
  rw [hconv, ← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-! ### Kusmin–Landau hypotheses for the integer phase -/

/-- Slow case: the phase `g x = (θ/2π) log x` satisfies the Kusmin–Landau hypotheses on
`[A, B]` with `ρ = θ/(2π B)`. -/
lemma KLPhase_intPhase_slow {θ : ℝ} {A B : ℕ} (hθ : 1 ≤ θ) (hA : 1 ≤ A) (h2A : 2 * A ≤ B)
    (hslow : 2 * θ ≤ (A : ℝ)) :
    KLPhase (logPhase (-θ) 0) A B (θ / (2 * Real.pi * (B : ℝ))) := by
  have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hBpos : (0 : ℝ) < (B : ℝ) := by
    have hb : 0 < B := by omega
    exact_mod_cast hb
  have hθpos : (0 : ℝ) < θ := by linarith
  have hsub : Set.Icc (A : ℝ) (B : ℝ) ⊆ Set.Ioi (0 : ℝ) := by
    intro x hx
    simp only [Set.mem_Icc] at hx
    simp only [Set.mem_Ioi]
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · positivity
  · exact (contDiffOn_logPhase (-θ) 0 1).mono (by simpa using hsub)
  · refine Or.inr ?_
    intro x hx y hy hxy
    dsimp only
    have hxpos : (0 : ℝ) < x := by
      have : (1 : ℝ) ≤ (A : ℝ) := hA1
      linarith [hx.1]
    have hypos : (0 : ℝ) < y := by
      have : (1 : ℝ) ≤ (A : ℝ) := hA1
      linarith [hy.1]
    rw [deriv_intPhase hxpos, deriv_intPhase hypos]
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    have hinv : y⁻¹ ≤ x⁻¹ := by
      simp only [inv_eq_one_div]
      exact one_div_le_one_div_of_le hxpos hxy
    exact mul_le_mul_of_nonneg_left hinv (by positivity)
  · intro x hx
    have hxpos : (0 : ℝ) < x := by
      have : (1 : ℝ) ≤ (A : ℝ) := hA1
      linarith [hx.1]
    rw [deriv_intPhase hxpos, abs_of_nonneg (by positivity)]
    apply (div_le_iff₀ (by positivity : 0 < 2 * Real.pi * (B : ℝ))).2
    have hinv : 1 ≤ (B : ℝ) * x⁻¹ := by
      have h : 1 ≤ (B : ℝ) / x := (le_div_iff₀ hxpos).2 (by linarith [hx.2])
      rwa [div_eq_mul_inv] at h
    have hrew : θ / (2 * Real.pi) * x⁻¹ * (2 * Real.pi * (B : ℝ))
        = θ * ((B : ℝ) * x⁻¹) := by
      field_simp [Real.pi_ne_zero] <;> ring
    rw [hrew]
    nlinarith [mul_le_mul_of_nonneg_left hinv hθpos.le]
  · intro x hx
    have hxpos : (0 : ℝ) < x := by
      have : (1 : ℝ) ≤ (A : ℝ) := hA1
      linarith [hx.1]
    rw [deriv_intPhase hxpos, abs_of_nonneg (by positivity)]
    have hAinv : (0 : ℝ) < (A : ℝ)⁻¹ := by positivity
    have hθA : θ * (A : ℝ)⁻¹ ≤ 1 / 2 := by
      have hθA' : θ ≤ (A : ℝ) / 2 := by linarith
      calc θ * (A : ℝ)⁻¹ ≤ ((A : ℝ) / 2) * (A : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right hθA' hAinv.le
        _ = 1 / 2 := by field_simp <;> ring
    have hxinv : x⁻¹ ≤ (A : ℝ)⁻¹ := by
      simp only [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by positivity) (by linarith [hx.1])
    have hmain : θ / (2 * Real.pi) * x⁻¹ ≤ θ / (2 * Real.pi) * (A : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_left hxinv (by positivity)
    have hcalc : θ / (2 * Real.pi) * (A : ℝ)⁻¹ = (θ * (A : ℝ)⁻¹) / (2 * Real.pi) := by ring
    rw [hcalc] at hmain
    have hstep : (θ * (A : ℝ)⁻¹) / (2 * Real.pi) ≤ (1 / 2) / (2 * Real.pi) :=
      div_le_div_of_nonneg_right hθA (by positivity)
    have hfinal : (1 / 2 : ℝ) / (2 * Real.pi) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Real.pi_gt_three]
    have hlast : θ / (2 * Real.pi) * x⁻¹ ≤ (θ * (A : ℝ)⁻¹) / (2 * Real.pi) := hmain
    linarith

/-- Fast case: the shifted difference `δ_d g` of the integer phase satisfies the
Kusmin–Landau hypotheses on `[A, B-d]` with `ρ_d = θ d / (2π B²)`. -/
lemma KLPhase_delta_intPhase {θ : ℝ} {A B d M : ℕ} (hθ : 0 < θ) (hB : (0 : ℝ) < (B : ℝ))
    (hA1 : 1 ≤ A) (hA3 : 3 ≤ A) (hAM : (M : ℝ) ≤ (A : ℝ) + 1) (hd1 : 1 ≤ d)
    (hθd : θ * (d : ℝ) ≤ Real.pi * (M : ℝ) ^ 2 / 2) :
    KLPhase (delta d (logPhase (-θ) 0)) A (B - d) ((θ * (d : ℝ)) / (2 * Real.pi * ((B : ℝ)) ^ 2)) := by
  have hA1R : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA1
  have hA3R : (3 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA3
  have hmem : ∀ x ∈ Set.Icc (A : ℝ) ((B - d : ℕ) : ℝ),
      (A : ℝ) ≤ x ∧ x + (d : ℝ) ≤ (B : ℝ) := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := hx
    refine ⟨hx1, ?_⟩
    by_cases hdB : d ≤ B
    · rw [Nat.cast_sub hdB] at hx2
      linarith
    · push_neg at hdB
      have hzero : B - d = 0 := by omega
      rw [hzero] at hx2
      norm_num at hx2
      linarith
  have hxpos : ∀ x ∈ Set.Icc (A : ℝ) ((B - d : ℕ) : ℝ), (0 : ℝ) < x := by
    intro x hx
    linarith [(hmem x hx).1, hA1R]
  have hsub : Set.Icc (A : ℝ) ((B - d : ℕ) : ℝ) ⊆ Set.Ioi (0 : ℝ) := by
    intro x hx
    simp only [Set.mem_Ioi]
    exact hxpos x hx
  have hMA : (M : ℝ) ^ 2 ≤ 2 * (A : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((A : ℝ) - 3), hAM]
  have hθA2 : θ * (d : ℝ) ≤ Real.pi * (A : ℝ) ^ 2 := by nlinarith [Real.pi_gt_three]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · positivity
  · exact (contDiffOn_delta_Ioi d (contDiffOn_logPhase (-θ) 0 1)).mono (by simpa using hsub)
  · refine Or.inr ?_
    intro x hx y hy hxy
    dsimp only
    have hxp : (0 : ℝ) < x := hxpos x hx
    have hyp : (0 : ℝ) < y := hxpos y hy
    rw [abs_deriv_delta_intPhase hθ hxp, abs_deriv_delta_intPhase hθ hyp]
    have hden : x * (x + (d : ℝ)) ≤ y * (y + (d : ℝ)) := by
      have hd0 : (0 : ℝ) ≤ (d : ℝ) := by positivity
      nlinarith [mul_nonneg hyp.le hd0, mul_nonneg (le_of_lt hxp) hd0,
        mul_nonneg hyp.le (le_of_lt hxp), sq_nonneg (x - y)]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hden (by positivity)) (by positivity)
  · intro x hx
    have hxp : (0 : ℝ) < x := hxpos x hx
    rw [abs_deriv_delta_intPhase hθ hxp]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hxB : x ≤ (B : ℝ) := by
      have := (hmem x hx).2
      have hd0 : (0 : ℝ) ≤ (d : ℝ) := by positivity
      linarith
    have hxdB : x + (d : ℝ) ≤ (B : ℝ) := (hmem x hx).2
    have hp1 : x * (x + (d : ℝ)) ≤ (B : ℝ) * (x + (d : ℝ)) :=
      mul_le_mul_of_nonneg_right hxB (by positivity)
    have hp2 : (B : ℝ) * (x + (d : ℝ)) ≤ (B : ℝ) * (B : ℝ) :=
      mul_le_mul_of_nonneg_left hxdB hB.le
    have hp4 : 2 * Real.pi * (x * (x + (d : ℝ)))
        ≤ 2 * Real.pi * ((B : ℝ) * (B : ℝ)) :=
      mul_le_mul_of_nonneg_left (le_trans hp1 hp2) (by positivity)
    nlinarith
  · intro x hx
    have hxp : (0 : ℝ) < x := hxpos x hx
    rw [abs_deriv_delta_intPhase hθ hxp]
    have hxx : (A : ℝ) ^ 2 ≤ x * (x + (d : ℝ)) := by
      have hd0 : (0 : ℝ) ≤ (d : ℝ) := by positivity
      have h1 : (A : ℝ) ≤ x := (hmem x hx).1
      have h2 : 0 ≤ x + (A : ℝ) := by positivity
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) h2, mul_nonneg (le_of_lt hxp) hd0]
    calc (θ * (d : ℝ)) / (2 * Real.pi * (x * (x + (d : ℝ))))
        ≤ (Real.pi * (A : ℝ) ^ 2) / (2 * Real.pi * (x * (x + (d : ℝ)))) := by
          apply (div_le_div_iff₀ (by positivity) (by positivity)).2
          exact mul_le_mul_of_nonneg_right hθA2 (by positivity)
      _ ≤ (Real.pi * (A : ℝ) ^ 2) / (2 * Real.pi * ((A : ℝ) ^ 2)) := by
          apply (div_le_div_iff₀ (by positivity) (by positivity)).2
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hxx (by positivity)
      _ = 1 / 2 := by field_simp [Real.pi_ne_zero] <;> ring

/-! ### The fast case -/

/-- Core estimate for the fast regime `A < 2θ`: Weyl differencing combined with the
Kusmin–Landau bound on the shifted sums. -/
lemma fast_core (θ : ℝ) (A B M H : ℕ) (hθ : 1 ≤ θ) (hBA : B = A + M)
    (h2A : 2 * A ≤ B) (hB2A : B ≤ 2 * A + 1) (hθ4 : (M : ℝ) < 4 * θ)
    (hH1 : 1 ≤ H) (hHle : H ≤ M / 2)
    (hHpi : (H : ℝ) ≤ Real.pi * (M : ℝ) ^ 2 / (2 * θ))
    (hHcase : ((M : ℝ) / 4 ≤ (H : ℝ)) ∨ (Real.pi * (M : ℝ) ^ 2 / (2 * θ) < (H : ℝ) + 1)) :
    ‖∑ n ∈ Finset.Ioc A B, expPhase (logPhase (-θ) 0 n)‖ ^ 2
      ≤ 40000 * ((M : ℝ) + θ + (M : ℝ) * Real.log (2 * (M : ℝ))) := by
  have hsub : B - A = M := by omega
  have hMrpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hθpos : (0 : ℝ) < θ := by linarith
  have hBpos : (0 : ℝ) < (B : ℝ) := by
    have hb : 0 < B := by omega
    exact_mod_cast hb
  have hA1 : 1 ≤ A := by omega
  -- Weyl differencing
  have hW := weyl_differencing (fun n => expPhase (logPhase (-θ) 0 n)) A B H hH1
    (by rw [hsub]; exact le_trans hHle (Nat.div_le_self M 2))
    (by
      intro n _
      dsimp only
      exact (norm_expPhase _).le)
  rw [hsub] at hW
  dsimp only at hW
  -- Kusmin–Landau on each shifted sum
  have hKL : ∀ d ∈ Finset.Icc 1 (H - 1),
      ‖∑ n ∈ Finset.Ioc A (B - d),
        expPhase (logPhase (-θ) 0 ((n + d : ℕ) : ℝ)) * starRingEnd ℂ (expPhase (logPhase (-θ) 0 n))‖
        ≤ (32 * Real.pi * (B : ℝ) ^ 2) / (θ * (d : ℝ)) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hdH : d ≤ H - 1 := (Finset.mem_Icc.mp hd).2
    have hA3 : 3 ≤ A := by omega
    have hAM : (M : ℝ) ≤ (A : ℝ) + 1 := by exact_mod_cast (by omega : M ≤ A + 1)
    have hdR : (d : ℝ) ≤ (H : ℝ) - 1 := by exact_mod_cast hdH
    have hθd : θ * (d : ℝ) ≤ Real.pi * (M : ℝ) ^ 2 / 2 := by
      have h1 : θ * (d : ℝ) ≤ θ * ((H : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left hdR hθpos.le
      have h2 : θ * ((H : ℝ) - 1) ≤ θ * (H : ℝ) := by nlinarith
      have h3 : θ * (H : ℝ) ≤ θ * (Real.pi * (M : ℝ) ^ 2 / (2 * θ)) :=
        mul_le_mul_of_nonneg_left hHpi hθpos.le
      have h4 : θ * (Real.pi * (M : ℝ) ^ 2 / (2 * θ)) = Real.pi * (M : ℝ) ^ 2 / 2 := by
        field_simp [ne_of_gt hθpos]
        ring
      linarith
    have hKL' := kusmin_landau (delta d (logPhase (-θ) 0)) A (B - d)
      ((θ * (d : ℝ)) / (2 * Real.pi * ((B : ℝ)) ^ 2))
      (KLPhase_delta_intPhase hθpos hBpos hA1 hA3 hAM hd1 hθd)
    have hterm : ∀ n ∈ Finset.Ioc A (B - d),
        expPhase (logPhase (-θ) 0 ((n + d : ℕ) : ℝ)) * starRingEnd ℂ (expPhase (logPhase (-θ) 0 n))
          = expPhase (delta d (logPhase (-θ) 0) n) := by
      intro n _
      rw [starRingEnd_expPhase, ← expPhase_add]
      congr 1
      simp only [delta]
      push_cast
      ring
    have hsum : (∑ n ∈ Finset.Ioc A (B - d),
        expPhase (logPhase (-θ) 0 ((n + d : ℕ) : ℝ)) * starRingEnd ℂ (expPhase (logPhase (-θ) 0 n)))
        = ∑ n ∈ Finset.Ioc A (B - d), expPhase (delta d (logPhase (-θ) 0) n) :=
      Finset.sum_congr rfl hterm
    rw [hsum]
    have hfinal : 16 / ((θ * (d : ℝ)) / (2 * Real.pi * ((B : ℝ)) ^ 2))
        = (32 * Real.pi * (B : ℝ) ^ 2) / (θ * (d : ℝ)) := by
      field_simp [Real.pi_ne_zero, ne_of_gt hBpos] <;> ring
    rw [hfinal] at hKL'
    exact hKL'
  -- Summing over the shifts
  have hSum : (∑ d ∈ Finset.Icc 1 (H - 1),
      ‖∑ n ∈ Finset.Ioc A (B - d),
        expPhase (logPhase (-θ) 0 ((n + d : ℕ) : ℝ)) * starRingEnd ℂ (expPhase (logPhase (-θ) 0 n))‖)
      ≤ (32 * Real.pi * (B : ℝ) ^ 2 / θ) * (1 + Real.log (H : ℝ)) := by
    calc _ ≤ ∑ d ∈ Finset.Icc 1 (H - 1), (32 * Real.pi * (B : ℝ) ^ 2) / (θ * (d : ℝ)) :=
          Finset.sum_le_sum hKL
      _ = ∑ d ∈ Finset.Icc 1 (H - 1),
            ((32 * Real.pi * (B : ℝ) ^ 2 / θ) * (1 / (d : ℝ))) := by
          refine Finset.sum_congr rfl ?_
          intro d hd
          have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).1
          have hdne : (d : ℝ) ≠ 0 := by linarith
          field_simp [ne_of_gt hθpos, hdne] <;> ring
      _ = (32 * Real.pi * (B : ℝ) ^ 2 / θ) * ∑ d ∈ Finset.Icc 1 (H - 1), (1 / (d : ℝ)) := by
          rw [Finset.mul_sum]
      _ ≤ (32 * Real.pi * (B : ℝ) ^ 2 / θ) * (1 + Real.log (H : ℝ)) :=
          mul_le_mul_of_nonneg_left (harmonic_bound hH1) (by positivity)
  -- Combination
  have hBsq : (B : ℝ) ^ 2 ≤ 4 * (M : ℝ) ^ 2 := by
    have hAMnat : A ≤ M := by omega
    have hAMR : (A : ℝ) ≤ (M : ℝ) := by exact_mod_cast hAMnat
    have hBM : (B : ℝ) = (A : ℝ) + (M : ℝ) := by rw [hBA]; push_cast <;> ring
    nlinarith [sq_nonneg ((B : ℝ) - 2 * (M : ℝ))]
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hcomb : ‖∑ n ∈ Finset.Ioc A B, expPhase (logPhase (-θ) 0 n)‖ ^ 2
      ≤ 2 * (M : ℝ) ^ 2 / (H : ℝ)
        + (512 * Real.pi * (M : ℝ) ^ 3 * (1 + Real.log (H : ℝ))) / ((H : ℝ) * θ) := by
    have hcoef : (0 : ℝ) ≤ 2 * (M : ℝ) / (H : ℝ) := by positivity
    have hstep1 := mul_le_mul_of_nonneg_left
      (add_le_add_left (mul_le_mul_of_nonneg_left hSum (by norm_num : (0 : ℝ) ≤ 2)) (M : ℝ)) hcoef
    have hkey : (32 * Real.pi * (B : ℝ) ^ 2 / θ) * (1 + Real.log (H : ℝ))
        ≤ (32 * Real.pi * (4 * (M : ℝ) ^ 2) / θ) * (1 + Real.log (H : ℝ)) := by
      have hpi : (0 : ℝ) ≤ 32 * Real.pi := by positivity
      have h1 : 32 * Real.pi * (B : ℝ) ^ 2 ≤ 32 * Real.pi * (4 * (M : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hBsq hpi
      have h2 : 32 * Real.pi * (B : ℝ) ^ 2 / θ ≤ 32 * Real.pi * (4 * (M : ℝ) ^ 2) / θ := by
        apply (div_le_div_iff₀ hθpos hθpos).2
        exact mul_le_mul_of_nonneg_right h1 hθpos.le
      exact mul_le_mul_of_nonneg_right h2 (by positivity)
    have hstep2 := mul_le_mul_of_nonneg_left
      (add_le_add_left (mul_le_mul_of_nonneg_left hkey (by norm_num : (0 : ℝ) ≤ 2)) (M : ℝ)) hcoef
    have hstep3 : (2 * (M : ℝ) / (H : ℝ)) * ((M : ℝ)
        + 2 * ((32 * Real.pi * (4 * (M : ℝ) ^ 2) / θ) * (1 + Real.log (H : ℝ))))
        = 2 * (M : ℝ) ^ 2 / (H : ℝ)
          + (512 * Real.pi * (M : ℝ) ^ 3 * (1 + Real.log (H : ℝ))) / ((H : ℝ) * θ) := by
      field_simp [ne_of_gt hθpos, ne_of_gt hHpos] <;> ring
    linarith
  -- Numeric bounds
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hHMr : (H : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast (le_trans hHle (Nat.div_le_self M 2))
  have hlogH : Real.log (H : ℝ) ≤ Real.log (M : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < H)) hHMr
  have hlogM : Real.log (M : ℝ) ≤ Real.log (2 * (M : ℝ)) :=
    Real.log_le_log hMrpos (by nlinarith)
  have hMu : (M : ℝ) * (1 + Real.log (H : ℝ))
      ≤ (M : ℝ) + (M : ℝ) * Real.log (2 * (M : ℝ)) := by
    have h1 : (M : ℝ) * (1 + Real.log (H : ℝ)) ≤ (M : ℝ) * (1 + Real.log (M : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ hMrpos.le
      exact add_le_add_left hlogH 1
    have h2 : (M : ℝ) * (1 + Real.log (M : ℝ)) = (M : ℝ) + (M : ℝ) * Real.log (M : ℝ) := by ring
    have h3 : (M : ℝ) * Real.log (M : ℝ) ≤ (M : ℝ) * Real.log (2 * (M : ℝ)) :=
      mul_le_mul_of_nonneg_left hlogM hMrpos.le
    linarith
  have hθ4' : (M : ℝ) / 4 < θ := by nlinarith
  rcases hHcase with hcase | hcase
  · -- sub-case `M/4 ≤ H`
    have hprod : (M : ℝ) ^ 2 / 16 ≤ (H : ℝ) * θ := by
      have h1 : 0 ≤ ((H : ℝ) - (M : ℝ) / 4) * (θ - (M : ℝ) / 4) :=
        mul_nonneg (by linarith) (by linarith)
      have h2 : 0 ≤ (M : ℝ) / 4 * ((H : ℝ) - (M : ℝ) / 4) :=
        mul_nonneg (by positivity) (by linarith)
      have h3 : 0 ≤ (M : ℝ) / 4 * (θ - (M : ℝ) / 4) :=
        mul_nonneg (by positivity) (by linarith)
      nlinarith [h1, h2, h3]
    have hA' : 2 * (M : ℝ) ^ 2 / (H : ℝ) ≤ 8 * (M : ℝ) := by
      apply (div_le_iff₀ hHpos).2
      have h1 : 8 * (M : ℝ) * ((M : ℝ) / 4) ≤ 8 * (M : ℝ) * (H : ℝ) :=
        mul_le_mul_of_nonneg_left hcase (by positivity)
      nlinarith
    have hB' : (512 * Real.pi * (M : ℝ) ^ 3 * (1 + Real.log (H : ℝ))) / ((H : ℝ) * θ)
        ≤ 8192 * Real.pi * ((M : ℝ) + (M : ℝ) * Real.log (2 * (M : ℝ))) := by
      have hc : (0 : ℝ) ≤ 8192 * Real.pi * ((M : ℝ) * (1 + Real.log (H : ℝ))) := by positivity
      apply (div_le_iff₀ (by positivity : 0 < (H : ℝ) * θ)).2
      calc 512 * Real.pi * (M : ℝ) ^ 3 * (1 + Real.log (H : ℝ))
          = 8192 * Real.pi * ((M : ℝ) * (1 + Real.log (H : ℝ))) * ((M : ℝ) ^ 2 / 16) := by ring
        _ ≤ 8192 * Real.pi * ((M : ℝ) * (1 + Real.log (H : ℝ))) * ((H : ℝ) * θ) :=
            mul_le_mul_of_nonneg_left hprod hc
        _ ≤ 8192 * Real.pi * ((M : ℝ) + (M : ℝ) * Real.log (2 * (M : ℝ))) * ((H : ℝ) * θ) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hMu (by positivity : (0 : ℝ) ≤ 8192 * Real.pi))
              (by positivity)
    have hfin : (8192 * Real.pi + 8) * ((M : ℝ) + θ + (M : ℝ) * Real.log (2 * (M : ℝ)))
        ≤ 40000 * ((M : ℝ) + θ + (M : ℝ) * Real.log (2 * (M : ℝ))) := by
      have hnonneg : 0 ≤ (M : ℝ) + θ + (M : ℝ) * Real.log (2 * (M : ℝ)) := by
        have hl : 0 ≤ Real.log (2 * (M : ℝ)) :=
          Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * M))
        exact add_nonneg (add_nonneg hMrpos.le hθpos.le) (mul_nonneg hMrpos.le hl)
      apply mul_le_mul_of_nonneg_right _ hnonneg
      nlinarith [Real.pi_lt_four]
    nlinarith
  · -- sub-case `π M²/(2θ) < H + 1`
    have hMsq : (M : ℝ) ^ 2 < 4 * θ * (H : ℝ) / Real.pi := by
      have h1 : Real.pi * (M : ℝ) ^ 2 / (2 * θ) < (H : ℝ) + 1 := hcase
      have h2 : 0 < 2 * θ := by positivity
      have h3 : Real.pi * (M : ℝ) ^ 2 < 2 * θ * ((H : ℝ) + 1) := by
        have h := (div_lt_iff₀ h2).mp h1
        nlinarith
      have hH1R : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH1
      have h4 : (H : ℝ) + 1 ≤ 2 * (H : ℝ) := by linarith
      have h5 : 2 * θ * ((H : ℝ) + 1) ≤ 2 * θ * (2 * (H : ℝ)) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
      apply (lt_div_iff₀ Real.pi_pos).mpr
      nlinarith
    have hA' : 2 * (M : ℝ) ^ 2 / (H : ℝ) ≤ 3 * θ := by
      apply (div_le_iff₀ hHpos).2
      have h1 : 2 * (M : ℝ) ^ 2 < 2 * (4 * θ * (H : ℝ) / Real.pi) := by linarith [hMsq]
      have hθH : (0 : ℝ) ≤ θ * (H : ℝ) := by positivity
      have hpi8 : (8 : ℝ) ≤ 3 * Real.pi := by nlinarith [Real.pi_gt_three]
      have hmul : 8 * θ * (H : ℝ) ≤ (3 * Real.pi) * (θ * (H : ℝ)) := by
        nlinarith [mul_le_mul_of_nonneg_right hpi8 hθH]
      have h2 : 2 * (4 * θ * (H : ℝ) / Real.pi) ≤ 3 * θ * (H : ℝ) := by
        have hr : 2 * (4 * θ * (H : ℝ) / Real.pi) = (2 * (4 * θ * (H : ℝ))) / Real.pi := by ring
        rw [hr]
        apply (div_le_iff₀ Real.pi_pos).2
        nlinarith [hmul]
      linarith
    have hB' : (512 * Real.pi * (M : ℝ) ^ 3 * (1 + Real.log (H : ℝ))) / ((H : ℝ) * θ)
        ≤ 2048 * ((M : ℝ) + (M : ℝ) * Real.log (2 * (M : ℝ))) := by
      apply (div_le_iff₀ (by positivity : 0 < (H : ℝ) * θ)).2
      have h1 : 512 * Real.pi * (M : ℝ) ^ 3 * (1 + Real.log (H : ℝ))
          ≤ 512 * Real.pi * (M : ℝ) * (1 + Real.log (H : ℝ)) * (4 * θ * (H : ℝ) / Real.pi) := by
        have hsq : (M : ℝ) ^ 2 ≤ 4 * θ * (H : ℝ) / Real.pi := le_of_lt hMsq
        have hnon : 0 ≤ 512 * Real.pi * (M : ℝ) * (1 + Real.log (H : ℝ)) := by positivity
        have hmul := mul_le_mul_of_nonneg_left hsq hnon
        nlinarith
      have h2 : 512 * Real.pi * (M : ℝ) * (1 + Real.log (H : ℝ)) * (4 * θ * (H : ℝ) / Real.pi)
          = 2048 * ((M : ℝ) * (1 + Real.log (H : ℝ))) * ((H : ℝ) * θ) := by
        field_simp [Real.pi_ne_zero] <;> ring
      calc 512 * Real.pi * (M : ℝ) ^ 3 * (1 + Real.log (H : ℝ))
          ≤ 512 * Real.pi * (M : ℝ) * (1 + Real.log (H : ℝ)) * (4 * θ * (H : ℝ) / Real.pi) := h1
        _ = 2048 * ((M : ℝ) * (1 + Real.log (H : ℝ))) * ((H : ℝ) * θ) := h2
        _ ≤ 2048 * ((M : ℝ) + (M : ℝ) * Real.log (2 * (M : ℝ))) * ((H : ℝ) * θ) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hMu (by positivity : (0 : ℝ) ≤ 2048)) (by positivity)
    nlinarith

/-! ### Main theorem -/

/-- Trivial bound for a sum of integer-phase exponentials over `(A, B]`. -/
lemma norm_sum_intPhase_le (θ : ℝ) (A B : ℕ) :
    ‖∑ n ∈ Finset.Ioc A B, expPhase (logPhase (-θ) 0 n)‖ ≤ ((B - A : ℕ) : ℝ) := by
  calc ‖∑ n ∈ Finset.Ioc A B, expPhase (logPhase (-θ) 0 n)‖
      ≤ ∑ n ∈ Finset.Ioc A B, ‖expPhase (logPhase (-θ) 0 n)‖ := norm_sum_le _ _
    _ = ∑ _n ∈ Finset.Ioc A B, (1 : ℝ) := by
          refine Finset.sum_congr rfl ?_
          intro n _
          exact norm_expPhase _
    _ = ((B - A : ℕ) : ℝ) := by
          rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]

/-- **Blockwise van der Corput bound** for `∑_{A < n ≤ B} n^{iθ}` on half-dyadic blocks. -/
theorem integer_vdc_block : IntegerVdCBlockStatement := by
  refine ⟨1000, by norm_num, ?_⟩
  intro θ A B hθ hA h2A hB2A
  have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hBpos : (0 : ℝ) < (B : ℝ) := by
    have hb : 0 < B := by omega
    exact_mod_cast hb
  have hθpos : (0 : ℝ) < θ := by linarith
  have hMrpos : (0 : ℝ) < ((B - A : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < B - A)
  have hB2M : (B : ℝ) ≤ 2 * ((B - A : ℕ) : ℝ) := by exact_mod_cast (by omega : B ≤ 2 * (B - A))
  constructor
  · -- slow case `2θ ≤ A`
    intro hslow
    have hKL := KLPhase_intPhase_slow hθ hA h2A hslow
    have hb := kusmin_landau (logPhase (-θ) 0) A B _ hKL
    rw [int_sum_eq]
    calc ‖∑ n ∈ Finset.Ioc A B, expPhase (logPhase (-θ) 0 n)‖
        ≤ 16 / (θ / (2 * Real.pi * (B : ℝ))) := hb
      _ = 32 * Real.pi * (B : ℝ) / θ := by
          field_simp [Real.pi_ne_zero, ne_of_gt hθpos, ne_of_gt hBpos] <;> ring
      _ ≤ 32 * Real.pi * (2 * ((B - A : ℕ) : ℝ)) / θ := by
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hB2M (by positivity : (0 : ℝ) ≤ 32 * Real.pi)) hθpos.le
      _ = (64 * Real.pi) * (((B - A : ℕ) : ℝ) / θ) := by ring
      _ ≤ 1000 * (((B - A : ℕ) : ℝ) / θ) := by
          apply mul_le_mul_of_nonneg_right _ (div_nonneg hMrpos.le hθpos.le)
          nlinarith [Real.pi_lt_four]
  · -- fast case `A < 2θ`
    intro hfast
    have htriv : ‖∑ n ∈ Finset.Ioc A B, expPhase (logPhase (-θ) 0 n)‖
        ≤ ((B - A : ℕ) : ℝ) :=
      norm_sum_intPhase_le θ A B
    by_cases hM2 : 2 ≤ B - A
    · -- the main case
      have hθ4 : ((B - A : ℕ) : ℝ) < 4 * θ := by
        have h1 : ((B - A : ℕ) : ℝ) ≤ (A : ℝ) + 1 := by
          exact_mod_cast (by omega : B - A ≤ A + 1)
        have h2 : (A : ℝ) < 2 * θ := hfast
        have h3 : (1 : ℝ) ≤ 2 * θ := by linarith
        linarith
      by_cases hsmall : Real.pi * ((B - A : ℕ) : ℝ) ^ 2 / (2 * θ) < 1
      · -- very fast phase: the trivial bound suffices
        have hMrθ : ((B - A : ℕ) : ℝ) ^ 2 < θ := by
          have h1 : Real.pi * ((B - A : ℕ) : ℝ) ^ 2 / (2 * θ) < 1 := hsmall
          have h2 : 0 < 2 * θ := by positivity
          have h3 : Real.pi * ((B - A : ℕ) : ℝ) ^ 2 < 2 * θ := (div_lt_one h2).mp h1
          nlinarith [Real.pi_gt_three]
        have hsqrt : ((B - A : ℕ) : ℝ) < Real.sqrt θ := by
          have h1 : Real.sqrt (((B - A : ℕ) : ℝ) ^ 2) < Real.sqrt θ :=
            Real.sqrt_lt_sqrt (sq_nonneg _) hMrθ
          rwa [Real.sqrt_sq hMrpos.le] at h1
        rw [int_sum_eq]
        calc ‖∑ n ∈ Finset.Ioc A B, expPhase (logPhase (-θ) 0 n)‖
            ≤ ((B - A : ℕ) : ℝ) := htriv
          _ ≤ 1000 * (Real.sqrt ((B - A : ℕ) : ℝ) + Real.sqrt θ
                + Real.sqrt (((B - A : ℕ) : ℝ) * Real.log (2 * ((B - A : ℕ) : ℝ)))) := by
              have h0 : (0 : ℝ) ≤ Real.sqrt ((B - A : ℕ) : ℝ) := Real.sqrt_nonneg _
              have h1 : (0 : ℝ) ≤
                  Real.sqrt (((B - A : ℕ) : ℝ) * Real.log (2 * ((B - A : ℕ) : ℝ))) :=
                Real.sqrt_nonneg _
              nlinarith
      · -- the genuine Weyl differencing case
        push_neg at hsmall
        have hY1 : 1 ≤ Nat.floor (Real.pi * ((B - A : ℕ) : ℝ) ^ 2 / (2 * θ)) := by
          apply Nat.le_floor
          exact_mod_cast hsmall
        have hX1 : 1 ≤ (B - A) / 2 := by omega
        have hH1 : 1 ≤ ((B - A) / 2) ⊓ Nat.floor (Real.pi * ((B - A : ℕ) : ℝ) ^ 2 / (2 * θ)) :=
          (Nat.le_min).2 ⟨hX1, hY1⟩
        have hHpi : ((((B - A) / 2) ⊓ Nat.floor (Real.pi * ((B - A : ℕ) : ℝ) ^ 2 / (2 * θ)) : ℕ) : ℝ)
            ≤ Real.pi * ((B - A : ℕ) : ℝ) ^ 2 / (2 * θ) := by
          have h1 : (((B - A) / 2) ⊓ Nat.floor (Real.pi * ((B - A : ℕ) : ℝ) ^ 2 / (2 * θ)) : ℕ)
              ≤ Nat.floor (Real.pi * ((B - A : ℕ) : ℝ) ^ 2 / (2 * θ)) := min_le_right _ _
          have h2 : (Nat.floor (Real.pi * ((B - A : ℕ) : ℝ) ^ 2 / (2 * θ)) : ℝ)
              ≤ Real.pi * ((B - A : ℕ) : ℝ) ^ 2 / (2 * θ) :=
            Nat.floor_le (by positivity)
          exact le_trans (by exact_mod_cast h1) h2
        have hHcase :
            (((B - A : ℕ) : ℝ) / 4
                ≤ ((((B - A) / 2) ⊓ Nat.floor (Real.pi * ((B - A : ℕ) : ℝ) ^ 2 / (2 * θ)) : ℕ) : ℝ))
            ∨ (Real.pi * ((B - A : ℕ) : ℝ) ^ 2 / (2 * θ)
                < ((((B - A) / 2) ⊓ Nat.floor (Real.pi * ((B - A : ℕ) : ℝ) ^ 2 / (2 * θ)) : ℕ) : ℝ) + 1) := by
          rcases Nat.le_total ((B - A) / 2)
              (Nat.floor (Real.pi * ((B - A : ℕ) : ℝ) ^ 2 / (2 * θ))) with h | h
          · left
            rw [Nat.min_eq_left h]
            have h4 : ((B - A : ℕ) : ℝ) ≤ 4 * (((B - A) / 2 : ℕ) : ℝ) := by
              exact_mod_cast (by omega : B - A ≤ 4 * ((B - A) / 2))
            nlinarith
          · right
            rw [Nat.min_eq_right h]
            have hlt := Nat.lt_succ_floor (Real.pi * ((B - A : ℕ) : ℝ) ^ 2 / (2 * θ))
            rw [Nat.succ_eq_add_one] at hlt
            push_cast at hlt
            exact hlt
        have hcore := fast_core θ A B (B - A)
          (((B - A) / 2) ⊓ Nat.floor (Real.pi * ((B - A : ℕ) : ℝ) ^ 2 / (2 * θ)))
          hθ (by omega) h2A hB2A hθ4 hH1 (min_le_left _ _) hHpi hHcase
        -- compare with the requested right-hand side
        have hRHS : ((B - A : ℕ) : ℝ) + θ + ((B - A : ℕ) : ℝ) * Real.log (2 * ((B - A : ℕ) : ℝ))
            ≤ (Real.sqrt ((B - A : ℕ) : ℝ) + Real.sqrt θ
                + Real.sqrt (((B - A : ℕ) : ℝ) * Real.log (2 * ((B - A : ℕ) : ℝ)))) ^ 2 := by
          have h1 : Real.sqrt ((B - A : ℕ) : ℝ) ^ 2 = ((B - A : ℕ) : ℝ) := Real.sq_sqrt hMrpos.le
          have h2 : Real.sqrt θ ^ 2 = θ := Real.sq_sqrt hθpos.le
          have hlog : 0 ≤ Real.log (2 * ((B - A : ℕ) : ℝ)) :=
            Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * (B - A)))
          have h3 : Real.sqrt (((B - A : ℕ) : ℝ) * Real.log (2 * ((B - A : ℕ) : ℝ))) ^ 2
              = ((B - A : ℕ) : ℝ) * Real.log (2 * ((B - A : ℕ) : ℝ)) :=
            Real.sq_sqrt (mul_nonneg hMrpos.le hlog)
          have ha : 0 ≤ Real.sqrt ((B - A : ℕ) : ℝ) := Real.sqrt_nonneg _
          have hb : 0 ≤ Real.sqrt θ := Real.sqrt_nonneg _
          have hc : 0 ≤ Real.sqrt (((B - A : ℕ) : ℝ) * Real.log (2 * ((B - A : ℕ) : ℝ))) :=
            Real.sqrt_nonneg _
          nlinarith [mul_nonneg ha hb, mul_nonneg ha hc, mul_nonneg hb hc]
        have hfinal : ‖∑ n ∈ Finset.Ioc A B, expPhase (logPhase (-θ) 0 n)‖
            ≤ 1000 * (Real.sqrt ((B - A : ℕ) : ℝ) + Real.sqrt θ
                + Real.sqrt (((B - A : ℕ) : ℝ) * Real.log (2 * ((B - A : ℕ) : ℝ)))) := by
          apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
          have h1 : ‖∑ n ∈ Finset.Ioc A B, expPhase (logPhase (-θ) 0 n)‖ ^ 2
              ≤ 40000 * (Real.sqrt ((B - A : ℕ) : ℝ) + Real.sqrt θ
                  + Real.sqrt (((B - A : ℕ) : ℝ) * Real.log (2 * ((B - A : ℕ) : ℝ)))) ^ 2 := by
            calc _ ≤ 40000 * (((B - A : ℕ) : ℝ) + θ
                    + ((B - A : ℕ) : ℝ) * Real.log (2 * ((B - A : ℕ) : ℝ))) := hcore
              _ ≤ 40000 * (Real.sqrt ((B - A : ℕ) : ℝ) + Real.sqrt θ
                    + Real.sqrt (((B - A : ℕ) : ℝ) * Real.log (2 * ((B - A : ℕ) : ℝ)))) ^ 2 :=
                  mul_le_mul_of_nonneg_left hRHS (by norm_num)
          have h2 : 40000 * (Real.sqrt ((B - A : ℕ) : ℝ) + Real.sqrt θ
                + Real.sqrt (((B - A : ℕ) : ℝ) * Real.log (2 * ((B - A : ℕ) : ℝ)))) ^ 2
              ≤ (1000 * (Real.sqrt ((B - A : ℕ) : ℝ) + Real.sqrt θ
                  + Real.sqrt (((B - A : ℕ) : ℝ) * Real.log (2 * ((B - A : ℕ) : ℝ))))) ^ 2 := by
            have hs : 0 ≤ (Real.sqrt ((B - A : ℕ) : ℝ) + Real.sqrt θ
                + Real.sqrt (((B - A : ℕ) : ℝ) * Real.log (2 * ((B - A : ℕ) : ℝ)))) := by positivity
            nlinarith [sq_nonneg (Real.sqrt ((B - A : ℕ) : ℝ) + Real.sqrt θ
                + Real.sqrt (((B - A : ℕ) : ℝ) * Real.log (2 * ((B - A : ℕ) : ℝ))))]
          linarith
        rw [int_sum_eq]
        exact hfinal
    · -- degenerate case `M = 1`
      have hMreq : ((B - A : ℕ) : ℝ) = 1 := by
        have hm : B - A = 1 := by omega
        rw [hm]
        norm_num
      rw [int_sum_eq]
      calc ‖∑ n ∈ Finset.Ioc A B, expPhase (logPhase (-θ) 0 n)‖
          ≤ ((B - A : ℕ) : ℝ) := htriv
        _ = 1 := hMreq
        _ ≤ 1000 * (Real.sqrt ((B - A : ℕ) : ℝ) + Real.sqrt θ
              + Real.sqrt (((B - A : ℕ) : ℝ) * Real.log (2 * ((B - A : ℕ) : ℝ)))) := by
            rw [hMreq]
            have h1 : (0 : ℝ) ≤ Real.sqrt θ := Real.sqrt_nonneg θ
            have h2 : (0 : ℝ) ≤ Real.sqrt (1 * Real.log (2 * (1 : ℝ))) := Real.sqrt_nonneg _
            have h3 : Real.sqrt (1 : ℝ) = 1 := by norm_num
            rw [h3]
            nlinarith

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare

end
