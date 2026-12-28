import Mathlib
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare.Defs

/-!
# MR §4 Lemma 7: derivative energy inequality

This module proves `mrDirPoly_norm_sq_deriv_bound`: for any finite Dirichlet
polynomial `A(t) = mrDirPoly a N t` and any `L > 0`, the real-valued function
`t ↦ ‖A(t)‖²` is differentiable at every `x : ℝ` with derivative `d` satisfying
`|d| ≤ L * ‖A(x)‖² + L⁻¹ * ‖A'(x)‖²`, where `A'(t)` is `mrDirPoly` with
coefficients `a n * (i log n)`.
-/

noncomputable section

open scoped BigOperators

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare

private lemma hasDerivAt_mrDirPoly_term (a : ℕ → ℂ) (n : ℕ) (x : ℝ) :
    HasDerivAt
      (fun t : ℝ => a n * Complex.exp ((t : ℂ) * (Real.log (n : ℝ) : ℂ) * Complex.I))
      (a n * ((Real.log (n : ℝ) : ℂ) * Complex.I) *
        Complex.exp ((x : ℂ) * (Real.log (n : ℝ) : ℂ) * Complex.I)) x := by
  have hlin :
      HasDerivAt (fun t : ℝ => (t : ℂ) * (Real.log (n : ℝ) : ℂ) * Complex.I)
        ((1 : ℂ) * (Real.log (n : ℝ) : ℂ) * Complex.I) x :=
    ((Complex.ofRealCLM.hasDerivAt.mul_const (Real.log (n : ℝ) : ℂ)).mul_const Complex.I)
  have hexp :
      HasDerivAt
        (fun t : ℝ => Complex.exp ((t : ℂ) * (Real.log (n : ℝ) : ℂ) * Complex.I))
        (Complex.exp ((x : ℂ) * (Real.log (n : ℝ) : ℂ) * Complex.I) *
          ((1 : ℂ) * (Real.log (n : ℝ) : ℂ) * Complex.I)) x :=
    hlin.cexp
  have hmul := hexp.const_mul (a n)
  convert hmul using 1
  ring

/-- Derivative of `mrDirPoly a N t` with respect to `t : ℝ`. -/
lemma hasDerivAt_mrDirPoly (a : ℕ → ℂ) (N : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => mrDirPoly a N t)
      (mrDirPoly (fun n => a n * ((Real.log (n : ℝ) : ℂ) * Complex.I)) N x) x := by
  simpa [mrDirPoly] using
    HasDerivAt.sum (u := Finset.Icc 1 N) fun n _ => hasDerivAt_mrDirPoly_term a n x

/-- **MR §4 Lemma 7 (derivative energy inequality)**: for `L > 0`, the squared norm
of a Dirichlet polynomial `A(t) = mrDirPoly a N t` satisfies
`|(d/dt) ‖A(t)‖²| ≤ L ‖A(t)‖² + L⁻¹ ‖A'(t)‖²`. -/
theorem mrDirPoly_norm_sq_deriv_bound (a : ℕ → ℂ) (N : ℕ) (L : ℝ)
    (hL : 0 < L) (x : ℝ) :
    ∃ d : ℝ, HasDerivAt (fun t => ‖mrDirPoly a N t‖ ^ 2) d x ∧
      |d| ≤ L * ‖mrDirPoly a N x‖ ^ 2 +
        L⁻¹ * ‖mrDirPoly (fun n => a n * ((Real.log (n : ℝ) : ℂ) * Complex.I)) N x‖ ^ 2 := by
  set A : ℂ := mrDirPoly a N x
  set A' : ℂ := mrDirPoly (fun n => a n * ((Real.log (n : ℝ) : ℂ) * Complex.I)) N x
  have hA : HasDerivAt (fun t : ℝ => mrDirPoly a N t) A' x :=
    hasDerivAt_mrDirPoly a N x
  have hre : HasDerivAt (fun t : ℝ => (mrDirPoly a N t).re) A'.re x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hA
  have him : HasDerivAt (fun t : ℝ => (mrDirPoly a N t).im) A'.im x :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hA
  have hsum :
      HasDerivAt
        (fun t : ℝ => (mrDirPoly a N t).re ^ 2 + (mrDirPoly a N t).im ^ 2)
        (2 * A.re ^ (2 - 1) * A'.re + 2 * A.im ^ (2 - 1) * A'.im) x :=
    (hre.pow 2).add (him.pow 2)
  have hnorm :
      HasDerivAt (fun t : ℝ => ‖mrDirPoly a N t‖ ^ 2)
        (2 * (A.re * A'.re + A.im * A'.im)) x := by
    have hfun :
        (fun t : ℝ => ‖mrDirPoly a N t‖ ^ 2) =
          (fun t : ℝ => (mrDirPoly a N t).re ^ 2 + (mrDirPoly a N t).im ^ 2) := by
      funext t
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    rw [hfun]
    convert hsum using 1
    ring
  refine ⟨2 * (A.re * A'.re + A.im * A'.im), hnorm, ?_⟩
  have hA_sq : ‖A‖ ^ 2 = A.re ^ 2 + A.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hA'_sq : ‖A'‖ ^ 2 = A'.re ^ 2 + A'.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [hA_sq, hA'_sq, abs_le]
  have hpos1 : 0 ≤ L⁻¹ * ((L * A.re - A'.re) ^ 2 + (L * A.im - A'.im) ^ 2) := by
    positivity
  have hpos2 : 0 ≤ L⁻¹ * ((L * A.re + A'.re) ^ 2 + (L * A.im + A'.im) ^ 2) := by
    positivity
  have heq1 :
      L * (A.re ^ 2 + A.im ^ 2) + L⁻¹ * (A'.re ^ 2 + A'.im ^ 2) -
          2 * (A.re * A'.re + A.im * A'.im) =
        L⁻¹ * ((L * A.re - A'.re) ^ 2 + (L * A.im - A'.im) ^ 2) := by
    field_simp [hL.ne']
    ring
  have heq2 :
      L * (A.re ^ 2 + A.im ^ 2) + L⁻¹ * (A'.re ^ 2 + A'.im ^ 2) +
          2 * (A.re * A'.re + A.im * A'.im) =
        L⁻¹ * ((L * A.re + A'.re) ^ 2 + (L * A.im + A'.im) ^ 2) := by
    field_simp [hL.ne']
    ring
  constructor <;> linarith

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare
