import Mathlib

/-!
# Core Statements for Tao's "The Erdős discrepancy problem" (`arXiv:1509.05363`)

Shared definitions and theorem statements aligned with:
- Terence Tao, *The Erdős discrepancy problem*, Discrete Analysis 2016:1 (`arXiv:1509.05363v6`)
- Terence Tao, *The logarithmically averaged Chowla and Elliott conjectures for two-point
  correlations*, `arXiv:1509.05422v4` (Theorem 1.3 = Theorem 1.9 of `arXiv:1509.05363`)

Convention: in Tao's paper, `ℕ = {1, 2, 3, ...}`. In Lean we index sequences on `ℕ` and uniformly
restrict hypotheses and sums to positive integers `n ≥ 1` (`Finset.Icc 1 n`), so values at `0` are
never read.
-/

noncomputable section

open scoped Classical BigOperators
open MeasureTheory

universe u

namespace ErdosDiscrepancy.Specs.Statements

/-- Unbounded discrepancy of a sequence `f : ℕ → H` along homogeneous arithmetic progressions
`{d, 2d, ..., nd}` (`n, d ≥ 1`), formalizing `sup_{n, d ∈ ℕ₊} ‖∑_{j=1}^n f(jd)‖_H = +∞`. -/
def UnboundedDiscrepancy {H : Type u} [NormedAddCommGroup H] (f : ℕ → H) : Prop :=
  ∀ C : ℝ, ∃ n d : ℕ, 1 ≤ n ∧ 1 ≤ d ∧ C < ‖∑ j ∈ Finset.Icc 1 n, f (j * d)‖

/-- Multiplicative function on positive integers (`g(1) = 1` and `g(mn) = g(m) g(n)` for coprime
`m, n ≥ 1`). -/
def IsMultiplicative (g : ℕ → ℂ) : Prop :=
  g 1 = 1 ∧ ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → Nat.Coprime m n → g (m * n) = g m * g n

/-- Completely multiplicative function on positive integers (`g(1) = 1` and `g(mn) = g(m) g(n)`
for all `m, n ≥ 1`). -/
def IsCompletelyMultiplicative (g : ℕ → ℂ) : Prop :=
  g 1 = 1 ∧ ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → g (m * n) = g m * g n

theorem IsCompletelyMultiplicative.isMultiplicative {g : ℕ → ℂ}
    (hg : IsCompletelyMultiplicative g) : IsMultiplicative g :=
  ⟨hg.1, fun m n hm hn _ => hg.2 m n hm hn⟩

/-- Evaluate `g : ℕ → ℂ` at an integer `k`, returning `0` when `k ≤ 0` so linear forms
`a * n + b` with negative `b` never access `g 0`. -/
def evalPos (g : ℕ → ℂ) (k : ℤ) : ℂ :=
  if 0 < k then g k.toNat else 0

theorem evalPos_natCast (g : ℕ → ℂ) {n : ℕ} (hn : 1 ≤ n) :
    evalPos g (n : ℤ) = g n := by
  have hpos : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn
  simp [evalPos, hpos]

/-- Squared pretentious distance up to `X` between `g` and `p ↦ χ(p) p^{it}`:
`∑_{p ≤ X} (1 - Re(g(p) * conj(χ(p)) * p^{-it})) / p`.
Matches equations (1.1), (1.3), and (4.1) of `arXiv:1509.05363`. -/
def pretentiousDist (g : ℕ → ℂ) {q : ℕ} (χ : DirichletCharacter ℂ q) (t X : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 2 ⌊X⌋₊).filter Nat.Prime,
    (1 - (g p * starRingEnd ℂ (χ (p : ZMod q)) * (p : ℂ) ^ (-(t : ℂ) * Complex.I)).re) / (p : ℝ)

theorem dirichletChar_norm_le_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (a : ZMod q) :
    ‖χ a‖ ≤ 1 := by
  by_cases ha : IsUnit a
  · obtain ⟨u, rfl⟩ := ha
    have hpow : ‖χ (u : ZMod q)‖ ^ Fintype.card (ZMod q)ˣ = 1 := by
      rw [← norm_pow, ← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one,
        map_one, norm_one]
    by_contra hgt
    push_neg at hgt
    exact (one_lt_pow₀ hgt Fintype.card_ne_zero).ne' hpow
  · rw [MulChar.map_nonunit χ ha, norm_zero]
    exact zero_le_one

theorem pretentiousDist_nonneg {g : ℕ → ℂ} (hg : ∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ 1)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t X : ℝ) :
    0 ≤ pretentiousDist g χ t X := by
  refine Finset.sum_nonneg fun p hp => ?_
  have hpPrime : p.Prime := (Finset.mem_filter.mp hp).2
  have hpPos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpPrime.pos
  refine div_nonneg ?_ hpPos.le
  have hpow : ‖(p : ℂ) ^ (-(t : ℂ) * Complex.I)‖ = 1 := by
    have hpNe : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpPrime.ne_zero
    rw [Complex.cpow_def_of_ne_zero hpNe, ← Complex.ofReal_natCast,
      ← Complex.ofReal_log hpPos.le, Complex.norm_eq_abs, Complex.abs_exp]
    have hre0 : ∀ r : ℝ, ((r : ℂ) * (-(t : ℂ) * Complex.I)).re = 0 := fun r => by
      simp [Complex.mul_re]
    rw [hre0, Real.exp_zero]
  have hre :
      (g p * starRingEnd ℂ (χ (p : ZMod q)) * (p : ℂ) ^ (-(t : ℂ) * Complex.I)).re ≤ 1 := by
    calc
      (g p * starRingEnd ℂ (χ (p : ZMod q)) * (p : ℂ) ^ (-(t : ℂ) * Complex.I)).re
          ≤ ‖g p * starRingEnd ℂ (χ (p : ZMod q)) * (p : ℂ) ^ (-(t : ℂ) * Complex.I)‖ := by
            rw [Complex.norm_eq_abs]
            exact (le_abs_self _).trans (Complex.abs_re_le_abs _)
      _ = ‖g p‖ * ‖χ (p : ZMod q)‖ * ‖(p : ℂ) ^ (-(t : ℂ) * Complex.I)‖ := by
            simp [norm_mul]
      _ ≤ 1 * 1 * 1 := by
            rw [hpow]
            have hgp : ‖g p‖ ≤ 1 := hg p hpPrime.one_le
            have hχ : ‖χ (p : ZMod q)‖ ≤ 1 := dirichletChar_norm_le_one χ _
            have h0 : 0 ≤ ‖χ (p : ZMod q)‖ := norm_nonneg _
            nlinarith
      _ = 1 := by norm_num
  linarith

theorem pretentiousDist_one_trivial (X : ℝ) :
    pretentiousDist (fun _ => 1) (1 : DirichletCharacter ℂ 1) 0 X = 0 := by
  refine Finset.sum_eq_zero fun p _ => ?_
  have h1 : (p : ZMod 1) = 1 := Subsingleton.elim _ _
  simp [h1]

/-- Theorem 1.1 (`\ref{hilbert}`, vector-valued Erdős discrepancy problem):
for every real or complex Hilbert space `H` and every `f : ℕ → H` with `‖f n‖ = 1` for all
`n ≥ 1`, the discrepancy of `f` is infinite. -/
def HilbertDiscrepancyStatement.{v} : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (H : Type v) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] (f : ℕ → H),
    (∀ n : ℕ, 1 ≤ n → ‖f n‖ = 1) → UnboundedDiscrepancy f

/-- Corollary 1.2 (`\ref{edp}`, original Erdős discrepancy problem):
every sequence `f : ℕ → ℤ` taking values in `{-1, +1}` on `n ≥ 1` has infinite discrepancy. -/
def OriginalDiscrepancyStatement : Prop :=
  ∀ f : ℕ → ℤ, (∀ n : ℕ, 1 ≤ n → f n = -1 ∨ f n = 1) →
    ∀ C : ℕ, ∃ n d : ℕ, 1 ≤ n ∧ 1 ≤ d ∧ C < (∑ j ∈ Finset.Icc 1 n, f (j * d)).natAbs

/-- Theorem 1.8 (`\ref{mes}`, measure-theoretic formulation of Theorem 1.7 `\ref{vec}`):
for every probability space `(Ω, μ)` and every measurable `g : Ω → ℕ → ℂ` taking values on `S¹`
on `n ≥ 1` such that `g ω` is completely multiplicative for `μ`-a.e. `ω`, the `L²` partial sums
are unbounded. -/
def MeasureTheoreticDiscrepancyStatement.{v} : Prop :=
  ∀ (Ω : Type v) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (g : Ω → ℕ → ℂ),
    (∀ n : ℕ, 1 ≤ n → Measurable (fun ω => g ω n)) →
    (∀ ω : Ω, ∀ n : ℕ, 1 ≤ n → ‖g ω n‖ = 1) →
    (∀ᵐ ω ∂μ, IsCompletelyMultiplicative (g ω)) →
    ∀ C : ℝ, ∃ n : ℕ, 1 ≤ n ∧
      C < ∫ ω, ‖∑ j ∈ Finset.Icc 1 n, g ω j‖ ^ 2 ∂μ

/-- Theorem 1.9 (`\ref{elliott}`, logarithmically averaged nonasymptotic Elliott conjecture;
Tao `arXiv:1509.05422`, Theorem 1.3). -/
def LogAveragedElliottStatement : Prop :=
  ∀ (a₁ a₂ : ℕ), 1 ≤ a₁ → 1 ≤ a₂ →
  ∀ (b₁ b₂ : ℤ), (a₁ : ℤ) * b₂ - (a₂ : ℤ) * b₁ ≠ 0 →
  ∀ (ε : ℝ), 0 < ε →
    ∃ A : ℝ, 1 < A ∧
      ∀ (x ω : ℝ), A ≤ ω → ω ≤ x →
      ∀ (g₁ g₂ : ℕ → ℂ),
        IsMultiplicative g₁ → IsMultiplicative g₂ →
        (∀ n : ℕ, 1 ≤ n → ‖g₁ n‖ ≤ 1) → (∀ n : ℕ, 1 ≤ n → ‖g₂ n‖ ≤ 1) →
        (∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ A →
          ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ A * x →
            A ≤ pretentiousDist g₁ χ t x) →
        ‖∑ n ∈ Finset.Ioc ⌊x / ω⌋₊ ⌊x⌋₊,
            evalPos g₁ ((a₁ : ℤ) * (n : ℤ) + b₁) *
            evalPos g₂ ((a₂ : ℤ) * (n : ℤ) + b₂) / (n : ℂ)‖ ≤
          ε * Real.log ω

/-- Proposition 1.10 (`\ref{star}`, van der Corput argument, Section 3):
a stochastic completely multiplicative `S¹`-valued function with uniformly bounded `L²` partial
sums pretends to be a modulated Dirichlet character of period `q ≤ A` and frequency `|t| ≤ A * X`
with probability at least `1 - ε` (logically equivalent to `1 - O(ε)`). -/
def VanDerCorputPretentiousStatement.{v} : Prop :=
  ∀ (C ε : ℝ), 0 < C → 0 < ε →
    ∃ (A X₀ : ℝ), 1 ≤ A ∧ 1 ≤ X₀ ∧
      ∀ (Ω : Type v) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (g : Ω → ℕ → ℂ),
        (∀ n : ℕ, 1 ≤ n → Measurable (fun ω => g ω n)) →
        (∀ ω : Ω, ∀ n : ℕ, 1 ≤ n → ‖g ω n‖ = 1) →
        (∀ᵐ ω ∂μ, IsCompletelyMultiplicative (g ω)) →
        (∀ n : ℕ, 1 ≤ n → ∫ ω, ‖∑ j ∈ Finset.Icc 1 n, g ω j‖ ^ 2 ∂μ ≤ C ^ 2) →
        ∀ (X : ℝ), X₀ ≤ X →
          ∃ E : Set Ω, MeasurableSet E ∧ μ Eᶜ ≤ ENNReal.ofReal ε ∧
            ∀ ω ∈ E, ∃ (q : ℕ) (_ : NeZero q) (χ : DirichletCharacter ℂ q) (t : ℝ),
              (q : ℝ) ≤ A ∧ |t| ≤ A * X ∧ pretentiousDist (g ω) χ t X ≤ A

/-- Remark 3.1 (`\ref{gil}`, deterministic unit-modulus multiplicative variant of Proposition 1.10,
used in Section 5 for Theorem 5.1). -/
def MultiplicativeVanDerCorputStatement : Prop :=
  ∀ (C : ℝ), 0 < C →
    ∃ (A X₀ : ℝ), 1 ≤ A ∧ 1 ≤ X₀ ∧
      ∀ (g : ℕ → ℂ),
        IsMultiplicative g →
        (∀ n : ℕ, 1 ≤ n → ‖g n‖ = 1) →
        (∀ n : ℕ, 1 ≤ n → ‖∑ j ∈ Finset.Icc 1 n, g j‖ ≤ C) →
        ∀ (X : ℝ), X₀ ≤ X →
          ∃ (q : ℕ) (_ : NeZero q) (χ : DirichletCharacter ℂ q) (t : ℝ),
            (q : ℝ) ≤ A ∧ |t| ≤ A * X ∧ pretentiousDist g χ t X ≤ A

/-- Theorem 5.1 (Section 5 `\ref{sumsec}`, sums of multiplicative functions):
every multiplicative function `f : ℕ → ℤ` taking values in `{-1, +1}` on `n ≥ 1` with uniformly
bounded partial sums satisfies `f (2 ^ j) = -1` for all `j ≥ 1` and `∑_p (1 - f p) / p < ∞`. -/
def BoundedMultiplicativeSumsStatement : Prop :=
  ∀ f : ℕ → ℤ,
    (∀ n : ℕ, 1 ≤ n → f n = -1 ∨ f n = 1) →
    (f 1 = 1 ∧ ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → Nat.Coprime m n → f (m * n) = f m * f n) →
    (∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → |(∑ j ∈ Finset.Icc 1 n, (f j : ℝ))| ≤ C) →
    (∀ j : ℕ, 1 ≤ j → f (2 ^ j) = -1) ∧
      Summable (fun p : ℕ => if p.Prime then (1 - (f p : ℝ)) / (p : ℝ) else 0)

end ErdosDiscrepancy.Specs.Statements
