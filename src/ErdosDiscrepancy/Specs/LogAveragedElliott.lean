import Mathlib
import ErdosDiscrepancy.Specs.Statements

/-!
# Intermediate statements for Theorem 1.9 (logarithmically averaged Elliott conjecture)

This file records the intermediate objects and statements used in the proof of Theorem 1.3 of
Terence Tao, *The logarithmically averaged Chowla and Elliott conjectures for two-point
correlations*, `arXiv:1509.05422v4` (which is Theorem 1.9, `\ref{elliott}`, of
*The Erdős discrepancy problem*, `arXiv:1509.05363`).

All numbering (2.1)-(2.4), (2.5)-(2.11), (3.1)-(3.21), Lemmas 2.5, 3.2, 3.3, 3.5, 3.6, 3.7,
Propositions 2.1, 2.2, 2.4, 2.6 refers to `arXiv:1509.05422v4`.
-/

noncomputable section

open scoped Classical BigOperators
open ErdosDiscrepancy.Specs.Statements

namespace ErdosDiscrepancy.Specs.LogAveragedElliott

/-- The additive character `e(α) := exp(2πiα)` (`arXiv:1509.05422`, §1.1). -/
def stdExp (α : ℝ) : ℂ := Complex.exp (((2 * Real.pi * α : ℝ) : ℂ) * Complex.I)

/-- Total logarithmic mass `∑_{x/ω < n ≤ x} 1/n`. -/
def harmonicMass (x ω : ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc ⌊x / ω⌋₊ ⌊x⌋₊, (1 : ℝ) / (n : ℝ)

/-- The logarithmic probability distribution on `{n ∈ ℕ : x/ω < n ≤ x}` (weights
proportional to `1/n`, `arXiv:1509.05422`, §2 after (2.6)): `logExpect x ω X` is
`E[X(n)]`. -/
def logExpect (x ω : ℝ) (X : ℕ → ℂ) : ℂ :=
  (∑ n ∈ Finset.Ioc ⌊x / ω⌋₊ ⌊x⌋₊, X n / (n : ℂ)) / (harmonicMass x ω : ℂ)

/-- Theorem 1.3 of `arXiv:1509.05422` for `S¹`-valued *multiplicative* functions
(the case to which Proposition 2.1 reduces the general statement). -/
def ElliottUnitStatement : Prop :=
  ∀ (a₁ a₂ : ℕ), 1 ≤ a₁ → 1 ≤ a₂ →
  ∀ (b₁ b₂ : ℤ), (a₁ : ℤ) * b₂ - (a₂ : ℤ) * b₁ ≠ 0 →
  ∀ (ε : ℝ), 0 < ε →
    ∃ A : ℝ, 1 < A ∧
      ∀ (x ω : ℝ), A ≤ ω → ω ≤ x →
      ∀ (g₁ g₂ : ℕ → ℂ),
        IsMultiplicative g₁ → IsMultiplicative g₂ →
        (∀ n : ℕ, 1 ≤ n → ‖g₁ n‖ = 1) → (∀ n : ℕ, 1 ≤ n → ‖g₂ n‖ = 1) →
        (∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ A →
          ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ A * x →
            A ≤ pretentiousDist g₁ χ t x) →
        ‖∑ n ∈ Finset.Ioc ⌊x / ω⌋₊ ⌊x⌋₊,
            evalPos g₁ ((a₁ : ℤ) * (n : ℤ) + b₁) *
            evalPos g₂ ((a₂ : ℤ) * (n : ℤ) + b₂) / (n : ℂ)‖ ≤
          ε * Real.log ω

/-- Theorem 1.3 of `arXiv:1509.05422` for `S¹`-valued *completely multiplicative*
functions (the case to which Proposition 2.2 reduces `ElliottUnitStatement`). -/
def ElliottCompletelyMultiplicativeStatement : Prop :=
  ∀ (a₁ a₂ : ℕ), 1 ≤ a₁ → 1 ≤ a₂ →
  ∀ (b₁ b₂ : ℤ), (a₁ : ℤ) * b₂ - (a₂ : ℤ) * b₁ ≠ 0 →
  ∀ (ε : ℝ), 0 < ε →
    ∃ A : ℝ, 1 < A ∧
      ∀ (x ω : ℝ), A ≤ ω → ω ≤ x →
      ∀ (g₁ g₂ : ℕ → ℂ),
        IsCompletelyMultiplicative g₁ → IsCompletelyMultiplicative g₂ →
        (∀ n : ℕ, 1 ≤ n → ‖g₁ n‖ = 1) → (∀ n : ℕ, 1 ≤ n → ‖g₂ n‖ = 1) →
        (∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ A →
          ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ A * x →
            A ≤ pretentiousDist g₁ χ t x) →
        ‖∑ n ∈ Finset.Ioc ⌊x / ω⌋₊ ⌊x⌋₊,
            evalPos g₁ ((a₁ : ℤ) * (n : ℤ) + b₁) *
            evalPos g₂ ((a₂ : ℤ) * (n : ℤ) + b₂) / (n : ℂ)‖ ≤
          ε * Real.log ω

/-- Theorem 2.3 of `arXiv:1509.05422`: the normalised completely multiplicative case
`a₁ = a₂ = a`, `b₁ = b`, `b₂ = b + h` with `h ≠ 0`, and `ω ≤ x / log x`. -/
def Theorem23Statement : Prop :=
  ∀ (a : ℕ), 1 ≤ a → ∀ (b h : ℤ), h ≠ 0 → ∀ (ε : ℝ), 0 < ε →
    ∃ A : ℝ, 1 < A ∧
      ∀ (x ω : ℝ), A ≤ ω → ω ≤ x → ω ≤ x / Real.log x →
      ∀ (g₁ g₂ : ℕ → ℂ),
        IsCompletelyMultiplicative g₁ → IsCompletelyMultiplicative g₂ →
        (∀ n : ℕ, 1 ≤ n → ‖g₁ n‖ = 1) → (∀ n : ℕ, 1 ≤ n → ‖g₂ n‖ = 1) →
        (∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ A →
          ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ A * x →
            A ≤ pretentiousDist g₁ χ t x) →
        ‖∑ n ∈ Finset.Ioc ⌊x / ω⌋₊ ⌊x⌋₊,
            evalPos g₁ ((a : ℤ) * (n : ℤ) + b) *
            evalPos g₂ ((a : ℤ) * (n : ℤ) + b + h) / (n : ℂ)‖ ≤
          ε * Real.log ω

/-- Data of the proof by contradiction of Theorem 2.3 (`arXiv:1509.05422`, (2.2)-(2.4)):
the parameters `a, b, h, ε, H_-, H_+, A, x, ω` and the functions `g₁, g₂`. -/
structure Setup where
  a : ℕ
  b : ℤ
  h : ℤ
  ε : ℝ
  Hm : ℝ
  Hp : ℝ
  A : ℝ
  x : ℝ
  ω : ℝ
  g₁ : ℕ → ℂ
  g₂ : ℕ → ℂ

/-- `D.Valid` holds when `D` satisfies the hypotheses of Theorem 2.3 together with the
failure (2.4) of its conclusion, i.e. (2.2), (2.3), (2.4) of `arXiv:1509.05422`:
`a ≥ 1`, `h ≠ 0`, `ε > 0`, `1 ≤ H_- ≤ H_+`, `1 < A ≤ ω ≤ x`, `ω ≤ x/log x`,
`g₁, g₂` completely multiplicative and unimodular on `n ≥ 1`, `g₁` non-pretentious
at scale `A` (2.3), and `|∑_{x/ω < n ≤ x} g₁(an+b) g₂(an+b+h)/n| > ε log ω` (2.4). -/
def Setup.Valid (D : Setup) : Prop :=
  1 ≤ D.a ∧ D.h ≠ 0 ∧ 0 < D.ε ∧ 1 ≤ D.Hm ∧ D.Hm ≤ D.Hp ∧ 1 < D.A ∧
    D.A ≤ D.ω ∧ D.ω ≤ D.x ∧ D.ω ≤ D.x / Real.log D.x ∧
    IsCompletelyMultiplicative D.g₁ ∧ IsCompletelyMultiplicative D.g₂ ∧
    (∀ n : ℕ, 1 ≤ n → ‖D.g₁ n‖ = 1) ∧ (∀ n : ℕ, 1 ≤ n → ‖D.g₂ n‖ = 1) ∧
    (∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ D.A →
      ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ D.A * D.x →
        D.A ≤ pretentiousDist D.g₁ χ t D.x) ∧
    D.ε * Real.log D.ω <
      ‖∑ n ∈ Finset.Ioc ⌊D.x / D.ω⌋₊ ⌊D.x⌋₊,
        evalPos D.g₁ ((D.a : ℤ) * (n : ℤ) + D.b) *
        evalPos D.g₂ ((D.a : ℤ) * (n : ℤ) + D.b + D.h) / (n : ℂ)‖


/-- The support `{x/ω < n ≤ x}` of the logarithmic distribution. -/
def logSupport (x ω : ℝ) : Finset ℕ := Finset.Ioc ⌊x / ω⌋₊ ⌊x⌋₊

/-- The logarithmic weight `w(n) = 1/n`. -/
def logWeight (n : ℕ) : ℝ := (1 : ℝ) / (n : ℝ)

/-- Proposition 2.4 of `arXiv:1509.05422` (control of short sums of the modulated
multiplicative function `g₁`), in the `o_{H_- → ∞}` form (2.6) used in the sequel: for every
`δ > 0`, once `H_-` is large enough, and then `A` large enough in terms of `H_+`,
`sup_α ∑_{x/ω<n≤x} (1/(Hn)) |∑_{j=1}^H g₁(n+j) e(jα)| ≤ δ log ω` for all `H ∈ [H_-, H_+]`. -/
def Prop24Statement : Prop :=
  ∀ (a : ℕ) (b h : ℤ) (ε : ℝ), 1 ≤ a → h ≠ 0 → 0 < ε →
    ∀ δ : ℝ, 0 < δ →
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧
    ∀ Hm : ℝ, H₀ ≤ Hm →
    ∀ Hp : ℝ, Hm ≤ Hp →
      ∃ A₀ : ℝ, 1 < A₀ ∧
        ∀ A : ℝ, A₀ ≤ A →
        ∀ (x ω : ℝ) (g₁ : ℕ → ℂ),
          A ≤ ω → ω ≤ x → ω ≤ x / Real.log x →
          IsCompletelyMultiplicative g₁ →
          (∀ n : ℕ, 1 ≤ n → ‖g₁ n‖ = 1) →
          (∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ A →
            ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ A * x →
              A ≤ pretentiousDist g₁ χ t x) →
          ∀ (H : ℕ), Hm ≤ (H : ℝ) → (H : ℝ) ≤ Hp → ∀ α : ℝ,
            ∑ n ∈ logSupport x ω,
                (1 / ((H : ℝ) * (n : ℝ))) *
                  ‖∑ j ∈ Finset.Icc 1 H, g₁ (n + j) * stdExp ((j : ℝ) * α)‖
              ≤ δ * Real.log ω

/-- Lemma 2.5 of `arXiv:1509.05422` (approximate affine invariance of the logarithmic
distribution): for `1 ≤ q ≤ H_+` and `|r| ≤ H_+`,
`E[X(n) 1_{n ≡ r mod q}] = (1/q) E[X(qn + r)] + o_{A→∞}(1)` for every bounded `X`. -/
def ApproxAffineInvarianceStatement : Prop :=
  ∀ (Hp : ℝ), 1 ≤ Hp →
    ∀ δ : ℝ, 0 < δ →
      ∃ A₀ : ℝ, 1 < A₀ ∧
        ∀ A : ℝ, A₀ ≤ A →
        ∀ (x ω : ℝ), A ≤ ω → ω ≤ x →
        ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ Hp →
        ∀ (r : ℤ), |(r : ℝ)| ≤ Hp →
        ∀ (X : ℕ → ℂ), (∀ n : ℕ, 1 ≤ n → ‖X n‖ ≤ 1) →
          ‖logExpect x ω (fun n => if Int.ModEq (q : ℤ) (n : ℤ) r then X n else 0) -
              (1 / (q : ℂ)) *
                logExpect x ω (fun n => evalPos X ((q : ℤ) * (n : ℤ) + r))‖ ≤ δ



/-- The set `P_H` of primes in `[ε² H / 2, ε² H]` of `arXiv:1509.05422`, Proposition 2.6. -/
def primesPH (ε : ℝ) (H : ℕ) : Finset ℕ :=
  (Finset.Icc ⌈ε ^ 2 * (H : ℝ) / 2⌉₊ ⌊ε ^ 2 * (H : ℝ)⌋₊).filter Nat.Prime

/-- `P_H := ∏_{p ∈ P_H} p` (`arXiv:1509.05422`, after (2.17)). -/
def PHprod (ε : ℝ) (H : ℕ) : ℕ := ∏ p ∈ primesPH ε H, p

theorem PHprod_pos (ε : ℝ) (H : ℕ) : 0 < PHprod ε H :=
  Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos

instance (ε : ℝ) (H : ℕ) : NeZero (PHprod ε H) := ⟨ne_of_gt (PHprod_pos ε H)⟩

/-- The random variable inside the expectation in (2.11) of `arXiv:1509.05422`:
`∑_{p ∈ P_H} c_p ∑_{j: j, j+ph ∈ [1,H]} 1_{a n + j ≡ p b (a p)} g₁(a n + j) g₂(a n + j + ph)`,
where `c_p = conj (g₁(p) g₂(p))`. -/
def prop26Sum (a : ℕ) (b h : ℤ) (ε : ℝ) (H : ℕ) (g₁ g₂ : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ p ∈ primesPH ε H, starRingEnd ℂ (g₁ p * g₂ p) *
    ∑ j ∈ Finset.Icc 1 H,
      if (1 ≤ (j : ℤ) + (p : ℤ) * h ∧ (j : ℤ) + (p : ℤ) * h ≤ (H : ℤ)) ∧
          Int.ModEq ((a : ℤ) * (p : ℤ)) ((a : ℤ) * (n : ℤ) + (j : ℤ)) ((p : ℤ) * b)
      then evalPos g₁ ((a : ℤ) * (n : ℤ) + (j : ℤ)) *
           evalPos g₂ ((a : ℤ) * (n : ℤ) + (j : ℤ) + (p : ℤ) * h)
      else 0

/-- Rounding a complex number to the nearest point of the lattice `ε² Z[i]`
(`arXiv:1509.05422`, §2, discretisation before (2.17)). -/
def roundLattice (ε : ℝ) (z : ℂ) : ℂ :=
  (((Int.floor (z.re / ε ^ 2 + 1 / 2) : ℤ) : ℂ) * (ε ^ 2 : ℂ)) +
    ((((Int.floor (z.im / ε ^ 2 + 1 / 2) : ℤ) : ℂ) * (ε ^ 2 : ℂ)) * Complex.I)

/-- `g_{i,ε²}`: `g_i` rounded to the nearest point of `ε² Z[i]`. -/
def gRounded (ε : ℝ) (g : ℕ → ℂ) (n : ℕ) : ℂ := roundLattice ε (g n)

/-- The discretised random variable of (2.17) in `arXiv:1509.05422`: the same sum as
`prop26Sum` with `g_i` replaced by `g_{i,ε²}`. -/
def prop26SumRounded (a : ℕ) (b h : ℤ) (ε : ℝ) (H : ℕ) (g₁ g₂ : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ p ∈ primesPH ε H, starRingEnd ℂ (g₁ p * g₂ p) *
    ∑ j ∈ Finset.Icc 1 H,
      if (1 ≤ (j : ℤ) + (p : ℤ) * h ∧ (j : ℤ) + (p : ℤ) * h ≤ (H : ℤ)) ∧
          Int.ModEq ((a : ℤ) * (p : ℤ)) ((a : ℤ) * (n : ℤ) + (j : ℤ)) ((p : ℤ) * b)
      then gRounded ε g₁ (((a : ℤ) * (n : ℤ) + (j : ℤ)).toNat) *
           gRounded ε g₂ (((a : ℤ) * (n : ℤ) + (j : ℤ) + (p : ℤ) * h).toNat)
      else 0

/-- Proposition 2.6 of `arXiv:1509.05422`: if `|E 1_{n ≡ b (a)} g₁(n) g₂(n+h)| ≥ c₀ ε`
(cf. (2.10)), then for every `H_- ≤ H ≤ H_+`,
`|E ∑_{p ∈ P_H} c_p ∑_{j: j, j+ph ∈ [1,H]} 1_{a n + j ≡ p b (a p)} g₁(a n + j) g₂(a n + j + ph)|`
`≳ ε H / log H` (2.11).
The constant `c` depends only on `a, b, h, c₀`; `ε` is small in terms of these, `H_-` large in
terms of `ε`, and `A` large in terms of `H_+`. -/
def Prop26Statement : Prop :=
  ∀ (a : ℕ) (b h : ℤ), 1 ≤ a → h ≠ 0 →
    ∀ c₀ : ℝ, 0 < c₀ →
    ∃ c : ℝ, 0 < c ∧
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧
    ∀ Hm : ℝ, H₀ ≤ Hm →
    ∀ Hp : ℝ, Hm ≤ Hp →
        ∃ A₀ : ℝ, 1 < A₀ ∧
          ∀ A : ℝ, A₀ ≤ A →
          ∀ (x ω : ℝ) (g₁ g₂ : ℕ → ℂ),
            A ≤ ω → ω ≤ x → ω ≤ x / Real.log x →
            IsCompletelyMultiplicative g₁ → IsCompletelyMultiplicative g₂ →
            (∀ n : ℕ, 1 ≤ n → ‖g₁ n‖ = 1) → (∀ n : ℕ, 1 ≤ n → ‖g₂ n‖ = 1) →
            c₀ * ε ≤ ‖logExpect x ω (fun n =>
                if Int.ModEq (a : ℤ) (n : ℤ) b then
                  g₁ n * evalPos g₂ ((n : ℤ) + h)
                else 0)‖ →
            ∀ (H : ℕ), Hm ≤ (H : ℝ) → (H : ℝ) ≤ Hp →
              c * ε * (H : ℝ) / Real.log (H : ℝ) ≤
                ‖logExpect x ω (prop26Sum a b h ε H g₁ g₂)‖

/-- The discretised form (2.17) of Proposition 2.6 of `arXiv:1509.05422`: replacing `g_i`
by the rounded `g_{i,ε²}` preserves the lower bound up to constants.
The constant `c` depends only on `a, b, h, c₀`; `ε` is small in terms of these, `H_-` large in
terms of `ε`, and `A` large in terms of `H_+`. -/
def Prop26DiscretizedStatement : Prop :=
  ∀ (a : ℕ) (b h : ℤ), 1 ≤ a → h ≠ 0 →
    ∀ c₀ : ℝ, 0 < c₀ →
    ∃ c : ℝ, 0 < c ∧
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧
    ∀ Hm : ℝ, H₀ ≤ Hm →
    ∀ Hp : ℝ, Hm ≤ Hp →
        ∃ A₀ : ℝ, 1 < A₀ ∧
          ∀ A : ℝ, A₀ ≤ A →
          ∀ (x ω : ℝ) (g₁ g₂ : ℕ → ℂ),
            A ≤ ω → ω ≤ x → ω ≤ x / Real.log x →
            IsCompletelyMultiplicative g₁ → IsCompletelyMultiplicative g₂ →
            (∀ n : ℕ, 1 ≤ n → ‖g₁ n‖ = 1) → (∀ n : ℕ, 1 ≤ n → ‖g₂ n‖ = 1) →
            c₀ * ε ≤ ‖logExpect x ω (fun n =>
                if Int.ModEq (a : ℤ) (n : ℤ) b then
                  g₁ n * evalPos g₂ ((n : ℤ) + h)
                else 0)‖ →
            ∀ (H : ℕ), Hm ≤ (H : ℝ) → (H : ℝ) ≤ Hp →
              c * ε * (H : ℝ) / Real.log (H : ℝ) ≤
                ‖logExpect x ω (prop26SumRounded a b h ε H g₁ g₂)‖

/-- The random variable `X_H = (g_{i,ε²}(a n + j))_{i=1,2; 1 ≤ j ≤ H}` of
`arXiv:1509.05422` (before (2.17)), encoded as a pair of functions `ℕ → ℂ` which vanish
outside `[1, H]`, so that `X_H` takes finitely many values. -/
def XH (a : ℕ) (ε : ℝ) (H : ℕ) (g₁ g₂ : ℕ → ℂ) (n : ℕ) : (ℕ → ℂ) × (ℕ → ℂ) :=
  (fun j => if j ∈ Finset.Icc 1 H then gRounded ε g₁ (a * n + j) else 0,
    fun j => if j ∈ Finset.Icc 1 H then gRounded ε g₂ (a * n + j) else 0)

/-- The random variable `Y_H = n mod P_H` (`arXiv:1509.05422`, before (2.17)). -/
def YH (ε : ℝ) (H : ℕ) (n : ℕ) : ZMod (PHprod ε H) := (n : ZMod (PHprod ε H))

/-- `- p log p` with the convention `0 log 0 = 0`. -/
def shannonTerm (p : ℝ) : ℝ := if 0 < p then -p * Real.log p else 0

/-- Shannon entropy of the distribution on `α` induced by the weights `w` on `s`. -/
def entropyOf {α : Type*} [DecidableEq α] (s : Finset ℕ) (w : ℕ → ℝ) (f : ℕ → α) : ℝ :=
  ∑ a ∈ s.image f,
    shannonTerm ((∑ n ∈ s.filter (fun n => f n = a), w n) / (∑ n ∈ s, w n))

/-- Joint entropy `H(f, g)`. -/
def jointEntropyOf {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset ℕ) (w : ℕ → ℝ) (f : ℕ → α) (g : ℕ → β) : ℝ :=
  entropyOf s w (fun n => (f n, g n))

/-- Mutual information `I(f, g) = H(f) + H(g) - H(f, g)` (`arXiv:1509.05422`, (3.5)). -/
def mutualInfoOf {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset ℕ) (w : ℕ → ℝ) (f : ℕ → α) (g : ℕ → β) : ℝ :=
  entropyOf s w f + entropyOf s w g - jointEntropyOf s w f g

/-- Conditional entropy `H(g | f = a)`. -/
def condEntropyAt {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset ℕ) (w : ℕ → ℝ) (f : ℕ → α) (g : ℕ → β) (a : α) : ℝ :=
  entropyOf s (fun n => if f n = a then w n else 0) g

/-- Probability of `{f = a}` under the distribution induced by `w` on `s`. -/
def probOf {α : Type*} [DecidableEq α] (s : Finset ℕ) (w : ℕ → ℝ) (f : ℕ → α) (a : α) : ℝ :=
  (∑ n ∈ s.filter (fun n => f n = a), w n) / (∑ n ∈ s, w n)

/-- Conditional probability `P(P(n) | f = a)`. -/
def condProb {α : Type*} [DecidableEq α] (s : Finset ℕ) (w : ℕ → ℝ) (f : ℕ → α)
    (a : α) (P : ℕ → Prop) : ℝ :=
  (∑ n ∈ s.filter (fun n => f n = a ∧ P n), w n) /
    (∑ n ∈ s.filter (fun n => f n = a), w n)



/-- Lemma 3.2 (entropy decrement argument) of `arXiv:1509.05422`, in the `o`-form (3.13)
used in the sequel: for every `δ > 0` and `H_-`, once `H_+` is large enough (and then `A`),
there exists a multiple `H` of `a` with `H_- ≤ H ≤ H_+` and mutual information
`I(X_H, Y_H) ≤ δ H / log H`. -/
def EntropyDecrementStatement : Prop :=
  ∀ (a : ℕ) (b h : ℤ) (ε : ℝ), 1 ≤ a → h ≠ 0 → 0 < ε →
    ∀ δ : ℝ, 0 < δ →
    ∀ Hm : ℝ, 1 ≤ Hm →
    ∃ Hp₀ : ℝ, Hm ≤ Hp₀ ∧
    ∀ Hp : ℝ, Hp₀ ≤ Hp →
      ∃ A₀ : ℝ, 1 < A₀ ∧
        ∀ A : ℝ, A₀ ≤ A →
        ∀ (x ω : ℝ) (g₁ g₂ : ℕ → ℂ),
          A ≤ ω → ω ≤ x → ω ≤ x / Real.log x →
          IsCompletelyMultiplicative g₁ → IsCompletelyMultiplicative g₂ →
          (∀ n : ℕ, 1 ≤ n → ‖g₁ n‖ = 1) → (∀ n : ℕ, 1 ≤ n → ‖g₂ n‖ = 1) →
          ∃ H : ℕ, Hm ≤ (H : ℝ) ∧ (H : ℝ) ≤ Hp ∧ a ∣ H ∧
            mutualInfoOf (logSupport x ω) logWeight (XH a ε H g₁ g₂) (YH ε H) ≤
              δ * (H : ℝ) / Real.log (H : ℝ)

/-- Lemma 3.3 (weak uniform distribution) of `arXiv:1509.05422`: if `x` is a good value
of `X_H`, i.e. `H(Y_H) - H(Y_H | X_H = x) = o(H / log H)` (3.14), then for every subset
`E ⊂ Z/P_H Z` with `|E| ≤ exp(-ε⁷ H / log H) P_H` one has `P(Y_H ∈ E | X_H = x) = o(1)`. -/
def WeakUniformStatement : Prop :=
  ∀ (a : ℕ) (b h : ℤ) (ε : ℝ), 1 ≤ a → h ≠ 0 → 0 < ε →
    ∀ δ : ℝ, 0 < δ →
    ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧
    ∀ Hm : ℝ, H₀ ≤ Hm →
    ∀ Hp : ℝ, Hm ≤ Hp →
        ∃ A₀ : ℝ, 1 < A₀ ∧
          ∀ A : ℝ, A₀ ≤ A →
          ∀ (x ω : ℝ) (g₁ g₂ : ℕ → ℂ),
            A ≤ ω → ω ≤ x → ω ≤ x / Real.log x →
            IsCompletelyMultiplicative g₁ → IsCompletelyMultiplicative g₂ →
            (∀ n : ℕ, 1 ≤ n → ‖g₁ n‖ = 1) → (∀ n : ℕ, 1 ≤ n → ‖g₂ n‖ = 1) →
            ∀ (H : ℕ), Hm ≤ (H : ℝ) → (H : ℝ) ≤ Hp → a ∣ H →
            ∀ xval : (ℕ → ℂ) × (ℕ → ℂ),
              entropyOf (logSupport x ω) logWeight (YH ε H) -
                  condEntropyAt (logSupport x ω) logWeight (XH a ε H g₁ g₂) (YH ε H) xval
                ≤ δ₀ * (H : ℝ) / Real.log (H : ℝ) →
              ∀ E : Finset (ZMod (PHprod ε H)),
                (E.card : ℝ) ≤ Real.exp (-(ε ^ 7 * (H : ℝ) / Real.log (H : ℝ))) *
                    (PHprod ε H : ℝ) →
                condProb (logSupport x ω) logWeight (XH a ε H g₁ g₂) xval
                    (fun n => YH ε H n ∈ E) ≤ δ

/-- The bilinear form `F` of (2.18) in `arXiv:1509.05422`: for `x = (x₁, x₂)` (a candidate
value of `X_H`) and `y ∈ Z/P_H Z`,
`F(x, y) = ∑_{p ∈ P_H} c_p ∑_{j: j, j+ph ∈ [1,H]} 1_{a y + j ≡ p b (a p)} x₁(j) x₂(j + ph)`,
where `c_p = conj (g₁(p) g₂(p))`. -/
def Fval (a : ℕ) (b h : ℤ) (ε : ℝ) (H : ℕ) (g₁ g₂ : ℕ → ℂ)
    (x : (ℕ → ℂ) × (ℕ → ℂ)) (y : ZMod (PHprod ε H)) : ℂ :=
  ∑ p ∈ primesPH ε H, starRingEnd ℂ (g₁ p * g₂ p) *
    ∑ j ∈ Finset.Icc 1 H,
      if (1 ≤ (j : ℤ) + (p : ℤ) * h ∧ (j : ℤ) + (p : ℤ) * h ≤ (H : ℤ)) ∧
          Int.ModEq ((a : ℤ) * (p : ℤ)) ((a : ℤ) * ((y.val : ℕ) : ℤ) + (j : ℤ)) ((p : ℤ) * b)
      then x.1 j * x.2 (((j : ℤ) + (p : ℤ) * h).toNat)
      else 0

/-- The uniform average of `F(x, y)` over `y ∈ Z/P_H Z`. -/
def FvalMean (a : ℕ) (b h : ℤ) (ε : ℝ) (H : ℕ) (g₁ g₂ : ℕ → ℂ)
    (x : (ℕ → ℂ) × (ℕ → ℂ)) : ℂ :=
  (∑ y : ZMod (PHprod ε H), Fval a b h ε H g₁ g₂ x y) / (PHprod ε H : ℂ)

/-- The Hoeffding exceptional set `E_x` of Lemma 3.5 in `arXiv:1509.05422`. -/
def HoeffdingSet (a : ℕ) (b h : ℤ) (ε : ℝ) (H : ℕ) (g₁ g₂ : ℕ → ℂ)
    (x : (ℕ → ℂ) × (ℕ → ℂ)) : Finset (ZMod (PHprod ε H)) :=
  Finset.univ.filter (fun y => ε ^ 2 * (H : ℝ) / Real.log (H : ℝ) ≤
    ‖Fval a b h ε H g₁ g₂ x y - FvalMean a b h ε H g₁ g₂ x‖)

/-- Lemma 3.5 (Hoeffding inequality) of `arXiv:1509.05422`: for `ε` small and `H` large, for
every `x` in the range of `X_H`, the Hoeffding exceptional set satisfies
`|E_x| ≤ exp(-ε⁷ H / log H) P_H`. -/
def HoeffdingStatement : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧
  ∀ (a : ℕ) (b h : ℤ) (ε : ℝ), 1 ≤ a → h ≠ 0 → 0 < ε → ε ≤ ε₀ →
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧
      ∀ (H : ℕ), H₀ ≤ (H : ℝ) → a ∣ H →
      ∀ (g₁ g₂ : ℕ → ℂ),
        (∀ n : ℕ, 1 ≤ n → ‖g₁ n‖ = 1) → (∀ n : ℕ, 1 ≤ n → ‖g₂ n‖ = 1) →
        ∀ x : (ℕ → ℂ) × (ℕ → ℂ), (∃ n : ℕ, x = XH a ε H g₁ g₂ n) →
          ((HoeffdingSet a b h ε H g₁ g₂ x).card : ℝ) ≤
            Real.exp (-(ε ^ 7 * (H : ℝ) / Real.log (H : ℝ))) * (PHprod ε H : ℝ)

/-- The exponential sum `S_H(α) = ∑_{p ∈ P_H} (c_p / p) e(α p)` of (3.18) in
`arXiv:1509.05422`, with `c_p = g₁(p) g₂(p)` here. Since `Fval` and `prop26Sum` use
`c_p = conj (g₁(p) g₂(p))`, `SH`, `XiH`, `CircleMethodStatement` and
`RestrictionPrimesStatement` are applied to `conj ∘ g₁`, `conj ∘ g₂` (which are again
unimodular; they are all quantified over every unimodular pair). -/
def SH (ε : ℝ) (H : ℕ) (g₁ g₂ : ℕ → ℂ) (α : ℝ) : ℂ :=
  ∑ p ∈ primesPH ε H, ((g₁ p * g₂ p) / (p : ℂ)) * stdExp (α * (p : ℝ))

/-- The exceptional frequency set `Ξ_H ⊂ Z/H Z` of `arXiv:1509.05422` before Lemma 3.6:
the `ξ` for which `|S_H(-(b+h)η/a - hξ/H)| ≥ ε² / log H` for some `η ∈ Z/a Z`. -/
def XiH (a : ℕ) (b h : ℤ) (ε : ℝ) (H : ℕ) (g₁ g₂ : ℕ → ℂ) : Finset (ZMod H) :=
  ((Finset.range H).filter (fun n : ℕ =>
    ∃ η : ZMod a,
      ε ^ 2 / Real.log (H : ℝ) ≤
        ‖SH ε H g₁ g₂ (-(((b + h : ℤ) : ℝ) * ((η.val : ℕ) : ℝ)) / (a : ℝ) -
            (h : ℝ) * (n : ℝ) / (H : ℝ))‖)).image (fun n : ℕ => (n : ZMod H))

/-- Lemma 3.6 (circle method estimate) of `arXiv:1509.05422`, (3.19): for `H` a large
multiple of `a` and any `x₁, x₂` bounded by one,
`|∑_{p ∈ P_H} (c_p/p) ∑_{j: j, j+ph ∈ [1,H]} 1_{j ≡ p b (a)} x₁(j) x₂(j+ph)|`
`≪_{a,h} (ε² + H⁻¹ ∑_{ξ ∈ Ξ_H} |∑_{j=1}^H x₁(j) e(-jξ/H)|) H / log H`. -/
def CircleMethodStatement : Prop :=
  ∀ (a : ℕ) (b h : ℤ), 1 ≤ a → h ≠ 0 →
    ∃ C : ℝ, 0 < C ∧
    ∀ ε : ℝ, 0 < ε →
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧
      ∀ (H : ℕ), H₀ ≤ (H : ℝ) → a ∣ H →
      ∀ (g₁ g₂ : ℕ → ℂ),
        (∀ n : ℕ, 1 ≤ n → ‖g₁ n‖ = 1) → (∀ n : ℕ, 1 ≤ n → ‖g₂ n‖ = 1) →
        ∀ (x₁ x₂ : ℕ → ℂ),
          (∀ j : ℕ, 1 ≤ j → ‖x₁ j‖ ≤ 1) → (∀ j : ℕ, 1 ≤ j → ‖x₂ j‖ ≤ 1) →
          ‖∑ p ∈ primesPH ε H, ((g₁ p * g₂ p) / (p : ℂ)) *
              ∑ j ∈ Finset.Icc 1 H,
                if (1 ≤ (j : ℤ) + (p : ℤ) * h ∧ (j : ℤ) + (p : ℤ) * h ≤ (H : ℤ)) ∧
                    Int.ModEq (a : ℤ) (j : ℤ) ((p : ℤ) * b)
                then x₁ j * x₂ (((j : ℤ) + (p : ℤ) * h).toNat)
                else 0‖ ≤
            C * (ε ^ 2 + (1 / (H : ℝ)) * ∑ ξ ∈ XiH a b h ε H g₁ g₂,
                  ‖∑ j ∈ Finset.Icc 1 H,
                      x₁ j * stdExp (-(j : ℝ) * (ξ.val : ℝ) / (H : ℝ))‖) *
              (H : ℝ) / Real.log (H : ℝ)

/-- Lemma 3.7 (restriction theorem for the primes) of `arXiv:1509.05422`:
`|Ξ_H| ≪_{a,h,ε} 1` (from Green–Tao, *Restriction theory of the Selberg sieve*,
`Selberg.RestrictionClaim`). -/
def RestrictionPrimesStatement : Prop :=
  ∀ (a : ℕ) (b h : ℤ) (ε : ℝ), 1 ≤ a → h ≠ 0 → 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℝ, 1 ≤ H₀ ∧
      ∀ (H : ℕ), H₀ ≤ (H : ℝ) → a ∣ H →
      ∀ (g₁ g₂ : ℕ → ℂ),
        (∀ n : ℕ, 1 ≤ n → ‖g₁ n‖ = 1) → (∀ n : ℕ, 1 ≤ n → ‖g₂ n‖ = 1) →
        ((XiH a b h ε H g₁ g₂).card : ℝ) ≤ C


end ErdosDiscrepancy.Specs.LogAveragedElliott

