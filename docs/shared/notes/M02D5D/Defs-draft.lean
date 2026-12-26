import Mathlib
import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound.Defs

noncomputable section
open scoped Classical BigOperators Topology
open Filter
open ErdosDiscrepancy.Specs.Statements

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound

/-- `n` is `y`-rough: `n ≠ 0` and every prime divisor of `n` exceeds `y`. -/
def yRough (y : ℝ) (n : ℕ) : Prop :=
  n ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∣ n → y < (p : ℝ)

/-- `y`-smooth part: `s(p^k) = f(p)^k` for `p ≤ y` and `0` for `p > y`. -/
def ghsSmall (y : ℝ) (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) ≤ y then f n else 0

/-- `y`-rough part: `ℓ(p^k) = f(p)^k` for `p > y` and `0` for `p ≤ y`. -/
def ghsLarge (y : ℝ) (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  if yRough y n then f n else 0

/-- `Λ_ℓ`: `f(p)^k log p` on `n = p^k` with `p > y`, and `0` otherwise. -/
def lambdaEll (y : ℝ) (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ p ∈ n.primeFactors, ∑ k ∈ Finset.Icc 1 (n.factorization p),
    if n = p ^ k ∧ y < (p : ℝ) then f p ^ k * (Real.log (p : ℝ) : ℂ) else 0

/-- `S(s) = ∏_{p ≤ y} (1 - f(p) p^{-s})^{-1}`. -/
def ghsS (y : ℝ) (f : ℕ → ℂ) (s : ℂ) : ℂ :=
  ∏ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime, (1 - f p * (p : ℂ) ^ (-s))⁻¹

/-- `L(s) = ∑_{n y-rough} f(n) n^{-s}`. -/
def ghsL (y : ℝ) (f : ℕ → ℂ) (s : ℂ) : ℂ :=
  ∑' n : ℕ, ghsLarge y f n * (n : ℂ) ^ (-s)

/-- `M_{y,x}(s) = ∑_{y < m < x/y} Λ_ℓ(m) m^{-s}`. -/
def ghsLambdaSum (y x : ℝ) (f : ℕ → ℂ) (s : ℂ) : ℂ :=
  ∑ m ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun m : ℕ => y < (m : ℝ) ∧ (m : ℝ) < x / y),
    lambdaEll y f m * (m : ℂ) ^ (-s)

/-- Integrand of GHS (2.1). -/
def ghsIntegrand (y x : ℝ) (f : ℕ → ℂ) (α β : ℝ) (s : ℂ) : ℂ :=
  ghsS y f (s - (α : ℂ) - (β : ℂ)) * ghsL y f (s + (β : ℂ)) *
    ghsLambdaSum y x f (s - (β : ℂ)) * ghsLambdaSum y x f (s + (β : ℂ)) *
    (x : ℂ) ^ (s - (α : ℂ) - (β : ℂ)) / (s - (α : ℂ) - (β : ℂ))

/-- The GHS (2.1) triple integral, with `η = 1 / log y` and `c₀ = 1 + 1 / log x`. -/
def ghsTripleIntegral (y x T : ℝ) (f : ℕ → ℂ) : ℂ :=
  (1 / ((Real.pi : ℂ) * Complex.I)) *
    ∫ α in (0 : ℝ)..(1 / Real.log y),
      ∫ β in (0 : ℝ)..(1 / Real.log y),
        ∫ t in (-T)..T,
          ghsIntegrand y x f α β (((1 + 1 / Real.log x : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
            Complex.I

/-- `∑_{mn ≤ x} s(m) ℓ(n) / n^η` (first error term of GHS (2.4)). -/
def ghsTermA (y x : ℝ) (f : ℕ → ℂ) : ℂ :=
  ∑ N ∈ Finset.Icc 1 ⌊x⌋₊,
    ∑ m ∈ N.divisors,
      ghsSmall y f m *
        (ghsLarge y f (N / m) * (((N / m : ℕ) : ℂ) ^ (-((1 / Real.log y : ℝ) : ℂ))))

/-- `∫_0^η ∑_{mkn ≤ x} s(m) Λ_ℓ(k) ℓ(n) / (k^α n^{2η+α}) dα`
(second error term of GHS (2.4)). -/
def ghsTermB (y x : ℝ) (f : ℕ → ℂ) : ℂ :=
  ∫ α in (0 : ℝ)..(1 / Real.log y),
    ∑ N ∈ Finset.Icc 1 ⌊x⌋₊,
      ∑ m ∈ N.divisors,
        ∑ k ∈ (N / m).divisors,
          ghsSmall y f m * lambdaEll y f k *
            (ghsLarge y f (N / m / k) *
              (((k : ℂ) ^ (-(α : ℂ)))⁻¹ *
                (((N / m / k : ℕ) : ℂ) ^ (-((2 / Real.log y : ℝ) + α : ℂ)))))

/-- Integrand of GHS (2.3) with full `L'/L` series. -/
def ghsIntegrand23 (y x : ℝ) (f : ℕ → ℂ) (α β : ℝ) (s : ℂ) : ℂ :=
  ghsS y f s * ghsL y f (s + (α : ℂ) + (β : ℂ)) *
    (∑' n : ℕ, -lambdaEll y f n * (n : ℂ) ^ (-(s + (α : ℂ)))) *
    (∑' n : ℕ, -lambdaEll y f n * (n : ℂ) ^ (-(s + (α : ℂ) + (β : ℂ)))) *
    (x : ℂ) ^ s / s

/-- The (2.3) triple integral on the line `Re s = c`, truncated at height `U`. -/
def ghsInt23 (y x c U : ℝ) (f : ℕ → ℂ) : ℂ :=
  (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
    ∫ α in (0 : ℝ)..(1 / Real.log y),
      ∫ β in (0 : ℝ)..(2 / Real.log y),
        ∫ t in (-U)..U, ghsIntegrand23 y x f α β ((c : ℂ) + (t : ℂ) * Complex.I) * Complex.I

/-- Integrand of GHS (2.3) with the finite truncated sums `M_{y,x}`. -/
def ghsIntegrand23Trunc (y x : ℝ) (f : ℕ → ℂ) (α β : ℝ) (s : ℂ) : ℂ :=
  ghsS y f s * ghsL y f (s + (α : ℂ) + (β : ℂ)) *
    ghsLambdaSum y x f (s + (α : ℂ)) * ghsLambdaSum y x f (s + (α : ℂ) + (β : ℂ)) *
    (x : ℂ) ^ s / s

/-- The (2.3) triple integral with truncated sums, on the line `Re s = c`, height `U`. -/
def ghsInt23Trunc (y x c U : ℝ) (f : ℕ → ℂ) : ℂ :=
  (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
    ∫ α in (0 : ℝ)..(1 / Real.log y),
      ∫ β in (0 : ℝ)..(2 / Real.log y),
        ∫ t in (-U)..U, ghsIntegrand23Trunc y x f α β ((c : ℂ) + (t : ℂ) * Complex.I) *
          Complex.I

/-- Integrand of GHS (2.5). -/
def ghsIntegrand25 (y x : ℝ) (f : ℕ → ℂ) (α β : ℝ) (s : ℂ) : ℂ :=
  ghsS y f (s - (α : ℂ) - (β : ℂ) / 2) * ghsL y f (s + (β : ℂ) / 2) *
    ghsLambdaSum y x f (s - (β : ℂ) / 2) * ghsLambdaSum y x f (s + (β : ℂ) / 2) *
    (x : ℂ) ^ (s - (α : ℂ) - (β : ℂ) / 2) / (s - (α : ℂ) - (β : ℂ) / 2)

/-- The (2.5) integral over `T ≤ |t| ≤ U` on the line `Re s = c₀`. -/
def ghsTail25 (y x T U : ℝ) (f : ℕ → ℂ) : ℂ :=
  (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
    ∫ α in (0 : ℝ)..(1 / Real.log y),
      ∫ β in (0 : ℝ)..(2 / Real.log y),
        ((∫ t in (-U)..(-T),
            ghsIntegrand25 y x f α β (((1 + 1 / Real.log x : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
              Complex.I) +
          (∫ t in T..U,
            ghsIntegrand25 y x f α β (((1 + 1 / Real.log x : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
              Complex.I))

/-- The Dirichlet series `∑ a(n) n^{-s}`. -/
def ghsDirSeries (a : ℕ → ℂ) (s : ℂ) : ℂ := ∑' n : ℕ, a n * (n : ℂ) ^ (-s)

/-- GHS Proposition 2.1, specialized to completely multiplicative 1-bounded `f`, `κ = 1`. -/
def GHSProp21Statement : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (y x T : ℝ) (f : ℕ → ℂ),
      10 ≤ y → y ^ 2 ≤ x → 1 ≤ T → T ≤ x ^ (9 / 10 : ℝ) →
      IsCompletelyMultiplicative f →
      (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) →
      ‖ghsTripleIntegral y x T f - ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n‖ ≤
        C * (x * Real.log y / Real.log x + x * Real.log x / T)

/-- GHS Lemma 2.2: the identity (2.3) = (2.4), full `L'/L` series. -/
def GHSLemma22Statement : Prop :=
  ∀ (f : ℕ → ℂ) (y x c : ℝ),
    10 ≤ y → 2 < x → (∀ n : ℕ, x ≠ (n : ℝ)) → 1 < c →
    IsCompletelyMultiplicative f →
    (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) →
    Tendsto (fun U : ℝ => ghsInt23 y x c U f) atTop
      (𝓝 ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) - ghsTermA y x f - ghsTermB y x f))

/-- GHS Lemma 2.2, equivalent finite truncated-sum form used in the proof of Prop 2.1. -/
def GHSLemma22TruncStatement : Prop :=
  ∀ (f : ℕ → ℂ) (y x c : ℝ),
    10 ≤ y → 2 < x → (∀ n : ℕ, x ≠ (n : ℝ)) → 1 < c →
    IsCompletelyMultiplicative f →
    (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) →
    Tendsto (fun U : ℝ => ghsInt23Trunc y x c U f) atTop
      (𝓝 ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) - ghsTermA y x f - ghsTermB y x f))

/-- GHS Lemma 2.3 (Shiu's Brun–Titchmarsh bound), `q = 1`, `κ = 1`, completely multiplicative. -/
def GHSShiuStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (g : ℕ → ℝ) (x : ℝ), 2 ≤ x →
      g 1 = 1 →
      (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → g (m * n) = g m * g n) →
      (∀ n : ℕ, 1 ≤ n → 0 ≤ g n) →
      (∀ n : ℕ, 1 ≤ n → g n ≤ 1) →
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, g n) ≤
        C * (x / Real.log x) *
          Real.exp (∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime, g p / (p : ℝ))

/-- GHS Lemma 2.4: the two error terms of (2.4) are `≪ x log y / log x`. -/
def GHSLemma24Statement : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (y x : ℝ) (f : ℕ → ℂ),
      10 ≤ y → y ^ 2 ≤ x →
      IsCompletelyMultiplicative f →
      (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) →
      ‖ghsTermA y x f‖ + ‖ghsTermB y x f‖ ≤ C * x * Real.log y / Real.log x

/-- GHS Lemma 2.5, partial form: for `U ≥ T`, the `(2.5)` integral over `T ≤ |t| ≤ U` is
`≪ x log x / T`. -/
def GHSLemma25Statement : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (y x T U : ℝ) (f : ℕ → ℂ),
      10 ≤ y → y ^ 2 ≤ x → 1 ≤ T → T ≤ x ^ (9 / 10 : ℝ) → T ≤ U →
      IsCompletelyMultiplicative f →
      (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) →
      ‖ghsTail25 y x T U f‖ ≤ C * x * Real.log x / T

/-- GHS (2.6): Chebyshev-type bound for `∑_{y<m<x/y} Λ(m) / m^{1-λ}`. -/
def GHSEq26Statement : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (y x lam : ℝ), 10 ≤ y → y ^ 2 ≤ x → 0 < |lam| → |lam| ≤ 1 →
      ∑ m ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun m : ℕ => y < (m : ℝ) ∧ (m : ℝ) < x / y),
          (ArithmeticFunction.vonMangoldt m : ℝ) / (m : ℝ) ^ (1 - lam) ≤
        C * (x / y) ^ (max lam 0) * min (1 / |lam|) (Real.log x)

/-- Quantitative truncated Perron formula for absolutely convergent Dirichlet series. -/
def GHSQuantitativePerronStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧
    (∀ (a : ℕ → ℂ) (c x T : ℝ),
      0 < c → 1 < x → (∀ n : ℕ, x ≠ (n : ℝ)) → 0 < T →
      Summable (fun n : ℕ => ‖a n‖ * (n : ℝ) ^ (-c)) →
      ‖(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
          (∫ t in (-T)..T,
              ghsDirSeries a ((c : ℂ) + (t : ℂ) * Complex.I) *
                (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) /
                ((c : ℂ) + (t : ℂ) * Complex.I) * Complex.I) -
          ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n‖ ≤
        C * ∑' n : ℕ, ‖a n‖ * (x / (n : ℝ)) ^ c *
          min 1 (1 / (T * |Real.log (x / (n : ℝ))|))) ∧
    (∀ (a : ℕ → ℂ) (c x : ℝ),
      0 < c → 1 < x → (∀ n : ℕ, x ≠ (n : ℝ)) →
      Summable (fun n : ℕ => ‖a n‖ * (n : ℝ) ^ (-c)) →
      Tendsto (fun T : ℝ =>
          (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
            (∫ t in (-T)..T,
                ghsDirSeries a ((c : ℂ) + (t : ℂ) * Complex.I) *
                  (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) /
                  ((c : ℂ) + (t : ℂ) * Complex.I) * Complex.I)) atTop
        (𝓝 (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n)))

/-- Elementary definitional contract of the GHS setup (`s`, `ℓ`, `Λ_ℓ`, `S`, `L`). -/
def GHSDefsStatement : Prop :=
  (∀ (y : ℝ) (f : ℕ → ℂ), IsCompletelyMultiplicative f →
      ghsSmall y f 1 = 1 ∧ ghsLarge y f 1 = 1 ∧
      ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
        ghsSmall y f (m * n) = ghsSmall y f m * ghsSmall y f n ∧
        ghsLarge y f (m * n) = ghsLarge y f m * ghsLarge y f n) ∧
  (∀ (y : ℝ) (f : ℕ → ℂ), IsCompletelyMultiplicative f →
      ∀ n : ℕ, 1 ≤ n → f n = ∑ d ∈ n.divisors, ghsSmall y f d * ghsLarge y f (n / d)) ∧
  (∀ (y : ℝ) (f : ℕ → ℂ) (p k : ℕ), p.Prime → 1 ≤ k →
      lambdaEll y f (p ^ k) =
        if y < (p : ℝ) then f p ^ k * (Real.log (p : ℝ) : ℂ) else 0) ∧
  (∀ (y : ℝ) (f : ℕ → ℂ), IsCompletelyMultiplicative f →
      (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) →
      ∀ n : ℕ, ‖lambdaEll y f n‖ ≤ (ArithmeticFunction.vonMangoldt n : ℝ)) ∧
  (∀ (y : ℝ) (f : ℕ → ℂ), IsCompletelyMultiplicative f →
      (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) →
      ∀ s : ℂ, 1 < s.re →
        HasSum (fun n : ℕ => ghsLarge y f n * (n : ℂ) ^ (-s)) (ghsL y f s) ∧
        HasDerivAt (ghsL y f)
          (ghsL y f s * ∑' n : ℕ, (-lambdaEll y f n) * (n : ℂ) ^ (-s)) s) ∧
  (∀ (y : ℝ) (f : ℕ → ℂ), IsCompletelyMultiplicative f →
      (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) →
      ∀ s : ℂ, 0 < s.re →
        ghsS y f s ≠ 0 ∧
        HasSum (fun n : ℕ => ghsSmall y f n * (n : ℂ) ^ (-s)) (ghsS y f s))

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound
