import Mathlib
import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound.Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux.Definitions

noncomputable section
open scoped Classical BigOperators Topology
open Filter
open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux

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

/-! ### Statement propositions for the GHS §2 results -/

/-- GHS Proposition 2.1 specialised to completely multiplicative 1-bounded `f` (`κ = 1`):
the triple integral (2.1) equals `∑_{n ≤ x} f(n)` up to
`C (x log y / log x + x log x / T)`. -/
def GHSProp21Statement : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (y x T : ℝ) (f : ℕ → ℂ),
      10 ≤ y → y ^ 2 ≤ x → 1 ≤ T → T ≤ x ^ (9 / 10 : ℝ) →
      IsCompletelyMultiplicative f →
      (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) →
      ‖ghsTripleIntegral y x T f - ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n‖ ≤
        C * (x * Real.log y / Real.log x + x * Real.log x / T)

/-- GHS Lemma 2.2, identity (2.3) = (2.4), with the full `L'/L` Dirichlet series
(`ds` interpreted as the symmetric improper integral `lim_{U→∞} ∫_{-U}^{U}`). -/
def GHSLemma22Statement : Prop :=
  ∀ (y x c : ℝ) (f : ℕ → ℂ),
    10 ≤ y → 2 < x → (⌊x⌋₊ : ℝ) ≠ x → 1 < c →
    IsCompletelyMultiplicative f →
    (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) →
    Tendsto (fun U : ℝ => ghsInt23 y x c U f) atTop
      (𝓝 (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n - ghsTermA y x f - ghsTermB y x f))

/-- GHS Lemma 2.2, identity (2.3) = (2.4), with the finite sums `M_{y,x}` replacing the
series `L'/L` (the form used in the assembly of Proposition 2.1). -/
def GHSLemma22TruncStatement : Prop :=
  ∀ (y x c : ℝ) (f : ℕ → ℂ),
    10 ≤ y → 2 < x → (⌊x⌋₊ : ℝ) ≠ x → 1 < c →
    IsCompletelyMultiplicative f →
    (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) →
    Tendsto (fun U : ℝ => ghsInt23Trunc y x c U f) atTop
      (𝓝 (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n - ghsTermA y x f - ghsTermB y x f))

/-- GHS Lemma 2.3 (Shiu's Brun–Titchmarsh inequality) in the special case `q = 1`, `z = x`,
`κ = 1` for completely multiplicative `g` with `0 ≤ g ≤ 1`. -/
def GHSShiuStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (g : ℕ → ℝ) (x : ℝ),
      IsCompletelyMultiplicative (fun n => (g n : ℂ)) →
      (∀ n : ℕ, 1 ≤ n → 0 ≤ g n ∧ g n ≤ 1) →
      2 ≤ x →
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, g n ≤
        C * (x / Real.log x) *
          Real.exp (∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime, g p / (p : ℝ))

/-- GHS Lemma 2.4 (κ = 1): the two error terms `ghsTermA` and `ghsTermB` of (2.4) are
bounded by `C x log y / log x`. -/
def GHSLemma24Statement : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (y x : ℝ) (f : ℕ → ℂ),
      10 ≤ y → y ^ 2 ≤ x →
      IsCompletelyMultiplicative f →
      (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) →
      ‖ghsTermA y x f‖ + ‖ghsTermB y x f‖ ≤ C * x * Real.log y / Real.log x

/-- GHS Lemma 2.5: the `T ≤ |t| ≤ U` part of the (2.5) integral is bounded by
`C x log x / T` uniformly in `U ≥ T`. -/
def GHSLemma25Statement : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (y x T U : ℝ) (f : ℕ → ℂ),
      10 ≤ y → y ^ 2 ≤ x → 1 ≤ T → T ≤ x ^ (9 / 10 : ℝ) → T ≤ U →
      IsCompletelyMultiplicative f →
      (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) →
      ‖ghsTail25 y x T U f‖ ≤ C * x * Real.log x / T

/-- GHS equation (2.6): for `0 < |λ| ≤ 1`,
`∑_{y < m < x/y} Λ(m) / m^{1-λ} ≪ (x/y)^{max(λ,0)} min(1/|λ|, log x)`. -/
def GHSEq26Statement : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (y x lam : ℝ),
      10 ≤ y → y ^ 2 ≤ x → 0 < |lam| → |lam| ≤ 1 →
      ∑ m ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun m : ℕ => y < (m : ℝ) ∧ (m : ℝ) < x / y),
        ArithmeticFunction.vonMangoldt m / (m : ℝ) ^ (1 - lam) ≤
        C * (x / y) ^ (max lam 0) * min (1 / |lam|) (Real.log x)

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

/-! ### Auxiliary lemmas for the elementary contract -/

/-! ### Basic properties of `ghsSmall` and `ghsLarge` -/

theorem ghsSmall_zero (y : ℝ) (f : ℕ → ℂ) : ghsSmall y f 0 = 0 := by
  simp [ghsSmall]

theorem ghsLarge_zero (y : ℝ) (f : ℕ → ℂ) : ghsLarge y f 0 = 0 := by
  simp [ghsLarge, yRough]

theorem ghsSmall_one {y : ℝ} {f : ℕ → ℂ} (hf : IsCompletelyMultiplicative f) :
    ghsSmall y f 1 = 1 := by
  unfold ghsSmall
  rw [if_pos ⟨one_ne_zero, fun p hp hpdvd => (hp.not_dvd_one hpdvd).elim⟩]
  exact hf.1

theorem ghsLarge_one {y : ℝ} {f : ℕ → ℂ} (hf : IsCompletelyMultiplicative f) :
    ghsLarge y f 1 = 1 := by
  unfold ghsLarge
  rw [if_pos ⟨one_ne_zero, fun p hp hpdvd => (hp.not_dvd_one hpdvd).elim⟩]
  exact hf.1

theorem yRough_mul {y : ℝ} {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    yRough y (m * n) ↔ yRough y m ∧ yRough y n := by
  unfold yRough
  constructor
  · rintro ⟨_, h⟩
    exact ⟨⟨hm, fun p hp hpm => h p hp (dvd_mul_of_dvd_left hpm n)⟩,
      ⟨hn, fun p hp hpn => h p hp (dvd_mul_of_dvd_right hpn m)⟩⟩
  · rintro ⟨⟨_, hm'⟩, ⟨_, hn'⟩⟩
    refine ⟨Nat.mul_ne_zero hm hn, fun p hp hdvd => ?_⟩
    rcases hp.dvd_mul.mp hdvd with h | h
    · exact hm' p hp h
    · exact hn' p hp h

theorem ghsLarge_mul {y : ℝ} {f : ℕ → ℂ} (hf : IsCompletelyMultiplicative f)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ghsLarge y f (m * n) = ghsLarge y f m * ghsLarge y f n := by
  have hm0 : m ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  unfold ghsLarge
  by_cases h : yRough y (m * n)
  · obtain ⟨h1, h2⟩ := (yRough_mul hm0 hn0).mp h
    rw [if_pos h, if_pos h1, if_pos h2, hf.2 m n hm hn]
  · have hnot : ¬ (yRough y m ∧ yRough y n) := fun hc => h ((yRough_mul hm0 hn0).mpr hc)
    rw [if_neg h]
    rcases not_and_or.mp hnot with h1 | h2
    · rw [if_neg h1, zero_mul]
    · rw [if_neg h2, mul_zero]

theorem ghsSmall_mul {y : ℝ} {f : ℕ → ℂ} (hf : IsCompletelyMultiplicative f)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ghsSmall y f (m * n) = ghsSmall y f m * ghsSmall y f n := by
  have hm0 : m ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  have hpred : ∀ a b : ℕ, a ≠ 0 → b ≠ 0 →
      ((a * b ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∣ a * b → (p : ℝ) ≤ y) ↔
        ((a ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∣ a → (p : ℝ) ≤ y) ∧
         (b ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∣ b → (p : ℝ) ≤ y))) := by
    intro a b ha hb
    constructor
    · rintro ⟨_, h⟩
      exact ⟨⟨ha, fun p hp hpa => h p hp (dvd_mul_of_dvd_left hpa b)⟩,
        ⟨hb, fun p hp hpb => h p hp (dvd_mul_of_dvd_right hpb a)⟩⟩
    · rintro ⟨⟨_, ha'⟩, ⟨_, hb'⟩⟩
      refine ⟨Nat.mul_ne_zero ha hb, fun p hp hdvd => ?_⟩
      rcases hp.dvd_mul.mp hdvd with h | h
      · exact ha' p hp h
      · exact hb' p hp h
  unfold ghsSmall
  by_cases h : m * n ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∣ m * n → (p : ℝ) ≤ y
  · obtain ⟨h1, h2⟩ := (hpred m n hm0 hn0).mp h
    rw [if_pos h, if_pos h1, if_pos h2, hf.2 m n hm hn]
  · have hnot : ¬ ((m ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∣ m → (p : ℝ) ≤ y) ∧
        (n ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) ≤ y)) :=
      fun hc => h ((hpred m n hm0 hn0).mpr hc)
    rw [if_neg h]
    rcases not_and_or.mp hnot with h1 | h2
    · rw [if_neg h1, zero_mul]
    · rw [if_neg h2, mul_zero]

/-! ### Factorization of a product of prime powers -/

theorem factorization_prime_pow_mul {p : ℕ} (hp : Nat.Prime p) (e q : ℕ) :
    (p ^ e).factorization q = if q = p then e else 0 := by
  rw [Nat.factorization_pow, hp.factorization]
  by_cases hqp : q = p
  · subst hqp
    simp
  · simp [Finsupp.single_apply, hqp, Ne.symm hqp]

theorem factorization_prod_prime_pow (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (e : ℕ → ℕ) (q : ℕ) :
    (∏ p ∈ S, p ^ e p).factorization q = if q ∈ S then e q else 0 := by
  classical
  revert hS
  refine Finset.induction_on_max S ?_ ?_
  · intro hS
    simp [Nat.factorization_one]
  · intro a S haS ih hS
    have ha : Nat.Prime a := hS a (Finset.mem_insert_self a S)
    have hS' : ∀ p ∈ S, Nat.Prime p := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have ih' := ih hS'
    have hprod_ne : (∏ p ∈ S, p ^ e p) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hS' p hp).ne_zero
    have haS' : a ∉ S := fun hmem => absurd (haS a hmem) (lt_irrefl a)
    rw [Finset.prod_insert haS', Nat.factorization_mul (pow_ne_zero _ ha.ne_zero) hprod_ne]
    rw [Finsupp.add_apply, factorization_prime_pow_mul ha (e a) q, ih']
    by_cases hqa : q = a
    · subst hqa
      simp [haS']
    · simp [hqa]

theorem prod_prime_pow_ne_zero (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) (e : ℕ → ℕ) :
    (∏ p ∈ S, p ^ e p) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hS p hp).ne_zero

/-- The `y`-smooth divisor of `n`: the product of the full prime powers `p^{v_p(n)}`
over the primes `p ≤ y` dividing `n`. -/
def ghsSmoothPart (y : ℝ) (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ y), p ^ n.factorization p

theorem factorization_ghsSmoothPart (y : ℝ) (n q : ℕ) :
    (ghsSmoothPart y n).factorization q =
      if q ∈ n.primeFactors ∧ (q : ℝ) ≤ y then n.factorization q else 0 := by
  classical
  unfold ghsSmoothPart
  rw [factorization_prod_prime_pow _ (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)]
  simp only [Finset.mem_filter]

theorem ghsSmoothPart_ne_zero (y : ℝ) (n : ℕ) : ghsSmoothPart y n ≠ 0 := by
  classical
  unfold ghsSmoothPart
  exact prod_prime_pow_ne_zero _ (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1) _

theorem ghsSmoothPart_dvd (y : ℝ) (n : ℕ) : ghsSmoothPart y n ∣ n := by
  by_cases hn : n = 0
  · subst hn
    simp [ghsSmoothPart]
  · rw [← Nat.factorization_le_iff_dvd (ghsSmoothPart_ne_zero y n) hn]
    rw [Finsupp.le_def]
    intro q
    rw [factorization_ghsSmoothPart]
    split_ifs with h
    · exact le_refl _
    · exact Nat.zero_le _

theorem ySmooth_ghsSmoothPart (y : ℝ) (n : ℕ) :
    ghsSmoothPart y n ≠ 0 ∧
      ∀ p : ℕ, p.Prime → p ∣ ghsSmoothPart y n → (p : ℝ) ≤ y := by
  classical
  refine ⟨ghsSmoothPart_ne_zero y n, fun p hp hpdvd => ?_⟩
  unfold ghsSmoothPart at hpdvd
  obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finset_prod_iff hp.prime _).mp hpdvd
  obtain ⟨hq', hqle⟩ := Finset.mem_filter.mp hq
  have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hq'
  have hpq' : p = q := (Nat.prime_dvd_prime_iff_eq hp hqprime).mp (hp.dvd_of_dvd_pow hpq)
  rwa [hpq']

theorem yRough_ghsSmoothPart_div (y : ℝ) {n : ℕ} (hn : n ≠ 0) :
    yRough y (n / ghsSmoothPart y n) := by
  classical
  have hd0ne : ghsSmoothPart y n ≠ 0 := ghsSmoothPart_ne_zero y n
  have hdvd : ghsSmoothPart y n ∣ n := ghsSmoothPart_dvd y n
  have hle : ghsSmoothPart y n ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd
  have hdivne : n / ghsSmoothPart y n ≠ 0 :=
    Nat.ne_of_gt (Nat.div_pos hle (Nat.pos_of_ne_zero hd0ne))
  refine ⟨hdivne, fun p hp hpdvd => ?_⟩
  by_contra hnot
  have hple : (p : ℝ) ≤ y := le_of_not_gt hnot
  have hpn : p ∣ n := by
    have hmul : ghsSmoothPart y n * (n / ghsSmoothPart y n) = n := Nat.mul_div_cancel' hdvd
    rw [← hmul]
    exact dvd_mul_of_dvd_right hpdvd _
  have hpmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩
  have hpset : p ∈ n.primeFactors.filter (fun q : ℕ => (q : ℝ) ≤ y) :=
    Finset.mem_filter.mpr ⟨hpmem, hple⟩
  have hdvd_pow : p ^ n.factorization p ∣ ghsSmoothPart y n := by
    unfold ghsSmoothPart
    exact Finset.dvd_prod_of_mem (fun q : ℕ => q ^ n.factorization q) hpset
  have hpprod : p ^ (n.factorization p + 1) ∣ n := by
    have := mul_dvd_mul hdvd_pow hpdvd
    rw [Nat.mul_div_cancel' hdvd] at this
    simpa [pow_succ] using this
  have hn0 : n ≠ 0 := hn
  have hpowne : p ^ (n.factorization p + 1) ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hlefac : (p ^ (n.factorization p + 1)).factorization ≤ n.factorization :=
    (Nat.factorization_le_iff_dvd hpowne hn0).mpr hpprod
  have hq := Finsupp.le_def.mp hlefac p
  rw [factorization_prime_pow_mul hp (n.factorization p + 1) p, if_pos rfl] at hq
  omega

theorem eq_ghsSmoothPart_of_smooth_rough {y : ℝ} {n d : ℕ}
    (hdvd : d ∣ n)
    (hsmooth : d ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) ≤ y)
    (hrough : yRough y (n / d)) : d = ghsSmoothPart y n := by
  classical
  have hn0 : n ≠ 0 := by
    by_contra h
    exact hrough.1 (by simp [h])
  have hd0ne : ghsSmoothPart y n ≠ 0 := ghsSmoothPart_ne_zero y n
  refine Nat.factorization_inj hsmooth.1 hd0ne ?_
  ext q
  rw [factorization_ghsSmoothPart]
  by_cases hqprime : q.Prime
  · by_cases hqS : q ∈ n.primeFactors ∧ (q : ℝ) ≤ y
    · rw [if_pos hqS]
      have hqmem : q ∈ n.primeFactors := hqS.1
      have hqdvdn : q ∣ n := (Nat.mem_primeFactors.mp hqmem).2.1
      have hqnd : ¬ q ∣ n / d := by
        intro h
        exact absurd hqS.2 (not_le.mpr (hrough.2 q hqprime h))
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
      have hfac : n.factorization q = d.factorization q + (n / d).factorization q := by
        calc n.factorization q = (d * (n / d)).factorization q := by rw [hmul]
          _ = d.factorization q + (n / d).factorization q := by
                rw [Nat.factorization_mul hsmooth.1 hrough.1]; simp
      have hzero : (n / d).factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hqnd
      rw [hfac, hzero, add_zero]
    · rw [if_neg hqS]
      by_cases hqmem : q ∈ n.primeFactors
      · have hqle : ¬ (q : ℝ) ≤ y := fun h => hqS ⟨hqmem, h⟩
        have hqnd : ¬ q ∣ d := fun h => hqle (hsmooth.2 q hqprime h)
        exact Nat.factorization_eq_zero_of_not_dvd hqnd
      · have hqnd : ¬ q ∣ d := by
          intro h
          have : q ∣ n := dvd_trans h hdvd
          exact hqmem (Nat.mem_primeFactors.mpr ⟨hqprime, this, hn0⟩)
        exact Nat.factorization_eq_zero_of_not_dvd hqnd
  · have hqS' : ¬ (q ∈ n.primeFactors ∧ (q : ℝ) ≤ y) := by
      rintro ⟨hmem, -⟩
      exact hqprime (Nat.prime_of_mem_primeFactors hmem)
    rw [if_neg hqS']
    have hdsupp : d.factorization q = 0 := by
      by_contra hne
      have hmem : q ∈ d.factorization.support := Finsupp.mem_support_iff.mpr hne
      rw [Nat.support_factorization] at hmem
      exact hqprime (Nat.prime_of_mem_primeFactors hmem)
    exact hdsupp

/-- The convolution identity `f = s * ℓ` of the `y`-smooth/`y`-rough factorization. -/
theorem ghs_convolution {y : ℝ} {f : ℕ → ℂ} (hf : IsCompletelyMultiplicative f)
    {n : ℕ} (hn : 1 ≤ n) :
    f n = ∑ d ∈ n.divisors, ghsSmall y f d * ghsLarge y f (n / d) := by
  classical
  have hn0 : n ≠ 0 := by omega
  set d0 := ghsSmoothPart y n with hd0def
  have hd0dvd : d0 ∣ n := ghsSmoothPart_dvd y n
  have hd0ne : d0 ≠ 0 := ghsSmoothPart_ne_zero y n
  have hd0mem : d0 ∈ n.divisors := Nat.mem_divisors.mpr ⟨hd0dvd, hn0⟩
  have hsmooth : d0 ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∣ d0 → (p : ℝ) ≤ y :=
    ySmooth_ghsSmoothPart y n
  have hrough : yRough y (n / d0) := yRough_ghsSmoothPart_div y hn0
  have hdiv_pos : 1 ≤ n / d0 :=
    Nat.one_le_iff_ne_zero.mpr hrough.1
  have hd0pos : 1 ≤ d0 := Nat.one_le_iff_ne_zero.mpr hd0ne
  have hterm_d0 : ghsSmall y f d0 * ghsLarge y f (n / d0) = f n := by
    rw [ghsSmall, if_pos hsmooth, ghsLarge, if_pos hrough]
    have hmul : d0 * (n / d0) = n := Nat.mul_div_cancel' hd0dvd
    conv_rhs => rw [← hmul]
    exact (hf.2 d0 (n / d0) hd0pos hdiv_pos).symm
  have hzero : ∀ d ∈ n.divisors, d ≠ d0 →
      ghsSmall y f d * ghsLarge y f (n / d) = 0 := by
    intro d hd hne
    by_contra hcontra
    have h1 : ghsSmall y f d ≠ 0 := fun h => hcontra (by simp [h])
    have h2 : ghsLarge y f (n / d) ≠ 0 := fun h => hcontra (by simp [h])
    by_cases hs : d ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) ≤ y
    · rw [ghsLarge] at h2
      by_cases hr : yRough y (n / d)
      · rw [if_pos hr] at h2
        have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
        exact hne (eq_ghsSmoothPart_of_smooth_rough hdvd hs hr)
      · rw [if_neg hr] at h2
        exact h2 rfl
    · rw [ghsSmall] at h1
      rw [if_neg hs] at h1
      exact h1 rfl
  rw [← hterm_d0]
  exact (Finset.sum_eq_single_of_mem d0 hd0mem hzero).symm

/-! ### The arithmetic function `Λ_ℓ` -/

theorem primeFactors_prime_pow {p k : ℕ} (hp : Nat.Prime p) (hk : 1 ≤ k) :
    (p ^ k).primeFactors = {p} := by
  ext q
  rw [Nat.mem_primeFactors, Finset.mem_singleton]
  have hk0 : k ≠ 0 := by omega
  constructor
  · rintro ⟨hq, hdvd, _⟩
    exact (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hdvd)
  · intro hqp
    rw [hqp]
    exact ⟨hp, dvd_pow_self p hk0, pow_ne_zero k hp.ne_zero⟩

theorem sum_Icc_prime_pow_eq {p k : ℕ} (hp : Nat.Prime p) (hk : 1 ≤ k) (g : ℕ → ℂ) :
    ∑ j ∈ Finset.Icc 1 k, (if p ^ k = p ^ j then g j else 0) = g k := by
  rw [Finset.sum_eq_single k]
  · simp
  · intro j hj hjk
    have hjle : j ≤ k := (Finset.mem_Icc.mp hj).2
    have hjlt : j < k := lt_of_le_of_ne hjle hjk
    have hne : p ^ k ≠ p ^ j := (Nat.pow_lt_pow_right hp.one_lt hjlt).ne'
    simp [hne]
  · intro hknot
    exact absurd (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩) hknot

theorem lambdaEll_prime_pow {y : ℝ} {f : ℕ → ℂ} {p k : ℕ}
    (hp : Nat.Prime p) (hk : 1 ≤ k) :
    lambdaEll y f (p ^ k) =
      if y < (p : ℝ) then f p ^ k * (Real.log (p : ℝ) : ℂ) else 0 := by
  unfold lambdaEll
  rw [primeFactors_prime_pow hp hk, Finset.sum_singleton]
  rw [factorization_prime_pow_mul hp k p, if_pos rfl]
  by_cases hy : y < (p : ℝ)
  · rw [if_pos hy]
    have hsum : ∑ j ∈ Finset.Icc 1 k,
        (if p ^ k = p ^ j ∧ y < (p : ℝ) then f p ^ j * (Real.log (p : ℝ) : ℂ) else 0)
        = ∑ j ∈ Finset.Icc 1 k,
            (if p ^ k = p ^ j then f p ^ j * (Real.log (p : ℝ) : ℂ) else 0) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : p ^ k = p ^ j <;> simp [h, hy]
    rw [hsum, sum_Icc_prime_pow_eq hp hk]
  · rw [if_neg hy]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg]
    rintro ⟨-, h⟩
    exact hy h

theorem exists_prime_pow_of_lambdaEll_ne_zero {y : ℝ} {f : ℕ → ℂ} {n : ℕ}
    (h : lambdaEll y f n ≠ 0) :
    ∃ p k : ℕ, Nat.Prime p ∧ 1 ≤ k ∧ n = p ^ k ∧ y < (p : ℝ) := by
  unfold lambdaEll at h
  obtain ⟨p, hp, hpne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨k, hk, hkne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpne
  rw [Finset.mem_Icc] at hk
  have hcond : n = p ^ k ∧ y < (p : ℝ) := by
    by_contra hc
    exact hkne (by rw [if_neg hc])
  exact ⟨p, k, Nat.prime_of_mem_primeFactors hp, hk.1, hcond.1, hcond.2⟩

theorem yRough_of_lambdaEll_ne_zero {y : ℝ} {f : ℕ → ℂ} {n : ℕ}
    (h : lambdaEll y f n ≠ 0) : yRough y n := by
  obtain ⟨p, k, hp, hk, hnpk, hyp⟩ := exists_prime_pow_of_lambdaEll_ne_zero h
  subst hnpk
  refine ⟨pow_ne_zero k hp.ne_zero, fun q hq hqdvd => ?_⟩
  have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqdvd)
  rw [hqp]
  exact hyp

theorem norm_lambdaEll_le_vonMangoldt {y : ℝ} {f : ℕ → ℂ}
    (_hf : IsCompletelyMultiplicative f) (hb : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) (n : ℕ) :
    ‖lambdaEll y f n‖ ≤ (ArithmeticFunction.vonMangoldt n : ℝ) := by
  by_cases h : lambdaEll y f n = 0
  · rw [h, norm_zero]
    exact ArithmeticFunction.vonMangoldt_nonneg
  · obtain ⟨p, k, hp, hk, hnpk, hyp⟩ := exists_prime_pow_of_lambdaEll_ne_zero h
    rw [hnpk, lambdaEll_prime_pow hp hk, if_pos hyp]
    have hlogpos : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogpos]
    have hvM : (ArithmeticFunction.vonMangoldt (p ^ k) : ℝ) = Real.log (p : ℝ) := by
      rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega : k ≠ 0),
        ArithmeticFunction.vonMangoldt_apply_prime hp]
    rw [hvM]
    have hfbound : ‖f p ^ k‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (hb p hp.one_le)
    calc ‖f p ^ k‖ * Real.log (p : ℝ) ≤ 1 * Real.log (p : ℝ) :=
          mul_le_mul_of_nonneg_right hfbound hlogpos
      _ = Real.log (p : ℝ) := one_mul _

theorem f_prime_pow {f : ℕ → ℂ} (hf : IsCompletelyMultiplicative f) {p : ℕ} (hp : 1 ≤ p)
    (k : ℕ) : f (p ^ k) = f p ^ k := by
  induction k with
  | zero => simp [hf.1]
  | succ k ih =>
      have h1 : 1 ≤ p ^ k := Nat.one_le_pow k p (by omega)
      rw [pow_succ, hf.2 (p ^ k) p h1 hp, ih, pow_succ]

theorem prime_pow_inj {p q k j : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hk : 1 ≤ k) (_hj : 1 ≤ j) (h : p ^ k = q ^ j) : p = q ∧ k = j := by
  have hpq : p = q := by
    refine (Nat.prime_dvd_prime_iff_eq hp hq).mp ?_
    have hpvd : p ∣ q ^ j := by
      rw [← h]
      exact dvd_pow_self p (by omega)
    exact hp.dvd_of_dvd_pow hpvd
  subst hpq
  constructor
  · rfl
  · by_contra hkj
    rcases lt_or_gt_of_ne hkj with hlt | hgt
    · exact absurd h (Nat.pow_lt_pow_right hp.one_lt hlt).ne
    · exact absurd h.symm (Nat.pow_lt_pow_right hp.one_lt hgt).ne

theorem complex_log_natCast_eq_sum {n : ℕ} (hn : n ≠ 0) :
    Complex.log (n : ℂ) =
      ∑ p ∈ n.primeFactors, (n.factorization p : ℂ) * (Real.log (p : ℝ) : ℂ) := by
  have hprod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    rw [← Nat.prod_factorization_eq_prod_primeFactors (fun p e => p ^ e)]
    exact Nat.factorization_prod_pow_eq_self hn
  have hlogreal : Real.log (n : ℝ) =
      ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log (p : ℝ) := by
    conv_lhs => rw [← hprod]
    push_cast
    rw [Real.log_prod n.primeFactors (fun p => (p : ℝ) ^ n.factorization p)
      (fun p hp => pow_ne_zero _ (by
        have hne : p ≠ 0 := (Nat.prime_of_mem_primeFactors hp).ne_zero
        exact_mod_cast hne))]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Real.log_pow]
  have hcast : ((n : ℝ) : ℂ) = (n : ℂ) := by push_cast; ring
  rw [← hcast, ← Complex.ofReal_log (Nat.cast_nonneg (α := ℝ) n), hlogreal]
  push_cast
  rfl

theorem ghsLarge_lambdaEll_convolution {y : ℝ} {f : ℕ → ℂ}
    (hf : IsCompletelyMultiplicative f) {n : ℕ} (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, ghsLarge y f d * lambdaEll y f (n / d)
      = ghsLarge y f n * Complex.log (n : ℂ) := by
  classical
  have hn0 : n ≠ 0 := by omega
  have hswap : ∑ d ∈ n.divisors, ghsLarge y f d * lambdaEll y f (n / d)
      = ∑ m ∈ n.divisors, ghsLarge y f (n / m) * lambdaEll y f m := by
    rw [← Nat.sum_divisorsAntidiagonal (f := fun a b => ghsLarge y f a * lambdaEll y f b)]
    rw [Nat.sum_divisorsAntidiagonal' (f := fun a b => ghsLarge y f a * lambdaEll y f b)]
  set T : Finset ℕ := n.primeFactors.filter (fun p : ℕ => y < (p : ℝ)) with hT
  set I : Finset (Σ _ : ℕ, ℕ) := T.sigma (fun p => Finset.Icc 1 (n.factorization p)) with hI
  set φ : (Σ _ : ℕ, ℕ) → ℕ := fun x => x.1 ^ x.2 with hφ
  set F : ℕ → ℂ := fun m => ghsLarge y f (n / m) * lambdaEll y f m with hF
  have hmem_div : ∀ x ∈ I, φ x ∈ n.divisors := by
    intro x hx
    obtain ⟨hxT, hxk⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hxp, hyp⟩ := Finset.mem_filter.mp hxT
    have hpprime : x.1.Prime := Nat.prime_of_mem_primeFactors hxp
    have hkdvdn : x.1 ^ x.2 ∣ n := by
      rw [← Nat.factorization_le_iff_dvd (pow_ne_zero _ hpprime.ne_zero) hn0]
      rw [Finsupp.le_def]
      intro q
      rw [factorization_prime_pow_mul hpprime x.2 q]
      by_cases hq : q = x.1
      · subst hq
        rw [if_pos rfl]
        exact (Finset.mem_Icc.mp hxk).2
      · rw [if_neg hq]
        exact Nat.zero_le _
    exact Nat.mem_divisors.mpr ⟨hkdvdn, hn0⟩
  have hinj : Set.InjOn φ ↑I := by
    intro x hx y hy hxy
    obtain ⟨hxT, hxk⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hyT, hyk⟩ := Finset.mem_sigma.mp hy
    have hpx : x.1.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hxT).1
    have hpy : y.1.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hyT).1
    have hk1 : 1 ≤ x.2 := (Finset.mem_Icc.mp hxk).1
    have hj1 : 1 ≤ y.2 := (Finset.mem_Icc.mp hyk).1
    obtain ⟨h1, h2⟩ := prime_pow_inj hpx hpy hk1 hj1 hxy
    obtain ⟨a, b⟩ := x
    obtain ⟨c, d⟩ := y
    subst h1
    subst h2
    rfl
  have hsupp : ∀ m ∈ n.divisors, (∃ x ∈ I, φ x = m) ∨ lambdaEll y f m = 0 := by
    intro m hm
    by_cases hL : lambdaEll y f m = 0
    · exact Or.inr hL
    · left
      obtain ⟨p, k, hp, hk1, hmpk, hyp⟩ := exists_prime_pow_of_lambdaEll_ne_zero hL
      have hmdvd : m ∣ n := (Nat.mem_divisors.mp hm).1
      have hpkdvd : p ^ k ∣ n := by rw [← hmpk]; exact hmdvd
      have hpmem : p ∈ n.primeFactors := by
        refine Nat.mem_primeFactors.mpr ⟨hp, ?_, hn0⟩
        exact dvd_trans (dvd_pow_self p (by omega)) hpkdvd
      have hkle : k ≤ n.factorization p := by
        have hfac := (Nat.factorization_le_iff_dvd (pow_ne_zero _ hp.ne_zero) hn0).mpr hpkdvd
        have hq := Finsupp.le_def.mp hfac p
        rwa [factorization_prime_pow_mul hp k p, if_pos rfl] at hq
      have hxT : p ∈ T := Finset.mem_filter.mpr ⟨hpmem, hyp⟩
      have hxk : k ∈ Finset.Icc 1 (n.factorization p) := Finset.mem_Icc.mpr ⟨hk1, hkle⟩
      refine ⟨⟨p, k⟩, Finset.mem_sigma.mpr ⟨hxT, hxk⟩, ?_⟩
      simp [φ, hmpk]
  have hsum_div_eq : ∑ m ∈ n.divisors, F m
      = ∑ m ∈ n.divisors.filter (fun m => ∃ x ∈ I, φ x = m), F m := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m hm => ?_
    by_cases h : ∃ x ∈ I, φ x = m
    · simp [h]
    · rw [if_neg h]
      rcases hsupp m hm with h' | h'
      · exact absurd h' h
      · simp [F, h']
  have hsum_phi : ∑ x ∈ I, F (φ x)
      = ∑ m ∈ n.divisors.filter (fun m => ∃ x ∈ I, φ x = m), F m := by
    refine Finset.sum_bij (fun x _ => φ x) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter]
      exact ⟨hmem_div x hx, ⟨x, hx, rfl⟩⟩
    · intro x hx y hy hxy
      exact hinj hx hy hxy
    · intro b hb
      rw [Finset.mem_filter] at hb
      obtain ⟨x, hx, hxb⟩ := hb.2
      exact ⟨x, hx, hxb⟩
    · intro x _
      rfl
  have hval : ∀ x ∈ I, F (φ x) = ghsLarge y f n * (Real.log (x.1 : ℝ) : ℂ) := by
    intro x hx
    obtain ⟨hxT, hxk⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hxp, hyp⟩ := Finset.mem_filter.mp hxT
    have hpprime : x.1.Prime := Nat.prime_of_mem_primeFactors hxp
    have hk1 : 1 ≤ x.2 := (Finset.mem_Icc.mp hxk).1
    have hkle : x.2 ≤ n.factorization x.1 := (Finset.mem_Icc.mp hxk).2
    have hkdvdn : x.1 ^ x.2 ∣ n := by
      rw [← Nat.factorization_le_iff_dvd (pow_ne_zero _ hpprime.ne_zero) hn0]
      rw [Finsupp.le_def]
      intro q
      rw [factorization_prime_pow_mul hpprime x.2 q]
      by_cases hq : q = x.1
      · subst hq
        rw [if_pos rfl]; exact hkle
      · rw [if_neg hq]; exact Nat.zero_le _
    have hFval : F (φ x) =
        ghsLarge y f (n / x.1 ^ x.2) * (f x.1 ^ x.2 * (Real.log (x.1 : ℝ) : ℂ)) := by
      simp only [F, φ]
      rw [lambdaEll_prime_pow hpprime hk1, if_pos hyp]
    rw [hFval]
    by_cases hrough : yRough y n
    · have hdivne : n / x.1 ^ x.2 ≠ 0 := by
        intro hzero
        have hmul : x.1 ^ x.2 * (n / x.1 ^ x.2) = n := Nat.mul_div_cancel' hkdvdn
        rw [hzero, mul_zero] at hmul
        exact hn0 hmul.symm
      have hrough_div : yRough y (n / x.1 ^ x.2) := by
        refine ⟨hdivne, fun q hq hqdvd => ?_⟩
        have hqn : q ∣ n := dvd_trans hqdvd (Nat.div_dvd_of_dvd hkdvdn)
        exact hrough.2 q hq hqn
      rw [ghsLarge, if_pos hrough_div, ghsLarge, if_pos hrough]
      rw [← f_prime_pow hf hpprime.one_le x.2]
      rw [← mul_assoc]
      have h1 : 1 ≤ n / x.1 ^ x.2 := Nat.one_le_iff_ne_zero.mpr hdivne
      have h2 : 1 ≤ x.1 ^ x.2 := Nat.one_le_pow _ _ hpprime.pos
      rw [← hf.2 (n / x.1 ^ x.2) (x.1 ^ x.2) h1 h2]
      have hmul : (n / x.1 ^ x.2) * x.1 ^ x.2 = n := by
        rw [mul_comm]; exact Nat.mul_div_cancel' hkdvdn
      rw [hmul]
    · have hnotrough : ¬ yRough y (n / x.1 ^ x.2) := by
        intro hr
        have hcontra : ∀ q : ℕ, q.Prime → q ∣ n → y < (q : ℝ) := by
          intro q hq hqdvd
          have hqdvd' : q ∣ x.1 ^ x.2 * (n / x.1 ^ x.2) := by
            rw [Nat.mul_div_cancel' hkdvdn]; exact hqdvd
          rcases hq.dvd_mul.mp hqdvd' with h | h
          · have hqp : q = x.1 := (Nat.prime_dvd_prime_iff_eq hq hpprime).mp (hq.dvd_of_dvd_pow h)
            rw [hqp]; exact hyp
          · exact hr.2 q hq h
        exact hrough ⟨hn0, hcontra⟩
      rw [ghsLarge, ghsLarge, if_neg hnotrough, if_neg hrough, zero_mul, zero_mul]
  have hstep1 : ∑ m ∈ n.divisors, F m = ∑ x ∈ I, F (φ x) := by
    rw [hsum_div_eq, ← hsum_phi]
  have hmain : ∑ m ∈ n.divisors, F m = ghsLarge y f n * ∑ x ∈ I, (Real.log (x.1 : ℝ) : ℂ) := by
    rw [hstep1, Finset.mul_sum]
    exact Finset.sum_congr rfl hval
  rw [hswap, hmain]
  by_cases hrough : yRough y n
  · have hT_eq : T = n.primeFactors := by
      ext p
      rw [hT, Finset.mem_filter]
      constructor
      · exact fun h => h.1
      · intro hp
        exact ⟨hp, hrough.2 p (Nat.prime_of_mem_primeFactors hp) (Nat.mem_primeFactors.mp hp).2.1⟩
    have hsum_log : ∑ x ∈ I, (Real.log (x.1 : ℝ) : ℂ) = Complex.log (n : ℂ) := by
      rw [hI, ← Finset.sum_sigma' T (fun p => Finset.Icc 1 (n.factorization p))
        (fun p k => (Real.log (p : ℝ) : ℂ))]
      have hstep : ∀ p ∈ T, ∑ k ∈ Finset.Icc 1 (n.factorization p), (Real.log (p : ℝ) : ℂ)
          = (n.factorization p : ℂ) * (Real.log (p : ℝ) : ℂ) := by
        intro p hp
        rw [Finset.sum_const, Nat.card_Icc]
        have hcard : n.factorization p + 1 - 1 = n.factorization p := by omega
        rw [hcard, nsmul_eq_mul]
      rw [Finset.sum_congr rfl hstep, hT_eq]
      exact (complex_log_natCast_eq_sum hn0).symm
    rw [hsum_log]
  · simp [ghsLarge, hrough]

/-! ### The Dirichlet series `L` and its logarithmic derivative -/

theorem ghsLarge_norm_le_one {y : ℝ} {f : ℕ → ℂ}
    (hb : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) (n : ℕ) : ‖ghsLarge y f n‖ ≤ 1 := by
  unfold ghsLarge
  by_cases h : yRough y n
  · rw [if_pos h]
    exact hb n (Nat.one_le_iff_ne_zero.mpr h.1)
  · rw [if_neg h, norm_zero]
    exact zero_le_one

theorem lambdaEll_zero (y : ℝ) (f : ℕ → ℂ) : lambdaEll y f 0 = 0 := by
  simp [lambdaEll]

theorem LSeries_term_eq_mul (a : ℕ → ℂ) (ha : a 0 = 0) (s : ℂ) (n : ℕ) :
    LSeries.term a s n = a n * (n : ℂ) ^ (-s) := by
  unfold LSeries.term
  by_cases hn : n = 0
  · subst hn
    simp [ha]
  · rw [if_neg hn, div_eq_mul_inv, Complex.cpow_neg]

theorem ghsL_eq_LSeries (y : ℝ) (f : ℕ → ℂ) (s : ℂ) :
    ghsL y f s = LSeries (ghsLarge y f) s := by
  unfold ghsL LSeries
  refine tsum_congr fun n => ?_
  exact (LSeries_term_eq_mul _ (ghsLarge_zero y f) s n).symm

theorem ghsLarge_hasSum {y : ℝ} {f : ℕ → ℂ}
    (hb : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ => ghsLarge y f n * (n : ℂ) ^ (-s)) (ghsL y f s) := by
  have hbddC : ∀ n : ℕ, n ≠ 0 → Complex.abs (ghsLarge y f n) ≤ 1 := by
    intro n _
    rw [← Complex.norm_eq_abs]
    exact ghsLarge_norm_le_one hb n
  have hsumm : LSeriesSummable (ghsLarge y f) s :=
    LSeriesSummable_of_bounded_of_one_lt_re hbddC hs
  have hhas : HasSum (LSeries.term (ghsLarge y f) s) (LSeries (ghsLarge y f) s) :=
    hsumm.LSeriesHasSum
  rw [← ghsL_eq_LSeries y f s] at hhas
  refine HasSum.congr_fun hhas (fun n => ?_)
  exact (LSeries_term_eq_mul _ (ghsLarge_zero y f) s n).symm

theorem LSeriesSummable_lambdaEll {y : ℝ} {f : ℕ → ℂ}
    (hf : IsCompletelyMultiplicative f) (hb : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1)
    {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (lambdaEll y f) s := by
  have hvM : LSeriesSummable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)) s :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  have hnorm : Summable (fun n : ℕ => ‖LSeries.term (lambdaEll y f) s n‖) := by
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
      (summable_norm_iff.mpr hvM)
    unfold LSeries.term
    by_cases hn : n = 0
    · subst hn
      simp
    · rw [if_neg hn, if_neg hn, norm_div, norm_div]
      have h1 : ‖lambdaEll y f n‖ ≤ (ArithmeticFunction.vonMangoldt n : ℝ) :=
        norm_lambdaEll_le_vonMangoldt hf hb n
      have h2 : ‖(ArithmeticFunction.vonMangoldt n : ℂ)‖ =
          (ArithmeticFunction.vonMangoldt n : ℝ) := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      simp only [h2]
      exact div_le_div_of_nonneg_right h1 (norm_nonneg _)
  exact (summable_norm_iff).mp hnorm

theorem LSeries_convolution_apply (f g : ℕ → ℂ) (n : ℕ) :
    LSeries.convolution f g n = ∑ d ∈ n.divisors, f d * g (n / d) := by
  rw [LSeries.convolution, ArithmeticFunction.mul_apply]
  rw [Nat.sum_divisorsAntidiagonal
    (f := fun a b => (toArithmeticFunction f) a * (toArithmeticFunction g) b)]
  refine Finset.sum_congr rfl fun d hd => ?_
  obtain ⟨hdvd, hn0⟩ := Nat.mem_divisors.mp hd
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hn0 (zero_dvd_iff.mp hdvd)
  have hnd0 : n / d ≠ 0 :=
    Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd)
      (Nat.pos_of_ne_zero hd0))
  have h1 : (toArithmeticFunction f) d = f d := by
    simp [toArithmeticFunction, hd0]
  have h2 : (toArithmeticFunction g) (n / d) = g (n / d) := by
    simp [toArithmeticFunction, hnd0]
  rw [h1, h2]

theorem ghsL_hasDerivAt {y : ℝ} {f : ℕ → ℂ}
    (hf : IsCompletelyMultiplicative f) (hb : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1)
    {s : ℂ} (hs : 1 < s.re) :
    HasDerivAt (ghsL y f)
      (ghsL y f s * ∑' n : ℕ, (-lambdaEll y f n) * (n : ℂ) ^ (-s)) s := by
  have hbddC : ∀ n : ℕ, n ≠ 0 → Complex.abs (ghsLarge y f n) ≤ 1 := by
    intro n _
    rw [← Complex.norm_eq_abs]
    exact ghsLarge_norm_le_one hb n
  have habsc : LSeries.abscissaOfAbsConv (ghsLarge y f) ≤ 1 :=
    LSeries.abscissaOfAbsConv_le_of_le_const
      ⟨1, fun n _ => ghsLarge_norm_le_one hb n⟩
  have hlt : LSeries.abscissaOfAbsConv (ghsLarge y f) < (s.re : EReal) := by
    have h1 : (1 : EReal) < (s.re : EReal) := by
      rw [← EReal.coe_one]
      exact EReal.coe_lt_coe_iff.mpr hs
    exact lt_of_le_of_lt habsc h1
  have hderiv := LSeries_hasDerivAt (f := ghsLarge y f) hlt
  have hfun : LSeries (ghsLarge y f) = ghsL y f :=
    funext fun t => (ghsL_eq_LSeries y f t).symm
  rw [hfun] at hderiv
  have hsumm_g : LSeriesSummable (ghsLarge y f) s :=
    LSeriesSummable_of_bounded_of_one_lt_re hbddC hs
  have hsumm_Λ : LSeriesSummable (lambdaEll y f) s := LSeriesSummable_lambdaEll hf hb hs
  have hconv_fun : LSeries (LSeries.logMul (ghsLarge y f)) s
      = LSeries (LSeries.convolution (ghsLarge y f) (lambdaEll y f)) s := by
    refine LSeries_congr s (fun {n} hn => ?_)
    have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    rw [LSeries_convolution_apply]
    simp only [LSeries.logMul]
    rw [mul_comm]
    exact (ghsLarge_lambdaEll_convolution hf hn1).symm
  have hconv_val : LSeries (LSeries.convolution (ghsLarge y f) (lambdaEll y f)) s
      = LSeries (ghsLarge y f) s * LSeries (lambdaEll y f) s :=
    LSeries_convolution' hsumm_g hsumm_Λ
  have hLΛ : LSeries (lambdaEll y f) s
      = ∑' n : ℕ, lambdaEll y f n * (n : ℂ) ^ (-s) := by
    unfold LSeries
    exact tsum_congr fun n => LSeries_term_eq_mul _ (lambdaEll_zero y f) s n
  have hneg : ∑' n : ℕ, (-lambdaEll y f n) * (n : ℂ) ^ (-s)
      = - ∑' n : ℕ, lambdaEll y f n * (n : ℂ) ^ (-s) := by
    rw [← tsum_neg]
    exact tsum_congr fun n => by ring
  have hval : -LSeries (LSeries.logMul (ghsLarge y f)) s
      = ghsL y f s * ∑' n : ℕ, (-lambdaEll y f n) * (n : ℂ) ^ (-s) := by
    rw [hconv_fun, hconv_val, hLΛ, hneg, ← ghsL_eq_LSeries y f s]
    ring
  rw [hval] at hderiv
  exact hderiv

/-! ### The finite Euler product `S` and the `y`-smooth Dirichlet series -/

theorem ghsSmall_eq_truncatedBy {y : ℝ} {f : ℕ → ℂ}
    (hf : IsCompletelyMultiplicative f) :
    ghsSmall y f = truncatedBy (halaszPrimes y) f := by
  funext n
  unfold ghsSmall truncatedBy halaszPrimes
  by_cases hn : n = 0
  · subst hn
    simp
  · rw [if_neg hn]
    have hpred : (∀ p ∈ n.primeFactors, p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime) ↔
        (n ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) ≤ y) := by
      constructor
      · intro h
        refine ⟨hn, fun p hp hpdvd => ?_⟩
        have hmem : p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime :=
          h p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hn⟩)
        exact (Nat.le_floor_iff' hp.ne_zero).mp
          (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).2
      · rintro ⟨-, h⟩ p hp
        rw [Finset.mem_filter, Finset.mem_Icc]
        have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hpdvd : p ∣ n := (Nat.mem_primeFactors.mp hp).2.1
        exact ⟨⟨hpprime.two_le,
          (Nat.le_floor_iff' hpprime.ne_zero).mpr (h p hpprime hpdvd)⟩, hpprime⟩
    by_cases h : n ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) ≤ y
    · rw [if_pos h, if_pos (hpred.mpr h)]
      exact UnitReductionAux.multiplicative_prod_primeFactors hf.isMultiplicative
        (Nat.one_le_iff_ne_zero.mpr hn)
    · rw [if_neg h, if_neg (fun hc => h (hpred.mp hc))]

theorem norm_prime_cpow_neg {p : ℕ} (hp : Nat.Prime p) (s : ℂ) :
    ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) := by
  have hcast : (p : ℂ) = ((p : ℝ) : ℂ) := by push_cast; ring
  rw [hcast, Complex.norm_eq_abs,
    Complex.abs_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hp.pos) (-s)]
  simp

theorem norm_ghsFactor_lt_one {f : ℕ → ℂ} (hb : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1)
    {p : ℕ} (hp : Nat.Prime p) {s : ℂ} (hs : 0 < s.re) :
    ‖f p * (p : ℂ) ^ (-s)‖ < 1 := by
  rw [norm_mul, norm_prime_cpow_neg hp s]
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hple : ‖f p‖ ≤ 1 := hb p hp.one_le
  have hcpowpos : 0 < (p : ℝ) ^ (-s.re) := Real.rpow_pos_of_pos (by linarith) _
  have hcpowlt : (p : ℝ) ^ (-s.re) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
  calc ‖f p‖ * (p : ℝ) ^ (-s.re) ≤ 1 * (p : ℝ) ^ (-s.re) :=
        mul_le_mul_of_nonneg_right hple hcpowpos.le
    _ = (p : ℝ) ^ (-s.re) := one_mul _
    _ < 1 := hcpowlt

theorem halaszLocalFactor_eq_inv {f : ℕ → ℂ} (hf : IsCompletelyMultiplicative f)
    (hb : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1)
    {p : ℕ} (hp : Nat.Prime p) {s : ℂ} (hs : 0 < s.re) :
    halaszLocalFactor f p s = (1 - f p * (p : ℂ) ^ (-s))⁻¹ := by
  have hnp : ∀ k : ℕ, halaszNPow (p ^ k) s = (halaszNPow p s) ^ k := by
    intro k
    induction k with
    | zero => simp [halaszNPow]
    | succ k ih =>
        rw [pow_succ p k, halaszNPow_mul (pow_ne_zero k hp.ne_zero) hp.ne_zero s, ih, pow_succ]
  have hloc : ∀ k : ℕ, halaszLocalTerm f p s k = (f p * halaszNPow p s) ^ k := by
    intro k
    induction k with
    | zero => simp [halaszLocalTerm]
    | succ k ih =>
        rw [pow_succ, ← ih, halaszLocalTerm_succ]
        simp only [halaszPrimePow]
        have hfp : f (p ^ (k + 1)) = (f p) ^ (k + 1) := f_prime_pow hf hp.one_le (k + 1)
        rw [hfp, hnp (k + 1), ih, ← pow_succ, ← mul_pow]
  have hloc' : ∀ k : ℕ, halaszLocalTerm f p s k =
      (f p * (p : ℂ) ^ (-s)) ^ k := by
    intro k
    rw [hloc k, halaszNPow_eq_cpow hp.ne_zero s]
  unfold halaszLocalFactor
  simp only [hloc']
  exact (hasSum_geometric_of_norm_lt_one (norm_ghsFactor_lt_one hb hp hs)).tsum_eq

theorem ghsS_eq_eulerProduct {y : ℝ} {f : ℕ → ℂ}
    (hf : IsCompletelyMultiplicative f) (hb : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1)
    {s : ℂ} (hs : 0 < s.re) :
    ghsS y f s = halaszEulerProduct f y s := by
  unfold ghsS halaszEulerProduct halaszPrimes
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpprime : p.Prime := (Finset.mem_filter.mp hp).2
  exact (halaszLocalFactor_eq_inv hf hb hpprime hs).symm

theorem ghsSmall_dirichletSummable {y : ℝ} {f : ℕ → ℂ}
    (hf : IsCompletelyMultiplicative f) (hb : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1)
    {s : ℂ} (hs : 0 < s.re) :
    Summable (fun n : ℕ => ‖ghsSmall y f n * (n : ℂ) ^ (-s)‖) ∧
      ghsS y f s = ∑' n : ℕ, ghsSmall y f n * (n : ℂ) ^ (-s) := by
  classical
  have hP : ∀ p ∈ halaszPrimes y, Nat.Prime p := fun p hp => (mem_halaszPrimes.mp hp).1
  obtain ⟨hsumm_norm, hprod⟩ :=
    summable_dirichletTerm_truncatedBy_and_eulerProduct (P := halaszPrimes y) hP hb hs
  have hSm : ghsSmall y f = truncatedBy (halaszPrimes y) f := ghsSmall_eq_truncatedBy hf
  have hfun : (fun n : ℕ => ‖halaszDirichletTerm (truncatedBy (halaszPrimes y) f) s n‖)
      = (fun n : ℕ => ‖ghsSmall y f n * (n : ℂ) ^ (-s)‖) := by
    funext n
    unfold halaszDirichletTerm
    rw [← hSm]
    unfold halaszNPow
    by_cases hn : n = 0
    · subst hn
      simp [ghsSmall]
    · rw [if_neg hn]
  have htsum : halaszGenDS (truncatedBy (halaszPrimes y) f) s
      = ∑' n : ℕ, ghsSmall y f n * (n : ℂ) ^ (-s) := by
    unfold halaszGenDS
    refine tsum_congr fun n => ?_
    rw [← hSm]
    unfold halaszNPow
    by_cases hn : n = 0
    · subst hn
      simp [ghsSmall]
    · rw [if_neg hn]
  constructor
  · rwa [hfun] at hsumm_norm
  · rw [ghsS_eq_eulerProduct hf hb hs]
    unfold halaszEulerProduct
    rw [hprod, htsum]

theorem ghsS_ne_zero {y : ℝ} {f : ℕ → ℂ}
    (hf : IsCompletelyMultiplicative f) (hb : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1)
    {s : ℂ} (hs : 0 < s.re) : ghsS y f s ≠ 0 := by
  rw [ghsS_eq_eulerProduct hf hb hs, halaszEulerProduct]
  rw [Finset.prod_ne_zero_iff]
  intro p hp
  have hpprime : p.Prime := (mem_halaszPrimes.mp hp).1
  rw [halaszLocalFactor_eq_inv hf hb hpprime hs]
  refine inv_ne_zero (sub_ne_zero.mpr ?_)
  intro h1
  have hlt := norm_ghsFactor_lt_one hb hpprime hs
  rw [← h1, norm_one] at hlt
  exact lt_irrefl 1 hlt

/-- The bundled elementary contract of the GHS §2 setup. -/
theorem ghsDefs : GHSDefsStatement := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y f hf
    exact ⟨ghsSmall_one hf, ghsLarge_one hf,
      fun m n hm hn => ⟨ghsSmall_mul hf hm hn, ghsLarge_mul hf hm hn⟩⟩
  · intro y f hf n hn
    exact ghs_convolution hf hn
  · intro y f p k hp hk
    exact lambdaEll_prime_pow hp hk
  · intro y f hf hb n
    exact norm_lambdaEll_le_vonMangoldt hf hb n
  · intro y f hf hb s hs
    exact ⟨ghsLarge_hasSum hb hs, ghsL_hasDerivAt hf hb hs⟩
  · intro y f hf hb s hs
    refine ⟨ghsS_ne_zero hf hb hs, ?_⟩
    obtain ⟨hsumm, heq⟩ := ghsSmall_dirichletSummable hf hb hs
    have hsum : Summable (fun n : ℕ => ghsSmall y f n * (n : ℂ) ^ (-s)) :=
      (summable_norm_iff).mp hsumm
    rw [heq]
    exact hsum.hasSum

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound
