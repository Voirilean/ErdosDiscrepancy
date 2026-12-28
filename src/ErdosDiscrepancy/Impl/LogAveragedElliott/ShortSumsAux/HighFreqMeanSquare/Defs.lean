import Mathlib
import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.Defs

/-!
# High-frequency (`T₁`) mean-square bound: shared definitions and statement pins

Formal definitions and proposition pins for card `M02D7`
(`ShortSumsAux/HighFreqMeanSquare.lean`), following
Matomäki–Radziwiłł, *Multiplicative functions in short intervals*,
arXiv:1501.04585v4, §§4–8 (Lemmas 6–13 and Proposition 1), as adapted to
complex 1-bounded completely multiplicative functions in
Matomäki–Radziwiłł–Tao, *An averaged form of Chowla's conjecture*,
arXiv:1503.05121v3, Appendix A, p. 22 (Proposition A.3, `T₁` part).

The main statement proved by card `M02D7` is `HighFreqMeanSquareStatement`.
-/

noncomputable section

open scoped BigOperators Classical
open MeasureTheory
open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.Defs

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare

/-! ## The `T₁` high-frequency region and the main statement -/

/-- The high-frequency region `T₁` of MRT Proposition A.3 (p. 22):
either `M(f;X) ≥ (1/8) log log X` (in which case `T₁ = [-T,T]`),
or `|t - t₁| > (log X)^{1/16}`.  This is exactly the branch appearing in
MRT Lemma A.5 (`HighFreqHalaszStatement`). -/
def highFreqT1 (f : ℕ → ℂ) (t₁ X : ℝ) : Set ℝ :=
  {t : ℝ | (1 / 8 : ℝ) * Real.log (Real.log X) ≤ primeDist f t₁ X ∨
    Real.log X ^ ((1 : ℝ) / 16) < |t - t₁|}

/-- The squared `dirPolyTypical` integrand restricted to `T₁`. -/
def highFreqMeanSquareIntegrand (P Q : ℕ → ℝ) (J : ℕ) (f : ℕ → ℂ)
    (t₁ t X : ℝ) : ℝ :=
  if t ∈ highFreqT1 f t₁ X then
    ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2
  else 0

/-- **MRT Proposition A.3, `T₁` part** (arXiv:1503.05121v3, Appendix A, p. 22;
MR Proposition 1, arXiv:1501.04585v4, §§4–8): the mean square of
`F(1 + it) = ∑_{X ≤ n ≤ 2X, n ∈ S} f(n) n^{-1-it}` over the high-frequency
set `T₁` is bounded by
`C (T/(X/Q₁) + 1) ((log Q₁)^{1/3} / P₁^{1/6-η} + (log X)^{-1/50})`.

We state it for `1 ≤ T ≤ X/2`; the remaining range `T > X/2` is handled by the
mean value theorem in the assembly of MRT Proposition A.3 (card `M02D8`). -/
def HighFreqMeanSquareStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ η : ℝ, 0 < η → η < 1 / 6 →
      ∃ X_min : ℝ, 1 < X_min ∧
        ∀ (X₀ X T : ℝ) (P Q : ℕ → ℝ) (J : ℕ) (f : ℕ → ℂ) (t₁ : ℝ),
          ValidIntervals η X₀ P Q J →
          Real.sqrt X ≤ X₀ → X₀ ≤ X → X_min ≤ X →
          1 ≤ T → T ≤ X / 2 →
          IsCompletelyMultiplicative f →
          (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) →
          |t₁| ≤ X →
          (∀ u : ℝ, |u| ≤ X → primeDist f t₁ X ≤ primeDist f u X) →
          (∫ t in (-T)..T, highFreqMeanSquareIntegrand P Q J f t₁ t X) ≤
            C * (T / (X / Q 1) + 1) *
              (Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η) +
                Real.log X ^ (-(1 / 50 : ℝ)))

/-! ## MR §8 auxiliary notation -/

/-- `α_j = 1/4 - η (1 + 1/(2j))` (MR (20), p. 24). -/
def mrAlpha (η : ℝ) (j : ℕ) : ℝ :=
  (1 : ℝ) / 4 - η * (1 + (1 : ℝ) / (2 * (j : ℝ)))

/-- `H_j = j² P₁^{1/6-η} / (log Q₁)^{1/3}` (MR §8, p. 24). -/
def mrH (P₁ Q₁ η : ℝ) (j : ℕ) : ℝ :=
  (j : ℝ) ^ 2 * P₁ ^ ((1 : ℝ) / 6 - η) / Real.log Q₁ ^ ((1 : ℝ) / 3)

/-- `I_j = {v : ⌊H_j log P_j⌋ ≤ v ≤ H_j log Q_j}` (MR §8, p. 24). -/
def mrI (H P Q : ℝ) : Finset ℕ :=
  Finset.Icc ⌊H * Real.log P⌋₊ ⌊H * Real.log Q⌋₊

/-- `Q_{v,H}(s) = ∑_{P≤p≤Q, e^{v/H} ≤ p < e^{(v+1)/H}} c_p p^{-s}`
(MR Lemma 12, p. 19, and §8, p. 24). -/
def mrQPoly (c : ℕ → ℂ) (P Q v H : ℝ) (s : ℂ) : ℂ := by
  classical
  exact ∑ p ∈ (Finset.Icc 2 ⌊Q⌋₊).filter
      (fun p => Nat.Prime p ∧ P ≤ (p : ℝ) ∧
        Real.exp (v / H) ≤ (p : ℝ) ∧ (p : ℝ) < Real.exp ((v + 1) / H)),
    c p / (p : ℂ) ^ s

/-- `R_{v,H}(s) = ∑_{X e^{-v/H} ≤ m ≤ 2X e^{-v/H}} b_m m^{-s}
/ (#{P≤p≤Q : p | m} + 1)` (MR Lemma 12, p. 19, and §8, p. 24). -/
def mrRPoly (b : ℕ → ℂ) (P Q : ℝ) (v H X : ℝ) (s : ℂ) : ℂ :=
  ∑ m ∈ Finset.Icc ⌊X * Real.exp (-(v / H))⌋₊ ⌊2 * X * Real.exp (-(v / H))⌋₊,
    b m / (m : ℂ) ^ s / ((countPrimesIn P Q m : ℂ) + 1)

/-- `n` has a prime factor in every interval `[P i, Q i]` with `1 ≤ i ≤ J`,
`i ≠ j` (the set `S_j` of MR §8.2, p. 24). -/
def HasTypicalFactorsExcept (P Q : ℕ → ℝ) (J j n : ℕ) : Prop :=
  ∀ i ∈ Finset.Icc 1 J, i ≠ j →
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ P i ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q i

/-- The MR §8.2 set `T_j` (p. 24): `t` satisfies the smallness condition for
level `j`, but not for any earlier level `i < j`. -/
def mrTjSet (f : ℕ → ℂ) (P Q : ℕ → ℝ) (η : ℝ) (j : ℕ) : Set ℝ :=
  {t : ℝ |
    (∀ v ∈ mrI (mrH (P 1) (Q 1) η j) (P j) (Q j),
      ‖mrQPoly f (P j) (Q j) (v : ℝ) (mrH (P 1) (Q 1) η j)
          ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        Real.exp (-(mrAlpha η j * (v : ℝ) / mrH (P 1) (Q 1) η j))) ∧
    (∀ i ∈ Finset.Icc 1 (j - 1),
      ∃ v ∈ mrI (mrH (P 1) (Q 1) η i) (P i) (Q i),
        Real.exp (-(mrAlpha η i * (v : ℝ) / mrH (P 1) (Q 1) η i)) <
          ‖mrQPoly f (P i) (Q i) (v : ℝ) (mrH (P 1) (Q 1) η i)
              ((1 : ℂ) + (t : ℂ) * Complex.I)‖)}

/-- The exceptional set `U` of MR §8.3 (p. 24): points where no level `j`
has the `T_j` smallness property. -/
def mrUSet (f : ℕ → ℂ) (P Q : ℕ → ℝ) (η : ℝ) (J : ℕ) : Set ℝ :=
  {t : ℝ | ∀ j ∈ Finset.Icc 1 J, t ∉ mrTjSet f P Q η j}

/-! ## Elementary Dirichlet polynomials -/

/-- `∑_{1 ≤ n ≤ N} a_n exp(i t log n)` (MR's `A(it)` with the sign convention
`n^{it}`; all norms and integrals are invariant under `t ↦ -t`). -/
def mrDirPoly (a : ℕ → ℂ) (N : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N,
    a n * Complex.exp ((t : ℂ) * (Real.log (n : ℝ) : ℂ) * Complex.I)

/-- `∑_{Y ≤ p ≤ 2Y, p prime} c_p p^{-1-it}` (MR Lemma 8 and Lemma 11). -/
def mrPrimeDyadicPoly (c : ℕ → ℂ) (Y : ℝ) (t : ℝ) : ℂ := by
  classical
  exact ∑ p ∈ (Finset.Icc 2 ⌊2 * Y⌋₊).filter
      (fun p => Nat.Prime p ∧ Y ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * Y),
    c p / (p : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)

/-- `∑_{X/Y₂ ≤ m ≤ 2X/Y₂} a_m m^{-1-it}` (MR Lemma 13, `A(s)`). -/
def mrDenseDyadicPoly (a : ℕ → ℂ) (X Y₂ : ℝ) (t : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc ⌊X / Y₂⌋₊ ⌊2 * (X / Y₂)⌋₊,
    a m / (m : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)

/-- `ℓ = ⌈ log Y₂ / log Y₁ ⌉` (MR Lemma 13). -/
def mrMomentL (Y₁ Y₂ : ℝ) : ℕ :=
  Nat.ceil (Real.log Y₂ / Real.log Y₁)

/-- `n` has no prime factor in `[P,Q]`. -/
def noPrimeFactorIn (P Q : ℝ) (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → P ≤ (p : ℝ) → (p : ℝ) ≤ Q → ¬ p ∣ n

/-- `∑_{X ≤ n ≤ 2X, (n, ∏_{P≤p≤Q} p) = 1} ‖a n‖² / n`. -/
def mrNoIntervalPrimeSum (a : ℕ → ℂ) (P Q X : ℝ) : ℝ := by
  classical
  exact ∑ n ∈ (Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊).filter (fun n => noPrimeFactorIn P Q n),
    ‖a n‖ ^ 2 / (n : ℝ)

/-! ## Proposition pins for the child cards of `M02D7` -/

/-- Elementary API for the `T₁` definitions, proved by the definitions card
`M02D7A`. -/
def HighFreqMeanSquareDefsStatement : Prop :=
  (∀ (f : ℕ → ℂ) (t₁ X : ℝ), MeasurableSet (highFreqT1 f t₁ X)) ∧
  (∀ (P Q : ℕ → ℝ) (J : ℕ) (f : ℕ → ℂ) (X : ℝ), 1 ≤ X →
    Continuous fun t : ℝ =>
      dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X) ∧
  (∀ (P Q : ℕ → ℝ) (J : ℕ) (f : ℕ → ℂ) (t₁ X t : ℝ),
    0 ≤ highFreqMeanSquareIntegrand P Q J f t₁ t X) ∧
  (∀ (P Q : ℕ → ℝ) (J : ℕ) (f : ℕ → ℂ) (t₁ X T : ℝ),
    IntegrableOn (fun t : ℝ => highFreqMeanSquareIntegrand P Q J f t₁ t X)
      (Set.Icc (-T) T))

/-- MR Lemma 6: mean value theorem for Dirichlet polynomials. -/
def DirichletMeanValueStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (a : ℕ → ℂ) (N : ℕ) (T : ℝ), 1 ≤ N → 1 ≤ T →
      (∫ t in (-T)..T, ‖mrDirPoly a N t‖ ^ 2) ≤
        C * (T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2

/-- MR Lemma 7: large values on a well-spaced set. -/
def WellSpacedLargeValueStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (a : ℕ → ℂ) (N : ℕ) (T : ℝ) (S : Finset ℝ),
      1 ≤ N → 1 ≤ T →
      (∀ t ∈ S, |t| ≤ T) →
      (∀ t ∈ S, ∀ r ∈ S, t ≠ r → 1 ≤ |t - r|) →
      ∑ t ∈ S, ‖mrDirPoly a N t‖ ^ 2 ≤
        C * (T + (N : ℝ)) * Real.log (2 * (N : ℝ)) *
          ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2

/-- MR Lemma 9: Halász inequality for integers. -/
def HalaszIntegersStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (a : ℕ → ℂ) (N : ℕ) (T : ℝ) (S : Finset ℝ),
      1 ≤ N → 1 ≤ T →
      (∀ t ∈ S, |t| ≤ T) →
      (∀ t ∈ S, ∀ r ∈ S, t ≠ r → 1 ≤ |t - r|) →
      ∑ t ∈ S, ‖mrDirPoly a N t‖ ^ 2 ≤
        C * ((N : ℝ) + (S.card : ℝ) * Real.sqrt T) * Real.log (2 * T) *
          ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2

/-- MR Lemma 10: duality principle for finite complex matrices. -/
def DualityPrincipleStatement : Prop :=
  ∀ (m n : ℕ) (x : Fin m → Fin n → ℂ) (D : ℝ), 0 ≤ D →
    (∀ a : Fin n → ℂ,
      ∑ i : Fin m, ‖∑ j : Fin n, a j * x i j‖ ^ 2 ≤ D * ∑ j : Fin n, ‖a j‖ ^ 2) →
    ∀ b : Fin m → ℂ,
      ∑ j : Fin n, ‖∑ i : Fin m, b i * x i j‖ ^ 2 ≤ D * ∑ i : Fin m, ‖b i‖ ^ 2

/-- MR §4, Lemmas 6, 7, 9 and 10 (Dirichlet-polynomial mean/large-value tools). -/
def DirichletLargeValueStatement : Prop :=
  DirichletMeanValueStatement ∧ WellSpacedLargeValueStatement ∧
    HalaszIntegersStatement ∧ DualityPrincipleStatement

/-- MR Lemma 8: large values of a Dirichlet polynomial supported on primes in
`[P, 2P]`. -/
def PrimePolyLargeValueStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (a : ℕ → ℂ) (P T V : ℝ) (S : Finset ℝ),
      2 ≤ P → 3 ≤ T → 1 ≤ V →
      (∀ p : ℕ, p.Prime → ‖a p‖ ≤ 1) →
      (∀ t ∈ S, |t| ≤ T) →
      (∀ t ∈ S, ∀ r ∈ S, t ≠ r → 1 ≤ |t - r|) →
      (∀ t ∈ S, V⁻¹ ≤ ‖mrPrimeDyadicPoly a P t‖) →
      (S.card : ℝ) ≤
        C * T ^ ((2 * Real.log V) / Real.log P) * V ^ 2 *
          Real.exp ((2 * Real.log T / Real.log P) * Real.log (Real.log T))

/-- MR Lemma 11: Halász inequality for primes, with the Vinogradov–Korobov
zero-free-region decay exponent (sufficient for §8.3 since
`1/6 - 1/(3π) > 3/50`). -/
def HalaszPrimesStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (a : ℕ → ℂ) (P T : ℝ) (S : Finset ℝ),
      2 ≤ P → 3 ≤ T →
      (∀ t ∈ S, |t| ≤ T) →
      (∀ t ∈ S, ∀ r ∈ S, t ≠ r → 1 ≤ |t - r|) →
      (∑ t ∈ S, ‖mrPrimeDyadicPoly a P t‖ ^ 2) ≤
        C * (P + (S.card : ℝ) * P *
          Real.exp (-(Real.log P) /
            ((Real.log T) ^ ((2 : ℝ) / 3) *
              (Real.log (Real.log T)) ^ ((1 : ℝ) / 3))) *
          (Real.log T) ^ 2) *
          ∑ p ∈ (Finset.Icc 2 ⌊2 * P⌋₊).filter
              (fun p => Nat.Prime p ∧ P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * P),
            ‖a p‖ ^ 2 / Real.log (p : ℝ)

/-- MR §4, Lemmas 8 and 11 (prime large-value theorems). -/
def PrimeLargeValueStatement : Prop :=
  PrimePolyLargeValueStatement ∧ HalaszPrimesStatement

/-- MR Lemma 12: Buchstab/Ramaré decomposition of a Dirichlet polynomial. -/
def BuchstabDecompositionStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (H P Q X T : ℝ) (a b c : ℕ → ℂ),
      1 ≤ H → 1 ≤ P → P ≤ Q → 1 ≤ T → 1 ≤ X →
      (∀ n, ‖a n‖ ≤ 1) → (∀ n, ‖b n‖ ≤ 1) → (∀ n, ‖c n‖ ≤ 1) →
      (∀ (m p : ℕ), p.Prime → P ≤ (p : ℝ) → (p : ℝ) ≤ Q → ¬ p ∣ m →
        a (m * p) = b m * c p) →
      (∫ t in (-T)..T,
          ‖∑ n ∈ Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊,
              a n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) ≤
        C * ((H * Real.log (Q / P) + 1) *
              ∑ v ∈ mrI H P Q,
                ∫ t in (-T)..T,
                  ‖mrQPoly c P Q (v : ℝ) H ((1 : ℂ) + (t : ℂ) * Complex.I) *
                    mrRPoly b P Q (v : ℝ) H X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2
            + (T + X) / X * (1 / H + 1 / P + mrNoIntervalPrimeSum a P Q X))

/-- MR Lemma 13: second-moment computation for `Q(1+it)^ℓ A(1+it)`. -/
def MomentComputationStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (Y₁ Y₂ X T : ℝ) (a c : ℕ → ℂ),
      2 ≤ Y₁ → Y₁ ≤ Y₂ → 1 ≤ X → 1 ≤ T →
      (∀ n, ‖a n‖ ≤ 1) → (∀ n, ‖c n‖ ≤ 1) →
      (∫ t in (-T)..T,
          ‖(mrPrimeDyadicPoly c Y₁ t) ^ (mrMomentL Y₁ Y₂) *
              mrDenseDyadicPoly a X Y₂ t‖ ^ 2) ≤
        C * (T / X + (2 : ℝ) ^ (mrMomentL Y₁ Y₂) * Y₁) *
          (Nat.factorial (mrMomentL Y₁ Y₂ + 1) : ℝ) ^ 2

/-- MR §§8.1–8.2: sum over `j ≤ J` of the `T_j` parts of the `T₁` integral. -/
def HighFreqTjBoundStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ η : ℝ, 0 < η → η < 1 / 6 →
      ∃ X_min : ℝ, 1 < X_min ∧
        ∀ (X₀ X T : ℝ) (P Q : ℕ → ℝ) (J : ℕ) (f : ℕ → ℂ) (t₁ : ℝ),
          ValidIntervals η X₀ P Q J →
          Real.sqrt X ≤ X₀ → X₀ ≤ X → X_min ≤ X →
          1 ≤ T → T ≤ X / 2 →
          IsCompletelyMultiplicative f →
          (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) →
          |t₁| ≤ X →
          (∀ u : ℝ, |u| ≤ X → primeDist f t₁ X ≤ primeDist f u X) →
          (∫ t in (-T)..T,
              ∑ j ∈ Finset.Icc 1 J,
                if t ∈ mrTjSet f P Q η j ∧ t ∈ highFreqT1 f t₁ X then
                  ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2
                else 0) ≤
            C * (T / (X / Q 1) + 1) *
              (Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η) +
                Real.log X ^ (-(1 / 50 : ℝ)))

/-- MR §8.3: the exceptional-set `U` part of the `T₁` integral (using MRT
Lemma A.5 in place of MR Lemma 3). -/
def HighFreqUBoundStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ η : ℝ, 0 < η → η < 1 / 6 →
      ∃ X_min : ℝ, 1 < X_min ∧
        ∀ (X₀ X T : ℝ) (P Q : ℕ → ℝ) (J : ℕ) (f : ℕ → ℂ) (t₁ : ℝ),
          ValidIntervals η X₀ P Q J →
          Real.sqrt X ≤ X₀ → X₀ ≤ X → X_min ≤ X →
          1 ≤ T → T ≤ X / 2 →
          IsCompletelyMultiplicative f →
          (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) →
          |t₁| ≤ X →
          (∀ u : ℝ, |u| ≤ X → primeDist f t₁ X ≤ primeDist f u X) →
          (∫ t in (-T)..T,
              if t ∈ mrUSet f P Q η J ∧ t ∈ highFreqT1 f t₁ X then
                ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2
              else 0) ≤
            C * (T / (X / Q 1) + 1) *
              (Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η) +
                Real.log X ^ (-(1 / 50 : ℝ)))


/-! ## Elementary API for the `T₁` definitions (card `M02D7A`) -/

/-- `highFreqT1` is measurable: it is either `univ`, or the complement of a closed
interval (`{|t - t₁| ≤ (log X)^{1/16}}`). -/
theorem measurableSet_highFreqT1 (f : ℕ → ℂ) (t₁ X : ℝ) :
    MeasurableSet (highFreqT1 f t₁ X) := by
  by_cases h : (1 / 8 : ℝ) * Real.log (Real.log X) ≤ primeDist f t₁ X
  · have hset : highFreqT1 f t₁ X = Set.univ := by
      ext t
      simp only [highFreqT1, Set.mem_setOf_eq, Set.mem_univ, iff_true]
      exact Or.inl h
    rw [hset]
    exact MeasurableSet.univ
  · have hset : highFreqT1 f t₁ X =
        {t : ℝ | Real.log X ^ ((1 : ℝ) / 16) < |t - t₁|} := by
      ext t
      simp only [highFreqT1, Set.mem_setOf_eq]
      constructor
      · rintro (h1 | h2)
        · exact absurd h1 h
        · exact h2
      · exact Or.inr
    rw [hset]
    have hcont : Continuous fun t : ℝ => |t - t₁| :=
      continuous_abs.comp (continuous_id.sub continuous_const)
    exact measurableSet_Ioi.preimage hcont.measurable

/-- Continuity in `t` of the Dirichlet polynomial `dirPolyTypical P Q J f (1+it) X`.
No hypothesis on `X` is needed: at `n = 0` the summand `f 0 / 0^{1+it}` vanishes
identically, and all other summands are constant times `exp(-it log n)`. -/
theorem continuous_dirPolyTypical_line (P Q : ℕ → ℝ) (J : ℕ) (f : ℕ → ℂ) (X : ℝ) :
    Continuous fun t : ℝ => dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X := by
  unfold dirPolyTypical
  refine continuous_finset_sum _ ?_
  intro n _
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
  · have hn' : (n : ℂ) ≠ 0 := by
      simpa using hn0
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

/-- Nonnegativity of the squared `dirPolyTypical` integrand on the high-frequency set. -/
theorem highFreqMeanSquareIntegrand_nonneg (P Q : ℕ → ℝ) (J : ℕ) (f : ℕ → ℂ)
    (t₁ X t : ℝ) : 0 ≤ highFreqMeanSquareIntegrand P Q J f t₁ t X := by
  unfold highFreqMeanSquareIntegrand
  split_ifs with h
  · exact pow_nonneg (norm_nonneg _) 2
  · exact le_rfl

/-- Integrability on `[-T,T]`: the integrand is the indicator of a measurable set
times a continuous function, hence bounded on the compact interval. -/
theorem highFreqMeanSquareIntegrand_integrableOn (P Q : ℕ → ℝ) (J : ℕ) (f : ℕ → ℂ)
    (t₁ X T : ℝ) :
    IntegrableOn (fun t : ℝ => highFreqMeanSquareIntegrand P Q J f t₁ t X)
      (Set.Icc (-T) T) := by
  have hcont : Continuous fun t : ℝ =>
      ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2 :=
    (continuous_dirPolyTypical_line P Q J f X).norm.pow 2
  have hInt : IntegrableOn (fun t : ℝ =>
      ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2)
      (Set.Icc (-T) T) := hcont.continuousOn.integrableOn_Icc
  have hfun : (fun t : ℝ => highFreqMeanSquareIntegrand P Q J f t₁ t X) =
      (highFreqT1 f t₁ X).indicator (fun t : ℝ =>
        ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2) := by
    funext t
    simp [highFreqMeanSquareIntegrand, Set.indicator]
  rw [hfun]
  exact hInt.indicator (measurableSet_highFreqT1 f t₁ X)

/-- Proof of `HighFreqMeanSquareDefsStatement` (card `M02D7A`). -/
theorem highFreqMeanSquareDefs : HighFreqMeanSquareDefsStatement := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f t₁ X
    exact measurableSet_highFreqT1 f t₁ X
  · intro P Q J f X _hX
    exact continuous_dirPolyTypical_line P Q J f X
  · intro P Q J f t₁ X t
    exact highFreqMeanSquareIntegrand_nonneg P Q J f t₁ X t
  · intro P Q J f t₁ X T
    exact highFreqMeanSquareIntegrand_integrableOn P Q J f t₁ X T

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare
