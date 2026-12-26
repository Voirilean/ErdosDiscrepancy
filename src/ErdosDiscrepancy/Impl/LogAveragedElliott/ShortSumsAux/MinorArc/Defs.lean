import Mathlib
import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Specs.LogAveragedElliott
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.Defs

noncomputable section
open scoped BigOperators Classical
open MeasureTheory
open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Specs.LogAveragedElliott
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.Defs

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MinorArc

/-- `P₁ = W^{200}` of MRT (arXiv:1503.05121v3) Proposition 2.4. -/
def minorP1 (W : ℝ) : ℝ := W ^ (200 : ℕ)

/-- `Q₁ = H / W³` of MRT Proposition 2.4. -/
def minorQ1 (H W : ℝ) : ℝ := H / W ^ (3 : ℕ)

/-- The cutoff index `J` attached to `P₁ = W^{200}`, `Q₁ = H/W³`, `X₀ = √X`. -/
def minorJ (X H W : ℝ) : ℕ :=
  mrtJ (minorP1 W) (minorQ1 H W) (Real.sqrt X)

/-- The typical-factorization set `S = S_{P₁,Q₁,√X,X}` of MRT §3. -/
def minorS (X H W : ℝ) (n : ℕ) : Prop :=
  1 ≤ n ∧ (n : ℝ) ≤ X ∧
    HasTypicalFactors (mrtP (minorP1 W) (minorQ1 H W))
      (mrtQ (minorP1 W) (minorQ1 H W)) (minorJ X H W) n

/-- The auxiliary set `S'` of MRT (3.2): typical factorization for `2 ≤ j ≤ J`. -/
def minorS' (X H W : ℝ) (n : ℕ) : Prop :=
  1 ≤ n ∧ (n : ℝ) ≤ X ∧
    ∀ j ∈ Finset.Icc 2 (minorJ X H W),
      ∃ p : ℕ, p.Prime ∧ p ∣ n ∧
        mrtP (minorP1 W) (minorQ1 H W) j ≤ (p : ℝ) ∧
          (p : ℝ) ≤ mrtQ (minorP1 W) (minorQ1 H W) j

/-- The primes in `[P₁, Q₁]` (the set `𝒫` of MRT §3). -/
def minorPrimes (H W : ℝ) : Finset ℕ :=
  (Finset.Icc (Nat.ceil (minorP1 W)) ⌊minorQ1 H W⌋₊).filter Nat.Prime

/-- Primes in the dyadic block `[P, 2P]` intersected with `[P₁, Q₁]`. -/
def dyadicBlockPrimes (P P1 Q1 : ℝ) : Finset ℕ :=
  (Finset.Icc (Nat.ceil (max P P1)) ⌊min (2 * P) Q1⌋₊).filter Nat.Prime

/-- Dyadic indices `j ≥ 1` needed to cover primes up to `Q₁`. -/
def dyadicIndex (Q1 : ℝ) : Finset ℕ :=
  Finset.Icc 1 (Nat.floor (Real.log Q1 / Real.log 2) + 1)

/-- Dyadic indices whose blocks meet `[P₁, Q₁]` (so the block summand is nonempty). -/
def dyadicActiveIndex (H W : ℝ) : Finset ℕ :=
  by
    classical
    exact (dyadicIndex (minorQ1 H W)).filter
      (fun j => minorP1 W ≤ 2 * (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j ≤ minorQ1 H W)

/-- Union of the dyadic blocks covering `[P₁, Q₁]`. -/
def dyadicCover (H W : ℝ) : Finset ℕ :=
  by
    classical
    exact (dyadicActiveIndex H W).biUnion
      (fun j => dyadicBlockPrimes ((2 : ℝ) ^ j) (minorP1 W) (minorQ1 H W))

/-- Distance from a real number to the nearest integer. -/
def distToInt (z : ℝ) : ℝ := |z - (Int.floor (z + (1 / 2 : ℝ)) : ℝ)|

/-- `min(M, 1/‖z‖)`, with value `M` when `z` is an integer (so `‖z‖ = 0`). -/
def minInvDist (M z : ℝ) : ℝ :=
  if distToInt z = 0 then M else min M (1 / distToInt z)

/-- The window integral `∫_{y-H}^{y} θ(x) dx`, i.e. `∫_ℝ θ(x) 1_{x ≤ y ≤ x+H} dx`. -/
noncomputable def thetaWindow (H : ℝ) (θ : ℝ → ℂ) (y : ℝ) : ℂ :=
  ∫ x in (y - H)..y, θ x

/-- Inner block sum `B_m` of the fourth-moment expansion. -/
noncomputable def blockB (X H : ℝ) (g : ℕ → ℂ) (α : ℝ) (θ : ℝ → ℂ)
    (Qset : Finset ℕ) (m : ℕ) : ℂ :=
  ∑ p ∈ Qset,
    if (m : ℝ) * (p : ℝ) ≤ X then
      g p * stdExp (((m : ℝ) * (p : ℝ)) * α) * thetaWindow H θ ((m : ℝ) * (p : ℝ))
    else 0

/-- The dyadic block quantity `T_P` of MRT §3. -/
noncomputable def dyadicT (X H W : ℝ) (g : ℕ → ℂ) (α : ℝ) (θ : ℝ → ℂ)
    (P : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 ⌊X / P⌋₊,
    ‖blockB X H g α θ (dyadicBlockPrimes P (minorP1 W) (minorQ1 H W)) m‖

/-- The short sum `∑_{x ≤ n ≤ x+H} 1_S(n) g(n) e(αn)`. -/
noncomputable def shortMinorSum (X H W : ℝ) (g : ℕ → ℂ) (α : ℝ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc (Nat.ceil x) ⌊x + H⌋₊,
    if minorS X H W n then g n * stdExp ((n : ℝ) * α) else 0

/-- The left-hand side of MRT (3.1) for `d = 1`. -/
noncomputable def minorIntegral (X H W : ℝ) (g : ℕ → ℂ) (α : ℝ)
    (θ : ℝ → ℂ) : ℂ :=
  ∫ x : ℝ, θ x * shortMinorSum X H W g α x

/-- The assumptions on `X, H, W` from MRT Proposition 2.4. -/
def MinorArcScales (X H W : ℝ) : Prop :=
  10 ≤ X ∧ 10 ≤ H ∧ 10 ≤ W ∧
    (Real.log H) ^ (5 : ℕ) ≤ W ∧
    W ≤ Real.rpow H (1 / 250 : ℝ) ∧
    W ≤ Real.rpow (Real.log X) (1 / 125 : ℝ)

/-- The non-pretentiousness hypothesis (2.3) with scale parameter `W`. -/
def MinorArcNonPretentious (X W : ℝ) (g : ℕ → ℂ) : Prop :=
  ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ W →
    ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ X →
      W ≤ Real.exp (pretentiousDist g χ t X / 3)

/-- The minor-arc approximation data for `α`: `W < q ≤ H/W`, `(a,q) = 1`,
`|α - a/q| ≤ W/(qH)`. -/
def MinorArcApprox (H W α : ℝ) (a : ℤ) (q : ℕ) : Prop :=
  0 < q ∧ W < (q : ℝ) ∧ (q : ℝ) ≤ H / W ∧
    Nat.Coprime a.natAbs q ∧
    |α - (a : ℝ) / (q : ℝ)| ≤ W / ((q : ℝ) * H)

/-- The complete statement of the minor-arc estimate (MRT §3, (3.1), `d = 1`). -/
def MinorArcStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (X H W : ℝ), MinorArcScales X H W →
    ∀ (g : ℕ → ℂ), IsCompletelyMultiplicative g →
      (∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ 1) →
      MinorArcNonPretentious X W g →
    ∀ (α : ℝ) (a : ℤ) (q : ℕ), MinorArcApprox H W α a q →
    ∀ (θ : ℝ → ℂ), Measurable θ → (∀ x : ℝ, ‖θ x‖ ≤ 1) →
      (∀ x : ℝ, θ x ≠ 0 → x ∈ Set.Icc (0 : ℝ) X) →
      ‖minorIntegral X H W g α θ‖ ≤
        C * (Real.rpow (Real.log H) (1 / 4 : ℝ) * Real.log (Real.log H) /
              Real.rpow W (1 / 4 : ℝ)) * (H * X)

/-- Corrected Ramaré identity (MRT (3.2), with the `1_{p∤m}` correction) for `d = 1`. -/
def RamareIdentityStatement : Prop :=
  ∀ (X H W : ℝ), MinorArcScales X H W →
    ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ X →
      (if minorS X H W n then (1 : ℝ) else 0) =
        (if minorS' X H W n then
          ∑ p ∈ (minorPrimes H W).filter (fun p => p ∣ n),
            (1 : ℝ) / (((if p ∣ n / p then (0 : ℝ) else 1) +
              (countPrimesIn (minorP1 W) (minorQ1 H W) (n / p) : ℝ)))
        else 0)

/-- Elementary dyadic bookkeeping for `[P₁, Q₁]`: reciprocal log sum and prime cover. -/
def DyadicBookkeepingStatement : Prop :=
  (∃ C : ℝ, 0 < C ∧
    ∀ (H W : ℝ), 10 ≤ H → 10 ≤ W →
      (Real.log H) ^ (5 : ℕ) ≤ W → W ≤ Real.rpow H (1 / 250 : ℝ) →
      ∑ j ∈ dyadicActiveIndex H W, (1 : ℝ) / Real.log ((2 : ℝ) ^ j) ≤
        C * Real.log (Real.log H)) ∧
  (∀ (H W : ℝ), 10 ≤ H → 10 ≤ W →
      (Real.log H) ^ (5 : ℕ) ≤ W → W ≤ Real.rpow H (1 / 250 : ℝ) →
      ∀ p : ℕ, p ∈ dyadicCover H W ↔ p ∈ minorPrimes H W) ∧
  (∀ (H W : ℝ), 10 ≤ H → 10 ≤ W →
      (Real.log H) ^ (5 : ℕ) ≤ W → W ≤ Real.rpow H (1 / 250 : ℝ) →
      ∀ j ∈ dyadicActiveIndex H W,
        ∀ p ∈ dyadicBlockPrimes ((2 : ℝ) ^ j) (minorP1 W) (minorQ1 H W),
          p.Prime ∧ minorP1 W ≤ (p : ℝ) ∧ (p : ℝ) ≤ minorQ1 H W ∧
            (2 : ℝ) ^ j ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * (2 : ℝ) ^ j)

/-- Reduction of (3.1) to the dyadic block sums `T_{2^j}` plus the replacement error. -/
def DyadicReductionStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (X H W : ℝ), MinorArcScales X H W →
    ∀ (g : ℕ → ℂ), IsCompletelyMultiplicative g →
      (∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ 1) →
    ∀ (α : ℝ),
    ∀ (θ : ℝ → ℂ), Measurable θ → (∀ x : ℝ, ‖θ x‖ ≤ 1) →
      (∀ x : ℝ, θ x ≠ 0 → x ∈ Set.Icc (0 : ℝ) X) →
      ‖minorIntegral X H W g α θ‖ ≤
        ∑ j ∈ dyadicActiveIndex H W,
          (dyadicT X H W g α θ ((2 : ℝ) ^ j) +
              C * (H * X / (2 : ℝ) ^ j))

/-- Volume bound for the tube of quadruples `(x₁,x₂,x₃,x₄)` supporting the fourth moment. -/
def tubeSet (X H : ℝ) (p1 p2 p3 p4 : ℕ) :
    Set (ℝ × ℝ × ℝ × ℝ) :=
  {x | (0 ≤ x.1 ∧ x.1 ≤ X) ∧ (0 ≤ x.2.1 ∧ x.2.1 ≤ X) ∧
       (0 ≤ x.2.2.1 ∧ x.2.2.1 ≤ X) ∧ (0 ≤ x.2.2.2 ∧ x.2.2.2 ≤ X) ∧
       ∃ m : ℕ,
         ((m : ℝ) * (p1 : ℝ) - H ≤ x.1 ∧ x.1 ≤ (m : ℝ) * (p1 : ℝ)) ∧
         ((m : ℝ) * (p2 : ℝ) - H ≤ x.2.1 ∧ x.2.1 ≤ (m : ℝ) * (p2 : ℝ)) ∧
         ((m : ℝ) * (p3 : ℝ) - H ≤ x.2.2.1 ∧ x.2.2.1 ≤ (m : ℝ) * (p3 : ℝ)) ∧
         ((m : ℝ) * (p4 : ℝ) - H ≤ x.2.2.2 ∧ x.2.2.2 ≤ (m : ℝ) * (p4 : ℝ))}

def TubeVolumeStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (X H : ℝ), 1 ≤ X → 1 ≤ H →
    ∀ (p1 p2 p3 p4 : ℕ),
      (1 ≤ p1 ∧ p1 ≤ p2 ∧ p2 ≤ p3 ∧ p3 ≤ p4 ∧
        (p4 : ℝ) ≤ 2 * (p1 : ℝ)) →
      (volume (tubeSet X H p1 p2 p3 p4)).toReal ≤ C * X * H ^ 3

/-- Fourth-moment bound reducing `Σ_m |B_m|^4` to the representation-weighted
Vinogradov sum. -/
def FourthMomentStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (X H P : ℝ), 1 ≤ X → 1 ≤ H → 1 ≤ P → P ≤ H →
    ∀ (g : ℕ → ℂ), (∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ 1) →
    ∀ (α : ℝ) (θ : ℝ → ℂ), Measurable θ → (∀ x : ℝ, ‖θ x‖ ≤ 1) →
      (∀ x : ℝ, θ x ≠ 0 → x ∈ Set.Icc (0 : ℝ) X) →
    ∀ (Qset : Finset ℕ),
      (∀ p ∈ Qset, p.Prime ∧ P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * P) →
      ∑ m ∈ Finset.Icc 1 ⌊X / P⌋₊,
          ‖blockB X H g α θ Qset m‖ ^ 4 ≤
        C * (X * H ^ 3) *
          (∑ p1 ∈ Qset, ∑ p2 ∈ Qset, ∑ p3 ∈ Qset, ∑ p4 ∈ Qset,
            minInvDist (H / P)
              ((((p1 : ℤ) + (p2 : ℤ) - (p3 : ℤ) - (p4 : ℤ)) : ℤ) * α))

/-- Number of prime pairs `p, N-p` with `P ≤ p ≤ 2P`. -/
def primePairCount (P : ℝ) (N : ℕ) : ℕ :=
  ((Finset.Icc (Nat.ceil P) ⌊2 * P⌋₊).filter
    (fun p => p.Prime ∧ p < N ∧ (N - p).Prime)).card

/-- Upper-bound sieve estimate for prime pairs (MRT footnote 5 / Montgomery–Vaughan
Theorem 3.13). -/
def PrimePairUpperStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (P : ℝ), 3 ≤ P →
    ∀ N : ℕ, 2 ≤ N → (N : ℝ) ≤ 4 * P →
      (primePairCount P N : ℝ) ≤
        C * ((N : ℝ) / (Nat.totient N : ℝ)) * P / (Real.log P) ^ 2

/-- Quadruples of primes in `[P,2P]` with `p₁+p₂-p₃-p₄ = n`. -/
def primeQuadSet (P : ℝ) (n : ℤ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  let R := Finset.Icc (Nat.ceil P) ⌊2 * P⌋₊
  let S := (R.product R).product (R.product R)
  S.filter (fun x =>
    x.1.1.Prime ∧ x.1.2.Prime ∧ x.2.1.Prime ∧ x.2.2.Prime ∧
      ((x.1.1 : ℤ) + (x.1.2 : ℤ) - (x.2.1 : ℤ) - (x.2.2 : ℤ)) = n)

/-- Four-prime representation bound (MRT footnote 5). -/
def PrimeQuadRepStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (P : ℝ), 3 ≤ P → ∀ n : ℤ,
      ((primeQuadSet P n).card : ℝ) ≤ C * P ^ 3 / (Real.log P) ^ 4

/-- Vinogradov's lemma (Iwaniec–Kowalski, p. 346) for `α` near a rational `a/q`. -/
def VinogradovStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (P q : ℕ) (H : ℝ) (α : ℝ) (a : ℤ),
      1 ≤ P → 1 ≤ q → 0 < H →
      Nat.Coprime a.natAbs q →
      |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 →
      ∑ n ∈ Finset.Icc 0 (4 * P), minInvDist (H / (P : ℝ)) ((n : ℝ) * α) ≤
        C * (((P : ℝ) / (q : ℝ) + 1) *
          (H / (P : ℝ) + (q : ℝ) * Real.log (q : ℝ)))

/-! ### Proofs of the Ramaré identity and the dyadic bookkeeping -/

private lemma minorP1_nonneg {W : ℝ} (hW : 0 ≤ W) : 0 ≤ minorP1 W := pow_nonneg hW _

private lemma minorQ1_nonneg {H W : ℝ} (hH : 0 ≤ H) (hW : 0 ≤ W) : 0 ≤ minorQ1 H W :=
  div_nonneg hH (pow_nonneg hW _)

private lemma one_le_minorJ {X H W : ℝ} (h : MinorArcScales X H W) : 1 ≤ minorJ X H W := by
  obtain ⟨hX, hH, hW, hHW, _, hWX⟩ := h
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hlogH : 2 ≤ Real.log H := by
    have h1 : Real.exp 2 ≤ H := by
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      have h3 := Real.exp_one_lt_d9
      have h4 := Real.exp_pos 1
      nlinarith
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ Real.log H := Real.log_le_log (Real.exp_pos 2) h1
  have hW125 : W ^ 125 ≤ Real.log X := by
    have h1 : W ^ 125 ≤ (Real.rpow (Real.log X) (1 / 125 : ℝ)) ^ 125 :=
      pow_le_pow_left₀ (by linarith) hWX 125
    have h2 : (Real.rpow (Real.log X) (1 / 125 : ℝ)) ^ 125 = Real.log X := by
      have e : (1 / 125 : ℝ) = ((125 : ℕ) : ℝ)⁻¹ := by norm_num
      show (Real.log X ^ (1 / 125 : ℝ)) ^ 125 = Real.log X
      rw [e]
      exact Real.rpow_inv_natCast_pow hlogX (by norm_num)
    linarith
  have h625 : (Real.log H) ^ 625 ≤ Real.log X := by
    have h1 : ((Real.log H) ^ 5) ^ 125 ≤ W ^ 125 :=
      pow_le_pow_left₀ (pow_nonneg (by linarith) _) hHW 125
    rw [← pow_mul] at h1
    exact le_trans h1 hW125
  have hsq : 2 * (Real.log H) ^ 2 ≤ Real.log X := by
    have h1 : (2 : ℝ) ^ 1 ≤ (Real.log H) ^ 623 :=
      le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
        (pow_le_pow_left₀ (by norm_num) hlogH 623)
    have h2 : (Real.log H) ^ 625 = (Real.log H) ^ 623 * (Real.log H) ^ 2 := by
      rw [← pow_add]
    rw [pow_one] at h1
    have h3 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (Real.log H))
    linarith
  have hQ : mrtQ (minorP1 W) (minorQ1 H W) 1 ≤
      Real.exp (Real.sqrt (Real.log (Real.sqrt X))) := by
    rw [mrtQ_one]
    have h1 : minorQ1 H W ≤ H := by
      unfold minorQ1
      exact div_le_self (by linarith) (one_le_pow₀ (by linarith))
    have h2 : Real.log H ≤ Real.sqrt (Real.log (Real.sqrt X)) := by
      rw [Real.log_sqrt (by linarith)]
      exact Real.le_sqrt_of_sq_le (by linarith)
    calc minorQ1 H W ≤ H := h1
      _ = Real.exp (Real.log H) := (Real.exp_log (by linarith)).symm
      _ ≤ _ := Real.exp_le_exp.2 h2
  unfold minorJ mrtJ
  exact Nat.le_findGreatest (Nat.le_add_left 1 _) hQ

private lemma mem_minorPrimes {H W : ℝ} (hH : 0 ≤ H) (hW : 0 ≤ W) {p : ℕ} :
    p ∈ minorPrimes H W ↔ p.Prime ∧ minorP1 W ≤ (p : ℝ) ∧ (p : ℝ) ≤ minorQ1 H W := by
  unfold minorPrimes
  rw [Finset.mem_filter, Finset.mem_Icc, Nat.ceil_le,
    Nat.le_floor_iff (minorQ1_nonneg hH hW)]
  tauto

private lemma countPrimesIn_eq (P Q : ℝ) (n : ℕ) :
    countPrimesIn P Q n =
      (n.primeFactors.filter fun p : ℕ => P ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q).card := by
  classical
  unfold countPrimesIn
  rw [← Finset.card_image_of_injective _ (Nat.cast_injective (R := ℝ))]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_image, Finset.bind_def, Finset.pure_def,
    Finset.mem_sup, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, h⟩
    exact ⟨a, ⟨ha, h⟩, rfl⟩
  · rintro ⟨a, ⟨ha, h⟩, rfl⟩
    exact ⟨⟨a, ha, rfl⟩, h⟩

private lemma countPrimesIn_eq_add (P Q : ℝ) {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hpn : p ∣ n)
    (hP : P ≤ (p : ℝ)) (hQ : (p : ℝ) ≤ Q) :
    countPrimesIn P Q n = (if p ∣ n / p then 0 else 1) + countPrimesIn P Q (n / p) := by
  classical
  have hnp : n / p * p = n := Nat.div_mul_cancel hpn
  have hm : n / p ≠ 0 := by
    intro h
    rw [h, zero_mul] at hnp
    exact hn hnp.symm
  have hpf : n.primeFactors = insert p (n / p).primeFactors := by
    conv_lhs => rw [← hnp]
    rw [Nat.primeFactors_mul hm hp.ne_zero, hp.primeFactors, Finset.union_comm,
      ← Finset.insert_eq]
  rw [countPrimesIn_eq, countPrimesIn_eq, hpf, Finset.filter_insert, if_pos ⟨hP, hQ⟩]
  by_cases h : p ∣ n / p
  · have hmem : p ∈ (n / p).primeFactors.filter fun q : ℕ => P ≤ (q : ℝ) ∧ (q : ℝ) ≤ Q :=
      Finset.mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨hp, h, hm⟩, hP, hQ⟩
    rw [if_pos h, Finset.insert_eq_of_mem hmem, zero_add]
  · have hmem : p ∉ (n / p).primeFactors.filter fun q : ℕ => P ≤ (q : ℝ) ∧ (q : ℝ) ≤ Q :=
      fun hc => h (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.1 hc).1)
    rw [if_neg h, Finset.card_insert_of_not_mem hmem, add_comm]

theorem ramare_identity : RamareIdentityStatement := by
  classical
  intro X H W hs n hn hnX
  have hJ := one_le_minorJ hs
  have hH : (0 : ℝ) ≤ H := by linarith [hs.2.1]
  have hW : (0 : ℝ) ≤ W := by linarith [hs.2.2.1]
  have hn0 : n ≠ 0 := by omega
  set T := (minorPrimes H W).filter (fun p => p ∣ n) with hT
  have hsplit : minorS X H W n ↔ minorS' X H W n ∧ T.Nonempty := by
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨h1, h2, fun j hj => h3 j ?_⟩, ?_⟩
      · rw [Finset.mem_Icc] at hj ⊢
        exact ⟨by omega, hj.2⟩
      · obtain ⟨p, hp, hpn, hP, hQ⟩ := h3 1 (Finset.mem_Icc.2 ⟨le_rfl, hJ⟩)
        rw [mrtP_one] at hP
        rw [mrtQ_one] at hQ
        exact ⟨p, Finset.mem_filter.2 ⟨(mem_minorPrimes hH hW).2 ⟨hp, hP, hQ⟩, hpn⟩⟩
    · rintro ⟨⟨h1, h2, h3⟩, p, hp⟩
      refine ⟨h1, h2, fun j hj => ?_⟩
      rw [Finset.mem_Icc] at hj
      rcases eq_or_lt_of_le hj.1 with h | h
      · obtain ⟨hpP, hpn⟩ := Finset.mem_filter.1 hp
        obtain ⟨hpr, hP, hQ⟩ := (mem_minorPrimes hH hW).1 hpP
        subst h
        exact ⟨p, hpr, hpn, by rwa [mrtP_one], by rwa [mrtQ_one]⟩
      · exact h3 j (Finset.mem_Icc.2 ⟨by omega, hj.2⟩)
  have hcount : countPrimesIn (minorP1 W) (minorQ1 H W) n = T.card := by
    rw [countPrimesIn_eq]
    congr 1
    ext p
    rw [hT, Finset.mem_filter, Finset.mem_filter, mem_minorPrimes hH hW,
      Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hp, hpn, _⟩, hPQ⟩
      exact ⟨⟨hp, hPQ⟩, hpn⟩
    · rintro ⟨⟨hp, hPQ⟩, hpn⟩
      exact ⟨⟨hp, hpn, hn0⟩, hPQ⟩
  have hsum : ∑ p ∈ T, (1 : ℝ) / (((if p ∣ n / p then (0 : ℝ) else 1) +
      (countPrimesIn (minorP1 W) (minorQ1 H W) (n / p) : ℝ))) = ∑ _p ∈ T, (1 : ℝ) / T.card := by
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨hpP, hpn⟩ := Finset.mem_filter.1 hp
    obtain ⟨hpr, hP, hQ⟩ := (mem_minorPrimes hH hW).1 hpP
    rw [← hcount, countPrimesIn_eq_add _ _ hn0 hpr hpn hP hQ]
    push_cast
    rfl
  by_cases hS' : minorS' X H W n
  · rw [if_pos hS', hsum, Finset.sum_const, nsmul_eq_mul]
    by_cases hne : T.Nonempty
    · rw [if_pos (hsplit.2 ⟨hS', hne⟩)]
      have : (T.card : ℝ) ≠ 0 := by
        exact_mod_cast (Finset.card_pos.2 hne).ne'
      field_simp
    · rw [if_neg (fun h => hne (hsplit.1 h).2)]
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp [hne]
  · rw [if_neg hS', if_neg (fun h => hS' (hsplit.1 h).1)]

private lemma mem_dyadicBlockPrimes {P P1 Q1 : ℝ} (hQ1 : 0 ≤ Q1) (hP : 0 ≤ P) {p : ℕ} :
    p ∈ dyadicBlockPrimes P P1 Q1 ↔
      p.Prime ∧ P1 ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q1 ∧ P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * P := by
  unfold dyadicBlockPrimes
  rw [Finset.mem_filter, Finset.mem_Icc, Nat.ceil_le,
    Nat.le_floor_iff (le_min (by linarith) hQ1), max_le_iff, le_min_iff]
  tauto

theorem dyadic_bookkeeping : DyadicBookkeepingStatement := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    refine ⟨4 / Real.log 2, by positivity, fun H W hH hW hHW hWH => ?_⟩
    have hH0 : (0 : ℝ) < H := by linarith
    have hW65 : (32 : ℝ) ≤ W := by
      have h1 : (2 : ℝ) ≤ Real.log H := by
        have h2 : Real.exp 2 ≤ H := by
          have h3 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
            rw [← Real.exp_add]; norm_num
          have h4 := Real.exp_one_lt_d9
          have h5 := Real.exp_pos 1
          nlinarith
        calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
          _ ≤ Real.log H := Real.log_le_log (Real.exp_pos 2) h2
      have h6 : (2 : ℝ) ^ 5 ≤ (Real.log H) ^ 5 := pow_le_pow_left₀ (by norm_num) h1 5
      norm_num at h6
      linarith
    -- `log H` is large
    have hlogH : 27 ≤ Real.log H := by
      have h1 : W ^ 250 ≤ H := by
        have h2 : W ^ 250 ≤ (Real.rpow H (1 / 250 : ℝ)) ^ 250 :=
          pow_le_pow_left₀ (by linarith) hWH 250
        have h3 : (Real.rpow H (1 / 250 : ℝ)) ^ 250 = H := by
          have e : (1 / 250 : ℝ) = ((250 : ℕ) : ℝ)⁻¹ := by norm_num
          show (H ^ (1 / 250 : ℝ)) ^ 250 = H
          rw [e]
          exact Real.rpow_inv_natCast_pow hH0.le (by norm_num)
        linarith
      have h4 : Real.log (W ^ 250) ≤ Real.log H :=
        Real.log_le_log (pow_pos (by linarith) _) h1
      rw [Real.log_pow] at h4
      have h5 : Real.log 2 ≤ Real.log W := Real.log_le_log (by norm_num) (by linarith)
      have h6 := Real.log_two_gt_d9
      push_cast at h4
      linarith
    have hloglog : 1 ≤ Real.log (Real.log H) := by
      have h1 : Real.exp 1 ≤ Real.log H := by
        have := Real.exp_one_lt_d9
        linarith
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ _ := Real.log_le_log (Real.exp_pos 1) h1
    have hQ0 : 0 < minorQ1 H W := div_pos hH0 (pow_pos (by linarith) _)
    have hQH : minorQ1 H W ≤ H := by
      unfold minorQ1
      exact div_le_self hH0.le (one_le_pow₀ (by linarith))
    set N := Nat.floor (Real.log (minorQ1 H W) / Real.log 2) + 1 with hN
    have hN3 : (N : ℝ) ≤ 3 * Real.log H := by
      have h1 : Real.log (minorQ1 H W) / Real.log 2 ≤ 2 * Real.log H := by
        rw [div_le_iff₀ hl2]
        have h2 : Real.log (minorQ1 H W) ≤ Real.log H := Real.log_le_log hQ0 hQH
        have h3 := Real.log_two_gt_d9
        nlinarith
      have h4 : (Nat.floor (Real.log (minorQ1 H W) / Real.log 2) : ℝ) ≤ 2 * Real.log H := by
        rcases le_or_lt 0 (Real.log (minorQ1 H W) / Real.log 2) with h | h
        · exact le_trans (Nat.floor_le h) h1
        · rw [Nat.floor_of_nonpos h.le, Nat.cast_zero]; linarith
      rw [hN]
      push_cast
      linarith
    have hN1 : (1 : ℝ) ≤ N := by
      rw [hN]; push_cast; linarith [(Nat.cast_nonneg (Nat.floor
        (Real.log (minorQ1 H W) / Real.log 2)) : (0 : ℝ) ≤ _)]
    have hsub : dyadicActiveIndex H W ⊆ Finset.Icc 1 N := by
      intro j hj
      unfold dyadicActiveIndex dyadicIndex at hj
      exact (Finset.mem_filter.1 hj).1
    have hharm : ∑ j ∈ Finset.Icc 1 N, ((j : ℝ))⁻¹ ≤ 1 + Real.log N := by
      have h := harmonic_le_one_add_log N
      rw [harmonic_eq_sum_Icc] at h
      push_cast at h
      exact h
    have hlogN : Real.log N ≤ 2 + Real.log (Real.log H) := by
      have h1 : Real.log N ≤ Real.log (3 * Real.log H) := Real.log_le_log (by linarith) hN3
      rw [Real.log_mul (by norm_num) (by linarith)] at h1
      have h2 : Real.log 3 ≤ 2 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
        linarith
      linarith
    calc ∑ j ∈ dyadicActiveIndex H W, (1 : ℝ) / Real.log ((2 : ℝ) ^ j)
        ≤ ∑ j ∈ Finset.Icc 1 N, (1 : ℝ) / Real.log ((2 : ℝ) ^ j) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => ?_
          exact div_nonneg zero_le_one (Real.log_nonneg (one_le_pow₀ (by norm_num)))
      _ = (∑ j ∈ Finset.Icc 1 N, ((j : ℝ))⁻¹) / Real.log 2 := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Real.log_pow, one_div, mul_inv, div_eq_mul_inv]
      _ ≤ (4 * Real.log (Real.log H)) / Real.log 2 := by
          refine div_le_div_of_nonneg_right ?_ hl2.le
          linarith
      _ = 4 / Real.log 2 * Real.log (Real.log H) := by ring
  · intro H W hH hW _ _ p
    have hH0 : (0 : ℝ) ≤ H := by linarith
    have hW0 : (0 : ℝ) ≤ W := by linarith
    have hQ := minorQ1_nonneg hH0 hW0
    rw [mem_minorPrimes hH0 hW0]
    unfold dyadicCover
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨j, _, hp⟩
      obtain ⟨hpr, h1, h2, _⟩ := (mem_dyadicBlockPrimes hQ (by positivity)).1 hp
      exact ⟨hpr, h1, h2⟩
    · rintro ⟨hpr, h1, h2⟩
      set j := Nat.log 2 p with hj
      have hlo : 2 ^ j ≤ p := Nat.pow_log_le_self 2 hpr.ne_zero
      have hhi : p < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) p
      have hlo' : (2 : ℝ) ^ j ≤ (p : ℝ) := by exact_mod_cast hlo
      have hhi' : (p : ℝ) ≤ 2 * (2 : ℝ) ^ j := by
        have h : p ≤ 2 ^ (j + 1) := hhi.le
        rw [pow_succ'] at h
        exact_mod_cast h
      have hj1 : 1 ≤ j := by
        refine Nat.le_log_of_pow_le (by norm_num) ?_
        rw [pow_one]
        exact hpr.two_le
      have hjidx : j ≤ Nat.floor (Real.log (minorQ1 H W) / Real.log 2) + 1 := by
        have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have h3 : (j : ℝ) ≤ Real.log (minorQ1 H W) / Real.log 2 := by
          rw [le_div_iff₀ hl2, ← Real.log_pow]
          exact Real.log_le_log (by positivity) (le_trans hlo' h2)
        have h4 : j ≤ Nat.floor (Real.log (minorQ1 H W) / Real.log 2) := Nat.le_floor h3
        omega
      refine ⟨j, ?_, (mem_dyadicBlockPrimes hQ (by positivity)).2 ⟨hpr, h1, h2, hlo', hhi'⟩⟩
      unfold dyadicActiveIndex dyadicIndex
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hj1, hjidx⟩, le_trans h1 hhi', le_trans hlo' h2⟩
  · intro H W hH hW _ _ j _ p hp
    have hQ := minorQ1_nonneg (show (0 : ℝ) ≤ H by linarith) (show (0 : ℝ) ≤ W by linarith)
    exact (mem_dyadicBlockPrimes hQ (by positivity)).1 hp

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MinorArc
