import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.VinogradovIntegralBound
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemBound

noncomputable section

open scoped BigOperators
open Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-! # Ford Lemma 5.1 (M02D6C2A1CC): shared specification

Pinned definitions and intermediate statements of the `M02D6C2A1CC` split
(`docs/shared/notes/M02D6C2A1CC-split-plan.md`), from Kevin Ford,
*Vinogradov's integral and bounds for the Riemann zeta function*,
Proc. London Math. Soc. (3) 85 (2002), arXiv:1910.08209, Lemma 5.1 (pp. 42--45).
-/

/-! ## Lemma 5.1 definitions (verbatim pin) -/

/-! ### Pinned parent definitions (Ford Lemma 5.1, p. 42) -/

def VKWeight (N M1 M2 t : ℝ) (r s j : ℕ) : ℝ :=
  min (2 * (s : ℝ) * M2 ^ j)
    (2 * (s : ℝ) * M2 ^ j / ((r : ℝ) * (⌊M1⌋₊ : ℝ) ^ j)
      + (s : ℝ) * t * M2 ^ j / (Real.pi * (j : ℝ) * N ^ j)
      + 4 * Real.pi * (j : ℝ) * (2 * N) ^ j / ((r : ℝ) * t * (⌊M1⌋₊ : ℝ) ^ j) + 2)

def VKReductionRHS (N : ℕ) (t M1 M2 : ℝ) (k r s h g : ℕ) (B : Finset ℕ) : ℝ :=
  2 * M1 * M2 + t * (M1 * M2) ^ (k + 1) / ((k : ℝ) * (N : ℝ) ^ k) +
    (N : ℝ) * (M2 / (B.card : ℝ)) ^ ((1 : ℝ) / (r : ℝ)) *
      ( (5 * (r : ℝ)) ^ k * M2 ^ (-(2 * s : ℤ)) *
        ((⌊M1⌋₊ : ℝ) ^ (-(2 * r : ℤ) + ((k * (k + 1) / 2 : ℕ) : ℤ))) *
        (VKCompleteCount r k ⌊M1⌋₊ : ℝ) * (VKIncompleteCount s g h B : ℝ) *
        ∏ j ∈ Finset.Icc h g, VKWeight N M1 M2 t r s j ) ^
          ((1 : ℝ) / (2 * (r : ℝ) * (s : ℝ)))

def VKReductionStatement : Prop :=
  ∀ (N : ℕ), 1 ≤ N → ∀ (t : ℝ), (N : ℝ) ≤ t →
  ∀ (k r s : ℕ), 2 ≤ k → 2 ≤ r → 2 ≤ s →
  ∀ (h g : ℕ), 1 ≤ h → h ≤ g → g ≤ k →
  ∀ (M1 M2 : ℝ), 1 ≤ M1 → M1 ≤ N → 1 ≤ M2 → M2 ≤ N →
  ∀ (B : Finset ℕ), B.Nonempty → (∀ b ∈ B, 1 ≤ b ∧ (b : ℝ) ≤ M2) →
  ∀ (R : ℕ), N < R → R ≤ 2 * N → ∀ (u : ℝ), 0 < u → u ≤ 1 →
    ‖∑ n ∈ Finset.Ioc N R, ((n : ℂ) + (u : ℂ)) ^ (-(t : ℂ) * Complex.I)‖ ≤
      VKReductionRHS N t M1 M2 k r s h g B

/-! ### Shared auxiliary definitions for the split -/

/-- `e(x) = exp(2π i x)`. -/
def VKe (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

/-- Ford's phase coefficient `γ_j = (-1)^j t / (2π j z^j)`. -/
def VKGamma (t z : ℝ) (j : ℕ) : ℝ :=
  (-1 : ℝ) ^ j * t / (2 * Real.pi * (j : ℝ) * z ^ j)

/-- Fourier phase of a term `a b` with `k` Taylor terms. -/
def VKPhaseExp (k : ℕ) (t z : ℝ) (m : ℕ) : ℂ :=
  VKe (∑ j : Fin k, VKGamma t z (j.val + 1) * (m : ℝ) ^ (j.val + 1))

/-- The exponential sum `U` over `1 ≤ a ≤ M`, `b ∈ B`. -/
def VKPhaseSum (k M : ℕ) (t z : ℝ) (B : Finset ℕ) : ℂ :=
  ∑ a ∈ Finset.Icc 1 M, ∑ b ∈ B, VKPhaseExp k t z (a * b)

/-- Distance from `x` to the nearest integer. -/
def VKNearestIntDist (x : ℝ) : ℝ := |x - ((round x : ℤ) : ℝ)|

/-- Power-sum vector `(∑ a_i^j)_{j=1}^k` of a tuple `a ∈ {1,...,M}^r`. -/
def VKPowerVec (k r M : ℕ) (a : Fin r → Fin M) : Fin k → ℤ :=
  fun j => ∑ i : Fin r, ((((a i).val + 1 : ℕ) : ℤ)) ^ (j.val + 1)

/-- The finite set of attainable power-sum vectors. -/
def VKPowerImage (k r M : ℕ) : Finset (Fin k → ℤ) :=
  (Finset.univ : Finset (Fin r → Fin M)).image (VKPowerVec k r M)

/-- `n(c)`: number of `r`-tuples in `{1,...,M}` with power-sum vector `c`. -/
def VKTupleCount (k r M : ℕ) (c : Fin k → ℤ) : ℕ :=
  (Finset.univ.filter (fun a : Fin r → Fin M => VKPowerVec k r M a = c)).card

/-- The `b`-th exponential term attached to a power-sum vector `c`. -/
def VKPhaseTerm (k : ℕ) (t z : ℝ) (b : ℕ) (c : Fin k → ℤ) : ℂ :=
  VKe (∑ j : Fin k, VKGamma t z (j.val + 1) * (b : ℝ) ^ (j.val + 1) * (c j : ℝ))

/-- The inner sum `A_c = ∑_{b ∈ B} ε_b e(∑_j γ_j b^j c_j)`. -/
def VKInnerA (k : ℕ) (t z : ℝ) (B : Finset ℕ) (ε : ℕ → ℂ) (c : Fin k → ℤ) : ℂ :=
  ∑ b ∈ B, ε b * VKPhaseTerm k t z b c

/-- The majorised sum `T = ∑_c |A_c|^{2s}` over the attainable power-sum vectors. -/
def VKT (r k M s : ℕ) (t z : ℝ) (B : Finset ℕ) (ε : ℕ → ℂ) : ℝ :=
  ∑ c ∈ VKPowerImage k r M, ‖VKInnerA k t z B ε c‖ ^ (2 * s)

/-! ## Auxiliary definitions for the proof of Lemma 5.1 -/

structure VKReductionDefsStatement : Prop where
  tupleCount_not_mem : ∀ (k r M : ℕ) (c : Fin k → ℤ),
    c ∉ VKPowerImage k r M → VKTupleCount k r M c = 0
  sum_tupleCount : ∀ (k r M : ℕ),
    ∑ c ∈ VKPowerImage k r M, VKTupleCount k r M c = M ^ r
  sum_tupleCount_sq : ∀ (k r M : ℕ),
    ∑ c ∈ VKPowerImage k r M, VKTupleCount k r M c ^ 2 = VKCompleteCount r k M
  weight_pos : ∀ {N M1 M2 t : ℝ} {r s j : ℕ}, 1 ≤ N → 1 ≤ M1 → 1 ≤ M2 → 1 ≤ t →
    2 ≤ s → 1 ≤ j → 0 < VKWeight N M1 M2 t r s j
  rpow_factor : ∀ (N k r s M C : ℕ) (M2 Jr Js W : ℝ),
    1 ≤ N → 1 ≤ M → 1 ≤ C → 2 ≤ r → 2 ≤ s → 1 ≤ M2 →
    0 ≤ Jr → 0 ≤ Js → 0 ≤ W →
      (N : ℝ) / ((M : ℝ) * (C : ℝ)) *
          ((C : ℝ) ^ (2 * s * (r - 1)) * (M : ℝ) ^ (2 * r * (s - 1)) * Jr *
            ((5 * (r : ℝ)) ^ k * (M : ℝ) ^ (k * (k + 1) / 2) * Js * W)) ^
              ((1 : ℝ) / (2 * (r : ℝ) * (s : ℝ)))
        = (N : ℝ) * (M2 / (C : ℝ)) ^ ((1 : ℝ) / (r : ℝ)) *
            ((5 * (r : ℝ)) ^ k * M2 ^ (-(2 * s : ℤ)) *
              ((M : ℝ) ^ (-(2 * r : ℤ) + ((k * (k + 1) / 2 : ℕ) : ℤ))) *
              Jr * Js * W) ^ ((1 : ℝ) / (2 * (r : ℝ) * (s : ℝ)))

def VKShiftStatement : Prop :=
  ∀ (N : ℕ), 1 ≤ N → ∀ (t : ℝ), (N : ℝ) ≤ t →
  ∀ (k : ℕ), 2 ≤ k →
  ∀ (M1 M2 : ℝ), 1 ≤ M1 → M1 ≤ N → 1 ≤ M2 → M2 ≤ N →
  ∀ (B : Finset ℕ), B.Nonempty → (∀ b ∈ B, 1 ≤ b ∧ (b : ℝ) ≤ M2) →
  ∀ (R : ℕ), N < R → R ≤ 2 * N → ∀ (u : ℝ), 0 < u → u ≤ 1 →
  ∀ (Q : ℝ), (∀ z ∈ Set.Icc (N : ℝ) (2 * (N : ℝ)),
      ‖VKPhaseSum k ⌊M1⌋₊ t z B‖ ≤ Q) →
    ‖∑ n ∈ Finset.Ioc N R, ((n : ℂ) + (u : ℂ)) ^ (-(t : ℂ) * Complex.I)‖ ≤
      (N : ℝ) / ((⌊M1⌋₊ : ℝ) * (B.card : ℝ)) * Q
        + t * (M1 * M2) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * (N : ℝ) ^ k)
        + 2 * M1 * M2

def VKHolderStatement : Prop :=
  ∀ (k r s : ℕ), 2 ≤ k → 2 ≤ r → 2 ≤ s →
  ∀ (M : ℕ), 1 ≤ M →
  ∀ (t z : ℝ), 1 ≤ z →
  ∀ (B : Finset ℕ), B.Nonempty →
    ∃ ε : ℕ → ℂ, (∀ b ∈ B, ‖ε b‖ = 1) ∧
      ‖VKPhaseSum k M t z B‖ ^ (2 * r * s) ≤
        (B.card : ℝ) ^ (2 * s * (r - 1)) * (M : ℝ) ^ (2 * r * (s - 1)) *
          (VKCompleteCount r k M : ℝ) * VKT r k M s t z B ε

structure VKCountStatement : Prop where
  count_small_phase :
    ∀ (K δ γ : ℝ), 0 ≤ K → 0 < δ → 0 < γ →
      ((Finset.Icc (-((⌊K⌋₊ : ℤ))) (⌊K⌋₊ : ℤ)).filter (fun d : ℤ =>
          VKNearestIntDist ((d : ℝ) * γ) < δ)).card
        ≤ 4 * K * δ + 2 * K * γ + 4 * δ / γ + 2
  diff_card_le_weight :
    ∀ (N : ℕ), 1 ≤ N → ∀ (t : ℝ), (N : ℝ) ≤ t →
    ∀ (M : ℕ), 1 ≤ M → ∀ (M2 : ℝ), 1 ≤ M2 → M2 ≤ N →
    ∀ (r s j : ℕ), 2 ≤ r → 2 ≤ s → 1 ≤ j →
    ∀ (z : ℝ), (N : ℝ) ≤ z → z ≤ 2 * (N : ℝ) →
      ((Finset.Icc (-((⌊(s : ℝ) * M2 ^ j - 1⌋₊ : ℤ))) (⌊(s : ℝ) * M2 ^ j - 1⌋₊ : ℤ)).filter
          (fun d : ℤ => VKNearestIntDist ((d : ℝ) * |VKGamma t z j|)
            < 1 / (2 * (r : ℝ) * (M : ℝ) ^ j))).card
        ≤ VKWeight N (M : ℝ) M2 t r s j

/-- Ford's periodic Beurling–Selberg minorant `ℓ(x;w) = max(0, 1 - ‖x‖/w)`. -/
def VKell (x w : ℝ) : ℝ := max 0 (1 - VKNearestIntDist x / w)

/-- Ford's auxiliary Fejér kernel `f_j(x) = (A sin(πx/(2A))/x)^2`, `A = r M^j`. -/
def VKf (A x : ℝ) : ℝ :=
  if x = 0 then (Real.pi / 2) ^ 2 else (A * Real.sin (Real.pi * x / (2 * A)) / x) ^ 2

structure VKFourierStatement : Prop where
  fourier_identity : ∀ (A : ℝ), 1 ≤ A → ∀ (y : ℝ),
    (∑' c : ℤ, VKe ((c : ℝ) * y) * VKf A (c : ℝ)) =
      (Real.pi ^ 2 * A / 2) * VKell y (1 / (2 * A))
  ell_nonneg : ∀ (x w : ℝ), 0 ≤ VKell x w
  ell_le_one : ∀ (x w : ℝ), 0 < w → VKell x w ≤ 1
  ell_eq_zero : ∀ (x w : ℝ), 0 < w → w ≤ VKNearestIntDist x → VKell x w = 0
  f_nonneg : ∀ (A x : ℝ), 0 < A → 0 ≤ VKf A x
  f_ge_one : ∀ (A x : ℝ), 1 ≤ A → 1 ≤ x → x ≤ A → 1 ≤ VKf A x

def VKMajorantStatement : Prop :=
  ∀ (N : ℕ), 1 ≤ N → ∀ (t : ℝ), (N : ℝ) ≤ t →
  ∀ (k r s : ℕ), 2 ≤ k → 2 ≤ r → 2 ≤ s →
  ∀ (h g : ℕ), 1 ≤ h → h ≤ g → g ≤ k →
  ∀ (M : ℕ), 1 ≤ M →
  ∀ (M2 : ℝ), 1 ≤ M2 → M2 ≤ N →
  ∀ (B : Finset ℕ), B.Nonempty → (∀ b ∈ B, 1 ≤ b ∧ (b : ℝ) ≤ M2) →
  ∀ (z : ℝ), (N : ℝ) ≤ z → z ≤ 2 * (N : ℝ) →
  ∀ (ε : ℕ → ℂ), (∀ b ∈ B, ‖ε b‖ = 1) →
    VKT r k M s t z B ε ≤
      (5 * (r : ℝ)) ^ k * (M : ℝ) ^ (k * (k + 1) / 2) *
        (VKIncompleteCount s g h B : ℝ) *
          ∏ j ∈ Finset.Icc h g, VKWeight N (M : ℝ) M2 t r s j
end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
