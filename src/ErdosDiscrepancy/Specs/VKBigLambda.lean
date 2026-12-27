import ErdosDiscrepancy.Specs.VKReduction

noncomputable section

open scoped BigOperators
open Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-! # Ford Lemma 5.2 (`M02D6C2A1CD`): shared definitions and statement pins

This file collects the parameter choices and exact statement predicates for the
split of card `M02D6C2A1CD` (Ford, arXiv:1910.08209, Lemma 5.2: exponential sum
bound for `lambda >= 220` and `N >= e^{300 lambda^2}`, existential constants).
All definitions are in the namespace
`ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux`.
-/

/-- Parameter `mu_1 = 1/4` (Ford's `0.1905` is weakened; any admissible rational
choice works since the final constants are existential). -/
def VKBigMu1 : ℝ := 1 / 4

/-- Parameter `mu_2 = 1/5`. -/
def VKBigMu2 : ℝ := 1 / 5

/-- Parameter `phi = g / lambda = 4/3`. -/
def VKBigPhi : ℝ := 4 / 3

/-- Parameter `gamma = h / lambda = 5/4`. -/
def VKBigGamma : ℝ := 5 / 4

/-- Parameter `sigma = 1/2` in `s = floor(sigma h (t-1)) + 1`. -/
def VKBigSigma : ℝ := 1 / 2

/-- Auxiliary constant `D = 30` for Ford Theorem 4. -/
def VKBigD : ℝ := 30

/-- The integer `k = floor(lambda / (1 - mu_1 - mu_2) + 0.000003)`. -/
def VKBigK (lam : ℝ) : ℕ := ⌊lam / (1 - VKBigMu1 - VKBigMu2) + 0.000003⌋₊

/-- The integer `g = floor(phi lambda + 1/2)`. -/
def VKBigG (lam : ℝ) : ℕ := ⌊VKBigPhi * lam + 1 / 2⌋₊

/-- The integer `h = floor(gamma lambda + 1/2)`. -/
def VKBigH (lam : ℝ) : ℕ := ⌊VKBigGamma * lam + 1 / 2⌋₊

/-- The integer `T = g - h + 1` (Ford's `t = g - h + 1`). -/
def VKBigT (lam : ℝ) : ℕ := VKBigG lam - VKBigH lam + 1

/-- The integer `s = floor(sigma h (T-1)) + 1`. -/
def VKBigS (lam : ℝ) : ℕ :=
  ⌊VKBigSigma * (VKBigH lam : ℝ) * ((VKBigT lam : ℝ) - 1)⌋₊ + 1

/-- `eta = 1 / (6 g^{3/2})` (the choice `xi = 6` of Ford's `eta = 1/(xi g^{3/2})`). -/
def VKBigEta (lam : ℝ) : ℝ := 1 / (6 * (VKBigG lam : ℝ) ^ (3 / 2 : ℝ))

/-- `M1 = N^{mu_1}`. -/
def VKBigM1 (N : ℕ) : ℝ := (N : ℝ) ^ VKBigMu1

/-- `M2 = N^{mu_2}`. -/
def VKBigM2 (N : ℕ) : ℝ := (N : ℝ) ^ VKBigMu2

/-- The smooth set `B = C(M2, M2^eta)`. -/
def VKBigB (N : ℕ) (lam : ℝ) : Finset ℕ :=
  VKSmoothSet (VKBigM2 N) ((VKBigM2 N) ^ (VKBigEta lam))

/-- The exponent `H = sum_{j=h}^g min(j mu_2, j - lambda, lambda - j(1-mu_1-mu_2))`
of Ford (5.11). -/
def VKBigHH (lam : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc (VKBigH lam) (VKBigG lam),
    min (min ((j : ℝ) * VKBigMu2) ((j : ℝ) - lam))
      (lam - (j : ℝ) * (1 - VKBigMu1 - VKBigMu2))

/-- The exponent `E2 = t(t-1)/2 + eta s^2/(2t) + h t exp(-s/(h t))` of Ford (5.18). -/
def VKBigE2 (lam : ℝ) : ℝ :=
  (VKBigT lam : ℝ) * ((VKBigT lam : ℝ) - 1) / 2
    + VKBigEta lam * (VKBigS lam : ℝ) ^ 2 / (2 * (VKBigT lam : ℝ))
    + (VKBigH lam : ℝ) * (VKBigT lam : ℝ) *
        Real.exp (-(VKBigS lam : ℝ) / ((VKBigH lam : ℝ) * (VKBigT lam : ℝ)))

/-- Ford's `log C2` in (5.18), specialised to the parameter choices of this split. -/
def VKBigLogC2 (lam : ℝ) : ℝ :=
  (VKBigS lam : ℝ) ^ 2 / (VKBigT lam : ℝ)
    + 10.5 * (VKBigT lam : ℝ) * (Real.log (VKBigG lam : ℝ)) ^ 2 /
        (VKBigD * (VKBigG lam : ℝ) * (VKBigEta lam) ^ 2)
    - (VKBigS lam : ℝ) *
        ((1 / VKBigEta lam + (VKBigH lam : ℝ)) *
            (1 - 1 / (VKBigH lam : ℝ)) ^ ((VKBigS lam : ℝ) / (VKBigT lam : ℝ))
          - (VKBigH lam : ℝ)) *
        Real.log (1 / (10 * VKBigEta lam))

/-! ## Pinned target statement (Ford Lemma 5.2, existential constants) -/

/-- Ford Lemma 5.2 with existential constants: there are absolute `C, D > 0`
such that for all `N >= 2`, `t >= N`, `lambda = log t / log N >= 220`,
`N >= e^{300 lambda^2}`, all `N < R <= 2N` and `0 < u <= 1`,
`|| sum_{N<n<=R} (n+u)^{-it} || <= C N^{1 - 1/(D lambda^2)}`. -/
def VKExpSumLargeLambdaBigStatement : Prop :=
  ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
    ∀ (N : ℕ), 2 ≤ N → ∀ t : ℝ, (N : ℝ) ≤ t →
      (220 : ℝ) ≤ Real.log t / Real.log N →
      Real.exp (300 * (Real.log t / Real.log N) ^ 2) ≤ (N : ℝ) →
      ∀ (R : ℕ), N < R → R ≤ 2 * N → ∀ u : ℝ, 0 < u → u ≤ 1 →
        ‖∑ n ∈ Finset.Ioc N R, ((n : ℂ) + (u : ℂ)) ^ (-(t : ℂ) * Complex.I)‖ ≤
          C * (N : ℝ) ^ (1 - 1 / (D * (Real.log t / Real.log N) ^ 2))

/-- Assembly target of the sink child `M02D6C2A1CD_FINAL`: the Ford Lemma 5.2
statement packaged as a proof structure (distinct from the parent's bare
existential statement, so the target type is not literally the parent target). -/
structure VKBigFinalStatement : Prop where
  statement : VKExpSumLargeLambdaBigStatement

/-! ## Statement predicates for the child cards -/

/-- Elementary parameter and range facts for the chosen parameters, for all
`lambda >= 220` and all `N >= 2` with `N >= e^{300 lambda^2}`. -/
structure VKBigLambdaParamsStatement : Prop where
  hk129 : ∀ lam : ℝ, 220 ≤ lam → 129 ≤ VKBigK lam
  hk_range : ∀ lam : ℝ, 220 ≤ lam →
    (18 / 10 : ℝ) * lam ≤ (VKBigK lam : ℝ) ∧ (VKBigK lam : ℝ) ≤ (182 / 100 : ℝ) * lam
  hg_range : ∀ lam : ℝ, 220 ≤ lam →
    (4 / 3 : ℝ) * lam - 1 / 2 ≤ (VKBigG lam : ℝ) ∧ (VKBigG lam : ℝ) ≤ (4 / 3 : ℝ) * lam + 1 / 2
  hg_ge : ∀ lam : ℝ, 220 ≤ lam → 293 ≤ VKBigG lam
  hh_range : ∀ lam : ℝ, 220 ≤ lam →
    (5 / 4 : ℝ) * lam - 1 / 2 ≤ (VKBigH lam : ℝ) ∧ (VKBigH lam : ℝ) ≤ (5 / 4 : ℝ) * lam + 1 / 2
  hh_ge : ∀ lam : ℝ, 220 ≤ lam → 275 ≤ VKBigH lam
  hT_range : ∀ lam : ℝ, 220 ≤ lam →
    lam / 12 ≤ (VKBigT lam : ℝ) ∧ (VKBigT lam : ℝ) ≤ lam / 12 + 2
  hT_ge : ∀ lam : ℝ, 220 ≤ lam → 19 ≤ VKBigT lam
  hs_range : ∀ lam : ℝ, 220 ≤ lam →
    lam ^ 2 / 22 ≤ (VKBigS lam : ℝ) ∧ (VKBigS lam : ℝ) ≤ (556 / 10000 : ℝ) * lam ^ 2
  hs_ge : ∀ lam : ℝ, 220 ≤ lam → 2 ≤ VKBigS lam
  hs_le_two_pow : ∀ lam : ℝ, 220 ≤ lam → (VKBigS lam : ℝ) ≤ (2 : ℝ) ^ VKBigG lam
  hcc : ∀ lam : ℝ, 220 ≤ lam →
    1 ≤ VKBigH lam ∧ VKBigH lam ≤ VKBigG lam ∧ VKBigG lam ≤ VKBigK lam ∧
      lam ≤ (VKBigH lam : ℝ)
  hcb : ∀ lam : ℝ, 220 ≤ lam →
    60 ≤ VKBigG lam ∧ 9 * VKBigG lam ≤ 10 * VKBigH lam ∧ VKBigH lam + 2 ≤ VKBigG lam ∧
      VKBigT lam + VKBigH lam = VKBigG lam + 1 ∧ 1 ≤ VKBigT lam ∧
      2 * VKBigT lam ≤ VKBigS lam ∧ VKBigS lam ≤ (VKBigH lam / 2) * VKBigT lam
  heta : ∀ lam : ℝ, 220 ≤ lam →
    0 < VKBigEta lam ∧
    2 / (VKBigG lam : ℝ) ^ 3 < VKBigEta lam ∧
    VKBigEta lam ≤ 1 / (2 * (VKBigG lam : ℝ)) ∧
    18 / (VKBigG lam : ℝ) ≤
      4 * Real.log (VKBigG lam : ℝ) /
        (VKBigD * (VKBigG lam : ℝ) ^ 2 * VKBigEta lam) ∧
    4 * Real.log (VKBigG lam : ℝ) /
        (VKBigD * (VKBigG lam : ℝ) ^ 2 * VKBigEta lam) ≤ 4 / 10
  hD : 10 ≤ VKBigD
  hDg : ∀ lam : ℝ, 220 ≤ lam →
    VKBigD * (VKBigG lam : ℝ) ^ 2 ≤ 60 * lam ^ 2
  hmu : 0 < VKBigMu1 ∧ 0 < VKBigMu2 ∧ VKBigMu2 < VKBigMu1 ∧ VKBigMu1 < 1
  hN :
    ∀ (N : ℕ) (lam : ℝ), 2 ≤ N → 220 ≤ lam →
      Real.exp (300 * lam ^ 2) ≤ (N : ℝ) →
        1 ≤ VKBigM1 N ∧ VKBigM1 N ≤ (N : ℝ) ∧
        1 ≤ VKBigM2 N ∧ VKBigM2 N ≤ (N : ℝ) ∧
        1 ≤ (⌊VKBigM1 N⌋₊ : ℝ) ∧
        VKBigM2 N ≤ (⌊VKBigM1 N⌋₊ : ℝ) ∧
        100 * (VKBigG lam : ℝ) ≤ VKBigM2 N ∧
        Real.exp (VKBigD * (VKBigG lam : ℝ) ^ 2) ≤ VKBigM2 N

/-- Strong smooth-cardinality lower bound needed by the proof of Ford Lemma 5.2:
for `lambda >= 220` and `P >= e^{60 lambda^2}`, `|C(P, P^eta)| >= P^{4/5}`
with `eta = 1/(6 g^{3/2})`, `g = floor(4 lambda/3 + 1/2)`. -/
structure VKBigSmoothCardStatement : Prop where
  smooth_card :
    ∀ (lam P : ℝ), 220 ≤ lam → Real.exp (60 * lam ^ 2) ≤ P →
      P ^ (4 / 5 : ℝ) ≤ ((VKSmoothSet P (P ^ VKBigEta lam)).card : ℝ)

/-- Upper bound for the product of the Ford Lemma 5.1 weights `W_h ... W_g`
(Ford (5.10)--(5.11)). -/
structure VKBigWeightStatement : Prop where
  weight_prod :
    ∀ (N : ℕ) (t M1 M2 lam : ℝ) (r s h g : ℕ),
      2 ≤ N → t = (N : ℝ) ^ lam →
      M1 = VKBigM1 N → M2 = VKBigM2 N →
      h = VKBigH lam → g = VKBigG lam →
      1 ≤ h → s ≤ 2 ^ g → 13 * g ≤ r →
      M2 ≤ (⌊M1⌋₊ : ℝ) →
        ∏ j ∈ Finset.Icc h g, VKWeight N M1 M2 t r s j ≤
          (2 : ℝ) ^ (4 * g ^ 2) *
            M2 ^ (∑ j ∈ Finset.Icc h g, (j : ℝ)) *
            (N : ℝ) ^ (-(VKBigHH lam))

/-- Numeric exponent estimates for the parameter choices of this split. -/
structure VKBigExponentStatement : Prop where
  H_lower : ∀ lam : ℝ, 220 ≤ lam →
    (213 / 10000 : ℝ) * lam ^ 2 ≤ VKBigHH lam
  E_upper : ∀ (lam η0 : ℝ), 220 ≤ lam → 0 < η0 → η0 ≤ 0.001 →
    (1 / 4 : ℝ) * η0 * (VKBigK lam : ℝ) ^ 2 + (1 / 5 : ℝ) * VKBigE2 lam ≤
      (163 / 10000 : ℝ) * lam ^ 2
  s_lower : ∀ lam : ℝ, 220 ≤ lam → lam ^ 2 / 22 ≤ (VKBigS lam : ℝ)
  net_lower : ∀ (lam η0 : ℝ), 220 ≤ lam → 0 < η0 → η0 ≤ 0.001 →
    (1 / 2000 : ℝ) * lam ^ 2 ≤
      VKBigHH lam - (1 / 4 : ℝ) * η0 * (VKBigK lam : ℝ) ^ 2 -
        (1 / 5 : ℝ) * VKBigE2 lam - (2 / 25 : ℝ) * (VKBigS lam : ℝ)

/-- Uniform bound for the `lambda`-dependent prefactor in the final assembly. -/
structure VKBigPrefactorStatement : Prop where
  prefactor_bound :
    ∀ (ρ θ : ℝ), 0 < ρ → 0 < θ →
      ∃ K : ℝ, 0 < K ∧
        ∀ (lam : ℝ) (r s : ℕ), 220 ≤ lam → s = VKBigS lam →
          r ≤ ρ * (VKBigK lam : ℝ) ^ 2 →
          (499 / 1000 : ℝ) * (VKBigK lam : ℝ) ^ 2 ≤ (r : ℝ) →
            (((5 * (r : ℝ)) ^ VKBigK lam) *
                ((VKBigK lam : ℝ) ^ (θ * (VKBigK lam : ℝ) ^ 3)) *
                Real.exp (VKBigLogC2 lam) *
                (2 : ℝ) ^ (4 * (VKBigG lam) ^ 2)) ^
                ((1 : ℝ) / (2 * (r : ℝ) * (VKBigS lam : ℝ))) ≤ K

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
