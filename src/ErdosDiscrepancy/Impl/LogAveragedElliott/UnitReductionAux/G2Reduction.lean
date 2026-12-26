import ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.Preliminaries
import ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.RandomRounding

/-!
# `g₂`-reduction in Proposition 2.1 of `arXiv:1509.05422v4`

This file formalises the `g₂`-reduction in the proof of Proposition 2.1 of
Terence Tao, *The logarithmically averaged Chowla and Elliott conjectures
for two-point correlations*, `arXiv:1509.05422v4`.

The locked verification target asks for
`ElliottUnitStatement → ElliottUnitFirstStatement`: given the logarithmically
averaged Elliott statement for pairs of `S¹`-valued multiplicative functions,
deduce it when `g₁` is still `S¹`-valued but `g₂` is only assumed to be a
multiplicative function with `‖g₂ n‖ ≤ 1` for all `n ≥ 1`.

Following the paragraph after Proposition 2.1 of `arXiv:1509.05422v4`
(``A similar argument allows one to also reduce to the case where
`|g₂(n)| = 1` for all `n` ... the argument is slightly simpler as (1.6) is
unaffected by changes in `g₂` ``), we factor
`g₂ = |g₂| · u₂` with `f₂ = |g₂|` a real multiplicative function taking
values in `[0,1]` and `u₂` an `S¹`-valued multiplicative function
(`factorization`, card M02A1).  We then approximate `f₂` at finitely many
prime powers by independent random signs `h` with means `f₂` (`randomRounding`,
card M02A2).  For every realization of the random signs, `h · u₂` is
`S¹`-valued multiplicative, and the non-pretentiousness hypothesis (1.6)
depends only on `g₁`, so `ElliottUnitStatement` applies to `(g₁, h · u₂)`
with the same value of `A` for every realization.  Averaging the resulting
bounds over the random signs and using `E[h(n)] = f₂(n)` together with
linearity of expectation recovers the desired bound for the original pair
`(g₁, g₂)`.
-/

noncomputable section

open scoped Classical BigOperators

open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Specs.LogAveragedElliott

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux

/-- Proposition 2.1 (`g₂`-reduction) of `arXiv:1509.05422v4`: the
logarithmically averaged Elliott statement for pairs of `S¹`-valued
multiplicative functions implies the version in which `g₁` is `S¹`-valued
and `g₂` is an arbitrary multiplicative function bounded in magnitude by `1`.
-/
theorem unitReductionG2 :
    ElliottUnitStatement → ElliottUnitFirstStatement := by
  intro hE
  intro a₁ a₂ ha₁ ha₂ b₁ b₂ hdet ε hε
  obtain ⟨A, hA1, hA⟩ := hE a₁ a₂ ha₁ ha₂ b₁ b₂ hdet ε hε
  refine ⟨A, hA1, ?_⟩
  intro x ω hAω hωx g₁ g₂ hg₁ hg₂ hg₁norm hg₂le hpreten
  -- Factor `g₂ = f₂ · u₂` into a real multiplicative part and an `S¹`-valued part.
  obtain ⟨f₂, u₂, hf₂mult, hu₂mult, hf₂01, hu₂norm, _hf₂eq, hg₂eq⟩ :=
    factorization g₂ hg₂ hg₂le
  -- Truncation and support of the logarithmic sum.
  let X : ℕ := ⌊x⌋₊
  let N : ℕ := a₂ * X + b₂.natAbs + 1
  let support : Finset ℕ := Finset.Ioc ⌊x / ω⌋₊ ⌊x⌋₊
  -- Finite random `±1` multiplicative rounding of `f₂`.
  obtain ⟨model, hmean⟩ := randomRounding N f₂ hf₂mult hf₂01
  let m : ℕ → ℤ := fun n => (a₂ : ℤ) * (n : ℤ) + b₂
  let g₂ω : (Fin N → Bool) → ℕ → ℂ := fun ω' n => ((model.h ω' n : ℝ) : ℂ) * u₂ n
  -- Each realization `g₂ω ω'` is multiplicative and `S¹`-valued.
  have hg₂ω_mult : ∀ ω' : Fin N → Bool, IsMultiplicative (g₂ω ω') := by
    intro ω'
    refine ⟨?_, ?_⟩
    · simp [g₂ω, (model.h_multiplicative ω').1, hu₂mult.1]
    · intro m' n' hm' hn' hcop
      have hh := (model.h_multiplicative ω').2 m' n' hm' hn' hcop
      have hu := hu₂mult.2 m' n' hm' hn' hcop
      simp only [g₂ω]
      rw [hh, hu]
      push_cast
      ring
  have hg₂ω_norm : ∀ ω' : Fin N → Bool, ∀ n : ℕ, 1 ≤ n → ‖g₂ω ω' n‖ = 1 := by
    intro ω' n hn
    have hpm := model.h_pm_one ω' n hn
    have habs : |model.h ω' n| = 1 := by
      rcases hpm with h | h <;> simp [h]
    simp only [g₂ω]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hu₂norm n hn, habs, one_mul]
  -- Expectation of the rounded signs at any `1 ≤ k ≤ N` is `f₂ k`.
  have hsum_h : ∀ k : ℕ, 1 ≤ k → k ≤ N →
      (∑ ω' : Fin N → Bool,
          ((model.weight ω' : ℝ) : ℂ) * ((model.h ω' k : ℝ) : ℂ)) = (f₂ k : ℂ) := by
    intro k hk1 hkN
    calc
      (∑ ω' : Fin N → Bool,
          ((model.weight ω' : ℝ) : ℂ) * ((model.h ω' k : ℝ) : ℂ))
          = ∑ ω' : Fin N → Bool, ((model.weight ω' * model.h ω' k : ℝ) : ℂ) := by
              refine Finset.sum_congr rfl fun ω' _ => ?_
              push_cast
              ring
      _ = ((∑ ω' : Fin N → Bool, model.weight ω' * model.h ω' k : ℝ) : ℂ) := by
              rw [Complex.ofReal_sum]
      _ = (f₂ k : ℂ) := by rw [hmean k hk1 hkN]
  -- The `n`-th term of the target sum is the weighted average of the
  -- corresponding terms with `g₂` replaced by `g₂ω ω'`.
  have hpoint : ∀ n : ℕ, n ∈ support →
      evalPos g₂ (m n)
        = ∑ ω' : Fin N → Bool, ((model.weight ω' : ℝ) : ℂ) * evalPos (g₂ω ω') (m n) := by
    intro n hn
    have hnle : n ≤ X := (Finset.mem_Ioc.mp hn).2
    by_cases hm : 0 < m n
    · have hm1 : 1 ≤ (m n).toNat := by
        have hcast : ((m n).toNat : ℤ) = m n := Int.toNat_of_nonneg (le_of_lt hm)
        omega
      have hmN : (m n).toNat ≤ N := by
        have hnX : (n : ℤ) ≤ (X : ℤ) := Int.ofNat_le.mpr hnle
        have hb : b₂ ≤ (b₂.natAbs : ℤ) := Int.le_natAbs
        have ha : (a₂ : ℤ) * (n : ℤ) ≤ (a₂ : ℤ) * (X : ℤ) :=
          mul_le_mul_of_nonneg_left hnX (by positivity)
        have hNcast : (N : ℤ) = (a₂ : ℤ) * (X : ℤ) + (b₂.natAbs : ℤ) + 1 := by
          unfold N
          push_cast
          ring
        have hm_le : m n ≤ (N : ℤ) := by
          simp only [m]
          linarith
        have hcast : ((m n).toNat : ℤ) = m n := Int.toNat_of_nonneg (le_of_lt hm)
        have hle : ((m n).toNat : ℤ) ≤ (N : ℤ) := by omega
        exact_mod_cast hle
      have hleft : evalPos g₂ (m n) = g₂ (m n).toNat := by
        simp [evalPos, hm]
      have hright : ∀ ω' : Fin N → Bool,
          evalPos (g₂ω ω') (m n)
            = ((model.h ω' (m n).toNat : ℝ) : ℂ) * u₂ (m n).toNat := by
        intro ω'
        simp [evalPos, hm, g₂ω]
      rw [hleft]
      calc
        g₂ (m n).toNat = (f₂ (m n).toNat : ℂ) * u₂ (m n).toNat := hg₂eq _ hm1
        _ = (∑ ω' : Fin N → Bool,
                ((model.weight ω' : ℝ) : ℂ) * ((model.h ω' (m n).toNat : ℝ) : ℂ)) *
              u₂ (m n).toNat := by
              rw [hsum_h _ hm1 hmN]
        _ = ∑ ω' : Fin N → Bool, ((model.weight ω' : ℝ) : ℂ) *
              (((model.h ω' (m n).toNat : ℝ) : ℂ) * u₂ (m n).toNat) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun ω' _ => ?_
              ring
        _ = ∑ ω' : Fin N → Bool, ((model.weight ω' : ℝ) : ℂ) *
              evalPos (g₂ω ω') (m n) := by
              refine Finset.sum_congr rfl fun ω' _ => ?_
              rw [hright ω']
    · push_neg at hm
      have hleft : evalPos g₂ (m n) = 0 := by simp [evalPos, hm]
      have hright : ∀ ω' : Fin N → Bool, evalPos (g₂ω ω') (m n) = 0 := by
        intro ω'
        simp [evalPos, hm]
      rw [hleft]
      simp [hright]
  -- Rewrite the target sum as the weighted average of the realized sums.
  let Acoef : ℕ → ℂ := fun n => evalPos g₁ ((a₁ : ℤ) * (n : ℤ) + b₁)
  have hS_eq :
      (∑ n ∈ support, Acoef n * evalPos g₂ (m n) / (n : ℂ))
        = ∑ ω' : Fin N → Bool, ((model.weight ω' : ℝ) : ℂ) *
            (∑ n ∈ support, Acoef n * evalPos (g₂ω ω') (m n) / (n : ℂ)) := by
    have hstep : ∀ n ∈ support,
        Acoef n * evalPos g₂ (m n) / (n : ℂ)
          = ∑ ω' : Fin N → Bool, ((model.weight ω' : ℝ) : ℂ) *
              (Acoef n * evalPos (g₂ω ω') (m n) / (n : ℂ)) := by
      intro n hn
      rw [hpoint n hn, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun ω' _ => ?_
      ring
    calc
      (∑ n ∈ support, Acoef n * evalPos g₂ (m n) / (n : ℂ))
          = ∑ n ∈ support, ∑ ω' : Fin N → Bool,
              ((model.weight ω' : ℝ) : ℂ) *
                (Acoef n * evalPos (g₂ω ω') (m n) / (n : ℂ)) :=
              Finset.sum_congr rfl hstep
      _ = ∑ ω' : Fin N → Bool, ∑ n ∈ support,
              ((model.weight ω' : ℝ) : ℂ) *
                (Acoef n * evalPos (g₂ω ω') (m n) / (n : ℂ)) :=
              Finset.sum_comm
      _ = ∑ ω' : Fin N → Bool, ((model.weight ω' : ℝ) : ℂ) *
              (∑ n ∈ support, Acoef n * evalPos (g₂ω ω') (m n) / (n : ℂ)) := by
              refine Finset.sum_congr rfl fun ω' _ => ?_
              rw [Finset.mul_sum]
  -- For each realization, apply `ElliottUnitStatement` to `(g₁, g₂ω ω')`.
  have hbound : ∀ ω' : Fin N → Bool,
      ‖∑ n ∈ support, Acoef n * evalPos (g₂ω ω') (m n) / (n : ℂ)‖ ≤
        ε * Real.log ω := by
    intro ω'
    exact hA x ω hAω hωx g₁ (g₂ω ω') hg₁ (hg₂ω_mult ω') hg₁norm (hg₂ω_norm ω') hpreten
  -- Average the bounds using the triangle inequality.
  change ‖∑ n ∈ support, Acoef n * evalPos g₂ (m n) / (n : ℂ)‖ ≤ ε * Real.log ω
  rw [hS_eq]
  calc
    ‖∑ ω' : Fin N → Bool, ((model.weight ω' : ℝ) : ℂ) *
        (∑ n ∈ support, Acoef n * evalPos (g₂ω ω') (m n) / (n : ℂ))‖
        ≤ ∑ ω' : Fin N → Bool,
            ‖((model.weight ω' : ℝ) : ℂ) *
              (∑ n ∈ support, Acoef n * evalPos (g₂ω ω') (m n) / (n : ℂ))‖ :=
            norm_sum_le _ _
    _ = ∑ ω' : Fin N → Bool, model.weight ω' *
          ‖∑ n ∈ support, Acoef n * evalPos (g₂ω ω') (m n) / (n : ℂ)‖ := by
            refine Finset.sum_congr rfl fun ω' _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (model.weight_nonneg ω')]
    _ ≤ ∑ ω' : Fin N → Bool, model.weight ω' * (ε * Real.log ω) := by
            refine Finset.sum_le_sum fun ω' _ => ?_
            exact mul_le_mul_of_nonneg_left (hbound ω') (model.weight_nonneg ω')
    _ = (∑ ω' : Fin N → Bool, model.weight ω') * (ε * Real.log ω) := by
            rw [Finset.sum_mul]
    _ = ε * Real.log ω := by rw [model.weight_sum_one, one_mul]

end ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux
