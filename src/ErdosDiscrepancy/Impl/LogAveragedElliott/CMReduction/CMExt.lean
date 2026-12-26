import Mathlib
import ErdosDiscrepancy.Specs.Statements

/-!
# Completely multiplicative extension `cmExt`

This file implements the first step of Proposition 2.2 of
Terence Tao, *The logarithmically averaged Chowla and Elliott conjectures for
two-point correlations*, `arXiv:1509.05422v4` (p. 10): given an arithmetic
function `g : ℕ → ℂ`, we introduce the completely multiplicative function
`cmExt g` whose value at every prime `p` equals `g p`, namely

`cmExt g n = ∏_{p} (g p) ^ (n.factorization p)`.

This is `g̃₁` in the proof of Proposition 2.2 of the paper.  It satisfies:

* `cmExt_apply_one`: `cmExt g 1 = 1`;
* `cmExt_mul`: complete multiplicativity on positive integers;
* `cmExt_prime`: `cmExt g p = g p` for primes `p`;
* `cmExt_norm`: if `g` is unimodular on positive integers then so is `cmExt g`;
* `cmExt_pretentiousDist`: `pretentiousDist` only reads its argument at primes,
  hence replaces `g` by `cmExt g` without changing the pretentious distance.
-/

noncomputable section

open scoped BigOperators

open ErdosDiscrepancy.Specs.Statements

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.CMReduction.CMExt

/-- The completely multiplicative extension `g̃₁` of `arXiv:1509.05422`,
Proposition 2.2: `cmExt g n = ∏_p (g p) ^ (n.factorization p)`.  In
particular, by convention `cmExt g 0 = 1` and `cmExt g 1 = 1`. -/
def cmExt (g : ℕ → ℂ) (n : ℕ) : ℂ :=
  n.factorization.prod (fun p e => (g p) ^ e)

/-- `cmExt g` takes the value `1` at `1`. -/
theorem cmExt_apply_one (g : ℕ → ℂ) : cmExt g 1 = 1 := by
  simp [cmExt]

/-- `cmExt g` is completely multiplicative on positive integers. -/
theorem cmExt_mul (g : ℕ → ℂ) (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    cmExt g (m * n) = cmExt g m * cmExt g n := by
  have hm0 : m ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  unfold cmExt
  rw [Nat.factorization_mul hm0 hn0, Finsupp.prod_add_index]
  · intro a _; exact pow_zero _
  · intro a _ b₁ b₂; exact pow_add _ _ _

/-- `cmExt g` agrees with `g` at every prime. -/
theorem cmExt_prime (g : ℕ → ℂ) (p : ℕ) (hp : Nat.Prime p) :
    cmExt g p = g p := by
  unfold cmExt
  rw [Nat.Prime.factorization hp]
  simp

/-- `cmExt g` is completely multiplicative. -/
theorem cmExt_isCompletelyMultiplicative (g : ℕ → ℂ) :
    IsCompletelyMultiplicative (cmExt g) :=
  ⟨cmExt_apply_one g, fun m n hm hn => cmExt_mul g m n hm hn⟩

/-- If `g` is unimodular on positive integers, then so is `cmExt g`. -/
theorem cmExt_norm (g : ℕ → ℂ) (hg : ∀ n : ℕ, 1 ≤ n → ‖g n‖ = 1) :
    ∀ n : ℕ, 1 ≤ n → ‖cmExt g n‖ = 1 := by
  intro n _
  unfold cmExt
  rw [Finsupp.prod, norm_prod]
  refine Finset.prod_eq_one fun p hp => ?_
  have hne : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
  have hpPrime : Nat.Prime p := by
    by_contra h
    refine hne ?_
    rw [Nat.factorization_eq_zero_iff]
    exact Or.inl h
  rw [norm_pow, hg p hpPrime.one_le, one_pow]

/-- `pretentiousDist` only evaluates its argument at primes, so replacing `g`
by its completely multiplicative extension `cmExt g` does not change the
pretentious distance. -/
theorem cmExt_pretentiousDist (g : ℕ → ℂ) (q : ℕ) (χ : DirichletCharacter ℂ q)
    (t X : ℝ) :
    pretentiousDist (cmExt g) χ t X = pretentiousDist g χ t X := by
  unfold pretentiousDist
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [cmExt_prime g p (Finset.mem_filter.mp hp).2]

end ErdosDiscrepancy.Impl.LogAveragedElliott.CMReduction.CMExt
