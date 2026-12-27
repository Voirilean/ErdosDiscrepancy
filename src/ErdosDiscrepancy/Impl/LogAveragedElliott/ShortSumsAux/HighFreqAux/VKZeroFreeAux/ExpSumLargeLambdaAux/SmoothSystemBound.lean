import Mathlib

noncomputable section

open scoped BigOperators Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-- `C(P,R)`: the set of positive integers `n ≤ P` all of whose prime factors lie in
`(√R, R]` (Ford, arXiv:1910.08209, §2). -/
def VKSmoothSet (P R : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊P⌋₊).filter (fun n =>
    ∀ p ∈ Finset.Icc 1 ⌊P⌋₊, p.Prime → p ∣ n → Real.sqrt R < (p : ℝ) ∧ (p : ℝ) ≤ R)

/-- The incomplete Vinogradov count `J_{s,k,h}(B)` of Ford (1.8): the number of pairs of
`s`-tuples in `B` with `∑ i, x_i^j = ∑ i, y_i^j` for all `h ≤ j ≤ k`. -/
def VKIncompleteCount (s k h : ℕ) (B : Finset ℕ) : ℕ :=
  Fintype.card { xy : (Fin s → B) × (Fin s → B) //
    ∀ j ∈ Finset.Icc h k, ∑ i : Fin s, ((xy.1 i : ℕ) ^ j) = ∑ i : Fin s, ((xy.2 i : ℕ) ^ j) }

/-- Ford Theorem 4 (p. 7), with the paper's §4 definition `t = k - h + 1` of `t`
(equivalently `t + h = k + 1`) made explicit.  For `k ≥ 60`, `0.9k ≤ h ≤ k-2`,
`2t ≤ s ≤ ⌊h/2⌋ t`, `D ≥ 10`, `P ≥ e^{Dk²}` and `η` satisfying (1.10), one has
`J_{s,k,h}(C(P,P^η)) ≤ e^C P^{2s - (t/2)(h+k) + t(t-1)/2 + ηs²/(2t) + ht exp(-s/(ht))}`. -/
def VKSmoothSystemStatement : Prop :=
  ∀ (k h t s : ℕ), 60 ≤ k → 9 * k ≤ 10 * h → h + 2 ≤ k → t + h = k + 1 → 1 ≤ t →
    2 * t ≤ s → s ≤ (h / 2) * t →
    ∀ (D η P : ℝ), 10 ≤ D → Real.exp (D * (k : ℝ) ^ 2) ≤ P →
      2 / (k : ℝ) ^ 3 < η → η ≤ 1 / (2 * (k : ℝ)) →
      18 / (k : ℝ) ≤ 4 * Real.log (k : ℝ) / (D * (k : ℝ) ^ 2 * η) →
      4 * Real.log (k : ℝ) / (D * (k : ℝ) ^ 2 * η) ≤ 0.4 →
      (VKIncompleteCount s k h (VKSmoothSet P (P ^ η)) : ℝ) ≤
        Real.exp ((s : ℝ) ^ 2 / (t : ℝ) +
            10.5 * (t : ℝ) * (Real.log (k : ℝ)) ^ 2 / (D * (k : ℝ) * η ^ 2) -
            (s : ℝ) * ((1 / η + (h : ℝ)) * (1 - 1 / (h : ℝ)) ^ ((s : ℝ) / (t : ℝ)) - (h : ℝ)) *
              Real.log (1 / (10 * η))) *
          P ^ (2 * (s : ℝ) - ((t : ℝ) / 2) * ((h : ℝ) + (k : ℝ)) +
            (t : ℝ) * ((t : ℝ) - 1) / 2 + η * (s : ℝ) ^ 2 / (2 * (t : ℝ)) +
            (h : ℝ) * (t : ℝ) * Real.exp (-(s : ℝ) / ((h : ℝ) * (t : ℝ))))

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
