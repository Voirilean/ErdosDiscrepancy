# M02D6C2A1CB statement fix: restore Ford's §4 definition `t = k - h + 1`

## The problem

The split of `M02D6C2A1C` pinned `VKSmoothSystemStatement` for card `M02D6C2A1CB`
(`docs/shared/notes/M02D6C2A1C-ford5-split-plan.md`, §1) as

```lean
def VKSmoothSystemStatement : Prop :=
  ∀ (k h t s : ℕ), 60 ≤ k → 9 * k ≤ 10 * h → h + 2 ≤ k → 1 ≤ t →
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
```

Here `t` is quantified as a **free** integer.  In Ford, *Vinogradov's integral and bounds
for the Riemann zeta function*, Proc. LMS 85 (2002), arXiv:1910.08209, the parameter `t` is
defined at the beginning of §4 (p. 30) by

```
t = k - h + 1
```

before Lemma 4.1 and Theorem 4; Theorem 4 on p. 7 uses this `t`.  The paper never asserts
Theorem 4 for an arbitrary independent `t`.  Without the relation `t = k - h + 1` the
pinned Lean statement is **false**.

## Explicit counterexample to the pinned (free-`t`) statement

Take

```
k = 60,  h = 54,  t = 1,  s = 2,  D = 10,  η = 13/10000,  P = exp 200000.
```

All hypotheses hold:

* `k = 60 ≥ 60`, `9·60 = 540 ≤ 10·54 = 540`, `h + 2 = 56 ≤ 60`, `1 ≤ t = 1`;
  `2t = 2 ≤ s = 2 ≤ ⌊h/2⌋·t = 27`.
* `D = 10 ≥ 10` and `P = exp 200000 ≥ exp(D k²) = exp 36000`.
* `2/k³ = 2/216000 < 13/10000 = η ≤ 1/(2k) = 1/120`.
* `4 log k/(D k² η) = 4 log 60/(10·3600·0.0013) = 0.34994… ∈ [18/k, 0.4] = [0.3, 0.4]`.

For these values the exponent of `P` is

```
E = 2s - (t/2)(h+k) + t(t-1)/2 + η s²/(2t) + h t exp(-s/(h t))
  = 4 - 57 + 0 + 0.0026 + 54 exp(-1/27)
  = -0.960816… < 0,
```

and the exponential prefactor is `exp(C)` with

```
C = s²/t + 10.5 t log²k/(D k η²)
      - s ((1/η + h)(1 - 1/h)^{s/t} - h) log(1/(10η))
  = 167173.30… .
```

Hence

```
log(RHS) = C + E · log P = 167173.30… - 0.960816… · 200000
         = -24989.90… < 0,
```

so `RHS < 1`.  On the other hand `1 ∈ VKSmoothSet P (P^η)` (the prime-factor condition is
vacuous for `n = 1`), and the diagonal tuples `x = y = (1,…,1)` solve all the equations, so

```
LHS = VKIncompleteCount 2 60 54 (VKSmoothSet P (P^η)) ≥ 1 > RHS.
```

Thus the free-`t` statement fails for every sufficiently large `P` (it already fails at
`P = exp 200000`).  The same computation shows that the free-`t` statement cannot be
repaired by adjusting constants: with `t = 1`, `s = 2` the exponent of `P` is strictly
negative while the left side is at least `1`.

## The fix

Add the paper's missing definition `t = k - h + 1` (written without subtraction as
`t + h = k + 1`) to `VKSmoothSystemStatement`.  This is not a weakening: it is the exact
hypothesis under which Ford proves Theorem 4 (with `t ≥ 3`, since `h + 2 ≤ k`).

The corrected definition (compiles in Lean 4.16 / Mathlib under the project namespace;
only `import Mathlib` is needed):

```lean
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
```

The file is intended to be a **definition-only placeholder in mainline** (no `sorry`, no
theorems); a future owner of `M02D6C2A1CB` adds
`theorem vk_smooth_system_bound : VKSmoothSystemStatement := …` to the same file.  The
locked target `src/Targets/M02D6C2A1CB.lean` does not need any change:
`verify_m02d6c2a1cb : VKSmoothSystemStatement := vk_smooth_system_bound` resolves from the
same namespace (checked in `scratch/CheckSmooth.lean`; `check --kind LEAN` PASSED before
this note was written).

## Downstream / proof route (unchanged)

The §4 proof structure of Ford (with `t = k - h + 1` fixed) is:

1. Lemma 2.1 (short-interval primes; from explicit PNT / Rosser–Schoenfeld) and
   Lemma 2.2 (`|C(R^u,R)| ≥ (δw/(w+1)!) R^u/ log R`), Lemma 2.3 (`|C(R^u,R)| ≤ R^u (2/u)^u`),
   Lemma 2.4 (nonsingular congruence count `≤ k_1⋯k_d`) and Proposition ZRD.
2. Lemma 4.1 (efficient differencing with primes in `(P^{1/r}, P^{1/r}R]` and a prime
   table below 7300).
3. Lemma 4.2 (iteration with `P_j = P^{α^{L-j}}`, `M_j = P^{α^{L-j}} R^{-h(1-α^{L-j})}`,
   `α = 1 - 1/h`), giving `J_{Lt,k,h}(C(P,R)) ≤ (10η)^{tL((1/η+h)α^{L-1}-h)} C_L …`.
4. Lemma 4.3 (`max_{j≥2} E_j ≤ (4 log k/η)(1 + h(1 + (1-x)log(1-x)/x))`).
5. Proof of Theorem 4: choose `L` with `s = Lt + u`, `0 ≤ u ≤ t`, `2 ≤ L`, `L+1 ≤ h/2`,
   apply Lemmas 4.2–4.3 and Hölder's inequality `(4.19)`.

After this maintenance card the future split of `M02D6C2A1CB` along §4 should state every
sublemma with the paper's `t = k - h + 1` in force (or with `t` a parameter together with
`t + h = k + 1`).
