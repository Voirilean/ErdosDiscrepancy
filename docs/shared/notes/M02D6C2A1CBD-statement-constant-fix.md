# M02D6C2A1CBD — Ford Lemma 4.1 statement pin: the A-term constant is too small when `t = 1`

Session `61ca4112-4aee-4238-99db-ab07c4942fbd` (card `M02D6C2A1CBD`,
`SmoothSystemAux/Lemma41.lean`) found that the statement pin of
`docs/shared/notes/M02D6C2A1CB-ford4-split-plan.md` §"`M02D6C2A1CBD`" is **not
derivable from Ford's proof in the case `t = 1`** (i.e. `h = k`), because the
constant `(2^{2t^2})^{2/\eta}` printed in Ford (2002, Lemma 4.1, p. 30) is
smaller than what the proof on pp. 31–34 actually gives.

All references below are to Kevin Ford, *Vinogradov's integral and bounds for
the Riemann zeta function*, Proc. LMS (3) 85 (2002), 565–633
(`docs/shared/papers/Ford2002-VinogradovIntegral.pdf`; journal p. 33 =
arXiv p. 33 of the PDF).

## 1. What the paper prints and what the proof gives

Pinned A-term (paper p. 30, verbatim in the split plan):

```
A = ( (8s)^2 * (2^{2 t^2})^{2/eta} * P^{1/r} )^{s-t} * k^t * |C(P,R)|^s .
```

Proof of the `S_3` case (paper p. 33):

1. `|{w <= P : s_0(w) = g}| <= binom(floor(2/eta), n) < 2^{2/eta}`.
2. `|G(alpha)|^2 <= 2^{6/eta} P^{1/r} |C(P,R)| sum_g |G_g(alpha)|^2`, hence
   `(4.6)  S_0 <= (8s)^2 2^{6/eta} P^{1/r} |C(P,R)| V`.
3. `V <= J_{s-1,k,h}(C(P,R)) * max #{g in C(P,R) : mu^2(g)=1, g | J(x)}`, and
   the number of admissible `g` (squarefree divisors of `J^*(x)` with all prime
   factors in `(sqrt R, R]`) is `<= (e t^2)^{2/eta}`.
4. Combining 2 and 3 (`(8s)^2 2^{6/eta} (e t^2)^{2/eta} = (8s)^2 (8 e t^2)^{2/eta}`)
   the paper concludes

```
S_0 <= (8s)^2 (8 e t^2)^{2/eta} |C(P,R)| P^{1/r} J_{s-1,k,h}(C(P,R)) ,
```

and then Hölder interpolation `J_{s-1} <= J_s^{1-1/(s-t)} J_t^{1/(s-t)}` with
`J_t <= k^t |C(P,R)|^t` gives the `S_3` bound

```
S_0 <= ( (8s)^2 (8 e t^2)^{2/eta} P^{1/r} )^{s-t} k^t |C(P,R)|^s .        (*)
```

The final display on p. 30 replaces `8 e t^2` by `2^{2 t^2}`. That step is
valid iff `8 e t^2 <= 2^{2 t^2} = 4^{t^2}`, which

* **holds for every `t >= 2`** (`t = 2`: `86.99 <= 256`; `t = 3`: `195.7 <= 2^18`), but
* **fails for `t = 1`** (`8 e = 21.746... > 4 = 2^{2}`).

Since `t = k - h + 1` and the hypotheses of Lemma 4.1 only require `h <= k`,
`t = 1` (i.e. `h = k`) is an admissible case. Hence:

> Ford's proof of Lemma 4.1 establishes `A` only with the constant
> `(8 e t^2)^{2/\eta}` in place of `(2^{2t^2})^{2/\eta}`. At `t = 1` the printed
> `A`-term is smaller by the factor `e^{2(s-t)/eta}` (after the repair of §2
> below, which replaces `2^{6/\eta}` by `2^{4/\eta}`; without the repair the gap
> is `2^{2(s-t)/eta} * e^{2(s-t)/eta}`).

## 2. A repair of the `2^{6/eta}` step (not needed for the fix, but useful)

The step `|G|^2 <= 2^{6/eta} P^{1/r} |C(P,R)| sum_g |G_g|^2` is loose. Writing
`G = sum_g G_g A_g` with
`A_g(alpha) = sum_{d in C(P^{1/r},R)} sum_{w in C(P/d,R), s_0(w)=g} e(alpha d w)`,
Cauchy–Schwarz gives `|G|^2 <= (sum_g |G_g|^2) (sum_g |A_g|^2)`, and with
`#_g := |{(d,w) : s_0(w) = g}|` we have
`sum_g |A_g|^2 <= sum_g #_g^2 <= (max_g #_g) (sum_g #_g)`, where

* `sum_g #_g <= sum_{n in C(P,R)} tau(n) <= |C(P,R)| * 2^{2/eta}`
  (every `n in C(P,R)` has `Omega(n) < 2/eta`, using `n <= P` and `p > sqrt R`),
* `max_g #_g <= 2^{2/eta} * |C(P^{1/r},R)| <= 2^{2/eta} P^{1/r}`.

Hence `sum_g |A_g|^2 <= 2^{4/eta} P^{1/r} |C(P,R)|`, and the provable constant
of the `S_3` bound is `(4 e t^2)^{2/eta}` instead of `(8 e t^2)^{2/eta}`:

```
S_0 <= ( (8s)^2 (4 e t^2)^{2/eta} P^{1/r} )^{s-t} k^t |C(P,R)|^s .        (**)
```

(Using `(e t^2)^{2/eta} <= (2^{2t^2})^{2/eta}` for the `#g` bound is valid for
all `t >= 1`: `1 + 2 log t <= t^2`, with equality at `t = 1`.)

So the recommended (provable and faithful) `A`-term is

```
A_fix = ( (8s)^2 * (8 * e * t^2)^{2/eta} * P^{1/r} )^{s-t} * k^t * |C(P,R)|^s ,
```

which is `>= (**)` for every `t >= 1`, and which is *smaller* than the printed
`A` for all `t >= 2` and *larger* than the printed `A` at `t = 1`.

## 3. What is provable, and with which statement

Under the hypotheses of the pinned `VKLemma41Statement`
(`8 <= h <= k`, `t+h = k+1`, `t+1 <= s`, `h <= r <= k`, `(8s)^20 < P`,
`R = P^eta`, `k^2 < R`, `P^{1/2} <= |C(P,R)|`) one can prove, following the
paper's four-class split `S_1, S_2, S_3, S_4` (pp. 30–35):

* `S_0 = S_1 + S_2 + S_3 + S_4` (partition);
* `S_1`, `S_2` elimination via Hölder + `(4.3)` (`S_0 <= 4 max(S_3, S_4)`);
* `S_3 >= S_4 ==> S_0 <= A_fix` (paper pp. 31–34, with the repaired constant);
* `S_4 > S_3 ==> S_0 <= B` with the pinned `B` (paper pp. 34–35). The paper's
  `q`-sum runs over `q in C(P^{1/r} R, R)`, `q > P^{1/r}`, which is a subset of
  the pinned range `Finset.Ioc ⌊P^{1/r}⌋ ⌊P^{1/r} R⌋`; all summands are
  nonnegative, so the pinned (larger) range is a weaker, valid statement.

All ingredients used are already in mainline:

* `VKSmoothBasicStatement` (`SmoothSystemAux/Defs.lean`, card `M02D6C2A1CBA`);
* `VKZRDStatement` (`CountingToolsAux/ZRD.lean`, Ford Proposition ZRD, p. 12);
* `VKIncompleteCountTopStatement` (`CountingToolsAux/TopCount.lean`,
  `J_{t,k,h}(B) <= k^t |B|^t`, Ford p. 34);
* `VKIncompleteCountInterpStatement` (`SmoothSystemAux/HolderInterp.lean`,
  Ford (4.19), p. 41);
* `VKNonSingularStatement` (`CountingTools.lean`, Ford Lemma 2.4 / Wooley).

Missing from mainline (must be created, see §4): the squarefree kernel `s_0`,
the divisor relation `x D(Q) y`, the Jacobian `J(x)` of (4.2) together with its
Vandermonde factorisation, the four class predicates and counts `S_1..S_4`, and
the statement definitions `VKLemma41Hyp`, `VKLemma41A`, `VKLemma41B`,
`VKLemma41Statement`.

## 4. Recommended fix (maintenance card `FIX_M02D6C2A1CBD_CONST`)

1. Add the mainline statement module
   `src/ErdosDiscrepancy/Impl/LogAveragedElliott/ShortSumsAux/HighFreqAux/VKZeroFreeAux/ExpSumLargeLambdaAux/SmoothSystemAux/Lemma41Statement.lean`
   containing (in namespace
   `ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux`):
   * `VKSqfreeKernel (n : ℕ) : ℕ` (`= n.factorization.support.prod id`) and the
     elementary lemmas `VKSqfreeKernel_pos`, `VKSqfreeKernel_dvd`,
     `VKSqfreeKernel_squarefree`,
     `prime_dvd_VKSqfreeKernel (hp : p.Prime) : p ∣ VKSqfreeKernel n ↔ p ∣ n`,
     `VKSqfreeKernel_dvd_iff : VKSqfreeKernel a ∣ VKSqfreeKernel b ↔
        ∀ p, p.Prime → p ∣ a → p ∣ b`;
   * `VKDvdRel (Q : ℝ) (x : ℕ) (y : ℤ) : Prop :=
        ∃ d : ℕ, d ∣ x ∧ (d : ℝ) ≤ Q ∧ VKSqfreeKernel (x / d) ∣ VKSqfreeKernel y.natAbs`
     (Ford's `x D(Q) y`, with `y` the integer `J(x)`);
   * `VKJac41 (h k t : ℕ) (x : Fin t → ℕ) : ℤ` =
     `Matrix.det (fun i j => ((h + j : ℤ) * (x i : ℤ) ^ (h + j - 1)))`
     (Ford's `J(x)` of (4.2)) together with the Vandermonde factorisation
     `VKJac41 h k t x = (∏ j, (h+j)) * (∏ i, x_i^{h-1}) * ∏_{i<j} (x_j - x_i)`
     and `VKJac41_ne_zero` (distinct positive `x_i` and `t+h = k+1`);
   * the class predicates `VKClassS1`, `VKClassS2`, `VKClassS3`, and the counts
     `VKLemma41S0`, `VKLemma41S1`, `VKLemma41S2`, `VKLemma41S3`,
     `VKLemma41S4` (subtype `Fintype.card`s as in `VKIncompleteCount`);
   * `VKLemma41Hyp`, `VKLemma41A` (**with `(8 * Real.exp 1 * (t:ℝ)^2)^{2/η}` in
     place of `(2^{2t^2})^{2/η}`**), `VKLemma41B` and `VKLemma41Statement`
     (exactly the pinned form otherwise, including
     `∑ q ∈ Finset.Ioc ⌊P ^ (1/(r:ℝ))⌋₊ ⌊P ^ (1/(r:ℝ)) * R⌋₊`).
2. Repoint `src/Targets/M02D6C2A1CBD.lean` to import `...SmoothSystemAux.Lemma41Statement`
   (in addition to `...SmoothSystemAux.Lemma41`), so that the corrected
   statement is locked by the target and no later card can silently re-weaken it.
3. Optionally also pin the intermediate statements used by a split of
   `M02D6C2A1CBD`:
   * `VKLemma41DefsStatement` (the partition `S_0 = S_1+S_2+S_3+S_4` plus the
     `VKSqfreeKernel` / `VKJac41` lemmas),
   * `VKLemma41SmallVarStatement` (`S_0 <= 4 max(S_3,S_4)`),
   * `VKLemma41CaseS3Statement`
     (`S_4 <= S_3 → S_0 <= 4 S_3 → S_0 <= A_fix`),
   * `VKLemma41CaseS4Statement`
     (`S_3 < S_4 → S_0 <= 4 S_4 → S_0 <= B`).

## 5. Why this is a statement-pin problem and not a proof problem

The gap is a *numerical* comparison `8 e t^2 <= 4^{t^2}` that holds for all
`t >= 2` and fails at `t = 1`; no choice of Lean encoding can fix it. Two
possible repairs:

* **(preferred)** replace `(2^{2t^2})^{2/eta}` by `(8 e t^2)^{2/eta}` in `A`
  (this keeps full generality `t >= 1`, is provable by (*)/(**), and is
  stronger than the printed statement for all `t >= 2`);
* (alternative) add the hypothesis `2 <= t` (equivalently `h < k`) to the
  statement, keeping the printed constant. This is weaker than the first option
  and would additionally burden the downstream card `M02D6C2A1CBE` (Ford
  Lemma 4.2), whose own statement allows `t = 1` (`h = k`, `6t <= k`).

Note that the `B`-term of the pinned statement needs no change: its sum range
is a superset of the paper's, and its constant `4 k^{2t(1/(r eta)+1)}` matches
pp. 34–35 verbatim (the only repair needed there is the bookkeeping
`(q, J(x)J(y)) = 1 ⟹ q | J^*(x)`, which uses `sqrt R > k` from `R > k^2`).
