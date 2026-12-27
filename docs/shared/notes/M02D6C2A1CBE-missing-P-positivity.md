# M02D6C2A1CBE — pinned Ford Lemma 4.2 statement is false as written: missing `0 < P`

Session `3df8415e-4702-4afe-bbdf-26e92bf29d6d` (card `M02D6C2A1CBE`,
`SmoothSystemAux/Lemma42.lean`) found that the statement pinned by
`docs/shared/notes/M02D6C2A1CB-ford4-split-plan.md` for
`VKLemma42Statement` (Ford Lemma 4.2, p. 36) is **false in Lean** because it
omits the standing positivity hypothesis `0 < P`.

## 1. Why it is false

In `Real.rpow`, for `P < 0` and real exponent `y`,
`P ^ y = Real.exp (Real.log P * y) * Real.cos (y * π)`
(`Real.rpow_def_of_nonpos`; note `Real.log P = Real.log |P|`).  The pinned
statement only assumes `R = P ^ η` with `0 < η ≤ 2/(3h)` and
`(2/η)^3 ≤ R`; it never assumes `0 < P`.  If `P < 0`, all the hypotheses can
still be met (the `(4.11)` hypothesis is then vacuous, because
`P ^ (1/3) = |P|^(1/3) * cos(π/3) > 0 > P`), while the right-hand side can be
negative because the final factor is `P ^ E` with
`E = 2Lt − (t/2)(h+k) + Δ_L = t (2L − h + h α^L)`, whose cosine factor
`cos(E π)` may be negative.  The left-hand side is `0` (since `⌊P⌋₊ = 0`
makes `VKSmoothSet P R = ∅` and `L * t ≥ 1`).

### Explicit counterexample

* `k = 60`, `h = 60`, `t = 1`, `L = 3`;
  (`60 ≤ 60`, `h ≤ k`, `t+h = 61 = k+1`, `6t = 6 ≤ 60`, `1 ≤ L ≤ h/2 = 30`).
* `η = 1/90` (`0 < η = 1/90 = 2/(3·60)`).
* `P = - Real.exp 9000` (negative), `R = Real.exp 100 * Real.cos (Real.pi / 90)`.

Then:

* `Real.log P = 9000`, so `P ^ η = Real.exp (9000 · 1/90) * Real.cos (π/90) = R`
  (by `Real.rpow_def_of_nonpos` and `Real.log_abs`).
* `(2/η)^3 = 180^3`, while
  `R ≥ 2^100 · (1/2) ≥ 180^3` because `Real.exp 100 ≥ 2^100` and
  `cos(π/90) ≥ cos(π/3) = 1/2`.
* `(4.11)`: `P ^ (1/3) = Real.exp (log P / 3) * cos(π/3) > 0 > P`, so the
  implication `P^(1/3) ≤ Q → Q ≤ P → ...` is vacuous.
* `⌊P⌋₊ = 0`, so `VKSmoothSet P R = ∅`; since `L * t = 3 > 0`,
  `VKIncompleteCount 3 60 60 ∅ = 0`.
* The exponent of the last factor is
  `E = 2·3·1 − (1/2)(60+60) + VKDelta 60 1 3 = 10979/3600`, and
  `10979/3600 · π = 3π + 179π/3600`, hence
  `cos(E π) = − cos(179π/3600) < 0`.  Therefore `P ^ E < 0`.
* The other three factors of the right-hand side are strictly positive
  (`10η > 0`, `VKC 60 60 3 1 η P > 0`, `Real.exp 2 * R > 0`), so the whole
  right-hand side is `< 0`, contradicting `0 ≤ RHS`.

The attached file `docs/shared/notes/M02D6C2A1CBE/counterexample-old-statement.lean`
contains a machine-checked Lean proof
`not_testLemma42Statement : ¬ TestLemma42Statement` (where
`TestLemma42Statement` is a copy of the pinned statement), compiling with no
`sorry` (the file imports only `SmoothSystemAux/Defs.lean` and Mathlib).

## 2. The fix

Add the missing hypothesis `0 < P` to `VKLemma42Statement` (it becomes
`0 < η → η ≤ 2/(3h) → 0 < P → R = P^η → ...`).  Once `0 < P` is assumed,
`R = P^η ≥ (2/η)^3 > 1` with `η > 0` forces `P > 1`, so all uses of
`Real.log_rpow`/`Real.rpow` behave as in Ford's paper and the planned proof
(of pp. 36–38: base cases (4.13) via `J_t ≤ k^t |C|^t` and Lemma 2.3, induction
step via Lemma 4.1 with `r = h`, integral `q`-sum estimate, and (4.15)) goes
through.  The split-plan text has `R = P^η`; this was written with the usual
real-analysis convention that `P` is a positive real.

The corrected statement is in
`docs/shared/notes/M02D6C2A1CBE/fixed-statement.lean`.  Maintenance card
`FIX_M02D6C2A1CBE_POS` should:

1. create `src/ErdosDiscrepancy/Impl/LogAveragedElliott/ShortSumsAux/HighFreqAux/VKZeroFreeAux/ExpSumLargeLambdaAux/SmoothSystemAux/Lemma42Statement.lean`
   with the corrected statement (copy of `fixed-statement.lean`);
2. repoint `src/Targets/M02D6C2A1CBE.lean` to import both
   `...SmoothSystemAux.Lemma42Statement` and `...SmoothSystemAux.Lemma42`
   (copy of `fixed-target.lean`);
3. write a non-empty `notes/FIX_M02D6C2A1CBE_POS.tex`.

Because `SmoothSystemAux/Lemma42.lean` is not yet in mainline (card
`M02D6C2A1CBE` is abandoned and returns to READY), checking the repointed
target requires a `--stubs-file` with a precheck-only stub at
`src/.../SmoothSystemAux/Lemma42.lean` importing `Lemma42Statement` and
declaring `theorem vk_lemma42 : VKLemma42Statement := by sorry`.

A partial proof draft of the numerical core of Ford Lemma 4.2 (the
`k(8jt)^2(8e t^2)^{2/ν} ≤ k^{4/ν}` estimate and the
`4 k^{2t(1/(hν)+1)}(2ν)^{t/ν} ≤ (10η)^{t/η_1}` estimate) is saved in
`docs/shared/notes/M02D6C2A1CBE/partial-proof-draft.lean` for reuse after the
statement is fixed.
