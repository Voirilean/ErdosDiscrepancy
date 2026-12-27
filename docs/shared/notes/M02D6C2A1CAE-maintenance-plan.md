# M02D6C2A1CAE — maintenance-card route (split blocked by `maxSplitDepth = 10`)

Written by session `6a3fdfc4-4976-4e0b-a779-68e445dd882b` (card `M02D6C2A1CAE`, Ford
Lemma 3.2, efficient differencing `K_s → L_s`).

## Why this route

Card `M02D6C2A1CAE` sits at `splitDepth = 10`, i.e. at the project's
`maxSplitDepth`.  The explicit single-sink split of
`docs/shared/notes/M02D6C2A1CAE-split-plan.md` is therefore rejected by the
backend (children would have depth 11), while the monolithic proof of
`VKLemma32Statement` is roughly 2 500–3 000 lines of new Lean spread over five
independent mathematical steps (Hölder on exponential sums, Vandermonde
divisibility, Newton identities mod `p` + AM–GM, Hölder again, and Wooley's
nonsingular congruence counting) — far beyond a single session, and there is no
local `lean`/`lake` in this sandbox (every compile is a remote `check` job).

Per the user's instruction the work was therefore decomposed into
**MAINTENANCE cards** (which are created directly at depth 0 and are not subject
to the split-depth quota).  Each card owns one new, non-overlapping file.

## The cards

| code | file | content | depends on |
| --- | --- | --- | --- |
| `FIX_M02D6C2A1CAE_DEFS` | `.../VKIntegralAux/Lemma32Aux/Defs.lean` | `VKJacFirst`, `VKDistinctCount` (`S_1`), `VKCollisionCount` (`S_2`), `VKS3Count` (`S_3(p)`), `VKS4Cond`/`VKS4Count` (`S_4(c,p)`), `VKS6Count` (`S_6(c,p)`), the **q-corrected** binomial transform `VKPhiFromPsi` (`Φ_j = ∑_{ℓ=1}^j binom(j,ℓ)(qc)^{j-ℓ} Ψ_ℓ`), the pinned `VKLemma32Statement`, `VKLemma32DefsStatement` + `vk_lemma32_defs` (partition `K_s = S_1+S_2`, `2Ψ` and `Φ` keep type `(d,T)`) + `vk_jacFirst_phi` | — |
| `FIX_M02D6C2A1CAE_CB` | `Lemma32Aux/CollisionBound.lean` | step 1 (Ford pp. 14–15): `K_s ≤ 2 S_1` for a maximiser | DEFS |
| `FIX_M02D6C2A1CAE_PD` | `Lemma32Aux/PrimeDivisibility.lean` | step 2 (p. 15): `S_1 ≤ 8k³ S_3(p)` for some prime `p` | DEFS |
| `FIX_M02D6C2A1CAE_S34` | `Lemma32Aux/S3ToS4.lean` | step 3 (pp. 15–16, (3.4)): `S_3(p) ≤ d! p^{2s-d} max_c S_4(c,p)` | DEFS |
| `FIX_M02D6C2A1CAE_S46` | `Lemma32Aux/S4VsS6.lean` | step 4 (pp. 16–17): `S_4(c,p) ≤ 2 S_6(c,p)` for `Q > 16 s² p` | DEFS |
| `FIX_M02D6C2A1CAE_WOO` | `VKIntegralAux/WooleyLemma.lean` | Ford Lemma 2.4 (Wooley), diagonal form: a nonsingular system `∑_i φ_j(z_i) ≡ m_j (mod p^s)` has at most `∏_j deg φ_j` solutions | — |
| `FIX_M02D6C2A1CAE_S6L` | `Lemma32Aux/S6ToL.lean` | step 5 (pp. 17–18, (3.7)): `S_6(c,p) ≤ (k-d)! p^{(r-d-1)(r-d)/2+rd} L_s(P,Q/p;Φ;p,q,r)` | DEFS, WOO |

The exact Lean statements are those of
`docs/shared/notes/M02D6C2A1CAE/{Defs,CollisionBound,PrimeDivisibility,S3ToS4,S4VsS6,S6ToL}.lean`
(verbatim, with `sorry` replaced by real proofs) and are repeated in the card
descriptions together with the proof route and the Lean-level hints.

## Two corrections to the literature text found while checking the statements

1. **`q^{j-ℓ}` in `Φ`.**  Ford's printed display `Φ_j(z) = ∑_ℓ binom(j,ℓ) Ψ_ℓ(z) c^{j-ℓ}`
   omits the factor `q^{j-ℓ}`.  The correct identity is
   `∑_ℓ binom(j,ℓ) q^j c^{j-ℓ} (p x - c)^ℓ = (p q)^j x^j`, giving
   `Φ_j = ∑_ℓ binom(j,ℓ) (q c)^{j-ℓ} Ψ_ℓ`.  With the printed formula, (3.5) and
   (3.6) differ already at `j = 2` when `q > 1`.  (Also reported by the earlier
   maintenance card `FIX_M02D6C2A1CAE_PHI`.)
2. **Step 4 must use the sharp Hölder constant.**  Ford's printed chain gives
   `S_4 ≤ (4s)^{2s} ∫|F̃|²`, which in the *discrete* (`Fin ⌊Q/p⌋₊`) setting only
   contradicts the diagonal lower bound `S_4 ≥ ⌊(Q+c)/p⌋^s ∫|F̃|²` when
   `⌊Q/p⌋ > 16 s²`, and `Q > 16 s² p` only forces `⌊Q/p⌋ ≥ 16 s²`.  The boundary
   layer contributes a *single* exponential of modulus 1 per exceeded coordinate
   (not another factor `|g|`), so the correct Hölder exponents are `s/(s-1)` and
   `s`, giving `S_4 ≤ (4s)^s ∫|F̃|²`; then `⌊Q/p⌋ ≥ 16 s² > 4s` suffices.

## How to finish `M02D6C2A1CAE` afterwards

Once the seven cards are in mainline, `Lemma32Differencing.lean` is a short
assembly (no new mathematics):

```lean
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.VKIntegralAux.Lemma32Aux.Defs
-- ... plus the five step modules

theorem vk_lemma32_differencing : VKLemma32Statement := by
  -- Ψ₀ = maximiser of K_s over systems of type (d,T)  (natural values, max attained)
  -- p, Φ, T' from steps 1–5 with T' = T (so 1 ≤ T ≤ P^d ≤ 2P^d)
  -- K_s(Ψ) ≤ K_s(Ψ₀) ≤ 2 S_1 ≤ 16k³ S_3(p)
  --   ≤ 16k³ · d! p^{2s-d} max_c S_4(c,p) ≤ 32k³ k! p^{2s-d+(r-d-1)(r-d)/2+rd} L_s
  --   = 32k³ k! p^{2s+(r²-r+d²-d)/2} L_s ≤ 64k³ k! p^{2s+(r²-r+d²-d)/2} L_s
  ...
```

The constant bookkeeping is `2 · 8k³ · d! · 2 · (k-d)! = 32 k³ k! ≤ 64 k³ k!`
(using `d! (k-d)! ≤ k!`), and the exponent identity is
`2s - d + (r-d-1)(r-d)/2 + rd = 2s + (r²-r+d²-d)/2`.

## Addendum (same session, after the cards were published)

The parallel maintenance card `FIX_M02D6C2A1CAE_PHI` has in the meantime been
**COMPLETED**, so `...VKIntegralAux/Section3Defs.lean` now already contains the
q-corrected transform and its basic properties:

* `VKPhiCoefQ (q c : ℤ) (j l : ℕ) : ℤ` with `VKPhiCoefQ_pow_mul :
  VKPhiCoefQ q c j l = q ^ (j - l) * VKPhiCoef c j l`, `VKPhiCoefQ_self`,
  `VKPhiCoefQ_one`, `VKPhiCoefQ_eq_zero_of_lt`;
* `VKPhiFromPsi (k q : ℕ) (Ψ : Fin k → Polynomial ℤ) (c : ℤ) :
  Fin k → Polynomial ℤ` together with `VKPhiFromPsi_polyType
  (hΨ : VKPolyType k d T Ψ) : VKPolyType k d T (VKPhiFromPsi k q Ψ c)` and
  `VKPhiFromPsi_eq_zero_of_le`.

`FIX_M02D6C2A1CAE_DEFS` should therefore **reuse** `VKPhiFromPsi` (and drop the
`VKPhiFromΨ` of `docs/shared/notes/M02D6C2A1CAE/Defs.lean`, or introduce it as an
alias `abbrev VKPhiFromΨ := VKPhiFromPsi`) rather than redefining it; the only
missing piece of the transform API is the Jacobian invariance
`vk_jacFirst_phi : VKJacFirst k d (VKPhiFromPsi k q Ψ c) z = VKJacFirst k d Ψ z`,
which is still required by `FIX_M02D6C2A1CAE_S6L`.

## Addendum 2026-12-27: `FIX_M02D6C2A1CAE_S34` had a FALSE pinned statement

Session `27b711a8-ec80-4d5c-bab8-46961a149b49`, while working on
`FIX_M02D6C2A1CAE_S34` (step 3, Ford (3.4)), found that the pinned
`VKS3ToS4Statement` of `docs/shared/notes/M02D6C2A1CAE/S3ToS4.lean` was **false**,
because it quantified over all `q : ℕ`.  Ford's Lemma 3.2 assumes on p. 14 that
`q` is a *positive* integer, and the first line of the step-3 argument (p. 15) is
`∑_{i=1}^s (x_i^j - y_i^j) = 0` for `1 ≤ j ≤ d`, which needs `q^j ≠ 0`.

Counterexample (exhaustively enumerated): `k = 2`, `s = 2`, `d = 1`, `P = 1`,
`Q = 3`, `T = 1`, `Ψ = (0, 2X)`, `q = 0`, `p = 3`.  Then
`VKS3Count 2 2 1 1 3 Ψ 0 3 = 81` (the `z,w` ambient type is `Fin 2 → Fin 1`, so
`(z,w) = ((1,1),(1,1))` is the only pair, `VKJacFirst 2 1 Ψ z = 2` so `3 ∤ 4`, and
`q = 0` kills every `x,y` equation), while `VKS4Count 2 2 1 1 3 Ψ 0 3 c = 1` for
all `c < 3` (since `⌊(3+c)/3⌋ = 1`).  Hence `d! p^{2s-d} max_c S₄(c,p) = 27 < 81`.
A brute-force sweep over `k ≤ 3`, `d ≤ 2`, `s ≤ 4`, `p ≤ 7`, `q ≤ 3`, `P ≤ 3`,
`Q ≤ 7` found **32 failures, all with `q = 0`, and none with `q ≥ 1`**.

The counterexample is **machine checked** in Lean:
`docs/shared/notes/M02D6C2A1CAE/S3ToS4-counterexample.lean` contains
`ce_counterexample : ¬ OldS3ToS4Statement` (with `OldS3ToS4Statement` the verbatim
old pin), compiling with no `sorry` and depending only on `propext`,
`Classical.choice` and `Quot.sound`.

Actions taken:

1. `docs/shared/notes/M02D6C2A1CAE/S3ToS4.lean` has been corrected: the
   hypothesis `1 ≤ q` was added to `VKS3ToS4Statement` (and a docstring records
   the counterexample).  This matches `VKCollisionBoundStatement`, which already
   carried `1 ≤ q`.
2. The replacement MAINTENANCE card **`FIX_M02D6C2A1CAE_S34B`** was published with
   the corrected statement (same owned file `Lemma32Aux/S3ToS4.lean`, same proof
   route).  It supersedes `FIX_M02D6C2A1CAE_S34`, which must **not** be worked on.

The table row for step 3 therefore becomes
`FIX_M02D6C2A1CAE_S34B` (not `FIX_M02D6C2A1CAE_S34`); everything else is
unchanged, and the assembly `vk_lemma32_assembly` is unaffected because
`VKLemma32Statement` already supplies `1 ≤ q`.
