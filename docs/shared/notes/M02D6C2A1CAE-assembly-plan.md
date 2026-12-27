# M02D6C2A1CAE — verified assembly of Ford Lemma 3.2 (`K_s → L_s`)

Written by session `cc514f9f-b030-4f7a-85f1-56fe55520c7f` (card `M02D6C2A1CAE`,
Ford Lemma 3.2, efficient differencing).  **Everything in this note is
machine-checked**: the two Lean files below were compiled by remote `check --kind
LEAN` jobs with no `sorry` and only the axioms `propext`, `Classical.choice`,
`Quot.sound`.

* `docs/shared/notes/M02D6C2A1CAE/AssemblyGlue.lean` — 322 lines, **PASSED**
  (job `e15aaf05-c322-4aab-8fa5-06126d791c74`).  Imports only
  `...VKIntegralAux.Lemma32Aux.Defs`.
* `docs/shared/notes/M02D6C2A1CAE/AssemblyVerified.lean` — 481 lines, **PASSED**
  (job `94174ae0-7cad-4847-95e8-d57023554c74`).  The same eight glue lemmas **plus
  the complete assembly** `vk_lemma32_assembly` of `VKLemma32Statement` from the
  five step statements.  Since `CollisionBound.lean`, `S3ToS4.lean` and
  `S6ToL.lean` are not yet in mainline, that file contains verbatim local copies
  of `VKCollisionBoundStatement` (as in `FIX_M02D6C2A1CAE_CB2`),
  `VKS3ToS4Statement` (as in the current card `FIX_M02D6C2A1CAE_S34C`, i.e. with
  **both** `1 ≤ q` and `d ≤ k`) and `VKS6ToLStatement`; the other two
  (`VKPrimeDivisibilityStatement`, `VKS4LeS6Statement`) are imported from the
  mainline modules `Lemma32Aux/PrimeDivisibility.lean` and
  `Lemma32Aux/S4VsS6.lean`.

## 1. What is proved

### Glue lemmas (`AssemblyGlue.lean`, all new mathematics-free)

| declaration | content |
| --- | --- |
| `vk_countK_maximizer` | `K_s(P,Q;·;q)` attains its max over systems of type `(d,T)` (via `Nat.findGreatest` and the uniform bound `VKCountK_trivial`) |
| `vk_primes_of_vkPi` | `n ≤ π(2M) − π(M)` produces a `Finset` of exactly `n` primes in `(M, 2M]` |
| `vk_lemma32_M_bound` | `8k³` primes in `(M,2M]` ⇒ `4k³ ≤ ⌊M⌋₊ + 1` (there are at most `⌊2M⌋₊+1` integers below `2M`) |
| `vk_lemma32_P_floor` | … ⇒ `4k⁴ < ⌊P⌋₊`, using `P ≥ M^r ≥ M² ≥ (3k³)² = 9k⁶ ≥ 4k⁴+1` |
| `vk_lemma32_prod_lower` | `P^{k²−k} < ∏_{p∈𝒫} p`, using `P ≤ M^{k+1}`, `(k+1)(k²−k) ≤ 8k³`, `M ≥ 1`, `∏ p > M^{8k³}` |
| `vk_lemma32_prime_facts` | `0 < P`, `1 ≤ Q`, `d < p`, `16 s² p < Q` |
| `vk_lemma32_exp_identity` | `2s − d + (r−d−1)(r−d)/2 + rd = 2s + (r²−r+d²−d)/2` in `ℕ` (both halves even) |
| `vk_lemma32_factorial_le` | `d! (k−d)! ≤ k!` |

The first six answer exactly the hypotheses of the five step statements that are
*not* literally among the hypotheses of `VKLemma32Statement`; in particular the
`4k⁴ < ⌊P⌋₊` hypothesis of the pinned `VKCollisionBoundStatement` **is derivable**
(it is *not* a gap in the pin): from the `8k³`-prime hypothesis one gets
`M ≥ 4k³ − 1`, hence `P ≥ M^r ≥ M² ≥ 9k⁶ ≥ 4k⁴ + 1`.

### The assembly (`vk_lemma32_assembly`)

```
theorem vk_lemma32_assembly (hCB : VKCollisionBoundStatement)
    (hPD : VKPrimeDivisibilityStatement) (hS34 : VKS3ToS4Statement)
    (hS46 : VKS4LeS6Statement) (hS6L : VKS6ToLStatement) :
    VKLemma32Statement
```

Chain (with `Ψ₀` a maximiser, `𝒫` the `8k³` primes, `p` from step 2, `c` a
maximiser of `S₄(·,p)` over `c < p`, `Φ = VKPhiFromΨ k q Ψ₀ c`):

```
K_s(Ψ) ≤ K_s(Ψ₀) ≤ 2 S₁ ≤ 2·8k³ S₃(p)
       ≤ 16k³ · d! p^{2s−d} S₄(c,p)
       ≤ 16k³ · d! p^{2s−d} · 2 S₆(c,p)
       ≤ 32k³ · d! (k−d)! p^{(2s−d) + ((r−d−1)(r−d)/2 + rd)} L_s(P,Q/p;Φ;p,q,r)
       ≤ 64k³ · k! p^{2s + (r²−r+d²−d)/2} L_s .
```

The maximiser of `S₄` is obtained from `Finset.exists_max_image` on
`Finset.range p`; `Φ` keeps type `(d,T)` by `vk_lemma32_defs.2.2`, and `T' = T`
satisfies `1 ≤ T ≤ P^d ≤ 2P^d`.

## 2. How to finish `M02D6C2A1CAE` once the two missing cards land

**Update 2026-12-27 13:05 UTC (session `d2b30ae7-4d36-4539-89c2-20b5d536049e`).**
All step cards are now **COMPLETED** and their modules are in mainline:
`…_DEFS`, `…_GLUE`, `…_PHI`, `…_CB2`, `…_PD`, `…_S34C`, `…_S46P`, `…_WOO`,
`…_S6L_TR` (layer A, `Lemma32Aux/S6ToLTransform.lean`), `…_S6L_BD` (layer B,
`Lemma32Aux/S6ToLBStar.lean`) and `…_S6L` (`Lemma32Aux/S6ToL.lean`).
`M02D6C2A1CAE` itself is delivered by that session (module below, `check --kind LEAN`
on both the module and `src/Targets/M02D6C2A1CAE.lean` = PASSED).

The **complete, ready-to-paste final module** is

```
docs/shared/notes/M02D6C2A1CAE/Lemma32Differencing-ready.lean   (155 lines)
```

It contains *both* `vk_lemma32_assembly` (the assembly theorem — note that it is
**not** in mainline `Lemma32Aux/AssemblyGlue.lean`, which only carries the eight glue
lemmas) and `vk_lemma32_differencing : VKLemma32Statement`, and imports exactly

```
…Lemma32Aux.AssemblyGlue, …CollisionBound, …PrimeDivisibility,
…S3ToS4, …S4VsS6, …S6ToL
```

So finishing the card is: copy that file verbatim to
`src/…/VKIntegralAux/Lemma32Differencing.lean`, write a nonempty
`notes/M02D6C2A1CAE.tex`, run `check --kind LEAN` on the module and `finish`.
(Its assembly half is machine-checked: the same text with local copies of the three
statements compiled as `scratch/M02D6C2A1CAE/AssemblyCheck.lean`, job
`d0f59038-44b3-4302-8368-a5e20f21a9c4` = PASSED, only warnings about a redundant
`all_goals skip` / `push_cast`.)

The older sketch below is kept for reference.

## 2. How to finish `M02D6C2A1CAE` once the three missing cards land

Once `FIX_M02D6C2A1CAE_CB2`, `FIX_M02D6C2A1CAE_S34C` and
`FIX_M02D6C2A1CAE_S6L` (and its prerequisite `FIX_M02D6C2A1CAE_WOO`) are in
mainline, the file
`src/ErdosDiscrepancy/Impl/LogAveragedElliott/ShortSumsAux/HighFreqAux/VKZeroFreeAux/ExpSumLargeLambdaAux/VKIntegralAux/Lemma32Differencing.lean`
is *literally*:

```lean
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.VKIntegralAux.Lemma32Aux.AssemblyGlue
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.VKIntegralAux.Lemma32Aux.CollisionBound
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.VKIntegralAux.Lemma32Aux.PrimeDivisibility
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.VKIntegralAux.Lemma32Aux.S3ToS4
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.VKIntegralAux.Lemma32Aux.S4VsS6
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.VKIntegralAux.Lemma32Aux.S6ToL

open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

theorem vk_lemma32_differencing : VKLemma32Statement :=
  vk_lemma32_assembly vk_lemma32_collision_bound vk_lemma32_prime_divisibility
    vk_lemma32_s3_to_s4 vk_lemma32_s4_le_s6 vk_lemma32_s6_to_l
```

(the body of `vk_lemma32_assembly` is already written and verified in
`AssemblyVerified.lean`; it needs only the `import`s of the five step modules and
`AssemblyGlue`, and the three local statement copies deleted).  The maintenance
card `FIX_M02D6C2A1CAE_GLUE` puts `AssemblyGlue.lean` into mainline.


## 3. Status of the five step cards (2026-12-27, 12:00 UTC)

| step | card | file | status |
| --- | --- | --- | --- |
| — | `FIX_M02D6C2A1CAE_DEFS` | `Lemma32Aux/Defs.lean` | COMPLETED |
| — | `FIX_M02D6C2A1CAE_GLUE` | `Lemma32Aux/AssemblyGlue.lean` | COMPLETED |
| — | `FIX_M02D6C2A1CAE_PHI` | `Section3Defs.lean` (`q^{j-ℓ}` fix) | COMPLETED |
| 1 | `FIX_M02D6C2A1CAE_CB2` | `Lemma32Aux/CollisionBound.lean` | COMPLETED |
| 2 | `FIX_M02D6C2A1CAE_PD` | `Lemma32Aux/PrimeDivisibility.lean` | COMPLETED |
| 3 | `FIX_M02D6C2A1CAE_S34C` | `Lemma32Aux/S3ToS4.lean` | COMPLETED |
| 4 | `FIX_M02D6C2A1CAE_S46P` | `Lemma32Aux/S4VsS6.lean` | COMPLETED |
| 5 | `FIX_M02D6C2A1CAE_S6L` | `Lemma32Aux/S6ToL.lean` | COMPLETED (layers `…_S6L_TR`, `…_S6L_BD`) |
| — | `FIX_M02D6C2A1CAE_WOO` | `VKIntegralAux/WooleyLemma.lean` | COMPLETED |

Note that `FIX_M02D6C2A1CAE_S34`/`…_S34B` (statements false: missing `1 ≤ q`
resp. `d ≤ k`) and `FIX_M02D6C2A1CAE_S46` (superseded by `…_S46P`, whose file is
already in mainline) are stale and must not be worked on.  The assembly above
supplies `d ≤ k` to step 3 (`d + 1 ≤ r ≤ k`), so the extra hypothesis of the
current `VKS3ToS4Statement` is no obstacle.
