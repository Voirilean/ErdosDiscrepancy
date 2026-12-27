# M02D6C2A1CA — split plan: Ford Theorem 3, second part (`k ≥ 129`, Vinogradov integral)

Written by session `445bc47a-6743-4cc9-90ab-5475c1d67ba5` when splitting card
`M02D6C2A1CA`.  All statements follow Ford, *Vinogradov's integral and bounds for
the Riemann zeta function*, Proc. LMS 85 (2002), arXiv:1910.08209 (PDF at
`docs/shared/papers/Ford2002-VinogradovIntegral.pdf`), Theorem 3 (p. 6) and
§§2–3 (pp. 8–29).  The pinned target is only an **existential-constant**
weakening of Ford's Theorem 3 (second part), so a few harmless weakenings of the
intermediate constants are used; they are listed below.

## 0. Parent statement (pinned, NOT to change)

`M02D6C2A1CA` owns
`src/ErdosDiscrepancy/Impl/LogAveragedElliott/ShortSumsAux/HighFreqAux/VKZeroFreeAux/ExpSumLargeLambdaAux/VinogradovIntegralBound.lean`
(namespace `ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux`):

```lean
def VKCompleteCount (s k P : ℕ) : ℕ :=
  Fintype.card { xy : (Fin s → Fin P) × (Fin s → Fin P) //
    ∀ j : Fin k, ∑ i : Fin s, ((xy.1 i).val + 1) ^ (j.val + 1) =
                   ∑ i : Fin s, ((xy.2 i).val + 1) ^ (j.val + 1) }

def VKVinogradovIntegralStatement : Prop :=
  ∃ ρ θ η : ℝ, 0 < ρ ∧ 0 < θ ∧ 0 < η ∧ η ≤ 0.001 ∧
    ∀ k : ℕ, 129 ≤ k →
      ∃ s : ℕ, (s : ℝ) ≤ ρ * (k : ℝ) ^ 2 ∧
        ∀ P : ℕ, 1 ≤ P →
          (VKCompleteCount s k P : ℝ) ≤
            (k : ℝ) ^ (θ * (k : ℝ) ^ 3) *
              (P : ℝ) ^ (2 * (s : ℝ) - (k : ℝ) * ((k : ℝ) + 1) / 2 +
                η * (k : ℝ) ^ 2)
```

## 1. Children (single-sink DAG, sink = `M02D6C2A1CAJ`)

All child modules live in
`src/ErdosDiscrepancy/Impl/LogAveragedElliott/ShortSumsAux/HighFreqAux/VKZeroFreeAux/ExpSumLargeLambdaAux/VKIntegralAux/`
and use the flat namespace
`ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux`.

| code | file | statement | depends on |
| --- | --- | --- | --- |
| `M02D6C2A1CAA` | `Section3Defs.lean` | definitions (`J_{s,k}`, `K_s`, `L_s`, type `(d,T)`, `J_{k-d}`, `φ`, `δ₀`, `C_n`, `VKVinogradovIntegralAuxStatement`) + 8 elementary counting lemmas (`VKSection3BasicStatement`) | — |
| `M02D6C2A1CAB` | `NewtonBase.lean` | `J_{k,k}(P) ≤ k! P^k` (`VKBaseCaseStatement`) | AA |
| `M02D6C2A1CAC` | `VandermondeLemma.lean` | Ford Lemma 3.1: determinant formula, non-vanishing criterion, size bound (`VKVandermondeStatement`) | AA |
| `M02D6C2A1CAD` | `PrimeDensity.lean` | short-interval prime density from H03 (`VKPrimeDensityStatement`) | AA |
| `M02D6C2A1CAE` | `Lemma32Differencing.lean` | Ford Lemma 3.2 (efficient differencing `K_s → L_s`) | AA, AC |
| `M02D6C2A1CAF` | `Lemma33Differencing.lean` | Ford Lemma 3.3 (one difference step `L_s → K_s`) | AA |
| `M02D6C2A1CAG` | `Lemma34Iteration.lean` | Ford Lemma 3.4 (iteration of `j` steps) | AA, AE, AF |
| `M02D6C2A1CAH` | `Lemma35Iteration.lean` | Ford Lemma 3.5 (iteration over `n ≤ k²` steps) | AA, AB, AG |
| `M02D6C2A1CAI` | `DeficitDecay.lean` | uniform decay `δ₀(k,r,Δ) ∈ [Δ(1-2/k), Δ(1-1/k)]` for all `k ≥ 129` | AA |
| `M02D6C2A1CAJ` | `Assembly.lean` | `VKVinogradovIntegralAuxStatement` (verbatim copy of the parent statement) | AA, AB, AD, AH, AI |

`M02D6C2A1CA` is rewired onto the sink `M02D6C2A1CAJ`.

### Finishing the parent card `M02D6C2A1CA`

`VinogradovIntegralBound.lean` should import
`...VKIntegralAux.Section3Defs` and `...VKIntegralAux.Assembly`, and then

```lean
def VKVinogradovIntegralStatement : Prop := VKVinogradovIntegralAuxStatement

theorem vk_vinogradov_integral : VKVinogradovIntegralStatement := by
  unfold VKVinogradovIntegralStatement
  exact vk_vinogradov_integral_aux
```

(since `VKCompleteCount` and `VKVinogradovIntegralAuxStatement` are already
imported from `Section3Defs.lean`).  The parent's target file
`src/Targets/M02D6C2A1CA.lean` then verifies immediately.

## 2. Constants / deviations from Ford

The pinned statement only asks for **some** absolute `ρ, θ > 0` and
`0 < η ≤ 0.001`.  Hence:

1. **Final constants**: the assembly takes `s = N k` with `N ≤ 4k`
   (so `ρ = 4`), `θ = 8`, `η = 0.001`.  (Ford's sharper `ρ ≈ 3.22313`,
   `θ ≈ 2.4183` require the finite computation Program 1; they are not needed.)
2. **No finite computation**: Ford's Lemma 3.6 (valid for `k ≥ 1000`) and
   Program 1 (for `129 ≤ k ≤ 1000`) are replaced by the single uniform
   estimate `VKDeficitDecayStatement` (card AI), valid for every `k ≥ 129`.
   The proof takes `r = k` when `Δ ≤ k` (exact algebra gives
   `Δ − δ₀ = 2kΔ/(k²+Δ) ∈ [Δ/k, 2Δ/k]`) and `r = ⌊k − Δ/k + 1⌋` when
   `k ≤ Δ` (Ford's estimate (3.14) with `k ≥ 129` instead of `k ≥ 1000`),
   showing `δ' ≤ δ(1 − 1.7 δ?/k)`, in particular
   `Δ(1-1/k) ≥ δ₀(k,r,Δ) ≥ Δ(1-2/k)`.
3. **Prime density**: Ford's Lemma 2.1 uses explicit Rosser–Schoenfeld bounds
   for `π(x)`.  We only need: for some absolute `X₀`, all `x ≥ X₀` and
   `1/log x ≤ δ ≤ 1/2` satisfy `π((1+δ)x) − π(x) ≥ δx/(2 log x)`.  This follows
   from the already formalized explicit PNT (H03, `halaszPNTError`:
   `ψ(x) = x + O(x/log²x)`) with an absolute (unspecified) `X₀`, which is
   absorbed into `V = max(X₀, exp(1.5+1.5/ω), (200/ω) k³ log k)` in
   `VKLemma34Statement`/`VKLemma35Statement`; the final `θ` absorbs `log X₀`.
4. **Lemma 3.2 constants**: the statement uses at least `8 k³` primes in
   `(M, 2M]` (Ford: the `k³` smallest primes) and the constant `64` (Ford: `4`),
   and output `T' ≤ 2 P^d` (Ford: `T' = T`).  This absorbs the constant
   `∏ j!/(j-d-1)! ≤ k^{2k(k+1)}` and the `T^{2(k-d)} ≤ P^{2d(k-d)}` factor in
   the Vandermonde divisibility argument of Lemma 3.2 (`|J(z)J(w)| ≤
   P^{2k²+k} < M^{8k³} ≤ ∏ p`).  `Lemma 3.4`'s constants `k^{3k}` are kept.

## 3. Statement pins (Lean, abbreviated)

`Section3Defs.lean` defines (see the stub file for the full text):
`VKCompleteCount`, `VKIdPoly`, `VKPolyType`, `VKJacDet`, `VKTuple`,
`VKCountK`, `VKCountL`, `VKPi`, `VKPhiCoef`, `VKPhiRec`, `VKJ`, `VKDelta0`,
`VKCn`, `VKVinogradovIntegralAuxStatement`, plus the 8 lemmas of
`VKSection3BasicStatement`.

`Lemma32Differencing.lean`: `VKLemma32Statement` —
for `k ≥ 4`, `2 ≤ r ≤ k`, `d ≤ r-1`, `s ≥ d+1`, `P^{1/(k+1)} ≤ M ≤ P^{1/r}`,
`32 s² M < Q ≤ P`, `k ≤ M`, `q ≥ 1`, `Ψ` of type `(d,T)` with `1 ≤ T ≤ P^d`,
`8k³ ≤ VKPi (2M) - VKPi M`, there exist `Φ`, `T'`, `p` with `p` prime,
`M < p ≤ 2M`, `1 ≤ T' ≤ 2P^d`, `Φ` of type `(d,T')` and
`K_s(P,Q;Ψ;q) ≤ 64 k³ k! p^{2s + (r²-r+d²-d)/2} L_s(P,Q/p;Φ;p,q,r)`.

`Lemma33Differencing.lean`: `VKLemma33Statement` — for `s ≥ d`, `2 ≤ r ≤ k`,
`d ≤ k-2`, `q ≥ 1`, `p` prime, `Φ` of type `(d,T)`, there is `Υ` of type
`(d+1,T')` with `1 ≤ T' `, `T ≤ T' ≤ P T`, and
`L_s(P,Q;Φ;p,q,r) ≤ (2P)^k max(k^k J_{s,k}(Q), 2 p^{-rk}(J_{s,k}(Q) K_s(P,Q;Υ;pq))^{1/2})`.

`Lemma34Iteration.lean`: `VKLemma34Statement` — Ford Lemma 3.4 verbatim with
`J_{s,k}(Q) ≤ C Q^{2s - k(k+1)/2 + Δ}` (`Q ≥ 1` real), `j` satisfying (3.8),
`φ_i = VKPhiRec k r Δ j (j-i) ≥ 1/(k+1)`, `1/(3 log k) ≤ ω ≤ 1/2`,
`V ≥ exp(1.5+1.5/ω)`, `V ≥ (18/ω) k³ log k`, prime hypothesis for all
`M ≥ V`, `P ≥ V^{k+1}`: `J_{s+k,k}(P) ≤ k^{3k}(1+ω)^{4s+k²} C P^{2(s+k)-k(k+1)/2+Δ'}`
with `Δ' = Δ(1-φ_1) - k + (φ_1/2)(k²+k+r²-r)`.

`Lemma35Iteration.lean`: `VKLemma35Statement` — Ford Lemma 3.5 verbatim with
`VKCn` as `C_n`.

`DeficitDecay.lean`: `VKDeficitDecayStatement` — for `k ≥ 129`,
`0.001 k² ≤ Δ ≤ 0.5 k²`, there is `r ∈ [4,k]` with (3.11), `j = VKJ k r Δ`
satisfying (3.8), and `Δ(1-2/k) ≤ VKDelta0 k r Δ ≤ Δ(1-1/k)`.

`Assembly.lean`: `vk_vinogradov_integral_aux : VKVinogradovIntegralAuxStatement`.

## 4. Proof route of the assembly (`Assembly.lean`)

For `k ≥ 129`: `ω = 1/(3 log k)`, `η_ω = 1+ω`,
`V = max(X₀, exp(1.5+1.5/ω), (200/ω) k³ log k)` and
`hVprime` from `vk_prime_short_interval_k3`.  Build `Δ_n`, `r_n` recursively
using `Classical.choose` on `vk_deficit_decay` while `Δ_n > 0.001 k²`, and let
`N` be the first index with `Δ_N ≤ 0.001 k²`.  Because
`Δ_{n+1} ∈ [Δ_n(1-2/k), Δ_n(1-1/k)]` and `Δ_1 = k²(1-1/k)/2`,
`(1-1/k)^{N-1} ≤ 500·(1-2/k)^{-(N-1)}` gives `N ≤ 4k ≤ k²` and
`Δ_n ≥ 0.001 k² > 0` for `n ≤ N`.  `vk_lemma35_iteration` gives
`J_{Nk,k}(P) ≤ C_N P^{2Nk-k(k+1)/2+Δ_N}`.  The constant satisfies
`log C_N ≤ k log k + N(3k log k + ...) + (k+1) Δ_1 log V ≤ 8 k³ log k`
since `N ≤ 4k`, `log(1+ω) ≤ ω ≤ 1/log k`, `V ≤ k^7` (for `k ≥ 129`, noting
`X₀ ≤ V` just replaces `log V` by an absolute constant) and
`∑ (Δ_{n-1}-Δ_n) ≤ Δ_1 ≤ k²/2`.  Hence `C_N ≤ k^{8 k³}` (or adjust `θ` to any
larger constant) and `Nk ≤ 4 k²`, giving `ρ = 4`, `θ = 8`, `η = 0.001`.
