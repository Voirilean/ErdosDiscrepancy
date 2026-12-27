# M02D6C2A1CBE — split plan: Ford Lemma 4.2 (proof of `VKLemma42Statement`)

Written by session `44da8dc3-7732-4c8c-be5e-8f34b9b21616` when splitting card
`M02D6C2A1CBE` (`SmoothSystemAux/Lemma42.lean`).  The card sits at
`splitDepth = 10`; the project `maxSplitDepth` is `200`
(`experimentalFeatures = false`, traditional single-sink DAG mode).

Reference: Kevin Ford, *Vinogradov's integral and bounds for the Riemann zeta
function*, Proc. London Math. Soc. (3) 85 (2002), 565–633 (arXiv:1910.08209),
Lemma 4.2 and its proof, pp. 36–38
(`docs/shared/papers/Ford2002-VinogradovIntegral.pdf`).
The statement pin (with the standing hypothesis `0 < P` added by maintenance
card `FIX_M02D6C2A1CBE_POS`) is mainline
`SmoothSystemAux/Lemma42Statement.lean`; all definitions are in
`SmoothSystemAux/Defs.lean` and the flat namespace is
`ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux`.

## 0. Already proved numerical core (reusable)

`docs/shared/notes/M02D6C2A1CBE/partial-proof-draft.lean` (881 lines, no
sorry) **compiles with the current mainline** (verified in this session by
`vl.sh check --kind LEAN` on `scratch/Draft.lean`, job PASSED).  It contains,
as private lemmas:

* `keyA_const` : `60≤k → h≤k → t+h=k+1 → 6t≤k → 2≤j → j≤h/2 → 0<ν → ν≤2/h →
  k(8jt)^2 (8 e t^2)^{2/ν} ≤ k^{4/ν}`;
* `keyB_arith`, `log_le_52_750_mul`, `hk_le_of`, `keyB_general` :
  `... → 4 k^{2t(1/(hν)+1)} (2ν)^{t/ν} ≤ (10η)^{t/η1}` under
  `η ≤ ν ≤ η1`, `η ≤ 2/(3h)`, and the two ratio cases
  `(h≤100 ∧ 26/75 ≤ η/η1) ∨ (100≤h ∧ 343/1000 ≤ η/η1)`;
* elementary estimates `one_sub_inv_le_pow`, `pow_le_exp_neg_div`,
  `exp_neg_div_le_pow`, `pow_le_one_sub_add_sq`,
  `exp_neg_half_ge_165` (`exp(-1/2) ≥ 20/33`),
  `exp_neg_99_200_ge` (`exp(-99/200) ≥ 608/1000`),
  `exp_half_le_165` (`exp(1/2) ≤ 165/100`), etc.

The child `M02D6C2A1CBE_NUM` exposes the needed subset as the theorem
`vk42_numerics` (a conjunction — no new definitions are introduced, so the
split precheck needs only a theorem stub).

## 1. Children (single-sink DAG, sink = `M02D6C2A1CBE_ASM`)

Let `Aux = SmoothSystemAux/Lemma42Aux`.

| code | file | statement | depends on |
| --- | --- | --- | --- |
| `M02D6C2A1CBE_NUM` | `Aux/Numerics.lean` | `vk42_numerics` (keyA, keyB, exp/log bounds) | — |
| `M02D6C2A1CBE_SETUP` | `Aux/Setup.lean` | `vk42_setup` ((4.12), `η1` ranges/ratio, `C_L`) | NUM |
| `M02D6C2A1CBE_SUM` | `Aux/SumEstimate.lean` | `vk42_sum` (finite sum ≤ integral bound) | — |
| `M02D6C2A1CBE_BASE` | `Aux/Base.lean` | `vk42_base` ((4.13) at `j = 1`) | NUM, SETUP |
| `M02D6C2A1CBE_STEP` | `Aux/Step.lean` | `vk42_step` ((4.13) `j-1 → j`) | NUM, SETUP, SUM |
| `M02D6C2A1CBE_ASM` | `Lemma42.lean` | `vk_lemma42 : VKLemma42Statement` (sink, parent target) | NUM, SETUP, BASE, STEP |

The full Lean types are in the split JSON (`sessions/<SID>/split.json`,
submitted with `vl.sh split`); they are also duplicated verbatim in the
split `stubFiles` entries.  `rewireParentDependsOn = [M02D6C2A1CBE_ASM]`.

## 2. Setting and induction target

Fix `k h t L : ℕ`, `η P R : ℝ` satisfying (4.9)–(4.11) of Lemma 4.2:
`60≤k`, `h≤k`, `t+h=k+1`, `6t≤k`, `1≤L≤h/2`, `0<η≤2/(3h)`, `0<P`,
`R=P^η`, `(2/η)^3≤R`, and `|C(Q,R)| ≥ Q^{1/2}` for `P^{1/3}≤Q≤P`.

Basic consequences: `1≤t`, `51≤h`, `1<P`, `1<R`, `log R = η log P`,
`(k)^2 < R`, `(3h)^3 ≤ R`.

Put `α = VKAlpha h = 1 - 1/h` and, for `1≤j≤L` (natural powers),
```
Pj j := P ^ (α ^ (L-j))                          -- = P_j
Mj j := P ^ (α ^ (L-j)) * R ^ (-(h:ℝ) * (1 - α ^ (L-j)))  -- = M_j
η1   := Real.log R / Real.log (Mj 1)             -- η_1 = log R/log M_1
CL   := VKC k h L t η P                          -- C_L (global L)
```
We prove by induction on `j` the statement `(4.13)` **with the fixed global
constant `CL`** (no intermediate graphs `C_j` are needed):
```
H_j(M) := VKIncompleteCount (t*j) k h (VKSmoothSet M R)
∀ M, Mj j ≤ M → M ≤ Pj j →
  (H_j(M) : ℝ) ≤ (10η)^{(t*j)/η1} * CL * (e²R)^{(t/2)*j*(j-1)}
                   * M ^ (2*j*t - (t/2)*(h+k) + VKDelta h t j).
```
Taking `j = L`, `M = P` gives the lemma because `Pj L = P`, `Mj L = P`, and
`1/η1 = (1/η + h) α^{L-1} - h`
(exactly: `log M_1/log R = α^{L-1}/η - h(1-α^{L-1})`).

## 3. Proof of each child

### 3.1 NUM
Copy `partial-proof-draft.lean`, remove the old `VKLemma42Statement` def and
prove the conjunction `vk42_numerics` by the existing private lemmas.  Need to
add `Real.exp (51/100) ≤ 5/3` (from `exp_half_le_165` and
`exp x ≤ 1/(1-x)` for `x=1/100`: `(165/100)*(100/99) = 5/3`).

### 3.2 SETUP (`vk42_setup`)
All assertions are elementary consequences; key routes:

* `51≤h` by `omega` (`t = k+1-h ≥ k+1-k/6`).
* `α^L ≥ 3/5`: `α^L ≥ exp(-L/(h-1))` (`exp_neg_div_le_pow`) and
  `L/(h-1) ≤ h/(2(h-1)) ≤ 51/100`; `exp(51/100) ≤ 5/3` gives
  `exp(-51/100) ≥ 3/5`.  Then `α^{L-j} ≥ α^L` for `1≤j≤L`.
* `P^{1/3} ≤ Mj j`: `Mj j = P^{A - hη(1-A)}` with `A=α^{L-j}≥3/5`,
  `hη≤2/3`, hence exponent `≥ 3/5 - (2/3)(2/5) = 1/3`.
* `(8 L t)^20 < Mj j`: `P^{1/3} ≥ (2/η)^{1/η} ≥ (3h)^{75}` and
  `8Lt ≤ h²` gives `(8Lt)^20 ≤ h^40 ≤ (3h)^75`.
* `η ≤ η1 ≤ 3η`: `η1 = η log P/log M_1`;
  `M_1 ≤ P` gives `η1 ≥ η`; `M_1 ≥ P^{1/3}` gives `η1 ≤ 3η`.
* ratio cases: put `a = α^{L-1}`; then
  `η/η1 = log M_1/log P = a - hη(1-a) ≥ (5a-2)/3`.
  Since `(L-1)/(h-1) ≤ (h-2)/(2(h-1))`:
  - `h≤100`: `(h-2)/(2(h-1)) ≤ 49/99 ≤ 99/200`, so
    `a ≥ exp(-99/200) ≥ 608/1000`, giving `(5a-2)/3 ≥ 26/75`;
  - `h≥100`: `(h-2)/(2(h-1)) ≤ 1/2`, so
    `a ≥ exp(-1/2) ≥ 20/33`, giving `(5a-2)/3 ≥ 34/99 ≥ 343/1000`.
* `η ≤ log R/log M ≤ η1` for `M∈[Mj j, Pj j]`: lower from `M≤P`,
  upper from `M≥Mj j≥Mj 1`.
* `(Pj j)^α = Pj (j-1)` and `(Mj j)^α / R = Mj (j-1)` by real-power algebra
  (`Real.rpow_mul`, `Real.rpow_add`, `Real.rpow_natCast`), using
  `α^{L-j+1} = α^{L-j}·α` and `hα = h-1`.
* `CL` facts: `e^{t VKE j} ≤ CL` by definition `VKC` (sup over
  `Finset.Icc 2 L`); `k^t ≤ CL`: for `L=1` definitional, for `L≥2` it follows
  from `e^{t VKE 2} > k^t`.  Here `VKE 2 = α^{L-2}·4 log k/η` (the bracket
  `j-(j-1)/h-h+hα^j` vanishes at `j=2`), and
  `E_2 ≥ (3/5)·4·(3h/2) log k = (18/5)h log k > (h/5) log k ≥ t log k`
  using `t ≤ k/6 ≤ (h-1)/5`.
* `f_j = j - (j-1)/h - h(1-α^j)` bounds:
  `f_j ≥ 0` follows from the elementary inequality
  `(1-x)^j ≥ 1 - jx + (j-1)x²` for `j≥2, 0≤x≤1/2` (proved by induction);
  `f_j ≤ (j²-j)/(2h)` follows from `pow_le_one_sub_add_sq`
  (`α^j ≤ 1-j/h+j²/(2h²)`).

### 3.3 SUM (`vk42_sum`)
For `E ∈ [-5/8,-1/2]` we have `E<0`, hence for integers `q≥2`
`q^E ≤ ∫_{q-1}^{q} x^E dx`.  Summing over
`q ∈ Ioc ⌊M^{1/h}⌋ ⌊M^{1/h}R⌋` (empty case trivial) gives
`≤ ∫_1^{M^{1/h}R} x^E dx ≤ (M^{1/h}R)^{E+1}/(E+1)`
`≤ (8/3)(M^{1/h}R)^{E+1} ≤ exp 1 · R^{1/2} · M^{(E+1)/h}`
using `E+1 ≥ 3/8` and `1≤R`.  Mathlib `intervalIntegral.integral_rpow`
(or a direct `HasDerivAt` of `x^(E+1)/(E+1)`) can be used.

### 3.4 BASE (`vk42_base`)
`H_1(M) = J_{t,k,h}(C(M,R)) ≤ k^t |C(M,R)|^t` by
`vk_incomplete_count_top`.  With `ν = log R/log M ∈ [η,η1]` (Setup),
Lemma 2.3 `vk_smooth_card_upper` with `u = 1/ν = log M/log R`
(conditions: `(2u)^3 ≤ (2/η)^3 ≤ R`, `(2u)^3 ≥ (3h)^3 > 90000`, `u>0`)
gives `|C(M,R)| ≤ M(2ν)^{1/ν}`.  Since `τ ↦ (2τ)^{1/τ}` is increasing on
`(0,1/2)` (derivative of `log(2τ)/τ` is `(1-log(2τ))/τ²>0`), `ν≤η1` and
`2η1≤6η` give `|C(M,R)| ≤ M(6η)^{1/η1} ≤ M(10η)^{1/η1}`.  Finally
`k^t(10η)^{t/η1} M^t ≤ CL·(10η)^{t/η1} M^t` by Setup.  (The target
exponent of `M` at `j=1` is indeed `2t-(t/2)(h+k)+Δ_1 = t`.)

### 3.5 STEP (`vk42_step`)
Let `j≥2`, `M∈[Mj j,Pj j]`, and assume the IH at `j-1`.  Set
`s = t*j`, `ν = log R/log M ∈ [η,η1]`; note
`Mj j ≥ P^{1/3} > (8 s)^20` and `|C(M,R)| ≥ M^{1/2}` by (4.11).
Thus all hypotheses of `vk_lemma41` hold with `(k,h,t,s,r=h,η=ν,P=M,R)`.
It gives `H_j(M) ≤ max(A,B)`.

**A-branch.**  Using `(kX)^{t(j-1)} ≤ k^{4t(j-1)/ν} ≤ k^{4t(j-1)/η'_j}` from
`keyA_const`, where `η'_j = η α^{j-L}` and `ν ≥ η'_j` (since `M≤Pj j`),
together with `|C(M,R)| ≤ M(6η)^{1/η1}` (same proof as BASE):
```
A ≤ (6η)^{tj/η1} k^{4t(j-1)/η'_j} M^{tj + t(j-1)/h}
  = (6η)^{tj/η1} M^{2tj-(t/2)(h+k)+Δ_j} · k^{4t(j-1)/η'_j} M^{-t f_j}.
```
As `0≤f_j≤(j²-j)/(2h)` and `M ≥ Mj j ≥ R^{-h} P^{α^{L-j}}`,
`M^{-t f_j} ≤ R^{(t/2)j(j-1)} P^{-t f_j α^{L-j}}`.
The product `k^{4t(j-1)/η'_j} P^{-t f_j α^{L-j}} = exp(t·VKE k h L j η P)`
(because `4t(j-1)/η'_j = 4t(j-1)α^{L-j}/η` and VKE bracket is
`(4log k/η)(j-1) - f_j log P`).  By Setup this is `≤ CL`, so
`A ≤ (10η)^{tj/η1} CL (e²R)^{(t/2)j(j-1)} M^{E_j^target}`.

**B-branch.**  `B = 4 k^{2t(1/(hν)+1)} |C(M,R)|^t · S^{2t(j-1)}` where
`S = ∑_{M^{1/h}<q≤M^{1/h}R} H_{j-1}(M/q)^{1/(2t(j-1))}`.
Apply `keyB_general` (NUM, using the Setup ratio cases and `η≤ν≤η1`) to
`4k^{2t(1/(hν)+1)}(2ν)^{t/ν} ≤ (10η)^{t/η1}` and Lemma 2.3
`|C(M,R)| ≤ M(2ν)^{1/ν}`, giving
`4k^{2t(1/(hν)+1)}|C(M,R)|^t ≤ M^t(10η)^{t/η1}`.
For `q` in the range, Setup's identities give `M/q ∈ [Mj (j-1), Pj (j-1)]`,
so the IH yields (with `a = 2t(j-1)-(t/2)(h+k)+Δ_{j-1}`)
`H_{j-1}(M/q)^{1/(2t(j-1))} ≤ [pref]·M^{-E} q^E`, where
`E = -1 + (t/2(h+k)-Δ_{j-1})/(2t(j-1))
   = -1 + h(1-α^{j-1})/(2(j-1))`.
From `pow_le_one_sub_add_sq` and `one_sub_inv_le_pow`:
`-5/8 ≤ E ≤ -1/2`, so SUM gives
`S ≤ exp 1 · R^{1/2} · M^{(1-α^{j-1})/(2(j-1))}`.
Collecting terms and using `(h-1)α^{j-1}=hα^j` gives exactly
`B ≤ (10η)^{tj/η1} CL (e²R)^{(t/2)j(j-1)} M^{E_j^target}`.

### 3.6 ASD (`vk_lemma42`)
Induct on `j` (`1≤j≤L`) using `vk42_base` and `vk42_step`
(`Nat.le_induction`); note the IH in `vk42_step` is taken at the same fixed
`CL`.  Evaluate at `j=L`, `M=P`.  Convert natural powers `α^{L-j}` to the
real powers `α^{L-j}` appearing in `VKDelta`/`VKE`/`VKC` with
`Real.rpow_natCast`; rewrite `1/η1` as `(1/η+h)α^{L-1}-h` and use
`Real.rpow_le_rpow`/monotonicity to identify
`(10η)^{tL/η1} = (10η)^{tL((1/η+h)α^{L-1}-h)}`.
Then `VKLemma42Statement` follows.

## 4. Notes / pitfalls
* The cardinal parameter `ν` in Ford's (4.14) is `log R/log M` (small,
  `η≤ν≤η1≤3η`), not `log M/log R`; then `u = 1/ν = log M/log R` is the
  parameter of Lemma 2.3, and `(2ν)^{1/ν} = (2u)^u`.
* `VKC k h L t η P` is the *global* `C_L`; use it unchanged at every
  induction stage (monotonicity in the index is trivial since the sup range
  is `Icc 2 L`).
* `VKDelta h t j` uses `VKAlpha h ^ (j:ℝ)`; for natural `j` rewrite with
  `Real.rpow_natCast`.
* `VKIncompleteCount (t*j) k h` is definitionally `J_{tj,k,h}`; cast
  `((t*j : ℕ) : ℝ) = t*j` with `push_cast`.
