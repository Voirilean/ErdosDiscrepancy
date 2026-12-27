# M02D6C2A1CC — split plan: Ford Lemma 5.1 (reduction of the exponential sum)

Written by session `36862047-3b51-43a8-b672-816c8fb3c532` when splitting card
`M02D6C2A1CC` ("Vinogradov reduction inequality for the exponential sum (Ford Lemma 5.1)").
All statements are weakenings/pointwise forms of Kevin Ford, *Vinogradov's integral and
bounds for the Riemann zeta function*, Proc. London Math. Soc. (3) 85 (2002), 565–633,
arXiv:1910.08209, PDF at `docs/shared/papers/Ford2002-VinogradovIntegral.pdf`, Lemma 5.1
and its proof on pp. 42–45.  No statement is stronger than the paper.

The parent statement is pinned in `docs/shared/notes/M02D6C2A1C-ford5-split-plan.md`
(lines 131–170) and reproduced verbatim by the `stubFiles` of this split
(`Lemma51Aux/Defs.lean`).

## 0. Parent statement (locked, unchanged)

```lean
def VKWeight (N M1 M2 t : ℝ) (r s j : ℕ) : ℝ :=
  min (2 * (s : ℝ) * M2 ^ j)
    (2 * (s : ℝ) * M2 ^ j / ((r : ℝ) * (⌊M1⌋₊ : ℝ) ^ j)
      + (s : ℝ) * t * M2 ^ j / (Real.pi * (j : ℝ) * N ^ j)
      + 4 * Real.pi * (j : ℝ) * (2 * N) ^ j / ((r : ℝ) * t * (⌊M1⌋₊ : ℝ) ^ j) + 2)

def VKReductionRHS (N : ℕ) (t M1 M2 : ℝ) (k r s h g : ℕ) (B : Finset ℕ) : ℝ :=
  2 * M1 * M2 + t * (M1 * M2) ^ (k + 1) / ((k : ℝ) * (N : ℝ) ^ k) +
    (N : ℝ) * (M2 / (B.card : ℝ)) ^ ((1 : ℝ) / (r : ℝ)) *
      ( (5 * (r : ℝ)) ^ k * M2 ^ (-(2 * s : ℤ)) *
        ((⌊M1⌋₊ : ℝ) ^ (-(2 * r : ℤ) + ((k * (k + 1) / 2 : ℕ) : ℤ))) *
        (VKCompleteCount r k ⌊M1⌋₊ : ℝ) * (VKIncompleteCount s g h B : ℝ) *
        ∏ j ∈ Finset.Icc h g, VKWeight N M1 M2 t r s j ) ^
          ((1 : ℝ) / (2 * (r : ℝ) * (s : ℝ)))

def VKReductionStatement : Prop :=
  ∀ (N : ℕ), 1 ≤ N → ∀ (t : ℝ), (N : ℝ) ≤ t →
  ∀ (k r s : ℕ), 2 ≤ k → 2 ≤ r → 2 ≤ s →
  ∀ (h g : ℕ), 1 ≤ h → h ≤ g → g ≤ k →
  ∀ (M1 M2 : ℝ), 1 ≤ M1 → M1 ≤ N → 1 ≤ M2 → M2 ≤ N →
  ∀ (B : Finset ℕ), B.Nonempty → (∀ b ∈ B, 1 ≤ b ∧ (b : ℝ) ≤ M2) →
  ∀ (R : ℕ), N < R → R ≤ 2 * N → ∀ (u : ℝ), 0 < u → u ≤ 1 →
    ‖∑ n ∈ Finset.Ioc N R, ((n : ℂ) + (u : ℂ)) ^ (-(t : ℂ) * Complex.I)‖ ≤
      VKReductionRHS N t M1 M2 k r s h g B
```

## 1. Children

All implementation files live under
`src/ErdosDiscrepancy/Impl/LogAveragedElliott/ShortSumsAux/HighFreqAux/VKZeroFreeAux/ExpSumLargeLambdaAux/Lemma51Aux/`
(`Aux` below) and use the flat namespace
`ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux`.

**Immutable spec file.**  All definitions and statement predicates of this split
(`VKWeight`, `VKReductionRHS`, `VKReductionStatement`, `VKe`, `VKGamma`, `VKPhaseExp`,
`VKPhaseSum`, `VKNearestIntDist`, `VKPowerVec`, `VKPowerImage`, `VKTupleCount`,
`VKPhaseTerm`, `VKInnerA`, `VKT`, `VKReductionDefsStatement`, `VKShiftStatement`,
`VKHolderStatement`, `VKCountStatement`, `VKell`, `VKf`, `VKFourierStatement`,
`VKMajorantStatement`) live in the immutable spec file
`src/ErdosDiscrepancy/Specs/VKReduction.lean` (installed via the split's
`specFiles`).  The six `Aux/*.lean` files import that spec file and only contain the
proof of the corresponding theorem (pinned with `sorry` in `stubFiles`); child target
types therefore never reference declarations from ephemeral stub modules.

| code | file | statement | depends on |
| --- | --- | --- | --- |
| `M02D6C2A1CC_DEFS` | `Aux/Defs.lean` | pinned definitions + `VKReductionDefsStatement` | — |
| `M02D6C2A1CC_SHIFT` | `Aux/Shift.lean` | `VKShiftStatement` (Ford (5.1)–(5.2)) | `DEFS` |
| `M02D6C2A1CC_HOLDER` | `Aux/Holder.lean` | `VKHolderStatement` (Ford (5.3)) | `DEFS` |
| `M02D6C2A1CC_COUNT` | `Aux/Count.lean` | `VKCountStatement` (Ford (5.6) + `|D_j| ≤ W_j`) | `DEFS` |
| `M02D6C2A1CC_FOURIER` | `Aux/Fourier.lean` | `VKFourierStatement` (Fourier identity for `ℓ`, `f_j`) | `DEFS` |
| `M02D6C2A1CC_MAJORANT` | `Aux/Majorant.lean` | `VKMajorantStatement` (Ford (5.4)–(5.6)) | `DEFS`, `COUNT`, `FOURIER` |

`M02D6C2A1CC` is rewired onto the terminal children `SHIFT`, `HOLDER`, `MAJORANT`.
The parent file `Lemma51Reduction.lean` (supplied in `reductionFiles` together with
`notes/M02D6C2A1CC.tex`) imports `Aux/Defs`, `Aux/Shift`, `Aux/Holder`, `Aux/Majorant`
and proves `vk_lemma51_reduction : VKReductionStatement` from the four child theorems and
the `rpow_factor` identity in `VKReductionDefsStatement`.

## 2. Statement pins

The authoritative pins are the `stubFiles` of the split.  Summary:

### `M02D6C2A1CC_DEFS` — `Aux/Defs.lean`

`Aux/Defs.lean` proves `vk_reduction_defs : VKReductionDefsStatement`; all
definitions quoted in this subsection live in `Specs/VKReduction.lean`.

* Parent definitions `VKWeight`, `VKReductionRHS`, `VKReductionStatement` (verbatim).
* Shared auxiliary definitions:
  * `VKe x = exp (2π i x)`;
  * `VKGamma t z j = (-1)^j t / (2π j z^j)`;
  * `VKPhaseExp k t z m = VKe (∑_{j<k} VKGamma t z (j+1) (m)^(j+1))`;
  * `VKPhaseSum k M t z B = ∑_{a=1}^M ∑_{b∈B} VKPhaseExp k t z (a b)`;
  * `VKNearestIntDist x = |x - round x|` (distance to the nearest integer);
  * `VKPowerVec k r M a = (∑_{i<r} (a_i+1)^{j+1})_{j<k} : Fin k → ℤ`;
  * `VKPowerImage k r M = image of VKPowerVec`;
  * `VKTupleCount k r M c = #{a : Fin r → Fin M | VKPowerVec a = c}`;
  * `VKPhaseTerm k t z b c = VKe (∑_j γ_j b^{j+1} c_j)`;
  * `VKInnerA k t z B ε c = ∑_{b∈B} ε_b VKPhaseTerm k t z b c`;
  * `VKT r k M s t z B ε = ∑_{c ∈ VKPowerImage k r M} ‖VKInnerA … c‖^{2s}`.
* `VKReductionDefsStatement` bundles:
  1. `tupleCount_not_mem`, `sum_tupleCount : ∑_c n(c) = M^r`,
     `sum_tupleCount_sq : ∑_c n(c)^2 = VKCompleteCount r k M`;
  2. `weight_pos : 0 < VKWeight N M1 M2 t r s j` under `1 ≤ N, M1, M2, t`, `2 ≤ s`, `1 ≤ j`;
  3. `rpow_factor`: the purely algebraic identity
     `(N/(M·C)) · P^{1/(2rs)} = N · (M2/C)^{1/r} · stuff^{1/(2rs)}`, where
     `P = C^{2s(r−1)} M^{2r(s−1)} Jr (5r)^k M^{k(k+1)/2} Js W` and
     `stuff = (5r)^k M2^{−2s} M^{−2r+k(k+1)/2} Jr Js W` (zpow exponents), for
     `1 ≤ N, M, C, M2`, `2 ≤ r, s`, `Jr, Js, W ≥ 0`.

### `M02D6C2A1CC_SHIFT` — `Aux/Shift.lean`

`VKShiftStatement`: for `N ≥ 1`, `t ≥ N`, `k ≥ 2`, `1 ≤ M1,M2 ≤ N`, `B` nonempty in
`[1,M2]`, `N < R ≤ 2N`, `0 < u ≤ 1`, and any real `Q` bounding
`‖VKPhaseSum k ⌊M1⌋ t z B‖` for every `z ∈ [N,2N]`,

```
‖∑_{N<n≤R} (n+u)^{-it}‖
  ≤ N/(⌊M1⌋·|B|) · Q + t(M1M2)^{k+1}/((k+1)N^k) + 2 M1 M2.
```

### `M02D6C2A1CC_HOLDER` — `Aux/Holder.lean`

`VKHolderStatement`: for `k,r,s ≥ 2`, `M ≥ 1`, `z ≥ 1`, `B` nonempty, there is
`ε : ℕ → ℂ` with `‖ε b‖ = 1` for `b ∈ B` such that

```
‖VKPhaseSum k M t z B‖^{2rs}
  ≤ |B|^{2s(r−1)} M^{2r(s−1)} J_{r,k}(M) · VKT r k M s t z B ε.
```

### `M02D6C2A1CC_COUNT` — `Aux/Count.lean`

`VKCountStatement` bundles:

* `count_small_phase`: for `K ≥ 0`, `δ > 0`, `γ > 0`,
  `#{d ∈ ℤ : |d| ≤ K ∧ ‖dγ‖ < δ} ≤ 4Kδ + 2Kγ + 4δ/γ + 2` (Ford (5.6), p. 44);
* `diff_card_le_weight`: under `N ≥ 1`, `t ≥ N`, `M ≥ 1`, `1 ≤ M2 ≤ N`, `r,s ≥ 2`,
  `j ≥ 1`, `N ≤ z ≤ 2N`, the set
  `D_j = {|d| < sM2^j − 1 : ‖d·|γ_j|‖ < 1/(2rM^j)}` satisfies
  `|D_j| ≤ VKWeight N M 1 M2 t r s j` (with `⌊(M:ℝ)⌋₊ = M`).

### `M02D6C2A1CC_FOURIER` — `Aux/Fourier.lean`

`VKFourierStatement` bundles (`A ≥ 1`, `0 < w`):

* `∀ y, ∑'_{c∈ℤ} e(c y) f_A(c) = (π² A/2) ℓ(y; 1/(2A))`, where
  `f_A(x) = (A sin(πx/(2A))/x)²` (value `(π/2)²` at `0`) and
  `ℓ(x;w) = max 0 (1 − ‖x‖/w)`;
* `0 ≤ ℓ ≤ 1`, `‖x‖ ≥ w → ℓ(x;w) = 0`;
* `0 < A → 0 ≤ f_A(x)`, and `1 ≤ A, 1 ≤ x ≤ A → 1 ≤ f_A(x)`.

**Important:** the Fourier identity holds for `A ≥ 1` only (for `0 < A < 1` the periodic
triangle overlaps itself); all applications have `A = r M^j ≥ 2`.

### `M02D6C2A1CC_MAJORANT` — `Aux/Majorant.lean`

`VKMajorantStatement`: under `N ≥ 1`, `t ≥ N`, `k,r,s ≥ 2`, `1 ≤ h ≤ g ≤ k`, `M ≥ 1`,
`1 ≤ M2 ≤ N`, `B` nonempty in `[1,M2]`, `N ≤ z ≤ 2N`, and `‖ε b‖ = 1` on `B`,

```
VKT r k M s t z B ε
  ≤ (5r)^k · M^{k(k+1)/2} · VKIncompleteCount s g h B ·
      ∏ j ∈ Finset.Icc h g, VKWeight N (M : ℝ) M2 t r s j
```
(recall `⌊(M:ℝ)⌋₊ = M`).

## 3. Proof routes (paper pp. 42–45)

### SHIFT (Ford pp. 42–43, (5.1)–(5.2))

Let `M = ⌊M1⌋`.  Averaging over the `M·|B|` pairs `(a,b)` with `1 ≤ a ≤ M`, `b ∈ B`
is exact after renaming the dummy integer `m = n + ab`.  For fixed `(a,b)`,
`∑_{N<m≤R} g(m)` and `∑_{N<n≤R−1} g(n+ab)` with `g(m) = (m+u)^{-it}` differ in at most
`2ab−1` unit-modulus terms (induction on `ab`, or symmetric difference of the two
integer intervals).  Averaging gives the error `≤ 2 M1 M2` since
`∑_{a≤M,b∈B} ab ≤ (M(M+1)/2)·|B|·M2` and `M ≤ M1`.

For `N < n ≤ R−1`, write `z = n+u ∈ [N,2N]` and
`(n+ab+u)^{-it} = z^{-it}·(1+ab/z)^{-it}`.  With `x = ab/z ≥ 0`, the integral remainder
`log(1+x) = ∑_{j=1}^k (-1)^{j−1} x^j/j + (-1)^k R_k(x)`, `|R_k(x)| ≤ x^{k+1}/(k+1)`
(valid for all `x ≥ 0`), and `|e^{iy}−1| ≤ |y|` give
`|(1+ab/z)^{-it} − VKPhaseExp k t z (ab)| ≤ t·x^{k+1}/(k+1)`.
Here `VKPhaseExp k t z (ab) = e(∑ γ_j (ab)^j)` with `γ_j = (-1)^j t/(2π j z^j)`.
Summing over `n` and `(a,b)` gives the `t(M1M2)^{k+1}/((k+1)N^k)` error (the `N`
from `R−1−N ≤ N` cancels one `N`), and the main term is bounded by
`(N/(M|B|))·Q`.

### HOLDER (Ford p. 43, (5.3))

For `S_b = ∑_{a=1}^M VKPhaseExp k t z (ab)` and `U = ∑_b S_b`:
`‖U‖^r ≤ |B|^{r−1} ∑_b ‖S_b‖^r = |B|^{r−1} ‖∑_b ε_b S_b^r‖` with `‖ε_b‖ = 1`.
Expanding `S_b^r` by the multinomial theorem:
`S_b^r = ∑_c n(c) VKPhaseTerm k t z b c` where `n(c) = VKTupleCount` and
`c = VKPowerVec a`.  Hence `∑_b ε_b S_b^r = ∑_c n(c) A_c` with `A_c = VKInnerA`.
The 3-factor Hölder interpolation

```
‖∑_c n(c) A_c‖^{2s}
  ≤ (∑_c n(c))^{2s−2} (∑_c n(c)^2) (∑_c ‖A_c‖^{2s})
```

(with exponents `s/(s−1)`, `2s`, `2s`) and the counting identities from `DEFS`
`∑ n(c) = M^r`, `∑ n(c)^2 = VKCompleteCount r k M` finish the proof.
Every factor is nonnegative; watch `(M^r)^{2s−2} = M^{2r(s−1)}`.

### COUNT (Ford (5.6), pp. 44–45)

For `δ < 1/2` (otherwise trivial: `2⌊K⌋+1 ≤ 2K+2 ≤ 4Kδ+2Kγ+4δ/γ+2`), each `d` with
`‖dγ‖ < δ` corresponds to an integer `m` with `|dγ − m| < δ`.  As `|dγ| ≤ Kγ`, the
intervals `[m−δ, m+δ]` meeting `[−Kγ,Kγ]` number at most `2γK + 1 + 2δ ≤ 2γK + 2`,
and each contains at most `2δ/γ + 1` points of the form `dγ`; multiply out.
Apply with `K = sM2^j − 1`, `γ = |γ_j| = t/(2πj z^j)`, `δ = 1/(2rM^j)` and use
`z ∈ [N,2N]`: `4Kδ ≤ 2sM2^j/(rM^j)`, `2Kγ ≤ stM2^j/(πjN^j)`,
`4δ/γ ≤ 4πj(2N)^j/(rtM^j)`; also `#{d : |d| ≤ sM2^j−1} ≤ 2sM2^j` gives the first
branch of `VKWeight`.

### FOURIER (Ford pp. 43–44)

`ℓ(x;w) = max(0, 1 − ‖x‖/w)` (periodic, `‖x‖ = |x − round x|`) has Fourier series
`ℓ(x;w) = (1/(π²w)) ∑_{n∈ℤ} (sin(π n w)/n)² e(n x)` (`0 < w ≤ 1/2`), and
`f_A(c) = A²π² (sin(π c/(2A))/(π c))² = (π² A w) · (Fourier coeff. of ℓ(·;w))` with
`w = 1/(2A)`, giving `∑_c e(c y) f_A(c) = (π²A/2) ℓ(y;1/(2A))` for `A ≥ 1`
(Poisson summation / Fourier inversion; the condition `A ≥ 1` makes `w ≤ 1/2` so the
periodisation of the triangle has no overlap).  `f_A ≥ 0` is immediate, and
`f_A(x) ≥ 1` for `1 ≤ x ≤ A` follows from `Real.mul_le_sin`:
`sin(πx/(2A)) ≥ (2/π)(πx/(2A)) = x/A`.

### MAJORANT (Ford pp. 43–45, (5.4)–(5.6))

With `A_j = r M^j ≥ 1` and `f_j = VKf (A_j)`, `f_j(c) ≥ 1` on `1 ≤ c ≤ rM^j`, and
`VKPowerVec` coordinates lie in `[r, rM^j]`.  Hence, using nonnegativity of the
extended terms,

```
VKT = ∑_{c ∈ image} ‖A_c‖^{2s}
   ≤ ∑_{c ∈ ℤ^k} (∏_j f_j(c_j)) ‖A_c‖^{2s}.
```

Expand `‖A_c‖^{2s}=A_c^s \overline{A_c}^s` as a sum over `(x,y) ∈ B^s × B^s`,
with difference vector `d_j = ∑ x_i^j − ∑ y_i^j`.  Absolute convergence (each
one-dimensional sum is `O(1/c²)`) lets one interchange sums and factor over `j`;
the `FOURIER` identity gives

```
VKT ≤ (π²r/2)^k M^{k(k+1)/2} ∑_{(x,y)} ∏_{j=1}^k ℓ(d_j γ_j; 1/(2rM^j)).
```

Since `0 ≤ ℓ ≤ 1`, drop the factors `j ∉ [h,g]`.  For `b ∈ B` and `s ≥ 2`,
`|d_j| ≤ sM2^j − s < sM2^j − 1` and `ℓ` is supported on `‖d_j γ_j‖ < 1/(2rM^j)`,
i.e. `d_j ∈ D_j`.  For fixed `(d_h,…,d_g)`, Proposition ZRD (already in mainline:
`.../SmoothSystemAux/CountingToolsAux/ZRD.lean`, theorem `vk_zrd`) applied to the
power-sum functions on `(Fin s → B)` bounds the number of pairs with that difference by
`VKIncompleteCount s g h B`.  Summing over `d_j ∈ D_j` and using `COUNT`
(`|D_j| ≤ VKWeight`) and `(π²/2)^k ≤ 5^k` (since `π² < 10`) gives the claim.

## 4. Protection rules

* Do not change the pinned parent definitions; do not import `Targets.*`; no
  `sorry`/`admit`/`axiom`/`native_decide`/`implemented_by`/`unsafe` in delivered files.
* `Aux/Fourier.lean`: keep the hypothesis `1 ≤ A` in `fourier_identity`.
* `Aux/Majorant.lean`: the `VKWeight` argument is `(M : ℝ)` (so `⌊(M:ℝ)⌋₊ = M`);
  the parent reduction rewrites `⌊M1⌋₊ = M`.
* `Aux/Defs.lean` contains the `rpow_factor` algebraic identity used by the parent
  reduction; its proof must only use real-power algebra (all bases positive, `2 ≤ r,s`).
