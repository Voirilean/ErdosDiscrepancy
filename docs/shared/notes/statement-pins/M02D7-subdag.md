# M02D7 sub-DAG: mean-square Dirichlet polynomial bound on `T₁` (MR Prop. 1 / MRT App. A, Prop. A.3)

Design note for card `M02D7`
(`src/ErdosDiscrepancy/Impl/LogAveragedElliott/ShortSumsAux/HighFreqMeanSquare.lean`).

## 1. Sources

* **MR**: K. Matomäki, M. Radziwiłł, *Multiplicative functions in short intervals*,
  arXiv:1501.04585v4, §§4–8, Lemmas 6–13 and Proposition 1, pp. 15–29.
  PDF: `docs/shared/papers/MatomakiRadziwill2015-MultiplicativeShortIntervals.pdf`.
* **MRT**: K. Matomäki, M. Radziwiłł, T. Tao, *An averaged form of Chowla's conjecture*,
  arXiv:1503.05121v3, Appendix A, Proposition A.2/A.3, Lemma A.5, pp. 21–24.
  PDF: `docs/shared/papers/MatomakiRadziwillTao2015-AveragedChowla.pdf`.

We formalize the `T₁` part of MRT Proposition A.3 for complex-valued,
completely multiplicative, 1-bounded `f : ℕ → ℂ`, using:
* `M02D1` (`ShortSumsAux/Defs.lean`): `ValidIntervals`, `HasTypicalFactors`,
  `primeDist`, `dirPolyTypical`, `countPrimesIn`;
* `M02D6` (`ShortSumsAux/HighFreqHalasz.lean`): `HighFreqHalaszStatement`
  (MRT Lemma A.5), replacing MR Lemma 3 in §8.3 with `ρ = 1/6 - 1/(3π) - ε`
  and `ρ/3 > 1/50` (so `1/48` is replaced by `ρ/3` in `P, Q, H` for `U`);
* the mainline mean value theorem
  `ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux.halaszMontgomeryVaughan`
  (MR Lemma 6, from `UnitReductionAux/HalaszAux/MontgomeryVaughan.lean`);
* the Vinogradov–Korobov zero-free region and log-derivative bound
  (`ShortSumsAux/HighFreqAux/VKZeroFree.lean` and `VKLogDerivBoundStatement`
  in `VKZeroFreeAux/LogDerivBound.lean`) for MR Lemma 11.

## 2. Main statement

`highFreqT1 f t₁ X` is the high-frequency set of MRT Proposition A.3 (p. 22):

```
highFreqT1 f t₁ X = {t : ℝ | (1/8) log log X ≤ primeDist f t₁ X
                              ∨ (log X)^{1/16} < |t - t₁|}.
```

This single predicate describes `T₁` in both branches of MRT:
if `M(f;X) ≥ (1/8) log log X`, then `T₁ = [-T,T]`; otherwise
`T₁ = {|t| ≤ T : |t - t₁| > (log X)^{1/16}}`.  It is exactly the branch
condition of `HighFreqHalaszStatement` (`M02D6`).

`HighFreqMeanSquareStatement` (defined in `HighFreqMeanSquare/Defs.lean`):

```
∃ C > 0, ∀ η, 0 < η → η < 1/6 → ∃ X_min > 1, ∀ X₀ X T P Q J f t₁,
  ValidIntervals η X₀ P Q J →
  √X ≤ X₀ → X₀ ≤ X → X_min ≤ X →
  1 ≤ T → T ≤ X/2 →
  IsCompletelyMultiplicative f →
  (∀ n ≥ 1, ‖f n‖ ≤ 1) →
  |t₁| ≤ X →
  (∀ u, |u| ≤ X → primeDist f t₁ X ≤ primeDist f u X) →
  ∫ t in (-T)..T, (if t ∈ highFreqT1 f t₁ X then
      ‖dirPolyTypical P Q J f (1 + it) X‖^2 else 0)
  ≤ C * (T / (X / Q 1) + 1)
      * ((log (Q 1))^{1/3} / (P 1)^{1/6 - η} + (log X)^{-1/50}).
```

Notes on the hypotheses:
* `1 ≤ T ≤ X/2`: MRT Proposition A.3 asserts the bound for all `T ≥ 1`; its
  proof (p. 22) says "we can assume `T ≤ X/2`" using the mean value theorem.
  The range `T > X/2` is left to the assembly of Proposition A.3 (`M02D8`),
  which has the Montgomery–Vaughan mean value theorem (`MR Lemma 6`) at hand.
* `|t₁| ≤ X` and minimality of `t₁` are as in MRT p. 22
  (`M(f;X) = inf_{|t|≤X} D(f, n ↦ n^{it}; X)^2`).
* `ValidIntervals η X₀ P Q J` supplies MRT's (A.1), (A.2) (which are MR's (2),
  (3)), the ordering/disjointness of `[P j, Q j]`, `P 1 > 10`, and
  `Q J ≤ exp(√(log X₀))`; together with `√X ≤ X₀ ≤ X` this gives
  `Q J ≤ exp(√(log X))`.
* Unlike MRT Proposition A.3, the `T₁` bound has **no** `M(f;X)/exp(M(f;X))`
  term; that term comes only from the `T₀` part (`M02D5`).

## 3. Paper facts and numerical choices

* MR Lemma 6 (mean value theorem) is already mainline:
  `halaszMontgomeryVaughan` in
  `UnitReductionAux/HalaszAux/MontgomeryVaughan.lean`.
* MR §8 uses `α_j = 1/4 - η (1 + 1/(2j))` (MR (20), p. 24) and
  `H_j = j² P_1^{1/6-η} / (log Q_1)^{1/3}` (MR p. 24).
* MR §8.3 uses
  `P_U = exp((log X)^{1-ρ/3})`, `Q_U = exp(log X / log log X)`,
  `H_U = (log X)^{ρ/3}`, where
  `ρ = 1/6 - 1/(3π) - ε` for a fixed small `ε > 0`.
  Since `1/6 - 1/(3π) ≈ 0.06056 > 3/50 = 0.06`, taking e.g. `ε = 1/10000`
  gives `ρ/3 > 1/50` with margin.  MRT p. 24 states exactly this replacement
  of `1/48` by `ρ/3 > 1/50`.
* MR Lemma 11 is stated in `PrimeLargeValueStatement` with the explicit
  Vinogradov–Korobov decay
  `exp(-log P / ((log T)^{2/3} (log log T)^{1/3}))` and a `(log T)^2` factor;
  in §8.3 this gives a saving `exp(-(log X)^{1/5})` after inserting
  `P_U, T ≤ X`, which is more than enough.
* MR Lemma 5 (inclusion–exclusion
  `dirPolyTypical = ∑_{I ⊆ {1..J}} (-1)^{#I} subsetDirPoly I`) is already
  mainline in `LowFreqBound/Defs.lean` as
  `dirPolyTypical_eq_sum_subsetDirPoly_of_one_le_or_ne_zero` (inside
  `LowFreqDefsStatement`; the theorem is exported).  In §8.3 it is used to
  apply `M02D6` (`HighFreqHalaszStatement`) to `f * g_I`, with
  `keepPrime` excluding the prime intervals of `I`.  `ValidIntervals` implies
  `2^J ≤ (log X)^{o(1)}` (from (A.2)).
* MR Lemma 13 moment bound uses Shiu's Brun–Titchmarsh inequality.  Mainline
  supplies `shiu_large` (bounded completely multiplicative case,
  `LowFreqBound/HalaszProp/Shiu/MainLarge.lean`) and the full Shiu theorem
  `shiu_uniform_exponent` in upstream `selberg-sieve`
  (`.../LambdaBoxes/ShiuUniform/Main.lean`); the moment card may use either
  (plus elementary divisor-sum estimates).

## 4. Child DAG (`M02D7A`–`M02D7H` → `M02D7`)

All child modules live in
`src/ErdosDiscrepancy/Impl/LogAveragedElliott/ShortSumsAux/HighFreqMeanSquare/`.
Shared definitions and all proposition pins are in `HighFreqMeanSquare/Defs.lean`
(card `M02D7A`); a typeset draft is
`docs/shared/notes/M02D7/Defs-draft.lean`.

| Card | Module | Statement pin | Depends on | Paper |
| --- | --- | --- | --- | --- |
| `M02D7A` | `HighFreqMeanSquare/Defs.lean` | `HighFreqMeanSquareDefsStatement` + all definitions | — | MRT App. A p. 22; MR §§4–8 notation |
| `M02D7B` | `HighFreqMeanSquare/MeanValue.lean` | `DirichletLargeValueStatement` (Lemmas 6, 7, 9, 10) | `M02D7A` | MR §4, pp. 15–17 |
| `M02D7C` | `HighFreqMeanSquare/PrimeLargeValue.lean` | `PrimeLargeValueStatement` (Lemmas 8, 11) | `M02D7A`, `M02D7B` | MR §4, pp. 15–18 |
| `M02D7D` | `HighFreqMeanSquare/Buchstab.lean` | `BuchstabDecompositionStatement` (Lemma 12) | `M02D7A` | MR §5, pp. 18–20 |
| `M02D7E` | `HighFreqMeanSquare/Moment.lean` | `MomentComputationStatement` (Lemma 13) | `M02D7A` | MR §6, pp. 20–21 |
| `M02D7F` | `HighFreqMeanSquare/Sections81_82.lean` | `HighFreqTjBoundStatement` | `M02D7A`, `M02D7D`, `M02D7E` | MR §§8.1–8.2, pp. 25–27 |
| `M02D7G` | `HighFreqMeanSquare/Section83.lean` | `HighFreqUBoundStatement` | `M02D7A`, `M02D7B`, `M02D7C`, `M02D7D` (+ `M02D6`) | MR §8.3, pp. 27–29 with MRT Lemma A.5 |
| `M02D7H` | `HighFreqMeanSquare/Main.lean` | `HighFreqMeanSquareStatement` (assembly) | `M02D7A`, `M02D7F`, `M02D7G` | MR §8.4, p. 29 / MRT Prop. A.3 |

The split was accepted in traditional (non-experimental) mode **without**
`reductionFiles`; hence the parent `M02D7` wrapper `HighFreqMeanSquare.lean` is not
in mainline yet.  Once all children complete, the parent card becomes claimable and its
session should write
`theorem high_freq_mean_square : HighFreqMeanSquareStatement :=
  highFreqMeanSquareMain.1`
(a ready draft is `docs/shared/notes/M02D7/HighFreqMeanSquare-wrapper.lean`; a draft
`notes/M02D7.tex` is `docs/shared/notes/M02D7/M02D7.tex`).

The child split staged statement constants as ephemeral `sorry` definitions in
`stubFiles` (so `SPLIT_TYPECHECK` builds targets); these are discarded when the split is
accepted and `M02D7A` must write the real definitions with the *actual* proposition
bodies from `docs/shared/notes/M02D7/Defs-draft.lean`, not `sorry`.  All other child
target types are pinned by the names in that draft.

### Child details and proof routes

* **M02D7A (`Defs.lean`)**.  Copy the definitions from
  `docs/shared/notes/M02D7/Defs-draft.lean` verbatim (they are statement-pinned
  by the child targets): `highFreqT1`, `highFreqMeanSquareIntegrand`,
  `HighFreqMeanSquareStatement`, `mrAlpha`, `mrH`, `mrI`, `mrQPoly`, `mrRPoly`,
  `HasTypicalFactorsExcept`, `mrTjSet`, `mrUSet`, `mrDirPoly`,
  `mrPrimeDyadicPoly`, `mrDenseDyadicPoly`, `mrMomentL`, `noPrimeFactorIn`,
  `mrNoIntervalPrimeSum`, and all pin `def ...Statement : Prop`.
  Prove `highFreqMeanSquareDefs : HighFreqMeanSquareDefsStatement`:
  measurability of `highFreqT1` (its definition is constant in `t`, or a
  complement of a closed interval); continuity in `t` of
  `dirPolyTypical P Q J f (1+it) X` for `1 ≤ X`; nonnegativity and
  `IntegrableOn` of `highFreqMeanSquareIntegrand` on `[-T,T]`.

* **M02D7B (`MeanValue.lean`)**.  Prove
  `dirichletLargeValue : DirichletLargeValueStatement`:
  1. *Lemma 6*: from mainline `halaszMontgomeryVaughan` (change of variable
     `t ↦ t`; `mrDirPoly` is the same sum).
  2. *Lemma 7*: partition a well-spaced `S ⊂ [-T,T]` into `O(T)` unit intervals
     and combine Lemma 6 with the elementary derivative bound
     `|A'(t)| ≤ N ∑ |a_n|`; gives
     `∑_{t∈S}|A(t)|² ≪ (T+N) log(2N) ∑ |a_n|²`.
     Alternatively use the Selberg large sieve
     `Selberg.LargeSieve.sum_intervalIntegral_le_of_wellSpaced` from upstream.
  3. *Lemma 9*: Halász inequality for integers; use the standard selection of
     well-spaced high points and Lemma 6 plus the large-sieve/duality argument
     (see MR p. 16, [20, Theorem 9.6]); the `(N + |S|√T) log(2T)` shape is
     fixed in the statement pin.
  4. *Lemma 10*: finite-dimensional duality of the ℓ² operator norm
     (`‖X‖ = ‖Xᵀ‖`), by Cauchy–Schwarz/orthogonal decomposition.

* **M02D7C (`PrimeLargeValue.lean`)**.  Prove
  `primeLargeValue : PrimeLargeValueStatement`:
  1. *Lemma 8*: for `P(s) = ∑_{P≤p≤2P} a_p p^{-s}` with `|a_p|≤1`,
     `T ⊂ [-T,T]` well-spaced, `|P(1+it)| ≥ V^{-1}`, take
     `k = ⌈log T/log P⌉`, expand `P^k`, bound the coefficients in ℓ² and ℓ¹
     (using `∑_{p≤2P} 1/p ≪ 1`), then apply Lemma 7 to `P^k`; this yields
     `|T| ≪ T^{2 log V/log P} V² exp(2 (log T/log P) log log T)` (MR p. 15–16).
  2. *Lemma 11*: Halász inequality for primes.  Use Lemma 10 duality, reduce to
     `∑_{p∈[P,2P]} log p |∑_{t∈S} η_t p^{it}|²`; open the square, insert a
     smooth cutoff `f(p^k/P)` and use Perron/explicit formula for `-ζ'/ζ`
     shifted to the Vinogradov–Korobov region:
     mainline `vk_zero_free` (`VKZeroFree.lean`) provides both the zero-free
     region and `‖ζ'/ζ‖ ≤ C (log(|Im s|+2))^k`; this gives the stated
     `exp(-log P / ((log T)^{2/3}(log log T)^{1/3})) (log T)^2` loss.
     State and use the version with the VK exponent as pinned; it suffices for
     §8.3 because `log P_U ≈ (log X)^{1-ρ/3}` and `log T ≤ log X` give
     `exp(-(log X)^{1/5})`.

* **M02D7D (`Buchstab.lean`)**.  Prove
  `buchstabDecomposition : BuchstabDecompositionStatement` (MR Lemma 12,
  pp. 19–20).  This is a pure Dirichlet polynomial inequality:
  use the corrected identity (with the factor `1_{(p,m)=1}`!):
  ```
  ∑_{X≤n≤2X} a_n n^{-s}
    = ∑_{P≤p≤Q} c_p p^{-s} ∑_{X/p≤m≤2X/p, p∤m}
         b_m m^{-s} / (ω(m;P,Q)+1)
      + ∑_{X≤n≤2X, (n,∏p)=1} a_n n^{-s},
  ```
  where `a_{mp}=b_m c_p` for `p∤m`; split the `p`-sum into `v ∈ I` with
  `e^{v/H} ≤ p < e^{(v+1)/H}`, remove the boundary `X/p≤m≤2X/p` by
  over/undercounting into the error terms, then Cauchy–Schwarz over `v` and
  Lemma 6 on the remaining pieces.  The statement pin includes the
  `(T+X)/X + 1/H + 1/P` error term and the coprimality sum
  `mrNoIntervalPrimeSum`.  `1 ≤ H` makes `Q_{v,H}, R_{v,H}` well behaved.

* **M02D7E (`Moment.lean`)**.  Prove
  `momentComputation : MomentComputationStatement` (MR Lemma 13, pp. 20–21):
  expand `Q(s)^ℓ A(s)`, note its support is contained in
  `[X, 2^{ℓ+1} Y₁ X]`, apply Lemma 6 (`halaszMontgomeryVaughan` mainline),
  bound the number of ordered prime factorisations by `ℓ! · g(n)` with
  `g` multiplicative, `g(p^k)=k+1` for `Y₁≤p≤2Y₁` and `1` otherwise, and use
  a Shiu-type moment bound to get `∑_{Y≤n≤2Y} g(n)² ≪ Y`; summing over
  dyadic ranges gives `(T/X + 2^ℓ Y₁) (ℓ+1)!²`.

* **M02D7F (`Sections81_82.lean`)**.  Prove
  `highFreqTjBound : HighFreqTjBoundStatement` (MR §§8.1–8.2, pp. 25–27):
  let `S = HasTypicalFactors P Q J`, `S_j = HasTypicalFactorsExcept P Q J j`,
  `a_m=f(m)1_S(m)`, `b_m=f(m)1_{S_j}(m)`, `c_p=f(p)`; using disjointness of
  `[P_j,Q_j]` from ValidIntervals, verify `a_{mp}=b_m c_p` for `p∤m` and
  apply `M02D7D` (Lemma 12) with `H_j, P_j, Q_j` to each `T_j`.  Then:
  * `j=1` (`§8.1`): bound `∑_v e^{-2α₁v/H₁}|R_{v,H₁}|²` with Lemma 6;
    use `α₁ = 1/4 - 3η/2` and `H₁² P₁^{-2α₁}` to obtain
    `≪ (T/(X/Q₁)+1)(log Q₁)^{1/3}/P₁^{1/6-η}`.
  * `2 ≤ j ≤ J` (`§8.2`): on `T_j` there is `r ∈ I_{j-1}` with
    `|Q_{r,H_{j-1}}| > e^{-α_{j-1} r/H_{j-1}}`; multiply by a suitable power
    and apply `M02D7E` (Lemma 13) with
    `ℓ = ⌊(v/H_j)/(r/H_{j-1})⌋` (or the `Nat.ceil` pin; monotonicity absorbs
    rounding).  Use (A.1), (A.2) through `ValidIntervals` to get
    `E_j ≪ (T/X+1) j^{-2} P₁^{-1}`; sum over `j=2..J` to obtain
    `≪ (T/(X/Q₁)+1)(log X)^{-1/50}` (or direct `1/P₁`).
  Combine the sum into the single `∑_j` integral in the statement pin.

* **M02D7G (`Section83.lean`)**.  Prove
  `highFreqUBound : HighFreqUBoundStatement` (MR §8.3 with MRT Lemma A.5):
  apply `M02D7D` (Lemma 12) to `a_m=b_m=f(m)1_S(m)`, `c_p=f(p)` with
  `P_U = exp((log X)^{1-ρ/3})`, `Q_U = exp(log X/log log X)`,
  `H_U = (log X)^{ρ/3}`, `ρ = 1/6 - 1/(3π) - ε` (`ε` fixed, e.g. `1/10000`).
  Use `2^J ≤ (log X)^{o(1)}` and inclusion–exclusion (MR Lemma 5 /
  `LowFreqDefsStatement`) to write `1_S` as a sum of `sieveFn`-type factors, and
  apply `M02D6` (`HighFreqHalaszStatement`) to each `f·g_I` with the same
  `P_U,Q_U`; this bounds `max |R_{v,H_U}|` (and, via `M02D7C` Lemma 8/11 and
  Lemma 9, the sparse set) by `(log X)^{-ρ/3+o(1)}`; since
  `ρ/3 > 1/50` with margin, this is `≤ C (log X)^{-1/50}`.  The `T` bound
  gives `(T/X+1) ≤ (T/(X/Q₁)+1)` (as `Q₁ > 1`).  Note `M02D6` applies for
  `t ∈ U ∩ T₁` because `highFreqT1` contains exactly the branch hypothesis of
  `HighFreqHalaszStatement`; its scale parameter is `X` and its `X'` is
  `X e^{-v/H_U} ≥ √X` for `X ≥ X_min` (since `e^{v/H_U} ≤ Q_U ≪ √X`).

* **M02D7H (`Main.lean`)**.  Prove
  `highFreqMeanSquareMain : HighFreqMeanSquareStatement ∧ HighFreqMeanSquareDefsStatement`
  (the second component is `⟨mainProof, highFreqMeanSquareDefs⟩`, re-exporting the
  M02D7A API; the conjunction form is used because SPLIT_TYPECHECK rejects a child
  target definitionally equal to the parent target).  Main component (MR §8.4, p. 29):
  obtain constants from `M02D7F` and `M02D7G`; for every `t ∈ [-T,T]`, either
  `t ∈ mrTjSet ... j` for some `1≤j≤J` or `t ∈ mrUSet ... J` (by definition),
  hence on `highFreqT1`
  ```
  1_{T₁} ≤ ∑_{j∈Icc 1 J} 1_{T_j ∩ T₁} + 1_{U ∩ T₁}.
  ```
  Integrate on `[-T,T]`, split the finite sum and the two integrals, apply the
  two child bounds, and take the maximum of the two constants.

## 5. Downstream use (`M02D8`)

`M02D8` can use `HighFreqMeanSquareStatement` directly: for `T ≥ 1`:
* when `T ≤ X/2`, split `[-T,T]` into `T₀ = {|t-t₁|≤(log X)^{1/16}}` (if
  `M(f;X) < (1/8) log log X`) and its complement `T₁`; on `T₀`, use the
  pointwise bound of `M02D5` (squared and integrated); on `T₁`, use
  `HighFreqMeanSquareStatement`;
* when `T > X/2`, use the mean value theorem (MR Lemma 6,
  `halaszMontgomeryVaughan`) and absorb the trivial `O(T/X+1)` bound into
  the right-hand side (using `Q 1 > 1` and the positive `(log X)^{-1/50}`
  term).
The full Proposition A.3 bound (with the `M(f;X)/exp(M(f;X))` term from
`T₀`) follows.

## 6. Constraints

* Never `import Targets` / `Targets.*` from `Specs/` or `Impl/`.
* No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`
  in final deliverables.
* Do not modify `src/Targets/` or `src/ErdosDiscrepancy/Specs/`.
* `Defs.lean` definitions and proposition pins are statement-pinned: do not
  change them; child targets are locked when the split is accepted.
