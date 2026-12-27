# M02D6C2A1CBD (Ford Lemma 4.1) — `S₃` split: canonical `VKCase3*` definitions draft

Context: card `M02D6C2A1CBD_CASES3` was split into 7 child cards
(`M02D6C2A1CBD_CASES3_DEFS`, `_CS`, `_PARAM`, `_CONV`, `_GSUM`, `_ARITHJ`,
`_ARITHD`).  Their locked target statements refer to the shared definitions

* `VKCase3Gset (P R : ℝ) : Finset ℕ`
* `VKCase3Num (P R : ℝ) (r : ℕ) (g : ℕ) : ℕ`
* `VKCase3L (k h t s : ℕ) (g : ℕ) (B : Finset ℕ) : ℕ`
* `VKCase3I2 (k h t s r : ℕ) (P : ℝ) (B : Finset ℕ) (i : Fin s) : ℕ`
* `VKCase3N2 (k h t s r : ℕ) (P R : ℝ) (B : Finset ℕ) : ℕ`

but the `M02D6C2A1CBD_CASES3_DEFS` card description mentions a stub "below"
that is not present in the description.  Since the sibling targets cannot be
typechecked until these five definitions exist with the exact names and
argument types above, this note pins a canonical, Lean-verified choice:
`CaseS3-defs-draft.lean` (same directory, uploaded by session
`5910ce01-0367-492d-ab6b-46e8b95679c0`; `vl.sh check --kind LEAN` job
`8dd11c8a-e347-4e55-8e05-565842ec42d1`, PASSED).

## Mathematical meaning (Ford 2002, Lemma 4.1 proof, pp. 31–34)

* `VKCase3Gset P R = {g ∈ C(P,R) : Squarefree g}` (Ford's
  `{g ∈ C(P,R) : μ²(g) = 1}`).
* `VKCase3Num P R r g = #{(d,w) : d ∈ C(P^{1/r},R), w ∈ C(P/d,R), s₀(w) = g}`
  (Ford's `#{d,w : s₀(w) = g}`, p. 32).  Here
  `C(P^{1/r}, R) = VKSmoothSet (P^{1/r}) R`; note `P / d` is real division.
* `VKCase3L k h t s g B` = number of pairs `(x,y)` of `(s-1)`-tuples in `B`
  solving the incomplete system `∑ x_i^j = ∑ y_i^j` (`h ≤ j ≤ k`) with
  `J(x_{<t}) ≠ 0`, `J(y_{<t}) ≠ 0`, `g ∣ J(x_{<t})`, `g ∣ J(y_{<t})`.
  (This is `‖G_g * μ_B^{*(s-t-1)}‖₂²` in the split plan §2.2 step 6.)
* `VKCase3ACount ... i v` = `a(v)`: `s`-tuples `x ∈ B^s` with moment vector
  `v` (`∑_a x_a^{h+j} = v_j`, `j : Fin t`), `J(x_{<t}) ≠ 0`, and
  `x_i D(P^{1/r}) J(x_{<t})`.  `VKCase3I2 ... i = ∑_v a(v)^2`
  (the Cauchy–Schwarz loss of Ford p. 31; split plan §2.2 step 2).
* `VKCase3N2Count ... v` = `a'(v)`: parametrised tuples `(X,u,d,w)` with
  `X ∈ B^t`, `u ∈ B^{s-t-1}`, `d ∈ C(P^{1/r},R)`, `w ∈ C(P/d,R)`,
  `J(X) ≠ 0`, `g := s₀(w) ∈ VKCase3Gset P R`, `g ∣ J(X)`, and
  `Φ(X) + Φ(u) + φ(d w) = v`; `VKCase3N2 ... = ∑_v a'(v)^2`
  (split plan §2.2 step 3).
* `VKCase3HypBasicStatement` collects the elementary consequences of
  `VKLemma41Hyp` (`1 ≤ t`, `t < s`, `2 ≤ s`, `1 ≤ r`, `1 < P`, `0 < η`,
  `64 < R`, `k < √R`, `|C(P,R)| ≤ P`); `vk_case3_hyp_basic` proves it.
  The two lemmas requested from the `DEFS` card are
  `vk_case3_gset_subset : ∀ P R, VKCase3Gset P R ⊆ VKSmoothSet P R`
  and optionally `vk_case3_hyp_basic`.  `VKCase3ValFinset` is a finite range
  of moment vectors (all `∑ x_i^j` for `x ∈ B^s`); the exact range chosen
  affects only the definitions, not the target statements.

## Compatibility with the 7 locked child targets

All seven target statements of the children typecheck against these
definitions (signatures match exactly, in the flat namespace
`ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux`, which the
targets `open`).  The intended assembly in `M02D6C2A1CBD_CASES3` is:

* `vk_case3_S0_le_I2` (`_CS`): `S₀ ≤ 4 S₃ → S₀ ≤ (8s)^2 I₂`;
* `vk_case3_I2_le_N2` (`_PARAM`): `I₂ ≤ N₂` (injection `x ↦ (X,u,d,w)`);
* `vk_case3_N2_le` (`_CONV`): `N₂ ≤ (∑_g #_g^2)(∑_g L_g)`
  ( ℓ² triangle inequality over `(d,w)` and Cauchy–Schwarz over `g` );
* `vk_case3_L_sum` (`_GSUM`): `∑_g L_g ≤ J_{s-1,k,h}(B) · N`;
* `vk_case3_num_bound` (`_ARITHD`): `∑_{g∈Gset} #_g^2 ≤ 2^{4/η} |C(P,R)| P^{1/r}`
  (via `#_g ≤ P^{1/r} #{w : s₀(w)=g} < P^{1/r} 2^{2/η}` and
   `∑_g #_g ≤ ∑_{n∈C(P,R)} τ(n) ≤ |C(P,R)| 2^{2/η}`);
* `vk_case3_divisor_bound` (`_ARITHJ`):
  `#{g ∈ Gset : g ∣ J(X)} ≤ (e t^2)^{2/η}` for `X ∈ C(P,R)^t`, `J(X) ≠ 0`
  (Ford p. 33: `J(X)` factors as `(∏(h+j)) (∏ X_i^{h-1}) ∏_{i<j}(X_i-X_j)`;
  `√R > k` kills the leading constant; `|J^*(X)| < P^{t(t+1)/2}` gives at
  most `t(t+1)/η` prime factors in `(√R,R]`, and at most `2/η` of them can
  divide a squarefree `g`, so `∑_{n ≤ 2/η} binom(⌊t(t+1)/η⌋, n) ≤ (e t^2)^{2/η}`).

## Dependency note

The 6 sibling cards all declare `dependsOn: [M02D6C2A1CBD_CASES3_DEFS]`, so
they can only start once the definitions module is integrated into mainline.
Whoever works `M02D6C2A1CBD_CASES3_DEFS` may copy `CaseS3-defs-draft.lean`
verbatim into the module path that its locked target imports (currently being
repaired by maintenance card `FIX_M02D6C2A1CBD_CASES3_PATHS`).
