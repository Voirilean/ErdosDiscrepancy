# Ford Lemma 4.1 (`S₃` case, card `M02D6C2A1CBD_CASES3`) — proof guide for the 6 sibling cards

Status: `M02D6C2A1CBD_CASES3_DEFS` is **COMPLETED** and its module
`ErdosDiscrepancy/Impl/CaseS3Aux/CaseS3Aux/Defs.lean` (namespace
`ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux`) is in
mainline.  The seven locked targets now import
`ErdosDiscrepancy.Impl.CaseS3Aux.CaseS3Aux.<File>` (maintenance card
`FIX_M02D6C2A1CBD_CASES3_PATHS`).  Read the actual `Defs.lean` for the exact
definitions; this note records what each sibling has to prove and the
combinatorial identities that make the targets true for those definitions.

The definitions (as implemented in `Defs.lean`) are:

* `VKCase3Gset P R = (VKSmoothSet P R).filter Squarefree`.
* `VKCase3DWSet P R r g = { (d,w) : d ∈ C(P^{1/r},R), w ∈ C(P,R), s₀(w)=g, d*w ∈ C(P,R) }`
  and `VKCase3Num P R r g = |VKCase3DWSet P R r g|` (`#_g`).
  (Since `w ∈ C(P,R)`, `d*w ∈ C(P,R) ↔ w ∈ C(P/d,R)`, so this is Ford's `#_g`.)
* `VKCase3I2 k h t s r P B i₀` = number of pairs `(x,y) ∈ B^s × B^s` solving the
  system `∑ x_i^j = ∑ y_i^j (h ≤ j ≤ k)` such that **both** `x` and `y`
  satisfy `J(x_{<t}) ≠ 0 ∧ x_{i₀} D(P^{1/r}) J(x_{<t})`.
  Equivalently `I₂ = ∑_v a(v)^2`, where
  `a(v) = #{x ∈ B^s : Φ(x) = v, J(x_{<t}) ≠ 0, x_{i₀} D(P^{1/r}) J(x_{<t})}`
  (because `#{x : Φ(x)=v, pred x}·#{y : Φ(y)=v, pred y} = a(v)^2`).
  Note this is **not** `T_H = ∑_v a(v)b(v)`; the C-S step is
  `T_H ≤ (∑ a^2)^{1/2} (∑ b^2)^{1/2} = I₂^{1/2} S₀^{1/2}`.
* `VKCase3ParamType t s r P R B = Gset × (Fin t → B) × (Fin (s-t-1) → B) × C(P^{1/r},R) × C(P,R)`
  (a tuple `(g,X,u,d,w)`); `VKCase3ParamPred` says `J(X) ≠ 0`, `g ∣ J(X)`,
  `s₀(w) = g`, `d·w ∈ C(P,R)`.  `VKCase3N2` counts pairs of valid parametrized
  tuples whose `j`-th power sums `∑ X_i^j + ∑ u_i^j + (d w)^j` agree for all
  `h ≤ j ≤ k`.  Equivalently `N₂ = ∑_v (a'(v))^2` with `a'(v)` the number of
  valid parametrized tuples with power-sum vector `v`.
* `VKCase3L k h t s g B` counts pairs `((X₁,u₁),(X₂,u₂))` with
  `X_i : Fin t → B`, `u_i : Fin (s-t-1) → B`, `J(X₁) ≠ 0`, `g ∣ J(X₁)`,
  `J(X₂) ≠ 0`, `g ∣ J(X₂)`, and equal power sums
  `∑ X₁^j + ∑ u₁^j = ∑ X₂^j + ∑ u₂^j` (`h ≤ j ≤ k`).
  Equivalently `L_g = ∑_v G_g(v)^2`, where
  `G_g(v) = #{(X,u) : J(X) ≠ 0, g ∣ J(X), ∑ X^j + ∑ u^j = v}`.

## Per-card proof routes

* **`..._CS`** (`vk_case3_S0_le_I2`).  Assume `S₀ ≤ 4 S₃` and `hyp : VKLemma41Hyp`.
  Let `B = VKSmoothSet P R`.  For a solution in `S₃`, `¬S₁ ∧ ¬S₂` gives that the
  first `t` coordinates of `x` and `y` are positive and pairwise distinct, hence
  `J(x) ≠ 0`, `J(y) ≠ 0` (`VKJac41_ne_zero`).  Hence
  `S₃ ≤ ∑_{i=t}^{s-1} (U_i + V_i) = 2(s-t) T_H`, where
  `U_i = #{solutions : J(x_{<t}) ≠ 0 ∧ x_i D(P^{1/r}) J(x_{<t})}` and
  `T_H = U_t` (coordinate swaps in `[t,s)` preserve `J(x_{<t})`; swapping
  `x ↔ y` gives `V_i = U_i`).  With `a(v)`, `b(v) = #{x ∈ B^s : Φ(x)=v}`
  one has `T_H = ∑_v a(v) b(v)`, `S₀ = ∑_v b(v)^2`, and `I₂ = ∑_v a(v)^2`;
  Cauchy–Schwarz gives `T_H ≤ I₂^{1/2} S₀^{1/2}`.  Therefore
  `S₀ ≤ 4·2(s-t)·T_H ≤ 8s (I₂ S₀)^{1/2}`.  Since `S₀ > 0` (trivial diagonal
  solutions: `S₀ ≥ |C(P,R)|^s ≥ P^{s/2} > 0`), divide by `S₀^{1/2}` and square
  to get `S₀ ≤ (8s)^2 I₂`.
* **`..._PARAM`** (`vk_case3_I2_le_N2`).  Assume `B ⊆ VKSmoothSet P R`, `t < s`.
  For `x ∈ B^s` counted in `a(v)` at `i₀ = t`, use `VKDvdRel` to pick a witness
  `d ∣ x_t`, `d ≤ P^{1/r}` with `s₀(x_t/d) ∣ s₀(J)`.  Then `d ∈ C(P^{1/r},R)`,
  `w := x_t/d ∈ C(P/d,R) ⊆ C(P,R)`, `d·w = x_t ∈ C(P,R)`,
  `g := s₀(w) ∈ VKCase3Gset P R`, and `g ∣ J(X)` where
  `X = (x_0,…,x_{t-1})`, `u = (x_{t+1},…,x_{s-1})`.  The map
  `x ↦ (g, X, u, d, w)` is injective (it recovers `x_t = d·w` and all other
  coordinates), so `a(v) ≤ a'(v)` for every `v`, hence `I₂ ≤ N₂` after summing
  squares.  (`j`-power sums are `∑ X_i^j + (d w)^j + ∑ u_i^j = ∑ x_i^j = v_j`.)
  Here `t < s` is needed so `x_t` is outside the first `t` coordinates and
  `X,u` have `t + (s-t-1) = s-1` coordinates.
* **`..._CONV`** (`vk_case3_N2_le`).  No hypotheses.  Group parametrized tuples
  by `g = s₀(w)`; for `(d,w) ∈ VKCase3DWSet` and `v` a power-sum vector,
  `a'(v) = ∑_{g} ∑_{(d,w) ∈ DW_g} G_g(v - φ(d w))`, where
  `φ(dw)_j = (dw)^j`.  The finite-support `ℓ²` triangle inequality gives
  `‖a'‖₂ ≤ ∑_g (#_g) ‖G_g‖₂`; Cauchy–Schwarz over `g` and `L_g = ∑_v G_g(v)^2`
  give `N₂ = ‖a'‖₂² ≤ (∑_g #_g²)(∑_g L_g)`.  Note this works for all `t,s`
  because `Defs.lean`'s `VKCase3L` uses `(X,u)` with `X : Fin t → B` and
  `u : Fin (s-t-1) → B` (saturating subtraction), exactly matching
  `VKCase3ParamType`; when `t < s` these are the `(s-1)`-tuples of the plan.
* **`..._GSUM`** (`vk_case3_L_sum`).  Assume `t+h = k+1`, `t < s`.  When
  `t < s`, each pair counted in `L_g` concatenates to a pair of `(s-1)`-tuples
  `(x,y) ∈ B^{s-1} × B^{s-1}` solving the system, with `J(x_{<t}) ≠ 0`,
  `J(y_{<t}) ≠ 0`, `g ∣ J(x_{<t})`, `g ∣ J(y_{<t})`.  Thus
  `∑_{g∈gset} L_g = ∑_{(x,y) solution, J≠0 both} #{g∈gset : g ∣ J(x_{<t}), g ∣ J(y_{<t})}`
  `≤ ∑_{(x,y) solution, J(x_{<t})≠0} #{g∈gset : g ∣ J(x_{<t})} ≤ J_{s-1,k,h}(B)·N`
  by applying the hypothesis to `X = (x_0,…,x_{t-1}) : Fin t → B`.
* **`..._ARITHJ`** (`vk_case3_divisor_bound`).  For `X ∈ C(P,R)^t`, `J(X) ≠ 0`:
  `VKJac41_eq_prod` writes `J(X) = (∏_j (h+j))·(∏ X_i^{h-1})·∏_{i<j}(X_j-X_i)`.
  Every prime `p ∣ g ∈ Gset` satisfies `p > √R > k ≥ h+j`, so `p ∤ ∏(h+j)`,
  and `J* := (∏ X_i)·∏_{i<j}|X_i-X_j|` satisfies `g ∣ J*`.  Also
  `|J*| ≤ P^{t} · P^{t(t-1)/2} = P^{t(t+1)/2}` and every prime factor of `J*`
  is `> √R = P^{η/2}`, so `J*` has at most `t(t+1)/η` prime factors with
  multiplicity.  A squarefree `g ∣ J*` is a product of `n` distinct such primes
  with `0 ≤ n ≤ min(2/η, t(t+1)/η)`, giving
  `#{g} ≤ ∑_{n ≤ 2/η} binom(⌊t(t+1)/η⌋, n) ≤ ∑ (2t²/η)^n/n! ≤ t^{4/η} ∑ (2/η)^n/n! ≤ (e t²)^{2/η}`.
  (Use `t^{2n} ≤ t^{4/η}` for `n ≤ 2/η` and `t(t+1) < 2t²`.)
* **`..._ARITHD`** (`vk_case3_num_bound`).  Write `#_g = |DW_g|` with
  `DW_g ⊆ C(P^{1/r},R) × C(P,R)`, `s₀(w)=g`, `d w ∈ C(P,R)`.
  First bound: for fixed `w`, there are at most `P^{1/r}` choices of `d`, so
  `#_g ≤ P^{1/r} · M_g` with `M_g := #{w ∈ C(P,R) : s₀(w) = g} < 2^{2/η}`
  (Ford p. 33: if `g` has `n` prime factors then `w = ∏ p_i^{a_i}` with
  `a_i ≥ 1`, `∑ a_i < 2/η`, at most `binom(⌊2/η⌋, n) ≤ 2^{2/η}` choices).
  Second bound: `∑_g #_g = #{(d,w) : d ∈ C(P^{1/r},R), w ∈ C(P,R), dw ∈ C(P,R)}`
  `≤ ∑_{n ∈ C(P,R)} τ(n) ≤ |C(P,R)| · 2^{2/η}` because every `m ∈ C(P,R)`
  has `Ω(m) < 2/η` and `τ(m) ≤ 2^{Ω(m)} < 2^{2/η}`.
  Multiply `#_g ≤ P^{1/r} 2^{2/η}` by `∑_g #_g ≤ |C(P,R)| 2^{2/η}`:
  `∑_g #_g² ≤ (max_g #_g)(∑_g #_g) ≤ 2^{4/η} |C(P,R)| P^{1/r}`.
