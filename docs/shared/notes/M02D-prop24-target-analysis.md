# M02D (`Prop24Statement`) — target statement is NOT faithful to arXiv:1509.05422, Prop 2.4

**Conclusion of analysis:** the locked target `ErdosDiscrepancy.Specs.LogAveragedElliott.Prop24Statement`
(verification target `src/Targets/M02D.lean`) is **provably false** as written. It must be
re-stated in the paper-faithful form (2.5)/(2.6) below before it can be proved.

## 1. What the paper actually says

Tao, *The logarithmically averaged Chowla and Elliott conjectures for two-point correlations*,
`arXiv:1509.05422v4`, section 2, Proposition 2.4 (PDF p. 13, `docs/shared/papers/Tao2015-LogAveragedElliott.pdf`):

- **(2.5)** For all `H_- <= H <= H_+`:
  `sup_alpha sum_{x/omega<n<=x} (1/(Hn)) |sum_{j=1}^H g1(n+j) e(j alpha)| <= (log log H)/(log H) * log omega` (absolute constant).
- **(2.6)** In particular (same LHS) `= o_{H_- -> infinity}(log omega)` — a limit as the **lower endpoint H_-
  of the H-range tends to infinity** (so `log log H / log H -> 0` via `H >= H_-`).

Two structural features are essential and are both **lost** in the formalized target:

1. the factor `log log H / log H` (which is what MRT, `arXiv:1503.05121`, Lemma 2.2 + Theorem 2.3,
   actually yields — the card's own proof plan states this);
2. the `o`-term is indexed by `H_- -> infinity`, i.e. `H` must grow, **not** `A`.

## 2. What the formalized target asserts

```lean
def Prop24Statement : Prop :=
  forall (a b h eps Hm Hp ...), 1 <= a -> h != 0 -> 0 < eps -> 1 <= Hm -> Hm <= Hp ->
  forall delta : Real, 0 < delta ->
    exists A0 : Real, 1 < A0 /\ forall A : Real, A0 <= A -> forall (x omega) (g1), A <= omega -> omega <= x -> omega <= x / log x ->
      IsCompletelyMultiplicative g1 -> (forall n, 1 <= n -> norm (g1 n) = 1) -> (non-pretentious (2.3) at scale A) ->
      forall (H : Nat), Hm <= H -> H <= Hp -> forall alpha : Real,
        sum n in logSupport x omega, (1/(H*n)) * norm (sum j in Icc 1 H, g1 (n+j) * stdExp (j*alpha)) <= delta * log omega
```

Here `Hm` (= paper's `H_-`) is fixed **before** `delta` and the threshold `A0` are chosen, and the
conclusion is demanded for **every** `H in [Hm, Hp]`, in particular `H = Hm` when `Hm = 1`.
This drops the `log log H / log H` factor and replaces `H_- -> infinity` by `A -> infinity`. That reading is
strictly stronger than (2.5)/(2.6) and is **false**.

## 3. Counterexample (H = 1 reduces the LHS to a harmonic sum, independent of `g1`)

Take the instance `a = 1, b = 0, h = 1, eps = 1, Hm = 1, Hp = 2, delta = 1/2`, `H = 1`, `alpha = 0`,
`g1 = lambda` (Liouville). For any proposed `A0 > 1` set `A := max(A0, 5)`,

    omega := exp(exp A),   x := omega^2 = exp(2 exp A).

* Hypotheses: `A <= omega <= x` and `omega <= x / log x  <=>  2 log omega <= omega` all hold (omega = exp(exp A) >= e*A).
* `IsCompletelyMultiplicative lambda`, `|lambda(n)| = 1`: standard.
* Non-pretentiousness (2.3) at scale `A`: for all `q <= A`, all `chi` mod `q`, all `|t| <= A x`,
  `pretentiousDist lambda chi t x = sum_{p<=x} (1 + Re(conj chi(p) p^{-it}))/p >= sum_{p<=x} 1/p - |sum_{p<=x} conj chi(p) p^{-it}/p|`
  `>= log log x - O(1) = A + log 2 - O(1) >= A`
  (the twisted prime reciprocal sum is uniformly bounded by PNT / PNT-in-AP partial summation;
  cf. Granville-Soundararajan, `docs/shared/papers/GranvilleSoundararajan1999-DecayMeanValues.pdf`).
* Conclusion at `H = 1`: the inner sum is `lambda(n+1)*stdExp(0)`, of norm `1`, so
  `LHS = sum_{n in Ioc floor(x/omega) floor(x)} 1/n >= int_{floor(x/omega)+1}^{floor(x)+1} dt/t = log((floor(x)+1)/(floor(x/omega)+1)) >= log(omega/4)`
  `= log omega - log 4 >= (3/4) log omega` for `omega >= 16`,
  whereas `RHS = delta*log omega = (1/2) log omega`. So `LHS > RHS` — the conclusion **fails**, for every
  admissible `A0`. (Numerically at `A = 5`: `LHS >= 148.41 > 74.21 = RHS`.)

Hence `Prop24Statement` is refuted; no Lean proof exists and it cannot be finished honestly.

## 4. Suggested paper-faithful replacement (for whoever re-splits this card)

Either of the following equivalents of (2.5)-(2.6) keeps the paper's logic (entropy-decrement
step (2.7)-(2.8) consumes exactly this):

    /-- (2.5) with explicit factor: -/
    forall delta : Real, 0 < delta -> exists H0 A0 : Real, 1 < H0 /\ 1 < A0 /\
      forall H : Nat, H0 <= H -> forall A x omega g1, A0 <= A -> A <= omega -> omega <= x -> omega <= x / log x ->
        IsCompletelyMultiplicative g1 -> (forall n, 1 <= n -> norm (g1 n) = 1) ->
        (2.3 at scale A) -> forall alpha,
          sum n in logSupport x omega, (1/(H*n)) * norm (sum j in Icc 1 H, g1 (n+j) * stdExp (j*alpha))
            <= delta * Real.log omega

or, closer to (2.6) and to the downstream use (2.8): `sup_alpha E[(1/H)|sum_{j<=H} g1(n+j)e(j alpha)|] <= delta`
for all `H >= H0(delta)`, uniformly in `alpha`, with `E` the logarithmic average (`logExpect x omega ...`).
Note the downstream applications only need `H >= H0(delta)` (the entropy-decrement `H` grows), so the
`H0`-threshold form is exactly what sections 2-3 of the paper consume.

*Analysis by session `4f269701-122e-4477-9e37-dc43ab09a97f` (card `erdos-discrepancy:M02D`), 2026-12-26.*
