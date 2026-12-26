# M02D5D1 addendum: completed `Defs-draft.lean` (statement Props reconstructed)

At the start of session `f7184d96-0095-4e3d-baee-b4020030f9a7` (card `M02D5D1`), the file
`docs/shared/notes/M02D5D/Defs-draft.lean` (sha256 `e3507016...`) contained the definitions
`yRough, ghsSmall, ghsLarge, lambdaEll, ghsS, ghsL, ghsLambdaSum, ghsIntegrand,
ghsTripleIntegral, ghsTermA, ghsTermB, ghsIntegrand23, ghsInt23, ghsIntegrand23Trunc,
ghsInt23Trunc, ghsIntegrand25, ghsTail25` and `GHSDefsStatement`, but it did **not**
contain the seven further `*Statement` Props requested by the card description
(`GHSProp21Statement`, `GHSLemma22Statement`, `GHSLemma22TruncStatement`,
`GHSShiuStatement`, `GHSLemma24Statement`, `GHSLemma25Statement`, `GHSEq26Statement`).

For card `M02D5D1` these seven Props were reconstructed from GHS arXiv:1706.03749 §2
(pp. 7–11) and from `docs/shared/notes/statement-pins/M02D5D-subdag.md` §3–§4, matching the
descriptions of the sibling cards `M02D5D2`–`M02D5D7`:

* `GHSProp21Statement`: Prop 2.1 with `10 ≤ y`, `y^2 ≤ x`, `1 ≤ T ≤ x^(9/10)`,
  universal `C > 0`, error `C * (x log y / log x + x log x / T)`.
* `GHSLemma22Statement` / `GHSLemma22TruncStatement`: for `10 ≤ y`, `x > 2` non-integer,
  `c > 1`, `Tendsto (fun U => ghsInt23 ...)` (resp. `ghsInt23Trunc ...`) to
  `∑_{n≤x} f n - ghsTermA - ghsTermB`.
* `GHSShiuStatement`: Shiu's bound for completely multiplicative `g : ℕ → ℝ` with
  `0 ≤ g ≤ 1`, `x ≥ 2`, absolute constant `C > 0`.
* `GHSLemma24Statement`: `‖ghsTermA y x f‖ + ‖ghsTermB y x f‖ ≤ C x log y / log x`
  (the form stated in the description of card `M02D5D5`).
* `GHSLemma25Statement`: `‖ghsTail25 y x T U f‖ ≤ C x log x / T` for `10 ≤ y`, `y^2 ≤ x`,
  `1 ≤ T ≤ x^(9/10)`, `T ≤ U`.
* `GHSEq26Statement`: `∑_{y<m<x/y} Λ(m)/m^(1-lam) ≤ C (x/y)^(max lam 0) min(1/|lam|, log x)`
  for `10 ≤ y`, `y^2 ≤ x`, `0 < |lam| ≤ 1`.

The definitions are verbatim; the statement Props above are exactly those implemented in
`src/ErdosDiscrepancy/Impl/LogAveragedElliott/ShortSumsAux/LowFreqBound/HalaszProp/Defs.lean`
(card M02D5D1) and the updated `Defs-draft.lean` in this directory contains all of them
together with `GHSDefsStatement` (it compiles standalone with Mathlib +
`ErdosDiscrepancy.Specs.Statements` + `...LowFreqBound.Defs`).
