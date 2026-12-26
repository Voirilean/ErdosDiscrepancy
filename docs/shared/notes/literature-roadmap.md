# Literature Index & Formalization Roadmap (`erdos-discrepancy`)

## Target Paper

- **Primary paper**: Terence Tao, *The Erdős discrepancy problem*, Discrete Analysis 2016:1, 27 pp., `arXiv:1509.05363v6` (DOI: `10.19086/da.609`).
  - PDF: `docs/shared/papers/Tao2015-ErdosDiscrepancy.pdf`
  - Original LaTeX source: `docs/shared/papers/Tao2015-ErdosDiscrepancy.tex`

## Companion / Cited Papers Archived in `docs/shared/papers/`

1. **Logarithmically averaged Elliott conjecture (Theorem 1.9 / `\ref{elliott}`)**:
   - Terence Tao, *The logarithmically averaged Chowla and Elliott conjectures for two-point correlations*, `arXiv:1509.05422v4` (2016).
   - PDF: `docs/shared/papers/Tao2015-LogAveragedElliott.pdf`
   - Theorem 1.3 of `arXiv:1509.05422` is verbatim **Theorem 1.9** of `arXiv:1509.05363`.
   - Note: Uses the Green–Tao restriction theorem for the primes (`RestrictionClaim` in upstream `.deps/selberg-sieve/src/SelbergSieve/Specs/RestrictionStatements.lean`), together with Matomäki–Radziwiłł–Tao (`arXiv:1503.05121`) and Matomäki–Radziwiłł (`arXiv:1501.04585`) short-interval averages, Shannon entropy decrement, and Hoeffding concentration.

2. **Contour-shifting prime sum bound (used in Lemma 4.1 / `\ref{tb}`)**:
   - Kaisa Matomäki and Maksym Radziwiłł, *A note on the Liouville function in short intervals*, `arXiv:1502.02374v1` (2015).
   - PDF: `docs/shared/papers/MatomakiRadziwill2015-LiouvilleShortIntervals.pdf`
   - Lemma 2 (pp. 3–4) provides the Perron contour-shift argument from the Vinogradov–Korobov zero-free region used in Lemma 4.1 of `arXiv:1509.05363`.

## Reusable Upstream Exports (`.deps/selberg-sieve/`)

Upstream project `selberg-sieve` (Green–Tao 2006, *Restriction Theory of the Selberg Sieve, with Applications*) is pinned at revision 1318 and directly provides:
- `Selberg.RestrictionClaim`, `Selberg.MeanClaim` (`SelbergSieve.Specs.RestrictionStatements`) — prime restriction/extension estimates used in `arXiv:1509.05422`.
- `Selberg.SieveDensity.mertens_first`, `mertens_third_log_bound`, `mertens_third_lower` and `Selberg.mertens_prime_reciprocal_interval` — Mertens estimates for Sections 4–5 and `arXiv:1509.05422`.
- `Selberg.dirichlet_LFunction_bound_half`, `Selberg.dirichlet_LFunction_classical_zero_free`, `Selberg.BVBilinear.DyadicLargeSieve.dyadic_large_sieve` — analytic number theory primitives for Dirichlet $L$-functions and large sieve.

## Paper-to-Milestone Mapping (Wave 1 from `GENESIS`)

Shared specifications live in `src/ErdosDiscrepancy/Specs/Statements.lean`. All statements restrict sequences on `ℕ` to positive integers `n ≥ 1` (`Finset.Icc 1 n`), matching Tao's convention `ℕ = {1, 2, ...}`.

| Milestone | Paper Section & Result | Target Statement(s) | Dependencies | Impl Directory |
| --- | --- | --- | --- | --- |
| `M01` | §2 (`\ref{fourier-sec}`): Polymath5 Fourier-analytic reduction, Thm 1.1 ↔ Thm 1.8 & Cor 1.2 | `MeasureTheoreticDiscrepancyStatement.{0} → HilbertDiscrepancyStatement.{u}`, `HilbertDiscrepancyStatement.{u} → MeasureTheoreticDiscrepancyStatement.{u}`, `HilbertDiscrepancyStatement.{0} → OriginalDiscrepancyStatement` | none | `src/ErdosDiscrepancy/Impl/FourierReduction` |
| `M02` | Thm 1.9 (`\ref{elliott}`) = `arXiv:1509.05422` Thm 1.3 | `LogAveragedElliottStatement` | none | `src/ErdosDiscrepancy/Impl/LogAveragedElliott` |
| `M03` | §3 (`\ref{elliott-sec}`): van der Corput argument, Prop 1.10 (`\ref{star}`) & Remark 3.1 (`\ref{gil}`) | `LogAveragedElliottStatement → VanDerCorputPretentiousStatement.{u}`, `LogAveragedElliottStatement → MultiplicativeVanDerCorputStatement` | none | `src/ErdosDiscrepancy/Impl/VanDerCorput` |
| `M04` | §4 (`\ref{bcc-sec}`): Generalised Borwein–Choi–Coons analysis (Lemma 4.1 `\ref{tb}`, Euler products, Granville's perfect cancellation `\eqref{perf}`, diagonal lower bound) | `VanDerCorputPretentiousStatement.{u} → MeasureTheoreticDiscrepancyStatement.{u}` | none | `src/ErdosDiscrepancy/Impl/BorweinChoiCoons` |
| `M05` | §5 (`\ref{sumsec}`): Sums of multiplicative functions, Thm 5.1 | `MultiplicativeVanDerCorputStatement → BoundedMultiplicativeSumsStatement` | `M04` | `src/ErdosDiscrepancy/Impl/MultiplicativeSums` |

## Final Assembly (Wave 2 after `M01`–`M05` complete)

Once `M01`–`M05` are completed, `GENESIS` automatically returns to `READY` and submits `TERMINAL`, assembling `M01`–`M05` directly into unconditional proofs of:
- **Theorem 1.1** (`HilbertDiscrepancyStatement`)
- **Corollary 1.2** (`OriginalDiscrepancyStatement`)
- **Theorem 1.8 / 1.7** (`MeasureTheoreticDiscrepancyStatement`)
- **Theorem 1.9** (`LogAveragedElliottStatement`)
- **Proposition 1.10** (`VanDerCorputPretentiousStatement`)
- **Theorem 5.1** (`BoundedMultiplicativeSumsStatement`)

## Guidelines for Future Milestone Splits

- Inside `M02` (`LogAveragedElliott`), upload `arXiv:1501.04585` (Matomäki–Radziwiłł) and `arXiv:1503.05121` (Matomäki–Radziwiłł–Tao) to `docs/shared/papers/` before splitting their sub-theorems, and strictly follow `arXiv:1509.05422` Propositions 2.1–2.2, Theorem 2.3, §3 (entropy decrement), §4 (concentration & circle method).
- Inside `M04` (`BorweinChoiCoons`), note that Lemma 4.1 (`\ref{tb}`) requires a Vinogradov–Korobov-type zero-free region (`σ ≥ 1 - c / ((log |t|)^{2/3} (log log |t|)^{1/3})`) and `MatomakiRadziwill2015` Lemma 2 contour shift with lower prime cutoff `exp((log X)^θ)` for some `θ > 2/3` (e.g. `θ = 3/4`, since the boundary `θ = 2/3` written informally in `taodiscrepancy.tex` needs `θ > 2/3` for decay as in `[mr-short, Lemma 2]`).
