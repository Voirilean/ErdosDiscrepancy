# Granville–Soundararajan references for `M02A3` (nonnegative Halász inequality)

Paper archived at `docs/shared/papers/GranvilleSoundararajan1999-DecayMeanValues.pdf`
(Andrew Granville and K. Soundararajan, *Decay of mean-values of multiplicative
functions*, arXiv:math/9911246; published Canad. J. Math. 55 (2003), 1191–1230).

## Target of `M02A3`

`M02A3` is Proposition 2.1(iii) of Tao, arXiv:1509.05422v4:
for real multiplicative `f` with `0 ≤ f(n) ≤ 1` and `x ≥ 16`,
```
(1/x) ∑_{n≤x} f(n) ≤ C ((S+1)e^{-S} + log log x / log x),
S = ∑_{p≤x} (1-f(p))/p = primeRecipDeficit f x.
```
This follows from **Granville–Soundararajan Corollary 1** with `T = log x / 2`:
for nonnegative real `f(p)` the minimum
`M(x,T) = min_{|y|≤2T} ∑_{p≤x} (1 - Re(f(p)p^{-iy}))/p`
is attained at `y=0` because `Re(f(p)p^{-iy}) = f(p) cos(y log p) ≤ f(p)`;
hence `M(x,T) = S`. The multiplicative version of Corollary 1 has the absolute
factor `∏_p (1 + 2/(p(p-1)))` and `(M+4/7)e^{γ-M}`; absorbing constants gives
the displayed bound. In the proof below, `1/T = 2/log x` is absorbed into
`log log x / log x` for `x ≥ 16`.

## Paper structure used by the split

| GS object | Location | Content | Child card |
| --- | --- | --- | --- |
| Definitions | §1, §4 | `F(s)=∏_{p≤x}(1+f(p)p^{-s}+f(p²)p^{-2s}+…)`, `F(s)=∑ f̃(n)n^{-s}` | `H01` |
| Mertens product + `F(1)` comparison | §1, §4 (4.5) | `∏_{p≤x}(1-1/p)^{-1}=e^γ log x+O(1)`; local factor comparison | `H02` |
| PNT with error | cited in §2 and §3b | `ψ(x)=x+O(x/log² x)` (paper uses `O(d/log²(2d))`) | `H03` |
| Montgomery–Vaughan Corollary 3 | cited in §3b | `∫_{-T}^T |∑_{n≤N}a_n n^{it}|² dt ≪ (T+N)∑|a_n|²` | `H04` |
| Lemma 2.2 (2.5) | §2 | maximum principle for `A(s)=∑ a_n n^{-s}` via Fourier transform of `e^{-α|z|}` | `H05` |
| Lemma 2.1 (2.1) | §2 | `|S(x)| ≤ (x/log x)∫_2^x |S(y)|/y² dy + O(x/log x)` | `H06` |
| Lemma 3.2 | §3b | mean-square bound for `F'(1+α+iy)/(1+α+iy)` | `H07` |
| Proposition 1 | §3b | key Halász inequality in terms of `max_{|y|≤T}|F(1+α+iy)|` | `H08` |
| Theorem 1 | §4 | `(1/x)|∑_{n≤x} f(n)| ≤ L(log(e^γ/L)+12/7)+O(1/T+log log x/log x)` | `H09` |
| Corollary 1, nonnegative case | §4 and §1 | specialize `M=S`, `T=log x/2` | `H10` |

## Deliberate simplifications/omissions (all safe for `M02A3`)

* Lemma 2.1 (2.2) and Lemma 2.2 (2.6) are used only for Theorem 4 (variation of
  averages) and are not needed for Theorem 1/Corollary 1; they are omitted.
* Lemma 2.3 and Theorem 3 are used for Theorem 4, not for Theorem 1/Corollary 1;
  they are omitted from this DAG.
* For nonnegative real `f`, every local Euler factor satisfies
  `|1+∑_{k≥1} f(p^k) p^{-k(1+α+iy)}| ≤ 1+∑_{k≥1} f(p^k) p^{-k(1+α)}`,
  so `max_{|y|≤T}|F(1+α+iy)| = F(1+α)` (and similarly at `α=0`,
  `max_{|y|≤2T}|F(1+iy)| = F(1)`). Cards `H07`–`H09` use this equivalent
  replacement, making the statements slightly weaker than the paper's
  generic-complex forms but sufficient for `M02A3`.
* `H03` (explicit PNT error) and `H04` (Montgomery–Vaughan mean-square
  inequality) isolate the two standard analytic inputs cited by
  Granville–Soundararajan; neither strengthens the paper.
