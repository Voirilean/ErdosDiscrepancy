# M02D6C2 split — 参考定义 (statement pin)

由会话 `fd1221bd-8515-48c9-8df8-0d7b98af5c2e` 写；下列两个 `def` 已在本项目 Lean 4.16 环境里
通过类型检查（未证明）。**必须逐字保持定义，禁止弱化 / 改动量词顺序与常数依赖。**

背景见 `docs/shared/notes/M02D6C2-vk-split-plan.md`。
注意：`M02D6C2` 卡片旧描述中的「全素数」陈述已由 `FIX_M02D6C2_SEGMENT` 废止；权威的
`PrimeExpSumStatement` 是 mainline `HighFreqAux/PrimeExpSum.lean` 中的截断素数段版本。

## 模块 1：`src/ErdosDiscrepancy/Impl/LogAveragedElliott/ShortSumsAux/HighFreqAux/VKZeroFree.lean`

命名空间：`ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux`

```lean
import Mathlib
import ErdosDiscrepancy.Specs.Statements

noncomputable section
open scoped BigOperators Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-- **Vinogradov–Korobov zero-free region and logarithmic-derivative bound** for the Riemann
zeta function (Tao, *The Erdős discrepancy problem*, arXiv:1509.05363, proof of Lemma 4.1
(`\ref{tb}`); Montgomery, *Topics in Multiplicative Number Theory*, §9.5): there exist
constants `c > 0`, `C > 0` and `k : ℕ` such that every `s : ℂ` with `10 ≤ |Im s|`, `Re s ≤ 3`
and `Re s ≥ 1 - c / ((log |Im s|)^{2/3} (log log |Im s|)^{1/3})` satisfies `ζ(s) ≠ 0` and
`‖ζ'(s)/ζ(s)‖ ≤ C (log (|Im s| + 2))^k`.

The range `Re s ≥ 2` is classical (no zeros for `Re s > 1`, and `ζ'/ζ` is bounded by absolute
convergence of its Dirichlet series); the content is the Vinogradov–Korobov strip
`1 - c/(log|t|)^{2/3}(log log|t|)^{1/3} ≤ Re s ≤ 2`. -/
def VKZeroFreeStatement : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ k : ℕ,
    ∀ s : ℂ, 10 ≤ |s.im| →
      1 - c / ((Real.log |s.im|) ^ ((2 : ℝ) / 3) *
          (Real.log (Real.log |s.im|)) ^ ((1 : ℝ) / 3)) ≤ s.re →
      s.re ≤ 3 →
        riemannZeta s ≠ 0 ∧
          ‖deriv riemannZeta s / riemannZeta s‖ ≤ C * (Real.log (|s.im| + 2)) ^ k

theorem vk_zero_free : VKZeroFreeStatement

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
```

要点：
- `c, C, k` 必须在 `s` 之前（绝对常数，与 `s` 无关）；`k : ℕ` 允许未来实现取任意固定
  对数幂（文献只给出 `log^{O(1)}`，不要擅自固定成过小的 `k`）。
- 区域下界是 `1 - c / ((log |t|)^{2/3} (log log |t|)^{1/3})`，`|t| ≥ 10`，与
  Tao 引用的 Montgomery §9.5 / Khale 附录 B / Ford 1910.08205 Theorem 1 完全一致；
  `s.re ≤ 3` 只是方便下游 Perron 转换（`Re s ≥ 2` 部分是平凡的）。
- 需要同时给出 `riemannZeta s ≠ 0` 与 `‖ζ'/ζ‖ ≤ C (log(|Im s|+2))^k` 两条；
  导数界是 Tao 所说 "estimation of the logarithmic derivative in the zero-free region"
  的标准推论（也可用 Cauchy 估计从 `|log ζ| ≪ log^{O(1)}|t|` 得到）。

## 模块 2：`src/ErdosDiscrepancy/Impl/LogAveragedElliott/ShortSumsAux/HighFreqAux/PrimeExpSumPerron.lean`

命名空间：`ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux`

```lean
import Mathlib
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFree

noncomputable section
open scoped BigOperators Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-- The conclusion of `M02D6C2`, duplicated verbatim so that this child module does not need to
import the parent file `PrimeExpSum.lean` (which will later import this module). -/
def PrimeExpSumAuxStatement : Prop :=
  ∀ θ A η : ℝ, (2 / 3 : ℝ) < θ → θ < 1 → 0 < A → 0 < η →
    ∃ X₀ : ℝ, 1 < X₀ ∧
      ∀ X τ : ℝ, X₀ ≤ X →
        (Real.log X) ^ (20 : ℝ) ≤ |τ| → |τ| ≤ A * X →
        ‖∑ p ∈ (Finset.Ioc ⌊Real.exp ((Real.log X) ^ θ)⌋₊ ⌊X⌋₊).filter Nat.Prime,
            (p : ℂ) ^ (-(1 : ℂ) + (τ : ℂ) * Complex.I)‖
          ≤ η * ∑ p ∈ (Finset.Icc 2 ⌊X⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)

/-- Twisted Perron / contour-shift conversion: the Vinogradov–Korobov zero-free region and
log-derivative bound imply the large-shift prime exponential sum estimate. -/
def PrimeExpSumPerronStatement : Prop :=
  VKZeroFreeStatement → PrimeExpSumAuxStatement

theorem prime_exp_sum_perron : PrimeExpSumPerronStatement

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
```

要点：
- `PrimeExpSumAuxStatement` 的函数体必须与 mainline `PrimeExpSum.lean` 的
  `PrimeExpSumStatement` 完全一致（逐字）。父卡 `M02D6C2` 最后只需
  `theorem prime_exp_sum_bound : PrimeExpSumStatement := by
     unfold PrimeExpSumStatement PrimeExpSumAuxStatement
     exact prime_exp_sum_perron vk_zero_free`。
- 不得在 `PrimeExpSumPerron.lean` 中 `import` 父模块 `PrimeExpSum.lean`（会形成环）。
