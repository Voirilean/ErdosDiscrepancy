import Mathlib
import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Specs.LogAveragedElliott
import ErdosDiscrepancy.Specs.ShortSumsAssembly
import SelbergSieve.Impl.GreenTao.ChenCount.TripleAmbient.Mertens

/-!
# Mertens tail transfer of non-pretentiousness (`M02D10`)

Proves `ErdosDiscrepancy.Specs.ShortSumsAssembly.MertensTransferStatement`: if `g` is
non-pretentious at scale `(x, A)` and `2 ≤ Y ≤ 2x` satisfies `log Y ≥ 1` and
`log x ≤ exp(A/10) log Y`, then `pretentiousDist g χ t Y ≥ (4/5) A - C` uniformly for
`q ≤ W ≤ A` and `|t| ≤ Y`, yielding `MajorArcNonPretentious Y W g` whenever
`3 log W ≤ (4/5) A - C`.
-/

noncomputable section

open scoped BigOperators Classical
open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Specs.LogAveragedElliott
open ErdosDiscrepancy.Specs.ShortSumsAssembly
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MajorArc

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsMertens

private lemma norm_pretentious_term_le_one {g : ℕ → ℂ} (hg : ∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ 1)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) {p : ℕ} (hp : p.Prime) :
    ‖g p * starRingEnd ℂ (χ (p : ZMod q)) * (p : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ≤ 1 := by
  have hpPos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hpNe : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpow : ‖(p : ℂ) ^ (-(t : ℂ) * Complex.I)‖ = 1 := by
    rw [Complex.cpow_def_of_ne_zero hpNe, ← Complex.ofReal_natCast,
      ← Complex.ofReal_log hpPos.le, Complex.norm_eq_abs, Complex.abs_exp]
    have hre0 : ∀ r : ℝ, ((r : ℂ) * (-(t : ℂ) * Complex.I)).re = 0 := fun r => by
      simp [Complex.mul_re]
    rw [hre0, Real.exp_zero]
  rw [norm_mul, norm_mul, RCLike.norm_conj, hpow, mul_one]
  have hgp : ‖g p‖ ≤ 1 := hg p hp.one_le
  have hχ : ‖χ (p : ZMod q)‖ ≤ 1 := dirichletChar_norm_le_one χ _
  have hχ0 : 0 ≤ ‖χ (p : ZMod q)‖ := norm_nonneg _
  nlinarith

private lemma pretentious_summand_bounds {g : ℕ → ℂ} (hg : ∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ 1)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) {p : ℕ} (hp : p.Prime) :
    0 ≤ (1 - (g p * starRingEnd ℂ (χ (p : ZMod q)) * (p : ℂ) ^ (-(t : ℂ) * Complex.I)).re) /
          (p : ℝ) ∧
    (1 - (g p * starRingEnd ℂ (χ (p : ZMod q)) * (p : ℂ) ^ (-(t : ℂ) * Complex.I)).re) /
          (p : ℝ) ≤ 2 * ((1 : ℝ) / (p : ℝ)) := by
  have hpPos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hnorm := norm_pretentious_term_le_one hg χ t hp
  have habs : |(g p * starRingEnd ℂ (χ (p : ZMod q)) * (p : ℂ) ^ (-(t : ℂ) * Complex.I)).re| ≤ 1 := by
    refine (Complex.abs_re_le_abs _).trans ?_
    simpa [Complex.norm_eq_abs] using hnorm
  obtain ⟨hlo, hhi⟩ := abs_le.mp habs
  constructor
  · exact div_nonneg (by linarith) hpPos.le
  · rw [show 2 * ((1 : ℝ) / (p : ℝ)) = 2 / (p : ℝ) by ring]
    exact div_le_div_of_nonneg_right (by linarith) hpPos.le

private lemma pretentiousDist_mono {g : ℕ → ℂ} (hg : ∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ 1)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t X Y : ℝ) (hXY : X ≤ Y) :
    pretentiousDist g χ t X ≤ pretentiousDist g χ t Y := by
  unfold pretentiousDist
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p hp _ =>
    (pretentious_summand_bounds hg χ t (Finset.mem_filter.mp hp).2).1)
  intro p hp
  rw [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
  exact ⟨⟨hp.1.1, hp.1.2.trans (Nat.floor_mono hXY)⟩, hp.2⟩

private lemma pretentiousDist_sub_le_two_mul_prime_recip {g : ℕ → ℂ}
    (hg : ∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ 1) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (t Y x : ℝ) (hY2 : 2 ≤ Y) (hYx : Y ≤ x) :
    pretentiousDist g χ t x - pretentiousDist g χ t Y ≤
      2 * ∑ p ∈ (Finset.Ioc ⌊Y⌋₊ ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
  have hYfl : 2 ≤ ⌊Y⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hfl : ⌊Y⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono hYx
  have hdisj : Disjoint ((Finset.Icc 2 ⌊Y⌋₊).filter Nat.Prime)
      ((Finset.Ioc ⌊Y⌋₊ ⌊x⌋₊).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2
    have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1
    omega
  have hunion : (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime =
      (Finset.Icc 2 ⌊Y⌋₊).filter Nat.Prime ∪ (Finset.Ioc ⌊Y⌋₊ ⌊x⌋₊).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h2p, hpx⟩, hp⟩
      by_cases hle : p ≤ ⌊Y⌋₊
      · exact Or.inl ⟨⟨h2p, hle⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, hpx⟩, hp⟩
    · rintro (⟨⟨h2p, hpY⟩, hp⟩ | ⟨⟨hYp, hpx⟩, hp⟩)
      · exact ⟨⟨h2p, hpY.trans hfl⟩, hp⟩
      · exact ⟨⟨by omega, hpx⟩, hp⟩
  have hsplit : pretentiousDist g χ t x = pretentiousDist g χ t Y +
      ∑ p ∈ (Finset.Ioc ⌊Y⌋₊ ⌊x⌋₊).filter Nat.Prime,
        (1 - (g p * starRingEnd ℂ (χ (p : ZMod q)) * (p : ℂ) ^ (-(t : ℂ) * Complex.I)).re) /
          (p : ℝ) := by
    unfold pretentiousDist
    rw [hunion, Finset.sum_union hdisj]
  rw [hsplit, add_sub_cancel_left, Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  exact (pretentious_summand_bounds hg χ t (Finset.mem_filter.mp hp).2).2

/-- Mertens tail transfer of non-pretentiousness from scale `x` to a dyadic block scale `Y`. -/
theorem mertens_transfer : MertensTransferStatement := by
  obtain ⟨C_M, hCM_pos, hMert⟩ := Selberg.mertens_prime_reciprocal_interval
  refine ⟨2 * C_M, by positivity, ?_⟩
  intro x Y A W g hA2 hx2 hY2 hY2x hlogY hlogx hWA hWpos h3logW hg hnp
  intro q _ hqW χ t htY
  have hqA : (q : ℝ) ≤ A := hqW.trans hWA
  have htAx : |t| ≤ A * x := by nlinarith
  have hAx : A ≤ pretentiousDist g χ t x := hnp q hqA χ t htAx
  have hdist : 3 * Real.log W ≤ pretentiousDist g χ t Y := by
    by_cases hxY : x ≤ Y
    · have hmono := pretentiousDist_mono hg χ t x Y hxY
      linarith
    · push_neg at hxY
      have hdiff := pretentiousDist_sub_le_two_mul_prime_recip hg χ t Y x hY2 hxY.le
      have hmert := (abs_le.mp (hMert Y x hY2 hxY.le)).2
      have hlogY_pos : 0 < Real.log Y := by linarith
      have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
      have hratio_pos : 0 < Real.log x / Real.log Y := div_pos hlogx_pos hlogY_pos
      have hratio_le : Real.log x / Real.log Y ≤ Real.exp (A / 10) :=
        (div_le_iff₀ hlogY_pos).mpr hlogx
      have hlog_ratio : Real.log (Real.log x / Real.log Y) ≤ A / 10 := by
        calc
          Real.log (Real.log x / Real.log Y) ≤ Real.log (Real.exp (A / 10)) :=
            Real.log_le_log hratio_pos hratio_le
          _ = A / 10 := Real.log_exp (A / 10)
      have hCM_div : C_M / Real.log Y ≤ C_M := div_le_self hCM_pos.le hlogY
      have hsum_le : ∑ p ∈ (Finset.Ioc ⌊Y⌋₊ ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
          A / 10 + C_M := by linarith
      linarith
  calc
    W = Real.exp (Real.log W) := (Real.exp_log hWpos).symm
    _ ≤ Real.exp (pretentiousDist g χ t Y / 3) := Real.exp_le_exp.mpr (by linarith)

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsMertens
