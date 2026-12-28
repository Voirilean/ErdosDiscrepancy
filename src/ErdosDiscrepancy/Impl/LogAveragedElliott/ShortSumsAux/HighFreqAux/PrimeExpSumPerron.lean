import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFree
import ErdosDiscrepancy.Impl.BorweinChoiCoons.PrimeSums.VKDirichlet.ZeroFreeRegion
import ErdosDiscrepancy.Impl.BorweinChoiCoons.PrimeSums.PerronTwist.TwistedPerron
import ErdosDiscrepancy.Impl.BorweinChoiCoons.PrimeSums.PerronTwist.AbelPrimeSum
import SelbergSieve.Impl.GreenTao.ChenCount.SiftedLower.BFI.BombieriVinogradov.SiegelWalfisz.BorelCaratheodory.LogDisc
import SelbergSieve.Impl.GreenTao.ChenCount.SiftedLower.BFI.BombieriVinogradov.SiegelWalfisz.BorelCaratheodory.DerivBound
import SelbergSieve.Impl.GreenTao.ChenCount.SiftedLower.BFI.BombieriVinogradov.SiegelWalfisz.ContourShift.Main
import SelbergSieve.Impl.GreenTao.ChenCount.TripleAmbient.Mertens
import Mathlib

set_option maxHeartbeats 1600000

noncomputable section

open scoped BigOperators Classical
open Complex Filter Topology

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-- MRT (A.5), large-shift prime exponential sum bound (aux verbatim copy of `PrimeExpSumStatement`). -/
def PrimeExpSumAuxStatement : Prop :=
  ∀ θ A η : ℝ, (2 / 3 : ℝ) < θ → θ < 1 → 0 < A → 0 < η →
    ∃ X₀ : ℝ, 1 < X₀ ∧
      ∀ X τ : ℝ, X₀ ≤ X →
        (Real.log X) ^ (20 : ℝ) ≤ |τ| → |τ| ≤ A * X →
        ‖∑ p ∈ (Finset.Ioc ⌊Real.exp ((Real.log X) ^ θ)⌋₊ ⌊X⌋₊).filter Nat.Prime,
            (p : ℂ) ^ (-(1 : ℂ) + (τ : ℂ) * Complex.I)‖
          ≤ η * ∑ p ∈ (Finset.Icc 2 ⌊X⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)

/-- Twisted Perron / contour-shift conversion: VK input implies the prime exponential sum bound. -/
def PrimeExpSumPerronStatement : Prop :=
  VKZeroFreeStatement → PrimeExpSumAuxStatement

/-! ## Part 1: Explicit `k = 2` logarithmic-derivative bound for `L(·, 1) = ζ` on the VK region -/

private def vkDeltaP (t : ℝ) : ℝ :=
  (Real.log t) ^ ((2 : ℝ) / 3) * (Real.log (Real.log t)) ^ ((1 : ℝ) / 3)

private lemma two_le_logP {t : ℝ} (ht : 10 ≤ t) : 2 ≤ Real.log t := by
  have he : Real.exp 2 ≤ 10 := by
    have h := Real.exp_one_lt_d9
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [h2]
    nlinarith [Real.exp_pos 1]
  exact (Real.le_log_iff_exp_le (by linarith)).mpr (le_trans he ht)

private lemma half_le_loglogP {t : ℝ} (ht : 10 ≤ t) : 1 / 2 ≤ Real.log (Real.log t) := by
  have h2 := Real.log_two_gt_d9
  have h3 : Real.log 2 ≤ Real.log (Real.log t) := Real.log_le_log (by norm_num) (two_le_logP ht)
  linarith

private lemma one_le_vkDeltaP {t : ℝ} (ht : 10 ≤ t) : 1 ≤ vkDeltaP t := by
  have hL2 := two_le_logP ht
  have hLL := half_le_loglogP ht
  unfold vkDeltaP
  have e : (Real.log t) ^ ((2 : ℝ) / 3) = ((Real.log t) ^ 2) ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_natCast (Real.log t) 2, ← Real.rpow_mul (by linarith)]
    norm_num
  rw [e, ← Real.mul_rpow (by positivity) (by linarith)]
  refine Real.one_le_rpow ?_ (by norm_num)
  have h5 : (4 : ℝ) * (1 / 2) ≤ (Real.log t) ^ 2 * Real.log (Real.log t) := by
    refine mul_le_mul ?_ hLL (by norm_num) (sq_nonneg _)
    nlinarith
  linarith

private lemma vkDeltaP_mono {t u : ℝ} (ht : 10 ≤ t) (htu : t ≤ u) : vkDeltaP t ≤ vkDeltaP u := by
  have hL2 := two_le_logP ht
  have hLL := half_le_loglogP ht
  have h1 : Real.log t ≤ Real.log u := Real.log_le_log (by linarith) htu
  have h2 : Real.log (Real.log t) ≤ Real.log (Real.log u) := Real.log_le_log (by linarith) h1
  exact mul_le_mul (Real.rpow_le_rpow (by linarith) h1 (by norm_num))
    (Real.rpow_le_rpow (by linarith) h2 (by norm_num)) (Real.rpow_nonneg (by linarith) _)
    (Real.rpow_nonneg (by linarith) _)

private lemma norm_logDeriv_le_of_ballP :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : ℂ → ℂ) (s₀ : ℂ) (R M : ℝ), 0 < R → 0 < M →
        DifferentiableOn ℂ f (Metric.ball s₀ R) →
        (∀ z ∈ Metric.ball s₀ R, f z ≠ 0) →
        (∀ z ∈ Metric.ball s₀ R, ‖f z‖ ≤ Real.exp M * ‖f s₀‖) →
        ∀ s ∈ Metric.closedBall s₀ (R / 4), ‖deriv f s / f s‖ ≤ C * M / R := by
  obtain ⟨C, hC, hBC⟩ := Selberg.borel_caratheodory_deriv
  refine ⟨C, hC, ?_⟩
  intro f s₀ R M hR hM hf hne hbd s hs
  have hs₀ : s₀ ∈ Metric.ball s₀ R := Metric.mem_ball_self hR
  have hf0 : f s₀ ≠ 0 := hne s₀ hs₀
  have hn0 : 0 < ‖f s₀‖ := norm_pos_iff.mpr hf0
  have hg0d : DifferentiableOn ℂ (fun z => f z / f s₀) (Metric.ball s₀ R) := hf.div_const _
  have hg0ne : ∀ z ∈ Metric.ball s₀ R, f z / f s₀ ≠ 0 := fun z hz =>
    div_ne_zero (hne z hz) hf0
  obtain ⟨h, hhd, hexp, hderiv⟩ :=
    Selberg.exists_log_disc (fun z => f z / f s₀) s₀ R hR hg0d hg0ne
  have hs_ball : s ∈ Metric.ball s₀ R := by
    rw [Metric.mem_ball]
    rw [Metric.mem_closedBall] at hs
    linarith
  have hre : ∀ z ∈ Metric.ball s₀ R, (h z).re ≤ M := by
    intro z hz
    have h1 : Real.exp (h z).re = ‖f z / f s₀‖ := by
      rw [← Complex.abs_exp, ← Complex.norm_eq_abs, hexp z hz]
    have h2 : ‖f z / f s₀‖ ≤ Real.exp M := by
      rw [norm_div, div_le_iff₀ hn0]
      exact hbd z hz
    exact Real.exp_le_exp.mp (h1 ▸ h2)
  have hre0 : (h s₀).re = 0 := by
    have h1 : Real.exp (h s₀).re = 1 := by
      rw [← Complex.abs_exp, hexp s₀ hs₀]
      simp [hf0]
    exact Real.exp_eq_one_iff _ |>.mp h1
  have key := hBC (fun z => h z - h s₀) s₀ R M hR hM (hhd.sub_const _) (by simp)
    (fun z hz => by
      have := hre z hz
      simp only [Complex.sub_re, hre0, sub_zero]
      exact this) s hs
  have hder_g : deriv (fun z => h z - h s₀) s = deriv h s := deriv_sub_const _
  rw [hder_g, hderiv s hs_ball] at key
  have hfs : f s ≠ 0 := hne s hs_ball
  have hq : deriv (fun z => f z / f s₀) s / (f s / f s₀) = deriv f s / f s := by
    rw [deriv_div_const]
    field_simp
  rw [hq] at key
  exact key

private lemma norm_logDeriv_right_modOne :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 2 ≤ s.re →
      ‖deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) s /
        DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) s‖ ≤ C := by
  obtain ⟨Λc, hΛc⟩ : ∃ f : ℕ → ℂ, f = fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) :=
    ⟨_, rfl⟩
  have hsum : LSeriesSummable Λc 2 := by
    rw [hΛc]
    exact ArithmeticFunction.LSeriesSummable_vonMangoldt (s := 2) (by norm_num)
  refine ⟨∑' n, ‖LSeries.term Λc 2 n‖, tsum_nonneg fun _ => norm_nonneg _, fun s hs => ?_⟩
  have h := Selberg.dirichlet_LFunction_log_deriv_eq_LSeries (1 : DirichletCharacter ℂ 1)
    (s := s) (by linarith)
  have e : deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) s /
      DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) s =
      -LSeries (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ) *
        (1 : DirichletCharacter ℂ 1) (n : ZMod 1)) s := by
    rw [← h, neg_div, neg_neg]
  rw [e, norm_neg]
  have hb : ∀ n : ℕ,
      ‖LSeries.term (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ) *
        (1 : DirichletCharacter ℂ 1) (n : ZMod 1)) s n‖ ≤
        ‖LSeries.term Λc 2 n‖ := by
    intro n
    refine le_trans (LSeries.norm_term_le (g := Λc) s ?_)
      (LSeries.norm_term_le_of_re_le_re Λc (s := 2) (s' := s) (by simpa using hs) n)
    rw [hΛc]
    simp only [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (DirichletCharacter.norm_le_one (1 : DirichletCharacter ℂ 1) _)
  have hsn : Summable (fun n : ℕ =>
      ‖LSeries.term (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ) *
        (1 : DirichletCharacter ℂ 1) (n : ZMod 1)) s n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hsum.norm
  exact le_trans (norm_tsum_le_tsum_norm hsn) (tsum_le_tsum hb hsn hsum.norm)

/-- Explicit `k = 2` VK zero-free region + logarithmic-derivative bound for `L(·, 1) = ζ`. -/
private lemma vk_zeta_log_deriv_sq :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ s : ℂ, 10 ≤ |s.im| →
        1 - c / ((Real.log |s.im|) ^ ((2 : ℝ) / 3) *
            (Real.log (Real.log |s.im|)) ^ ((1 : ℝ) / 3)) ≤ s.re →
        s.re ≤ 3 →
          DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) s ≠ 0 ∧
            ‖deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) s /
              DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) s‖ ≤
              C * (Real.log (|s.im| + 2)) ^ 2 := by
  let ψ : DirichletCharacter ℂ 1 := 1
  obtain ⟨⟨A, B, hA, hB, hgrow⟩, ⟨A', hA', K, hstrip⟩⟩ :=
    ErdosDiscrepancy.Impl.BorweinChoiCoons.PrimeSums.vk_dirichlet_growth 1
  obtain ⟨cD, hcD, hzf⟩ :=
    ErdosDiscrepancy.Impl.BorweinChoiCoons.PrimeSums.vk_dirichlet_zero_free_region 1
  obtain ⟨Cbc, hCbc, hbc⟩ := norm_logDeriv_le_of_ballP
  obtain ⟨C2, hC2, hright⟩ := norm_logDeriv_right_modOne
  obtain ⟨T1, hT1⟩ : ∃ T1 : ℝ, T1 = Real.exp 3 := ⟨_, rfl⟩
  have hT111 : 11 ≤ T1 := by
    have h := Real.exp_one_gt_d9
    have h2 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add, ← Real.exp_add]; norm_num
    have h3 : (2.7 : ℝ) * 2.7 * 2.7 ≤ Real.exp 1 * Real.exp 1 * Real.exp 1 := by
      have h4 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith
      exact mul_le_mul (mul_le_mul h4 h4 (by norm_num) (Real.exp_pos 1).le) h4 (by norm_num)
        (mul_pos (Real.exp_pos 1) (Real.exp_pos 1)).le
    rw [hT1, h2]
    linarith
  have hΔT1 : 1 ≤ vkDeltaP T1 := one_le_vkDeltaP (by linarith)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = min (min (cD / 14) (cD / vkDeltaP T1)) (1 / 16) := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hc]
    exact lt_min (lt_min (by positivity) (div_pos hcD (by linarith))) (by norm_num)
  have hc16 : c ≤ 1 / 16 := hc ▸ min_le_right _ _
  have hc14 : c ≤ cD / 14 := hc ▸ le_trans (min_le_left _ _) (min_le_left _ _)
  have hcT : c ≤ cD / vkDeltaP T1 := hc ▸ le_trans (min_le_left _ _) (min_le_right _ _)
  obtain ⟨C1, hC1⟩ : ∃ C1 : ℝ, C1 = 2 * A * Real.exp (2 * B) + A' * 2 ^ K + 1 := ⟨_, rfl⟩
  have hC11 : 1 ≤ C1 := by
    have h1 : (0 : ℝ) ≤ A' * 2 ^ K := by positivity
    have h2 : (0 : ℝ) ≤ 2 * A * Real.exp (2 * B) := by positivity
    rw [hC1]
    linarith
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℝ, K0 = Real.log (2 * C1 / c) + ((K : ℝ) + 1) + 1 := ⟨_, rfl⟩
  have hCc : 1 ≤ 2 * C1 / c := by
    rw [one_le_div hc0]
    linarith
  have hK01 : 1 ≤ K0 := by
    have h := Real.log_nonneg hCc
    have h2 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg _
    rw [hK0]
    linarith
  -- bounded heights: compactness
  obtain ⟨C3, hC3, hcpt⟩ : ∃ C3 : ℝ, 0 ≤ C3 ∧ ∀ s : ℂ,
      10 ≤ |s.im| → |s.im| ≤ T1 → 1 - c ≤ s.re → s.re ≤ 2 →
        ‖deriv (DirichletCharacter.LFunction ψ) s / DirichletCharacter.LFunction ψ s‖ ≤ C3 := by
    obtain ⟨S, hS⟩ : ∃ S : Set ℂ,
        S = {s : ℂ | 10 ≤ |s.im| ∧ |s.im| ≤ T1 ∧ 1 - c ≤ s.re ∧ s.re ≤ 2} := ⟨_, rfl⟩
    have hScl : IsClosed S := by
      rw [hS]
      have h1 : Continuous fun s : ℂ => |s.im| := Complex.continuous_im.abs
      exact (isClosed_le continuous_const h1).inter ((isClosed_le h1 continuous_const).inter
        ((isClosed_le continuous_const Complex.continuous_re).inter
          (isClosed_le Complex.continuous_re continuous_const)))
    have hSb : Bornology.IsBounded S := by
      refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := T1 + 3)).subset ?_
      intro s hs
      rw [hS] at hs
      obtain ⟨_, h2, h3, h4⟩ := hs
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_eq_abs]
      refine le_trans (Complex.abs_le_abs_re_add_abs_im s) ?_
      have h5 : |s.re| ≤ 2 := abs_le.mpr ⟨by linarith, h4⟩
      linarith
    have hScpt : IsCompact S := Metric.isCompact_of_isClosed_isBounded hScl hSb
    have hne1 : ∀ s ∈ S, s ≠ 1 := by
      intro s hs h
      rw [hS] at hs
      have h1 := hs.1
      rw [h, Complex.one_im, abs_zero] at h1
      linarith
    have hU : IsOpen {z : ℂ | z ≠ 1} := isOpen_ne
    have han : AnalyticOnNhd ℂ (DirichletCharacter.LFunction ψ) {z : ℂ | z ≠ 1} :=
      (Complex.analyticOnNhd_iff_differentiableOn hU).mpr fun z hz =>
        (DirichletCharacter.differentiableAt_LFunction ψ z (Or.inl hz)).differentiableWithinAt
    have hsub : S ⊆ {z : ℂ | z ≠ 1} := fun s hs => hne1 s hs
    obtain ⟨Cf, hCf⟩ := hScpt.exists_bound_of_continuousOn
      ((han.deriv.continuousOn.mono hsub).div (han.continuousOn.mono hsub) (by
        intro s hs
        rw [hS] at hs
        obtain ⟨h1, h2, h3, h4⟩ := hs
        refine hzf ψ s h1 ?_ (by linarith)
        have hm : vkDeltaP |s.im| ≤ vkDeltaP T1 := vkDeltaP_mono h1 h2
        have hp : 1 ≤ vkDeltaP |s.im| := one_le_vkDeltaP h1
        have h6 : c ≤ cD / vkDeltaP |s.im| :=
          le_trans hcT (div_le_div_of_nonneg_left hcD.le (by linarith) hm)
        change 1 - cD / vkDeltaP |s.im| ≤ s.re
        linarith))
    refine ⟨max Cf 0, le_max_right _ _, fun s h1 h2 h3 h4 => ?_⟩
    exact le_trans (hCf s (hS ▸ ⟨h1, h2, h3, h4⟩)) (le_max_left _ _)
  obtain ⟨C4, hC4⟩ : ∃ C4 : ℝ, C4 = Cbc * K0 / (8 * c) := ⟨_, rfl⟩
  have hC40 : 0 ≤ C4 := by rw [hC4]; positivity
  refine ⟨c, C2 + C3 + C4 + 1, hc0, by positivity, fun s ht hre hre3 => ?_⟩
  have hne_s : DirichletCharacter.LFunction ψ s ≠ 0 := by
    refine hzf ψ s ht ?_ hre3
    have hΔ1 : 1 ≤ vkDeltaP |s.im| := one_le_vkDeltaP ht
    have hdiv : c / vkDeltaP |s.im| ≤ cD / vkDeltaP |s.im| :=
      div_le_div_of_nonneg_right (by linarith) (by linarith)
    change 1 - cD / vkDeltaP |s.im| ≤ s.re
    change 1 - c / vkDeltaP |s.im| ≤ s.re at hre
    linarith
  refine ⟨hne_s, ?_⟩
  have hlog2 : 1 ≤ Real.log (|s.im| + 2) := by
    have h := two_le_logP (t := |s.im| + 2) (by linarith)
    linarith
  have hsq : 1 ≤ (Real.log (|s.im| + 2)) ^ 2 := one_le_pow₀ hlog2
  have hsq0 : 0 ≤ (Real.log (|s.im| + 2)) ^ 2 := by positivity
  have hconst : ∀ D : ℝ, 0 ≤ D → D ≤ C2 + C3 + C4 + 1 →
      D ≤ (C2 + C3 + C4 + 1) * (Real.log (|s.im| + 2)) ^ 2 := fun D _ hD =>
    le_trans hD (le_mul_of_one_le_right (by positivity) hsq)
  by_cases h2 : 2 ≤ s.re
  · exact le_trans (hright s h2) (hconst C2 hC2 (by linarith))
  push_neg at h2
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = |s.im| := ⟨_, rfl⟩
  have ht' : 10 ≤ T := hT ▸ ht
  have hΔ1 : 1 ≤ vkDeltaP T := one_le_vkDeltaP ht'
  have hΔ0 : 0 < vkDeltaP T := by linarith
  have hre' : 1 - c / vkDeltaP T ≤ s.re := by rw [hT]; exact hre
  have hcΔ : c / vkDeltaP T ≤ c := div_le_self hc0.le hΔ1
  by_cases hTs : T ≤ T1
  · exact le_trans (hcpt s ht (hT ▸ hTs) (by linarith) h2.le) (hconst C3 hC3 (by linarith))
  push_neg at hTs
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log T := ⟨_, rfl⟩
  obtain ⟨LL, hLL⟩ : ∃ LL : ℝ, LL = Real.log L := ⟨_, rfl⟩
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : ℝ, Δ = vkDeltaP T := ⟨_, rfl⟩
  have hΔeq : Δ = L ^ ((2 : ℝ) / 3) * LL ^ ((1 : ℝ) / 3) := by
    rw [hΔ, hLL, hL]; rfl
  have hT0 : 0 < T := by linarith
  have hL3 : 3 ≤ L := by
    rw [hL]
    exact (Real.le_log_iff_exp_le hT0).mpr (by rw [← hT1]; exact hTs.le)
  have hL0 : 0 < L := by linarith
  have hLL1 : 1 ≤ LL := by
    rw [hLL]
    refine (Real.le_log_iff_exp_le hL0).mpr ?_
    have h := Real.exp_one_lt_d9
    linarith
  have hLL0 : 0 < LL := by linarith
  have hLLL : LL ≤ L := by
    have h := Real.log_le_sub_one_of_pos hL0
    rw [hLL]
    linarith
  have hΔ1' : 1 ≤ Δ := hΔ ▸ hΔ1
  have hΔ0' : 0 < Δ := by linarith
  have hΔL : Δ ≤ L := by
    rw [hΔeq]
    calc L ^ ((2 : ℝ) / 3) * LL ^ ((1 : ℝ) / 3) ≤ L ^ ((2 : ℝ) / 3) * L ^ ((1 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hLL0.le hLLL (by norm_num))
            (Real.rpow_nonneg hL0.le _)
      _ = L := by rw [← Real.rpow_add hL0]; norm_num
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = c / Δ := ⟨_, rfl⟩
  have hδ0 : 0 < δ := hδ ▸ div_pos hc0 hΔ0'
  have hδc : δ ≤ c := hδ ▸ div_le_self hc0.le hΔ1'
  have hδ16 : δ ≤ 1 / 16 := le_trans hδc hc16
  have hsre : 1 - δ ≤ s.re := by rw [hδ, hΔ]; exact hre'
  obtain ⟨σ0, hσ0⟩ : ∃ σ0 : ℝ, σ0 = max s.re (1 + δ) := ⟨_, rfl⟩
  have hσ0l : 1 + δ ≤ σ0 := hσ0 ▸ le_max_right _ _
  have hσ0s : s.re ≤ σ0 := hσ0 ▸ le_max_left _ _
  have hσ02 : σ0 ≤ 2 := hσ0 ▸ max_le h2.le (by linarith)
  have hσ0d : σ0 - s.re ≤ 2 * δ := by
    have h : σ0 ≤ s.re + 2 * δ := by
      rw [hσ0]
      exact max_le (by linarith) (by linarith)
    linarith
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℂ, s₀ = (σ0 : ℂ) + (s.im : ℂ) * I := ⟨_, rfl⟩
  have hs₀re : s₀.re = σ0 := by simp [hs₀]
  have hs₀im : s₀.im = s.im := by simp [hs₀]
  have hgeo : ∀ z ∈ Metric.ball s₀ (8 * δ),
      1 - 7 * δ ≤ z.re ∧ z.re ≤ 3 ∧ T - 1 / 2 ≤ |z.im| ∧ |z.im| ≤ T + 1 / 2 := by
    intro z hz
    have hd : ‖z - s₀‖ < 8 * δ := by rwa [Metric.mem_ball, dist_eq_norm] at hz
    have h1 := Complex.abs_re_le_abs (z - s₀)
    have h3 := Complex.abs_im_le_abs (z - s₀)
    rw [← Complex.norm_eq_abs, Complex.sub_re, hs₀re] at h1
    rw [← Complex.norm_eq_abs, Complex.sub_im, hs₀im] at h3
    have h4 := abs_le.mp (le_trans h1 hd.le)
    have h5 : |z.im - s.im| ≤ 1 / 2 := by linarith
    have ha1 := abs_sub_abs_le_abs_sub s.im z.im
    have ha2 := abs_sub_abs_le_abs_sub z.im s.im
    rw [_root_.abs_sub_comm] at ha1
    refine ⟨by linarith [h4.1], by linarith [h4.2], by linarith, by linarith⟩
  have hdiff : DifferentiableOn ℂ (DirichletCharacter.LFunction ψ) (Metric.ball s₀ (8 * δ)) := by
    intro z hz
    have hz1 : z ≠ 1 := by
      intro h
      have h3 := (hgeo z hz).2.2.1
      rw [h, Complex.one_im, abs_zero] at h3
      linarith
    exact (DirichletCharacter.differentiableAt_LFunction ψ z (Or.inl hz1)).differentiableWithinAt
  have hne : ∀ z ∈ Metric.ball s₀ (8 * δ), DirichletCharacter.LFunction ψ z ≠ 0 := by
    intro z hz
    obtain ⟨h1, h3, h4, h5⟩ := hgeo z hz
    by_cases hz1 : 1 < z.re
    · exact Selberg.ZeroFreeRegion.LFunction_ne_zero_of_one_lt_re ψ hz1
    have hz10 : 10 ≤ |z.im| := by linarith
    refine hzf ψ z hz10 ?_ h3
    change 1 - cD / vkDeltaP |z.im| ≤ z.re
    have hΔz : vkDeltaP |z.im| ≤ 2 * Δ := by
      have hlz : Real.log |z.im| ≤ 2 * L := by
        have h6 : Real.log |z.im| ≤ Real.log (2 * T) :=
          Real.log_le_log (by linarith) (by linarith)
        rw [Real.log_mul (by norm_num) hT0.ne', ← hL] at h6
        have h7 := Real.log_two_lt_d9
        linarith
      have hlz2 := two_le_logP hz10
      have hllz : Real.log (Real.log |z.im|) ≤ 2 * LL := by
        have h6 : Real.log (Real.log |z.im|) ≤ Real.log (2 * L) :=
          Real.log_le_log (by linarith) hlz
        rw [Real.log_mul (by norm_num) hL0.ne', ← hLL] at h6
        have h7 := Real.log_two_lt_d9
        linarith
      have hllz0 := half_le_loglogP hz10
      calc vkDeltaP |z.im| ≤ (2 * L) ^ ((2 : ℝ) / 3) * (2 * LL) ^ ((1 : ℝ) / 3) :=
            mul_le_mul (Real.rpow_le_rpow (by linarith) hlz (by norm_num))
              (Real.rpow_le_rpow (by linarith) hllz (by norm_num))
              (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)
        _ = 2 * Δ := by
            rw [Real.mul_rpow (by norm_num) hL0.le, Real.mul_rpow (by norm_num) hLL0.le, hΔeq]
            have e : (2 : ℝ) ^ ((2 : ℝ) / 3) * 2 ^ ((1 : ℝ) / 3) = 2 := by
              rw [← Real.rpow_add (by norm_num)]
              norm_num
            linear_combination (L ^ ((2 : ℝ) / 3) * LL ^ ((1 : ℝ) / 3)) * e
    have hΔz1 : 1 ≤ vkDeltaP |z.im| := one_le_vkDeltaP hz10
    have h7 : 7 * δ ≤ cD / vkDeltaP |z.im| := by
      refine le_trans ?_ (div_le_div_of_nonneg_left hcD.le (by linarith) hΔz)
      have h8 : 7 * δ = (14 * c) / (2 * Δ) := by
        rw [hδ]
        field_simp
        ring
      rw [h8]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hup : ∀ z ∈ Metric.ball s₀ (8 * δ),
      ‖DirichletCharacter.LFunction ψ z‖ ≤ C1 * L ^ (K + 1) := by
    intro z hz
    obtain ⟨h1, h3, h4, h5⟩ := hgeo z hz
    have hz3 : 3 ≤ |z.im| := by linarith
    have hTsq : |z.im| + 2 ≤ T ^ 2 := by
      have h6 : 10 * T ≤ T * T := mul_le_mul_of_nonneg_right ht' hT0.le
      rw [sq]
      linarith
    have hlog : Real.log (|z.im| + 2) ≤ 2 * L := by
      calc Real.log (|z.im| + 2) ≤ Real.log (T ^ 2) := Real.log_le_log (by positivity) hTsq
        _ = 2 * L := by rw [Real.log_pow, hL]; norm_num
    have hpow0 : 0 ≤ L ^ (K + 1) := by positivity
    have hL1 : 1 ≤ L := by linarith
    by_cases hz1 : z.re ≤ 1
    · have h := hgrow ψ z (by linarith) hz1 hz3
      have hlogz : Real.log |z.im| ≤ 2 * L :=
        le_trans (Real.log_le_log (by linarith) (by linarith)) hlog
      have hlogz0 : 0 ≤ Real.log |z.im| := Real.log_nonneg (by linarith)
      have h23 : 0 < L ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hL0 _
      have h1z : 1 - z.re ≤ (L ^ ((2 : ℝ) / 3))⁻¹ := by
        have h13 : 1 ≤ LL ^ ((1 : ℝ) / 3) := Real.one_le_rpow hLL1 (by norm_num)
        have h6 : δ ≤ c / L ^ ((2 : ℝ) / 3) := by
          rw [hδ]
          refine div_le_div_of_nonneg_left hc0.le h23 ?_
          rw [hΔeq]
          exact le_mul_of_one_le_right h23.le h13
        have h7 : 7 * (c / L ^ ((2 : ℝ) / 3)) ≤ (L ^ ((2 : ℝ) / 3))⁻¹ := by
          rw [← mul_div_assoc, ← one_div]
          exact div_le_div_of_nonneg_right (by linarith) h23.le
        linarith
      have hpow : (1 - z.re) ^ ((3 : ℝ) / 2) ≤ L⁻¹ := by
        calc (1 - z.re) ^ ((3 : ℝ) / 2) ≤ ((L ^ ((2 : ℝ) / 3))⁻¹) ^ ((3 : ℝ) / 2) :=
              Real.rpow_le_rpow (by linarith) h1z (by norm_num)
          _ = L⁻¹ := by
              rw [Real.inv_rpow h23.le, ← Real.rpow_mul hL0.le]
              norm_num [Real.rpow_one]
      have hexp : |z.im| ^ (B * (1 - z.re) ^ ((3 : ℝ) / 2)) ≤ Real.exp (2 * B) := by
        rw [Real.rpow_def_of_pos (by linarith)]
        apply Real.exp_le_exp.mpr
        calc Real.log |z.im| * (B * (1 - z.re) ^ ((3 : ℝ) / 2))
            ≤ (2 * L) * (B * L⁻¹) :=
              mul_le_mul hlogz (mul_le_mul_of_nonneg_left hpow hB.le)
                (mul_nonneg hB.le (Real.rpow_nonneg (by linarith) _)) (by linarith)
          _ = 2 * B := by field_simp; ring
      have hlog23 : (Real.log |z.im|) ^ ((2 : ℝ) / 3) ≤ 2 * L := by
        calc (Real.log |z.im|) ^ ((2 : ℝ) / 3) ≤ (2 * L) ^ ((2 : ℝ) / 3) :=
              Real.rpow_le_rpow hlogz0 hlogz (by norm_num)
          _ ≤ (2 * L) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          _ = 2 * L := Real.rpow_one _
      refine le_trans h ?_
      calc A * |z.im| ^ (B * (1 - z.re) ^ ((3 : ℝ) / 2)) * (Real.log |z.im|) ^ ((2 : ℝ) / 3)
          ≤ A * Real.exp (2 * B) * (2 * L) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hexp hA.le) hlog23
              (Real.rpow_nonneg hlogz0 _) (by positivity)
        _ = 2 * A * Real.exp (2 * B) * L ^ 1 := by ring
        _ ≤ 2 * A * Real.exp (2 * B) * L ^ (K + 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (by omega)) (by positivity)
        _ ≤ C1 * L ^ (K + 1) := by
            apply mul_le_mul_of_nonneg_right _ hpow0
            have : (0 : ℝ) ≤ A' * 2 ^ K := by positivity
            rw [hC1]
            linarith
    · push_neg at hz1
      have h := hstrip ψ z hz1.le h3 hz3
      have hlog0 : 0 ≤ Real.log (|z.im| + 2) := Real.log_nonneg (by linarith [abs_nonneg z.im])
      refine le_trans h ?_
      calc A' * (Real.log (|z.im| + 2)) ^ K ≤ A' * (2 * L) ^ K :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog0 hlog K) hA'.le
        _ = A' * 2 ^ K * L ^ K := by rw [mul_pow]; ring
        _ ≤ A' * 2 ^ K * L ^ (K + 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (by omega)) (by positivity)
        _ ≤ C1 * L ^ (K + 1) := by
            apply mul_le_mul_of_nonneg_right _ hpow0
            have : (0 : ℝ) ≤ 2 * A * Real.exp (2 * B) := by positivity
            rw [hC1]
            linarith
  have hs₀gt : 1 < s₀.re := by rw [hs₀re]; linarith
  have hf0 : DirichletCharacter.LFunction ψ s₀ ≠ 0 :=
    Selberg.ZeroFreeRegion.LFunction_ne_zero_of_one_lt_re ψ hs₀gt
  have hbot : 1 ≤ (2 / δ) * ‖DirichletCharacter.LFunction ψ s₀‖ := by
    have h1 := Selberg.ZeroFreeRegion.norm_inv_LFunction_le ψ hs₀gt
    rw [hs₀re, norm_inv] at h1
    have h3 : 1 + 1 / (σ0 - 1) ≤ 2 / δ := by
      have h4 : 1 / (σ0 - 1) ≤ 1 / δ := one_div_le_one_div_of_le hδ0 (by linarith)
      have h5 : (1 : ℝ) ≤ 1 / δ := by rw [one_le_div hδ0]; linarith
      have h6 : 1 / δ + 1 / δ = 2 / δ := by ring
      linarith
    have hpos : 0 < ‖DirichletCharacter.LFunction ψ s₀‖ := norm_pos_iff.mpr hf0
    have h5 := mul_le_mul_of_nonneg_right (le_trans h1 h3) hpos.le
    rwa [inv_mul_cancel₀ hpos.ne'] at h5
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = C1 * L ^ (K + 1) * (2 / δ) := ⟨_, rfl⟩
  have h2δ : 32 ≤ 2 / δ := by
    rw [le_div_iff₀ hδ0]
    linarith
  have hP1 : 1 < P := by
    have h1 : 1 ≤ C1 * L ^ (K + 1) :=
      one_le_mul_of_one_le_of_one_le hC11 (one_le_pow₀ (by linarith))
    have h3 : 1 * 32 ≤ P := by
      rw [hP]
      exact mul_le_mul h1 h2δ (by norm_num) (by linarith)
    linarith
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = Real.log P := ⟨_, rfl⟩
  have hM0 : 0 < M := hM ▸ Real.log_pos hP1
  have hbd : ∀ z ∈ Metric.ball s₀ (8 * δ), ‖DirichletCharacter.LFunction ψ z‖ ≤
      Real.exp M * ‖DirichletCharacter.LFunction ψ s₀‖ := by
    intro z hz
    rw [hM, Real.exp_log (by linarith), hP]
    have h0 : 0 ≤ C1 * L ^ (K + 1) := le_trans (norm_nonneg _) (hup z hz)
    calc ‖DirichletCharacter.LFunction ψ z‖ ≤ C1 * L ^ (K + 1) := hup z hz
      _ ≤ C1 * L ^ (K + 1) * ((2 / δ) * ‖DirichletCharacter.LFunction ψ s₀‖) :=
          le_mul_of_one_le_right h0 hbot
      _ = C1 * L ^ (K + 1) * (2 / δ) * ‖DirichletCharacter.LFunction ψ s₀‖ := by ring
  have hsmem : s ∈ Metric.closedBall s₀ (8 * δ / 4) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have e : s - s₀ = ((-(σ0 - s.re) : ℝ) : ℂ) := by
      rw [hs₀]
      apply Complex.ext <;> simp
    rw [e, Complex.norm_real, Real.norm_eq_abs, _root_.abs_neg,
      _root_.abs_of_nonneg (by linarith)]
    linarith
  have hmain := hbc (DirichletCharacter.LFunction ψ) s₀ (8 * δ) M (by positivity) hM0 hdiff hne
    hbd s hsmem
  have hMle : M ≤ K0 * LL := by
    have h1 : P ≤ 2 * C1 / c * L ^ (K + 2) := by
      have h3 : 2 / δ ≤ 2 * L / c := by
        have e : 2 / δ = 2 * Δ / c := by rw [hδ, div_div_eq_mul_div]
        rw [e]
        exact div_le_div_of_nonneg_right (by linarith) hc0.le
      rw [hP]
      refine le_trans (mul_le_mul_of_nonneg_left h3 (by positivity)) (le_of_eq ?_)
      rw [pow_succ L (K + 1)]
      ring
    have h4 : M ≤ Real.log (2 * C1 / c) + ((K : ℝ) + 2) * LL := by
      rw [hM]
      refine le_trans (Real.log_le_log (by linarith) h1) (le_of_eq ?_)
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, ← hLL]
      push_cast
      ring
    have h5 : Real.log (2 * C1 / c) ≤ Real.log (2 * C1 / c) * LL :=
      le_mul_of_one_le_right (Real.log_nonneg hCc) hLL1
    have e : K0 * LL = Real.log (2 * C1 / c) * LL + ((K : ℝ) + 2) * LL := by
      rw [hK0]
      ring
    linarith
  have hfinal : Cbc * M / (8 * δ) ≤ C4 * (Real.log (|s.im| + 2)) ^ 2 := by
    have e : Cbc * M / (8 * δ) = Cbc / (8 * c) * (M * Δ) := by
      rw [hδ]
      field_simp
      ring
    have hMΔ : M * Δ ≤ K0 * (Real.log (|s.im| + 2)) ^ 2 := by
      have h1 : M * Δ ≤ (K0 * LL) * Δ := mul_le_mul_of_nonneg_right hMle hΔ0'.le
      have h3 : LL * Δ ≤ L * L := mul_le_mul hLLL hΔL hΔ0'.le hL0.le
      have h4 : L ≤ Real.log (|s.im| + 2) := by
        rw [hL, hT]
        exact Real.log_le_log (by rw [← hT]; exact hT0) (by linarith)
      have h5 : L * L ≤ (Real.log (|s.im| + 2)) ^ 2 := by
        rw [sq]
        exact mul_le_mul h4 h4 hL0.le (le_trans hL0.le h4)
      have h6 : K0 * (LL * Δ) ≤ K0 * (Real.log (|s.im| + 2)) ^ 2 :=
        mul_le_mul_of_nonneg_left (le_trans h3 h5) (by linarith)
      rw [mul_assoc] at h1
      exact le_trans h1 h6
    rw [e, hC4]
    refine le_trans (mul_le_mul_of_nonneg_left hMΔ (by positivity)) (le_of_eq ?_)
    ring
  refine le_trans hmain (le_trans hfinal ?_)
  exact mul_le_mul_of_nonneg_right (by linarith) hsq0

/-! ## Part 2: Asymptotic helpers and Perron contour shift -/

private lemma log_le_rpow_eventuallyP {α : ℝ} (hα : 0 < α) :
    ∀ᶠ u : ℝ in atTop, Real.log u ≤ u ^ α := by
  have hα2 : 0 < α / 2 := half_pos hα
  have hev := (tendsto_rpow_atTop hα2).eventually (eventually_ge_atTop (2 / α))
  filter_upwards [hev, eventually_ge_atTop (1 : ℝ)] with u hu hu1
  have hupos : 0 < u := by linarith
  have h1 : Real.log (u ^ (α / 2)) ≤ u ^ (α / 2) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hupos _)
  rw [Real.log_rpow hupos] at h1
  have h2 : Real.log u ≤ (2 / α) * u ^ (α / 2) := by
    have hmul : (α / 2) * Real.log u ≤ u ^ (α / 2) := by linarith
    have hinv : 0 < 2 / α := div_pos zero_lt_two hα
    have := mul_le_mul_of_nonneg_left hmul hinv.le
    have hcancel : (2 / α) * ((α / 2) * Real.log u) = Real.log u := by field_simp; ring
    rwa [hcancel] at this
  have h3 : (2 / α) * u ^ (α / 2) ≤ u ^ (α / 2) * u ^ (α / 2) :=
    mul_le_mul_of_nonneg_right hu (Real.rpow_nonneg hupos.le _)
  have h4 : u ^ (α / 2) * u ^ (α / 2) = u ^ α := by
    rw [← Real.rpow_add hupos]; congr 1; ring
  linarith

private lemma pow_le_exp_rpow_eventuallyP (A : ℝ) (m : ℕ) {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) :
    ∀ᶠ L : ℝ in atTop, A * L ^ m ≤ Real.exp (a * L ^ β) := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((m : ℝ) / β)
  have hNβ : (m : ℝ) < (N : ℝ) * β := (div_lt_iff₀ hβ).1 hN
  have hdiff : 0 < (N : ℝ) * β - (m : ℝ) := sub_pos.2 hNβ
  have hfac_pos : (0 : ℝ) < (N.factorial : ℝ) := by positivity
  have haN_pos : (0 : ℝ) < a ^ N := pow_pos ha N
  have htend : Tendsto (fun L : ℝ => L ^ ((N : ℝ) * β - (m : ℝ))) atTop atTop :=
    tendsto_rpow_atTop hdiff
  have hev := htend.eventually (eventually_ge_atTop (max A 0 * (N.factorial : ℝ) / a ^ N))
  filter_upwards [hev, eventually_ge_atTop (1 : ℝ)] with L hL hL1
  have hLpos : 0 < L := by linarith
  have hu_nn : 0 ≤ a * L ^ β := mul_nonneg ha.le (Real.rpow_nonneg hLpos.le β)
  have hexp : (a * L ^ β) ^ N / (N.factorial : ℝ) ≤ Real.exp (a * L ^ β) :=
    Real.pow_div_factorial_le_exp (a * L ^ β) hu_nn N
  have hpow : (a * L ^ β) ^ N = a ^ N * L ^ ((N : ℝ) * β) := by
    rw [mul_pow, ← Real.rpow_natCast (L ^ β) N, ← Real.rpow_mul hLpos.le, mul_comm β]
  have hsplit : L ^ ((N : ℝ) * β) = L ^ ((N : ℝ) * β - (m : ℝ)) * L ^ (m : ℝ) := by
    rw [← Real.rpow_add hLpos]
    congr 1; ring
  have hLm_nn : 0 ≤ L ^ (m : ℝ) := Real.rpow_nonneg hLpos.le (m : ℝ)
  have hA_le : A ≤ max A 0 := le_max_left A 0
  have h1 : A * L ^ m ≤ max A 0 * L ^ (m : ℝ) := by
    rw [Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_right hA_le (pow_nonneg hLpos.le m)
  have h2 : max A 0 * L ^ (m : ℝ) ≤ a ^ N * L ^ ((N : ℝ) * β) / (N.factorial : ℝ) := by
    rw [hsplit]
    have hmul : max A 0 * (N.factorial : ℝ) / a ^ N * (a ^ N / (N.factorial : ℝ)) = max A 0 := by
      field_simp
    have hcoeff : max A 0 ≤ a ^ N / (N.factorial : ℝ) * L ^ ((N : ℝ) * β - (m : ℝ)) := by
      have := mul_le_mul_of_nonneg_right hL (div_nonneg haN_pos.le hfac_pos.le)
      rwa [hmul, mul_comm] at this
    calc max A 0 * L ^ (m : ℝ)
        ≤ (a ^ N / (N.factorial : ℝ) * L ^ ((N : ℝ) * β - (m : ℝ))) * L ^ (m : ℝ) :=
          mul_le_mul_of_nonneg_right hcoeff hLm_nn
      _ = a ^ N * (L ^ ((N : ℝ) * β - (m : ℝ)) * L ^ (m : ℝ)) / (N.factorial : ℝ) := by ring
  rw [hpow] at hexp
  exact h1.trans (h2.trans hexp)

private lemma differentiableOn_neg_logDeriv_modOne (τ σ₀ c T : ℝ)
    (hS : ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ c → |s.im| ≤ T →
      (s + (τ : ℂ) * I) ≠ 1 ∧
        DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) (s + (τ : ℂ) * I) ≠ 0) :
    DifferentiableOn ℂ
      (fun s : ℂ =>
        -(deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) (s + (τ : ℂ) * I) /
          DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) (s + (τ : ℂ) * I)))
      {s : ℂ | σ₀ ≤ s.re ∧ s.re ≤ c ∧ |s.im| ≤ T} := by
  let ψ : DirichletCharacter ℂ 1 := 1
  have hL_open : DifferentiableOn ℂ (DirichletCharacter.LFunction ψ) {w : ℂ | w ≠ 1} := by
    intro w hw
    exact (DirichletCharacter.differentiableAt_LFunction ψ w (Or.inl hw)).differentiableWithinAt
  have hdL_open : DifferentiableOn ℂ (deriv (DirichletCharacter.LFunction ψ)) {w : ℂ | w ≠ 1} :=
    ((Complex.analyticOnNhd_iff_differentiableOn isOpen_ne).2 hL_open).deriv.differentiableOn
  intro s hs
  obtain ⟨hne1, hLne⟩ := hS s hs.1 hs.2.1 hs.2.2
  have hshift : DifferentiableAt ℂ (fun z : ℂ => z + (τ : ℂ) * I) s :=
    differentiableAt_id.add (differentiableAt_const _)
  have hL_at : DifferentiableAt ℂ (DirichletCharacter.LFunction ψ) (s + (τ : ℂ) * I) :=
    DirichletCharacter.differentiableAt_LFunction ψ (s + (τ : ℂ) * I) (Or.inl hne1)
  have hdL_at : DifferentiableAt ℂ (deriv (DirichletCharacter.LFunction ψ)) (s + (τ : ℂ) * I) :=
    hdL_open.differentiableAt (isOpen_ne.mem_nhds hne1)
  have hcomp1 : DifferentiableAt ℂ
      (fun z : ℂ => deriv (DirichletCharacter.LFunction ψ) (z + (τ : ℂ) * I)) s := by
    change DifferentiableAt ℂ
      (deriv (DirichletCharacter.LFunction ψ) ∘ (fun z : ℂ => z + (τ : ℂ) * I)) s
    exact hdL_at.comp s hshift
  have hcomp2 : DifferentiableAt ℂ
      (fun z : ℂ => DirichletCharacter.LFunction ψ (z + (τ : ℂ) * I)) s := by
    change DifferentiableAt ℂ
      (DirichletCharacter.LFunction ψ ∘ (fun z : ℂ => z + (τ : ℂ) * I)) s
    exact hL_at.comp s hshift
  exact (hcomp1.div hcomp2 hLne).neg.differentiableWithinAt

private lemma prime_term_rewrite {p : ℕ} (hp : Nat.Prime p) (τ : ℝ) :
    (p : ℂ) ^ (-(1 : ℂ) + (τ : ℂ) * Complex.I) =
      (1 : DirichletCharacter ℂ 1) (p : ZMod 1) *
        (p : ℂ) ^ (-((-τ : ℝ) : ℂ) * Complex.I) / (p : ℂ) := by
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h1 : (1 : DirichletCharacter ℂ 1) (p : ZMod 1) = 1 := by
    have hunit : IsUnit (p : ZMod 1) := by
      have : (p : ZMod 1) = 1 := Subsingleton.elim _ _
      rw [this]
      exact isUnit_one
    exact MulChar.one_apply hunit
  rw [h1, one_mul]
  have hexp : (-(1 : ℂ) + (τ : ℂ) * Complex.I) = (-((-τ : ℝ) : ℂ) * Complex.I) + (-1 : ℂ) := by
    push_cast; ring
  rw [hexp, Complex.cpow_add _ _ hp_ne, Complex.cpow_neg_one, div_eq_mul_inv]

/-- Main theorem of card `M02D6C2B`: twisted Perron + VK contour shift + Abel summation + Mertens. -/
theorem prime_exp_sum_perron : PrimeExpSumPerronStatement := by
  intro _hVK θ A η hθlo hθhi hA hη
  obtain ⟨c_vk, C_vk, hc_vk, hC_vk, hVK2⟩ := vk_zeta_log_deriv_sq
  obtain ⟨C_P, hCP_nn, hPerron⟩ :=
    ErdosDiscrepancy.Impl.BorweinChoiCoons.PrimeSums.PerronTwist.perron_truncated_vonMangoldt_char_twist
  obtain ⟨C_A, hCA_nn, hAbel⟩ :=
    ErdosDiscrepancy.Impl.BorweinChoiCoons.PrimeSums.PerronTwist.twisted_prime_reciprocal_sum_le_of_chebyshev
  obtain ⟨C_M, hCM_pos, hMertens⟩ := Selberg.mertens_prime_reciprocal_interval
  set ε : ℝ := θ - 2 / 3 with hε_def
  have hε : 0 < ε := by rw [hε_def]; linarith
  have hθ_eq : (2 : ℝ) / 3 + ε = θ := by rw [hε_def]; ring
  set Zscale : ℝ := 2 * A + 2 with hZs_def
  have hZs_pos : 0 < Zscale := by rw [hZs_def]; linarith
  have hlogZX_atTop : Tendsto (fun X : ℝ => Real.log (Zscale * X)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_id.const_mul_atTop hZs_pos)
  set a_vert : ℝ := c_vk / (2 * (2 : ℝ) ^ ((2 : ℝ) / 3 + ε / 2)) with ha_vert_def
  have ha_vert_pos : 0 < a_vert := by rw [ha_vert_def]; positivity
  -- Gather all eventual conditions on X
  have hev1 : ∀ᶠ X : ℝ in atTop, (10 : ℝ) ≤ X := eventually_ge_atTop 10
  have hev2 : ∀ᶠ X : ℝ in atTop, max 2 (max (Real.log Zscale) (Real.log 2 + 2)) ≤ Real.log X :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop _)
  have hev3 : ∀ᶠ X : ℝ in atTop, (4 : ℝ) ≤ (Real.log X) ^ θ :=
    ((tendsto_rpow_atTop (by linarith : (0 : ℝ) < θ)).comp Real.tendsto_log_atTop).eventually
      (eventually_ge_atTop 4)
  have hev4 : ∀ᶠ X : ℝ in atTop, (20 : ℝ) ≤ (Real.log X) ^ (20 : ℕ) :=
    ((tendsto_pow_atTop (by norm_num : 20 ≠ 0)).comp Real.tendsto_log_atTop).eventually
      (eventually_ge_atTop 20)
  have hev5 : ∀ᶠ X : ℝ in atTop,
      (1 / 2 : ℝ) * (Real.log X) ^ (20 : ℕ) ≤ Real.exp ((1 / 4 : ℝ) * (Real.log X) ^ θ) :=
    Real.tendsto_log_atTop.eventually
      (pow_le_exp_rpow_eventuallyP (1 / 2) 20 (by norm_num) (by linarith))
  have hev6 : ∀ᶠ X : ℝ in atTop,
      (4 * (C_P + 1)) * (Real.log X) ^ 3 ≤ Real.exp ((1 / 2 : ℝ) * (Real.log X) ^ θ) :=
    Real.tendsto_log_atTop.eventually
      (pow_le_exp_rpow_eventuallyP (4 * (C_P + 1)) 3 (by norm_num) (by linarith))
  have hev7 : ∀ᶠ X : ℝ in atTop,
      max (32 * C_P + 1) (144 * Real.exp 1 * C_vk + 1) ≤ (Real.log X) ^ (16 : ℕ) :=
    ((tendsto_pow_atTop (by norm_num : 16 ≠ 0)).comp Real.tendsto_log_atTop).eventually
      (eventually_ge_atTop _)
  have hev8 : ∀ᶠ X : ℝ in atTop, (1 : ℝ) ≤ Real.log (Real.log (Zscale * X)) :=
    (Real.tendsto_log_atTop.comp hlogZX_atTop).eventually (eventually_ge_atTop 1)
  have hev9 : ∀ᶠ X : ℝ in atTop, 2 * c_vk ≤ (Real.log (Zscale * X)) ^ ((2 : ℝ) / 3) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp hlogZX_atTop).eventually
      (eventually_ge_atTop (2 * c_vk))
  have hev10 : ∀ᶠ X : ℝ in atTop,
      Real.log (Real.log (Zscale * X)) ≤ (Real.log (Zscale * X)) ^ ((3 : ℝ) * ε / 2) :=
    hlogZX_atTop.eventually (log_le_rpow_eventuallyP (by linarith))
  have hev11 : ∀ᶠ X : ℝ in atTop,
      (72 * C_vk) * (Real.log X) ^ 5 ≤ Real.exp (a_vert * (Real.log X) ^ (ε / 2)) :=
    Real.tendsto_log_atTop.eventually
      (pow_le_exp_rpow_eventuallyP (72 * C_vk) 5 ha_vert_pos (half_pos hε))
  have hev12 : ∀ᶠ X : ℝ in atTop,
      Real.exp (C_A / η + C_M / Real.log 2) * Real.log 2 ≤ Real.log X :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop _)
  have hev13 : ∀ᶠ X : ℝ in atTop, Real.exp ((Real.log X) ^ θ) ≤ X := by
    have hevL : ∀ᶠ L : ℝ in atTop, L ^ θ ≤ L := by
      have h1 : 0 < 1 - θ := by linarith
      have ht := (tendsto_rpow_atTop h1).eventually (eventually_ge_atTop (1 : ℝ))
      filter_upwards [ht, eventually_ge_atTop (1 : ℝ)] with L hL hL1
      have hL0 : 0 < L := by linarith
      have hprod : L ^ θ * 1 ≤ L ^ θ * L ^ (1 - θ) :=
        mul_le_mul_of_nonneg_left hL (Real.rpow_nonneg hL0.le θ)
      rw [mul_one, ← Real.rpow_add hL0, add_sub_cancel, Real.rpow_one] at hprod
      exact hprod
    filter_upwards [Real.tendsto_log_atTop.eventually hevL, eventually_ge_atTop (1 : ℝ)] with X hX hX1
    have hX0 : 0 < X := by linarith
    calc Real.exp ((Real.log X) ^ θ) ≤ Real.exp (Real.log X) := Real.exp_le_exp.2 hX
      _ = X := Real.exp_log hX0
  have hev14 : ∀ᶠ X : ℝ in atTop, (5 : ℝ) ≤ Real.exp ((1 / 2 : ℝ) * (Real.log X) ^ θ) := by
    filter_upwards [hev3] with X hX3
    have h1 : (2 : ℝ) ≤ (1 / 2 : ℝ) * (Real.log X) ^ θ := by linarith
    have he2 : (5 : ℝ) ≤ Real.exp 2 := by
      have h := Real.exp_one_gt_d9
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [h2]
      nlinarith [Real.exp_pos 1]
    exact he2.trans (Real.exp_le_exp.2 h1)
  have hev_all := hev1.and (hev2.and (hev3.and (hev4.and (hev5.and (hev6.and (hev7.and
    (hev8.and (hev9.and (hev10.and (hev11.and (hev12.and (hev13.and hev14))))))))))))
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp hev_all
  refine ⟨max X₀ 10, by linarith [le_max_right X₀ 10], fun X τ hX hτ_lo hτ_hi => ?_⟩
  obtain ⟨hX10, hL_lo, hLθ4, hL20, hT_sqrt, hN_log3, hL16, hllZX1, hD_c, hll_rpow,
    hvert_exp, hMert_L, hP_le_X, hExp5⟩ := hX₀ X (le_trans (le_max_left X₀ 10) hX)
  set L : ℝ := Real.log X with hL_def
  have hXpos : 0 < X := by linarith
  have hL2 : 2 ≤ L := le_trans (le_max_left _ _) hL_lo
  have hLpos : 0 < L := by linarith
  have hL_Zs : Real.log Zscale ≤ L :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL_lo
  set A_nat : ℕ := ⌊Real.exp (L ^ θ)⌋₊ with hAnat_def
  set B_nat : ℕ := ⌊X⌋₊ with hBnat_def
  have hExp_sub1 : Real.exp ((1 / 2 : ℝ) * L ^ θ) ≤ Real.exp (L ^ θ) - 1 := by
    have h1 : Real.exp ((1 / 2 : ℝ) * L ^ θ) * Real.exp ((1 / 2 : ℝ) * L ^ θ) =
        Real.exp (L ^ θ) := by
      rw [← Real.exp_add]; congr 1; ring
    have hpos := Real.exp_pos ((1 / 2 : ℝ) * L ^ θ)
    nlinarith only [h1, hExp5, hpos]
  have hA_lo_real : Real.exp ((1 / 2 : ℝ) * L ^ θ) ≤ (A_nat : ℝ) := by
    have hfl : Real.exp (L ^ θ) - 1 < (A_nat : ℝ) := Nat.sub_one_lt_floor _
    linarith
  have hA4 : 4 ≤ A_nat := by
    have : (4 : ℝ) ≤ (A_nat : ℝ) := by linarith
    exact_mod_cast this
  have hAB : A_nat ≤ B_nat := Nat.floor_mono hP_le_X
  -- Rewrite the target prime sum in the form expected by `hAbel` with `ψ = 1` and `τ' = -τ`
  set τ' : ℝ := -τ with hτ'_def
  have hτ'_abs : |τ'| = |τ| := abs_neg τ
  have hsum_eq :
      ∑ p ∈ (Finset.Ioc A_nat B_nat).filter Nat.Prime,
        (p : ℂ) ^ (-(1 : ℂ) + (τ : ℂ) * Complex.I) =
      ∑ p ∈ (Finset.Ioc A_nat B_nat).filter Nat.Prime,
        (1 : DirichletCharacter ℂ 1) (p : ZMod 1) *
          (p : ℂ) ^ (-(τ' : ℂ) * Complex.I) / (p : ℂ) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    exact prime_term_rewrite (Finset.mem_filter.mp hp).2 τ
  rw [hsum_eq]
  -- Prove the twisted Chebyshev bound for every `N ∈ [A_nat, B_nat]`
  have hCheb : ∀ N : ℕ, A_nat ≤ N → N ≤ B_nat →
      ‖∑ n ∈ Finset.Icc 1 N,
          (ArithmeticFunction.vonMangoldt n : ℂ) *
            (1 : DirichletCharacter ℂ 1) (n : ZMod 1) *
            (n : ℂ) ^ (-(τ' : ℂ) * Complex.I)‖ ≤
        (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
    intro N hNA hNB
    have hN4 : 4 ≤ N := le_trans hA4 hNA
    have hN2 : 2 ≤ N := by omega
    have hN_ge_exp : Real.exp ((1 / 2 : ℝ) * L ^ θ) ≤ (N : ℝ) :=
      hA_lo_real.trans (by exact_mod_cast hNA)
    have hN_le_X : (N : ℝ) ≤ X :=
      (by exact_mod_cast hNB : (N : ℝ) ≤ (B_nat : ℝ)).trans (Nat.floor_le hXpos.le)
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
    have hlogN_lo : (1 / 2 : ℝ) * L ^ θ ≤ Real.log (N : ℝ) := by
      rw [← Real.log_exp ((1 / 2 : ℝ) * L ^ θ)]
      exact Real.log_le_log (Real.exp_pos _) hN_ge_exp
    have hlogN_ge2 : 2 ≤ Real.log (N : ℝ) := by linarith
    have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
    have hlogN_le_L : Real.log (N : ℝ) ≤ L := Real.log_le_log hNpos hN_le_X
    -- Choose truncation height T = min (√N) (|τ'| / 2)
    set T : ℝ := min (Real.sqrt (N : ℝ)) (|τ'| / 2) with hT_def
    have hT_le_sqrt : T ≤ Real.sqrt (N : ℝ) := min_le_left _ _
    have hT_le_halfτ : T ≤ |τ'| / 2 := min_le_right _ _
    have hsqrt_ge : (1 / 2 : ℝ) * L ^ (20 : ℕ) ≤ Real.sqrt (N : ℝ) := by
      have h1 : Real.exp ((1 / 4 : ℝ) * L ^ θ) ≤ Real.sqrt (N : ℝ) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hNpos]
        exact Real.exp_le_exp.2 (by linarith)
      exact hT_sqrt.trans h1
    have hhalfτ_ge : (1 / 2 : ℝ) * L ^ (20 : ℕ) ≤ |τ'| / 2 := by
      rw [hτ'_abs]
      have hτ_lo' : L ^ (20 : ℕ) ≤ |τ| := by
        calc L ^ (20 : ℕ) = L ^ ((20 : ℕ) : ℝ) := (Real.rpow_natCast L 20).symm
          _ = L ^ (20 : ℝ) := by norm_num
          _ ≤ |τ| := hτ_lo
      calc (1 / 2 : ℝ) * L ^ (20 : ℕ) ≤ (1 / 2 : ℝ) * |τ| := by gcongr
        _ = |τ| / 2 := by ring
    have hT_lo : (1 / 2 : ℝ) * L ^ (20 : ℕ) ≤ T := le_min hsqrt_ge hhalfτ_ge
    have hT2 : 2 ≤ T := by linarith
    have hTpos : 0 < T := by linarith
    have hT_le_X : T ≤ X := by
      have hsq : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
        rw [Real.sqrt_le_left hNpos.le]; nlinarith only [hN1]
      linarith
    -- 1. Apply twisted Perron formula
    have hPer := hPerron 1 (1 : DirichletCharacter ℂ 1) τ' N T hN2 hT2
    -- Bound the Perron error by N / (2 * (log N)^2)
    have hPer_err : C_P * ((N : ℝ) * Real.log ((N : ℝ) * T) ^ 2 / T + Real.log (N : ℝ)) ≤
        (N : ℝ) / (2 * (Real.log (N : ℝ)) ^ 2) := by
      have hlogNT : Real.log ((N : ℝ) * T) ≤ 2 * L := by
        have hNT : (N : ℝ) * T ≤ X ^ 2 := by nlinarith only [hN_le_X, hT_le_X, hNpos, hTpos]
        calc Real.log ((N : ℝ) * T) ≤ Real.log (X ^ 2) :=
              Real.log_le_log (mul_pos hNpos hTpos) hNT
          _ = 2 * L := by rw [Real.log_pow, ← hL_def]; push_cast; rfl
      have hlogNT_nn : 0 ≤ Real.log ((N : ℝ) * T) :=
        Real.log_nonneg (by nlinarith only [hN1, hT2])
      have hlogNT_sq : Real.log ((N : ℝ) * T) ^ 2 ≤ 4 * L ^ 2 := by
        nlinarith only [hlogNT, hlogNT_nn, hLpos]
      have hL16_CP : 32 * C_P ≤ L ^ (16 : ℕ) := by linarith [le_max_left (32 * C_P + 1) (144 * Real.exp 1 * C_vk + 1)]
      have hterm1 : C_P * ((N : ℝ) * Real.log ((N : ℝ) * T) ^ 2 / T) * (2 * (Real.log (N : ℝ)) ^ 2) ≤
          (1 / 2 : ℝ) * (N : ℝ) := by
        have h1 : (N : ℝ) * Real.log ((N : ℝ) * T) ^ 2 / T ≤
            (N : ℝ) * (4 * L ^ 2) / ((1 / 2 : ℝ) * L ^ (20 : ℕ)) := by
          refine div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hlogNT_sq hNpos.le)
            (by positivity) hT_lo
        have h2 : (Real.log (N : ℝ)) ^ 2 ≤ L ^ 2 := by nlinarith only [hlogN_le_L, hlogN_pos, hLpos]
        calc C_P * ((N : ℝ) * Real.log ((N : ℝ) * T) ^ 2 / T) * (2 * (Real.log (N : ℝ)) ^ 2)
            ≤ C_P * ((N : ℝ) * (4 * L ^ 2) / ((1 / 2 : ℝ) * L ^ (20 : ℕ))) * (2 * L ^ 2) := by
              gcongr
          _ = (16 * C_P / L ^ (16 : ℕ)) * (N : ℝ) := by
              have hLne : L ≠ 0 := hLpos.ne'
              field_simp [hLne]
              ring
          _ ≤ (1 / 2 : ℝ) * (N : ℝ) := by
              apply mul_le_mul_of_nonneg_right _ hNpos.le
              rw [div_le_iff₀ (by positivity : (0 : ℝ) < L ^ (16 : ℕ))]
              linarith
      have hterm2 : C_P * Real.log (N : ℝ) * (2 * (Real.log (N : ℝ)) ^ 2) ≤
          (1 / 2 : ℝ) * (N : ℝ) := by
        have h3 : (Real.log (N : ℝ)) ^ 3 ≤ L ^ 3 := by
          exact pow_le_pow_left₀ hlogN_pos.le hlogN_le_L 3
        calc C_P * Real.log (N : ℝ) * (2 * (Real.log (N : ℝ)) ^ 2)
            = 2 * C_P * (Real.log (N : ℝ)) ^ 3 := by ring
          _ ≤ 2 * (C_P + 1) * L ^ 3 := by
              have hA1 : 2 * C_P * (Real.log (N : ℝ)) ^ 3 ≤ 2 * C_P * L ^ 3 :=
                mul_le_mul_of_nonneg_left h3 (by positivity)
              have hL3 : 0 ≤ L ^ 3 := by positivity
              nlinarith only [hA1, hL3]
          _ = (1 / 2 : ℝ) * ((4 * (C_P + 1)) * L ^ 3) := by ring
          _ ≤ (1 / 2 : ℝ) * (N : ℝ) := by
              apply mul_le_mul_of_nonneg_left (hN_log3.trans hN_ge_exp) (by norm_num)
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (Real.log (N : ℝ)) ^ 2)]
      linarith
    -- 2. Contour shift bound on the truncated Perron integral
    set c : ℝ := 1 + 1 / Real.log (N : ℝ) with hc_def
    have hc_gt1 : 1 < c := by rw [hc_def]; linarith [div_pos zero_lt_one hlogN_pos]
    have hc_le2 : c ≤ 2 := by
      rw [hc_def]
      have : 1 / Real.log (N : ℝ) ≤ 1 := (div_le_one hlogN_pos).2 (by linarith)
      linarith
    set Z : ℝ := Zscale * X with hZ_def
    have hZpos : 0 < Z := mul_pos hZs_pos hXpos
    have hlogZ_le : Real.log Z ≤ 2 * L := by
      rw [hZ_def, Real.log_mul hZs_pos.ne' hXpos.ne', ← hL_def]
      linarith
    have hlogZ_pos : 0 < Real.log Z := by
      apply Real.log_pos
      rw [hZ_def, hZs_def]
      nlinarith only [hA, hX10]
    set D_Z : ℝ := (Real.log Z) ^ ((2 : ℝ) / 3) * (Real.log (Real.log Z)) ^ ((1 : ℝ) / 3) with hDZ_def
    have hDZ_pos : 0 < D_Z := by
      rw [hDZ_def]
      exact mul_pos (Real.rpow_pos_of_pos hlogZ_pos _) (Real.rpow_pos_of_pos (by linarith) _)
    set η_vk : ℝ := c_vk / D_Z with hηvk_def
    have hηvk_pos : 0 < η_vk := div_pos hc_vk hDZ_pos
    have hηvk_le : η_vk ≤ 1 / 2 := by
      rw [hηvk_def, div_le_iff₀ hDZ_pos]
      have h13 : (1 : ℝ) ≤ (Real.log (Real.log Z)) ^ ((1 : ℝ) / 3) :=
        Real.one_le_rpow hllZX1 (by norm_num)
      have hDZ_ge : (Real.log Z) ^ ((2 : ℝ) / 3) ≤ D_Z := by
        rw [hDZ_def]
        exact le_mul_of_one_le_right (Real.rpow_nonneg hlogZ_pos.le _) h13
      linarith
    set σ₀ : ℝ := 1 - η_vk with hσ₀_def
    have hσ₀_ge : 1 / 2 ≤ σ₀ := by rw [hσ₀_def]; linarith
    have hσ₀_pos : 0 < σ₀ := by linarith
    have hσ₀_lt_c : σ₀ < c := by rw [hσ₀_def]; linarith
    set K : ℝ := 9 * C_vk * L ^ 2 with hK_def
    have hK_nn : 0 ≤ K := by rw [hK_def]; positivity
    set g : ℂ → ℂ := fun s =>
      -(deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) (s + (τ' : ℂ) * I) /
        DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) (s + (τ' : ℂ) * I)) with hg_def
    have hrect : ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ c → |s.im| ≤ T →
        (s + (τ' : ℂ) * I) ≠ 1 ∧
        DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) (s + (τ' : ℂ) * I) ≠ 0 ∧
        ‖g s‖ ≤ K := by
      intro s hs_lo hs_hi hsim
      set w : ℂ := s + (τ' : ℂ) * I with hw_def
      have hw_re : w.re = s.re := by simp [hw_def]
      have hw_im : w.im = s.im + τ' := by simp [hw_def]
      have hw_im_lo : 10 ≤ |w.im| := by
        rw [hw_im]
        have htri := abs_sub_abs_le_abs_sub τ' (-s.im)
        rw [sub_neg_eq_add, abs_neg s.im, add_comm] at htri
        have hL20_nat : (20 : ℝ) ≤ L ^ (20 : ℕ) := by
          calc (20 : ℝ) ≤ (2 : ℝ) ^ (20 : ℕ) := by norm_num
            _ ≤ L ^ (20 : ℕ) := by gcongr
        linarith only [htri, hsim, hT_le_halfτ, hhalfτ_ge, hL20_nat]
      have hw_im_hi : |w.im| ≤ Z := by
        rw [hw_im]
        have htri : |s.im + τ'| ≤ |s.im| + |τ'| := abs_add_le _ _
        have h1 : |s.im| + |τ'| ≤ (3 / 2 : ℝ) * |τ'| := by linarith
        rw [hτ'_abs] at htri h1
        rw [hZ_def, hZs_def]
        nlinarith only [htri, h1, hτ_hi, hA, hX10, abs_nonneg τ]
      have hw_ne1 : w ≠ 1 := by
        intro h
        have := congrArg Complex.im h
        simp at this
        rw [this, abs_zero] at hw_im_lo
        linarith
      have hDw_le : vkDeltaP |w.im| ≤ D_Z := by
        have hlog_le : Real.log |w.im| ≤ Real.log Z := Real.log_le_log (by linarith) hw_im_hi
        have hlog_w : 2 ≤ Real.log |w.im| := two_le_logP hw_im_lo
        have hll_le : Real.log (Real.log |w.im|) ≤ Real.log (Real.log Z) :=
          Real.log_le_log (by linarith) hlog_le
        have hll_w : 1 / 2 ≤ Real.log (Real.log |w.im|) := half_le_loglogP hw_im_lo
        rw [hDZ_def]
        exact mul_le_mul (Real.rpow_le_rpow (by linarith) hlog_le (by norm_num))
          (Real.rpow_le_rpow (by linarith) hll_le (by norm_num))
          (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)
      have hDw_pos : 0 < vkDeltaP |w.im| := lt_of_lt_of_le zero_lt_one (one_le_vkDeltaP hw_im_lo)
      have hw_vk : 1 - c_vk / ((Real.log |w.im|) ^ ((2 : ℝ) / 3) *
          (Real.log (Real.log |w.im|)) ^ ((1 : ℝ) / 3)) ≤ w.re := by
        change 1 - c_vk / vkDeltaP |w.im| ≤ w.re
        have hdiv : η_vk ≤ c_vk / vkDeltaP |w.im| :=
          div_le_div_of_nonneg_left hc_vk.le hDw_pos hDw_le
        rw [hw_re]
        linarith
      obtain ⟨hne, hbd⟩ := hVK2 w hw_im_lo hw_vk (by rw [hw_re]; linarith)
      refine ⟨hw_ne1, hne, ?_⟩
      rw [hg_def, norm_neg]
      refine hbd.trans ?_
      have hlogw2 : Real.log (|w.im| + 2) ≤ 3 * L := by
        have h1 : |w.im| + 2 ≤ 2 * Z := by
          have : (2 : ℝ) ≤ Z := by rw [hZ_def, hZs_def]; nlinarith only [hA, hX10]
          linarith
        have h2 : Real.log (|w.im| + 2) ≤ Real.log (2 * Z) :=
          Real.log_le_log (by positivity) h1
        rw [Real.log_mul (by norm_num) hZpos.ne'] at h2
        have hlog2_le : Real.log 2 ≤ L := by
          have := le_trans (le_max_right _ _) (le_max_right _ _) |>.trans hL_lo
          linarith
        linarith
      have hlogw2_nn : 0 ≤ Real.log (|w.im| + 2) := Real.log_nonneg (by linarith)
      have hsq : Real.log (|w.im| + 2) ^ 2 ≤ 9 * L ^ 2 := by
        nlinarith only [hlogw2, hlogw2_nn, hLpos]
      rw [hK_def]
      nlinarith only [hsq, hC_vk]
    have hdiff_g : DifferentiableOn ℂ g {s : ℂ | σ₀ ≤ s.re ∧ s.re ≤ c ∧ |s.im| ≤ T} :=
      differentiableOn_neg_logDeriv_modOne τ' σ₀ c T
        (fun s h1 h2 h3 => ⟨(hrect s h1 h2 h3).1, (hrect s h1 h2 h3).2.1⟩)
    have hshift := Selberg.perron_contour_shift_bound g σ₀ c T (N : ℝ) K
      hσ₀_pos hσ₀_lt_c hTpos hN1 hK_nn hdiff_g (fun s h1 h2 h3 => (hrect s h1 h2 h3).2.2)
    -- Term 1 (left vertical side)
    have hterm1 : K * (2 * (N : ℝ) ^ σ₀ * Real.log (2 * T / σ₀ + 1)) ≤
        (N : ℝ) / (2 * (Real.log (N : ℝ)) ^ 2) := by
      have hlogT_le : Real.log (2 * T / σ₀ + 1) ≤ 2 * L := by
        have h1 : 2 * T / σ₀ ≤ 4 * X := by
          rw [div_le_iff₀ hσ₀_pos]
          calc 2 * T ≤ 2 * X := by linarith only [hT_le_X]
            _ = 4 * X * (1 / 2) := by ring
            _ ≤ 4 * X * σ₀ := by gcongr
        have h2 : 2 * T / σ₀ + 1 ≤ X ^ 2 := by nlinarith only [h1, hX10]
        calc Real.log (2 * T / σ₀ + 1) ≤ Real.log (X ^ 2) :=
              Real.log_le_log (by positivity) h2
          _ = 2 * L := by rw [Real.log_pow, ← hL_def]; push_cast; rfl
      have hDZ_upper : D_Z ≤ (2 * L) ^ ((2 : ℝ) / 3 + ε / 2) := by
        have hll_third : (Real.log (Real.log Z)) ^ ((1 : ℝ) / 3) ≤
            (Real.log Z) ^ (ε / 2) := by
          calc (Real.log (Real.log Z)) ^ ((1 : ℝ) / 3)
              ≤ ((Real.log Z) ^ ((3 : ℝ) * ε / 2)) ^ ((1 : ℝ) / 3) :=
                Real.rpow_le_rpow (by linarith) hll_rpow (by norm_num)
            _ = (Real.log Z) ^ (((3 : ℝ) * ε / 2) * ((1 : ℝ) / 3)) :=
                (Real.rpow_mul hlogZ_pos.le _ _).symm
            _ = (Real.log Z) ^ (ε / 2) := by congr 1; ring
        calc D_Z = (Real.log Z) ^ ((2 : ℝ) / 3) * (Real.log (Real.log Z)) ^ ((1 : ℝ) / 3) := hDZ_def
          _ ≤ (Real.log Z) ^ ((2 : ℝ) / 3) * (Real.log Z) ^ (ε / 2) :=
              mul_le_mul_of_nonneg_left hll_third (Real.rpow_nonneg hlogZ_pos.le _)
          _ = (Real.log Z) ^ ((2 : ℝ) / 3 + ε / 2) := (Real.rpow_add hlogZ_pos _ _).symm
          _ ≤ (2 * L) ^ ((2 : ℝ) / 3 + ε / 2) :=
              Real.rpow_le_rpow hlogZ_pos.le hlogZ_le (by linarith)
      have hη_logN : a_vert * L ^ (ε / 2) ≤ η_vk * Real.log (N : ℝ) := by
        have h2L_split : (2 * L) ^ ((2 : ℝ) / 3 + ε / 2) =
            (2 : ℝ) ^ ((2 : ℝ) / 3 + ε / 2) * L ^ ((2 : ℝ) / 3 + ε / 2) :=
          Real.mul_rpow (by norm_num) hLpos.le
        have hη_lo : c_vk / ((2 : ℝ) ^ ((2 : ℝ) / 3 + ε / 2) * L ^ ((2 : ℝ) / 3 + ε / 2)) ≤ η_vk := by
          rw [hηvk_def, ← h2L_split]
          exact div_le_div_of_nonneg_left hc_vk.le hDZ_pos hDZ_upper
        have hlogN_lo' : (1 / 2 : ℝ) * L ^ ((2 : ℝ) / 3 + ε) ≤ Real.log (N : ℝ) := by
          rwa [hθ_eq]
        have hprod := mul_le_mul hη_lo hlogN_lo' (by positivity) hηvk_pos.le
        have hL_cancel : L ^ ((2 : ℝ) / 3 + ε) / L ^ ((2 : ℝ) / 3 + ε / 2) = L ^ (ε / 2) := by
          rw [← Real.rpow_sub hLpos]; congr 1; ring
        have heq : c_vk / ((2 : ℝ) ^ ((2 : ℝ) / 3 + ε / 2) * L ^ ((2 : ℝ) / 3 + ε / 2)) *
            ((1 / 2 : ℝ) * L ^ ((2 : ℝ) / 3 + ε)) = a_vert * L ^ (ε / 2) := by
          rw [ha_vert_def, ← hL_cancel]; ring
        rwa [heq] at hprod
      have hNσ₀ : (N : ℝ) ^ σ₀ = (N : ℝ) * Real.exp (-(η_vk * Real.log (N : ℝ))) := by
        rw [hσ₀_def, Real.rpow_def_of_pos hNpos]
        have hmul : Real.log (N : ℝ) * (1 - η_vk) = Real.log (N : ℝ) + -(η_vk * Real.log (N : ℝ)) := by ring
        rw [hmul, Real.exp_add, Real.exp_log hNpos]
      have hexp_inv : Real.exp (-(η_vk * Real.log (N : ℝ))) ≤
          (Real.exp (a_vert * L ^ (ε / 2)))⁻¹ := by
        rw [Real.exp_neg]
        exact inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.2 hη_logN)
      have hlogT_nn : 0 ≤ Real.log (2 * T / σ₀ + 1) :=
        Real.log_nonneg (by linarith [div_pos (mul_pos zero_lt_two hTpos) hσ₀_pos])
      have hlogN2 : (Real.log (N : ℝ)) ^ 2 ≤ L ^ 2 := by nlinarith only [hlogN_le_L, hlogN_pos, hLpos]
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (Real.log (N : ℝ)) ^ 2)]
      calc K * (2 * (N : ℝ) ^ σ₀ * Real.log (2 * T / σ₀ + 1)) * (2 * (Real.log (N : ℝ)) ^ 2)
          ≤ (9 * C_vk * L ^ 2) * (2 * ((N : ℝ) * (Real.exp (a_vert * L ^ (ε / 2)))⁻¹) * (2 * L)) *
              (2 * L ^ 2) := by
            rw [hNσ₀, hK_def]
            gcongr
        _ = ((72 * C_vk) * L ^ 5) * (Real.exp (a_vert * L ^ (ε / 2)))⁻¹ * (N : ℝ) := by ring
        _ ≤ Real.exp (a_vert * L ^ (ε / 2)) * (Real.exp (a_vert * L ^ (ε / 2)))⁻¹ * (N : ℝ) := by
            gcongr
        _ = (N : ℝ) := by rw [mul_inv_cancel₀ (Real.exp_pos _).ne', one_mul]
    -- Term 2 (horizontal sides)
    have hterm2 : K * (2 * (N : ℝ) ^ c * (c - σ₀) / T) ≤
        (N : ℝ) / (2 * (Real.log (N : ℝ)) ^ 2) := by
      have hNc : (N : ℝ) ^ c = Real.exp 1 * (N : ℝ) := by
        rw [hc_def, Real.rpow_def_of_pos hNpos]
        have hmul : Real.log (N : ℝ) * (1 + 1 / Real.log (N : ℝ)) = 1 + Real.log (N : ℝ) := by
          field_simp; ring
        rw [hmul, Real.exp_add, Real.exp_log hNpos]
      have hc_sub : c - σ₀ ≤ 2 := by linarith
      have hc_sub_nn : 0 ≤ c - σ₀ := sub_nonneg.2 hσ₀_lt_c.le
      have hlogN2 : (Real.log (N : ℝ)) ^ 2 ≤ L ^ 2 := by nlinarith only [hlogN_le_L, hlogN_pos, hLpos]
      have hL16_vk : 144 * Real.exp 1 * C_vk ≤ L ^ (16 : ℕ) := by
        linarith [le_max_right (32 * C_P + 1) (144 * Real.exp 1 * C_vk + 1)]
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (Real.log (N : ℝ)) ^ 2)]
      calc K * (2 * (N : ℝ) ^ c * (c - σ₀) / T) * (2 * (Real.log (N : ℝ)) ^ 2)
          ≤ (9 * C_vk * L ^ 2) * (2 * (Real.exp 1 * (N : ℝ)) * 2 / ((1 / 2 : ℝ) * L ^ (20 : ℕ))) *
              (2 * L ^ 2) := by
            rw [hNc, hK_def]
            gcongr
        _ = (144 * Real.exp 1 * C_vk / L ^ (16 : ℕ)) * (N : ℝ) := by
            have hLne : L ≠ 0 := hLpos.ne'
            field_simp [hLne]
            ring
        _ ≤ 1 * (N : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ hNpos.le
            rw [div_le_one (by positivity : (0 : ℝ) < L ^ (16 : ℕ))]
            exact hL16_vk
        _ = (N : ℝ) := one_mul _
    -- Combine integral bound with 1 / (2 * π) ≤ 1 / 2
    have hint_eq :
        ∫ t in (-T)..T,
          (-(deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1))
              (((1 + 1 / Real.log (N : ℝ) : ℝ) : ℂ) + ((t + τ' : ℝ) : ℂ) * Complex.I) /
            DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)
              (((1 + 1 / Real.log (N : ℝ) : ℝ) : ℂ) + ((t + τ' : ℝ) : ℂ) * Complex.I))) *
            (N : ℂ) ^ (((1 + 1 / Real.log (N : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
            (((1 + 1 / Real.log (N : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
        ∫ t in (-T)..T,
          g ((c : ℂ) + (t : ℂ) * I) * (N : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) /
            ((c : ℂ) + (t : ℂ) * I) := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      have hs_eq : ((c : ℂ) + (t : ℂ) * I) + (τ' : ℂ) * I =
          ((1 + 1 / Real.log (N : ℝ) : ℝ) : ℂ) + ((t + τ' : ℝ) : ℂ) * I := by
        rw [hc_def]; push_cast; ring
      simp only [hg_def]
      rw [hs_eq, hc_def]
    have hint_bound :
        ‖(1 / (2 * (Real.pi : ℂ))) *
          ∫ t in (-T)..T,
            (-(deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1))
                (((1 + 1 / Real.log (N : ℝ) : ℝ) : ℂ) + ((t + τ' : ℝ) : ℂ) * Complex.I) /
              DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)
                (((1 + 1 / Real.log (N : ℝ) : ℝ) : ℂ) + ((t + τ' : ℝ) : ℂ) * Complex.I))) *
              (N : ℂ) ^ (((1 + 1 / Real.log (N : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
              (((1 + 1 / Real.log (N : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          (N : ℝ) / (2 * (Real.log (N : ℝ)) ^ 2) := by
      rw [norm_mul, hint_eq]
      have hpi_norm : ‖(1 : ℂ) / (2 * (Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
        rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le]
      rw [hpi_norm]
      have hpi_le : (1 : ℝ) / (2 * Real.pi) ≤ 1 / 2 := by
        have hpi1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
        exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
      have hsum : K * (2 * (N : ℝ) ^ σ₀ * Real.log (2 * T / σ₀ + 1) +
          2 * (N : ℝ) ^ c * (c - σ₀) / T) ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
        have heq : K * (2 * (N : ℝ) ^ σ₀ * Real.log (2 * T / σ₀ + 1) +
            2 * (N : ℝ) ^ c * (c - σ₀) / T) =
            K * (2 * (N : ℝ) ^ σ₀ * Real.log (2 * T / σ₀ + 1)) +
            K * (2 * (N : ℝ) ^ c * (c - σ₀) / T) := by ring
        have hhalf : (N : ℝ) / (2 * (Real.log (N : ℝ)) ^ 2) +
            (N : ℝ) / (2 * (Real.log (N : ℝ)) ^ 2) = (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by ring
        rw [heq]
        linarith
      calc (1 / (2 * Real.pi)) * ‖∫ t in (-T)..T,
              g ((c : ℂ) + (t : ℂ) * I) * (N : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) /
                ((c : ℂ) + (t : ℂ) * I)‖
          ≤ (1 / 2 : ℝ) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) :=
            mul_le_mul hpi_le (hshift.trans hsum) (norm_nonneg _) (by norm_num)
        _ = (N : ℝ) / (2 * (Real.log (N : ℝ)) ^ 2) := by ring
    -- Triangle inequality: ‖sum‖ ≤ ‖sum - int‖ + ‖int‖
    have htri := norm_add_le
      ((∑ n ∈ Finset.Icc 1 N,
          (ArithmeticFunction.vonMangoldt n : ℂ) * (1 : DirichletCharacter ℂ 1) (n : ZMod 1) *
            (n : ℂ) ^ (-(τ' : ℂ) * Complex.I)) -
        (1 / (2 * (Real.pi : ℂ))) *
          ∫ t in (-T)..T,
            (-(deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1))
                (((1 + 1 / Real.log (N : ℝ) : ℝ) : ℂ) + ((t + τ' : ℝ) : ℂ) * Complex.I) /
              DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)
                (((1 + 1 / Real.log (N : ℝ) : ℝ) : ℂ) + ((t + τ' : ℝ) : ℂ) * Complex.I))) *
              (N : ℂ) ^ (((1 + 1 / Real.log (N : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
              (((1 + 1 / Real.log (N : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I))
      ((1 / (2 * (Real.pi : ℂ))) *
        ∫ t in (-T)..T,
          (-(deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1))
              (((1 + 1 / Real.log (N : ℝ) : ℝ) : ℂ) + ((t + τ' : ℝ) : ℂ) * Complex.I) /
            DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)
              (((1 + 1 / Real.log (N : ℝ) : ℝ) : ℂ) + ((t + τ' : ℝ) : ℂ) * Complex.I))) *
            (N : ℂ) ^ (((1 + 1 / Real.log (N : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
            (((1 + 1 / Real.log (N : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I))
    rw [sub_add_cancel] at htri
    have hhalf : (N : ℝ) / (2 * (Real.log (N : ℝ)) ^ 2) +
        (N : ℝ) / (2 * (Real.log (N : ℝ)) ^ 2) = (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by ring
    linarith
  -- Apply Abel summation to get `‖sum‖ ≤ C_A`
  have hLHS :
      ‖∑ p ∈ (Finset.Ioc A_nat B_nat).filter Nat.Prime,
          (1 : DirichletCharacter ℂ 1) (p : ZMod 1) *
            (p : ℂ) ^ (-(τ' : ℂ) * Complex.I) / (p : ℂ)‖ ≤ C_A :=
    hAbel 1 (1 : DirichletCharacter ℂ 1) τ' A_nat B_nat hA4 hAB hCheb
  -- Apply Mertens lower bound on `(2, X] ⊆ [2, ⌊X⌋₊]`
  have hM := hMertens 2 X le_rfl (by linarith)
  have hM_lo : Real.log (L / Real.log 2) - C_M / Real.log 2 ≤
      ∑ p ∈ (Finset.Ioc ⌊(2 : ℝ)⌋₊ B_nat).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    have h1 := (abs_sub_le_iff.mp hM).2
    rw [← hL_def] at h1
    linarith
  have hsub : (Finset.Ioc ⌊(2 : ℝ)⌋₊ B_nat).filter Nat.Prime ⊆
      (Finset.Icc 2 B_nat).filter Nat.Prime := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Ioc] at hp
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hfl2 : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
    rw [hfl2] at hp
    exact ⟨⟨by omega, hp.1.2⟩, hp.2⟩
  have hsum_le :
      ∑ p ∈ (Finset.Ioc ⌊(2 : ℝ)⌋₊ B_nat).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      ∑ p ∈ (Finset.Icc 2 B_nat).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by positivity)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hratio_ge : Real.exp (C_A / η + C_M / Real.log 2) ≤ L / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos]
    exact hMert_L
  have hlog_ge : C_A / η + C_M / Real.log 2 ≤ Real.log (L / Real.log 2) := by
    rw [← Real.log_exp (C_A / η + C_M / Real.log 2)]
    exact Real.log_le_log (Real.exp_pos _) hratio_ge
  have hCA_le : C_A ≤ η * (Real.log (L / Real.log 2) - C_M / Real.log 2) := by
    have h1 : C_A / η ≤ Real.log (L / Real.log 2) - C_M / Real.log 2 := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hη.le
    rwa [mul_div_cancel₀ _ hη.ne'] at h2
  have hRHS : C_A ≤ η * ∑ p ∈ (Finset.Icc 2 B_nat).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
    hCA_le.trans (mul_le_mul_of_nonneg_left (hM_lo.trans hsum_le) hη.le)
  exact hLHS.trans hRHS

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
