import Mathlib
import ErdosDiscrepancy.Impl.BorweinChoiCoons.PrimeSums.VKDirichlet.ZeroFreeRegion
import SelbergSieve.Impl.GreenTao.ChenCount.SiftedLower.BFI.BombieriVinogradov.SiegelWalfisz.BorelCaratheodory.LogDisc
import SelbergSieve.Impl.GreenTao.ChenCount.SiftedLower.BFI.BombieriVinogradov.SiegelWalfisz.BorelCaratheodory.DerivBound
import SelbergSieve.Impl.GreenTao.ChenCount.SiftedLower.BFI.BombieriVinogradov.ZeroFreeRegion.DirichletGrowth

set_option maxHeartbeats 1600000

noncomputable section

open scoped BigOperators Classical
open Complex Filter Topology

namespace ErdosDiscrepancy.Impl.BorweinChoiCoons.PrimeSums

/-! # Logarithmic derivative of Dirichlet L-functions on the Vinogradov–Korobov region

Formalization of card `M04B1E`. For large heights the Borel–Carathéodory bound is applied to
`L(·, ψ)` on a disc of radius `8c/Δ(T)`, where `Δ(T) = (log T)^(2/3) (log log T)^(1/3)`;
bounded heights are handled by compactness and `Re s ≥ 2` by the Dirichlet series.
-/

/-- Polylogarithmic bound for `L'/L` on the Vinogradov–Korobov zero-free region. -/
def VKDirichletLogDerivStatement (r : ℕ) [NeZero r] : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ k : ℕ, ∀ (ψ : DirichletCharacter ℂ r) (s : ℂ),
    10 ≤ |s.im| →
      1 - c / ((Real.log |s.im|) ^ ((2 : ℝ) / 3) *
        (Real.log (Real.log |s.im|)) ^ ((1 : ℝ) / 3)) ≤ s.re →
      s.re ≤ 3 →
        ‖deriv (DirichletCharacter.LFunction ψ) s / DirichletCharacter.LFunction ψ s‖ ≤
          C * (Real.log (|s.im| + 2)) ^ k

/-- The height factor `(log t)^(2/3) (log log t)^(1/3)`. -/
private def vkDelta (t : ℝ) : ℝ :=
  (Real.log t) ^ ((2 : ℝ) / 3) * (Real.log (Real.log t)) ^ ((1 : ℝ) / 3)

private lemma two_le_log {t : ℝ} (ht : 10 ≤ t) : 2 ≤ Real.log t := by
  have he : Real.exp 2 ≤ 10 := by
    have h := Real.exp_one_lt_d9
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [h2]
    nlinarith [Real.exp_pos 1]
  exact (Real.le_log_iff_exp_le (by linarith)).mpr (le_trans he ht)

private lemma half_le_loglog {t : ℝ} (ht : 10 ≤ t) : 1 / 2 ≤ Real.log (Real.log t) := by
  have h2 := Real.log_two_gt_d9
  have h3 : Real.log 2 ≤ Real.log (Real.log t) := Real.log_le_log (by norm_num) (two_le_log ht)
  linarith

private lemma one_le_vkDelta {t : ℝ} (ht : 10 ≤ t) : 1 ≤ vkDelta t := by
  have hL2 := two_le_log ht
  have hLL := half_le_loglog ht
  unfold vkDelta
  have e : (Real.log t) ^ ((2 : ℝ) / 3) = ((Real.log t) ^ 2) ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_natCast (Real.log t) 2, ← Real.rpow_mul (by linarith)]
    norm_num
  rw [e, ← Real.mul_rpow (by positivity) (by linarith)]
  refine Real.one_le_rpow ?_ (by norm_num)
  have h5 : (4 : ℝ) * (1 / 2) ≤ (Real.log t) ^ 2 * Real.log (Real.log t) := by
    refine mul_le_mul ?_ hLL (by norm_num) (sq_nonneg _)
    nlinarith
  linarith

private lemma vkDelta_mono {t u : ℝ} (ht : 10 ≤ t) (htu : t ≤ u) : vkDelta t ≤ vkDelta u := by
  have hL2 := two_le_log ht
  have hLL := half_le_loglog ht
  have h1 : Real.log t ≤ Real.log u := Real.log_le_log (by linarith) htu
  have h2 : Real.log (Real.log t) ≤ Real.log (Real.log u) := Real.log_le_log (by linarith) h1
  exact mul_le_mul (Real.rpow_le_rpow (by linarith) h1 (by norm_num))
    (Real.rpow_le_rpow (by linarith) h2 (by norm_num)) (Real.rpow_nonneg (by linarith) _)
    (Real.rpow_nonneg (by linarith) _)

private lemma continuousOn_vkDelta : ContinuousOn vkDelta (Set.Ici 10) := by
  intro t ht
  have h10 : (10 : ℝ) ≤ t := ht
  have hL2 := two_le_log h10
  have h1 : ContinuousAt Real.log t := Real.continuousAt_log (by linarith)
  have h2 : ContinuousAt (fun x => Real.log (Real.log x)) t := h1.log (by linarith)
  refine ContinuousAt.continuousWithinAt ?_
  exact (h1.rpow_const (Or.inr (by norm_num))).mul (h2.rpow_const (Or.inr (by norm_num)))

/-- Borel–Carathéodory bound for `f'/f` on the quarter disc of a zero-free disc. -/
private lemma norm_logDeriv_le_of_ball :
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

/-- `L'/L` is bounded on `Re s ≥ 2`, uniformly in the character. -/
private lemma norm_logDeriv_right {r : ℕ} [NeZero r] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ψ : DirichletCharacter ℂ r) (s : ℂ), 2 ≤ s.re →
      ‖deriv (DirichletCharacter.LFunction ψ) s / DirichletCharacter.LFunction ψ s‖ ≤ C := by
  obtain ⟨Λc, hΛc⟩ : ∃ f : ℕ → ℂ, f = fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) :=
    ⟨_, rfl⟩
  have hsum : LSeriesSummable Λc 2 := by
    rw [hΛc]
    exact ArithmeticFunction.LSeriesSummable_vonMangoldt (s := 2) (by norm_num)
  refine ⟨∑' n, ‖LSeries.term Λc 2 n‖, tsum_nonneg fun _ => norm_nonneg _, fun ψ s hs => ?_⟩
  have h := Selberg.dirichlet_LFunction_log_deriv_eq_LSeries ψ (s := s) (by linarith)
  have e : deriv (DirichletCharacter.LFunction ψ) s / DirichletCharacter.LFunction ψ s =
      -LSeries (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ) * ψ (n : ZMod r)) s := by
    rw [← h, neg_div, neg_neg]
  rw [e, norm_neg]
  have hb : ∀ n : ℕ,
      ‖LSeries.term (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ) * ψ (n : ZMod r)) s n‖ ≤
        ‖LSeries.term Λc 2 n‖ := by
    intro n
    refine le_trans (LSeries.norm_term_le (g := Λc) s ?_)
      (LSeries.norm_term_le_of_re_le_re Λc (s := 2) (s' := s) (by simpa using hs) n)
    rw [hΛc]
    simp only [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (DirichletCharacter.norm_le_one ψ _)
  have hsn : Summable (fun n : ℕ =>
      ‖LSeries.term (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ) * ψ (n : ZMod r)) s n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hsum.norm
  exact le_trans (norm_tsum_le_tsum_norm hsn) (tsum_le_tsum hb hsn hsum.norm)

/-- Main theorem of card `M04B1E`. -/
theorem vk_dirichlet_log_deriv (r : ℕ) [NeZero r] : VKDirichletLogDerivStatement r := by
  obtain ⟨⟨A, B, hA, hB, hgrow⟩, ⟨A', hA', K, hstrip⟩⟩ := vk_dirichlet_growth r
  obtain ⟨cD, hcD, hzf⟩ := vk_dirichlet_zero_free_region r
  obtain ⟨Cbc, hCbc, hbc⟩ := norm_logDeriv_le_of_ball
  obtain ⟨C2, hC2, hright⟩ := norm_logDeriv_right (r := r)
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
  have hΔT1 : 1 ≤ vkDelta T1 := one_le_vkDelta (by linarith)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = min (min (cD / 14) (cD / vkDelta T1)) (1 / 16) := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hc]
    exact lt_min (lt_min (by positivity) (div_pos hcD (by linarith))) (by norm_num)
  have hc16 : c ≤ 1 / 16 := hc ▸ min_le_right _ _
  have hc14 : c ≤ cD / 14 := hc ▸ le_trans (min_le_left _ _) (min_le_left _ _)
  have hcT : c ≤ cD / vkDelta T1 := hc ▸ le_trans (min_le_left _ _) (min_le_right _ _)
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
  obtain ⟨C3, hC3, hcpt⟩ : ∃ C3 : ℝ, 0 ≤ C3 ∧ ∀ (ψ : DirichletCharacter ℂ r) (s : ℂ),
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
    have hfin : ∀ ψ : DirichletCharacter ℂ r, ∃ C : ℝ, ∀ s ∈ S,
        ‖deriv (DirichletCharacter.LFunction ψ) s / DirichletCharacter.LFunction ψ s‖ ≤ C := by
      intro ψ
      have hU : IsOpen {z : ℂ | z ≠ 1} := isOpen_ne
      have han : AnalyticOnNhd ℂ (DirichletCharacter.LFunction ψ) {z : ℂ | z ≠ 1} :=
        (Complex.analyticOnNhd_iff_differentiableOn hU).mpr fun z hz =>
          (DirichletCharacter.differentiableAt_LFunction ψ z (Or.inl hz)).differentiableWithinAt
      have hsub : S ⊆ {z : ℂ | z ≠ 1} := fun s hs => hne1 s hs
      refine hScpt.exists_bound_of_continuousOn
        ((han.deriv.continuousOn.mono hsub).div (han.continuousOn.mono hsub) ?_)
      intro s hs
      have hs' := hs
      rw [hS] at hs'
      obtain ⟨h1, h2, h3, h4⟩ := hs'
      refine hzf ψ s h1 ?_ (by linarith)
      have hm : vkDelta |s.im| ≤ vkDelta T1 := vkDelta_mono h1 h2
      have hp : 1 ≤ vkDelta |s.im| := one_le_vkDelta h1
      have h6 : c ≤ cD / vkDelta |s.im| :=
        le_trans hcT (div_le_div_of_nonneg_left hcD.le (by linarith) hm)
      change 1 - cD / vkDelta |s.im| ≤ s.re
      linarith
    choose Cf hCf using hfin
    have hCfb : ∀ ψ, Cf ψ ≤ ∑ χ : DirichletCharacter ℂ r, |Cf χ| := fun ψ =>
      le_trans (le_abs_self _)
        (Finset.single_le_sum (f := fun χ => |Cf χ|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ ψ))
    refine ⟨∑ χ : DirichletCharacter ℂ r, |Cf χ|,
      Finset.sum_nonneg fun _ _ => abs_nonneg _, fun ψ s h1 h2 h3 h4 => ?_⟩
    refine le_trans (hCf ψ s ?_) (hCfb ψ)
    rw [hS]
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨C4, hC4⟩ : ∃ C4 : ℝ, C4 = Cbc * K0 / (8 * c) := ⟨_, rfl⟩
  have hC40 : 0 ≤ C4 := by rw [hC4]; positivity
  refine ⟨c, C2 + C3 + C4 + 1, hc0, by positivity, 2, fun ψ s ht hre hre3 => ?_⟩
  have hlog2 : 1 ≤ Real.log (|s.im| + 2) := by
    have h := two_le_log (t := |s.im| + 2) (by linarith)
    linarith
  have hsq : 1 ≤ (Real.log (|s.im| + 2)) ^ 2 := one_le_pow₀ hlog2
  have hsq0 : 0 ≤ (Real.log (|s.im| + 2)) ^ 2 := by positivity
  have hconst : ∀ D : ℝ, 0 ≤ D → D ≤ C2 + C3 + C4 + 1 →
      D ≤ (C2 + C3 + C4 + 1) * (Real.log (|s.im| + 2)) ^ 2 := fun D _ hD =>
    le_trans hD (le_mul_of_one_le_right (by positivity) hsq)
  by_cases h2 : 2 ≤ s.re
  · exact le_trans (hright ψ s h2) (hconst C2 hC2 (by linarith))
  push_neg at h2
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = |s.im| := ⟨_, rfl⟩
  have ht' : 10 ≤ T := hT ▸ ht
  have hΔ1 : 1 ≤ vkDelta T := one_le_vkDelta ht'
  have hΔ0 : 0 < vkDelta T := by linarith
  have hre' : 1 - c / vkDelta T ≤ s.re := by rw [hT]; exact hre
  have hcΔ : c / vkDelta T ≤ c := div_le_self hc0.le hΔ1
  by_cases hTs : T ≤ T1
  · exact le_trans (hcpt ψ s ht (hT ▸ hTs) (by linarith) h2.le) (hconst C3 hC3 (by linarith))
  push_neg at hTs
  -- large heights
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log T := ⟨_, rfl⟩
  obtain ⟨LL, hLL⟩ : ∃ LL : ℝ, LL = Real.log L := ⟨_, rfl⟩
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : ℝ, Δ = vkDelta T := ⟨_, rfl⟩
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
  -- geometry of the disc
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
    change 1 - cD / vkDelta |z.im| ≤ z.re
    have hΔz : vkDelta |z.im| ≤ 2 * Δ := by
      have hlz : Real.log |z.im| ≤ 2 * L := by
        have h6 : Real.log |z.im| ≤ Real.log (2 * T) :=
          Real.log_le_log (by linarith) (by linarith)
        rw [Real.log_mul (by norm_num) hT0.ne', ← hL] at h6
        have h7 := Real.log_two_lt_d9
        linarith
      have hlz2 := two_le_log hz10
      have hllz : Real.log (Real.log |z.im|) ≤ 2 * LL := by
        have h6 : Real.log (Real.log |z.im|) ≤ Real.log (2 * L) :=
          Real.log_le_log (by linarith) hlz
        rw [Real.log_mul (by norm_num) hL0.ne', ← hLL] at h6
        have h7 := Real.log_two_lt_d9
        linarith
      have hllz0 := half_le_loglog hz10
      calc vkDelta |z.im| ≤ (2 * L) ^ ((2 : ℝ) / 3) * (2 * LL) ^ ((1 : ℝ) / 3) :=
            mul_le_mul (Real.rpow_le_rpow (by linarith) hlz (by norm_num))
              (Real.rpow_le_rpow (by linarith) hllz (by norm_num))
              (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)
        _ = 2 * Δ := by
            rw [Real.mul_rpow (by norm_num) hL0.le, Real.mul_rpow (by norm_num) hLL0.le, hΔeq]
            have e : (2 : ℝ) ^ ((2 : ℝ) / 3) * 2 ^ ((1 : ℝ) / 3) = 2 := by
              rw [← Real.rpow_add (by norm_num)]
              norm_num
            linear_combination (L ^ ((2 : ℝ) / 3) * LL ^ ((1 : ℝ) / 3)) * e
    have hΔz1 : 1 ≤ vkDelta |z.im| := one_le_vkDelta hz10
    have h7 : 7 * δ ≤ cD / vkDelta |z.im| := by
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

end ErdosDiscrepancy.Impl.BorweinChoiCoons.PrimeSums
