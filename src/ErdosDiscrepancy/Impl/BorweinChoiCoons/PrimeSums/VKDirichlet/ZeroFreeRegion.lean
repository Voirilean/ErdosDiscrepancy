import Mathlib
import ErdosDiscrepancy.Impl.BorweinChoiCoons.PrimeSums.VKDirichlet.DirichletGrowth
import SelbergSieve.Impl.GreenTao.ChenCount.SiftedLower.BFI.SiegelWalfisz.ZeroFreeRegion.Main

set_option maxHeartbeats 1600000

noncomputable section

open scoped BigOperators Classical
open Complex Filter Topology

namespace ErdosDiscrepancy.Impl.BorweinChoiCoons.PrimeSums

/-! # Vinogradov–Korobov zero-free region for Dirichlet L-functions

Formalization of card `M04B1D` (qualitative form of Khale arXiv:2210.06457 Theorem 1.1 and
Ford arXiv:1910.08205 Theorem 1).

Only the qualitative (constant absorbing) form is needed, so the proof follows Titchmarsh,
Theorem 3.10: on the disc of radius `θ = (log log T / log T) ^ (2/3)` the bounds of card
`M04B1C` give `log |L| = O(log log T)`; Landau's lemma and the `3-4-1` inequality then exclude
zeros with `1 - β ≪ θ / log log T`. Bounded heights are covered by the classical region.
-/

/-- Vinogradov–Korobov zero-free region for the Dirichlet L-functions modulo `r`. -/
def VKDirichletZeroFreeStatement (r : ℕ) [NeZero r] : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (ψ : DirichletCharacter ℂ r) (s : ℂ),
    10 ≤ |s.im| →
      1 - c / ((Real.log |s.im|) ^ ((2 : ℝ) / 3) *
        (Real.log (Real.log |s.im|)) ^ ((1 : ℝ) / 3)) ≤ s.re →
      s.re ≤ 3 → DirichletCharacter.LFunction ψ s ≠ 0

/-- `-ζ'/ζ (σ) ≤ 1/(σ - 1) + C` on `(1, 2]`. -/
private lemma neg_logDeriv_zeta_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
      (-(deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ))).re ≤ (σ - 1)⁻¹ + C := by
  have hd := Selberg.ZeroFreeRegion.differentiable_zetaFactor
  have han : AnalyticOnNhd ℂ Selberg.ZeroFreeRegion.zetaFactor Set.univ :=
    (Complex.analyticOnNhd_iff_differentiableOn isOpen_univ).mpr hd.differentiableOn
  have hne1 : ∀ x : ℝ, 1 < x → (x : ℂ) ≠ 1 := by
    intro x hx h
    have h' := congrArg Complex.re h
    rw [Complex.ofReal_re, Complex.one_re] at h'
    linarith
  have hne : ∀ x ∈ Set.Icc (1 : ℝ) 2, Selberg.ZeroFreeRegion.zetaFactor (x : ℂ) ≠ 0 := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with h | h
    · rw [← h, Complex.ofReal_one, Selberg.ZeroFreeRegion.zetaFactor_one]
      exact one_ne_zero
    · rw [Selberg.ZeroFreeRegion.zetaFactor_apply_of_ne (hne1 x h)]
      exact mul_ne_zero (sub_ne_zero.mpr (hne1 x h))
        (riemannZeta_ne_zero_of_one_lt_re (by rwa [Complex.ofReal_re]))
  have hcont : ContinuousOn (fun x : ℝ => deriv Selberg.ZeroFreeRegion.zetaFactor (x : ℂ) /
      Selberg.ZeroFreeRegion.zetaFactor (x : ℂ)) (Set.Icc 1 2) := by
    refine ContinuousOn.div ?_ ?_ hne
    · exact han.deriv.continuousOn.comp Complex.continuous_ofReal.continuousOn
        (Set.mapsTo_univ _ _)
    · exact (hd.continuous.comp Complex.continuous_ofReal).continuousOn
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max C 0, le_max_right _ _, fun σ h1 h2 => ?_⟩
  have hζ : riemannZeta (σ : ℂ) ≠ 0 :=
    riemannZeta_ne_zero_of_one_lt_re (by rwa [Complex.ofReal_re])
  have h := Selberg.ZeroFreeRegion.zetaFactor_logDeriv (hne1 σ h1) hζ
  have e : -(deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)) =
      (((σ - 1)⁻¹ : ℝ) : ℂ) - deriv Selberg.ZeroFreeRegion.zetaFactor (σ : ℂ) /
        Selberg.ZeroFreeRegion.zetaFactor (σ : ℂ) := by
    rw [h, Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  rw [e, Complex.sub_re, Complex.ofReal_re]
  have hb := hC σ ⟨h1.le, h2⟩
  have hre := Complex.abs_re_le_abs (deriv Selberg.ZeroFreeRegion.zetaFactor (σ : ℂ) /
    Selberg.ZeroFreeRegion.zetaFactor (σ : ℂ))
  rw [← Complex.norm_eq_abs] at hre
  have h3 := (abs_le.mp (le_trans hre hb)).1
  linarith [le_max_left C 0]

/-- Upper bound for `L(·, χ)` on the region to the right of `1 - θ` at height about `T`. -/
private lemma norm_LFunction_disc {r : ℕ} [NeZero r] {A B A' : ℝ} {K : ℕ} (hA : 0 < A)
    (hB : 0 < B) (hA' : 0 < A')
    (hgrow : ∀ (ψ : DirichletCharacter ℂ r) (s : ℂ),
      (1 / 2 : ℝ) ≤ s.re → s.re ≤ 1 → 3 ≤ |s.im| →
        ‖DirichletCharacter.LFunction ψ s‖ ≤
          A * |s.im| ^ (B * (1 - s.re) ^ ((3 : ℝ) / 2)) * (Real.log |s.im|) ^ ((2 : ℝ) / 3))
    (hstrip : ∀ (ψ : DirichletCharacter ℂ r) (s : ℂ),
      1 ≤ s.re → s.re ≤ 3 → 3 ≤ |s.im| →
        ‖DirichletCharacter.LFunction ψ s‖ ≤ A' * (Real.log (|s.im| + 2)) ^ K)
    {T L LL θ : ℝ} (hT : 4 ≤ T) (hL : L = Real.log T) (hL1 : 1 ≤ L) (hLL : LL = Real.log L)
    (hLL0 : 0 ≤ LL) (hθ : θ = (LL / L) ^ ((2 : ℝ) / 3)) (hθ2 : θ ≤ 1 / 2)
    (χ : DirichletCharacter ℂ r) (z : ℂ) (hz1 : 1 - θ ≤ z.re) (hz3 : z.re ≤ 3)
    (him1 : T - 1 ≤ |z.im|) (him2 : |z.im| ≤ 2 * T + 1) :
    ‖DirichletCharacter.LFunction χ z‖ ≤
      (2 * A + A' * 2 ^ K + 1) * L ^ (⌈2 * B⌉₊ + 1 + K) := by
  have hL0 : 0 < L := by linarith
  have h3 : 3 ≤ |z.im| := by linarith
  have hsq : |z.im| + 2 ≤ T ^ 2 := by nlinarith
  have hlog : Real.log (|z.im| + 2) ≤ 2 * L := by
    calc Real.log (|z.im| + 2) ≤ Real.log (T ^ 2) := Real.log_le_log (by positivity) hsq
      _ = 2 * L := by rw [Real.log_pow, hL]; norm_num
  have hpowpos : 0 ≤ L ^ (⌈2 * B⌉₊ + 1 + K) := by positivity
  by_cases hz : z.re ≤ 1
  · have h := hgrow χ z (by linarith) hz h3
    have hlogz : Real.log |z.im| ≤ 2 * L :=
      le_trans (Real.log_le_log (by linarith) (by linarith)) hlog
    have hlogz0 : 0 ≤ Real.log |z.im| := Real.log_nonneg (by linarith)
    have hpow : (1 - z.re) ^ ((3 : ℝ) / 2) ≤ LL / L := by
      calc (1 - z.re) ^ ((3 : ℝ) / 2) ≤ θ ^ ((3 : ℝ) / 2) :=
            Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
        _ = LL / L := by
            rw [hθ, ← Real.rpow_mul (div_nonneg hLL0 hL0.le)]
            norm_num
    have hexp : |z.im| ^ (B * (1 - z.re) ^ ((3 : ℝ) / 2)) ≤ L ^ (2 * B) := by
      rw [Real.rpow_def_of_pos (by linarith), Real.rpow_def_of_pos hL0]
      apply Real.exp_le_exp.mpr
      calc Real.log |z.im| * (B * (1 - z.re) ^ ((3 : ℝ) / 2))
          ≤ (2 * L) * (B * (LL / L)) :=
            mul_le_mul hlogz (mul_le_mul_of_nonneg_left hpow hB.le)
              (mul_nonneg hB.le (Real.rpow_nonneg (by linarith) _)) (by linarith)
        _ = Real.log L * (2 * B) := by rw [← hLL]; field_simp; ring
    have hexp2 : L ^ (2 * B) ≤ L ^ (⌈2 * B⌉₊) := by
      rw [← Real.rpow_natCast L]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (Nat.le_ceil _)
    have hlog23 : (Real.log |z.im|) ^ ((2 : ℝ) / 3) ≤ 2 * L := by
      calc (Real.log |z.im|) ^ ((2 : ℝ) / 3) ≤ (2 * L) ^ ((2 : ℝ) / 3) :=
            Real.rpow_le_rpow hlogz0 hlogz (by norm_num)
        _ ≤ (2 * L) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = 2 * L := Real.rpow_one _
    refine le_trans h ?_
    calc A * |z.im| ^ (B * (1 - z.re) ^ ((3 : ℝ) / 2)) * (Real.log |z.im|) ^ ((2 : ℝ) / 3)
        ≤ A * L ^ (⌈2 * B⌉₊) * (2 * L) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (le_trans hexp hexp2) hA.le) hlog23
            (Real.rpow_nonneg hlogz0 _) (by positivity)
      _ = 2 * A * L ^ (⌈2 * B⌉₊ + 1) := by rw [pow_succ]; ring
      _ ≤ 2 * A * L ^ (⌈2 * B⌉₊ + 1 + K) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (Nat.le_add_right _ _))
            (by positivity)
      _ ≤ (2 * A + A' * 2 ^ K + 1) * L ^ (⌈2 * B⌉₊ + 1 + K) := by
          apply mul_le_mul_of_nonneg_right _ hpowpos
          have : (0 : ℝ) ≤ A' * 2 ^ K := by positivity
          linarith
  · push_neg at hz
    have h := hstrip χ z hz.le hz3 h3
    have hlog0 : 0 ≤ Real.log (|z.im| + 2) := Real.log_nonneg (by linarith [abs_nonneg z.im])
    refine le_trans h ?_
    calc A' * (Real.log (|z.im| + 2)) ^ K ≤ A' * (2 * L) ^ K :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog0 hlog K) hA'.le
      _ = A' * 2 ^ K * L ^ K := by rw [mul_pow]; ring
      _ ≤ A' * 2 ^ K * L ^ (⌈2 * B⌉₊ + 1 + K) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (by omega)) (by positivity)
      _ ≤ (2 * A + A' * 2 ^ K + 1) * L ^ (⌈2 * B⌉₊ + 1 + K) := by
          apply mul_le_mul_of_nonneg_right _ hpowpos
          linarith

/-- Landau's lemma for `L(·, χ)` on the disc of radius `θ` around `1 + δ + i τ`. -/
private lemma landau_disc {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r) {θ δ τ P M : ℝ}
    (hθ0 : 0 < θ) (hθ2 : θ ≤ 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hτ : 10 ≤ |τ|)
    (hb : ∀ z ∈ Metric.closedBall (((1 + δ : ℝ) : ℂ) + (τ : ℂ) * I) θ,
      ‖DirichletCharacter.LFunction χ z‖ ≤ P)
    (hM : 1 ≤ M) (hPM : P * (2 / δ) ≤ M) (Z : Finset ℂ)
    (hZ : ∀ ρ ∈ Z, ρ ∈ Metric.closedBall (((1 + δ : ℝ) : ℂ) + (τ : ℂ) * I) (θ / 2) ∧
      DirichletCharacter.LFunction χ ρ = 0) :
    (-(deriv (DirichletCharacter.LFunction χ) (((1 + δ : ℝ) : ℂ) + (τ : ℂ) * I) /
        DirichletCharacter.LFunction χ (((1 + δ : ℝ) : ℂ) + (τ : ℂ) * I))).re ≤
      (4 * Real.log M + (Z.card : ℝ) / 2) / θ -
        ∑ ρ ∈ Z, ((((1 + δ : ℝ) : ℂ) + (τ : ℂ) * I - ρ)⁻¹).re := by
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℂ, s₀ = ((1 + δ : ℝ) : ℂ) + (τ : ℂ) * I := ⟨_, rfl⟩
  rw [← hs₀] at hb hZ ⊢
  have hre : s₀.re = 1 + δ := by simp [hs₀]
  have him : s₀.im = τ := by simp [hs₀]
  have hgt : 1 < s₀.re := by rw [hre]; linarith
  have hf0 : DirichletCharacter.LFunction χ s₀ ≠ 0 :=
    Selberg.ZeroFreeRegion.LFunction_ne_zero_of_one_lt_re χ hgt
  have hdiff : DifferentiableOn ℂ (DirichletCharacter.LFunction χ) (Metric.ball s₀ 1) := by
    intro z hz
    have hz1 : z ≠ 1 := by
      intro h
      have hd : ‖z - s₀‖ < 1 := by rwa [Metric.mem_ball, dist_eq_norm] at hz
      have h' := Complex.abs_im_le_abs (z - s₀)
      rw [← Complex.norm_eq_abs, Complex.sub_im, h, Complex.one_im, him, zero_sub,
        abs_neg] at h'
      rw [h] at hd
      linarith
    exact (DirichletCharacter.differentiableAt_LFunction χ z (Or.inl hz1)).differentiableWithinAt
  have hbot : 1 ≤ (2 / δ) * ‖DirichletCharacter.LFunction χ s₀‖ := by
    have h1 := Selberg.ZeroFreeRegion.norm_inv_LFunction_le χ hgt
    rw [hre, norm_inv] at h1
    have h2 : 1 + 1 / (1 + δ - 1) ≤ 2 / δ := by
      have h3 : (1 : ℝ) ≤ 1 / δ := by rw [one_le_div hδ0]; exact hδ1
      have h4 : 1 / δ + 1 / δ = 2 / δ := by ring
      rw [add_sub_cancel_left]
      linarith
    have hpos : 0 < ‖DirichletCharacter.LFunction χ s₀‖ := norm_pos_iff.mpr hf0
    have h5 := mul_le_mul_of_nonneg_right (le_trans h1 h2) hpos.le
    rwa [inv_mul_cancel₀ hpos.ne'] at h5
  have hbound : ∀ z ∈ Metric.closedBall s₀ θ,
      ‖DirichletCharacter.LFunction χ z‖ ≤ M * ‖DirichletCharacter.LFunction χ s₀‖ := by
    intro z hz
    have hP0 : 0 ≤ P := le_trans (norm_nonneg _) (hb z hz)
    calc ‖DirichletCharacter.LFunction χ z‖ ≤ P := hb z hz
      _ ≤ P * ((2 / δ) * ‖DirichletCharacter.LFunction χ s₀‖) := le_mul_of_one_le_right hP0 hbot
      _ = (P * (2 / δ)) * ‖DirichletCharacter.LFunction χ s₀‖ := by ring
      _ ≤ M * ‖DirichletCharacter.LFunction χ s₀‖ :=
          mul_le_mul_of_nonneg_right hPM (norm_nonneg _)
  have h := Selberg.ZeroFreeRegion.landau_logDeriv_bound (R := θ) (R' := 1) (M := M) hθ0
    (by linarith) hM hdiff hf0 hbound
    (fun z _ hz => Selberg.ZeroFreeRegion.LFunction_ne_zero_of_one_lt_re χ (lt_trans hgt hz))
    Z hZ
  rw [Complex.neg_re]
  exact h

/-- Main theorem of card `M04B1D`: the Vinogradov–Korobov zero-free region. -/
theorem vk_dirichlet_zero_free_region (r : ℕ) [NeZero r] : VKDirichletZeroFreeStatement r := by
  obtain ⟨⟨A, B, hA, hB, hgrow⟩, ⟨A', hA', K, hstrip⟩⟩ := vk_dirichlet_growth r
  obtain ⟨C0, hC0, hzeta⟩ := neg_logDeriv_zeta_le
  obtain ⟨c₀, hc₀, _, hclass⟩ := Selberg.dirichlet_LFunction_classical_zero_free
  obtain ⟨C1, hC1⟩ : ∃ C1 : ℝ, C1 = 2 * A + A' * 2 ^ K + 1 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈2 * B⌉₊ + 1 + K := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 1 / (4 * (20 * ((m : ℝ) + 2) + 2)) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = max 8 (max (4 * C0) (Real.log (2 * C1 / a))) := ⟨_, rfl⟩
  obtain ⟨T0, hT0⟩ : ∃ T0 : ℝ, T0 = Real.exp (Real.exp N) := ⟨_, rfl⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = Real.log ((r : ℝ) * (T0 + 2) + 2) := ⟨_, rfl⟩
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne r)
  have hT00 : 0 < T0 := hT0 ▸ Real.exp_pos _
  have hΛ0 : 0 < Λ := by
    rw [hΛ]
    apply Real.log_pos
    have : (0 : ℝ) ≤ (r : ℝ) * (T0 + 2) := by positivity
    linarith
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
  have ha0 : 0 < a := by rw [ha]; positivity
  have ha4 : a ≤ 1 / 4 := by
    rw [ha, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have haid : (20 * ((m : ℝ) + 2) + 2) * a = 1 / 4 := by
    have h : (20 * ((m : ℝ) + 2) + 2) ≠ 0 := by positivity
    rw [ha]
    field_simp
    ring
  have hC11 : 1 ≤ C1 := by
    have h1 : (0 : ℝ) ≤ A' * 2 ^ K := by positivity
    rw [hC1]
    linarith
  refine ⟨min (a / 10) (c₀ / Λ), lt_min (by positivity) (div_pos hc₀ hΛ0),
    fun ψ s ht hre hre3 => ?_⟩
  by_cases h1 : 1 < s.re
  · exact Selberg.ZeroFreeRegion.LFunction_ne_zero_of_one_lt_re ψ h1
  push_neg at h1
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = |s.im| := ⟨_, rfl⟩
  rw [← hT] at ht hre
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log T := ⟨_, rfl⟩
  obtain ⟨LL, hLL⟩ : ∃ LL : ℝ, LL = Real.log L := ⟨_, rfl⟩
  rw [← hL, ← hLL] at hre
  have hT0' : 0 < T := by linarith
  have hL2 : 2 ≤ L := by
    have he : Real.exp 2 ≤ 10 := by
      have h := Real.exp_one_lt_d9
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [h2]
      nlinarith [Real.exp_pos 1]
    rw [hL]
    exact (Real.le_log_iff_exp_le hT0').mpr (le_trans he ht)
  have hL0 : 0 < L := by linarith
  have hLLhalf : 1 / 2 ≤ LL := by
    have h2 := Real.log_two_gt_d9
    have h3 : Real.log 2 ≤ Real.log L := Real.log_le_log (by norm_num) hL2
    rw [hLL]
    linarith
  have hLL0 : 0 < LL := by linarith
  have hP1 : 1 ≤ L ^ ((2 : ℝ) / 3) * LL ^ ((1 : ℝ) / 3) := by
    have e : L ^ ((2 : ℝ) / 3) = (L ^ 2) ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_natCast L 2, ← Real.rpow_mul hL0.le]
      norm_num
    rw [e, ← Real.mul_rpow (by positivity) hLL0.le]
    refine Real.one_le_rpow ?_ (by norm_num)
    have h4 : (2 : ℝ) * 2 ≤ L * L := mul_le_mul hL2 hL2 (by norm_num) hL0.le
    have h5 : (4 : ℝ) * (1 / 2) ≤ L ^ 2 * LL :=
      mul_le_mul (by rw [sq]; linarith) hLLhalf (by norm_num) (sq_nonneg _)
    linarith
  have hP0 : 0 < L ^ ((2 : ℝ) / 3) * LL ^ ((1 : ℝ) / 3) := by linarith
  by_cases hTs : T ≤ T0
  · refine hclass r ψ s ?_ (Or.inr (Or.inl ?_))
    · refine le_trans ?_ hre
      have hlogpos : 0 < Real.log ((r : ℝ) * (|s.im| + 2) + 2) := by
        apply Real.log_pos
        have : (0 : ℝ) ≤ (r : ℝ) * (|s.im| + 2) := by positivity
        linarith
      have hlogle : Real.log ((r : ℝ) * (|s.im| + 2) + 2) ≤ Λ := by
        rw [hΛ]
        refine Real.log_le_log (by positivity) ?_
        have h6 : (r : ℝ) * (|s.im| + 2) ≤ (r : ℝ) * (T0 + 2) :=
          mul_le_mul_of_nonneg_left (by rw [← hT]; linarith) (by linarith)
        linarith
      have h7 : min (a / 10) (c₀ / Λ) / (L ^ ((2 : ℝ) / 3) * LL ^ ((1 : ℝ) / 3)) ≤
          c₀ / Real.log ((r : ℝ) * (|s.im| + 2) + 2) := by
        refine le_trans (div_le_self (le_min (by positivity) (div_pos hc₀ hΛ0).le) hP1) ?_
        refine le_trans (min_le_right _ _) ?_
        exact div_le_div_of_nonneg_left hc₀.le hlogpos hlogle
      linarith
    · intro h
      rw [h, abs_zero] at hT
      linarith
  · push_neg at hTs
    intro hzero
    have hexpN : Real.exp N ≤ L := by
      rw [hL]
      exact (Real.le_log_iff_exp_le hT0').mpr (by rw [← hT0]; exact hTs.le)
    have hNLL : N ≤ LL := by
      rw [hLL]
      exact (Real.le_log_iff_exp_le hL0).mpr hexpN
    have hLL8 : 8 ≤ LL := le_trans (hN ▸ le_max_left _ _) hNLL
    have hLLC : 4 * C0 ≤ LL :=
      le_trans (hN ▸ le_trans (le_max_left _ _) (le_max_right _ _)) hNLL
    have hLLlog : Real.log (2 * C1 / a) ≤ LL :=
      le_trans (hN ▸ le_trans (le_max_right _ _) (le_max_right _ _)) hNLL
    have hLexp : Real.exp LL = L := by rw [hLL, Real.exp_log hL0]
    have h4LL : 4 * LL ≤ L := by
      have h := Real.quadratic_le_exp_of_nonneg hLL0.le
      rw [hLexp] at h
      have h8 : 8 * LL ≤ LL * LL := mul_le_mul_of_nonneg_right hLL8 hLL0.le
      rw [sq] at h
      linarith
    have hLLL : LL ≤ L := by linarith
    have hL1 : 1 ≤ L := by linarith
    have hT4 : 4 ≤ T := by linarith
    obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = (LL / L) ^ ((2 : ℝ) / 3) := ⟨_, rfl⟩
    have hratio : LL / L ≤ 1 / 4 := by
      rw [div_le_iff₀ hL0]
      linarith
    have hratio0 : 0 < LL / L := div_pos hLL0 hL0
    have hθ0 : 0 < θ := hθ ▸ Real.rpow_pos_of_pos hratio0 _
    have hθ2 : θ ≤ 1 / 2 := by
      have e : ((1 : ℝ) / 4) ^ ((1 : ℝ) / 2) = 1 / 2 := by
        rw [← Real.sqrt_eq_rpow, show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      rw [hθ, ← e]
      refine le_trans (Real.rpow_le_rpow hratio0.le hratio (by norm_num)) ?_
      exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = a * θ / LL := ⟨_, rfl⟩
    have hδ0 : 0 < δ := by rw [hδ]; positivity
    have hδLL : δ * LL = a * θ := by rw [hδ]; field_simp
    have haθ : a * θ ≤ 1 / 4 * (1 / 2) := mul_le_mul ha4 hθ2 hθ0.le (by norm_num)
    have hδ8 : δ * 8 ≤ a * θ := by
      rw [← hδLL]
      exact mul_le_mul_of_nonneg_left hLL8 hδ0.le
    have hδθ : δ * 32 ≤ θ := by
      have h9 : a * θ ≤ 1 / 4 * θ := mul_le_mul_of_nonneg_right ha4 hθ0.le
      linarith
    have hδ1 : δ ≤ 1 := by linarith
    have hδP : δ = a / (L ^ ((2 : ℝ) / 3) * LL ^ ((1 : ℝ) / 3)) := by
      have e : LL ^ ((2 : ℝ) / 3) * LL ^ ((1 : ℝ) / 3) = LL := by
        rw [← Real.rpow_add hLL0]
        norm_num
      have h23 : 0 < L ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hL0 _
      have h13 : 0 < LL ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hLL0 _
      rw [hδ, hθ, Real.div_rpow hLL0.le hL0.le, div_eq_div_iff hLL0.ne' (by positivity)]
      field_simp
      linear_combination (a * L ^ ((2 : ℝ) / 3)) * e
    have hβ : 1 - s.re ≤ δ / 10 := by
      have h10 : min (a / 10) (c₀ / Λ) / (L ^ ((2 : ℝ) / 3) * LL ^ ((1 : ℝ) / 3)) ≤ δ / 10 := by
        refine le_trans (div_le_div_of_nonneg_right (min_le_left _ _) hP0.le) (le_of_eq ?_)
        rw [hδP]
        ring
      linarith
    obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 2 * C1 / a * L ^ (m + 1) := ⟨_, rfl⟩
    have hCa : 1 ≤ 2 * C1 / a := by
      rw [one_le_div ha0]
      linarith
    have hM1 : 1 ≤ M := by
      rw [hM]
      exact one_le_mul_of_one_le_of_one_le hCa (one_le_pow₀ hL1)
    have hPM : C1 * L ^ m * (2 / δ) ≤ M := by
      have h11 : 2 / δ ≤ 2 * L / a := by
        have h12 : L ^ ((2 : ℝ) / 3) * LL ^ ((1 : ℝ) / 3) ≤ L := by
          calc L ^ ((2 : ℝ) / 3) * LL ^ ((1 : ℝ) / 3)
              ≤ L ^ ((2 : ℝ) / 3) * L ^ ((1 : ℝ) / 3) :=
                mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hLL0.le hLLL (by norm_num))
                  (Real.rpow_nonneg hL0.le _)
            _ = L := by rw [← Real.rpow_add hL0]; norm_num
        have e : 2 / δ = 2 * (L ^ ((2 : ℝ) / 3) * LL ^ ((1 : ℝ) / 3)) / a := by
          rw [hδP, div_div_eq_mul_div]
        rw [e]
        exact div_le_div_of_nonneg_right (by linarith) ha0.le
      refine le_trans (mul_le_mul_of_nonneg_left h11 (by positivity)) (le_of_eq ?_)
      rw [hM, pow_succ]
      ring
    have hlogM : Real.log M ≤ ((m : ℝ) + 2) * LL := by
      have h13 : Real.log M = Real.log (2 * C1 / a) + ((m : ℝ) + 1) * LL := by
        rw [hM, Real.log_mul (by positivity) (by positivity), Real.log_pow, ← hLL]
        push_cast
        ring
      rw [h13]
      linarith
    have hlogM0 : 0 ≤ Real.log M := Real.log_nonneg hM1
    have hdisc : ∀ (χ : DirichletCharacter ℂ r) (τ : ℝ), T ≤ |τ| → |τ| ≤ 2 * T →
        ∀ z ∈ Metric.closedBall (((1 + δ : ℝ) : ℂ) + (τ : ℂ) * I) θ,
          ‖DirichletCharacter.LFunction χ z‖ ≤ C1 * L ^ m := by
      intro χ τ hτ1 hτ2 z hz
      have hd : ‖z - (((1 + δ : ℝ) : ℂ) + (τ : ℂ) * I)‖ ≤ θ := by
        rwa [Metric.mem_closedBall, dist_eq_norm] at hz
      have hre' : |z.re - (1 + δ)| ≤ θ := by
        have h0 := Complex.abs_re_le_abs (z - (((1 + δ : ℝ) : ℂ) + (τ : ℂ) * I))
        rw [← Complex.norm_eq_abs] at h0
        have h := le_trans h0 hd
        have e : (z - (((1 + δ : ℝ) : ℂ) + (τ : ℂ) * I)).re = z.re - (1 + δ) := by simp
        rwa [e] at h
      have him' : |z.im - τ| ≤ θ := by
        have h0 := Complex.abs_im_le_abs (z - (((1 + δ : ℝ) : ℂ) + (τ : ℂ) * I))
        rw [← Complex.norm_eq_abs] at h0
        have h := le_trans h0 hd
        have e : (z - (((1 + δ : ℝ) : ℂ) + (τ : ℂ) * I)).im = z.im - τ := by simp
        rwa [e] at h
      have ha1 := abs_sub_abs_le_abs_sub τ z.im
      have ha2 := abs_sub_abs_le_abs_sub z.im τ
      rw [abs_sub_comm] at ha1
      rw [hC1, hm]
      refine norm_LFunction_disc hA hB hA' hgrow hstrip hT4 hL hL1 hLL hLL0.le hθ hθ2 χ z
        ?_ ?_ ?_ ?_
      · linarith [(abs_le.mp hre').1]
      · linarith [(abs_le.mp hre').2]
      · linarith
      · linarith
    have h341 := Selberg.ZeroFreeRegion.three_four_one_complex ψ
      (σ := 1 + δ) (by linarith) s.im
    have h0 := hzeta (1 + δ) (by linarith) (by linarith)
    rw [add_sub_cancel_left] at h0
    have h2s : |2 * s.im| = 2 * T := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), hT]
    have hz1 := landau_disc ψ (τ := s.im) (M := M) hθ0 hθ2 hδ0 hδ1 (by rw [← hT]; exact ht)
      (hdisc ψ s.im (by rw [← hT]) (by rw [← hT]; linarith)) hM1 hPM {s} (by
        intro ρ hρ
        rw [Finset.mem_singleton] at hρ
        rw [hρ]
        refine ⟨?_, hzero⟩
        rw [Metric.mem_closedBall, dist_eq_norm]
        have e : s - (((1 + δ : ℝ) : ℂ) + (s.im : ℂ) * I) = ((-(1 + δ - s.re) : ℝ) : ℂ) := by
          apply Complex.ext <;> simp
        rw [e, Complex.norm_real, Real.norm_eq_abs, _root_.abs_neg, _root_.abs_of_nonneg (by linarith)]
        linarith)
    have hz2 := landau_disc (ψ ^ 2) (τ := 2 * s.im) (M := M) hθ0 hθ2 hδ0 hδ1
      (by rw [h2s]; linarith)
      (hdisc (ψ ^ 2) (2 * s.im) (by rw [h2s]; linarith) (by rw [h2s])) hM1 hPM ∅ (by simp)
    rw [Finset.sum_singleton, Finset.card_singleton] at hz1
    rw [Finset.sum_empty, Finset.card_empty] at hz2
    have einv : ((((1 + δ : ℝ) : ℂ) + (s.im : ℂ) * I - s)⁻¹).re = (1 + δ - s.re)⁻¹ := by
      have e : ((1 + δ : ℝ) : ℂ) + (s.im : ℂ) * I - s = ((1 + δ - s.re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp
      rw [e, ← Complex.ofReal_inv, Complex.ofReal_re]
    rw [einv] at hz1
    norm_num only [Nat.cast_one, Nat.cast_zero] at hz1 hz2
    have hinv : 10 / 11 * δ⁻¹ ≤ (1 + δ - s.re)⁻¹ := by
      have h14 : (11 / 10 * δ)⁻¹ ≤ (1 + δ - s.re)⁻¹ :=
        inv_anti₀ (by linarith) (by linarith)
      have e : (11 / 10 * δ)⁻¹ = 10 / 11 * δ⁻¹ := by
        rw [mul_inv]
        norm_num
      linarith
    have hLLθ : LL / θ = a * δ⁻¹ := by
      rw [hδ]
      field_simp
      ring
    have hdiv : ∀ x y : ℝ, x ≤ y * LL → x / θ ≤ y * (a * δ⁻¹) := by
      intro x y h
      rw [← hLLθ, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right h hθ0.le
    have hb1 : (4 * Real.log M + 1 / 2) / θ ≤ (4 * ((m : ℝ) + 2) + 1 / 2) * (a * δ⁻¹) := by
      apply hdiv
      have e : (4 * ((m : ℝ) + 2) + 1 / 2) * LL = 4 * (((m : ℝ) + 2) * LL) + 1 / 2 * LL := by
        ring
      linarith
    have hb2 : (4 * Real.log M + 0 / 2) / θ ≤ (4 * ((m : ℝ) + 2)) * (a * δ⁻¹) := by
      apply hdiv
      have e : (4 * ((m : ℝ) + 2)) * LL = 4 * (((m : ℝ) + 2) * LL) := by ring
      linarith
    have he8 : 8 * LL ≤ δ⁻¹ := by
      rw [← one_div, le_div_iff₀ hδ0]
      have e : 8 * LL * δ = 8 * (δ * LL) := by ring
      rw [e, hδLL]
      linarith
    have key : (20 * ((m : ℝ) + 2) + 2) * (a * δ⁻¹) = 1 / 4 * δ⁻¹ := by
      rw [← mul_assoc, haid]
    have esum : 4 * ((4 * ((m : ℝ) + 2) + 1 / 2) * (a * δ⁻¹)) +
        (4 * ((m : ℝ) + 2)) * (a * δ⁻¹) = (20 * ((m : ℝ) + 2) + 2) * (a * δ⁻¹) := by ring
    push_cast at h341 h0 hz1 hz2 h341
    linarith

end ErdosDiscrepancy.Impl.BorweinChoiCoons.PrimeSums
