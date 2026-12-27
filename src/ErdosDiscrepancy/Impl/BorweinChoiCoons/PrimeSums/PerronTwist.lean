import ErdosDiscrepancy.Impl.BorweinChoiCoons.PrimeSums.PerronTwist.TwistedPerron
import ErdosDiscrepancy.Impl.BorweinChoiCoons.PrimeSums.PerronTwist.ContourShiftVK
import ErdosDiscrepancy.Impl.BorweinChoiCoons.PrimeSums.PerronTwist.AbelPrimeSum
import SelbergSieve.Impl.GreenTao.ChenCount.TripleAmbient.Mertens
import ErdosDiscrepancy.Specs.Statements

open scoped BigOperators Classical

namespace ErdosDiscrepancy.Impl.BorweinChoiCoons.PrimeSums

private lemma log_le_16_rpow {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 16 * x ^ ((1 : ℝ) / 16) := by
  have hx0 : 0 < x := by linarith
  have h1 : Real.log (x ^ ((1 : ℝ) / 16)) ≤ x ^ ((1 : ℝ) / 16) :=
    (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 _)).trans (by linarith)
  rw [Real.log_rpow hx0] at h1
  linarith

private lemma perron_err_le_half {C_P : ℝ} (hCP : 0 ≤ C_P) :
    ∃ X₁ : ℝ, 4 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ (X : ℝ) →
      C_P * ((X : ℝ) * Real.log ((X : ℝ) * Real.sqrt (X : ℝ)) ^ 2 / Real.sqrt (X : ℝ) +
        Real.log (X : ℝ)) ≤ (X : ℝ) / (2 * (Real.log (X : ℝ)) ^ 2) := by
  refine ⟨max 4 ((10 * C_P * (16 : ℝ) ^ 4 + 1) ^ (4 : ℕ)), le_max_left _ _, ?_⟩
  intro X hX
  set x : ℝ := (X : ℝ)
  have hx4 : 4 ≤ x := (le_max_left _ _).trans hX
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsq1 : 1 ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by norm_num) hx0.le]; linarith
  have hlog1 : 1 ≤ Real.log x := by
    have h4 : Real.exp 1 ≤ 4 := le_trans (le_of_lt Real.exp_one_lt_d9) (by norm_num)
    have hlog4 : 1 ≤ Real.log 4 := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) h4
    exact hlog4.trans (Real.log_le_log (by norm_num) hx4)
  have hlog0 : 0 < Real.log x := by linarith
  have hsq_le : Real.sqrt x ≤ x := by
    rw [Real.sqrt_le_left hx0.le]; nlinarith
  have hxsq_ge1 : 1 ≤ x * Real.sqrt x := by nlinarith
  have hlog_xsq_le : Real.log (x * Real.sqrt x) ≤ 2 * Real.log x := by
    have h1 : Real.log (x * Real.sqrt x) ≤ Real.log (x ^ 2) :=
      Real.log_le_log (mul_pos hx0 hsq_pos) (by nlinarith)
    rw [Real.log_pow] at h1
    simpa using h1
  have hlog_xsq_nn : 0 ≤ Real.log (x * Real.sqrt x) := Real.log_nonneg hxsq_ge1
  have hlog_xsq_sq : Real.log (x * Real.sqrt x) ^ 2 ≤ 4 * (Real.log x) ^ 2 := by
    nlinarith
  have hterm1 : x * Real.log (x * Real.sqrt x) ^ 2 / Real.sqrt x ≤
      4 * Real.sqrt x * (Real.log x) ^ 2 := by
    rw [div_le_iff₀ hsq_pos]
    have hsq_sq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
    calc x * Real.log (x * Real.sqrt x) ^ 2
        ≤ x * (4 * (Real.log x) ^ 2) := mul_le_mul_of_nonneg_left hlog_xsq_sq hx0.le
      _ = 4 * Real.sqrt x * (Real.log x) ^ 2 * Real.sqrt x := by
          have : Real.sqrt x * Real.sqrt x = x := hsq_sq
          nlinarith
  have hterm2 : Real.log x ≤ Real.sqrt x * (Real.log x) ^ 2 := by
    have h1 : (1 : ℝ) ≤ Real.sqrt x * Real.log x := by nlinarith
    nlinarith
  have hsum_le : x * Real.log (x * Real.sqrt x) ^ 2 / Real.sqrt x + Real.log x ≤
      5 * Real.sqrt x * (Real.log x) ^ 2 := by linarith
  have hlog4_le : (Real.log x) ^ 4 ≤ (16 : ℝ) ^ 4 * x ^ ((1 : ℝ) / 4) := by
    have hl := log_le_16_rpow hx1
    have hpow : (Real.log x) ^ 4 ≤ (16 * x ^ ((1 : ℝ) / 16)) ^ 4 :=
      pow_le_pow_left₀ hlog0.le hl 4
    have hrpow : (x ^ ((1 : ℝ) / 16)) ^ (4 : ℕ) = x ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
      norm_num
    rw [mul_pow, hrpow] at hpow
    exact hpow
  have hM_nn : 0 ≤ 10 * C_P * (16 : ℝ) ^ 4 + 1 := by positivity
  have hM_le : 10 * C_P * (16 : ℝ) ^ 4 + 1 ≤ x ^ ((1 : ℝ) / 4) := by
    have hX2 : (10 * C_P * (16 : ℝ) ^ 4 + 1) ^ (4 : ℕ) ≤ x :=
      (le_max_right _ _).trans hX
    have h4 : ((10 * C_P * (16 : ℝ) ^ 4 + 1) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) ≤ x ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow (pow_nonneg hM_nn 4) hX2 (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM_nn] at h4
    rw [show ((4 : ℕ) : ℝ) * ((1 : ℝ) / 4) = 1 by norm_num, Real.rpow_one] at h4
    exact h4
  have hsq_eq : Real.sqrt x = x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx0]
    norm_num
  have h10_le : 10 * C_P * (Real.log x) ^ 4 ≤ Real.sqrt x := by
    have hx14_nn : 0 ≤ x ^ ((1 : ℝ) / 4) := Real.rpow_nonneg hx0.le _
    calc 10 * C_P * (Real.log x) ^ 4
        ≤ 10 * C_P * ((16 : ℝ) ^ 4 * x ^ ((1 : ℝ) / 4)) := by
          apply mul_le_mul_of_nonneg_left hlog4_le (by positivity)
      _ = (10 * C_P * (16 : ℝ) ^ 4) * x ^ ((1 : ℝ) / 4) := by ring
      _ ≤ x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 4) := by
          apply mul_le_mul_of_nonneg_right (by linarith) hx14_nn
      _ = Real.sqrt x := hsq_eq.symm
  rw [le_div_iff₀ (by positivity)]
  have hsq_sq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
  calc C_P * (x * Real.log (x * Real.sqrt x) ^ 2 / Real.sqrt x + Real.log x) *
        (2 * (Real.log x) ^ 2)
      ≤ C_P * (5 * Real.sqrt x * (Real.log x) ^ 2) * (2 * (Real.log x) ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hsum_le hCP
    _ = (10 * C_P * (Real.log x) ^ 4) * Real.sqrt x := by ring
    _ ≤ Real.sqrt x * Real.sqrt x := mul_le_mul_of_nonneg_right h10_le hsq_pos.le
    _ = x := hsq_sq

theorem prime_sum_lower_of_vk (r : ℕ) [NeZero r] {δ ε : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (hε : 0 < ε) (hε2 : ε < 1 / 3)
    (hVK : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ k : ℕ,
      ∀ (ψ : DirichletCharacter ℂ r) (s : ℂ),
        10 ≤ |s.im| →
        1 - c / ((Real.log |s.im|) ^ ((2 : ℝ) / 3) *
            (Real.log (Real.log |s.im|)) ^ ((1 : ℝ) / 3)) ≤ s.re →
        s.re ≤ 3 →
          DirichletCharacter.LFunction ψ s ≠ 0 ∧
            ‖deriv (DirichletCharacter.LFunction ψ) s /
              DirichletCharacter.LFunction ψ s‖ ≤ C * (Real.log (|s.im| + 2)) ^ k) :
    ∃ c X₀ : ℝ, 0 < c ∧ 3 ≤ X₀ ∧
      ∀ Z : ℝ, X₀ ≤ Z →
        ∀ ψ : DirichletCharacter ℂ r, ∀ τ : ℝ,
          Z ^ δ ≤ |τ| → |τ| ≤ Z →
            c * Real.log (Real.log Z) ≤
              ∑ p ∈ (Finset.Ioc ⌊Real.exp ((Real.log Z) ^ (2 / 3 + ε))⌋₊ ⌊Z ^ δ⌋₊).filter
                Nat.Prime,
                (1 - (ψ p * (p : ℂ) ^ (-(τ : ℂ) * Complex.I)).re) / (p : ℝ) := by
  -- 1. Gather the four building blocks: Mertens, twisted Perron, VK contour shift, Abel summation.
  obtain ⟨C_M, hCM_pos, hMertens⟩ := Selberg.mertens_prime_reciprocal_interval
  obtain ⟨C_P, hCP_nn, hPerron⟩ := PerronTwist.perron_truncated_vonMangoldt_char_twist
  obtain ⟨X₁, hX₁_4, hErr⟩ := perron_err_le_half hCP_nn
  obtain ⟨X_VK, hXVK_3, hContour⟩ :=
    PerronTwist.twisted_perron_integral_bound_of_vk r hδ hδ2 hε hε2 hVK
  obtain ⟨C_A, hCA_nn, hAbel⟩ := PerronTwist.twisted_prime_reciprocal_sum_le_of_chebyshev
  -- 2. Choose the lower-bound constant c and threshold X₀.
  set γ : ℝ := 1 / 3 - ε
  have hγ_pos : 0 < γ := by simp only [γ]; linarith
  set c_out : ℝ := γ / 2
  have hc_out_pos : 0 < c_out := half_pos hγ_pos
  -- Lower bound on log Z so that a ≥ max 5 (X₁ + 1), a ≤ b, and Mertens beats the O(1) error.
  set L₁ : ℝ := (max 1 (Real.log (max 5 (X₁ + 1)))) ^ (2 : ℕ)
  set L₂ : ℝ := (max 1 (1 / δ)) ^ (1 / γ)
  set L₃ : ℝ := Real.exp (max 1 ((C_M + C_A - Real.log δ) / c_out))
  set L₀ : ℝ := max (max L₁ L₂) (max L₃ 2)
  set X₀ : ℝ := max (max 3 X_VK) (Real.exp L₀)
  refine ⟨c_out, X₀, hc_out_pos, le_trans (le_max_left 3 X_VK) (le_max_left _ _), ?_⟩
  intro Z hZ ψ τ hτ_lo hτ_hi
  have hZ_VK : X_VK ≤ Z := le_trans (le_max_right 3 X_VK) ((le_max_left _ _).trans hZ)
  have hZ_expL0 : Real.exp L₀ ≤ Z := (le_max_right _ _).trans hZ
  have hZ_3 : 3 ≤ Z := le_trans (le_max_left 3 X_VK) ((le_max_left _ _).trans hZ)
  have hZ_pos : 0 < Z := by linarith
  have hL0_le_logZ : L₀ ≤ Real.log Z := by
    rw [← Real.log_exp L₀]
    exact Real.log_le_log (Real.exp_pos L₀) hZ_expL0
  have hlogZ_ge2 : 2 ≤ Real.log Z :=
    le_trans (le_trans (le_max_right L₃ 2) (le_max_right _ _)) hL0_le_logZ
  have hlogZ_pos : 0 < Real.log Z := by linarith
  have hlogZ_ge1 : 1 ≤ Real.log Z := by linarith
  -- Define endpoints a, b and their floors A, B.
  set a : ℝ := Real.exp ((Real.log Z) ^ (2 / 3 + ε))
  set b : ℝ := Z ^ δ
  set A : ℕ := ⌊a⌋₊
  set B : ℕ := ⌊b⌋₊
  -- Show a ≥ max 5 (X₁ + 1), hence 4 ≤ A and X₁ ≤ A.
  have ha_ge : max 5 (X₁ + 1) ≤ a := by
    have hL1 : L₁ ≤ Real.log Z :=
      le_trans (le_trans (le_max_left L₁ L₂) (le_max_left _ _)) hL0_le_logZ
    have hbase_nn : 0 ≤ max 1 (Real.log (max 5 (X₁ + 1))) := le_trans zero_le_one (le_max_left _ _)
    have hsq : max 1 (Real.log (max 5 (X₁ + 1))) ≤ Real.sqrt (Real.log Z) := by
      rw [Real.le_sqrt hbase_nn hlogZ_pos.le]
      simpa [L₁, sq] using hL1
    have hsqrt_le : Real.sqrt (Real.log Z) ≤ (Real.log Z) ^ (2 / 3 + ε) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hlogZ_ge1 (by linarith)
    have hlog_max : Real.log (max 5 (X₁ + 1)) ≤ (Real.log Z) ^ (2 / 3 + ε) :=
      le_trans (le_max_right _ _) (hsq.trans hsqrt_le)
    have hmax_pos : 0 < max 5 (X₁ + 1) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    rw [← Real.exp_log hmax_pos]
    exact Real.exp_le_exp.mpr hlog_max
  have ha_ge2 : 2 ≤ a := le_trans (by norm_num) ((le_max_left 5 (X₁ + 1)).trans ha_ge)
  have hA_ge4 : 4 ≤ A := by
    have ha5 : (5 : ℝ) ≤ a := (le_max_left 5 (X₁ + 1)).trans ha_ge
    exact Nat.le_floor (by norm_num; linarith)
  have hA_geX1 : X₁ ≤ (A : ℝ) := by
    have h1 : a - 1 < (A : ℝ) := Nat.sub_one_lt_floor a
    have h2 : X₁ + 1 ≤ a := (le_max_right 5 (X₁ + 1)).trans ha_ge
    linarith
  -- Show a ≤ b, hence A ≤ B.
  have ha_le_b : a ≤ b := by
    have hL2 : L₂ ≤ Real.log Z :=
      le_trans (le_trans (le_max_right L₁ L₂) (le_max_left _ _)) hL0_le_logZ
    have hinv_le : 1 / δ ≤ (Real.log Z) ^ γ := by
      have hm_nn : 0 ≤ max 1 (1 / δ) := le_trans zero_le_one (le_max_left _ _)
      have hpow : (L₂) ^ γ ≤ (Real.log Z) ^ γ :=
        Real.rpow_le_rpow (Real.rpow_nonneg hm_nn _) hL2 hγ_pos.le
      rw [show L₂ ^ γ = max 1 (1 / δ) by
        simp only [L₂]
        rw [← Real.rpow_mul hm_nn, one_div_mul_cancel hγ_pos.ne', Real.rpow_one]] at hpow
      exact le_trans (le_max_right _ _) hpow
    have hlog_le : (Real.log Z) ^ (2 / 3 + ε) ≤ δ * Real.log Z := by
      have hmul : (1 / δ) * (Real.log Z) ^ (2 / 3 + ε) ≤
          (Real.log Z) ^ γ * (Real.log Z) ^ (2 / 3 + ε) :=
        mul_le_mul_of_nonneg_right hinv_le (Real.rpow_nonneg hlogZ_pos.le _)
      rw [← Real.rpow_add hlogZ_pos, show γ + (2 / 3 + ε) = 1 by simp only [γ]; ring,
        Real.rpow_one] at hmul
      have hmul' := mul_le_mul_of_nonneg_left hmul hδ.le
      rwa [← mul_assoc, mul_one_div_cancel hδ.ne', one_mul] at hmul'
    have hb_eq : b = Real.exp (δ * Real.log Z) := by
      simp only [b]
      rw [Real.rpow_def_of_pos hZ_pos, mul_comm]
    rw [hb_eq]
    exact Real.exp_le_exp.mpr hlog_le
  have hA_le_B : A ≤ B := Nat.floor_mono ha_le_b
  -- 3. Combine Perron + VK contour shift to obtain Chebyshev bound on [A, B].
  have hCheb : ∀ X : ℕ, A ≤ X → X ≤ B →
      ‖∑ n ∈ Finset.Icc 1 X,
          (ArithmeticFunction.vonMangoldt n : ℂ) * ψ (n : ZMod r) *
            (n : ℂ) ^ (-(τ : ℂ) * Complex.I)‖ ≤
        (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
    intro X hAX hXB
    have hX4 : 4 ≤ X := le_trans hA_ge4 hAX
    have hX2 : 2 ≤ X := by omega
    have hX_geX1 : X₁ ≤ (X : ℝ) := le_trans hA_geX1 (Nat.cast_le.mpr hAX)
    have hT2 : 2 ≤ Real.sqrt (X : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg X)]
      have : (4 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX4
      linarith
    have hP := hPerron r ψ τ X (Real.sqrt (X : ℝ)) hX2 hT2
    have hE := hErr X hX_geX1
    have hI := hContour Z hZ_VK ψ τ hτ_lo hτ_hi X hAX hXB
    set S_lam : ℂ := ∑ n ∈ Finset.Icc 1 X,
      (ArithmeticFunction.vonMangoldt n : ℂ) * ψ (n : ZMod r) *
        (n : ℂ) ^ (-(τ : ℂ) * Complex.I)
    set I_perr : ℂ := (1 / (2 * (Real.pi : ℂ))) *
      ∫ t in (-(Real.sqrt (X : ℝ)))..(Real.sqrt (X : ℝ)),
        (-(deriv (DirichletCharacter.LFunction ψ)
            (((1 + 1 / Real.log (X : ℝ) : ℝ) : ℂ) + ((t + τ : ℝ) : ℂ) * Complex.I) /
          DirichletCharacter.LFunction ψ
            (((1 + 1 / Real.log (X : ℝ) : ℝ) : ℂ) + ((t + τ : ℝ) : ℂ) * Complex.I))) *
          (X : ℂ) ^ (((1 + 1 / Real.log (X : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
          (((1 + 1 / Real.log (X : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I)
    have htri : ‖S_lam‖ ≤ ‖S_lam - I_perr‖ + ‖I_perr‖ := by
      have : S_lam = (S_lam - I_perr) + I_perr := by ring
      conv_lhs => rw [this]
      exact norm_add_le _ _
    have hhalf : (X : ℝ) / (2 * (Real.log (X : ℝ)) ^ 2) +
        (X : ℝ) / (2 * (Real.log (X : ℝ)) ^ 2) = (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by ring
    linarith [hP.trans hE, hhalf]
  -- 4. Apply Abel summation (M04B2C) to bound the twisted prime reciprocal sum.
  have hTwist_norm :
      ‖∑ p ∈ (Finset.Ioc A B).filter Nat.Prime,
          ψ (p : ZMod r) * (p : ℂ) ^ (-(τ : ℂ) * Complex.I) / (p : ℂ)‖ ≤ C_A :=
    hAbel r ψ τ A B hA_ge4 hA_le_B hCheb
  have hTwist_re :
      (∑ p ∈ (Finset.Ioc A B).filter Nat.Prime,
          ψ (p : ZMod r) * (p : ℂ) ^ (-(τ : ℂ) * Complex.I) / (p : ℂ)).re ≤ C_A := by
    have h1 : (∑ p ∈ (Finset.Ioc A B).filter Nat.Prime,
        ψ (p : ZMod r) * (p : ℂ) ^ (-(τ : ℂ) * Complex.I) / (p : ℂ)).re ≤
        ‖∑ p ∈ (Finset.Ioc A B).filter Nat.Prime,
        ψ (p : ZMod r) * (p : ℂ) ^ (-(τ : ℂ) * Complex.I) / (p : ℂ)‖ := by
      simpa using RCLike.re_le_norm (∑ p ∈ (Finset.Ioc A B).filter Nat.Prime,
        ψ (p : ZMod r) * (p : ℂ) ^ (-(τ : ℂ) * Complex.I) / (p : ℂ))
    exact h1.trans hTwist_norm
  -- 5. Apply Mertens lower bound on (A, B].
  have hM := hMertens a b ha_ge2 ha_le_b
  have hlog_a : Real.log a = (Real.log Z) ^ (2 / 3 + ε) := Real.log_exp _
  have hlog_a_ge1 : 1 ≤ Real.log a := by
    rw [hlog_a]
    exact Real.one_le_rpow hlogZ_ge1 (by linarith)
  have hlog_b : Real.log b = δ * Real.log Z := by
    simp only [b]
    rw [Real.log_rpow hZ_pos]
  have hratio : Real.log b / Real.log a = δ * (Real.log Z) ^ γ := by
    rw [hlog_b, hlog_a]
    have hpow_ne : (Real.log Z) ^ (2 / 3 + ε) ≠ 0 := (Real.rpow_pos_of_pos hlogZ_pos _).ne'
    rw [div_eq_iff hpow_ne, mul_assoc, ← Real.rpow_add hlogZ_pos,
      show γ + (2 / 3 + ε) = 1 by simp only [γ]; ring, Real.rpow_one]
  have hlog_ratio : Real.log (Real.log b / Real.log a) =
      Real.log δ + γ * Real.log (Real.log Z) := by
    rw [hratio, Real.log_mul hδ.ne' (Real.rpow_pos_of_pos hlogZ_pos _).ne',
      Real.log_rpow hlogZ_pos]
  have hCM_div : C_M / Real.log a ≤ C_M :=
    div_le_self hCM_pos.le hlog_a_ge1
  have hMertens_lo :
      Real.log δ + γ * Real.log (Real.log Z) - C_M ≤
        ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    have h1 := (abs_sub_le_iff.mp hM).2
    rw [hlog_ratio] at h1
    linarith
  -- 6. Split the target sum into Mertens minus Re(twisted prime sum).
  have hsplit :
      ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime,
        (1 - (ψ p * (p : ℂ) ^ (-(τ : ℂ) * Complex.I)).re) / (p : ℝ) =
      (∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
      (∑ p ∈ (Finset.Ioc A B).filter Nat.Prime,
        ψ (p : ZMod r) * (p : ℂ) ^ (-(τ : ℂ) * Complex.I) / (p : ℂ)).re := by
    rw [Complex.re_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hdiv : (ψ (p : ZMod r) * (p : ℂ) ^ (-(τ : ℂ) * Complex.I) / (p : ℂ)).re =
        (ψ (p : ZMod r) * (p : ℂ) ^ (-(τ : ℂ) * Complex.I)).re / (p : ℝ) := by
      rw [show (p : ℂ) = ((p : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_re]
    rw [hdiv, sub_div]
  -- 7. Conclude using log(log Z) ≥ (C_M + C_A - log δ) / c_out.
  have hL3 : L₃ ≤ Real.log Z :=
    le_trans (le_trans (le_max_left L₃ 2) (le_max_right _ _)) hL0_le_logZ
  have hllZ : (C_M + C_A - Real.log δ) / c_out ≤ Real.log (Real.log Z) := by
    have h1 : max 1 ((C_M + C_A - Real.log δ) / c_out) ≤ Real.log (Real.log Z) := by
      rw [← Real.log_exp (max 1 ((C_M + C_A - Real.log δ) / c_out))]
      exact Real.log_le_log (Real.exp_pos _) hL3
    exact le_trans (le_max_right _ _) h1
  have hgain : C_M + C_A - Real.log δ ≤ c_out * Real.log (Real.log Z) := by
    rwa [div_le_iff₀ hc_out_pos, mul_comm] at hllZ
  rw [hsplit]
  have hc_eq : γ = 2 * c_out := by simp only [c_out]; ring
  rw [hc_eq] at hMertens_lo
  linarith

end ErdosDiscrepancy.Impl.BorweinChoiCoons.PrimeSums
