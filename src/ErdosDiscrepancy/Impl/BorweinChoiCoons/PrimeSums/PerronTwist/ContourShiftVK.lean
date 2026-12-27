import SelbergSieve.Impl.GreenTao.ChenCount.SiftedLower.BFI.BombieriVinogradov.SiegelWalfisz.ContourShift.Main
import ErdosDiscrepancy.Specs.Statements

/-!
# Vinogradov–Korobov rectangular contour shift for the twisted Perron integral

Assuming a Vinogradov–Korobov zero-free region and logarithmic-derivative bound for
`DirichletCharacter.LFunction ψ` (mod `r`), we shift the truncated Perron contour at `T = √X`
from `Re s = 1 + 1 / log X` left to
`σ₀ = 1 - c / ((log (2Z))^{2/3} (log log (2Z))^{1/3})` using upstream
`Selberg.perron_contour_shift_bound`, yielding the uniform bound `X / (2 (log X)^2)`.
-/

noncomputable section
open scoped Classical BigOperators
open Complex Filter

namespace ErdosDiscrepancy.Impl.BorweinChoiCoons.PrimeSums.PerronTwist

private lemma log_le_rpow_eventually {α : ℝ} (hα : 0 < α) :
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

private lemma pow_le_exp_rpow_eventually (A : ℝ) (m : ℕ) {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) :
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

private lemma differentiableOn_neg_logDeriv_LFunction (r : ℕ) [NeZero r]
    (ψ : DirichletCharacter ℂ r) (τ σ₀ c T : ℝ)
    (hS : ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ c → |s.im| ≤ T →
      (s + (τ : ℂ) * I) ≠ 1 ∧ DirichletCharacter.LFunction ψ (s + (τ : ℂ) * I) ≠ 0) :
    DifferentiableOn ℂ
      (fun s : ℂ =>
        -(deriv (DirichletCharacter.LFunction ψ) (s + (τ : ℂ) * I) /
          DirichletCharacter.LFunction ψ (s + (τ : ℂ) * I)))
      {s : ℂ | σ₀ ≤ s.re ∧ s.re ≤ c ∧ |s.im| ≤ T} := by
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

set_option maxHeartbeats 400000 in
theorem twisted_perron_integral_bound_of_vk (r : ℕ) [NeZero r] {δ ε : ℝ}
    (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (hε : 0 < ε) (hε2 : ε < 1 / 3)
    (hVK : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ k : ℕ,
      ∀ (ψ : DirichletCharacter ℂ r) (s : ℂ),
        10 ≤ |s.im| →
        1 - c / ((Real.log |s.im|) ^ ((2 : ℝ) / 3) *
            (Real.log (Real.log |s.im|)) ^ ((1 : ℝ) / 3)) ≤ s.re →
        s.re ≤ 3 →
          DirichletCharacter.LFunction ψ s ≠ 0 ∧
            ‖deriv (DirichletCharacter.LFunction ψ) s /
              DirichletCharacter.LFunction ψ s‖ ≤ C * (Real.log (|s.im| + 2)) ^ k) :
    ∃ X₀ : ℝ, 3 ≤ X₀ ∧
      ∀ Z : ℝ, X₀ ≤ Z →
        ∀ ψ : DirichletCharacter ℂ r, ∀ τ : ℝ,
          Z ^ δ ≤ |τ| → |τ| ≤ Z →
            ∀ X : ℕ, ⌊Real.exp ((Real.log Z) ^ (2 / 3 + ε))⌋₊ ≤ X → X ≤ ⌊Z ^ δ⌋₊ →
              ‖(1 / (2 * (Real.pi : ℂ))) *
                ∫ t in (-(Real.sqrt (X : ℝ)))..(Real.sqrt (X : ℝ)),
                  (-(deriv (DirichletCharacter.LFunction ψ)
                      (((1 + 1 / Real.log (X : ℝ) : ℝ) : ℂ) + ((t + τ : ℝ) : ℂ) * Complex.I) /
                    DirichletCharacter.LFunction ψ
                      (((1 + 1 / Real.log (X : ℝ) : ℝ) : ℂ) + ((t + τ : ℝ) : ℂ) * Complex.I))) *
                    (X : ℂ) ^ (((1 + 1 / Real.log (X : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
                    (((1 + 1 / Real.log (X : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
                (X : ℝ) / (2 * (Real.log (X : ℝ)) ^ 2) := by
  obtain ⟨c_vk, C_vk, hc_vk, hC_vk, k, hVK⟩ := hVK
  have hlog2Z_atTop : Tendsto (fun Z : ℝ => Real.log (2 * Z)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_id.const_mul_atTop zero_lt_two)
  -- Eventual conditions on Z
  have hev_Z3 : ∀ᶠ Z : ℝ in atTop, (3 : ℝ) ≤ Z := eventually_ge_atTop 3
  have hev_L2 : ∀ᶠ Z : ℝ in atTop, (2 : ℝ) ≤ Real.log Z :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 2)
  have hev_Zδ_20 : ∀ᶠ Z : ℝ in atTop, (20 : ℝ) ≤ Z ^ δ :=
    (tendsto_rpow_atTop hδ).eventually (eventually_ge_atTop 20)
  have hev_Zδ2_2 : ∀ᶠ Z : ℝ in atTop, (2 : ℝ) ≤ Z ^ (δ / 2) :=
    (tendsto_rpow_atTop (half_pos hδ)).eventually (eventually_ge_atTop 2)
  have hev_Lpow4 : ∀ᶠ Z : ℝ in atTop, (4 : ℝ) ≤ (Real.log Z) ^ ((2 : ℝ) / 3 + ε) :=
    ((tendsto_rpow_atTop (by linarith only [hε] : (0 : ℝ) < 2 / 3 + ε)).comp Real.tendsto_log_atTop).eventually
      (eventually_ge_atTop 4)
  have hev_loglog_gt1 : ∀ᶠ Z : ℝ in atTop, (1 : ℝ) ≤ Real.log (Real.log (2 * Z)) :=
    (Real.tendsto_log_atTop.comp hlog2Z_atTop).eventually (eventually_ge_atTop 1)
  have hev_denom_large : ∀ᶠ Z : ℝ in atTop,
      2 * c_vk ≤ (Real.log (2 * Z)) ^ ((2 : ℝ) / 3) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp hlog2Z_atTop).eventually
      (eventually_ge_atTop (2 * c_vk))
  have hev_loglog_rpow : ∀ᶠ Z : ℝ in atTop,
      Real.log (Real.log (2 * Z)) ≤ (Real.log (2 * Z)) ^ ((3 : ℝ) * ε / 2) :=
    hlog2Z_atTop.eventually (log_le_rpow_eventually (by linarith only [hε] : (0 : ℝ) < 3 * ε / 2))
  have hev_horiz : ∀ᶠ Z : ℝ in atTop,
      8 * Real.exp 1 * C_vk * (2 : ℝ) ^ k * (Real.log Z) ^ (k + 2) ≤
        Real.exp ((1 / 4 : ℝ) * (Real.log Z) ^ ((2 : ℝ) / 3 + ε)) :=
    Real.tendsto_log_atTop.eventually
      (pow_le_exp_rpow_eventually (8 * Real.exp 1 * C_vk * (2 : ℝ) ^ k) (k + 2)
        (by norm_num) (by linarith only [hε] : (0 : ℝ) < 2 / 3 + ε))
  obtain ⟨a_vert, ha_vert_def⟩ : ∃ x : ℝ, x = c_vk / (2 * (2 : ℝ) ^ ((2 : ℝ) / 3 + ε / 2)) :=
    ⟨_, rfl⟩
  have ha_vert_pos : 0 < a_vert := by
    rw [ha_vert_def]
    positivity
  have hev_vert : ∀ᶠ Z : ℝ in atTop,
      8 * C_vk * (2 : ℝ) ^ k * (Real.log Z) ^ (k + 3) ≤
        Real.exp (a_vert * (Real.log Z) ^ (ε / 2)) :=
    Real.tendsto_log_atTop.eventually
      (pow_le_exp_rpow_eventually (8 * C_vk * (2 : ℝ) ^ k) (k + 3)
        ha_vert_pos (half_pos hε))
  have hev_all : ∀ᶠ Z : ℝ in atTop,
      (3 : ℝ) ≤ Z ∧
      (2 : ℝ) ≤ Real.log Z ∧
      (20 : ℝ) ≤ Z ^ δ ∧
      (2 : ℝ) ≤ Z ^ (δ / 2) ∧
      (4 : ℝ) ≤ (Real.log Z) ^ ((2 : ℝ) / 3 + ε) ∧
      (1 : ℝ) ≤ Real.log (Real.log (2 * Z)) ∧
      2 * c_vk ≤ (Real.log (2 * Z)) ^ ((2 : ℝ) / 3) ∧
      Real.log (Real.log (2 * Z)) ≤ (Real.log (2 * Z)) ^ ((3 : ℝ) * ε / 2) ∧
      8 * Real.exp 1 * C_vk * (2 : ℝ) ^ k * (Real.log Z) ^ (k + 2) ≤
        Real.exp ((1 / 4 : ℝ) * (Real.log Z) ^ ((2 : ℝ) / 3 + ε)) ∧
      8 * C_vk * (2 : ℝ) ^ k * (Real.log Z) ^ (k + 3) ≤
        Real.exp (a_vert * (Real.log Z) ^ (ε / 2)) := by
    filter_upwards [hev_Z3, hev_L2, hev_Zδ_20, hev_Zδ2_2, hev_Lpow4, hev_loglog_gt1,
      hev_denom_large, hev_loglog_rpow, hev_horiz, hev_vert] with Z h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  obtain ⟨X₀', hX₀'⟩ := eventually_atTop.1 hev_all
  refine ⟨max X₀' 3, le_max_right _ _, ?_⟩
  intro Z hZ ψ τ hτ_lo hτ_hi X hX_lo hX_hi
  obtain ⟨hZ3, hL2, hZδ20, hZδ2, hLpow4, hll1, hden_big, hll_rpow, hhoriz, hvert⟩ :=
    hX₀' Z (le_trans (le_max_left _ _) hZ)
  obtain ⟨L, hL_def⟩ : ∃ x : ℝ, x = Real.log Z := ⟨_, rfl⟩
  rw [← hL_def] at hL2 hLpow4 hhoriz hvert hX_lo
  have hZpos : 0 < Z := by linarith only [hZ3]
  have hLpos : 0 < L := by linarith only [hL2]
  -- Bounds on X and log X
  have hexp4 : (16 : ℝ) ≤ Real.exp (L ^ ((2 : ℝ) / 3 + ε)) := by
    have h1 : Real.exp (4 : ℝ) ≤ Real.exp (L ^ ((2 : ℝ) / 3 + ε)) :=
      Real.exp_le_exp.2 hLpow4
    have h2 : (16 : ℝ) ≤ Real.exp 4 := by
      have he : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
      have h4 : (2 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := by gcongr
      rw [← Real.exp_nat_mul] at h4
      norm_num at h4 ⊢
      linarith only [h4]
    exact h2.trans h1
  have hX_ge_half : (1 / 2 : ℝ) * Real.exp (L ^ ((2 : ℝ) / 3 + ε)) ≤ (X : ℝ) := by
    have hfl : Real.exp (L ^ ((2 : ℝ) / 3 + ε)) - 1 < (⌊Real.exp (L ^ ((2 : ℝ) / 3 + ε))⌋₊ : ℝ) :=
      Nat.sub_one_lt_floor _
    have hle : (⌊Real.exp (L ^ ((2 : ℝ) / 3 + ε))⌋₊ : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX_lo
    linarith only [hexp4, hfl, hle]
  have hX_ge_8 : (8 : ℝ) ≤ (X : ℝ) := by linarith only [hexp4, hX_ge_half]
  have hX_gt1 : (1 : ℝ) < (X : ℝ) := by linarith only [hX_ge_8]
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith only [hX_ge_8]
  have hX_le_Zδ : (X : ℝ) ≤ Z ^ δ := by
    have h1 : (X : ℝ) ≤ (⌊Z ^ δ⌋₊ : ℝ) := by exact_mod_cast hX_hi
    exact h1.trans (Nat.floor_le (Real.rpow_nonneg hZpos.le δ))
  have hlogX_lo : (1 / 2 : ℝ) * L ^ ((2 : ℝ) / 3 + ε) ≤ Real.log (X : ℝ) := by
    have h1 : Real.log ((1 / 2 : ℝ) * Real.exp (L ^ ((2 : ℝ) / 3 + ε))) ≤ Real.log (X : ℝ) :=
      Real.log_le_log (by positivity) hX_ge_half
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h1
    have hlog_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
      rw [one_div, Real.log_inv]
    have hlog2 : Real.log 2 ≤ 1 := by
      have : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
      calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) this
        _ = 1 := Real.log_exp 1
    linarith only [h1, hlog_half, hlog2, hLpow4]
  have hlogX_ge2 : (2 : ℝ) ≤ Real.log (X : ℝ) := by linarith only [hlogX_lo, hLpow4]
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith only [hlogX_ge2]
  have hlogX_hi : Real.log (X : ℝ) ≤ L := by
    have h1 : Real.log (X : ℝ) ≤ Real.log (Z ^ δ) := Real.log_le_log hX_pos hX_le_Zδ
    rw [Real.log_rpow hZpos, ← hL_def] at h1
    nlinarith only [h1, hδ2, hLpos]
  -- Parameters for Selberg.perron_contour_shift_bound
  obtain ⟨c, hc_def⟩ : ∃ x : ℝ, x = 1 + 1 / Real.log (X : ℝ) := ⟨_, rfl⟩
  obtain ⟨T, hT_def⟩ : ∃ x : ℝ, x = Real.sqrt (X : ℝ) := ⟨_, rfl⟩
  obtain ⟨D2Z, hD2Z_def⟩ : ∃ x : ℝ,
      x = (Real.log (2 * Z)) ^ ((2 : ℝ) / 3) * (Real.log (Real.log (2 * Z))) ^ ((1 : ℝ) / 3) :=
    ⟨_, rfl⟩
  obtain ⟨η, hη_def⟩ : ∃ x : ℝ, x = c_vk / D2Z := ⟨_, rfl⟩
  obtain ⟨σ₀, hσ₀_def⟩ : ∃ x : ℝ, x = 1 - η := ⟨_, rfl⟩
  have hlog2Z_ge2 : (2 : ℝ) ≤ Real.log (2 * Z) := by
    have : Z ≤ 2 * Z := by linarith only [hZpos]
    rw [hL_def] at hL2
    exact hL2.trans (Real.log_le_log hZpos this)
  have hlog2Z_pos : 0 < Real.log (2 * Z) := by linarith only [hlog2Z_ge2]
  have hD2Z_ge : 2 * c_vk ≤ D2Z := by
    have hll_rpow1 : (1 : ℝ) ≤ (Real.log (Real.log (2 * Z))) ^ ((1 : ℝ) / 3) :=
      Real.one_le_rpow hll1 (by norm_num)
    rw [hD2Z_def]
    calc 2 * c_vk ≤ (Real.log (2 * Z)) ^ ((2 : ℝ) / 3) := hden_big
      _ = (Real.log (2 * Z)) ^ ((2 : ℝ) / 3) * 1 := by ring
      _ ≤ (Real.log (2 * Z)) ^ ((2 : ℝ) / 3) * (Real.log (Real.log (2 * Z))) ^ ((1 : ℝ) / 3) :=
        mul_le_mul_of_nonneg_left hll_rpow1 (Real.rpow_nonneg hlog2Z_pos.le _)
  have hD2Z_pos : 0 < D2Z := by linarith only [hD2Z_ge, hc_vk]
  have hη_pos : 0 < η := by rw [hη_def]; exact div_pos hc_vk hD2Z_pos
  have hη_le_half : η ≤ 1 / 2 := by
    rw [hη_def, div_le_iff₀ hD2Z_pos]
    linarith only [hD2Z_ge]
  have hσ₀_ge_half : (1 / 2 : ℝ) ≤ σ₀ := by linarith only [hσ₀_def, hη_le_half]
  have hσ₀_pos : 0 < σ₀ := by linarith only [hσ₀_ge_half]
  have hσ₀_lt1 : σ₀ < 1 := by linarith only [hσ₀_def, hη_pos]
  have hc_gt1 : 1 < c := by
    have hinv : 0 < 1 / Real.log (X : ℝ) := div_pos one_pos hlogX_pos
    linarith only [hc_def, hinv]
  have hσ₀_lt_c : σ₀ < c := hσ₀_lt1.trans hc_gt1
  have hc_le2 : c ≤ 2 := by
    have : 1 / Real.log (X : ℝ) ≤ 1 := by
      rw [div_le_iff₀ hlogX_pos]; linarith only [hlogX_ge2]
    linarith only [hc_def, this]
  have hT_pos : 0 < T := by rw [hT_def]; exact Real.sqrt_pos.2 hX_pos
  have hT_le_Zδ2 : T ≤ Z ^ (δ / 2) := by
    rw [hT_def, Real.sqrt_eq_rpow]
    calc (X : ℝ) ^ ((1 : ℝ) / 2) ≤ (Z ^ δ) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow hX_pos.le hX_le_Zδ (by norm_num)
      _ = Z ^ (δ * (1 / 2)) := by rw [← Real.rpow_mul hZpos.le]
      _ = Z ^ (δ / 2) := by congr 1; ring
  have hZδ2_le_half : Z ^ (δ / 2) ≤ (1 / 2 : ℝ) * Z ^ δ := by
    have hsq : Z ^ (δ / 2) * Z ^ (δ / 2) = Z ^ δ := by
      rw [← Real.rpow_add hZpos]; congr 1; ring
    nlinarith only [hZδ2, hsq]
  have hT_le_half_τ : T ≤ (1 / 2 : ℝ) * |τ| :=
    hT_le_Zδ2.trans (hZδ2_le_half.trans (by linarith only [hτ_lo]))
  -- Rectangle bounds for s + τ * I
  have hrect_im : ∀ s : ℂ, |s.im| ≤ T → 10 ≤ |(s + (τ : ℂ) * I).im| ∧ |(s + (τ : ℂ) * I).im| ≤ 2 * Z := by
    intro s hs_im
    have him : (s + (τ : ℂ) * I).im = s.im + τ := by simp
    rw [him]
    have hlo : (1 / 2 : ℝ) * |τ| ≤ |s.im + τ| := by
      have htri : |τ| - |s.im| ≤ |s.im + τ| := by
        have := abs_sub_abs_le_abs_sub τ (-s.im)
        simpa [add_comm, sub_neg_eq_add] using this
      linarith only [htri, hs_im, hT_le_half_τ]
    have hhi : |s.im + τ| ≤ 2 * Z := by
      calc |s.im + τ| ≤ |s.im| + |τ| := abs_add_le _ _
        _ ≤ T + |τ| := by linarith only [hs_im]
        _ ≤ (1 / 2 : ℝ) * |τ| + |τ| := by linarith only [hT_le_half_τ]
        _ ≤ 2 * Z := by linarith only [hτ_hi, hZpos]
    exact ⟨by linarith only [hlo, hτ_lo, hZδ20], hhi⟩
  -- Apply hVK on the closed rectangle
  obtain ⟨K, hK_def⟩ : ∃ x : ℝ, x = C_vk * (Real.log (2 * Z + 2)) ^ k := ⟨_, rfl⟩
  have hK_nn : 0 ≤ K := by
    rw [hK_def]
    exact mul_nonneg hC_vk.le (pow_nonneg (Real.log_nonneg (by linarith only [hZ3])) k)
  have hVK_rect : ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ c → |s.im| ≤ T →
      (s + (τ : ℂ) * I) ≠ 1 ∧
      DirichletCharacter.LFunction ψ (s + (τ : ℂ) * I) ≠ 0 ∧
      ‖-(deriv (DirichletCharacter.LFunction ψ) (s + (τ : ℂ) * I) /
        DirichletCharacter.LFunction ψ (s + (τ : ℂ) * I))‖ ≤ K := by
    intro s hs_lo hs_hi hs_im
    set w : ℂ := s + (τ : ℂ) * I
    obtain ⟨hw_im_lo, hw_im_hi⟩ := hrect_im s hs_im
    have hw_ne1 : w ≠ 1 := by
      intro h
      have := congrArg Complex.im h
      simp at this
      rw [this] at hw_im_lo
      norm_num at hw_im_lo
    have hw_re : w.re = s.re := by simp [w]
    have hlog_w_pos : 0 < Real.log |w.im| := Real.log_pos (by linarith only [hw_im_lo])
    have hlog_w_gt1 : 1 < Real.log |w.im| := by
      have he : Real.exp 1 < |w.im| := by linarith only [Real.exp_one_lt_d9, hw_im_lo]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ < Real.log |w.im| := Real.log_lt_log (Real.exp_pos 1) he
    have hloglog_w_pos : 0 < Real.log (Real.log |w.im|) := Real.log_pos hlog_w_gt1
    have hDw_le : (Real.log |w.im|) ^ ((2 : ℝ) / 3) * (Real.log (Real.log |w.im|)) ^ ((1 : ℝ) / 3) ≤ D2Z := by
      have hlog_le : Real.log |w.im| ≤ Real.log (2 * Z) :=
        Real.log_le_log (by linarith only [hw_im_lo]) hw_im_hi
      have hloglog_le : Real.log (Real.log |w.im|) ≤ Real.log (Real.log (2 * Z)) :=
        Real.log_le_log hlog_w_pos hlog_le
      rw [hD2Z_def]
      exact mul_le_mul
        (Real.rpow_le_rpow hlog_w_pos.le hlog_le (by norm_num))
        (Real.rpow_le_rpow hloglog_w_pos.le hloglog_le (by norm_num))
        (Real.rpow_nonneg hloglog_w_pos.le _)
        (Real.rpow_nonneg hlog2Z_pos.le _)
    have hDw_pos : 0 < (Real.log |w.im|) ^ ((2 : ℝ) / 3) * (Real.log (Real.log |w.im|)) ^ ((1 : ℝ) / 3) :=
      mul_pos (Real.rpow_pos_of_pos hlog_w_pos _) (Real.rpow_pos_of_pos hloglog_w_pos _)
    have hσ_le : 1 - c_vk / ((Real.log |w.im|) ^ ((2 : ℝ) / 3) *
        (Real.log (Real.log |w.im|)) ^ ((1 : ℝ) / 3)) ≤ w.re := by
      have hdiv : c_vk / D2Z ≤ c_vk / ((Real.log |w.im|) ^ ((2 : ℝ) / 3) *
          (Real.log (Real.log |w.im|)) ^ ((1 : ℝ) / 3)) :=
        div_le_div_of_nonneg_left hc_vk.le hDw_pos hDw_le
      linarith only [hdiv, hw_re, hs_lo, hσ₀_def, hη_def]
    obtain ⟨hLne, hlogd⟩ := hVK ψ w hw_im_lo hσ_le (by linarith only [hw_re, hs_hi, hc_le2])
    have hnorm : ‖-(deriv (DirichletCharacter.LFunction ψ) w / DirichletCharacter.LFunction ψ w)‖ ≤ K := by
      rw [norm_neg, hK_def]
      calc ‖deriv (DirichletCharacter.LFunction ψ) w / DirichletCharacter.LFunction ψ w‖
          ≤ C_vk * (Real.log (|w.im| + 2)) ^ k := hlogd
        _ ≤ C_vk * (Real.log (2 * Z + 2)) ^ k := by
          gcongr
          exact Real.log_nonneg (by linarith only [hw_im_lo])
    exact ⟨hw_ne1, hLne, hnorm⟩
  -- Invoke Selberg.perron_contour_shift_bound
  let g : ℂ → ℂ := fun s =>
    -(deriv (DirichletCharacter.LFunction ψ) (s + (τ : ℂ) * I) /
      DirichletCharacter.LFunction ψ (s + (τ : ℂ) * I))
  have hg_diff : DifferentiableOn ℂ g {s : ℂ | σ₀ ≤ s.re ∧ s.re ≤ c ∧ |s.im| ≤ T} :=
    differentiableOn_neg_logDeriv_LFunction r ψ τ σ₀ c T
      (fun s h1 h2 h3 => ⟨(hVK_rect s h1 h2 h3).1, (hVK_rect s h1 h2 h3).2.1⟩)
  have hg_bd : ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ c → |s.im| ≤ T → ‖g s‖ ≤ K :=
    fun s h1 h2 h3 => (hVK_rect s h1 h2 h3).2.2
  have hshift := Selberg.perron_contour_shift_bound g σ₀ c T (X : ℝ) K
    hσ₀_pos hσ₀_lt_c hT_pos hX_gt1 hK_nn hg_diff hg_bd
  -- Rewrite integrand to match g ((c : ℂ) + (t : ℂ) * I)
  have hint_eq :
      (∫ t in (-T)..T,
        (-(deriv (DirichletCharacter.LFunction ψ)
            ((c : ℂ) + ((t + τ : ℝ) : ℂ) * I) /
          DirichletCharacter.LFunction ψ
            ((c : ℂ) + ((t + τ : ℝ) : ℂ) * I))) *
          (X : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) /
          ((c : ℂ) + (t : ℂ) * I)) =
      (∫ t in (-T)..T,
        g ((c : ℂ) + (t : ℂ) * I) * (X : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) /
          ((c : ℂ) + (t : ℂ) * I)) := by
    congr 1
    ext t
    have harg : ((c : ℂ) + (t : ℂ) * I) + (τ : ℂ) * I = (c : ℂ) + ((t + τ : ℝ) : ℂ) * I := by
      push_cast; ring
    simp only [g, harg]
  -- Bound K in terms of L
  have hK_le : K ≤ C_vk * (2 : ℝ) ^ k * L ^ k := by
    rw [hK_def]
    have h2Z2 : 2 * Z + 2 ≤ Z ^ 2 := by nlinarith only [hZ3]
    have hlog_le : Real.log (2 * Z + 2) ≤ 2 * L := by
      calc Real.log (2 * Z + 2) ≤ Real.log (Z ^ 2) := Real.log_le_log (by linarith only [hZ3]) h2Z2
        _ = 2 * L := by rw [Real.log_pow, ← hL_def]; push_cast; rfl
    have hpow_le : (Real.log (2 * Z + 2)) ^ k ≤ (2 * L) ^ k :=
      pow_le_pow_left₀ (Real.log_nonneg (by linarith only [hZ3])) hlog_le k
    calc C_vk * (Real.log (2 * Z + 2)) ^ k
        ≤ C_vk * (2 * L) ^ k := mul_le_mul_of_nonneg_left hpow_le hC_vk.le
      _ = C_vk * (2 : ℝ) ^ k * L ^ k := by rw [mul_pow]; ring
  -- Bound Term 1 (vertical side): K * (2 * X^σ₀ * log (2*T/σ₀ + 1)) ≤ X / (2 * (log X)^2)
  have hterm1 : K * (2 * (X : ℝ) ^ σ₀ * Real.log (2 * T / σ₀ + 1)) ≤
      (X : ℝ) / (2 * (Real.log (X : ℝ)) ^ 2) := by
    -- log (2*T/σ₀ + 1) ≤ 2 * L
    have hlogT_le : Real.log (2 * T / σ₀ + 1) ≤ 2 * L := by
      have hT_le_X : T ≤ (X : ℝ) := by
        rw [hT_def]
        exact (Real.sqrt_le_left hX_pos.le).2 (by nlinarith only [hX_ge_8])
      have hdiv : 2 * T / σ₀ ≤ 4 * (X : ℝ) := by
        rw [div_le_iff₀ hσ₀_pos]; nlinarith only [hT_le_X, hσ₀_ge_half]
      have harg : 2 * T / σ₀ + 1 ≤ (X : ℝ) ^ 2 := by nlinarith only [hdiv, hX_ge_8]
      calc Real.log (2 * T / σ₀ + 1) ≤ Real.log ((X : ℝ) ^ 2) :=
            Real.log_le_log (by positivity) harg
        _ = 2 * Real.log (X : ℝ) := by rw [Real.log_pow]; push_cast; rfl
        _ ≤ 2 * L := by linarith only [hlogX_hi]
    -- η * log X ≥ a_vert * L^(ε/2)
    have hD2Z_upper : D2Z ≤ (2 * L) ^ ((2 : ℝ) / 3 + ε / 2) := by
      have hlog2Z_le : Real.log (2 * Z) ≤ 2 * L := by
        have h2Z : 2 * Z ≤ Z ^ 2 := by nlinarith only [hZ3]
        calc Real.log (2 * Z) ≤ Real.log (Z ^ 2) := Real.log_le_log (by linarith only [hZ3]) h2Z
          _ = 2 * L := by rw [Real.log_pow, ← hL_def]; push_cast; rfl
      have hll_third : (Real.log (Real.log (2 * Z))) ^ ((1 : ℝ) / 3) ≤
          (Real.log (2 * Z)) ^ (ε / 2) := by
        calc (Real.log (Real.log (2 * Z))) ^ ((1 : ℝ) / 3)
            ≤ ((Real.log (2 * Z)) ^ ((3 : ℝ) * ε / 2)) ^ ((1 : ℝ) / 3) :=
              Real.rpow_le_rpow (by linarith only [hll1]) hll_rpow (by norm_num)
          _ = (Real.log (2 * Z)) ^ (((3 : ℝ) * ε / 2) * ((1 : ℝ) / 3)) :=
              (Real.rpow_mul hlog2Z_pos.le _ _).symm
          _ = (Real.log (2 * Z)) ^ (ε / 2) := by congr 1; ring
      calc D2Z = (Real.log (2 * Z)) ^ ((2 : ℝ) / 3) * (Real.log (Real.log (2 * Z))) ^ ((1 : ℝ) / 3) := hD2Z_def
        _ ≤ (Real.log (2 * Z)) ^ ((2 : ℝ) / 3) * (Real.log (2 * Z)) ^ (ε / 2) :=
          mul_le_mul_of_nonneg_left hll_third (Real.rpow_nonneg hlog2Z_pos.le _)
        _ = (Real.log (2 * Z)) ^ ((2 : ℝ) / 3 + ε / 2) := (Real.rpow_add hlog2Z_pos _ _).symm
        _ ≤ (2 * L) ^ ((2 : ℝ) / 3 + ε / 2) :=
          Real.rpow_le_rpow hlog2Z_pos.le hlog2Z_le (by linarith only [hε])
    have hη_logX : a_vert * L ^ (ε / 2) ≤ η * Real.log (X : ℝ) := by
      have h2L_split : (2 * L) ^ ((2 : ℝ) / 3 + ε / 2) =
          (2 : ℝ) ^ ((2 : ℝ) / 3 + ε / 2) * L ^ ((2 : ℝ) / 3 + ε / 2) :=
        Real.mul_rpow (by norm_num) hLpos.le
      have hη_lo : c_vk / ((2 : ℝ) ^ ((2 : ℝ) / 3 + ε / 2) * L ^ ((2 : ℝ) / 3 + ε / 2)) ≤ η := by
        rw [hη_def, ← h2L_split]
        exact div_le_div_of_nonneg_left hc_vk.le hD2Z_pos hD2Z_upper
      have hprod := mul_le_mul hη_lo hlogX_lo (by positivity) hη_pos.le
      have hL_cancel : L ^ ((2 : ℝ) / 3 + ε) / L ^ ((2 : ℝ) / 3 + ε / 2) = L ^ (ε / 2) := by
        rw [← Real.rpow_sub hLpos]; congr 1; ring
      have heq : c_vk / ((2 : ℝ) ^ ((2 : ℝ) / 3 + ε / 2) * L ^ ((2 : ℝ) / 3 + ε / 2)) *
          ((1 / 2 : ℝ) * L ^ ((2 : ℝ) / 3 + ε)) = a_vert * L ^ (ε / 2) := by
        rw [ha_vert_def, ← hL_cancel]; ring
      rwa [heq] at hprod
    -- X^σ₀ = X * exp(-η * log X)
    have hXσ₀ : (X : ℝ) ^ σ₀ = (X : ℝ) * Real.exp (-(η * Real.log (X : ℝ))) := by
      rw [hσ₀_def, Real.rpow_def_of_pos hX_pos]
      have hmul : Real.log (X : ℝ) * (1 - η) = Real.log (X : ℝ) + -(η * Real.log (X : ℝ)) := by ring
      rw [hmul, Real.exp_add, Real.exp_log hX_pos]
    have hexp_inv : Real.exp (-(η * Real.log (X : ℝ))) ≤ (Real.exp (a_vert * L ^ (ε / 2)))⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.2 hη_logX)
    have hlogT_nn : 0 ≤ Real.log (2 * T / σ₀ + 1) := by
      have : 0 < 2 * T / σ₀ := by positivity
      exact Real.log_nonneg (by linarith only [this])
    have hlogX2 : (Real.log (X : ℝ)) ^ 2 ≤ L ^ 2 := by nlinarith only [hlogX_hi, hlogX_pos]
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (Real.log (X : ℝ)) ^ 2)]
    calc K * (2 * (X : ℝ) ^ σ₀ * Real.log (2 * T / σ₀ + 1)) * (2 * (Real.log (X : ℝ)) ^ 2)
        ≤ (C_vk * (2 : ℝ) ^ k * L ^ k) * (2 * ((X : ℝ) * (Real.exp (a_vert * L ^ (ε / 2)))⁻¹) * (2 * L)) *
            (2 * L ^ 2) := by
          rw [hXσ₀]
          have h1 : 2 * ((X : ℝ) * Real.exp (-(η * Real.log (X : ℝ)))) * Real.log (2 * T / σ₀ + 1) ≤
              2 * ((X : ℝ) * (Real.exp (a_vert * L ^ (ε / 2)))⁻¹) * (2 * L) := by
            gcongr
          have h2 : K * (2 * ((X : ℝ) * Real.exp (-(η * Real.log (X : ℝ)))) * Real.log (2 * T / σ₀ + 1)) ≤
              (C_vk * (2 : ℝ) ^ k * L ^ k) *
                (2 * ((X : ℝ) * (Real.exp (a_vert * L ^ (ε / 2)))⁻¹) * (2 * L)) :=
            mul_le_mul hK_le h1 (by positivity) (by positivity)
          exact mul_le_mul h2 (by linarith only [hlogX2]) (by positivity) (by positivity)
      _ = (8 * C_vk * (2 : ℝ) ^ k * L ^ (k + 3)) * (Real.exp (a_vert * L ^ (ε / 2)))⁻¹ * (X : ℝ) := by
          rw [pow_add L k 3]; ring
      _ ≤ Real.exp (a_vert * L ^ (ε / 2)) * (Real.exp (a_vert * L ^ (ε / 2)))⁻¹ * (X : ℝ) := by
          gcongr
      _ = (X : ℝ) := by rw [mul_inv_cancel₀ (Real.exp_pos _).ne', one_mul]
  -- Bound Term 2 (horizontal sides): K * (2 * X^c * (c - σ₀) / T) ≤ X / (2 * (log X)^2)
  have hterm2 : K * (2 * (X : ℝ) ^ c * (c - σ₀) / T) ≤
      (X : ℝ) / (2 * (Real.log (X : ℝ)) ^ 2) := by
    have hXc : (X : ℝ) ^ c = Real.exp 1 * (X : ℝ) := by
      rw [hc_def, Real.rpow_def_of_pos hX_pos]
      have hmul : Real.log (X : ℝ) * (1 + 1 / Real.log (X : ℝ)) = 1 + Real.log (X : ℝ) := by
        field_simp; ring
      rw [hmul, Real.exp_add, Real.exp_log hX_pos]
    have hT_lo : Real.exp ((1 / 4 : ℝ) * L ^ ((2 : ℝ) / 3 + ε)) ≤ T := by
      rw [hT_def, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hX_pos]
      exact Real.exp_le_exp.2 (by linarith only [hlogX_lo])
    have hc_sub_σ : c - σ₀ ≤ 2 := by linarith only [hc_le2, hσ₀_pos]
    have hc_sub_σ_nn : 0 ≤ c - σ₀ := sub_nonneg.2 hσ₀_lt_c.le
    have hlogX2 : (Real.log (X : ℝ)) ^ 2 ≤ L ^ 2 := by nlinarith only [hlogX_hi, hlogX_pos]
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (Real.log (X : ℝ)) ^ 2)]
    have hT_inv : T⁻¹ ≤ (Real.exp ((1 / 4 : ℝ) * L ^ ((2 : ℝ) / 3 + ε)))⁻¹ :=
      inv_anti₀ (Real.exp_pos _) hT_lo
    calc K * (2 * (X : ℝ) ^ c * (c - σ₀) / T) * (2 * (Real.log (X : ℝ)) ^ 2)
        ≤ (C_vk * (2 : ℝ) ^ k * L ^ k) *
            (2 * (Real.exp 1 * (X : ℝ)) * 2 * (Real.exp ((1 / 4 : ℝ) * L ^ ((2 : ℝ) / 3 + ε)))⁻¹) *
            (2 * L ^ 2) := by
          rw [hXc, div_eq_mul_inv]
          have h1 : 2 * (Real.exp 1 * (X : ℝ)) * (c - σ₀) * T⁻¹ ≤
              2 * (Real.exp 1 * (X : ℝ)) * 2 * (Real.exp ((1 / 4 : ℝ) * L ^ ((2 : ℝ) / 3 + ε)))⁻¹ := by
            gcongr
          have h2 : K * (2 * (Real.exp 1 * (X : ℝ)) * (c - σ₀) * T⁻¹) ≤
              (C_vk * (2 : ℝ) ^ k * L ^ k) *
                (2 * (Real.exp 1 * (X : ℝ)) * 2 * (Real.exp ((1 / 4 : ℝ) * L ^ ((2 : ℝ) / 3 + ε)))⁻¹) :=
            mul_le_mul hK_le h1 (by positivity) (by positivity)
          exact mul_le_mul h2 (by linarith only [hlogX2]) (by positivity) (by positivity)
      _ = (8 * Real.exp 1 * C_vk * (2 : ℝ) ^ k * L ^ (k + 2)) *
            (Real.exp ((1 / 4 : ℝ) * L ^ ((2 : ℝ) / 3 + ε)))⁻¹ * (X : ℝ) := by
          rw [pow_add L k 2]; ring
      _ ≤ Real.exp ((1 / 4 : ℝ) * L ^ ((2 : ℝ) / 3 + ε)) *
            (Real.exp ((1 / 4 : ℝ) * L ^ ((2 : ℝ) / 3 + ε)))⁻¹ * (X : ℝ) := by
          gcongr
      _ = (X : ℝ) := by rw [mul_inv_cancel₀ (Real.exp_pos _).ne', one_mul]
  -- Combine with the 1 / (2 * π) prefactor
  rw [← hT_def, ← hc_def, norm_mul, hint_eq]
  have hpi_norm : ‖(1 : ℂ) / (2 * (Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  rw [hpi_norm]
  have hpi_le : (1 : ℝ) / (2 * Real.pi) ≤ 1 / 2 := by
    have hpi1 : (1 : ℝ) ≤ Real.pi := by linarith only [Real.pi_gt_three]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith only [hpi1])
  have hsum : K * (2 * (X : ℝ) ^ σ₀ * Real.log (2 * T / σ₀ + 1) +
      2 * (X : ℝ) ^ c * (c - σ₀) / T) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
    have heq : K * (2 * (X : ℝ) ^ σ₀ * Real.log (2 * T / σ₀ + 1) +
        2 * (X : ℝ) ^ c * (c - σ₀) / T) =
        K * (2 * (X : ℝ) ^ σ₀ * Real.log (2 * T / σ₀ + 1)) +
        K * (2 * (X : ℝ) ^ c * (c - σ₀) / T) := by ring
    have hhalf : (X : ℝ) / (2 * (Real.log (X : ℝ)) ^ 2) +
        (X : ℝ) / (2 * (Real.log (X : ℝ)) ^ 2) = (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by ring
    rw [heq]
    linarith only [hterm1, hterm2, hhalf]
  calc (1 / (2 * Real.pi)) * ‖∫ t in (-T)..T,
          g ((c : ℂ) + (t : ℂ) * I) * (X : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) /
            ((c : ℂ) + (t : ℂ) * I)‖
      ≤ (1 / 2 : ℝ) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) :=
        mul_le_mul hpi_le (hshift.trans hsum) (norm_nonneg _) (by norm_num)
    _ = (X : ℝ) / (2 * (Real.log (X : ℝ)) ^ 2) := by ring

end ErdosDiscrepancy.Impl.BorweinChoiCoons.PrimeSums.PerronTwist
end
