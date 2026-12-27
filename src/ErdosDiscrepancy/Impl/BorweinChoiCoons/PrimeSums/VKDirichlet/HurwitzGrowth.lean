import Mathlib
import ErdosDiscrepancy.Impl.BorweinChoiCoons.PrimeSums.VKDirichlet.ExpSumLargeLambda
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumSmallLambda
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumMidLambda
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambda

set_option maxHeartbeats 1600000

noncomputable section

open scoped BigOperators Classical
open Complex Filter Topology

namespace ErdosDiscrepancy.Impl.BorweinChoiCoons.PrimeSums

/-! # Growth bound for the Hurwitz zeta difference and the Riemann zeta function

Formalization of card `M04B1B` (Ford arXiv:1910.08209 Theorem 1 / Khale arXiv:2210.06457 (2.4)).
We combine the mainline Vinogradov–Korobov exponential sum bounds for all `λ ≥ 1` with
Kusmin–Landau for `N ≥ t`, discrete Abel summation, cubic-decay dyadic summation, and
first-order Euler–Maclaurin analytic continuation.
-/

/-- The Hurwitz zeta difference `ζ(s, u) - ζ(s) = ∑'_{n ≥ 0} ((n + u)^{-s} - (n + 1)^{-s})`. -/
noncomputable def hurwitzDiff (u : ℝ) (s : ℂ) : ℂ :=
  ∑' n : ℕ, (((n : ℂ) + (u : ℂ)) ^ (-s) - (((n + 1 : ℕ) : ℂ)) ^ (-s))

/-- Statement of card `M04B1B`: Vinogradov–Korobov growth bound for `hurwitzDiff u s` and
`riemannZeta s` on `1/2 ≤ Re s ≤ 1`, `3 ≤ |Im s|`. -/
def VKHurwitzGrowthStatement : Prop :=
  ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
    (∀ (u : ℝ), 0 < u → u ≤ 1 → ∀ s : ℂ,
      (1 / 2 : ℝ) ≤ s.re → s.re ≤ 1 → 3 ≤ |s.im| →
        ‖hurwitzDiff u s‖ ≤
          A * u⁻¹ * |s.im| ^ (B * (1 - s.re) ^ ((3 : ℝ) / 2)) *
            (Real.log |s.im|) ^ ((2 : ℝ) / 3)) ∧
    (∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re → s.re ≤ 1 → 3 ≤ |s.im| →
        ‖riemannZeta s‖ ≤
          A * |s.im| ^ (B * (1 - s.re) ^ ((3 : ℝ) / 2)) *
            (Real.log |s.im|) ^ ((2 : ℝ) / 3))

private lemma norm_ofReal_cpow_of_pos {x : ℝ} (hx : 0 < x) (s : ℂ) :
    ‖(x : ℂ) ^ s‖ = x ^ s.re := by
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [Complex.cpow_def_of_ne_zero hx0, Real.rpow_def_of_pos hx,
    ← Complex.ofReal_log hx.le, Complex.norm_eq_abs, Complex.abs_exp]
  simp [mul_comm]

private lemma sum_Ioc_add_Ioc (f : ℕ → ℂ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    ∑ n ∈ Finset.Ioc a b, f n + ∑ n ∈ Finset.Ioc b c, f n = ∑ n ∈ Finset.Ioc a c, f n := by
  have hunion : Finset.Ioc a b ∪ Finset.Ioc b c = Finset.Ioc a c := by
    ext n; simp only [Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Ioc a b) (Finset.Ioc b c) := by
    rw [Finset.disjoint_left]
    intro n h1 h2; simp only [Finset.mem_Ioc] at h1 h2; omega
  rw [← Finset.sum_union hdisj, hunion]

/-! ## Section 1: Unified exponential sum bound for all `λ ≥ 1` -/

private lemma vk_exp_sum_all_lambda :
    ∃ C D : ℝ, 0 < C ∧ 1 ≤ D ∧
      ∀ (N : ℕ), 2 ≤ N → ∀ t : ℝ, (N : ℝ) ≤ t →
        ∀ (R : ℕ), N < R → R ≤ 2 * N → ∀ u : ℝ, 0 < u → u ≤ 1 →
          ‖∑ n ∈ Finset.Ioc N R, ((n : ℂ) + (u : ℂ)) ^ (-(t : ℂ) * Complex.I)‖
            ≤ C * (N : ℝ) ^ (1 - 1 / (D * (Real.log t / Real.log N) ^ 2)) := by
  obtain ⟨C₁, c₁, hC₁, hc₁, h₁⟩ :=
    ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.vk_exp_sum_small_lambda
  obtain ⟨C₂, c₂, hC₂, hc₂, h₂⟩ :=
    ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.vk_exp_sum_mid_lambda
  obtain ⟨C₃, D₃, hC₃, hD₃, h₃⟩ :=
    ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.vk_exp_sum_large_lambda
  let D : ℝ := max 1 (max D₃ (max (1 / c₁) (1 / c₂)))
  let C : ℝ := max C₃ (max C₁ C₂)
  have hD1 : 1 ≤ D := le_max_left _ _
  have hDpos : 0 < D := lt_of_lt_of_le zero_lt_one hD1
  have hCpos : 0 < C := lt_of_lt_of_le hC₃ (le_max_left _ _)
  refine ⟨C, D, hCpos, hD1, ?_⟩
  intro N hN t htN R hNR hR2N u hu0 hu1
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlogt_ge : Real.log (N : ℝ) ≤ Real.log t := Real.log_le_log hNpos htN
  have hlam1 : 1 ≤ Real.log t / Real.log (N : ℝ) := (one_le_div hlogN).2 hlogt_ge
  have hlam2 : 1 ≤ (Real.log t / Real.log (N : ℝ)) ^ 2 := by nlinarith
  have hlam2_pos : 0 < (Real.log t / Real.log (N : ℝ)) ^ 2 := by linarith
  by_cases hle1 : Real.log t / Real.log (N : ℝ) ≤ 13 / 5
  · have hb := h₁ N hN t htN hle1 R hNR hR2N u hu0 hu1
    have hDc1 : 1 / c₁ ≤ D :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hprod : 1 / c₁ ≤ D * (Real.log t / Real.log (N : ℝ)) ^ 2 :=
      le_trans hDc1 (le_mul_of_one_le_right hDpos.le hlam2)
    have hinv : 1 / (D * (Real.log t / Real.log (N : ℝ)) ^ 2) ≤ c₁ := by
      have := one_div_le_one_div_of_le (by positivity : 0 < 1 / c₁) hprod
      simpa [one_div_one_div] using this
    have hpow : (N : ℝ) ^ (1 - c₁) ≤
        (N : ℝ) ^ (1 - 1 / (D * (Real.log t / Real.log (N : ℝ)) ^ 2)) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have hC1le : C₁ ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
    exact le_trans hb (mul_le_mul hC1le hpow (Real.rpow_nonneg hNpos.le _) hCpos.le)
  · by_cases hle2 : Real.log t / Real.log (N : ℝ) ≤ 87
    · have hge1 : (13 : ℝ) / 5 ≤ Real.log t / Real.log (N : ℝ) := le_of_not_ge hle1
      have hb := h₂ N hN t htN hle2 hge1 R hNR hR2N u hu0 hu1
      have hDc2 : 1 / c₂ ≤ D :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      have hprod : 1 / c₂ ≤ D * (Real.log t / Real.log (N : ℝ)) ^ 2 :=
        le_trans hDc2 (le_mul_of_one_le_right hDpos.le hlam2)
      have hinv : 1 / (D * (Real.log t / Real.log (N : ℝ)) ^ 2) ≤ c₂ := by
        have := one_div_le_one_div_of_le (by positivity : 0 < 1 / c₂) hprod
        simpa [one_div_one_div] using this
      have hpow : (N : ℝ) ^ (1 - c₂) ≤
          (N : ℝ) ^ (1 - 1 / (D * (Real.log t / Real.log (N : ℝ)) ^ 2)) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      have hC2le : C₂ ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
      exact le_trans hb (mul_le_mul hC2le hpow (Real.rpow_nonneg hNpos.le _) hCpos.le)
    · have hge87 : (87 : ℝ) ≤ Real.log t / Real.log (N : ℝ) := le_of_not_ge hle2
      have hb := h₃ N hN t htN hge87 R hNR hR2N u hu0 hu1
      have hD3le : D₃ ≤ D := le_trans (le_max_left _ _) (le_max_right _ _)
      have hinv : 1 / (D * (Real.log t / Real.log (N : ℝ)) ^ 2) ≤
          1 / (D₃ * (Real.log t / Real.log (N : ℝ)) ^ 2) :=
        one_div_le_one_div_of_le (mul_pos hD₃ hlam2_pos) (mul_le_mul_of_nonneg_right hD3le hlam2_pos.le)
      have hpow : (N : ℝ) ^ (1 - 1 / (D₃ * (Real.log t / Real.log (N : ℝ)) ^ 2)) ≤
          (N : ℝ) ^ (1 - 1 / (D * (Real.log t / Real.log (N : ℝ)) ^ 2)) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      have hC3le : C₃ ≤ C := le_max_left _ _
      exact le_trans hb (mul_le_mul hC3le hpow (Real.rpow_nonneg hNpos.le _) hCpos.le)

/-! ## Section 2: Discrete Abel summation -/

private lemma abel_summation_Ioc {N R : ℕ} (hNR : N < R) (b : ℕ → ℝ) (a : ℕ → ℂ) (M : ℝ)
    (hM : 0 ≤ M)
    (hb_nn : ∀ n ∈ Finset.Ioc N R, 0 ≤ b n)
    (hb_anti : ∀ n, N < n → n < R → b (n + 1) ≤ b n)
    (hS : ∀ m ∈ Finset.Ioc N R, ‖∑ k ∈ Finset.Ioc N m, a k‖ ≤ M) :
    ‖∑ n ∈ Finset.Ioc N R, ((b n : ℂ) * a n)‖ ≤ b (N + 1) * M := by
  let L : ℕ := R - N
  have hL : 0 < L := Nat.sub_pos_of_lt hNR
  let S : ℕ → ℂ := fun k => ∑ j ∈ Finset.range k, a (N + 1 + j)
  have hS_norm : ∀ k, k ≤ L → ‖S k‖ ≤ M := by
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0; simp [S, hM]
    · have heq : S k = ∑ m ∈ Finset.Ioc N (N + k), a m := by
        have hIoc : Finset.Ioc N (N + k) = Finset.Ico (N + 1) (N + 1 + k) := by
          ext m; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
        rw [hIoc, Finset.sum_Ico_eq_sum_range]
        have hlen : N + 1 + k - (N + 1) = k := by omega
        rw [hlen]
      rw [heq]
      exact hS (N + k) (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
  have hsum_eq : ∑ n ∈ Finset.Ioc N R, ((b n : ℂ) * a n) =
      ∑ j ∈ Finset.range L, ((b (N + 1 + j) : ℂ) * a (N + 1 + j)) := by
    have hIoc : Finset.Ioc N R = Finset.Ico (N + 1) (R + 1) := by
      ext m; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
    rw [hIoc, Finset.sum_Ico_eq_sum_range]
    have hlen : R + 1 - (N + 1) = L := by omega
    rw [hlen]
  have hparts : ∑ j ∈ Finset.range L, ((b (N + 1 + j) : ℂ) * a (N + 1 + j)) =
      (b (N + L) : ℂ) * S L +
        ∑ j ∈ Finset.range (L - 1), ((b (N + 1 + j) - b (N + 2 + j) : ℝ) : ℂ) * S (j + 1) := by
    have hp := Finset.sum_range_by_parts (fun j => (b (N + 1 + j) : ℂ)) (fun j => a (N + 1 + j)) L
    simp only [smul_eq_mul] at hp
    rw [hp]
    have h1 : N + 1 + (L - 1) = N + L := by omega
    rw [h1, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have h2 : N + 1 + (j + 1) = N + 2 + j := by omega
    rw [h2]
    push_cast
    ring
  rw [hsum_eq, hparts]
  have hNL : N + L = R := by omega
  have hbR : 0 ≤ b (N + L) := by
    rw [hNL]; exact hb_nn R (Finset.mem_Ioc.mpr ⟨hNR, le_rfl⟩)
  have htri : ‖(b (N + L) : ℂ) * S L +
      ∑ j ∈ Finset.range (L - 1), ((b (N + 1 + j) - b (N + 2 + j) : ℝ) : ℂ) * S (j + 1)‖
      ≤ b (N + L) * M + ∑ j ∈ Finset.range (L - 1), (b (N + 1 + j) - b (N + 2 + j)) * M := by
    refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hbR]
      exact mul_le_mul_of_nonneg_left (hS_norm L le_rfl) hbR
    · refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j hj => ?_)
      have hjL : j < L - 1 := Finset.mem_range.mp hj
      have hdiff_nn : 0 ≤ b (N + 1 + j) - b (N + 2 + j) := by
        have := hb_anti (N + 1 + j) (by omega) (by omega)
        have heq : N + 1 + j + 1 = N + 2 + j := by omega
        rw [heq] at this
        linarith
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hdiff_nn]
      exact mul_le_mul_of_nonneg_left (hS_norm (j + 1) (by omega)) hdiff_nn
  have htele : b (N + L) * M +
      ∑ j ∈ Finset.range (L - 1), (b (N + 1 + j) - b (N + 2 + j)) * M = b (N + 1) * M := by
    rw [← Finset.sum_mul]
    have ht : ∑ j ∈ Finset.range (L - 1), (b (N + 1 + j) - b (N + 2 + j)) =
        b (N + 1) - b (N + L) := by
      have hneg := Finset.sum_range_sub (fun j => b (N + 1 + j)) (L - 1)
      have h1 : N + 1 + (L - 1) = N + L := by omega
      rw [h1, add_zero] at hneg
      have hrev : ∑ j ∈ Finset.range (L - 1), (b (N + 1 + j) - b (N + 2 + j)) =
          -(∑ j ∈ Finset.range (L - 1), (b (N + 1 + (j + 1)) - b (N + 1 + j))) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have h2 : N + 1 + (j + 1) = N + 2 + j := by omega
        rw [h2]; ring
      rw [hrev, hneg]; ring
    rw [ht]; ring
  linarith

private lemma cpow_neg_split {x : ℝ} (hx : 0 < x) (s : ℂ) :
    (x : ℂ) ^ (-s) = ((x ^ (-s.re) : ℝ) : ℂ) * (x : ℂ) ^ (-(s.im : ℂ) * Complex.I) := by
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [Complex.ofReal_cpow hx.le, ← Complex.cpow_add _ _ hx0]
  congr 1
  apply Complex.ext <;> simp

private lemma norm_sum_cpow_Ioc_le {N R : ℕ} (hN : 1 ≤ N) (hNR : N < R)
    {u : ℝ} (hu : 0 < u) {s : ℂ} (hσ : 0 ≤ s.re) {M : ℝ} (hM : 0 ≤ M)
    (hS : ∀ m ∈ Finset.Ioc N R,
      ‖∑ k ∈ Finset.Ioc N m, ((k : ℂ) + (u : ℂ)) ^ (-(s.im : ℂ) * Complex.I)‖ ≤ M) :
    ‖∑ n ∈ Finset.Ioc N R, ((n : ℂ) + (u : ℂ)) ^ (-s)‖ ≤ (N : ℝ) ^ (-s.re) * M := by
  have hrewrite : ∑ n ∈ Finset.Ioc N R, ((n : ℂ) + (u : ℂ)) ^ (-s) =
      ∑ n ∈ Finset.Ioc N R, ((((n : ℝ) + u) ^ (-s.re) : ℝ) : ℂ) *
        ((n : ℂ) + (u : ℂ)) ^ (-(s.im : ℂ) * Complex.I) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnpos : (0 : ℝ) < (n : ℝ) + u := by
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have hcast : ((n : ℂ) + (u : ℂ)) = (((n : ℝ) + u : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, cpow_neg_split hnpos s]
  rw [hrewrite]
  have habel := abel_summation_Ioc hNR
    (fun n => ((n : ℝ) + u) ^ (-s.re))
    (fun n => ((n : ℂ) + (u : ℂ)) ^ (-(s.im : ℂ) * Complex.I)) M hM
    (fun n _ => Real.rpow_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]) _)
    (fun n hn _ => by
      have hpos : (0 : ℝ) < (n : ℝ) + u := by
        have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith
      have hle : (n : ℝ) + u ≤ ((n + 1 : ℕ) : ℝ) + u := by push_cast; linarith
      exact Real.rpow_le_rpow_of_nonpos hpos hle (by linarith))
    hS
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNle : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) + u := by push_cast; linarith
  have hb_le : (((N + 1 : ℕ) : ℝ) + u) ^ (-s.re) ≤ (N : ℝ) ^ (-s.re) :=
    Real.rpow_le_rpow_of_nonpos hNpos hNle (by linarith)
  exact le_trans habel (mul_le_mul_of_nonneg_right hb_le hM)

/-! ## Section 3: Kusmin–Landau bound for `N ≥ t` -/

private lemma norm_sum_cpow_Ioc_ge_t {N R : ℕ} {t u : ℝ}
    (ht : 3 ≤ t) (hNt : t ≤ (N : ℝ)) (_hNR : N < R) (hR2N : R ≤ 2 * N)
    (hu0 : 0 < u) (hu1 : u ≤ 1) :
    ‖∑ n ∈ Finset.Ioc N R, ((n : ℂ) + (u : ℂ)) ^ (-(t : ℂ) * Complex.I)‖
      ≤ 96 * Real.pi * (N : ℝ) / t := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN2 : 2 ≤ N := by
    have : (2 : ℝ) < (N : ℝ) := by linarith
    exact_mod_cast this.le
  rw [ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.sum_cpow_eq N R t u hN2 hu0]
  let g : ℝ → ℝ :=
    ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.logPhase t u
  let ρ : ℝ := t / (2 * Real.pi * ((R : ℝ) + 1))
  have hρ_pos : 0 < ρ := by positivity
  have hderiv_eq : ∀ x ∈ Set.Icc (N : ℝ) (R : ℝ),
      HasDerivAt g (-t / (2 * Real.pi * (x + u))) x := by
    intro x hx
    have hxu : (0 : ℝ) < x + u := by linarith [hx.1]
    have hlog : HasDerivAt (fun y : ℝ => Real.log (y + u)) ((x + u)⁻¹) x := by
      have h1 : HasDerivAt (fun y : ℝ => y + u) 1 x := (hasDerivAt_id x).add_const u
      simpa using h1.log hxu.ne'
    have hscaled : HasDerivAt (fun y : ℝ => -(t / (2 * Real.pi)) * Real.log (y + u))
        (-(t / (2 * Real.pi)) * (x + u)⁻¹) x := hlog.const_mul _
    have hfun : (fun y : ℝ => -(t / (2 * Real.pi)) * Real.log (y + u)) = g := by
      ext y
      simp only [g,
        ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.logPhase]
    rw [hfun] at hscaled
    convert hscaled using 1
    field_simp [Real.pi_ne_zero, hxu.ne']
  have hderiv_val : ∀ x ∈ Set.Icc (N : ℝ) (R : ℝ),
      deriv g x = -t / (2 * Real.pi * (x + u)) :=
    fun x hx => (hderiv_eq x hx).deriv
  have habs_deriv : ∀ x ∈ Set.Icc (N : ℝ) (R : ℝ),
      |deriv g x| = t / (2 * Real.pi * (x + u)) := by
    intro x hx
    rw [hderiv_val x hx]
    have hxu : (0 : ℝ) < x + u := by linarith [hx.1]
    rw [neg_div, abs_neg, abs_of_pos (by positivity)]
  have hCD : ContDiffOn ℝ 1 g (Set.Icc (N : ℝ) (R : ℝ)) := by
    have hfun : g = fun y : ℝ => -(t / (2 * Real.pi)) * Real.log (y + u) := by
      ext y
      simp only [g,
        ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.logPhase]
    rw [hfun]
    refine contDiffOn_const.mul ?_
    refine ContDiffOn.log (contDiffOn_id.add contDiffOn_const) ?_
    intro x hx
    linarith [hx.1]
  have hanti : AntitoneOn (fun x => |deriv g x|) (Set.Icc (N : ℝ) (R : ℝ)) := by
    intro x hx y hy hxy
    dsimp only
    rw [habs_deriv x hx, habs_deriv y hy]
    have hxu : (0 : ℝ) < x + u := by linarith [hx.1]
    exact div_le_div_of_nonneg_left (by linarith) (by positivity) (by nlinarith [Real.pi_pos])
  have hlower : ∀ x ∈ Set.Icc (N : ℝ) (R : ℝ), ρ ≤ |deriv g x| := by
    intro x hx
    rw [habs_deriv x hx]
    have hxu : (0 : ℝ) < x + u := by linarith [hx.1]
    exact div_le_div_of_nonneg_left (by linarith) (by positivity)
      (by nlinarith [Real.pi_pos, hx.2, hu1])
  have hupper : ∀ x ∈ Set.Icc (N : ℝ) (R : ℝ), |deriv g x| ≤ 1 / 2 := by
    intro x hx
    rw [habs_deriv x hx]
    have hxu : (0 : ℝ) < x + u := by linarith [hx.1]
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hx.1, hNt, hu0, hpi]
  have hKL := ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.kusmin_landau_aux
    g N R ρ ⟨hρ_pos, hCD, Or.inr hanti, hlower, hupper⟩
  have hR1 : (R : ℝ) + 1 ≤ 3 * (N : ℝ) := by
    have h1 : (R : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hR2N
    have h2 : (1 : ℝ) ≤ (N : ℝ) := by linarith
    linarith
  calc ‖∑ n ∈ Finset.Ioc N R,
        ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.expPhase (g n)‖
      ≤ 16 / ρ := hKL
    _ = 32 * Real.pi * ((R : ℝ) + 1) / t := by
        dsimp [ρ]
        field_simp [Real.pi_ne_zero, (by linarith : t ≠ 0)]
        ring
    _ ≤ 32 * Real.pi * (3 * (N : ℝ)) / t := by
        gcongr
    _ = 96 * Real.pi * (N : ℝ) / t := by ring

/-! ## Section 4: Cubic decay and lower/upper dyadic summation -/

private lemma cubic_decay_ineq {a c x : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (hx : 0 ≤ x) :
    c * x - a * x ^ 3 ≤
      2 * a * (Real.sqrt (c / (3 * a))) ^ 3 - a * |x - Real.sqrt (c / (3 * a))| ^ 3 := by
  set y := Real.sqrt (c / (3 * a))
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have hysq : y ^ 2 = c / (3 * a) := Real.sq_sqrt (div_nonneg hc (by linarith))
  have hc_eq : c = 3 * a * y ^ 2 := by
    rw [hysq]; field_simp [ha.ne']
  have habs_le : |x - y| ≤ x + 2 * y := by
    rw [abs_le]; constructor <;> linarith
  have hcub : |x - y| ^ 3 ≤ (x - y) ^ 2 * (x + 2 * y) := by
    have h1 : |x - y| ^ 3 = |x - y| ^ 2 * |x - y| := by ring
    rw [h1, _root_.sq_abs]
    exact mul_le_mul_of_nonneg_left habs_le (sq_nonneg _)
  have hid : 2 * a * y ^ 3 - (c * x - a * x ^ 3) = a * ((x - y) ^ 2 * (x + 2 * y)) := by
    rw [hc_eq]; ring
  nlinarith

private lemma nat_card_Icc_real_interval (a b : ℝ) (hab : a ≤ b) :
    (((Finset.Icc 0 (Nat.ceil b + 1)).filter (fun k : ℕ => a ≤ (k : ℝ) ∧ (k : ℝ) ≤ b)).card : ℝ)
      ≤ b - a + 2 := by
  let S := (Finset.Icc 0 (Nat.ceil b + 1)).filter (fun k : ℕ => a ≤ (k : ℝ) ∧ (k : ℝ) ≤ b)
  by_cases hS : S.Nonempty
  · let kmin := S.min' hS
    let kmax := S.max' hS
    have hmin_mem : kmin ∈ S := Finset.min'_mem S hS
    have hmax_mem : kmax ∈ S := Finset.max'_mem S hS
    have hsub : S ⊆ Finset.Icc kmin kmax := by
      intro k hk
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le S k hk, Finset.le_max' S k hk⟩
    have hcard_le : S.card ≤ kmax - kmin + 1 := by
      calc S.card ≤ (Finset.Icc kmin kmax).card := Finset.card_le_card hsub
        _ = kmax + 1 - kmin := Nat.card_Icc kmin kmax
        _ = kmax - kmin + 1 := by
            have : kmin ≤ kmax := Finset.min'_le S kmax hmax_mem
            omega
    have hmin_ge : a ≤ (kmin : ℝ) := (Finset.mem_filter.mp hmin_mem).2.1
    have hmax_le : (kmax : ℝ) ≤ b := (Finset.mem_filter.mp hmax_mem).2.2
    have hle_nat : kmin ≤ kmax := Finset.min'_le S kmax hmax_mem
    have hcast : ((kmax - kmin + 1 : ℕ) : ℝ) = (kmax : ℝ) - (kmin : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_sub hle_nat, Nat.cast_one]
    have h1 : (S.card : ℝ) ≤ ((kmax - kmin + 1 : ℕ) : ℝ) := by exact_mod_cast hcard_le
    linarith
  · change (S.card : ℝ) ≤ b - a + 2
    rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    simp only [Finset.card_empty, Nat.cast_zero]
    linarith

private lemma shell_exp_sum_bound {D L y : ℝ} (hD : 1 ≤ D) (hL : 1 ≤ L) (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, Real.exp (-(1 / (D * L ^ 2)) * |(k : ℝ) * Real.log 2 - y| ^ 3)
      ≤ (16 / Real.log 2) * D ^ ((1 : ℝ) / 3) * L ^ ((2 : ℝ) / 3) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hDpos : 0 < D := by linarith
  have hLpos : 0 < L := by linarith
  let h : ℝ := (D * L ^ 2) ^ ((1 : ℝ) / 3)
  have hh_ge1 : 1 ≤ h := Real.one_le_rpow (by nlinarith) (by norm_num)
  have hh_pos : 0 < h := by linarith
  have hh_cub : h ^ 3 = D * L ^ 2 := by
    dsimp [h]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hh_eq : h = D ^ ((1 : ℝ) / 3) * L ^ ((2 : ℝ) / 3) := by
    dsimp [h]
    rw [Real.mul_rpow hDpos.le (sq_nonneg L), ← Real.rpow_natCast L 2, ← Real.rpow_mul hLpos.le]
    norm_num
  let mOf : ℕ → ℕ := fun k => ⌊|(k : ℝ) * Real.log 2 - y| / h⌋₊
  let S := Finset.Icc 1 K
  let Mmax : ℕ := S.sup mOf
  have hterm : ∀ k ∈ S,
      Real.exp (-(1 / (D * L ^ 2)) * |(k : ℝ) * Real.log 2 - y| ^ 3)
        ≤ (Real.exp (-1)) ^ (mOf k) := by
    intro k _
    have hm_le : (mOf k : ℝ) ≤ |(k : ℝ) * Real.log 2 - y| / h :=
      Nat.floor_le (div_nonneg (abs_nonneg _) hh_pos.le)
    have hcub : (mOf k : ℝ) ^ 3 ≤ (|(k : ℝ) * Real.log 2 - y| / h) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hm_le 3
    have hm_le_cub : (mOf k : ℝ) ≤ (mOf k : ℝ) ^ 3 := by
      rcases eq_or_ne (mOf k) 0 with h0 | hne
      · simp [h0]
      · have h1 : (1 : ℝ) ≤ (mOf k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
        have hsq : (mOf k : ℝ) ≤ (mOf k : ℝ) ^ 2 := by nlinarith
        nlinarith
    have harg : -(1 / (D * L ^ 2)) * |(k : ℝ) * Real.log 2 - y| ^ 3 =
        -((|(k : ℝ) * Real.log 2 - y| / h) ^ 3) := by
      rw [div_pow, hh_cub]; ring
    rw [harg, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    linarith
  have hfiber_card : ∀ m : ℕ, ((S.filter (fun k => mOf k = m)).card : ℝ) ≤ 8 * h / Real.log 2 := by
    intro m
    let Fm : Finset ℕ := S.filter (fun k => mOf k = m)
    let Fpos : Finset ℕ := Fm.filter (fun k : ℕ => y ≤ (k : ℝ) * Real.log 2)
    let Fneg : Finset ℕ := Fm.filter (fun k : ℕ => (k : ℝ) * Real.log 2 < y)
    have hsplit : Fm.card ≤ Fpos.card + Fneg.card := by
      have hunion : Fm ⊆ Fpos ∪ Fneg := by
        intro k hk
        by_cases hky : y ≤ (k : ℝ) * Real.log 2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk, hky⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hk, lt_of_not_ge hky⟩)
      exact le_trans (Finset.card_le_card hunion) (Finset.card_union_le _ _)
    have hpos_card : (Fpos.card : ℝ) ≤ 4 * h / Real.log 2 := by
      let a := (y + (m : ℝ) * h) / Real.log 2
      let b := (y + ((m : ℝ) + 1) * h) / Real.log 2
      have hab : a ≤ b := by
        dsimp [a, b]; gcongr; linarith
      have hsub : Fpos ⊆ (Finset.Icc 0 (Nat.ceil b + 1)).filter
          (fun k : ℕ => a ≤ (k : ℝ) ∧ (k : ℝ) ≤ b) := by
        intro k hk
        have hkm : mOf k = m := (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2
        have hky : y ≤ (k : ℝ) * Real.log 2 := (Finset.mem_filter.mp hk).2
        have hlow : (m : ℝ) ≤ |(k : ℝ) * Real.log 2 - y| / h := by
          rw [← hkm]; exact Nat.floor_le (div_nonneg (abs_nonneg _) hh_pos.le)
        have hhi : |(k : ℝ) * Real.log 2 - y| / h < (m : ℝ) + 1 := by
          rw [← hkm]; exact Nat.lt_floor_add_one _
        rw [_root_.abs_of_nonneg (by linarith)] at hlow hhi
        have hka : a ≤ (k : ℝ) := by
          rw [div_le_iff₀ hlog2]
          have := (le_div_iff₀ hh_pos).mp hlow
          linarith
        have hkb : (k : ℝ) ≤ b := by
          rw [le_div_iff₀ hlog2]
          have := (div_lt_iff₀ hh_pos).mp hhi
          linarith
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, ?_⟩, hka, hkb⟩
        have hceil : k ≤ Nat.ceil b := Nat.le_ceil _ |>.trans' (by exact_mod_cast hkb) |>
          fun h' => by exact_mod_cast (le_trans hkb (Nat.le_ceil b))
        omega
      have h1 : (Fpos.card : ℝ) ≤ b - a + 2 :=
        le_trans (by exact_mod_cast Finset.card_le_card hsub) (nat_card_Icc_real_interval a b hab)
      have hba : b - a = h / Real.log 2 := by
        dsimp [a, b]; field_simp [hlog2.ne']; ring
      have h2le : (2 : ℝ) ≤ 3 * h / Real.log 2 := by
        rw [le_div_iff₀ hlog2]; nlinarith
      have hadd : h / Real.log 2 + 3 * h / Real.log 2 = 4 * h / Real.log 2 := by ring
      linarith
    have hneg_card : (Fneg.card : ℝ) ≤ 4 * h / Real.log 2 := by
      let a := (y - ((m : ℝ) + 1) * h) / Real.log 2
      let b := (y - (m : ℝ) * h) / Real.log 2
      have hab : a ≤ b := by
        dsimp [a, b]; gcongr; linarith
      have hsub : Fneg ⊆ (Finset.Icc 0 (Nat.ceil b + 1)).filter
          (fun k : ℕ => a ≤ (k : ℝ) ∧ (k : ℝ) ≤ b) := by
        intro k hk
        have hkm : mOf k = m := (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2
        have hky : (k : ℝ) * Real.log 2 < y := (Finset.mem_filter.mp hk).2
        have hlow : (m : ℝ) ≤ |(k : ℝ) * Real.log 2 - y| / h := by
          rw [← hkm]; exact Nat.floor_le (div_nonneg (abs_nonneg _) hh_pos.le)
        have hhi : |(k : ℝ) * Real.log 2 - y| / h < (m : ℝ) + 1 := by
          rw [← hkm]; exact Nat.lt_floor_add_one _
        rw [_root_.abs_of_neg (by linarith)] at hlow hhi
        have hka : a ≤ (k : ℝ) := by
          rw [div_le_iff₀ hlog2]
          have := (div_lt_iff₀ hh_pos).mp hhi
          linarith
        have hkb : (k : ℝ) ≤ b := by
          rw [le_div_iff₀ hlog2]
          have := (le_div_iff₀ hh_pos).mp hlow
          linarith
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, ?_⟩, hka, hkb⟩
        have hceil : k ≤ Nat.ceil b := by exact_mod_cast (le_trans hkb (Nat.le_ceil b))
        omega
      have h1 : (Fneg.card : ℝ) ≤ b - a + 2 :=
        le_trans (by exact_mod_cast Finset.card_le_card hsub) (nat_card_Icc_real_interval a b hab)
      have hba : b - a = h / Real.log 2 := by
        dsimp [a, b]; field_simp [hlog2.ne']; ring
      have h2le : (2 : ℝ) ≤ 3 * h / Real.log 2 := by
        rw [le_div_iff₀ hlog2]; nlinarith
      have hadd : h / Real.log 2 + 3 * h / Real.log 2 = 4 * h / Real.log 2 := by ring
      linarith
    have hsplitR : (Fm.card : ℝ) ≤ (Fpos.card : ℝ) + (Fneg.card : ℝ) := by exact_mod_cast hsplit
    have hadd : 4 * h / Real.log 2 + 4 * h / Real.log 2 = 8 * h / Real.log 2 := by ring
    linarith
  have hsum_le : ∑ k ∈ S, Real.exp (-(1 / (D * L ^ 2)) * |(k : ℝ) * Real.log 2 - y| ^ 3)
      ≤ ∑ m ∈ Finset.range (Mmax + 1),
          ((S.filter (fun k => mOf k = m)).card : ℝ) * (Real.exp (-1)) ^ m := by
    calc ∑ k ∈ S, Real.exp (-(1 / (D * L ^ 2)) * |(k : ℝ) * Real.log 2 - y| ^ 3)
        ≤ ∑ k ∈ S, (Real.exp (-1)) ^ (mOf k) := Finset.sum_le_sum hterm
      _ = ∑ m ∈ Finset.range (Mmax + 1),
            ∑ k ∈ S.filter (fun k => mOf k = m), (Real.exp (-1)) ^ (mOf k) := by
          symm
          apply Finset.sum_fiberwise_of_maps_to
          intro k hk
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := mOf) hk))
      _ = ∑ m ∈ Finset.range (Mmax + 1),
            ((S.filter (fun k => mOf k = m)).card : ℝ) * (Real.exp (-1)) ^ m := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_congr rfl (fun k hk => by rw [(Finset.mem_filter.mp hk).2])]
          simp
  have hgeom : ∑ m ∈ Finset.range (Mmax + 1), (Real.exp (-1)) ^ m ≤ 2 := by
    have hr_lt : Real.exp (-1) < 1 := by
      rw [Real.exp_lt_one_iff]; norm_num
    have hr_le : Real.exp (-1) ≤ 1 / 2 := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ); linarith
      rw [Real.exp_neg]
      exact (inv_le_comm₀ (Real.exp_pos 1) (by norm_num)).mpr (by norm_num; linarith)
    rw [geom_sum_eq hr_lt.ne]
    have hden_pos : 0 < 1 - Real.exp (-1) := by linarith
    have hnum_le : 1 - (Real.exp (-1)) ^ (Mmax + 1) ≤ 1 := by
      have : 0 ≤ (Real.exp (-1)) ^ (Mmax + 1) := by positivity
      linarith
    rw [show (Real.exp (-1) ^ (Mmax + 1) - 1) / (Real.exp (-1) - 1) =
        (1 - Real.exp (-1) ^ (Mmax + 1)) / (1 - Real.exp (-1)) by
      have : Real.exp (-1) - 1 ≠ 0 := by linarith
      have : 1 - Real.exp (-1) ≠ 0 := by linarith
      field_simp; ring]
    rw [div_le_iff₀ hden_pos]
    linarith
  calc ∑ k ∈ S, Real.exp (-(1 / (D * L ^ 2)) * |(k : ℝ) * Real.log 2 - y| ^ 3)
      ≤ ∑ m ∈ Finset.range (Mmax + 1),
          ((S.filter (fun k => mOf k = m)).card : ℝ) * (Real.exp (-1)) ^ m := hsum_le
    _ ≤ ∑ m ∈ Finset.range (Mmax + 1), (8 * h / Real.log 2) * (Real.exp (-1)) ^ m := by
        refine Finset.sum_le_sum fun m _ => ?_
        exact mul_le_mul_of_nonneg_right (hfiber_card m) (by positivity)
    _ = (8 * h / Real.log 2) * ∑ m ∈ Finset.range (Mmax + 1), (Real.exp (-1)) ^ m := by
        rw [← Finset.mul_sum]
    _ ≤ (8 * h / Real.log 2) * 2 :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = (16 / Real.log 2) * D ^ ((1 : ℝ) / 3) * L ^ ((2 : ℝ) / 3) := by
        rw [hh_eq]; ring

/-! ## Section 5: Partial sum bound up to `M = ⌊t^2⌋₊` -/

private lemma sum_Ioc_dyadic_decomp (f : ℕ → ℂ) (A B : ℕ) (hA : 1 ≤ A) :
    ∃ K : ℕ, (∀ j < K, A * 2 ^ j < B) ∧
      ∑ n ∈ Finset.Ioc A B, f n =
        ∑ j ∈ Finset.range K, ∑ n ∈ Finset.Ioc (A * 2 ^ j) (min (A * 2 ^ (j + 1)) B), f n := by
  by_cases hBA : B ≤ A
  · refine ⟨0, by intro j hj; omega, ?_⟩
    simp [Finset.Ioc_eq_empty_iff.mpr (not_lt.mpr hBA)]
  · push_neg at hBA
    have hex : ∃ K : ℕ, B ≤ A * 2 ^ K := by
      refine ⟨B, ?_⟩
      have h1 : B ≤ 2 ^ B := le_of_lt Nat.lt_two_pow_self
      calc B ≤ 1 * 2 ^ B := by omega
        _ ≤ A * 2 ^ B := Nat.mul_le_mul_right _ hA
    let K := Nat.find hex
    have hK_ge : B ≤ A * 2 ^ K := Nat.find_spec hex
    have hlt : ∀ j < K, A * 2 ^ j < B := fun j hj => lt_of_not_ge (Nat.find_min hex hj)
    refine ⟨K, hlt, ?_⟩
    have hstep : ∀ m ≤ K,
        ∑ n ∈ Finset.Ioc A (min (A * 2 ^ m) B), f n =
          ∑ j ∈ Finset.range m, ∑ n ∈ Finset.Ioc (A * 2 ^ j) (min (A * 2 ^ (j + 1)) B), f n := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hm)]
        have hle1 : A ≤ min (A * 2 ^ m) B := le_min (Nat.le_mul_of_pos_right A (by positivity)) hBA.le
        have hle2 : min (A * 2 ^ m) B ≤ min (A * 2 ^ (m + 1)) B :=
          min_le_min_right B (Nat.mul_le_mul_left A (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m)))
        have hmin_eq : min (A * 2 ^ m) B = A * 2 ^ m := min_eq_left (hlt m hm).le
        rw [← sum_Ioc_add_Ioc f hle1 hle2]
        congr 1
        rw [hmin_eq]
    have hK := hstep K le_rfl
    rwa [min_eq_right hK_ge] at hK

private lemma norm_sum_cpow_lower_dyadic :
    ∃ A₀ B : ℝ, 0 < A₀ ∧ 0 < B ∧
      ∀ (u : ℝ), 0 < u → u ≤ 1 → ∀ s : ℂ,
        (1 / 2 : ℝ) ≤ s.re → s.re ≤ 1 → 3 ≤ s.im →
          ‖∑ n ∈ Finset.Icc 1 (Nat.floor s.im), ((n : ℂ) + (u : ℂ)) ^ (-s)‖
            ≤ A₀ * s.im ^ (B * (1 - s.re) ^ ((3 : ℝ) / 2)) *
                (Real.log s.im) ^ ((2 : ℝ) / 3) := by
  obtain ⟨C, D, hC, hD, hexp⟩ := vk_exp_sum_all_lambda
  let B : ℝ := (2 / 3) * Real.sqrt (D / 3)
  have hB : 0 < B := by positivity
  let A₀ : ℝ := 2 + C * (16 / Real.log 2) * D ^ ((1 : ℝ) / 3)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA₀ : 0 < A₀ := by positivity
  refine ⟨A₀, B, hA₀, hB, ?_⟩
  intro u hu0 hu1 s hσ_lo hσ_hi ht
  set t := s.im
  set σ := s.re
  set M₀ := Nat.floor t
  have hM₀_ge3 : 3 ≤ M₀ := Nat.le_floor (by norm_num; linarith)
  have hM₀_le_t : (M₀ : ℝ) ≤ t := Nat.floor_le (by linarith)
  have hL_ge1 : 1 ≤ Real.log t := by
    have he : Real.exp 1 ≤ t := by
      have := Real.exp_one_lt_d9; linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log t := Real.log_le_log (Real.exp_pos 1) he
  have hL_pos : 0 < Real.log t := by linarith
  have ht_pow_ge1 : 1 ≤ t ^ (B * (1 - σ) ^ ((3 : ℝ) / 2)) :=
    Real.one_le_rpow (by linarith) (mul_nonneg hB.le (Real.rpow_nonneg (by linarith) _))
  have hL_pow_ge1 : 1 ≤ (Real.log t) ^ ((2 : ℝ) / 3) :=
    Real.one_le_rpow hL_ge1 (by norm_num)
  -- Split `Icc 1 M₀ = Icc 1 2 ∪ Ioc 2 M₀`
  have hsplit : Finset.Icc 1 M₀ = Finset.Icc 1 2 ∪ Finset.Ioc 2 M₀ := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Icc 1 2) (Finset.Ioc 2 M₀) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have h12 : ‖∑ n ∈ Finset.Icc (1 : ℕ) 2, ((n : ℂ) + (u : ℂ)) ^ (-s)‖ ≤ 2 := by
    refine le_trans (norm_sum_le _ _) ?_
    have hle : ∑ n ∈ Finset.Icc (1 : ℕ) 2, ‖((n : ℂ) + (u : ℂ)) ^ (-s)‖ ≤
        ∑ _n ∈ Finset.Icc (1 : ℕ) 2, (1 : ℝ) := by
      refine Finset.sum_le_sum fun n hn => ?_
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + u := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
        linarith
      have hcast : ((n : ℂ) + (u : ℂ)) = (((n : ℝ) + u : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, norm_ofReal_cpow_of_pos (by linarith), Complex.neg_re]
      exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
    simpa using hle
  obtain ⟨K, hK_lt, hdecomp⟩ :=
    sum_Ioc_dyadic_decomp (fun n => ((n : ℂ) + (u : ℂ)) ^ (-s)) 2 M₀ (by norm_num)
  rw [hdecomp]
  set L := Real.log t
  set a := 1 / (D * L ^ 2)
  set c := 1 - σ
  set y := Real.sqrt (c / (3 * a))
  have ha_pos : 0 < a := by positivity
  have hc_nn : 0 ≤ c := by dsimp [c]; linarith
  have hgy : 2 * a * y ^ 3 = B * c ^ ((3 : ℝ) / 2) * L := by
    have hysq : y ^ 2 = c / (3 * a) := Real.sq_sqrt (div_nonneg hc_nn (by linarith))
    have hy_eq : y = Real.sqrt c / Real.sqrt (3 * a) := Real.sqrt_div hc_nn (3 * a)
    have hcub : y ^ 3 = c ^ ((3 : ℝ) / 2) / (3 * a) ^ ((3 : ℝ) / 2) := by
      have h1 : y ^ 3 = (c / (3 * a)) ^ ((3 : ℝ) / 2) := by
        dsimp [y]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hc_nn (by linarith))]
        norm_num
      rw [h1, Real.div_rpow hc_nn (by linarith)]
    rw [hcub]
    have h3a : (3 * a) ^ ((3 : ℝ) / 2) = 3 * a * Real.sqrt (3 * a) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (by linarith) (by norm_num)]
      norm_num
    have hsqrt3a : Real.sqrt (3 * a) = Real.sqrt 3 / (Real.sqrt D * L) := by
      dsimp [a]
      rw [show 3 * (1 / (D * L ^ 2)) = 3 / (D * L ^ 2) by ring,
        Real.sqrt_div (by norm_num), Real.sqrt_mul (by linarith), Real.sqrt_sq hL_pos.le]
    rw [h3a, hsqrt3a]
    have hD3 : Real.sqrt (D / 3) = Real.sqrt D / Real.sqrt 3 := Real.sqrt_div (by linarith) 3
    dsimp [B]
    rw [hD3]
    have hs3 : Real.sqrt 3 ≠ 0 := by positivity
    have hsD : Real.sqrt D ≠ 0 := by positivity
    field_simp [ha_pos.ne', hL_pos.ne', hs3, hsD]
    ring
  have hblock : ∀ j ∈ Finset.range K,
      ‖∑ n ∈ Finset.Ioc (2 * 2 ^ j) (min (2 * 2 ^ (j + 1)) M₀), ((n : ℂ) + (u : ℂ)) ^ (-s)‖
        ≤ C * t ^ (B * c ^ ((3 : ℝ) / 2)) *
            Real.exp (-a * |((j + 1 : ℕ) : ℝ) * Real.log 2 - y| ^ 3) := by
    intro j hj
    have hjK : j < K := Finset.mem_range.mp hj
    set N := 2 * 2 ^ j
    set R := min (2 * 2 ^ (j + 1)) M₀
    have hN2 : 2 ≤ N := by
      have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      dsimp [N]; omega
    have hNR : N < R := lt_min (by dsimp [N]; ring_nf; omega) (hK_lt j hjK)
    have hR2N : R ≤ 2 * N := le_trans (min_le_left _ _) (by dsimp [N]; ring_nf; omega)
    have hNt : (N : ℝ) ≤ t := le_trans (by exact_mod_cast (hK_lt j hjK).le) hM₀_le_t
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hM_nn : 0 ≤ C * (N : ℝ) ^ (1 - 1 / (D * (L / Real.log (N : ℝ)) ^ 2)) := by positivity
    have habel := norm_sum_cpow_Ioc_le (by omega) hNR hu0 (by linarith) hM_nn
      (fun m hm => by
        have hm1 : N < m := (Finset.mem_Ioc.mp hm).1
        have hm2 : m ≤ 2 * N := le_trans (Finset.mem_Ioc.mp hm).2 hR2N
        exact hexp N hN2 t hNt m hm1 hm2 u hu0 hu1)
    have hlogN : Real.log (N : ℝ) = ((j + 1 : ℕ) : ℝ) * Real.log 2 := by
      have hNpow : (N : ℝ) = (2 : ℝ) ^ (j + 1) := by
        dsimp [N]; push_cast; ring
      rw [hNpow, Real.log_pow]
    have hrpow_eq : (N : ℝ) ^ (-σ) * (C * (N : ℝ) ^ (1 - 1 / (D * (L / Real.log (N : ℝ)) ^ 2)))
        = C * Real.exp (c * Real.log (N : ℝ) - a * (Real.log (N : ℝ)) ^ 3) := by
      rw [show (N : ℝ) ^ (-σ) * (C * (N : ℝ) ^ (1 - 1 / (D * (L / Real.log (N : ℝ)) ^ 2))) =
          C * ((N : ℝ) ^ (-σ) * (N : ℝ) ^ (1 - 1 / (D * (L / Real.log (N : ℝ)) ^ 2))) by ring,
        ← Real.rpow_add hNpos, Real.rpow_def_of_pos hNpos]
      congr 2
      have hlogN_ne : Real.log (N : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast (by omega : 1 < N))).ne'
      dsimp [a, c]
      field_simp [hlogN_ne, hL_pos.ne', (by linarith : D ≠ 0)]
      ring
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have hcub := cubic_decay_ineq ha_pos hc_nn (Real.log_nonneg hN1)
    have hexp_le : Real.exp (c * Real.log (N : ℝ) - a * (Real.log (N : ℝ)) ^ 3)
        ≤ t ^ (B * c ^ ((3 : ℝ) / 2)) *
            Real.exp (-a * |((j + 1 : ℕ) : ℝ) * Real.log 2 - y| ^ 3) := by
      calc Real.exp (c * Real.log (N : ℝ) - a * (Real.log (N : ℝ)) ^ 3)
          ≤ Real.exp (2 * a * y ^ 3 - a * |Real.log (N : ℝ) - y| ^ 3) :=
            Real.exp_le_exp.mpr hcub
        _ = Real.exp (2 * a * y ^ 3) * Real.exp (-a * |Real.log (N : ℝ) - y| ^ 3) := by
            rw [sub_eq_add_neg, Real.exp_add, neg_mul]
        _ = t ^ (B * c ^ ((3 : ℝ) / 2)) *
              Real.exp (-a * |((j + 1 : ℕ) : ℝ) * Real.log 2 - y| ^ 3) := by
            rw [hgy, hlogN, Real.rpow_def_of_pos (by linarith : 0 < t)]
            congr 2; dsimp [L]; ring
    calc ‖∑ n ∈ Finset.Ioc N R, ((n : ℂ) + (u : ℂ)) ^ (-s)‖
        ≤ (N : ℝ) ^ (-σ) * (C * (N : ℝ) ^ (1 - 1 / (D * (L / Real.log (N : ℝ)) ^ 2))) := habel
      _ = C * Real.exp (c * Real.log (N : ℝ) - a * (Real.log (N : ℝ)) ^ 3) := hrpow_eq
      _ ≤ C * (t ^ (B * c ^ ((3 : ℝ) / 2)) *
            Real.exp (-a * |((j + 1 : ℕ) : ℝ) * Real.log 2 - y| ^ 3)) :=
          mul_le_mul_of_nonneg_left hexp_le hC.le
      _ = C * t ^ (B * c ^ ((3 : ℝ) / 2)) *
            Real.exp (-a * |((j + 1 : ℕ) : ℝ) * Real.log 2 - y| ^ 3) := by ring
  have hdyad : ‖∑ j ∈ Finset.range K,
      ∑ n ∈ Finset.Ioc (2 * 2 ^ j) (min (2 * 2 ^ (j + 1)) M₀), ((n : ℂ) + (u : ℂ)) ^ (-s)‖
      ≤ C * (16 / Real.log 2) * D ^ ((1 : ℝ) / 3) * t ^ (B * c ^ ((3 : ℝ) / 2)) *
          L ^ ((2 : ℝ) / 3) := by
    calc ‖∑ j ∈ Finset.range K,
            ∑ n ∈ Finset.Ioc (2 * 2 ^ j) (min (2 * 2 ^ (j + 1)) M₀), ((n : ℂ) + (u : ℂ)) ^ (-s)‖
        ≤ ∑ j ∈ Finset.range K,
            ‖∑ n ∈ Finset.Ioc (2 * 2 ^ j) (min (2 * 2 ^ (j + 1)) M₀), ((n : ℂ) + (u : ℂ)) ^ (-s)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range K, C * t ^ (B * c ^ ((3 : ℝ) / 2)) *
            Real.exp (-a * |((j + 1 : ℕ) : ℝ) * Real.log 2 - y| ^ 3) :=
          Finset.sum_le_sum hblock
      _ = C * t ^ (B * c ^ ((3 : ℝ) / 2)) *
            ∑ j ∈ Finset.range K, Real.exp (-a * |((j + 1 : ℕ) : ℝ) * Real.log 2 - y| ^ 3) := by
          rw [← Finset.mul_sum]
      _ = C * t ^ (B * c ^ ((3 : ℝ) / 2)) *
            ∑ k ∈ Finset.Icc 1 K, Real.exp (-a * |(k : ℝ) * Real.log 2 - y| ^ 3) := by
          congr 1
          have hIcc : Finset.Icc 1 K = Finset.Ico 1 (K + 1) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
          rw [hIcc, Finset.sum_Ico_eq_sum_range]
          have hlen : K + 1 - 1 = K := by omega
          rw [hlen]
          refine Finset.sum_congr rfl fun j _ => ?_
          have h1 : 1 + j = j + 1 := by omega
          rw [h1]
      _ ≤ C * t ^ (B * c ^ ((3 : ℝ) / 2)) *
            ((16 / Real.log 2) * D ^ ((1 : ℝ) / 3) * L ^ ((2 : ℝ) / 3)) := by
          apply mul_le_mul_of_nonneg_left
          · exact shell_exp_sum_bound hD hL_ge1 K
          · positivity
      _ = C * (16 / Real.log 2) * D ^ ((1 : ℝ) / 3) * t ^ (B * c ^ ((3 : ℝ) / 2)) *
            L ^ ((2 : ℝ) / 3) := by ring
  have hprod_ge1 : 1 ≤ t ^ (B * c ^ ((3 : ℝ) / 2)) * L ^ ((2 : ℝ) / 3) := by
    nlinarith
  calc ‖∑ n ∈ Finset.Icc (1 : ℕ) 2, ((n : ℂ) + (u : ℂ)) ^ (-s) +
        ∑ j ∈ Finset.range K,
          ∑ n ∈ Finset.Ioc (2 * 2 ^ j) (min (2 * 2 ^ (j + 1)) M₀), ((n : ℂ) + (u : ℂ)) ^ (-s)‖
      ≤ ‖∑ n ∈ Finset.Icc (1 : ℕ) 2, ((n : ℂ) + (u : ℂ)) ^ (-s)‖ +
        ‖∑ j ∈ Finset.range K,
          ∑ n ∈ Finset.Ioc (2 * 2 ^ j) (min (2 * 2 ^ (j + 1)) M₀), ((n : ℂ) + (u : ℂ)) ^ (-s)‖ :=
        norm_add_le _ _
    _ ≤ 2 + C * (16 / Real.log 2) * D ^ ((1 : ℝ) / 3) * t ^ (B * c ^ ((3 : ℝ) / 2)) *
          L ^ ((2 : ℝ) / 3) := by linarith
    _ ≤ 2 * (t ^ (B * c ^ ((3 : ℝ) / 2)) * L ^ ((2 : ℝ) / 3)) +
          C * (16 / Real.log 2) * D ^ ((1 : ℝ) / 3) * t ^ (B * c ^ ((3 : ℝ) / 2)) *
          L ^ ((2 : ℝ) / 3) := by linarith
    _ = A₀ * t ^ (B * c ^ ((3 : ℝ) / 2)) * L ^ ((2 : ℝ) / 3) := by dsimp [A₀]; ring

private lemma norm_sum_cpow_upper_dyadic (u : ℝ) (hu0 : 0 < u) (hu1 : u ≤ 1) (s : ℂ)
    (hσ_lo : (1 / 2 : ℝ) ≤ s.re) (hσ_hi : s.re ≤ 1) (ht : 3 ≤ s.im) :
    ‖∑ n ∈ Finset.Ioc (Nat.floor s.im) (Nat.floor (s.im ^ 2)), ((n : ℂ) + (u : ℂ)) ^ (-s)‖
      ≤ 1 + 96 * Real.pi * 16 := by
  set t := s.im
  set σ := s.re
  set M₀ := Nat.floor t
  set N₀ := Nat.ceil t
  set M := Nat.floor (t ^ 2)
  have hM₀_le_N₀ : M₀ ≤ N₀ := by
    exact_mod_cast le_trans (Nat.floor_le (by linarith)) (Nat.le_ceil t)
  have hN₀_le_M : N₀ ≤ M := by
    have h1 : (N₀ : ℝ) < t + 1 := Nat.ceil_lt_add_one (by linarith)
    have h2 : t + 1 ≤ t ^ 2 - 1 := by nlinarith
    have h3 : (N₀ : ℝ) ≤ t ^ 2 := by linarith
    exact Nat.le_floor h3
  have hN₀_ge_t : t ≤ (N₀ : ℝ) := Nat.le_ceil t
  have hN₀_pos : 1 ≤ N₀ := by
    have : (1 : ℝ) ≤ (N₀ : ℝ) := by linarith
    exact_mod_cast this
  have hN₀_le_succ : N₀ ≤ M₀ + 1 := by
    have h1 : (N₀ : ℝ) < (M₀ : ℝ) + 2 := by
      have ha : (N₀ : ℝ) < t + 1 := Nat.ceil_lt_add_one (by linarith)
      have hb : t < (M₀ : ℝ) + 1 := Nat.lt_floor_add_one t
      linarith
    have h2 : N₀ < M₀ + 2 := by exact_mod_cast h1
    omega
  rw [← sum_Ioc_add_Ioc _ hM₀_le_N₀ hN₀_le_M]
  have hfirst : ‖∑ n ∈ Finset.Ioc M₀ N₀, ((n : ℂ) + (u : ℂ)) ^ (-s)‖ ≤ 1 := by
    refine le_trans (norm_sum_le _ _) ?_
    have hle : ∑ n ∈ Finset.Ioc M₀ N₀, ‖((n : ℂ) + (u : ℂ)) ^ (-s)‖ ≤
        ∑ _n ∈ Finset.Ioc M₀ N₀, (1 : ℝ) := by
      refine Finset.sum_le_sum fun n hn => ?_
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + u := by
        have : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
        linarith
      have hcast : ((n : ℂ) + (u : ℂ)) = (((n : ℝ) + u : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, norm_ofReal_cpow_of_pos (by linarith), Complex.neg_re]
      exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
    have hcard : (Finset.Ioc M₀ N₀).card ≤ 1 := by rw [Nat.card_Ioc]; omega
    calc ∑ n ∈ Finset.Ioc M₀ N₀, ‖((n : ℂ) + (u : ℂ)) ^ (-s)‖
        ≤ ((Finset.Ioc M₀ N₀).card : ℝ) := by simpa using hle
      _ ≤ 1 := by exact_mod_cast hcard
  obtain ⟨K, hK_lt, hdecomp⟩ :=
    sum_Ioc_dyadic_decomp (fun n => ((n : ℂ) + (u : ℂ)) ^ (-s)) N₀ M hN₀_pos
  rw [hdecomp]
  have hblock : ∀ j ∈ Finset.range K,
      ‖∑ n ∈ Finset.Ioc (N₀ * 2 ^ j) (min (N₀ * 2 ^ (j + 1)) M), ((n : ℂ) + (u : ℂ)) ^ (-s)‖
        ≤ 96 * Real.pi * ((N₀ * 2 ^ j : ℕ) : ℝ) ^ (1 - σ) / t := by
    intro j hj
    have hjK : j < K := Finset.mem_range.mp hj
    set N := N₀ * 2 ^ j
    set R := min (N₀ * 2 ^ (j + 1)) M
    have hN_ge_t : t ≤ (N : ℝ) := by
      have : N₀ ≤ N := Nat.le_mul_of_pos_right N₀ (by positivity)
      exact le_trans hN₀_ge_t (by exact_mod_cast this)
    have hN1 : 1 ≤ N := by
      have : (1 : ℝ) ≤ (N : ℝ) := by linarith
      exact_mod_cast this
    have hNR : N < R := lt_min (by dsimp [N]; ring_nf; omega) (hK_lt j hjK)
    have hR2N : R ≤ 2 * N := le_trans (min_le_left _ _) (by dsimp [N]; ring_nf; omega)
    have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
    have habel := norm_sum_cpow_Ioc_le hN1 hNR hu0 (by linarith) (by positivity)
      (fun m hm => norm_sum_cpow_Ioc_ge_t ht hN_ge_t (Finset.mem_Ioc.mp hm).1
        (le_trans (Finset.mem_Ioc.mp hm).2 hR2N) hu0 hu1)
    calc ‖∑ n ∈ Finset.Ioc N R, ((n : ℂ) + (u : ℂ)) ^ (-s)‖
        ≤ (N : ℝ) ^ (-σ) * (96 * Real.pi * (N : ℝ) / t) := habel
      _ = 96 * Real.pi * ((N : ℝ) ^ (-σ) * (N : ℝ) ^ (1 : ℝ)) / t := by
          rw [Real.rpow_one]; ring
      _ = 96 * Real.pi * (N : ℝ) ^ (1 - σ) / t := by
          rw [← Real.rpow_add hNpos, show -σ + 1 = 1 - σ by ring]
  have hsum_dyad : ‖∑ j ∈ Finset.range K,
      ∑ n ∈ Finset.Ioc (N₀ * 2 ^ j) (min (N₀ * 2 ^ (j + 1)) M), ((n : ℂ) + (u : ℂ)) ^ (-s)‖
      ≤ 96 * Real.pi * 16 := by
    have hM_le : (M : ℝ) ≤ t ^ 2 := Nat.floor_le (by positivity)
    refine le_trans (norm_sum_le _ _) (le_trans (Finset.sum_le_sum hblock) ?_)
    by_cases hK0 : K = 0
    · subst hK0; simp; positivity
    · have hK_pos : 0 < K := Nat.pos_of_ne_zero hK0
      have hlast_le : ((N₀ * 2 ^ (K - 1) : ℕ) : ℝ) ≤ t ^ 2 :=
        le_trans (by exact_mod_cast (hK_lt (K - 1) (Nat.sub_lt hK_pos zero_lt_one)).le) hM_le
      by_cases hσ34 : (3 / 4 : ℝ) ≤ σ
      · -- Case `σ ≥ 3/4`: each term is `≤ 96 π t^{-1/2}`, and `K ≤ 2 log t + 2`
        have hK_bound : (K : ℝ) ≤ 5 * Real.sqrt t := by
          have h2K : (2 : ℝ) ^ (K - 1) ≤ t := by
            have h1 : (N₀ : ℝ) * (2 : ℝ) ^ (K - 1) ≤ t ^ 2 := by
              simpa [Nat.cast_mul, Nat.cast_pow] using hlast_le
            have h2 : t * (2 : ℝ) ^ (K - 1) ≤ t ^ 2 :=
              le_trans (mul_le_mul_of_nonneg_right hN₀_ge_t (by positivity)) h1
            nlinarith
          have hlog : ((K - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log t := by
            have := Real.log_le_log (by positivity) h2K
            rwa [Real.log_pow] at this
          have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
            have := Real.log_two_gt_d9; linarith
          have hlogt_le : Real.log t ≤ 2 * Real.sqrt t := by
            have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith : 0 < t))
            have h2 : Real.log (Real.sqrt t) = Real.log t / 2 := by
              rw [Real.log_sqrt (by linarith)]
            linarith
          have hK1 : (K : ℝ) = ((K - 1 : ℕ) : ℝ) + 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]; ring
          have hsq1 : (1 : ℝ) ≤ Real.sqrt t := by
            rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
          nlinarith [Nat.cast_nonneg (α := ℝ) (K - 1)]
        have heach : ∀ j ∈ Finset.range K,
            96 * Real.pi * ((N₀ * 2 ^ j : ℕ) : ℝ) ^ (1 - σ) / t ≤
              96 * Real.pi / Real.sqrt t := by
          intro j hj
          have hjK : j < K := Finset.mem_range.mp hj
          have hNj_le : ((N₀ * 2 ^ j : ℕ) : ℝ) ≤ t ^ 2 :=
            le_trans (by exact_mod_cast (hK_lt j hjK).le) hM_le
          have hpow : ((N₀ * 2 ^ j : ℕ) : ℝ) ^ (1 - σ) ≤ (t ^ 2) ^ (1 / 4 : ℝ) := by
            calc ((N₀ * 2 ^ j : ℕ) : ℝ) ^ (1 - σ)
                ≤ (t ^ 2) ^ (1 - σ) := Real.rpow_le_rpow (by positivity) hNj_le (by linarith)
              _ ≤ (t ^ 2) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by nlinarith) (by linarith)
          have ht2 : (t ^ 2) ^ (1 / 4 : ℝ) = Real.sqrt t := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast t 2, ← Real.rpow_mul (by linarith)]
            norm_num
          rw [ht2] at hpow
          have hsq_eq : Real.sqrt t / t = 1 / Real.sqrt t := by
            have hs : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
            rw [div_eq_div_iff (by linarith) hs, Real.mul_self_sqrt (by linarith), one_mul]
          calc 96 * Real.pi * ((N₀ * 2 ^ j : ℕ) : ℝ) ^ (1 - σ) / t
              ≤ 96 * Real.pi * Real.sqrt t / t := by gcongr
            _ = 96 * Real.pi * (Real.sqrt t / t) := by ring
            _ = 96 * Real.pi / Real.sqrt t := by rw [hsq_eq]; ring
        calc ∑ j ∈ Finset.range K, 96 * Real.pi * ((N₀ * 2 ^ j : ℕ) : ℝ) ^ (1 - σ) / t
            ≤ ∑ _j ∈ Finset.range K, (96 * Real.pi / Real.sqrt t) := Finset.sum_le_sum heach
          _ = (K : ℝ) * (96 * Real.pi / Real.sqrt t) := by simp
          _ ≤ (5 * Real.sqrt t) * (96 * Real.pi / Real.sqrt t) :=
              mul_le_mul_of_nonneg_right hK_bound (by positivity)
          _ = 96 * Real.pi * 5 := by
              have hs : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
              field_simp [hs]; ring
          _ ≤ 96 * Real.pi * 16 := by nlinarith [Real.pi_pos]
      · -- Case `1/2 ≤ σ < 3/4`: geometric series with ratio `r = 2^(1-σ) ≥ 2^(1/4)`
        push_neg at hσ34
        set r := (2 : ℝ) ^ (1 - σ)
        have hr_ge : (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ r :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        have h214 : (9 / 8 : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) / 4) := by
          have h4 : ((9 / 8 : ℝ)) ^ 4 ≤ ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 4)) 4, ← Real.rpow_mul (by norm_num)]
            norm_num
          exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) h4
        have hr_gt1 : 1 < r := by linarith
        have hfactor : ∀ j ∈ Finset.range K,
            96 * Real.pi * ((N₀ * 2 ^ j : ℕ) : ℝ) ^ (1 - σ) / t =
              (96 * Real.pi * (N₀ : ℝ) ^ (1 - σ) / t) * r ^ j := by
          intro j _
          rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
            Real.mul_rpow (Nat.cast_nonneg N₀) (by positivity),
            ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num),
            mul_comm (j : ℝ) (1 - σ), Real.rpow_mul (by norm_num), Real.rpow_natCast]
          ring
        rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum, geom_sum_eq hr_gt1.ne']
        have hgeom_le : (r ^ K - 1) / (r - 1) ≤ 16 * r ^ (K - 1) := by
          have hr_le2 : r ≤ 2 := by
            calc r ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
              _ = 2 := Real.rpow_one 2
          have hpowK : r ^ K = r * r ^ (K - 1) := by
            conv_lhs => rw [show K = (K - 1) + 1 by omega, pow_succ']
          have hnum : r ^ K - 1 ≤ 2 * r ^ (K - 1) := by
            rw [hpowK]
            have : 0 ≤ r ^ (K - 1) := by positivity
            nlinarith
          have hden : (1 / 8 : ℝ) ≤ r - 1 := by linarith
          rw [div_le_iff₀ (by linarith)]
          nlinarith [pow_nonneg (by linarith : 0 ≤ r) (K - 1)]
        have hlast_pow : (N₀ : ℝ) ^ (1 - σ) * r ^ (K - 1) / t ≤ 1 := by
          have heq : (N₀ : ℝ) ^ (1 - σ) * r ^ (K - 1) = ((N₀ * 2 ^ (K - 1) : ℕ) : ℝ) ^ (1 - σ) := by
            rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
              Real.mul_rpow (Nat.cast_nonneg N₀) (by positivity),
              ← Real.rpow_natCast (2 : ℝ) (K - 1), ← Real.rpow_mul (by norm_num),
              mul_comm ((K - 1 : ℕ) : ℝ) (1 - σ), Real.rpow_mul (by norm_num), Real.rpow_natCast]
          rw [heq, div_le_iff₀ (by linarith), one_mul]
          calc ((N₀ * 2 ^ (K - 1) : ℕ) : ℝ) ^ (1 - σ)
              ≤ (t ^ 2) ^ (1 - σ) := Real.rpow_le_rpow (by positivity) hlast_le (by linarith)
            _ = t ^ (2 * (1 - σ)) := by
                rw [← Real.rpow_natCast t 2, ← Real.rpow_mul (by linarith)]
                norm_cast
            _ ≤ t ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
            _ = t := Real.rpow_one t
        calc (96 * Real.pi * (N₀ : ℝ) ^ (1 - σ) / t) * ((r ^ K - 1) / (r - 1))
            ≤ (96 * Real.pi * (N₀ : ℝ) ^ (1 - σ) / t) * (16 * r ^ (K - 1)) :=
              mul_le_mul_of_nonneg_left hgeom_le (by positivity)
          _ = 96 * Real.pi * 16 * ((N₀ : ℝ) ^ (1 - σ) * r ^ (K - 1) / t) := by ring
          _ ≤ 96 * Real.pi * 16 * 1 := mul_le_mul_of_nonneg_left hlast_pow (by positivity)
          _ = 96 * Real.pi * 16 := mul_one _
  calc ‖∑ n ∈ Finset.Ioc M₀ N₀, ((n : ℂ) + (u : ℂ)) ^ (-s) +
        ∑ j ∈ Finset.range K,
          ∑ n ∈ Finset.Ioc (N₀ * 2 ^ j) (min (N₀ * 2 ^ (j + 1)) M), ((n : ℂ) + (u : ℂ)) ^ (-s)‖
      ≤ ‖∑ n ∈ Finset.Ioc M₀ N₀, ((n : ℂ) + (u : ℂ)) ^ (-s)‖ +
        ‖∑ j ∈ Finset.range K,
          ∑ n ∈ Finset.Ioc (N₀ * 2 ^ j) (min (N₀ * 2 ^ (j + 1)) M), ((n : ℂ) + (u : ℂ)) ^ (-s)‖ :=
        norm_add_le _ _
    _ ≤ 1 + 96 * Real.pi * 16 := add_le_add hfirst hsum_dyad

/-! ## Section 6: Elementary MVT tail bounds and telescoping `p`-series -/

private lemma hasDerivAt_ofReal_cpow {x : ℝ} (hx : 0 < x) (c : ℂ) :
    HasDerivAt (fun y : ℝ => (y : ℂ) ^ c) (c * (x : ℂ) ^ (c - 1)) x := by
  have hslit : (x : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using hx)
  have h1 : HasDerivAt (fun z : ℂ => z ^ c) (c * (x : ℂ) ^ (c - 1)) (x : ℂ) := by
    simpa using (hasDerivAt_id (x : ℂ)).cpow_const hslit
  have h2 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
  simpa using h1.comp x h2

private lemma norm_cpow_sub_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (s : ℂ) (hσ : 0 ≤ s.re) :
    ‖(a : ℂ) ^ (-s) - (b : ℂ) ^ (-s)‖ ≤ ‖s‖ * a ^ (-(s.re + 1)) * (b - a) := by
  have hderiv : ∀ x ∈ Set.Icc a b,
      HasDerivWithinAt (fun y : ℝ => (y : ℂ) ^ (-s)) ((-s) * (x : ℂ) ^ (-s - 1)) (Set.Icc a b) x :=
    fun x hx => (hasDerivAt_ofReal_cpow (lt_of_lt_of_le ha hx.1) (-s)).hasDerivWithinAt
  have hbound : ∀ x ∈ Set.Icc a b, ‖(-s) * (x : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * a ^ (-(s.re + 1)) := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le ha hx.1
    rw [norm_mul, norm_neg, norm_ofReal_cpow_of_pos hxpos]
    have hre : (-s - 1).re = -(s.re + 1) := by simp; ring
    rw [hre]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos ha hx.1 (by linarith)) (norm_nonneg s)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound (convex_Icc a b)
    (Set.right_mem_Icc.mpr hab) (Set.left_mem_Icc.mpr hab)
  simpa [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hab)] using hmvt

private lemma tsum_nat_rpow_tail_le {M : ℕ} (hM : 2 ≤ M) {σ : ℝ} (hσ : 0 < σ) :
    Summable (fun k : ℕ => ((M + k : ℕ) : ℝ) ^ (-(σ + 1))) ∧
    ∑' k : ℕ, ((M + k : ℕ) : ℝ) ^ (-(σ + 1)) ≤ ((M - 1 : ℕ) : ℝ) ^ (-σ) / σ := by
  have hstep : ∀ k : ℕ, ((M + k : ℕ) : ℝ) ^ (-(σ + 1)) ≤
      (((M - 1 + k : ℕ) : ℝ) ^ (-σ) - ((M + k : ℕ) : ℝ) ^ (-σ)) / σ := by
    intro k
    have ha : (0 : ℝ) < ((M - 1 + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M - 1 + k)
    have hlt : ((M - 1 + k : ℕ) : ℝ) < ((M + k : ℕ) : ℝ) := by
      exact_mod_cast (by omega : M - 1 + k < M + k)
    have hdiff_eq : ((M + k : ℕ) : ℝ) - ((M - 1 + k : ℕ) : ℝ) = 1 := by
      have : M + k = (M - 1 + k) + 1 := by omega
      rw [this]; push_cast; ring
    have hcont : ContinuousOn (fun x : ℝ => x ^ (-σ))
        (Set.Icc ((M - 1 + k : ℕ) : ℝ) ((M + k : ℕ) : ℝ)) :=
      fun x hx => (Real.continuousAt_rpow_const x (-σ) (Or.inl (lt_of_lt_of_le ha hx.1).ne')).continuousWithinAt
    have hderiv : ∀ x ∈ Set.Ioo ((M - 1 + k : ℕ) : ℝ) ((M + k : ℕ) : ℝ),
        HasDerivAt (fun y : ℝ => y ^ (-σ)) ((-σ) * x ^ (-σ - 1)) x :=
      fun x hx => Real.hasDerivAt_rpow_const (Or.inl (lt_trans ha hx.1).ne')
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => x ^ (-σ))
      (fun x => (-σ) * x ^ (-σ - 1)) hlt hcont hderiv
    rw [hdiff_eq, div_one] at hslope
    have hc_pos : 0 < c := lt_trans ha hc.1
    have hle : ((M + k : ℕ) : ℝ) ^ (-(σ + 1)) ≤ c ^ (-(σ + 1)) :=
      Real.rpow_le_rpow_of_nonpos hc_pos hc.2.le (by linarith)
    rw [show -σ - 1 = -(σ + 1) by ring] at hslope
    rw [le_div_iff₀ hσ]
    linarith [mul_le_mul_of_nonneg_left hle hσ.le]
  have hpart : ∀ K : ℕ, ∑ k ∈ Finset.range K, ((M + k : ℕ) : ℝ) ^ (-(σ + 1)) ≤
      ((M - 1 : ℕ) : ℝ) ^ (-σ) / σ := by
    intro K
    refine le_trans (Finset.sum_le_sum fun k _ => hstep k) ?_
    rw [← Finset.sum_div]
    have htele : ∑ k ∈ Finset.range K,
        (((M - 1 + k : ℕ) : ℝ) ^ (-σ) - ((M + k : ℕ) : ℝ) ^ (-σ)) =
        ((M - 1 : ℕ) : ℝ) ^ (-σ) - ((M - 1 + K : ℕ) : ℝ) ^ (-σ) := by
      have h1 := Finset.sum_range_sub (fun k : ℕ => ((M - 1 + k : ℕ) : ℝ) ^ (-σ)) K
      have hrev : ∑ k ∈ Finset.range K,
          (((M - 1 + k : ℕ) : ℝ) ^ (-σ) - ((M + k : ℕ) : ℝ) ^ (-σ)) =
          -(∑ k ∈ Finset.range K,
            (((M - 1 + (k + 1) : ℕ) : ℝ) ^ (-σ) - ((M - 1 + k : ℕ) : ℝ) ^ (-σ))) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hk : M - 1 + (k + 1) = M + k := by omega
        rw [hk]; ring
      rw [hrev, h1]; simp
    rw [htele]
    have hnn : 0 ≤ ((M - 1 + K : ℕ) : ℝ) ^ (-σ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    exact div_le_div_of_nonneg_right (by linarith) hσ.le
  have hsum : Summable (fun k : ℕ => ((M + k : ℕ) : ℝ) ^ (-(σ + 1))) :=
    summable_of_sum_range_le (fun k => Real.rpow_nonneg (Nat.cast_nonneg _) _) hpart
  exact ⟨hsum, Real.tsum_le_of_sum_range_le (fun k => Real.rpow_nonneg (Nat.cast_nonneg _) _) hpart⟩

/-! ## Section 7: First-order Euler–Maclaurin formula for `riemannZeta` -/

private def emTerm (s : ℂ) (n : ℕ) : ℂ :=
  ((n + 1 : ℕ) : ℂ) ^ (-s) -
    (((n + 1 : ℕ) : ℂ) ^ (1 - s) - (n : ℂ) ^ (1 - s)) / (1 - s)

private lemma norm_emTerm_le {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hσ : 0 < s.re) (hs1 : s ≠ 1) :
    ‖emTerm s n‖ ≤ ‖s‖ * (n : ℝ) ^ (-(s.re + 1)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  let F : ℝ → ℂ := fun x =>
    (x : ℂ) ^ (1 - s) / (1 - s) - ((n + 1 : ℕ) : ℂ) ^ (-s) * (x : ℂ)
  have hF_deriv : ∀ x ∈ Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ),
      HasDerivWithinAt F ((x : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s))
        (Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) x := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le hn_pos hx.1
    have h1 := (hasDerivAt_ofReal_cpow hxpos (1 - s)).div_const (1 - s)
    have h2 : HasDerivAt (fun y : ℝ => ((n + 1 : ℕ) : ℂ) ^ (-s) * (y : ℂ))
        (((n + 1 : ℕ) : ℂ) ^ (-s) * 1) x :=
      (Complex.ofRealCLM.hasDerivAt).const_mul _
    have hsub := (h1.sub h2).hasDerivWithinAt (s := Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ))
    convert hsub using 1
    have hexp : (1 - s) - 1 = -s := by ring
    rw [hexp, mul_div_cancel_left₀ _ h1s, mul_one]
  have hF_bound : ∀ x ∈ Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ),
      ‖(x : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)‖ ≤ ‖s‖ * (n : ℝ) ^ (-(s.re + 1)) := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le hn_pos hx.1
    have h1 := norm_cpow_sub_le hxpos hx.2 s hσ.le
    have hlen : ((n + 1 : ℕ) : ℝ) - x ≤ 1 := by
      have : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      linarith [hx.1]
    have hpow : x ^ (-(s.re + 1)) ≤ (n : ℝ) ^ (-(s.re + 1)) :=
      Real.rpow_le_rpow_of_nonpos hn_pos hx.1 (by linarith)
    calc ‖(x : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)‖
        ≤ ‖s‖ * x ^ (-(s.re + 1)) * (((n + 1 : ℕ) : ℝ) - x) := h1
      _ ≤ ‖s‖ * (n : ℝ) ^ (-(s.re + 1)) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow (norm_nonneg s)) hlen
            (sub_nonneg.mpr hx.2) (by positivity)
      _ = ‖s‖ * (n : ℝ) ^ (-(s.re + 1)) := mul_one _
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hF_deriv hF_bound
    (convex_Icc _ _) (Set.left_mem_Icc.mpr (by push_cast; linarith))
    (Set.right_mem_Icc.mpr (by push_cast; linarith))
  have hdiff_F : F ((n + 1 : ℕ) : ℝ) - F (n : ℝ) = -emTerm s n := by
    dsimp [F, emTerm]
    have hsub1 : ((n + 1 : ℕ) : ℂ) - (n : ℂ) = 1 := by push_cast; ring
    have h1 : (((n + 1 : ℕ) : ℂ) ^ (1 - s) / (1 - s) - ((n + 1 : ℕ) : ℂ) ^ (-s) * ((n + 1 : ℕ) : ℂ)) -
        ((n : ℂ) ^ (1 - s) / (1 - s) - ((n + 1 : ℕ) : ℂ) ^ (-s) * (n : ℂ)) =
        (((n + 1 : ℕ) : ℂ) ^ (1 - s) - (n : ℂ) ^ (1 - s)) / (1 - s) -
        ((n + 1 : ℕ) : ℂ) ^ (-s) * (((n + 1 : ℕ) : ℂ) - (n : ℂ)) := by ring
    rw [h1, hsub1]
    ring
  rw [hdiff_F, norm_neg] at hmvt
  have hdist : ‖((n + 1 : ℕ) : ℝ) - (n : ℝ)‖ = 1 := by
    rw [show ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 by push_cast; ring, norm_one]
  rwa [hdist, mul_one] at hmvt

private lemma isPreconnected_rightHalfPlane_ne_one :
    IsPreconnected {s : ℂ | 0 < s.re ∧ s ≠ 1} := by
  let U : Set ℂ := {s : ℂ | 0 < s.re ∧ s ≠ 1}
  have hbase : (2 : ℂ) ∈ U := ⟨by norm_num, by norm_num⟩
  have hjoin : ∀ z ∈ U, JoinedIn U z 2 := by
    intro z hz
    have hseg : ∀ a b : ℂ, (∀ t ∈ Set.Icc (0 : ℝ) 1,
        (1 - (t : ℂ)) * a + (t : ℂ) * b ∈ U) → JoinedIn U a b := by
      intro a b hab
      refine ⟨⟨⟨fun t => (1 - ((t : ℝ) : ℂ)) * a + ((t : ℝ) : ℂ) * b, by fun_prop⟩,
        by simp, by simp⟩, fun t => hab t t.2⟩
    by_cases him : z.im ≠ 0
    · -- Two-segment path `z → 2 + z.im * I → 2`
      let w : ℂ := ⟨2, z.im⟩
      have h1 : JoinedIn U z w := by
        apply hseg
        intro t ht
        refine ⟨?_, ?_⟩
        · simp only [w, Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.one_re,
            Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, Complex.one_im, zero_sub,
            mul_zero, sub_zero, neg_mul, sub_neg_eq_add]
          by_cases ht0 : t = 0
          · subst ht0; simpa using hz.1
          · have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
            nlinarith [hz.1, ht.2, htp]
        · intro heq
          have := congrArg Complex.im heq
          simp [w] at this
          exact him (by linarith)
      have h2 : JoinedIn U w 2 := by
        apply hseg
        intro t ht
        refine ⟨?_, ?_⟩
        · simp [w]; linarith
        · intro heq
          have := congrArg Complex.re heq
          simp [w] at this
          linarith
      exact h1.trans h2
    · push_neg at him
      by_cases hre : 1 < z.re
      · apply hseg
        intro t ht
        refine ⟨?_, ?_⟩
        · simp; nlinarith [ht.1, ht.2, hre]
        · intro heq
          have h1 := congrArg Complex.re heq
          simp at h1
          by_cases ht1 : t = 1
          · subst ht1; linarith
          · have h1t : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht.2 ht1)
            nlinarith [ht.1, hre]
      · -- `0 < z.re < 1`, go `z → z + I → 2 + I → 2`
        have hlt1 : z.re < 1 := lt_of_le_of_ne (le_of_not_gt hre) (by
          intro h; apply hz.2; exact Complex.ext h him)
        let w1 : ℂ := ⟨z.re, 1⟩
        let w2 : ℂ := ⟨2, 1⟩
        have h1 : JoinedIn U z w1 := by
          apply hseg; intro t ht
          refine ⟨by simp [w1]; linarith [hz.1], fun heq => by
            have := congrArg Complex.re heq; simp [w1] at this; linarith⟩
        have h2 : JoinedIn U w1 w2 := by
          apply hseg; intro t ht
          refine ⟨?_, fun heq => by
            have := congrArg Complex.im heq; simp [w1, w2] at this⟩
          simp [w1, w2]
          by_cases ht0 : t = 0
          · subst ht0; simpa using hz.1
          · have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
            nlinarith [hz.1, ht.2, htp]
        have h3 : JoinedIn U w2 2 := by
          apply hseg; intro t ht
          refine ⟨by simp [w2]; linarith, fun heq => by
            have := congrArg Complex.re heq; simp [w2] at this; linarith⟩
        exact (h1.trans h2).trans h3
  have hpath : IsPathConnected U := ⟨2, hbase, fun {z} hz => (hjoin z hz).symm⟩
  exact hpath.isConnected.isPreconnected

private lemma riemannZeta_eq_sum_add_tsum {M : ℕ} (hM : 2 ≤ M) {s : ℂ}
    (hσ : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s = (∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ (-s)) +
      (M : ℂ) ^ (1 - s) / (s - 1) + ∑' k : ℕ, emTerm s (M + k) := by
  let U : Set ℂ := {z : ℂ | 0 < z.re ∧ z ≠ 1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
  let G : ℂ → ℂ := fun z =>
    (∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ (-z)) +
      (M : ℂ) ^ (1 - z) / (z - 1) + ∑' k : ℕ, emTerm z (M + k)
  -- Step 1: `G` is differentiable on `U`.
  have hG_diff : DifferentiableOn ℂ G U := by
    intro z₀ hz₀
    -- Pick a small ball `ball z₀ r ⊆ U` with `re ≥ ε > 0`
    have hε_pos : 0 < z₀.re / 2 := half_pos hz₀.1
    obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hU_open z₀ hz₀
    let r : ℝ := min (r₁ / 2) (z₀.re / 2)
    have hr_pos : 0 < r := lt_min (half_pos hr₁_pos) hε_pos
    have hball_sub : Metric.closedBall z₀ r ⊆ U := by
      intro z hz
      apply hr₁_sub
      exact lt_of_le_of_lt hz (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₁_pos))
    have hre_ge : ∀ z ∈ Metric.closedBall z₀ r, z₀.re / 2 ≤ z.re := by
      intro z hz
      have hdist : |z.re - z₀.re| ≤ r := by
        calc |z.re - z₀.re| = |(z - z₀).re| := by simp
          _ ≤ ‖z - z₀‖ := by rw [Complex.norm_eq_abs]; exact Complex.abs_re_le_abs _
          _ ≤ r := Metric.mem_closedBall.mp hz
      have hr_le : r ≤ z₀.re / 2 := min_le_right _ _
      linarith [(abs_le.mp hdist).1]
    have hnorm_le : ∀ z ∈ Metric.closedBall z₀ r, ‖z‖ ≤ ‖z₀‖ + r := by
      intro z hz
      have hd : ‖z - z₀‖ ≤ r := Metric.mem_closedBall.mp hz
      calc ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
        _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
        _ ≤ r + ‖z₀‖ := add_le_add_right hd _
        _ = ‖z₀‖ + r := add_comm _ _
    have hterm_diff : ∀ k : ℕ, DifferentiableOn ℂ (fun z => emTerm z (M + k)) (Metric.ball z₀ r) := by
      intro k z hz
      have hzU : z ∈ U := hball_sub (Metric.ball_subset_closedBall hz)
      have h1z : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr hzU.2.symm
      have hpos1 : (0 : ℝ) < ((M + k + 1 : ℕ) : ℝ) := by positivity
      have hpos2 : (0 : ℝ) < ((M + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M + k)
      have hd1 : DifferentiableAt ℂ (fun w : ℂ => ((M + k + 1 : ℕ) : ℂ) ^ (-w)) z :=
        (differentiableAt_const _).cpow differentiableAt_id.neg (Or.inl (by simpa using hpos1))
      have hd2 : DifferentiableAt ℂ (fun w : ℂ => ((M + k + 1 : ℕ) : ℂ) ^ (1 - w)) z :=
        (differentiableAt_const _).cpow ((differentiableAt_const 1).sub differentiableAt_id)
          (Or.inl (by simpa using hpos1))
      have hd3 : DifferentiableAt ℂ (fun w : ℂ => ((M + k : ℕ) : ℂ) ^ (1 - w)) z :=
        (differentiableAt_const _).cpow ((differentiableAt_const 1).sub differentiableAt_id)
          (Or.inl (by simpa using hpos2))
      have hd4 : DifferentiableAt ℂ (fun w : ℂ => (1 : ℂ) - w) z :=
        (differentiableAt_const 1).sub differentiableAt_id
      exact (hd1.sub ((hd2.sub hd3).div hd4 h1z)).differentiableWithinAt
    have hM_summable : Summable (fun k : ℕ => (‖z₀‖ + r) * ((M + k : ℕ) : ℝ) ^ (-(z₀.re / 2 + 1))) :=
      (tsum_nat_rpow_tail_le hM hε_pos).1.mul_left _
    have hM_bound : ∀ k : ℕ, ∀ z ∈ Metric.ball z₀ r,
        ‖emTerm z (M + k)‖ ≤ (‖z₀‖ + r) * ((M + k : ℕ) : ℝ) ^ (-(z₀.re / 2 + 1)) := by
      intro k z hz
      have hzc := Metric.ball_subset_closedBall hz
      have hzU := hball_sub hzc
      have h1 := norm_emTerm_le (by omega : 1 ≤ M + k) hzU.1 hzU.2
      have hpow : ((M + k : ℕ) : ℝ) ^ (-(z.re + 1)) ≤ ((M + k : ℕ) : ℝ) ^ (-(z₀.re / 2 + 1)) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ M + k))
          (by linarith [hre_ge z hzc])
      exact le_trans h1 (mul_le_mul (hnorm_le z hzc) hpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity))
    have hunif : TendstoUniformlyOn (fun N : ℕ => fun z : ℂ => ∑ k ∈ Finset.range N, emTerm z (M + k))
        (fun z : ℂ => ∑' k : ℕ, emTerm z (M + k)) atTop (Metric.ball z₀ r) := by
      have h := tendstoUniformlyOn_tsum_nat hM_summable hM_bound
      exact h
    have htsum_diff : DifferentiableOn ℂ (fun z => ∑' k : ℕ, emTerm z (M + k)) (Metric.ball z₀ r) :=
      hunif.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall fun N =>
        DifferentiableOn.sum fun k _ => hterm_diff k) Metric.isOpen_ball
    have htsum_at : DifferentiableAt ℂ (fun z => ∑' k : ℕ, emTerm z (M + k)) z₀ :=
      htsum_diff.differentiableAt (Metric.ball_mem_nhds z₀ hr_pos)
    have hfin_at : DifferentiableAt ℂ (fun z => ∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ (-z)) z₀ := by
      refine DifferentiableAt.sum fun n hn => ?_
      have hnpos : (0 : ℝ) < (n : ℝ) := by
        exact_mod_cast (lt_of_lt_of_le zero_lt_one (Finset.mem_Icc.mp hn).1)
      exact (differentiableAt_const _).cpow differentiableAt_id.neg (Or.inl (by simpa using hnpos))
    have hM_at : DifferentiableAt ℂ (fun z => (M : ℂ) ^ (1 - z) / (z - 1)) z₀ := by
      have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      exact ((differentiableAt_const _).cpow ((differentiableAt_const 1).sub differentiableAt_id)
        (Or.inl (by simpa using hMpos))).div (differentiableAt_id.sub (differentiableAt_const 1))
        (sub_ne_zero.mpr hz₀.2)
    exact ((hfin_at.add hM_at).add htsum_at).differentiableWithinAt
  -- Step 2: `riemannZeta` is differentiable on `U`.
  have hZ_diff : DifferentiableOn ℂ riemannZeta U :=
    fun z hz => (differentiableAt_riemannZeta hz.2).differentiableWithinAt
  -- Step 3: `G = riemannZeta` on `{z | 1 < z.re}`.
  have heq_gt1 : ∀ z : ℂ, 1 < z.re → riemannZeta z = G z := by
    intro z hz
    have hz1 : z ≠ 1 := fun h => by rw [h] at hz; simp at hz
    have h1z : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr hz1.symm
    have hsum_cpow : Summable (fun n : ℕ => (n : ℂ) ^ (-z)) := by
      have h := Complex.summable_one_div_nat_cpow.mpr hz
      refine h.congr fun n => ?_
      rw [one_div, Complex.cpow_neg]
    have hzeta : riemannZeta z = ∑' n : ℕ, (n : ℂ) ^ (-z) := by
      rw [zeta_eq_tsum_one_div_nat_cpow hz]
      refine tsum_congr fun n => ?_
      rw [one_div, Complex.cpow_neg]
    have htail_em : Summable (fun k : ℕ => emTerm z (M + k)) := by
      refine Summable.of_norm_bounded (g := fun k : ℕ => ‖z‖ * ((M + k : ℕ) : ℝ) ^ (-(z.re + 1)))
        ((tsum_nat_rpow_tail_le hM (by linarith)).1.mul_left _) ?_
      intro k
      exact norm_emTerm_le (by omega) (by linarith) hz1
    have hpart_em : ∀ K : ℕ,
        ∑ k ∈ Finset.range K, emTerm z (M + k) =
          (∑ k ∈ Finset.range K, ((M + k + 1 : ℕ) : ℂ) ^ (-z)) +
            (((M + K : ℕ) : ℂ) ^ (1 - z) - (M : ℂ) ^ (1 - z)) / (z - 1) := by
      intro K
      have htele : ∑ k ∈ Finset.range K,
          (((M + k + 1 : ℕ) : ℂ) ^ (1 - z) - ((M + k : ℕ) : ℂ) ^ (1 - z)) =
          ((M + K : ℕ) : ℂ) ^ (1 - z) - (M : ℂ) ^ (1 - z) := by
        have h := Finset.sum_range_sub (fun k : ℕ => ((M + k : ℕ) : ℂ) ^ (1 - z)) K
        refine Eq.trans ?_ h
        refine Finset.sum_congr rfl fun k _ => ?_
        have hk : M + k + 1 = M + (k + 1) := by omega
        rw [hk]
      calc ∑ k ∈ Finset.range K, emTerm z (M + k)
          = (∑ k ∈ Finset.range K, ((M + k + 1 : ℕ) : ℂ) ^ (-z)) -
              (∑ k ∈ Finset.range K,
                (((M + k + 1 : ℕ) : ℂ) ^ (1 - z) - ((M + k : ℕ) : ℂ) ^ (1 - z))) / (1 - z) := by
            simp only [emTerm, Finset.sum_sub_distrib, ← Finset.sum_div]
        _ = (∑ k ∈ Finset.range K, ((M + k + 1 : ℕ) : ℂ) ^ (-z)) -
              (((M + K : ℕ) : ℂ) ^ (1 - z) - (M : ℂ) ^ (1 - z)) / (1 - z) := by rw [htele]
        _ = (∑ k ∈ Finset.range K, ((M + k + 1 : ℕ) : ℂ) ^ (-z)) +
              (((M + K : ℕ) : ℂ) ^ (1 - z) - (M : ℂ) ^ (1 - z)) / (z - 1) := by
            have : (1 : ℂ) - z = -(z - 1) := by ring
            rw [this, div_neg, sub_neg_eq_add]
    have htend1 : Tendsto (fun K : ℕ => ∑ k ∈ Finset.range K, emTerm z (M + k))
        atTop (𝓝 (∑' k : ℕ, emTerm z (M + k))) :=
      htail_em.hasSum.tendsto_sum_nat
    have htend2 : Tendsto (fun K : ℕ => ∑ k ∈ Finset.range K, ((M + k + 1 : ℕ) : ℂ) ^ (-z))
        atTop (𝓝 (∑' k : ℕ, ((M + k + 1 : ℕ) : ℂ) ^ (-z))) := by
      have hs : Summable (fun k : ℕ => ((k + (M + 1) : ℕ) : ℂ) ^ (-z)) :=
        (summable_nat_add_iff (M + 1)).mpr hsum_cpow
      have heq : (fun k : ℕ => ((M + k + 1 : ℕ) : ℂ) ^ (-z)) =
          (fun k : ℕ => ((k + (M + 1) : ℕ) : ℂ) ^ (-z)) := by
        ext k; congr 2; omega
      rw [heq]
      exact hs.hasSum.tendsto_sum_nat
    have htend3 : Tendsto (fun K : ℕ => ((M + K : ℕ) : ℂ) ^ (1 - z)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hre : (1 - z).re < 0 := by simp; linarith
      have h1 : Tendsto (fun K : ℕ => ((M + K : ℕ) : ℝ) ^ (1 - z).re) atTop (𝓝 0) := by
        have hneg : 0 < -(1 - z).re := by linarith
        have hbase : Tendsto (fun x : ℝ => x ^ (-(-(1 - z).re))) atTop (𝓝 0) :=
          tendsto_rpow_neg_atTop hneg
        have hcomp : Tendsto (fun K : ℕ => ((M + K : ℕ) : ℝ)) atTop atTop :=
          (tendsto_natCast_atTop_atTop (R := ℝ)).comp
            ((tendsto_add_atTop_nat M).congr fun K => Nat.add_comm K M)
        refine (hbase.comp hcomp).congr fun K => ?_
        change ((M + K : ℕ) : ℝ) ^ (-(-(1 - z).re)) = ((M + K : ℕ) : ℝ) ^ (1 - z).re
        rw [neg_neg]
      refine h1.congr' (Eventually.of_forall fun K => ?_)
      have hpos : (0 : ℝ) < ((M + K : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M + K)
      exact (norm_ofReal_cpow_of_pos hpos (1 - z)).symm
    have htend_rhs : Tendsto (fun K : ℕ =>
        (∑ k ∈ Finset.range K, ((M + k + 1 : ℕ) : ℂ) ^ (-z)) +
          (((M + K : ℕ) : ℂ) ^ (1 - z) - (M : ℂ) ^ (1 - z)) / (z - 1))
        atTop (𝓝 ((∑' k : ℕ, ((M + k + 1 : ℕ) : ℂ) ^ (-z)) +
          (0 - (M : ℂ) ^ (1 - z)) / (z - 1))) :=
      htend2.add ((htend3.sub tendsto_const_nhds).div_const _)
    have htsum_eq : ∑' k : ℕ, emTerm z (M + k) =
        (∑' k : ℕ, ((M + k + 1 : ℕ) : ℂ) ^ (-z)) - (M : ℂ) ^ (1 - z) / (z - 1) := by
      have h := tendsto_nhds_unique htend1 (htend_rhs.congr fun K => (hpart_em K).symm)
      simpa [zero_sub, neg_div, sub_eq_add_neg] using h
    have hsplit_zeta : ∑' n : ℕ, (n : ℂ) ^ (-z) =
        (∑ n ∈ Finset.range (M + 1), (n : ℂ) ^ (-z)) +
          ∑' k : ℕ, ((k + (M + 1) : ℕ) : ℂ) ^ (-z) :=
      (sum_add_tsum_nat_add (M + 1) hsum_cpow).symm
    have hrange_eq : ∑ n ∈ Finset.range (M + 1), (n : ℂ) ^ (-z) =
        ∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ (-z) := by
      rw [Finset.sum_range_succ']
      have hz0 : ((0 : ℕ) : ℂ) ^ (-z) = 0 := by
        rw [Nat.cast_zero, Complex.zero_cpow (by intro h; rw [neg_eq_zero] at h; rw [h] at hz; simp at hz; linarith)]
      rw [hz0, add_zero]
      have hIcc : Finset.Icc 1 M = Finset.Ico 1 (M + 1) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      rw [hIcc, Finset.sum_Ico_eq_sum_range]
      have hlen : M + 1 - 1 = M := by omega
      rw [hlen]
      refine Finset.sum_congr rfl fun k _ => by congr 2; omega
    have hshift : (∑' k : ℕ, ((M + k + 1 : ℕ) : ℂ) ^ (-z)) =
        ∑' k : ℕ, ((k + (M + 1) : ℕ) : ℂ) ^ (-z) :=
      tsum_congr fun k => by congr 2; omega
    dsimp [G]
    rw [hzeta, hsplit_zeta, hrange_eq, htsum_eq, hshift]
    ring
  -- Step 4: Identity theorem on `U`.
  have hZ_an : AnalyticOnNhd ℂ riemannZeta U :=
    (Complex.analyticOnNhd_iff_differentiableOn hU_open).mpr hZ_diff
  have hG_an : AnalyticOnNhd ℂ G U :=
    (Complex.analyticOnNhd_iff_differentiableOn hU_open).mpr hG_diff
  have hev : riemannZeta =ᶠ[𝓝 (2 : ℂ)] G := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with z hz
    exact heq_gt1 z hz
  exact hZ_an.eqOn_of_preconnected_of_eventuallyEq hG_an isPreconnected_rightHalfPlane_ne_one
    ⟨by norm_num, by norm_num⟩ hev ⟨hσ, hs1⟩

/-! ## Section 8: Positive imaginary part bounds and conjugation symmetry -/

private lemma cpow_conj_of_pos {x : ℝ} (hx : 0 < x) (s : ℂ) :
    (x : ℂ) ^ (starRingEnd ℂ s) = starRingEnd ℂ ((x : ℂ) ^ s) := by
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [Complex.cpow_def_of_ne_zero hx0, Complex.cpow_def_of_ne_zero hx0,
    ← Complex.exp_conj, map_mul, ← Complex.ofReal_log hx.le, Complex.conj_ofReal]

private lemma hurwitzDiff_conj {u : ℝ} (hu : 0 < u) (s : ℂ) :
    hurwitzDiff u (starRingEnd ℂ s) = starRingEnd ℂ (hurwitzDiff u s) := by
  unfold hurwitzDiff
  change ∑' n : ℕ, (((n : ℂ) + (u : ℂ)) ^ (-(starRingEnd ℂ s)) - (((n + 1 : ℕ) : ℂ)) ^ (-(starRingEnd ℂ s))) =
    Complex.conjCLE (∑' n : ℕ, (((n : ℂ) + (u : ℂ)) ^ (-s) - (((n + 1 : ℕ) : ℂ)) ^ (-s)))
  rw [Complex.conjCLE.map_tsum]
  refine tsum_congr fun n => ?_
  have hpos1 : (0 : ℝ) < (n : ℝ) + u := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hpos2 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hcast1 : ((n : ℂ) + (u : ℂ)) = (((n : ℝ) + u : ℝ) : ℂ) := by push_cast; ring
  have hcast2 : (((n + 1 : ℕ) : ℂ)) = ((((n + 1 : ℕ) : ℝ)) : ℂ) := by push_cast; ring
  rw [hcast1, hcast2]
  change ((((n : ℝ) + u : ℝ) : ℂ) ^ (-(starRingEnd ℂ s)) -
      ((((n + 1 : ℕ) : ℝ)) : ℂ) ^ (-(starRingEnd ℂ s))) =
    starRingEnd ℂ ((((n : ℝ) + u : ℝ) : ℂ) ^ (-s) - ((((n + 1 : ℕ) : ℝ)) : ℂ) ^ (-s))
  rw [map_sub, ← map_neg (starRingEnd ℂ), cpow_conj_of_pos hpos1 (-s), cpow_conj_of_pos hpos2 (-s)]

private lemma emTerm_conj {n : ℕ} (hn : 1 ≤ n) (s : ℂ) :
    emTerm (starRingEnd ℂ s) n = starRingEnd ℂ (emTerm s n) := by
  unfold emTerm
  have hpos1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hpos2 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hcast1 : ((n + 1 : ℕ) : ℂ) = ((((n + 1 : ℕ) : ℝ)) : ℂ) := by push_cast; ring
  have hcast2 : (n : ℂ) = ((n : ℝ) : ℂ) := by push_cast; ring
  have h1s : (1 : ℂ) - starRingEnd ℂ s = starRingEnd ℂ (1 - s) := by simp
  rw [hcast1, hcast2, map_sub, map_div₀, map_sub, map_sub, map_one,
    ← map_neg (starRingEnd ℂ), cpow_conj_of_pos hpos1 (-s),
    h1s, cpow_conj_of_pos hpos1 (1 - s), cpow_conj_of_pos hpos2 (1 - s)]

private lemma riemannZeta_conj_of_pos_re {s : ℂ} (hσ : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta (starRingEnd ℂ s) = starRingEnd ℂ (riemannZeta s) := by
  have hσc : 0 < (starRingEnd ℂ s).re := by rwa [Complex.conj_re]
  have hs1c : starRingEnd ℂ s ≠ 1 := fun h => hs1 (by
    have := congrArg (starRingEnd ℂ) h
    simpa using this)
  rw [riemannZeta_eq_sum_add_tsum (M := 2) le_rfl hσc hs1c,
    riemannZeta_eq_sum_add_tsum (M := 2) le_rfl hσ hs1,
    map_add, map_add, map_sum, map_div₀, map_sub, map_one]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun n hn => ?_
      have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one (Finset.mem_Icc.mp hn).1)
      have hcast : (n : ℂ) = ((n : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, ← map_neg (starRingEnd ℂ), cpow_conj_of_pos hpos (-s)]
    · congr 1
      have h2 : ((2 : ℕ) : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
      have h1s : (1 : ℂ) - starRingEnd ℂ s = starRingEnd ℂ (1 - s) := by simp
      rw [h2, h1s, cpow_conj_of_pos (by norm_num : (0 : ℝ) < 2) (1 - s)]
  · change ∑' k : ℕ, emTerm (starRingEnd ℂ s) (2 + k) =
      Complex.conjCLE (∑' k : ℕ, emTerm s (2 + k))
    rw [Complex.conjCLE.map_tsum]
    refine tsum_congr fun k => ?_
    exact emTerm_conj (by omega) s

/-- Main theorem of card `M04B1B`: Vinogradov–Korobov growth bound for `hurwitzDiff u s` and
`riemannZeta s` on `1/2 ≤ Re s ≤ 1`, `3 ≤ |Im s|`. -/
theorem vk_hurwitz_growth : VKHurwitzGrowthStatement := by
  obtain ⟨A₀, B, hA₀, hB, hlow⟩ := norm_sum_cpow_lower_dyadic
  let C_up : ℝ := 1 + 96 * Real.pi * 16
  have hCup : 0 < C_up := by positivity
  let A : ℝ := 2 * A₀ + 2 * C_up + 12
  have hA : 0 < A := by positivity
  -- Helper: full partial sum `1 ≤ n ≤ ⌊t^2⌋₊` for `s.im ≥ 3`.
  have hsum_full : ∀ (u : ℝ), 0 < u → u ≤ 1 → ∀ s : ℂ,
      (1 / 2 : ℝ) ≤ s.re → s.re ≤ 1 → 3 ≤ s.im →
        ‖∑ n ∈ Finset.Icc 1 (Nat.floor (s.im ^ 2)), ((n : ℂ) + (u : ℂ)) ^ (-s)‖
          ≤ (A₀ + C_up) * s.im ^ (B * (1 - s.re) ^ ((3 : ℝ) / 2)) *
              (Real.log s.im) ^ ((2 : ℝ) / 3) := by
    intro u hu0 hu1 s hσ_lo hσ_hi ht
    set t := s.im
    set M₀ := Nat.floor t
    set M := Nat.floor (t ^ 2)
    have hM₀_le_M : M₀ ≤ M := Nat.floor_mono (by nlinarith)
    have h1_le_M₀ : 1 ≤ M₀ := Nat.le_floor (by norm_num; linarith)
    have hsplit : Finset.Icc 1 M = Finset.Icc 1 M₀ ∪ Finset.Ioc M₀ M := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 M₀) (Finset.Ioc M₀ M) := by
      rw [Finset.disjoint_left]
      intro n h1 h2; simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have h1 := hlow u hu0 hu1 s hσ_lo hσ_hi ht
    have h2 := norm_sum_cpow_upper_dyadic u hu0 hu1 s hσ_lo hσ_hi ht
    have hL_ge1 : 1 ≤ Real.log t := by
      have he : Real.exp 1 ≤ t := by have := Real.exp_one_lt_d9; linarith
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log t := Real.log_le_log (Real.exp_pos 1) he
    have hprod_ge1 : 1 ≤ t ^ (B * (1 - s.re) ^ ((3 : ℝ) / 2)) * (Real.log t) ^ ((2 : ℝ) / 3) :=
      one_le_mul_of_one_le_of_one_le
        (Real.one_le_rpow (by linarith) (mul_nonneg hB.le (Real.rpow_nonneg (by linarith) _)))
        (Real.one_le_rpow hL_ge1 (by norm_num))
    calc ‖∑ n ∈ Finset.Icc 1 M₀, ((n : ℂ) + (u : ℂ)) ^ (-s) +
          ∑ n ∈ Finset.Ioc M₀ M, ((n : ℂ) + (u : ℂ)) ^ (-s)‖
        ≤ ‖∑ n ∈ Finset.Icc 1 M₀, ((n : ℂ) + (u : ℂ)) ^ (-s)‖ +
          ‖∑ n ∈ Finset.Ioc M₀ M, ((n : ℂ) + (u : ℂ)) ^ (-s)‖ := norm_add_le _ _
      _ ≤ A₀ * t ^ (B * (1 - s.re) ^ ((3 : ℝ) / 2)) * (Real.log t) ^ ((2 : ℝ) / 3) + C_up :=
          add_le_add h1 h2
      _ ≤ A₀ * t ^ (B * (1 - s.re) ^ ((3 : ℝ) / 2)) * (Real.log t) ^ ((2 : ℝ) / 3) +
          C_up * (t ^ (B * (1 - s.re) ^ ((3 : ℝ) / 2)) * (Real.log t) ^ ((2 : ℝ) / 3)) :=
          add_le_add_left (le_mul_of_one_le_right hCup.le hprod_ge1) _
      _ = (A₀ + C_up) * t ^ (B * (1 - s.re) ^ ((3 : ℝ) / 2)) * (Real.log t) ^ ((2 : ℝ) / 3) := by
          ring
  -- Helper: tail bound `‖s‖ * ((M - 1) : ℝ)^(-σ) / σ ≤ 6` for `M = ⌊t^2⌋₊`, `t ≥ 3`, `1/2 ≤ σ ≤ 1`.
  have htail_const : ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re → s.re ≤ 1 → 3 ≤ s.im →
      ‖s‖ * (((Nat.floor (s.im ^ 2) - 1 : ℕ) : ℝ) ^ (-s.re) / s.re) ≤ 6 := by
    intro s hσ_lo hσ_hi ht
    set t := s.im
    set M := Nat.floor (t ^ 2)
    have hM_ge9 : 9 ≤ M := Nat.le_floor (by norm_num; nlinarith)
    have hM1_ge : t ^ 2 / 2 ≤ ((M - 1 : ℕ) : ℝ) := by
      have h1 : t ^ 2 - 1 < (M : ℝ) := Nat.sub_one_lt_floor (t ^ 2)
      rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
      nlinarith
    have hnorm_s : ‖s‖ ≤ 2 * t := by
      have h1 : ‖s‖ ≤ |s.re| + |s.im| := by
        rw [Complex.norm_eq_abs]; exact Complex.abs_le_abs_re_add_abs_im s
      rw [_root_.abs_of_nonneg (by linarith), _root_.abs_of_nonneg (by linarith)] at h1
      linarith
    have hpow_le : ((M - 1 : ℕ) : ℝ) ^ (-s.re) ≤ (t ^ 2 / 2) ^ (-(1 / 2 : ℝ)) := by
      calc ((M - 1 : ℕ) : ℝ) ^ (-s.re)
          ≤ ((M - 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ M - 1)) (by linarith)
        _ ≤ (t ^ 2 / 2) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hM1_ge (by norm_num)
    have hval : (t ^ 2 / 2) ^ (-(1 / 2 : ℝ)) = Real.sqrt 2 / t := by
      rw [Real.div_rpow (sq_nonneg t) (by norm_num),
        ← Real.rpow_natCast t 2, ← Real.rpow_mul (by linarith), Nat.cast_ofNat,
        show (2 : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one,
        Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
      field_simp [(by linarith : t ≠ 0), (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
    rw [hval] at hpow_le
    have hinv_σ : (1 : ℝ) / s.re ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := by
      rw [Real.sqrt_le_iff]; norm_num
    have hdiv_le : ((M - 1 : ℕ) : ℝ) ^ (-s.re) / s.re ≤ 3 / t := by
      calc ((M - 1 : ℕ) : ℝ) ^ (-s.re) / s.re
          = ((M - 1 : ℕ) : ℝ) ^ (-s.re) * (1 / s.re) := by ring
        _ ≤ (Real.sqrt 2 / t) * 2 :=
            mul_le_mul hpow_le hinv_σ (by positivity) (by positivity)
        _ ≤ ((3 / 2) / t) * 2 := by gcongr
        _ = 3 / t := by ring
    calc ‖s‖ * (((M - 1 : ℕ) : ℝ) ^ (-s.re) / s.re)
        ≤ (2 * t) * (3 / t) := mul_le_mul hnorm_s hdiv_le (by positivity) (by positivity)
      _ = 6 := by field_simp [(by linarith : t ≠ 0)]; ring
  -- Positive-Im bound for `hurwitzDiff`.
  have hhurw_pos : ∀ (u : ℝ), 0 < u → u ≤ 1 → ∀ s : ℂ,
      (1 / 2 : ℝ) ≤ s.re → s.re ≤ 1 → 3 ≤ s.im →
        ‖hurwitzDiff u s‖ ≤
          A * u⁻¹ * s.im ^ (B * (1 - s.re) ^ ((3 : ℝ) / 2)) *
            (Real.log s.im) ^ ((2 : ℝ) / 3) := by
    intro u hu0 hu1 s hσ_lo hσ_hi ht
    set t := s.im
    set M := Nat.floor (t ^ 2)
    have hM_ge9 : 9 ≤ M := Nat.le_floor (by norm_num; nlinarith)
    have hterm_bd : ∀ n : ℕ, 1 ≤ n →
        ‖((n : ℂ) + (u : ℂ)) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)‖ ≤
          ‖s‖ * (n : ℝ) ^ (-(s.re + 1)) := by
      intro n hn
      have hcast1 : ((n : ℂ) + (u : ℂ)) = (((n : ℝ) + u : ℝ) : ℂ) := by push_cast; ring
      have hcast2 : ((n + 1 : ℕ) : ℂ) = ((((n + 1 : ℕ) : ℝ)) : ℂ) := by push_cast; ring
      rw [hcast1, hcast2]
      have hpos : (0 : ℝ) < (n : ℝ) + u := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hle : (n : ℝ) + u ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
      have h1 := norm_cpow_sub_le hpos hle s (by linarith)
      have hlen : ((n + 1 : ℕ) : ℝ) - ((n : ℝ) + u) ≤ 1 := by push_cast; linarith
      have hpow : ((n : ℝ) + u) ^ (-(s.re + 1)) ≤ (n : ℝ) ^ (-(s.re + 1)) :=
        Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (by omega : 0 < n)) (by linarith) (by linarith)
      calc ‖(((n : ℝ) + u : ℝ) : ℂ) ^ (-s) - ((((n + 1 : ℕ) : ℝ)) : ℂ) ^ (-s)‖
          ≤ ‖s‖ * ((n : ℝ) + u) ^ (-(s.re + 1)) * (((n + 1 : ℕ) : ℝ) - ((n : ℝ) + u)) := h1
        _ ≤ ‖s‖ * (n : ℝ) ^ (-(s.re + 1)) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpow (norm_nonneg s)) hlen
              (sub_nonneg.mpr hle) (by positivity)
        _ = ‖s‖ * (n : ℝ) ^ (-(s.re + 1)) := mul_one _
    have htail_sum : Summable (fun k : ℕ =>
        (((k + (M + 1) : ℕ) : ℂ) + (u : ℂ)) ^ (-s) - ((k + (M + 1) + 1 : ℕ) : ℂ) ^ (-s)) := by
      have htb := (tsum_nat_rpow_tail_le (by omega : 2 ≤ M + 1) (by linarith : 0 < s.re)).1.mul_left ‖s‖
      have htb' : Summable (fun k : ℕ => ‖s‖ * ((k + (M + 1) : ℕ) : ℝ) ^ (-(s.re + 1))) :=
        htb.congr fun k => by congr 3; omega
      refine Summable.of_norm_bounded (g := _) htb' ?_
      intro k
      exact hterm_bd (k + (M + 1)) (by omega)
    have hfull_sum : Summable (fun n : ℕ => ((n : ℂ) + (u : ℂ)) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)) :=
      (summable_nat_add_iff (M + 1)).mp htail_sum
    unfold hurwitzDiff
    rw [← sum_add_tsum_nat_add (M + 1) hfull_sum]
    have hrange : ∑ n ∈ Finset.range (M + 1), (((n : ℂ) + (u : ℂ)) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s))
        = ((u : ℂ) ^ (-s) - 1) +
          (∑ n ∈ Finset.Icc 1 M, ((n : ℂ) + (u : ℂ)) ^ (-s)) -
          (∑ n ∈ Finset.Icc 1 M, ((n : ℂ) + (1 : ℝ)) ^ (-s)) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_add, Nat.cast_one, Complex.one_cpow]
      rw [Finset.sum_sub_distrib]
      have hIcc : Finset.Icc 1 M = Finset.Ico 1 (M + 1) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      rw [hIcc, Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
      have hlen : M + 1 - 1 = M := by omega
      rw [hlen]
      have h1 : ∑ x ∈ Finset.range M, (((x + 1 : ℕ) : ℂ) + (u : ℂ)) ^ (-s) =
          ∑ x ∈ Finset.range M, (((1 + x : ℕ) : ℂ) + (u : ℂ)) ^ (-s) :=
        Finset.sum_congr rfl fun x _ => by congr 3; omega
      have h2 : ∑ x ∈ Finset.range M, ((x + 1 + 1 : ℕ) : ℂ) ^ (-s) =
          ∑ x ∈ Finset.range M, (((1 + x : ℕ) : ℂ) + ((1 : ℝ) : ℂ)) ^ (-s) :=
        Finset.sum_congr rfl fun x _ => by congr 1; push_cast; ring
      rw [h1, h2]; ring
    rw [hrange]
    have h0 : ‖(u : ℂ) ^ (-s) - 1‖ ≤ 2 * u⁻¹ := by
      refine le_trans (norm_sub_le _ _) ?_
      rw [norm_ofReal_cpow_of_pos hu0, Complex.neg_re, norm_one]
      have h1 : u ^ (-s.re) ≤ u⁻¹ := by
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_ge hu0 hu1 (by linarith)
      have h2 : (1 : ℝ) ≤ u⁻¹ := (one_le_inv₀ hu0).mpr hu1
      linarith
    have hu_inv : (1 : ℝ) ≤ u⁻¹ := (one_le_inv₀ hu0).mpr hu1
    have h1 := hsum_full u hu0 hu1 s hσ_lo hσ_hi ht
    have h2 := hsum_full 1 zero_lt_one le_rfl s hσ_lo hσ_hi ht
    have htail_norm : ‖∑' k : ℕ,
        ((((k + (M + 1) : ℕ) : ℂ) + (u : ℂ)) ^ (-s) - ((k + (M + 1) + 1 : ℕ) : ℂ) ^ (-s))‖ ≤ 6 := by
      have htb := tsum_nat_rpow_tail_le (by omega : 2 ≤ M + 1) (by linarith : 0 < s.re)
      have htb_shift : (∑' k : ℕ, ‖s‖ * ((k + (M + 1) : ℕ) : ℝ) ^ (-(s.re + 1))) =
          ∑' k : ℕ, ‖s‖ * ((M + 1 + k : ℕ) : ℝ) ^ (-(s.re + 1)) :=
        tsum_congr fun k => by congr 3; omega
      have htb_sum' : Summable (fun k : ℕ => ‖s‖ * ((k + (M + 1) : ℕ) : ℝ) ^ (-(s.re + 1))) :=
        (htb.1.mul_left ‖s‖).congr fun k => by congr 3; omega
      have hle1 : ‖∑' k : ℕ,
          ((((k + (M + 1) : ℕ) : ℂ) + (u : ℂ)) ^ (-s) - ((k + (M + 1) + 1 : ℕ) : ℂ) ^ (-s))‖ ≤
          ∑' k : ℕ, ‖s‖ * ((M + 1 + k : ℕ) : ℝ) ^ (-(s.re + 1)) := by
        rw [← htb_shift]
        refine le_trans (norm_tsum_le_tsum_norm htail_sum.norm) ?_
        exact tsum_le_tsum (fun k => hterm_bd (k + (M + 1)) (by omega))
          htail_sum.norm htb_sum'
      rw [tsum_mul_left] at hle1
      have hM_le : ((M : ℕ) : ℝ) ^ (-s.re) ≤ ((M - 1 : ℕ) : ℝ) ^ (-s.re) :=
        Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (by omega : 0 < M - 1))
          (by exact_mod_cast (by omega : M - 1 ≤ M)) (by linarith)
      calc _ ≤ ‖s‖ * (((M + 1 - 1 : ℕ) : ℝ) ^ (-s.re) / s.re) :=
            le_trans hle1 (mul_le_mul_of_nonneg_left htb.2 (norm_nonneg s))
        _ = ‖s‖ * ((M : ℝ) ^ (-s.re) / s.re) := by simp
        _ ≤ ‖s‖ * (((M - 1 : ℕ) : ℝ) ^ (-s.re) / s.re) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hM_le (by linarith)) (norm_nonneg s)
        _ ≤ 6 := htail_const s hσ_lo hσ_hi ht
    have hL_ge1 : 1 ≤ Real.log t := by
      have he : Real.exp 1 ≤ t := by have := Real.exp_one_lt_d9; linarith
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log t := Real.log_le_log (Real.exp_pos 1) he
    have hprod_ge1 : 1 ≤ t ^ (B * (1 - s.re) ^ ((3 : ℝ) / 2)) * (Real.log t) ^ ((2 : ℝ) / 3) :=
      one_le_mul_of_one_le_of_one_le
        (Real.one_le_rpow (by linarith) (mul_nonneg hB.le (Real.rpow_nonneg (by linarith) _)))
        (Real.one_le_rpow hL_ge1 (by norm_num))
    set P := t ^ (B * (1 - s.re) ^ ((3 : ℝ) / 2)) * (Real.log t) ^ ((2 : ℝ) / 3)
    have htri : ‖((u : ℂ) ^ (-s) - 1) +
        (∑ n ∈ Finset.Icc 1 M, ((n : ℂ) + (u : ℂ)) ^ (-s)) -
        (∑ n ∈ Finset.Icc 1 M, ((n : ℂ) + (1 : ℝ)) ^ (-s)) +
        ∑' k : ℕ, ((((k + (M + 1) : ℕ) : ℂ) + (u : ℂ)) ^ (-s) - ((k + (M + 1) + 1 : ℕ) : ℂ) ^ (-s))‖
        ≤ 2 * u⁻¹ + (A₀ + C_up) * P + (A₀ + C_up) * P + 6 := by
      have ha1 := norm_add_le
        (((u : ℂ) ^ (-s) - 1) + (∑ n ∈ Finset.Icc 1 M, ((n : ℂ) + (u : ℂ)) ^ (-s)) -
          (∑ n ∈ Finset.Icc 1 M, ((n : ℂ) + (1 : ℝ)) ^ (-s)))
        (∑' k : ℕ, ((((k + (M + 1) : ℕ) : ℂ) + (u : ℂ)) ^ (-s) - ((k + (M + 1) + 1 : ℕ) : ℂ) ^ (-s)))
      have ha2 := norm_sub_le
        (((u : ℂ) ^ (-s) - 1) + (∑ n ∈ Finset.Icc 1 M, ((n : ℂ) + (u : ℂ)) ^ (-s)))
        (∑ n ∈ Finset.Icc 1 M, ((n : ℂ) + (1 : ℝ)) ^ (-s))
      have ha3 := norm_add_le ((u : ℂ) ^ (-s) - 1)
        (∑ n ∈ Finset.Icc 1 M, ((n : ℂ) + (u : ℂ)) ^ (-s))
      have h1' : ‖∑ n ∈ Finset.Icc 1 M, ((n : ℂ) + (u : ℂ)) ^ (-s)‖ ≤ (A₀ + C_up) * P := by
        simpa [P, mul_assoc] using h1
      have h2' : ‖∑ n ∈ Finset.Icc 1 M, ((n : ℂ) + (1 : ℝ)) ^ (-s)‖ ≤ (A₀ + C_up) * P := by
        simpa [P, mul_assoc] using h2
      calc _ ≤ ‖((u : ℂ) ^ (-s) - 1) + (∑ n ∈ Finset.Icc 1 M, ((n : ℂ) + (u : ℂ)) ^ (-s)) -
            (∑ n ∈ Finset.Icc 1 M, ((n : ℂ) + (1 : ℝ)) ^ (-s))‖ +
            ‖∑' k : ℕ, ((((k + (M + 1) : ℕ) : ℂ) + (u : ℂ)) ^ (-s) - ((k + (M + 1) + 1 : ℕ) : ℂ) ^ (-s))‖ := ha1
        _ ≤ (‖((u : ℂ) ^ (-s) - 1) + (∑ n ∈ Finset.Icc 1 M, ((n : ℂ) + (u : ℂ)) ^ (-s))‖ +
            ‖∑ n ∈ Finset.Icc 1 M, ((n : ℂ) + (1 : ℝ)) ^ (-s)‖) + 6 :=
            add_le_add ha2 htail_norm
        _ ≤ ((‖(u : ℂ) ^ (-s) - 1‖ + ‖∑ n ∈ Finset.Icc 1 M, ((n : ℂ) + (u : ℂ)) ^ (-s)‖) +
            (A₀ + C_up) * P) + 6 :=
            add_le_add (add_le_add ha3 h2') le_rfl
        _ ≤ (2 * u⁻¹ + (A₀ + C_up) * P) + (A₀ + C_up) * P + 6 :=
            add_le_add (add_le_add (add_le_add h0 h1') le_rfl) le_rfl
    have hfin : 2 * u⁻¹ + (A₀ + C_up) * P + (A₀ + C_up) * P + 6 ≤ A * u⁻¹ * P := by
      have h1_uP : 1 ≤ u⁻¹ * P := one_le_mul_of_one_le_of_one_le hu_inv hprod_ge1
      have hP_uP : P ≤ u⁻¹ * P := le_mul_of_one_le_left (by linarith) hu_inv
      have hu_uP : u⁻¹ ≤ u⁻¹ * P := le_mul_of_one_le_right (by linarith) hprod_ge1
      have huP_nn : 0 ≤ u⁻¹ * P := by linarith
      dsimp [A]
      calc 2 * u⁻¹ + (A₀ + C_up) * P + (A₀ + C_up) * P + 6
          = 2 * u⁻¹ + 2 * (A₀ + C_up) * P + 6 * 1 := by ring
        _ ≤ 2 * (u⁻¹ * P) + 2 * (A₀ + C_up) * (u⁻¹ * P) + 6 * (u⁻¹ * P) := by
            gcongr
        _ ≤ (2 * A₀ + 2 * C_up + 12) * u⁻¹ * P := by
            nlinarith
    simpa [P, mul_assoc] using le_trans htri hfin
  -- Positive-Im bound for `riemannZeta`.
  have hzeta_pos : ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re → s.re ≤ 1 → 3 ≤ s.im →
      ‖riemannZeta s‖ ≤
        A * s.im ^ (B * (1 - s.re) ^ ((3 : ℝ) / 2)) *
          (Real.log s.im) ^ ((2 : ℝ) / 3) := by
    intro s hσ_lo hσ_hi ht
    set t := s.im
    set M := Nat.floor (t ^ 2)
    have hM_ge9 : 9 ≤ M := Nat.le_floor (by norm_num; nlinarith)
    have hs1 : s ≠ 1 := fun h => by
      have h0 : t = 0 := by dsimp [t]; rw [h]; simp
      linarith
    rw [riemannZeta_eq_sum_add_tsum (by omega : 2 ≤ M) (by linarith) hs1]
    -- Rewrite `∑_{n=1}^M n^{-s} = 1 + ∑_{n=1}^{M-1} (n+1)^{-s}`
    have hsum_eq : ∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ (-s) =
        1 + (∑ n ∈ Finset.Icc 1 M, ((n : ℂ) + (1 : ℝ)) ^ (-s)) - ((M + 1 : ℕ) : ℂ) ^ (-s) := by
      have h1 : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      conv_lhs => rw [h1, Finset.sum_insert (by simp)]
      simp only [Nat.cast_one, Complex.one_cpow]
      have h2 : ∑ n ∈ Finset.Icc 2 M, (n : ℂ) ^ (-s) + ((M + 1 : ℕ) : ℂ) ^ (-s) =
          ∑ n ∈ Finset.Icc 1 M, ((n : ℂ) + (1 : ℝ)) ^ (-s) := by
        have hIcc1 : Finset.Icc 2 M = Finset.Ico 2 (M + 1) := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
        have hIcc2 : Finset.Icc 1 M = Finset.Ico 1 (M + 1) := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
        rw [hIcc1, hIcc2, Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
        have hlen1 : M + 1 - 2 = M - 1 := by omega
        have hlen2 : M + 1 - 1 = M := by omega
        rw [hlen1, hlen2]
        conv_rhs => rw [show M = (M - 1) + 1 by omega, Finset.sum_range_succ]
        congr 1
        · refine Finset.sum_congr rfl fun k _ => by congr 1; push_cast; ring
        · congr 1; push_cast; rw [Nat.cast_sub (by omega : 1 ≤ M)]; push_cast; ring
      linear_combination h2
    have hsum_bd : ‖∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ (-s)‖ ≤
        2 + (A₀ + C_up) * t ^ (B * (1 - s.re) ^ ((3 : ℝ) / 2)) * (Real.log t) ^ ((2 : ℝ) / 3) := by
      rw [hsum_eq]
      have h1 := hsum_full 1 zero_lt_one le_rfl s hσ_lo hσ_hi ht
      have hM1 : ‖((M + 1 : ℕ) : ℂ) ^ (-s)‖ ≤ 1 := by
        have hcast : ((M + 1 : ℕ) : ℂ) = ((((M + 1 : ℕ) : ℝ)) : ℂ) := by push_cast; ring
        rw [hcast, norm_ofReal_cpow_of_pos (by positivity), Complex.neg_re]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ M + 1)) (by linarith)
      have ha1 := norm_sub_le (1 + ∑ n ∈ Finset.Icc 1 M, ((n : ℂ) + (1 : ℝ)) ^ (-s))
        (((M + 1 : ℕ) : ℂ) ^ (-s))
      have ha2 := norm_add_le (1 : ℂ) (∑ n ∈ Finset.Icc 1 M, ((n : ℂ) + (1 : ℝ)) ^ (-s))
      rw [norm_one] at ha2
      linarith
    have hM_term : ‖(M : ℂ) ^ (1 - s) / (s - 1)‖ ≤ 1 := by
      rw [norm_div]
      have hcast : (M : ℂ) = ((M : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, norm_ofReal_cpow_of_pos (by exact_mod_cast (by omega : 0 < M))]
      have hre : (1 - s).re = 1 - s.re := by simp
      rw [hre]
      have hnum : (M : ℝ) ^ (1 - s.re) ≤ t := by
        calc (M : ℝ) ^ (1 - s.re)
            ≤ (t ^ 2) ^ (1 - s.re) :=
              Real.rpow_le_rpow (Nat.cast_nonneg M) (Nat.floor_le (by positivity)) (by linarith)
          _ = t ^ (2 * (1 - s.re)) := by
              rw [← Real.rpow_natCast t 2, ← Real.rpow_mul (by linarith)]
              norm_cast
          _ ≤ t ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          _ = t := Real.rpow_one t
      have hden : t ≤ ‖s - 1‖ := by
        calc t = |(s - 1).im| := by simp [t, _root_.abs_of_nonneg (by linarith : 0 ≤ t)]
          _ ≤ ‖s - 1‖ := by rw [Complex.norm_eq_abs]; exact Complex.abs_im_le_abs _
      exact (div_le_one (lt_of_lt_of_le (by linarith) hden)).mpr (le_trans hnum hden)
    have htail_em : ‖∑' k : ℕ, emTerm s (M + k)‖ ≤ 6 := by
      have htb := tsum_nat_rpow_tail_le (by omega : 2 ≤ M) (by linarith : 0 < s.re)
      have hsum_em : Summable (fun k : ℕ => emTerm s (M + k)) :=
        Summable.of_norm_bounded (g := _) (htb.1.mul_left ‖s‖)
          (fun k => norm_emTerm_le (by omega) (by linarith) hs1)
      have hle1 : ‖∑' k : ℕ, emTerm s (M + k)‖ ≤
          ∑' k : ℕ, ‖s‖ * ((M + k : ℕ) : ℝ) ^ (-(s.re + 1)) := by
        refine le_trans (norm_tsum_le_tsum_norm hsum_em.norm) ?_
        exact tsum_le_tsum (fun k => norm_emTerm_le (by omega) (by linarith) hs1)
          hsum_em.norm (htb.1.mul_left _)
      rw [tsum_mul_left] at hle1
      exact le_trans (le_trans hle1 (mul_le_mul_of_nonneg_left htb.2 (norm_nonneg s)))
        (htail_const s hσ_lo hσ_hi ht)
    have hL_ge1 : 1 ≤ Real.log t := by
      have he : Real.exp 1 ≤ t := by have := Real.exp_one_lt_d9; linarith
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log t := Real.log_le_log (Real.exp_pos 1) he
    have hprod_ge1 : 1 ≤ t ^ (B * (1 - s.re) ^ ((3 : ℝ) / 2)) * (Real.log t) ^ ((2 : ℝ) / 3) :=
      one_le_mul_of_one_le_of_one_le
        (Real.one_le_rpow (by linarith) (mul_nonneg hB.le (Real.rpow_nonneg (by linarith) _)))
        (Real.one_le_rpow hL_ge1 (by norm_num))
    set P := t ^ (B * (1 - s.re) ^ ((3 : ℝ) / 2)) * (Real.log t) ^ ((2 : ℝ) / 3)
    have hsum_bd' : ‖∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ (-s)‖ ≤ 2 + (A₀ + C_up) * P := by
      simpa [P, mul_assoc] using hsum_bd
    have hfin : 2 + (A₀ + C_up) * P + 1 + 6 ≤ A * P := by
      dsimp [A]; nlinarith
    have hgoal : ‖(∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ (-s)) + (M : ℂ) ^ (1 - s) / (s - 1) +
        ∑' k : ℕ, emTerm s (M + k)‖ ≤ A * P :=
      le_trans (le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl))
        (le_trans (add_le_add (add_le_add hsum_bd' hM_term) htail_em) hfin)
    simpa [P, mul_assoc] using hgoal
  -- Final assembly with conjugation symmetry for `s.im ≤ -3`.
  refine ⟨A, B, hA, hB, ?_, ?_⟩
  · intro u hu0 hu1 s hσ_lo hσ_hi htim
    rcases le_or_gt 0 s.im with him | him
    · have ht : 3 ≤ s.im := by rwa [_root_.abs_of_nonneg him] at htim
      simpa [_root_.abs_of_nonneg him] using hhurw_pos u hu0 hu1 s hσ_lo hσ_hi ht
    · have ht : 3 ≤ (starRingEnd ℂ s).im := by
        simp only [Complex.conj_im]
        rwa [_root_.abs_of_neg him] at htim
      have hre : (starRingEnd ℂ s).re = s.re := Complex.conj_re s
      have h := hhurw_pos u hu0 hu1 (starRingEnd ℂ s) (by rwa [hre]) (by rwa [hre]) ht
      rw [hurwitzDiff_conj hu0 s, Complex.norm_eq_abs, Complex.abs_conj, ← Complex.norm_eq_abs,
        hre, Complex.conj_im, ← _root_.abs_of_neg him] at h
      exact h
  · intro s hσ_lo hσ_hi htim
    rcases le_or_gt 0 s.im with him | him
    · have ht : 3 ≤ s.im := by rwa [_root_.abs_of_nonneg him] at htim
      simpa [_root_.abs_of_nonneg him] using hzeta_pos s hσ_lo hσ_hi ht
    · have ht : 3 ≤ (starRingEnd ℂ s).im := by
        simp only [Complex.conj_im]
        rwa [_root_.abs_of_neg him] at htim
      have hre : (starRingEnd ℂ s).re = s.re := Complex.conj_re s
      have hs1 : s ≠ 1 := fun h => by rw [h] at htim; simp at htim; linarith
      have h := hzeta_pos (starRingEnd ℂ s) (by rwa [hre]) (by rwa [hre]) ht
      rw [riemannZeta_conj_of_pos_re (by linarith) hs1,
        Complex.norm_eq_abs, Complex.abs_conj, ← Complex.norm_eq_abs,
        hre, Complex.conj_im, ← _root_.abs_of_neg him] at h
      exact h

end ErdosDiscrepancy.Impl.BorweinChoiCoons.PrimeSums
