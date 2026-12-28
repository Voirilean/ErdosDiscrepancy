import Mathlib
import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Specs.LogAveragedElliott
import ErdosDiscrepancy.Specs.ShortSumsAssembly

/-!
# Dyadic assembly of Proposition 2.4 (`M02D11`)

Proves `ErdosDiscrepancy.Specs.ShortSumsAssembly.AssemblyFromBlocksStatement`:
given `SingleBlockStatement` and `MertensTransferStatement`, deduces `Prop24Statement`
by splitting `logSupport x ω` at `X_split = max (exp (exp (-A/10) * log x)) Y_min`,
bounding the early part trivially by the harmonic sum, and covering the remaining
range by at most `4 log ω` dyadic blocks `(2^k, 2^{k+1}]`.
-/

noncomputable section

open scoped BigOperators Classical
open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Specs.LogAveragedElliott
open ErdosDiscrepancy.Specs.ShortSumsAssembly
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MajorArc

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAssembly

/-- Elementary bound `K * log t ≤ t` for all `K ≥ 1` and `t ≥ 4 * K ^ 2`. -/
private lemma mul_log_le_self_of_ge {K t : ℝ} (hK : 1 ≤ K) (ht : 4 * K ^ 2 ≤ t) :
    K * Real.log t ≤ t := by
  have hKpos : 0 < K := by linarith
  have htpos : 0 < t := by nlinarith
  have hdivpos : 0 < t / (2 * K) := div_pos htpos (by linarith)
  have hlog1 : Real.log (t / (2 * K)) ≤ t / (2 * K) := by
    linarith [Real.log_le_sub_one_of_pos hdivpos]
  have hlog2 : Real.log (2 * K) ≤ 2 * K := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * K by linarith)]
  have hsplit : Real.log t = Real.log (t / (2 * K)) + Real.log (2 * K) := by
    rw [← Real.log_mul hdivpos.ne' (by linarith)]
    congr 1
    field_simp
  have h1 : K * Real.log t ≤ K * (t / (2 * K) + 2 * K) := by
    apply mul_le_mul_of_nonneg_left _ hKpos.le
    linarith
  have h2 : K * (t / (2 * K) + 2 * K) = t / 2 + 2 * K ^ 2 := by
    field_simp
    ring
  linarith

/-- Elementary harmonic sum bound `∑_{1 ≤ n ≤ N} 1/n ≤ 1 + log N` for `N ≥ 1`. -/
private lemma harmonic_sum_le_one_add_log :
    ∀ N : ℕ, 1 ≤ N → ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log (N : ℝ)
  | 0, h => by omega
  | 1, _ => by simp
  | N + 2, _ => by
    have ih := harmonic_sum_le_one_add_log (N + 1) (by omega)
    have hsplit : Finset.Icc 1 (N + 2) = insert (N + 2) (Finset.Icc 1 (N + 1)) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hN1_pos : (0 : ℝ) < (N + 1 : ℕ) := by positivity
    have hN2_pos : (0 : ℝ) < (N + 2 : ℕ) := by positivity
    have hratio_pos : 0 < ((N + 1 : ℕ) : ℝ) / ((N + 2 : ℕ) : ℝ) := div_pos hN1_pos hN2_pos
    have hlog_step : Real.log (((N + 1 : ℕ) : ℝ) / ((N + 2 : ℕ) : ℝ)) ≤
        ((N + 1 : ℕ) : ℝ) / ((N + 2 : ℕ) : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos hratio_pos
    rw [Real.log_div hN1_pos.ne' hN2_pos.ne'] at hlog_step
    have hdiff : ((N + 1 : ℕ) : ℝ) / ((N + 2 : ℕ) : ℝ) - 1 = -(1 / ((N + 2 : ℕ) : ℝ)) := by
      push_cast
      field_simp
      ring
    linarith

/-- Each term of the short exponential sum has norm at most `1 / n`. -/
private lemma short_sum_term_le_inv {g₁ : ℕ → ℂ} (hg₁ : ∀ n : ℕ, 1 ≤ n → ‖g₁ n‖ = 1)
    {H n : ℕ} (hH : 0 < H) (hn : 1 ≤ n) (α : ℝ) :
    (1 / ((H : ℝ) * (n : ℝ))) *
        ‖∑ j ∈ Finset.Icc 1 H, g₁ (n + j) * stdExp ((j : ℝ) * α)‖ ≤
      (1 : ℝ) / (n : ℝ) := by
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnorm :
      ‖∑ j ∈ Finset.Icc 1 H, g₁ (n + j) * stdExp ((j : ℝ) * α)‖ ≤ (H : ℝ) := by
    calc
      ‖∑ j ∈ Finset.Icc 1 H, g₁ (n + j) * stdExp ((j : ℝ) * α)‖
          ≤ ∑ j ∈ Finset.Icc 1 H, ‖g₁ (n + j) * stdExp ((j : ℝ) * α)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.Icc 1 H, (1 : ℝ) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        rw [norm_mul, hg₁ (n + j) (by omega)]
        have hexp : ‖stdExp ((j : ℝ) * α)‖ = 1 := by
          unfold stdExp
          exact Complex.norm_exp_ofReal_mul_I _
        rw [hexp, mul_one]
      _ = (H : ℝ) := by
        simp
  calc
    (1 / ((H : ℝ) * (n : ℝ))) *
        ‖∑ j ∈ Finset.Icc 1 H, g₁ (n + j) * stdExp ((j : ℝ) * α)‖
        ≤ (1 / ((H : ℝ) * (n : ℝ))) * (H : ℝ) :=
      mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = (1 : ℝ) / (n : ℝ) := by
      field_simp

/-- Bound for the early part `n ≤ ⌊X_split⌋₊` of `logSupport x ω`. -/
private lemma early_part_bound {δ A x ω Y_min : ℝ} {H : ℕ} {g₁ : ℕ → ℂ} (α : ℝ)
    (hδ_pos : 0 < δ) (hA_ge10 : 10 ≤ A) (hAω : A ≤ ω) (hωx : ω ≤ x)
    (hYmin_ge10 : 10 ≤ Y_min)
    (hA_exp4 : Real.exp (4 / δ) ≤ A)
    (hA_Ymin : Real.exp (2 * (1 + Real.log Y_min) / δ) ≤ A)
    (hA_80 : 80 / δ ≤ A)
    (hH_pos : 0 < H)
    (hg₁_norm : ∀ n : ℕ, 1 ≤ n → ‖g₁ n‖ = 1) :
    let X_split : ℝ := max (Real.exp (Real.exp (-(A / 10)) * Real.log x)) Y_min
    ∑ n ∈ (logSupport x ω).filter (fun n => n ≤ ⌊X_split⌋₊),
        (1 / ((H : ℝ) * (n : ℝ))) *
          ‖∑ j ∈ Finset.Icc 1 H, g₁ (n + j) * stdExp ((j : ℝ) * α)‖
      ≤ (δ / 2) * Real.log ω := by
  intro X_split
  set X_cut : ℝ := Real.exp (Real.exp (-(A / 10)) * Real.log x)
  have hω_ge10 : 10 ≤ ω := hA_ge10.trans hAω
  have hx_ge10 : 10 ≤ x := hω_ge10.trans hωx
  have hω_pos : 0 < ω := by linarith
  have hx_pos : 0 < x := by linarith
  have hlogA_le_logω : Real.log A ≤ Real.log ω := Real.log_le_log (by linarith) hAω
  have hlogω_pos : 0 < Real.log ω := Real.log_pos (by linarith)
  have hXsplit_pos : 0 < X_split := lt_of_lt_of_le (by linarith) (le_max_right X_cut Y_min)
  by_cases hempty : ⌊X_split⌋₊ ≤ ⌊x / ω⌋₊
  · have hfilt : (logSupport x ω).filter (fun n => n ≤ ⌊X_split⌋₊) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro n hn
      simp only [logSupport, Finset.mem_Ioc] at hn
      omega
    rw [hfilt, Finset.sum_empty]
    positivity
  · push_neg at hempty
    have hXfl_ge1 : 1 ≤ ⌊X_split⌋₊ := by omega
    have hsub : (logSupport x ω).filter (fun n => n ≤ ⌊X_split⌋₊) ⊆ Finset.Icc 1 ⌊X_split⌋₊ := by
      intro n hn
      rw [Finset.mem_filter] at hn
      simp only [logSupport, Finset.mem_Ioc] at hn
      rw [Finset.mem_Icc]
      exact ⟨by omega, hn.2⟩
    have hterm_le :
        ∑ n ∈ (logSupport x ω).filter (fun n => n ≤ ⌊X_split⌋₊),
            (1 / ((H : ℝ) * (n : ℝ))) *
              ‖∑ j ∈ Finset.Icc 1 H, g₁ (n + j) * stdExp ((j : ℝ) * α)‖ ≤
          1 + Real.log X_split := by
      calc
        ∑ n ∈ (logSupport x ω).filter (fun n => n ≤ ⌊X_split⌋₊),
            (1 / ((H : ℝ) * (n : ℝ))) *
              ‖∑ j ∈ Finset.Icc 1 H, g₁ (n + j) * stdExp ((j : ℝ) * α)‖
            ≤ ∑ n ∈ (logSupport x ω).filter (fun n => n ≤ ⌊X_split⌋₊), (1 : ℝ) / (n : ℝ) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (hsub hn)).1
          exact short_sum_term_le_inv hg₁_norm hH_pos hn1 α
        _ ≤ ∑ n ∈ Finset.Icc 1 ⌊X_split⌋₊, (1 : ℝ) / (n : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ ≤ 1 + Real.log (⌊X_split⌋₊ : ℝ) := harmonic_sum_le_one_add_log _ hXfl_ge1
        _ ≤ 1 + Real.log X_split := by
          have hfl_pos : (0 : ℝ) < (⌊X_split⌋₊ : ℝ) := Nat.cast_pos.mpr (by omega)
          have hfl_le : (⌊X_split⌋₊ : ℝ) ≤ X_split := Nat.floor_le hXsplit_pos.le
          linarith [Real.log_le_log hfl_pos hfl_le]
    by_cases hcut : X_cut ≤ Y_min
    · have hXsplit_eq : X_split = Y_min := max_eq_right hcut
      have hlog_eq : Real.log X_split = Real.log Y_min := by rw [hXsplit_eq]
      have hlogA_Ymin : 2 * (1 + Real.log Y_min) / δ ≤ Real.log A := by
        calc
          2 * (1 + Real.log Y_min) / δ = Real.log (Real.exp (2 * (1 + Real.log Y_min) / δ)) :=
            (Real.log_exp _).symm
          _ ≤ Real.log A := Real.log_le_log (Real.exp_pos _) hA_Ymin
      have hlogω_Ymin : 2 * (1 + Real.log Y_min) / δ ≤ Real.log ω :=
        hlogA_Ymin.trans hlogA_le_logω
      have hmul := mul_le_mul_of_nonneg_left hlogω_Ymin (show (0 : ℝ) ≤ δ / 2 by linarith)
      have hsimp : (δ / 2) * (2 * (1 + Real.log Y_min) / δ) = 1 + Real.log Y_min := by
        field_simp
        ring
      linarith
    · push_neg at hcut
      have hXsplit_eq : X_split = X_cut := max_eq_left hcut.le
      have hlog_eq : Real.log X_split = Real.log X_cut := by rw [hXsplit_eq]
      have hxω_lt_Xcut : x / ω < X_cut := by
        have h1 : x / ω < (⌊x / ω⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (x / ω)
        have h2 : (⌊x / ω⌋₊ : ℝ) + 1 ≤ (⌊X_split⌋₊ : ℝ) := by exact_mod_cast hempty
        have h3 : (⌊X_split⌋₊ : ℝ) ≤ X_split := Nat.floor_le hXsplit_pos.le
        linarith
      have hlog_xω : Real.log x - Real.log ω ≤ Real.exp (-(A / 10)) * Real.log x := by
        have h1 : Real.log (x / ω) ≤ Real.log X_cut :=
          Real.log_le_log (div_pos hx_pos hω_pos) hxω_lt_Xcut.le
        rw [Real.log_div hx_pos.ne' hω_pos.ne', Real.log_exp] at h1
        exact h1
      have hexp_half : Real.exp (-(A / 10)) ≤ 1 / 2 := by
        have h2le : (2 : ℝ) ≤ Real.exp (A / 10) := by
          linarith [Real.add_one_le_exp (A / 10)]
        rw [Real.exp_neg]
        have hpos : 0 < Real.exp (A / 10) := Real.exp_pos _
        rw [inv_le_iff_one_le_mul₀' hpos]
        linarith
      have hlogx_nonneg : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
      have hlogx_le : Real.log x ≤ 2 * Real.log ω := by
        have h1 : Real.exp (-(A / 10)) * Real.log x ≤ (1 / 2) * Real.log x :=
          mul_le_mul_of_nonneg_right hexp_half hlogx_nonneg
        linarith
      have hone_le : 1 ≤ (δ / 4) * Real.log ω := by
        have h1 : 4 / δ ≤ Real.log A := by
          calc
            4 / δ = Real.log (Real.exp (4 / δ)) := (Real.log_exp _).symm
            _ ≤ Real.log A := Real.log_le_log (Real.exp_pos _) hA_exp4
        have h2 : 4 / δ ≤ Real.log ω := h1.trans hlogA_le_logω
        have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ δ / 4 by linarith)
        have h4 : (δ / 4) * (4 / δ) = 1 := by field_simp
        linarith
      have hexp_delta : 2 * Real.exp (-(A / 10)) ≤ δ / 4 := by
        have h8 : 8 / δ ≤ A / 10 := by
          linarith [show (8 : ℝ) / δ = (80 / δ) / 10 by ring]
        have h1 : 8 / δ ≤ Real.exp (A / 10) := by
          linarith [Real.add_one_le_exp (A / 10)]
        rw [Real.exp_neg]
        have h2 : 2 * (Real.exp (A / 10))⁻¹ ≤ 2 / (8 / δ) := by
          rw [← div_eq_mul_inv]
          exact div_le_div_of_nonneg_left (by norm_num) (by positivity) h1
        have h3 : 2 / (8 / δ) = δ / 4 := by field_simp; ring
        linarith
      have hlogXcut_eq : Real.log X_cut = Real.exp (-(A / 10)) * Real.log x := Real.log_exp _
      have hXcut_le : Real.log X_cut ≤ (δ / 4) * Real.log ω := by
        rw [hlogXcut_eq]
        calc
          Real.exp (-(A / 10)) * Real.log x
              ≤ Real.exp (-(A / 10)) * (2 * Real.log ω) :=
            mul_le_mul_of_nonneg_left hlogx_le (Real.exp_pos _).le
          _ = (2 * Real.exp (-(A / 10))) * Real.log ω := by ring
          _ ≤ (δ / 4) * Real.log ω :=
            mul_le_mul_of_nonneg_right hexp_delta hlogω_pos.le
      linarith

/-- Dyadic covering cardinality bound: `k_max - k_min + 1 ≤ 4 * log ω`. -/
private lemma dyadic_block_count_le {x ω : ℝ} {L_nat U_nat : ℕ}
    (hω_ge10 : 10 ≤ ω) (hωx : ω ≤ x)
    (hL_ge : ⌊x / ω⌋₊ ≤ L_nat) (hU_eq : U_nat = ⌊x⌋₊) (hLU : L_nat < U_nat) :
    ((Finset.Icc (Nat.log 2 L_nat) (Nat.log 2 U_nat)).card : ℝ) ≤ 4 * Real.log ω := by
  set k_min : ℕ := Nat.log 2 L_nat
  set k_max : ℕ := Nat.log 2 U_nat
  have hk_le : k_min ≤ k_max := Nat.log_mono_right hLU.le
  have hω_pos : 0 < ω := by linarith
  have hx_pos : 0 < x := by linarith
  have hU_pos : U_nat ≠ 0 := by omega
  have hlogω_ge1 : 1 ≤ Real.log ω := by
    have hexp1 : Real.exp 1 ≤ 10 := by linarith [Real.exp_one_lt_d9]
    calc
      1 = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log ω := Real.log_le_log (Real.exp_pos 1) (hexp1.trans hω_ge10)
  have hlogω_pos : 0 < Real.log ω := by linarith
  have hcard_eq : (Finset.Icc k_min k_max).card = k_max - k_min + 1 := by
    rw [Nat.card_Icc]
    omega
  rw [hcard_eq]
  have hxω_lt_pow : x / ω < (2 : ℝ) ^ (k_min + 1) := by
    have h1 : x / ω < (⌊x / ω⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (x / ω)
    have h2 : ⌊x / ω⌋₊ + 1 ≤ L_nat + 1 := Nat.add_le_add_right hL_ge 1
    have h3 : L_nat + 1 ≤ 2 ^ (k_min + 1) := Nat.lt_pow_succ_log_self (by decide) L_nat
    have h4 : ((⌊x / ω⌋₊ + 1 : ℕ) : ℝ) ≤ ((2 ^ (k_min + 1) : ℕ) : ℝ) := by
      exact_mod_cast (h2.trans h3)
    push_cast at h4
    linarith
  have hpow_kmax_le : (2 : ℝ) ^ k_max ≤ x := by
    have h1 : 2 ^ k_max ≤ U_nat := Nat.pow_log_le_self 2 hU_pos
    have h2 : ((2 ^ k_max : ℕ) : ℝ) ≤ (U_nat : ℝ) := by exact_mod_cast h1
    have h3 : (U_nat : ℝ) ≤ x := by rw [hU_eq]; exact Nat.floor_le hx_pos.le
    push_cast at h2
    linarith
  have hpow_diff : (2 : ℝ) ^ (k_max - k_min) ≤ 2 * ω := by
    have hmul : (2 : ℝ) ^ (k_max - k_min) * (2 : ℝ) ^ (k_min + 1) =
        2 * (2 : ℝ) ^ k_max := by
      rw [← pow_add]
      have hexp : k_max - k_min + (k_min + 1) = k_max + 1 := by omega
      rw [hexp, pow_succ']
    have h1 : (2 : ℝ) ^ (k_max - k_min) * (x / ω) ≤ 2 * x := by
      have ha : (2 : ℝ) ^ (k_max - k_min) * (x / ω) ≤
          (2 : ℝ) ^ (k_max - k_min) * (2 : ℝ) ^ (k_min + 1) :=
        mul_le_mul_of_nonneg_left hxω_lt_pow.le (by positivity)
      linarith
    have h2 : (2 : ℝ) ^ (k_max - k_min) * x ≤ 2 * ω * x := by
      have := mul_le_mul_of_nonneg_right h1 hω_pos.le
      have h3 : (2 : ℝ) ^ (k_max - k_min) * (x / ω) * ω = (2 : ℝ) ^ (k_max - k_min) * x := by
        field_simp
      linarith
    nlinarith
  have hlog_diff : ((k_max - k_min : ℕ) : ℝ) * Real.log 2 ≤ Real.log 2 + Real.log ω := by
    have h1 : Real.log ((2 : ℝ) ^ (k_max - k_min)) ≤ Real.log (2 * ω) :=
      Real.log_le_log (by positivity) hpow_diff
    rw [Real.log_pow, Real.log_mul (by norm_num) hω_pos.ne'] at h1
    exact h1
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hdiff_le : ((k_max - k_min : ℕ) : ℝ) ≤ 1 + 2 * Real.log ω := by
    have h1 : ((k_max - k_min : ℕ) : ℝ) ≤ (Real.log 2 + Real.log ω) / Real.log 2 :=
      (le_div_iff₀ (by linarith)).mpr hlog_diff
    have h2 : (Real.log 2 + Real.log ω) / Real.log 2 = 1 + Real.log ω / Real.log 2 := by
      field_simp
    have h3 : Real.log ω / Real.log 2 ≤ Real.log ω / (1 / 2) :=
      div_le_div_of_nonneg_left hlogω_pos.le (by norm_num) hlog2_gt.le
    linarith
  push_cast
  linarith

/-- Dyadic assembly of Proposition 2.4 from `SingleBlockStatement` and `MertensTransferStatement`. -/
theorem assembly_from_blocks : AssemblyFromBlocksStatement := by
  intro hBlock hMertens
  obtain ⟨C_b, Y₀, hCb_pos, _hY0_ge1, hBlockBound⟩ := hBlock
  obtain ⟨C_m, _hCm_pos, hMertBound⟩ := hMertens
  intro a b h ε _ _ _ δ hδ_pos
  set K : ℝ := max 1250 (8 * C_b / δ)
  have hK_ge : 1250 ≤ K := le_max_left _ _
  have hK_ge1 : 1 ≤ K := by linarith
  have hK_delta : 8 * C_b / δ ≤ K := le_max_right _ _
  set H₀ : ℝ := Real.exp (4 * K ^ 2)
  have hH0_ge1 : 1 ≤ H₀ := Real.one_le_exp (by positivity)
  refine ⟨H₀, hH0_ge1, ?_⟩
  intro Hm hHm Hp hHp
  have hHp_ge_H0 : H₀ ≤ Hp := hHm.trans hHp
  have hlogHp_ge : 4 * K ^ 2 ≤ Real.log Hp := by
    calc
      4 * K ^ 2 = Real.log H₀ := (Real.log_exp _).symm
      _ ≤ Real.log Hp := Real.log_le_log (Real.exp_pos _) hHp_ge_H0
  have hlogHp_pos : 0 < Real.log Hp := by nlinarith
  set E_min : ℝ := max (max 1 (64 * (Real.log Hp) ^ 2)) ((Real.log Hp) ^ 625)
  have hEmin_ge1 : 1 ≤ E_min := (le_max_left 1 _).trans (le_max_left _ _)
  have hEmin_ge64 : 64 * (Real.log Hp) ^ 2 ≤ E_min := (le_max_right 1 _).trans (le_max_left _ _)
  have hEmin_ge625 : (Real.log Hp) ^ 625 ≤ E_min := le_max_right _ _
  set Y_min : ℝ := max (max Y₀ 10) (Real.exp E_min)
  have hYmin_ge10 : 10 ≤ Y_min := (le_max_right Y₀ 10).trans (le_max_left _ _)
  have hYmin_geY0 : Y₀ ≤ Y_min := (le_max_left Y₀ 10).trans (le_max_left _ _)
  have hYmin_ge_exp : Real.exp E_min ≤ Y_min := le_max_right _ _
  have hYmin_pos : 0 < Y_min := by linarith
  have hlogYmin_ge : E_min ≤ Real.log Y_min := by
    calc
      E_min = Real.log (Real.exp E_min) := (Real.log_exp _).symm
      _ ≤ Real.log Y_min := Real.log_le_log (Real.exp_pos _) hYmin_ge_exp
  have hlogYmin_ge1 : 1 ≤ Real.log Y_min := hEmin_ge1.trans hlogYmin_ge
  set A₁ : ℝ := max 10 (Real.exp (4 / δ))
  set A₂ : ℝ := max (Real.exp (2 * (1 + Real.log Y_min) / δ)) (80 / δ)
  set A₃ : ℝ := max ((Real.log Hp) ^ 5) ((5 / 4) * (3 * (Real.log Hp) ^ 5 + C_m))
  set A₀ : ℝ := max A₁ (max A₂ A₃)
  have hA0_ge10 : 10 ≤ A₀ := (le_max_left 10 _).trans (le_max_left A₁ _)
  have hA0_exp4 : Real.exp (4 / δ) ≤ A₀ := (le_max_right 10 _).trans (le_max_left A₁ _)
  have hA0_Ymin : Real.exp (2 * (1 + Real.log Y_min) / δ) ≤ A₀ :=
    (le_max_left _ _).trans ((le_max_left A₂ A₃).trans (le_max_right A₁ _))
  have hA0_80 : 80 / δ ≤ A₀ :=
    (le_max_right _ _).trans ((le_max_left A₂ A₃).trans (le_max_right A₁ _))
  have hA0_Hp5 : (Real.log Hp) ^ 5 ≤ A₀ :=
    (le_max_left _ _).trans ((le_max_right A₂ A₃).trans (le_max_right A₁ _))
  have hA0_mert : (5 / 4) * (3 * (Real.log Hp) ^ 5 + C_m) ≤ A₀ :=
    (le_max_right _ _).trans ((le_max_right A₂ A₃).trans (le_max_right A₁ _))
  refine ⟨A₀, by linarith, ?_⟩
  intro A hA x ω g₁ hAω hωx _hωxlog hg₁_cm hg₁_norm hnp H hHmH hHHp α
  have hA_ge10 : 10 ≤ A := hA0_ge10.trans hA
  have hA_ge2 : 2 ≤ A := by linarith
  have hω_ge10 : 10 ≤ ω := hA_ge10.trans hAω
  have hx_ge10 : 10 ≤ x := hω_ge10.trans hωx
  have hx_pos : 0 < x := by linarith
  have hx_ge2 : 2 ≤ x := by linarith
  have hlogω_pos : 0 < Real.log ω := Real.log_pos (by linarith)
  have hg₁_le1 : ∀ n : ℕ, 1 ≤ n → ‖g₁ n‖ ≤ 1 := fun n hn => le_of_eq (hg₁_norm n hn)
  -- Scale bounds on H and W = (log H)^5
  have hH_ge_H0 : H₀ ≤ (H : ℝ) := hHm.trans hHmH
  have hlogH_ge : 4 * K ^ 2 ≤ Real.log (H : ℝ) := by
    calc
      4 * K ^ 2 = Real.log H₀ := (Real.log_exp _).symm
      _ ≤ Real.log (H : ℝ) := Real.log_le_log (Real.exp_pos _) hH_ge_H0
  have hlogH_ge16 : 16 ≤ Real.log (H : ℝ) := by nlinarith only [hK_ge, hlogH_ge]
  have hlogH_pos : 0 < Real.log (H : ℝ) := by linarith
  have hH_ge10 : 10 ≤ (H : ℝ) := by
    have h1 : (10 : ℝ) ≤ Real.exp 16 := by linarith [Real.add_one_le_exp (16 : ℝ)]
    have h2 : Real.exp 16 ≤ H₀ := Real.exp_le_exp.mpr (by nlinarith only [hK_ge])
    linarith
  have hH_pos_nat : 0 < H := Nat.cast_pos.mp (by linarith : (0 : ℝ) < (H : ℝ))
  have hlogH_le_logHp : Real.log (H : ℝ) ≤ Real.log Hp :=
    Real.log_le_log (by linarith) hHHp
  set W : ℝ := (Real.log (H : ℝ)) ^ (5 : ℕ)
  have hW_ge10 : 10 ≤ W := by
    have h16 : (16 : ℝ) ^ (5 : ℕ) ≤ W :=
      pow_le_pow_left₀ (by norm_num) hlogH_ge16 5
    linarith [show (10 : ℝ) ≤ (16 : ℝ) ^ (5 : ℕ) by norm_num]
  have hW_pos : 0 < W := by linarith
  have hW_le_Hp5 : W ≤ (Real.log Hp) ^ (5 : ℕ) :=
    pow_le_pow_left₀ hlogH_pos.le hlogH_le_logHp 5
  have hW_le_A : W ≤ A := hW_le_Hp5.trans (hA0_Hp5.trans hA)
  have h3logW : 3 * Real.log W ≤ (4 / 5) * A - C_m := by
    have hlogW_le : Real.log W ≤ W := by linarith [Real.log_le_sub_one_of_pos hW_pos]
    have hA_mert : (5 / 4) * (3 * (Real.log Hp) ^ 5 + C_m) ≤ A := hA0_mert.trans hA
    linarith
  have hK_loglogH : K * Real.log (Real.log (H : ℝ)) ≤ Real.log (H : ℝ) :=
    mul_log_le_self_of_ge hK_ge1 hlogH_ge
  have hloglogH_nonneg : 0 ≤ Real.log (Real.log (H : ℝ)) :=
    Real.log_nonneg (by linarith)
  have hW_le_Hrpow : W ≤ Real.rpow (H : ℝ) (1 / 250 : ℝ) := by
    change W ≤ (H : ℝ) ^ (1 / 250 : ℝ)
    have h1250 : 1250 * Real.log (Real.log (H : ℝ)) ≤ Real.log (H : ℝ) := by
      have := mul_le_mul_of_nonneg_right hK_ge hloglogH_nonneg
      linarith
    have hlogW_eq : Real.log W = 5 * Real.log (Real.log (H : ℝ)) := by
      simp [W, Real.log_pow]
    rw [Real.rpow_def_of_pos (by linarith : (0 : ℝ) < (H : ℝ))]
    calc
      W = Real.exp (Real.log W) := (Real.exp_log hW_pos).symm
      _ ≤ Real.exp (Real.log (H : ℝ) * (1 / 250 : ℝ)) := by
        apply Real.exp_le_exp.mpr
        rw [hlogW_eq]
        linarith
  have hblock_coeff :
      4 * C_b * (Real.log (Real.log (H : ℝ)) / Real.log (H : ℝ)) ≤ δ / 2 := by
    have h1 : (8 * C_b / δ) * Real.log (Real.log (H : ℝ)) ≤ Real.log (H : ℝ) := by
      have := mul_le_mul_of_nonneg_right hK_delta hloglogH_nonneg
      linarith
    have h2 : (8 * C_b / δ) * (Real.log (Real.log (H : ℝ)) / Real.log (H : ℝ)) ≤ 1 := by
      rw [← mul_div_assoc]
      exact (div_le_one hlogH_pos).mpr h1
    have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ δ / 2 by linarith)
    have h4 : (δ / 2) * ((8 * C_b / δ) * (Real.log (Real.log (H : ℝ)) / Real.log (H : ℝ))) =
        4 * C_b * (Real.log (Real.log (H : ℝ)) / Real.log (H : ℝ)) := by
      field_simp
      ring
    linarith
  -- Split logSupport x ω at X_split = max X_cut Y_min
  let f : ℕ → ℝ := fun n =>
    (1 / ((H : ℝ) * (n : ℝ))) *
      ‖∑ j ∈ Finset.Icc 1 H, g₁ (n + j) * stdExp ((j : ℝ) * α)‖
  have hf_nonneg : ∀ n : ℕ, 0 ≤ f n := fun n => by dsimp [f]; positivity
  set X_cut : ℝ := Real.exp (Real.exp (-(A / 10)) * Real.log x)
  set X_split : ℝ := max X_cut Y_min
  have hXsplit_ge_Ymin : Y_min ≤ X_split := le_max_right _ _
  have hXsplit_ge_Xcut : X_cut ≤ X_split := le_max_left _ _
  have hXsplit_ge10 : 10 ≤ X_split := hYmin_ge10.trans hXsplit_ge_Ymin
  have hsum_split :
      ∑ n ∈ logSupport x ω, f n =
        (∑ n ∈ (logSupport x ω).filter (fun n => n ≤ ⌊X_split⌋₊), f n) +
        (∑ n ∈ (logSupport x ω).filter (fun n => ¬ n ≤ ⌊X_split⌋₊), f n) :=
    (Finset.sum_filter_add_sum_filter_not (logSupport x ω) (fun n => n ≤ ⌊X_split⌋₊) f).symm
  have hEarly :
      ∑ n ∈ (logSupport x ω).filter (fun n => n ≤ ⌊X_split⌋₊), f n ≤ (δ / 2) * Real.log ω :=
    early_part_bound α hδ_pos hA_ge10 hAω hωx hYmin_ge10
      (hA0_exp4.trans hA) (hA0_Ymin.trans hA) (hA0_80.trans hA) hH_pos_nat hg₁_norm
  have hDyadic :
      ∑ n ∈ (logSupport x ω).filter (fun n => ¬ n ≤ ⌊X_split⌋₊), f n ≤ (δ / 2) * Real.log ω := by
    set L_nat : ℕ := max ⌊x / ω⌋₊ ⌊X_split⌋₊
    set U_nat : ℕ := ⌊x⌋₊
    have hfilt_eq :
        (logSupport x ω).filter (fun n => ¬ n ≤ ⌊X_split⌋₊) = Finset.Ioc L_nat U_nat := by
      ext n
      simp only [Finset.mem_filter, logSupport, Finset.mem_Ioc, L_nat, U_nat, max_lt_iff]
      omega
    rw [hfilt_eq]
    by_cases hLU : U_nat ≤ L_nat
    · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]
      positivity
    · push_neg at hLU
      have hL_ge10 : 10 ≤ L_nat :=
        (Nat.le_floor (by linarith : (10 : ℝ) ≤ X_split)).trans (le_max_right _ _)
      have hU_pos : U_nat ≠ 0 := by omega
      set k_min : ℕ := Nat.log 2 L_nat
      set k_max : ℕ := Nat.log 2 U_nat
      have hcover :
          Finset.Ioc L_nat U_nat ⊆
            (Finset.Icc k_min k_max).biUnion (fun k => Finset.Ioc (2 ^ k) (2 ^ (k + 1))) := by
        intro n hn
        rw [Finset.mem_Ioc] at hn
        rw [Finset.mem_biUnion]
        refine ⟨Nat.log 2 (n - 1), ?_, ?_⟩
        · rw [Finset.mem_Icc]
          exact ⟨Nat.log_mono_right (by omega), Nat.log_mono_right (by omega)⟩
        · rw [Finset.mem_Ioc]
          have hn1_ne : n - 1 ≠ 0 := by omega
          have hlo : 2 ^ Nat.log 2 (n - 1) ≤ n - 1 := Nat.pow_log_le_self 2 hn1_ne
          have hhi : n - 1 < 2 ^ (Nat.log 2 (n - 1) + 1) :=
            Nat.lt_pow_succ_log_self (by decide) (n - 1)
          omega
      have hblock_k : ∀ k ∈ Finset.Icc k_min k_max,
          ∑ n ∈ Finset.Ioc (2 ^ k) (2 ^ (k + 1)), f n ≤
            C_b * (Real.log (Real.log (H : ℝ)) / Real.log (H : ℝ)) := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        set Y : ℝ := (2 : ℝ) ^ (k + 1)
        have hY_floor : ⌊Y⌋₊ = 2 ^ (k + 1) := by
          have : Y = ((2 ^ (k + 1) : ℕ) : ℝ) := by simp [Y]
          rw [this, Nat.floor_natCast]
        have hY_half_floor : ⌊Y / 2⌋₊ = 2 ^ k := by
          have : Y / 2 = ((2 ^ k : ℕ) : ℝ) := by simp [Y, pow_succ]
          rw [this, Nat.floor_natCast]
        have hL_lt_Ynat : L_nat < 2 ^ (k + 1) := by
          have h1 : L_nat < 2 ^ (k_min + 1) := Nat.lt_pow_succ_log_self (by decide) L_nat
          have h2 : 2 ^ (k_min + 1) ≤ 2 ^ (k + 1) :=
            Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have hXsplit_lt_Y : X_split < Y := by
          have h1 : X_split < (⌊X_split⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one X_split
          have h2 : (⌊X_split⌋₊ : ℝ) + 1 ≤ (L_nat : ℝ) + 1 := by
            have : ⌊X_split⌋₊ ≤ L_nat := le_max_right _ _
            exact_mod_cast Nat.add_le_add_right this 1
          have h3 : (L_nat : ℝ) + 1 ≤ Y := by
            have hcast : ((L_nat + 1 : ℕ) : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by
              exact_mod_cast hL_lt_Ynat
            simpa [Y] using hcast
          linarith
        have hY_ge_Ymin : Y_min ≤ Y := hXsplit_ge_Ymin.trans hXsplit_lt_Y.le
        have hY_ge_Y0 : Y₀ ≤ Y := hYmin_geY0.trans hY_ge_Ymin
        have hY_ge10 : 10 ≤ Y := hYmin_ge10.trans hY_ge_Ymin
        have hY_ge2 : 2 ≤ Y := by linarith
        have hY_le_2x : Y ≤ 2 * x := by
          have h1 : 2 ^ k ≤ 2 ^ k_max := Nat.pow_le_pow_right (by decide) hk.2
          have h2 : 2 ^ k_max ≤ U_nat := Nat.pow_log_le_self 2 hU_pos
          have h3 : ((2 ^ k : ℕ) : ℝ) ≤ (U_nat : ℝ) := by exact_mod_cast (h1.trans h2)
          have h4 : (U_nat : ℝ) ≤ x := Nat.floor_le hx_pos.le
          have hY_eq : Y = 2 * ((2 ^ k : ℕ) : ℝ) := by simp [Y, pow_succ]; ring
          linarith
        have hlogY_ge_logYmin : Real.log Y_min ≤ Real.log Y :=
          Real.log_le_log hYmin_pos hY_ge_Ymin
        have hlogY_ge1 : 1 ≤ Real.log Y := hlogYmin_ge1.trans hlogY_ge_logYmin
        have hlogY_ge_Emin : E_min ≤ Real.log Y := hlogYmin_ge.trans hlogY_ge_logYmin
        have h64 : 64 * (Real.log (H : ℝ)) ^ 2 ≤ Real.log Y := by
          have h1 : 64 * (Real.log (H : ℝ)) ^ 2 ≤ 64 * (Real.log Hp) ^ 2 := by
            have := pow_le_pow_left₀ hlogH_pos.le hlogH_le_logHp 2
            linarith
          linarith
        have hW_le_logYrpow : W ≤ Real.rpow (Real.log Y) (1 / 125 : ℝ) := by
          change W ≤ (Real.log Y) ^ (1 / 125 : ℝ)
          have hW125 : W ^ (125 : ℕ) ≤ Real.log Y := by
            have h1 : W ^ (125 : ℕ) = (Real.log (H : ℝ)) ^ (625 : ℕ) := by
              rw [show W = (Real.log (H : ℝ)) ^ (5 : ℕ) from rfl, ← pow_mul]
            rw [h1]
            have h2 : (Real.log (H : ℝ)) ^ (625 : ℕ) ≤ (Real.log Hp) ^ (625 : ℕ) :=
              pow_le_pow_left₀ hlogH_pos.le hlogH_le_logHp 625
            linarith
          calc
            W = (W ^ (125 : ℝ)) ^ (1 / 125 : ℝ) := by
              rw [← Real.rpow_mul hW_pos.le]
              norm_num
            _ = (W ^ (125 : ℕ)) ^ (1 / 125 : ℝ) := by
              rw [show (125 : ℝ) = ((125 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            _ ≤ (Real.log Y) ^ (1 / 125 : ℝ) :=
              Real.rpow_le_rpow (pow_nonneg hW_pos.le 125) hW125 (by norm_num)
        have hscales : MajorArcScales Y (H : ℝ) W :=
          ⟨hY_ge10, hH_ge10, hW_ge10, le_rfl, hW_le_Hrpow, hW_le_logYrpow⟩
        have hlogx_le_exp : Real.log x ≤ Real.exp (A / 10) * Real.log Y := by
          have hXcut_le_Y : X_cut ≤ Y := hXsplit_ge_Xcut.trans hXsplit_lt_Y.le
          have h1 : Real.exp (-(A / 10)) * Real.log x ≤ Real.log Y := by
            calc
              Real.exp (-(A / 10)) * Real.log x = Real.log X_cut := (Real.log_exp _).symm
              _ ≤ Real.log Y := Real.log_le_log (Real.exp_pos _) hXcut_le_Y
          have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (A / 10)).le
          have h3 : Real.exp (A / 10) * (Real.exp (-(A / 10)) * Real.log x) = Real.log x := by
            rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
          linarith
        have hMNP : MajorArcNonPretentious Y W g₁ :=
          hMertBound x Y A W g₁ hA_ge2 hx_ge2 hY_ge2 hY_le_2x hlogY_ge1 hlogx_le_exp
            hW_le_A hW_pos h3logW hg₁_le1 hnp
        have hres := hBlockBound Y H W g₁ hY_ge_Y0 hlogH_ge16 h64 hscales hg₁_cm hg₁_le1 hMNP α
        rw [hY_half_floor, hY_floor] at hres
        exact hres
      have hcard_le : ((Finset.Icc k_min k_max).card : ℝ) ≤ 4 * Real.log ω :=
        dyadic_block_count_le hω_ge10 hωx (le_max_left _ _) rfl hLU
      have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc k_min k_max) : Set ℕ)
          (fun k => Finset.Ioc (2 ^ k) (2 ^ (k + 1))) := by
        intro k₁ _ k₂ _ hne
        change Disjoint (Finset.Ioc (2 ^ k₁) (2 ^ (k₁ + 1))) (Finset.Ioc (2 ^ k₂) (2 ^ (k₂ + 1)))
        rw [Finset.disjoint_left]
        intro n hn₁ hn₂
        rw [Finset.mem_Ioc] at hn₁ hn₂
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : 2 ^ (k₁ + 1) ≤ 2 ^ k₂ := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        · have : 2 ^ (k₂ + 1) ≤ 2 ^ k₁ := Nat.pow_le_pow_right (by decide) (by omega)
          omega
      have hterm_pos : 0 ≤ C_b * (Real.log (Real.log (H : ℝ)) / Real.log (H : ℝ)) := by
        positivity
      calc
        ∑ n ∈ Finset.Ioc L_nat U_nat, f n
            ≤ ∑ n ∈ (Finset.Icc k_min k_max).biUnion
                (fun k => Finset.Ioc (2 ^ k) (2 ^ (k + 1))), f n :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover (fun n _ _ => hf_nonneg n)
        _ = ∑ k ∈ Finset.Icc k_min k_max,
              ∑ n ∈ Finset.Ioc (2 ^ k) (2 ^ (k + 1)), f n :=
          Finset.sum_biUnion hdisj
        _ ≤ ∑ _k ∈ Finset.Icc k_min k_max,
              C_b * (Real.log (Real.log (H : ℝ)) / Real.log (H : ℝ)) :=
          Finset.sum_le_sum hblock_k
        _ = ((Finset.Icc k_min k_max).card : ℝ) *
              (C_b * (Real.log (Real.log (H : ℝ)) / Real.log (H : ℝ))) := by
          simp
        _ ≤ (4 * Real.log ω) *
              (C_b * (Real.log (Real.log (H : ℝ)) / Real.log (H : ℝ))) :=
          mul_le_mul_of_nonneg_right hcard_le hterm_pos
        _ = (4 * C_b * (Real.log (Real.log (H : ℝ)) / Real.log (H : ℝ))) * Real.log ω := by
          ring
        _ ≤ (δ / 2) * Real.log ω :=
          mul_le_mul_of_nonneg_right hblock_coeff hlogω_pos.le
  linarith

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAssembly
