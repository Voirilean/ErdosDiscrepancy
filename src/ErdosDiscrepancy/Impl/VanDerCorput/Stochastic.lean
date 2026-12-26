import Mathlib
import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Impl.VanDerCorput.Harmonic
import ErdosDiscrepancy.Impl.VanDerCorput.Basic
import ErdosDiscrepancy.Impl.VanDerCorput.Extraction
import ErdosDiscrepancy.Impl.VanDerCorput.MeasureHelpers

/-!
# Proposition 1.10: stochastic van der Corput argument

From Theorem 1.9 (`LogAveragedElliottStatement`) we derive the measure-theoretic
van der Corput statement (`VanDerCorputPretentiousStatement`).
-/

namespace ErdosDiscrepancy.Impl.VanDerCorput

open scoped BigOperators
open MeasureTheory
open ErdosDiscrepancy.Specs.Statements

universe u

theorem van_der_corput_of_elliott (hE : LogAveragedElliottStatement) :
    VanDerCorputPretentiousStatement.{u} := by
  intro C ε hC hε
  set K : ℝ := 16 * C ^ 2 / ε with hKdef
  have hKpos : 0 < K := by rw [hKdef]; positivity
  obtain ⟨H, hHgt⟩ := exists_nat_gt (max (16 * K) 2)
  have hH16 : 16 * K < (H : ℝ) := lt_of_le_of_lt (le_max_left _ _) hHgt
  have hH2r : (2 : ℝ) < (H : ℝ) := lt_of_le_of_lt (le_max_right _ _) hHgt
  have hH2 : 2 ≤ H := by
    have : (2 : ℕ) < H := by exact_mod_cast hH2r
    omega
  have hHpos : (0 : ℝ) < (H : ℝ) := by
    have : (0 : ℕ) < H := by omega
    exact_mod_cast this
  have hH1 : 1 ≤ H := by omega
  let ε' : ℝ := 1 / (32 * (H : ℝ))
  have hε'pos : 0 < ε' := by positivity
  -- Uniform Elliott constant over all distinct pairs.
  have hExist : ∀ p : ℕ × ℕ, p.1 ≠ p.2 →
      ∃ A : ℝ, 1 < A ∧
        ∀ (x w : ℝ), A ≤ w → w ≤ x →
        ∀ (g₁ g₂ : ℕ → ℂ), IsMultiplicative g₁ → IsMultiplicative g₂ →
        (∀ n : ℕ, 1 ≤ n → ‖g₁ n‖ ≤ 1) → (∀ n : ℕ, 1 ≤ n → ‖g₂ n‖ ≤ 1) →
        (∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ A →
          ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ A * x →
            A ≤ pretentiousDist g₁ χ t x) →
        ‖∑ n ∈ Finset.Ioc ⌊x / w⌋₊ ⌊x⌋₊,
            evalPos g₁ ((1 : ℤ) * (n : ℤ) + (p.1 : ℤ)) *
            evalPos g₂ ((1 : ℤ) * (n : ℤ) + (p.2 : ℤ)) / (n : ℂ)‖ ≤
          ε' * Real.log w := by
    intro p hp
    have hlin : (1 : ℤ) * (p.2 : ℤ) - (1 : ℤ) * (p.1 : ℤ) ≠ 0 := by
      simp only [one_mul]
      intro hz
      apply hp
      omega
    exact hE 1 1 (by norm_num) (by norm_num) (p.1 : ℤ) (p.2 : ℤ) hlin ε' hε'pos
  let Aell : ℕ × ℕ → ℝ := fun p =>
    if h : p.1 ≠ p.2 then Classical.choose (hExist p h) else 1
  have hAell_spec : ∀ p : ℕ × ℕ, ∀ (hp : p.1 ≠ p.2),
      1 < Aell p ∧
        ∀ (x w : ℝ), Aell p ≤ w → w ≤ x →
        ∀ (g₁ g₂ : ℕ → ℂ), IsMultiplicative g₁ → IsMultiplicative g₂ →
        (∀ n : ℕ, 1 ≤ n → ‖g₁ n‖ ≤ 1) → (∀ n : ℕ, 1 ≤ n → ‖g₂ n‖ ≤ 1) →
        (∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ Aell p →
          ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ Aell p * x →
            Aell p ≤ pretentiousDist g₁ χ t x) →
        ‖∑ n ∈ Finset.Ioc ⌊x / w⌋₊ ⌊x⌋₊,
            evalPos g₁ ((1 : ℤ) * (n : ℤ) + (p.1 : ℤ)) *
            evalPos g₂ ((1 : ℤ) * (n : ℤ) + (p.2 : ℤ)) / (n : ℂ)‖ ≤
          ε' * Real.log w := by
    intro p hp
    simp only [Aell, dif_pos hp]
    exact Classical.choose_spec (hExist p hp)
  let P : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 H ×ˢ Finset.Icc 1 H).filter (fun p => p.1 ≠ p.2)
  have hPne : P.Nonempty := by
    refine ⟨(1, 2), ?_⟩
    simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    constructor
    · constructor <;> omega
    · norm_num
  set A : ℝ := max 1 (P.sup' hPne Aell) with hAdef
  have hA1 : 1 ≤ A := le_max_left _ _
  have hAell_le : ∀ p ∈ P, Aell p ≤ A := by
    intro p hp
    exact le_trans (Finset.le_sup' (f := Aell) hp) (le_max_right _ _)
  set X₀ : ℝ := max (max (Real.exp 4) (A ^ 2)) 1 with hX₀def
  have hX₀1 : 1 ≤ X₀ := le_max_right _ _
  refine ⟨A, X₀, hA1, hX₀1, ?_⟩
  intro Ω _ μ _ g hgmeas hgunit hcm hL2 X hX
  have hXexp : Real.exp 4 ≤ X :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hXA2 : A ^ 2 ≤ X :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hXpos : 0 < X := lt_of_lt_of_le (Real.exp_pos 4) hXexp
  have hX1 : (1 : ℝ) ≤ X := by
    have : (1 : ℝ) < Real.exp 4 := (Real.one_lt_exp_iff).mpr (by norm_num)
    linarith
  have hlog4 : (4 : ℝ) ≤ Real.log X := by
    have h := Real.log_le_log (Real.exp_pos 4) hXexp
    rwa [Real.log_exp] at h
  have hlogpos : (0 : ℝ) < Real.log X := by linarith
  have hAnonneg : 0 ≤ A := by linarith
  have hAsqrt : A ≤ Real.sqrt X := (Real.le_sqrt hAnonneg hXpos.le).mpr hXA2
  have hsqrt_le : Real.sqrt X ≤ X := by
    have hsq : (Real.sqrt X) ^ 2 = X := Real.sq_sqrt hXpos.le
    have hle1 : (1 : ℝ) ≤ Real.sqrt X := Real.one_le_sqrt.mpr hX1
    nlinarith [sq_nonneg (Real.sqrt X - 1)]
  let I : Finset ℕ := Finset.Ioc ⌊Real.sqrt X⌋₊ ⌊X⌋₊
  have hI : ∀ n ∈ I, 1 ≤ n := by
    intro n hn
    simp only [I, Finset.mem_Ioc] at hn
    have : (0 : ℕ) ≤ ⌊Real.sqrt X⌋₊ := Nat.zero_le _
    omega
  have hTge : (1 / 4 : ℝ) * Real.log X ≤ ∑ n ∈ I, (1 : ℝ) / (n : ℝ) :=
    harmonic_Ioc_sqrt_ge X hXexp
  have hTle : ∑ n ∈ I, (1 : ℝ) / (n : ℝ) ≤ 2 * Real.log X :=
    harmonic_Ioc_sqrt_le X hXexp
  -- Block sums and the averaged squared-block functional.
  let Δ : ℕ → Ω → ℂ := fun n ω => ∑ h ∈ Finset.Icc 1 H, g ω (n + h)
  let Sfun : Ω → ℝ := fun ω =>
    ∑ n ∈ I, (1 / (n : ℝ)) * ‖Δ n ω‖ ^ 2
  have hDmeas : ∀ n ∈ I, Measurable (fun ω => Δ n ω) := by
    intro n hn
    refine Finset.measurable_sum _ ?_
    intro h hh
    have hn1 : 1 ≤ n := hI n hn
    have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
    exact hgmeas (n + h) (by omega)
  have hSmeas : Measurable Sfun := by
    refine Finset.measurable_sum I ?_
    intro n hn
    have h1meas : Measurable (fun ω => ‖Δ n ω‖ ^ 2) :=
      (hDmeas n hn).norm.pow_const 2
    exact measurable_const.mul h1meas
  -- Uniform `L²` estimate for each block sum.
  have hDelta_int : ∀ n ∈ I, Integrable (fun ω => ‖Δ n ω‖ ^ 2) μ := by
    intro n hn
    exact integrable_norm_sq_shift_sum g hgmeas hgunit n H (hI n hn)
  have hDelta_bound : ∀ n ∈ I,
      ∫ ω, ‖Δ n ω‖ ^ 2 ∂μ ≤ 4 * C ^ 2 := by
    intro n hn
    have hn1 : 1 ≤ n := hI n hn
    let Aterm : Ω → ℂ := fun ω => ∑ j ∈ Finset.Icc 1 n, g ω j
    let Bterm : Ω → ℂ := fun ω => ∑ j ∈ Finset.Icc 1 (n + H), g ω j
    have hAint : Integrable (fun ω => ‖Aterm ω‖ ^ 2) μ :=
      integrable_norm_sq_partial_sum g hgmeas hgunit n hn1
    have hBint : Integrable (fun ω => ‖Bterm ω‖ ^ 2) μ :=
      integrable_norm_sq_partial_sum g hgmeas hgunit (n + H) (by omega)
    have hDint : Integrable (fun ω => ‖Δ n ω‖ ^ 2) μ := hDelta_int n hn
    have hGint : Integrable (fun ω => 2 * ‖Bterm ω‖ ^ 2 + 2 * ‖Aterm ω‖ ^ 2) μ :=
      (hBint.const_mul (2 : ℝ)).add (hAint.const_mul (2 : ℝ))
    have hΔeq : ∀ ω, Δ n ω = Bterm ω - Aterm ω := by
      intro ω
      have hshift : Δ n ω = ∑ j ∈ Finset.Ioc n (n + H), g ω j := by
        simp only [Δ]
        calc ∑ h ∈ Finset.Icc 1 H, g ω (n + h)
            = ∑ j ∈ Finset.Icc (n + 1) (n + H), g ω j :=
                (sum_Icc_shift n H (fun j => g ω j)).symm
          _ = ∑ j ∈ Finset.Ioc n (n + H), g ω j := by rw [Icc_succ_eq_Ioc]
      have hsplit := sum_Icc_eq_sum_Icc_add_Ioc n H (fun j => g ω j)
      calc Δ n ω = ∑ j ∈ Finset.Ioc n (n + H), g ω j := hshift
        _ = (∑ j ∈ Finset.Icc 1 (n + H), g ω j) -
              (∑ j ∈ Finset.Icc 1 n, g ω j) := by
            rw [hsplit]; ring
    have hmono : ∫ ω, ‖Δ n ω‖ ^ 2 ∂μ ≤
        ∫ ω, (2 * ‖Bterm ω‖ ^ 2 + 2 * ‖Aterm ω‖ ^ 2) ∂μ := by
      refine integral_mono hDint hGint ?_
      intro ω
      change ‖Δ n ω‖ ^ 2 ≤ 2 * ‖Bterm ω‖ ^ 2 + 2 * ‖Aterm ω‖ ^ 2
      rw [hΔeq ω]
      exact norm_sub_sq_le_two (Bterm ω) (Aterm ω)
    have h2B : ∫ ω, 2 * ‖Bterm ω‖ ^ 2 ∂μ = 2 * ∫ ω, ‖Bterm ω‖ ^ 2 ∂μ := by
      have := integral_smul (μ := μ) (𝕜 := ℝ) (G := ℝ) (2 : ℝ)
        (fun ω => ‖Bterm ω‖ ^ 2)
      simpa [smul_eq_mul] using this
    have h2A : ∫ ω, 2 * ‖Aterm ω‖ ^ 2 ∂μ = 2 * ∫ ω, ‖Aterm ω‖ ^ 2 ∂μ := by
      have := integral_smul (μ := μ) (𝕜 := ℝ) (G := ℝ) (2 : ℝ)
        (fun ω => ‖Aterm ω‖ ^ 2)
      simpa [smul_eq_mul] using this
    have hGval : ∫ ω, (2 * ‖Bterm ω‖ ^ 2 + 2 * ‖Aterm ω‖ ^ 2) ∂μ =
        2 * ∫ ω, ‖Bterm ω‖ ^ 2 ∂μ + 2 * ∫ ω, ‖Aterm ω‖ ^ 2 ∂μ := by
      rw [integral_add (hBint.const_mul (2 : ℝ)) (hAint.const_mul (2 : ℝ)), h2B, h2A]
    have hBle : ∫ ω, ‖Bterm ω‖ ^ 2 ∂μ ≤ C ^ 2 := by
      simpa only [Bterm] using hL2 (n + H) (by omega)
    have hAle : ∫ ω, ‖Aterm ω‖ ^ 2 ∂μ ≤ C ^ 2 := by
      simpa only [Aterm] using hL2 n hn1
    linarith
  -- Integral of `Sfun` and its upper bound.
  have hTermInt : ∀ n ∈ I, Integrable (fun ω => (1 / (n : ℝ)) * ‖Δ n ω‖ ^ 2) μ := by
    intro n hn
    simpa only [mul_comm] using (hDelta_int n hn).mul_const (1 / (n : ℝ))
  have hS_integral : ∫ ω, Sfun ω ∂μ =
      ∑ n ∈ I, (1 / (n : ℝ)) * ∫ ω, ‖Δ n ω‖ ^ 2 ∂μ := by
    calc ∫ ω, Sfun ω ∂μ
        = ∑ n ∈ I, ∫ ω, (1 / (n : ℝ)) * ‖Δ n ω‖ ^ 2 ∂μ := by
          simpa only [Sfun] using integral_finset_sum I (fun n hn => hTermInt n hn)
      _ = ∑ n ∈ I, (1 / (n : ℝ)) * ∫ ω, ‖Δ n ω‖ ^ 2 ∂μ := by
          refine Finset.sum_congr rfl ?_
          intro n hn
          have := integral_smul (μ := μ) (𝕜 := ℝ) (G := ℝ) (1 / (n : ℝ))
            (fun ω => ‖Δ n ω‖ ^ 2)
          simpa [smul_eq_mul] using this
  have hS_int_le : ∫ ω, Sfun ω ∂μ ≤ 8 * C ^ 2 * Real.log X := by
    rw [hS_integral]
    have hsum : ∑ n ∈ I, (1 / (n : ℝ)) * ∫ ω, ‖Δ n ω‖ ^ 2 ∂μ ≤
        ∑ n ∈ I, (1 / (n : ℝ)) * (4 * C ^ 2) := by
      refine Finset.sum_le_sum ?_
      intro n hn
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hI n hn
      exact mul_le_mul_of_nonneg_left (hDelta_bound n hn) (by positivity)
    have hconst : ∑ n ∈ I, (1 / (n : ℝ)) * (4 * C ^ 2) =
        (4 * C ^ 2) * ∑ n ∈ I, (1 : ℝ) / (n : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun n _ => by ring)
    calc ∑ n ∈ I, (1 / (n : ℝ)) * ∫ ω, ‖Δ n ω‖ ^ 2 ∂μ
        ≤ ∑ n ∈ I, (1 / (n : ℝ)) * (4 * C ^ 2) := hsum
      _ = (4 * C ^ 2) * ∑ n ∈ I, (1 : ℝ) / (n : ℝ) := hconst
      _ ≤ (4 * C ^ 2) * (2 * Real.log X) := by
          have h4 : (0 : ℝ) ≤ 4 * C ^ 2 := by positivity
          exact mul_le_mul_of_nonneg_left hTle h4
      _ = 8 * C ^ 2 * Real.log X := by ring
  -- Markov inequality.
  have hSnonneg : 0 ≤ᵐ[μ] Sfun := by
    refine Filter.Eventually.of_forall ?_
    intro ω
    simp only [Sfun]
    refine Finset.sum_nonneg ?_
    intro n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hI n hn
    positivity
  have hSint : Integrable Sfun μ :=
    integrable_finset_sum I (fun n hn => hTermInt n hn)
  have hKLpos : 0 < K * Real.log X := mul_pos hKpos hlogpos
  have hbad_bound :
      μ {ω : Ω | K * Real.log X ≤ Sfun ω} ≤ ENNReal.ofReal ε := by
    have hmark := mul_meas_ge_le_integral_of_nonneg (μ := μ) hSnonneg hSint
      (K * Real.log X)
    have hm_toReal : (μ {ω : Ω | K * Real.log X ≤ Sfun ω}).toReal ≤ ε / 2 := by
      have hle_div : (μ {ω : Ω | K * Real.log X ≤ Sfun ω}).toReal ≤
          (∫ ω, Sfun ω ∂μ) / (K * Real.log X) := by
        rw [le_div_iff₀ hKLpos]
        calc (μ {ω : Ω | K * Real.log X ≤ Sfun ω}).toReal * (K * Real.log X)
            = (K * Real.log X) * (μ {ω : Ω | K * Real.log X ≤ Sfun ω}).toReal := by ring
          _ ≤ ∫ ω, Sfun ω ∂μ := hmark
      have hfrac : (∫ ω, Sfun ω ∂μ) / (K * Real.log X) ≤
          (8 * C ^ 2 * Real.log X) / (K * Real.log X) :=
        div_le_div_of_nonneg_right hS_int_le hKLpos.le
      have heq : (8 * C ^ 2 * Real.log X) / (K * Real.log X) = ε / 2 := by
        rw [hKdef]
        field_simp [hε.ne', (ne_of_gt hlogpos)]
        ring
      linarith
    have hne := measure_ne_top μ {ω : Ω | K * Real.log X ≤ Sfun ω}
    rw [ENNReal.le_ofReal_iff_toReal_le hne hε.le]
    linarith
  -- The good event, intersected with a measurable set supporting complete multiplicativity.
  let Eraw : Set Ω := {ω | Sfun ω ≤ K * Real.log X}
  have hEraw_meas : MeasurableSet Eraw := by
    change MeasurableSet {ω : Ω | Sfun ω ≤ K * Real.log X}
    exact measurableSet_le hSmeas measurable_const
  have hEraw_compl : μ Erawᶜ ≤ ENNReal.ofReal ε := by
    refine le_trans (measure_mono ?_) hbad_bound
    intro ω hω
    simp only [Eraw, Set.mem_compl_iff, Set.mem_setOf_eq, not_le] at hω
    exact le_of_lt hω
  have hnull : μ {ω : Ω | ¬ IsCompletelyMultiplicative (g ω)} = 0 :=
    MeasureTheory.ae_iff.mp hcm
  obtain ⟨N, hsubN, hNmeas, hNzero⟩ := exists_measurable_superset_of_null hnull
  let E : Set Ω := Eraw \ N
  have hEmeas : MeasurableSet E := hEraw_meas.diff hNmeas
  have hE_compl : μ Eᶜ ≤ ENNReal.ofReal ε := by
    have hcomp : Eᶜ = Erawᶜ ∪ N := by
      ext ω
      simp only [E, Set.mem_compl_iff, Set.mem_diff, Set.mem_union]
      tauto
    calc μ Eᶜ = μ (Erawᶜ ∪ N) := by rw [hcomp]
      _ ≤ μ Erawᶜ + μ N := measure_union_le _ _
      _ ≤ ENNReal.ofReal ε + 0 := by
          exact add_le_add hEraw_compl (le_of_eq hNzero)
      _ = ENNReal.ofReal ε := by simp
  refine ⟨E, hEmeas, hE_compl, ?_⟩
  intro ω hωE
  have hωEraw : ω ∈ Eraw := by
    have h := hωE
    simp only [E, Set.mem_diff] at h
    exact h.1
  have hωNotN : ω ∉ N := by
    have h := hωE
    simp only [E, Set.mem_diff] at h
    exact h.2
  have hSω : Sfun ω ≤ K * Real.log X := by
    simpa only [Eraw, Set.mem_setOf_eq] using hωEraw
  have hcmω : IsCompletelyMultiplicative (g ω) := by
    by_contra hnot
    exact hωNotN (hsubN hnot)
  let z : ℕ → ℕ → ℂ := fun n h => g ω (n + h)
  have hz : ∀ n ∈ I, ∀ h ∈ Finset.Icc 1 H, ‖z n h‖ = 1 := by
    intro n hn h hh
    simp only [z]
    have hn1 : 1 ≤ n := hI n hn
    have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
    exact hgunit ω (n + h) (by omega)
  have hSω' : (∑ n ∈ I, (1 / (n : ℝ)) * ‖∑ h ∈ Finset.Icc 1 H, z n h‖ ^ 2) ≤
      K * Real.log X := by
    simpa only [Sfun, Δ, z] using hSω
  have hKL : 16 * K ≤ (H : ℝ) := le_of_lt hH16
  obtain ⟨h1, hh1, h2, hh2, hne, hcorr⟩ :=
    exists_pair_correlation_ge I hI H hH2 z hz (K := K) (L := Real.log X)
      hlogpos hTge hSω' hKL
  have hmemP : (h1, h2) ∈ P := by
    simp only [P, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hh1, hh2⟩, hne⟩
  set Ap : ℝ := Aell (h1, h2) with hApdef
  have hAp_gt : 1 < Ap := (hAell_spec (h1, h2) hne).1
  have hAp_le_A : Ap ≤ A := by
    rw [hApdef]
    exact hAell_le (h1, h2) hmemP
  have hAp_sqrt : Ap ≤ Real.sqrt X := le_trans hAp_le_A hAsqrt
  have hAp_spec := (hAell_spec (h1, h2) hne).2
  have hsum_eq :
      (∑ n ∈ Finset.Ioc ⌊X / Real.sqrt X⌋₊ ⌊X⌋₊,
          evalPos (g ω) ((1 : ℤ) * (n : ℤ) + (h1 : ℤ)) *
          evalPos (fun k => starRingEnd ℂ (g ω k)) ((1 : ℤ) * (n : ℤ) + (h2 : ℤ)) /
            (n : ℂ)) =
        ∑ n ∈ I, z n h1 * starRingEnd ℂ (z n h2) / (n : ℂ) := by
    rw [Real.div_sqrt]
    refine Finset.sum_congr rfl ?_
    intro n hn
    have hn1 : 1 ≤ n := hI n hn
    have harg1 : (1 : ℤ) * (n : ℤ) + (h1 : ℤ) = ((n + h1 : ℕ) : ℤ) := by
      push_cast; ring
    have harg2 : (1 : ℤ) * (n : ℤ) + (h2 : ℤ) = ((n + h2 : ℕ) : ℤ) := by
      push_cast; ring
    rw [harg1, harg2, evalPos_natCast (g ω) (by omega),
      evalPos_natCast (fun k => starRingEnd ℂ (g ω k)) (by omega)]
  have hnonpre_fail :
      ¬ (∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ Ap →
          ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ Ap * X →
            Ap ≤ pretentiousDist (g ω) χ t X) := by
    intro hnpre
    have hgω_mul : IsMultiplicative (g ω) :=
      IsCompletelyMultiplicative.isMultiplicative hcmω
    have hg2 : IsMultiplicative (fun k => starRingEnd ℂ (g ω k)) :=
      ErdosDiscrepancy.Impl.VanDerCorput.IsMultiplicative.conj hgω_mul
    have hg1b : ∀ n : ℕ, 1 ≤ n → ‖g ω n‖ ≤ 1 := by
      intro n hn
      rw [hgunit ω n hn]
    have hg2b : ∀ n : ℕ, 1 ≤ n → ‖starRingEnd ℂ (g ω n)‖ ≤ 1 := by
      intro n hn
      rw [RCLike.norm_conj, hgunit ω n hn]
    have hupper := hAp_spec X (Real.sqrt X) hAp_sqrt hsqrt_le
      (g ω) (fun k => starRingEnd ℂ (g ω k)) hgω_mul hg2 hg1b hg2b hnpre
    rw [hsum_eq] at hupper
    have hrhs : ε' * Real.log (Real.sqrt X) = Real.log X / (64 * (H : ℝ)) := by
      rw [Real.log_sqrt hXpos.le]
      simp only [ε']
      ring_nf
    rw [hrhs] at hupper
    have hHne : (H : ℝ) ≠ 0 := hHpos.ne'
    have hlt : Real.log X / (64 * (H : ℝ)) < Real.log X / (8 * (H : ℝ)) := by
      apply div_lt_div_of_pos_left hlogpos (by positivity)
      · linarith
    linarith
  push_neg at hnonpre_fail
  obtain ⟨q, hq, hqle, χ, t, htle, hlt⟩ := hnonpre_fail
  refine ⟨q, hq, χ, t, ?_, ?_, ?_⟩
  · linarith
  · have hmul : Ap * X ≤ A * X := mul_le_mul_of_nonneg_right hAp_le_A hXpos.le
    linarith
  · linarith

end ErdosDiscrepancy.Impl.VanDerCorput
