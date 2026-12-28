import Mathlib
import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Impl.BorweinChoiCoons.Basic
import ErdosDiscrepancy.Impl.BorweinChoiCoons.PrimeSums
import ErdosDiscrepancy.Impl.BorweinChoiCoons.TBound
import ErdosDiscrepancy.Impl.BorweinChoiCoons.GoodClasses
import ErdosDiscrepancy.Impl.BorweinChoiCoons.Equidistribution
import ErdosDiscrepancy.Impl.BorweinChoiCoons.Contra
import ErdosDiscrepancy.Impl.BorweinChoiCoons.Diagonal
import ErdosDiscrepancy.Impl.BorweinChoiCoons.Main.Aux

/-!
# Section 4 assembly: Borwein–Choi–Coons analysis (`M04H`)

Combines:
- `VanDerCorputPretentiousStatement` (the §3 Van der Corput / pretentiousness input),
- `t_bound_uniform` and `weighted_moment_uniform` (`M04C`),
- `jock` (`M04D`),
- `equidistribution_uniform` (`M04E`),
- `contra_bound` (`M04F`),
- `contra_false_uniform` (`M04G`) and `contra_q_one_direct` (`Main.Aux`)

to prove `measure_discrepancy_of_van_der_corput :
  VanDerCorputPretentiousStatement.{u} → MeasureTheoreticDiscrepancyStatement.{u}`.
-/

noncomputable section

open scoped BigOperators Classical
open MeasureTheory
open ErdosDiscrepancy.Specs.Statements

namespace ErdosDiscrepancy.Impl.BorweinChoiCoons

universe u

/-- Main theorem of §4 of Tao, *The Erdős discrepancy problem* (`arXiv:1509.05363`):
the Van der Corput pretentiousness statement implies the measure-theoretic discrepancy
statement (Theorem 1.3). -/
theorem measure_discrepancy_of_van_der_corput :
    VanDerCorputPretentiousStatement.{u} → MeasureTheoreticDiscrepancyStatement.{u} := by
  intro hVdC
  by_contra hnot
  unfold MeasureTheoreticDiscrepancyStatement at hnot
  push_neg at hnot
  obtain ⟨Ω, _, μ, _, g, hgmeas, hgunit, hgcm, C₀, hC₀⟩ := hnot
  -- Step 1: Normalize the L² bound constant `C ≥ 1` and failure probability `ε = 1 / 4`.
  set C : ℝ := max 1 (Real.sqrt (max 0 C₀))
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hL2 : ∀ n : ℕ, 1 ≤ n → ∫ ω, ‖∑ j ∈ Finset.Icc 1 n, g ω j‖ ^ 2 ∂μ ≤ C ^ 2 := by
    intro n hn
    have h1 : C₀ ≤ max 0 C₀ := le_max_right 0 C₀
    have h2 : max 0 C₀ = Real.sqrt (max 0 C₀) ^ 2 := (Real.sq_sqrt (le_max_left 0 C₀)).symm
    have h3 : Real.sqrt (max 0 C₀) ^ 2 ≤ C ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2
    exact (hC₀ n hn).trans (by linarith)
  set ε : ℝ := 1 / 4
  have hε : 0 < ε := by norm_num [ε]
  have hε2 : ε < 1 := by norm_num [ε]
  -- Step 2: Obtain uniform pretentiousness parameters `(A, X₀)` from `hVdC`.
  obtain ⟨A, X₀, hA, hX₀, hVdC_spec⟩ := hVdC C ε hC hε
  set Q : ℕ := ⌊A⌋₊
  have hQ_pos : 1 ≤ Q := (Nat.one_le_floor_iff A).mpr hA
  set r : ℕ := Q.factorial
  haveI : NeZero r := ⟨Nat.factorial_ne_zero Q⟩
  -- Step 3: Obtain `K₁ > 0` from uniform equidistribution at pretentiousness bound `2 * A`.
  set A_h : ℝ := 2 * A
  have hA_h : 1 ≤ A_h := by dsimp [A_h]; linarith only [hA]
  obtain ⟨K₁, hK₁, heq_unif⟩ := equidistribution_uniform A_h hA_h
  -- Step 4: Set `K` and `K'` and choose `H` uniformly over `1 ≤ q ≤ Q`.
  set K : ℝ := (32 * C ^ 2 + 96) / ε
  have hK : 0 ≤ K := by positivity
  set K' : ℝ := (8 * K + 24) / K₁ ^ 2
  have hK' : 0 ≤ K' := by positivity
  have hH₀_ex : ∀ q ∈ Finset.Icc 1 Q, ∃ H₀ : ℕ, 1 ≤ H₀ ∧
      ∀ g₀ : ℕ → ℂ, IsCompletelyMultiplicative g₀ → (∀ n : ℕ, 1 ≤ n → ‖g₀ n‖ = 1) →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ (t : ℝ) (H k : ℕ),
        H₀ ≤ H → 1 ≤ k →
        2 * (H : ℝ) * (q : ℝ) ≤ (2 ^ k : ℝ) →
        4 * (H : ℝ) ≤ ((q ^ k : ℕ) : ℝ) →
        (1 / ((q ^ k : ℕ) : ℝ)) *
            ∑ a ∈ (Finset.Icc 1 (q ^ k)).filter (fun a => GoodClass q k H a),
              (1 / (H : ℝ)) * ∑ H' ∈ Finset.Icc (H + 1) (2 * H),
                  ‖∑ m ∈ Finset.Icc 1 H', tildeChi g₀ χ t (a + m)‖ ^ 2
          ≤ K' →
        False := by
    intro q hq
    haveI : NeZero q := ⟨by have := (Finset.mem_Icc.mp hq).1; omega⟩
    exact contra_false_uniform q K' hK'
  choose H₀_fn hH₀_pos hH₀_spec using hH₀_ex
  set H_q1 : ℕ := ⌈(2 * K + 1) / K₁⌉₊ + 1
  set H : ℕ := max H_q1 ((Finset.Icc 1 Q).attach.sup fun q => H₀_fn q.1 q.2)
  have hH : 1 ≤ H := le_trans (by omega : 1 ≤ H_q1) (le_max_left _ _)
  have hH_q1 : 2 * K + 1 < (H : ℝ) * K₁ := by
    have h1 : (2 * K + 1) / K₁ < (H_q1 : ℝ) := by
      have hceil := Nat.le_ceil ((2 * K + 1) / K₁)
      push_cast [H_q1]
      linarith
    have h2 : (H_q1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast le_max_left H_q1 _
    have h3 : (2 * K + 1) / K₁ < (H : ℝ) := lt_of_lt_of_le h1 h2
    exact (div_lt_iff₀ hK₁).mp h3
  -- Step 5: Choose `k ≥ 1` so that `4 * H * Q ≤ 2 ^ k`.
  set k : ℕ := max 1 (4 * H * Q)
  have hk : 1 ≤ k := le_max_left _ _
  have h2k : 4 * (H : ℝ) * (Q : ℝ) ≤ (2 ^ k : ℝ) := by
    have hk_ge : 4 * H * Q ≤ k := le_max_right _ _
    have hpow : k ≤ 2 ^ k := Nat.le_of_lt Nat.lt_two_pow_self
    have hnat : 4 * H * Q ≤ 2 ^ k := hk_ge.trans hpow
    exact_mod_cast hnat
  -- Step 6: Choose `δ = min (1 / 2) (1 / H ^ 2)` and obtain `X₁` from `t_bound_uniform`.
  set δ : ℝ := min (1 / 2) (1 / ((H : ℝ) ^ 2))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ2 : δ ≤ 1 / 2 := min_le_left _ _
  have hδH : (H : ℝ) ^ 2 * δ ≤ 1 := by
    have hH2_pos : (0 : ℝ) < (H : ℝ) ^ 2 := by positivity
    calc (H : ℝ) ^ 2 * δ ≤ (H : ℝ) ^ 2 * (1 / ((H : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hH2_pos.le
      _ = 1 := by field_simp [hH2_pos.ne']
  obtain ⟨X₁, hX₁, ht_bound⟩ := t_bound_uniform r δ A hδ hδ2 hA
  -- Step 7: Obtain uniform `K₂_max`, `K₃_max` over `1 ≤ q ≤ Q` for our fixed `k`.
  have hK23_ex : ∀ q ∈ Finset.Icc 1 Q, ∃ K₂ K₃ : ℝ, 0 ≤ K₂ ∧ 0 ≤ K₃ ∧
      ∀ g₀ : ℕ → ℂ, IsCompletelyMultiplicative g₀ → (∀ n : ℕ, 1 ≤ n → ‖g₀ n‖ = 1) →
      ∀ (χ : DirichletCharacter ℂ q) (t X : ℝ), 3 ≤ X → pret1 (hFac g₀ χ t) X ≤ A_h →
        (∀ d : ℕ, d ∣ q ^ k → ∀ b : ℕ,
            ‖classSum (hFac g₀ χ t) X d b
                - Complex.ofReal ((1 : ℝ) / (d : ℝ)) * classSum (hFac g₀ χ t) X 1 1‖
              ≤ K₂ * Real.exp (K₃ * Real.sqrt (Real.log (Real.log X)))) ∧
        K₁ * Real.log X ≤ ‖classSum (hFac g₀ χ t) X 1 1‖ := by
    intro q hq
    haveI : NeZero q := ⟨by have := (Finset.mem_Icc.mp hq).1; omega⟩
    exact heq_unif q k hk
  choose K₂_fn K₃_fn hK₂_nonneg hK₃_nonneg hK23_spec using hK23_ex
  set K₂_max : ℝ := ∑ q ∈ (Finset.Icc 1 Q).attach, K₂_fn q.1 q.2
  set K₃_max : ℝ := ∑ q ∈ (Finset.Icc 1 Q).attach, K₃_fn q.1 q.2
  have hK₂_max : 0 ≤ K₂_max := Finset.sum_nonneg fun q _ => hK₂_nonneg q.1 q.2
  have hK₃_max : 0 ≤ K₃_max := Finset.sum_nonneg fun q _ => hK₃_nonneg q.1 q.2
  -- Step 8: Choose `X = exp (exp u)` large enough for all asymptotic inequalities.
  set B₁ : ℝ := max 3 (max X₀ X₁)
  set B₂ : ℝ := max X₀ ((H : ℝ) ^ 2 * (A + 1)) / δ
  set B₃ : ℝ := max ((H : ℝ) ^ 2)
    (max (16 * (H : ℝ) * ((Q ^ k : ℕ) : ℝ)) (16 * (H : ℝ) / K₁))
  set B₄ : ℝ := max ((4 * K₃_max) ^ 2) ((H : ℝ) ^ 2 * K₂_max ^ 2 * ((Q ^ k : ℕ) : ℝ) ^ 3)
  set u : ℝ := max 2 (max B₁ (max B₂ (max B₃ B₄)))
  have hu2 : 2 ≤ u := le_max_left _ _
  have hu_pos : 0 < u := by linarith
  set X : ℝ := Real.exp (Real.exp u)
  have hlogX : Real.log X = Real.exp u := Real.log_exp _
  have hloglogX : Real.log (Real.log X) = u := by rw [hlogX, Real.log_exp]
  have hu_le_logX : u ≤ Real.log X := by
    rw [hlogX]; linarith [Real.add_one_le_exp u]
  have hlogX_le_X : Real.log X ≤ X := by
    rw [hlogX]; linarith [Real.add_one_le_exp (Real.exp u)]
  have hu_le_X : u ≤ X := hu_le_logX.trans hlogX_le_X
  have hX3 : 3 ≤ X := le_trans (le_trans (le_max_left 3 _) (le_trans (le_max_left B₁ _)
    (le_max_right 2 _))) hu_le_X
  have hXX₀ : X₀ ≤ X := le_trans (le_trans (le_trans (le_max_left X₀ X₁) (le_max_right 3 _))
    (le_trans (le_max_left B₁ _) (le_max_right 2 _))) hu_le_X
  have hXX₁ : X₁ ≤ X := le_trans (le_trans (le_trans (le_max_right X₀ X₁) (le_max_right 3 _))
    (le_trans (le_max_left B₁ _) (le_max_right 2 _))) hu_le_X
  have hXδ_ge : u * δ ≤ X ^ δ := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), hlogX]
    have h1 : Real.exp u * δ ≤ Real.exp (Real.exp u * δ) := by
      linarith [Real.add_one_le_exp (Real.exp u * δ)]
    have h2 : u * δ ≤ Real.exp u * δ := by
      have : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
      exact mul_le_mul_of_nonneg_right this hδ.le
    exact h2.trans h1
  have hB₂_le : B₂ ≤ u :=
    le_trans (le_max_left B₂ _) (le_trans (le_max_right B₁ _) (le_max_right 2 _))
  have hXδ_X₀ : X₀ ≤ X ^ δ := by
    have h1 : X₀ / δ ≤ B₂ := div_le_div_of_nonneg_right (le_max_left _ _) hδ.le
    have h2 : X₀ ≤ u * δ := (div_le_iff₀ hδ).mp (h1.trans hB₂_le)
    exact h2.trans hXδ_ge
  have hHA : (H : ℝ) ^ 2 * (A + 1) ≤ X ^ δ := by
    have h1 : (H : ℝ) ^ 2 * (A + 1) / δ ≤ B₂ :=
      div_le_div_of_nonneg_right (le_max_right _ _) hδ.le
    have h2 : (H : ℝ) ^ 2 * (A + 1) ≤ u * δ := (div_le_iff₀ hδ).mp (h1.trans hB₂_le)
    exact h2.trans hXδ_ge
  have hB₃_le : B₃ ≤ u :=
    le_trans (le_max_left B₃ B₄) (le_trans (le_max_right B₂ _)
      (le_trans (le_max_right B₁ _) (le_max_right 2 _)))
  have hXH : (H : ℝ) ^ 2 ≤ Real.log X :=
    (le_max_left _ _).trans (hB₃_le.trans hu_le_logX)
  have hHq_max : 16 * (H : ℝ) * ((Q ^ k : ℕ) : ℝ) ≤ Real.log X :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (hB₃_le.trans hu_le_logX)
  have hX_H : 16 * (H : ℝ) ≤ K₁ * Real.log X := by
    have h1 : 16 * (H : ℝ) / K₁ ≤ Real.log X :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans (hB₃_le.trans hu_le_logX)
    exact ((div_le_iff₀ hK₁).mp h1).trans_eq (mul_comm _ _)
  have hB₄_le : B₄ ≤ u :=
    le_trans (le_max_right B₃ B₄) (le_trans (le_max_right B₂ _)
      (le_trans (le_max_right B₁ _) (le_max_right 2 _)))
  have hsize_max : (H : ℝ) ^ 2 *
      (K₂_max * Real.exp (K₃_max * Real.sqrt (Real.log (Real.log X)))) ^ 2 *
      ((Q ^ k : ℕ) : ℝ) ^ 3 ≤ Real.log X ^ 2 := by
    rw [hloglogX, hlogX]
    have h4K3 : (4 * K₃_max) ^ 2 ≤ u := (le_max_left _ _).trans hB₄_le
    have hsqrt : 4 * K₃_max ≤ Real.sqrt u := by
      have := Real.sqrt_le_sqrt h4K3
      rwa [Real.sqrt_sq (by positivity)] at this
    have hexp_le : (Real.exp (K₃_max * Real.sqrt u)) ^ 2 ≤ Real.exp u := by
      rw [sq, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hsq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu_pos.le
      have h2K3 : 2 * K₃_max ≤ Real.sqrt u := by linarith only [hsqrt, hK₃_max]
      calc K₃_max * Real.sqrt u + K₃_max * Real.sqrt u
          = (2 * K₃_max) * Real.sqrt u := by ring
        _ ≤ Real.sqrt u * Real.sqrt u :=
            mul_le_mul_of_nonneg_right h2K3 (Real.sqrt_nonneg u)
        _ = u := hsq
    have hconst_le : (H : ℝ) ^ 2 * K₂_max ^ 2 * ((Q ^ k : ℕ) : ℝ) ^ 3 ≤ Real.exp u :=
      ((le_max_right _ _).trans hB₄_le).trans (by linarith only [Real.add_one_le_exp u])
    calc (H : ℝ) ^ 2 * (K₂_max * Real.exp (K₃_max * Real.sqrt u)) ^ 2 * ((Q ^ k : ℕ) : ℝ) ^ 3
        = ((H : ℝ) ^ 2 * K₂_max ^ 2 * ((Q ^ k : ℕ) : ℝ) ^ 3) *
          (Real.exp (K₃_max * Real.sqrt u)) ^ 2 := by ring
      _ ≤ Real.exp u * Real.exp u :=
          mul_le_mul hconst_le hexp_le (by positivity) (Real.exp_pos u).le
      _ = Real.exp u ^ 2 := (sq _).symm
  -- Step 9: Intersect the 4 high-probability events and pick `ω`.
  obtain ⟨E₁, _, hE₁μ, hE₁⟩ := hVdC_spec Ω μ g hgmeas hgunit hgcm hL2 X hXX₀
  obtain ⟨E₂, _, hE₂μ, hE₂⟩ := hVdC_spec Ω μ g hgmeas hgunit hgcm hL2 (X ^ δ) hXδ_X₀
  obtain ⟨E₃, _, hE₃μ, hE₃⟩ := weighted_moment_uniform μ g hgmeas hgunit hgcm
    (A + 1) C X δ ε H (by linarith only [hA]) hC hX3 hδ hδ2 hε hε2 hH hδH hHA hXH hL2
  let E₀ : Set Ω := {ω | IsCompletelyMultiplicative (g ω)}
  have hE₀μ : μ E₀ᶜ = 0 := ae_iff.mp hgcm
  have hne : (E₀ ∩ E₁ ∩ E₂ ∩ E₃).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hcompl : (E₀ ∩ E₁ ∩ E₂ ∩ E₃)ᶜ = Set.univ := by rw [hemp, Set.compl_empty]
    have h1 : μ Set.univ = 1 := measure_univ
    have hle : μ Set.univ ≤ ENNReal.ofReal (3 / 4) := by
      rw [← hcompl]
      have hsub : (E₀ ∩ E₁ ∩ E₂ ∩ E₃)ᶜ ⊆ E₀ᶜ ∪ (E₁ᶜ ∪ (E₂ᶜ ∪ E₃ᶜ)) := by
        intro ω hω
        simp only [Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_union] at hω ⊢
        tauto
      calc μ (E₀ ∩ E₁ ∩ E₂ ∩ E₃)ᶜ
          ≤ μ (E₀ᶜ ∪ (E₁ᶜ ∪ (E₂ᶜ ∪ E₃ᶜ))) := measure_mono hsub
        _ ≤ μ E₀ᶜ + μ (E₁ᶜ ∪ (E₂ᶜ ∪ E₃ᶜ)) := measure_union_le _ _
        _ ≤ μ E₀ᶜ + (μ E₁ᶜ + μ (E₂ᶜ ∪ E₃ᶜ)) := add_le_add_left (measure_union_le _ _) _
        _ ≤ μ E₀ᶜ + (μ E₁ᶜ + (μ E₂ᶜ + μ E₃ᶜ)) :=
            add_le_add_left (add_le_add_left (measure_union_le _ _) _) _
        _ ≤ 0 + (ENNReal.ofReal ε + (ENNReal.ofReal ε + ENNReal.ofReal ε)) := by
            rw [hE₀μ]
            exact add_le_add_left (add_le_add hE₁μ (add_le_add hE₂μ hE₃μ)) 0
        _ = ENNReal.ofReal (3 / 4) := by
            rw [zero_add, ← ENNReal.ofReal_add hε.le hε.le,
              ← ENNReal.ofReal_add hε.le (by positivity)]
            norm_num [ε]
    rw [h1] at hle
    have hlt : ENNReal.ofReal (3 / 4) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr (by norm_num)
    exact (lt_of_le_of_lt hle hlt).ne rfl
  obtain ⟨ω, ⟨⟨⟨hcm_ω, hω₁⟩, hω₂⟩, hω₃⟩⟩ := hne
  -- Step 10: Extract `(q, χ, t)` at `X` and `(q', χ', t')` at `X ^ δ`, apply `t_bound_uniform`.
  obtain ⟨q, hq_nz, χ, t, hqA, htX, hpretX⟩ := hE₁ ω hω₁
  obtain ⟨q', hq'_nz, χ', t', hq'A, ht'X, hpret'X⟩ := hE₂ ω hω₂
  have hqQ : q ≤ Q := Nat.le_floor hqA
  have hq'Q : q' ≤ Q := Nat.le_floor hq'A
  have hqr : q ∣ r := Nat.dvd_factorial (Nat.pos_of_ne_zero (NeZero.ne q)) hqQ
  have hq'r : q' ∣ r := Nat.dvd_factorial (Nat.pos_of_ne_zero (NeZero.ne q')) hq'Q
  have ht_small : |t| ≤ (A + 1) * X ^ δ :=
    ht_bound (g ω) hcm_ω (hgunit ω) q q' χ χ' hqr hq'r X hXX₁ t t' ht'X htX hpret'X hpretX
  -- Step 11: Pass to the primitive character `χ₁` mod `q₁ = χ.conductor`.
  set q₁ : ℕ := χ.conductor
  have hq₁_dvd : q₁ ∣ q := χ.conductor_dvd_level
  have hq₁_ne : q₁ ≠ 0 := ne_zero_of_dvd_ne_zero (NeZero.ne q) hq₁_dvd
  haveI : NeZero q₁ := ⟨hq₁_ne⟩
  have hq₁_pos : 1 ≤ q₁ := Nat.pos_of_ne_zero hq₁_ne
  have hq₁_le : q₁ ≤ Q := (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) hq₁_dvd).trans hqQ
  have hq₁_mem : q₁ ∈ Finset.Icc 1 Q := Finset.mem_Icc.mpr ⟨hq₁_pos, hq₁_le⟩
  set χ₁ : DirichletCharacter ℂ q₁ := χ.primitiveCharacter
  have hχ₁_prim : χ₁.IsPrimitive := χ.primitiveCharacter_isPrimitive
  have hpret_h : pret1 (hFac (g ω) χ₁ t) X ≤ A_h := by
    have h1 := pret1_hFac_primitiveCharacter_le (hgunit ω) χ t X
    dsimp [A_h]
    linarith only [h1, hpretX]
  -- Step 12: Apply `weighted_moment_uniform` and `equidistribution_uniform` at `(q₁, χ₁, t)`.
  have hW_ω : (1 / (H : ℝ)) * ∑ H' ∈ Finset.Icc (H + 1) (2 * H),
      Wsum (fun n => tildeChi (g ω) χ₁ t n * hFac (g ω) χ₁ t n) X H' ≤ K * Real.log X :=
    hE₃ ω hω₃ q₁ χ₁ t ht_small
  obtain ⟨herr_q₁, hS_q₁⟩ := hK23_spec q₁ hq₁_mem (g ω) hcm_ω (hgunit ω) χ₁ t X hX3 hpret_h
  -- Step 13: Split on `q₁ = 1` vs `2 ≤ q₁`.
  by_cases hq₁_one : q₁ = 1
  · have htilde_one : ∀ n, 1 ≤ n → tildeChi (g ω) χ₁ t n = 1 := by
      intro n hn
      have h1 : ∀ (m : ℕ) (hm : m = 1) (ψ : DirichletCharacter ℂ m), tildeChi (g ω) ψ t n = 1 := by
        rintro _ rfl ψ
        exact tildeChi_mod_one ψ t hn
      exact h1 q₁ hq₁_one χ₁
    have hW_h : (1 / (H : ℝ)) * ∑ H' ∈ Finset.Icc (H + 1) (2 * H),
        Wsum (hFac (g ω) χ₁ t) X H' ≤ K * Real.log X := by
      refine le_trans (le_of_eq ?_) hW_ω
      congr 1
      refine Finset.sum_congr rfl fun H' _ => Wsum_congr (fun n hn => ?_) X H'
      rw [htilde_one n hn, one_mul]
    exact contra_q_one_direct (fun n hn => hFac_norm_one (hgunit ω) χ₁ t hn)
      hX3 hH hK₁ hS_q₁ hW_h hX_H hH_q1
  · have hq₁_ge2 : 2 ≤ q₁ := by omega
    have h2H_q₁ : 2 * (H : ℝ) * (q₁ : ℝ) ≤ (2 ^ k : ℝ) := by
      have hle : (q₁ : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hq₁_le
      have hH_nn : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
      have hq₁_nn : (0 : ℝ) ≤ (q₁ : ℝ) := Nat.cast_nonneg q₁
      have h1 : 2 * (H : ℝ) * (q₁ : ℝ) ≤ 4 * (H : ℝ) * (q₁ : ℝ) := by
        have hHq₁_nn : 0 ≤ (H : ℝ) * (q₁ : ℝ) := mul_nonneg hH_nn hq₁_nn
        linarith only [hHq₁_nn]
      have h2 : 4 * (H : ℝ) * (q₁ : ℝ) ≤ 4 * (H : ℝ) * (Q : ℝ) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
      exact h1.trans (h2.trans h2k)
    have h4H_q₁ : 4 * (H : ℝ) ≤ ((q₁ ^ k : ℕ) : ℝ) := by
      have h2_le_q₁ : (2 : ℝ) ^ k ≤ ((q₁ ^ k : ℕ) : ℝ) := by
        push_cast
        exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hq₁_ge2) k
      have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_pos
      have h4H_le : 4 * (H : ℝ) ≤ 4 * (H : ℝ) * (Q : ℝ) :=
        le_mul_of_one_le_right (by positivity) hQ1
      exact h4H_le.trans (h2k.trans h2_le_q₁)
    have hkH : (H : ℝ) ≤ ((q₁ ^ k : ℕ) : ℝ) := by
      have hH_nn : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
      linarith only [h4H_q₁, hH_nn]
    have hq₁k_le_Qk : ((q₁ ^ k : ℕ) : ℝ) ≤ ((Q ^ k : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_left hq₁_le k
    have hHq₁ : 16 * (H : ℝ) * ((q₁ ^ k : ℕ) : ℝ) ≤ Real.log X := by
      have : 16 * (H : ℝ) * ((q₁ ^ k : ℕ) : ℝ) ≤ 16 * (H : ℝ) * ((Q ^ k : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hq₁k_le_Qk (by positivity)
      exact this.trans hHq_max
    have hjock := jock hcm_ω (hgunit ω) χ₁ t hX3 hH hk hK hkH hHq₁ hW_ω
    set E : ℝ := K₂_max * Real.exp (K₃_max * Real.sqrt (Real.log (Real.log X)))
    have hE_nonneg : 0 ≤ E := by positivity
    have herr_E : ∀ d : ℕ, d ∣ q₁ ^ k → ∀ b : ℕ,
        ‖classSum (hFac (g ω) χ₁ t) X d b
            - Complex.ofReal ((1 : ℝ) / (d : ℝ)) * classSum (hFac (g ω) χ₁ t) X 1 1‖ ≤ E := by
      intro d hd b
      refine (herr_q₁ d hd b).trans ?_
      have hK2_le : K₂_fn q₁ hq₁_mem ≤ K₂_max :=
        Finset.single_le_sum (f := fun q : {x // x ∈ Finset.Icc 1 Q} => K₂_fn q.1 q.2)
          (fun q _ => hK₂_nonneg q.1 q.2) (Finset.mem_attach _ ⟨q₁, hq₁_mem⟩)
      have hK3_le : K₃_fn q₁ hq₁_mem ≤ K₃_max :=
        Finset.single_le_sum (f := fun q : {x // x ∈ Finset.Icc 1 Q} => K₃_fn q.1 q.2)
          (fun q _ => hK₃_nonneg q.1 q.2) (Finset.mem_attach _ ⟨q₁, hq₁_mem⟩)
      exact mul_le_mul hK2_le
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hK3_le (Real.sqrt_nonneg _)))
        (Real.exp_pos _).le hK₂_max
    have hsize_q₁ : (H : ℝ) ^ 2 * E ^ 2 * ((q₁ ^ k : ℕ) : ℝ) ^ 3 ≤ Real.log X ^ 2 := by
      have h3 : ((q₁ ^ k : ℕ) : ℝ) ^ 3 ≤ ((Q ^ k : ℕ) : ℝ) ^ 3 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hq₁k_le_Qk 3
      calc (H : ℝ) ^ 2 * E ^ 2 * ((q₁ ^ k : ℕ) : ℝ) ^ 3
          ≤ (H : ℝ) ^ 2 * E ^ 2 * ((Q ^ k : ℕ) : ℝ) ^ 3 :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ ≤ Real.log X ^ 2 := hsize_max
    have hcontra := contra_bound hcm_ω (hgunit ω) χ₁ t hX3 hH hk hA_h hK hK₁ hE_nonneg
      hpret_h hS_q₁ herr_E hsize_q₁ hjock
    have hH_ge : H₀_fn q₁ hq₁_mem ≤ H :=
      le_trans (Finset.le_sup (f := fun q : {x // x ∈ Finset.Icc 1 Q} => H₀_fn q.1 q.2)
        (Finset.mem_attach _ ⟨q₁, hq₁_mem⟩)) (le_max_right _ _)
    exact hH₀_spec q₁ hq₁_mem (g ω) hcm_ω (hgunit ω) χ₁ hχ₁_prim t H k hH_ge hk
      h2H_q₁ h4H_q₁ hcontra

end ErdosDiscrepancy.Impl.BorweinChoiCoons
