import Mathlib
import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare.Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare.Section83.AuxiliaryBounds
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare.Section83.SubsetBuchstab
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare.Section83.ShortPrimeSum
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare.Section83.PrimeHalaszWeighted
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare.Section83.Discretize

/-!
# MR §8.3: Exceptional-set `U` part of the `T₁` mean-square bound (`M02D7G2`)

Proves `high_freq_u_bound`, establishing `HighFreqUBoundStatement` following
Matomäki–Radziwiłł, *Multiplicative functions in short intervals* (`arXiv:1501.04585v4`),
Section 8.3 (pp. 26–29), with MRT Lemma A.5 (`high_freq_ramare_halasz`) replacing MR Lemma 3.
-/

noncomputable section

open scoped BigOperators Classical
open MeasureTheory Filter
open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.Defs
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare.Section83

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare

/-! ## Step 1: Halász bound for `mrRPoly` on a well-spaced set -/

/-- Applying `HalaszIntegersStatement` to `mrRPoly b P Q v H X (1 + it)` over a
1-separated set `S ⊆ [-T, T]` with `|S| √T ≤ X' = X exp(-v/H)`. -/
private lemma sum_norm_mrRPoly_sq_le
    (hHalInt : HalaszIntegersStatement) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (b : ℕ → ℂ) (P Q v H X T : ℝ) (S : Finset ℝ),
        1 ≤ T → 4 ≤ X * Real.exp (-(v / H)) →
        (∀ n, ‖b n‖ ≤ 1) →
        (∀ t ∈ S, |t| ≤ T) →
        (∀ t ∈ S, ∀ r ∈ S, t ≠ r → 1 ≤ |t - r|) →
        (S.card : ℝ) * Real.sqrt T ≤ X * Real.exp (-(v / H)) →
        ∑ t ∈ S, ‖mrRPoly b P Q v H X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 ≤
          C * Real.log (2 * T) := by
  obtain ⟨Ch, hCh_pos, hCh⟩ := hHalInt
  refine ⟨24 * Ch, by positivity, ?_⟩
  intro b P Q v H X T S hT1 hX'4 hb1 hS_bd hS_sep hS_card
  set X' : ℝ := X * Real.exp (-(v / H))
  have hX'_pos : 0 < X' := by linarith
  set N : ℕ := ⌊2 * X'⌋₊
  have hN_ge1 : 1 ≤ N := Nat.le_floor (by norm_num; linarith)
  let a : ℕ → ℂ := fun m =>
    if ⌊X'⌋₊ ≤ m then
      b m / ((m : ℂ) * ((countPrimesIn P Q m : ℂ) + 1))
    else 0
  have hR_eq : ∀ t : ℝ,
      mrRPoly b P Q v H X ((1 : ℂ) + (t : ℂ) * Complex.I) = mrDirPoly a N (-t) := by
    intro t
    unfold mrRPoly mrDirPoly
    have hsub : Finset.Icc ⌊X'⌋₊ N ⊆ Finset.Icc 1 N := by
      intro m hm
      rw [Finset.mem_Icc] at hm ⊢
      exact ⟨le_trans (Nat.le_floor (by norm_num; linarith)) hm.1, hm.2⟩
    have hIcc : Finset.Icc ⌊X * Real.exp (-(v / H))⌋₊ ⌊2 * X * Real.exp (-(v / H))⌋₊ =
        Finset.Icc ⌊X'⌋₊ N := by
      simp only [X', N, mul_assoc]
    rw [hIcc, ← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun m hm => ?_
      have hm_lo : ⌊X'⌋₊ ≤ m := (Finset.mem_Icc.mp hm).1
      have hm1 : 1 ≤ m := le_trans (Nat.le_floor (by norm_num; linarith)) hm_lo
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hm_ne : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      dsimp only [a]
      rw [if_pos hm_lo]
      have hcpow : (m : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I) =
          (m : ℂ) * Complex.exp ((t : ℂ) * (Real.log (m : ℝ) : ℂ) * Complex.I) := by
        rw [Complex.cpow_add _ _ hm_ne, Complex.cpow_one, Complex.cpow_def_of_ne_zero hm_ne]
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hm_pos.le]
        congr 1; ring
      have hexp_inv : (Complex.exp ((t : ℂ) * (Real.log (m : ℝ) : ℂ) * Complex.I))⁻¹ =
          Complex.exp (((-t : ℝ) : ℂ) * (Real.log (m : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_neg, Complex.ofReal_neg]
        congr 1; ring
      rw [hcpow, div_div, mul_assoc, mul_comm (Complex.exp _), ← mul_assoc, div_mul_eq_div_div,
        div_eq_mul_inv _ (Complex.exp _), hexp_inv]
    · intro m _ hm
      have hnot : ¬ ⌊X'⌋₊ ≤ m := by
        intro hle
        exact hm (Finset.mem_Icc.mpr ⟨hle, (Finset.mem_Icc.mp ‹_›).2⟩)
      dsimp only [a]
      rw [if_neg hnot, zero_mul]
  let Sneg : Finset ℝ := S.image Neg.neg
  have hSneg_card : Sneg.card = S.card :=
    Finset.card_image_of_injective S neg_injective
  have hSneg_bd : ∀ t ∈ Sneg, |t| ≤ T := by
    intro t ht
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ht
    simpa [abs_neg] using hS_bd r hr
  have hSneg_sep : ∀ t ∈ Sneg, ∀ r ∈ Sneg, t ≠ r → 1 ≤ |t - r| := by
    intro t ht r hr hne
    obtain ⟨t', ht', rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨r', hr', rfl⟩ := Finset.mem_image.mp hr
    have hne' : t' ≠ r' := fun h => hne (congrArg Neg.neg h)
    have h1 := hS_sep t' ht' r' hr' hne'
    simpa [sub_neg_eq_add, abs_sub_comm, show -t' + r' = r' - t' by ring] using h1
  have hsum_eq : (∑ t ∈ S, ‖mrRPoly b P Q v H X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) =
      ∑ t ∈ Sneg, ‖mrDirPoly a N t‖ ^ 2 := by
    rw [Finset.sum_image (fun x _ y _ h => neg_injective h)]
    exact Finset.sum_congr rfl fun t _ => by rw [hR_eq t]
  have hhal := hCh a N T Sneg hN_ge1 hT1 hSneg_bd hSneg_sep
  rw [hSneg_card] at hhal
  have hL2 : ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 ≤ 8 / X' := by
    have hX'_half : X' / 2 ≤ (⌊X'⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one X'; linarith
    have hterm : ∀ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 ≤ 4 / X' ^ 2 := by
      intro n _
      dsimp only [a]
      split_ifs with hle
      · have hn_ge : X' / 2 ≤ (n : ℝ) := hX'_half.trans (by exact_mod_cast hle)
        have hbn : ‖b n‖ ≤ 1 := hb1 n
        have hc1 : (1 : ℝ) ≤ ‖((countPrimesIn P Q n : ℂ) + 1)‖ := by
          have h1 : (countPrimesIn P Q n : ℂ) + 1 = ((countPrimesIn P Q n + 1 : ℕ) : ℂ) := by
            push_cast; rfl
          rw [h1, Complex.norm_natCast]
          exact_mod_cast Nat.le_add_left 1 (countPrimesIn P Q n)
        have hden : X' / 2 ≤ ‖(n : ℂ) * ((countPrimesIn P Q n : ℂ) + 1)‖ := by
          rw [norm_mul, Complex.norm_natCast]
          nlinarith
        have hnorm : ‖b n / ((n : ℂ) * ((countPrimesIn P Q n : ℂ) + 1))‖ ≤ 2 / X' := by
          rw [norm_div]
          calc ‖b n‖ / ‖(n : ℂ) * ((countPrimesIn P Q n : ℂ) + 1)‖
              ≤ 1 / (X' / 2) := div_le_div₀ zero_le_one hbn (by positivity) hden
            _ = 2 / X' := by field_simp
        have hsq : ‖b n / ((n : ℂ) * ((countPrimesIn P Q n : ℂ) + 1))‖ ^ 2 ≤ (2 / X') ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        calc _ ≤ (2 / X') ^ 2 := hsq
          _ = 4 / X' ^ 2 := by ring
      · simp; positivity
    calc ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2
        ≤ ∑ _n ∈ Finset.Icc 1 N, (4 / X' ^ 2) := Finset.sum_le_sum hterm
      _ = (N : ℝ) * (4 / X' ^ 2) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel_right, nsmul_eq_mul]
      _ ≤ (2 * X') * (4 / X' ^ 2) :=
          mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)
      _ = 8 / X' := by field_simp; ring
  have hN_le : (N : ℝ) ≤ 2 * X' := Nat.floor_le (by positivity)
  have hlog_nn : 0 ≤ Real.log (2 * T) := Real.log_nonneg (by linarith)
  rw [hsum_eq]
  calc ∑ t ∈ Sneg, ‖mrDirPoly a N t‖ ^ 2
      ≤ Ch * ((N : ℝ) + (S.card : ℝ) * Real.sqrt T) * Real.log (2 * T) *
          ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := hhal
    _ ≤ Ch * (3 * X') * Real.log (2 * T) * (8 / X') := by
        have h1 : Ch * ((N : ℝ) + (S.card : ℝ) * Real.sqrt T) * Real.log (2 * T) ≤
            Ch * (3 * X') * Real.log (2 * T) := by
          refine mul_le_mul_of_nonneg_right ?_ hlog_nn
          exact mul_le_mul_of_nonneg_left (by linarith) hCh_pos.le
        exact mul_le_mul h1 hL2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = 24 * Ch * Real.log (2 * T) := by field_simp [hX'_pos.ne']; ring

/-! ## Step 2: Cardinality bound for well-spaced subsets of `mrUSet` -/

set_option maxHeartbeats 1000000

/-- Any 1-separated subset `S ⊆ [-T, T] ∩ mrUSet f P Q η J` satisfies
`|S| ≤ X ^ (1 / 2 - η)` when `2 ≤ mrH (P 1) (Q 1) η 1` and `X ≥ X_min(η)`. -/
private lemma card_wellSpaced_mrUSet_le
    (hPrimeLV : PrimePolyLargeValueStatement) :
    ∀ η : ℝ, 0 < η → η < 1 / 6 →
      ∃ X_min : ℝ, 10 ≤ X_min ∧
        ∀ (X₀ X T : ℝ) (P Q : ℕ → ℝ) (J : ℕ) (f : ℕ → ℂ) (S : Finset ℝ),
          ValidIntervals η X₀ P Q J →
          Real.sqrt X ≤ X₀ → X₀ ≤ X → X_min ≤ X →
          1 ≤ T → T ≤ X / 2 →
          (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) →
          2 ≤ mrH (P 1) (Q 1) η 1 →
          (∀ t ∈ S, t ∈ Set.Icc (-T) T ∧ t ∈ mrUSet f P Q η J) →
          (∀ t ∈ S, ∀ r ∈ S, t ≠ r → 1 ≤ |t - r|) →
          (S.card : ℝ) ≤ X ^ ((1 : ℝ) / 2 - η) := by
  obtain ⟨Cplv, hCplv_pos, hPLV⟩ := hPrimeLV
  intro η hη0 hη_lt
  obtain ⟨X_logPJ, _, hlogPJ⟩ := validIntervals_log_P_J_ge η hη0 hη_lt
  obtain ⟨C2J, hC2J_pos, h2J⟩ := validIntervals_two_pow_J_le (1 / 4) (by norm_num)
  -- Choose `L₀` large enough so that `Cplv * (3 * C2J^2 * L^(1/2) * exp(3 * √L)) ≤ exp ((η / 3) * L)`
  have hlim : Tendsto (fun L : ℝ =>
      (Real.log (4 * Cplv * C2J ^ 2 + 1) + 4 * Real.sqrt L) / L) atTop (nhds 0) := by
    have h1 : Tendsto (fun L : ℝ => Real.log (4 * Cplv * C2J ^ 2 + 1) / L) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h2 : Tendsto (fun L : ℝ => 4 * Real.sqrt L / L) atTop (nhds 0) := by
      have hsq : Tendsto (fun L : ℝ => (4 : ℝ) / L ^ ((1 : ℝ) / 2)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num))
      refine hsq.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
      rw [← Real.sqrt_eq_rpow, div_eq_div_iff (Real.sqrt_pos.mpr hL).ne' hL.ne']
      have := Real.mul_self_sqrt hL.le
      nlinarith
    have hadd := h1.add h2
    rw [add_zero] at hadd
    refine hadd.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L _
    ring
  obtain ⟨L₁, hL₁⟩ := (eventually_atTop.mp (hlim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < η / 3))))
  set L₀ : ℝ := max (max L₁ 100) (max (Real.log (max 10 X_logPJ)) (Real.exp 10))
  refine ⟨Real.exp L₀, ?_, ?_⟩
  · have h100 : (100 : ℝ) ≤ L₀ := le_trans (le_max_right _ _) (le_max_left _ _)
    have : Real.log 10 ≤ L₀ := by
      have h1 : Real.log 10 ≤ 10 := by
        linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 10 by norm_num)]
      linarith
    calc (10 : ℝ) = Real.exp (Real.log 10) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp L₀ := Real.exp_le_exp.mpr this
  intro X₀ X T P Q J f S hV hX₀_lo hX₀_hi hX_ge hT1 hT_hi hf1 hH1_ge2 hS_mem hS_sep
  set L : ℝ := Real.log X
  have hL_ge_L₀ : L₀ ≤ L := by
    have := Real.log_le_log (Real.exp_pos L₀) hX_ge
    rwa [Real.log_exp] at this
  have hL_ge_100 : 100 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL_ge_L₀
  have hL_ge_L₁ : L₁ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL_ge_L₀
  have hL_pos : 0 < L := by linarith
  have hX_ge10 : 10 ≤ X := by
    have h1 : Real.log (max 10 X_logPJ) ≤ L₀ := le_trans (le_max_left _ _) (le_max_right _ _)
    have h2 : max 10 X_logPJ ≤ X := by
      have := Real.exp_le_exp.mpr (h1.trans hL_ge_L₀)
      rwa [Real.exp_log (by positivity), Real.exp_log (lt_of_lt_of_le (Real.exp_pos L₀) hX_ge)] at this
    exact le_trans (le_max_left _ _) h2
  have hX_ge_logPJ : X_logPJ ≤ X := by
    have h1 : Real.log (max 10 X_logPJ) ≤ L₀ := le_trans (le_max_left _ _) (le_max_right _ _)
    have h2 : max 10 X_logPJ ≤ X := by
      have := Real.exp_le_exp.mpr (h1.trans hL_ge_L₀)
      rwa [Real.exp_log (by positivity), Real.exp_log (lt_of_lt_of_le (Real.exp_pos L₀) hX_ge)] at this
    exact le_trans (le_max_right _ _) h2
  have hXpos : 0 < X := by linarith
  have hX₀_pos : 0 < X₀ := lt_of_lt_of_le (Real.sqrt_pos.mpr hXpos) hX₀_lo
  have hlogL_ge10 : 10 ≤ Real.log L := by
    have h1 : Real.exp 10 ≤ L₀ := le_trans (le_max_right _ _) (le_max_right _ _)
    have := Real.log_le_log (Real.exp_pos 10) (h1.trans hL_ge_L₀)
    rwa [Real.log_exp] at this
  -- Parameters at level J
  set H_J : ℝ := mrH (P 1) (Q 1) η J
  set α_J : ℝ := mrAlpha η J
  have hJ1 : 1 ≤ J := hV.J_one_le
  have hH_J_ge2 : 2 ≤ H_J := by
    have hH_eq : H_J = (J : ℝ) ^ 2 * mrH (P 1) (Q 1) η 1 := by
      unfold H_J mrH; simp; ring
    have hJsq : (1 : ℝ) ≤ (J : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ1
      nlinarith
    rw [hH_eq]
    nlinarith
  have hα_pos : 0 < α_J := by
    unfold α_J mrAlpha
    have hJ_ge1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ1
    have hdiv : (1 : ℝ) / (2 * (J : ℝ)) ≤ 1 / 2 := by
      rw [one_div_le_one_div (by positivity) (by norm_num)]; linarith
    nlinarith
  have hα_le : α_J ≤ 1 / 4 - η := by
    unfold α_J mrAlpha
    have hdiv : 0 < (1 : ℝ) / (2 * (J : ℝ)) := by positivity
    nlinarith
  have hPJ_gt10 : 10 < P J := by
    have hmono : ∀ j : ℕ, 1 ≤ j → P 1 ≤ P j := by
      intro j hj
      induction j with
      | zero => omega
      | succ k ih =>
        by_cases hk : k = 0
        · subst hk; exact le_rfl
        · have hk1 : 1 ≤ k := by omega
          linarith [ih hk1, hV.P_lt_Q k hk1, hV.Q_lt_next_P k hk1]
    exact lt_of_lt_of_le hV.P_one_gt (hmono J hJ1)
  have hPJ_lt_QJ : P J < Q J := hV.P_lt_Q J hJ1
  have hQJ_le : Q J ≤ Real.exp (Real.sqrt L) := by
    calc Q J ≤ Real.exp (Real.sqrt (Real.log X₀)) := hV.Q_J_le
      _ ≤ Real.exp (Real.sqrt L) :=
        Real.exp_le_exp.mpr (Real.sqrt_le_sqrt (Real.log_le_log hX₀_pos hX₀_hi))
  have hlogQJ_le : Real.log (Q J) ≤ Real.sqrt L := by
    have := Real.log_le_log (by linarith) hQJ_le
    rwa [Real.log_exp] at this
  have hlogPJ_ge : (4 / η) * Real.log L ≤ Real.log (P J) :=
    hlogPJ X₀ X P Q J hV hX₀_lo hX₀_hi hX_ge_logPJ
  -- Pigeonhole over `w ∈ mrI H_J (P J) (Q J)`
  set I_J : Finset ℕ := mrI H_J (P J) (Q J)
  set T_eff : ℝ := max T 3
  have hTeff_ge3 : 3 ≤ T_eff := le_max_right _ _
  have hTeff_leX : T_eff ≤ X := max_le (by linarith) (by linarith)
  have hlogTeff_leL : Real.log T_eff ≤ L := Real.log_le_log (by linarith) hTeff_leX
  have hlogTeff_pos : 0 < Real.log T_eff := Real.log_pos (by linarith)
  -- Bound each fiber `S_w` via `PrimePolyLargeValueStatement`
  have hfiber : ∀ w ∈ I_J,
      (((S.filter fun (t : ℝ) =>
          Real.exp (-(α_J * (w : ℝ) / H_J)) <
            ‖mrQPoly f (P J) (Q J) (w : ℝ) H_J ((1 : ℂ) + (t : ℂ) * Complex.I)‖).card : ℝ)) ≤
        Cplv * X ^ ((1 : ℝ) / 2 - 2 * η) * Real.exp (Real.sqrt L / 2) * X ^ (2 * η / 3) := by
    intro w hw
    set Sw : Finset ℝ := S.filter fun (t : ℝ) =>
      Real.exp (-(α_J * (w : ℝ) / H_J)) <
        ‖mrQPoly f (P J) (Q J) (w : ℝ) H_J ((1 : ℂ) + (t : ℂ) * Complex.I)‖
    set Yw : ℝ := Real.exp ((w : ℝ) / H_J)
    set Vw : ℝ := Real.exp (α_J * (w : ℝ) / H_J)
    have hw_lo : ⌊H_J * Real.log (P J)⌋₊ ≤ w := (Finset.mem_Icc.mp hw).1
    have hw_hi : w ≤ ⌊H_J * Real.log (Q J)⌋₊ := (Finset.mem_Icc.mp hw).2
    have hlogYw_ge : Real.log (P J) - 1 ≤ (w : ℝ) / H_J := by
      have h1 : H_J * Real.log (P J) - 1 < (⌊H_J * Real.log (P J)⌋₊ : ℝ) := by
        have := Nat.lt_floor_add_one (H_J * Real.log (P J)); linarith
      have h2 : (⌊H_J * Real.log (P J)⌋₊ : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw_lo
      have h3 : Real.log (P J) - 1 / H_J ≤ (w : ℝ) / H_J := by
        calc Real.log (P J) - 1 / H_J = (H_J * Real.log (P J) - 1) / H_J := by
              field_simp [show H_J ≠ 0 by linarith]; ring
          _ ≤ (w : ℝ) / H_J := div_le_div_of_nonneg_right (by linarith) (by linarith)
      have h4 : 1 / H_J ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith
    have hlogYw_le : (w : ℝ) / H_J ≤ Real.log (Q J) := by
      have h1 : (w : ℝ) ≤ H_J * Real.log (Q J) :=
        (by exact_mod_cast hw_hi : (w : ℝ) ≤ (⌊H_J * Real.log (Q J)⌋₊ : ℝ)).trans
          (Nat.floor_le (mul_nonneg (by linarith) (Real.log_nonneg (by linarith))))
      exact (div_le_iff₀ (by linarith)).mpr (by linarith)
    have hlogYw_eq : Real.log Yw = (w : ℝ) / H_J := Real.log_exp _
    have hlogYw_ge3 : (3 / η) * Real.log L ≤ Real.log Yw := by
      rw [hlogYw_eq]
      have h1 : (1 / η) * Real.log L ≥ 1 := by
        have : 6 ≤ 1 / η := by rw [le_div_iff₀ hη0]; linarith
        nlinarith
      have hdiv : (4 / η) * Real.log L - (3 / η) * Real.log L = (1 / η) * Real.log L := by ring
      linarith
    have hlogYw_pos : 0 < Real.log Yw := lt_of_lt_of_le (by positivity) hlogYw_ge3
    have hYw_ge2 : 2 ≤ Yw := by
      have hlog2_lt : Real.log 2 < Real.log Yw := by
        have h1 : Real.log 2 ≤ 1 := by
          linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
        have h2 : (3 / η) * Real.log L ≥ 18 := by
          have : 18 ≤ 3 / η := by rw [le_div_iff₀ hη0]; linarith
          nlinarith
        linarith
      exact (Real.log_lt_log_iff (by norm_num) (Real.exp_pos _)).mp hlog2_lt |>.le
    have hVw_ge1 : 1 ≤ Vw := Real.one_le_exp (by positivity)
    let cw : ℕ → ℂ := fun p =>
      if P J ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q J ∧ (p : ℝ) < Real.exp (((w : ℝ) + 1) / H_J)
      then f p else 0
    have hcw1 : ∀ p : ℕ, p.Prime → ‖cw p‖ ≤ 1 := by
      intro p hp
      dsimp only [cw]
      split_ifs
      · exact hf1 p hp.one_le
      · simp
    have hSw_lv : ∀ t ∈ Sw, Vw⁻¹ ≤ ‖mrPrimeDyadicPoly cw Yw t‖ := by
      intro t ht
      have hlt := (Finset.mem_filter.mp ht).2
      rw [← mrQPoly_eq_mrPrimeDyadicPoly f (P J) (Q J) (w : ℝ) H_J t hH_J_ge2]
      rw [show Vw⁻¹ = Real.exp (-(α_J * (w : ℝ) / H_J)) by rw [← Real.exp_neg]]
      exact hlt.le
    have hSw_bd : ∀ t ∈ Sw, |t| ≤ T_eff := by
      intro t ht
      have hmem := (hS_mem t (Finset.mem_filter.mp ht).1).1
      rw [abs_le]
      exact ⟨by linarith [hmem.1, le_max_left T 3], by linarith [hmem.2, le_max_left T 3]⟩
    have hSw_sep : ∀ t ∈ Sw, ∀ r ∈ Sw, t ≠ r → 1 ≤ |t - r| :=
      fun t ht r hr hne => hS_sep t (Finset.mem_filter.mp ht).1 r (Finset.mem_filter.mp hr).1 hne
    have hplv := hPLV cw Yw T_eff Vw Sw hYw_ge2 hTeff_ge3 hVw_ge1 hcw1 hSw_bd hSw_sep hSw_lv
    -- Bound the three factors in `hplv`
    have hfac1 : T_eff ^ ((2 * Real.log Vw) / Real.log Yw) ≤ X ^ ((1 : ℝ) / 2 - 2 * η) := by
      have hexp : (2 * Real.log Vw) / Real.log Yw = 2 * α_J := by
        rw [Real.log_exp, hlogYw_eq]
        have hw_ne : (w : ℝ) / H_J ≠ 0 := by linarith [hlogYw_eq, hlogYw_pos]
        rw [show 2 * (α_J * (w : ℝ) / H_J) = (2 * α_J) * ((w : ℝ) / H_J) by ring]
        exact mul_div_cancel_right₀ (2 * α_J) hw_ne
      rw [hexp]
      calc T_eff ^ (2 * α_J) ≤ X ^ (2 * α_J) :=
            Real.rpow_le_rpow (by linarith) hTeff_leX (by positivity)
        _ ≤ X ^ ((1 : ℝ) / 2 - 2 * η) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hfac2 : Vw ^ 2 ≤ Real.exp (Real.sqrt L / 2) := by
      rw [sq, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h1 : α_J * (w : ℝ) / H_J + α_J * (w : ℝ) / H_J = (2 * α_J) * ((w : ℝ) / H_J) := by ring
      rw [h1]
      have h2a : 2 * α_J ≤ 1 / 2 := by linarith
      have h2 : (2 * α_J) * ((w : ℝ) / H_J) ≤ (1 / 2) * Real.sqrt L :=
        mul_le_mul h2a (hlogYw_le.trans hlogQJ_le) (by positivity) (by norm_num)
      linarith
    have hfac3 : Real.exp ((2 * Real.log T_eff / Real.log Yw) * Real.log (Real.log T_eff)) ≤
        X ^ (2 * η / 3) := by
      rw [Real.rpow_def_of_pos hXpos, mul_comm L]
      refine Real.exp_le_exp.mpr ?_
      have hloglog_le : Real.log (Real.log T_eff) ≤ Real.log L :=
        Real.log_le_log hlogTeff_pos hlogTeff_leL
      have hloglog_nn : 0 ≤ Real.log (Real.log T_eff) := by
        have h1 : (1 : ℝ) ≤ Real.log T_eff := by
          have : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
          have := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le this hTeff_ge3)
          rw [Real.log_exp] at this; exact this.le
        exact Real.log_nonneg h1
      calc (2 * Real.log T_eff / Real.log Yw) * Real.log (Real.log T_eff)
          ≤ (2 * L / ((3 / η) * Real.log L)) * Real.log L := by
            refine mul_le_mul ?_ hloglog_le hloglog_nn (by positivity)
            exact div_le_div₀ (by positivity) (by linarith) (by positivity) hlogYw_ge3
        _ = (2 * η / 3) * L := by
            have hlogL_ne : Real.log L ≠ 0 := by linarith
            field_simp [hη0.ne', hlogL_ne]; ring
    calc (Sw.card : ℝ)
        ≤ Cplv * T_eff ^ ((2 * Real.log Vw) / Real.log Yw) * Vw ^ 2 *
            Real.exp ((2 * Real.log T_eff / Real.log Yw) * Real.log (Real.log T_eff)) := hplv
      _ ≤ Cplv * X ^ ((1 : ℝ) / 2 - 2 * η) * Real.exp (Real.sqrt L / 2) * X ^ (2 * η / 3) := by
          gcongr
  -- Sum over `w ∈ I_J`: `S ⊆ ⋃ w ∈ I_J, S_w`
  have hcov : S ⊆ I_J.biUnion fun w => S.filter fun (t : ℝ) =>
      Real.exp (-(α_J * (w : ℝ) / H_J)) <
        ‖mrQPoly f (P J) (Q J) (w : ℝ) H_J ((1 : ℂ) + (t : ℂ) * Complex.I)‖ := by
    intro t ht
    rw [Finset.mem_biUnion]
    obtain ⟨w, hw, hlt⟩ := mrUSet_exists_large_Q_J hJ1 (hS_mem t ht).2
    exact ⟨w, hw, Finset.mem_filter.mpr ⟨ht, hlt⟩⟩
  have hcard_sum : (S.card : ℝ) ≤
      (I_J.card : ℝ) * (Cplv * X ^ ((1 : ℝ) / 2 - 2 * η) * Real.exp (Real.sqrt L / 2) * X ^ (2 * η / 3)) := by
    have h1 : S.card ≤ ∑ w ∈ I_J, (S.filter fun (t : ℝ) =>
        Real.exp (-(α_J * (w : ℝ) / H_J)) <
          ‖mrQPoly f (P J) (Q J) (w : ℝ) H_J ((1 : ℂ) + (t : ℂ) * Complex.I)‖).card :=
      (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    have h1R : (S.card : ℝ) ≤ ∑ w ∈ I_J, ((S.filter fun (t : ℝ) =>
        Real.exp (-(α_J * (w : ℝ) / H_J)) <
          ‖mrQPoly f (P J) (Q J) (w : ℝ) H_J ((1 : ℂ) + (t : ℂ) * Complex.I)‖).card : ℝ) := by
      exact_mod_cast h1
    calc (S.card : ℝ) ≤ ∑ _w ∈ I_J,
          (Cplv * X ^ ((1 : ℝ) / 2 - 2 * η) * Real.exp (Real.sqrt L / 2) * X ^ (2 * η / 3)) :=
          h1R.trans (Finset.sum_le_sum hfiber)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  -- Bound `|I_J|`: `H_J ≤ J² * P_1^(1/6) ≤ (2^J)^2 * exp(√L) ≤ C2J^2 * L^(1/2) * exp(√L)`
  have hIJ_le : (I_J.card : ℝ) ≤ 4 * C2J ^ 2 * Real.exp (3 * Real.sqrt L) := by
    have hJ_le_2J : (J : ℝ) ≤ (2 : ℝ) ^ J := by
      have : J ≤ 2 ^ J := Nat.le_of_lt Nat.lt_two_pow_self
      exact_mod_cast this
    have h2J_bd : (2 : ℝ) ^ J ≤ C2J * L ^ ((1 : ℝ) / 4) := h2J η X₀ X P Q J hV hX₀_lo hX₀_hi hX_ge10
    have hP1_le_Q1 : P 1 ≤ Q 1 := (hV.P_lt_Q 1 le_rfl).le
    have hP1_pos : 0 < P 1 := by linarith [hV.P_one_gt]
    have hQ1_le : Q 1 ≤ Real.exp (Real.sqrt L) := by
      calc Q 1 ≤ Real.exp (Real.sqrt (Real.log X₀)) := hV.Q_one_le
        _ ≤ Real.exp (Real.sqrt L) :=
          Real.exp_le_exp.mpr (Real.sqrt_le_sqrt (Real.log_le_log hX₀_pos hX₀_hi))
    have hlogQ1_ge1 : 1 ≤ Real.log (Q 1) := by
      have h10 : Real.exp 1 < 10 := by linarith [Real.exp_one_lt_d9]
      have := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le (lt_trans h10 hV.P_one_gt) hP1_le_Q1)
      rw [Real.log_exp] at this; exact this.le
    have hH_J_le : H_J ≤ C2J ^ 2 * L ^ ((1 : ℝ) / 2) * Real.exp (Real.sqrt L) := by
      unfold H_J mrH
      have hden_ge1 : (1 : ℝ) ≤ Real.log (Q 1) ^ ((1 : ℝ) / 3) :=
        Real.one_le_rpow hlogQ1_ge1 (by norm_num)
      have hP1_pow : P 1 ^ ((1 : ℝ) / 6 - η) ≤ Real.exp (Real.sqrt L) := by
        calc P 1 ^ ((1 : ℝ) / 6 - η) ≤ P 1 ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith [hV.P_one_gt]) (by linarith)
          _ = P 1 := Real.rpow_one _
          _ ≤ Real.exp (Real.sqrt L) := hP1_le_Q1.trans hQ1_le
      have hJsq : (J : ℝ) ^ 2 ≤ C2J ^ 2 * L ^ ((1 : ℝ) / 2) := by
        have hsq : (J : ℝ) ^ 2 ≤ (C2J * L ^ ((1 : ℝ) / 4)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg J) (hJ_le_2J.trans h2J_bd) 2
        have hl : (L ^ ((1 : ℝ) / 4)) ^ 2 = L ^ ((1 : ℝ) / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; norm_num
        rw [mul_pow, hl] at hsq
        exact hsq
      calc (J : ℝ) ^ 2 * P 1 ^ ((1 : ℝ) / 6 - η) / Real.log (Q 1) ^ ((1 : ℝ) / 3)
          ≤ (J : ℝ) ^ 2 * P 1 ^ ((1 : ℝ) / 6 - η) := div_le_self (by positivity) hden_ge1
        _ ≤ (C2J ^ 2 * L ^ ((1 : ℝ) / 2)) * Real.exp (Real.sqrt L) :=
            mul_le_mul hJsq hP1_pow (by positivity) (by positivity)
    have hcard_le : (I_J.card : ℝ) ≤ H_J * Real.log (Q J) + 1 := by
      unfold I_J mrI
      rw [Nat.card_Icc]
      have h1 : (⌊H_J * Real.log (Q J)⌋₊ + 1 - ⌊H_J * Real.log (P J)⌋₊ : ℕ) ≤
          ⌊H_J * Real.log (Q J)⌋₊ + 1 := Nat.sub_le _ _
      have h2 : ((⌊H_J * Real.log (Q J)⌋₊ + 1 : ℕ) : ℝ) ≤ H_J * Real.log (Q J) + 1 := by
        push_cast
        have hQJ_ge1 : 1 ≤ Q J := by linarith [hPJ_gt10, hPJ_lt_QJ]
        linarith [Nat.floor_le (mul_nonneg (show 0 ≤ H_J by linarith) (Real.log_nonneg hQJ_ge1))]
      exact (Nat.cast_le.mpr h1).trans h2
    have hsqrt_le : L ^ ((1 : ℝ) / 2) * Real.sqrt L ≤ Real.exp (2 * Real.sqrt L) := by
      rw [← Real.sqrt_eq_rpow]
      have h1 : Real.sqrt L ≤ Real.exp (Real.sqrt L) := by
        linarith [Real.add_one_le_exp (Real.sqrt L)]
      calc Real.sqrt L * Real.sqrt L ≤ Real.exp (Real.sqrt L) * Real.exp (Real.sqrt L) :=
            mul_le_mul h1 h1 (Real.sqrt_nonneg _) (Real.exp_pos _).le
        _ = Real.exp (2 * Real.sqrt L) := by rw [← Real.exp_add]; ring_nf
    have hlogQJ_ge1 : 1 ≤ Real.log (Q J) := by
      have h10 : Real.exp 1 < 10 := by linarith [Real.exp_one_lt_d9]
      have := Real.log_lt_log (Real.exp_pos 1) (lt_trans (lt_trans h10 hPJ_gt10) hPJ_lt_QJ)
      rw [Real.log_exp] at this; exact this.le
    have h1_le_Hlog : (1 : ℝ) ≤ H_J * Real.log (Q J) := by nlinarith
    calc (I_J.card : ℝ)
        ≤ H_J * Real.log (Q J) + 1 := hcard_le
      _ ≤ 2 * (H_J * Real.log (Q J)) := by linarith
      _ ≤ 2 * ((C2J ^ 2 * L ^ ((1 : ℝ) / 2) * Real.exp (Real.sqrt L)) * Real.sqrt L) := by
          gcongr
      _ = 2 * C2J ^ 2 * (L ^ ((1 : ℝ) / 2) * Real.sqrt L) * Real.exp (Real.sqrt L) := by ring
      _ ≤ 2 * C2J ^ 2 * Real.exp (2 * Real.sqrt L) * Real.exp (Real.sqrt L) := by
          gcongr
      _ = 2 * C2J ^ 2 * Real.exp (3 * Real.sqrt L) := by
          rw [mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ 4 * C2J ^ 2 * Real.exp (3 * Real.sqrt L) := by
          have : 0 ≤ C2J ^ 2 * Real.exp (3 * Real.sqrt L) := by positivity
          linarith
  -- Combine `hcard_sum` and `hIJ_le` using `hL₁`
  have hexp_dom : (4 * Cplv * C2J ^ 2 + 1) * Real.exp (4 * Real.sqrt L) ≤ X ^ (η / 3) := by
    rw [Real.rpow_def_of_pos hXpos, mul_comm L]
    have h1 : (Real.log (4 * Cplv * C2J ^ 2 + 1) + 4 * Real.sqrt L) / L < η / 3 := hL₁ L hL_ge_L₁
    have h2 : Real.log (4 * Cplv * C2J ^ 2 + 1) + 4 * Real.sqrt L ≤ (η / 3) * L :=
      ((div_lt_iff₀ hL_pos).mp h1).le
    calc (4 * Cplv * C2J ^ 2 + 1) * Real.exp (4 * Real.sqrt L)
        = Real.exp (Real.log (4 * Cplv * C2J ^ 2 + 1) + 4 * Real.sqrt L) := by
            rw [Real.exp_add, Real.exp_log (by positivity)]
      _ ≤ Real.exp ((η / 3) * L) := Real.exp_le_exp.mpr h2
  have hrpow_comb : X ^ (η / 3) * X ^ ((1 : ℝ) / 2 - 2 * η) * X ^ (2 * η / 3) =
      X ^ ((1 : ℝ) / 2 - η) := by
    rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]
    congr 1; ring
  have hcomb_coeff : (I_J.card : ℝ) * (Cplv * Real.exp (Real.sqrt L / 2)) ≤ X ^ (η / 3) := by
    calc (I_J.card : ℝ) * (Cplv * Real.exp (Real.sqrt L / 2))
        ≤ (4 * C2J ^ 2 * Real.exp (3 * Real.sqrt L)) * (Cplv * Real.exp (Real.sqrt L / 2)) :=
          mul_le_mul_of_nonneg_right hIJ_le (by positivity)
      _ = (4 * Cplv * C2J ^ 2) * Real.exp (3 * Real.sqrt L + Real.sqrt L / 2) := by
          rw [Real.exp_add]; ring
      _ ≤ (4 * Cplv * C2J ^ 2 + 1) * Real.exp (4 * Real.sqrt L) := by
          refine mul_le_mul (by linarith) (Real.exp_le_exp.mpr (by linarith [Real.sqrt_nonneg L]))
            (Real.exp_pos _).le (by positivity)
      _ ≤ X ^ (η / 3) := hexp_dom
  calc (S.card : ℝ)
      ≤ (I_J.card : ℝ) * (Cplv * X ^ ((1 : ℝ) / 2 - 2 * η) * Real.exp (Real.sqrt L / 2) * X ^ (2 * η / 3)) :=
        hcard_sum
    _ = ((I_J.card : ℝ) * (Cplv * Real.exp (Real.sqrt L / 2))) * X ^ ((1 : ℝ) / 2 - 2 * η) * X ^ (2 * η / 3) := by
        ring
    _ ≤ X ^ (η / 3) * X ^ ((1 : ℝ) / 2 - 2 * η) * X ^ (2 * η / 3) := by
        gcongr
    _ = X ^ ((1 : ℝ) / 2 - η) := hrpow_comb

/-! ## Step 3: Splitting `S = T_S ∪ T_L` for a single `v ∈ mrI H_U P_U Q_U` -/

/-- For a fixed `v ∈ mrI H_U P_U Q_U` and 1-separated `S ⊆ E`, splits `S` into
small-`Q` (`T_S`) and large-`Q` (`T_L`) points and bounds `∑_{t ∈ S} ‖Q_v * R_v‖²`. -/
private lemma wellSpaced_sum_QR_le
    {C_H_R c_phw C_phw C_bt C_plv C_R C_2J : ℝ} {k_phw : ℕ}
    (hC_H_R_pos : 0 < C_H_R) (hc_phw_pos : 0 < c_phw) (hC_phw_pos : 0 < C_phw)
    (hC_bt_pos : 0 < C_bt) (hC_plv_pos : 0 < C_plv) (hC_R_pos : 0 < C_R) (hC_2J_pos : 0 < C_2J)
    (hHalR : ∀ (b : ℕ → ℂ) (P Q v H X T : ℝ) (S : Finset ℝ),
      1 ≤ T → 4 ≤ X * Real.exp (-(v / H)) →
      (∀ n, ‖b n‖ ≤ 1) →
      (∀ t ∈ S, |t| ≤ T) →
      (∀ t ∈ S, ∀ r ∈ S, t ≠ r → 1 ≤ |t - r|) →
      (S.card : ℝ) * Real.sqrt T ≤ X * Real.exp (-(v / H)) →
      ∑ t ∈ S, ‖mrRPoly b P Q v H X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 ≤
        C_H_R * Real.log (2 * T))
    (hPHW : ∀ (a : ℕ → ℂ) (P T : ℝ) (S : Finset ℝ),
      10 ≤ P → 10 ≤ T → P ≤ T →
      (∀ t ∈ S, |t| ≤ T) →
      (∀ t ∈ S, ∀ r ∈ S, t ≠ r → 1 ≤ |t - r|) →
      ∑ t ∈ S, ‖mrPrimeDyadicPoly a P t‖ ^ 2 ≤
        C_phw * (P + (S.card : ℝ) * P *
          Real.exp (-c_phw * Real.log P /
            ((Real.log T) ^ ((2 : ℝ) / 3) * (Real.log (Real.log T)) ^ ((1 : ℝ) / 3))) *
          (Real.log T) ^ k_phw) *
          ∑ p ∈ (Finset.Icc 2 ⌊2 * P⌋₊).filter
              (fun p => Nat.Prime p ∧ P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * P),
            ‖a p‖ ^ 2 / ((p : ℝ) ^ 2 * Real.log (p : ℝ)))
    (hBT : ∀ (H Y : ℝ), 2 ≤ H → 4 * H ≤ Y →
      Y * (∑ p ∈ (Finset.Icc 2 ⌊2 * Y⌋₊).filter
            (fun p => Nat.Prime p ∧ Y ≤ (p : ℝ) ∧ (p : ℝ) < Y * Real.exp (1 / H)),
          (1 : ℝ) / ((p : ℝ) ^ 2 * Real.log (p : ℝ))) ≤
        C_bt / (H * (Real.log (Y / H)) ^ 2))
    (hPLV : ∀ (a : ℕ → ℂ) (P T V : ℝ) (S : Finset ℝ),
      2 ≤ P → 3 ≤ T → 1 ≤ V →
      (∀ p : ℕ, p.Prime → ‖a p‖ ≤ 1) →
      (∀ t ∈ S, |t| ≤ T) →
      (∀ t ∈ S, ∀ r ∈ S, t ≠ r → 1 ≤ |t - r|) →
      (∀ t ∈ S, V⁻¹ ≤ ‖mrPrimeDyadicPoly a P t‖) →
      (S.card : ℝ) ≤
        C_plv * T ^ ((2 * Real.log V) / Real.log P) * V ^ 2 *
          Real.exp ((2 * Real.log T / Real.log P) * Real.log (Real.log T)))
    {X T : ℝ} {P Q : ℕ → ℝ} {J : ℕ} {f : ℕ → ℂ} {t₁ : ℝ} {v : ℕ} {S : Finset ℝ}
    (hX10 : 10 ≤ X) (hT1 : 1 ≤ T) (hT_hi : T ≤ X / 2)
    (hf1 : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1)
    (h2J_le : (2 : ℝ) ^ J ≤ C_2J * Real.log X ^ ((1 : ℝ) / 10000))
    (hL100 : 100 ≤ Real.log X) (hlogL10 : 10 ≤ Real.log (Real.log X))
    (hH_ge2 : 2 ≤ Real.log X ^ ((1 : ℝ) / 50))
    (hPU_half_ge10 : 10 ≤ Real.exp (Real.log X ^ (1 - (201 : ℝ) / 10000)) / 2)
    (hPU_half_ge4H : 4 * Real.log X ^ ((1 : ℝ) / 50) ≤
      Real.exp (Real.log X ^ (1 - (201 : ℝ) / 10000)) / 2)
    (hlog_PU_div_2H : (1 / 2 : ℝ) * Real.log X ^ (1 - (201 : ℝ) / 10000) ≤
      Real.log (Real.exp (Real.log X ^ (1 - (201 : ℝ) / 10000)) /
        (2 * Real.log X ^ ((1 : ℝ) / 50))))
    (hPU_le_QU : Real.exp (Real.log X ^ (1 - (201 : ℝ) / 10000)) ≤
      Real.exp (Real.log X / Real.log (Real.log X)))
    (hQU_le_sqrtX : Real.exp (Real.log X / Real.log (Real.log X)) ≤ Real.sqrt X)
    (hTL_exp : Real.log C_plv + 200 * Real.log (Real.log X) +
        404 * Real.log X ^ ((201 : ℝ) / 10000) * Real.log (Real.log X) ≤
      Real.log X ^ ((1 : ℝ) / 10))
    (hPHW_exp : Real.log X ^ ((1 : ℝ) / 10) + (k_phw : ℝ) * Real.log (Real.log X) ≤
      (c_phw / 2) * Real.log X ^ ((1 : ℝ) / 3 - (201 : ℝ) / 10000) /
        Real.log (Real.log X) ^ ((1 : ℝ) / 3))
    (hloglog_big : 12 ≤ Real.log ((1 / 2 : ℝ) * Real.log (Real.log X)))
    (hv : v ∈ mrI (Real.log X ^ ((1 : ℝ) / 50))
        (Real.exp (Real.log X ^ (1 - (201 : ℝ) / 10000)))
        (Real.exp (Real.log X / Real.log (Real.log X))))
    (hS_bd : ∀ t ∈ S, |t| ≤ T)
    (hS_sep : ∀ t ∈ S, ∀ r ∈ S, t ≠ r → 1 ≤ |t - r|)
    (hS_card : (S.card : ℝ) * Real.sqrt T ≤ X * Real.exp (-((v : ℝ) / Real.log X ^ ((1 : ℝ) / 50))))
    (hR_pt : ∀ t ∈ S,
      ‖mrRPoly (fun m => if m = 0 then 0 else if HasTypicalFactors P Q J m then f m else 0)
          (Real.exp (Real.log X ^ (1 - (201 : ℝ) / 10000)))
          (Real.exp (Real.log X / Real.log (Real.log X)))
          (v : ℝ) (Real.log X ^ ((1 : ℝ) / 50)) X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C_R * (2 : ℝ) ^ J *
          (Real.log (Real.exp (Real.log X / Real.log (Real.log X))) /
              (Real.log X ^ ((1 : ℝ) / 6 - 1 / (3 * Real.pi) - (1 : ℝ) / 10000) *
                Real.log (Real.exp (Real.log X ^ (1 - (201 : ℝ) / 10000)))) +
            Real.log X *
              Real.exp (-(Real.log (X * Real.exp (-((v : ℝ) / Real.log X ^ ((1 : ℝ) / 50)))) /
                  (3 * Real.log (Real.exp (Real.log X / Real.log (Real.log X))))) *
                Real.log (Real.log (X * Real.exp (-((v : ℝ) / Real.log X ^ ((1 : ℝ) / 50)))) /
                  Real.log (Real.exp (Real.log X / Real.log (Real.log X))))))) :
    ∑ t ∈ S,
        ‖mrQPoly (fun n => if n = 0 then 0 else f n)
            (Real.exp (Real.log X ^ (1 - (201 : ℝ) / 10000)))
            (Real.exp (Real.log X / Real.log (Real.log X)))
            (v : ℝ) (Real.log X ^ ((1 : ℝ) / 50)) ((1 : ℂ) + (t : ℂ) * Complex.I) *
          mrRPoly (fun m => if m = 0 then 0 else if HasTypicalFactors P Q J m then f m else 0)
            (Real.exp (Real.log X ^ (1 - (201 : ℝ) / 10000)))
            (Real.exp (Real.log X / Real.log (Real.log X)))
            (v : ℝ) (Real.log X ^ ((1 : ℝ) / 50)) X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 ≤
      C_H_R * Real.log X ^ (-(199 : ℝ)) +
        32 * C_phw * C_bt * C_R ^ 2 * C_2J ^ 2 *
          (Real.log X / Real.log (Real.log X)) ^ 2 /
          (Real.log X ^ ((1 : ℝ) / 50) * (Real.log X ^ (1 - (201 : ℝ) / 10000)) ^ 4) *
          Real.log X ^ ((2 : ℝ) / 10000 - 2 * ((1 : ℝ) / 6 - 1 / (3 * Real.pi) - (1 : ℝ) / 10000)) := by
  set L : ℝ := Real.log X
  set δ : ℝ := (201 : ℝ) / 10000
  set P_U : ℝ := Real.exp (L ^ (1 - δ))
  set Q_U : ℝ := Real.exp (L / Real.log L)
  set H_U : ℝ := L ^ ((1 : ℝ) / 50)
  set Y : ℝ := Real.exp ((v : ℝ) / H_U)
  set X' : ℝ := X * Real.exp (-((v : ℝ) / H_U))
  set ρ : ℝ := (1 : ℝ) / 6 - 1 / (3 * Real.pi) - (1 : ℝ) / 10000
  let cU : ℕ → ℂ := fun n => if n = 0 then 0 else f n
  let bU : ℕ → ℂ := fun m => if m = 0 then 0 else if HasTypicalFactors P Q J m then f m else 0
  have hXpos : 0 < X := by linarith
  have hLpos : 0 < L := by linarith
  have hlogLpos : 0 < Real.log L := by linarith
  have hHUpos : 0 < H_U := by linarith
  have hlogPU : Real.log P_U = L ^ (1 - δ) := Real.log_exp _
  have hlogQU : Real.log Q_U = L / Real.log L := Real.log_exp _
  have hY_lo : P_U / 2 ≤ Y := by
    have hv_lo : ⌊H_U * Real.log P_U⌋₊ ≤ v := (Finset.mem_Icc.mp hv).1
    have h1 : H_U * Real.log P_U - 1 < (v : ℝ) := by
      have hfl := Nat.lt_floor_add_one (H_U * Real.log P_U)
      have hcast : (⌊H_U * Real.log P_U⌋₊ : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv_lo
      linarith
    have h2 : Real.log P_U - 1 / H_U ≤ (v : ℝ) / H_U := by
      calc Real.log P_U - 1 / H_U = (H_U * Real.log P_U - 1) / H_U := by
            field_simp [hHUpos.ne']; ring
        _ ≤ (v : ℝ) / H_U := div_le_div_of_nonneg_right h1.le hHUpos.le
    have hexp_invH : Real.exp (1 / H_U) ≤ 2 := by
      have h12 : 1 / H_U ≤ (1 : ℝ) / 2 := by
        rw [one_div_le_one_div hHUpos (by norm_num)]; exact hH_ge2
      have he12 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 4 := by
          rw [← Real.exp_nat_mul]; norm_num; exact lt_trans Real.exp_one_lt_d9 (by norm_num)
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      exact (Real.exp_le_exp.mpr h12).trans he12
    calc P_U / 2 = Real.exp (Real.log P_U) / 2 := by rw [Real.exp_log (Real.exp_pos _)]
      _ ≤ Real.exp (Real.log P_U) / Real.exp (1 / H_U) :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hexp_invH
      _ = Real.exp (Real.log P_U - 1 / H_U) := (Real.exp_sub _ _).symm
      _ ≤ Real.exp ((v : ℝ) / H_U) := Real.exp_le_exp.mpr h2
  have hY_hi : Y ≤ Q_U := by
    have hv_hi : v ≤ ⌊H_U * Real.log Q_U⌋₊ := (Finset.mem_Icc.mp hv).2
    have h1 : (v : ℝ) ≤ H_U * Real.log Q_U :=
      (by exact_mod_cast hv_hi : (v : ℝ) ≤ (⌊H_U * Real.log Q_U⌋₊ : ℝ)).trans
        (Nat.floor_le (mul_nonneg hHUpos.le (by rw [hlogQU]; positivity)))
    have h2 : (v : ℝ) / H_U ≤ Real.log Q_U := (div_le_iff₀ hHUpos).mpr (by linarith)
    calc Y = Real.exp ((v : ℝ) / H_U) := rfl
      _ ≤ Real.exp (Real.log Q_U) := Real.exp_le_exp.mpr h2
      _ = Q_U := Real.exp_log (Real.exp_pos _)
  have hY_ge10 : 10 ≤ Y := hPU_half_ge10.trans hY_lo
  have hY_ge4H : 4 * H_U ≤ Y := hPU_half_ge4H.trans hY_lo
  have hlogY_ge : (1 / 2 : ℝ) * L ^ (1 - δ) ≤ Real.log Y := by
    have h1 : P_U / (2 * H_U) ≤ Y := by
      calc P_U / (2 * H_U) ≤ P_U / 2 :=
            div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) (by linarith)
        _ ≤ Y := hY_lo
    exact hlog_PU_div_2H.trans (Real.log_le_log (by positivity) h1)
  have hX'_ge_sqrt : Real.sqrt X ≤ X' := by
    have h1 : X / Q_U ≤ X' := by
      rw [show X' = X / Y by simp only [X', Y, Real.exp_neg, div_eq_mul_inv]]
      exact div_le_div_of_nonneg_left hXpos.le (by linarith) hY_hi
    have h2 : Real.sqrt X ≤ X / Q_U := by
      rw [le_div_iff₀ (Real.exp_pos _)]
      calc Real.sqrt X * Q_U ≤ Real.sqrt X * Real.sqrt X :=
            mul_le_mul_of_nonneg_left hQU_le_sqrtX (Real.sqrt_nonneg _)
        _ = X := Real.mul_self_sqrt hXpos.le
    exact h2.trans h1
  have hX'_ge4 : 4 ≤ X' := by
    have hsq : (4 : ℝ) ≤ Real.sqrt X := by
      have : (16 : ℝ) ≤ X := by
        have h1 : Real.log 16 ≤ 100 := by
          linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 16 by norm_num)]
        have h2 := Real.exp_le_exp.mpr (h1.trans hL100)
        rwa [Real.exp_log (by norm_num), Real.exp_log hXpos] at h2
      calc (4 : ℝ) = Real.sqrt 16 := by
            rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        _ ≤ Real.sqrt X := Real.sqrt_le_sqrt this
    exact hsq.trans hX'_ge_sqrt
  -- Split `S` into `T_S` (small `Q_v`) and `T_L` (large `Q_v`)
  let T_S : Finset ℝ := S.filter fun t =>
    ‖mrQPoly cU P_U Q_U (v : ℝ) H_U ((1 : ℂ) + (t : ℂ) * Complex.I)‖ < L ^ (-(100 : ℝ))
  let T_L : Finset ℝ := S.filter fun t =>
    ¬ (‖mrQPoly cU P_U Q_U (v : ℝ) H_U ((1 : ℂ) + (t : ℂ) * Complex.I)‖ < L ^ (-(100 : ℝ)))
  have hsplit_S :
      (∑ t ∈ S, ‖mrQPoly cU P_U Q_U (v : ℝ) H_U ((1 : ℂ) + (t : ℂ) * Complex.I) *
          mrRPoly bU P_U Q_U (v : ℝ) H_U X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) =
      (∑ t ∈ T_S, ‖mrQPoly cU P_U Q_U (v : ℝ) H_U ((1 : ℂ) + (t : ℂ) * Complex.I) *
          mrRPoly bU P_U Q_U (v : ℝ) H_U X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) +
      (∑ t ∈ T_L, ‖mrQPoly cU P_U Q_U (v : ℝ) H_U ((1 : ℂ) + (t : ℂ) * Complex.I) *
          mrRPoly bU P_U Q_U (v : ℝ) H_U X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) :=
    (Finset.sum_filter_add_sum_filter_not S _ _).symm
  -- Bound `T_S` sum using `hHalR`
  have hTS_bound :
      (∑ t ∈ T_S, ‖mrQPoly cU P_U Q_U (v : ℝ) H_U ((1 : ℂ) + (t : ℂ) * Complex.I) *
          mrRPoly bU P_U Q_U (v : ℝ) H_U X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) ≤
        C_H_R * L ^ (-(199 : ℝ)) := by
    have hbU1 : ∀ n, ‖bU n‖ ≤ 1 := by
      intro n; dsimp only [bU]; split_ifs with h0
      · simp
      · exact hf1 n (by omega)
      · simp
    have hTS_card : (T_S.card : ℝ) * Real.sqrt T ≤ X' := by
      have hle : (T_S.card : ℝ) ≤ (S.card : ℝ) := Nat.cast_le.mpr (Finset.card_filter_le _ _)
      exact (mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _)).trans hS_card
    have hR_sum := hHalR bU P_U Q_U (v : ℝ) H_U X T T_S hT1 hX'_ge4 hbU1
      (fun t ht => hS_bd t (Finset.mem_filter.mp ht).1)
      (fun t ht r hr hne => hS_sep t (Finset.mem_filter.mp ht).1 r (Finset.mem_filter.mp hr).1 hne)
      hTS_card
    have hlog2T_le : Real.log (2 * T) ≤ L := Real.log_le_log (by linarith) (by linarith)
    have hsq_exp : (L ^ (-(100 : ℝ))) ^ 2 * L = L ^ (-(199 : ℝ)) := by
      rw [← Real.rpow_natCast (L ^ (-(100 : ℝ))) 2, ← Real.rpow_mul hLpos.le]
      nth_rw 2 [← Real.rpow_one L]
      rw [← Real.rpow_add hLpos]
      congr 1; norm_num
    calc ∑ t ∈ T_S, ‖mrQPoly cU P_U Q_U (v : ℝ) H_U ((1 : ℂ) + (t : ℂ) * Complex.I) *
            mrRPoly bU P_U Q_U (v : ℝ) H_U X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2
        ≤ ∑ t ∈ T_S, (L ^ (-(100 : ℝ))) ^ 2 *
            ‖mrRPoly bU P_U Q_U (v : ℝ) H_U X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 := by
          refine Finset.sum_le_sum fun t ht => ?_
          rw [norm_mul, mul_pow]
          have hq : ‖mrQPoly cU P_U Q_U (v : ℝ) H_U ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 ≤
              (L ^ (-(100 : ℝ))) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (Finset.mem_filter.mp ht).2.le 2
          exact mul_le_mul_of_nonneg_right hq (sq_nonneg _)
      _ = (L ^ (-(100 : ℝ))) ^ 2 *
            ∑ t ∈ T_S, ‖mrRPoly bU P_U Q_U (v : ℝ) H_U X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ (L ^ (-(100 : ℝ))) ^ 2 * (C_H_R * L) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          exact hR_sum.trans (mul_le_mul_of_nonneg_left hlog2T_le hC_H_R_pos.le)
      _ = C_H_R * ((L ^ (-(100 : ℝ))) ^ 2 * L) := by ring
      _ = C_H_R * L ^ (-(199 : ℝ)) := by rw [hsq_exp]
  -- Bound `T_L` sum using `hPLV`, `hPHW`, `hBT`, and `hR_pt`
  let cv : ℕ → ℂ := fun p =>
    if P_U ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q_U ∧ (p : ℝ) < Real.exp (((v : ℝ) + 1) / H_U)
    then cU p else 0
  have hcv1 : ∀ p : ℕ, p.Prime → ‖cv p‖ ≤ 1 := by
    intro p hp; dsimp only [cv, cU]; split_ifs
    · simp
    · exact hf1 p hp.one_le
    · simp
  have hTL_card : (T_L.card : ℝ) ≤ Real.exp (L ^ ((1 : ℝ) / 10)) := by
    set T1 : ℝ := max T 3
    have hT1_ge3 : 3 ≤ T1 := le_max_right _ _
    have hT1_leX : T1 ≤ X := max_le (by linarith) (by linarith)
    have hV_ge1 : 1 ≤ L ^ (100 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have hTL_lv : ∀ t ∈ T_L, (L ^ (100 : ℝ))⁻¹ ≤ ‖mrPrimeDyadicPoly cv Y t‖ := by
      intro t ht
      have hge : L ^ (-(100 : ℝ)) ≤
          ‖mrQPoly cU P_U Q_U (v : ℝ) H_U ((1 : ℂ) + (t : ℂ) * Complex.I)‖ :=
        not_lt.mp (Finset.mem_filter.mp ht).2
      rw [← mrQPoly_eq_mrPrimeDyadicPoly cU P_U Q_U (v : ℝ) H_U t hH_ge2]
      rwa [Real.rpow_neg hLpos.le] at hge
    have hplv := hPLV cv Y T1 (L ^ (100 : ℝ)) T_L (by linarith) hT1_ge3 hV_ge1 hcv1
      (fun t ht => (hS_bd t (Finset.mem_filter.mp ht).1).trans (le_max_left T 3))
      (fun t ht r hr hne => hS_sep t (Finset.mem_filter.mp ht).1 r (Finset.mem_filter.mp hr).1 hne)
      hTL_lv
    have hlogT1_le : Real.log T1 ≤ L := Real.log_le_log (by linarith) hT1_leX
    have hlogT1_pos : 0 < Real.log T1 := Real.log_pos (by linarith)
    have hloglogT1_le : Real.log (Real.log T1) ≤ Real.log L :=
      Real.log_le_log hlogT1_pos hlogT1_le
    have hloglogT1_nn : 0 ≤ Real.log (Real.log T1) := by
      have : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h1 := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le this hT1_ge3)
      rw [Real.log_exp] at h1
      exact Real.log_nonneg h1.le
    have hlogV : Real.log (L ^ (100 : ℝ)) = 100 * Real.log L := Real.log_rpow hLpos 100
    have hlogY_pos : 0 < Real.log Y := lt_of_lt_of_le (by positivity) hlogY_ge
    have hdiv_L : L / ((1 / 2 : ℝ) * L ^ (1 - δ)) = 2 * L ^ δ := by
      have h1 : L = L ^ (1 - δ) * L ^ δ := by
        rw [← Real.rpow_add hLpos]; ring_nf; exact (Real.rpow_one L).symm
      nth_rw 1 [h1]
      field_simp [(Real.rpow_pos_of_pos hLpos (1 - δ)).ne']
      ring
    have hfac1 : T1 ^ ((2 * Real.log (L ^ (100 : ℝ))) / Real.log Y) ≤
        Real.exp (400 * L ^ δ * Real.log L) := by
      rw [Real.rpow_def_of_pos (by linarith), hlogV]
      refine Real.exp_le_exp.mpr ?_
      calc Real.log T1 * (2 * (100 * Real.log L) / Real.log Y)
          ≤ L * (200 * Real.log L / ((1 / 2 : ℝ) * L ^ (1 - δ))) := by
            refine mul_le_mul hlogT1_le ?_ (by positivity) hLpos.le
            exact div_le_div₀ (by positivity) (by linarith) (by positivity) hlogY_ge
        _ = (L / ((1 / 2 : ℝ) * L ^ (1 - δ))) * (200 * Real.log L) := by ring
        _ = 400 * L ^ δ * Real.log L := by rw [hdiv_L]; ring
    have hfac2 : (L ^ (100 : ℝ)) ^ 2 = Real.exp (200 * Real.log L) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le, Real.rpow_def_of_pos hLpos]
      congr 1; ring
    have hfac3 : Real.exp ((2 * Real.log T1 / Real.log Y) * Real.log (Real.log T1)) ≤
        Real.exp (4 * L ^ δ * Real.log L) := by
      refine Real.exp_le_exp.mpr ?_
      calc (2 * Real.log T1 / Real.log Y) * Real.log (Real.log T1)
          ≤ (2 * L / ((1 / 2 : ℝ) * L ^ (1 - δ))) * Real.log L := by
            refine mul_le_mul ?_ hloglogT1_le hloglogT1_nn (by positivity)
            exact div_le_div₀ (by positivity) (by linarith) (by positivity) hlogY_ge
        _ = 2 * (L / ((1 / 2 : ℝ) * L ^ (1 - δ))) * Real.log L := by ring
        _ = 4 * L ^ δ * Real.log L := by rw [hdiv_L]; ring
    calc (T_L.card : ℝ)
        ≤ C_plv * T1 ^ ((2 * Real.log (L ^ (100 : ℝ))) / Real.log Y) * (L ^ (100 : ℝ)) ^ 2 *
            Real.exp ((2 * Real.log T1 / Real.log Y) * Real.log (Real.log T1)) := hplv
      _ ≤ Real.exp (Real.log C_plv) * Real.exp (400 * L ^ δ * Real.log L) *
            Real.exp (200 * Real.log L) * Real.exp (4 * L ^ δ * Real.log L) := by
          rw [Real.exp_log hC_plv_pos, ← hfac2]
          gcongr
      _ = Real.exp (Real.log C_plv + 200 * Real.log L + 404 * L ^ δ * Real.log L) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (L ^ ((1 : ℝ) / 10)) := Real.exp_le_exp.mpr hTL_exp
  -- Apply `hPHW` + `hBT` to `T_L`
  have hQ_sum_TL :
      (∑ t ∈ T_L, ‖mrQPoly cU P_U Q_U (v : ℝ) H_U ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) ≤
        8 * C_phw * C_bt / (H_U * (L ^ (1 - δ)) ^ 2) := by
    set T2 : ℝ := max T Q_U
    have hQU_ge10 : 10 ≤ Q_U := hY_ge10.trans hY_hi
    have hT2_ge10 : 10 ≤ T2 := hQU_ge10.trans (le_max_right T Q_U)
    have hY_le_T2 : Y ≤ T2 := hY_hi.trans (le_max_right T Q_U)
    have hsqrtX_le_X : Real.sqrt X ≤ X := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    have hT2_leX : T2 ≤ X := max_le (by linarith) (hQU_le_sqrtX.trans hsqrtX_le_X)
    have hlogT2_pos : 0 < Real.log T2 := Real.log_pos (by linarith)
    have hlogT2_le : Real.log T2 ≤ L := Real.log_le_log (by linarith) hT2_leX
    have hloglogT2_le : Real.log (Real.log T2) ≤ Real.log L :=
      Real.log_le_log hlogT2_pos hlogT2_le
    have hloglogT2_pos : 0 < Real.log (Real.log T2) := by
      have : Real.exp 1 < 10 := by linarith [Real.exp_one_lt_d9]
      have h1 := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le this hT2_ge10)
      rw [Real.log_exp] at h1
      exact Real.log_pos h1
    have hphw := hPHW cv Y T2 T_L hY_ge10 hT2_ge10 hY_le_T2
      (fun t ht => (hS_bd t (Finset.mem_filter.mp ht).1).trans (le_max_left T Q_U))
      (fun t ht r hr hne => hS_sep t (Finset.mem_filter.mp ht).1 r (Finset.mem_filter.mp hr).1 hne)
    -- Show `|T_L| * exp (-c_phw log Y / D_T2) * (log T2)^k_phw ≤ 1`
    have hoff_le1 :
        (T_L.card : ℝ) *
          Real.exp (-c_phw * Real.log Y /
            ((Real.log T2) ^ ((2 : ℝ) / 3) * (Real.log (Real.log T2)) ^ ((1 : ℝ) / 3))) *
          (Real.log T2) ^ k_phw ≤ 1 := by
      have hDT2_le : (Real.log T2) ^ ((2 : ℝ) / 3) * (Real.log (Real.log T2)) ^ ((1 : ℝ) / 3) ≤
          L ^ ((2 : ℝ) / 3) * (Real.log L) ^ ((1 : ℝ) / 3) :=
        mul_le_mul (Real.rpow_le_rpow hlogT2_pos.le hlogT2_le (by norm_num))
          (Real.rpow_le_rpow hloglogT2_pos.le hloglogT2_le (by norm_num))
          (by positivity) (by positivity)
      have hdecay_ge :
          (c_phw / 2) * L ^ ((1 : ℝ) / 3 - δ) / (Real.log L) ^ ((1 : ℝ) / 3) ≤
            c_phw * Real.log Y /
              ((Real.log T2) ^ ((2 : ℝ) / 3) * (Real.log (Real.log T2)) ^ ((1 : ℝ) / 3)) := by
        have hlogY_pos : 0 < Real.log Y := Real.log_pos (by linarith)
        have h1 : (c_phw / 2) * L ^ (1 - δ) ≤ c_phw * Real.log Y := by nlinarith
        have h2 : (c_phw / 2) * L ^ (1 - δ) / (L ^ ((2 : ℝ) / 3) * (Real.log L) ^ ((1 : ℝ) / 3)) ≤
            c_phw * Real.log Y /
              ((Real.log T2) ^ ((2 : ℝ) / 3) * (Real.log (Real.log T2)) ^ ((1 : ℝ) / 3)) :=
          div_le_div₀ (by positivity) h1 (by positivity) hDT2_le
        have hpow : L ^ (1 - δ) / L ^ ((2 : ℝ) / 3) = L ^ ((1 : ℝ) / 3 - δ) := by
          rw [← Real.rpow_sub hLpos]; congr 1; ring
        have heq : (c_phw / 2) * L ^ (1 - δ) / (L ^ ((2 : ℝ) / 3) * (Real.log L) ^ ((1 : ℝ) / 3)) =
            (c_phw / 2) * L ^ ((1 : ℝ) / 3 - δ) / (Real.log L) ^ ((1 : ℝ) / 3) := by
          rw [← hpow]; ring
        linarith
      have hlogT2_pow : (Real.log T2) ^ k_phw ≤ Real.exp ((k_phw : ℝ) * Real.log L) := by
        calc (Real.log T2) ^ k_phw ≤ L ^ k_phw := pow_le_pow_left₀ hlogT2_pos.le hlogT2_le k_phw
          _ = Real.exp ((k_phw : ℝ) * Real.log L) := by
              rw [← Real.rpow_natCast, Real.rpow_def_of_pos hLpos, mul_comm]
      calc (T_L.card : ℝ) *
            Real.exp (-c_phw * Real.log Y /
              ((Real.log T2) ^ ((2 : ℝ) / 3) * (Real.log (Real.log T2)) ^ ((1 : ℝ) / 3))) *
            (Real.log T2) ^ k_phw
          ≤ Real.exp (L ^ ((1 : ℝ) / 10)) *
              Real.exp (-((c_phw / 2) * L ^ ((1 : ℝ) / 3 - δ) / (Real.log L) ^ ((1 : ℝ) / 3))) *
              Real.exp ((k_phw : ℝ) * Real.log L) := by
            have hexp_le :
                Real.exp (-c_phw * Real.log Y /
                  ((Real.log T2) ^ ((2 : ℝ) / 3) * (Real.log (Real.log T2)) ^ ((1 : ℝ) / 3))) ≤
                Real.exp (-((c_phw / 2) * L ^ ((1 : ℝ) / 3 - δ) / (Real.log L) ^ ((1 : ℝ) / 3))) := by
              refine Real.exp_le_exp.mpr ?_
              rw [neg_mul, neg_div]
              exact neg_le_neg hdecay_ge
            gcongr
        _ = Real.exp (L ^ ((1 : ℝ) / 10) + (k_phw : ℝ) * Real.log L -
              (c_phw / 2) * L ^ ((1 : ℝ) / 3 - δ) / (Real.log L) ^ ((1 : ℝ) / 3)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
        _ = 1 := Real.exp_zero
    -- Restrict the prime sum to `Y ≤ p < Y * exp (1 / H_U)` and apply `hBT`
    set I_short := (Finset.Icc 2 ⌊2 * Y⌋₊).filter
      (fun p => Nat.Prime p ∧ Y ≤ (p : ℝ) ∧ (p : ℝ) < Y * Real.exp (1 / H_U))
    have hprime_sum_le :
        (∑ p ∈ (Finset.Icc 2 ⌊2 * Y⌋₊).filter
              (fun p => Nat.Prime p ∧ Y ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * Y),
            ‖cv p‖ ^ 2 / ((p : ℝ) ^ 2 * Real.log (p : ℝ))) ≤
          ∑ p ∈ I_short, (1 : ℝ) / ((p : ℝ) ^ 2 * Real.log (p : ℝ)) := by
      have hexp_next : Real.exp (((v : ℝ) + 1) / H_U) = Y * Real.exp (1 / H_U) := by
        rw [show ((v : ℝ) + 1) / H_U = (v : ℝ) / H_U + 1 / H_U by ring, Real.exp_add]
      have hterm : ∀ p ∈ (Finset.Icc 2 ⌊2 * Y⌋₊).filter
            (fun p => Nat.Prime p ∧ Y ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * Y),
          ‖cv p‖ ^ 2 / ((p : ℝ) ^ 2 * Real.log (p : ℝ)) ≤
            if p ∈ I_short then (1 : ℝ) / ((p : ℝ) ^ 2 * Real.log (p : ℝ)) else 0 := by
        intro p hp
        have hp_mem := Finset.mem_filter.mp hp
        have hp_log_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_mem.2.1.one_lt.le)
        by_cases hlt : (p : ℝ) < Y * Real.exp (1 / H_U)
        · have hp_in : p ∈ I_short := Finset.mem_filter.mpr ⟨hp_mem.1, hp_mem.2.1, hp_mem.2.2.1, hlt⟩
          rw [if_pos hp_in]
          have hcv_sq : ‖cv p‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (hcv1 p hp_mem.2.1)
          exact div_le_div_of_nonneg_right hcv_sq (by positivity)
        · have hp_notin : p ∉ I_short := fun h => hlt (Finset.mem_filter.mp h).2.2.2
          rw [if_neg hp_notin]
          have hcv0 : cv p = 0 := by
            dsimp only [cv]; rw [if_neg (by rw [hexp_next]; intro h; exact hlt h.2.2)]
          rw [hcv0, norm_zero, zero_pow (by norm_num), zero_div]
      calc _ ≤ ∑ p ∈ (Finset.Icc 2 ⌊2 * Y⌋₊).filter
              (fun p => Nat.Prime p ∧ Y ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * Y),
            (if p ∈ I_short then (1 : ℝ) / ((p : ℝ) ^ 2 * Real.log (p : ℝ)) else 0) :=
            Finset.sum_le_sum hterm
        _ ≤ ∑ p ∈ I_short, (1 : ℝ) / ((p : ℝ) ^ 2 * Real.log (p : ℝ)) := by
            rw [← Finset.sum_filter]
            refine Finset.sum_le_sum_of_subset_of_nonneg
              (fun p hp => (Finset.mem_filter.mp hp).2) (fun p hp _ => ?_)
            have hp_prime := (Finset.mem_filter.mp hp).2.1
            have : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_prime.one_lt.le)
            positivity
    have hbt := hBT H_U Y hH_ge2 hY_ge4H
    have hlogYH_ge : (1 / 2 : ℝ) * L ^ (1 - δ) ≤ Real.log (Y / H_U) := by
      have h1 : P_U / (2 * H_U) ≤ Y / H_U := by
        rw [show P_U / (2 * H_U) = (P_U / 2) / H_U by ring]
        exact div_le_div_of_nonneg_right hY_lo hHUpos.le
      exact hlog_PU_div_2H.trans (Real.log_le_log (by positivity) h1)
    have hrewrite :
        (∑ t ∈ T_L, ‖mrQPoly cU P_U Q_U (v : ℝ) H_U ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) =
        ∑ t ∈ T_L, ‖mrPrimeDyadicPoly cv Y t‖ ^ 2 :=
      Finset.sum_congr rfl fun t _ => by
        rw [mrQPoly_eq_mrPrimeDyadicPoly cU P_U Q_U (v : ℝ) H_U t hH_ge2]
    rw [hrewrite]
    have hcoeff_2Y :
        Y + (T_L.card : ℝ) * Y *
          Real.exp (-c_phw * Real.log Y /
            ((Real.log T2) ^ ((2 : ℝ) / 3) * (Real.log (Real.log T2)) ^ ((1 : ℝ) / 3))) *
          (Real.log T2) ^ k_phw ≤ 2 * Y := by
      have h1 : (T_L.card : ℝ) * Y *
          Real.exp (-c_phw * Real.log Y /
            ((Real.log T2) ^ ((2 : ℝ) / 3) * (Real.log (Real.log T2)) ^ ((1 : ℝ) / 3))) *
          (Real.log T2) ^ k_phw =
          Y * ((T_L.card : ℝ) *
            Real.exp (-c_phw * Real.log Y /
              ((Real.log T2) ^ ((2 : ℝ) / 3) * (Real.log (Real.log T2)) ^ ((1 : ℝ) / 3))) *
            (Real.log T2) ^ k_phw) := by ring
      rw [h1]
      have hY_nn : 0 ≤ Y := by linarith only [hY_ge10]
      have h2 := mul_le_mul_of_nonneg_left hoff_le1 hY_nn
      linarith only [h2]
    calc ∑ t ∈ T_L, ‖mrPrimeDyadicPoly cv Y t‖ ^ 2
        ≤ C_phw * (2 * Y) * ∑ p ∈ I_short, (1 : ℝ) / ((p : ℝ) ^ 2 * Real.log (p : ℝ)) := by
          refine hphw.trans ?_
          refine mul_le_mul (mul_le_mul_of_nonneg_left hcoeff_2Y hC_phw_pos.le) hprime_sum_le
            (Finset.sum_nonneg fun p hp => ?_) (by positivity)
          have hp_prime := (Finset.mem_filter.mp hp).2.1
          have : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_prime.one_lt.le)
          positivity
      _ = 2 * C_phw * (Y * ∑ p ∈ I_short, (1 : ℝ) / ((p : ℝ) ^ 2 * Real.log (p : ℝ))) := by ring
      _ ≤ 2 * C_phw * (C_bt / (H_U * (Real.log (Y / H_U)) ^ 2)) :=
          mul_le_mul_of_nonneg_left hbt (by positivity)
      _ ≤ 2 * C_phw * (C_bt / (H_U * ((1 / 2 : ℝ) * L ^ (1 - δ)) ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine div_le_div_of_nonneg_left hC_bt_pos.le (by positivity) ?_
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlogYH_ge 2) hHUpos.le
      _ = 8 * C_phw * C_bt / (H_U * (L ^ (1 - δ)) ^ 2) := by
          field_simp [hHUpos.ne', (Real.rpow_pos_of_pos hLpos (1 - δ)).ne']; ring
  -- Pointwise `‖R_v‖` bound on `T_L`: second term ≤ first term
  have hR_clean : ∀ t ∈ S,
      ‖mrRPoly bU P_U Q_U (v : ℝ) H_U X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        2 * C_R * C_2J * L ^ ((1 : ℝ) / 10000) *
          ((L / Real.log L) / (L ^ ρ * L ^ (1 - δ))) := by
    intro t ht
    have hr := hR_pt t ht
    rw [hlogQU, hlogPU] at hr
    have hlogX'_ge : L / 2 ≤ Real.log X' := by
      have h1 := Real.log_le_log (Real.sqrt_pos.mpr hXpos) hX'_ge_sqrt
      rwa [Real.log_sqrt hXpos.le] at h1
    have hu_ge : (1 / 2 : ℝ) * Real.log L ≤ Real.log X' / (L / Real.log L) := by
      calc (1 / 2 : ℝ) * Real.log L = (L / 2) / (L / Real.log L) := by
            field_simp [hLpos.ne', hlogLpos.ne']; ring
        _ ≤ Real.log X' / (L / Real.log L) := div_le_div_of_nonneg_right hlogX'_ge (by positivity)
    have hlog_u_ge12 : 12 ≤ Real.log (Real.log X' / (L / Real.log L)) :=
      hloglog_big.trans (Real.log_le_log (by positivity) hu_ge)
    have h2nd_le_1st :
        L * Real.exp (-(Real.log X' / (3 * (L / Real.log L))) *
            Real.log (Real.log X' / (L / Real.log L))) ≤
          (L / Real.log L) / (L ^ ρ * L ^ (1 - δ)) := by
      have hexp_le : Real.exp (-(Real.log X' / (3 * (L / Real.log L))) *
            Real.log (Real.log X' / (L / Real.log L))) ≤ L ^ (-(2 : ℝ)) := by
        rw [Real.rpow_def_of_pos hLpos]
        refine Real.exp_le_exp.mpr ?_
        have h1 : 2 * Real.log L ≤ (Real.log X' / (3 * (L / Real.log L))) *
            Real.log (Real.log X' / (L / Real.log L)) := by
          have ha : (1 / 6 : ℝ) * Real.log L ≤ Real.log X' / (3 * (L / Real.log L)) := by
            have : Real.log X' / (3 * (L / Real.log L)) = (Real.log X' / (L / Real.log L)) / 3 := by ring
            rw [this]; linarith only [hu_ge]
          calc 2 * Real.log L = ((1 / 6 : ℝ) * Real.log L) * 12 := by ring
            _ ≤ (Real.log X' / (3 * (L / Real.log L))) *
                  Real.log (Real.log X' / (L / Real.log L)) :=
                mul_le_mul ha hlog_u_ge12 (by norm_num) (by linarith only [ha, hlogLpos])
        linarith only [h1]
      have hLHS_le : L * L ^ (-(2 : ℝ)) = L ^ (-(1 : ℝ)) := by
        nth_rw 1 [← Real.rpow_one L]
        rw [← Real.rpow_add hLpos]; congr 1; norm_num
      have hρ_le : ρ ≤ 1 / 6 := by
        dsimp only [ρ]
        have hpi_pos : 0 < 1 / (3 * Real.pi) := by positivity
        linarith only [hpi_pos]
      have hRHS_ge : L ^ (-(1 : ℝ)) ≤ (L / Real.log L) / (L ^ ρ * L ^ (1 - δ)) := by
        have hlogL_le : Real.log L ≤ L ^ ((2 : ℝ) / 3) := by
          have h1 : Real.log (L ^ ((1 : ℝ) / 3)) ≤ L ^ ((1 : ℝ) / 3) - 1 :=
            Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hLpos _)
          rw [Real.log_rpow hLpos] at h1
          have h3_le : (3 : ℝ) ≤ L ^ ((1 : ℝ) / 3) := by
            have h27 : (3 : ℝ) ^ (3 : ℕ) ≤ (L ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) := by
              rw [← Real.rpow_natCast (L ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul hLpos.le]
              norm_num; linarith only [hL100]
            exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h27
          have hmul : 3 * L ^ ((1 : ℝ) / 3) ≤ L ^ ((2 : ℝ) / 3) := by
            calc 3 * L ^ ((1 : ℝ) / 3) ≤ L ^ ((1 : ℝ) / 3) * L ^ ((1 : ℝ) / 3) :=
                  mul_le_mul_of_nonneg_right h3_le (by positivity)
              _ = L ^ ((2 : ℝ) / 3) := by rw [← Real.rpow_add hLpos]; congr 1; norm_num
          linarith only [h1, hmul]
        have h1 : L ^ (-(1 : ℝ)) ≤ L ^ ((1 : ℝ) / 3) / (L ^ ((1 : ℝ) / 6) * L ^ (1 - δ)) := by
          rw [← Real.rpow_add hLpos, ← Real.rpow_sub hLpos]
          refine Real.rpow_le_rpow_of_exponent_le (by linarith only [hL100]) ?_
          dsimp only [δ]; norm_num
        have h2 : L ^ ((1 : ℝ) / 3) / (L ^ ((1 : ℝ) / 6) * L ^ (1 - δ)) ≤
            (L / Real.log L) / (L ^ ρ * L ^ (1 - δ)) := by
          refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
          · have : L ^ ((1 : ℝ) / 3) = L / L ^ ((2 : ℝ) / 3) := by
              nth_rw 2 [← Real.rpow_one L]
              rw [← Real.rpow_sub hLpos]; congr 1; norm_num
            rw [this]
            exact div_le_div_of_nonneg_left hLpos.le hlogLpos hlogL_le
          · exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le (by linarith only [hL100]) hρ_le) (by positivity)
        exact h1.trans h2
      calc L * Real.exp (-(Real.log X' / (3 * (L / Real.log L))) *
              Real.log (Real.log X' / (L / Real.log L)))
          ≤ L * L ^ (-(2 : ℝ)) := mul_le_mul_of_nonneg_left hexp_le hLpos.le
        _ = L ^ (-(1 : ℝ)) := hLHS_le
        _ ≤ (L / Real.log L) / (L ^ ρ * L ^ (1 - δ)) := hRHS_ge
    calc ‖mrRPoly bU P_U Q_U (v : ℝ) H_U X ((1 : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ C_R * (2 : ℝ) ^ J * (2 * ((L / Real.log L) / (L ^ ρ * L ^ (1 - δ)))) := by
          refine hr.trans (mul_le_mul_of_nonneg_left (by linarith only [h2nd_le_1st]) (by positivity))
      _ ≤ C_R * (C_2J * L ^ ((1 : ℝ) / 10000)) *
            (2 * ((L / Real.log L) / (L ^ ρ * L ^ (1 - δ)))) := by
          gcongr
      _ = 2 * C_R * C_2J * L ^ ((1 : ℝ) / 10000) *
            ((L / Real.log L) / (L ^ ρ * L ^ (1 - δ))) := by ring
  -- Combine `T_L` bound
  have hTL_bound :
      (∑ t ∈ T_L, ‖mrQPoly cU P_U Q_U (v : ℝ) H_U ((1 : ℂ) + (t : ℂ) * Complex.I) *
          mrRPoly bU P_U Q_U (v : ℝ) H_U X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) ≤
        32 * C_phw * C_bt * C_R ^ 2 * C_2J ^ 2 *
          (L / Real.log L) ^ 2 / (H_U * (L ^ (1 - δ)) ^ 4) *
          L ^ ((2 : ℝ) / 10000 - 2 * ρ) := by
    set B_R : ℝ := 2 * C_R * C_2J * L ^ ((1 : ℝ) / 10000) *
      ((L / Real.log L) / (L ^ ρ * L ^ (1 - δ)))
    have hBR_sq : B_R ^ 2 =
        4 * C_R ^ 2 * C_2J ^ 2 * (L / Real.log L) ^ 2 / (L ^ (1 - δ)) ^ 2 *
          L ^ ((2 : ℝ) / 10000 - 2 * ρ) := by
      have h1 : (L ^ ((1 : ℝ) / 10000)) ^ 2 = L ^ ((2 : ℝ) / 10000) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; congr 1; norm_num
      have h2 : (L ^ ρ) ^ 2 = L ^ (2 * ρ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; congr 1; ring
      have h3 : L ^ ((2 : ℝ) / 10000) / L ^ (2 * ρ) = L ^ ((2 : ℝ) / 10000 - 2 * ρ) :=
        (Real.rpow_sub hLpos _ _).symm
      dsimp only [B_R]
      rw [mul_pow, mul_pow, mul_pow, mul_pow, div_pow, mul_pow, h1, h2]
      rw [← h3]
      field_simp [(Real.rpow_pos_of_pos hLpos (2 * ρ)).ne',
        (Real.rpow_pos_of_pos hLpos (1 - δ)).ne']
      ring
    calc ∑ t ∈ T_L, ‖mrQPoly cU P_U Q_U (v : ℝ) H_U ((1 : ℂ) + (t : ℂ) * Complex.I) *
            mrRPoly bU P_U Q_U (v : ℝ) H_U X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2
        ≤ ∑ t ∈ T_L, ‖mrQPoly cU P_U Q_U (v : ℝ) H_U ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 *
            B_R ^ 2 := by
          refine Finset.sum_le_sum fun t ht => ?_
          rw [norm_mul, mul_pow]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (hR_clean t (Finset.mem_filter.mp ht).1) 2)
            (sq_nonneg _)
      _ = (∑ t ∈ T_L, ‖mrQPoly cU P_U Q_U (v : ℝ) H_U ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) *
            B_R ^ 2 := by rw [← Finset.sum_mul]
      _ ≤ (8 * C_phw * C_bt / (H_U * (L ^ (1 - δ)) ^ 2)) * B_R ^ 2 :=
          mul_le_mul_of_nonneg_right hQ_sum_TL (sq_nonneg _)
      _ = 32 * C_phw * C_bt * C_R ^ 2 * C_2J ^ 2 *
            (L / Real.log L) ^ 2 / (H_U * (L ^ (1 - δ)) ^ 4) *
            L ^ ((2 : ℝ) / 10000 - 2 * ρ) := by
          rw [hBR_sq]
          field_simp [hHUpos.ne', (Real.rpow_pos_of_pos hLpos (1 - δ)).ne']
          ring
  rw [hsplit_S]
  exact add_le_add hTS_bound hTL_bound

/-! ## Step 4: Asymptotic threshold for `L = log X` -/

private lemma exists_L0_section83
    {η c_phw C_plv : ℝ} {k_phw : ℕ}
    (hη0 : 0 < η) (hc_phw : 0 < c_phw) (hC_plv : 0 < C_plv) :
    ∃ L₀ : ℝ, 100 ≤ L₀ ∧
      ∀ L : ℝ, L₀ ≤ L →
        10 ≤ Real.log L ∧
        12 ≤ Real.log ((1 / 2 : ℝ) * Real.log L) ∧
        Real.sqrt L + 1 ≤ L ^ (1 - (201 : ℝ) / 10000) ∧
        L ^ (1 - (201 : ℝ) / 10000) ≤ L / Real.log L ∧
        L / Real.log L ≤ L / 2 ∧
        1 / Real.log L ≤ η ∧
        2 ≤ L ^ ((1 : ℝ) / 50) ∧
        10 ≤ Real.exp (L ^ (1 - (201 : ℝ) / 10000)) / 2 ∧
        4 * L ^ ((1 : ℝ) / 50) ≤ Real.exp (L ^ (1 - (201 : ℝ) / 10000)) / 2 ∧
        (1 / 2 : ℝ) * L ^ (1 - (201 : ℝ) / 10000) ≤
          Real.log (Real.exp (L ^ (1 - (201 : ℝ) / 10000)) / (2 * L ^ ((1 : ℝ) / 50))) ∧
        1 / Real.exp (L ^ (1 - (201 : ℝ) / 10000)) ≤ L ^ (-(1 / 50 : ℝ)) ∧
        Real.exp (L / Real.log L) / Real.exp L ≤ L ^ (-(1 / 50 : ℝ)) ∧
        L ^ (1 - (201 : ℝ) / 10000) / (L / Real.log L) ≤ L ^ (-(1 / 50 : ℝ)) ∧
        Real.log C_plv + 200 * Real.log L +
            404 * L ^ ((201 : ℝ) / 10000) * Real.log L ≤ L ^ ((1 : ℝ) / 10) ∧
        L ^ ((1 : ℝ) / 10) + (k_phw : ℝ) * Real.log L ≤
          (c_phw / 2) * L ^ ((1 : ℝ) / 3 - (201 : ℝ) / 10000) / (Real.log L) ^ ((1 : ℝ) / 3) := by
  set δ : ℝ := (201 : ℝ) / 10000
  have hlog_o : ∀ α : ℝ, 0 < α → ∀ᶠ L : ℝ in atTop, Real.log L ≤ L ^ α := by
    intro α hα
    have h := (isLittleO_log_rpow_atTop hα).eventuallyLE
    filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with L hL hL1
    have hnn : 0 ≤ Real.log L := Real.log_nonneg hL1.le
    have hpos : 0 < L ^ α := Real.rpow_pos_of_pos (show (0 : ℝ) < L by linarith) α
    simpa [Real.norm_eq_abs, abs_of_nonneg hnn, abs_of_pos hpos] using hL
  have hrpow_big : ∀ (α M : ℝ), 0 < α → ∀ᶠ L : ℝ in atTop, M ≤ L ^ α := by
    intro α M hα
    exact (tendsto_rpow_atTop hα).eventually (eventually_ge_atTop M)
  have hlog_big : ∀ M : ℝ, ∀ᶠ L : ℝ in atTop, M ≤ Real.log L := fun M =>
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop M)
  have h1 : ∀ᶠ L : ℝ in atTop, 100 ≤ L := eventually_ge_atTop 100
  have h2 : ∀ᶠ L : ℝ in atTop, 10 ≤ Real.log L := hlog_big 10
  have h3 : ∀ᶠ L : ℝ in atTop, 2 * Real.exp 12 ≤ Real.log L := hlog_big (2 * Real.exp 12)
  have h4 : ∀ᶠ L : ℝ in atTop, 1 / η ≤ Real.log L := hlog_big (1 / η)
  have h5 : ∀ᶠ L : ℝ in atTop, Real.log L ≤ L ^ ((1 : ℝ) / 10000) := hlog_o (1 / 10000) (by norm_num)
  have h6 : ∀ᶠ L : ℝ in atTop, (2 : ℝ) ≤ L ^ ((1 : ℝ) / 50) := hrpow_big (1 / 50) 2 (by norm_num)
  have h7 : ∀ᶠ L : ℝ in atTop, (1000 : ℝ) ≤ L ^ ((1 : ℝ) / 20) := hrpow_big (1 / 20) 1000 (by norm_num)
  have h8 : ∀ᶠ L : ℝ in atTop, |Real.log C_plv| + 1 ≤ L ^ ((1 : ℝ) / 20) :=
    hrpow_big (1 / 20) (|Real.log C_plv| + 1) (by norm_num)
  have h9 : ∀ᶠ L : ℝ in atTop, (2 / c_phw) * ((k_phw : ℝ) + 2) ≤ L ^ ((1 : ℝ) / 10) :=
    hrpow_big (1 / 10) ((2 / c_phw) * ((k_phw : ℝ) + 2)) (by positivity)
  have hall := h1.and (h2.and (h3.and (h4.and (h5.and (h6.and (h7.and (h8.and h9)))))))
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp hall
  refine ⟨max L₀ 100, le_max_right _ _, fun L hL => ?_⟩
  obtain ⟨hL100, hlog10, hlog_e12, hlog_η, hlog_small, hH2, hL20_1000, hL20_C, hL10_k⟩ :=
    hL₀ L (le_trans (le_max_left _ _) hL)
  have hLpos : 0 < L := by linarith only [hL100]
  have hLgt1 : 1 ≤ L := by linarith only [hL100]
  have hlogLpos : 0 < Real.log L := by linarith only [hlog10]
  have hL_1d_ge100 : 100 ≤ L ^ (1 - δ) := by
    have hle : L ^ ((1 : ℝ) / 20) ≤ L ^ (1 - δ) :=
      Real.rpow_le_rpow_of_exponent_le hLgt1 (by dsimp only [δ]; norm_num)
    exact le_trans (by norm_num : (100 : ℝ) ≤ 1000) (hL20_1000.trans hle)
  have hsqrt_le : Real.sqrt L + 1 ≤ L ^ (1 - δ) := by
    rw [Real.sqrt_eq_rpow]
    have h1 : L ^ ((1 : ℝ) / 2) * L ^ ((1 : ℝ) / 20) ≤ L ^ (1 - δ) := by
      rw [← Real.rpow_add hLpos]
      exact Real.rpow_le_rpow_of_exponent_le hLgt1 (by dsimp only [δ]; norm_num)
    have h2 : L ^ ((1 : ℝ) / 2) ≥ 1 := Real.one_le_rpow hLgt1 (by norm_num)
    nlinarith only [h1, h2, hL20_1000]
  have hPU_le_QU : L ^ (1 - δ) ≤ L / Real.log L := by
    rw [le_div_iff₀ hlogLpos]
    calc L ^ (1 - δ) * Real.log L ≤ L ^ (1 - δ) * L ^ ((1 : ℝ) / 10000) :=
          mul_le_mul_of_nonneg_left hlog_small (by positivity)
      _ = L ^ (1 - δ + (1 : ℝ) / 10000) := (Real.rpow_add hLpos _ _).symm
      _ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hLgt1 (by dsimp only [δ]; norm_num)
      _ = L := Real.rpow_one L
  have hlog_ratio : L ^ (1 - δ) / (L / Real.log L) ≤ L ^ (-(1 / 50 : ℝ)) := by
    have h1 : L ^ (1 - δ) / (L / Real.log L) = L ^ (-δ) * Real.log L := by
      have : L ^ (1 - δ) / L = L ^ (-δ) := by
        nth_rw 2 [← Real.rpow_one L]
        rw [← Real.rpow_sub hLpos]; congr 1; ring
      rw [div_div_eq_mul_div, mul_div_right_comm, this]
    rw [h1]
    calc L ^ (-δ) * Real.log L ≤ L ^ (-δ) * L ^ ((1 : ℝ) / 10000) :=
          mul_le_mul_of_nonneg_left hlog_small (by positivity)
      _ = L ^ (-δ + (1 : ℝ) / 10000) := (Real.rpow_add hLpos _ _).symm
      _ = L ^ (-(1 / 50 : ℝ)) := by congr 1; dsimp only [δ]; norm_num
  have hL1d_ge1000 : 1000 ≤ L ^ (1 - δ) :=
    hL20_1000.trans (Real.rpow_le_rpow_of_exponent_le hLgt1 (by dsimp only [δ]; norm_num))
  have hlog_2HU : Real.log (2 * L ^ ((1 : ℝ) / 50)) ≤ (1 / 2 : ℝ) * L ^ (1 - δ) := by
    have h1 : Real.log (2 * L ^ ((1 : ℝ) / 50)) = Real.log 2 + (1 / 50 : ℝ) * Real.log L := by
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hLpos _).ne', Real.log_rpow hLpos]
    have h2 : Real.log 2 ≤ 1 := by
      linarith only [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    have h3 : Real.log L ≤ L ^ (1 - δ) :=
      hlog_small.trans (Real.rpow_le_rpow_of_exponent_le hLgt1 (by dsimp only [δ]; norm_num))
    rw [h1]
    calc Real.log 2 + (1 / 50 : ℝ) * Real.log L
        ≤ 1 + (1 / 50 : ℝ) * L ^ (1 - δ) := by
          exact add_le_add h2 (mul_le_mul_of_nonneg_left h3 (by norm_num))
      _ ≤ (1 / 2 : ℝ) * L ^ (1 - δ) := by
          have : (1 : ℝ) ≤ (24 / 50 : ℝ) * L ^ (1 - δ) := by
            calc (1 : ℝ) ≤ (24 / 50 : ℝ) * 1000 := by norm_num
              _ ≤ (24 / 50 : ℝ) * L ^ (1 - δ) := mul_le_mul_of_nonneg_left hL1d_ge1000 (by norm_num)
          linarith only [this]
  have h4H_le : 4 * L ^ ((1 : ℝ) / 50) ≤ Real.exp (L ^ (1 - δ)) / 2 := by
    have h1 : 8 * L ^ ((1 : ℝ) / 50) ≤ Real.exp (L ^ (1 - δ)) := by
      have hlin : L ^ (1 - δ) ≤ Real.exp (L ^ (1 - δ)) := by
        have := Real.add_one_le_exp (L ^ (1 - δ))
        linarith only [this]
      have hpow : L ^ ((1 : ℝ) / 50) * L ^ ((1 : ℝ) / 20) ≤ L ^ (1 - δ) := by
        rw [← Real.rpow_add hLpos]
        exact Real.rpow_le_rpow_of_exponent_le hLgt1 (by dsimp only [δ]; norm_num)
      have h8 : 8 * L ^ ((1 : ℝ) / 50) ≤ L ^ ((1 : ℝ) / 50) * L ^ ((1 : ℝ) / 20) := by
        calc 8 * L ^ ((1 : ℝ) / 50) = L ^ ((1 : ℝ) / 50) * 8 := by ring
          _ ≤ L ^ ((1 : ℝ) / 50) * L ^ ((1 : ℝ) / 20) :=
              mul_le_mul_of_nonneg_left (by linarith only [hL20_1000]) (by linarith only [hH2])
      exact (h8.trans hpow).trans hlin
    linarith only [h1]
  have hTL_ineq : Real.log C_plv + 200 * Real.log L + 404 * L ^ δ * Real.log L ≤
      L ^ ((1 : ℝ) / 10) := by
    have hc : Real.log C_plv ≤ L ^ ((1 : ℝ) / 20) := (le_abs_self _).trans (by linarith only [hL20_C])
    have h200 : 200 * Real.log L ≤ L ^ ((1 : ℝ) / 20) * L ^ ((1 : ℝ) / 10000) := by
      have : (200 : ℝ) ≤ L ^ ((1 : ℝ) / 20) := by linarith only [hL20_1000]
      exact mul_le_mul this hlog_small hlogLpos.le (by positivity)
    have h404 : 404 * L ^ δ * Real.log L ≤
        L ^ ((1 : ℝ) / 20) * L ^ δ * L ^ ((1 : ℝ) / 10000) := by
      have : (404 : ℝ) ≤ L ^ ((1 : ℝ) / 20) := by linarith only [hL20_1000]
      exact mul_le_mul (mul_le_mul_of_nonneg_right this (by positivity)) hlog_small hlogLpos.le (by positivity)
    have ha : L ^ ((1 : ℝ) / 20) ≤ (1 / 4 : ℝ) * L ^ ((1 : ℝ) / 10) := by
      have hmul : L ^ ((1 : ℝ) / 20) * L ^ ((1 : ℝ) / 20) = L ^ ((1 : ℝ) / 10) := by
        rw [← Real.rpow_add hLpos]; congr 1; norm_num
      nlinarith only [hmul, hL20_1000]
    have hb : L ^ ((1 : ℝ) / 20) * L ^ ((1 : ℝ) / 10000) ≤ (1 / 4 : ℝ) * L ^ ((1 : ℝ) / 10) := by
      rw [← Real.rpow_add hLpos]
      have h1 : L ^ ((1 : ℝ) / 20 + (1 : ℝ) / 10000) * L ^ ((1 : ℝ) / 20 - (1 : ℝ) / 10000) =
          L ^ ((1 : ℝ) / 10) := by rw [← Real.rpow_add hLpos]; congr 1; norm_num
      have h2 : (4 : ℝ) ≤ L ^ ((1 : ℝ) / 20 - (1 : ℝ) / 10000) := by
        have h4 : (2 : ℝ) * 2 ≤ L ^ ((1 : ℝ) / 50) * L ^ ((1 : ℝ) / 50) :=
          mul_le_mul hH2 hH2 (by norm_num) (by positivity)
        have h4b : L ^ ((1 : ℝ) / 50) * L ^ ((1 : ℝ) / 50) ≤ L ^ ((1 : ℝ) / 20 - (1 : ℝ) / 10000) := by
          rw [← Real.rpow_add hLpos]
          exact Real.rpow_le_rpow_of_exponent_le hLgt1 (by norm_num)
        linarith only [h4, h4b]
      nlinarith only [h1, h2, Real.rpow_pos_of_pos hLpos ((1 : ℝ) / 20 + (1 : ℝ) / 10000)]
    have hc2 : L ^ ((1 : ℝ) / 20) * L ^ δ * L ^ ((1 : ℝ) / 10000) ≤ (1 / 2 : ℝ) * L ^ ((1 : ℝ) / 10) := by
      rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
      have h1 : L ^ ((1 : ℝ) / 20 + δ + (1 : ℝ) / 10000) * L ^ ((1 : ℝ) / 50) ≤ L ^ ((1 : ℝ) / 10) := by
        rw [← Real.rpow_add hLpos]
        exact Real.rpow_le_rpow_of_exponent_le hLgt1 (by dsimp only [δ]; norm_num)
      have hpos_base : 0 < L ^ ((1 : ℝ) / 20 + δ + (1 : ℝ) / 10000) :=
        Real.rpow_pos_of_pos hLpos _
      have h2 : 2 * L ^ ((1 : ℝ) / 20 + δ + (1 : ℝ) / 10000) ≤
          L ^ ((1 : ℝ) / 20 + δ + (1 : ℝ) / 10000) * L ^ ((1 : ℝ) / 50) := by
        nlinarith only [hH2, hpos_base]
      linarith only [h1, h2]
    linarith only [hc, h200, h404, ha, hb, hc2]
  have hPHW_ineq : L ^ ((1 : ℝ) / 10) + (k_phw : ℝ) * Real.log L ≤
      (c_phw / 2) * L ^ ((1 : ℝ) / 3 - δ) / (Real.log L) ^ ((1 : ℝ) / 3) := by
    have hlog_le_L10 : Real.log L ≤ L ^ ((1 : ℝ) / 10) :=
      hlog_small.trans (Real.rpow_le_rpow_of_exponent_le hLgt1 (by norm_num))
    have hLHS : L ^ ((1 : ℝ) / 10) + (k_phw : ℝ) * Real.log L ≤ ((k_phw : ℝ) + 2) * L ^ ((1 : ℝ) / 10) := by
      have hkmul : (k_phw : ℝ) * Real.log L ≤ (k_phw : ℝ) * L ^ ((1 : ℝ) / 10) :=
        mul_le_mul_of_nonneg_left hlog_le_L10 (Nat.cast_nonneg k_phw)
      nlinarith only [hkmul, Real.rpow_pos_of_pos hLpos ((1 : ℝ) / 10)]
    have hlog13 : (Real.log L) ^ ((1 : ℝ) / 3) ≤ L ^ ((1 : ℝ) / 10000) := by
      calc (Real.log L) ^ ((1 : ℝ) / 3) ≤ (Real.log L) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith only [hlog10]) (by norm_num)
        _ = Real.log L := Real.rpow_one _
        _ ≤ L ^ ((1 : ℝ) / 10000) := hlog_small
    have hpow_ge : L ^ ((1 : ℝ) / 10) * L ^ ((1 : ℝ) / 10) * L ^ ((1 : ℝ) / 10000) ≤
        L ^ ((1 : ℝ) / 3 - δ) := by
      rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
      exact Real.rpow_le_rpow_of_exponent_le hLgt1 (by dsimp only [δ]; norm_num)
    have h1 : ((k_phw : ℝ) + 2) * L ^ ((1 : ℝ) / 10) * (Real.log L) ^ ((1 : ℝ) / 3) ≤
        (c_phw / 2) * L ^ ((1 : ℝ) / 3 - δ) := by
      have hk_le : ((k_phw : ℝ) + 2) ≤ (c_phw / 2) * L ^ ((1 : ℝ) / 10) := by
        have hm := mul_le_mul_of_nonneg_left hL10_k (show 0 ≤ c_phw / 2 by positivity)
        have hl : c_phw / 2 * (2 / c_phw * ((k_phw : ℝ) + 2)) = (k_phw : ℝ) + 2 := by
          field_simp [hc_phw.ne']; ring
        linarith only [hm, hl]
      calc ((k_phw : ℝ) + 2) * L ^ ((1 : ℝ) / 10) * (Real.log L) ^ ((1 : ℝ) / 3)
          ≤ ((c_phw / 2) * L ^ ((1 : ℝ) / 10)) * L ^ ((1 : ℝ) / 10) * L ^ ((1 : ℝ) / 10000) := by
            gcongr
        _ = (c_phw / 2) * (L ^ ((1 : ℝ) / 10) * L ^ ((1 : ℝ) / 10) * L ^ ((1 : ℝ) / 10000)) := by ring
        _ ≤ (c_phw / 2) * L ^ ((1 : ℝ) / 3 - δ) := mul_le_mul_of_nonneg_left hpow_ge (by positivity)
    exact hLHS.trans ((le_div_iff₀ (Real.rpow_pos_of_pos hlogLpos _)).mpr h1)
  refine ⟨hlog10, ?_, hsqrt_le, hPU_le_QU, ?_, ?_, hH2, ?_, h4H_le, ?_, ?_, ?_, hlog_ratio,
    hTL_ineq, hPHW_ineq⟩
  · have := Real.log_le_log (Real.exp_pos 12) (by linarith only [hlog_e12] : Real.exp 12 ≤ (1 / 2 : ℝ) * Real.log L)
    rwa [Real.log_exp] at this
  · exact div_le_div_of_nonneg_left hLpos.le (by norm_num) (by linarith only [hlog10])
  · rw [div_le_iff₀ hlogLpos]
    have hm := mul_le_mul_of_nonneg_left hlog_η hη0.le
    have hl : η * (1 / η) = 1 := by field_simp [hη0.ne']
    linarith only [hm, hl]
  · change 10 ≤ Real.exp (L ^ (1 - δ)) / 2
    have h1 : (20 : ℝ) ≤ Real.exp (L ^ (1 - δ)) :=
      (le_trans (by norm_num : (20 : ℝ) ≤ 1000 + 1) (add_le_add_right hL1d_ge1000 1)).trans
        (Real.add_one_le_exp (L ^ (1 - δ)))
    exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by rw [show (10 : ℝ) * 2 = 20 by norm_num]; exact h1)
  · change (1 / 2 : ℝ) * L ^ (1 - δ) ≤
      Real.log (Real.exp (L ^ (1 - δ)) / (2 * L ^ ((1 : ℝ) / 50)))
    rw [Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp]
    linarith only [hlog_2HU]
  · change 1 / Real.exp (L ^ (1 - δ)) ≤ L ^ (-(1 / 50 : ℝ))
    rw [Real.rpow_neg hLpos.le, ← one_div]
    rw [one_div_le_one_div (Real.exp_pos _) (Real.rpow_pos_of_pos hLpos _)]
    have h1 : L ^ ((1 : ℝ) / 50) ≤ L ^ (1 - δ) :=
      Real.rpow_le_rpow_of_exponent_le hLgt1 (by dsimp only [δ]; norm_num)
    exact (h1.trans (le_add_of_nonneg_right zero_le_one)).trans (Real.add_one_le_exp (L ^ (1 - δ)))
  · rw [← Real.exp_sub, show L / Real.log L - L = -(L - L / Real.log L) by ring,
      Real.exp_neg, ← one_div, Real.rpow_neg hLpos.le, ← one_div]
    rw [one_div_le_one_div (Real.exp_pos _) (Real.rpow_pos_of_pos hLpos _)]
    have h1 : L / 2 ≤ L - L / Real.log L := by
      have hdiv : L / Real.log L ≤ L / 2 :=
        div_le_div_of_nonneg_left hLpos.le (by norm_num) (by linarith only [hlog10])
      linarith only [hdiv]
    have h2 : L ^ ((1 : ℝ) / 50) ≤ L / 2 := by
      have hsq : L ^ ((1 : ℝ) / 50) * L ^ ((1 : ℝ) / 50) ≤ L := by
        rw [← Real.rpow_add hLpos]
        exact (Real.rpow_le_rpow_of_exponent_le hLgt1 (by norm_num)).trans (Real.rpow_one L).le
      nlinarith only [hsq, hH2]
    linarith only [h1, h2, Real.add_one_le_exp (L - L / Real.log L)]

/-! ## Step 5: Main Theorem (`high_freq_u_bound`, card `M02D7G2`) -/

set_option maxHeartbeats 1600000 in
/-- **MR §8.3 (`M02D7G2`)**: Mean-square bound on the exceptional set `U ∩ T₁`. -/
theorem high_freq_u_bound :
    DirichletLargeValueStatement →
    PrimeLargeValueStatement →
    (∃ C : ℝ, 0 < C ∧
      ∀ (H P Q X T : ℝ) (a b c : ℕ → ℂ),
        1 ≤ H → 1 ≤ P → P ≤ Q → Q ≤ X → 1 ≤ T → 1 ≤ X →
        (∀ n, ‖a n‖ ≤ 1) → (∀ n, ‖b n‖ ≤ 1) → (∀ n, ‖c n‖ ≤ 1) →
        (∀ (m p : ℕ), p.Prime → P ≤ (p : ℝ) → (p : ℝ) ≤ Q → ¬ p ∣ m →
          a (m * p) = b m * c p) →
        (∫ t in (-T)..T,
            ‖∑ n ∈ Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊,
                a n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) ≤
          C * ((H * Real.log (Q / P) + 1) *
                ∑ v ∈ mrI H P Q,
                  ∫ t in (-T)..T,
                    ‖mrQPoly c P Q (v : ℝ) H ((1 : ℂ) + (t : ℂ) * Complex.I) *
                      mrRPoly b P Q (v : ℝ) H X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2
              + ((T + X) / X) * (mrNoIntervalPrimeSum a P Q X + 1 / H + 1 / P + Q / X))) →
    HighFreqUBoundStatement := by
  rintro ⟨hMVT, _hWSLV, hHalInt, hDual⟩ ⟨hPLV, _hHalPrimes⟩ _hBuch
  obtain ⟨Cm, hCm_pos, hCm⟩ := dirPoly_one_add_it_mean_value hMVT
  obtain ⟨Cbuch, hCbuch_pos, hSubBuch⟩ := subset_buchstab_decomposition hMVT
  obtain ⟨Csieve, hCsieve_pos, X_sieve, _, hSieve⟩ := mrNoIntervalPrimeSum_le_log_ratio
  obtain ⟨C_H_R, hC_H_R_pos, hHalR⟩ := sum_norm_mrRPoly_sq_le hHalInt
  obtain ⟨c_phw, C_phw, hc_phw_pos, hC_phw_pos, k_phw, hPHW⟩ := prime_halasz_weighted hDual
  obtain ⟨C_bt, hC_bt_pos, hBT⟩ := mul_sum_inv_sq_log_primes_le
  obtain ⟨C_R, hC_R_pos, hR_all⟩ := norm_mrRPoly_typical_le
  obtain ⟨X_R, _, hR_bd⟩ := hR_all ((1 : ℝ) / 10000) (by norm_num)
  obtain ⟨C_2J, hC_2J_pos, h2J⟩ := validIntervals_two_pow_J_le ((1 : ℝ) / 10000) (by norm_num)
  obtain ⟨C_plv, hC_plv_pos, hPLV_bd⟩ := hPLV
  -- Absolute constant independent of `η`
  set C_main_v : ℝ := 8 * (2 * C_H_R + 1 + 64 * C_phw * C_bt * C_R ^ 2 * C_2J ^ 2)
  set C_err : ℝ := 2 * (Csieve + 3)
  set C_final : ℝ := max (48 * Cm) (Cbuch * (C_main_v + C_err))
  refine ⟨C_final, by positivity, ?_⟩
  intro η hη0 hη_lt
  obtain ⟨X_card, _, hCard⟩ := card_wellSpaced_mrUSet_le ⟨C_plv, hC_plv_pos, hPLV_bd⟩ η hη0 hη_lt
  obtain ⟨L₀, hL₀_ge100, hL₀⟩ := exists_L0_section83 hη0 hc_phw_pos hC_plv_pos
  set X_min : ℝ := max (max (Real.exp L₀) X_card) (max X_sieve X_R)
  have hX_min_gt1 : 1 < X_min := by
    have h1 : 1 < Real.exp L₀ := Real.one_lt_exp_iff.mpr (by linarith only [hL₀_ge100])
    exact lt_of_lt_of_le h1 (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨X_min, hX_min_gt1, ?_⟩
  intro X₀ X T P Q J f t₁ hV hX₀_lo hX₀_hi hX_ge hT1 hT_hi hf_mul hf1 ht₁ hmin
  have hX_ge_expL₀ : Real.exp L₀ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX_ge
  have hX_ge_card : X_card ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX_ge
  have hX_ge_sieve : X_sieve ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX_ge
  have hX_ge_R : X_R ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX_ge
  set L : ℝ := Real.log X
  have hXpos : 0 < X := lt_of_lt_of_le (Real.exp_pos L₀) hX_ge_expL₀
  have hL_ge_L₀ : L₀ ≤ L := by
    have := Real.log_le_log (Real.exp_pos L₀) hX_ge_expL₀
    rwa [Real.log_exp] at this
  have hL100 : 100 ≤ L := hL₀_ge100.trans hL_ge_L₀
  have hLpos : 0 < L := by linarith only [hL100]
  have hX10 : 10 ≤ X := by
    have h1 : Real.log 10 ≤ 100 := by
      linarith only [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 10 by norm_num)]
    have h2 := Real.exp_le_exp.mpr (h1.trans hL100)
    rwa [Real.exp_log (by norm_num), Real.exp_log hXpos] at h2
  have hX₀_pos : 0 < X₀ := lt_of_lt_of_le (Real.sqrt_pos.mpr hXpos) hX₀_lo
  have hQ1_pos : 0 < Q 1 := lt_trans (by linarith only [hV.P_one_gt]) (hV.P_lt_Q 1 le_rfl)
  have hlogQ1_pos : 0 < Real.log (Q 1) := Real.log_pos (by linarith only [hV.P_one_gt, hV.P_lt_Q 1 le_rfl])
  have hP1_pos : 0 < P 1 := by linarith only [hV.P_one_gt]
  have hTQ1_ge1 : (1 : ℝ) ≤ T / (X / Q 1) + 1 := by
    have hnn : 0 ≤ T / (X / Q 1) := by positivity
    linarith only [hnn]
  have hterm1_nn : 0 ≤ Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η) := by positivity
  have hterm2_nn : 0 ≤ L ^ (-(1 / 50 : ℝ)) := by positivity
  -- Rewrite the LHS as a set integral over `E = [-T, T] ∩ mrUSet ∩ highFreqT1`
  set E : Set ℝ := Set.Icc (-T) T ∩ mrUSet f P Q η J ∩ highFreqT1 f t₁ X
  have hE_meas : MeasurableSet E :=
    (measurableSet_Icc.inter (measurableSet_mrUSet f P Q η J)).inter (measurableSet_highFreqT1 f t₁ X)
  have hE_sub : E ⊆ Set.Icc (-T) T := fun t ht => ht.1.1
  let aU : ℕ → ℂ := fun n => if n = 0 then 0 else if HasTypicalFactors P Q J n then f n else 0
  let cU : ℕ → ℂ := fun n => if n = 0 then 0 else f n
  have hdirPoly_eq : ∀ t : ℝ,
      dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X =
        ∑ n ∈ Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊,
          aU n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I) := by
    intro t
    unfold dirPolyTypical
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := le_trans (Nat.le_floor (by push_cast; linarith only [hX10])) (Finset.mem_Icc.mp hn).1
    have hn0 : n ≠ 0 := by omega
    dsimp only [aU]
    rw [if_neg hn0]
    split_ifs <;> simp
  have hLHS_eq :
      (∫ t in (-T)..T,
          if t ∈ mrUSet f P Q η J ∧ t ∈ highFreqT1 f t₁ X then
            ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2
          else 0) =
        ∫ t in E,
          ‖∑ n ∈ Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊,
              aU n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le (by linarith only [hT1] : -T ≤ T),
      ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hfun : (fun t : ℝ =>
        if t ∈ mrUSet f P Q η J ∧ t ∈ highFreqT1 f t₁ X then
          ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ^ 2
        else 0) =
      (mrUSet f P Q η J ∩ highFreqT1 f t₁ X).indicator
        (fun t : ℝ => ‖∑ n ∈ Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊,
            aU n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) := by
      funext t
      simp only [Set.indicator, Set.mem_inter_iff, hdirPoly_eq]
    rw [hfun, MeasureTheory.setIntegral_indicator
      ((measurableSet_mrUSet f P Q η J).inter (measurableSet_highFreqT1 f t₁ X))]
    have hset : Set.Icc (-T) T ∩ (mrUSet f P Q η J ∩ highFreqT1 f t₁ X) = E := by
      ext t; simp only [E, Set.mem_inter_iff]; tauto
    rw [hset]
  rw [hLHS_eq]
  -- Case 1: Trivial edge case `mrH (P 1) (Q 1) η 1 < 2`
  by_cases hH1 : mrH (P 1) (Q 1) η 1 < 2
  · have hinv_gt : (1 / 2 : ℝ) ≤ Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η) := by
      unfold mrH at hH1
      simp only [Nat.cast_one, one_pow, one_mul] at hH1
      have h1 : (P 1) ^ ((1 : ℝ) / 6 - η) < 2 * Real.log (Q 1) ^ ((1 : ℝ) / 3) :=
        (div_lt_iff₀ (by positivity)).mp hH1
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith only [h1]
    -- Bound by MVT over `[-T, T]`
    let d : ℕ → ℂ := fun n => if ⌊X⌋₊ ≤ n then aU n else 0
    have hEq_d : ∀ t : ℝ,
        (∑ n ∈ Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊, aU n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)) =
        ∑ n ∈ Finset.Icc 1 ⌊2 * X⌋₊, d n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I) := by
      intro t
      have hsub : Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊ ⊆ Finset.Icc 1 ⌊2 * X⌋₊ := by
        intro n hn; rw [Finset.mem_Icc] at hn ⊢
        exact ⟨le_trans (Nat.le_floor (by push_cast; linarith only [hX10])) hn.1, hn.2⟩
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun n hn => by dsimp only [d]; rw [if_pos (Finset.mem_Icc.mp hn).1]
      · intro n hn hnot
        have : ¬ ⌊X⌋₊ ≤ n := fun hle => hnot (Finset.mem_Icc.mpr ⟨hle, (Finset.mem_Icc.mp hn).2⟩)
        dsimp only [d]; rw [if_neg this, zero_div]
    have hcont_d : Continuous fun t : ℝ =>
        ‖∑ n ∈ Finset.Icc 1 ⌊2 * X⌋₊, d n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 := by
      have hfun : ∀ t : ℝ, (∑ n ∈ Finset.Icc 1 ⌊2 * X⌋₊,
          d n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)) =
          dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X :=
        fun t => by rw [hdirPoly_eq, hEq_d]
      simp_rw [hfun]
      exact (continuous_dirPolyTypical_line P Q J f X).norm.pow 2
    have hInt_Icc : IntegrableOn (fun t : ℝ =>
        ‖∑ n ∈ Finset.Icc 1 ⌊2 * X⌋₊, d n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2)
        (Set.Icc (-T) T) volume := hcont_d.continuousOn.integrableOn_Icc
    have hL2_d : ∑ n ∈ Finset.Icc 1 ⌊2 * X⌋₊, ‖d n‖ ^ 2 / (n : ℝ) ^ 2 ≤ 8 / X := by
      have hX_half : X / 2 ≤ (⌊X⌋₊ : ℝ) := by have hfl := Nat.lt_floor_add_one X; linarith only [hfl, hX10]
      have hterm : ∀ n ∈ Finset.Icc 1 ⌊2 * X⌋₊, ‖d n‖ ^ 2 / (n : ℝ) ^ 2 ≤ 4 / X ^ 2 := by
        intro n _
        dsimp only [d]
        split_ifs with hge
        · have hn_ge : X / 2 ≤ (n : ℝ) := hX_half.trans (by exact_mod_cast hge)
          have haU1 : ‖aU n‖ ≤ 1 := by
            dsimp only [aU]; split_ifs with h0
            · simp
            · exact hf1 n (by omega)
            · simp
          have h1 : ‖aU n‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) haU1
          have hsq : X ^ 2 / 4 ≤ (n : ℝ) ^ 2 := by nlinarith only [hn_ge, hXpos]
          calc ‖aU n‖ ^ 2 / (n : ℝ) ^ 2 ≤ 1 / (X ^ 2 / 4) :=
                div_le_div₀ zero_le_one h1 (by positivity) hsq
            _ = 4 / X ^ 2 := by field_simp
        · simp; positivity
      calc ∑ n ∈ Finset.Icc 1 ⌊2 * X⌋₊, ‖d n‖ ^ 2 / (n : ℝ) ^ 2
          ≤ ∑ _n ∈ Finset.Icc 1 ⌊2 * X⌋₊, (4 / X ^ 2) := Finset.sum_le_sum hterm
        _ = (⌊2 * X⌋₊ : ℝ) * (4 / X ^ 2) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel_right, nsmul_eq_mul]
        _ ≤ (2 * X) * (4 / X ^ 2) :=
            mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)
        _ = 8 / X := by field_simp; ring
    have hMVT_bd : (∫ t in E, ‖∑ n ∈ Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊,
        aU n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) ≤ 24 * Cm := by
      simp_rw [hEq_d]
      have h1 := MeasureTheory.setIntegral_mono_set hInt_Icc
        (Filter.Eventually.of_forall fun _ => sq_nonneg _) hE_sub.eventuallyLE
      have h2 : (∫ t in Set.Icc (-T) T, ‖∑ n ∈ Finset.Icc 1 ⌊2 * X⌋₊,
            d n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) =
          ∫ t in (-T)..T, ‖∑ n ∈ Finset.Icc 1 ⌊2 * X⌋₊,
            d n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 := by
        rw [intervalIntegral.integral_of_le (by linarith only [hT1] : -T ≤ T),
          MeasureTheory.integral_Icc_eq_integral_Ioc]
      have h3 := hCm d ⌊2 * X⌋₊ T (Nat.le_floor (by push_cast; linarith only [hX10])) hT1
      have hTN : T + (⌊2 * X⌋₊ : ℝ) ≤ 3 * X := by
        have hfl2 : (⌊2 * X⌋₊ : ℝ) ≤ 2 * X := Nat.floor_le (by positivity)
        linarith only [hfl2, hT_hi]
      calc _ ≤ Cm * (T + (⌊2 * X⌋₊ : ℝ)) * ∑ n ∈ Finset.Icc 1 ⌊2 * X⌋₊, ‖d n‖ ^ 2 / (n : ℝ) ^ 2 :=
            (h1.trans_eq h2).trans h3
        _ ≤ Cm * (3 * X) * (8 / X) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hTN hCm_pos.le) hL2_d
              (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        _ = 24 * Cm := by field_simp [hXpos.ne']; ring
    have hC48 : 48 * Cm ≤ C_final := le_max_left _ _
    calc (∫ t in E, ‖∑ n ∈ Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊,
            aU n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2)
        ≤ 24 * Cm := hMVT_bd
      _ = (48 * Cm) * (1 / 2) := by ring
      _ ≤ C_final * (1 * (Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η) +
            L ^ (-(1 / 50 : ℝ)))) := by
          refine mul_le_mul hC48 (by linarith only [hinv_gt, hterm2_nn]) (by norm_num) (by positivity)
      _ ≤ C_final * ((T / (X / Q 1) + 1) *
            (Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η) +
              L ^ (-(1 / 50 : ℝ)))) := by
          gcongr
      _ = C_final * (T / (X / Q 1) + 1) *
            (Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η) +
              L ^ (-(1 / 50 : ℝ))) := by ring
  -- Case 2: Main case `2 ≤ mrH (P 1) (Q 1) η 1`
  push_neg at hH1
  obtain ⟨hlog10, hloglog_big, hsqrt_le, hlogPU_le_logQU, hlogQU_le_halfL, hinv_logL_le_η,
    hH_ge2, hPU_half_ge10, hPU_half_ge4H, hlog_PU_div_2H, hinvPU_le, hQUX_le, hlog_ratio_le,
    hTL_exp, hPHW_exp⟩ := hL₀ L hL_ge_L₀
  set δ : ℝ := (201 : ℝ) / 10000
  set P_U : ℝ := Real.exp (L ^ (1 - δ))
  set Q_U : ℝ := Real.exp (L / Real.log L)
  set H_U : ℝ := L ^ ((1 : ℝ) / 50)
  set ρ : ℝ := (1 : ℝ) / 6 - 1 / (3 * Real.pi) - (1 : ℝ) / 10000
  have hPU_ge10 : 10 ≤ P_U := by linarith only [hPU_half_ge10]
  have hPU_le_QU : P_U ≤ Q_U := Real.exp_le_exp.mpr hlogPU_le_logQU
  have hQU_le_sqrtX : Q_U ≤ Real.sqrt X := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hXpos]
    exact Real.exp_le_exp.mpr (by linarith only [hlogQU_le_halfL])
  have hsqrtX_le_X : Real.sqrt X ≤ X := by
    rw [Real.sqrt_le_left hXpos.le]
    nlinarith only [hX10]
  have hQU_le_X : Q_U ≤ X := hQU_le_sqrtX.trans hsqrtX_le_X
  have haU1 : ∀ n, ‖aU n‖ ≤ 1 := by
    intro n; dsimp only [aU]; split_ifs with h0
    · simp
    · exact hf1 n (by omega)
    · simp
  have hcU1 : ∀ n, ‖cU n‖ ≤ 1 := by
    intro n; dsimp only [cU]; split_ifs with h0
    · simp
    · exact hf1 n (by omega)
  -- Verify `aU (m * p) = aU m * cU p` for primes `p ∈ [P_U, Q_U]`
  have hQJ_lt_PU : Q J < P_U := by
    have hQJ_le : Q J ≤ Real.exp (Real.sqrt L) := by
      calc Q J ≤ Real.exp (Real.sqrt (Real.log X₀)) := hV.Q_J_le
        _ ≤ Real.exp (Real.sqrt L) :=
          Real.exp_le_exp.mpr (Real.sqrt_le_sqrt (Real.log_le_log hX₀_pos hX₀_hi))
    exact lt_of_le_of_lt hQJ_le (Real.exp_lt_exp.mpr (by linarith only [hsqrt_le]))
  have hmul_aU : ∀ (m p : ℕ), p.Prime → P_U ≤ (p : ℝ) → (p : ℝ) ≤ Q_U → ¬ p ∣ m →
      aU (m * p) = aU m * cU p := by
    intro m p hp hPp _ _
    by_cases hm0 : m = 0
    · subst hm0; simp [aU]
    · have hp0 : p ≠ 0 := hp.ne_zero
      have hmp0 : m * p ≠ 0 := Nat.mul_ne_zero hm0 hp0
      have hiff : HasTypicalFactors P Q J (m * p) ↔ HasTypicalFactors P Q J m := by
        constructor
        · intro h j hj
          obtain ⟨q, hq, hq_dvd, hPj, hQj⟩ := h j hj
          have hq_le_QJ : (q : ℝ) ≤ Q J := by
            have hQmono : ∀ m : ℕ, j ≤ m → Q j ≤ Q m := by
              intro m hjm
              induction m with
              | zero =>
                have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
                omega
              | succ k ih =>
                by_cases hjk : j ≤ k
                · have hk1 : 1 ≤ k := le_trans (Finset.mem_Icc.mp hj).1 hjk
                  have hprev := ih hjk
                  linarith only [hprev, hV.Q_lt_next_P k hk1, hV.P_lt_Q (k + 1) (by omega)]
                · have : j = k + 1 := by omega
                  subst this; exact le_rfl
            exact hQj.trans (hQmono J (Finset.mem_Icc.mp hj).2)
          have hqp : q ≠ p := by
            intro heq; subst heq; linarith only [hq_le_QJ, hQJ_lt_PU, hPp]
          rcases (hq.dvd_mul).mp hq_dvd with hd1 | hd2
          · exact ⟨q, hq, hd1, hPj, hQj⟩
          · exact absurd ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd2) hqp
        · intro h j hj
          obtain ⟨q, hq, hq_dvd, hPj, hQj⟩ := h j hj
          exact ⟨q, hq, dvd_mul_of_dvd_left hq_dvd p, hPj, hQj⟩
      dsimp only [aU, cU]
      rw [if_neg hmp0, if_neg hm0, if_neg hp0]
      by_cases ht : HasTypicalFactors P Q J m
      · rw [if_pos (hiff.mpr ht), if_pos ht]
        exact hf_mul.2 m p (by omega) hp.one_le
      · rw [if_neg (fun h => ht (hiff.mp h)), if_neg ht, zero_mul]
  -- Apply `subset_buchstab_decomposition`
  have hbuch := hSubBuch H_U P_U Q_U X T aU aU cU E
    (by linarith only [hH_ge2]) (by linarith only [hPU_ge10]) hPU_le_QU hQU_le_X hT1
    (by linarith only [hX10]) hE_meas hE_sub haU1 haU1 hcU1 hmul_aU
  -- Bound the Buchstab error term
  have herr_bd : ((T + X) / X) * (mrNoIntervalPrimeSum aU P_U Q_U X + 1 / H_U + 1 / P_U + Q_U / X) ≤
      C_err * L ^ (-(1 / 50 : ℝ)) := by
    have hTX : (T + X) / X ≤ 2 := by rw [div_le_iff₀ hXpos]; linarith only [hT_hi, hXpos]
    have hsieve_bd : mrNoIntervalPrimeSum aU P_U Q_U X ≤ Csieve * L ^ (-(1 / 50 : ℝ)) := by
      have h1 := hSieve X P_U Q_U aU hX_ge_sieve hPU_ge10 hPU_le_QU hQU_le_X haU1
      rw [Real.log_exp, Real.log_exp] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hlog_ratio_le hCsieve_pos.le)
    have h1H : 1 / H_U = L ^ (-(1 / 50 : ℝ)) := by
      dsimp only [H_U]; rw [Real.rpow_neg hLpos.le, one_div]
    have hQUX : Q_U / X ≤ L ^ (-(1 / 50 : ℝ)) := by
      have hexpL : Real.exp L = X := Real.exp_log hXpos
      rwa [hexpL] at hQUX_le
    have hsum_le : mrNoIntervalPrimeSum aU P_U Q_U X + 1 / H_U + 1 / P_U + Q_U / X ≤
        (Csieve + 3) * L ^ (-(1 / 50 : ℝ)) := by
      linarith only [hsieve_bd, h1H, hinvPU_le, hQUX]
    calc ((T + X) / X) * (mrNoIntervalPrimeSum aU P_U Q_U X + 1 / H_U + 1 / P_U + Q_U / X)
        ≤ ((T + X) / X) * ((Csieve + 3) * L ^ (-(1 / 50 : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ ≤ 2 * ((Csieve + 3) * L ^ (-(1 / 50 : ℝ))) :=
          mul_le_mul_of_nonneg_right hTX (by positivity)
      _ = C_err * L ^ (-(1 / 50 : ℝ)) := by dsimp only [C_err]; ring
  -- Bound each `v ∈ mrI H_U P_U Q_U` integral via discretization + `wellSpaced_sum_QR_le`
  have hv_int_bd : ∀ v ∈ mrI H_U P_U Q_U,
      (∫ t in E,
          ‖mrQPoly cU P_U Q_U (v : ℝ) H_U ((1 : ℂ) + (t : ℂ) * Complex.I) *
            mrRPoly aU P_U Q_U (v : ℝ) H_U X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) ≤
        (2 * C_H_R + 1) * L ^ (-(100 : ℝ)) +
          64 * C_phw * C_bt * C_R ^ 2 * C_2J ^ 2 *
            (L / Real.log L) ^ 2 / (H_U * (L ^ (1 - δ)) ^ 4) *
            L ^ ((2 : ℝ) / 10000 - 2 * ρ) := by
    intro v hv
    set g : ℝ → ℝ := fun t =>
      ‖mrQPoly cU P_U Q_U (v : ℝ) H_U ((1 : ℂ) + (t : ℂ) * Complex.I) *
        mrRPoly aU P_U Q_U (v : ℝ) H_U X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2
    have hg_cont : Continuous g := by
      have hQ := continuous_mrQPoly cU P_U Q_U (v : ℝ) H_U
      have hR : Continuous (fun t : ℝ =>
          mrRPoly aU P_U Q_U (v : ℝ) H_U X ((1 : ℂ) + (t : ℂ) * Complex.I)) := by
        unfold mrRPoly
        refine continuous_finset_sum _ fun m _ => ?_
        refine Continuous.div_const ?_ _
        by_cases hm0 : m = 0
        · subst hm0
          have hz : (fun t : ℝ => aU 0 / ((0 : ℕ) : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)) =
              fun _ => 0 := by funext t; simp [aU]
          rw [hz]; exact continuous_const
        · have hm_ne : (m : ℂ) ≠ 0 := by exact_mod_cast hm0
          refine continuous_const.div ?_ (fun t => by
            rw [Complex.cpow_def_of_ne_zero hm_ne]; exact Complex.exp_ne_zero _)
          have harg : Continuous (fun t : ℝ => ((1 : ℂ) + (t : ℂ) * Complex.I)) :=
            continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
          exact Continuous.cpow continuous_const harg (fun _ => Or.inl (by simp; positivity))
      exact (hQ.mul hR).norm.pow 2
    set δ_disc : ℝ := L ^ (-(100 : ℝ)) / (2 * T + 4)
    have hδ_pos : 0 < δ_disc := by positivity
    obtain ⟨S_even, S_odd, hSe_E, hSo_E, hSe_sep, hSo_sep, hdisc⟩ :=
      integral_subset_le_wellSpaced_sum hE_meas hE_sub hT1 hδ_pos hg_cont (fun _ => sq_nonneg _)
    -- Helper to apply `wellSpaced_sum_QR_le` to any 1-separated `S ⊆ E`
    have hS_bound : ∀ S : Finset ℝ, (∀ t ∈ S, t ∈ E) →
        (∀ t ∈ S, ∀ r ∈ S, t ≠ r → 1 ≤ |t - r|) →
        (∑ t ∈ S, g t) ≤
          C_H_R * L ^ (-(199 : ℝ)) +
            32 * C_phw * C_bt * C_R ^ 2 * C_2J ^ 2 *
              (L / Real.log L) ^ 2 / (H_U * (L ^ (1 - δ)) ^ 4) *
              L ^ ((2 : ℝ) / 10000 - 2 * ρ) := by
      intro S hSE hSsep
      have hS_bd : ∀ t ∈ S, |t| ≤ T := fun t ht => abs_le.mpr (hSE t ht).1.1
      have hS_card_le : (S.card : ℝ) ≤ X ^ ((1 : ℝ) / 2 - η) :=
        hCard X₀ X T P Q J f S hV hX₀_lo hX₀_hi hX_ge_card hT1 hT_hi hf1 hH1
          (fun t ht => ⟨(hSE t ht).1.1, (hSE t ht).1.2⟩) hSsep
      have hS_sqrt : (S.card : ℝ) * Real.sqrt T ≤ X * Real.exp (-((v : ℝ) / H_U)) := by
        have hsqrtT : Real.sqrt T ≤ X ^ ((1 : ℝ) / 2) := by
          rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_sqrt (by linarith only [hT_hi, hXpos])
        have hv_hi : (v : ℝ) / H_U ≤ L / Real.log L := by
          have hv_fl : v ≤ ⌊H_U * Real.log Q_U⌋₊ := (Finset.mem_Icc.mp hv).2
          have h1 : (v : ℝ) ≤ H_U * (L / Real.log L) := by
            rw [← Real.log_exp (L / Real.log L)]
            exact (by exact_mod_cast hv_fl : (v : ℝ) ≤ (⌊H_U * Real.log Q_U⌋₊ : ℝ)).trans
              (Nat.floor_le (by rw [Real.log_exp]; positivity))
          exact (div_le_iff₀ (by positivity)).mpr (by linarith only [h1])
        have hX'_ge : X ^ (1 - η) ≤ X * Real.exp (-((v : ℝ) / H_U)) := by
          rw [Real.rpow_def_of_pos hXpos]
          nth_rw 2 [← Real.exp_log hXpos]
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have h1 : L / Real.log L ≤ η * L := by
            have hm := mul_le_mul_of_nonneg_right hinv_logL_le_η hLpos.le
            have hl : 1 / Real.log L * L = L / Real.log L := by ring
            linarith only [hm, hl]
          linarith only [hv_hi, h1]
        calc (S.card : ℝ) * Real.sqrt T
            ≤ X ^ ((1 : ℝ) / 2 - η) * X ^ ((1 : ℝ) / 2) :=
              mul_le_mul hS_card_le hsqrtT (Real.sqrt_nonneg _) (by positivity)
          _ = X ^ (1 - η) := by rw [← Real.rpow_add hXpos]; congr 1; ring
          _ ≤ X * Real.exp (-((v : ℝ) / H_U)) := hX'_ge
      have hR_pt : ∀ t ∈ S,
          ‖mrRPoly aU P_U Q_U (v : ℝ) H_U X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
            C_R * (2 : ℝ) ^ J *
              (Real.log Q_U / (L ^ ρ * Real.log P_U) +
                L * Real.exp (-(Real.log (X * Real.exp (-((v : ℝ) / H_U))) / (3 * Real.log Q_U)) *
                  Real.log (Real.log (X * Real.exp (-((v : ℝ) / H_U))) / Real.log Q_U))) := by
        intro t ht
        have hv_hi : (v : ℝ) / H_U ≤ L / Real.log L := by
          have hv_fl : v ≤ ⌊H_U * Real.log Q_U⌋₊ := (Finset.mem_Icc.mp hv).2
          have h1 : (v : ℝ) ≤ H_U * (L / Real.log L) := by
            rw [← Real.log_exp (L / Real.log L)]
            exact (by exact_mod_cast hv_fl : (v : ℝ) ≤ (⌊H_U * Real.log Q_U⌋₊ : ℝ)).trans
              (Nat.floor_le (by rw [Real.log_exp]; positivity))
          exact (div_le_iff₀ (by positivity)).mpr (by linarith only [h1])
        have hX'_lo : Real.sqrt X ≤ X * Real.exp (-((v : ℝ) / H_U)) := by
          have h1 : X / Q_U ≤ X * Real.exp (-((v : ℝ) / H_U)) := by
            rw [Real.exp_neg, ← div_eq_mul_inv]
            exact div_le_div_of_nonneg_left hXpos.le (Real.exp_pos _) (Real.exp_le_exp.mpr hv_hi)
          have h2 : Real.sqrt X ≤ X / Q_U := by
            rw [le_div_iff₀ (Real.exp_pos _)]
            calc Real.sqrt X * Q_U ≤ Real.sqrt X * Real.sqrt X :=
                  mul_le_mul_of_nonneg_left hQU_le_sqrtX (Real.sqrt_nonneg _)
              _ = X := Real.mul_self_sqrt hXpos.le
          exact h2.trans h1
        have hX'_hi : X * Real.exp (-((v : ℝ) / H_U)) ≤ X := by
          have hexp1 : Real.exp (-((v : ℝ) / H_U)) ≤ 1 := Real.exp_le_one_iff.mpr (by
            have hnn : 0 ≤ (v : ℝ) / H_U := by positivity
            linarith only [hnn])
          nlinarith only [hexp1, hXpos]
        have hR_eq_aU : mrRPoly aU P_U Q_U (v : ℝ) H_U X ((1 : ℂ) + (t : ℂ) * Complex.I) =
            mrRPoly (fun m => if HasTypicalFactors P Q J m then f m else 0)
              P_U Q_U (v : ℝ) H_U X ((1 : ℂ) + (t : ℂ) * Complex.I) := by
          unfold mrRPoly
          refine Finset.sum_congr rfl fun m hm => ?_
          have hm1 : 1 ≤ m := le_trans (Nat.le_floor (by
            have hsq1 : (1 : ℝ) ≤ Real.sqrt X := Real.one_le_sqrt.mpr (by linarith only [hX10])
            linarith only [hsq1, hX'_lo])) (Finset.mem_Icc.mp hm).1
          dsimp only [aU]; rw [if_neg (by omega)]
        rw [hR_eq_aU]
        exact hR_bd P Q J f P_U Q_U H_U X t₁ t v hf_mul hf1 hX_ge_R hX'_lo hX'_hi
          (by linarith only [hPU_ge10]) hPU_le_QU (hQU_le_sqrtX.trans hX'_lo) ht₁
          ((hS_bd t ht).trans hT_hi) hmin (hSE t ht).2
      exact wellSpaced_sum_QR_le (t₁ := t₁) hC_H_R_pos hc_phw_pos hC_phw_pos hC_bt_pos hC_plv_pos
        hC_R_pos hC_2J_pos hHalR hPHW hBT hPLV_bd hX10 hT1 hT_hi hf1
        (h2J η X₀ X P Q J hV hX₀_lo hX₀_hi hX10) hL100 hlog10 hH_ge2
        hPU_half_ge10 hPU_half_ge4H hlog_PU_div_2H hPU_le_QU hQU_le_sqrtX
        hTL_exp hPHW_exp hloglog_big hv hS_bd hSsep hS_sqrt hR_pt
    have hSe_bd := hS_bound S_even hSe_E hSe_sep
    have hSo_bd := hS_bound S_odd hSo_E hSo_sep
    have hdisc_err : (2 * T + 4) * δ_disc = L ^ (-(100 : ℝ)) := by
      dsimp only [δ_disc]
      exact mul_div_cancel₀ _ (by linarith only [hT1])
    have hL199_le : L ^ (-(199 : ℝ)) ≤ L ^ (-(100 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hL100]) (by norm_num)
    calc ∫ t in E, g t
        ≤ (∑ t ∈ S_even, g t) + (∑ t ∈ S_odd, g t) + (2 * T + 4) * δ_disc := hdisc
      _ ≤ (C_H_R * L ^ (-(199 : ℝ)) +
            32 * C_phw * C_bt * C_R ^ 2 * C_2J ^ 2 *
              (L / Real.log L) ^ 2 / (H_U * (L ^ (1 - δ)) ^ 4) *
              L ^ ((2 : ℝ) / 10000 - 2 * ρ)) +
          (C_H_R * L ^ (-(199 : ℝ)) +
            32 * C_phw * C_bt * C_R ^ 2 * C_2J ^ 2 *
              (L / Real.log L) ^ 2 / (H_U * (L ^ (1 - δ)) ^ 4) *
              L ^ ((2 : ℝ) / 10000 - 2 * ρ)) +
          L ^ (-(100 : ℝ)) := by
            rw [← hdisc_err]
            exact add_le_add_right (add_le_add hSe_bd hSo_bd) _
      _ ≤ (2 * C_H_R + 1) * L ^ (-(100 : ℝ)) +
            64 * C_phw * C_bt * C_R ^ 2 * C_2J ^ 2 *
              (L / Real.log L) ^ 2 / (H_U * (L ^ (1 - δ)) ^ 4) *
              L ^ ((2 : ℝ) / 10000 - 2 * ρ) := by
            have h1 : C_H_R * L ^ (-(199 : ℝ)) ≤ C_H_R * L ^ (-(100 : ℝ)) :=
              mul_le_mul_of_nonneg_left hL199_le hC_H_R_pos.le
            have h2 :
                (C_H_R * L ^ (-(199 : ℝ)) +
                  32 * C_phw * C_bt * C_R ^ 2 * C_2J ^ 2 *
                    (L / Real.log L) ^ 2 / (H_U * (L ^ (1 - δ)) ^ 4) *
                    L ^ ((2 : ℝ) / 10000 - 2 * ρ)) +
                (C_H_R * L ^ (-(199 : ℝ)) +
                  32 * C_phw * C_bt * C_R ^ 2 * C_2J ^ 2 *
                    (L / Real.log L) ^ 2 / (H_U * (L ^ (1 - δ)) ^ 4) *
                    L ^ ((2 : ℝ) / 10000 - 2 * ρ)) +
                L ^ (-(100 : ℝ)) =
                2 * (C_H_R * L ^ (-(199 : ℝ))) + L ^ (-(100 : ℝ)) +
                  64 * C_phw * C_bt * C_R ^ 2 * C_2J ^ 2 *
                    (L / Real.log L) ^ 2 / (H_U * (L ^ (1 - δ)) ^ 4) *
                    L ^ ((2 : ℝ) / 10000 - 2 * ρ) := by ring
            rw [h2]; linarith only [h1]
  -- Sum over `v ∈ mrI H_U P_U Q_U` and multiply by `(H_U * log (Q_U / P_U) + 1)`
  have hmain_bd :
      (H_U * Real.log (Q_U / P_U) + 1) *
        ∑ v ∈ mrI H_U P_U Q_U,
          ∫ t in E,
            ‖mrQPoly cU P_U Q_U (v : ℝ) H_U ((1 : ℂ) + (t : ℂ) * Complex.I) *
              mrRPoly aU P_U Q_U (v : ℝ) H_U X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 ≤
        C_main_v * L ^ (-(1 / 50 : ℝ)) := by
    have hlog_QU_ge1 : 1 ≤ L / Real.log L := by
      have h1 : (1 : ℝ) ≤ L ^ (1 - δ) := Real.one_le_rpow (by linarith only [hL100]) (by dsimp only [δ]; norm_num)
      exact h1.trans hlogPU_le_logQU
    have hfactor1 : H_U * Real.log (Q_U / P_U) + 1 ≤ 2 * H_U * (L / Real.log L) := by
      have h1 : Real.log (Q_U / P_U) ≤ L / Real.log L := by
        rw [Real.log_div (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
        exact sub_le_self _ (by positivity)
      nlinarith only [h1, hH_ge2, hlog_QU_ge1]
    have hcard_I : ((mrI H_U P_U Q_U).card : ℝ) ≤ 4 * H_U * (L / Real.log L) := by
      unfold mrI
      rw [Nat.card_Icc]
      have h1 : (⌊H_U * Real.log Q_U⌋₊ + 1 - ⌊H_U * Real.log P_U⌋₊ : ℕ) ≤
          ⌊H_U * Real.log Q_U⌋₊ + 1 := Nat.sub_le _ _
      have h2 : ((⌊H_U * Real.log Q_U⌋₊ + 1 : ℕ) : ℝ) ≤ H_U * (L / Real.log L) + 1 := by
        push_cast
        rw [Real.log_exp]
        linarith only [Nat.floor_le (show 0 ≤ H_U * (L / Real.log L) by positivity)]
      have h3 : (1 : ℝ) ≤ H_U * (L / Real.log L) := by nlinarith only [hH_ge2, hlog_QU_ge1]
      exact (Nat.cast_le.mpr h1).trans (by linarith only [h2, h3])
    have hpref_le : (H_U * Real.log (Q_U / P_U) + 1) * ((mrI H_U P_U Q_U).card : ℝ) ≤
        8 * H_U ^ 2 * (L / Real.log L) ^ 2 := by
      calc _ ≤ (2 * H_U * (L / Real.log L)) * (4 * H_U * (L / Real.log L)) :=
            mul_le_mul hfactor1 hcard_I (Nat.cast_nonneg _) (by positivity)
        _ = 8 * H_U ^ 2 * (L / Real.log L) ^ 2 := by ring
    -- Bound the two terms after multiplying by `8 * H_U^2 * (L / log L)^2`
    have htermA : 8 * H_U ^ 2 * (L / Real.log L) ^ 2 * ((2 * C_H_R + 1) * L ^ (-(100 : ℝ))) ≤
        8 * (2 * C_H_R + 1) * L ^ (-(1 / 50 : ℝ)) := by
      have h1 : H_U ^ 2 * (L / Real.log L) ^ 2 * L ^ (-(100 : ℝ)) ≤ L ^ (-(1 / 50 : ℝ)) := by
        have hHU2 : H_U ^ 2 = L ^ ((2 : ℝ) / 50) := by
          dsimp only [H_U]; rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; congr 1; norm_num
        have hLQ2 : (L / Real.log L) ^ 2 ≤ L ^ (2 : ℝ) := by
          have : L / Real.log L ≤ L := div_le_self hLpos.le (by linarith only [hlog10])
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          exact pow_le_pow_left₀ (by positivity) this 2
        calc H_U ^ 2 * (L / Real.log L) ^ 2 * L ^ (-(100 : ℝ))
            ≤ L ^ ((2 : ℝ) / 50) * L ^ (2 : ℝ) * L ^ (-(100 : ℝ)) := by
              rw [hHU2]; gcongr
          _ = L ^ ((2 : ℝ) / 50 + 2 + (-(100 : ℝ))) := by
              rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
          _ ≤ L ^ (-(1 / 50 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith only [hL100]) (by norm_num)
      calc _ = 8 * (2 * C_H_R + 1) * (H_U ^ 2 * (L / Real.log L) ^ 2 * L ^ (-(100 : ℝ))) := by ring
        _ ≤ 8 * (2 * C_H_R + 1) * L ^ (-(1 / 50 : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
    have htermB :
        8 * H_U ^ 2 * (L / Real.log L) ^ 2 *
          (64 * C_phw * C_bt * C_R ^ 2 * C_2J ^ 2 *
            (L / Real.log L) ^ 2 / (H_U * (L ^ (1 - δ)) ^ 4) *
            L ^ ((2 : ℝ) / 10000 - 2 * ρ)) ≤
          8 * (64 * C_phw * C_bt * C_R ^ 2 * C_2J ^ 2) * L ^ (-(1 / 50 : ℝ)) := by
      have hpi : (1 : ℝ) / (3 * Real.pi) < (10611 : ℝ) / 100000 := by
        have hpi4 : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        linarith only [hpi4]
      have hρ_gt : (6045 : ℝ) / 100000 < ρ := by
        dsimp only [ρ]; linarith only [hpi]
      have hexp_le : (1 : ℝ) / 50 + 4 * δ + (2 : ℝ) / 10000 - 2 * ρ ≤ -(1 / 50 : ℝ) := by
        dsimp only [δ]; linarith only [hρ_gt]
      have hpow_le : H_U * (L / Real.log L) ^ 4 / (L ^ (1 - δ)) ^ 4 *
          L ^ ((2 : ℝ) / 10000 - 2 * ρ) ≤ L ^ (-(1 / 50 : ℝ)) := by
        have hLQ4 : (L / Real.log L) ^ 4 ≤ L ^ (4 : ℝ) := by
          have : L / Real.log L ≤ L := div_le_self hLpos.le (by linarith only [hlog10])
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          exact pow_le_pow_left₀ (by positivity) this 4
        have hden4 : (L ^ (1 - δ)) ^ 4 = L ^ (4 - 4 * δ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; congr 1; ring
        calc H_U * (L / Real.log L) ^ 4 / (L ^ (1 - δ)) ^ 4 * L ^ ((2 : ℝ) / 10000 - 2 * ρ)
            ≤ L ^ ((1 : ℝ) / 50) * L ^ (4 : ℝ) / L ^ (4 - 4 * δ) * L ^ ((2 : ℝ) / 10000 - 2 * ρ) := by
              rw [← hden4]; dsimp only [H_U]; gcongr
          _ = L ^ ((1 : ℝ) / 50 + 4 - (4 - 4 * δ) + ((2 : ℝ) / 10000 - 2 * ρ)) := by
              rw [← Real.rpow_add hLpos, ← Real.rpow_sub hLpos, ← Real.rpow_add hLpos]
          _ = L ^ ((1 : ℝ) / 50 + 4 * δ + (2 : ℝ) / 10000 - 2 * ρ) := by congr 1; ring
          _ ≤ L ^ (-(1 / 50 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hL100]) hexp_le
      have hrearr :
          8 * H_U ^ 2 * (L / Real.log L) ^ 2 *
            (64 * C_phw * C_bt * C_R ^ 2 * C_2J ^ 2 *
              (L / Real.log L) ^ 2 / (H_U * (L ^ (1 - δ)) ^ 4) *
              L ^ ((2 : ℝ) / 10000 - 2 * ρ)) =
          8 * (64 * C_phw * C_bt * C_R ^ 2 * C_2J ^ 2) *
            (H_U * (L / Real.log L) ^ 4 / (L ^ (1 - δ)) ^ 4 * L ^ ((2 : ℝ) / 10000 - 2 * ρ)) := by
        field_simp [(by positivity : H_U ≠ 0), (by positivity : (L ^ (1 - δ)) ^ 4 ≠ 0)]
        ring
      rw [hrearr]
      exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
    set Bv : ℝ := (2 * C_H_R + 1) * L ^ (-(100 : ℝ)) +
      64 * C_phw * C_bt * C_R ^ 2 * C_2J ^ 2 *
        (L / Real.log L) ^ 2 / (H_U * (L ^ (1 - δ)) ^ 4) *
        L ^ ((2 : ℝ) / 10000 - 2 * ρ)
    calc (H_U * Real.log (Q_U / P_U) + 1) *
            ∑ v ∈ mrI H_U P_U Q_U,
              ∫ t in E,
                ‖mrQPoly cU P_U Q_U (v : ℝ) H_U ((1 : ℂ) + (t : ℂ) * Complex.I) *
                  mrRPoly aU P_U Q_U (v : ℝ) H_U X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2
        ≤ (H_U * Real.log (Q_U / P_U) + 1) * ∑ _v ∈ mrI H_U P_U Q_U, Bv :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hv_int_bd) (by
            have : 0 ≤ Real.log (Q_U / P_U) := Real.log_nonneg ((one_le_div (Real.exp_pos _)).mpr hPU_le_QU)
            positivity)
      _ = ((H_U * Real.log (Q_U / P_U) + 1) * ((mrI H_U P_U Q_U).card : ℝ)) * Bv := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (8 * H_U ^ 2 * (L / Real.log L) ^ 2) * Bv :=
          mul_le_mul_of_nonneg_right hpref_le (by positivity)
      _ = 8 * H_U ^ 2 * (L / Real.log L) ^ 2 * ((2 * C_H_R + 1) * L ^ (-(100 : ℝ))) +
          8 * H_U ^ 2 * (L / Real.log L) ^ 2 *
            (64 * C_phw * C_bt * C_R ^ 2 * C_2J ^ 2 *
              (L / Real.log L) ^ 2 / (H_U * (L ^ (1 - δ)) ^ 4) *
              L ^ ((2 : ℝ) / 10000 - 2 * ρ)) := by dsimp only [Bv]; ring
      _ ≤ 8 * (2 * C_H_R + 1) * L ^ (-(1 / 50 : ℝ)) +
          8 * (64 * C_phw * C_bt * C_R ^ 2 * C_2J ^ 2) * L ^ (-(1 / 50 : ℝ)) :=
          add_le_add htermA htermB
      _ = C_main_v * L ^ (-(1 / 50 : ℝ)) := by dsimp only [C_main_v]; ring
  -- Combine `hbuch`, `hmain_bd`, and `herr_bd`
  have hC_ge : Cbuch * (C_main_v + C_err) ≤ C_final := le_max_right _ _
  calc (∫ t in E,
          ‖∑ n ∈ Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊,
              aU n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2)
      ≤ Cbuch * (C_main_v * L ^ (-(1 / 50 : ℝ)) + C_err * L ^ (-(1 / 50 : ℝ))) :=
        hbuch.trans (mul_le_mul_of_nonneg_left (add_le_add hmain_bd herr_bd) hCbuch_pos.le)
    _ = (Cbuch * (C_main_v + C_err)) * L ^ (-(1 / 50 : ℝ)) := by ring
    _ ≤ C_final * (1 * (Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η) +
          L ^ (-(1 / 50 : ℝ)))) :=
        mul_le_mul hC_ge (by linarith only [hterm1_nn]) hterm2_nn (by positivity)
    _ ≤ C_final * ((T / (X / Q 1) + 1) *
          (Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η) +
            L ^ (-(1 / 50 : ℝ)))) := by gcongr
    _ = C_final * (T / (X / Q 1) + 1) *
          (Real.log (Q 1) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η) +
            L ^ (-(1 / 50 : ℝ))) := by ring

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare
