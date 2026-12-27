import Mathlib
import SelbergSieve.Impl.GreenTao.ChenCount.SiftedLower.BFI.LambdaBoxes.SWRoughTail.Main
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.SmoothCountAux.PrimeProduct
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.SmoothCountAux.Ford

open scoped BigOperators Classical

noncomputable section

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-! ## Statements -/

/-- The reciprocal sum of `Q`-smooth integers in the dyadic interval `[Y, 2Y]`. -/
def smoothCountSum (Y Q : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊,
    if (∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) ≤ Q) then (1 : ℝ) / (n : ℝ) else 0

/-- Dickman-type smooth-number bound, with the `1 / (log Y)^2` error term needed
when `Q` is small (the pure exponential form fails for `Q = 2`). -/
def SmoothCountStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ Y Q : ℝ, 2 ≤ Y → 2 ≤ Q →
    smoothCountSum Y Q ≤ C * (1 / (Real.log Y) ^ 2 +
      Real.exp (-(Real.log Y / (2 * Real.log Q)) * Real.log (Real.log Y / Real.log Q)))

/-! ## Auxiliary bounds for `smoothCountSum` -/

private lemma smoothCountSum_le_two {Y Q : ℝ} (hY : 2 ≤ Y) :
    smoothCountSum Y Q ≤ 2 := by
  have hY0 : 0 < Y := by linarith
  have hterm : ∀ n ∈ Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊,
      (if (∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) ≤ Q) then (1 : ℝ) / (n : ℝ) else 0) ≤
        1 / Y := by
    intro n hn
    split_ifs
    · have hYn : Y ≤ (n : ℝ) :=
        le_trans (Nat.le_ceil Y) (by exact_mod_cast (Finset.mem_Icc.mp hn).1)
      exact one_div_le_one_div_of_le hY0 hYn
    · positivity
  have hsum : smoothCountSum Y Q ≤ ((Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊).card : ℝ) * (1 / Y) := by
    calc smoothCountSum Y Q
        ≤ ∑ _n ∈ Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊, (1 : ℝ) / Y := Finset.sum_le_sum hterm
      _ = ((Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊).card : ℝ) * (1 / Y) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hceil1 : 1 ≤ ⌈Y⌉₊ := by
    have : (1 : ℝ) ≤ Y := by linarith
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hY0).ne'
  have hcard_nat : (Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊).card ≤ ⌊2 * Y⌋₊ := by
    rw [Nat.card_Icc]
    omega
  have hcard_r : ((Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊).card : ℝ) ≤ 2 * Y :=
    le_trans (by exact_mod_cast hcard_nat) (Nat.floor_le (by linarith))
  calc smoothCountSum Y Q
      ≤ ((Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊).card : ℝ) * (1 / Y) := hsum
    _ ≤ (2 * Y) * (1 / Y) := mul_le_mul_of_nonneg_right hcard_r (by positivity)
    _ = 2 := by field_simp [hY0.ne']

private lemma smoothCountSum_le_smoothCard_div {Y Q : ℝ} (hY : 2 ≤ Y) :
    smoothCountSum Y Q ≤ smoothCard (2 * Y) Q / Y := by
  have hY0 : 0 < Y := by linarith
  have hceil1 : 1 ≤ ⌈Y⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hY0).ne'
  have hfilt : smoothCountSum Y Q =
      ∑ n ∈ (Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊).filter (fun n => smoothPred Q n), (1 : ℝ) / (n : ℝ) := by
    unfold smoothCountSum smoothPred
    rw [Finset.sum_filter]
  rw [hfilt]
  have hsub : (Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊).filter (fun n => smoothPred Q n) ⊆
      smoothFinset (2 * Y) Q := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    rw [smoothFinset, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_trans hceil1 hn.1.1, hn.1.2⟩, hn.2⟩
  have hterm : ∀ n ∈ (Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊).filter (fun n => smoothPred Q n),
      (1 : ℝ) / (n : ℝ) ≤ 1 / Y := by
    intro n hn
    have hYn : Y ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil Y) (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1)
    exact one_div_le_one_div_of_le hY0 hYn
  calc (∑ n ∈ (Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊).filter (fun n => smoothPred Q n), (1 : ℝ) / (n : ℝ))
      ≤ ∑ _n ∈ (Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊).filter (fun n => smoothPred Q n), (1 : ℝ) / Y :=
        Finset.sum_le_sum hterm
    _ = (((Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊).filter (fun n => smoothPred Q n)).card : ℝ) * (1 / Y) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((smoothFinset (2 * Y) Q).card : ℝ) * (1 / Y) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast Finset.card_le_card hsub
    _ = smoothCard (2 * Y) Q / Y := by
        rw [smoothCard_eq]; ring

private lemma smooth_count_case3 {Cs Y Q : ℝ} {N₀ : ℕ} (hCs0 : 0 ≤ Cs)
    (hTail : ∀ N : ℕ, N₀ ≤ N → ∀ z : ℝ, z ≤ Real.log (N : ℝ) ^ (4 : ℝ) →
      ∑ s ∈ (Finset.Icc 1 N).filter
          (fun s : ℕ => (N : ℝ) ^ (1 / 2 : ℝ) < (s : ℝ) ∧
            ∀ p : ℕ, p.Prime → p ∣ s → (p : ℝ) < z),
        (1 : ℝ) / (s : ℝ) ≤ Cs / Real.log (N : ℝ) ^ (2 : ℝ))
    (hY100 : 100 < Y) (hYN0 : (N₀ : ℝ) ≤ Y) (hQsmall : Q ≤ Real.log (2 * Y)) :
    smoothCountSum Y Q ≤ Cs * (1 / (Real.log Y) ^ 2) := by
  have hY0 : 0 < Y := by linarith
  have hlogY_pos : 0 < Real.log Y := Real.log_pos (by linarith)
  set N : ℕ := ⌊2 * Y⌋₊ with hN_def
  have hY_le_N : Y ≤ (N : ℝ) := by
    have h1 : 2 * Y - 1 < (N : ℝ) := Nat.sub_one_lt_floor (2 * Y)
    linarith
  have hN_ge_N0 : N₀ ≤ N := by
    have : (N₀ : ℝ) ≤ (N : ℝ) := le_trans hYN0 hY_le_N
    exact_mod_cast this
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le hY0 hY_le_N
  have hlogY_le_logN : Real.log Y ≤ Real.log (N : ℝ) := Real.log_le_log hY0 hY_le_N
  have hlogN_ge2 : 2 ≤ Real.log (N : ℝ) := by
    have h100 : (100 : ℝ) ≤ (N : ℝ) := by linarith
    have he2 : Real.exp 2 ≤ 100 := by
      have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      rw [h2]
      have hlt := Real.exp_one_lt_d9
      have hpos := Real.exp_pos 1
      nlinarith
    have h := Real.log_le_log (Real.exp_pos 2) (le_trans he2 h100)
    rwa [Real.log_exp] at h
  have hz_le : Q + 1 ≤ Real.log (N : ℝ) ^ (4 : ℝ) := by
    have hlog2 : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      linarith [Real.exp_one_gt_d9]
    have hlog2Y : Real.log (2 * Y) = Real.log 2 + Real.log Y :=
      Real.log_mul (by norm_num) hY0.ne'
    have hQ1 : Q + 1 ≤ Real.log (N : ℝ) + 2 := by linarith
    have hrpow4 : Real.log (N : ℝ) ^ (4 : ℝ) = (Real.log (N : ℝ)) ^ 4 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hrpow4]
    have hpow3 : (2 : ℝ) ^ 3 ≤ (Real.log (N : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) hlogN_ge2 3
    have hpow4 : Real.log (N : ℝ) + 2 ≤ (Real.log (N : ℝ)) ^ 4 := by
      have : (Real.log (N : ℝ)) ^ 4 = Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ 3 := by ring
      nlinarith [hpow3, hlogN_ge2]
    linarith
  have htail_bound := hTail N hN_ge_N0 (Q + 1) hz_le
  have hsum_le_tail : smoothCountSum Y Q ≤
      ∑ s ∈ (Finset.Icc 1 N).filter
          (fun s : ℕ => (N : ℝ) ^ (1 / 2 : ℝ) < (s : ℝ) ∧
            ∀ p : ℕ, p.Prime → p ∣ s → (p : ℝ) < Q + 1),
        (1 : ℝ) / (s : ℝ) := by
    have hfilt : smoothCountSum Y Q =
        ∑ n ∈ (Finset.Icc ⌈Y⌉₊ N).filter (fun n => smoothPred Q n), (1 : ℝ) / (n : ℝ) := by
      unfold smoothCountSum smoothPred
      rw [hN_def, Finset.sum_filter]
    rw [hfilt]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro s hs
    rw [Finset.mem_filter, Finset.mem_Icc] at hs
    obtain ⟨⟨hs_ceil, hs_N⟩, hsm⟩ := hs
    have hceil1 : 1 ≤ ⌈Y⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hY0).ne'
    have hYs : Y ≤ (s : ℝ) := le_trans (Nat.le_ceil Y) (by exact_mod_cast hs_ceil)
    have hN_le_2Y : (N : ℝ) ≤ 2 * Y := Nat.floor_le (by linarith)
    have hNhalf : (N : ℝ) ^ (1 / 2 : ℝ) < (s : ℝ) := by
      have hsq : (N : ℝ) < (s : ℝ) ^ 2 := by nlinarith [hY100, hYs, hN_le_2Y]
      have h1 : (N : ℝ) ^ (1 / 2 : ℝ) < ((s : ℝ) ^ 2) ^ (1 / 2 : ℝ) :=
        Real.rpow_lt_rpow hNpos.le hsq (by norm_num)
      have h2 : ((s : ℝ) ^ 2) ^ (1 / 2 : ℝ) = (s : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ s)]
        norm_num
      linarith
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_trans hceil1 hs_ceil, hs_N⟩, hNhalf, fun p hp hps => by linarith [hsm p hp hps]⟩
  have htail_rpow : Real.log (N : ℝ) ^ (2 : ℝ) = (Real.log (N : ℝ)) ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [htail_rpow] at htail_bound
  have hsq_le : (Real.log Y) ^ 2 ≤ (Real.log (N : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hlogY_pos.le hlogY_le_logN 2
  calc smoothCountSum Y Q
      ≤ ∑ s ∈ (Finset.Icc 1 N).filter
          (fun s : ℕ => (N : ℝ) ^ (1 / 2 : ℝ) < (s : ℝ) ∧
            ∀ p : ℕ, p.Prime → p ∣ s → (p : ℝ) < Q + 1),
        (1 : ℝ) / (s : ℝ) := hsum_le_tail
    _ ≤ Cs / (Real.log (N : ℝ)) ^ 2 := htail_bound
    _ = Cs * (1 / (Real.log (N : ℝ)) ^ 2) := by ring
    _ ≤ Cs * (1 / (Real.log Y) ^ 2) :=
        mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hsq_le) hCs0

private lemma smooth_count_case4 {K Y Q : ℝ} (hKpos : 0 < K)
    (hFord : ∀ x y : ℝ, Real.exp (Real.exp 1000000) ≤ x → Real.log x ≤ y → y ≤ x →
      smoothCard x y ≤ K * x *
        Real.exp (-((Real.log x / Real.log y) * Real.log (Real.log x / Real.log y)) +
          K * (Real.log x / Real.log y)))
    (hY : 2 ≤ Y) (hQ : 2 ≤ Q)
    (hYX0 : Real.exp (Real.exp 1000000) ≤ Y)
    (hu4 : 4 < Real.log Y / Real.log Q)
    (huK : Real.exp (4 * K) < Real.log Y / Real.log Q)
    (hQbig : Real.log (2 * Y) < Q) :
    smoothCountSum Y Q ≤
      (2 * K) * Real.exp (-((Real.log Y / Real.log Q) * Real.log (Real.log Y / Real.log Q)) / 2) := by
  have hY0 : 0 < Y := by linarith
  have hlogY_pos : 0 < Real.log Y := Real.log_pos (by linarith)
  have hlogQ_pos : 0 < Real.log Q := Real.log_pos (by linarith)
  set u : ℝ := Real.log Y / Real.log Q with hu_def
  have hu0 : 0 < u := div_pos hlogY_pos hlogQ_pos
  have h2Y_ge : Real.exp (Real.exp 1000000) ≤ 2 * Y := by linarith
  have hQY : Q ≤ 2 * Y := by
    have hlogQ_lt : Real.log Q < Real.log Y := by
      rw [lt_div_iff₀ hlogQ_pos] at hu4
      linarith
    have hQltY : Q < Y := (Real.log_lt_log_iff (by linarith) hY0).mp hlogQ_lt
    linarith
  have hF := hFord (2 * Y) Q h2Y_ge hQbig.le hQY
  set u' : ℝ := Real.log (2 * Y) / Real.log Q with hu'_def
  have hu_le_u' : u ≤ u' := by
    rw [hu_def, hu'_def]
    refine div_le_div_of_nonneg_right ?_ hlogQ_pos.le
    exact Real.log_le_log hY0 (by linarith)
  have hu'_pos : 0 < u' := lt_of_lt_of_le hu0 hu_le_u'
  have hu'_ge_exp : Real.exp (4 * K) ≤ u' := le_trans huK.le hu_le_u'
  have hlogu'_ge : 4 * K ≤ Real.log u' := by
    have h := Real.log_le_log (Real.exp_pos _) hu'_ge_exp
    rwa [Real.log_exp] at h
  have hKu' : K * u' ≤ (1 / 4) * (u' * Real.log u') := by
    have h1 : 4 * K * u' ≤ Real.log u' * u' :=
      mul_le_mul_of_nonneg_right hlogu'_ge hu'_pos.le
    linarith
  have hu_log_le : u * Real.log u ≤ u' * Real.log u' := by
    have h1 : Real.log u ≤ Real.log u' := Real.log_le_log hu0 hu_le_u'
    have h2 : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
    exact mul_le_mul hu_le_u' h1 h2 hu'_pos.le
  have hu_log_nonneg : 0 ≤ u * Real.log u :=
    mul_nonneg hu0.le (Real.log_nonneg (by linarith))
  have hexp_le : Real.exp (-(u' * Real.log u') + K * u') ≤
      Real.exp (-(u * Real.log u) / 2) :=
    Real.exp_le_exp.mpr (by linarith)
  have hsc_div := smoothCountSum_le_smoothCard_div (Q := Q) hY
  calc smoothCountSum Y Q
      ≤ smoothCard (2 * Y) Q / Y := hsc_div
    _ ≤ (K * (2 * Y) * Real.exp (-(u' * Real.log u') + K * u')) / Y :=
        div_le_div_of_nonneg_right hF hY0.le
    _ = (2 * K) * Real.exp (-(u' * Real.log u') + K * u') := by
        field_simp [hY0.ne']; ring
    _ ≤ (2 * K) * Real.exp (-(u * Real.log u) / 2) :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)

/-! ## Main theorem: `smooth_count` -/

theorem smooth_count : SmoothCountStatement := by
  obtain ⟨K, hKpos, hFord⟩ := ford_smoothCard_bound
  obtain ⟨Cs, hCs0, N₀, _hN₀2, hTail⟩ :=
    Selberg.LambdaBoxes.smooth_tail (1 / 2) (by norm_num) (by norm_num) 2 (by norm_num) 4 (by norm_num)
  let Y₀ : ℝ := max (Real.exp (Real.exp 1000000)) (max (N₀ : ℝ) 100)
  let U₀ : ℝ := max 4 (Real.exp (4 * K))
  let C : ℝ := max (2 * (Real.log Y₀) ^ 2)
    (max (2 * Real.exp (U₀ * Real.log U₀ / 2)) (max Cs (2 * K)))
  have hY₀100 : 100 ≤ Y₀ := le_trans (le_max_right _ _) (le_max_right _ _)
  have hY₀X0 : Real.exp (Real.exp 1000000) ≤ Y₀ := le_max_left _ _
  have hY₀N0 : (N₀ : ℝ) ≤ Y₀ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hU₀4 : 4 ≤ U₀ := le_max_left _ _
  have hU₀K : Real.exp (4 * K) ≤ U₀ := le_max_right _ _
  have hC1 : 2 * (Real.log Y₀) ^ 2 ≤ C := le_max_left _ _
  have hC2 : 2 * Real.exp (U₀ * Real.log U₀ / 2) ≤ C :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hC3 : Cs ≤ C := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hC4 : 2 * K ≤ C :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hCpos : 0 < C := lt_of_lt_of_le (by positivity) hC4
  refine ⟨C, hCpos, fun Y Q hY hQ => ?_⟩
  have hY0 : 0 < Y := by linarith
  have hlogY_pos : 0 < Real.log Y := Real.log_pos (by linarith)
  have hlogQ_pos : 0 < Real.log Q := Real.log_pos (by linarith)
  have hinvlogY_nonneg : 0 ≤ 1 / (Real.log Y) ^ 2 := by positivity
  set u : ℝ := Real.log Y / Real.log Q with hu_def
  have hu0 : 0 < u := div_pos hlogY_pos hlogQ_pos
  have hexp_eq : -(Real.log Y / (2 * Real.log Q)) * Real.log (Real.log Y / Real.log Q) =
      -(u * Real.log u) / 2 := by
    rw [hu_def]; ring
  rw [hexp_eq]
  by_cases hYle : Y ≤ Y₀
  · -- Case 1: small Y
    have htriv := smoothCountSum_le_two (Q := Q) hY
    have hlog_le : Real.log Y ≤ Real.log Y₀ := Real.log_le_log hY0 hYle
    have hlogY0_pos : 0 < Real.log Y₀ := Real.log_pos (by linarith)
    have hsq_le : (Real.log Y) ^ 2 ≤ (Real.log Y₀) ^ 2 :=
      pow_le_pow_left₀ hlogY_pos.le hlog_le 2
    have hinv_le : 1 / (Real.log Y₀) ^ 2 ≤ 1 / (Real.log Y) ^ 2 :=
      one_div_le_one_div_of_le (by positivity) hsq_le
    have h2le : (2 : ℝ) ≤ C * (1 / (Real.log Y) ^ 2) := by
      calc (2 : ℝ) = (2 * (Real.log Y₀) ^ 2) * (1 / (Real.log Y₀) ^ 2) := by
            field_simp [hlogY0_pos.ne']
        _ ≤ C * (1 / (Real.log Y₀) ^ 2) := mul_le_mul_of_nonneg_right hC1 (by positivity)
        _ ≤ C * (1 / (Real.log Y) ^ 2) := mul_le_mul_of_nonneg_left hinv_le hCpos.le
    calc smoothCountSum Y Q
        ≤ 2 := htriv
      _ ≤ C * (1 / (Real.log Y) ^ 2) := h2le
      _ ≤ C * (1 / (Real.log Y) ^ 2 + Real.exp (-(u * Real.log u) / 2)) :=
          mul_le_mul_of_nonneg_left (by linarith [(Real.exp_pos (-(u * Real.log u) / 2)).le]) hCpos.le
  · push_neg at hYle
    by_cases hu_le : u ≤ U₀
    · -- Case 2: moderate u
      have htriv := smoothCountSum_le_two (Q := Q) hY
      have hU0log_nonneg : 0 ≤ U₀ * Real.log U₀ :=
        mul_nonneg (by linarith) (Real.log_nonneg (by linarith))
      have hulog_le : u * Real.log u ≤ U₀ * Real.log U₀ := by
        by_cases hu1 : u ≤ 1
        · have : Real.log u ≤ 0 := Real.log_nonpos hu0.le hu1
          have : u * Real.log u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hu0.le this
          linarith
        · push_neg at hu1
          have h1 : Real.log u ≤ Real.log U₀ := Real.log_le_log hu0 hu_le
          have h2 : 0 ≤ Real.log u := Real.log_nonneg hu1.le
          exact mul_le_mul hu_le h1 h2 (by linarith)
      have hexp_lb : Real.exp (-(U₀ * Real.log U₀ / 2)) ≤ Real.exp (-(u * Real.log u) / 2) :=
        Real.exp_le_exp.mpr (by linarith)
      have h2le : (2 : ℝ) ≤ C * Real.exp (-(u * Real.log u) / 2) := by
        calc (2 : ℝ) = (2 * Real.exp (U₀ * Real.log U₀ / 2)) *
              Real.exp (-(U₀ * Real.log U₀ / 2)) := by
              rw [mul_assoc, ← Real.exp_add]; simp
          _ ≤ C * Real.exp (-(U₀ * Real.log U₀ / 2)) :=
              mul_le_mul_of_nonneg_right hC2 (Real.exp_pos _).le
          _ ≤ C * Real.exp (-(u * Real.log u) / 2) :=
              mul_le_mul_of_nonneg_left hexp_lb hCpos.le
      calc smoothCountSum Y Q
          ≤ 2 := htriv
        _ ≤ C * Real.exp (-(u * Real.log u) / 2) := h2le
        _ ≤ C * (1 / (Real.log Y) ^ 2 + Real.exp (-(u * Real.log u) / 2)) :=
            mul_le_mul_of_nonneg_left (by linarith) hCpos.le
    · push_neg at hu_le
      by_cases hQsmall : Q ≤ Real.log (2 * Y)
      · -- Case 3: small Q
        have h3 := smooth_count_case3 hCs0 hTail (lt_of_le_of_lt hY₀100 hYle)
          (le_trans hY₀N0 hYle.le) hQsmall
        calc smoothCountSum Y Q
            ≤ Cs * (1 / (Real.log Y) ^ 2) := h3
          _ ≤ C * (1 / (Real.log Y) ^ 2) := mul_le_mul_of_nonneg_right hC3 hinvlogY_nonneg
          _ ≤ C * (1 / (Real.log Y) ^ 2 + Real.exp (-(u * Real.log u) / 2)) :=
              mul_le_mul_of_nonneg_left (by linarith [(Real.exp_pos (-(u * Real.log u) / 2)).le]) hCpos.le
      · -- Case 4: Ford regime
        push_neg at hQsmall
        have h4 := smooth_count_case4 hKpos hFord hY hQ (le_trans hY₀X0 hYle.le)
          (lt_of_le_of_lt hU₀4 hu_le) (lt_of_le_of_lt hU₀K hu_le) hQsmall
        calc smoothCountSum Y Q
            ≤ (2 * K) * Real.exp (-(u * Real.log u) / 2) := h4
          _ ≤ C * Real.exp (-(u * Real.log u) / 2) :=
              mul_le_mul_of_nonneg_right hC4 (Real.exp_pos _).le
          _ ≤ C * (1 / (Real.log Y) ^ 2 + Real.exp (-(u * Real.log u) / 2)) :=
              mul_le_mul_of_nonneg_left (by linarith) hCpos.le

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

end
