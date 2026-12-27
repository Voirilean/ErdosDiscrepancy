import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumBound
import Mathlib

noncomputable section

open scoped BigOperators
open Filter Topology

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-- Weighted dyadic-block exponential-sum bound for `∑_{N < n ≤ R} n^{-s}`
used in Ford's Lemma 7.3: there exist absolute constants `C, D > 0` such that
for all `2 ≤ N < R ≤ 2N` and `s ∈ ℂ` with `Re s > 0` and `|Im s| ≥ N`,
`‖∑_{N < n ≤ R} n^{-s}‖ ≤ C * N^{1 - Re s - 1/(D (log |Im s| / log N)²)}`. -/
def DyadicWeightedBlockStatement : Prop :=
  ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
    ∀ N R : ℕ, 2 ≤ N → N < R → R ≤ 2 * N →
      ∀ s : ℂ, 0 < s.re → (N : ℝ) ≤ |s.im| →
        ‖∑ n ∈ Finset.Ioc N R, (n : ℂ) ^ (-s)‖ ≤
          C * (N : ℝ) ^ (1 - s.re - 1 / (D * (Real.log |s.im| / Real.log N) ^ 2))

private lemma cpow_conj_of_pos {x : ℝ} (hx : 0 < x) (z : ℂ) :
    starRingEnd ℂ ((x : ℂ) ^ z) = (x : ℂ) ^ (starRingEnd ℂ z) := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
  rw [Complex.cpow_def_of_ne_zero hx0, Complex.cpow_def_of_ne_zero hx0, ← Complex.exp_conj,
    map_mul, ← Complex.ofReal_log (le_of_lt hx), Complex.conj_ofReal]

private lemma norm_sum_cpow_conj (N R : ℕ) (s : ℂ) :
    ‖∑ n ∈ Finset.Ioc N R, (n : ℂ) ^ (-s)‖ =
      ‖∑ n ∈ Finset.Ioc N R, (n : ℂ) ^ (-(starRingEnd ℂ s))‖ := by
  rw [← norm_star (∑ n ∈ Finset.Ioc N R, (n : ℂ) ^ (-s))]
  change ‖starRingEnd ℂ (∑ n ∈ Finset.Ioc N R, (n : ℂ) ^ (-s))‖ = _
  rw [map_sum]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have h1 : 1 ≤ n := by
      have := (Finset.mem_Ioc.mp hn).1
      omega
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one h1)
  have h := cpow_conj_of_pos hn_pos (-s)
  simpa [map_neg] using h

private lemma insert_Ioc_pred {N R : ℕ} (hNR : N + 1 ≤ R) :
    insert R (Finset.Ioc N (R - 1)) = Finset.Ioc N R := by
  ext n
  simp only [Finset.mem_insert, Finset.mem_Ioc]
  omega

private lemma abel_summation_Ioc (a : ℕ → ℂ) (w : ℕ → ℝ) (N : ℕ) :
    ∀ R : ℕ, N + 1 ≤ R →
      ∑ n ∈ Finset.Ioc N R, (w n : ℂ) * a n =
        (w R : ℂ) * (∑ n ∈ Finset.Ioc N R, a n) +
        ∑ n ∈ Finset.Ioc N (R - 1),
          ((w n - w (n + 1) : ℝ) : ℂ) * (∑ k ∈ Finset.Ioc N n, a k) := by
  intro R hNR
  induction R, hNR using Nat.le_induction with
  | base =>
    have h1 : Finset.Ioc N (N + 1) = {N + 1} := by
      ext n
      simp only [Finset.mem_Ioc, Finset.mem_singleton]
      omega
    have h2 : Finset.Ioc N (N + 1 - 1) = ∅ := by
      ext n
      simp only [Finset.mem_Ioc, Finset.not_mem_empty, iff_false]
      omega
    rw [h1, h2]
    simp
  | succ R hNR ih =>
    have hIoc_succ : Finset.Ioc N (R + 1) = insert (R + 1) (Finset.Ioc N R) :=
      (insert_Ioc_pred (by omega)).symm
    have hnotmem_succ : R + 1 ∉ Finset.Ioc N R := by
      simp only [Finset.mem_Ioc]
      omega
    have hIoc_R : Finset.Ioc N R = insert R (Finset.Ioc N (R - 1)) :=
      (insert_Ioc_pred hNR).symm
    have hnotmem_R : R ∉ Finset.Ioc N (R - 1) := by
      simp only [Finset.mem_Ioc]
      omega
    have hsplit :
        ∑ n ∈ Finset.Ioc N R, ((w n - w (n + 1) : ℝ) : ℂ) * (∑ k ∈ Finset.Ioc N n, a k) =
          ((w R - w (R + 1) : ℝ) : ℂ) * (∑ k ∈ Finset.Ioc N R, a k) +
          ∑ n ∈ Finset.Ioc N (R - 1),
            ((w n - w (n + 1) : ℝ) : ℂ) * (∑ k ∈ Finset.Ioc N n, a k) := by
      conv_lhs => rw [hIoc_R]
      rw [Finset.sum_insert hnotmem_R]
    have hsub : R + 1 - 1 = R := Nat.add_sub_cancel R 1
    rw [hIoc_succ, Finset.sum_insert hnotmem_succ, Finset.sum_insert hnotmem_succ, ih, hsub, hsplit]
    push_cast
    ring

private lemma telescope_diff_Ioc (w : ℕ → ℝ) (N : ℕ) :
    ∀ R : ℕ, N + 1 ≤ R →
      ∑ n ∈ Finset.Ioc N (R - 1), (w n - w (n + 1)) = w (N + 1) - w R := by
  intro R hNR
  induction R, hNR using Nat.le_induction with
  | base =>
    have h2 : Finset.Ioc N (N + 1 - 1) = ∅ := by
      ext n
      simp only [Finset.mem_Ioc, Finset.not_mem_empty, iff_false]
      omega
    rw [h2]
    simp
  | succ R hNR ih =>
    have hsub : R + 1 - 1 = R := Nat.add_sub_cancel R 1
    have hIoc_R : Finset.Ioc N R = insert R (Finset.Ioc N (R - 1)) :=
      (insert_Ioc_pred hNR).symm
    have hnotmem_R : R ∉ Finset.Ioc N (R - 1) := by
      simp only [Finset.mem_Ioc]
      omega
    rw [hsub, hIoc_R, Finset.sum_insert hnotmem_R, ih]
    ring

private lemma abel_norm_bound_Ioc (a : ℕ → ℂ) (w : ℕ → ℝ) {N R : ℕ} {B : ℝ}
    (hNR : N + 1 ≤ R) (hwR : 0 ≤ w R)
    (hw_anti : ∀ n ∈ Finset.Ioc N (R - 1), w (n + 1) ≤ w n)
    (hA : ∀ k ∈ Finset.Ioc N R, ‖∑ n ∈ Finset.Ioc N k, a n‖ ≤ B) :
    ‖∑ n ∈ Finset.Ioc N R, (w n : ℂ) * a n‖ ≤ w (N + 1) * B := by
  rw [abel_summation_Ioc a w N R hNR]
  have h1 : ‖(w R : ℂ) * (∑ n ∈ Finset.Ioc N R, a n)‖ ≤ w R * B := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hwR]
    have hRmem : R ∈ Finset.Ioc N R := Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩
    exact mul_le_mul_of_nonneg_left (hA R hRmem) hwR
  have h2 : ‖∑ n ∈ Finset.Ioc N (R - 1),
      ((w n - w (n + 1) : ℝ) : ℂ) * (∑ k ∈ Finset.Ioc N n, a k)‖ ≤
      (w (N + 1) - w R) * B := by
    calc
      ‖∑ n ∈ Finset.Ioc N (R - 1),
          ((w n - w (n + 1) : ℝ) : ℂ) * (∑ k ∈ Finset.Ioc N n, a k)‖
        ≤ ∑ n ∈ Finset.Ioc N (R - 1),
            ‖((w n - w (n + 1) : ℝ) : ℂ) * (∑ k ∈ Finset.Ioc N n, a k)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Ioc N (R - 1), (w n - w (n + 1)) * B := by
          refine Finset.sum_le_sum ?_
          intro n hn
          have hdiff : 0 ≤ w n - w (n + 1) := sub_nonneg.mpr (hw_anti n hn)
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hdiff]
          have hnmem : n ∈ Finset.Ioc N R := by
            have := Finset.mem_Ioc.mp hn
            exact Finset.mem_Ioc.mpr ⟨this.1, by omega⟩
          exact mul_le_mul_of_nonneg_left (hA n hnmem) hdiff
      _ = (∑ n ∈ Finset.Ioc N (R - 1), (w n - w (n + 1))) * B := by
          rw [Finset.sum_mul]
      _ = (w (N + 1) - w R) * B := by
          rw [telescope_diff_Ioc w N R hNR]
  calc
    ‖(w R : ℂ) * (∑ n ∈ Finset.Ioc N R, a n) +
        ∑ n ∈ Finset.Ioc N (R - 1),
          ((w n - w (n + 1) : ℝ) : ℂ) * (∑ k ∈ Finset.Ioc N n, a k)‖
      ≤ ‖(w R : ℂ) * (∑ n ∈ Finset.Ioc N R, a n)‖ +
        ‖∑ n ∈ Finset.Ioc N (R - 1),
          ((w n - w (n + 1) : ℝ) : ℂ) * (∑ k ∈ Finset.Ioc N n, a k)‖ :=
        norm_add_le _ _
    _ ≤ w R * B + (w (N + 1) - w R) * B := add_le_add h1 h2
    _ = w (N + 1) * B := by ring

private lemma vk_exp_sum_zero_shift {C D : ℝ}
    (hvk : ∀ (N : ℕ), 2 ≤ N → ∀ t : ℝ, (N : ℝ) ≤ t →
      ∀ (R : ℕ), N < R → R ≤ 2 * N → ∀ u : ℝ, 0 < u → u ≤ 1 →
        ‖∑ n ∈ Finset.Ioc N R, ((n : ℂ) + (u : ℂ)) ^ (-(t : ℂ) * Complex.I)‖
          ≤ C * (N : ℝ) ^ (1 - 1 / (D * (Real.log t / Real.log N) ^ 2)))
    {N R : ℕ} (hN : 2 ≤ N) (hNR : N < R) (hR2N : R ≤ 2 * N)
    {t : ℝ} (htN : (N : ℝ) ≤ t) :
    ‖∑ n ∈ Finset.Ioc N R, (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖
      ≤ C * (N : ℝ) ^ (1 - 1 / (D * (Real.log t / Real.log N) ^ 2)) := by
  let F : ℝ → ℂ := fun u =>
    ∑ n ∈ Finset.Ioc N R, ((n : ℂ) + (u : ℂ)) ^ (-(t : ℂ) * Complex.I)
  have hF0 : F 0 = ∑ n ∈ Finset.Ioc N R, (n : ℂ) ^ (-(t : ℂ) * Complex.I) := by
    simp [F]
  have htendF : Tendsto F (𝓝 (0 : ℝ)) (𝓝 (F 0)) := by
    refine tendsto_finset_sum (Finset.Ioc N R) ?_
    intro n hn
    have hbase : ContinuousAt (fun u : ℝ => (n : ℂ) + (u : ℂ)) 0 :=
      continuousAt_const.add Complex.continuous_ofReal.continuousAt
    have hslit : ((n : ℂ) + ((0 : ℝ) : ℂ)) ∈ Complex.slitPlane := by
      have hn1 : 1 ≤ n := by
        have := (Finset.mem_Ioc.mp hn).1
        omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := by
        exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn1)
      refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
      simpa using hn_pos
    exact (hbase.cpow continuousAt_const hslit).tendsto
  have htend : Tendsto (fun u : ℝ => ‖F u‖) (𝓝[>] (0 : ℝ)) (𝓝 ‖F 0‖) :=
    htendF.norm.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ u in 𝓝[>] (0 : ℝ),
      ‖F u‖ ≤ C * (N : ℝ) ^ (1 - 1 / (D * (Real.log t / Real.log N) ^ 2)) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with u hu
    exact hvk N hN t htN R hNR hR2N u hu.1 (le_of_lt hu.2)
  rw [← hF0]
  exact le_of_tendsto htend hev

private lemma cpow_neg_split {n : ℕ} (hn : 0 < n) (s : ℂ) :
    (n : ℂ) ^ (-s) =
      (((n : ℝ) ^ (-s.re) : ℝ) : ℂ) * (n : ℂ) ^ (-(s.im : ℂ) * Complex.I) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn0 : (n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hn_pos)
  have hs : -s = ((-s.re : ℝ) : ℂ) + (-(s.im : ℂ) * Complex.I) := by
    apply Complex.ext <;> simp
  rw [hs, Complex.cpow_add _ _ hn0]
  congr 1
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow (le_of_lt hn_pos) (-s.re)]

/-- Weighted dyadic-block bound for `∑_{N < n ≤ R} n^{-s}` derived from
`vk_exp_sum_bound` via the `u → 0⁺` limit and discrete Abel summation. -/
theorem dyadic_weighted_block : DyadicWeightedBlockStatement := by
  obtain ⟨C, D, hC, hD, hvk⟩ := vk_exp_sum_bound
  refine ⟨C, D, hC, hD, ?_⟩
  intro N R hN hNR hR2N s hσ htim
  -- Reduce to the case `0 ≤ s.im` by complex conjugation.
  suffices hpos : ∀ s' : ℂ, 0 < s'.re → (N : ℝ) ≤ s'.im →
      ‖∑ n ∈ Finset.Ioc N R, (n : ℂ) ^ (-s')‖ ≤
        C * (N : ℝ) ^ (1 - s'.re - 1 / (D * (Real.log s'.im / Real.log N) ^ 2)) by
    rcases le_or_gt 0 s.im with him | him
    · simpa [abs_of_nonneg him] using hpos s hσ (by simpa [abs_of_nonneg him] using htim)
    · have hconj := hpos (starRingEnd ℂ s) (by simpa using hσ)
        (by simpa [abs_of_neg him] using htim)
      rw [norm_sum_cpow_conj N R s]
      simpa [abs_of_neg him] using hconj
  intro s' hσ' htN
  set t : ℝ := s'.im
  set σ : ℝ := s'.re
  set B : ℝ := C * (N : ℝ) ^ (1 - 1 / (D * (Real.log t / Real.log N) ^ 2))
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hN)
  have hB : 0 ≤ B := mul_nonneg (le_of_lt hC) (Real.rpow_nonneg (le_of_lt hNpos) _)
  let w : ℕ → ℝ := fun n => (n : ℝ) ^ (-σ)
  let a : ℕ → ℂ := fun n => (n : ℂ) ^ (-(t : ℂ) * Complex.I)
  have hsum_eq :
      ∑ n ∈ Finset.Ioc N R, (n : ℂ) ^ (-s') =
        ∑ n ∈ Finset.Ioc N R, (w n : ℂ) * a n := by
    refine Finset.sum_congr rfl ?_
    intro n hn
    have hn_pos : 0 < n := by
      have := (Finset.mem_Ioc.mp hn).1
      omega
    exact cpow_neg_split hn_pos s'
  rw [hsum_eq]
  have habel : ‖∑ n ∈ Finset.Ioc N R, (w n : ℂ) * a n‖ ≤ w (N + 1) * B := by
    refine abel_norm_bound_Ioc a w (by omega) ?_ ?_ ?_
    · exact Real.rpow_nonneg (Nat.cast_nonneg R) _
    · intro n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by
        have := (Finset.mem_Ioc.mp hn).1
        exact_mod_cast (by omega : 0 < n)
      have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
      exact Real.rpow_le_rpow_of_nonpos hn_pos hle (by linarith)
    · intro k hk
      have hk1 : N < k := (Finset.mem_Ioc.mp hk).1
      have hk2 : k ≤ 2 * N := le_trans (Finset.mem_Ioc.mp hk).2 hR2N
      exact vk_exp_sum_zero_shift hvk hN hk1 hk2 htN
  have hwN : w (N + 1) ≤ (N : ℝ) ^ (-σ) := by
    have hle : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ N
    exact Real.rpow_le_rpow_of_nonpos hNpos hle (by linarith)
  calc
    ‖∑ n ∈ Finset.Ioc N R, (w n : ℂ) * a n‖
      ≤ w (N + 1) * B := habel
    _ ≤ (N : ℝ) ^ (-σ) * B := mul_le_mul_of_nonneg_right hwN hB
    _ = C * ((N : ℝ) ^ (-σ) * (N : ℝ) ^ (1 - 1 / (D * (Real.log t / Real.log N) ^ 2))) := by
        simp only [B]; ring
    _ = C * (N : ℝ) ^ (-σ + (1 - 1 / (D * (Real.log t / Real.log N) ^ 2))) := by
        rw [← Real.rpow_add hNpos]
    _ = C * (N : ℝ) ^ (1 - σ - 1 / (D * (Real.log t / Real.log N) ^ 2)) := by
        congr 2
        ring

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
