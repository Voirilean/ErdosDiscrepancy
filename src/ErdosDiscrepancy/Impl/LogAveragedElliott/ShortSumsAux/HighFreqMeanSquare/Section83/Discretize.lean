import Mathlib
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare.Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare.Section83.ShortPrimeSum

/-!
# Discretization and elementary helpers for MR §8.3 (`M02D7G2`)

Provides:
- `continuous_mrQPoly` and `measurableSet_mrUSet`;
- `integral_subset_le_wellSpaced_sum`: covers a measurable subset `E ⊆ [-T, T]` by
  unit intervals to bound `∫ t in E, g t` by two 1-separated sums over `E` plus `(2T + 4) δ`;
- `mrUSet_exists_large_Q_J`: on `mrUSet`, level `J` has a large `mrQPoly`;
- `mrQPoly_eq_mrPrimeDyadicPoly`: rewrites `mrQPoly` as `mrPrimeDyadicPoly` when `2 ≤ H`;
- `mul_sum_inv_sq_log_primes_le`: Brun–Titchmarsh bound
  `Y * ∑_{Y ≤ p < Y e^{1/H}} 1 / (p² log p) ≤ C / (H (log Y)²)`.
-/

noncomputable section

open scoped BigOperators Classical
open MeasureTheory
open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.Defs
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare.Section83

/-- Continuity of `t ↦ mrQPoly c P Q v H (1 + it)`. -/
theorem continuous_mrQPoly (c : ℕ → ℂ) (P Q v H : ℝ) :
    Continuous (fun t : ℝ => mrQPoly c P Q v H ((1 : ℂ) + (t : ℂ) * Complex.I)) := by
  unfold mrQPoly
  refine continuous_finset_sum _ fun p hp => ?_
  have hp_ge2 : 2 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
  have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  refine continuous_const.div ?_ (fun t => by
    rw [Complex.cpow_def_of_ne_zero hp_ne]; exact Complex.exp_ne_zero _)
  have harg : Continuous (fun t : ℝ => ((1 : ℂ) + (t : ℂ) * Complex.I)) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  exact Continuous.cpow continuous_const harg (fun _ => Or.inl (by simp; positivity))

/-- `mrTjSet` is measurable. -/
theorem measurableSet_mrTjSet (f : ℕ → ℂ) (P Q : ℕ → ℝ) (η : ℝ) (j : ℕ) :
    MeasurableSet (mrTjSet f P Q η j) := by
  unfold mrTjSet
  have h1 : MeasurableSet {t : ℝ |
      ∀ v ∈ mrI (mrH (P 1) (Q 1) η j) (P j) (Q j),
        ‖mrQPoly f (P j) (Q j) (v : ℝ) (mrH (P 1) (Q 1) η j)
            ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          Real.exp (-(mrAlpha η j * (v : ℝ) / mrH (P 1) (Q 1) η j))} := by
    have heq : {t : ℝ |
        ∀ v ∈ mrI (mrH (P 1) (Q 1) η j) (P j) (Q j),
          ‖mrQPoly f (P j) (Q j) (v : ℝ) (mrH (P 1) (Q 1) η j)
              ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
            Real.exp (-(mrAlpha η j * (v : ℝ) / mrH (P 1) (Q 1) η j))} =
        ⋂ v ∈ mrI (mrH (P 1) (Q 1) η j) (P j) (Q j),
          {t : ℝ | ‖mrQPoly f (P j) (Q j) (v : ℝ) (mrH (P 1) (Q 1) η j)
              ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
            Real.exp (-(mrAlpha η j * (v : ℝ) / mrH (P 1) (Q 1) η j))} := by
      ext t; simp
    rw [heq]
    refine MeasurableSet.biInter (Finset.countable_toSet _) fun v _ => ?_
    exact (isClosed_le (continuous_mrQPoly f (P j) (Q j) (v : ℝ) _).norm continuous_const).measurableSet
  have h2 : MeasurableSet {t : ℝ |
      ∀ i ∈ Finset.Icc 1 (j - 1),
        ∃ v ∈ mrI (mrH (P 1) (Q 1) η i) (P i) (Q i),
          Real.exp (-(mrAlpha η i * (v : ℝ) / mrH (P 1) (Q 1) η i)) <
            ‖mrQPoly f (P i) (Q i) (v : ℝ) (mrH (P 1) (Q 1) η i)
                ((1 : ℂ) + (t : ℂ) * Complex.I)‖} := by
    have heq : {t : ℝ |
        ∀ i ∈ Finset.Icc 1 (j - 1),
          ∃ v ∈ mrI (mrH (P 1) (Q 1) η i) (P i) (Q i),
            Real.exp (-(mrAlpha η i * (v : ℝ) / mrH (P 1) (Q 1) η i)) <
              ‖mrQPoly f (P i) (Q i) (v : ℝ) (mrH (P 1) (Q 1) η i)
                  ((1 : ℂ) + (t : ℂ) * Complex.I)‖} =
        ⋂ i ∈ Finset.Icc 1 (j - 1), ⋃ v ∈ mrI (mrH (P 1) (Q 1) η i) (P i) (Q i),
          {t : ℝ | Real.exp (-(mrAlpha η i * (v : ℝ) / mrH (P 1) (Q 1) η i)) <
              ‖mrQPoly f (P i) (Q i) (v : ℝ) (mrH (P 1) (Q 1) η i)
                  ((1 : ℂ) + (t : ℂ) * Complex.I)‖} := by
      ext t; simp
    rw [heq]
    refine MeasurableSet.biInter (Finset.countable_toSet _) fun i _ => ?_
    refine MeasurableSet.biUnion (Finset.countable_toSet _) fun v _ => ?_
    exact (isOpen_lt continuous_const (continuous_mrQPoly f (P i) (Q i) (v : ℝ) _).norm).measurableSet
  exact h1.inter h2

/-- `mrUSet` is measurable. -/
theorem measurableSet_mrUSet (f : ℕ → ℂ) (P Q : ℕ → ℝ) (η : ℝ) (J : ℕ) :
    MeasurableSet (mrUSet f P Q η J) := by
  have heq : mrUSet f P Q η J = ⋂ j ∈ Finset.Icc 1 J, (mrTjSet f P Q η j)ᶜ := by
    ext t; simp [mrUSet]
  rw [heq]
  exact MeasurableSet.biInter (Finset.countable_toSet _) fun j _ =>
    (measurableSet_mrTjSet f P Q η j).compl

/-- Discretizing a set integral of a continuous nonneg function on `E ⊆ [-T, T]`
into two 1-separated finite sums over `E`, up to `(2T + 4) * δ`. -/
theorem integral_subset_le_wellSpaced_sum {E : Set ℝ} {g : ℝ → ℝ} {T δ : ℝ}
    (hE_meas : MeasurableSet E) (hE_sub : E ⊆ Set.Icc (-T) T)
    (hT : 1 ≤ T) (hδ : 0 < δ)
    (hg_cont : Continuous g) (hg_nn : ∀ t, 0 ≤ g t) :
    ∃ S_even S_odd : Finset ℝ,
      (∀ t ∈ S_even, t ∈ E) ∧
      (∀ t ∈ S_odd, t ∈ E) ∧
      (∀ t ∈ S_even, ∀ r ∈ S_even, t ≠ r → 1 ≤ |t - r|) ∧
      (∀ t ∈ S_odd, ∀ r ∈ S_odd, t ≠ r → 1 ≤ |t - r|) ∧
      (∫ t in E, g t) ≤ (∑ t ∈ S_even, g t) + (∑ t ∈ S_odd, g t) + (2 * T + 4) * δ := by
  classical
  let K : Finset ℤ := Finset.Icc (⌊-T⌋ - 1) ⌈T⌉
  have hK_cov : ∀ t ∈ E, ∃ k ∈ K, t ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1) := by
    intro t ht
    obtain ⟨ht_lo, ht_hi⟩ := hE_sub ht
    refine ⟨⌊t⌋, Finset.mem_Icc.mpr ⟨?_, ?_⟩, Int.floor_le t, (Int.lt_floor_add_one t).le⟩
    · have : ⌊-T⌋ ≤ ⌊t⌋ := Int.floor_mono ht_lo
      omega
    · have : (⌊t⌋ : ℝ) ≤ T := (Int.floor_le t).trans ht_hi
      exact Int.le_ceil_iff.mpr (by linarith)
  have hg_int_Icc : IntegrableOn g (Set.Icc (-T) T) := hg_cont.continuousOn.integrableOn_Icc
  have hg_int_E : IntegrableOn g E := hg_int_Icc.mono_set hE_sub
  -- Step 1: `∫ t in E, g t ≤ ∑ k ∈ K, ∫ t in E ∩ [k, k+1], g t`
  have hsum_int : (∫ t in E, g t) ≤
      ∑ k ∈ K, ∫ t in (E ∩ Set.Icc (k : ℝ) ((k : ℝ) + 1)), g t := by
    have hind_int : ∀ k ∈ K,
        IntegrableOn ((Set.Icc (k : ℝ) ((k : ℝ) + 1)).indicator g) E := fun k _ =>
      hg_int_E.indicator measurableSet_Icc
    calc (∫ t in E, g t)
        ≤ ∫ t in E, ∑ k ∈ K, (Set.Icc (k : ℝ) ((k : ℝ) + 1)).indicator g t := by
          refine setIntegral_mono_on hg_int_E (integrable_finset_sum K hind_int) hE_meas fun t ht => ?_
          obtain ⟨k, hkK, htk⟩ := hK_cov t ht
          calc g t = (Set.Icc (k : ℝ) ((k : ℝ) + 1)).indicator g t := by
                rw [Set.indicator_of_mem htk]
            _ ≤ ∑ j ∈ K, (Set.Icc (j : ℝ) ((j : ℝ) + 1)).indicator g t :=
                Finset.single_le_sum (f := fun j : ℤ => (Set.Icc (j : ℝ) ((j : ℝ) + 1)).indicator g t)
                  (fun j _ => Set.indicator_nonneg (fun x _ => hg_nn x) t) hkK
      _ = ∑ k ∈ K, ∫ t in E, (Set.Icc (k : ℝ) ((k : ℝ) + 1)).indicator g t :=
          integral_finset_sum K hind_int
      _ = ∑ k ∈ K, ∫ t in (E ∩ Set.Icc (k : ℝ) ((k : ℝ) + 1)), g t := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [setIntegral_indicator measurableSet_Icc]
  -- Step 2: Pick a near-maximizer `t_k ∈ E ∩ [k, k+1]` whenever nonempty
  let K_ne : Finset ℤ := K.filter (fun k => (E ∩ Set.Icc (k : ℝ) ((k : ℝ) + 1)).Nonempty)
  have hpick : ∀ k : ℤ, (E ∩ Set.Icc (k : ℝ) ((k : ℝ) + 1)).Nonempty →
      ∃ t ∈ E ∩ Set.Icc (k : ℝ) ((k : ℝ) + 1),
        ∀ x ∈ E ∩ Set.Icc (k : ℝ) ((k : ℝ) + 1), g x ≤ g t + δ := by
    intro k hne
    have hbdd : BddAbove (g '' (E ∩ Set.Icc (k : ℝ) ((k : ℝ) + 1))) := by
      have hcomp : IsCompact (Set.Icc (k : ℝ) ((k : ℝ) + 1)) := isCompact_Icc
      obtain ⟨M, hM⟩ := (hcomp.image hg_cont).bddAbove
      exact ⟨M, fun y ⟨x, hx, hxy⟩ => hxy ▸ hM ⟨x, hx.2, rfl⟩⟩
    have himg_ne : (g '' (E ∩ Set.Icc (k : ℝ) ((k : ℝ) + 1))).Nonempty := hne.image g
    set M := sSup (g '' (E ∩ Set.Icc (k : ℝ) ((k : ℝ) + 1)))
    have hlt : M - δ < M := by linarith
    obtain ⟨y, ⟨t, ht, rfl⟩, hgt⟩ := exists_lt_of_lt_csSup himg_ne hlt
    refine ⟨t, ht, fun x hx => ?_⟩
    have hx_le : g x ≤ M := le_csSup hbdd ⟨x, hx, rfl⟩
    linarith
  let pt : ℤ → ℝ := fun k =>
    if h : (E ∩ Set.Icc (k : ℝ) ((k : ℝ) + 1)).Nonempty then (hpick k h).choose else 0
  have hpt_mem : ∀ k ∈ K_ne, pt k ∈ E ∩ Set.Icc (k : ℝ) ((k : ℝ) + 1) := by
    intro k hk
    have hne : (E ∩ Set.Icc (k : ℝ) ((k : ℝ) + 1)).Nonempty := (Finset.mem_filter.mp hk).2
    simp only [pt, dif_pos hne]
    exact (hpick k hne).choose_spec.1
  have hpt_max : ∀ k ∈ K_ne, ∀ x ∈ E ∩ Set.Icc (k : ℝ) ((k : ℝ) + 1), g x ≤ g (pt k) + δ := by
    intro k hk
    have hne : (E ∩ Set.Icc (k : ℝ) ((k : ℝ) + 1)).Nonempty := (Finset.mem_filter.mp hk).2
    simp only [pt, dif_pos hne]
    exact (hpick k hne).choose_spec.2
  have hpiece_le : ∀ k ∈ K,
      (∫ t in (E ∩ Set.Icc (k : ℝ) ((k : ℝ) + 1)), g t) ≤
        if k ∈ K_ne then g (pt k) + δ else 0 := by
    intro k hk
    by_cases hne : (E ∩ Set.Icc (k : ℝ) ((k : ℝ) + 1)).Nonempty
    · have hk_ne : k ∈ K_ne := Finset.mem_filter.mpr ⟨hk, hne⟩
      rw [if_pos hk_ne]
      have hsub_Icc : E ∩ Set.Icc (k : ℝ) ((k : ℝ) + 1) ⊆ Set.Icc (k : ℝ) ((k : ℝ) + 1) :=
        Set.inter_subset_right
      have hvol_le : (volume (E ∩ Set.Icc (k : ℝ) ((k : ℝ) + 1))).toReal ≤ 1 := by
        have h1 : volume (E ∩ Set.Icc (k : ℝ) ((k : ℝ) + 1)) ≤ volume (Set.Icc (k : ℝ) ((k : ℝ) + 1)) :=
          measure_mono hsub_Icc
        have h2 : volume (Set.Icc (k : ℝ) ((k : ℝ) + 1)) = ENNReal.ofReal 1 := by
          rw [Real.volume_Icc]; ring_nf
        have h3 := ENNReal.toReal_mono (by rw [h2]; exact ENNReal.ofReal_ne_top) h1
        rwa [h2, ENNReal.toReal_ofReal (by norm_num)] at h3
      have hmeas_piece : MeasurableSet (E ∩ Set.Icc (k : ℝ) ((k : ℝ) + 1)) :=
        hE_meas.inter measurableSet_Icc
      have hint_piece : IntegrableOn g (E ∩ Set.Icc (k : ℝ) ((k : ℝ) + 1)) :=
        hg_int_E.mono_set Set.inter_subset_left
      have hint_const : IntegrableOn (fun _ : ℝ => g (pt k) + δ)
          (E ∩ Set.Icc (k : ℝ) ((k : ℝ) + 1)) :=
        integrableOn_const.mpr (Or.inr (lt_of_le_of_lt (measure_mono hsub_Icc)
          (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)))
      calc (∫ t in (E ∩ Set.Icc (k : ℝ) ((k : ℝ) + 1)), g t)
          ≤ ∫ _ in (E ∩ Set.Icc (k : ℝ) ((k : ℝ) + 1)), (g (pt k) + δ) :=
            setIntegral_mono_on hint_piece hint_const hmeas_piece (hpt_max k hk_ne)
        _ = (volume (E ∩ Set.Icc (k : ℝ) ((k : ℝ) + 1))).toReal * (g (pt k) + δ) := by
            rw [setIntegral_const, smul_eq_mul]
        _ ≤ 1 * (g (pt k) + δ) :=
            mul_le_mul_of_nonneg_right hvol_le (by linarith [hg_nn (pt k)])
        _ = g (pt k) + δ := one_mul _
    · have hk_not : k ∉ K_ne := fun h => hne (Finset.mem_filter.mp h).2
      rw [if_neg hk_not]
      have hemp : E ∩ Set.Icc (k : ℝ) ((k : ℝ) + 1) = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      rw [hemp, setIntegral_empty]
  -- Step 3: Split `K_ne` by parity of `k`
  let K_even : Finset ℤ := K_ne.filter (fun k => k % 2 = 0)
  let K_odd : Finset ℤ := K_ne.filter (fun k => k % 2 ≠ 0)
  have hsep_parity : ∀ (F : Finset ℤ),
      (∀ k₁ ∈ F, ∀ k₂ ∈ F, k₁ ≠ k₂ → 2 ≤ |k₁ - k₂|) →
      (∀ k ∈ F, k ∈ K_ne) →
      (∀ t ∈ F.image pt, ∀ r ∈ F.image pt, t ≠ r → 1 ≤ |t - r|) ∧
      (∑ t ∈ F.image pt, g t = ∑ k ∈ F, g (pt k)) := by
    intro F hF_gap hF_sub
    have hsep_k : ∀ k₁ ∈ F, ∀ k₂ ∈ F, k₁ ≠ k₂ → 1 ≤ |pt k₁ - pt k₂| := by
      intro k₁ hk₁ k₂ hk₂ hne
      have hgap := hF_gap k₁ hk₁ k₂ hk₂ hne
      have h1 := (hpt_mem k₁ (hF_sub k₁ hk₁)).2
      have h2 := (hpt_mem k₂ (hF_sub k₂ hk₂)).2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : k₁ + 2 ≤ k₂ := by
          have : -(k₁ - k₂) = |k₁ - k₂| := by rw [abs_of_neg (by omega)]
          omega
        have hleR : (k₁ : ℝ) + 2 ≤ (k₂ : ℝ) := by exact_mod_cast hle
        have hdiff : 1 ≤ pt k₂ - pt k₁ := by linarith [h1.2, h2.1]
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        exact hdiff
      · have hle : k₂ + 2 ≤ k₁ := by
          have : k₁ - k₂ = |k₁ - k₂| := by rw [abs_of_pos (by omega)]
          omega
        have hleR : (k₂ : ℝ) + 2 ≤ (k₁ : ℝ) := by exact_mod_cast hle
        have hdiff : 1 ≤ pt k₁ - pt k₂ := by linarith [h2.2, h1.1]
        rw [abs_of_nonneg (by linarith)]
        exact hdiff
    have hinj : Set.InjOn pt (F : Set ℤ) := by
      intro k₁ hk₁ k₂ hk₂ heq
      by_contra hne
      have := hsep_k k₁ hk₁ k₂ hk₂ hne
      rw [heq, sub_self, abs_zero] at this
      linarith
    refine ⟨?_, Finset.sum_image hinj⟩
    intro t ht r hr htr
    obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨k₂, hk₂, rfl⟩ := Finset.mem_image.mp hr
    exact hsep_k k₁ hk₁ k₂ hk₂ (fun h => htr (congrArg pt h))
  have heven := hsep_parity K_even (fun k₁ hk₁ k₂ hk₂ hne => by
    have h1 := (Finset.mem_filter.mp hk₁).2
    have h2 := (Finset.mem_filter.mp hk₂).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [abs_of_neg (by omega)]; omega
    · rw [abs_of_pos (by omega)]; omega) (fun k hk => (Finset.mem_filter.mp hk).1)
  have hodd := hsep_parity K_odd (fun k₁ hk₁ k₂ hk₂ hne => by
    have h1 := (Finset.mem_filter.mp hk₁).2
    have h2 := (Finset.mem_filter.mp hk₂).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [abs_of_neg (by omega)]; omega
    · rw [abs_of_pos (by omega)]; omega) (fun k hk => (Finset.mem_filter.mp hk).1)
  refine ⟨K_even.image pt, K_odd.image pt, ?_, ?_, heven.1, hodd.1, ?_⟩
  · intro t ht
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ht
    exact (hpt_mem k (Finset.mem_filter.mp hk).1).1
  · intro t ht
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ht
    exact (hpt_mem k (Finset.mem_filter.mp hk).1).1
  · rw [heven.2, hodd.2]
    have hK_card : (K_ne.card : ℝ) ≤ 2 * T + 4 := by
      have h1 : K_ne.card ≤ K.card := Finset.card_filter_le _ _
      have h2 : (K.card : ℝ) ≤ 2 * T + 4 := by
        have hlo : (⌊-T⌋ - 1 : ℤ) ≤ ⌈T⌉ := by
          have : (⌊-T⌋ : ℝ) ≤ (⌈T⌉ : ℝ) := by linarith [Int.floor_le (-T), Int.le_ceil T]
          have : ⌊-T⌋ ≤ ⌈T⌉ := by exact_mod_cast this
          omega
        have hcard : (K.card : ℤ) = ⌈T⌉ + 1 - (⌊-T⌋ - 1) := by
          simp only [K, Int.card_Icc]
          exact Int.toNat_of_nonneg (by omega)
        have hcardR : (K.card : ℝ) = (⌈T⌉ : ℝ) + 1 - ((⌊-T⌋ : ℝ) - 1) := by exact_mod_cast hcard
        linarith [Int.ceil_lt_add_one T, Int.sub_one_lt_floor (-T)]
      exact (Nat.cast_le.mpr h1).trans h2
    have hsplit_Kne : ∑ k ∈ K_ne, g (pt k) =
        (∑ k ∈ K_even, g (pt k)) + (∑ k ∈ K_odd, g (pt k)) := by
      rw [← Finset.sum_filter_add_sum_filter_not K_ne (fun k => k % 2 = 0)]
    calc (∫ t in E, g t)
        ≤ ∑ k ∈ K, ∫ t in (E ∩ Set.Icc (k : ℝ) ((k : ℝ) + 1)), g t := hsum_int
      _ ≤ ∑ k ∈ K, (if k ∈ K_ne then g (pt k) + δ else 0) :=
          Finset.sum_le_sum hpiece_le
      _ = ∑ k ∈ K_ne, (g (pt k) + δ) := by
          rw [← Finset.sum_filter]
          congr 1
          ext k
          simp only [Finset.mem_filter, K_ne, and_iff_right_iff_imp]
          exact fun h => h.1
      _ = (∑ k ∈ K_ne, g (pt k)) + (K_ne.card : ℝ) * δ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (∑ k ∈ K_even, g (pt k)) + (∑ k ∈ K_odd, g (pt k)) + (2 * T + 4) * δ := by
          rw [hsplit_Kne]
          linarith [mul_le_mul_of_nonneg_right hK_card hδ.le]

/-- On `mrUSet f P Q η J` (with `1 ≤ J`), there exists `w ∈ mrI H_J (P J) (Q J)`
where `‖mrQPoly‖ > exp (-α_J * w / H_J)`. -/
theorem mrUSet_exists_large_Q_J {f : ℕ → ℂ} {P Q : ℕ → ℝ} {η : ℝ} {J : ℕ} {t : ℝ}
    (hJ : 1 ≤ J) (ht : t ∈ mrUSet f P Q η J) :
    ∃ w ∈ mrI (mrH (P 1) (Q 1) η J) (P J) (Q J),
      Real.exp (-(mrAlpha η J * (w : ℝ) / mrH (P 1) (Q 1) η J)) <
        ‖mrQPoly f (P J) (Q J) (w : ℝ) (mrH (P 1) (Q 1) η J)
            ((1 : ℂ) + (t : ℂ) * Complex.I)‖ := by
  have hstrong : ∀ j : ℕ, 1 ≤ j → j ≤ J →
      ∃ w ∈ mrI (mrH (P 1) (Q 1) η j) (P j) (Q j),
        Real.exp (-(mrAlpha η j * (w : ℝ) / mrH (P 1) (Q 1) η j)) <
          ‖mrQPoly f (P j) (Q j) (w : ℝ) (mrH (P 1) (Q 1) η j)
              ((1 : ℂ) + (t : ℂ) * Complex.I)‖ := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj1 hjJ
      have hnot : t ∉ mrTjSet f P Q η j := ht j (Finset.mem_Icc.mpr ⟨hj1, hjJ⟩)
      have hprev : ∀ i ∈ Finset.Icc 1 (j - 1),
          ∃ w ∈ mrI (mrH (P 1) (Q 1) η i) (P i) (Q i),
            Real.exp (-(mrAlpha η i * (w : ℝ) / mrH (P 1) (Q 1) η i)) <
              ‖mrQPoly f (P i) (Q i) (w : ℝ) (mrH (P 1) (Q 1) η i)
                  ((1 : ℂ) + (t : ℂ) * Complex.I)‖ := by
        intro i hi
        have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        have hij : i < j := by have := (Finset.mem_Icc.mp hi).2; omega
        exact ih i hij hi1 (by omega)
      by_contra hall
      push_neg at hall
      exact hnot ⟨hall, hprev⟩
  exact hstrong J hJ le_rfl

/-- Rewrite `mrQPoly c P Q v H (1 + it)` as `mrPrimeDyadicPoly c' (exp (v / H)) t`
when `2 ≤ H` (so `exp (1 / H) ≤ 2`). -/
theorem mrQPoly_eq_mrPrimeDyadicPoly (c : ℕ → ℂ) (P Q v H t : ℝ)
    (hH : 2 ≤ H) :
    mrQPoly c P Q v H ((1 : ℂ) + (t : ℂ) * Complex.I) =
      mrPrimeDyadicPoly
        (fun p => if P ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q ∧ (p : ℝ) < Real.exp ((v + 1) / H) then c p else 0)
        (Real.exp (v / H)) t := by
  classical
  unfold mrQPoly mrPrimeDyadicPoly
  set Y : ℝ := Real.exp (v / H)
  have hexp_invH : Real.exp (1 / H) ≤ 2 := by
    have h1 : (1 / H : ℝ) ≤ 1 / 2 := by
      rw [one_div_le_one_div (by linarith) (by norm_num)]; exact hH
    have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 4 := by
        rw [← Real.exp_nat_mul]; norm_num; exact lt_trans Real.exp_one_lt_d9 (by norm_num)
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    exact (Real.exp_le_exp.mpr h1).trans h2
  have hexp_next : Real.exp ((v + 1) / H) ≤ 2 * Y := by
    rw [show (v + 1) / H = v / H + 1 / H by ring, Real.exp_add]
    nlinarith [Real.exp_pos (v / H)]
  set S1 := (Finset.Icc 2 ⌊Q⌋₊).filter
      (fun p => Nat.Prime p ∧ P ≤ (p : ℝ) ∧ Y ≤ (p : ℝ) ∧ (p : ℝ) < Real.exp ((v + 1) / H))
  set S2 := (Finset.Icc 2 ⌊2 * Y⌋₊).filter
      (fun p => Nat.Prime p ∧ Y ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * Y)
  have hsub : S1 ⊆ S2 := by
    intro p hp
    simp only [S1, S2, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    have hp_le2Y : (p : ℝ) ≤ 2 * Y := hp.2.2.2.2.le.trans hexp_next
    exact ⟨⟨hp.1.1, Nat.le_floor hp_le2Y⟩, hp.2.1, hp.2.2.2.1, hp_le2Y⟩
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun p hp => ?_
    simp only [S1, Finset.mem_filter, Finset.mem_Icc] at hp
    have hp_leQ : (p : ℝ) ≤ Q := by
      have hQnn : 0 ≤ Q := by
        by_contra hQ
        push_neg at hQ
        have hfl : ⌊Q⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
        omega
      exact (Nat.cast_le.mpr hp.1.2).trans (Nat.floor_le hQnn)
    dsimp only
    rw [if_pos ⟨hp.2.2.1, hp_leQ, hp.2.2.2.2⟩]
  · intro p hp2 hp1
    simp only [S1, S2, Finset.mem_filter, Finset.mem_Icc] at hp1 hp2
    have hnot : ¬ (P ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q ∧ (p : ℝ) < Real.exp ((v + 1) / H)) := by
      rintro ⟨hP, hQ, hlt⟩
      exact hp1 ⟨⟨hp2.1.1, Nat.le_floor hQ⟩, hp2.2.1, hP, hp2.2.2.1, hlt⟩
    dsimp only
    rw [if_neg hnot, zero_div]

/-- Brun–Titchmarsh bound on the weighted short-interval prime sum:
`Y * ∑_{Y ≤ p < Y e^{1/H}} 1 / (p² log p) ≤ C / (H * (log Y)²)`. -/
theorem mul_sum_inv_sq_log_primes_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ (H Y : ℝ), 2 ≤ H → 4 * H ≤ Y →
        Y * (∑ p ∈ (Finset.Icc 2 ⌊2 * Y⌋₊).filter
              (fun p => Nat.Prime p ∧ Y ≤ (p : ℝ) ∧ (p : ℝ) < Y * Real.exp (1 / H)),
            (1 : ℝ) / ((p : ℝ) ^ 2 * Real.log (p : ℝ))) ≤
          C / (H * (Real.log (Y / H)) ^ 2) := by
  obtain ⟨C_bt, hC_bt_pos, hBT⟩ := card_primes_Ioc_le
  refine ⟨4 * C_bt + 4, by positivity, fun H Y hH hY => ?_⟩
  have hH_pos : 0 < H := by linarith
  have hY_pos : 0 < Y := by linarith
  have hYH_ge4 : 4 ≤ Y / H := (le_div_iff₀ hH_pos).mpr hY
  have hlog_YH_pos : 0 < Real.log (Y / H) := Real.log_pos (by linarith)
  have hlog_Y_ge : Real.log (Y / H) ≤ Real.log Y :=
    Real.log_le_log (by positivity) (div_le_self hY_pos.le (by linarith))
  have hlog_Y_pos : 0 < Real.log Y := lt_of_lt_of_le hlog_YH_pos hlog_Y_ge
  set S_p := (Finset.Icc 2 ⌊2 * Y⌋₊).filter
      (fun p => Nat.Prime p ∧ Y ≤ (p : ℝ) ∧ (p : ℝ) < Y * Real.exp (1 / H))
  -- Bound each term by `1 / (Y² * log Y)`
  have hterm : ∀ p ∈ S_p,
      (1 : ℝ) / ((p : ℝ) ^ 2 * Real.log (p : ℝ)) ≤ 1 / (Y ^ 2 * Real.log Y) := by
    intro p hp
    have hp_geY : Y ≤ (p : ℝ) := (Finset.mem_filter.mp hp).2.2.1
    have hlog_le : Real.log Y ≤ Real.log (p : ℝ) := Real.log_le_log hY_pos hp_geY
    refine one_div_le_one_div_of_le (by positivity) ?_
    exact mul_le_mul (pow_le_pow_left₀ hY_pos.le hp_geY 2) hlog_le hlog_Y_pos.le (sq_nonneg _)
  -- Count `S_p.card` via `card_primes_Ioc_le` with `N = ⌊2 * Y / H⌋₊ + 1`
  have hexp_sub : Real.exp (1 / H) - 1 ≤ 2 / H := by
    set x : ℝ := 1 / H
    have hx0 : 0 ≤ x := by positivity
    have hx_le : x ≤ 1 / 2 := by
      rw [show x = 1 / H by rfl, one_div_le_one_div hH_pos (by norm_num)]
      exact hH
    have hq := Real.exp_bound (x := x) (n := 2) (by rw [abs_of_nonneg hx0]; linarith) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
      Nat.cast_one, div_one, zero_add] at hq
    rw [abs_le, abs_of_nonneg hx0] at hq
    have hrem : x ^ 2 * ((3 : ℝ) / 4) ≤ x := by nlinarith
    have hq2 : Real.exp x - (1 + x) ≤ x ^ 2 * ((3 : ℝ) / 4) := by
      have h := hq.2
      norm_num at h
      linarith
    have h2x : 2 * x = 2 / H := by simp only [x]; ring
    linarith
  have hcard_clean : (S_p.card : ℝ) ≤ (3 * C_bt + 1) * (Y / H) / Real.log (Y / H) := by
    set M : ℕ := ⌊Y⌋₊
    set N : ℕ := ⌊2 * Y / H⌋₊ + 1
    set T_ioc := (Finset.Ioc M (M + N)).filter Nat.Prime
    have hsub : S_p ⊆ insert M T_ioc := by
      intro p hp
      simp only [S_p, T_ioc, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc] at hp ⊢
      by_cases heq : p = M
      · exact Or.inl heq
      · right
        have hgt : M < p := by
          have hge : M ≤ p := Nat.floor_le_of_le hp.2.2.1
          omega
        have hle : (p : ℝ) ≤ Y + 2 * Y / H := by
          calc (p : ℝ) ≤ Y * Real.exp (1 / H) := hp.2.2.2.le
            _ = Y + Y * (Real.exp (1 / H) - 1) := by ring
            _ ≤ Y + Y * (2 / H) := by nlinarith
            _ = Y + 2 * Y / H := by ring
        have hle_MN : p ≤ M + N := by
          have h1 : Y < (M : ℝ) + 1 := Nat.lt_floor_add_one Y
          have h2 : 2 * Y / H < (⌊2 * Y / H⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (2 * Y / H)
          have h3 : (p : ℝ) < (M + N : ℕ) + 1 := by
            push_cast [N]
            linarith
          have h4 : p < M + N + 1 := by exact_mod_cast h3
          omega
        exact ⟨⟨hgt, hle_MN⟩, hp.2.1⟩
    have hcard1 : S_p.card ≤ 1 + T_ioc.card := by
      calc S_p.card ≤ (insert M T_ioc).card := Finset.card_le_card hsub
        _ ≤ T_ioc.card + 1 := Finset.card_insert_le _ _
        _ = 1 + T_ioc.card := Nat.add_comm _ _
    have h2YH_ge8 : 8 ≤ 2 * Y / H := by
      have : 2 * (Y / H) = 2 * Y / H := by ring
      linarith
    have hN_ge2 : 2 ≤ N := by
      have : 8 ≤ ⌊2 * Y / H⌋₊ := Nat.le_floor h2YH_ge8
      omega
    have hbt := hBT M N hN_ge2
    have hN_ge_YH : Y / H ≤ (N : ℝ) := by
      have : 2 * Y / H < (N : ℝ) := by
        push_cast [N]; exact Nat.lt_floor_add_one (2 * Y / H)
      have : 2 * (Y / H) = 2 * Y / H := by ring
      linarith
    have hN_le_3YH : (N : ℝ) ≤ 3 * (Y / H) := by
      have hfl : (⌊2 * Y / H⌋₊ : ℝ) ≤ 2 * Y / H := Nat.floor_le (by positivity)
      have h2eq : 2 * (Y / H) = 2 * Y / H := by ring
      push_cast [N]
      linarith
    have hlog_N : Real.log (Y / H) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by positivity) hN_ge_YH
    have h1_le : (1 : ℝ) ≤ (Y / H) / Real.log (Y / H) := by
      rw [one_le_div hlog_YH_pos]
      linarith [Real.log_le_sub_one_of_pos (show 0 < Y / H by positivity)]
    have hbt_clean : (T_ioc.card : ℝ) ≤ 3 * C_bt * (Y / H) / Real.log (Y / H) := by
      calc (T_ioc.card : ℝ) ≤ C_bt * (N : ℝ) / Real.log (N : ℝ) := hbt
        _ ≤ C_bt * (3 * (Y / H)) / Real.log (Y / H) := by
            refine div_le_div₀ (by positivity) ?_ hlog_YH_pos hlog_N
            exact mul_le_mul_of_nonneg_left hN_le_3YH hC_bt_pos.le
        _ = 3 * C_bt * (Y / H) / Real.log (Y / H) := by ring
    have hcard1R : (S_p.card : ℝ) ≤ 1 + (T_ioc.card : ℝ) := by exact_mod_cast hcard1
    calc (S_p.card : ℝ) ≤ 1 + (T_ioc.card : ℝ) := hcard1R
      _ ≤ (Y / H) / Real.log (Y / H) + 3 * C_bt * (Y / H) / Real.log (Y / H) :=
          add_le_add h1_le hbt_clean
      _ = (3 * C_bt + 1) * (Y / H) / Real.log (Y / H) := by ring
  calc Y * (∑ p ∈ S_p, (1 : ℝ) / ((p : ℝ) ^ 2 * Real.log (p : ℝ)))
      ≤ Y * (∑ _p ∈ S_p, 1 / (Y ^ 2 * Real.log Y)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) hY_pos.le
    _ = Y * ((S_p.card : ℝ) * (1 / (Y ^ 2 * Real.log Y))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Y * (((3 * C_bt + 1) * (Y / H) / Real.log (Y / H)) * (1 / (Y ^ 2 * Real.log Y))) := by
        gcongr
    _ = (3 * C_bt + 1) / (H * Real.log (Y / H) * Real.log Y) := by
        field_simp [hY_pos.ne', hH_pos.ne', hlog_YH_pos.ne', hlog_Y_pos.ne']; ring
    _ ≤ (3 * C_bt + 1) / (H * (Real.log (Y / H)) ^ 2) := by
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        rw [sq, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_Y_ge hlog_YH_pos.le) hH_pos.le
    _ ≤ (4 * C_bt + 4) / (H * (Real.log (Y / H)) ^ 2) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare.Section83
