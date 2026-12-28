import Mathlib
import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Specs.LogAveragedElliott
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSums
import ErdosDiscrepancy.Impl.LogAveragedElliott.AffineInvariance
import ErdosDiscrepancy.Impl.LogAveragedElliott.PrimeAveraging
import ErdosDiscrepancy.Impl.LogAveragedElliott.EntropyDecrement
import ErdosDiscrepancy.Impl.LogAveragedElliott.Hoeffding
import ErdosDiscrepancy.Impl.LogAveragedElliott.CircleMethod
import ErdosDiscrepancy.Impl.LogAveragedElliott.RestrictionPrimes

/-!
# Theorem 2.3: Contradiction Assembly (`arXiv:1509.05422v4`, §§2–3)

This file assembles the components `M02D`–`M02J` (Proposition 2.4, Lemma 2.5,
Proposition 2.6 + discretisation, Lemma 3.2, Lemma 3.3, Lemma 3.5, Lemma 3.6,
and Lemma 3.7 of Tao, *The logarithmically averaged Chowla and Elliott conjectures
for two-point correlations*, `arXiv:1509.05422v4`) to prove `Theorem23Statement`.
-/

noncomputable section

open scoped Classical BigOperators
open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Specs.LogAveragedElliott

namespace ErdosDiscrepancy.Impl.LogAveragedElliott

namespace ContradictionAux

/-! ### Section 1: Harmonic mass and logarithmic expectation estimates -/

lemma sum_Ioc_inv_le_log (M N : ℕ) (hM : 1 ≤ M) (hMN : M ≤ N) :
    ∑ n ∈ Finset.Ioc M N, (1 : ℝ) / (n : ℝ) ≤ Real.log (N : ℝ) - Real.log (M : ℝ) := by
  induction N, hMN using Nat.le_induction with
  | base =>
    simp only [Finset.Ioc_self, Finset.sum_empty, sub_self, le_refl]
  | succ N hMN ih =>
    rw [Finset.sum_Ioc_succ_top hMN]
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hN1pos : (0 : ℝ) < (N : ℝ) + 1 := by linarith
    have hstep : (1 : ℝ) / ((N + 1 : ℕ) : ℝ) ≤
        Real.log ((N + 1 : ℕ) : ℝ) - Real.log (N : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hNpos hN1pos)
      rw [Real.log_div hNpos.ne' hN1pos.ne'] at h1
      have h2 : (N : ℝ) / ((N : ℝ) + 1) - 1 = -(1 / ((N : ℝ) + 1)) := by
        field_simp
      rw [h2] at h1
      push_cast
      linarith
    linarith

lemma log_two_lt_one : Real.log 2 < 1 := by
  have h := Real.log_two_lt_d9
  linarith

lemma log_four_lt_two : Real.log 4 < 2 := by
  have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
  rw [h4, Real.log_pow]
  push_cast
  linarith [log_two_lt_one]

lemma harmonicMass_le_two_log {x ω : ℝ} (hω : 16 ≤ ω) (hωx : ω ≤ x)
    (hωlog : ω ≤ x / Real.log x) :
    harmonicMass x ω ≤ 2 * Real.log ω := by
  have hωpos : 0 < ω := by linarith
  have hxpos : 0 < x := by linarith
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog16 : 2 < Real.log 16 := by
    have h16 : (16 : ℝ) = 2 ^ 4 := by norm_num
    rw [h16, Real.log_pow]
    push_cast
    linarith
  have hlogx_gt2 : 2 < Real.log x :=
    lt_of_lt_of_le hlog16 (Real.log_le_log (by norm_num) (by linarith))
  have hlogx_pos : 0 < Real.log x := by linarith
  have hxω_ge2 : 2 ≤ x / ω := by
    have h1 : Real.log x ≤ x / ω := by
      rw [le_div_iff₀ hωpos]
      have h2 := (le_div_iff₀ hlogx_pos).mp hωlog
      linarith
    linarith
  set M : ℕ := ⌊x / ω⌋₊ with hMdef
  set N : ℕ := ⌊x⌋₊ with hNdef
  have hM2 : 2 ≤ M := Nat.le_floor hxω_ge2
  have hM1 : 1 ≤ M := by omega
  have hMN : M ≤ N := Nat.floor_mono (div_le_self hxpos.le (by linarith))
  have hNle : (N : ℝ) ≤ x := Nat.floor_le hxpos.le
  have hMgt : x / ω - 1 < (M : ℝ) := by
    have := Nat.lt_floor_add_one (x / ω)
    rw [← hMdef] at this
    linarith
  have hMhalf : (x / ω) / 2 ≤ (M : ℝ) := by linarith
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hmass : harmonicMass x ω ≤ Real.log (N : ℝ) - Real.log (M : ℝ) :=
    sum_Ioc_inv_le_log M N hM1 hMN
  have hratio : (N : ℝ) / (M : ℝ) ≤ 2 * ω := by
    rw [div_le_iff₀ hMpos]
    have h1 := mul_le_mul_of_nonneg_left hMhalf (show (0 : ℝ) ≤ 2 * ω by positivity)
    have h2 : 2 * ω * (x / ω / 2) = x := by field_simp; ring
    linarith
  have hlog_sub : Real.log (N : ℝ) - Real.log (M : ℝ) ≤ Real.log ω + Real.log 2 := by
    rw [← Real.log_div hNpos.ne' hMpos.ne']
    have h1 := Real.log_le_log (div_pos hNpos hMpos) hratio
    rw [Real.log_mul two_ne_zero hωpos.ne'] at h1
    linarith
  have hlogω_ge : Real.log 2 ≤ Real.log ω :=
    Real.log_le_log (by norm_num) (by linarith)
  linarith

lemma half_log_le_harmonicMass {x ω : ℝ} (hω : 16 ≤ ω) (hωx : ω ≤ x) :
    Real.log ω / 2 ≤ harmonicMass x ω := by
  have h1 := AffineInvariance.log_le_mass (x := x) (ω := ω) (by linarith) hωx
  have h2 : Real.log 4 ≤ Real.log ω := Real.log_le_log (by norm_num) (by linarith)
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast; ring
  linarith

lemma norm_logExpect_le_sum (x ω : ℝ) (hW : 0 < harmonicMass x ω) (f : ℕ → ℂ) :
    ‖logExpect x ω f‖ ≤
      (∑ n ∈ logSupport x ω, logWeight n * ‖f n‖) / harmonicMass x ω := by
  unfold logExpect logSupport logWeight
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hW.le]
  refine div_le_div_of_nonneg_right ?_ hW.le
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
  rw [norm_div, Complex.norm_natCast]
  have hnpos : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [one_div, inv_mul_eq_div]

lemma logExpect_sub (x ω : ℝ) (f g : ℕ → ℂ) :
    logExpect x ω (fun n => f n - g n) = logExpect x ω f - logExpect x ω g := by
  unfold logExpect
  rw [← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [sub_div]

lemma logExpect_real_eq (x ω : ℝ) (f : ℕ → ℝ) :
    logExpect x ω (fun n => (f n : ℂ)) =
      (((∑ n ∈ logSupport x ω, logWeight n * f n) / harmonicMass x ω : ℝ) : ℂ) := by
  unfold logExpect logSupport logWeight
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [one_div, inv_mul_eq_div]

/-! ### Section 2: Entropy chain rule and Markov inequality on good values of `X_H` -/

lemma condEntropyAt_eq_entropyOf_filter {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset ℕ) (w : ℕ → ℝ) (f : ℕ → α) (g : ℕ → β) (a : α) :
    condEntropyAt s w f g a = entropyOf (s.filter (fun n => f n = a)) w g := by
  unfold condEntropyAt entropyOf
  set sa := s.filter (fun n => f n = a) with hsa
  have hW : ∑ n ∈ s, (if f n = a then w n else 0) = ∑ n ∈ sa, w n := by
    rw [hsa, Finset.sum_filter]
  have hnum : ∀ b : β,
      ∑ n ∈ s.filter (fun n => g n = b), (if f n = a then w n else 0) =
        ∑ n ∈ sa.filter (fun n => g n = b), w n := by
    intro b
    rw [← Finset.sum_filter, hsa, Finset.filter_filter, Finset.filter_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext n
    simp only [Finset.mem_filter]
    tauto
  simp_rw [hW, hnum]
  refine (Finset.sum_subset (Finset.image_subset_image (Finset.filter_subset _ _)) ?_).symm
  intro b _ hb
  have hempty : sa.filter (fun n => g n = b) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro n hn hgb
    exact hb (Finset.mem_image.2 ⟨n, hn, hgb⟩)
  rw [hempty, Finset.sum_empty, zero_div]
  simp [shannonTerm]

lemma condEntropyAt_le_log_card {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype β]
    {s : Finset ℕ} {w : ℕ → ℝ} (hw : ∀ n ∈ s, 0 < w n)
    (f : ℕ → α) (g : ℕ → β) {a : α} (ha : a ∈ s.image f) :
    condEntropyAt s w f g a ≤ Real.log (Fintype.card β : ℝ) := by
  rw [condEntropyAt_eq_entropyOf_filter]
  obtain ⟨n₀, hn₀, rfl⟩ := Finset.mem_image.1 ha
  have hsane : (s.filter (fun n => f n = f n₀)).Nonempty :=
    ⟨n₀, Finset.mem_filter.2 ⟨hn₀, rfl⟩⟩
  have hwa : ∀ n ∈ s.filter (fun n => f n = f n₀), 0 < w n :=
    fun n hn => hw n (Finset.mem_filter.1 hn).1
  have h := EntropyAux.entropy_le_log_card hwa hsane g Finset.univ (fun _ _ => Finset.mem_univ _)
  simpa only [Finset.card_univ] using h

lemma jointEntropyOf_eq_chain_rule {α β : Type*} [DecidableEq α] [DecidableEq β]
    {s : Finset ℕ} {w : ℕ → ℝ} (hw : ∀ n ∈ s, 0 < w n) (hs : s.Nonempty)
    (f : ℕ → α) (g : ℕ → β) :
    jointEntropyOf s w f g =
      entropyOf s w f + ∑ a ∈ s.image f, probOf s w f a * condEntropyAt s w f g a := by
  have hWpos : 0 < ∑ n ∈ s, w n := Finset.sum_pos hw hs
  -- Rewrite joint entropy via `EntropyAux.entropy_eq`
  unfold jointEntropyOf
  rw [EntropyAux.entropy_eq hw (fun n => (f n, g n))]
  rw [EntropyAux.entropy_eq hw f]
  -- Group both sums fiberwise by `f n`
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := s.image f)
    (fun n hn => Finset.mem_image_of_mem f hn)]
  conv_rhs =>
    rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := s.image f)
      (fun n hn => Finset.mem_image_of_mem f hn)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a ha => ?_
  set sa := s.filter (fun n => f n = a) with hsa
  obtain ⟨n₀, hn₀, rfl⟩ := Finset.mem_image.1 ha
  have hsane : sa.Nonempty := ⟨n₀, Finset.mem_filter.2 ⟨hn₀, rfl⟩⟩
  have hwa : ∀ n ∈ sa, 0 < w n := fun n hn => hw n (Finset.mem_filter.1 hn).1
  have hWapos : 0 < ∑ n ∈ sa, w n := Finset.sum_pos hwa hsane
  have hpa_pos : 0 < probOf s w f (f n₀) := EntropyAux.probOf_pos hw f hn₀
  rw [condEntropyAt_eq_entropyOf_filter, ← hsa, EntropyAux.entropy_eq hwa g]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hfn : f n = f n₀ := (Finset.mem_filter.1 hn).2
  have hns : n ∈ s := (Finset.mem_filter.1 hn).1
  have hpab_pos : 0 < probOf s w (fun m => (f m, g m)) (f n, g n) :=
    EntropyAux.probOf_pos hw (fun m => (f m, g m)) hns
  have hpba_pos : 0 < probOf sa w g (g n) := EntropyAux.probOf_pos hwa g hn
  -- Relate `probOf s w (f, g) (f n, g n)` to `probOf s w f (f n₀) * probOf sa w g (g n)`
  have hprod : probOf s w (fun m => (f m, g m)) (f n, g n) =
      probOf s w f (f n₀) * probOf sa w g (g n) := by
    unfold probOf
    have hflt : s.filter (fun m => (f m, g m) = (f n, g n)) =
        sa.filter (fun m => g m = g n) := by
      ext m
      simp only [hsa, Finset.mem_filter, Prod.mk.injEq, hfn]
      tauto
    rw [hflt, ← hsa, div_mul_div_comm, mul_comm (∑ m ∈ sa, w m),
      mul_div_mul_right _ _ hWapos.ne']
  rw [hprod, Real.log_mul hpa_pos.ne' hpba_pos.ne', hfn]
  have hpa_def : probOf s w f (f n₀) = (∑ m ∈ sa, w m) / (∑ m ∈ s, w m) := rfl
  rw [hpa_def]
  have hWne : (∑ m ∈ s, w m) ≠ 0 := hWpos.ne'
  have hWane : (∑ m ∈ sa, w m) ≠ 0 := hWapos.ne'
  field_simp [hWne, hWane]
  ring

lemma mutualInfoOf_eq_sum_condEntropy {α β : Type*} [DecidableEq α] [DecidableEq β]
    {s : Finset ℕ} {w : ℕ → ℝ} (hw : ∀ n ∈ s, 0 < w n) (hs : s.Nonempty)
    (f : ℕ → α) (g : ℕ → β) :
    mutualInfoOf s w f g =
      ∑ a ∈ s.image f, probOf s w f a * (entropyOf s w g - condEntropyAt s w f g a) := by
  unfold mutualInfoOf
  rw [jointEntropyOf_eq_chain_rule hw hs f g]
  have hsum : ∑ a ∈ s.image f, probOf s w f a * entropyOf s w g = entropyOf s w g := by
    rw [← Finset.sum_mul, EntropyAux.sum_probOf hw hs f, one_mul]
  have hsub : ∑ a ∈ s.image f, probOf s w f a * (entropyOf s w g - condEntropyAt s w f g a) =
      (∑ a ∈ s.image f, probOf s w f a * entropyOf s w g) -
        ∑ a ∈ s.image f, probOf s w f a * condEntropyAt s w f g a := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [hsub, hsum]
  ring

lemma entropy_YH_ge_log_sub_log_two (ε : ℝ) (H : ℕ) (x ω : ℝ)
    (hW : (PHprod ε H : ℝ) ^ 2 ≤ harmonicMass x ω) :
    Real.log (PHprod ε H : ℝ) - Real.log 2 ≤
      entropyOf (logSupport x ω) logWeight (YH ε H) := by
  set P : ℕ := PHprod ε H with hP
  have hPpos : 0 < P := PHprod_pos ε H
  have hPR : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hPpos
  have hW0 : 0 < harmonicMass x ω := lt_of_lt_of_le (by positivity) hW
  set s := logSupport x ω with hs
  have hw : ∀ n ∈ s, 0 < logWeight n := EntropyAux.logWeight_pos x ω
  have hsne : s.Nonempty := EntropyAux.logSupport_nonempty x ω hW0
  set Y := YH ε H with hY
  have hcard : Fintype.card (ZMod (PHprod ε H)) = P := by rw [ZMod.card, hP]
  have hsum1 : ∑ r : ZMod (PHprod ε H), probOf s logWeight Y r = 1 := by
    rw [← EntropyAux.sum_probOf hw hsne Y]
    refine (Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_).symm
    exact EntropyAux.probOf_eq_zero Y hr
  have hpr : ∀ r : ZMod (PHprod ε H), probOf s logWeight Y r ≤ 2 / (P : ℝ) := by
    intro r
    have hdiff : ∀ r' : ZMod (PHprod ε H),
        probOf s logWeight Y r - (P : ℝ) / harmonicMass x ω ≤ probOf s logWeight Y r' := by
      intro r'
      set m : ℕ := (r - r').val with hm
      have hmP : m ≤ P := by rw [hm, hP]; exact (ZMod.val_lt _).le
      have hcast : (m : ZMod (PHprod ε H)) = r - r' := by rw [hm, ZMod.natCast_zmod_val]
      have h1 := EntropyAux.probOf_shift x ω Y m r hW0
      rw [← hs] at h1
      have h2 : probOf s logWeight (fun n => Y (n + m)) r = probOf s logWeight Y r' := by
        have e : ∀ n : ℕ, (Y (n + m) = r) ↔ (Y n = r') := by
          intro n
          rw [hY]
          unfold YH
          rw [Nat.cast_add, hcast]
          constructor
          · intro h3; linear_combination h3
          · intro h3; linear_combination h3
        unfold probOf
        congr 1
        refine Finset.sum_congr ?_ fun _ _ => rfl
        exact Finset.filter_congr fun n _ => e n
      rw [h2] at h1
      have h3 : (m : ℝ) / harmonicMass x ω ≤ (P : ℝ) / harmonicMass x ω :=
        div_le_div_of_nonneg_right (by exact_mod_cast hmP) hW0.le
      linarith [(abs_le.1 h1).1]
    have h1 := Finset.sum_le_sum (s := Finset.univ) fun r' _ => hdiff r'
    rw [hsum1, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul] at h1
    have h2 : (P : ℝ) * ((P : ℝ) / harmonicMass x ω) ≤ 1 := by
      rw [mul_div_assoc', div_le_one hW0]
      rwa [← pow_two]
    rw [le_div_iff₀ hPR, mul_sub] at *
    linarith
  rw [EntropyAux.entropy_eq hw]
  have e : Real.log (P : ℝ) - Real.log 2 =
      ∑ n ∈ s, logWeight n / (∑ m ∈ s, logWeight m) * (Real.log (P : ℝ) - Real.log 2) := by
    rw [← Finset.sum_mul, EntropyAux.sum_mu hw hsne, one_mul]
  rw [e]
  refine Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_left ?_
    (div_nonneg (hw n hn).le (Finset.sum_nonneg fun m hm => (hw m hm).le))
  have h1 := Real.log_le_log (EntropyAux.probOf_pos hw Y hn) (hpr (Y n))
  rw [Real.log_div (by norm_num) hPR.ne'] at h1
  linarith

/-- Combining entropy decrement, Markov's inequality, and weak uniform distribution to bound
the total probability of a per-fiber exceptional event `Y n ∈ E (X n)`. -/
lemma prob_bad_event_le {α : Type*} [DecidableEq α]
    (ε : ℝ) (H : ℕ) (x ω δ_wu δ₀ : ℝ)
    (hδ_wu : 0 < δ_wu) (hδ₀ : 0 < δ₀) (hH : (2 : ℝ) ≤ H)
    (hW : (PHprod ε H : ℝ) ^ 2 ≤ harmonicMass x ω)
    (X : ℕ → α)
    (E : α → Finset (ZMod (PHprod ε H)))
    (hMI : mutualInfoOf (logSupport x ω) logWeight X (YH ε H) ≤
      (δ_wu * δ₀ / 2) * (H : ℝ) / Real.log H)
    (hlog2 : Real.log 2 ≤ (δ_wu * δ₀ / 2) * (H : ℝ) / Real.log H)
    (hgood : ∀ xval ∈ (logSupport x ω).image X,
      entropyOf (logSupport x ω) logWeight (YH ε H) -
          condEntropyAt (logSupport x ω) logWeight X (YH ε H) xval
        ≤ δ₀ * (H : ℝ) / Real.log H →
      condProb (logSupport x ω) logWeight X xval (fun n => YH ε H n ∈ E xval) ≤ δ_wu) :
    (∑ n ∈ (logSupport x ω).filter (fun n => YH ε H n ∈ E (X n)), logWeight n) /
        harmonicMass x ω ≤ 2 * δ_wu := by
  set s := logSupport x ω with hs
  set w := logWeight with hwdef
  set Y := YH ε H with hY
  have hPpos : 0 < PHprod ε H := PHprod_pos ε H
  have hPR : (0 : ℝ) < (PHprod ε H : ℝ) := by exact_mod_cast hPpos
  have hW0 : 0 < harmonicMass x ω := lt_of_lt_of_le (by positivity) hW
  have hWeq : ∑ n ∈ s, w n = harmonicMass x ω := rfl
  have hw : ∀ n ∈ s, 0 < w n := EntropyAux.logWeight_pos x ω
  have hsne : s.Nonempty := EntropyAux.logSupport_nonempty x ω hW0
  have hHpos : (0 : ℝ) < (H : ℝ) := by linarith
  have hlH : 0 < Real.log (H : ℝ) := Real.log_pos (by linarith)
  set T : ℝ := δ₀ * (H : ℝ) / Real.log (H : ℝ) with hT
  have hTpos : 0 < T := by positivity
  -- Fiberwise decomposition by `X n`
  have hfib : (∑ n ∈ s.filter (fun n => Y n ∈ E (X n)), w n) / harmonicMass x ω =
      ∑ xval ∈ s.image X,
        probOf s w X xval * condProb s w X xval (fun n => Y n ∈ E xval) := by
    rw [← hWeq, Finset.sum_div]
    rw [← Finset.sum_fiberwise_of_maps_to (g := X) (t := s.image X)
      (fun n hn => Finset.mem_image_of_mem X (Finset.mem_filter.1 hn).1)]
    refine Finset.sum_congr rfl fun xval hxval => ?_
    obtain ⟨n₀, hn₀, rfl⟩ := Finset.mem_image.1 hxval
    have hWapos : 0 < ∑ n ∈ s.filter (fun n => X n = X n₀), w n :=
      Finset.sum_pos (fun n hn => hw n (Finset.mem_filter.1 hn).1)
        ⟨n₀, Finset.mem_filter.2 ⟨hn₀, rfl⟩⟩
    unfold probOf condProb
    rw [← Finset.sum_div, div_mul_div_comm, mul_comm (∑ n ∈ s.filter (fun n => X n = X n₀), w n),
      mul_div_mul_right _ _ hWapos.ne']
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext n
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hns, hYE⟩, hXn⟩
      exact ⟨hns, hXn, by rwa [← hXn]⟩
    · rintro ⟨hns, hXn, hYE⟩
      exact ⟨⟨hns, by rwa [hXn]⟩, hXn⟩
  rw [hfib]
  -- Split `s.image X` into good and bad values of `X`
  set goodPred : α → Prop := fun xval =>
    entropyOf s w Y - condEntropyAt s w X Y xval ≤ T
  rw [← Finset.sum_filter_add_sum_filter_not (s.image X) goodPred]
  -- Good values contribute at most `δ_wu`
  have hgood_sum : ∑ xval ∈ (s.image X).filter goodPred,
      probOf s w X xval * condProb s w X xval (fun n => Y n ∈ E xval) ≤ δ_wu := by
    calc ∑ xval ∈ (s.image X).filter goodPred,
          probOf s w X xval * condProb s w X xval (fun n => Y n ∈ E xval)
        ≤ ∑ xval ∈ (s.image X).filter goodPred, probOf s w X xval * δ_wu := by
          refine Finset.sum_le_sum fun xval hxval => ?_
          rw [Finset.mem_filter] at hxval
          exact mul_le_mul_of_nonneg_left (hgood xval hxval.1 hxval.2)
            (EntropyAux.probOf_nonneg hw X xval)
      _ = (∑ xval ∈ (s.image X).filter goodPred, probOf s w X xval) * δ_wu :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ xval ∈ s.image X, probOf s w X xval) * δ_wu := by
          refine mul_le_mul_of_nonneg_right ?_ hδ_wu.le
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun xval _ _ => EntropyAux.probOf_nonneg hw X xval
      _ = δ_wu := by rw [EntropyAux.sum_probOf hw hsne X, one_mul]
  -- Bad values contribute at most `δ_wu` via Markov's inequality
  have hbad_sum : ∑ xval ∈ (s.image X).filter (fun xval => ¬ goodPred xval),
      probOf s w X xval * condProb s w X xval (fun n => Y n ∈ E xval) ≤ δ_wu := by
    have hcond_le1 : ∀ xval ∈ s.image X,
        condProb s w X xval (fun n => Y n ∈ E xval) ≤ 1 := by
      intro xval _
      unfold condProb
      refine div_le_one_of_le₀ ?_ (Finset.sum_nonneg fun n hn => (hw n (Finset.mem_filter.1 hn).1).le)
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_
        fun n hn _ => (hw n (Finset.mem_filter.1 hn).1).le
      intro n hn
      simp only [Finset.mem_filter] at hn ⊢
      exact ⟨hn.1, hn.2.1⟩
    have hle_prob : ∑ xval ∈ (s.image X).filter (fun xval => ¬ goodPred xval),
          probOf s w X xval * condProb s w X xval (fun n => Y n ∈ E xval) ≤
        ∑ xval ∈ (s.image X).filter (fun xval => ¬ goodPred xval), probOf s w X xval := by
      refine Finset.sum_le_sum fun xval hxval => ?_
      rw [Finset.mem_filter] at hxval
      have := mul_le_mul_of_nonneg_left (hcond_le1 xval hxval.1)
        (EntropyAux.probOf_nonneg hw X xval)
      linarith
    -- Nonnegativity of `D(xval) := H(Y) - H(Y|X=xval) + log 2`
    have hHY : Real.log (PHprod ε H : ℝ) - Real.log 2 ≤ entropyOf s w Y :=
      entropy_YH_ge_log_sub_log_two ε H x ω hW
    have hDnonneg : ∀ xval ∈ s.image X,
        0 ≤ entropyOf s w Y - condEntropyAt s w X Y xval + Real.log 2 := by
      intro xval hxval
      have hce := condEntropyAt_le_log_card hw X Y hxval
      rw [ZMod.card] at hce
      linarith
    have hDsum : ∑ xval ∈ s.image X,
        probOf s w X xval * (entropyOf s w Y - condEntropyAt s w X Y xval + Real.log 2) =
        mutualInfoOf s w X Y + Real.log 2 := by
      have hsplit : ∀ xval,
          probOf s w X xval * (entropyOf s w Y - condEntropyAt s w X Y xval + Real.log 2) =
          probOf s w X xval * (entropyOf s w Y - condEntropyAt s w X Y xval) +
            probOf s w X xval * Real.log 2 := fun _ => by ring
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, EntropyAux.sum_probOf hw hsne X, one_mul,
        ← mutualInfoOf_eq_sum_condEntropy hw hsne X Y]
    have hmarkov : T * ∑ xval ∈ (s.image X).filter (fun xval => ¬ goodPred xval),
          probOf s w X xval ≤
        mutualInfoOf s w X Y + Real.log 2 := by
      rw [Finset.mul_sum, ← hDsum]
      calc ∑ xval ∈ (s.image X).filter (fun xval => ¬ goodPred xval), T * probOf s w X xval
          ≤ ∑ xval ∈ (s.image X).filter (fun xval => ¬ goodPred xval),
              probOf s w X xval * (entropyOf s w Y - condEntropyAt s w X Y xval + Real.log 2) := by
            refine Finset.sum_le_sum fun xval hxval => ?_
            rw [Finset.mem_filter] at hxval
            have hgt : T < entropyOf s w Y - condEntropyAt s w X Y xval := not_le.1 hxval.2
            have hlog2pos : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
            have h1 := mul_le_mul_of_nonneg_left (show T ≤ entropyOf s w Y -
              condEntropyAt s w X Y xval + Real.log 2 by linarith)
              (EntropyAux.probOf_nonneg hw X xval)
            linarith
        _ ≤ ∑ xval ∈ s.image X,
              probOf s w X xval * (entropyOf s w Y - condEntropyAt s w X Y xval + Real.log 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun xval hxval _ => mul_nonneg (EntropyAux.probOf_nonneg hw X xval)
                (hDnonneg xval hxval)
    have hrhs : mutualInfoOf s w X Y + Real.log 2 ≤ δ_wu * T := by
      have e : (δ_wu * δ₀ / 2) * (H : ℝ) / Real.log (H : ℝ) +
          (δ_wu * δ₀ / 2) * (H : ℝ) / Real.log (H : ℝ) = δ_wu * T := by
        rw [hT]; ring
      linarith
    have hbad_prob : ∑ xval ∈ (s.image X).filter (fun xval => ¬ goodPred xval),
        probOf s w X xval ≤ δ_wu := by
      have hmul : T * ∑ xval ∈ (s.image X).filter (fun xval => ¬ goodPred xval),
          probOf s w X xval ≤ T * δ_wu := by linarith
      exact le_of_mul_le_mul_left hmul hTpos
    exact hle_prob.trans hbad_prob
  linarith

/-! ### Section 3: Algebraic & analytic identities for `prop26SumRounded`, `Fval`, `FvalMean` -/

lemma prop26SumRounded_eq_Fval (a : ℕ) (b h : ℤ) (ε : ℝ) (H : ℕ) (g₁ g₂ : ℕ → ℂ) (n : ℕ) :
    prop26SumRounded a b h ε H g₁ g₂ n =
      Fval a b h ε H g₁ g₂ (XH a ε H g₁ g₂ n) (YH ε H n) := by
  unfold prop26SumRounded Fval
  refine Finset.sum_congr rfl fun p hp => ?_
  congr 1
  have hp_dvd : p ∣ PHprod ε H := Finset.dvd_prod_of_mem _ hp
  refine Finset.sum_congr rfl fun j hj => ?_
  have hmod_equiv :
      Int.ModEq ((a : ℤ) * (p : ℤ)) ((a : ℤ) * (n : ℤ) + (j : ℤ)) ((p : ℤ) * b) ↔
      Int.ModEq ((a : ℤ) * (p : ℤ))
        ((a : ℤ) * (((YH ε H n).val : ℕ) : ℤ) + (j : ℤ)) ((p : ℤ) * b) := by
    have hval : (YH ε H n).val = n % PHprod ε H := by
      unfold YH; exact ZMod.val_natCast n
    have h1 : Int.ModEq (p : ℤ) (((YH ε H n).val : ℕ) : ℤ) (n : ℤ) := by
      rw [hval, Int.natCast_mod]
      exact (Int.mod_modEq (n : ℤ) (PHprod ε H : ℤ)).of_dvd (by exact_mod_cast hp_dvd)
    have h2 : Int.ModEq ((a : ℤ) * (p : ℤ))
        ((a : ℤ) * (((YH ε H n).val : ℕ) : ℤ) + (j : ℤ))
        ((a : ℤ) * (n : ℤ) + (j : ℤ)) :=
      (Int.ModEq.mul_left' h1).add_right _
    exact ⟨fun e => h2.trans e, fun e => h2.symm.trans e⟩
  by_cases hcond : (1 ≤ (j : ℤ) + (p : ℤ) * h ∧ (j : ℤ) + (p : ℤ) * h ≤ (H : ℤ)) ∧
      Int.ModEq ((a : ℤ) * (p : ℤ)) ((a : ℤ) * (n : ℤ) + (j : ℤ)) ((p : ℤ) * b)
  · have hcond' : (1 ≤ (j : ℤ) + (p : ℤ) * h ∧ (j : ℤ) + (p : ℤ) * h ≤ (H : ℤ)) ∧
        Int.ModEq ((a : ℤ) * (p : ℤ))
          ((a : ℤ) * (((YH ε H n).val : ℕ) : ℤ) + (j : ℤ)) ((p : ℤ) * b) :=
      ⟨hcond.1, hmod_equiv.mp hcond.2⟩
    rw [if_pos hcond, if_pos hcond']
    unfold XH
    dsimp only
    have hk_mem : ((j : ℤ) + (p : ℤ) * h).toNat ∈ Finset.Icc 1 H := by
      rw [Finset.mem_Icc]
      omega
    rw [if_pos hj, if_pos hk_mem]
    have e1 : ((a : ℤ) * (n : ℤ) + (j : ℤ)).toNat = a * n + j := by omega
    have e2 : ((a : ℤ) * (n : ℤ) + (j : ℤ) + (p : ℤ) * h).toNat =
        a * n + ((j : ℤ) + (p : ℤ) * h).toNat := by omega
    rw [e1, e2]
  · have hcond' : ¬ ((1 ≤ (j : ℤ) + (p : ℤ) * h ∧ (j : ℤ) + (p : ℤ) * h ≤ (H : ℤ)) ∧
        Int.ModEq ((a : ℤ) * (p : ℤ))
          ((a : ℤ) * (((YH ε H n).val : ℕ) : ℤ) + (j : ℤ)) ((p : ℤ) * b)) := by
      intro h'; exact hcond ⟨h'.1, hmod_equiv.mpr h'.2⟩
    rw [if_neg hcond, if_neg hcond']

lemma norm_Fval_le (a : ℕ) (b h : ℤ) (ε : ℝ) (H : ℕ) (g₁ g₂ : ℕ → ℂ)
    (ha : 1 ≤ a) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hH2 : 2 ≤ H) (hH4 : 4 / ε ^ 4 ≤ (H : ℝ))
    (hg₁ : ∀ n : ℕ, 1 ≤ n → ‖g₁ n‖ = 1) (hg₂ : ∀ n : ℕ, 1 ≤ n → ‖g₂ n‖ = 1)
    (n : ℕ) (y : ZMod (PHprod ε H)) :
    ‖Fval a b h ε H g₁ g₂ (XH a ε H g₁ g₂ n) y‖ ≤ 108 * (H : ℝ) / Real.log (H : ℝ) := by
  have he2 : 0 < ε ^ 2 := by positivity
  have he21 : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε1
  have hlogH : 0 < Real.log (H : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < H by omega))
  have hx1 : ∀ j : ℕ, 1 ≤ j → ‖(XH a ε H g₁ g₂ n).1 j‖ ≤ 3 := by
    intro j hj
    unfold XH; dsimp only
    split_ifs
    · exact norm_roundLattice_le hε hε1 (hg₁ _ (by omega))
    · simp
  have hx2 : ∀ j : ℕ, 1 ≤ j → ‖(XH a ε H g₁ g₂ n).2 j‖ ≤ 3 := by
    intro j hj
    unfold XH; dsimp only
    split_ifs
    · exact norm_roundLattice_le hε hε1 (hg₂ _ (by omega))
    · simp
  have hterm : ∀ p ∈ primesPH ε H,
      ‖starRingEnd ℂ (g₁ p * g₂ p) *
        ∑ j ∈ Finset.Icc 1 H,
          if (1 ≤ (j : ℤ) + (p : ℤ) * h ∧ (j : ℤ) + (p : ℤ) * h ≤ (H : ℤ)) ∧
              Int.ModEq ((a : ℤ) * (p : ℤ))
                ((a : ℤ) * ((y.val : ℕ) : ℤ) + (j : ℤ)) ((p : ℤ) * b)
          then (XH a ε H g₁ g₂ n).1 j * (XH a ε H g₁ g₂ n).2 (((j : ℤ) + (p : ℤ) * h).toNat)
          else 0‖ ≤ 27 / ε ^ 2 := by
    intro p hp
    have hpmem : p.Prime ∧ ε ^ 2 * (H : ℝ) / 2 ≤ (p : ℝ) := by
      unfold primesPH at hp
      rw [Finset.mem_filter, Finset.mem_Icc] at hp
      exact ⟨hp.2, Nat.ceil_le.mp hp.1.1⟩
    have hp0 : 0 < p := hpmem.1.pos
    have hap : 0 < a * p := Nat.mul_pos (by omega) hp0
    have hc : ‖starRingEnd ℂ (g₁ p * g₂ p)‖ = 1 := by
      rw [RCLike.norm_conj, norm_mul, hg₁ p hpmem.1.one_le, hg₂ p hpmem.1.one_le, one_mul]
    rw [norm_mul, hc, one_mul]
    set T := (Finset.Icc 1 H).filter
      (fun j : ℕ => ((a * p : ℕ) : ℤ) ∣ (j : ℤ) - ((p : ℤ) * b - (a : ℤ) * (y.val : ℤ))) with hT
    have h1 : ‖∑ j ∈ Finset.Icc 1 H,
        if (1 ≤ (j : ℤ) + (p : ℤ) * h ∧ (j : ℤ) + (p : ℤ) * h ≤ (H : ℤ)) ∧
            Int.ModEq ((a : ℤ) * (p : ℤ))
              ((a : ℤ) * ((y.val : ℕ) : ℤ) + (j : ℤ)) ((p : ℤ) * b)
        then (XH a ε H g₁ g₂ n).1 j * (XH a ε H g₁ g₂ n).2 (((j : ℤ) + (p : ℤ) * h).toNat)
        else 0‖ ≤ 9 * (T.card : ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      have h2 : ∀ j ∈ Finset.Icc 1 H,
          ‖if (1 ≤ (j : ℤ) + (p : ℤ) * h ∧ (j : ℤ) + (p : ℤ) * h ≤ (H : ℤ)) ∧
              Int.ModEq ((a : ℤ) * (p : ℤ))
                ((a : ℤ) * ((y.val : ℕ) : ℤ) + (j : ℤ)) ((p : ℤ) * b)
           then (XH a ε H g₁ g₂ n).1 j * (XH a ε H g₁ g₂ n).2 (((j : ℤ) + (p : ℤ) * h).toNat)
           else 0‖ ≤ (if j ∈ T then (9 : ℝ) else 0) := by
        intro j hj
        by_cases hcond : (1 ≤ (j : ℤ) + (p : ℤ) * h ∧ (j : ℤ) + (p : ℤ) * h ≤ (H : ℤ)) ∧
            Int.ModEq ((a : ℤ) * (p : ℤ))
              ((a : ℤ) * ((y.val : ℕ) : ℤ) + (j : ℤ)) ((p : ℤ) * b)
        · have hjT : j ∈ T := by
            rw [hT, Finset.mem_filter]
            refine ⟨hj, ?_⟩
            have h3 := Int.modEq_iff_dvd.mp hcond.2
            have e : (j : ℤ) - ((p : ℤ) * b - (a : ℤ) * (y.val : ℤ)) =
                -((p : ℤ) * b - ((a : ℤ) * ((y.val : ℕ) : ℤ) + (j : ℤ))) := by ring
            rw [e, Nat.cast_mul]
            exact dvd_neg.mpr h3
          rw [if_pos hcond, if_pos hjT, norm_mul]
          have hj1 := (Finset.mem_Icc.mp hj).1
          have hk : 1 ≤ ((j : ℤ) + (p : ℤ) * h).toNat := by
            have := hcond.1.1; omega
          have := mul_le_mul (hx1 j hj1) (hx2 _ hk) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 3)
          linarith
        · rw [if_neg hcond, norm_zero]
          split_ifs <;> norm_num
      refine (Finset.sum_le_sum h2).trans ?_
      rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)) (by norm_num)
    have h3 : (T.card : ℝ) ≤ 3 / ε ^ 2 := by
      have h4 : T.card ≤ H / (a * p) + 1 := by rw [hT]; exact card_residue_le H (a * p) hap _
      have h5 : ((H / (a * p) : ℕ) : ℝ) ≤ 2 / ε ^ 2 := by
        refine (Nat.cast_le.mpr (Nat.div_le_div_left (Nat.le_mul_of_pos_left p (by omega))
          hp0)).trans (Nat.cast_div_le.trans ?_)
        rw [div_le_div_iff₀ (by exact_mod_cast hp0) he2]
        linarith [hpmem.2]
      have h6 : (1 : ℝ) ≤ 1 / ε ^ 2 := by rw [le_div_iff₀ he2]; linarith
      have h7 : (T.card : ℝ) ≤ ((H / (a * p) : ℕ) : ℝ) + 1 := by exact_mod_cast h4
      have e : (3 : ℝ) / ε ^ 2 = 2 / ε ^ 2 + 1 / ε ^ 2 := by ring
      linarith
    refine h1.trans ((mul_le_mul_of_nonneg_left h3 (by norm_num)).trans_eq ?_)
    ring
  unfold Fval
  have hsum : ‖∑ p ∈ primesPH ε H, starRingEnd ℂ (g₁ p * g₂ p) *
      ∑ j ∈ Finset.Icc 1 H,
        if (1 ≤ (j : ℤ) + (p : ℤ) * h ∧ (j : ℤ) + (p : ℤ) * h ≤ (H : ℤ)) ∧
            Int.ModEq ((a : ℤ) * (p : ℤ))
              ((a : ℤ) * ((y.val : ℕ) : ℤ) + (j : ℤ)) ((p : ℤ) * b)
        then (XH a ε H g₁ g₂ n).1 j * (XH a ε H g₁ g₂ n).2 (((j : ℤ) + (p : ℤ) * h).toNat)
        else 0‖ ≤ ((primesPH ε H).card : ℝ) * (27 / ε ^ 2) := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum hterm).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  have hcard := (CircleMethod.primesPH_bounds ε hε H hH2 hH4).1
  have hcard' : ((primesPH ε H).card : ℝ) ≤
      2 * Real.log 4 * (ε ^ 2 * (H : ℝ)) / Real.log (H : ℝ) :=
    (le_div_iff₀ hlogH).mpr hcard
  refine hsum.trans ?_
  have h1 := mul_le_mul_of_nonneg_right hcard' (show (0 : ℝ) ≤ 27 / ε ^ 2 by positivity)
  have e : 2 * Real.log 4 * (ε ^ 2 * (H : ℝ)) / Real.log (H : ℝ) * (27 / ε ^ 2) =
      (54 * Real.log 4) * (H : ℝ) / Real.log (H : ℝ) := by
    field_simp [he2.ne', hlogH.ne']
    ring
  rw [e] at h1
  refine h1.trans ?_
  refine div_le_div_of_nonneg_right ?_ hlogH.le
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg H)
  linarith [log_four_lt_two]

lemma norm_FvalMean_le (a : ℕ) (b h : ℤ) (ε : ℝ) (H : ℕ) (g₁ g₂ : ℕ → ℂ)
    (ha : 1 ≤ a) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hH2 : 2 ≤ H) (hH4 : 4 / ε ^ 4 ≤ (H : ℝ))
    (hg₁ : ∀ n : ℕ, 1 ≤ n → ‖g₁ n‖ = 1) (hg₂ : ∀ n : ℕ, 1 ≤ n → ‖g₂ n‖ = 1)
    (n : ℕ) :
    ‖FvalMean a b h ε H g₁ g₂ (XH a ε H g₁ g₂ n)‖ ≤ 108 * (H : ℝ) / Real.log (H : ℝ) := by
  unfold FvalMean
  have hPpos : (0 : ℝ) < (PHprod ε H : ℝ) := by exact_mod_cast PHprod_pos ε H
  rw [norm_div, Complex.norm_natCast]
  rw [div_le_iff₀ hPpos]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun y _ =>
    norm_Fval_le a b h ε H g₁ g₂ ha hε hε1 hH2 hH4 hg₁ hg₂ n y).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_comm]

/-- Decoupling `FvalMean`: averaging `1_{ay + j ≡ pb (ap)}` over `y ∈ Z/P_H Z` yields
`(1/p) 1_{j ≡ pb (a)}` whenever every `p ∈ P_H` exceeds `a`. -/
lemma FvalMean_eq_decoupled (a : ℕ) (b h : ℤ) (ε : ℝ) (H : ℕ) (g₁ g₂ : ℕ → ℂ)
    (ha : 1 ≤ a) (hε : 0 < ε) (hHa : 2 * (a : ℝ) / ε ^ 2 < (H : ℝ))
    (x : (ℕ → ℂ) × (ℕ → ℂ)) :
    FvalMean a b h ε H g₁ g₂ x =
      ∑ p ∈ primesPH ε H, (starRingEnd ℂ (g₁ p * g₂ p) / (p : ℂ)) *
        ∑ j ∈ Finset.Icc 1 H,
          if (1 ≤ (j : ℤ) + (p : ℤ) * h ∧ (j : ℤ) + (p : ℤ) * h ≤ (H : ℤ)) ∧
              Int.ModEq (a : ℤ) (j : ℤ) ((p : ℤ) * b)
          then x.1 j * x.2 (((j : ℤ) + (p : ℤ) * h).toNat)
          else 0 := by
  have he2 : 0 < ε ^ 2 := by positivity
  have hPHne : (PHprod ε H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (PHprod_pos ε H).ne'
  unfold FvalMean Fval
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp_mem : p.Prime ∧ ε ^ 2 * (H : ℝ) / 2 ≤ (p : ℝ) := by
    unfold primesPH at hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    exact ⟨hp.2, Nat.ceil_le.mp hp.1.1⟩
  have hpPrime : p.Prime := hp_mem.1
  haveI : Fact p.Prime := ⟨hpPrime⟩
  haveI : NeZero p := ⟨hpPrime.ne_zero⟩
  have ha_lt_p : a < p := by
    have h1 : (a : ℝ) < ε ^ 2 * (H : ℝ) / 2 := by
      have := (div_lt_iff₀ he2).mp hHa
      linarith
    exact_mod_cast lt_of_lt_of_le h1 hp_mem.2
  have hcop : Nat.Coprime a p :=
    (hpPrime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) ha_lt_p)).symm
  have hcopZ : IsCoprime (a : ℤ) (p : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  have haZMod : (a : ZMod p) ≠ 0 := by
    intro h0
    have hdvd_a : p ∣ a := (ZMod.natCast_zmod_eq_zero_iff_dvd a p).mp h0
    exact Nat.not_dvd_of_pos_of_lt (by omega) ha_lt_p hdvd_a
  have hdvd : p ∣ PHprod ε H := Finset.dvd_prod_of_mem _ hp
  rw [← Finset.mul_sum, Finset.sum_comm, mul_div_assoc,
    div_eq_mul_inv (starRingEnd ℂ (g₁ p * g₂ p)), mul_assoc]
  congr 1
  rw [Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  -- Apply `sum_comp_cast` to reduce the average over `ZMod (PHprod ε H)` to `ZMod p`
  set f : ZMod p → ℂ := fun r =>
    if (1 ≤ (j : ℤ) + (p : ℤ) * h ∧ (j : ℤ) + (p : ℤ) * h ≤ (H : ℤ)) ∧
        Int.ModEq ((a : ℤ) * (p : ℤ)) ((a : ℤ) * ((r.val : ℕ) : ℤ) + (j : ℤ)) ((p : ℤ) * b)
    then x.1 j * x.2 (((j : ℤ) + (p : ℤ) * h).toNat)
    else 0 with hf
  have hcast_eq : ∀ y : ZMod (PHprod ε H),
      (if (1 ≤ (j : ℤ) + (p : ℤ) * h ∧ (j : ℤ) + (p : ℤ) * h ≤ (H : ℤ)) ∧
          Int.ModEq ((a : ℤ) * (p : ℤ)) ((a : ℤ) * ((y.val : ℕ) : ℤ) + (j : ℤ)) ((p : ℤ) * b)
       then x.1 j * x.2 (((j : ℤ) + (p : ℤ) * h).toNat)
       else 0) = f (ZMod.castHom hdvd (ZMod p) y) := by
    intro y
    rw [hf]
    have hval : (ZMod.castHom hdvd (ZMod p) y).val = y.val % p := by
      have h1 : ZMod.castHom hdvd (ZMod p) y = ((y.val : ℕ) : ZMod p) := by
        rw [← map_natCast (ZMod.castHom hdvd (ZMod p)), ZMod.natCast_zmod_val]
      rw [h1, ZMod.val_natCast]
    have h1 : Int.ModEq ((a : ℤ) * (p : ℤ))
        ((a : ℤ) * (((ZMod.castHom hdvd (ZMod p) y).val : ℕ) : ℤ) + (j : ℤ))
        ((a : ℤ) * ((y.val : ℕ) : ℤ) + (j : ℤ)) := by
      rw [hval, Int.natCast_mod]
      exact (Int.ModEq.mul_left' (Int.mod_modEq _ _)).add_right _
    have h2 : Int.ModEq ((a : ℤ) * (p : ℤ)) ((a : ℤ) * ((y.val : ℕ) : ℤ) + (j : ℤ)) ((p : ℤ) * b) ↔
        Int.ModEq ((a : ℤ) * (p : ℤ))
          ((a : ℤ) * (((ZMod.castHom hdvd (ZMod p) y).val : ℕ) : ℤ) + (j : ℤ)) ((p : ℤ) * b) :=
      ⟨fun e => h1.trans e, fun e => h1.symm.trans e⟩
    simp only [h2]
  simp_rw [hcast_eq]
  rw [sum_comp_cast (PHprod ε H) p hdvd f]
  have hcancel : (PHprod ε H : ℂ) / (p : ℂ) * (∑ r : ZMod p, f r) / (PHprod ε H : ℂ) =
      (p : ℂ)⁻¹ * (∑ r : ZMod p, f r) := by
    field_simp [hPHne, (Nat.cast_ne_zero.mpr hpPrime.ne_zero)]
    ring
  rw [hcancel]
  congr 1
  -- Evaluate `∑ r : ZMod p, f r`
  by_cases hbase : (1 ≤ (j : ℤ) + (p : ℤ) * h ∧ (j : ℤ) + (p : ℤ) * h ≤ (H : ℤ)) ∧
      Int.ModEq (a : ℤ) (j : ℤ) ((p : ℤ) * b)
  · rw [if_pos hbase]
    set r₀ : ZMod p := -(j : ZMod p) * (a : ZMod p)⁻¹ with hr₀
    have hiff : ∀ r : ZMod p,
        Int.ModEq ((a : ℤ) * (p : ℤ)) ((a : ℤ) * ((r.val : ℕ) : ℤ) + (j : ℤ)) ((p : ℤ) * b) ↔
          r = r₀ := by
      intro r
      have ha_dvd : (a : ℤ) ∣ (p : ℤ) * b - ((a : ℤ) * ((r.val : ℕ) : ℤ) + (j : ℤ)) := by
        have hjb : (a : ℤ) ∣ (p : ℤ) * b - (j : ℤ) := Int.modEq_iff_dvd.mp hbase.2
        have e : (p : ℤ) * b - ((a : ℤ) * ((r.val : ℕ) : ℤ) + (j : ℤ)) =
            ((p : ℤ) * b - (j : ℤ)) - (a : ℤ) * ((r.val : ℕ) : ℤ) := by ring
        rw [e]
        exact dvd_sub hjb (dvd_mul_right _ _)
      have hp_iff : (p : ℤ) ∣ (p : ℤ) * b - ((a : ℤ) * ((r.val : ℕ) : ℤ) + (j : ℤ)) ↔
          (p : ℤ) ∣ (a : ℤ) * ((r.val : ℕ) : ℤ) + (j : ℤ) := by
        constructor
        · intro h1
          have h2 := dvd_sub (dvd_mul_right (p : ℤ) b) h1
          have e : (p : ℤ) * b - ((p : ℤ) * b - ((a : ℤ) * ((r.val : ℕ) : ℤ) + (j : ℤ))) =
              (a : ℤ) * ((r.val : ℕ) : ℤ) + (j : ℤ) := by ring
          rwa [e] at h2
        · intro h1
          exact dvd_sub (dvd_mul_right (p : ℤ) b) h1
      rw [Int.modEq_iff_dvd]
      constructor
      · intro hap_dvd
        have hp_dvd : (p : ℤ) ∣ (a : ℤ) * ((r.val : ℕ) : ℤ) + (j : ℤ) :=
          hp_iff.mp (dvd_of_mul_left_dvd hap_dvd)
        have hzero : (((a : ℤ) * ((r.val : ℕ) : ℤ) + (j : ℤ) : ℤ) : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hp_dvd
        push_cast at hzero
        rw [ZMod.natCast_zmod_val] at hzero
        have hmul : (a : ZMod p) * r = -(j : ZMod p) := eq_neg_of_add_eq_zero_left hzero
        calc r = (a : ZMod p)⁻¹ * ((a : ZMod p) * r) := by
                rw [← mul_assoc, inv_mul_cancel₀ haZMod, one_mul]
          _ = (a : ZMod p)⁻¹ * (-(j : ZMod p)) := by rw [hmul]
          _ = r₀ := by rw [hr₀, mul_comm]
      · intro hr
        have hzero : (((a : ℤ) * ((r.val : ℕ) : ℤ) + (j : ℤ) : ℤ) : ZMod p) = 0 := by
          push_cast
          rw [ZMod.natCast_zmod_val, hr, hr₀]
          have : (a : ZMod p) * (-(j : ZMod p) * (a : ZMod p)⁻¹) = -(j : ZMod p) := by
            rw [mul_comm (-(j : ZMod p)), ← mul_assoc, mul_inv_cancel₀ haZMod, one_mul]
          rw [this, neg_add_cancel]
        have hp_dvd : (p : ℤ) ∣ (p : ℤ) * b - ((a : ℤ) * ((r.val : ℕ) : ℤ) + (j : ℤ)) :=
          hp_iff.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzero)
        exact hcopZ.mul_dvd ha_dvd hp_dvd
    have hf_eq : ∀ r : ZMod p,
        f r = if r = r₀ then x.1 j * x.2 (((j : ℤ) + (p : ℤ) * h).toNat) else 0 := by
      intro r
      rw [hf]
      simp only [hbase.1, true_and, hiff r]
    simp_rw [hf_eq]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · rw [if_neg hbase]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [hf]
    refine if_neg ?_
    intro hcond
    apply hbase
    refine ⟨hcond.1, ?_⟩
    have hap_dvd := Int.modEq_iff_dvd.mp hcond.2
    have ha_dvd : (a : ℤ) ∣ (p : ℤ) * b - ((a : ℤ) * ((r.val : ℕ) : ℤ) + (j : ℤ)) :=
      dvd_of_mul_right_dvd hap_dvd
    rw [Int.modEq_iff_dvd]
    have e : (p : ℤ) * b - (j : ℤ) =
        ((p : ℤ) * b - ((a : ℤ) * ((r.val : ℕ) : ℤ) + (j : ℤ))) +
          (a : ℤ) * ((r.val : ℕ) : ℤ) := by ring
    rw [e]
    exact dvd_add ha_dvd (dvd_mul_right _ _)

/-- Replacing `g_{i,ε²}` back with `g_i` in the decoupled sum `FvalMean (X_H n)` incurs at most
`(16 * log 4) * ε² * H / log H`. -/
lemma norm_FvalMean_sub_unrounded_le (a : ℕ) (b h : ℤ) (ε : ℝ) (H : ℕ) (g₁ g₂ : ℕ → ℂ)
    (ha : 1 ≤ a) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hH2 : 2 ≤ H) (hH4 : 4 / ε ^ 4 ≤ (H : ℝ)) (hHa : 2 * (a : ℝ) / ε ^ 2 < (H : ℝ))
    (hg₁ : ∀ n : ℕ, 1 ≤ n → ‖g₁ n‖ = 1) (hg₂ : ∀ n : ℕ, 1 ≤ n → ‖g₂ n‖ = 1)
    (n : ℕ) :
    ‖FvalMean a b h ε H g₁ g₂ (XH a ε H g₁ g₂ n) -
      ∑ p ∈ primesPH ε H, (starRingEnd ℂ (g₁ p * g₂ p) / (p : ℂ)) *
        ∑ j ∈ Finset.Icc 1 H,
          if (1 ≤ (j : ℤ) + (p : ℤ) * h ∧ (j : ℤ) + (p : ℤ) * h ≤ (H : ℤ)) ∧
              Int.ModEq (a : ℤ) (j : ℤ) ((p : ℤ) * b)
          then g₁ (a * n + j) * g₂ (a * n + ((j : ℤ) + (p : ℤ) * h).toNat)
          else 0‖ ≤ (16 * Real.log 4) * ε ^ 2 * (H : ℝ) / Real.log (H : ℝ) := by
  rw [FvalMean_eq_decoupled a b h ε H g₁ g₂ ha hε hHa (XH a ε H g₁ g₂ n)]
  rw [← Finset.sum_sub_distrib]
  have hlogH : 0 < Real.log (H : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < H by omega))
  have hprime_sum := (CircleMethod.primesPH_bounds ε hε H hH2 hH4).2
  have hterm : ∀ p ∈ primesPH ε H,
      ‖(starRingEnd ℂ (g₁ p * g₂ p) / (p : ℂ)) *
        (∑ j ∈ Finset.Icc 1 H,
          if (1 ≤ (j : ℤ) + (p : ℤ) * h ∧ (j : ℤ) + (p : ℤ) * h ≤ (H : ℤ)) ∧
              Int.ModEq (a : ℤ) (j : ℤ) ((p : ℤ) * b)
          then (XH a ε H g₁ g₂ n).1 j * (XH a ε H g₁ g₂ n).2 (((j : ℤ) + (p : ℤ) * h).toNat)
          else 0) -
        (starRingEnd ℂ (g₁ p * g₂ p) / (p : ℂ)) *
        (∑ j ∈ Finset.Icc 1 H,
          if (1 ≤ (j : ℤ) + (p : ℤ) * h ∧ (j : ℤ) + (p : ℤ) * h ≤ (H : ℤ)) ∧
              Int.ModEq (a : ℤ) (j : ℤ) ((p : ℤ) * b)
          then g₁ (a * n + j) * g₂ (a * n + ((j : ℤ) + (p : ℤ) * h).toNat)
          else 0)‖ ≤ (1 / (p : ℝ)) * (4 * ε ^ 2 * (H : ℝ)) := by
    intro p hp
    have hpPrime : p.Prime := (Finset.mem_filter.mp hp).2
    rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_div, RCLike.norm_conj,
      norm_mul, hg₁ p hpPrime.one_le, hg₂ p hpPrime.one_le, one_mul, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (norm_sum_le _ _).trans ?_
    have hj_bd : ∀ j ∈ Finset.Icc 1 H,
        ‖(if (1 ≤ (j : ℤ) + (p : ℤ) * h ∧ (j : ℤ) + (p : ℤ) * h ≤ (H : ℤ)) ∧
              Int.ModEq (a : ℤ) (j : ℤ) ((p : ℤ) * b)
          then (XH a ε H g₁ g₂ n).1 j * (XH a ε H g₁ g₂ n).2 (((j : ℤ) + (p : ℤ) * h).toNat)
          else 0) -
         (if (1 ≤ (j : ℤ) + (p : ℤ) * h ∧ (j : ℤ) + (p : ℤ) * h ≤ (H : ℤ)) ∧
              Int.ModEq (a : ℤ) (j : ℤ) ((p : ℤ) * b)
          then g₁ (a * n + j) * g₂ (a * n + ((j : ℤ) + (p : ℤ) * h).toNat)
          else 0)‖ ≤ 4 * ε ^ 2 := by
      intro j hj
      by_cases hcond : (1 ≤ (j : ℤ) + (p : ℤ) * h ∧ (j : ℤ) + (p : ℤ) * h ≤ (H : ℤ)) ∧
          Int.ModEq (a : ℤ) (j : ℤ) ((p : ℤ) * b)
      · rw [if_pos hcond, if_pos hcond]
        unfold XH; dsimp only
        have hk_mem : ((j : ℤ) + (p : ℤ) * h).toNat ∈ Finset.Icc 1 H := by
          rw [Finset.mem_Icc]; omega
        rw [if_pos hj, if_pos hk_mem]
        set u₁ := g₁ (a * n + j)
        set u₂ := g₂ (a * n + ((j : ℤ) + (p : ℤ) * h).toNat)
        set v₁ := gRounded ε g₁ (a * n + j)
        set v₂ := gRounded ε g₂ (a * n + ((j : ℤ) + (p : ℤ) * h).toNat)
        have hm₁ : 1 ≤ a * n + j := by
          have := (Finset.mem_Icc.mp hj).1; omega
        have hm₂ : 1 ≤ a * n + ((j : ℤ) + (p : ℤ) * h).toNat := by
          have := (Finset.mem_Icc.mp hk_mem).1; omega
        have hu₁ : ‖u₁‖ = 1 := hg₁ _ hm₁
        have hu₂ : ‖u₂‖ = 1 := hg₂ _ hm₂
        have hv₂ : ‖v₂‖ ≤ 3 := norm_roundLattice_le hε hε1 hu₂
        have hd₁ : ‖v₁ - u₁‖ ≤ ε ^ 2 := PrimeAveraging.norm_roundLattice_sub_le ε hε u₁
        have hd₂ : ‖v₂ - u₂‖ ≤ ε ^ 2 := PrimeAveraging.norm_roundLattice_sub_le ε hε u₂
        have hident : v₁ * v₂ - u₁ * u₂ = (v₁ - u₁) * v₂ + u₁ * (v₂ - u₂) := by ring
        rw [hident]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, hu₁, one_mul]
        have hmul := mul_le_mul hd₁ hv₂ (norm_nonneg _) (by positivity)
        linarith
      · rw [if_neg hcond, if_neg hcond, sub_self, norm_zero]
        positivity
    refine (Finset.sum_le_sum hj_bd).trans_eq ?_
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    ring
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul]
  have h1 := mul_le_mul_of_nonneg_right hprime_sum (show (0 : ℝ) ≤ 4 * ε ^ 2 * (H : ℝ) by positivity)
  refine h1.trans_eq ?_
  ring

/-! ### Section 4: Short dilated sum bound via Lemma 2.5 + Proposition 2.4 -/

/-- Equation (2.9) of `arXiv:1509.05422`: inserting `a | n` into Proposition 2.4 by positivity
and applying approximate affine invariance (Lemma 2.5). -/
lemma short_sum_dilated_bound (a H : ℕ) (x ω α δ₂₄ δ_aff : ℝ) (g₁ : ℕ → ℂ)
    (ha : 1 ≤ a) (hH : 1 ≤ H)
    (hωpos : 0 < Real.log ω) (hW_half : Real.log ω / 2 ≤ harmonicMass x ω)
    (h24 : ∑ m ∈ logSupport x ω,
        (1 / ((H : ℝ) * (m : ℝ))) *
          ‖∑ j ∈ Finset.Icc 1 H, g₁ (m + j) * stdExp ((j : ℝ) * α)‖
        ≤ δ₂₄ * Real.log ω)
    (haff : ‖logExpect x ω (fun m =>
          if Int.ModEq (a : ℤ) (m : ℤ) 0
          then (((1 / (H : ℝ)) * ‖∑ j ∈ Finset.Icc 1 H, g₁ (m + j) * stdExp ((j : ℝ) * α)‖ : ℝ) : ℂ)
          else 0) -
        (1 / (a : ℂ)) * logExpect x ω (fun m =>
          evalPos (fun k =>
            (((1 / (H : ℝ)) * ‖∑ j ∈ Finset.Icc 1 H, g₁ (k + j) * stdExp ((j : ℝ) * α)‖ : ℝ) : ℂ))
            ((a : ℤ) * (m : ℤ) + 0))‖ ≤ δ_aff) :
    (1 / harmonicMass x ω) * ∑ n ∈ logSupport x ω,
        (1 / ((H : ℝ) * (n : ℝ))) *
          ‖∑ j ∈ Finset.Icc 1 H, g₁ (a * n + j) * stdExp ((j : ℝ) * α)‖
      ≤ (a : ℝ) * (2 * δ₂₄ + δ_aff) := by
  have hWpos : 0 < harmonicMass x ω := by linarith
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  set F : ℕ → ℝ := fun k =>
    (1 / (H : ℝ)) * ‖∑ j ∈ Finset.Icc 1 H, g₁ (k + j) * stdExp ((j : ℝ) * α)‖ with hF
  have hF_nn : ∀ k, 0 ≤ F k := fun k => by rw [hF]; positivity
  -- Identify the dilated `evalPos` expectation as a real number
  have hE_dil : logExpect x ω (fun m => evalPos (fun k => (F k : ℂ)) ((a : ℤ) * (m : ℤ) + 0)) =
      (((1 / harmonicMass x ω) * ∑ n ∈ logSupport x ω,
        (1 / ((H : ℝ) * (n : ℝ))) *
          ‖∑ j ∈ Finset.Icc 1 H, g₁ (a * n + j) * stdExp ((j : ℝ) * α)‖ : ℝ) : ℂ) := by
    have hcongr : logExpect x ω (fun m => evalPos (fun k => (F k : ℂ)) ((a : ℤ) * (m : ℤ) + 0)) =
        logExpect x ω (fun m => (F (a * m) : ℂ)) := by
      refine PrimeAveraging.logExpect_congr x ω fun m hm => ?_
      have hpos : (0 : ℤ) < (a : ℤ) * (m : ℤ) + 0 := by
        rw [add_zero]
        exact mul_pos (by exact_mod_cast (show 0 < a by omega))
          (by exact_mod_cast (show 0 < m by omega))
      unfold evalPos
      rw [if_pos hpos]
      have eto : ((a : ℤ) * (m : ℤ) + 0).toNat = a * m := by omega
      rw [eto]
    rw [hcongr, logExpect_real_eq]
    congr 1
    rw [one_div_mul_eq_div]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hF]; unfold logWeight; ring
  -- Identify the congruence-restricted expectation as a real number bounded by `2 * δ₂₄`
  have hE_mod : logExpect x ω (fun m =>
        if Int.ModEq (a : ℤ) (m : ℤ) 0 then (F m : ℂ) else 0) =
      (((∑ m ∈ logSupport x ω,
          logWeight m * (if Int.ModEq (a : ℤ) (m : ℤ) 0 then F m else 0)) /
          harmonicMass x ω : ℝ) : ℂ) := by
    have hcongr : (fun m : ℕ => if Int.ModEq (a : ℤ) (m : ℤ) 0 then (F m : ℂ) else 0) =
        (fun m : ℕ => ((if Int.ModEq (a : ℤ) (m : ℤ) 0 then F m else 0 : ℝ) : ℂ)) := by
      ext m; split_ifs <;> simp
    rw [hcongr, logExpect_real_eq]
  set S_dil : ℝ := (1 / harmonicMass x ω) * ∑ n ∈ logSupport x ω,
    (1 / ((H : ℝ) * (n : ℝ))) *
      ‖∑ j ∈ Finset.Icc 1 H, g₁ (a * n + j) * stdExp ((j : ℝ) * α)‖ with hS_dil
  set S_mod : ℝ := (∑ m ∈ logSupport x ω,
      logWeight m * (if Int.ModEq (a : ℤ) (m : ℤ) 0 then F m else 0)) /
      harmonicMass x ω with hS_mod
  have hS_mod_le : S_mod ≤ 2 * δ₂₄ := by
    rw [hS_mod, div_le_iff₀ hWpos]
    have h1 : ∑ m ∈ logSupport x ω,
        logWeight m * (if Int.ModEq (a : ℤ) (m : ℤ) 0 then F m else 0) ≤
        ∑ m ∈ logSupport x ω, logWeight m * F m := by
      refine Finset.sum_le_sum fun m hm => ?_
      refine mul_le_mul_of_nonneg_left ?_ (EntropyAux.logWeight_pos x ω m hm).le
      split_ifs
      · exact le_rfl
      · exact hF_nn m
    have h2 : ∑ m ∈ logSupport x ω, logWeight m * F m =
        ∑ m ∈ logSupport x ω,
          (1 / ((H : ℝ) * (m : ℝ))) *
            ‖∑ j ∈ Finset.Icc 1 H, g₁ (m + j) * stdExp ((j : ℝ) * α)‖ := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hF]; unfold logWeight; ring
    have hδ₂₄_nn : 0 ≤ δ₂₄ := by
      have hnn : 0 ≤ ∑ m ∈ logSupport x ω,
          (1 / ((H : ℝ) * (m : ℝ))) *
            ‖∑ j ∈ Finset.Icc 1 H, g₁ (m + j) * stdExp ((j : ℝ) * α)‖ :=
        Finset.sum_nonneg fun m _ => by positivity
      have h3 : 0 ≤ δ₂₄ * Real.log ω := hnn.trans h24
      exact nonneg_of_mul_nonneg_left h3 hωpos
    calc ∑ m ∈ logSupport x ω, logWeight m * (if Int.ModEq (a : ℤ) (m : ℤ) 0 then F m else 0)
        ≤ δ₂₄ * Real.log ω := h1.trans (h2.le.trans h24)
      _ = 2 * δ₂₄ * (Real.log ω / 2) := by ring
      _ ≤ 2 * δ₂₄ * harmonicMass x ω :=
          mul_le_mul_of_nonneg_left hW_half (by positivity)
  -- Combine with `haff`
  rw [hE_mod, hE_dil] at haff
  have hcast : (S_mod : ℂ) - (1 / (a : ℂ)) * (S_dil : ℂ) =
      ((S_mod - (1 / (a : ℝ)) * S_dil : ℝ) : ℂ) := by
    push_cast; ring
  rw [hcast, Complex.norm_real, Real.norm_eq_abs] at haff
  have hsub : (1 / (a : ℝ)) * S_dil - S_mod ≤ δ_aff := by linarith [(abs_le.mp haff).1]
  have hdiv : (1 / (a : ℝ)) * S_dil ≤ 2 * δ₂₄ + δ_aff := by linarith
  have hmul := mul_le_mul_of_nonneg_left hdiv ha_pos.le
  have e : (a : ℝ) * ((1 / (a : ℝ)) * S_dil) = S_dil := by field_simp [ha_pos.ne']
  linarith

/-- Step 5 helper: bounding `‖logExpect (prop26SumRounded) - logExpect (FvalMean ∘ XH)‖`
by `2 * ε² * H / log H` using `prob_bad_event_le` and deterministic bounds on `Fval`. -/
lemma fval_diff_bound (a : ℕ) (b h : ℤ) (ε : ℝ) (H : ℕ) (x ω δ_wu δ₀ : ℝ) (g₁ g₂ : ℕ → ℂ)
    (ha : 1 ≤ a) (hε_pos : 0 < ε) (hε_1 : ε ≤ 1)
    (hH2 : 2 ≤ H) (hH4 : 4 / ε ^ 4 ≤ (H : ℝ))
    (hδ_wu_def : δ_wu = ε ^ 2 / 432) (hδ_wu_pos : 0 < δ_wu) (hδ₀_pos : 0 < δ₀)
    (hW_pos : 0 < harmonicMass x ω) (hW_PH : (PHprod ε H : ℝ) ^ 2 ≤ harmonicMass x ω)
    (hg₁ : ∀ n : ℕ, 1 ≤ n → ‖g₁ n‖ = 1) (hg₂ : ∀ n : ℕ, 1 ≤ n → ‖g₂ n‖ = 1)
    (hMI : mutualInfoOf (logSupport x ω) logWeight (XH a ε H g₁ g₂) (YH ε H) ≤
      (δ_wu * δ₀ / 2) * (H : ℝ) / Real.log (H : ℝ))
    (hlog2_bd : Real.log 2 ≤ (δ_wu * δ₀ / 2) * (H : ℝ) / Real.log (H : ℝ))
    (hgood : ∀ xval ∈ (logSupport x ω).image (XH a ε H g₁ g₂),
      entropyOf (logSupport x ω) logWeight (YH ε H) -
          condEntropyAt (logSupport x ω) logWeight (XH a ε H g₁ g₂) (YH ε H) xval
        ≤ δ₀ * (H : ℝ) / Real.log (H : ℝ) →
      condProb (logSupport x ω) logWeight (XH a ε H g₁ g₂) xval
        (fun n => YH ε H n ∈ HoeffdingSet a b h ε H g₁ g₂ xval) ≤ δ_wu) :
    ‖logExpect x ω (prop26SumRounded a b h ε H g₁ g₂) -
      logExpect x ω (fun n => FvalMean a b h ε H g₁ g₂ (XH a ε H g₁ g₂ n))‖ ≤
      2 * ε ^ 2 * (H : ℝ) / Real.log (H : ℝ) := by
  have hH_ge2 : (2 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH2
  have hHpos : (0 : ℝ) < (H : ℝ) := by linarith
  have hlogH : 0 < Real.log (H : ℝ) := Real.log_pos (by linarith)
  have hcongr : logExpect x ω (prop26SumRounded a b h ε H g₁ g₂) =
      logExpect x ω (fun n => Fval a b h ε H g₁ g₂ (XH a ε H g₁ g₂ n) (YH ε H n)) := by
    refine PrimeAveraging.logExpect_congr x ω fun n _ => ?_
    exact prop26SumRounded_eq_Fval a b h ε H g₁ g₂ n
  rw [hcongr, ← logExpect_sub]
  refine (norm_logExpect_le_sum x ω hW_pos _).trans ?_
  set badPred : ℕ → Prop := fun n =>
    YH ε H n ∈ HoeffdingSet a b h ε H g₁ g₂ (XH a ε H g₁ g₂ n)
  rw [← Finset.sum_filter_add_sum_filter_not (logSupport x ω) badPred, add_div]
  have hprob_bad : (∑ n ∈ (logSupport x ω).filter badPred, logWeight n) / harmonicMass x ω ≤
      2 * δ_wu :=
    prob_bad_event_le ε H x ω δ_wu δ₀ hδ_wu_pos hδ₀_pos hH_ge2 hW_PH
      (XH a ε H g₁ g₂) (HoeffdingSet a b h ε H g₁ g₂) hMI hlog2_bd hgood
  have hbad_part : (∑ n ∈ (logSupport x ω).filter badPred,
      logWeight n * ‖Fval a b h ε H g₁ g₂ (XH a ε H g₁ g₂ n) (YH ε H n) -
        FvalMean a b h ε H g₁ g₂ (XH a ε H g₁ g₂ n)‖) / harmonicMass x ω ≤
      ε ^ 2 * (H : ℝ) / Real.log (H : ℝ) := by
    have hpt : ∀ n ∈ (logSupport x ω).filter badPred,
        logWeight n * ‖Fval a b h ε H g₁ g₂ (XH a ε H g₁ g₂ n) (YH ε H n) -
          FvalMean a b h ε H g₁ g₂ (XH a ε H g₁ g₂ n)‖ ≤
        logWeight n * (216 * (H : ℝ) / Real.log (H : ℝ)) := by
      intro n hn
      refine mul_le_mul_of_nonneg_left ?_
        (EntropyAux.logWeight_pos x ω n (Finset.mem_filter.1 hn).1).le
      have h1 := norm_Fval_le a b h ε H g₁ g₂ ha hε_pos hε_1 hH2 hH4 hg₁ hg₂ n (YH ε H n)
      have h2 := norm_FvalMean_le a b h ε H g₁ g₂ ha hε_pos hε_1 hH2 hH4 hg₁ hg₂ n
      have h3 := norm_sub_le (Fval a b h ε H g₁ g₂ (XH a ε H g₁ g₂ n) (YH ε H n))
        (FvalMean a b h ε H g₁ g₂ (XH a ε H g₁ g₂ n))
      have e216 : 216 * (H : ℝ) / Real.log (H : ℝ) =
          108 * (H : ℝ) / Real.log (H : ℝ) + 108 * (H : ℝ) / Real.log (H : ℝ) := by ring
      linarith
    calc (∑ n ∈ (logSupport x ω).filter badPred,
            logWeight n * ‖Fval a b h ε H g₁ g₂ (XH a ε H g₁ g₂ n) (YH ε H n) -
              FvalMean a b h ε H g₁ g₂ (XH a ε H g₁ g₂ n)‖) / harmonicMass x ω
        ≤ (∑ n ∈ (logSupport x ω).filter badPred,
            logWeight n * (216 * (H : ℝ) / Real.log (H : ℝ))) / harmonicMass x ω :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum hpt) hW_pos.le
      _ = ((∑ n ∈ (logSupport x ω).filter badPred, logWeight n) / harmonicMass x ω) *
            (216 * (H : ℝ) / Real.log (H : ℝ)) := by
          rw [← Finset.sum_mul, mul_div_right_comm]
      _ ≤ (2 * δ_wu) * (216 * (H : ℝ) / Real.log (H : ℝ)) :=
          mul_le_mul_of_nonneg_right hprob_bad (by positivity)
      _ = ε ^ 2 * (H : ℝ) / Real.log (H : ℝ) := by rw [hδ_wu_def]; ring
  have hgood_part : (∑ n ∈ (logSupport x ω).filter (fun n => ¬ badPred n),
      logWeight n * ‖Fval a b h ε H g₁ g₂ (XH a ε H g₁ g₂ n) (YH ε H n) -
        FvalMean a b h ε H g₁ g₂ (XH a ε H g₁ g₂ n)‖) / harmonicMass x ω ≤
      ε ^ 2 * (H : ℝ) / Real.log (H : ℝ) := by
    have hpt : ∀ n ∈ (logSupport x ω).filter (fun n => ¬ badPred n),
        logWeight n * ‖Fval a b h ε H g₁ g₂ (XH a ε H g₁ g₂ n) (YH ε H n) -
          FvalMean a b h ε H g₁ g₂ (XH a ε H g₁ g₂ n)‖ ≤
        logWeight n * (ε ^ 2 * (H : ℝ) / Real.log (H : ℝ)) := by
      intro n hn
      refine mul_le_mul_of_nonneg_left ?_
        (EntropyAux.logWeight_pos x ω n (Finset.mem_filter.1 hn).1).le
      have hnot : ¬ badPred n := (Finset.mem_filter.1 hn).2
      simp only [badPred, HoeffdingSet, Finset.mem_filter, Finset.mem_univ, true_and,
        not_le] at hnot
      exact hnot.le
    calc (∑ n ∈ (logSupport x ω).filter (fun n => ¬ badPred n),
            logWeight n * ‖Fval a b h ε H g₁ g₂ (XH a ε H g₁ g₂ n) (YH ε H n) -
              FvalMean a b h ε H g₁ g₂ (XH a ε H g₁ g₂ n)‖) / harmonicMass x ω
        ≤ (∑ n ∈ (logSupport x ω).filter (fun n => ¬ badPred n),
            logWeight n * (ε ^ 2 * (H : ℝ) / Real.log (H : ℝ))) / harmonicMass x ω :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum hpt) hW_pos.le
      _ = ((∑ n ∈ (logSupport x ω).filter (fun n => ¬ badPred n), logWeight n) /
            harmonicMass x ω) * (ε ^ 2 * (H : ℝ) / Real.log (H : ℝ)) := by
          rw [← Finset.sum_mul, mul_div_right_comm]
      _ ≤ 1 * (ε ^ 2 * (H : ℝ) / Real.log (H : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [div_le_one hW_pos]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun n hn _ => (EntropyAux.logWeight_pos x ω n hn).le
      _ = ε ^ 2 * (H : ℝ) / Real.log (H : ℝ) := one_mul _
  have e : 2 * ε ^ 2 * (H : ℝ) / Real.log (H : ℝ) =
      ε ^ 2 * (H : ℝ) / Real.log (H : ℝ) + ε ^ 2 * (H : ℝ) / Real.log (H : ℝ) := by ring
  linarith

/-- Step 6 helper: averaging the circle method bound over `n ∈ logSupport x ω` and combining
with restriction (`|Ξ_H| ≤ C_res`) and the short dilated sum bound (2.9). -/
lemma unrounded_expect_bound (a H : ℕ) (x ω ε C_cm C_res δ₂₄ δ_aff : ℝ) (g₁ : ℕ → ℂ)
    (Ξ : Finset (ZMod H)) (unrounded : ℕ → ℂ)
    (ha : 1 ≤ a) (hH2 : 2 ≤ H) (hC_cm_pos : 0 < C_cm) (hC_res_pos : 0 < C_res)
    (hδ₂₄_def : δ₂₄ = ε ^ 2 / (4 * C_res * (a : ℝ)))
    (hδ_aff_le : δ_aff ≤ ε ^ 2 / (2 * C_res * (a : ℝ))) (hδ_aff_nn : 0 ≤ δ_aff)
    (hW_pos : 0 < harmonicMass x ω)
    (hcm_pt : ∀ n ∈ logSupport x ω,
      ‖unrounded n‖ ≤
        C_cm * (ε ^ 2 + (1 / (H : ℝ)) * ∑ ξ ∈ Ξ,
          ‖∑ j ∈ Finset.Icc 1 H,
            g₁ (a * n + j) * stdExp (-(j : ℝ) * (ξ.val : ℝ) / (H : ℝ))‖) *
          (H : ℝ) / Real.log (H : ℝ))
    (hξ_bd : ∀ ξ ∈ Ξ,
      (1 / harmonicMass x ω) * ∑ n ∈ logSupport x ω,
        (1 / ((H : ℝ) * (n : ℝ))) *
          ‖∑ j ∈ Finset.Icc 1 H,
            g₁ (a * n + j) * stdExp (-(j : ℝ) * (ξ.val : ℝ) / (H : ℝ))‖ ≤
      (a : ℝ) * (2 * δ₂₄ + δ_aff))
    (hΞ_card : (Ξ.card : ℝ) ≤ C_res) :
    ‖logExpect x ω unrounded‖ ≤ 2 * C_cm * ε ^ 2 * (H : ℝ) / Real.log (H : ℝ) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hlogH : 0 < Real.log (H : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < H by omega))
  refine (norm_logExpect_le_sum x ω hW_pos unrounded).trans ?_
  have h1 : (∑ n ∈ logSupport x ω, logWeight n * ‖unrounded n‖) / harmonicMass x ω ≤
      C_cm * (ε ^ 2 + ∑ ξ ∈ Ξ,
        ((1 / harmonicMass x ω) * ∑ n ∈ logSupport x ω,
          (1 / ((H : ℝ) * (n : ℝ))) *
            ‖∑ j ∈ Finset.Icc 1 H,
              g₁ (a * n + j) * stdExp (-(j : ℝ) * (ξ.val : ℝ) / (H : ℝ))‖)) *
        (H : ℝ) / Real.log (H : ℝ) := by
    have hsum_le : ∑ n ∈ logSupport x ω, logWeight n * ‖unrounded n‖ ≤
        ∑ n ∈ logSupport x ω, logWeight n *
          (C_cm * (ε ^ 2 + (1 / (H : ℝ)) * ∑ ξ ∈ Ξ,
            ‖∑ j ∈ Finset.Icc 1 H,
              g₁ (a * n + j) * stdExp (-(j : ℝ) * (ξ.val : ℝ) / (H : ℝ))‖) *
            (H : ℝ) / Real.log (H : ℝ)) :=
      Finset.sum_le_sum fun n hn =>
        mul_le_mul_of_nonneg_left (hcm_pt n hn) (EntropyAux.logWeight_pos x ω n hn).le
    refine (div_le_div_of_nonneg_right hsum_le hW_pos.le).trans_eq ?_
    have hrewrite : ∀ n ∈ logSupport x ω,
        logWeight n * (C_cm * (ε ^ 2 + (1 / (H : ℝ)) * ∑ ξ ∈ Ξ,
          ‖∑ j ∈ Finset.Icc 1 H,
            g₁ (a * n + j) * stdExp (-(j : ℝ) * (ξ.val : ℝ) / (H : ℝ))‖) *
          (H : ℝ) / Real.log (H : ℝ)) =
        (C_cm * (H : ℝ) / Real.log (H : ℝ)) *
          (logWeight n * ε ^ 2 +
            ∑ ξ ∈ Ξ, (1 / ((H : ℝ) * (n : ℝ))) *
              ‖∑ j ∈ Finset.Icc 1 H,
                g₁ (a * n + j) * stdExp (-(j : ℝ) * (ξ.val : ℝ) / (H : ℝ))‖) := by
      intro n _
      have hsplit : logWeight n * (C_cm * (ε ^ 2 + (1 / (H : ℝ)) * ∑ ξ ∈ Ξ,
            ‖∑ j ∈ Finset.Icc 1 H,
              g₁ (a * n + j) * stdExp (-(j : ℝ) * (ξ.val : ℝ) / (H : ℝ))‖) *
            (H : ℝ) / Real.log (H : ℝ)) =
          (C_cm * (H : ℝ) / Real.log (H : ℝ)) * (logWeight n * ε ^ 2) +
          (C_cm * (H : ℝ) / Real.log (H : ℝ)) * (logWeight n * (1 / (H : ℝ)) * ∑ ξ ∈ Ξ,
            ‖∑ j ∈ Finset.Icc 1 H,
              g₁ (a * n + j) * stdExp (-(j : ℝ) * (ξ.val : ℝ) / (H : ℝ))‖) := by ring
      rw [hsplit, mul_add]
      congr 1
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      unfold logWeight; ring
    rw [Finset.sum_congr rfl hrewrite, ← Finset.mul_sum, Finset.sum_add_distrib,
      ← Finset.sum_mul, Finset.sum_comm, mul_div_assoc]
    have hWeq : ∑ n ∈ logSupport x ω, logWeight n = harmonicMass x ω := rfl
    rw [hWeq, add_div, mul_div_cancel_left₀ _ hW_pos.ne', Finset.sum_div]
    have hterm_eq : ∀ ξ ∈ Ξ,
        (∑ n ∈ logSupport x ω, (1 / ((H : ℝ) * (n : ℝ))) *
          ‖∑ j ∈ Finset.Icc 1 H,
            g₁ (a * n + j) * stdExp (-(j : ℝ) * (ξ.val : ℝ) / (H : ℝ))‖) / harmonicMass x ω =
        (1 / harmonicMass x ω) * ∑ n ∈ logSupport x ω, (1 / ((H : ℝ) * (n : ℝ))) *
          ‖∑ j ∈ Finset.Icc 1 H,
            g₁ (a * n + j) * stdExp (-(j : ℝ) * (ξ.val : ℝ) / (H : ℝ))‖ := by
      intro ξ _; rw [one_div_mul_eq_div]
    rw [Finset.sum_congr rfl hterm_eq]
    ring
  have hδ₂₄_nn : 0 ≤ δ₂₄ := by rw [hδ₂₄_def]; positivity
  have hsum_ξ : ∑ ξ ∈ Ξ,
      ((1 / harmonicMass x ω) * ∑ n ∈ logSupport x ω,
        (1 / ((H : ℝ) * (n : ℝ))) *
          ‖∑ j ∈ Finset.Icc 1 H,
            g₁ (a * n + j) * stdExp (-(j : ℝ) * (ξ.val : ℝ) / (H : ℝ))‖) ≤ ε ^ 2 := by
    calc ∑ ξ ∈ Ξ,
          ((1 / harmonicMass x ω) * ∑ n ∈ logSupport x ω,
            (1 / ((H : ℝ) * (n : ℝ))) *
              ‖∑ j ∈ Finset.Icc 1 H,
                g₁ (a * n + j) * stdExp (-(j : ℝ) * (ξ.val : ℝ) / (H : ℝ))‖)
        ≤ ∑ _ξ ∈ Ξ, (a : ℝ) * (2 * δ₂₄ + δ_aff) := Finset.sum_le_sum hξ_bd
      _ = (Ξ.card : ℝ) * ((a : ℝ) * (2 * δ₂₄ + δ_aff)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ C_res * ((a : ℝ) * (2 * δ₂₄ + δ_aff)) :=
          mul_le_mul_of_nonneg_right hΞ_card (by positivity)
      _ ≤ C_res * ((a : ℝ) * (2 * δ₂₄ + ε ^ 2 / (2 * C_res * (a : ℝ)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (by linarith) ha_pos.le) hC_res_pos.le
      _ = ε ^ 2 := by
          rw [hδ₂₄_def]
          field_simp [hC_res_pos.ne', ha_pos.ne']
          ring
  refine h1.trans ?_
  refine div_le_div_of_nonneg_right ?_ hlogH.le
  refine mul_le_mul_of_nonneg_right ?_ hHpos.le
  have := mul_le_mul_of_nonneg_left (show ε ^ 2 + ∑ ξ ∈ Ξ,
      ((1 / harmonicMass x ω) * ∑ n ∈ logSupport x ω,
        (1 / ((H : ℝ) * (n : ℝ))) *
          ‖∑ j ∈ Finset.Icc 1 H,
            g₁ (a * n + j) * stdExp (-(j : ℝ) * (ξ.val : ℝ) / (H : ℝ))‖) ≤ 2 * ε ^ 2 by
    linarith) hC_cm_pos.le
  linarith

end ContradictionAux

/-! ### Section 5: Proof of Theorem 2.3 -/

/-- Theorem 2.3 of `arXiv:1509.05422v4` (normalised completely multiplicative form of the
logarithmically averaged nonasymptotic Elliott conjecture). -/
theorem theorem23 : Theorem23Statement := by
  intro a ha b h hh ε_orig hε_orig
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  set c₀ : ℝ := 1 / (4 * (a : ℝ)) with hc₀
  have hc₀_pos : 0 < c₀ := by positivity
  -- Obtain constants depending only on `(a, b, h)`
  obtain ⟨c₂₆, hc₂₆_pos, ε₀_26, hε₀_26, h26⟩ := prop26_discretized a b h ha hh c₀ hc₀_pos
  obtain ⟨ε₀_hoef, hε₀_hoef, hhoef⟩ := hoeffding
  obtain ⟨C_cm, hC_cm_pos, hcm⟩ := circle_method a b h ha hh
  -- Shrink `ε` so that `K * ε < c₂₆`
  set K : ℝ := 2 + 16 * Real.log 4 + 2 * C_cm with hK
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hK_pos : 0 < K := by positivity
  set ε : ℝ := min ε_orig (min (min ε₀_26 ε₀_hoef) (min 1 (c₂₆ / (2 * K)))) with hε_def
  have hε_pos : 0 < ε := by
    rw [hε_def]
    exact lt_min hε_orig (lt_min (lt_min hε₀_26 hε₀_hoef) (lt_min zero_lt_one (by positivity)))
  have hε_orig_le : ε ≤ ε_orig := min_le_left _ _
  have hε_26 : ε ≤ ε₀_26 := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
  have hε_hoef : ε ≤ ε₀_hoef := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
  have hε_1 : ε ≤ 1 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hε_contra : K * ε ≤ c₂₆ / 2 := by
    have h1 : ε ≤ c₂₆ / (2 * K) :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    have h2 := mul_le_mul_of_nonneg_left h1 hK_pos.le
    have e : K * (c₂₆ / (2 * K)) = c₂₆ / 2 := by field_simp [hK_pos.ne']; ring
    linarith
  -- Step 1: obtain lower bounds on `H_-` depending on `(a, b, h, ε)`
  set δ_wu : ℝ := ε ^ 2 / 432 with hδ_wu_def
  have hδ_wu_pos : 0 < δ_wu := by positivity
  obtain ⟨H₀_26, hH₀_26, h26'⟩ := h26 ε hε_pos hε_26
  obtain ⟨H₀_hoef, hH₀_hoef, hhoef'⟩ := hhoef a b h ε ha hh hε_pos hε_hoef
  obtain ⟨H₀_cm, hH₀_cm, hcm'⟩ := hcm ε hε_pos
  obtain ⟨C_res, hC_res_pos, H₀_res, hH₀_res, hres'⟩ := restriction_primes a b h ε ha hh hε_pos
  obtain ⟨δ₀, hδ₀_pos, H₀_wu, hH₀_wu, hwu'⟩ := weak_uniform a b h ε ha hh hε_pos δ_wu hδ_wu_pos
  set δ_mi : ℝ := δ_wu * δ₀ / 2 with hδ_mi_def
  have hδ_mi_pos : 0 < δ_mi := by positivity
  set δ₂₄ : ℝ := ε ^ 2 / (4 * C_res * (a : ℝ)) with hδ₂₄_def
  have hδ₂₄_pos : 0 < δ₂₄ := by positivity
  set δ_aff : ℝ := min (ε / (4 * (a : ℝ))) (ε ^ 2 / (2 * C_res * (a : ℝ))) with hδ_aff_def
  have hδ_aff_pos : 0 < δ_aff := lt_min (by positivity) (by positivity)
  obtain ⟨H₀_24, hH₀_24, h24'⟩ := prop24 a b h ε ha hh hε_pos δ₂₄ hδ₂₄_pos
  -- Choose `Hm` large enough for all requirements
  set H_num : ℝ := max (max 9 (4 / ε ^ 4))
      (max (2 * (a : ℝ) / ε ^ 2 + 1)
        (max (max (a : ℝ) (|(b : ℝ)| + 1)) ((2 * Real.log 2 / δ_mi) ^ 2))) with hH_num
  set Hm : ℝ := max (max (max H₀_26 H₀_hoef) (max H₀_cm H₀_res))
      (max (max H₀_wu H₀_24) H_num) with hHm_def
  have hHm_26 : H₀_26 ≤ Hm :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hHm_hoef : H₀_hoef ≤ Hm :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hHm_cm : H₀_cm ≤ Hm :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hHm_res : H₀_res ≤ Hm :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hHm_wu : H₀_wu ≤ Hm :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hHm_24 : H₀_24 ≤ Hm :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hHm_num : H_num ≤ Hm := le_trans (le_max_right _ _) (le_max_right _ _)
  have hHm_9 : 9 ≤ Hm :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hHm_num)
  have hHm_4 : 4 / ε ^ 4 ≤ Hm :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hHm_num)
  have hHm_a2 : 2 * (a : ℝ) / ε ^ 2 + 1 ≤ Hm :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hHm_num)
  have hHm_a : (a : ℝ) ≤ Hm :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hHm_num)))
  have hHm_b : |(b : ℝ)| + 1 ≤ Hm :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hHm_num)))
  have hHm_log2 : (2 * Real.log 2 / δ_mi) ^ 2 ≤ Hm :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) hHm_num))
  have hHm_1 : 1 ≤ Hm := by linarith
  -- Step 2: choose `Hp` via Lemma 3.2 (entropy decrement)
  obtain ⟨Hp, hHmHp, hed'⟩ := entropy_decrement a b h ε ha hh hε_pos δ_mi hδ_mi_pos Hm hHm_1
  have hHp_1 : 1 ≤ Hp := hHm_1.trans hHmHp
  -- Step 3: choose `A` large enough in terms of `Hp`
  obtain ⟨A₀_26, hA₀_26, h26''⟩ := h26' Hm hHm_26 Hp hHmHp
  obtain ⟨A₀_wu, hA₀_wu, hwu''⟩ := hwu' Hm hHm_wu Hp hHmHp
  obtain ⟨A₀_ed, hA₀_ed, hed''⟩ := hed' Hp le_rfl
  obtain ⟨A₀_24, hA₀_24, h24''⟩ := h24' Hm hHm_24 Hp hHmHp
  obtain ⟨A₀_aff, hA₀_aff, haff''⟩ := approx_affine_invariance Hp hHp_1 δ_aff hδ_aff_pos
  set M_PH : ℕ := 4 ^ ⌊ε ^ 2 * Hp⌋₊ with hM_PH
  set A₀_mass : ℝ := 2 * Real.exp ((M_PH : ℝ) ^ 2) with hA₀_mass
  set A : ℝ := max (max (max A₀_26 A₀_wu) (max A₀_ed A₀_24))
      (max (max A₀_aff A₀_mass) 16) with hA_def
  have hA_26 : A₀_26 ≤ A :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hA_wu : A₀_wu ≤ A :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hA_ed : A₀_ed ≤ A :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hA_24 : A₀_24 ≤ A :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hA_aff : A₀_aff ≤ A :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hA_mass : A₀_mass ≤ A :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hA_16 : 16 ≤ A := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨A, by linarith, fun x ω hAω hωx hωlog g₁ g₂ hcm₁ hcm₂ hg₁ hg₂ hnonpret => ?_⟩
  -- Argue by contradiction
  by_contra hcontra
  push_neg at hcontra
  have hω16 : 16 ≤ ω := hA_16.trans hAω
  have hlogω_pos : 0 < Real.log ω := Real.log_pos (by linarith)
  have h24_fail : ε * Real.log ω <
      ‖∑ n ∈ Finset.Ioc ⌊x / ω⌋₊ ⌊x⌋₊,
        evalPos g₁ ((a : ℤ) * (n : ℤ) + b) *
        evalPos g₂ ((a : ℤ) * (n : ℤ) + b + h) / (n : ℂ)‖ :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hε_orig_le hlogω_pos.le) hcontra
  have hW_half : Real.log ω / 2 ≤ harmonicMass x ω :=
    ContradictionAux.half_log_le_harmonicMass hω16 hωx
  have hW_upper : harmonicMass x ω ≤ 2 * Real.log ω :=
    ContradictionAux.harmonicMass_le_two_log hω16 hωx hωlog
  have hW_pos : 0 < harmonicMass x ω := by linarith
  -- Step (2.7): `ε / 2 < ‖logExpect (g₁(an+b) g₂(an+b+h))‖`
  have h27 : ε / 2 < ‖logExpect x ω (fun n =>
      evalPos g₁ ((a : ℤ) * (n : ℤ) + b) * evalPos g₂ ((a : ℤ) * (n : ℤ) + b + h))‖ := by
    unfold logExpect
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hW_pos.le, lt_div_iff₀ hW_pos]
    have hmul : ε / 2 * harmonicMass x ω ≤ ε / 2 * (2 * Real.log ω) :=
      mul_le_mul_of_nonneg_left hW_upper (by positivity)
    linarith
  -- Step (2.10): `c₀ * ε ≤ ‖logExpect (1_{n ≡ b (a)} g₁(n) g₂(n+h))‖` via Lemma 2.5
  have h210 : c₀ * ε ≤ ‖logExpect x ω (fun n =>
      if Int.ModEq (a : ℤ) (n : ℤ) b then g₁ n * evalPos g₂ ((n : ℤ) + h) else 0)‖ := by
    set X0 : ℕ → ℂ := fun n => g₁ n * evalPos g₂ ((n : ℤ) + h) with hX0
    have hX0_bd : ∀ n : ℕ, 1 ≤ n → ‖X0 n‖ ≤ 1 := by
      intro n hn
      rw [hX0, norm_mul, hg₁ n hn, one_mul]
      unfold evalPos
      split_ifs with hpos
      · rw [hg₂ _ (by omega)]
      · simp
    have haff_210 := haff'' A hA_aff x ω hAω hωx a ha (hHm_a.trans hHmHp)
      b (by linarith [hHm_b.trans hHmHp]) X0 hX0_bd
    have hX0_eval : (fun n : ℕ => evalPos X0 ((a : ℤ) * (n : ℤ) + b)) =
        (fun n : ℕ => evalPos g₁ ((a : ℤ) * (n : ℤ) + b) *
          evalPos g₂ ((a : ℤ) * (n : ℤ) + b + h)) := by
      ext n
      by_cases hpos : (0 : ℤ) < (a : ℤ) * (n : ℤ) + b
      · rw [evalPos, if_pos hpos, evalPos, if_pos hpos, hX0]
        dsimp only
        rw [Int.toNat_of_nonneg hpos.le]
      · rw [evalPos, if_neg hpos, evalPos, if_neg hpos, zero_mul]
    rw [hX0_eval] at haff_210
    have hrev : ‖(1 / (a : ℂ)) * logExpect x ω (fun n =>
          evalPos g₁ ((a : ℤ) * (n : ℤ) + b) * evalPos g₂ ((a : ℤ) * (n : ℤ) + b + h))‖ -
        ‖logExpect x ω (fun n => if Int.ModEq (a : ℤ) (n : ℤ) b then X0 n else 0)‖ ≤ δ_aff := by
      have h1 := norm_sub_norm_le
        ((1 / (a : ℂ)) * logExpect x ω (fun n =>
          evalPos g₁ ((a : ℤ) * (n : ℤ) + b) * evalPos g₂ ((a : ℤ) * (n : ℤ) + b + h)))
        (logExpect x ω (fun n => if Int.ModEq (a : ℤ) (n : ℤ) b then X0 n else 0))
      rw [norm_sub_rev] at h1
      exact h1.trans haff_210
    rw [norm_mul, norm_div, norm_one, Complex.norm_natCast] at hrev
    have hδ_aff_1 : δ_aff ≤ ε / (4 * (a : ℝ)) := min_le_left _ _
    have hmul : 1 / (a : ℝ) * (ε / 2) <
        1 / (a : ℝ) * ‖logExpect x ω (fun n =>
          evalPos g₁ ((a : ℤ) * (n : ℤ) + b) * evalPos g₂ ((a : ℤ) * (n : ℤ) + b + h))‖ :=
      mul_lt_mul_of_pos_left h27 (by positivity)
    have e1 : c₀ * ε = 1 / (a : ℝ) * (ε / 2) - ε / (4 * (a : ℝ)) := by
      rw [hc₀]; ring
    linarith
  -- Step 4: choose `H ∈ [Hm, Hp]` with `a ∣ H` and small mutual information via Lemma 3.2
  obtain ⟨H, hHmH, hHHp, haH, hMI⟩ :=
    hed'' A hA_ed x ω g₁ g₂ hAω hωx hωlog hcm₁ hcm₂ hg₁ hg₂
  have hH_9 : (9 : ℝ) ≤ (H : ℝ) := hHm_9.trans hHmH
  have hH2 : 2 ≤ H := by
    have : (2 : ℝ) ≤ (H : ℝ) := by linarith
    exact_mod_cast this
  have hH1 : 1 ≤ H := by omega
  have hHpos : (0 : ℝ) < (H : ℝ) := by linarith
  have hlogH : 0 < Real.log (H : ℝ) := Real.log_pos (by linarith)
  have hH4 : 4 / ε ^ 4 ≤ (H : ℝ) := hHm_4.trans hHmH
  have hHa : 2 * (a : ℝ) / ε ^ 2 < (H : ℝ) := by linarith [hHm_a2.trans hHmH]
  -- Lower bound from Proposition 2.6 (discretised), equation (2.17)
  have hlow : c₂₆ * ε * (H : ℝ) / Real.log (H : ℝ) ≤
      ‖logExpect x ω (prop26SumRounded a b h ε H g₁ g₂)‖ :=
    h26'' A hA_26 x ω g₁ g₂ hAω hωx hωlog hcm₁ hcm₂ hg₁ hg₂ h210 H hHmH hHHp
  -- Harmonic mass dominates `(PHprod ε H)^2`
  have hW_PH : (PHprod ε H : ℝ) ^ 2 ≤ harmonicMass x ω := by
    have h1 : (M_PH : ℝ) ^ 2 ≤ harmonicMass x ω :=
      EntropyAux.mass_ge x ω ((M_PH : ℝ) ^ 2) (by positivity) (hA_mass.trans hAω) hωx
    have h2 : PHprod ε H ≤ M_PH := by
      rw [hM_PH]
      refine (EntropyAux.PHprod_le ε H).trans
        (Nat.pow_le_pow_right (by norm_num) (Nat.floor_mono ?_))
      exact mul_le_mul_of_nonneg_left hHHp (by positivity)
    have h3 : (PHprod ε H : ℝ) ≤ (M_PH : ℝ) := by exact_mod_cast h2
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) h3 2).trans h1
  -- `Real.log 2 ≤ δ_mi * H / log H`
  have hlog2_bd : Real.log 2 ≤ δ_mi * (H : ℝ) / Real.log (H : ℝ) := by
    have hsq : Real.sqrt (H : ℝ) * Real.sqrt (H : ℝ) = (H : ℝ) := Real.mul_self_sqrt hHpos.le
    have hsq_pos : 0 < Real.sqrt (H : ℝ) := Real.sqrt_pos.2 hHpos
    have hlog_sq : Real.log (H : ℝ) ≤ 2 * Real.sqrt (H : ℝ) := by
      have := Real.log_le_sub_one_of_pos hsq_pos
      rw [Real.log_sqrt hHpos.le] at this
      linarith
    have hsq_ge : 2 * Real.log 2 / δ_mi ≤ Real.sqrt (H : ℝ) := by
      have h1 := Real.sqrt_le_sqrt (hHm_log2.trans hHmH)
      rwa [Real.sqrt_sq (by positivity)] at h1
    rw [le_div_iff₀ hlogH]
    have h2 : 2 * Real.log 2 ≤ δ_mi * Real.sqrt (H : ℝ) := by
      linarith [(div_le_iff₀ hδ_mi_pos).mp hsq_ge]
    have h3 := mul_le_mul_of_nonneg_left hlog_sq (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
    have h4 : 2 * Real.log 2 * Real.sqrt (H : ℝ) ≤ δ_mi * (H : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right h2 hsq_pos.le
      rw [mul_assoc δ_mi, hsq] at hmul
      exact hmul
    linarith
  -- Step 5: upper bound on `‖logExpect (Fval - FvalMean)‖` via Lemmas 3.2, 3.3, 3.5
  have hFval_diff : ‖logExpect x ω (prop26SumRounded a b h ε H g₁ g₂) -
      logExpect x ω (fun n => FvalMean a b h ε H g₁ g₂ (XH a ε H g₁ g₂ n))‖ ≤
      2 * ε ^ 2 * (H : ℝ) / Real.log (H : ℝ) := by
    refine ContradictionAux.fval_diff_bound a b h ε H x ω δ_wu δ₀ g₁ g₂
      ha hε_pos hε_1 hH2 hH4 hδ_wu_def hδ_wu_pos hδ₀_pos hW_pos hW_PH hg₁ hg₂ hMI hlog2_bd ?_
    intro xval hxval hgood_x
    obtain ⟨n₀, _, rfl⟩ := Finset.mem_image.1 hxval
    have hcard_E := hhoef' H (hHm_hoef.trans hHmH) haH g₁ g₂ hg₁ hg₂
      (XH a ε H g₁ g₂ n₀) ⟨n₀, rfl⟩
    exact hwu'' A hA_wu x ω g₁ g₂ hAω hωx hωlog hcm₁ hcm₂ hg₁ hg₂
      H hHmH hHHp haH (XH a ε H g₁ g₂ n₀) hgood_x _ hcard_E
  -- Step 6: unround `FvalMean` and apply Circle Method (Lemma 3.6) + Restriction (Lemma 3.7)
  set g₁' : ℕ → ℂ := fun m => starRingEnd ℂ (g₁ m) with hg₁'_def
  set g₂' : ℕ → ℂ := fun m => starRingEnd ℂ (g₂ m) with hg₂'_def
  have hg₁' : ∀ m : ℕ, 1 ≤ m → ‖g₁' m‖ = 1 := fun m hm => by
    rw [hg₁'_def, RCLike.norm_conj]; exact hg₁ m hm
  have hg₂' : ∀ m : ℕ, 1 ≤ m → ‖g₂' m‖ = 1 := fun m hm => by
    rw [hg₂'_def, RCLike.norm_conj]; exact hg₂ m hm
  set unrounded : ℕ → ℂ := fun n =>
    ∑ p ∈ primesPH ε H, ((g₁' p * g₂' p) / (p : ℂ)) *
      ∑ j ∈ Finset.Icc 1 H,
        if (1 ≤ (j : ℤ) + (p : ℤ) * h ∧ (j : ℤ) + (p : ℤ) * h ≤ (H : ℤ)) ∧
            Int.ModEq (a : ℤ) (j : ℤ) ((p : ℤ) * b)
        then g₁ (a * n + j) * g₂ (a * n + ((j : ℤ) + (p : ℤ) * h).toNat)
        else 0 with hunrounded
  have hunround_diff : ‖logExpect x ω (fun n => FvalMean a b h ε H g₁ g₂ (XH a ε H g₁ g₂ n)) -
      logExpect x ω unrounded‖ ≤ (16 * Real.log 4) * ε ^ 2 * (H : ℝ) / Real.log (H : ℝ) := by
    rw [← ContradictionAux.logExpect_sub]
    refine (ContradictionAux.norm_logExpect_le_sum x ω hW_pos _).trans ?_
    have hpt : ∀ n ∈ logSupport x ω,
        logWeight n * ‖FvalMean a b h ε H g₁ g₂ (XH a ε H g₁ g₂ n) - unrounded n‖ ≤
        logWeight n * ((16 * Real.log 4) * ε ^ 2 * (H : ℝ) / Real.log (H : ℝ)) := by
      intro n hn
      refine mul_le_mul_of_nonneg_left ?_ (EntropyAux.logWeight_pos x ω n hn).le
      have heq : unrounded n =
          ∑ p ∈ primesPH ε H, (starRingEnd ℂ (g₁ p * g₂ p) / (p : ℂ)) *
            ∑ j ∈ Finset.Icc 1 H,
              if (1 ≤ (j : ℤ) + (p : ℤ) * h ∧ (j : ℤ) + (p : ℤ) * h ≤ (H : ℤ)) ∧
                  Int.ModEq (a : ℤ) (j : ℤ) ((p : ℤ) * b)
              then g₁ (a * n + j) * g₂ (a * n + ((j : ℤ) + (p : ℤ) * h).toNat)
              else 0 := by
        rw [hunrounded]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [hg₁'_def, hg₂'_def, map_mul]
      rw [heq]
      exact ContradictionAux.norm_FvalMean_sub_unrounded_le a b h ε H g₁ g₂
        ha hε_pos hε_1 hH2 hH4 hHa hg₁ hg₂ n
    calc (∑ n ∈ logSupport x ω,
            logWeight n * ‖FvalMean a b h ε H g₁ g₂ (XH a ε H g₁ g₂ n) - unrounded n‖) /
            harmonicMass x ω
        ≤ (∑ n ∈ logSupport x ω,
            logWeight n * ((16 * Real.log 4) * ε ^ 2 * (H : ℝ) / Real.log (H : ℝ))) /
            harmonicMass x ω :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum hpt) hW_pos.le
      _ = (harmonicMass x ω / harmonicMass x ω) *
            ((16 * Real.log 4) * ε ^ 2 * (H : ℝ) / Real.log (H : ℝ)) := by
          rw [← Finset.sum_mul, mul_div_right_comm]; rfl
      _ = (16 * Real.log 4) * ε ^ 2 * (H : ℝ) / Real.log (H : ℝ) := by
          rw [div_self hW_pos.ne', one_mul]
  -- Circle method + Restriction + Proposition 2.4 bound on `logExpect x ω unrounded`
  have hunround_bd : ‖logExpect x ω unrounded‖ ≤
      2 * C_cm * ε ^ 2 * (H : ℝ) / Real.log (H : ℝ) := by
    set Ξ := XiH a b h ε H g₁' g₂' with hΞ
    refine ContradictionAux.unrounded_expect_bound a H x ω ε C_cm C_res δ₂₄ δ_aff g₁ Ξ unrounded
      ha hH2 hC_cm_pos hC_res_pos hδ₂₄_def
      (min_le_right _ _) hδ_aff_pos.le hW_pos ?_ ?_ ?_
    · intro n _
      exact hcm' H (hHm_cm.trans hHmH) haH g₁' g₂' hg₁' hg₂'
        (fun j => g₁ (a * n + j)) (fun j => g₂ (a * n + j))
        (fun j hj => (hg₁ _ (by omega)).le) (fun j hj => (hg₂ _ (by omega)).le)
    · intro ξ _
      set α : ℝ := -((ξ.val : ℝ) / (H : ℝ)) with hα
      have hexp : ∀ j : ℕ, -(j : ℝ) * (ξ.val : ℝ) / (H : ℝ) = (j : ℝ) * α := fun j => by
        rw [hα]; ring
      simp_rw [hexp]
      have h24_ξ := h24'' A hA_24 x ω g₁ hAω hωx hωlog hcm₁ hg₁ hnonpret H hHmH hHHp α
      set Xξ : ℕ → ℂ := fun k =>
        (((1 / (H : ℝ)) * ‖∑ j ∈ Finset.Icc 1 H, g₁ (k + j) * stdExp ((j : ℝ) * α)‖ : ℝ) : ℂ)
      have hXξ_bd : ∀ k : ℕ, 1 ≤ k → ‖Xξ k‖ ≤ 1 := by
        intro k _
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        rw [one_div_mul_eq_div, div_le_one hHpos]
        refine (norm_sum_le _ _).trans ?_
        have hpt : ∀ j ∈ Finset.Icc 1 H, ‖g₁ (k + j) * stdExp ((j : ℝ) * α)‖ ≤ 1 := by
          intro j hj
          have hj1 := (Finset.mem_Icc.mp hj).1
          rw [norm_mul, hg₁ (k + j) (by omega), one_mul]
          unfold stdExp
          rw [Complex.norm_eq_abs, Complex.abs_exp_ofReal_mul_I]
        refine (Finset.sum_le_sum hpt).trans_eq ?_
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
      have haff_ξ := haff'' A hA_aff x ω hAω hωx a ha (hHm_a.trans hHmHp)
        0 (by rw [Int.cast_zero, abs_zero]; linarith) Xξ hXξ_bd
      exact ContradictionAux.short_sum_dilated_bound a H x ω α δ₂₄ δ_aff g₁
        ha hH1 hlogω_pos hW_half h24_ξ haff_ξ
    · exact hres' H (hHm_res.trans hHmH) haH g₁' g₂' hg₁' hg₂'
  -- Final contradiction: `c₂₆ * ε * H / log H ≤ K * ε² * H / log H`, contradicting `K * ε ≤ c₂₆ / 2`
  have hupper : ‖logExpect x ω (prop26SumRounded a b h ε H g₁ g₂)‖ ≤
      K * ε ^ 2 * (H : ℝ) / Real.log (H : ℝ) := by
    have htri : ‖logExpect x ω (prop26SumRounded a b h ε H g₁ g₂)‖ ≤
        ‖logExpect x ω (prop26SumRounded a b h ε H g₁ g₂) -
          logExpect x ω (fun n => FvalMean a b h ε H g₁ g₂ (XH a ε H g₁ g₂ n))‖ +
        ‖logExpect x ω (fun n => FvalMean a b h ε H g₁ g₂ (XH a ε H g₁ g₂ n)) -
          logExpect x ω unrounded‖ +
        ‖logExpect x ω unrounded‖ := by
      have h1 := norm_add_le
        (logExpect x ω (prop26SumRounded a b h ε H g₁ g₂) -
          logExpect x ω (fun n => FvalMean a b h ε H g₁ g₂ (XH a ε H g₁ g₂ n)))
        (logExpect x ω (fun n => FvalMean a b h ε H g₁ g₂ (XH a ε H g₁ g₂ n)))
      have h2 := norm_add_le
        (logExpect x ω (fun n => FvalMean a b h ε H g₁ g₂ (XH a ε H g₁ g₂ n)) -
          logExpect x ω unrounded)
        (logExpect x ω unrounded)
      rw [sub_add_cancel] at h1 h2
      linarith
    have eK : K * ε ^ 2 * (H : ℝ) / Real.log (H : ℝ) =
        2 * ε ^ 2 * (H : ℝ) / Real.log (H : ℝ) +
        (16 * Real.log 4) * ε ^ 2 * (H : ℝ) / Real.log (H : ℝ) +
        2 * C_cm * ε ^ 2 * (H : ℝ) / Real.log (H : ℝ) := by
      rw [hK]; ring
    linarith
  have hcomb : c₂₆ * ε * (H : ℝ) / Real.log (H : ℝ) ≤
      K * ε ^ 2 * (H : ℝ) / Real.log (H : ℝ) := hlow.trans hupper
  have hscale_pos : 0 < ε * (H : ℝ) / Real.log (H : ℝ) := by positivity
  have hcomb' : c₂₆ * (ε * (H : ℝ) / Real.log (H : ℝ)) ≤
      (K * ε) * (ε * (H : ℝ) / Real.log (H : ℝ)) := by
    have e1 : c₂₆ * ε * (H : ℝ) / Real.log (H : ℝ) =
        c₂₆ * (ε * (H : ℝ) / Real.log (H : ℝ)) := by ring
    have e2 : K * ε ^ 2 * (H : ℝ) / Real.log (H : ℝ) =
        (K * ε) * (ε * (H : ℝ) / Real.log (H : ℝ)) := by ring
    linarith
  have hle : c₂₆ ≤ K * ε := le_of_mul_le_mul_right hcomb' hscale_pos
  have hhalf : c₂₆ ≤ c₂₆ / 2 := hle.trans hε_contra
  linarith only [hhalf, hc₂₆_pos]

end ErdosDiscrepancy.Impl.LogAveragedElliott
