import Mathlib
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound.Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound.LemmaA6

/-!
# The pointwise low-frequency bound (MRT eq. (A.7))

`∑_{X ≤ n ≤ 2X, n typical} f(n) n^{-1-it}` is bounded by partial summation from the summatory
bound of Lemma A.6 at every scale `y ∈ [X, 2X]`.  The merged lemmas are stated with
`√y ≤ X₀`, which fails for `y > X₀²`; the two theorems that depend on it (renormalisation and
the Halász bound at `t₁`) are therefore re-run here under the weaker hypotheses that
their proofs actually need.
-/

noncomputable section

open scoped BigOperators Classical
open MeasureTheory
open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.Defs

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound

namespace PointwiseAux

lemma four_lt_log_X₀ {η X₀ : ℝ} {P Q : ℕ → ℝ} {J : ℕ} (hV : ValidIntervals η X₀ P Q J)
    (hX₀ : 0 ≤ X₀) : 4 < Real.log X₀ ∧ 1 < X₀ := by
  have hQ1 : 10 < Q 1 := hV.P_one_gt.trans (hV.P_lt_Q 1 le_rfl)
  have hsq : 2 < Real.sqrt (Real.log X₀) := by
    have h1 : 10 < Real.exp (Real.sqrt (Real.log X₀)) := hQ1.trans_le hV.Q_one_le
    by_contra h
    have h2 : Real.exp (Real.sqrt (Real.log X₀)) ≤ Real.exp 2 :=
      Real.exp_le_exp.2 (not_lt.1 h)
    have h3 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have h4 := Real.exp_one_lt_d9
    have h5 : Real.exp 1 * Real.exp 1 ≤ 3 * 3 :=
      mul_le_mul (by linarith) (by linarith) (Real.exp_pos _).le (by norm_num)
    linarith
  have hlog : 4 < Real.log X₀ := by
    have h := (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 2)).1 hsq
    exact lt_of_eq_of_lt (by norm_num) h
  exact ⟨hlog, (Real.log_pos_iff hX₀).1 (by linarith)⟩

lemma primeDist_mono {f : ℕ → ℂ} (hf1 : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) (t : ℝ) {X Y : ℝ}
    (h : X ≤ Y) : primeDist f t X ≤ primeDist f t Y := by
  unfold primeDist
  refine Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right (Nat.floor_le_floor h)))
    fun p hp _ => ?_
  have hpp : Nat.Prime p := (Finset.mem_filter.mp hp).2
  have hpz : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
  have hz : ‖f p * (p : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ≤ 1 := by
    rw [norm_mul, norm_prime_cpow_neg_I p hpp.pos t, mul_one]
    exact hf1 p hpp.one_le
  have hre : (f p * (p : ℂ) ^ (-(t : ℂ) * Complex.I)).re ≤ 1 :=
    le_trans (re_le_norm_complex _) hz
  exact div_nonneg (by linarith) hpz.le

/-- The prime reciprocal estimate at a scale `X ∈ [X₁, 2X₁]`. -/
theorem primeSum_scaled : ∃ C : ℝ, 0 < C ∧
    ∀ (η X₀ X₁ X t₁ : ℝ) (P Q : ℕ → ℝ) (J : ℕ) (f : ℕ → ℂ) (I : Finset ℕ),
      ValidIntervals η X₀ P Q J →
      Real.sqrt X₁ ≤ X₀ → X₀ ≤ X₁ → X₁ ≤ X → X ≤ 2 * X₁ →
      IsCompletelyMultiplicative f →
      (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) →
      -X₁ ≤ t₁ → t₁ ≤ X₁ →
      primeDist f t₁ X₁ < (1 / 8 : ℝ) * Real.log (Real.log X₁) →
      I ⊆ Finset.Icc 1 J →
      (∑ p ∈ (Finset.Icc 2 ⌊X⌋₊).filter Nat.Prime,
          ‖1 - f p * (p : ℂ) ^ (-(t₁ : ℂ) * Complex.I) * gSubset P Q I p‖ / (p : ℝ))
        ≤ (7 / 8 : ℝ) * Real.log (Real.log X) + C := by
  obtain ⟨C₀, hC₀, h0⟩ := primeSumBound
  refine ⟨C₀ + 4, by linarith, ?_⟩
  intro η X₀ X₁ X t₁ P Q J f I hV hsX hX₀X₁ hX₁X hX2 hf hfb ht1 ht2 hpd hI
  have hbase := h0 η X₀ X₁ t₁ P Q J f I hV hsX hX₀X₁ hf hfb ht1 ht2 hpd hI
  have hX₀nn : 0 ≤ X₀ := le_trans (Real.sqrt_nonneg X₁) hsX
  have hX₁1 : 1 < X₁ := lt_of_lt_of_le (four_lt_log_X₀ hV hX₀nn).2 hX₀X₁
  have hlog₁ : 0 < Real.log X₁ := Real.log_pos hX₁1
  have hloglog : Real.log (Real.log X₁) ≤ Real.log (Real.log X) :=
    Real.log_le_log hlog₁ (Real.log_le_log (by linarith) hX₁X)
  set a : ℕ → ℝ := fun p =>
    ‖1 - f p * (p : ℂ) ^ (-(t₁ : ℂ) * Complex.I) * gSubset P Q I p‖ / (p : ℝ) with ha
  have hN1 : 1 ≤ ⌊X₁⌋₊ := Nat.le_floor (by exact_mod_cast hX₁1.le)
  have hNM : ⌊X₁⌋₊ ≤ ⌊X⌋₊ := Nat.floor_le_floor hX₁X
  have hsplit : (Finset.Icc 2 ⌊X⌋₊).filter Nat.Prime =
      (Finset.Icc 2 ⌊X₁⌋₊).filter Nat.Prime ∪
        (Finset.Ioc ⌊X₁⌋₊ ⌊X⌋₊).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h2, h3⟩, hp⟩
      rcases le_or_lt p ⌊X₁⌋₊ with h | h
      · exact Or.inl ⟨⟨h2, h⟩, hp⟩
      · exact Or.inr ⟨⟨h, h3⟩, hp⟩
    · rintro (⟨⟨h2, h3⟩, hp⟩ | ⟨⟨h2, h3⟩, hp⟩)
      · exact ⟨⟨h2, le_trans h3 hNM⟩, hp⟩
      · exact ⟨⟨hp.two_le, h3⟩, hp⟩
  have hdisj : Disjoint ((Finset.Icc 2 ⌊X₁⌋₊).filter Nat.Prime)
      ((Finset.Ioc ⌊X₁⌋₊ ⌊X⌋₊).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    rw [Finset.mem_filter, Finset.mem_Icc] at h1
    rw [Finset.mem_filter, Finset.mem_Ioc] at h2
    omega
  have htail : ∑ p ∈ (Finset.Ioc ⌊X₁⌋₊ ⌊X⌋₊).filter Nat.Prime, a p ≤ 4 := by
    have hterm : ∀ p ∈ (Finset.Ioc ⌊X₁⌋₊ ⌊X⌋₊).filter Nat.Prime, a p ≤ 2 / X₁ := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_Ioc] at hp
      have hpp := hp.2
      have hpX₁ : X₁ ≤ (p : ℝ) := by
        have h1 := Nat.lt_floor_add_one X₁
        have h2 : ((⌊X₁⌋₊ + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.1.1
        push_cast at h2
        linarith
      have hw : ‖f p * (p : ℂ) ^ (-(t₁ : ℂ) * Complex.I) * gSubset P Q I p‖ ≤ 1 := by
        rw [norm_mul, norm_mul, norm_prime_cpow_neg_I p hpp.pos t₁, mul_one]
        exact mul_le_one₀ (hfb p hpp.one_le) (norm_nonneg _) (gSubset_norm_le_one P Q I p)
      have h2 : ‖1 - f p * (p : ℂ) ^ (-(t₁ : ℂ) * Complex.I) * gSubset P Q I p‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_one]
        linarith
      simp only [ha]
      exact div_le_div₀ (by norm_num) h2 (by linarith) hpX₁
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (((Finset.Ioc ⌊X₁⌋₊ ⌊X⌋₊).filter Nat.Prime).card : ℝ) ≤ X₁ + 1 := by
      have h1 : ((Finset.Ioc ⌊X₁⌋₊ ⌊X⌋₊).filter Nat.Prime).card ≤ ⌊X⌋₊ - ⌊X₁⌋₊ :=
        le_trans (Finset.card_filter_le _ _) (by simp)
      have h2 : (((Finset.Ioc ⌊X₁⌋₊ ⌊X⌋₊).filter Nat.Prime).card : ℝ) ≤
          ((⌊X⌋₊ - ⌊X₁⌋₊ : ℕ) : ℝ) := by exact_mod_cast h1
      rw [Nat.cast_sub hNM] at h2
      have h3 : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le (by linarith)
      have h4 := Nat.lt_floor_add_one X₁
      linarith
    refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    linarith
  rw [hsplit, Finset.sum_union hdisj]
  have h1 : (7 / 8 : ℝ) * Real.log (Real.log X₁) ≤ 7 / 8 * Real.log (Real.log X) := by
    linarith
  linarith

/-- `renormalization` evaluated at a scale `X ∈ [X₁, 2X₁]`. -/
def RenormScaledStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (η X₀ X₁ X t₁ t : ℝ) (P Q : ℕ → ℝ) (J : ℕ) (f : ℕ → ℂ) (I : Finset ℕ),
      ValidIntervals η X₀ P Q J →
      Real.sqrt X₁ ≤ X₀ → X₀ ≤ X₁ → X₁ ≤ X → X ≤ 2 * X₁ →
      IsCompletelyMultiplicative f →
      (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) →
      -X₁ ≤ t₁ → t₁ ≤ X₁ →
      primeDist f t₁ X₁ < (1 / 8 : ℝ) * Real.log (Real.log X₁) →
      I ⊆ Finset.Icc 1 J →
      |t - t₁| ≤ (Real.log X₁) ^ (1 / 16 : ℝ) →
      ‖subsetSummatory P Q I f t X -
          (X : ℂ) ^ (Complex.I * (t₁ - t)) / (1 + Complex.I * (t₁ - t)) *
            subsetSummatory P Q I f t₁ X‖ ≤
        C * X / (Real.log X) ^ (1 / 10 : ℝ)

/-- The Halász bound at `t₁` under `X ≤ 2X₀²`. -/
def HalaszScaledStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (η X₀ X M t₁ : ℝ) (P Q : ℕ → ℝ) (J : ℕ) (f : ℕ → ℂ),
      ValidIntervals η X₀ P Q J →
      0 ≤ X₀ → X ≤ 2 * X₀ ^ 2 → X₀ ≤ X →
      IsCompletelyMultiplicative f →
      (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) →
      |t₁| ≤ X / 2 + (Real.log X) ^ (1 / 16 : ℝ) →
      0 ≤ M →
      (∀ v : ℝ, |v| ≤ (Real.log X) ^ 2 → 100 < Real.log X → M ≤ primeDist f (t₁ + v) X) →
      (1 / X) * ‖∑ I ∈ (Finset.Icc 1 J).powerset,
          (-1 : ℂ) ^ I.card * subsetSummatory P Q I f t₁ X‖ ≤
        C * (Real.exp (-(M / 2)) + (Real.log X) ^ (-(1 / 16 : ℝ)))

set_option maxHeartbeats 8000000 in
/-- `renormalization`, evaluated at a scale `X ∈ [X₁, 2X₁]`. -/
theorem renormalization_scaled : RenormScaledStatement := by
  obtain ⟨C_gs, hCgspos, hgs⟩ := gs_renorm_bound
  obtain ⟨C_ps, hCpspos, hps⟩ := primeSum_scaled
  let T : ℝ := Real.exp (Real.exp (Real.exp 100))
  let C : ℝ := max (2 * (Real.log T) ^ (1 / 10 : ℝ))
    (max (4 * C_gs * Real.exp (C_ps + 4)) 100)
  have hC_small : 2 * (Real.log T) ^ (1 / 10 : ℝ) ≤ C := le_max_left _ _
  have hC_abs0 : 4 * C_gs * Real.exp (C_ps + 4) ≤ C :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hC_ge100 : 100 ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  have hCpos : 0 < C := lt_of_lt_of_le (by norm_num) hC_ge100
  refine ⟨C, hCpos, ?_⟩
  intro η X₀ X₁ X t₁ t P Q J f I hV hsqrtX hX₀X₁ hX₁X hX2X₁ hfcm hf1 ht1lo ht1hi hpd hI htdiff₁
  have hX0X : X₀ ≤ X := hX₀X₁.trans hX₁X
  -- X > 1 from validity of intervals
  have hQ1gt10 : 10 < Q 1 := by
    have hP1 : 10 < P 1 := hV.P_one_gt
    have hPQ : P 1 < Q 1 := hV.P_lt_Q 1 (by norm_num)
    linarith
  have hexpQ1 : Q 1 ≤ Real.exp (Real.sqrt (Real.log X₀)) := hV.Q_one_le
  have hsqrtlog_pos : 0 < Real.sqrt (Real.log X₀) := by
    by_contra h
    have hsle : Real.sqrt (Real.log X₀) ≤ 0 := le_of_not_gt h
    have hle : Real.exp (Real.sqrt (Real.log X₀)) ≤ 1 := by
      calc Real.exp (Real.sqrt (Real.log X₀)) ≤ Real.exp 0 := Real.exp_le_exp.mpr hsle
        _ = 1 := by rw [Real.exp_zero]
    linarith
  have hlogX0_pos : 0 < Real.log X₀ := by
    have h := Real.sqrt_pos.mp hsqrtlog_pos
    exact h
  have hX0nonneg : 0 ≤ X₀ := le_trans (Real.sqrt_nonneg X₁) hsqrtX
  have hX0gt1 : 1 < X₀ := (Real.log_pos_iff hX0nonneg).mp hlogX0_pos
  have hX₁gt1 : 1 < X₁ := lt_of_lt_of_le hX0gt1 hX₀X₁
  have hXgt1 : 1 < X := lt_of_lt_of_le hX₁gt1 hX₁X
  have hXpos : (0 : ℝ) < X := by linarith
  have hlogXpos : 0 < Real.log X := Real.log_pos hXgt1
  have hlogX₁pos : 0 < Real.log X₁ := Real.log_pos hX₁gt1
  have hlog₁X : Real.log X₁ ≤ Real.log X := Real.log_le_log (by linarith) hX₁X
  have hpd_nonneg : 0 ≤ primeDist f t₁ X₁ := primeDist_nonneg hf1 t₁ X₁
  have hloglogXpos : 0 < Real.log (Real.log X) := by
    have h1 : 0 < Real.log (Real.log X₁) := by linarith
    exact lt_of_lt_of_le h1 (Real.log_le_log hlogX₁pos hlog₁X)
  have htdiff : |t - t₁| ≤ (Real.log X) ^ (1 / 16 : ℝ) :=
    htdiff₁.trans (Real.rpow_le_rpow hlogX₁pos.le hlog₁X (by norm_num))
  have hlogX_gt1 : 1 < Real.log X := (Real.log_pos_iff (le_of_lt hlogXpos)).mp hloglogXpos
  by_cases hXsmall : X ≤ T
  · -- small X: trivial bound
    have hlogT_pos : 0 < Real.log T := by
      have hTgt1 : 1 < T := by
        change (1 : ℝ) < Real.exp (Real.exp (Real.exp 100))
        have h1 : (0 : ℝ) < Real.exp (Real.exp 100) := Real.exp_pos _
        have := Real.add_one_le_exp (Real.exp (Real.exp 100))
        linarith
      exact Real.log_pos hTgt1
    have hlogle : Real.log X ≤ Real.log T := Real.log_le_log hXpos hXsmall
    have hpowle : (Real.log X) ^ (1 / 10 : ℝ) ≤ (Real.log T) ^ (1 / 10 : ℝ) :=
      Real.rpow_le_rpow (le_of_lt hlogXpos) hlogle (by norm_num)
    have hCge2 : 2 * (Real.log X) ^ (1 / 10 : ℝ) ≤ C := by
      have := mul_le_mul_of_nonneg_left hpowle (by norm_num : (0 : ℝ) ≤ 2)
      linarith
    have hpowpos : 0 < (Real.log X) ^ (1 / 10 : ℝ) :=
      Real.rpow_pos_of_pos hlogXpos _
    have hSt_norm : ‖subsetSummatory P Q I f t X‖ ≤ (⌊X⌋₊ : ℝ) :=
      norm_subsetSummatory_le_floor P Q I f t X hf1
    have hS1_norm : ‖subsetSummatory P Q I f t₁ X‖ ≤ (⌊X⌋₊ : ℝ) :=
      norm_subsetSummatory_le_floor P Q I f t₁ X hf1
    have hflo_le_X : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le (le_of_lt hXpos)
    have hmain_norm :
        ‖(X : ℂ) ^ (Complex.I * (t₁ - t)) / (1 + Complex.I * (t₁ - t))‖ ≤ 1 := by
      change ‖(X : ℂ) ^ (Complex.I * ((t₁ : ℂ) - (t : ℂ))) /
          (1 + Complex.I * ((t₁ : ℂ) - (t : ℂ)))‖ ≤ 1
      let zc : ℂ := Complex.I * ((t₁ : ℂ) - (t : ℂ))
      have hzre : zc.re = 0 := by
        unfold zc
        simp [Complex.mul_re]
      have hnum : ‖(X : ℂ) ^ zc‖ = 1 := by
        have h := Complex.abs_cpow_eq_rpow_re_of_pos hXpos zc
        rw [Complex.norm_eq_abs, h, hzre]
        simp
      have hden_ge : 1 ≤ ‖(1 + zc : ℂ)‖ := by
        have hre : (1 + zc).re = 1 := by
          unfold zc
          simp [Complex.mul_re]
        have h := Complex.abs_re_le_abs (1 + zc)
        rw [Complex.norm_eq_abs]
        calc (1 : ℝ) = |(1 + zc).re| := by rw [hre]; simp
          _ ≤ Complex.abs (1 + zc) := h
      rw [norm_div, hnum]
      exact div_le_one_of_le₀ hden_ge (norm_nonneg _)
    have hdiff_bound :
        ‖subsetSummatory P Q I f t X -
            (X : ℂ) ^ (Complex.I * (t₁ - t)) / (1 + Complex.I * (t₁ - t)) *
              subsetSummatory P Q I f t₁ X‖ ≤ 2 * X := by
      calc ‖subsetSummatory P Q I f t X -
            (X : ℂ) ^ (Complex.I * (t₁ - t)) / (1 + Complex.I * (t₁ - t)) *
              subsetSummatory P Q I f t₁ X‖
          ≤ ‖subsetSummatory P Q I f t X‖ +
              ‖(X : ℂ) ^ (Complex.I * (t₁ - t)) / (1 + Complex.I * (t₁ - t)) *
                subsetSummatory P Q I f t₁ X‖ := norm_sub_le _ _
        _ ≤ (⌊X⌋₊ : ℝ) + 1 * (⌊X⌋₊ : ℝ) := by
            apply add_le_add hSt_norm
            rw [norm_mul]
            exact mul_le_mul hmain_norm hS1_norm (norm_nonneg _) zero_le_one
        _ ≤ X + X := by linarith
        _ = 2 * X := by ring
    have hrhs : 2 * X ≤ C * X / (Real.log X) ^ (1 / 10 : ℝ) := by
      rw [le_div_iff₀ hpowpos]
      have h := mul_le_mul_of_nonneg_right hCge2 (le_of_lt hXpos)
      nlinarith
    exact le_trans hdiff_bound hrhs
  · -- large X
    have hXT : T ≤ X := le_of_not_ge hXsmall
    let N : ℕ := ⌊X⌋₊
    let α : ℝ := t₁ - t
    let a : ℝ := |α|
    have ha_nonneg : 0 ≤ a := abs_nonneg α
    let y : ℝ := Real.log X
    let H : ℝ := Real.log y
    have hTpos : 0 < T := Real.exp_pos _
    have hTgt1 : 1 < T := by
      change (1 : ℝ) < Real.exp (Real.exp (Real.exp 100))
      have h1 : (0 : ℝ) < Real.exp (Real.exp 100) := Real.exp_pos _
      have := Real.add_one_le_exp (Real.exp (Real.exp 100))
      linarith
    have hTlog : Real.log T = Real.exp (Real.exp 100) := by
      change Real.log (Real.exp (Real.exp (Real.exp 100))) = Real.exp (Real.exp 100)
      rw [Real.log_exp]
    have hXTlog : Real.log T ≤ y := Real.log_le_log hTpos hXT
    have hy_ge : Real.exp (Real.exp 100) ≤ y := by
      rw [← hTlog]; exact hXTlog
    have hypos : 0 < y := lt_of_lt_of_le (Real.exp_pos _) hy_ge
    have hHge : Real.exp 100 ≤ H := by
      have hmono := Real.log_le_log (Real.exp_pos (Real.exp 100)) hy_ge
      simpa [Real.log_exp] using hmono
    have hexp100_ge_38400 : (38400 : ℝ) ≤ Real.exp 100 := by
      have he10 : (11 : ℝ) ≤ Real.exp 10 := by
        have := Real.add_one_le_exp 10
        linarith
      have he100 : Real.exp 100 = (Real.exp 10) ^ 10 := by
        have h := Real.exp_nat_mul (10 : ℝ) 10
        norm_num at h
        simpa using h
      rw [he100]
      have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 11) he10 10
      norm_num at hp ⊢
      linarith
    have hHge38400 : 38400 ≤ H := le_trans hexp100_ge_38400 hHge
    have hHge1 : 1 ≤ H := by linarith
    -- N facts
    have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast (le_of_lt hXgt1))
    have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hNleX : (N : ℝ) ≤ X := Nat.floor_le (le_of_lt hXpos)
    have hXltN1 : X < (N : ℝ) + 1 := Nat.lt_floor_add_one X
    have hexp30_ge : (2 * 10 ^ 12 : ℝ) ≤ Real.exp 30 := by
      have he1 : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 27 / 10) he1 30
      have he30 : Real.exp 30 = (Real.exp 1) ^ 30 := by
        have hh := Real.exp_nat_mul (1 : ℝ) 30
        norm_num at hh
        simpa using hh
      rw [he30]
      have hnum : (2 * 10 ^ 12 : ℝ) ≤ (27 / 10 : ℝ) ^ 30 := by norm_num
      exact le_trans hnum h
    have hTge30 : Real.exp 30 ≤ T := by
      change Real.exp 30 ≤ Real.exp (Real.exp (Real.exp 100))
      apply Real.exp_le_exp.mpr
      have h100 : (30 : ℝ) ≤ Real.exp 100 := by
        have := Real.add_one_le_exp 100
        linarith
      exact le_trans h100 (by linarith [Real.add_one_le_exp (Real.exp 100)])
    have hXhalfN : X / 2 ≤ (N : ℝ) := by
      have hXge2 : (2 : ℝ) ≤ X := by
        have h1 : (2 : ℝ) ≤ Real.exp 30 := le_trans (by norm_num) hexp30_ge
        linarith [le_trans hTge30 hXT]
      nlinarith [hXltN1, hXge2]
    have hNge_real : ((10 ^ 12 : ℕ) : ℝ) ≤ (N : ℝ) := by
      have hTle : Real.exp 30 ≤ X := le_trans hTge30 hXT
      have hhalf : Real.exp 30 / 2 ≤ X / 2 := by
        apply div_le_div_of_nonneg_right hTle (by norm_num)
      have : (10 ^ 12 : ℝ) ≤ X / 2 := by
        calc (10 ^ 12 : ℝ) ≤ (2 * 10 ^ 12 : ℝ) / 2 := by norm_num
          _ ≤ Real.exp 30 / 2 := by linarith
          _ ≤ X / 2 := hhalf
      have hfinN : (10 ^ 12 : ℝ) ≤ (N : ℝ) := le_trans this hXhalfN
      norm_num at hfinN ⊢
      exact hfinN
    have hNge : 10 ^ 12 ≤ N := by exact_mod_cast hNge_real
    have hlogN_ge : y / 2 ≤ Real.log (N : ℝ) := by
      have hNgeXhalf : X / 2 ≤ (N : ℝ) := hXhalfN
      have hposX2 : 0 < X / 2 := by positivity
      have h1 : Real.log (X / 2) ≤ Real.log (N : ℝ) :=
        Real.log_le_log hposX2 hNgeXhalf
      have h2 : Real.log (X / 2) = y - Real.log 2 := by
        rw [Real.log_div (ne_of_gt hXpos) (by norm_num : (2 : ℝ) ≠ 0)]
      have h3 : Real.log 2 ≤ y / 2 := by
        have hlog2 : Real.log 2 ≤ 1 := by
          have := Real.log_two_lt_d9; norm_num at this; linarith
        have hexp2 : (2 : ℝ) ≤ Real.exp (Real.exp 100) := by
          have h100 : (1 : ℝ) ≤ Real.exp 100 := by
            have := Real.add_one_le_exp 100; linarith
          have h := Real.add_one_le_exp (Real.exp 100)
          linarith
        have hy2 : (2 : ℝ) ≤ y := le_trans hexp2 hy_ge
        linarith
      linarith
    have hlogNpos : 0 < Real.log (N : ℝ) := by linarith
    have hNdivLog_le : (N : ℝ) / Real.log (N : ℝ) ≤ 2 * X / y := by
      have h1 : (N : ℝ) / Real.log (N : ℝ) ≤ X / Real.log (N : ℝ) :=
        div_le_div_of_nonneg_right hNleX (le_of_lt hlogNpos)
      have h2 : X / Real.log (N : ℝ) ≤ X / (y / 2) := by
        apply div_le_div_of_nonneg_left (le_of_lt hXpos)
        · linarith
        · exact hlogN_ge
      have h3 : X / (y / 2) = 2 * X / y := by
        field_simp [ne_of_gt hypos]
        ring
      linarith
    -- alpha facts
    have ha_eq : a = |t - t₁| := by
      unfold a α
      rw [abs_sub_comm]
    have ha_le_rpow16 : a ≤ y ^ (1 / 16 : ℝ) := by
      have h := htdiff
      rw [ha_eq]
      simpa [y] using h
    have hy_rpow_div8 : y ^ (1 / 16 : ℝ) ≤ y / 8 := by
      apply rpow_inv16_le_div8 hypos
      linarith [hHge38400]
    have ha_le_div8 : a ≤ y / 8 := le_trans ha_le_rpow16 hy_rpow_div8
    have ha_le_logN4 : a ≤ Real.log (N : ℝ) / 4 := by
      linarith [ha_le_div8, hlogN_ge]
    have ha_sqrtN : |α| ≤ Real.sqrt (N : ℝ) := by
      have h1 : Real.log (N : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
        have h := Real.log_le_rpow_div (le_of_lt hNposR) (by norm_num : (0 : ℝ) < 1 / 2)
        have hsq : (N : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt (N : ℝ) :=
          (Real.sqrt_eq_rpow (N : ℝ)).symm
        rw [hsq] at h
        have hdiv : Real.sqrt (N : ℝ) / (1 / 2 : ℝ) = 2 * Real.sqrt (N : ℝ) := by
          field_simp
          ring
        rwa [hdiv] at h
      have hsqrtnn : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
      have hlogN4 : Real.log (N : ℝ) / 4 ≤ Real.sqrt (N : ℝ) := by linarith
      exact le_trans (by simpa [a] using ha_le_logN4) hlogN4
    have ha_logN : |α| ≤ Real.log (N : ℝ) := by
      have := ha_le_logN4
      have hlogNpos' := hlogNpos
      have hann : 0 ≤ a := abs_nonneg α
      show |α| ≤ Real.log (N : ℝ)
      have : a = |α| := rfl
      linarith
    have hlog1a : Real.log (1 + |α|) ≤ Real.log (N : ℝ) / 4 := by
      have hle : Real.log (1 + |α|) ≤ |α| := by
        have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + |α| by positivity)
        linarith
      linarith
    -- H and L bounds
    let L : ℝ := 1 + Real.log (1 + a)
    have hLge1 : 1 ≤ L := by
      unfold L
      have : 0 ≤ Real.log (1 + a) := Real.log_nonneg (by linarith)
      linarith
    have hlog1a_le2H : Real.log (1 + a) ≤ 2 * H := by
      have hlog2le1 : Real.log 2 ≤ 1 := by
        have := Real.log_two_lt_d9; norm_num at this; linarith
      have h1a_le : 1 + a ≤ 2 * y ^ (1 / 16 : ℝ) := by
        have hyge1 : (1 : ℝ) ≤ y := by
          have hexp2 : (2 : ℝ) ≤ Real.exp (Real.exp 100) := by
            have h100 : (1 : ℝ) ≤ Real.exp 100 := by
              have := Real.add_one_le_exp 100; linarith
            have h := Real.add_one_le_exp (Real.exp 100)
            linarith
          linarith [le_trans hexp2 hy_ge]
        have hyr : (1 : ℝ) ≤ y ^ (1 / 16 : ℝ) := Real.one_le_rpow hyge1 (by norm_num)
        linarith [ha_le_rpow16]
      have hlog_le := Real.log_le_log (show (0 : ℝ) < 1 + a by linarith) h1a_le
      have hlog_rhs : Real.log (2 * y ^ (1 / 16 : ℝ)) = Real.log 2 + (1 / 16) * H := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hypos]
      rw [hlog_rhs] at hlog_le
      have hH1 : (1 : ℝ) ≤ H := hHge1
      linarith
    have hL_le : L ≤ 3 * H := by
      unfold L
      linarith
    have hy_rpow_ge : 6 * H ≤ y ^ (1 / 40 : ℝ) := by
      have hexp := exp_div_ge_six hHge38400
      have hydef : y ^ (1 / 40 : ℝ) = Real.exp (H * (1 / 40)) := by
        rw [Real.rpow_def_of_pos hypos]
      have harg : H * (1 / 40 : ℝ) = H / 40 := by ring
      rw [hydef, harg]
      exact hexp
    have hL_le_y : L ≤ y ^ (1 / 40 : ℝ) := by linarith [hL_le, hy_rpow_ge]
    -- twist and prime-sum bound
    let hTw : ℕ → ℂ := twist P Q I f t₁
    have hTwcm : IsCompletelyMultiplicative hTw :=
      twist_isCompletelyMultiplicative P Q I f t₁ hfcm
    have hTwnorm : ∀ n : ℕ, 1 ≤ n → ‖hTw n‖ ≤ 1 :=
      fun n hn => twist_norm_le_one P Q I f t₁ hf1 hn
    have hprimeSum :
        ∑ p ∈ primeSet N, ‖hTw p - 1‖ / (p : ℝ)
          ≤ (7 / 8 : ℝ) * Real.log (Real.log X) + C_ps := by
      have hpsX := hps η X₀ X₁ X t₁ P Q J f I hV hsqrtX hX₀X₁ hX₁X hX2X₁ hfcm hf1 ht1lo ht1hi hpd hI
      have hEqSum :
          (∑ p ∈ primeSet N, ‖hTw p - 1‖ / (p : ℝ)) =
            ∑ p ∈ (Finset.Icc 2 ⌊X⌋₊).filter Nat.Prime,
              ‖1 - f p * (p : ℂ) ^ (-(t₁ : ℂ) * Complex.I) * gSubset P Q I p‖ / (p : ℝ) := by
        simp only [N, primeSet]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hval : hTw p = f p * (p : ℂ) ^ (-(t₁ : ℂ) * Complex.I) * gSubset P Q I p := by
          unfold hTw twist
          ring
        rw [hval, norm_sub_rev]
      rw [hEqSum]
      exact hpsX
    let Bsf : ℝ := Real.exp ((∑ p ∈ primeSet N, ‖hTw p - 1‖ / (p : ℝ)) + 4)
    have hBsel : SCM hTw N ≤ Bsf :=
      SCM_le_exp_primeSum hTwcm hTwnorm N (by omega)
    have hBge1 : 1 ≤ Bsf := by
      unfold Bsf
      have hsum_nonneg :
          0 ≤ ∑ p ∈ primeSet N, ‖hTw p - 1‖ / (p : ℝ) := by
        apply Finset.sum_nonneg
        intro p hp
        have hpp : p ∈ Finset.Icc 2 N :=
          (Finset.mem_filter.mp (by simpa [primeSet] using hp)).1
        have hp2 : 2 ≤ p := (Finset.mem_Icc.mp hpp).1
        have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
        exact div_nonneg (norm_nonneg _) hpR.le
      have h := Real.add_one_le_exp ((∑ p ∈ primeSet N, ‖hTw p - 1‖ / (p : ℝ)) + 4)
      linarith
    have hBsf_le : Bsf ≤ Real.exp (C_ps + 4) * y ^ (7 / 8 : ℝ) := by
      have hydef : Real.log y = Real.log (Real.log X) := rfl
      have h1 : Real.exp ((∑ p ∈ primeSet N, ‖hTw p - 1‖ / (p : ℝ)) + 4)
          ≤ Real.exp ((7 / 8 : ℝ) * Real.log (Real.log X) + C_ps + 4) :=
        Real.exp_le_exp.mpr (by linarith [hprimeSum])
      have h2 : Real.exp ((7 / 8 : ℝ) * Real.log (Real.log X) + C_ps + 4)
          = Real.exp (C_ps + 4) * Real.exp ((7 / 8 : ℝ) * Real.log y) := by
        rw [show (7 / 8 : ℝ) * Real.log (Real.log X) + C_ps + 4
            = (C_ps + 4) + (7 / 8 : ℝ) * Real.log y by
              rw [← hydef]; ring,
          Real.exp_add]
      have h3 : Real.exp ((7 / 8 : ℝ) * Real.log y) = y ^ (7 / 8 : ℝ) := by
        rw [Real.rpow_def_of_pos hypos]
        congr 1; ring
      unfold Bsf
      calc Real.exp ((∑ p ∈ primeSet N, ‖hTw p - 1‖ / (p : ℝ)) + 4)
          ≤ Real.exp ((7 / 8 : ℝ) * Real.log (Real.log X) + C_ps + 4) := h1
        _ = Real.exp (C_ps + 4) * Real.exp ((7 / 8 : ℝ) * Real.log y) := h2
        _ = Real.exp (C_ps + 4) * y ^ (7 / 8 : ℝ) := by rw [h3]
    -- apply GS renormalization bound
    have hgs_apply := hgs (twist P Q I f t₁) hTwcm hTwnorm N α Bsf
      hNge ha_sqrtN ha_logN hlog1a hBge1 hBsel
    rw [Tsum_twist_eq_floor P Q I f t₁ t X, Tsum_twist_zero_floor P Q I f t₁ X] at hgs_apply
    have hgs_apply' : ‖subsetSummatory P Q I f t X -
          (N : ℂ) ^ rExp α / (1 + rExp α) * subsetSummatory P Q I f t₁ X‖
        ≤ C_gs * (N : ℝ) / Real.log (N : ℝ) * Bsf * L := by
      simpa [α, a, L] using hgs_apply
    -- main factor comparison
    have hz_eq : Complex.I * ((t₁ : ℂ) - (t : ℂ)) = rExp α := by
      unfold rExp α
      rw [show (t₁ : ℂ) - (t : ℂ) = ((t₁ - t : ℝ) : ℂ) by push_cast; ring]
      ring
    have hmain_diff :
        ‖(N : ℂ) ^ rExp α / (1 + rExp α) * subsetSummatory P Q I f t₁ X -
          (X : ℂ) ^ (Complex.I * ((t₁ : ℂ) - (t : ℂ))) /
            (1 + Complex.I * ((t₁ : ℂ) - (t : ℂ))) *
            subsetSummatory P Q I f t₁ X‖ ≤ a := by
      rw [hz_eq]
      have hEq : (N : ℂ) ^ rExp α / (1 + rExp α) * subsetSummatory P Q I f t₁ X -
            (X : ℂ) ^ rExp α / (1 + rExp α) * subsetSummatory P Q I f t₁ X
          = ((N : ℂ) ^ rExp α / (1 + rExp α) - (X : ℂ) ^ rExp α / (1 + rExp α)) *
            subsetSummatory P Q I f t₁ X := by ring
      have hS0norm : ‖subsetSummatory P Q I f t₁ X‖ ≤ (N : ℝ) := by
        simpa [N] using norm_subsetSummatory_le_floor P Q I f t₁ X hf1
      have hden_z : 1 ≤ ‖(1 + rExp α : ℂ)‖ := by
        have hre : (1 + rExp α).re = 1 := by simp [rExp]
        have h := Complex.abs_re_le_abs (1 + rExp α)
        rw [Complex.norm_eq_abs]
        calc (1 : ℝ) = |(1 + rExp α).re| := by rw [hre]; simp
          _ ≤ Complex.abs (1 + rExp α) := h
      have hAB : ‖(N : ℂ) ^ rExp α / (1 + rExp α) - (X : ℂ) ^ rExp α / (1 + rExp α)‖
          ≤ a / (N : ℝ) := by
        rw [← sub_div, norm_div]
        have hp := norm_cpow_floor_sub (X := X) (le_of_lt hXgt1) α
        have hnum : ‖(N : ℂ) ^ rExp α - (X : ℂ) ^ rExp α‖ ≤ a / (N : ℝ) := by
          simpa [N, a] using hp
        calc ‖(N : ℂ) ^ rExp α - (X : ℂ) ^ rExp α‖ / ‖(1 + rExp α : ℂ)‖
            ≤ ‖(N : ℂ) ^ rExp α - (X : ℂ) ^ rExp α‖ :=
              div_le_self (norm_nonneg _) hden_z
          _ ≤ a / (N : ℝ) := hnum
      rw [hEq, norm_mul]
      have hann : 0 ≤ a := abs_nonneg α
      calc ‖(N : ℂ) ^ rExp α / (1 + rExp α) - (X : ℂ) ^ rExp α / (1 + rExp α)‖ *
            ‖subsetSummatory P Q I f t₁ X‖
          ≤ (a / (N : ℝ)) * (N : ℝ) :=
            mul_le_mul hAB hS0norm (norm_nonneg _) (div_nonneg hann (le_of_lt hNposR))
        _ = a := by field_simp [ne_of_gt hNposR]
    -- absorption bounds
    have hGS_bound :
        C_gs * (N : ℝ) / Real.log (N : ℝ) * Bsf * L
          ≤ (C / 2) * X / y ^ (1 / 10 : ℝ) := by
      let X1 : ℝ := (N : ℝ) / Real.log (N : ℝ)
      let E : ℝ := Real.exp (C_ps + 4)
      let y78 : ℝ := y ^ (7 / 8 : ℝ)
      have hE_nonneg : 0 ≤ E := le_of_lt (Real.exp_pos _)
      have hy_nonneg : 0 ≤ y := le_of_lt hypos
      have hy78_nonneg : 0 ≤ y78 := Real.rpow_nonneg hy_nonneg _
      have hX1_nonneg : 0 ≤ X1 := by
        unfold X1
        positivity
      have hprod1 : X1 * Bsf ≤ (2 * X / y) * (E * y78) := by
        exact mul_le_mul hNdivLog_le hBsf_le (by positivity) (by positivity)
      have hprod2 : C_gs * (X1 * Bsf) * L ≤ C_gs * ((2 * X / y) * (E * y78)) * L := by
        have h1 := mul_le_mul_of_nonneg_left hprod1 (le_of_lt hCgspos)
        exact mul_le_mul_of_nonneg_right h1 (by linarith [hLge1])
      have hstep1 : C_gs * ((2 * X / y) * (E * y78)) * L
          = (2 * C_gs * E) * X * ((y78 * L) / y) := by
        field_simp [ne_of_gt hypos]
        ring
      have hdiv_le : (y78 * L) / y ≤ (y78 * y ^ (1 / 40 : ℝ)) / y := by
        apply div_le_div_of_nonneg_right _ (le_of_lt hypos)
        exact mul_le_mul_of_nonneg_left hL_le_y hy78_nonneg
      have hpowfold : y78 * y ^ (1 / 40 : ℝ) = y ^ (9 / 10 : ℝ) := by
        unfold y78
        rw [← Real.rpow_add hypos]
        congr 1
        norm_num
      have hpowdiv : y ^ (9 / 10 : ℝ) / y = (y ^ (1 / 10 : ℝ))⁻¹ := by
        calc y ^ (9 / 10 : ℝ) / y = y ^ (9 / 10 : ℝ) / y ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = y ^ ((9 / 10 : ℝ) - 1) := (Real.rpow_sub hypos _ _).symm
          _ = y ^ (-(1 / 10) : ℝ) := by congr 1; norm_num
          _ = (y ^ (1 / 10 : ℝ))⁻¹ := Real.rpow_neg hy_nonneg _
      have hcoef : 2 * C_gs * E ≤ C / 2 := by
        have h := hC_abs0
        linarith
      have hinv_nonneg : 0 ≤ (y ^ (1 / 10 : ℝ))⁻¹ := by
        exact inv_nonneg.mpr (le_of_lt (Real.rpow_pos_of_pos hypos _))
      have hfin :
          (2 * C_gs * E) * X * ((y78 * y ^ (1 / 40 : ℝ)) / y)
            ≤ (C / 2) * X * (y ^ (1 / 10 : ℝ))⁻¹ := by
        rw [hpowfold, hpowdiv]
        have h1 : (2 * C_gs * E) * X ≤ (C / 2) * X := by
          apply mul_le_mul_of_nonneg_right hcoef (le_of_lt hXpos)
        exact mul_le_mul h1 le_rfl hinv_nonneg (by positivity)
      calc C_gs * (N : ℝ) / Real.log (N : ℝ) * Bsf * L
          = C_gs * (X1 * Bsf) * L := by unfold X1; ring
        _ ≤ C_gs * ((2 * X / y) * (E * y78)) * L := hprod2
        _ = (2 * C_gs * E) * X * ((y78 * L) / y) := hstep1
        _ ≤ (2 * C_gs * E) * X * ((y78 * y ^ (1 / 40 : ℝ)) / y) := by
            apply mul_le_mul_of_nonneg_left hdiv_le
            positivity
        _ ≤ (C / 2) * X * (y ^ (1 / 10 : ℝ))⁻¹ := hfin
        _ = (C / 2) * X / y ^ (1 / 10 : ℝ) := by ring_nf
    have ha_target : a ≤ (C / 2) * X / y ^ (1 / 10 : ℝ) := by
      have hlogy_le_y : H ≤ y := by
        have h := Real.log_le_sub_one_of_pos hypos
        unfold H
        linarith
      have hy_rpow_le_X : y ^ (13 / 80 : ℝ) ≤ X := by
        rw [Real.rpow_def_of_pos hypos]
        have hlogy_nonneg : 0 ≤ Real.log y := le_of_lt (Real.log_pos (by linarith))
        have hmul : Real.log y * (13 / 80 : ℝ) ≤ Real.log y * 1 :=
          mul_le_mul_of_nonneg_left (by norm_num) hlogy_nonneg
        simp at hmul
        have hle : Real.log y * (13 / 80 : ℝ) ≤ y := by linarith
        calc Real.exp (Real.log y * (13 / 80 : ℝ)) ≤ Real.exp y := Real.exp_le_exp.mpr hle
          _ = X := by rw [show y = Real.log X from rfl, Real.exp_log hXpos]
      have hpow10pos : 0 < y ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos hypos _
      have hprod : a * y ^ (1 / 10 : ℝ) ≤ y ^ (13 / 80 : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_right ha_le_rpow16 (le_of_lt hpow10pos)
        have h2 : y ^ (1 / 16 : ℝ) * y ^ (1 / 10 : ℝ) = y ^ (13 / 80 : ℝ) := by
          rw [← Real.rpow_add hypos]
          congr 1; norm_num
        rwa [h2] at h1
      have ha_le_div : a ≤ X / y ^ (1 / 10 : ℝ) := by
        rw [le_div_iff₀ hpow10pos]
        exact le_trans hprod hy_rpow_le_X
      have hhalfC : (1 : ℝ) ≤ C / 2 := by linarith
      calc a ≤ X / y ^ (1 / 10 : ℝ) := ha_le_div
        _ ≤ (C / 2) * (X / y ^ (1 / 10 : ℝ)) := by
            have hXn : 0 ≤ X / y ^ (1 / 10 : ℝ) := by positivity
            exact le_mul_of_one_le_left hXn hhalfC
        _ = (C / 2) * X / y ^ (1 / 10 : ℝ) := by ring
    -- assemble
    let S0 : ℂ := subsetSummatory P Q I f t₁ X
    let St : ℂ := subsetSummatory P Q I f t X
    let GSMain : ℂ := (N : ℂ) ^ rExp α / (1 + rExp α) * S0
    let Target : ℂ := (X : ℂ) ^ (Complex.I * (t₁ - t)) / (1 + Complex.I * (t₁ - t)) * S0
    have htri :
        ‖St - Target‖ ≤ ‖St - GSMain‖ + ‖GSMain - Target‖ := by
      have hEq : St - Target = (St - GSMain) + (GSMain - Target) := by ring
      rw [hEq]
      exact norm_add_le _ _
    have hb1 : ‖St - GSMain‖ ≤ C_gs * (N : ℝ) / Real.log (N : ℝ) * Bsf * L := by
      simpa [St, GSMain, S0] using hgs_apply'
    have hb2 : ‖GSMain - Target‖ ≤ a := by
      simpa [GSMain, Target, S0] using hmain_diff
    have hfinal_large :
        ‖St - Target‖ ≤ C * X / y ^ (1 / 10 : ℝ) := by
      calc ‖St - Target‖
          ≤ ‖St - GSMain‖ + ‖GSMain - Target‖ := htri
        _ ≤ C_gs * (N : ℝ) / Real.log (N : ℝ) * Bsf * L + a := add_le_add hb1 hb2
        _ ≤ (C / 2) * X / y ^ (1 / 10 : ℝ) + (C / 2) * X / y ^ (1 / 10 : ℝ) :=
            add_le_add hGS_bound ha_target
        _ = C * X / y ^ (1 / 10 : ℝ) := by ring
    simpa [St, Target, S0, y] using hfinal_large

open HalaszBoundAux

set_option maxHeartbeats 4000000 in
/-- `halaszSummatoryBound` with `√X ≤ X₀` relaxed to `X ≤ 2X₀²`. -/
theorem halasz_scaled : HalaszScaledStatement := by
  obtain ⟨CG, hCG0, hCG⟩ := ghsProp21
  obtain ⟨CV, hCV0, hCV⟩ := primeMeanValue
  obtain ⟨CE, hCE0, hCE⟩ := ghsEq26
  obtain ⟨Cm, hCm0, hMer⟩ := mertens_log
  set C2 : ℝ := Real.exp (3 * K32 + 3 * Real.exp 3 * (1 + Cm)) with hC2
  set C4 : ℝ := 2 * Real.exp (2 * K32 + 2 + 2 * Cm) with hC4
  set K : ℝ := (C2 * 2 * Real.sqrt 2 * Real.exp 1) * (Real.exp 1 * CV * CE) * 2 with hK
  have hC20 : 0 < C2 := Real.exp_pos _
  have hC40 : 0 < C4 := by rw [hC4]; positivity
  have hK0 : 0 < K := by rw [hK]; positivity
  set CM : ℝ := K * (Real.sqrt C4 + 1) + 4 * CG with hCM
  have hCM0 : 0 < CM := by rw [hCM]; positivity
  refine ⟨100 + CM, by linarith, ?_⟩
  intro η X₀ X M t₁ P Q J f hV hX₀nn hsX hX₀X hf hfb ht₁ hM0 hM
  have hJ := hV.J_one_le
  have hQJ10 : 10 < Q J := lt_trans (P_gt_ten hV hJ) (hV.P_lt_Q J hJ)
  have hX₀0 : 0 < X₀ := by
    rcases hX₀nn.lt_or_eq with h | h
    · exact h
    · exfalso
      have h1 := hV.Q_J_le
      rw [← h] at h1
      simp at h1
      linarith
  have hX0 : 0 < X := lt_of_lt_of_le hX₀0 hX₀X
  have hsqX₀ : 2 < Real.sqrt (Real.log X₀) := by
    have h1 : Real.exp 2 < Real.exp (Real.sqrt (Real.log X₀)) := by
      refine lt_of_lt_of_le ?_ (le_trans hQJ10.le hV.Q_J_le)
      have h3 := Real.exp_one_lt_d9
      have h4 : Real.exp 2 = Real.exp 1 ^ 2 := by
        rw [sq, ← Real.exp_add]; norm_num
      have h5 : Real.exp 1 ^ 2 ≤ 3 ^ 2 :=
        pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) 2
      linarith
    exact Real.exp_lt_exp.1 h1
  have hlogX₀ : 4 < Real.log X₀ := by
    have h1 := (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 2)).1 hsqX₀
    linarith
  set L : ℝ := Real.log X with hL
  have hlogle : Real.log X₀ ≤ L := Real.log_le_log hX₀0 hX₀X
  have hL4 : 4 < L := lt_of_lt_of_le hlogX₀ hlogle
  have hL0 : 0 < L := by linarith
  have hexpL : Real.exp L = X := Real.exp_log hX0
  have hrpow0 : 0 ≤ L ^ (-(1 / 16 : ℝ)) := Real.rpow_nonneg hL0.le _
  rcases le_or_lt L 100 with hsmall | hbig
  · -- bounded range: the trivial bound suffices
    have htriv : ‖∑ I ∈ (Finset.Icc 1 J).powerset,
        (-1 : ℂ) ^ I.card * subsetSummatory P Q I f t₁ X‖ ≤ X := by
      rw [← sum_typical_summatory_eq P Q J f t₁ X]
      refine le_trans (norm_sum_le _ _) ?_
      refine le_trans (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun n hn => ?_) ?_
      · rw [Finset.mem_filter, Finset.mem_Icc] at hn
        have hn1 : 1 ≤ n := hn.1.1
        rw [norm_mul, norm_prime_cpow_neg_I n hn1, mul_one]
        exact hfb n hn1
      · rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        refine le_trans ?_ (Nat.floor_le hX0.le)
        exact_mod_cast le_trans (Finset.card_filter_le _ _) (by simp)
    have h1 : (100 : ℝ)⁻¹ ≤ L ^ (-(1 / 16 : ℝ)) := by
      have h2 : (100 : ℝ) ^ (-(1 / 16 : ℝ)) ≤ L ^ (-(1 / 16 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hL0 hsmall (by norm_num)
      refine le_trans ?_ h2
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h3 : (1 : ℝ) ≤ (100 + CM) * (Real.exp (-(M / 2)) + L ^ (-(1 / 16 : ℝ))) := by
      have h4 : (100 : ℝ) * (100 : ℝ)⁻¹ ≤
          (100 + CM) * (Real.exp (-(M / 2)) + L ^ (-(1 / 16 : ℝ))) := by
        refine mul_le_mul (by linarith) ?_ (by norm_num) (by linarith)
        linarith [(Real.exp_pos (-(M / 2))).le]
      norm_num at h4 ⊢
      exact h4
    refine le_trans ?_ h3
    rw [one_div, inv_mul_le_iff₀ hX0, mul_one]
    exact htriv
  · -- the main range
    set y : ℝ := Q J with hy
    set T : ℝ := L ^ 2 with hT
    set h : ℕ → ℂ := fun n => f n * (n : ℂ) ^ (-(t₁ : ℂ) * Complex.I) with hh
    have hhcm : IsCompletelyMultiplicative h := by
      refine ⟨by simp [hh, hf.1], fun m n hm hn => ?_⟩
      simp only [hh]
      rw [hf.2 m n hm hn, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
      ring
    have hhb : ∀ n : ℕ, 1 ≤ n → ‖h n‖ ≤ 1 := by
      intro n hn
      simp only [hh]
      rw [norm_mul, norm_prime_cpow_neg_I n hn, mul_one]
      exact hfb n hn
    set F : Finset ℕ → ℕ → ℂ := fun I n => gSubset P Q I n * h n with hF
    have hFcm : ∀ I, IsCompletelyMultiplicative (F I) := by
      intro I
      have hg := gSubset_isCompletelyMultiplicative P Q I
      refine ⟨by simp only [hF]; rw [hg.1, hhcm.1, one_mul], fun m n hm hn => ?_⟩
      simp only [hF]
      rw [hg.2 m n hm hn, hhcm.2 m n hm hn]
      ring
    have hFb : ∀ I, ∀ n : ℕ, 1 ≤ n → ‖F I n‖ ≤ 1 := by
      intro I n hn
      simp only [hF]
      rw [norm_mul]
      exact mul_le_one₀ (gSubset_norm_le_one P Q I n) (norm_nonneg _) (hhb n hn)
    -- sizes
    have hlogX₀half : (L - 1) / 2 ≤ Real.log X₀ := by
      have h1 : Real.log X ≤ Real.log (2 * X₀ ^ 2) := Real.log_le_log hX0 hsX
      rw [Real.log_mul two_ne_zero (pow_ne_zero _ hX₀0.ne'), Real.log_pow] at h1
      have h2 := Real.log_two_lt_d9
      push_cast at h1
      rw [← hL] at h1
      linarith
    have hPJ : ((L - 1) / 2) ^ 48 < P J := P_J_large hV (by linarith) hlogX₀half
    have hyP : P J < y := hV.P_lt_Q J hJ
    have hy4 : 4 * T ^ 2 ≤ y := by
      have h1 : 4 * T ^ 2 ≤ ((L - 1) / 2) ^ 48 := by
        set m : ℝ := (L - 1) / 2 with hm
        have hm49 : 49 ≤ m := by rw [hm]; linarith
        have hLm : L ≤ 4 * m := by rw [hm]; linarith
        have h2 : (49 : ℝ) ^ 44 ≤ m ^ 44 := pow_le_pow_left₀ (by norm_num) hm49 44
        have h3 : (1024 : ℝ) ≤ (49 : ℝ) ^ 44 := by norm_num
        have h4 : L ^ 4 ≤ (4 * m) ^ 4 := pow_le_pow_left₀ hL0.le hLm 4
        have e : m ^ 48 = m ^ 4 * m ^ 44 := by rw [← pow_add]
        have h5 : m ^ 4 * 1024 ≤ m ^ 4 * m ^ 44 :=
          mul_le_mul_of_nonneg_left (h3.trans h2) (by positivity)
        have e2 : 4 * T ^ 2 = 4 * L ^ 4 := by rw [hT]; ring
        have e3 : (4 * m) ^ 4 = 256 * m ^ 4 := by ring
        rw [e, e2]
        linarith only [h4, h5, e3]
      linarith
    have hT2 : 2 ≤ T := by
      rw [hT]
      exact le_trans (by norm_num : (2 : ℝ) ≤ 100 ^ 2) (pow_le_pow_left₀ (by norm_num) hbig.le 2)
    have hyT : (10 : ℝ) ^ 4 ≤ y := by
      have h1 : (100 : ℝ) ^ 2 ≤ T := by rw [hT]; exact pow_le_pow_left₀ (by norm_num) hbig.le 2
      have h2 : ((100 : ℝ) ^ 2) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
      have h3 : (10 : ℝ) ^ 4 ≤ ((100 : ℝ) ^ 2) ^ 2 := by norm_num
      linarith only [h2, h3, hy4, sq_nonneg T]
    have hy10 : 10 ≤ y := le_trans (by norm_num) hyT
    have hy2 : 2 ≤ y := by linarith
    have hy0 : 0 < y := by linarith
    have hlogy8 : 8 ≤ Real.log y := by
      rw [Real.le_log_iff_exp_le hy0]
      have h1 := Real.exp_one_lt_d9
      have h2 : Real.exp 8 = Real.exp 1 ^ 8 := by
        rw [← Real.exp_nat_mul]; norm_num
      have h3 : Real.exp 1 ^ 8 ≤ (2.72 : ℝ) ^ 8 :=
        pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) 8
      have h4 : (2.72 : ℝ) ^ 8 ≤ 10 ^ 4 := by norm_num
      linarith
    have hlogy0 : 0 < Real.log y := by linarith
    have hlogyL : Real.log y ≤ Real.sqrt L := by
      have h1 : Real.log y ≤ Real.sqrt (Real.log X₀) := by
        have h2 := Real.log_le_log hy0 hV.Q_J_le
        rwa [Real.log_exp] at h2
      exact le_trans h1 (Real.sqrt_le_sqrt hlogle)
    have hsqrtL : 10 ≤ Real.sqrt L := by
      have h1 : Real.sqrt 100 ≤ Real.sqrt L := Real.sqrt_le_sqrt hbig.le
      rwa [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h1
    have hsqrtsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL0.le
    have hy2X : y ^ 2 ≤ X := by
      have h1 : Real.log (y ^ 2) ≤ Real.log X := by
        rw [Real.log_pow, ← hL]
        push_cast
        have h2 : 10 * Real.sqrt L ≤ Real.sqrt L * Real.sqrt L :=
          mul_le_mul_of_nonneg_right hsqrtL (Real.sqrt_nonneg L)
        linarith only [h2, hsqrtsq, hlogyL, Real.sqrt_nonneg L]
      exact (Real.log_le_log_iff (by positivity) hX0).1 h1
    set ηy : ℝ := 1 / Real.log y with hηy
    have hηy0 : 0 < ηy := by rw [hηy]; positivity
    have hηy8 : ηy ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hlogy8
    have h1L : 1 / L ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hbig.le
    have h1L0 : 0 < 1 / L := by positivity
    have hcube : L ^ 3 / 6 ≤ X := by
      have h1 := Real.pow_div_factorial_le_exp (x := L) hL0.le 3
      rw [hexpL] at h1
      norm_num [Nat.factorial] at h1 ⊢
      exact h1
    have hTX : T ≤ X ^ (9 / 10 : ℝ) := by
      rw [Real.rpow_def_of_pos hX0, ← hL]
      have h1 := Real.pow_div_factorial_le_exp (x := L * (9 / 10)) (by positivity) 3
      refine le_trans ?_ h1
      norm_num [Nat.factorial]
      rw [hT]
      have h2 : L ^ 2 * 100 ≤ L ^ 2 * L := mul_le_mul_of_nonneg_left hbig.le (sq_nonneg _)
      linarith only [h2, sq_nonneg L]
    have hsum_le : ∀ v : ℝ, |v| ≤ T → |t₁ + v| ≤ X := by
      intro v hv
      have h1 : L ^ (1 / 16 : ℝ) ≤ L := by
        conv_rhs => rw [← Real.rpow_one L]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have h2 : L + T ≤ X / 2 := by
        have h3 : L ^ 2 * 100 ≤ L ^ 2 * L := mul_le_mul_of_nonneg_left hbig.le (sq_nonneg _)
        have h4 : L * 100 ≤ L * L := mul_le_mul_of_nonneg_left hbig.le hL0.le
        rw [hT]
        linarith only [hcube, h3, h4, sq_nonneg L]
      calc |t₁ + v| ≤ |t₁| + |v| := abs_add _ _
        _ ≤ X := by linarith
    -- maximum modulus
    set B : ℝ := Real.sqrt C4 * Real.sqrt L * Real.exp (-(M / 2)) + 1 with hB
    have hB1 : 1 ≤ B := by
      rw [hB]
      have : 0 ≤ Real.sqrt C4 * Real.sqrt L * Real.exp (-(M / 2)) := by positivity
      linarith
    have hFzero : ∀ σ t : ℝ, 1 + 1 / L ≤ σ → σ ≤ 2 → |t| ≤ T →
        Real.sqrt ‖ghsL 1 h ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          B * ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ := by
      intro σ t hσ1 hσ2 ht
      set B₀ : ℝ := C4 * L * Real.exp (-M) with hB₀
      have hB₀0 : 0 ≤ B₀ := by rw [hB₀]; positivity
      have hline : ∀ v : ℝ, |v| ≤ L ^ 2 →
          ‖ghsL 1 h (((1 + 1 / L : ℝ) : ℂ) + (v : ℂ) * Complex.I)‖ ≤ B₀ := by
        intro v hv
        have h1 := line_bound hMer hCm0 hf hfb hhcm hhb (t₁ := t₁) (X := X) (L := L) (M := M)
          (fun n => rfl) (by linarith) (by
            have := Real.add_one_le_exp L
            linarith) hL.symm (v := v) (hM v hv hbig)
        exact h1
      have h1 := max_mod_bound hhcm hhb (by linarith : 4 ≤ L) hB₀0 hline hσ1 hσ2 ht
      set z : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I with hz
      have h2 : Real.sqrt (B₀ + 1) ≤ B := by
        have e : Real.sqrt B₀ = Real.sqrt C4 * Real.sqrt L * Real.exp (-(M / 2)) := by
          rw [hB₀, Real.sqrt_mul (by positivity), Real.sqrt_mul hC40.le]
          congr 1
          rw [show -M = -(M / 2) + -(M / 2) by ring, Real.exp_add,
            Real.sqrt_mul_self (Real.exp_pos _).le]
        rw [hB, ← e, Real.sqrt_le_left (by positivity)]
        have h3 := Real.sq_sqrt hB₀0
        have h4 : (Real.sqrt B₀ + 1) ^ 2 = Real.sqrt B₀ ^ 2 + 2 * Real.sqrt B₀ + 1 := by ring
        linarith only [h3, h4, Real.sqrt_nonneg B₀]
      calc Real.sqrt ‖ghsL 1 h z‖ ≤ Real.sqrt ((B₀ + 1) * ‖z‖ ^ 2) := Real.sqrt_le_sqrt h1
        _ = Real.sqrt (B₀ + 1) * ‖z‖ := by
            rw [Real.sqrt_mul (by linarith), Real.sqrt_sq (norm_nonneg _)]
        _ ≤ B * ‖z‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    -- the integrand
    set c₀ : ℝ := 1 + 1 / L with hc₀
    set cl : ℝ → ℝ := fun a => max 0 (min a ηy) with hcl
    have hcl0 : ∀ a, 0 ≤ cl a := fun a => le_max_left _ _
    have hclη : ∀ a, cl a ≤ ηy := fun a => max_le hηy0.le (min_le_right _ _)
    have hclid : ∀ a, a ∈ Set.uIcc 0 ηy → cl a = a := by
      intro a ha
      rw [Set.uIcc_of_le hηy0.le] at ha
      simp only [hcl]
      rw [min_eq_left ha.2, max_eq_right ha.1]
    set Kf : Finset ℕ → ℝ × ℝ × ℝ → ℂ := fun I q =>
      ghsIntegrand y X (F I) (cl q.1) (cl q.2.1) ((c₀ : ℂ) + (q.2.2 : ℂ) * Complex.I) *
        Complex.I with hKf
    have hKcont : ∀ I, Continuous (Kf I) := by
      intro I
      have hclc : Continuous cl := by rw [hcl]; fun_prop
      have hα : Continuous (fun q : ℝ × ℝ × ℝ => ((cl q.1 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (hclc.comp continuous_fst)
      have hβ : Continuous (fun q : ℝ × ℝ × ℝ => ((cl q.2.1 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (hclc.comp (continuous_fst.comp continuous_snd))
      have hs : Continuous (fun q : ℝ × ℝ × ℝ => (c₀ : ℂ) + (q.2.2 : ℂ) * Complex.I) :=
        continuous_const.add ((Complex.continuous_ofReal.comp
          (continuous_snd.comp continuous_snd)).mul continuous_const)
      have hw1 : Continuous (fun q : ℝ × ℝ × ℝ =>
          (c₀ : ℂ) + (q.2.2 : ℂ) * Complex.I - (cl q.1 : ℂ) - (cl q.2.1 : ℂ)) :=
        (hs.sub hα).sub hβ
      have hw1re : ∀ q : ℝ × ℝ × ℝ, 3 / 4 ≤
          ((c₀ : ℂ) + (q.2.2 : ℂ) * Complex.I - (cl q.1 : ℂ) - (cl q.2.1 : ℂ)).re := by
        intro q
        have e : ((c₀ : ℂ) + (q.2.2 : ℂ) * Complex.I - (cl q.1 : ℂ) - (cl q.2.1 : ℂ)).re =
            c₀ - cl q.1 - cl q.2.1 := by simp
        rw [e, hc₀]
        linarith [hclη q.1, hclη q.2.1]
      have hw1ne : ∀ q : ℝ × ℝ × ℝ,
          (c₀ : ℂ) + (q.2.2 : ℂ) * Complex.I - (cl q.1 : ℂ) - (cl q.2.1 : ℂ) ≠ 0 := by
        intro q h0
        have h1 := hw1re q
        rw [h0] at h1
        norm_num at h1
      have hS : Continuous (fun q : ℝ × ℝ × ℝ => ghsS y (F I)
          ((c₀ : ℂ) + (q.2.2 : ℂ) * Complex.I - (cl q.1 : ℂ) - (cl q.2.1 : ℂ))) := by
        unfold ghsS
        refine continuous_finset_prod _ fun p hp => ?_
        have hpp : p.Prime := (Finset.mem_filter.1 hp).2
        have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hpp.ne_zero
        refine Continuous.inv₀ (continuous_const.sub (continuous_const.mul
          (Continuous.const_cpow hw1.neg (Or.inl hp0)))) fun q h0 => ?_
        have e1 : F I p * (p : ℂ) ^ (-((c₀ : ℂ) + (q.2.2 : ℂ) * Complex.I - (cl q.1 : ℂ) -
            (cl q.2.1 : ℂ))) = 1 := (sub_eq_zero.1 h0).symm
        have e2 := le_trans (norm_z_le (hFb I) hpp _)
          (rpow_prime_le_three_quarters hpp (hw1re q))
        rw [e1, norm_one] at e2
        linarith
      have hLc : Continuous (fun q : ℝ × ℝ × ℝ => ghsL y (F I)
          ((c₀ : ℂ) + (q.2.2 : ℂ) * Complex.I + (cl q.2.1 : ℂ))) := by
        rw [continuous_iff_continuousAt]
        intro q
        have hre : 1 < ((c₀ : ℂ) + (q.2.2 : ℂ) * Complex.I + (cl q.2.1 : ℂ)).re := by
          have e : ((c₀ : ℂ) + (q.2.2 : ℂ) * Complex.I + (cl q.2.1 : ℂ)).re =
              c₀ + cl q.2.1 := by simp
          rw [e, hc₀]
          linarith [hcl0 q.2.1]
        have hd := (ghsDefs.2.2.2.2.1 y (F I) (hFcm I) (hFb I) _ hre).2
        exact ContinuousAt.comp (g := ghsL y (F I)) hd.continuousAt (hs.add hβ).continuousAt
      have hM' : ∀ g : ℝ × ℝ × ℝ → ℂ, Continuous g →
          Continuous (fun q => ghsLambdaSum y X (F I) (g q)) := by
        intro g hg
        unfold ghsLambdaSum
        refine continuous_finset_sum _ fun m hm => ?_
        have hm1 : 1 ≤ m := (Finset.mem_Icc.1 (Finset.mem_filter.1 hm).1).1
        have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
        exact continuous_const.mul (Continuous.const_cpow hg.neg (Or.inl hm0))
      have hXc : (X : ℂ) ≠ 0 := by exact_mod_cast hX0.ne'
      simp only [hKf]
      unfold ghsIntegrand
      exact ((((hS.mul hLc).mul (hM' _ (hs.sub hβ))).mul (hM' _ (hs.add hβ))).mul
        (Continuous.const_cpow hw1 (Or.inl hXc))).div hw1 hw1ne |>.mul continuous_const
    have htriple : ∀ I, ghsTripleIntegral y X T (F I) =
        (1 / ((Real.pi : ℂ) * Complex.I)) *
          ∫ α in (0 : ℝ)..ηy, ∫ β in (0 : ℝ)..ηy, ∫ t in (-T)..T, Kf I (α, β, t) := by
      intro I
      unfold ghsTripleIntegral
      rw [← hηy, ← hL, ← hc₀]
      congr 1
      refine intervalIntegral.integral_congr fun α hα => ?_
      refine intervalIntegral.integral_congr fun β hβ => ?_
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [hKf]
      rw [hclid α hα, hclid β hβ]
    set G : ℝ × ℝ × ℝ → ℂ := fun q =>
      ∑ I ∈ (Finset.Icc 1 J).powerset, (-1 : ℂ) ^ I.card * Kf I q with hG
    have hGcont : Continuous G := by
      rw [hG]
      exact continuous_finset_sum _ fun I _ => continuous_const.mul (hKcont I)
    have hsumtriple : ∑ I ∈ (Finset.Icc 1 J).powerset,
          (-1 : ℂ) ^ I.card * ghsTripleIntegral y X T (F I) =
        (1 / ((Real.pi : ℂ) * Complex.I)) *
          ∫ α in (0 : ℝ)..ηy, ∫ β in (0 : ℝ)..ηy, ∫ t in (-T)..T, G (α, β, t) := by
      simp only [htriple]
      rw [show (∫ α in (0 : ℝ)..ηy, ∫ β in (0 : ℝ)..ηy, ∫ t in (-T)..T, G (α, β, t)) =
          ∑ I ∈ (Finset.Icc 1 J).powerset, (-1 : ℂ) ^ I.card *
            ∫ α in (0 : ℝ)..ηy, ∫ β in (0 : ℝ)..ηy, ∫ t in (-T)..T, Kf I (α, β, t) by
        rw [triple_sum _ _ Kf hKcont], Finset.mul_sum]
      exact Finset.sum_congr rfl fun I _ => by ring
    -- the two sums over `Λ_ℓ`
    set K₁ : ℝ := (C2 * 2 * Real.sqrt 2 * Real.exp 1) * B * (Real.exp 1 * CV * CE) with hK₁
    have hK₁0 : 0 ≤ K₁ := by
      rw [hK₁]
      have : 0 ≤ B := by linarith
      positivity
    have hinner : ∀ α ∈ Set.Icc 0 ηy, ∀ β ∈ Set.Icc 0 ηy,
        ‖∫ t in (-T)..T, G (α, β, t)‖ ≤
          K₁ * X * Real.exp (-(L * α)) * (β + 1 / L) ^ (-(3 / 2) : ℝ) := by
      intro α hα β hβ
      set u : ℝ := β + 1 / L with hu
      have hu0 : 0 < u := by rw [hu]; linarith only [hβ.1, h1L0]
      have hu1 : u ≤ 1 := by rw [hu]; linarith only [hβ.2, hηy8, h1L]
      set lam : ℝ := (X / y) ^ β with hlam
      have hXy1 : 1 ≤ X / y := by
        rw [le_div_iff₀ hy0, one_mul]
        have h1 : y * 1 ≤ y * y := mul_le_mul_of_nonneg_left (by linarith only [hyT]) hy0.le
        have h2 : y * y ≤ X := by rw [← sq]; exact hy2X
        linarith only [h1, h2]
      have hXy0 : 0 < X / y := by positivity
      have hlam0 : 0 < lam := Real.rpow_pos_of_pos hXy0 _
      set Mm : ℝ → ℂ := fun t => ghsLambdaSum y X h (((c₀ - β : ℝ) : ℂ) + (t : ℂ) * Complex.I)
        with hMm
      set Mp : ℝ → ℂ := fun t => ghsLambdaSum y X h (((c₀ + β : ℝ) : ℂ) + (t : ℂ) * Complex.I)
        with hMp
      have hMc : ∀ σ : ℝ, Continuous
          (fun t : ℝ => ghsLambdaSum y X h ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
        intro σ
        unfold ghsLambdaSum
        refine continuous_finset_sum _ fun m hm => ?_
        have hm1 : 1 ≤ m := (Finset.mem_Icc.1 (Finset.mem_filter.1 hm).1).1
        have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
        exact continuous_const.mul (Continuous.const_cpow (by fun_prop) (Or.inl hm0))
      have hMmc : Continuous Mm := hMc _
      have hMpc : Continuous Mp := hMc _
      have hLu : u * L = β * L + 1 := by rw [hu]; field_simp
      have hXinvL : X ^ (1 / L) = Real.exp 1 := by
        rw [Real.rpow_def_of_pos hX0, ← hL, mul_one_div, div_self hL0.ne']
      have hEq : ∀ lm : ℝ, 0 < |lm| → |lm| ≤ 1 →
          ∑ m ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun m : ℕ => y < (m : ℝ) ∧ (m : ℝ) < X / y),
            ArithmeticFunction.vonMangoldt m / (m : ℝ) ^ (1 - lm) ≤
          CE * (X / y) ^ (max lm 0) * (1 / |lm|) := by
        intro lm h1 h2
        refine le_trans (hCE y X lm hy10 hy2X h1 h2) ?_
        exact mul_le_mul_of_nonneg_left (min_le_left _ _)
          (mul_nonneg hCE0.le (Real.rpow_nonneg hXy0.le _))
      have hmono : ∀ e₁ e₂ : ℝ, e₂ ≤ e₁ →
          ∑ m ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun m : ℕ => y < (m : ℝ) ∧ (m : ℝ) < X / y),
            ArithmeticFunction.vonMangoldt m / (m : ℝ) ^ e₁ ≤
          ∑ m ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun m : ℕ => y < (m : ℝ) ∧ (m : ℝ) < X / y),
            ArithmeticFunction.vonMangoldt m / (m : ℝ) ^ e₂ := by
        intro e₁ e₂ he
        refine Finset.sum_le_sum fun m hm => ?_
        have hm1 : 1 ≤ m := (Finset.mem_Icc.1 (Finset.mem_filter.1 hm).1).1
        have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
        exact div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg
          (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_le_rpow_of_exponent_le hmR he)
      have hMmsq : (∫ t in (-T)..T, ‖Mm t‖ ^ 2) ≤
          CV * (CE * (lam ^ 2 * Real.exp 1) * (1 / u)) := by
        have h1 := lambdaSum_meanValue (x := X) (σ := c₀ - β) hCV hhcm hhb hT2 hy4
        refine le_trans h1 (mul_le_mul_of_nonneg_left ?_ hCV0.le)
        set lm : ℝ := 2 * β + 1 / L with hlm
        have hlm0 : 0 < lm := by rw [hlm]; linarith only [hβ.1, h1L0]
        have hlm1 : lm ≤ 1 := by rw [hlm]; linarith only [hβ.2, hηy8, h1L]
        refine le_trans (hmono _ (1 - lm) (by rw [hc₀, hlm]; linarith)) ?_
        have h2 := hEq lm (by rwa [abs_of_pos hlm0]) (by rwa [abs_of_pos hlm0])
        rw [abs_of_pos hlm0, max_eq_left hlm0.le] at h2
        refine le_trans h2 ?_
        refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ hCE0.le)
          (one_div_le_one_div_of_le hu0 (by rw [hu, hlm]; linarith only [hβ.1])) (by positivity)
          (by positivity)
        have e : (X / y) ^ lm = lam ^ 2 * (X / y) ^ (1 / L) := by
          rw [hlm, Real.rpow_add hXy0, hlam, ← Real.rpow_natCast ((X / y) ^ β) 2,
            ← Real.rpow_mul hXy0.le]
          congr 2
          push_cast
          ring
        rw [e]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        rw [← hXinvL]
        exact Real.rpow_le_rpow hXy0.le (div_le_self hX0.le (by linarith)) h1L0.le
      have hMpsq : (∫ t in (-T)..T, ‖Mp t‖ ^ 2) ≤ CV * (CE * (1 / u)) := by
        have h1 := lambdaSum_meanValue (x := X) (σ := c₀ + β) hCV hhcm hhb hT2 hy4
        refine le_trans h1 (mul_le_mul_of_nonneg_left ?_ hCV0.le)
        set lm : ℝ := -(2 * β + 2 / L) with hlm
        have h2L : 2 / L = 2 * (1 / L) := by ring
        have hlm0 : lm < 0 := by rw [hlm, h2L]; linarith [hβ.1]
        have habs : |lm| = 2 * β + 2 / L := by rw [abs_of_neg hlm0, hlm, neg_neg]
        refine le_trans (hmono _ (1 - lm) (by rw [hc₀, hlm, h2L]; linarith)) ?_
        have h2 := hEq lm (abs_pos.2 hlm0.ne) (by rw [habs, h2L]; linarith [hβ.2])
        rw [max_eq_right hlm0.le, Real.rpow_zero, mul_one, habs] at h2
        refine le_trans h2 (mul_le_mul_of_nonneg_left ?_ hCE0.le)
        exact one_div_le_one_div_of_le hu0 (by rw [h2L]; linarith [hβ.1])
      have hprodint : (∫ t in (-T)..T, ‖Mm t‖ * ‖Mp t‖) ≤
          Real.exp 1 * CV * CE * lam / u := by
        have hTT : -T ≤ T := by linarith
        have hle : (∫ t in (-T)..T, ‖Mm t‖ * ‖Mp t‖) ≤
            ∫ t in (-T)..T, (lam⁻¹ / 2 * ‖Mm t‖ ^ 2 + lam / 2 * ‖Mp t‖ ^ 2) := by
          refine intervalIntegral.integral_mono_on hTT
            ((hMmc.norm.mul hMpc.norm).intervalIntegrable _ _)
            (((continuous_const.mul (hMmc.norm.pow 2)).add
              (continuous_const.mul (hMpc.norm.pow 2))).intervalIntegrable _ _) fun t _ => ?_
          have h1 : 0 ≤ (‖Mm t‖ - lam * ‖Mp t‖) ^ 2 / (2 * lam) := by positivity
          have e : (‖Mm t‖ - lam * ‖Mp t‖) ^ 2 / (2 * lam) =
              lam⁻¹ / 2 * ‖Mm t‖ ^ 2 + lam / 2 * ‖Mp t‖ ^ 2 - ‖Mm t‖ * ‖Mp t‖ := by
            field_simp
            ring
          linarith
        have hIm : IntervalIntegrable (fun t => lam⁻¹ / 2 * ‖Mm t‖ ^ 2) volume (-T) T :=
          (continuous_const.mul (hMmc.norm.pow 2)).intervalIntegrable _ _
        have hIp : IntervalIntegrable (fun t => lam / 2 * ‖Mp t‖ ^ 2) volume (-T) T :=
          (continuous_const.mul (hMpc.norm.pow 2)).intervalIntegrable _ _
        rw [intervalIntegral.integral_add hIm hIp, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul] at hle
        have h1 := mul_le_mul_of_nonneg_left hMmsq
          (by positivity : 0 ≤ lam⁻¹ / 2)
        have h2 := mul_le_mul_of_nonneg_left hMpsq (by positivity : 0 ≤ lam / 2)
        have e : lam⁻¹ / 2 * (CV * (CE * (lam ^ 2 * Real.exp 1) * (1 / u))) +
            lam / 2 * (CV * (CE * (1 / u))) =
            (Real.exp 1 + 1) / 2 * (CV * CE * lam / u) := by
          field_simp
          ring
        have h3 : (Real.exp 1 + 1) / 2 * (CV * CE * lam / u) ≤
            Real.exp 1 * (CV * CE * lam / u) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)
          linarith
        have e2 : Real.exp 1 * (CV * CE * lam / u) = Real.exp 1 * CV * CE * lam / u := by ring
        linarith
      -- pointwise bound for the integrand
      set A0 : ℝ := (C2 * 2 * Real.sqrt 2 * Real.exp 1) * B * X ^ (1 - α - β) *
        u ^ (-(1 / 2) : ℝ) with hA0
      have hA00 : 0 ≤ A0 := by
        rw [hA0]
        have : 0 ≤ B := by linarith
        have := Real.rpow_nonneg hX0.le (1 - α - β)
        have := Real.rpow_nonneg hu0.le (-(1 / 2) : ℝ)
        positivity
      have hpt : ∀ t ∈ Set.Icc (-T) T, ‖G (α, β, t)‖ ≤ A0 * (‖Mm t‖ * ‖Mp t‖) := by
        intro t ht
        have hαu : α ∈ Set.uIcc 0 ηy := by rwa [Set.uIcc_of_le hηy0.le]
        have hβu : β ∈ Set.uIcc 0 ηy := by rwa [Set.uIcc_of_le hηy0.le]
        set w1 : ℂ := ((c₀ - α - β : ℝ) : ℂ) + (t : ℂ) * Complex.I with hw1
        set w2 : ℂ := ((c₀ + β : ℝ) : ℂ) + (t : ℂ) * Complex.I with hw2
        have e1 : (c₀ : ℂ) + (t : ℂ) * Complex.I - (α : ℂ) - (β : ℂ) = w1 := by
          rw [hw1]; push_cast; ring
        have e2 : (c₀ : ℂ) + (t : ℂ) * Complex.I + (β : ℂ) = w2 := by
          rw [hw2]; push_cast; ring
        have e3 : (c₀ : ℂ) + (t : ℂ) * Complex.I - (β : ℂ) =
            ((c₀ - β : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
          push_cast; ring
        have hFL : ∀ I ∈ (Finset.Icc 1 J).powerset, ghsL y (F I) w2 = ghsL y h w2 := by
          intro I hI
          unfold ghsL
          refine tsum_congr fun n => ?_
          congr 1
          unfold ghsLarge
          split_ifs with hr
          · simp only [hF]
            have : gSubset P Q I n = 1 := by
              rw [gSubset_eq_one_iff hr.1]
              intro j hj p hp hpn hc
              have h1 := hr.2 p hp hpn
              have hjJ := Finset.mem_Icc.1 (Finset.mem_powerset.1 hI hj)
              have h2 : Q j ≤ Q J := Q_mono hV hjJ.1 hjJ.2
              linarith [hc.2]
            rw [this, one_mul]
          · rfl
        have hFM : ∀ I ∈ (Finset.Icc 1 J).powerset, ∀ z : ℂ,
            ghsLambdaSum y X (F I) z = ghsLambdaSum y X h z := by
          intro I hI z
          unfold ghsLambdaSum
          refine Finset.sum_congr rfl fun m _ => ?_
          congr 1
          unfold lambdaEll
          refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun k _ => ?_
          have hpp := Nat.prime_of_mem_primeFactors hp
          split_ifs with hc
          · have : gSubset P Q I p = 1 := by
              rw [gSubset_apply_prime hpp]
              intro j hj hc'
              have hjJ := Finset.mem_Icc.1 (Finset.mem_powerset.1 hI hj)
              have h2 : Q j ≤ Q J := Q_mono hV hjJ.1 hjJ.2
              linarith [hc.2, hc'.2]
            simp only [hF]
            rw [this, one_mul]
          · rfl
        have hGeq : G (α, β, t) =
            (∑ I ∈ (Finset.Icc 1 J).powerset, (-1 : ℂ) ^ I.card * ghsS y (F I) w1) *
              ghsL y h w2 * Mm t * Mp t * ((X : ℂ) ^ w1 / w1) * Complex.I := by
          simp only [hG]
          rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun I hI => ?_
          simp only [hKf]
          rw [hclid α hαu, hclid β hβu]
          unfold ghsIntegrand
          rw [e1, e2, e3, hFL I hI, hFM I hI, hFM I hI]
          have e4 : ghsLambdaSum y X h w2 = Mp t := rfl
          have e5 : ghsLambdaSum y X h (((c₀ - β : ℝ) : ℂ) + (t : ℂ) * Complex.I) = Mm t := rfl
          rw [e4, e5]
          ring
        have hw1re : w1.re = c₀ - α - β := by simp [hw1]
        have hw1im : w1.im = t := by simp [hw1]
        have hw2re : w2.re = c₀ + β := by simp [hw2]
        have hw2im : w2.im = t := by simp [hw2]
        have hw1re34 : 3 / 4 ≤ c₀ - α - β := by
          rw [hc₀]; linarith [hα.2, hβ.2]
        have hw1n : 0 < ‖w1‖ := by
          have h1 : w1.re ≤ ‖w1‖ := by rw [Complex.norm_eq_abs]; exact Complex.re_le_abs w1
          refine lt_of_lt_of_le ?_ h1
          rw [hw1re]
          exact lt_of_lt_of_le (by norm_num) hw1re34
        have hXw : ‖(X : ℂ) ^ w1‖ = Real.exp 1 * X ^ (1 - α - β) := by
          rw [Complex.norm_eq_abs, Complex.abs_cpow_eq_rpow_re_of_pos hX0, hw1re,
            ← hXinvL, ← Real.rpow_add hX0]
          congr 1
          rw [hc₀]; ring
        have hw12 : ‖w2‖ ≤ 2 * ‖w1‖ := by
          have h1 : ‖w2‖ ^ 2 ≤ (2 * ‖w1‖) ^ 2 := by
            rw [mul_pow, Complex.norm_eq_abs, Complex.norm_eq_abs, Complex.sq_abs,
              Complex.sq_abs, Complex.normSq_apply, Complex.normSq_apply, hw1re, hw1im,
              hw2re, hw2im]
            have h2 : c₀ + β ≤ 2 * (c₀ - α - β) := by
              rw [hc₀]; linarith [hα.2, hβ.2]
            have h3 : 0 ≤ c₀ + β := by rw [hc₀]; linarith [hβ.1]
            have h4 := mul_self_le_mul_self h3 h2
            linarith only [h4, mul_self_nonneg t]
          exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h1
        have hSR := smooth_rough_bound hCm0 hMer hhcm hhb hV (y := y) (c := c₀) (α := α)
          (β := β) (t := t) hy2 hlogy8 (by rw [hc₀]; linarith) hα.1 hβ.1 hα.2 hβ.2
        rw [← hw1, ← hw2, ← hC2] at hSR
        have hFz := hFzero (c₀ + β) t (by linarith [hβ.1]) (by rw [hc₀]; linarith [hβ.2])
          (abs_le.2 ht)
        rw [← hw2] at hFz
        have hzeta : Real.exp ((∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-(c₀ + β))) / 2) ≤
            Real.sqrt 2 * u ^ (-(1 / 2) : ℝ) := by
          have h1 := exp_tsum_prime_rpow_le (σ := c₀ + β) (by rw [hc₀]; linarith [hβ.1])
          have e : c₀ + β - 1 = u := by rw [hc₀, hu]; ring
          rw [e] at h1
          have h2 : 1 + 1 / u ≤ 2 / u := by
            have e2 : 2 / u = 1 / u + 1 / u := by ring
            have : 1 ≤ 1 / u := by rwa [le_div_iff₀ hu0, one_mul]
            linarith
          have h3 := Real.sqrt_le_sqrt (le_trans h1 h2)
          rw [← Real.exp_half] at h3
          have e3 : Real.sqrt (2 / u) = Real.sqrt 2 * u ^ (-(1 / 2) : ℝ) := by
            rw [Real.sqrt_div (by norm_num), Real.rpow_neg hu0.le, ← Real.sqrt_eq_rpow,
              div_eq_mul_inv]
          rwa [e3] at h3
        have hSL : ‖∑ I ∈ (Finset.Icc 1 J).powerset, (-1 : ℂ) ^ I.card * ghsS y (F I) w1‖ *
            ‖ghsL y h w2‖ ≤
            C2 * (B * (2 * ‖w1‖)) * (Real.sqrt 2 * u ^ (-(1 / 2) : ℝ)) := by
          refine le_trans hSR ?_
          refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ hC20.le) hzeta (Real.exp_pos _).le
            (by
              have : 0 ≤ B := by linarith
              positivity)
          exact le_trans hFz (mul_le_mul_of_nonneg_left hw12 (by linarith))
        rw [hGeq]
        simp only [norm_mul, norm_div, Complex.norm_eq_abs Complex.I, Complex.abs_I, mul_one]
        rw [hXw]
        have hmain := mul_le_mul_of_nonneg_right hSL
          (by
            have := Real.rpow_nonneg hX0.le (1 - α - β)
            positivity : 0 ≤ ‖Mm t‖ * ‖Mp t‖ * (Real.exp 1 * X ^ (1 - α - β) / ‖w1‖))
        have eL : ∀ a b : ℝ, a * b * ‖Mm t‖ * ‖Mp t‖ *
            (Real.exp 1 * X ^ (1 - α - β) / ‖w1‖) =
            a * b * (‖Mm t‖ * ‖Mp t‖ * (Real.exp 1 * X ^ (1 - α - β) / ‖w1‖)) := by
          intro a b; ring
        rw [eL]
        refine le_trans hmain (le_of_eq ?_)
        rw [hA0]
        have hw1n' := hw1n.ne'
        generalize ‖w1‖ = W at hw1n' ⊢
        field_simp
        ring
      have hTT : -T ≤ T := by linarith
      have hGc : Continuous (fun t : ℝ => G (α, β, t)) :=
        hGcont.comp (by fun_prop : Continuous (fun t : ℝ => (α, β, t)))
      calc ‖∫ t in (-T)..T, G (α, β, t)‖
          ≤ ∫ t in (-T)..T, ‖G (α, β, t)‖ := intervalIntegral.norm_integral_le_integral_norm hTT
        _ ≤ ∫ t in (-T)..T, A0 * (‖Mm t‖ * ‖Mp t‖) :=
            intervalIntegral.integral_mono_on hTT (hGc.norm.intervalIntegrable _ _)
              ((continuous_const.mul (hMmc.norm.mul hMpc.norm)).intervalIntegrable _ _) hpt
        _ = A0 * ∫ t in (-T)..T, ‖Mm t‖ * ‖Mp t‖ := intervalIntegral.integral_const_mul _ _
        _ ≤ A0 * (Real.exp 1 * CV * CE * lam / u) := mul_le_mul_of_nonneg_left hprodint hA00
        _ = K₁ * (X ^ (1 - α - β) * lam) * (u ^ (-(1 / 2) : ℝ) / u) := by
            rw [hA0, hK₁]; ring
        _ ≤ K₁ * (X * Real.exp (-(L * α))) * u ^ (-(3 / 2) : ℝ) := by
            have e1 : u ^ (-(1 / 2) : ℝ) / u = u ^ (-(3 / 2) : ℝ) := by
              rw [div_eq_mul_inv, ← Real.rpow_neg_one u, ← Real.rpow_add hu0]
              norm_num
            have e2 : X ^ (1 - α - β) * lam ≤ X * Real.exp (-(L * α)) := by
              have h1 : lam ≤ X ^ β :=
                Real.rpow_le_rpow hXy0.le (div_le_self hX0.le (by linarith)) hβ.1
              have h2 : X * Real.exp (-(L * α)) = X ^ (1 - α - β) * X ^ β := by
                rw [← Real.rpow_add hX0]
                have e3 : Real.exp (-(L * α)) = X ^ (-α) := by
                  rw [Real.rpow_def_of_pos hX0, ← hL]
                  congr 1
                  ring
                rw [e3]
                conv_lhs => arg 1; rw [← Real.rpow_one X]
                rw [← Real.rpow_add hX0]
                congr 1
                ring
              rw [h2]
              exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hX0.le _)
            rw [e1]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e2 hK₁0)
              (Real.rpow_nonneg hu0.le _)
        _ = K₁ * X * Real.exp (-(L * α)) * u ^ (-(3 / 2) : ℝ) := by ring
    clear_value G
    have htripleNorm : ‖∫ α in (0 : ℝ)..ηy, ∫ β in (0 : ℝ)..ηy, ∫ t in (-T)..T, G (α, β, t)‖ ≤
        K₁ * X * (1 / L) * (2 * Real.sqrt L) := by
      have h1c : Continuous (fun q : ℝ × ℝ => ∫ t in (-T)..T, G (q.1, q.2, t)) := by
        refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun (q : ℝ × ℝ) (z : ℝ) => G (q.1, q.2, z)) ?_ (-T) T
        exact hGcont.comp (by fun_prop :
          Continuous (fun r : (ℝ × ℝ) × ℝ => (r.1.1, r.1.2, r.2)))
      have h2c : Continuous (fun α : ℝ =>
          ∫ β in (0 : ℝ)..ηy, ∫ t in (-T)..T, G (α, β, t)) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun (α β : ℝ) => ∫ t in (-T)..T, G (α, β, t)) h1c 0 ηy
      set Iβ : ℝ := ∫ β in (0 : ℝ)..ηy, (β + 1 / L) ^ (-(3 / 2) : ℝ) with hIβ
      have hφc : ContinuousOn (fun β : ℝ => (β + 1 / L) ^ (-(3 / 2) : ℝ)) (Set.uIcc 0 ηy) := by
        refine ContinuousOn.rpow_const (by fun_prop) fun x hx => Or.inl ?_
        rw [Set.uIcc_of_le hηy0.le] at hx
        have := hx.1
        positivity
      have hIβ0 : 0 ≤ Iβ := by
        refine intervalIntegral.integral_nonneg hηy0.le fun x hx => Real.rpow_nonneg ?_ _
        linarith [hx.1]
      have hIβle : Iβ ≤ 2 * Real.sqrt L := integral_rpow_le hL0 hηy0.le
      have hmid : ∀ α ∈ Set.Icc 0 ηy,
          ‖∫ β in (0 : ℝ)..ηy, ∫ t in (-T)..T, G (α, β, t)‖ ≤
            K₁ * X * Real.exp (-(L * α)) * Iβ := by
        intro α hα
        have hc1 : Continuous (fun β : ℝ => ∫ t in (-T)..T, G (α, β, t)) :=
          h1c.comp (by fun_prop : Continuous (fun β : ℝ => (α, β)))
        calc ‖∫ β in (0 : ℝ)..ηy, ∫ t in (-T)..T, G (α, β, t)‖
            ≤ ∫ β in (0 : ℝ)..ηy, ‖∫ t in (-T)..T, G (α, β, t)‖ :=
              intervalIntegral.norm_integral_le_integral_norm hηy0.le
          _ ≤ ∫ β in (0 : ℝ)..ηy,
                K₁ * X * Real.exp (-(L * α)) * (β + 1 / L) ^ (-(3 / 2) : ℝ) :=
              intervalIntegral.integral_mono_on hηy0.le (hc1.norm.intervalIntegrable _ _)
                (continuousOn_const.mul hφc).intervalIntegrable (fun β hβ => hinner α hα β hβ)
          _ = K₁ * X * Real.exp (-(L * α)) * Iβ := intervalIntegral.integral_const_mul _ _
      have hK₁X : 0 ≤ K₁ * X := mul_nonneg hK₁0 hX0.le
      calc ‖∫ α in (0 : ℝ)..ηy, ∫ β in (0 : ℝ)..ηy, ∫ t in (-T)..T, G (α, β, t)‖
          ≤ ∫ α in (0 : ℝ)..ηy, ‖∫ β in (0 : ℝ)..ηy, ∫ t in (-T)..T, G (α, β, t)‖ :=
            intervalIntegral.norm_integral_le_integral_norm hηy0.le
        _ ≤ ∫ α in (0 : ℝ)..ηy, K₁ * X * Iβ * Real.exp (-(L * α)) := by
            refine intervalIntegral.integral_mono_on hηy0.le (h2c.norm.intervalIntegrable _ _)
              ((by fun_prop : Continuous (fun α => K₁ * X * Iβ * Real.exp (-(L * α))))
                |>.intervalIntegrable _ _) fun α hα => ?_
            refine le_trans (hmid α hα) (le_of_eq (by ring))
        _ = K₁ * X * Iβ * ∫ α in (0 : ℝ)..ηy, Real.exp (-(L * α)) :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ K₁ * X * Iβ * (1 / L) :=
            mul_le_mul_of_nonneg_left (integral_exp_neg_le hL0) (mul_nonneg hK₁X hIβ0)
        _ ≤ K₁ * X * (2 * Real.sqrt L) * (1 / L) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hIβle hK₁X) h1L0.le
        _ = K₁ * X * (1 / L) * (2 * Real.sqrt L) := by ring
    -- collect
    set N : ℝ := ((Finset.Icc 1 J).powerset.card : ℝ) with hN
    have hNval : N = 2 ^ J := by
      rw [hN, Finset.card_powerset, Nat.card_Icc, Nat.add_sub_cancel]
      push_cast
      rfl
    have hNle : N ≤ 2 * Real.sqrt (Real.sqrt L) := by
      have h1 := log_Q_ge hV hJ
      have h2 : ((2 : ℝ) ^ J) ^ 2 ≤ (2 * Real.sqrt (Real.sqrt L)) ^ 2 := by
        have e : ((2 : ℝ) ^ J) ^ 2 = 4 ^ J := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        have e2 : (2 * Real.sqrt (Real.sqrt L)) ^ 2 = 4 * Real.sqrt L := by
          rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]; norm_num
        rw [e, e2]
        rw [← hy] at h1
        linarith [Real.sqrt_nonneg L]
      rw [hNval]
      exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h2
    have herr : ∀ I ∈ (Finset.Icc 1 J).powerset,
        ‖ghsTripleIntegral y X T (F I) - ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, F I n‖ ≤
          CG * (X * Real.log y / L + X * L / T) := by
      intro I _
      have h1 := hCG y X T (F I) hy10 hy2X (by linarith) hTX (hFcm I) (hFb I)
      rwa [← hL] at h1
    have hdecomp : ‖∑ I ∈ (Finset.Icc 1 J).powerset,
          (-1 : ℂ) ^ I.card * subsetSummatory P Q I f t₁ X‖ ≤
        ‖∑ I ∈ (Finset.Icc 1 J).powerset,
          (-1 : ℂ) ^ I.card * ghsTripleIntegral y X T (F I)‖ +
          N * (CG * (X * Real.log y / L + X * L / T)) := by
      have hsub : ∀ I, subsetSummatory P Q I f t₁ X = ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, F I n :=
        fun I => rfl
      simp only [hsub]
      set A : ℂ := ∑ I ∈ (Finset.Icc 1 J).powerset,
        (-1 : ℂ) ^ I.card * ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, F I n with hA
      set Bt : ℂ := ∑ I ∈ (Finset.Icc 1 J).powerset,
        (-1 : ℂ) ^ I.card * ghsTripleIntegral y X T (F I) with hBt
      have h1 : ‖Bt - A‖ ≤ N * (CG * (X * Real.log y / L + X * L / T)) := by
        rw [hA, hBt, ← Finset.sum_sub_distrib]
        refine le_trans (norm_sum_le _ _) ?_
        rw [hN, ← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun I hI => ?_
        rw [← mul_sub, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        exact herr I hI
      have h2 := norm_le_norm_add_norm_sub Bt A
      linarith
    have hmainterm : ‖∑ I ∈ (Finset.Icc 1 J).powerset,
          (-1 : ℂ) ^ I.card * ghsTripleIntegral y X T (F I)‖ ≤
        K₁ * X * (1 / L) * (2 * Real.sqrt L) := by
      rw [hsumtriple, norm_mul]
      have hpi : ‖(1 : ℂ) / ((Real.pi : ℂ) * Complex.I)‖ ≤ 1 := by
        rw [norm_div, norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_eq_abs, Complex.abs_I, mul_one, abs_of_pos Real.pi_pos,
          div_le_one Real.pi_pos]
        linarith [Real.two_le_pi]
      refine le_trans (mul_le_mul hpi htripleNorm (norm_nonneg _) zero_le_one) ?_
      rw [one_mul]
    have hsqrtdiv : Real.sqrt L / L = (Real.sqrt L)⁻¹ := by
      rw [div_eq_iff hL0.ne', inv_mul_eq_div, eq_div_iff (by positivity), hsqrtsq]
    have hmain2 : K₁ * X * (1 / L) * (2 * Real.sqrt L) =
        X * (K * (Real.sqrt C4 * Real.exp (-(M / 2)) + (Real.sqrt L)⁻¹)) := by
      have e : B * (Real.sqrt L / L) =
          Real.sqrt C4 * Real.exp (-(M / 2)) + (Real.sqrt L)⁻¹ := by
        rw [hsqrtdiv, hB]
        have h1 : Real.sqrt L ≠ 0 := by positivity
        field_simp
        ring
      rw [← e, hK₁, hK]
      ring
    have hsqrtrpow : (Real.sqrt L)⁻¹ ≤ L ^ (-(1 / 16 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hL0.le]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have herr2 : N * (CG * (X * Real.log y / L + X * L / T)) ≤
        X * (4 * CG * L ^ (-(1 / 16 : ℝ))) := by
      set r : ℝ := Real.sqrt (Real.sqrt L) with hr
      have hr0 : 0 < r := by rw [hr]; positivity
      have hrr : r * r = Real.sqrt L := Real.mul_self_sqrt (Real.sqrt_nonneg _)
      have e1 : X * L / T = X / L := by rw [hT]; field_simp; ring
      have h1 : X * Real.log y / L + X * L / T ≤ X * (2 * Real.sqrt L) / L := by
        rw [e1, ← add_div]
        refine div_le_div_of_nonneg_right ?_ hL0.le
        have h2 : X * Real.log y + X = X * (Real.log y + 1) := by ring
        rw [h2]
        exact mul_le_mul_of_nonneg_left (by linarith) hX0.le
      have h3 : N * (CG * (X * Real.log y / L + X * L / T)) ≤
          (2 * r) * (CG * (X * (2 * Real.sqrt L) / L)) := by
        refine mul_le_mul hNle (mul_le_mul_of_nonneg_left h1 hCG0.le) ?_ (by positivity)
        have : 0 ≤ X * Real.log y / L + X * L / T := by
          have := hlogy0.le
          positivity
        positivity
      have e2 : (2 * r) * (CG * (X * (2 * Real.sqrt L) / L)) = X * (4 * CG * r⁻¹) := by
        have h4 : L = r * r * (r * r) := by rw [hrr, hsqrtsq]
        rw [← hrr]
        conv_lhs => rw [show (2 * r) * (CG * (X * (2 * (r * r)) / L)) =
          X * (4 * CG) * (r * r * r / L) by ring]
        have h5 : r * r * r / L = r⁻¹ := by
          rw [div_eq_iff hL0.ne', inv_mul_eq_div, eq_div_iff hr0.ne']
          conv_rhs => rw [h4]
          ring
        rw [h5]
        ring
      have h6 : r⁻¹ ≤ L ^ (-(1 / 16 : ℝ)) := by
        have e3 : r = L ^ (1 / 4 : ℝ) := by
          rw [hr, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hL0.le]
          norm_num
        rw [e3, ← Real.rpow_neg hL0.le]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      refine le_trans h3 ?_
      rw [e2]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h6 (by positivity)) hX0.le
    have hfinal : ‖∑ I ∈ (Finset.Icc 1 J).powerset,
          (-1 : ℂ) ^ I.card * subsetSummatory P Q I f t₁ X‖ ≤
        X * ((100 + CM) * (Real.exp (-(M / 2)) + L ^ (-(1 / 16 : ℝ)))) := by
      refine le_trans hdecomp ?_
      refine le_trans (add_le_add (le_trans hmainterm (le_of_eq hmain2)) herr2) ?_
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ hX0.le
      set E : ℝ := Real.exp (-(M / 2)) with hE
      set R : ℝ := L ^ (-(1 / 16 : ℝ)) with hR
      have hE0 : 0 ≤ E := (Real.exp_pos _).le
      have h1 : K * (Real.sqrt C4 * E + (Real.sqrt L)⁻¹) ≤
          K * ((Real.sqrt C4 + 1) * (E + R)) := by
        refine mul_le_mul_of_nonneg_left ?_ hK0.le
        have h2 : (Real.sqrt C4 + 1) * (E + R) =
            Real.sqrt C4 * E + R + (Real.sqrt C4 * R + E) := by ring
        have h3 : 0 ≤ Real.sqrt C4 * R + E :=
          add_nonneg (mul_nonneg (Real.sqrt_nonneg _) hrpow0) hE0
        linarith
      have h4 : 4 * CG * R ≤ 4 * CG * (E + R) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h5 : CM * (E + R) ≤ (100 + CM) * (E + R) :=
        mul_le_mul_of_nonneg_right (by linarith) (add_nonneg hE0 hrpow0)
      have e : CM * (E + R) = K * ((Real.sqrt C4 + 1) * (E + R)) + 4 * CG * (E + R) := by
        rw [hCM]; ring
      linarith
    rw [one_div, inv_mul_le_iff₀ hX0]
    exact hfinal

/-- Lemma A.6 at a scale `X ∈ [X₁, 2X₁]`, with all data taken at the base scale `X₁`. -/
theorem lemmaA6_scaled : ∃ C : ℝ, 0 < C ∧
    ∀ (η X₀ X₁ X M t₁ t : ℝ) (P Q : ℕ → ℝ) (J : ℕ) (f : ℕ → ℂ),
      ValidIntervals η X₀ P Q J →
      Real.sqrt X₁ ≤ X₀ → X₀ ≤ X₁ → X₁ ≤ X → X ≤ 2 * X₁ →
      IsCompletelyMultiplicative f →
      (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) →
      |t| ≤ X₁ / 2 →
      |t - t₁| ≤ (Real.log X₁) ^ (1 / 16 : ℝ) →
      primeDist f t₁ X₁ < (1 / 8 : ℝ) * Real.log (Real.log X₁) →
      0 ≤ M →
      (∀ u : ℝ, |u| ≤ X₁ → M ≤ primeDist f u X₁) →
      ‖∑ I ∈ (Finset.Icc 1 J).powerset,
          (-1 : ℂ) ^ I.card * subsetSummatory P Q I f t X‖ ≤
        X * (C * (Real.exp (-(M / 2)) / (1 + |t - t₁|) +
          (Real.log X₁) ^ (-(1 / 16 : ℝ)))) := by
  obtain ⟨CR, hCR0, hR⟩ := renormalization_scaled
  obtain ⟨CE, hCE0, hE⟩ := halasz_scaled
  refine ⟨32768 * CR + 2 * CE, by positivity, ?_⟩
  intro η X₀ X₁ X M t₁ t P Q J f hV hsX hX₀X₁ hX₁X hX2 hf hfb ht htt₁ hpd hM0 hM
  have hX₀nn : 0 ≤ X₀ := le_trans (Real.sqrt_nonneg X₁) hsX
  obtain ⟨hlogX₀, hX₀1⟩ := four_lt_log_X₀ hV hX₀nn
  have hX₁0 : 0 < X₁ := by linarith
  have hX0 : 0 < X := by linarith
  have hX₀X : X₀ ≤ X := hX₀X₁.trans hX₁X
  set L₁ : ℝ := Real.log X₁ with hL₁
  set L : ℝ := Real.log X with hL
  have hlog₁ : 4 < L₁ := lt_of_lt_of_le hlogX₀ (Real.log_le_log (by linarith) hX₀X₁)
  have hL₁L : L₁ ≤ L := Real.log_le_log hX₁0 hX₁X
  have hlogle : Real.log X₀ ≤ L := Real.log_le_log (by linarith) hX₀X
  have hL4 : 4 < L := lt_of_lt_of_le hlog₁ hL₁L
  have hL0 : 0 < L := by linarith
  have h16₁ : L₁ ^ (1 / 16 : ℝ) ≤ L₁ := by
    conv_rhs => rw [← Real.rpow_one L₁]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h2L₁ : 2 * L₁ ≤ X₁ := by
    have h1 := Real.pow_div_factorial_le_exp (x := L₁) (by linarith) 2
    have h2 : Real.exp L₁ = X₁ := Real.exp_log hX₁0
    rw [h2] at h1
    norm_num [Nat.factorial] at h1
    have h3 : 4 * L₁ ≤ L₁ * L₁ := mul_le_mul_of_nonneg_right hlog₁.le (by linarith)
    rw [sq] at h1
    linarith
  have ht₁ : |t₁| ≤ X₁ / 2 + L₁ ^ (1 / 16 : ℝ) := by
    have h1 : |t₁| ≤ |t| + |t - t₁| := by
      have h2 := abs_sub t (t - t₁)
      rwa [sub_sub_cancel] at h2
    linarith
  have ht₁X : |t₁| ≤ X₁ := by linarith
  obtain ⟨ht₁lo, ht₁hi⟩ := abs_le.1 ht₁X
  have h16L : L₁ ^ (1 / 16 : ℝ) ≤ L ^ (1 / 16 : ℝ) :=
    Real.rpow_le_rpow (by linarith) hL₁L (by norm_num)
  set c : ℂ := (X : ℂ) ^ (Complex.I * (t₁ - t)) / (1 + Complex.I * (t₁ - t)) with hc
  set S₁ : ℂ := ∑ I ∈ (Finset.Icc 1 J).powerset,
    (-1 : ℂ) ^ I.card * subsetSummatory P Q I f t₁ X with hS₁
  have hsplit : (∑ I ∈ (Finset.Icc 1 J).powerset,
        (-1 : ℂ) ^ I.card * subsetSummatory P Q I f t X) =
      (∑ I ∈ (Finset.Icc 1 J).powerset, (-1 : ℂ) ^ I.card *
        (subsetSummatory P Q I f t X - c * subsetSummatory P Q I f t₁ X)) + c * S₁ := by
    rw [hS₁, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun I _ => by ring
  set e : ℝ := Real.exp (-(M / 2)) with he
  set ℓ : ℝ := L₁ ^ (-(1 / 16 : ℝ)) with hℓ
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have hℓ0 : 0 ≤ ℓ := Real.rpow_nonneg (by linarith) _
  have hℓL : L ^ (-(1 / 16 : ℝ)) ≤ ℓ :=
    Real.rpow_le_rpow_of_nonpos (by linarith) hL₁L (by norm_num)
  have hE1 : ‖S₁‖ ≤ X * (CE * (e + ℓ)) := by
    have hX2' : X ≤ 2 * X₀ ^ 2 := by
      have h1 : X₁ ≤ X₀ ^ 2 := by
        have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg X₁) hsX 2
        rwa [Real.sq_sqrt hX₁0.le] at h2
      linarith
    have ht₁' : |t₁| ≤ X / 2 + L ^ (1 / 16 : ℝ) := by linarith
    have hMv : ∀ v : ℝ, |v| ≤ L ^ 2 → 100 < L → M ≤ primeDist f (t₁ + v) X := by
      intro v hv hbig
      have h1 : |t₁ + v| ≤ X₁ := by
        have h2 : |t₁ + v| ≤ |t₁| + |v| := abs_add _ _
        have h3 := Real.pow_div_factorial_le_exp (x := L) hL0.le 3
        have h4 : Real.exp L = X := Real.exp_log hX0
        rw [h4] at h3
        norm_num [Nat.factorial] at h3
        have h5 : L ^ 2 * 100 ≤ L ^ 2 * L := mul_le_mul_of_nonneg_left hbig.le (sq_nonneg _)
        have h6 : L * 100 ≤ L * L := mul_le_mul_of_nonneg_left hbig.le hL0.le
        have h7 : L ^ 3 = L ^ 2 * L := by ring
        have h8 : L ^ 2 = L * L := by ring
        linarith only [h2, h3, h5, h6, h7, h8, hv, ht₁, h16₁, hL₁L, hX2, sq_nonneg L]
      exact (hM _ h1).trans (primeDist_mono hfb _ hX₁X)
    have h := hE η X₀ X M t₁ P Q J f hV hX₀nn hX2' hX₀X hf hfb ht₁' hM0 hMv
    rw [← hL, ← hS₁, one_div, inv_mul_le_iff₀ hX0] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hX0.le)
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hℓL) hCE0.le
  have hR1 : ∀ I ∈ (Finset.Icc 1 J).powerset,
      ‖(-1 : ℂ) ^ I.card *
          (subsetSummatory P Q I f t X - c * subsetSummatory P Q I f t₁ X)‖ ≤
        CR * X * L ^ (-(1 / 10 : ℝ)) := by
    intro I hI
    have h := hR η X₀ X₁ X t₁ t P Q J f I hV hsX hX₀X₁ hX₁X hX2 hf hfb ht₁lo ht₁hi hpd
      (Finset.mem_powerset.1 hI) htt₁
    rw [← hL, ← hc] at h
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.rpow_neg hL0.le,
      ← div_eq_mul_inv]
    exact h
  have hsum : ‖∑ I ∈ (Finset.Icc 1 J).powerset, (-1 : ℂ) ^ I.card *
        (subsetSummatory P Q I f t X - c * subsetSummatory P Q I f t₁ X)‖ ≤
      (2 : ℝ) ^ J * (CR * X * L ^ (-(1 / 10 : ℝ))) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hR1).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_powerset, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h2J : (2 : ℝ) ^ J * L ^ (-(1 / 10 : ℝ)) ≤ 32768 * ℓ := by
    have h := LemmaA6Aux.two_pow_J_le (X := X) hV (by rw [← hL]; linarith)
      (by rw [← hL]; exact hlogle)
    rw [← hL] at h
    have h1 := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hL0.le (-(1 / 10 : ℝ)))
    refine h1.trans ?_
    rw [mul_assoc, ← Real.rpow_add hL0]
    have e1 : (3 / 80 : ℝ) + -(1 / 10) = -(1 / 16) := by norm_num
    rw [e1]
    exact mul_le_mul_of_nonneg_left hℓL (by norm_num)
  obtain ⟨hc1, hc2⟩ := LemmaA6Aux.norm_factor_le (t := t) (t₁ := t₁) hX0
  rw [← hc] at hc1 hc2
  have hx : 0 < 1 + |t - t₁| := by positivity
  have hmain : ‖∑ I ∈ (Finset.Icc 1 J).powerset,
        (-1 : ℂ) ^ I.card * subsetSummatory P Q I f t X‖ ≤
      X * (32768 * CR * ℓ + 2 * CE * (e / (1 + |t - t₁|)) + CE * ℓ) := by
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    have hA : (2 : ℝ) ^ J * (CR * X * L ^ (-(1 / 10 : ℝ))) ≤ X * (32768 * CR * ℓ) := by
      have h := mul_le_mul_of_nonneg_left h2J (mul_nonneg hCR0.le hX0.le)
      have e1 : (2 : ℝ) ^ J * (CR * X * L ^ (-(1 / 10 : ℝ))) =
          CR * X * ((2 : ℝ) ^ J * L ^ (-(1 / 10 : ℝ))) := by ring
      have e2 : X * (32768 * CR * ℓ) = CR * X * (32768 * ℓ) := by ring
      rw [e1, e2]
      exact h
    have hB : ‖c * S₁‖ ≤ X * (2 * CE * (e / (1 + |t - t₁|)) + CE * ℓ) := by
      rw [norm_mul]
      have h1 : ‖c‖ * ‖S₁‖ ≤ ‖c‖ * (X * (CE * (e + ℓ))) :=
        mul_le_mul_of_nonneg_left hE1 (norm_nonneg _)
      have h2 : ‖c‖ * (X * CE * e) ≤ 2 / (1 + |t - t₁|) * (X * CE * e) :=
        mul_le_mul_of_nonneg_right hc2 (mul_nonneg (mul_nonneg hX0.le hCE0.le) he0)
      have h3 : ‖c‖ * (X * CE * ℓ) ≤ 1 * (X * CE * ℓ) :=
        mul_le_mul_of_nonneg_right hc1 (mul_nonneg (mul_nonneg hX0.le hCE0.le) hℓ0)
      have e1 : ‖c‖ * (X * (CE * (e + ℓ))) = ‖c‖ * (X * CE * e) + ‖c‖ * (X * CE * ℓ) := by ring
      have e2 : X * (2 * CE * (e / (1 + |t - t₁|)) + CE * ℓ) =
          2 / (1 + |t - t₁|) * (X * CE * e) + 1 * (X * CE * ℓ) := by ring
      rw [e1] at h1
      rw [e2]
      exact h1.trans (add_le_add h2 h3)
    refine (add_le_add (hsum.trans hA) hB).trans_eq ?_
    ring
  refine hmain.trans (mul_le_mul_of_nonneg_left ?_ hX0.le)
  have hq : 0 ≤ e / (1 + |t - t₁|) := div_nonneg he0 hx.le
  have h1 : 0 ≤ 32768 * CR * (e / (1 + |t - t₁|)) :=
    mul_nonneg (mul_nonneg (by norm_num) hCR0.le) hq
  have h2 : 0 ≤ CE * ℓ := mul_nonneg hCE0.le hℓ0
  have e1 : (32768 * CR + 2 * CE) * (e / (1 + |t - t₁|) + ℓ) =
      (32768 * CR * ℓ + 2 * CE * (e / (1 + |t - t₁|)) + CE * ℓ) +
        (32768 * CR * (e / (1 + |t - t₁|)) + CE * ℓ) := by ring
  rw [e1]
  linarith

/-- Abel summation in the form used for the dyadic block. -/
lemma abel_Ioc (a : ℕ → ℂ) {N M : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) :
    ∑ n ∈ Finset.Ioc N M, a n / (n : ℂ) =
      (∑ m ∈ Finset.Icc 1 M, a m) / ((M : ℂ) + 1) -
        (∑ m ∈ Finset.Icc 1 N, a m) / ((N : ℂ) + 1) +
        ∑ n ∈ Finset.Ioc N M,
          (∑ m ∈ Finset.Icc 1 n, a m) * (1 / (n : ℂ) - 1 / ((n : ℂ) + 1)) := by
  induction M, hNM using Nat.le_induction with
  | base => simp
  | succ M hNM ih =>
    have h1 : (M : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero M
    have h2 : (M : ℂ) + 1 + 1 ≠ 0 := by
      have : ((M + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (M + 1)
      push_cast at this
      intro h
      exact this (by linear_combination h)
    rw [Finset.sum_Ioc_succ_top hNM, Finset.sum_Ioc_succ_top hNM,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ M + 1), ih, Nat.cast_add, Nat.cast_one]
    field_simp
    ring

end PointwiseAux

open PointwiseAux

/-- **MRT eq. (A.7)**: the pointwise low-frequency bound. -/
theorem low_freq_pointwise_bound_assembled : LowFreqBoundStatement := by
  obtain ⟨C, hC0, h6⟩ := lemmaA6_scaled
  refine ⟨4 * C + 2, by linarith, ?_⟩
  intro η X₀ X M t₁ P Q J f hV hsX hX₀X hf hfb _ _ hpd hM0 hM t ht htt₁
  have hX₀nn : 0 ≤ X₀ := le_trans (Real.sqrt_nonneg X) hsX
  obtain ⟨hlogX₀, hX₀1⟩ := four_lt_log_X₀ hV hX₀nn
  have hX0 : 0 < X := by linarith
  set L : ℝ := Real.log X with hL
  have hL4 : 4 < L := lt_of_lt_of_le hlogX₀ (Real.log_le_log (by linarith) hX₀X)
  have h2L : 2 * L ≤ X := by
    have h1 := Real.pow_div_factorial_le_exp (x := L) (by linarith) 2
    have h2 : Real.exp L = X := Real.exp_log hX0
    rw [h2] at h1
    norm_num [Nat.factorial] at h1
    have h3 : 4 * L ≤ L * L := mul_le_mul_of_nonneg_right hL4.le (by linarith)
    rw [sq] at h1
    linarith
  have hX8 : 8 ≤ X := by linarith
  have h16 : L ^ (1 / 16 : ℝ) ≤ L := by
    conv_rhs => rw [← Real.rpow_one L]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  set ℓ : ℝ := L ^ (-(1 / 16 : ℝ)) with hℓ
  set E : ℝ := Real.exp (-(M / 2)) / (1 + |t - t₁|) + ℓ with hE
  have hℓ0 : 0 ≤ ℓ := Real.rpow_nonneg (by linarith) _
  have hℓE : ℓ ≤ E := by
    have : 0 ≤ Real.exp (-(M / 2)) / (1 + |t - t₁|) :=
      div_nonneg (Real.exp_pos _).le (by positivity)
    rw [hE]
    linarith
  have hE0 : 0 ≤ E := hℓ0.trans hℓE
  -- the coefficients
  set a : ℕ → ℂ := fun n =>
    if HasTypicalFactors P Q J n then f n * (n : ℂ) ^ (-(t : ℂ) * Complex.I) else 0 with ha
  set N : ℕ := ⌊X⌋₊ with hN
  set K : ℕ := ⌊2 * X⌋₊ with hK
  have hNX : (N : ℝ) ≤ X := Nat.floor_le hX0.le
  have hXN : X < (N : ℝ) + 1 := Nat.lt_floor_add_one X
  have hKX : (K : ℝ) ≤ 2 * X := Nat.floor_le (by linarith)
  have hN1 : 1 ≤ N := Nat.le_floor (by push_cast; linarith)
  have hNK : N ≤ K := Nat.floor_le_floor (by linarith)
  have hD : dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X =
      ∑ n ∈ Finset.Icc N K, a n / (n : ℂ) := by
    have h1 : dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X =
        ∑ n ∈ Finset.Icc N K, (if HasTypicalFactors P Q J n then
          f n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I) else 0) := by
      simp only [dirPolyTypical, ← hN, ← hK]
      rw [Finset.sum_filter]
    rw [h1]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := le_trans hN1 (Finset.mem_Icc.1 hn).1
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    simp only [ha]
    split_ifs
    · rw [Complex.cpow_add _ _ hn0, Complex.cpow_one, neg_mul, Complex.cpow_neg]
      ring
    · rw [zero_div]
  have haN : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ 1 := by
    intro n hn
    simp only [ha]
    split_ifs
    · rw [norm_mul, norm_prime_cpow_neg_I n hn, mul_one]
      exact hfb n hn
    · rw [norm_zero]; norm_num
  -- summatory bound at every integer of the block
  have hA : ∀ n : ℕ, N ≤ n → n ≤ K →
      ‖∑ m ∈ Finset.Icc 1 n, a m‖ ≤ ((n : ℝ) + 1) * (C * E) := by
    intro n hNn hnK
    set y : ℝ := max X n with hy
    have hXy : X ≤ y := le_max_left _ _
    have hnK' : (n : ℝ) ≤ 2 * X := le_trans (by exact_mod_cast hnK) hKX
    have hy2 : y ≤ 2 * X := max_le (by linarith) hnK'
    have hfl : ⌊y⌋₊ = n := by
      rw [Nat.floor_eq_iff (le_trans hX0.le hXy)]
      refine ⟨le_max_right _ _, max_lt ?_ (by linarith)⟩
      have : (N : ℝ) ≤ n := by exact_mod_cast hNn
      linarith
    have hyn : y ≤ (n : ℝ) + 1 := by
      have : (N : ℝ) ≤ n := by exact_mod_cast hNn
      exact max_le (by linarith) (by linarith)
    have hsum : ∑ m ∈ Finset.Icc 1 n, a m =
        ∑ I ∈ (Finset.Icc 1 J).powerset, (-1 : ℂ) ^ I.card * subsetSummatory P Q I f t y := by
      rw [← sum_typical_summatory_eq P Q J f t y, hfl, Finset.sum_filter]
    have h := h6 η X₀ X y M t₁ t P Q J f hV hsX hX₀X hXy hy2 hf hfb ht htt₁ hpd hM0 hM
    rw [← hsum, ← hL] at h
    exact h.trans (mul_le_mul_of_nonneg_right hyn (mul_nonneg hC0.le hE0))
  -- partial summation
  have hCE : 0 ≤ C * E := mul_nonneg hC0.le hE0
  have hend : ∀ n : ℕ, N ≤ n → n ≤ K →
      ‖(∑ m ∈ Finset.Icc 1 n, a m) / ((n : ℂ) + 1)‖ ≤ C * E := by
    intro n h1 h2
    have e : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
      have : (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_natCast]
      push_cast; ring
    rw [norm_div, e, div_le_iff₀ (by positivity)]
    exact (hA n h1 h2).trans_eq (mul_comm _ _)
  have hmid : ‖∑ n ∈ Finset.Ioc N K,
      (∑ m ∈ Finset.Icc 1 n, a m) * (1 / (n : ℂ) - 1 / ((n : ℂ) + 1))‖ ≤ 2 * (C * E) := by
    have hterm : ∀ n ∈ Finset.Ioc N K,
        ‖(∑ m ∈ Finset.Icc 1 n, a m) * (1 / (n : ℂ) - 1 / ((n : ℂ) + 1))‖ ≤
          C * E / X := by
      intro n hn
      rw [Finset.mem_Ioc] at hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hXn : X ≤ (n : ℝ) := by
        have : ((N + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn.1
        push_cast at this
        linarith
      have e : (1 / (n : ℂ) - 1 / ((n : ℂ) + 1)) =
          (((1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) : ℝ) : ℂ) := by push_cast; ring
      have hd : 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) = 1 / ((n : ℝ) * ((n : ℝ) + 1)) := by
        have h1 : (n : ℝ) ≠ 0 := hn0.ne'
        have h2 : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp
      rw [norm_mul, e, Complex.norm_real, Real.norm_eq_abs, hd,
        abs_of_nonneg (by positivity)]
      refine (mul_le_mul_of_nonneg_right (hA n hn.1.le hn.2) (by positivity)).trans ?_
      have e2 : ((n : ℝ) + 1) * (C * E) * (1 / ((n : ℝ) * ((n : ℝ) + 1))) =
          C * E / (n : ℝ) := by
        have h1 : (n : ℝ) ≠ 0 := hn0.ne'
        have h2 : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp
        ring
      rw [e2]
      exact div_le_div_of_nonneg_left hCE hX0 hXn
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.cast_sub hNK]
    have hcard : (K : ℝ) - (N : ℝ) ≤ 2 * X := by
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      linarith
    refine (mul_le_mul_of_nonneg_right hcard (div_nonneg hCE hX0.le)).trans_eq ?_
    field_simp
    ring
  have hfirst : ‖a N / (N : ℂ)‖ ≤ 2 * ℓ := by
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
    rw [norm_div, Complex.norm_natCast]
    have h1 : ‖a N‖ / (N : ℝ) ≤ 1 / (N : ℝ) :=
      div_le_div_of_nonneg_right (haN N hN1) hN0.le
    have h2 : 1 / (N : ℝ) ≤ 2 / X := by
      rw [div_le_div_iff₀ hN0 hX0]
      linarith
    have h3 : 1 / X ≤ ℓ := by
      rw [hℓ, Real.rpow_neg (by linarith), one_div]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _) (by linarith)
    have h4 : 2 / X = 2 * (1 / X) := by ring
    linarith
  have htot : ‖dirPolyTypical P Q J f ((1 : ℂ) + (t : ℂ) * Complex.I) X‖ ≤
      2 * ℓ + (C * E + C * E + 2 * (C * E)) := by
    rw [hD, ← Finset.Ioc_insert_left hNK, Finset.sum_insert Finset.left_not_mem_Ioc,
      abel_Ioc a hN1 hNK]
    refine (norm_add_le _ _).trans (add_le_add hfirst ?_)
    refine (norm_add_le _ _).trans (add_le_add ?_ hmid)
    exact (norm_sub_le _ _).trans (add_le_add (hend K hNK le_rfl) (hend N le_rfl hNK))
  refine htot.trans ?_
  have e : (4 * C + 2) * E = 2 * E + (C * E + C * E + 2 * (C * E)) := by ring
  rw [e]
  linarith

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound
