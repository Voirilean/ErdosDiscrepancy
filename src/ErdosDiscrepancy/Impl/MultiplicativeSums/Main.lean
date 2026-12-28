import Mathlib
import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Impl.BorweinChoiCoons.Basic
import ErdosDiscrepancy.Impl.BorweinChoiCoons.Main.Aux
import ErdosDiscrepancy.Impl.MultiplicativeSums.Basic
import ErdosDiscrepancy.Impl.MultiplicativeSums.RealPretentious
import ErdosDiscrepancy.Impl.MultiplicativeSums.MulEquidistribution
import ErdosDiscrepancy.Impl.MultiplicativeSums.MulGoodClasses
import ErdosDiscrepancy.Impl.MultiplicativeSums.MulDiagonal

/-!
# Section 5 assembly: Sums of multiplicative functions (Theorem 5.1 / `M05`)

Combines:
- `real_pretentious_of_van_der_corput` (`RealPretentious.lean`),
- `mul_equidistribution` (`MulEquidistribution.lean`),
- `mul_jock`, `mul_contra_bound`, `mulTildeChi_periodic` (`MulGoodClasses.lean`),
- `mul_contra_false` (`MulDiagonal.lean`), and
- `BorweinChoiCoons.contra_q_one_direct` (`Main.Aux`)

to prove `bounded_multiplicative_sums_of_van_der_corput :
  MultiplicativeVanDerCorputStatement → BoundedMultiplicativeSumsStatement`.
-/

noncomputable section

open scoped BigOperators Classical
open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Impl.BorweinChoiCoons

namespace ErdosDiscrepancy.Impl.MultiplicativeSums

/-- Helper: given `K₂, K₃ ≥ 0` and `H, r ≥ 1`, there exists `X ≥ 3` satisfying the asymptotic
thresholds required by `mul_jock` and `mul_contra_bound`. -/
private lemma exists_large_X (H r : ℕ) (K₂ K₃ : ℝ) (_hK₂ : 0 ≤ K₂) (hK₃ : 0 ≤ K₃) :
    ∃ X : ℝ, 3 ≤ X ∧
      16 * (H : ℝ) * (r : ℝ) ≤ Real.log X ∧
      (H : ℝ) ^ 2 * (K₂ * Real.exp (K₃ * Real.sqrt (Real.log (Real.log X)))) ^ 2 * (r : ℝ) ^ 3
        ≤ Real.log X ^ 2 := by
  set B₁ : ℝ := max 3 (16 * (H : ℝ) * (r : ℝ))
  set B₂ : ℝ := max ((4 * K₃) ^ 2) ((H : ℝ) ^ 2 * K₂ ^ 2 * (r : ℝ) ^ 3)
  set u : ℝ := max 2 (max B₁ B₂)
  have hu2 : 2 ≤ u := le_max_left _ _
  have hu_pos : 0 < u := by linarith
  set X : ℝ := Real.exp (Real.exp u)
  have hlogX : Real.log X = Real.exp u := Real.log_exp _
  have hloglogX : Real.log (Real.log X) = u := by rw [hlogX, Real.log_exp]
  have hu_le_logX : u ≤ Real.log X := by rw [hlogX]; linarith [Real.add_one_le_exp u]
  have hlogX_le_X : Real.log X ≤ X := by rw [hlogX]; linarith [Real.add_one_le_exp (Real.exp u)]
  have hB₁_le : B₁ ≤ u := le_trans (le_max_left B₁ B₂) (le_max_right 2 _)
  have hB₂_le : B₂ ≤ u := le_trans (le_max_right B₁ B₂) (le_max_right 2 _)
  refine ⟨X, ?_, ?_, ?_⟩
  · exact (le_max_left 3 _).trans (hB₁_le.trans (hu_le_logX.trans hlogX_le_X))
  · exact (le_max_right 3 _).trans (hB₁_le.trans hu_le_logX)
  · rw [hloglogX, hlogX]
    have h4K3 : (4 * K₃) ^ 2 ≤ u := (le_max_left _ _).trans hB₂_le
    have hsqrt : 4 * K₃ ≤ Real.sqrt u := by
      have := Real.sqrt_le_sqrt h4K3
      rwa [Real.sqrt_sq (by positivity)] at this
    have hexp_le : (Real.exp (K₃ * Real.sqrt u)) ^ 2 ≤ Real.exp u := by
      rw [sq, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hsq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu_pos.le
      have h2K3 : 2 * K₃ ≤ Real.sqrt u := by linarith
      calc K₃ * Real.sqrt u + K₃ * Real.sqrt u = (2 * K₃) * Real.sqrt u := by ring
        _ ≤ Real.sqrt u * Real.sqrt u := mul_le_mul_of_nonneg_right h2K3 (Real.sqrt_nonneg u)
        _ = u := hsq
    have hconst_le : (H : ℝ) ^ 2 * K₂ ^ 2 * (r : ℝ) ^ 3 ≤ Real.exp u :=
      ((le_max_right _ _).trans hB₂_le).trans (by linarith [Real.add_one_le_exp u])
    calc (H : ℝ) ^ 2 * (K₂ * Real.exp (K₃ * Real.sqrt u)) ^ 2 * (r : ℝ) ^ 3
        = ((H : ℝ) ^ 2 * K₂ ^ 2 * (r : ℝ) ^ 3) * (Real.exp (K₃ * Real.sqrt u)) ^ 2 := by ring
      _ ≤ Real.exp u * Real.exp u :=
          mul_le_mul hconst_le hexp_le (by positivity) (Real.exp_pos u).le
      _ = Real.exp u ^ 2 := (sq _).symm

/-- Main theorem of §5 of Tao, *The Erdős discrepancy problem* (`arXiv:1509.05363`):
Theorem 5.1 (`MultiplicativeVanDerCorputStatement → BoundedMultiplicativeSumsStatement`). -/
theorem bounded_multiplicative_sums_of_van_der_corput :
    MultiplicativeVanDerCorputStatement → BoundedMultiplicativeSumsStatement := by
  intro hVdC f hfpm hfmul hfbdd
  -- Step 1: Real pretentiousness to a fixed primitive real Dirichlet character `χ` mod `q`.
  obtain ⟨q, hq_nz, χ, hprim, hreal, hsumm_fχ⟩ :=
    real_pretentious_of_van_der_corput hVdC f hfpm hfmul hfbdd
  obtain ⟨C₀, hC₀⟩ := hfbdd
  set C : ℝ := max 1 C₀
  have hC1 : 1 ≤ C := le_max_left _ _
  have hCpos : 0 ≤ C := by linarith
  have hfbdd_C : ∀ n : ℕ, 1 ≤ n → ‖∑ j ∈ Finset.Icc 1 n, (f j : ℂ)‖ ≤ C := by
    intro n hn
    have hcast : ∑ j ∈ Finset.Icc 1 n, (f j : ℂ) =
        ((∑ j ∈ Finset.Icc 1 n, (f j : ℝ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ => by simp
    rw [hcast, Complex.norm_real, Real.norm_eq_abs]
    exact (hC₀ n hn).trans (le_max_right 1 C₀)
  set K : ℝ := 8 * C ^ 2
  have hK : 0 ≤ K := by positivity
  have hW_avg : ∀ (X : ℝ) (H : ℕ), 3 ≤ X → 1 ≤ H →
      (1 / (H : ℝ)) * ∑ H' ∈ Finset.Icc (H + 1) (2 * H),
        Wsum (fun n => (f n : ℂ)) X H' ≤ K * Real.log X := by
    intro X H hX hH
    have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
    have hcard : ((Finset.Icc (H + 1) (2 * H)).card : ℝ) = (H : ℝ) := by
      rw [Nat.card_Icc]; exact_mod_cast (by omega : 2 * H + 1 - (H + 1) = H)
    calc (1 / (H : ℝ)) * ∑ H' ∈ Finset.Icc (H + 1) (2 * H), Wsum (fun n => (f n : ℂ)) X H'
        ≤ (1 / (H : ℝ)) * ∑ _H' ∈ Finset.Icc (H + 1) (2 * H), (K * Real.log X) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun H' _ => Wsum_le_of_bounded_sums hCpos hX hfbdd_C H')
            (by positivity)
      _ = K * Real.log X := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard, ← mul_assoc, one_div_mul_cancel hHpos.ne',
            one_mul]
  -- Factor `f = χt * h` where `χt = mulTildeChi f χ` and `h = mulHFac f χ`.
  set h : ℕ → ℂ := mulHFac f χ
  set χt : ℕ → ℂ := mulTildeChi f χ
  have hh_mul : IsMultiplicative h := mulHFac_isMultiplicative f χ
  have hh_pm : ∀ n : ℕ, 1 ≤ n → h n = 1 ∨ h n = -1 := fun _ hn => mulHFac_pm_one hfpm hreal hn
  have hh_norm : ∀ n : ℕ, 1 ≤ n → ‖h n‖ = 1 := fun n hn => by
    rcases hh_pm n hn with h1 | h1 <;> simp [h1]
  have hχt_pm : ∀ n : ℕ, 1 ≤ n → χt n = 1 ∨ χt n = -1 := fun _ hn => mulTildeChi_pm_one hfpm hreal hn
  have hχt_norm : ∀ n : ℕ, 1 ≤ n → ‖χt n‖ = 1 := fun n hn => by
    rcases hχt_pm n hn with h1 | h1 <;> simp [h1]
  have hfac : ∀ n : ℕ, 1 ≤ n → χt n * h n = (f n : ℂ) :=
    fun _ hn => mulTildeChi_mul_mulHFac hfmul χ hn
  have hh_dvd : ∀ p : ℕ, p.Prime → p ∣ q → ∀ j : ℕ, 1 ≤ j → h (p ^ j) = 1 :=
    fun p hp hpd j hj => mulHFac_prime_pow_of_dvd f χ hp hj hpd
  have hW_fac : ∀ (X : ℝ) (H' : ℕ), 3 ≤ X →
      Wsum (fun n => χt n * h n) X H' = Wsum (fun n => (f n : ℂ)) X H' := by
    intro X H' _
    unfold Wsum
    refine tsum_congr fun n => ?_
    have hsum : ∑ m ∈ Finset.Icc 1 H', χt (n + m) * h (n + m) =
        ∑ m ∈ Finset.Icc 1 H', (f (n + m) : ℂ) :=
      Finset.sum_congr rfl fun m hm => hfac (n + m) (by have := (Finset.mem_Icc.mp hm).1; omega)
    rw [hsum]
  have hsumm_h : Summable (fun p : ℕ => if p.Prime then (1 - (h p).re) / (p : ℝ) else 0) := by
    refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_) hsumm_fχ
    · split_ifs with hp
      · have hre : (h p).re ≤ 1 := by rcases hh_pm p hp.one_le with h1 | h1 <;> simp [h1]
        exact div_nonneg (by linarith) (Nat.cast_nonneg _)
      · exact le_rfl
    · split_ifs with hp
      · refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
        by_cases hpq : p ∣ q
        · have hhp : h p = 1 := by
            rw [show p = p ^ 1 by rw [pow_one]]; exact hh_dvd p hp hpq 1 le_rfl
          have hχ0 : χ (p : ZMod q) = 0 := chi_prime_of_dvd χ hp hpq
          rw [hhp, hχ0]; simp
        · have hhp : h p = (f p : ℂ) * starRingEnd ℂ (χ (p : ZMod q)) := by
            dsimp only [h]
            rw [show p = p ^ 1 by rw [pow_one], mulHFac_prime_pow_of_not_dvd f χ hp le_rfl hpq,
              pow_one]
          rw [hhp, hreal.conj_eq (p : ZMod q), Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
            zero_mul, sub_zero]
      · exact le_rfl
  -- Step 2: Prove `∀ j ≥ 1, h (2 ^ j) = -1` (ruling out `∃ j ≥ 1, h (2 ^ j) = 1`).
  have hh2_neg : ∀ j : ℕ, 1 ≤ j → h (2 ^ j) = -1 := by
    by_contra hnot
    push_neg at hnot
    obtain ⟨j₀, hj₀, hne⟩ := hnot
    have h2j : h (2 ^ j₀) = 1 := by
      rcases hh_pm (2 ^ j₀) (Nat.one_le_pow _ _ (by norm_num)) with h1 | h1
      · exact h1
      · exact absurd h1 hne
    obtain ⟨K₁, hK₁, heq_unif⟩ := mul_equidistribution hh_mul hh_pm hh_dvd hj₀ h2j hsumm_h
    by_cases hq1 : q = 1
    · -- Degenerate case `q = 1`: `h = f`, contradict `contra_q_one_direct`.
      have hh_eq_f : ∀ n : ℕ, 1 ≤ n → h n = (f n : ℂ) := by
        intro n hn
        have hχ1 : χt n = 1 := by
          have hcop : Nat.Coprime n q := by rw [hq1]; exact Nat.coprime_one_right n
          dsimp only [χt]
          rw [mulTildeChi_eq_chi_of_coprime f χ hn hcop]
          subst hq1
          have : (n : ZMod 1) = 1 := Subsingleton.elim _ _
          rw [this, map_one]
        have := hfac n hn
        rwa [hχ1, one_mul] at this
      set H : ℕ := Nat.ceil ((2 * K + 1) / K₁) + 1
      have hH1 : 1 ≤ H := by omega
      have hH_big : 2 * K + 1 < (H : ℝ) * K₁ := by
        have h1 : (2 * K + 1) / K₁ < (H : ℝ) := by
          have := Nat.le_ceil ((2 * K + 1) / K₁)
          dsimp only [H]; push_cast; linarith
        exact (div_lt_iff₀ hK₁).mp h1
      set X : ℝ := Real.exp (max 2 (16 * (H : ℝ) / K₁))
      have hlogX : Real.log X = max 2 (16 * (H : ℝ) / K₁) := Real.log_exp _
      have hX3 : 3 ≤ X := by
        have hexp : 3 ≤ Real.exp 2 := by
          have := Real.add_one_le_exp (2 : ℝ); linarith
        exact hexp.trans (Real.exp_le_exp.mpr (le_max_left 2 _))
      have hX_H : 16 * (H : ℝ) ≤ K₁ * Real.log X := by
        have h1 : 16 * (H : ℝ) / K₁ ≤ Real.log X := by rw [hlogX]; exact le_max_right _ _
        exact ((div_le_iff₀ hK₁).mp h1).trans_eq (mul_comm _ _)
      obtain ⟨_, _, _, _, hspec⟩ := heq_unif 1 le_rfl
      have hS := (hspec X hX3).2
      have hWh : (1 / (H : ℝ)) * ∑ H' ∈ Finset.Icc (H + 1) (2 * H), Wsum h X H' ≤ K * Real.log X := by
        have heqW : ∀ H', Wsum h X H' = Wsum (fun n => (f n : ℂ)) X H' := by
          intro H'; unfold Wsum; refine tsum_congr fun n => ?_
          have hsum : ∑ m ∈ Finset.Icc 1 H', h (n + m) = ∑ m ∈ Finset.Icc 1 H', (f (n + m) : ℂ) :=
            Finset.sum_congr rfl fun m hm =>
              hh_eq_f (n + m) (by have := (Finset.mem_Icc.mp hm).1; omega)
          rw [hsum]
        simp_rw [heqW]
        exact hW_avg X H hX3 hH1
      exact contra_q_one_direct hh_norm hX3 hH1 hK₁ hS hWh hX_H hH_big
    · -- Case `2 ≤ q`: contradict `mul_contra_false` with `ε = 1`.
      have hq2 : 2 ≤ q := by have := NeZero.ne q; omega
      set K' : ℝ := (8 * K + 24) / K₁ ^ 2
      have hK' : 0 ≤ K' := by positivity
      obtain ⟨H, k, hH1, hk1, hH_le_qk, hnot_bound⟩ :=
        mul_contra_false hfpm hq2 χ hprim hreal (fun _ => 1) (fun _ _ => norm_one) hK'
      obtain ⟨K₂, K₃, hK₂, hK₃, hspec⟩ := heq_unif k hk1
      obtain ⟨X, hX3, hHq, hsize⟩ := exists_large_X H (q ^ k) K₂ K₃ hK₂ hK₃
      set E : ℝ := K₂ * Real.exp (K₃ * Real.sqrt (Real.log (Real.log X)))
      have hE0 : 0 ≤ E := by positivity
      have ⟨herr, hS⟩ := hspec X hX3
      have hqk1 : 1 ≤ q ^ k := pow_pos (by omega : 0 < q) k
      set G : Finset ℕ := (Finset.Icc 1 (q ^ k)).filter (fun a => GoodClass q k H a)
      have hper : ∀ a ∈ G, ∀ n : ℕ, 1 ≤ n → n % (q ^ k) = a % (q ^ k) →
          ∀ m ∈ Finset.Icc 1 (2 * H), χt (n + m) = χt (a + m) := by
        intro a ha n hn hmod m hm
        rw [Finset.mem_filter, Finset.mem_Icc] at ha
        rw [Finset.mem_Icc] at hm
        exact mulTildeChi_periodic χ hk1 (by omega) (by omega)
          (Nat.ModEq.add_right m hmod) (fun p hp => ha.2 p hp m (Finset.mem_Icc.mpr hm))
      have hW_H : (1 / (H : ℝ)) * ∑ H' ∈ Finset.Icc (H + 1) (2 * H),
          Wsum (fun n => χt n * h n) X H' ≤ K * Real.log X := by
        simp_rw [hW_fac X _ hX3]
        exact hW_avg X H hX3 hH1
      have hjock := mul_jock (Finset.filter_subset _ _) hχt_norm (fun n hn => (hh_norm n hn).le)
        hper hX3 hH1 hqk1 hK hH_le_qk hHq hW_H
      have hcb := mul_contra_bound (Finset.filter_subset _ _) hχt_norm hX3 hH1 hqk1 hK hK₁ hE0
        hS (herr (q ^ k) dvd_rfl) hsize hjock
      apply hnot_bound
      simpa only [one_mul] using hcb
  -- Since `h (2 ^ 1) = -1` while `p ∣ q → h (p ^ 1) = 1`, `q` must be odd (`¬ 2 ∣ q`).
  have hq_odd : ¬ 2 ∣ q := by
    intro h2q
    have h1 : h (2 ^ 1) = 1 := hh_dvd 2 Nat.prime_two h2q 1 le_rfl
    have h2 : h (2 ^ 1) = -1 := hh2_neg 1 le_rfl
    rw [h1] at h2
    norm_num at h2
  -- Step 3: Prove `q = 1` using `χt' = chi2 * χt` and `h' = chi2 * h`.
  have hq1 : q = 1 := by
    by_contra hq_ne1
    have hq2 : 2 ≤ q := by have := NeZero.ne q; omega
    haveI : NeZero (2 * q) := ⟨by omega⟩
    set h' : ℕ → ℂ := fun n => chi2 n * h n
    set χt' : ℕ → ℂ := fun n => chi2 n * χt n
    have hh'_mul : IsMultiplicative h' := by
      refine ⟨by dsimp [h']; rw [chi2_isMultiplicative.1, hh_mul.1, mul_one],
        fun a b ha hb hcop => ?_⟩
      dsimp only [h']
      rw [chi2_isMultiplicative.2 a b ha hb hcop, hh_mul.2 a b ha hb hcop]
      ring
    have hh'_pm : ∀ n : ℕ, 1 ≤ n → h' n = 1 ∨ h' n = -1 := fun n hn => by
      dsimp only [h']
      rcases chi2_pm_one n with h1 | h1 <;> rcases hh_pm n hn with h2 | h2 <;>
        simp [h1, h2]
    have hh'_norm : ∀ n : ℕ, 1 ≤ n → ‖h' n‖ = 1 := fun n hn => by
      rcases hh'_pm n hn with h1 | h1 <;> simp [h1]
    have hχt'_norm : ∀ n : ℕ, 1 ≤ n → ‖χt' n‖ = 1 := fun n hn => by
      dsimp only [χt']; rw [norm_mul, chi2_norm_one, hχt_norm n hn, one_mul]
    have hfac' : ∀ n : ℕ, 1 ≤ n → χt' n * h' n = (f n : ℂ) := fun n hn => by
      dsimp only [χt', h']
      calc (chi2 n * χt n) * (chi2 n * h n) = (chi2 n * chi2 n) * (χt n * h n) := by ring
        _ = 1 * (f n : ℂ) := by rw [chi2_mul_self, hfac n hn]
        _ = (f n : ℂ) := one_mul _
    have hh'_dvd : ∀ p : ℕ, p.Prime → p ∣ 2 * q → ∀ j : ℕ, 1 ≤ j → h' (p ^ j) = 1 := by
      intro p hp hp2q j hj
      dsimp only [h']
      rcases hp.dvd_mul.mp hp2q with hp2 | hpq
      · have hp_eq : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
        subst hp_eq
        have hmod : 2 ^ j % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
        rw [chi2, if_pos hmod, hh2_neg j hj]
        ring
      · have hp_ne2 : p ≠ 2 := fun heq => hq_odd (heq ▸ hpq)
        have hodd : ¬ 2 ∣ p ^ j := fun hd =>
          hp_ne2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.prime_two.dvd_of_dvd_pow hd)).symm
        have hmod : p ^ j % 2 ≠ 0 := fun h0 => hodd (Nat.dvd_of_mod_eq_zero h0)
        rw [chi2, if_neg hmod, hh_dvd p hp hpq j hj, mul_one]
    have hh'2 : h' (2 ^ 1) = 1 := hh'_dvd 2 Nat.prime_two (dvd_mul_right 2 q) 1 le_rfl
    have hsumm_h' : Summable (fun p : ℕ => if p.Prime then (1 - (h' p).re) / (p : ℝ) else 0) := by
      have hdiff : ∀ p : ℕ, p ≠ 2 →
          (if p.Prime then (1 - (h' p).re) / (p : ℝ) else 0) =
          (if p.Prime then (1 - (h p).re) / (p : ℝ) else 0) := by
        intro p hp2
        split_ifs with hp
        · have hmod : p % 2 ≠ 0 := by
            intro h0
            have hd := Nat.dvd_of_mod_eq_zero h0
            exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd).symm
          dsimp only [h']
          rw [chi2, if_neg hmod, one_mul]
        · rfl
      let δ : ℕ → ℝ := fun p =>
        if p = 2 then (1 - (h' 2).re) / (2 : ℝ) - (1 - (h 2).re) / (2 : ℝ) else 0
      have hδ : Summable δ :=
        summable_of_ne_finset_zero (s := {2}) fun p hp => if_neg (by simpa using hp)
      refine (hsumm_h.add hδ).congr fun p => ?_
      dsimp only [δ]
      by_cases hp2 : p = 2
      · subst hp2; simp [Nat.prime_two]
      · rw [if_neg hp2, add_zero, hdiff p hp2]
    obtain ⟨K₁, hK₁, heq_unif⟩ :=
      mul_equidistribution hh'_mul hh'_pm (r₀ := 2 * q) hh'_dvd le_rfl hh'2 hsumm_h'
    set K' : ℝ := (8 * K + 24) / K₁ ^ 2
    have hK' : 0 ≤ K' := by positivity
    obtain ⟨H, k, hH1, hk1, hH_le_qk, hnot_bound⟩ :=
      mul_contra_false hfpm hq2 χ hprim hreal chi2 (fun m _ => chi2_norm_one m) hK'
    obtain ⟨K₂, K₃, hK₂, hK₃, hspec⟩ := heq_unif k hk1
    set r : ℕ := 2 * q ^ k
    have hr1 : 1 ≤ r := by
      have : 1 ≤ q ^ k := pow_pos (by omega : 0 < q) k; omega
    have hr_dvd : r ∣ (2 * q) ^ k := by
      rw [mul_pow]
      exact mul_dvd_mul_right (dvd_pow_self 2 (by omega)) (q ^ k)
    have hH_le_r : (H : ℝ) ≤ (r : ℝ) := by
      have : ((q ^ k : ℕ) : ℝ) ≤ (r : ℝ) := by
        dsimp only [r]; push_cast; linarith [show (0 : ℝ) ≤ (q : ℝ) ^ k by positivity]
      exact hH_le_qk.trans this
    obtain ⟨X, hX3, hHq, hsize⟩ := exists_large_X H r K₂ K₃ hK₂ hK₃
    set E : ℝ := K₂ * Real.exp (K₃ * Real.sqrt (Real.log (Real.log X)))
    have hE0 : 0 ≤ E := by positivity
    have ⟨herr, hS⟩ := hspec X hX3
    set G₂ : Finset ℕ := (Finset.Icc 1 r).filter (fun a => GoodClass q k H a)
    have hper' : ∀ a ∈ G₂, ∀ n : ℕ, 1 ≤ n → n % r = a % r →
        ∀ m ∈ Finset.Icc 1 (2 * H), χt' (n + m) = χt' (a + m) := by
      intro a ha n hn hmod m hm
      rw [Finset.mem_filter, Finset.mem_Icc] at ha
      rw [Finset.mem_Icc] at hm
      dsimp only [χt', χt]
      have hmod_qk : n ≡ a [MOD q ^ k] := Nat.ModEq.of_dvd (dvd_mul_left (q ^ k) 2) hmod
      have hmod_2 : n ≡ a [MOD 2] := Nat.ModEq.of_dvd (dvd_mul_right 2 (q ^ k)) hmod
      have hchi2_eq : chi2 (n + m) = chi2 (a + m) := by
        unfold chi2
        have : (n + m) % 2 = (a + m) % 2 := Nat.ModEq.add_right m hmod_2
        rw [this]
      rw [hchi2_eq, mulTildeChi_periodic χ hk1 (by omega) (by omega)
        (Nat.ModEq.add_right m hmod_qk) (fun p hp => ha.2 p hp m (Finset.mem_Icc.mpr hm))]
    have hW_H' : (1 / (H : ℝ)) * ∑ H' ∈ Finset.Icc (H + 1) (2 * H),
        Wsum (fun n => χt' n * h' n) X H' ≤ K * Real.log X := by
      have heqW : ∀ H', Wsum (fun n => χt' n * h' n) X H' = Wsum (fun n => (f n : ℂ)) X H' := by
        intro H'; unfold Wsum; refine tsum_congr fun n => ?_
        have hsum : ∑ m ∈ Finset.Icc 1 H', χt' (n + m) * h' (n + m) =
            ∑ m ∈ Finset.Icc 1 H', (f (n + m) : ℂ) :=
          Finset.sum_congr rfl fun m hm =>
            hfac' (n + m) (by have := (Finset.mem_Icc.mp hm).1; omega)
        rw [hsum]
      simp_rw [heqW]
      exact hW_avg X H hX3 hH1
    have hjock := mul_jock (Finset.filter_subset _ _) hχt'_norm (fun n hn => (hh'_norm n hn).le)
      hper' hX3 hH1 hr1 hK hH_le_r hHq hW_H'
    have hcb := mul_contra_bound (Finset.filter_subset _ _) hχt'_norm hX3 hH1 hr1 hK hK₁ hE0
      hS (herr r hr_dvd) hsize hjock
    -- Simplify `‖∑ m, χt' (a + m)‖ ^ 2 = ‖∑ m, chi2 m * χt (a + m)‖ ^ 2` via `chi2_add`.
    have hnorm_eq : ∀ a H' : ℕ,
        ‖∑ m ∈ Finset.Icc 1 H', χt' (a + m)‖ ^ 2 =
        ‖∑ m ∈ Finset.Icc 1 H', chi2 m * χt (a + m)‖ ^ 2 := by
      intro a H'
      have hfactor : ∑ m ∈ Finset.Icc 1 H', χt' (a + m) =
          (-chi2 a) * ∑ m ∈ Finset.Icc 1 H', chi2 m * χt (a + m) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        dsimp only [χt']
        rw [chi2_add a m]
        ring
      rw [hfactor, norm_mul, norm_neg, chi2_norm_one, one_mul]
    simp_rw [hnorm_eq] at hcb
    -- Collapse `G₂` on `[1, 2 q^k]` to twice `G₁` on `[1, q^k]` using `q^k`-periodicity.
    set G₁ : Finset ℕ := (Finset.Icc 1 (q ^ k)).filter (fun a => GoodClass q k H a)
    have hG₂_eq :
        ∑ a ∈ G₂, (1 / (H : ℝ)) * ∑ H' ∈ Finset.Icc (H + 1) (2 * H),
            ‖∑ m ∈ Finset.Icc 1 H', chi2 m * χt (a + m)‖ ^ 2 =
        2 * ∑ a ∈ G₁, (1 / (H : ℝ)) * ∑ H' ∈ Finset.Icc (H + 1) (2 * H),
            ‖∑ m ∈ Finset.Icc 1 H', chi2 m * χt (a + m)‖ ^ 2 := by
      have hunion : Finset.Icc 1 r = Finset.Icc 1 (q ^ k) ∪ Finset.Icc (q ^ k + 1) (2 * q ^ k) := by
        ext a; simp only [Finset.mem_Icc, Finset.mem_union, r]; omega
      have hdisj : Disjoint (Finset.Icc 1 (q ^ k)) (Finset.Icc (q ^ k + 1) (2 * q ^ k)) := by
        rw [Finset.disjoint_left]; intro a h1 h2; rw [Finset.mem_Icc] at h1 h2; omega
      have hG₂_split : G₂ = G₁ ∪ (Finset.Icc (q ^ k + 1) (2 * q ^ k)).filter
          (fun a => GoodClass q k H a) := by
        dsimp only [G₂, G₁]; rw [hunion, Finset.filter_union]
      have hdisjG : Disjoint G₁ ((Finset.Icc (q ^ k + 1) (2 * q ^ k)).filter
          (fun a => GoodClass q k H a)) :=
        Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj
      rw [hG₂_split, Finset.sum_union hdisjG]
      have hshift : ∑ a ∈ (Finset.Icc (q ^ k + 1) (2 * q ^ k)).filter (fun a => GoodClass q k H a),
            (1 / (H : ℝ)) * ∑ H' ∈ Finset.Icc (H + 1) (2 * H),
              ‖∑ m ∈ Finset.Icc 1 H', chi2 m * χt (a + m)‖ ^ 2 =
          ∑ a ∈ G₁, (1 / (H : ℝ)) * ∑ H' ∈ Finset.Icc (H + 1) (2 * H),
              ‖∑ m ∈ Finset.Icc 1 H', chi2 m * χt (a + m)‖ ^ 2 := by
        symm
        refine Finset.sum_bij (fun a _ => a + q ^ k) ?_ ?_ ?_ ?_
        · intro a ha
          dsimp only
          rw [Finset.mem_filter, Finset.mem_Icc] at ha ⊢
          refine ⟨⟨by omega, by omega⟩, fun p hp m hm => ?_⟩
          have hpk : p ^ k ∣ q ^ k := pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hp) k
          intro hdvd
          have h1 : a + q ^ k + m = (a + m) + q ^ k := by ring
          rw [h1] at hdvd
          exact ha.2 p hp m hm ((Nat.dvd_add_left hpk).mp hdvd)
        · intro a₁ _ a₂ _ heq; dsimp only at heq; omega
        · intro b hb
          rw [Finset.mem_filter, Finset.mem_Icc] at hb
          refine ⟨b - q ^ k, ?_, by dsimp only; omega⟩
          rw [Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨by omega, by omega⟩, fun p hp m hm hdvd => ?_⟩
          have hpk : p ^ k ∣ q ^ k := pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hp) k
          have h1 : b + m = (b - q ^ k + m) + q ^ k := by omega
          exact hb.2 p hp m hm (h1 ▸ dvd_add hdvd hpk)
        · intro a ha
          dsimp only
          rw [Finset.mem_filter, Finset.mem_Icc] at ha
          congr 1
          refine Finset.sum_congr rfl fun H' hH' => ?_
          congr 2
          refine Finset.sum_congr rfl fun m hm => ?_
          rw [Finset.mem_Icc] at hH' hm
          congr 1
          symm
          have hmod : a + q ^ k + m ≡ a + m [MOD q ^ k] := by
            rw [show a + q ^ k + m = (a + m) + q ^ k by ring]
            exact Nat.ModEq.add_left (a + m) (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)
          exact mulTildeChi_periodic χ hk1 (by omega) (by omega) hmod
            (fun p hp => ha.2 p hp m (Finset.mem_Icc.mpr ⟨hm.1, by omega⟩))
      rw [hshift]
      ring
    rw [hG₂_eq] at hcb
    have hcb' : (1 / ((q ^ k : ℕ) : ℝ)) *
        ∑ a ∈ G₁, (1 / (H : ℝ)) * ∑ H' ∈ Finset.Icc (H + 1) (2 * H),
          ‖∑ m ∈ Finset.Icc 1 H', chi2 m * χt (a + m)‖ ^ 2 ≤ K' := by
      have hr_cast : (r : ℝ) = 2 * ((q ^ k : ℕ) : ℝ) := by dsimp only [r]; push_cast; ring
      rw [hr_cast] at hcb
      have h2_cancel : (1 / (2 * ((q ^ k : ℕ) : ℝ))) *
          (2 * ∑ a ∈ G₁, (1 / (H : ℝ)) * ∑ H' ∈ Finset.Icc (H + 1) (2 * H),
            ‖∑ m ∈ Finset.Icc 1 H', chi2 m * χt (a + m)‖ ^ 2) =
          (1 / ((q ^ k : ℕ) : ℝ)) *
            ∑ a ∈ G₁, (1 / (H : ℝ)) * ∑ H' ∈ Finset.Icc (H + 1) (2 * H),
              ‖∑ m ∈ Finset.Icc 1 H', chi2 m * χt (a + m)‖ ^ 2 := by
        ring
      rwa [h2_cancel] at hcb
    exact hnot_bound hcb'
  -- Step 4: Since `q = 1`, `h n = f n` for all `n ≥ 1`, giving both conclusions of Theorem 5.1.
  have hh_eq_f : ∀ n : ℕ, 1 ≤ n → h n = (f n : ℂ) := by
    intro n hn
    have hχ1 : χt n = 1 := by
      have hcop : Nat.Coprime n q := by rw [hq1]; exact Nat.coprime_one_right n
      dsimp only [χt]
      rw [mulTildeChi_eq_chi_of_coprime f χ hn hcop]
      subst hq1
      have : (n : ZMod 1) = 1 := Subsingleton.elim _ _
      rw [this, map_one]
    have := hfac n hn
    rwa [hχ1, one_mul] at this
  constructor
  · intro j hj
    have hc : ((f (2 ^ j) : ℤ) : ℂ) = ((-1 : ℤ) : ℂ) := by
      rw [← hh_eq_f (2 ^ j) (Nat.one_le_pow _ _ (by norm_num)), hh2_neg j hj]
      simp
    exact Int.cast_injective hc
  · refine hsumm_h.congr fun p => ?_
    split_ifs with hp
    · rw [hh_eq_f p hp.one_le, Complex.intCast_re]
    · rfl

end ErdosDiscrepancy.Impl.MultiplicativeSums
