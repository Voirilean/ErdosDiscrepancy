import Mathlib
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound.HalaszBound
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound.Renormalization

/-!
# MRT Lemma A.6: the summatory inclusion–exclusion bound

`∑_I (-1)^{#I} ∑_{n ≤ X} g_I(n) f(n) n^{-it}` is renormalised from `t` to the minimiser `t₁`
(Lemma A.7, `renormalization`) and then bounded by the Halász estimate at `t₁`
(`halaszSummatoryBound`).  The `2^J` renormalisation errors are absorbed using the growth of
`log Q_j` forced by condition A2 of `ValidIntervals`.
-/

noncomputable section

open scoped BigOperators Classical
open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.Defs

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound

/-- The statement of MRT Lemma A.6 (summatory form). -/
def LemmaA6Statement : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (η X₀ X M t₁ t : ℝ) (P Q : ℕ → ℝ) (J : ℕ) (f : ℕ → ℂ),
      ValidIntervals η X₀ P Q J →
      Real.sqrt X ≤ X₀ → X₀ ≤ X →
      IsCompletelyMultiplicative f →
      (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) →
      |t| ≤ X / 2 →
      |t - t₁| ≤ (Real.log X) ^ (1 / 16 : ℝ) →
      primeDist f t₁ X < (1 / 8 : ℝ) * Real.log (Real.log X) →
      0 ≤ M →
      (∀ u : ℝ, |u| ≤ X → M ≤ primeDist f u X) →
      (1 / X) * ‖∑ I ∈ (Finset.Icc 1 J).powerset,
          (-1 : ℂ) ^ I.card * subsetSummatory P Q I f t X‖ ≤
        C * (Real.exp (-(M / 2)) / (1 + |t - t₁|) +
          (Real.log X) ^ (-(1 / 16 : ℝ)))

namespace LemmaA6Aux

/-- Condition A2 forces `2^J ≪ (log X)^{3/80}`. -/
lemma two_pow_J_le {η X₀ X : ℝ} {P Q : ℕ → ℝ} {J : ℕ} (hV : ValidIntervals η X₀ P Q J)
    (hL : 1 ≤ Real.log X) (hlog : Real.log X₀ ≤ Real.log X) :
    (2 : ℝ) ^ J ≤ 32768 * (Real.log X) ^ (3 / 80 : ℝ) := by
  set L : ℝ := Real.log X with hLdef
  have hL0 : 0 < L := by linarith
  have hpow1 : 1 ≤ L ^ (3 / 80 : ℝ) := Real.one_le_rpow hL (by norm_num)
  have hsmall : ∀ n : ℕ, n ≤ 15 → (2 : ℝ) ^ n ≤ 32768 := by
    intro n hn
    have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn
    exact h.trans (by norm_num)
  rcases le_or_lt J 15 with hJ | hJ
  · calc (2 : ℝ) ^ J ≤ 32768 * 1 := by rw [mul_one]; exact hsmall J hJ
      _ ≤ 32768 * L ^ (3 / 80 : ℝ) := mul_le_mul_of_nonneg_left hpow1 (by norm_num)
  have hQ1 : 10 < Q 1 := hV.P_one_gt.trans (hV.P_lt_Q 1 le_rfl)
  have hQ10 : ∀ j : ℕ, 1 ≤ j → 10 < Q j := fun j hj =>
    lt_of_lt_of_le hQ1 (Q_mono hV le_rfl hj)
  have hgrow : ∀ k : ℕ, (10800 : ℝ) ^ k ≤ Real.log (Q (15 + k)) := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, Nat.add_zero, Real.le_log_iff_exp_le (by linarith [hQ10 15 (by norm_num)])]
      have h1 := Real.exp_one_lt_d9
      linarith [hQ10 15 (by norm_num)]
    | succ k ih =>
      have hj2 : 2 ≤ 15 + (k + 1) := by omega
      have hA := hV.A2 (15 + (k + 1)) hj2
      have hsub : 15 + (k + 1) - 1 = 15 + k := by omega
      rw [hsub] at hA
      set j : ℕ := 15 + (k + 1) with hj
      have hjR : (16 : ℝ) ≤ (j : ℝ) := by
        have : 16 ≤ j := by omega
        exact_mod_cast this
      have hPj : Q (15 + k) < P j := by
        have h := hV.Q_lt_next_P (15 + k) (by omega)
        rwa [show 15 + k + 1 = j by omega] at h
      have hPj10 : 10 < P j := (hQ10 (15 + k) (by omega)).trans hPj
      have hPQ : Real.log (P j) ≤ Real.log (Q j) :=
        Real.log_le_log (by linarith) (hV.P_lt_Q j (by omega)).le
      have hlogP : 0 ≤ Real.log (P j) := Real.log_nonneg (by linarith)
      have hlogj : 0 ≤ Real.log (j : ℝ) := Real.log_nonneg (by linarith)
      have hj2pos : (0 : ℝ) < (j : ℝ) ^ 2 := by
        have : (0 : ℝ) < (j : ℝ) := by linarith
        positivity
      have h1 : 8 * Real.log (Q (15 + k)) * (j : ℝ) ^ 2 ≤ η * Real.log (P j) := by
        have h2 : 8 * Real.log (Q (15 + k)) ≤ η / (j : ℝ) ^ 2 * Real.log (P j) := by
          linarith
        have h3 := mul_le_mul_of_nonneg_right h2 hj2pos.le
        refine h3.trans_eq ?_
        rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hj2pos.ne']
      have h4 : η * Real.log (P j) ≤ 1 / 6 * Real.log (P j) :=
        mul_le_mul_of_nonneg_right hV.eta_lt.le hlogP
      have h5 : (10800 : ℝ) ^ k ≤ Real.log (Q (15 + k)) := ih
      have h6 : 0 ≤ Real.log (Q (15 + k)) := le_trans (by positivity) h5
      have h7 : (256 : ℝ) ≤ (j : ℝ) ^ 2 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 16) hjR 2
        exact le_trans (by norm_num) this
      have h8 : 8 * Real.log (Q (15 + k)) * 256 ≤ 8 * Real.log (Q (15 + k)) * (j : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left h7 (by positivity)
      rw [pow_succ]
      linarith
  obtain ⟨k, hk⟩ : ∃ k, J = 15 + k := ⟨J - 15, by omega⟩
  have hQJ : Real.log (Q J) ≤ Real.sqrt L := by
    have h1 : Real.log (Q J) ≤ Real.sqrt (Real.log X₀) := by
      have h2 := Real.log_le_log (by linarith [hQ10 J (by omega)]) hV.Q_J_le
      rwa [Real.log_exp] at h2
    exact h1.trans (Real.sqrt_le_sqrt hlog)
  have h10800 : (10800 : ℝ) ^ k ≤ Real.sqrt L := by
    have h := hgrow k
    rw [← hk] at h
    exact h.trans hQJ
  have h2le : (2 : ℝ) ≤ (10800 : ℝ) ^ (3 / 40 : ℝ) := by
    have h0 : (0 : ℝ) ≤ (10800 : ℝ) ^ (3 / 40 : ℝ) := Real.rpow_nonneg (by norm_num) _
    refine (pow_le_pow_iff_left₀ (by norm_num) h0 (by norm_num : (40 : ℕ) ≠ 0)).1 ?_
    have e : ((10800 : ℝ) ^ (3 / 40 : ℝ)) ^ (40 : ℕ) = (10800 : ℝ) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast ((10800 : ℝ) ^ (3 / 40 : ℝ)) 40, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast (10800 : ℝ) 3]
      norm_num
    rw [e]
    norm_num
  have hk2 : (2 : ℝ) ^ k ≤ L ^ (3 / 80 : ℝ) := by
    have h1 : (2 : ℝ) ^ k ≤ ((10800 : ℝ) ^ (3 / 40 : ℝ)) ^ k :=
      pow_le_pow_left₀ (by norm_num) h2le k
    have h2 : ((10800 : ℝ) ^ (3 / 40 : ℝ)) ^ k = ((10800 : ℝ) ^ k) ^ (3 / 40 : ℝ) := by
      rw [← Real.rpow_natCast ((10800 : ℝ) ^ (3 / 40 : ℝ)) k, ← Real.rpow_mul (by norm_num),
        mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
    have h3 : ((10800 : ℝ) ^ k) ^ (3 / 40 : ℝ) ≤ (Real.sqrt L) ^ (3 / 40 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h10800 (by norm_num)
    have h4 : (Real.sqrt L) ^ (3 / 40 : ℝ) = L ^ (3 / 80 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL0.le]
      norm_num
    rw [h2] at h1
    exact h1.trans (h3.trans_eq h4)
  calc (2 : ℝ) ^ J = 2 ^ 15 * 2 ^ k := by rw [hk, pow_add]
    _ ≤ 32768 * L ^ (3 / 80 : ℝ) := by
        refine mul_le_mul (by norm_num) hk2 (by positivity) (by norm_num)

/-- The renormalisation factor has norm at most `1` and at most `2 / (1 + |t - t₁|)`. -/
lemma norm_factor_le {X t t₁ : ℝ} (hX : 0 < X) :
    ‖(X : ℂ) ^ (Complex.I * (t₁ - t)) / (1 + Complex.I * (t₁ - t))‖ ≤ 1 ∧
      ‖(X : ℂ) ^ (Complex.I * (t₁ - t)) / (1 + Complex.I * (t₁ - t))‖ ≤
        2 / (1 + |t - t₁|) := by
  have hnum : ‖(X : ℂ) ^ (Complex.I * (t₁ - t))‖ = 1 := by
    rw [Complex.norm_eq_abs, Complex.abs_cpow_eq_rpow_re_of_pos hX]
    have hre : (Complex.I * ((t₁ : ℂ) - (t : ℂ))).re = 0 := by simp [Complex.mul_re]
    rw [hre, Real.rpow_zero]
  set d : ℂ := 1 + Complex.I * ((t₁ : ℂ) - (t : ℂ)) with hd
  have h1 : 1 ≤ ‖d‖ := by
    have h : d.re ≤ ‖d‖ := by rw [Complex.norm_eq_abs]; exact Complex.re_le_abs d
    have hre : d.re = 1 := by simp [hd, Complex.mul_re]
    rwa [hre] at h
  have h2 : |t - t₁| ≤ ‖d‖ := by
    have h : |d.im| ≤ ‖d‖ := by rw [Complex.norm_eq_abs]; exact Complex.abs_im_le_abs d
    have him : d.im = t₁ - t := by simp [hd, Complex.mul_im]
    rwa [him, abs_sub_comm] at h
  have hd0 : 0 < ‖d‖ := by linarith
  have hx : 0 < 1 + |t - t₁| := by positivity
  rw [norm_div, hnum]
  refine ⟨?_, ?_⟩
  · rw [div_le_one hd0]; exact h1
  · rw [div_le_div_iff₀ hd0 hx]; linarith

end LemmaA6Aux

open LemmaA6Aux

/-- **MRT Lemma A.6**, summatory form. -/
theorem lemmaA6 : LemmaA6Statement := by
  obtain ⟨CR, hCR0, hR⟩ := renormalization
  obtain ⟨CE, hCE0, hE⟩ := halaszSummatoryBound
  refine ⟨32768 * CR + 2 * CE, by positivity, ?_⟩
  intro η X₀ X M t₁ t P Q J f hV hsX hX₀X hf hfb ht htt₁ hpd hM0 hM
  -- basic size facts
  have hQ1 : 10 < Q 1 := hV.P_one_gt.trans (hV.P_lt_Q 1 le_rfl)
  have hsqX₀ : 2 < Real.sqrt (Real.log X₀) := by
    have h1 : 10 < Real.exp (Real.sqrt (Real.log X₀)) := hQ1.trans_le hV.Q_one_le
    by_contra h
    have h2 : Real.exp (Real.sqrt (Real.log X₀)) ≤ Real.exp 2 :=
      Real.exp_le_exp.2 (not_lt.1 h)
    have h3 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have h4 := Real.exp_one_lt_d9
    have h5 : Real.exp 1 * Real.exp 1 ≤ 3 * 3 :=
      mul_le_mul (by linarith) (by linarith) (Real.exp_pos _).le (by norm_num)
    linarith
  have hlogX₀ : 4 < Real.log X₀ := by
    have h := (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 2)).1 hsqX₀
    exact lt_of_eq_of_lt (by norm_num) h
  have hX₀0 : 0 < X₀ := by
    have h0 : 0 ≤ X₀ := le_trans (Real.sqrt_nonneg X) hsX
    refine lt_of_le_of_ne h0 fun h => ?_
    rw [← h, Real.log_zero] at hlogX₀
    linarith
  have hX0 : 0 < X := lt_of_lt_of_le hX₀0 hX₀X
  set L : ℝ := Real.log X with hL
  have hlogle : Real.log X₀ ≤ L := Real.log_le_log hX₀0 hX₀X
  have hL4 : 4 < L := lt_of_lt_of_le hlogX₀ hlogle
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have h2L : 2 * L ≤ X := by
    have h1 := Real.pow_div_factorial_le_exp (x := L) hL0.le 2
    have h2 : Real.exp L = X := Real.exp_log hX0
    rw [h2] at h1
    norm_num [Nat.factorial] at h1
    have h3 : 4 * L ≤ L * L := mul_le_mul_of_nonneg_right hL4.le hL0.le
    rw [sq] at h1
    linarith
  have h16 : L ^ (1 / 16 : ℝ) ≤ L := by
    conv_rhs => rw [← Real.rpow_one L]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have ht₁ : |t₁| ≤ X / 2 + L ^ (1 / 16 : ℝ) := by
    have h1 : |t₁| ≤ |t| + |t - t₁| := by
      have h2 := abs_sub t (t - t₁)
      rwa [sub_sub_cancel] at h2
    linarith
  have ht₁X : |t₁| ≤ X := by linarith
  obtain ⟨ht₁lo, ht₁hi⟩ := abs_le.1 ht₁X
  -- the two pieces
  set c : ℂ := (X : ℂ) ^ (Complex.I * (t₁ - t)) / (1 + Complex.I * (t₁ - t)) with hc
  set S₁ : ℂ := ∑ I ∈ (Finset.Icc 1 J).powerset,
    (-1 : ℂ) ^ I.card * subsetSummatory P Q I f t₁ X with hS₁
  have hsplit : (∑ I ∈ (Finset.Icc 1 J).powerset,
        (-1 : ℂ) ^ I.card * subsetSummatory P Q I f t X) =
      (∑ I ∈ (Finset.Icc 1 J).powerset, (-1 : ℂ) ^ I.card *
        (subsetSummatory P Q I f t X - c * subsetSummatory P Q I f t₁ X)) + c * S₁ := by
    rw [hS₁, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun I _ => by ring
  have hE1 : ‖S₁‖ ≤ X * (CE * (Real.exp (-(M / 2)) + L ^ (-(1 / 16 : ℝ)))) := by
    have h := hE η X₀ X M t₁ P Q J f hV hsX hX₀X hf hfb ht₁ hpd hM0 hM
    rw [← hL, ← hS₁, one_div, inv_mul_le_iff₀ hX0] at h
    exact h
  have hR1 : ∀ I ∈ (Finset.Icc 1 J).powerset,
      ‖(-1 : ℂ) ^ I.card *
          (subsetSummatory P Q I f t X - c * subsetSummatory P Q I f t₁ X)‖ ≤
        CR * X * L ^ (-(1 / 10 : ℝ)) := by
    intro I hI
    have h := hR η X₀ X t₁ t P Q J f I hV hsX hX₀X hf hfb ht₁lo ht₁hi hpd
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
  -- absorb the `2^J`
  have h2J : (2 : ℝ) ^ J * L ^ (-(1 / 10 : ℝ)) ≤ 32768 * L ^ (-(1 / 16 : ℝ)) := by
    have h := two_pow_J_le (X := X) hV hL1 hlogle
    rw [← hL] at h
    have h1 := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hL0.le (-(1 / 10 : ℝ)))
    refine h1.trans_eq ?_
    rw [mul_assoc, ← Real.rpow_add hL0]
    norm_num
  obtain ⟨hc1, hc2⟩ := LemmaA6Aux.norm_factor_le (t := t) (t₁ := t₁) hX0
  rw [← hc] at hc1 hc2
  set e : ℝ := Real.exp (-(M / 2)) with he
  set ℓ : ℝ := L ^ (-(1 / 16 : ℝ)) with hℓ
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have hℓ0 : 0 ≤ ℓ := Real.rpow_nonneg hL0.le _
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
  rw [one_div, inv_mul_le_iff₀ hX0]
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

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound
