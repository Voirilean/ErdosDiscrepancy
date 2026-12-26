import Mathlib
import ErdosDiscrepancy.Specs.Statements

/-!
# Shared definitions for the Matomäki–Radziwiłł–Tao short-sum argument

This module collects the foundational objects used in the proof of the
logarithmically averaged Elliott conjecture following Matomäki–Radziwiłł–Tao,
*An averaged form of Chowla's conjecture* (`arXiv:1503.05121v3`), Definition 2.1,
Appendix A, and Matomäki–Radziwiłł, *Multiplicative functions in short intervals*
(`arXiv:1501.04585v4`), Section 2.
-/

noncomputable section

open scoped BigOperators Classical
open ErdosDiscrepancy.Specs.Statements

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.Defs

/-- The interval endpoints `P j = P_j` from MRT Definition 2.1, with `P 1 = P₁`
and for `j ≥ 2`
`P_j = exp (j ^ (4 * j) * (log Q₁) ^ (j - 1) * log P₁)`. -/
def mrtP (P₁ Q₁ : ℝ) (j : ℕ) : ℝ :=
  if j ≤ 1 then P₁
  else Real.exp ((j : ℝ) ^ (4 * j) * (Real.log Q₁) ^ (j - 1) * Real.log P₁)

/-- The interval endpoints `Q j = Q_j` from MRT Definition 2.1, with `Q 1 = Q₁`
and for `j ≥ 2`
`Q_j = exp (j ^ (4 * j + 2) * (log Q₁) ^ j)`. -/
def mrtQ (_P₁ Q₁ : ℝ) (j : ℕ) : ℝ :=
  if j ≤ 1 then Q₁
  else Real.exp ((j : ℝ) ^ (4 * j + 2) * (Real.log Q₁) ^ j)

@[simp] theorem mrtP_one (P₁ Q₁ : ℝ) : mrtP P₁ Q₁ 1 = P₁ := by
  simp [mrtP]

@[simp] theorem mrtQ_one (P₁ Q₁ : ℝ) : mrtQ P₁ Q₁ 1 = Q₁ := by
  simp [mrtQ]

theorem mrtP_of_two_le {P₁ Q₁ : ℝ} {j : ℕ} (hj : 2 ≤ j) :
    mrtP P₁ Q₁ j =
      Real.exp ((j : ℝ) ^ (4 * j) * (Real.log Q₁) ^ (j - 1) * Real.log P₁) := by
  simp [mrtP, show ¬ j ≤ 1 by omega]

theorem mrtQ_of_two_le {P₁ Q₁ : ℝ} {j : ℕ} (hj : 2 ≤ j) :
    mrtQ P₁ Q₁ j =
      Real.exp ((j : ℝ) ^ (4 * j + 2) * (Real.log Q₁) ^ j) := by
  simp [mrtQ, show ¬ j ≤ 1 by omega]

/-- The index cutoff `J`: the largest index `j ≥ 1` with
`Q_j ≤ exp (sqrt (log X₀))`.  The bound `⌈exp (sqrt (log X₀))⌉ + 1` is harmless
in all applications (where `Q_j > j` for `j ≥ 2`). -/
def mrtJ (P₁ Q₁ X₀ : ℝ) : ℕ := by
  classical
  exact Nat.findGreatest (fun j => mrtQ P₁ Q₁ j ≤ Real.exp (Real.sqrt (Real.log X₀)))
    (Nat.ceil (Real.exp (Real.sqrt (Real.log X₀))) + 1)

/-- `n` has a prime factor in every interval `[P j, Q j]` for `1 ≤ j ≤ J`
(MRT Definition 2.1: the set `S_{P₁,Q₁,X₀,X}`). -/
def HasTypicalFactors (P Q : ℕ → ℝ) (J n : ℕ) : Prop :=
  ∀ j ∈ Finset.Icc 1 J, ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ P j ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q j

/-- The number of distinct prime divisors of `n` lying in `[P, Q]`
(the factor `#{P_j ≤ p ≤ Q_j : p | m}` in the Ramaré identity). -/
def countPrimesIn (P Q : ℝ) (n : ℕ) : ℕ := by
  classical
  exact (n.primeFactors.filter fun p => P ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q).card

/-- The untwisted pretentious distance
`∑_{p ≤ X} (1 - Re (f p * p^{-it})) / p`. -/
def primeDist (f : ℕ → ℂ) (t X : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 2 ⌊X⌋₊).filter Nat.Prime,
    (1 - (f p * (p : ℂ) ^ (-(t : ℂ) * Complex.I)).re) / (p : ℝ)

/-- Dirichlet polynomial `∑_{X ≤ n ≤ 2X} f n / n^s`. -/
def dirPoly (f : ℕ → ℂ) (s : ℂ) (X : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊, f n / (n : ℂ) ^ s

/-- The typical-factorization Dirichlet polynomial
`∑_{X ≤ n ≤ 2X, n ∈ S} f n / n^s`. -/
def dirPolyTypical (P Q : ℕ → ℝ) (J : ℕ) (f : ℕ → ℂ) (s : ℂ) (X : ℝ) : ℂ := by
  classical
  exact ∑ n ∈ (Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊).filter (fun n => HasTypicalFactors P Q J n),
    f n / (n : ℂ) ^ s

/-- The interval-validity conditions of MRT Appendix A, equations (A.1) and (A.2),
together with the defining monotonicity and cutoff conditions for the sequence
`[P j, Q j]` and the largest admissible index `J`. -/
structure ValidIntervals (η X₀ : ℝ) (P Q : ℕ → ℝ) (J : ℕ) : Prop where
  eta_pos : 0 < η
  eta_lt : η < 1 / 6
  P_one_gt : 10 < P 1
  P_lt_Q : ∀ j : ℕ, 1 ≤ j → P j < Q j
  Q_lt_next_P : ∀ j : ℕ, 1 ≤ j → Q j < P (j + 1)
  J_one_le : 1 ≤ J
  Q_one_le : Q 1 ≤ Real.exp (Real.sqrt (Real.log X₀))
  Q_J_le : Q J ≤ Real.exp (Real.sqrt (Real.log X₀))
  J_greatest : ∀ j : ℕ, 1 ≤ j →
    Q j ≤ Real.exp (Real.sqrt (Real.log X₀)) → j ≤ J
  A1 : ∀ j : ℕ, 2 ≤ j →
    Real.log (Real.log (Q j)) / (Real.log (P (j - 1)) - 1) ≤ η / (4 * (j : ℝ) ^ 2)
  A2 : ∀ j : ℕ, 2 ≤ j →
    8 * Real.log (Q (j - 1)) + 16 * Real.log (j : ℝ) ≤
      (η / (j : ℝ) ^ 2) * Real.log (P j)

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.Defs

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.Defs

/-- Conjugation of an inverse Dirichlet character value is the character value. -/
theorem star_inv_apply {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (a : ZMod q) :
    starRingEnd ℂ (χ⁻¹ a) = χ a := by
  by_cases ha : IsUnit a
  · obtain ⟨u, rfl⟩ := ha
    have hinv : χ⁻¹ (u : ZMod q) = (χ (u : ZMod q))⁻¹ := by
      rw [MulChar.inv_apply, Ring.inverse_unit]
      have hmul : χ (((u⁻¹ : (ZMod q)ˣ) : ZMod q)) * χ (u : ZMod q) = 1 := by
        rw [← map_mul]
        simp
      have hne : χ (u : ZMod q) ≠ 0 := by
        intro h
        rw [h, mul_zero] at hmul
        exact zero_ne_one hmul
      exact eq_inv_of_mul_eq_one_left hmul
    have hz : ‖χ (u : ZMod q)‖ = 1 := DirichletCharacter.unit_norm_eq_one χ u
    calc
      starRingEnd ℂ (χ⁻¹ (u : ZMod q))
          = starRingEnd ℂ ((χ (u : ZMod q))⁻¹) := by rw [hinv]
      _ = starRingEnd ℂ (starRingEnd ℂ (χ (u : ZMod q))) := by
            rw [Complex.inv_eq_conj hz]
      _ = χ (u : ZMod q) := by simp
  · rw [MulChar.map_nonunit χ⁻¹ ha, MulChar.map_nonunit χ ha, map_zero]

theorem pretentiousDist_eq_primeDist_mul (g : ℕ → ℂ) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (t X : ℝ) :
    pretentiousDist g χ t X =
      primeDist (fun n => g n * starRingEnd ℂ (χ (n : ZMod q))) t X := rfl

theorem pretentiousDist_inv_eq_primeDist_mul (g : ℕ → ℂ) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (t X : ℝ) :
    pretentiousDist g χ⁻¹ t X =
      primeDist (fun n => g n * χ (n : ZMod q)) t X := by
  unfold pretentiousDist primeDist
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [star_inv_apply]

theorem isCompletelyMultiplicative_mul_dirichletChar (g : ℕ → ℂ) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (hg : IsCompletelyMultiplicative g) :
    IsCompletelyMultiplicative (fun n => g n * χ (n : ZMod q)) := by
  constructor
  · simp [hg.1]
  · intro m n hm hn
    change g (m * n) * χ ((m * n : ℕ) : ZMod q) =
      (g m * χ (m : ZMod q)) * (g n * χ (n : ZMod q))
    have hcast : ((m * n : ℕ) : ZMod q) = (m : ZMod q) * (n : ZMod q) := by
      push_cast
      rfl
    rw [hg.2 m n hm hn, hcast, map_mul]
    ring

theorem norm_mul_dirichletChar_le_one (g : ℕ → ℂ) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (hg : ∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ 1) :
    ∀ n : ℕ, 1 ≤ n → ‖g n * χ (n : ZMod q)‖ ≤ 1 := by
  intro n hn
  rw [norm_mul]
  have h1 := hg n hn
  have h2 := dirichletChar_norm_le_one χ (n : ZMod q)
  have h0 : 0 ≤ ‖χ (n : ZMod q)‖ := norm_nonneg _
  nlinarith

theorem hasTypicalFactors_mul_of_lt (P Q : ℕ → ℝ) (J d m : ℕ)
    (hd : 1 ≤ d) (hdP : (d : ℝ) < P 1)
    (hP : ∀ j ∈ Finset.Icc 1 J, P 1 ≤ P j) :
    HasTypicalFactors P Q J (d * m) ↔ HasTypicalFactors P Q J m := by
  constructor
  · intro H j hj
    obtain ⟨p, hp, hpdvd, hPj, hpQ⟩ := H j hj
    have hP1Pj : P 1 ≤ P j := hP j hj
    have hpn : ¬ p ∣ d := by
      intro hpd
      have hp_le_d : p ≤ d := Nat.le_of_dvd (by omega) hpd
      have hple : (p : ℝ) ≤ (d : ℝ) := by exact_mod_cast hp_le_d
      linarith
    have hpm : p ∣ m := by
      rcases (Nat.Prime.dvd_mul hp).mp hpdvd with h | h
      · exact absurd h hpn
      · exact h
    exact ⟨p, hp, hpm, hPj, hpQ⟩
  · intro H j hj
    obtain ⟨p, hp, hpm, hPj, hpQ⟩ := H j hj
    exact ⟨p, hp, dvd_mul_of_dvd_right hpm d, hPj, hpQ⟩

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.Defs

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.Defs

theorem pow_four_le_pred_pow (j : ℕ) (hj : 3 ≤ j) :
    (j : ℝ) ^ 4 ≤ ((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1)) := by
  have hj1 : 1 ≤ j := by omega
  have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
    rw [Nat.cast_sub hj1]
    simp
  have hk : (2 : ℝ) ≤ (j : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    linarith
  have hquad : (j : ℝ) ≤ ((j - 1 : ℕ) : ℝ) ^ 2 := by
    rw [hcast]
    nlinarith [sq_nonneg ((j : ℝ) - 2), hk]
  have hpow : (j : ℝ) ^ 4 ≤ (((j - 1 : ℕ) : ℝ) ^ 2) ^ 4 := by
    exact pow_le_pow_left₀ (by positivity) hquad 4
  have h8 : (((j - 1 : ℕ) : ℝ) ^ 2) ^ 4 = ((j - 1 : ℕ) : ℝ) ^ 8 := by
    rw [← pow_mul]
  have hbase : (1 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := by
    rw [hcast]
    have : (2 : ℝ) ≤ (j : ℝ) - 1 := hk
    linarith
  have hexp : 8 ≤ 4 * (j - 1) := by omega
  have hmono : ((j - 1 : ℕ) : ℝ) ^ 8 ≤ ((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1)) :=
    pow_le_pow_right₀ hbase hexp
  exact hpow.trans (h8 ▸ hmono)

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.Defs

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.Defs

set_option maxHeartbeats 3000000 in
theorem mrt_intervals_valid :
    ∀ η : ℝ, 0 < η → η < 1 / 6 →
      ∃ P₀ : ℝ, 10 < P₀ ∧
        ∀ (P₁ Q₁ X₀ : ℝ),
          P₀ ≤ P₁ → (Real.log Q₁) ^ (40 / η) ≤ P₁ → P₁ < Q₁ →
          Q₁ ≤ Real.exp (Real.sqrt (Real.log X₀)) →
          ValidIntervals η X₀ (mrtP P₁ Q₁) (mrtQ P₁ Q₁) (mrtJ P₁ Q₁ X₀) := by
  intro η hη0 hη6
  have hP0gt : (10 : ℝ) < Real.exp (Real.exp 100) := by
    have h1 : (100 : ℝ) + 1 ≤ Real.exp 100 := Real.add_one_le_exp 100
    have h2 : (1 : ℝ) + Real.exp 100 ≤ Real.exp (Real.exp 100) := by
      have := Real.add_one_le_exp (Real.exp 100)
      linarith
    linarith
  refine ⟨Real.exp (Real.exp 100), hP0gt, ?_⟩
  intro P₁ Q₁ X₀ hP₀ hPow hPQ hQexp
  set P : ℕ → ℝ := mrtP P₁ Q₁ with hPdef
  set Q : ℕ → ℝ := mrtQ P₁ Q₁ with hQdef
  set J : ℕ := mrtJ P₁ Q₁ X₀ with hJdef
  have hP1_gt10 : 10 < P₁ := lt_of_lt_of_le hP0gt hP₀
  have hP1pos : 0 < P₁ := by linarith
  have hQ1pos : 0 < Q₁ := by linarith
  have hP1gt1 : 1 < P₁ := by linarith
  have hQ1gt1 : 1 < Q₁ := by linarith
  have hLpos : 0 < Real.log Q₁ := Real.log_pos hQ1gt1
  have hApos : 0 < Real.log P₁ := Real.log_pos hP1gt1
  have hA_lt_L : Real.log P₁ < Real.log Q₁ := Real.log_lt_log hP1pos hPQ
  have hA_ge : Real.exp 100 ≤ Real.log P₁ := by
    have := Real.log_le_log (Real.exp_pos (Real.exp 100)) hP₀
    simpa [Real.log_exp] using this
  have hexp100_gt1 : (1 : ℝ) < Real.exp 100 := by
    have := Real.add_one_le_exp 100
    linarith
  have hL_gt_exp100 : Real.exp 100 < Real.log Q₁ := lt_of_le_of_lt hA_ge hA_lt_L
  have hL_gt_one : 1 < Real.log Q₁ := by linarith
  have hL_ge1 : (1 : ℝ) ≤ Real.log Q₁ := le_of_lt hL_gt_one
  have hA_gt1 : 1 < Real.log P₁ := by linarith
  have hlogL_ge : 100 ≤ Real.log (Real.log Q₁) := by
    have := Real.log_le_log (Real.exp_pos 100) hL_gt_exp100.le
    simpa [Real.log_exp] using this
  have hηA : 40 * Real.log (Real.log Q₁) ≤ η * Real.log P₁ := by
    have hlogpow : (40 / η) * Real.log (Real.log Q₁) ≤ Real.log P₁ := by
      have := Real.log_le_log (Real.rpow_pos_of_pos hLpos (40 / η)) hPow
      rwa [Real.log_rpow hLpos] at this
    have hmul := mul_le_mul_of_nonneg_left hlogpow hη0.le
    have hcalc : η * ((40 / η) * Real.log (Real.log Q₁)) =
        40 * Real.log (Real.log Q₁) := by
      field_simp [hη0.ne']
    rwa [hcalc] at hmul
  have hηA_4000 : 4000 ≤ η * Real.log P₁ := by nlinarith [hηA, hlogL_ge]
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at this
    exact this
  have hP1_eq : P 1 = P₁ := by rw [hPdef, mrtP_one]
  have hQ1_eq : Q 1 = Q₁ := by rw [hQdef, mrtQ_one]

  -- basic positivity and interval monotonicity
  have hP_lt_Q : ∀ j : ℕ, 1 ≤ j → P j < Q j := by
    intro j hj
    rcases eq_or_lt_of_le hj with rfl | hj2
    · rw [hP1_eq, hQ1_eq]
      exact hPQ
    · rw [hPdef, hQdef, mrtP_of_two_le hj2, mrtQ_of_two_le hj2]
      apply Real.exp_lt_exp.mpr
      have hxpos : 0 < (j : ℝ) := by positivity
      have hx2 : (1 : ℝ) ≤ (j : ℝ) ^ 2 := by
        have : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
        nlinarith
      have hA_lt : Real.log P₁ < (j : ℝ) ^ 2 * Real.log Q₁ := by nlinarith
      have hxpow : 0 < (j : ℝ) ^ (4 * j) := pow_pos hxpos _
      have hLpow : 0 < (Real.log Q₁) ^ (j - 1) := pow_pos hLpos _
      have hLpowj : Real.log Q₁ ^ j = (Real.log Q₁) ^ (j - 1) * Real.log Q₁ := by
        conv_lhs => rw [show j = (j - 1) + 1 by omega]
        rw [pow_succ]
      have hxpow2 : (j : ℝ) ^ (4 * j + 2) = (j : ℝ) ^ (4 * j) * (j : ℝ) ^ 2 := by
        rw [pow_add]
      rw [hLpowj, hxpow2]
      have hCpos : 0 < (j : ℝ) ^ (4 * j) * (Real.log Q₁) ^ (j - 1) :=
        mul_pos hxpow hLpow
      have hmain : (j : ℝ) ^ (4 * j) * (Real.log Q₁) ^ (j - 1) * Real.log P₁ <
          ((j : ℝ) ^ (4 * j) * (j : ℝ) ^ 2) *
            ((Real.log Q₁) ^ (j - 1) * Real.log Q₁) := by
        calc
          (j : ℝ) ^ (4 * j) * (Real.log Q₁) ^ (j - 1) * Real.log P₁
              = ((j : ℝ) ^ (4 * j) * (Real.log Q₁) ^ (j - 1)) * Real.log P₁ := by ring
          _ < ((j : ℝ) ^ (4 * j) * (Real.log Q₁) ^ (j - 1)) *
                ((j : ℝ) ^ 2 * Real.log Q₁) := mul_lt_mul_of_pos_left hA_lt hCpos
          _ = ((j : ℝ) ^ (4 * j) * (j : ℝ) ^ 2) *
                ((Real.log Q₁) ^ (j - 1) * Real.log Q₁) := by ring
      exact hmain

  have hQ_lt_next_P : ∀ j : ℕ, 1 ≤ j → Q j < P (j + 1) := by
    intro j hj
    rcases eq_or_lt_of_le hj with rfl | hj2
    · rw [hQ1_eq]
      have hP2 : P 2 = Real.exp (256 * Real.log Q₁ * Real.log P₁) := by
        rw [hPdef, mrtP_of_two_le (by norm_num : 2 ≤ 2)]
        congr 1
        norm_num
      rw [hP2]
      have hA256 : (1 : ℝ) < 256 * Real.log P₁ := by nlinarith
      have hL_lt : Real.log Q₁ < 256 * Real.log Q₁ * Real.log P₁ := by
        calc
          Real.log Q₁ = Real.log Q₁ * 1 := by ring
          _ < Real.log Q₁ * (256 * Real.log P₁) := mul_lt_mul_of_pos_left hA256 hLpos
          _ = 256 * Real.log Q₁ * Real.log P₁ := by ring
      calc
        Q₁ = Real.exp (Real.log Q₁) := (Real.exp_log hQ1pos).symm
        _ < Real.exp (256 * Real.log Q₁ * Real.log P₁) := Real.exp_lt_exp.mpr hL_lt
    · have hj2' : 2 ≤ j := hj2
      rw [hQdef, mrtQ_of_two_le hj2']
      have hPj1 : P (j + 1) =
          Real.exp ((((j + 1 : ℕ) : ℝ) ^ (4 * (j + 1))) *
            (Real.log Q₁) ^ j * Real.log P₁) := by
        rw [hPdef, mrtP_of_two_le (by omega : 2 ≤ j + 1)]
        congr 1
      rw [hPj1]
      apply Real.exp_lt_exp.mpr
      have hxnonneg : 0 ≤ (j : ℝ) := by positivity
      have hxy : (j : ℝ) < ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self j
      have hlt1 : (j : ℝ) ^ (4 * j + 2) < (((j + 1 : ℕ) : ℝ)) ^ (4 * j + 2) :=
        pow_lt_pow_left₀ hxy hxnonneg (by omega)
      have hy1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by
        have : (2 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ j + 1)
        linarith
      have hexp_le : 4 * j + 2 ≤ 4 * (j + 1) := by omega
      have hle2 : (((j + 1 : ℕ) : ℝ)) ^ (4 * j + 2) ≤
          (((j + 1 : ℕ) : ℝ)) ^ (4 * (j + 1)) :=
        pow_le_pow_right₀ hy1 hexp_le
      have hlt : (j : ℝ) ^ (4 * j + 2) < (((j + 1 : ℕ) : ℝ)) ^ (4 * (j + 1)) :=
        lt_of_lt_of_le hlt1 hle2
      have hypos : 0 < (((j + 1 : ℕ) : ℝ)) ^ (4 * (j + 1)) := by positivity
      have hLpowpos : 0 < (Real.log Q₁) ^ j := pow_pos hLpos j
      have hltA : (((j + 1 : ℕ) : ℝ)) ^ (4 * (j + 1)) <
          (((j + 1 : ℕ) : ℝ)) ^ (4 * (j + 1)) * Real.log P₁ := by
        calc
          (((j + 1 : ℕ) : ℝ)) ^ (4 * (j + 1))
              = (((j + 1 : ℕ) : ℝ)) ^ (4 * (j + 1)) * 1 := by ring
          _ < (((j + 1 : ℕ) : ℝ)) ^ (4 * (j + 1)) * Real.log P₁ :=
              mul_lt_mul_of_pos_left hA_gt1 hypos
      have hfinal : (j : ℝ) ^ (4 * j + 2) <
          (((j + 1 : ℕ) : ℝ)) ^ (4 * (j + 1)) * Real.log P₁ :=
        lt_trans hlt hltA
      calc
        (j : ℝ) ^ (4 * j + 2) * (Real.log Q₁) ^ j <
            ((((j + 1 : ℕ) : ℝ)) ^ (4 * (j + 1)) * Real.log P₁) *
              (Real.log Q₁) ^ j := mul_lt_mul_of_pos_right hfinal hLpowpos
        _ = (((j + 1 : ℕ) : ℝ)) ^ (4 * (j + 1)) * (Real.log Q₁) ^ j *
              Real.log P₁ := by ring

  let E : ℝ := Real.exp (Real.sqrt (Real.log X₀))
  have hQ1_le_E : Q 1 ≤ E := by rw [hQ1_eq]; exact hQexp
  have hEpos : 0 < E := Real.exp_pos _
  have hB_ge1 : 1 ≤ Nat.ceil E + 1 := by omega
  have hpred1 : mrtQ P₁ Q₁ 1 ≤ E := by rw [mrtQ_one]; exact hQexp

  have hQ_gt_j : ∀ j : ℕ, 2 ≤ j → (j : ℝ) < Q j := by
    intro j hj
    rw [hQdef, mrtQ_of_two_le hj]
    have hx1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 1 ≤ j)
    have hLpow : (1 : ℝ) ≤ (Real.log Q₁) ^ j := one_le_pow₀ hL_ge1
    have hpow1 : (j : ℝ) ^ 1 ≤ (j : ℝ) ^ (4 * j + 2) :=
      pow_le_pow_right₀ hx1 (by omega)
    have hpow_ge : (j : ℝ) ≤ (j : ℝ) ^ (4 * j + 2) := by simpa using hpow1
    have hpow_nonneg : 0 ≤ (j : ℝ) ^ (4 * j + 2) := by positivity
    have hmul_ge : (j : ℝ) ≤ (j : ℝ) ^ (4 * j + 2) * (Real.log Q₁) ^ j := by
      calc
        (j : ℝ) ≤ (j : ℝ) ^ (4 * j + 2) := hpow_ge
        _ = (j : ℝ) ^ (4 * j + 2) * 1 := by ring
        _ ≤ (j : ℝ) ^ (4 * j + 2) * (Real.log Q₁) ^ j :=
          mul_le_mul_of_nonneg_left hLpow hpow_nonneg
    have hexp := Real.add_one_le_exp (j : ℝ)
    calc
      (j : ℝ) < Real.exp (j : ℝ) := by linarith
      _ ≤ Real.exp ((j : ℝ) ^ (4 * j + 2) * (Real.log Q₁) ^ j) :=
        Real.exp_le_exp.mpr hmul_ge

  have hJ_eq : J = Nat.findGreatest (fun j => mrtQ P₁ Q₁ j ≤ E) (Nat.ceil E + 1) := by
    rw [hJdef, mrtJ]
  have hQ_J_le : Q J ≤ E := by
    have hJp : mrtQ P₁ Q₁ J ≤ E := by
      rw [hJ_eq]
      exact Nat.findGreatest_spec (P := fun j => mrtQ P₁ Q₁ j ≤ E) (m := 1) (n := Nat.ceil E + 1) hB_ge1 hpred1
    rwa [hQdef]
  have hJ_one_le : 1 ≤ J := by
    rw [hJ_eq]
    exact Nat.le_findGreatest (m := 1) (n := Nat.ceil E + 1) hB_ge1 hpred1
  have hJ_greatest : ∀ j : ℕ, 1 ≤ j → Q j ≤ E → j ≤ J := by
    intro j hj1 hjE
    have hjE' : mrtQ P₁ Q₁ j ≤ E := by rwa [hQdef] at hjE
    have hjB : j ≤ Nat.ceil E + 1 := by
      by_contra hgt
      push_neg at hgt
      have hj2 : 2 ≤ j := by omega
      have hQgt := hQ_gt_j j hj2
      have hEle : E ≤ ((Nat.ceil E : ℕ) : ℝ) := Nat.le_ceil E
      have hceil : ((Nat.ceil E : ℕ) : ℝ) + 1 ≤ (j : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil E + 1 ≤ j)
      linarith
    rw [hJ_eq]
    exact Nat.le_findGreatest (m := j) (n := Nat.ceil E + 1) hjB hjE'

  -- (A.1)
  have hA1 : ∀ j : ℕ, 2 ≤ j →
      Real.log (Real.log (Q j)) / (Real.log (P (j - 1)) - 1) ≤
        η / (4 * (j : ℝ) ^ 2) := by
    intro j hj
    by_cases h2 : j = 2
    · subst j
      have hQ2 : Q 2 = Real.exp (1024 * (Real.log Q₁) ^ 2) := by
        rw [hQdef, mrtQ_of_two_le (by norm_num : 2 ≤ 2)]
        congr 1
        norm_num
      have hPprev : P (2 - 1) = P₁ := by
        rw [show 2 - 1 = 1 by decide, hP1_eq]
      have hden_pos : 0 < Real.log P₁ - 1 := by linarith
      have hlog : Real.log (1024 * (Real.log Q₁) ^ 2) =
          10 * Real.log 2 + 2 * Real.log (Real.log Q₁) := by
        have hL2pos : 0 < (Real.log Q₁) ^ 2 := pow_pos hLpos 2
        rw [Real.log_mul (by norm_num) (ne_of_gt hL2pos), Real.log_pow]
        have h1024 : (1024 : ℝ) = 2 ^ 10 := by norm_num
        rw [h1024, Real.log_pow]
        norm_num
      have htarget : 10 * Real.log 2 + 2 * Real.log (Real.log Q₁) ≤
          (η / (4 * (2 : ℝ) ^ 2)) * (Real.log P₁ - 1) := by
        have hmain : 8 * Real.log (Real.log Q₁) ≥ 160 * Real.log 2 + η := by
          nlinarith [hlogL_ge, hlog2_le1, hη6]
        nlinarith [hηA, hmain, hη6]
      have hQ2log : Real.log (Real.log (Q 2)) =
          10 * Real.log 2 + 2 * Real.log (Real.log Q₁) := by
        rw [hQ2, Real.log_exp]
        exact hlog
      rw [hQ2log, hPprev]
      have hcoef : (4 : ℝ) * (2 : ℝ) ^ 2 = 16 := by norm_num
      rw [div_le_iff₀ hden_pos]
      have := htarget
      norm_num at this ⊢
      linarith
    · have hj3 : 3 ≤ j := by omega
      have hPprev_eq : P (j - 1) =
          Real.exp ((((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1))) *
            (Real.log Q₁) ^ (j - 2) * Real.log P₁) := by
        rw [hPdef, mrtP_of_two_le (by omega : 2 ≤ j - 1)]
        congr 1
      have hQj_eq : Q j = Real.exp (((j : ℝ) ^ (4 * j + 2)) * (Real.log Q₁) ^ j) := by
        rw [hQdef, mrtQ_of_two_le (by omega : 2 ≤ j)]
      have hlogQj : Real.log (Q j) = (j : ℝ) ^ (4 * j + 2) * (Real.log Q₁) ^ j := by
        rw [hQj_eq, Real.log_exp]
      have hlogPprev : Real.log (P (j - 1)) =
          (((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1))) * (Real.log Q₁) ^ (j - 2) *
            Real.log P₁ := by
        rw [hPprev_eq, Real.log_exp]
      have hloglogQ_le : Real.log (Real.log (Q j)) ≤
          (4 * (j : ℝ) + 2) * (j : ℝ) + (j : ℝ) * Real.log (Real.log Q₁) := by
        rw [hlogQj]
        have hbase_pos : 0 < (j : ℝ) ^ (4 * j + 2) := by positivity
        have hLpow_pos : 0 < (Real.log Q₁) ^ j := pow_pos hLpos j
        rw [Real.log_mul (ne_of_gt hbase_pos) (ne_of_gt hLpow_pos), Real.log_pow,
          Real.log_pow]
        have hcoeff : (((4 * j + 2 : ℕ)) : ℝ) = 4 * (j : ℝ) + 2 := by push_cast; ring
        rw [hcoeff]
        have hjpos : (0 : ℝ) < (j : ℝ) := by positivity
        have hlogj_le : Real.log (j : ℝ) ≤ (j : ℝ) := by
          have := Real.log_le_sub_one_of_pos hjpos
          have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 1 ≤ j)
          linarith
        nlinarith [mul_le_mul_of_nonneg_left hlogj_le
          (by positivity : 0 ≤ 4 * (j : ℝ) + 2)]
      have hLpow_ge1 : (1 : ℝ) ≤ (Real.log Q₁) ^ (j - 2) := one_le_pow₀ hL_ge1
      have hPprevpow : (j : ℝ) ^ 4 ≤ ((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1)) :=
        pow_four_le_pred_pow j hj3
      have hden_lower : 40 * (j : ℝ) ^ 4 * Real.log (Real.log Q₁) ≤
          η * (Real.log (P (j - 1)) - 1) := by
        have hbase_pos : 0 < ((j - 1 : ℕ) : ℝ) := by
          have : 0 < j - 1 := by omega
          exact_mod_cast this
        have hPbig_pos : 0 < ((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1)) := pow_pos hbase_pos _
        have hLpow_pos : 0 < (Real.log Q₁) ^ (j - 2) := pow_pos hLpos _
        have hPpow_L : 2 * (j : ℝ) ^ 4 ≤
            ((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1)) * (Real.log Q₁) ^ (j - 2) := by
          have hLge2 : (2 : ℝ) ≤ (Real.log Q₁) ^ (j - 2) := by
            have hLge2' : (2 : ℝ) ≤ Real.log Q₁ := by
              have h_exp100 : (101 : ℝ) ≤ Real.exp 100 := by
                have := Real.add_one_le_exp 100
                linarith
              linarith
            have hLpow_ge_L : Real.log Q₁ ≤ (Real.log Q₁) ^ (j - 2) := by
              have h1 : (Real.log Q₁) ^ 1 ≤ (Real.log Q₁) ^ (j - 2) :=
                pow_le_pow_right₀ hL_ge1 (by omega : 1 ≤ j - 2)
              simpa using h1
            exact hLge2'.trans hLpow_ge_L
          nlinarith [hPprevpow, hLge2, hPbig_pos]
        have hmul := mul_le_mul hPpow_L hηA (by linarith [hlogL_ge] : 0 ≤ 40 * Real.log (Real.log Q₁))
          (by positivity : 0 ≤ ((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1)) *
            (Real.log Q₁) ^ (j - 2))
        have hprod_ge : 80 * (j : ℝ) ^ 4 * Real.log (Real.log Q₁) ≤
            η * ((((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1))) *
              (Real.log Q₁) ^ (j - 2) * Real.log P₁) := by
          calc
            80 * (j : ℝ) ^ 4 * Real.log (Real.log Q₁)
                = (2 * (j : ℝ) ^ 4) * (40 * Real.log (Real.log Q₁)) := by ring
            _ ≤ (((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1)) * (Real.log Q₁) ^ (j - 2)) *
                  (η * Real.log P₁) := hmul
            _ = η * ((((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1))) *
                  (Real.log Q₁) ^ (j - 2) * Real.log P₁) := by ring
        have hηpos := hη0
        rw [hlogPprev]
        have hj1R : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 1 ≤ j)
        have hj4_ge1 : (1 : ℝ) ≤ (j : ℝ) ^ 4 := one_le_pow₀ hj1R
        have hη_le : η ≤ 40 * (j : ℝ) ^ 4 * Real.log (Real.log Q₁) := by
          have h40 : 40 * (j : ℝ) ^ 4 * Real.log (Real.log Q₁) ≥ 40 * 1 * 100 := by
            gcongr
          nlinarith [hη6, h40]
        have hXeq : η * ((((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1))) *
              (Real.log Q₁) ^ (j - 2) * Real.log P₁ - 1) =
            η * ((((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1))) *
              (Real.log Q₁) ^ (j - 2) * Real.log P₁) - η := by ring
        rw [hXeq]
        linarith [hprod_ge, hη_le]
      have hjpos : (0 : ℝ) < (j : ℝ) := by positivity
      have hj4pos : 0 < (j : ℝ) ^ 4 := pow_pos hjpos 4
      have hpoly : 4 * (j : ℝ) ^ 2 *
          ((4 * (j : ℝ) + 2) * (j : ℝ) + (j : ℝ) * Real.log (Real.log Q₁)) ≤
          24 * (j : ℝ) ^ 4 + 4 * (j : ℝ) ^ 4 * Real.log (Real.log Q₁) := by
        have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 1 ≤ j)
        have h4j : 4 * (j : ℝ) + 2 ≤ 6 * (j : ℝ) := by nlinarith
        have hterm1 : 4 * (j : ℝ) ^ 2 * ((4 * (j : ℝ) + 2) * (j : ℝ)) ≤
            24 * (j : ℝ) ^ 4 := by
          have hcoef_nonneg : 0 ≤ 4 * (j : ℝ) ^ 2 * (j : ℝ) := by positivity
          calc
            4 * (j : ℝ) ^ 2 * ((4 * (j : ℝ) + 2) * (j : ℝ))
                = (4 * (j : ℝ) ^ 2 * (j : ℝ)) * (4 * (j : ℝ) + 2) := by ring
            _ ≤ (4 * (j : ℝ) ^ 2 * (j : ℝ)) * (6 * (j : ℝ)) :=
                mul_le_mul_of_nonneg_left h4j hcoef_nonneg
            _ = 24 * (j : ℝ) ^ 4 := by ring
        have hj3le : (j : ℝ) ^ 3 ≤ (j : ℝ) ^ 4 :=
          pow_le_pow_right₀ hj1 (by norm_num : 3 ≤ 4)
        have hterm2 : 4 * (j : ℝ) ^ 2 * ((j : ℝ) * Real.log (Real.log Q₁)) ≤
            4 * (j : ℝ) ^ 4 * Real.log (Real.log Q₁) := by
          have hlogL_nonneg : 0 ≤ Real.log (Real.log Q₁) := by linarith [hlogL_ge]
          calc
            4 * (j : ℝ) ^ 2 * ((j : ℝ) * Real.log (Real.log Q₁))
                = (4 * (j : ℝ) ^ 3) * Real.log (Real.log Q₁) := by ring
            _ ≤ (4 * (j : ℝ) ^ 4) * Real.log (Real.log Q₁) := by
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hj3le (by norm_num)) hlogL_nonneg
        calc
          4 * (j : ℝ) ^ 2 *
              ((4 * (j : ℝ) + 2) * (j : ℝ) + (j : ℝ) * Real.log (Real.log Q₁))
              = 4 * (j : ℝ) ^ 2 * ((4 * (j : ℝ) + 2) * (j : ℝ)) +
                4 * (j : ℝ) ^ 2 * ((j : ℝ) * Real.log (Real.log Q₁)) := by ring
          _ ≤ 24 * (j : ℝ) ^ 4 + 4 * (j : ℝ) ^ 4 * Real.log (Real.log Q₁) :=
              add_le_add hterm1 hterm2
      have hcompare : 24 * (j : ℝ) ^ 4 + 4 * (j : ℝ) ^ 4 * Real.log (Real.log Q₁) ≤
          40 * (j : ℝ) ^ 4 * Real.log (Real.log Q₁) := by
        have hmul_le : 24 + 4 * Real.log (Real.log Q₁) ≤ 40 * Real.log (Real.log Q₁) := by
          linarith [hlogL_ge]
        calc
          24 * (j : ℝ) ^ 4 + 4 * (j : ℝ) ^ 4 * Real.log (Real.log Q₁)
              = (j : ℝ) ^ 4 * (24 + 4 * Real.log (Real.log Q₁)) := by ring
          _ ≤ (j : ℝ) ^ 4 * (40 * Real.log (Real.log Q₁)) :=
              mul_le_mul_of_nonneg_left hmul_le (le_of_lt hj4pos)
          _ = 40 * (j : ℝ) ^ 4 * Real.log (Real.log Q₁) := by ring
      have hN_le := hloglogQ_le
      have hfac : 4 * (j : ℝ) ^ 2 * Real.log (Real.log (Q j)) ≤
          4 * (j : ℝ) ^ 2 * ((4 * (j : ℝ) + 2) * (j : ℝ) +
            (j : ℝ) * Real.log (Real.log Q₁)) :=
        mul_le_mul_of_nonneg_left hN_le (by positivity)
      have hstr : 4 * (j : ℝ) ^ 2 * Real.log (Real.log (Q j)) ≤
          η * (Real.log (P (j - 1)) - 1) :=
        (hfac.trans hpoly).trans (hcompare.trans hden_lower)
      have hDpos : 0 < Real.log (P (j - 1)) - 1 := by
        rw [hlogPprev]
        have hbig : 1 < (((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1))) *
            (Real.log Q₁) ^ (j - 2) * Real.log P₁ := by
          have hbase1 : (1 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := by
            have : (2 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := by
              exact_mod_cast (by omega : 2 ≤ j - 1)
            linarith
          have hpow1 : (1 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1)) :=
            one_le_pow₀ hbase1
          have hprod : (1 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1)) *
              (Real.log Q₁) ^ (j - 2) :=
            one_le_mul_of_one_le_of_one_le hpow1 hLpow_ge1
          have hprodpos : 0 < ((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1)) *
              (Real.log Q₁) ^ (j - 2) := lt_of_lt_of_le zero_lt_one hprod
          have hPA : (((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1)) *
              (Real.log Q₁) ^ (j - 2)) * 1 <
              (((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1)) *
              (Real.log Q₁) ^ (j - 2)) * Real.log P₁ :=
            mul_lt_mul_of_pos_left hA_gt1 hprodpos
          calc
            (1 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1)) *
                (Real.log Q₁) ^ (j - 2) := hprod
            _ = (((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1)) *
                (Real.log Q₁) ^ (j - 2)) * 1 := by ring
            _ < (((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1)) *
                (Real.log Q₁) ^ (j - 2)) * Real.log P₁ := hPA
        exact sub_pos.mpr hbig
      have hcoefpos : 0 < 4 * (j : ℝ) ^ 2 := by positivity
      rw [div_le_div_iff₀ hDpos hcoefpos]
      rw [mul_comm (Real.log (Real.log (Q j))) (4 * (j : ℝ) ^ 2)]
      exact hstr

  -- (A.2)
  have hA2 : ∀ j : ℕ, 2 ≤ j →
      8 * Real.log (Q (j - 1)) + 16 * Real.log (j : ℝ) ≤
        (η / (j : ℝ) ^ 2) * Real.log (P j) := by
    intro j hj
    by_cases h2 : j = 2
    · subst j
      have hlogQ1 : Real.log (Q (2 - 1)) = Real.log Q₁ := by
        norm_num
        rw [hQ1_eq]
      have hlogP2 : Real.log (P 2) = 256 * Real.log Q₁ * Real.log P₁ := by
        rw [hPdef, mrtP_of_two_le (by norm_num : 2 ≤ 2), Real.log_exp]
        norm_num
      rw [hlogQ1, hlogP2]
      have hLge1 : (1 : ℝ) ≤ Real.log Q₁ := hL_ge1
      have hlhs : 8 * Real.log Q₁ + 16 * Real.log 2 ≤ 24 * Real.log Q₁ := by
        nlinarith [hlog2_le1, hLge1]
      have hrhs : 256000 * Real.log Q₁ ≤
          (η / (2 : ℝ) ^ 2) * (256 * Real.log Q₁ * Real.log P₁) := by
        have : (η / (2 : ℝ) ^ 2) * (256 * Real.log Q₁ * Real.log P₁) =
            64 * Real.log Q₁ * (η * Real.log P₁) := by ring
        rw [this]
        calc
          256000 * Real.log Q₁ = 64 * Real.log Q₁ * 4000 := by ring
          _ ≤ 64 * Real.log Q₁ * (η * Real.log P₁) :=
              mul_le_mul_of_nonneg_left hηA_4000 (by positivity)
      have : 256000 * Real.log Q₁ ≤
          (η / 4) * (256 * Real.log Q₁ * Real.log P₁) := by
        norm_num at hrhs ⊢
        exact hrhs
      nlinarith [hlhs, this]
    · have hj3 : 3 ≤ j := by omega
      have hQprev_eq : Q (j - 1) = Real.exp
          ((((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1) + 2)) *
            (Real.log Q₁) ^ (j - 1)) := by
        rw [hQdef, mrtQ_of_two_le (by omega : 2 ≤ j - 1)]
      have hPj_eq : P j = Real.exp (((j : ℝ) ^ (4 * j)) *
          (Real.log Q₁) ^ (j - 1) * Real.log P₁) := by
        rw [hPdef, mrtP_of_two_le (by omega : 2 ≤ j)]
      have hlogQprev : Real.log (Q (j - 1)) =
          (((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1) + 2)) *
            (Real.log Q₁) ^ (j - 1) := by
        rw [hQprev_eq, Real.log_exp]
      have hlogPj : Real.log (P j) =
          (j : ℝ) ^ (4 * j) * (Real.log Q₁) ^ (j - 1) * Real.log P₁ := by
        rw [hPj_eq, Real.log_exp]
      rw [hlogQprev, hlogPj]
      let Pbig : ℝ := ((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1) + 2)
      let Lpow : ℝ := (Real.log Q₁) ^ (j - 1)
      change 8 * (Pbig * Lpow) + 16 * Real.log (j : ℝ) ≤
        (η / (j : ℝ) ^ 2) * ((j : ℝ) ^ (4 * j) * Lpow * Real.log P₁)
      have hPbig_pos : 0 < Pbig := by
        dsimp [Pbig]
        have hbase_pos : 0 < ((j - 1 : ℕ) : ℝ) := by
          have : 0 < j - 1 := by omega
          exact_mod_cast this
        exact pow_pos hbase_pos _
      have hLpow_pos : 0 < Lpow := by
        dsimp [Lpow]; positivity
      have hLpow_ge1 : (1 : ℝ) ≤ Lpow := by
        dsimp [Lpow]; exact one_le_pow₀ hL_ge1
      have hjpos : (0 : ℝ) < (j : ℝ) := by positivity
      have hPbig_ge_j : (j : ℝ) ≤ Pbig := by
        have hpow4 : (j : ℝ) ^ 4 ≤ ((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1)) :=
          pow_four_le_pred_pow j hj3
        have hbase1 : (1 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := by
          have : (2 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 2 ≤ j - 1)
          linarith
        have hpow_le : ((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1)) ≤ Pbig := by
          dsimp [Pbig]
          exact pow_le_pow_right₀ hbase1 (by omega : 4 * (j - 1) ≤ 4 * (j - 1) + 2)
        have hjle4 : (j : ℝ) ≤ (j : ℝ) ^ 4 := by
          have h1 : (j : ℝ) ^ 1 ≤ (j : ℝ) ^ 4 :=
            pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ j)) (by norm_num : 1 ≤ 4)
          simpa using h1
        exact hjle4.trans (hpow4.trans hpow_le)
      have hlogj_le : Real.log (j : ℝ) ≤ (j : ℝ) := by
        have := Real.log_le_sub_one_of_pos hjpos
        have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 1 ≤ j)
        linarith
      have hLHS_le : 8 * (Pbig * Lpow) + 16 * Real.log (j : ℝ) ≤
          24 * Pbig * Lpow := by
        have h1 : 16 * Real.log (j : ℝ) ≤ 16 * (j : ℝ) := by linarith
        have h2 : (j : ℝ) ≤ Pbig * Lpow := by
          calc
            (j : ℝ) ≤ Pbig := hPbig_ge_j
            _ = Pbig * 1 := by ring
            _ ≤ Pbig * Lpow := mul_le_mul_of_nonneg_left hLpow_ge1 (le_of_lt hPbig_pos)
        calc
          8 * (Pbig * Lpow) + 16 * Real.log (j : ℝ)
              ≤ 8 * (Pbig * Lpow) + 16 * (j : ℝ) := by linarith [h1]
          _ ≤ 8 * (Pbig * Lpow) + 16 * (Pbig * Lpow) := by linarith [h2]
          _ = 24 * Pbig * Lpow := by ring
      have hRHS_eq : (η / (j : ℝ) ^ 2) *
          ((j : ℝ) ^ (4 * j) * Lpow * Real.log P₁) =
          (j : ℝ) ^ (4 * j - 2) * Lpow * (η * Real.log P₁) := by
        have hsplit : (j : ℝ) ^ (4 * j) = (j : ℝ) ^ 2 * (j : ℝ) ^ (4 * j - 2) := by
          conv_lhs => rw [show 4 * j = 2 + (4 * j - 2) by omega]
          rw [pow_add]
        rw [hsplit]
        have hj2ne : (j : ℝ) ^ 2 ≠ 0 := by positivity
        field_simp [hj2ne]
        ring
      have hRHS_ge : 4000 * Pbig * Lpow ≤
          (η / (j : ℝ) ^ 2) * ((j : ℝ) ^ (4 * j) * Lpow * Real.log P₁) := by
        rw [hRHS_eq]
        have hPle : Pbig ≤ (j : ℝ) ^ (4 * j - 2) := by
          dsimp [Pbig]
          have hcast : ((j - 1 : ℕ) : ℝ) ≤ (j : ℝ) := by
            exact_mod_cast Nat.sub_le j 1
          have hpow_exp : 4 * (j - 1) + 2 = 4 * j - 2 := by omega
          rw [hpow_exp]
          exact pow_le_pow_left₀ (by positivity) hcast (4 * j - 2)
        have hmul := mul_le_mul hPle hηA_4000 (by norm_num)
          (by positivity : 0 ≤ (j : ℝ) ^ (4 * j - 2))
        have hprod : 4000 * (Pbig * Lpow) ≤
            ((j : ℝ) ^ (4 * j - 2) * (η * Real.log P₁)) * Lpow := by
          calc
            4000 * (Pbig * Lpow) = (Pbig * 4000) * Lpow := by ring
            _ ≤ ((j : ℝ) ^ (4 * j - 2) * (η * Real.log P₁)) * Lpow :=
                mul_le_mul_of_nonneg_right hmul (le_of_lt hLpow_pos)
        nlinarith [hprod]
      have h24_le : 24 * Pbig * Lpow ≤ 4000 * Pbig * Lpow := by
        have : 0 < Pbig * Lpow := mul_pos hPbig_pos hLpow_pos
        nlinarith
      exact hLHS_le.trans (h24_le.trans hRHS_ge)

  refine
    { eta_pos := hη0
      eta_lt := hη6
      P_one_gt := by simpa [hP1_eq] using hP1_gt10
      P_lt_Q := hP_lt_Q
      Q_lt_next_P := hQ_lt_next_P
      J_one_le := hJ_one_le
      Q_one_le := by simpa [hQ1_eq] using hQexp
      Q_J_le := hQ_J_le
      J_greatest := hJ_greatest
      A1 := hA1
      A2 := hA2 }

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.Defs
