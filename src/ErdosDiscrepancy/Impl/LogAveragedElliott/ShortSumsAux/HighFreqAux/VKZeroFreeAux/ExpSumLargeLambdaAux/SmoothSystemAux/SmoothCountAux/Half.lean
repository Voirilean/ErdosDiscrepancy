import Mathlib
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.SmoothCountAux.PrimeLower

/-!
# Lower bound for the smooth-number set `C(Q, P^η)` (Ford (4.11))

This file proves `VKSmoothCardHalfStatement` (Ford, arXiv:1910.08209, (4.11)):
under the §4 hypotheses `60 ≤ k`, `10 ≤ D`, `exp(D k^2) ≤ P`,
`2/k^3 < η ≤ 1/(2k)`, `18/k ≤ 4 log k / (D k^2 η) ≤ 0.4`, `P^{1/3} ≤ Q ≤ P`,
one has `Q^{1/2} ≤ |VKSmoothSet Q (P^η)|`.

The proof counts products of `u = ⌊log Q / log R⌋₊` distinct primes in `(√R, R]`
(with `R = P^η`), using the elementary interval prime lower bound
`vkPi_interval_lower` from `SmoothCountAux/PrimeLower.lean`.
-/

noncomputable section

open scoped BigOperators Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-- Pinned statement of Ford (4.11): `Q^{1/2} ≤ |C(Q, P^η)|`. -/
def VKSmoothCardHalfStatement : Prop :=
  ∀ (k : ℕ) (D η P Q : ℝ), 60 ≤ k → 10 ≤ D → Real.exp (D * (k : ℝ) ^ 2) ≤ P →
    (2 : ℝ) / (k : ℝ) ^ 3 < η → η ≤ 1 / (2 * (k : ℝ)) →
    18 / (k : ℝ) ≤ 4 * Real.log (k : ℝ) / (D * (k : ℝ) ^ 2 * η) →
    4 * Real.log (k : ℝ) / (D * (k : ℝ) ^ 2 * η) ≤ 0.4 →
    P ^ ((1 : ℝ) / 3) ≤ Q → Q ≤ P →
    Q ^ ((1 : ℝ) / 2) ≤ ((VKSmoothSet Q (P ^ η)).card : ℝ)

/-! ## Elementary numerical helpers -/

private lemma exp_three_gt_twenty : (20 : ℝ) < Real.exp 3 := by
  have he : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h3]
  have hpow : (2.718 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
    pow_lt_pow_left₀ he (by norm_num) (by norm_num)
  linarith [show (20 : ℝ) < (2.718 : ℝ) ^ 3 by norm_num]

private lemma exp_four_lt_sixty : Real.exp 4 < (60 : ℝ) := by
  have he : Real.exp 1 < (2.72 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h4]
  have hpow : (Real.exp 1) ^ 4 < (2.72 : ℝ) ^ 4 :=
    pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
  linarith [show (2.72 : ℝ) ^ 4 < (60 : ℝ) by norm_num]

private lemma four_le_log_of_sixty_le {x : ℝ} (hx : 60 ≤ x) : (4 : ℝ) ≤ Real.log x := by
  have h1 : Real.exp 4 ≤ x := le_trans exp_four_lt_sixty.le hx
  calc (4 : ℝ) = Real.log (Real.exp 4) := (Real.log_exp 4).symm
    _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 4) h1

private lemma ten_mul_log_le_self {x : ℝ} (hx : 60 ≤ x) : 10 * Real.log x ≤ x := by
  have hxpos : 0 < x := by linarith
  have hlog20 : Real.log 20 < 3 := by
    calc Real.log 20 < Real.log (Real.exp 3) := Real.log_lt_log (by norm_num) exp_three_gt_twenty
      _ = 3 := Real.log_exp 3
  have hdiv : Real.log (x / 20) ≤ x / 20 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hsplit : Real.log x = Real.log 20 + Real.log (x / 20) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    congr 1
    ring
  linarith

private lemma neg_three_le_log_log2_div_ten :
    (-3 : ℝ) ≤ Real.log (Real.log 2 / 10) := by
  have hl2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h20 : (20 : ℝ) < Real.exp 3 := exp_three_gt_twenty
  have hmul : (10 : ℝ) ≤ Real.log 2 * Real.exp 3 := by nlinarith
  have hexp : Real.exp (-3) ≤ Real.log 2 / 10 := by
    rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos 3) (by norm_num)]
    linarith
  calc (-3 : ℝ) = Real.log (Real.exp (-3)) := (Real.log_exp (-3)).symm
    _ ≤ Real.log (Real.log 2 / 10) := Real.log_le_log (Real.exp_pos (-3)) hexp

/-! ## Binomial coefficient lower bound -/

private lemma choose_ge_div_pow {M u : ℕ} (hu : 1 ≤ u) (hMu : 2 * u ≤ M) :
    ((M : ℝ) / (2 * (u : ℝ))) ^ u ≤ (Nat.choose M u : ℝ) := by
  have hupos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
  have hfac_pos : (0 : ℝ) < (u.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos u
  have hdesc_eq : (Nat.choose M u : ℝ) * (u.factorial : ℝ) = (M.descFactorial u : ℝ) := by
    have hdvd : u.factorial ∣ M.descFactorial u := Nat.factorial_dvd_descFactorial M u
    have hnat : Nat.choose M u * u.factorial = M.descFactorial u := by
      rw [Nat.choose_eq_descFactorial_div_factorial]
      exact Nat.div_mul_cancel hdvd
    exact_mod_cast hnat
  have hprod : ((M : ℝ) / 2) ^ u ≤ (M.descFactorial u : ℝ) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    calc ((M : ℝ) / 2) ^ u
        = ∏ _i ∈ Finset.range u, ((M : ℝ) / 2) := by
            rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ i ∈ Finset.range u, ((M - i : ℕ) : ℝ) := by
            refine Finset.prod_le_prod (fun _ _ => by positivity) ?_
            intro i hi
            rw [Finset.mem_range] at hi
            have hle : M ≤ 2 * (M - i) := by omega
            have hleR : (M : ℝ) ≤ 2 * ((M - i : ℕ) : ℝ) := by exact_mod_cast hle
            linarith
  have hfac_le : (u.factorial : ℝ) ≤ (u : ℝ) ^ u := by
    exact_mod_cast Nat.factorial_le_pow u
  have hupow_pos : (0 : ℝ) < (u : ℝ) ^ u := pow_pos hupos u
  have hdiv_le : ((M : ℝ) / 2) ^ u / (u : ℝ) ^ u ≤ (M.descFactorial u : ℝ) / (u.factorial : ℝ) := by
    calc ((M : ℝ) / 2) ^ u / (u : ℝ) ^ u
        ≤ (M.descFactorial u : ℝ) / (u : ℝ) ^ u :=
          div_le_div_of_nonneg_right hprod hupow_pos.le
      _ ≤ (M.descFactorial u : ℝ) / (u.factorial : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) hfac_pos hfac_le
  have hchoose_eq : (Nat.choose M u : ℝ) = (M.descFactorial u : ℝ) / (u.factorial : ℝ) := by
    rw [eq_div_iff hfac_pos.ne']
    exact hdesc_eq
  rw [hchoose_eq]
  have hlhs : ((M : ℝ) / (2 * (u : ℝ))) ^ u = ((M : ℝ) / 2) ^ u / (u : ℝ) ^ u := by
    rw [← div_pow]
    congr 1
    ring
  rw [hlhs]
  exact hdiv_le

/-! ## Prime-subset product injection into `VKSmoothSet` -/

private lemma choose_le_card_VKSmoothSet {Q R : ℝ} {u : ℕ}
    (hR_pos : 0 < R) (hRu : R ^ u ≤ Q) :
    Nat.choose (((Finset.Ioc ⌊Real.sqrt R⌋₊ ⌊R⌋₊).filter Nat.Prime).card) u ≤
      (VKSmoothSet Q R).card := by
  set S : Finset ℕ := (Finset.Ioc ⌊Real.sqrt R⌋₊ ⌊R⌋₊).filter Nat.Prime with hS_def
  set T : Finset (Finset ℕ) := S.powersetCard u with hT_def
  have hT_card : T.card = Nat.choose S.card u := Finset.card_powersetCard u S
  rw [← hT_card]
  refine Finset.card_le_card_of_injOn (fun A => ∏ p ∈ A, p) ?_ ?_
  · intro A hA
    rw [hT_def, Finset.mem_powersetCard] at hA
    obtain ⟨hAS, hAcard⟩ := hA
    rw [mem_VKSmoothSet]
    refine ⟨?_, ?_, ?_⟩
    · exact Nat.succ_le_of_lt (Finset.prod_pos fun p hp => (Finset.mem_filter.mp (hAS hp)).2.pos)
    · refine Nat.le_floor ?_
      rw [Nat.cast_prod]
      calc ∏ p ∈ A, (p : ℝ)
          ≤ ∏ _p ∈ A, R := by
            refine Finset.prod_le_prod (fun p _ => Nat.cast_nonneg p) ?_
            intro p hp
            have hpS := Finset.mem_filter.mp (hAS hp)
            have hp_le : p ≤ ⌊R⌋₊ := (Finset.mem_Ioc.mp hpS.1).2
            exact le_trans (by exact_mod_cast hp_le) (Nat.floor_le hR_pos.le)
        _ = R ^ A.card := Finset.prod_const R
        _ = R ^ u := by rw [hAcard]
        _ ≤ Q := hRu
    · intro q hq hdvd
      obtain ⟨p, hpA, hqp⟩ := (hq.prime.dvd_finset_prod_iff _).mp hdvd
      have hpS := Finset.mem_filter.mp (hAS hpA)
      have hpeq : q = p := (Nat.prime_dvd_prime_iff_eq hq hpS.2).mp hqp
      subst hpeq
      obtain ⟨hp_gt, hp_le⟩ := Finset.mem_Ioc.mp hpS.1
      refine ⟨?_, le_trans (by exact_mod_cast hp_le) (Nat.floor_le hR_pos.le)⟩
      exact (Nat.floor_lt (Real.sqrt_nonneg R)).mp hp_gt
  · intro A hA B hB hprod
    dsimp only at hprod
    simp only [Finset.mem_coe, hT_def, Finset.mem_powersetCard] at hA hB
    ext p
    constructor
    · intro hpA
      have hpPrime : p.Prime := (Finset.mem_filter.mp (hA.1 hpA)).2
      have hdvd : p ∣ ∏ q ∈ B, q := by
        rw [← hprod]
        exact Finset.dvd_prod_of_mem _ hpA
      obtain ⟨q, hqB, hpq⟩ := (hpPrime.prime.dvd_finset_prod_iff _).mp hdvd
      have hqPrime : q.Prime := (Finset.mem_filter.mp (hB.1 hqB)).2
      have heq : p = q := (Nat.prime_dvd_prime_iff_eq hpPrime hqPrime).mp hpq
      rwa [heq]
    · intro hpB
      have hpPrime : p.Prime := (Finset.mem_filter.mp (hB.1 hpB)).2
      have hdvd : p ∣ ∏ q ∈ A, q := by
        rw [hprod]
        exact Finset.dvd_prod_of_mem _ hpB
      obtain ⟨q, hqA, hpq⟩ := (hpPrime.prime.dvd_finset_prod_iff _).mp hdvd
      have hqPrime : q.Prime := (Finset.mem_filter.mp (hA.1 hqA)).2
      have heq : p = q := (Nat.prime_dvd_prime_iff_eq hpPrime hqPrime).mp hpq
      rwa [heq]

/-! ## Real-argument interval prime lower bound -/

private lemma vkPi_interval_lower_real {R : ℝ} (hR : (60 : ℝ) ^ 10 ≤ R) :
    Real.log 2 * R / 5 / Real.log R ≤
      (((Finset.Ioc ⌊Real.sqrt R⌋₊ ⌊R⌋₊).filter Nat.Prime).card : ℝ) := by
  have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) hR
  have hR_gt1 : 1 < R := lt_of_lt_of_le (by norm_num) hR
  have hL_pos : 0 < Real.log R := Real.log_pos hR_gt1
  set nR : ℕ := ⌊R⌋₊ with hnR_def
  have hnR_ge : 60 ^ 10 ≤ nR := Nat.le_floor (by exact_mod_cast hR)
  have hnR_le : (nR : ℝ) ≤ R := Nat.floor_le hR_pos.le
  have hR_lt_succ : R < (nR : ℝ) + 1 := Nat.lt_floor_add_one R
  have hnR_pos : (0 : ℝ) < (nR : ℝ) := by
    have : 0 < nR := lt_of_lt_of_le (by positivity) hnR_ge
    exact_mod_cast this
  have hlog_nR_pos : 0 < Real.log (nR : ℝ) := by
    refine Real.log_pos ?_
    have : 1 < nR := lt_of_lt_of_le (by norm_num) hnR_ge
    exact_mod_cast this
  have hlog_nR_le : Real.log (nR : ℝ) ≤ Real.log R :=
    Real.log_le_log hnR_pos hnR_le
  -- Compare `S₀ = primes in (⌊√nR⌋, nR]` with `S = primes in (⌊√R⌋, nR]`
  set S₀ := (Finset.Ioc ⌊Real.sqrt (nR : ℝ)⌋₊ nR).filter Nat.Prime
  set S := (Finset.Ioc ⌊Real.sqrt R⌋₊ nR).filter Nat.Prime
  have hsqrt_lt : Real.sqrt R < Real.sqrt (nR : ℝ) + 1 := by
    have hsq : R < (Real.sqrt (nR : ℝ) + 1) ^ 2 := by
      have h1 : (Real.sqrt (nR : ℝ) + 1) ^ 2 = (nR : ℝ) + 2 * Real.sqrt (nR : ℝ) + 1 := by
        nlinarith [Real.mul_self_sqrt hnR_pos.le]
      have h2 : 0 ≤ Real.sqrt (nR : ℝ) := Real.sqrt_nonneg _
      linarith
    have h0 : 0 < Real.sqrt (nR : ℝ) + 1 := by positivity
    rw [Real.sqrt_lt' h0]
    exact hsq
  have hfloor_le : ⌊Real.sqrt R⌋₊ ≤ ⌊Real.sqrt (nR : ℝ)⌋₊ + 1 := by
    have h1 : Real.sqrt R < ((⌊Real.sqrt (nR : ℝ)⌋₊ + 2 : ℕ) : ℝ) := by
      have h2 : Real.sqrt (nR : ℝ) < (⌊Real.sqrt (nR : ℝ)⌋₊ : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      push_cast
      linarith
    have h2 : ⌊Real.sqrt R⌋₊ < ⌊Real.sqrt (nR : ℝ)⌋₊ + 2 :=
      (Nat.floor_lt (Real.sqrt_nonneg R)).mpr h1
    omega
  have hsub : S₀ ⊆ S ∪ {⌊Real.sqrt R⌋₊} := by
    intro p hp
    simp only [S₀, S, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_union,
      Finset.mem_singleton] at hp ⊢
    by_cases hpeq : p = ⌊Real.sqrt R⌋₊
    · exact Or.inr hpeq
    · exact Or.inl ⟨⟨by omega, hp.1.2⟩, hp.2⟩
  have hcard_le : (S₀.card : ℝ) ≤ (S.card : ℝ) + 1 := by
    have h1 : S₀.card ≤ S.card + 1 :=
      le_trans (Finset.card_le_card hsub) (by
        simpa using Finset.card_union_le S {⌊Real.sqrt R⌋₊})
    exact_mod_cast h1
  have hpi0 : Real.log 2 * (nR : ℝ) / 4 / Real.log (nR : ℝ) ≤ (S₀.card : ℝ) :=
    vkPi_interval_lower nR hnR_ge
  have hpi1 : Real.log 2 * (nR : ℝ) / 4 / Real.log R ≤ (S₀.card : ℝ) := by
    refine le_trans ?_ hpi0
    refine div_le_div_of_nonneg_left ?_ hlog_nR_pos hlog_nR_le
    have : 0 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    positivity
  -- Show `Real.log R ≤ Real.log 2 * ((nR : ℝ) / 4 - R / 5)`
  have hlogR_le : Real.log R ≤ R / 40 := by
    have h1 : Real.log R ≤ R ^ ((1 : ℝ) / 2) / ((1 : ℝ) / 2) :=
      Real.log_le_rpow_div hR_pos.le (by norm_num)
    have hsqrt : R ^ ((1 : ℝ) / 2) = Real.sqrt R := (Real.sqrt_eq_rpow R).symm
    rw [hsqrt] at h1
    have h80 : (80 : ℝ) ≤ Real.sqrt R := by
      rw [Real.le_sqrt (by norm_num) hR_pos.le]
      linarith [show (80 : ℝ) ^ 2 ≤ (60 : ℝ) ^ 10 by norm_num]
    have hmul : 80 * Real.sqrt R ≤ R := by
      have : Real.sqrt R * Real.sqrt R = R := Real.mul_self_sqrt hR_pos.le
      nlinarith [Real.sqrt_nonneg R]
    linarith
  have hl2 : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hR_big : (100 : ℝ) ≤ R := le_trans (by norm_num) hR
  have hgap : Real.log R ≤ Real.log 2 * ((nR : ℝ) / 4 - R / 5) := by
    have h1 : R / 25 ≤ (nR : ℝ) / 4 - R / 5 := by linarith
    have h2 : (0.69 : ℝ) * (R / 25) ≤ Real.log 2 * ((nR : ℝ) / 4 - R / 5) := by
      nlinarith
    linarith
  have hfinal : Real.log 2 * R / 5 / Real.log R + 1 ≤
      Real.log 2 * (nR : ℝ) / 4 / Real.log R := by
    rw [← sub_nonneg]
    have hrew : Real.log 2 * (nR : ℝ) / 4 / Real.log R -
        (Real.log 2 * R / 5 / Real.log R + 1) =
        (Real.log 2 * ((nR : ℝ) / 4 - R / 5) - Real.log R) / Real.log R := by
      field_simp [hL_pos.ne']
      ring
    rw [hrew]
    exact div_nonneg (by linarith) hL_pos.le
  linarith

/-! ## Core logarithmic / power comparison -/

private lemma vk_half_base_bounds {k u : ℕ} {R L : ℝ}
    (hkR : (60 : ℝ) ≤ (k : ℝ))
    (hR_pos : 0 < R) (hL_def : L = Real.log R)
    (hL_ge : 10 * Real.log (k : ℝ) ≤ L)
    (huR_ge : (40 : ℝ) ≤ (u : ℝ))
    (huR_lt_k3 : (u : ℝ) < (k : ℝ) ^ 3) :
    (1 : ℝ) ≤ Real.log 2 / 10 * R / ((u : ℝ) * L) ∧
      R ^ (((u : ℝ) + 1) / 2) ≤ (Real.log 2 / 10 * R / ((u : ℝ) * L)) ^ u := by
  have hlogk_ge : (4 : ℝ) ≤ Real.log (k : ℝ) := four_le_log_of_sixty_le hkR
  have hL₀_ge : (40 : ℝ) ≤ 10 * Real.log (k : ℝ) := by linarith
  have hL₀_pos : (0 : ℝ) < 10 * Real.log (k : ℝ) := by linarith
  have hL_pos : 0 < L := by linarith
  have hu_pos : (0 : ℝ) < (u : ℝ) := by linarith
  have hlogL_sub : Real.log L - Real.log (10 * Real.log (k : ℝ)) ≤
      (L - 10 * Real.log (k : ℝ)) / (10 * Real.log (k : ℝ)) := by
    have h1 : Real.log (L / (10 * Real.log (k : ℝ))) ≤ L / (10 * Real.log (k : ℝ)) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hL_pos hL₀_pos)
    rw [Real.log_div hL_pos.ne' hL₀_pos.ne'] at h1
    have h2 : L / (10 * Real.log (k : ℝ)) - 1 =
        (L - 10 * Real.log (k : ℝ)) / (10 * Real.log (k : ℝ)) := by
      field_simp [hL₀_pos.ne']
    linarith
  have hmono_coeff : 1 / (10 * Real.log (k : ℝ)) ≤ 1 / 2 - 1 / (2 * (u : ℝ)) := by
    have h1 : 1 / (10 * Real.log (k : ℝ)) ≤ 1 / 40 :=
      one_div_le_one_div_of_le (by norm_num) hL₀_ge
    have h2 : 1 / (2 * (u : ℝ)) ≤ 1 / 80 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hmono : (L - 10 * Real.log (k : ℝ)) / (10 * Real.log (k : ℝ)) ≤
      (1 / 2 - 1 / (2 * (u : ℝ))) * (L - 10 * Real.log (k : ℝ)) := by
    have hdiff_nonneg : 0 ≤ L - 10 * Real.log (k : ℝ) := by linarith
    calc (L - 10 * Real.log (k : ℝ)) / (10 * Real.log (k : ℝ))
        = (1 / (10 * Real.log (k : ℝ))) * (L - 10 * Real.log (k : ℝ)) := by ring
      _ ≤ (1 / 2 - 1 / (2 * (u : ℝ))) * (L - 10 * Real.log (k : ℝ)) :=
        mul_le_mul_of_nonneg_right hmono_coeff hdiff_nonneg
  have hlogu_le : Real.log (u : ℝ) ≤ 3 * Real.log (k : ℝ) := by
    calc Real.log (u : ℝ) ≤ Real.log ((k : ℝ) ^ 3) := Real.log_le_log hu_pos huR_lt_k3.le
      _ = 3 * Real.log (k : ℝ) := by rw [Real.log_pow]; norm_num
  have hlogL₀_le : Real.log (10 * Real.log (k : ℝ)) ≤ Real.log (k : ℝ) :=
    Real.log_le_log hL₀_pos (ten_mul_log_le_self hkR)
  have hbase_log : 0 ≤ (1 / 2 - 1 / (2 * (u : ℝ))) * (10 * Real.log (k : ℝ)) -
      Real.log (u : ℝ) - Real.log (10 * Real.log (k : ℝ)) + Real.log (Real.log 2 / 10) := by
    have hcoeff : (39 / 80 : ℝ) ≤ 1 / 2 - 1 / (2 * (u : ℝ)) := by
      have : 1 / (2 * (u : ℝ)) ≤ 1 / 80 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    have hmul : (39 / 80 : ℝ) * (10 * Real.log (k : ℝ)) ≤
        (1 / 2 - 1 / (2 * (u : ℝ))) * (10 * Real.log (k : ℝ)) :=
      mul_le_mul_of_nonneg_right hcoeff hL₀_pos.le
    have hc : (-3 : ℝ) ≤ Real.log (Real.log 2 / 10) := neg_three_le_log_log2_div_ten
    linarith
  have hlog_ineq : 0 ≤ (1 / 2 - 1 / (2 * (u : ℝ))) * L - Real.log (u : ℝ) -
      Real.log L + Real.log (Real.log 2 / 10) := by
    linarith
  have hl2_pos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  set base : ℝ := Real.log 2 / 10 * R / ((u : ℝ) * L) with hbase_def
  have hbase_pos : 0 < base := by positivity
  have hlog_base : Real.log base =
      Real.log (Real.log 2 / 10) + L - Real.log (u : ℝ) - Real.log L := by
    rw [hbase_def, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) hR_pos.ne',
      Real.log_mul hu_pos.ne' hL_pos.ne', ← hL_def]
    ring
  refine ⟨?_, ?_⟩
  · have hlog_nonneg : 0 ≤ Real.log base := by
      rw [hlog_base]
      have h1 : 0 ≤ (1 / 2 + 1 / (2 * (u : ℝ))) * L := by positivity
      linarith
    calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
      _ ≤ Real.exp (Real.log base) := Real.exp_le_exp.mpr hlog_nonneg
      _ = base := Real.exp_log hbase_pos
  · have h1 : (((u : ℝ) + 1) / 2) * L ≤ (u : ℝ) * Real.log base := by
      rw [hlog_base]
      have h2 := mul_le_mul_of_nonneg_left hlog_ineq hu_pos.le
      have h3 : (u : ℝ) * (1 / 2 - 1 / (2 * (u : ℝ))) = ((u : ℝ) - 1) / 2 := by
        field_simp [hu_pos.ne']
        ring
      have h4 : (u : ℝ) * ((1 / 2 - 1 / (2 * (u : ℝ))) * L) = (((u : ℝ) - 1) / 2) * L := by
        rw [← mul_assoc, h3]
      linarith
    rw [Real.rpow_def_of_pos hR_pos, ← hL_def,
      show base ^ u = Real.exp ((u : ℝ) * Real.log base) by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hbase_pos]; ring_nf]
    exact Real.exp_le_exp.mpr (by linarith)

/-! ## Main theorem: Ford (4.11) -/

/-- Proof of Ford (4.11): `Q^{1/2} ≤ |VKSmoothSet Q (P^η)|`. -/
theorem vk_smooth_card_half : VKSmoothCardHalfStatement := by
  intro k D η P Q hk hD hP hη_lo hη_hi _h_lo h_hi hQ_lo hQ_hi
  have hkR : (60 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hη_pos : (0 : ℝ) < η := lt_trans (by positivity) hη_lo
  have hP_pos : (0 : ℝ) < P := lt_of_lt_of_le (Real.exp_pos _) hP
  have hQ_pos : (0 : ℝ) < Q := lt_of_lt_of_le (Real.rpow_pos_of_pos hP_pos _) hQ_lo
  have hlogk_ge : (4 : ℝ) ≤ Real.log (k : ℝ) := four_le_log_of_sixty_le hkR
  have hlogP_ge : D * (k : ℝ) ^ 2 ≤ Real.log P := by
    calc D * (k : ℝ) ^ 2 = Real.log (Real.exp (D * (k : ℝ) ^ 2)) := (Real.log_exp _).symm
      _ ≤ Real.log P := Real.log_le_log (Real.exp_pos _) hP
  have hlogP_pos : 0 < Real.log P := lt_of_lt_of_le (by positivity) hlogP_ge
  -- Set `R = P^η`, `L = log R`
  set R : ℝ := P ^ η with hR_def
  have hR_pos : 0 < R := Real.rpow_pos_of_pos hP_pos η
  set L : ℝ := Real.log R with hL_def
  have hL_eq : L = η * Real.log P := by
    rw [hL_def, hR_def, Real.log_rpow hP_pos]
  have hDk2η_pos : 0 < D * (k : ℝ) ^ 2 * η := by positivity
  have h10logk_le_Dk2η : 10 * Real.log (k : ℝ) ≤ D * (k : ℝ) ^ 2 * η := by
    have h := (div_le_iff₀ hDk2η_pos).mp h_hi
    linarith
  have hL_ge : 10 * Real.log (k : ℝ) ≤ L := by
    calc 10 * Real.log (k : ℝ) ≤ D * (k : ℝ) ^ 2 * η := h10logk_le_Dk2η
      _ = η * (D * (k : ℝ) ^ 2) := by ring
      _ ≤ η * Real.log P := mul_le_mul_of_nonneg_left hlogP_ge hη_pos.le
      _ = L := hL_eq.symm
  have hL_pos : 0 < L := by linarith
  have hR_ge : (60 : ℝ) ^ 10 ≤ R := by
    have h1 : (k : ℝ) ^ (10 : ℕ) ≤ R := by
      have hpow : (k : ℝ) ^ (10 : ℕ) = Real.exp (10 * Real.log (k : ℝ)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hk_pos]
        push_cast
        ring_nf
      rw [hpow, show R = Real.exp L from (Real.exp_log hR_pos).symm]
      exact Real.exp_le_exp.mpr hL_ge
    exact le_trans (pow_le_pow_left₀ (by norm_num) hkR 10) h1
  -- Set `u = ⌊log Q / L⌋₊` and derive `40 ≤ u < k^3`
  have hlogQ_lo : (1 / 3 : ℝ) * Real.log P ≤ Real.log Q := by
    calc (1 / 3 : ℝ) * Real.log P = Real.log (P ^ ((1 : ℝ) / 3)) := (Real.log_rpow hP_pos _).symm
      _ ≤ Real.log Q := Real.log_le_log (Real.rpow_pos_of_pos hP_pos _) hQ_lo
  have hlogQ_hi : Real.log Q ≤ Real.log P := Real.log_le_log hQ_pos hQ_hi
  have hratio_lo : (40 : ℝ) ≤ Real.log Q / L := by
    have h1 : 1 / (3 * η) ≤ Real.log Q / L := by
      rw [hL_eq, le_div_iff₀ (mul_pos hη_pos hlogP_pos)]
      have hcancel : 1 / (3 * η) * (η * Real.log P) = (1 / 3 : ℝ) * Real.log P := by
        field_simp [hη_pos.ne']
        ring
      rw [hcancel]
      exact hlogQ_lo
    have h2 : (40 : ℝ) ≤ 1 / (3 * η) := by
      rw [le_div_iff₀ (by positivity)]
      have h3 : η * (2 * (k : ℝ)) ≤ 1 := (le_div_iff₀ (by positivity)).mp hη_hi
      nlinarith
    exact le_trans h2 h1
  have hratio_hi : Real.log Q / L < (k : ℝ) ^ 3 / 2 := by
    have h1 : Real.log Q / L ≤ 1 / η := by
      rw [hL_eq, div_le_div_iff₀ (mul_pos hη_pos hlogP_pos) hη_pos]
      nlinarith
    have h2 : 1 / η < (k : ℝ) ^ 3 / 2 := by
      rw [div_lt_iff₀ hη_pos]
      have h3 : (2 : ℝ) < η * (k : ℝ) ^ 3 := (div_lt_iff₀ (by positivity)).mp hη_lo
      linarith
    exact lt_of_le_of_lt h1 h2
  set u : ℕ := ⌊Real.log Q / L⌋₊ with hu_def
  have hu_ge : 40 ≤ u := Nat.le_floor hratio_lo
  have hu_ge1 : 1 ≤ u := by omega
  have huR_ge : (40 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu_ge
  have hu_pos : (0 : ℝ) < (u : ℝ) := by linarith
  have huR_le : (u : ℝ) ≤ Real.log Q / L := Nat.floor_le (by linarith)
  have huR_lt_k3 : (u : ℝ) < (k : ℝ) ^ 3 := by
    have : (k : ℝ) ^ 3 / 2 < (k : ℝ) ^ 3 := by nlinarith [pow_pos hk_pos 3]
    linarith
  -- Power relations `R^u ≤ Q` and `Q^{1/2} ≤ R^{(u+1)/2}`
  have hRu_le_Q : R ^ u ≤ Q := by
    have h1 : (u : ℝ) * L ≤ Real.log Q := (le_div_iff₀ hL_pos).mp huR_le
    have h2 : R ^ u = Real.exp ((u : ℝ) * L) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hR_pos]
      ring_nf
    rw [h2, ← Real.exp_log hQ_pos]
    exact Real.exp_le_exp.mpr h1
  have hQ_half_le : Q ^ ((1 : ℝ) / 2) ≤ R ^ (((u : ℝ) + 1) / 2) := by
    have h1 : Real.log Q / L < (u : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : Real.log Q < ((u : ℝ) + 1) * L := (div_lt_iff₀ hL_pos).mp h1
    rw [Real.rpow_def_of_pos hQ_pos, Real.rpow_def_of_pos hR_pos]
    refine Real.exp_le_exp.mpr ?_
    linarith only [h2]
  -- Apply core logarithmic/power comparison
  obtain ⟨hbase_ge1, hpow_ge⟩ :=
    vk_half_base_bounds hkR hR_pos hL_def hL_ge huR_ge huR_lt_k3
  set base : ℝ := Real.log 2 / 10 * R / ((u : ℝ) * L) with hbase_def
  have hbase_pos : 0 < base := lt_of_lt_of_le zero_lt_one hbase_ge1
  -- Prime count lower bound `M ≥ (log 2 / 5) R / L` and `2 * u ≤ M`
  set M : ℕ := ((Finset.Ioc ⌊Real.sqrt R⌋₊ ⌊R⌋₊).filter Nat.Prime).card with hM_def
  have hM_lo : Real.log 2 * R / 5 / L ≤ (M : ℝ) := vkPi_interval_lower_real hR_ge
  have hbase_le_Mdiv : base ≤ (M : ℝ) / (2 * (u : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have hrew : base * (2 * (u : ℝ)) = Real.log 2 * R / 5 / L := by
      have hu0 : (u : ℝ) ≠ 0 := hu_pos.ne'
      have hL0 : L ≠ 0 := hL_pos.ne'
      rw [hbase_def]
      calc (Real.log 2 / 10 * R / ((u : ℝ) * L)) * (2 * (u : ℝ))
          = (Real.log 2 * R / 5 / L) * ((u : ℝ) / (u : ℝ)) := by ring
        _ = Real.log 2 * R / 5 / L := by rw [div_self hu0, mul_one]
    rw [hrew]
    exact hM_lo
  have h2u_le_M : 2 * u ≤ M := by
    have h1 : (2 * (u : ℝ)) ≤ (M : ℝ) := by
      have h2 := (le_div_iff₀ (by positivity)).mp (le_trans hbase_ge1 hbase_le_Mdiv)
      rwa [one_mul] at h2
    have h1' : ((2 * u : ℕ) : ℝ) ≤ (M : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      exact h1
    exact Nat.cast_le.mp h1'
  -- Assemble the full chain
  calc Q ^ ((1 : ℝ) / 2)
      ≤ R ^ (((u : ℝ) + 1) / 2) := hQ_half_le
    _ ≤ base ^ u := hpow_ge
    _ ≤ ((M : ℝ) / (2 * (u : ℝ))) ^ u := pow_le_pow_left₀ hbase_pos.le hbase_le_Mdiv u
    _ ≤ (Nat.choose M u : ℝ) := choose_ge_div_pow hu_ge1 h2u_le_M
    _ ≤ ((VKSmoothSet Q R).card : ℝ) :=
        Nat.cast_le.mpr (choose_le_card_VKSmoothSet hR_pos hRu_le_Q)

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
