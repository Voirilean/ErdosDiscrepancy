import Mathlib
import ErdosDiscrepancy.Specs.VKBigLambda
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.SmoothCountAux.PrimeLower

/-!
# Strong smooth-cardinality lower bound `|C(P, P^η)| ≥ P^{4/5}` (`M02D6C2A1CD_SMOOTH`)

This file proves `vk_big_smooth_card : VKBigSmoothCardStatement` (from Ford,
arXiv:1910.08209, Lemma 2.2 / (4.11)): for `λ ≥ 220` and `P ≥ exp(60 λ²)`,
with `g = VKBigG λ = ⌊4λ/3 + 1/2⌋₊` and `η = VKBigEta λ = 1 / (6 g^{3/2})`,
one has `P^{4/5} ≤ |VKSmoothSet P (P^η)|`.

The proof counts products of `u = ⌊1/η⌋₊` distinct primes in `(√R, R]`
(with `R = P^η`), using `vkPi_interval_lower` from `SmoothCountAux/PrimeLower.lean`.
-/

noncomputable section

open scoped BigOperators Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-! ## Binomial and prime-product lower bounds -/
private lemma smoothCard_choose_ge_div_pow {M u : ℕ} (hu : 1 ≤ u) (hMu : 2 * u ≤ M) :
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

private lemma smoothCard_choose_le_card_VKSmoothSet {Q R : ℝ} {u : ℕ}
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

private lemma smoothCard_vkPi_interval_lower_real {R : ℝ} (hR : (60 : ℝ) ^ 10 ≤ R) :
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

/-! ## Elementary numerical bounds for `λ ≥ 220` -/

private lemma exp_five_gt_sixty : (60 : ℝ) < Real.exp 5 := by
  have he : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h5 : Real.exp 5 = (Real.exp 1) ^ 5 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h5]
  have hpow : (2.718 : ℝ) ^ 5 < (Real.exp 1) ^ 5 :=
    pow_lt_pow_left₀ he (by norm_num) (by norm_num)
  linarith [show (60 : ℝ) < (2.718 : ℝ) ^ 5 by norm_num]

private lemma exp_eighteen_gt_const : (42000000 : ℝ) < Real.exp 18 := by
  have he : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h18 : Real.exp 18 = (Real.exp 1) ^ 18 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h18]
  have hpow : (2.718 : ℝ) ^ 18 < (Real.exp 1) ^ 18 :=
    pow_lt_pow_left₀ he (by norm_num) (by norm_num)
  linarith [show (42000000 : ℝ) < (2.718 : ℝ) ^ 18 by norm_num]

private lemma rpow_three_halves_eq_mul_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rw [Real.sqrt_eq_rpow]
  have h1 : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
  rw [h1]
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · rw [Real.zero_rpow (by norm_num), zero_mul]
  · rw [Real.rpow_add hxpos, Real.rpow_one]

private lemma smoothCard_eta_bounds {lam : ℝ} (hlam : 220 ≤ lam) :
    0 < VKBigEta lam ∧
      VKBigEta lam ≤ 1 / 25000 ∧
      6.443 * Real.sqrt lam ≤ VKBigEta lam * (60 * lam ^ 2) := by
  have hlam_pos : 0 < lam := by linarith
  set g : ℕ := VKBigG lam with hg_def
  have hg_ge_nat : 293 ≤ g := by
    rw [hg_def, VKBigG, VKBigPhi]
    exact Nat.le_floor (by linarith)
  have hg_ge : (293 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_ge_nat
  have hg_pos : (0 : ℝ) < (g : ℝ) := by linarith
  have hg_le : (g : ℝ) ≤ (134 / 100 : ℝ) * lam := by
    have h1 : (g : ℝ) ≤ VKBigPhi * lam + 1 / 2 := Nat.floor_le (by rw [VKBigPhi]; linarith)
    rw [VKBigPhi] at h1
    linarith
  have hg32_pos : 0 < (g : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hg_pos _
  have heta_def : VKBigEta lam = 1 / (6 * (g : ℝ) ^ (3 / 2 : ℝ)) := rfl
  have heta_pos : 0 < VKBigEta lam := by
    rw [heta_def]
    positivity
  have hsqrt_g_ge : (17 : ℝ) ≤ Real.sqrt (g : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hg_pos.le]
    linarith [show (17 : ℝ) ^ 2 ≤ 293 by norm_num]
  have hg32_ge : (4981 : ℝ) ≤ (g : ℝ) ^ (3 / 2 : ℝ) := by
    rw [rpow_three_halves_eq_mul_sqrt hg_pos.le]
    nlinarith
  have heta_le : VKBigEta lam ≤ 1 / 25000 := by
    rw [heta_def]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hconst_rpow : (134 / 100 : ℝ) ^ (3 / 2 : ℝ) ≤ 1.552 := by
    have hsq : ((134 / 100 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 ≤ (1.552 : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast ((134 / 100 : ℝ) ^ (3 / 2 : ℝ)) 2,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    have hnonneg : 0 ≤ (134 / 100 : ℝ) ^ (3 / 2 : ℝ) := by positivity
    nlinarith
  have hg32_le : (g : ℝ) ^ (3 / 2 : ℝ) ≤ 1.552 * lam ^ (3 / 2 : ℝ) := by
    calc (g : ℝ) ^ (3 / 2 : ℝ)
        ≤ ((134 / 100 : ℝ) * lam) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow hg_pos.le hg_le (by norm_num)
      _ = (134 / 100 : ℝ) ^ (3 / 2 : ℝ) * lam ^ (3 / 2 : ℝ) :=
          Real.mul_rpow (by norm_num) hlam_pos.le
      _ ≤ 1.552 * lam ^ (3 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hconst_rpow (by positivity)
  have hprod : 6.443 * Real.sqrt lam ≤ VKBigEta lam * (60 * lam ^ 2) := by
    rw [heta_def]
    have hsqrt_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam_pos
    have hlam32 : lam ^ (3 / 2 : ℝ) = lam * Real.sqrt lam :=
      rpow_three_halves_eq_mul_sqrt hlam_pos.le
    have hlam_sq : lam ^ 2 = (lam * Real.sqrt lam) * Real.sqrt lam := by
      have hms : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt hlam_pos.le
      nlinarith
    have hden_pos : 0 < 6 * (g : ℝ) ^ (3 / 2 : ℝ) := by positivity
    rw [one_div_mul_eq_div, le_div_iff₀ hden_pos]
    have h1 : 6 * (g : ℝ) ^ (3 / 2 : ℝ) ≤ 6 * (1.552 * (lam * Real.sqrt lam)) := by
      rw [← hlam32]
      linarith
    have h2 : 6.443 * Real.sqrt lam * (6 * (g : ℝ) ^ (3 / 2 : ℝ)) ≤
        6.443 * Real.sqrt lam * (6 * (1.552 * (lam * Real.sqrt lam))) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : 6.443 * Real.sqrt lam * (6 * (1.552 * (lam * Real.sqrt lam))) =
        (6.443 * 6 * 1.552) * ((lam * Real.sqrt lam) * Real.sqrt lam) := by ring
    rw [h3, ← hlam_sq] at h2
    have hcoef : (6.443 * 6 * 1.552 : ℝ) ≤ 60 := by norm_num
    have hlam2_nonneg : 0 ≤ lam ^ 2 := by positivity
    nlinarith
  exact ⟨heta_pos, heta_le, hprod⟩

private lemma smoothCard_core_log_ineq {lam X : ℝ}
    (hlam : 220 ≤ lam) (hX : 60 * lam ^ 2 ≤ X) :
    Real.log (X / (Real.log 2 / 10)) ≤ VKBigEta lam * (1 / 5 - VKBigEta lam) * X := by
  obtain ⟨heta_pos, heta_le, heta_X0⟩ := smoothCard_eta_bounds hlam
  set η : ℝ := VKBigEta lam with hη_def
  set c : ℝ := Real.log 2 / 10 with hc_def
  set X₀ : ℝ := 60 * lam ^ 2 with hX0_def
  have hlam_pos : 0 < lam := by linarith
  have hX0_pos : 0 < X₀ := by positivity
  have hX_pos : 0 < X := lt_of_lt_of_le hX0_pos hX
  have hc_gt : (0.0693 : ℝ) < c := by
    rw [hc_def]
    linarith [Real.log_two_gt_d9]
  have hc_pos : 0 < c := by linarith
  have hsqrt_lam_ge : (14.83 : ℝ) ≤ Real.sqrt lam := by
    rw [Real.le_sqrt (by norm_num) hlam_pos.le]
    linarith [show (14.83 : ℝ) ^ 2 ≤ 220 by norm_num]
  have hsqrt_220_ge : (14.83 : ℝ) ≤ Real.sqrt 220 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have h15_sub : (1999 / 10000 : ℝ) ≤ 1 / 5 - η := by linarith
  have hlhs_X0 : 1.287 * Real.sqrt lam ≤ η * (1 / 5 - η) * X₀ := by
    have h1 : (1999 / 10000 : ℝ) * (6.443 * Real.sqrt lam) ≤ (1 / 5 - η) * (η * X₀) :=
      mul_le_mul h15_sub heta_X0 (by positivity) (by linarith)
    have h2 : (1.287 : ℝ) * Real.sqrt lam ≤ (1999 / 10000 : ℝ) * (6.443 * Real.sqrt lam) := by
      nlinarith
    linarith
  -- Step 1: inequality at `X₀ = 60 * lam ^ 2`
  have hbase_log : Real.log (60 * (220 : ℝ) ^ 2 / c) ≤ 18 := by
    have hval : 60 * (220 : ℝ) ^ 2 / c ≤ 42000000 := by
      rw [div_le_iff₀ hc_pos]
      nlinarith
    have hlt : 60 * (220 : ℝ) ^ 2 / c < Real.exp 18 := lt_of_le_of_lt hval exp_eighteen_gt_const
    calc Real.log (60 * (220 : ℝ) ^ 2 / c)
        ≤ Real.log (Real.exp 18) := Real.log_le_log (by positivity) hlt.le
      _ = 18 := Real.log_exp 18
  have hratio_log : Real.log ((lam / 220) ^ 2) ≤ 0.3 * (Real.sqrt lam - 14.83) := by
    have hsq : (lam / 220) ^ 2 = (Real.sqrt lam / Real.sqrt 220) ^ 4 := by
      have h1 : (Real.sqrt lam / Real.sqrt 220) ^ 2 = lam / 220 := by
        rw [div_pow, Real.sq_sqrt hlam_pos.le, Real.sq_sqrt (by norm_num)]
      calc (lam / 220) ^ 2 = ((Real.sqrt lam / Real.sqrt 220) ^ 2) ^ 2 := by rw [h1]
        _ = (Real.sqrt lam / Real.sqrt 220) ^ 4 := by ring
    rw [hsq, Real.log_pow]
    push_cast
    have hdiv_le : Real.sqrt lam / Real.sqrt 220 ≤ Real.sqrt lam / 14.83 :=
      div_le_div_of_nonneg_left (Real.sqrt_nonneg lam) (by norm_num) hsqrt_220_ge
    have hlog1 : Real.log (Real.sqrt lam / Real.sqrt 220) ≤ Real.log (Real.sqrt lam / 14.83) :=
      Real.log_le_log (by positivity) hdiv_le
    have hlog2 : Real.log (Real.sqrt lam / 14.83) ≤ Real.sqrt lam / 14.83 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have hlin : 4 * (Real.sqrt lam / 14.83 - 1) ≤ 0.3 * (Real.sqrt lam - 14.83) := by
      have hdiv_eq : Real.sqrt lam / 14.83 = (100 / 1483 : ℝ) * Real.sqrt lam := by ring
      rw [hdiv_eq]
      linarith
    linarith [hlog1, hlog2, hlin]
  have hX0_split : Real.log (X₀ / c) = Real.log (60 * (220 : ℝ) ^ 2 / c) + Real.log ((lam / 220) ^ 2) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    rw [hX0_def]
    ring
  have hineq_X0 : Real.log (X₀ / c) ≤ η * (1 / 5 - η) * X₀ := by
    rw [hX0_split]
    linarith
  -- Step 2: extend from `X₀` to `X ≥ X₀`
  have hslope : 1 / X₀ ≤ η * (1 / 5 - η) := by
    rw [div_le_iff₀ hX0_pos]
    linarith
  have hlog_step : Real.log (X / c) - Real.log (X₀ / c) ≤ η * (1 / 5 - η) * (X - X₀) := by
    have hsub : Real.log (X / c) - Real.log (X₀ / c) = Real.log (X / X₀) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      congr 1
      field_simp [hc_pos.ne', hX0_pos.ne']
    rw [hsub]
    have h1 : Real.log (X / X₀) ≤ X / X₀ - 1 := Real.log_le_sub_one_of_pos (div_pos hX_pos hX0_pos)
    have h2 : X / X₀ - 1 = (1 / X₀) * (X - X₀) := by
      field_simp [hX0_pos.ne']
    have h3 : (1 / X₀) * (X - X₀) ≤ η * (1 / 5 - η) * (X - X₀) :=
      mul_le_mul_of_nonneg_right hslope (by linarith)
    linarith
  linarith

/-! ## Main theorem -/

/-- Proof of `VKBigSmoothCardStatement`: `P^{4/5} ≤ |VKSmoothSet P (P^η)|`. -/
theorem vk_big_smooth_card : VKBigSmoothCardStatement := by
  refine ⟨?_⟩
  intro lam P hlam hP
  obtain ⟨heta_pos, heta_le, heta_X0⟩ := smoothCard_eta_bounds hlam
  set η : ℝ := VKBigEta lam with hη_def
  set X : ℝ := Real.log P with hX_def
  have hlam_pos : 0 < lam := by linarith
  have hP_pos : 0 < P := lt_of_lt_of_le (Real.exp_pos _) hP
  have hX_ge : 60 * lam ^ 2 ≤ X := by
    calc 60 * lam ^ 2 = Real.log (Real.exp (60 * lam ^ 2)) := (Real.log_exp _).symm
      _ ≤ Real.log P := Real.log_le_log (Real.exp_pos _) hP
  have hX_pos : 0 < X := lt_of_lt_of_le (by positivity) hX_ge
  -- Set `R = P^η`, `L = log R = η X`
  set R : ℝ := P ^ η with hR_def
  have hR_pos : 0 < R := Real.rpow_pos_of_pos hP_pos η
  set L : ℝ := Real.log R with hL_def
  have hL_eq : L = η * X := by
    rw [hL_def, hR_def, Real.log_rpow hP_pos, hX_def]
  have hsqrt_lam_ge : (14.83 : ℝ) ≤ Real.sqrt lam := by
    rw [Real.le_sqrt (by norm_num) hlam_pos.le]
    linarith [show (14.83 : ℝ) ^ 2 ≤ 220 by norm_num]
  have hL_ge50 : (50 : ℝ) ≤ L := by
    have h1 : η * (60 * lam ^ 2) ≤ L := by
      rw [hL_eq]
      exact mul_le_mul_of_nonneg_left hX_ge heta_pos.le
    linarith
  have hL_pos : 0 < L := by linarith
  have hR_ge : (60 : ℝ) ^ 10 ≤ R := by
    have hlog60 : Real.log 60 < 5 := by
      calc Real.log 60 < Real.log (Real.exp 5) := Real.log_lt_log (by norm_num) exp_five_gt_sixty
        _ = 5 := Real.log_exp 5
    have hpow : (60 : ℝ) ^ (10 : ℕ) = Real.exp (10 * Real.log 60) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
      push_cast
      ring_nf
    rw [hpow, show R = Real.exp L from (Real.exp_log hR_pos).symm]
    exact Real.exp_le_exp.mpr (by linarith)
  -- Set `u = ⌊1 / η⌋₊`
  set u : ℕ := ⌊1 / η⌋₊ with hu_def
  have hinv_ge : (25000 : ℝ) ≤ 1 / η := by
    simpa using one_div_le_one_div_of_le heta_pos heta_le
  have hu_ge : 25000 ≤ u := Nat.le_floor hinv_ge
  have hu_ge1 : 1 ≤ u := by omega
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
  have hu_le : (u : ℝ) ≤ 1 / η := Nat.floor_le (by positivity)
  have hu_gt : 1 / η - 1 < (u : ℝ) := by
    have h := Nat.lt_floor_add_one (1 / η)
    linarith
  have huη_le : (u : ℝ) * η ≤ 1 := by
    have h := (le_div_iff₀ heta_pos).mp hu_le
    exact h
  have huη_ge : 1 - η ≤ (u : ℝ) * η := by
    have h1 := mul_le_mul_of_nonneg_right hu_gt.le heta_pos.le
    have h2 : (1 / η - 1) * η = 1 - η := by
      field_simp [heta_pos.ne']
    linarith
  have huL_le_X : (u : ℝ) * L ≤ X := by
    rw [hL_eq, ← mul_assoc]
    nlinarith
  have huL_ge : (1 - η) * X ≤ (u : ℝ) * L := by
    rw [hL_eq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right huη_ge hX_pos.le
  have hRu_le_P : R ^ u ≤ P := by
    have h2 : R ^ u = Real.exp ((u : ℝ) * L) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hR_pos]
      ring_nf
    rw [h2, ← Real.exp_log hP_pos]
    exact Real.exp_le_exp.mpr huL_le_X
  -- Core comparison `P^{4/5} ≤ base ^ u` and `1 ≤ base`
  set c : ℝ := Real.log 2 / 10 with hc_def
  have hc_pos : 0 < c := by
    rw [hc_def]
    linarith [Real.log_two_gt_d9]
  set base : ℝ := c * R / ((u : ℝ) * L) with hbase_def
  have hbase_pos : 0 < base := by positivity
  have hlog_base : Real.log base = Real.log c + L - Real.log ((u : ℝ) * L) := by
    rw [hbase_def, Real.log_div (by positivity) (by positivity),
      Real.log_mul hc_pos.ne' hR_pos.ne', ← hL_def]
  have hlog_uL_le : Real.log ((u : ℝ) * L) ≤ Real.log X :=
    Real.log_le_log (by positivity) huL_le_X
  have hXc_ge1 : (1 : ℝ) ≤ X / c := by
    rw [le_div_iff₀ hc_pos, one_mul]
    have hc_lt1 : c < 1 := by
      rw [hc_def]
      linarith [Real.log_two_lt_d9]
    have hX_ge1 : (1 : ℝ) ≤ X := by linarith [show (1 : ℝ) ≤ 60 * lam ^ 2 by nlinarith]
    linarith
  have hlog_Xc_nonneg : 0 ≤ Real.log (X / c) := Real.log_nonneg hXc_ge1
  have hcore := smoothCard_core_log_ineq hlam hX_ge
  have hu_log_Xc : (u : ℝ) * Real.log (X / c) ≤ (1 / 5 - η) * X := by
    have h1 : (1 / η) * Real.log (X / c) ≤ (1 / 5 - η) * X := by
      rw [one_div_mul_eq_div, div_le_iff₀ heta_pos]
      rw [← hη_def, ← hc_def] at hcore
      have hcomm : η * (1 / 5 - η) * X = (1 / 5 - η) * X * η := by ring
      linarith only [hcore, hcomm]
    have h2 : (u : ℝ) * Real.log (X / c) ≤ (1 / η) * Real.log (X / c) :=
      mul_le_mul_of_nonneg_right hu_le hlog_Xc_nonneg
    exact le_trans h2 h1
  have hu_log_base : (4 / 5 : ℝ) * X ≤ (u : ℝ) * Real.log base := by
    have hlog_div : Real.log (X / c) = Real.log X - Real.log c :=
      Real.log_div hX_pos.ne' hc_pos.ne'
    have hstep1 : L - Real.log (X / c) ≤ Real.log base := by
      rw [hlog_base, hlog_div]
      linarith
    have hstep2 := mul_le_mul_of_nonneg_left hstep1 hu_pos.le
    linarith
  have hP_le_base_pow : P ^ (4 / 5 : ℝ) ≤ base ^ u := by
    rw [Real.rpow_def_of_pos hP_pos, ← hX_def,
      show base ^ u = Real.exp ((u : ℝ) * Real.log base) by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hbase_pos]; ring_nf]
    exact Real.exp_le_exp.mpr (by linarith)
  have hbase_ge1 : (1 : ℝ) ≤ base := by
    have hlog_pos : 0 ≤ Real.log base :=
      nonneg_of_mul_nonneg_right (by linarith only [hu_log_base, hX_pos]) hu_pos
    calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
      _ ≤ Real.exp (Real.log base) := Real.exp_le_exp.mpr hlog_pos
      _ = base := Real.exp_log hbase_pos
  -- Prime count lower bound `M ≥ (log 2 / 5) R / L` and `2 * u ≤ M`
  set M : ℕ := ((Finset.Ioc ⌊Real.sqrt R⌋₊ ⌊R⌋₊).filter Nat.Prime).card with hM_def
  have hM_lo : Real.log 2 * R / 5 / L ≤ (M : ℝ) := by
    rw [hM_def, hL_def]
    exact smoothCard_vkPi_interval_lower_real hR_ge
  have hbase_le_Mdiv : base ≤ (M : ℝ) / (2 * (u : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have hrew : base * (2 * (u : ℝ)) = Real.log 2 * R / 5 / L := by
      have hu0 : (u : ℝ) ≠ 0 := hu_pos.ne'
      rw [hbase_def, hc_def]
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
  calc P ^ (4 / 5 : ℝ)
      ≤ base ^ u := hP_le_base_pow
    _ ≤ ((M : ℝ) / (2 * (u : ℝ))) ^ u := pow_le_pow_left₀ hbase_pos.le hbase_le_Mdiv u
    _ ≤ (Nat.choose M u : ℝ) := smoothCard_choose_ge_div_pow hu_ge1 h2u_le_M
    _ ≤ ((VKSmoothSet P R).card : ℝ) :=
        Nat.cast_le.mpr (smoothCard_choose_le_card_VKSmoothSet hR_pos hRu_le_P)

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
