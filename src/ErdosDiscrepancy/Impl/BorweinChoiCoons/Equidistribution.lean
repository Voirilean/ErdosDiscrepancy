import ErdosDiscrepancy.Impl.BorweinChoiCoons.Equidistribution.Lemmas

/-!
# Equidistribution of `h` in residue classes (§4, between (4.4) and (4.6))

Tao, *The Erdős discrepancy problem* (`arXiv:1509.05363`). Under the gap hypothesis (4.3) the
Dirichlet series of `h` at `σ = 1 + 1/log X` has size `≍ log X` (4.5), and its restriction to any
residue class modulo `r ∣ q^k` is `1/r` of the full series up to `exp(O(√(log log X)))`.

Only the Euler product, the lower bound `ζ(σ) ≥ 1/(σ-1)`, a dyadic Chebyshev bound for the
primes above `X` and Abel summation for characters are used; no Mertens theorem is needed.
-/

noncomputable section

open scoped BigOperators Classical
open ErdosDiscrepancy.Specs.Statements

namespace ErdosDiscrepancy.Impl.BorweinChoiCoons

open Equi

set_option maxHeartbeats 1000000 in
/-- The uniform equidistribution estimate (card M04E). -/
theorem equidistribution_uniform : EquidistributionUniform := by
  intro A hA
  refine ⟨Real.exp (-(A + 20)), Real.exp_pos _, fun q _ k _hk => ?_⟩
  set K₃ : ℝ := Real.sqrt (2 * (A + 6)) with hK₃
  set C₀ : ℝ := Real.log ((q ^ k : ℕ) : ℝ) + Real.exp ((q ^ k : ℕ) : ℝ) with hC₀
  set K₂ : ℝ := 2 * C₀ + ((q ^ k : ℕ) : ℝ) * Real.exp (6 + 2 * K₃) with hK₂
  have hqk : 0 < q ^ k := pow_pos (Nat.pos_of_ne_zero (NeZero.ne q)) k
  have hC₀0 : 0 ≤ C₀ := by
    have h1 : 0 ≤ Real.log ((q ^ k : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hqk)
    have h2 := (Real.exp_pos ((q ^ k : ℕ) : ℝ)).le
    linarith
  have hK₂0 : 0 ≤ K₂ := by
    have h1 : 0 ≤ ((q ^ k : ℕ) : ℝ) * Real.exp (6 + 2 * K₃) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
    linarith
  refine ⟨K₂, K₃, hK₂0, Real.sqrt_nonneg _, fun g _hg hgu χ t X hX hpret => ?_⟩
  set h : ℕ → ℂ := hFac g χ t with hh
  have hcm : IsCompletelyMultiplicative h := hFac_isCompletelyMultiplicative g χ t
  have hnorm : ∀ n : ℕ, 1 ≤ n → ‖h n‖ = 1 := fun n hn => hFac_norm_one hgu χ t hn
  have hb : ∀ n : ℕ, 1 ≤ n → ‖h n‖ ≤ 1 := fun n hn => (hnorm n hn).le
  have hX0 : (0 : ℝ) < X := by linarith
  set L : ℝ := Real.log X with hLdef
  have hL1 : 1 < L := by
    rw [hLdef, Real.lt_log_iff_exp_lt hX0]
    have := Real.exp_one_lt_d9
    linarith
  have hL0 : 0 < L := by linarith
  set u : ℝ := 1 / L with hudef
  set σ : ℝ := 1 + u with hσdef
  have hσX : σ = 1 + 1 / Real.log X := rfl
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 := by rw [hudef, div_le_one hL0]; linarith
  have hσ : 1 < σ := by linarith
  have hσ0 : σ ≠ 0 := by linarith
  have huinv : (σ - 1)⁻¹ = L := by
    rw [hσdef, add_sub_cancel_left, hudef, one_div, inv_inv]
  have hLL : 0 ≤ Real.log L := Real.log_nonneg hL1.le
  -- the prime sum `P`
  have hPZ := abs_le.mp (abs_log_Z_sub_P_le hσ)
  have hZl : L ≤ Z σ := by
    have := Z_lower hσ
    rwa [huinv] at this
  have hZu : Z σ ≤ 1 + L := by
    have := Z_upper hσ
    rwa [huinv] at this
  have hZ0 : 0 < Z σ := lt_of_lt_of_le hL0 hZl
  have hPlow : Real.log L - 3 ≤ P σ := by
    have h1 := Real.log_le_log hL0 hZl
    linarith [hPZ.2]
  have hPup : P σ ≤ Real.log L + 4 := by
    have h1 : Real.log (Z σ) ≤ Real.log (2 * L) := Real.log_le_log hZ0 (by linarith)
    rw [Real.log_mul (by norm_num) hL0.ne'] at h1
    have h2 := Real.log_two_lt_d9
    linarith [hPZ.1]
  -- the deficit `D`
  have hre1 : ∀ p : Nat.Primes, (h p).re ≤ 1 := by
    intro p
    exact (Complex.re_le_abs _).trans (by rw [← Complex.norm_eq_abs]; exact hb _ p.2.one_le)
  have hD0 : ∀ p : Nat.Primes, 0 ≤ (1 - (h p).re) * w σ p :=
    fun p => mul_nonneg (by linarith [hre1 p]) (w_nonneg _ _)
  have hD2 : ∀ p : Nat.Primes, (1 - (h p).re) * w σ p ≤ 2 * w σ p := by
    intro p
    have h1 : -1 ≤ (h p).re := by
      have h2 := Complex.abs_re_le_abs (h p)
      rw [← Complex.norm_eq_abs] at h2
      exact (abs_le.mp (h2.trans (hb _ p.2.one_le))).1
    exact mul_le_mul_of_nonneg_right (by linarith) (w_nonneg _ _)
  have hDs : Summable (fun p : Nat.Primes => (1 - (h p).re) * w σ p) :=
    Summable.of_nonneg_of_le hD0 hD2 ((summable_w hσ).mul_left 2)
  set D : ℝ := ∑' p : Nat.Primes, (1 - (h p).re) * w σ p with hDdef
  have hD : D ≤ A + 6 := by
    set s : Finset Nat.Primes := (primesTo X).subtype Nat.Prime with hsdef
    have hmem : ∀ p : Nat.Primes, p ∈ s ↔ ((p : ℕ) : ℝ) ≤ X := by
      intro p
      rw [hsdef, Finset.mem_subtype]
      constructor
      · intro hp; exact (mem_primesTo hp).2
      · intro hp
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨p.2.two_le, Nat.le_floor hp⟩, p.2⟩
    have hS1 : Summable (fun p : Nat.Primes =>
        if p ∈ s then (1 - (h p).re) / ((p : ℕ) : ℝ) else 0) :=
      summable_of_ne_finset_zero (s := s) (fun p hp => if_neg hp)
    have hS2 : Summable (fun p : Nat.Primes =>
        if X < ((p : ℕ) : ℝ) then w σ p else 0) := by
      refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_) (summable_w hσ)
      · split_ifs
        · exact w_nonneg _ _
        · exact le_rfl
      · split_ifs
        · exact le_rfl
        · exact w_nonneg _ _
    have hpt : ∀ p : Nat.Primes, (1 - (h p).re) * w σ p
        ≤ (if p ∈ s then (1 - (h p).re) / ((p : ℕ) : ℝ) else 0)
          + 2 * (if X < ((p : ℕ) : ℝ) then w σ p else 0) := by
      intro p
      rcases le_or_lt (((p : ℕ)) : ℝ) X with hp | hp
      · rw [if_pos ((hmem p).mpr hp), if_neg (not_lt.mpr hp), mul_zero, add_zero,
          div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (w_le_inv hσ.le p) (by linarith [hre1 p])
      · rw [if_neg (fun hh' => absurd ((hmem p).mp hh') (not_le.mpr hp)), if_pos hp, zero_add]
        exact hD2 p
    have h1 := tsum_le_tsum hpt hDs (hS1.add (hS2.mul_left 2))
    rw [tsum_add hS1 (hS2.mul_left 2), tsum_mul_left] at h1
    have h2 : (∑' p : Nat.Primes, if p ∈ s then (1 - (h p).re) / ((p : ℕ) : ℝ) else 0)
        = pret1 h X := by
      rw [tsum_eq_sum (s := s) (fun p hp => if_neg hp),
        Finset.sum_congr rfl (fun p hp => if_pos hp)]
      exact Finset.sum_subtype_of_mem (p := Nat.Prime)
        (fun p : ℕ => (1 - (h p).re) / (p : ℝ)) (fun p hp => (mem_primesTo hp).1)
    have h3 := tail_le hX
    rw [h2] at h1
    have h4 : (∑' p : Nat.Primes, if X < ((p : ℕ) : ℝ) then w σ p else 0) ≤ 3 := h3
    linarith
  -- the full series
  set S : ℂ := ∑' n : ℕ, h n / (((n : ℝ) ^ σ : ℝ) : ℂ) with hSdef
  have hS1 : classSum h X 1 1 = S := by
    unfold classSum
    refine tsum_congr fun n => ?_
    rw [if_pos (by simp [Nat.mod_one])]
  have hSexp : Complex.exp (logSum h hcm hσ0) = S := exp_logSum hcm hb hσ0 hσ
  have hSup : ‖S‖ ≤ 1 + L := by
    have hs := summable_norm_div hb hσ
    refine (norm_tsum_le_tsum_norm hs).trans (le_trans ?_ hZu)
    exact tsum_le_tsum (norm_div_rpow_le hb hσ0) hs (summable_inv_rpow hσ)
  have hSlow : Real.exp (-(A + 20)) * L ≤ ‖S‖ := by
    have h1 : P σ - D = (∑' p : Nat.Primes, term h hcm hσ0 p).re := by
      rw [Complex.re_tsum (summable_term_prime hcm hb hσ0 hσ), P, hDdef,
        ← tsum_sub (summable_w hσ) hDs]
      refine tsum_congr fun p => ?_
      rw [term_apply, Complex.div_ofReal_re, w, div_eq_mul_inv]
      ring
    have h2 := norm_logSum_sub_le hcm hb hσ0 hσ
    have h3 := (Complex.abs_re_le_abs _).trans (le_of_eq (Complex.norm_eq_abs _).symm) |>.trans h2
    rw [Complex.sub_re, ← h1] at h3
    have h4 := (abs_le.mp h3).1
    have h5 : Real.log L - (A + 20) ≤ (logSum h hcm hσ0).re := by linarith
    rw [← hSexp, Complex.norm_eq_abs, Complex.abs_exp]
    have h6 := Real.exp_le_exp.mpr h5
    rw [Real.exp_sub, Real.exp_log hL0, div_eq_mul_inv, ← Real.exp_neg, mul_comm] at h6
    exact h6
  refine ⟨fun r hr b => ?_, by rw [hS1]; exact hSlow⟩
  -- residue classes
  have hr0 : 0 < r := Nat.pos_of_dvd_of_pos hr hqk
  set d : ℕ := Nat.gcd b r with hddef
  have hd0 : 0 < d := Nat.gcd_pos_of_pos_right b hr0
  set r' : ℕ := r / d with hr'def
  set b' : ℕ := b / d with hb'def
  have hrd : d * r' = r := Nat.mul_div_cancel' (Nat.gcd_dvd_right b r)
  have hbd : b = d * b' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left b r)).symm
  have hr'0 : 0 < r' := Nat.div_pos (Nat.le_of_dvd hr0 (Nat.gcd_dvd_right b r)) hd0
  haveI : NeZero r' := ⟨hr'0.ne'⟩
  have hco : Nat.Coprime b' r' := Nat.coprime_div_gcd_div_gcd hd0
  have hdq : d ∣ q ^ k := (Nat.gcd_dvd_right b r).trans hr
  have hr'q : r' ∣ q ^ k := (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right b r)).trans hr
  have hhd : h d = 1 := hFac_eq_one_of_dvd_pow χ t hdq
  have hhp : ∀ p : ℕ, p.Prime → p ∣ r' → h p = 1 := fun p hp hpr =>
    hFac_eq_one_of_dvd_pow χ t (hpr.trans hr'q)
  have hred : classSum h X r b = (((d : ℝ) ^ σ)⁻¹ : ℝ) * classSum h X r' b' := by
    rw [← hrd]
    exact classSum_reduce hcm hσX hσ0 hd0 hbd hhd
  -- the deficit in `ℓ¹`
  set W : ℝ := ∑' p : Nat.Primes, ‖1 - h p‖ * w σ p with hWdef
  have hsq : ∀ p : Nat.Primes, ‖1 - h p‖ ^ 2 = 2 * (1 - (h p).re) := by
    intro p
    have h1 : Complex.normSq (h p) = 1 := by
      rw [Complex.normSq_eq_abs, ← Complex.norm_eq_abs, hnorm _ p.2.one_le, one_pow]
    rw [Complex.norm_eq_abs, ← Complex.normSq_eq_abs, Complex.normSq_sub, map_one, h1, one_mul,
      Complex.conj_re]
    ring
  have hWs : Summable (fun p : Nat.Primes => ‖1 - h p‖ * w σ p) := by
    refine Summable.of_nonneg_of_le (fun p => mul_nonneg (norm_nonneg _) (w_nonneg _ _))
      (fun p => ?_) ((summable_w hσ).mul_left 2)
    refine mul_le_mul_of_nonneg_right ?_ (w_nonneg _ _)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, hnorm _ p.2.one_le]
    norm_num
  have hW : W ≤ K₃ * (Real.sqrt (Real.log L) + 2) := by
    have hfin : ∀ s : Finset Nat.Primes, ∑ p ∈ s, ‖1 - h p‖ * w σ p
        ≤ K₃ * (Real.sqrt (Real.log L) + 2) := by
      intro s
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
        (fun p : Nat.Primes => ‖1 - h p‖ * Real.sqrt (w σ p))
        (fun p : Nat.Primes => Real.sqrt (w σ p))
      have e1 : ∑ p ∈ s, ‖1 - h p‖ * Real.sqrt (w σ p) * Real.sqrt (w σ p)
          = ∑ p ∈ s, ‖1 - h p‖ * w σ p :=
        Finset.sum_congr rfl fun p _ => by
          rw [mul_assoc, Real.mul_self_sqrt (w_nonneg _ _)]
      have e2 : ∑ p ∈ s, (‖1 - h p‖ * Real.sqrt (w σ p)) ^ 2
          = 2 * ∑ p ∈ s, (1 - (h p).re) * w σ p := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [mul_pow, hsq, Real.sq_sqrt (w_nonneg _ _), mul_assoc]
      have e3 : ∑ p ∈ s, Real.sqrt (w σ p) ^ 2 = ∑ p ∈ s, w σ p :=
        Finset.sum_congr rfl fun p _ => Real.sq_sqrt (w_nonneg _ _)
      rw [e1, e2, e3] at hcs
      have h1 : ∑ p ∈ s, (1 - (h p).re) * w σ p ≤ A + 6 :=
        (sum_le_tsum s (fun p _ => hD0 p) hDs).trans hD
      have h2 : ∑ p ∈ s, w σ p ≤ Real.log L + 4 :=
        (sum_le_tsum s (fun p _ => w_nonneg _ _) (summable_w hσ)).trans hPup
      have h3 : (∑ p ∈ s, ‖1 - h p‖ * w σ p) ^ 2 ≤ 2 * (A + 6) * (Real.log L + 4) :=
        hcs.trans (mul_le_mul (by linarith) h2 (Finset.sum_nonneg fun p _ => w_nonneg _ _)
          (by linarith))
      have h4 := Real.le_sqrt_of_sq_le h3
      rw [Real.sqrt_mul (by linarith)] at h4
      refine h4.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
      rw [Real.sqrt_le_left (by positivity)]
      have h5 := Real.sq_sqrt hLL
      have h6 := Real.sqrt_nonneg (Real.log L)
      nlinarith
    exact tsum_le_of_sum_le hWs hfin
  -- assembly
  obtain ⟨T, hT⟩ : ∃ T : DirichletCharacter ℂ r' → ℂ, T = fun ψ =>
      ∑' n : ℕ, ψ (n : ZMod r') * h n / (((n : ℝ) ^ σ : ℝ) : ℂ) := ⟨_, rfl⟩
  have hexp : classSum h X r' b' = ((r'.totient : ℂ))⁻¹ *
      ∑ ψ : DirichletCharacter ℂ r', ψ ((b' : ZMod r')⁻¹) * T ψ := by
    rw [hT]
    exact classSum_expand hb hσX hσ hco
  obtain ⟨a, hadef⟩ : ∃ a : ZMod r', a = (b' : ZMod r')⁻¹ := ⟨_, rfl⟩
  rw [← hadef] at hexp
  have haunit : IsUnit a := by
    have hu' : IsUnit ((b' : ZMod r')) := (ZMod.isUnit_iff_coprime b' r').mpr hco
    obtain ⟨v, hv⟩ := hu'
    rw [hadef, ← hv, ZMod.inv_coe_unit]
    exact Units.isUnit _
  obtain ⟨V₁, hV₁⟩ : ∃ V₁ : ℝ, V₁ = ∏ p ∈ r'.primeFactors, (1 - ((p : ℝ) ^ σ)⁻¹) := ⟨_, rfl⟩
  have hT1 : T 1 = S * (V₁ : ℂ) := by
    rw [hT, hV₁]
    exact tsum_principal hcm hb hσ hhp
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = ((d : ℝ) ^ σ)⁻¹ * ((r'.totient : ℝ))⁻¹ := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by
    rw [hcdef]
    exact mul_nonneg (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (inv_nonneg.mpr (Nat.cast_nonneg _))
  obtain ⟨R, hRdef⟩ : ∃ R : ℂ,
      R = ∑ ψ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ r'), ψ a * T ψ := ⟨_, rfl⟩
  have hsplit : classSum h X r b - Complex.ofReal ((1 : ℝ) / (r : ℝ)) * classSum h X 1 1
      = S * ((c * V₁ - ((r : ℝ))⁻¹ : ℝ) : ℂ) + (c : ℂ) * R := by
    have h1 : ∑ ψ : DirichletCharacter ℂ r', ψ a * T ψ = T 1 + R := by
      rw [hRdef, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : DirichletCharacter ℂ r')),
        MulChar.one_apply haunit, one_mul]
    rw [hred, hexp, h1, hT1, hS1, hcdef, one_div]
    push_cast
    ring
  rw [hsplit]
  have hmain : ‖S * ((c * V₁ - ((r : ℝ))⁻¹ : ℝ) : ℂ)‖ ≤ 2 * C₀ := by
    have h1 : |c * V₁ - ((r : ℝ))⁻¹| ≤ u * C₀ := by
      have h2 := abs_main_le (q := q) (k := k) (d := d) (r' := r') hd0 hr'0
        (by rw [hrd]; exact Nat.le_of_dvd hqk hr) hu0.le hu1
      rw [hrd] at h2
      rw [hcdef, hV₁]
      exact h2
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_mul hSup h1 (abs_nonneg _) (by linarith)).trans ?_
    have h3 : (1 + L) * u = u + 1 := by
      rw [hudef]
      field_simp
    have h4 : (1 + L) * (u * C₀) = (u + 1) * C₀ := by rw [← mul_assoc, h3]
    rw [h4]
    exact mul_le_mul_of_nonneg_right (by linarith) hC₀0
  have hrest : ‖(c : ℂ) * R‖ ≤ ((q ^ k : ℕ) : ℝ) * Real.exp (W + 6) := by
    have htot0 : (0 : ℝ) < r'.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hr'0)
    have h1 : ‖R‖ ≤ (r'.totient : ℝ) * ((r' : ℝ) * Real.exp (W + 6)) := by
      rw [hRdef]
      refine (norm_sum_le _ _).trans ?_
      have hpt : ∀ ψ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ r'),
          ‖ψ a * T ψ‖ ≤ (r' : ℝ) * Real.exp (W + 6) := by
        intro ψ hψ
        rw [norm_mul]
        refine (mul_le_of_le_one_left (norm_nonneg _)
          (DirichletCharacter.norm_le_one ψ a)).trans ?_
        rw [hT]
        exact norm_tsum_twist_le hcm hb hσ ψ (Finset.ne_of_mem_erase hψ) hWs
      refine (Finset.sum_le_card_nsmul _ _ _ hpt).trans ?_
      rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
      have hcard : (Finset.univ.erase (1 : DirichletCharacter ℂ r')).card ≤ r'.totient := by
        refine (Finset.card_le_univ _).trans (le_of_eq ?_)
        rw [← Nat.card_eq_fintype_card]
        exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ r'
      exact_mod_cast hcard
    have h2 : c ≤ ((r'.totient : ℝ))⁻¹ := by
      rw [hcdef]
      refine mul_le_of_le_one_left (inv_nonneg.mpr (Nat.cast_nonneg _)) ?_
      have h3 : (1 : ℝ) ≤ (d : ℝ) ^ σ :=
        Real.one_le_rpow (by exact_mod_cast hd0) (by linarith)
      exact inv_le_one_of_one_le₀ h3
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0]
    refine (mul_le_mul h2 h1 (norm_nonneg _) (inv_nonneg.mpr htot0.le)).trans ?_
    rw [← mul_assoc, inv_mul_cancel₀ htot0.ne', one_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    exact_mod_cast Nat.le_of_dvd hqk hr'q
  have hfinal : ((q ^ k : ℕ) : ℝ) * Real.exp (W + 6)
      ≤ ((q ^ k : ℕ) : ℝ) * Real.exp (6 + 2 * K₃) * Real.exp (K₃ * Real.sqrt (Real.log L)) := by
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _)
    have : K₃ * (Real.sqrt (Real.log L) + 2) = K₃ * Real.sqrt (Real.log L) + 2 * K₃ := by ring
    linarith
  have hone : 1 ≤ Real.exp (K₃ * Real.sqrt (Real.log L)) :=
    Real.one_le_exp (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hmain' : 2 * C₀ ≤ 2 * C₀ * Real.exp (K₃ * Real.sqrt (Real.log L)) :=
    le_mul_of_one_le_right (by linarith) hone
  refine (norm_add_le _ _).trans ?_
  have hsum := add_le_add (hmain.trans hmain') (hrest.trans hfinal)
  refine hsum.trans (le_of_eq ?_)
  rw [hK₂]
  ring

/-- Target of card M04E, obtained from the uniform form. -/
theorem equidistribution {g : ℕ → ℂ} (hg : IsCompletelyMultiplicative g)
    (hgunit : ∀ n : ℕ, 1 ≤ n → ‖g n‖ = 1)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ)
    {X A : ℝ} {k : ℕ} (hX : 3 ≤ X) (hk : 1 ≤ k) (hA : 1 ≤ A)
    (hgap : pret1 (hFac g χ t) X ≤ A) :
    ∃ K₁ K₂ : ℝ, 0 < K₁ ∧ 0 ≤ K₂ ∧
      (∀ r : ℕ, r ∣ q ^ k → ∀ b : ℕ,
          ‖classSum (hFac g χ t) X r b
              - Complex.ofReal ((1 : ℝ) / (r : ℝ)) * classSum (hFac g χ t) X 1 1‖
            ≤ K₂ * Real.exp (Real.sqrt (Real.log (Real.log X)))) ∧
      K₁ * Real.log X ≤ ‖classSum (hFac g χ t) X 1 1‖ :=
  equidistribution_of_uniform equidistribution_uniform hg hgunit χ t hX hk hA hgap

end ErdosDiscrepancy.Impl.BorweinChoiCoons
