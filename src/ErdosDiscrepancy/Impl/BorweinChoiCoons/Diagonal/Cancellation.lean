import ErdosDiscrepancy.Impl.BorweinChoiCoons.Basic
import SelbergSieve.Impl.GreenTao.ChenCount.SiftedLower.BFI.BombieriVinogradov.LargeSieve.GaussSum

/-!
# Granville's perfect cancellation (`§4`, eq. `(4.7)`–`(4.9)` of `arXiv:1509.05363`)

For any modulus `M` with `q ∣ M` whose prime factors all divide `q`, we define the `M`-periodic
truncation `FMod g χ t M n = ∑_{d ∣ M/q} χ̃(d) · 1_{d ∣ n} χ(n/d)` and prove:
1. `FMod` is `M`-periodic, bounded by `1` in norm, and agrees with `χ̃(n)` whenever
   `v_p(n) ≤ v_p(M/q)` for all primes `p ∣ q`.
2. Using the Gauss-sum Fourier expansion of a primitive Dirichlet character `χ` mod `q`
   (`Selberg.LargeSieve.mul_charGaussSum_inv`), the pieces `a ↦ 1_{d ∣ a+m} χ((a+m)/d)` for
   distinct `d₁ ≠ d₂` dividing `M/q` are strictly orthogonal over `a ∈ [1, M]` (Granville's
   perfect cancellation).
3. Consequently, `∑_{a=1}^M ‖∑_{m=1}^L FMod(a+m)‖² = ∑_{d ∣ M/q} ∑_{a=1}^M ‖∑_{m=1, d∣a+m}^L χ((a+m)/d)‖²`.
-/

noncomputable section

open scoped BigOperators Classical
open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Impl.BorweinChoiCoons
open Selberg.LargeSieve

namespace ErdosDiscrepancy.Impl.BorweinChoiCoons.Diagonal

/-- The piece `n ↦ 1_{d ∣ n} · χ(n / d)`. -/
def chiPart (q : ℕ) (χ : DirichletCharacter ℂ q) (d n : ℕ) : ℂ :=
  if d ∣ n then χ ((n / d : ℕ) : ZMod q) else 0

/-- The `M`-periodic truncation `∑_{d ∣ M/q} χ̃(d) · 1_{d ∣ n} · χ(n / d)`. -/
def FMod (g : ℕ → ℂ) {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (M n : ℕ) : ℂ :=
  ∑ d ∈ (M / q).divisors, tildeChi g χ t d * chiPart q χ d n

lemma mul_star_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  change z * starRingEnd ℂ z = _
  rw [Complex.mul_conj, Complex.normSq_eq_abs, ← Complex.norm_eq_abs]

/-- A primitive character modulo `q ≥ 2` forces `q ≥ 3` (there is no primitive character mod `2`). -/
lemma three_le_of_primitive {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hprim : χ.IsPrimitive) (hq2 : 2 ≤ q) : 3 ≤ q := by
  by_contra hlt
  have hqeq : q = 2 := by omega
  subst hqeq
  have hsum := sum_primitive_fiber_eq_zero hprim (one_dvd 2) (by norm_num) (0 : ZMod 1)
  have hfilt : Finset.univ.filter (fun b : ZMod 2 => ZMod.castHom (one_dvd 2) (ZMod 1) b = 0) =
      Finset.univ := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact Subsingleton.elim _ _
  rw [hfilt] at hsum
  have h2 : ∑ b : ZMod 2, χ b = χ 0 + χ 1 := by
    change ∑ b : Fin 2, χ b = χ 0 + χ 1
    rw [Fin.sum_univ_two]
  rw [h2, MulChar.map_nonunit χ (by simp : ¬ IsUnit (0 : ZMod 2)), map_one, zero_add] at hsum
  exact one_ne_zero hsum

/-- `tildeChi` agrees with `χ` on positive integers coprime to `q`. -/
lemma tildeChi_eq_chi_of_coprime (g : ℕ → ℂ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (t : ℝ) {n : ℕ} (hn : 1 ≤ n) (hcop : Nat.Coprime n q) :
    tildeChi g χ t n = χ (n : ZMod q) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h1 : n = 1
    · subst h1
      rw [(tildeChi_isCompletelyMultiplicative g χ t).1, Nat.cast_one, map_one]
    · have hp : n.minFac.Prime := Nat.minFac_prime h1
      obtain ⟨m, hm⟩ := Nat.minFac_dvd n
      have hm1 : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with rfl | hpos
        · simp at hm; omega
        · exact hpos
      have hmlt : m < n := by
        have := Nat.mul_le_mul_right m hp.two_le
        omega
      have hpcop : Nat.Coprime n.minFac q :=
        hcop.coprime_dvd_left (Nat.minFac_dvd n)
      have hmcop : Nat.Coprime m q :=
        hcop.coprime_dvd_left ⟨n.minFac, by rw [mul_comm, ← hm]⟩
      have hpndvd : ¬ n.minFac ∣ q := fun hd => by
        have := (Nat.Prime.coprime_iff_not_dvd hp).mp hpcop
        exact this hd
      rw [hm, (tildeChi_isCompletelyMultiplicative g χ t).2 _ _ hp.one_le hm1,
        tildeChi_prime_of_not_dvd χ t hpndvd hp, ih m hmlt hm1 hmcop,
        Nat.cast_mul, map_mul]

/-- `chiPart q χ d` is periodic of period `M` whenever `d * q ∣ M`. -/
lemma chiPart_periodic {q d M : ℕ} (χ : DirichletCharacter ℂ q) (hd : 1 ≤ d) (hdq : d * q ∣ M)
    (n : ℕ) : chiPart q χ d (n + M) = chiPart q χ d n := by
  obtain ⟨c, hc⟩ := hdq
  have hdM : d ∣ M := ⟨q * c, by rw [hc]; ring⟩
  have hiff : d ∣ n + M ↔ d ∣ n := by
    constructor
    · intro h; exact (Nat.dvd_add_left hdM).mp h
    · intro h; exact dvd_add h hdM
  unfold chiPart
  by_cases h : d ∣ n
  · rw [if_pos (hiff.mpr h), if_pos h]
    have hdiv : (n + M) / d = n / d + q * c := by
      have hM : M = d * (q * c) := by rw [hc]; ring
      rw [hM, Nat.add_mul_div_left _ _ (by omega : 0 < d)]
    rw [hdiv]
    push_cast
    simp [ZMod.natCast_self]
  · rw [if_neg (mt hiff.mp h), if_neg h]

lemma FMod_periodic (g : ℕ → ℂ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ)
    {M : ℕ} (hqM : q ∣ M) (n : ℕ) : FMod g χ t M (n + M) = FMod g χ t M n := by
  unfold FMod
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd_dvd : d ∣ M / q := (Nat.mem_divisors.mp hd).1
  have hMq_ne : M / q ≠ 0 := (Nat.mem_divisors.mp hd).2
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_dvd_iff] at hd_dvd; exact hMq_ne hd_dvd
  have hdq : d * q ∣ M := by
    obtain ⟨e, he⟩ := hd_dvd
    refine ⟨e, ?_⟩
    have hM : M = (M / q) * q := (Nat.div_mul_cancel hqM).symm
    calc M = (M / q) * q := hM
      _ = d * e * q := by rw [he]
      _ = d * q * e := by ring
  rw [chiPart_periodic χ hd1 hdq n]

/-- If `d ∣ M / q` and `chiPart q χ d n ≠ 0` (where every prime factor of `M` divides `q`),
then `d` is uniquely determined by `n`: `d.factorization p = if p ∣ q then n.factorization p else 0`. -/
lemma factorization_eq_of_chiPart_ne_zero {q M d n : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hqM : q ∣ M) (hMprimes : ∀ p : ℕ, p.Prime → p ∣ M → p ∣ q)
    (hd : d ∈ (M / q).divisors) (hn : 1 ≤ n) (hne : chiPart q χ d n ≠ 0) :
    ∀ p : ℕ, d.factorization p = if p ∣ q then n.factorization p else 0 := by
  unfold chiPart at hne
  have hdn : d ∣ n := by
    by_contra h; rw [if_neg h] at hne; exact hne rfl
  rw [if_pos hdn] at hne
  have hunit : IsUnit (((n / d : ℕ) : ZMod q)) := by
    by_contra hnu
    exact hne (MulChar.map_nonunit χ hnu)
  have hcop : Nat.Coprime (n / d) q := (ZMod.isUnit_iff_coprime (n / d) q).mp hunit
  have hd_dvd_Mq : d ∣ M / q := (Nat.mem_divisors.mp hd).1
  have hMq_ne : M / q ≠ 0 := (Nat.mem_divisors.mp hd).2
  have hd_ne : d ≠ 0 := fun h0 => by rw [h0, zero_dvd_iff] at hd_dvd_Mq; exact hMq_ne hd_dvd_Mq
  have hnd_ne : n / d ≠ 0 := Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (by omega) hdn) (Nat.pos_of_ne_zero hd_ne))
  have hd_dvd_M : d ∣ M := hd_dvd_Mq.trans (Nat.div_dvd_of_dvd hqM)
  intro p
  by_cases hp : p.Prime
  · by_cases hpq : p ∣ q
    · rw [if_pos hpq]
      have hpnd : ¬ p ∣ n / d := fun h => by
        have := (Nat.Prime.coprime_iff_not_dvd hp).mp (hcop.coprime_dvd_right hpq).symm
        exact this h
      have hfac_nd : (n / d).factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd hpnd
      have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hdn).symm
      have hadd := congrArg (fun f : ℕ →₀ ℕ => f p) (Nat.factorization_mul hd_ne hnd_ne)
      dsimp only at hadd
      rw [← hmul, Finsupp.add_apply, hfac_nd, add_zero] at hadd
      exact hadd.symm
    · rw [if_neg hpq]
      have hpd : ¬ p ∣ d := fun h => hpq (hMprimes p hp (h.trans hd_dvd_M))
      exact Nat.factorization_eq_zero_of_not_dvd hpd
  · split_ifs <;> simp [Nat.factorization_eq_zero_of_non_prime _ hp]

lemma norm_FMod_le_one {g : ℕ → ℂ} (hgunit : ∀ n : ℕ, 1 ≤ n → ‖g n‖ = 1)
    {q M : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ)
    (hqM : q ∣ M) (hMprimes : ∀ p : ℕ, p.Prime → p ∣ M → p ∣ q)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖FMod g χ t M n‖ ≤ 1 := by
  unfold FMod
  by_cases hex : ∃ d ∈ (M / q).divisors, chiPart q χ d n ≠ 0
  · obtain ⟨d₀, hd₀, hne₀⟩ := hex
    have huniq : ∀ d ∈ (M / q).divisors, d ≠ d₀ →
        tildeChi g χ t d * chiPart q χ d n = 0 := by
      intro d hd hne
      by_cases hcz : chiPart q χ d n = 0
      · rw [hcz, mul_zero]
      · exfalso
        apply hne
        have hfac1 := factorization_eq_of_chiPart_ne_zero hqM hMprimes hd hn hcz
        have hfac2 := factorization_eq_of_chiPart_ne_zero hqM hMprimes hd₀ hn hne₀
        have hd_ne : d ≠ 0 := by
          intro h0; rw [h0] at hd; exact (Nat.mem_divisors.mp hd).2 (zero_dvd_iff.mp (Nat.mem_divisors.mp hd).1)
        have hd₀_ne : d₀ ≠ 0 := by
          intro h0; rw [h0] at hd₀; exact (Nat.mem_divisors.mp hd₀).2 (zero_dvd_iff.mp (Nat.mem_divisors.mp hd₀).1)
        exact Nat.eq_of_factorization_eq hd_ne hd₀_ne fun p => (hfac1 p).trans (hfac2 p).symm
    rw [Finset.sum_eq_single d₀ huniq (fun h => absurd hd₀ h)]
    have hd₀_pos : 1 ≤ d₀ := by
      refine Nat.pos_of_ne_zero fun h0 => ?_
      rw [h0] at hd₀
      exact (Nat.mem_divisors.mp hd₀).2 (zero_dvd_iff.mp (Nat.mem_divisors.mp hd₀).1)
    rw [norm_mul, tildeChi_norm_one hgunit χ t hd₀_pos, one_mul]
    unfold chiPart
    split_ifs
    · exact dirichletChar_norm_le_one χ _
    · rw [norm_zero]; exact zero_le_one
  · push_neg at hex
    have hzero : ∑ d ∈ (M / q).divisors, tildeChi g χ t d * chiPart q χ d n = 0 :=
      Finset.sum_eq_zero fun d hd => by rw [hex d hd, mul_zero]
    rw [hzero, norm_zero]
    exact zero_le_one

/-- `FMod g χ t M n = tildeChi g χ t n` whenever `v_p(n) ≤ v_p(M/q)` for all primes `p ∣ q`. -/
lemma FMod_eq_tildeChi {g : ℕ → ℂ} {q M : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ)
    (hqM : q ∣ M) (hM0 : M ≠ 0) (hMprimes : ∀ p : ℕ, p.Prime → p ∣ M → p ∣ q)
    {n : ℕ} (hn : 1 ≤ n)
    (hv : ∀ p ∈ q.primeFactors, n.factorization p ≤ (M / q).factorization p) :
    FMod g χ t M n = tildeChi g χ t n := by
  have hMq_pos : 0 < M / q := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hM0) hqM)
    (Nat.pos_of_ne_zero (NeZero.ne q))
  have hMq_ne : M / q ≠ 0 := hMq_pos.ne'
  set d₀ := Nat.gcd n (M / q) with hd₀_def
  have hd₀_dvd_n : d₀ ∣ n := Nat.gcd_dvd_left n (M / q)
  have hd₀_dvd_Mq : d₀ ∣ M / q := Nat.gcd_dvd_right n (M / q)
  have hd₀_mem : d₀ ∈ (M / q).divisors := Nat.mem_divisors.mpr ⟨hd₀_dvd_Mq, hMq_ne⟩
  have hd₀_pos : 1 ≤ d₀ := Nat.gcd_pos_of_pos_right n hMq_pos
  have hd₀_ne : d₀ ≠ 0 := by omega
  have hnd_pos : 1 ≤ n / d₀ := Nat.div_pos (Nat.le_of_dvd (by omega) hd₀_dvd_n) hd₀_pos
  have hnd_ne : n / d₀ ≠ 0 := by omega
  have hcop : Nat.Coprime (n / d₀) q := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    set p := (Nat.gcd (n / d₀) q).minFac
    have hp : p.Prime := Nat.minFac_prime hne
    have hp_dvd_nd : p ∣ n / d₀ := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
    have hp_dvd_q : p ∣ q := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
    have hp_mem : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hp_dvd_q, NeZero.ne q⟩
    have hle : n.factorization p ≤ (M / q).factorization p := hv p hp_mem
    have hfac_d₀ : d₀.factorization p = min (n.factorization p) ((M / q).factorization p) := by
      rw [hd₀_def, Nat.factorization_gcd (by omega) hMq_ne, Finsupp.inf_apply]
    rw [min_eq_left hle] at hfac_d₀
    have hmul : n = d₀ * (n / d₀) := (Nat.mul_div_cancel' hd₀_dvd_n).symm
    have hadd := congrArg (fun f : ℕ →₀ ℕ => f p) (Nat.factorization_mul hd₀_ne hnd_ne)
    dsimp only at hadd
    rw [← hmul, Finsupp.add_apply, hfac_d₀] at hadd
    have hp_pos : 1 ≤ (n / d₀).factorization p :=
      Nat.Prime.factorization_pos_of_dvd hp hnd_ne hp_dvd_nd
    omega
  have hchi₀ : chiPart q χ d₀ n = χ ((n / d₀ : ℕ) : ZMod q) := if_pos hd₀_dvd_n
  have hchi₀_ne : chiPart q χ d₀ n ≠ 0 := by
    rw [hchi₀]
    have hunit : IsUnit (((n / d₀ : ℕ) : ZMod q)) := (ZMod.isUnit_iff_coprime _ _).mpr hcop
    obtain ⟨u, hu⟩ := hunit
    rw [← hu]
    intro h0
    have hn1 := DirichletCharacter.unit_norm_eq_one χ u
    rw [h0, norm_zero] at hn1
    norm_num at hn1
  unfold FMod
  rw [Finset.sum_eq_single d₀]
  · rw [hchi₀, ← tildeChi_eq_chi_of_coprime g χ t hnd_pos hcop,
      ← (tildeChi_isCompletelyMultiplicative g χ t).2 d₀ (n / d₀) hd₀_pos hnd_pos,
      Nat.mul_div_cancel' hd₀_dvd_n]
  · intro d hd hne
    by_cases hcz : chiPart q χ d n = 0
    · rw [hcz, mul_zero]
    · exfalso
      apply hne
      have hfac1 := factorization_eq_of_chiPart_ne_zero hqM hMprimes hd hn hcz
      have hfac2 := factorization_eq_of_chiPart_ne_zero hqM hMprimes hd₀_mem hn hchi₀_ne
      have hd_ne : d ≠ 0 := fun h0 => by
        rw [h0] at hd; exact (Nat.mem_divisors.mp hd).2 (zero_dvd_iff.mp (Nat.mem_divisors.mp hd).1)
      exact Nat.eq_of_factorization_eq hd_ne hd₀_ne fun p => (hfac1 p).trans (hfac2 p).symm
  · intro h; exact absurd hd₀_mem h

/-- Fourier expansion of `1_{d ∣ n} χ(n / d)` via the Gauss sum of a primitive character `χ`. -/
lemma chiPart_fourier {q d : ℕ} [NeZero q] [NeZero d] {χ : DirichletCharacter ℂ q}
    (hprim : χ.IsPrimitive) (n : ℕ) :
    chiPart q χ d n * charGaussSum χ⁻¹ * (d : ℂ) =
      ∑ u : (ZMod q)ˣ, χ⁻¹ (u : ZMod q) *
        ∑ j : ZMod d, e (((u : ZMod q).val + q * j.val : ℕ) * (n : ℝ) / ((d * q : ℕ) : ℝ)) := by
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hinner : ∀ u : (ZMod q)ˣ,
      ∑ j : ZMod d, e (((u : ZMod q).val + q * j.val : ℕ) * (n : ℝ) / ((d * q : ℕ) : ℝ)) =
        e (((u : ZMod q).val : ℝ) * (n : ℝ) / ((d * q : ℕ) : ℝ)) *
          (if d ∣ n then (d : ℂ) else 0) := by
    intro u
    have hterm : ∀ j : ZMod d,
        e (((u : ZMod q).val + q * j.val : ℕ) * (n : ℝ) / ((d * q : ℕ) : ℝ)) =
          e (((u : ZMod q).val : ℝ) * (n : ℝ) / ((d * q : ℕ) : ℝ)) *
            eMod d (j * (n : ZMod d)) := by
      intro j
      have harg : (((u : ZMod q).val + q * j.val : ℕ) : ℝ) * (n : ℝ) / ((d * q : ℕ) : ℝ) =
          ((u : ZMod q).val : ℝ) * (n : ℝ) / ((d * q : ℕ) : ℝ) +
            ((j.val * n : ℕ) : ℝ) / (d : ℝ) := by
        push_cast
        field_simp
        ring
      rw [harg, e_add, ← eMod_natCast (q := d) (j.val * n)]
      congr 2
      rw [Nat.cast_mul, ZMod.natCast_zmod_val]
    simp_rw [hterm, ← Finset.mul_sum, sum_eMod_eq]
    congr 1
    by_cases hdn : d ∣ n
    · rw [if_pos hdn, if_pos ((ZMod.natCast_zmod_eq_zero_iff_dvd n d).mpr hdn)]
    · rw [if_neg hdn, if_neg (mt (ZMod.natCast_zmod_eq_zero_iff_dvd n d).mp hdn)]
  simp_rw [hinner]
  unfold chiPart
  by_cases hdn : d ∣ n
  · rw [if_pos hdn]
    simp_rw [if_pos hdn, ← mul_assoc, ← Finset.sum_mul]
    congr 1
    rw [mul_charGaussSum_inv hprim ((n / d : ℕ) : ZMod q)]
    rw [sum_zmod_eq_sum_units (fun b => χ⁻¹ b * eMod q (((n / d : ℕ) : ZMod q) * b)) (fun b hb => by
      dsimp only
      rw [MulChar.map_nonunit χ⁻¹ hb, zero_mul])]
    refine Finset.sum_congr rfl fun u _ => ?_
    congr 1
    have hn_eq : (n : ℝ) = (d : ℝ) * ((n / d : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' hdn).symm
    rw [show (u : ZMod q) = ((u : ZMod q).val : ZMod q) from (ZMod.natCast_zmod_val _).symm,
      eMod_natCast_mul]
    congr 1
    rw [hn_eq]
    push_cast
    field_simp
    ring
  · rw [if_neg hdn, zero_mul, zero_mul]
    simp [hdn]

lemma coprime_freq {q d : ℕ} [NeZero q]
    (hdprimes : ∀ p : ℕ, p.Prime → p ∣ d → p ∣ q) (u : (ZMod q)ˣ) (j : ZMod d) :
    Nat.Coprime ((u : ZMod q).val + q * j.val) (d * q) := by
  have hucop : Nat.Coprime (u : ZMod q).val q := by
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
    exact u.isUnit
  have hqcop : Nat.Coprime ((u : ZMod q).val + q * j.val) q := by
    simpa [mul_comm] using (Nat.coprime_add_mul_right_left (u : ZMod q).val q j.val).mpr hucop
  refine Nat.Coprime.mul_right ?_ hqcop
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  set p := (Nat.gcd ((u : ZMod q).val + q * j.val) d).minFac
  have hp : p.Prime := Nat.minFac_prime hne
  have hp1 : p ∣ (u : ZMod q).val + q * j.val := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
  have hp2 : p ∣ d := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
  have hpq : p ∣ q := hdprimes p hp hp2
  exact ((Nat.Prime.coprime_iff_not_dvd hp).mp (hqcop.coprime_dvd_right hpq).symm) hp1

/-- Two reduced fractions `ξ₁ / (d₁ q)` and `ξ₂ / (d₂ q)` with `d₁ ≠ d₂` are never congruent mod `1`. -/
lemma freq_diff_not_dvd {q M d₁ d₂ ξ₁ ξ₂ : ℕ} (hM0 : M ≠ 0)
    (hd₁ : d₁ * q ∣ M) (hd₂ : d₂ * q ∣ M) (hne : d₁ ≠ d₂)
    (hcop₁ : Nat.Coprime ξ₁ (d₁ * q)) (hcop₂ : Nat.Coprime ξ₂ (d₂ * q)) :
    ¬ ((M : ℤ) ∣ ((M / (d₁ * q) * ξ₁ : ℕ) : ℤ) - ((M / (d₂ * q) * ξ₂ : ℕ) : ℤ)) := by
  intro ⟨k, hk⟩
  have hM1 : (M : ℤ) = ((M / (d₁ * q) : ℕ) : ℤ) * ((d₁ * q : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_mul_cancel hd₁).symm
  have hM2 : (M : ℤ) = ((M / (d₂ * q) : ℕ) : ℤ) * ((d₂ * q : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_mul_cancel hd₂).symm
  have hmul : (M : ℤ) * ((d₁ : ℤ) * (d₂ : ℤ) * (q : ℤ) * k) =
      (M : ℤ) * ((d₂ : ℤ) * (ξ₁ : ℤ) - (d₁ : ℤ) * (ξ₂ : ℤ)) := by
    calc (M : ℤ) * ((d₁ : ℤ) * (d₂ : ℤ) * (q : ℤ) * k)
        = (M : ℤ) * k * ((d₁ : ℤ) * (d₂ : ℤ) * (q : ℤ)) := by ring
      _ = (((M / (d₁ * q) * ξ₁ : ℕ) : ℤ) - ((M / (d₂ * q) * ξ₂ : ℕ) : ℤ)) *
            ((d₁ : ℤ) * (d₂ : ℤ) * (q : ℤ)) := by rw [← hk]
      _ = (((M / (d₁ * q) : ℕ) : ℤ) * ((d₁ * q : ℕ) : ℤ)) * ((d₂ : ℤ) * (ξ₁ : ℤ)) -
          (((M / (d₂ * q) : ℕ) : ℤ) * ((d₂ * q : ℕ) : ℤ)) * ((d₁ : ℤ) * (ξ₂ : ℤ)) := by
            push_cast; ring
      _ = (M : ℤ) * ((d₂ : ℤ) * (ξ₁ : ℤ) - (d₁ : ℤ) * (ξ₂ : ℤ)) := by
            rw [← hM1, ← hM2]; ring
  have hMZ : (M : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hM0
  have heq : (d₁ : ℤ) * (d₂ : ℤ) * (q : ℤ) * k = (d₂ : ℤ) * (ξ₁ : ℤ) - (d₁ : ℤ) * (ξ₂ : ℤ) :=
    mul_left_cancel₀ hMZ hmul
  have hd1_dvd : d₁ ∣ d₂ := by
    have h1 : (d₁ : ℤ) ∣ (d₂ : ℤ) * (ξ₁ : ℤ) :=
      ⟨(d₂ : ℤ) * (q : ℤ) * k + (ξ₂ : ℤ), by linarith⟩
    have h1n : d₁ ∣ d₂ * ξ₁ := Int.natCast_dvd_natCast.mp (by simpa [Nat.cast_mul] using h1)
    exact (Nat.Coprime.dvd_of_dvd_mul_right (hcop₁.coprime_dvd_right (dvd_mul_right d₁ q)).symm h1n)
  have hd2_dvd : d₂ ∣ d₁ := by
    have h2 : (d₂ : ℤ) ∣ (d₁ : ℤ) * (ξ₂ : ℤ) :=
      ⟨(ξ₁ : ℤ) - (d₁ : ℤ) * (q : ℤ) * k, by linarith⟩
    have h2n : d₂ ∣ d₁ * ξ₂ := Int.natCast_dvd_natCast.mp (by simpa [Nat.cast_mul] using h2)
    exact (Nat.Coprime.dvd_of_dvd_mul_right (hcop₂.coprime_dvd_right (dvd_mul_right d₂ q)).symm h2n)
  exact hne (Nat.dvd_antisymm hd1_dvd hd2_dvd)

/-- Reindexing a sum over `Finset.Icc 1 M` to `ZMod M`. -/
lemma sum_Icc_eq_sum_zmod {β : Type*} [AddCommMonoid β] {M : ℕ} [NeZero M] (F : ZMod M → β) :
    ∑ a ∈ Finset.Icc 1 M, F (a : ZMod M) = ∑ x : ZMod M, F x := by
  have hMpos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  refine Finset.sum_bij (fun a _ => (a : ZMod M)) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro a ha b hb hab
    rw [Finset.mem_Icc] at ha hb
    have hmod : a % M = b % M := by
      have := congrArg ZMod.val hab
      simpa [ZMod.val_natCast] using this
    by_cases haM : a = M <;> by_cases hbM : b = M
    · rw [haM, hbM]
    · rw [haM, Nat.mod_self, Nat.mod_eq_of_lt (by omega : b < M)] at hmod; omega
    · rw [hbM, Nat.mod_self, Nat.mod_eq_of_lt (by omega : a < M)] at hmod; omega
    · rwa [Nat.mod_eq_of_lt (by omega : a < M), Nat.mod_eq_of_lt (by omega : b < M)] at hmod
  · intro x _
    by_cases hx : x = 0
    · refine ⟨M, Finset.mem_Icc.mpr ⟨hMpos, le_rfl⟩, ?_⟩
      simp [hx]
    · have hxpos : 1 ≤ x.val := Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero x).mp hx)
      refine ⟨x.val, Finset.mem_Icc.mpr ⟨hxpos, (ZMod.val_lt x).le⟩, ZMod.natCast_zmod_val x⟩

/-- Granville's perfect cancellation (`§4`, eq. `(4.9)` of `arXiv:1509.05363`):
for `d₁ ≠ d₂` dividing `M / q`, the pieces `a ↦ 1_{d_i ∣ a+m_i} χ((a+m_i)/d_i)` are orthogonal
over `a ∈ [1, M]`. -/
theorem granville_cancellation {q M d₁ d₂ : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hprim : χ.IsPrimitive) (hqM : q ∣ M) (hM0 : M ≠ 0)
    (hMprimes : ∀ p : ℕ, p.Prime → p ∣ M → p ∣ q)
    (hd₁ : d₁ ∣ M / q) (hd₂ : d₂ ∣ M / q) (hne : d₁ ≠ d₂) (m₁ m₂ : ℕ) :
    ∑ a ∈ Finset.Icc 1 M, chiPart q χ d₁ (a + m₁) * star (chiPart q χ d₂ (a + m₂)) = 0 := by
  haveI : NeZero M := ⟨hM0⟩
  have hMq_ne : M / q ≠ 0 := by
    have hpos : 0 < M / q := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hM0) hqM)
      (Nat.pos_of_ne_zero (NeZero.ne q))
    exact hpos.ne'
  have hd₁_ne : d₁ ≠ 0 := fun h0 => by rw [h0, zero_dvd_iff] at hd₁; exact hMq_ne hd₁
  have hd₂_ne : d₂ ≠ 0 := fun h0 => by rw [h0, zero_dvd_iff] at hd₂; exact hMq_ne hd₂
  haveI : NeZero d₁ := ⟨hd₁_ne⟩
  haveI : NeZero d₂ := ⟨hd₂_ne⟩
  have hd₁q : d₁ * q ∣ M := by
    obtain ⟨e, he⟩ := hd₁
    refine ⟨e, ?_⟩
    calc M = (M / q) * q := (Nat.div_mul_cancel hqM).symm
      _ = d₁ * e * q := by rw [he]
      _ = d₁ * q * e := by ring
  have hd₂q : d₂ * q ∣ M := by
    obtain ⟨e, he⟩ := hd₂
    refine ⟨e, ?_⟩
    calc M = (M / q) * q := (Nat.div_mul_cancel hqM).symm
      _ = d₂ * e * q := by rw [he]
      _ = d₂ * q * e := by ring
  have htau_ne : charGaussSum χ⁻¹ ≠ 0 := by
    intro h0
    have hn := norm_sq_charGaussSum_inv hprim
    rw [h0, norm_zero, zero_pow (by norm_num)] at hn
    have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
    linarith
  set C₁ : ℂ := charGaussSum χ⁻¹ * (d₁ : ℂ)
  set C₂ : ℂ := charGaussSum χ⁻¹ * (d₂ : ℂ)
  have hC₁ : C₁ ≠ 0 := mul_ne_zero htau_ne (Nat.cast_ne_zero.mpr hd₁_ne)
  have hC₂ : C₂ ≠ 0 := mul_ne_zero htau_ne (Nat.cast_ne_zero.mpr hd₂_ne)
  have hC : C₁ * star C₂ ≠ 0 := mul_ne_zero hC₁ (star_ne_zero.mpr hC₂)
  apply mul_left_cancel₀ hC
  rw [mul_zero, Finset.mul_sum]
  have hterm : ∀ a : ℕ,
      (C₁ * star C₂) * (chiPart q χ d₁ (a + m₁) * star (chiPart q χ d₂ (a + m₂))) =
        (chiPart q χ d₁ (a + m₁) * charGaussSum χ⁻¹ * (d₁ : ℂ)) *
          star (chiPart q χ d₂ (a + m₂) * charGaussSum χ⁻¹ * (d₂ : ℂ)) := fun a => by
    simp only [C₁, C₂, star_mul']
    ring
  simp_rw [hterm, chiPart_fourier hprim]
  -- Expand the finite sums over u₁, j₁, u₂, j₂ and bring the sum over `a` inside
  have hexpand : ∀ a : ℕ,
      (∑ u₁ : (ZMod q)ˣ, χ⁻¹ (u₁ : ZMod q) *
        ∑ j₁ : ZMod d₁, e (((u₁ : ZMod q).val + q * j₁.val : ℕ) * ((a + m₁ : ℕ) : ℝ) / ((d₁ * q : ℕ) : ℝ))) *
      star (∑ u₂ : (ZMod q)ˣ, χ⁻¹ (u₂ : ZMod q) *
        ∑ j₂ : ZMod d₂, e (((u₂ : ZMod q).val + q * j₂.val : ℕ) * ((a + m₂ : ℕ) : ℝ) / ((d₂ * q : ℕ) : ℝ))) =
      ∑ u₁ : (ZMod q)ˣ, ∑ j₁ : ZMod d₁, ∑ u₂ : (ZMod q)ˣ, ∑ j₂ : ZMod d₂,
        (χ⁻¹ (u₁ : ZMod q) * star (χ⁻¹ (u₂ : ZMod q)) *
          e (((u₁ : ZMod q).val + q * j₁.val : ℕ) * (m₁ : ℝ) / ((d₁ * q : ℕ) : ℝ)) *
          e (-(((u₂ : ZMod q).val + q * j₂.val : ℕ) * (m₂ : ℝ) / ((d₂ * q : ℕ) : ℝ)))) *
        e ((a : ℝ) * (((u₁ : ZMod q).val + q * j₁.val : ℕ) / ((d₁ * q : ℕ) : ℝ) -
          ((u₂ : ZMod q).val + q * j₂.val : ℕ) / ((d₂ * q : ℕ) : ℝ))) := by
    intro a
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u₁ _ => ?_
    have hmul₁ : χ⁻¹ (u₁ : ZMod q) *
        ∑ j₁ : ZMod d₁, e (((u₁ : ZMod q).val + q * j₁.val : ℕ) * ((a + m₁ : ℕ) : ℝ) / ((d₁ * q : ℕ) : ℝ)) =
      ∑ j₁ : ZMod d₁, χ⁻¹ (u₁ : ZMod q) *
        e (((u₁ : ZMod q).val + q * j₁.val : ℕ) * ((a + m₁ : ℕ) : ℝ) / ((d₁ * q : ℕ) : ℝ)) :=
      Finset.mul_sum _ _ _
    rw [hmul₁, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u₂ _ => ?_
    rw [star_mul', star_sum]
    have hmul₂ : star (χ⁻¹ (u₂ : ZMod q)) *
        ∑ j₂ : ZMod d₂, star (e (((u₂ : ZMod q).val + q * j₂.val : ℕ) * ((a + m₂ : ℕ) : ℝ) / ((d₂ * q : ℕ) : ℝ))) =
      ∑ j₂ : ZMod d₂, star (χ⁻¹ (u₂ : ZMod q)) *
        star (e (((u₂ : ZMod q).val + q * j₂.val : ℕ) * ((a + m₂ : ℕ) : ℝ) / ((d₂ * q : ℕ) : ℝ))) :=
      Finset.mul_sum _ _ _
    rw [hmul₂, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₂ _ => ?_
    rw [star_e]
    have h1 : (((u₁ : ZMod q).val + q * j₁.val : ℕ) : ℝ) * ((a + m₁ : ℕ) : ℝ) / ((d₁ * q : ℕ) : ℝ) =
        (((u₁ : ZMod q).val + q * j₁.val : ℕ) : ℝ) * (m₁ : ℝ) / ((d₁ * q : ℕ) : ℝ) +
          (a : ℝ) * ((((u₁ : ZMod q).val + q * j₁.val : ℕ) : ℝ) / ((d₁ * q : ℕ) : ℝ)) := by
      push_cast; ring
    have h2 : -((((u₂ : ZMod q).val + q * j₂.val : ℕ) : ℝ) * ((a + m₂ : ℕ) : ℝ) / ((d₂ * q : ℕ) : ℝ)) =
        -((((u₂ : ZMod q).val + q * j₂.val : ℕ) : ℝ) * (m₂ : ℝ) / ((d₂ * q : ℕ) : ℝ)) +
          (a : ℝ) * (-((((u₂ : ZMod q).val + q * j₂.val : ℕ) : ℝ) / ((d₂ * q : ℕ) : ℝ))) := by
      push_cast; ring
    rw [h1, h2, e_add, e_add]
    have h3 : e ((a : ℝ) * ((((u₁ : ZMod q).val + q * j₁.val : ℕ) : ℝ) / ((d₁ * q : ℕ) : ℝ) -
        (((u₂ : ZMod q).val + q * j₂.val : ℕ) : ℝ) / ((d₂ * q : ℕ) : ℝ))) =
      e ((a : ℝ) * ((((u₁ : ZMod q).val + q * j₁.val : ℕ) : ℝ) / ((d₁ * q : ℕ) : ℝ))) *
      e ((a : ℝ) * (-((((u₂ : ZMod q).val + q * j₂.val : ℕ) : ℝ) / ((d₂ * q : ℕ) : ℝ)))) := by
      rw [← e_add]; congr 1; ring
    rw [h3]; ring
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun u₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun u₂ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j₂ _ => ?_
  rw [← Finset.mul_sum]
  suffices hzero : ∑ a ∈ Finset.Icc 1 M,
      e ((a : ℝ) * ((((u₁ : ZMod q).val + q * j₁.val : ℕ) : ℝ) / ((d₁ * q : ℕ) : ℝ) -
        (((u₂ : ZMod q).val + q * j₂.val : ℕ) : ℝ) / ((d₂ * q : ℕ) : ℝ))) = 0 by
    rw [hzero, mul_zero]
  set ξ₁ : ℕ := (u₁ : ZMod q).val + q * j₁.val
  set ξ₂ : ℕ := (u₂ : ZMod q).val + q * j₂.val
  set δ : ℤ := ((M / (d₁ * q) * ξ₁ : ℕ) : ℤ) - ((M / (d₂ * q) * ξ₂ : ℕ) : ℤ)
  have hfreq : (((ξ₁ : ℝ) / ((d₁ * q : ℕ) : ℝ)) - ((ξ₂ : ℝ) / ((d₂ * q : ℕ) : ℝ))) =
      (δ : ℝ) / (M : ℝ) := by
    have hM1 : (M : ℝ) = ((M / (d₁ * q) : ℕ) : ℝ) * ((d₁ * q : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_mul_cancel hd₁q).symm
    have hM2 : (M : ℝ) = ((M / (d₂ * q) : ℕ) : ℝ) * ((d₂ * q : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_mul_cancel hd₂q).symm
    have hMR : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM0
    have hd₁qR : ((d₁ * q : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (mul_ne_zero hd₁_ne (NeZero.ne q))
    have hd₂qR : ((d₂ * q : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (mul_ne_zero hd₂_ne (NeZero.ne q))
    dsimp only [δ]
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, sub_div]
    congr 1
    · rw [div_eq_div_iff hd₁qR hMR, hM1]; push_cast; ring
    · rw [div_eq_div_iff hd₂qR hMR, hM2]; push_cast; ring
  have hterm_eMod : ∀ a : ℕ,
      e ((a : ℝ) * ((ξ₁ : ℝ) / ((d₁ * q : ℕ) : ℝ) - (ξ₂ : ℝ) / ((d₂ * q : ℕ) : ℝ))) =
        eMod M ((a : ZMod M) * (δ : ZMod M)) := fun a => by
    rw [hfreq, ← mul_div_assoc]
    have hcast : ((a : ZMod M) * (δ : ZMod M)) = (((a : ℤ) * δ : ℤ) : ZMod M) := by push_cast; rfl
    rw [hcast, eMod_intCast]
    push_cast
    rfl
  simp_rw [hterm_eMod]
  rw [sum_Icc_eq_sum_zmod (fun x : ZMod M => eMod M (x * (δ : ZMod M))), sum_eMod_eq]
  have hδ_ne : (δ : ZMod M) ≠ 0 := by
    rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hcop₁ := coprime_freq (fun p hp hpd => hMprimes p hp (hpd.trans (hd₁.trans (Nat.div_dvd_of_dvd hqM)))) u₁ j₁
    have hcop₂ := coprime_freq (fun p hp hpd => hMprimes p hp (hpd.trans (hd₂.trans (Nat.div_dvd_of_dvd hqM)))) u₂ j₂
    exact freq_diff_not_dvd hM0 hd₁q hd₂q hne hcop₁ hcop₂
  rw [if_neg hδ_ne]

/-- Diagonal identity (`§4`, eq. `(4.10)` of `arXiv:1509.05363`):
after expanding `‖∑_{m=1}^L FMod(a+m)‖²` and summing over `a ∈ [1, M]`, all off-diagonal terms
`d₁ ≠ d₂` vanish by Granville's perfect cancellation, and on the diagonal `‖χ̃(d)‖² = 1`. -/
theorem sum_norm_sq_FMod_eq_diag {g : ℕ → ℂ} (hgunit : ∀ n : ℕ, 1 ≤ n → ‖g n‖ = 1)
    {q M : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive) (t : ℝ)
    (hqM : q ∣ M) (hM0 : M ≠ 0) (hMprimes : ∀ p : ℕ, p.Prime → p ∣ M → p ∣ q) (L : ℕ) :
    ∑ a ∈ Finset.Icc 1 M, ‖∑ m ∈ Finset.Icc 1 L, FMod g χ t M (a + m)‖ ^ 2 =
      ∑ d ∈ (M / q).divisors, ∑ a ∈ Finset.Icc 1 M,
        ‖∑ m ∈ Finset.Icc 1 L, chiPart q χ d (a + m)‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_sum]
  simp_rw [Complex.ofReal_sum, ← mul_star_eq_norm_sq]
  have hinner_eq : ∀ a : ℕ,
      ∑ m ∈ Finset.Icc 1 L, FMod g χ t M (a + m) =
        ∑ d ∈ (M / q).divisors, tildeChi g χ t d * ∑ m ∈ Finset.Icc 1 L, chiPart q χ d (a + m) := by
    intro a
    unfold FMod
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum]
  simp_rw [hinner_eq]
  have hexpand : ∀ a : ℕ,
      (∑ d ∈ (M / q).divisors, tildeChi g χ t d * ∑ m ∈ Finset.Icc 1 L, chiPart q χ d (a + m)) *
        star (∑ d ∈ (M / q).divisors, tildeChi g χ t d * ∑ m ∈ Finset.Icc 1 L, chiPart q χ d (a + m)) =
      ∑ d₁ ∈ (M / q).divisors, ∑ d₂ ∈ (M / q).divisors,
        (tildeChi g χ t d₁ * star (tildeChi g χ t d₂)) *
          ((∑ m ∈ Finset.Icc 1 L, chiPart q χ d₁ (a + m)) *
            star (∑ m ∈ Finset.Icc 1 L, chiPart q χ d₂ (a + m))) := by
    intro a
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d₂ _ => ?_
    rw [star_mul']; ring
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d₁ hd₁ => ?_
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single d₁]
  · rw [← Finset.mul_sum]
    have hd₁_pos : 1 ≤ d₁ := Nat.pos_of_ne_zero fun h0 => by
      rw [h0] at hd₁
      exact (Nat.mem_divisors.mp hd₁).2 (zero_dvd_iff.mp (Nat.mem_divisors.mp hd₁).1)
    rw [mul_star_eq_norm_sq, tildeChi_norm_one hgunit χ t hd₁_pos]
    norm_num
  · intro d₂ hd₂ hne
    rw [← Finset.mul_sum]
    suffices hzero : ∑ a ∈ Finset.Icc 1 M,
        (∑ m ∈ Finset.Icc 1 L, chiPart q χ d₁ (a + m)) *
          star (∑ m ∈ Finset.Icc 1 L, chiPart q χ d₂ (a + m)) = 0 by
      rw [hzero, mul_zero]
    have hexp2 : ∀ a : ℕ,
        (∑ m ∈ Finset.Icc 1 L, chiPart q χ d₁ (a + m)) *
          star (∑ m ∈ Finset.Icc 1 L, chiPart q χ d₂ (a + m)) =
        ∑ m₁ ∈ Finset.Icc 1 L, ∑ m₂ ∈ Finset.Icc 1 L,
          chiPart q χ d₁ (a + m₁) * star (chiPart q χ d₂ (a + m₂)) := fun a => by
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m₁ _ => ?_
      rw [Finset.mul_sum]
    simp_rw [hexp2]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun m₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun m₂ _ => ?_
    exact granville_cancellation hprim hqM hM0 hMprimes
      (Nat.mem_divisors.mp hd₁).1 (Nat.mem_divisors.mp hd₂).1 (Ne.symm hne) m₁ m₂
  · intro h; exact absurd hd₁ h

end ErdosDiscrepancy.Impl.BorweinChoiCoons.Diagonal

