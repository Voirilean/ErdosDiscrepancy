import ErdosDiscrepancy.Specs.LogAveragedElliott
import SelbergSieve.Impl.GreenTao.Envelope.Construction
import SelbergSieve.Impl.GreenTao.Restriction.Estimates

/-!
Lemma 3.7 of T. Tao, *The logarithmically averaged Chowla and Elliott conjectures for two-point
correlations* (`arXiv:1509.05422v4`): the exceptional frequency set `Ξ_H` has bounded size.
The input is the restriction theory of the Selberg sieve of Green and Tao for the linear form
`F(n) = n` with exponent `p = 4`.
-/

noncomputable section

open scoped Classical BigOperators
open ErdosDiscrepancy.Specs.Statements ErdosDiscrepancy.Specs.LogAveragedElliott Filter

namespace ErdosDiscrepancy.Impl.LogAveragedElliott

namespace RestrictionPrimesAux

/-- Coefficient of the single linear form `F(n) = n`. -/
abbrev fa : Fin 1 → ℤ := fun _ => 1

/-- Constant term of the single linear form `F(n) = n`. -/
abbrev fb : Fin 1 → ℤ := fun _ => 0

theorem formValue_id (n : ℤ) : Selberg.formValue fa fb n = n := by
  simp [Selberg.formValue]

theorem regular_id : Selberg.Regular fa fb := by
  refine ⟨le_rfl, fun _ => one_ne_zero, fun i j hij => (hij (Subsingleton.elim i j)).elim,
    fun q hq => ?_⟩
  rw [Selberg.density_pos_iff _ _ _ hq]
  rcases eq_or_lt_of_le hq with rfl | h1
  · exact ⟨0, by simp [Selberg.localClasses, Nat.coprime_one_left]⟩
  · exact ⟨1, by simp [Selberg.localClasses, formValue_id, h1]⟩

theorem height_id (N : ℕ) (hN : 1 ≤ N) : Selberg.HeightLE fa fb N :=
  fun _ => ⟨by simpa using hN, by simp⟩

theorem density_prime (p : ℕ) (hp : p.Prime) : Selberg.density fa fb p = 1 - 1 / (p : ℝ) := by
  have h : Selberg.localClasses fa fb p = (Finset.range p).filter p.Coprime := by
    unfold Selberg.localClasses
    refine Finset.filter_congr fun n _ => ?_
    rw [formValue_id, Int.natAbs_ofNat]
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.pos.ne'
  unfold Selberg.density
  rw [h, ← Nat.totient_eq_card_coprime, Nat.totient_prime hp, Nat.cast_sub hp.one_lt.le,
    Nat.cast_one]
  field_simp

theorem singularSeries_id : Selberg.singularSeries fa fb = 1 := by
  have h : ∀ p : Nat.Primes, Selberg.eulerFactor fa fb p = 1 := by
    intro p
    unfold Selberg.eulerFactor
    have h1 : (1 : ℝ) < p.val := by exact_mod_cast p.2.one_lt
    have h2 : 1 / (p.val : ℝ) < 1 := by
      rw [div_lt_one (by positivity)]
      exact h1
    rw [density_prime _ p.2, pow_one, div_self (sub_pos.2 h2).ne']
  unfold Selberg.singularSeries
  simp only [h, tprod_one]

theorem sifted_prime (p R : ℕ) (hp : p.Prime) (hR : R < p) : Selberg.Sifted fa fb R p := by
  intro d hd hdR
  rw [formValue_id, Int.natAbs_ofNat]
  exact (Nat.coprime_of_lt_prime hd (lt_of_le_of_lt hdR hR) hp).symm

/-- Chebyshev's bound from the primorial estimate. -/
theorem card_primes_mul_log_le (s : Finset ℕ) (n : ℕ) (t : ℝ) (ht : 1 ≤ t)
    (hs : ∀ p ∈ s, p.Prime ∧ p ≤ n ∧ t ≤ p) :
    (s.card : ℝ) * Real.log t ≤ n * Real.log 4 := by
  have hsub : s ⊆ (Finset.range (n + 1)).filter Nat.Prime := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (hs p hp).2.1, (hs p hp).1⟩
  have hprod : ∏ p ∈ s, p ≤ 4 ^ n :=
    (Finset.prod_le_prod_of_subset_of_one_le' hsub
      (fun p hp _ => (Finset.mem_filter.1 hp).2.one_lt.le)).trans (primorial_le_4_pow n)
  have hpos : (0 : ℝ) < ∏ p ∈ s, (p : ℝ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast (hs p hp).1.pos
  calc (s.card : ℝ) * Real.log t = ∑ _p ∈ s, Real.log t := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ s, Real.log (p : ℝ) :=
        Finset.sum_le_sum fun p hp =>
          Real.log_le_log (lt_of_lt_of_le one_pos ht) (hs p hp).2.2
    _ = Real.log (∏ p ∈ s, (p : ℝ)) :=
        (Real.log_prod _ _ fun p hp => by exact_mod_cast (hs p hp).1.pos.ne').symm
    _ ≤ Real.log ((4 : ℝ) ^ n) := Real.log_le_log hpos (by rw [← Nat.cast_prod]; exact_mod_cast hprod)
    _ = n * Real.log 4 := Real.log_pow _ _

theorem cyclicChar_intCast (N : ℕ) [NeZero N] (m : ℤ) :
    Selberg.cyclicChar (m : ZMod N) = Selberg.phase ((m : ℝ) / (N : ℝ)) := by
  have h1 : Selberg.cyclicChar (m : ZMod N) = (ZMod.toCircle (m : ZMod N) : ℂ) := by
    rw [ZMod.toCircle_apply]
    unfold Selberg.cyclicChar Selberg.phase
    congr 1
    push_cast
    ring
  rw [h1, ZMod.toCircle_intCast]
  unfold Selberg.phase
  congr 1
  push_cast
  ring

theorem stdExp_eq_phase (x : ℝ) : stdExp x = Selberg.phase x := by
  unfold stdExp Selberg.phase
  congr 1
  push_cast
  ring

/-- Multiplication by a nonzero integer on `ZMod H` has fibres of size at most `|h|`. -/
theorem card_le_of_mul_eq (H : ℕ) [NeZero H] (h : ℤ) (hh : h ≠ 0) (s : Finset (ZMod H))
    (hs : ∀ x ∈ s, ∀ y ∈ s, (h : ZMod H) * x = (h : ZMod H) * y) : s.card ≤ h.natAbs := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  have hpos : 0 < h.natAbs := Int.natAbs_pos.2 hh
  refine le_trans (Finset.card_le_card_of_injOn (fun x => x - x₀) (fun x hx => ?_)
    (fun x _ y _ hxy => sub_left_injective hxy))
    (IsAddCyclic.card_nsmul_eq_zero_le (α := ZMod H) hpos)
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
  have h0 : (h : ZMod H) * (x - x₀) = 0 := by
    rw [mul_sub, sub_eq_zero]
    exact hs x hx x₀ hx₀
  rw [nsmul_eq_mul]
  rcases Int.natAbs_eq h with e | e
  · have e' : ((h.natAbs : ℕ) : ZMod H) = (h : ZMod H) := by
      conv_rhs => rw [e]
      rw [Int.cast_natCast]
    rw [e', h0]
  · have e' : ((h.natAbs : ℕ) : ZMod H) = -(h : ZMod H) := by
      conv_rhs => rw [e]
      rw [Int.cast_neg, neg_neg, Int.cast_natCast]
    rw [e', neg_mul, h0, neg_zero]

end RestrictionPrimesAux

open RestrictionPrimesAux

/-- Lemma 3.7: the exceptional frequency set `Ξ_H` has size `O_{a,h,ε}(1)`. -/
theorem restriction_primes : RestrictionPrimesStatement := by
  intro a b h ε ha hh hε
  obtain ⟨c, B, R₁, hc, hB, hsieve⟩ := Selberg.enveloping_sieve_exists 1 le_rfl
  obtain ⟨C, N₀, R₀, hC, hres⟩ := Selberg.weighted_restriction_extension 1 le_rfl c 1 B hc
    one_pos hB (4 / 3) (by norm_num) (by norm_num)
  set M : ℕ := ⌈ε ^ 2⌉₊ + 1 with hM
  set K : ℝ := 160 * M * Real.log 4 / (ε ^ 2 * c) with hK
  have hMpos : 0 < M := Nat.succ_pos _
  have hεM : ε ^ 2 ≤ (M : ℝ) := by
    refine (Nat.le_ceil (ε ^ 2)).trans ?_
    exact_mod_cast Nat.le_succ _
  have htend : Tendsto (fun H : ℕ => (H : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ H : ℕ in atTop, N₀ ≤ H ∧
      ((max R₀ R₁ + 2 : ℕ) : ℝ) ≤ (H : ℝ) ^ (1 / 10 : ℝ) ∧
      2 * (M : ℝ) ^ (1 / 10 : ℝ) / ε ^ 2 < (H : ℝ) ^ (9 / 10 : ℝ) ∧
      20 * Real.log 2 ≤ Real.log (H : ℝ) ∧
      -2 * Real.log (ε ^ 2 / 2) ≤ Real.log (H : ℝ) := by
    have h10 := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 10 by norm_num)).comp htend
    have h90 := (tendsto_rpow_atTop (show (0 : ℝ) < 9 / 10 by norm_num)).comp htend
    have hlog := Real.tendsto_log_atTop.comp htend
    exact (eventually_ge_atTop N₀).and <|
      (h10.eventually_ge_atTop _).and <|
      (h90.eventually_gt_atTop _).and <|
      (hlog.eventually_ge_atTop _).and (hlog.eventually_ge_atTop _)
  obtain ⟨H₀, hH₀⟩ := eventually_atTop.1 hev
  refine ⟨(a : ℝ) * h.natAbs * (C ^ 4 * K ^ 2 / ε ^ 8) + 1, ?_, (max H₀ 1 : ℕ), ?_, ?_⟩
  · have : 0 ≤ (a : ℝ) * h.natAbs * (C ^ 4 * K ^ 2 / ε ^ 8) := by positivity
    linarith
  · exact_mod_cast le_max_right H₀ 1
  intro H hH haH g₁ g₂ hg₁ hg₂
  have hH' : max H₀ 1 ≤ H := by exact_mod_cast hH
  obtain ⟨hN₀, hR10, h90, hlog2, hlogε⟩ := hH₀ H (le_trans (le_max_left _ _) hH')
  have hH1 : 1 ≤ H := le_trans (le_max_right _ _) hH'
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH1
  haveI : NeZero H := ⟨by omega⟩
  haveI : NeZero a := ⟨by omega⟩
  set N : ℕ := M * H with hN
  have hNpos : 0 < N := Nat.mul_pos hMpos hH1
  haveI : NeZero N := ⟨hNpos.ne'⟩
  have hNr : (N : ℝ) = M * H := by rw [hN, Nat.cast_mul]
  set R : ℕ := ⌊(N : ℝ) ^ (1 / 10 : ℝ)⌋₊ with hR
  have hHN : H ≤ N := Nat.le_mul_of_pos_left H hMpos
  have hpow : (H : ℝ) ^ (1 / 10 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) :=
    Real.rpow_le_rpow hHpos.le (by exact_mod_cast hHN) (by norm_num)
  have hR2 : max R₀ R₁ + 2 ≤ R := Nat.le_floor (hR10.trans hpow)
  have hRle : (R : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) := Nat.floor_le (by positivity)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
  have hRN : R ≤ N := by
    have h1 : (N : ℝ) ^ (1 / 10 : ℝ) ≤ (N : ℝ) := by
      conv_rhs => rw [← Real.rpow_one (N : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    exact_mod_cast hRle.trans h1
  obtain ⟨v, hv⟩ := hsieve N R (by omega) hRN fa fb regular_id (height_id N hNpos)
  have hext := (hres N R (le_trans hN₀ hHN) (by omega) hRN (by rw [one_mul]; exact hRle) fa fb v
    regular_id (height_id N hNpos) hv).2
  rw [show (4 / 3 : ℝ) / (4 / 3 - 1) = 4 by norm_num] at hext
  have hlog2pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogH : 0 < Real.log (H : ℝ) := by linarith
  have hlogR : Real.log (H : ℝ) / 20 ≤ Real.log (R : ℝ) := by
    have h2 : (2 : ℝ) ≤ (H : ℝ) ^ (1 / 10 : ℝ) := by
      refine le_trans ?_ hR10
      exact_mod_cast Nat.le_add_left 2 _
    have h3 : (H : ℝ) ^ (1 / 10 : ℝ) / 2 ≤ (R : ℝ) := by
      have := Nat.lt_floor_add_one ((N : ℝ) ^ (1 / 10 : ℝ))
      rw [← hR] at this
      linarith
    have h4 : Real.log ((H : ℝ) ^ (1 / 10 : ℝ) / 2) ≤ Real.log (R : ℝ) :=
      Real.log_le_log (by positivity) h3
    rw [Real.log_div (by positivity) two_ne_zero, Real.log_rpow hHpos] at h4
    linarith
  have hlogRpos : 0 < Real.log (R : ℝ) := lt_of_lt_of_le (by positivity) hlogR
  -- the primes of `P_H`
  have hP : ∀ p ∈ primesPH ε H, p.Prime ∧ ε ^ 2 * (H : ℝ) / 2 ≤ p ∧ (p : ℝ) ≤ ε ^ 2 * H ∧
      p ≤ ⌊ε ^ 2 * (H : ℝ)⌋₊ := by
    intro p hp
    obtain ⟨hI, hpr⟩ := Finset.mem_filter.1 hp
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hI
    exact ⟨hpr, Nat.ceil_le.1 h1, (Nat.le_floor_iff (by positivity)).1 h2, h2⟩
  have hRp : ∀ p ∈ primesPH ε H, R < p := by
    intro p hp
    have h1 : (N : ℝ) ^ (1 / 10 : ℝ) < ε ^ 2 * (H : ℝ) / 2 := by
      rw [hNr, Real.mul_rpow (Nat.cast_nonneg _) hHpos.le]
      rw [div_lt_iff₀ (by positivity)] at h90
      have h2 : (H : ℝ) ^ (9 / 10 : ℝ) * (H : ℝ) ^ (1 / 10 : ℝ) = H := by
        rw [← Real.rpow_add hHpos]
        norm_num
      have h3 := mul_lt_mul_of_pos_right h90 (Real.rpow_pos_of_pos hHpos (1 / 10 : ℝ))
      have h4 : (H : ℝ) ^ (9 / 10 : ℝ) * ε ^ 2 * (H : ℝ) ^ (1 / 10 : ℝ) = ε ^ 2 * H := by
        rw [mul_right_comm, h2, mul_comm]
      rw [h4] at h3
      linarith
    exact_mod_cast lt_of_le_of_lt hRle (lt_of_lt_of_le h1 (hP p hp).2.1)
  have hPN : primesPH ε H ⊆ Finset.Icc 1 N := by
    intro p hp
    rw [Finset.mem_Icc]
    refine ⟨(hP p hp).1.pos, ?_⟩
    have h1 : (p : ℝ) ≤ (N : ℝ) :=
      (hP p hp).2.2.1.trans (hNr ▸ mul_le_mul_of_nonneg_right hεM hHpos.le)
    exact_mod_cast h1
  have hvp : ∀ p ∈ primesPH ε H, c * Real.log (R : ℝ) ≤ v p := by
    intro p hp
    have h1 := hv.2.1 (p : ℤ) (sifted_prime p R (hP p hp).1 (hRp p hp))
    rwa [singularSeries_id, pow_one, div_one] at h1
  have hvpos : ∀ p ∈ primesPH ε H, 0 < v p := fun p hp =>
    lt_of_lt_of_le (mul_pos hc hlogRpos) (hvp p hp)
  -- the coefficients
  set z : ℕ → ℂ := fun n =>
    if n ∈ primesPH ε H then g₁ n * g₂ n / (n : ℂ) * (N : ℂ) / ((v n : ℝ) : ℂ) else 0 with hz
  set D : ZMod N → ℂ := Selberg.extensionDisc (N := N) v z with hD
  have hDeq : ∀ m : ℤ, D (-(m : ZMod N)) =
      ∑ p ∈ primesPH ε H, g₁ p * g₂ p / (p : ℂ) * Selberg.phase ((m : ℝ) * p / N) := by
    intro m
    have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
    show (∑ n ∈ Finset.Icc 1 N, z n * ((v n : ℝ) : ℂ) *
      Selberg.cyclicChar (- -(m : ZMod N) * (n : ZMod N))) / (N : ℂ) = _
    rw [div_eq_iff hNc, Finset.sum_mul, ← Finset.sum_subset hPN]
    · refine Finset.sum_congr rfl fun p hp => ?_
      have hvc : ((v p : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hvpos p hp).ne'
      have hc1 : (- -(m : ZMod N)) * (p : ZMod N) = ((m * p : ℤ) : ZMod N) := by
        push_cast
        ring
      rw [hc1, cyclicChar_intCast, hz]
      simp only [if_pos hp]
      rw [div_mul_cancel₀ _ hvc, Int.cast_mul, Int.cast_natCast]
      ring
    · intro n _ hn
      rw [hz]
      simp only [if_neg hn, zero_mul]
  -- the energy of the coefficients
  have henergy : Selberg.energy N v z ≤ K / Real.log (H : ℝ) ^ 2 := by
    have hsum : ∑ n ∈ Finset.Icc 1 N, ‖z n‖ ^ 2 * v n =
        ∑ p ∈ primesPH ε H, (N : ℝ) ^ 2 * (1 / ((p : ℝ) ^ 2 * v p)) := by
      rw [← Finset.sum_subset hPN]
      · refine Finset.sum_congr rfl fun p hp => ?_
        have hg : ‖g₁ p * g₂ p‖ = 1 := by
          rw [norm_mul, hg₁ p (hP p hp).1.one_lt.le, hg₂ p (hP p hp).1.one_lt.le, one_mul]
        have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (hP p hp).1.pos.ne'
        have hv0 := (hvpos p hp).ne'
        have hnorm : ‖z p‖ = (N : ℝ) / ((p : ℝ) * v p) := by
          rw [hz]
          simp only [if_pos hp]
          rw [norm_div, norm_mul, norm_div, hg, Complex.norm_natCast, Complex.norm_natCast,
            Complex.norm_real, Real.norm_of_nonneg (hvpos p hp).le]
          field_simp
        rw [hnorm]
        field_simp
        ring
      · intro n _ hn
        rw [hz]
        simp only [if_neg hn, norm_zero]
        ring
    have hterm : ∀ p ∈ primesPH ε H, (1 : ℝ) / ((p : ℝ) ^ 2 * v p) ≤
        1 / ((ε ^ 2 * H / 2) ^ 2 * (c * (Real.log (H : ℝ) / 20))) := by
      intro p hp
      have h1 : c * (Real.log (H : ℝ) / 20) ≤ v p :=
        (mul_le_mul_of_nonneg_left hlogR hc.le).trans (hvp p hp)
      have h2 : (ε ^ 2 * H / 2) ^ 2 ≤ (p : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (hP p hp).2.1 2
      exact one_div_le_one_div_of_le (by positivity)
        (mul_le_mul h2 h1 (by positivity) (sq_nonneg _))
    have hcard : ((primesPH ε H).card : ℝ) ≤
        2 * (ε ^ 2 * H) * Real.log 4 / Real.log (H : ℝ) := by
      rcases (primesPH ε H).eq_empty_or_nonempty with he | ⟨p₀, hp₀⟩
      · rw [he, Finset.card_empty, Nat.cast_zero]
        have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
        positivity
      have ht : 1 ≤ ε ^ 2 * (H : ℝ) / 2 := by
        have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
        have h2 : (R : ℝ) + 1 ≤ p₀ := by exact_mod_cast hRp p₀ hp₀
        have h3 : (N : ℝ) ^ (1 / 10 : ℝ) < ε ^ 2 * (H : ℝ) / 2 := by
          rw [hNr, Real.mul_rpow (Nat.cast_nonneg _) hHpos.le]
          rw [div_lt_iff₀ (by positivity)] at h90
          have h4 : (H : ℝ) ^ (9 / 10 : ℝ) * (H : ℝ) ^ (1 / 10 : ℝ) = H := by
            rw [← Real.rpow_add hHpos]
            norm_num
          have h5 := mul_lt_mul_of_pos_right h90 (Real.rpow_pos_of_pos hHpos (1 / 10 : ℝ))
          have h6 : (H : ℝ) ^ (9 / 10 : ℝ) * ε ^ 2 * (H : ℝ) ^ (1 / 10 : ℝ) = ε ^ 2 * H := by
            rw [mul_right_comm, h4, mul_comm]
          rw [h6] at h5
          linarith
        linarith
      have h1 := card_primes_mul_log_le (primesPH ε H) ⌊ε ^ 2 * (H : ℝ)⌋₊ (ε ^ 2 * H / 2) ht
        fun p hp => ⟨(hP p hp).1, (hP p hp).2.2.2, (hP p hp).2.1⟩
      have h2 : Real.log (H : ℝ) / 2 ≤ Real.log (ε ^ 2 * H / 2) := by
        rw [mul_div_right_comm, Real.log_mul (by positivity) hHpos.ne']
        linarith
      have h3 : (⌊ε ^ 2 * (H : ℝ)⌋₊ : ℝ) * Real.log 4 ≤ ε ^ 2 * H * Real.log 4 :=
        mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity))
          (Real.log_nonneg (by norm_num))
      have h4 := (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (primesPH ε H).card)).trans
        (h1.trans h3)
      rw [le_div_iff₀ hlogH]
      linarith
    unfold Selberg.energy
    rw [hsum, ← Finset.mul_sum, div_le_iff₀ (by exact_mod_cast hNpos)]
    have hsum2 := Finset.sum_le_card_nsmul _ _ _ hterm
    rw [nsmul_eq_mul] at hsum2
    have h1 : ∑ p ∈ primesPH ε H, (1 : ℝ) / ((p : ℝ) ^ 2 * v p) ≤
        2 * (ε ^ 2 * H) * Real.log 4 / Real.log (H : ℝ) *
          (1 / ((ε ^ 2 * H / 2) ^ 2 * (c * (Real.log (H : ℝ) / 20)))) :=
      hsum2.trans (mul_le_mul_of_nonneg_right hcard (by positivity))
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
    rw [hK, hNr]
    have hε0 := hε.ne'
    have hc0 := hc.ne'
    have hH0 := hHpos.ne'
    have hl0 := hlogH.ne'
    field_simp
    ring
  -- Markov's inequality
  set U : Finset (ZMod N) :=
    Finset.univ.filter (fun u => ε ^ 2 / Real.log (H : ℝ) ≤ ‖D u‖) with hU
  have hUcard : (U.card : ℝ) ≤ C ^ 4 * K ^ 2 / ε ^ 8 := by
    have hE0 : 0 ≤ Selberg.energy N v z := Selberg.energy_nonneg N v z hv.1
    have hS0 : 0 ≤ ∑ u, ‖D u‖ ^ (4 : ℝ) :=
      Finset.sum_nonneg fun u _ => Real.rpow_nonneg (norm_nonneg _) _
    have h1 : (∑ u, ‖D u‖ ^ (4 : ℝ)) ^ (1 / 4 : ℝ) ≤ C * Real.sqrt (Selberg.energy N v z) :=
      (hext z).1
    have h2 : ∑ u, ‖D u‖ ^ 4 ≤ C ^ 4 * (Selberg.energy N v z) ^ 2 := by
      have h3 := pow_le_pow_left₀ (Real.rpow_nonneg hS0 _) h1 4
      rw [show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num,
        Real.rpow_inv_natCast_pow hS0 (by norm_num), mul_pow,
        show Real.sqrt (Selberg.energy N v z) ^ 4 = (Selberg.energy N v z) ^ 2 by
          rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt hE0]] at h3
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun u _ => ?_)) h3
      rw [← Real.rpow_natCast]
      norm_num
    have h4 : (U.card : ℝ) * (ε ^ 2 / Real.log (H : ℝ)) ^ 4 ≤ ∑ u, ‖D u‖ ^ 4 := by
      rw [← nsmul_eq_mul]
      refine (Finset.card_nsmul_le_sum U (fun u => ‖D u‖ ^ 4) _ fun u hu => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U)
          fun u _ _ => pow_nonneg (norm_nonneg _) _)
      exact pow_le_pow_left₀ (by positivity) (Finset.mem_filter.1 hu).2 4
    have h5 : (Selberg.energy N v z) ^ 2 ≤ (K / Real.log (H : ℝ) ^ 2) ^ 2 :=
      pow_le_pow_left₀ hE0 henergy 2
    have h6 := h4.trans (h2.trans (mul_le_mul_of_nonneg_left h5 (by positivity)))
    have hε0 := hε.ne'
    have hl0 := hlogH.ne'
    have h7 : C ^ 4 * (K / Real.log (H : ℝ) ^ 2) ^ 2 =
        C ^ 4 * K ^ 2 / ε ^ 8 * (ε ^ 2 / Real.log (H : ℝ)) ^ 4 := by
      field_simp
      ring
    rw [h7] at h6
    exact le_of_mul_le_mul_right h6 (by positivity)
  -- the exceptional frequencies are images of large frequencies
  obtain ⟨m, hm⟩ := haH
  have hkey : ∀ ξ ∈ XiH a b h ε H g₁ g₂, ∃ η : ZMod a,
      (((M : ℤ) * ((b + h) * (η.val : ℤ) * (m : ℤ) + h * (ξ.val : ℤ)) : ℤ) : ZMod N) ∈ U := by
    intro ξ hξ
    unfold XiH at hξ
    rw [Finset.mem_image] at hξ
    obtain ⟨n, hn, rfl⟩ := hξ
    simp only [Finset.mem_filter] at hn
    obtain ⟨hnH, η, hη⟩ := hn
    have hval : ((n : ℕ) : ZMod H).val = n :=
      ZMod.val_natCast_of_lt (Finset.mem_range.1 hnH)
    refine ⟨η, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
    rw [hval]
    set k : ℤ := (b + h) * (η.val : ℤ) * (m : ℤ) + h * (n : ℤ) with hk
    have hu : (((M : ℤ) * k : ℤ) : ZMod N) = -((-((M : ℤ) * k) : ℤ) : ZMod N) := by
      rw [Int.cast_neg, neg_neg]
    rw [hu, hDeq]
    refine hη.trans_eq (congrArg _ ?_)
    unfold SH
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [stdExp_eq_phase]
    congr 2
    have hm0 : (m : ℝ) ≠ 0 := by
      have : m ≠ 0 := by
        rintro rfl
        omega
      exact_mod_cast this
    have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne a)
    have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast hMpos.ne'
    have hHm : (H : ℝ) = a * m := by rw [hm, Nat.cast_mul]
    rw [hNr, hHm, hk]
    push_cast
    field_simp
    ring
  have hcount : (XiH a b h ε H g₁ g₂).card ≤ h.natAbs * (a * U.card) := by
    choose! η hη using hkey
    set F : ZMod H → ZMod a × ZMod N := fun ξ =>
      (η ξ, (((M : ℤ) * ((b + h) * ((η ξ).val : ℤ) * (m : ℤ) + h * (ξ.val : ℤ)) : ℤ) : ZMod N))
      with hF
    have h1 := Finset.card_le_mul_card_image_of_maps_to (f := F)
      (s := XiH a b h ε H g₁ g₂) (t := (Finset.univ : Finset (ZMod a)) ×ˢ U)
      (fun ξ hξ => Finset.mem_product.2 ⟨Finset.mem_univ _, hη ξ hξ⟩) h.natAbs ?_
    · rwa [Finset.card_product, Finset.card_univ, ZMod.card] at h1
    intro q _
    refine card_le_of_mul_eq H h hh _ fun x hx y hy => ?_
    have hxq := (Finset.mem_filter.1 hx).2
    have hyq := (Finset.mem_filter.1 hy).2
    have hxy : F x = F y := hxq.trans hyq.symm
    have h2 : η x = η y := congrArg Prod.fst hxy
    have h3 := congrArg Prod.snd hxy
    simp only [hF, h2] at h3
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h3
    have h4 : (H : ℤ) ∣ h * (y.val : ℤ) - h * (x.val : ℤ) := by
      have h5 : ((M : ℤ) * (H : ℤ)) ∣ (M : ℤ) * (h * (y.val : ℤ) - h * (x.val : ℤ)) := by
        have e : (N : ℤ) = (M : ℤ) * (H : ℤ) := by rw [hN, Nat.cast_mul]
        rw [← e]
        refine h3.trans (dvd_of_eq ?_)
        ring
      exact Int.dvd_of_mul_dvd_mul_left (by exact_mod_cast hMpos.ne') h5
    have h6 := (ZMod.intCast_eq_intCast_iff_dvd_sub (h * (x.val : ℤ)) (h * (y.val : ℤ)) H).2 h4
    simpa only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val] using h6
  have hfin : ((XiH a b h ε H g₁ g₂).card : ℝ) ≤ h.natAbs * (a * U.card) := by
    exact_mod_cast hcount
  refine hfin.trans ?_
  have h1 : (h.natAbs : ℝ) * (a * U.card) ≤ h.natAbs * (a * (C ^ 4 * K ^ 2 / ε ^ 8)) := by
    gcongr
  refine h1.trans ?_
  have h2 : (h.natAbs : ℝ) * (a * (C ^ 4 * K ^ 2 / ε ^ 8)) =
      (a : ℝ) * h.natAbs * (C ^ 4 * K ^ 2 / ε ^ 8) := by ring
  rw [h2]
  exact le_add_of_nonneg_right zero_le_one

end ErdosDiscrepancy.Impl.LogAveragedElliott

end
