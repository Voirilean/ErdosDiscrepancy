import Mathlib
import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare.Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux.MontgomeryVaughan

noncomputable section

open scoped Classical BigOperators
open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.Defs
open ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare

/-! ### Elementary complex power and Dirichlet polynomial helpers -/

private lemma one_add_mul_I_ne_zero (t : ℝ) : (1 : ℂ) + (t : ℂ) * Complex.I ≠ 0 := by
  intro h
  have hre := congr_arg Complex.re h
  simp at hre

private lemma zero_cpow_one_add_mul_I (t : ℝ) :
    ((0 : ℕ) : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I) = 0 := by
  simpa using Complex.zero_cpow (one_add_mul_I_ne_zero t)

private lemma inv_nat_cpow_one_add_mul_I (n : ℕ) (hn : n ≠ 0) (t : ℝ) :
    ((n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I))⁻¹ =
      ((n : ℂ)⁻¹) * Complex.exp (((-t : ℝ) : ℂ) * (Real.log (n : ℝ) : ℂ) * Complex.I) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [Complex.cpow_def_of_ne_zero hn_ne, ← Complex.exp_neg]
  have hlog : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log hn_pos.le]
  rw [hlog]
  have hexp_eq :
      -((Real.log (n : ℝ) : ℂ) * ((1 : ℂ) + (t : ℂ) * Complex.I)) =
        -(Real.log (n : ℝ) : ℂ) + (((-t : ℝ) : ℂ) * (Real.log (n : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [hexp_eq, Complex.exp_add, Complex.exp_neg]
  have hreal : Complex.exp (Real.log (n : ℝ) : ℂ) = (n : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log hn_pos, Complex.ofReal_natCast]
  rw [hreal]

private lemma sum_pow_eq_piFinset {α : Type*} (s : Finset α) (f : α → ℂ) (ℓ : ℕ) :
    (∑ x ∈ s, f x) ^ ℓ =
      ∑ g ∈ Fintype.piFinset (fun _ : Fin ℓ => s), ∏ i : Fin ℓ, f (g i) := by
  have h : (∑ x ∈ s, f x) ^ ℓ = ∏ _i : Fin ℓ, ∑ x ∈ s, f x := by simp
  rw [h, Finset.prod_univ_sum]

/-! ### Bounds on `mrMomentL` and dyadic ranges -/

private lemma mrMomentL_bounds {Y₁ Y₂ : ℝ} (hY1 : 2 ≤ Y₁) (hY12 : Y₁ ≤ Y₂) :
    1 ≤ mrMomentL Y₁ Y₂ ∧ Y₂ ≤ Y₁ ^ mrMomentL Y₁ Y₂ ∧ Y₁ ^ mrMomentL Y₁ Y₂ ≤ Y₁ * Y₂ := by
  have hY1_pos : 0 < Y₁ := by linarith
  have hY2_pos : 0 < Y₂ := by linarith
  have hlog1_pos : 0 < Real.log Y₁ := Real.log_pos (by linarith)
  have hlog_le : Real.log Y₁ ≤ Real.log Y₂ := Real.log_le_log hY1_pos hY12
  have hratio_ge : 1 ≤ Real.log Y₂ / Real.log Y₁ := (one_le_div hlog1_pos).2 hlog_le
  have hratio_nonneg : 0 ≤ Real.log Y₂ / Real.log Y₁ := by linarith
  set ℓ : ℕ := mrMomentL Y₁ Y₂
  have hℓ_ge1 : 1 ≤ ℓ := by
    have : (1 : ℝ) ≤ (ℓ : ℝ) := hratio_ge.trans (Nat.le_ceil _)
    exact_mod_cast this
  have hℓ_ge : Real.log Y₂ ≤ (ℓ : ℝ) * Real.log Y₁ := by
    have h1 : Real.log Y₂ / Real.log Y₁ ≤ (ℓ : ℝ) := Nat.le_ceil _
    exact (div_le_iff₀ hlog1_pos).1 h1
  have hℓ_le : (ℓ : ℝ) * Real.log Y₁ ≤ Real.log (Y₁ * Y₂) := by
    have h1 : (ℓ : ℝ) < Real.log Y₂ / Real.log Y₁ + 1 := Nat.ceil_lt_add_one hratio_nonneg
    have h2 : (ℓ : ℝ) * Real.log Y₁ ≤ (Real.log Y₂ / Real.log Y₁ + 1) * Real.log Y₁ :=
      mul_le_mul_of_nonneg_right h1.le hlog1_pos.le
    rw [add_mul, div_mul_cancel₀ _ hlog1_pos.ne', one_mul] at h2
    rw [Real.log_mul hY1_pos.ne' hY2_pos.ne']
    linarith
  have hpow_log : Real.log (Y₁ ^ ℓ) = (ℓ : ℝ) * Real.log Y₁ := Real.log_pow Y₁ ℓ
  have hY2_le : Y₂ ≤ Y₁ ^ ℓ := by
    rw [← Real.exp_log hY2_pos, ← Real.exp_log (pow_pos hY1_pos ℓ), hpow_log]
    exact Real.exp_le_exp.mpr hℓ_ge
  have hpow_le : Y₁ ^ ℓ ≤ Y₁ * Y₂ := by
    rw [← Real.exp_log (pow_pos hY1_pos ℓ), ← Real.exp_log (mul_pos hY1_pos hY2_pos), hpow_log]
    exact Real.exp_le_exp.mpr hℓ_le
  exact ⟨hℓ_ge1, hY2_le, hpow_le⟩

private lemma half_le_nat_of_ge_floor {u : ℝ} {m : ℕ}
    (hm1 : 1 ≤ m) (hm_fl : ⌊u⌋₊ ≤ m) : u / 2 ≤ (m : ℝ) := by
  by_cases h2 : u < 2
  · have hm1' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    linarith
  · push_neg at h2
    have hlt : u - 1 < (⌊u⌋₊ : ℝ) := Nat.sub_one_lt_floor u
    have hm' : (⌊u⌋₊ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_fl
    linarith

/-! ### Fiber bound 1: permutations of prime tuples -/

private lemma exists_perm_of_prime_prod_eq {ℓ : ℕ} {p p₀ : Fin ℓ → ℕ}
    (hp : ∀ i, Nat.Prime (p i)) (hp₀ : ∀ i, Nat.Prime (p₀ i))
    (hprod : (∏ i, p i) = ∏ i, p₀ i) :
    ∃ σ : Equiv.Perm (Fin ℓ), p = p₀ ∘ σ := by
  have hfib : ∀ x : ℕ, Fintype.card {i : Fin ℓ // p i = x} = Fintype.card {i : Fin ℓ // p₀ i = x} := by
    intro x
    by_cases hx : Nat.Prime x
    · have hcard : ∀ (q : Fin ℓ → ℕ), (∀ i, Nat.Prime (q i)) →
          Fintype.card {i : Fin ℓ // q i = x} = (∏ i, q i).factorization x := by
        intro q hq
        have hqne : ∀ i ∈ (Finset.univ : Finset (Fin ℓ)), q i ≠ 0 := fun i _ => (hq i).ne_zero
        rw [Nat.factorization_prod hqne, Finsupp.finset_sum_apply]
        have hterm : ∀ i : Fin ℓ, (q i).factorization x = if q i = x then 1 else 0 := by
          intro i
          by_cases hix : q i = x
          · rw [if_pos hix, hix, hx.factorization_self]
          · rw [if_neg hix, (hq i).factorization]
            simp [Finsupp.single_apply, hix]
        simp_rw [hterm, Finset.sum_boole, Nat.cast_id]
        rw [Fintype.card_subtype]
      rw [hcard p hp, hcard p₀ hp₀, hprod]
    · have h1 : IsEmpty {i : Fin ℓ // p i = x} := ⟨fun ⟨i, hi⟩ => hx (hi ▸ hp i)⟩
      have h2 : IsEmpty {i : Fin ℓ // p₀ i = x} := ⟨fun ⟨i, hi⟩ => hx (hi ▸ hp₀ i)⟩
      simp [Fintype.card_eq_zero]
  let e : ∀ x : ℕ, {i : Fin ℓ // p i = x} ≃ {i : Fin ℓ // p₀ i = x} :=
    fun x => Fintype.equivOfCardEq (hfib x)
  let σ : Equiv.Perm (Fin ℓ) :=
    (Equiv.sigmaFiberEquiv p).symm.trans
      ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv p₀))
  refine ⟨σ, ?_⟩
  funext i
  change p i = p₀ (σ i)
  have hmem : p₀ (σ i) = p i := by
    have h1 := (e (p i) ⟨i, rfl⟩).property
    simpa [σ, Equiv.sigmaFiberEquiv] using h1
  exact hmem.symm

/-! ### Smooth divisor count `g` and LCM fiber bound -/

private def smoothDivisors (P : Finset ℕ) (n : ℕ) : Finset ℕ :=
  n.divisors.filter (fun d => ∀ q ∈ d.primeFactors, q ∈ P)

private def smoothDivCount (P : Finset ℕ) (n : ℕ) : ℕ :=
  (smoothDivisors P n).card

private def lcmWeight (L : ℕ) : ℕ :=
  ∏ p ∈ L.primeFactors, (2 * L.factorization p + 1)

private lemma card_max_eq_le (k : ℕ) :
    ((Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter (fun ab => max ab.1 ab.2 = k)).card ≤
      2 * k + 1 := by
  let S₁ : Finset (ℕ × ℕ) := (Finset.range (k + 1)).image (fun a => (a, k))
  let S₂ : Finset (ℕ × ℕ) := (Finset.range k).image (fun b => (k, b))
  have hsub :
      (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter (fun ab => max ab.1 ab.2 = k) ⊆
        S₁ ∪ S₂ := by
    intro ab hab
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
    rcases hab with ⟨⟨ha, hb⟩, hmax⟩
    rw [Finset.mem_union]
    by_cases hbk : ab.2 = k
    · left
      exact Finset.mem_image.mpr ⟨ab.1, Finset.mem_range.mpr ha, Prod.ext rfl hbk.symm⟩
    · right
      have hblt : ab.2 < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp hb) hbk
      have hak : ab.1 = k := by omega
      exact Finset.mem_image.mpr ⟨ab.2, Finset.mem_range.mpr hblt, Prod.ext hak.symm rfl⟩
  calc
    ((Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter (fun ab => max ab.1 ab.2 = k)).card
        ≤ (S₁ ∪ S₂).card := Finset.card_le_card hsub
    _ ≤ S₁.card + S₂.card := Finset.card_union_le S₁ S₂
    _ ≤ (Finset.range (k + 1)).card + (Finset.range k).card :=
        add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * k + 1 := by simp; omega

private lemma smoothDivCount_sq_le (P : Finset ℕ) (n : ℕ) (hn : n ≠ 0) :
    (smoothDivCount P n) ^ 2 ≤ ∑ L ∈ smoothDivisors P n, lcmWeight L := by
  have hsq : (smoothDivCount P n) ^ 2 = (smoothDivisors P n ×ˢ smoothDivisors P n).card := by
    rw [smoothDivCount, sq, Finset.card_product]
  rw [hsq]
  have hmaps : ∀ dd ∈ smoothDivisors P n ×ˢ smoothDivisors P n,
      Nat.lcm dd.1 dd.2 ∈ smoothDivisors P n := by
    intro dd hdd
    simp only [Finset.mem_product, smoothDivisors, Finset.mem_filter, Nat.mem_divisors] at hdd ⊢
    rcases hdd with ⟨⟨⟨hd1, _⟩, hp1⟩, ⟨⟨hd2, _⟩, hp2⟩⟩
    refine ⟨⟨Nat.lcm_dvd hd1 hd2, hn⟩, ?_⟩
    intro q hq
    have hq_prime : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
    have hq_dvd_lcm : q ∣ Nat.lcm dd.1 dd.2 := Nat.dvd_of_mem_primeFactors hq
    have hq_dvd_mul : q ∣ dd.1 * dd.2 := hq_dvd_lcm.trans (Nat.lcm_dvd_mul dd.1 dd.2)
    rcases hq_prime.dvd_mul.mp hq_dvd_mul with h1 | h2
    · exact hp1 q (Nat.mem_primeFactors.mpr ⟨hq_prime, h1, ne_zero_of_dvd_ne_zero hn hd1⟩)
    · exact hp2 q (Nat.mem_primeFactors.mpr ⟨hq_prime, h2, ne_zero_of_dvd_ne_zero hn hd2⟩)
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_le_sum fun L hL => ?_
  have hL_ne : L ≠ 0 := by
    simp only [smoothDivisors, Finset.mem_filter, Nat.mem_divisors] at hL
    exact ne_zero_of_dvd_ne_zero hn hL.1.1
  let B : L.primeFactors → Finset (ℕ × ℕ) := fun p =>
    (Finset.range (L.factorization p.1 + 1) ×ˢ Finset.range (L.factorization p.1 + 1)).filter
      (fun ab => max ab.1 ab.2 = L.factorization p.1)
  let T : Finset (∀ p : L.primeFactors, ℕ × ℕ) := Fintype.piFinset B
  let φ : ℕ × ℕ → (∀ p : L.primeFactors, ℕ × ℕ) :=
    fun dd p => (dd.1.factorization p.1, dd.2.factorization p.1)
  have hφ_maps : ∀ dd ∈ (smoothDivisors P n ×ˢ smoothDivisors P n).filter (fun dd => Nat.lcm dd.1 dd.2 = L),
      φ dd ∈ T := by
    intro dd hdd
    simp only [Finset.mem_filter, Finset.mem_product, smoothDivisors, Nat.mem_divisors] at hdd
    rcases hdd with ⟨⟨⟨⟨hd1, _⟩, _⟩, ⟨⟨hd2, _⟩, _⟩⟩, hlcm⟩
    have hd1_ne : dd.1 ≠ 0 := ne_zero_of_dvd_ne_zero hn hd1
    have hd2_ne : dd.2 ≠ 0 := ne_zero_of_dvd_ne_zero hn hd2
    rw [Fintype.mem_piFinset]
    intro p
    have hmax : (dd.1.factorization p.1) ⊔ (dd.2.factorization p.1) = L.factorization p.1 := by
      have h := congr_arg (fun m => m.factorization p.1) hlcm
      dsimp only at h
      rw [Nat.factorization_lcm hd1_ne hd2_ne, Finsupp.sup_apply] at h
      exact h
    simp only [B, φ, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    refine ⟨⟨?_, ?_⟩, hmax⟩
    · have : dd.1.factorization p.1 ≤ L.factorization p.1 := hmax ▸ le_sup_left
      omega
    · have : dd.2.factorization p.1 ≤ L.factorization p.1 := hmax ▸ le_sup_right
      omega
  have hφ_inj : Set.InjOn φ
      ((smoothDivisors P n ×ˢ smoothDivisors P n).filter (fun dd => Nat.lcm dd.1 dd.2 = L)) := by
    intro dd₁ h1 dd₂ h2 heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, smoothDivisors,
      Nat.mem_divisors] at h1 h2
    have hd11_ne : dd₁.1 ≠ 0 := ne_zero_of_dvd_ne_zero hn h1.1.1.1.1
    have hd12_ne : dd₁.2 ≠ 0 := ne_zero_of_dvd_ne_zero hn h1.1.2.1.1
    have hd21_ne : dd₂.1 ≠ 0 := ne_zero_of_dvd_ne_zero hn h2.1.1.1.1
    have hd22_ne : dd₂.2 ≠ 0 := ne_zero_of_dvd_ne_zero hn h2.1.2.1.1
    have hfac1 : dd₁.1.factorization = dd₂.1.factorization := by
      ext q
      by_cases hq : q ∈ L.primeFactors
      · have hqeq := congr_fun heq ⟨q, hq⟩
        exact congr_arg Prod.fst hqeq
      · have hLq : L.factorization q = 0 := by
          rw [Nat.factorization_eq_zero_iff]
          by_contra h
          push_neg at h
          exact hq (Nat.mem_primeFactors.mpr ⟨h.1, h.2.1, h.2.2⟩)
        have h1q : dd₁.1.factorization q = 0 := by
          have hm : (dd₁.1.factorization q) ⊔ (dd₁.2.factorization q) = 0 := by
            rw [← Finsupp.sup_apply, ← Nat.factorization_lcm hd11_ne hd12_ne, h1.2, hLq]
          exact Nat.eq_zero_of_le_zero (hm ▸ le_sup_left)
        have h2q : dd₂.1.factorization q = 0 := by
          have hm : (dd₂.1.factorization q) ⊔ (dd₂.2.factorization q) = 0 := by
            rw [← Finsupp.sup_apply, ← Nat.factorization_lcm hd21_ne hd22_ne, h2.2, hLq]
          exact Nat.eq_zero_of_le_zero (hm ▸ le_sup_left)
        rw [h1q, h2q]
    have hfac2 : dd₁.2.factorization = dd₂.2.factorization := by
      ext q
      by_cases hq : q ∈ L.primeFactors
      · have hqeq := congr_fun heq ⟨q, hq⟩
        exact congr_arg Prod.snd hqeq
      · have hLq : L.factorization q = 0 := by
          rw [Nat.factorization_eq_zero_iff]
          by_contra h
          push_neg at h
          exact hq (Nat.mem_primeFactors.mpr ⟨h.1, h.2.1, h.2.2⟩)
        have h1q : dd₁.2.factorization q = 0 := by
          have hm : (dd₁.1.factorization q) ⊔ (dd₁.2.factorization q) = 0 := by
            rw [← Finsupp.sup_apply, ← Nat.factorization_lcm hd11_ne hd12_ne, h1.2, hLq]
          exact Nat.eq_zero_of_le_zero (hm ▸ le_sup_right)
        have h2q : dd₂.2.factorization q = 0 := by
          have hm : (dd₂.1.factorization q) ⊔ (dd₂.2.factorization q) = 0 := by
            rw [← Finsupp.sup_apply, ← Nat.factorization_lcm hd21_ne hd22_ne, h2.2, hLq]
          exact Nat.eq_zero_of_le_zero (hm ▸ le_sup_right)
        rw [h1q, h2q]
    exact Prod.ext
      (Nat.eq_of_factorization_eq hd11_ne hd21_ne (fun q => congr_arg (fun f => f q) hfac1))
      (Nat.eq_of_factorization_eq hd12_ne hd22_ne (fun q => congr_arg (fun f => f q) hfac2))
  calc
    ((smoothDivisors P n ×ˢ smoothDivisors P n).filter (fun dd => Nat.lcm dd.1 dd.2 = L)).card
        ≤ T.card := Finset.card_le_card_of_injOn φ hφ_maps hφ_inj
    _ = ∏ p : L.primeFactors, (B p).card := Fintype.card_piFinset B
    _ ≤ ∏ p : L.primeFactors, (2 * L.factorization p.1 + 1) :=
        Finset.prod_le_prod' fun p _ => card_max_eq_le (L.factorization p.1)
    _ = lcmWeight L := by
        rw [lcmWeight]
        exact Finset.prod_coe_sort L.primeFactors (fun p => 2 * L.factorization p + 1)

/-! ### Local geometric series and Euler product bound -/

private lemma two_mul_add_one_le_three_mul_pow (k : ℕ) (hk : 1 ≤ k) :
    (2 * (k : ℝ) + 1) ≤ 3 * ((5 / 3 : ℝ) ^ (k - 1)) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hpow_ge : (1 : ℝ) ≤ (5 / 3 : ℝ) ^ (m - 1) := one_le_pow₀ (by norm_num)
    have hsub : m + 1 - 1 = (m - 1) + 1 := by omega
    rw [hsub, pow_succ]
    push_cast
    linarith

private lemma local_factor_sum_le {p : ℕ} (hp : 2 ≤ p) (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, ((2 * (k : ℝ) + 1) / (p : ℝ) ^ k) ≤ 18 / (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have h1 :
      ∑ k ∈ Finset.Icc 1 M, ((2 * (k : ℝ) + 1) / (p : ℝ) ^ k) ≤
        ∑ k ∈ Finset.Icc 1 M, (3 / (p : ℝ)) * ((5 / 6 : ℝ) ^ (k - 1)) := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hnum := two_mul_add_one_le_three_mul_pow k hk1
    have hpow_eq : (p : ℝ) ^ k = (p : ℝ) * (p : ℝ) ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ, mul_comm]
    have hfrac : (5 / 3 : ℝ) / (p : ℝ) ≤ 5 / 6 := by
      rw [div_le_iff₀ hp_pos]
      linarith
    have hfrac_pow : ((5 / 3 : ℝ) / (p : ℝ)) ^ (k - 1) ≤ (5 / 6 : ℝ) ^ (k - 1) :=
      pow_le_pow_left₀ (by positivity) hfrac (k - 1)
    calc
      (2 * (k : ℝ) + 1) / (p : ℝ) ^ k
          ≤ (3 * ((5 / 3 : ℝ) ^ (k - 1))) / ((p : ℝ) * (p : ℝ) ^ (k - 1)) := by
            rw [hpow_eq]
            exact div_le_div_of_nonneg_right hnum (by positivity)
      _ = (3 / (p : ℝ)) * (((5 / 3 : ℝ) ^ (k - 1)) / ((p : ℝ) ^ (k - 1))) := by ring
      _ = (3 / (p : ℝ)) * (((5 / 3 : ℝ) / (p : ℝ)) ^ (k - 1)) := by rw [← div_pow]
      _ ≤ (3 / (p : ℝ)) * ((5 / 6 : ℝ) ^ (k - 1)) :=
            mul_le_mul_of_nonneg_left hfrac_pow (by positivity)
  have hgeom : ∑ k ∈ Finset.Icc 1 M, ((5 / 6 : ℝ) ^ (k - 1)) ≤ 6 := by
    have hshift : ∑ k ∈ Finset.Icc 1 M, ((5 / 6 : ℝ) ^ (k - 1)) =
        ∑ j ∈ Finset.range M, ((5 / 6 : ℝ) ^ j) := by
      refine Finset.sum_nbij (fun k => k - 1) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢
        omega
      · intro k₁ hk₁ k₂ hk₂ heq
        dsimp only at heq
        simp only [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
        omega
      · intro j hj
        refine ⟨j + 1, ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_range, Finset.mem_Icc] at hj ⊢
          omega
        · dsimp only; omega
      · intro k _
        rfl
    rw [hshift, geom_sum_eq (by norm_num : (5 / 6 : ℝ) ≠ 1)]
    have hval : ((5 / 6 : ℝ) ^ M - 1) / (5 / 6 - 1) = 6 * (1 - (5 / 6 : ℝ) ^ M) := by ring
    rw [hval]
    have hnonneg : (0 : ℝ) ≤ (5 / 6 : ℝ) ^ M := by positivity
    linarith
  calc
    ∑ k ∈ Finset.Icc 1 M, ((2 * (k : ℝ) + 1) / (p : ℝ) ^ k)
        ≤ ∑ k ∈ Finset.Icc 1 M, (3 / (p : ℝ)) * ((5 / 6 : ℝ) ^ (k - 1)) := h1
    _ = (3 / (p : ℝ)) * ∑ k ∈ Finset.Icc 1 M, ((5 / 6 : ℝ) ^ (k - 1)) := by
          rw [← Finset.mul_sum]
    _ ≤ (3 / (p : ℝ)) * 6 := mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = 18 / (p : ℝ) := by ring

private lemma sum_smoothDivCount_sq_le {Y₁ : ℝ} (hY1 : 2 ≤ Y₁)
    (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p ∧ Y₁ ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * Y₁) (M : ℕ) :
    ∑ n ∈ Finset.Icc 1 M, ((smoothDivCount P n : ℝ) ^ 2) ≤ Real.exp 36 * (M : ℝ) := by
  let SM : Finset ℕ := (Finset.Icc 1 M).filter (fun L => ∀ q ∈ L.primeFactors, q ∈ P)
  have hstep1 :
      ∑ n ∈ Finset.Icc 1 M, ((smoothDivCount P n : ℝ) ^ 2) ≤
        ∑ n ∈ Finset.Icc 1 M, ∑ L ∈ smoothDivisors P n, (lcmWeight L : ℝ) := by
    refine Finset.sum_le_sum fun n hn => ?_
    have hn0 : n ≠ 0 := by
      have := (Finset.mem_Icc.mp hn).1; omega
    exact_mod_cast smoothDivCount_sq_le P n hn0
  have hstep2 :
      ∑ n ∈ Finset.Icc 1 M, ∑ L ∈ smoothDivisors P n, (lcmWeight L : ℝ) ≤
        (M : ℝ) * ∑ L ∈ SM, (lcmWeight L : ℝ) / (L : ℝ) := by
    have hswap :
        ∑ n ∈ Finset.Icc 1 M, ∑ L ∈ smoothDivisors P n, (lcmWeight L : ℝ) =
          ∑ L ∈ SM, (((Finset.Icc 1 M).filter (fun n => L ∣ n)).card : ℝ) * (lcmWeight L : ℝ) := by
      have h1 :
          ∑ n ∈ Finset.Icc 1 M, ∑ L ∈ smoothDivisors P n, (lcmWeight L : ℝ) =
            ∑ n ∈ Finset.Icc 1 M, ∑ L ∈ SM, if L ∣ n then (lcmWeight L : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have hnM : n ≤ M := (Finset.mem_Icc.mp hn).2
        have hn0 : n ≠ 0 := by omega
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext L
        simp only [smoothDivisors, SM, Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hLn, _⟩, hLP⟩
          have hLpos : 1 ≤ L := Nat.pos_of_dvd_of_pos hLn (by omega)
          have hLM : L ≤ M := (Nat.le_of_dvd (by omega) hLn).trans hnM
          exact ⟨⟨⟨hLpos, hLM⟩, hLP⟩, hLn⟩
        · rintro ⟨⟨⟨_, _⟩, hLP⟩, hLn⟩
          exact ⟨⟨hLn, hn0⟩, hLP⟩
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun L _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_le_sum fun L hL => ?_
    have hLpos : 0 < L := (Finset.mem_Icc.mp (Finset.mem_filter.mp hL).1).1
    have hLposR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hLpos
    have hcard : ((Finset.Icc 1 M).filter (fun n => L ∣ n)).card ≤ M / L := by
      have hle : ((Finset.Icc 1 M).filter (fun n => L ∣ n)).card ≤ (Finset.Icc 1 (M / L)).card := by
        refine Finset.card_le_card_of_injOn (fun n => n / L) ?_ ?_
        · intro n hn
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
          rcases hn with ⟨⟨hn1, hnM⟩, hLn⟩
          refine ⟨?_, Nat.div_le_div_right hnM⟩
          exact (Nat.le_div_iff_mul_le hLpos).2 (by simpa using Nat.le_of_dvd (by omega) hLn)
        · intro n₁ hn₁ n₂ hn₂ heq
          dsimp only at heq
          simp only [Finset.mem_coe, Finset.mem_filter] at hn₁ hn₂
          have h1 := Nat.mul_div_cancel' hn₁.2
          have h2 := Nat.mul_div_cancel' hn₂.2
          rw [← h1, ← h2, heq]
      simpa using hle
    have hcardR : (((Finset.Icc 1 M).filter (fun n => L ∣ n)).card : ℝ) ≤ (M : ℝ) / (L : ℝ) := by
      have h1 : (((Finset.Icc 1 M).filter (fun n => L ∣ n)).card : ℝ) ≤ ((M / L : ℕ) : ℝ) := by
        exact_mod_cast hcard
      have h2 : ((M / L : ℕ) : ℝ) ≤ (M : ℝ) / (L : ℝ) := by
        rw [le_div_iff₀ hLposR]
        exact_mod_cast Nat.div_mul_le_self M L
      exact h1.trans h2
    calc
      (((Finset.Icc 1 M).filter (fun n => L ∣ n)).card : ℝ) * (lcmWeight L : ℝ)
          ≤ ((M : ℝ) / (L : ℝ)) * (lcmWeight L : ℝ) :=
            mul_le_mul_of_nonneg_right hcardR (Nat.cast_nonneg _)
      _ = (M : ℝ) * ((lcmWeight L : ℝ) / (L : ℝ)) := by ring
  -- Euler product bound
  let f : ℕ → ℕ → ℝ := fun p k => if k = 0 then 1 else (2 * (k : ℝ) + 1) / (p : ℝ) ^ k
  have hstep3 :
      ∑ L ∈ SM, (lcmWeight L : ℝ) / (L : ℝ) ≤
        ∏ p ∈ P, ∑ k ∈ Finset.range (M + 1), f p k := by
    rw [← Finset.prod_coe_sort P (fun p => ∑ k ∈ Finset.range (M + 1), f p k)]
    rw [Finset.prod_univ_sum]
    let E : Finset (∀ _ : P, ℕ) := Fintype.piFinset (fun _ : P => Finset.range (M + 1))
    let ψ : ℕ → (∀ _ : P, ℕ) := fun L p => L.factorization p.1
    have hψ_maps : ∀ L ∈ SM, ψ L ∈ E := by
      intro L hL
      rw [Fintype.mem_piFinset]
      intro p
      rw [Finset.mem_range, Nat.lt_succ_iff]
      have hLM : L ≤ M := (Finset.mem_Icc.mp (Finset.mem_filter.mp hL).1).2
      have hLpos : 0 < L := (Finset.mem_Icc.mp (Finset.mem_filter.mp hL).1).1
      have hp2 : 2 ≤ p.1 := (hP p.1 p.2).1.two_le
      have hpow : 2 ^ (L.factorization p.1) ≤ L := by
        calc
          2 ^ (L.factorization p.1) ≤ p.1 ^ (L.factorization p.1) := Nat.pow_le_pow_left hp2 _
          _ ≤ L := Nat.le_of_dvd hLpos (Nat.ordProj_dvd L p.1)
      have hlt : L.factorization p.1 < 2 ^ (L.factorization p.1) := Nat.lt_two_pow_self
      dsimp only [ψ]
      omega
    have hψ_inj : Set.InjOn ψ SM := by
      intro L₁ h1 L₂ h2 heq
      have h1_pos : L₁ ≠ 0 := by
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).1; omega
      have h2_pos : L₂ ≠ 0 := by
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1).1; omega
      have h1P := (Finset.mem_filter.mp h1).2
      have h2P := (Finset.mem_filter.mp h2).2
      refine Nat.eq_of_factorization_eq h1_pos h2_pos fun q => ?_
      by_cases hq : q ∈ P
      · exact congr_fun heq ⟨q, hq⟩
      · have hq1 : L₁.factorization q = 0 := by
          by_contra hne
          exact hq (h1P q (Nat.mem_primeFactors.mpr
            ⟨Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hne |> fun hm =>
              by simpa [Nat.support_factorization] using hm),
             Nat.dvd_of_mem_primeFactors (by simpa [Nat.support_factorization] using Finsupp.mem_support_iff.mpr hne),
             h1_pos⟩))
        have hq2 : L₂.factorization q = 0 := by
          by_contra hne
          exact hq (h2P q (Nat.mem_primeFactors.mpr
            ⟨Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using Finsupp.mem_support_iff.mpr hne),
             Nat.dvd_of_mem_primeFactors (by simpa [Nat.support_factorization] using Finsupp.mem_support_iff.mpr hne),
             h2_pos⟩))
        rw [hq1, hq2]
    have hψ_val : ∀ L ∈ SM, (lcmWeight L : ℝ) / (L : ℝ) = ∏ p : P, f p.1 (ψ L p) := by
      intro L hL
      have hL0 : L ≠ 0 := by
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hL).1).1; omega
      have hLP : L.primeFactors ⊆ P := (Finset.mem_filter.mp hL).2
      rw [Finset.prod_coe_sort P (fun p => f p (L.factorization p))]
      have hprod_eq :
          ∏ p ∈ P, f p (L.factorization p) =
            ∏ p ∈ L.primeFactors, ((2 * (L.factorization p : ℝ) + 1) / (p : ℝ) ^ (L.factorization p)) := by
        rw [← Finset.prod_subset hLP]
        · refine Finset.prod_congr rfl fun p hp => ?_
          have hne : L.factorization p ≠ 0 := by
            rw [← Finsupp.mem_support_iff, Nat.support_factorization]
            exact hp
          simp [f, hne]
        · intro p _ hpnot
          have h0 : L.factorization p = 0 := by
            by_contra hne
            exact hpnot (by simpa [Nat.support_factorization] using Finsupp.mem_support_iff.mpr hne)
          simp [f, h0]
      rw [hprod_eq, Finset.prod_div_distrib]
      have hnum : (∏ p ∈ L.primeFactors, (2 * (L.factorization p : ℝ) + 1)) = (lcmWeight L : ℝ) := by
        rw [lcmWeight]
        push_cast
        rfl
      have hden : (∏ p ∈ L.primeFactors, ((p : ℝ) ^ (L.factorization p))) = (L : ℝ) := by
        have hnat : (∏ p ∈ L.primeFactors, p ^ (L.factorization p)) = L := by
          have := Nat.factorization_prod_pow_eq_self hL0
          simpa [Finsupp.prod, Nat.support_factorization] using this
        exact_mod_cast hnat
      rw [hnum, hden]
    calc
      ∑ L ∈ SM, (lcmWeight L : ℝ) / (L : ℝ)
          = ∑ L ∈ SM, ∏ p : P, f p.1 (ψ L p) := Finset.sum_congr rfl hψ_val
      _ = ∑ e ∈ SM.image ψ, ∏ p : P, f p.1 (e p) := by
            rw [Finset.sum_image hψ_inj]
      _ ≤ ∑ e ∈ E, ∏ p : P, f p.1 (e p) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
            · intro e he
              rcases Finset.mem_image.mp he with ⟨L, hL, rfl⟩
              exact hψ_maps L hL
            · intro e _ _
              refine Finset.prod_nonneg fun p _ => ?_
              dsimp [f]
              split_ifs <;> positivity
  have hstep4 :
      ∏ p ∈ P, ∑ k ∈ Finset.range (M + 1), f p k ≤ Real.exp 36 := by
    have hprod_le :
        ∏ p ∈ P, ∑ k ∈ Finset.range (M + 1), f p k ≤
          ∏ p ∈ P, Real.exp (18 / (p : ℝ)) := by
      refine Finset.prod_le_prod ?_ ?_
      · intro p _
        refine Finset.sum_nonneg fun k _ => ?_
        dsimp [f]; split_ifs <;> positivity
      · intro p hp
        have hsplit :
            ∑ k ∈ Finset.range (M + 1), f p k =
              1 + ∑ k ∈ Finset.Icc 1 M, ((2 * (k : ℝ) + 1) / (p : ℝ) ^ k) := by
          rw [Finset.sum_range_succ']
          simp only [f, ↓reduceIte, add_comm]
          congr 1
          refine Finset.sum_nbij (fun j => j + 1) ?_ ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢; omega
          · intro j₁ _ j₂ _ heq
            dsimp only at heq; omega
          · intro k hk
            refine ⟨k - 1, ?_, ?_⟩
            · simp only [Finset.mem_coe, Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
            · dsimp only; have := (Finset.mem_Icc.mp (Finset.mem_coe.mp hk)).1; omega
          · intro j _
            simp [Nat.succ_ne_zero]
        rw [hsplit]
        have hloc := local_factor_sum_le (hP p hp).1.two_le M
        calc
          1 + ∑ k ∈ Finset.Icc 1 M, ((2 * (k : ℝ) + 1) / (p : ℝ) ^ k)
              ≤ 1 + 18 / (p : ℝ) := by linarith
          _ ≤ Real.exp (18 / (p : ℝ)) := by linarith [Real.add_one_le_exp (18 / (p : ℝ))]
    have hsum_inv : ∑ p ∈ P, (18 / (p : ℝ)) ≤ 36 := by
      have hY1_pos : 0 < Y₁ := by linarith
      have hPsub : P ⊆ Finset.Icc 1 ⌊2 * Y₁⌋₊ := by
        intro p hp
        rw [Finset.mem_Icc]
        refine ⟨(hP p hp).1.one_lt.le, ?_⟩
        exact Nat.le_floor (hP p hp).2.2
      have hPcard : (P.card : ℝ) ≤ 2 * Y₁ := by
        have h1 : (P.card : ℝ) ≤ ((Finset.Icc 1 ⌊2 * Y₁⌋₊).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hPsub
        have h2 : ((Finset.Icc 1 ⌊2 * Y₁⌋₊).card : ℝ) = (⌊2 * Y₁⌋₊ : ℝ) := by
          simp
        have h3 : (⌊2 * Y₁⌋₊ : ℝ) ≤ 2 * Y₁ := Nat.floor_le (by linarith)
        linarith
      calc
        ∑ p ∈ P, (18 / (p : ℝ)) ≤ ∑ _p ∈ P, (18 / Y₁) := by
          refine Finset.sum_le_sum fun p hp => ?_
          exact div_le_div_of_nonneg_left (by norm_num) hY1_pos (hP p hp).2.1
        _ = (P.card : ℝ) * (18 / Y₁) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * Y₁) * (18 / Y₁) := mul_le_mul_of_nonneg_right hPcard (by positivity)
        _ = 36 := by field_simp [hY1_pos.ne']; ring
    calc
      ∏ p ∈ P, ∑ k ∈ Finset.range (M + 1), f p k
          ≤ ∏ p ∈ P, Real.exp (18 / (p : ℝ)) := hprod_le
      _ = Real.exp (∑ p ∈ P, (18 / (p : ℝ))) := (Real.exp_sum P _).symm
      _ ≤ Real.exp 36 := Real.exp_le_exp.mpr hsum_inv
  calc
    ∑ n ∈ Finset.Icc 1 M, ((smoothDivCount P n : ℝ) ^ 2)
        ≤ ∑ n ∈ Finset.Icc 1 M, ∑ L ∈ smoothDivisors P n, (lcmWeight L : ℝ) := hstep1
    _ ≤ (M : ℝ) * ∑ L ∈ SM, (lcmWeight L : ℝ) / (L : ℝ) := hstep2
    _ ≤ (M : ℝ) * ∏ p ∈ P, ∑ k ∈ Finset.range (M + 1), f p k :=
          mul_le_mul_of_nonneg_left hstep3 (Nat.cast_nonneg M)
    _ ≤ (M : ℝ) * Real.exp 36 := mul_le_mul_of_nonneg_left hstep4 (Nat.cast_nonneg M)
    _ = Real.exp 36 * (M : ℝ) := mul_comm _ _

/-! ### Abel summation tail bound -/

private lemma abel_sum_inv_sq (f : ℕ → ℝ) (A N : ℕ) (hAN : A ≤ N) (hA : 1 ≤ A) :
    let S := fun k => ∑ n ∈ Finset.Icc 1 k, f n
    ∑ n ∈ Finset.Icc A N, f n / (n : ℝ) ^ 2 =
      S N / (N : ℝ) ^ 2 - S (A - 1) / (A : ℝ) ^ 2 +
        ∑ n ∈ Finset.Icc A (N - 1), S n * (1 / (n : ℝ) ^ 2 - 1 / ((n + 1 : ℕ) : ℝ) ^ 2) := by
  intro S
  have hdiff : ∀ n : ℕ, 1 ≤ n → f n = S n - S (n - 1) := by
    intro n hn
    dsimp [S]
    have hsplit : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : n ∉ Finset.Icc 1 (n - 1) := by
      simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnotmem]
    ring
  induction N, hAN using Nat.le_induction with
  | base =>
    have hempty : Finset.Icc A (A - 1) = ∅ := by
      ext k; simp only [Finset.mem_Icc, Finset.not_mem_empty, iff_false]; omega
    rw [Finset.Icc_self, Finset.sum_singleton, hempty, Finset.sum_empty, add_zero]
    rw [hdiff A hA, sub_div]
  | succ k hk ih =>
    have hsplit1 : Finset.Icc A (k + 1) = insert (k + 1) (Finset.Icc A k) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot1 : k + 1 ∉ Finset.Icc A k := by simp only [Finset.mem_Icc]; omega
    have hsplit2 : Finset.Icc A k = insert k (Finset.Icc A (k - 1)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot2 : k ∉ Finset.Icc A (k - 1) := by simp only [Finset.mem_Icc]; omega
    rw [hsplit1, Finset.sum_insert hnot1, ih]
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub, hsplit2, Finset.sum_insert hnot2, hdiff (k + 1) (by omega), hsub]
    ring

private lemma telescope_inv (A N : ℕ) (hAN : A ≤ N) (hA : 1 ≤ A) :
    ∑ n ∈ Finset.Icc A (N - 1), (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) =
      1 / (A : ℝ) - 1 / (N : ℝ) := by
  induction N, hAN using Nat.le_induction with
  | base =>
    have hempty : Finset.Icc A (A - 1) = ∅ := by
      ext k; simp only [Finset.mem_Icc, Finset.not_mem_empty, iff_false]; omega
    rw [hempty, Finset.sum_empty, sub_self]
  | succ k hk ih =>
    have hsplit : Finset.Icc A k = insert k (Finset.Icc A (k - 1)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k ∉ Finset.Icc A (k - 1) := by simp only [Finset.mem_Icc]; omega
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub, hsplit, Finset.sum_insert hnot, ih]
    ring

private lemma sum_tail_inv_sq_le (f : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hf_nonneg : ∀ n, 0 ≤ f n)
    (hf_sum : ∀ M : ℕ, ∑ n ∈ Finset.Icc 1 M, f n ≤ B * (M : ℝ))
    (A N : ℕ) (hA : 1 ≤ A) :
    ∑ n ∈ Finset.Icc A N, f n / (n : ℝ) ^ 2 ≤ 3 * B / (A : ℝ) := by
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
  by_cases hAN : A ≤ N
  · have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    let S : ℕ → ℝ := fun k => ∑ n ∈ Finset.Icc 1 k, f n
    have hS_nonneg : ∀ k, 0 ≤ S k := fun k => Finset.sum_nonneg (fun n _ => hf_nonneg n)
    have habel := abel_sum_inv_sq f A N hAN hA
    dsimp only at habel
    rw [habel]
    have hS_div_nonneg : 0 ≤ S (A - 1) / (A : ℝ) ^ 2 :=
      div_nonneg (hS_nonneg (A - 1)) (sq_nonneg _)
    have hlast : S N / (N : ℝ) ^ 2 ≤ B / (N : ℝ) := by
      calc
        S N / (N : ℝ) ^ 2 ≤ (B * (N : ℝ)) / (N : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right (hf_sum N) (sq_nonneg _)
        _ = B / (N : ℝ) := by field_simp [hN_pos.ne']; ring
    have hmid :
        ∑ n ∈ Finset.Icc A (N - 1), S n * (1 / (n : ℝ) ^ 2 - 1 / ((n + 1 : ℕ) : ℝ) ^ 2) ≤
          3 * B * (1 / (A : ℝ) - 1 / (N : ℝ)) := by
      calc
        ∑ n ∈ Finset.Icc A (N - 1), S n * (1 / (n : ℝ) ^ 2 - 1 / ((n + 1 : ℕ) : ℝ) ^ 2)
            ≤ ∑ n ∈ Finset.Icc A (N - 1),
                (3 * B) * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) := by
              refine Finset.sum_le_sum fun n hn => ?_
              have hn1 : 1 ≤ n := hA.trans (Finset.mem_Icc.mp hn).1
              have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
              have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
              have hdiff_nonneg : 0 ≤ 1 / (n : ℝ) ^ 2 - 1 / ((n + 1 : ℕ) : ℝ) ^ 2 := by
                have hle : (n : ℝ) ^ 2 ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
                  have : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
                  nlinarith
                have := one_div_le_one_div_of_le (sq_pos_of_pos hn_pos) hle
                linarith
              have hSn : S n * (1 / (n : ℝ) ^ 2 - 1 / ((n + 1 : ℕ) : ℝ) ^ 2) ≤
                  (B * (n : ℝ)) * (1 / (n : ℝ) ^ 2 - 1 / ((n + 1 : ℕ) : ℝ) ^ 2) :=
                mul_le_mul_of_nonneg_right (hf_sum n) hdiff_nonneg
              have halg :
                  (n : ℝ) * (1 / (n : ℝ) ^ 2 - 1 / ((n + 1 : ℕ) : ℝ) ^ 2) ≤
                    3 * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) := by
                have h1 : (n : ℝ) * (1 / (n : ℝ) ^ 2 - 1 / ((n + 1 : ℕ) : ℝ) ^ 2) =
                    (2 * (n : ℝ) + 1) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2) := by
                  push_cast; field_simp [hn_pos.ne', (by positivity : ((n : ℝ) + 1) ≠ 0)]; ring
                have h2 : 3 * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) =
                    (3 * ((n : ℝ) + 1)) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2) := by
                  push_cast; field_simp [hn_pos.ne', (by positivity : ((n : ℝ) + 1) ≠ 0)]; ring
                rw [h1, h2]
                exact div_le_div_of_nonneg_right (by linarith) (by positivity)
              calc
                S n * (1 / (n : ℝ) ^ 2 - 1 / ((n + 1 : ℕ) : ℝ) ^ 2)
                    ≤ B * ((n : ℝ) * (1 / (n : ℝ) ^ 2 - 1 / ((n + 1 : ℕ) : ℝ) ^ 2)) := by
                      linarith
                _ ≤ B * (3 * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ))) :=
                      mul_le_mul_of_nonneg_left halg hB
                _ = (3 * B) * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) := by ring
        _ = (3 * B) * ∑ n ∈ Finset.Icc A (N - 1), (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) := by
              rw [← Finset.mul_sum]
        _ = 3 * B * (1 / (A : ℝ) - 1 / (N : ℝ)) := by rw [telescope_inv A N hAN hA]
    have hBN_nonneg : 0 ≤ B / (N : ℝ) := div_nonneg hB hN_pos.le
    calc
      S N / (N : ℝ) ^ 2 - S (A - 1) / (A : ℝ) ^ 2 +
          ∑ n ∈ Finset.Icc A (N - 1), S n * (1 / (n : ℝ) ^ 2 - 1 / ((n + 1 : ℕ) : ℝ) ^ 2)
          ≤ B / (N : ℝ) + 3 * B * (1 / (A : ℝ) - 1 / (N : ℝ)) := by linarith
      _ = 3 * B / (A : ℝ) - 2 * (B / (N : ℝ)) := by ring
      _ ≤ 3 * B / (A : ℝ) := by linarith
  · have hempty : Finset.Icc A N = ∅ := by
      ext k; simp only [Finset.mem_Icc, Finset.not_mem_empty, iff_false]; omega
    rw [hempty, Finset.sum_empty]
    positivity

/-! ### Main theorem: `momentComputation` -/

set_option maxHeartbeats 1200000 in
theorem momentComputation : MomentComputationStatement := by
  rcases halaszMontgomeryVaughan with ⟨C_MV, hC_MV_pos, hMV⟩
  refine ⟨12 * C_MV * Real.exp 36, by positivity, ?_⟩
  intro Y₁ Y₂ X T a c hY1 hY12 hX hT ha hc
  set ℓ : ℕ := mrMomentL Y₁ Y₂
  have hℓ_bounds := mrMomentL_bounds hY1 hY12
  rcases hℓ_bounds with ⟨hℓ_ge1, hY2_le_pow, hpow_le_Y1Y2⟩
  have hY1_pos : 0 < Y₁ := by linarith
  have hY2_pos : 0 < Y₂ := by linarith
  have hX_pos : 0 < X := by linarith
  have hT_pos : 0 < T := by linarith
  let Pset : Finset ℕ :=
    (Finset.Icc 2 ⌊2 * Y₁⌋₊).filter (fun p => Nat.Prime p ∧ Y₁ ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * Y₁)
  let Mset : Finset ℕ :=
    (Finset.Icc ⌊X / Y₂⌋₊ ⌊2 * (X / Y₂)⌋₊).filter (· ≠ 0)
  have hPset_prop : ∀ p ∈ Pset, Nat.Prime p ∧ Y₁ ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * Y₁ := by
    intro p hp; exact (Finset.mem_filter.mp hp).2
  have hdense_eq : ∀ t : ℝ,
      mrDenseDyadicPoly a X Y₂ t =
        ∑ m ∈ Mset, a m / (m : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I) := by
    intro t
    unfold mrDenseDyadicPoly
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro m hm hmnot
    have hm0 : m = 0 := by
      by_contra hne
      exact hmnot (Finset.mem_filter.mpr ⟨hm, hne⟩)
    subst hm0
    rw [zero_cpow_one_add_mul_I, div_zero]
  by_cases hMempty : Mset = ∅
  · have hzero : ∀ t : ℝ,
        ‖(mrPrimeDyadicPoly c Y₁ t) ^ ℓ * mrDenseDyadicPoly a X Y₂ t‖ ^ 2 = 0 := by
      intro t
      rw [hdense_eq t, hMempty, Finset.sum_empty, mul_zero, norm_zero, zero_pow (by norm_num)]
    simp_rw [hzero]
    rw [intervalIntegral.integral_zero]
    positivity
  · let N : ℕ := ⌊(2 : ℝ) ^ (ℓ + 1) * Y₁ * X⌋₊
    have hN_ge1 : 1 ≤ N := by
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (ℓ + 1) := one_le_pow₀ (by norm_num)
      have h12 : (1 : ℝ) ≤ (2 : ℝ) ^ (ℓ + 1) * Y₁ := by nlinarith
      have h1 : ((1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (ℓ + 1) * Y₁ * X := by
        push_cast; nlinarith
      exact Nat.le_floor h1
    have hN_le : (N : ℝ) ≤ (2 : ℝ) ^ (ℓ + 1) * Y₁ * X := Nat.floor_le (by positivity)
    let Pairs : Finset ((Fin ℓ → ℕ) × ℕ) :=
      Fintype.piFinset (fun _ : Fin ℓ => Pset) ×ˢ Mset
    let prodVal : (Fin ℓ → ℕ) × ℕ → ℕ := fun pm => (∏ i : Fin ℓ, pm.1 i) * pm.2
    have hprod_bounds : ∀ pm ∈ Pairs,
        1 ≤ prodVal pm ∧ X / 2 ≤ (prodVal pm : ℝ) ∧ prodVal pm ≤ N := by
      intro pm hpm
      simp only [Pairs, Finset.mem_product, Fintype.mem_piFinset] at hpm
      rcases hpm with ⟨hp, hm⟩
      have hm_Icc := (Finset.mem_filter.mp hm).1
      have hm_ne0 : pm.2 ≠ 0 := (Finset.mem_filter.mp hm).2
      have hm_ge1 : 1 ≤ pm.2 := Nat.pos_of_ne_zero hm_ne0
      have hm_low : X / (2 * Y₂) ≤ (pm.2 : ℝ) := by
        have hhalf := half_le_nat_of_ge_floor (u := X / Y₂) hm_ge1 (Finset.mem_Icc.mp hm_Icc).1
        have hdiv : X / (2 * Y₂) = X / Y₂ / 2 := by ring
        linarith
      have hm_high : (pm.2 : ℝ) ≤ 2 * (X / Y₂) := by
        have h1 : (pm.2 : ℝ) ≤ (⌊2 * (X / Y₂)⌋₊ : ℝ) := by
          exact_mod_cast (Finset.mem_Icc.mp hm_Icc).2
        exact h1.trans (Nat.floor_le (by positivity))
      have hp_ge1 : 1 ≤ ∏ i : Fin ℓ, pm.1 i :=
        Finset.one_le_prod' fun i _ => (hPset_prop _ (hp i)).1.one_lt.le
      have hp_low : Y₁ ^ ℓ ≤ (∏ i : Fin ℓ, (pm.1 i : ℝ)) := by
        calc
          Y₁ ^ ℓ = ∏ _i : Fin ℓ, Y₁ := by simp
          _ ≤ ∏ i : Fin ℓ, (pm.1 i : ℝ) :=
              Finset.prod_le_prod (fun _ _ => hY1_pos.le) (fun i _ => (hPset_prop _ (hp i)).2.1)
      have hp_high : (∏ i : Fin ℓ, (pm.1 i : ℝ)) ≤ (2 * Y₁) ^ ℓ := by
        calc
          ∏ i : Fin ℓ, (pm.1 i : ℝ) ≤ ∏ _i : Fin ℓ, (2 * Y₁) :=
              Finset.prod_le_prod (fun i _ => Nat.cast_nonneg _) (fun i _ => (hPset_prop _ (hp i)).2.2)
          _ = (2 * Y₁) ^ ℓ := by simp
      have hcast : (prodVal pm : ℝ) = (∏ i : Fin ℓ, (pm.1 i : ℝ)) * (pm.2 : ℝ) := by
        dsimp [prodVal]; push_cast; rfl
      refine ⟨Nat.mul_pos hp_ge1 hm_ge1, ?_, ?_⟩
      · rw [hcast]
        calc
          X / 2 = Y₂ * (X / (2 * Y₂)) := by field_simp [hY2_pos.ne']; ring
          _ ≤ Y₁ ^ ℓ * (X / (2 * Y₂)) := mul_le_mul_of_nonneg_right hY2_le_pow (by positivity)
          _ ≤ (∏ i : Fin ℓ, (pm.1 i : ℝ)) * (pm.2 : ℝ) :=
              mul_le_mul hp_low hm_low (by positivity) (by positivity)
      · apply Nat.le_floor
        rw [hcast]
        calc
          (∏ i : Fin ℓ, (pm.1 i : ℝ)) * (pm.2 : ℝ)
              ≤ (2 * Y₁) ^ ℓ * (2 * (X / Y₂)) :=
                mul_le_mul hp_high hm_high (Nat.cast_nonneg _) (by positivity)
          _ = (2 : ℝ) ^ ℓ * Y₁ ^ ℓ * (2 * (X / Y₂)) := by rw [mul_pow]
          _ ≤ (2 : ℝ) ^ ℓ * (Y₁ * Y₂) * (2 * (X / Y₂)) := by
                have h1 : (2 : ℝ) ^ ℓ * Y₁ ^ ℓ ≤ (2 : ℝ) ^ ℓ * (Y₁ * Y₂) :=
                  mul_le_mul_of_nonneg_left hpow_le_Y1Y2 (by positivity)
                exact mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = (2 : ℝ) ^ (ℓ + 1) * Y₁ * X := by
                rw [pow_succ]; field_simp [hY2_pos.ne']; ring
    let d : ℕ → ℂ := fun n =>
      ∑ pm ∈ Pairs.filter (fun pm => prodVal pm = n),
        (∏ i : Fin ℓ, c (pm.1 i)) * a pm.2
    have hexpand : ∀ t : ℝ,
        (mrPrimeDyadicPoly c Y₁ t) ^ ℓ * mrDenseDyadicPoly a X Y₂ t =
          ∑ n ∈ Finset.Icc 1 N,
            (d n / (n : ℂ)) * Complex.exp (((-t : ℝ) : ℂ) * (Real.log (n : ℝ) : ℂ) * Complex.I) := by
      intro t
      rw [hdense_eq t]
      have hprime_eq : mrPrimeDyadicPoly c Y₁ t =
          ∑ p ∈ Pset, c p / (p : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I) := rfl
      rw [hprime_eq, sum_pow_eq_piFinset, Finset.sum_mul_sum, ← Finset.sum_product']
      have hterm : ∀ pm ∈ Pairs,
          (∏ i : Fin ℓ, c (pm.1 i) / (pm.1 i : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)) *
              (a pm.2 / (pm.2 : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)) =
            ((∏ i : Fin ℓ, c (pm.1 i)) * a pm.2 / (prodVal pm : ℂ)) *
              Complex.exp (((-t : ℝ) : ℂ) * (Real.log (prodVal pm : ℝ) : ℂ) * Complex.I) := by
        intro pm hpm
        simp only [Pairs, Finset.mem_product, Fintype.mem_piFinset] at hpm
        have hm_ne : pm.2 ≠ 0 := (Finset.mem_filter.mp hpm.2).2
        have hp_ne : ∀ i : Fin ℓ, pm.1 i ≠ 0 := fun i => (hPset_prop _ (hpm.1 i)).1.ne_zero
        have hprod_p_ne : (∏ i : Fin ℓ, (pm.1 i : ℝ)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr (fun i _ => Nat.cast_ne_zero.mpr (hp_ne i))
        have hm_neR : (pm.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_ne
        have hlog_eq :
            Real.log (prodVal pm : ℝ) =
              (∑ i : Fin ℓ, Real.log (pm.1 i : ℝ)) + Real.log (pm.2 : ℝ) := by
          dsimp [prodVal]
          push_cast
          rw [Real.log_mul hprod_p_ne hm_neR,
              Real.log_prod (Finset.univ : Finset (Fin ℓ)) (fun i : Fin ℓ => (pm.1 i : ℝ))
                (fun i _ => Nat.cast_ne_zero.mpr (hp_ne i))]
        have hrew_p :
            ∏ i : Fin ℓ, c (pm.1 i) / (pm.1 i : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I) =
              (∏ i : Fin ℓ, c (pm.1 i)) *
                (∏ i : Fin ℓ, ((pm.1 i : ℂ)⁻¹)) *
                Complex.exp (((-t : ℝ) : ℂ) * ((∑ i : Fin ℓ, Real.log (pm.1 i : ℝ)) : ℂ) * Complex.I) := by
          have h1 : ∀ i : Fin ℓ,
              c (pm.1 i) / (pm.1 i : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I) =
                (c (pm.1 i) * (pm.1 i : ℂ)⁻¹) *
                  Complex.exp (((-t : ℝ) : ℂ) * (Real.log (pm.1 i : ℝ) : ℂ) * Complex.I) := by
            intro i
            rw [div_eq_mul_inv, inv_nat_cpow_one_add_mul_I (pm.1 i) (hp_ne i) t]
            ring
          simp_rw [h1, Finset.prod_mul_distrib, ← Complex.exp_sum]
          congr 1
          congr 1
          push_cast
          rw [Finset.mul_sum, Finset.sum_mul]
        rw [hrew_p, div_eq_mul_inv, inv_nat_cpow_one_add_mul_I pm.2 hm_ne t]
        have hcast_prod : (prodVal pm : ℂ)⁻¹ = (∏ i : Fin ℓ, ((pm.1 i : ℂ)⁻¹)) * (pm.2 : ℂ)⁻¹ := by
          dsimp [prodVal]
          push_cast
          rw [mul_inv, Finset.prod_inv_distrib]
        have hexp_mul :
            Complex.exp (((-t : ℝ) : ℂ) * ((∑ i : Fin ℓ, Real.log (pm.1 i : ℝ)) : ℂ) * Complex.I) *
              Complex.exp (((-t : ℝ) : ℂ) * (Real.log (pm.2 : ℝ) : ℂ) * Complex.I) =
            Complex.exp (((-t : ℝ) : ℂ) * (Real.log (prodVal pm : ℝ) : ℂ) * Complex.I) := by
          rw [← Complex.exp_add, hlog_eq]
          congr 1
          push_cast
          ring
        rw [div_eq_mul_inv, hcast_prod, ← hexp_mul]
        ring
      rw [Finset.sum_congr rfl hterm]
      have hmaps : ∀ pm ∈ Pairs, prodVal pm ∈ Finset.Icc 1 N := by
        intro pm hpm
        have hb := hprod_bounds pm hpm
        exact Finset.mem_Icc.mpr ⟨hb.1, hb.2.2⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun n _ => ?_
      dsimp [d]
      rw [Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun pm hpm => ?_
      have heq := (Finset.mem_filter.mp hpm).2
      rw [heq]
    -- Apply Montgomery–Vaughan via t ↦ -t
    have hMV_app :
        (∫ t in (-T)..T, ‖(mrPrimeDyadicPoly c Y₁ t) ^ ℓ * mrDenseDyadicPoly a X Y₂ t‖ ^ 2) ≤
          C_MV * (T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖d n / (n : ℂ)‖ ^ 2 := by
      have hneg :
          (∫ t in (-T)..T, ‖(mrPrimeDyadicPoly c Y₁ t) ^ ℓ * mrDenseDyadicPoly a X Y₂ t‖ ^ 2) =
            ∫ t in (-T)..T,
              ‖∑ n ∈ Finset.Icc 1 N,
                (d n / (n : ℂ)) * Complex.exp ((t : ℂ) * (Real.log (n : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
        simp_rw [hexpand]
        have := intervalIntegral.integral_comp_neg (a := -T) (b := T)
          (f := fun t : ℝ =>
            ‖∑ n ∈ Finset.Icc 1 N,
              (d n / (n : ℂ)) * Complex.exp ((t : ℂ) * (Real.log (n : ℝ) : ℂ) * Complex.I)‖ ^ 2)
        simpa [neg_neg] using this
      rw [hneg]
      exact hMV (fun n => d n / (n : ℂ)) N T hN_ge1 hT
    -- Bound ‖d n‖ ≤ ℓ! * smoothDivCount Pset n, and d n = 0 for n < X/2
    have hd_bound : ∀ n ∈ Finset.Icc 1 N,
        ‖d n‖ ≤ (Nat.factorial ℓ : ℝ) * (smoothDivCount Pset n : ℝ) := by
      intro n hn
      have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
      have hnorm_card : ‖d n‖ ≤ ((Pairs.filter (fun pm => prodVal pm = n)).card : ℝ) := by
        dsimp [d]
        calc
          ‖∑ pm ∈ Pairs.filter (fun pm => prodVal pm = n), (∏ i : Fin ℓ, c (pm.1 i)) * a pm.2‖
              ≤ ∑ pm ∈ Pairs.filter (fun pm => prodVal pm = n),
                  ‖(∏ i : Fin ℓ, c (pm.1 i)) * a pm.2‖ := norm_sum_le _ _
          _ ≤ ∑ _pm ∈ Pairs.filter (fun pm => prodVal pm = n), (1 : ℝ) := by
                refine Finset.sum_le_sum fun pm _ => ?_
                rw [norm_mul, norm_prod]
                have h1 : ∏ i : Fin ℓ, ‖c (pm.1 i)‖ ≤ 1 :=
                  Finset.prod_le_one (fun i _ => norm_nonneg _) (fun i _ => hc (pm.1 i))
                exact mul_le_one₀ h1 (norm_nonneg _) (ha pm.2)
          _ = ((Pairs.filter (fun pm => prodVal pm = n)).card : ℝ) := by simp
      have hcard_le :
          (Pairs.filter (fun pm => prodVal pm = n)).card ≤
            Nat.factorial ℓ * smoothDivCount Pset n := by
        let kmap : (Fin ℓ → ℕ) × ℕ → ℕ := fun pm => ∏ i : Fin ℓ, pm.1 i
        have hkmaps : ∀ pm ∈ Pairs.filter (fun pm => prodVal pm = n),
            kmap pm ∈ smoothDivisors Pset n := by
          intro pm hpm
          rw [Finset.mem_filter] at hpm
          rcases hpm with ⟨hpmP, hval⟩
          simp only [Pairs, Finset.mem_product, Fintype.mem_piFinset] at hpmP
          simp only [smoothDivisors, Finset.mem_filter, Nat.mem_divisors]
          refine ⟨⟨⟨pm.2, hval.symm⟩, hn0⟩, ?_⟩
          intro q hq
          have hq_prime := Nat.prime_of_mem_primeFactors hq
          have hq_dvd := Nat.dvd_of_mem_primeFactors hq
          rcases (hq_prime.prime.dvd_finset_prod_iff (fun i : Fin ℓ => pm.1 i)).mp hq_dvd with ⟨i, _, hqi⟩
          have hpi_prime := (hPset_prop _ (hpmP.1 i)).1
          have hq_eq : q = pm.1 i := (Nat.prime_dvd_prime_iff_eq hq_prime hpi_prime).mp hqi
          rw [hq_eq]
          exact hpmP.1 i
        rw [Finset.card_eq_sum_card_fiberwise hkmaps]
        calc
          ∑ k ∈ smoothDivisors Pset n,
              ((Pairs.filter (fun pm => prodVal pm = n)).filter (fun pm => kmap pm = k)).card
              ≤ ∑ _k ∈ smoothDivisors Pset n, Nat.factorial ℓ := by
                refine Finset.sum_le_sum fun k _ => ?_
                set Fk := (Pairs.filter (fun pm => prodVal pm = n)).filter (fun pm => kmap pm = k)
                by_cases hFk : Fk.Nonempty
                · rcases hFk with ⟨pm₀, hpm₀⟩
                  have hpm₀' := hpm₀
                  simp only [Fk, Finset.mem_filter, Pairs, Finset.mem_product,
                    Fintype.mem_piFinset] at hpm₀'
                  have hk_ne0 : k ≠ 0 := by
                    rw [← hpm₀'.2]
                    exact Finset.prod_ne_zero_iff.mpr (fun i _ => (hPset_prop _ (hpm₀'.1.1.1 i)).1.ne_zero)
                  have hsub : Fk ⊆ Finset.univ.image (fun σ : Equiv.Perm (Fin ℓ) => (pm₀.1 ∘ σ, pm₀.2)) := by
                    intro pm hpm
                    simp only [Fk, Finset.mem_filter, Pairs, Finset.mem_product,
                      Fintype.mem_piFinset] at hpm
                    have hm_eq : pm.2 = pm₀.2 := by
                      have h1 : k * pm.2 = n := by rw [← hpm.2]; exact hpm.1.2
                      have h2 : k * pm₀.2 = n := by rw [← hpm₀'.2]; exact hpm₀'.1.2
                      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hk_ne0) (h1.trans h2.symm)
                    have hprod_eq : (∏ i : Fin ℓ, pm.1 i) = ∏ i : Fin ℓ, pm₀.1 i :=
                      hpm.2.trans hpm₀'.2.symm
                    rcases exists_perm_of_prime_prod_eq
                        (fun i => (hPset_prop _ (hpm.1.1.1 i)).1)
                        (fun i => (hPset_prop _ (hpm₀'.1.1.1 i)).1) hprod_eq with ⟨σ, hσ⟩
                    exact Finset.mem_image.mpr ⟨σ, Finset.mem_univ σ, Prod.ext hσ.symm hm_eq.symm⟩
                  calc
                    Fk.card ≤ (Finset.univ.image (fun σ : Equiv.Perm (Fin ℓ) => (pm₀.1 ∘ σ, pm₀.2))).card :=
                      Finset.card_le_card hsub
                    _ ≤ (Finset.univ : Finset (Equiv.Perm (Fin ℓ))).card := Finset.card_image_le
                    _ = Nat.factorial ℓ := by simp [Fintype.card_perm]
                · rw [Finset.not_nonempty_iff_eq_empty.mp hFk, Finset.card_empty]
                  exact Nat.zero_le _
          _ = smoothDivCount Pset n * Nat.factorial ℓ := by
                rw [Finset.sum_const, smul_eq_mul, smoothDivCount]
          _ = Nat.factorial ℓ * smoothDivCount Pset n := mul_comm _ _
      exact hnorm_card.trans (by exact_mod_cast hcard_le)
    have hd_zero_lt : ∀ n : ℕ, (n : ℝ) < X / 2 → d n = 0 := by
      intro n hn
      dsimp [d]
      refine Finset.sum_eq_zero fun pm hpm => ?_
      rw [Finset.mem_filter] at hpm
      have hge := (hprod_bounds pm hpm.1).2.1
      rw [hpm.2] at hge
      linarith
    -- Restrict sum to n ∈ Icc A N where A = ⌈X/2⌉₊
    let A : ℕ := ⌈X / 2⌉₊
    have hA_ge1 : 1 ≤ A := by
      have : (0 : ℝ) < X / 2 := by linarith
      exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr this).ne'
    have hA_ge : X / 2 ≤ (A : ℝ) := Nat.le_ceil (X / 2)
    have hsum_d_le :
        ∑ n ∈ Finset.Icc 1 N, ‖d n / (n : ℂ)‖ ^ 2 ≤
          (Nat.factorial ℓ : ℝ) ^ 2 * (6 * Real.exp 36 / X) := by
      have h1 :
          ∑ n ∈ Finset.Icc 1 N, ‖d n / (n : ℂ)‖ ^ 2 =
            ∑ n ∈ Finset.Icc A N, ‖d n / (n : ℂ)‖ ^ 2 := by
        symm
        refine Finset.sum_subset ?_ ?_
        · intro n hn
          simp only [Finset.mem_Icc] at hn ⊢
          exact ⟨hA_ge1.trans hn.1, hn.2⟩
        · intro n hn hnot
          simp only [Finset.mem_Icc] at hn hnot
          have hn_lt_A : n < A := by omega
          have hn_lt_X : (n : ℝ) < X / 2 := by
            by_contra hge
            push_neg at hge
            have : A ≤ n := Nat.ceil_le.mpr hge
            omega
          rw [hd_zero_lt n hn_lt_X, zero_div, norm_zero, zero_pow (by norm_num)]
      rw [h1]
      have h2 :
          ∑ n ∈ Finset.Icc A N, ‖d n / (n : ℂ)‖ ^ 2 ≤
            (Nat.factorial ℓ : ℝ) ^ 2 *
              ∑ n ∈ Finset.Icc A N, ((smoothDivCount Pset n : ℝ) ^ 2) / (n : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun n hn => ?_
        have hn_Icc : n ∈ Finset.Icc 1 N := by
          simp only [Finset.mem_Icc] at hn ⊢
          exact ⟨hA_ge1.trans hn.1, hn.2⟩
        rw [norm_div, Complex.norm_natCast, div_pow]
        have hdn := hd_bound n hn_Icc
        have hsq : ‖d n‖ ^ 2 ≤ ((Nat.factorial ℓ : ℝ) * (smoothDivCount Pset n : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hdn 2
        rw [mul_pow] at hsq
        calc
          ‖d n‖ ^ 2 / (n : ℝ) ^ 2
              ≤ ((Nat.factorial ℓ : ℝ) ^ 2 * (smoothDivCount Pset n : ℝ) ^ 2) / (n : ℝ) ^ 2 :=
                div_le_div_of_nonneg_right hsq (sq_nonneg _)
          _ = (Nat.factorial ℓ : ℝ) ^ 2 * ((smoothDivCount Pset n : ℝ) ^ 2 / (n : ℝ) ^ 2) := by
                ring
      have htail :
          ∑ n ∈ Finset.Icc A N, ((smoothDivCount Pset n : ℝ) ^ 2) / (n : ℝ) ^ 2 ≤
            6 * Real.exp 36 / X := by
        have h3 := sum_tail_inv_sq_le
          (fun n => (smoothDivCount Pset n : ℝ) ^ 2) (Real.exp 36) (Real.exp_pos 36).le
          (fun _ => sq_nonneg _) (sum_smoothDivCount_sq_le hY1 Pset hPset_prop) A N hA_ge1
        have h4 : 3 * Real.exp 36 / (A : ℝ) ≤ 6 * Real.exp 36 / X := by
          have : 3 * Real.exp 36 / (A : ℝ) ≤ 3 * Real.exp 36 / (X / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by linarith) hA_ge
          have heq : 3 * Real.exp 36 / (X / 2) = 6 * Real.exp 36 / X := by
            field_simp [hX_pos.ne']; ring
          linarith
        exact h3.trans h4
      exact h2.trans (mul_le_mul_of_nonneg_left htail (sq_nonneg _))
    -- Final algebra combining all bounds
    have hfac_le : (Nat.factorial ℓ : ℝ) ^ 2 ≤ (Nat.factorial (ℓ + 1) : ℝ) ^ 2 := by
      have hnat : Nat.factorial ℓ ≤ Nat.factorial (ℓ + 1) := Nat.factorial_le (Nat.le_succ ℓ)
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hnat) 2
    have hTN_div : (T + (N : ℝ)) / X ≤ 2 * (T / X + (2 : ℝ) ^ ℓ * Y₁) := by
      have h1 : T + (N : ℝ) ≤ T + (2 : ℝ) ^ (ℓ + 1) * Y₁ * X := by linarith
      have h2 : (T + (N : ℝ)) / X ≤ (T + (2 : ℝ) ^ (ℓ + 1) * Y₁ * X) / X :=
        div_le_div_of_nonneg_right h1 hX_pos.le
      have h3 : (T + (2 : ℝ) ^ (ℓ + 1) * Y₁ * X) / X = T / X + 2 * ((2 : ℝ) ^ ℓ * Y₁) := by
        rw [pow_succ]; field_simp [hX_pos.ne']; ring
      have hTX_nonneg : 0 ≤ T / X := by positivity
      linarith
    calc
      (∫ t in (-T)..T, ‖(mrPrimeDyadicPoly c Y₁ t) ^ ℓ * mrDenseDyadicPoly a X Y₂ t‖ ^ 2)
          ≤ C_MV * (T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖d n / (n : ℂ)‖ ^ 2 := hMV_app
      _ ≤ C_MV * (T + (N : ℝ)) * ((Nat.factorial ℓ : ℝ) ^ 2 * (6 * Real.exp 36 / X)) :=
            mul_le_mul_of_nonneg_left hsum_d_le (by positivity)
      _ = (6 * C_MV * Real.exp 36) * ((T + (N : ℝ)) / X) * (Nat.factorial ℓ : ℝ) ^ 2 := by
            ring
      _ ≤ (6 * C_MV * Real.exp 36) * (2 * (T / X + (2 : ℝ) ^ ℓ * Y₁)) *
            (Nat.factorial (ℓ + 1) : ℝ) ^ 2 := by
            have hstepA :
                (6 * C_MV * Real.exp 36) * ((T + (N : ℝ)) / X) ≤
                  (6 * C_MV * Real.exp 36) * (2 * (T / X + (2 : ℝ) ^ ℓ * Y₁)) :=
              mul_le_mul_of_nonneg_left hTN_div (by positivity)
            exact mul_le_mul hstepA hfac_le (sq_nonneg _) (by positivity)
      _ = 12 * C_MV * Real.exp 36 * (T / X + (2 : ℝ) ^ ℓ * Y₁) *
            (Nat.factorial (ℓ + 1) : ℝ) ^ 2 := by ring

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare
