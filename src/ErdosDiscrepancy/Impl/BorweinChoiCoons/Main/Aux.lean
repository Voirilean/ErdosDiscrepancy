import Mathlib
import ErdosDiscrepancy.Impl.BorweinChoiCoons.Basic

/-!
# Auxiliary lemmas for the Section 4 assembly (`M04H`)

Contains:
1. Primitive-character reduction for `pret1 (hFac g χ t) X` (via `χ.conductor` and
   `χ.primitiveCharacter`).
2. The degenerate `q = 1` contradiction directly from the weighted second moment bound and the
   equidistribution lower bound on `classSum (hFac g χ t) X 1 1`.
-/

noncomputable section

open scoped BigOperators Classical
open ErdosDiscrepancy.Specs.Statements

namespace ErdosDiscrepancy.Impl.BorweinChoiCoons

/-- Upper bound `∑' n : ℕ, 1 / (n : ℝ) ^ σ ≤ 1 + 1 / (σ - 1)` for `1 < σ`. -/
theorem tsum_one_div_nat_rpow_le {σ : ℝ} (hσ : 1 < σ) :
    ∑' n : ℕ, 1 / (n : ℝ) ^ σ ≤ 1 + 1 / (σ - 1) := by
  have hsum : Summable (fun n : ℕ => 1 / (n : ℝ) ^ σ) :=
    Real.summable_one_div_nat_rpow.mpr hσ
  have hstep : ∀ n : ℕ, 1 ≤ n →
      1 / ((n + 1 : ℕ) : ℝ) ^ σ ≤
        ((n : ℝ) ^ (1 - σ) - ((n + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    let F : ℝ → ℝ := fun x => -(x ^ (1 - σ)) / (σ - 1)
    have hdiff : ∀ x ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1),
        HasDerivAt F (x ^ (-σ)) x := by
      intro x hx
      have hx_pos : 0 < x := lt_of_lt_of_le hn_pos hx.1
      have h1 : HasDerivAt (fun y : ℝ => y ^ (1 - σ)) ((1 - σ) * x ^ ((1 - σ) - 1)) x :=
        Real.hasDerivAt_rpow_const (Or.inl hx_pos.ne')
      have h2 : HasDerivAt F (-((1 - σ) * x ^ ((1 - σ) - 1)) / (σ - 1)) x :=
        (h1.neg).div_const (σ - 1)
      convert h2 using 1
      have hne : σ - 1 ≠ 0 := by linarith
      have hexp : (1 - σ) - 1 = -σ := by ring
      rw [hexp]
      field_simp [hne]
      ring
    have hcont : ContinuousOn F (Set.Icc (n : ℝ) ((n : ℝ) + 1)) :=
      fun x hx => (hdiff x hx).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F (fun x => x ^ (-σ))
      (by linarith : (n : ℝ) < (n : ℝ) + 1) hcont
      (fun x hx => hdiff x ⟨hx.1.le, hx.2.le⟩)
    have hc_pos : 0 < c := lt_trans hn_pos hc.1
    have hmono : ((n : ℝ) + 1) ^ (-σ) ≤ c ^ (-σ) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg hc_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hc_pos σ)
        (Real.rpow_le_rpow hc_pos.le hc.2.le (by linarith))
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [hcast, one_div, ← Real.rpow_neg (by positivity)]
    refine hmono.trans ?_
    rw [hslope]
    simp only [F, add_sub_cancel_left, div_one]
    ring_nf
    exact le_rfl
  have hσ1 : 0 < σ - 1 := by linarith
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, 1 / (n : ℝ) ^ σ ≤ 1 + 1 / (σ - 1) := by
    intro N
    rcases N with _ | _ | M
    · simp only [Finset.range_zero, Finset.sum_empty]
      have : 0 ≤ 1 / (σ - 1) := by positivity
      linarith
    · rw [Finset.sum_range_one, Nat.cast_zero, Real.zero_rpow (by linarith : σ ≠ 0), div_zero]
      have : 0 ≤ 1 / (σ - 1) := by positivity
      linarith
    · rw [Finset.sum_range_succ', Nat.cast_zero, Real.zero_rpow (by linarith : σ ≠ 0),
        div_zero, add_zero]
      rw [Finset.sum_range_succ', Nat.cast_one, Real.one_rpow, div_one]
      have htele : ∑ k ∈ Finset.range M, 1 / ((k + 1 + 1 : ℕ) : ℝ) ^ σ ≤ 1 / (σ - 1) := by
        calc ∑ k ∈ Finset.range M, 1 / ((k + 1 + 1 : ℕ) : ℝ) ^ σ
            ≤ ∑ k ∈ Finset.range M,
                (((k + 1 : ℕ) : ℝ) ^ (1 - σ) - ((k + 1 + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) :=
              Finset.sum_le_sum fun k _ => hstep (k + 1) (by omega)
          _ = (∑ k ∈ Finset.range M,
                (((k + 1 : ℕ) : ℝ) ^ (1 - σ) - ((k + 1 + 1 : ℕ) : ℝ) ^ (1 - σ))) / (σ - 1) := by
              rw [Finset.sum_div]
          _ = (((0 + 1 : ℕ) : ℝ) ^ (1 - σ) - ((M + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) := by
              congr 1
              induction M with
              | zero => simp
              | succ m ih =>
                rw [Finset.sum_range_succ, ih]
                ring
          _ ≤ (1 - 0) / (σ - 1) := by
              refine div_le_div_of_nonneg_right ?_ (by linarith)
              simp only [zero_add, Nat.cast_one, Real.one_rpow]
              have : 0 ≤ ((M + 1 : ℕ) : ℝ) ^ (1 - σ) := by positivity
              linarith
          _ = 1 / (σ - 1) := by ring
      linarith
  exact le_of_tendsto hsum.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall hpart)

private theorem complex_re_le_norm (z : ℂ) : z.re ≤ ‖z‖ := by
  rw [Complex.norm_eq_abs]
  exact (le_abs_self _).trans (Complex.abs_re_le_abs z)

/-- For any Dirichlet character `χ` mod `q` (`NeZero q`), passing to its primitive character
`χ.primitiveCharacter` mod `χ.conductor` at most doubles the pretentious distance of `hFac`. -/
theorem pret1_hFac_primitiveCharacter_le {g : ℕ → ℂ}
    (hgunit : ∀ n : ℕ, 1 ≤ n → ‖g n‖ = 1)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t X : ℝ) :
    pret1 (hFac g χ.primitiveCharacter t) X ≤ 2 * pretentiousDist g χ t X := by
  rw [pretentiousDist_eq_pret1]
  unfold pret1
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  have hpp := (mem_primesTo hp).1
  rw [mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  by_cases h1 : p ∣ χ.conductor
  · dsimp only
    rw [hFac_prime_of_dvd χ.primitiveCharacter t h1, Complex.one_re, sub_self]
    have hre : (g p * starRingEnd ℂ (χ (p : ZMod q)) *
        (p : ℂ) ^ (-(t : ℂ) * Complex.I)).re ≤ 1 := by
      refine (complex_re_le_norm _).trans ?_
      rw [norm_mul, norm_mul, hgunit p hpp.one_le, RCLike.norm_conj,
        norm_natCast_cpow_it hpp.pos _ (re_neg_it t), one_mul, mul_one]
      by_cases hq : p ∣ q
      · rw [chi_prime_of_dvd χ hpp hq, norm_zero]; norm_num
      · rw [norm_chi_prime χ hpp hq]
    linarith
  · by_cases hq : p ∣ q
    · dsimp only
      rw [chi_prime_of_dvd χ hpp hq, map_zero, mul_zero, zero_mul, Complex.zero_re]
      have hnorm : ‖hFac g χ.primitiveCharacter t p‖ = 1 :=
        hFac_norm_one hgunit χ.primitiveCharacter t hpp.one_le
      have hre : -(1 : ℝ) ≤ (hFac g χ.primitiveCharacter t p).re := by
        have := Complex.abs_re_le_abs (hFac g χ.primitiveCharacter t p)
        rw [← Complex.norm_eq_abs, hnorm] at this
        linarith [(abs_le.mp this).1]
      linarith
    · dsimp only
      rw [hFac_prime_of_not_dvd χ.primitiveCharacter t h1 hpp]
      have hcop : p.Coprime q := (Nat.Prime.coprime_iff_not_dvd hpp).mpr hq
      have hch : χ (p : ZMod q) = χ.primitiveCharacter (p : ZMod χ.conductor) := by
        have hfac : χ = DirichletCharacter.changeLevel χ.conductor_dvd_level χ.primitiveCharacter :=
          Classical.choose_spec (χ.factorsThrough_conductor.2)
        have hu : ((ZMod.unitOfCoprime p hcop : (ZMod q)ˣ) : ZMod q) = (p : ZMod q) :=
          ZMod.coe_unitOfCoprime p hcop
        calc χ (p : ZMod q)
            = (DirichletCharacter.changeLevel χ.conductor_dvd_level χ.primitiveCharacter)
                (ZMod.unitOfCoprime p hcop : ZMod q) := by
              rw [hu]; exact congrArg (fun f : DirichletCharacter ℂ q => f (p : ZMod q)) hfac
          _ = χ.primitiveCharacter ((ZMod.unitOfCoprime p hcop : ZMod q).cast) :=
              DirichletCharacter.changeLevel_eq_cast_of_dvd χ.primitiveCharacter
                χ.conductor_dvd_level (ZMod.unitOfCoprime p hcop)
          _ = χ.primitiveCharacter (p : ZMod χ.conductor) := by
              rw [hu, ZMod.cast_natCast χ.conductor_dvd_level]
      rw [← hch]
      have hre : (g p * starRingEnd ℂ (χ (p : ZMod q)) *
          (p : ℂ) ^ (-(t : ℂ) * Complex.I)).re ≤ 1 := by
        refine (complex_re_le_norm _).trans ?_
        rw [norm_mul, norm_mul, hgunit p hpp.one_le, RCLike.norm_conj,
          norm_chi_prime χ hpp hq, norm_natCast_cpow_it hpp.pos _ (re_neg_it t),
          one_mul, one_mul]
      linarith

/-- For `q = 1`, `tildeChi g χ t n = 1` for all `n ≥ 1`. -/
theorem tildeChi_mod_one {g : ℕ → ℂ} (χ : DirichletCharacter ℂ 1) (t : ℝ)
    {n : ℕ} (_hn : 1 ≤ n) : tildeChi g χ t n = 1 := by
  unfold tildeChi ofPrimes
  rw [Finsupp.prod]
  refine Finset.prod_eq_one fun p hp => ?_
  have hpp := (prime_of_factorization_ne_zero (Finsupp.mem_support_iff.mp hp)).1
  have hndvd : ¬ p ∣ 1 := by
    intro h
    have := Nat.le_of_dvd Nat.one_pos h
    have := hpp.two_le
    omega
  rw [tildeVal, if_neg hndvd]
  have h1 : (p : ZMod 1) = 1 := Subsingleton.elim _ _
  rw [h1, map_one, one_pow]

/-- Bound on the telescoping real majorant for shifting `n ↦ n + m` (for `n ≥ 1`). -/
private theorem tsum_shift_real_bound {σ : ℝ} (hσ : 1 < σ) {m : ℕ} :
    (∑' n : ℕ, (1 / ((n + 1 : ℕ) : ℝ) ^ σ - 1 / ((n + 1 + m : ℕ) : ℝ) ^ σ)) ≤ (m : ℝ) := by
  have hσ_pos : 0 < σ := by linarith
  have hlogW : Summable (fun n : ℕ => 1 / (n : ℝ) ^ σ) :=
    Real.summable_one_div_nat_rpow.mpr hσ
  have h1 : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ σ) :=
    (summable_nat_add_iff 1).mpr hlogW
  have h2 : Summable (fun n : ℕ => 1 / ((n + 1 + m : ℕ) : ℝ) ^ σ) := by
    have hinj : Function.Injective (fun n : ℕ => n + 1 + m) := fun a b hab => by
      dsimp at hab; omega
    exact hlogW.comp_injective hinj
  have htsub_real : (∑' n : ℕ, (1 / ((n + 1 : ℕ) : ℝ) ^ σ - 1 / ((n + 1 + m : ℕ) : ℝ) ^ σ)) =
      (∑' n : ℕ, 1 / ((n + 1 : ℕ) : ℝ) ^ σ) - (∑' n : ℕ, 1 / ((n + 1 + m : ℕ) : ℝ) ^ σ) :=
    (h1.hasSum.sub h2.hasSum).tsum_eq
  rw [htsub_real]
  have htele : (∑' n : ℕ, 1 / ((n + 1 : ℕ) : ℝ) ^ σ) -
      (∑' n : ℕ, 1 / ((n + 1 + m : ℕ) : ℝ) ^ σ) =
      ∑ k ∈ Finset.range m, 1 / ((k + 1 : ℕ) : ℝ) ^ σ := by
    have hstep := sum_add_tsum_nat_add m h1
    have heq : (∑' n : ℕ, 1 / ((n + m + 1 : ℕ) : ℝ) ^ σ) =
        ∑' n : ℕ, 1 / ((n + 1 + m : ℕ) : ℝ) ^ σ := by
      congr 1; funext n; rw [add_right_comm n m 1]
    linarith
  rw [htele]
  calc ∑ k ∈ Finset.range m, 1 / ((k + 1 : ℕ) : ℝ) ^ σ
      ≤ ∑ _k ∈ Finset.range m, (1 : ℝ) := by
        refine Finset.sum_le_sum fun k _ => ?_
        exact div_le_one_of_le₀
          (Real.one_le_rpow (by exact_mod_cast Nat.succ_pos k) hσ_pos.le)
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ = (m : ℝ) := by simp

/-- Pointwise norm bound for the shifted Dirichlet term at `n + 1`. -/
private theorem tsum_shift_term_norm_le {h : ℕ → ℂ} (hh : ∀ n : ℕ, 1 ≤ n → ‖h n‖ = 1)
    {σ : ℝ} (hσ : 1 < σ) (m n : ℕ) :
    ‖h (n + 1 + m) / ((((n + 1 : ℕ) : ℝ) ^ σ : ℝ) : ℂ) -
      h (n + 1 + m) / ((((n + 1 + m : ℕ) : ℝ) ^ σ : ℝ) : ℂ)‖ ≤
    1 / ((n + 1 : ℕ) : ℝ) ^ σ - 1 / ((n + 1 + m : ℕ) : ℝ) ^ σ := by
  have hσ_pos : 0 < σ := by linarith
  set a : ℝ := ((n + 1 : ℕ) : ℝ) ^ σ
  set b : ℝ := ((n + 1 + m : ℕ) : ℝ) ^ σ
  have hsub_eq : h (n + 1 + m) / (a : ℂ) - h (n + 1 + m) / (b : ℂ) =
      h (n + 1 + m) * (((1 / a - 1 / b : ℝ) : ℂ)) := by
    rw [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_one,
      mul_sub, mul_one_div, mul_one_div]
  rw [hsub_eq, norm_mul, hh _ (by omega), one_mul, Complex.norm_real, Real.norm_of_nonneg]
  have hle : a ≤ b :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.le_add_right (n + 1) m)
      hσ_pos.le
  have ha_pos : 0 < a := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) σ
  have hinv : 1 / b ≤ 1 / a := one_div_le_one_div_of_le ha_pos hle
  linarith

/-- Abstract norm bound on `(∑' n, f₁ n) - (∑' n, f₂ n)` splitting off `n = 0`. -/
private theorem norm_tsum_sub_le_of_bound {f₁ f₂ : ℕ → ℂ} {g : ℕ → ℝ}
    (hf₁ : Summable f₁) (hf₂ : Summable f₂) (hg : Summable g)
    {C₀ C₁ : ℝ} (h0 : ‖f₁ 0 - f₂ 0‖ ≤ C₀)
    (hstep : ∀ n : ℕ, ‖f₁ (n + 1) - f₂ (n + 1)‖ ≤ g n)
    (hg_le : (∑' n : ℕ, g n) ≤ C₁) :
    ‖(∑' n : ℕ, f₁ n) - (∑' n : ℕ, f₂ n)‖ ≤ C₀ + C₁ := by
  have hsub : Summable (fun n : ℕ => f₁ n - f₂ n) := hf₁.sub hf₂
  have hsub1 : Summable (fun n : ℕ => f₁ (n + 1) - f₂ (n + 1)) :=
    (summable_nat_add_iff 1).mpr hsub
  have htsub : (∑' n : ℕ, f₁ n) - (∑' n : ℕ, f₂ n) =
      (f₁ 0 - f₂ 0) + ∑' n : ℕ, (f₁ (n + 1) - f₂ (n + 1)) := by
    have h1 := (hf₁.hasSum.sub hf₂.hasSum).tsum_eq.symm
    have h2 := (sum_add_tsum_nat_add 1 hsub).symm
    rw [Finset.sum_range_one] at h2
    exact h1.trans h2
  have hrest : ‖∑' n : ℕ, (f₁ (n + 1) - f₂ (n + 1))‖ ≤ C₁ :=
    (norm_tsum_le_tsum_norm hsub1.norm).trans
      ((tsum_le_tsum hstep hsub1.norm hg).trans hg_le)
  calc ‖(∑' n : ℕ, f₁ n) - (∑' n : ℕ, f₂ n)‖
      = ‖(f₁ 0 - f₂ 0) + ∑' n : ℕ, (f₁ (n + 1) - f₂ (n + 1))‖ := congrArg norm htsub
    _ ≤ ‖f₁ 0 - f₂ 0‖ + ‖∑' n : ℕ, (f₁ (n + 1) - f₂ (n + 1))‖ := norm_add_le _ _
    _ ≤ C₀ + C₁ := add_le_add h0 hrest

/-- Tail bound for shifting `n ↦ n + m` in `∑' n, h n / n^σ`. -/
private theorem tsum_shift_tail_le {h : ℕ → ℂ} (hh : ∀ n : ℕ, 1 ≤ n → ‖h n‖ = 1)
    {σ : ℝ} (hσ : 1 < σ) {m : ℕ} (hm : 1 ≤ m) :
    ‖(∑' n : ℕ, h (n + m) / (((n : ℝ) ^ σ : ℝ) : ℂ)) -
      (∑' n : ℕ, h (n + m) / ((((n + m : ℕ) : ℝ) ^ σ : ℝ) : ℂ))‖ ≤ (m : ℝ) + 1 := by
  have hσ_pos : 0 < σ := by linarith
  have hlogW : Summable (fun n : ℕ => 1 / (n : ℝ) ^ σ) :=
    Real.summable_one_div_nat_rpow.mpr hσ
  let f₁ : ℕ → ℂ := fun n => h (n + m) / (((n : ℝ) ^ σ : ℝ) : ℂ)
  let f₂ : ℕ → ℂ := fun n => h (n + m) / ((((n + m : ℕ) : ℝ) ^ σ : ℝ) : ℂ)
  have hsum1 : Summable f₁ := by
    refine Summable.of_norm_bounded _ hlogW fun n => ?_
    dsimp only [f₁]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Real.zero_rpow hσ_pos.ne']
    · rw [norm_div, hh _ (by omega), Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  have hcs' : Summable (fun n : ℕ => h n / (((n : ℝ) ^ σ : ℝ) : ℂ)) := by
    refine Summable.of_norm_bounded _ hlogW fun n => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Real.zero_rpow hσ_pos.ne']
    · rw [norm_div, hh n hn, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  have hsum2 : Summable f₂ := by
    have hinj : Function.Injective (fun n : ℕ => n + m) := fun a b hab => by
      dsimp at hab; omega
    exact hcs'.comp_injective hinj
  have h1r : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ σ) := by
    have hinj : Function.Injective (fun n : ℕ => n + 1) := fun a b hab => by
      dsimp at hab; omega
    exact hlogW.comp_injective hinj
  have h2r : Summable (fun n : ℕ => 1 / ((n + 1 + m : ℕ) : ℝ) ^ σ) := by
    have hinj : Function.Injective (fun n : ℕ => n + 1 + m) := fun a b hab => by
      dsimp at hab; omega
    exact hlogW.comp_injective hinj
  have h0_le : ‖f₁ 0 - f₂ 0‖ ≤ 1 := by
    dsimp only [f₁, f₂]
    simp only [Nat.cast_zero, Real.zero_rpow hσ_pos.ne', Complex.ofReal_zero, div_zero, zero_sub,
      norm_neg, zero_add]
    rw [norm_div, hh m hm, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    exact div_le_one_of_le₀ (Real.one_le_rpow (by exact_mod_cast hm) hσ_pos.le)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hbd := norm_tsum_sub_le_of_bound hsum1 hsum2 (h1r.sub h2r) h0_le
    (tsum_shift_term_norm_le hh hσ m) (tsum_shift_real_bound hσ)
  exact hbd.trans_eq (add_comm 1 (m : ℝ))

/-- Shifting `n ↦ n + m` in `∑' n, h n / n^σ` changes the sum by at most `2 * m` for `σ > 1`. -/
private theorem tsum_shift_diff_le {h : ℕ → ℂ} (hh : ∀ n : ℕ, 1 ≤ n → ‖h n‖ = 1)
    {σ : ℝ} (hσ : 1 < σ) {m : ℕ} (hm : 1 ≤ m) :
    ‖(∑' n : ℕ, h (n + m) / (((n : ℝ) ^ σ : ℝ) : ℂ)) -
      (∑' n : ℕ, h n / (((n : ℝ) ^ σ : ℝ) : ℂ))‖ ≤ 2 * (m : ℝ) := by
  have hσ_pos : 0 < σ := by linarith
  have hlogW : Summable (fun n : ℕ => 1 / (n : ℝ) ^ σ) :=
    Real.summable_one_div_nat_rpow.mpr hσ
  have hcs' : Summable (fun n : ℕ => h n / (((n : ℝ) ^ σ : ℝ) : ℂ)) := by
    refine Summable.of_norm_bounded _ hlogW fun n => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Real.zero_rpow hσ_pos.ne']
    · rw [norm_div, hh n hn, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hsplit : (∑' n : ℕ, h n / (((n : ℝ) ^ σ : ℝ) : ℂ)) =
      (∑' n : ℕ, h (n + m) / ((((n + m : ℕ) : ℝ) ^ σ : ℝ) : ℂ)) +
      (∑ k ∈ Finset.range m, h k / (((k : ℝ) ^ σ : ℝ) : ℂ)) := by
    rw [add_comm, sum_add_tsum_nat_add m hcs']
  rw [hsplit, sub_add_eq_sub_sub]
  have htri : ‖(∑' n : ℕ, h (n + m) / (((n : ℝ) ^ σ : ℝ) : ℂ)) -
      (∑' n : ℕ, h (n + m) / ((((n + m : ℕ) : ℝ) ^ σ : ℝ) : ℂ)) -
      ∑ k ∈ Finset.range m, h k / (((k : ℝ) ^ σ : ℝ) : ℂ)‖ ≤
      ‖(∑' n : ℕ, h (n + m) / (((n : ℝ) ^ σ : ℝ) : ℂ)) -
        (∑' n : ℕ, h (n + m) / ((((n + m : ℕ) : ℝ) ^ σ : ℝ) : ℂ))‖ +
      ‖∑ k ∈ Finset.range m, h k / (((k : ℝ) ^ σ : ℝ) : ℂ)‖ :=
    norm_sub_le _ _
  have hhead : ‖∑ k ∈ Finset.range m, h k / (((k : ℝ) ^ σ : ℝ) : ℂ)‖ ≤ (m : ℝ) - 1 := by
    rcases m with _ | m'
    · omega
    · rw [Finset.sum_range_succ', Nat.cast_zero, Real.zero_rpow hσ_pos.ne',
        Complex.ofReal_zero, div_zero, add_zero]
      have hcast : ((m' + 1 : ℕ) : ℝ) - 1 = (m' : ℝ) := by push_cast; ring
      rw [hcast]
      calc ‖∑ k ∈ Finset.range m', h (k + 1) / ((((k + 1 : ℕ) : ℝ) ^ σ : ℝ) : ℂ)‖
          ≤ ∑ k ∈ Finset.range m', ‖h (k + 1) / ((((k + 1 : ℕ) : ℝ) ^ σ : ℝ) : ℂ)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.range m', (1 : ℝ) := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [norm_div, hh _ (Nat.succ_pos k), Complex.norm_real,
              Real.norm_of_nonneg (by positivity)]
            exact div_le_one_of_le₀
              (Real.one_le_rpow (by exact_mod_cast Nat.succ_pos k) hσ_pos.le) (by positivity)
        _ = (m' : ℝ) := by simp
  have htail := tsum_shift_tail_le hh hσ hm
  linarith

/-- Direct contradiction in the degenerate case `q = 1` from the weighted moment bound and the
equidistribution lower bound on `classSum h X 1 1`. -/
theorem contra_q_one_direct {h : ℕ → ℂ} (hh : ∀ n : ℕ, 1 ≤ n → ‖h n‖ = 1)
    {X K K₁ : ℝ} {H : ℕ}
    (hX : 3 ≤ X) (hH : 1 ≤ H) (hK₁ : 0 < K₁)
    (hS : K₁ * Real.log X ≤ ‖classSum h X 1 1‖)
    (hW : (1 / (H : ℝ)) * ∑ H' ∈ Finset.Icc (H + 1) (2 * H), Wsum h X H' ≤ K * Real.log X)
    (hX_H : 16 * (H : ℝ) ≤ K₁ * Real.log X)
    (hH_big : 2 * K + 1 < (H : ℝ) * K₁) : False := by
  have hX1 : 1 < X := by linarith
  have hlog_ge_one : 1 ≤ Real.log X := by
    have h3 : Real.exp 1 ≤ 3 := by
      have := Real.exp_one_lt_d9
      linarith
    have := Real.log_le_log (Real.exp_pos 1) (h3.trans hX)
    rwa [Real.log_exp] at this
  have hlog_pos : 0 < Real.log X := lt_of_lt_of_le zero_lt_one hlog_ge_one
  set σ : ℝ := 1 + 1 / Real.log X with hσ_def
  have hσ : 1 < σ := by
    rw [hσ_def]
    have : 0 < 1 / Real.log X := by positivity
    linarith
  have hσ_pos : 0 < σ := by linarith
  have hlogW : Summable (fun n : ℕ => 1 / (n : ℝ) ^ σ) :=
    Real.summable_one_div_nat_rpow.mpr hσ
  have hlogW_le : ∑' n : ℕ, 1 / (n : ℝ) ^ σ ≤ 2 * Real.log X := by
    have h1 := tsum_one_div_nat_rpow_le hσ
    have hsub : σ - 1 = 1 / Real.log X := by rw [hσ_def]; ring
    rw [hsub, one_div_one_div] at h1
    linarith
  have hcs_eq_tsum : classSum h X 1 1 = ∑' n : ℕ, h n / (((n : ℝ) ^ σ : ℝ) : ℂ) := by
    unfold classSum
    simp only [Nat.mod_one, ite_true, ← hσ_def]
  -- Step 1: for each `H' ∈ Icc (H + 1) (2 * H)`, relate `(1/2) * H * K₁ * log X` to `Wsum h X H'`.
  have hH'_bound : ∀ H' ∈ Finset.Icc (H + 1) (2 * H),
      (1 / 2) * (H : ℝ) * K₁ * Real.log X ≤ Wsum h X H' + (1 / 2) * Real.log X := by
    intro H' hH'
    have hH'1 : H + 1 ≤ H' := (Finset.mem_Icc.mp hH').1
    have hH'2 : H' ≤ 2 * H := (Finset.mem_Icc.mp hH').2
    let S : ℂ := ∑' n : ℕ, (∑ m ∈ Finset.Icc 1 H', h (n + m)) / (((n : ℝ) ^ σ : ℝ) : ℂ)
    have hS_upper : ‖S‖ ≤ Wsum h X H' + (1 / 2) * Real.log X := by
      have hS_sum : Summable (fun n : ℕ =>
          ‖(∑ m ∈ Finset.Icc 1 H', h (n + m)) / (((n : ℝ) ^ σ : ℝ) : ℂ)‖) := by
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
          (hlogW.mul_left (H' : ℝ))
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp [Real.zero_rpow hσ_pos.ne']
        · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_one_div]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          calc ‖∑ m ∈ Finset.Icc 1 H', h (n + m)‖
              ≤ ∑ m ∈ Finset.Icc 1 H', ‖h (n + m)‖ := norm_sum_le _ _
            _ = ∑ _m ∈ Finset.Icc 1 H', (1 : ℝ) :=
                Finset.sum_congr rfl fun m hm => hh _ (by have := (Finset.mem_Icc.mp hm).1; omega)
            _ = (H' : ℝ) := by
                rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
                exact_mod_cast (by omega : H' + 1 - 1 = H')
      have hW_sum : Summable (fun n : ℕ => ‖∑ m ∈ Finset.Icc 1 H', h (n + m)‖ ^ 2 / (n : ℝ) ^ σ) := by
        simpa only [← hσ_def] using Wsum_summable (fun n hn => (hh n hn).le) hX1 H'
      have hpt : ∀ n : ℕ,
          ‖(∑ m ∈ Finset.Icc 1 H', h (n + m)) / (((n : ℝ) ^ σ : ℝ) : ℂ)‖ ≤
          ‖∑ m ∈ Finset.Icc 1 H', h (n + m)‖ ^ 2 / (n : ℝ) ^ σ + (1 / 4) * (1 / (n : ℝ) ^ σ) := by
        intro n
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp [Real.zero_rpow hσ_pos.ne']
        · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          set a : ℝ := ‖∑ m ∈ Finset.Icc 1 H', h (n + m)‖
          have ha : a ≤ a ^ 2 + 1 / 4 := by nlinarith [sq_nonneg (a - 1 / 2)]
          have hw : 0 ≤ 1 / (n : ℝ) ^ σ := by positivity
          have := mul_le_mul_of_nonneg_right ha hw
          linarith [show a * (1 / (n : ℝ) ^ σ) = a / (n : ℝ) ^ σ by ring,
            show (a ^ 2 + 1 / 4) * (1 / (n : ℝ) ^ σ) =
              a ^ 2 / (n : ℝ) ^ σ + (1 / 4) * (1 / (n : ℝ) ^ σ) by ring]
      calc ‖S‖
          ≤ ∑' n : ℕ, ‖(∑ m ∈ Finset.Icc 1 H', h (n + m)) / (((n : ℝ) ^ σ : ℝ) : ℂ)‖ :=
            norm_tsum_le_tsum_norm hS_sum
        _ ≤ ∑' n : ℕ, (‖∑ m ∈ Finset.Icc 1 H', h (n + m)‖ ^ 2 / (n : ℝ) ^ σ +
              (1 / 4) * (1 / (n : ℝ) ^ σ)) :=
            tsum_le_tsum hpt hS_sum (hW_sum.add (hlogW.mul_left (1 / 4)))
        _ = Wsum h X H' + (1 / 4) * ∑' n : ℕ, 1 / (n : ℝ) ^ σ := by
            rw [tsum_add hW_sum (hlogW.mul_left (1 / 4)), tsum_mul_left]
            unfold Wsum
            simp only [← hσ_def]
        _ ≤ Wsum h X H' + (1 / 4) * (2 * Real.log X) := by linarith
        _ = Wsum h X H' + (1 / 2) * Real.log X := by ring
    have hS_lower : (1 / 2) * (H : ℝ) * K₁ * Real.log X ≤ ‖S‖ := by
      have hS_eq : S = ∑ m ∈ Finset.Icc 1 H',
          ∑' n : ℕ, h (n + m) / (((n : ℝ) ^ σ : ℝ) : ℂ) := by
        have hswap : ∀ n : ℕ,
            (∑ m ∈ Finset.Icc 1 H', h (n + m)) / (((n : ℝ) ^ σ : ℝ) : ℂ) =
            ∑ m ∈ Finset.Icc 1 H', h (n + m) / (((n : ℝ) ^ σ : ℝ) : ℂ) := by
          intro n; rw [Finset.sum_div]
        have hmsum : ∀ m ∈ Finset.Icc 1 H',
            HasSum (fun n : ℕ => h (n + m) / (((n : ℝ) ^ σ : ℝ) : ℂ))
              (∑' n : ℕ, h (n + m) / (((n : ℝ) ^ σ : ℝ) : ℂ)) := by
          intro m hm
          refine Summable.hasSum ?_
          refine Summable.of_norm_bounded _ hlogW fun n => ?_
          rcases Nat.eq_zero_or_pos n with rfl | hn
          · simp [Real.zero_rpow hσ_pos.ne']
          · rw [norm_div, hh _ (by have := (Finset.mem_Icc.mp hm).1; omega),
              Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have htot := hasSum_sum hmsum
        change ∑' n : ℕ, (∑ m ∈ Finset.Icc 1 H', h (n + m)) / (((n : ℝ) ^ σ : ℝ) : ℂ) = _
        simp_rw [hswap]
        exact htot.tsum_eq
      have hdiff : ‖S - (H' : ℂ) * classSum h X 1 1‖ ≤ 8 * (H : ℝ) ^ 2 := by
        rw [hS_eq]
        have hH'_sum : (H' : ℂ) * classSum h X 1 1 =
            ∑ _m ∈ Finset.Icc 1 H', classSum h X 1 1 := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          congr 1
        rw [hH'_sum, ← Finset.sum_sub_distrib]
        calc ‖∑ m ∈ Finset.Icc 1 H',
              ((∑' n : ℕ, h (n + m) / (((n : ℝ) ^ σ : ℝ) : ℂ)) - classSum h X 1 1)‖
            ≤ ∑ m ∈ Finset.Icc 1 H',
              ‖(∑' n : ℕ, h (n + m) / (((n : ℝ) ^ σ : ℝ) : ℂ)) - classSum h X 1 1‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _m ∈ Finset.Icc 1 H', (4 * (H : ℝ)) := by
              refine Finset.sum_le_sum fun m hm => ?_
              have hm1 := (Finset.mem_Icc.mp hm).1
              have hm2 := (Finset.mem_Icc.mp hm).2
              have hm_le : (m : ℝ) ≤ 2 * (H : ℝ) := by exact_mod_cast (by omega : m ≤ 2 * H)
              rw [hcs_eq_tsum]
              exact (tsum_shift_diff_le hh hσ hm1).trans (by linarith)
          _ = (H' : ℝ) * (4 * (H : ℝ)) := by
              rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
              have hcard' : ((H' + 1 - 1 : ℕ) : ℝ) = (H' : ℝ) := by
                exact_mod_cast (by omega : H' + 1 - 1 = H')
              rw [hcard']
          _ ≤ (2 * (H : ℝ)) * (4 * (H : ℝ)) := by
              have hle : (H' : ℝ) ≤ 2 * (H : ℝ) := by exact_mod_cast hH'2
              nlinarith
          _ = 8 * (H : ℝ) ^ 2 := by ring
      have hmain : (H : ℝ) * K₁ * Real.log X ≤ ‖(H' : ℂ) * classSum h X 1 1‖ := by
        rw [norm_mul, Complex.norm_natCast]
        have hHH' : (H : ℝ) ≤ (H' : ℝ) := by exact_mod_cast (by omega : H ≤ H')
        calc (H : ℝ) * K₁ * Real.log X = (H : ℝ) * (K₁ * Real.log X) := by ring
          _ ≤ (H' : ℝ) * ‖classSum h X 1 1‖ :=
              mul_le_mul hHH' hS (by positivity) (Nat.cast_nonneg _)
      have hrev : ‖(H' : ℂ) * classSum h X 1 1‖ - ‖S - (H' : ℂ) * classSum h X 1 1‖ ≤ ‖S‖ := by
        have := norm_sub_norm_le ((H' : ℂ) * classSum h X 1 1) S
        rw [norm_sub_rev] at this
        linarith
      have h8 : 8 * (H : ℝ) ^ 2 ≤ (1 / 2) * (H : ℝ) * K₁ * Real.log X := by
        nlinarith [Nat.cast_nonneg (α := ℝ) H]
      linarith
    linarith
  -- Step 2: average over `H' ∈ Icc (H + 1) (2 * H)` and contradict `hH_big`.
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  have hcard : ((Finset.Icc (H + 1) (2 * H)).card : ℝ) = (H : ℝ) := by
    rw [Nat.card_Icc]; exact_mod_cast (by omega : 2 * H + 1 - (H + 1) = H)
  have havg : (1 / 2) * (H : ℝ) * K₁ * Real.log X ≤ (K + 1 / 2) * Real.log X := by
    calc (1 / 2) * (H : ℝ) * K₁ * Real.log X
        = (1 / (H : ℝ)) * ∑ _H' ∈ Finset.Icc (H + 1) (2 * H),
            ((1 / 2) * (H : ℝ) * K₁ * Real.log X) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard, ← mul_assoc,
            one_div_mul_cancel hHpos.ne', one_mul]
      _ ≤ (1 / (H : ℝ)) * ∑ H' ∈ Finset.Icc (H + 1) (2 * H),
            (Wsum h X H' + (1 / 2) * Real.log X) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hH'_bound) (by positivity)
      _ = (1 / (H : ℝ)) * ∑ H' ∈ Finset.Icc (H + 1) (2 * H), Wsum h X H' +
            (1 / 2) * Real.log X := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard, mul_add,
            ← mul_assoc, one_div_mul_cancel hHpos.ne', one_mul]
      _ ≤ K * Real.log X + (1 / 2) * Real.log X := by linarith
      _ = (K + 1 / 2) * Real.log X := by ring
  nlinarith

end ErdosDiscrepancy.Impl.BorweinChoiCoons
