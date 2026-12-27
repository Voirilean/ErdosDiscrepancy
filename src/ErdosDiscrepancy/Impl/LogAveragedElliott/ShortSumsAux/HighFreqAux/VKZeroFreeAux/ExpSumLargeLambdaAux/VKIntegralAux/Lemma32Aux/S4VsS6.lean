import Mathlib
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.VKIntegralAux.Lemma32Aux.Defs

set_option maxHeartbeats 1600000

noncomputable section

open scoped BigOperators
open Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-! ### Character orthogonality helpers (discrete Fourier on `(Fin k → ZMod M)`) -/
private def vkChar (M : ℕ) (a : ZMod M) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℝ) / (M : ℝ)))

private lemma vkChar_zero (M : ℕ) : vkChar M 0 = 1 := by
  simp [vkChar]

private lemma vkChar_norm (M : ℕ) (a : ZMod M) : ‖vkChar M a‖ = 1 := by
  unfold vkChar
  have h : (2 * Real.pi * Complex.I * ((a.val : ℝ) / (M : ℝ))) =
      (((2 * Real.pi * ((a.val : ℝ) / (M : ℝ))) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma vkChar_add (M : ℕ) [NeZero M] (a b : ZMod M) :
    vkChar M (a + b) = vkChar M a * vkChar M b := by
  unfold vkChar
  rw [← Complex.exp_add]
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hmod : (a + b).val = (a.val + b.val) % M := ZMod.val_add a b
  have hdiv : (a.val + b.val) = M * ((a.val + b.val) / M) + (a.val + b.val) % M :=
    (Nat.div_add_mod _ _).symm
  set q : ℕ := (a.val + b.val) / M
  have hreal : ((a + b).val : ℝ) / (M : ℝ) =
      ((a.val : ℝ) / (M : ℝ) + (b.val : ℝ) / (M : ℝ)) - (q : ℝ) := by
    rw [hmod, ← add_div, eq_sub_iff_add_eq]
    have hdivR : (a.val : ℝ) + (b.val : ℝ) =
        (M : ℝ) * (q : ℝ) + (((a.val + b.val) % M : ℕ) : ℝ) := by
      exact_mod_cast hdiv
    rw [div_add' _ _ _ hM, div_eq_div_iff hM hM]
    rw [hdivR]; ring
  have hrealC : (((a + b).val : ℝ) : ℂ) / ((M : ℝ) : ℂ) =
      (((a.val : ℝ) : ℂ) / ((M : ℝ) : ℂ) + ((b.val : ℝ) : ℂ) / ((M : ℝ) : ℂ)) - (q : ℂ) := by
    exact_mod_cast hreal
  have hexp :
      2 * Real.pi * Complex.I * ((((a + b).val : ℝ) : ℂ) / ((M : ℝ) : ℂ)) =
        (2 * Real.pi * Complex.I * ((((a.val : ℝ) : ℂ) / ((M : ℝ) : ℂ))) +
         2 * Real.pi * Complex.I * ((((b.val : ℝ) : ℂ) / ((M : ℝ) : ℂ)))) +
        ((-(q : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hrealC]
    push_cast
    ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma vkChar_neg (M : ℕ) [NeZero M] (a : ZMod M) :
    vkChar M (-a) = starRingEnd ℂ (vkChar M a) := by
  have hmul : vkChar M (-a) * vkChar M a = 1 := by
    rw [← vkChar_add, neg_add_cancel, vkChar_zero]
  have hstar : starRingEnd ℂ (vkChar M a) * vkChar M a = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, vkChar_norm]
    norm_num
  have hne : vkChar M a ≠ 0 := by
    intro h0
    have := vkChar_norm M a
    rw [h0, norm_zero] at this
    norm_num at this
  exact mul_right_cancel₀ hne (hmul.trans hstar.symm)

private lemma vkChar_nat_mul (M : ℕ) [NeZero M] (n : ℕ) (c : ZMod M) :
    vkChar M ((n : ZMod M) * c) = (vkChar M c) ^ n := by
  induction n with
  | zero => simp [vkChar_zero]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, vkChar_add, ih, pow_succ]

private lemma sum_vkChar_mul (M : ℕ) [NeZero M] (c : ZMod M) :
    ∑ a : ZMod M, vkChar M (a * c) = if c = 0 then (M : ℂ) else 0 := by
  by_cases hc : c = 0
  · subst hc
    simp [vkChar_zero]
  · simp only [hc, ↓reduceIte]
    have hMpos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
    have hbij : ∑ a : ZMod M, vkChar M (a * c) =
        ∑ n ∈ Finset.range M, (vkChar M c) ^ n := by
      cases M with
      | zero => exact absurd rfl (NeZero.ne 0)
      | succ m =>
        rw [← Fin.sum_univ_eq_sum_range (fun n => (vkChar (m + 1) c) ^ n)]
        refine Finset.sum_congr rfl fun (i : ZMod (m + 1)) _ => ?_
        have hi : i = ((i.val : ℕ) : ZMod (m + 1)) := (ZMod.natCast_zmod_val i).symm
        conv_lhs => rw [hi]
        exact vkChar_nat_mul (m + 1) i.val c
    rw [hbij]
    have hζ_ne : vkChar M c ≠ 1 := by
      intro h1
      unfold vkChar at h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨n, hn⟩
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdiv : (((c.val : ℝ) : ℂ) / ((M : ℝ) : ℂ)) = (n : ℂ) := by
        apply mul_left_cancel₀ h2pi
        calc
          2 * Real.pi * Complex.I * (((c.val : ℝ) : ℂ) / ((M : ℝ) : ℂ))
              = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
          _ = 2 * Real.pi * Complex.I * (n : ℂ) := by ring
      have hdivR : (c.val : ℝ) / (M : ℝ) = (n : ℝ) := by exact_mod_cast hdiv
      have hcval_pos : 0 < c.val := by
        by_contra h0
        have : c.val = 0 := by omega
        exact hc ((ZMod.val_eq_zero c).mp this)
      have hcval_lt : c.val < M := ZMod.val_lt c
      have hgt0 : (0 : ℝ) < (n : ℝ) := by
        rw [← hdivR]; positivity
      have hlt1 : (n : ℝ) < 1 := by
        rw [← hdivR]
        rw [div_lt_one (by exact_mod_cast hMpos)]
        exact_mod_cast hcval_lt
      have hn_pos : (0 : ℤ) < n := by exact_mod_cast hgt0
      have hn_lt : n < (1 : ℤ) := by exact_mod_cast hlt1
      omega
    rw [geom_sum_eq hζ_ne]
    have hpow : (vkChar M c) ^ M = 1 := by
      rw [← vkChar_nat_mul]
      simp [vkChar_zero]
    rw [hpow, sub_self, zero_div]

private def vkVecChar (M : ℕ) {k : ℕ} (α : Fin k → ZMod M) (v : Fin k → ℤ) : ℂ :=
  ∏ j : Fin k, vkChar M (α j * (v j : ZMod M))

private lemma vkVecChar_zero (M : ℕ) {k : ℕ} (α : Fin k → ZMod M) :
    vkVecChar M α 0 = 1 := by
  simp [vkVecChar, vkChar_zero]

private lemma vkVecChar_norm (M : ℕ) {k : ℕ} (α : Fin k → ZMod M) (v : Fin k → ℤ) :
    ‖vkVecChar M α v‖ = 1 := by
  unfold vkVecChar
  rw [norm_prod]
  exact Finset.prod_eq_one fun j _ => vkChar_norm M _

private lemma vkVecChar_add (M : ℕ) [NeZero M] {k : ℕ} (α : Fin k → ZMod M) (u v : Fin k → ℤ) :
    vkVecChar M α (u + v) = vkVecChar M α u * vkVecChar M α v := by
  simp only [vkVecChar, Pi.add_apply, Int.cast_add, mul_add, vkChar_add, Finset.prod_mul_distrib]

private lemma vkVecChar_neg_arg (M : ℕ) [NeZero M] {k : ℕ} (α : Fin k → ZMod M) (v : Fin k → ℤ) :
    vkVecChar M α (-v) = starRingEnd ℂ (vkVecChar M α v) := by
  simp only [vkVecChar, Pi.neg_apply, Int.cast_neg, mul_neg, vkChar_neg, map_prod]

private lemma vkVecChar_neg_freq (M : ℕ) [NeZero M] {k : ℕ} (α : Fin k → ZMod M) (v : Fin k → ℤ) :
    vkVecChar M (-α) v = starRingEnd ℂ (vkVecChar M α v) := by
  simp only [vkVecChar, Pi.neg_apply, neg_mul, vkChar_neg, map_prod]

private lemma vkVecChar_sub (M : ℕ) [NeZero M] {k : ℕ} (α : Fin k → ZMod M) (u v : Fin k → ℤ) :
    vkVecChar M α (u - v) = vkVecChar M α u * starRingEnd ℂ (vkVecChar M α v) := by
  rw [sub_eq_add_neg, vkVecChar_add, vkVecChar_neg_arg]

private lemma zmod_intCast_eq_zero_iff_of_natAbs_lt {M : ℕ} (x : ℤ) (hx : x.natAbs < M) :
    (x : ZMod M) = 0 ↔ x = 0 := by
  constructor
  · intro h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    have hdvd : M ∣ x.natAbs := Int.natCast_dvd.mp h
    have h0 : x.natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hx
    exact Int.natAbs_eq_zero.mp h0
  · intro h; simp [h]

private lemma sum_vkVecChar_eq (M : ℕ) [NeZero M] {k : ℕ} (v : Fin k → ℤ)
    (hv : ∀ j : Fin k, (v j).natAbs < M) :
    ∑ α : Fin k → ZMod M, vkVecChar M α v =
      if (∀ j : Fin k, v j = 0) then ((M : ℂ) ^ k) else 0 := by
  have hprod : ∑ α : Fin k → ZMod M, vkVecChar M α v =
      ∏ j : Fin k, ∑ a : ZMod M, vkChar M (a * (v j : ZMod M)) := by
    simpa [vkVecChar] using
      (Fintype.prod_sum (fun (j : Fin k) (a : ZMod M) => vkChar M (a * (v j : ZMod M)))).symm
  rw [hprod]
  by_cases hall : ∀ j : Fin k, v j = 0
  · simp only [hall, ↓reduceIte]
    have hterm : ∀ j : Fin k, ∑ a : ZMod M, vkChar M (a * (0 : ZMod M)) = (M : ℂ) := by
      intro j; rw [sum_vkChar_mul]; simp
    simp [hterm, vkChar_zero]
  · simp only [hall, ↓reduceIte]
    push_neg at hall
    rcases hall with ⟨j₀, hj₀⟩
    refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
    rw [sum_vkChar_mul]
    have hne : (v j₀ : ZMod M) ≠ 0 := by
      intro h0
      exact hj₀ ((zmod_intCast_eq_zero_iff_of_natAbs_lt (v j₀) (hv j₀)).mp h0)
    simp [hne]

/-! ### Finite Hölder inequality -/
private lemma holder_pow_k {ι : Type*} (s : Finset ι) (k : ℕ) (hk : 2 ≤ k)
    (a b : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) :
    (∑ i ∈ s, a i ^ (k - 1) * b i) ^ k ≤
      (∑ i ∈ s, a i ^ k * b i) ^ (k - 1) * (∑ i ∈ s, b i) := by
  set A := ∑ i ∈ s, a i ^ k * b i
  set B := ∑ i ∈ s, b i
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun i hi => mul_nonneg (pow_nonneg (ha i hi) _) (hb i hi)
  have hB0 : 0 ≤ B := Finset.sum_nonneg hb
  by_cases hB : B = 0
  · have hb0 : ∀ i ∈ s, b i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hb).mp hB
    have hL : ∑ i ∈ s, a i ^ (k - 1) * b i = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hb0 i hi, mul_zero]
    rw [hL, zero_pow (by omega), hB, mul_zero]
  by_cases hA : A = 0
  · have hab0 : ∀ i ∈ s, a i ^ k * b i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i hi =>
        mul_nonneg (pow_nonneg (ha i hi) _) (hb i hi)).mp hA
    have hL : ∑ i ∈ s, a i ^ (k - 1) * b i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rcases mul_eq_zero.mp (hab0 i hi) with h1 | h2
      · have : a i = 0 := pow_eq_zero h1
        rw [this, zero_pow (by omega), zero_mul]
      · rw [h2, mul_zero]
    rw [hL, zero_pow (by omega), hA, zero_pow (by omega), zero_mul]
  have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA)
  have hBpos : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hB)
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  set w1 : ℝ := ((k - 1 : ℕ) : ℝ) / (k : ℝ)
  set w2 : ℝ := 1 / (k : ℝ)
  have hw1 : 0 ≤ w1 := by positivity
  have hw2 : 0 ≤ w2 := by positivity
  have hwsum : w1 + w2 = 1 := by
    simp only [w1, w2]
    rw [← add_div]
    have hkn : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega)
    rw [hkn, div_self hkpos.ne']
  have hpt : ∀ i ∈ s,
      (a i ^ (k - 1) * b i) / (A ^ w1 * B ^ w2) ≤
        w1 * (a i ^ k * b i / A) + w2 * (b i / B) := by
    intro i hi
    have hu : 0 ≤ a i ^ k * b i / A :=
      div_nonneg (mul_nonneg (pow_nonneg (ha i hi) _) (hb i hi)) hA0
    have hv : 0 ≤ b i / B := div_nonneg (hb i hi) hB0
    have ham := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 hu hv hwsum
    refine le_trans (le_of_eq ?_) ham
    rw [Real.div_rpow (mul_nonneg (pow_nonneg (ha i hi) _) (hb i hi)) hA0,
      Real.div_rpow (hb i hi) hB0,
      Real.mul_rpow (pow_nonneg (ha i hi) _) (hb i hi)]
    have ha_pow : (a i ^ k) ^ w1 = a i ^ (k - 1) := by
      rw [← Real.rpow_natCast (a i) k, ← Real.rpow_mul (ha i hi)]
      have hmul : (k : ℝ) * w1 = ((k - 1 : ℕ) : ℝ) := by
        simp only [w1]; field_simp [hkpos.ne']
      rw [hmul, Real.rpow_natCast]
    have hb_pow : b i ^ w1 * b i ^ w2 = b i := by
      by_cases hbi : b i = 0
      · rw [hbi, Real.zero_rpow (by
          simp only [w1]
          have : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
            have : 1 ≤ k - 1 := by omega
            exact_mod_cast this
          exact (div_pos this hkpos).ne'), zero_mul]
      · rw [← Real.rpow_add (lt_of_le_of_ne (hb i hi) (Ne.symm hbi)), hwsum, Real.rpow_one]
    rw [ha_pow]
    calc
      a i ^ (k - 1) * b i / (A ^ w1 * B ^ w2)
          = a i ^ (k - 1) * (b i ^ w1 * b i ^ w2) / (A ^ w1 * B ^ w2) := by rw [hb_pow]
      _ = (a i ^ (k - 1) * b i ^ w1 / A ^ w1) * (b i ^ w2 / B ^ w2) := by ring
  have hsum : (∑ i ∈ s, a i ^ (k - 1) * b i) / (A ^ w1 * B ^ w2) ≤ 1 := by
    rw [Finset.sum_div]
    calc
      ∑ i ∈ s, (a i ^ (k - 1) * b i) / (A ^ w1 * B ^ w2)
          ≤ ∑ i ∈ s, (w1 * (a i ^ k * b i / A) + w2 * (b i / B)) := Finset.sum_le_sum hpt
      _ = w1 * (∑ i ∈ s, a i ^ k * b i / A) + w2 * (∑ i ∈ s, b i / B) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = w1 * (A / A) + w2 * (B / B) := by rw [← Finset.sum_div, ← Finset.sum_div]
      _ = w1 + w2 := by rw [div_self hApos.ne', div_self hBpos.ne', mul_one, mul_one]
      _ = 1 := hwsum
  have hden : 0 < A ^ w1 * B ^ w2 := mul_pos (Real.rpow_pos_of_pos hApos _) (Real.rpow_pos_of_pos hBpos _)
  have h1 : ∑ i ∈ s, a i ^ (k - 1) * b i ≤ A ^ w1 * B ^ w2 := (div_le_one hden).mp hsum
  have hL0 : 0 ≤ ∑ i ∈ s, a i ^ (k - 1) * b i :=
    Finset.sum_nonneg fun i hi => mul_nonneg (pow_nonneg (ha i hi) _) (hb i hi)
  calc
    (∑ i ∈ s, a i ^ (k - 1) * b i) ^ k
        ≤ (A ^ w1 * B ^ w2) ^ k := pow_le_pow_left₀ hL0 h1 k
    _ = (A ^ w1) ^ k * (B ^ w2) ^ k := mul_pow _ _ _
    _ = A ^ (k - 1) * B := by
        rw [← Real.rpow_natCast (A ^ w1) k, ← Real.rpow_mul hA0,
          ← Real.rpow_natCast (B ^ w2) k, ← Real.rpow_mul hB0]
        have h1' : w1 * (k : ℝ) = ((k - 1 : ℕ) : ℝ) := by
          simp only [w1]; field_simp [hkpos.ne']
        have h2' : w2 * (k : ℝ) = 1 := by
          simp only [w2]; field_simp [hkpos.ne']
        rw [h1', h2', Real.rpow_natCast, Real.rpow_one]


private lemma natAbs_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)

/-! ### Auxiliary vectors for the `S_4 ≤ 2 S_6` step -/

private lemma vkVecChar_sum_finset {ι : Type*} (M : ℕ) [NeZero M] {k : ℕ}
    (α : Fin k → ZMod M) (S : Finset ι) (f : ι → Fin k → ℤ) :
    vkVecChar M α (∑ i ∈ S, f i) = ∏ i ∈ S, vkVecChar M α (f i) := by
  classical
  refine Finset.induction_on S ?_ ?_
  · simp [vkVecChar_zero]
  · intro a t ha ih
    rw [Finset.sum_insert ha, Finset.prod_insert ha, vkVecChar_add, ih]

private lemma vkVecChar_sum {ι : Type*} [Fintype ι] (M : ℕ) [NeZero M] {k : ℕ}
    (α : Fin k → ZMod M) (f : ι → Fin k → ℤ) :
    vkVecChar M α (∑ i, f i) = ∏ i, vkVecChar M α (f i) :=
  vkVecChar_sum_finset M α Finset.univ f

/-- The `z`-vector `(∑_i Ψ_j(z_i))_{j<k}`. -/
private def vkS46V (k : ℕ) (Ψ : Fin k → Polynomial ℤ) (P : ℝ)
    (z : Fin k → Fin ⌊P⌋₊) : Fin k → ℤ :=
  fun j => ∑ i : Fin k, (Ψ j).eval (((z i).val + 1 : ℕ) : ℤ)

/-- The `u`-vector `(q^{j+1} (p u - c)^{j+1})_{j<k}`. -/
private def vkS46U (k q p c N : ℕ) (u : Fin N) : Fin k → ℤ :=
  fun j => (q : ℤ) ^ (j.val + 1) *
    (((p : ℤ) * ((u.val + 1 : ℕ) : ℤ) - (c : ℤ)) ^ (j.val + 1))

/-- The singular-locus complement `p ∤ J_{k-d}(z; Ψ)` as a finite set. -/
private def vkS46Z (k d : ℕ) (P : ℝ) (Ψ : Fin k → Polynomial ℤ) (p : ℕ) :
    Finset (Fin k → Fin ⌊P⌋₊) :=
  Finset.univ.filter (fun z =>
    ¬ (p : ℤ) ∣ VKJacFirst k d Ψ (fun i => (((z i).val + 1 : ℕ) : ℤ)))

private abbrev vkS46TZ (k d : ℕ) (P : ℝ) (Ψ : Fin k → Polynomial ℤ) (p : ℕ) :=
  {z : Fin k → Fin ⌊P⌋₊ // z ∈ vkS46Z k d P Ψ p}

/-- The full equation vector of `VKS4Cond`. -/
private def vkS46W (k s q p c : ℕ) (Ψ : Fin k → Polynomial ℤ) (P : ℝ) (N : ℕ)
    (z w : Fin k → Fin ⌊P⌋₊) (u v : Fin s → Fin N) : Fin k → ℤ :=
  vkS46V k Ψ P z - vkS46V k Ψ P w +
    (∑ i : Fin s, vkS46U k q p c N (u i)) - (∑ i : Fin s, vkS46U k q p c N (v i))

private lemma sum_prod_fun {α β : Type*} [Fintype α] [Fintype β] {γ : Type*}
    [AddCommMonoid γ] (f : α → β → γ) :
    ∑ p : α × β, f p.1 p.2 = ∑ a, ∑ b, f a b := by
  rw [Fintype.sum_prod_type]

/-! ### Exponential sums and the Fourier representation of the counts -/

private def vkS46F (M k d : ℕ) (P : ℝ) (Ψ : Fin k → Polynomial ℤ) (p : ℕ)
    (α : Fin k → ZMod M) : ℂ :=
  ∑ z : vkS46TZ k d P Ψ p, vkVecChar M α (vkS46V k Ψ P z.1)

private def vkS46g (M k q p c N : ℕ) (α : Fin k → ZMod M) : ℂ :=
  ∑ u : Fin N, vkVecChar M α (vkS46U k q p c N u)

private abbrev vkS46Quad (k s d : ℕ) (P : ℝ) (Ψ : Fin k → Polynomial ℤ) (p N : ℕ) :=
  ((vkS46TZ k d P Ψ p × vkS46TZ k d P Ψ p) × (Fin s → Fin N)) × (Fin s → Fin N)

private def vkS46Wq (k s d q p c N : ℕ) (P : ℝ) (Ψ : Fin k → Polynomial ℤ)
    (t : vkS46Quad k s d P Ψ p N) : Fin k → ℤ :=
  vkS46W k s q p c Ψ P N t.1.1.1.1 t.1.1.2.1 t.1.2 t.2

private lemma vkS46_F_mul_star (M k d : ℕ) [NeZero M] (P : ℝ)
    (Ψ : Fin k → Polynomial ℤ) (p : ℕ) (α : Fin k → ZMod M) :
    vkS46F M k d P Ψ p α * starRingEnd ℂ (vkS46F M k d P Ψ p α) =
      ∑ zw : vkS46TZ k d P Ψ p × vkS46TZ k d P Ψ p,
        vkVecChar M α (vkS46V k Ψ P zw.1.1 - vkS46V k Ψ P zw.2.1) := by
  have hstar : starRingEnd ℂ (vkS46F M k d P Ψ p α) =
      ∑ z : vkS46TZ k d P Ψ p, vkVecChar M α (-(vkS46V k Ψ P z.1)) := by
    simp only [vkS46F]
    rw [map_sum]
    exact Finset.sum_congr rfl fun z _ => (vkVecChar_neg_arg M α _).symm
  rw [hstar, vkS46F]
  rw [Fintype.sum_mul_sum]
  rw [← Fintype.sum_prod_type (f := fun zw : vkS46TZ k d P Ψ p × vkS46TZ k d P Ψ p =>
    vkVecChar M α (vkS46V k Ψ P zw.1.1) * vkVecChar M α (-(vkS46V k Ψ P zw.2.1)))]
  refine Finset.sum_congr rfl fun zw _ => ?_
  rw [← vkVecChar_add]
  congr 1

private lemma vkS46_g_pow (M k q p c N s : ℕ) [NeZero M] (α : Fin k → ZMod M) :
    (vkS46g M k q p c N α) ^ s =
      ∑ u : Fin s → Fin N, vkVecChar M α (∑ i : Fin s, vkS46U k q p c N (u i)) := by
  simp only [vkS46g]
  rw [Fintype.sum_pow]
  exact Finset.sum_congr rfl fun u _ =>
    (vkVecChar_sum_finset M α Finset.univ
      (fun i => vkS46U k q p c N (u i))).symm

private lemma vkS46_gstar_pow (M k q p c N s : ℕ) [NeZero M] (α : Fin k → ZMod M) :
    (starRingEnd ℂ (vkS46g M k q p c N α)) ^ s =
      ∑ v : Fin s → Fin N,
        vkVecChar M α (-(∑ i : Fin s, vkS46U k q p c N (v i))) := by
  simp only [vkS46g]
  rw [map_sum]
  rw [Fintype.sum_pow]
  refine Finset.sum_congr rfl fun v _ => ?_
  have h1 : ∀ i ∈ (Finset.univ : Finset (Fin s)),
      starRingEnd ℂ (vkVecChar M α (vkS46U k q p c N (v i))) =
        vkVecChar M α (-(vkS46U k q p c N (v i))) :=
    fun i _ => (vkVecChar_neg_arg M α _).symm
  rw [Finset.prod_congr rfl h1]
  rw [← vkVecChar_sum_finset M α Finset.univ (fun i => -(vkS46U k q p c N (v i)))]
  congr 1
  simp [Finset.sum_neg_distrib]

private lemma vkS46_product_expand (M k s d q p c N : ℕ) [NeZero M] (P : ℝ)
    (Ψ : Fin k → Polynomial ℤ) (α : Fin k → ZMod M) :
    vkS46F M k d P Ψ p α * starRingEnd ℂ (vkS46F M k d P Ψ p α) *
        (vkS46g M k q p c N α) ^ s * (starRingEnd ℂ (vkS46g M k q p c N α)) ^ s
      = ∑ t : vkS46Quad k s d P Ψ p N,
          vkVecChar M α (vkS46Wq k s d q p c N P Ψ t) := by
  rw [vkS46_F_mul_star, vkS46_g_pow, vkS46_gstar_pow]
  rw [Fintype.sum_mul_sum]
  rw [← Fintype.sum_prod_type
    (f := fun x : (vkS46TZ k d P Ψ p × vkS46TZ k d P Ψ p) × (Fin s → Fin N) =>
      (vkVecChar M α (vkS46V k Ψ P x.1.1.1 - vkS46V k Ψ P x.1.2.1) *
        vkVecChar M α (∑ i : Fin s, vkS46U k q p c N (x.2 i))))]
  rw [Fintype.sum_mul_sum]
  rw [← Fintype.sum_prod_type
    (f := fun t : ((vkS46TZ k d P Ψ p × vkS46TZ k d P Ψ p) × (Fin s → Fin N)) ×
        (Fin s → Fin N) =>
      (vkVecChar M α (vkS46V k Ψ P t.1.1.1.1 - vkS46V k Ψ P t.1.1.2.1) *
        vkVecChar M α (∑ i : Fin s, vkS46U k q p c N (t.1.2 i))) *
        vkVecChar M α (-(∑ i : Fin s, vkS46U k q p c N (t.2 i))))]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← vkVecChar_add, ← vkVecChar_add]
  congr 1

private lemma vkS46_master (M k s d q p c N : ℕ) [NeZero M] (P : ℝ)
    (Ψ : Fin k → Polynomial ℤ)
    (hw : ∀ t : vkS46Quad k s d P Ψ p N, ∀ j : Fin k,
      (vkS46Wq k s d q p c N P Ψ t j).natAbs < M) :
    ∑ α : Fin k → ZMod M,
        vkS46F M k d P Ψ p α * starRingEnd ℂ (vkS46F M k d P Ψ p α) *
          (vkS46g M k q p c N α) ^ s * (starRingEnd ℂ (vkS46g M k q p c N α)) ^ s
      = (M : ℂ) ^ k *
        ((Fintype.card {t : vkS46Quad k s d P Ψ p N //
            ∀ j : Fin k, vkS46Wq k s d q p c N P Ψ t j = 0} : ℕ) : ℂ) := by
  calc
    ∑ α : Fin k → ZMod M,
        vkS46F M k d P Ψ p α * starRingEnd ℂ (vkS46F M k d P Ψ p α) *
          (vkS46g M k q p c N α) ^ s * (starRingEnd ℂ (vkS46g M k q p c N α)) ^ s
        = ∑ α : Fin k → ZMod M, ∑ t : vkS46Quad k s d P Ψ p N,
            vkVecChar M α (vkS46Wq k s d q p c N P Ψ t) := by
          refine Finset.sum_congr rfl fun α _ => ?_
          exact vkS46_product_expand M k s d q p c N P Ψ α
    _ = ∑ t : vkS46Quad k s d P Ψ p N, ∑ α : Fin k → ZMod M,
            vkVecChar M α (vkS46Wq k s d q p c N P Ψ t) := Finset.sum_comm
    _ = ∑ t : vkS46Quad k s d P Ψ p N,
          (if ∀ j : Fin k, vkS46Wq k s d q p c N P Ψ t j = 0 then (M : ℂ) ^ k else 0) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          exact sum_vkVecChar_eq M (vkS46Wq k s d q p c N P Ψ t) (hw t)
    _ = (M : ℂ) ^ k *
        ((Fintype.card {t : vkS46Quad k s d P Ψ p N //
            ∀ j : Fin k, vkS46Wq k s d q p c N P Ψ t j = 0} : ℕ) : ℂ) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          rw [mul_comm ((M : ℂ) ^ k)]
          congr 1
          exact congrArg Nat.cast (Fintype.card_subtype
            (fun t : vkS46Quad k s d P Ψ p N =>
              ∀ j : Fin k, vkS46Wq k s d q p c N P Ψ t j = 0)).symm

private lemma vkS46_F_sum (M k d : ℕ) [NeZero M] (P : ℝ)
    (Ψ : Fin k → Polynomial ℤ) (p : ℕ)
    (hw : ∀ zw : vkS46TZ k d P Ψ p × vkS46TZ k d P Ψ p, ∀ j : Fin k,
      ((vkS46V k Ψ P zw.1.1 - vkS46V k Ψ P zw.2.1) j).natAbs < M) :
    ∑ α : Fin k → ZMod M,
        vkS46F M k d P Ψ p α * starRingEnd ℂ (vkS46F M k d P Ψ p α)
      = (M : ℂ) ^ k *
        ((Fintype.card {zw : vkS46TZ k d P Ψ p × vkS46TZ k d P Ψ p //
            ∀ j : Fin k, (vkS46V k Ψ P zw.1.1 - vkS46V k Ψ P zw.2.1) j = 0} : ℕ) : ℂ) := by
  calc
    ∑ α : Fin k → ZMod M,
        vkS46F M k d P Ψ p α * starRingEnd ℂ (vkS46F M k d P Ψ p α)
        = ∑ α : Fin k → ZMod M,
            ∑ zw : vkS46TZ k d P Ψ p × vkS46TZ k d P Ψ p,
              vkVecChar M α (vkS46V k Ψ P zw.1.1 - vkS46V k Ψ P zw.2.1) := by
          refine Finset.sum_congr rfl fun α _ => ?_
          exact vkS46_F_mul_star M k d P Ψ p α
    _ = ∑ zw : vkS46TZ k d P Ψ p × vkS46TZ k d P Ψ p,
          ∑ α : Fin k → ZMod M,
            vkVecChar M α (vkS46V k Ψ P zw.1.1 - vkS46V k Ψ P zw.2.1) := Finset.sum_comm
    _ = ∑ zw : vkS46TZ k d P Ψ p × vkS46TZ k d P Ψ p,
          (if ∀ j : Fin k,
            (vkS46V k Ψ P zw.1.1 - vkS46V k Ψ P zw.2.1) j = 0 then (M : ℂ) ^ k else 0) := by
          refine Finset.sum_congr rfl fun zw _ => ?_
          exact sum_vkVecChar_eq M _ (hw zw)
    _ = (M : ℂ) ^ k *
        ((Fintype.card {zw : vkS46TZ k d P Ψ p × vkS46TZ k d P Ψ p //
            ∀ j : Fin k, (vkS46V k Ψ P zw.1.1 - vkS46V k Ψ P zw.2.1) j = 0} : ℕ) : ℂ) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          rw [mul_comm ((M : ℂ) ^ k)]
          congr 1
          exact congrArg Nat.cast (Fintype.card_subtype
            (fun zw : vkS46TZ k d P Ψ p × vkS46TZ k d P Ψ p =>
              ∀ j : Fin k, (vkS46V k Ψ P zw.1.1 - vkS46V k Ψ P zw.2.1) j = 0)).symm

/-! ### Size bounds for the auxiliary vectors -/

private def vkS46MaxΨ (k : ℕ) (P : ℝ) (Ψ : Fin k → Polynomial ℤ) : ℕ :=
  ∑ j : Fin k, ∑ z : Fin ⌊P⌋₊, ((Ψ j).eval (((z.val + 1 : ℕ) : ℤ))).natAbs

private def vkS46MaxU (k q p c N : ℕ) : ℕ :=
  (q + 1) ^ k * (p * N + c + 1) ^ k

private def vkS46M (k s q p c N : ℕ) (P : ℝ) (Ψ : Fin k → Polynomial ℤ) : ℕ :=
  2 * k * (vkS46MaxΨ k P Ψ + 1) + (2 * s + 1) * (vkS46MaxU k q p c N + 1) + 1

private lemma vkS46M_pos (k s q p c N : ℕ) (P : ℝ) (Ψ : Fin k → Polynomial ℤ) :
    0 < vkS46M k s q p c N P Ψ := by
  unfold vkS46M
  exact Nat.succ_pos _

private lemma vkS46MaxU_mono (k q p c N N' : ℕ) (h : N ≤ N') :
    vkS46MaxU k q p c N ≤ vkS46MaxU k q p c N' := by
  unfold vkS46MaxU
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  have : p * N ≤ p * N' := Nat.mul_le_mul_left p h
  omega

private lemma vkS46U_natAbs_le (k q p c N : ℕ) (j : Fin k) (u : Fin N) :
    (vkS46U k q p c N u j).natAbs ≤ vkS46MaxU k q p c N := by
  unfold vkS46U vkS46MaxU
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_ofNat]
  have hq : q ^ (j.val + 1) ≤ (q + 1) ^ k := by
    calc q ^ (j.val + 1) ≤ (q + 1) ^ (j.val + 1) :=
          Nat.pow_le_pow_left (Nat.le_succ q) _
      _ ≤ (q + 1) ^ k := Nat.pow_le_pow_right (by omega) j.isLt
  have hx : ((p : ℤ) * ((u.val + 1 : ℕ) : ℤ) - (c : ℤ)).natAbs ≤ p * N + c + 1 := by
    have h1 := Int.natAbs_sub_le ((p : ℤ) * ((u.val + 1 : ℕ) : ℤ)) (c : ℤ)
    have h2 : ((p : ℤ) * ((u.val + 1 : ℕ) : ℤ)).natAbs = p * (u.val + 1) := by
      rw [Int.natAbs_mul, Int.natAbs_ofNat, Int.natAbs_ofNat]
    have h3 : (c : ℤ).natAbs = c := Int.natAbs_ofNat c
    rw [h2, h3] at h1
    have hu : u.val + 1 ≤ N := by have := u.isLt; omega
    have hpul : p * (u.val + 1) ≤ p * N := Nat.mul_le_mul_left p hu
    omega
  have hxpow : ((p : ℤ) * ((u.val + 1 : ℕ) : ℤ) - (c : ℤ)).natAbs ^ (j.val + 1) ≤
      (p * N + c + 1) ^ k := by
    calc ((p : ℤ) * ((u.val + 1 : ℕ) : ℤ) - (c : ℤ)).natAbs ^ (j.val + 1)
        ≤ (p * N + c + 1) ^ (j.val + 1) := Nat.pow_le_pow_left hx _
      _ ≤ (p * N + c + 1) ^ k := Nat.pow_le_pow_right (by omega) j.isLt
  exact Nat.mul_le_mul hq hxpow

private lemma vkS46V_natAbs_le (k : ℕ) (P : ℝ) (Ψ : Fin k → Polynomial ℤ)
    (z : Fin k → Fin ⌊P⌋₊) (j : Fin k) :
    ((vkS46V k Ψ P z) j).natAbs ≤ k * vkS46MaxΨ k P Ψ := by
  unfold vkS46V
  calc (∑ i : Fin k, (Ψ j).eval (((z i).val + 1 : ℕ) : ℤ)).natAbs
      ≤ ∑ i : Fin k, ((Ψ j).eval (((z i).val + 1 : ℕ) : ℤ)).natAbs := natAbs_sum_le _ _
    _ ≤ ∑ _i : Fin k, vkS46MaxΨ k P Ψ := by
          refine Finset.sum_le_sum fun i _ => ?_
          unfold vkS46MaxΨ
          refine le_trans ?_ (Finset.single_le_sum
            (f := fun j' : Fin k =>
              ∑ z' : Fin ⌊P⌋₊, ((Ψ j').eval (((z'.val + 1 : ℕ) : ℤ))).natAbs)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
          exact Finset.single_le_sum
            (f := fun z' : Fin ⌊P⌋₊ => ((Ψ j).eval (((z'.val + 1 : ℕ) : ℤ))).natAbs)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ (z i))
    _ = k * vkS46MaxΨ k P Ψ := by simp [mul_comm]

private lemma vkS46W_natAbs_lt (k s q p c N NN : ℕ) (hNN : NN ≤ N) (P : ℝ)
    (Ψ : Fin k → Polynomial ℤ) (z w : Fin k → Fin ⌊P⌋₊)
    (u v : Fin s → Fin NN) (j : Fin k) :
    (vkS46W k s q p c Ψ P NN z w u v j).natAbs < vkS46M k s q p c N P Ψ := by
  set maxΨ := vkS46MaxΨ k P Ψ
  set maxU := vkS46MaxU k q p c N
  have hmaxU' : vkS46MaxU k q p c NN ≤ maxU := vkS46MaxU_mono k q p c NN N hNN
  have hV : ((vkS46V k Ψ P z - vkS46V k Ψ P w) j).natAbs ≤ 2 * k * maxΨ := by
    rw [Pi.sub_apply]
    calc ((vkS46V k Ψ P z) j - (vkS46V k Ψ P w) j).natAbs
        ≤ ((vkS46V k Ψ P z) j).natAbs + ((vkS46V k Ψ P w) j).natAbs := Int.natAbs_sub_le _ _
      _ ≤ k * maxΨ + k * maxΨ :=
          Nat.add_le_add (vkS46V_natAbs_le k P Ψ z j) (vkS46V_natAbs_le k P Ψ w j)
      _ = 2 * k * maxΨ := by ring
  have hUu : ((∑ i : Fin s, vkS46U k q p c NN (u i)) j).natAbs ≤ s * maxU := by
    rw [Finset.sum_apply]
    calc (∑ i : Fin s, vkS46U k q p c NN (u i) j).natAbs
        ≤ ∑ i : Fin s, (vkS46U k q p c NN (u i) j).natAbs := natAbs_sum_le _ _
      _ ≤ ∑ _i : Fin s, maxU := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact le_trans (vkS46U_natAbs_le k q p c NN j (u i)) hmaxU'
      _ = s * maxU := by simp
  have hUv : ((∑ i : Fin s, vkS46U k q p c NN (v i)) j).natAbs ≤ s * maxU := by
    rw [Finset.sum_apply]
    calc (∑ i : Fin s, vkS46U k q p c NN (v i) j).natAbs
        ≤ ∑ i : Fin s, (vkS46U k q p c NN (v i) j).natAbs := natAbs_sum_le _ _
      _ ≤ ∑ _i : Fin s, maxU := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact le_trans (vkS46U_natAbs_le k q p c NN j (v i)) hmaxU'
      _ = s * maxU := by simp
  have hall : (vkS46W k s q p c Ψ P NN z w u v j).natAbs ≤ 2 * k * maxΨ + 2 * s * maxU := by
    unfold vkS46W
    rw [Pi.sub_apply, Pi.add_apply, Pi.sub_apply]
    calc (((vkS46V k Ψ P z - vkS46V k Ψ P w) j +
            (∑ i : Fin s, vkS46U k q p c NN (u i)) j) -
          (∑ i : Fin s, vkS46U k q p c NN (v i)) j).natAbs
        ≤ (((vkS46V k Ψ P z - vkS46V k Ψ P w) j +
            (∑ i : Fin s, vkS46U k q p c NN (u i)) j)).natAbs +
          ((∑ i : Fin s, vkS46U k q p c NN (v i)) j).natAbs := Int.natAbs_sub_le _ _
      _ ≤ ((vkS46V k Ψ P z - vkS46V k Ψ P w) j).natAbs +
            ((∑ i : Fin s, vkS46U k q p c NN (u i)) j).natAbs +
          ((∑ i : Fin s, vkS46U k q p c NN (v i)) j).natAbs :=
          Nat.add_le_add_right (Int.natAbs_add_le _ _) _
      _ ≤ 2 * k * maxΨ + s * maxU + s * maxU :=
          Nat.add_le_add (Nat.add_le_add hV hUu) hUv
      _ = 2 * k * maxΨ + 2 * s * maxU := by ring
  have h1 : 2 * k * maxΨ ≤ 2 * k * (maxΨ + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
  have h2 : 2 * s * maxU ≤ (2 * s + 1) * (maxU + 1) := by
    calc 2 * s * maxU ≤ 2 * s * (maxU + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
      _ ≤ (2 * s + 1) * (maxU + 1) := Nat.mul_le_mul_right _ (Nat.le_succ _)
  have h3 : 2 * k * maxΨ + 2 * s * maxU <
      2 * k * (maxΨ + 1) + (2 * s + 1) * (maxU + 1) + 1 := by omega
  exact lt_of_le_of_lt hall h3

private lemma vkS46Vsub_natAbs_lt (k s q p c N : ℕ) (P : ℝ) (Ψ : Fin k → Polynomial ℤ)
    (z w : Fin k → Fin ⌊P⌋₊) (j : Fin k) :
    ((vkS46V k Ψ P z - vkS46V k Ψ P w) j).natAbs <
      vkS46M k s q p c N P Ψ := by
  set maxΨ := vkS46MaxΨ k P Ψ
  have hV : ((vkS46V k Ψ P z - vkS46V k Ψ P w) j).natAbs ≤ 2 * k * maxΨ := by
    rw [Pi.sub_apply]
    calc ((vkS46V k Ψ P z) j - (vkS46V k Ψ P w) j).natAbs
        ≤ ((vkS46V k Ψ P z) j).natAbs + ((vkS46V k Ψ P w) j).natAbs := Int.natAbs_sub_le _ _
      _ ≤ k * maxΨ + k * maxΨ :=
          Nat.add_le_add (vkS46V_natAbs_le k P Ψ z j) (vkS46V_natAbs_le k P Ψ w j)
      _ = 2 * k * maxΨ := by ring
  have h1 : 2 * k * maxΨ ≤ 2 * k * (maxΨ + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
  have h2 : 0 ≤ (2 * s + 1) * (vkS46MaxU k q p c N + 1) := Nat.zero_le _
  have h3 : 2 * k * maxΨ <
      2 * k * (maxΨ + 1) + (2 * s + 1) * (vkS46MaxU k q p c N + 1) + 1 := by omega
  exact lt_of_le_of_lt hV h3

private def vkS46Raw {k s d : ℕ} {P : ℝ} {Ψ : Fin k → Polynomial ℤ} {p N : ℕ}
    (t : vkS46Quad k s d P Ψ p N) :
    ((Fin k → Fin ⌊P⌋₊) × (Fin k → Fin ⌊P⌋₊)) × ((Fin s → Fin N) × (Fin s → Fin N)) :=
  ((t.1.1.1.1, t.1.1.2.1), (t.1.2, t.2))

private lemma vkS46W_apply_eq (k s q p c N : ℕ) (Ψ : Fin k → Polynomial ℤ) (P : ℝ)
    (z w : Fin k → Fin ⌊P⌋₊) (u v : Fin s → Fin N) (j : Fin k) :
    vkS46W k s q p c Ψ P N z w u v j =
      (∑ i : Fin k, ((Ψ j).eval (((z i).val + 1 : ℕ) : ℤ) -
                     (Ψ j).eval (((w i).val + 1 : ℕ) : ℤ))) +
        (q : ℤ) ^ (j.val + 1) *
          (∑ i : Fin s,
            ((((p : ℤ) * (((u i).val + 1 : ℕ) : ℤ) - (c : ℤ)) ^ (j.val + 1)) -
             (((p : ℤ) * (((v i).val + 1 : ℕ) : ℤ) - (c : ℤ)) ^ (j.val + 1)))) := by
  simp only [vkS46W, vkS46V, vkS46U, Pi.add_apply, Pi.sub_apply, Finset.sum_apply,
    Finset.sum_sub_distrib, Finset.mul_sum, mul_sub]
  ring

private lemma vkS46_card_good_eq (k s d : ℕ) (P : ℝ) (Ψ : Fin k → Polynomial ℤ)
    (q p c N : ℕ) (hp : p.Prime) :
    Fintype.card {t : vkS46Quad k s d P Ψ p N //
        ∀ j : Fin k, vkS46Wq k s d q p c N P Ψ t j = 0}
      = Fintype.card {t : ((Fin k → Fin ⌊P⌋₊) × (Fin k → Fin ⌊P⌋₊)) ×
            ((Fin s → Fin N) × (Fin s → Fin N)) //
          VKS4Cond k s d P Ψ q p c (N := N) t} := by
  classical
  have hdvd : ∀ a b : ℤ, (p : ℤ) ∣ a * b → (p : ℤ) ∣ a ∨ (p : ℤ) ∣ b := by
    intro a b h
    rw [Int.natCast_dvd] at h
    rw [Int.natAbs_mul] at h
    rcases (Nat.Prime.dvd_mul hp).mp h with h1 | h1
    · left; rw [Int.natCast_dvd]; exact h1
    · right; rw [Int.natCast_dvd]; exact h1
  have hgood : ∀ t : vkS46Quad k s d P Ψ p N,
      (∀ j : Fin k, vkS46Wq k s d q p c N P Ψ t j = 0) ↔
        VKS4Cond k s d P Ψ q p c (N := N) (vkS46Raw t) := by
    intro t
    unfold VKS4Cond
    constructor
    · intro hW
      refine ⟨?_, ?_⟩
      · intro hdiv
        rcases hdvd _ _ hdiv with hz | hw
        · have hzmem := t.1.1.1.2
          simp only [vkS46Z, Finset.mem_filter, Finset.mem_univ, true_and] at hzmem
          exact hzmem hz
        · have hwmem := t.1.1.2.2
          simp only [vkS46Z, Finset.mem_filter, Finset.mem_univ, true_and] at hwmem
          exact hwmem hw
      · intro j
        have h := hW j
        simp only [vkS46Wq, vkS46W_apply_eq] at h
        exact h
    · intro hc j
      have h := hc.2 j
      simp only [vkS46Wq, vkS46W_apply_eq]
      exact h
  refine Fintype.card_congr ?_
  refine
    { toFun := fun x => ⟨vkS46Raw x.1, (hgood x.1).mp x.2⟩
      invFun := ?_
      left_inv := ?_
      right_inv := ?_ }
  · intro x
    have hz : x.1.1.1 ∈ vkS46Z k d P Ψ p := by
      simp only [vkS46Z, Finset.mem_filter, Finset.mem_univ, true_and]
      intro hz
      exact x.2.1 (dvd_mul_of_dvd_left hz _)
    have hw : x.1.1.2 ∈ vkS46Z k d P Ψ p := by
      simp only [vkS46Z, Finset.mem_filter, Finset.mem_univ, true_and]
      intro hw
      exact x.2.1 (dvd_mul_of_dvd_right hw _)
    refine ⟨⟨⟨⟨⟨x.1.1.1, hz⟩, ⟨x.1.1.2, hw⟩⟩, x.1.2.1⟩, x.1.2.2⟩, ?_⟩
    exact (hgood _).mpr (by simpa [vkS46Raw] using x.2)
  · intro x
    apply Subtype.ext
    simp only [vkS46Raw]
  · intro x
    apply Subtype.ext
    simp only [vkS46Raw]

private lemma vkS46_g_split (M k q p c N' : ℕ) [NeZero M] (α : Fin k → ZMod M) :
    vkS46g M k q p c (N' + 1) α =
      vkS46g M k q p c N' α +
        vkVecChar M α (vkS46U k q p c (N' + 1) (Fin.last N')) := by
  unfold vkS46g
  rw [Fin.sum_univ_castSucc]
  congr 1

private lemma vkS46V_sub_apply (k : ℕ) (P : ℝ) (Ψ : Fin k → Polynomial ℤ)
    (z w : Fin k → Fin ⌊P⌋₊) (j : Fin k) :
    (vkS46V k Ψ P z - vkS46V k Ψ P w) j =
      ∑ i : Fin k, ((Ψ j).eval (((z i).val + 1 : ℕ) : ℤ) -
                    (Ψ j).eval (((w i).val + 1 : ℕ) : ℤ)) := by
  simp only [Pi.sub_apply, vkS46V, Finset.sum_sub_distrib]

private lemma norm_pow_sub_le {z w : ℂ} (h : ‖z - w‖ = 1) {n : ℕ} (_hn : 1 ≤ n) :
    ‖z‖ ^ n - ‖w‖ ^ n ≤ (n : ℝ) * ‖z‖ ^ (n - 1) := by
  have hdiff : |‖z‖ - ‖w‖| ≤ 1 := by
    simpa [h] using abs_norm_sub_norm_le z w
  by_cases hle : ‖w‖ ≤ ‖z‖
  · have hmax : max |‖z‖| |‖w‖| = ‖z‖ := by
      rw [abs_of_nonneg (norm_nonneg z), abs_of_nonneg (norm_nonneg w)]
      exact max_eq_left hle
    have habs := abs_pow_sub_pow_le ‖z‖ ‖w‖ n
    rw [hmax] at habs
    have h1 : ‖z‖ ^ n - ‖w‖ ^ n ≤ |‖z‖ ^ n - ‖w‖ ^ n| := le_abs_self _
    have hmul : |‖z‖ - ‖w‖| * (n : ℝ) * ‖z‖ ^ (n - 1) ≤
        1 * (n : ℝ) * ‖z‖ ^ (n - 1) := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (norm_nonneg z) _)
      exact mul_le_mul_of_nonneg_right hdiff (Nat.cast_nonneg n)
    linarith
  · push_neg at hle
    have hnn : ‖z‖ ^ n - ‖w‖ ^ n ≤ 0 :=
      sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg z) hle.le n)
    have hpos : 0 ≤ (n : ℝ) * ‖z‖ ^ (n - 1) :=
      mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (norm_nonneg z) _)
    linarith

private lemma norm_mul_conj (z : ℂ) :
    z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma pow_mul_conj_pow (z : ℂ) (n : ℕ) :
    z ^ n * (starRingEnd ℂ z) ^ n = ((‖z‖ ^ (2 * n) : ℝ) : ℂ) := by
  rw [← mul_pow, norm_mul_conj, ← Complex.ofReal_pow, ← pow_mul]

/-- Ford Lemma 3.2, step 4: if `Q > 16 s² p` with `p` prime, the diagonal lower bound beats the
Hölder upper bound on the excess class `S_5`, so `S_4 ≤ 2 S_6`. -/
def VKS4LeS6Statement : Prop :=
  ∀ (k s d : ℕ) (P Q : ℝ) (Ψ : Fin k → Polynomial ℤ) (q p c : ℕ),
    1 ≤ s → p.Prime → 0 < p → c < p → 0 ≤ P →
    16 * (s : ℝ) ^ 2 * (p : ℝ) < Q →
    VKS4Count k s d P Q Ψ q p c ≤ 2 * VKS6Count k s d P Q Ψ q p c

theorem vk_lemma32_s4_le_s6 : VKS4LeS6Statement := by
  intro k s d P Q Ψ q p c hs hp hp0 hc hP hQ
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp0
  have hQpos : (0 : ℝ) < Q := by
    have : (0 : ℝ) < 16 * (s : ℝ) ^ 2 * (p : ℝ) := by positivity
    linarith
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = ⌊(Q + (c : ℝ)) / (p : ℝ)⌋₊ := ⟨_, rfl⟩
  obtain ⟨N', hN'def⟩ : ∃ N' : ℕ, N' = ⌊Q / (p : ℝ)⌋₊ := ⟨_, rfl⟩
  have hN'_le_N : N' ≤ N := by
    rw [hN'def, hNdef]
    apply Nat.floor_mono
    apply div_le_div_of_nonneg_right _ hpR.le
    have hc0 : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
    linarith
  have hN_le_N'1 : N ≤ N' + 1 := by
    have hlt : (Q + (c : ℝ)) / (p : ℝ) < (N' : ℝ) + 2 := by
      have h1 : Q / (p : ℝ) < (N' : ℝ) + 1 := by
        simpa [hN'def] using Nat.lt_floor_add_one (Q / (p : ℝ))
      have h2 : (c : ℝ) / (p : ℝ) < 1 := by
        rw [div_lt_one hpR]
        exact_mod_cast hc
      have h3 : (Q + (c : ℝ)) / (p : ℝ) = Q / (p : ℝ) + (c : ℝ) / (p : ℝ) := by
        field_simp
      linarith
    have hNlt : N < N' + 2 := by
      have h := (Nat.floor_lt (a := (Q + (c : ℝ)) / (p : ℝ)) (n := N' + 2)
        (by positivity)).mpr (by push_cast; exact hlt)
      simpa [hNdef] using h
    omega
  have hN'_ge : 16 * s ^ 2 ≤ N' := by
    have hQdiv : (16 : ℝ) * (s : ℝ) ^ 2 ≤ Q / (p : ℝ) := by
      rw [le_div_iff₀ hpR]
      linarith [hQ]
    have h := Nat.le_floor (a := Q / (p : ℝ)) (n := 16 * s ^ 2) (by
      calc ((16 * s ^ 2 : ℕ) : ℝ) = 16 * (s : ℝ) ^ 2 := by push_cast; ring
        _ ≤ Q / (p : ℝ) := hQdiv)
    simpa [hN'def] using h
  let M : ℕ := vkS46M k s q p c N P Ψ
  have hMpos : 0 < M := vkS46M_pos k s q p c N P Ψ
  haveI : NeZero M := ⟨hMpos.ne'⟩
  let F : (Fin k → ZMod M) → ℂ := fun α => vkS46F M k d P Ψ p α
  let g : ℕ → (Fin k → ZMod M) → ℂ := fun NN α => vkS46g M k q p c NN α
  have hmaster : ∀ (NN : ℕ), NN ≤ N →
      ∑ α : Fin k → ZMod M,
          F α * starRingEnd ℂ (F α) * (g NN α) ^ s * (starRingEnd ℂ (g NN α)) ^ s
        = (M : ℂ) ^ k *
          ((Fintype.card {t : vkS46Quad k s d P Ψ p NN //
              ∀ j : Fin k, vkS46Wq k s d q p c NN P Ψ t j = 0} : ℕ) : ℂ) := by
    intro NN hNN
    exact vkS46_master M k s d q p c NN P Ψ (fun t j =>
      vkS46W_natAbs_lt k s q p c N NN hNN P Ψ t.1.1.1.1 t.1.1.2.1 t.1.2 t.2 j)
  have hcard4 : Fintype.card {t : vkS46Quad k s d P Ψ p N //
      ∀ j : Fin k, vkS46Wq k s d q p c N P Ψ t j = 0} = VKS4Count k s d P Q Ψ q p c := by
    rw [vkS46_card_good_eq k s d P Ψ q p c N hp]
    rw [hNdef]
    rfl
  have hcard6 : Fintype.card {t : vkS46Quad k s d P Ψ p N' //
      ∀ j : Fin k, vkS46Wq k s d q p c N' P Ψ t j = 0} = VKS6Count k s d P Q Ψ q p c := by
    rw [vkS46_card_good_eq k s d P Ψ q p c N' hp]
    rw [hN'def]
    rfl
  let S4 : ℝ := (VKS4Count k s d P Q Ψ q p c : ℝ)
  let S6 : ℝ := (VKS6Count k s d P Q Ψ q p c : ℝ)
  have real_of_master : ∀ (NN : ℕ) (hNN : NN ≤ N) (Cnt : ℕ),
      Fintype.card {t : vkS46Quad k s d P Ψ p NN //
        ∀ j : Fin k, vkS46Wq k s d q p c NN P Ψ t j = 0} = Cnt →
      (M : ℝ) ^ k * (Cnt : ℝ) =
        ∑ α : Fin k → ZMod M, ‖F α‖ ^ 2 * ‖g NN α‖ ^ (2 * s) := by
    intro NN hNN Cnt hcnt
    have h := hmaster NN hNN
    have hL : (∑ α : Fin k → ZMod M,
        F α * starRingEnd ℂ (F α) * (g NN α) ^ s * (starRingEnd ℂ (g NN α)) ^ s)
        = ((∑ α : Fin k → ZMod M, ‖F α‖ ^ 2 * ‖g NN α‖ ^ (2 * s) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [norm_mul_conj, mul_assoc, pow_mul_conj_pow, ← Complex.ofReal_mul]
    have hR : (M : ℂ) ^ k *
        ((Fintype.card {t : vkS46Quad k s d P Ψ p NN //
          ∀ j : Fin k, vkS46Wq k s d q p c NN P Ψ t j = 0} : ℕ) : ℂ)
        = (((M : ℝ) ^ k * (Cnt : ℝ) : ℝ) : ℂ) := by
      rw [hcnt]
      push_cast
      ring
    have hEq : ((∑ α : Fin k → ZMod M, ‖F α‖ ^ 2 * ‖g NN α‖ ^ (2 * s) : ℝ) : ℂ)
        = (((M : ℝ) ^ k * (Cnt : ℝ) : ℝ) : ℂ) := by
      rw [← hL, h, hR]
    exact (Complex.ofReal_inj.mp hEq).symm
  have hA4 : (M : ℝ) ^ k * S4 =
      ∑ α : Fin k → ZMod M, ‖F α‖ ^ 2 * ‖g N α‖ ^ (2 * s) :=
    real_of_master N le_rfl _ hcard4
  have hA6 : (M : ℝ) ^ k * S6 =
      ∑ α : Fin k → ZMod M, ‖F α‖ ^ 2 * ‖g N' α‖ ^ (2 * s) :=
    real_of_master N' hN'_le_N _ hcard6
  -- the average of `|F|^2`
  let D : Type := {zw : vkS46TZ k d P Ψ p × vkS46TZ k d P Ψ p //
      ∀ j : Fin k, (vkS46V k Ψ P zw.1.1 - vkS46V k Ψ P zw.2.1) j = 0}
  let Dcard : ℕ := Fintype.card D
  let X : ℝ := (Dcard : ℝ)
  have hX_eq : (M : ℝ) ^ k * X = ∑ α : Fin k → ZMod M, ‖F α‖ ^ 2 := by
    have h := vkS46_F_sum M k d P Ψ p (fun zw j =>
      vkS46Vsub_natAbs_lt k s q p c N P Ψ zw.1.1 zw.2.1 j)
    have hL : (∑ α : Fin k → ZMod M, F α * starRingEnd ℂ (F α))
        = ((∑ α : Fin k → ZMod M, ‖F α‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      exact norm_mul_conj (F α)
    have hR : (M : ℂ) ^ k *
        ((Fintype.card {zw : vkS46TZ k d P Ψ p × vkS46TZ k d P Ψ p //
          ∀ j : Fin k, (vkS46V k Ψ P zw.1.1 - vkS46V k Ψ P zw.2.1) j = 0} : ℕ) : ℂ)
        = (((M : ℝ) ^ k * X : ℝ) : ℂ) := by
      have hc : (Fintype.card {zw : vkS46TZ k d P Ψ p × vkS46TZ k d P Ψ p //
          ∀ j : Fin k, (vkS46V k Ψ P zw.1.1 - vkS46V k Ψ P zw.2.1) j = 0} : ℕ) = Dcard := rfl
      rw [hc]
      simp only [X]
      push_cast
      ring
    have hEq : ((∑ α : Fin k → ZMod M, ‖F α‖ ^ 2 : ℝ) : ℂ)
        = (((M : ℝ) ^ k * X : ℝ) : ℂ) := by
      rw [← hL, h, hR]
    exact (Complex.ofReal_inj.mp hEq).symm
  -- diagonal lower bound
  have hLower : (N : ℝ) ^ s * X ≤ S4 := by
    let f : (Fin s → Fin N) × D → {t : vkS46Quad k s d P Ψ p N //
        ∀ j : Fin k, vkS46Wq k s d q p c N P Ψ t j = 0} :=
      fun x => ⟨(((x.2.1.1, x.2.1.2), x.1), x.1), by
        intro j
        simp only [vkS46Wq, vkS46W, Pi.add_apply, Pi.sub_apply, Finset.sum_apply]
        have h := x.2.2 j
        rw [Pi.sub_apply] at h
        rw [h]
        ring⟩
    have hinj : Function.Injective f := by
      intro x y hxy
      have hraw : (f x).1 = (f y).1 := congrArg Subtype.val hxy
      have h1 : x.1 = y.1 := congrArg (fun t : vkS46Quad k s d P Ψ p N => t.1.2) hraw
      have hz : x.2.1.1 = y.2.1.1 :=
        congrArg (fun t : vkS46Quad k s d P Ψ p N => t.1.1.1) hraw
      have hw : x.2.1.2 = y.2.1.2 :=
        congrArg (fun t : vkS46Quad k s d P Ψ p N => t.1.1.2) hraw
      have hzw : x.2.1 = y.2.1 := Prod.ext hz hw
      have hD : x.2 = y.2 := Subtype.ext hzw
      exact Prod.ext h1 hD
    have hcardle : Fintype.card ((Fin s → Fin N) × D) ≤
        Fintype.card {t : vkS46Quad k s d P Ψ p N //
          ∀ j : Fin k, vkS46Wq k s d q p c N P Ψ t j = 0} :=
      Fintype.card_le_of_injective f hinj
    have hcard_eq : Fintype.card ((Fin s → Fin N) × D) = N ^ s * Dcard := by
      rw [Fintype.card_prod, Fintype.card_fun]
      simp [Dcard]
    have hnat : N ^ s * Dcard ≤ VKS4Count k s d P Q Ψ q p c := by
      rw [← hcard_eq, ← hcard4]
      exact hcardle
    have hcast : ((N ^ s * Dcard : ℕ) : ℝ) ≤ S4 := by
      have hS4 : S4 = (VKS4Count k s d P Q Ψ q p c : ℝ) := rfl
      rw [hS4]
      exact_mod_cast hnat
    push_cast at hcast
    simpa [X] using hcast
  by_cases hNN' : N = N'
  · have hEq : VKS4Count k s d P Q Ψ q p c = VKS6Count k s d P Q Ψ q p c := by
      rw [← hcard4, ← hcard6, hNN']
    rw [hEq]
    omega
  · have hN1 : N = N' + 1 := by omega
    subst hN1
    by_contra hcon
    have hS4gtNat : 2 * VKS6Count k s d P Q Ψ q p c < VKS4Count k s d P Q Ψ q p c := by
      omega
    have hS4gtR : 2 * S6 < S4 := by
      have h := hS4gtNat
      simp only [S4, S6]
      exact_mod_cast h
    have hS6nonneg : 0 ≤ S6 := Nat.cast_nonneg _
    have hS4pos : 0 < S4 := by linarith
    let Aodd : ℝ := ∑ α : Fin k → ZMod M, ‖F α‖ ^ 2 * ‖g (N' + 1) α‖ ^ (2 * s - 1)
    -- the boundary layer inequality
    have hgsplit : ∀ α : Fin k → ZMod M,
        g (N' + 1) α = g N' α + vkVecChar M α (vkS46U k q p c (N' + 1) (Fin.last N')) := by
      intro α
      simpa [g] using vkS46_g_split M k q p c N' α
    have hpoint : ∀ α : Fin k → ZMod M,
        ‖g (N' + 1) α‖ ^ (2 * s) - ‖g N' α‖ ^ (2 * s) ≤ (2 * (s : ℝ)) * ‖g (N' + 1) α‖ ^ (2 * s - 1) := by
      intro α
      have hdiff : ‖g (N' + 1) α - g N' α‖ = 1 := by
        rw [hgsplit α, add_sub_cancel_left]
        exact vkVecChar_norm M α _
      have h := norm_pow_sub_le hdiff (n := 2 * s) (by omega)
      calc ‖g (N' + 1) α‖ ^ (2 * s) - ‖g N' α‖ ^ (2 * s)
          ≤ ((2 * s : ℕ) : ℝ) * ‖g (N' + 1) α‖ ^ (2 * s - 1) := h
        _ = (2 * (s : ℝ)) * ‖g (N' + 1) α‖ ^ (2 * s - 1) := by push_cast; ring
    have hMk_pos : 0 < (M : ℝ) ^ k := pow_pos (by exact_mod_cast hMpos) k
    have hMk_nonneg : 0 ≤ (M : ℝ) ^ k := hMk_pos.le
    have hA4subA6 : (M : ℝ) ^ k * (S4 - S6) ≤ (2 * (s : ℝ)) * Aodd := by
      have hsub : (M : ℝ) ^ k * (S4 - S6) =
          (∑ α : Fin k → ZMod M, ‖F α‖ ^ 2 * ‖g (N' + 1) α‖ ^ (2 * s)) -
          (∑ α : Fin k → ZMod M, ‖F α‖ ^ 2 * ‖g N' α‖ ^ (2 * s)) := by
        rw [← hA4, ← hA6]
        ring
      rw [hsub]
      have hcombine :
          (∑ α : Fin k → ZMod M, ‖F α‖ ^ 2 * ‖g (N' + 1) α‖ ^ (2 * s)) -
            (∑ α : Fin k → ZMod M, ‖F α‖ ^ 2 * ‖g N' α‖ ^ (2 * s))
          = ∑ α : Fin k → ZMod M, ‖F α‖ ^ 2 *
              (‖g (N' + 1) α‖ ^ (2 * s) - ‖g N' α‖ ^ (2 * s)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun α _ => ?_
        ring
      rw [hcombine]
      calc (∑ α : Fin k → ZMod M, ‖F α‖ ^ 2 *
              (‖g (N' + 1) α‖ ^ (2 * s) - ‖g N' α‖ ^ (2 * s)))
          ≤ ∑ α : Fin k → ZMod M, ‖F α‖ ^ 2 *
              ((2 * (s : ℝ)) * ‖g (N' + 1) α‖ ^ (2 * s - 1)) := by
            refine Finset.sum_le_sum fun α _ => ?_
            exact mul_le_mul_of_nonneg_left (hpoint α) (sq_nonneg _)
        _ = (2 * (s : ℝ)) * Aodd := by
            simp only [Aodd]
            rw [show (∑ α : Fin k → ZMod M, ‖F α‖ ^ 2 *
                  ((2 * (s : ℝ)) * ‖g (N' + 1) α‖ ^ (2 * s - 1)))
                = ∑ α : Fin k → ZMod M, (2 * (s : ℝ)) *
                    (‖F α‖ ^ 2 * ‖g (N' + 1) α‖ ^ (2 * s - 1)) from
                Finset.sum_congr rfl fun α _ => by ring]
            rw [← Finset.mul_sum]
    have hS4sub : S4 ≤ 2 * (S4 - S6) := by linarith
    have hMkS4_le : (M : ℝ) ^ k * S4 ≤ 4 * (s : ℝ) * Aodd := by
      have h1 : (M : ℝ) ^ k * S4 ≤ (M : ℝ) ^ k * (2 * (S4 - S6)) :=
        mul_le_mul_of_nonneg_left hS4sub hMk_nonneg
      calc (M : ℝ) ^ k * S4
          ≤ (M : ℝ) ^ k * (2 * (S4 - S6)) := h1
        _ = 2 * ((M : ℝ) ^ k * (S4 - S6)) := by ring
        _ ≤ 2 * ((2 * (s : ℝ)) * Aodd) := by
            exact mul_le_mul_of_nonneg_left hA4subA6 (by norm_num)
        _ = 4 * (s : ℝ) * Aodd := by ring
    have hholder := holder_pow_k (Finset.univ : Finset (Fin k → ZMod M)) (2 * s) (by omega)
      (fun α => ‖g (N' + 1) α‖) (fun α => ‖F α‖ ^ 2)
      (fun α _ => norm_nonneg _) (fun α _ => sq_nonneg _)
    have hholder' : Aodd ^ (2 * s) ≤
        (∑ α : Fin k → ZMod M, ‖F α‖ ^ 2 * ‖g (N' + 1) α‖ ^ (2 * s)) ^ (2 * s - 1) *
          (∑ α : Fin k → ZMod M, ‖F α‖ ^ 2) := by
      simpa [Aodd, mul_comm, mul_left_comm, mul_assoc] using hholder
    have hstep1 : ((M : ℝ) ^ k * S4) ^ (2 * s) ≤
        (4 * (s : ℝ)) ^ (2 * s) * Aodd ^ (2 * s) := by
      calc ((M : ℝ) ^ k * S4) ^ (2 * s)
          ≤ (4 * (s : ℝ) * Aodd) ^ (2 * s) :=
            pow_le_pow_left₀ (mul_nonneg hMk_nonneg hS4pos.le) hMkS4_le _
        _ = (4 * (s : ℝ)) ^ (2 * s) * Aodd ^ (2 * s) := by rw [mul_pow]
    have hstep2 : (4 * (s : ℝ)) ^ (2 * s) * Aodd ^ (2 * s) ≤
        (4 * (s : ℝ)) ^ (2 * s) *
          ((∑ α : Fin k → ZMod M, ‖F α‖ ^ 2 * ‖g (N' + 1) α‖ ^ (2 * s)) ^ (2 * s - 1) *
            (∑ α : Fin k → ZMod M, ‖F α‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hholder' (by positivity)
    have hstep3 : (4 * (s : ℝ)) ^ (2 * s) *
          ((∑ α : Fin k → ZMod M, ‖F α‖ ^ 2 * ‖g (N' + 1) α‖ ^ (2 * s)) ^ (2 * s - 1) *
            (∑ α : Fin k → ZMod M, ‖F α‖ ^ 2))
        = ((M : ℝ) ^ k) ^ (2 * s) *
            ((4 * (s : ℝ)) ^ (2 * s) * S4 ^ (2 * s - 1) * X) := by
      rw [← hA4, ← hX_eq]
      have hMkmul : ((M : ℝ) ^ k) ^ (2 * s - 1) * (M : ℝ) ^ k =
          ((M : ℝ) ^ k) ^ (2 * s) := by
        conv_rhs => rw [show 2 * s = (2 * s - 1) + 1 by omega, pow_succ]
      calc (4 * (s : ℝ)) ^ (2 * s) *
            ((((M : ℝ) ^ k * S4)) ^ (2 * s - 1) * ((M : ℝ) ^ k * X))
          = (((M : ℝ) ^ k) ^ (2 * s - 1) * (M : ℝ) ^ k) *
              ((4 * (s : ℝ)) ^ (2 * s) * S4 ^ (2 * s - 1) * X) := by
              rw [mul_pow]
              ring
        _ = ((M : ℝ) ^ k) ^ (2 * s) *
              ((4 * (s : ℝ)) ^ (2 * s) * S4 ^ (2 * s - 1) * X) := by rw [hMkmul]
    have hmain : ((M : ℝ) ^ k * S4) ^ (2 * s) ≤
        ((M : ℝ) ^ k) ^ (2 * s) *
          ((4 * (s : ℝ)) ^ (2 * s) * S4 ^ (2 * s - 1) * X) := by
      calc ((M : ℝ) ^ k * S4) ^ (2 * s)
          ≤ (4 * (s : ℝ)) ^ (2 * s) * Aodd ^ (2 * s) := hstep1
        _ ≤ (4 * (s : ℝ)) ^ (2 * s) *
              ((∑ α : Fin k → ZMod M, ‖F α‖ ^ 2 * ‖g (N' + 1) α‖ ^ (2 * s)) ^ (2 * s - 1) *
                (∑ α : Fin k → ZMod M, ‖F α‖ ^ 2)) := hstep2
        _ = ((M : ℝ) ^ k) ^ (2 * s) *
              ((4 * (s : ℝ)) ^ (2 * s) * S4 ^ (2 * s - 1) * X) := hstep3
    have hL_eq : ((M : ℝ) ^ k * S4) ^ (2 * s) =
        ((M : ℝ) ^ k) ^ (2 * s) * S4 ^ (2 * s) := by rw [mul_pow]
    rw [hL_eq] at hmain
    have hMkpowpos : 0 < ((M : ℝ) ^ k) ^ (2 * s) := pow_pos hMk_pos (2 * s)
    have hcancel : S4 ^ (2 * s) ≤ (4 * (s : ℝ)) ^ (2 * s) * S4 ^ (2 * s - 1) * X :=
      (mul_le_mul_iff_of_pos_left hMkpowpos).mp hmain
    have hS4pow_le : S4 ≤ (4 * (s : ℝ)) ^ (2 * s) * X := by
      have hS4pow : S4 ^ (2 * s) = S4 ^ (2 * s - 1) * S4 := by
        conv_lhs => rw [show 2 * s = (2 * s - 1) + 1 by omega, pow_succ]
      have hpos : 0 < S4 ^ (2 * s - 1) := pow_pos hS4pos _
      have h2 : S4 ^ (2 * s - 1) * S4 ≤ S4 ^ (2 * s - 1) * ((4 * (s : ℝ)) ^ (2 * s) * X) := by
        calc S4 ^ (2 * s - 1) * S4 = S4 ^ (2 * s) := by rw [hS4pow]
          _ ≤ (4 * (s : ℝ)) ^ (2 * s) * S4 ^ (2 * s - 1) * X := hcancel
          _ = S4 ^ (2 * s - 1) * ((4 * (s : ℝ)) ^ (2 * s) * X) := by ring
      exact (mul_le_mul_iff_of_pos_left hpos).mp h2
    have hNgt : (16 : ℝ) * (s : ℝ) ^ 2 < ((N' + 1) : ℝ) := by
      have hlt : Q / (p : ℝ) < ((N' + 1) : ℝ) := by
        have h1 : Q / (p : ℝ) < (N' : ℝ) + 1 := by
          simpa [hN'def] using Nat.lt_floor_add_one (Q / (p : ℝ))
        have h2 : ((N' + 1) : ℝ) = (N' : ℝ) + 1 := by
          simp
        linarith
      have hQdiv : (16 : ℝ) * (s : ℝ) ^ 2 < Q / (p : ℝ) := by
        rw [lt_div_iff₀ hpR]
        linarith [hQ]
      linarith
    have hNpow_gt : ((16 : ℝ) * (s : ℝ) ^ 2) ^ s < ((N' + 1) : ℝ) ^ s :=
      pow_lt_pow_left₀ hNgt (by positivity) (by omega : s ≠ 0)
    have hbase : (4 * (s : ℝ)) ^ (2 * s) = ((16 : ℝ) * (s : ℝ) ^ 2) ^ s := by
      rw [pow_mul]
      congr 1
      ring
    by_cases hX0 : X = 0
    · rw [hX0, mul_zero] at hS4pow_le
      linarith
    · have hXnonneg : 0 ≤ X := by
        simp only [X]
        positivity
      have hXpos : 0 < X := lt_of_le_of_ne hXnonneg (Ne.symm hX0)
      have hLower' : ((N' : ℝ) + 1) ^ s * X ≤ S4 := by
        have h := hLower
        push_cast at h
        exact h
      rw [hbase] at hS4pow_le
      have hgt : ((16 : ℝ) * (s : ℝ) ^ 2) ^ s * X < ((N' : ℝ) + 1) ^ s * X :=
        mul_lt_mul_of_pos_right hNpow_gt hXpos
      linarith

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
