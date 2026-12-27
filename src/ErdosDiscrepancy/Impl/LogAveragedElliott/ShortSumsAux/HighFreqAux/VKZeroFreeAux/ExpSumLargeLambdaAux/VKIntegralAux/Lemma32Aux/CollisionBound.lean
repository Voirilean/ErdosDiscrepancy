import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.VKIntegralAux.Lemma32Aux.Defs

set_option maxHeartbeats 1600000

noncomputable section

open scoped BigOperators
open Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-! ## Section 1: discrete Fourier orthogonality on `Fin k → ZMod M` -/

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


/-! ## Section 2: counting solutions of a diagonal system by orthogonality -/

private lemma natAbs_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)

private lemma card_filter_eq_sum_vkVecChar {ι : Type*} [Fintype ι] {k : ℕ}
    (M : ℕ) [NeZero M] (S : Finset ι) (v : ι → Fin k → ℤ)
    (hv : ∀ x ∈ S, ∀ j : Fin k, (v x j).natAbs < M) :
    ((M : ℂ) ^ k) * ((S.filter (fun x => ∀ j : Fin k, v x j = 0)).card : ℂ) =
      ∑ α : Fin k → ZMod M, ∑ x ∈ S, vkVecChar M α (v x) := by
  rw [Finset.sum_comm]
  have hterm : ∀ x ∈ S, ∑ α : Fin k → ZMod M, vkVecChar M α (v x) =
      if (∀ j : Fin k, v x j = 0) then ((M : ℂ) ^ k) else 0 :=
    fun x hx => sum_vkVecChar_eq M (v x) (hv x hx)
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul, mul_comm]


/-! ## Section 3: Hölder inequalities -/

/-- Two-factor Hölder (weighted AM–GM form) for finite sums. -/
private lemma holder2 {ι : Type*} (s : Finset ι) (w1 w2 : ℝ) (x y : ι → ℝ)
    (hw1 : 0 < w1) (hw2 : 0 < w2) (hw : w1 + w2 = 1)
    (hx : ∀ i ∈ s, 0 ≤ x i) (hy : ∀ i ∈ s, 0 ≤ y i) :
    ∑ i ∈ s, x i ^ w1 * y i ^ w2 ≤ (∑ i ∈ s, x i) ^ w1 * (∑ i ∈ s, y i) ^ w2 := by
  set X := ∑ i ∈ s, x i with hXdef
  set Y := ∑ i ∈ s, y i with hYdef
  have hX : 0 ≤ X := Finset.sum_nonneg hx
  have hY : 0 ≤ Y := Finset.sum_nonneg hy
  by_cases hX0 : X = 0
  · have hx0 : ∀ i ∈ s, x i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hx).mp hX0
    have hsum : ∑ i ∈ s, x i ^ w1 * y i ^ w2 = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [hx0 i hi, Real.zero_rpow hw1.ne', zero_mul]
    rw [hsum, hX0, Real.zero_rpow hw1.ne', zero_mul]
  by_cases hY0 : Y = 0
  · have hy0 : ∀ i ∈ s, y i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hy).mp hY0
    have hsum : ∑ i ∈ s, x i ^ w1 * y i ^ w2 = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [hy0 i hi, Real.zero_rpow hw2.ne', mul_zero]
    rw [hsum, hY0, Real.zero_rpow hw2.ne', mul_zero]
  have hXpos : 0 < X := lt_of_le_of_ne hX (Ne.symm hX0)
  have hYpos : 0 < Y := lt_of_le_of_ne hY (Ne.symm hY0)
  have hterm : ∀ i ∈ s, x i ^ w1 * y i ^ w2 ≤
      (X ^ w1 * Y ^ w2) * (w1 * (x i / X) + w2 * (y i / Y)) := by
    intro i hi
    have hxx : 0 ≤ x i / X := div_nonneg (hx i hi) hX
    have hyy : 0 ≤ y i / Y := div_nonneg (hy i hi) hY
    have ham := Real.geom_mean_le_arith_mean2_weighted hw1.le hw2.le hxx hyy hw
    have heq : (X ^ w1 * Y ^ w2) * ((x i / X) ^ w1 * (y i / Y) ^ w2)
        = x i ^ w1 * y i ^ w2 := by
      rw [Real.div_rpow (hx i hi) hX, Real.div_rpow (hy i hi) hY]
      have hXw : X ^ w1 ≠ 0 := (Real.rpow_pos_of_pos hXpos w1).ne'
      have hYw : Y ^ w2 ≠ 0 := (Real.rpow_pos_of_pos hYpos w2).ne'
      field_simp [hXw, hYw]
    rw [← heq]
    exact mul_le_mul_of_nonneg_left ham
      (mul_nonneg (Real.rpow_nonneg hX _) (Real.rpow_nonneg hY _))
  calc ∑ i ∈ s, x i ^ w1 * y i ^ w2
      ≤ ∑ i ∈ s, (X ^ w1 * Y ^ w2) * (w1 * (x i / X) + w2 * (y i / Y)) :=
        Finset.sum_le_sum hterm
    _ = (X ^ w1 * Y ^ w2) * ∑ i ∈ s, (w1 * (x i / X) + w2 * (y i / Y)) := by
        rw [Finset.mul_sum]
    _ = (X ^ w1 * Y ^ w2) * (w1 * (∑ i ∈ s, x i / X) + w2 * (∑ i ∈ s, y i / Y)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = (X ^ w1 * Y ^ w2) * (w1 * 1 + w2 * 1) := by
        rw [← Finset.sum_div, div_self hXpos.ne', ← Finset.sum_div, div_self hYpos.ne']
    _ = (X ^ w1 * Y ^ w2) * 1 := by rw [mul_one, mul_one, hw]
    _ = X ^ w1 * Y ^ w2 := mul_one _

/-- Three-factor Hölder with exponents `w₁, w₂, w₂` for finite sums. -/
private lemma holder3 {ι : Type*} (s : Finset ι) (w1 w2 : ℝ) (x y z : ι → ℝ)
    (hw1 : 0 < w1) (hw2 : 0 < w2) (hw : w1 + 2 * w2 = 1)
    (hx : ∀ i ∈ s, 0 ≤ x i) (hy : ∀ i ∈ s, 0 ≤ y i) (hz : ∀ i ∈ s, 0 ≤ z i) :
    ∑ i ∈ s, x i ^ w1 * y i ^ w2 * z i ^ w2 ≤
      (∑ i ∈ s, x i) ^ w1 * (∑ i ∈ s, y i) ^ w2 * (∑ i ∈ s, z i) ^ w2 := by
  have hu0 : ∀ i ∈ s, 0 ≤ y i ^ ((1 : ℝ) / 2) * z i ^ ((1 : ℝ) / 2) := fun i hi =>
    mul_nonneg (Real.rpow_nonneg (hy i hi) _) (Real.rpow_nonneg (hz i hi) _)
  have hexp : ((1 : ℝ) / 2) * (2 * w2) = w2 := by ring
  have hpt : ∀ i ∈ s, x i ^ w1 * y i ^ w2 * z i ^ w2
      = x i ^ w1 * (y i ^ ((1 : ℝ) / 2) * z i ^ ((1 : ℝ) / 2)) ^ (2 * w2) := by
    intro i hi
    have hyr : 0 ≤ y i ^ ((1 : ℝ) / 2) := Real.rpow_nonneg (hy i hi) _
    have hzr : 0 ≤ z i ^ ((1 : ℝ) / 2) := Real.rpow_nonneg (hz i hi) _
    rw [Real.mul_rpow hyr hzr, ← Real.rpow_mul (hy i hi) ((1 : ℝ) / 2) (2 * w2),
      ← Real.rpow_mul (hz i hi) ((1 : ℝ) / 2) (2 * w2), hexp]
    ring
  have hstep1 := holder2 s w1 (2 * w2) x (fun i => y i ^ ((1 : ℝ) / 2) * z i ^ ((1 : ℝ) / 2))
    hw1 (by linarith) hw hx hu0
  have hstep2 : ∑ i ∈ s, y i ^ ((1 : ℝ) / 2) * z i ^ ((1 : ℝ) / 2)
      ≤ (∑ i ∈ s, y i) ^ ((1 : ℝ) / 2) * (∑ i ∈ s, z i) ^ ((1 : ℝ) / 2) :=
    holder2 s ((1 : ℝ) / 2) ((1 : ℝ) / 2) y z (by norm_num) (by norm_num) (by norm_num) hy hz
  have hX0 : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg hx
  have hy0 : 0 ≤ (∑ i ∈ s, y i) ^ ((1 : ℝ) / 2) := Real.rpow_nonneg (Finset.sum_nonneg hy) _
  have hz0 : 0 ≤ (∑ i ∈ s, z i) ^ ((1 : ℝ) / 2) := Real.rpow_nonneg (Finset.sum_nonneg hz) _
  rw [Finset.sum_congr rfl hpt]
  calc ∑ i ∈ s, x i ^ w1 * (y i ^ ((1 : ℝ) / 2) * z i ^ ((1 : ℝ) / 2)) ^ (2 * w2)
      ≤ (∑ i ∈ s, x i) ^ w1 *
          (∑ i ∈ s, y i ^ ((1 : ℝ) / 2) * z i ^ ((1 : ℝ) / 2)) ^ (2 * w2) := hstep1
    _ ≤ (∑ i ∈ s, x i) ^ w1 *
          (((∑ i ∈ s, y i) ^ ((1 : ℝ) / 2) * (∑ i ∈ s, z i) ^ ((1 : ℝ) / 2)) ^ (2 * w2)) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Finset.sum_nonneg hu0) hstep2 (by positivity))
          (Real.rpow_nonneg hX0 _)
    _ = (∑ i ∈ s, x i) ^ w1 * ((∑ i ∈ s, y i) ^ w2 * (∑ i ∈ s, z i) ^ w2) := by
        rw [Real.mul_rpow hy0 hz0,
          ← Real.rpow_mul (Finset.sum_nonneg hy) ((1 : ℝ) / 2) (2 * w2),
          ← Real.rpow_mul (Finset.sum_nonneg hz) ((1 : ℝ) / 2) (2 * w2), hexp]
    _ = (∑ i ∈ s, x i) ^ w1 * (∑ i ∈ s, y i) ^ w2 * (∑ i ∈ s, z i) ^ w2 := by ring

/-! ## Section 4: a product over a tuple constrained by `z i = z j` -/

/-- The exponential sum over a tuple with two coincident coordinates factorises:
the coincident pair contributes the *square* of the single-coordinate summand. -/
private lemma constrained_prod {k N : ℕ} (i j : Fin k) (hij : i ≠ j) (G : Fin N → ℂ) :
    ∑ z ∈ Finset.univ.filter (fun z : Fin k → Fin N => z i = z j), ∏ l : Fin k, G (z l)
      = (∑ v : Fin N, G v * G v) * (∑ v : Fin N, G v) ^ (k - 2) := by
  classical
  have hiK : i ∈ (Finset.univ.erase j : Finset (Fin k)) :=
    Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
  have hjK : j ∉ (Finset.univ.erase j : Finset (Fin k)) := Finset.not_mem_erase j _
  have hK'card : (Finset.univ.erase j : Finset (Fin k)).card = k - 1 := by simp
  set K' : Finset (Fin k) := Finset.univ.erase j with hK'def
  set ins : Fin k → { x : Fin k // x ∈ K' } :=
    (fun l => if h : l ∈ K' then ⟨l, h⟩ else ⟨i, hiK⟩) with hinsdef
  have hins_i : ins i = ⟨i, hiK⟩ := by simp only [hinsdef]; exact dif_pos hiK
  have hins_j : ins j = ⟨i, hiK⟩ := by simp only [hinsdef]; exact dif_neg hjK
  have hins_val : ∀ l : Fin k, l ∈ K' → (ins l).val = l := by
    intro l hl
    simp only [hinsdef]
    rw [dif_pos hl]
  set toZ : ({ x : Fin k // x ∈ K' } → Fin N) → (Fin k → Fin N) :=
    (fun u l => u (ins l)) with htoZdef
  have hsum : ∑ z ∈ Finset.univ.filter (fun z : Fin k → Fin N => z i = z j),
      ∏ l : Fin k, G (z l)
      = ∑ u : { x : Fin k // x ∈ K' } → Fin N, ∏ l : Fin k, G (u (ins l)) := by
    refine Finset.sum_bij (fun z _ => fun x => z x.val) ?_ ?_ ?_ ?_
    · intro z _
      exact Finset.mem_univ _
    · intro z1 hz1 z2 hz2 h
      funext l
      by_cases hl : l ∈ K'
      · exact congrFun h ⟨l, hl⟩
      · have hlj : l = j := by
          by_contra hlne
          exact hl (Finset.mem_erase.mpr ⟨hlne, Finset.mem_univ l⟩)
        have hz1' : z1 i = z1 j := (Finset.mem_filter.mp hz1).2
        have hz2' : z2 i = z2 j := (Finset.mem_filter.mp hz2).2
        have hii : z1 i = z2 i := congrFun h ⟨i, hiK⟩
        rw [hlj, ← hz1', ← hz2']
        exact hii
    · intro u _
      refine ⟨fun l => u (ins l), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hins_i, hins_j]
      · funext x
        have hx : ins x.val = x := Subtype.ext (hins_val x.val x.2)
        dsimp only
        rw [hx]
    · intro z hz
      have hzij : z i = z j := (Finset.mem_filter.mp hz).2
      dsimp only
      refine Finset.prod_congr rfl fun l _ => ?_
      congr 1
      by_cases hl : l ∈ K'
      · exact congrArg z (hins_val l hl).symm
      · have hlj : l = j := by
          by_contra hlne
          exact hl (Finset.mem_erase.mpr ⟨hlne, Finset.mem_univ l⟩)
        subst hlj
        have hv : (ins l).val = i := by rw [hins_j]
        rw [hv]
        exact hzij.symm
  -- the value of the constrained product
  have hprodu : ∀ u : { x : Fin k // x ∈ K' } → Fin N,
      (∏ l : Fin k, G (u (ins l)))
        = G (u ⟨i, hiK⟩) * ∏ x : { x : Fin k // x ∈ K' }, G (u x) := by
    intro u
    rw [← Finset.mul_prod_erase Finset.univ (fun l => G (u (ins l))) (Finset.mem_univ j),
      hins_j]
    congr 1
    refine Finset.prod_bij (fun l _ => ins l) (fun l _ => Finset.mem_univ _) ?_ ?_
      (fun l _ => rfl)
    · intro l1 hl1 l2 hl2 h
      have h1 : (ins l1).val = (ins l2).val := congrArg Subtype.val h
      rw [hins_val l1 hl1, hins_val l2 hl2] at h1
      exact h1
    · intro x _
      refine ⟨x.val, x.2, ?_⟩
      apply Subtype.ext
      exact hins_val x.val x.2
  -- the doubled factor
  set m₀ : { x : Fin k // x ∈ K' } := ⟨i, hiK⟩ with hm₀def
  have hH : ∀ u : { x : Fin k // x ∈ K' } → Fin N,
      G (u m₀) * ∏ x : { x : Fin k // x ∈ K' }, G (u x)
        = ∏ x : { x : Fin k // x ∈ K' },
            (if x = m₀ then G (u x) * G (u x) else G (u x)) := by
    intro u
    rw [← Finset.mul_prod_erase Finset.univ
      (fun x => if x = m₀ then G (u x) * G (u x) else G (u x)) (Finset.mem_univ m₀)]
    have hf : (∏ x ∈ Finset.univ.erase m₀,
        (if x = m₀ then G (u x) * G (u x) else G (u x)))
        = ∏ x ∈ Finset.univ.erase m₀, G (u x) := by
      refine Finset.prod_congr rfl fun x hx => ?_
      rw [if_neg (Finset.ne_of_mem_erase hx)]
    rw [if_pos rfl, hf,
      ← Finset.mul_prod_erase Finset.univ (fun x => G (u x)) (Finset.mem_univ m₀)]
    ring
  -- the factorised sum
  have hcard : Fintype.card { x : Fin k // x ∈ K' } = k - 1 := by
    rw [Fintype.card_coe, hK'card]
  have hcarderase :
      (Finset.univ.erase m₀ : Finset { x : Fin k // x ∈ K' }).card = k - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ m₀), Finset.card_univ, hcard]
    omega
  have hstep : ∀ u : { x : Fin k // x ∈ K' } → Fin N,
      (∏ l : Fin k, G (u (ins l)))
        = ∏ x : { x : Fin k // x ∈ K' },
            (if x = m₀ then G (u x) * G (u x) else G (u x)) := by
    intro u
    rw [hprodu u, hH u]
  rw [hsum, Finset.sum_congr rfl (fun u _ => hstep u)]
  have hprod : (∏ x : { x : Fin k // x ∈ K' }, ∑ v : Fin N,
      (if x = m₀ then G v * G v else G v))
      = ∑ u : { x : Fin k // x ∈ K' } → Fin N, ∏ x : { x : Fin k // x ∈ K' },
        (if x = m₀ then G (u x) * G (u x) else G (u x)) :=
    Fintype.prod_sum (fun (x : { x : Fin k // x ∈ K' }) (v : Fin N) =>
      if x = m₀ then G v * G v else G v)
  rw [← hprod]
  rw [← Finset.mul_prod_erase Finset.univ
    (fun x : { x : Fin k // x ∈ K' } => ∑ v : Fin N,
      (if x = m₀ then G v * G v else G v)) (Finset.mem_univ m₀)]
  have hf1 : (∑ v : Fin N, (if m₀ = m₀ then G v * G v else G v))
      = ∑ v : Fin N, G v * G v := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [if_pos rfl]
  have hf2 : (∏ x ∈ Finset.univ.erase m₀, ∑ v : Fin N,
      (if x = m₀ then G v * G v else G v)) = (∑ v : Fin N, G v) ^ (k - 2) := by
    have h0 : (∏ x ∈ Finset.univ.erase m₀, ∑ v : Fin N,
        (if x = m₀ then G v * G v else G v))
        = ∏ x ∈ Finset.univ.erase m₀, ∑ v : Fin N, G v := by
      refine Finset.prod_congr rfl fun x hx => ?_
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [if_neg (Finset.ne_of_mem_erase hx)]
    rw [h0, Finset.prod_const, hcarderase]
  rw [hf1, hf2]

/-! ## Section 5: Fourier identities for `K_s`, `J_{s,k}` and the diagonal class -/

/-- The exponential sum over the `Ψ`-variables. -/
private def vkPsiSum (k N M : ℕ) (Ψ : Fin k → Polynomial ℤ) (α : Fin k → ZMod M) : ℂ :=
  ∑ v : Fin N, vkVecChar M α (fun j => (Ψ j).eval (((v.val + 1 : ℕ) : ℤ)))

/-- The exponential sum over the `x`-variables. -/
private def vkXSum (k L M : ℕ) (q : ℕ) (α : Fin k → ZMod M) : ℂ :=
  ∑ v : Fin L, vkVecChar M α (fun j => (q : ℤ) ^ (j.val + 1) *
    (((v.val + 1 : ℕ) : ℤ) ^ (j.val + 1)))

/-- The vector of integers whose vanishing is the system (3.1) of Ford. -/
private def vkVecK (k s N L : ℕ) (Ψ : Fin k → Polynomial ℤ) (q : ℕ)
    (t : ((Fin k → Fin N) × (Fin k → Fin N)) × ((Fin s → Fin L) × (Fin s → Fin L))) :
    Fin k → ℤ :=
  fun j => (∑ i : Fin k, ((Ψ j).eval (((t.1.1 i).val + 1 : ℕ) : ℤ) -
                 (Ψ j).eval (((t.1.2 i).val + 1 : ℕ) : ℤ))) +
    (q : ℤ) ^ (j.val + 1) *
      (∑ i : Fin s, ((((t.2.1 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1) -
                     (((t.2.2 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1)))

/-- The vector of integers whose vanishing is the complete system `J_{s,k}`. -/
private def vkVecX (k s L : ℕ) (q : ℕ)
    (xy : (Fin s → Fin L) × (Fin s → Fin L)) : Fin k → ℤ :=
  fun j => (q : ℤ) ^ (j.val + 1) *
    (∑ i : Fin s, ((((xy.1 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1) -
                   (((xy.2 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1)))


/-- The `Ψ`-part of the system (3.1), as a function of the `z`-tuple. -/
private def vkVecA (k N : ℕ) (Ψ : Fin k → Polynomial ℤ) (z : Fin k → Fin N) : Fin k → ℤ :=
  fun j => ∑ i : Fin k, (Ψ j).eval (((z i).val + 1 : ℕ) : ℤ)

/-- The `x`-part of the system (3.1), as a function of the `x`-tuple. -/
private def vkVecC (k s L : ℕ) (q : ℕ) (x : Fin s → Fin L) : Fin k → ℤ :=
  fun j => (q : ℤ) ^ (j.val + 1) * ∑ i : Fin s, (((x i).val + 1 : ℕ) : ℤ) ^ (j.val + 1)

/-- A product of vector characters is the character of the coordinatewise sum. -/
private lemma prod_vkVecChar {k n : ℕ} (M : ℕ) [NeZero M] (α : Fin k → ZMod M)
    (g : Fin n → Fin k → ℤ) :
    ∏ i : Fin n, vkVecChar M α (g i) = vkVecChar M α (fun j => ∑ i : Fin n, g i j) := by
  simp only [vkVecChar]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => ?_
  induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
  | empty => simp [vkChar_zero]
  | cons a t ha ih =>
    rw [Finset.prod_cons, Finset.sum_cons, Int.cast_add, mul_add, vkChar_add, ih]

/-- A sum over tuples of a product of single-coordinate factors is a power. -/
private lemma sum_prod_pow {n N : ℕ} (G : Fin N → ℂ) :
    ∑ z : Fin n → Fin N, ∏ i : Fin n, G (z i) = (∑ v : Fin N, G v) ^ n :=
  (Fintype.sum_pow G n).symm

/-- The modulus used for the orthogonality: larger than twice every integer
occurring in the equations, and positive. -/
private lemma natAbs_pow_sum_le {k s L q : ℕ} (j : Fin k) (x : Fin s → Fin L) :
    (((q : ℤ) ^ (j.val + 1) *
      ∑ i : Fin s, (((x i).val + 1 : ℕ) : ℤ) ^ (j.val + 1)).natAbs ≤
      (q + 1) ^ k * (L + 1) ^ k * s) := by
  have hj : j.val + 1 ≤ k := j.isLt
  have h1 : (((q : ℕ) : ℤ) ^ (j.val + 1)).natAbs ≤ (q + 1) ^ k := by
    rw [Int.natAbs_pow, Int.natAbs_ofNat]
    calc
      q ^ (j.val + 1) ≤ (q + 1) ^ (j.val + 1) := Nat.pow_le_pow_left (Nat.le_succ q) _
      _ ≤ (q + 1) ^ k := Nat.pow_le_pow_right (by omega) hj
  have h2 : (∑ i : Fin s, (((x i).val + 1 : ℕ) : ℤ) ^ (j.val + 1)).natAbs ≤
      (L + 1) ^ k * s := by
    calc
      (∑ i : Fin s, (((x i).val + 1 : ℕ) : ℤ) ^ (j.val + 1)).natAbs
          ≤ ∑ i : Fin s, ((((x i).val + 1 : ℕ) : ℤ) ^ (j.val + 1)).natAbs := natAbs_sum_le _ _
      _ ≤ ∑ _i : Fin s, (L + 1) ^ k := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Int.natAbs_pow, Int.natAbs_ofNat]
          have hxi : (x i).val + 1 ≤ L + 1 := by have := (x i).isLt; omega
          calc
            ((x i).val + 1) ^ (j.val + 1) ≤ (L + 1) ^ (j.val + 1) := Nat.pow_le_pow_left hxi _
            _ ≤ (L + 1) ^ k := Nat.pow_le_pow_right (by omega) hj
      _ = s * (L + 1) ^ k := by simp
      _ = (L + 1) ^ k * s := mul_comm _ _
  rw [Int.natAbs_mul]
  calc
    (((q : ℕ) : ℤ) ^ (j.val + 1)).natAbs *
        (∑ i : Fin s, (((x i).val + 1 : ℕ) : ℤ) ^ (j.val + 1)).natAbs
        ≤ (q + 1) ^ k * ((L + 1) ^ k * s) := Nat.mul_le_mul h1 h2
    _ = (q + 1) ^ k * (L + 1) ^ k * s := by ring

private def vkModulus (k s N L : ℕ) (q : ℕ) (Ψ : Fin k → Polynomial ℤ) : ℕ :=
  2 * k * (∑ j : Fin k, ∑ z : Fin N,
    (((2 * Ψ j).eval (((z.val + 1 : ℕ) : ℤ))).natAbs)) +
  2 * ((q + 1) ^ k * (L + 1) ^ k * s) + (2 * k + 3)

private lemma vkModulus_pos (k s N L q : ℕ) (Ψ : Fin k → Polynomial ℤ) :
    0 < vkModulus k s N L q Ψ := by
  unfold vkModulus
  omega

/-- A uniform bound for the values of `Ψ` gives a bound for the equations. -/
private lemma natAbs_vec_le_of {k s N L q c : ℕ} (Ψ : Fin k → Polynomial ℤ)
    (t : ((Fin k → Fin N) × (Fin k → Fin N)) × ((Fin s → Fin L) × (Fin s → Fin L)))
    (j : Fin k)
    (h1 : ∀ (jj : Fin k) (z : Fin N),
      ((Ψ jj).eval (((z.val + 1 : ℕ) : ℤ))).natAbs ≤ c) :
    (vkVecK k s N L Ψ q t j).natAbs ≤ 2 * k * c + 2 * ((q + 1) ^ k * (L + 1) ^ k * s) := by
  have hz : (∑ i : Fin k, ((Ψ j).eval (((t.1.1 i).val + 1 : ℕ) : ℤ) -
      (Ψ j).eval (((t.1.2 i).val + 1 : ℕ) : ℤ))).natAbs ≤ 2 * k * c := by
    calc
      _ ≤ ∑ i : Fin k, ((Ψ j).eval (((t.1.1 i).val + 1 : ℕ) : ℤ) -
          (Ψ j).eval (((t.1.2 i).val + 1 : ℕ) : ℤ)).natAbs := natAbs_sum_le _ _
      _ ≤ ∑ i : Fin k, (((Ψ j).eval (((t.1.1 i).val + 1 : ℕ) : ℤ)).natAbs +
          ((Ψ j).eval (((t.1.2 i).val + 1 : ℕ) : ℤ)).natAbs) :=
        Finset.sum_le_sum fun i _ => Int.natAbs_sub_le _ _
      _ ≤ ∑ i : Fin k, (c + c) := Finset.sum_le_sum fun i _ =>
          Nat.add_le_add (h1 j _) (h1 j _)
      _ = 2 * k * c := by simp; ring
  have hx : ((q : ℤ) ^ (j.val + 1) *
      (∑ i : Fin s, ((((t.2.1 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1) -
                     (((t.2.2 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1)))).natAbs ≤
      2 * ((q + 1) ^ k * (L + 1) ^ k * s) := by
    rw [Finset.sum_sub_distrib, mul_sub]
    calc
      _ ≤ (((q : ℤ) ^ (j.val + 1) *
            ∑ i : Fin s, (((t.2.1 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1)).natAbs +
          ((q : ℤ) ^ (j.val + 1) *
            ∑ i : Fin s, (((t.2.2 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1)).natAbs) :=
        Int.natAbs_sub_le _ _
      _ ≤ (q + 1) ^ k * (L + 1) ^ k * s + (q + 1) ^ k * (L + 1) ^ k * s :=
        Nat.add_le_add (natAbs_pow_sum_le j t.2.1) (natAbs_pow_sum_le j t.2.2)
      _ = 2 * ((q + 1) ^ k * (L + 1) ^ k * s) := by ring
  have hsplit : (vkVecK k s N L Ψ q t j).natAbs ≤
      (∑ i : Fin k, ((Ψ j).eval (((t.1.1 i).val + 1 : ℕ) : ℤ) -
        (Ψ j).eval (((t.1.2 i).val + 1 : ℕ) : ℤ))).natAbs +
      ((q : ℤ) ^ (j.val + 1) *
        (∑ i : Fin s, ((((t.2.1 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1) -
                       (((t.2.2 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1)))).natAbs := by
    unfold vkVecK
    exact Int.natAbs_add_le _ _
  calc
    (vkVecK k s N L Ψ q t j).natAbs ≤ _ := hsplit
    _ ≤ 2 * k * c + 2 * ((q + 1) ^ k * (L + 1) ^ k * s) := Nat.add_le_add hz hx

/-- The values of `Ψ` are bounded by the maximal value of the doubled system. -/
private lemma natAbs_eval_le_two {k N : ℕ} (Ψ : Fin k → Polynomial ℤ) (j : Fin k) (z : Fin N) :
    ((Ψ j).eval (((z.val + 1 : ℕ) : ℤ))).natAbs ≤
      ∑ j' : Fin k, ∑ z' : Fin N, ((2 * Ψ j').eval (((z'.val + 1 : ℕ) : ℤ))).natAbs := by
  have h1 : ((2 * Ψ j).eval (((z.val + 1 : ℕ) : ℤ)))
      = 2 * ((Ψ j).eval (((z.val + 1 : ℕ) : ℤ))) := by
    rw [Polynomial.eval_mul]
    simp
  have h0 : ((2 * Ψ j).eval (((z.val + 1 : ℕ) : ℤ))).natAbs
      = 2 * ((Ψ j).eval (((z.val + 1 : ℕ) : ℤ))).natAbs := by
    rw [h1, Int.natAbs_mul]
    norm_num
  have hle : ((Ψ j).eval (((z.val + 1 : ℕ) : ℤ))).natAbs ≤
      ((2 * Ψ j).eval (((z.val + 1 : ℕ) : ℤ))).natAbs := by
    rw [h0]
    omega
  exact le_trans hle (le_trans
    (Finset.single_le_sum (f := fun z' : Fin N =>
      ((2 * Ψ j).eval (((z'.val + 1 : ℕ) : ℤ))).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ z))
    (Finset.single_le_sum (f := fun j' : Fin k =>
      ∑ z' : Fin N, ((2 * Ψ j').eval (((z'.val + 1 : ℕ) : ℤ))).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)))

private lemma natAbs_eval_two_le {k N : ℕ} (Ψ : Fin k → Polynomial ℤ) (j : Fin k) (z : Fin N) :
    ((2 * Ψ j).eval (((z.val + 1 : ℕ) : ℤ))).natAbs ≤
      ∑ j' : Fin k, ∑ z' : Fin N, ((2 * Ψ j').eval (((z'.val + 1 : ℕ) : ℤ))).natAbs := by
  exact le_trans
    (Finset.single_le_sum (f := fun z' : Fin N =>
      ((2 * Ψ j).eval (((z'.val + 1 : ℕ) : ℤ))).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ z))
    (Finset.single_le_sum (f := fun j' : Fin k =>
      ∑ z' : Fin N, ((2 * Ψ j').eval (((z'.val + 1 : ℕ) : ℤ))).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))

/-- Fourier expansion of the character sum over all tuples: the `Ψ`-part and the
`x`-part factor into a `k`-th and an `s`-th power, each paired with its conjugate. -/
private lemma sum_vkVecChar_ambient {k s N L M : ℕ} [NeZero M] (q : ℕ)
    (Ψ : Fin k → Polynomial ℤ) (α : Fin k → ZMod M) :
    ∑ t : ((Fin k → Fin N) × (Fin k → Fin N)) × ((Fin s → Fin L) × (Fin s → Fin L)),
      vkVecChar M α (vkVecK k s N L Ψ q t)
      = (vkPsiSum k N M Ψ α * starRingEnd ℂ (vkPsiSum k N M Ψ α)) ^ k *
        (vkXSum k L M q α * starRingEnd ℂ (vkXSum k L M q α)) ^ s := by
  classical
  -- the system splits into its `Ψ`-part and its `x`-part
  have hK : ∀ (zw : (Fin k → Fin N) × (Fin k → Fin N)) (xy : (Fin s → Fin L) × (Fin s → Fin L)),
      vkVecK k s N L Ψ q (zw, xy)
        = vkVecA k N Ψ zw.1 - vkVecA k N Ψ zw.2 +
          (vkVecC k s L q xy.1 - vkVecC k s L q xy.2) := by
    intro zw xy
    funext j
    simp only [vkVecK, vkVecA, vkVecC, Pi.add_apply, Pi.sub_apply,
      Finset.sum_sub_distrib, mul_sub]
  -- the single-coordinate characters
  have hA : ∀ z : Fin k → Fin N, vkVecChar M α (vkVecA k N Ψ z)
      = ∏ i : Fin k, vkVecChar M α (fun j => (Ψ j).eval (((z i).val + 1 : ℕ) : ℤ)) := by
    intro z
    exact (prod_vkVecChar M α (fun (i : Fin k) (j : Fin k) =>
      (Ψ j).eval (((z i).val + 1 : ℕ) : ℤ))).symm
  have hC : ∀ x : Fin s → Fin L, vkVecChar M α (vkVecC k s L q x)
      = ∏ i : Fin s, vkVecChar M α (fun j => (q : ℤ) ^ (j.val + 1) *
          (((x i).val + 1 : ℕ) : ℤ) ^ (j.val + 1)) := by
    intro x
    have h0 : (fun (j : Fin k) => (q : ℤ) ^ (j.val + 1) *
        ∑ i : Fin s, (((x i).val + 1 : ℕ) : ℤ) ^ (j.val + 1))
        = (fun (j : Fin k) => ∑ i : Fin s, (q : ℤ) ^ (j.val + 1) *
          (((x i).val + 1 : ℕ) : ℤ) ^ (j.val + 1)) := by
      funext j
      rw [Finset.mul_sum]
    unfold vkVecC
    rw [h0]
    exact (prod_vkVecChar M α (fun (i : Fin s) (j : Fin k) => (q : ℤ) ^ (j.val + 1) *
      (((x i).val + 1 : ℕ) : ℤ) ^ (j.val + 1))).symm
  -- the four tuple sums
  have hApow : (∑ z : Fin k → Fin N, vkVecChar M α (vkVecA k N Ψ z))
      = (vkPsiSum k N M Ψ α) ^ k := by
    rw [Finset.sum_congr rfl (fun z _ => hA z)]
    exact sum_prod_pow (fun v : Fin N =>
      vkVecChar M α (fun j => (Ψ j).eval (((v.val + 1 : ℕ) : ℤ))))
  have hCpow : (∑ x : Fin s → Fin L, vkVecChar M α (vkVecC k s L q x))
      = (vkXSum k L M q α) ^ s := by
    rw [Finset.sum_congr rfl (fun x _ => hC x)]
    exact sum_prod_pow (fun v : Fin L =>
      vkVecChar M α (fun j => (q : ℤ) ^ (j.val + 1) *
        (((v.val + 1 : ℕ) : ℤ) ^ (j.val + 1))))
  have hAstar : (∑ w : Fin k → Fin N, starRingEnd ℂ (vkVecChar M α (vkVecA k N Ψ w)))
      = (starRingEnd ℂ (vkPsiSum k N M Ψ α)) ^ k := by
    rw [← map_sum, hApow, map_pow]
  have hCstar : (∑ y : Fin s → Fin L, starRingEnd ℂ (vkVecChar M α (vkVecC k s L q y)))
      = (starRingEnd ℂ (vkXSum k L M q α)) ^ s := by
    rw [← map_sum, hCpow, map_pow]
  -- assemble
  have hsummand : ∀ (zw : (Fin k → Fin N) × (Fin k → Fin N))
      (xy : (Fin s → Fin L) × (Fin s → Fin L)),
      vkVecChar M α (vkVecK k s N L Ψ q (zw, xy))
        = ((vkVecChar M α (vkVecA k N Ψ zw.1) *
            starRingEnd ℂ (vkVecChar M α (vkVecA k N Ψ zw.2))) *
           (vkVecChar M α (vkVecC k s L q xy.1) *
            starRingEnd ℂ (vkVecChar M α (vkVecC k s L q xy.2)))) := by
    intro zw xy
    rw [hK zw xy, vkVecChar_add, vkVecChar_sub, vkVecChar_sub]
  have e0' : (∑ t : ((Fin k → Fin N) × (Fin k → Fin N)) ×
        ((Fin s → Fin L) × (Fin s → Fin L)),
        vkVecChar M α (vkVecK k s N L Ψ q t))
      = ∑ zw : (Fin k → Fin N) × (Fin k → Fin N),
          ∑ xy : (Fin s → Fin L) × (Fin s → Fin L),
            vkVecChar M α (vkVecK k s N L Ψ q (zw, xy)) :=
    Fintype.sum_prod_type' (fun zw xy => vkVecChar M α (vkVecK k s N L Ψ q (zw, xy)))
  have e0 : (∑ zw : (Fin k → Fin N) × (Fin k → Fin N),
          ∑ xy : (Fin s → Fin L) × (Fin s → Fin L),
            vkVecChar M α (vkVecK k s N L Ψ q (zw, xy)))
      = ∑ zw : (Fin k → Fin N) × (Fin k → Fin N),
          ∑ xy : (Fin s → Fin L) × (Fin s → Fin L),
            ((vkVecChar M α (vkVecA k N Ψ zw.1) *
              starRingEnd ℂ (vkVecChar M α (vkVecA k N Ψ zw.2))) *
             (vkVecChar M α (vkVecC k s L q xy.1) *
              starRingEnd ℂ (vkVecChar M α (vkVecC k s L q xy.2)))) := by
    refine Finset.sum_congr rfl fun zw _ => ?_
    refine Finset.sum_congr rfl fun xy _ => ?_
    exact hsummand zw xy
  rw [e0', e0, ← Finset.sum_mul_sum Finset.univ Finset.univ
    (fun zw : (Fin k → Fin N) × (Fin k → Fin N) =>
      vkVecChar M α (vkVecA k N Ψ zw.1) *
        starRingEnd ℂ (vkVecChar M α (vkVecA k N Ψ zw.2)))
    (fun xy : (Fin s → Fin L) × (Fin s → Fin L) =>
      vkVecChar M α (vkVecC k s L q xy.1) *
        starRingEnd ℂ (vkVecChar M α (vkVecC k s L q xy.2)))]
  have e2 : (∑ zw : (Fin k → Fin N) × (Fin k → Fin N),
      vkVecChar M α (vkVecA k N Ψ zw.1) *
        starRingEnd ℂ (vkVecChar M α (vkVecA k N Ψ zw.2)))
      = (∑ z : Fin k → Fin N, vkVecChar M α (vkVecA k N Ψ z)) *
        (∑ w : Fin k → Fin N, starRingEnd ℂ (vkVecChar M α (vkVecA k N Ψ w))) := by
    rw [Fintype.sum_prod_type' (fun (z : Fin k → Fin N) (w : Fin k → Fin N) =>
      vkVecChar M α (vkVecA k N Ψ z) *
        starRingEnd ℂ (vkVecChar M α (vkVecA k N Ψ w))), ← Finset.sum_mul_sum]
  have e3 : (∑ xy : (Fin s → Fin L) × (Fin s → Fin L),
      vkVecChar M α (vkVecC k s L q xy.1) *
        starRingEnd ℂ (vkVecChar M α (vkVecC k s L q xy.2)))
      = (∑ x : Fin s → Fin L, vkVecChar M α (vkVecC k s L q x)) *
        (∑ y : Fin s → Fin L, starRingEnd ℂ (vkVecChar M α (vkVecC k s L q y))) := by
    rw [Fintype.sum_prod_type' (fun (x : Fin s → Fin L) (y : Fin s → Fin L) =>
      vkVecChar M α (vkVecC k s L q x) *
        starRingEnd ℂ (vkVecChar M α (vkVecC k s L q y))), ← Finset.sum_mul_sum]
  rw [e2, e3, hApow, hAstar, hCpow, hCstar, mul_pow, mul_pow]

/-- Fourier identity for the complete system `J_{s,k}(⌊Q⌋₊)`. -/
private lemma fourier_J {s k : ℕ} (Q : ℝ) (M : ℕ) [NeZero M] (q : ℕ) (hq : 1 ≤ q)
    (hbound : ∀ (xy : (Fin s → Fin ⌊Q⌋₊) × (Fin s → Fin ⌊Q⌋₊)) (j : Fin k),
      (vkVecX k s ⌊Q⌋₊ q xy j).natAbs < M) :
    (M : ℂ) ^ k * (VKCompleteCount s k ⌊Q⌋₊ : ℂ) =
      ∑ α : Fin k → ZMod M,
        (vkXSum k ⌊Q⌋₊ M q α * starRingEnd ℂ (vkXSum k ⌊Q⌋₊ M q α)) ^ s := by
  classical
  have hcard : VKCompleteCount s k ⌊Q⌋₊ =
      (Finset.univ.filter (fun xy : (Fin s → Fin ⌊Q⌋₊) × (Fin s → Fin ⌊Q⌋₊) =>
        ∀ j : Fin k, vkVecX k s ⌊Q⌋₊ q xy j = 0)).card := by
    unfold VKCompleteCount
    rw [Fintype.card_subtype]
    congr 1
    ext xy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h j
      have hcast : (∑ i : Fin s, (((xy.1 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1)) =
          (∑ i : Fin s, (((xy.2 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1)) := by
        exact_mod_cast h j
      simp only [vkVecX]
      rw [Finset.sum_sub_distrib, hcast, sub_self, mul_zero]
    · intro h j
      have hpow : ((q : ℤ) ^ (j.val + 1)) ≠ 0 := by
        exact pow_ne_zero _ (by exact_mod_cast (show (q : ℤ) ≠ 0 from by omega))
      have hsub := (mul_eq_zero.mp (h j)).resolve_left hpow
      simp only [vkVecX] at hsub
      rw [Finset.sum_sub_distrib] at hsub
      exact_mod_cast (sub_eq_zero.mp hsub)
  rw [hcard, card_filter_eq_sum_vkVecChar M Finset.univ (vkVecX k s ⌊Q⌋₊ q)
    (fun xy _ j => hbound xy j)]
  refine Finset.sum_congr rfl fun α _ => ?_
  have hC : ∀ x : Fin s → Fin ⌊Q⌋₊, vkVecChar M α (vkVecC k s ⌊Q⌋₊ q x)
      = ∏ i : Fin s, vkVecChar M α (fun j => (q : ℤ) ^ (j.val + 1) *
          (((x i).val + 1 : ℕ) : ℤ) ^ (j.val + 1)) := by
    intro x
    have h0 : (fun (j : Fin k) => (q : ℤ) ^ (j.val + 1) *
        ∑ i : Fin s, (((x i).val + 1 : ℕ) : ℤ) ^ (j.val + 1))
        = (fun (j : Fin k) => ∑ i : Fin s, (q : ℤ) ^ (j.val + 1) *
          (((x i).val + 1 : ℕ) : ℤ) ^ (j.val + 1)) := by
      funext j
      rw [Finset.mul_sum]
    unfold vkVecC
    rw [h0]
    exact (prod_vkVecChar M α (fun (i : Fin s) (j : Fin k) => (q : ℤ) ^ (j.val + 1) *
      (((x i).val + 1 : ℕ) : ℤ) ^ (j.val + 1))).symm
  have hCpow : (∑ x : Fin s → Fin ⌊Q⌋₊, vkVecChar M α (vkVecC k s ⌊Q⌋₊ q x))
      = (vkXSum k ⌊Q⌋₊ M q α) ^ s := by
    rw [Finset.sum_congr rfl (fun x _ => hC x)]
    exact sum_prod_pow (fun v : Fin ⌊Q⌋₊ =>
      vkVecChar M α (fun j => (q : ℤ) ^ (j.val + 1) *
        (((v.val + 1 : ℕ) : ℤ) ^ (j.val + 1))))
  have hCstar : (∑ y : Fin s → Fin ⌊Q⌋₊,
      starRingEnd ℂ (vkVecChar M α (vkVecC k s ⌊Q⌋₊ q y)))
      = (starRingEnd ℂ (vkXSum k ⌊Q⌋₊ M q α)) ^ s := by
    rw [← map_sum, hCpow, map_pow]
  have e0' : (∑ xy : (Fin s → Fin ⌊Q⌋₊) × (Fin s → Fin ⌊Q⌋₊),
        vkVecChar M α (vkVecX k s ⌊Q⌋₊ q xy))
      = ∑ x : Fin s → Fin ⌊Q⌋₊, ∑ y : Fin s → Fin ⌊Q⌋₊,
          vkVecChar M α (vkVecX k s ⌊Q⌋₊ q (x, y)) :=
    Fintype.sum_prod_type' (fun x y => vkVecChar M α (vkVecX k s ⌊Q⌋₊ q (x, y)))
  have e1 : (∑ x : Fin s → Fin ⌊Q⌋₊, ∑ y : Fin s → Fin ⌊Q⌋₊,
          vkVecChar M α (vkVecX k s ⌊Q⌋₊ q (x, y)))
      = (∑ x : Fin s → Fin ⌊Q⌋₊, vkVecChar M α (vkVecC k s ⌊Q⌋₊ q x)) *
        (∑ y : Fin s → Fin ⌊Q⌋₊,
          starRingEnd ℂ (vkVecChar M α (vkVecC k s ⌊Q⌋₊ q y))) := by
    have h2 : (∑ x : Fin s → Fin ⌊Q⌋₊, ∑ y : Fin s → Fin ⌊Q⌋₊,
          vkVecChar M α (vkVecX k s ⌊Q⌋₊ q (x, y)))
        = ∑ x : Fin s → Fin ⌊Q⌋₊, ∑ y : Fin s → Fin ⌊Q⌋₊,
            (vkVecChar M α (vkVecC k s ⌊Q⌋₊ q x) *
              starRingEnd ℂ (vkVecChar M α (vkVecC k s ⌊Q⌋₊ q y))) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      refine Finset.sum_congr rfl fun y _ => ?_
      have h1 : vkVecX k s ⌊Q⌋₊ q (x, y)
          = vkVecC k s ⌊Q⌋₊ q x - vkVecC k s ⌊Q⌋₊ q y := by
        funext jj
        simp only [vkVecX, vkVecC, Pi.sub_apply, Finset.sum_sub_distrib, mul_sub]
      rw [h1, vkVecChar_sub]
    rw [h2, ← Finset.sum_mul_sum]
  rw [e0', e1, hCpow, hCstar, mul_pow]

/-- Fourier identity for the solutions with two coincident `z`-coordinates: the
coincident pair contributes the character of the doubled frequency. -/
private lemma fourier_diag {k s : ℕ} (P Q : ℝ) (M : ℕ) [NeZero M] (q : ℕ)
    (Ψ : Fin k → Polynomial ℤ) (i j : Fin k) (hij : i ≠ j)
    (hbound : ∀ (t : ((Fin k → Fin ⌊P⌋₊) × (Fin k → Fin ⌊P⌋₊)) ×
        ((Fin s → Fin ⌊Q⌋₊) × (Fin s → Fin ⌊Q⌋₊))) (jj : Fin k),
      (vkVecK k s ⌊P⌋₊ ⌊Q⌋₊ Ψ q t jj).natAbs < M) :
    (M : ℂ) ^ k * ((Finset.univ.filter (fun t : ((Fin k → Fin ⌊P⌋₊) × (Fin k → Fin ⌊P⌋₊)) ×
        ((Fin s → Fin ⌊Q⌋₊) × (Fin s → Fin ⌊Q⌋₊)) =>
          VKCountKCond k s ⌊P⌋₊ ⌊Q⌋₊ Ψ q t ∧ t.1.1 i = t.1.1 j)).card : ℂ)
      = ∑ α : Fin k → ZMod M,
          (vkPsiSum k ⌊P⌋₊ M Ψ α) ^ (k - 2) *
          (vkPsiSum k ⌊P⌋₊ M Ψ (fun l => 2 * α l)) *
          (starRingEnd ℂ (vkPsiSum k ⌊P⌋₊ M Ψ α)) ^ k *
          (vkXSum k ⌊Q⌋₊ M q α * starRingEnd ℂ (vkXSum k ⌊Q⌋₊ M q α)) ^ s := by
  classical
  -- the constrained set as a product
  have hS : (Finset.univ.filter (fun t : ((Fin k → Fin ⌊P⌋₊) × (Fin k → Fin ⌊P⌋₊)) ×
        ((Fin s → Fin ⌊Q⌋₊) × (Fin s → Fin ⌊Q⌋₊)) => t.1.1 i = t.1.1 j))
      = (Finset.univ.filter (fun zw : (Fin k → Fin ⌊P⌋₊) × (Fin k → Fin ⌊P⌋₊) =>
          zw.1 i = zw.1 j)) ×ˢ
        (Finset.univ : Finset ((Fin s → Fin ⌊Q⌋₊) × (Fin s → Fin ⌊Q⌋₊))) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
  have hcard : ((Finset.univ.filter (fun t : ((Fin k → Fin ⌊P⌋₊) × (Fin k → Fin ⌊P⌋₊)) ×
        ((Fin s → Fin ⌊Q⌋₊) × (Fin s → Fin ⌊Q⌋₊)) =>
          VKCountKCond k s ⌊P⌋₊ ⌊Q⌋₊ Ψ q t ∧ t.1.1 i = t.1.1 j)).card : ℂ)
      = ((Finset.univ.filter (fun t : ((Fin k → Fin ⌊P⌋₊) × (Fin k → Fin ⌊P⌋₊)) ×
          ((Fin s → Fin ⌊Q⌋₊) × (Fin s → Fin ⌊Q⌋₊)) => t.1.1 i = t.1.1 j)).filter
          (fun t => ∀ jj : Fin k, vkVecK k s ⌊P⌋₊ ⌊Q⌋₊ Ψ q t jj = 0)).card := by
    have hset : (Finset.univ.filter (fun t : ((Fin k → Fin ⌊P⌋₊) × (Fin k → Fin ⌊P⌋₊)) ×
          ((Fin s → Fin ⌊Q⌋₊) × (Fin s → Fin ⌊Q⌋₊)) =>
            VKCountKCond k s ⌊P⌋₊ ⌊Q⌋₊ Ψ q t ∧ t.1.1 i = t.1.1 j))
        = (Finset.univ.filter (fun t : ((Fin k → Fin ⌊P⌋₊) × (Fin k → Fin ⌊P⌋₊)) ×
            ((Fin s → Fin ⌊Q⌋₊) × (Fin s → Fin ⌊Q⌋₊)) => t.1.1 i = t.1.1 j)).filter
            (fun t => ∀ jj : Fin k, vkVecK k s ⌊P⌋₊ ⌊Q⌋₊ Ψ q t jj = 0) := by
      rw [Finset.filter_filter]
      refine Finset.ext fun t => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
    rw [hset]
  rw [hcard, card_filter_eq_sum_vkVecChar M _ (vkVecK k s ⌊P⌋₊ ⌊Q⌋₊ Ψ q)
    (fun t _ jj => hbound t jj)]
  refine Finset.sum_congr rfl fun α _ => ?_
  -- the single-coordinate characters
  have hK : ∀ (zw : (Fin k → Fin ⌊P⌋₊) × (Fin k → Fin ⌊P⌋₊))
      (xy : (Fin s → Fin ⌊Q⌋₊) × (Fin s → Fin ⌊Q⌋₊)),
      vkVecK k s ⌊P⌋₊ ⌊Q⌋₊ Ψ q (zw, xy)
        = vkVecA k ⌊P⌋₊ Ψ zw.1 - vkVecA k ⌊P⌋₊ Ψ zw.2 +
          (vkVecC k s ⌊Q⌋₊ q xy.1 - vkVecC k s ⌊Q⌋₊ q xy.2) := by
    intro zw xy
    funext jj
    simp only [vkVecK, vkVecA, vkVecC, Pi.add_apply, Pi.sub_apply,
      Finset.sum_sub_distrib, mul_sub]
  have hsummand : ∀ (zw : (Fin k → Fin ⌊P⌋₊) × (Fin k → Fin ⌊P⌋₊))
      (xy : (Fin s → Fin ⌊Q⌋₊) × (Fin s → Fin ⌊Q⌋₊)),
      vkVecChar M α (vkVecK k s ⌊P⌋₊ ⌊Q⌋₊ Ψ q (zw, xy))
        = ((vkVecChar M α (vkVecA k ⌊P⌋₊ Ψ zw.1) *
            starRingEnd ℂ (vkVecChar M α (vkVecA k ⌊P⌋₊ Ψ zw.2))) *
           (vkVecChar M α (vkVecC k s ⌊Q⌋₊ q xy.1) *
            starRingEnd ℂ (vkVecChar M α (vkVecC k s ⌊Q⌋₊ q xy.2)))) := by
    intro zw xy
    rw [hK zw xy, vkVecChar_add, vkVecChar_sub, vkVecChar_sub]
  have hA : ∀ z : Fin k → Fin ⌊P⌋₊, vkVecChar M α (vkVecA k ⌊P⌋₊ Ψ z)
      = ∏ l : Fin k, vkVecChar M α (fun jj => (Ψ jj).eval (((z l).val + 1 : ℕ) : ℤ)) := by
    intro z
    exact (prod_vkVecChar M α (fun (l : Fin k) (jj : Fin k) =>
      (Ψ jj).eval (((z l).val + 1 : ℕ) : ℤ))).symm
  have hC : ∀ x : Fin s → Fin ⌊Q⌋₊, vkVecChar M α (vkVecC k s ⌊Q⌋₊ q x)
      = ∏ i : Fin s, vkVecChar M α (fun jj => (q : ℤ) ^ (jj.val + 1) *
          (((x i).val + 1 : ℕ) : ℤ) ^ (jj.val + 1)) := by
    intro x
    have h0 : (fun (jj : Fin k) => (q : ℤ) ^ (jj.val + 1) *
        ∑ i : Fin s, (((x i).val + 1 : ℕ) : ℤ) ^ (jj.val + 1))
        = (fun (jj : Fin k) => ∑ i : Fin s, (q : ℤ) ^ (jj.val + 1) *
          (((x i).val + 1 : ℕ) : ℤ) ^ (jj.val + 1)) := by
      funext jj
      rw [Finset.mul_sum]
    unfold vkVecC
    rw [h0]
    exact (prod_vkVecChar M α (fun (i : Fin s) (jj : Fin k) => (q : ℤ) ^ (jj.val + 1) *
      (((x i).val + 1 : ℕ) : ℤ) ^ (jj.val + 1))).symm
  have hCpow : (∑ x : Fin s → Fin ⌊Q⌋₊, vkVecChar M α (vkVecC k s ⌊Q⌋₊ q x))
      = (vkXSum k ⌊Q⌋₊ M q α) ^ s := by
    rw [Finset.sum_congr rfl (fun x _ => hC x)]
    exact sum_prod_pow (fun v : Fin ⌊Q⌋₊ =>
      vkVecChar M α (fun jj => (q : ℤ) ^ (jj.val + 1) *
        (((v.val + 1 : ℕ) : ℤ) ^ (jj.val + 1))))
  have hCstar : (∑ y : Fin s → Fin ⌊Q⌋₊,
      starRingEnd ℂ (vkVecChar M α (vkVecC k s ⌊Q⌋₊ q y)))
      = (starRingEnd ℂ (vkXSum k ⌊Q⌋₊ M q α)) ^ s := by
    rw [← map_sum, hCpow, map_pow]
  have hApow : (∑ z : Fin k → Fin ⌊P⌋₊, vkVecChar M α (vkVecA k ⌊P⌋₊ Ψ z))
      = (vkPsiSum k ⌊P⌋₊ M Ψ α) ^ k := by
    rw [Finset.sum_congr rfl (fun z _ => hA z)]
    exact sum_prod_pow (fun v : Fin ⌊P⌋₊ =>
      vkVecChar M α (fun jj => (Ψ jj).eval (((v.val + 1 : ℕ) : ℤ))))
  have hAstar : (∑ w : Fin k → Fin ⌊P⌋₊,
      starRingEnd ℂ (vkVecChar M α (vkVecA k ⌊P⌋₊ Ψ w)))
      = (starRingEnd ℂ (vkPsiSum k ⌊P⌋₊ M Ψ α)) ^ k := by
    rw [← map_sum, hApow, map_pow]
  -- the doubled frequency
  have htwo : vkPsiSum k ⌊P⌋₊ M Ψ (fun l => 2 * α l)
      = ∑ v : Fin ⌊P⌋₊,
          (vkVecChar M α (fun jj => (Ψ jj).eval (((v.val + 1 : ℕ) : ℤ)))) ^ 2 := by
    unfold vkPsiSum
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold vkVecChar
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun jj _ => ?_
    rw [mul_assoc]
    exact vkChar_nat_mul M 2 _
  -- the constrained `z`-sum
  have hconstr : (∑ z ∈ Finset.univ.filter (fun z : Fin k → Fin ⌊P⌋₊ => z i = z j),
        vkVecChar M α (vkVecA k ⌊P⌋₊ Ψ z))
      = (vkPsiSum k ⌊P⌋₊ M Ψ (fun l => 2 * α l)) * (vkPsiSum k ⌊P⌋₊ M Ψ α) ^ (k - 2) := by
    rw [Finset.sum_congr rfl (fun z _ => hA z),
      constrained_prod i j hij
        (fun v : Fin ⌊P⌋₊ => vkVecChar M α (fun jj => (Ψ jj).eval (((v.val + 1 : ℕ) : ℤ))))]
    have hconv : (∑ v : Fin ⌊P⌋₊,
        (vkVecChar M α (fun jj => (Ψ jj).eval (((v.val + 1 : ℕ) : ℤ)))) *
        (vkVecChar M α (fun jj => (Ψ jj).eval (((v.val + 1 : ℕ) : ℤ)))))
        = ∑ v : Fin ⌊P⌋₊,
            (vkVecChar M α (fun jj => (Ψ jj).eval (((v.val + 1 : ℕ) : ℤ)))) ^ 2 := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [pow_two]
    have hGpow : (∑ v : Fin ⌊P⌋₊,
        vkVecChar M α (fun jj => (Ψ jj).eval (((v.val + 1 : ℕ) : ℤ))))
        = vkPsiSum k ⌊P⌋₊ M Ψ α := rfl
    rw [hconv, ← htwo, hGpow]
  -- assemble
  have e0 : (∑ t ∈ Finset.univ.filter (fun t : ((Fin k → Fin ⌊P⌋₊) × (Fin k → Fin ⌊P⌋₊)) ×
        ((Fin s → Fin ⌊Q⌋₊) × (Fin s → Fin ⌊Q⌋₊)) => t.1.1 i = t.1.1 j),
        vkVecChar M α (vkVecK k s ⌊P⌋₊ ⌊Q⌋₊ Ψ q t))
      = ∑ zw ∈ Finset.univ.filter (fun zw : (Fin k → Fin ⌊P⌋₊) × (Fin k → Fin ⌊P⌋₊) =>
            zw.1 i = zw.1 j),
          ∑ xy : (Fin s → Fin ⌊Q⌋₊) × (Fin s → Fin ⌊Q⌋₊),
            vkVecChar M α (vkVecK k s ⌊P⌋₊ ⌊Q⌋₊ Ψ q (zw, xy)) := by
    rw [hS]
    exact Finset.sum_product' _ _ (fun zw xy =>
      vkVecChar M α (vkVecK k s ⌊P⌋₊ ⌊Q⌋₊ Ψ q (zw, xy)))
  have e1 : (∑ zw ∈ Finset.univ.filter (fun zw : (Fin k → Fin ⌊P⌋₊) × (Fin k → Fin ⌊P⌋₊) =>
            zw.1 i = zw.1 j),
          ∑ xy : (Fin s → Fin ⌊Q⌋₊) × (Fin s → Fin ⌊Q⌋₊),
            vkVecChar M α (vkVecK k s ⌊P⌋₊ ⌊Q⌋₊ Ψ q (zw, xy)))
      = (∑ zw ∈ Finset.univ.filter (fun zw : (Fin k → Fin ⌊P⌋₊) × (Fin k → Fin ⌊P⌋₊) =>
            zw.1 i = zw.1 j),
          (vkVecChar M α (vkVecA k ⌊P⌋₊ Ψ zw.1) *
            starRingEnd ℂ (vkVecChar M α (vkVecA k ⌊P⌋₊ Ψ zw.2)))) *
        (∑ xy : (Fin s → Fin ⌊Q⌋₊) × (Fin s → Fin ⌊Q⌋₊),
          (vkVecChar M α (vkVecC k s ⌊Q⌋₊ q xy.1) *
            starRingEnd ℂ (vkVecChar M α (vkVecC k s ⌊Q⌋₊ q xy.2)))) := by
    have h2 : ∀ zw : (Fin k → Fin ⌊P⌋₊) × (Fin k → Fin ⌊P⌋₊),
        (∑ xy : (Fin s → Fin ⌊Q⌋₊) × (Fin s → Fin ⌊Q⌋₊),
            vkVecChar M α (vkVecK k s ⌊P⌋₊ ⌊Q⌋₊ Ψ q (zw, xy)))
        = (vkVecChar M α (vkVecA k ⌊P⌋₊ Ψ zw.1) *
            starRingEnd ℂ (vkVecChar M α (vkVecA k ⌊P⌋₊ Ψ zw.2))) *
          (∑ xy : (Fin s → Fin ⌊Q⌋₊) × (Fin s → Fin ⌊Q⌋₊),
            (vkVecChar M α (vkVecC k s ⌊Q⌋₊ q xy.1) *
              starRingEnd ℂ (vkVecChar M α (vkVecC k s ⌊Q⌋₊ q xy.2)))) := by
      intro zw
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun xy _ => ?_
      rw [hsummand zw xy]
    rw [Finset.sum_congr rfl (fun zw _ => h2 zw), Finset.sum_mul]
  have e2 : (∑ zw ∈ Finset.univ.filter (fun zw : (Fin k → Fin ⌊P⌋₊) × (Fin k → Fin ⌊P⌋₊) =>
            zw.1 i = zw.1 j),
          (vkVecChar M α (vkVecA k ⌊P⌋₊ Ψ zw.1) *
            starRingEnd ℂ (vkVecChar M α (vkVecA k ⌊P⌋₊ Ψ zw.2))))
      = (vkPsiSum k ⌊P⌋₊ M Ψ (fun l => 2 * α l)) * (vkPsiSum k ⌊P⌋₊ M Ψ α) ^ (k - 2) *
        (starRingEnd ℂ (vkPsiSum k ⌊P⌋₊ M Ψ α)) ^ k := by
    have h3 : (Finset.univ.filter (fun zw : (Fin k → Fin ⌊P⌋₊) × (Fin k → Fin ⌊P⌋₊) =>
          zw.1 i = zw.1 j))
        = (Finset.univ.filter (fun z : Fin k → Fin ⌊P⌋₊ => z i = z j)) ×ˢ
          (Finset.univ : Finset (Fin k → Fin ⌊P⌋₊)) := by
      ext zw
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
    rw [h3]
    rw [Finset.sum_product' _ _ (fun z w =>
      vkVecChar M α (vkVecA k ⌊P⌋₊ Ψ z) *
        starRingEnd ℂ (vkVecChar M α (vkVecA k ⌊P⌋₊ Ψ w)))]
    rw [← Finset.sum_mul_sum, hconstr, hAstar]
  have e3 : (∑ xy : (Fin s → Fin ⌊Q⌋₊) × (Fin s → Fin ⌊Q⌋₊),
          (vkVecChar M α (vkVecC k s ⌊Q⌋₊ q xy.1) *
            starRingEnd ℂ (vkVecChar M α (vkVecC k s ⌊Q⌋₊ q xy.2))))
      = (vkXSum k ⌊Q⌋₊ M q α * starRingEnd ℂ (vkXSum k ⌊Q⌋₊ M q α)) ^ s := by
    rw [Fintype.sum_prod_type' (fun x y =>
      vkVecChar M α (vkVecC k s ⌊Q⌋₊ q x) *
        starRingEnd ℂ (vkVecChar M α (vkVecC k s ⌊Q⌋₊ q y)))]
    rw [← Finset.sum_mul_sum, hCpow, hCstar, mul_pow]
  rw [e0, e1, e2, e3]
  ring

/-- Fourier identity for `K_s(P,Q;Ψ;q)`. -/
private lemma fourier_K {k s : ℕ} (P Q : ℝ) (M : ℕ) [NeZero M] (q : ℕ)
    (Ψ : Fin k → Polynomial ℤ)
    (hbound : ∀ (t : ((Fin k → Fin ⌊P⌋₊) × (Fin k → Fin ⌊P⌋₊)) ×
        ((Fin s → Fin ⌊Q⌋₊) × (Fin s → Fin ⌊Q⌋₊))) (j : Fin k),
      (vkVecK k s ⌊P⌋₊ ⌊Q⌋₊ Ψ q t j).natAbs < M) :
    (M : ℂ) ^ k * (VKCountK k s P Q Ψ q : ℂ) =
      ∑ α : Fin k → ZMod M,
        (vkPsiSum k ⌊P⌋₊ M Ψ α * starRingEnd ℂ (vkPsiSum k ⌊P⌋₊ M Ψ α)) ^ k *
        (vkXSum k ⌊Q⌋₊ M q α * starRingEnd ℂ (vkXSum k ⌊Q⌋₊ M q α)) ^ s := by
  classical
  have hcard : VKCountK k s P Q Ψ q =
      (Finset.univ.filter (fun t : ((Fin k → Fin ⌊P⌋₊) × (Fin k → Fin ⌊P⌋₊)) ×
        ((Fin s → Fin ⌊Q⌋₊) × (Fin s → Fin ⌊Q⌋₊)) =>
          ∀ j : Fin k, vkVecK k s ⌊P⌋₊ ⌊Q⌋₊ Ψ q t j = 0)).card := by
    unfold VKCountK
    rw [Fintype.card_subtype]
    congr 1
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Iff.rfl
  rw [hcard, card_filter_eq_sum_vkVecChar M Finset.univ (vkVecK k s ⌊P⌋₊ ⌊Q⌋₊ Ψ q)
    (fun t _ j => hbound t j)]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [sum_vkVecChar_ambient q Ψ α]
/-- Doubling the polynomials `Ψ` amounts to doubling the frequency `α`. -/
private lemma vkPsiSum_double (k N M : ℕ) (Ψ : Fin k → Polynomial ℤ)
    (α : Fin k → ZMod M) :
    vkPsiSum k N M (fun l => 2 * Ψ l) α = vkPsiSum k N M Ψ (fun l => 2 * α l) := by
  unfold vkPsiSum
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold vkVecChar
  refine Finset.prod_congr rfl fun j _ => ?_
  dsimp only
  have h1 : ((2 * Ψ j).eval (((v.val + 1 : ℕ) : ℤ)) : ℤ)
      = 2 * ((Ψ j).eval (((v.val + 1 : ℕ) : ℤ)) : ℤ) := by
    rw [Polynomial.eval_mul]
    simp
  rw [h1]
  refine congrArg (vkChar M) ?_
  push_cast
  ring

/-- The form of the three-factor Hölder inequality used in the proof of Lemma 3.2. -/
private lemma holder3' {ι : Type*} (s : Finset ι) (k : ℕ) (hk : 2 ≤ k)
    (a d B : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) (hd : ∀ i ∈ s, 0 ≤ d i)
    (hB : ∀ i ∈ s, 0 ≤ B i) :
    ∑ i ∈ s, a i ^ (k - 1) * d i * B i ≤
      (∑ i ∈ s, a i ^ k * B i) ^ (((k - 1 : ℕ) : ℝ) / (k : ℝ)) *
      (∑ i ∈ s, d i ^ (2 * k) * B i) ^ (1 / (2 * (k : ℝ))) *
      (∑ i ∈ s, B i) ^ (1 / (2 * (k : ℝ))) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hw1 : ((k - 1 : ℕ) : ℝ) / (k : ℝ) = ((k : ℝ) - 1) / (k : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ k)]
    ring
  set w1 : ℝ := ((k - 1 : ℕ) : ℝ) / (k : ℝ) with hw1def
  set w2 : ℝ := 1 / (2 * (k : ℝ)) with hw2def
  have hw1pos : 0 < w1 := div_pos (by exact_mod_cast Nat.sub_pos_of_lt (by omega)) hkpos
  have hw2pos : 0 < w2 := by positivity
  have hw : w1 + 2 * w2 = 1 := by
    simp only [w1, w2]
    field_simp
    ring
  have hpt : ∀ i ∈ s, (a i ^ k * B i) ^ w1 * ((d i ^ (2 * k) * B i) ^ w2 * B i ^ w2)
      = a i ^ (k - 1) * d i * B i := by
    intro i hi
    have hka : 0 ≤ a i ^ k := pow_nonneg (ha i hi) _
    have hkd : 0 ≤ d i ^ (2 * k) := pow_nonneg (hd i hi) _
    have hkB : 0 ≤ B i := hB i hi
    have e1 : (a i ^ k * B i) ^ w1 = (a i ^ k) ^ w1 * B i ^ w1 := Real.mul_rpow hka hkB
    have e2 : (a i ^ k) ^ w1 = a i ^ ((k : ℝ) * w1) := by
      rw [← Real.rpow_natCast (a i) k, ← Real.rpow_mul (ha i hi)]
    have e3 : (k : ℝ) * w1 = ((k - 1 : ℕ) : ℝ) := by
      simp only [w1]; field_simp
    have e4 : (d i ^ (2 * k) * B i) ^ w2 = (d i ^ (2 * k)) ^ w2 * B i ^ w2 :=
      Real.mul_rpow hkd hkB
    have e5 : (d i ^ (2 * k)) ^ w2 = d i ^ (2 * (k : ℝ) * w2) := by
      have h0 : (d i ^ (2 * k)) = d i ^ (((2 * k : ℕ) : ℝ)) :=
        (Real.rpow_natCast (x := d i) (n := 2 * k)).symm
      have h1 : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
      rw [h0, h1, ← Real.rpow_mul (hd i hi)]
    have e6 : 2 * (k : ℝ) * w2 = 1 := by
      simp only [w2]; field_simp
    have e7 : B i ^ w1 * (B i ^ w2 * B i ^ w2) = B i := by
      by_cases h0 : B i = 0
      · simp [h0, Real.zero_rpow hw1pos.ne', Real.zero_rpow hw2pos.ne']
      · have hpos : 0 < B i := lt_of_le_of_ne hkB (Ne.symm h0)
        rw [← Real.rpow_add hpos, ← Real.rpow_add hpos]
        have : w1 + (w2 + w2) = 1 := by linarith [hw]
        rw [this, Real.rpow_one]
    calc
      (a i ^ k * B i) ^ w1 * ((d i ^ (2 * k) * B i) ^ w2 * B i ^ w2)
          = ((a i ^ k) ^ w1 * B i ^ w1) * (((d i ^ (2 * k)) ^ w2 * B i ^ w2) * B i ^ w2) := by
            rw [e1, e4]
      _ = ((a i ^ ((k : ℝ) * w1)) * B i ^ w1) *
            ((d i ^ (2 * (k : ℝ) * w2) * B i ^ w2) * B i ^ w2) := by rw [e2, e5]
      _ = (a i ^ ((k - 1 : ℕ) : ℝ) * B i ^ w1) * ((d i ^ (1 : ℝ) * B i ^ w2) * B i ^ w2) := by
            rw [e3, e6]
      _ = a i ^ (k - 1) * d i * B i := by
            have h1 : a i ^ ((k - 1 : ℕ) : ℝ) = a i ^ (k - 1 : ℕ) :=
              Real.rpow_natCast (a i) (k - 1)
            rw [h1, Real.rpow_one (d i)]
            calc
              a i ^ (k - 1) * B i ^ w1 * (d i * B i ^ w2 * B i ^ w2)
                  = a i ^ (k - 1) * (d i * (B i ^ w1 * (B i ^ w2 * B i ^ w2))) := by ring
              _ = a i ^ (k - 1) * (d i * B i) := by rw [e7]
              _ = a i ^ (k - 1) * d i * B i := by ring
  have h := holder3 s w1 w2 (fun i => a i ^ k * B i) (fun i => d i ^ (2 * k) * B i) B
    hw1pos hw2pos hw
    (fun i hi => mul_nonneg (pow_nonneg (ha i hi) _) (hB i hi))
    (fun i hi => mul_nonneg (pow_nonneg (hd i hi) _) (hB i hi)) hB
  refine le_trans ?_ h
  refine Finset.sum_le_sum fun i hi => ?_
  show a i ^ (k - 1) * d i * B i ≤
    (a i ^ k * B i) ^ w1 * (d i ^ (2 * k) * B i) ^ w2 * B i ^ w2
  exact le_of_eq (by rw [← hpt i hi]; ring)

/-- Ford Lemma 3.2, step 1: for a maximizer `Ψ` in `W`, the class `S_2` is
strictly smaller than `S_1`, hence `K_s(P,Q;Ψ;q) ≤ 2 S_1`. -/
def VKCollisionBoundStatement : Prop :=
  ∀ (k s d : ℕ) (P Q : ℝ) (T : ℤ) (Ψ : Fin k → Polynomial ℤ) (q : ℕ),
    4 ≤ k → 1 ≤ s → 1 ≤ q → (1 : ℝ) ≤ Q →
    4 * (k : ℝ) ^ 4 < (⌊P⌋₊ : ℝ) →
    VKPolyType k d T Ψ →
    (∀ Ψ' : Fin k → Polynomial ℤ, VKPolyType k d T Ψ' →
      VKCountK k s P Q Ψ' q ≤ VKCountK k s P Q Ψ q) →
    VKCountK k s P Q Ψ q ≤ 2 * VKDistinctCount k s P Q Ψ q

theorem vk_lemma32_collision_bound : VKCollisionBoundStatement := by
  intro k s d P Q T Ψ q hk4 hs hq hQ hP hΨ hmax
  classical
  have hk2 : 2 ≤ k := by omega
  have hk1 : 1 ≤ k := by omega
  set N := ⌊P⌋₊ with hNdef
  set L := ⌊Q⌋₊ with hLdef
  set M := vkModulus k s N L q Ψ with hMdef
  have hMpos : 0 < M := vkModulus_pos k s N L q Ψ
  haveI : NeZero M := ⟨hMpos.ne'⟩
  set Ψ2 : Fin k → Polynomial ℤ := fun l => 2 * Ψ l with hΨ2def
  have hΨ2 : VKPolyType k d T Ψ2 := (vk_lemma32_defs).2.1 k d T Ψ hΨ
  have hb1 : ∀ (t : ((Fin k → Fin N) × (Fin k → Fin N)) ×
      ((Fin s → Fin L) × (Fin s → Fin L))) (j : Fin k),
      (vkVecK k s N L Ψ q t j).natAbs < M := by
    intro t j
    have h := natAbs_vec_le_of (q := q) Ψ t j (natAbs_eval_le_two Ψ)
    rw [hMdef]
    unfold vkModulus
    omega
  have hb2 : ∀ (t : ((Fin k → Fin N) × (Fin k → Fin N)) ×
      ((Fin s → Fin L) × (Fin s → Fin L))) (j : Fin k),
      (vkVecK k s N L Ψ2 q t j).natAbs < M := by
    intro t j
    have h := natAbs_vec_le_of (q := q) Ψ2 t j (natAbs_eval_two_le Ψ)
    rw [hMdef]
    unfold vkModulus
    omega
  have hbX : ∀ (xy : (Fin s → Fin L) × (Fin s → Fin L)) (j : Fin k),
      (vkVecX k s L q xy j).natAbs < M := by
    intro xy j
    have h1 := natAbs_pow_sum_le (k := k) (s := s) (L := L) (q := q) j xy.1
    have h2 := natAbs_pow_sum_le (k := k) (s := s) (L := L) (q := q) j xy.2
    have h3 : (vkVecX k s L q xy j).natAbs ≤
        ((q : ℤ) ^ (j.val + 1) *
          ∑ i : Fin s, (((xy.1 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1)).natAbs +
        ((q : ℤ) ^ (j.val + 1) *
          ∑ i : Fin s, (((xy.2 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1)).natAbs := by
      unfold vkVecX
      rw [Finset.sum_sub_distrib, mul_sub]
      exact Int.natAbs_sub_le _ _
    rw [hMdef]
    unfold vkModulus
    omega
  -- the Fourier identities, in real form
  have e1 : ∀ α : Fin k → ZMod M,
      (((‖vkPsiSum k N M Ψ α‖ ^ 2) ^ k * (‖vkXSum k L M q α‖ ^ 2) ^ s : ℝ) : ℂ)
      = (vkPsiSum k N M Ψ α * starRingEnd ℂ (vkPsiSum k N M Ψ α)) ^ k *
        (vkXSum k L M q α * starRingEnd ℂ (vkXSum k L M q α)) ^ s := by
    intro α
    have ea : ((‖vkPsiSum k N M Ψ α‖ ^ 2 : ℝ) : ℂ)
        = vkPsiSum k N M Ψ α * starRingEnd ℂ (vkPsiSum k N M Ψ α) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have eb : ((‖vkXSum k L M q α‖ ^ 2 : ℝ) : ℂ)
        = vkXSum k L M q α * starRingEnd ℂ (vkXSum k L M q α) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [Complex.ofReal_mul, Complex.ofReal_pow (‖vkPsiSum k N M Ψ α‖ ^ 2) k,
      Complex.ofReal_pow (‖vkXSum k L M q α‖ ^ 2) s, ea, eb]
  have e2 : ∀ α : Fin k → ZMod M,
      (((‖vkPsiSum k N M Ψ2 α‖ ^ 2) ^ k * (‖vkXSum k L M q α‖ ^ 2) ^ s : ℝ) : ℂ)
      = (vkPsiSum k N M Ψ2 α * starRingEnd ℂ (vkPsiSum k N M Ψ2 α)) ^ k *
        (vkXSum k L M q α * starRingEnd ℂ (vkXSum k L M q α)) ^ s := by
    intro α
    have ea : ((‖vkPsiSum k N M Ψ2 α‖ ^ 2 : ℝ) : ℂ)
        = vkPsiSum k N M Ψ2 α * starRingEnd ℂ (vkPsiSum k N M Ψ2 α) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have eb : ((‖vkXSum k L M q α‖ ^ 2 : ℝ) : ℂ)
        = vkXSum k L M q α * starRingEnd ℂ (vkXSum k L M q α) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [Complex.ofReal_mul, Complex.ofReal_pow (‖vkPsiSum k N M Ψ2 α‖ ^ 2) k,
      Complex.ofReal_pow (‖vkXSum k L M q α‖ ^ 2) s, ea, eb]
  have e3 : ∀ α : Fin k → ZMod M,
      (((‖vkXSum k L M q α‖ ^ 2) ^ s : ℝ) : ℂ)
      = (vkXSum k L M q α * starRingEnd ℂ (vkXSum k L M q α)) ^ s := by
    intro α
    have eb : ((‖vkXSum k L M q α‖ ^ 2 : ℝ) : ℂ)
        = vkXSum k L M q α * starRingEnd ℂ (vkXSum k L M q α) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [Complex.ofReal_pow, eb]
  have hKr : Complex.ofReal ((M : ℝ) ^ k * (VKCountK k s P Q Ψ q : ℝ))
      = Complex.ofReal (∑ α : Fin k → ZMod M,
          ((‖vkPsiSum k N M Ψ α‖ ^ 2) ^ k * (‖vkXSum k L M q α‖ ^ 2) ^ s)) := by
    have hcast : Complex.ofReal ((M : ℝ) ^ k * (VKCountK k s P Q Ψ q : ℝ))
        = (M : ℂ) ^ k * (VKCountK k s P Q Ψ q : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_natCast]
    have h := fourier_K P Q M q Ψ hb1
    rw [Complex.ofReal_sum, hcast, h]
    exact Finset.sum_congr rfl fun α _ => (e1 α).symm
  have hK2r : Complex.ofReal ((M : ℝ) ^ k * (VKCountK k s P Q Ψ2 q : ℝ))
      = Complex.ofReal (∑ α : Fin k → ZMod M,
          ((‖vkPsiSum k N M Ψ2 α‖ ^ 2) ^ k * (‖vkXSum k L M q α‖ ^ 2) ^ s)) := by
    have hcast : Complex.ofReal ((M : ℝ) ^ k * (VKCountK k s P Q Ψ2 q : ℝ))
        = (M : ℂ) ^ k * (VKCountK k s P Q Ψ2 q : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_natCast]
    have h := fourier_K P Q M q Ψ2 hb2
    rw [Complex.ofReal_sum, hcast, h]
    exact Finset.sum_congr rfl fun α _ => (e2 α).symm
  have hJr : Complex.ofReal ((M : ℝ) ^ k * (VKCompleteCount s k L : ℝ))
      = Complex.ofReal (∑ α : Fin k → ZMod M, ((‖vkXSum k L M q α‖ ^ 2) ^ s)) := by
    have hcast : Complex.ofReal ((M : ℝ) ^ k * (VKCompleteCount s k L : ℝ))
        = (M : ℂ) ^ k * (VKCompleteCount s k L : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_natCast]
    have h := fourier_J Q M q (by omega) hbX
    rw [Complex.ofReal_sum, hcast, h]
    exact Finset.sum_congr rfl fun α _ => (e3 α).symm
  -- the real forms of the three identities
  have hKr' : (M : ℝ) ^ k * (VKCountK k s P Q Ψ q : ℝ) =
      ∑ α : Fin k → ZMod M,
        ((‖vkPsiSum k N M Ψ α‖ ^ 2) ^ k * (‖vkXSum k L M q α‖ ^ 2) ^ s) :=
    Complex.ofReal_injective hKr
  have hK2r' : (M : ℝ) ^ k * (VKCountK k s P Q Ψ2 q : ℝ) =
      ∑ α : Fin k → ZMod M,
        ((‖vkPsiSum k N M Ψ2 α‖ ^ 2) ^ k * (‖vkXSum k L M q α‖ ^ 2) ^ s) :=
    Complex.ofReal_injective hK2r
  have hJr' : (M : ℝ) ^ k * (VKCompleteCount s k L : ℝ) =
      ∑ α : Fin k → ZMod M, ((‖vkXSum k L M q α‖ ^ 2) ^ s) :=
    Complex.ofReal_injective hJr
  -- Hölder
  have hholder := holder3' Finset.univ k hk2
    (fun α : Fin k → ZMod M => (‖vkPsiSum k N M Ψ α‖ ^ 2))
    (fun α : Fin k → ZMod M => ‖vkPsiSum k N M Ψ2 α‖)
    (fun α : Fin k → ZMod M => (‖vkXSum k L M q α‖ ^ 2) ^ s)
    (fun _ _ => sq_nonneg _) (fun _ _ => norm_nonneg _)
    (fun _ _ => pow_nonneg (sq_nonneg _) _)
  have hsum2 : (∑ α : Fin k → ZMod M,
      (‖vkPsiSum k N M Ψ2 α‖ ^ (2 * k)) * ((‖vkXSum k L M q α‖ ^ 2) ^ s))
      = ∑ α : Fin k → ZMod M,
          ((‖vkPsiSum k N M Ψ2 α‖ ^ 2) ^ k * (‖vkXSum k L M q α‖ ^ 2) ^ s) := by
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [pow_mul]
  rw [hsum2, ← hKr', ← hK2r', ← hJr'] at hholder
  -- the diagonal classes
  have hDiag : ∀ (i j : Fin k), i ≠ j →
      (M : ℝ) ^ k * ((Finset.univ.filter (fun t : ((Fin k → Fin N) × (Fin k → Fin N)) ×
        ((Fin s → Fin L) × (Fin s → Fin L)) =>
          VKCountKCond k s N L Ψ q t ∧ t.1.1 i = t.1.1 j)).card : ℝ) ≤
      ∑ α : Fin k → ZMod M,
        ((‖vkPsiSum k N M Ψ α‖ ^ 2) ^ (k - 1) * ‖vkPsiSum k N M Ψ2 α‖ *
          (‖vkXSum k L M q α‖ ^ 2) ^ s) := by
    intro i j hij
    have hC := fourier_diag P Q M q Ψ i j hij hb1
    have h2 : ∀ α : Fin k → ZMod M,
        ‖(vkPsiSum k N M Ψ α) ^ (k - 2) * vkPsiSum k N M Ψ (fun l => 2 * α l) *
          (starRingEnd ℂ (vkPsiSum k N M Ψ α)) ^ k *
          (vkXSum k L M q α * starRingEnd ℂ (vkXSum k L M q α)) ^ s‖ =
        ((‖vkPsiSum k N M Ψ α‖ ^ 2) ^ (k - 1) * ‖vkPsiSum k N M Ψ2 α‖ *
          (‖vkXSum k L M q α‖ ^ 2) ^ s) := by
      intro α
      rw [← vkPsiSum_double k N M Ψ α, ← hΨ2def]
      have hXn : ‖(vkXSum k L M q α * starRingEnd ℂ (vkXSum k L M q α)) ^ s‖
          = (‖vkXSum k L M q α‖ ^ 2) ^ s := by
        rw [norm_pow, norm_mul, RCLike.norm_conj, ← pow_two]
      have e1 : ((‖vkPsiSum k N M Ψ α‖ ^ 2) ^ (k - 1))
          = ‖vkPsiSum k N M Ψ α‖ ^ ((k - 2) + k) := by
        rw [← pow_mul]
        congr 1
        omega
      calc
        ‖(vkPsiSum k N M Ψ α) ^ (k - 2) * vkPsiSum k N M Ψ2 α *
            (starRingEnd ℂ (vkPsiSum k N M Ψ α)) ^ k *
            (vkXSum k L M q α * starRingEnd ℂ (vkXSum k L M q α)) ^ s‖
            = (‖(vkPsiSum k N M Ψ α) ^ (k - 2)‖ * ‖vkPsiSum k N M Ψ2 α‖ *
                ‖(starRingEnd ℂ (vkPsiSum k N M Ψ α)) ^ k‖) *
              ‖(vkXSum k L M q α * starRingEnd ℂ (vkXSum k L M q α)) ^ s‖ := by
              simp only [norm_mul]
        _ = ((‖vkPsiSum k N M Ψ α‖ ^ (k - 2) * ‖vkPsiSum k N M Ψ2 α‖ *
                ‖vkPsiSum k N M Ψ α‖ ^ k) * (‖vkXSum k L M q α‖ ^ 2) ^ s) := by
              rw [norm_pow, norm_pow, RCLike.norm_conj, hXn]
        _ = _ := by
              rw [e1, pow_add]
              ring
    have h1 : ‖((M : ℂ) ^ k * ((Finset.univ.filter (fun t : ((Fin k → Fin N) ×
        (Fin k → Fin N)) × ((Fin s → Fin L) × (Fin s → Fin L)) =>
          VKCountKCond k s N L Ψ q t ∧ t.1.1 i = t.1.1 j)).card : ℂ))‖ ≤
        ∑ α : Fin k → ZMod M,
          ((‖vkPsiSum k N M Ψ α‖ ^ 2) ^ (k - 1) * ‖vkPsiSum k N M Ψ2 α‖ *
            (‖vkXSum k L M q α‖ ^ 2) ^ s) := by
      rw [hC]
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun α _ => le_of_eq (h2 α))
    have h3 : ‖((M : ℂ) ^ k * ((Finset.univ.filter (fun t : ((Fin k → Fin N) ×
        (Fin k → Fin N)) × ((Fin s → Fin L) × (Fin s → Fin L)) =>
          VKCountKCond k s N L Ψ q t ∧ t.1.1 i = t.1.1 j)).card : ℂ))‖
        = (M : ℝ) ^ k * ((Finset.univ.filter (fun t : ((Fin k → Fin N) ×
          (Fin k → Fin N)) × ((Fin s → Fin L) × (Fin s → Fin L)) =>
            VKCountKCond k s N L Ψ q t ∧ t.1.1 i = t.1.1 j)).card : ℝ) := by
      rw [norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
    rw [← h3]
    exact h1
  -- the symmetric class (coinciding `w`-coordinates) has the same cardinality
  have hswap : ∀ (i j : Fin k),
      ((Finset.univ.filter (fun t : ((Fin k → Fin N) × (Fin k → Fin N)) ×
        ((Fin s → Fin L) × (Fin s → Fin L)) =>
          VKCountKCond k s N L Ψ q t ∧ t.1.2 i = t.1.2 j)).card : ℕ) =
      ((Finset.univ.filter (fun t : ((Fin k → Fin N) × (Fin k → Fin N)) ×
        ((Fin s → Fin L) × (Fin s → Fin L)) =>
          VKCountKCond k s N L Ψ q t ∧ t.1.1 i = t.1.1 j)).card : ℕ) := by
    intro i j
    have hcond : ∀ (t : ((Fin k → Fin N) × (Fin k → Fin N)) ×
        ((Fin s → Fin L) × (Fin s → Fin L))),
        VKCountKCond k s N L Ψ q t →
        VKCountKCond k s N L Ψ q ((t.1.2, t.1.1), (t.2.2, t.2.1)) := by
      intro t ht jj
      have h := ht jj
      simp only [VKCountKCond, Finset.sum_sub_distrib] at h ⊢
      linear_combination (-1 : ℤ) * h
    refine Finset.card_bij (fun t _ => ((t.1.2, t.1.1), (t.2.2, t.2.1))) ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact ⟨hcond t ht.1, ht.2⟩
    · intro t1 _ t2 _ h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      apply Prod.ext
      · apply Prod.ext
        · exact congrArg Prod.snd h1
        · exact congrArg Prod.fst h1
      · apply Prod.ext
        · exact congrArg Prod.snd h2
        · exact congrArg Prod.fst h2
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      refine ⟨((t.1.2, t.1.1), (t.2.2, t.2.1)), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hcond t ht.1, ht.2⟩
      · rfl
  -- the collision class is a union over the pairs of coordinates
  have hS2 : (VKCollisionCount k s P Q Ψ q : ℝ) ≤
      ∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2),
        (((Finset.univ.filter (fun t : ((Fin k → Fin N) × (Fin k → Fin N)) ×
            ((Fin s → Fin L) × (Fin s → Fin L)) =>
          VKCountKCond k s N L Ψ q t ∧ t.1.1 p.1 = t.1.1 p.2)).card : ℝ) +
        ((Finset.univ.filter (fun t : ((Fin k → Fin N) × (Fin k → Fin N)) ×
            ((Fin s → Fin L) × (Fin s → Fin L)) =>
          VKCountKCond k s N L Ψ q t ∧ t.1.2 p.1 = t.1.2 p.2)).card : ℝ)) := by
    have hsub : (Finset.univ.filter (fun t : ((Fin k → Fin N) × (Fin k → Fin N)) ×
          ((Fin s → Fin L) × (Fin s → Fin L)) =>
          VKCountKCond k s N L Ψ q t ∧
            (¬ Function.Injective t.1.1 ∨ ¬ Function.Injective t.1.2)))
        ⊆ (Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2)).biUnion
          (fun p => (Finset.univ.filter (fun t : ((Fin k → Fin N) × (Fin k → Fin N)) ×
              ((Fin s → Fin L) × (Fin s → Fin L)) =>
              VKCountKCond k s N L Ψ q t ∧ t.1.1 p.1 = t.1.1 p.2)) ∪
            (Finset.univ.filter (fun t : ((Fin k → Fin N) × (Fin k → Fin N)) ×
              ((Fin s → Fin L) × (Fin s → Fin L)) =>
              VKCountKCond k s N L Ψ q t ∧ t.1.2 p.1 = t.1.2 p.2))) := by
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      have hcond := ht.1
      have hkey : ∀ (f : Fin k → Fin N), ¬ Function.Injective f →
          ∃ p : Fin k × Fin k, p.1 < p.2 ∧ f p.1 = f p.2 := by
        intro f hf
        obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.mp hf
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ⟨(a, b), hlt, hab⟩
        · exact ⟨(b, a), hgt, hab.symm⟩
      refine Finset.mem_biUnion.mpr ?_
      rcases ht.2 with hz | hw
      · obtain ⟨p, hpltp, hfp⟩ := hkey _ hz
        exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpltp⟩,
          Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hcond, hfp⟩⟩)⟩
      · obtain ⟨p, hpltp, hfp⟩ := hkey _ hw
        exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpltp⟩,
          Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hcond, hfp⟩⟩)⟩
    have hcard : VKCollisionCount k s P Q Ψ q =
        (Finset.univ.filter (fun t : ((Fin k → Fin N) × (Fin k → Fin N)) ×
          ((Fin s → Fin L) × (Fin s → Fin L)) =>
          VKCountKCond k s N L Ψ q t ∧
            (¬ Function.Injective t.1.1 ∨ ¬ Function.Injective t.1.2))).card := by
      unfold VKCollisionCount
      rw [Fintype.card_subtype]
    have hle : VKCollisionCount k s P Q Ψ q ≤
        ∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2),
          ((Finset.univ.filter (fun t : ((Fin k → Fin N) × (Fin k → Fin N)) ×
            ((Fin s → Fin L) × (Fin s → Fin L)) =>
            VKCountKCond k s N L Ψ q t ∧ t.1.1 p.1 = t.1.1 p.2)).card +
            (Finset.univ.filter (fun t : ((Fin k → Fin N) × (Fin k → Fin N)) ×
            ((Fin s → Fin L) × (Fin s → Fin L)) =>
            VKCountKCond k s N L Ψ q t ∧ t.1.2 p.1 = t.1.2 p.2)).card) := by
      rw [hcard]
      refine le_trans (Finset.card_le_card hsub) ?_
      refine le_trans Finset.card_biUnion_le ?_
      exact Finset.sum_le_sum fun p _ => Finset.card_union_le _ _
    exact_mod_cast hle
  -- combine everything
  by_contra hcon
  have hKpos : 0 < (VKCountK k s P Q Ψ q : ℝ) := by
    have h1 : 2 * VKDistinctCount k s P Q Ψ q < VKCountK k s P Q Ψ q := not_le.mp hcon
    exact_mod_cast Nat.zero_lt_of_lt h1
  have hKle : (VKCountK k s P Q Ψ q : ℝ) ≤ 2 * (VKCollisionCount k s P Q Ψ q : ℝ) := by
    have hpart : VKDistinctCount k s P Q Ψ q + VKCollisionCount k s P Q Ψ q =
        VKCountK k s P Q Ψ q := (vk_lemma32_defs).1 k s P Q Ψ q
    have h1 : 2 * VKDistinctCount k s P Q Ψ q < VKCountK k s P Q Ψ q := not_le.mp hcon
    have h4 : VKCountK k s P Q Ψ q ≤ 2 * VKCollisionCount k s P Q Ψ q := by omega
    exact_mod_cast h4
  have hK2le : (VKCountK k s P Q Ψ2 q : ℝ) ≤ (VKCountK k s P Q Ψ q : ℝ) := by
    exact_mod_cast hmax Ψ2 hΨ2
  have hMrpos : 0 < (M : ℝ) := by exact_mod_cast hMpos
  have hMrle : 0 ≤ (M : ℝ) := hMrpos.le
  have hK0 : 0 ≤ (VKCountK k s P Q Ψ q : ℝ) := Nat.cast_nonneg _
  have hJ0 : 0 ≤ (VKCompleteCount s k L : ℝ) := Nat.cast_nonneg _
  have hK20 : 0 ≤ (VKCountK k s P Q Ψ2 q : ℝ) := Nat.cast_nonneg _
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  set w1 : ℝ := ((k - 1 : ℕ) : ℝ) / (k : ℝ) with hw1d
  set w2 : ℝ := 1 / (2 * (k : ℝ)) with hw2d
  have hw1 : w1 + 2 * w2 = 1 := by
    simp only [w1, w2]
    field_simp
    ring
  have hw1pos : 0 < w1 := by
    dsimp [w1]
    exact div_pos (by exact_mod_cast Nat.sub_pos_of_lt (by omega)) hkR
  have hw2pos : 0 < w2 := by
    dsimp [w2]
    exact div_pos (by norm_num) (by linarith)
  set A : ℝ := 2 * ((k * k : ℕ) : ℝ) with hAdef
  have hA0 : 0 ≤ A := by rw [hAdef]; positivity
  have hAeq : A = 2 * (k : ℝ) ^ 2 := by rw [hAdef, Nat.cast_mul]; ring
  have hpow : ∀ (X : ℝ) (w : ℝ), 0 ≤ X →
      ((M : ℝ) ^ k * X) ^ w = (M : ℝ) ^ ((k : ℝ) * w) * X ^ w := by
    intro X w hX
    rw [Real.mul_rpow (pow_nonneg hMrle k) hX]
    have h0 : ((M : ℝ) ^ k) ^ w = (M : ℝ) ^ ((k : ℝ) * w) := by
      have h1 : ((M : ℝ) ^ k : ℝ) = (M : ℝ) ^ ((k : ℕ) : ℝ) :=
        (Real.rpow_natCast (x := (M : ℝ)) (n := k)).symm
      rw [h1, ← Real.rpow_mul hMrle]
    rw [h0]
  have hprod : ((M : ℝ) ^ k * (VKCountK k s P Q Ψ q : ℝ)) ^ w1 *
      ((M : ℝ) ^ k * (VKCountK k s P Q Ψ2 q : ℝ)) ^ w2 *
      ((M : ℝ) ^ k * (VKCompleteCount s k L : ℝ)) ^ w2
      = (M : ℝ) ^ k *
        ((VKCountK k s P Q Ψ q : ℝ) ^ w1 *
          (VKCountK k s P Q Ψ2 q : ℝ) ^ w2 *
          (VKCompleteCount s k L : ℝ) ^ w2) := by
    rw [hpow _ _ hK0, hpow _ _ hK20, hpow _ _ hJ0]
    have e1 : (M : ℝ) ^ ((k : ℝ) * w1) * ((M : ℝ) ^ ((k : ℝ) * w2) *
        (M : ℝ) ^ ((k : ℝ) * w2)) = (M : ℝ) ^ k := by
      rw [← Real.rpow_add hMrpos, ← Real.rpow_add hMrpos]
      have he : (k : ℝ) * w1 + ((k : ℝ) * w2 + (k : ℝ) * w2) = (k : ℝ) := by
        have h2 : (k : ℝ) * w1 + ((k : ℝ) * w2 + (k : ℝ) * w2) = (k : ℝ) * (w1 + 2 * w2) := by
          ring
        rw [h2, hw1, mul_one]
      rw [he]
      exact Real.rpow_natCast (x := (M : ℝ)) (n := k)
    calc
      ((M : ℝ) ^ ((k : ℝ) * w1) * (VKCountK k s P Q Ψ q : ℝ) ^ w1) *
          ((M : ℝ) ^ ((k : ℝ) * w2) * (VKCountK k s P Q Ψ2 q : ℝ) ^ w2) *
          ((M : ℝ) ^ ((k : ℝ) * w2) * (VKCompleteCount s k L : ℝ) ^ w2)
          = ((M : ℝ) ^ ((k : ℝ) * w1) *
              ((M : ℝ) ^ ((k : ℝ) * w2) * (M : ℝ) ^ ((k : ℝ) * w2))) *
              ((VKCountK k s P Q Ψ q : ℝ) ^ w1 *
                ((VKCountK k s P Q Ψ2 q : ℝ) ^ w2 *
                  (VKCompleteCount s k L : ℝ) ^ w2)) := by
            ring
      _ = (M : ℝ) ^ k *
            ((VKCountK k s P Q Ψ q : ℝ) ^ w1 *
              ((VKCountK k s P Q Ψ2 q : ℝ) ^ w2 *
                (VKCompleteCount s k L : ℝ) ^ w2)) := by rw [e1]
      _ = (M : ℝ) ^ k *
            ((VKCountK k s P Q Ψ q : ℝ) ^ w1 *
              (VKCountK k s P Q Ψ2 q : ℝ) ^ w2 *
              (VKCompleteCount s k L : ℝ) ^ w2) := by ring
  -- the number of pairs (the two symmetric classes give the factor two)
  have hcardpair : 2 * (Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2)).card ≤ k * k := by
    classical
    have hST : (Finset.univ.filter (fun p : Fin k × Fin k => p.2 < p.1)).card =
        (Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2)).card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp
      · intro p1 _ p2 _ h
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        exact Prod.ext h2 h1
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        refine ⟨(q.2, q.1), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hq
        · rfl
    have hdisj : Disjoint (Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2))
        (Finset.univ.filter (fun p : Fin k × Fin k => p.2 < p.1)) := by
      refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      exact absurd (lt_trans hp1 hp2) (lt_irrefl _)
    have hsub : (Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2)) ∪
        (Finset.univ.filter (fun p : Fin k × Fin k => p.2 < p.1)) ⊆
        (Finset.univ : Finset (Fin k × Fin k)) :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    calc
      2 * (Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2)).card
          = (Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2)).card +
              (Finset.univ.filter (fun p : Fin k × Fin k => p.2 < p.1)).card := by omega
      _ = ((Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2)) ∪
              (Finset.univ.filter (fun p : Fin k × Fin k => p.2 < p.1))).card :=
            (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (Finset.univ : Finset (Fin k × Fin k)).card := Finset.card_le_card hsub
      _ = k * k := by simp
  -- each diagonal class is bounded by the Hölder product
  have hpairbound : ∀ p ∈ Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2),
      (M : ℝ) ^ k *
        (((Finset.univ.filter (fun t : ((Fin k → Fin N) × (Fin k → Fin N)) ×
            ((Fin s → Fin L) × (Fin s → Fin L)) =>
            VKCountKCond k s N L Ψ q t ∧ t.1.1 p.1 = t.1.1 p.2)).card : ℝ) +
          ((Finset.univ.filter (fun t : ((Fin k → Fin N) × (Fin k → Fin N)) ×
            ((Fin s → Fin L) × (Fin s → Fin L)) =>
            VKCountKCond k s N L Ψ q t ∧ t.1.2 p.1 = t.1.2 p.2)).card : ℝ))
      ≤ 2 * ((M : ℝ) ^ k * (VKCountK k s P Q Ψ q : ℝ)) ^ w1 *
          ((M : ℝ) ^ k * (VKCountK k s P Q Ψ2 q : ℝ)) ^ w2 *
          ((M : ℝ) ^ k * (VKCompleteCount s k L : ℝ)) ^ w2 := by
    intro p hp
    have h1 : p.1 ≠ p.2 := by
      have := (Finset.mem_filter.mp hp).2
      exact fun h => (by simp [h] : ¬(p.1 < p.2)) this
    have hz := hDiag p.1 p.2 h1
    have hw : (M : ℝ) ^ k *
        ((Finset.univ.filter (fun t : ((Fin k → Fin N) × (Fin k → Fin N)) ×
          ((Fin s → Fin L) × (Fin s → Fin L)) =>
          VKCountKCond k s N L Ψ q t ∧ t.1.2 p.1 = t.1.2 p.2)).card : ℝ) ≤
        ∑ α : Fin k → ZMod M,
          ((‖vkPsiSum k N M Ψ α‖ ^ 2) ^ (k - 1) * ‖vkPsiSum k N M Ψ2 α‖ *
            (‖vkXSum k L M q α‖ ^ 2) ^ s) := by
      have h2 := hswap p.1 p.2
      have h3 : ((Finset.univ.filter (fun t : ((Fin k → Fin N) × (Fin k → Fin N)) ×
          ((Fin s → Fin L) × (Fin s → Fin L)) =>
          VKCountKCond k s N L Ψ q t ∧ t.1.2 p.1 = t.1.2 p.2)).card : ℝ) =
          ((Finset.univ.filter (fun t : ((Fin k → Fin N) × (Fin k → Fin N)) ×
          ((Fin s → Fin L) × (Fin s → Fin L)) =>
          VKCountKCond k s N L Ψ q t ∧ t.1.1 p.1 = t.1.1 p.2)).card : ℝ) := by
        exact_mod_cast h2
      rw [h3]
      exact hz
    calc
      (M : ℝ) ^ k *
          (((Finset.univ.filter (fun t : ((Fin k → Fin N) × (Fin k → Fin N)) ×
            ((Fin s → Fin L) × (Fin s → Fin L)) =>
            VKCountKCond k s N L Ψ q t ∧ t.1.1 p.1 = t.1.1 p.2)).card : ℝ) +
          ((Finset.univ.filter (fun t : ((Fin k → Fin N) × (Fin k → Fin N)) ×
            ((Fin s → Fin L) × (Fin s → Fin L)) =>
            VKCountKCond k s N L Ψ q t ∧ t.1.2 p.1 = t.1.2 p.2)).card : ℝ))
          = ((M : ℝ) ^ k *
            ((Finset.univ.filter (fun t : ((Fin k → Fin N) × (Fin k → Fin N)) ×
              ((Fin s → Fin L) × (Fin s → Fin L)) =>
              VKCountKCond k s N L Ψ q t ∧ t.1.1 p.1 = t.1.1 p.2)).card : ℝ)) +
            ((M : ℝ) ^ k *
            ((Finset.univ.filter (fun t : ((Fin k → Fin N) × (Fin k → Fin N)) ×
              ((Fin s → Fin L) × (Fin s → Fin L)) =>
              VKCountKCond k s N L Ψ q t ∧ t.1.2 p.1 = t.1.2 p.2)).card : ℝ)) := by ring
      _ ≤ _ := add_le_add hz hw
      _ ≤ 2 * ((M : ℝ) ^ k * (VKCountK k s P Q Ψ q : ℝ)) ^ w1 *
            ((M : ℝ) ^ k * (VKCountK k s P Q Ψ2 q : ℝ)) ^ w2 *
            ((M : ℝ) ^ k * (VKCompleteCount s k L : ℝ)) ^ w2 := by
            have hh : (∑ α : Fin k → ZMod M,
                ((‖vkPsiSum k N M Ψ α‖ ^ 2) ^ (k - 1) * ‖vkPsiSum k N M Ψ2 α‖ *
                  (‖vkXSum k L M q α‖ ^ 2) ^ s)) ≤
                ((M : ℝ) ^ k * (VKCountK k s P Q Ψ q : ℝ)) ^ w1 *
                ((M : ℝ) ^ k * (VKCountK k s P Q Ψ2 q : ℝ)) ^ w2 *
                ((M : ℝ) ^ k * (VKCompleteCount s k L : ℝ)) ^ w2 := hholder
            linarith
  -- sum over the pairs
  -- sum over the pairs
  have hsumle : (M : ℝ) ^ k * (VKCollisionCount k s P Q Ψ q : ℝ) ≤
      ((k * k : ℕ) : ℝ) * ((((M : ℝ) ^ k * (VKCountK k s P Q Ψ q : ℝ)) ^ w1 *
            ((M : ℝ) ^ k * (VKCountK k s P Q Ψ2 q : ℝ)) ^ w2 *
            ((M : ℝ) ^ k * (VKCompleteCount s k L : ℝ)) ^ w2)) := by
    have h1 : (M : ℝ) ^ k * (VKCollisionCount k s P Q Ψ q : ℝ) ≤
        ∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2),
          ((M : ℝ) ^ k * (((Finset.univ.filter (fun t : ((Fin k → Fin N) × (Fin k → Fin N)) ×
                  ((Fin s → Fin L) × (Fin s → Fin L)) =>
                  VKCountKCond k s N L Ψ q t ∧ t.1.1 p.1 = t.1.1 p.2)).card : ℝ) +
                ((Finset.univ.filter (fun t : ((Fin k → Fin N) × (Fin k → Fin N)) ×
                  ((Fin s → Fin L) × (Fin s → Fin L)) =>
                  VKCountKCond k s N L Ψ q t ∧ t.1.2 p.1 = t.1.2 p.2)).card : ℝ))) := by
      have h2 := mul_le_mul_of_nonneg_left hS2 (pow_nonneg hMrle k)
      calc
        (M : ℝ) ^ k * (VKCollisionCount k s P Q Ψ q : ℝ)
            ≤ (M : ℝ) ^ k *
              ∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2),
                (((Finset.univ.filter (fun t : ((Fin k → Fin N) × (Fin k → Fin N)) ×
                  ((Fin s → Fin L) × (Fin s → Fin L)) =>
                  VKCountKCond k s N L Ψ q t ∧ t.1.1 p.1 = t.1.1 p.2)).card : ℝ) +
                ((Finset.univ.filter (fun t : ((Fin k → Fin N) × (Fin k → Fin N)) ×
                  ((Fin s → Fin L) × (Fin s → Fin L)) =>
                  VKCountKCond k s N L Ψ q t ∧ t.1.2 p.1 = t.1.2 p.2)).card : ℝ)) := h2
        _ = ∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2),
              ((M : ℝ) ^ k * (((Finset.univ.filter (fun t : ((Fin k → Fin N) × (Fin k → Fin N)) ×
                  ((Fin s → Fin L) × (Fin s → Fin L)) =>
                  VKCountKCond k s N L Ψ q t ∧ t.1.1 p.1 = t.1.1 p.2)).card : ℝ) +
                ((Finset.univ.filter (fun t : ((Fin k → Fin N) × (Fin k → Fin N)) ×
                  ((Fin s → Fin L) × (Fin s → Fin L)) =>
                  VKCountKCond k s N L Ψ q t ∧ t.1.2 p.1 = t.1.2 p.2)).card : ℝ))) :=
          Finset.mul_sum _ _ _
    calc
      (M : ℝ) ^ k * (VKCollisionCount k s P Q Ψ q : ℝ)
          ≤ ∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2),
            ((M : ℝ) ^ k * (((Finset.univ.filter (fun t : ((Fin k → Fin N) × (Fin k → Fin N)) ×
                  ((Fin s → Fin L) × (Fin s → Fin L)) =>
                  VKCountKCond k s N L Ψ q t ∧ t.1.1 p.1 = t.1.1 p.2)).card : ℝ) +
                ((Finset.univ.filter (fun t : ((Fin k → Fin N) × (Fin k → Fin N)) ×
                  ((Fin s → Fin L) × (Fin s → Fin L)) =>
                  VKCountKCond k s N L Ψ q t ∧ t.1.2 p.1 = t.1.2 p.2)).card : ℝ))) := h1
      _ ≤ ∑ _p ∈ Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2),
          (2 * ((M : ℝ) ^ k * (VKCountK k s P Q Ψ q : ℝ)) ^ w1 *
            ((M : ℝ) ^ k * (VKCountK k s P Q Ψ2 q : ℝ)) ^ w2 *
            ((M : ℝ) ^ k * (VKCompleteCount s k L : ℝ)) ^ w2) :=
        Finset.sum_le_sum hpairbound
      _ = ((Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2)).card : ℝ) *
          (2 * ((M : ℝ) ^ k * (VKCountK k s P Q Ψ q : ℝ)) ^ w1 *
            ((M : ℝ) ^ k * (VKCountK k s P Q Ψ2 q : ℝ)) ^ w2 *
            ((M : ℝ) ^ k * (VKCompleteCount s k L : ℝ)) ^ w2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = (2 * ((Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2)).card : ℝ)) * (((M : ℝ) ^ k * (VKCountK k s P Q Ψ q : ℝ)) ^ w1 *
            ((M : ℝ) ^ k * (VKCountK k s P Q Ψ2 q : ℝ)) ^ w2 *
            ((M : ℝ) ^ k * (VKCompleteCount s k L : ℝ)) ^ w2) := by
            ring
      _ ≤ ((k * k : ℕ) : ℝ) * ((((M : ℝ) ^ k * (VKCountK k s P Q Ψ q : ℝ)) ^ w1 *
            ((M : ℝ) ^ k * (VKCountK k s P Q Ψ2 q : ℝ)) ^ w2 *
            ((M : ℝ) ^ k * (VKCompleteCount s k L : ℝ)) ^ w2)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast hcardpair
  -- conclude
  have hfinal : (VKCountK k s P Q Ψ q : ℝ) ≤
      A * ((VKCountK k s P Q Ψ q : ℝ) ^ w1 *
        (VKCountK k s P Q Ψ2 q : ℝ) ^ w2 *
        (VKCompleteCount s k L : ℝ) ^ w2) := by
    have hMk : 0 < (M : ℝ) ^ k := pow_pos hMrpos k
    have h1 : (M : ℝ) ^ k * (VKCountK k s P Q Ψ q : ℝ) ≤
        2 * (((k * k : ℕ) : ℝ) * ((((M : ℝ) ^ k * (VKCountK k s P Q Ψ q : ℝ)) ^ w1 *
            ((M : ℝ) ^ k * (VKCountK k s P Q Ψ2 q : ℝ)) ^ w2 *
            ((M : ℝ) ^ k * (VKCompleteCount s k L : ℝ)) ^ w2))) := by
      calc
        (M : ℝ) ^ k * (VKCountK k s P Q Ψ q : ℝ)
            ≤ (M : ℝ) ^ k * (2 * (VKCollisionCount k s P Q Ψ q : ℝ)) :=
              mul_le_mul_of_nonneg_left hKle hMk.le
        _ = 2 * ((M : ℝ) ^ k * (VKCollisionCount k s P Q Ψ q : ℝ)) := by ring
        _ ≤ 2 * (((k * k : ℕ) : ℝ) * ((((M : ℝ) ^ k * (VKCountK k s P Q Ψ q : ℝ)) ^ w1 *
            ((M : ℝ) ^ k * (VKCountK k s P Q Ψ2 q : ℝ)) ^ w2 *
            ((M : ℝ) ^ k * (VKCompleteCount s k L : ℝ)) ^ w2))) :=
              mul_le_mul_of_nonneg_left hsumle (by norm_num)
    rw [hprod] at h1
    have h2 : (M : ℝ) ^ k * (VKCountK k s P Q Ψ q : ℝ) ≤
        (M : ℝ) ^ k * (A * ((VKCountK k s P Q Ψ q : ℝ) ^ w1 *
          (VKCountK k s P Q Ψ2 q : ℝ) ^ w2 *
          (VKCompleteCount s k L : ℝ) ^ w2)) := by
      calc
        (M : ℝ) ^ k * (VKCountK k s P Q Ψ q : ℝ)
            ≤ 2 * (((k * k : ℕ) : ℝ) * ((M : ℝ) ^ k *
              ((VKCountK k s P Q Ψ q : ℝ) ^ w1 *
                (VKCountK k s P Q Ψ2 q : ℝ) ^ w2 *
                (VKCompleteCount s k L : ℝ) ^ w2))) := h1
        _ = (M : ℝ) ^ k * (A * ((VKCountK k s P Q Ψ q : ℝ) ^ w1 *
              (VKCountK k s P Q Ψ2 q : ℝ) ^ w2 *
              (VKCompleteCount s k L : ℝ) ^ w2)) := by
              rw [hAdef]
              ring
    exact (mul_le_mul_left hMk).mp h2
  -- monotonicity in the second factor
  have hfinal2 : (VKCountK k s P Q Ψ q : ℝ) ≤
      A * ((VKCountK k s P Q Ψ q : ℝ) ^ (w1 + w2) *
        (VKCompleteCount s k L : ℝ) ^ w2) := by
    have hmono : (VKCountK k s P Q Ψ2 q : ℝ) ^ w2 ≤ (VKCountK k s P Q Ψ q : ℝ) ^ w2 :=
      Real.rpow_le_rpow hK20 hK2le hw2pos.le
    calc
      (VKCountK k s P Q Ψ q : ℝ) ≤
          A * ((VKCountK k s P Q Ψ q : ℝ) ^ w1 *
            (VKCountK k s P Q Ψ2 q : ℝ) ^ w2 *
            (VKCompleteCount s k L : ℝ) ^ w2) := hfinal
      _ ≤ A * ((VKCountK k s P Q Ψ q : ℝ) ^ w1 *
            (VKCountK k s P Q Ψ q : ℝ) ^ w2 *
            (VKCompleteCount s k L : ℝ) ^ w2) := by
          refine mul_le_mul_of_nonneg_left ?_ hA0
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hmono (Real.rpow_nonneg hK0 _))
            (Real.rpow_nonneg hJ0 _)
      _ = A * (((VKCountK k s P Q Ψ q : ℝ) ^ w1 *
              (VKCountK k s P Q Ψ q : ℝ) ^ w2) *
            (VKCompleteCount s k L : ℝ) ^ w2) := by ring
      _ = A * ((VKCountK k s P Q Ψ q : ℝ) ^ (w1 + w2) *
            (VKCompleteCount s k L : ℝ) ^ w2) := by
            rw [← Real.rpow_add hKpos]
  -- raise to the power `2k`
  have hK1 : (VKCountK k s P Q Ψ q : ℝ) =
      (VKCountK k s P Q Ψ q : ℝ) ^ (w1 + w2) * (VKCountK k s P Q Ψ q : ℝ) ^ w2 := by
    rw [← Real.rpow_add hKpos]
    congr 1
    have h : w1 + w2 + w2 = 1 := by linarith [hw1]
    rw [h, Real.rpow_one]
  have hKw2 : (VKCountK k s P Q Ψ q : ℝ) ^ w2 ≤
      A * (VKCompleteCount s k L : ℝ) ^ w2 := by
    have h1 := hfinal2
    have h2 : 0 < (VKCountK k s P Q Ψ q : ℝ) ^ (w1 + w2) := Real.rpow_pos_of_pos hKpos _
    have h3 : (VKCountK k s P Q Ψ q : ℝ) ^ (w1 + w2) *
          (VKCountK k s P Q Ψ q : ℝ) ^ w2 ≤
        (VKCountK k s P Q Ψ q : ℝ) ^ (w1 + w2) *
          (A * (VKCompleteCount s k L : ℝ) ^ w2) := by
      calc
        (VKCountK k s P Q Ψ q : ℝ) ^ (w1 + w2) *
              (VKCountK k s P Q Ψ q : ℝ) ^ w2 = (VKCountK k s P Q Ψ q : ℝ) := hK1.symm
        _ ≤ A * ((VKCountK k s P Q Ψ q : ℝ) ^ (w1 + w2) *
              (VKCompleteCount s k L : ℝ) ^ w2) := h1
        _ = (VKCountK k s P Q Ψ q : ℝ) ^ (w1 + w2) *
              (A * (VKCompleteCount s k L : ℝ) ^ w2) := by ring
    exact (mul_le_mul_left h2).mp h3
  have hlast : (VKCountK k s P Q Ψ q : ℝ) ≤
      A ^ (2 * (k : ℝ)) * (VKCompleteCount s k L : ℝ) := by
    have h5 : ((VKCountK k s P Q Ψ q : ℝ) ^ w2) ^ (2 * (k : ℝ)) ≤
        (A * (VKCompleteCount s k L : ℝ) ^ w2) ^ (2 * (k : ℝ)) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hK0 _) hKw2 (by positivity)
    have e1 : ((VKCountK k s P Q Ψ q : ℝ) ^ w2) ^ (2 * (k : ℝ)) =
        (VKCountK k s P Q Ψ q : ℝ) := by
      rw [← Real.rpow_mul hK0]
      have h : w2 * (2 * (k : ℝ)) = 1 := by dsimp [w2]; field_simp
      rw [h, Real.rpow_one]
    have e2 : (A * (VKCompleteCount s k L : ℝ) ^ w2) ^ (2 * (k : ℝ))
        = A ^ (2 * (k : ℝ)) * (VKCompleteCount s k L : ℝ) := by
      rw [Real.mul_rpow hA0 (Real.rpow_nonneg hJ0 w2)]
      have hJpow : ((VKCompleteCount s k L : ℝ) ^ w2) ^ (2 * (k : ℝ))
          = (VKCompleteCount s k L : ℝ) ^ (w2 * (2 * (k : ℝ))) :=
        (Real.rpow_mul hJ0 w2 (2 * (k : ℝ))).symm
      rw [hJpow]
      have h : w2 * (2 * (k : ℝ)) = 1 := by dsimp [w2]; field_simp
      rw [h, Real.rpow_one]
    rw [e1, e2] at h5
    exact h5
  -- compare with the diagonal bound
  have hC : A ^ (2 * (k : ℝ)) = ((4 * (k : ℝ) ^ 4) : ℝ) ^ ((k : ℕ) : ℝ) := by
    have h1 : A ^ (2 * (k : ℝ)) = (A ^ (2 : ℝ)) ^ ((k : ℕ) : ℝ) := by
      rw [Real.rpow_mul (by positivity : (0 : ℝ) ≤ A)]
    have h2 : A ^ (2 : ℝ) = ((4 * (k : ℝ) ^ 4) : ℝ) := by
      show A ^ ((2 : ℕ) : ℝ) = ((4 * (k : ℝ) ^ 4) : ℝ)
      rw [Real.rpow_natCast, hAeq]
      ring
    rw [h1, h2]
  have hClt : ((4 * (k : ℝ) ^ 4) : ℝ) ^ ((k : ℕ) : ℝ) < ((N : ℝ) ^ ((k : ℕ) : ℝ)) := by
    refine Real.rpow_lt_rpow (by positivity) hP hkR
  have hNkJ : ((N : ℝ) ^ ((k : ℕ) : ℝ)) * (VKCompleteCount s k L : ℝ) ≤
      (VKCountK k s P Q Ψ q : ℝ) := by
    have h := VKCountK_ge_diag k s P Q Ψ q
    have hcast : ((N : ℝ) ^ ((k : ℕ) : ℝ)) = ((N : ℝ) ^ k) :=
      Real.rpow_natCast (x := (N : ℝ)) (n := k)
    rw [hcast, ← Nat.cast_pow]
    exact_mod_cast h
  have hJpos : 0 < (VKCompleteCount s k L : ℝ) := by
    have hL1 : 1 ≤ L := by
      rw [hLdef]
      exact Nat.le_floor (by exact_mod_cast hQ)
    have h1 : 1 ≤ VKCompleteCount s k L := by
      have h2 : L ^ s ≤ VKCompleteCount s k L := VKCompleteCount_diag_lower s k L
      have h3 : 1 ≤ L ^ s := Nat.one_le_pow s L (by omega)
      exact le_trans h3 h2
    exact_mod_cast h1
  have hle : (VKCountK k s P Q Ψ q : ℝ) <
      (VKCountK k s P Q Ψ q : ℝ) := by
    calc
      (VKCountK k s P Q Ψ q : ℝ) ≤
          A ^ (2 * (k : ℝ)) * (VKCompleteCount s k L : ℝ) := hlast
      _ ≤ ((4 * (k : ℝ) ^ 4) : ℝ) ^ ((k : ℕ) : ℝ) * (VKCompleteCount s k L : ℝ) :=
        mul_le_mul_of_nonneg_right hC.le hJpos.le
      _ < ((N : ℝ) ^ ((k : ℕ) : ℝ)) * (VKCompleteCount s k L : ℝ) :=
        mul_lt_mul_of_pos_right hClt hJpos
      _ ≤ (VKCountK k s P Q Ψ q : ℝ) := hNkJ
  exact lt_irrefl _ hle

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
