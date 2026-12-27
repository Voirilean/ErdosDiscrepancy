import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.Lemma51Aux.Defs
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

noncomputable section

open scoped BigOperators
open Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-! ### Elementary Hölder and exponential-sum helpers for Ford (5.3) -/

private lemma vke_zero : VKe 0 = 1 := by
  unfold VKe
  simp

private lemma vke_add (x y : ℝ) : VKe (x + y) = VKe x * VKe y := by
  unfold VKe
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma prod_vke {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    ∏ i ∈ s, VKe (g i) = VKe (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simp [vke_zero]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, vke_add]

/-- Weighted Jensen inequality for `x ↦ x ^ n` on `[0, ∞)` in homogeneous form. -/
private lemma weighted_pow_sum_le {ι : Type*} (s : Finset ι) (w a : ι → ℝ) (n : ℕ)
    (hn : 1 ≤ n) (hw : ∀ i ∈ s, 0 ≤ w i) (ha : ∀ i ∈ s, 0 ≤ a i) :
    (∑ i ∈ s, w i * a i) ^ n ≤ (∑ i ∈ s, w i) ^ (n - 1) * ∑ i ∈ s, w i * a i ^ n := by
  set W : ℝ := ∑ i ∈ s, w i with hW_def
  have hW_nonneg : 0 ≤ W := Finset.sum_nonneg hw
  by_cases hW0 : W = 0
  · have hwi0 : ∀ i ∈ s, w i = 0 := by
      intro i hi
      exact (Finset.sum_eq_zero_iff_of_nonneg hw).mp hW0 i hi
    have hL : ∑ i ∈ s, w i * a i = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hwi0 i hi, zero_mul]
    rw [hL, zero_pow (by omega : n ≠ 0)]
    exact mul_nonneg (pow_nonneg hW_nonneg _)
      (Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (pow_nonneg (ha i hi) _))
  · have hconv := (convexOn_pow n).map_sum_le
      (t := s) (w := fun i => w i / W) (p := a)
      (fun i hi => div_nonneg (hw i hi) hW_nonneg)
      (by rw [← Finset.sum_div, ← hW_def, div_self hW0])
      (fun i hi => ha i hi)
    simp only [smul_eq_mul] at hconv
    have h1 : (∑ i ∈ s, w i * a i) / W = ∑ i ∈ s, w i / W * a i := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have h2 : (∑ i ∈ s, w i * a i ^ n) / W = ∑ i ∈ s, w i / W * a i ^ n := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [← h1, ← h2, div_pow] at hconv
    have hmul := mul_le_mul_of_nonneg_left hconv (pow_nonneg hW_nonneg n)
    have hWn0 : W ^ n ≠ 0 := pow_ne_zero n hW0
    have hL_eq : W ^ n * ((∑ i ∈ s, w i * a i) ^ n / W ^ n) = (∑ i ∈ s, w i * a i) ^ n := by
      field_simp [hWn0]
    have hR_eq : W ^ n * ((∑ i ∈ s, w i * a i ^ n) / W) =
        W ^ (n - 1) * ∑ i ∈ s, w i * a i ^ n := by
      have hWpow : W ^ n = W ^ (n - 1) * W := by
        rw [← pow_succ, Nat.sub_add_cancel hn]
      rw [hWpow]
      field_simp [hW0]
      ring
    rwa [hL_eq, hR_eq] at hmul

/-- Unweighted Hölder bound `(∑_{i ∈ s} a i) ^ r ≤ s.card ^ (r - 1) * ∑_{i ∈ s} a i ^ r`. -/
private lemma pow_sum_le_card_mul_sum_pow {ι : Type*} (s : Finset ι) (a : ι → ℝ) (r : ℕ)
    (hr : 1 ≤ r) (ha : ∀ i ∈ s, 0 ≤ a i) :
    (∑ i ∈ s, a i) ^ r ≤ (s.card : ℝ) ^ (r - 1) * ∑ i ∈ s, a i ^ r := by
  have h := weighted_pow_sum_le s (fun _ => (1 : ℝ)) a r hr
    (fun _ _ => zero_le_one) ha
  simpa using h

/-- Three-factor Hölder interpolation:
`(∑ n_c a_c)^(2s) ≤ (∑ n_c)^(2s - 2) * (∑ n_c^2) * (∑ a_c^(2s))`. -/
private lemma triple_holder_2s {ι : Type*} (S : Finset ι) (n a : ι → ℝ) (s : ℕ)
    (hs : 2 ≤ s) (hn : ∀ c ∈ S, 0 ≤ n c) (ha : ∀ c ∈ S, 0 ≤ a c) :
    (∑ c ∈ S, n c * a c) ^ (2 * s) ≤
      (∑ c ∈ S, n c) ^ (2 * (s - 1)) * (∑ c ∈ S, n c ^ 2) * ∑ c ∈ S, a c ^ (2 * s) := by
  have h1 : (∑ c ∈ S, n c * a c) ^ s ≤ (∑ c ∈ S, n c) ^ (s - 1) * ∑ c ∈ S, n c * a c ^ s :=
    weighted_pow_sum_le S n a s (by omega) hn ha
  have hL_nonneg : 0 ≤ (∑ c ∈ S, n c * a c) ^ s :=
    pow_nonneg (Finset.sum_nonneg fun c hc => mul_nonneg (hn c hc) (ha c hc)) s
  have hsq : ((∑ c ∈ S, n c * a c) ^ s) ^ 2 ≤
      ((∑ c ∈ S, n c) ^ (s - 1) * ∑ c ∈ S, n c * a c ^ s) ^ 2 :=
    pow_le_pow_left₀ hL_nonneg h1 2
  have hcs : (∑ c ∈ S, n c * a c ^ s) ^ 2 ≤
      (∑ c ∈ S, n c ^ 2) * ∑ c ∈ S, (a c ^ s) ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq S n (fun c => a c ^ s)
  have hpow_l : ((∑ c ∈ S, n c * a c) ^ s) ^ 2 = (∑ c ∈ S, n c * a c) ^ (2 * s) := by
    rw [← pow_mul, mul_comm]
  have hpow_n : ((∑ c ∈ S, n c) ^ (s - 1)) ^ 2 = (∑ c ∈ S, n c) ^ (2 * (s - 1)) := by
    rw [← pow_mul, mul_comm]
  have hpow_a : ∑ c ∈ S, (a c ^ s) ^ 2 = ∑ c ∈ S, a c ^ (2 * s) := by
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← pow_mul, mul_comm]
  rw [hpow_l, mul_pow, hpow_n] at hsq
  rw [hpow_a] at hcs
  have hN_nonneg : 0 ≤ (∑ c ∈ S, n c) ^ (2 * (s - 1)) :=
    pow_nonneg (Finset.sum_nonneg hn) _
  calc
    (∑ c ∈ S, n c * a c) ^ (2 * s)
        ≤ (∑ c ∈ S, n c) ^ (2 * (s - 1)) * (∑ c ∈ S, n c * a c ^ s) ^ 2 := hsq
    _ ≤ (∑ c ∈ S, n c) ^ (2 * (s - 1)) * ((∑ c ∈ S, n c ^ 2) * ∑ c ∈ S, a c ^ (2 * s)) :=
        mul_le_mul_of_nonneg_left hcs hN_nonneg
    _ = (∑ c ∈ S, n c) ^ (2 * (s - 1)) * (∑ c ∈ S, n c ^ 2) * ∑ c ∈ S, a c ^ (2 * s) := by
        ring

/-- Expanding `(∑_{a=1}^M VKPhaseExp k t z (a*b))^r` over fibres of `VKPowerVec`. -/
private lemma inner_sum_pow_eq (k r M : ℕ) (t z : ℝ) (b : ℕ) :
    (∑ a ∈ Finset.Icc 1 M, VKPhaseExp k t z (a * b)) ^ r =
      ∑ c ∈ VKPowerImage k r M, (VKTupleCount k r M c : ℂ) * VKPhaseTerm k t z b c := by
  have hreindex : ∑ a ∈ Finset.Icc 1 M, VKPhaseExp k t z (a * b) =
      ∑ a : Fin M, VKPhaseExp k t z ((a.val + 1) * b) := by
    refine Finset.sum_bij (fun a ha => ⟨a - 1, by
        have hmem := Finset.mem_Icc.mp ha
        omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a₁ ha₁ a₂ ha₂ h => by
        have h1 := Finset.mem_Icc.mp ha₁
        have h2 := Finset.mem_Icc.mp ha₂
        have hv : a₁ - 1 = a₂ - 1 := congrArg Fin.val h
        omega)
      (fun a _ => ⟨a.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by
        ext
        simp⟩)
      (fun a ha => by
        have h1 := Finset.mem_Icc.mp ha
        congr 1
        have : a - 1 + 1 = a := by omega
        rw [this])
  rw [hreindex, Fintype.sum_pow]
  have hprod : ∀ a : Fin r → Fin M,
      (∏ i : Fin r, VKPhaseExp k t z (((a i).val + 1) * b)) =
        VKPhaseTerm k t z b (VKPowerVec k r M a) := by
    intro a
    unfold VKPhaseExp VKPhaseTerm VKPowerVec
    rw [prod_vke]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow, Int.cast_sum, Int.cast_pow,
      Int.cast_natCast]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    ring
  simp_rw [hprod]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := VKPowerVec k r M) (t := VKPowerImage k r M)
    (fun a _ => Finset.mem_image_of_mem _ (Finset.mem_univ a))]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hconst : ∑ a ∈ Finset.univ.filter (fun u : Fin r → Fin M => VKPowerVec k r M u = c),
      VKPhaseTerm k t z b (VKPowerVec k r M a) =
      ∑ _a ∈ Finset.univ.filter (fun u : Fin r → Fin M => VKPowerVec k r M u = c),
      VKPhaseTerm k t z b c := by
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [(Finset.mem_filter.mp ha).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul]
  rfl

/-- Ford (5.3) double Hölder bound for the exponential sum `VKPhaseSum`. -/
theorem vk_holder_counting_bound : VKHolderStatement := by
  intro k r s hk hr hs M hM t z hz B hB
  let S : ℕ → ℂ := fun b => ∑ a ∈ Finset.Icc 1 M, VKPhaseExp k t z (a * b)
  let ε : ℕ → ℂ := fun b => if S b ^ r = 0 then 1 else ((‖S b ^ r‖ : ℝ) : ℂ) / S b ^ r
  refine ⟨ε, ?_, ?_⟩
  · intro b _
    dsimp only [ε]
    split_ifs with h0
    · simp
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr h0)]
  · have hphase_eq : VKPhaseSum k M t z B = ∑ b ∈ B, S b := by
      unfold VKPhaseSum
      rw [Finset.sum_comm]
    have hnorm_sum : ‖VKPhaseSum k M t z B‖ ≤ ∑ b ∈ B, ‖S b‖ := by
      rw [hphase_eq]
      exact norm_sum_le B S
    have hstep1 : ‖VKPhaseSum k M t z B‖ ^ r ≤ (B.card : ℝ) ^ (r - 1) * ∑ b ∈ B, ‖S b‖ ^ r := by
      calc
        ‖VKPhaseSum k M t z B‖ ^ r
            ≤ (∑ b ∈ B, ‖S b‖) ^ r := pow_le_pow_left₀ (norm_nonneg _) hnorm_sum r
        _ ≤ (B.card : ℝ) ^ (r - 1) * ∑ b ∈ B, ‖S b‖ ^ r :=
            pow_sum_le_card_mul_sum_pow B (fun b => ‖S b‖) r (by omega) (fun _ _ => norm_nonneg _)
    have heps_mul : ∀ b ∈ B, ε b * S b ^ r = ((‖S b‖ ^ r : ℝ) : ℂ) := by
      intro b _
      dsimp only [ε]
      split_ifs with h0
      · have hnorm0 : ‖S b‖ ^ r = 0 := by
          rw [← norm_pow, h0, norm_zero]
        rw [h0, mul_zero, hnorm0, Complex.ofReal_zero]
      · rw [div_mul_cancel₀ _ h0, norm_pow]
    have hsum_eps : ∑ b ∈ B, ε b * S b ^ r =
        ∑ c ∈ VKPowerImage k r M, (VKTupleCount k r M c : ℂ) * VKInnerA k t z B ε c := by
      have h1 : ∑ b ∈ B, ε b * S b ^ r =
          ∑ b ∈ B, ∑ c ∈ VKPowerImage k r M,
            ε b * ((VKTupleCount k r M c : ℂ) * VKPhaseTerm k t z b c) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [inner_sum_pow_eq k r M t z b, Finset.mul_sum]
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      unfold VKInnerA
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
    have hsum_norm_le : ∑ b ∈ B, ‖S b‖ ^ r ≤
        ∑ c ∈ VKPowerImage k r M, (VKTupleCount k r M c : ℝ) * ‖VKInnerA k t z B ε c‖ := by
      have hcast : ((∑ b ∈ B, ‖S b‖ ^ r : ℝ) : ℂ) = ∑ b ∈ B, ε b * S b ^ r := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun b hb => (heps_mul b hb).symm
      have hnn : 0 ≤ ∑ b ∈ B, ‖S b‖ ^ r :=
        Finset.sum_nonneg fun _ _ => pow_nonneg (norm_nonneg _) r
      calc
        ∑ b ∈ B, ‖S b‖ ^ r
            = ‖((∑ b ∈ B, ‖S b‖ ^ r : ℝ) : ℂ)‖ := by
              rw [Complex.norm_real, Real.norm_of_nonneg hnn]
        _ = ‖∑ c ∈ VKPowerImage k r M,
              (VKTupleCount k r M c : ℂ) * VKInnerA k t z B ε c‖ := by
              rw [hcast, hsum_eps]
        _ ≤ ∑ c ∈ VKPowerImage k r M,
              ‖(VKTupleCount k r M c : ℂ) * VKInnerA k t z B ε c‖ := norm_sum_le _ _
        _ = ∑ c ∈ VKPowerImage k r M,
              (VKTupleCount k r M c : ℝ) * ‖VKInnerA k t z B ε c‖ := by
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [norm_mul, Complex.norm_natCast]
    have hcomb1 : ‖VKPhaseSum k M t z B‖ ^ r ≤
        (B.card : ℝ) ^ (r - 1) *
          ∑ c ∈ VKPowerImage k r M, (VKTupleCount k r M c : ℝ) * ‖VKInnerA k t z B ε c‖ :=
      le_trans hstep1 (mul_le_mul_of_nonneg_left hsum_norm_le (pow_nonneg (Nat.cast_nonneg _) _))
    have hpow2s : ‖VKPhaseSum k M t z B‖ ^ (2 * r * s) ≤
        (B.card : ℝ) ^ (2 * s * (r - 1)) *
          (∑ c ∈ VKPowerImage k r M,
            (VKTupleCount k r M c : ℝ) * ‖VKInnerA k t z B ε c‖) ^ (2 * s) := by
      have h0 := pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) r) hcomb1 (2 * s)
      rw [← pow_mul, mul_pow, ← pow_mul] at h0
      have he1 : r * (2 * s) = 2 * r * s := by ring
      have he2 : (r - 1) * (2 * s) = 2 * s * (r - 1) := by ring
      rwa [he1, he2] at h0
    have htriple := triple_holder_2s (VKPowerImage k r M)
      (fun c => (VKTupleCount k r M c : ℝ))
      (fun c => ‖VKInnerA k t z B ε c‖) s hs
      (fun _ _ => Nat.cast_nonneg _)
      (fun _ _ => norm_nonneg _)
    have hsum1 : ∑ c ∈ VKPowerImage k r M, (VKTupleCount k r M c : ℝ) = (M : ℝ) ^ r := by
      exact_mod_cast vk_reduction_defs.sum_tupleCount k r M
    have hsum2 : ∑ c ∈ VKPowerImage k r M, (VKTupleCount k r M c : ℝ) ^ 2 =
        (VKCompleteCount r k M : ℝ) := by
      exact_mod_cast vk_reduction_defs.sum_tupleCount_sq k r M
    rw [hsum1, hsum2, ← pow_mul] at htriple
    have hMexp : r * (2 * (s - 1)) = 2 * r * (s - 1) := by ring
    rw [hMexp] at htriple
    calc
      ‖VKPhaseSum k M t z B‖ ^ (2 * r * s)
          ≤ (B.card : ℝ) ^ (2 * s * (r - 1)) *
              (∑ c ∈ VKPowerImage k r M,
                (VKTupleCount k r M c : ℝ) * ‖VKInnerA k t z B ε c‖) ^ (2 * s) := hpow2s
      _ ≤ (B.card : ℝ) ^ (2 * s * (r - 1)) *
            ((M : ℝ) ^ (2 * r * (s - 1)) * (VKCompleteCount r k M : ℝ) *
              VKT r k M s t z B ε) :=
          mul_le_mul_of_nonneg_left htriple (pow_nonneg (Nat.cast_nonneg _) _)
      _ = (B.card : ℝ) ^ (2 * s * (r - 1)) * (M : ℝ) ^ (2 * r * (s - 1)) *
            (VKCompleteCount r k M : ℝ) * VKT r k M s t z B ε := by
          ring

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
