import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.Lemma51Aux.Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.Lemma51Aux.Count
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.Lemma51Aux.Fourier
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.CountingToolsAux.ZRD

set_option maxHeartbeats 800000

noncomputable section

open scoped BigOperators
open Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

private abbrev cardSub {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] : ℕ :=
  @Fintype.card {x // p x} (Subtype.fintype p)

/-! ### Basic helpers -/

private lemma vke_zero : VKe 0 = 1 := by
  unfold VKe
  simp

private lemma vke_add (x y : ℝ) : VKe (x + y) = VKe x * VKe y := by
  unfold VKe
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma vke_conj (x : ℝ) : starRingEnd ℂ (VKe x) = VKe (-x) := by
  unfold VKe
  rw [← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private lemma norm_vke (x : ℝ) : ‖VKe x‖ = 1 := by
  unfold VKe
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x)

private lemma prod_vke {ι : Type*} (S : Finset ι) (g : ι → ℝ) :
    ∏ i ∈ S, VKe (g i) = VKe (∑ i ∈ S, g i) := by
  induction S using Finset.induction_on with
  | empty => simp [vke_zero]
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, vke_add]

private lemma prod_vke_univ {ι : Type*} [Fintype ι] (g : ι → ℝ) :
    ∏ i : ι, VKe (g i) = VKe (∑ i : ι, g i) := by
  simpa using prod_vke Finset.univ g

private lemma vkNearestIntDist_neg (x : ℝ) :
    VKNearestIntDist (-x) = VKNearestIntDist x := by
  unfold VKNearestIntDist
  apply le_antisymm
  · have h := round_le (-x) (-(round x))
    calc |(-x) - ((round (-x) : ℤ) : ℝ)|
        ≤ |(-x) - ((-(round x) : ℤ) : ℝ)| := h
      _ = |x - ((round x : ℤ) : ℝ)| := by
          have h' : (-x) - ((-(round x) : ℤ) : ℝ) =
              -(x - ((round x : ℤ) : ℝ)) := by
            push_cast; ring
          rw [h', abs_neg]
  · have h := round_le x (-(round (-x)))
    calc |x - ((round x : ℤ) : ℝ)|
        ≤ |x - ((-(round (-x)) : ℤ) : ℝ)| := h
      _ = |(-x) - ((round (-x) : ℤ) : ℝ)| := by
          have h' : x - ((-(round (-x)) : ℤ) : ℝ) =
              -((-x) - ((round (-x) : ℤ) : ℝ)) := by
            push_cast; ring
          rw [h', abs_neg]

private lemma vkell_neg (x w : ℝ) : VKell (-x) w = VKell x w := by
  unfold VKell
  rw [vkNearestIntDist_neg]

private lemma vkell_abs_mul (d γ w : ℝ) : VKell (d * γ) w = VKell (d * |γ|) w := by
  rcases le_or_lt 0 γ with hγ | hγ
  · rw [abs_of_nonneg hγ]
  · rw [abs_of_neg hγ]
    have : d * -γ = -(d * γ) := by ring
    rw [this, vkell_neg]

private lemma vkell_eq_zero_of_ge {x w : ℝ} (hw : 0 < w)
    (h : w ≤ VKNearestIntDist x) : VKell x w = 0 :=
  vk_fourier_kernel.ell_eq_zero x w hw h

private lemma vkell_pos_iff {x w : ℝ} (hw : 0 < w) :
    0 < VKell x w ↔ VKNearestIntDist x < w := by
  unfold VKell
  constructor
  · intro h
    by_contra hle
    push_neg at hle
    have h1 : 1 - VKNearestIntDist x / w ≤ 0 := by
      have : 1 ≤ VKNearestIntDist x / w := (one_le_div hw).mpr hle
      linarith
    have : max (0 : ℝ) (1 - VKNearestIntDist x / w) ≤ 0 := by
      rw [max_le_iff]; exact ⟨le_refl 0, h1⟩
    linarith
  · intro h
    have h1 : 0 < 1 - VKNearestIntDist x / w := by
      rw [sub_pos]
      exact (div_lt_one hw).mpr h
    exact lt_max_of_lt_right h1

private lemma vkf_le_inv_sq (A x : ℝ) (hA : 0 < A) (hx : x ≠ 0) :
    VKf A x ≤ (A / x) ^ 2 := by
  unfold VKf
  rw [if_neg hx]
  have hsin2 : (Real.sin (Real.pi * x / (2 * A))) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  have hA2 : 0 ≤ A ^ 2 := sq_nonneg A
  have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsin2 hA2) (le_of_lt hx2)
  calc (A * Real.sin (Real.pi * x / (2 * A)) / x) ^ 2
      = A ^ 2 * (Real.sin (Real.pi * x / (2 * A))) ^ 2 / x ^ 2 := by
        field_simp [hx]
        ring
    _ ≤ A ^ 2 * 1 / x ^ 2 := h
    _ = (A / x) ^ 2 := by
        field_simp [hx]

private lemma summable_vkf (A : ℝ) (hA : 1 ≤ A) :
    Summable (fun n : ℤ => VKf A (n : ℝ)) := by
  have hA0 : 0 < A := by linarith
  have hbase : Summable (fun n : ℤ => 1 / (n : ℝ) ^ 2) :=
    (Real.summable_one_div_int_pow (p := 2)).mpr (by norm_num)
  have hmaj : Summable (fun n : ℤ => A ^ 2 * (1 / (n : ℝ) ^ 2)) := hbase.mul_left _
  refine Summable.of_norm_bounded_eventually (fun n : ℤ => A ^ 2 * (1 / (n : ℝ) ^ 2)) hmaj ?_
  have hfin : ({n : ℤ | ¬ (n ≠ 0)}).Finite := by
    simpa using (Set.finite_singleton (0 : ℤ))
  filter_upwards [Filter.eventually_cofinite.mpr hfin] with n hn
  have hn0 : n ≠ 0 := by simpa using hn
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
  rw [Real.norm_eq_abs]
  have hnn : 0 ≤ VKf A (n : ℝ) := vk_fourier_kernel.f_nonneg A (n : ℝ) hA0
  rw [abs_of_nonneg hnn]
  calc VKf A (n : ℝ) ≤ (A / (n : ℝ)) ^ 2 := vkf_le_inv_sq A (n : ℝ) hA0 hnR
    _ = A ^ 2 * (1 / (n : ℝ) ^ 2) := by
        field_simp [hnR]

private lemma tsum_vkf (A : ℝ) (hA : 1 ≤ A) :
    ∑' n : ℤ, VKf A (n : ℝ) = Real.pi ^ 2 * A / 2 := by
  have h := vk_fourier_kernel.fourier_identity A hA 0
  have h0 : VKell (0 : ℝ) (A⁻¹ * 2⁻¹) = 1 := by
    unfold VKell VKNearestIntDist
    norm_num
  have h' : (∑' c : ℤ, VKe ((c : ℝ) * 0) * (VKf A (c : ℝ) : ℂ)) =
      ((Real.pi ^ 2 * A / 2 : ℝ) : ℂ) := by
    simpa [h0] using h
  have hL : ((∑' n : ℤ, VKf A (n : ℝ) : ℝ) : ℂ) =
      ∑' c : ℤ, VKe ((c : ℝ) * 0) * (VKf A (c : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    simp [vke_zero]
  exact Complex.ofReal_injective (hL.trans h')

private lemma summable_vkf_mul_vke (A y : ℝ) (hA : 1 ≤ A) :
    Summable (fun n : ℤ => (VKf A (n : ℝ) : ℂ) * VKe ((n : ℝ) * y)) := by
  have hA0 : 0 < A := by linarith
  have hb := summable_vkf A hA
  refine Summable.of_norm_bounded (fun n : ℤ => VKf A (n : ℝ)) hb ?_
  intro n
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (vk_fourier_kernel.f_nonneg A (n : ℝ) hA0),
    norm_vke, mul_one]

/-! ### Product of summable series over `Fin k → ℤ` -/

private def finConsEquiv (n : ℕ) : (Fin (n + 1) → ℤ) ≃ ℤ × (Fin n → ℤ) where
  toFun f := (f 0, Fin.tail f)
  invFun p := Fin.cons p.1 p.2
  left_inv f := by
    change Fin.cons (f 0) (Fin.tail f) = f
    exact Fin.cons_self_tail f
  right_inv p := by
    apply Prod.ext
    · exact Fin.cons_zero (α := fun _ => ℤ) p.1 p.2
    · exact Fin.tail_cons (α := fun _ => ℤ) p.1 p.2

private lemma summable_pi_prod_real (k : ℕ) (f : Fin k → ℤ → ℝ)
    (hf : ∀ i, Summable (f i)) (h0 : ∀ i n, 0 ≤ f i n) :
    Summable (fun x : Fin k → ℤ => ∏ i : Fin k, f i (x i)) := by
  induction k with
  | zero =>
      haveI : Finite (Fin 0 → ℤ) := inferInstance
      exact Summable.of_finite
  | succ k ih =>
      let e := finConsEquiv k
      let F : (ℤ × (Fin k → ℤ)) → ℝ := fun p => f 0 p.1 * ∏ i : Fin k, f i.succ (p.2 i)
      have htail : Summable (fun y : Fin k → ℤ => ∏ i : Fin k, f i.succ (y i)) :=
        ih (fun i => f i.succ) (fun i => hf i.succ) (fun i n => h0 i.succ n)
      have hprod : Summable F := by
        have hmul := Summable.mul_of_nonneg (hf 0) htail (h0 0) (fun y => Finset.prod_nonneg (fun i _ => h0 i.succ (y i)))
        exact hmul
      have hcomp' : Summable (fun x : Fin (k + 1) → ℤ => F (e x)) :=
        (Equiv.summable_iff (f := F) e).mpr hprod
      convert hcomp' using 1
      funext x
      simp only [F, e, finConsEquiv, Equiv.coe_fn_mk, Fin.tail]
      rw [Fin.prod_univ_succ]

private lemma summable_pi_prod (k : ℕ) (F : Fin k → ℤ → ℂ)
    (hF : ∀ i, Summable (F i)) :
    Summable (fun x : Fin k → ℤ => ∏ i : Fin k, F i (x i)) := by
  have hreal : Summable (fun x : Fin k → ℤ => ∏ i : Fin k, ‖F i (x i)‖) := by
    refine summable_pi_prod_real k (fun i n => ‖F i n‖) (fun i => ?_) (fun i n => norm_nonneg _)
    exact (summable_norm_iff).mpr (hF i)
  refine Summable.of_norm_bounded (fun x : Fin k → ℤ => ∏ i : Fin k, ‖F i (x i)‖) hreal ?_
  intro x
  rw [norm_prod]

private lemma summable_mul_pi_prod (k : ℕ) (A : ℤ → ℂ) (F : Fin k → ℤ → ℂ)
    (hA : Summable A) (hF : ∀ i, Summable (F i)) :
    Summable (fun p : ℤ × (Fin k → ℤ) => A p.1 * ∏ i : Fin k, F i (p.2 i)) := by
  have hAreal : Summable (fun n : ℤ => ‖A n‖) := (summable_norm_iff).mpr hA
  have hFreal : Summable (fun x : Fin k → ℤ => ∏ i : Fin k, ‖F i (x i)‖) := by
    have h1 : ∀ i : Fin k, Summable (fun n : ℤ => ‖F i n‖) :=
      fun i => (summable_norm_iff).mpr (hF i)
    have h2 : ∀ i : Fin k, ∀ n : ℤ, 0 ≤ ‖F i n‖ := fun i n => norm_nonneg _
    exact summable_pi_prod_real k (fun i n => ‖F i n‖) h1 h2
  have hA0 : 0 ≤ (fun n : ℤ => ‖A n‖) := fun n => norm_nonneg _
  have hF0 : 0 ≤ (fun x : Fin k → ℤ => ∏ i : Fin k, ‖F i (x i)‖) :=
    fun x => Finset.prod_nonneg (fun i _ => norm_nonneg _)
  have hmul : Summable (fun p : ℤ × (Fin k → ℤ) => ‖A p.1‖ * ∏ i : Fin k, ‖F i (p.2 i)‖) :=
    Summable.mul_of_nonneg (f := fun n : ℤ => ‖A n‖)
      (g := fun x : Fin k → ℤ => ∏ i : Fin k, ‖F i (x i)‖) hAreal hFreal hA0 hF0
  refine Summable.of_norm_bounded (f := fun p : ℤ × (Fin k → ℤ) => A p.1 * ∏ i : Fin k, F i (p.2 i))
    (g := fun p : ℤ × (Fin k → ℤ) => ‖A p.1‖ * ∏ i : Fin k, ‖F i (p.2 i)‖)
    hmul ?_
  intro p
  rw [norm_mul, norm_prod]

private lemma tsum_pi_prod (k : ℕ) (F : Fin k → ℤ → ℂ)
    (hF : ∀ i, Summable (F i)) :
    ∑' x : Fin k → ℤ, ∏ i : Fin k, F i (x i) = ∏ i : Fin k, ∑' n : ℤ, F i n := by
  induction k with
  | zero =>
      simp
  | succ k ih =>
      let e := finConsEquiv k
      have hstep : ∑' x : Fin (k + 1) → ℤ, ∏ i : Fin (k + 1), F i (x i)
          = ∑' p : ℤ × (Fin k → ℤ), F 0 p.1 * ∏ i : Fin k, F i.succ (p.2 i) := by
        rw [← Equiv.tsum_eq e]
        refine tsum_congr fun x => ?_
        simp only [Function.comp, e, finConsEquiv, Equiv.coe_fn_mk]
        rw [Fin.prod_univ_succ]
        rfl
      have htail : ∀ i : Fin k, Summable (F i.succ) := fun i => hF i.succ
      have hsprod := summable_pi_prod k (fun i => F i.succ) htail
      have hmain : Summable (fun p : ℤ × (Fin k → ℤ) => F 0 p.1 * ∏ i : Fin k, F i.succ (p.2 i)) :=
        summable_mul_pi_prod k (F 0) (fun i => F i.succ) (hF 0) htail
      have hfib : ∀ n : ℤ, Summable (fun y : Fin k → ℤ =>
          F 0 n * ∏ i : Fin k, F i.succ (y i)) := fun n =>
        hsprod.mul_left (F 0 n)
      rw [hstep, tsum_prod' hmain hfib]
      have hinner : ∀ n : ℤ, ∑' y : Fin k → ℤ, F 0 n * ∏ i : Fin k, F i.succ (y i)
          = F 0 n * ∏ i : Fin k, ∑' m : ℤ, F i.succ m := by
        intro n
        rw [tsum_mul_left, ih (fun i => F i.succ) htail]
      simp_rw [hinner]
      rw [tsum_mul_right]
      rw [Fin.prod_univ_succ]



/-! ### Expansion of the moment -/

private def vkPowSumB {s : ℕ} {B : Finset ℕ} (x : Fin s → B) (j : ℕ) : ℤ :=
  ∑ i : Fin s, (((x i : B) : ℕ) ^ j : ℤ)

private lemma vkPowSumB_cast {s : ℕ} {B : Finset ℕ} (x : Fin s → B) (j : ℕ) :
    ((vkPowSumB x j : ℤ) : ℝ) = ∑ i : Fin s, ((((x i : B) : ℕ) : ℝ) ^ j) := by
  unfold vkPowSumB
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

private lemma conj_phaseTerm (k : ℕ) (t z : ℝ) (b : ℕ) (c : Fin k → ℤ) :
    starRingEnd ℂ (VKPhaseTerm k t z b c) =
      VKe (-(∑ j : Fin k, VKGamma t z (j.val + 1) * (b : ℝ) ^ (j.val + 1) * (c j : ℝ))) := by
  unfold VKPhaseTerm
  rw [vke_conj]

private lemma prod_phaseTerm (k s : ℕ) (t z : ℝ) {B : Finset ℕ}
    (x : Fin s → B) (c : Fin k → ℤ) :
    ∏ i : Fin s, VKPhaseTerm k t z (x i : ℕ) c =
      VKe (∑ j : Fin k, VKGamma t z (j.val + 1) * (c j : ℝ) *
        (∑ i : Fin s, (((x i : B) : ℕ) : ℝ) ^ (j.val + 1))) := by
  calc ∏ i : Fin s, VKPhaseTerm k t z (x i : ℕ) c
      = ∏ i : Fin s, VKe (∑ j : Fin k,
          VKGamma t z (j.val + 1) * ((x i : ℕ) : ℝ) ^ (j.val + 1) * (c j : ℝ)) := rfl
    _ = VKe (∑ i : Fin s, ∑ j : Fin k,
          VKGamma t z (j.val + 1) * ((x i : ℕ) : ℝ) ^ (j.val + 1) * (c j : ℝ)) :=
        prod_vke Finset.univ _
    _ = VKe (∑ j : Fin k, ∑ i : Fin s,
          VKGamma t z (j.val + 1) * ((x i : ℕ) : ℝ) ^ (j.val + 1) * (c j : ℝ)) := by
        rw [Finset.sum_comm]
    _ = VKe (∑ j : Fin k, VKGamma t z (j.val + 1) * (c j : ℝ) *
          (∑ i : Fin s, (((x i : B) : ℕ) : ℝ) ^ (j.val + 1))) := by
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring

private lemma prod_conj_phaseTerm (k s : ℕ) (t z : ℝ) {B : Finset ℕ}
    (x : Fin s → B) (c : Fin k → ℤ) :
    ∏ i : Fin s, starRingEnd ℂ (VKPhaseTerm k t z (x i : ℕ) c) =
      VKe (-(∑ j : Fin k, VKGamma t z (j.val + 1) * (c j : ℝ) *
        (∑ i : Fin s, (((x i : B) : ℕ) : ℝ) ^ (j.val + 1)))) := by
  have hmap := map_prod (starRingEnd ℂ) (s := Finset.univ)
    (f := fun i : Fin s => VKPhaseTerm k t z (x i : ℕ) c)
  rw [← hmap, prod_phaseTerm, vke_conj]

private lemma inner_norm_pow_cast (k s : ℕ) (t z : ℝ) (B : Finset ℕ) (ε : ℕ → ℂ)
    (c : Fin k → ℤ) :
    ((‖VKInnerA k t z B ε c‖ ^ (2 * s) : ℝ) : ℂ) =
      ∑ x : Fin s → B, ∑ y : Fin s → B,
        ((∏ i : Fin s, ε ((x i : B) : ℕ)) *
            (∏ i : Fin s, starRingEnd ℂ (ε ((y i : B) : ℕ)))) *
          VKe (∑ j : Fin k, VKGamma t z (j.val + 1) * (c j : ℝ) *
            ((∑ i : Fin s, ((((x i : B) : ℕ) : ℝ) ^ (j.val + 1))) -
             (∑ i : Fin s, ((((y i : B) : ℕ) : ℝ) ^ (j.val + 1))))) := by
  set w : ℂ := VKInnerA k t z B ε c with hwdef
  have hnorm : w * starRingEnd ℂ w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hpow : ((‖w‖ ^ (2 * s) : ℝ) : ℂ) = (w * starRingEnd ℂ w) ^ s := by
    rw [hnorm, ← Complex.ofReal_pow]
    congr 1
    rw [pow_mul]
  have hw : w = ∑ b : B, (ε ((b : B) : ℕ) * VKPhaseTerm k t z ((b : B) : ℕ) c) := by
    rw [hwdef]
    unfold VKInnerA
    exact (Finset.sum_coe_sort B (fun b : ℕ => ε b * VKPhaseTerm k t z b c)).symm
  have hw_pow : w ^ s = ∑ x : Fin s → B,
      ∏ i : Fin s, (ε ((x i : B) : ℕ) * VKPhaseTerm k t z ((x i : B) : ℕ) c) := by
    rw [hw, Fintype.sum_pow]
  have hconj_w : starRingEnd ℂ w =
      ∑ b : B, starRingEnd ℂ (ε ((b : B) : ℕ) * VKPhaseTerm k t z ((b : B) : ℕ) c) := by
    rw [hw, map_sum]
  have hconj_pow : (starRingEnd ℂ w) ^ s = ∑ y : Fin s → B,
      ∏ i : Fin s, starRingEnd ℂ (ε ((y i : B) : ℕ) *
        VKPhaseTerm k t z ((y i : B) : ℕ) c) := by
    rw [hconj_w, Fintype.sum_pow]
  rw [hpow, mul_pow, hw_pow, hconj_pow, Fintype.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp_rw [map_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  rw [prod_phaseTerm k s t z x c, prod_conj_phaseTerm k s t z y c]
  have hrearr : (∏ i : Fin s, ε ((x i : B) : ℕ)) *
        VKe (∑ j : Fin k, VKGamma t z (j.val + 1) * (c j : ℝ) *
          (∑ i : Fin s, (((x i : B) : ℕ) : ℝ) ^ (j.val + 1))) *
        ((∏ i : Fin s, starRingEnd ℂ (ε ((y i : B) : ℕ))) *
          VKe (-(∑ j : Fin k, VKGamma t z (j.val + 1) * (c j : ℝ) *
            (∑ i : Fin s, (((y i : B) : ℕ) : ℝ) ^ (j.val + 1))))) =
      ((∏ i : Fin s, ε ((x i : B) : ℕ)) *
          (∏ i : Fin s, starRingEnd ℂ (ε ((y i : B) : ℕ)))) *
        (VKe (∑ j : Fin k, VKGamma t z (j.val + 1) * (c j : ℝ) *
          (∑ i : Fin s, (((x i : B) : ℕ) : ℝ) ^ (j.val + 1))) *
         VKe (-(∑ j : Fin k, VKGamma t z (j.val + 1) * (c j : ℝ) *
            (∑ i : Fin s, (((y i : B) : ℕ) : ℝ) ^ (j.val + 1))))) := by
    ring
  rw [hrearr, ← vke_add]
  have hphase : (∑ j : Fin k, VKGamma t z (j.val + 1) * (c j : ℝ) *
        (∑ i : Fin s, (((x i : B) : ℕ) : ℝ) ^ (j.val + 1))) +
      -(∑ j : Fin k, VKGamma t z (j.val + 1) * (c j : ℝ) *
        (∑ i : Fin s, (((y i : B) : ℕ) : ℝ) ^ (j.val + 1))) =
      ∑ j : Fin k, VKGamma t z (j.val + 1) * (c j : ℝ) *
        ((∑ i : Fin s, (((x i : B) : ℕ) : ℝ) ^ (j.val + 1)) -
         (∑ i : Fin s, (((y i : B) : ℕ) : ℝ) ^ (j.val + 1))) := by
    rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hphase]



/-! ### Weighted Fourier expansion -/

private def vkA (r M : ℕ) (i : Fin k) : ℝ := (r : ℝ) * (M : ℝ) ^ (i.val + 1)

private lemma vkA_one_le {k r M : ℕ} (hr : 2 ≤ r) (hM : 1 ≤ M) (i : Fin k) :
    1 ≤ vkA r M i := by
  unfold vkA
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hpow : (1 : ℝ) ≤ (M : ℝ) ^ (i.val + 1) := one_le_pow₀ hM1
  calc (1 : ℝ) ≤ (r : ℝ) := hr1
    _ = (r : ℝ) * 1 := (mul_one _).symm
    _ ≤ (r : ℝ) * (M : ℝ) ^ (i.val + 1) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)

private lemma vkA_pos {k r M : ℕ} (hr : 2 ≤ r) (hM : 1 ≤ M) (i : Fin k) :
    0 < vkA r M i := lt_of_lt_of_le zero_lt_one (vkA_one_le hr hM i)

private def vkD {s : ℕ} {B : Finset ℕ} {k : ℕ} (x y : Fin s → B) (i : Fin k) : ℤ :=
  vkPowSumB x (i.val + 1) - vkPowSumB y (i.val + 1)

private def vkCoef {s : ℕ} {B : Finset ℕ} (ε : ℕ → ℂ) (x y : Fin s → B) : ℂ :=
  (∏ i : Fin s, ε ((x i : B) : ℕ)) *
    (∏ i : Fin s, starRingEnd ℂ (ε ((y i : B) : ℕ)))

private lemma summable_finset_sum {α ι : Type*} [DecidableEq α] (S : Finset α)
    (f : α → ι → ℂ) (hf : ∀ a ∈ S, Summable (f a)) :
    Summable (fun b : ι => ∑ a ∈ S, f a b) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (summable_zero : Summable (fun _ : ι => (0 : ℂ)))
  | @insert a S ha ih =>
      have hfa : Summable (f a) := hf a (by simp)
      have hS : Summable (fun b => ∑ x ∈ S, f x b) :=
        ih (fun x hx => hf x (by simp [hx]))
      have h := hfa.add hS
      convert h using 1
      funext b
      rw [Finset.sum_insert ha]

private lemma tsum_finset_sum {α ι : Type*} [DecidableEq α] (S : Finset α)
    (f : α → ι → ℂ) (hf : ∀ a ∈ S, Summable (f a)) :
    ∑' b : ι, ∑ a ∈ S, f a b = ∑ a ∈ S, ∑' b : ι, f a b := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
      have hfa : Summable (f a) := hf a (by simp)
      have hS : Summable (fun b => ∑ x ∈ S, f x b) :=
        summable_finset_sum S f (fun x hx => hf x (by simp [hx]))
      have hsplit : ∑' b : ι, ∑ x ∈ insert a S, f x b =
          ∑' b : ι, (f a b + ∑ x ∈ S, f x b) := by
        refine tsum_congr fun b => ?_
        rw [Finset.sum_insert ha]
      have hts : ∑' b : ι, (f a b + ∑ x ∈ S, f x b) =
          (∑' b : ι, f a b) + ∑' b : ι, ∑ x ∈ S, f x b :=
        (hfa.hasSum.add hS.hasSum).tsum_eq
      rw [hsplit, hts, Finset.sum_insert ha]
      rw [ih (fun x hx => hf x (by simp [hx]))]

private lemma weighted_vke_eq_prod (k r s M : ℕ) (t z : ℝ) {B : Finset ℕ}
    (x y : Fin s → B) (c : Fin k → ℤ) :
    (∏ i : Fin k, (VKf (vkA r M i) (c i : ℝ) : ℂ)) *
      VKe (∑ j : Fin k, VKGamma t z (j.val + 1) * (c j : ℝ) * ((vkD x y j : ℤ) : ℝ))
    = ∏ i : Fin k, ((VKf (vkA r M i) (c i : ℝ) : ℂ) *
        VKe ((c i : ℝ) * (((vkD x y i : ℤ) : ℝ) * VKGamma t z (i.val + 1)))) := by
  rw [Finset.prod_mul_distrib]
  congr 1
  rw [prod_vke_univ
    (fun i : Fin k => (c i : ℝ) * (((vkD x y i : ℤ) : ℝ) * VKGamma t z (i.val + 1)))]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma tsum_weighted_phase (k r s M : ℕ) (t z : ℝ) {B : Finset ℕ}
    (x y : Fin s → B) (hr : 2 ≤ r) (hM : 1 ≤ M) :
    ∑' c : Fin k → ℤ,
      (∏ i : Fin k, (VKf (vkA r M i) (c i : ℝ) : ℂ)) *
        VKe (∑ j : Fin k, VKGamma t z (j.val + 1) * (c j : ℝ) * ((vkD x y j : ℤ) : ℝ))
      = ∏ i : Fin k, (((Real.pi ^ 2 * vkA r M i / 2 : ℝ) : ℂ) *
          (VKell (((vkD x y i : ℤ) : ℝ) * VKGamma t z (i.val + 1))
            (1 / (2 * vkA r M i)) : ℂ)) := by
  let F : Fin k → ℤ → ℂ := fun i n =>
    (VKf (vkA r M i) (n : ℝ) : ℂ) *
      VKe ((n : ℝ) * (((vkD x y i : ℤ) : ℝ) * VKGamma t z (i.val + 1)))
  have hF : ∀ i, Summable (F i) := fun i =>
    summable_vkf_mul_vke (vkA r M i) _ (vkA_one_le hr hM i)
  have hprod : ∀ c : Fin k → ℤ,
      (∏ i : Fin k, (VKf (vkA r M i) (c i : ℝ) : ℂ)) *
        VKe (∑ j : Fin k, VKGamma t z (j.val + 1) * (c j : ℝ) * ((vkD x y j : ℤ) : ℝ))
      = ∏ i : Fin k, F i (c i) := fun c => weighted_vke_eq_prod k r s M t z x y c
  calc ∑' c : Fin k → ℤ,
      (∏ i : Fin k, (VKf (vkA r M i) (c i : ℝ) : ℂ)) *
        VKe (∑ j : Fin k, VKGamma t z (j.val + 1) * (c j : ℝ) * ((vkD x y j : ℤ) : ℝ))
      = ∑' c : Fin k → ℤ, ∏ i : Fin k, F i (c i) := tsum_congr hprod
    _ = ∏ i : Fin k, ∑' n : ℤ, F i n := tsum_pi_prod k F hF
    _ = ∏ i : Fin k, (((Real.pi ^ 2 * vkA r M i / 2 : ℝ) : ℂ) *
          (VKell (((vkD x y i : ℤ) : ℝ) * VKGamma t z (i.val + 1))
            (1 / (2 * vkA r M i)) : ℂ)) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        have hA1 := vkA_one_le hr hM i
        have hfi := vk_fourier_kernel.fourier_identity (vkA r M i) hA1
          (((vkD x y i : ℤ) : ℝ) * VKGamma t z (i.val + 1))
        calc ∑' n : ℤ, F i n
            = ∑' n : ℤ, VKe ((n : ℝ) * (((vkD x y i : ℤ) : ℝ) * VKGamma t z (i.val + 1))) *
                (VKf (vkA r M i) (n : ℝ) : ℂ) := by
                refine tsum_congr fun n => ?_
                unfold F
                ring
          _ = ((Real.pi ^ 2 * vkA r M i / 2 : ℝ) : ℂ) *
                (VKell (((vkD x y i : ℤ) : ℝ) * VKGamma t z (i.val + 1))
                  (1 / (2 * vkA r M i)) : ℂ) := by
                convert hfi using 1
                push_cast
                ring

private lemma tsum_G_eq (k r s M : ℕ) (t z : ℝ) (B : Finset ℕ) (ε : ℕ → ℂ)
    (hr : 2 ≤ r) (hM : 1 ≤ M) :
    ((∑' c : Fin k → ℤ,
        (∏ i : Fin k, VKf (vkA r M i) (c i : ℝ)) *
          ‖VKInnerA k t z B ε c‖ ^ (2 * s) : ℝ) : ℂ)
      = ∑ x : Fin s → B, ∑ y : Fin s → B,
          vkCoef ε x y *
            ∏ i : Fin k, (((Real.pi ^ 2 * vkA r M i / 2 : ℝ) : ℂ) *
              (VKell (((vkD x y i : ℤ) : ℝ) * VKGamma t z (i.val + 1))
                (1 / (2 * vkA r M i)) : ℂ)) := by
  let Wc : (Fin k → ℤ) → ℝ := fun c => ∏ i : Fin k, VKf (vkA r M i) (c i : ℝ)
  let Wcc : (Fin k → ℤ) → ℂ := fun c => ∏ i : Fin k, (VKf (vkA r M i) (c i : ℝ) : ℂ)
  let H : (Fin k → ℤ) → (Fin s → B) → (Fin s → B) → ℂ := fun c x y =>
    vkCoef ε x y * (Wcc c *
      VKe (∑ j : Fin k, VKGamma t z (j.val + 1) * (c j : ℝ) * ((vkD x y j : ℤ) : ℝ)))
  have hWcc : ∀ c : Fin k → ℤ, (Wc c : ℂ) = Wcc c := fun c =>
    Complex.ofReal_prod Finset.univ (fun i : Fin k => VKf (vkA r M i) (c i : ℝ))
  have hHsum : ∀ x y, Summable (fun c : Fin k → ℤ => H c x y) := by
    intro x y
    let F : Fin k → ℤ → ℂ := fun i n =>
      (VKf (vkA r M i) (n : ℝ) : ℂ) *
        VKe ((n : ℝ) * (((vkD x y i : ℤ) : ℝ) * VKGamma t z (i.val + 1)))
    have hF : ∀ i, Summable (F i) := fun i =>
      summable_vkf_mul_vke (vkA r M i) _ (vkA_one_le hr hM i)
    have hs : Summable (fun c : Fin k → ℤ => ∏ i : Fin k, F i (c i)) :=
      summable_pi_prod k F hF
    have hEq : (fun c : Fin k → ℤ => H c x y) =
        fun c : Fin k → ℤ => vkCoef ε x y * ∏ i : Fin k, F i (c i) := by
      funext c
      unfold H
      rw [weighted_vke_eq_prod k r s M t z x y c]
    rw [hEq]
    exact hs.mul_left _
  have hGc : ∀ c : Fin k → ℤ,
      ((Wc c * ‖VKInnerA k t z B ε c‖ ^ (2 * s) : ℝ) : ℂ) =
        ∑ x : Fin s → B, ∑ y : Fin s → B, H c x y := by
    intro c
    rw [Complex.ofReal_mul, hWcc c, inner_norm_pow_cast k s t z B ε c]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hphase : ∀ j : Fin k,
        ((∑ i : Fin s, ((((x i : B) : ℕ) : ℝ) ^ (j.val + 1))) -
         (∑ i : Fin s, ((((y i : B) : ℕ) : ℝ) ^ (j.val + 1))))
        = ((vkD x y j : ℤ) : ℝ) := by
      intro j
      rw [vkD, Int.cast_sub, vkPowSumB_cast, vkPowSumB_cast]
    simp_rw [hphase]
    unfold H vkCoef
    ring
  have hInnerSum : ∀ x y : Fin s → B,
      ∑' c : Fin k → ℤ, H c x y =
        vkCoef ε x y *
          ∏ i : Fin k, (((Real.pi ^ 2 * vkA r M i / 2 : ℝ) : ℂ) *
            (VKell (((vkD x y i : ℤ) : ℝ) * VKGamma t z (i.val + 1))
              (1 / (2 * vkA r M i)) : ℂ)) := by
    intro x y
    have hfun : (fun c : Fin k → ℤ => H c x y) =
        fun c => vkCoef ε x y *
          ((∏ i : Fin k, (VKf (vkA r M i) (c i : ℝ) : ℂ)) *
            VKe (∑ j : Fin k, VKGamma t z (j.val + 1) * (c j : ℝ) *
              ((vkD x y j : ℤ) : ℝ))) := by
      funext c
      unfold H Wcc
      ring
    rw [hfun, tsum_mul_left, tsum_weighted_phase k r s M t z x y hr hM]
  calc ((∑' c : Fin k → ℤ,
        (∏ i : Fin k, VKf (vkA r M i) (c i : ℝ)) *
          ‖VKInnerA k t z B ε c‖ ^ (2 * s) : ℝ) : ℂ)
      = ∑' c : Fin k → ℤ,
          (((∏ i : Fin k, VKf (vkA r M i) (c i : ℝ)) *
            ‖VKInnerA k t z B ε c‖ ^ (2 * s) : ℝ) : ℂ) := by
          exact Complex.ofReal_tsum _
    _ = ∑' c : Fin k → ℤ, ∑ x : Fin s → B, ∑ y : Fin s → B, H c x y := by
          refine tsum_congr fun c => ?_
          exact hGc c
    _ = ∑ x : Fin s → B, ∑ y : Fin s → B, ∑' c : Fin k → ℤ, H c x y := by
          rw [tsum_finset_sum (Finset.univ : Finset (Fin s → B))
            (fun x c => ∑ y : Fin s → B, H c x y)]
          · refine Finset.sum_congr rfl fun x _ => ?_
            rw [tsum_finset_sum (Finset.univ : Finset (Fin s → B))
              (fun y c => H c x y)]
            exact fun y _ => hHsum x y
          · intro x _
            exact summable_finset_sum Finset.univ (fun y c => H c x y)
              (fun y _ => hHsum x y)
    _ = ∑ x : Fin s → B, ∑ y : Fin s → B,
          vkCoef ε x y *
            ∏ i : Fin k, (((Real.pi ^ 2 * vkA r M i / 2 : ℝ) : ℂ) *
              (VKell (((vkD x y i : ℤ) : ℝ) * VKGamma t z (i.val + 1))
                (1 / (2 * vkA r M i)) : ℂ)) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          exact hInnerSum x y



private lemma norm_phaseTerm (k : ℕ) (t z : ℝ) (b : ℕ) (c : Fin k → ℤ) :
    ‖VKPhaseTerm k t z b c‖ = 1 := by
  unfold VKPhaseTerm
  exact norm_vke _

private lemma norm_vkCoef {s : ℕ} {B : Finset ℕ} (ε : ℕ → ℂ)
    (hε : ∀ b ∈ B, ‖ε b‖ = 1) (x y : Fin s → B) :
    ‖vkCoef ε x y‖ = 1 := by
  unfold vkCoef
  rw [norm_mul, norm_prod, norm_prod]
  have hx : (∏ i : Fin s, ‖ε ((x i : B) : ℕ)‖) = 1 := by
    refine Finset.prod_eq_one fun i _ => ?_
    exact hε ((x i : B) : ℕ) (x i).2
  have hy : (∏ i : Fin s, ‖starRingEnd ℂ (ε ((y i : B) : ℕ))‖) = 1 := by
    refine Finset.prod_eq_one fun i _ => ?_
    rw [starRingEnd_apply, norm_star]
    exact hε ((y i : B) : ℕ) (y i).2
  rw [hx, hy, mul_one]

private lemma summable_G (k r s M : ℕ) (t z : ℝ) (B : Finset ℕ) (ε : ℕ → ℂ)
    (hr : 2 ≤ r) (hM : 1 ≤ M) :
    Summable (fun c : Fin k → ℤ =>
      (∏ i : Fin k, VKf (vkA r M i) (c i : ℝ)) * ‖VKInnerA k t z B ε c‖ ^ (2 * s)) := by
  let W : (Fin k → ℤ) → ℝ := fun c => ∏ i : Fin k, VKf (vkA r M i) (c i : ℝ)
  have hW : Summable W := by
    have h1 : ∀ i : Fin k, Summable (fun n : ℤ => VKf (vkA r M i) (n : ℝ)) :=
      fun i => summable_vkf _ (vkA_one_le hr hM i)
    have h2 : ∀ i : Fin k, ∀ n : ℤ, 0 ≤ VKf (vkA r M i) (n : ℝ) :=
      fun i n => vk_fourier_kernel.f_nonneg _ _ (vkA_pos hr hM i)
    exact summable_pi_prod_real k (fun i n => VKf (vkA r M i) (n : ℝ)) h1 h2
  let C : ℝ := (∑ b ∈ B, ‖ε b‖) ^ (2 * s)
  have hWnonneg : ∀ c, 0 ≤ W c := fun c =>
    Finset.prod_nonneg (fun i _ => vk_fourier_kernel.f_nonneg _ _ (vkA_pos hr hM i))
  have hGnonneg : ∀ c, 0 ≤ W c * ‖VKInnerA k t z B ε c‖ ^ (2 * s) := fun c =>
    mul_nonneg (hWnonneg c) (pow_nonneg (norm_nonneg _) _)
  have hbound : ∀ c, W c * ‖VKInnerA k t z B ε c‖ ^ (2 * s) ≤ C * W c := by
    intro c
    have hinner : ‖VKInnerA k t z B ε c‖ ≤ ∑ b ∈ B, ‖ε b‖ := by
      unfold VKInnerA
      calc ‖∑ b ∈ B, ε b * VKPhaseTerm k t z b c‖
          ≤ ∑ b ∈ B, ‖ε b * VKPhaseTerm k t z b c‖ := norm_sum_le _ _
        _ = ∑ b ∈ B, ‖ε b‖ := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [norm_mul, norm_phaseTerm, mul_one]
    have hpow : ‖VKInnerA k t z B ε c‖ ^ (2 * s) ≤ C := by
      exact pow_le_pow_left₀ (norm_nonneg _) hinner _
    calc W c * ‖VKInnerA k t z B ε c‖ ^ (2 * s) ≤ W c * C :=
          mul_le_mul_of_nonneg_left hpow (hWnonneg c)
      _ = C * W c := mul_comm _ _
  have hmaj : Summable (fun c => C * W c) := hW.mul_left C
  exact Summable.of_nonneg_of_le hGnonneg hbound hmaj

private lemma powVec_coord_bounds {k r M : ℕ} (hr : 2 ≤ r) (a : Fin r → Fin M)
    (j : Fin k) :
    (1 : ℝ) ≤ ((VKPowerVec k r M a j : ℤ) : ℝ) ∧
    ((VKPowerVec k r M a j : ℤ) : ℝ) ≤ vkA r M j := by
  have hcast : ((VKPowerVec k r M a j : ℤ) : ℝ) =
      ∑ u : Fin r, (((((a u).val + 1 : ℕ)) : ℝ) ^ (j.val + 1)) := by
    unfold VKPowerVec
    push_cast
    norm_num
  rw [hcast]
  constructor
  · have h : ∀ u : Fin r, (1 : ℝ) ≤ (((a u).val + 1 : ℕ) : ℝ) ^ (j.val + 1) := by
      intro u
      have h1 : (1 : ℝ) ≤ (((a u).val + 1 : ℕ) : ℝ) := by
        have : 1 ≤ (a u).val + 1 := by omega
        exact_mod_cast this
      exact one_le_pow₀ h1
    calc (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
      _ = ∑ _u : Fin r, (1 : ℝ) := by simp
      _ ≤ ∑ u : Fin r, ((((a u).val + 1 : ℕ) : ℝ) ^ (j.val + 1)) :=
          Finset.sum_le_sum fun u _ => h u
  · have h : ∀ u : Fin r, ((((a u).val + 1 : ℕ) : ℝ) ^ (j.val + 1)) ≤
        (M : ℝ) ^ (j.val + 1) := by
      intro u
      have hle : ((a u).val + 1 : ℕ) ≤ M := by
        have := (a u).isLt
        omega
      have hleR : (((a u).val + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hle
      exact pow_le_pow_left₀ (by positivity) hleR _
    calc ∑ u : Fin r, ((((a u).val + 1 : ℕ) : ℝ) ^ (j.val + 1))
        ≤ ∑ _u : Fin r, ((M : ℝ) ^ (j.val + 1)) := Finset.sum_le_sum fun u _ => h u
      _ = (r : ℝ) * (M : ℝ) ^ (j.val + 1) := by simp [nsmul_eq_mul]
      _ = vkA r M j := by unfold vkA; ring

private lemma VKT_le_tsum_G (k r s M : ℕ) (t z : ℝ) (B : Finset ℕ) (ε : ℕ → ℂ)
    (hr : 2 ≤ r) (hM : 1 ≤ M) :
    VKT r k M s t z B ε ≤
      ∑' c : Fin k → ℤ,
        (∏ i : Fin k, VKf (vkA r M i) (c i : ℝ)) *
          ‖VKInnerA k t z B ε c‖ ^ (2 * s) := by
  classical
  have hGsum := summable_G k r s M t z B ε hr hM
  have hGnonneg : ∀ c : Fin k → ℤ, 0 ≤
      (∏ i : Fin k, VKf (vkA r M i) (c i : ℝ)) * ‖VKInnerA k t z B ε c‖ ^ (2 * s) := by
    intro c
    exact mul_nonneg
      (Finset.prod_nonneg (fun i _ => vk_fourier_kernel.f_nonneg _ _ (vkA_pos hr hM i)))
      (pow_nonneg (norm_nonneg _) _)
  have hstep : ∑ c ∈ VKPowerImage k r M,
        ‖VKInnerA k t z B ε c‖ ^ (2 * s) ≤
      ∑ c ∈ VKPowerImage k r M,
        (∏ i : Fin k, VKf (vkA r M i) (c i : ℝ)) *
          ‖VKInnerA k t z B ε c‖ ^ (2 * s) := by
    refine Finset.sum_le_sum fun c hc => ?_
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hc
    have hf1 : ∀ i : Fin k, 1 ≤ VKf (vkA r M i) ((VKPowerVec k r M a i : ℤ) : ℝ) := by
      intro i
      exact vk_fourier_kernel.f_ge_one _ _ (vkA_one_le hr hM i)
        (powVec_coord_bounds hr a i).1 (powVec_coord_bounds hr a i).2
    have hprod1 : 1 ≤ ∏ i : Fin k, VKf (vkA r M i) ((VKPowerVec k r M a i : ℤ) : ℝ) := by
      have h := Finset.prod_le_prod (s := Finset.univ)
        (f := fun _ : Fin k => (1 : ℝ))
        (g := fun i : Fin k => VKf (vkA r M i) ((VKPowerVec k r M a i : ℤ) : ℝ))
        (fun i _ => zero_le_one) (fun i _ => hf1 i)
      simpa using h
    have hnn : 0 ≤ ‖VKInnerA k t z B (ε := ε) (c := VKPowerVec k r M a)‖ ^ (2 * s) :=
      pow_nonneg (norm_nonneg _) _
    have := mul_le_mul_of_nonneg_right hprod1 hnn
    simpa using this
  calc VKT r k M s t z B ε
      = ∑ c ∈ VKPowerImage k r M, ‖VKInnerA k t z B ε c‖ ^ (2 * s) := rfl
    _ ≤ ∑ c ∈ VKPowerImage k r M,
          (∏ i : Fin k, VKf (vkA r M i) (c i : ℝ)) *
            ‖VKInnerA k t z B ε c‖ ^ (2 * s) := hstep
    _ ≤ ∑' c : Fin k → ℤ,
          (∏ i : Fin k, VKf (vkA r M i) (c i : ℝ)) *
            ‖VKInnerA k t z B ε c‖ ^ (2 * s) :=
        sum_le_tsum (VKPowerImage k r M) (fun c _ => hGnonneg c) hGsum

private lemma analytic_bound (k r s M : ℕ) (t z : ℝ) (B : Finset ℕ) (ε : ℕ → ℂ)
    (hr : 2 ≤ r) (hM : 1 ≤ M) (hε : ∀ b ∈ B, ‖ε b‖ = 1) :
    VKT r k M s t z B ε ≤
      (∏ i : Fin k, (Real.pi ^ 2 * vkA r M i / 2)) *
        ∑ x : Fin s → B, ∑ y : Fin s → B,
          ∏ i : Fin k, VKell (((vkD x y i : ℤ) : ℝ) * VKGamma t z (i.val + 1))
            (1 / (2 * vkA r M i)) := by
  have hGsum := summable_G k r s M t z B ε hr hM
  have hGnonneg : ∀ c : Fin k → ℤ, 0 ≤
      (∏ i : Fin k, VKf (vkA r M i) (c i : ℝ)) * ‖VKInnerA k t z B ε c‖ ^ (2 * s) := by
    intro c
    exact mul_nonneg
      (Finset.prod_nonneg (fun i _ => vk_fourier_kernel.f_nonneg _ _ (vkA_pos hr hM i)))
      (pow_nonneg (norm_nonneg _) _)
  have hcast := tsum_G_eq k r s M t z B ε hr hM
  have hnorm_sum : ‖((∑' c : Fin k → ℤ,
        (∏ i : Fin k, VKf (vkA r M i) (c i : ℝ)) *
          ‖VKInnerA k t z B ε c‖ ^ (2 * s) : ℝ) : ℂ)‖ =
      ∑' c : Fin k → ℤ,
        (∏ i : Fin k, VKf (vkA r M i) (c i : ℝ)) *
          ‖VKInnerA k t z B ε c‖ ^ (2 * s) := by
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (tsum_nonneg hGnonneg)]
  have hbound : ‖((∑' c : Fin k → ℤ,
        (∏ i : Fin k, VKf (vkA r M i) (c i : ℝ)) *
          ‖VKInnerA k t z B ε c‖ ^ (2 * s) : ℝ) : ℂ)‖ ≤
      (∏ i : Fin k, (Real.pi ^ 2 * vkA r M i / 2)) *
        ∑ x : Fin s → B, ∑ y : Fin s → B,
          ∏ i : Fin k, VKell (((vkD x y i : ℤ) : ℝ) * VKGamma t z (i.val + 1))
            (1 / (2 * vkA r M i)) := by
    rw [hcast]
    have htri : ‖∑ x : Fin s → B, ∑ y : Fin s → B,
          vkCoef ε x y *
            ∏ i : Fin k, (((Real.pi ^ 2 * vkA r M i / 2 : ℝ) : ℂ) *
              (VKell (((vkD x y i : ℤ) : ℝ) * VKGamma t z (i.val + 1))
                (1 / (2 * vkA r M i)) : ℂ))‖ ≤
        ∑ x : Fin s → B, ∑ y : Fin s → B,
          ‖vkCoef ε x y *
            ∏ i : Fin k, (((Real.pi ^ 2 * vkA r M i / 2 : ℝ) : ℂ) *
              (VKell (((vkD x y i : ℤ) : ℝ) * VKGamma t z (i.val + 1))
                (1 / (2 * vkA r M i)) : ℂ))‖ := by
      calc ‖∑ x : Fin s → B, ∑ y : Fin s → B, _‖
          ≤ ∑ x : Fin s → B, ‖∑ y : Fin s → B, _‖ := norm_sum_le _ _
        _ ≤ ∑ x : Fin s → B, ∑ y : Fin s → B, ‖_‖ :=
            Finset.sum_le_sum fun x _ => norm_sum_le _ _
    refine le_trans htri ?_
    have hterm : ∀ (x y : Fin s → B),
        ‖vkCoef ε x y *
            ∏ i : Fin k, (((Real.pi ^ 2 * vkA r M i / 2 : ℝ) : ℂ) *
              (VKell (((vkD x y i : ℤ) : ℝ) * VKGamma t z (i.val + 1))
                (1 / (2 * vkA r M i)) : ℂ))‖ =
        ∏ i : Fin k, ((Real.pi ^ 2 * vkA r M i / 2) *
              VKell (((vkD x y i : ℤ) : ℝ) * VKGamma t z (i.val + 1))
                (1 / (2 * vkA r M i))) := by
      intro x y
      rw [norm_mul, norm_vkCoef ε hε x y, one_mul, norm_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hc0 : 0 ≤ Real.pi ^ 2 * vkA r M i / 2 :=
        div_nonneg (mul_nonneg (sq_nonneg _) (le_of_lt (vkA_pos hr hM i))) (by norm_num)
      have hK0 : 0 ≤ VKell (((vkD x y i : ℤ) : ℝ) * VKGamma t z (i.val + 1))
          (1 / (2 * vkA r M i)) := vk_fourier_kernel.ell_nonneg _ _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc0,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hK0]
    simp_rw [hterm]
    calc ∑ x : Fin s → B, ∑ y : Fin s → B,
          ∏ i : Fin k, ((Real.pi ^ 2 * vkA r M i / 2) *
            VKell (((vkD x y i : ℤ) : ℝ) * VKGamma t z (i.val + 1))
              (1 / (2 * vkA r M i)))
        = ∑ x : Fin s → B, ∑ y : Fin s → B,
            (∏ i : Fin k, (Real.pi ^ 2 * vkA r M i / 2)) *
              (∏ i : Fin k, VKell (((vkD x y i : ℤ) : ℝ) * VKGamma t z (i.val + 1))
                (1 / (2 * vkA r M i))) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.prod_mul_distrib]
      _ = (∏ i : Fin k, (Real.pi ^ 2 * vkA r M i / 2)) *
            ∑ x : Fin s → B, ∑ y : Fin s → B,
              ∏ i : Fin k, VKell (((vkD x y i : ℤ) : ℝ) * VKGamma t z (i.val + 1))
                (1 / (2 * vkA r M i)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
    exact le_rfl
  calc VKT r k M s t z B ε
      ≤ ∑' c : Fin k → ℤ,
          (∏ i : Fin k, VKf (vkA r M i) (c i : ℝ)) *
            ‖VKInnerA k t z B ε c‖ ^ (2 * s) := VKT_le_tsum_G k r s M t z B ε hr hM
    _ = ‖((∑' c : Fin k → ℤ,
          (∏ i : Fin k, VKf (vkA r M i) (c i : ℝ)) *
            ‖VKInnerA k t z B ε c‖ ^ (2 * s) : ℝ) : ℂ)‖ := hnorm_sum.symm
    _ ≤ _ := hbound

/-! ### Counting bound -/

private def vkJ (k h g : ℕ) : Finset (Fin k) :=
  Finset.univ.filter (fun i : Fin k => h ≤ i.val + 1 ∧ i.val + 1 ≤ g)

private def vkDset (M : ℕ) (M2 t z : ℝ) (r s j : ℕ) : Finset ℤ :=
  (Finset.Icc (-((⌊(s : ℝ) * M2 ^ j - 1⌋₊ : ℤ))) (⌊(s : ℝ) * M2 ^ j - 1⌋₊ : ℤ)).filter
    (fun d : ℤ => VKNearestIntDist ((d : ℝ) * |VKGamma t z j|)
      < 1 / (2 * (r : ℝ) * (M : ℝ) ^ j))

private lemma vkDset_card_le (N : ℕ) (hN : 1 ≤ N) (t : ℝ) (ht : (N : ℝ) ≤ t)
    (M : ℕ) (hM : 1 ≤ M) (M2 : ℝ) (hM2 : 1 ≤ M2) (hM2N : M2 ≤ N)
    (r s j : ℕ) (hr : 2 ≤ r) (hs : 2 ≤ s) (hj : 1 ≤ j)
    (z : ℝ) (hz1 : (N : ℝ) ≤ z) (hz2 : z ≤ 2 * (N : ℝ)) :
    (vkDset M M2 t z r s j).card ≤ VKWeight N (M : ℝ) M2 t r s j :=
  vk_count_bound.diff_card_le_weight N hN t ht M hM M2 hM2 hM2N r s j hr hs hj z hz1 hz2

private lemma vkPowSumB_eq_natCast {s : ℕ} {B : Finset ℕ} (x : Fin s → B) (e : ℕ) :
    vkPowSumB x e = ((∑ i : Fin s, (((x i : B) : ℕ) ^ e)) : ℤ) := by
  unfold vkPowSumB
  push_cast
  rfl

private lemma vkD_abs_lt {s : ℕ} {B : Finset ℕ} (x y : Fin s → B) {M2 : ℝ}
    (hb : ∀ b ∈ B, 1 ≤ b ∧ (b : ℝ) ≤ M2) (hM2 : 1 ≤ M2) (hs : 2 ≤ s) (e : ℕ) :
    |(((vkPowSumB x e - vkPowSumB y e : ℤ) : ℝ))| < (s : ℝ) * M2 ^ e - 1 := by
  have hbound : ∀ w : Fin s → B,
      (s : ℝ) ≤ ∑ u : Fin s, ((((w u : B) : ℕ) : ℝ) ^ e) ∧
      ∑ u : Fin s, ((((w u : B) : ℕ) : ℝ) ^ e) ≤ (s : ℝ) * M2 ^ e := by
    intro w
    constructor
    · calc (s : ℝ) = ∑ _u : Fin s, (1 : ℝ) := by simp
        _ ≤ ∑ u : Fin s, ((((w u : B) : ℕ) : ℝ) ^ e) := by
            refine Finset.sum_le_sum fun u _ => ?_
            have h1 : (1 : ℝ) ≤ (((w u : B) : ℕ) : ℝ) := by
              exact_mod_cast (hb _ (w u).2).1
            exact one_le_pow₀ h1
    · calc ∑ u : Fin s, ((((w u : B) : ℕ) : ℝ) ^ e)
          ≤ ∑ _u : Fin s, M2 ^ e := by
            refine Finset.sum_le_sum fun u _ => ?_
            have hb1 : ((((w u : B) : ℕ) : ℝ)) ≤ M2 := (hb _ (w u).2).2
            have h0 : (0 : ℝ) ≤ (((w u : B) : ℕ) : ℝ) := by positivity
            exact pow_le_pow_left₀ h0 hb1 e
        _ = (s : ℝ) * M2 ^ e := by simp [nsmul_eq_mul]
  have hx := hbound x
  have hy := hbound y
  have hdx := vkPowSumB_cast x e
  have hdy := vkPowSumB_cast y e
  have hd : ((vkPowSumB x e - vkPowSumB y e : ℤ) : ℝ) =
      (∑ u : Fin s, ((((x u : B) : ℕ) : ℝ) ^ e)) -
        (∑ u : Fin s, ((((y u : B) : ℕ) : ℝ) ^ e)) := by
    rw [Int.cast_sub, hdx, hdy]
  rw [hd]
  have hsR : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hlt : (s : ℝ) * M2 ^ e - (s : ℝ) < (s : ℝ) * M2 ^ e - 1 := by linarith
  refine lt_of_le_of_lt (abs_le.mpr ⟨?_, ?_⟩) hlt
  · linarith [hx.1, hy.2]
  · linarith [hx.2, hy.1]

private lemma int_le_floor_of_lt {d : ℤ} {X : ℝ} (hX : 0 ≤ X) (h : (d : ℝ) < X) :
    d ≤ (⌊X⌋₊ : ℤ) := by
  by_cases hd : 0 ≤ d
  · have hreal : ((d.toNat : ℕ) : ℝ) = (d : ℝ) := by
      exact_mod_cast (Int.toNat_of_nonneg hd)
    have hle : ((d.toNat : ℕ) : ℝ) ≤ X := by linarith
    have hnat : d.toNat ≤ ⌊X⌋₊ := Nat.le_floor hle
    have hd_eq : d = (d.toNat : ℤ) := (Int.toNat_of_nonneg hd).symm
    rw [hd_eq]
    exact_mod_cast hnat
  · push_neg at hd
    have hK : (0 : ℤ) ≤ (⌊X⌋₊ : ℤ) := by exact_mod_cast Nat.zero_le _
    linarith

private lemma int_abs_le_floor {d : ℤ} {X : ℝ} (hX0 : 0 ≤ X) (h : |(d : ℝ)| < X) :
    -((⌊X⌋₊ : ℤ)) ≤ d ∧ d ≤ (⌊X⌋₊ : ℤ) := by
  have hup : d ≤ (⌊X⌋₊ : ℤ) := int_le_floor_of_lt hX0 (abs_lt.mp h).2
  have hdown : -d ≤ (⌊X⌋₊ : ℤ) := by
    refine int_le_floor_of_lt hX0 ?_
    have h2 : |((-d : ℤ) : ℝ)| = |(d : ℝ)| := by
      simp only [Int.cast_neg, abs_neg]
    have h3 : |((-d : ℤ) : ℝ)| < X := by
      rw [h2]; exact h
    have h4 : ((-d : ℤ) : ℝ) ≤ |((-d : ℤ) : ℝ)| := le_abs_self _
    linarith
  constructor <;> linarith

private lemma vkD_mem_vkDset {s : ℕ} {B : Finset ℕ} (x y : Fin s → B) {M2 : ℝ}
    (hb : ∀ b ∈ B, 1 ≤ b ∧ (b : ℝ) ≤ M2) (hM2 : 1 ≤ M2) (hs : 2 ≤ s)
    (M : ℕ) (hM : 1 ≤ M) (t z : ℝ) (r : ℕ) (hr : 2 ≤ r) (e : ℕ) (he : 1 ≤ e)
    (hclose : VKNearestIntDist
      (((vkPowSumB x e - vkPowSumB y e : ℤ) : ℝ) * |VKGamma t z e|)
      < 1 / (2 * (r : ℝ) * (M : ℝ) ^ e)) :
    (vkPowSumB x e - vkPowSumB y e) ∈ vkDset M M2 t z r s e := by
  have hM2pos : 0 < M2 := by linarith
  have hX : 0 ≤ (s : ℝ) * M2 ^ e - 1 := by
    have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
    have hpow : (1 : ℝ) ≤ M2 ^ e := one_le_pow₀ hM2
    nlinarith
  have habs := vkD_abs_lt x y hb hM2 hs e
  have hfloor := int_abs_le_floor hX habs
  rw [vkDset, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨hfloor, hclose⟩

private lemma vkell_eq_zero_of_not_mem_vkDset {s k : ℕ} {B : Finset ℕ}
    (x y : Fin s → B) {M2 : ℝ}
    (hb : ∀ b ∈ B, 1 ≤ b ∧ (b : ℝ) ≤ M2) (hM2 : 1 ≤ M2) (hs : 2 ≤ s)
    (M : ℕ) (hM : 1 ≤ M) (t z : ℝ) (r : ℕ) (hr : 2 ≤ r)
    (i : Fin k) (hnot : (vkPowSumB x (i.val + 1) - vkPowSumB y (i.val + 1)) ∉
      vkDset M M2 t z r s (i.val + 1)) :
    VKell (((vkPowSumB x (i.val + 1) - vkPowSumB y (i.val + 1) : ℤ) : ℝ) *
        VKGamma t z (i.val + 1)) (1 / (2 * vkA r M i)) = 0 := by
  have hA1 := vkA_one_le (k := k) hr hM i
  have hw : 0 < 1 / (2 * vkA r M i) := by positivity
  have hw_eq : 1 / (2 * vkA r M i) = 1 / (2 * (r : ℝ) * (M : ℝ) ^ (i.val + 1)) := by
    unfold vkA
    ring
  have hM2pos : 0 < M2 := by linarith
  have hX : 0 ≤ (s : ℝ) * M2 ^ (i.val + 1) - 1 := by
    have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
    have hpow : (1 : ℝ) ≤ M2 ^ (i.val + 1) := one_le_pow₀ hM2
    nlinarith
  have habs := vkD_abs_lt x y hb hM2 hs (i.val + 1)
  have hfloor := int_abs_le_floor hX habs
  have hmem_icc : (vkPowSumB x (i.val + 1) - vkPowSumB y (i.val + 1)) ∈
      Finset.Icc (-((⌊(s : ℝ) * M2 ^ (i.val + 1) - 1⌋₊ : ℤ)))
        (⌊(s : ℝ) * M2 ^ (i.val + 1) - 1⌋₊ : ℤ) := Finset.mem_Icc.mpr hfloor
  have hnot_close : ¬ VKNearestIntDist
      (((vkPowSumB x (i.val + 1) - vkPowSumB y (i.val + 1) : ℤ) : ℝ) *
        |VKGamma t z (i.val + 1)|)
      < 1 / (2 * (r : ℝ) * (M : ℝ) ^ (i.val + 1)) := by
    intro hc
    apply hnot
    rw [vkDset, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨hfloor, hc⟩
  push_neg at hnot_close
  have hzero_abs : VKell (((vkPowSumB x (i.val + 1) - vkPowSumB y (i.val + 1) : ℤ) : ℝ) *
        |VKGamma t z (i.val + 1)|) (1 / (2 * vkA r M i)) = 0 := by
    apply vkell_eq_zero_of_ge hw
    rw [hw_eq]
    exact hnot_close
  rw [vkell_abs_mul]
  exact hzero_abs

private def vkFiber (s : ℕ) {B : Finset ℕ} {k h g : ℕ}
    (dvec : ↥(vkJ k h g) → ℤ) : Finset ((Fin s → B) × (Fin s → B)) :=
  Finset.univ.filter (fun xy => ∀ i : ↥(vkJ k h g), vkD xy.1 xy.2 i.1 = dvec i)

private lemma fiber_card_le_incomplete (s k h g : ℕ)
    (hh : 1 ≤ h) (hhg : h ≤ g) (hg : g ≤ k) (B : Finset ℕ)
    (dvec : ↥(vkJ k h g) → ℤ) :
    (vkFiber (B := B) s dvec).card ≤ VKIncompleteCount s g h B := by
  classical
  let J := vkJ k h g
  let n := Fintype.card J
  let eJ : J ≃ Fin n := Fintype.equivFin J
  let f : Fin n → (Fin s → B) → ℤ := fun m x => vkPowSumB x ((eJ.symm m).1.val + 1)
  let w : Fin n → ℤ := fun m => dvec (eJ.symm m)
  let Pw : ((Fin s → B) × (Fin s → B)) → Prop := fun xy =>
    xy.1 ∈ (Finset.univ : Finset (Fin s → B)) ∧
      xy.2 ∈ (Finset.univ : Finset (Fin s → B)) ∧
      ∀ m : Fin n, f m xy.1 - f m xy.2 = w m
  let P0 : ((Fin s → B) × (Fin s → B)) → Prop := fun xy =>
    xy.1 ∈ (Finset.univ : Finset (Fin s → B)) ∧
      xy.2 ∈ (Finset.univ : Finset (Fin s → B)) ∧
      ∀ m : Fin n, f m xy.1 - f m xy.2 = 0
  have hzrd := vk_zrd n (Fin s → B) f Finset.univ w
  have hleft : cardSub Pw = (vkFiber (B := B) s dvec).card := by
    let Q : ((Fin s → B) × (Fin s → B)) → Prop := fun xy =>
      xy ∈ vkFiber (B := B) s dvec
    have hiff : ∀ xy, Pw xy ↔ Q xy := by
      intro xy
      constructor
      · intro hP
        rcases hP with ⟨_, _, hm⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        intro i
        have hmi := hm (eJ i)
        have hsymm : eJ.symm (eJ i) = i := eJ.symm_apply_apply i
        simpa [f, vkD, w, hsymm] using hmi
      · intro hQ
        have hmQ : ∀ i : ↥(vkJ k h g), vkD xy.1 xy.2 i.1 = dvec i := by
          simpa [Q, vkFiber, Finset.mem_univ] using hQ
        refine ⟨Finset.mem_univ _, Finset.mem_univ _, fun m => ?_⟩
        have hm := hmQ (eJ.symm m)
        have hf : f m xy.1 - f m xy.2 = vkD xy.1 xy.2 (eJ.symm m).1 := by
          simp [f, vkD]
        rw [hf]
        simpa [w] using hm
    have hcard : cardSub Pw = cardSub Q :=
      @Fintype.card_congr _ _ (Subtype.fintype Pw) (Subtype.fintype Q)
        (Equiv.subtypeEquivRight hiff)
    have hcoe : cardSub Q = (vkFiber (B := B) s dvec).card :=
      @Fintype.card_coe _ (vkFiber (B := B) s dvec) (Subtype.fintype Q)
    exact hcard.trans hcoe
  have hright : cardSub P0 = VKIncompleteCount s g h B := by
    unfold VKIncompleteCount
    let Q0 : ((Fin s → B) × (Fin s → B)) → Prop := fun xy =>
      ∀ j ∈ Finset.Icc h g,
        ∑ i : Fin s, (((xy.1 i : B) : ℕ) ^ j) = ∑ i : Fin s, (((xy.2 i : B) : ℕ) ^ j)
    have hiff : ∀ xy, P0 xy ↔ Q0 xy := by
      intro xy
      constructor
      · rintro ⟨_, _, hzero⟩ j hj
        obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
        have hjx : j - 1 < k := by omega
        let i0 : Fin k := ⟨j - 1, hjx⟩
        have hi0J : i0 ∈ J := by
          change i0 ∈ vkJ k h g
          rw [vkJ, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have hval : i0.val + 1 = j := by simp [i0]; omega
          rw [hval]; exact ⟨hj1, hj2⟩
        let iJ : J := ⟨i0, hi0J⟩
        have hm := hzero (eJ iJ)
        have hsymm : eJ.symm (eJ iJ) = iJ := eJ.symm_apply_apply iJ
        have hexp : iJ.1.val + 1 = j := by
          change i0.val + 1 = j
          simp [i0]; omega
        have hsub : vkPowSumB xy.1 j - vkPowSumB xy.2 j = 0 := by
          simpa [f, hsymm, hexp] using hm
        rw [vkPowSumB_eq_natCast, vkPowSumB_eq_natCast, sub_eq_zero] at hsub
        exact_mod_cast hsub
      · intro hQ
        refine ⟨Finset.mem_univ _, Finset.mem_univ _, fun m => ?_⟩
        have hmem : (eJ.symm m).1.val + 1 ∈ Finset.Icc h g := by
          have hJmem : (eJ.symm m).1 ∈ J := (eJ.symm m).2
          have hfilt : h ≤ (eJ.symm m).1.val + 1 ∧ (eJ.symm m).1.val + 1 ≤ g := by
            have := (Finset.mem_filter.mp (by
              change (eJ.symm m).1 ∈ vkJ k h g at hJmem
              exact hJmem)).2
            exact this
          exact Finset.mem_Icc.mpr hfilt
        have hEqNat := hQ ((eJ.symm m).1.val + 1) hmem
        have hsub : vkPowSumB xy.1 ((eJ.symm m).1.val + 1) =
            vkPowSumB xy.2 ((eJ.symm m).1.val + 1) := by
          rw [vkPowSumB_eq_natCast, vkPowSumB_eq_natCast]
          exact_mod_cast hEqNat
        simp only [f]
        exact sub_eq_zero.mpr hsub
    exact @Fintype.card_congr _ _ (Subtype.fintype P0) (Subtype.fintype Q0)
      (Equiv.subtypeEquivRight hiff)
  dsimp only [cardSub, Pw, P0] at hleft hright
  rw [hleft, hright] at hzrd
  exact hzrd

private lemma prod_vkJ_eq (k h g : ℕ) (hh : 1 ≤ h) (hg : g ≤ k) (f : ℕ → ℝ) :
    (∏ i : ↥(vkJ k h g), f (i.1.val + 1)) = ∏ j ∈ Finset.Icc h g, f j := by
  classical
  rw [Finset.prod_coe_sort (vkJ k h g) (fun j : Fin k => f (j.val + 1))]
  refine Finset.prod_bij (fun i _ => i.val + 1) ?_ ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_Icc.mpr (Finset.mem_filter.mp hi).2
  · intro i1 _ i2 _ heq
    dsimp only at heq
    exact Fin.ext (by omega)
  · intro j hj
    obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
    have hjx : j - 1 < k := by omega
    refine ⟨⟨j - 1, hjx⟩, ?_, ?_⟩
    · rw [vkJ, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hval : j - 1 + 1 = j := by omega
      rw [hval]
      exact Finset.mem_Icc.mp hj
    · simp only
      omega
  · intro i _
    rfl

private lemma count_sum_le (N : ℕ) (hN : 1 ≤ N) (t : ℝ) (ht : (N : ℝ) ≤ t)
    (k r s : ℕ) (hk : 2 ≤ k) (hr : 2 ≤ r) (hs : 2 ≤ s)
    (h g : ℕ) (hh : 1 ≤ h) (hhg : h ≤ g) (hg : g ≤ k)
    (M : ℕ) (hM : 1 ≤ M) (M2 : ℝ) (hM2 : 1 ≤ M2) (hM2N : M2 ≤ N)
    (B : Finset ℕ) (hb : ∀ b ∈ B, 1 ≤ b ∧ (b : ℝ) ≤ M2)
    (z : ℝ) (hz1 : (N : ℝ) ≤ z) (hz2 : z ≤ 2 * (N : ℝ)) :
    (∑ x : Fin s → B, ∑ y : Fin s → B,
        ∏ i : Fin k, VKell (((vkD x y i : ℤ) : ℝ) * VKGamma t z (i.val + 1))
          (1 / (2 * vkA r M i)))
      ≤ (VKIncompleteCount s g h B : ℝ) *
          ∏ j ∈ Finset.Icc h g, VKWeight N (M : ℝ) M2 t r s j := by
  classical
  let J := vkJ k h g
  let ell : (Fin s → B) → (Fin s → B) → Fin k → ℝ := fun x y i =>
    VKell (((vkD x y i : ℤ) : ℝ) * VKGamma t z (i.val + 1)) (1 / (2 * vkA r M i))
  let ellJ : (Fin s → B) → (Fin s → B) → ↥J → ℝ := fun x y i => ell x y i.1
  let vvec : (Fin s → B) → (Fin s → B) → ↥J → ℤ := fun x y i => vkD x y i.1
  let D : ↥J → Finset ℤ := fun i => vkDset M M2 t z r s (i.1.val + 1)
  let DJ : Finset (↥J → ℤ) := Fintype.piFinset D
  have hwpos : ∀ i : Fin k, 0 < 1 / (2 * vkA r M i) := by
    intro i
    have hA := vkA_pos (k := k) hr hM i
    positivity
  have hell_nonneg : ∀ (x y : Fin s → B) (i : Fin k), 0 ≤ ell x y i := by
    intro x y i
    exact vk_fourier_kernel.ell_nonneg _ _
  have hell_le_one : ∀ (x y : Fin s → B) (i : Fin k), ell x y i ≤ 1 := by
    intro x y i
    exact vk_fourier_kernel.ell_le_one _ _ (hwpos i)
  -- dropping factors outside J
  have hdrop : ∀ x y : Fin s → B,
      (∏ i : Fin k, ell x y i) ≤ ∏ i : ↥J, ellJ x y i := by
    intro x y
    have hsplit := Finset.prod_sdiff (s₁ := J) (s₂ := Finset.univ)
      (Finset.subset_univ J) (f := fun i : Fin k => ell x y i)
    have hnonnegJ : 0 ≤ ∏ i ∈ J, ell x y i :=
      Finset.prod_nonneg fun i _ => hell_nonneg x y i
    have hcomp_nonneg : 0 ≤ ∏ i ∈ Finset.univ \ J, ell x y i :=
      Finset.prod_nonneg fun i _ => hell_nonneg x y i
    have hcomp_le_one : (∏ i ∈ Finset.univ \ J, ell x y i) ≤ 1 := by
      refine Finset.prod_le_one (fun i _ => hell_nonneg x y i) ?_
      intro i _
      exact hell_le_one x y i
    calc (∏ i : Fin k, ell x y i)
        = ∏ i ∈ Finset.univ, ell x y i := by simp
      _ = (∏ i ∈ Finset.univ \ J, ell x y i) * ∏ i ∈ J, ell x y i := hsplit.symm
      _ ≤ 1 * ∏ i ∈ J, ell x y i := mul_le_mul_of_nonneg_right hcomp_le_one hnonnegJ
      _ = ∏ i ∈ J, ell x y i := one_mul _
      _ = ∏ i : ↥J, ellJ x y i := by
          rw [Finset.prod_coe_sort J (fun i : Fin k => ell x y i)]
  -- grouping by difference vectors
  have hpt : ∀ x y : Fin s → B,
      (∏ i : ↥J, ellJ x y i) =
        ∑ d ∈ DJ, if vvec x y = d then (∏ i : ↥J, ellJ x y i) else 0 := by
    intro x y
    by_cases hv : vvec x y ∈ DJ
    · rw [Finset.sum_ite_eq DJ (vvec x y) (fun _ => ∏ i : ↥J, ellJ x y i), if_pos hv]
    · rw [Finset.sum_ite_eq DJ (vvec x y) (fun _ => ∏ i : ↥J, ellJ x y i), if_neg hv]
      have hnotmem : ∃ i : ↥J, vvec x y i ∉ D i := by
        by_contra hcon
        push_neg at hcon
        exact hv (Fintype.mem_piFinset.mpr hcon)
      obtain ⟨i, hi⟩ := hnotmem
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      have hnot' : (vkPowSumB x (i.1.val + 1) - vkPowSumB y (i.1.val + 1)) ∉
          vkDset M M2 t z r s (i.1.val + 1) := by
        simpa [D, vvec, vkD] using hi
      have hzero := vkell_eq_zero_of_not_mem_vkDset x y hb hM2 hs M hM t z r hr i.1 hnot'
      simpa [ellJ, ell, vkD] using hzero
  -- pull out one fixed vector
  have hinner : ∀ d : ↥J → ℤ,
      (∑ x : Fin s → B, ∑ y : Fin s → B,
          if vvec x y = d then (∏ i : ↥J, ellJ x y i) else 0)
        = ((vkFiber (B := B) s d).card : ℝ) *
            ∏ i : ↥J, VKell (((d i : ℤ) : ℝ) * VKGamma t z (i.1.val + 1))
              (1 / (2 * vkA r M i.1)) := by
    intro d
    let Ld : ℝ := ∏ i : ↥J, VKell (((d i : ℤ) : ℝ) * VKGamma t z (i.1.val + 1))
      (1 / (2 * vkA r M i.1))
    have hLnnonneg : 0 ≤ Ld :=
      Finset.prod_nonneg fun i _ => vk_fourier_kernel.ell_nonneg _ _
    have hsum_prod : (∑ x : Fin s → B, ∑ y : Fin s → B,
          if vvec x y = d then (∏ i : ↥J, ellJ x y i) else 0) =
        ∑ xy : (Fin s → B) × (Fin s → B),
          if vvec xy.1 xy.2 = d then (∏ i : ↥J, ellJ xy.1 xy.2 i) else 0 := by
      rw [Fintype.sum_prod_type]
    have h_eq_ld : ∀ xy : (Fin s → B) × (Fin s → B),
        (if vvec xy.1 xy.2 = d then (∏ i : ↥J, ellJ xy.1 xy.2 i) else 0) =
        (if vvec xy.1 xy.2 = d then (1 : ℝ) else 0) * Ld := by
      intro xy
      by_cases hc : vvec xy.1 xy.2 = d
      · rw [if_pos hc, if_pos hc, one_mul]
        simp only [Ld, ellJ, ell]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hi : vkD xy.1 xy.2 i.1 = d i := congrFun hc i
        rw [hi]
      · rw [if_neg hc, if_neg hc, zero_mul]
    have hsum1 : (∑ xy : (Fin s → B) × (Fin s → B),
          if vvec xy.1 xy.2 = d then (1 : ℝ) else 0) =
        ((vkFiber (B := B) s d).card : ℝ) := by
      have hbo := Finset.sum_boole
        (p := fun xy : (Fin s → B) × (Fin s → B) => vvec xy.1 xy.2 = d)
        (s := Finset.univ) (α := ℝ)
      have hfilt : Finset.univ.filter (fun xy : (Fin s → B) × (Fin s → B) =>
          vvec xy.1 xy.2 = d) = vkFiber (B := B) s d := by
        ext xy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, vkFiber]
        constructor
        · intro h i
          exact congrFun h i
        · intro h
          funext i
          exact h i
      simpa [hfilt] using hbo
    calc (∑ x : Fin s → B, ∑ y : Fin s → B,
          if vvec x y = d then (∏ i : ↥J, ellJ x y i) else 0)
        = ∑ xy : (Fin s → B) × (Fin s → B),
          if vvec xy.1 xy.2 = d then (∏ i : ↥J, ellJ xy.1 xy.2 i) else 0 := hsum_prod
      _ = ∑ xy : (Fin s → B) × (Fin s → B),
          (if vvec xy.1 xy.2 = d then (1 : ℝ) else 0) * Ld := by
            refine Finset.sum_congr rfl fun xy _ => h_eq_ld xy
      _ = (∑ xy : (Fin s → B) × (Fin s → B),
          if vvec xy.1 xy.2 = d then (1 : ℝ) else 0) * Ld := by
            rw [Finset.sum_mul]
      _ = ((vkFiber (B := B) s d).card : ℝ) * Ld := by rw [hsum1]
  -- main calculation
  have hSJ : (∑ x : Fin s → B, ∑ y : Fin s → B, ∏ i : ↥J, ellJ x y i)
      ≤ (VKIncompleteCount s g h B : ℝ) *
          ∏ i : ↥J, VKWeight N (M : ℝ) M2 t r s (i.1.val + 1) := by
    calc (∑ x : Fin s → B, ∑ y : Fin s → B, ∏ i : ↥J, ellJ x y i)
        = ∑ x : Fin s → B, ∑ y : Fin s → B,
            ∑ d ∈ DJ, if vvec x y = d then (∏ i : ↥J, ellJ x y i) else 0 := by
              refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
              exact hpt x y
      _ = ∑ x : Fin s → B, ∑ d ∈ DJ, ∑ y : Fin s → B,
            if vvec x y = d then (∏ i : ↥J, ellJ x y i) else 0 := by
              refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ d ∈ DJ, ∑ x : Fin s → B, ∑ y : Fin s → B,
            if vvec x y = d then (∏ i : ↥J, ellJ x y i) else 0 := Finset.sum_comm
      _ ≤ ∑ d ∈ DJ, (VKIncompleteCount s g h B : ℝ) *
            ∏ i : ↥J, VKell (((d i : ℤ) : ℝ) * VKGamma t z (i.1.val + 1))
              (1 / (2 * vkA r M i.1)) := by
            refine Finset.sum_le_sum fun d _ => ?_
            rw [hinner d]
            have hcard := fiber_card_le_incomplete s k h g hh hhg hg B d
            have hcardR : ((vkFiber (B := B) s d).card : ℝ) ≤
                (VKIncompleteCount s g h B : ℝ) := by exact_mod_cast hcard
            have hLnonneg : 0 ≤ ∏ i : ↥J,
                VKell (((d i : ℤ) : ℝ) * VKGamma t z (i.1.val + 1))
                  (1 / (2 * vkA r M i.1)) :=
              Finset.prod_nonneg fun i _ => vk_fourier_kernel.ell_nonneg _ _
            exact mul_le_mul_of_nonneg_right hcardR hLnonneg
      _ = (VKIncompleteCount s g h B : ℝ) *
            ∑ d ∈ DJ, ∏ i : ↥J, VKell (((d i : ℤ) : ℝ) * VKGamma t z (i.1.val + 1))
              (1 / (2 * vkA r M i.1)) := by
            rw [Finset.mul_sum]
      _ ≤ (VKIncompleteCount s g h B : ℝ) *
            ∏ i : ↥J, VKWeight N (M : ℝ) M2 t r s (i.1.val + 1) := by
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            have hprod_le_card : (∑ d ∈ DJ, ∏ i : ↥J,
                VKell (((d i : ℤ) : ℝ) * VKGamma t z (i.1.val + 1))
                  (1 / (2 * vkA r M i.1))) ≤ (DJ.card : ℝ) := by
              calc (∑ d ∈ DJ, ∏ i : ↥J,
                  VKell (((d i : ℤ) : ℝ) * VKGamma t z (i.1.val + 1))
                    (1 / (2 * vkA r M i.1)))
                  ≤ ∑ d ∈ DJ, (1 : ℝ) := by
                    refine Finset.sum_le_sum fun d _ => ?_
                    refine Finset.prod_le_one (fun i _ => vk_fourier_kernel.ell_nonneg _ _) ?_
                    intro i _
                    exact vk_fourier_kernel.ell_le_one _ _ (by
                      have hA := vkA_pos (k := k) hr hM i.1
                      positivity)
                _ = (DJ.card : ℝ) := by simp
            have hcardDJ : (DJ.card : ℝ) = ∏ i : ↥J, ((D i).card : ℝ) := by
              rw [show DJ = Fintype.piFinset D from rfl, Fintype.card_piFinset]
              simp
            have hDle : (∏ i : ↥J, ((D i).card : ℝ)) ≤
                ∏ i : ↥J, VKWeight N (M : ℝ) M2 t r s (i.1.val + 1) := by
              refine Finset.prod_le_prod (fun i _ => Nat.cast_nonneg _) ?_
              intro i _
              have hJmem : i.1 ∈ vkJ k h g := by simpa [J] using i.2
              have hfilt := (Finset.mem_filter.mp hJmem).2
              exact_mod_cast vkDset_card_le N hN t ht M hM M2 hM2 hM2N r s
                (i.1.val + 1) hr hs (le_trans hh hfilt.1) z hz1 hz2
            calc (∑ d ∈ DJ, ∏ i : ↥J,
                  VKell (((d i : ℤ) : ℝ) * VKGamma t z (i.1.val + 1))
                    (1 / (2 * vkA r M i.1)))
                ≤ (DJ.card : ℝ) := hprod_le_card
              _ = ∏ i : ↥J, ((D i).card : ℝ) := hcardDJ
              _ ≤ ∏ i : ↥J, VKWeight N (M : ℝ) M2 t r s (i.1.val + 1) := hDle
  calc (∑ x : Fin s → B, ∑ y : Fin s → B,
        ∏ i : Fin k, VKell (((vkD x y i : ℤ) : ℝ) * VKGamma t z (i.val + 1))
          (1 / (2 * vkA r M i)))
      ≤ ∑ x : Fin s → B, ∑ y : Fin s → B, ∏ i : ↥J, ellJ x y i := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        exact hdrop x y
    _ ≤ (VKIncompleteCount s g h B : ℝ) *
          ∏ i : ↥J, VKWeight N (M : ℝ) M2 t r s (i.1.val + 1) := hSJ
    _ = (VKIncompleteCount s g h B : ℝ) *
          ∏ j ∈ Finset.Icc h g, VKWeight N (M : ℝ) M2 t r s j := by
        rw [prod_vkJ_eq k h g hh hg (fun j => VKWeight N (M : ℝ) M2 t r s j)]

private lemma arith_step (k : ℕ) :
    k * (k + 1) / 2 + (k + 1) = (k + 1) * (k + 2) / 2 := by
  have hd1 : 2 ∣ k * (k + 1) := even_iff_two_dvd.mp (Nat.even_mul_succ_self k)
  have hd2 : 2 ∣ (k + 1) * (k + 2) := even_iff_two_dvd.mp (Nat.even_mul_succ_self (k + 1))
  have h1 : (k * (k + 1) / 2) * 2 = k * (k + 1) := Nat.div_mul_cancel hd1
  have h2 : ((k + 1) * (k + 2) / 2) * 2 = (k + 1) * (k + 2) := Nat.div_mul_cancel hd2
  have hmul : (k * (k + 1) / 2 + (k + 1)) * 2 = ((k + 1) * (k + 2) / 2) * 2 := by
    rw [Nat.add_mul, h1, h2]
    ring
  omega

private lemma sum_fin_val_add_one (k : ℕ) :
    (∑ i : Fin k, (i.val + 1)) = k * (k + 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      change (∑ i : Fin k, (i.val + 1)) + (k + 1) = (k + 1) * (k + 2) / 2
      rw [ih]
      exact arith_step k

private lemma prod_vkA_eq (k r M : ℕ) :
    (∏ i : Fin k, (Real.pi ^ 2 * vkA r M i / 2)) =
      (Real.pi ^ 2 / 2) ^ k * (r : ℝ) ^ k * (M : ℝ) ^ (k * (k + 1) / 2) := by
  have hterm : ∀ i : Fin k,
      Real.pi ^ 2 * vkA r M i / 2 =
        (Real.pi ^ 2 / 2 * (r : ℝ)) * (M : ℝ) ^ (i.val + 1) := by
    intro i
    unfold vkA
    ring
  simp_rw [hterm]
  rw [Finset.prod_mul_distrib]
  rw [Finset.prod_const]
  rw [Finset.prod_pow_eq_pow_sum]
  rw [sum_fin_val_add_one k]
  rw [mul_pow]
  simp only [Finset.card_univ, Fintype.card_fin]

private lemma coeff_bound (k r M : ℕ) :
    (∏ i : Fin k, (Real.pi ^ 2 * vkA r M i / 2)) ≤
      (5 * (r : ℝ)) ^ k * (M : ℝ) ^ (k * (k + 1) / 2) := by
  rw [prod_vkA_eq]
  have hpi : Real.pi ^ 2 / 2 ≤ (5 : ℝ) := by
    nlinarith [Real.pi_pos, Real.pi_lt_d2]
  have h1 : (Real.pi ^ 2 / 2) ^ k ≤ (5 : ℝ) ^ k :=
    pow_le_pow_left₀ (by positivity) hpi k
  have h2 : (Real.pi ^ 2 / 2) ^ k * (r : ℝ) ^ k ≤ (5 : ℝ) ^ k * (r : ℝ) ^ k :=
    mul_le_mul_of_nonneg_right h1 (pow_nonneg (Nat.cast_nonneg r) k)
  have h3 : ((Real.pi ^ 2 / 2) ^ k * (r : ℝ) ^ k) *
      (M : ℝ) ^ (k * (k + 1) / 2) ≤
      ((5 : ℝ) ^ k * (r : ℝ) ^ k) * (M : ℝ) ^ (k * (k + 1) / 2) :=
    mul_le_mul_of_nonneg_right h2 (pow_nonneg (Nat.cast_nonneg M) _)
  rw [show (5 * (r : ℝ)) ^ k = (5 : ℝ) ^ k * (r : ℝ) ^ k by rw [mul_pow]]
  calc (Real.pi ^ 2 / 2) ^ k * (r : ℝ) ^ k * (M : ℝ) ^ (k * (k + 1) / 2)
      = ((Real.pi ^ 2 / 2) ^ k * (r : ℝ) ^ k) * (M : ℝ) ^ (k * (k + 1) / 2) := by ring
    _ ≤ ((5 : ℝ) ^ k * (r : ℝ) ^ k) * (M : ℝ) ^ (k * (k + 1) / 2) := h3
    _ = (5 : ℝ) ^ k * (r : ℝ) ^ k * (M : ℝ) ^ (k * (k + 1) / 2) := by ring

theorem vk_fourier_majorant : VKMajorantStatement := by
  intro N hN t ht k r s hk hr hs h g hh hhg hg M hM M2 hM2 hM2N B hBne hb z hz1 hz2 ε hε
  let C : ℝ := ∏ i : Fin k, (Real.pi ^ 2 * vkA r M i / 2)
  let S : ℝ := ∑ x : Fin s → B, ∑ y : Fin s → B,
      ∏ i : Fin k, VKell (((vkD x y i : ℤ) : ℝ) * VKGamma t z (i.val + 1))
        (1 / (2 * vkA r M i))
  have hanalytic : VKT r k M s t z B ε ≤ C * S := by
    simpa only [C, S] using analytic_bound k r s M t z B ε hr hM hε
  have hcount : S ≤ (VKIncompleteCount s g h B : ℝ) *
      ∏ j ∈ Finset.Icc h g, VKWeight N (M : ℝ) M2 t r s j := by
    simpa only [S] using count_sum_le N hN t ht k r s hk hr hs h g hh hhg hg M hM M2 hM2 hM2N B hb z hz1 hz2
  have hcoef : C ≤ (5 * (r : ℝ)) ^ k * (M : ℝ) ^ (k * (k + 1) / 2) := by
    simpa only [C] using coeff_bound k r M
  have hS_nonneg : 0 ≤ S := by
    refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
    exact Finset.prod_nonneg fun i _ => vk_fourier_kernel.ell_nonneg _ _
  have hBig_nonneg : 0 ≤ (5 * (r : ℝ)) ^ k * (M : ℝ) ^ (k * (k + 1) / 2) := by positivity
  have hW_nonneg : 0 ≤ ∏ j ∈ Finset.Icc h g, VKWeight N (M : ℝ) M2 t r s j := by
    refine Finset.prod_nonneg fun j hj => le_of_lt ?_
    refine vk_reduction_defs.weight_pos (N := (N : ℝ)) (M1 := (M : ℝ)) (M2 := M2) (t := t)
      (r := r) (s := s) (j := j) ?_ ?_ hM2 ?_ hs ?_
    · exact_mod_cast hN
    · exact_mod_cast hM
    · linarith
    · have hj1 := (Finset.mem_Icc.mp hj).1
      omega
  calc VKT r k M s t z B ε
      ≤ C * S := hanalytic
    _ ≤ ((5 * (r : ℝ)) ^ k * (M : ℝ) ^ (k * (k + 1) / 2)) * S :=
        mul_le_mul_of_nonneg_right hcoef hS_nonneg
    _ ≤ ((5 * (r : ℝ)) ^ k * (M : ℝ) ^ (k * (k + 1) / 2)) *
          ((VKIncompleteCount s g h B : ℝ) *
            ∏ j ∈ Finset.Icc h g, VKWeight N (M : ℝ) M2 t r s j) :=
        mul_le_mul_of_nonneg_left hcount hBig_nonneg
    _ = (5 * (r : ℝ)) ^ k * (M : ℝ) ^ (k * (k + 1) / 2) *
          (VKIncompleteCount s g h B : ℝ) *
            ∏ j ∈ Finset.Icc h g, VKWeight N (M : ℝ) M2 t r s j := by ring

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
