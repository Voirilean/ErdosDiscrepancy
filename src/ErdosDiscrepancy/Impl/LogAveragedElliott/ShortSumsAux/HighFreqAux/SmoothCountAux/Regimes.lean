import Mathlib
import SelbergSieve.Impl.GreenTao.ChenCount.SiftedLower.SieveDensity.MertensFirst
import SelbergSieve.Impl.GreenTao.ChenCount.TripleAmbient.Mertens

open scoped BigOperators Classical

noncomputable section

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-! ## Smooth numbers and Euler-product helpers -/

def smoothPred (Q : ℝ) (n : ℕ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → p ∣ n → (p : ℝ) ≤ Q

def smoothCard (x y : ℝ) : ℝ :=
  (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => smoothPred y n)).card : ℝ)

lemma smoothPred_iff_mem_smoothNumbers {y : ℝ} (hy : 0 ≤ y) (n : ℕ) :
    smoothPred y n ↔ n ∈ (⌊y⌋₊ + 1).smoothNumbers := by
  rw [Nat.mem_smoothNumbers']
  constructor
  · intro h p hp hpn
    have hle : (p : ℝ) ≤ y := h p hp hpn
    have hple : p ≤ ⌊y⌋₊ := Nat.le_floor hle
    omega
  · intro h p hp hpn
    have hlt : p < ⌊y⌋₊ + 1 := h p hp hpn
    have hple : p ≤ ⌊y⌋₊ := by omega
    exact le_trans (by exact_mod_cast hple) (Nat.floor_le hy)

private def rpowMulHom (α : ℝ) : ℕ →*₀ ℝ where
  toFun n := if n = 0 then 0 else (n : ℝ) ^ (-α)
  map_zero' := by simp
  map_one' := by norm_num
  map_mul' m n := by
    by_cases hm : m = 0
    · subst hm; simp
    by_cases hn : n = 0
    · subst hn; simp
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hmn : m * n ≠ 0 := Nat.mul_ne_zero hm hn
    simp only [if_neg hmn, if_neg hm, if_neg hn, Nat.cast_mul]
    exact Real.mul_rpow hm0 hn0

private lemma rpowMulHom_apply_of_ne (α : ℝ) {n : ℕ} (hn : n ≠ 0) :
    rpowMulHom α n = (n : ℝ) ^ (-α) := by
  simp [rpowMulHom, hn]

def eulerAlpha (α y : ℝ) : ℝ :=
  ∏ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime, (1 - (p : ℝ) ^ (-α))⁻¹

lemma eulerAlpha_pos {α : ℝ} (hα : 0 < α) (y : ℝ) : 0 < eulerAlpha α y := by
  unfold eulerAlpha
  refine Finset.prod_pos fun p hp => ?_
  have hp' : (1 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hpow : (p : ℝ) ^ (-α) < 1 := by
    rw [Real.rpow_neg hp0.le]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hp' hα)
  exact inv_pos.mpr (by linarith)

lemma eulerAlpha_eq_exp {α : ℝ} (hα : 0 < α) (y : ℝ) :
    eulerAlpha α y =
      Real.exp (∑ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime,
        -Real.log (1 - (p : ℝ) ^ (-α))) := by
  unfold eulerAlpha
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp' : (1 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hpow : (p : ℝ) ^ (-α) < 1 := by
    rw [Real.rpow_neg hp0.le]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hp' hα)
  have hpos : 0 < 1 - (p : ℝ) ^ (-α) := by linarith
  rw [Real.exp_neg, Real.exp_log hpos]

lemma smooth_rpow_sum_le {α y : ℝ} (hα : 0 < α) (hy : 0 ≤ y)
    (T : Finset ℕ) (hT : ∀ n ∈ T, 1 ≤ n ∧ smoothPred y n) :
    ∑ n ∈ T, (n : ℝ) ^ (-α) ≤ eulerAlpha α y := by
  classical
  set f : ℕ →*₀ ℝ := rpowMulHom α with hf
  have hf0 : ∀ n : ℕ, 0 ≤ f n := by
    intro n
    by_cases hn : n = 0
    · simp [hf, hn]
    · rw [hf, rpowMulHom_apply_of_ne α hn]
      exact Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hfprime : ∀ p : ℕ, p.Prime → f p < 1 := by
    intro p hp
    have hp2 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have hp0 : (0 : ℝ) < p := by linarith
    have hne : p ≠ 0 := hp.ne_zero
    rw [show f p = (p : ℝ) ^ (-α) from by simp [hf, rpowMulHom, hne]]
    rw [Real.rpow_neg hp0.le]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hp2 hα)
  have hHas := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
      (f := f.toMonoidHom) (fun {p} hp => by
        change ‖f p‖ < 1
        rw [Real.norm_of_nonneg (hf0 p)]
        exact hfprime p hp) (⌊y⌋₊ + 1)).2
  have hset : (⌊y⌋₊ + 1).primesBelow = (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime := by
    ext p
    simp only [Nat.primesBelow, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h2.two_le, by omega⟩, h2⟩
    · rintro ⟨⟨_, h1⟩, h2⟩
      exact ⟨by omega, h2⟩
  rw [hset] at hHas
  have hprod : (∏ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime,
      (1 - (f.toMonoidHom : ℕ → ℝ) p)⁻¹) = eulerAlpha α y := by
    unfold eulerAlpha
    refine Finset.prod_congr rfl fun p hp => ?_
    have hne : p ≠ 0 := (Finset.mem_filter.mp hp).2.ne_zero
    have hv : (f.toMonoidHom : ℕ → ℝ) p = (p : ℝ) ^ (-α) := by
      change f p = (p : ℝ) ^ (-α)
      simp [hf, rpowMulHom, hne]
    rw [hv]
  rw [hprod] at hHas
  have hmem : ∀ n ∈ T, n ∈ (⌊y⌋₊ + 1).smoothNumbers := by
    intro n hn
    exact (smoothPred_iff_mem_smoothNumbers hy n).1 (hT n hn).2
  have hcongr : (∑ n ∈ T, (n : ℝ) ^ (-α)) = ∑ n ∈ T, f n := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : n ≠ 0 := by have h := (hT n hn).1; omega
    simp [hf, rpowMulHom, hn0]
  rw [hcongr]
  rw [← Finset.sum_subtype_of_mem (fun n => f n) hmem]
  exact sum_le_hasSum _ (fun i _ => hf0 i) hHas

lemma smoothCard_le_rpow {α x y : ℝ} (hα : 0 < α) (hx : 0 < x) (hy : 0 ≤ y) :
    smoothCard x y ≤ x ^ α * eulerAlpha α y := by
  classical
  set T : Finset ℕ := (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => smoothPred y n) with hTdef
  have hT : ∀ n ∈ T, 1 ≤ n ∧ smoothPred y n := by
    intro n hn
    rw [hTdef, Finset.mem_filter, Finset.mem_Icc] at hn
    exact ⟨hn.1.1, hn.2⟩
  have hsum := smooth_rpow_sum_le hα hy T hT
  have hcard : smoothCard x y = ∑ n ∈ T, (1 : ℝ) := by
    unfold smoothCard
    change (T.card : ℝ) = ∑ n ∈ T, (1 : ℝ)
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hcard]
  calc ∑ n ∈ T, (1 : ℝ)
      ≤ ∑ n ∈ T, (x / (n : ℝ)) ^ α := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hn1 : 1 ≤ n := (hT n hn).1
        have hnx : (n : ℝ) ≤ x := by
          rw [hTdef, Finset.mem_filter, Finset.mem_Icc] at hn
          exact le_trans (by exact_mod_cast hn.1.2) (Nat.floor_le (by linarith))
        have hpos : 0 < (n : ℝ) := by exact_mod_cast hn1
        have hge1 : 1 ≤ x / (n : ℝ) := (one_le_div hpos).mpr hnx
        exact Real.one_le_rpow hge1 hα.le
    _ = ∑ n ∈ T, (x ^ α * (n : ℝ) ^ (-α)) := by
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn1 : 1 ≤ n := (hT n hn).1
        have hpos : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 0 ≤ n)
        rw [Real.div_rpow hx.le hpos, Real.rpow_neg hpos, div_eq_mul_inv]
    _ = x ^ α * ∑ n ∈ T, (n : ℝ) ^ (-α) := by rw [Finset.mul_sum]
    _ ≤ x ^ α * eulerAlpha α y :=
        mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hx.le _)

private lemma neg_log_one_sub_le_inv_sub_one {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    -Real.log (1 - t) ≤ 1 / (t⁻¹ - 1) := by
  have hpos : 0 < 1 - t := by linarith
  have hinvpos : 0 < (1 - t)⁻¹ := inv_pos.mpr hpos
  have htne : t ≠ 0 := ne_of_gt ht0
  have hlog : -Real.log (1 - t) = Real.log ((1 - t)⁻¹) := by rw [Real.log_inv]
  rw [hlog]
  have hle := Real.log_le_sub_one_of_pos hinvpos
  refine hle.trans ?_
  have h1 : (1 - t)⁻¹ - 1 = t / (1 - t) := by
    field_simp [hpos.ne']
  rw [h1]
  have hden : t⁻¹ - 1 = (1 - t) / t := by
    field_simp [htne]
  rw [hden]
  have h2 : 1 / ((1 - t) / t) = t / (1 - t) := by
    field_simp [hpos.ne']
  rw [h2]

private lemma eulerAlpha_log_le_sum_inv_pow_sub_one {α : ℝ} (hα : 0 < α) (y : ℝ) :
    Real.log (eulerAlpha α y) ≤
      ∑ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime, 1 / ((p : ℝ) ^ α - 1) := by
  rw [eulerAlpha_eq_exp hα y, Real.log_exp]
  refine Finset.sum_le_sum fun p hp => ?_
  have hp' : (1 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have ht0 : 0 < (p : ℝ) ^ (-α) := Real.rpow_pos_of_pos hp0 _
  have ht1 : (p : ℝ) ^ (-α) < 1 := by
    rw [Real.rpow_neg hp0.le]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hp' hα)
  have h := neg_log_one_sub_le_inv_sub_one ht0 ht1
  refine h.trans (le_of_eq ?_)
  have htinv : ((p : ℝ) ^ (-α))⁻¹ = (p : ℝ) ^ α := by
    rw [Real.rpow_neg hp0.le, inv_inv]
  rw [htinv]

/-! ## Mertens and integral comparison bounds -/

private lemma exists_primeRecip_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 2 ≤ y →
      (∑ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ))
        ≤ Real.log (Real.log y) + C := by
  obtain ⟨C0, hC0, hM⟩ := Selberg.mertens_prime_reciprocal_interval
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C : ℝ := 1 / 2 + C0 / Real.log 2 - Real.log (Real.log 2)
  have hC : 0 < C := by
    have h1 : 0 < C0 / Real.log 2 := div_pos hC0 hlog2
    have h2 : 0 < -Real.log (Real.log 2) := by
      have : Real.log 2 < 1 := by
        rw [Real.log_lt_iff_lt_exp (by norm_num)]
        linarith [Real.exp_one_gt_d9]
      exact neg_pos.mpr (Real.log_neg hlog2 this)
    dsimp [C]; linarith
  refine ⟨C, hC, fun y hy => ?_⟩
  have hN2 : 2 ≤ ⌊y⌋₊ := by
    have hfloor : (2 : ℕ) ≤ ⌊y⌋₊ := Nat.le_floor (by exact_mod_cast hy)
    exact hfloor
  have habs := abs_le.mp (hM 2 y (by norm_num) hy)
  have hIoc := habs.2
  norm_num at hIoc
  have hIoc' : (∑ p ∈ (Finset.Ioc 2 ⌊y⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ))
      ≤ Real.log (Real.log y / Real.log 2) + C0 / Real.log 2 := by
    have h := hIoc
    simp only [one_div] at h ⊢
    linarith
  have hsplit : (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime =
      insert 2 ((Finset.Ioc 2 ⌊y⌋₊).filter Nat.Prime) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hp2, hpN⟩, hpp⟩
      by_cases h : p = 2
      · exact Or.inl h
      · exact Or.inr ⟨⟨by omega, hpN⟩, hpp⟩
    · rintro (rfl | ⟨⟨hp2, hpN⟩, hpp⟩)
      · exact ⟨⟨le_refl 2, hN2⟩, Nat.prime_two⟩
      · exact ⟨⟨by omega, hpN⟩, hpp⟩
  have h2not : (2 : ℕ) ∉ (Finset.Ioc 2 ⌊y⌋₊).filter Nat.Prime := by
    simp
  calc (∑ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ))
      = 1 / 2 + ∑ p ∈ (Finset.Ioc 2 ⌊y⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
        rw [hsplit, Finset.sum_insert h2not]
        norm_num
    _ ≤ 1 / 2 + (Real.log (Real.log y / Real.log 2) + C0 / Real.log 2) := by
        linarith [hIoc']
    _ = Real.log (Real.log y) + C := by
        have hlogy : 0 < Real.log y := Real.log_pos (by linarith)
        have hlog_div : Real.log (Real.log y / Real.log 2) =
            Real.log (Real.log y) - Real.log (Real.log 2) :=
          Real.log_div hlogy.ne' hlog2.ne'
        rw [hlog_div]
        dsimp [C]
        ring

private lemma exists_mertensLog_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 2 ≤ y →
      (∑ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime,
          Real.log (p : ℝ) / (p : ℝ)) ≤ Real.log y + C := by
  obtain ⟨C0, hC0, hM⟩ := Selberg.SieveDensity.mertens_first
  refine ⟨C0, hC0, fun y hy => ?_⟩
  have hN2 : 2 ≤ ⌊y⌋₊ := Nat.le_floor (by exact_mod_cast hy)
  have habs := abs_le.mp (hM ⌊y⌋₊ hN2)
  have hle := habs.2
  have hsum_eq : (∑ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime,
      Real.log (p : ℝ) / (p : ℝ)) = Selberg.SieveDensity.mertensLogSum ⌊y⌋₊ := by
    unfold Selberg.SieveDensity.mertensLogSum
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h2, hN⟩, hp⟩; exact ⟨⟨by omega, hN⟩, hp⟩
    · rintro ⟨⟨h1, hN⟩, hp⟩; exact ⟨⟨hp.two_le, hN⟩, hp⟩
  rw [hsum_eq]
  have hfloor_le : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hlog_le : Real.log (⌊y⌋₊ : ℝ) ≤ Real.log y :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < ⌊y⌋₊)) hfloor_le
  linarith

lemma chebyshevTheta_le_real (y : ℝ) (hy : 0 ≤ y) :
    (∑ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime, Real.log (p : ℝ))
      ≤ Real.log 4 * y := by
  have h := Selberg.SieveDensity.chebyshevTheta_le ⌊y⌋₊
  have heq : (∑ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime, Real.log (p : ℝ)) =
      Selberg.SieveDensity.chebyshevTheta ⌊y⌋₊ := by
    unfold Selberg.SieveDensity.chebyshevTheta
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h2, hN⟩, hp⟩; exact ⟨⟨by omega, hN⟩, hp⟩
    · rintro ⟨⟨h1, hN⟩, hp⟩; exact ⟨⟨hp.two_le, hN⟩, hp⟩
  rw [heq]
  have hfloor : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy
  calc (Selberg.SieveDensity.chebyshevTheta ⌊y⌋₊)
      ≤ (⌊y⌋₊ : ℝ) * Real.log 4 := h
    _ ≤ y * Real.log 4 := mul_le_mul_of_nonneg_right hfloor (Real.log_nonneg (by norm_num))
    _ = Real.log 4 * y := by ring

private lemma rpow_le_one_add_mul {u t : ℝ} (hu : 1 ≤ u) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    u ^ t ≤ 1 + t * (u - 1) := by
  rcases eq_or_lt_of_le hu with rfl | hul
  · simp
  have hu0 : 0 < u := by linarith
  rw [Real.rpow_def_of_pos hu0, mul_comm]
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log u))
    (by linarith : (0 : ℝ) ≤ 1 - t) ht0 (by ring)
  have hconv' : Real.exp (t * Real.log u) ≤ 1 - t + t * u := by
    simpa [smul_eq_mul, Real.exp_log hu0] using hconv
  calc Real.exp (t * Real.log u) ≤ 1 - t + t * u := hconv'
    _ = 1 + t * (u - 1) := by ring

private lemma sum_rpow_neg_le_integral {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≠ 1)
    {N : ℕ} (hN : 2 ≤ N) :
    (∑ n ∈ Finset.Icc 2 N, (n : ℝ) ^ (-β)) ≤
      ((N : ℝ) ^ (1 - β) - 1) / (1 - β) := by
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-β)) (Set.Icc (1 : ℝ) (1 + (N - 1 : ℕ))) := by
    intro x hx y _ hxy
    have hx0 : 0 < x := by have := hx.1; linarith
    exact Real.rpow_le_rpow_of_nonpos hx0 hxy (by linarith : -β ≤ 0)
  have hsum := hanti.sum_le_integral (x₀ := 1) (a := N - 1)
  have hIcc : Finset.Icc 2 N = (Finset.range (N - 1)).image (fun i => i + 2) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hn
      refine ⟨n - 2, by omega, ?_⟩
      omega
    · rintro ⟨i, hi, rfl⟩
      omega
  have hinj : Function.Injective (fun i : ℕ => i + 2) := by
    intro i j h
    exact Nat.add_right_cancel h
  have hcast : (1 : ℝ) + ((N - 1 : ℕ) : ℝ) = (N : ℝ) := by
    have h : N - 1 + 1 = N := Nat.sub_add_cancel (by omega)
    have h2 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast h
    linarith
  have hsum' : (∑ n ∈ Finset.Icc 2 N, (n : ℝ) ^ (-β)) ≤
      ∫ x in (1 : ℝ)..(N : ℝ), x ^ (-β) := by
    calc (∑ n ∈ Finset.Icc 2 N, (n : ℝ) ^ (-β))
        = ∑ i ∈ Finset.range (N - 1), (((i + 2 : ℕ)) : ℝ) ^ (-β) := by
            rw [hIcc, Finset.sum_image (fun i _ j _ h => hinj h)]
      _ = ∑ i ∈ Finset.range (N - 1), ((1 : ℝ) + ((i + 1 : ℕ) : ℝ)) ^ (-β) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            congr 1
            push_cast
            ring
      _ ≤ ∫ x in (1 : ℝ)..(1 + ((N - 1 : ℕ) : ℝ)), x ^ (-β) := hsum
      _ = ∫ x in (1 : ℝ)..(N : ℝ), x ^ (-β) := by rw [hcast]
  have hint : (∫ x in (1 : ℝ)..(N : ℝ), x ^ (-β)) = ((N : ℝ) ^ (1 - β) - 1) / (1 - β) := by
    have hNe : 0 ∉ Set.uIcc (1 : ℝ) (N : ℝ) := by
      rw [Set.uIcc_of_le (by exact_mod_cast (by omega : 1 ≤ N))]
      simp
    rw [integral_rpow (Or.inr ⟨by intro h; exact hβ1 (by linarith), hNe⟩)]
    have hexp : -β + 1 = 1 - β := by ring
    rw [hexp]
    simp
  rw [hint] at hsum'
  exact hsum'

lemma sum_rpow_neg_le_of_lt_one {β : ℝ} (hβ0 : 0 < β) (hβlt : β < 1)
    {N : ℕ} (hN : 2 ≤ N) :
    (∑ n ∈ Finset.Icc 2 N, (n : ℝ) ^ (-β)) ≤ (N : ℝ) ^ (1 - β) / (1 - β) := by
  have h := sum_rpow_neg_le_integral hβ0 (ne_of_lt hβlt) hN
  have hden : 0 < 1 - β := by linarith
  have hnum : (N : ℝ) ^ (1 - β) - 1 ≤ (N : ℝ) ^ (1 - β) := by linarith
  refine h.trans ?_
  exact div_le_div_of_nonneg_right hnum hden.le

lemma sum_rpow_neg_le_of_one_lt {β : ℝ} (hβ1 : 1 < β) {N : ℕ} (hN : 2 ≤ N) :
    (∑ n ∈ Finset.Icc 2 N, (n : ℝ) ^ (-β)) ≤ 1 / (β - 1) := by
  have h := sum_rpow_neg_le_integral (by linarith) (ne_of_gt hβ1) hN
  have hpow : 0 ≤ (N : ℝ) ^ (1 - β) := Real.rpow_nonneg (by positivity) _
  have heq : ((N : ℝ) ^ (1 - β) - 1) / (1 - β) = (1 - (N : ℝ) ^ (1 - β)) / (β - 1) := by
    have hne : (1 - β) ≠ 0 := by linarith
    have hne2 : β - 1 ≠ 0 := by linarith
    field_simp [hne, hne2]
    ring
  rw [heq] at h
  have hden : 0 < β - 1 := by linarith
  have hnum : 1 - (N : ℝ) ^ (1 - β) ≤ 1 := by linarith
  exact h.trans (div_le_div_of_nonneg_right hnum hden.le)

/-! ## The two regimes of the Dickman/Rankin Euler-product estimate -/

private lemma log_ge_four {M : ℝ} (hM : 1000000 ≤ M) : 4 ≤ Real.log M := by
  have hM0 : 0 < M := by linarith
  rw [Real.le_log_iff_exp_le hM0]
  have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
  rw [h4]
  have hpow : (Real.exp 1) ^ 4 ≤ (2.7182818286 : ℝ) ^ 4 :=
    pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 4
  have hnum : (2.7182818286 : ℝ) ^ 4 ≤ 1000000 := by norm_num
  linarith

private lemma log_le_div_eight {M : ℝ} (hM : 1000000 ≤ M) : Real.log M ≤ M / 8 := by
  have hM0 : 0 < M := by linarith
  have hlog_le : Real.log M ≤ 2 * Real.sqrt M := by
    have h := Real.log_le_rpow_div (le_of_lt hM0) (by norm_num : (0 : ℝ) < 1 / 2)
    rw [Real.sqrt_eq_rpow]
    field_simp at h
    linarith
  have hsqrt : Real.sqrt M ≤ M / 16 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hM256 : (256 : ℝ) ≤ M := by linarith
    have hmul : 256 * M ≤ M * M := mul_le_mul_of_nonneg_right hM256 hM0.le
    nlinarith [hmul]
  linarith

private lemma caseA_key {u M s : ℝ} (hM : 1000000 ≤ M) (hu0 : 0 < u)
    (hs : s = M - Real.log u) (hspos : 0 < s) (hslog : Real.log M ≤ s)
    (hslt : s < (2 / 3) * M) :
    (M / s) * (2 : ℝ) ^ (M / s) ≤ u := by
  have hMpos : 0 < M := by linarith
  have hlogM4 : 4 ≤ Real.log M := log_ge_four hM
  have hlogM8 : Real.log M ≤ M / 8 := log_le_div_eight hM
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2lt : Real.log 2 ≤ 0.7 := by linarith [Real.log_two_lt_d9]
  have hlogu : Real.log u = M - s := by linarith
  have hinvpos : 0 < M / s := div_pos hMpos hspos
  have hlog_ratio : Real.log (M / s) ≤ Real.log M := by
    refine Real.log_le_log (div_pos hMpos hspos) ?_
    rw [div_le_iff₀ hspos]
    have hs1 : 1 ≤ s := by linarith
    nlinarith [hMpos, hs1]
  have hratio_le : M / s ≤ M / 4 := by
    have hs4 : 4 ≤ s := le_trans hlogM4 hslog
    rw [div_le_iff₀ hspos]
    nlinarith [hMpos, hs4]
  have hterm2 : (M / s) * Real.log 2 ≤ (M / 4) * 0.7 := by
    have h1 : (M / s) * Real.log 2 ≤ (M / 4) * Real.log 2 :=
      mul_le_mul_of_nonneg_right hratio_le hlog2pos.le
    nlinarith [h1, hlog2lt, hMpos]
  have hgoal : Real.log (M / s) + (M / s) * Real.log 2 ≤ M - s := by
    nlinarith [hlog_ratio, hlogM8, hterm2, hslt]
  have hprod_eq : (M / s) * (2 : ℝ) ^ (M / s) =
      Real.exp (Real.log (M / s) + (M / s) * Real.log 2) := by
    rw [Real.exp_add, Real.exp_log hinvpos, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  rw [hprod_eq]
  calc Real.exp (Real.log (M / s) + (M / s) * Real.log 2)
      ≤ Real.exp (M - s) := Real.exp_le_exp.mpr hgoal
    _ = u := by rw [← hlogu, Real.exp_log hu0]

def CaseARegimeStatement : Prop :=
  ∀ {x y α : ℝ},
    10 ≤ x → 2 ≤ y → Real.log x ≤ y → y ≤ x → 1000000 ≤ Real.log y →
    0 < α → α < 2 / 3 →
    α = 1 - Real.log (Real.log x / Real.log y) / Real.log y →
    Real.log (eulerAlpha α y) ≤ 8 * (Real.log x / Real.log y)

def CaseBRegimeStatement : Prop :=
  ∃ K : ℝ, 0 < K ∧
    ∀ {x y α : ℝ},
      10 ≤ x → 2 ≤ y → y ≤ x → 1000000 ≤ Real.log y →
      (2 / 3 : ℝ) ≤ α → α ≤ 1 →
      α = 1 - Real.log (Real.log x / Real.log y) / Real.log y →
      Real.log (eulerAlpha α y) ≤ Real.log (Real.log y) + K +
        K * (Real.log x / Real.log y)

theorem log_eulerAlpha_caseA : CaseARegimeStatement := by
  intro x y α hx hy2 hyle hyx hM hα0 hαlt hαdef
  have hMpos : 0 < Real.log y := by linarith
  have hy0 : 0 < y := by linarith
  have hL0 : 0 < Real.log x := Real.log_pos (by linarith)
  set u : ℝ := Real.log x / Real.log y with hu_def
  have hu0 : 0 < u := div_pos hL0 hMpos
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2half : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hαlt1 : α < 1 := by linarith
  -- s = M - log u
  set s : ℝ := Real.log y - Real.log u with hs_def
  have hs_eq : s = α * Real.log y := by
    have h := hαdef
    dsimp [u, s] at h ⊢
    field_simp [hMpos.ne'] at h ⊢
    linarith
  have hspos : 0 < s := by
    have : 0 < α * Real.log y := mul_pos hα0 hMpos
    linarith [hs_eq]
  have halpha_s : α = s / Real.log y := by
    field_simp [hMpos.ne']
    linarith [hs_eq]
  -- s ≥ log log y from log x ≤ y, using log x = u * log y
  have huM : u * Real.log y = Real.log x := by
    dsimp [u]; field_simp [hMpos.ne']
  have hlogL : Real.log (Real.log x) = Real.log u + Real.log (Real.log y) := by
    rw [← huM, Real.log_mul hu0.ne' hMpos.ne']
  have hlogL_le : Real.log (Real.log x) ≤ Real.log y :=
    Real.log_le_log hL0 hyle
  have hs_ge_logM : Real.log (Real.log y) ≤ s := by
    dsimp [s]; linarith
  have hs_lt : s < (2 / 3) * Real.log y := by
    have h := hαlt
    rw [halpha_s] at h
    rw [div_lt_iff₀ hMpos] at h
    linarith
  have hkey := caseA_key hM hu0 hs_def hspos hs_ge_logM hs_lt
  have hinvα : (1 : ℝ) / α = Real.log y / s := by
    rw [halpha_s]
    field_simp [hMpos.ne', hspos.ne']
  have hinvN_le_u : (1 / α) * (2 : ℝ) ^ (1 / α) ≤ u := by
    rw [hinvα]
    exact hkey
  have hy_pow : y ^ (1 - α) = u := by
    have h1a : 1 - α = Real.log u / Real.log y := by
      have h := hαdef; dsimp [u] at h; linarith
    rw [h1a, Real.rpow_def_of_pos hy0]
    have hmul : Real.log y * (Real.log u / Real.log y) = Real.log u := by
      field_simp [hMpos.ne']
    rw [hmul, Real.exp_log hu0]
  have hfloor2 : 2 ≤ ⌊y⌋₊ := Nat.le_floor (by exact_mod_cast hy2)
  -- split the prime sum
  set S : Finset ℕ := (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime with hS_def
  have hlog_le := eulerAlpha_log_le_sum_inv_pow_sub_one hα0 y
  have hsplit_sum := (Finset.sum_filter_add_sum_filter_not S (fun p : ℕ => (p : ℝ) ^ α ≤ 2)
    (fun p : ℕ => (1 : ℝ) / ((p : ℝ) ^ α - 1))).symm
  rw [hsplit_sum] at hlog_le
  -- T1 bound
  have hT1_le : (∑ p ∈ S.filter (fun p : ℕ => (p : ℝ) ^ α ≤ 2),
      (1 : ℝ) / ((p : ℝ) ^ α - 1)) ≤ 2 * u := by
    set T1 : Finset ℕ := S.filter (fun p : ℕ => (p : ℝ) ^ α ≤ 2) with hT1_def
    have hterm : ∀ p ∈ T1, (1 : ℝ) / ((p : ℝ) ^ α - 1) ≤ 1 / (α * Real.log 2) := by
      intro p hp
      rw [hT1_def, Finset.mem_filter] at hp
      obtain ⟨hpS, _⟩ := hp
      have hp_prime : p.Prime := (Finset.mem_filter.mp hpS).2
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_prime.two_le
      have hp0 : 0 < (p : ℝ) := by linarith
      have hlogp_ge : Real.log 2 ≤ Real.log (p : ℝ) := Real.log_le_log (by norm_num) hp2
      have hαlog_ge : α * Real.log 2 ≤ α * Real.log (p : ℝ) :=
        mul_le_mul_of_nonneg_left hlogp_ge hα0.le
      have hexp_le : α * Real.log (p : ℝ) ≤ (p : ℝ) ^ α - 1 := by
        have h := Real.add_one_le_exp (α * Real.log (p : ℝ))
        rw [Real.rpow_def_of_pos hp0 α, mul_comm (Real.log (p : ℝ)) α]
        linarith
      have hden_ge : α * Real.log 2 ≤ (p : ℝ) ^ α - 1 := le_trans hαlog_ge hexp_le
      have hαlog2pos : 0 < α * Real.log 2 := mul_pos hα0 hlog2pos
      exact one_div_le_one_div_of_le hαlog2pos hden_ge
    have hsum_le : (∑ p ∈ T1, (1 : ℝ) / ((p : ℝ) ^ α - 1)) ≤
        (T1.card : ℝ) * (1 / (α * Real.log 2)) := by
      calc (∑ p ∈ T1, (1 : ℝ) / ((p : ℝ) ^ α - 1))
          ≤ ∑ p ∈ T1, (1 / (α * Real.log 2)) := Finset.sum_le_sum hterm
        _ = (T1.card : ℝ) * (1 / (α * Real.log 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hN : ((2 : ℝ) ^ (1 / α)) ^ α = 2 := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have h1a : (1 / α) * α = 1 := by field_simp [hα0.ne']
      rw [h1a, Real.rpow_one]
    have hsubset : T1 ⊆ Finset.Icc 2 ⌊(2 : ℝ) ^ (1 / α)⌋₊ := by
      intro p hp
      rw [hT1_def, Finset.mem_filter] at hp
      obtain ⟨hpS, hpαle⟩ := hp
      have hp_prime : p.Prime := (Finset.mem_filter.mp hpS).2
      have hp2 : 2 ≤ p := hp_prime.two_le
      have hple : (p : ℝ) ≤ (2 : ℝ) ^ (1 / α) := by
        have h1 : (p : ℝ) ^ α ≤ ((2 : ℝ) ^ (1 / α)) ^ α := by
          rw [hN]; exact hpαle
        exact (Real.rpow_le_rpow_iff (by positivity) (by positivity) hα0).mp h1
      exact Finset.mem_Icc.mpr ⟨hp2, Nat.le_floor hple⟩
    have hcardNat : T1.card ≤ (Finset.Icc 2 ⌊(2 : ℝ) ^ (1 / α)⌋₊).card :=
      Finset.card_le_card hsubset
    have hcardFloor : (Finset.Icc 2 ⌊(2 : ℝ) ^ (1 / α)⌋₊).card ≤ ⌊(2 : ℝ) ^ (1 / α)⌋₊ := by
      rw [Nat.card_Icc]
      omega
    have hfloorle : ((⌊(2 : ℝ) ^ (1 / α)⌋₊ : ℕ) : ℝ) ≤ (2 : ℝ) ^ (1 / α) :=
      Nat.floor_le (by positivity)
    have hcard : (T1.card : ℝ) ≤ (2 : ℝ) ^ (1 / α) := by
      have hnat : T1.card ≤ ⌊(2 : ℝ) ^ (1 / α)⌋₊ := le_trans hcardNat hcardFloor
      exact le_trans (by exact_mod_cast hnat) hfloorle
    calc (∑ p ∈ T1, (1 : ℝ) / ((p : ℝ) ^ α - 1))
        ≤ (T1.card : ℝ) * (1 / (α * Real.log 2)) := hsum_le
      _ ≤ (2 : ℝ) ^ (1 / α) * (1 / (α * Real.log 2)) := by
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (1 / Real.log 2) * ((1 / α) * (2 : ℝ) ^ (1 / α)) := by
          field_simp [hα0.ne', hlog2pos.ne']
          ring
      _ ≤ (1 / Real.log 2) * u :=
          mul_le_mul_of_nonneg_left hinvN_le_u (by positivity)
      _ ≤ 2 * u := by
          have hinv : 1 / Real.log 2 ≤ 2 := by
            rw [div_le_iff₀ hlog2pos]; linarith
          exact mul_le_mul_of_nonneg_right hinv hu0.le
  -- T2 bound
  have hT2_le : (∑ p ∈ S.filter (fun p : ℕ => ¬ (p : ℝ) ^ α ≤ 2),
      (1 : ℝ) / ((p : ℝ) ^ α - 1)) ≤ 6 * u := by
    set T2 : Finset ℕ := S.filter (fun p : ℕ => ¬ (p : ℝ) ^ α ≤ 2) with hT2_def
    have hterm : ∀ p ∈ T2, (1 : ℝ) / ((p : ℝ) ^ α - 1) ≤ 2 * (p : ℝ) ^ (-α) := by
      intro p hp
      rw [hT2_def, Finset.mem_filter] at hp
      obtain ⟨hpS, hnot⟩ := hp
      have hpαgt : 2 < (p : ℝ) ^ α := lt_of_not_ge hnot
      have hp_prime : p.Prime := (Finset.mem_filter.mp hpS).2
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_prime.two_le
      have hp0 : 0 < (p : ℝ) := by linarith
      have hpospow : 0 < (p : ℝ) ^ α := Real.rpow_pos_of_pos hp0 α
      have hdenge : (p : ℝ) ^ α / 2 ≤ (p : ℝ) ^ α - 1 := by linarith
      have hposhalf : 0 < (p : ℝ) ^ α / 2 := by positivity
      have h1 := one_div_le_one_div_of_le hposhalf hdenge
      calc (1 : ℝ) / ((p : ℝ) ^ α - 1) ≤ 1 / ((p : ℝ) ^ α / 2) := h1
        _ = 2 * (p : ℝ) ^ (-α) := by
            rw [Real.rpow_neg hp0.le]
            field_simp [hpospow.ne']
    have hsum_le : (∑ p ∈ T2, (1 : ℝ) / ((p : ℝ) ^ α - 1)) ≤
        ∑ p ∈ T2, 2 * (p : ℝ) ^ (-α) := Finset.sum_le_sum hterm
    have hsubset : T2 ⊆ S := Finset.filter_subset _ _
    have hpowsum_le : (∑ p ∈ T2, (p : ℝ) ^ (-α)) ≤
        ∑ n ∈ Finset.Icc 2 ⌊y⌋₊, (n : ℝ) ^ (-α) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro p hp
        exact Finset.mem_filter.mp (hsubset hp) |>.1
      · intro n _ _
        exact Real.rpow_nonneg (Nat.cast_nonneg n) _
    have hint := sum_rpow_neg_le_of_lt_one hα0 hαlt1 hfloor2
    have hfloor_le : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le (by linarith)
    have hpow_le : ((⌊y⌋₊ : ℕ) : ℝ) ^ (1 - α) ≤ y ^ (1 - α) :=
      Real.rpow_le_rpow (by positivity) hfloor_le (by linarith)
    have hdenpos1 : 0 < 1 - α := by linarith
    have hsum_pow : (∑ n ∈ Finset.Icc 2 ⌊y⌋₊, (n : ℝ) ^ (-α)) ≤ 3 * u := by
      refine hint.trans ?_
      calc ((⌊y⌋₊ : ℕ) : ℝ) ^ (1 - α) / (1 - α)
          ≤ y ^ (1 - α) / (1 - α) := div_le_div_of_nonneg_right hpow_le hdenpos1.le
        _ = u / (1 - α) := by rw [hy_pow]
        _ = u * (1 / (1 - α)) := by ring
        _ ≤ u * 3 := by
            have h3 : 1 / (1 - α) ≤ 3 := by
              rw [div_le_iff₀ hdenpos1]; linarith
            exact mul_le_mul_of_nonneg_left h3 hu0.le
        _ = 3 * u := by ring
    calc (∑ p ∈ T2, (1 : ℝ) / ((p : ℝ) ^ α - 1))
        ≤ ∑ p ∈ T2, 2 * (p : ℝ) ^ (-α) := hsum_le
      _ = 2 * (∑ p ∈ T2, (p : ℝ) ^ (-α)) := by rw [Finset.mul_sum]
      _ ≤ 2 * (∑ n ∈ Finset.Icc 2 ⌊y⌋₊, (n : ℝ) ^ (-α)) :=
          mul_le_mul_of_nonneg_left hpowsum_le (by norm_num)
      _ ≤ 2 * (3 * u) := mul_le_mul_of_nonneg_left hsum_pow (by norm_num)
      _ = 6 * u := by ring
  calc Real.log (eulerAlpha α y)
      ≤ (∑ p ∈ S.filter (fun p : ℕ => (p : ℝ) ^ α ≤ 2), (1 : ℝ) / ((p : ℝ) ^ α - 1)) +
        (∑ p ∈ S.filter (fun p : ℕ => ¬ (p : ℝ) ^ α ≤ 2), (1 : ℝ) / ((p : ℝ) ^ α - 1)) := hlog_le
    _ ≤ 2 * u + 6 * u := add_le_add hT1_le hT2_le
    _ = 8 * u := by ring

private lemma caseB_diff_sum_le {y α C3 : ℝ} (hy2 : 2 ≤ y) (hαge : (2 / 3 : ℝ) ≤ α)
    (hC3ge : (3 : ℝ) / (1 - (2 : ℝ) ^ (-(2 / 3) : ℝ)) ≤ C3) :
    (∑ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime,
      ((1 : ℝ) / ((p : ℝ) ^ α - 1) - (p : ℝ) ^ (-α))) ≤ C3 := by
  have hlt1 : (2 : ℝ) ^ (-(2 / 3) : ℝ) < 1 := by
    refine Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) ?_
    linarith
  have hbase_pos : 0 < 1 - (2 : ℝ) ^ (-(2 / 3) : ℝ) := by linarith
  have hα0 : 0 < α := by linarith
  have hfloor2 : 2 ≤ ⌊y⌋₊ := Nat.le_floor (by exact_mod_cast hy2)
  set S : Finset ℕ := (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime with hS_def
  have hterm : ∀ p ∈ S, (1 : ℝ) / ((p : ℝ) ^ α - 1) - (p : ℝ) ^ (-α) ≤
      (1 / (1 - (2 : ℝ) ^ (-(2 / 3) : ℝ))) * (p : ℝ) ^ (-(2 * α)) := by
    intro p hp
    rw [hS_def, Finset.mem_filter, Finset.mem_Icc] at hp
    obtain ⟨⟨hp2nat, _⟩, _⟩ := hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp2nat
    have hp0 : 0 < (p : ℝ) := by linarith
    have hpα_ge : (2 : ℝ) ^ α ≤ (p : ℝ) ^ α :=
      Real.rpow_le_rpow (by norm_num) hp2 hα0.le
    have hpα_gt1 : 1 < (p : ℝ) ^ α :=
      lt_of_lt_of_le (Real.one_lt_rpow (by norm_num) hα0) hpα_ge
    have hpneg_le : (p : ℝ) ^ (-α) ≤ (2 : ℝ) ^ (-(2 / 3) : ℝ) := by
      have h1 : (2 : ℝ) ^ (-α) ≤ (2 : ℝ) ^ (-(2 / 3) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h2 : (p : ℝ) ^ (-α) ≤ (2 : ℝ) ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith : -α ≤ 0)
      exact h2.trans h1
    have hden_ge : 1 - (2 : ℝ) ^ (-(2 / 3) : ℝ) ≤ 1 - (p : ℝ) ^ (-α) := by linarith
    have hden_pos : 0 < 1 - (p : ℝ) ^ (-α) := by
      have : (p : ℝ) ^ (-α) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by linarith : (1 : ℝ) < p) (by linarith)
      linarith
    have hident : (1 : ℝ) / ((p : ℝ) ^ α - 1) - (p : ℝ) ^ (-α) =
        (p : ℝ) ^ (-(2 * α)) / (1 - (p : ℝ) ^ (-α)) := by
      have hpαpos : 0 < (p : ℝ) ^ α := Real.rpow_pos_of_pos hp0 α
      have hpow : (p : ℝ) ^ (-(2 * α)) = ((p : ℝ) ^ α)⁻¹ * ((p : ℝ) ^ α)⁻¹ := by
        rw [show -(2 * α) = (-α) + (-α) by ring, Real.rpow_add hp0, Real.rpow_neg hp0.le]
      rw [hpow]
      have h1 : (p : ℝ) ^ (-α) = ((p : ℝ) ^ α)⁻¹ := Real.rpow_neg hp0.le α
      rw [h1]
      have hsub_ne : (p : ℝ) ^ α - 1 ≠ 0 := by linarith
      have hden_ne : 1 - ((p : ℝ) ^ α)⁻¹ ≠ 0 := by rw [← h1]; exact hden_pos.ne'
      field_simp [hpαpos.ne', hsub_ne, hden_ne]
      ring
    rw [hident]
    have hnumpow : 0 ≤ (p : ℝ) ^ (-(2 * α)) := Real.rpow_nonneg hp0.le _
    have hdivle : (p : ℝ) ^ (-(2 * α)) / (1 - (p : ℝ) ^ (-α)) ≤
        (p : ℝ) ^ (-(2 * α)) / (1 - (2 : ℝ) ^ (-(2 / 3) : ℝ)) :=
      div_le_div_of_nonneg_left hnumpow hbase_pos hden_ge
    refine hdivle.trans (le_of_eq ?_)
    rw [one_div]
    exact (mul_comm _ _).symm
  have hsum_term := Finset.sum_le_sum hterm
  have hpow_bound : (∑ p ∈ S, (p : ℝ) ^ (-(2 * α))) ≤ 3 := by
    have hbeta : 1 < 2 * α := by linarith
    have hsub : S ⊆ Finset.Icc 2 ⌊y⌋₊ := by
      intro p hp; exact Finset.mem_filter.mp hp |>.1
    have hle : (∑ p ∈ S, (p : ℝ) ^ (-(2 * α))) ≤
        ∑ n ∈ Finset.Icc 2 ⌊y⌋₊, (n : ℝ) ^ (-(2 * α)) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
      intro n _ _
      exact Real.rpow_nonneg (Nat.cast_nonneg n) _
    have hint := sum_rpow_neg_le_of_one_lt hbeta hfloor2
    have h3 : 1 / (2 * α - 1) ≤ 3 := by
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < 2 * α - 1)]
      linarith
    exact hle.trans (hint.trans h3)
  calc (∑ p ∈ S, ((1 : ℝ) / ((p : ℝ) ^ α - 1) - (p : ℝ) ^ (-α)))
      ≤ ∑ p ∈ S, (1 / (1 - (2 : ℝ) ^ (-(2 / 3) : ℝ))) * (p : ℝ) ^ (-(2 * α)) :=
        hsum_term
    _ = (1 / (1 - (2 : ℝ) ^ (-(2 / 3) : ℝ))) * (∑ p ∈ S, (p : ℝ) ^ (-(2 * α))) := by
        rw [Finset.mul_sum]
    _ ≤ (1 / (1 - (2 : ℝ) ^ (-(2 / 3) : ℝ))) * 3 := by
        refine mul_le_mul_of_nonneg_left hpow_bound ?_
        positivity
    _ ≤ C3 := by
        have heq : (1 / (1 - (2 : ℝ) ^ (-(2 / 3) : ℝ))) * 3 =
            3 / (1 - (2 : ℝ) ^ (-(2 / 3) : ℝ)) := by ring
        linarith

private lemma caseB_pow_sum_le {C1 C2 x y α : ℝ} (hC2 : 0 < C2)
    (hRecip : ∀ y : ℝ, 2 ≤ y →
      (∑ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ))
        ≤ Real.log (Real.log y) + C1)
    (hLogSum : ∀ y : ℝ, 2 ≤ y →
      (∑ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ))
        ≤ Real.log y + C2)
    (hx : 10 ≤ x) (hy2 : 2 ≤ y) (hyx : y ≤ x) (hM : 1000000 ≤ Real.log y)
    (hαdef : α = 1 - Real.log (Real.log x / Real.log y) / Real.log y) :
    (∑ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime, (p : ℝ) ^ (-α)) ≤
      Real.log (Real.log y) + (1 + C2) * (Real.log x / Real.log y) + C1 := by
  have hMpos : 0 < Real.log y := by linarith
  have hy0 : 0 < y := by linarith
  have hL0 : 0 < Real.log x := Real.log_pos (by linarith)
  have hLgeM : Real.log y ≤ Real.log x := Real.log_le_log hy0 hyx
  set u : ℝ := Real.log x / Real.log y with hu_def
  have hu_ge : 1 ≤ u := (one_le_div hMpos).mpr hLgeM
  have hu0 : 0 < u := div_pos hL0 hMpos
  set S : Finset ℕ := (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime with hS_def
  have hfloor_le : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hterm : ∀ p ∈ S, (p : ℝ) ^ (-α) ≤
      (1 : ℝ) / (p : ℝ) + ((u - 1) / Real.log y) * (Real.log (p : ℝ) / (p : ℝ)) := by
    intro p hp
    rw [hS_def, Finset.mem_filter, Finset.mem_Icc] at hp
    obtain ⟨⟨hp2nat, hpN⟩, _⟩ := hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp2nat
    have hp0 : 0 < (p : ℝ) := by linarith
    have hp_le_y : (p : ℝ) ≤ y := le_trans (by exact_mod_cast hpN) hfloor_le
    have hlogp_nonneg : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
    have hlogp_le : Real.log (p : ℝ) ≤ Real.log y := Real.log_le_log hp0 hp_le_y
    set t : ℝ := Real.log (p : ℝ) / Real.log y with ht_def
    have ht0 : 0 ≤ t := div_nonneg hlogp_nonneg hMpos.le
    have ht1 : t ≤ 1 := (div_le_one hMpos).mpr hlogp_le
    have hconv := rpow_le_one_add_mul hu_ge ht0 ht1
    have hpow_split : (p : ℝ) ^ (-α) = (p : ℝ) ^ (1 - α) * (p : ℝ)⁻¹ := by
      rw [show -α = (1 - α) + (-1 : ℝ) by ring, Real.rpow_add hp0]
      rw [show (p : ℝ) ^ (-1 : ℝ) = (p : ℝ)⁻¹ from Real.rpow_neg_one (p : ℝ)]
    have h1a : 1 - α = Real.log u / Real.log y := by
      have := hαdef; dsimp [u] at this; linarith
    have hpow_u : (p : ℝ) ^ (1 - α) = u ^ t := by
      rw [h1a, Real.rpow_def_of_pos hp0, Real.rpow_def_of_pos hu0]
      congr 1
      dsimp [t]
      field_simp [hMpos.ne']
      ring
    rw [hpow_split, hpow_u]
    calc u ^ t * (p : ℝ)⁻¹ ≤ (1 + t * (u - 1)) * (p : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right hconv (by positivity)
      _ = (1 : ℝ) / (p : ℝ) + ((u - 1) / Real.log y) * (Real.log (p : ℝ) / (p : ℝ)) := by
          dsimp [t]
          field_simp [hMpos.ne', hp0.ne']
          ring
  have hsum_le := Finset.sum_le_sum hterm
  have hsum1 : (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ≤ Real.log (Real.log y) + C1 := by
    simpa [hS_def] using hRecip y hy2
  have hsum2 : (∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ)) ≤ Real.log y + C2 := by
    simpa [hS_def] using hLogSum y hy2
  have hsplit : (∑ p ∈ S, ((1 : ℝ) / (p : ℝ) +
      ((u - 1) / Real.log y) * (Real.log (p : ℝ) / (p : ℝ)))) =
      (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) +
        ((u - 1) / Real.log y) * (∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ)) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  refine hsum_le.trans ?_
  rw [hsplit]
  have hmul_le : ((u - 1) / Real.log y) *
      (∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ)) ≤ ((u - 1) / Real.log y) * (Real.log y + C2) := by
    refine mul_le_mul_of_nonneg_left hsum2 ?_
    have : 0 ≤ u - 1 := by linarith
    positivity
  have hfinal_le : ((u - 1) / Real.log y) * (Real.log y + C2) ≤ u + C2 * u := by
    have h1 : ((u - 1) / Real.log y) * (Real.log y + C2) =
        (u - 1) + (u - 1) * (C2 / Real.log y) := by
      field_simp [hMpos.ne']
      ring
    have h2 : (u - 1) * (C2 / Real.log y) ≤ C2 * u := by
      have hC2le : C2 / Real.log y ≤ C2 := by
        rw [div_le_iff₀ hMpos]
        nlinarith [hC2, hM, hMpos]
      have h3 : (u - 1) * (C2 / Real.log y) ≤ (u - 1) * C2 :=
        mul_le_mul_of_nonneg_left hC2le (by linarith)
      nlinarith [h3, hC2, hu_ge]
    linarith
  nlinarith [hsum1, hmul_le, hfinal_le, hu_ge]

theorem log_eulerAlpha_caseB : CaseBRegimeStatement := by
  obtain ⟨C1, hC1, hRecip⟩ := exists_primeRecip_upper
  obtain ⟨C2, hC2, hLogSum⟩ := exists_mertensLog_upper
  let C3 : ℝ := (3 : ℝ) / (1 - (2 : ℝ) ^ (-(2 / 3) : ℝ)) + 1
  let K : ℝ := max 1 (max (C1 + C3) (1 + C2))
  have hKpos : 0 < K := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_left _ _)
  have hK2 : C1 + C3 ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have hK3 : 1 + C2 ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
  have hC3ge : (3 : ℝ) / (1 - (2 : ℝ) ^ (-(2 / 3) : ℝ)) ≤ C3 := by
    dsimp [C3]; linarith
  refine ⟨K, hKpos, ?_⟩
  intro x y α hx hy2 hyx hM hαge _hαle hαdef
  have hα0 : 0 < α := by linarith
  have hMpos : 0 < Real.log y := by linarith
  have hL0 : 0 < Real.log x := Real.log_pos (by linarith)
  have hu0 : 0 < Real.log x / Real.log y := div_pos hL0 hMpos
  have hlog_le := eulerAlpha_log_le_sum_inv_pow_sub_one hα0 y
  have hdecomp :
      (∑ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) ^ α - 1)) =
      (∑ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime, (p : ℝ) ^ (-α)) +
        ∑ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime,
          ((1 : ℝ) / ((p : ℝ) ^ α - 1) - (p : ℝ) ^ (-α)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  have hdiff := caseB_diff_sum_le hy2 hαge hC3ge
  have hpow := caseB_pow_sum_le hC2 hRecip hLogSum hx hy2 hyx hM hαdef
  have huK : (1 + C2) * (Real.log x / Real.log y) ≤ K * (Real.log x / Real.log y) :=
    mul_le_mul_of_nonneg_right hK3 hu0.le
  calc Real.log (eulerAlpha α y)
      ≤ ∑ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) ^ α - 1) := hlog_le
    _ = (∑ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime, (p : ℝ) ^ (-α)) +
        ∑ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime,
          ((1 : ℝ) / ((p : ℝ) ^ α - 1) - (p : ℝ) ^ (-α)) := hdecomp
    _ ≤ (Real.log (Real.log y) + (1 + C2) * (Real.log x / Real.log y) + C1) + C3 :=
        add_le_add hpow hdiff
    _ = Real.log (Real.log y) + (C1 + C3) + (1 + C2) * (Real.log x / Real.log y) := by ring
    _ ≤ Real.log (Real.log y) + K + K * (Real.log x / Real.log y) :=
        add_le_add (add_le_add_left hK2 _) huK

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

end
