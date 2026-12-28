import Mathlib

set_option maxHeartbeats 1000000

noncomputable section

open scoped BigOperators Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

private lemma rpow_three_halves_eq_sqrt_cube {a : ℝ} (ha : 0 ≤ a) :
    a ^ ((3 : ℝ) / 2) = Real.sqrt a ^ 3 := by
  rw [show (3 : ℝ) / 2 = (1 / 2 : ℝ) * 3 by norm_num, Real.rpow_mul ha, Real.sqrt_eq_rpow]
  exact Real.rpow_natCast _ 3

private lemma mul_sqrt_eq_rpow {a : ℝ} (ha : 0 ≤ a) :
    a * Real.sqrt a = a ^ ((3 : ℝ) / 2) := by
  rw [rpow_three_halves_eq_sqrt_cube ha]
  calc a * Real.sqrt a = Real.sqrt a ^ 2 * Real.sqrt a := by rw [Real.sq_sqrt ha]
    _ = Real.sqrt a ^ 3 := by ring

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma log_two_lt_one : Real.log 2 < 1 := by
  have h := Real.log_lt_sub_one_of_pos (show (0:ℝ) < 2 by norm_num) (by norm_num)
  norm_num at h
  exact h

private lemma sqrt_ratio {D a : ℝ} (hD : 0 < D) (ha : 0 ≤ a) :
    Real.sqrt (3 * a / D) = 3 * Real.sqrt (a * D / 3) / D := by
  set s := Real.sqrt (a * D / 3) with hsdef
  set r := Real.sqrt (3 * a / D) with hrdef
  have hs2 : s ^ 2 = a * D / 3 := by
    rw [hsdef, Real.sq_sqrt (by positivity)]
  have hr2 : r ^ 2 = 3 * a / D := by
    rw [hrdef, Real.sq_sqrt (by positivity)]
  have hs0 : 0 ≤ s := by
    rw [hsdef]; exact Real.sqrt_nonneg _
  have hr0 : 0 ≤ r := by
    rw [hrdef]; exact Real.sqrt_nonneg _
  have hnonneg : 0 ≤ 3 * s / D := by positivity
  have hsq : (3 * s / D) ^ 2 = 3 * a / D := by
    rw [div_pow, mul_pow, hs2]
    field_simp
    ring
  rw [← pow_left_inj₀ hr0 hnonneg (by norm_num : (2:ℕ) ≠ 0)]
  rw [hr2, hsq]

private lemma sqrt_three_halves_eq {D L a : ℝ} (hD : 0 < D) (hL : 0 < L) (ha : 0 ≤ a) :
    Real.sqrt (3 * a / D) / L = 3 * (L * Real.sqrt (a * D / 3)) / (D * L ^ 2) := by
  rw [sqrt_ratio hD ha]
  field_simp
  ring

private lemma cubic_at_max {D L a : ℝ} (hD : 0 < D) (hL : 0 < L) (ha : 0 ≤ a) :
    a * (L * Real.sqrt (a * D / 3)) -
      (L * Real.sqrt (a * D / 3)) ^ 3 / (D * L ^ 2)
    = (2 / 3) * Real.sqrt (D / 3) * a ^ ((3:ℝ)/2) * L := by
  set s := Real.sqrt (a * D / 3) with hsdef
  have hs2 : s ^ 2 = a * D / 3 := by
    rw [hsdef, Real.sq_sqrt (by positivity)]
  have hD0 : D ≠ 0 := hD.ne'
  have hL0 : L ≠ 0 := hL.ne'
  have h1 : a * (L * s) - (L * s) ^ 3 / (D * L ^ 2) = (2 / 3) * a * (L * s) := by
    have hcube : (L * s) ^ 3 = (L * s) * (L * s) ^ 2 := by ring
    have hLs2 : (L * s) ^ 2 = a * D * L ^ 2 / 3 := by
      rw [mul_pow, hs2]; field_simp; ring
    rw [hcube, hLs2]
    field_simp
    ring
  rw [h1]
  have hsqrt : s = Real.sqrt a * Real.sqrt (D / 3) := by
    rw [hsdef, show a * D / 3 = a * (D / 3) by ring, Real.sqrt_mul ha]
  rw [hsqrt]
  calc (2 / 3) * a * (L * (Real.sqrt a * Real.sqrt (D / 3)))
      = (2 / 3) * (a * Real.sqrt a) * Real.sqrt (D / 3) * L := by ring
    _ = (2 / 3) * (a ^ ((3:ℝ)/2)) * Real.sqrt (D / 3) * L := by rw [mul_sqrt_eq_rpow ha]
    _ = (2 / 3) * Real.sqrt (D / 3) * a ^ ((3:ℝ)/2) * L := by ring

private lemma cubic_diff_expansion {D L a x : ℝ} (hD : 0 < D) (hL : 0 < L) (ha : 0 ≤ a) :
    a * x - x ^ 3 / (D * L ^ 2)
      - (a * (L * Real.sqrt (a * D / 3)) - (L * Real.sqrt (a * D / 3)) ^ 3 / (D * L ^ 2))
    = - (Real.sqrt (3 * a / D) / L) * (x - L * Real.sqrt (a * D / 3)) ^ 2
      - (x - L * Real.sqrt (a * D / 3)) ^ 3 / (D * L ^ 2) := by
  set s := Real.sqrt (a * D / 3) with hsdef
  set r := Real.sqrt (3 * a / D) with hrdef
  have hs2 : s ^ 2 = a * D / 3 := by
    rw [hsdef, Real.sq_sqrt (by positivity)]
  have hγ : r / L = 3 * s / (D * L) := by
    rw [hrdef, sqrt_ratio hD ha, ← hsdef, div_div]
  rw [hγ]
  set z := x - L * s with hzdef
  have hxz : x = L * s + z := by rw [hzdef]; ring
  rw [hxz]
  have hD0 : D ≠ 0 := hD.ne'
  have hL0 : L ≠ 0 := hL.ne'
  have haeq : a = 3 * s ^ 2 / D := by
    field_simp
    nlinarith [hs2]
  rw [haeq]
  field_simp
  ring

private lemma cubic_diff_le {D L a x : ℝ} (hD : 0 < D) (hL : 1 ≤ L) (ha : 0 ≤ a) (hx : 0 ≤ x) :
    a * x - x ^ 3 / (D * L ^ 2)
      - (a * (L * Real.sqrt (a * D / 3)) - (L * Real.sqrt (a * D / 3)) ^ 3 / (D * L ^ 2))
    ≤ - (Real.sqrt (3 * a / D) / L) / 2 * (x - L * Real.sqrt (a * D / 3)) ^ 2 := by
  have hL0 : 0 < L := by linarith
  set s := Real.sqrt (a * D / 3) with hsdef
  set r := Real.sqrt (3 * a / D) with hrdef
  have hs2 : s ^ 2 = a * D / 3 := by
    rw [hsdef, Real.sq_sqrt (by positivity)]
  have hs0 : 0 ≤ s := by
    rw [hsdef]; exact Real.sqrt_nonneg _
  have hr0 : 0 ≤ r := by
    rw [hrdef]; exact Real.sqrt_nonneg _
  have hγ : r / L = 3 * s / (D * L) := by
    rw [hrdef, sqrt_ratio hD ha, ← hsdef, div_div]
  have hγnn : 0 ≤ r / L := div_nonneg hr0 hL0.le
  rw [cubic_diff_expansion hD hL0 ha (x := x)]
  rw [hγ]
  set z := x - L * s with hzdef
  rcases le_total 0 z with hz | hz
  · have hz3 : 0 ≤ z ^ 3 := by positivity
    have hDL : 0 < D * L ^ 2 := by positivity
    have hdiv : 0 ≤ z ^ 3 / (D * L ^ 2) := div_nonneg hz3 hDL.le
    have hz2 : 0 ≤ z ^ 2 := sq_nonneg z
    nlinarith [hdiv, hz2, hγnn]
  · have hw : 0 ≤ -z := by linarith
    have hxeq : x = L * s + z := by rw [hzdef]; ring
    have hwle : -z ≤ L * s := by linarith
    have hx0γ : L * s = (3 * s / (D * L)) * (D * L ^ 2) / 3 := by
      field_simp
      ring
    have hwle2 : -z ≤ (3 * s / (D * L)) * (D * L ^ 2) / 2 := by
      nlinarith [hγnn, hwle, hx0γ]
    have hDL : 0 < D * L ^ 2 := by positivity
    have hdiv : (-z) / (D * L ^ 2) ≤ (3 * s / (D * L)) / 2 := by
      rw [div_le_iff₀ hDL]
      nlinarith [hwle2]
    have hmul : (-z) ^ 2 * ((-z) / (D * L ^ 2))
        ≤ (-z) ^ 2 * ((3 * s / (D * L)) / 2) :=
      mul_le_mul_of_nonneg_left hdiv (sq_nonneg _)
    have hwcube : (-z) ^ 3 / (D * L ^ 2) = (-z) ^ 2 * ((-z) / (D * L ^ 2)) := by
      field_simp
      ring
    have hzcube : z ^ 3 = - ((-z) ^ 3) := by ring
    have hz2eq : (-z) ^ 2 = z ^ 2 := by ring
    have hineq : (-z) ^ 3 / (D * L ^ 2) ≤ (3 * s / (D * L)) / 2 * z ^ 2 := by
      calc (-z) ^ 3 / (D * L ^ 2) = (-z) ^ 2 * ((-z) / (D * L ^ 2)) := hwcube
        _ ≤ (-z) ^ 2 * ((3 * s / (D * L)) / 2) := hmul
        _ = (3 * s / (D * L)) / 2 * z ^ 2 := by rw [hz2eq]; ring
    have hneg : - z ^ 3 / (D * L ^ 2) = (-z) ^ 3 / (D * L ^ 2) := by
      rw [show (-z) ^ 3 = - z ^ 3 by ring]
    rw [show - (3 * s / (D * L)) * z ^ 2 - z ^ 3 / (D * L ^ 2)
        = - (3 * s / (D * L)) * z ^ 2 + (- z ^ 3 / (D * L ^ 2)) by ring, hneg]
    nlinarith [hineq]


private lemma exp_sq_sum_range_le {lam : ℝ} (hlam : 0 < lam) (N : ℕ) :
    ∑ k ∈ Finset.range N, Real.exp (-(lam * (k : ℝ)) ^ 2) ≤ 1 + 3 / lam := by
  set K : ℕ := ⌊1 / lam⌋₊ + 1 with hKdef
  have hKgt : 1 / lam < (K : ℝ) := by
    rw [hKdef]
    push_cast
    exact Nat.lt_floor_add_one (1 / lam)
  have hKle : (K : ℝ) ≤ 1 / lam + 1 := by
    rw [hKdef]
    push_cast
    have := Nat.floor_le (show 0 ≤ 1 / lam by positivity)
    linarith
  have hKpos : 0 < K := Nat.succ_pos _
  have hterm1 : ∀ k ∈ Finset.range K, Real.exp (-(lam * (k : ℝ)) ^ 2) ≤ 1 := by
    intro k hk
    rw [Real.exp_le_one_iff]
    have : 0 ≤ (lam * (k : ℝ)) ^ 2 := sq_nonneg _
    linarith
  have hpart1 : ∑ k ∈ Finset.range K, Real.exp (-(lam * (k : ℝ)) ^ 2) ≤ 1 / lam + 1 := by
    calc ∑ k ∈ Finset.range K, Real.exp (-(lam * (k : ℝ)) ^ 2)
        ≤ ∑ k ∈ Finset.range K, (1 : ℝ) := Finset.sum_le_sum hterm1
      _ = (K : ℝ) := by simp
      _ ≤ 1 / lam + 1 := hKle
  rcases le_total N K with hNK | hKN
  · have htermN : ∀ k ∈ Finset.range N, Real.exp (-(lam * (k : ℝ)) ^ 2) ≤ 1 := by
      intro k hk
      rw [Real.exp_le_one_iff]
      have : 0 ≤ (lam * (k : ℝ)) ^ 2 := sq_nonneg _
      linarith
    calc ∑ k ∈ Finset.range N, Real.exp (-(lam * (k : ℝ)) ^ 2)
        ≤ ∑ k ∈ Finset.range N, (1 : ℝ) := Finset.sum_le_sum htermN
      _ = (N : ℝ) := by simp
      _ ≤ (K : ℝ) := by exact_mod_cast hNK
      _ ≤ 1 / lam + 1 := hKle
      _ ≤ 1 + 3 / lam := by
          have hpos : 0 < 1 / lam := by positivity
          have hle' : 1 / lam ≤ 3 / lam := by
            rw [div_le_div_iff₀ hlam hlam]
            nlinarith
          linarith
  · rw [← Finset.sum_range_add_sum_Ico (fun k : ℕ => Real.exp (-(lam * (k : ℝ)) ^ 2)) hKN]
    have hpart2 : ∑ k ∈ Finset.Ico K N, Real.exp (-(lam * (k : ℝ)) ^ 2) ≤ 2 / lam := by
      set ρ : ℝ := Real.exp (-lam) with hρdef
      have hρ0 : 0 ≤ ρ := (Real.exp_pos _).le
      have hρ1 : ρ < 1 := by
        rw [hρdef, Real.exp_lt_one_iff]
        linarith
      have hterm2 : ∀ k ∈ Finset.Ico K N, Real.exp (-(lam * (k : ℝ)) ^ 2) ≤ ρ ^ k := by
        intro k hk
        have hkK : K ≤ k := (Finset.mem_Ico.mp hk).1
        have hkge : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkK
        have hlamK_gt : 1 < lam * (K : ℝ) := by
          have h1 : lam * (1 / lam) < lam * (K : ℝ) := by
            apply mul_lt_mul_of_pos_left hKgt hlam
          have h2 : lam * (1 / lam) = 1 := by field_simp
          linarith
        have hlamk_gt : 1 < lam * (k : ℝ) := by nlinarith [hlamK_gt, hlam, hkge]
        have hsq : lam * (k : ℝ) ≤ (lam * (k : ℝ)) ^ 2 := by
          have hpos : 0 < lam * (k : ℝ) := by linarith
          nlinarith [mul_pos hpos (show 0 < lam * (k : ℝ) - 1 by linarith)]
        have hexp : Real.exp (-(lam * (k : ℝ)) ^ 2) ≤ Real.exp (-(lam * (k : ℝ))) := by
          apply Real.exp_le_exp.mpr
          linarith
        have hexp2 : Real.exp (-(lam * (k : ℝ))) = ρ ^ k := by
          rw [hρdef, show -(lam * (k : ℝ)) = (k : ℝ) * (-lam) by ring, Real.exp_nat_mul]
        linarith
      have hgeom : ∑ m ∈ Finset.range (N - K), ρ ^ m ≤ 1 / (1 - ρ) := by
        have h1ρ : 0 < 1 - ρ := by linarith
        rw [le_div_iff₀ h1ρ]
        have hgm := geom_sum_mul ρ (N - K)
        have hpow : 0 ≤ ρ ^ (N - K) := pow_nonneg hρ0 _
        nlinarith [hgm]
      have hsumIco : ∑ k ∈ Finset.Ico K N, ρ ^ k
          = ρ ^ K * ∑ m ∈ Finset.range (N - K), ρ ^ m := by
        rw [Finset.sum_Ico_eq_sum_range (fun k => ρ ^ k) K N, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m hm
        rw [pow_add]
      have hpowK : ρ ^ K ≤ ρ := by
        obtain ⟨K', hK'⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
        rw [hK', pow_succ]
        have hle1 : ρ ^ K' ≤ 1 := pow_le_one₀ hρ0 hρ1.le
        have := mul_le_mul_of_nonneg_right hle1 hρ0
        simpa using this
      have h1ρpos : 0 ≤ 1 / (1 - ρ) := by
        have : 0 < 1 - ρ := by linarith
        positivity
      have hkey : ρ * (1 / (1 - ρ)) = 1 / (Real.exp lam - 1) := by
        rw [hρdef, Real.exp_neg]
        have he : Real.exp lam ≠ 0 := Real.exp_ne_zero lam
        field_simp
      have hfinal : ρ * (1 / (1 - ρ)) ≤ 2 / lam := by
        rw [hkey]
        have hexplam : 0 < Real.exp lam - 1 := by
          have := Real.add_one_le_exp lam
          linarith
        have hle : 1 / (Real.exp lam - 1) ≤ 1 / lam := by
          apply one_div_le_one_div_of_le hlam
          have := Real.add_one_le_exp lam
          linarith
        have h2 : 1 / lam ≤ 2 / lam := by
          apply div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 2) hlam.le
        linarith
      calc ∑ k ∈ Finset.Ico K N, Real.exp (-(lam * (k : ℝ)) ^ 2)
          ≤ ∑ k ∈ Finset.Ico K N, ρ ^ k := Finset.sum_le_sum hterm2
        _ = ρ ^ K * ∑ m ∈ Finset.range (N - K), ρ ^ m := hsumIco
        _ ≤ ρ ^ K * (1 / (1 - ρ)) :=
            mul_le_mul_of_nonneg_left hgeom (pow_nonneg hρ0 K)
        _ ≤ ρ * (1 / (1 - ρ)) :=
            mul_le_mul_of_nonneg_right hpowK h1ρpos
        _ ≤ 2 / lam := hfinal
    have hcombine : (1 / lam + 1) + 2 / lam = 1 + 3 / lam := by
      field_simp
      ring
    linarith [hpart1, hpart2, hcombine]

private lemma gaussian_lattice_sum {lam t : ℝ} (hlam : 0 < lam) (ht : 0 ≤ t) (r : ℕ) :
    ∑ j ∈ Finset.range r, Real.exp (-(lam * (j : ℝ) - t) ^ 2) ≤ 2 + 6 / lam := by
  set m : ℕ := ⌊t / lam⌋₊ with hmdef
  have hdivnonneg : 0 ≤ t / lam := div_nonneg ht hlam.le
  have hm_le : lam * (m : ℝ) ≤ t := by
    have h := Nat.floor_le hdivnonneg
    have h2 : lam * (m : ℝ) ≤ lam * (t / lam) := mul_le_mul_of_nonneg_left h hlam.le
    have h3 : lam * (t / lam) = t := by field_simp
    linarith
  have hm_lt : t < lam * ((m : ℝ) + 1) := by
    have h := Nat.lt_floor_add_one (t / lam)
    have h2 : lam * (t / lam) < lam * ((m : ℝ) + 1) := by
      apply mul_lt_mul_of_pos_left _ hlam
      exact h
    have h3 : lam * (t / lam) = t := by field_simp
    linarith
  classical
  set f : ℕ → ℝ := fun j => Real.exp (-(lam * (j : ℝ) - t) ^ 2) with hfdef
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range r) (fun j => j ≤ m) f
  rw [← hsplit]
  have hS1 : ∑ j ∈ (Finset.range r).filter (fun j => j ≤ m), f j
      ≤ 1 + 3 / lam := by
    have hbm : ∀ j ∈ (Finset.range r).filter (fun j => j ≤ m),
        f j ≤ Real.exp (-(lam * ((m - j : ℕ) : ℝ)) ^ 2) := by
      intro j hj
      have hjle : j ≤ m := (Finset.mem_filter.mp hj).2
      have hjlt : j < m + 1 := Nat.lt_succ_of_le hjle
      have hcast : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast hjle
      have hlamj_le : lam * (j : ℝ) ≤ t := by nlinarith [hm_le, hlam, hcast]
      have hdiff : t - lam * (j : ℝ) = (t - lam * (m : ℝ)) + lam * ((m - j : ℕ) : ℝ) := by
        have hcastsub : ((m - j : ℕ) : ℝ) = (m : ℝ) - (j : ℝ) := by
          exact Nat.cast_sub hjle
        rw [hcastsub]; ring
      have hdiffnonneg : 0 ≤ t - lam * (j : ℝ) := by linarith
      have hknonneg : 0 ≤ lam * ((m - j : ℕ) : ℝ) := by positivity
      have hkle : lam * ((m - j : ℕ) : ℝ) ≤ t - lam * (j : ℝ) := by
        rw [hdiff]; linarith [hm_le]
      have hsq : (lam * ((m - j : ℕ) : ℝ)) ^ 2 ≤ (lam * (j : ℝ) - t) ^ 2 := by
        have h1 : (lam * (j : ℝ) - t) ^ 2 = (t - lam * (j : ℝ)) ^ 2 := by ring
        rw [h1]
        exact pow_le_pow_left₀ hknonneg hkle 2
      apply Real.exp_le_exp.mpr
      linarith
    have hstep1 : ∑ j ∈ (Finset.range r).filter (fun j => j ≤ m), f j
        ≤ ∑ j ∈ (Finset.range r).filter (fun j => j ≤ m),
            Real.exp (-(lam * ((m - j : ℕ) : ℝ)) ^ 2) :=
      Finset.sum_le_sum hbm
    have hsub : (Finset.range r).filter (fun j => j ≤ m) ⊆ Finset.range (m + 1) := by
      intro j hj
      have hjle : j ≤ m := (Finset.mem_filter.mp hj).2
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hjle)
    have hstep2 : ∑ j ∈ (Finset.range r).filter (fun j => j ≤ m),
          Real.exp (-(lam * ((m - j : ℕ) : ℝ)) ^ 2)
        ≤ ∑ j ∈ Finset.range (m + 1), Real.exp (-(lam * ((m - j : ℕ) : ℝ)) ^ 2) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (by
        intro j hj hjn; positivity)
    have hstep3 : ∑ j ∈ Finset.range (m + 1), Real.exp (-(lam * ((m - j : ℕ) : ℝ)) ^ 2)
        = ∑ k ∈ Finset.range (m + 1), Real.exp (-(lam * (k : ℝ)) ^ 2) := by
      have h := Finset.sum_range_reflect (fun k : ℕ => Real.exp (-(lam * (k : ℝ)) ^ 2)) (m + 1)
      simpa using h
    have hstep4 : ∑ k ∈ Finset.range (m + 1), Real.exp (-(lam * (k : ℝ)) ^ 2) ≤ 1 + 3 / lam :=
      exp_sq_sum_range_le hlam (m + 1)
    linarith
  have hS2 : ∑ j ∈ (Finset.range r).filter (fun j => ¬ j ≤ m), f j
      ≤ 1 + 3 / lam := by
    have hbm : ∀ j ∈ (Finset.range r).filter (fun j => ¬ j ≤ m),
        f j ≤ Real.exp (-(lam * ((j - (m + 1) : ℕ) : ℝ)) ^ 2) := by
      intro j hj
      have hjmem := Finset.mem_filter.mp hj
      have hjnot : ¬ j ≤ m := hjmem.2
      have hjge : m + 1 ≤ j := by omega
      have hcast : ((m + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjge
      have hdiff : lam * (j : ℝ) - t
          = lam * ((j - (m + 1) : ℕ) : ℝ) + (lam * ((m : ℝ) + 1) - t) := by
        have hcastsub : ((j - (m + 1) : ℕ) : ℝ) = (j : ℝ) - ((m : ℝ) + 1) := by
          have : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
          rw [Nat.cast_sub hjge]
          push_cast
          ring
        rw [hcastsub]; ring
      have hsecond : 0 < lam * ((m : ℝ) + 1) - t := by linarith [hm_lt]
      have hknonneg : 0 ≤ lam * ((j - (m + 1) : ℕ) : ℝ) := by positivity
      have hle : lam * ((j - (m + 1) : ℕ) : ℝ) ≤ lam * (j : ℝ) - t := by
        rw [hdiff]; linarith
      have hsq : (lam * ((j - (m + 1) : ℕ) : ℝ)) ^ 2 ≤ (lam * (j : ℝ) - t) ^ 2 :=
        pow_le_pow_left₀ hknonneg hle 2
      apply Real.exp_le_exp.mpr
      linarith
    have hstep1 : ∑ j ∈ (Finset.range r).filter (fun j => ¬ j ≤ m), f j
        ≤ ∑ j ∈ (Finset.range r).filter (fun j => ¬ j ≤ m),
            Real.exp (-(lam * ((j - (m + 1) : ℕ) : ℝ)) ^ 2) :=
      Finset.sum_le_sum hbm
    have hsub : (Finset.range r).filter (fun j => ¬ j ≤ m) ⊆ Finset.Ico (m + 1) r := by
      intro j hj
      have hjmem := Finset.mem_filter.mp hj
      have hjrange := Finset.mem_range.mp hjmem.1
      have hjge : m + 1 ≤ j := by omega
      exact Finset.mem_Ico.mpr ⟨hjge, hjrange⟩
    have hstep2 : ∑ j ∈ (Finset.range r).filter (fun j => ¬ j ≤ m),
          Real.exp (-(lam * ((j - (m + 1) : ℕ) : ℝ)) ^ 2)
        ≤ ∑ j ∈ Finset.Ico (m + 1) r,
            Real.exp (-(lam * ((j - (m + 1) : ℕ) : ℝ)) ^ 2) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (by
        intro j hj hjn; positivity)
    have hstep3 : ∑ j ∈ Finset.Ico (m + 1) r,
          Real.exp (-(lam * ((j - (m + 1) : ℕ) : ℝ)) ^ 2)
        = ∑ k ∈ Finset.range (r - (m + 1)), Real.exp (-(lam * (k : ℝ)) ^ 2) := by
      rw [Finset.sum_Ico_eq_sum_range (fun j => Real.exp (-(lam * ((j - (m + 1) : ℕ) : ℝ)) ^ 2)) (m + 1) r]
      apply Finset.sum_congr rfl
      intro k hk
      have : ((m + 1) + k) - (m + 1) = k := by omega
      rw [this]
    have hstep4 : ∑ k ∈ Finset.range (r - (m + 1)), Real.exp (-(lam * (k : ℝ)) ^ 2) ≤ 1 + 3 / lam :=
      exp_sq_sum_range_le hlam (r - (m + 1))
    linarith
  have htot : (∑ j ∈ (Finset.range r).filter (fun j => j ≤ m), f j)
      + (∑ j ∈ (Finset.range r).filter (fun j => ¬ j ≤ m), f j) ≤ 2 + 6 / lam := by
    have hcombine : (1 + 3 / lam) + (1 + 3 / lam) = 2 + 6 / lam := by
      field_simp
      ring
    linarith [hS1, hS2, hcombine]
  have hleft : (∑ j ∈ (Finset.range r).filter (fun j => j ≤ m), f j)
      + (∑ j ∈ (Finset.range r).filter (fun j => ¬ j ≤ m), f j)
      = ∑ j ∈ Finset.range r, f j := by
    rw [Finset.sum_filter_add_sum_filter_not]
  linarith


private lemma cubic_case1 {D a L : ℝ} (hD : 0 < D) (hL : 1 ≤ L) (ha : 0 ≤ a)
    (h1 : a * L ^ ((2 : ℝ) / 3) ≤ 1) (r : ℕ) :
    ∑ j ∈ Finset.range r,
        Real.exp (a * ((j : ℝ) * Real.log 2) -
          ((j : ℝ) * Real.log 2) ^ 3 / (D * L ^ 2))
      ≤ ((Real.sqrt (2 * D) / Real.log 2 + 1) * Real.exp (Real.sqrt (2 * D))
          + (1 + 1 / (3 * Real.log 2))) * L ^ ((2 : ℝ) / 3) := by
  set c : ℝ := Real.log 2 with hcdef
  have hc : 0 < c := by rw [hcdef]; exact log_two_pos
  have hL0 : 0 < L := by linarith
  have hLpowpos : 0 < L ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hL0 _
  have hLpow1 : 1 ≤ L ^ ((2 : ℝ) / 3) := by
    have h := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1) hL (by norm_num : (0:ℝ) ≤ (2:ℝ)/3)
    simpa using h
  have hprod : L ^ ((2 : ℝ) / 3) * L ^ ((4 : ℝ) / 3) = L ^ 2 := by
    rw [← Real.rpow_add hL0]
    have h23 : ((2:ℝ)/3 + (4:ℝ)/3) = ((2:ℕ):ℝ) := by norm_num
    rw [h23, Real.rpow_natCast]
  have hLpow_sq : (L ^ ((2 : ℝ) / 3)) ^ 2 = L ^ ((4 : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    norm_num
  set X : ℝ := Real.sqrt (2 * D) * L ^ ((2 : ℝ) / 3) with hXdef
  have hXpos : 0 < X := by positivity
  set J : ℕ := ⌊X / c⌋₊ + 1 with hJdef
  have hXdiv_nonneg : 0 ≤ X / c := div_nonneg hXpos.le hc.le
  have hJgt : X / c < (J : ℝ) := by
    rw [hJdef]; push_cast; exact Nat.lt_floor_add_one (X / c)
  have hJle : (J : ℝ) ≤ X / c + 1 := by
    rw [hJdef]; push_cast
    have := Nat.floor_le hXdiv_nonneg
    linarith
  -- split the sum
  rw [← Finset.sum_range_add_sum_Ico (fun j : ℕ =>
      Real.exp (a * ((j : ℝ) * c) - ((j : ℝ) * c) ^ 3 / (D * L ^ 2)))
      (min_le_left r J)]
  -- first part
  have hpart1 : ∑ j ∈ Finset.range (min r J),
        Real.exp (a * ((j : ℝ) * c) - ((j : ℝ) * c) ^ 3 / (D * L ^ 2))
      ≤ ((Real.sqrt (2 * D) / c + 1) * Real.exp (Real.sqrt (2 * D)))
          * L ^ ((2 : ℝ) / 3) := by
    have hterm : ∀ j ∈ Finset.range (min r J),
        Real.exp (a * ((j : ℝ) * c) - ((j : ℝ) * c) ^ 3 / (D * L ^ 2))
          ≤ Real.exp (Real.sqrt (2 * D)) := by
      intro j hj
      have hjltmin : j < min r J := Finset.mem_range.mp hj
      have hjleJ : j ≤ J := by omega
      have hjlefloor : j ≤ ⌊X / c⌋₊ := by
        have : J = ⌊X / c⌋₊ + 1 := hJdef
        omega
      have hjcast : (j : ℝ) ≤ X / c := by
        have hfloor := Nat.floor_le hXdiv_nonneg
        have hle : (j : ℝ) ≤ ((⌊X / c⌋₊ : ℕ) : ℝ) := by exact_mod_cast hjlefloor
        linarith
      have hu_le : (j : ℝ) * c ≤ X := by
        calc (j : ℝ) * c ≤ (X / c) * c := mul_le_mul_of_nonneg_right hjcast hc.le
          _ = X := by field_simp
      have hcube_nonneg : 0 ≤ ((j : ℝ) * c) ^ 3 / (D * L ^ 2) := by positivity
      have haX : a * ((j : ℝ) * c) ≤ Real.sqrt (2 * D) := by
        calc a * ((j : ℝ) * c) ≤ a * X := mul_le_mul_of_nonneg_left hu_le ha
          _ = (a * L ^ ((2 : ℝ) / 3)) * Real.sqrt (2 * D) := by rw [hXdef]; ring
          _ ≤ 1 * Real.sqrt (2 * D) :=
              mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
          _ = Real.sqrt (2 * D) := one_mul _
      apply Real.exp_le_exp.mpr
      linarith
    calc ∑ j ∈ Finset.range (min r J),
          Real.exp (a * ((j : ℝ) * c) - ((j : ℝ) * c) ^ 3 / (D * L ^ 2))
        ≤ ∑ j ∈ Finset.range (min r J), Real.exp (Real.sqrt (2 * D)) :=
            Finset.sum_le_sum hterm
      _ = ((min r J : ℕ) : ℝ) * Real.exp (Real.sqrt (2 * D)) := by simp
      _ ≤ (J : ℝ) * Real.exp (Real.sqrt (2 * D)) := by
            apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
            exact_mod_cast min_le_right r J
      _ ≤ (X / c + 1) * Real.exp (Real.sqrt (2 * D)) :=
            mul_le_mul_of_nonneg_right hJle (Real.exp_pos _).le
      _ ≤ ((Real.sqrt (2 * D) / c + 1) * Real.exp (Real.sqrt (2 * D)))
            * L ^ ((2 : ℝ) / 3) := by
            have hXc : X / c + 1 = (Real.sqrt (2 * D) / c) * L ^ ((2 : ℝ) / 3) + 1 := by
              rw [hXdef]; field_simp
            rw [hXc]
            set C : ℝ := Real.sqrt (2 * D) / c with hCdef
            have hCnn : 0 ≤ C := div_nonneg (Real.sqrt_nonneg _) hc.le
            have hle1 : C * L ^ ((2 : ℝ) / 3) + 1
                ≤ C * L ^ ((2 : ℝ) / 3) + L ^ ((2 : ℝ) / 3) := by linarith [hLpow1]
            have h2 := mul_le_mul_of_nonneg_right hle1 (Real.exp_pos (Real.sqrt (2 * D))).le
            have hring : (C * L ^ ((2 : ℝ) / 3) + L ^ ((2 : ℝ) / 3))
                * Real.exp (Real.sqrt (2 * D))
                = ((Real.sqrt (2 * D) / c + 1) * Real.exp (Real.sqrt (2 * D)))
                    * L ^ ((2 : ℝ) / 3) := by
              rw [hCdef]; ring
            linarith [h2, hring]
  -- second part: tail
  have htail : ∑ j ∈ Finset.Ico (min r J) r,
        Real.exp (a * ((j : ℝ) * c) - ((j : ℝ) * c) ^ 3 / (D * L ^ 2))
      ≤ (1 + 1 / (3 * c)) * L ^ ((2 : ℝ) / 3) := by
    set g : ℝ → ℝ := fun x => x ^ 3 / (2 * D * L ^ 2) with hgdef
    have hDL2 : 0 < 2 * D * L ^ 2 := by positivity
    have hjgeJ : ∀ j, j ∈ Finset.Ico (min r J) r → J ≤ j := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      by_cases hrJ : r ≤ J
      · have hmin : min r J = r := min_eq_left hrJ
        omega
      · have hmin : min r J = J := min_eq_right (le_of_not_ge hrJ)
        omega
    have hu_gtX : ∀ j, J ≤ j → X < (j : ℝ) * c := by
      intro j hj
      have hJcast : (J : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      have h1' : X / c < (j : ℝ) := by linarith [hJgt, hJcast]
      calc X = (X / c) * c := by field_simp
        _ < (j : ℝ) * c := mul_lt_mul_of_pos_right h1' hc
    have hX2 : X ^ 2 = 2 * D * L ^ ((4 : ℝ) / 3) := by
      rw [hXdef, mul_pow, Real.sq_sqrt (by positivity), hLpow_sq]
    have haL2 : a * L ^ 2 ≤ L ^ ((4 : ℝ) / 3) := by
      calc a * L ^ 2 = (a * L ^ ((2 : ℝ) / 3)) * L ^ ((4 : ℝ) / 3) := by
            rw [← hprod]; ring
        _ ≤ 1 * L ^ ((4 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hL0 _).le
        _ = L ^ ((4 : ℝ) / 3) := one_mul _
    have hterm_tail : ∀ j ∈ Finset.Ico (min r J) r,
        Real.exp (a * ((j : ℝ) * c) - ((j : ℝ) * c) ^ 3 / (D * L ^ 2))
          ≤ Real.exp (-g ((j : ℝ) * c)) := by
      intro j hj
      have hJle := hjgeJ j hj
      have hu_gt := hu_gtX j hJle
      have hupos : 0 < (j : ℝ) * c := by linarith [hXpos]
      have hu2_gt : 2 * D * L ^ ((4 : ℝ) / 3) < ((j : ℝ) * c) ^ 2 := by
        have hsq := pow_lt_pow_left₀ hu_gt hXpos.le (by norm_num : (2:ℕ) ≠ 0)
        rwa [← hX2]
      have haubound : a * ((j : ℝ) * c) ≤ ((j : ℝ) * c) ^ 3 / (2 * D * L ^ 2) := by
        have hcomp : a * (2 * D * L ^ 2) < ((j : ℝ) * c) ^ 2 := by
          have h1' : a * (2 * D * L ^ 2) = 2 * D * (a * L ^ 2) := by ring
          rw [h1']
          have h2' : 2 * D * (a * L ^ 2) ≤ 2 * D * L ^ ((4 : ℝ) / 3) := by
            apply mul_le_mul_of_nonneg_left haL2 (by positivity)
          linarith
        have hlt : a < ((j : ℝ) * c) ^ 2 / (2 * D * L ^ 2) := by
          rw [lt_div_iff₀ hDL2]
          linarith
        have hmul := mul_le_mul_of_nonneg_right hlt.le (le_of_lt hupos)
        calc a * ((j : ℝ) * c) ≤ (((j : ℝ) * c) ^ 2 / (2 * D * L ^ 2)) * ((j : ℝ) * c) := hmul
          _ = ((j : ℝ) * c) ^ 3 / (2 * D * L ^ 2) := by field_simp; ring
      apply Real.exp_le_exp.mpr
      rw [hgdef]
      have hdouble : ((j : ℝ) * c) ^ 3 / (D * L ^ 2)
          = 2 * (((j : ℝ) * c) ^ 3 / (2 * D * L ^ 2)) := by
        field_simp
        ring
      linarith
    set δ : ℝ := 3 * c / L ^ ((2 : ℝ) / 3) with hδdef
    have hδpos : 0 < δ := by rw [hδdef]; positivity
    set ρ : ℝ := Real.exp (-δ) with hρdef
    have hρ0 : 0 ≤ ρ := (Real.exp_pos _).le
    have hρ1 : ρ < 1 := by
      rw [hρdef, Real.exp_lt_one_iff]; linarith
    have hstep : ∀ j, J ≤ j →
        g (((j + 1 : ℕ) : ℝ) * c) - g ((j : ℝ) * c) ≥ δ := by
      intro j hj
      have hu_gt := hu_gtX j hj
      have hu2_gt : 2 * D * L ^ ((4 : ℝ) / 3) < ((j : ℝ) * c) ^ 2 := by
        have hsq := pow_lt_pow_left₀ hu_gt hXpos.le (by norm_num : (2:ℕ) ≠ 0)
        rwa [← hX2]
      have hcube : (((j + 1 : ℕ) : ℝ) * c) ^ 3 - ((j : ℝ) * c) ^ 3
          = 3 * ((j : ℝ) * c) ^ 2 * c + 3 * ((j : ℝ) * c) * c ^ 2 + c ^ 3 := by
        have hu1 : ((j + 1 : ℕ) : ℝ) * c = (j : ℝ) * c + c := by push_cast; ring
        rw [hu1]; ring
      have hdiff_eq : g (((j + 1 : ℕ) : ℝ) * c) - g ((j : ℝ) * c)
          = ((((j + 1 : ℕ) : ℝ) * c) ^ 3 - ((j : ℝ) * c) ^ 3) / (2 * D * L ^ 2) := by
        rw [hgdef]; field_simp
      have hnonneg : 0 ≤ 3 * ((j : ℝ) * c) * c ^ 2 + c ^ 3 := by positivity
      have hge1 : 3 * (2 * D * L ^ ((4 : ℝ) / 3)) * c ≤ 3 * ((j : ℝ) * c) ^ 2 * c := by
        calc 3 * (2 * D * L ^ ((4 : ℝ) / 3)) * c
            = (3 * c) * (2 * D * L ^ ((4 : ℝ) / 3)) := by ring
          _ ≤ (3 * c) * ((j : ℝ) * c) ^ 2 :=
              mul_le_mul_of_nonneg_left hu2_gt.le (by positivity)
          _ = 3 * ((j : ℝ) * c) ^ 2 * c := by ring
      have hdiv : (3 * (2 * D * L ^ ((4 : ℝ) / 3)) * c) / (2 * D * L ^ 2) ≤
          ((((j + 1 : ℕ) : ℝ) * c) ^ 3 - ((j : ℝ) * c) ^ 3) / (2 * D * L ^ 2) := by
        rw [hcube]
        apply div_le_div_of_nonneg_right _ hDL2.le
        linarith
      have hval : (3 * (2 * D * L ^ ((4 : ℝ) / 3)) * c) / (2 * D * L ^ 2) = δ := by
        rw [hδdef]
        have hratio : L ^ ((4 : ℝ) / 3) / L ^ 2 = 1 / L ^ ((2 : ℝ) / 3) := by
          have hput : L ^ ((4 : ℝ) / 3) * L ^ ((2 : ℝ) / 3) = L ^ 2 := by
            rw [mul_comm]; exact hprod
          field_simp
          linarith [hput]
        calc (3 * (2 * D * L ^ ((4 : ℝ) / 3)) * c) / (2 * D * L ^ 2)
            = 3 * c * (L ^ ((4 : ℝ) / 3) / L ^ 2) := by field_simp; ring
          _ = 3 * c * (1 / L ^ ((2 : ℝ) / 3)) := by rw [hratio]
          _ = 3 * c / L ^ ((2 : ℝ) / 3) := by field_simp
      rw [hdiff_eq, ← hval]
      exact hdiv
    set J0 : ℕ := min r J with hJ0def
    have hterm_geom : ∀ i, i ≤ r - J0 →
        Real.exp (-g (((J0 + i : ℕ) : ℝ) * c)) ≤ ρ ^ i := by
      intro i
      induction i with
      | zero =>
        intro _
        simp only [pow_zero, Nat.add_zero]
        have hg0 : 0 ≤ g (((J0 : ℕ) : ℝ) * c) := by
          rw [hgdef]; positivity
        rw [← Real.exp_zero]
        apply Real.exp_le_exp.mpr
        linarith
      | succ i ih =>
        intro hi
        have hi' : i ≤ r - J0 := by omega
        have hlt : J0 + i < r := by omega
        have hJle : J ≤ J0 + i := by
          by_cases hrJ : r ≤ J
          · have hmin : J0 = r := by rw [hJ0def]; exact min_eq_left hrJ
            omega
          · have hmin : J0 = J := by rw [hJ0def]; exact min_eq_right (le_of_not_ge hrJ)
            omega
        have hdiff := hstep (J0 + i) hJle
        have htrans : -g (((J0 + (i+1) : ℕ) : ℝ) * c)
            ≤ -g (((J0 + i : ℕ) : ℝ) * c) + (-δ) := by
          have hadd : ((J0 + (i+1) : ℕ) : ℝ) = ((J0 + i + 1 : ℕ) : ℝ) := by
            push_cast; ring
          rw [hadd]
          have hstep' := hdiff
          have hcast : ((J0 + i + 1 : ℕ) : ℝ) = ((J0 + i : ℕ) : ℝ) + 1 := by push_cast; ring
          -- hdiff is g ((j+1:ℕ):ℝ * c) ... with j = J0+i; need match
          have : (((J0 + i + 1 : ℕ) : ℝ) * c) = ((((J0 + i) + 1 : ℕ) : ℝ) * c) := by
            congr 1
          rw [this]
          linarith
        calc Real.exp (-g (((J0 + (i+1) : ℕ) : ℝ) * c))
            ≤ Real.exp (-g (((J0 + i : ℕ) : ℝ) * c) + (-δ)) := Real.exp_le_exp.mpr htrans
          _ = Real.exp (-g (((J0 + i : ℕ) : ℝ) * c)) * Real.exp (-δ) := Real.exp_add _ _
          _ = Real.exp (-g (((J0 + i : ℕ) : ℝ) * c)) * ρ := by rw [hρdef]
          _ ≤ ρ ^ i * ρ := mul_le_mul_of_nonneg_right (ih hi') hρ0
          _ = ρ ^ (i + 1) := by rw [pow_succ]
    have hsum_geom : ∑ i ∈ Finset.range (r - J0),
          Real.exp (-g (((J0 + i : ℕ) : ℝ) * c))
        ≤ ∑ i ∈ Finset.range (r - J0), ρ ^ i := by
      apply Finset.sum_le_sum
      intro i hi
      exact hterm_geom i (Nat.le_of_lt (Finset.mem_range.mp hi))
    have hgeom_le : ∑ i ∈ Finset.range (r - J0), ρ ^ i ≤ 1 / (1 - ρ) := by
      have h1ρ : 0 < 1 - ρ := by linarith
      rw [le_div_iff₀ h1ρ]
      have hgm2 : (∑ i ∈ Finset.range (r - J0), ρ ^ i) * (1 - ρ) = 1 - ρ ^ (r - J0) := by
        have h := geom_sum_mul ρ (r - J0)
        calc (∑ i ∈ Finset.range (r - J0), ρ ^ i) * (1 - ρ)
            = - ((∑ i ∈ Finset.range (r - J0), ρ ^ i) * (ρ - 1)) := by ring
          _ = - (ρ ^ (r - J0) - 1) := by rw [h]
          _ = 1 - ρ ^ (r - J0) := by ring
      rw [hgm2]
      have hpow : 0 ≤ ρ ^ (r - J0) := pow_nonneg hρ0 _
      linarith
    have h1ρ_bound : 1 / (1 - ρ) ≤ 1 + 1 / δ := by
      have h1ρ : 0 < 1 - ρ := by linarith
      have hden : δ / (1 + δ) ≤ 1 - ρ := by
        have hpos1δ : 0 < 1 + δ := by linarith
        rw [div_le_iff₀ hpos1δ]
        rw [hρdef, Real.exp_neg]
        have he : 0 < Real.exp δ := Real.exp_pos δ
        have hle : 1 + δ ≤ Real.exp δ := by linarith [Real.add_one_le_exp δ]
        have h1 : (1 + δ) * (Real.exp δ)⁻¹ ≤ 1 := by
          rw [mul_inv_le_iff₀ he]
          simpa using hle
        have h2 : (1 - (Real.exp δ)⁻¹) * (1 + δ)
            = (1 + δ) - (1 + δ) * (Real.exp δ)⁻¹ := by ring
        rw [h2]
        linarith [h1]
      have hposden : 0 < δ / (1 + δ) := by positivity
      have h := one_div_le_one_div_of_le hposden hden
      have hsimp : 1 / (δ / (1 + δ)) = 1 + 1 / δ := by
        field_simp
        ring
      linarith [h, hsimp]
    have hcombine2 : 1 + 1 / δ ≤ (1 + 1 / (3 * c)) * L ^ ((2 : ℝ) / 3) := by
      have hδinv : 1 / δ = L ^ ((2 : ℝ) / 3) / (3 * c) := by
        rw [hδdef]; field_simp
      rw [hδinv]
      have h3cpos : 0 < 3 * c := by positivity
      calc 1 + L ^ ((2 : ℝ) / 3) / (3 * c)
          ≤ L ^ ((2 : ℝ) / 3) + L ^ ((2 : ℝ) / 3) / (3 * c) := by linarith [hLpow1]
        _ = (1 + 1 / (3 * c)) * L ^ ((2 : ℝ) / 3) := by ring
    calc ∑ j ∈ Finset.Ico (min r J) r,
          Real.exp (a * ((j : ℝ) * c) - ((j : ℝ) * c) ^ 3 / (D * L ^ 2))
        ≤ ∑ j ∈ Finset.Ico (min r J) r, Real.exp (-g ((j : ℝ) * c)) :=
            Finset.sum_le_sum hterm_tail
      _ = ∑ i ∈ Finset.range (r - J0),
            Real.exp (-g (((J0 + i : ℕ) : ℝ) * c)) := by
            rw [Finset.sum_Ico_eq_sum_range (fun j => Real.exp (-g ((j : ℝ) * c))) (min r J) r]
      _ ≤ ∑ i ∈ Finset.range (r - J0), ρ ^ i := hsum_geom
      _ ≤ 1 / (1 - ρ) := hgeom_le
      _ ≤ 1 + 1 / δ := h1ρ_bound
      _ ≤ (1 + 1 / (3 * c)) * L ^ ((2 : ℝ) / 3) := hcombine2
  -- combine
  have hcomb : ((Real.sqrt (2 * D) / c + 1) * Real.exp (Real.sqrt (2 * D)))
        * L ^ ((2 : ℝ) / 3) + (1 + 1 / (3 * c)) * L ^ ((2 : ℝ) / 3)
      = ((Real.sqrt (2 * D) / c + 1) * Real.exp (Real.sqrt (2 * D))
          + (1 + 1 / (3 * c))) * L ^ ((2 : ℝ) / 3) := by ring
  linarith [hpart1, htail, hcomb]


private lemma gamma_lower {D a L : ℝ} (hD : 0 < D) (hL : 1 ≤ L) (ha : 0 ≤ a)
    (h2 : 1 ≤ a * L ^ ((2 : ℝ) / 3)) :
    Real.sqrt (3 / D) / L ^ ((4 : ℝ) / 3) ≤ Real.sqrt (3 * a / D) / L := by
  have hL0 : 0 < L := by linarith
  have h1 : 0 ≤ Real.sqrt (3 / D) / L ^ ((4 : ℝ) / 3) := by positivity
  have h2' : 0 ≤ Real.sqrt (3 * a / D) / L := by positivity
  rw [← pow_le_pow_iff_left₀ h1 h2' (by norm_num : (2:ℕ) ≠ 0)]
  have hLs : Real.sqrt (3 * a / D) ^ 2 = 3 * a / D := Real.sq_sqrt (by positivity)
  have hLsD : Real.sqrt (3 / D) ^ 2 = 3 / D := Real.sq_sqrt (by positivity)
  rw [div_pow, div_pow, hLs, hLsD]
  have hLsq43 : (L ^ ((4 : ℝ) / 3)) ^ 2 = L ^ ((8 : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    norm_num
  rw [hLsq43]
  have hL8 : L ^ ((8 : ℝ) / 3) = L ^ 2 * L ^ ((2 : ℝ) / 3) := by
    rw [show ((8 : ℝ) / 3) = 2 + (2 : ℝ) / 3 by norm_num, Real.rpow_add hL0]
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hL8]
  have hL2pos : 0 < L ^ 2 := by positivity
  have hL2Ppos : 0 < L ^ 2 * L ^ ((2 : ℝ) / 3) := by positivity
  rw [div_le_div_iff₀ hL2Ppos hL2pos]
  have hmul := mul_le_mul_of_nonneg_right h2 (show 0 ≤ L ^ 2 by positivity)
  have hmul3 : 3 * L ^ 2 ≤ 3 * a * (L ^ 2 * L ^ ((2 : ℝ) / 3)) := by
    nlinarith [hmul]
  have hdiv := div_le_div_of_nonneg_right hmul3 hD.le
  calc (3 / D) * L ^ 2 = (3 * L ^ 2) / D := by field_simp
    _ ≤ (3 * a * (L ^ 2 * L ^ ((2 : ℝ) / 3))) / D := hdiv
    _ = (3 * a / D) * (L ^ 2 * L ^ ((2 : ℝ) / 3)) := by field_simp

private lemma cubic_case2 {D a L : ℝ} (hD : 0 < D) (hL : 1 ≤ L) (ha : 0 ≤ a)
    (h2 : 1 ≤ a * L ^ ((2 : ℝ) / 3)) (r : ℕ) :
    ∑ j ∈ Finset.range r,
        Real.exp (a * ((j : ℝ) * Real.log 2) -
          ((j : ℝ) * Real.log 2) ^ 3 / (D * L ^ 2))
      ≤ (2 + 6 * (Real.sqrt 2 / (Real.log 2 * (3 / D) ^ ((1 : ℝ) / 4))))
          * L ^ ((2 : ℝ) / 3)
          * Real.exp ((2 / 3) * Real.sqrt (D / 3) * a ^ ((3 : ℝ) / 2) * L) := by
  set c : ℝ := Real.log 2 with hcdef
  have hc : 0 < c := by rw [hcdef]; exact log_two_pos
  have hL0 : 0 < L := by linarith
  have hLpowpos : 0 < L ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hL0 _
  have hLpow1 : 1 ≤ L ^ ((2 : ℝ) / 3) := by
    have h := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1) hL (by norm_num : (0:ℝ) ≤ (2:ℝ)/3)
    simpa using h
  have hprod : L ^ ((2 : ℝ) / 3) * L ^ ((4 : ℝ) / 3) = L ^ 2 := by
    rw [← Real.rpow_add hL0]
    have h23 : ((2:ℝ)/3 + (4:ℝ)/3) = ((2:ℕ):ℝ) := by norm_num
    rw [h23, Real.rpow_natCast]
  have hLpow_sq : (L ^ ((2 : ℝ) / 3)) ^ 2 = L ^ ((4 : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    norm_num
  set x₀ : ℝ := L * Real.sqrt (a * D / 3) with hx0def
  set γ : ℝ := Real.sqrt (3 * a / D) / L with hγdef
  have hx0nn : 0 ≤ x₀ := by positivity
  have hγnn : 0 ≤ γ := by positivity
  have hγ_ge : Real.sqrt (3 / D) / L ^ ((4 : ℝ) / 3) ≤ γ := by
    rw [hγdef]
    exact gamma_lower hD hL ha h2
  have hgamma0pos : 0 < Real.sqrt (3 / D) / L ^ ((4 : ℝ) / 3) := by positivity
  have hγpos : 0 < γ := lt_of_lt_of_le hgamma0pos hγ_ge
  set lam : ℝ := c * Real.sqrt (γ / 2) with hlamdef
  set t : ℝ := Real.sqrt (γ / 2) * x₀ with htdef
  have hlampos : 0 < lam := by positivity
  have htnn : 0 ≤ t := by positivity
  have hBval : a * x₀ - x₀ ^ 3 / (D * L ^ 2)
      = (2 / 3) * Real.sqrt (D / 3) * a ^ ((3 : ℝ) / 2) * L := by
    rw [hx0def]
    exact cubic_at_max hD hL0 ha
  -- bound the inverse of lambda
  set C : ℝ := Real.sqrt 2 / (c * (3 / D) ^ ((1 : ℝ) / 4)) with hCdef
  have hCpos : 0 < C := by positivity
  have hlam_inv_le : 1 / lam ≤ C * L ^ ((2 : ℝ) / 3) := by
    have hlam_sq : lam ^ 2 = c ^ 2 * γ / 2 := by
      rw [hlamdef, mul_pow, Real.sq_sqrt (by positivity)]
      ring
    have h1 : 0 ≤ 1 / lam := by positivity
    have h2nn : 0 ≤ C * L ^ ((2 : ℝ) / 3) := by positivity
    rw [← pow_le_pow_iff_left₀ h1 h2nn (by norm_num : (2:ℕ) ≠ 0)]
    have hinv_sq : (1 / lam) ^ 2 = 1 / lam ^ 2 := by field_simp
    rw [hinv_sq, hlam_sq]
    have hγinv : 1 / γ ≤ L ^ ((4 : ℝ) / 3) / Real.sqrt (3 / D) := by
      have h := one_div_le_one_div_of_le hgamma0pos hγ_ge
      have hsimp : 1 / (Real.sqrt (3 / D) / L ^ ((4 : ℝ) / 3))
          = L ^ ((4 : ℝ) / 3) / Real.sqrt (3 / D) := by
        field_simp
        ring
      linarith [h, hsimp]
    have hstep : 1 / (c ^ 2 * γ / 2) ≤ 1 / (c ^ 2 * (Real.sqrt (3 / D) / L ^ ((4 : ℝ) / 3)) / 2) := by
      have hpos0 : 0 < c ^ 2 * (Real.sqrt (3 / D) / L ^ ((4 : ℝ) / 3)) / 2 := by positivity
      apply one_div_le_one_div_of_le hpos0
      have hcc : 0 < c ^ 2 / 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hγ_ge hcc.le
      have h1 : c ^ 2 * (Real.sqrt (3 / D) / L ^ ((4 : ℝ) / 3)) / 2
          = (c ^ 2 / 2) * (Real.sqrt (3 / D) / L ^ ((4 : ℝ) / 3)) := by ring
      have h2 : c ^ 2 * γ / 2 = (c ^ 2 / 2) * γ := by ring
      linarith [hmul, h1, h2]
    have hC2 : (C * L ^ ((2 : ℝ) / 3)) ^ 2
        = 1 / (c ^ 2 * (Real.sqrt (3 / D) / L ^ ((4 : ℝ) / 3)) / 2) := by
      have hq2 : ((3 / D) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt (3 / D) := by
        rw [Real.sqrt_eq_rpow]
        have h1 : ((3 / D) ^ ((1 : ℝ) / 4)) ^ 2 = (3 / D) ^ (((1 : ℝ) / 4) * 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0:ℝ) ≤ 3 / D)]
          norm_num
        rw [h1]
        congr 1
        norm_num
      rw [hCdef]
      rw [mul_pow, hLpow_sq]
      rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      rw [mul_pow, hq2]
      field_simp
      ring
    linarith [hstep, hC2]
  -- main term bound
  have hterm : ∀ j ∈ Finset.range r,
      Real.exp (a * ((j : ℝ) * c) - ((j : ℝ) * c) ^ 3 / (D * L ^ 2))
        ≤ Real.exp ((2 / 3) * Real.sqrt (D / 3) * a ^ ((3 : ℝ) / 2) * L)
            * Real.exp (-(lam * (j : ℝ) - t) ^ 2) := by
    intro j hj
    have hxnonneg : 0 ≤ (j : ℝ) * c := by positivity
    have hdiff := cubic_diff_le hD hL ha (x := (j : ℝ) * c) hxnonneg
    -- hdiff : f(u) - f(x₀) ≤ -(γ/2) * (u - x₀)^2
    have hf0 : a * x₀ - x₀ ^ 3 / (D * L ^ 2)
        = (2 / 3) * Real.sqrt (D / 3) * a ^ ((3 : ℝ) / 2) * L := hBval
    have hexp_split : Real.exp (a * ((j : ℝ) * c) - ((j : ℝ) * c) ^ 3 / (D * L ^ 2))
        = Real.exp (a * x₀ - x₀ ^ 3 / (D * L ^ 2))
            * Real.exp ((a * ((j : ℝ) * c) - ((j : ℝ) * c) ^ 3 / (D * L ^ 2))
                - (a * x₀ - x₀ ^ 3 / (D * L ^ 2))) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hsq : (γ / 2) * (((j : ℝ) * c) - x₀) ^ 2 = (lam * (j : ℝ) - t) ^ 2 := by
      have hlin : lam * (j : ℝ) - t = Real.sqrt (γ / 2) * (((j : ℝ) * c) - x₀) := by
        rw [hlamdef, htdef]; ring
      rw [hlin, mul_pow]
      have hs : Real.sqrt (γ / 2) ^ 2 = γ / 2 := Real.sq_sqrt (by positivity)
      rw [hs]
    have hexp_le : Real.exp ((a * ((j : ℝ) * c) - ((j : ℝ) * c) ^ 3 / (D * L ^ 2))
          - (a * x₀ - x₀ ^ 3 / (D * L ^ 2)))
        ≤ Real.exp (-(lam * (j : ℝ) - t) ^ 2) := by
      apply Real.exp_le_exp.mpr
      rw [← hsq]
      have hL : a * ((j : ℝ) * c) - ((j : ℝ) * c) ^ 3 / (D * L ^ 2)
            - (a * x₀ - x₀ ^ 3 / (D * L ^ 2))
          = a * ((j : ℝ) * c) - ((j : ℝ) * c) ^ 3 / (D * L ^ 2)
            - (a * (L * Real.sqrt (a * D / 3)) - (L * Real.sqrt (a * D / 3)) ^ 3 / (D * L ^ 2)) := by
        rw [hx0def]
      have hR : - (γ / 2 * (((j : ℝ) * c) - x₀) ^ 2)
          = - (Real.sqrt (3 * a / D) / L) / 2
            * (((j : ℝ) * c) - L * Real.sqrt (a * D / 3)) ^ 2 := by
        rw [hγdef, hx0def]
        ring
      rw [hL, hR]
      exact hdiff
    have hexp_le' : Real.exp ((a * ((j : ℝ) * c) - ((j : ℝ) * c) ^ 3 / (D * L ^ 2))
          - ((2 / 3) * Real.sqrt (D / 3) * a ^ ((3 : ℝ) / 2) * L))
        ≤ Real.exp (-(lam * (j : ℝ) - t) ^ 2) := by
      rw [← hf0]
      exact hexp_le
    rw [hexp_split, hf0]
    exact mul_le_mul_of_nonneg_left hexp_le' (Real.exp_pos _).le
  -- sum
  have hsum1 : ∑ j ∈ Finset.range r,
        Real.exp (a * ((j : ℝ) * c) - ((j : ℝ) * c) ^ 3 / (D * L ^ 2))
      ≤ Real.exp ((2 / 3) * Real.sqrt (D / 3) * a ^ ((3 : ℝ) / 2) * L)
          * (2 + 6 / lam) := by
    calc ∑ j ∈ Finset.range r,
          Real.exp (a * ((j : ℝ) * c) - ((j : ℝ) * c) ^ 3 / (D * L ^ 2))
        ≤ ∑ j ∈ Finset.range r,
            Real.exp ((2 / 3) * Real.sqrt (D / 3) * a ^ ((3 : ℝ) / 2) * L)
              * Real.exp (-(lam * (j : ℝ) - t) ^ 2) := Finset.sum_le_sum hterm
      _ = Real.exp ((2 / 3) * Real.sqrt (D / 3) * a ^ ((3 : ℝ) / 2) * L)
            * ∑ j ∈ Finset.range r, Real.exp (-(lam * (j : ℝ) - t) ^ 2) := by
            rw [Finset.mul_sum]
      _ ≤ Real.exp ((2 / 3) * Real.sqrt (D / 3) * a ^ ((3 : ℝ) / 2) * L)
            * (2 + 6 / lam) := by
            apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
            exact gaussian_lattice_sum hlampos htnn r
  have hcombine : 2 + 6 / lam ≤ (2 + 6 * C) * L ^ ((2 : ℝ) / 3) := by
    have h6 : 6 / lam ≤ 6 * (C * L ^ ((2 : ℝ) / 3)) := by
      have : 6 / lam = 6 * (1 / lam) := by field_simp
      rw [this]
      exact mul_le_mul_of_nonneg_left hlam_inv_le (by norm_num)
    have h2' : 2 ≤ 2 * L ^ ((2 : ℝ) / 3) := by linarith [hLpow1]
    have hring : 2 * L ^ ((2 : ℝ) / 3) + 6 * (C * L ^ ((2 : ℝ) / 3))
        = (2 + 6 * C) * L ^ ((2 : ℝ) / 3) := by ring
    linarith [h6, h2', hring]
  have hfinal : Real.exp ((2 / 3) * Real.sqrt (D / 3) * a ^ ((3 : ℝ) / 2) * L)
        * (2 + 6 / lam)
      ≤ (2 + 6 * C) * L ^ ((2 : ℝ) / 3)
          * Real.exp ((2 / 3) * Real.sqrt (D / 3) * a ^ ((3 : ℝ) / 2) * L) := by
    have hstep := mul_le_mul_of_nonneg_left hcombine
      (Real.exp_pos ((2 / 3) * Real.sqrt (D / 3) * a ^ ((3 : ℝ) / 2) * L)).le
    have hring : Real.exp ((2 / 3) * Real.sqrt (D / 3) * a ^ ((3 : ℝ) / 2) * L)
          * ((2 + 6 * C) * L ^ ((2 : ℝ) / 3))
        = (2 + 6 * C) * L ^ ((2 : ℝ) / 3)
          * Real.exp ((2 / 3) * Real.sqrt (D / 3) * a ^ ((3 : ℝ) / 2) * L) := by ring
    linarith [hstep, hring]
  have hconvert : (2 + 6 * C) * L ^ ((2 : ℝ) / 3)
        * Real.exp ((2 / 3) * Real.sqrt (D / 3) * a ^ ((3 : ℝ) / 2) * L)
      = (2 + 6 * (Real.sqrt 2 / (Real.log 2 * (3 / D) ^ ((1 : ℝ) / 4))))
          * L ^ ((2 : ℝ) / 3)
          * Real.exp ((2 / 3) * Real.sqrt (D / 3) * a ^ ((3 : ℝ) / 2) * L) := by
    rw [hCdef, hcdef]
  linarith [hsum1, hfinal, hconvert]


def CubicExpSumStatement : Prop :=
  ∀ D : ℝ, 0 < D → ∃ K : ℝ, 0 < K ∧
    ∀ a L : ℝ, 1 ≤ L → 0 ≤ a → ∀ r : ℕ,
      (∑ j ∈ Finset.range r,
          Real.exp (a * ((j : ℝ) * Real.log 2) -
            ((j : ℝ) * Real.log 2) ^ 3 / (D * L ^ 2)))
        ≤ K * L ^ ((2 : ℝ) / 3) *
            Real.exp ((2 / 3) * Real.sqrt (D / 3) * a ^ ((3 : ℝ) / 2) * L)

theorem cubic_exp_sum : CubicExpSumStatement := by
  intro D hD
  have hc : 0 < Real.log 2 := log_two_pos
  set K1 : ℝ := (Real.sqrt (2 * D) / Real.log 2 + 1) * Real.exp (Real.sqrt (2 * D))
      + (1 + 1 / (3 * Real.log 2)) with hK1def
  set K2 : ℝ := 2 + 6 * (Real.sqrt 2 / (Real.log 2 * (3 / D) ^ ((1 : ℝ) / 4))) with hK2def
  have hK1pos : 0 < K1 := by rw [hK1def]; positivity
  have hK2pos : 0 < K2 := by rw [hK2def]; positivity
  have hKmaxpos : 0 < max K1 K2 := lt_of_lt_of_le hK1pos (le_max_left _ _)
  refine ⟨max K1 K2, hKmaxpos, ?_⟩
  intro a L hL ha r
  have hL0 : 0 < L := by linarith
  have hLpowpos : 0 < L ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hL0 _
  have hLpow1 : 1 ≤ L ^ ((2 : ℝ) / 3) := by
    have h := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1) hL (by norm_num : (0:ℝ) ≤ (2:ℝ)/3)
    simpa using h
  have hBnn : 0 ≤ (2 / 3) * Real.sqrt (D / 3) * a ^ ((3 : ℝ) / 2) * L := by
    positivity
  have hexpB1 : 1 ≤ Real.exp ((2 / 3) * Real.sqrt (D / 3) * a ^ ((3 : ℝ) / 2) * L) := by
    have := Real.exp_le_exp.mpr hBnn
    simpa using this
  have hmaxLp_nonneg : 0 ≤ max K1 K2 * L ^ ((2 : ℝ) / 3) :=
    mul_nonneg hKmaxpos.le hLpowpos.le
  rcases le_total (a * L ^ ((2 : ℝ) / 3)) 1 with hcase1 | hcase2
  · have hsum := cubic_case1 hD hL ha hcase1 r
    have hleK : K1 * L ^ ((2 : ℝ) / 3) ≤ max K1 K2 * L ^ ((2 : ℝ) / 3) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hLpowpos.le
    have hleexp : max K1 K2 * L ^ ((2 : ℝ) / 3)
        ≤ max K1 K2 * L ^ ((2 : ℝ) / 3)
          * Real.exp ((2 / 3) * Real.sqrt (D / 3) * a ^ ((3 : ℝ) / 2) * L) := by
      calc max K1 K2 * L ^ ((2 : ℝ) / 3)
          = max K1 K2 * L ^ ((2 : ℝ) / 3) * 1 := by ring
        _ ≤ max K1 K2 * L ^ ((2 : ℝ) / 3)
              * Real.exp ((2 / 3) * Real.sqrt (D / 3) * a ^ ((3 : ℝ) / 2) * L) :=
            mul_le_mul_of_nonneg_left hexpB1 hmaxLp_nonneg
    exact le_trans hsum (le_trans hleK hleexp)
  · have hsum := cubic_case2 hD hL ha hcase2 r
    have hleK : K2 * L ^ ((2 : ℝ) / 3) * Real.exp ((2 / 3) * Real.sqrt (D / 3) * a ^ ((3 : ℝ) / 2) * L)
        ≤ max K1 K2 * L ^ ((2 : ℝ) / 3) * Real.exp ((2 / 3) * Real.sqrt (D / 3) * a ^ ((3 : ℝ) / 2) * L) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hLpowpos.le
    exact le_trans hsum hleK

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
