import Mathlib
import SelbergSieve.Impl.GreenTao.ChenCount.SiftedLower.SieveDensity.MertensFirst
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.Defs

noncomputable section

open scoped BigOperators Classical
open Real

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-! ## Pinned statement for Ford Lemma 2.3 (`VKSmoothCardUpperStatement`) -/

/-- Ford Lemma 2.3 (p. 11): upper bound on the number of smooth integers `|C(R^u, R)|`
for `0 < u`, `(2u)^3 ≤ R`, and `90000 ≤ (2u)^3`. -/
def VKSmoothCardUpperStatement : Prop :=
  ∀ (R u : ℝ), (2 * u) ^ 3 ≤ R → 90000 ≤ (2 * u) ^ 3 → 0 < u →
    ((VKSmoothSet (R ^ u) R).card : ℝ) ≤ R ^ u * (2 / u) ^ u

/-! ## Chebyshev `θ` and Abel summation helpers -/

private abbrev vkTheta (N : ℕ) : ℝ := Selberg.SieveDensity.chebyshevTheta N

private lemma vkTheta_le (N : ℕ) : vkTheta N ≤ (N : ℝ) * Real.log 4 :=
  Selberg.SieveDensity.chebyshevTheta_le N

private lemma vkTheta_nonneg (N : ℕ) : 0 ≤ vkTheta N := by
  unfold vkTheta Selberg.SieveDensity.chebyshevTheta
  refine Finset.sum_nonneg fun p hp => ?_
  have hp1 : 1 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
  exact Real.log_nonneg (by exact_mod_cast hp1)

private lemma vkTheta_natCast (n : ℕ) :
    vkTheta (n + 1) - vkTheta n = if Nat.Prime (n + 1) then Real.log ((n + 1 : ℕ) : ℝ) else 0 := by
  unfold vkTheta Selberg.SieveDensity.chebyshevTheta
  by_cases hpr : Nat.Prime (n + 1)
  · have hset : (Finset.Icc 1 (n + 1)).filter Nat.Prime =
        insert (n + 1) ((Finset.Icc 1 n).filter Nat.Prime) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
      constructor
      · rintro ⟨⟨hp1, hp2⟩, hpp⟩
        by_cases hpe : p = n + 1
        · exact Or.inl hpe
        · exact Or.inr ⟨⟨hp1, by omega⟩, hpp⟩
      · rintro (rfl | ⟨⟨hp1, hp2⟩, hpp⟩)
        · exact ⟨⟨by omega, le_refl _⟩, hpr⟩
        · exact ⟨⟨hp1, by omega⟩, hpp⟩
    rw [if_pos hpr, hset, Finset.sum_insert]
    · ring_nf
    · simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
  · have hset : (Finset.Icc 1 (n + 1)).filter Nat.Prime =
        (Finset.Icc 1 n).filter Nat.Prime := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hp1, hp2⟩, hpp⟩
        refine ⟨⟨hp1, ?_⟩, hpp⟩
        by_contra hgt
        have hpe : p = n + 1 := by omega
        exact hpr (hpe ▸ hpp)
      · rintro ⟨⟨hp1, hp2⟩, hpp⟩
        exact ⟨⟨hp1, by omega⟩, hpp⟩
    rw [if_neg hpr, hset]
    simp

private lemma vkTheta_diff (n : ℕ) (hn : 2 ≤ n) :
    vkTheta n - vkTheta (n - 1) = if Nat.Prime n then Real.log (n : ℝ) else 0 := by
  have h := vkTheta_natCast (n - 1)
  have hn' : n - 1 + 1 = n := by omega
  simpa [hn'] using h

private lemma telescope_Ioc (a b : ℕ) (hab : a ≤ b) (F g : ℕ → ℝ) :
    ∑ n ∈ Finset.Ioc a b, (F n - F (n - 1)) * g n
      = F b * g b - F a * g a + ∑ n ∈ Finset.Ico a b, F n * (g n - g (n + 1)) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
      have h1 : Finset.Ioc a (b + 1) = insert (b + 1) (Finset.Ioc a b) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have h2 : Finset.Ico a (b + 1) = insert b (Finset.Ico a b) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hmem : b ∉ Finset.Ico a b := by simp only [Finset.mem_Ico]; omega
      rw [h1, Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega), h2,
        Finset.sum_insert hmem, ih]
      have hb1 : b + 1 - 1 = b := by omega
      rw [hb1]
      ring

private lemma abel_theta (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (g : ℕ → ℝ) :
    ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, Real.log (p : ℝ) * g p
      = vkTheta b * g b - vkTheta a * g a
        + ∑ n ∈ Finset.Ico a b, vkTheta n * (g n - g (n + 1)) := by
  have htel := telescope_Ioc a b hab vkTheta g
  have hleft : ∑ n ∈ Finset.Ioc a b, (vkTheta n - vkTheta (n - 1)) * g n
      = ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, Real.log (p : ℝ) * g p := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn2 : 2 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
    rw [vkTheta_diff n hn2]
    by_cases hp : Nat.Prime n
    · simp [hp]
    · simp [hp]
  rw [← hleft, htel]

/-! ## Rankin's trick weight `gfun` and MVT bounds -/

private noncomputable def gfun (β : ℝ) (x : ℝ) : ℝ := x ^ (-β) / Real.log x

private lemma gfun_nonneg {β x : ℝ} (hx : 2 ≤ x) : 0 ≤ gfun β x := by
  unfold gfun
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  exact div_nonneg (Real.rpow_nonneg (by linarith) _) hlog.le

private lemma gfun_hasDerivAt {β x : ℝ} (hx : 2 ≤ x) :
    HasDerivAt (gfun β)
      (-(x ^ (-β - 1) * (β / Real.log x + 1 / (Real.log x) ^ 2))) x := by
  have hx0 : x ≠ 0 := by linarith
  have hlog : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
  have h1 : HasDerivAt (fun y : ℝ => y ^ (-β)) ((-β) * x ^ (-β - 1)) x := by
    simpa using Real.hasDerivAt_rpow_const (x := x) (p := -β) (Or.inl hx0)
  have h2 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0
  have hdiv := h1.div h2 hlog
  have hr : x ^ (-β) * x⁻¹ = x ^ (-β - 1) := by
    rw [show -β - 1 = -β + (-1) by ring, Real.rpow_add (by linarith : 0 < x)]
    rw [Real.rpow_neg_one]
  have hr2 : x ^ (-β) = x ^ (-β - 1) * x := by
    rw [← hr]
    field_simp [hx0]
  unfold gfun
  convert hdiv using 1
  field_simp [hx0, hlog]
  rw [hr2]
  ring

private lemma gfun_diff_nonneg {β : ℝ} (hβ : 0 < β) {n : ℕ} (hn : 2 ≤ n) :
    0 ≤ gfun β (n : ℝ) - gfun β ((n + 1 : ℕ) : ℝ) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hdiff : DifferentiableOn ℝ (gfun β) (Set.Icc (n : ℝ) ((n : ℝ) + 1)) := fun x hx =>
    (gfun_hasDerivAt (β := β) (by linarith [hx.1] : 2 ≤ x)).differentiableAt.differentiableWithinAt
  have hder : ∀ x ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1),
      HasDerivAt (gfun β)
        (-(x ^ (-β - 1) * (β / Real.log x + 1 / (Real.log x) ^ 2))) x :=
    fun x hx => gfun_hasDerivAt (by linarith [hx.1])
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (gfun β)
    (fun x => -(x ^ (-β - 1) * (β / Real.log x + 1 / (Real.log x) ^ 2)))
    (a := (n : ℝ)) (b := (n : ℝ) + 1) (by linarith) hdiff.continuousOn hder
  have hsub : ((n : ℝ) + 1) - (n : ℝ) = 1 := by ring
  rw [hsub, div_one] at hslope
  have hcast : gfun β ((n + 1 : ℕ) : ℝ) = gfun β ((n : ℝ) + 1) := by push_cast; ring_nf
  have hdiff_eq : gfun β (n : ℝ) - gfun β ((n + 1 : ℕ) : ℝ)
      = c ^ (-β - 1) * (β / Real.log c + 1 / (Real.log c) ^ 2) := by
    rw [hcast, ← neg_sub (gfun β ((n : ℝ) + 1)) (gfun β (n : ℝ)), ← hslope]
    ring
  rw [hdiff_eq]
  have hc_pos : 0 < c := by linarith [hc.1]
  have hlogc_pos : 0 < Real.log c := Real.log_pos (by linarith [hc.1])
  positivity

private lemma gfun_diff_le {β : ℝ} (hβ : 0 < β) {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) * (gfun β (n : ℝ) - gfun β ((n + 1 : ℕ) : ℝ))
      ≤ (n : ℝ) ^ (-β) * (β / Real.log (n : ℝ) + 1 / (Real.log (n : ℝ)) ^ 2) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hdiff : DifferentiableOn ℝ (gfun β) (Set.Icc (n : ℝ) ((n : ℝ) + 1)) := by
    intro x hx
    exact (gfun_hasDerivAt (β := β) (by linarith [hx.1] : 2 ≤ x)).differentiableAt.differentiableWithinAt
  have hcont : ContinuousOn (gfun β) (Set.Icc (n : ℝ) ((n : ℝ) + 1)) := hdiff.continuousOn
  have hder : ∀ x ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1),
      HasDerivAt (gfun β)
        (-(x ^ (-β - 1) * (β / Real.log x + 1 / (Real.log x) ^ 2))) x := by
    intro x hx
    exact gfun_hasDerivAt (by linarith [hx.1])
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (gfun β)
    (fun x => -(x ^ (-β - 1) * (β / Real.log x + 1 / (Real.log x) ^ 2)))
    (a := (n : ℝ)) (b := (n : ℝ) + 1) (by linarith) hcont hder
  have hsub : ((n : ℝ) + 1) - (n : ℝ) = 1 := by ring
  rw [hsub, div_one] at hslope
  have hcast : gfun β ((n + 1 : ℕ) : ℝ) = gfun β ((n : ℝ) + 1) := by
    push_cast; ring_nf
  have hslope' : -(c ^ (-β - 1) * (β / Real.log c + 1 / (Real.log c) ^ 2))
      = gfun β ((n : ℝ) + 1) - gfun β (n : ℝ) := hslope
  have hdiff : gfun β (n : ℝ) - gfun β ((n + 1 : ℕ) : ℝ)
      = c ^ (-β - 1) * (β / Real.log c + 1 / (Real.log c) ^ 2) := by
    rw [hcast, ← neg_sub (gfun β ((n : ℝ) + 1)) (gfun β (n : ℝ)), ← hslope']
    ring
  rw [hdiff]
  have hc_le : (n : ℝ) ≤ c := le_of_lt hc.1
  have hc_pos : 0 < c := by linarith
  have hlogc : Real.log (n : ℝ) ≤ Real.log c := Real.log_le_log hn_pos hc_le
  have hlogc_pos : 0 < Real.log c := Real.log_pos (by linarith)
  have hlog_eq : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hA : (n : ℝ) * c ^ (-β - 1) ≤ c ^ (-β) := by
    calc (n : ℝ) * c ^ (-β - 1) = (c ^ (-β)) * ((n : ℝ) / c) := by
          rw [show -β - 1 = -β + (-1) by ring, Real.rpow_add hc_pos]
          rw [show c ^ (-1 : ℝ) = c⁻¹ by rw [Real.rpow_neg_one]]
          field_simp [hc_pos.ne']
          ring
    _ ≤ c ^ (-β) := by
          rw [mul_le_iff_le_one_right (Real.rpow_pos_of_pos hc_pos _)]
          exact (div_le_one hc_pos).mpr hc_le
  have hB : β / Real.log c + 1 / (Real.log c) ^ 2
      ≤ β / Real.log (n : ℝ) + 1 / (Real.log (n : ℝ)) ^ 2 := by
    have h1 : β / Real.log c ≤ β / Real.log (n : ℝ) :=
      div_le_div_of_nonneg_left hβ.le hlog_eq hlogc
    have h2 : 1 / (Real.log c) ^ 2 ≤ 1 / (Real.log (n : ℝ)) ^ 2 := by
      apply one_div_le_one_div_of_le (pow_pos hlog_eq 2)
      exact pow_le_pow_left₀ hlog_eq.le hlogc 2
    linarith
  have hC : 0 ≤ β / Real.log c + 1 / (Real.log c) ^ 2 := by positivity
  have hD : c ^ (-β) ≤ (n : ℝ) ^ (-β) :=
    Real.rpow_le_rpow_of_nonpos hn_pos hc_le (show -β ≤ 0 by linarith)
  calc (n : ℝ) * (c ^ (-β - 1) * (β / Real.log c + 1 / (Real.log c) ^ 2))
      = ((n : ℝ) * c ^ (-β - 1)) * (β / Real.log c + 1 / (Real.log c) ^ 2) := by ring
    _ ≤ c ^ (-β) * (β / Real.log c + 1 / (Real.log c) ^ 2) :=
        mul_le_mul_of_nonneg_right hA hC
    _ ≤ c ^ (-β) * (β / Real.log (n : ℝ) + 1 / (Real.log (n : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left hB (Real.rpow_nonneg hc_pos.le _)
    _ ≤ (n : ℝ) ^ (-β) * (β / Real.log (n : ℝ) + 1 / (Real.log (n : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_right hD (by positivity)

/-! ## Elementary MVT sum-to-power comparison -/

private lemma rpow_le_antideriv_diff {α : ℝ} (hα : α ≤ 0) (hα1 : α + 1 ≠ 0)
    {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ α ≤ ((n : ℝ) ^ (α + 1) - ((n - 1 : ℕ) : ℝ) ^ (α + 1)) / (α + 1) := by
  let f : ℝ → ℝ := fun x => x ^ (α + 1) / (α + 1)
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
    have : 1 ≤ n - 1 := by omega
    exact_mod_cast (by omega : 0 < n - 1)
  have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
    have : n - 1 + 1 = n := by omega
    exact_mod_cast this
  have hder : ∀ x ∈ Set.Ioo ((n - 1 : ℕ) : ℝ) (n : ℝ), HasDerivAt f (x ^ α) x := by
    intro x hx
    have hx0 : x ≠ 0 := (lt_trans hn1_pos hx.1).ne'
    have h1 := Real.hasDerivAt_rpow_const (x := x) (p := α + 1) (Or.inl hx0)
    have h2 := h1.div_const (α + 1)
    convert h2 using 1
    have hsub : α + 1 - 1 = α := by ring
    rw [hsub]
    field_simp [hα1]
  have hcont : ContinuousOn f (Set.Icc ((n - 1 : ℕ) : ℝ) (n : ℝ)) := by
    intro x hx
    have hx0 : x ≠ 0 := (lt_of_lt_of_le hn1_pos hx.1).ne'
    exact ((Real.hasDerivAt_rpow_const (x := x) (p := α + 1) (Or.inl hx0)).div_const
      (α + 1)).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (fun x => x ^ α)
    (a := ((n - 1 : ℕ) : ℝ)) (b := (n : ℝ)) (by linarith) hcont hder
  have hsub1 : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by linarith
  rw [hsub1, div_one] at hslope
  have hc_pos : 0 < c := lt_trans hn1_pos hc.1
  have hle : (n : ℝ) ^ α ≤ c ^ α := Real.rpow_le_rpow_of_nonpos hc_pos hc.2.le hα
  calc (n : ℝ) ^ α ≤ c ^ α := hle
    _ = f (n : ℝ) - f ((n - 1 : ℕ) : ℝ) := hslope
    _ = ((n : ℝ) ^ (α + 1) - ((n - 1 : ℕ) : ℝ) ^ (α + 1)) / (α + 1) := by
        simp only [f]; ring

private lemma sum_Ioc_rpow_le {α : ℝ} (hα : α ≤ 0) (hα1 : α + 1 ≠ 0)
    {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ n ∈ Finset.Ioc a b, (n : ℝ) ^ α
      ≤ ((b : ℝ) ^ (α + 1) - (a : ℝ) ^ (α + 1)) / (α + 1) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
      have h1 : Finset.Ioc a (b + 1) = insert (b + 1) (Finset.Ioc a b) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [h1, Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega)]
      have hstep := rpow_le_antideriv_diff hα hα1 (n := b + 1) (by omega)
      have hb1 : b + 1 - 1 = b := by omega
      rw [hb1] at hstep
      calc ((b + 1 : ℕ) : ℝ) ^ α + ∑ n ∈ Finset.Ioc a b, (n : ℝ) ^ α
          ≤ (((b + 1 : ℕ) : ℝ) ^ (α + 1) - (b : ℝ) ^ (α + 1)) / (α + 1)
            + ((b : ℝ) ^ (α + 1) - (a : ℝ) ^ (α + 1)) / (α + 1) := add_le_add hstep ih
        _ = (((b + 1 : ℕ) : ℝ) ^ (α + 1) - (a : ℝ) ^ (α + 1)) / (α + 1) := by ring

/-! ## Finite Euler product bound for `VKSmoothSet` -/

private lemma sum_smooth_rpow_le_euler {P R β : ℝ} (hβ : 0 < β) :
    let S := (Finset.Ioc ⌊Real.sqrt R⌋₊ ⌊R⌋₊).filter Nat.Prime
    ∑ n ∈ VKSmoothSet P R, (n : ℝ) ^ (-β)
      ≤ ∏ p ∈ S, (1 - (p : ℝ) ^ (-β))⁻¹ := by
  intro S
  set B : ℕ := ⌊P⌋₊
  have hS_pos : ∀ p ∈ S, 0 < (p : ℝ) := by
    intro p hp
    have hpr : p.Prime := (Finset.mem_filter.mp hp).2
    exact_mod_cast hpr.pos
  have hS_lt_one : ∀ p ∈ S, (p : ℝ) ^ (-β) < 1 := by
    intro p hp
    have hpr : p.Prime := (Finset.mem_filter.mp hp).2
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hpr.one_lt
    exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
  -- Step 1: Finite box product bound via `Fintype.prod_sum`
  let φ : (S → Fin (B + 1)) → ℕ := fun e => ∏ p : S, (p.1 : ℕ) ^ (e p : ℕ)
  have hprod_eq :
      ∏ p : S, ∑ a : Fin (B + 1), ((p.1 : ℝ) ^ (-β)) ^ (a : ℕ)
        = ∑ e : (S → Fin (B + 1)), (φ e : ℝ) ^ (-β) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hfac : ∀ p : S, ((p.1 : ℝ) ^ (-β)) ^ (e p : ℕ) = (((p.1 : ℕ) ^ (e p : ℕ) : ℕ) : ℝ) ^ (-β) := by
      intro p
      have hp_pos : (0 : ℝ) < p.1 := hS_pos p.1 p.2
      rw [Nat.cast_pow, ← Real.rpow_natCast ((p.1 : ℝ) ^ (-β)),
        ← Real.rpow_natCast (p.1 : ℝ), ← Real.rpow_mul hp_pos.le, ← Real.rpow_mul hp_pos.le, mul_comm]
    calc ∏ p : S, ((p.1 : ℝ) ^ (-β)) ^ (e p : ℕ)
        = ∏ p : S, (((p.1 : ℕ) ^ (e p : ℕ) : ℕ) : ℝ) ^ (-β) :=
            Finset.prod_congr rfl fun p _ => hfac p
      _ = (∏ p : S, (((p.1 : ℕ) ^ (e p : ℕ) : ℕ) : ℝ)) ^ (-β) := by
            rw [Real.finset_prod_rpow _ _ (fun p _ => by positivity)]
      _ = (φ e : ℝ) ^ (-β) := by
            simp only [φ, Nat.cast_prod]
  -- Step 2: Embed `VKSmoothSet P R` into `S → Fin (B + 1)` via `Nat.factorization`
  have hexp_lt : ∀ n ∈ VKSmoothSet P R, ∀ p : S, n.factorization p.1 < B + 1 := by
    intro n hn p
    obtain ⟨hn1, hnB, _⟩ := (mem_VKSmoothSet P R n).mp hn
    have hpr : p.1.Prime := (Finset.mem_filter.mp p.2).2
    have hpow_dvd : p.1 ^ (n.factorization p.1) ∣ n := Nat.ordProj_dvd n p.1
    have hpow_le : p.1 ^ (n.factorization p.1) ≤ n := Nat.le_of_dvd (by omega) hpow_dvd
    have hlt_pow : n.factorization p.1 < 2 ^ (n.factorization p.1) := Nat.lt_two_pow_self
    have h2_le : 2 ^ (n.factorization p.1) ≤ p.1 ^ (n.factorization p.1) :=
      Nat.pow_le_pow_left hpr.two_le _
    omega
  let ψ : ℕ → (S → Fin (B + 1)) := fun n p =>
    if h : n.factorization p.1 < B + 1 then ⟨n.factorization p.1, h⟩ else ⟨0, Nat.succ_pos B⟩
  have hφψ : ∀ n ∈ VKSmoothSet P R, φ (ψ n) = n := by
    intro n hn
    obtain ⟨hn1, _, hprimes⟩ := (mem_VKSmoothSet P R n).mp hn
    have hn0 : n ≠ 0 := by omega
    have hsub : n.factorization.support ⊆ S := by
      intro p hp
      have hpf : p ∈ n.primeFactors := by rwa [← Nat.support_factorization]
      have hpr : p.Prime := Nat.prime_of_mem_primeFactors hpf
      have hdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hpf
      obtain ⟨hlt, hle⟩ := hprimes p hpr hdvd
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hpr⟩
      · have hfl : (⌊Real.sqrt R⌋₊ : ℝ) ≤ Real.sqrt R := Nat.floor_le (Real.sqrt_nonneg R)
        exact_mod_cast (lt_of_le_of_lt hfl hlt)
      · exact Nat.le_floor hle
    have h1 : φ (ψ n) = ∏ p ∈ S, p ^ (n.factorization p) := by
      simp only [φ, ψ]
      rw [← Finset.prod_coe_sort S (fun p => p ^ (n.factorization p))]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [dif_pos (hexp_lt n hn p)]
    rw [h1]
    have h2 : ∏ p ∈ S, p ^ (n.factorization p) = ∏ p ∈ n.factorization.support, p ^ (n.factorization p) := by
      symm
      refine Finset.prod_subset hsub fun p _ hpnot => ?_
      have hzero : n.factorization p = 0 := Finsupp.not_mem_support_iff.mp hpnot
      simp [hzero]
    rw [h2]
    exact Nat.factorization_prod_pow_eq_self hn0
  have hinj : Set.InjOn ψ (VKSmoothSet P R : Set ℕ) := by
    intro n1 hn1 n2 hn2 heq
    have h1 := hφψ n1 hn1
    have h2 := hφψ n2 hn2
    rw [heq] at h1
    omega
  have hsum_le_box :
      ∑ n ∈ VKSmoothSet P R, (n : ℝ) ^ (-β)
        ≤ ∑ e : (S → Fin (B + 1)), (φ e : ℝ) ^ (-β) := by
    calc ∑ n ∈ VKSmoothSet P R, (n : ℝ) ^ (-β)
        = ∑ n ∈ VKSmoothSet P R, (φ (ψ n) : ℝ) ^ (-β) := by
            refine Finset.sum_congr rfl fun n hn => by rw [hφψ n hn]
      _ = ∑ e ∈ (VKSmoothSet P R).image ψ, (φ e : ℝ) ^ (-β) := by
            rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
      _ ≤ ∑ e : (S → Fin (B + 1)), (φ e : ℝ) ^ (-β) :=
            Finset.sum_le_univ_sum_of_nonneg fun e => Real.rpow_nonneg (Nat.cast_nonneg _) _
  -- Step 3: Bound each geometric sum by `(1 - p^(-β))⁻¹`
  have hgeom : ∀ p : S, ∑ a : Fin (B + 1), ((p.1 : ℝ) ^ (-β)) ^ (a : ℕ) ≤ (1 - (p.1 : ℝ) ^ (-β))⁻¹ := by
    intro p
    set x := (p.1 : ℝ) ^ (-β)
    have hx0 : 0 ≤ x := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hx1 : x < 1 := hS_lt_one p.1 p.2
    have h1x : 0 < 1 - x := by linarith
    rw [Fin.sum_univ_eq_sum_range (fun a => x ^ a), geom_sum_eq hx1.ne]
    rw [inv_eq_one_div]
    have hneg : (x ^ (B + 1) - 1) / (x - 1) = (1 - x ^ (B + 1)) / (1 - x) := by
      rw [← neg_div_neg_eq]
      congr 1 <;> ring
    rw [hneg]
    refine div_le_div_of_nonneg_right ?_ h1x.le
    have : 0 ≤ x ^ (B + 1) := pow_nonneg hx0 _
    linarith
  calc ∑ n ∈ VKSmoothSet P R, (n : ℝ) ^ (-β)
      ≤ ∑ e : (S → Fin (B + 1)), (φ e : ℝ) ^ (-β) := hsum_le_box
    _ = ∏ p : S, ∑ a : Fin (B + 1), ((p.1 : ℝ) ^ (-β)) ^ (a : ℕ) := hprod_eq.symm
    _ ≤ ∏ p : S, (1 - (p.1 : ℝ) ^ (-β))⁻¹ := by
          refine Finset.prod_le_prod (fun p _ => Finset.sum_nonneg fun a _ =>
            pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) _) (fun p _ => hgeom p)
    _ = ∏ p ∈ S, (1 - (p : ℝ) ^ (-β))⁻¹ := Finset.prod_coe_sort S (fun p => (1 - (p : ℝ) ^ (-β))⁻¹)

/-! ## Elementary numerical helpers -/

private lemma exp_375_lt_448 : Real.exp (15 / 4 : ℝ) < 448 / 10 := by
  have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hpow : (Real.exp (15 / 4 : ℝ)) ^ (4 : ℕ) < (448 / 10 : ℝ) ^ (4 : ℕ) := by
    have heq : (Real.exp (15 / 4 : ℝ)) ^ (4 : ℕ) = (Real.exp 1) ^ (15 : ℕ) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      norm_num
    rw [heq]
    have hlt : (Real.exp 1) ^ (15 : ℕ) < (2.7182818286 : ℝ) ^ (15 : ℕ) :=
      pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
    have hnum : (2.7182818286 : ℝ) ^ (15 : ℕ) < (448 / 10 : ℝ) ^ (4 : ℕ) := by norm_num
    exact lt_trans hlt hnum
  by_contra hge
  push_neg at hge
  have hge4 : (448 / 10 : ℝ) ^ (4 : ℕ) ≤ (Real.exp (15 / 4 : ℝ)) ^ (4 : ℕ) :=
    pow_le_pow_left₀ (by norm_num) hge 4
  linarith

private lemma rpow_neg_two_thirds_le {x : ℝ} (hx : 300 ≤ x) : x ^ (-(2 / 3 : ℝ)) ≤ 1 / 40 := by
  have hx0 : 0 < x := by linarith
  have h1 : (x ^ (-(2 / 3 : ℝ))) ^ (3 : ℕ) ≤ (1 / 40 : ℝ) ^ (3 : ℕ) := by
    have hpow : (x ^ (-(2 / 3 : ℝ))) ^ (3 : ℕ) = (x ^ (2 : ℕ))⁻¹ := by
      rw [← Real.rpow_natCast (x ^ (-(2 / 3 : ℝ))), ← Real.rpow_mul hx0.le]
      norm_num
      rw [Real.rpow_neg hx0.le, Real.rpow_two]
    rw [hpow]
    have hsq : (90000 : ℝ) ≤ x ^ (2 : ℕ) := by nlinarith
    have hinv : (x ^ (2 : ℕ))⁻¹ ≤ (90000 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hsq
    linarith [hinv, show (90000 : ℝ)⁻¹ ≤ (1 / 40 : ℝ) ^ (3 : ℕ) by norm_num]
  by_contra hgt
  push_neg at hgt
  have hgt3 : (1 / 40 : ℝ) ^ (3 : ℕ) < (x ^ (-(2 / 3 : ℝ))) ^ (3 : ℕ) :=
    pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
  linarith

private lemma three_mul_300_rpow_le : 3 * (300 : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 / 2 := by
  have h3 : (3 * (300 : ℝ) ^ (-(1 / 3 : ℝ))) ^ (3 : ℕ) ≤ (1 / 2 : ℝ) ^ (3 : ℕ) := by
    rw [mul_pow, ← Real.rpow_natCast ((300 : ℝ) ^ (-(1 / 3 : ℝ))), ← Real.rpow_mul (by norm_num)]
    norm_num
  by_contra hgt
  push_neg at hgt
  have hgt3 : (1 / 2 : ℝ) ^ (3 : ℕ) < (3 * (300 : ℝ) ^ (-(1 / 3 : ℝ))) ^ (3 : ℕ) :=
    pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
  linarith

private lemma log_300_ge_5 : (5 : ℝ) ≤ Real.log 300 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have heq : Real.exp 5 = (Real.exp 1) ^ (5 : ℕ) := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [heq]
  have hlt : (Real.exp 1) ^ (5 : ℕ) < (2.7182818286 : ℝ) ^ (5 : ℕ) :=
    pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
  have hnum : (2.7182818286 : ℝ) ^ (5 : ℕ) ≤ 300 := by norm_num
  linarith

private lemma quad_F_le (y : ℝ) :
    2 * ((301 / 300 : ℝ) * y - y ^ 2) + (4 / 3 : ℝ) * (301 / 300 - y) ≤ 7 / 5 := by
  nlinarith [sq_nonneg (y - 101 / 600)]

private lemma quad_G_le (y : ℝ) :
    4 * ((301 / 300 : ℝ) * y - y ^ 2) + (16 / 9 : ℝ) * (301 / 300 - y) ≤ 21 / 10 := by
  nlinarith [sq_nonneg (y - 503 / 1800)]

private lemma final_numeric_ineq {L t z : ℝ}
    (ht_ge : (37 / 10 : ℝ) ≤ t) (h3t_le_L : 3 * t ≤ L) (hz_ge : (448 / 10 : ℝ) ≤ z) :
    1 / (L - Real.log 2) + (1 - t / L) * (7 / 5) / t + (21 / 10) / (L * t) + (39 / 100) / z ≤ 1 / 2 := by
  have ht_pos : 0 < t := by linarith
  have hL_pos : 0 < L := by linarith
  have hlog2_lt : Real.log 2 < 7 / 10 := by linarith [Real.log_two_lt_d9]
  have hz_term : (39 / 100 : ℝ) / z ≤ (39 / 100) / (448 / 10) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hz_ge
  by_cases hL5 : L ≤ 5 * t
  · have hβ_le : 1 - t / L ≤ 4 / 5 := by
      have htl : 1 / 5 ≤ t / L := by rw [le_div_iff₀ hL_pos]; linarith
      linarith
    have hL_ge : (111 / 10 : ℝ) ≤ L := by linarith
    have h1 : 1 / (L - Real.log 2) ≤ 1 / (104 / 10) :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h2 : (1 - t / L) * (7 / 5) / t ≤ (4 / 5) * (7 / 5) / (37 / 10) := by
      calc (1 - t / L) * (7 / 5) / t ≤ (4 / 5) * (7 / 5) / t :=
            div_le_div_of_nonneg_right (by linarith) ht_pos.le
        _ ≤ (4 / 5) * (7 / 5) / (37 / 10) :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) ht_ge
    have h3 : (21 / 10) / (L * t) ≤ (21 / 10) / ((111 / 10) * (37 / 10)) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num)
        (mul_le_mul hL_ge ht_ge (by norm_num) hL_pos.le)
    linarith [show (1 / (104 / 10) + (4 / 5) * (7 / 5) / (37 / 10)
        + (21 / 10) / ((111 / 10) * (37 / 10)) + (39 / 100) / (448 / 10) : ℝ) ≤ 1 / 2 by norm_num]
  · push_neg at hL5
    have hβ_lt : 1 - t / L < 1 := by
      have : 0 < t / L := div_pos ht_pos hL_pos
      linarith
    have hL_ge : (185 / 10 : ℝ) ≤ L := by linarith
    have h1 : 1 / (L - Real.log 2) ≤ 1 / (178 / 10) :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h2 : (1 - t / L) * (7 / 5) / t ≤ (7 / 5) / (37 / 10) := by
      calc (1 - t / L) * (7 / 5) / t ≤ (7 / 5) / t :=
            div_le_div_of_nonneg_right (by linarith) ht_pos.le
        _ ≤ (7 / 5) / (37 / 10) :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) ht_ge
    have h3 : (21 / 10) / (L * t) ≤ (21 / 10) / ((185 / 10) * (37 / 10)) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num)
        (mul_le_mul hL_ge ht_ge (by norm_num) hL_pos.le)
    linarith [show (1 / (178 / 10) + (7 / 5) / (37 / 10)
        + (21 / 10) / ((185 / 10) * (37 / 10)) + (39 / 100) / (448 / 10) : ℝ) ≤ 1 / 2 by norm_num]

/-! ## Proof of `vk_smooth_card_upper` (Ford Lemma 2.3) -/

set_option maxHeartbeats 800000 in
theorem vk_smooth_card_upper : VKSmoothCardUpperStatement := by
  intro R u hRu hz3 hu
  set z : ℝ := 2 * u
  have hz_pos : 0 < z := by positivity
  -- Basic lower bounds on `z`, `R`, `√R`, `t = log z`, `L = log R`, `β = 1 - t / L`
  have hz_ge : (448 / 10 : ℝ) ≤ z := by
    by_contra hlt
    push_neg at hlt
    have : z ^ (3 : ℕ) < (448 / 10 : ℝ) ^ (3 : ℕ) := pow_lt_pow_left₀ hlt hz_pos.le (by norm_num)
    have hnum : (448 / 10 : ℝ) ^ (3 : ℕ) < 90000 := by norm_num
    linarith
  have hR_ge : (90000 : ℝ) ≤ R := le_trans hz3 hRu
  have hR_pos : 0 < R := by linarith
  have hsqrtR_ge : (300 : ℝ) ≤ Real.sqrt R := by
    rw [show (300 : ℝ) = Real.sqrt (300 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  set L : ℝ := Real.log R
  set t : ℝ := Real.log z
  have ht_ge : (37 / 10 : ℝ) ≤ t := by
    rw [Real.le_log_iff_exp_le hz_pos]
    have hle : Real.exp (37 / 10 : ℝ) ≤ Real.exp (15 / 4 : ℝ) := Real.exp_le_exp.mpr (by norm_num)
    linarith [exp_375_lt_448]
  have ht_pos : 0 < t := by linarith
  have h3t_le_L : 3 * t ≤ L := by
    have hlog : Real.log (z ^ (3 : ℕ)) ≤ Real.log R :=
      Real.log_le_log (pow_pos hz_pos 3) hRu
    rw [Real.log_pow] at hlog
    simpa [t, L] using hlog
  have hL_pos : 0 < L := by linarith
  set β : ℝ := 1 - t / L
  have hβ_ge : (2 / 3 : ℝ) ≤ β := by
    have hdiv : t / L ≤ 1 / 3 := by
      rw [div_le_iff₀ hL_pos]; linarith
    linarith
  have hβ_pos : 0 < β := lt_of_lt_of_le (by norm_num) hβ_ge
  have hβ_lt_one : β < 1 := by
    have : 0 < t / L := div_pos ht_pos hL_pos
    change 1 - t / L < 1
    linarith
  have h1mβ : 1 - β = t / L := by simp only [β]; ring
  have hR_1mβ : R ^ (1 - β) = z := by
    rw [h1mβ, Real.rpow_def_of_pos hR_pos]
    have hcancel : L * (t / L) = t := by field_simp [hL_pos.ne']
    rw [hcancel, Real.exp_log hz_pos]
  -- Define prime set `S` and `A := ∑ p ∈ S, p^(-β)`
  set a : ℕ := ⌊Real.sqrt R⌋₊
  set b : ℕ := ⌊R⌋₊
  set S : Finset ℕ := (Finset.Ioc a b).filter Nat.Prime
  set A : ℝ := ∑ p ∈ S, (p : ℝ) ^ (-β)
  have ha_ge : 300 ≤ a := Nat.le_floor hsqrtR_ge
  have hab : a ≤ b := Nat.floor_mono (by
    rw [Real.sqrt_le_left hR_pos.le]
    nlinarith)
  -- Step 1: Rankin's trick + finite Euler product
  have hRu_ge_one : 1 ≤ R ^ u := Real.one_le_rpow (by linarith) hu.le
  have hRu_pos : 0 < R ^ u := by linarith
  have hrankin : ((VKSmoothSet (R ^ u) R).card : ℝ)
      ≤ R ^ (u * β) * ∑ n ∈ VKSmoothSet (R ^ u) R, (n : ℝ) ^ (-β) := by
    have hsum : ((VKSmoothSet (R ^ u) R).card : ℝ) * (R ^ u) ^ (-β)
        ≤ ∑ n ∈ VKSmoothSet (R ^ u) R, (n : ℝ) ^ (-β) := by
      calc ((VKSmoothSet (R ^ u) R).card : ℝ) * (R ^ u) ^ (-β)
          = ∑ _n ∈ VKSmoothSet (R ^ u) R, (R ^ u) ^ (-β) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ n ∈ VKSmoothSet (R ^ u) R, (n : ℝ) ^ (-β) := by
              refine Finset.sum_le_sum fun n hn => ?_
              obtain ⟨hn1, hnP, _⟩ := (mem_VKSmoothSet (R ^ u) R n).mp hn
              have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
              have hn_le : (n : ℝ) ≤ R ^ u :=
                le_trans (by exact_mod_cast hnP) (Nat.floor_le hRu_pos.le)
              exact Real.rpow_le_rpow_of_nonpos hn_pos hn_le (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hR_pos.le (u * β))
    have hcancel : R ^ (u * β) * (R ^ u) ^ (-β) = 1 := by
      rw [← Real.rpow_mul hR_pos.le, ← Real.rpow_add hR_pos]
      have : u * β + u * -β = 0 := by ring
      rw [this, Real.rpow_zero]
    calc ((VKSmoothSet (R ^ u) R).card : ℝ)
        = R ^ (u * β) * (((VKSmoothSet (R ^ u) R).card : ℝ) * (R ^ u) ^ (-β)) := by
            rw [← mul_assoc, mul_comm (R ^ (u * β)), mul_assoc, hcancel, mul_one]
      _ ≤ R ^ (u * β) * ∑ n ∈ VKSmoothSet (R ^ u) R, (n : ℝ) ^ (-β) := hmul
  have heuler := sum_smooth_rpow_le_euler (P := R ^ u) (R := R) (β := β) hβ_pos
  -- Step 2: Exponential bound on Euler product `∏ (1 - p^(-β))⁻¹ ≤ exp (A + 20/39)`
  have hprod_le_exp : ∏ p ∈ S, (1 - (p : ℝ) ^ (-β))⁻¹ ≤ Real.exp (A + 20 / 39) := by
    have hterm : ∀ p ∈ S, (1 - (p : ℝ) ^ (-β))⁻¹
        ≤ Real.exp ((p : ℝ) ^ (-β) + (40 / 39 : ℝ) * ((p : ℝ) ^ (-β)) ^ 2) := by
      intro p hp
      have hp_gt : 300 < p := lt_of_le_of_lt ha_ge (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
      have hp_ge : (300 : ℝ) ≤ p := by exact_mod_cast (by omega : 300 ≤ p)
      set x := (p : ℝ) ^ (-β)
      have hx_pos : 0 < x := Real.rpow_pos_of_pos (by linarith) _
      have hx_le : x ≤ 1 / 40 := by
        calc x ≤ (p : ℝ) ^ (-(2 / 3 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          _ ≤ 1 / 40 := rpow_neg_two_thirds_le hp_ge
      have h1x : 39 / 40 ≤ 1 - x := by linarith
      have h1x_pos : 0 < 1 - x := by linarith
      have hinv : (1 - x)⁻¹ = 1 + x / (1 - x) := by field_simp [h1x_pos.ne']
      have hexp1 : 1 + x / (1 - x) ≤ Real.exp (x / (1 - x)) := by
        linarith [Real.add_one_le_exp (x / (1 - x))]
      have hfrac : x / (1 - x) ≤ x + (40 / 39 : ℝ) * x ^ 2 := by
        have hdiff : x / (1 - x) - x = x ^ 2 / (1 - x) := by field_simp [h1x_pos.ne']; ring
        have hle2 : x ^ 2 / (1 - x) ≤ x ^ 2 / (39 / 40 : ℝ) :=
          div_le_div_of_nonneg_left (sq_nonneg x) (by norm_num) h1x
        linarith
      exact le_trans (hinv ▸ hexp1) (Real.exp_le_exp.mpr hfrac)
    have hprod_exp : ∏ p ∈ S, (1 - (p : ℝ) ^ (-β))⁻¹
        ≤ Real.exp (∑ p ∈ S, ((p : ℝ) ^ (-β) + (40 / 39 : ℝ) * ((p : ℝ) ^ (-β)) ^ 2)) := by
      rw [Real.exp_sum]
      refine Finset.prod_le_prod (fun p hp => ?_) hterm
      have hp_gt : 300 < p := lt_of_le_of_lt ha_ge (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
      have hp1 : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
      have hx1 : (p : ℝ) ^ (-β) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
      exact inv_nonneg.mpr (by linarith)
    have hsq_sum : ∑ p ∈ S, ((p : ℝ) ^ (-β)) ^ 2 ≤ 1 / 2 := by
      have hsub : S ⊆ Finset.Ioc 300 b := fun p hp => by
        have hmem := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
        exact Finset.mem_Ioc.mpr ⟨lt_of_le_of_lt ha_ge hmem.1, hmem.2⟩
      calc ∑ p ∈ S, ((p : ℝ) ^ (-β)) ^ 2
          ≤ ∑ p ∈ S, (p : ℝ) ^ (-(4 / 3 : ℝ)) := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hp_gt : 300 < p := lt_of_le_of_lt ha_ge (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
              have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
              rw [← Real.rpow_natCast ((p : ℝ) ^ (-β)), ← Real.rpow_mul (by linarith)]
              exact Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num; linarith)
        _ ≤ ∑ n ∈ Finset.Ioc 300 b, (n : ℝ) ^ (-(4 / 3 : ℝ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
        _ ≤ ((b : ℝ) ^ (-(4 / 3 : ℝ) + 1) - ((300 : ℕ) : ℝ) ^ (-(4 / 3 : ℝ) + 1)) / (-(4 / 3 : ℝ) + 1) :=
              sum_Ioc_rpow_le (by norm_num) (by norm_num) (by norm_num) (le_trans ha_ge hab)
        _ ≤ 3 * (300 : ℝ) ^ (-(1 / 3 : ℝ)) := by
              have hbn : 0 ≤ (b : ℝ) ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
              have heq : (-(4 / 3 : ℝ) + 1) = -(1 / 3 : ℝ) := by norm_num
              rw [heq]
              push_cast
              linarith
        _ ≤ 1 / 2 := three_mul_300_rpow_le
    refine le_trans hprod_exp (Real.exp_le_exp.mpr ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    change A + (40 / 39 : ℝ) * ∑ p ∈ S, ((p : ℝ) ^ (-β)) ^ 2 ≤ A + 20 / 39
    linarith
  -- Step 3: Abel summation bound on `A`
  have hA_abel : A ≤ Real.log 4 * (z / (L - Real.log 2))
      + Real.log 4 * ∑ n ∈ Finset.Ico a b,
          (n : ℝ) ^ (-β) * (β / Real.log (n : ℝ) + 1 / (Real.log (n : ℝ)) ^ 2) := by
    have hA_eq : A = ∑ p ∈ S, Real.log (p : ℝ) * gfun β (p : ℝ) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp_gt : 300 < p := lt_of_le_of_lt ha_ge (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
      have hlog : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < p))).ne'
      unfold gfun
      field_simp [hlog]
    rw [hA_eq, abel_theta a b (by omega) hab (fun n => gfun β (n : ℝ))]
    have htheta_a : 0 ≤ vkTheta a * gfun β (a : ℝ) :=
      mul_nonneg (vkTheta_nonneg a) (gfun_nonneg (by exact_mod_cast (by omega : 2 ≤ a)))
    -- Boundary term at `b = ⌊R⌋₊`
    have hb_ge_half : R / 2 ≤ (b : ℝ) := by
      have hlt : R - 1 < (b : ℝ) := by
        have := Nat.lt_floor_add_one R
        linarith
      linarith
    have hb_pos : 0 < (b : ℝ) := by linarith
    have hb_le : (b : ℝ) ≤ R := Nat.floor_le hR_pos.le
    have hlogb_ge : L - Real.log 2 ≤ Real.log (b : ℝ) := by
      have h1 : Real.log (R / 2) ≤ Real.log (b : ℝ) := Real.log_le_log (by linarith) hb_ge_half
      rw [Real.log_div hR_pos.ne' (by norm_num)] at h1
      exact h1
    have hLlog2_pos : 0 < L - Real.log 2 := by
      have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
      linarith
    have hbdry : vkTheta b * gfun β (b : ℝ) ≤ Real.log 4 * (z / (L - Real.log 2)) := by
      have h1 : vkTheta b * gfun β (b : ℝ) ≤ ((b : ℝ) * Real.log 4) * gfun β (b : ℝ) :=
        mul_le_mul_of_nonneg_right (vkTheta_le b) (gfun_nonneg (by exact_mod_cast (by omega : 2 ≤ b)))
      have h2 : ((b : ℝ) * Real.log 4) * gfun β (b : ℝ)
          = Real.log 4 * ((b : ℝ) ^ (1 - β) / Real.log (b : ℝ)) := by
        unfold gfun
        have hr : (b : ℝ) * (b : ℝ) ^ (-β) = (b : ℝ) ^ (1 - β) := by
          rw [show 1 - β = 1 + (-β) by ring, Real.rpow_add hb_pos, Real.rpow_one]
        calc ((b : ℝ) * Real.log 4) * ((b : ℝ) ^ (-β) / Real.log (b : ℝ))
            = Real.log 4 * (((b : ℝ) * (b : ℝ) ^ (-β)) / Real.log (b : ℝ)) := by ring
          _ = Real.log 4 * ((b : ℝ) ^ (1 - β) / Real.log (b : ℝ)) := by rw [hr]
      have h3 : (b : ℝ) ^ (1 - β) ≤ z := by
        rw [← hR_1mβ]
        exact Real.rpow_le_rpow hb_pos.le hb_le (by linarith)
      have h4 : (b : ℝ) ^ (1 - β) / Real.log (b : ℝ) ≤ z / (L - Real.log 2) := by
        calc (b : ℝ) ^ (1 - β) / Real.log (b : ℝ)
            ≤ z / Real.log (b : ℝ) := div_le_div_of_nonneg_right h3 (by linarith)
          _ ≤ z / (L - Real.log 2) := div_le_div_of_nonneg_left hz_pos.le hLlog2_pos hlogb_ge
      calc vkTheta b * gfun β (b : ℝ)
          ≤ Real.log 4 * ((b : ℝ) ^ (1 - β) / Real.log (b : ℝ)) := h2 ▸ h1
        _ ≤ Real.log 4 * (z / (L - Real.log 2)) :=
            mul_le_mul_of_nonneg_left h4 (Real.log_nonneg (by norm_num))
    -- Sum term via `vkTheta_le` and `gfun_diff_le`
    have hsum_term : ∑ n ∈ Finset.Ico a b, vkTheta n * (gfun β (n : ℝ) - gfun β ((n + 1 : ℕ) : ℝ))
        ≤ Real.log 4 * ∑ n ∈ Finset.Ico a b,
            (n : ℝ) ^ (-β) * (β / Real.log (n : ℝ) + 1 / (Real.log (n : ℝ)) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn => ?_
      have hn2 : 2 ≤ n := by have := (Finset.mem_Ico.mp hn).1; omega
      have hdn : 0 ≤ gfun β (n : ℝ) - gfun β ((n + 1 : ℕ) : ℝ) := gfun_diff_nonneg hβ_pos hn2
      calc vkTheta n * (gfun β (n : ℝ) - gfun β ((n + 1 : ℕ) : ℝ))
          ≤ ((n : ℝ) * Real.log 4) * (gfun β (n : ℝ) - gfun β ((n + 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_right (vkTheta_le n) hdn
        _ = Real.log 4 * ((n : ℝ) * (gfun β (n : ℝ) - gfun β ((n + 1 : ℕ) : ℝ))) := by ring
        _ ≤ Real.log 4 * ((n : ℝ) ^ (-β) * (β / Real.log (n : ℝ) + 1 / (Real.log (n : ℝ)) ^ 2)) :=
              mul_le_mul_of_nonneg_left (gfun_diff_le hβ_pos hn2) (Real.log_nonneg (by norm_num))
    linarith
  -- Step 4: Two-block estimate on `Ico a b` with `N0 = ⌈R^(1/2)⌉₊`, `N1 = ⌈R^(3/4)⌉₊`, `N2 = ⌈R⌉₊`
  set N0 : ℕ := ⌈R ^ (1 / 2 : ℝ)⌉₊
  set N1 : ℕ := ⌈R ^ (3 / 4 : ℝ)⌉₊
  set N2 : ℕ := ⌈R⌉₊
  have hR_half : R ^ (1 / 2 : ℝ) = Real.sqrt R := (Real.sqrt_eq_rpow R).symm
  have hN0_ge_a : a ≤ N0 := by
    have : (a : ℝ) ≤ R ^ (1 / 2 : ℝ) := by rw [hR_half]; exact Nat.floor_le (Real.sqrt_nonneg R)
    exact_mod_cast le_trans this (Nat.le_ceil _)
  have hN0_le_a1 : N0 ≤ a + 1 := by
    have hlt : R ^ (1 / 2 : ℝ) < (a + 1 : ℕ) := by
      rw [hR_half]; exact_mod_cast Nat.lt_floor_add_one (Real.sqrt R)
    exact Nat.ceil_le.mpr hlt.le
  have hN0_le_N1 : N0 ≤ N1 :=
    Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
  have hN1_le_N2 : N1 ≤ N2 := by
    have : R ^ (3 / 4 : ℝ) ≤ R := by
      conv_rhs => rw [← Real.rpow_one R]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    exact Nat.ceil_mono this
  have hb_le_N2 : b ≤ N2 := Nat.floor_le_ceil R
  have hN0_ge_300 : 300 ≤ N0 := le_trans ha_ge hN0_ge_a
  -- Endpoint terms `{a, N0}` contribute at most `1/80`
  let hterm_fn : ℕ → ℝ := fun n =>
    (n : ℝ) ^ (-β) * (β / Real.log (n : ℝ) + 1 / (Real.log (n : ℝ)) ^ 2)
  have hterm_nonneg : ∀ n, 2 ≤ n → 0 ≤ hterm_fn n := fun n hn => by
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
  have hterm_small : ∀ n, 300 ≤ n → hterm_fn n ≤ 1 / 160 := by
    intro n hn
    have hn_ge : (300 : ℝ) ≤ n := by exact_mod_cast hn
    have hpow : (n : ℝ) ^ (-β) ≤ 1 / 40 :=
      le_trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
        (rpow_neg_two_thirds_le hn_ge)
    have hlog_ge : (5 : ℝ) ≤ Real.log (n : ℝ) :=
      le_trans log_300_ge_5 (Real.log_le_log (by norm_num) hn_ge)
    have h1 : β / Real.log (n : ℝ) ≤ 1 / 5 := by
      calc β / Real.log (n : ℝ) ≤ 1 / Real.log (n : ℝ) :=
            div_le_div_of_nonneg_right hβ_lt_one.le (by linarith)
        _ ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) hlog_ge
    have h2 : 1 / (Real.log (n : ℝ)) ^ 2 ≤ 1 / 25 :=
      one_div_le_one_div_of_le (by norm_num)
        (by rw [show (25 : ℝ) = 5 ^ 2 by norm_num]; exact pow_le_pow_left₀ (by norm_num) hlog_ge 2)
    have hsum_le : β / Real.log (n : ℝ) + 1 / (Real.log (n : ℝ)) ^ 2 ≤ 1 / 4 := by linarith
    have hpos : 0 ≤ β / Real.log (n : ℝ) + 1 / (Real.log (n : ℝ)) ^ 2 := by positivity
    calc hterm_fn n ≤ (1 / 40 : ℝ) * (1 / 4 : ℝ) :=
          mul_le_mul hpow hsum_le hpos (by norm_num)
      _ = 1 / 160 := by norm_num
  -- Split `Ico a b` into `{a, N0} ∪ Ioc N0 N1 ∪ Ioc N1 N2`
  have hIco_split : ∑ n ∈ Finset.Ico a b, hterm_fn n
      ≤ (1 / 80 : ℝ) + ∑ n ∈ Finset.Ioc N0 N1, hterm_fn n + ∑ n ∈ Finset.Ioc N1 N2, hterm_fn n := by
    have hsub : Finset.Ico a b ⊆ ({a, N0} : Finset ℕ) ∪ (Finset.Ioc N0 N1 ∪ Finset.Ioc N1 N2) := by
      intro n hn
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hn
      by_cases hna : n = a
      · exact Finset.mem_union_left _ (Finset.mem_insert.mpr (Or.inl hna))
      · by_cases hn0 : n = N0
        · exact Finset.mem_union_left _ (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hn0)))
        · refine Finset.mem_union_right _ ?_
          have hgt : N0 < n := by omega
          by_cases hle1 : n ≤ N1
          · exact Finset.mem_union_left _ (Finset.mem_Ioc.mpr ⟨hgt, hle1⟩)
          · exact Finset.mem_union_right _ (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
    have hnn : ∀ n ∈ ({a, N0} : Finset ℕ) ∪ (Finset.Ioc N0 N1 ∪ Finset.Ioc N1 N2), 0 ≤ hterm_fn n := by
      intro n hn
      refine hterm_nonneg n ?_
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ioc] at hn
      rcases hn with (rfl | rfl) | (⟨h1, _⟩ | ⟨h1, _⟩) <;> omega
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n hn _ => hnn n hn)
    have hdisj1 : Disjoint ({a, N0} : Finset ℕ) (Finset.Ioc N0 N1 ∪ Finset.Ioc N1 N2) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, Finset.mem_Ioc] at hx1 hx2
      omega
    have hdisj2 : Disjoint (Finset.Ioc N0 N1) (Finset.Ioc N1 N2) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Ioc] at hx1 hx2
      omega
    have h2 : ∑ n ∈ ({a, N0} : Finset ℕ) ∪ (Finset.Ioc N0 N1 ∪ Finset.Ioc N1 N2), hterm_fn n
        = (∑ n ∈ ({a, N0} : Finset ℕ), hterm_fn n)
          + (∑ n ∈ Finset.Ioc N0 N1, hterm_fn n + ∑ n ∈ Finset.Ioc N1 N2, hterm_fn n) := by
      rw [Finset.sum_union hdisj1, Finset.sum_union hdisj2]
    have hend : ∑ n ∈ ({a, N0} : Finset ℕ), hterm_fn n ≤ 1 / 80 := by
      by_cases hEq : a = N0
      · rw [hEq, Finset.pair_eq_singleton, Finset.sum_singleton]
        linarith [hterm_small N0 hN0_ge_300]
      · rw [Finset.sum_pair hEq]
        linarith [hterm_small a ha_ge, hterm_small N0 hN0_ge_300]
    linarith
  -- Helper for ceiling powers `N = ⌈R^s⌉₊`: `z^s ≤ N^(1-β) ≤ (301/300) * z^s`
  set c0 : ℝ := 301 / 300
  have hceil_bounds : ∀ (s : ℝ), 1 / 2 ≤ s → s ≤ 1 →
      z ^ s ≤ ((⌈R ^ s⌉₊ : ℕ) : ℝ) ^ (1 - β) ∧
      ((⌈R ^ s⌉₊ : ℕ) : ℝ) ^ (1 - β) ≤ c0 * z ^ s ∧
      s * L ≤ Real.log ((⌈R ^ s⌉₊ : ℕ) : ℝ) := by
    intro s hs1 hs2
    have hRs_ge : (300 : ℝ) ≤ R ^ s := by
      rw [← hR_half] at hsqrtR_ge
      exact le_trans hsqrtR_ge (Real.rpow_le_rpow_of_exponent_le (by linarith) hs1)
    have hRs_pos : 0 < R ^ s := by linarith
    have hceil_ge : R ^ s ≤ (⌈R ^ s⌉₊ : ℝ) := Nat.le_ceil (R ^ s)
    have hceil_le : (⌈R ^ s⌉₊ : ℝ) ≤ c0 * R ^ s := by
      have hlt := Nat.ceil_lt_add_one hRs_pos.le
      have h1 : (1 : ℝ) ≤ R ^ s / 300 := by linarith
      have : R ^ s + 1 ≤ c0 * R ^ s := by simp only [c0]; linarith
      linarith
    have hpow_z : (R ^ s) ^ (1 - β) = z ^ s := by
      rw [← Real.rpow_mul hR_pos.le, mul_comm s (1 - β), Real.rpow_mul hR_pos.le, hR_1mβ]
    refine ⟨?_, ?_, ?_⟩
    · rw [← hpow_z]
      exact Real.rpow_le_rpow hRs_pos.le hceil_ge (by linarith)
    · calc (⌈R ^ s⌉₊ : ℝ) ^ (1 - β)
          ≤ (c0 * R ^ s) ^ (1 - β) := Real.rpow_le_rpow (by linarith) hceil_le (by linarith)
        _ = c0 ^ (1 - β) * (R ^ s) ^ (1 - β) := Real.mul_rpow (by positivity) hRs_pos.le
        _ ≤ c0 * z ^ s := by
            rw [hpow_z]
            have hc1 : c0 ^ (1 - β) ≤ c0 := by
              conv_rhs => rw [← Real.rpow_one c0]
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num [c0]) (by linarith)
            exact mul_le_mul_of_nonneg_right hc1 (Real.rpow_nonneg hz_pos.le _)
    · have hlog := Real.log_le_log hRs_pos hceil_ge
      rw [Real.log_rpow hR_pos] at hlog
      exact hlog
  obtain ⟨hN0_lo, _, hN0_log⟩ := hceil_bounds (1 / 2) (le_refl _) (by norm_num)
  obtain ⟨hN1_lo, hN1_hi, hN1_log⟩ := hceil_bounds (3 / 4) (by norm_num) (by norm_num)
  obtain ⟨_, hN2_hi, _⟩ := hceil_bounds 1 (by norm_num) (le_refl _)
  have hN2_hi' : (N2 : ℝ) ^ (1 - β) ≤ c0 * z := by
    simpa [N2, Real.rpow_one] using hN2_hi
  -- Bound Block 1 (`Ioc N0 N1`) and Block 2 (`Ioc N1 N2`)
  have hblock1 : ∑ n ∈ Finset.Ioc N0 N1, hterm_fn n
      ≤ (β * (2 / t) + 4 / (L * t)) * (c0 * z ^ (3 / 4 : ℝ) - z ^ (1 / 2 : ℝ)) := by
    have hfactor : ∀ n ∈ Finset.Ioc N0 N1,
        hterm_fn n ≤ (β * (2 / L) + 4 / L ^ 2) * (n : ℝ) ^ (-β) := by
      intro n hn
      have hgt : N0 < n := (Finset.mem_Ioc.mp hn).1
      have hlogn : (1 / 2 : ℝ) * L ≤ Real.log (n : ℝ) :=
        le_trans hN0_log (Real.log_le_log (by exact_mod_cast (by omega : 0 < N0)) (by exact_mod_cast hgt.le))
      have h1 : β / Real.log (n : ℝ) ≤ β * (2 / L) := by
        have : 1 / Real.log (n : ℝ) ≤ 2 / L := by
          rw [div_le_div_iff₀ (by linarith) hL_pos]; linarith
        calc β / Real.log (n : ℝ) = β * (1 / Real.log (n : ℝ)) := by ring
          _ ≤ β * (2 / L) := mul_le_mul_of_nonneg_left this hβ_pos.le
      have h2 : 1 / (Real.log (n : ℝ)) ^ 2 ≤ 4 / L ^ 2 := by
        have hsq : ((1 / 2 : ℝ) * L) ^ 2 ≤ (Real.log (n : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hlogn 2
        have hpos2 : 0 < (Real.log (n : ℝ)) ^ 2 := pow_pos (by linarith) 2
        rw [div_le_div_iff₀ hpos2 (pow_pos hL_pos 2)]
        linarith [show 4 * ((1 / 2 : ℝ) * L) ^ 2 = L ^ 2 by ring]
      calc hterm_fn n
          = (β / Real.log (n : ℝ) + 1 / (Real.log (n : ℝ)) ^ 2) * (n : ℝ) ^ (-β) := by
              simp only [hterm_fn]; ring
        _ ≤ (β * (2 / L) + 4 / L ^ 2) * (n : ℝ) ^ (-β) :=
              mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hsum_rpow : ∑ n ∈ Finset.Ioc N0 N1, (n : ℝ) ^ (-β)
        ≤ (L / t) * (c0 * z ^ (3 / 4 : ℝ) - z ^ (1 / 2 : ℝ)) := by
      have h1 := sum_Ioc_rpow_le (α := -β) (by linarith) (by linarith) (by omega) hN0_le_N1
      have heq : -β + 1 = 1 - β := by ring
      rw [heq, h1mβ] at h1
      have hnum : (N1 : ℝ) ^ (1 - β) - (N0 : ℝ) ^ (1 - β)
          ≤ c0 * z ^ (3 / 4 : ℝ) - z ^ (1 / 2 : ℝ) := sub_le_sub hN1_hi hN0_lo
      calc ∑ n ∈ Finset.Ioc N0 N1, (n : ℝ) ^ (-β)
          ≤ ((N1 : ℝ) ^ (t / L) - (N0 : ℝ) ^ (t / L)) / (t / L) := h1
        _ = (L / t) * ((N1 : ℝ) ^ (1 - β) - (N0 : ℝ) ^ (1 - β)) := by
            rw [h1mβ]; field_simp [ht_pos.ne', hL_pos.ne']; ring
        _ ≤ (L / t) * (c0 * z ^ (3 / 4 : ℝ) - z ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hnum (div_nonneg hL_pos.le ht_pos.le)
    calc ∑ n ∈ Finset.Ioc N0 N1, hterm_fn n
        ≤ ∑ n ∈ Finset.Ioc N0 N1, (β * (2 / L) + 4 / L ^ 2) * (n : ℝ) ^ (-β) :=
            Finset.sum_le_sum hfactor
      _ = (β * (2 / L) + 4 / L ^ 2) * ∑ n ∈ Finset.Ioc N0 N1, (n : ℝ) ^ (-β) :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ (β * (2 / L) + 4 / L ^ 2) * ((L / t) * (c0 * z ^ (3 / 4 : ℝ) - z ^ (1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hsum_rpow (by positivity)
      _ = (β * (2 / t) + 4 / (L * t)) * (c0 * z ^ (3 / 4 : ℝ) - z ^ (1 / 2 : ℝ)) := by
            field_simp [hL_pos.ne', ht_pos.ne']; ring
  have hblock2 : ∑ n ∈ Finset.Ioc N1 N2, hterm_fn n
      ≤ (β * ((4 / 3) / t) + (16 / 9) / (L * t)) * (c0 * z - z ^ (3 / 4 : ℝ)) := by
    have hfactor : ∀ n ∈ Finset.Ioc N1 N2,
        hterm_fn n ≤ (β * ((4 / 3) / L) + (16 / 9) / L ^ 2) * (n : ℝ) ^ (-β) := by
      intro n hn
      have hgt : N1 < n := (Finset.mem_Ioc.mp hn).1
      have hlogn : (3 / 4 : ℝ) * L ≤ Real.log (n : ℝ) :=
        le_trans hN1_log (Real.log_le_log (by exact_mod_cast (by omega : 0 < N1)) (by exact_mod_cast hgt.le))
      have h1 : β / Real.log (n : ℝ) ≤ β * ((4 / 3) / L) := by
        have : 1 / Real.log (n : ℝ) ≤ (4 / 3) / L := by
          rw [div_le_div_iff₀ (by linarith) hL_pos]; linarith
        calc β / Real.log (n : ℝ) = β * (1 / Real.log (n : ℝ)) := by ring
          _ ≤ β * ((4 / 3) / L) := mul_le_mul_of_nonneg_left this hβ_pos.le
      have h2 : 1 / (Real.log (n : ℝ)) ^ 2 ≤ (16 / 9) / L ^ 2 := by
        have hsq : ((3 / 4 : ℝ) * L) ^ 2 ≤ (Real.log (n : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hlogn 2
        have hpos2 : 0 < (Real.log (n : ℝ)) ^ 2 := pow_pos (by linarith) 2
        rw [div_le_div_iff₀ hpos2 (pow_pos hL_pos 2)]
        linarith [show (16 / 9 : ℝ) * ((3 / 4 : ℝ) * L) ^ 2 = L ^ 2 by ring]
      calc hterm_fn n
          = (β / Real.log (n : ℝ) + 1 / (Real.log (n : ℝ)) ^ 2) * (n : ℝ) ^ (-β) := by
              simp only [hterm_fn]; ring
        _ ≤ (β * ((4 / 3) / L) + (16 / 9) / L ^ 2) * (n : ℝ) ^ (-β) :=
              mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hsum_rpow : ∑ n ∈ Finset.Ioc N1 N2, (n : ℝ) ^ (-β)
        ≤ (L / t) * (c0 * z - z ^ (3 / 4 : ℝ)) := by
      have h1 := sum_Ioc_rpow_le (α := -β) (by linarith) (by linarith) (by omega) hN1_le_N2
      have heq : -β + 1 = 1 - β := by ring
      rw [heq, h1mβ] at h1
      have hnum : (N2 : ℝ) ^ (1 - β) - (N1 : ℝ) ^ (1 - β)
          ≤ c0 * z - z ^ (3 / 4 : ℝ) := sub_le_sub hN2_hi' hN1_lo
      calc ∑ n ∈ Finset.Ioc N1 N2, (n : ℝ) ^ (-β)
          ≤ ((N2 : ℝ) ^ (t / L) - (N1 : ℝ) ^ (t / L)) / (t / L) := h1
        _ = (L / t) * ((N2 : ℝ) ^ (1 - β) - (N1 : ℝ) ^ (1 - β)) := by
            rw [h1mβ]; field_simp [ht_pos.ne', hL_pos.ne']; ring
        _ ≤ (L / t) * (c0 * z - z ^ (3 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left hnum (div_nonneg hL_pos.le ht_pos.le)
    calc ∑ n ∈ Finset.Ioc N1 N2, hterm_fn n
        ≤ ∑ n ∈ Finset.Ioc N1 N2, (β * ((4 / 3) / L) + (16 / 9) / L ^ 2) * (n : ℝ) ^ (-β) :=
            Finset.sum_le_sum hfactor
      _ = (β * ((4 / 3) / L) + (16 / 9) / L ^ 2) * ∑ n ∈ Finset.Ioc N1 N2, (n : ℝ) ^ (-β) :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ (β * ((4 / 3) / L) + (16 / 9) / L ^ 2) * ((L / t) * (c0 * z - z ^ (3 / 4 : ℝ))) :=
            mul_le_mul_of_nonneg_left hsum_rpow (by positivity)
      _ = (β * ((4 / 3) / t) + (16 / 9) / (L * t)) * (c0 * z - z ^ (3 / 4 : ℝ)) := by
            field_simp [hL_pos.ne', ht_pos.ne']; ring
  -- Express two-block bound via `y = z^(-1/4)` and complete the square for `F(y) ≤ 7/5, G(y) ≤ 21/10`
  set y : ℝ := z ^ (-(1 / 4 : ℝ))
  have hz34 : z ^ (3 / 4 : ℝ) = z * y := by
    symm
    calc z * y = z ^ (1 : ℝ) * z ^ (-(1 / 4 : ℝ)) := by rw [Real.rpow_one]
      _ = z ^ (1 + -(1 / 4 : ℝ)) := (Real.rpow_add hz_pos _ _).symm
      _ = z ^ (3 / 4 : ℝ) := by norm_num
  have hz12 : z ^ (1 / 2 : ℝ) = z * y ^ 2 := by
    symm
    calc z * y ^ 2 = z ^ (1 : ℝ) * (z ^ (-(1 / 4 : ℝ))) ^ (2 : ℕ) := by rw [Real.rpow_one]
      _ = z ^ (1 : ℝ) * z ^ (-(1 / 4 : ℝ) * (2 : ℕ)) := by
          rw [← Real.rpow_natCast (z ^ (-(1 / 4 : ℝ))), ← Real.rpow_mul hz_pos.le]
      _ = z ^ (1 + -(1 / 4 : ℝ) * (2 : ℕ)) := (Real.rpow_add hz_pos _ _).symm
      _ = z ^ (1 / 2 : ℝ) := by norm_num
  have hF_le : 2 * (c0 * y - y ^ 2) + (4 / 3 : ℝ) * (c0 - y) ≤ 7 / 5 := quad_F_le y
  have hG_le : 4 * (c0 * y - y ^ 2) + (16 / 9 : ℝ) * (c0 - y) ≤ 21 / 10 := quad_G_le y
  have htwo_block : ∑ n ∈ Finset.Ioc N0 N1, hterm_fn n + ∑ n ∈ Finset.Ioc N1 N2, hterm_fn n
      ≤ β * (z / t) * (7 / 5) + (z / (L * t)) * (21 / 10) := by
    have hcomb :
        (β * (2 / t) + 4 / (L * t)) * (c0 * z ^ (3 / 4 : ℝ) - z ^ (1 / 2 : ℝ))
          + (β * ((4 / 3) / t) + (16 / 9) / (L * t)) * (c0 * z - z ^ (3 / 4 : ℝ))
        = β * (z / t) * (2 * (c0 * y - y ^ 2) + (4 / 3) * (c0 - y))
          + (z / (L * t)) * (4 * (c0 * y - y ^ 2) + (16 / 9) * (c0 - y)) := by
      rw [hz34, hz12]; ring
    have h1 : β * (z / t) * (2 * (c0 * y - y ^ 2) + (4 / 3) * (c0 - y))
        ≤ β * (z / t) * (7 / 5) :=
      mul_le_mul_of_nonneg_left hF_le (by positivity)
    have h2 : (z / (L * t)) * (4 * (c0 * y - y ^ 2) + (16 / 9) * (c0 - y))
        ≤ (z / (L * t)) * (21 / 10) :=
      mul_le_mul_of_nonneg_left hG_le (by positivity)
    linarith
  -- Step 5: Final numerical inequality `A + 20/39 ≤ log 4 * z / 2`
  have hlog2_lt : Real.log 2 < 7 / 10 := by
    linarith [Real.log_two_lt_d9]
  have hlog4_ge : (1386 / 1000 : ℝ) ≤ Real.log 4 := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_two_gt_d9]
  have hlog4_pos : 0 < Real.log 4 := by linarith
  have hA_plus_le : A + 20 / 39 ≤ Real.log 4 * (z / 2) := by
    have h1 : A + 20 / 39
        ≤ Real.log 4 * (z / (L - Real.log 2) + β * (z / t) * (7 / 5)
            + (z / (L * t)) * (21 / 10) + 39 / 100) := by
      have hconst : (20 / 39 : ℝ) ≤ Real.log 4 * (371 / 1000 : ℝ) := by linarith
      have hsum_all : ∑ n ∈ Finset.Ico a b, hterm_fn n
          ≤ 1 / 80 + β * (z / t) * (7 / 5) + (z / (L * t)) * (21 / 10) := by linarith
      have hmul := mul_le_mul_of_nonneg_left hsum_all hlog4_pos.le
      have h39 : Real.log 4 * (1 / 80 : ℝ) + Real.log 4 * (371 / 1000 : ℝ) ≤ Real.log 4 * (39 / 100 : ℝ) := by
        have : (1 / 80 : ℝ) + 371 / 1000 ≤ 39 / 100 := by norm_num
        linarith [mul_le_mul_of_nonneg_left this hlog4_pos.le]
      linarith
    refine le_trans h1 (mul_le_mul_of_nonneg_left ?_ hlog4_pos.le)
    -- Divide by `z > 0` and apply `final_numeric_ineq`
    have hdiv : 1 / (L - Real.log 2) + β * (7 / 5) / t + (21 / 10) / (L * t) + (39 / 100) / z ≤ 1 / 2 :=
      final_numeric_ineq ht_ge h3t_le_L hz_ge
    have hmul := mul_le_mul_of_nonneg_left hdiv hz_pos.le
    have hz_cancel : z * ((39 / 100 : ℝ) / z) = 39 / 100 := mul_div_cancel₀ _ hz_pos.ne'
    have heq : z * (1 / (L - Real.log 2) + β * (7 / 5) / t + (21 / 10) / (L * t) + (39 / 100) / z)
        = z / (L - Real.log 2) + β * (z / t) * (7 / 5) + (z / (L * t)) * (21 / 10) + 39 / 100 := by
      rw [mul_add, mul_add, mul_add, hz_cancel]; ring
    linarith
  -- Step 6: Assemble the final bound `R^(u*β) * exp(log 4 * z / 2) = R^u * (2 / u)^u`
  have hfinal_eq : R ^ (u * β) * Real.exp (Real.log 4 * (z / 2)) = R ^ u * (2 / u) ^ u := by
    have h4u : Real.exp (Real.log 4 * (z / 2)) = (4 : ℝ) ^ u := by
      rw [show z / 2 = u by simp only [z]; ring, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hRu1mβ : R ^ (u * (1 - β)) = z ^ u := by
      rw [mul_comm u (1 - β), Real.rpow_mul hR_pos.le, hR_1mβ]
    have hmul_pow : z ^ u * (2 / u) ^ u = (4 : ℝ) ^ u := by
      rw [← Real.mul_rpow hz_pos.le (by positivity)]
      congr 1
      simp only [z]
      field_simp [hu.ne']
      ring
    rw [h4u, ← hmul_pow, ← hRu1mβ, ← mul_assoc, ← Real.rpow_add hR_pos]
    congr 1
    have : u * β + u * (1 - β) = u := by ring
    rw [this]
  calc ((VKSmoothSet (R ^ u) R).card : ℝ)
      ≤ R ^ (u * β) * ∑ n ∈ VKSmoothSet (R ^ u) R, (n : ℝ) ^ (-β) := hrankin
    _ ≤ R ^ (u * β) * ∏ p ∈ S, (1 - (p : ℝ) ^ (-β))⁻¹ :=
          mul_le_mul_of_nonneg_left heuler (Real.rpow_nonneg hR_pos.le _)
    _ ≤ R ^ (u * β) * Real.exp (A + 20 / 39) :=
          mul_le_mul_of_nonneg_left hprod_le_exp (Real.rpow_nonneg hR_pos.le _)
    _ ≤ R ^ (u * β) * Real.exp (Real.log 4 * (z / 2)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hA_plus_le) (Real.rpow_nonneg hR_pos.le _)
    _ = R ^ u * (2 / u) ^ u := hfinal_eq

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
