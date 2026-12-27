import Mathlib
import SelbergSieve.Impl.GreenTao.ChenCount.SiftedLower.SieveDensity.MertensFirst
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.Defs

noncomputable section

open scoped BigOperators Classical
open Real

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

abbrev vkTheta (N : ℕ) : ℝ := Selberg.SieveDensity.chebyshevTheta N

private lemma vkTheta_le (N : ℕ) : vkTheta N ≤ (N : ℝ) * Real.log 4 :=
  Selberg.SieveDensity.chebyshevTheta_le N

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
    have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
    have hn2 : 2 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
    rw [vkTheta_diff n hn2]
    by_cases hp : Nat.Prime n
    · simp [hp]
    · simp [hp]
  rw [← hleft, htel]

/-! ## Rankin's trick for the upper bound (Ford Lemma 2.3) -/

private noncomputable def gfun (β : ℝ) (x : ℝ) : ℝ := x ^ (-β) / Real.log x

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
  -- bound the factors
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

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
