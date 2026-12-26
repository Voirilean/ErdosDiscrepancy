import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Specs.LogAveragedElliott
import ErdosDiscrepancy.Impl.LogAveragedElliott.CMReduction.CMExt
import ErdosDiscrepancy.Impl.LogAveragedElliott.CMReduction.Factorization
import ErdosDiscrepancy.Impl.LogAveragedElliott.CMReduction.EulerBound
import ErdosDiscrepancy.Impl.LogAveragedElliott.CMReduction.LogMass

/-!
# Reduction to a completely multiplicative first function (Proposition 2.2, step 6)

Terence Tao, *The logarithmically averaged Chowla and Elliott conjectures for two-point
correlations*, `arXiv:1509.05422v4`, Proposition 2.2.

`mixed_reduction` deduces the correlation bound for `g₁` completely multiplicative and `g₂`
multiplicative from the completely multiplicative case, using `g₂ = cmExt g₂ * hFac g₂`.

`class_bound_local` is the change of variables `n = D m + r` of step 5 with the hypothesis
required only on the single window where it is used, since the bound for completely multiplicative
functions is only available at scales where the non-pretentiousness hypothesis is known.
-/

open scoped BigOperators

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.CMReduction.MixedReduction

open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Specs.LogAveragedElliott
open ErdosDiscrepancy.Impl.LogAveragedElliott.CMReduction.CMExt
open ErdosDiscrepancy.Impl.LogAveragedElliott.CMReduction.Factorization
open ErdosDiscrepancy.Impl.LogAveragedElliott.CMReduction.EulerBound
open ErdosDiscrepancy.Impl.LogAveragedElliott.CMReduction.LogMass
open ErdosDiscrepancy.Impl.VanDerCorput

/-- Theorem 1.3 of `arXiv:1509.05422` for `g₁` completely multiplicative and `g₂`
multiplicative, both `S¹`-valued. -/
def MixedStatement : Prop :=
  ∀ (a₁ a₂ : ℕ), 1 ≤ a₁ → 1 ≤ a₂ →
  ∀ (b₁ b₂ : ℤ), (a₁ : ℤ) * b₂ - (a₂ : ℤ) * b₁ ≠ 0 →
  ∀ (ε : ℝ), 0 < ε →
    ∃ A : ℝ, 1 < A ∧
      ∀ (x ω : ℝ), A ≤ ω → ω ≤ x →
      ∀ (g₁ g₂ : ℕ → ℂ),
        IsCompletelyMultiplicative g₁ → IsMultiplicative g₂ →
        (∀ n : ℕ, 1 ≤ n → ‖g₁ n‖ = 1) → (∀ n : ℕ, 1 ≤ n → ‖g₂ n‖ = 1) →
        (∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ A →
          ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ A * x →
            A ≤ pretentiousDist g₁ χ t x) →
        ‖∑ n ∈ Finset.Ioc ⌊x / ω⌋₊ ⌊x⌋₊,
            evalPos g₁ ((a₁ : ℤ) * (n : ℤ) + b₁) *
            evalPos g₂ ((a₂ : ℤ) * (n : ℤ) + b₂) / (n : ℂ)‖ ≤
          ε * Real.log ω

/-- The change of variables `n = D m + r` inside one residue class, with the hypothesis used only
on the window `(x / D / min ω (x / D), x / D]`. -/
theorem class_bound_local (g₁ g₂ : ℕ → ℂ) (hu₁ : ∀ n : ℕ, 1 ≤ n → ‖g₁ n‖ = 1)
    (hu₂ : ∀ n : ℕ, 1 ≤ n → ‖g₂ n‖ = 1) (Apre ε : ℝ) (hApre : 1 < Apre) (hε : 0 < ε)
    (D r : ℕ) (hrD : r < D) (x ω : ℝ) (hω : Apre ≤ ω) (hωx : ω ≤ x)
    (hlog : Real.log Apre ≤ ε * Real.log ω)
    (hyp : Apre ≤ x / D →
      ‖∑ m ∈ Finset.Ioc ⌊x / D / min ω (x / D)⌋₊ ⌊x / D⌋₊, g₁ m * g₂ m / (m : ℂ)‖ ≤
        ε * Real.log (min ω (x / D))) :
    ‖∑ n ∈ (Finset.Ioc ⌊x / ω⌋₊ ⌊x⌋₊).filter (fun n => n % D = r ∧ D ≤ n),
        g₁ (n / D) * g₂ (n / D) / (n : ℂ)‖ ≤ (1 / (D : ℝ)) * (ε * Real.log ω) + 8 := by
  have hD : 0 < D := lt_of_le_of_lt (Nat.zero_le r) hrD
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hrDR : (r : ℝ) < D := by exact_mod_cast hrD
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h1D : 1 / (D : ℝ) ≤ 1 := by
    rw [div_le_one hDR]
    exact hD1
  have hω1 : (1 : ℝ) < ω := lt_of_lt_of_le hApre hω
  have hω0 : (0 : ℝ) < ω := by linarith
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le hω0 hωx
  have hnorm : ∀ m : ℕ, 1 ≤ m → ‖g₁ m * g₂ m‖ = 1 := fun m hm => by
    rw [norm_mul, hu₁ m hm, hu₂ m hm, one_mul]
  -- reindexing by `m = n / D`
  obtain ⟨F, hF⟩ : ∃ s : Finset ℕ,
      s = (Finset.Ioc ⌊x / ω⌋₊ ⌊x⌋₊).filter (fun n => n % D = r ∧ D ≤ n) := ⟨_, rfl⟩
  rw [← hF]
  obtain ⟨I, hI⟩ : ∃ s : Finset ℕ, s = F.image (fun n => n / D) := ⟨_, rfl⟩
  have hFmem : ∀ n ∈ F, (x / ω < (n : ℝ) ∧ (n : ℝ) ≤ x) ∧ n % D = r ∧ D ≤ n := by
    intro n hn
    rw [hF, Finset.mem_filter, Finset.mem_Ioc, Nat.floor_lt (by positivity),
      Nat.le_floor_iff hx0.le] at hn
    exact hn
  have hdm : ∀ n ∈ F, D * (n / D) + r = n := by
    intro n hn
    have h1 := (hFmem n hn).2.1
    have h2 := Nat.div_add_mod n D
    omega
  have hsum : ∑ n ∈ F, g₁ (n / D) * g₂ (n / D) / (n : ℂ) =
      ∑ m ∈ I, g₁ m * g₂ m / ((D * m + r : ℕ) : ℂ) := by
    rw [hI, Finset.sum_image]
    · refine Finset.sum_congr rfl fun n hn => ?_
      rw [hdm n hn]
    · intro a ha b hb hab
      have hab' : a / D = b / D := hab
      rw [← hdm a ha, ← hdm b hb, hab']
  have hmemI : ∀ m ∈ I,
      1 ≤ m ∧ x / ω < (D : ℝ) * m + r ∧ (D : ℝ) * m + r ≤ x := by
    intro m hm
    rw [hI] at hm
    obtain ⟨n, hn, e⟩ := Finset.mem_image.mp hm
    have e' : n / D = m := e
    subst e'
    have hcast : (D : ℝ) * ((n / D : ℕ) : ℝ) + r = n := by exact_mod_cast hdm n hn
    refine ⟨Nat.div_pos (hFmem n hn).2.2 hD, ?_, ?_⟩
    · rw [hcast]
      exact (hFmem n hn).1.1
    · rw [hcast]
      exact (hFmem n hn).1.2
  have hIof : ∀ m : ℕ, 1 ≤ m → x / ω < (D : ℝ) * m + r → (D : ℝ) * m + r ≤ x → m ∈ I := by
    intro m hm h1 h2
    have hcast : ((D * m + r : ℕ) : ℝ) = (D : ℝ) * m + r := by push_cast; rfl
    rw [hI, Finset.mem_image]
    refine ⟨D * m + r, ?_, ?_⟩
    · rw [hF, Finset.mem_filter, Finset.mem_Ioc, Nat.floor_lt (by positivity),
        Nat.le_floor_iff hx0.le, hcast]
      refine ⟨⟨h1, h2⟩, ?_, ?_⟩
      · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrD]
      · have h3 : D * 1 ≤ D * m := Nat.mul_le_mul_left D hm
        omega
    · show (D * m + r) / D = m
      rw [Nat.mul_add_div hD, Nat.div_eq_of_lt hrD, add_zero]
  -- the comparison window for `m`
  obtain ⟨J, hJ⟩ : ∃ s : Finset ℕ, s = Finset.Ioc ⌊x / (D * ω)⌋₊ ⌊x / D⌋₊ := ⟨_, rfl⟩
  have hmemJ : ∀ m : ℕ, m ∈ J ↔ x / (D * ω) < m ∧ (m : ℝ) ≤ x / D := by
    intro m
    rw [hJ, Finset.mem_Ioc, Nat.floor_lt (by positivity), Nat.le_floor_iff (by positivity)]
  obtain ⟨u, hu⟩ : ∃ f : ℕ → ℂ, f = fun m => g₁ m * g₂ m / ((D * m + r : ℕ) : ℂ) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ f : ℕ → ℂ, f = fun m => g₁ m * g₂ m / ((D * m : ℕ) : ℂ) := ⟨_, rfl⟩
  rw [hsum, show (∑ m ∈ I, g₁ m * g₂ m / ((D * m + r : ℕ) : ℂ)) = ∑ m ∈ I, u m by rw [hu]]
  have hunorm : ∀ m ∈ I, ‖u m‖ ≤ (1 / (D : ℝ)) * (1 / (m : ℝ)) := by
    intro m hm
    have h1 := (hmemI m hm).1
    have hmR : (0 : ℝ) < m := by exact_mod_cast h1
    have e : ‖u m‖ = 1 / ((D : ℝ) * m + r) := by
      simp only [hu]
      rw [norm_div, hnorm m h1, Complex.norm_natCast]
      push_cast
      rfl
    rw [e, one_div_mul_one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  by_cases hcase : Apre ≤ x / D
  swap
  · -- the window for `m` is too short: bound everything trivially
    have hsub : I ⊆ Finset.Icc 1 ⌊Apre⌋₊ := by
      intro m hm
      obtain ⟨h1, -, h3⟩ := hmemI m hm
      refine Finset.mem_Icc.mpr ⟨h1, Nat.le_floor ?_⟩
      have h4 : (m : ℝ) ≤ x / D := by
        rw [le_div_iff₀ hDR]
        linarith
      push_neg at hcase
      linarith
    have hfloor : (0 : ℝ) < (⌊Apre⌋₊ : ℝ) := by
      exact_mod_cast Nat.floor_pos.mpr hApre.le
    have hharm : ∑ m ∈ Finset.Icc 1 ⌊Apre⌋₊, (1 : ℝ) / (m : ℝ) ≤ 1 + Real.log Apre := by
      have h1 : ∑ m ∈ Finset.Icc 1 ⌊Apre⌋₊, (1 : ℝ) / (m : ℝ) ≤
          1 + Real.log (⌊Apre⌋₊ : ℝ) := sum_inv_le_one_add_log _
      have h2 : Real.log (⌊Apre⌋₊ : ℝ) ≤ Real.log Apre :=
        Real.log_le_log hfloor (Nat.floor_le (by linarith))
      linarith
    calc ‖∑ m ∈ I, u m‖
        ≤ ∑ m ∈ I, (1 / (D : ℝ)) * (1 / (m : ℝ)) := norm_sum_le_of_le I hunorm
      _ = (1 / (D : ℝ)) * ∑ m ∈ I, 1 / (m : ℝ) := by rw [Finset.mul_sum]
      _ ≤ (1 / (D : ℝ)) * ∑ m ∈ Finset.Icc 1 ⌊Apre⌋₊, 1 / (m : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity))
            (by positivity)
      _ ≤ (1 / (D : ℝ)) * (1 + ε * Real.log ω) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 1 / (D : ℝ) + (1 / (D : ℝ)) * (ε * Real.log ω) := by ring
      _ ≤ (1 / (D : ℝ)) * (ε * Real.log ω) + 8 := by linarith
  -- main case: apply the hypothesis at scale `x / D`
  have hS : ‖∑ m ∈ J, g₁ m * g₂ m / (m : ℂ)‖ ≤ ε * Real.log ω + 1 := by
    have hmin : Apre ≤ min ω (x / D) := le_min hω hcase
    have h := hyp hcase
    have hlog' : ε * Real.log (min ω (x / D)) ≤ ε * Real.log ω :=
      mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (min_le_left _ _)) hε.le
    rcases le_or_lt ω (x / D) with hc | hc
    · rw [min_eq_left hc, div_div, ← hJ] at h
      rw [min_eq_left hc] at hlog'
      linarith
    · have hxD : (0 : ℝ) < x / D := by positivity
      rw [min_eq_right hc.le] at h hlog'
      rw [div_self hxD.ne', Nat.floor_one] at h
      have hN : 1 ≤ ⌊x / D⌋₊ := by
        refine Nat.le_floor ?_
        rw [Nat.cast_one]
        linarith
      have h0 : ⌊x / (D * ω)⌋₊ = 0 := by
        rw [Nat.floor_eq_zero, div_lt_one (by positivity)]
        rw [div_lt_iff₀ hDR] at hc
        linarith
      have h01 : Finset.Ioc 0 1 = {1} := by decide
      rw [hJ, h0, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le 1) hN, h01, Finset.sum_singleton]
      refine le_trans (norm_add_le _ _) ?_
      have h1 : ‖g₁ 1 * g₂ 1 / ((1 : ℕ) : ℂ)‖ = 1 := by
        rw [Nat.cast_one, div_one, hnorm 1 le_rfl]
      linarith
  have hvS : ‖∑ m ∈ J, v m‖ ≤ (1 / (D : ℝ)) * (ε * Real.log ω + 1) := by
    have e : ∑ m ∈ J, v m = (∑ m ∈ J, g₁ m * g₂ m / (m : ℂ)) / (D : ℂ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [hv]
      rw [Nat.cast_mul, div_div, mul_comm (D : ℂ)]
    rw [e, norm_div, Complex.norm_natCast, one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hS hDR.le
  -- the two index sets differ by at most one element at each end
  have hc1 : (I \ J).card ≤ 1 := by
    have key : ∀ k ∈ I, k ∉ J → x / ω - r < (D : ℝ) * k ∧ (D : ℝ) * k ≤ x / ω := by
      intro k hk hkJ
      obtain ⟨-, h2, h3⟩ := hmemI k hk
      refine ⟨by linarith, ?_⟩
      by_contra hcon
      push_neg at hcon
      apply hkJ
      rw [hmemJ]
      refine ⟨?_, ?_⟩
      · rw [div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ hω0] at hcon
        have e : (k : ℝ) * ((D : ℝ) * ω) = (D : ℝ) * k * ω := by ring
        rw [e]
        exact hcon
      · rw [le_div_iff₀ hDR]
        linarith
    refine Finset.card_le_one.mpr fun m hm m' hm' => ?_
    rw [Finset.mem_sdiff] at hm hm'
    have k1 := key m hm.1 hm.2
    have k2 := key m' hm'.1 hm'.2
    have l1 : (D : ℝ) * m < D * ((m' : ℝ) + 1) := by
      rw [mul_add, mul_one]
      linarith [k1.2, k2.1]
    have l2 : (D : ℝ) * m' < D * ((m : ℝ) + 1) := by
      rw [mul_add, mul_one]
      linarith [k2.2, k1.1]
    have n1 : m < m' + 1 := by exact_mod_cast lt_of_mul_lt_mul_left l1 hDR.le
    have n2 : m' < m + 1 := by exact_mod_cast lt_of_mul_lt_mul_left l2 hDR.le
    omega
  have hc2 : (J \ I).card ≤ 1 := by
    have key : ∀ k ∈ J, k ∉ I → 1 ≤ k ∧ x - r < (D : ℝ) * k ∧ (D : ℝ) * k ≤ x := by
      intro k hk hkI
      obtain ⟨h1, h2⟩ := (hmemJ k).mp hk
      have hk1 : 0 < k := by
        exact_mod_cast lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ x / (D * ω)) h1
      rw [div_lt_iff₀ (by positivity)] at h1
      rw [le_div_iff₀ hDR] at h2
      refine ⟨hk1, ?_, by linarith⟩
      by_contra hcon
      push_neg at hcon
      refine hkI (hIof k hk1 ?_ (by linarith))
      rw [div_lt_iff₀ hω0]
      have e : ((D : ℝ) * k + r) * ω = (k : ℝ) * ((D : ℝ) * ω) + r * ω := by ring
      have hrω : (0 : ℝ) ≤ r * ω := mul_nonneg hr0 hω0.le
      rw [e]
      linarith
    refine Finset.card_le_one.mpr fun m hm m' hm' => ?_
    rw [Finset.mem_sdiff] at hm hm'
    have k1 := key m hm.1 hm.2
    have k2 := key m' hm'.1 hm'.2
    have l1 : (D : ℝ) * m < D * ((m' : ℝ) + 1) := by
      rw [mul_add, mul_one]
      linarith [k1.2.2, k2.2.1]
    have l2 : (D : ℝ) * m' < D * ((m : ℝ) + 1) := by
      rw [mul_add, mul_one]
      linarith [k2.2.2, k1.2.1]
    have n1 : m < m' + 1 := by exact_mod_cast lt_of_mul_lt_mul_left l1 hDR.le
    have n2 : m' < m + 1 := by exact_mod_cast lt_of_mul_lt_mul_left l2 hDR.le
    omega
  -- term bounds
  have huD : ∀ m ∈ I, ‖u m‖ ≤ 1 / (D : ℝ) := by
    intro m hm
    refine le_trans (hunorm m hm) ?_
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (hmemI m hm).1
    have h2 : 1 / (m : ℝ) ≤ 1 := by
      rw [div_le_one (by linarith)]
      exact hm1
    exact mul_le_of_le_one_right (by positivity) h2
  have hJ1 : ∀ m ∈ J, 1 ≤ m := by
    intro m hm
    have h1 := ((hmemJ m).mp hm).1
    have h0 : 0 < m := by
      exact_mod_cast lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ x / (D * ω)) h1
    exact h0
  have hvD : ∀ m ∈ J, ‖v m‖ ≤ 1 / (D : ℝ) := by
    intro m hm
    have h1 := hJ1 m hm
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast h1
    simp only [hv]
    rw [norm_div, hnorm m h1, Complex.norm_natCast, Nat.cast_mul]
    exact one_div_le_one_div_of_le hDR (le_mul_of_one_le_right hDR.le hm1)
  have huv : ∀ m : ℕ, 1 ≤ m → ‖u m - v m‖ ≤ (1 / (D : ℝ)) * ((m : ℝ) ^ 2)⁻¹ := by
    intro m h1
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast h1
    have hm0 : (0 : ℝ) < m := by linarith
    have hP : (0 : ℝ) < (D : ℝ) * m := mul_pos hDR hm0
    have hQ : (0 : ℝ) < (D : ℝ) * m + r := by linarith
    have e : u m - v m = (g₁ m * g₂ m) *
        (((((D : ℝ) * m + r)⁻¹ - ((D : ℝ) * m)⁻¹ : ℝ)) : ℂ) := by
      simp only [hu, hv]
      push_cast
      ring
    rw [e, norm_mul, hnorm m h1, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (inv_anti₀ hP (by linarith)))]
    rw [inv_sub_inv hP.ne' hQ.ne', show (D : ℝ) * m + r - D * m = r by ring]
    have e2 : (1 / (D : ℝ)) * ((m : ℝ) ^ 2)⁻¹ = 1 / ((D : ℝ) * m ^ 2) := by
      rw [one_div, ← mul_inv, one_div]
    rw [e2, div_le_div_iff₀ (mul_pos hP hQ) (by positivity), one_mul]
    have h3 : (0 : ℝ) ≤ ((D : ℝ) - r) * ((D : ℝ) * m ^ 2) :=
      mul_nonneg (by linarith) (by positivity)
    have h4 : (0 : ℝ) ≤ (D : ℝ) * m * r := mul_nonneg hP.le hr0
    nlinarith [h3, h4]
  have hs0 : ‖∑ m ∈ I ∩ J, (u m - v m)‖ ≤ (1 / (D : ℝ)) * 2 := by
    refine le_trans (norm_sum_le_of_le _ (fun m hm =>
      huv m (hmemI m (Finset.mem_inter.mp hm).1).1)) ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsub : I ∩ J ⊆ Finset.Ioo 0 (⌊x / D⌋₊ + 1) := by
      intro m hm
      rw [Finset.mem_inter] at hm
      have h1 := (hmemI m hm.1).1
      have h2 := ((hmemJ m).mp hm.2).2
      have h3 : m ≤ ⌊x / D⌋₊ := Nat.le_floor h2
      rw [Finset.mem_Ioo]
      omega
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun i _ _ => by positivity)) ?_
    refine le_trans (sum_Ioo_inv_sq_le 0 _) ?_
    norm_num
  have hs1 : ‖∑ m ∈ I \ J, u m‖ ≤ 1 / (D : ℝ) := by
    refine le_trans (norm_sum_le_of_le _ (fun m hm => huD m (Finset.mem_sdiff.mp hm).1)) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast hc1)
  have hs2 : ‖∑ m ∈ J \ I, v m‖ ≤ 1 / (D : ℝ) := by
    refine le_trans (norm_sum_le_of_le _ (fun m hm => hvD m (Finset.mem_sdiff.mp hm).1)) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast hc2)
  have hdec : ∑ m ∈ I, u m = ∑ m ∈ J, v m +
      (∑ m ∈ I ∩ J, (u m - v m) + ∑ m ∈ I \ J, u m - ∑ m ∈ J \ I, v m) := by
    rw [← Finset.sum_inter_add_sum_diff I J u, ← Finset.sum_inter_add_sum_diff J I v,
      Finset.inter_comm J I, Finset.sum_sub_distrib]
    ring
  have htri : ‖∑ m ∈ I ∩ J, (u m - v m) + ∑ m ∈ I \ J, u m - ∑ m ∈ J \ I, v m‖ ≤
      (1 / (D : ℝ)) * 2 + 1 / (D : ℝ) + 1 / (D : ℝ) :=
    le_trans (norm_sub_le _ _) (add_le_add (le_trans (norm_add_le _ _) (add_le_add hs0 hs1)) hs2)
  rw [hdec]
  refine le_trans (norm_add_le _ _) ?_
  have e : (1 / (D : ℝ)) * (ε * Real.log ω + 1) =
      (1 / (D : ℝ)) * (ε * Real.log ω) + 1 / (D : ℝ) := by ring
  linarith

/-- The completely multiplicative bound for a fixed pair of linear forms at scale `A`. -/
def BoundAt (a₁ a₂ : ℕ) (b₁ b₂ : ℤ) (ε A : ℝ) : Prop :=
  ∀ (x ω : ℝ), A ≤ ω → ω ≤ x →
  ∀ (g₁ g₂ : ℕ → ℂ),
    IsCompletelyMultiplicative g₁ → IsCompletelyMultiplicative g₂ →
    (∀ n : ℕ, 1 ≤ n → ‖g₁ n‖ = 1) → (∀ n : ℕ, 1 ≤ n → ‖g₂ n‖ = 1) →
    (∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ A →
      ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ A * x →
        A ≤ pretentiousDist g₁ χ t x) →
    ‖∑ n ∈ Finset.Ioc ⌊x / ω⌋₊ ⌊x⌋₊,
        evalPos g₁ ((a₁ : ℤ) * (n : ℤ) + b₁) *
        evalPos g₂ ((a₂ : ℤ) * (n : ℤ) + b₂) / (n : ℂ)‖ ≤
      ε * Real.log ω

theorem BoundAt.mono {a₁ a₂ : ℕ} {b₁ b₂ : ℤ} {ε A A' : ℝ} (hA : 0 < A) (h : A ≤ A')
    (H : BoundAt a₁ a₂ b₁ b₂ ε A) : BoundAt a₁ a₂ b₁ b₂ ε A' := by
  intro x ω h1 h2 g₁ g₂ c1 c2 u1 u2 np
  refine H x ω (h.trans h1) h2 g₁ g₂ c1 c2 u1 u2 (fun q _ hq χ t ht => ?_)
  have hx : 0 ≤ x := by linarith
  exact h.trans (np q (hq.trans h) χ t (ht.trans (mul_le_mul_of_nonneg_right h hx)))

theorem exists_uniform {ι : Type*} (S : Finset ι) (P : ι → ℝ → Prop)
    (mono : ∀ i (A A' : ℝ), 0 < A → A ≤ A' → P i A → P i A')
    (h : ∀ i ∈ S, ∃ A : ℝ, 1 < A ∧ P i A) : ∃ A : ℝ, 1 < A ∧ ∀ i ∈ S, P i A := by
  classical
  induction S using Finset.induction with
  | empty => exact ⟨2, by norm_num, fun i hi => absurd hi (Finset.not_mem_empty i)⟩
  | @insert a s _ ih =>
    obtain ⟨A, hA, hs⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    obtain ⟨B, hB, ha⟩ := h a (Finset.mem_insert_self a s)
    refine ⟨max A B, lt_of_lt_of_le hA (le_max_left _ _), fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact mono _ B _ (by linarith) (le_max_right _ _) ha
    · exact mono _ A _ (by linarith) (le_max_left _ _) (hs i hi)

theorem norm_evalPos_le (g : ℕ → ℂ) (hu : ∀ n : ℕ, 1 ≤ n → ‖g n‖ = 1) (k : ℤ) :
    ‖evalPos g k‖ ≤ 1 := by
  unfold evalPos
  split_ifs with h
  · exact (hu _ (by omega)).le
  · simp

/-- A sequence evaluated along a linear form, completed by `1` at non-positive arguments. -/
def linSeq (g : ℕ → ℂ) (a : ℕ) (b : ℤ) (m : ℕ) : ℂ :=
  if 0 < (a : ℤ) * (m : ℤ) + b then g ((a : ℤ) * (m : ℤ) + b).toNat else 1

theorem norm_linSeq (g : ℕ → ℂ) (hu : ∀ n : ℕ, 1 ≤ n → ‖g n‖ = 1) (a : ℕ) (b : ℤ) (m : ℕ) :
    ‖linSeq g a b m‖ = 1 := by
  unfold linSeq
  split_ifs with h
  · exact hu _ (by omega)
  · simp

theorem linSeq_eq {g : ℕ → ℂ} {a : ℕ} {b : ℤ} {m : ℕ} (h : 0 < (a : ℤ) * (m : ℤ) + b) :
    linSeq g a b m = evalPos g ((a : ℤ) * (m : ℤ) + b) := by
  unfold linSeq evalPos
  rw [if_pos h, if_pos h]

/-- Two sums of terms of size at most `1` which agree beyond `B` differ by at most `B`. -/
theorem sum_diff_le (s : Finset ℕ) (B : ℕ) (f f' : ℕ → ℂ) (hs : ∀ n ∈ s, 1 ≤ n)
    (heq : ∀ n ∈ s, B < n → f n = f' n) (hb : ∀ n ∈ s, ‖f n - f' n‖ ≤ 1) :
    ‖∑ n ∈ s, f n - ∑ n ∈ s, f' n‖ ≤ B := by
  rw [← Finset.sum_sub_distrib]
  have h1 : ∀ n ∈ s, ‖f n - f' n‖ ≤ if n ≤ B then (1 : ℝ) else 0 := by
    intro n hn
    split_ifs with h
    · exact hb n hn
    · rw [heq n hn (by omega), sub_self, norm_zero]
  refine (norm_sum_le_of_le s h1).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h2 : s.filter (fun n => n ≤ B) ⊆ Finset.Icc 1 B := by
    intro n hn
    rw [Finset.mem_filter] at hn
    exact Finset.mem_Icc.mpr ⟨hs n hn.1, hn.2⟩
  have h3 := Finset.card_le_card h2
  rw [Nat.card_Icc] at h3
  exact_mod_cast (by omega : (s.filter (fun n => n ≤ B)).card ≤ B)

/-- The divisor expansion of `evalPos g` given by `g = cmExt g * hFac g`. -/
theorem evalPos_expand (g : ℕ → ℂ) (k : ℤ) (M : ℕ) (hM : k ≤ M) :
    evalPos g k = ∑ d ∈ Finset.Icc 1 M, hFac g d *
      (if 0 < k ∧ (d : ℤ) ∣ k then cmExt g (k / d).toNat else 0) := by
  by_cases hk : 0 < k
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n := ⟨k.toNat, (Int.toNat_of_nonneg hk.le).symm⟩
    have hn : 1 ≤ n := by omega
    have hnM : n ≤ M := by exact_mod_cast hM
    have hdiv : n.divisors = (Finset.Icc 1 M).filter (fun d => d ∣ n) := by
      ext d
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨h, -⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos h (by omega), (Nat.le_of_dvd (by omega) h).trans hnM⟩, h⟩
      · rintro ⟨-, h⟩
        exact ⟨h, by omega⟩
    have hswap : ∑ d ∈ n.divisors, cmExt g d * hFac g (n / d) =
        ∑ d ∈ n.divisors, hFac g d * cmExt g (n / d) := by
      rw [← Nat.sum_div_divisors n (fun d => cmExt g d * hFac g (n / d))]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) (by omega), mul_comm]
    rw [evalPos_natCast g hn, fac_conv g n hn, hswap, hdiv, Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hiff : ((d : ℤ) ∣ (n : ℤ)) ↔ d ∣ n := Int.natCast_dvd_natCast
    have hquot : ((n : ℤ) / (d : ℤ)).toNat = n / d := by
      rw [← Int.ofNat_ediv, Int.toNat_ofNat]
    simp only [hiff, hk, true_and, hquot]
    split_ifs
    · rfl
    · rw [mul_zero]
  · simp [evalPos, hk]

/-- The completely multiplicative part of the divisor expansion along `a n + b`. -/
def part (g : ℕ → ℂ) (a : ℕ) (b : ℤ) (d n : ℕ) : ℂ :=
  if 0 < (a : ℤ) * (n : ℤ) + b ∧ (d : ℤ) ∣ (a : ℤ) * (n : ℤ) + b
  then cmExt g (((a : ℤ) * (n : ℤ) + b) / d).toNat else 0

theorem norm_part_le (g : ℕ → ℂ) (hu : ∀ n : ℕ, 1 ≤ n → ‖g n‖ = 1) (a : ℕ) (b : ℤ)
    (d n : ℕ) (hd : 1 ≤ d) :
    ‖part g a b d n‖ ≤
      if 0 < (a : ℤ) * (n : ℤ) + b ∧ (d : ℤ) ∣ (a : ℤ) * (n : ℤ) + b then 1 else 0 := by
  unfold part
  split_ifs with h
  · obtain ⟨c, hc⟩ := h.2
    have hdz : (0 : ℤ) < d := by exact_mod_cast hd
    have hcpos : 0 < c := pos_of_mul_pos_right (hc ▸ h.1) hdz.le
    rw [hc, Int.mul_ediv_cancel_left _ hdz.ne']
    exact (cmExt_norm g hu _ (by omega)).le
  · simp

set_option maxHeartbeats 1000000 in
/-- Bound for the part of the correlation carried by a small divisor `d`. -/
theorem small_divisor_bound (g₁ g₂ : ℕ → ℂ) (hu₁ : ∀ n : ℕ, 1 ≤ n → ‖g₁ n‖ = 1)
    (hu₂ : ∀ n : ℕ, 1 ≤ n → ‖g₂ n‖ = 1) (a₁ a₂ : ℕ) (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂)
    (b₁ b₂ : ℤ) (d : ℕ) (hd : 1 ≤ d) (Apre ε x ω : ℝ) (hApre : 1 < Apre) (hε : 0 < ε)
    (hω : Apre ≤ ω) (hωx : ω ≤ x) (hlog : Real.log Apre ≤ ε * Real.log ω)
    (hB : ∀ y : ℝ, Apre ≤ y → ((b₁.natAbs + b₂.natAbs : ℕ) : ℝ) ≤ ε / 2 * Real.log y)
    (hyp : ∀ r : ℕ, r < d → (d : ℤ) ∣ (a₂ : ℤ) * (r : ℤ) + b₂ → Apre ≤ x / d →
      ‖∑ m ∈ Finset.Ioc ⌊x / d / min ω (x / d)⌋₊ ⌊x / d⌋₊,
          evalPos g₁ (((a₁ * d : ℕ) : ℤ) * (m : ℤ) + ((a₁ : ℤ) * (r : ℤ) + b₁)) *
          evalPos (cmExt g₂) ((a₂ : ℤ) * (m : ℤ) + ((a₂ : ℤ) * (r : ℤ) + b₂) / d) / (m : ℂ)‖ ≤
        ε / 2 * Real.log (min ω (x / d))) :
    ‖∑ n ∈ Finset.Ioc ⌊x / ω⌋₊ ⌊x⌋₊,
        evalPos g₁ ((a₁ : ℤ) * (n : ℤ) + b₁) * part g₂ a₂ b₂ d n / (n : ℂ)‖ ≤
      (a₂ : ℝ) * ((1 / (d : ℝ)) * (ε * Real.log ω) + 9 + ((b₁.natAbs + b₂.natAbs : ℕ) : ℝ)) := by
  set B : ℕ := b₁.natAbs + b₂.natAbs with hBdef
  have hdz : (0 : ℤ) < d := by exact_mod_cast hd
  have hω1 : 1 < ω := lt_of_lt_of_le hApre hω
  have hx0 : 0 < x := by linarith
  have h1xω : 1 ≤ x / ω := (one_le_div (by linarith)).mpr hωx
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℂ, t = fun n : ℕ =>
      evalPos g₁ ((a₁ : ℤ) * (n : ℤ) + b₁) * part g₂ a₂ b₂ d n / (n : ℂ) := ⟨_, rfl⟩
  have htn : ∀ n : ℕ, evalPos g₁ ((a₁ : ℤ) * (n : ℤ) + b₁) * part g₂ a₂ b₂ d n / (n : ℂ) = t n :=
    fun n => by rw [ht]
  simp only [htn]
  obtain ⟨I, hI⟩ : ∃ s : Finset ℕ, s = Finset.Ioc ⌊x / ω⌋₊ ⌊x⌋₊ := ⟨_, rfl⟩
  rw [← hI]
  have hI1 : ∀ n ∈ I, 1 ≤ n := by
    intro n hn
    rw [hI, Finset.mem_Ioc] at hn
    have : 1 ≤ ⌊x / ω⌋₊ := Nat.le_floor (by rw [Nat.cast_one]; exact h1xω)
    omega
  have ht1 : ∀ n, 1 ≤ n → ‖t n‖ ≤ 1 := by
    intro n hn
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h2 : ‖part g₂ a₂ b₂ d n‖ ≤ 1 :=
      (norm_part_le g₂ hu₂ a₂ b₂ d n hd).trans (by split_ifs <;> norm_num)
    rw [← htn, norm_div, norm_mul, Complex.norm_natCast, div_le_one (by linarith)]
    exact (mul_le_one₀ (norm_evalPos_le g₁ hu₁ _) (norm_nonneg _) h2).trans hnR
  obtain ⟨R, hR⟩ : ∃ s : Finset ℕ,
      s = (Finset.range d).filter (fun r : ℕ => (d : ℤ) ∣ (a₂ : ℤ) * (r : ℤ) + b₂) := ⟨_, rfl⟩
  have hRcard : R.card ≤ a₂ := by
    rw [hR]
    exact class_count a₂ d ha₂ hd b₂
  have hsplit : ∑ n ∈ I, t n = ∑ r ∈ R, ∑ n ∈ I.filter (fun n => n % d = r), t n := by
    have h1 : ∑ n ∈ I, t n = ∑ n ∈ I.filter (fun n => n % d ∈ R), t n := by
      rw [Finset.sum_filter_of_ne]
      intro n _ hn
      have hpart : part g₂ a₂ b₂ d n ≠ 0 := by
        intro h0
        apply hn
        rw [← htn, h0, mul_zero, zero_div]
      have hdvd : (d : ℤ) ∣ (a₂ : ℤ) * (n : ℤ) + b₂ := by
        by_contra h
        exact hpart (if_neg (fun hc => h hc.2))
      rw [hR, Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.mod_lt _ (by omega), ?_⟩
      have e : (a₂ : ℤ) * (n : ℤ) + b₂ =
          (d : ℤ) * ((a₂ : ℤ) * ((n / d : ℕ) : ℤ)) + ((a₂ : ℤ) * ((n % d : ℕ) : ℤ) + b₂) := by
        have h2 : ((d : ℤ) * ((n / d : ℕ) : ℤ) + ((n % d : ℕ) : ℤ)) = n := by
          exact_mod_cast Nat.div_add_mod n d
        linear_combination -(a₂ : ℤ) * h2
      rw [e] at hdvd
      exact (Int.dvd_add_right (dvd_mul_right _ _)).mp hdvd
    rw [h1, ← Finset.sum_fiberwise_of_maps_to (s := I.filter (fun n => n % d ∈ R)) (t := R)
      (g := fun n => n % d) (fun n hn => (Finset.mem_filter.mp hn).2)]
    refine Finset.sum_congr rfl fun r hr => Finset.sum_congr ?_ fun _ _ => rfl
    ext n
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hn, -⟩, e⟩
      exact ⟨hn, e⟩
    · rintro ⟨hn, e⟩
      exact ⟨⟨hn, by rw [e]; exact hr⟩, e⟩
  have hclass : ∀ r ∈ R, ‖∑ n ∈ I.filter (fun n => n % d = r), t n‖ ≤
      (1 / (d : ℝ)) * (ε * Real.log ω) + 9 + B := by
    intro r hr
    rw [hR, Finset.mem_filter, Finset.mem_range] at hr
    obtain ⟨hrd, hdvd⟩ := hr
    obtain ⟨c, hc⟩ := hdvd
    have hquot : ((a₂ : ℤ) * (r : ℤ) + b₂) / d = c := by
      rw [hc, Int.mul_ediv_cancel_left _ hdz.ne']
    rw [← Finset.sum_filter_add_sum_filter_not (I.filter (fun n => n % d = r)) (fun n => d ≤ n),
      Finset.filter_filter, Finset.filter_filter]
    have hsmall : ‖∑ n ∈ I.filter (fun n => n % d = r ∧ ¬ d ≤ n), t n‖ ≤ 1 := by
      have hsub : I.filter (fun n => n % d = r ∧ ¬ d ≤ n) ⊆ {r} := by
        intro n hn
        rw [Finset.mem_filter] at hn
        rw [Finset.mem_singleton, ← hn.2.1, Nat.mod_eq_of_lt (by omega)]
      refine (norm_sum_le_of_le _ (fun n hn =>
        ht1 n (hI1 n (Finset.mem_filter.mp hn).1))).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_singleton r).le
    obtain ⟨h₁, hh₁⟩ : ∃ f : ℕ → ℂ, f = linSeq g₁ (a₁ * d) ((a₁ : ℤ) * (r : ℤ) + b₁) :=
      ⟨_, rfl⟩
    obtain ⟨h₂, hh₂⟩ : ∃ f : ℕ → ℂ, f = linSeq (cmExt g₂) a₂ c := ⟨_, rfl⟩
    have hh₁u : ∀ m : ℕ, 1 ≤ m → ‖h₁ m‖ = 1 := fun m _ => by
      rw [hh₁]
      exact norm_linSeq g₁ hu₁ _ _ _
    have hh₂u : ∀ m : ℕ, 1 ≤ m → ‖h₂ m‖ = 1 := fun m _ => by
      rw [hh₂]
      exact norm_linSeq _ (cmExt_norm g₂ hu₂) _ _ _
    have hpos₁ : ∀ k : ℕ, B < d * k + r →
        0 < ((a₁ * d : ℕ) : ℤ) * (k : ℤ) + ((a₁ : ℤ) * (r : ℤ) + b₁) := by
      intro k hk
      have h3 : ((d * k + r : ℕ) : ℤ) ≤ (a₁ : ℤ) * ((d * k + r : ℕ) : ℤ) :=
        le_mul_of_one_le_left (by positivity) (by exact_mod_cast ha₁)
      have h4 : ((a₁ * d : ℕ) : ℤ) * (k : ℤ) + ((a₁ : ℤ) * (r : ℤ) + b₁) =
          (a₁ : ℤ) * ((d * k + r : ℕ) : ℤ) + b₁ := by
        push_cast
        ring
      rw [h4]
      omega
    have hpos₂ : ∀ k : ℕ, B < d * k + r → 0 < (a₂ : ℤ) * (k : ℤ) + c := by
      intro k hk
      have h3 : ((d * k + r : ℕ) : ℤ) ≤ (a₂ : ℤ) * ((d * k + r : ℕ) : ℤ) :=
        le_mul_of_one_le_left (by positivity) (by exact_mod_cast ha₂)
      have h4 : (d : ℤ) * ((a₂ : ℤ) * (k : ℤ) + c) = (a₂ : ℤ) * ((d * k + r : ℕ) : ℤ) + b₂ := by
        push_cast
        linear_combination -hc
      have h5 : 0 < (d : ℤ) * ((a₂ : ℤ) * (k : ℤ) + c) := by
        rw [h4]
        omega
      exact pos_of_mul_pos_right h5 hdz.le
    have hle : ∀ k : ℕ, k ≤ d * k + r := fun k =>
      (Nat.le_mul_of_pos_left k (by omega)).trans (Nat.le_add_right _ _)
    have hmain : ‖∑ n ∈ I.filter (fun n => n % d = r ∧ d ≤ n), t n‖ ≤
        (1 / (d : ℝ)) * (ε * Real.log ω) + 8 + B := by
      have hbound : ‖∑ n ∈ I.filter (fun n => n % d = r ∧ d ≤ n),
          h₁ (n / d) * h₂ (n / d) / (n : ℂ)‖ ≤ (1 / (d : ℝ)) * (ε * Real.log ω) + 8 := by
        rw [hI]
        refine class_bound_local h₁ h₂ hh₁u hh₂u Apre ε hApre hε d r hrd x ω hω hωx hlog
          (fun hcase => ?_)
        have hω' : Apre ≤ min ω (x / d) := le_min hω hcase
        have H := hyp r hrd ⟨c, hc⟩ hcase
        rw [hquot] at H
        obtain ⟨J, hJ⟩ : ∃ s : Finset ℕ,
            s = Finset.Ioc ⌊x / d / min ω (x / d)⌋₊ ⌊x / d⌋₊ := ⟨_, rfl⟩
        rw [← hJ] at H ⊢
        have hJ1 : ∀ m ∈ J, 1 ≤ m := by
          intro m hm
          rw [hJ, Finset.mem_Ioc] at hm
          omega
        have hdiff := sum_diff_le J B (fun m => h₁ m * h₂ m / (m : ℂ))
          (fun m => evalPos g₁ (((a₁ * d : ℕ) : ℤ) * (m : ℤ) + ((a₁ : ℤ) * (r : ℤ) + b₁)) *
            evalPos (cmExt g₂) ((a₂ : ℤ) * (m : ℤ) + c) / (m : ℂ)) hJ1
          (fun m _ hm => by
            have hm' : B < d * m + r := lt_of_lt_of_le hm (hle m)
            simp only [hh₁, hh₂]
            rw [linSeq_eq (hpos₁ m hm'), linSeq_eq (hpos₂ m hm')])
          (fun m hm => by
            have hm1 := hJ1 m hm
            have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
            by_cases h : 0 < ((a₁ * d : ℕ) : ℤ) * (m : ℤ) + ((a₁ : ℤ) * (r : ℤ) + b₁) ∧
                0 < (a₂ : ℤ) * (m : ℤ) + c
            · simp only [hh₁, hh₂]
              rw [linSeq_eq h.1, linSeq_eq h.2, sub_self, norm_zero]
              exact zero_le_one
            · dsimp only
              have h0 : evalPos g₁ (((a₁ * d : ℕ) : ℤ) * (m : ℤ) + ((a₁ : ℤ) * (r : ℤ) + b₁)) *
                  evalPos (cmExt g₂) ((a₂ : ℤ) * (m : ℤ) + c) = 0 := by
                rcases not_and_or.mp h with h | h
                · rw [show evalPos g₁ _ = 0 from if_neg h, zero_mul]
                · rw [show evalPos (cmExt g₂) _ = 0 from if_neg h, mul_zero]
              rw [h0, zero_div, sub_zero, norm_div, norm_mul, hh₁u m hm1, hh₂u m hm1,
                Complex.norm_natCast, one_mul, div_le_one (by linarith)]
              exact hmR)
        have h6 := norm_le_norm_add_norm_sub'
          (∑ m ∈ J, h₁ m * h₂ m / (m : ℂ))
          (∑ m ∈ J, evalPos g₁ (((a₁ * d : ℕ) : ℤ) * (m : ℤ) + ((a₁ : ℤ) * (r : ℤ) + b₁)) *
            evalPos (cmExt g₂) ((a₂ : ℤ) * (m : ℤ) + c) / (m : ℂ))
        have h7 := hB _ hω'
        linarith
      have hdiff := sum_diff_le (I.filter (fun n => n % d = r ∧ d ≤ n)) B
        t (fun n => h₁ (n / d) * h₂ (n / d) / (n : ℂ))
        (fun n hn => hI1 n (Finset.mem_filter.mp hn).1)
      have hkey : ∀ n ∈ I.filter (fun n => n % d = r ∧ d ≤ n),
          (0 < (a₁ : ℤ) * (n : ℤ) + b₁ → 0 < (a₂ : ℤ) * (n : ℤ) + b₂ →
            t n = h₁ (n / d) * h₂ (n / d) / (n : ℂ)) ∧
          (¬ (0 < (a₁ : ℤ) * (n : ℤ) + b₁ ∧ 0 < (a₂ : ℤ) * (n : ℤ) + b₂) → t n = 0) := by
        intro n hn
        rw [Finset.mem_filter] at hn
        have hnm : d * (n / d) + r = n := by
          rw [← hn.2.1]
          exact Nat.div_add_mod n d
        have hnmz : (d : ℤ) * ((n / d : ℕ) : ℤ) + (r : ℤ) = n := by exact_mod_cast hnm
        have e₁ : (a₁ : ℤ) * (n : ℤ) + b₁ =
            ((a₁ * d : ℕ) : ℤ) * ((n / d : ℕ) : ℤ) + ((a₁ : ℤ) * (r : ℤ) + b₁) := by
          rw [Nat.cast_mul]
          linear_combination -(a₁ : ℤ) * hnmz
        have e₂ : (a₂ : ℤ) * (n : ℤ) + b₂ = (d : ℤ) * ((a₂ : ℤ) * ((n / d : ℕ) : ℤ) + c) := by
          linear_combination -(a₂ : ℤ) * hnmz + hc
        constructor
        · intro p₁ p₂
          have p₂' : 0 < (a₂ : ℤ) * ((n / d : ℕ) : ℤ) + c :=
            pos_of_mul_pos_right (e₂ ▸ p₂) hdz.le
          have hpart : part g₂ a₂ b₂ d n =
              evalPos (cmExt g₂) ((a₂ : ℤ) * ((n / d : ℕ) : ℤ) + c) := by
            unfold part evalPos
            rw [if_pos ⟨p₂, e₂ ▸ dvd_mul_right _ _⟩, if_pos p₂', e₂,
              Int.mul_ediv_cancel_left _ hdz.ne']
          rw [← htn, hpart]
          simp only [hh₁, hh₂]
          rw [linSeq_eq (e₁ ▸ p₁), linSeq_eq p₂', e₁]
        · intro h
          rcases not_and_or.mp h with h | h
          · rw [← htn, show evalPos g₁ ((a₁ : ℤ) * (n : ℤ) + b₁) = 0 from if_neg h, zero_mul,
              zero_div]
          · rw [← htn, show part g₂ a₂ b₂ d n = 0 from if_neg (fun hc' => h hc'.1), mul_zero,
              zero_div]
      have hdiff' := hdiff
        (fun n hn hBn => by
          have h3 : (n : ℤ) ≤ (a₁ : ℤ) * (n : ℤ) :=
            le_mul_of_one_le_left (by positivity) (by exact_mod_cast ha₁)
          have h4 : (n : ℤ) ≤ (a₂ : ℤ) * (n : ℤ) :=
            le_mul_of_one_le_left (by positivity) (by exact_mod_cast ha₂)
          exact (hkey n hn).1 (by omega) (by omega))
        (fun n hn => by
          have hn1 := hI1 n (Finset.mem_filter.mp hn).1
          have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
          have hm1 : 1 ≤ n / d := Nat.div_pos (Finset.mem_filter.mp hn).2.2 (by omega)
          by_cases h : 0 < (a₁ : ℤ) * (n : ℤ) + b₁ ∧ 0 < (a₂ : ℤ) * (n : ℤ) + b₂
          · rw [(hkey n hn).1 h.1 h.2, sub_self, norm_zero]
            exact zero_le_one
          · rw [(hkey n hn).2 h, zero_sub, norm_neg, norm_div, norm_mul, hh₁u _ hm1,
              hh₂u _ hm1, Complex.norm_natCast, one_mul, div_le_one (by linarith)]
            exact hnR)
      have h8 := norm_le_norm_add_norm_sub' (∑ n ∈ I.filter (fun n => n % d = r ∧ d ≤ n), t n)
        (∑ n ∈ I.filter (fun n => n % d = r ∧ d ≤ n), h₁ (n / d) * h₂ (n / d) / (n : ℂ))
      linarith
    exact (norm_add_le _ _).trans (by linarith)
  rw [hsplit]
  refine (norm_sum_le_of_le R hclass).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hlogω : 0 ≤ Real.log ω := Real.log_nonneg hω1.le
  refine mul_le_mul_of_nonneg_right (by exact_mod_cast hRcard) ?_
  have h9 : 0 ≤ (1 / (d : ℝ)) * (ε * Real.log ω) :=
    mul_nonneg (by positivity) (mul_nonneg hε.le hlogω)
  positivity

set_option maxHeartbeats 1000000 in
/-- **Step 6 of Proposition 2.2 of `arXiv:1509.05422v4`**: the completely multiplicative case
implies the case where only the first function is completely multiplicative. -/
theorem mixed_reduction : ElliottCompletelyMultiplicativeStatement → MixedStatement := by
  intro hCM a₁ a₂ ha₁ ha₂ b₁ b₂ hdet ε hε
  obtain ⟨C, hC1, hC⟩ := euler_bound
  have ha₂R : (1 : ℝ) ≤ a₂ := by exact_mod_cast ha₂
  obtain ⟨A₀, hA₀1, hA₀2, hA₀3⟩ : ∃ A₀ : ℕ, 1 ≤ A₀ ∧ 2 * b₂.natAbs < A₀ ∧
      (8 * (a₂ : ℝ) * C / ε) ^ 3 ≤ (A₀ : ℝ) := by
    refine ⟨⌈(8 * (a₂ : ℝ) * C / ε) ^ 3⌉₊ + 2 * b₂.natAbs + 1, by omega, by omega, ?_⟩
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast (by omega : ⌈(8 * (a₂ : ℝ) * C / ε) ^ 3⌉₊ ≤
      ⌈(8 * (a₂ : ℝ) * C / ε) ^ 3⌉₊ + 2 * b₂.natAbs + 1)
  have hA₀R : (1 : ℝ) ≤ A₀ := by exact_mod_cast hA₀1
  obtain ⟨B, hBdef⟩ : ∃ B : ℕ, B = b₁.natAbs + b₂.natAbs := ⟨_, rfl⟩
  obtain ⟨ε', hε'def⟩ : ∃ e : ℝ, e = ε / (4 * a₂ * A₀) := ⟨_, rfl⟩
  have hε' : 0 < ε' := by
    rw [hε'def]
    have : (0 : ℝ) < 4 * a₂ * A₀ := by positivity
    positivity
  obtain ⟨S, hS⟩ : ∃ S : Finset (Σ _ : ℕ, ℕ), S = (Finset.Icc 1 A₀).sigma (fun d =>
      (Finset.range d).filter (fun r : ℕ => (d : ℤ) ∣ (a₂ : ℤ) * (r : ℤ) + b₂)) := ⟨_, rfl⟩
  obtain ⟨Ah, hAh1, hAh⟩ : ∃ A : ℝ, 1 < A ∧ ∀ i ∈ S,
      BoundAt (a₁ * i.1) a₂ ((a₁ : ℤ) * (i.2 : ℤ) + b₁)
        (((a₂ : ℤ) * (i.2 : ℤ) + b₂) / (i.1 : ℤ)) (ε' / 2) A := by
    refine exists_uniform S (fun i A => BoundAt (a₁ * i.1) a₂ ((a₁ : ℤ) * (i.2 : ℤ) + b₁)
      (((a₂ : ℤ) * (i.2 : ℤ) + b₂) / (i.1 : ℤ)) (ε' / 2) A)
      (fun i A A' h1 h2 H => H.mono h1 h2) (fun i hi => ?_)
    rw [hS, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter] at hi
    obtain ⟨⟨hd1, -⟩, -, c, hc⟩ := hi
    have hdz : (0 : ℤ) < i.1 := by exact_mod_cast hd1
    have hdet' : ((a₁ * i.1 : ℕ) : ℤ) * (((a₂ : ℤ) * (i.2 : ℤ) + b₂) / (i.1 : ℤ)) -
        (a₂ : ℤ) * ((a₁ : ℤ) * (i.2 : ℤ) + b₁) ≠ 0 := by
      have e : ((a₁ * i.1 : ℕ) : ℤ) * (((a₂ : ℤ) * (i.2 : ℤ) + b₂) / (i.1 : ℤ)) -
          (a₂ : ℤ) * ((a₁ : ℤ) * (i.2 : ℤ) + b₁) = (a₁ : ℤ) * b₂ - (a₂ : ℤ) * b₁ := by
        rw [hc, Int.mul_ediv_cancel_left _ hdz.ne', Nat.cast_mul]
        linear_combination -(a₁ : ℤ) * hc
      rw [e]
      exact hdet
    obtain ⟨A, hA, H⟩ := hCM (a₁ * i.1) a₂ (Nat.mul_pos ha₁ hd1) ha₂ _ _ hdet' (ε' / 2)
      (half_pos hε')
    exact ⟨A, hA, H⟩
  obtain ⟨Apre, hApredef⟩ : ∃ y : ℝ, y = max Ah (Real.exp (2 * B / ε')) := ⟨_, rfl⟩
  have hApre1 : 1 < Apre := by
    rw [hApredef]
    exact lt_of_lt_of_le hAh1 (le_max_left _ _)
  have hAhApre : Ah ≤ Apre := by
    rw [hApredef]
    exact le_max_left _ _
  have hlogApre : 0 < Real.log Apre := Real.log_pos hApre1
  have hlogA₀ : 0 ≤ Real.log A₀ := Real.log_nonneg hA₀R
  have p1 : 0 < Real.exp (Real.log Apre / ε') := Real.exp_pos _
  have p2 : 0 < Real.exp (4 * a₂ * (A₀ : ℝ) ^ 2 * (9 + B) / ε) := Real.exp_pos _
  have p3 : 0 < Real.exp 5 := Real.exp_pos _
  have p4 : (0 : ℝ) ≤ b₂.natAbs := Nat.cast_nonneg _
  refine ⟨Apre + Real.exp (Real.log Apre / ε') + (Ah + 2 * (Real.log A₀ + 1)) +
    Real.exp (4 * a₂ * (A₀ : ℝ) ^ 2 * (9 + B) / ε) + Real.exp 5 + A₀ + 2 * b₂.natAbs + 1,
    by linarith, ?_⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = Apre + Real.exp (Real.log Apre / ε') +
    (Ah + 2 * (Real.log A₀ + 1)) + Real.exp (4 * a₂ * (A₀ : ℝ) ^ 2 * (9 + B) / ε) +
    Real.exp 5 + A₀ + 2 * b₂.natAbs + 1 := ⟨_, rfl⟩
  rw [← hA]
  intro x ω hω hωx g₁ g₂ hg₁ hg₂ hu₁ hu₂ hnp
  have t1 : Apre ≤ ω := by linarith
  have t2 : Real.exp (Real.log Apre / ε') ≤ ω := by linarith
  have t3 : Ah + 2 * (Real.log A₀ + 1) ≤ A := by linarith
  have t4 : Real.exp (4 * a₂ * (A₀ : ℝ) ^ 2 * (9 + B) / ε) ≤ ω := by linarith
  have t5 : Real.exp 5 ≤ ω := by linarith
  have t6 : (A₀ : ℝ) ≤ ω := by linarith
  have t7 : 2 * (b₂.natAbs : ℝ) ≤ ω := by linarith
  have hAhA : Ah ≤ A := by linarith
  have hω1 : 1 < ω := lt_of_lt_of_le hApre1 t1
  have hω0 : 0 < ω := by linarith
  have hx0 : 0 < x := by linarith
  have h1xω : 1 ≤ x / ω := (one_le_div hω0).mpr hωx
  have hlogω0 : 0 ≤ Real.log ω := Real.log_nonneg hω1.le
  have hlogω5 : 5 ≤ Real.log ω := (Real.le_log_iff_exp_le hω0).mpr t5
  have hlogω4 : 4 * a₂ * (A₀ : ℝ) ^ 2 * (9 + B) / ε ≤ Real.log ω :=
    (Real.le_log_iff_exp_le hω0).mpr t4
  have hlogApreω : Real.log Apre ≤ ε' * Real.log ω := by
    have h := (Real.le_log_iff_exp_le hω0).mpr t2
    rw [div_le_iff₀ hε'] at h
    linarith
  have hBlog : ∀ y : ℝ, Apre ≤ y → ((b₁.natAbs + b₂.natAbs : ℕ) : ℝ) ≤ ε' / 2 * Real.log y := by
    intro y hy
    rw [← hBdef]
    have hy0 : 0 < y := by linarith
    have h1 : Real.exp (2 * B / ε') ≤ y := by
      refine le_trans ?_ hy
      rw [hApredef]
      exact le_max_right _ _
    have h := (Real.le_log_iff_exp_le hy0).mpr h1
    rw [div_le_iff₀ hε'] at h
    linarith
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = a₂ * ⌊x⌋₊ + b₂.natAbs := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ s : Finset ℕ, s = Finset.Ioc ⌊x / ω⌋₊ ⌊x⌋₊ := ⟨_, rfl⟩
  rw [← hI]
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℂ, T = fun d : ℕ => ∑ n ∈ I,
      evalPos g₁ ((a₁ : ℤ) * (n : ℤ) + b₁) * part g₂ a₂ b₂ d n / (n : ℂ) := ⟨_, rfl⟩
  have hdec : ∑ n ∈ I, evalPos g₁ ((a₁ : ℤ) * (n : ℤ) + b₁) *
      evalPos g₂ ((a₂ : ℤ) * (n : ℤ) + b₂) / (n : ℂ) =
      ∑ d ∈ Finset.Icc 1 M, hFac g₂ d * T d := by
    simp only [hT, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnx : n ≤ ⌊x⌋₊ := by
      rw [hI, Finset.mem_Ioc] at hn
      exact hn.2
    have hk : (a₂ : ℤ) * (n : ℤ) + b₂ ≤ (M : ℤ) := by
      have h1 : a₂ * n ≤ a₂ * ⌊x⌋₊ := Nat.mul_le_mul_left _ hnx
      have h2 : (a₂ : ℤ) * (n : ℤ) ≤ ((a₂ * ⌊x⌋₊ : ℕ) : ℤ) := by exact_mod_cast h1
      rw [hM, Nat.cast_add]
      omega
    rw [evalPos_expand g₂ _ M hk, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun d _ => ?_
    unfold part
    ring
  rw [hdec, ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 M) (fun d => d ≤ A₀)]
  -- small divisors
  have hsmall : ‖∑ d ∈ (Finset.Icc 1 M).filter (fun d => d ≤ A₀), hFac g₂ d * T d‖ ≤
      ε / 2 * Real.log ω := by
    have hterm : ∀ d ∈ (Finset.Icc 1 M).filter (fun d => d ≤ A₀),
        ‖hFac g₂ d * T d‖ ≤ (a₂ : ℝ) * (ε' * Real.log ω + A₀ * (9 + B)) := by
      intro d hd
      rw [Finset.mem_filter, Finset.mem_Icc] at hd
      obtain ⟨⟨hd1, -⟩, hdA⟩ := hd
      have hdR : (0 : ℝ) < d := by exact_mod_cast hd1
      have hdAR : (d : ℝ) ≤ A₀ := by exact_mod_cast hdA
      have hTd : ‖T d‖ ≤ (a₂ : ℝ) * ((1 / (d : ℝ)) * (ε' * Real.log ω) + 9 + B) := by
        rw [hT, hI, hBdef]
        refine small_divisor_bound g₁ g₂ hu₁ hu₂ a₁ a₂ ha₁ ha₂ b₁ b₂ d hd1 Apre ε' x ω
          hApre1 hε' t1 hωx hlogApreω hBlog (fun r hr hdvd hcase => ?_)
        have hxd1 : 1 ≤ x / d := hApre1.le.trans hcase
        have hxdx : x / d ≤ x := div_le_self hx0.le (by exact_mod_cast hd1)
        have hω' : Apre ≤ min ω (x / d) := le_min t1 hcase
        have hmem : (⟨d, r⟩ : Σ _ : ℕ, ℕ) ∈ S := by
          rw [hS, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
          exact ⟨⟨hd1, hdA⟩, hr, hdvd⟩
        refine hAh ⟨d, r⟩ hmem (x / d) (min ω (x / d)) (hAhApre.trans hω') (min_le_right _ _)
          g₁ (cmExt g₂) hg₁ (cmExt_isCompletelyMultiplicative g₂) hu₁ (cmExt_norm g₂ hu₂)
          (fun q _ hq χ t ht => ?_)
        have hqA : (q : ℝ) ≤ A := hq.trans hAhA
        have htA : |t| ≤ A * x :=
          ht.trans (mul_le_mul hAhA hxdx (by positivity) (by linarith))
        have h1 := hnp q hqA χ t htA
        have h2 := pretentious_shift g₁ (fun n hn => (hu₁ n hn).le) q χ t x (x / d) hxd1 hxdx
        have h3 : x / (x / d) = d := by
          rw [div_div_eq_mul_div, mul_comm, mul_div_assoc, div_self hx0.ne', mul_one]
        have h4 : Real.log d ≤ Real.log A₀ := Real.log_le_log hdR hdAR
        rw [h3] at h2
        linarith
      rw [norm_mul]
      have hh : ‖hFac g₂ d‖ ≤ (d : ℝ) := fac_norm_le g₂ hu₂ d hd1
      refine (mul_le_mul hh hTd (norm_nonneg _) hdR.le).trans ?_
      have e : (d : ℝ) * ((a₂ : ℝ) * ((1 / (d : ℝ)) * (ε' * Real.log ω) + 9 + B)) =
          (a₂ : ℝ) * (ε' * Real.log ω + d * (9 + B)) := by
        have e0 : (d : ℝ) * (1 / (d : ℝ)) = 1 := mul_one_div_cancel hdR.ne'
        linear_combination ((a₂ : ℝ) * (ε' * Real.log ω)) * e0
      rw [e]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have := mul_le_mul_of_nonneg_right hdAR (by positivity : (0 : ℝ) ≤ 9 + B)
      linarith
    refine (norm_sum_le_of_le _ hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.Icc 1 M).filter (fun d => d ≤ A₀)).card ≤ A₀ := by
      have hsub : (Finset.Icc 1 M).filter (fun d => d ≤ A₀) ⊆ Finset.Icc 1 A₀ := by
        intro d hd
        rw [Finset.mem_filter, Finset.mem_Icc] at hd
        exact Finset.mem_Icc.mpr ⟨hd.1.1, hd.2⟩
      have h := Finset.card_le_card hsub
      rw [Nat.card_Icc] at h
      omega
    have hnn : 0 ≤ (a₂ : ℝ) * (ε' * Real.log ω + A₀ * (9 + B)) := by
      have : 0 ≤ ε' * Real.log ω := mul_nonneg hε'.le hlogω0
      positivity
    refine (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard : _ ≤ (A₀ : ℝ)) hnn).trans ?_
    have e1 : (a₂ : ℝ) * A₀ * ε' = ε / 4 := by
      rw [hε'def]
      have h1 : (a₂ : ℝ) ≠ 0 := by positivity
      have h2 : (A₀ : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    have e2 : (A₀ : ℝ) * ((a₂ : ℝ) * (ε' * Real.log ω + A₀ * (9 + B))) =
        ((a₂ : ℝ) * A₀ * ε') * Real.log ω + (a₂ : ℝ) * (A₀ : ℝ) ^ 2 * (9 + B) := by
      ring
    have e3 : 4 * a₂ * (A₀ : ℝ) ^ 2 * (9 + B) ≤ Real.log ω * ε := (div_le_iff₀ hε).mp hlogω4
    rw [e2, e1]
    linarith
  -- large divisors
  have hlarge : ‖∑ d ∈ (Finset.Icc 1 M).filter (fun d => ¬ d ≤ A₀), hFac g₂ d * T d‖ ≤
      ε / 2 * Real.log ω := by
    obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (A₀ : ℝ) ^ ((1 : ℝ) / 3) := ⟨_, rfl⟩
    have hq0 : 0 < q := by
      rw [hq]
      exact Real.rpow_pos_of_pos (by linarith) _
    have hqbig : 8 * (a₂ : ℝ) * C / ε ≤ q := by
      have hpos : 0 ≤ 8 * (a₂ : ℝ) * C / ε := by
        have : 0 ≤ C := by linarith
        positivity
      have e : 8 * (a₂ : ℝ) * C / ε = ((8 * (a₂ : ℝ) * C / ε) ^ 3) ^ ((1 : ℝ) / 3) := by
        rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hpos]
        norm_num
      rw [hq, e]
      exact Real.rpow_le_rpow (pow_nonneg hpos 3) hA₀3 (by norm_num)
    have hterm : ∀ d ∈ (Finset.Icc 1 M).filter (fun d => ¬ d ≤ A₀),
        ‖hFac g₂ d * T d‖ ≤ (‖hFac g₂ d‖ / (d : ℝ) ^ ((2 : ℝ) / 3)) *
          (2 * a₂ * (Real.log ω + 5) / q) := by
      intro d hd
      rw [Finset.mem_filter, Finset.mem_Icc] at hd
      obtain ⟨⟨hd1, -⟩, hdA⟩ := hd
      have hdA' : A₀ < d := by omega
      have hdR : (0 : ℝ) < d := by exact_mod_cast hd1
      have hTd : ‖T d‖ ≤ (2 * (a₂ : ℝ) / d) * (Real.log ω + 5) := by
        have hbd : 2 * |b₂| < (d : ℤ) := by
          rw [Int.abs_eq_natAbs]
          exact_mod_cast (by omega : 2 * b₂.natAbs < d)
        have hbx : 2 * |(b₂ : ℝ)| ≤ x := by
          have e : |(b₂ : ℝ)| = (b₂.natAbs : ℝ) := by
            rw [Nat.cast_natAbs, Int.cast_abs]
          rw [e]
          linarith
        have hap := ap_mass a₂ d ha₂ hd1 b₂ hbd x ω h1xω hωx (by exact_mod_cast hbx) hω1.le
        rw [hT, hI]
        refine (norm_sum_le_of_le _ (fun n _ => ?_)).trans hap
        rw [norm_div, norm_mul, Complex.norm_natCast]
        have h1 := norm_part_le g₂ hu₂ a₂ b₂ d n hd1
        have h2 := norm_evalPos_le g₁ hu₁ ((a₁ : ℤ) * (n : ℤ) + b₁)
        split_ifs at h1 ⊢ with hc
        · exact div_le_div_of_nonneg_right
            (mul_le_one₀ h2 (norm_nonneg _) h1) (Nat.cast_nonneg _)
        · rw [le_antisymm h1 (norm_nonneg _), mul_zero, zero_div]
      have hcube : q ≤ (d : ℝ) ^ ((1 : ℝ) / 3) := by
        rw [hq]
        exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hdA'.le) (by norm_num)
      have hsplit : (d : ℝ) ^ ((2 : ℝ) / 3) * (d : ℝ) ^ ((1 : ℝ) / 3) = d := by
        rw [← Real.rpow_add hdR]
        norm_num
      have hw0 : (0 : ℝ) < (d : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hdR _
      have hL : 0 ≤ 2 * (a₂ : ℝ) * (Real.log ω + 5) := by
        have : 0 ≤ Real.log ω + 5 := by linarith
        positivity
      rw [norm_mul]
      refine (mul_le_mul_of_nonneg_left hTd (norm_nonneg _)).trans ?_
      have e : ‖hFac g₂ d‖ * ((2 * (a₂ : ℝ) / d) * (Real.log ω + 5)) =
          (‖hFac g₂ d‖ / (d : ℝ) ^ ((2 : ℝ) / 3)) *
            (2 * a₂ * (Real.log ω + 5) / (d : ℝ) ^ ((1 : ℝ) / 3)) := by
        rw [div_mul_div_comm, hsplit]
        ring
      rw [e]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hL hq0 hcube)
        (div_nonneg (norm_nonneg _) hw0.le)
    refine (norm_sum_le_of_le _ hterm).trans ?_
    rw [← Finset.sum_mul]
    have hsum : ∑ d ∈ (Finset.Icc 1 M).filter (fun d => ¬ d ≤ A₀),
        ‖hFac g₂ d‖ / (d : ℝ) ^ ((2 : ℝ) / 3) ≤ C := by
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun d _ _ => ?_)) (hC g₂ hg₂ hu₂ M)
      exact div_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hK : 0 ≤ 2 * (a₂ : ℝ) * (Real.log ω + 5) / q := by
      have : 0 ≤ Real.log ω + 5 := by linarith
      positivity
    refine (mul_le_mul_of_nonneg_right hsum hK).trans ?_
    have h1 : 8 * (a₂ : ℝ) * C ≤ q * ε := (div_le_iff₀ hε).mp hqbig
    have h2 : C * (2 * (a₂ : ℝ) * (Real.log ω + 5) / q) ≤ ε / 4 * (Real.log ω + 5) := by
      rw [← mul_div_assoc, div_le_iff₀ hq0]
      have h3 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ Real.log ω + 5)
      nlinarith [h3]
    have h4 := mul_le_mul_of_nonneg_left (by linarith : Real.log ω + 5 ≤ 2 * Real.log ω)
      (by positivity : 0 ≤ ε / 4)
    linarith
  refine (norm_add_le _ _).trans ?_
  linarith

end ErdosDiscrepancy.Impl.LogAveragedElliott.CMReduction.MixedReduction
