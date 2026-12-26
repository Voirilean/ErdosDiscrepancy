import ErdosDiscrepancy.Impl.LogAveragedElliott.CMReduction.LogMass

/-!
# The change of variables `n = D m + r` in one residue class (Proposition 2.2, step 5)

Step 5 of the proof of Proposition 2.2 of Terence Tao, *The logarithmically averaged Chowla
and Elliott conjectures for two-point correlations*, `arXiv:1509.05422v4`
(`docs/shared/papers/Tao2015-LogAveragedElliott.pdf`).

`g₁` and `g₂` are the two sequences after the linear forms have been substituted, so that the
correlation at `n` is `g₁ n * g₂ n`.

* `ClassBoundHyp g₁ g₂ Apre ε`: the logarithmically averaged correlation bound `ε log ω` holds
  on every window `(x/ω, x]` with `Apre ≤ ω ≤ x`.
* `ClassBoundConclusion g₁ g₂ Apre ε`: the same sum restricted to `n = D m + r` with `m ≥ 1`,
  with the sequences evaluated at `m`, is at most `(1/D) ε log ω + 8`.
* `class_bound`: the hypothesis implies the conclusion for unimodular sequences.
-/

open scoped BigOperators

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.CMReduction.ClassSum

open ErdosDiscrepancy.Impl.VanDerCorput

/-- The correlation bound at all scales `Apre ≤ ω ≤ x`, with accuracy `ε`. -/
def ClassBoundHyp (g₁ g₂ : ℕ → ℂ) (Apre ε : ℝ) : Prop :=
  ∀ x ω : ℝ, Apre ≤ ω → ω ≤ x →
    ‖∑ m ∈ Finset.Ioc ⌊x / ω⌋₊ ⌊x⌋₊, g₁ m * g₂ m / (m : ℂ)‖ ≤ ε * Real.log ω

/-- The bound for the part of the sum over one residue class `n = D m + r`, `m = n / D ≥ 1`. -/
def ClassBoundConclusion (g₁ g₂ : ℕ → ℂ) (Apre ε : ℝ) : Prop :=
  ∀ D r : ℕ, r < D → ∀ x ω : ℝ, Apre ≤ ω → ω ≤ x → Real.log Apre ≤ ε * Real.log ω →
    ‖∑ n ∈ (Finset.Ioc ⌊x / ω⌋₊ ⌊x⌋₊).filter (fun n => n % D = r ∧ D ≤ n),
        g₁ (n / D) * g₂ (n / D) / (n : ℂ)‖ ≤ (1 / (D : ℝ)) * (ε * Real.log ω) + 8

/-- **Step 5 of Proposition 2.2 of `arXiv:1509.05422v4`**: the change of variables
`n = D m + r` inside one residue class. -/
theorem class_bound (g₁ g₂ : ℕ → ℂ) (hu₁ : ∀ n : ℕ, 1 ≤ n → ‖g₁ n‖ = 1)
    (hu₂ : ∀ n : ℕ, 1 ≤ n → ‖g₂ n‖ = 1) (Apre ε : ℝ) (hApre : 1 < Apre) (hε : 0 < ε)
    (hyp : ClassBoundHyp g₁ g₂ Apre ε) : ClassBoundConclusion g₁ g₂ Apre ε := by
  intro D r hrD x ω hω hωx hlog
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
    have h := hyp (x / D) (min ω (x / D)) hmin (min_le_right _ _)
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

end ErdosDiscrepancy.Impl.LogAveragedElliott.CMReduction.ClassSum
