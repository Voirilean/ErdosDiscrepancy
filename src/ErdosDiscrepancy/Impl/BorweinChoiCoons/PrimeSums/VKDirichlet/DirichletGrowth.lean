import Mathlib
import ErdosDiscrepancy.Impl.BorweinChoiCoons.PrimeSums.VKDirichlet.HurwitzGrowth

set_option maxHeartbeats 1600000

noncomputable section

open scoped BigOperators Classical
open Complex Filter Topology

namespace ErdosDiscrepancy.Impl.BorweinChoiCoons.PrimeSums

/-! # Growth and strip bounds for Dirichlet L-functions

Formalization of card `M04B1C` (Khale arXiv:2210.06457 Lemma 5.1; Leong arXiv:2405.04869
Lemma 6). The growth bound follows from the Hurwitz decomposition
`L(s, ψ) = r ^ (-s) * ∑ j, ψ j * ζ(s, j / r)` and the bounds of card `M04B1B`. The strip bound
uses a truncation of the two Dirichlet series at height `|Im s|`.

The helper lemmas of Sections 1 are private in the file of card `M04B1B`, so the ones needed
here are restated.
-/

/-- Vinogradov–Korobov growth bound for `L(s, ψ)` on `1/2 ≤ Re s ≤ 1`, `3 ≤ |Im s|`,
uniformly over the characters modulo `r`. -/
def VKDirichletGrowthStatement (r : ℕ) [NeZero r] : Prop :=
  ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ (ψ : DirichletCharacter ℂ r) (s : ℂ),
    (1 / 2 : ℝ) ≤ s.re → s.re ≤ 1 → 3 ≤ |s.im| →
      ‖DirichletCharacter.LFunction ψ s‖ ≤
        A * |s.im| ^ (B * (1 - s.re) ^ ((3 : ℝ) / 2)) * (Real.log |s.im|) ^ ((2 : ℝ) / 3)

/-- Polylogarithmic bound for `L(s, ψ)` on the strip `1 ≤ Re s ≤ 3`, `3 ≤ |Im s|`,
uniformly over the characters modulo `r`. -/
def VKDirichletStripStatement (r : ℕ) [NeZero r] : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∃ K : ℕ, ∀ (ψ : DirichletCharacter ℂ r) (s : ℂ),
    1 ≤ s.re → s.re ≤ 3 → 3 ≤ |s.im| →
      ‖DirichletCharacter.LFunction ψ s‖ ≤ A * (Real.log (|s.im| + 2)) ^ K

/-! ## Section 1: helpers restated from the file of card `M04B1B` -/

private lemma norm_ofReal_cpow_of_pos {x : ℝ} (hx : 0 < x) (s : ℂ) :
    ‖(x : ℂ) ^ s‖ = x ^ s.re := by
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [Complex.cpow_def_of_ne_zero hx0, Real.rpow_def_of_pos hx,
    ← Complex.ofReal_log hx.le, Complex.norm_eq_abs, Complex.abs_exp]
  simp [mul_comm]

private lemma hasDerivAt_ofReal_cpow {x : ℝ} (hx : 0 < x) (c : ℂ) :
    HasDerivAt (fun y : ℝ => (y : ℂ) ^ c) (c * (x : ℂ) ^ (c - 1)) x := by
  have hslit : (x : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using hx)
  have h1 : HasDerivAt (fun z : ℂ => z ^ c) (c * (x : ℂ) ^ (c - 1)) (x : ℂ) := by
    simpa using (hasDerivAt_id (x : ℂ)).cpow_const hslit
  have h2 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
  simpa using h1.comp x h2

private lemma norm_cpow_sub_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (s : ℂ) (hσ : 0 ≤ s.re) :
    ‖(a : ℂ) ^ (-s) - (b : ℂ) ^ (-s)‖ ≤ ‖s‖ * a ^ (-(s.re + 1)) * (b - a) := by
  have hderiv : ∀ x ∈ Set.Icc a b,
      HasDerivWithinAt (fun y : ℝ => (y : ℂ) ^ (-s)) ((-s) * (x : ℂ) ^ (-s - 1)) (Set.Icc a b) x :=
    fun x hx => (hasDerivAt_ofReal_cpow (lt_of_lt_of_le ha hx.1) (-s)).hasDerivWithinAt
  have hbound : ∀ x ∈ Set.Icc a b, ‖(-s) * (x : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * a ^ (-(s.re + 1)) := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le ha hx.1
    rw [norm_mul, norm_neg, norm_ofReal_cpow_of_pos hxpos]
    have hre : (-s - 1).re = -(s.re + 1) := by simp; ring
    rw [hre]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos ha hx.1 (by linarith)) (norm_nonneg s)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound (convex_Icc a b)
    (Set.right_mem_Icc.mpr hab) (Set.left_mem_Icc.mpr hab)
  simpa [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hab)] using hmvt

private lemma tsum_nat_rpow_tail_le {M : ℕ} (hM : 2 ≤ M) {σ : ℝ} (hσ : 0 < σ) :
    Summable (fun k : ℕ => ((M + k : ℕ) : ℝ) ^ (-(σ + 1))) ∧
    ∑' k : ℕ, ((M + k : ℕ) : ℝ) ^ (-(σ + 1)) ≤ ((M - 1 : ℕ) : ℝ) ^ (-σ) / σ := by
  have hstep : ∀ k : ℕ, ((M + k : ℕ) : ℝ) ^ (-(σ + 1)) ≤
      (((M - 1 + k : ℕ) : ℝ) ^ (-σ) - ((M + k : ℕ) : ℝ) ^ (-σ)) / σ := by
    intro k
    have ha : (0 : ℝ) < ((M - 1 + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M - 1 + k)
    have hlt : ((M - 1 + k : ℕ) : ℝ) < ((M + k : ℕ) : ℝ) := by
      exact_mod_cast (by omega : M - 1 + k < M + k)
    have hdiff_eq : ((M + k : ℕ) : ℝ) - ((M - 1 + k : ℕ) : ℝ) = 1 := by
      have : M + k = (M - 1 + k) + 1 := by omega
      rw [this]; push_cast; ring
    have hcont : ContinuousOn (fun x : ℝ => x ^ (-σ))
        (Set.Icc ((M - 1 + k : ℕ) : ℝ) ((M + k : ℕ) : ℝ)) :=
      fun x hx => (Real.continuousAt_rpow_const x (-σ) (Or.inl (lt_of_lt_of_le ha hx.1).ne')).continuousWithinAt
    have hderiv : ∀ x ∈ Set.Ioo ((M - 1 + k : ℕ) : ℝ) ((M + k : ℕ) : ℝ),
        HasDerivAt (fun y : ℝ => y ^ (-σ)) ((-σ) * x ^ (-σ - 1)) x :=
      fun x hx => Real.hasDerivAt_rpow_const (Or.inl (lt_trans ha hx.1).ne')
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => x ^ (-σ))
      (fun x => (-σ) * x ^ (-σ - 1)) hlt hcont hderiv
    rw [hdiff_eq, div_one] at hslope
    have hc_pos : 0 < c := lt_trans ha hc.1
    have hle : ((M + k : ℕ) : ℝ) ^ (-(σ + 1)) ≤ c ^ (-(σ + 1)) :=
      Real.rpow_le_rpow_of_nonpos hc_pos hc.2.le (by linarith)
    rw [show -σ - 1 = -(σ + 1) by ring] at hslope
    rw [le_div_iff₀ hσ]
    linarith [mul_le_mul_of_nonneg_left hle hσ.le]
  have hpart : ∀ K : ℕ, ∑ k ∈ Finset.range K, ((M + k : ℕ) : ℝ) ^ (-(σ + 1)) ≤
      ((M - 1 : ℕ) : ℝ) ^ (-σ) / σ := by
    intro K
    refine le_trans (Finset.sum_le_sum fun k _ => hstep k) ?_
    rw [← Finset.sum_div]
    have htele : ∑ k ∈ Finset.range K,
        (((M - 1 + k : ℕ) : ℝ) ^ (-σ) - ((M + k : ℕ) : ℝ) ^ (-σ)) =
        ((M - 1 : ℕ) : ℝ) ^ (-σ) - ((M - 1 + K : ℕ) : ℝ) ^ (-σ) := by
      have h1 := Finset.sum_range_sub (fun k : ℕ => ((M - 1 + k : ℕ) : ℝ) ^ (-σ)) K
      have hrev : ∑ k ∈ Finset.range K,
          (((M - 1 + k : ℕ) : ℝ) ^ (-σ) - ((M + k : ℕ) : ℝ) ^ (-σ)) =
          -(∑ k ∈ Finset.range K,
            (((M - 1 + (k + 1) : ℕ) : ℝ) ^ (-σ) - ((M - 1 + k : ℕ) : ℝ) ^ (-σ))) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hk : M - 1 + (k + 1) = M + k := by omega
        rw [hk]; ring
      rw [hrev, h1]; simp
    rw [htele]
    have hnn : 0 ≤ ((M - 1 + K : ℕ) : ℝ) ^ (-σ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    exact div_le_div_of_nonneg_right (by linarith) hσ.le
  have hsum : Summable (fun k : ℕ => ((M + k : ℕ) : ℝ) ^ (-(σ + 1))) :=
    summable_of_sum_range_le (fun k => Real.rpow_nonneg (Nat.cast_nonneg _) _) hpart
  exact ⟨hsum, Real.tsum_le_of_sum_range_le (fun k => Real.rpow_nonneg (Nat.cast_nonneg _) _) hpart⟩


private def emTerm (s : ℂ) (n : ℕ) : ℂ :=
  ((n + 1 : ℕ) : ℂ) ^ (-s) -
    (((n + 1 : ℕ) : ℂ) ^ (1 - s) - (n : ℂ) ^ (1 - s)) / (1 - s)

private lemma norm_emTerm_le {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hσ : 0 < s.re) (hs1 : s ≠ 1) :
    ‖emTerm s n‖ ≤ ‖s‖ * (n : ℝ) ^ (-(s.re + 1)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  let F : ℝ → ℂ := fun x =>
    (x : ℂ) ^ (1 - s) / (1 - s) - ((n + 1 : ℕ) : ℂ) ^ (-s) * (x : ℂ)
  have hF_deriv : ∀ x ∈ Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ),
      HasDerivWithinAt F ((x : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s))
        (Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) x := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le hn_pos hx.1
    have h1 := (hasDerivAt_ofReal_cpow hxpos (1 - s)).div_const (1 - s)
    have h2 : HasDerivAt (fun y : ℝ => ((n + 1 : ℕ) : ℂ) ^ (-s) * (y : ℂ))
        (((n + 1 : ℕ) : ℂ) ^ (-s) * 1) x :=
      (Complex.ofRealCLM.hasDerivAt).const_mul _
    have hsub := (h1.sub h2).hasDerivWithinAt (s := Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ))
    convert hsub using 1
    have hexp : (1 - s) - 1 = -s := by ring
    rw [hexp, mul_div_cancel_left₀ _ h1s, mul_one]
  have hF_bound : ∀ x ∈ Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ),
      ‖(x : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)‖ ≤ ‖s‖ * (n : ℝ) ^ (-(s.re + 1)) := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le hn_pos hx.1
    have h1 := norm_cpow_sub_le hxpos hx.2 s hσ.le
    have hlen : ((n + 1 : ℕ) : ℝ) - x ≤ 1 := by
      have : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      linarith [hx.1]
    have hpow : x ^ (-(s.re + 1)) ≤ (n : ℝ) ^ (-(s.re + 1)) :=
      Real.rpow_le_rpow_of_nonpos hn_pos hx.1 (by linarith)
    calc ‖(x : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)‖
        ≤ ‖s‖ * x ^ (-(s.re + 1)) * (((n + 1 : ℕ) : ℝ) - x) := h1
      _ ≤ ‖s‖ * (n : ℝ) ^ (-(s.re + 1)) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow (norm_nonneg s)) hlen
            (sub_nonneg.mpr hx.2) (by positivity)
      _ = ‖s‖ * (n : ℝ) ^ (-(s.re + 1)) := mul_one _
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hF_deriv hF_bound
    (convex_Icc _ _) (Set.left_mem_Icc.mpr (by push_cast; linarith))
    (Set.right_mem_Icc.mpr (by push_cast; linarith))
  have hdiff_F : F ((n + 1 : ℕ) : ℝ) - F (n : ℝ) = -emTerm s n := by
    dsimp [F, emTerm]
    have hsub1 : ((n + 1 : ℕ) : ℂ) - (n : ℂ) = 1 := by push_cast; ring
    have h1 : (((n + 1 : ℕ) : ℂ) ^ (1 - s) / (1 - s) - ((n + 1 : ℕ) : ℂ) ^ (-s) * ((n + 1 : ℕ) : ℂ)) -
        ((n : ℂ) ^ (1 - s) / (1 - s) - ((n + 1 : ℕ) : ℂ) ^ (-s) * (n : ℂ)) =
        (((n + 1 : ℕ) : ℂ) ^ (1 - s) - (n : ℂ) ^ (1 - s)) / (1 - s) -
        ((n + 1 : ℕ) : ℂ) ^ (-s) * (((n + 1 : ℕ) : ℂ) - (n : ℂ)) := by ring
    rw [h1, hsub1]
    ring
  rw [hdiff_F, norm_neg] at hmvt
  have hdist : ‖((n + 1 : ℕ) : ℝ) - (n : ℝ)‖ = 1 := by
    rw [show ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 by push_cast; ring, norm_one]
  rwa [hdist, mul_one] at hmvt

private lemma isPreconnected_rightHalfPlane_ne_one :
    IsPreconnected {s : ℂ | 0 < s.re ∧ s ≠ 1} := by
  let U : Set ℂ := {s : ℂ | 0 < s.re ∧ s ≠ 1}
  have hbase : (2 : ℂ) ∈ U := ⟨by norm_num, by norm_num⟩
  have hjoin : ∀ z ∈ U, JoinedIn U z 2 := by
    intro z hz
    have hseg : ∀ a b : ℂ, (∀ t ∈ Set.Icc (0 : ℝ) 1,
        (1 - (t : ℂ)) * a + (t : ℂ) * b ∈ U) → JoinedIn U a b := by
      intro a b hab
      refine ⟨⟨⟨fun t => (1 - ((t : ℝ) : ℂ)) * a + ((t : ℝ) : ℂ) * b, by fun_prop⟩,
        by simp, by simp⟩, fun t => hab t t.2⟩
    by_cases him : z.im ≠ 0
    · -- Two-segment path `z → 2 + z.im * I → 2`
      let w : ℂ := ⟨2, z.im⟩
      have h1 : JoinedIn U z w := by
        apply hseg
        intro t ht
        refine ⟨?_, ?_⟩
        · simp only [w, Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.one_re,
            Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, Complex.one_im, zero_sub,
            mul_zero, sub_zero, neg_mul, sub_neg_eq_add]
          by_cases ht0 : t = 0
          · subst ht0; simpa using hz.1
          · have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
            nlinarith [hz.1, ht.2, htp]
        · intro heq
          have := congrArg Complex.im heq
          simp [w] at this
          exact him (by linarith)
      have h2 : JoinedIn U w 2 := by
        apply hseg
        intro t ht
        refine ⟨?_, ?_⟩
        · simp [w]; linarith
        · intro heq
          have := congrArg Complex.re heq
          simp [w] at this
          linarith
      exact h1.trans h2
    · push_neg at him
      by_cases hre : 1 < z.re
      · apply hseg
        intro t ht
        refine ⟨?_, ?_⟩
        · simp; nlinarith [ht.1, ht.2, hre]
        · intro heq
          have h1 := congrArg Complex.re heq
          simp at h1
          by_cases ht1 : t = 1
          · subst ht1; linarith
          · have h1t : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht.2 ht1)
            nlinarith [ht.1, hre]
      · -- `0 < z.re < 1`, go `z → z + I → 2 + I → 2`
        have hlt1 : z.re < 1 := lt_of_le_of_ne (le_of_not_gt hre) (by
          intro h; apply hz.2; exact Complex.ext h him)
        let w1 : ℂ := ⟨z.re, 1⟩
        let w2 : ℂ := ⟨2, 1⟩
        have h1 : JoinedIn U z w1 := by
          apply hseg; intro t ht
          refine ⟨by simp [w1]; linarith [hz.1], fun heq => by
            have := congrArg Complex.re heq; simp [w1] at this; linarith⟩
        have h2 : JoinedIn U w1 w2 := by
          apply hseg; intro t ht
          refine ⟨?_, fun heq => by
            have := congrArg Complex.im heq; simp [w1, w2] at this⟩
          simp [w1, w2]
          by_cases ht0 : t = 0
          · subst ht0; simpa using hz.1
          · have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
            nlinarith [hz.1, ht.2, htp]
        have h3 : JoinedIn U w2 2 := by
          apply hseg; intro t ht
          refine ⟨by simp [w2]; linarith, fun heq => by
            have := congrArg Complex.re heq; simp [w2] at this; linarith⟩
        exact (h1.trans h2).trans h3
  have hpath : IsPathConnected U := ⟨2, hbase, fun {z} hz => (hjoin z hz).symm⟩
  exact hpath.isConnected.isPreconnected

private lemma riemannZeta_eq_sum_add_tsum {M : ℕ} (hM : 2 ≤ M) {s : ℂ}
    (hσ : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s = (∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ (-s)) +
      (M : ℂ) ^ (1 - s) / (s - 1) + ∑' k : ℕ, emTerm s (M + k) := by
  let U : Set ℂ := {z : ℂ | 0 < z.re ∧ z ≠ 1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
  let G : ℂ → ℂ := fun z =>
    (∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ (-z)) +
      (M : ℂ) ^ (1 - z) / (z - 1) + ∑' k : ℕ, emTerm z (M + k)
  -- Step 1: `G` is differentiable on `U`.
  have hG_diff : DifferentiableOn ℂ G U := by
    intro z₀ hz₀
    -- Pick a small ball `ball z₀ r ⊆ U` with `re ≥ ε > 0`
    have hε_pos : 0 < z₀.re / 2 := half_pos hz₀.1
    obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hU_open z₀ hz₀
    let r : ℝ := min (r₁ / 2) (z₀.re / 2)
    have hr_pos : 0 < r := lt_min (half_pos hr₁_pos) hε_pos
    have hball_sub : Metric.closedBall z₀ r ⊆ U := by
      intro z hz
      apply hr₁_sub
      exact lt_of_le_of_lt hz (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₁_pos))
    have hre_ge : ∀ z ∈ Metric.closedBall z₀ r, z₀.re / 2 ≤ z.re := by
      intro z hz
      have hdist : |z.re - z₀.re| ≤ r := by
        calc |z.re - z₀.re| = |(z - z₀).re| := by simp
          _ ≤ ‖z - z₀‖ := by rw [Complex.norm_eq_abs]; exact Complex.abs_re_le_abs _
          _ ≤ r := Metric.mem_closedBall.mp hz
      have hr_le : r ≤ z₀.re / 2 := min_le_right _ _
      linarith [(abs_le.mp hdist).1]
    have hnorm_le : ∀ z ∈ Metric.closedBall z₀ r, ‖z‖ ≤ ‖z₀‖ + r := by
      intro z hz
      have hd : ‖z - z₀‖ ≤ r := Metric.mem_closedBall.mp hz
      calc ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
        _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
        _ ≤ r + ‖z₀‖ := add_le_add_right hd _
        _ = ‖z₀‖ + r := add_comm _ _
    have hterm_diff : ∀ k : ℕ, DifferentiableOn ℂ (fun z => emTerm z (M + k)) (Metric.ball z₀ r) := by
      intro k z hz
      have hzU : z ∈ U := hball_sub (Metric.ball_subset_closedBall hz)
      have h1z : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr hzU.2.symm
      have hpos1 : (0 : ℝ) < ((M + k + 1 : ℕ) : ℝ) := by positivity
      have hpos2 : (0 : ℝ) < ((M + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M + k)
      have hd1 : DifferentiableAt ℂ (fun w : ℂ => ((M + k + 1 : ℕ) : ℂ) ^ (-w)) z :=
        (differentiableAt_const _).cpow differentiableAt_id.neg (Or.inl (by simpa using hpos1))
      have hd2 : DifferentiableAt ℂ (fun w : ℂ => ((M + k + 1 : ℕ) : ℂ) ^ (1 - w)) z :=
        (differentiableAt_const _).cpow ((differentiableAt_const 1).sub differentiableAt_id)
          (Or.inl (by simpa using hpos1))
      have hd3 : DifferentiableAt ℂ (fun w : ℂ => ((M + k : ℕ) : ℂ) ^ (1 - w)) z :=
        (differentiableAt_const _).cpow ((differentiableAt_const 1).sub differentiableAt_id)
          (Or.inl (by simpa using hpos2))
      have hd4 : DifferentiableAt ℂ (fun w : ℂ => (1 : ℂ) - w) z :=
        (differentiableAt_const 1).sub differentiableAt_id
      exact (hd1.sub ((hd2.sub hd3).div hd4 h1z)).differentiableWithinAt
    have hM_summable : Summable (fun k : ℕ => (‖z₀‖ + r) * ((M + k : ℕ) : ℝ) ^ (-(z₀.re / 2 + 1))) :=
      (tsum_nat_rpow_tail_le hM hε_pos).1.mul_left _
    have hM_bound : ∀ k : ℕ, ∀ z ∈ Metric.ball z₀ r,
        ‖emTerm z (M + k)‖ ≤ (‖z₀‖ + r) * ((M + k : ℕ) : ℝ) ^ (-(z₀.re / 2 + 1)) := by
      intro k z hz
      have hzc := Metric.ball_subset_closedBall hz
      have hzU := hball_sub hzc
      have h1 := norm_emTerm_le (by omega : 1 ≤ M + k) hzU.1 hzU.2
      have hpow : ((M + k : ℕ) : ℝ) ^ (-(z.re + 1)) ≤ ((M + k : ℕ) : ℝ) ^ (-(z₀.re / 2 + 1)) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ M + k))
          (by linarith [hre_ge z hzc])
      exact le_trans h1 (mul_le_mul (hnorm_le z hzc) hpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity))
    have hunif : TendstoUniformlyOn (fun N : ℕ => fun z : ℂ => ∑ k ∈ Finset.range N, emTerm z (M + k))
        (fun z : ℂ => ∑' k : ℕ, emTerm z (M + k)) atTop (Metric.ball z₀ r) := by
      have h := tendstoUniformlyOn_tsum_nat hM_summable hM_bound
      exact h
    have htsum_diff : DifferentiableOn ℂ (fun z => ∑' k : ℕ, emTerm z (M + k)) (Metric.ball z₀ r) :=
      hunif.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall fun N =>
        DifferentiableOn.sum fun k _ => hterm_diff k) Metric.isOpen_ball
    have htsum_at : DifferentiableAt ℂ (fun z => ∑' k : ℕ, emTerm z (M + k)) z₀ :=
      htsum_diff.differentiableAt (Metric.ball_mem_nhds z₀ hr_pos)
    have hfin_at : DifferentiableAt ℂ (fun z => ∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ (-z)) z₀ := by
      refine DifferentiableAt.sum fun n hn => ?_
      have hnpos : (0 : ℝ) < (n : ℝ) := by
        exact_mod_cast (lt_of_lt_of_le zero_lt_one (Finset.mem_Icc.mp hn).1)
      exact (differentiableAt_const _).cpow differentiableAt_id.neg (Or.inl (by simpa using hnpos))
    have hM_at : DifferentiableAt ℂ (fun z => (M : ℂ) ^ (1 - z) / (z - 1)) z₀ := by
      have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      exact ((differentiableAt_const _).cpow ((differentiableAt_const 1).sub differentiableAt_id)
        (Or.inl (by simpa using hMpos))).div (differentiableAt_id.sub (differentiableAt_const 1))
        (sub_ne_zero.mpr hz₀.2)
    exact ((hfin_at.add hM_at).add htsum_at).differentiableWithinAt
  -- Step 2: `riemannZeta` is differentiable on `U`.
  have hZ_diff : DifferentiableOn ℂ riemannZeta U :=
    fun z hz => (differentiableAt_riemannZeta hz.2).differentiableWithinAt
  -- Step 3: `G = riemannZeta` on `{z | 1 < z.re}`.
  have heq_gt1 : ∀ z : ℂ, 1 < z.re → riemannZeta z = G z := by
    intro z hz
    have hz1 : z ≠ 1 := fun h => by rw [h] at hz; simp at hz
    have h1z : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr hz1.symm
    have hsum_cpow : Summable (fun n : ℕ => (n : ℂ) ^ (-z)) := by
      have h := Complex.summable_one_div_nat_cpow.mpr hz
      refine h.congr fun n => ?_
      rw [one_div, Complex.cpow_neg]
    have hzeta : riemannZeta z = ∑' n : ℕ, (n : ℂ) ^ (-z) := by
      rw [zeta_eq_tsum_one_div_nat_cpow hz]
      refine tsum_congr fun n => ?_
      rw [one_div, Complex.cpow_neg]
    have htail_em : Summable (fun k : ℕ => emTerm z (M + k)) := by
      refine Summable.of_norm_bounded (g := fun k : ℕ => ‖z‖ * ((M + k : ℕ) : ℝ) ^ (-(z.re + 1)))
        ((tsum_nat_rpow_tail_le hM (by linarith)).1.mul_left _) ?_
      intro k
      exact norm_emTerm_le (by omega) (by linarith) hz1
    have hpart_em : ∀ K : ℕ,
        ∑ k ∈ Finset.range K, emTerm z (M + k) =
          (∑ k ∈ Finset.range K, ((M + k + 1 : ℕ) : ℂ) ^ (-z)) +
            (((M + K : ℕ) : ℂ) ^ (1 - z) - (M : ℂ) ^ (1 - z)) / (z - 1) := by
      intro K
      have htele : ∑ k ∈ Finset.range K,
          (((M + k + 1 : ℕ) : ℂ) ^ (1 - z) - ((M + k : ℕ) : ℂ) ^ (1 - z)) =
          ((M + K : ℕ) : ℂ) ^ (1 - z) - (M : ℂ) ^ (1 - z) := by
        have h := Finset.sum_range_sub (fun k : ℕ => ((M + k : ℕ) : ℂ) ^ (1 - z)) K
        refine Eq.trans ?_ h
        refine Finset.sum_congr rfl fun k _ => ?_
        have hk : M + k + 1 = M + (k + 1) := by omega
        rw [hk]
      calc ∑ k ∈ Finset.range K, emTerm z (M + k)
          = (∑ k ∈ Finset.range K, ((M + k + 1 : ℕ) : ℂ) ^ (-z)) -
              (∑ k ∈ Finset.range K,
                (((M + k + 1 : ℕ) : ℂ) ^ (1 - z) - ((M + k : ℕ) : ℂ) ^ (1 - z))) / (1 - z) := by
            simp only [emTerm, Finset.sum_sub_distrib, ← Finset.sum_div]
        _ = (∑ k ∈ Finset.range K, ((M + k + 1 : ℕ) : ℂ) ^ (-z)) -
              (((M + K : ℕ) : ℂ) ^ (1 - z) - (M : ℂ) ^ (1 - z)) / (1 - z) := by rw [htele]
        _ = (∑ k ∈ Finset.range K, ((M + k + 1 : ℕ) : ℂ) ^ (-z)) +
              (((M + K : ℕ) : ℂ) ^ (1 - z) - (M : ℂ) ^ (1 - z)) / (z - 1) := by
            have : (1 : ℂ) - z = -(z - 1) := by ring
            rw [this, div_neg, sub_neg_eq_add]
    have htend1 : Tendsto (fun K : ℕ => ∑ k ∈ Finset.range K, emTerm z (M + k))
        atTop (𝓝 (∑' k : ℕ, emTerm z (M + k))) :=
      htail_em.hasSum.tendsto_sum_nat
    have htend2 : Tendsto (fun K : ℕ => ∑ k ∈ Finset.range K, ((M + k + 1 : ℕ) : ℂ) ^ (-z))
        atTop (𝓝 (∑' k : ℕ, ((M + k + 1 : ℕ) : ℂ) ^ (-z))) := by
      have hs : Summable (fun k : ℕ => ((k + (M + 1) : ℕ) : ℂ) ^ (-z)) :=
        (summable_nat_add_iff (M + 1)).mpr hsum_cpow
      have heq : (fun k : ℕ => ((M + k + 1 : ℕ) : ℂ) ^ (-z)) =
          (fun k : ℕ => ((k + (M + 1) : ℕ) : ℂ) ^ (-z)) := by
        ext k; congr 2; omega
      rw [heq]
      exact hs.hasSum.tendsto_sum_nat
    have htend3 : Tendsto (fun K : ℕ => ((M + K : ℕ) : ℂ) ^ (1 - z)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hre : (1 - z).re < 0 := by simp; linarith
      have h1 : Tendsto (fun K : ℕ => ((M + K : ℕ) : ℝ) ^ (1 - z).re) atTop (𝓝 0) := by
        have hneg : 0 < -(1 - z).re := by linarith
        have hbase : Tendsto (fun x : ℝ => x ^ (-(-(1 - z).re))) atTop (𝓝 0) :=
          tendsto_rpow_neg_atTop hneg
        have hcomp : Tendsto (fun K : ℕ => ((M + K : ℕ) : ℝ)) atTop atTop :=
          (tendsto_natCast_atTop_atTop (R := ℝ)).comp
            ((tendsto_add_atTop_nat M).congr fun K => Nat.add_comm K M)
        refine (hbase.comp hcomp).congr fun K => ?_
        change ((M + K : ℕ) : ℝ) ^ (-(-(1 - z).re)) = ((M + K : ℕ) : ℝ) ^ (1 - z).re
        rw [neg_neg]
      refine h1.congr' (Eventually.of_forall fun K => ?_)
      have hpos : (0 : ℝ) < ((M + K : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M + K)
      exact (norm_ofReal_cpow_of_pos hpos (1 - z)).symm
    have htend_rhs : Tendsto (fun K : ℕ =>
        (∑ k ∈ Finset.range K, ((M + k + 1 : ℕ) : ℂ) ^ (-z)) +
          (((M + K : ℕ) : ℂ) ^ (1 - z) - (M : ℂ) ^ (1 - z)) / (z - 1))
        atTop (𝓝 ((∑' k : ℕ, ((M + k + 1 : ℕ) : ℂ) ^ (-z)) +
          (0 - (M : ℂ) ^ (1 - z)) / (z - 1))) :=
      htend2.add ((htend3.sub tendsto_const_nhds).div_const _)
    have htsum_eq : ∑' k : ℕ, emTerm z (M + k) =
        (∑' k : ℕ, ((M + k + 1 : ℕ) : ℂ) ^ (-z)) - (M : ℂ) ^ (1 - z) / (z - 1) := by
      have h := tendsto_nhds_unique htend1 (htend_rhs.congr fun K => (hpart_em K).symm)
      simpa [zero_sub, neg_div, sub_eq_add_neg] using h
    have hsplit_zeta : ∑' n : ℕ, (n : ℂ) ^ (-z) =
        (∑ n ∈ Finset.range (M + 1), (n : ℂ) ^ (-z)) +
          ∑' k : ℕ, ((k + (M + 1) : ℕ) : ℂ) ^ (-z) :=
      (sum_add_tsum_nat_add (M + 1) hsum_cpow).symm
    have hrange_eq : ∑ n ∈ Finset.range (M + 1), (n : ℂ) ^ (-z) =
        ∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ (-z) := by
      rw [Finset.sum_range_succ']
      have hz0 : ((0 : ℕ) : ℂ) ^ (-z) = 0 := by
        rw [Nat.cast_zero, Complex.zero_cpow (by intro h; rw [neg_eq_zero] at h; rw [h] at hz; simp at hz; linarith)]
      rw [hz0, add_zero]
      have hIcc : Finset.Icc 1 M = Finset.Ico 1 (M + 1) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      rw [hIcc, Finset.sum_Ico_eq_sum_range]
      have hlen : M + 1 - 1 = M := by omega
      rw [hlen]
      refine Finset.sum_congr rfl fun k _ => by congr 2; omega
    have hshift : (∑' k : ℕ, ((M + k + 1 : ℕ) : ℂ) ^ (-z)) =
        ∑' k : ℕ, ((k + (M + 1) : ℕ) : ℂ) ^ (-z) :=
      tsum_congr fun k => by congr 2; omega
    dsimp [G]
    rw [hzeta, hsplit_zeta, hrange_eq, htsum_eq, hshift]
    ring
  -- Step 4: Identity theorem on `U`.
  have hZ_an : AnalyticOnNhd ℂ riemannZeta U :=
    (Complex.analyticOnNhd_iff_differentiableOn hU_open).mpr hZ_diff
  have hG_an : AnalyticOnNhd ℂ G U :=
    (Complex.analyticOnNhd_iff_differentiableOn hU_open).mpr hG_diff
  have hev : riemannZeta =ᶠ[𝓝 (2 : ℂ)] G := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with z hz
    exact heq_gt1 z hz
  exact hZ_an.eqOn_of_preconnected_of_eventuallyEq hG_an isPreconnected_rightHalfPlane_ne_one
    ⟨by norm_num, by norm_num⟩ hev ⟨hσ, hs1⟩

/-! ## Section 2: the Hurwitz difference series on `0 < Re s` -/

private def hdTerm (u : ℝ) (s : ℂ) (n : ℕ) : ℂ :=
  ((n : ℂ) + (u : ℂ)) ^ (-s) - (((n + 1 : ℕ) : ℂ)) ^ (-s)

private lemma norm_hdTerm_le {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) {s : ℂ} (hσ : 0 ≤ s.re)
    {n : ℕ} (hn : 1 ≤ n) : ‖hdTerm u s n‖ ≤ ‖s‖ * (n : ℝ) ^ (-(s.re + 1)) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have ha : (0 : ℝ) < (n : ℝ) + u := by linarith
  have hab : (n : ℝ) + u ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
  have h := norm_cpow_sub_le ha hab s hσ
  have e1 : (((n : ℝ) + u : ℝ) : ℂ) = (n : ℂ) + (u : ℂ) := by push_cast; ring
  rw [e1, Complex.ofReal_natCast] at h
  refine le_trans h ?_
  have hpow : ((n : ℝ) + u) ^ (-(s.re + 1)) ≤ (n : ℝ) ^ (-(s.re + 1)) :=
    Real.rpow_le_rpow_of_nonpos hn0 (by linarith) (by linarith)
  have hlen : ((n + 1 : ℕ) : ℝ) - ((n : ℝ) + u) ≤ 1 := by push_cast; linarith
  calc ‖s‖ * ((n : ℝ) + u) ^ (-(s.re + 1)) * (((n + 1 : ℕ) : ℝ) - ((n : ℝ) + u))
      ≤ ‖s‖ * (n : ℝ) ^ (-(s.re + 1)) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpow (norm_nonneg _)) hlen
          (sub_nonneg.mpr hab) (by positivity)
    _ = ‖s‖ * (n : ℝ) ^ (-(s.re + 1)) := mul_one _

private lemma norm_hdTerm_zero_le {u : ℝ} (hu0 : 0 < u) (s : ℂ) :
    ‖hdTerm u s 0‖ ≤ u ^ (-s.re) + 1 := by
  have e : hdTerm u s 0 = (u : ℂ) ^ (-s) - 1 := by simp [hdTerm]
  rw [e]
  refine le_trans (norm_sub_le _ _) ?_
  rw [norm_ofReal_cpow_of_pos hu0, Complex.neg_re, norm_one]

private lemma summable_hdBound (c R δ : ℝ) (hδ : 0 < δ) :
    Summable (fun n : ℕ => if n = 0 then c else R * (n : ℝ) ^ (-(δ + 1))) := by
  refine (summable_nat_add_iff 1).mp ?_
  have h : (fun n : ℕ => if n + 1 = 0 then c else R * ((n + 1 : ℕ) : ℝ) ^ (-(δ + 1))) =
      fun n : ℕ => R * ((n + 1 : ℕ) : ℝ) ^ (-(δ + 1)) := by
    funext n
    rw [if_neg (Nat.succ_ne_zero n)]
  rw [h]
  exact ((summable_nat_add_iff 1).mpr
    (Real.summable_nat_rpow.mpr (by linarith : -(δ + 1) < -1))).mul_left R

private lemma norm_hdTerm_le_bound {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) {δ R : ℝ} (hδ : 0 < δ)
    {s : ℂ} (hre : δ < s.re) (hR : ‖s‖ < R) (n : ℕ) :
    ‖hdTerm u s n‖ ≤ if n = 0 then u ^ (-R) + 1 else R * (n : ℝ) ^ (-(δ + 1)) := by
  split_ifs with h
  · subst h
    refine le_trans (norm_hdTerm_zero_le hu0 s) (add_le_add_right ?_ 1)
    have : s.re ≤ R := le_trans (Complex.re_le_abs s) (by rw [← Complex.norm_eq_abs]; exact hR.le)
    exact Real.rpow_le_rpow_of_exponent_ge hu0 hu1 (by linarith)
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr h
    refine le_trans (norm_hdTerm_le hu0 hu1 (by linarith) hn) ?_
    exact mul_le_mul hR.le
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _) (le_trans (norm_nonneg _) hR.le)

private lemma summable_hdTerm {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) {s : ℂ} (hσ : 0 < s.re) :
    Summable (hdTerm u s) :=
  Summable.of_norm_bounded
    (g := fun n : ℕ => if n = 0 then u ^ (-(‖s‖ + 1)) + 1
      else (‖s‖ + 1) * (n : ℝ) ^ (-(s.re / 2 + 1)))
    (summable_hdBound _ _ _ (half_pos hσ))
    (fun n => norm_hdTerm_le_bound hu0 hu1 (half_pos hσ) (half_lt_self hσ) (lt_add_one _) n)

private lemma differentiableOn_hurwitzDiff {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    DifferentiableOn ℂ (hurwitzDiff u) {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  have hs₀' : 0 < s₀.re := hs₀
  have hUopen : IsOpen {s : ℂ | s₀.re / 2 < s.re ∧ ‖s‖ < ‖s₀‖ + 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_norm continuous_const)
  have h : DifferentiableOn ℂ (fun s => ∑' n : ℕ, hdTerm u s n)
      {s : ℂ | s₀.re / 2 < s.re ∧ ‖s‖ < ‖s₀‖ + 1} := by
    refine differentiableOn_tsum_of_summable_norm
      (summable_hdBound (u ^ (-(‖s₀‖ + 1)) + 1) (‖s₀‖ + 1) (s₀.re / 2) (half_pos hs₀'))
      (fun n => ?_) hUopen
      (fun n s hs => norm_hdTerm_le_bound hu0 hu1 (half_pos hs₀') hs.1 hs.2 n)
    intro s _
    have h1 : (n : ℂ) + (u : ℂ) ≠ 0 := by
      have hp : (0 : ℝ) < (n : ℝ) + u := by positivity
      have h' : (((n : ℝ) + u : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
      simpa using h'
    have h2 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    unfold hdTerm
    exact ((differentiableAt_id.neg.const_cpow (Or.inl h1)).sub
      (differentiableAt_id.neg.const_cpow (Or.inl h2))).differentiableWithinAt
  have hmem : s₀ ∈ {s : ℂ | s₀.re / 2 < s.re ∧ ‖s‖ < ‖s₀‖ + 1} :=
    ⟨half_lt_self hs₀', lt_add_one _⟩
  exact (h.differentiableAt (hUopen.mem_nhds hmem)).differentiableWithinAt

private lemma hurwitzZeta_eq_add_hurwitzDiff {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) {s : ℂ}
    (hσ : 0 < s.re) :
    HurwitzZeta.hurwitzZeta (u : UnitAddCircle) s = riemannZeta s + hurwitzDiff u s := by
  have hUopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  let f : ℂ → ℂ := fun z =>
    HurwitzZeta.hurwitzZeta (u : UnitAddCircle) z - HurwitzZeta.hurwitzZeta 0 z
  have hf : AnalyticOnNhd ℂ f {z : ℂ | 0 < z.re} :=
    (Complex.analyticOnNhd_iff_differentiableOn hUopen).mpr
      (HurwitzZeta.differentiable_hurwitzZeta_sub_hurwitzZeta _ _).differentiableOn
  have hg : AnalyticOnNhd ℂ (hurwitzDiff u) {z : ℂ | 0 < z.re} :=
    (Complex.analyticOnNhd_iff_differentiableOn hUopen).mpr
      (differentiableOn_hurwitzDiff hu0 hu1)
  have hpre : IsPreconnected {z : ℂ | 0 < z.re} := (convex_halfSpace_re_gt 0).isPreconnected
  have hev : f =ᶠ[𝓝 (2 : ℂ)] hurwitzDiff u := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with z hz
    have h1 := HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re (a := u) ⟨hu0.le, hu1⟩ hz
    have h2 : HasSum (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ z) (riemannZeta z) := by
      have hsum : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ z) := by
        have h := (summable_nat_add_iff 1).mpr (Complex.summable_one_div_nat_cpow.mpr hz)
        simpa using h
      rw [zeta_eq_tsum_one_div_nat_add_one_cpow hz]
      exact hsum.hasSum
    have h3 := h1.sub h2
    have h4 : (fun n : ℕ => 1 / ((n : ℂ) + (u : ℂ)) ^ z - 1 / ((n : ℂ) + 1) ^ z) =
        hdTerm u z := by
      funext n
      unfold hdTerm
      rw [Complex.cpow_neg, Complex.cpow_neg, one_div, one_div, Nat.cast_add_one]
    rw [h4] at h3
    show HurwitzZeta.hurwitzZeta (u : UnitAddCircle) z - HurwitzZeta.hurwitzZeta 0 z =
      ∑' n : ℕ, hdTerm u z n
    rw [HurwitzZeta.hurwitzZeta_zero]
    exact h3.tsum_eq.symm
  have h2mem : (2 : ℂ) ∈ {z : ℂ | 0 < z.re} := by
    show (0 : ℝ) < (2 : ℂ).re
    norm_num
  have h := hf.eqOn_of_preconnected_of_eventuallyEq hg hpre h2mem hev hσ
  simp only [f, HurwitzZeta.hurwitzZeta_zero] at h
  rw [← h]
  ring

/-! ## Section 3: strip bounds -/

private lemma one_le_log_add_two {t : ℝ} (ht : 3 ≤ t) : 1 ≤ Real.log (t + 2) := by
  have he : Real.exp 1 ≤ t + 2 := by have := Real.exp_one_lt_d9; linarith
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (t + 2) := Real.log_le_log (Real.exp_pos 1) he

private lemma norm_riemannZeta_strip {s : ℂ} (h1 : 1 ≤ s.re) (h3 : s.re ≤ 3)
    (ht : 3 ≤ |s.im|) : ‖riemannZeta s‖ ≤ 6 * Real.log (|s.im| + 2) := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ⌊|s.im|⌋₊ := ⟨_, rfl⟩
  have hM3 : 3 ≤ M := hM ▸ Nat.le_floor (by exact_mod_cast ht)
  have hMt : (M : ℝ) ≤ |s.im| := hM ▸ Nat.floor_le (abs_nonneg _)
  have htM : |s.im| < (M : ℝ) + 1 := hM ▸ Nat.lt_floor_add_one _
  have hs1 : s ≠ 1 := by
    intro h
    rw [h] at ht
    norm_num at ht
  have hσ : 0 < s.re := by linarith
  have hM0 : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hM3' : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM3
  have hhead : ‖∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ (-s)‖ ≤ 1 + Real.log M := by
    refine le_trans (norm_sum_le _ _) ?_
    have hstep : ∀ n ∈ Finset.Icc 1 M, ‖(n : ℂ) ^ (-s)‖ ≤ (n : ℝ)⁻¹ := by
      intro n hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      rw [← Complex.ofReal_natCast, norm_ofReal_cpow_of_pos (by linarith), Complex.neg_re,
        ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    refine le_trans (Finset.sum_le_sum hstep) ?_
    have h := harmonic_le_one_add_log M
    rw [harmonic_eq_sum_Icc] at h
    push_cast at h
    exact h
  have hsec : ‖(M : ℂ) ^ (1 - s) / (s - 1)‖ ≤ 1 / 3 := by
    rw [norm_div, ← Complex.ofReal_natCast, norm_ofReal_cpow_of_pos hM0]
    have hnum : (M : ℝ) ^ (1 - s).re ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by simp; linarith)
    have hden : 3 ≤ ‖s - 1‖ := by
      have h : |(s - 1).im| ≤ ‖s - 1‖ := by
        rw [Complex.norm_eq_abs]; exact Complex.abs_im_le_abs _
      have e : (s - 1).im = s.im := by simp
      rw [e] at h
      linarith
    exact div_le_div₀ zero_le_one hnum (by norm_num) hden
  have htail : ‖∑' k : ℕ, emTerm s (M + k)‖ ≤ 7 / 2 := by
    have hsumm := tsum_nat_rpow_tail_le (M := M) (by omega) hσ
    have hb : ∀ k : ℕ, ‖emTerm s (M + k)‖ ≤ ‖s‖ * ((M + k : ℕ) : ℝ) ^ (-(s.re + 1)) :=
      fun k => norm_emTerm_le (by omega) hσ hs1
    have hsn : Summable (fun k => ‖emTerm s (M + k)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb (hsumm.1.mul_left _)
    refine le_trans (norm_tsum_le_tsum_norm hsn) ?_
    refine le_trans (tsum_le_tsum hb hsn (hsumm.1.mul_left _)) ?_
    rw [tsum_mul_left]
    have hM1 : (1 : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ M - 1)
    have hcast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    have hx : ((M - 1 : ℕ) : ℝ) ^ (-s.re) / s.re ≤ ((M : ℝ) - 1)⁻¹ := by
      have h : ((M - 1 : ℕ) : ℝ) ^ (-s.re) ≤ ((M - 1 : ℕ) : ℝ)⁻¹ := by
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
      rw [← hcast]
      exact le_trans (div_le_self (Real.rpow_nonneg (by positivity) _) h1) h
    have hsnorm : ‖s‖ ≤ (M : ℝ) + 4 := by
      have h := Complex.abs_le_abs_re_add_abs_im s
      rw [← Complex.norm_eq_abs, abs_of_pos hσ] at h
      linarith
    refine le_trans (mul_le_mul hsnorm (le_trans hsumm.2 hx)
      (tsum_nonneg fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)) ?_
    rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]
    linarith
  have hlog : Real.log M ≤ Real.log (|s.im| + 2) := Real.log_le_log hM0 (by linarith)
  have hL := one_le_log_add_two ht
  rw [riemannZeta_eq_sum_add_tsum (M := M) (by omega) hσ hs1]
  refine le_trans (norm_add_le _ _) ?_
  refine le_trans (add_le_add_right (norm_add_le _ _) _) ?_
  linarith

private lemma norm_hurwitzDiff_strip {r : ℕ} (hr : 1 ≤ r) {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1)
    (hur : u⁻¹ ≤ (r : ℝ)) {s : ℂ} (h1 : 1 ≤ s.re) (h3 : s.re ≤ 3) (ht : 3 ≤ |s.im|) :
    ‖hurwitzDiff u s‖ ≤ ((r : ℝ) ^ 3 + 8) * Real.log (|s.im| + 2) := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌊|s.im|⌋₊ := ⟨_, rfl⟩
  have hN3 : 3 ≤ N := hN ▸ Nat.le_floor (by exact_mod_cast ht)
  have hNt : (N : ℝ) ≤ |s.im| := hN ▸ Nat.floor_le (abs_nonneg _)
  have htN : |s.im| < (N : ℝ) + 1 := hN ▸ Nat.lt_floor_add_one _
  have hσ : 0 < s.re := by linarith
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN3' : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
  have hr' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hsum := summable_hdTerm hu0 hu1 hσ
  have hsplit : hurwitzDiff u s = (∑ n ∈ Finset.range (N + 1), hdTerm u s n) +
      ∑' k : ℕ, hdTerm u s (k + (N + 1)) :=
    (sum_add_tsum_nat_add (N + 1) hsum).symm
  have hhead : ‖∑ k ∈ Finset.range N, hdTerm u s (k + 1)‖ ≤ 2 * (1 + Real.log N) := by
    refine le_trans (norm_sum_le _ _) ?_
    have hstep : ∀ k ∈ Finset.range N,
        ‖hdTerm u s (k + 1)‖ ≤ 2 * (((k + 1 : ℕ)) : ℝ)⁻¹ := by
      intro k _
      have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
      have hinv : ((k + 1 : ℕ) : ℝ) ^ (-s.re) ≤ (((k + 1 : ℕ)) : ℝ)⁻¹ := by
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le hk (by linarith)
      have ha : ‖(((k + 1 : ℕ) : ℂ) + (u : ℂ)) ^ (-s)‖ ≤ (((k + 1 : ℕ)) : ℝ)⁻¹ := by
        have e : (((k + 1 : ℕ) : ℂ) + (u : ℂ)) = ((((k + 1 : ℕ) : ℝ) + u : ℝ) : ℂ) := by
          rw [Complex.ofReal_add, Complex.ofReal_natCast]
        rw [e, norm_ofReal_cpow_of_pos (by linarith), Complex.neg_re]
        exact le_trans (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith))
          hinv
      have hb : ‖(((k + 1 + 1 : ℕ)) : ℂ) ^ (-s)‖ ≤ (((k + 1 : ℕ)) : ℝ)⁻¹ := by
        have h2 : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : k + 1 ≤ k + 1 + 1)
        rw [← Complex.ofReal_natCast, norm_ofReal_cpow_of_pos (by linarith), Complex.neg_re]
        exact le_trans (Real.rpow_le_rpow_of_nonpos (by linarith) h2 (by linarith)) hinv
      unfold hdTerm
      refine le_trans (norm_sub_le _ _) ?_
      rw [two_mul]
      exact add_le_add ha hb
    refine le_trans (Finset.sum_le_sum hstep) ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have h := harmonic_le_one_add_log N
    unfold harmonic at h
    push_cast at h ⊢
    exact h
  have hzero : ‖hdTerm u s 0‖ ≤ (r : ℝ) ^ 3 + 1 := by
    refine le_trans (norm_hdTerm_zero_le hu0 s) (add_le_add_right ?_ 1)
    rw [Real.rpow_neg hu0.le, ← Real.inv_rpow hu0.le]
    refine le_trans (Real.rpow_le_rpow (by positivity) hur hσ.le) ?_
    have h3r : (r : ℝ) ^ (3 : ℝ) = (r : ℝ) ^ 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [← h3r]
    exact Real.rpow_le_rpow_of_exponent_le hr' h3
  have htail : ‖∑' k : ℕ, hdTerm u s (k + (N + 1))‖ ≤ 7 / 3 := by
    have hsumm := tsum_nat_rpow_tail_le (M := N + 1) (by omega) hσ
    have hb : ∀ k : ℕ, ‖hdTerm u s (k + (N + 1))‖ ≤
        ‖s‖ * ((N + 1 + k : ℕ) : ℝ) ^ (-(s.re + 1)) := by
      intro k
      rw [show k + (N + 1) = N + 1 + k by omega]
      exact norm_hdTerm_le hu0 hu1 hσ.le (by omega)
    have hsn : Summable (fun k => ‖hdTerm u s (k + (N + 1))‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb (hsumm.1.mul_left _)
    refine le_trans (norm_tsum_le_tsum_norm hsn) ?_
    refine le_trans (tsum_le_tsum hb hsn (hsumm.1.mul_left _)) ?_
    rw [tsum_mul_left]
    have hsub : N + 1 - 1 = N := by omega
    have h2 := hsumm.2
    rw [hsub] at h2
    have hx : (N : ℝ) ^ (-s.re) / s.re ≤ (N : ℝ)⁻¹ := by
      have h : (N : ℝ) ^ (-s.re) ≤ (N : ℝ)⁻¹ := by
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      exact le_trans (div_le_self (Real.rpow_nonneg (by positivity) _) h1) h
    have hsnorm : ‖s‖ ≤ (N : ℝ) + 4 := by
      have h := Complex.abs_le_abs_re_add_abs_im s
      rw [← Complex.norm_eq_abs, abs_of_pos hσ] at h
      linarith
    refine le_trans (mul_le_mul hsnorm (le_trans h2 hx)
      (tsum_nonneg fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)) ?_
    rw [← div_eq_mul_inv, div_le_iff₀ hN0]
    linarith
  have hlog : Real.log N ≤ Real.log (|s.im| + 2) := Real.log_le_log hN0 (by linarith)
  have hL := one_le_log_add_two ht
  have hr3 : (0 : ℝ) ≤ (r : ℝ) ^ 3 := by positivity
  have hmul : (r : ℝ) ^ 3 * 1 ≤ (r : ℝ) ^ 3 * Real.log (|s.im| + 2) :=
    mul_le_mul_of_nonneg_left hL hr3
  rw [hsplit, Finset.sum_range_succ']
  refine le_trans (norm_add_le _ _) ?_
  refine le_trans (add_le_add_right (norm_add_le _ _) _) ?_
  linarith

/-! ## Section 4: Dirichlet L-functions -/

private lemma norm_LFunction_le {r : ℕ} [NeZero r] (ψ : DirichletCharacter ℂ r) {s : ℂ}
    (hσ : 0 < s.re) {P Q : ℝ} (hP : ‖riemannZeta s‖ ≤ P)
    (hQ : ∀ u : ℝ, 0 < u → u ≤ 1 → u⁻¹ ≤ (r : ℝ) → ‖hurwitzDiff u s‖ ≤ Q) :
    ‖DirichletCharacter.LFunction ψ s‖ ≤ (r : ℝ) * (P + Q) := by
  have hr : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr (NeZero.ne r)
  have hr' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < (r : ℝ) := by linarith
  have hZ : ∀ j : ZMod r, ‖HurwitzZeta.hurwitzZeta (ZMod.toAddCircle j) s‖ ≤ P + Q := by
    intro j
    by_cases hj : j = 0
    · rw [hj, map_zero, HurwitzZeta.hurwitzZeta_zero]
      have hQ0 : 0 ≤ Q :=
        le_trans (norm_nonneg _) (hQ 1 one_pos le_rfl (by simpa using hr'))
      linarith
    · have hv : 0 < j.val := Nat.pos_of_ne_zero (fun h => hj ((ZMod.val_eq_zero j).mp h))
      have hv' : (1 : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast hv
      have hu0 : 0 < (j.val : ℝ) / r := div_pos (by linarith) hr0
      have hu1 : (j.val : ℝ) / r ≤ 1 :=
        (div_le_one hr0).mpr (by exact_mod_cast (ZMod.val_lt j).le)
      have huinv : ((j.val : ℝ) / r)⁻¹ ≤ (r : ℝ) := by
        rw [inv_div]
        exact div_le_self hr0.le hv'
      rw [ZMod.toAddCircle_apply, hurwitzZeta_eq_add_hurwitzDiff hu0 hu1 hσ]
      exact le_trans (norm_add_le _ _) (add_le_add hP (hQ _ hu0 hu1 huinv))
  rw [DirichletCharacter.LFunction, ZMod.LFunction, norm_mul]
  have h1 : ‖(r : ℂ) ^ (-s)‖ ≤ 1 := by
    rw [← Complex.ofReal_natCast, norm_ofReal_cpow_of_pos hr0, Complex.neg_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos hr' (by linarith)
  have h2 : ‖∑ j : ZMod r, ψ j * HurwitzZeta.hurwitzZeta (ZMod.toAddCircle j) s‖ ≤
      (r : ℝ) * (P + Q) := by
    refine le_trans (norm_sum_le _ _) ?_
    have hstep : ∀ j ∈ (Finset.univ : Finset (ZMod r)),
        ‖ψ j * HurwitzZeta.hurwitzZeta (ZMod.toAddCircle j) s‖ ≤ P + Q := by
      intro j _
      rw [norm_mul]
      exact le_trans (mul_le_of_le_one_left (norm_nonneg _)
        (DirichletCharacter.norm_le_one ψ j)) (hZ j)
    refine le_trans (Finset.sum_le_sum hstep) ?_
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  exact le_trans (mul_le_of_le_one_left (norm_nonneg _) h1) h2

/-- Main theorem of card `M04B1C`: growth and strip bounds for Dirichlet L-functions. -/
theorem vk_dirichlet_growth (r : ℕ) [NeZero r] :
    VKDirichletGrowthStatement r ∧ VKDirichletStripStatement r := by
  have hr : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr (NeZero.ne r)
  have hr0 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  constructor
  · obtain ⟨A₀, B, hA₀, hB, hdiff, hzeta⟩ := vk_hurwitz_growth
    refine ⟨r * (A₀ + A₀ * r), B, by positivity, hB, fun ψ s h1 h2 ht => ?_⟩
    obtain ⟨X, hX⟩ : ∃ X : ℝ, X = |s.im| ^ (B * (1 - s.re) ^ ((3 : ℝ) / 2)) := ⟨_, rfl⟩
    obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (Real.log |s.im|) ^ ((2 : ℝ) / 3) := ⟨_, rfl⟩
    have hX0 : 0 ≤ X := hX ▸ Real.rpow_nonneg (abs_nonneg _) _
    have hY0 : 0 ≤ Y := hY ▸ Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
    have hZ : ‖riemannZeta s‖ ≤ A₀ * (X * Y) := by
      have h := hzeta s h1 h2 ht
      rw [← hX, ← hY, mul_assoc] at h
      exact h
    have hD : ∀ u : ℝ, 0 < u → u ≤ 1 → u⁻¹ ≤ (r : ℝ) →
        ‖hurwitzDiff u s‖ ≤ A₀ * r * (X * Y) := by
      intro u hu0 hu1 hur
      have h := hdiff u hu0 hu1 s h1 h2 ht
      rw [← hX, ← hY, mul_assoc (A₀ * u⁻¹)] at h
      exact le_trans h (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hur hA₀.le) (mul_nonneg hX0 hY0))
    have h := norm_LFunction_le ψ (s := s) (by linarith) hZ hD
    rw [← hX, ← hY]
    exact le_trans h (le_of_eq (by ring))
  · refine ⟨r * (6 + ((r : ℝ) ^ 3 + 8)), by positivity, 1, fun ψ s h1 h3 ht => ?_⟩
    rw [pow_one]
    have h := norm_LFunction_le ψ (s := s) (by linarith) (norm_riemannZeta_strip h1 h3 ht)
      (fun u hu0 hu1 hur => norm_hurwitzDiff_strip (r := r) hr hu0 hu1 hur h1 h3 ht)
    exact le_trans h (le_of_eq (by ring))

end ErdosDiscrepancy.Impl.BorweinChoiCoons.PrimeSums
