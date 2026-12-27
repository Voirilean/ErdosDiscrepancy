import Mathlib

set_option maxHeartbeats 800000

noncomputable section

open scoped BigOperators

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux



/-- The unit-modulus exponential `e(x) = exp(2π i x)`. -/
def expPhase (x : ℝ) : ℂ := Complex.exp (x * (2 * Real.pi * Complex.I))

/-- The forward difference operator `Δ_h g (x) = g(x+h) - g(x)`. -/
def delta (h : ℕ) (g : ℝ → ℝ) : ℝ → ℝ := fun x => g (x + (h : ℝ)) - g x

/-- Iterated forward differences along a list of shifts. -/
def iterDelta (hs : List ℕ) (g : ℝ → ℝ) : ℝ → ℝ :=
  hs.foldl (fun g h => delta h g) g

/-- The product of the shifts in a list, as a real number. -/
def shiftProd (hs : List ℕ) : ℝ := (hs.map (fun h : ℕ => (h : ℝ))).prod

lemma expPhase_add (x y : ℝ) : expPhase (x + y) = expPhase x * expPhase y := by
  unfold expPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma norm_expPhase (x : ℝ) : ‖expPhase x‖ = 1 := by
  unfold expPhase
  have h : x * (2 * Real.pi * Complex.I) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma norm_expPhase_sub_one_aux (x : ℝ) :
    ‖expPhase x - 1‖ = 2 * |Real.sin (Real.pi * x)| := by
  have hre : (expPhase x - 1).re = Real.cos (2 * Real.pi * x) - 1 := by
    unfold expPhase
    have h : x * (2 * Real.pi * Complex.I) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h, Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re]
  have him : (expPhase x - 1).im = Real.sin (2 * Real.pi * x) := by
    unfold expPhase
    have h : x * (2 * Real.pi * Complex.I) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h, Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.one_im, sub_zero]
  have hsq : ‖expPhase x - 1‖ ^ 2 = (2 * |Real.sin (Real.pi * x)|) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    rw [Complex.normSq_apply, hre, him]
    have hcos : Real.cos (2 * Real.pi * x) = 2 * Real.cos (Real.pi * x) ^ 2 - 1 := by
      have := Real.cos_two_mul (Real.pi * x)
      have harg : 2 * (Real.pi * x) = 2 * Real.pi * x := by ring
      rw [harg] at this
      exact this
    have hsin : Real.sin (2 * Real.pi * x) = 2 * Real.sin (Real.pi * x) * Real.cos (Real.pi * x) := by
      have := Real.sin_two_mul (Real.pi * x)
      have harg : 2 * (Real.pi * x) = 2 * Real.pi * x := by ring
      rw [harg] at this
      exact this
    have hs : Real.sin (Real.pi * x) ^ 2 + Real.cos (Real.pi * x) ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq (Real.pi * x)
    rw [hcos, hsin]
    rw [mul_pow, sq_abs]
    nlinarith [hs]
  have hleft : 0 ≤ ‖expPhase x - 1‖ := norm_nonneg _
  have hright : 0 ≤ 2 * |Real.sin (Real.pi * x)| := by positivity
  exact (sq_eq_sq₀ hleft hright).mp hsq

lemma abs_sin_pi_eq (x : ℝ) (hx : |x| ≤ 1 / 2) :
    |Real.sin (Real.pi * x)| = Real.sin (Real.pi * |x|) := by
  rcases le_total 0 x with hx0 | hx0
  · rw [abs_of_nonneg hx0]
    apply abs_of_nonneg
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · exact mul_nonneg Real.pi_pos.le hx0
    · have : x ≤ 1 / 2 := by simpa [abs_of_nonneg hx0] using hx
      nlinarith [Real.pi_pos]
  · have hnegx : 0 ≤ -x := by linarith
    have hxle : -x ≤ 1 / 2 := by
      have hx' : -x = |x| := by rw [abs_of_nonpos hx0]
      simpa [hx'] using hx
    have hsinpos : 0 ≤ Real.sin (Real.pi * (-x)) := by
      apply Real.sin_nonneg_of_nonneg_of_le_pi
      · exact mul_nonneg Real.pi_pos.le hnegx
      · nlinarith [Real.pi_pos]
    have hneg : Real.sin (Real.pi * x) = - Real.sin (Real.pi * (-x)) := by
      have h : Real.pi * x = -(Real.pi * (-x)) := by ring
      rw [h, Real.sin_neg]
    have habs : |Real.sin (Real.pi * x)| = Real.sin (Real.pi * (-x)) := by
      rw [hneg, abs_neg, abs_of_nonneg hsinpos]
    rw [habs, abs_of_nonpos hx0]

lemma norm_expPhase_sub_one (x : ℝ) :
    ‖expPhase x - 1‖ = 2 * |Real.sin (Real.pi * x)| :=
  norm_expPhase_sub_one_aux x

lemma four_mul_abs_le_norm_expPhase_sub_one {x : ℝ} (hx : |x| ≤ 1 / 2) :
    4 * |x| ≤ ‖expPhase x - 1‖ := by
  rw [norm_expPhase_sub_one, abs_sin_pi_eq x hx]
  have hx0 : 0 ≤ |x| := abs_nonneg x
  have hpi_le : Real.pi * |x| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hsin := Real.mul_le_sin (mul_nonneg Real.pi_pos.le hx0) hpi_le
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have heq : 2 / Real.pi * (Real.pi * |x|) = 2 * |x| := by
    field_simp [hpi_ne]
    ring
  rw [heq] at hsin
  nlinarith

lemma norm_expPhase_sub_le (x y : ℝ) :
    ‖expPhase x - expPhase y‖ ≤ 2 * Real.pi * |x - y| := by
  have hdecomp : expPhase x - expPhase y = expPhase y * (expPhase (x - y) - 1) := by
    rw [mul_sub, mul_one, ← expPhase_add]
    congr 2
    ring
  rw [hdecomp, norm_mul, norm_expPhase, one_mul, norm_expPhase_sub_one]
  have hsin : |Real.sin (Real.pi * (x - y))| ≤ |Real.pi * (x - y)| :=
    Real.abs_sin_le_abs (x := Real.pi * (x - y))
  have habs : |Real.pi * (x - y)| = Real.pi * |x - y| := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
  rw [habs] at hsin
  nlinarith [Real.pi_pos, abs_nonneg (x - y)]



-- === Delta sequence and first-derivative-test ingredients ===

/-- The forward increment `δ_i = g(A+i+1) - g(A+i)`. -/
def deltaSeq (g : ℝ → ℝ) (A : ℕ) : ℕ → ℝ := fun i =>
  g (((A + i + 1 : ℕ) : ℝ)) - g (((A + i : ℕ) : ℝ))

lemma continuousOn_deriv_Ioo {g : ℝ → ℝ} {A B : ℝ}
    (h : ContDiffOn ℝ 1 g (Set.Icc A B)) :
    ContinuousOn (deriv g) (Set.Ioo A B) := by
  have h1 : ContDiffOn ℝ 1 g (Set.Ioo A B) := h.mono Set.Ioo_subset_Icc_self
  have hopen : IsOpen (Set.Ioo A B) := isOpen_Ioo
  have h1' : ContDiffOn ℝ ((0 : WithTop ℕ∞) + 1) g (Set.Ioo A B) := by
    simpa using h1
  have h2 : ContDiffOn ℝ (0 : WithTop ℕ∞) (deriv g) (Set.Ioo A B) :=
    ((contDiffOn_succ_iff_deriv_of_isOpen (𝕜 := ℝ) (n := (0 : WithTop ℕ∞)) hopen).mp h1').2.2
  exact h2.continuousOn

lemma exists_deltaSeq_deriv {g : ℝ → ℝ} {A B : ℕ}
    (hCD : ContDiffOn ℝ 1 g (Set.Icc (A : ℝ) (B : ℝ)))
    {i : ℕ} (hi : i < B - A) :
    ∃ ξ ∈ Set.Ioo (((A + i : ℕ) : ℝ)) (((A + i + 1 : ℕ) : ℝ)),
      deriv g ξ = deltaSeq g A i := by
  have hpos : 0 < B - A := lt_of_le_of_lt (Nat.zero_le i) hi
  have hABlt : A < B := Nat.lt_of_sub_pos hpos
  have hAB : A ≤ B := le_of_lt hABlt
  have hi1 : i + 1 ≤ B - A := Nat.succ_le_of_lt hi
  have hAiB : A + (i + 1) ≤ B := by
    have h := (Nat.le_sub_iff_add_le hAB).mp hi1
    omega
  have h1 : A ≤ A + i := by omega
  have h2 : A + i + 1 ≤ B := by omega
  let a : ℝ := ((A + i : ℕ) : ℝ)
  let b : ℝ := ((A + i + 1 : ℕ) : ℝ)
  have hab : a < b := by
    dsimp [a, b]
    exact_mod_cast (by omega : A + i < A + i + 1)
  have hsub : Set.Icc a b ⊆ Set.Icc (A : ℝ) (B : ℝ) := by
    apply Set.Icc_subset_Icc
    · dsimp [a]; exact_mod_cast h1
    · dsimp [b]; exact_mod_cast h2
  have hcont : ContinuousOn g (Set.Icc a b) := (hCD.mono hsub).continuousOn
  have hsubdiff : Set.Ioo a b ⊆ Set.Icc (A : ℝ) (B : ℝ) :=
    Set.Ioo_subset_Icc_self.trans hsub
  have hdiff : DifferentiableOn ℝ g (Set.Ioo a b) :=
    (hCD.mono hsubdiff).differentiableOn le_rfl
  obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_slope g hab hcont hdiff
  refine ⟨c, hc, ?_⟩
  have hba : b - a = 1 := by
    dsimp [a, b]
    push_cast
    ring
  rw [hba] at hderiv
  simpa [a, b, deltaSeq] using hderiv

lemma deltaSeq_bounds {g : ℝ → ℝ} {A B : ℕ} {ρ : ℝ}
    (hCD : ContDiffOn ℝ 1 g (Set.Icc (A : ℝ) (B : ℝ)))
    (hlower : ∀ x ∈ Set.Icc (A : ℝ) (B : ℝ), ρ ≤ |deriv g x|)
    (hupper : ∀ x ∈ Set.Icc (A : ℝ) (B : ℝ), |deriv g x| ≤ 1 / 2)
    {i : ℕ} (hi : i < B - A) :
    ρ ≤ |deltaSeq g A i| ∧ |deltaSeq g A i| ≤ 1 / 2 := by
  obtain ⟨ξ, hξ, hder⟩ := exists_deltaSeq_deriv (A := A) (B := B) hCD hi
  have hpos : 0 < B - A := lt_of_le_of_lt (Nat.zero_le i) hi
  have hABlt : A < B := Nat.lt_of_sub_pos hpos
  have hAB : A ≤ B := le_of_lt hABlt
  have hi1 : i + 1 ≤ B - A := Nat.succ_le_of_lt hi
  have hAiB : A + (i + 1) ≤ B := by
    have h := (Nat.le_sub_iff_add_le hAB).mp hi1
    omega
  have h1 : A ≤ A + i := by omega
  have h2 : A + i + 1 ≤ B := by omega
  have hξ1 : (A : ℝ) + (i : ℝ) < ξ := by
    have h := hξ.1; push_cast at h; linarith
  have hξ2 : ξ < (A : ℝ) + (i : ℝ) + 1 := by
    have h := hξ.2; push_cast at h; linarith
  have h2real : (A : ℝ) + (i : ℝ) + 1 ≤ (B : ℝ) := by
    have h : ((A + i + 1 : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast h2
    push_cast at h
    linarith
  have hi_nonneg : (0 : ℝ) ≤ (i : ℝ) := by positivity
  have hξIcc : ξ ∈ Set.Icc (A : ℝ) (B : ℝ) := by
    constructor <;> linarith
  rw [← hder]
  exact ⟨hlower ξ hξIcc, hupper ξ hξIcc⟩

lemma abs_deltaSeq_succ_ge_of_mono {g : ℝ → ℝ} {A B : ℕ}
    (hCD : ContDiffOn ℝ 1 g (Set.Icc (A : ℝ) (B : ℝ)))
    (hmono : MonotoneOn (fun x => |deriv g x|) (Set.Icc (A : ℝ) (B : ℝ)))
    {i : ℕ} (hi : i + 1 < B - A) :
    |deltaSeq g A i| ≤ |deltaSeq g A (i + 1)| := by
  have hi0 : i < B - A := by omega
  obtain ⟨ξ, hξ, hder⟩ := exists_deltaSeq_deriv (A := A) (B := B) hCD hi0
  obtain ⟨η, hη, hderη⟩ := exists_deltaSeq_deriv (A := A) (B := B) hCD hi
  have hpos : 0 < B - A := lt_of_le_of_lt (Nat.zero_le i) hi0
  have hABlt : A < B := Nat.lt_of_sub_pos hpos
  have hAB : A ≤ B := le_of_lt hABlt
  have hi2le : i + 2 ≤ B - A := by omega
  have h2 : A + i + 1 ≤ B := by
    have h := (Nat.le_sub_iff_add_le hAB).mp hi0
    omega
  have h3 : A + (i + 1) + 1 ≤ B := by
    have h := (Nat.le_sub_iff_add_le hAB).mp hi2le
    omega
  have hξ1 : (A : ℝ) + (i : ℝ) < ξ := by
    have h := hξ.1; push_cast at h; linarith
  have hξ2 : ξ < (A : ℝ) + (i : ℝ) + 1 := by
    have h := hξ.2; push_cast at h; linarith
  have hη1 : (A : ℝ) + (i : ℝ) + 1 < η := by
    have h := hη.1; push_cast at h; linarith
  have hη2 : η < (A : ℝ) + (i : ℝ) + 2 := by
    have h := hη.2; push_cast at h; linarith
  have h2real : (A : ℝ) + (i : ℝ) + 1 ≤ (B : ℝ) := by
    have h : ((A + i + 1 : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast h2
    push_cast at h
    linarith
  have h3real : (A : ℝ) + (i : ℝ) + 2 ≤ (B : ℝ) := by
    have h : ((A + (i + 1) + 1 : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast h3
    push_cast at h
    linarith
  have hξIcc : ξ ∈ Set.Icc (A : ℝ) (B : ℝ) := by
    constructor <;> linarith
  have hηIcc : η ∈ Set.Icc (A : ℝ) (B : ℝ) := by
    constructor <;> linarith
  have hξη : ξ ≤ η := by linarith
  have hle := hmono hξIcc hηIcc hξη
  simpa only [hder, hderη] using hle

lemma abs_deltaSeq_succ_le_of_anti {g : ℝ → ℝ} {A B : ℕ}
    (hCD : ContDiffOn ℝ 1 g (Set.Icc (A : ℝ) (B : ℝ)))
    (hanti : AntitoneOn (fun x => |deriv g x|) (Set.Icc (A : ℝ) (B : ℝ)))
    {i : ℕ} (hi : i + 1 < B - A) :
    |deltaSeq g A (i + 1)| ≤ |deltaSeq g A i| := by
  have hi0 : i < B - A := by omega
  obtain ⟨ξ, hξ, hder⟩ := exists_deltaSeq_deriv (A := A) (B := B) hCD hi0
  obtain ⟨η, hη, hderη⟩ := exists_deltaSeq_deriv (A := A) (B := B) hCD hi
  have hpos : 0 < B - A := lt_of_le_of_lt (Nat.zero_le i) hi0
  have hABlt : A < B := Nat.lt_of_sub_pos hpos
  have hAB : A ≤ B := le_of_lt hABlt
  have hi2le : i + 2 ≤ B - A := by omega
  have h2 : A + i + 1 ≤ B := by
    have h := (Nat.le_sub_iff_add_le hAB).mp hi0
    omega
  have h3 : A + (i + 1) + 1 ≤ B := by
    have h := (Nat.le_sub_iff_add_le hAB).mp hi2le
    omega
  have hξ1 : (A : ℝ) + (i : ℝ) < ξ := by
    have h := hξ.1; push_cast at h; linarith
  have hξ2 : ξ < (A : ℝ) + (i : ℝ) + 1 := by
    have h := hξ.2; push_cast at h; linarith
  have hη1 : (A : ℝ) + (i : ℝ) + 1 < η := by
    have h := hη.1; push_cast at h; linarith
  have hη2 : η < (A : ℝ) + (i : ℝ) + 2 := by
    have h := hη.2; push_cast at h; linarith
  have h2real : (A : ℝ) + (i : ℝ) + 1 ≤ (B : ℝ) := by
    have h : ((A + i + 1 : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast h2
    push_cast at h
    linarith
  have h3real : (A : ℝ) + (i : ℝ) + 2 ≤ (B : ℝ) := by
    have h : ((A + (i + 1) + 1 : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast h3
    push_cast at h
    linarith
  have hξIcc : ξ ∈ Set.Icc (A : ℝ) (B : ℝ) := by
    constructor <;> linarith
  have hηIcc : η ∈ Set.Icc (A : ℝ) (B : ℝ) := by
    constructor <;> linarith
  have hξη : ξ ≤ η := by linarith
  have hle := hanti hξIcc hηIcc hξη
  simpa only [hder, hderη] using hle

lemma deltaSeq_mul_pos_succ {g : ℝ → ℝ} {A B : ℕ} {ρ : ℝ}
    (hCD : ContDiffOn ℝ 1 g (Set.Icc (A : ℝ) (B : ℝ)))
    (hρ : 0 < ρ)
    (hlower : ∀ x ∈ Set.Icc (A : ℝ) (B : ℝ), ρ ≤ |deriv g x|)
    (hupper : ∀ x ∈ Set.Icc (A : ℝ) (B : ℝ), |deriv g x| ≤ 1 / 2)
    {i : ℕ} (hi : i + 1 < B - A) :
    0 < deltaSeq g A i * deltaSeq g A (i + 1) := by
  have hi0 : i < B - A := by omega
  have hboundi := (deltaSeq_bounds hCD hlower hupper hi0).1
  have hboundj := (deltaSeq_bounds hCD hlower hupper hi).1
  have hne_i : deltaSeq g A i ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hboundi; linarith
  have hne_j : deltaSeq g A (i + 1) ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hboundj; linarith
  by_contra hnot
  have hprodne : deltaSeq g A i * deltaSeq g A (i + 1) ≠ 0 := mul_ne_zero hne_i hne_j
  have hprodneg : deltaSeq g A i * deltaSeq g A (i + 1) < 0 :=
    lt_of_le_of_ne (le_of_not_gt hnot) hprodne
  obtain ⟨ξ, hξ, hder⟩ := exists_deltaSeq_deriv (A := A) (B := B) hCD hi0
  obtain ⟨η, hη, hderη⟩ := exists_deltaSeq_deriv (A := A) (B := B) hCD hi
  have hpos : 0 < B - A := lt_of_le_of_lt (Nat.zero_le i) hi0
  have hABlt : A < B := Nat.lt_of_sub_pos hpos
  have hAB : A ≤ B := le_of_lt hABlt
  have hi2le : i + 2 ≤ B - A := by omega
  have h2 : A + i + 1 ≤ B := by
    have h := (Nat.le_sub_iff_add_le hAB).mp hi0
    omega
  have h3 : A + (i + 1) + 1 ≤ B := by
    have h := (Nat.le_sub_iff_add_le hAB).mp hi2le
    omega
  have hξ1 : (A : ℝ) + (i : ℝ) < ξ := by
    have h := hξ.1; push_cast at h; linarith
  have hξ2 : ξ < (A : ℝ) + (i : ℝ) + 1 := by
    have h := hξ.2; push_cast at h; linarith
  have hη1 : (A : ℝ) + (i : ℝ) + 1 < η := by
    have h := hη.1; push_cast at h; linarith
  have hη2 : η < (A : ℝ) + (i : ℝ) + 2 := by
    have h := hη.2; push_cast at h; linarith
  have h2real : (A : ℝ) + (i : ℝ) + 1 ≤ (B : ℝ) := by
    have h : ((A + i + 1 : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast h2
    push_cast at h
    linarith
  have h3real : (A : ℝ) + (i : ℝ) + 2 ≤ (B : ℝ) := by
    have h : ((A + (i + 1) + 1 : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast h3
    push_cast at h
    linarith
  have hξIoo : ξ ∈ Set.Ioo (A : ℝ) (B : ℝ) := by
    constructor <;> linarith
  have hηIoo : η ∈ Set.Ioo (A : ℝ) (B : ℝ) := by
    constructor <;> linarith
  have hξη : ξ < η := by linarith
  have hcont := continuousOn_deriv_Ioo hCD
  have hsub : Set.Icc ξ η ⊆ Set.Ioo (A : ℝ) (B : ℝ) := by
    intro x hx
    exact ⟨lt_of_lt_of_le hξIoo.1 hx.1, lt_of_le_of_lt hx.2 hηIoo.2⟩
  have hcontI := hcont.mono hsub
  have hzero : ∃ c ∈ Set.Icc ξ η, deriv g c = 0 := by
    rcases (mul_neg_iff.mp hprodneg) with ⟨hpi, hnj⟩ | ⟨hni, hpj⟩
    · have h0mem : (0 : ℝ) ∈ Set.Icc (deriv g η) (deriv g ξ) := by
        constructor
        · rw [hderη]; linarith
        · rw [hder]; linarith
      have := (intermediate_value_Icc' (le_of_lt hξη) hcontI) h0mem
      simpa using this
    · have h0mem : (0 : ℝ) ∈ Set.Icc (deriv g ξ) (deriv g η) := by
        constructor
        · rw [hder]; linarith
        · rw [hderη]; linarith
      have := (intermediate_value_Icc (le_of_lt hξη) hcontI) h0mem
      simpa using this
  obtain ⟨c, hcI, hc0⟩ := hzero
  have hcIcc : c ∈ Set.Icc (A : ℝ) (B : ℝ) := by
    have hcsub := hsub hcI
    exact ⟨le_of_lt hcsub.1, le_of_lt hcsub.2⟩
  have hlow := hlower c hcIcc
  rw [hc0, abs_zero] at hlow
  linarith



-- === Difference estimates for the Abel weights ===

lemma abs_sub_eq_abs_abs_sub_of_mul_pos {a b : ℝ} (h : 0 < a * b) :
    |a - b| = |(|a| - |b|)| := by
  rcases lt_trichotomy a 0 with ha | ha | ha
  · have hb : b < 0 := by
      by_contra hb
      push_neg at hb
      have hle : a * b ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_lt ha) hb
      linarith
    rw [abs_of_neg ha, abs_of_neg hb]
    have hrew : -a - -b = -(a - b) := by ring
    rw [hrew, abs_neg]
  · subst ha
    simp at h
  · have hb : 0 < b := by
      by_contra hb
      push_neg at hb
      have hle : a * b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt ha) hb
      linarith
    rw [abs_of_pos ha, abs_of_pos hb]

lemma abs_sub_div_eq {a b : ℝ} (h : 0 < a * b) :
    |a - b| / (|a| * |b|) = |(1 / |a| - 1 / |b|)| := by
  have ha0 : |a| ≠ 0 := by
    intro h0; rw [abs_eq_zero.mp h0] at h; simp at h
  have hb0 : |b| ≠ 0 := by
    intro h0; rw [abs_eq_zero.mp h0] at h; simp at h
  have h1 : 1 / |a| - 1 / |b| = (|b| - |a|) / (|a| * |b|) := by
    field_simp [ha0, hb0]
  rw [h1, abs_div]
  have hdenpos : 0 < |a| * |b| := by
    have : 0 < |a| := abs_pos.mpr (by intro h0; rw [h0] at h; simp at h)
    have : 0 < |b| := abs_pos.mpr (by intro h0; rw [h0] at h; simp at h)
    positivity
  rw [abs_of_pos hdenpos, abs_sub_comm (|b|) (|a|)]
  rw [← abs_sub_eq_abs_abs_sub_of_mul_pos h]

def zOf (x : ℝ) : ℂ := expPhase x * (expPhase x - 1)⁻¹

lemma norm_zOf_sub_le {a b ρ : ℝ} (hρ : 0 < ρ)
    (ha : ρ ≤ |a|) (hb : ρ ≤ |b|)
    (ha2 : |a| ≤ 1 / 2) (hb2 : |b| ≤ 1 / 2)
    (hab : 0 < a * b) :
    ‖zOf a - zOf b‖ ≤ (Real.pi / 8) * |(1 / |a| - 1 / |b|)| := by
  have hapos : 0 < |a| := lt_of_lt_of_le hρ ha
  have hbpos : 0 < |b| := lt_of_lt_of_le hρ hb
  have hA_ne : expPhase a - 1 ≠ 0 := by
    intro h0
    have hlow := four_mul_abs_le_norm_expPhase_sub_one ha2
    rw [h0, norm_zero] at hlow
    nlinarith [hapos]
  have hB_ne : expPhase b - 1 ≠ 0 := by
    intro h0
    have hlow := four_mul_abs_le_norm_expPhase_sub_one hb2
    rw [h0, norm_zero] at hlow
    nlinarith [hbpos]
  have hz : zOf a - zOf b =
      (expPhase b - expPhase a) / ((expPhase a - 1) * (expPhase b - 1)) := by
    unfold zOf
    field_simp [hA_ne, hB_ne]
    ring
  have hnum : ‖expPhase b - expPhase a‖ ≤ 2 * Real.pi * |a - b| := by
    have := norm_expPhase_sub_le b a
    rw [abs_sub_comm b a] at this
    exact this
  have hA_low : 4 * |a| ≤ ‖expPhase a - 1‖ :=
    four_mul_abs_le_norm_expPhase_sub_one ha2
  have hB_low : 4 * |b| ≤ ‖expPhase b - 1‖ :=
    four_mul_abs_le_norm_expPhase_sub_one hb2
  have hden_low : (4 * |a|) * (4 * |b|) ≤
      ‖expPhase a - 1‖ * ‖expPhase b - 1‖ :=
    mul_le_mul hA_low hB_low (by positivity) (norm_nonneg _)
  have hd0 : 0 < (4 * |a|) * (4 * |b|) := by positivity
  have hratio : ‖expPhase b - expPhase a‖ /
      (‖expPhase a - 1‖ * ‖expPhase b - 1‖)
      ≤ (2 * Real.pi * |a - b|) / ((4 * |a|) * (4 * |b|)) := by
    apply div_le_div₀
    · positivity
    · exact hnum
    · exact hd0
    · exact hden_low
  calc
    ‖zOf a - zOf b‖ = ‖(expPhase b - expPhase a) /
        ((expPhase a - 1) * (expPhase b - 1))‖ := by rw [hz]
    _ = ‖expPhase b - expPhase a‖ /
          (‖expPhase a - 1‖ * ‖expPhase b - 1‖) := by
          rw [norm_div, norm_mul]
    _ ≤ (2 * Real.pi * |a - b|) / ((4 * |a|) * (4 * |b|)) := hratio
    _ = (Real.pi / 8) * (|a - b| / (|a| * |b|)) := by
          field_simp [ne_of_gt hapos, ne_of_gt hbpos]
          ring
    _ = (Real.pi / 8) * |(1 / |a| - 1 / |b|)| := by
          rw [abs_sub_div_eq hab]

lemma sum_range_abs_sub_of_antitone {u : ℕ → ℝ} {N : ℕ}
    (h : ∀ i < N, u (i + 1) ≤ u i) :
    ∑ i ∈ Finset.range N, |u i - u (i + 1)| = u 0 - u N := by
  have hsum : ∑ i ∈ Finset.range N, (u i - u (i + 1)) = u 0 - u N := by
    have h1 := Finset.sum_range_sub u N
    have hneg : ∑ i ∈ Finset.range N, (u i - u (i + 1))
        = -∑ i ∈ Finset.range N, (u (i + 1) - u i) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    rw [hneg, h1]
    ring
  rw [← hsum]
  apply Finset.sum_congr rfl
  intro i hi
  have hiN : i < N := Finset.mem_range.mp hi
  rw [abs_of_nonneg]
  linarith [h i hiN]

lemma sum_range_abs_sub_of_monotone {u : ℕ → ℝ} {N : ℕ}
    (h : ∀ i < N, u i ≤ u (i + 1)) :
    ∑ i ∈ Finset.range N, |u i - u (i + 1)| = u N - u 0 := by
  have hsum : ∑ i ∈ Finset.range N, (u (i + 1) - u i) = u N - u 0 :=
    Finset.sum_range_sub u N
  have hneg : ∑ i ∈ Finset.range N, |u i - u (i + 1)|
      = ∑ i ∈ Finset.range N, (u (i + 1) - u i) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hiN : i < N := Finset.mem_range.mp hi
    rw [abs_of_nonpos]
    · ring
    · linarith [h i hiN]
  rw [hneg, hsum]



/-- Hypothesis of the Kusmin–Landau first derivative test:
`ρ > 0`, `g` is `C¹` on `[A,B]`, `|g'|` is monotone (either direction), and
`ρ ≤ |g'| ≤ 1/2` on `[A,B]`. -/
def KLPhase (g : ℝ → ℝ) (A B : ℕ) (ρ : ℝ) : Prop :=
  0 < ρ ∧
  ContDiffOn ℝ 1 g (Set.Icc (A : ℝ) (B : ℝ)) ∧
  (MonotoneOn (fun x => |deriv g x|) (Set.Icc (A : ℝ) (B : ℝ)) ∨
    AntitoneOn (fun x => |deriv g x|) (Set.Icc (A : ℝ) (B : ℝ))) ∧
  (∀ x ∈ Set.Icc (A : ℝ) (B : ℝ), ρ ≤ |deriv g x|) ∧
  (∀ x ∈ Set.Icc (A : ℝ) (B : ℝ), |deriv g x| ≤ 1 / 2)

/-- Kusmin–Landau first derivative test. -/
def KusminLandauStatement : Prop :=
  ∀ (g : ℝ → ℝ) (A B : ℕ) (ρ : ℝ), KLPhase g A B ρ →
    ‖∑ n ∈ Finset.Ioc A B, expPhase (g n)‖ ≤ 16 / ρ

lemma norm_zOf_le {x ρ : ℝ} (hρ : 0 < ρ) (hx : ρ ≤ |x|) (hx2 : |x| ≤ 1 / 2) :
    ‖zOf x‖ ≤ 1 / (4 * ρ) := by
  have hxpos : 0 < |x| := lt_of_lt_of_le hρ hx
  have hlow := four_mul_abs_le_norm_expPhase_sub_one hx2
  have hden_pos : 0 < ‖expPhase x - 1‖ := by nlinarith
  have hden_ge : 4 * ρ ≤ ‖expPhase x - 1‖ := by nlinarith
  have hnorm : ‖zOf x‖ = 1 / ‖expPhase x - 1‖ := by
    unfold zOf
    rw [norm_mul, norm_expPhase, one_mul, norm_inv, one_div]
  rw [hnorm]
  exact one_div_le_one_div_of_le (by positivity) hden_ge

theorem kusmin_landau_aux : KusminLandauStatement := by
  intro g A B ρ hKL
  rcases hKL with ⟨hρpos, hCD, hmonoOr, hlower, hupper⟩
  by_cases hBA : B ≤ A
  · have hempty : Finset.Ioc A B = ∅ := Finset.Ioc_eq_empty_iff.mpr (by omega)
    rw [hempty]
    simp only [Finset.sum_empty, norm_zero]
    have hpos : 0 < 16 / ρ := by positivity
    linarith
  have hABlt : A < B := by omega
  have hAB : A ≤ B := le_of_lt hABlt
  let M : ℕ := B - A
  have hMpos : 0 < M := by dsimp [M]; omega
  have hMge1 : 1 ≤ M := hMpos
  let δ : ℕ → ℝ := deltaSeq g A
  let E : ℕ → ℂ := fun i => expPhase (g (((A + i : ℕ) : ℝ)))
  let z : ℕ → ℂ := fun i => zOf (δ i)
  let u : ℕ → ℝ := fun i => 1 / |δ i|
  have hbounds : ∀ i < M, ρ ≤ |δ i| ∧ |δ i| ≤ 1 / 2 := by
    intro i hi
    have hi' : i < B - A := by simpa [M] using hi
    exact deltaSeq_bounds hCD hlower hupper hi'
  have hδ_lower : ∀ i < M, ρ ≤ |δ i| := fun i hi => (hbounds i hi).1
  have hδ_upper : ∀ i < M, |δ i| ≤ 1 / 2 := fun i hi => (hbounds i hi).2
  have hE_norm : ∀ i, ‖E i‖ = 1 := by
    intro i
    dsimp [E]
    exact norm_expPhase _
  have hE_rec : ∀ i, E (i + 1) = E i * expPhase (δ i) := by
    intro i
    dsimp [E, δ, deltaSeq]
    rw [← expPhase_add]
    congr 1
    ring
  have hden_ne : ∀ i < M, expPhase (δ i) - 1 ≠ 0 := by
    intro i hi
    have hlow := four_mul_abs_le_norm_expPhase_sub_one (hδ_upper i hi)
    have hpos : 0 < |δ i| := lt_of_lt_of_le hρpos (hδ_lower i hi)
    intro h0
    rw [h0, norm_zero] at hlow
    nlinarith
  let ΔE : ℕ → ℂ := fun i => E (i + 1) - E i
  have hterm : ∀ i, i < M → z i • ΔE i = E (i + 1) := by
    intro i hi
    have hden := hden_ne i hi
    have hrec := hE_rec i
    dsimp [ΔE]
    have hsub : E (i + 1) - E i = E i * (expPhase (δ i) - 1) := by
      rw [hrec]; ring
    rw [hsub]
    dsimp [z, zOf]
    have hcancel : expPhase (δ i) * (expPhase (δ i) - 1)⁻¹ *
        (E i * (expPhase (δ i) - 1)) = E i * expPhase (δ i) := by
      rw [show expPhase (δ i) * (expPhase (δ i) - 1)⁻¹ *
          (E i * (expPhase (δ i) - 1)) =
          E i * (expPhase (δ i) * ((expPhase (δ i) - 1)⁻¹ * (expPhase (δ i) - 1))) by ring]
      rw [inv_mul_cancel₀ hden, mul_one]
    rw [hcancel]
    exact hrec.symm
  have htarget_eq : ∑ n ∈ Finset.Ioc A B, expPhase (g n)
      = ∑ i ∈ Finset.range M, E (i + 1) := by
    have hIoc : Finset.Ioc A B = Finset.Ico (A + 1) (B + 1) := by
      ext n
      simp only [Finset.mem_Ioc, Finset.mem_Ico]
      omega
    rw [hIoc, Finset.sum_Ico_eq_sum_range]
    have hlen : B + 1 - (A + 1) = M := by dsimp [M]; omega
    rw [hlen]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [E]
    have harg : A + 1 + i = A + (i + 1) := by omega
    rw [harg]
  have hsum_left : ∑ i ∈ Finset.range M, z i • ΔE i
      = ∑ i ∈ Finset.range M, E (i + 1) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact hterm i (Finset.mem_range.mp hi)
  have hparts' : ∑ i ∈ Finset.range M, z i • ΔE i
      = z (M - 1) * (E M - E 0)
        - ∑ i ∈ Finset.range (M - 1), (z (i + 1) - z i) * (E (i + 1) - E 0) := by
    have hp := Finset.sum_range_by_parts z ΔE M
    rw [hp]
    simp only [smul_eq_mul]
    have hcum : ∑ i ∈ Finset.range M, ΔE i = E M - E 0 :=
      Finset.sum_range_sub E M
    rw [hcum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_range_sub E (i + 1)]
  have htarget_rep : ∑ n ∈ Finset.Ioc A B, expPhase (g n)
      = z (M - 1) * (E M - E 0)
        - ∑ i ∈ Finset.range (M - 1), (z (i + 1) - z i) * (E (i + 1) - E 0) := by
    rw [htarget_eq, ← hsum_left, hparts']
  have hEnorm_sub : ∀ i, ‖E (i + 1) - E 0‖ ≤ 2 := by
    intro i
    have h := norm_sub_le (E (i + 1)) (E 0)
    rw [hE_norm, hE_norm] at h
    norm_num at h
    exact h
  have hEnd_sub : ‖E M - E 0‖ ≤ 2 := by
    have h := norm_sub_le (E M) (E 0)
    rw [hE_norm, hE_norm] at h
    norm_num at h
    exact h
  have hz_end : ‖z (M - 1)‖ ≤ 1 / (4 * ρ) := by
    have hidx : M - 1 < M := by omega
    exact norm_zOf_le hρpos (hδ_lower (M - 1) hidx) (hδ_upper (M - 1) hidx)
  have hvar : ∑ i ∈ Finset.range (M - 1), ‖z i - z (i + 1)‖ ≤ Real.pi / 8 * (1 / ρ) := by
    have hstep : ∀ i, i < M - 1 → ‖z i - z (i + 1)‖ ≤
        (Real.pi / 8) * |u i - u (i + 1)| := by
      intro i hi
      have hiM : i + 1 < M := by omega
      have hiM0 : i < M := by omega
      have hbi := hbounds i hiM0
      have hbj := hbounds (i + 1) hiM
      have hi' : i + 1 < B - A := by simpa [M] using hiM
      have hsign : 0 < δ i * δ (i + 1) :=
        deltaSeq_mul_pos_succ hCD hρpos hlower hupper hi'
      have hres := norm_zOf_sub_le (a := δ i) (b := δ (i + 1)) hρpos
        hbi.1 hbj.1 hbi.2 hbj.2 hsign
      simpa [z, u] using hres
    have hsum_le : ∑ i ∈ Finset.range (M - 1), ‖z i - z (i + 1)‖
        ≤ (Real.pi / 8) * ∑ i ∈ Finset.range (M - 1), |u i - u (i + 1)| := by
      calc
        ∑ i ∈ Finset.range (M - 1), ‖z i - z (i + 1)‖
            ≤ ∑ i ∈ Finset.range (M - 1),
                (Real.pi / 8) * |u i - u (i + 1)| := by
              apply Finset.sum_le_sum
              intro i hi
              exact hstep i (Finset.mem_range.mp hi)
        _ = (Real.pi / 8) * ∑ i ∈ Finset.range (M - 1), |u i - u (i + 1)| := by
              rw [Finset.mul_sum]
    have hsum_abs_le : ∑ i ∈ Finset.range (M - 1), |u i - u (i + 1)| ≤ 1 / ρ := by
      rcases hmonoOr with hmono | hanti
      · have ht_le : ∀ i < M - 1, |δ i| ≤ |δ (i + 1)| := by
          intro i hi
          have hiM : i + 1 < M := by omega
          have hi' : i + 1 < B - A := by simpa [M] using hiM
          exact abs_deltaSeq_succ_ge_of_mono hCD hmono hi'
        have hu_anti : ∀ i < M - 1, u (i + 1) ≤ u i := by
          intro i hi
          have hiM : i + 1 < M := by omega
          have hiM0 : i < M := by omega
          have hpos : 0 < |δ i| := lt_of_lt_of_le hρpos (hδ_lower i hiM0)
          have hle : |δ i| ≤ |δ (i + 1)| := ht_le i hi
          simpa [u] using one_div_le_one_div_of_le hpos hle
        have hsum_eq := sum_range_abs_sub_of_antitone hu_anti
        have hu0_le : u 0 ≤ 1 / ρ := by
          dsimp [u]
          have h0 := hbounds 0 hMpos
          exact one_div_le_one_div_of_le hρpos h0.1
        have huN_nonneg : 0 ≤ u (M - 1) := by
          dsimp [u]
          positivity
        rw [hsum_eq]
        linarith
      · have ht_ge : ∀ i < M - 1, |δ (i + 1)| ≤ |δ i| := by
          intro i hi
          have hiM : i + 1 < M := by omega
          have hi' : i + 1 < B - A := by simpa [M] using hiM
          exact abs_deltaSeq_succ_le_of_anti hCD hanti hi'
        have hu_mono : ∀ i < M - 1, u i ≤ u (i + 1) := by
          intro i hi
          have hiM : i + 1 < M := by omega
          have hpos : 0 < |δ (i + 1)| := lt_of_lt_of_le hρpos (hδ_lower (i + 1) hiM)
          have hle : |δ (i + 1)| ≤ |δ i| := ht_ge i hi
          simpa [u] using one_div_le_one_div_of_le hpos hle
        have hsum_eq := sum_range_abs_sub_of_monotone hu_mono
        have huN_le : u (M - 1) ≤ 1 / ρ := by
          dsimp [u]
          have hidx : M - 1 < M := by omega
          have hb := hbounds (M - 1) hidx
          exact one_div_le_one_div_of_le hρpos hb.1
        have hu0_nonneg : 0 ≤ u 0 := by
          dsimp [u]
          positivity
        rw [hsum_eq]
        linarith
    calc
      ∑ i ∈ Finset.range (M - 1), ‖z i - z (i + 1)‖
          ≤ (Real.pi / 8) * ∑ i ∈ Finset.range (M - 1), |u i - u (i + 1)| := hsum_le
      _ ≤ (Real.pi / 8) * (1 / ρ) := by
            apply mul_le_mul_of_nonneg_left hsum_abs_le
            positivity
  have hfinal : ‖∑ n ∈ Finset.Ioc A B, expPhase (g n)‖
      ≤ 2 * ‖z (M - 1)‖ + 2 * ∑ i ∈ Finset.range (M - 1), ‖z i - z (i + 1)‖ := by
    have h1 : ‖∑ n ∈ Finset.Ioc A B, expPhase (g n)‖
        ≤ ‖z (M - 1) * (E M - E 0)‖
          + ‖∑ i ∈ Finset.range (M - 1), (z (i + 1) - z i) * (E (i + 1) - E 0)‖ := by
      rw [htarget_rep]
      exact norm_sub_le _ _
    have h2 : ‖z (M - 1) * (E M - E 0)‖ ≤ 2 * ‖z (M - 1)‖ := by
      rw [norm_mul]
      have hznn : 0 ≤ ‖z (M - 1)‖ := norm_nonneg _
      nlinarith [hEnd_sub]
    have h3 : ‖∑ i ∈ Finset.range (M - 1), (z (i + 1) - z i) * (E (i + 1) - E 0)‖
        ≤ 2 * ∑ i ∈ Finset.range (M - 1), ‖z i - z (i + 1)‖ := by
      calc
        ‖∑ i ∈ Finset.range (M - 1), (z (i + 1) - z i) * (E (i + 1) - E 0)‖
            ≤ ∑ i ∈ Finset.range (M - 1),
                ‖(z (i + 1) - z i) * (E (i + 1) - E 0)‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ Finset.range (M - 1), (2 * ‖z i - z (i + 1)‖) := by
              apply Finset.sum_le_sum
              intro i hi
              rw [norm_mul, norm_sub_rev (z (i + 1)) (z i)]
              have h0 := hEnorm_sub i
              have hnn := norm_nonneg (z i - z (i + 1))
              nlinarith
        _ = 2 * ∑ i ∈ Finset.range (M - 1), ‖z i - z (i + 1)‖ := by
              rw [Finset.mul_sum]
    linarith
  calc
    ‖∑ n ∈ Finset.Ioc A B, expPhase (g n)‖
        ≤ 2 * ‖z (M - 1)‖ + 2 * ∑ i ∈ Finset.range (M - 1), ‖z i - z (i + 1)‖ := hfinal
    _ ≤ 2 * (1 / (4 * ρ)) + 2 * (Real.pi / 8 * (1 / ρ)) := by
          have h := mul_le_mul_of_nonneg_left hvar (by norm_num : (0 : ℝ) ≤ 2)
          have h2 := mul_le_mul_of_nonneg_left hz_end (by norm_num : (0 : ℝ) ≤ 2)
          linarith
    _ = (1 / 2 + Real.pi / 4) * (1 / ρ) := by
          field_simp [ne_of_gt hρpos]
          ring
    _ ≤ 16 / ρ := by
          have hcoeff : 1 / 2 + Real.pi / 4 ≤ 16 := by
            nlinarith [Real.pi_lt_four, Real.pi_pos]
          have hpos1 : 0 ≤ 1 / ρ := by positivity
          have := mul_le_mul_of_nonneg_right hcoeff hpos1
          simpa [mul_one_div, one_div] using this




def bext (a : ℕ → ℂ) (A B : ℕ) : ℕ → ℂ :=
  fun n => if n ∈ Finset.Ioc A B then a n else 0

lemma sum_J_sub_eq {β : Type*} [AddCommMonoid β]
    (a : ℕ → ℂ) (A B H : ℕ) (h : ℕ) (hH : h < H)
    (f : ℕ → β) (hf : ∀ n, n ∉ Finset.Ioc A B → f n = 0) :
    ∑ m ∈ Finset.Ioc A (B + H - 1), f (m - h) = ∑ n ∈ Finset.Ioc A B, f n := by
  let s := Finset.Ioc A B
  let J := Finset.Ioc A (B + H - 1)
  let g : ℕ → ℕ := fun n => n + h
  have hsub : s.image g ⊆ J := by
    intro m hm
    simp only [Finset.mem_image, s, g] at hm
    obtain ⟨n, hn, rfl⟩ := hm
    simp only [Finset.mem_Ioc, s] at hn
    simp only [Finset.mem_Ioc, J]
    omega
  have hzero : ∀ m ∈ J, m ∉ s.image g → f (m - h) = 0 := by
    intro m hmJ hmnot
    apply hf
    intro hmh
    apply hmnot
    simp only [Finset.mem_image, s, g]
    refine ⟨m - h, hmh, ?_⟩
    simp only [Finset.mem_Ioc] at hmh
    omega
  calc
    ∑ m ∈ Finset.Ioc A (B + H - 1), f (m - h)
        = ∑ m ∈ s.image g, f (m - h) := by
          exact (Finset.sum_subset hsub hzero).symm
    _ = ∑ n ∈ s, f ((n + h) - h) := by
          refine Finset.sum_image ?_
          intro x hx y hy hxy
          simp only [g] at hxy
          omega
    _ = ∑ n ∈ s, f n := by
          apply Finset.sum_congr rfl
          intro n hn
          have : n + h - h = n := by omega
          rw [this]

lemma sum_J_bext_sub (a : ℕ → ℂ) (A B H h : ℕ) (hH : h < H) :
    ∑ m ∈ Finset.Ioc A (B + H - 1), bext a A B (m - h)
      = ∑ n ∈ Finset.Ioc A B, a n := by
  rw [sum_J_sub_eq a A B H h hH (bext a A B) (by intro n hn; simp [bext, hn])]
  apply Finset.sum_congr rfl
  intro n hn
  simp [bext, hn]

lemma sum_J_bext_mul_star (a : ℕ → ℂ) (A B H h : ℕ) (hH : h < H) :
    ∑ m ∈ Finset.Ioc A (B + H - 1),
        bext a A B (m - h) * starRingEnd ℂ (bext a A B (m - h))
      = ∑ n ∈ Finset.Ioc A B, a n * starRingEnd ℂ (a n) := by
  rw [sum_J_sub_eq a A B H h hH
      (fun n => bext a A B n * starRingEnd ℂ (bext a A B n))
      (by intro n hn; simp [bext, hn])]
  apply Finset.sum_congr rfl
  intro n hn
  simp [bext, hn]

lemma sum_J_bext_sub_mul_star_sub (a : ℕ → ℂ) (A B H h k : ℕ)
    (hhk : h < k) (hkH : k < H) :
    ∑ m ∈ Finset.Ioc A (B + H - 1),
        bext a A B (m - h) * starRingEnd ℂ (bext a A B (m - k))
      = ∑ n ∈ Finset.Ioc A (B - (k - h)),
          a (n + (k - h)) * starRingEnd ℂ (a n) := by
  let s := Finset.Ioc A (B + H - 1)
  let t := Finset.Ioc A (B - (k - h))
  let f : ℕ → ℂ := fun m =>
    bext a A B (m - h) * starRingEnd ℂ (bext a A B (m - k))
  let g : ℕ → ℂ := fun n => a (n + (k - h)) * starRingEnd ℂ (a n)
  have hbext_ne_zero_iff : ∀ n, bext a A B n ≠ 0 → n ∈ Finset.Ioc A B := by
    intro n hn
    by_contra h
    exact hn (by simp [bext, h])
  change ∑ m ∈ s, f m = ∑ n ∈ t, g n
  refine Finset.sum_bij_ne_zero (fun m _ _ => m - k) ?_ ?_ ?_ ?_
  · intro m hm hne
    have h1 : bext a A B (m - h) ≠ 0 := by
      intro h0; exact hne (by simp [f, h0])
    have h2 : bext a A B (m - k) ≠ 0 := by
      intro h0; exact hne (by simp [f, h0])
    have hm1 : m - h ∈ Finset.Ioc A B := hbext_ne_zero_iff _ h1
    have hm2 : m - k ∈ Finset.Ioc A B := hbext_ne_zero_iff _ h2
    change m - k ∈ Finset.Ioc A (B - (k - h))
    simp only [Finset.mem_Ioc] at hm1 hm2 ⊢
    have hd : m - h = (m - k) + (k - h) := by omega
    have hsum : (m - k) + (k - h) ≤ B := by rw [← hd]; exact hm1.2
    have hdB : k - h ≤ B := le_trans (Nat.le_add_left _ _) hsum
    have hup : m - k ≤ B - (k - h) := (Nat.le_sub_iff_add_le hdB).mpr hsum
    exact ⟨hm2.1, hup⟩
  · intro m1 hm1 hne1 m2 hm2 hne2 heq
    have hm1k : m1 - k ∈ Finset.Ioc A B := by
      apply hbext_ne_zero_iff
      intro h0
      exact hne1 (by simp [f, h0])
    have hm2k : m2 - k ∈ Finset.Ioc A B := by
      apply hbext_ne_zero_iff
      intro h0
      exact hne2 (by simp [f, h0])
    simp only [Finset.mem_Ioc] at hm1k hm2k
    have hpos1 : 0 < m1 - k := by omega
    have hpos2 : 0 < m2 - k := by omega
    have hk1 : k < m1 := Nat.lt_of_sub_pos hpos1
    have hk2 : k < m2 := Nat.lt_of_sub_pos hpos2
    have e1 : m1 = (m1 - k) + k := (Nat.sub_add_cancel (le_of_lt hk1)).symm
    have e2 : m2 = (m2 - k) + k := (Nat.sub_add_cancel (le_of_lt hk2)).symm
    have hsub_eq : m1 - k = m2 - k := heq
    calc m1 = (m1 - k) + k := e1
      _ = (m2 - k) + k := by rw [hsub_eq]
      _ = m2 := e2.symm
  · intro n hn hgne
    simp only [t, Finset.mem_Ioc] at hn
    have hnpos : 0 < n := by omega
    have hpos : 0 < B - (k - h) := lt_of_lt_of_le hnpos hn.2
    have hdB : k - h ≤ B := le_of_lt (Nat.lt_of_sub_pos hpos)
    have hnd : n + (k - h) ≤ B := (Nat.le_sub_iff_add_le hdB).mp hn.2
    have hk_eq : h + (k - h) = k := Nat.add_sub_of_le (le_of_lt hhk)
    have hhle : h ≤ H - 1 := by omega
    refine ⟨n + k, ?_, ?_, ?_⟩
    · simp only [Finset.mem_Ioc, s]
      constructor
      · omega
      · have h1 : n + k = n + (h + (k - h)) := by rw [hk_eq]
        have h2 : n + (h + (k - h)) = (n + (k - h)) + h := by omega
        have h3 : (n + (k - h)) + h ≤ B + h := Nat.add_le_add_right hnd h
        have h4 : B + h ≤ B + (H - 1) := Nat.add_le_add_left hhle B
        omega
    · intro h0
      apply hgne
      have hnB : n ∈ Finset.Ioc A B := by
        simp only [Finset.mem_Ioc]
        exact ⟨hn.1, le_trans hn.2 (Nat.sub_le _ _)⟩
      have hndB : n + (k - h) ∈ Finset.Ioc A B := by
        simp only [Finset.mem_Ioc]
        exact ⟨by omega, hnd⟩
      have hfnk : f (n + k) = g n := by
        simp only [f, g]
        have h1 : n + k - h = n + (k - h) := Nat.add_sub_assoc (le_of_lt hhk) n
        have h2 : n + k - k = n := Nat.add_sub_cancel n k
        rw [h1, h2]
        simp [bext, hnB, hndB]
      rw [hfnk] at h0
      exact h0
    · exact Nat.add_sub_cancel n k
  · intro m hm hne
    have h1 : bext a A B (m - h) ≠ 0 := by
      intro h0; exact hne (by simp [f, h0])
    have h2 : bext a A B (m - k) ≠ 0 := by
      intro h0; exact hne (by simp [f, h0])
    have hm1 : m - h ∈ Finset.Ioc A B := hbext_ne_zero_iff _ h1
    have hm2 : m - k ∈ Finset.Ioc A B := hbext_ne_zero_iff _ h2
    have hd : m - h = (m - k) + (k - h) := by
      simp only [Finset.mem_Ioc] at hm1 hm2
      omega
    rw [hd] at hm1
    simp only [f, g]
    rw [hd]
    simp [bext, hm1, hm2]


def Tsum (a : ℕ → ℂ) (A B d : ℕ) : ℂ :=
  ∑ n ∈ Finset.Ioc A (B - d), a (n + d) * starRingEnd ℂ (a n)

lemma norm_sum_sq_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ s, f i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 2 := by
  have h1 : ‖∑ i ∈ s, f i‖ ≤ ∑ i ∈ s, ‖f i‖ := norm_sum_le s f
  have h2 : (∑ i ∈ s, ‖f i‖) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 2 := by
    simpa using (sq_sum_le_card_mul_sum_sq (s := s) (f := fun i => ‖f i‖))
  calc
    ‖∑ i ∈ s, f i‖ ^ 2 ≤ (∑ i ∈ s, ‖f i‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (s.card : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 2 := h2

lemma norm_mul_star (z : ℂ) : ‖z * starRingEnd ℂ z‖ = ‖z‖ ^ 2 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]

lemma norm_sum_mul_star {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ s, f i * starRingEnd ℂ (f i)‖ = ∑ i ∈ s, ‖f i‖ ^ 2 := by
  have hterm : ∀ i, f i * starRingEnd ℂ (f i) = ((‖f i‖ ^ 2 : ℝ) : ℂ) := by
    intro i
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  calc
    ‖∑ i ∈ s, f i * starRingEnd ℂ (f i)‖
        = ‖((∑ i ∈ s, ‖f i‖ ^ 2 : ℝ) : ℂ)‖ := by
            congr 1
            simp_rw [hterm]
            push_cast
            rfl
    _ = ∑ i ∈ s, ‖f i‖ ^ 2 := by
            rw [Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (Finset.sum_nonneg (fun i _ => by positivity))]



def Asum (a : ℕ → ℂ) (A B H h k : ℕ) : ℂ :=
  ∑ m ∈ Finset.Ioc A (B + H - 1),
    bext a A B (m - h) * starRingEnd ℂ (bext a A B (m - k))

def Ysum (a : ℕ → ℂ) (A B H : ℕ) (m : ℕ) : ℂ :=
  ∑ h ∈ Finset.range H, bext a A B (m - h)

lemma Asum_diag (a : ℕ → ℂ) (A B H h : ℕ) (hH : h < H) :
    Asum a A B H h h = ∑ n ∈ Finset.Ioc A B, a n * starRingEnd ℂ (a n) := by
  unfold Asum
  exact sum_J_bext_mul_star a A B H h hH

lemma Asum_lt (a : ℕ → ℂ) (A B H h k : ℕ) (hhk : h < k) (hkH : k < H) :
    Asum a A B H h k = Tsum a A B (k - h) := by
  unfold Asum Tsum
  exact sum_J_bext_sub_mul_star_sub a A B H h k hhk hkH

lemma Asum_swap_conj (a : ℕ → ℂ) (A B H h k : ℕ) :
    Asum a A B H h k = starRingEnd ℂ (Asum a A B H k h) := by
  unfold Asum
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [map_mul]
  simp only [starRingEnd_apply, star_star]
  exact mul_comm _ _

lemma sum_J_Ysum (a : ℕ → ℂ) (A B H : ℕ) :
    ∑ m ∈ Finset.Ioc A (B + H - 1), Ysum a A B H m
      = (H : ℂ) * ∑ n ∈ Finset.Ioc A B, a n := by
  unfold Ysum
  rw [Finset.sum_comm]
  have hinner : ∀ h ∈ Finset.range H,
      ∑ m ∈ Finset.Ioc A (B + H - 1), bext a A B (m - h)
        = ∑ n ∈ Finset.Ioc A B, a n := by
    intro h hh
    exact sum_J_bext_sub a A B H h (Finset.mem_range.mp hh)
  calc
    ∑ h ∈ Finset.range H, ∑ m ∈ Finset.Ioc A (B + H - 1), bext a A B (m - h)
        = ∑ h ∈ Finset.range H, ∑ n ∈ Finset.Ioc A B, a n :=
          Finset.sum_congr rfl hinner
    _ = (H : ℂ) * ∑ n ∈ Finset.Ioc A B, a n := by
          rw [Finset.sum_const, Finset.card_range]
          simp [nsmul_eq_mul]

lemma sum_Y_mul_star_eq_Asum (a : ℕ → ℂ) (A B H : ℕ) :
    ∑ m ∈ Finset.Ioc A (B + H - 1),
        Ysum a A B H m * starRingEnd ℂ (Ysum a A B H m)
      = ∑ h ∈ Finset.range H, ∑ k ∈ Finset.range H, Asum a A B H h k := by
  unfold Ysum Asum
  calc
    ∑ m ∈ Finset.Ioc A (B + H - 1),
        (∑ h ∈ Finset.range H, bext a A B (m - h)) *
          starRingEnd ℂ (∑ k ∈ Finset.range H, bext a A B (m - k))
      = ∑ m ∈ Finset.Ioc A (B + H - 1),
          (∑ h ∈ Finset.range H, bext a A B (m - h)) *
            (∑ k ∈ Finset.range H, starRingEnd ℂ (bext a A B (m - k))) := by
          apply Finset.sum_congr rfl
          intro m hm
          rw [map_sum]
    _ = ∑ m ∈ Finset.Ioc A (B + H - 1),
          ∑ h ∈ Finset.range H, ∑ k ∈ Finset.range H,
            bext a A B (m - h) * starRingEnd ℂ (bext a A B (m - k)) := by
          apply Finset.sum_congr rfl
          intro m hm
          rw [Finset.sum_mul_sum]
    _ = ∑ h ∈ Finset.range H, ∑ k ∈ Finset.range H,
          ∑ m ∈ Finset.Ioc A (B + H - 1),
            bext a A B (m - h) * starRingEnd ℂ (bext a A B (m - k)) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro h hh
          rw [Finset.sum_comm]



lemma sum_range_split_at {M : Type*} [AddCommMonoid M] (f : ℕ → M) {h H : ℕ} (hh : h < H) :
    ∑ k ∈ Finset.range H, f k
      = f h + (∑ k ∈ Finset.range h, f k)
        + (∑ j ∈ Finset.range (H - (h + 1)), f (h + 1 + j)) := by
  have hle : h + 1 ≤ H := hh
  have hH : H = (h + 1) + (H - (h + 1)) := (Nat.add_sub_of_le hle).symm
  calc
    ∑ k ∈ Finset.range H, f k
        = ∑ k ∈ Finset.range ((h + 1) + (H - (h + 1))), f k := by rw [← hH]
    _ = (∑ k ∈ Finset.range (h + 1), f k)
          + (∑ j ∈ Finset.range (H - (h + 1)), f (h + 1 + j)) :=
          Finset.sum_range_add f (h + 1) (H - (h + 1))
    _ = ((∑ k ∈ Finset.range h, f k) + f h)
          + (∑ j ∈ Finset.range (H - (h + 1)), f (h + 1 + j)) := by
          rw [Finset.sum_range_succ]
    _ = f h + (∑ k ∈ Finset.range h, f k)
          + (∑ j ∈ Finset.range (H - (h + 1)), f (h + 1 + j)) := by
          rw [add_comm (∑ k ∈ Finset.range h, f k) (f h)]

lemma sum_range_shift_le {f : ℕ → ℝ} (hf : ∀ d, 0 ≤ f d) {a b : ℕ} (hab : a ≤ b) :
    ∑ j ∈ Finset.range a, f (j + 1) ≤ ∑ j ∈ Finset.range b, f (j + 1) := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.range_subset.mpr hab
  · intro i hi hni
    exact hf (i + 1)

lemma sum_range_sub_eq_shift (g : ℕ → ℝ) (h : ℕ) :
    ∑ k ∈ Finset.range h, g (h - k) = ∑ j ∈ Finset.range h, g (j + 1) := by
  have hreflect := Finset.sum_range_reflect (fun d : ℕ => g (d + 1)) h
  rw [← hreflect]
  apply Finset.sum_congr rfl
  intro j hj
  have hjlt : j < h := Finset.mem_range.mp hj
  congr 1
  omega

lemma sum_range_shift_eq_Icc (f : ℕ → ℝ) {H : ℕ} (hH : 1 ≤ H) :
    ∑ j ∈ Finset.range (H - 1), f (j + 1) = ∑ d ∈ Finset.Icc 1 (H - 1), f d := by
  have hIcc : Finset.Icc 1 (H - 1) = Finset.Ico 1 H := by
    ext d
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hIcc, Finset.sum_Ico_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  omega

lemma norm_Asum_diag (a : ℕ → ℂ) (A B H h : ℕ) (hH : h < H) :
    ‖Asum a A B H h h‖ = ∑ n ∈ Finset.Ioc A B, ‖a n‖ ^ 2 := by
  rw [Asum_diag a A B H h hH]
  exact norm_sum_mul_star (Finset.Ioc A B) a

lemma sum_norm_Asum_left_le (a : ℕ → ℂ) (A B H h : ℕ) (hh : h < H) :
    ∑ k ∈ Finset.range h, ‖Asum a A B H h k‖
      ≤ ∑ d ∈ Finset.Icc 1 (H - 1), ‖Tsum a A B d‖ := by
  have hstep : ∀ k ∈ Finset.range h, ‖Asum a A B H h k‖ = ‖Tsum a A B (h - k)‖ := by
    intro k hk
    have hklt : k < h := Finset.mem_range.mp hk
    rw [Asum_swap_conj a A B H h k, Asum_lt a A B H k h hklt hh]
    simp
  calc
    ∑ k ∈ Finset.range h, ‖Asum a A B H h k‖
        = ∑ k ∈ Finset.range h, ‖Tsum a A B (h - k)‖ :=
          Finset.sum_congr rfl hstep
    _ = ∑ j ∈ Finset.range h, ‖Tsum a A B (j + 1)‖ :=
          sum_range_sub_eq_shift (fun d => ‖Tsum a A B d‖) h
    _ ≤ ∑ j ∈ Finset.range (H - 1), ‖Tsum a A B (j + 1)‖ := by
          apply sum_range_shift_le (fun d => norm_nonneg (Tsum a A B d))
          omega
    _ = ∑ d ∈ Finset.Icc 1 (H - 1), ‖Tsum a A B d‖ :=
          sum_range_shift_eq_Icc (fun d => ‖Tsum a A B d‖) (by omega)

lemma sum_norm_Asum_right_le (a : ℕ → ℂ) (A B H h : ℕ) (hh : h < H) :
    ∑ j ∈ Finset.range (H - (h + 1)), ‖Asum a A B H h (h + 1 + j)‖
      ≤ ∑ d ∈ Finset.Icc 1 (H - 1), ‖Tsum a A B d‖ := by
  have hHsplit : H = (h + 1) + (H - (h + 1)) := (Nat.add_sub_of_le (Nat.succ_le_of_lt hh)).symm
  have hstep : ∀ j ∈ Finset.range (H - (h + 1)),
      ‖Asum a A B H h (h + 1 + j)‖ = ‖Tsum a A B (j + 1)‖ := by
    intro j hj
    have hjlt : j < H - (h + 1) := Finset.mem_range.mp hj
    have hkH : h + 1 + j < H := by
      have hlt := Nat.add_lt_add_left hjlt (h + 1)
      simpa [← hHsplit] using hlt
    have hlt : h < h + 1 + j := by omega
    rw [Asum_lt a A B H h (h + 1 + j) hlt hkH]
    have hd : h + 1 + j - h = j + 1 := by
      rw [Nat.add_assoc, Nat.add_sub_cancel_left, Nat.add_comm]
    rw [hd]
  calc
    ∑ j ∈ Finset.range (H - (h + 1)), ‖Asum a A B H h (h + 1 + j)‖
        = ∑ j ∈ Finset.range (H - (h + 1)), ‖Tsum a A B (j + 1)‖ :=
          Finset.sum_congr rfl hstep
    _ ≤ ∑ j ∈ Finset.range (H - 1), ‖Tsum a A B (j + 1)‖ := by
          apply sum_range_shift_le (fun d => norm_nonneg (Tsum a A B d))
          omega
    _ = ∑ d ∈ Finset.Icc 1 (H - 1), ‖Tsum a A B d‖ :=
          sum_range_shift_eq_Icc (fun d => ‖Tsum a A B d‖) (by omega)

lemma Y_sq_sum_bound (a : ℕ → ℂ) (A B H : ℕ) (hH1 : 1 ≤ H) (hHM : H ≤ B - A)
    (ha : ∀ n ∈ Finset.Ioc A B, ‖a n‖ ≤ 1) :
    ∑ m ∈ Finset.Ioc A (B + H - 1), ‖Ysum a A B H m‖ ^ 2
      ≤ (H : ℝ) * (((B - A : ℕ) : ℝ))
        + 2 * (H : ℝ) * ∑ d ∈ Finset.Icc 1 (H - 1), ‖Tsum a A B d‖ := by
  let J := Finset.Ioc A (B + H - 1)
  let Q : ℝ := ∑ n ∈ Finset.Ioc A B, ‖a n‖ ^ 2
  let ST : ℝ := ∑ d ∈ Finset.Icc 1 (H - 1), ‖Tsum a A B d‖
  have hC : ∑ m ∈ J, ‖Ysum a A B H m‖ ^ 2
      = ‖∑ h ∈ Finset.range H, ∑ k ∈ Finset.range H, Asum a A B H h k‖ := by
    rw [← norm_sum_mul_star J (Ysum a A B H), sum_Y_mul_star_eq_Asum]
  rw [hC]
  have hbound_each : ∀ h ∈ Finset.range H,
      ‖∑ k ∈ Finset.range H, Asum a A B H h k‖ ≤ Q + 2 * ST := by
    intro h hh
    have hhlt : h < H := Finset.mem_range.mp hh
    rw [sum_range_split_at (fun k => Asum a A B H h k) hhlt]
    have htriangle : ‖Asum a A B H h h
          + (∑ k ∈ Finset.range h, Asum a A B H h k)
          + (∑ j ∈ Finset.range (H - (h + 1)), Asum a A B H h (h + 1 + j))‖
        ≤ ‖Asum a A B H h h‖
          + (∑ k ∈ Finset.range h, ‖Asum a A B H h k‖)
          + (∑ j ∈ Finset.range (H - (h + 1)), ‖Asum a A B H h (h + 1 + j)‖) := by
      calc
        ‖Asum a A B H h h
            + (∑ k ∈ Finset.range h, Asum a A B H h k)
            + (∑ j ∈ Finset.range (H - (h + 1)), Asum a A B H h (h + 1 + j))‖
            ≤ ‖Asum a A B H h h
                + (∑ k ∈ Finset.range h, Asum a A B H h k)‖
              + ‖∑ j ∈ Finset.range (H - (h + 1)), Asum a A B H h (h + 1 + j)‖ :=
              norm_add_le _ _
        _ ≤ (‖Asum a A B H h h‖
              + ‖∑ k ∈ Finset.range h, Asum a A B H h k‖)
              + ‖∑ j ∈ Finset.range (H - (h + 1)), Asum a A B H h (h + 1 + j)‖ := by
              gcongr
              exact norm_add_le _ _
        _ ≤ (‖Asum a A B H h h‖
              + (∑ k ∈ Finset.range h, ‖Asum a A B H h k‖))
              + (∑ j ∈ Finset.range (H - (h + 1)), ‖Asum a A B H h (h + 1 + j)‖) := by
              gcongr
              · exact norm_sum_le _ _
              · exact norm_sum_le _ _
    have hdiag : ‖Asum a A B H h h‖ = Q := by
      dsimp [Q]
      exact norm_Asum_diag a A B H h hhlt
    have hleft : ∑ k ∈ Finset.range h, ‖Asum a A B H h k‖ ≤ ST := by
      dsimp [ST]
      exact sum_norm_Asum_left_le a A B H h hhlt
    have hright : ∑ j ∈ Finset.range (H - (h + 1)), ‖Asum a A B H h (h + 1 + j)‖ ≤ ST := by
      dsimp [ST]
      exact sum_norm_Asum_right_le a A B H h hhlt
    calc
      ‖Asum a A B H h h
            + (∑ k ∈ Finset.range h, Asum a A B H h k)
            + (∑ j ∈ Finset.range (H - (h + 1)), Asum a A B H h (h + 1 + j))‖
          ≤ ‖Asum a A B H h h‖
            + (∑ k ∈ Finset.range h, ‖Asum a A B H h k‖)
            + (∑ j ∈ Finset.range (H - (h + 1)), ‖Asum a A B H h (h + 1 + j)‖) := htriangle
      _ ≤ (Q + ST) + ST := by
            rw [hdiag]
            linarith
      _ = Q + 2 * ST := by ring
  calc
    ‖∑ h ∈ Finset.range H, ∑ k ∈ Finset.range H, Asum a A B H h k‖
        ≤ ∑ h ∈ Finset.range H, ‖∑ k ∈ Finset.range H, Asum a A B H h k‖ :=
          norm_sum_le _ _
    _ ≤ ∑ h ∈ Finset.range H, (Q + 2 * ST) := Finset.sum_le_sum hbound_each
    _ = (H : ℝ) * (Q + 2 * ST) := by
          rw [Finset.sum_const, Finset.card_range]
          exact nsmul_eq_mul H (Q + 2 * ST)
    _ = (H : ℝ) * Q + 2 * (H : ℝ) * ST := by ring
    _ ≤ (H : ℝ) * (((B - A : ℕ) : ℝ))
          + 2 * (H : ℝ) * ST := by
          have hQle : Q ≤ ((B - A : ℕ) : ℝ) := by
            dsimp [Q]
            calc
              ∑ n ∈ Finset.Ioc A B, ‖a n‖ ^ 2
                  ≤ ∑ n ∈ Finset.Ioc A B, (1 : ℝ) := by
                    apply Finset.sum_le_sum
                    intro n hn
                    have h1 := ha n hn
                    have h2 : 0 ≤ ‖a n‖ := norm_nonneg _
                    nlinarith
              _ = ((Finset.Ioc A B).card : ℝ) := by simp
              _ = ((B - A : ℕ) : ℝ) := by rw [Nat.card_Ioc]
          have hHnonneg : (0 : ℝ) ≤ (H : ℝ) := by positivity
          have hmul : (H : ℝ) * Q ≤ (H : ℝ) * (((B - A : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hQle hHnonneg
          linarith
    _ = (H : ℝ) * (((B - A : ℕ) : ℝ))
          + 2 * (H : ℝ) * ∑ d ∈ Finset.Icc 1 (H - 1), ‖Tsum a A B d‖ := by
          rfl




/-- One-step Weyl differencing inequality. -/
def WeylDifferencingStatement : Prop :=
  ∀ (a : ℕ → ℂ) (A B H : ℕ), 1 ≤ H → H ≤ B - A →
    (∀ n ∈ Finset.Ioc A B, ‖a n‖ ≤ 1) →
    ‖∑ n ∈ Finset.Ioc A B, a n‖ ^ 2 ≤
      (2 * ((B - A : ℕ) : ℝ) / (H : ℝ)) *
        (((B - A : ℕ) : ℝ) +
          2 * ∑ d ∈ Finset.Icc 1 (H - 1),
            ‖∑ n ∈ Finset.Ioc A (B - d), a (n + d) * starRingEnd ℂ (a n)‖)

theorem weyl_differencing_aux (a : ℕ → ℂ) (A B H : ℕ) (hH1 : 1 ≤ H) (hHM : H ≤ B - A)
    (ha : ∀ n ∈ Finset.Ioc A B, ‖a n‖ ≤ 1) :
    ‖∑ n ∈ Finset.Ioc A B, a n‖ ^ 2 ≤
      (2 * ((B - A : ℕ) : ℝ) / (H : ℝ)) *
        (((B - A : ℕ) : ℝ) +
          2 * ∑ d ∈ Finset.Icc 1 (H - 1),
            ‖∑ n ∈ Finset.Ioc A (B - d), a (n + d) * starRingEnd ℂ (a n)‖) := by
  let M : ℕ := B - A
  let J : Finset ℕ := Finset.Ioc A (B + H - 1)
  let S : ℂ := ∑ n ∈ Finset.Ioc A B, a n
  let QY : ℝ := ∑ m ∈ J, ‖Ysum a A B H m‖ ^ 2
  let ST : ℝ := ∑ d ∈ Finset.Icc 1 (H - 1), ‖Tsum a A B d‖
  have hpos_sub : 0 < B - A := lt_of_lt_of_le (by omega : 0 < H) hHM
  have hABlt : A < B := Nat.lt_of_sub_pos hpos_sub
  have hAB : A ≤ B := le_of_lt hABlt
  have hAHB : A + H ≤ B := by
    have h := (Nat.le_sub_iff_add_le hAB).mp hHM
    omega
  have hcardle_nat : J.card ≤ 2 * M := by
    dsimp [J, M]
    rw [Nat.card_Ioc]
    omega
  have hcardle : (J.card : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hcardle_nat
  have hsumY : ∑ m ∈ J, Ysum a A B H m = (H : ℂ) * S := by
    dsimp [J, S]
    exact sum_J_Ysum a A B H
  have hCS : ‖∑ m ∈ J, Ysum a A B H m‖ ^ 2 ≤ (J.card : ℝ) * QY := by
    dsimp [QY]
    exact norm_sum_sq_le_card_mul_sum_sq J (Ysum a A B H)
  have hHSnorm : ‖(H : ℂ) * S‖ = (H : ℝ) * ‖S‖ := by
    rw [norm_mul, Complex.norm_natCast]
  have hHSsq : ‖(H : ℂ) * S‖ ^ 2 = (H : ℝ) ^ 2 * ‖S‖ ^ 2 := by
    rw [hHSnorm]
    ring
  have hYbound : QY ≤ (H : ℝ) * (M : ℝ) + 2 * (H : ℝ) * ST := by
    dsimp [QY, ST]
    have := Y_sq_sum_bound a A B H hH1 (by simpa [M] using hHM) ha
    simpa [J, M] using this
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hmain : (H : ℝ) ^ 2 * ‖S‖ ^ 2 ≤ 2 * (M : ℝ) * ((H : ℝ) * ((M : ℝ) + 2 * ST)) := by
    calc
      (H : ℝ) ^ 2 * ‖S‖ ^ 2 = ‖(H : ℂ) * S‖ ^ 2 := hHSsq.symm
      _ = ‖∑ m ∈ J, Ysum a A B H m‖ ^ 2 := by rw [hsumY]
      _ ≤ (J.card : ℝ) * QY := hCS
      _ ≤ (2 * (M : ℝ)) * ((H : ℝ) * (M : ℝ) + 2 * (H : ℝ) * ST) := by
            have hQYnonneg : 0 ≤ QY := by
              dsimp [QY]
              exact Finset.sum_nonneg (fun m _ => sq_nonneg _)
            have h2Mnonneg : 0 ≤ 2 * (M : ℝ) := by positivity
            exact mul_le_mul hcardle hYbound hQYnonneg h2Mnonneg
      _ = 2 * (M : ℝ) * ((H : ℝ) * ((M : ℝ) + 2 * ST)) := by ring
  have hcancel : (H : ℝ) * ‖S‖ ^ 2 ≤ 2 * (M : ℝ) * ((M : ℝ) + 2 * ST) := by
    have hb : (H : ℝ) * ((H : ℝ) * ‖S‖ ^ 2) ≤
        (H : ℝ) * (2 * (M : ℝ) * ((M : ℝ) + 2 * ST)) := by
      nlinarith [hmain]
    by_contra hle
    push_neg at hle
    have hlt := mul_lt_mul_of_pos_left hle hHpos
    linarith
  have htarget : ‖S‖ ^ 2 ≤ (2 * (M : ℝ) / (H : ℝ)) * ((M : ℝ) + 2 * ST) := by
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hHpos).mpr (by simpa [mul_comm, mul_left_comm, mul_assoc] using hcancel)
  simpa [S, ST, Tsum, M] using htarget



theorem kusmin_landau : KusminLandauStatement := kusmin_landau_aux

theorem weyl_differencing : WeylDifferencingStatement := weyl_differencing_aux

theorem vdC_building_blocks : KusminLandauStatement ∧ WeylDifferencingStatement :=
  ⟨kusmin_landau, weyl_differencing⟩

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

end
