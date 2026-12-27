import Mathlib
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumMidLambdaAux.KusminLandau

set_option maxHeartbeats 1600000

noncomputable section

open scoped BigOperators

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-! ### delta / iterDelta basics -/

lemma iterDelta_cons' (h : ℕ) (hs : List ℕ) (g : ℝ → ℝ) :
    iterDelta (h :: hs) g = iterDelta hs (delta h g) := rfl

lemma iterDelta_congr {f g : ℝ → ℝ} {hs : List ℕ} {x : ℝ}
    (h : ∀ y ∈ Set.Icc x (x + ((hs.sum : ℕ) : ℝ)), f y = g y) :
    iterDelta hs f x = iterDelta hs g x := by
  induction hs generalizing x f g with
  | nil =>
      simpa [iterDelta] using h x (by simp)
  | cons a hs ih =>
      rw [iterDelta_cons', iterDelta_cons']
      apply ih
      intro y hy
      have hsum : (((a :: hs).sum : ℕ) : ℝ) = (a : ℝ) + ((hs.sum : ℕ) : ℝ) := by
        rw [List.sum_cons]
        push_cast
        ring
      have hmem1 : y ∈ Set.Icc x (x + (((a :: hs).sum : ℕ) : ℝ)) := by
        constructor
        · exact hy.1
        · have h2 := hy.2
          rw [hsum]
          linarith
      have hmem2 : y + (a : ℝ) ∈ Set.Icc x (x + (((a :: hs).sum : ℕ) : ℝ)) := by
        constructor
        · have ha : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
          linarith [hy.1]
        · have h2 := hy.2
          rw [hsum]
          linarith
      simp only [delta]
      rw [h y hmem1, h (y + (a : ℝ)) hmem2]

/-! ### shiftProd -/

lemma shiftProd_cons' (h : ℕ) (hs : List ℕ) :
    shiftProd (h :: hs) = (h : ℝ) * shiftProd hs := by
  simp [shiftProd]

lemma shiftProd_pos {hs : List ℕ} (hpos : ∀ h ∈ hs, 1 ≤ h) : 0 < shiftProd hs := by
  induction hs with
  | nil => simp [shiftProd]
  | cons a hs ih =>
      rw [shiftProd_cons']
      have ha : (0 : ℝ) < (a : ℝ) := by
        have : 0 < a := lt_of_lt_of_le Nat.zero_lt_one (hpos a (by simp))
        exact_mod_cast this
      have hhs : 0 < shiftProd hs := ih (fun h hh => hpos h (by simp [hh]))
      exact mul_pos ha hhs

lemma shiftProd_nonneg {hs : List ℕ} (hpos : ∀ h ∈ hs, 1 ≤ h) : 0 ≤ shiftProd hs :=
  le_of_lt (shiftProd_pos hpos)

/-! ### derivative of shifted functions and delta -/

lemma deriv_comp_add {f : ℝ → ℝ} {c x : ℝ} (hf : DifferentiableAt ℝ f (x + c)) :
    deriv (fun y : ℝ => f (y + c)) x = deriv f (x + c) := by
  have hg : HasDerivAt (fun y : ℝ => y + c) 1 x := (hasDerivAt_id x).add_const c
  have h := hf.hasDerivAt.comp x hg
  simpa using h.deriv

lemma differentiableAt_delta {f : ℝ → ℝ} {a : ℕ} {x : ℝ}
    (h1 : DifferentiableAt ℝ f (x + (a : ℝ))) (h2 : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (delta a f) x := by
  have hg : DifferentiableAt ℝ (fun y : ℝ => y + (a : ℝ)) x :=
    differentiableAt_id.add_const _
  have hcomp : DifferentiableAt ℝ (fun y : ℝ => f (y + (a : ℝ))) x :=
    h1.comp x hg
  simpa [delta] using hcomp.sub h2

lemma deriv_delta {f : ℝ → ℝ} {a : ℕ} {x : ℝ}
    (h1 : DifferentiableAt ℝ f (x + (a : ℝ))) (h2 : DifferentiableAt ℝ f x) :
    deriv (delta a f) x = deriv f (x + (a : ℝ)) - deriv f x := by
  have hcomp : DifferentiableAt ℝ (fun y : ℝ => f (y + (a : ℝ))) x := by
    have hg : DifferentiableAt ℝ (fun y : ℝ => y + (a : ℝ)) x :=
      differentiableAt_id.add_const _
    exact h1.comp x hg
  have hEq : delta a f = fun y : ℝ => f (y + (a : ℝ)) - f y := rfl
  rw [hEq, deriv_sub hcomp h2, deriv_comp_add h1]

lemma hasDerivAt_iterDelta {φ : ℝ → ℝ} {hs : List ℕ} {x : ℝ}
    (hφ : ∀ y ∈ Set.Icc x (x + ((hs.sum : ℕ) : ℝ)), DifferentiableAt ℝ φ y) :
    HasDerivAt (iterDelta hs φ) (iterDelta hs (deriv φ) x) x := by
  induction hs generalizing x φ with
  | nil =>
      simpa [iterDelta] using (hφ x (by simp)).hasDerivAt
  | cons a hs ih =>
      rw [iterDelta_cons']
      have hsum : (((a :: hs).sum : ℕ) : ℝ) = (a : ℝ) + ((hs.sum : ℕ) : ℝ) := by
        rw [List.sum_cons]
        push_cast
        ring
      have hdelta : ∀ y ∈ Set.Icc x (x + ((hs.sum : ℕ) : ℝ)),
          DifferentiableAt ℝ (delta a φ) y := by
        intro y hy
        apply differentiableAt_delta
        · apply hφ (y + (a : ℝ))
          constructor
          · have ha : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
            linarith [hy.1]
          · have h2 := hy.2
            rw [hsum]
            linarith
        · apply hφ y
          constructor
          · exact hy.1
          · have h2 := hy.2
            have ha : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
            rw [hsum]
            linarith
      have hval : iterDelta hs (deriv (delta a φ)) x = iterDelta (a :: hs) (deriv φ) x := by
        rw [iterDelta_cons']
        apply iterDelta_congr
        intro y hy
        have hmem1 : y ∈ Set.Icc x (x + (((a :: hs).sum : ℕ) : ℝ)) := by
          constructor
          · exact hy.1
          · have h2 := hy.2
            rw [hsum]
            linarith
        have hmem2 : y + (a : ℝ) ∈ Set.Icc x (x + (((a :: hs).sum : ℕ) : ℝ)) := by
          constructor
          · have ha : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
            linarith [hy.1]
          · have h2 := hy.2
            rw [hsum]
            linarith
        simpa [delta] using deriv_delta (hφ (y + (a : ℝ)) hmem2) (hφ y hmem1)
      rw [← hval]
      exact ih hdelta

lemma deriv_iterDelta {φ : ℝ → ℝ} {hs : List ℕ} {x : ℝ}
    (hφ : ∀ y ∈ Set.Icc x (x + ((hs.sum : ℕ) : ℝ)), DifferentiableAt ℝ φ y) :
    deriv (iterDelta hs φ) x = iterDelta hs (deriv φ) x :=
  (hasDerivAt_iterDelta hφ).deriv

/-! ### iteratedDeriv smoothness and delta -/

lemma contDiffOn_iteratedDeriv {f : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s) (k : ℕ) :
    ∀ (m : ℕ), ContDiffOn ℝ ((k + m : ℕ) : WithTop ℕ∞) f s →
      ContDiffOn ℝ (m : WithTop ℕ∞) (iteratedDeriv k f) s := by
  induction k with
  | zero =>
      intro m hf
      simpa [iteratedDeriv_zero] using hf
  | succ k ih =>
      intro m hf
      have hf' : ContDiffOn ℝ ((k + (m + 1) : ℕ) : WithTop ℕ∞) f s := by
        have hEq : (k + 1 + m : ℕ) = k + (m + 1) := by omega
        rwa [hEq] at hf
      have h2 := ih (m + 1) hf'
      have h3 : ContDiffOn ℝ (m : WithTop ℕ∞) (deriv (iteratedDeriv k f)) s := by
        apply ContDiffOn.deriv_of_isOpen h2 hs
        rw [show (m : WithTop ℕ∞) + 1 = ((m + 1 : ℕ) : WithTop ℕ∞) by push_cast; rfl]
      simpa [iteratedDeriv_succ] using h3

lemma differentiableAt_iteratedDeriv_of_contDiffOn {f : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    {k : ℕ} (hf : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f s) {z : ℝ} (hz : z ∈ s) :
    DifferentiableAt ℝ (iteratedDeriv k f) z := by
  have h1 : ContDiffOn ℝ ((1 : ℕ) : WithTop ℕ∞) (iteratedDeriv k f) s := by
    have h := contDiffOn_iteratedDeriv hs k 1 hf
    simpa using h
  have h2 : DifferentiableOn ℝ (iteratedDeriv k f) s :=
    h1.differentiableOn (by norm_num)
  exact h2.differentiableAt (hs.mem_nhds hz)

lemma iteratedDeriv_delta_eqOn {φ : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s) {a : ℕ}
    (k : ℕ) :
    ∀ (hφ : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) φ s),
    Set.EqOn (iteratedDeriv k (delta a φ))
      (fun x => iteratedDeriv k φ (x + (a : ℝ)) - iteratedDeriv k φ x)
      {x | x ∈ s ∧ x + (a : ℝ) ∈ s} := by
  induction k with
  | zero =>
      intro _hφ x hx
      simp [iteratedDeriv_zero, delta]
  | succ k ih =>
      intro hφ x hx
      have hs' : IsOpen {z : ℝ | z ∈ s ∧ z + (a : ℝ) ∈ s} := by
        have hcont : Continuous (fun z : ℝ => z + (a : ℝ)) := continuous_id.add continuous_const
        exact hs.inter (hs.preimage hcont)
      rw [iteratedDeriv_succ]
      dsimp only
      rw [iteratedDeriv_succ]
      have hev : iteratedDeriv k (delta a φ) =ᶠ[nhds x]
          (fun z : ℝ => iteratedDeriv k φ (z + (a : ℝ)) - iteratedDeriv k φ z) := by
        apply Filter.Eventually.mono (hs'.mem_nhds hx)
        intro z hz
        exact ih (hφ.of_le (by exact_mod_cast Nat.le_succ (k+1))) hz
      rw [hev.deriv_eq]
      have hG1 : DifferentiableAt ℝ (iteratedDeriv k φ) (x + (a : ℝ)) :=
        differentiableAt_iteratedDeriv_of_contDiffOn hs
          (hφ.of_le (by exact_mod_cast Nat.le_succ (k+1))) hx.2
      have hG0 : DifferentiableAt ℝ (iteratedDeriv k φ) x :=
        differentiableAt_iteratedDeriv_of_contDiffOn hs
          (hφ.of_le (by exact_mod_cast Nat.le_succ (k+1))) hx.1
      have hcomp : DifferentiableAt ℝ (fun z : ℝ => iteratedDeriv k φ (z + (a : ℝ))) x := by
        have hg : DifferentiableAt ℝ (fun z : ℝ => z + (a : ℝ)) x :=
          differentiableAt_id.add_const _
        exact hG1.comp x hg
      rw [deriv_sub hcomp hG0, deriv_comp_add hG1]


/-! ### Iterated mean value theorem -/

lemma exists_iterDelta_eq_shiftProd_mul_iteratedDeriv
    {φ : ℝ → ℝ} {s : Set ℝ} (hs_open : IsOpen s)
    {hs : List ℕ} (hpos : ∀ h ∈ hs, 1 ≤ h)
    {x : ℝ} (hsub : Set.Icc x (x + ((hs.sum : ℕ) : ℝ)) ⊆ s)
    (hCD : ContDiffOn ℝ ((hs.length : ℕ) : WithTop ℕ∞) φ s) :
    ∃ ξ ∈ Set.Icc x (x + ((hs.sum : ℕ) : ℝ)),
      iterDelta hs φ x = shiftProd hs * iteratedDeriv hs.length φ ξ := by
  induction hs generalizing x φ s with
  | nil =>
      refine ⟨x, ?_, ?_⟩
      · simp
      · simp [iterDelta, shiftProd, iteratedDeriv_zero]
  | cons a hs ih =>
      have hsum : (((a :: hs).sum : ℕ) : ℝ) = (a : ℝ) + ((hs.sum : ℕ) : ℝ) := by
        rw [List.sum_cons]
        push_cast
        ring
      let s' : Set ℝ := {y | y ∈ s ∧ y + (a : ℝ) ∈ s}
      have hs'_open : IsOpen s' := by
        have hcont : Continuous (fun z : ℝ => z + (a : ℝ)) := continuous_id.add continuous_const
        exact hs_open.inter (hs_open.preimage hcont)
      have hsub' : Set.Icc x (x + ((hs.sum : ℕ) : ℝ)) ⊆ s' := by
        intro y hy
        constructor
        · apply hsub
          constructor
          · exact hy.1
          · have h2 := hy.2
            rw [hsum]
            linarith [Nat.cast_nonneg (α := ℝ) a]
        · apply hsub
          constructor
          · have ha : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
            linarith [hy.1]
          · have h2 := hy.2
            rw [hsum]
            linarith
      have hφk1 : ContDiffOn ℝ ((hs.length + 1 : ℕ) : WithTop ℕ∞) φ s := by
        simpa [List.length_cons] using hCD
      have hφk : ContDiffOn ℝ ((hs.length : ℕ) : WithTop ℕ∞) φ s :=
        hφk1.of_le (by exact_mod_cast Nat.le_succ hs.length)
      have hψ : ContDiffOn ℝ ((hs.length : ℕ) : WithTop ℕ∞) (delta a φ) s' := by
        have hshift : ContDiffOn ℝ ((hs.length : ℕ) : WithTop ℕ∞) (fun y : ℝ => y + (a : ℝ)) s' :=
          (contDiff_id.add contDiff_const).contDiffOn
        have hcomp : ContDiffOn ℝ ((hs.length : ℕ) : WithTop ℕ∞)
            (fun y : ℝ => φ (y + (a : ℝ))) s' :=
          hφk.comp hshift (fun y hy => hy.2)
        have hφ' : ContDiffOn ℝ ((hs.length : ℕ) : WithTop ℕ∞) φ s' :=
          hφk.mono (fun y hy => hy.1)
        have hsubfun : delta a φ = fun y : ℝ => φ (y + (a : ℝ)) - φ y := rfl
        rw [hsubfun]
        exact hcomp.sub hφ'
      obtain ⟨ξ, hξmem, hξ⟩ := ih hs'_open (fun h hh => hpos h (by simp [hh])) hsub' hψ
      have hξs : ξ ∈ s := (hsub' hξmem).1
      have hξas : ξ + (a : ℝ) ∈ s := (hsub' hξmem).2
      have hdelta : iteratedDeriv hs.length (delta a φ) ξ =
          iteratedDeriv hs.length φ (ξ + (a : ℝ)) - iteratedDeriv hs.length φ ξ :=
        iteratedDeriv_delta_eqOn hs_open (a := a) hs.length hφk1 ⟨hξs, hξas⟩
      let G : ℝ → ℝ := iteratedDeriv hs.length φ
      have hGcd : ContDiffOn ℝ ((1 : ℕ) : WithTop ℕ∞) G s := by
        have hh := contDiffOn_iteratedDeriv hs_open hs.length 1 hφk1
        simpa using hh
      have hsubξ : Set.Icc ξ (ξ + (a : ℝ)) ⊆ s := by
        intro y hy
        apply hsub
        constructor
        · have h1 : x ≤ ξ := hξmem.1
          linarith [hy.1]
        · have h2 : ξ ≤ x + ((hs.sum : ℕ) : ℝ) := hξmem.2
          rw [hsum]
          have ha : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
          linarith [hy.2, ha]
      have hGcont : ContinuousOn G (Set.Icc ξ (ξ + (a : ℝ))) :=
        hGcd.continuousOn.mono hsubξ
      have hGdiff : DifferentiableOn ℝ G (Set.Ioo ξ (ξ + (a : ℝ))) :=
        (hGcd.differentiableOn (by norm_num)).mono (Set.Ioo_subset_Icc_self.trans hsubξ)
      have ha_pos : (0 : ℝ) < (a : ℝ) := by
        have h1 : 1 ≤ a := hpos a (by simp)
        have : 0 < a := lt_of_lt_of_le Nat.zero_lt_one h1
        exact_mod_cast this
      have hab : ξ < ξ + (a : ℝ) := by linarith
      obtain ⟨η, hηmem, hηslope⟩ := exists_deriv_eq_slope G hab hGcont hGdiff
      have hGderiv : deriv G η = iteratedDeriv (hs.length + 1) φ η := by
        dsimp [G]
        rw [iteratedDeriv_succ]
      have hηeq : G (ξ + (a : ℝ)) - G ξ = (a : ℝ) * iteratedDeriv (hs.length + 1) φ η := by
        have hsubne : (ξ + (a : ℝ)) - ξ = (a : ℝ) := by ring
        have := hηslope
        rw [hGderiv] at this
        field_simp at this
        linarith [this]
      -- η membership
      have hηIcc : η ∈ Set.Icc x (x + (((a :: hs).sum : ℕ) : ℝ)) := by
        constructor
        · have h1 : x ≤ ξ := hξmem.1
          have h2 : ξ < η := hηmem.1
          linarith
        · have h1 : η < ξ + (a : ℝ) := hηmem.2
          have h2 : ξ ≤ x + ((hs.sum : ℕ) : ℝ) := hξmem.2
          rw [hsum]
          linarith
      refine ⟨η, hηIcc, ?_⟩
      rw [iterDelta_cons']
      calc
        iterDelta hs (delta a φ) x
            = shiftProd hs * iteratedDeriv hs.length (delta a φ) ξ := hξ
        _ = shiftProd hs * (G (ξ + (a : ℝ)) - G ξ) := by rw [hdelta]
        _ = shiftProd hs * ((a : ℝ) * iteratedDeriv (hs.length + 1) φ η) := by rw [hηeq]
        _ = shiftProd (a :: hs) * iteratedDeriv (a :: hs).length φ η := by
              rw [shiftProd_cons', List.length_cons]
              ring


/-! ### The logarithmic phase and its derivatives -/

/-- The logarithmic phase `x ↦ -(t / 2π) log (x + u)`. -/
def logPhase (t u : ℝ) : ℝ → ℝ := fun x => -(t / (2 * Real.pi)) * Real.log (x + u)

/-- Lower constant for the derivatives of `logPhase` of order `r + 1`. -/
def LogPhaseDerivLower (r : ℕ) : ℝ :=
  (Nat.factorial r : ℝ) / (2 * Real.pi * (3 : ℝ) ^ (r + 1))

/-- Upper constant for the derivatives of `logPhase` of order `r + 1`. -/
def LogPhaseDerivUpper (r : ℕ) : ℝ :=
  (Nat.factorial r : ℝ) / (2 * Real.pi)

lemma contDiffOn_logPhase (t u : ℝ) (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (logPhase t u) (Set.Ioi (-u)) := by
  have hinner : ContDiff ℝ n (fun x : ℝ => x + u) := contDiff_id.add contDiff_const
  have hlog : ContDiffOn ℝ n Real.log (Set.Ioi (0 : ℝ)) := by
    refine (Real.contDiffOn_log (n := n)).mono ?_
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    exact ne_of_gt hx
  have hmaps : Set.MapsTo (fun x : ℝ => x + u) (Set.Ioi (-u)) (Set.Ioi (0 : ℝ)) := by
    intro x hx
    simp only [Set.mem_Ioi] at hx ⊢
    linarith
  have hcomp : ContDiffOn ℝ n (fun x : ℝ => Real.log (x + u)) (Set.Ioi (-u)) :=
    hlog.comp hinner.contDiffOn hmaps
  have h := hcomp.const_smul (-(t / (2 * Real.pi)))
  simpa only [smul_eq_mul] using h

lemma contDiffOn_deriv_logPhase (t u : ℝ) (r : ℕ) :
    ContDiffOn ℝ (r : WithTop ℕ∞) (deriv (logPhase t u)) (Set.Ioi (-u)) := by
  have h : ContDiffOn ℝ (((r + 1 : ℕ) : WithTop ℕ∞)) (logPhase t u) (Set.Ioi (-u)) :=
    contDiffOn_logPhase t u _
  apply ContDiffOn.deriv_of_isOpen h isOpen_Ioi
  rw [show (r : WithTop ℕ∞) + 1 = ((r + 1 : ℕ) : WithTop ℕ∞) by push_cast; rfl]

lemma contDiffOn_deriv2_logPhase (t u : ℝ) (r : ℕ) :
    ContDiffOn ℝ (r : WithTop ℕ∞) (deriv (deriv (logPhase t u))) (Set.Ioi (-u)) := by
  have h : ContDiffOn ℝ (((r + 2 : ℕ) : WithTop ℕ∞)) (logPhase t u) (Set.Ioi (-u)) :=
    contDiffOn_logPhase t u _
  have h1 : ContDiffOn ℝ (((r + 1 : ℕ) : WithTop ℕ∞)) (deriv (logPhase t u)) (Set.Ioi (-u)) := by
    apply ContDiffOn.deriv_of_isOpen h isOpen_Ioi
    rw [show ((r + 1 : ℕ) : WithTop ℕ∞) + 1 = ((r + 2 : ℕ) : WithTop ℕ∞) by push_cast; rfl]
  apply ContDiffOn.deriv_of_isOpen h1 isOpen_Ioi
  rw [show (r : WithTop ℕ∞) + 1 = ((r + 1 : ℕ) : WithTop ℕ∞) by push_cast; rfl]

lemma hasDerivAt_logPhase {t u x : ℝ} (hx : 0 < x + u) :
    HasDerivAt (logPhase t u) (-(t / (2 * Real.pi)) * (x + u)⁻¹) x := by
  have hshift : HasDerivAt (fun y : ℝ => y + u) 1 x := (hasDerivAt_id x).add_const u
  have hlog : HasDerivAt Real.log ((x + u)⁻¹) (x + u) := Real.hasDerivAt_log (ne_of_gt hx)
  have hcomp : HasDerivAt (fun y : ℝ => Real.log (y + u)) ((x + u)⁻¹ * 1) x := by
    simpa [Function.comp] using hlog.comp x hshift
  have hmul : HasDerivAt (fun y : ℝ => -(t / (2 * Real.pi)) * Real.log (y + u))
      (-(t / (2 * Real.pi)) * ((x + u)⁻¹ * 1)) x :=
    hcomp.const_mul (-(t / (2 * Real.pi)))
  convert hmul using 1
  ring

lemma deriv_logPhase {t u x : ℝ} (hx : 0 < x + u) :
    deriv (logPhase t u) x = -(t / (2 * Real.pi)) * (x + u)⁻¹ :=
  (hasDerivAt_logPhase hx).deriv

lemma iteratedDeriv_logPhase (t u : ℝ) {x : ℝ} (hx : 0 < x + u) (j : ℕ) :
    iteratedDeriv (j + 1) (logPhase t u) x =
      -(t / (2 * Real.pi)) * (-1 : ℝ) ^ j * (Nat.factorial j : ℝ) *
        (x + u) ^ (-((j : ℝ) + 1)) := by
  induction j generalizing x with
  | zero =>
      rw [zero_add, iteratedDeriv_one, deriv_logPhase hx]
      rw [show -(((0 : ℕ) : ℝ) + 1) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
      simp
  | succ j ih =>
      rw [iteratedDeriv_succ]
      have hne : ∀ᶠ y in nhds x, 0 < y + u := by
        have hmem : Set.Ioi (-u) ∈ nhds x := isOpen_Ioi.mem_nhds (by simp only [Set.mem_Ioi]; linarith)
        filter_upwards [hmem] with y hy
        simp only [Set.mem_Ioi] at hy
        linarith
      have hev : iteratedDeriv (j + 1) (logPhase t u) =ᶠ[nhds x]
          (fun y : ℝ => -(t / (2 * Real.pi)) * (-1 : ℝ) ^ j * (Nat.factorial j : ℝ) *
            (y + u) ^ (-((j : ℝ) + 1))) := by
        filter_upwards [hne] with y hy
        exact ih hy
      rw [hev.deriv_eq]
      have hpow : HasDerivAt (fun y : ℝ => (y + u) ^ (-((j : ℝ) + 1)))
          ((-((j : ℝ) + 1)) * (x + u) ^ (-((j : ℝ) + 1) - 1)) x := by
        have h1 : HasDerivAt (fun z : ℝ => z ^ (-((j : ℝ) + 1)))
            ((-((j : ℝ) + 1)) * (x + u) ^ (-((j : ℝ) + 1) - 1)) (x + u) :=
          Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))
        have h2 : HasDerivAt (fun y : ℝ => y + u) 1 x := (hasDerivAt_id x).add_const u
        simpa using h1.comp x h2
      have hmul : HasDerivAt
          (fun y : ℝ => -(t / (2 * Real.pi)) * (-1 : ℝ) ^ j * (Nat.factorial j : ℝ) *
            (y + u) ^ (-((j : ℝ) + 1)))
          ((-(t / (2 * Real.pi)) * (-1 : ℝ) ^ j * (Nat.factorial j : ℝ)) *
            ((-((j : ℝ) + 1)) * (x + u) ^ (-((j : ℝ) + 1) - 1))) x :=
        hpow.const_mul _
      rw [hmul.deriv]
      have hexp : -((j : ℝ) + 1) - 1 = -(((j + 1 : ℕ) : ℝ) + 1) := by
        push_cast
        ring
      have hcoef : (-(t / (2 * Real.pi)) * (-1 : ℝ) ^ j * (Nat.factorial j : ℝ)) *
          (-((j : ℝ) + 1)) = -(t / (2 * Real.pi)) * (-1 : ℝ) ^ (j + 1) *
            (Nat.factorial (j + 1) : ℝ) := by
        rw [pow_succ]
        have hfac : ((j + 1 : ℕ) : ℝ) * (Nat.factorial j : ℝ) = (Nat.factorial (j + 1) : ℝ) := by
          rw [Nat.factorial_succ]
          push_cast
          ring
        rw [← hfac]
        push_cast
        ring
      rw [← mul_assoc, hexp, hcoef]

lemma sign_iteratedDeriv_logPhase (t u : ℝ) {x : ℝ} (ht : 0 < t) (hx : 0 < x + u) :
    ∀ j : ℕ, 1 ≤ j → 0 < (-1 : ℝ) ^ j * iteratedDeriv j (logPhase t u) x := by
  intro j hj
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rw [iteratedDeriv_logPhase t u hx k]
  have hpi : 0 < t / (2 * Real.pi) := by positivity
  have hfac : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hpow : 0 < (x + u) ^ (-((k : ℝ) + 1)) := Real.rpow_pos_of_pos hx _
  have hsign : ((-1 : ℝ) ^ (k + 1)) * (-(t / (2 * Real.pi)) * (-1 : ℝ) ^ k)
      = t / (2 * Real.pi) := by
    rw [pow_succ]
    have hsq : ((-1 : ℝ) ^ k) * ((-1 : ℝ) ^ k) = 1 := by
      rw [← mul_pow]
      norm_num
    calc
      (-1 : ℝ) ^ k * -1 * (-(t / (2 * Real.pi)) * (-1 : ℝ) ^ k)
          = (t / (2 * Real.pi)) * ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) := by ring
      _ = t / (2 * Real.pi) := by rw [hsq, mul_one]
  calc
    (-1 : ℝ) ^ (k + 1) *
        (-(t / (2 * Real.pi)) * (-1 : ℝ) ^ k * (Nat.factorial k : ℝ) *
          (x + u) ^ (-((k : ℝ) + 1)))
        = ((-1 : ℝ) ^ (k + 1) * (-(t / (2 * Real.pi)) * (-1 : ℝ) ^ k)) *
            (Nat.factorial k : ℝ) * (x + u) ^ (-((k : ℝ) + 1)) := by ring
    _ = (t / (2 * Real.pi)) * (Nat.factorial k : ℝ) * (x + u) ^ (-((k : ℝ) + 1)) := by
          rw [hsign]
    _ > 0 := by positivity

lemma abs_iteratedDeriv_logPhase_eq
    {t u N ξ : ℝ} (ht : 0 < t) (hN : 0 < N) (hξu : 0 < ξ + u)
    {r : ℕ} {lam del : ℝ}
    (hlam : Real.log t = lam * Real.log N)
    (hdel : del = (r : ℝ) + 1 - lam) :
    |iteratedDeriv (r + 1) (logPhase t u) ξ|
      = (Nat.factorial r : ℝ) / (2 * Real.pi) * N ^ (-del) *
          (N / (ξ + u)) ^ ((r : ℝ) + 1) := by
  have ht_eq : t = N ^ lam := by
    rw [← Real.exp_log ht]
    rw [hlam, mul_comm, ← Real.rpow_def_of_pos hN lam]
  have htpi : 0 < t / (2 * Real.pi) := by positivity
  have hfac : 0 < (Nat.factorial r : ℝ) := by exact_mod_cast Nat.factorial_pos r
  have hrpow : 0 < (ξ + u) ^ (-((r : ℝ) + 1)) := Real.rpow_pos_of_pos hξu _
  have habs : |iteratedDeriv (r + 1) (logPhase t u) ξ|
      = (Nat.factorial r : ℝ) * (t / (2 * Real.pi)) * (ξ + u) ^ (-((r : ℝ) + 1)) := by
    rw [iteratedDeriv_logPhase t u hξu r]
    have hA : |-(t / (2 * Real.pi))| = t / (2 * Real.pi) := by
      rw [abs_neg, abs_of_pos htpi]
    have hB : |(-1 : ℝ) ^ r| = 1 := by rw [abs_pow]; norm_num
    rw [abs_mul, abs_mul, abs_mul, hA, hB, abs_of_pos hfac, abs_of_pos hrpow]
    ring
  have hratio : t * (ξ + u) ^ (-((r : ℝ) + 1))
      = N ^ (-del) * (N / (ξ + u)) ^ ((r : ℝ) + 1) := by
    rw [ht_eq]
    have hdel' : -del = lam - ((r : ℝ) + 1) := by rw [hdel]; ring
    rw [hdel']
    rw [Real.rpow_sub hN lam ((r : ℝ) + 1)]
    rw [Real.div_rpow (le_of_lt hN) (le_of_lt hξu) ((r : ℝ) + 1)]
    rw [Real.rpow_neg (le_of_lt hξu) ((r : ℝ) + 1)]
    have hNp : N ^ ((r : ℝ) + 1) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hN _)
    have hyp : (ξ + u) ^ ((r : ℝ) + 1) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hξu _)
    field_simp [hNp, hyp]
  rw [habs]
  calc
    (Nat.factorial r : ℝ) * (t / (2 * Real.pi)) * (ξ + u) ^ (-((r : ℝ) + 1))
        = ((Nat.factorial r : ℝ) / (2 * Real.pi)) *
            (t * (ξ + u) ^ (-((r : ℝ) + 1))) := by ring
    _ = ((Nat.factorial r : ℝ) / (2 * Real.pi)) *
          (N ^ (-del) * (N / (ξ + u)) ^ ((r : ℝ) + 1)) := by rw [hratio]
    _ = (Nat.factorial r : ℝ) / (2 * Real.pi) * N ^ (-del) *
          (N / (ξ + u)) ^ ((r : ℝ) + 1) := by ring

lemma abs_iteratedDeriv_logPhase_bounds
    {t u N ξ : ℝ} (ht : 0 < t) (hN : 0 < N) (hξu : 0 < ξ + u)
    (hNle : N ≤ ξ + u) (hle : ξ + u ≤ 3 * N)
    {r : ℕ} {lam del : ℝ}
    (hlam : Real.log t = lam * Real.log N)
    (hdel : del = (r : ℝ) + 1 - lam) :
    LogPhaseDerivLower r * N ^ (-del) ≤ |iteratedDeriv (r + 1) (logPhase t u) ξ| ∧
      |iteratedDeriv (r + 1) (logPhase t u) ξ| ≤ LogPhaseDerivUpper r * N ^ (-del) := by
  have hfac : 0 < (Nat.factorial r : ℝ) := by exact_mod_cast Nat.factorial_pos r
  have hNpow : 0 < N ^ (-del) := Real.rpow_pos_of_pos hN _
  have hpre : 0 < (Nat.factorial r : ℝ) / (2 * Real.pi) * N ^ (-del) := by positivity
  have hp : 0 ≤ (r : ℝ) + 1 := by positivity
  have hratio_nonneg : 0 ≤ N / (ξ + u) := by positivity
  have hratio_le1 : N / (ξ + u) ≤ 1 := by
    rw [div_le_one hξu]
    exact hNle
  have hratio_ge : (1 / 3 : ℝ) ≤ N / (ξ + u) := by
    rw [le_div_iff₀ hξu]
    nlinarith
  have hpow_le : (N / (ξ + u)) ^ ((r : ℝ) + 1) ≤ 1 := by
    calc
      (N / (ξ + u)) ^ ((r : ℝ) + 1) ≤ 1 ^ ((r : ℝ) + 1) :=
        Real.rpow_le_rpow hratio_nonneg hratio_le1 hp
      _ = 1 := Real.one_rpow _
  have hpow_ge : (1 / 3 : ℝ) ^ ((r : ℝ) + 1) ≤ (N / (ξ + u)) ^ ((r : ℝ) + 1) :=
    Real.rpow_le_rpow (by norm_num) hratio_ge hp
  have hLower : LogPhaseDerivLower r
      = ((Nat.factorial r : ℝ) / (2 * Real.pi)) * ((1 / 3 : ℝ) ^ ((r : ℝ) + 1)) := by
    unfold LogPhaseDerivLower
    rw [show ((r : ℝ) + 1) = ((r + 1 : ℕ) : ℝ) by push_cast; ring]
    rw [Real.rpow_natCast]
    rw [div_pow]
    norm_num
    have h3 : (3 : ℝ) ^ (r + 1) ≠ 0 := by positivity
    have h2pi : (2 * Real.pi) ≠ 0 := by positivity
    field_simp [h3, h2pi]
  rw [abs_iteratedDeriv_logPhase_eq ht hN hξu hlam hdel]
  constructor
  · calc
      LogPhaseDerivLower r * N ^ (-del)
          = ((Nat.factorial r : ℝ) / (2 * Real.pi)) * ((1 / 3 : ℝ) ^ ((r : ℝ) + 1)) *
              N ^ (-del) := by rw [hLower]
      _ = (Nat.factorial r : ℝ) / (2 * Real.pi) * N ^ (-del) *
            ((1 / 3 : ℝ) ^ ((r : ℝ) + 1)) := by ring
      _ ≤ (Nat.factorial r : ℝ) / (2 * Real.pi) * N ^ (-del) *
            ((N / (ξ + u)) ^ ((r : ℝ) + 1)) := by
          exact mul_le_mul_of_nonneg_left hpow_ge hpre.le
  · calc
      (Nat.factorial r : ℝ) / (2 * Real.pi) * N ^ (-del) *
            ((N / (ξ + u)) ^ ((r : ℝ) + 1))
          ≤ (Nat.factorial r : ℝ) / (2 * Real.pi) * N ^ (-del) * 1 := by
            exact mul_le_mul_of_nonneg_left hpow_le hpre.le
      _ = LogPhaseDerivUpper r * N ^ (-del) := by
            unfold LogPhaseDerivUpper
            ring


/-! ### Smoothness of iterated differences on shifted half-lines -/

lemma contDiffOn_delta_Ioi {φ : ℝ → ℝ} {n : WithTop ℕ∞} {u : ℝ} (a : ℕ)
    (hφ : ContDiffOn ℝ n φ (Set.Ioi (-u))) :
    ContDiffOn ℝ n (delta a φ) (Set.Ioi (-u)) := by
  have hshift : ContDiffOn ℝ n (fun y : ℝ => y + (a : ℝ)) (Set.Ioi (-u)) :=
    (contDiff_id.add contDiff_const).contDiffOn
  have hmaps : Set.MapsTo (fun y : ℝ => y + (a : ℝ)) (Set.Ioi (-u)) (Set.Ioi (-u)) := by
    intro y hy
    simp only [Set.mem_Ioi] at hy ⊢
    have ha : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
    linarith
  have hcomp : ContDiffOn ℝ n (fun y : ℝ => φ (y + (a : ℝ))) (Set.Ioi (-u)) :=
    hφ.comp hshift hmaps
  have hsubfun : delta a φ = fun y : ℝ => φ (y + (a : ℝ)) - φ y := rfl
  rw [hsubfun]
  exact hcomp.sub hφ

lemma contDiffOn_iterDelta_Ioi {φ : ℝ → ℝ} {n : WithTop ℕ∞} {u : ℝ} (hs : List ℕ)
    (hφ : ContDiffOn ℝ n φ (Set.Ioi (-u))) :
    ContDiffOn ℝ n (iterDelta hs φ) (Set.Ioi (-u)) := by
  induction hs generalizing φ with
  | nil => simpa [iterDelta] using hφ
  | cons a hs ih =>
      rw [iterDelta_cons']
      exact ih (contDiffOn_delta_Ioi a hφ)

lemma differentiableAt_deriv_logPhase (t u : ℝ) {y : ℝ} (hy : 0 < y + u) :
    DifferentiableAt ℝ (deriv (logPhase t u)) y := by
  have hCD : ContDiffOn ℝ (1 : WithTop ℕ∞) (deriv (logPhase t u)) (Set.Ioi (-u)) := by
    simpa using contDiffOn_deriv_logPhase t u 1
  have hdiffOn : DifferentiableOn ℝ (deriv (logPhase t u)) (Set.Ioi (-u)) :=
    hCD.differentiableOn (by norm_num)
  have hmemb : Set.Ioi (-u) ∈ nhds y := isOpen_Ioi.mem_nhds (by simp only [Set.mem_Ioi]; linarith)
  exact hdiffOn.differentiableAt hmemb

/-- For the logarithmic phase `logPhase t u`, every `r`-fold shift difference
satisfies the Kusmin–Landau hypotheses on `[N,R]` with derivative bounded
between `(∏ h) * LogPhaseDerivLower r * N^{-δ}` and
`(∏ h) * LogPhaseDerivUpper r * N^{-δ}`, where `δ = r + 1 - log t / log N`. -/
def LogPhaseKLStatement : Prop :=
  ∀ (t u : ℝ), 0 < t → 0 < u → u ≤ 1 →
  ∀ (r : ℕ), 1 ≤ r →
  ∀ (N R : ℕ), 2 ≤ N → N < R → R ≤ 2 * N →
  ∀ (lam del : ℝ), Real.log t / Real.log N = lam →
      del = (r : ℝ) + 1 - lam → 1 ≤ del → del < 2 →
  ∀ (hs : List ℕ), hs.length = r →
    (∀ h ∈ hs, 1 ≤ h) →
    ((hs.sum : ℕ) : ℝ) ≤ (N : ℝ) / 2 →
    shiftProd hs * LogPhaseDerivUpper r * (N : ℝ) ^ (-del) ≤ 1 / 2 →
      KLPhase (iterDelta hs (logPhase t u)) N R
        (shiftProd hs * LogPhaseDerivLower r * (N : ℝ) ^ (-del))

theorem logPhase_iterDelta_KLPhase : LogPhaseKLStatement := by
  intro t u ht hu hu1 r hr N R hN hNR hR2N lam del hlamdiv hdel hdel1 hdel2 hs hlen hpos hsum hhalf
  have hNnat : 0 < N := by omega
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNnat
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlogN_pos : 0 < Real.log (N : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (by omega : 1 < N)
  have hlam_eq : Real.log t = lam * Real.log (N : ℝ) := by
    have h := hlamdiv
    field_simp [ne_of_gt hlogN_pos] at h
    linarith
  have hS_nonneg : 0 ≤ ((hs.sum : ℕ) : ℝ) := Nat.cast_nonneg _
  have hS_le : ((hs.sum : ℕ) : ℝ) ≤ (N : ℝ) / 2 := hsum
  have hRle : ((R : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hR2N
  have hIcc_sub : Set.Icc (N : ℝ) (R : ℝ) ⊆ Set.Ioi (-u) := by
    intro x hx
    simp only [Set.mem_Icc] at hx
    simp only [Set.mem_Ioi]
    linarith [hx.1, hN0, hu]
  -- positivity of ρ
  have hfac_pos : 0 < (Nat.factorial r : ℝ) := by exact_mod_cast Nat.factorial_pos r
  have hshift_pos : 0 < shiftProd hs := shiftProd_pos hpos
  have hshift_nonneg : 0 ≤ shiftProd hs := le_of_lt hshift_pos
  have hLower_pos : 0 < LogPhaseDerivLower r := by
    unfold LogPhaseDerivLower
    have h3 : (0 : ℝ) < (3 : ℝ) ^ (r + 1) := by positivity
    positivity
  have hNpow_pos : 0 < (N : ℝ) ^ (-del) := Real.rpow_pos_of_pos hN0 _
  have hρ_pos : 0 < shiftProd hs * LogPhaseDerivLower r * (N : ℝ) ^ (-del) := by
    positivity
  -- smoothness on the interval
  have hCDiter : ContDiffOn ℝ 1 (iterDelta hs (logPhase t u)) (Set.Ioi (-u)) :=
    contDiffOn_iterDelta_Ioi hs (contDiffOn_logPhase t u 1)
  have hCD1 : ContDiffOn ℝ 1 (iterDelta hs (logPhase t u)) (Set.Icc (N : ℝ) (R : ℝ)) :=
    hCDiter.mono hIcc_sub
  -- differentiable logPhase on [x, x+S] for x in [N,R]
  have hdiff_logPhase : ∀ (x : ℝ), (N : ℝ) ≤ x → x ≤ (R : ℝ) →
      ∀ y ∈ Set.Icc x (x + ((hs.sum : ℕ) : ℝ)), DifferentiableAt ℝ (logPhase t u) y := by
    intro x hxN hxR y hy
    have hyN : (N : ℝ) ≤ y := le_trans hxN hy.1
    have hyu : 0 < y + u := by linarith
    exact (hasDerivAt_logPhase (t := t) (u := u) hyu).differentiableAt
  have hsub_interval : ∀ (x : ℝ), (N : ℝ) ≤ x → x ≤ (R : ℝ) →
      Set.Icc x (x + ((hs.sum : ℕ) : ℝ)) ⊆ Set.Ioi (-u) := by
    intro x hxN hxR y hy
    simp only [Set.mem_Icc] at hy
    simp only [Set.mem_Ioi]
    have hxN' : (0 : ℝ) < x := lt_of_lt_of_le hN0 (by linarith [hxN])
    linarith [hy.1, hxN', hu]
  -- sign of F = deriv (iterDelta hs logPhase) on [N,R]
  have hsignF : ∀ x ∈ Set.Icc (N : ℝ) (R : ℝ),
      0 < (-1 : ℝ) ^ (r + 1) * deriv (iterDelta hs (logPhase t u)) x := by
    intro x hx
    have hxN : (N : ℝ) ≤ x := hx.1
    have hxR : x ≤ (R : ℝ) := hx.2
    have hsubx := hsub_interval x hxN hxR
    have hdiffL := hdiff_logPhase x hxN hxR
    have hderiv1 : deriv (iterDelta hs (logPhase t u)) x =
        iterDelta hs (deriv (logPhase t u)) x := deriv_iterDelta hdiffL
    have hCDg1 : ContDiffOn ℝ ((hs.length : ℕ) : WithTop ℕ∞) (deriv (logPhase t u))
        (Set.Ioi (-u)) := contDiffOn_deriv_logPhase t u hs.length
    obtain ⟨ξ, hξmem, hξeq⟩ := exists_iterDelta_eq_shiftProd_mul_iteratedDeriv
      (φ := deriv (logPhase t u)) (s := Set.Ioi (-u)) (hs := hs) (x := x)
      isOpen_Ioi hpos hsubx hCDg1
    have hξeq' : iterDelta hs (deriv (logPhase t u)) x =
        shiftProd hs * iteratedDeriv (r + 1) (logPhase t u) ξ := by
      rw [hξeq, hlen]
      congr 1
      exact congrFun (iteratedDeriv_succ' (n := r) (f := logPhase t u)).symm ξ
    have hF_eq : deriv (iterDelta hs (logPhase t u)) x =
        shiftProd hs * iteratedDeriv (r + 1) (logPhase t u) ξ := by
      rw [hderiv1, hξeq']
    have hξu : 0 < ξ + u := by
      have : (N : ℝ) ≤ ξ := le_trans hxN hξmem.1
      linarith [hN0]
    have hsign_deriv := sign_iteratedDeriv_logPhase (t := t) (u := u) (x := ξ) ht hξu (r + 1) (by omega)
    rw [hF_eq]
    have hprod : (-1 : ℝ) ^ (r + 1) * (shiftProd hs * iteratedDeriv (r + 1) (logPhase t u) ξ)
        = shiftProd hs * ((-1 : ℝ) ^ (r + 1) * iteratedDeriv (r + 1) (logPhase t u) ξ) := by ring
    rw [hprod]
    exact mul_pos hshift_pos hsign_deriv
  -- sign of G = iterDelta hs (deriv (deriv logPhase)) on [N,R]
  have hsignG : ∀ x ∈ Set.Icc (N : ℝ) (R : ℝ),
      0 < (-1 : ℝ) ^ (r + 2) * iterDelta hs (deriv (deriv (logPhase t u))) x := by
    intro x hx
    have hxN : (N : ℝ) ≤ x := hx.1
    have hxR : x ≤ (R : ℝ) := hx.2
    have hsubx := hsub_interval x hxN hxR
    have hCDg2 : ContDiffOn ℝ ((hs.length : ℕ) : WithTop ℕ∞)
        (deriv (deriv (logPhase t u))) (Set.Ioi (-u)) := contDiffOn_deriv2_logPhase t u hs.length
    obtain ⟨ξ, hξmem, hξeq⟩ := exists_iterDelta_eq_shiftProd_mul_iteratedDeriv
      (φ := deriv (deriv (logPhase t u))) (s := Set.Ioi (-u)) (hs := hs) (x := x)
      isOpen_Ioi hpos hsubx hCDg2
    have hiter2 : iteratedDeriv r (deriv (deriv (logPhase t u)))
        = iteratedDeriv (r + 2) (logPhase t u) := by
      rw [← iteratedDeriv_succ' (n := r) (f := deriv (logPhase t u))]
      rw [← iteratedDeriv_succ' (n := r + 1) (f := logPhase t u)]
    have hξeq' : iterDelta hs (deriv (deriv (logPhase t u))) x =
        shiftProd hs * iteratedDeriv (r + 2) (logPhase t u) ξ := by
      rw [hξeq, hlen]
      congr 1
      exact congrFun hiter2 ξ
    have hξu : 0 < ξ + u := by
      have : (N : ℝ) ≤ ξ := le_trans hxN hξmem.1
      linarith [hN0]
    have hsign_deriv := sign_iteratedDeriv_logPhase (t := t) (u := u) (x := ξ) ht hξu (r + 2) (by omega)
    rw [hξeq']
    have hprod : (-1 : ℝ) ^ (r + 2) * (shiftProd hs * iteratedDeriv (r + 2) (logPhase t u) ξ)
        = shiftProd hs * ((-1 : ℝ) ^ (r + 2) * iteratedDeriv (r + 2) (logPhase t u) ξ) := by ring
    rw [hprod]
    exact mul_pos hshift_pos hsign_deriv
  -- bounds on |deriv| on [N,R]
  have hbounds : ∀ x ∈ Set.Icc (N : ℝ) (R : ℝ),
      shiftProd hs * LogPhaseDerivLower r * (N : ℝ) ^ (-del)
        ≤ |deriv (iterDelta hs (logPhase t u)) x|
      ∧ |deriv (iterDelta hs (logPhase t u)) x| ≤ 1 / 2 := by
    intro x hx
    have hxN : (N : ℝ) ≤ x := hx.1
    have hxR : x ≤ (R : ℝ) := hx.2
    have hsubx := hsub_interval x hxN hxR
    have hdiffL := hdiff_logPhase x hxN hxR
    have hderiv1 : deriv (iterDelta hs (logPhase t u)) x =
        iterDelta hs (deriv (logPhase t u)) x := deriv_iterDelta hdiffL
    have hCDg1 : ContDiffOn ℝ ((hs.length : ℕ) : WithTop ℕ∞) (deriv (logPhase t u))
        (Set.Ioi (-u)) := contDiffOn_deriv_logPhase t u hs.length
    obtain ⟨ξ, hξmem, hξeq⟩ := exists_iterDelta_eq_shiftProd_mul_iteratedDeriv
      (φ := deriv (logPhase t u)) (s := Set.Ioi (-u)) (hs := hs) (x := x)
      isOpen_Ioi hpos hsubx hCDg1
    have hξeq' : iterDelta hs (deriv (logPhase t u)) x =
        shiftProd hs * iteratedDeriv (r + 1) (logPhase t u) ξ := by
      rw [hξeq, hlen]
      congr 1
      exact congrFun (iteratedDeriv_succ' (n := r) (f := logPhase t u)).symm ξ
    have hF_eq : deriv (iterDelta hs (logPhase t u)) x =
        shiftProd hs * iteratedDeriv (r + 1) (logPhase t u) ξ := by
      rw [hderiv1, hξeq']
    have hξN : (N : ℝ) ≤ ξ + u := by
      have h1 : (N : ℝ) ≤ ξ := le_trans hxN hξmem.1
      linarith [hN0, hu]
    have hξle : ξ + u ≤ 3 * (N : ℝ) := by
      have h1 : ξ ≤ x + ((hs.sum : ℕ) : ℝ) := hξmem.2
      have h2 : ξ ≤ 2 * (N : ℝ) + (N : ℝ) / 2 := by linarith [h1, hxR, hRle, hS_le]
      nlinarith [hN2, hu1]
    obtain ⟨hb_low, hb_high⟩ := abs_iteratedDeriv_logPhase_bounds
      (t := t) (u := u) (N := (N : ℝ)) (ξ := ξ) ht hN0 (by linarith [hξN, hN0])
      hξN hξle hlam_eq hdel
    have habs_eq : |deriv (iterDelta hs (logPhase t u)) x|
        = shiftProd hs * |iteratedDeriv (r + 1) (logPhase t u) ξ| := by
      rw [hF_eq, abs_mul, abs_of_nonneg hshift_nonneg]
    constructor
    · rw [habs_eq]
      calc
        shiftProd hs * LogPhaseDerivLower r * (N : ℝ) ^ (-del)
            = shiftProd hs * (LogPhaseDerivLower r * (N : ℝ) ^ (-del)) := by ring
        _ ≤ shiftProd hs * |iteratedDeriv (r + 1) (logPhase t u) ξ| :=
              mul_le_mul_of_nonneg_left hb_low hshift_nonneg
    · rw [habs_eq]
      calc
        shiftProd hs * |iteratedDeriv (r + 1) (logPhase t u) ξ|
            ≤ shiftProd hs * (LogPhaseDerivUpper r * (N : ℝ) ^ (-del)) :=
              mul_le_mul_of_nonneg_left hb_high hshift_nonneg
        _ = shiftProd hs * LogPhaseDerivUpper r * (N : ℝ) ^ (-del) := by ring
        _ ≤ 1 / 2 := hhalf
  -- antitone of |deriv| on [N,R]
  have hAnti : AntitoneOn (fun x => |deriv (iterDelta hs (logPhase t u)) x|)
      (Set.Icc (N : ℝ) (R : ℝ)) := by
    let s : ℝ := (-1 : ℝ) ^ (r + 1)
    have hs_abs : |s| = 1 := by
      dsimp [s]
      rw [abs_pow]
      norm_num
    have hs_eq : (-1 : ℝ) ^ (r + 2) = -s := by
      dsimp [s]
      rw [show r + 2 = (r + 1) + 1 by omega, pow_succ]
      ring
    let H0 : ℝ → ℝ := fun y => s * iterDelta hs (deriv (logPhase t u)) y
    have hCDH0 : ContDiffOn ℝ 1 H0 (Set.Ioi (-u)) := by
      have hCD : ContDiffOn ℝ 1 (iterDelta hs (deriv (logPhase t u))) (Set.Ioi (-u)) :=
        contDiffOn_iterDelta_Ioi hs (contDiffOn_deriv_logPhase t u 1)
      have hsm := hCD.const_smul s
      simpa [H0, smul_eq_mul] using hsm
    have hcontH0 : ContinuousOn H0 (Set.Icc (N : ℝ) (R : ℝ)) :=
      hCDH0.continuousOn.mono hIcc_sub
    have hdiffH0 : DifferentiableOn ℝ H0 (Set.Ioo (N : ℝ) (R : ℝ)) :=
      (hCDH0.differentiableOn (by norm_num)).mono (Set.Ioo_subset_Icc_self.trans hIcc_sub)
    have hderiv_neg : ∀ x ∈ Set.Ioo (N : ℝ) (R : ℝ), deriv H0 x ≤ 0 := by
      intro x hx
      have hxmem : x ∈ Set.Icc (N : ℝ) (R : ℝ) := Set.Ioo_subset_Icc_self hx
      have hxN : (N : ℝ) ≤ x := hxmem.1
      have hxR : x ≤ (R : ℝ) := hxmem.2
      have hxu : 0 < x + u := by linarith [hN0, hu, hxN]
      have hGdiff : DifferentiableAt ℝ (iterDelta hs (deriv (logPhase t u))) x := by
        have hCD : ContDiffOn ℝ 1 (iterDelta hs (deriv (logPhase t u))) (Set.Ioi (-u)) :=
          contDiffOn_iterDelta_Ioi hs (contDiffOn_deriv_logPhase t u 1)
        exact (hCD.differentiableOn (by norm_num)).differentiableAt
          (isOpen_Ioi.mem_nhds (by simp only [Set.mem_Ioi]; linarith))
      have hderivH0 : deriv H0 x
          = s * iterDelta hs (deriv (deriv (logPhase t u))) x := by
        have hEqfun : H0 = fun y : ℝ => s * iterDelta hs (deriv (logPhase t u)) y := rfl
        rw [hEqfun, deriv_const_mul s hGdiff]
        congr 1
        apply deriv_iterDelta
        intro y hy
        have hyu : 0 < y + u := by
          have h1 : x ≤ y := hy.1
          have h2 : (N : ℝ) ≤ x := hxN
          linarith [hN0]
        exact differentiableAt_deriv_logPhase t u hyu
      have hsign2 := hsignG x hxmem
      rw [hs_eq] at hsign2
      rw [hderivH0]
      have : 0 < -(s * iterDelta hs (deriv (deriv (logPhase t u))) x) := by
        have hh : 0 < (-s) * iterDelta hs (deriv (deriv (logPhase t u))) x := hsign2
        calc (0 : ℝ) < (-s) * iterDelta hs (deriv (deriv (logPhase t u))) x := hh
          _ = -(s * iterDelta hs (deriv (deriv (logPhase t u))) x) := by ring
      linarith
    have hH0_anti : AntitoneOn H0 (Set.Icc (N : ℝ) (R : ℝ)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc (N : ℝ) (R : ℝ)) hcontH0 ?_ ?_
      · rwa [interior_Icc]
      · intro x hx
        rw [interior_Icc] at hx
        exact hderiv_neg x hx
    have hEqOn : Set.EqOn (fun x => |deriv (iterDelta hs (logPhase t u)) x|) H0
        (Set.Icc (N : ℝ) (R : ℝ)) := by
      intro x hx
      have hxN : (N : ℝ) ≤ x := hx.1
      have hxR : x ≤ (R : ℝ) := hx.2
      have hsign := hsignF x hx
      have hEq1 : deriv (iterDelta hs (logPhase t u)) x
          = iterDelta hs (deriv (logPhase t u)) x := by
        exact deriv_iterDelta (hdiff_logPhase x hxN hxR)
      show |deriv (iterDelta hs (logPhase t u)) x|
          = s * iterDelta hs (deriv (logPhase t u)) x
      rw [hEq1]
      calc
        |iterDelta hs (deriv (logPhase t u)) x|
            = |s| * |iterDelta hs (deriv (logPhase t u)) x| := by rw [hs_abs, one_mul]
        _ = |s * iterDelta hs (deriv (logPhase t u)) x| := by rw [abs_mul]
        _ = s * iterDelta hs (deriv (logPhase t u)) x := by
              apply abs_of_pos
              simpa [s, hEq1] using hsign
    intro x hx y hy hxy
    rw [hEqOn hx, hEqOn hy]
    exact hH0_anti hx hy hxy
  refine ⟨hρ_pos, hCD1, Or.inr hAnti, ?_, ?_⟩
  · intro x hx
    exact (hbounds x hx).1
  · intro x hx
    exact (hbounds x hx).2

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

end
