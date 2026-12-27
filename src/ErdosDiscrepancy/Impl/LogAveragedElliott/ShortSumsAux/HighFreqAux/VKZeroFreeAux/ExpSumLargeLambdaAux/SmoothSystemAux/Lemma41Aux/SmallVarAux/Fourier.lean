import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.Lemma41Statement

noncomputable section

open scoped BigOperators Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

namespace SmallVarFourierAux

/-- 1D discrete Fourier orthogonality on `Fin N` for integers `u, v ∈ [0, N)`. -/
private lemma sum_exp_orthog {N : ℕ} (hN : 0 < N) {u v : ℕ} (hu : u < N) (hv : v < N) :
    (∑ ξ : Fin N,
        Complex.exp (2 * Real.pi * Complex.I *
          ((((u : ℤ) - (v : ℤ)) * (ξ : ℕ) : ℤ) : ℂ) / (N : ℂ))) =
      if u = v then (N : ℂ) else 0 := by
  set ζ : ℂ :=
    Complex.exp (2 * Real.pi * Complex.I * (((u : ℤ) - (v : ℤ) : ℤ) : ℂ) / (N : ℂ))
  have hterm : ∀ ξ : Fin N,
      Complex.exp (2 * Real.pi * Complex.I *
        ((((u : ℤ) - (v : ℤ)) * (ξ : ℕ) : ℤ) : ℂ) / (N : ℂ)) = ζ ^ (ξ : ℕ) := by
    intro ξ
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [hterm]
  by_cases huv : u = v
  · subst huv
    have hζ : ζ = 1 := by simp [ζ]
    simp [hζ]
  · rw [if_neg huv]
    have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hζN : ζ ^ N = 1 := by
      rw [← Complex.exp_nat_mul]
      have harg : (N : ℂ) * (2 * Real.pi * Complex.I * (((u : ℤ) - (v : ℤ) : ℤ) : ℂ) / (N : ℂ)) =
          (((u : ℤ) - (v : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hN_ne]
        ring
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I ((u : ℤ) - (v : ℤ))
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨m, hm⟩ := h1
      have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hmul : (((u : ℤ) - (v : ℤ) : ℤ) : ℂ) = ((m * (N : ℤ) : ℤ) : ℂ) := by
        have h' : 2 * Real.pi * Complex.I * (((u : ℤ) - (v : ℤ) : ℤ) : ℂ) =
            2 * Real.pi * Complex.I * ((m * (N : ℤ) : ℤ) : ℂ) := by
          have := congrArg (· * (N : ℂ)) hm
          field_simp [hN_ne] at this
          push_cast
          linear_combination this
        exact mul_left_cancel₀ h2piI h'
      have hint : (u : ℤ) - (v : ℤ) = m * (N : ℤ) := Int.cast_injective hmul
      have hm0 : m = 0 := by nlinarith
      subst hm0
      exact huv (by omega)
    rw [Fin.sum_univ_eq_sum_range (fun n => ζ ^ n), geom_sum_eq hζ_ne, hζN]
    simp

/-- Weighted exponential sum: `∑_{x ∈ B} e(w · φ(x) · ξ / N)` where `φ(x)_j = x^j`. -/
def expSumW (w k h N : ℕ) (B : Finset ℕ) (ξ : Finset.Icc h k → Fin N) : ℂ :=
  ∑ x : B,
    Complex.exp (2 * Real.pi * Complex.I *
      (∑ j : Finset.Icc h k, (((w * (x : ℕ) ^ (j : ℕ)) * (ξ j : ℕ) : ℕ) : ℂ)) / (N : ℂ))

/-- Conjugate of `expSumW`: flips the sign in the exponent. -/
private lemma star_expSumW (w k h N : ℕ) (B : Finset ℕ) (ξ : Finset.Icc h k → Fin N) :
    starRingEnd ℂ (expSumW w k h N B ξ) =
      ∑ x : B,
        Complex.exp (-(2 * Real.pi * Complex.I *
          (∑ j : Finset.Icc h k, (((w * (x : ℕ) ^ (j : ℕ)) * (ξ j : ℕ) : ℕ) : ℂ)) / (N : ℂ))) := by
  unfold expSumW
  rw [map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_sum,
    map_natCast]
  ring

/-- Product of weighted `expSumW` factors over `Fin r` combines into a single exponential. -/
private lemma prod_expSumW_term {k h N r w : ℕ} {B : Finset ℕ}
    (ξ : Finset.Icc h k → Fin N) (x : Fin r → B) :
    (∏ i : Fin r,
        Complex.exp (2 * Real.pi * Complex.I *
          (∑ j : Finset.Icc h k,
            (((w * (x i : ℕ) ^ (j : ℕ)) * (ξ j : ℕ) : ℕ) : ℂ)) / (N : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I *
        (∑ j : Finset.Icc h k,
          (((w * ∑ i : Fin r, (x i : ℕ) ^ (j : ℕ)) * (ξ j : ℕ) : ℕ) : ℂ)) / (N : ℂ)) := by
  rw [← Complex.exp_sum]
  congr 1
  rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_comm]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  rw [← Finset.sum_mul]
  congr 1
  rw [Finset.mul_sum]

/-- Conjugate version of `prod_expSumW_term`. -/
private lemma prod_star_expSumW_term {k h N r w : ℕ} {B : Finset ℕ}
    (ξ : Finset.Icc h k → Fin N) (y : Fin r → B) :
    (∏ i : Fin r,
        Complex.exp (-(2 * Real.pi * Complex.I *
          (∑ j : Finset.Icc h k,
            (((w * (y i : ℕ) ^ (j : ℕ)) * (ξ j : ℕ) : ℕ) : ℂ)) / (N : ℂ)))) =
      Complex.exp (-(2 * Real.pi * Complex.I *
        (∑ j : Finset.Icc h k,
          (((w * ∑ i : Fin r, (y i : ℕ) ^ (j : ℕ)) * (ξ j : ℕ) : ℕ) : ℂ)) / (N : ℂ))) := by
  rw [← Complex.exp_sum]
  congr 1
  rw [Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_comm]
  congr 3
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  rw [← Finset.sum_mul]
  congr 1
  rw [Finset.mul_sum]

/-- Weighted Fourier moment identity: when `N` exceeds all weighted `r`-fold moment sums,
the `2r`-th moment of `expSumW` equals `N^{|[h,k]|} · J_{r,k,h}(B)`. -/
lemma fourier_momentW {k h N r w : ℕ} (hN : 0 < N) (hw : 0 < w) (B : Finset ℕ)
    (hbound : ∀ (x : Fin r → B) (j : Finset.Icc h k),
      w * ∑ i : Fin r, (x i : ℕ) ^ (j : ℕ) < N) :
    (∑ ξ : Finset.Icc h k → Fin N, (‖expSumW w k h N B ξ‖ ^ 2) ^ r) =
      (VKIncompleteCount r k h B : ℝ) * (N : ℝ) ^ (Finset.Icc h k).card := by
  have hC :
      (∑ ξ : Finset.Icc h k → Fin N, (((‖expSumW w k h N B ξ‖ ^ 2) ^ r : ℝ) : ℂ)) =
        (((VKIncompleteCount r k h B : ℝ) * (N : ℝ) ^ (Finset.Icc h k).card : ℝ) : ℂ) := by
    push_cast
    have hnorm : ∀ ξ : Finset.Icc h k → Fin N,
        ((‖expSumW w k h N B ξ‖ : ℂ) ^ 2) ^ r =
          expSumW w k h N B ξ ^ r * (starRingEnd ℂ (expSumW w k h N B ξ)) ^ r := by
      intro ξ
      rw [← mul_pow, Complex.mul_conj']
    simp_rw [hnorm]
    have hexpand : ∀ ξ : Finset.Icc h k → Fin N,
        expSumW w k h N B ξ ^ r * (starRingEnd ℂ (expSumW w k h N B ξ)) ^ r =
          ∑ xy : (Fin r → B) × (Fin r → B),
            ∏ j : Finset.Icc h k,
              Complex.exp (2 * Real.pi * Complex.I *
                (((((w * ∑ i : Fin r, (xy.1 i : ℕ) ^ (j : ℕ) : ℕ) : ℤ) -
                  ((w * ∑ i : Fin r, (xy.2 i : ℕ) ^ (j : ℕ) : ℕ) : ℤ)) *
                  (ξ j : ℕ) : ℤ) : ℂ) / (N : ℂ)) := by
      intro ξ
      rw [star_expSumW, expSumW, Fintype.sum_pow, Fintype.sum_pow]
      simp_rw [prod_expSumW_term, prod_star_expSumW_term]
      rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
      refine Finset.sum_congr rfl fun xy _ => ?_
      rw [← Complex.exp_add, ← Complex.exp_sum]
      congr 1
      rw [← Finset.sum_div, ← Finset.mul_sum]
      have hsub :
          ∑ j : Finset.Icc h k,
              (((((w * ∑ i : Fin r, (xy.1 i : ℕ) ^ (j : ℕ) : ℕ) : ℤ) -
                ((w * ∑ i : Fin r, (xy.2 i : ℕ) ^ (j : ℕ) : ℕ) : ℤ)) *
                (ξ j : ℕ) : ℤ) : ℂ) =
            (∑ j : Finset.Icc h k,
              (((w * ∑ i : Fin r, (xy.1 i : ℕ) ^ (j : ℕ)) * (ξ j : ℕ) : ℕ) : ℂ)) -
            (∑ j : Finset.Icc h k,
              (((w * ∑ i : Fin r, (xy.2 i : ℕ) ^ (j : ℕ)) * (ξ j : ℕ) : ℕ) : ℂ)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        push_cast
        ring
      rw [hsub]
      ring
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    have hinner : ∀ xy : (Fin r → B) × (Fin r → B),
        (∑ ξ : Finset.Icc h k → Fin N,
          ∏ j : Finset.Icc h k,
            Complex.exp (2 * Real.pi * Complex.I *
              (((((w * ∑ i : Fin r, (xy.1 i : ℕ) ^ (j : ℕ) : ℕ) : ℤ) -
                ((w * ∑ i : Fin r, (xy.2 i : ℕ) ^ (j : ℕ) : ℕ) : ℤ)) *
                (ξ j : ℕ) : ℤ) : ℂ) / (N : ℂ))) =
          if ∀ j ∈ Finset.Icc h k,
              w * ∑ i : Fin r, (xy.1 i : ℕ) ^ j = w * ∑ i : Fin r, (xy.2 i : ℕ) ^ j
          then (N : ℂ) ^ (Finset.Icc h k).card else 0 := by
      intro xy
      rw [← Fintype.prod_sum (fun (j : Finset.Icc h k) (ξj : Fin N) =>
        Complex.exp (2 * Real.pi * Complex.I *
          (((((w * ∑ i : Fin r, (xy.1 i : ℕ) ^ (j : ℕ) : ℕ) : ℤ) -
            ((w * ∑ i : Fin r, (xy.2 i : ℕ) ^ (j : ℕ) : ℕ) : ℤ)) *
            (ξj : ℕ) : ℤ) : ℂ) / (N : ℂ)))]
      have hfactor : ∀ j : Finset.Icc h k,
          (∑ ξj : Fin N,
            Complex.exp (2 * Real.pi * Complex.I *
              (((((w * ∑ i : Fin r, (xy.1 i : ℕ) ^ (j : ℕ) : ℕ) : ℤ) -
                ((w * ∑ i : Fin r, (xy.2 i : ℕ) ^ (j : ℕ) : ℕ) : ℤ)) *
                (ξj : ℕ) : ℤ) : ℂ) / (N : ℂ))) =
            if w * ∑ i : Fin r, (xy.1 i : ℕ) ^ (j : ℕ) =
                w * ∑ i : Fin r, (xy.2 i : ℕ) ^ (j : ℕ)
            then (N : ℂ) else 0 := fun j =>
        sum_exp_orthog hN (hbound xy.1 j) (hbound xy.2 j)
      simp_rw [hfactor]
      by_cases hall : ∀ j ∈ Finset.Icc h k,
          w * ∑ i : Fin r, (xy.1 i : ℕ) ^ j = w * ∑ i : Fin r, (xy.2 i : ℕ) ^ j
      · rw [if_pos hall]
        have : ∀ j : Finset.Icc h k,
            (if w * ∑ i : Fin r, (xy.1 i : ℕ) ^ (j : ℕ) =
                w * ∑ i : Fin r, (xy.2 i : ℕ) ^ (j : ℕ)
              then (N : ℂ) else 0) = (N : ℂ) := fun j => if_pos (hall j.1 j.2)
        simp_rw [this]
        simp [Fintype.card_coe]
      · rw [if_neg hall]
        push_neg at hall
        obtain ⟨j₀, hj₀, hne⟩ := hall
        exact Finset.prod_eq_zero (Finset.mem_univ (⟨j₀, hj₀⟩ : Finset.Icc h k)) (if_neg hne)
    simp_rw [hinner]
    have hcond : ∀ xy : (Fin r → B) × (Fin r → B),
        (if ∀ j ∈ Finset.Icc h k,
            w * ∑ i : Fin r, (xy.1 i : ℕ) ^ j = w * ∑ i : Fin r, (xy.2 i : ℕ) ^ j
          then (N : ℂ) ^ (Finset.Icc h k).card else 0) =
        (if ∀ j ∈ Finset.Icc h k,
            ∑ i : Fin r, (xy.1 i : ℕ) ^ j = ∑ i : Fin r, (xy.2 i : ℕ) ^ j
          then (N : ℂ) ^ (Finset.Icc h k).card else 0) := by
      intro xy
      have hiff : (∀ j ∈ Finset.Icc h k,
            w * ∑ i : Fin r, (xy.1 i : ℕ) ^ j = w * ∑ i : Fin r, (xy.2 i : ℕ) ^ j) ↔
          (∀ j ∈ Finset.Icc h k,
            ∑ i : Fin r, (xy.1 i : ℕ) ^ j = ∑ i : Fin r, (xy.2 i : ℕ) ^ j) := by
        constructor
        · intro h j hj
          exact (Nat.mul_left_cancel_iff hw).1 (h j hj)
        · intro h j hj
          exact (Nat.mul_left_cancel_iff hw).2 (h j hj)
      by_cases h : (∀ j ∈ Finset.Icc h k,
            w * ∑ i : Fin r, (xy.1 i : ℕ) ^ j = w * ∑ i : Fin r, (xy.2 i : ℕ) ^ j)
      · rw [if_pos h, if_pos (hiff.1 h)]
      · rw [if_neg h, if_neg (fun h' => h (hiff.2 h'))]
    simp_rw [hcond]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    congr 1
    unfold VKIncompleteCount
    rw [Fintype.card_subtype]
  have hre := congrArg Complex.re hC
  rw [Complex.re_sum] at hre
  simp only [Complex.ofReal_re] at hre
  exact hre


/-- Combine three exponential factors into a single product over `j`. -/
private lemma exp_combine_three {ι : Type*} [Fintype ι] (N : ℕ) (hN : 0 < N)
    (A B C D : ι → ℂ) (hD : ∀ j, D j = A j + B j - C j) :
    Complex.exp (2 * Real.pi * Complex.I * (∑ j : ι, A j) / (N : ℂ)) *
      (Complex.exp (2 * Real.pi * Complex.I * (∑ j : ι, B j) / (N : ℂ)) *
        Complex.exp (-(2 * Real.pi * Complex.I * (∑ j : ι, C j) / (N : ℂ)))) =
    ∏ j : ι, Complex.exp (2 * Real.pi * Complex.I * D j / (N : ℂ)) := by
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_sum]
  congr 1
  have hsum : ∑ j : ι, D j = (∑ j : ι, A j) + (∑ j : ι, B j) - ∑ j : ι, C j := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => hD j
  have hR : ∑ j : ι, 2 * Real.pi * Complex.I * D j / (N : ℂ) =
      2 * Real.pi * Complex.I * (∑ j : ι, D j) / (N : ℂ) := by
    rw [← Finset.sum_div, ← Finset.mul_sum]
  rw [hR, hsum]
  ring

/-- Mixed Fourier identity for the `S₁` count: a product of two `B`-exponential sums and one
`A`-exponential sum counts tuples `(w, x', y)` with weighted moment relation. -/
lemma fourier_TA {k h N n : ℕ} (hN : 0 < N) (B A : Finset ℕ)
    (hboundA : ∀ (w : A) (x' : Fin n → B) (j : Finset.Icc h k),
      (w : ℕ) ^ (j : ℕ) + ∑ i : Fin n, (x' i : ℕ) ^ (j : ℕ) < N)
    (hboundB : ∀ (y : Fin (n+1) → B) (j : Finset.Icc h k),
      ∑ i : Fin (n+1), (y i : ℕ) ^ (j : ℕ) < N) :
    (∑ ξ : Finset.Icc h k → Fin N,
      expSumW 1 k h N A ξ * (expSumW 1 k h N B ξ) ^ n *
        (starRingEnd ℂ (expSumW 1 k h N B ξ)) ^ (n+1)) =
      (N : ℂ) ^ (Finset.Icc h k).card *
        (Fintype.card {q : A × ((Fin n → B) × (Fin (n+1) → B)) //
          ∀ j ∈ Finset.Icc h k,
            (q.1 : ℕ) ^ (j : ℕ) + ∑ i : Fin n, ((q.2.1 i : ℕ) ^ (j : ℕ)) =
              ∑ i : Fin (n+1), ((q.2.2 i : ℕ) ^ (j : ℕ))} : ℂ) := by
  have hexpand : ∀ ξ : Finset.Icc h k → Fin N,
      expSumW 1 k h N A ξ * (expSumW 1 k h N B ξ) ^ n *
        (starRingEnd ℂ (expSumW 1 k h N B ξ)) ^ (n+1) =
        ∑ q : A × ((Fin n → B) × (Fin (n+1) → B)),
          ∏ j : Finset.Icc h k,
            Complex.exp (2 * Real.pi * Complex.I *
              ((((((q.1 : ℕ) ^ (j : ℕ) + ∑ i : Fin n, ((q.2.1 i : ℕ) ^ (j : ℕ)) : ℕ) : ℤ) -
                ((∑ i : Fin (n+1), ((q.2.2 i : ℕ) ^ (j : ℕ)) : ℕ) : ℤ)) *
                (ξ j : ℕ) : ℤ) : ℂ) / (N : ℂ)) := by
    intro ξ
    rw [star_expSumW]
    simp only [expSumW]
    rw [Fintype.sum_pow, Fintype.sum_pow]
    simp_rw [prod_expSumW_term, prod_star_expSumW_term]
    simp only [Nat.one_mul]
    rw [mul_assoc, Finset.sum_mul_sum, ← Fintype.sum_prod_type',
      Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun q _ => ?_
    exact exp_combine_three N hN _ _ _ _
      (fun j => by push_cast; ring)
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  have hinner : ∀ q : A × ((Fin n → B) × (Fin (n+1) → B)),
      (∑ ξ : Finset.Icc h k → Fin N,
        ∏ j : Finset.Icc h k,
          Complex.exp (2 * Real.pi * Complex.I *
            ((((((q.1 : ℕ) ^ (j : ℕ) + ∑ i : Fin n, ((q.2.1 i : ℕ) ^ (j : ℕ)) : ℕ) : ℤ) -
              ((∑ i : Fin (n+1), ((q.2.2 i : ℕ) ^ (j : ℕ)) : ℕ) : ℤ)) *
              (ξ j : ℕ) : ℤ) : ℂ) / (N : ℂ))) =
        if ∀ j ∈ Finset.Icc h k,
            (q.1 : ℕ) ^ (j : ℕ) + ∑ i : Fin n, ((q.2.1 i : ℕ) ^ (j : ℕ)) =
              ∑ i : Fin (n+1), ((q.2.2 i : ℕ) ^ (j : ℕ))
        then (N : ℂ) ^ (Finset.Icc h k).card else 0 := by
    intro q
    rw [← Fintype.prod_sum (fun (j : Finset.Icc h k) (ξj : Fin N) =>
      Complex.exp (2 * Real.pi * Complex.I *
        ((((((q.1 : ℕ) ^ (j : ℕ) + ∑ i : Fin n, ((q.2.1 i : ℕ) ^ (j : ℕ)) : ℕ) : ℤ) -
          ((∑ i : Fin (n+1), ((q.2.2 i : ℕ) ^ (j : ℕ)) : ℕ) : ℤ)) *
          (ξj : ℕ) : ℤ) : ℂ) / (N : ℂ)))]
    have hfactor : ∀ j : Finset.Icc h k,
        (∑ ξj : Fin N,
          Complex.exp (2 * Real.pi * Complex.I *
            ((((((q.1 : ℕ) ^ (j : ℕ) + ∑ i : Fin n, ((q.2.1 i : ℕ) ^ (j : ℕ)) : ℕ) : ℤ) -
              ((∑ i : Fin (n+1), ((q.2.2 i : ℕ) ^ (j : ℕ)) : ℕ) : ℤ)) *
              (ξj : ℕ) : ℤ) : ℂ) / (N : ℂ))) =
          if (q.1 : ℕ) ^ (j : ℕ) + ∑ i : Fin n, ((q.2.1 i : ℕ) ^ (j : ℕ)) =
              ∑ i : Fin (n+1), ((q.2.2 i : ℕ) ^ (j : ℕ))
          then (N : ℂ) else 0 := fun j =>
        sum_exp_orthog hN (hboundA q.1 q.2.1 j) (hboundB q.2.2 j)
    simp_rw [hfactor]
    by_cases hall : ∀ j ∈ Finset.Icc h k,
        (q.1 : ℕ) ^ (j : ℕ) + ∑ i : Fin n, ((q.2.1 i : ℕ) ^ (j : ℕ)) =
          ∑ i : Fin (n+1), ((q.2.2 i : ℕ) ^ (j : ℕ))
    · rw [if_pos hall]
      have : ∀ j : Finset.Icc h k,
          (if (q.1 : ℕ) ^ (j : ℕ) + ∑ i : Fin n, ((q.2.1 i : ℕ) ^ (j : ℕ)) =
              ∑ i : Fin (n+1), ((q.2.2 i : ℕ) ^ (j : ℕ))
            then (N : ℂ) else 0) = (N : ℂ) := fun j => if_pos (hall j.1 j.2)
      simp_rw [this]
      simp [Fintype.card_coe]
    · rw [if_neg hall]
      push_neg at hall
      obtain ⟨j₀, hj₀, hne⟩ := hall
      exact Finset.prod_eq_zero (Finset.mem_univ (⟨j₀, hj₀⟩ : Finset.Icc h k)) (if_neg hne)
  simp_rw [hinner]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  rw [Fintype.card_subtype]
  ring

/-- Mixed Fourier identity for the `S₂` count (a repeated coordinate): one weighted-`2`
exponential sum times two `B`-exponential sums. -/
lemma fourier_TEq {k h N n : ℕ} (hN : 0 < N) (B : Finset ℕ)
    (hboundH : ∀ (w : B) (x'' : Fin n → B) (j : Finset.Icc h k),
      2 * (w : ℕ) ^ (j : ℕ) + ∑ i : Fin n, (x'' i : ℕ) ^ (j : ℕ) < N)
    (hboundB : ∀ (y : Fin (n+2) → B) (j : Finset.Icc h k),
      ∑ i : Fin (n+2), (y i : ℕ) ^ (j : ℕ) < N) :
    (∑ ξ : Finset.Icc h k → Fin N,
      expSumW 2 k h N B ξ * (expSumW 1 k h N B ξ) ^ n *
        (starRingEnd ℂ (expSumW 1 k h N B ξ)) ^ (n+2)) =
      (N : ℂ) ^ (Finset.Icc h k).card *
        (Fintype.card {q : B × ((Fin n → B) × (Fin (n+2) → B)) //
          ∀ j ∈ Finset.Icc h k,
            2 * (q.1 : ℕ) ^ (j : ℕ) + ∑ i : Fin n, ((q.2.1 i : ℕ) ^ (j : ℕ)) =
              ∑ i : Fin (n+2), ((q.2.2 i : ℕ) ^ (j : ℕ))} : ℂ) := by
  have hexpand : ∀ ξ : Finset.Icc h k → Fin N,
      expSumW 2 k h N B ξ * (expSumW 1 k h N B ξ) ^ n *
        (starRingEnd ℂ (expSumW 1 k h N B ξ)) ^ (n+2) =
        ∑ q : B × ((Fin n → B) × (Fin (n+2) → B)),
          ∏ j : Finset.Icc h k,
            Complex.exp (2 * Real.pi * Complex.I *
              (((((2 * (q.1 : ℕ) ^ (j : ℕ) + ∑ i : Fin n, ((q.2.1 i : ℕ) ^ (j : ℕ)) : ℕ) : ℤ) -
                ((∑ i : Fin (n+2), ((q.2.2 i : ℕ) ^ (j : ℕ)) : ℕ) : ℤ)) *
                (ξ j : ℕ) : ℤ) : ℂ) / (N : ℂ)) := by
    intro ξ
    rw [star_expSumW]
    simp only [expSumW]
    rw [Fintype.sum_pow, Fintype.sum_pow]
    simp_rw [prod_expSumW_term, prod_star_expSumW_term]
    simp only [Nat.one_mul]
    rw [mul_assoc, Finset.sum_mul_sum, ← Fintype.sum_prod_type',
      Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun q _ => ?_
    exact exp_combine_three N hN _ _ _ _
      (fun j => by push_cast; ring)
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  have hinner : ∀ q : B × ((Fin n → B) × (Fin (n+2) → B)),
      (∑ ξ : Finset.Icc h k → Fin N,
        ∏ j : Finset.Icc h k,
          Complex.exp (2 * Real.pi * Complex.I *
            (((((2 * (q.1 : ℕ) ^ (j : ℕ) + ∑ i : Fin n, ((q.2.1 i : ℕ) ^ (j : ℕ)) : ℕ) : ℤ) -
              ((∑ i : Fin (n+2), ((q.2.2 i : ℕ) ^ (j : ℕ)) : ℕ) : ℤ)) *
              (ξ j : ℕ) : ℤ) : ℂ) / (N : ℂ))) =
        if ∀ j ∈ Finset.Icc h k,
            2 * (q.1 : ℕ) ^ (j : ℕ) + ∑ i : Fin n, ((q.2.1 i : ℕ) ^ (j : ℕ)) =
              ∑ i : Fin (n+2), ((q.2.2 i : ℕ) ^ (j : ℕ))
        then (N : ℂ) ^ (Finset.Icc h k).card else 0 := by
    intro q
    rw [← Fintype.prod_sum (fun (j : Finset.Icc h k) (ξj : Fin N) =>
      Complex.exp (2 * Real.pi * Complex.I *
        (((((2 * (q.1 : ℕ) ^ (j : ℕ) + ∑ i : Fin n, ((q.2.1 i : ℕ) ^ (j : ℕ)) : ℕ) : ℤ) -
          ((∑ i : Fin (n+2), ((q.2.2 i : ℕ) ^ (j : ℕ)) : ℕ) : ℤ)) *
          (ξj : ℕ) : ℤ) : ℂ) / (N : ℂ)))]
    have hfactor : ∀ j : Finset.Icc h k,
        (∑ ξj : Fin N,
          Complex.exp (2 * Real.pi * Complex.I *
            (((((2 * (q.1 : ℕ) ^ (j : ℕ) + ∑ i : Fin n, ((q.2.1 i : ℕ) ^ (j : ℕ)) : ℕ) : ℤ) -
              ((∑ i : Fin (n+2), ((q.2.2 i : ℕ) ^ (j : ℕ)) : ℕ) : ℤ)) *
              (ξj : ℕ) : ℤ) : ℂ) / (N : ℂ))) =
          if 2 * (q.1 : ℕ) ^ (j : ℕ) + ∑ i : Fin n, ((q.2.1 i : ℕ) ^ (j : ℕ)) =
              ∑ i : Fin (n+2), ((q.2.2 i : ℕ) ^ (j : ℕ))
          then (N : ℂ) else 0 := fun j =>
        sum_exp_orthog hN (hboundH q.1 q.2.1 j) (hboundB q.2.2 j)
    simp_rw [hfactor]
    by_cases hall : ∀ j ∈ Finset.Icc h k,
        2 * (q.1 : ℕ) ^ (j : ℕ) + ∑ i : Fin n, ((q.2.1 i : ℕ) ^ (j : ℕ)) =
          ∑ i : Fin (n+2), ((q.2.2 i : ℕ) ^ (j : ℕ))
    · rw [if_pos hall]
      have : ∀ j : Finset.Icc h k,
          (if 2 * (q.1 : ℕ) ^ (j : ℕ) + ∑ i : Fin n, ((q.2.1 i : ℕ) ^ (j : ℕ)) =
              ∑ i : Fin (n+2), ((q.2.2 i : ℕ) ^ (j : ℕ))
            then (N : ℂ) else 0) = (N : ℂ) := fun j => if_pos (hall j.1 j.2)
      simp_rw [this]
      simp [Fintype.card_coe]
    · rw [if_neg hall]
      push_neg at hall
      obtain ⟨j₀, hj₀, hne⟩ := hall
      exact Finset.prod_eq_zero (Finset.mem_univ (⟨j₀, hj₀⟩ : Finset.Icc h k)) (if_neg hne)
  simp_rw [hinner]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  rw [Fintype.card_subtype]
  ring

end SmallVarFourierAux


end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
