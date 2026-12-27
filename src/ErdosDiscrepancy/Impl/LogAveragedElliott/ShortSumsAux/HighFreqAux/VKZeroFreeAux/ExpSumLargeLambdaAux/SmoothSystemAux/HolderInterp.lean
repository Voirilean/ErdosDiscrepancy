import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.Defs

/-!
# Hölder interpolation for incomplete Vinogradov counts `J_{s,k,h}(B)` (Ford (4.19))

Proves `VKIncompleteCountInterpStatement`: for `h ≤ k`, `1 ≤ a < b`, and `a ≤ s ≤ b`,
`J_{s,k,h}(B) ≤ J_{a,k,h}(B)^{(b-s)/(b-a)} · J_{b,k,h}(B)^{(s-a)/(b-a)}`.

Proof follows Ford (2002), §4 eq. (4.19) (p. 41): embed the moment vector
`φ(x) = (x^h, …, x^k)` into `(ℤ / Nℤ)^{[h,k]}` for `N = b · max_{x ∈ B} (x + 1)^k + 1`,
apply finite Fourier orthogonality to obtain `J_{r,k,h}(B) = N^{-|[h,k]|} ∑_ξ |F(ξ)|^{2r}`
for all `r ≤ b`, and conclude by finite Hölder's inequality (`Real.inner_le_Lp_mul_Lq`).
-/

noncomputable section

open scoped BigOperators Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-- The Hölder interpolation statement (Ford (4.19), p. 41) for `VKIncompleteCount`. -/
def VKIncompleteCountInterpStatement : Prop :=
  ∀ (k h : ℕ) (B : Finset ℕ) (a s b : ℕ), h ≤ k → 1 ≤ a → a < b → a ≤ s → s ≤ b →
    (VKIncompleteCount s k h B : ℝ) ≤
      (VKIncompleteCount a k h B : ℝ) ^ (((b - s : ℕ) : ℝ) / ((b - a : ℕ) : ℝ)) *
      (VKIncompleteCount b k h B : ℝ) ^ (((s - a : ℕ) : ℝ) / ((b - a : ℕ) : ℝ))

namespace HolderInterpAux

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

/-- Exponential sum associated to `B` and frequency vector `ξ : Finset.Icc h k → Fin N`. -/
private def expSum (k h N : ℕ) (B : Finset ℕ) (ξ : Finset.Icc h k → Fin N) : ℂ :=
  ∑ x : B,
    Complex.exp (2 * Real.pi * Complex.I *
      (∑ j : Finset.Icc h k, (((x : ℕ) ^ (j : ℕ) * (ξ j : ℕ) : ℕ) : ℂ)) / (N : ℂ))

/-- Conjugate of `expSum`: flips the sign in the exponent. -/
private lemma star_expSum (k h N : ℕ) (B : Finset ℕ) (ξ : Finset.Icc h k → Fin N) :
    starRingEnd ℂ (expSum k h N B ξ) =
      ∑ x : B,
        Complex.exp (-(2 * Real.pi * Complex.I *
          (∑ j : Finset.Icc h k, (((x : ℕ) ^ (j : ℕ) * (ξ j : ℕ) : ℕ) : ℂ)) / (N : ℂ))) := by
  unfold expSum
  rw [map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_sum,
    map_natCast]
  ring

/-- Product of `expSum` factors over `Fin r` combines into a single exponential of power sums. -/
private lemma prod_expSum_term {k h N r : ℕ} {B : Finset ℕ} (ξ : Finset.Icc h k → Fin N)
    (x : Fin r → B) :
    (∏ i : Fin r,
        Complex.exp (2 * Real.pi * Complex.I *
          (∑ j : Finset.Icc h k, ((((x i : ℕ) ^ (j : ℕ) * (ξ j : ℕ) : ℕ) : ℂ))) / (N : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I *
        (∑ j : Finset.Icc h k,
          (((∑ i : Fin r, (x i : ℕ) ^ (j : ℕ)) * (ξ j : ℕ) : ℕ) : ℂ)) / (N : ℂ)) := by
  rw [← Complex.exp_sum]
  congr 1
  rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_comm]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  rw [Finset.sum_mul]

/-- Conjugate version of `prod_expSum_term`. -/
private lemma prod_star_expSum_term {k h N r : ℕ} {B : Finset ℕ} (ξ : Finset.Icc h k → Fin N)
    (y : Fin r → B) :
    (∏ i : Fin r,
        Complex.exp (-(2 * Real.pi * Complex.I *
          (∑ j : Finset.Icc h k, ((((y i : ℕ) ^ (j : ℕ) * (ξ j : ℕ) : ℕ) : ℂ))) / (N : ℂ)))) =
      Complex.exp (-(2 * Real.pi * Complex.I *
        (∑ j : Finset.Icc h k,
          (((∑ i : Fin r, (y i : ℕ) ^ (j : ℕ)) * (ξ j : ℕ) : ℕ) : ℂ)) / (N : ℂ))) := by
  rw [← Complex.exp_sum]
  congr 1
  rw [Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_comm]
  congr 3
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  rw [Finset.sum_mul]

/-- Fourier representation of `VKIncompleteCount r k h B` when `N` exceeds all `r`-fold
moment sums `∑_{i=1}^r x_i^j`. -/
private lemma fourier_repr {k h N r : ℕ} (hN : 0 < N) (B : Finset ℕ)
    (hbound : ∀ (x : Fin r → B) (j : Finset.Icc h k),
      ∑ i : Fin r, (x i : ℕ) ^ (j : ℕ) < N) :
    (∑ ξ : Finset.Icc h k → Fin N, (‖expSum k h N B ξ‖ ^ 2) ^ r) =
      (VKIncompleteCount r k h B : ℝ) * (N : ℝ) ^ (Finset.Icc h k).card := by
  have hC :
      (∑ ξ : Finset.Icc h k → Fin N, (((‖expSum k h N B ξ‖ ^ 2) ^ r : ℝ) : ℂ)) =
        (((VKIncompleteCount r k h B : ℝ) * (N : ℝ) ^ (Finset.Icc h k).card : ℝ) : ℂ) := by
    push_cast
    have hnorm : ∀ ξ : Finset.Icc h k → Fin N,
        ((‖expSum k h N B ξ‖ : ℂ) ^ 2) ^ r =
          expSum k h N B ξ ^ r * (starRingEnd ℂ (expSum k h N B ξ)) ^ r := by
      intro ξ
      rw [← mul_pow, Complex.mul_conj']
    simp_rw [hnorm]
    have hexpand : ∀ ξ : Finset.Icc h k → Fin N,
        expSum k h N B ξ ^ r * (starRingEnd ℂ (expSum k h N B ξ)) ^ r =
          ∑ xy : (Fin r → B) × (Fin r → B),
            ∏ j : Finset.Icc h k,
              Complex.exp (2 * Real.pi * Complex.I *
                (((((∑ i : Fin r, (xy.1 i : ℕ) ^ (j : ℕ) : ℕ) : ℤ) -
                  ((∑ i : Fin r, (xy.2 i : ℕ) ^ (j : ℕ) : ℕ) : ℤ)) *
                  (ξ j : ℕ) : ℤ) : ℂ) / (N : ℂ)) := by
      intro ξ
      rw [star_expSum, expSum, Fintype.sum_pow, Fintype.sum_pow]
      simp_rw [prod_expSum_term, prod_star_expSum_term]
      rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
      refine Finset.sum_congr rfl fun xy _ => ?_
      rw [← Complex.exp_add, ← Complex.exp_sum]
      congr 1
      rw [← Finset.sum_div, ← Finset.mul_sum]
      have hsub :
          ∑ j : Finset.Icc h k,
              (((((∑ i : Fin r, (xy.1 i : ℕ) ^ (j : ℕ) : ℕ) : ℤ) -
                ((∑ i : Fin r, (xy.2 i : ℕ) ^ (j : ℕ) : ℕ) : ℤ)) *
                (ξ j : ℕ) : ℤ) : ℂ) =
            (∑ j : Finset.Icc h k,
              (((∑ i : Fin r, (xy.1 i : ℕ) ^ (j : ℕ)) * (ξ j : ℕ) : ℕ) : ℂ)) -
            (∑ j : Finset.Icc h k,
              (((∑ i : Fin r, (xy.2 i : ℕ) ^ (j : ℕ)) * (ξ j : ℕ) : ℕ) : ℂ)) := by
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
              (((((∑ i : Fin r, (xy.1 i : ℕ) ^ (j : ℕ) : ℕ) : ℤ) -
                ((∑ i : Fin r, (xy.2 i : ℕ) ^ (j : ℕ) : ℕ) : ℤ)) *
                (ξ j : ℕ) : ℤ) : ℂ) / (N : ℂ))) =
          if ∀ j ∈ Finset.Icc h k,
              ∑ i : Fin r, (xy.1 i : ℕ) ^ j = ∑ i : Fin r, (xy.2 i : ℕ) ^ j
          then (N : ℂ) ^ (Finset.Icc h k).card else 0 := by
      intro xy
      rw [← Fintype.prod_sum (fun (j : Finset.Icc h k) (ξj : Fin N) =>
        Complex.exp (2 * Real.pi * Complex.I *
          (((((∑ i : Fin r, (xy.1 i : ℕ) ^ (j : ℕ) : ℕ) : ℤ) -
            ((∑ i : Fin r, (xy.2 i : ℕ) ^ (j : ℕ) : ℕ) : ℤ)) *
            (ξj : ℕ) : ℤ) : ℂ) / (N : ℂ)))]
      have hfactor : ∀ j : Finset.Icc h k,
          (∑ ξj : Fin N,
            Complex.exp (2 * Real.pi * Complex.I *
              (((((∑ i : Fin r, (xy.1 i : ℕ) ^ (j : ℕ) : ℕ) : ℤ) -
                ((∑ i : Fin r, (xy.2 i : ℕ) ^ (j : ℕ) : ℕ) : ℤ)) *
                (ξj : ℕ) : ℤ) : ℂ) / (N : ℂ))) =
            if ∑ i : Fin r, (xy.1 i : ℕ) ^ (j : ℕ) = ∑ i : Fin r, (xy.2 i : ℕ) ^ (j : ℕ)
            then (N : ℂ) else 0 := fun j =>
        sum_exp_orthog hN (hbound xy.1 j) (hbound xy.2 j)
      simp_rw [hfactor]
      by_cases hall : ∀ j ∈ Finset.Icc h k,
          ∑ i : Fin r, (xy.1 i : ℕ) ^ j = ∑ i : Fin r, (xy.2 i : ℕ) ^ j
      · rw [if_pos hall]
        have : ∀ j : Finset.Icc h k,
            (if ∑ i : Fin r, (xy.1 i : ℕ) ^ (j : ℕ) = ∑ i : Fin r, (xy.2 i : ℕ) ^ (j : ℕ)
              then (N : ℂ) else 0) = (N : ℂ) := fun j => if_pos (hall j.1 j.2)
        simp_rw [this]
        simp [Fintype.card_coe]
      · rw [if_neg hall]
        push_neg at hall
        obtain ⟨j₀, hj₀, hne⟩ := hall
        exact Finset.prod_eq_zero (Finset.mem_univ (⟨j₀, hj₀⟩ : Finset.Icc h k)) (if_neg hne)
    simp_rw [hinner]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    congr 1
    unfold VKIncompleteCount
    rw [Fintype.card_subtype]
  have hre := congrArg Complex.re hC
  rw [Complex.re_sum] at hre
  simp only [Complex.ofReal_re] at hre
  exact hre

/-- Finite Hölder interpolation for nonnegative sums of powers:
`∑ c_i^s ≤ (∑ c_i^a)^θ · (∑ c_i^b)^{1-θ}` where `s = θ a + (1 - θ) b`. -/
private lemma sum_pow_interp {ι : Type*} [Fintype ι] (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i)
    {a s b : ℕ} (ha : 1 ≤ a) (has : a < s) (hsb : s < b) :
    (∑ i : ι, c i ^ s) ≤
      (∑ i : ι, c i ^ a) ^ (((b - s : ℕ) : ℝ) / ((b - a : ℕ) : ℝ)) *
      (∑ i : ι, c i ^ b) ^ (((s - a : ℕ) : ℝ) / ((b - a : ℕ) : ℝ)) := by
  set θ : ℝ := ((b - s : ℕ) : ℝ) / ((b - a : ℕ) : ℝ)
  set η : ℝ := ((s - a : ℕ) : ℝ) / ((b - a : ℕ) : ℝ)
  have hba_pos : (0 : ℝ) < ((b - a : ℕ) : ℝ) := by exact_mod_cast (show 0 < b - a by omega)
  have hθ_pos : 0 < θ := div_pos (by exact_mod_cast (show 0 < b - s by omega)) hba_pos
  have hη_pos : 0 < η := div_pos (by exact_mod_cast (show 0 < s - a by omega)) hba_pos
  have hθη : θ + η = 1 := by
    dsimp [θ, η]
    rw [← add_div, ← Nat.cast_add, show (b - s) + (s - a) = b - a by omega,
      div_self hba_pos.ne']
  have hconv : θ * (a : ℝ) + η * (b : ℝ) = (s : ℝ) := by
    dsimp [θ, η]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hba_pos.ne']
    have h1 : ((b - s : ℕ) : ℝ) = (b : ℝ) - (s : ℝ) := Nat.cast_sub hsb.le
    have h2 : ((s - a : ℕ) : ℝ) = (s : ℝ) - (a : ℝ) := Nat.cast_sub has.le
    have h3 : ((b - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) := Nat.cast_sub (le_trans has.le hsb.le)
    rw [h1, h2, h3]
    ring
  have hpq : (1 / θ).IsConjExponent (1 / η) := by
    refine ⟨?_, ?_⟩
    · rw [one_lt_div hθ_pos]
      linarith
    · simp [one_div_one_div, hθη]
  have hsplit : ∀ i : ι, c i ^ s = (c i ^ a) ^ θ * (c i ^ b) ^ η := by
    intro i
    by_cases h0 : c i = 0
    · rw [h0, zero_pow (by omega : s ≠ 0), zero_pow (by omega : a ≠ 0),
        Real.zero_rpow hθ_pos.ne', zero_mul]
    · have hpos : 0 < c i := lt_of_le_of_ne (hc i) (Ne.symm h0)
      rw [← Real.rpow_natCast (c i) s, ← Real.rpow_natCast (c i) a, ← Real.rpow_natCast (c i) b,
        ← Real.rpow_mul hpos.le, ← Real.rpow_mul hpos.le, ← Real.rpow_add hpos]
      congr 1
      linarith [hconv]
  calc
    (∑ i : ι, c i ^ s) = ∑ i : ι, (c i ^ a) ^ θ * (c i ^ b) ^ η := by
      refine Finset.sum_congr rfl fun i _ => hsplit i
    _ ≤ (∑ i : ι, ((c i ^ a) ^ θ) ^ (1 / θ)) ^ (1 / (1 / θ)) *
        (∑ i : ι, ((c i ^ b) ^ η) ^ (1 / η)) ^ (1 / (1 / η)) := by
      have h := Real.inner_le_Lp_mul_Lq Finset.univ
        (fun i : ι => (c i ^ a) ^ θ) (fun i : ι => (c i ^ b) ^ η) hpq
      simpa [Real.rpow_nonneg (pow_nonneg (hc _) _) _, abs_of_nonneg] using h
    _ = (∑ i : ι, c i ^ a) ^ θ * (∑ i : ι, c i ^ b) ^ η := by
      have hpa : ∀ i : ι, ((c i ^ a) ^ θ) ^ (1 / θ) = c i ^ a := fun i => by
        rw [← Real.rpow_mul (pow_nonneg (hc i) a), mul_one_div_cancel hθ_pos.ne', Real.rpow_one]
      have hpb : ∀ i : ι, ((c i ^ b) ^ η) ^ (1 / η) = c i ^ b := fun i => by
        rw [← Real.rpow_mul (pow_nonneg (hc i) b), mul_one_div_cancel hη_pos.ne', Real.rpow_one]
      simp_rw [hpa, hpb, one_div_one_div]

end HolderInterpAux

/-- Ford (2002), §4 eq. (4.19): Hölder interpolation for `VKIncompleteCount`. -/
theorem vk_incompleteCount_interp : VKIncompleteCountInterpStatement := by
  intro k h B a s b hhk ha hab has hsb
  by_cases hsa : s = a
  · subst hsa
    have hba_pos : (0 : ℝ) < ((b - s : ℕ) : ℝ) := by exact_mod_cast (show 0 < b - s by omega)
    simp [div_self hba_pos.ne']
  by_cases hsb_eq : s = b
  · subst hsb_eq
    have hba_pos : (0 : ℝ) < ((s - a : ℕ) : ℝ) := by exact_mod_cast (show 0 < s - a by omega)
    simp [div_self hba_pos.ne']
  have has' : a < s := lt_of_le_of_ne has (Ne.symm hsa)
  have hsb' : s < b := lt_of_le_of_ne hsb hsb_eq
  set M : ℕ := B.sup (fun x => (x + 1) ^ k)
  set N : ℕ := b * M + 1
  have hN : 0 < N := Nat.succ_pos _
  have hbound_r : ∀ r : ℕ, r ≤ b → ∀ (x : Fin r → B) (j : Finset.Icc h k),
      ∑ i : Fin r, (x i : ℕ) ^ (j : ℕ) < N := by
    intro r hr x j
    have hj : (j : ℕ) ≤ k := (Finset.mem_Icc.mp j.2).2
    have hterm : ∀ i : Fin r, (x i : ℕ) ^ (j : ℕ) ≤ M := fun i => by
      calc (x i : ℕ) ^ (j : ℕ)
          ≤ ((x i : ℕ) + 1) ^ (j : ℕ) := Nat.pow_le_pow_left (Nat.le_succ _) _
        _ ≤ ((x i : ℕ) + 1) ^ k := Nat.pow_le_pow_right (Nat.succ_pos _) hj
        _ ≤ M := Finset.le_sup (f := fun y => (y + 1) ^ k) (x i).2
    calc
      ∑ i : Fin r, (x i : ℕ) ^ (j : ℕ) ≤ ∑ _i : Fin r, M :=
        Finset.sum_le_sum fun i _ => hterm i
      _ = r * M := by simp
      _ ≤ b * M := Nat.mul_le_mul_right M hr
      _ < b * M + 1 := Nat.lt_succ_self _
  have hJs := HolderInterpAux.fourier_repr hN B (hbound_r s hsb)
  have hJa := HolderInterpAux.fourier_repr hN B (hbound_r a hab.le)
  have hJb := HolderInterpAux.fourier_repr hN B (hbound_r b le_rfl)
  set W : ℝ := (N : ℝ) ^ (Finset.Icc h k).card
  have hW_pos : 0 < W := pow_pos (by exact_mod_cast hN) _
  set θ : ℝ := ((b - s : ℕ) : ℝ) / ((b - a : ℕ) : ℝ)
  set η : ℝ := ((s - a : ℕ) : ℝ) / ((b - a : ℕ) : ℝ)
  have hba_pos : (0 : ℝ) < ((b - a : ℕ) : ℝ) := by exact_mod_cast (show 0 < b - a by omega)
  have hθη : θ + η = 1 := by
    dsimp [θ, η]
    rw [← add_div, ← Nat.cast_add, show (b - s) + (s - a) = b - a by omega,
      div_self hba_pos.ne']
  have hholder := HolderInterpAux.sum_pow_interp
    (fun ξ : Finset.Icc h k → Fin N => ‖HolderInterpAux.expSum k h N B ξ‖ ^ 2)
    (fun _ => sq_nonneg _) ha has' hsb'
  rw [hJs, hJa, hJb] at hholder
  have hmul : (VKIncompleteCount s k h B : ℝ) * W ≤
      ((VKIncompleteCount a k h B : ℝ) ^ θ * (VKIncompleteCount b k h B : ℝ) ^ η) * W := by
    calc
      (VKIncompleteCount s k h B : ℝ) * W
          ≤ ((VKIncompleteCount a k h B : ℝ) * W) ^ θ *
              ((VKIncompleteCount b k h B : ℝ) * W) ^ η := hholder
      _ = ((VKIncompleteCount a k h B : ℝ) ^ θ * W ^ θ) *
            ((VKIncompleteCount b k h B : ℝ) ^ η * W ^ η) := by
          rw [Real.mul_rpow (Nat.cast_nonneg _) hW_pos.le,
              Real.mul_rpow (Nat.cast_nonneg _) hW_pos.le]
      _ = ((VKIncompleteCount a k h B : ℝ) ^ θ * (VKIncompleteCount b k h B : ℝ) ^ η) *
            (W ^ θ * W ^ η) := by ring
      _ = ((VKIncompleteCount a k h B : ℝ) ^ θ * (VKIncompleteCount b k h B : ℝ) ^ η) * W := by
          rw [← Real.rpow_add hW_pos, hθη, Real.rpow_one]
  exact le_of_mul_le_mul_right hmul hW_pos

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
