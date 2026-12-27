import ErdosDiscrepancy.Impl.S4CaseAux.Defs

/-!
# Ford Lemma 4.1 (`S₄` case): Hölder bound (4.8)

Proves `vk_lemma41_s4_holder : VKLemma41S4HolderStatement`: under `VKLemma41Hyp k h t s r η P R`,
`VKLemma41T k h t s r P R ≤ (VKS4WSum k h t s r P R) ^ (2 * s - 2 * t)`.

Reference: Kevin Ford, *Vinogradov's integral and bounds for the Riemann zeta function*,
Proc. London Math. Soc. (3) 85 (2002), 565–633, §4 eq. (4.8), pp. 34–35.

Proof route:
1. Embed the moment vectors `Φ(x)_j = ∑ x_a^j` (`j ∈ [h, k]`) into `(ℤ / Nℤ)^{[h, k]}` with
   `N = s * (⌊P⌋₊ + 1)^k + 1`.
2. For fixed `q, p : Fin (s - t) → VKS4WSupport r P R`, express the fixed-`(q, p)` count
   `T(q, p)` by finite Fourier orthogonality using `F_vec q ξ` and `f_single q_i ξ`.
3. Apply the finite `2(s - t)`-function Hölder inequality (proved via weighted AM–GM
   `Real.geom_mean_le_arith_mean_weighted`) to bound `T(q, p)` by
   `∏_i W(q_i)^{1/(2s-2t)} * ∏_i W(p_i)^{1/(2s-2t)}`, using Parseval for `|F_vec q|^2 |f(q_i)|^(2m)`
   and monotonicity of the coprimality condition into `W(q_i)`.
4. Sum over `q, p : Fin (s - t) → VKS4WSupport r P R` to obtain `VKS4WSum^{2(s - t)}`.
-/

noncomputable section

open scoped BigOperators Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

namespace S4HolderAux

/-! ## Step 1: 1D discrete Fourier orthogonality -/

/-- 1D discrete Fourier orthogonality on `Fin N` for natural numbers `u, v < N`. -/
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

/-- Multi-dimensional discrete Fourier orthogonality on `Finset.Icc h k → Fin N`. -/
private lemma sum_exp_orthog_vec {k h N : ℕ} (hN : 0 < N)
    {u v : Finset.Icc h k → ℕ}
    (hu : ∀ j : Finset.Icc h k, u j < N) (hv : ∀ j : Finset.Icc h k, v j < N) :
    (∑ ξ : Finset.Icc h k → Fin N,
        Complex.exp (2 * Real.pi * Complex.I *
          (∑ j : Finset.Icc h k, (((u j : ℕ) * (ξ j : ℕ) : ℕ) : ℂ)) / (N : ℂ)) *
        Complex.exp (-(2 * Real.pi * Complex.I *
          (∑ j : Finset.Icc h k, (((v j : ℕ) * (ξ j : ℕ) : ℕ) : ℂ)) / (N : ℂ)))) =
      if ∀ j : Finset.Icc h k, u j = v j then (N : ℂ) ^ (Finset.Icc h k).card else 0 := by
  have hterm : ∀ ξ : Finset.Icc h k → Fin N,
      Complex.exp (2 * Real.pi * Complex.I *
        (∑ j : Finset.Icc h k, (((u j : ℕ) * (ξ j : ℕ) : ℕ) : ℂ)) / (N : ℂ)) *
      Complex.exp (-(2 * Real.pi * Complex.I *
        (∑ j : Finset.Icc h k, (((v j : ℕ) * (ξ j : ℕ) : ℕ) : ℂ)) / (N : ℂ))) =
      ∏ j : Finset.Icc h k,
        Complex.exp (2 * Real.pi * Complex.I *
          ((((u j : ℤ) - (v j : ℤ)) * (ξ j : ℕ) : ℤ) : ℂ) / (N : ℂ)) := by
    intro ξ
    rw [← Complex.exp_add, ← Complex.exp_sum]
    congr 1
    rw [← Finset.sum_div, ← Finset.mul_sum]
    have hsub :
        ∑ j : Finset.Icc h k, ((((u j : ℤ) - (v j : ℤ)) * (ξ j : ℕ) : ℤ) : ℂ) =
          (∑ j : Finset.Icc h k, (((u j : ℕ) * (ξ j : ℕ) : ℕ) : ℂ)) -
          (∑ j : Finset.Icc h k, (((v j : ℕ) * (ξ j : ℕ) : ℕ) : ℂ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      ring
    rw [hsub]
    ring
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (j : Finset.Icc h k) (ξj : Fin N) =>
    Complex.exp (2 * Real.pi * Complex.I *
      ((((u j : ℤ) - (v j : ℤ)) * (ξj : ℕ) : ℤ) : ℂ) / (N : ℂ)))]
  have hfactor : ∀ j : Finset.Icc h k,
      (∑ ξj : Fin N,
        Complex.exp (2 * Real.pi * Complex.I *
          ((((u j : ℤ) - (v j : ℤ)) * (ξj : ℕ) : ℤ) : ℂ) / (N : ℂ))) =
        if u j = v j then (N : ℂ) else 0 := fun j =>
    sum_exp_orthog hN (hu j) (hv j)
  simp_rw [hfactor]
  by_cases hall : ∀ j : Finset.Icc h k, u j = v j
  · rw [if_pos hall]
    have : ∀ j : Finset.Icc h k, (if u j = v j then (N : ℂ) else 0) = (N : ℂ) :=
      fun j => if_pos (hall j)
    simp_rw [this]
    simp [Fintype.card_coe]
  · rw [if_neg hall]
    push_neg at hall
    obtain ⟨j₀, hne⟩ := hall
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (if_neg hne)

/-! ## Step 2: Generalized finite Hölder inequality via weighted AM–GM -/

private lemma prod_rpow_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Real.mul_rpow ha0 hs0, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- Generalized finite Hölder inequality for `K = Fintype.card ι ≥ 1` nonnegative functions:
`∑ ξ, ∏ l, g l ξ ≤ ∏ l, (∑ ξ, (g l ξ) ^ K) ^ (1 / K)`. -/
private lemma sum_prod_le_prod_lp {ι Ω : Type*} [Fintype ι] [Fintype Ω]
    (hK : 0 < Fintype.card ι) (g : ι → Ω → ℝ) (hg : ∀ l ξ, 0 ≤ g l ξ) :
    (∑ ξ : Ω, ∏ l : ι, g l ξ) ≤
      ∏ l : ι, (∑ ξ : Ω, (g l ξ) ^ (Fintype.card ι)) ^ (1 / (Fintype.card ι : ℝ)) := by
  set K : ℕ := Fintype.card ι
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'
  set S : ι → ℝ := fun l => ∑ ξ : Ω, (g l ξ) ^ K
  have hS_nonneg : ∀ l, 0 ≤ S l := fun l =>
    Finset.sum_nonneg fun ξ _ => pow_nonneg (hg l ξ) K
  by_cases hzero : ∃ l₀ : ι, S l₀ = 0
  · obtain ⟨l₀, hl₀⟩ := hzero
    have hgl₀ : ∀ ξ : Ω, g l₀ ξ = 0 := by
      intro ξ
      have hterm0 : (g l₀ ξ) ^ K = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun ω _ => pow_nonneg (hg l₀ ω) K)).mp hl₀
          ξ (Finset.mem_univ ξ)
      exact pow_eq_zero hterm0
    have hlhs : (∑ ξ : Ω, ∏ l : ι, g l ξ) = 0 := by
      refine Finset.sum_eq_zero fun ξ _ => ?_
      exact Finset.prod_eq_zero (Finset.mem_univ l₀) (hgl₀ ξ)
    rw [hlhs]
    exact Finset.prod_nonneg fun l _ => Real.rpow_nonneg (hS_nonneg l) _
  · push_neg at hzero
    have hS_pos : ∀ l, 0 < S l := fun l => lt_of_le_of_ne (hS_nonneg l) (Ne.symm (hzero l))
    set P_prod : ℝ := ∏ l : ι, (S l) ^ (1 / (K : ℝ))
    have hP_pos : 0 < P_prod :=
      Finset.prod_pos fun l _ => Real.rpow_pos_of_pos (hS_pos l) _
    have hpt : ∀ ξ : Ω,
        (∏ l : ι, g l ξ) / P_prod ≤ ∑ l : ι, (1 / (K : ℝ)) * ((g l ξ) ^ K / S l) := by
      intro ξ
      have hw_nonneg : ∀ l ∈ (Finset.univ : Finset ι), (0 : ℝ) ≤ 1 / (K : ℝ) :=
        fun _ _ => by positivity
      have hw_sum : ∑ _l ∈ (Finset.univ : Finset ι), (1 / (K : ℝ)) = 1 := by
        simp [K, hK_ne]
      have hz_nonneg : ∀ l ∈ (Finset.univ : Finset ι), 0 ≤ (g l ξ) ^ K / S l :=
        fun l _ => div_nonneg (pow_nonneg (hg l ξ) K) (hS_nonneg l)
      have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
        (fun _ => 1 / (K : ℝ)) (fun l => (g l ξ) ^ K / S l) hw_nonneg hw_sum hz_nonneg
      have hlhs_eq :
          ∏ l : ι, ((g l ξ) ^ K / S l) ^ (1 / (K : ℝ)) = (∏ l : ι, g l ξ) / P_prod := by
        rw [← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun l _ => ?_
        rw [Real.div_rpow (pow_nonneg (hg l ξ) K) (hS_nonneg l)]
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul (hg l ξ), mul_one_div_cancel hK_ne, Real.rpow_one]
      rwa [hlhs_eq] at hamgm
    have hsum_le : (∑ ξ : Ω, ∏ l : ι, g l ξ) / P_prod ≤ 1 := by
      calc (∑ ξ : Ω, ∏ l : ι, g l ξ) / P_prod
          = ∑ ξ : Ω, (∏ l : ι, g l ξ) / P_prod := Finset.sum_div _ _ _
        _ ≤ ∑ ξ : Ω, ∑ l : ι, (1 / (K : ℝ)) * ((g l ξ) ^ K / S l) :=
            Finset.sum_le_sum fun ξ _ => hpt ξ
        _ = ∑ l : ι, ∑ ξ : Ω, (1 / (K : ℝ)) * ((g l ξ) ^ K / S l) := Finset.sum_comm
        _ = ∑ l : ι, (1 / (K : ℝ)) * ((∑ ξ : Ω, (g l ξ) ^ K) / S l) := by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [← Finset.mul_sum, ← Finset.sum_div]
        _ = ∑ _l : ι, (1 / (K : ℝ)) := by
            refine Finset.sum_congr rfl fun l _ => ?_
            change (1 / (K : ℝ)) * (S l / S l) = 1 / (K : ℝ)
            rw [div_self (hS_pos l).ne', mul_one]
        _ = 1 := by simp [K, hK_ne]
    exact (div_le_one hP_pos).mp hsum_le

/-! ## Step 3: Exponential sums and Parseval identities for `T(q, p)` and `W(q₀)` -/

/-- The basic additive character `e_N(ξ · v)` for `v : Finset.Icc h k → ℕ`. -/
private def eVec {k h N : ℕ} (ξ : Finset.Icc h k → Fin N) (v : Finset.Icc h k → ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I *
    (∑ j : Finset.Icc h k, (((v j : ℕ) * (ξ j : ℕ) : ℕ) : ℂ)) / (N : ℂ))

private lemma star_eVec {k h N : ℕ} (ξ : Finset.Icc h k → Fin N) (v : Finset.Icc h k → ℕ) :
    starRingEnd ℂ (eVec ξ v) =
      Complex.exp (-(2 * Real.pi * Complex.I *
        (∑ j : Finset.Icc h k, (((v j : ℕ) * (ξ j : ℕ) : ℕ) : ℂ)) / (N : ℂ))) := by
  unfold eVec
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_sum,
    map_natCast]
  ring

private lemma eVec_add {k h N : ℕ} (ξ : Finset.Icc h k → Fin N)
    (v w : Finset.Icc h k → ℕ) :
    eVec ξ (fun j => v j + w j) = eVec ξ v * eVec ξ w := by
  unfold eVec
  rw [← Complex.exp_add]
  congr 1
  have hsum :
      ∑ j : Finset.Icc h k, ((((v j + w j) * (ξ j : ℕ) : ℕ) : ℂ)) =
        (∑ j : Finset.Icc h k, (((v j * (ξ j : ℕ) : ℕ) : ℂ))) +
        (∑ j : Finset.Icc h k, (((w j * (ξ j : ℕ) : ℕ) : ℂ))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  rw [hsum]
  ring

private lemma prod_eVec {k h N m : ℕ} (ξ : Finset.Icc h k → Fin N)
    (v : Fin m → Finset.Icc h k → ℕ) :
    (∏ i : Fin m, eVec ξ (v i)) = eVec ξ (fun j => ∑ i : Fin m, v i j) := by
  unfold eVec
  rw [← Complex.exp_sum]
  congr 1
  rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_comm]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  rw [Finset.sum_mul]

/-- The `t`-tuple exponential sum `F_q(ξ)` filtered by coprimality to all `q i`. -/
private def FVec (k h t s r N : ℕ) (P R : ℝ)
    (q : Fin (s - t) → VKS4WSupport r P R) (ξ : Finset.Icc h k → Fin N) : ℂ :=
  ∑ x ∈ (Finset.univ : Finset (Fin t → VKSmoothSet P R)).filter
      (fun x => ∀ i : Fin (s - t),
        Nat.Coprime (q i : ℕ) (VKJac41 h k t (fun a => (x a : ℕ))).natAbs),
    eVec ξ (fun j => ∑ a : Fin t, (x a : ℕ) ^ (j : ℕ))

/-- The 1-variable weighted exponential sum `f(q₀ · ξ; P/q₀, R)`. -/
private def fSingle (k h N : ℕ) (P R : ℝ) (q₀ : ℕ) (ξ : Finset.Icc h k → Fin N) : ℂ :=
  ∑ u : VKSmoothSet (P / (q₀ : ℝ)) R,
    eVec ξ (fun j => (q₀ * (u : ℕ)) ^ (j : ℕ))

/-- Fixed-`(q, p)` solution count `T(q, p)` (using `u_i ∈ C(P/q_i, R)` directly). -/
private def fixedCountT (k h t s r : ℕ) (P R : ℝ)
    (q p : Fin (s - t) → VKS4WSupport r P R) : ℕ :=
  Fintype.card
    { τ : (Fin t → VKSmoothSet P R) × (Fin t → VKSmoothSet P R) ×
          ((i : Fin (s - t)) → VKSmoothSet (P / ((q i : ℕ) : ℝ)) R) ×
          ((i : Fin (s - t)) → VKSmoothSet (P / ((p i : ℕ) : ℝ)) R) //
      (∀ i : Fin (s - t), Nat.Coprime (q i : ℕ) (VKJac41 h k t (fun a => (τ.1 a : ℕ))).natAbs) ∧
      (∀ i : Fin (s - t), Nat.Coprime (p i : ℕ) (VKJac41 h k t (fun a => (τ.2.1 a : ℕ))).natAbs) ∧
      (∀ j : Finset.Icc h k,
        ∑ a : Fin t, (τ.1 a : ℕ) ^ (j : ℕ) +
          ∑ i : Fin (s - t), ((q i : ℕ) * (τ.2.2.1 i : ℕ)) ^ (j : ℕ) =
        ∑ a : Fin t, (τ.2.1 a : ℕ) ^ (j : ℕ) +
          ∑ i : Fin (s - t), ((p i : ℕ) * (τ.2.2.2 i : ℕ)) ^ (j : ℕ)) }

/-- Decomposition of `VKLemma41T` as `∑ q, ∑ p, fixedCountT q p`. -/
private lemma VKLemma41T_eq_sum_fixedCountT {k h t s r : ℕ} {η P R : ℝ}
    (hyp : VKLemma41Hyp k h t s r η P R) :
    VKLemma41T k h t s r P R =
      ∑ q : Fin (s - t) → VKS4WSupport r P R,
        ∑ p : Fin (s - t) → VKS4WSupport r P R,
          fixedCountT k h t s r P R q p := by
  obtain ⟨_, _, _, hP1, _, _, hQ1, _, _, _, _, _⟩ := vk_lemma41_s4_basic k h t s r η P R hyp
  have hP0 : 0 ≤ P := by linarith
  have hsub : ∀ q₀ : VKS4WSupport r P R,
      VKSmoothSet (P / ((q₀ : ℕ) : ℝ)) R ⊆ VKSmoothSet P R := by
    intro q₀
    have hq_gt : VKS4Q r P < ((q₀ : ℕ) : ℝ) := (Finset.mem_filter.mp q₀.2).2
    have hq1 : (1 : ℝ) ≤ ((q₀ : ℕ) : ℝ) := by linarith
    exact VKSmoothSet_mono (div_le_self hP0 hq1)
  unfold VKLemma41T fixedCountT
  rw [← Fintype.sum_prod_type', ← Fintype.card_sigma]
  refine Fintype.card_congr ?_
  refine
    { toFun := fun ⟨τ, hτ⟩ =>
        ⟨(τ.q, τ.p),
          ⟨(τ.x, τ.y, fun i => ⟨(τ.u i : ℕ), hτ.1 i⟩, fun i => ⟨(τ.v i : ℕ), hτ.2.1 i⟩),
            ⟨hτ.2.2.1, hτ.2.2.2.1, fun j => hτ.2.2.2.2 j.1 j.2⟩⟩⟩
      invFun := fun ⟨(q, p), ⟨(x, y, u, v), hok⟩⟩ =>
        ⟨⟨x, y, q, p,
            fun i => ⟨(u i : ℕ), hsub (q i) (u i).2⟩,
            fun i => ⟨(v i : ℕ), hsub (p i) (v i).2⟩⟩,
          ⟨fun i => (u i).2, fun i => (v i).2,
            hok.1, hok.2.1, fun j hj => hok.2.2 ⟨j, hj⟩⟩⟩
      left_inv := fun ⟨τ, hτ⟩ => by
        ext; rfl
      right_inv := fun ⟨(q, p), ⟨(x, y, u, v), hok⟩⟩ => by
        rfl }

/-- Fourier representation of `fixedCountT q p` when `N` exceeds all moment sums. -/
private lemma fourier_fixedCountT {k h t s r N : ℕ} (hN : 0 < N) {P R : ℝ}
    (q p : Fin (s - t) → VKS4WSupport r P R)
    (hbound_q : ∀ (x : Fin t → VKSmoothSet P R)
      (u : (i : Fin (s - t)) → VKSmoothSet (P / ((q i : ℕ) : ℝ)) R)
      (j : Finset.Icc h k),
      ∑ a : Fin t, (x a : ℕ) ^ (j : ℕ) +
        ∑ i : Fin (s - t), ((q i : ℕ) * (u i : ℕ)) ^ (j : ℕ) < N)
    (hbound_p : ∀ (y : Fin t → VKSmoothSet P R)
      (v : (i : Fin (s - t)) → VKSmoothSet (P / ((p i : ℕ) : ℝ)) R)
      (j : Finset.Icc h k),
      ∑ a : Fin t, (y a : ℕ) ^ (j : ℕ) +
        ∑ i : Fin (s - t), ((p i : ℕ) * (v i : ℕ)) ^ (j : ℕ) < N) :
    (∑ ξ : Finset.Icc h k → Fin N,
        FVec k h t s r N P R q ξ *
        starRingEnd ℂ (FVec k h t s r N P R p ξ) *
        (∏ i : Fin (s - t), fSingle k h N P R (q i : ℕ) ξ) *
        (∏ i : Fin (s - t), starRingEnd ℂ (fSingle k h N P R (p i : ℕ) ξ))) =
      (fixedCountT k h t s r P R q p : ℂ) * (N : ℂ) ^ (Finset.Icc h k).card := by
  set Xset : Finset (Fin t → VKSmoothSet P R) :=
    Finset.univ.filter (fun x => ∀ i : Fin (s - t),
      Nat.Coprime (q i : ℕ) (VKJac41 h k t (fun a => (x a : ℕ))).natAbs)
  set Yset : Finset (Fin t → VKSmoothSet P R) :=
    Finset.univ.filter (fun y => ∀ i : Fin (s - t),
      Nat.Coprime (p i : ℕ) (VKJac41 h k t (fun a => (y a : ℕ))).natAbs)
  have hexpand : ∀ ξ : Finset.Icc h k → Fin N,
      FVec k h t s r N P R q ξ *
      starRingEnd ℂ (FVec k h t s r N P R p ξ) *
      (∏ i : Fin (s - t), fSingle k h N P R (q i : ℕ) ξ) *
      (∏ i : Fin (s - t), starRingEnd ℂ (fSingle k h N P R (p i : ℕ) ξ)) =
      ∑ x ∈ Xset, ∑ y ∈ Yset,
        ∑ u : (i : Fin (s - t)) → VKSmoothSet (P / ((q i : ℕ) : ℝ)) R,
          ∑ v : (i : Fin (s - t)) → VKSmoothSet (P / ((p i : ℕ) : ℝ)) R,
            eVec ξ (fun j => ∑ a : Fin t, (x a : ℕ) ^ (j : ℕ) +
              ∑ i : Fin (s - t), ((q i : ℕ) * (u i : ℕ)) ^ (j : ℕ)) *
            starRingEnd ℂ (eVec ξ (fun j => ∑ a : Fin t, (y a : ℕ) ^ (j : ℕ) +
              ∑ i : Fin (s - t), ((p i : ℕ) * (v i : ℕ)) ^ (j : ℕ))) := by
    intro ξ
    have hFq : FVec k h t s r N P R q ξ =
        ∑ x ∈ Xset, eVec ξ (fun j => ∑ a : Fin t, (x a : ℕ) ^ (j : ℕ)) := rfl
    have hFp : starRingEnd ℂ (FVec k h t s r N P R p ξ) =
        ∑ y ∈ Yset, starRingEnd ℂ (eVec ξ (fun j => ∑ a : Fin t, (y a : ℕ) ^ (j : ℕ))) := by
      unfold FVec
      rw [map_sum]
    have hfq : (∏ i : Fin (s - t), fSingle k h N P R (q i : ℕ) ξ) =
        ∑ u : (i : Fin (s - t)) → VKSmoothSet (P / ((q i : ℕ) : ℝ)) R,
          eVec ξ (fun j => ∑ i : Fin (s - t), ((q i : ℕ) * (u i : ℕ)) ^ (j : ℕ)) := by
      unfold fSingle
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      exact prod_eVec ξ (fun i j => ((q i : ℕ) * (u i : ℕ)) ^ (j : ℕ))
    have hfp : (∏ i : Fin (s - t), starRingEnd ℂ (fSingle k h N P R (p i : ℕ) ξ)) =
        ∑ v : (i : Fin (s - t)) → VKSmoothSet (P / ((p i : ℕ) : ℝ)) R,
          starRingEnd ℂ (eVec ξ (fun j => ∑ i : Fin (s - t), ((p i : ℕ) * (v i : ℕ)) ^ (j : ℕ))) := by
      rw [← map_prod]
      unfold fSingle
      rw [Fintype.prod_sum, map_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [prod_eVec ξ (fun i j => ((p i : ℕ) * (v i : ℕ)) ^ (j : ℕ))]
    rw [hFq, hFp, hfq, hfp]
    symm
    calc (∑ x ∈ Xset, ∑ y ∈ Yset,
            ∑ u : (i : Fin (s - t)) → VKSmoothSet (P / ((q i : ℕ) : ℝ)) R,
              ∑ v : (i : Fin (s - t)) → VKSmoothSet (P / ((p i : ℕ) : ℝ)) R,
                eVec ξ (fun j => ∑ a : Fin t, (x a : ℕ) ^ (j : ℕ) +
                  ∑ i : Fin (s - t), ((q i : ℕ) * (u i : ℕ)) ^ (j : ℕ)) *
                starRingEnd ℂ (eVec ξ (fun j => ∑ a : Fin t, (y a : ℕ) ^ (j : ℕ) +
                  ∑ i : Fin (s - t), ((p i : ℕ) * (v i : ℕ)) ^ (j : ℕ))))
        = ∑ x ∈ Xset, ∑ y ∈ Yset,
            ∑ u : (i : Fin (s - t)) → VKSmoothSet (P / ((q i : ℕ) : ℝ)) R,
              ∑ v : (i : Fin (s - t)) → VKSmoothSet (P / ((p i : ℕ) : ℝ)) R,
                (eVec ξ (fun j => ∑ a : Fin t, (x a : ℕ) ^ (j : ℕ)) *
                 starRingEnd ℂ (eVec ξ (fun j => ∑ a : Fin t, (y a : ℕ) ^ (j : ℕ))) *
                 eVec ξ (fun j => ∑ i : Fin (s - t), ((q i : ℕ) * (u i : ℕ)) ^ (j : ℕ))) *
                 starRingEnd ℂ (eVec ξ (fun j => ∑ i : Fin (s - t), ((p i : ℕ) * (v i : ℕ)) ^ (j : ℕ))) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
            Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          rw [eVec_add, eVec_add, map_mul]
          ring
      _ = _ := by
          simp only [← Finset.mul_sum, ← Finset.sum_mul]
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext x
    rw [Finset.sum_comm]
    arg 2; ext y
    rw [Finset.sum_comm]
    arg 2; ext u
    rw [Finset.sum_comm]
  have hinner : ∀ (x y : Fin t → VKSmoothSet P R)
      (u : (i : Fin (s - t)) → VKSmoothSet (P / ((q i : ℕ) : ℝ)) R)
      (v : (i : Fin (s - t)) → VKSmoothSet (P / ((p i : ℕ) : ℝ)) R),
      (∑ ξ : Finset.Icc h k → Fin N,
          eVec ξ (fun j => ∑ a : Fin t, (x a : ℕ) ^ (j : ℕ) +
            ∑ i : Fin (s - t), ((q i : ℕ) * (u i : ℕ)) ^ (j : ℕ)) *
          starRingEnd ℂ (eVec ξ (fun j => ∑ a : Fin t, (y a : ℕ) ^ (j : ℕ) +
            ∑ i : Fin (s - t), ((p i : ℕ) * (v i : ℕ)) ^ (j : ℕ)))) =
        if ∀ j : Finset.Icc h k,
            ∑ a : Fin t, (x a : ℕ) ^ (j : ℕ) +
              ∑ i : Fin (s - t), ((q i : ℕ) * (u i : ℕ)) ^ (j : ℕ) =
            ∑ a : Fin t, (y a : ℕ) ^ (j : ℕ) +
              ∑ i : Fin (s - t), ((p i : ℕ) * (v i : ℕ)) ^ (j : ℕ)
        then (N : ℂ) ^ (Finset.Icc h k).card else 0 := by
    intro x y u v
    simp_rw [star_eVec]
    exact sum_exp_orthog_vec hN (hbound_q x u) (hbound_p y v)
  simp_rw [hinner]
  -- Collapse the nested sum of `if ... then N^M else 0` to `fixedCountT * N^M`.
  have hsum_eq :
      (∑ x ∈ Xset, ∑ y ∈ Yset,
        ∑ u : (i : Fin (s - t)) → VKSmoothSet (P / ((q i : ℕ) : ℝ)) R,
          ∑ v : (i : Fin (s - t)) → VKSmoothSet (P / ((p i : ℕ) : ℝ)) R,
            if ∀ j : Finset.Icc h k,
                ∑ a : Fin t, (x a : ℕ) ^ (j : ℕ) +
                  ∑ i : Fin (s - t), ((q i : ℕ) * (u i : ℕ)) ^ (j : ℕ) =
                ∑ a : Fin t, (y a : ℕ) ^ (j : ℕ) +
                  ∑ i : Fin (s - t), ((p i : ℕ) * (v i : ℕ)) ^ (j : ℕ)
            then (N : ℂ) ^ (Finset.Icc h k).card else 0) =
      (∑ τ : (Fin t → VKSmoothSet P R) × (Fin t → VKSmoothSet P R) ×
            ((i : Fin (s - t)) → VKSmoothSet (P / ((q i : ℕ) : ℝ)) R) ×
            ((i : Fin (s - t)) → VKSmoothSet (P / ((p i : ℕ) : ℝ)) R),
        if (∀ i : Fin (s - t), Nat.Coprime (q i : ℕ) (VKJac41 h k t (fun a => (τ.1 a : ℕ))).natAbs) ∧
           (∀ i : Fin (s - t), Nat.Coprime (p i : ℕ) (VKJac41 h k t (fun a => (τ.2.1 a : ℕ))).natAbs) ∧
           (∀ j : Finset.Icc h k,
             ∑ a : Fin t, (τ.1 a : ℕ) ^ (j : ℕ) +
               ∑ i : Fin (s - t), ((q i : ℕ) * (τ.2.2.1 i : ℕ)) ^ (j : ℕ) =
             ∑ a : Fin t, (τ.2.1 a : ℕ) ^ (j : ℕ) +
               ∑ i : Fin (s - t), ((p i : ℕ) * (τ.2.2.2 i : ℕ)) ^ (j : ℕ))
        then (N : ℂ) ^ (Finset.Icc h k).card else 0) := by
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : ∀ i : Fin (s - t),
        Nat.Coprime (q i : ℕ) (VKJac41 h k t (fun a => (x a : ℕ))).natAbs
    · rw [if_pos hx, Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : ∀ i : Fin (s - t),
          Nat.Coprime (p i : ℕ) (VKJac41 h k t (fun a => (y a : ℕ))).natAbs
      · rw [if_pos hy]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        exact if_congr ⟨fun h => ⟨hx, hy, h⟩, fun h => h.2.2⟩ rfl rfl
      · rw [if_neg hy]
        symm
        refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
        rw [if_neg (fun h => hy h.2.1)]
    · rw [if_neg hx]
      symm
      refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun u _ =>
        Finset.sum_eq_zero fun v _ => ?_
      rw [if_neg (fun h => hx h.1)]
  rw [hsum_eq, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  congr 1
  unfold fixedCountT
  rw [Fintype.card_subtype]

/-- Parseval upper bound: `∑ ξ, ‖FVec q ξ‖^2 * ‖fSingle (q i₀) ξ‖^(2*(s-t)) ≤ W(q i₀) * N^M`. -/
private lemma parseval_le_W {k h t s r N : ℕ} (hN : 0 < N) {P R : ℝ}
    (q : Fin (s - t) → VKS4WSupport r P R) (i₀ : Fin (s - t))
    (hbound : ∀ (x : Fin t → VKSmoothSet P R)
      (u : Fin (s - t) → VKSmoothSet (P / ((q i₀ : ℕ) : ℝ)) R)
      (j : Finset.Icc h k),
      ∑ a : Fin t, (x a : ℕ) ^ (j : ℕ) +
        ∑ i : Fin (s - t), ((q i₀ : ℕ) * (u i : ℕ)) ^ (j : ℕ) < N) :
    (∑ ξ : Finset.Icc h k → Fin N,
        ‖FVec k h t s r N P R q ξ‖ ^ 2 *
          ‖fSingle k h N P R (q i₀ : ℕ) ξ‖ ^ (2 * (s - t))) ≤
      (VKLemma41W k h t s P R (q i₀ : ℕ) : ℝ) * (N : ℝ) ^ (Finset.Icc h k).card := by
  set q₀ : ℕ := (q i₀ : ℕ)
  set Xset : Finset (Fin t → VKSmoothSet P R) :=
    Finset.univ.filter (fun x => ∀ i : Fin (s - t),
      Nat.Coprime (q i : ℕ) (VKJac41 h k t (fun a => (x a : ℕ))).natAbs)
  -- Express the LHS as the real part of a complex Fourier sum counting restricted `VKWTuple`s.
  let ccount : ℕ :=
    Fintype.card
      { τ : VKWTuple t s P R q₀ //
        (∀ i : Fin (s - t), Nat.Coprime (q i : ℕ) (VKJac41 h k t (fun a => (τ.x a : ℕ))).natAbs) ∧
        (∀ i : Fin (s - t), Nat.Coprime (q i : ℕ) (VKJac41 h k t (fun a => (τ.y a : ℕ))).natAbs) ∧
        (∀ j : Finset.Icc h k,
          ∑ a : Fin t, (τ.x a : ℕ) ^ (j : ℕ) +
            ∑ i : Fin (s - t), (q₀ * (τ.u i : ℕ)) ^ (j : ℕ) =
          ∑ a : Fin t, (τ.y a : ℕ) ^ (j : ℕ) +
            ∑ i : Fin (s - t), (q₀ * (τ.v i : ℕ)) ^ (j : ℕ)) }
  have hC :
      (∑ ξ : Finset.Icc h k → Fin N,
          (((‖FVec k h t s r N P R q ξ‖ ^ 2 *
            ‖fSingle k h N P R q₀ ξ‖ ^ (2 * (s - t)) : ℝ) : ℂ))) =
        (((ccount : ℝ) * (N : ℝ) ^ (Finset.Icc h k).card : ℝ) : ℂ) := by
    push_cast
    have hnorm : ∀ ξ : Finset.Icc h k → Fin N,
        ((‖FVec k h t s r N P R q ξ‖ : ℂ) ^ 2 *
          (‖fSingle k h N P R q₀ ξ‖ : ℂ) ^ (2 * (s - t))) =
        FVec k h t s r N P R q ξ * starRingEnd ℂ (FVec k h t s r N P R q ξ) *
          (fSingle k h N P R q₀ ξ) ^ (s - t) *
          (starRingEnd ℂ (fSingle k h N P R q₀ ξ)) ^ (s - t) := by
      intro ξ
      rw [← Complex.mul_conj', pow_mul, ← Complex.mul_conj', mul_pow]
      ring
    simp_rw [hnorm]
    have hexpand : ∀ ξ : Finset.Icc h k → Fin N,
        FVec k h t s r N P R q ξ * starRingEnd ℂ (FVec k h t s r N P R q ξ) *
          (fSingle k h N P R q₀ ξ) ^ (s - t) *
          (starRingEnd ℂ (fSingle k h N P R q₀ ξ)) ^ (s - t) =
        ∑ x ∈ Xset, ∑ y ∈ Xset,
          ∑ u : Fin (s - t) → VKSmoothSet (P / (q₀ : ℝ)) R,
            ∑ v : Fin (s - t) → VKSmoothSet (P / (q₀ : ℝ)) R,
              eVec ξ (fun j => ∑ a : Fin t, (x a : ℕ) ^ (j : ℕ) +
                ∑ i : Fin (s - t), (q₀ * (u i : ℕ)) ^ (j : ℕ)) *
              starRingEnd ℂ (eVec ξ (fun j => ∑ a : Fin t, (y a : ℕ) ^ (j : ℕ) +
                ∑ i : Fin (s - t), (q₀ * (v i : ℕ)) ^ (j : ℕ))) := by
      intro ξ
      have hFq : FVec k h t s r N P R q ξ =
          ∑ x ∈ Xset, eVec ξ (fun j => ∑ a : Fin t, (x a : ℕ) ^ (j : ℕ)) := rfl
      have hFq_star : starRingEnd ℂ (FVec k h t s r N P R q ξ) =
          ∑ y ∈ Xset, starRingEnd ℂ (eVec ξ (fun j => ∑ a : Fin t, (y a : ℕ) ^ (j : ℕ))) := by
        unfold FVec; rw [map_sum]
      have hf_pow : (fSingle k h N P R q₀ ξ) ^ (s - t) =
          ∑ u : Fin (s - t) → VKSmoothSet (P / (q₀ : ℝ)) R,
            eVec ξ (fun j => ∑ i : Fin (s - t), (q₀ * (u i : ℕ)) ^ (j : ℕ)) := by
        unfold fSingle
        rw [Fintype.sum_pow]
        refine Finset.sum_congr rfl fun u _ => ?_
        exact prod_eVec ξ (fun i j => (q₀ * (u i : ℕ)) ^ (j : ℕ))
      have hf_star_pow : (starRingEnd ℂ (fSingle k h N P R q₀ ξ)) ^ (s - t) =
          ∑ v : Fin (s - t) → VKSmoothSet (P / (q₀ : ℝ)) R,
            starRingEnd ℂ (eVec ξ (fun j => ∑ i : Fin (s - t), (q₀ * (v i : ℕ)) ^ (j : ℕ))) := by
        rw [← map_pow, hf_pow, map_sum]
      rw [hFq_star, hFq, hf_star_pow, hf_pow]
      symm
      calc (∑ x ∈ Xset, ∑ y ∈ Xset,
              ∑ u : Fin (s - t) → VKSmoothSet (P / (q₀ : ℝ)) R,
                ∑ v : Fin (s - t) → VKSmoothSet (P / (q₀ : ℝ)) R,
                  eVec ξ (fun j => ∑ a : Fin t, (x a : ℕ) ^ (j : ℕ) +
                    ∑ i : Fin (s - t), (q₀ * (u i : ℕ)) ^ (j : ℕ)) *
                  starRingEnd ℂ (eVec ξ (fun j => ∑ a : Fin t, (y a : ℕ) ^ (j : ℕ) +
                    ∑ i : Fin (s - t), (q₀ * (v i : ℕ)) ^ (j : ℕ))))
          = ∑ x ∈ Xset, ∑ y ∈ Xset,
              ∑ u : Fin (s - t) → VKSmoothSet (P / (q₀ : ℝ)) R,
                ∑ v : Fin (s - t) → VKSmoothSet (P / (q₀ : ℝ)) R,
                  (eVec ξ (fun j => ∑ a : Fin t, (x a : ℕ) ^ (j : ℕ)) *
                   starRingEnd ℂ (eVec ξ (fun j => ∑ a : Fin t, (y a : ℕ) ^ (j : ℕ))) *
                   eVec ξ (fun j => ∑ i : Fin (s - t), (q₀ * (u i : ℕ)) ^ (j : ℕ))) *
                   starRingEnd ℂ (eVec ξ (fun j => ∑ i : Fin (s - t), (q₀ * (v i : ℕ)) ^ (j : ℕ))) := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
              Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
            rw [eVec_add, eVec_add, map_mul]
            ring
        _ = _ := by
            simp only [← Finset.mul_sum, ← Finset.sum_mul]
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext x
      rw [Finset.sum_comm]
      arg 2; ext y
      rw [Finset.sum_comm]
      arg 2; ext u
      rw [Finset.sum_comm]
    have hinner : ∀ (x y : Fin t → VKSmoothSet P R)
        (u v : Fin (s - t) → VKSmoothSet (P / (q₀ : ℝ)) R),
        (∑ ξ : Finset.Icc h k → Fin N,
            eVec ξ (fun j => ∑ a : Fin t, (x a : ℕ) ^ (j : ℕ) +
              ∑ i : Fin (s - t), (q₀ * (u i : ℕ)) ^ (j : ℕ)) *
            starRingEnd ℂ (eVec ξ (fun j => ∑ a : Fin t, (y a : ℕ) ^ (j : ℕ) +
              ∑ i : Fin (s - t), (q₀ * (v i : ℕ)) ^ (j : ℕ)))) =
          if ∀ j : Finset.Icc h k,
              ∑ a : Fin t, (x a : ℕ) ^ (j : ℕ) +
                ∑ i : Fin (s - t), (q₀ * (u i : ℕ)) ^ (j : ℕ) =
              ∑ a : Fin t, (y a : ℕ) ^ (j : ℕ) +
                ∑ i : Fin (s - t), (q₀ * (v i : ℕ)) ^ (j : ℕ)
          then (N : ℂ) ^ (Finset.Icc h k).card else 0 := by
      intro x y u v
      simp_rw [star_eVec]
      exact sum_exp_orthog_vec hN (hbound x u) (hbound y v)
    simp_rw [hinner]
    have hsum_eq :
        (∑ x ∈ Xset, ∑ y ∈ Xset,
          ∑ u : Fin (s - t) → VKSmoothSet (P / (q₀ : ℝ)) R,
            ∑ v : Fin (s - t) → VKSmoothSet (P / (q₀ : ℝ)) R,
              if ∀ j : Finset.Icc h k,
                  ∑ a : Fin t, (x a : ℕ) ^ (j : ℕ) +
                    ∑ i : Fin (s - t), (q₀ * (u i : ℕ)) ^ (j : ℕ) =
                  ∑ a : Fin t, (y a : ℕ) ^ (j : ℕ) +
                    ∑ i : Fin (s - t), (q₀ * (v i : ℕ)) ^ (j : ℕ)
              then (N : ℂ) ^ (Finset.Icc h k).card else 0) =
        (∑ τ : VKWTuple t s P R q₀,
          if (∀ i : Fin (s - t), Nat.Coprime (q i : ℕ) (VKJac41 h k t (fun a => (τ.x a : ℕ))).natAbs) ∧
             (∀ i : Fin (s - t), Nat.Coprime (q i : ℕ) (VKJac41 h k t (fun a => (τ.y a : ℕ))).natAbs) ∧
             (∀ j : Finset.Icc h k,
               ∑ a : Fin t, (τ.x a : ℕ) ^ (j : ℕ) +
                 ∑ i : Fin (s - t), (q₀ * (τ.u i : ℕ)) ^ (j : ℕ) =
               ∑ a : Fin t, (τ.y a : ℕ) ^ (j : ℕ) +
                 ∑ i : Fin (s - t), (q₀ * (τ.v i : ℕ)) ^ (j : ℕ))
          then (N : ℂ) ^ (Finset.Icc h k).card else 0) := by
      have heq_type :
          (∑ τ : VKWTuple t s P R q₀,
            if (∀ i : Fin (s - t), Nat.Coprime (q i : ℕ) (VKJac41 h k t (fun a => (τ.x a : ℕ))).natAbs) ∧
               (∀ i : Fin (s - t), Nat.Coprime (q i : ℕ) (VKJac41 h k t (fun a => (τ.y a : ℕ))).natAbs) ∧
               (∀ j : Finset.Icc h k,
                 ∑ a : Fin t, (τ.x a : ℕ) ^ (j : ℕ) +
                   ∑ i : Fin (s - t), (q₀ * (τ.u i : ℕ)) ^ (j : ℕ) =
                 ∑ a : Fin t, (τ.y a : ℕ) ^ (j : ℕ) +
                   ∑ i : Fin (s - t), (q₀ * (τ.v i : ℕ)) ^ (j : ℕ))
            then (N : ℂ) ^ (Finset.Icc h k).card else 0) =
          ∑ x : Fin t → VKSmoothSet P R, ∑ y : Fin t → VKSmoothSet P R,
            ∑ u : Fin (s - t) → VKSmoothSet (P / (q₀ : ℝ)) R,
              ∑ v : Fin (s - t) → VKSmoothSet (P / (q₀ : ℝ)) R,
                if (∀ i : Fin (s - t), Nat.Coprime (q i : ℕ) (VKJac41 h k t (fun a => (x a : ℕ))).natAbs) ∧
                   (∀ i : Fin (s - t), Nat.Coprime (q i : ℕ) (VKJac41 h k t (fun a => (y a : ℕ))).natAbs) ∧
                   (∀ j : Finset.Icc h k,
                     ∑ a : Fin t, (x a : ℕ) ^ (j : ℕ) +
                       ∑ i : Fin (s - t), (q₀ * (u i : ℕ)) ^ (j : ℕ) =
                     ∑ a : Fin t, (y a : ℕ) ^ (j : ℕ) +
                       ∑ i : Fin (s - t), (q₀ * (v i : ℕ)) ^ (j : ℕ))
                then (N : ℂ) ^ (Finset.Icc h k).card else 0 := by
        let eW : ((Fin t → VKSmoothSet P R) × (Fin t → VKSmoothSet P R) ×
            (Fin (s - t) → VKSmoothSet (P / (q₀ : ℝ)) R) ×
            (Fin (s - t) → VKSmoothSet (P / (q₀ : ℝ)) R)) ≃ VKWTuple t s P R q₀ :=
          { toFun := fun ⟨x, y, u, v⟩ => ⟨x, y, u, v⟩
            invFun := fun τ => (τ.x, τ.y, τ.u, τ.v)
            left_inv := fun ⟨_, _, _, _⟩ => rfl
            right_inv := fun ⟨_, _, _, _⟩ => rfl }
        rw [← Equiv.sum_comp eW]
        simp_rw [Fintype.sum_prod_type]
        rfl
      rw [heq_type, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : ∀ i : Fin (s - t),
          Nat.Coprime (q i : ℕ) (VKJac41 h k t (fun a => (x a : ℕ))).natAbs
      · rw [if_pos hx, Finset.sum_filter]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hy : ∀ i : Fin (s - t),
            Nat.Coprime (q i : ℕ) (VKJac41 h k t (fun a => (y a : ℕ))).natAbs
        · rw [if_pos hy]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          exact if_congr ⟨fun h => ⟨hx, hy, h⟩, fun h => h.2.2⟩ rfl rfl
        · rw [if_neg hy]
          symm
          refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
          rw [if_neg (fun h => hy h.2.1)]
      · rw [if_neg hx]
        symm
        refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun u _ =>
          Finset.sum_eq_zero fun v _ => ?_
        rw [if_neg (fun h => hx h.1)]
    rw [hsum_eq, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    congr 1
    dsimp only [ccount]
    rw [Fintype.card_subtype]
  have hre := congrArg Complex.re hC
  rw [Complex.re_sum] at hre
  simp only [Complex.ofReal_re] at hre
  rw [hre]
  -- Compare `ccount ≤ VKLemma41W k h t s P R q₀`.
  have hcard_le : ccount ≤ VKLemma41W k h t s P R q₀ := by
    unfold VKLemma41W
    refine Fintype.card_le_of_injective
      (fun τ => ⟨τ.1, ⟨τ.2.1 i₀, τ.2.2.1 i₀, fun j hj => ?_⟩⟩)
      (fun a b hab => Subtype.ext (by simpa using congrArg Subtype.val hab))
    have hpow := τ.2.2.2 ⟨j, hj⟩
    simp_rw [mul_pow, ← Finset.mul_sum] at hpow
    exact hpow
  have hcard_le_R : (ccount : ℝ) ≤ (VKLemma41W k h t s P R q₀ : ℝ) := by
    exact_mod_cast hcard_le
  exact mul_le_mul_of_nonneg_right hcard_le_R (by positivity)

/-! ## Step 4: Fixed-`(q, p)` Hölder bound -/

set_option maxHeartbeats 400000 in
private lemma fixedCountT_le_prod_W {k h t s r N : ℕ} (hN : 0 < N) (hm : 0 < s - t) {P R : ℝ}
    (q p : Fin (s - t) → VKS4WSupport r P R)
    (hbound_q : ∀ (x : Fin t → VKSmoothSet P R)
      (u : (i : Fin (s - t)) → VKSmoothSet (P / ((q i : ℕ) : ℝ)) R)
      (j : Finset.Icc h k),
      ∑ a : Fin t, (x a : ℕ) ^ (j : ℕ) +
        ∑ i : Fin (s - t), ((q i : ℕ) * (u i : ℕ)) ^ (j : ℕ) < N)
    (hbound_p : ∀ (y : Fin t → VKSmoothSet P R)
      (v : (i : Fin (s - t)) → VKSmoothSet (P / ((p i : ℕ) : ℝ)) R)
      (j : Finset.Icc h k),
      ∑ a : Fin t, (y a : ℕ) ^ (j : ℕ) +
        ∑ i : Fin (s - t), ((p i : ℕ) * (v i : ℕ)) ^ (j : ℕ) < N)
    (hbound_q_single : ∀ (i₀ : Fin (s - t)) (x : Fin t → VKSmoothSet P R)
      (u : Fin (s - t) → VKSmoothSet (P / ((q i₀ : ℕ) : ℝ)) R)
      (j : Finset.Icc h k),
      ∑ a : Fin t, (x a : ℕ) ^ (j : ℕ) +
        ∑ i : Fin (s - t), ((q i₀ : ℕ) * (u i : ℕ)) ^ (j : ℕ) < N)
    (hbound_p_single : ∀ (i₀ : Fin (s - t)) (y : Fin t → VKSmoothSet P R)
      (v : Fin (s - t) → VKSmoothSet (P / ((p i₀ : ℕ) : ℝ)) R)
      (j : Finset.Icc h k),
      ∑ a : Fin t, (y a : ℕ) ^ (j : ℕ) +
        ∑ i : Fin (s - t), ((p i₀ : ℕ) * (v i : ℕ)) ^ (j : ℕ) < N) :
    (fixedCountT k h t s r P R q p : ℝ) ≤
      (∏ i : Fin (s - t), (VKLemma41W k h t s P R (q i : ℕ) : ℝ) ^ (1 / (2 * ((s - t : ℕ) : ℝ)))) *
      (∏ i : Fin (s - t), (VKLemma41W k h t s P R (p i : ℕ) : ℝ) ^ (1 / (2 * ((s - t : ℕ) : ℝ)))) := by
  let K : ℕ := 2 * (s - t)
  have hK_pos : 0 < K := by omega
  have hK_real : (K : ℝ) = 2 * ((s - t : ℕ) : ℝ) := by push_cast [K]; ring
  have hK_ne : (K : ℝ) ≠ 0 := by exact_mod_cast hK_pos.ne'
  let NM : ℝ := (N : ℝ) ^ (Finset.Icc h k).card
  have hNM_pos : 0 < NM := pow_pos (by exact_mod_cast hN) _
  -- Step 4a: Triangle inequality on `fourier_fixedCountT`.
  have htri :
      (fixedCountT k h t s r P R q p : ℝ) * NM ≤
        ∑ ξ : Finset.Icc h k → Fin N,
          ‖FVec k h t s r N P R q ξ‖ *
          ‖FVec k h t s r N P R p ξ‖ *
          (∏ i : Fin (s - t), ‖fSingle k h N P R (q i : ℕ) ξ‖) *
          (∏ i : Fin (s - t), ‖fSingle k h N P R (p i : ℕ) ξ‖) := by
    have hfour := fourier_fixedCountT (k := k) (h := h) hN q p hbound_q hbound_p
    have hnorm_rhs :
        ‖(fixedCountT k h t s r P R q p : ℂ) * (N : ℂ) ^ (Finset.Icc h k).card‖ =
          (fixedCountT k h t s r P R q p : ℝ) * NM := by
      rw [norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
    rw [← hnorm_rhs, ← hfour]
    calc ‖∑ ξ : Finset.Icc h k → Fin N,
            FVec k h t s r N P R q ξ *
            starRingEnd ℂ (FVec k h t s r N P R p ξ) *
            (∏ i : Fin (s - t), fSingle k h N P R (q i : ℕ) ξ) *
            (∏ i : Fin (s - t), starRingEnd ℂ (fSingle k h N P R (p i : ℕ) ξ))‖
        ≤ ∑ ξ : Finset.Icc h k → Fin N,
            ‖FVec k h t s r N P R q ξ *
            starRingEnd ℂ (FVec k h t s r N P R p ξ) *
            (∏ i : Fin (s - t), fSingle k h N P R (q i : ℕ) ξ) *
            (∏ i : Fin (s - t), starRingEnd ℂ (fSingle k h N P R (p i : ℕ) ξ))‖ :=
          norm_sum_le _ _
      _ = ∑ ξ : Finset.Icc h k → Fin N,
            ‖FVec k h t s r N P R q ξ‖ *
            ‖FVec k h t s r N P R p ξ‖ *
            (∏ i : Fin (s - t), ‖fSingle k h N P R (q i : ℕ) ξ‖) *
            (∏ i : Fin (s - t), ‖fSingle k h N P R (p i : ℕ) ξ‖) := by
          refine Finset.sum_congr rfl fun ξ _ => ?_
          simp only [norm_mul, norm_prod, starRingEnd_apply, norm_star]
  -- Step 4b: Rewrite the integrand as `∏ l : Fin (s - t) ⊕ Fin (s - t), g l ξ`.
  let g : Fin (s - t) ⊕ Fin (s - t) → (Finset.Icc h k → Fin N) → ℝ := fun l ξ =>
    match l with
    | Sum.inl i =>
        (‖FVec k h t s r N P R q ξ‖ ^ 2 * ‖fSingle k h N P R (q i : ℕ) ξ‖ ^ K) ^ (1 / (K : ℝ))
    | Sum.inr i =>
        (‖FVec k h t s r N P R p ξ‖ ^ 2 * ‖fSingle k h N P R (p i : ℕ) ξ‖ ^ K) ^ (1 / (K : ℝ))
  have hg_nonneg : ∀ l ξ, 0 ≤ g l ξ := by
    intro l ξ
    cases l with
    | inl i => exact Real.rpow_nonneg (by positivity) _
    | inr i => exact Real.rpow_nonneg (by positivity) _
  have hprod_eq : ∀ ξ : Finset.Icc h k → Fin N,
      (∏ l : Fin (s - t) ⊕ Fin (s - t), g l ξ) =
        ‖FVec k h t s r N P R q ξ‖ *
        ‖FVec k h t s r N P R p ξ‖ *
        (∏ i : Fin (s - t), ‖fSingle k h N P R (q i : ℕ) ξ‖) *
        (∏ i : Fin (s - t), ‖fSingle k h N P R (p i : ℕ) ξ‖) := by
    intro ξ
    rw [Fintype.prod_sum_type]
    have hhalf : ∀ (a : ℝ) (f : Fin (s - t) → ℝ), 0 ≤ a → (∀ i, 0 ≤ f i) →
        (∏ i : Fin (s - t), (a ^ 2 * (f i) ^ K) ^ (1 / (K : ℝ))) = a * ∏ i : Fin (s - t), f i := by
      intro a f ha hf
      have hfactor : ∀ i : Fin (s - t),
          (a ^ 2 * (f i) ^ K) ^ (1 / (K : ℝ)) = a ^ (2 / (K : ℝ)) * f i := by
        intro i
        rw [Real.mul_rpow (sq_nonneg a) (pow_nonneg (hf i) K)]
        congr 1
        · rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; congr 1; push_cast; ring
        · rw [← Real.rpow_natCast, ← Real.rpow_mul (hf i), mul_one_div_cancel hK_ne, Real.rpow_one]
      simp_rw [hfactor, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha]
      have hexp : (2 / (K : ℝ)) * ((s - t : ℕ) : ℝ) = 1 := by
        rw [hK_real]
        have hm_ne : ((s - t : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
        field_simp [hm_ne]
      rw [hexp, Real.rpow_one]
    rw [hhalf _ _ (norm_nonneg _) (fun i => norm_nonneg _),
        hhalf _ _ (norm_nonneg _) (fun i => norm_nonneg _)]
    ring
  -- Step 4c: Apply generalized finite Hölder (`sum_prod_le_prod_lp`).
  have hcard_sum : Fintype.card (Fin (s - t) ⊕ Fin (s - t)) = K := by
    simp [K, two_mul]
  have hholder := sum_prod_le_prod_lp (ι := Fin (s - t) ⊕ Fin (s - t))
    (by rw [hcard_sum]; exact hK_pos) g hg_nonneg
  rw [hcard_sum] at hholder
  simp_rw [hprod_eq] at hholder
  have hcomb : (fixedCountT k h t s r P R q p : ℝ) * NM ≤
      ∏ l : Fin (s - t) ⊕ Fin (s - t), (∑ ξ : Finset.Icc h k → Fin N, (g l ξ) ^ K) ^ (1 / (K : ℝ)) :=
    le_trans htri hholder
  -- Step 4d: Bound each factor using `parseval_le_W`.
  rw [Fintype.prod_sum_type] at hcomb
  have hgK_inl : ∀ i : Fin (s - t),
      (∑ ξ : Finset.Icc h k → Fin N, (g (Sum.inl i) ξ) ^ K) ^ (1 / (K : ℝ)) ≤
        (VKLemma41W k h t s P R (q i : ℕ) : ℝ) ^ (1 / (K : ℝ)) * NM ^ (1 / (K : ℝ)) := by
    intro i
    have hpow_eq : ∀ ξ : Finset.Icc h k → Fin N,
        (g (Sum.inl i) ξ) ^ K =
          ‖FVec k h t s r N P R q ξ‖ ^ 2 * ‖fSingle k h N P R (q i : ℕ) ξ‖ ^ K := by
      intro ξ
      dsimp only [g]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div_mul_cancel hK_ne,
        Real.rpow_one]
    simp_rw [hpow_eq]
    have hle := parseval_le_W (k := k) (h := h) hN q i (hbound_q_single i)
    calc (∑ ξ : Finset.Icc h k → Fin N,
            ‖FVec k h t s r N P R q ξ‖ ^ 2 * ‖fSingle k h N P R (q i : ℕ) ξ‖ ^ K) ^ (1 / (K : ℝ))
        ≤ ((VKLemma41W k h t s P R (q i : ℕ) : ℝ) * NM) ^ (1 / (K : ℝ)) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity) hle (by positivity)
      _ = (VKLemma41W k h t s P R (q i : ℕ) : ℝ) ^ (1 / (K : ℝ)) * NM ^ (1 / (K : ℝ)) :=
          Real.mul_rpow (Nat.cast_nonneg _) hNM_pos.le
  have hgK_inr : ∀ i : Fin (s - t),
      (∑ ξ : Finset.Icc h k → Fin N, (g (Sum.inr i) ξ) ^ K) ^ (1 / (K : ℝ)) ≤
        (VKLemma41W k h t s P R (p i : ℕ) : ℝ) ^ (1 / (K : ℝ)) * NM ^ (1 / (K : ℝ)) := by
    intro i
    have hpow_eq : ∀ ξ : Finset.Icc h k → Fin N,
        (g (Sum.inr i) ξ) ^ K =
          ‖FVec k h t s r N P R p ξ‖ ^ 2 * ‖fSingle k h N P R (p i : ℕ) ξ‖ ^ K := by
      intro ξ
      dsimp only [g]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div_mul_cancel hK_ne,
        Real.rpow_one]
    simp_rw [hpow_eq]
    have hle := parseval_le_W (k := k) (h := h) hN p i (hbound_p_single i)
    calc (∑ ξ : Finset.Icc h k → Fin N,
            ‖FVec k h t s r N P R p ξ‖ ^ 2 * ‖fSingle k h N P R (p i : ℕ) ξ‖ ^ K) ^ (1 / (K : ℝ))
        ≤ ((VKLemma41W k h t s P R (p i : ℕ) : ℝ) * NM) ^ (1 / (K : ℝ)) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity) hle (by positivity)
      _ = (VKLemma41W k h t s P R (p i : ℕ) : ℝ) ^ (1 / (K : ℝ)) * NM ^ (1 / (K : ℝ)) :=
          Real.mul_rpow (Nat.cast_nonneg _) hNM_pos.le
  have hprod_le_q :
      (∏ i : Fin (s - t), (∑ ξ : Finset.Icc h k → Fin N, (g (Sum.inl i) ξ) ^ K) ^ (1 / (K : ℝ))) ≤
        (∏ i : Fin (s - t), (VKLemma41W k h t s P R (q i : ℕ) : ℝ) ^ (1 / (K : ℝ))) *
          (NM ^ (1 / (K : ℝ))) ^ (s - t) := by
    calc (∏ i : Fin (s - t), (∑ ξ : Finset.Icc h k → Fin N, (g (Sum.inl i) ξ) ^ K) ^ (1 / (K : ℝ)))
        ≤ ∏ i : Fin (s - t), ((VKLemma41W k h t s P R (q i : ℕ) : ℝ) ^ (1 / (K : ℝ)) *
            NM ^ (1 / (K : ℝ))) :=
          Finset.prod_le_prod (fun i _ => Real.rpow_nonneg
            (Finset.sum_nonneg fun ξ _ => pow_nonneg (hg_nonneg (Sum.inl i) ξ) K) _)
            (fun i _ => hgK_inl i)
      _ = (∏ i : Fin (s - t), (VKLemma41W k h t s P R (q i : ℕ) : ℝ) ^ (1 / (K : ℝ))) *
            (NM ^ (1 / (K : ℝ))) ^ (s - t) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hprod_le_p :
      (∏ i : Fin (s - t), (∑ ξ : Finset.Icc h k → Fin N, (g (Sum.inr i) ξ) ^ K) ^ (1 / (K : ℝ))) ≤
        (∏ i : Fin (s - t), (VKLemma41W k h t s P R (p i : ℕ) : ℝ) ^ (1 / (K : ℝ))) *
          (NM ^ (1 / (K : ℝ))) ^ (s - t) := by
    calc (∏ i : Fin (s - t), (∑ ξ : Finset.Icc h k → Fin N, (g (Sum.inr i) ξ) ^ K) ^ (1 / (K : ℝ)))
        ≤ ∏ i : Fin (s - t), ((VKLemma41W k h t s P R (p i : ℕ) : ℝ) ^ (1 / (K : ℝ)) *
            NM ^ (1 / (K : ℝ))) :=
          Finset.prod_le_prod (fun i _ => Real.rpow_nonneg
            (Finset.sum_nonneg fun ξ _ => pow_nonneg (hg_nonneg (Sum.inr i) ξ) K) _)
            (fun i _ => hgK_inr i)
      _ = (∏ i : Fin (s - t), (VKLemma41W k h t s P R (p i : ℕ) : ℝ) ^ (1 / (K : ℝ))) *
            (NM ^ (1 / (K : ℝ))) ^ (s - t) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hNM_pow : (NM ^ (1 / (K : ℝ))) ^ (s - t) * (NM ^ (1 / (K : ℝ))) ^ (s - t) = NM := by
    rw [← pow_add, ← two_mul, ← Real.rpow_natCast, ← Real.rpow_mul hNM_pos.le]
    have : (1 / (K : ℝ)) * ((2 * (s - t) : ℕ) : ℝ) = 1 := by
      change (1 / (K : ℝ)) * (K : ℝ) = 1
      exact one_div_mul_cancel hK_ne
    rw [this, Real.rpow_one]
  have hfinal :
      (fixedCountT k h t s r P R q p : ℝ) * NM ≤
        ((∏ i : Fin (s - t), (VKLemma41W k h t s P R (q i : ℕ) : ℝ) ^ (1 / (K : ℝ))) *
         (∏ i : Fin (s - t), (VKLemma41W k h t s P R (p i : ℕ) : ℝ) ^ (1 / (K : ℝ)))) * NM := by
    calc (fixedCountT k h t s r P R q p : ℝ) * NM
        ≤ (∏ i : Fin (s - t), (∑ ξ : Finset.Icc h k → Fin N, (g (Sum.inl i) ξ) ^ K) ^ (1 / (K : ℝ))) *
          (∏ i : Fin (s - t), (∑ ξ : Finset.Icc h k → Fin N, (g (Sum.inr i) ξ) ^ K) ^ (1 / (K : ℝ))) :=
            hcomb
      _ ≤ ((∏ i : Fin (s - t), (VKLemma41W k h t s P R (q i : ℕ) : ℝ) ^ (1 / (K : ℝ))) *
            (NM ^ (1 / (K : ℝ))) ^ (s - t)) *
          ((∏ i : Fin (s - t), (VKLemma41W k h t s P R (p i : ℕ) : ℝ) ^ (1 / (K : ℝ))) *
            (NM ^ (1 / (K : ℝ))) ^ (s - t)) :=
            mul_le_mul hprod_le_q hprod_le_p
              (Finset.prod_nonneg fun i _ => Real.rpow_nonneg
                (Finset.sum_nonneg fun ξ _ => pow_nonneg (hg_nonneg (Sum.inr i) ξ) K) _)
              (by positivity)
      _ = ((∏ i : Fin (s - t), (VKLemma41W k h t s P R (q i : ℕ) : ℝ) ^ (1 / (K : ℝ))) *
           (∏ i : Fin (s - t), (VKLemma41W k h t s P R (p i : ℕ) : ℝ) ^ (1 / (K : ℝ)))) *
          ((NM ^ (1 / (K : ℝ))) ^ (s - t) * (NM ^ (1 / (K : ℝ))) ^ (s - t)) := by ring
      _ = ((∏ i : Fin (s - t), (VKLemma41W k h t s P R (q i : ℕ) : ℝ) ^ (1 / (K : ℝ))) *
           (∏ i : Fin (s - t), (VKLemma41W k h t s P R (p i : ℕ) : ℝ) ^ (1 / (K : ℝ)))) * NM := by
          rw [hNM_pow]
  have hcancel := le_of_mul_le_mul_right hfinal hNM_pos
  simpa only [hK_real] using hcancel

/-! ## Step 5: Moment sum bound for the chosen modulus `N` -/

private lemma moment_sum_lt_N {k h t s r : ℕ} {P R : ℝ} (hP : 0 ≤ P) (hQ : 1 < VKS4Q r P)
    (hts : t ≤ s) (q : Fin (s - t) → VKS4WSupport r P R)
    (x : Fin t → VKSmoothSet P R)
    (u : (i : Fin (s - t)) → VKSmoothSet (P / ((q i : ℕ) : ℝ)) R)
    (j : Finset.Icc h k) :
    ∑ a : Fin t, (x a : ℕ) ^ (j : ℕ) +
      ∑ i : Fin (s - t), ((q i : ℕ) * (u i : ℕ)) ^ (j : ℕ) <
      s * (⌊P⌋₊ + 1) ^ k + 1 := by
  have hjle : (j : ℕ) ≤ k := (Finset.mem_Icc.mp j.2).2
  have hbase : 1 ≤ ⌊P⌋₊ + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have hx_le : ∀ a : Fin t, (x a : ℕ) ^ (j : ℕ) ≤ (⌊P⌋₊ + 1) ^ k := by
    intro a
    obtain ⟨_, hle, _⟩ := (mem_VKSmoothSet P R (x a : ℕ)).mp (x a).2
    exact le_trans (Nat.pow_le_pow_left (le_trans hle (Nat.le_succ _)) (j : ℕ))
      (Nat.pow_le_pow_right hbase hjle)
  have hqu_le : ∀ i : Fin (s - t), ((q i : ℕ) * (u i : ℕ)) ^ (j : ℕ) ≤ (⌊P⌋₊ + 1) ^ k := by
    intro i
    obtain ⟨_, hule, _⟩ := (mem_VKSmoothSet (P / ((q i : ℕ) : ℝ)) R (u i : ℕ)).mp (u i).2
    have hq_gt : VKS4Q r P < ((q i : ℕ) : ℝ) := (Finset.mem_filter.mp (q i).2).2
    have hq_pos : (0 : ℝ) < ((q i : ℕ) : ℝ) := by linarith
    have hu_le_R : ((u i : ℕ) : ℝ) ≤ P / ((q i : ℕ) : ℝ) :=
      le_trans (by exact_mod_cast hule) (Nat.floor_le (div_nonneg hP hq_pos.le))
    have hmul_R : (((q i : ℕ) * (u i : ℕ) : ℕ) : ℝ) ≤ P := by
      push_cast
      exact (le_div_iff₀' hq_pos).mp hu_le_R
    have hmul_nat : (q i : ℕ) * (u i : ℕ) ≤ ⌊P⌋₊ := (Nat.le_floor_iff hP).mpr hmul_R
    exact le_trans (Nat.pow_le_pow_left (le_trans hmul_nat (Nat.le_succ _)) (j : ℕ))
      (Nat.pow_le_pow_right hbase hjle)
  have hsum1 : ∑ a : Fin t, (x a : ℕ) ^ (j : ℕ) ≤ t * (⌊P⌋₊ + 1) ^ k := by
    calc ∑ a : Fin t, (x a : ℕ) ^ (j : ℕ)
        ≤ ∑ _a : Fin t, (⌊P⌋₊ + 1) ^ k := Finset.sum_le_sum fun a _ => hx_le a
      _ = t * (⌊P⌋₊ + 1) ^ k := by simp
  have hsum2 : ∑ i : Fin (s - t), ((q i : ℕ) * (u i : ℕ)) ^ (j : ℕ) ≤
      (s - t) * (⌊P⌋₊ + 1) ^ k := by
    calc ∑ i : Fin (s - t), ((q i : ℕ) * (u i : ℕ)) ^ (j : ℕ)
        ≤ ∑ _i : Fin (s - t), (⌊P⌋₊ + 1) ^ k := Finset.sum_le_sum fun i _ => hqu_le i
      _ = (s - t) * (⌊P⌋₊ + 1) ^ k := by simp
  have htot : t * (⌊P⌋₊ + 1) ^ k + (s - t) * (⌊P⌋₊ + 1) ^ k = s * (⌊P⌋₊ + 1) ^ k := by
    rw [← add_mul, Nat.add_sub_of_le hts]
  omega

end S4HolderAux

/-! ## Main theorem: `vk_lemma41_s4_holder` -/

/-- Proof of Ford (4.8) (`VKLemma41S4HolderStatement`):
`VKLemma41T k h t s r P R ≤ (VKS4WSum k h t s r P R) ^ (2 * s - 2 * t)`. -/
theorem vk_lemma41_s4_holder : VKLemma41S4HolderStatement := by
  intro k h t s r η P R hyp
  obtain ⟨_, _, _, hP1, _, _, hQ1, _, _, _, _, _⟩ := vk_lemma41_s4_basic k h t s r η P R hyp
  have hts : t + 1 ≤ s := hyp.2.2.2.1
  have hm : 0 < s - t := by omega
  have hP0 : 0 ≤ P := by linarith
  set m : ℕ := s - t
  set N : ℕ := s * (⌊P⌋₊ + 1) ^ k + 1
  have hN : 0 < N := Nat.succ_pos _
  -- Step 1: Decompose `T` into `∑ q, ∑ p, fixedCountT q p`.
  rw [S4HolderAux.VKLemma41T_eq_sum_fixedCountT hyp]
  push_cast
  -- Step 2: Apply `fixedCountT_le_prod_W` to every pair `(q, p)`.
  have hstep :
      (∑ q : Fin m → VKS4WSupport r P R, ∑ p : Fin m → VKS4WSupport r P R,
          (S4HolderAux.fixedCountT k h t s r P R q p : ℝ)) ≤
        ∑ q : Fin m → VKS4WSupport r P R, ∑ p : Fin m → VKS4WSupport r P R,
          (∏ i : Fin m, (VKLemma41W k h t s P R (q i : ℕ) : ℝ) ^ (1 / (2 * (m : ℝ)))) *
          (∏ i : Fin m, (VKLemma41W k h t s P R (p i : ℕ) : ℝ) ^ (1 / (2 * (m : ℝ)))) := by
    refine Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun p _ => ?_
    exact S4HolderAux.fixedCountT_le_prod_W hN hm q p
      (fun x u j => S4HolderAux.moment_sum_lt_N hP0 hQ1 (by omega) q x u j)
      (fun y v j => S4HolderAux.moment_sum_lt_N hP0 hQ1 (by omega) p y v j)
      (fun i₀ x u j => S4HolderAux.moment_sum_lt_N hP0 hQ1 (by omega) (fun _ => q i₀) x u j)
      (fun i₀ y v j => S4HolderAux.moment_sum_lt_N hP0 hQ1 (by omega) (fun _ => p i₀) y v j)
  -- Step 3: Factor the double sum into `(VKS4WSum)^(2m)`.
  have hexp_eq : 2 * (s : ℝ) - 2 * (t : ℝ) = 2 * (m : ℝ) := by
    have : (m : ℝ) = (s : ℝ) - (t : ℝ) := by
      dsimp only [m]
      rw [Nat.cast_sub (by omega)]
    linarith
  have hfactor :
      (∑ q : Fin m → VKS4WSupport r P R, ∑ p : Fin m → VKS4WSupport r P R,
          (∏ i : Fin m, (VKLemma41W k h t s P R (q i : ℕ) : ℝ) ^ (1 / (2 * (m : ℝ)))) *
          (∏ i : Fin m, (VKLemma41W k h t s P R (p i : ℕ) : ℝ) ^ (1 / (2 * (m : ℝ))))) =
        (VKS4WSum k h t s r P R) ^ (2 * (s : ℝ) - 2 * (t : ℝ)) := by
    have hsum_single :
        (∑ q : Fin m → VKS4WSupport r P R,
            ∏ i : Fin m, (VKLemma41W k h t s P R (q i : ℕ) : ℝ) ^ (1 / (2 * (m : ℝ)))) =
          (VKS4WSum k h t s r P R) ^ m := by
      rw [← Fintype.prod_sum (fun (_ : Fin m) (q₀ : VKS4WSupport r P R) =>
        (VKLemma41W k h t s P R (q₀ : ℕ) : ℝ) ^ (1 / (2 * (m : ℝ))))]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      unfold VKS4WSum
      rw [hexp_eq]
      exact Finset.sum_coe_sort (VKS4WSupport r P R)
        (fun q₀ => (VKLemma41W k h t s P R q₀ : ℝ) ^ (1 / (2 * (m : ℝ))))
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hsum_single]
    rw [← pow_add, ← two_mul]
    have h2m : 2 * (s : ℝ) - 2 * (t : ℝ) = ((2 * m : ℕ) : ℝ) := by
      rw [hexp_eq]; push_cast; ring
    rw [h2m, Real.rpow_natCast]
  exact le_trans hstep (le_of_eq hfactor)

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
