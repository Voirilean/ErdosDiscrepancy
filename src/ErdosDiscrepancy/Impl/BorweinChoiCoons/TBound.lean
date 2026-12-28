import Mathlib
import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Impl.BorweinChoiCoons.Basic
import ErdosDiscrepancy.Impl.BorweinChoiCoons.PrimeSums

/-!
# Section 4: `t`-bound (Lemma 4.1) and weighted second moment (Card M04C)

Proves the uniform forms `t_bound_uniform : TBoundUniform` and
`weighted_moment_uniform : WeightedMomentUniform` from `Basic.lean`, and derives the target
signatures `t_bound` and `weighted_moment`.
-/

noncomputable section

open scoped BigOperators Classical
open MeasureTheory
open ErdosDiscrepancy.Specs.Statements

namespace ErdosDiscrepancy.Impl.BorweinChoiCoons

/-! ### Part 1: Uniform Lemma 4.1 (`t_bound_uniform` and `t_bound`) -/

private theorem dirichlet_changeLevel_mul_inv_apply {q q' r : ℕ} [NeZero q] [NeZero q'] [NeZero r]
    (χ : DirichletCharacter ℂ q) (χ' : DirichletCharacter ℂ q')
    (hrq : q ∣ r) (hrq' : q' ∣ r) {p : ℕ} (hp : p.Prime) (hpr : ¬ p ∣ r) :
    ((DirichletCharacter.changeLevel hrq χ) * (DirichletCharacter.changeLevel hrq' χ')⁻¹)
      (p : ZMod r) =
      χ (p : ZMod q) * starRingEnd ℂ (χ' (p : ZMod q')) := by
  have hcop : p.Coprime r := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpr
  have hunit : IsUnit (p : ZMod r) := (ZMod.isUnit_iff_coprime p r).mpr hcop
  let u : (ZMod r)ˣ := hunit.unit
  have hu : (u : ZMod r) = (p : ZMod r) := hunit.unit_spec
  have h1 : DirichletCharacter.changeLevel hrq χ (p : ZMod r) = χ (p : ZMod q) := by
    rw [← hu, DirichletCharacter.changeLevel_eq_cast_of_dvd χ, hu, ZMod.cast_natCast hrq]
  have h2 : DirichletCharacter.changeLevel hrq' χ' (p : ZMod r) = χ' (p : ZMod q') := by
    rw [← hu, DirichletCharacter.changeLevel_eq_cast_of_dvd χ', hu, ZMod.cast_natCast hrq']
  have hpq' : ¬ p ∣ q' := fun h => hpr (h.trans hrq')
  have hnorm : ‖χ' (p : ZMod q')‖ = 1 := norm_chi_prime χ' hp hpq'
  have hmul_conj : χ' (p : ZMod q') * starRingEnd ℂ (χ' (p : ZMod q')) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_abs, ← Complex.norm_eq_abs, hnorm]
    simp
  have hinv_eq : (DirichletCharacter.changeLevel hrq' χ')⁻¹ (p : ZMod r) =
      starRingEnd ℂ (χ' (p : ZMod q')) := by
    have hmul : (DirichletCharacter.changeLevel hrq' χ') (p : ZMod r) *
        (DirichletCharacter.changeLevel hrq' χ')⁻¹ (p : ZMod r) = 1 := by
      rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply hunit]
    rw [h2] at hmul
    have hne : χ' (p : ZMod q') ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hnorm; norm_num at hnorm
    exact mul_left_cancel₀ hne (hmul.trans hmul_conj.symm)
  rw [MulChar.mul_apply, h1, hinv_eq]

/-- Uniform Lemma 4.1: the threshold `X₁` depends only on `r`, `δ`, `A`. -/
theorem t_bound_uniform : TBoundUniform := by
  intro r _ δ A hδ hδ2 hA
  obtain ⟨c, X₀, hc, hX₀, hprime⟩ :=
    prime_sum_lower r (δ := δ / 2) (ε := 1 / 6) (by linarith) (by linarith) (by norm_num)
      (by norm_num)
  let M : ℝ := max 1 (Real.log ((r : ℝ) + 1))
  let X₁ : ℝ := max (max 3 X₀) (max (2 * A) (max (Real.exp (Real.exp ((4 * A + 1) / c)))
    (Real.exp (M ^ 2))))
  refine ⟨X₁, le_trans (le_max_left 3 X₀) (le_max_left _ _), ?_⟩
  intro g _hg hgunit q q' _ _ χ χ' hrq hrq' X hX t t' ht' ht hdist' hdist
  have hX3 : 3 ≤ X := le_trans (le_trans (le_max_left 3 X₀) (le_max_left _ _)) hX
  have hX_pos : 0 < X := by linarith
  have hX_ge1 : 1 ≤ X := by linarith
  have hX_X0 : X₀ ≤ X := le_trans (le_trans (le_max_right 3 X₀) (le_max_left _ _)) hX
  have hX_2A : 2 * A ≤ X :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hX_exp : Real.exp (Real.exp ((4 * A + 1) / c)) ≤ X :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hX
  have hX_r : Real.exp (M ^ 2) ≤ X :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hX
  by_contra hcontra
  push_neg at hcontra
  let Z : ℝ := 2 * A * X
  have h2A_ge2 : 2 ≤ 2 * A := by linarith
  have hX_le_Z : X ≤ Z := by
    show X ≤ 2 * A * X
    nlinarith
  have hZ_pos : 0 < Z := by linarith
  have hZ_X0 : X₀ ≤ Z := le_trans hX_X0 hX_le_Z
  -- Z^(δ/2) ≤ X^δ
  have hZδ_le_Xδ : Z ^ (δ / 2) ≤ X ^ δ := by
    have h1 : Z ≤ X * X := by
      show 2 * A * X ≤ X * X
      nlinarith
    calc Z ^ (δ / 2) ≤ (X * X) ^ (δ / 2) :=
          Real.rpow_le_rpow (le_of_lt hZ_pos) h1 (by linarith)
      _ = (X ^ (2 : ℝ)) ^ (δ / 2) := by
          rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, sq]
      _ = X ^ (2 * (δ / 2)) := by rw [← Real.rpow_mul (le_of_lt hX_pos)]
      _ = X ^ δ := by ring_nf
  -- X^δ ≤ X
  have hXδ_le_X : X ^ δ ≤ X := by
    calc X ^ δ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
      _ = X := Real.rpow_one X
  -- Bounds on τ = t' - t
  let τ : ℝ := t' - t
  have hτ_lo : Z ^ (δ / 2) ≤ |τ| := by
    have hrev : |t| - |t'| ≤ |t' - t| := by
      have h := abs_sub_abs_le_abs_sub t t'
      rw [abs_sub_comm] at h
      exact h
    have h1 : X ^ δ < |τ| := by linarith
    exact le_trans hZδ_le_Xδ (le_of_lt h1)
  have hτ_hi : |τ| ≤ Z := by
    have htri : |t' - t| ≤ |t'| + |t| := abs_sub t' t
    have h1 : A * X ^ δ ≤ A * X := mul_le_mul_of_nonneg_left hXδ_le_X (by linarith)
    show |t' - t| ≤ 2 * A * X
    linarith
  -- Apply prime_sum_lower to ψ = changeLevel χ * (changeLevel χ')⁻¹
  let ψ : DirichletCharacter ℂ r :=
    DirichletCharacter.changeLevel hrq χ * (DirichletCharacter.changeLevel hrq' χ')⁻¹
  let S : Finset ℕ :=
    (Finset.Ioc ⌊Real.exp ((Real.log Z) ^ ((2 : ℝ) / 3 + 1 / 6))⌋₊ ⌊Z ^ (δ / 2)⌋₊).filter Nat.Prime
  have hlower : c * Real.log (Real.log Z) ≤
      ∑ p ∈ S, (1 - (ψ p * (p : ℂ) ^ (-(τ : ℂ) * Complex.I)).re) / (p : ℝ) :=
    hprime Z hZ_X0 ψ τ hτ_lo hτ_hi
  -- Show c * log (log Z) > 4 * A
  have hlogZ_ge : Real.exp ((4 * A + 1) / c) ≤ Real.log Z := by
    have h1 : Real.exp ((4 * A + 1) / c) ≤ Real.log X := by
      rw [← Real.log_exp (Real.exp ((4 * A + 1) / c))]
      exact Real.log_le_log (Real.exp_pos _) hX_exp
    exact le_trans h1 (Real.log_le_log hX_pos hX_le_Z)
  have hloglogZ : (4 * A + 1) / c ≤ Real.log (Real.log Z) := by
    rw [← Real.log_exp ((4 * A + 1) / c)]
    exact Real.log_le_log (Real.exp_pos _) hlogZ_ge
  have h4A_lt : 4 * A < c * Real.log (Real.log Z) := by
    have h1 : 4 * A + 1 ≤ c * Real.log (Real.log Z) := by
      have := mul_le_mul_of_nonneg_left hloglogZ (le_of_lt hc)
      rwa [mul_div_cancel₀ _ (ne_of_gt hc)] at this
    linarith
  -- Show r ≤ ⌊exp((log Z)^(2/3 + 1/6))⌋₊
  have hr_le_exp : (r : ℝ) ≤ Real.exp ((Real.log Z) ^ ((2 : ℝ) / 3 + 1 / 6)) := by
    have hM1 : 1 ≤ M := le_max_left _ _
    have hM_log : Real.log ((r : ℝ) + 1) ≤ M := le_max_right _ _
    have hlogX_M2 : M ^ 2 ≤ Real.log X := by
      rw [← Real.log_exp (M ^ 2)]
      exact Real.log_le_log (Real.exp_pos _) hX_r
    have hlogZ_M2 : M ^ 2 ≤ Real.log Z := le_trans hlogX_M2 (Real.log_le_log hX_pos hX_le_Z)
    have hlogZ_ge1 : 1 ≤ Real.log Z := le_trans (by nlinarith) hlogZ_M2
    have hM_le_pow : M ≤ (Real.log Z) ^ ((2 : ℝ) / 3 + 1 / 6) := by
      calc M = (M ^ 2) ^ ((1 : ℝ) / 2) := by
            rw [show M ^ 2 = M ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by linarith)]
            norm_num
        _ ≤ (Real.log Z) ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow (by positivity) hlogZ_M2 (by norm_num)
        _ ≤ (Real.log Z) ^ ((2 : ℝ) / 3 + 1 / 6) :=
            Real.rpow_le_rpow_of_exponent_le hlogZ_ge1 (by norm_num)
    have h1 : (r : ℝ) + 1 ≤ Real.exp ((Real.log Z) ^ ((2 : ℝ) / 3 + 1 / 6)) := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < (r : ℝ) + 1)]
      exact Real.exp_le_exp.mpr (le_trans hM_log hM_le_pow)
    linarith
  -- Define f₁, f₂ matching pretentiousDist
  let f₁ : ℕ → ℂ := fun p =>
    g p * starRingEnd ℂ (χ' (p : ZMod q')) * (p : ℂ) ^ (-(t' : ℂ) * Complex.I)
  let f₂ : ℕ → ℂ := fun p =>
    g p * starRingEnd ℂ (χ (p : ZMod q)) * (p : ℂ) ^ (-(t : ℂ) * Complex.I)
  have hf₁_norm : ∀ p : ℕ, p.Prime → ‖f₁ p‖ ≤ 1 := by
    intro p hp
    dsimp only [f₁]
    rw [norm_mul, norm_mul, hgunit p hp.one_le, RCLike.norm_conj,
      norm_natCast_cpow_it hp.pos _ (re_neg_it t'), one_mul, mul_one]
    by_cases h : p ∣ q'
    · rw [chi_prime_of_dvd χ' hp h, norm_zero]; norm_num
    · rw [norm_chi_prime χ' hp h]
  have hf₂_norm : ∀ p : ℕ, p.Prime → ‖f₂ p‖ ≤ 1 := by
    intro p hp
    dsimp only [f₂]
    rw [norm_mul, norm_mul, hgunit p hp.one_le, RCLike.norm_conj,
      norm_natCast_cpow_it hp.pos _ (re_neg_it t), one_mul, mul_one]
    by_cases h : p ∣ q
    · rw [chi_prime_of_dvd χ hp h, norm_zero]; norm_num
    · rw [norm_chi_prime χ hp h]
  -- Compare the prime sum over S with pret1 (f₁ * conj f₂) (X ^ δ)
  have hS_sub : S ⊆ primesTo (X ^ δ) := by
    intro p hp
    obtain ⟨hIoc, hpp⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.two_le, ?_⟩, hpp⟩
    exact le_trans (Finset.mem_Ioc.mp hIoc).2 (Nat.floor_mono hZδ_le_Xδ)
  have hS_eq : ∀ p ∈ S,
      (1 - (ψ p * (p : ℂ) ^ (-(τ : ℂ) * Complex.I)).re) / (p : ℝ) =
      (1 - (f₁ p * starRingEnd ℂ (f₂ p)).re) / (p : ℝ) := by
    intro p hp
    obtain ⟨hIoc, hpp⟩ := Finset.mem_filter.mp hp
    have hgt : r < p := lt_of_le_of_lt (Nat.le_floor hr_le_exp) (Finset.mem_Ioc.mp hIoc).1
    have hpr : ¬ p ∣ r := by
      intro hdvd
      have hle : p ≤ r := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne r)) hdvd
      omega
    have hψp : ψ (p : ZMod r) = χ (p : ZMod q) * starRingEnd ℂ (χ' (p : ZMod q')) :=
      dirichlet_changeLevel_mul_inv_apply χ χ' hrq hrq' hpp hpr
    have hgp : g p * starRingEnd ℂ (g p) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_abs, ← Complex.norm_eq_abs, hgunit p hpp.one_le]
      simp
    have hcpow : (p : ℂ) ^ (-(t' : ℂ) * Complex.I) *
        starRingEnd ℂ ((p : ℂ) ^ (-(t : ℂ) * Complex.I)) =
        (p : ℂ) ^ (-(τ : ℂ) * Complex.I) := by
      have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpp.ne_zero
      have hconj_cpow : starRingEnd ℂ ((p : ℂ) ^ (-(t : ℂ) * Complex.I)) =
          (p : ℂ) ^ ((t : ℂ) * Complex.I) := by
        rw [Complex.cpow_def_of_ne_zero hp0, Complex.cpow_def_of_ne_zero hp0,
          ← Complex.exp_conj]
        congr 1
        rw [← Complex.ofReal_natCast,
          ← Complex.ofReal_log (Nat.cast_nonneg p),
          map_mul, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
        ring
      rw [hconj_cpow, ← Complex.cpow_add _ _ hp0]
      congr 1
      dsimp only [τ]
      push_cast
      ring
    have heq : f₁ p * starRingEnd ℂ (f₂ p) = ψ (p : ZMod r) * (p : ℂ) ^ (-(τ : ℂ) * Complex.I) := by
      dsimp only [f₁, f₂]
      rw [map_mul, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
      calc (g p * starRingEnd ℂ (χ' (p : ZMod q')) * (p : ℂ) ^ (-(t' : ℂ) * Complex.I)) *
            (starRingEnd ℂ (g p) * χ (p : ZMod q) *
              starRingEnd ℂ ((p : ℂ) ^ (-(t : ℂ) * Complex.I)))
          = (g p * starRingEnd ℂ (g p)) *
            (χ (p : ZMod q) * starRingEnd ℂ (χ' (p : ZMod q'))) *
            ((p : ℂ) ^ (-(t' : ℂ) * Complex.I) *
              starRingEnd ℂ ((p : ℂ) ^ (-(t : ℂ) * Complex.I))) := by ring
        _ = 1 * ψ (p : ZMod r) * (p : ℂ) ^ (-(τ : ℂ) * Complex.I) := by
            rw [hgp, hψp, hcpow]
        _ = ψ (p : ZMod r) * (p : ℂ) ^ (-(τ : ℂ) * Complex.I) := by ring
    rw [heq]
  have hsum_le : ∑ p ∈ S, (1 - (ψ p * (p : ℂ) ^ (-(τ : ℂ) * Complex.I)).re) / (p : ℝ) ≤
      pret1 (fun p => f₁ p * starRingEnd ℂ (f₂ p)) (X ^ δ) := by
    rw [Finset.sum_congr rfl hS_eq]
    refine Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun p hp _ => ?_)
    have hpp := (mem_primesTo hp).1
    have hnorm : ‖f₁ p * starRingEnd ℂ (f₂ p)‖ ≤ 1 := by
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_one₀ (hf₁_norm p hpp) (norm_nonneg _) (hf₂_norm p hpp)
    have hre : (f₁ p * starRingEnd ℂ (f₂ p)).re ≤ 1 :=
      le_trans (Complex.re_le_abs _) (by rwa [← Complex.norm_eq_abs])
    exact div_nonneg (by linarith) (Nat.cast_nonneg _)
  -- Triangle inequality + monotonicity
  have htri : pret1 (fun p => f₁ p * starRingEnd ℂ (f₂ p)) (X ^ δ) ≤
      2 * pret1 f₁ (X ^ δ) + 2 * pret1 f₂ (X ^ δ) :=
    pretentious_triangle (fun p hp => hf₁_norm p (mem_primesTo hp).1)
      (fun p hp => hf₂_norm p (mem_primesTo hp).1)
  have hpret1_f1 : pret1 f₁ (X ^ δ) ≤ A := by
    rw [← pretentiousDist_eq_pret1]; exact hdist'
  have hpret1_f2 : pret1 f₂ (X ^ δ) ≤ A := by
    calc pret1 f₂ (X ^ δ) ≤ pret1 f₂ X :=
          pret1_mono hXδ_le_X (fun p hp _ =>
            le_trans (Complex.re_le_abs _) (by rw [← Complex.norm_eq_abs]; exact hf₂_norm p hp))
      _ = pretentiousDist g χ t X := (pretentiousDist_eq_pret1 g χ t X).symm
      _ ≤ A := hdist
  linarith

/-- Lemma 4.1 (target M04C signature), derived from `t_bound_uniform`. -/
theorem t_bound {g : ℕ → ℂ} (hg : IsCompletelyMultiplicative g)
    (hgunit : ∀ n : ℕ, 1 ≤ n → ‖g n‖ = 1)
    {q q' r : ℕ} [NeZero q] [NeZero q'] [NeZero r]
    (χ : DirichletCharacter ℂ q) (χ' : DirichletCharacter ℂ q')
    (hrq : q ∣ r) (hrq' : q' ∣ r)
    {δ A : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (hA : 1 ≤ A) :
    ∃ X₁ : ℝ, 3 ≤ X₁ ∧ ∀ X : ℝ, X₁ ≤ X → ∀ t t' : ℝ,
      |t'| ≤ A * X ^ δ → |t| ≤ A * X →
      pretentiousDist g χ' t' (X ^ δ) ≤ A →
      pretentiousDist g χ t X ≤ A →
      |t| ≤ (A + 1) * X ^ δ :=
  t_bound_of_uniform t_bound_uniform hg hgunit χ χ' hrq hrq' hδ hδ2 hA

/-! ### Part 2: Uniform weighted second moment (`weighted_moment_uniform` and `weighted_moment`) -/

/-- `‖(n + m)^{-it} - n^{-it}‖ ≤ |t| * m / n` for positive integers `n, m`. -/
private theorem norm_cpow_neg_it_sub_le (t : ℝ) {n m : ℕ} (hn : 1 ≤ n) :
    ‖((n + m : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I) - (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ≤
      |t| * (m : ℝ) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnm_pos : (0 : ℝ) < ((n + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + m)
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hnm0 : ((n + m : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : n + m ≠ 0)
  have h1 : ((n + m : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I) =
      Complex.exp (((-t * Real.log ((n + m : ℕ) : ℝ)) : ℝ) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero hnm0, ← Complex.ofReal_natCast,
      ← Complex.ofReal_log (le_of_lt hnm_pos)]
    congr 1; push_cast; ring
  have h2 : (n : ℂ) ^ (-(t : ℂ) * Complex.I) =
      Complex.exp (((-t * Real.log (n : ℝ)) : ℝ) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero hn0, ← Complex.ofReal_natCast,
      ← Complex.ofReal_log (le_of_lt hn_pos)]
    congr 1; push_cast; ring
  rw [h1, h2]
  set θ₁ : ℝ := -t * Real.log ((n + m : ℕ) : ℝ)
  set θ₂ : ℝ := -t * Real.log (n : ℝ)
  have hexp_diff : ‖Complex.exp ((θ₁ : ℂ) * Complex.I) - Complex.exp ((θ₂ : ℂ) * Complex.I)‖ ≤
      |θ₁ - θ₂| := by
    have hfac : Complex.exp ((θ₁ : ℂ) * Complex.I) - Complex.exp ((θ₂ : ℂ) * Complex.I) =
        Complex.exp ((θ₂ : ℂ) * Complex.I) * (Complex.exp (((θ₁ - θ₂ : ℝ) : ℂ) * Complex.I) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    set θ : ℝ := θ₁ - θ₂
    have hnorm_sq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin (θ / 2)| := by
      rw [Complex.exp_mul_I, Complex.norm_eq_abs]
      have hre : (Complex.cos θ + Complex.sin θ * Complex.I - 1).re = Real.cos θ - 1 := by
        simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
      have him : (Complex.cos θ + Complex.sin θ * Complex.I - 1).im = Real.sin θ := by
        simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * |Real.sin (θ / 2)|)]
      rw [Complex.abs_apply, Complex.normSq_apply, hre, him]
      congr 1
      have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
        have := Real.cos_two_mul' (θ / 2)
        have h2 : 2 * (θ / 2) = θ := by ring
        rw [h2] at this
        have hsc := Real.sin_sq_add_cos_sq (θ / 2)
        linarith
      have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
        have := Real.sin_two_mul (θ / 2)
        have h2 : 2 * (θ / 2) = θ := by ring
        rwa [h2] at this
      rw [hcos, hsin, mul_pow, sq_abs]
      have hsc := Real.sin_sq_add_cos_sq (θ / 2)
      nlinarith
    rw [hnorm_sq]
    have hsin_le : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsin_le
    linarith
  have hθ_eq : |θ₁ - θ₂| = |t| * Real.log (((n + m : ℕ) : ℝ) / (n : ℝ)) := by
    have hsub : θ₁ - θ₂ = -t * Real.log (((n + m : ℕ) : ℝ) / (n : ℝ)) := by
      dsimp only [θ₁, θ₂]
      rw [Real.log_div (ne_of_gt hnm_pos) (ne_of_gt hn_pos)]
      ring
    have hlog_nn : 0 ≤ Real.log (((n + m : ℕ) : ℝ) / (n : ℝ)) :=
      Real.log_nonneg ((one_le_div hn_pos).mpr
        (show (n : ℝ) ≤ ((n + m : ℕ) : ℝ) by exact_mod_cast Nat.le_add_right n m))
    rw [hsub, abs_mul, abs_neg, abs_of_nonneg hlog_nn]
  have hlog_le : Real.log (((n + m : ℕ) : ℝ) / (n : ℝ)) ≤ (m : ℝ) / (n : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hnm_pos hn_pos)
    have heq : ((n + m : ℕ) : ℝ) / (n : ℝ) - 1 = (m : ℝ) / (n : ℝ) := by
      push_cast; field_simp
    linarith
  calc ‖Complex.exp ((θ₁ : ℂ) * Complex.I) - Complex.exp ((θ₂ : ℂ) * Complex.I)‖
      ≤ |θ₁ - θ₂| := hexp_diff
    _ = |t| * Real.log (((n + m : ℕ) : ℝ) / (n : ℝ)) := hθ_eq
    _ ≤ |t| * ((m : ℝ) / (n : ℝ)) := mul_le_mul_of_nonneg_left hlog_le (abs_nonneg t)
    _ = |t| * (m : ℝ) / (n : ℝ) := by ring

/-- Harmonic partial sum bound: `∑_{n=1}^N 1/n ≤ 1 + log N` for `1 ≤ N`. -/
private theorem harmonic_sum_le_one_add_log {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
      have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
        have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        have h := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
        rw [Real.log_div (ne_of_gt hk_pos) (ne_of_gt hk1_pos)] at h
        have heq : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp
        linarith
      have hih := ih hk
      linarith

/-- Tail bound `∑'_{n : ℕ} 1 / n^{1 + s} ≤ 1 + 1 / s` for `0 < s`. -/
private theorem tsum_one_div_nat_rpow_le {s : ℝ} (hs : 0 < s) :
    ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (1 + s) ≤ 1 + 1 / s := by
  have hsumm : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ (1 + s)) :=
    Real.summable_one_div_nat_rpow.mpr (by linarith)
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1), (1 : ℝ) / (n : ℝ) ^ (1 + s) ≤ 1 + 1 / s := by
    intro N
    have hstep : ∀ k : ℕ, 1 ≤ k →
        (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ (1 + s) ≤
          (1 / s) * ((k : ℝ) ^ (-s) - ((k + 1 : ℕ) : ℝ) ^ (-s)) := by
      intro k hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
      have hderiv : ∀ x ∈ Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ),
          HasDerivAt (fun t : ℝ => -((1 / s) * t ^ (-s))) (x ^ (-(1 + s))) x := by
        intro x hx
        have hx_pos : 0 < x := lt_of_lt_of_le hk_pos hx.1
        have hd := Real.hasDerivAt_rpow_const (p := -s) (Or.inl (ne_of_gt hx_pos))
        have h1 := (hd.const_mul (1 / s)).neg
        convert h1 using 1
        have hexp : -s - 1 = -(1 + s) := by ring
        rw [hexp]
        field_simp [ne_of_gt hs]
      have hmono : ∀ x ∈ Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ),
          ((k + 1 : ℕ) : ℝ) ^ (-(1 + s)) ≤ x ^ (-(1 + s)) := by
        intro x hx
        have hx_pos : 0 < x := lt_of_lt_of_le hk_pos hx.1
        rw [Real.rpow_neg (le_of_lt hk1_pos), Real.rpow_neg (le_of_lt hx_pos)]
        exact inv_anti₀ (Real.rpow_pos_of_pos hx_pos _)
          (Real.rpow_le_rpow (le_of_lt hx_pos) hx.2 (by linarith))
      have hint : IntervalIntegrable (fun x : ℝ => x ^ (-(1 + s))) MeasureTheory.volume
          (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hle]
        intro x hx
        exact (Real.continuousAt_rpow_const x (-(1 + s))
          (Or.inl (ne_of_gt (lt_of_lt_of_le hk_pos hx.1)))).continuousWithinAt
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx => hderiv x (by rwa [Set.uIcc_of_le hle] at hx)) hint
      have hbound : ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), ((k + 1 : ℕ) : ℝ) ^ (-(1 + s)) ≤
          ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), x ^ (-(1 + s)) :=
        intervalIntegral.integral_mono_on hle intervalIntegrable_const hint hmono
      rw [intervalIntegral.integral_const, smul_eq_mul, hftc] at hbound
      have hdiff : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
      rw [hdiff, one_mul, Real.rpow_neg (le_of_lt hk1_pos), ← one_div] at hbound
      linarith
    have hind : ∀ M : ℕ, ∑ n ∈ Finset.range (M + 1), (1 : ℝ) / (n : ℝ) ^ (1 + s) ≤
        1 + (1 / s) * (1 - ((max 1 M : ℕ) : ℝ) ^ (-s)) := by
      intro M
      induction M with
      | zero =>
        simp [Real.zero_rpow (by linarith : (1 + s : ℝ) ≠ 0)]
      | succ k ihk =>
        rw [Finset.sum_range_succ]
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp [Real.zero_rpow (by linarith : (1 + s : ℝ) ≠ 0)]
        · have hmax1 : max 1 k = k := Nat.max_eq_right hk
          have hmax2 : max 1 (k + 1) = k + 1 := Nat.max_eq_right (by omega)
          rw [hmax1] at ihk
          rw [hmax2]
          have hs_step := hstep k hk
          linarith
    have hM := hind N
    have hnonneg : (0 : ℝ) ≤ ((max 1 N : ℕ) : ℝ) ^ (-s) := by positivity
    have hle1 : (1 / s) * (1 - ((max 1 N : ℕ) : ℝ) ^ (-s)) ≤ 1 / s := by
      nlinarith [div_nonneg zero_le_one (le_of_lt hs)]
    linarith
  exact le_of_tendsto (hsumm.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1))
    (Filter.Eventually.of_forall hpart)

/-- For `3 ≤ X`, `∑'_{n : ℕ} 1 / n^{1 + 1/log X} ≤ 2 * log X`. -/
private theorem tsum_logWeight_le_two_log {X : ℝ} (hX : 3 ≤ X) :
    ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (1 + 1 / Real.log X) ≤ 2 * Real.log X := by
  have hlog_gt1 : 1 < Real.log X := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le Real.exp_one_lt_d9 (by linarith))
  have hs : 0 < 1 / Real.log X := by positivity
  have h := tsum_one_div_nat_rpow_le hs
  rw [one_div_one_div] at h
  linarith

/-- Pointwise comparison eliminating `χ̃`, `hFac`, `t`: when `g` is completely multiplicative,
`Wsum (tildeChi g χ t * hFac g χ t) X H' ≤ 2 * Wsum g X H' + 76 * log X`. -/
private theorem Wsum_tilde_hFac_le {g : ℕ → ℂ} (hg : IsCompletelyMultiplicative g)
    (hgunit : ∀ n : ℕ, 1 ≤ n → ‖g n‖ = 1)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ)
    {A X δ : ℝ} {H H' : ℕ}
    (hA : 0 ≤ A) (hX : 3 ≤ X) (hδ : 0 < δ)
    (hδH : (H : ℝ) ^ 2 * δ ≤ 1) (hHA : (H : ℝ) ^ 2 * A ≤ X ^ δ)
    (hXH : (H : ℝ) ^ 2 ≤ Real.log X)
    (ht : |t| ≤ A * X ^ δ) (hH' : H' ≤ 2 * H) :
    Wsum (fun n => tildeChi g χ t n * hFac g χ t n) X H' ≤
      2 * Wsum g X H' + 76 * Real.log X := by
  have hX1 : 1 < X := by linarith
  have hX_pos : 0 < X := by linarith
  have hlog_pos : 0 < Real.log X := Real.log_pos hX1
  have hexp_ne : (1 + 1 / Real.log X : ℝ) ≠ 0 := by positivity
  let N₀ : ℕ := ⌊X ^ (2 * δ)⌋₊
  have hX2δ_ge1 : 1 ≤ X ^ (2 * δ) := Real.one_le_rpow (by linarith) (by linarith)
  have hN₀_ge1 : 1 ≤ N₀ := (Nat.one_le_floor_iff _).mpr hX2δ_ge1
  let f : ℕ → ℂ := fun n => tildeChi g χ t n * hFac g χ t n
  have hf_norm : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1 := by
    intro n hn
    dsimp only [f]
    rw [norm_mul, tildeChi_norm_one hgunit χ t hn, hFac_norm_one hgunit χ t hn, mul_one]
  have hf_eq : ∀ n : ℕ, 1 ≤ n → f n = g n * (n : ℂ) ^ (-(t : ℂ) * Complex.I) := by
    intro n hn
    have hfac := factorization_eq hg hgunit χ t hn
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcancel : (n : ℂ) ^ ((t : ℂ) * Complex.I) * (n : ℂ) ^ (-(t : ℂ) * Complex.I) = 1 := by
      rw [← Complex.cpow_add _ _ hn0, neg_mul, add_neg_cancel, Complex.cpow_zero]
    dsimp only [f]
    calc tildeChi g χ t n * hFac g χ t n
        = tildeChi g χ t n * hFac g χ t n *
            ((n : ℂ) ^ ((t : ℂ) * Complex.I) * (n : ℂ) ^ (-(t : ℂ) * Complex.I)) := by
            rw [hcancel, mul_one]
      _ = (tildeChi g χ t n * (n : ℂ) ^ ((t : ℂ) * Complex.I) * hFac g χ t n) *
            (n : ℂ) ^ (-(t : ℂ) * Complex.I) := by ring
      _ = g n * (n : ℂ) ^ (-(t : ℂ) * Complex.I) := by rw [← hfac]
  -- Define majorant term a(n) for each n
  let a : ℕ → ℝ := fun n =>
    (if n ≤ N₀ then 4 * (H : ℝ) ^ 2 / (n : ℝ) ^ (1 + 1 / Real.log X) else 0) +
    (2 * (‖∑ m ∈ Finset.Icc 1 H', g (n + m)‖ ^ 2 / (n : ℝ) ^ (1 + 1 / Real.log X)) +
      32 * (1 / (n : ℝ) ^ (1 + 1 / Real.log X)))
  have hpoint : ∀ n : ℕ,
      ‖∑ m ∈ Finset.Icc 1 H', f (n + m)‖ ^ 2 / (n : ℝ) ^ (1 + 1 / Real.log X) ≤ a n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · dsimp only [a]
      rw [Nat.cast_zero, Real.zero_rpow hexp_ne]
      simp
    · dsimp only [a]
      by_cases hle : n ≤ N₀
      · rw [if_pos hle]
        have hsum_le : ‖∑ m ∈ Finset.Icc 1 H', f (n + m)‖ ≤ 2 * (H : ℝ) := by
          calc ‖∑ m ∈ Finset.Icc 1 H', f (n + m)‖
              ≤ ∑ m ∈ Finset.Icc 1 H', ‖f (n + m)‖ := norm_sum_le _ _
            _ ≤ ∑ _m ∈ Finset.Icc 1 H', (1 : ℝ) :=
                Finset.sum_le_sum fun m hm => hf_norm _ (by have := (Finset.mem_Icc.mp hm).1; omega)
            _ = (H' : ℝ) := by simp
            _ ≤ 2 * (H : ℝ) := by exact_mod_cast hH'
        have hsq : ‖∑ m ∈ Finset.Icc 1 H', f (n + m)‖ ^ 2 ≤ 4 * (H : ℝ) ^ 2 := by
          nlinarith [norm_nonneg (∑ m ∈ Finset.Icc 1 H', f (n + m))]
        have h1 : ‖∑ m ∈ Finset.Icc 1 H', f (n + m)‖ ^ 2 / (n : ℝ) ^ (1 + 1 / Real.log X) ≤
            4 * (H : ℝ) ^ 2 / (n : ℝ) ^ (1 + 1 / Real.log X) :=
          div_le_div_of_nonneg_right hsq (by positivity)
        have h2 : 0 ≤ 2 * (‖∑ m ∈ Finset.Icc 1 H', g (n + m)‖ ^ 2 /
            (n : ℝ) ^ (1 + 1 / Real.log X)) + 32 * (1 / (n : ℝ) ^ (1 + 1 / Real.log X)) := by
          positivity
        linarith
      · rw [if_neg hle, zero_add]
        have hgt : X ^ (2 * δ) < (n : ℝ) := (Nat.floor_lt (by positivity)).mp (Nat.lt_of_not_le hle)
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        -- Decompose ∑ f(n+m) = n^{-it} ∑ g(n+m) + ∑ g(n+m) ((n+m)^{-it} - n^{-it})
        have hdecomp : ∑ m ∈ Finset.Icc 1 H', f (n + m) =
            (n : ℂ) ^ (-(t : ℂ) * Complex.I) * (∑ m ∈ Finset.Icc 1 H', g (n + m)) +
            ∑ m ∈ Finset.Icc 1 H', g (n + m) *
              (((n + m : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I) - (n : ℂ) ^ (-(t : ℂ) * Complex.I)) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m hm => ?_
          rw [hf_eq (n + m) (by have := (Finset.mem_Icc.mp hm).1; omega)]
          ring
        have herr : ‖∑ m ∈ Finset.Icc 1 H', g (n + m) *
            (((n + m : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I) - (n : ℂ) ^ (-(t : ℂ) * Complex.I))‖ ≤ 4 := by
          calc ‖∑ m ∈ Finset.Icc 1 H', g (n + m) *
                (((n + m : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I) - (n : ℂ) ^ (-(t : ℂ) * Complex.I))‖
              ≤ ∑ m ∈ Finset.Icc 1 H', ‖g (n + m) *
                  (((n + m : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I) - (n : ℂ) ^ (-(t : ℂ) * Complex.I))‖ :=
                norm_sum_le _ _
            _ ≤ ∑ _m ∈ Finset.Icc 1 H', |t| * (H' : ℝ) / (n : ℝ) := by
                refine Finset.sum_le_sum fun m hm => ?_
                have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
                have hmH' : (m : ℝ) ≤ (H' : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).2
                rw [norm_mul, hgunit (n + m) (by omega), one_mul]
                refine le_trans (norm_cpow_neg_it_sub_le t hn) ?_
                exact div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hmH' (abs_nonneg t)) (le_of_lt hn_pos)
            _ = |t| * (H' : ℝ) ^ 2 / (n : ℝ) := by simp; ring
            _ ≤ (A * X ^ δ) * (4 * (H : ℝ) ^ 2) / (n : ℝ) := by
                refine div_le_div_of_nonneg_right ?_ (le_of_lt hn_pos)
                have hH'2 : (H' : ℝ) ^ 2 ≤ 4 * (H : ℝ) ^ 2 := by
                  have h' : (H' : ℝ) ≤ 2 * (H : ℝ) := by exact_mod_cast hH'
                  nlinarith
                exact mul_le_mul ht hH'2 (by positivity) (by positivity)
            _ = 4 * ((H : ℝ) ^ 2 * A) * X ^ δ / (n : ℝ) := by ring
            _ ≤ 4 * X ^ δ * X ^ δ / (n : ℝ) := by
                refine div_le_div_of_nonneg_right ?_ (le_of_lt hn_pos)
                have h1 := mul_le_mul_of_nonneg_left hHA (by norm_num : (0 : ℝ) ≤ 4)
                exact mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = 4 * X ^ (2 * δ) / (n : ℝ) := by
                rw [mul_assoc, ← Real.rpow_add hX_pos]
                ring_nf
            _ ≤ 4 := by
                rw [div_le_iff₀ hn_pos]
                linarith
        have htri : ‖∑ m ∈ Finset.Icc 1 H', f (n + m)‖ ≤
            ‖∑ m ∈ Finset.Icc 1 H', g (n + m)‖ + 4 := by
          rw [hdecomp]
          calc ‖(n : ℂ) ^ (-(t : ℂ) * Complex.I) * (∑ m ∈ Finset.Icc 1 H', g (n + m)) + _‖
              ≤ ‖(n : ℂ) ^ (-(t : ℂ) * Complex.I) * (∑ m ∈ Finset.Icc 1 H', g (n + m))‖ +
                ‖∑ m ∈ Finset.Icc 1 H', g (n + m) *
                  (((n + m : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I) -
                    (n : ℂ) ^ (-(t : ℂ) * Complex.I))‖ := norm_add_le _ _
            _ = ‖∑ m ∈ Finset.Icc 1 H', g (n + m)‖ + _ := by
                rw [norm_mul, norm_natCast_cpow_it hn _ (re_neg_it t), one_mul]
            _ ≤ ‖∑ m ∈ Finset.Icc 1 H', g (n + m)‖ + 4 := by linarith
        have hsq : ‖∑ m ∈ Finset.Icc 1 H', f (n + m)‖ ^ 2 ≤
            2 * ‖∑ m ∈ Finset.Icc 1 H', g (n + m)‖ ^ 2 + 32 := by
          have h1 : ‖∑ m ∈ Finset.Icc 1 H', f (n + m)‖ ^ 2 ≤
              (‖∑ m ∈ Finset.Icc 1 H', g (n + m)‖ + 4) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) htri 2
          nlinarith [sq_nonneg (‖∑ m ∈ Finset.Icc 1 H', g (n + m)‖ - 4)]
        have hdiv := div_le_div_of_nonneg_right hsq (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (1 + 1 / Real.log X))
        calc ‖∑ m ∈ Finset.Icc 1 H', f (n + m)‖ ^ 2 / (n : ℝ) ^ (1 + 1 / Real.log X)
            ≤ (2 * ‖∑ m ∈ Finset.Icc 1 H', g (n + m)‖ ^ 2 + 32) /
                (n : ℝ) ^ (1 + 1 / Real.log X) := hdiv
          _ = 2 * (‖∑ m ∈ Finset.Icc 1 H', g (n + m)‖ ^ 2 / (n : ℝ) ^ (1 + 1 / Real.log X)) +
                32 * (1 / (n : ℝ) ^ (1 + 1 / Real.log X)) := by ring
  -- Summability of each part of a
  have hs_f := Wsum_summable hf_norm hX1 H'
  have hs_g := Wsum_summable (fun n hn => le_of_eq (hgunit n hn)) hX1 H'
  have hs_w := summable_logWeight hX1
  have hs_fin : Summable (fun n : ℕ =>
      if n ≤ N₀ then 4 * (H : ℝ) ^ 2 / (n : ℝ) ^ (1 + 1 / Real.log X) else 0) :=
    summable_of_ne_finset_zero (s := Finset.range (N₀ + 1)) fun n hn =>
      if_neg (by simp only [Finset.mem_range, not_lt] at hn; omega)
  have hs_a : Summable a := hs_fin.add ((hs_g.mul_left 2).add (hs_w.mul_left 32))
  -- Sum the inequality
  have htsum_le : Wsum f X H' ≤ ∑' n : ℕ, a n := tsum_le_tsum hpoint hs_f hs_a
  have htsum_a : ∑' n : ℕ, a n =
      (∑' n : ℕ, if n ≤ N₀ then 4 * (H : ℝ) ^ 2 / (n : ℝ) ^ (1 + 1 / Real.log X) else 0) +
      (2 * Wsum g X H' + 32 * ∑' n : ℕ, 1 / (n : ℝ) ^ (1 + 1 / Real.log X)) := by
    dsimp only [a, Wsum]
    rw [tsum_add hs_fin ((hs_g.mul_left 2).add (hs_w.mul_left 32)),
      tsum_add (hs_g.mul_left 2) (hs_w.mul_left 32), tsum_mul_left, tsum_mul_left]
  -- Bound the small-n sum by 12 * log X
  have hsmall_le : (∑' n : ℕ, if n ≤ N₀ then 4 * (H : ℝ) ^ 2 / (n : ℝ) ^ (1 + 1 / Real.log X) else 0) ≤
      12 * Real.log X := by
    rw [tsum_eq_sum (s := Finset.Icc 1 N₀)]
    · calc ∑ n ∈ Finset.Icc 1 N₀,
              (if n ≤ N₀ then 4 * (H : ℝ) ^ 2 / (n : ℝ) ^ (1 + 1 / Real.log X) else 0)
          = ∑ n ∈ Finset.Icc 1 N₀, 4 * (H : ℝ) ^ 2 / (n : ℝ) ^ (1 + 1 / Real.log X) := by
              refine Finset.sum_congr rfl fun n hn => if_pos (Finset.mem_Icc.mp hn).2
        _ ≤ ∑ n ∈ Finset.Icc 1 N₀, 4 * (H : ℝ) ^ 2 * ((1 : ℝ) / (n : ℝ)) := by
              refine Finset.sum_le_sum fun n hn => ?_
              have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
              have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
              have hpow : (n : ℝ) ≤ (n : ℝ) ^ (1 + 1 / Real.log X) := by
                calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
                  _ ≤ (n : ℝ) ^ (1 + 1 / Real.log X) :=
                      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith [div_pos zero_lt_one hlog_pos])
              rw [mul_one_div]
              exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
        _ = 4 * (H : ℝ) ^ 2 * ∑ n ∈ Finset.Icc 1 N₀, (1 : ℝ) / (n : ℝ) := by
              rw [← Finset.mul_sum]
        _ ≤ 4 * (H : ℝ) ^ 2 * (1 + Real.log (N₀ : ℝ)) :=
              mul_le_mul_of_nonneg_left (harmonic_sum_le_one_add_log hN₀_ge1) (by positivity)
        _ ≤ 4 * (H : ℝ) ^ 2 * (1 + 2 * δ * Real.log X) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hN₀_le : (N₀ : ℝ) ≤ X ^ (2 * δ) := Nat.floor_le (by positivity)
              have hlogN₀ : Real.log (N₀ : ℝ) ≤ 2 * δ * Real.log X := by
                calc Real.log (N₀ : ℝ) ≤ Real.log (X ^ (2 * δ)) :=
                      Real.log_le_log (by exact_mod_cast (by omega : 0 < N₀)) hN₀_le
                  _ = 2 * δ * Real.log X := Real.log_rpow hX_pos (2 * δ)
              linarith
        _ = 4 * (H : ℝ) ^ 2 + 8 * ((H : ℝ) ^ 2 * δ) * Real.log X := by ring
        _ ≤ 4 * Real.log X + 8 * 1 * Real.log X := by
              have h1 := mul_le_mul_of_nonneg_right hδH (le_of_lt hlog_pos)
              linarith
        _ = 12 * Real.log X := by ring
    · intro n hn
      simp only [Finset.mem_Icc, not_and_or, not_le] at hn
      rcases hn with h0 | hgt
      · have : n = 0 := by omega
        subst this
        rw [Nat.cast_zero, Real.zero_rpow hexp_ne, div_zero]
        simp
      · exact if_neg (not_le.mpr hgt)
  have htail_le : ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (1 + 1 / Real.log X) ≤ 2 * Real.log X :=
    tsum_logWeight_le_two_log hX
  linarith

/-- Measurability of `ω ↦ Wsum (g ω) X H'`. -/
private theorem measurable_Wsum {Ω : Type*} [MeasurableSpace Ω] (g : Ω → ℕ → ℂ)
    (hgmeas : ∀ n : ℕ, 1 ≤ n → Measurable (fun ω => g ω n))
    (hgunit : ∀ (ω : Ω) (n : ℕ), 1 ≤ n → ‖g ω n‖ = 1)
    {X : ℝ} (hX : 1 < X) (H' : ℕ) :
    Measurable (fun ω => Wsum (g ω) X H') := by
  have hterm : ∀ n : ℕ, Measurable (fun ω =>
      ‖∑ m ∈ Finset.Icc 1 H', g ω (n + m)‖ ^ 2 / (n : ℝ) ^ (1 + 1 / Real.log X)) := by
    intro n
    have hsum : Measurable (fun ω => ∑ m ∈ Finset.Icc 1 H', g ω (n + m)) :=
      Finset.measurable_sum _ fun m hm => hgmeas (n + m) (by have := (Finset.mem_Icc.mp hm).1; omega)
    exact ((hsum.norm.pow_const 2).div_const _)
  refine measurable_of_tendsto_metrizable
    (f := fun k ω => ∑ n ∈ Finset.range k,
      ‖∑ m ∈ Finset.Icc 1 H', g ω (n + m)‖ ^ 2 / (n : ℝ) ^ (1 + 1 / Real.log X))
    (fun k => Finset.measurable_sum _ fun n _ => hterm n) ?_
  rw [tendsto_pi_nhds]
  intro ω
  exact (Wsum_summable (fun n hn => le_of_eq (hgunit ω n hn)) hX H').hasSum.tendsto_sum_nat

/-- Expectation bound `∫ ω, Wsum (g ω) X H' ∂μ ≤ 8 * C ^ 2 * Real.log X`. -/
private theorem integral_Wsum_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (g : Ω → ℕ → ℂ)
    (hgmeas : ∀ n : ℕ, 1 ≤ n → Measurable (fun ω => g ω n))
    (hgunit : ∀ (ω : Ω) (n : ℕ), 1 ≤ n → ‖g ω n‖ = 1)
    {C X : ℝ} {H' : ℕ} (hX : 3 ≤ X)
    (hL2 : ∀ n : ℕ, 1 ≤ n → ∫ ω, ‖∑ j ∈ Finset.Icc 1 n, g ω j‖ ^ 2 ∂μ ≤ C ^ 2) :
    ∫ ω, Wsum (g ω) X H' ∂μ ≤ 8 * C ^ 2 * Real.log X := by
  have hX1 : 1 < X := by linarith
  have hlog_pos : 0 < Real.log X := Real.log_pos hX1
  let term : ℕ → Ω → ℝ := fun n ω =>
    ‖∑ m ∈ Finset.Icc 1 H', g ω (n + m)‖ ^ 2 / (n : ℝ) ^ (1 + 1 / Real.log X)
  have hterm_meas : ∀ n : ℕ, Measurable (term n) := fun n =>
    ((Finset.measurable_sum _ fun m hm =>
      hgmeas (n + m) (by have := (Finset.mem_Icc.mp hm).1; omega)).norm.pow_const 2).div_const _
  have hterm_nonneg : ∀ n ω, 0 ≤ term n ω := fun n ω => by dsimp only [term]; positivity
  have hterm_bound : ∀ n ω, term n ω ≤ (H' : ℝ) ^ 2 / (n : ℝ) ^ (1 + 1 / Real.log X) := by
    intro n ω
    dsimp only [term]
    have hb : ‖∑ m ∈ Finset.Icc 1 H', g ω (n + m)‖ ≤ (H' : ℝ) := by
      calc ‖∑ m ∈ Finset.Icc 1 H', g ω (n + m)‖
          ≤ ∑ m ∈ Finset.Icc 1 H', ‖g ω (n + m)‖ := norm_sum_le _ _
        _ = ∑ _m ∈ Finset.Icc 1 H', (1 : ℝ) :=
            Finset.sum_congr rfl fun m hm => hgunit ω _ (by have := (Finset.mem_Icc.mp hm).1; omega)
        _ = (H' : ℝ) := by simp
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hb 2) (by positivity)
  have hlintegral_ne_top : ∑' n : ℕ, ∫⁻ ω, ‖term n ω‖ₑ ∂μ ≠ ⊤ := by
    have hle : ∀ n : ℕ, ∫⁻ ω, ‖term n ω‖ₑ ∂μ ≤
        ENNReal.ofReal ((H' : ℝ) ^ 2 / (n : ℝ) ^ (1 + 1 / Real.log X)) := by
      intro n
      calc ∫⁻ ω, ‖term n ω‖ₑ ∂μ
          ≤ ∫⁻ _ω, ENNReal.ofReal ((H' : ℝ) ^ 2 / (n : ℝ) ^ (1 + 1 / Real.log X)) ∂μ := by
            refine lintegral_mono fun ω => ?_
            rw [Real.enorm_eq_ofReal (hterm_nonneg n ω)]
            exact ENNReal.ofReal_le_ofReal (hterm_bound n ω)
        _ = ENNReal.ofReal ((H' : ℝ) ^ 2 / (n : ℝ) ^ (1 + 1 / Real.log X)) := by
            rw [lintegral_const, measure_univ, mul_one]
    have hsumm : Summable (fun n : ℕ => (H' : ℝ) ^ 2 / (n : ℝ) ^ (1 + 1 / Real.log X)) := by
      simpa only [mul_one_div] using (summable_logWeight hX1).mul_left ((H' : ℝ) ^ 2)
    refine ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum hle) ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsumm]
    exact ENNReal.ofReal_lt_top
  have hswap : ∫ ω, Wsum (g ω) X H' ∂μ = ∑' n : ℕ, ∫ ω, term n ω ∂μ :=
    integral_tsum (fun n => (hterm_meas n).aestronglyMeasurable) hlintegral_ne_top
  -- Bound each term's integral by 4 * C^2 / n^{1 + 1/log X}
  have hterm_int_le : ∀ n : ℕ,
      ∫ ω, term n ω ∂μ ≤ 4 * C ^ 2 * (1 / (n : ℝ) ^ (1 + 1 / Real.log X)) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hexp_ne : (1 + 1 / Real.log X : ℝ) ≠ 0 := by positivity
      dsimp only [term]
      rw [Nat.cast_zero, Real.zero_rpow hexp_ne]
      simp
    · dsimp only [term]
      rw [integral_div, mul_one_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hsub_eq : ∀ ω, ∑ m ∈ Finset.Icc 1 H', g ω (n + m) =
          (∑ j ∈ Finset.Icc 1 (n + H'), g ω j) - ∑ j ∈ Finset.Icc 1 n, g ω j := by
        intro ω
        have hdisj : Disjoint (Finset.Icc 1 n) (Finset.Icc (n + 1) (n + H')) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          have := (Finset.mem_Icc.mp hx1).2
          have := (Finset.mem_Icc.mp hx2).1
          omega
        have hunion : Finset.Icc 1 (n + H') =
            Finset.Icc 1 n ∪ Finset.Icc (n + 1) (n + H') := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hshift : ∑ m ∈ Finset.Icc 1 H', g ω (n + m) =
            ∑ j ∈ Finset.Icc (n + 1) (n + H'), g ω j := by
          refine Finset.sum_bij (fun m _ => n + m) ?_ ?_ ?_ ?_
          · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
          · intro m₁ _ m₂ _ h; dsimp only at h; omega
          · intro j hj
            refine ⟨j - n, ?_, ?_⟩
            · simp only [Finset.mem_Icc] at hj ⊢; omega
            · dsimp only; have := (Finset.mem_Icc.mp hj).1; omega
          · intro m _; rfl
        rw [hunion, Finset.sum_union hdisj, hshift, add_sub_cancel_left]
      have hpt : ∀ ω, ‖∑ m ∈ Finset.Icc 1 H', g ω (n + m)‖ ^ 2 ≤
          2 * ‖∑ j ∈ Finset.Icc 1 (n + H'), g ω j‖ ^ 2 +
          2 * ‖∑ j ∈ Finset.Icc 1 n, g ω j‖ ^ 2 := by
        intro ω
        rw [hsub_eq ω]
        have htri := norm_sub_le (∑ j ∈ Finset.Icc 1 (n + H'), g ω j) (∑ j ∈ Finset.Icc 1 n, g ω j)
        have h1 : ‖(∑ j ∈ Finset.Icc 1 (n + H'), g ω j) - ∑ j ∈ Finset.Icc 1 n, g ω j‖ ^ 2 ≤
            (‖∑ j ∈ Finset.Icc 1 (n + H'), g ω j‖ + ‖∑ j ∈ Finset.Icc 1 n, g ω j‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (‖∑ j ∈ Finset.Icc 1 (n + H'), g ω j‖ - ‖∑ j ∈ Finset.Icc 1 n, g ω j‖)]
      have hint_part : ∀ N : ℕ, Integrable (fun ω => ‖∑ j ∈ Finset.Icc 1 N, g ω j‖ ^ 2) μ := by
        intro N
        refine (integrable_const ((N : ℝ) ^ 2)).mono'
          ((Finset.measurable_sum _ fun j hj =>
            hgmeas j (Finset.mem_Icc.mp hj).1).norm.pow_const 2).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω => ?_)
        rw [Real.norm_of_nonneg (by positivity)]
        have hb : ‖∑ j ∈ Finset.Icc 1 N, g ω j‖ ≤ (N : ℝ) := by
          calc ‖∑ j ∈ Finset.Icc 1 N, g ω j‖
              ≤ ∑ j ∈ Finset.Icc 1 N, ‖g ω j‖ := norm_sum_le _ _
            _ = ∑ _j ∈ Finset.Icc 1 N, (1 : ℝ) :=
                Finset.sum_congr rfl fun j hj => hgunit ω j (Finset.mem_Icc.mp hj).1
            _ = (N : ℝ) := by simp
        exact pow_le_pow_left₀ (norm_nonneg _) hb 2
      have hint_lhs : Integrable (fun ω => ‖∑ m ∈ Finset.Icc 1 H', g ω (n + m)‖ ^ 2) μ := by
        refine (integrable_const ((H' : ℝ) ^ 2)).mono'
          ((Finset.measurable_sum _ fun m hm =>
            hgmeas (n + m) (by have := (Finset.mem_Icc.mp hm).1; omega)).norm.pow_const 2).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω => ?_)
        rw [Real.norm_of_nonneg (by positivity)]
        have hb : ‖∑ m ∈ Finset.Icc 1 H', g ω (n + m)‖ ≤ (H' : ℝ) := by
          calc ‖∑ m ∈ Finset.Icc 1 H', g ω (n + m)‖
              ≤ ∑ m ∈ Finset.Icc 1 H', ‖g ω (n + m)‖ := norm_sum_le _ _
            _ = ∑ _m ∈ Finset.Icc 1 H', (1 : ℝ) :=
                Finset.sum_congr rfl fun m hm => hgunit ω _ (by have := (Finset.mem_Icc.mp hm).1; omega)
            _ = (H' : ℝ) := by simp
        exact pow_le_pow_left₀ (norm_nonneg _) hb 2
      calc ∫ ω, ‖∑ m ∈ Finset.Icc 1 H', g ω (n + m)‖ ^ 2 ∂μ
          ≤ ∫ ω, (2 * ‖∑ j ∈ Finset.Icc 1 (n + H'), g ω j‖ ^ 2 +
              2 * ‖∑ j ∈ Finset.Icc 1 n, g ω j‖ ^ 2) ∂μ :=
            integral_mono hint_lhs (((hint_part (n + H')).const_mul 2).add ((hint_part n).const_mul 2)) hpt
        _ = 2 * (∫ ω, ‖∑ j ∈ Finset.Icc 1 (n + H'), g ω j‖ ^ 2 ∂μ) +
              2 * (∫ ω, ‖∑ j ∈ Finset.Icc 1 n, g ω j‖ ^ 2 ∂μ) := by
            rw [integral_add ((hint_part (n + H')).const_mul 2) ((hint_part n).const_mul 2),
              integral_mul_left, integral_mul_left]
        _ ≤ 2 * C ^ 2 + 2 * C ^ 2 := by
            have h1 := hL2 (n + H') (by omega)
            have h2 := hL2 n hn
            linarith
        _ = 4 * C ^ 2 := by ring
  have hs_rhs : Summable (fun n : ℕ => 4 * C ^ 2 * (1 / (n : ℝ) ^ (1 + 1 / Real.log X))) :=
    (summable_logWeight hX1).mul_left (4 * C ^ 2)
  have hs_lhs : Summable (fun n : ℕ => ∫ ω, term n ω ∂μ) :=
    Summable.of_nonneg_of_le (fun n => integral_nonneg (hterm_nonneg n)) hterm_int_le hs_rhs
  rw [hswap]
  calc ∑' n : ℕ, ∫ ω, term n ω ∂μ
      ≤ ∑' n : ℕ, 4 * C ^ 2 * (1 / (n : ℝ) ^ (1 + 1 / Real.log X)) :=
        tsum_le_tsum hterm_int_le hs_lhs hs_rhs
    _ = 4 * C ^ 2 * ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (1 + 1 / Real.log X) := tsum_mul_left
    _ ≤ 4 * C ^ 2 * (2 * Real.log X) :=
        mul_le_mul_of_nonneg_left (tsum_logWeight_le_two_log hX) (by positivity)
    _ = 8 * C ^ 2 * Real.log X := by ring

/-- Uniform weighted second moment: the event `E` is chosen before `q`, `χ`, `t`. -/
theorem weighted_moment_uniform.{u} : WeightedMomentUniform.{u} := by
  intro Ω _ μ _ g hgmeas hgunit hgcm A C X δ ε H hA hC hX hδ hδ2 hε hε2 hH hδH hHA hXH hL2
  have hX1 : 1 < X := by linarith
  have hlog_pos : 0 < Real.log X := Real.log_pos hX1
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  -- Define the q,χ,t-independent random variable F
  let F : Ω → ℝ := fun ω =>
    (1 / (H : ℝ)) * ∑ H' ∈ Finset.Icc (H + 1) (2 * H), Wsum (g ω) X H'
  have hF_meas : Measurable F :=
    (Finset.measurable_sum _ fun H' _ => measurable_Wsum g hgmeas hgunit hX1 H').const_mul _
  have hF_nonneg : ∀ ω, 0 ≤ F ω := fun ω =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun H' _ => Wsum_nonneg _ _ _)
  have hW_int : ∀ H' : ℕ, Integrable (fun ω => Wsum (g ω) X H') μ := by
    intro H'
    let M : ℝ := (H' : ℝ) ^ 2 * ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (1 + 1 / Real.log X)
    refine (integrable_const M).mono'
      (measurable_Wsum g hgmeas hgunit hX1 H').aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (Wsum_nonneg _ _ _)]
    have hpt : ∀ n : ℕ, ‖∑ m ∈ Finset.Icc 1 H', g ω (n + m)‖ ^ 2 / (n : ℝ) ^ (1 + 1 / Real.log X) ≤
        (H' : ℝ) ^ 2 * (1 / (n : ℝ) ^ (1 + 1 / Real.log X)) := by
      intro n
      have hb : ‖∑ m ∈ Finset.Icc 1 H', g ω (n + m)‖ ≤ (H' : ℝ) := by
        calc ‖∑ m ∈ Finset.Icc 1 H', g ω (n + m)‖
            ≤ ∑ m ∈ Finset.Icc 1 H', ‖g ω (n + m)‖ := norm_sum_le _ _
          _ = ∑ _m ∈ Finset.Icc 1 H', (1 : ℝ) :=
              Finset.sum_congr rfl fun m hm => hgunit ω _ (by have := (Finset.mem_Icc.mp hm).1; omega)
          _ = (H' : ℝ) := by simp
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hb 2) (by positivity)
    calc Wsum (g ω) X H'
        ≤ ∑' n : ℕ, (H' : ℝ) ^ 2 * (1 / (n : ℝ) ^ (1 + 1 / Real.log X)) :=
          tsum_le_tsum hpt (Wsum_summable (fun n hn => le_of_eq (hgunit ω n hn)) hX1 H')
            ((summable_logWeight hX1).mul_left ((H' : ℝ) ^ 2))
      _ = M := tsum_mul_left
  have hF_int : Integrable F μ :=
    (integrable_finset_sum _ fun H' _ => hW_int H').const_mul _
  have hcard : ((Finset.Icc (H + 1) (2 * H)).card : ℝ) = (H : ℝ) := by
    rw [Nat.card_Icc]; exact_mod_cast (by omega : 2 * H + 1 - (H + 1) = H)
  have hF_exp : ∫ ω, F ω ∂μ ≤ 8 * C ^ 2 * Real.log X := by
    dsimp only [F]
    rw [integral_mul_left, integral_finset_sum _ fun H' _ => hW_int H']
    calc (1 / (H : ℝ)) * ∑ H' ∈ Finset.Icc (H + 1) (2 * H), ∫ ω, Wsum (g ω) X H' ∂μ
        ≤ (1 / (H : ℝ)) * ∑ _H' ∈ Finset.Icc (H + 1) (2 * H), (8 * C ^ 2 * Real.log X) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun H' _ => integral_Wsum_le μ g hgmeas hgunit hX hL2) (by positivity)
      _ = (1 / (H : ℝ)) * ((Finset.Icc (H + 1) (2 * H)).card * (8 * C ^ 2 * Real.log X)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = 8 * C ^ 2 * Real.log X := by
          rw [hcard]; field_simp [ne_of_gt hH_pos]
  -- Extract measurable null superset N containing {ω | ¬ IsCompletelyMultiplicative (g ω)}
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hgcm
  let thresh : ℝ := ((16 * C ^ 2) / ε) * Real.log X
  have hthresh_pos : 0 < thresh := by dsimp only [thresh]; positivity
  let E : Set Ω := {ω | F ω ≤ thresh} \ N
  have hE_meas : MeasurableSet E :=
    (measurableSet_le hF_meas measurable_const).diff hN_meas
  have hEc_sub : Eᶜ ⊆ {ω | thresh ≤ F ω} ∪ N := by
    intro ω hω
    simp only [E, Set.mem_compl_iff, Set.mem_diff, Set.mem_setOf_eq, not_and,
      not_not] at hω
    by_cases hle : F ω ≤ thresh
    · exact Or.inr (hω hle)
    · exact Or.inl (le_of_not_ge hle)
  have hmarkov : μ {ω | thresh ≤ F ω} ≤ ENNReal.ofReal ε := by
    have hm := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hF_nonneg) hF_int thresh
    have hreal : (μ {ω | thresh ≤ F ω}).toReal ≤ ε := by
      have h1 : thresh * (μ {ω | thresh ≤ F ω}).toReal ≤ 8 * C ^ 2 * Real.log X :=
        le_trans hm hF_exp
      have h2 : thresh * (μ {ω | thresh ≤ F ω}).toReal ≤ thresh * ε := by
        dsimp only [thresh] at h1 ⊢
        have heq : ((16 * C ^ 2) / ε) * Real.log X * ε = 16 * C ^ 2 * Real.log X := by
          field_simp [ne_of_gt hε]
        rw [heq]
        have : 0 ≤ 8 * C ^ 2 * Real.log X := by positivity
        linarith
      exact le_of_mul_le_mul_left h2 hthresh_pos
    calc μ {ω | thresh ≤ F ω}
        = ENNReal.ofReal (μ {ω | thresh ≤ F ω}).toReal :=
          (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
      _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hreal
  have hE_compl : μ Eᶜ ≤ ENNReal.ofReal ε := by
    calc μ Eᶜ ≤ μ ({ω | thresh ≤ F ω} ∪ N) := measure_mono hEc_sub
      _ ≤ μ {ω | thresh ≤ F ω} + μ N := measure_union_le _ _
      _ = μ {ω | thresh ≤ F ω} := by rw [hN_zero, add_zero]
      _ ≤ ENNReal.ofReal ε := hmarkov
  refine ⟨E, hE_meas, hE_compl, ?_⟩
  intro ω hω q _ χ t ht
  have hF_le : F ω ≤ thresh := hω.1
  have hcm : IsCompletelyMultiplicative (g ω) := by
    by_contra hncm
    exact hω.2 (hN_sub hncm)
  have havg_le : (1 / (H : ℝ)) * ∑ H' ∈ Finset.Icc (H + 1) (2 * H),
        Wsum (fun n => tildeChi (g ω) χ t n * hFac (g ω) χ t n) X H' ≤
      2 * F ω + 76 * Real.log X := by
    have hsum : ∑ H' ∈ Finset.Icc (H + 1) (2 * H),
          Wsum (fun n => tildeChi (g ω) χ t n * hFac (g ω) χ t n) X H' ≤
        ∑ H' ∈ Finset.Icc (H + 1) (2 * H), (2 * Wsum (g ω) X H' + 76 * Real.log X) :=
      Finset.sum_le_sum fun H' hH' =>
        Wsum_tilde_hFac_le hcm (hgunit ω) χ t hA hX hδ hδH hHA hXH ht (Finset.mem_Icc.mp hH').2
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hcard] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (H : ℝ))
    have heq : (1 / (H : ℝ)) * (2 * (∑ H' ∈ Finset.Icc (H + 1) (2 * H), Wsum (g ω) X H') +
        (H : ℝ) * (76 * Real.log X)) = 2 * F ω + 76 * Real.log X := by
      dsimp only [F]
      field_simp [ne_of_gt hH_pos]
      ring
    linarith
  have h96 : 76 * Real.log X ≤ (96 / ε) * Real.log X := by
    have h1 : (76 : ℝ) ≤ 96 / ε := by
      rw [le_div_iff₀ hε]
      nlinarith
    exact mul_le_mul_of_nonneg_right h1 (le_of_lt hlog_pos)
  have hcomb : 2 * F ω + 76 * Real.log X ≤ ((32 * C ^ 2 + 96) / ε) * Real.log X := by
    have h2F : 2 * F ω ≤ (32 * C ^ 2 / ε) * Real.log X := by
      have h1 := mul_le_mul_of_nonneg_left hF_le (by norm_num : (0 : ℝ) ≤ 2)
      dsimp only [thresh] at h1
      have h2 : 2 * (16 * C ^ 2 / ε * Real.log X) = 32 * C ^ 2 / ε * Real.log X := by ring
      linarith
    have hadd : (32 * C ^ 2 / ε) * Real.log X + (96 / ε) * Real.log X =
        ((32 * C ^ 2 + 96) / ε) * Real.log X := by ring
    linarith
  exact le_trans havg_le hcomb

/-- Weighted second moment (target M04C signature), derived from `weighted_moment_uniform`. -/
theorem weighted_moment.{u} {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (g : Ω → ℕ → ℂ)
    (hgmeas : ∀ n : ℕ, 1 ≤ n → Measurable (fun ω => g ω n))
    (hgunit : ∀ (ω : Ω) (n : ℕ), 1 ≤ n → ‖g ω n‖ = 1)
    (hgcm : ∀ᵐ ω ∂μ, IsCompletelyMultiplicative (g ω))
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ)
    {A C X δ ε : ℝ} {H : ℕ}
    (hA : 0 ≤ A) (hC : 0 < C) (hX : 3 ≤ X) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (hε : 0 < ε) (hε2 : ε < 1) (hH : 1 ≤ H)
    (hδH : (H : ℝ) ^ 2 * δ ≤ 1) (hHA : (H : ℝ) ^ 2 * A ≤ X ^ δ)
    (hXH : (H : ℝ) ^ 2 ≤ Real.log X)
    (ht : |t| ≤ A * X ^ δ)
    (hL2 : ∀ n : ℕ, 1 ≤ n → ∫ ω, ‖∑ j ∈ Finset.Icc 1 n, g ω j‖ ^ 2 ∂μ ≤ C ^ 2) :
    ∃ E : Set Ω, MeasurableSet E ∧ μ Eᶜ ≤ ENNReal.ofReal ε ∧
      ∀ ω ∈ E,
        (1 / (H : ℝ)) * ∑ H' ∈ Finset.Icc (H + 1) (2 * H),
            Wsum (fun n => tildeChi (g ω) χ t n * hFac (g ω) χ t n) X H'
          ≤ ((32 * C ^ 2 + 96) / ε) * Real.log X :=
  weighted_moment_of_uniform weighted_moment_uniform μ g hgmeas hgunit hgcm χ t
    hA hC hX hδ hδ2 hε hε2 hH hδH hHA hXH ht hL2

end ErdosDiscrepancy.Impl.BorweinChoiCoons
