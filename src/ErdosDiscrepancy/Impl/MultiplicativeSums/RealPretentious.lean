import Mathlib
import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Impl.BorweinChoiCoons.Basic
import ErdosDiscrepancy.Impl.BorweinChoiCoons.PrimeSums
import ErdosDiscrepancy.Impl.BorweinChoiCoons.Equidistribution.Lemmas
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound.HalaszBound
import SelbergSieve.Impl.GreenTao.ChenCount.SiftedLower.BFI.BombieriVinogradov.ZeroFreeRegion.DirichletGrowth
import ErdosDiscrepancy.Impl.MultiplicativeSums.Basic

/-!
# Section 5, Step 1: Real pretentiousness from Van der Corput (`M05`)

Derives from `MultiplicativeVanDerCorputStatement` that any multiplicative `f : ℕ → {-1, +1}`
with bounded partial sums is pretentious to a fixed primitive real Dirichlet character `χ`
at archimedean frequency `t = 0`:
`Summable (fun p => if p.Prime then (1 - (f p : ℝ) * (χ (p : ZMod q)).re) / (p : ℝ) else 0)`.
-/

noncomputable section

open scoped BigOperators Classical
open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Impl.BorweinChoiCoons

namespace ErdosDiscrepancy.Impl.MultiplicativeSums

private lemma complex_re_le_norm (z : ℂ) : z.re ≤ ‖z‖ := by
  rw [Complex.norm_eq_abs]
  exact (le_abs_self _).trans (Complex.abs_re_le_abs z)

/-! ### Conjugation and squaring of Dirichlet characters -/

private lemma dirichlet_inv_apply_eq_conj {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (a : ZMod q) : χ⁻¹ a = starRingEnd ℂ (χ a) := by
  by_cases hu : IsUnit a
  · have hmul : χ a * χ⁻¹ a = 1 := by
      rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply hu]
    have hnorm : ‖χ a‖ = 1 := by
      have hpow : χ a ^ Fintype.card (ZMod q)ˣ = 1 := by
        rw [← map_pow]
        have hu1 : a ^ Fintype.card (ZMod q)ˣ = 1 := by
          obtain ⟨u, rfl⟩ := hu
          rw [← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one]
        rw [hu1, map_one]
      have h1 : ‖χ a‖ ^ Fintype.card (ZMod q)ˣ = 1 := by
        rw [← norm_pow, hpow, norm_one]
      have hpos : 0 < Fintype.card (ZMod q)ˣ := Fintype.card_pos
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hpos.ne').mp h1
    have hne : χ a ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hnorm; norm_num at hnorm
    have hconj : χ a * starRingEnd ℂ (χ a) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_abs, ← Complex.norm_eq_abs, hnorm]
      simp
    exact mul_left_cancel₀ hne (hmul.trans hconj.symm)
  · rw [MulChar.map_nonunit _ hu, MulChar.map_nonunit _ hu, map_zero]

private lemma pretentiousDist_inv_neg_eq_of_real (f : ℕ → ℤ) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (t X : ℝ) :
    pretentiousDist (fun n => (f n : ℂ)) χ⁻¹ (-t) X =
      pretentiousDist (fun n => (f n : ℂ)) χ t X := by
  unfold pretentiousDist
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpp : p.Prime := (Finset.mem_filter.mp hp).2
  congr 1; congr 1
  rw [← Complex.conj_re]
  congr 1
  dsimp only
  rw [map_mul, map_mul, map_intCast, dirichlet_inv_apply_eq_conj,
    starRingEnd_self_apply]
  congr 1
  rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hpp.ne_zero),
    Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hpp.ne_zero),
    ← Complex.exp_conj]
  congr 1
  rw [map_mul, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
  have hlog : starRingEnd ℂ (Complex.log (p : ℂ)) = Complex.log (p : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg p), Complex.conj_ofReal]
  rw [hlog]
  push_cast
  ring

private lemma pret1_sq_le_of_real_pretentious {f : ℕ → ℤ}
    (hfpm : ∀ n : ℕ, 1 ≤ n → f n = -1 ∨ f n = 1)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t X A : ℝ)
    (hdist : pretentiousDist (fun n => (f n : ℂ)) χ t X ≤ A) :
    pret1 (fun p => (χ ^ 2) (p : ZMod q) * (p : ℂ) ^ (-((-2 * t : ℝ) : ℂ) * Complex.I)) X ≤
      4 * A := by
  let g : ℕ → ℂ := fun n => (f n : ℂ)
  have hgunit : ∀ n : ℕ, 1 ≤ n → ‖g n‖ = 1 := by
    intro n hn
    rcases hfpm n hn with h | h <;> simp [g, h]
  let f₁ : ℕ → ℂ := fun p => g p * starRingEnd ℂ (χ (p : ZMod q)) * (p : ℂ) ^ (-(t : ℂ) * Complex.I)
  let f₂ : ℕ → ℂ := fun p =>
    g p * starRingEnd ℂ (χ⁻¹ (p : ZMod q)) * (p : ℂ) ^ (-((-t : ℝ) : ℂ) * Complex.I)
  have hf₁ : ∀ p ∈ primesTo X, ‖f₁ p‖ ≤ 1 := by
    intro p hp
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2
    dsimp only [f₁]
    rw [norm_mul, norm_mul, hgunit p hpp.one_le, RCLike.norm_conj,
      norm_natCast_cpow_it hpp.pos _ (re_neg_it t), one_mul, mul_one]
    by_cases h : p ∣ q
    · rw [chi_prime_of_dvd χ hpp h, norm_zero]; norm_num
    · rw [norm_chi_prime χ hpp h]
  have hf₂ : ∀ p ∈ primesTo X, ‖f₂ p‖ ≤ 1 := by
    intro p hp
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2
    dsimp only [f₂]
    rw [norm_mul, norm_mul, hgunit p hpp.one_le, RCLike.norm_conj,
      norm_natCast_cpow_it hpp.pos _ (re_neg_it (-t)), one_mul, mul_one]
    by_cases h : p ∣ q
    · rw [chi_prime_of_dvd χ⁻¹ hpp h, norm_zero]; norm_num
    · rw [norm_chi_prime χ⁻¹ hpp h]
  have htri := pretentious_triangle hf₁ hf₂
  have hp1 : pret1 f₁ X = pretentiousDist g χ t X := rfl
  have hp2 : pret1 f₂ X = pretentiousDist g χ⁻¹ (-t) X := rfl
  rw [hp1, hp2, pretentiousDist_inv_neg_eq_of_real] at htri
  have heq : pret1 (fun p => (χ ^ 2) (p : ZMod q) * (p : ℂ) ^ (-((-2 * t : ℝ) : ℂ) * Complex.I)) X =
      pret1 (fun p => f₁ p * starRingEnd ℂ (f₂ p)) X := by
    unfold pret1
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2
    congr 1; congr 1
    rw [← Complex.conj_re (f₁ p * starRingEnd ℂ (f₂ p))]
    congr 1
    dsimp only [f₁, f₂]
    have hgp : g p * starRingEnd ℂ (g p) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_abs, ← Complex.norm_eq_abs, hgunit p hpp.one_le]
      simp
    have hcpow : starRingEnd ℂ ((p : ℂ) ^ (-(t : ℂ) * Complex.I) *
        starRingEnd ℂ ((p : ℂ) ^ (-((-t : ℝ) : ℂ) * Complex.I))) =
        (p : ℂ) ^ (-((-2 * t : ℝ) : ℂ) * Complex.I) := by
      rw [map_mul, starRingEnd_self_apply,
        Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hpp.ne_zero),
        Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hpp.ne_zero),
        Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hpp.ne_zero),
        ← Complex.exp_conj, ← Complex.exp_add]
      congr 1
      have hlog : starRingEnd ℂ (Complex.log (p : ℂ)) = Complex.log (p : ℂ) := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg p), Complex.conj_ofReal]
      rw [map_mul, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, hlog]
      push_cast
      ring
    have hchi : starRingEnd ℂ (starRingEnd ℂ (χ (p : ZMod q)) *
        starRingEnd ℂ (starRingEnd ℂ (χ⁻¹ (p : ZMod q)))) = (χ ^ 2) (p : ZMod q) := by
      rw [map_mul, starRingEnd_self_apply, starRingEnd_self_apply, dirichlet_inv_apply_eq_conj,
        starRingEnd_self_apply, sq, MulChar.mul_apply]
    calc (χ ^ 2) (p : ZMod q) * (p : ℂ) ^ (-((-2 * t : ℝ) : ℂ) * Complex.I)
        = starRingEnd ℂ (starRingEnd ℂ (χ (p : ZMod q)) *
            starRingEnd ℂ (starRingEnd ℂ (χ⁻¹ (p : ZMod q)))) *
          starRingEnd ℂ ((p : ℂ) ^ (-(t : ℂ) * Complex.I) *
            starRingEnd ℂ ((p : ℂ) ^ (-((-t : ℝ) : ℂ) * Complex.I))) := by rw [hchi, hcpow]
      _ = starRingEnd ℂ (g p * starRingEnd ℂ (g p)) *
          starRingEnd ℂ (starRingEnd ℂ (χ (p : ZMod q)) *
            starRingEnd ℂ (starRingEnd ℂ (χ⁻¹ (p : ZMod q)))) *
          starRingEnd ℂ ((p : ℂ) ^ (-(t : ℂ) * Complex.I) *
            starRingEnd ℂ ((p : ℂ) ^ (-((-t : ℝ) : ℂ) * Complex.I))) := by
          rw [hgp, map_one, one_mul]
      _ = starRingEnd ℂ ((g p * starRingEnd ℂ (χ (p : ZMod q)) * (p : ℂ) ^ (-(t : ℂ) * Complex.I)) *
            starRingEnd ℂ (g p * starRingEnd ℂ (χ⁻¹ (p : ZMod q)) *
              (p : ℂ) ^ (-((-t : ℝ) : ℂ) * Complex.I))) := by
          simp only [map_mul]
          ring
  rw [heq]
  linarith

/-! ### Constant bound on `|τ|` via `prime_sum_lower` with `Z = |τ|` -/

private lemma abs_tau_le_const (q : ℕ) [NeZero q] (A : ℝ) (hA : 1 ≤ A) :
    ∃ T₀ : ℝ, 3 ≤ T₀ ∧ ∀ (X : ℝ), 2 * A ≤ X →
      ∀ (ψ : DirichletCharacter ℂ q) (τ : ℝ),
        |τ| ≤ 2 * A * X →
        pret1 (fun p => ψ (p : ZMod q) * (p : ℂ) ^ (-(τ : ℂ) * Complex.I)) X ≤ 4 * A →
        |τ| ≤ T₀ := by
  obtain ⟨c, X₀, hc, hX₀, hprime⟩ :=
    prime_sum_lower q (δ := 1 / 2) (ε := 1 / 6) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  let T₀ : ℝ := max (max 3 X₀) (Real.exp (Real.exp ((4 * A + 1) / c)))
  refine ⟨T₀, le_trans (le_max_left 3 X₀) (le_max_left _ _), ?_⟩
  intro X hX ψ τ hτ_hi hpret
  by_contra hcontra
  push_neg at hcontra
  let Z : ℝ := |τ|
  have hZ3 : 3 ≤ Z := le_trans (le_trans (le_max_left 3 X₀) (le_max_left _ _)) hcontra.le
  have hZ_X0 : X₀ ≤ Z := le_trans (le_trans (le_max_right 3 X₀) (le_max_left _ _)) hcontra.le
  have hZ_exp : Real.exp (Real.exp ((4 * A + 1) / c)) ≤ Z :=
    le_trans (le_max_right _ _) hcontra.le
  have hZ_lo : Z ^ ((1 : ℝ) / 2) ≤ |τ| := by
    calc Z ^ ((1 : ℝ) / 2) ≤ Z ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = |τ| := Real.rpow_one Z
  have hZ_le_X : Z ^ ((1 : ℝ) / 2) ≤ X := by
    have hX_pos : 0 < X := by linarith
    have h1 : Z ≤ X * X := by
      show |τ| ≤ X * X
      nlinarith
    calc Z ^ ((1 : ℝ) / 2) ≤ (X * X) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow (by linarith) h1 (by norm_num)
      _ = (X ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
          rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, sq]
      _ = X ^ (2 * ((1 : ℝ) / 2)) := by rw [← Real.rpow_mul hX_pos.le]
      _ = X := by norm_num
  let S : Finset ℕ :=
    (Finset.Ioc ⌊Real.exp ((Real.log Z) ^ ((2 : ℝ) / 3 + 1 / 6))⌋₊ ⌊Z ^ ((1 : ℝ) / 2)⌋₊).filter
      Nat.Prime
  have hlower : c * Real.log (Real.log Z) ≤
      ∑ p ∈ S, (1 - (ψ p * (p : ℂ) ^ (-(τ : ℂ) * Complex.I)).re) / (p : ℝ) :=
    hprime Z hZ_X0 ψ τ hZ_lo le_rfl
  have hS_sub : S ⊆ primesTo X := by
    intro p hp
    obtain ⟨hIoc, hpp⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.two_le, ?_⟩, hpp⟩
    exact le_trans (Finset.mem_Ioc.mp hIoc).2 (Nat.floor_mono hZ_le_X)
  have hnn : ∀ p ∈ primesTo X,
      0 ≤ (1 - (ψ (p : ZMod q) * (p : ℂ) ^ (-(τ : ℂ) * Complex.I)).re) / (p : ℝ) := by
    intro p hp
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2
    have hnorm : ‖ψ (p : ZMod q) * (p : ℂ) ^ (-(τ : ℂ) * Complex.I)‖ ≤ 1 := by
      rw [norm_mul, norm_natCast_cpow_it hpp.pos _ (re_neg_it τ), mul_one]
      by_cases h : p ∣ q
      · rw [chi_prime_of_dvd ψ hpp h, norm_zero]; norm_num
      · rw [norm_chi_prime ψ hpp h]
    have hre : (ψ (p : ZMod q) * (p : ℂ) ^ (-(τ : ℂ) * Complex.I)).re ≤ 1 :=
      le_trans (complex_re_le_norm _) hnorm
    exact div_nonneg (by linarith) (Nat.cast_nonneg p)
  have hsum_le : ∑ p ∈ S, (1 - (ψ (p : ZMod q) * (p : ℂ) ^ (-(τ : ℂ) * Complex.I)).re) / (p : ℝ) ≤
      4 * A :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun p hp _ => hnn p hp) hpret
  have hlogZ : Real.exp ((4 * A + 1) / c) ≤ Real.log Z := by
    rw [← Real.log_exp (Real.exp ((4 * A + 1) / c))]
    exact Real.log_le_log (Real.exp_pos _) hZ_exp
  have hloglogZ : (4 * A + 1) / c ≤ Real.log (Real.log Z) := by
    rw [← Real.log_exp ((4 * A + 1) / c)]
    exact Real.log_le_log (Real.exp_pos _) hlogZ
  have h4A_lt : 4 * A < c * Real.log (Real.log Z) := by
    have h1 : 4 * A + 1 ≤ c * Real.log (Real.log Z) := by
      have := mul_le_mul_of_nonneg_left hloglogZ hc.le
      rwa [mul_div_cancel₀ _ hc.ne'] at this
    linarith
  linarith

/-! ### Euler product lower bound at `σ = 1 + 1 / log X` -/

private lemma euler_product_lower_of_pret1 {h : ℕ → ℂ} (hh : IsCompletelyMultiplicative h)
    (hb : ∀ n : ℕ, 1 ≤ n → ‖h n‖ ≤ 1) {X : ℝ} (hX : 3 ≤ X) :
    Real.exp (-12 - pret1 h X) * Real.log X ≤
      ‖∑' n : ℕ, h n / (((n : ℝ) ^ (1 + 1 / Real.log X) : ℝ) : ℂ)‖ := by
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  set σ : ℝ := 1 + 1 / Real.log X
  have hσ : 1 < σ := by dsimp [σ]; linarith [div_pos one_pos hlogX_pos]
  have hσ0 : σ ≠ 0 := by linarith
  have hexp := Equi.exp_logSum hh hb hσ0 hσ
  have hnorm_eq : ‖∑' n : ℕ, h n / (((n : ℝ) ^ σ : ℝ) : ℂ)‖ =
      Real.exp (Equi.logSum h hh hσ0).re := by
    rw [← hexp, Complex.norm_eq_abs, Complex.abs_exp]
  rw [hnorm_eq]
  have hlogSum_sub := Equi.norm_logSum_sub_le hh hb hσ0 hσ
  have hre_sub : |(Equi.logSum h hh hσ0).re -
      (∑' p : Nat.Primes, Equi.term h hh hσ0 p).re| ≤ 3 := by
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_abs _).trans ((Complex.norm_eq_abs _).symm.le.trans hlogSum_sub)
  have hterm_re : (∑' p : Nat.Primes, Equi.term h hh hσ0 p).re =
      ∑' p : Nat.Primes, (h p).re * Equi.w σ p := by
    rw [Complex.re_tsum (Equi.summable_term_prime hh hb hσ0 hσ)]
    refine tsum_congr fun p => ?_
    rw [Equi.term_apply, Equi.w, div_eq_mul_inv, ← Complex.ofReal_inv,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hP_diff : Equi.P σ - ∑' p : Nat.Primes, (h p).re * Equi.w σ p =
      ∑' p : Nat.Primes, (1 - (h p).re) * Equi.w σ p := by
    have hs1 := Equi.summable_w hσ
    have hs2 : Summable (fun p : Nat.Primes => (h p).re * Equi.w σ p) := by
      refine Summable.of_norm_bounded _ hs1 fun p => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Equi.w_nonneg σ p)]
      have hre : |(h p).re| ≤ 1 :=
        (Complex.abs_re_le_abs _).trans ((Complex.norm_eq_abs _).symm.le.trans (hb p p.2.one_le))
      nlinarith [Equi.w_nonneg σ p]
    rw [Equi.P, ← tsum_sub hs1 hs2]
    refine tsum_congr fun p => ?_; ring
  have hdiff_le : ∑' p : Nat.Primes, (1 - (h p).re) * Equi.w σ p ≤ pret1 h X + 6 := by
    have hnn : ∀ p : Nat.Primes, 0 ≤ (1 - (h p).re) * Equi.w σ p := by
      intro p
      have hre : (h p).re ≤ 1 := (complex_re_le_norm _).trans (hb p p.2.one_le)
      exact mul_nonneg (by linarith) (Equi.w_nonneg σ p)
    have hle_two : ∀ p : Nat.Primes, (1 - (h p).re) * Equi.w σ p ≤ 2 * Equi.w σ p := by
      intro p
      have hre : |(h p).re| ≤ 1 :=
        (Complex.abs_re_le_abs _).trans ((Complex.norm_eq_abs _).symm.le.trans (hb p p.2.one_le))
      have hge : -1 ≤ (h p).re := (abs_le.mp hre).1
      nlinarith [Equi.w_nonneg σ p]
    have hsplit : ∀ p : Nat.Primes, (1 - (h p).re) * Equi.w σ p =
        (if ((p : ℕ) : ℝ) ≤ X then (1 - (h p).re) * Equi.w σ p else 0) +
        (if X < ((p : ℕ) : ℝ) then (1 - (h p).re) * Equi.w σ p else 0) := by
      intro p
      by_cases hle : ((p : ℕ) : ℝ) ≤ X
      · simp [hle, not_lt.mpr hle]
      · simp [hle, lt_of_not_ge hle]
    have hs_all : Summable (fun p : Nat.Primes => (1 - (h p).re) * Equi.w σ p) :=
      Summable.of_nonneg_of_le hnn hle_two ((Equi.summable_w hσ).mul_left 2)
    have hs_lo : Summable (fun p : Nat.Primes =>
        if ((p : ℕ) : ℝ) ≤ X then (1 - (h p).re) * Equi.w σ p else 0) :=
      Summable.of_nonneg_of_le (fun p => by split_ifs <;> [exact hnn p; exact le_rfl])
        (fun p => by split_ifs <;> [exact le_rfl; exact hnn p]) hs_all
    have hs_hi : Summable (fun p : Nat.Primes =>
        if X < ((p : ℕ) : ℝ) then (1 - (h p).re) * Equi.w σ p else 0) :=
      Summable.of_nonneg_of_le (fun p => by split_ifs <;> [exact hnn p; exact le_rfl])
        (fun p => by split_ifs <;> [exact le_rfl; exact hnn p]) hs_all
    rw [tsum_congr hsplit, tsum_add hs_lo hs_hi]
    have hhi_le : (∑' p : Nat.Primes,
        if X < ((p : ℕ) : ℝ) then (1 - (h p).re) * Equi.w σ p else 0) ≤ 6 := by
      have hs_tail : Summable (fun p : Nat.Primes =>
          if X < ((p : ℕ) : ℝ) then Equi.w σ p else 0) :=
        Summable.of_nonneg_of_le (fun p => by split_ifs <;> [exact Equi.w_nonneg σ p; exact le_rfl])
          (fun p => by split_ifs <;> [exact le_rfl; exact Equi.w_nonneg σ p]) (Equi.summable_w hσ)
      have h1 : (∑' p : Nat.Primes,
          if X < ((p : ℕ) : ℝ) then (1 - (h p).re) * Equi.w σ p else 0) ≤
          ∑' p : Nat.Primes, 2 * (if X < ((p : ℕ) : ℝ) then Equi.w σ p else 0) := by
        refine tsum_le_tsum (fun p => ?_) hs_hi (hs_tail.mul_left 2)
        split_ifs
        · exact hle_two p
        · simp
      rw [tsum_mul_left] at h1
      linarith [Equi.tail_le hX]
    have hlo_le : (∑' p : Nat.Primes,
        if ((p : ℕ) : ℝ) ≤ X then (1 - (h p).re) * Equi.w σ p else 0) ≤ pret1 h X := by
      let f_emb : {x // x ∈ primesTo X} ↪ Nat.Primes :=
        ⟨fun p => ⟨p.1, (Finset.mem_filter.mp p.2).2⟩, fun a b hab =>
          Subtype.ext (congrArg (fun p : Nat.Primes => (p : ℕ)) hab)⟩
      let S : Finset Nat.Primes := (primesTo X).attach.map f_emb
      have hsupp : ∀ p : Nat.Primes, p ∉ S →
          (if ((p : ℕ) : ℝ) ≤ X then (1 - (h p).re) * Equi.w σ p else 0) = 0 := by
        intro p hp
        split_ifs with hle
        · exfalso; apply hp
          rw [Finset.mem_map]
          have hmem : (p : ℕ) ∈ primesTo X := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨p.2.two_le, Nat.le_floor hle⟩, p.2⟩
          exact ⟨⟨p, hmem⟩, Finset.mem_attach _ _, rfl⟩
        · rfl
      rw [tsum_eq_sum hsupp]
      rw [Finset.sum_map]
      unfold pret1
      rw [← Finset.sum_attach (primesTo X)]
      refine Finset.sum_le_sum fun p _ => ?_
      dsimp only [Function.Embedding.coeFn_mk]
      split_ifs with hle
      · have hre : 0 ≤ 1 - (h p.1).re := by
          have := (complex_re_le_norm (h p.1)).trans (hb p.1 (Finset.mem_filter.mp p.2).2.one_le)
          linarith
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (Equi.w_le_inv hσ.le ⟨p.1, (Finset.mem_filter.mp p.2).2⟩) hre
      · have hre : 0 ≤ 1 - (h p.1).re := by
          have := (complex_re_le_norm (h p.1)).trans (hb p.1 (Finset.mem_filter.mp p.2).2.one_le)
          linarith
        exact div_nonneg hre (Nat.cast_nonneg _)
    linarith
  have hlogZ_sub_P := Equi.abs_log_Z_sub_P_le hσ
  have hZ_lo : Real.log X ≤ Equi.Z σ := by
    have := Equi.Z_lower hσ
    have hinv : (σ - 1)⁻¹ = Real.log X := by
      dsimp [σ]; ring_nf; rw [inv_inv]
    rwa [hinv] at this
  have hlogZ_lo : Real.log (Real.log X) ≤ Real.log (Equi.Z σ) :=
    Real.log_le_log hlogX_pos hZ_lo
  have hre_lo : Real.log (Real.log X) + (-12 - pret1 h X) ≤ (Equi.logSum h hh hσ0).re := by
    have h1 := (abs_le.mp hre_sub).1
    have h2 := (abs_le.mp hlogZ_sub_P).2
    rw [hterm_re] at h1
    linarith
  calc Real.exp (-12 - pret1 h X) * Real.log X
      = Real.exp (-12 - pret1 h X) * Real.exp (Real.log (Real.log X)) := by
        rw [Real.exp_log hlogX_pos]
    _ = Real.exp (Real.log (Real.log X) + (-12 - pret1 h X)) := by
        rw [← Real.exp_add, add_comm]
    _ ≤ Real.exp (Equi.logSum h hh hσ0).re := Real.exp_le_exp.mpr hre_lo

/-! ### Relating Dirichlet series to `LFunction` and `riemannZeta` -/

private lemma tsum_dirichlet_twist_eq_LFunction {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1 < σ) (τ : ℝ) :
    (∑' n : ℕ, (ψ (n : ZMod q) * (n : ℂ) ^ (-(τ : ℂ) * Complex.I)) / (((n : ℝ) ^ σ : ℝ) : ℂ)) =
      DirichletCharacter.LFunction ψ ((σ : ℂ) + (τ : ℂ) * Complex.I) := by
  have hs : 1 < ((σ : ℂ) + (τ : ℂ) * Complex.I).re := by simp [hσ]
  rw [DirichletCharacter.LFunction_eq_LSeries ψ hs, LSeries]
  refine tsum_congr fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [LSeries.term, Real.zero_rpow (by linarith : σ ≠ 0)]
  · rw [LSeries.term_of_ne_zero hn.ne']
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
    congr 1
    rw [← Complex.cpow_neg, Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast,
      ← Complex.cpow_neg, ← Complex.cpow_add _ _ hn0]
    congr 1
    ring

private lemma tsum_arch_twist_eq_zeta {σ : ℝ} (hσ : 1 < σ) (τ : ℝ) :
    (∑' n : ℕ, ((n : ℂ) ^ (-(τ : ℂ) * Complex.I)) / (((n : ℝ) ^ σ : ℝ) : ℂ)) =
      riemannZeta ((σ : ℂ) + (τ : ℂ) * Complex.I) := by
  have hs : 1 < ((σ : ℂ) + (τ : ℂ) * Complex.I).re := by simp [hσ]
  rw [zeta_eq_tsum_one_div_nat_cpow hs]
  refine tsum_congr fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hne : (σ : ℂ) + (τ : ℂ) * Complex.I ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      simp at this; linarith
    simp [Real.zero_rpow (by linarith : σ ≠ 0), Complex.zero_cpow hne]
  · have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [one_div, div_eq_mul_inv, ← Complex.cpow_neg, Complex.ofReal_cpow (Nat.cast_nonneg n),
      Complex.ofReal_natCast, ← Complex.cpow_neg, ← Complex.cpow_add _ _ hn0]
    congr 1
    ring

/-! ### Deducing `χ ^ 2 = 1` and `|t| ≤ M / log X` -/

private lemma sq_eq_one_and_small_tau {q : ℕ} [NeZero q] (A : ℝ) (hA : 1 ≤ A) :
    ∃ (X₁ M₁ : ℝ), 3 ≤ X₁ ∧ 0 ≤ M₁ ∧
      ∀ (X : ℝ), X₁ ≤ X →
        ∀ (ψ : DirichletCharacter ℂ q) (τ : ℝ),
          |τ| ≤ 2 * A * X →
          pret1 (fun p => ψ (p : ZMod q) * (p : ℂ) ^ (-(τ : ℂ) * Complex.I)) X ≤ 4 * A →
          ψ = 1 ∧ |τ| ≤ M₁ / Real.log X := by
  obtain ⟨T₀, hT₀, htau_le⟩ := abs_tau_le_const q A hA
  let C_L : ℝ := 4 * (q : ℝ) * (T₀ + 4)
  let X₁ : ℝ := max (max 3 (2 * A)) (Real.exp ((C_L + 1) * Real.exp (12 + 4 * A)))
  let M₁ : ℝ := 4 * (T₀ + 4) ^ 2 * Real.exp (12 + 4 * A + 2 * (q : ℝ))
  refine ⟨X₁, M₁, le_trans (le_max_left 3 (2 * A)) (le_max_left _ _), by positivity, ?_⟩
  intro X hX ψ τ hτ_hi hpret
  have hX3 : 3 ≤ X := le_trans (le_trans (le_max_left 3 (2 * A)) (le_max_left _ _)) hX
  have hX2A : 2 * A ≤ X := le_trans (le_trans (le_max_right 3 (2 * A)) (le_max_left _ _)) hX
  have hX_exp : Real.exp ((C_L + 1) * Real.exp (12 + 4 * A)) ≤ X :=
    le_trans (le_max_right _ _) hX
  have hτ_T0 : |τ| ≤ T₀ := htau_le X hX2A ψ τ hτ_hi hpret
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hlogX_ge1 : 1 ≤ Real.log X := by
    have : Real.exp 1 ≤ X := le_trans (by linarith [Real.exp_one_lt_d9]) hX3
    have := Real.log_le_log (Real.exp_pos 1) this
    rwa [Real.log_exp] at this
  set σ : ℝ := 1 + 1 / Real.log X
  have hσ1 : 1 < σ := by dsimp [σ]; linarith [div_pos one_pos hlogX_pos]
  have hσ2 : σ ≤ 2 := by
    dsimp [σ]
    have : 1 / Real.log X ≤ 1 := div_le_one_of_le₀ hlogX_ge1 hlogX_pos.le
    linarith
  set s : ℂ := (σ : ℂ) + (τ : ℂ) * Complex.I
  have hs_re : s.re = σ := by simp [s]
  have hs_norm : ‖s‖ ≤ T₀ + 3 := by
    calc ‖s‖ ≤ ‖(σ : ℂ)‖ + ‖(τ : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |σ| + |τ| := by
          rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
            Real.norm_eq_abs, Real.norm_eq_abs]
      _ = σ + |τ| := by rw [abs_of_pos (by linarith)]
      _ ≤ T₀ + 3 := by linarith
  -- Part 1: Show ψ = 1
  have hψ1 : ψ = 1 := by
    by_contra hψne
    let h : ℕ → ℂ := fun n => ψ (n : ZMod q) * (n : ℂ) ^ (-(τ : ℂ) * Complex.I)
    have hh : IsCompletelyMultiplicative h := by
      refine ⟨by simp [h], fun m n hm hn => ?_⟩
      dsimp only [h]
      rw [Nat.cast_mul, map_mul, Nat.cast_mul, ← Complex.ofReal_natCast m,
        ← Complex.ofReal_natCast n,
        Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n),
        Complex.ofReal_natCast, Complex.ofReal_natCast]
      ring
    have hb : ∀ n : ℕ, 1 ≤ n → ‖h n‖ ≤ 1 := by
      intro n hn
      dsimp only [h]
      rw [norm_mul, norm_natCast_cpow_it (by omega) _ (re_neg_it τ), mul_one]
      by_cases hu : IsUnit (n : ZMod q)
      · have hpow : ψ (n : ZMod q) ^ Fintype.card (ZMod q)ˣ = 1 := by
          rw [← map_pow]
          obtain ⟨u, hu'⟩ := hu
          have hu1 : (n : ZMod q) ^ Fintype.card (ZMod q)ˣ = 1 := by
            rw [← hu', ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one]
          rw [hu1, map_one]
        have h1 : ‖ψ (n : ZMod q)‖ ^ Fintype.card (ZMod q)ˣ = 1 := by
          rw [← norm_pow, hpow, norm_one]
        have hpos : 0 < Fintype.card (ZMod q)ˣ := Fintype.card_pos
        have := (pow_eq_one_iff_of_nonneg (norm_nonneg _) hpos.ne').mp h1
        linarith
      · rw [MulChar.map_nonunit _ hu, norm_zero]; norm_num
    have hlo := euler_product_lower_of_pret1 hh hb hX3
    rw [tsum_dirichlet_twist_eq_LFunction ψ hσ1 τ] at hlo
    have hhi : ‖DirichletCharacter.LFunction ψ s‖ ≤ C_L := by
      have h1 := Selberg.dirichlet_LFunction_bound_half hψne (s := s)
        (by rw [hs_re]; exact le_trans (by norm_num) hσ1.le)
      refine h1.trans ?_
      dsimp [C_L]
      have hns : Complex.abs s ≤ T₀ + 3 := by rwa [← Complex.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (by linarith [hns]) (by positivity)
    have hlo2 : Real.exp (-12 - 4 * A) * Real.log X ≤ C_L := by
      have hexp_mono : Real.exp (-12 - 4 * A) ≤ Real.exp (-12 - pret1 h X) :=
        Real.exp_le_exp.mpr (by linarith)
      have := mul_le_mul_of_nonneg_right hexp_mono hlogX_pos.le
      linarith
    have hlogX_big : (C_L + 1) * Real.exp (12 + 4 * A) ≤ Real.log X := by
      rw [← Real.log_exp ((C_L + 1) * Real.exp (12 + 4 * A))]
      exact Real.log_le_log (Real.exp_pos _) hX_exp
    have hprod : C_L + 1 ≤ Real.exp (-12 - 4 * A) * Real.log X := by
      have := mul_le_mul_of_nonneg_left hlogX_big (Real.exp_pos (-12 - 4 * A)).le
      have hcancel : Real.exp (-12 - 4 * A) * ((C_L + 1) * Real.exp (12 + 4 * A)) = C_L + 1 := by
        rw [mul_left_comm, ← Real.exp_add]
        simp
      linarith
    linarith
  -- Part 2: With ψ = 1, bound |τ| via zetaFactor
  refine ⟨hψ1, ?_⟩
  rcases eq_or_ne τ 0 with rfl | hτne
  · simp; positivity
  let h₀ : ℕ → ℂ := fun n => (n : ℂ) ^ (-(τ : ℂ) * Complex.I)
  have hh₀ : IsCompletelyMultiplicative h₀ := by
    refine ⟨by simp [h₀], fun m n hm hn => ?_⟩
    dsimp only [h₀]
    rw [Nat.cast_mul, ← Complex.ofReal_natCast m, ← Complex.ofReal_natCast n,
      Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n),
      Complex.ofReal_natCast, Complex.ofReal_natCast]
  have hb₀ : ∀ n : ℕ, 1 ≤ n → ‖h₀ n‖ ≤ 1 := by
    intro n hn
    dsimp only [h₀]
    rw [norm_natCast_cpow_it (by omega) _ (re_neg_it τ)]
  have hpret₀ : pret1 h₀ X ≤ 4 * A + 2 * (q : ℝ) := by
    have hsub : pret1 h₀ X - pret1 (fun p => ψ (p : ZMod q) * h₀ p) X ≤ 2 * (q : ℝ) := by
      unfold pret1
      rw [← Finset.sum_sub_distrib]
      calc ∑ p ∈ primesTo X,
              ((1 - (h₀ p).re) / (p : ℝ) - (1 - (ψ (p : ZMod q) * h₀ p).re) / (p : ℝ))
          ≤ ∑ p ∈ (primesTo X).filter (fun p => p ∣ q), (2 : ℝ) := by
            rw [← Finset.sum_filter_add_sum_filter_not (primesTo X) (fun p => p ∣ q)]
            have hnot : ∑ p ∈ (primesTo X).filter (fun p => ¬ p ∣ q),
                ((1 - (h₀ p).re) / (p : ℝ) - (1 - (ψ (p : ZMod q) * h₀ p).re) / (p : ℝ)) = 0 := by
              refine Finset.sum_eq_zero fun p hp => ?_
              obtain ⟨hpX, hndvd⟩ := Finset.mem_filter.mp hp
              have hpp : p.Prime := (Finset.mem_filter.mp hpX).2
              have hcop : p.Coprime q := (Nat.Prime.coprime_iff_not_dvd hpp).mpr hndvd
              have hu : IsUnit (p : ZMod q) := (ZMod.isUnit_iff_coprime p q).mpr hcop
              rw [hψ1, MulChar.one_apply hu, one_mul, sub_self]
            rw [hnot, add_zero]
            refine Finset.sum_le_sum fun p hp => ?_
            obtain ⟨hpX, hdvd⟩ := Finset.mem_filter.mp hp
            have hpp : p.Prime := (Finset.mem_filter.mp hpX).2
            rw [chi_prime_of_dvd ψ hpp hdvd, zero_mul, Complex.zero_re, sub_zero]
            have hre_ge : -1 ≤ (h₀ p).re := (abs_le.mp ((Complex.abs_re_le_abs _).trans
              ((Complex.norm_eq_abs _).symm.le.trans (hb₀ p hpp.one_le)))).1
            have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.one_le
            have h1 : (1 - (h₀ p).re) / (p : ℝ) ≤ 2 / (p : ℝ) :=
              div_le_div_of_nonneg_right (by linarith) (by linarith)
            have h2 : 2 / (p : ℝ) ≤ 2 := div_le_self (by norm_num) hp1
            have h3 : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
            linarith
        _ ≤ 2 * (q : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
            have hcard : ((primesTo X).filter (fun p => p ∣ q)).card ≤ q := by
              have hsub2 : (primesTo X).filter (fun p => p ∣ q) ⊆ Finset.Icc 1 q := by
                intro p hp
                obtain ⟨hpX, hdvd⟩ := Finset.mem_filter.mp hp
                have hpp : p.Prime := (Finset.mem_filter.mp hpX).2
                exact Finset.mem_Icc.mpr ⟨hpp.one_le, Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) hdvd⟩
              calc ((primesTo X).filter (fun p => p ∣ q)).card
                  ≤ (Finset.Icc 1 q).card := Finset.card_le_card hsub2
                _ = q := by simp
            have hcard' : (((primesTo X).filter (fun p => p ∣ q)).card : ℝ) ≤ (q : ℝ) := by
              exact_mod_cast hcard
            linarith
    linarith
  have hlo := euler_product_lower_of_pret1 hh₀ hb₀ hX3
  rw [tsum_arch_twist_eq_zeta hσ1 τ] at hlo
  have hs_ne1 : s ≠ 1 := by
    intro h1
    have := congrArg Complex.re h1
    simp [s] at this; linarith
  have hzf := Selberg.zetaFactor_of_ne_one hs_ne1
  have hzf_bd := Selberg.zetaFactor_bound_half (s := s)
    (by rw [hs_re]; exact le_trans (by norm_num) hσ1.le)
  have hs1_norm : |τ| ≤ ‖s - 1‖ := by
    have him : (s - 1).im = τ := by simp [s]
    rw [← him, Complex.norm_eq_abs]
    exact Complex.abs_im_le_abs (s - 1)
  have hzeta_hi : ‖riemannZeta s‖ ≤ 4 * (T₀ + 4) ^ 2 / |τ| := by
    rw [le_div_iff₀ (abs_pos.mpr hτne)]
    calc ‖riemannZeta s‖ * |τ| ≤ ‖riemannZeta s‖ * ‖s - 1‖ :=
          mul_le_mul_of_nonneg_left hs1_norm (norm_nonneg _)
      _ = ‖(s - 1) * riemannZeta s‖ := by rw [norm_mul, mul_comm]
      _ = ‖Selberg.zetaFactor s‖ := by rw [hzf]
      _ ≤ 4 * (‖s‖ + 1) ^ 2 := hzf_bd
      _ ≤ 4 * (T₀ + 4) ^ 2 := by
          have : 0 ≤ ‖s‖ + 1 := by positivity
          nlinarith [hs_norm]
  have hlo2 : Real.exp (-12 - 4 * A - 2 * (q : ℝ)) * Real.log X ≤ 4 * (T₀ + 4) ^ 2 / |τ| := by
    have hexp_mono : Real.exp (-12 - 4 * A - 2 * (q : ℝ)) ≤ Real.exp (-12 - pret1 h₀ X) :=
      Real.exp_le_exp.mpr (by linarith)
    have := mul_le_mul_of_nonneg_right hexp_mono hlogX_pos.le
    linarith
  rw [le_div_iff₀ hlogX_pos]
  rw [le_div_iff₀ (abs_pos.mpr hτne)] at hlo2
  have hpos_exp : 0 < Real.exp (12 + 4 * A + 2 * (q : ℝ)) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_right hlo2 hpos_exp.le
  have hcancel : Real.exp (-12 - 4 * A - 2 * (q : ℝ)) * Real.log X * |τ| *
      Real.exp (12 + 4 * A + 2 * (q : ℝ)) = |τ| * Real.log X := by
    have : Real.exp (-12 - 4 * A - 2 * (q : ℝ)) * Real.exp (12 + 4 * A + 2 * (q : ℝ)) = 1 := by
      rw [← Real.exp_add]; simp
    calc Real.exp (-12 - 4 * A - 2 * (q : ℝ)) * Real.log X * |τ| *
          Real.exp (12 + 4 * A + 2 * (q : ℝ))
        = (Real.exp (-12 - 4 * A - 2 * (q : ℝ)) * Real.exp (12 + 4 * A + 2 * (q : ℝ))) *
          (|τ| * Real.log X) := by ring
      _ = |τ| * Real.log X := by rw [this, one_mul]
  dsimp [M₁]
  linarith

/-! ### Removing the small archimedean twist `|t| ≤ M / log X` -/

private lemma pret1_arch_small_le {M : ℝ} (hM : 0 ≤ M) :
    ∃ C_t : ℝ, 0 ≤ C_t ∧ ∀ (X t : ℝ), 3 ≤ X → |t| ≤ M / Real.log X →
      pret1 (fun p => (p : ℂ) ^ (-(t : ℂ) * Complex.I)) X ≤ C_t := by
  obtain ⟨C_m, hC_m, hmert⟩ :=
    ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound.HalaszBoundAux.mertens_log
  refine ⟨M * (1 + C_m), by positivity, fun X t hX ht => ?_⟩
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hlogX_ge1 : 1 ≤ Real.log X := by
    have : Real.exp 1 ≤ X := le_trans (by linarith [Real.exp_one_lt_d9]) hX
    have := Real.log_le_log (Real.exp_pos 1) this
    rwa [Real.log_exp] at this
  have hterm : ∀ p ∈ primesTo X,
      (1 - ((p : ℂ) ^ (-(t : ℂ) * Complex.I)).re) / (p : ℝ) ≤
        |t| * (Real.log (p : ℝ) / (p : ℝ)) := by
    intro p hp
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2
    have hre : ((p : ℂ) ^ (-(t : ℂ) * Complex.I)).re = Real.cos (t * Real.log (p : ℝ)) := by
      rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hpp.ne_zero),
        ← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg p)]
      have e : (Real.log (p : ℝ) : ℂ) * (-(t : ℂ) * Complex.I) =
          (-(t * Real.log (p : ℝ)) : ℝ) * Complex.I := by push_cast; ring
      rw [e, Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
        Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]
      simp [Real.cos_neg]
    rw [hre]
    have hcos : 1 - Real.cos (t * Real.log (p : ℝ)) ≤ |t| * Real.log (p : ℝ) := by
      have h1 : Real.cos (t * Real.log (p : ℝ)) =
          1 - 2 * Real.sin (t * Real.log (p : ℝ) / 2) ^ 2 := by
        have h2 := Real.cos_two_mul (t * Real.log (p : ℝ) / 2)
        rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at h2
        linarith [Real.sin_sq_add_cos_sq (t * Real.log (p : ℝ) / 2)]
      have hs1 : |Real.sin (t * Real.log (p : ℝ) / 2)| ≤ 1 := Real.abs_sin_le_one _
      have hs2 : |Real.sin (t * Real.log (p : ℝ) / 2)| ≤ |t * Real.log (p : ℝ) / 2| :=
        Real.abs_sin_le_abs
      have hsq : Real.sin (t * Real.log (p : ℝ) / 2) ^ 2 ≤ |t * Real.log (p : ℝ) / 2| := by
        rw [← sq_abs, sq]
        exact (mul_le_of_le_one_left (abs_nonneg _) hs1).trans hs2
      have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpp.one_le)
      have habs : |t * Real.log (p : ℝ) / 2| = |t| * Real.log (p : ℝ) / 2 := by
        rw [abs_div, abs_mul, abs_of_nonneg hlogp, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right hcos (Nat.cast_nonneg p)
  have hsum_le : pret1 (fun p => (p : ℂ) ^ (-(t : ℂ) * Complex.I)) X ≤
      |t| * ∑ p ∈ primesTo X, Real.log (p : ℝ) / (p : ℝ) := by
    unfold pret1
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  have hprimes_eq : primesTo X =
      ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound.HalaszBoundAux.primesUpTo X := by
    ext p
    simp only [primesTo,
      ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound.HalaszBoundAux.primesUpTo,
      Finset.mem_filter, Finset.mem_Icc]
  have hm := hmert X (by linarith)
  rw [← hprimes_eq] at hm
  have hlog_sum_nn : 0 ≤ ∑ p ∈ primesTo X, Real.log (p : ℝ) / (p : ℝ) :=
    Finset.sum_nonneg fun p hp => div_nonneg
      (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)) (Nat.cast_nonneg p)
  calc pret1 (fun p => (p : ℂ) ^ (-(t : ℂ) * Complex.I)) X
      ≤ |t| * ∑ p ∈ primesTo X, Real.log (p : ℝ) / (p : ℝ) := hsum_le
    _ ≤ (M / Real.log X) * (Real.log X + C_m) :=
        mul_le_mul ht hm hlog_sum_nn (div_nonneg hM hlogX_pos.le)
    _ = M * (1 + C_m / Real.log X) := by field_simp
    _ ≤ M * (1 + C_m) := by
        refine mul_le_mul_of_nonneg_left ?_ hM
        have : C_m / Real.log X ≤ C_m := div_le_self hC_m.le hlogX_ge1
        linarith

/-! ### Real character helpers and passage to primitive character -/

private lemma isReal_of_sq_eq_one {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hsq : χ ^ 2 = 1) : IsRealDirichletChar χ := by
  intro a hu
  have h1 : (χ a) ^ 2 = 1 := by
    rw [sq, ← MulChar.mul_apply, ← sq, hsq, MulChar.one_apply hu]
  have h2 : (χ a - 1) * (χ a + 1) = 0 := by linear_combination h1
  rcases mul_eq_zero.mp h2 with h | h
  · left; exact sub_eq_zero.mp h
  · right; exact eq_neg_of_add_eq_zero_left h

private lemma isReal_primitiveCharacter {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hreal : IsRealDirichletChar χ) : IsRealDirichletChar χ.primitiveCharacter := by
  intro a hu
  have hdvd := DirichletCharacter.conductor_dvd_level χ
  haveI : NeZero χ.conductor := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne q) hdvd⟩
  obtain ⟨u, rfl⟩ := hu
  obtain ⟨v, hv⟩ := ZMod.unitsMap_surjective hdvd u
  have hfac : χ = DirichletCharacter.changeLevel hdvd χ.primitiveCharacter :=
    Classical.choose_spec (χ.factorsThrough_conductor.2)
  have heq : χ (v : ZMod q) = χ.primitiveCharacter (u : ZMod χ.conductor) := by
    calc χ (v : ZMod q)
        = (DirichletCharacter.changeLevel hdvd χ.primitiveCharacter) (v : ZMod q) :=
          congrArg (fun f : DirichletCharacter ℂ q => f (v : ZMod q)) hfac
      _ = χ.primitiveCharacter ((v : ZMod q).cast) :=
          DirichletCharacter.changeLevel_eq_cast_of_dvd χ.primitiveCharacter hdvd v
      _ = χ.primitiveCharacter (u : ZMod χ.conductor) := by
          rw [← hv]; rfl
  rw [← heq]
  exact hreal (v : ZMod q) v.isUnit

/-! ### Step 1 Main Theorem -/

/-- Step 1 of Tao's Section 5: from `MultiplicativeVanDerCorputStatement`, any multiplicative
`f : ℕ → {-1, +1}` with bounded partial sums is pretentious to a fixed primitive real
Dirichlet character `χ` at frequency `0`. -/
theorem real_pretentious_of_van_der_corput
    (hVdC : MultiplicativeVanDerCorputStatement)
    (f : ℕ → ℤ)
    (hfpm : ∀ n : ℕ, 1 ≤ n → f n = -1 ∨ f n = 1)
    (hfmul : f 1 = 1 ∧ ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → Nat.Coprime m n → f (m * n) = f m * f n)
    (hfbdd : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → |∑ j ∈ Finset.Icc 1 n, (f j : ℝ)| ≤ C) :
    ∃ (q : ℕ) (_ : NeZero q) (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive ∧ IsRealDirichletChar χ ∧
      Summable (fun p : ℕ =>
        if p.Prime then (1 - (f p : ℝ) * (χ (p : ZMod q)).re) / (p : ℝ) else 0) := by
  obtain ⟨C₀, hC₀⟩ := hfbdd
  set C : ℝ := max 1 C₀
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let g : ℕ → ℂ := fun n => (f n : ℂ)
  have hgmul : IsMultiplicative g := by
    refine ⟨by simp [g, hfmul.1], fun m n hm hn hcop => ?_⟩
    simp only [g, hfmul.2 m n hm hn hcop, Int.cast_mul]
  have hgunit : ∀ n : ℕ, 1 ≤ n → ‖g n‖ = 1 := by
    intro n hn
    rcases hfpm n hn with h | h <;> simp [g, h]
  have hgbdd : ∀ n : ℕ, 1 ≤ n → ‖∑ j ∈ Finset.Icc 1 n, g j‖ ≤ C := by
    intro n hn
    have hcast : ∑ j ∈ Finset.Icc 1 n, g j = ((∑ j ∈ Finset.Icc 1 n, (f j : ℝ) : ℝ) : ℂ) := by
      simp [g]
    rw [hcast, Complex.norm_real, Real.norm_eq_abs]
    exact (hC₀ n hn).trans (le_max_right _ _)
  obtain ⟨A, X₀, hA, hX₀, hVdC_spec⟩ := hVdC C hC
  have hspec := hVdC_spec g hgmul hgunit hgbdd
  set Q : ℕ := ⌊A⌋₊
  have hQ_pos : 1 ≤ Q := (Nat.one_le_floor_iff A).mpr hA
  -- Uniform (X₁, M₁) over all 1 ≤ q ≤ Q
  have hXM_ex : ∀ q ∈ Finset.Icc 1 Q, ∃ X₁ M₁ : ℝ, 3 ≤ X₁ ∧ 0 ≤ M₁ ∧
      ∀ (X : ℝ), X₁ ≤ X →
        ∀ (ψ : DirichletCharacter ℂ q) (τ : ℝ),
          |τ| ≤ 2 * A * X →
          pret1 (fun p => ψ (p : ZMod q) * (p : ℂ) ^ (-(τ : ℂ) * Complex.I)) X ≤ 4 * A →
          ψ = 1 ∧ |τ| ≤ M₁ / Real.log X := by
    intro q hq
    haveI : NeZero q := ⟨by have := (Finset.mem_Icc.mp hq).1; omega⟩
    exact sq_eq_one_and_small_tau (q := q) A hA
  choose X₁_fn M₁_fn hX₁_ge3 hM₁_nn hXM_spec using hXM_ex
  set X_max : ℝ := max (max 3 X₀) ((Finset.Icc 1 Q).attach.sup'
    ⟨⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hQ_pos⟩⟩, Finset.mem_attach _ _⟩ fun q => X₁_fn q.1 q.2)
  set M_max : ℝ := ∑ q ∈ (Finset.Icc 1 Q).attach, M₁_fn q.1 q.2
  have hM_max_nn : 0 ≤ M_max := Finset.sum_nonneg fun q _ => hM₁_nn q.1 q.2
  obtain ⟨C_t, hC_t_nn, harch⟩ := pret1_arch_small_le (M := M_max / 2) (by linarith)
  set B : ℝ := 2 * A + 2 * C_t + 2 * (Q : ℝ)
  -- For every N, find a primitive real character of conductor ≤ Q with pret0 ≤ B
  have hstep : ∀ N : ℕ, ∃ c : (Σ q : Fin (Q + 1), DirichletCharacter ℂ q.1),
      1 ≤ c.1.1 ∧ c.2.IsPrimitive ∧ IsRealDirichletChar c.2 ∧
      (∀ (X : ℝ), X = max X_max (N : ℝ) →
        pretentiousDist g c.2 0 X ≤ B) := by
    intro N
    set X : ℝ := max X_max (N : ℝ)
    have hX_X0 : X₀ ≤ X := le_trans (le_trans (le_max_right 3 X₀) (le_max_left _ _)) (le_max_left _ _)
    have hX_3 : 3 ≤ X := le_trans (le_trans (le_max_left 3 X₀) (le_max_left _ _)) (le_max_left _ _)
    obtain ⟨q, hqnz, χ, t, hqA, htAX, hdist⟩ := hspec X hX_X0
    have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
    have hq_le_Q : q ≤ Q := Nat.le_floor hqA
    have hq_mem : q ∈ Finset.Icc 1 Q := Finset.mem_Icc.mpr ⟨hq_pos, hq_le_Q⟩
    have hX_q : X₁_fn q hq_mem ≤ X := by
      have h1 : X₁_fn q hq_mem ≤ X_max :=
        le_trans (Finset.le_sup' (f := fun x : {x // x ∈ Finset.Icc 1 Q} => X₁_fn x.1 x.2)
          (Finset.mem_attach _ ⟨q, hq_mem⟩)) (le_max_right _ _)
      exact le_trans h1 (le_max_left _ _)
    have hpret_sq := pret1_sq_le_of_real_pretentious hfpm χ t X A hdist
    have htau_hi : |-2 * t| ≤ 2 * A * X := by
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    obtain ⟨hsq1, htau_small⟩ := hXM_spec q hq_mem X hX_q (χ ^ 2) (-2 * t) htau_hi hpret_sq
    have hreal : IsRealDirichletChar χ := isReal_of_sq_eq_one hsq1
    have hM_le : M₁_fn q hq_mem ≤ M_max :=
      Finset.single_le_sum (fun x _ => hM₁_nn x.1 x.2) (Finset.mem_attach _ ⟨q, hq_mem⟩)
    have ht_small : |t| ≤ (M_max / 2) / Real.log X := by
      have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htau_small
      have h1 : |t| ≤ (M₁_fn q hq_mem / 2) / Real.log X := by
        rw [div_div, le_div_iff₀ (by positivity)]
        rw [le_div_iff₀ hlogX_pos] at htau_small
        linarith
      exact h1.trans (div_le_div_of_nonneg_right (by linarith) hlogX_pos.le)
    have harch_bd := harch X t hX_3 ht_small
    -- Combine pretentiousDist g χ t X ≤ A and pret1 (p^{-it}) X ≤ C_t via pretentious_triangle
    have hdist0 : pretentiousDist g χ 0 X ≤ 2 * A + 2 * C_t := by
      let f₁ : ℕ → ℂ := fun p => g p * starRingEnd ℂ (χ (p : ZMod q)) * (p : ℂ) ^ (-(t : ℂ) * Complex.I)
      let f₂ : ℕ → ℂ := fun p => (p : ℂ) ^ (-(t : ℂ) * Complex.I)
      have hf₁ : ∀ p ∈ primesTo X, ‖f₁ p‖ ≤ 1 := by
        intro p hp
        have hpp : p.Prime := (Finset.mem_filter.mp hp).2
        dsimp only [f₁]
        rw [norm_mul, norm_mul, hgunit p hpp.one_le, RCLike.norm_conj,
          norm_natCast_cpow_it hpp.pos _ (re_neg_it t), one_mul, mul_one]
        by_cases h : p ∣ q
        · rw [chi_prime_of_dvd χ hpp h, norm_zero]; norm_num
        · rw [norm_chi_prime χ hpp h]
      have hf₂ : ∀ p ∈ primesTo X, ‖f₂ p‖ ≤ 1 := fun p hp => by
        have hpp : p.Prime := (Finset.mem_filter.mp hp).2
        dsimp only [f₂]; rw [norm_natCast_cpow_it hpp.pos _ (re_neg_it t)]
      have htri := pretentious_triangle hf₁ hf₂
      have heq : pretentiousDist g χ 0 X = pret1 (fun p => f₁ p * starRingEnd ℂ (f₂ p)) X := by
        unfold pretentiousDist pret1
        refine Finset.sum_congr rfl fun p hp => ?_
        have hpp : p.Prime := (Finset.mem_filter.mp hp).2
        congr 1; congr 1; congr 1
        dsimp only [f₁, f₂]
        have hcpow : (p : ℂ) ^ (-(t : ℂ) * Complex.I) *
            starRingEnd ℂ ((p : ℂ) ^ (-(t : ℂ) * Complex.I)) = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_abs, ← Complex.norm_eq_abs,
            norm_natCast_cpow_it hpp.pos _ (re_neg_it t)]
          simp
        simp only [Complex.ofReal_zero, neg_zero, zero_mul, Complex.cpow_zero, mul_one]
        rw [mul_assoc, hcpow, mul_one]
      rw [heq]
      have hp1 : pret1 f₁ X = pretentiousDist g χ t X := rfl
      linarith
    -- Pass to primitiveCharacter χ₀ of conductor q₀ ∣ q
    let q₀ : ℕ := χ.conductor
    have hdvd : q₀ ∣ q := DirichletCharacter.conductor_dvd_level χ
    have hq0_pos : 1 ≤ q₀ := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (NeZero.ne q) hdvd)
    have hq0_le_q : q₀ ≤ q := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) hdvd
    have hq0_lt : q₀ < Q + 1 := by omega
    haveI : NeZero q₀ := ⟨by omega⟩
    let χ₀ : DirichletCharacter ℂ q₀ := χ.primitiveCharacter
    have hdist_prim : pretentiousDist g χ₀ 0 X ≤ B := by
      have hdiff : pretentiousDist g χ₀ 0 X - pretentiousDist g χ 0 X ≤ 2 * (Q : ℝ) := by
        unfold pretentiousDist
        rw [← Finset.sum_sub_distrib]
        calc ∑ p ∈ primesTo X,
                ((1 - (g p * starRingEnd ℂ (χ₀ (p : ZMod q₀)) * (p : ℂ) ^ (-(0 : ℂ) * Complex.I)).re) / (p : ℝ) -
                 (1 - (g p * starRingEnd ℂ (χ (p : ZMod q)) * (p : ℂ) ^ (-(0 : ℂ) * Complex.I)).re) / (p : ℝ))
            ≤ ∑ p ∈ (primesTo X).filter (fun p => p ∣ q), (2 : ℝ) := by
              rw [← Finset.sum_filter_add_sum_filter_not (primesTo X) (fun p => p ∣ q)]
              have hnot : ∑ p ∈ (primesTo X).filter (fun p => ¬ p ∣ q),
                  ((1 - (g p * starRingEnd ℂ (χ₀ (p : ZMod q₀)) * (p : ℂ) ^ (-(0 : ℂ) * Complex.I)).re) / (p : ℝ) -
                   (1 - (g p * starRingEnd ℂ (χ (p : ZMod q)) * (p : ℂ) ^ (-(0 : ℂ) * Complex.I)).re) / (p : ℝ)) = 0 := by
                refine Finset.sum_eq_zero fun p hp => ?_
                obtain ⟨hpX, hndvd⟩ := Finset.mem_filter.mp hp
                have hpp : p.Prime := (Finset.mem_filter.mp hpX).2
                have hcop : p.Coprime q := (Nat.Prime.coprime_iff_not_dvd hpp).mpr hndvd
                have hchi_eq : χ (p : ZMod q) = χ₀ (p : ZMod q₀) := by
                  have hfac : χ = DirichletCharacter.changeLevel hdvd χ₀ :=
                    Classical.choose_spec (χ.factorsThrough_conductor.2)
                  have hu : ((ZMod.unitOfCoprime p hcop : (ZMod q)ˣ) : ZMod q) = (p : ZMod q) :=
                    ZMod.coe_unitOfCoprime p hcop
                  calc χ (p : ZMod q)
                      = (DirichletCharacter.changeLevel hdvd χ₀) (ZMod.unitOfCoprime p hcop : ZMod q) := by
                        rw [hu]; exact congrArg (fun f : DirichletCharacter ℂ q => f (p : ZMod q)) hfac
                    _ = χ₀ ((ZMod.unitOfCoprime p hcop : ZMod q).cast) :=
                        DirichletCharacter.changeLevel_eq_cast_of_dvd χ₀ hdvd (ZMod.unitOfCoprime p hcop)
                    _ = χ₀ (p : ZMod q₀) := by
                        rw [hu, ZMod.cast_natCast hdvd]
                rw [hchi_eq, sub_self]
              rw [hnot, add_zero]
              refine Finset.sum_le_sum fun p hp => ?_
              obtain ⟨hpX, hdvd_p⟩ := Finset.mem_filter.mp hp
              have hpp : p.Prime := (Finset.mem_filter.mp hpX).2
              rw [chi_prime_of_dvd χ hpp hdvd_p, map_zero, mul_zero, zero_mul, Complex.zero_re, sub_zero]
              have hnorm0 : ‖g p * starRingEnd ℂ (χ₀ (p : ZMod q₀)) * (p : ℂ) ^ (-(0 : ℂ) * Complex.I)‖ ≤ 1 := by
                rw [norm_mul, norm_mul, hgunit p hpp.one_le, RCLike.norm_conj]
                simp only [neg_zero, zero_mul, Complex.cpow_zero, norm_one, one_mul, mul_one]
                by_cases h0 : p ∣ q₀
                · rw [chi_prime_of_dvd χ₀ hpp h0, norm_zero]; norm_num
                · rw [norm_chi_prime χ₀ hpp h0]
              have hre_ge : -1 ≤ (g p * starRingEnd ℂ (χ₀ (p : ZMod q₀)) *
                  (p : ℂ) ^ (-(0 : ℂ) * Complex.I)).re :=
                (abs_le.mp ((Complex.abs_re_le_abs _).trans
                  ((Complex.norm_eq_abs _).symm.le.trans hnorm0))).1
              have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.one_le
              have h1 : (1 - (g p * starRingEnd ℂ (χ₀ (p : ZMod q₀)) *
                  (p : ℂ) ^ (-(0 : ℂ) * Complex.I)).re) / (p : ℝ) ≤ 2 / (p : ℝ) :=
                div_le_div_of_nonneg_right (by linarith) (by linarith)
              have h2 : 2 / (p : ℝ) ≤ 2 := div_le_self (by norm_num) hp1
              have h3 : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
              linarith
          _ ≤ 2 * (Q : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
              have hcard : ((primesTo X).filter (fun p => p ∣ q)).card ≤ Q := by
                have hsub2 : (primesTo X).filter (fun p => p ∣ q) ⊆ Finset.Icc 1 q := by
                  intro p hp
                  obtain ⟨hpX, hdvd_p⟩ := Finset.mem_filter.mp hp
                  have hpp : p.Prime := (Finset.mem_filter.mp hpX).2
                  exact Finset.mem_Icc.mpr ⟨hpp.one_le, Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) hdvd_p⟩
                calc ((primesTo X).filter (fun p => p ∣ q)).card
                    ≤ (Finset.Icc 1 q).card := Finset.card_le_card hsub2
                  _ = q := by simp
                  _ ≤ Q := hq_le_Q
              have hcard' : (((primesTo X).filter (fun p => p ∣ q)).card : ℝ) ≤ (Q : ℝ) := by
                exact_mod_cast hcard
              linarith
      dsimp [B]
      linarith
    exact ⟨⟨⟨q₀, hq0_lt⟩, χ₀⟩, hq0_pos, χ.primitiveCharacter_isPrimitive,
      isReal_primitiveCharacter hreal, fun X' hX' => by rwa [hX']⟩
  choose c_fn hc_pos hc_prim hc_real hc_dist using hstep
  obtain ⟨c, hinf⟩ := Finite.exists_infinite_fiber c_fn
  obtain ⟨N₀, hN₀⟩ := hinf.nonempty
  have hc_pos' : 1 ≤ c.1.1 := by rw [← hN₀]; exact hc_pos N₀
  haveI : NeZero c.1.1 := ⟨by omega⟩
  have hc_prim' : c.2.IsPrimitive := by rw [← hN₀]; exact hc_prim N₀
  have hc_real' : IsRealDirichletChar c.2 := by rw [← hN₀]; exact hc_real N₀
  refine ⟨c.1.1, inferInstance, c.2, hc_prim', hc_real', ?_⟩
  -- Deduce Summable from uniform partial sum bound B
  refine summable_of_sum_le (c := B) (fun p => ?_) (fun s => ?_)
  · split_ifs with hp
    · have hnorm : ‖(f p : ℝ) * (c.2 (p : ZMod c.1.1)).re‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_mul]
        have hf1 : |(f p : ℝ)| = 1 := by
          rcases hfpm p hp.one_le with h | h <;> simp [h]
        rw [hf1, one_mul]
        by_cases hu : IsUnit (p : ZMod c.1.1)
        · rcases hc_real' _ hu with h | h <;> simp [h]
        · rw [MulChar.map_nonunit _ hu, Complex.zero_re, abs_zero]; norm_num
      have hle : (f p : ℝ) * (c.2 (p : ZMod c.1.1)).re ≤ 1 :=
        (le_abs_self _).trans (by rwa [Real.norm_eq_abs] at hnorm)
      exact div_nonneg (by linarith) (Nat.cast_nonneg p)
    · exact le_rfl
  · let M : ℕ := s.sup id
    obtain ⟨N, hN_mem, hN_gt⟩ := (Set.infinite_coe_iff.mp hinf).exists_gt M
    have hN_eq : c_fn N = c := hN_mem
    have hdist_N : pretentiousDist g c.2 0 (max X_max (N : ℝ)) ≤ B := by
      have h := hc_dist N (max X_max (N : ℝ)) rfl
      rwa [hN_eq] at h
    have hsub : s.filter Nat.Prime ⊆ primesTo (max X_max (N : ℝ)) := by
      intro p hp
      obtain ⟨hps, hpp⟩ := Finset.mem_filter.mp hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.two_le, ?_⟩, hpp⟩
      have hp_le_M : p ≤ M := Finset.le_sup (f := id) hps
      have hp_le_N : (p : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans hp_le_M hN_gt.le
      exact Nat.le_floor (hp_le_N.trans (le_max_right _ _))
    have hsum_eq : ∑ p ∈ s, (if p.Prime then (1 - (f p : ℝ) * (c.2 (p : ZMod c.1.1)).re) / (p : ℝ) else 0) =
        ∑ p ∈ s.filter Nat.Prime,
          (1 - (g p * starRingEnd ℂ (c.2 (p : ZMod c.1.1)) * (p : ℂ) ^ (-(0 : ℂ) * Complex.I)).re) / (p : ℝ) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr rfl fun p hp => ?_
      simp only [g, Complex.ofReal_zero, neg_zero, zero_mul, Complex.cpow_zero, mul_one,
        Complex.ofReal_intCast]
      rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.intCast_re, Complex.intCast_im]
      ring
    rw [hsum_eq]
    have hnn : ∀ p ∈ primesTo (max X_max (N : ℝ)),
        0 ≤ (1 - (g p * starRingEnd ℂ (c.2 (p : ZMod c.1.1)) *
          (p : ℂ) ^ (-(0 : ℂ) * Complex.I)).re) / (p : ℝ) := by
      intro p hp
      have hpp : p.Prime := (Finset.mem_filter.mp hp).2
      have hnorm : ‖g p * starRingEnd ℂ (c.2 (p : ZMod c.1.1)) *
          (p : ℂ) ^ (-(0 : ℂ) * Complex.I)‖ ≤ 1 := by
        rw [norm_mul, norm_mul, hgunit p hpp.one_le, RCLike.norm_conj]
        simp only [neg_zero, zero_mul, Complex.cpow_zero, norm_one, one_mul, mul_one]
        by_cases h0 : p ∣ c.1.1
        · rw [chi_prime_of_dvd c.2 hpp h0, norm_zero]; norm_num
        · rw [norm_chi_prime c.2 hpp h0]
      exact div_nonneg (by linarith [complex_re_le_norm (g p * starRingEnd ℂ (c.2 (p : ZMod c.1.1)) *
        (p : ℂ) ^ (-(0 : ℂ) * Complex.I))]) (Nat.cast_nonneg p)
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => hnn p hp).trans hdist_N

end ErdosDiscrepancy.Impl.MultiplicativeSums
