import Mathlib
import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Impl.LogAveragedElliott.CMReduction.CMExt
import ErdosDiscrepancy.Impl.LogAveragedElliott.CMReduction.Factorization

/-!
# The Euler product bound for the Möbius factor

Step 3 of Proposition 2.2 of `arXiv:1509.05422v4`: uniformly over unimodular multiplicative `g`,
`∑_{d ≤ N} |hFac g d| / d^{2/3} ≤ C`.
-/

noncomputable section

open scoped BigOperators

open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Impl.LogAveragedElliott.CMReduction.CMExt
open ErdosDiscrepancy.Impl.LogAveragedElliott.CMReduction.Factorization

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.CMReduction.EulerBound

/-- The weighted absolute value `|h(n)| / n^{2/3}`. -/
def wt (g : ℕ → ℂ) (n : ℕ) : ℝ := ‖hFac g n‖ / (n : ℝ) ^ ((2 : ℝ) / 3)

theorem wt_nonneg (g : ℕ → ℂ) (n : ℕ) : 0 ≤ wt g n := by
  unfold wt; positivity

theorem wt_zero (g : ℕ → ℂ) : wt g 0 = 0 := by
  have h : hFac g 0 = 0 := (hAF g).map_zero
  simp [wt, h]

theorem wt_one (g : ℕ → ℂ) (hg : g 1 = 1) : wt g 1 = 1 := by
  simp [wt, fac_apply_one g hg]

theorem wt_mul (g : ℕ → ℂ) (hg : IsMultiplicative g) {m n : ℕ} (hmn : Nat.Coprime m n) :
    wt g (m * n) = wt g m * wt g n := by
  by_cases hm : m = 0
  · subst hm
    rw [Nat.coprime_zero_left] at hmn
    subst hmn
    rw [zero_mul, wt_zero, zero_mul]
  by_cases hn : n = 0
  · subst hn
    rw [Nat.coprime_zero_right] at hmn
    subst hmn
    rw [mul_zero, wt_zero, mul_zero]
  have h := (fac_mult g hg).2 m n (Nat.one_le_iff_ne_zero.mpr hm)
    (Nat.one_le_iff_ne_zero.mpr hn) hmn
  unfold wt
  rw [h, norm_mul, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity),
    div_mul_div_comm]

theorem ratio_le (p : ℕ) (hp : Nat.Prime p) : (p : ℝ) ^ (-((2 : ℝ) / 3)) ≤ 2 / 3 := by
  have h32 : (3 / 2 : ℝ) ≤ 2 ^ ((2 : ℝ) / 3) := by
    have h3 : ((3 / 2 : ℝ) ^ (3 : ℕ)) ≤ (2 ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast (2 ^ ((2 : ℝ) / 3)) 3, ← Real.rpow_mul (by norm_num),
        show (2 : ℝ) / 3 * ((3 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h3
  have h2 : (p : ℝ) ^ (-((2 : ℝ) / 3)) ≤ (2 : ℝ) ^ (-((2 : ℝ) / 3)) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hp.two_le) (by norm_num)
  refine h2.trans ?_
  rw [Real.rpow_neg (by norm_num), inv_le_comm₀ (by positivity) (by norm_num)]
  calc ((2 : ℝ) / 3)⁻¹ = 3 / 2 := by norm_num
    _ ≤ _ := h32

theorem wt_prime_pow (g : ℕ → ℂ) (p : ℕ) (hp : Nat.Prime p) (n : ℕ) :
    wt g (p ^ n) = ‖hFac g (p ^ n)‖ * ((p : ℝ) ^ (-((2 : ℝ) / 3))) ^ n := by
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have h : ((p ^ n : ℕ) : ℝ) ^ ((2 : ℝ) / 3) = ((p : ℝ) ^ ((2 : ℝ) / 3)) ^ n := by
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hp0, mul_comm,
      Real.rpow_mul hp0, Real.rpow_natCast]
  unfold wt
  rw [h, Real.rpow_neg hp0, inv_pow, div_eq_mul_inv]

theorem norm_hFac_prime_pow_le (g : ℕ → ℂ) (hg : IsMultiplicative g)
    (hu : ∀ n : ℕ, 1 ≤ n → ‖g n‖ = 1) (p : ℕ) (hp : Nat.Prime p) (n : ℕ) :
    ‖hFac g (p ^ n)‖ ≤ 2 := by
  match n with
  | 0 => rw [pow_zero, fac_apply_one g hg.1, norm_one]; norm_num
  | 1 => rw [pow_one, fac_prime g p hp hg.1, norm_zero]; norm_num
  | k + 2 => exact fac_norm_prime_pow g hu p hp (k + 2) (by omega)

theorem wt_prime_pow_le (g : ℕ → ℂ) (hg : IsMultiplicative g)
    (hu : ∀ n : ℕ, 1 ≤ n → ‖g n‖ = 1) (p : ℕ) (hp : Nat.Prime p) (n : ℕ) :
    wt g (p ^ n) ≤ 2 * ((p : ℝ) ^ (-((2 : ℝ) / 3))) ^ n := by
  rw [wt_prime_pow g p hp]
  exact mul_le_mul_of_nonneg_right (norm_hFac_prime_pow_le g hg hu p hp n) (by positivity)

theorem summable_wt_prime_pow (g : ℕ → ℂ) (hg : IsMultiplicative g)
    (hu : ∀ n : ℕ, 1 ≤ n → ‖g n‖ = 1) (p : ℕ) (hp : Nat.Prime p) :
    Summable (fun n : ℕ => wt g (p ^ n)) := by
  have hr1 : (p : ℝ) ^ (-((2 : ℝ) / 3)) < 1 := (ratio_le p hp).trans_lt (by norm_num)
  refine Summable.of_nonneg_of_le (fun n => wt_nonneg g _)
    (fun n => wt_prime_pow_le g hg hu p hp n) ?_
  exact (summable_geometric_of_lt_one (by positivity) hr1).mul_left 2

attribute [local irreducible] wt hFac in
theorem local_factor_le (g : ℕ → ℂ) (hg : IsMultiplicative g)
    (hu : ∀ n : ℕ, 1 ≤ n → ‖g n‖ = 1) (p : ℕ) (hp : Nat.Prime p) :
    ∑' n : ℕ, wt g (p ^ n) ≤ 1 + 6 * (1 / (p : ℝ) ^ ((4 : ℝ) / 3)) := by
  set r : ℝ := (p : ℝ) ^ (-((2 : ℝ) / 3)) with hr
  have hr0 : 0 ≤ r := by positivity
  have hr23 : r ≤ 2 / 3 := ratio_le p hp
  have hr1 : r < 1 := hr23.trans_lt (by norm_num)
  have hs := summable_wt_prime_pow g hg hu p hp
  have hsplit := sum_add_tsum_nat_add 2 hs
  have hs2 : Summable (fun n : ℕ => wt g (p ^ (n + 2))) :=
    (summable_nat_add_iff (f := fun n : ℕ => wt g (p ^ n)) 2).mpr hs
  have htail : ∑' n : ℕ, wt g (p ^ (n + 2)) ≤ ∑' n : ℕ, 2 * r ^ 2 * r ^ n := by
    refine tsum_le_tsum (fun n => ?_) hs2
      ((summable_geometric_of_lt_one hr0 hr1).mul_left _)
    refine (wt_prime_pow_le g hg hu p hp (n + 2)).trans_eq ?_
    rw [← hr, pow_add]
    ring
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1] at htail
  have h01 : ∑ i ∈ Finset.range 2, wt g (p ^ i) = 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, wt_one g hg.1]
    have h : wt g p = 0 := by simp [wt, fac_prime g p hp hg.1]
    rw [h, add_zero]
  have hinv : (1 - r)⁻¹ ≤ 3 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hr2 : r ^ 2 = 1 / (p : ℝ) ^ ((4 : ℝ) / 3) := by
    have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hp0, one_div, ← Real.rpow_neg hp0]
    norm_num
  rw [← hsplit, h01, ← hr2]
  have hb : 2 * r ^ 2 * (1 - r)⁻¹ ≤ 6 * r ^ 2 := by
    have := mul_le_mul_of_nonneg_left hinv (show (0 : ℝ) ≤ 2 * r ^ 2 by positivity)
    linarith
  linarith

theorem euler_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (g : ℕ → ℂ), IsMultiplicative g → (∀ n : ℕ, 1 ≤ n → ‖g n‖ = 1) →
      ∀ N : ℕ, ∑ d ∈ Finset.Icc 1 N, ‖hFac g d‖ / (d : ℝ) ^ ((2 : ℝ) / 3) ≤ C := by
  have hS : Summable (fun n : ℕ => 1 / (n : ℝ) ^ ((4 : ℝ) / 3)) :=
    Real.summable_one_div_nat_rpow.mpr (by norm_num)
  have hS0 : 0 ≤ ∑' n : ℕ, 1 / (n : ℝ) ^ ((4 : ℝ) / 3) := tsum_nonneg (fun n => by positivity)
  refine ⟨Real.exp (6 * ∑' n : ℕ, 1 / (n : ℝ) ^ ((4 : ℝ) / 3)),
    Real.one_le_exp (by positivity), ?_⟩
  intro g hg hu N
  have hnorm : ∀ {p : ℕ}, p.Prime → Summable (fun n : ℕ => ‖wt g (p ^ n)‖) := by
    intro p hp
    simp only [Real.norm_of_nonneg (wt_nonneg g _)]
    exact summable_wt_prime_pow g hg hu p hp
  obtain ⟨hsum, hprod⟩ := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    (f := wt g) (wt_one g hg.1) (fun {m n} h => wt_mul g hg h) hnorm (N + 1)
  have hsum' : Summable (fun m : (N + 1).smoothNumbers => wt g m) := by
    simpa only [Real.norm_of_nonneg (wt_nonneg g _)] using hsum
  have hmem : ∀ d ∈ Finset.Icc 1 N, d ∈ (N + 1).smoothNumbers := by
    intro d hd
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hd
    exact Nat.mem_smoothNumbers_of_lt h1 (by omega)
  classical
  have hle : ∑ d ∈ Finset.Icc 1 N, wt g d ≤ ∑' m : (N + 1).smoothNumbers, wt g m := by
    rw [← Finset.sum_subtype_of_mem (p := fun d => d ∈ (N + 1).smoothNumbers) (wt g) hmem]
    exact sum_le_tsum _ (fun m _ => wt_nonneg g _) hsum'
  rw [hprod.tsum_eq] at hle
  refine hle.trans ?_
  have hfac : ∏ p ∈ (N + 1).primesBelow, ∑' n : ℕ, wt g (p ^ n)
      ≤ ∏ p ∈ (N + 1).primesBelow, Real.exp (6 * (1 / (p : ℝ) ^ ((4 : ℝ) / 3))) := by
    refine Finset.prod_le_prod (fun p _ => tsum_nonneg (fun n => wt_nonneg g _)) (fun p hp => ?_)
    have hpp : p.Prime := (Nat.mem_primesBelow.mp hp).2
    refine (local_factor_le g hg hu p hpp).trans ?_
    rw [add_comm]
    exact Real.add_one_le_exp _
  refine hfac.trans ?_
  rw [← Real.exp_sum, Real.exp_le_exp, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact sum_le_tsum _ (fun n _ => by positivity) hS

end ErdosDiscrepancy.Impl.LogAveragedElliott.CMReduction.EulerBound
