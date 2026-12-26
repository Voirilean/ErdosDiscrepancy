import ErdosDiscrepancy.Impl.BorweinChoiCoons.Basic

/-!
# Lemmas for the equidistribution step of §4

Euler products at `σ = 1 + 1/log X`, the prime sum `∑_p p^{-σ}` and its tail above `X`,
Abel summation for characters, and the reduction of a residue class to characters.
-/

noncomputable section

open scoped BigOperators Classical
open ErdosDiscrepancy.Specs.Statements

namespace ErdosDiscrepancy.Impl.BorweinChoiCoons

namespace Equi

/-! ### Dirichlet terms and the Euler product -/

/-- `n ↦ f n / n^σ` for completely multiplicative `f`, as a monoid-with-zero hom. -/
def term (f : ℕ → ℂ) (hf : IsCompletelyMultiplicative f) {σ : ℝ} (hσ : σ ≠ 0) : ℕ →*₀ ℂ where
  toFun n := f n / (((n : ℝ) ^ σ : ℝ) : ℂ)
  map_zero' := by simp [Real.zero_rpow hσ]
  map_one' := by simp [hf.1]
  map_mul' m n := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [Real.zero_rpow hσ]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Real.zero_rpow hσ]
    simp only [hf.2 m n hm hn, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n), Complex.ofReal_mul]
    rw [div_mul_div_comm]

theorem term_apply {f : ℕ → ℂ} (hf : IsCompletelyMultiplicative f) {σ : ℝ} (hσ : σ ≠ 0) (n : ℕ) :
    term f hf hσ n = f n / (((n : ℝ) ^ σ : ℝ) : ℂ) := rfl

theorem norm_div_rpow_le {f : ℕ → ℂ} (hb : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) {σ : ℝ} (hσ : σ ≠ 0)
    (n : ℕ) : ‖f n / (((n : ℝ) ^ σ : ℝ) : ℂ)‖ ≤ ((n : ℝ) ^ σ)⁻¹ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Real.zero_rpow hσ]
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity) (hb n hn)

theorem summable_inv_rpow {σ : ℝ} (hσ : 1 < σ) : Summable (fun n : ℕ => ((n : ℝ) ^ σ)⁻¹) :=
  Real.summable_nat_rpow_inv.mpr hσ

theorem summable_norm_div {f : ℕ → ℂ} (hb : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => ‖f n / (((n : ℝ) ^ σ : ℝ) : ℂ)‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_div_rpow_le hb (by linarith))
    (summable_inv_rpow hσ)

/-- The weight `p^{-σ}`. -/
def w (σ : ℝ) (p : Nat.Primes) : ℝ := (((p : ℕ) : ℝ) ^ σ)⁻¹

theorem w_nonneg (σ : ℝ) (p : Nat.Primes) : 0 ≤ w σ p := by
  unfold w; positivity

theorem w_le_inv {σ : ℝ} (hσ : 1 ≤ σ) (p : Nat.Primes) : w σ p ≤ (((p : ℕ) : ℝ))⁻¹ := by
  have h2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.2.two_le
  have h : ((p : ℕ) : ℝ) ≤ ((p : ℕ) : ℝ) ^ σ := by
    calc ((p : ℕ) : ℝ) = ((p : ℕ) : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) hσ
  exact inv_anti₀ (by linarith) h

theorem w_le_half {σ : ℝ} (hσ : 1 ≤ σ) (p : Nat.Primes) : w σ p ≤ 2⁻¹ := by
  have h2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.2.two_le
  exact (w_le_inv hσ p).trans (inv_anti₀ (by norm_num) h2)

theorem summable_w {σ : ℝ} (hσ : 1 < σ) : Summable (w σ) :=
  (summable_inv_rpow hσ).comp_injective Nat.Primes.coe_nat_injective

theorem norm_term_prime_le {f : ℕ → ℂ} (hf : IsCompletelyMultiplicative f)
    (hb : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) {σ : ℝ} (hσ : σ ≠ 0) (p : Nat.Primes) :
    ‖term f hf hσ p‖ ≤ w σ p :=
  norm_div_rpow_le hb hσ p

theorem summable_term_prime {f : ℕ → ℂ} (hf : IsCompletelyMultiplicative f)
    (hb : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) {σ : ℝ} (hσ0 : σ ≠ 0) (hσ : 1 < σ) :
    Summable (fun p : Nat.Primes => term f hf hσ0 p) :=
  Summable.of_norm_bounded _ (summable_w hσ) (norm_term_prime_le hf hb hσ0)

/-- `∑_p -log(1 - f(p) p^{-σ})`. -/
def logSum (f : ℕ → ℂ) (hf : IsCompletelyMultiplicative f) {σ : ℝ} (hσ : σ ≠ 0) : ℂ :=
  ∑' p : Nat.Primes, -Complex.log (1 - term f hf hσ p)

theorem exp_logSum {f : ℕ → ℂ} (hf : IsCompletelyMultiplicative f)
    (hb : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) {σ : ℝ} (hσ0 : σ ≠ 0) (hσ : 1 < σ) :
    Complex.exp (logSum f hf hσ0) = ∑' n : ℕ, f n / (((n : ℝ) ^ σ : ℝ) : ℂ) :=
  EulerProduct.exp_tsum_primes_log_eq_tsum (f := term f hf hσ0) (summable_norm_div hb hσ)

theorem norm_neg_log_sub_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖-Complex.log (1 - z) - z‖ ≤ ‖z‖ ^ 2 := by
  have h := Complex.norm_log_one_add_sub_self_le (z := -z) (by rw [norm_neg]; linarith)
  rw [norm_neg, ← sub_eq_add_neg, sub_neg_eq_add] at h
  have e : -Complex.log (1 - z) - z = -(Complex.log (1 - z) + z) := by ring
  rw [e, norm_neg]
  refine h.trans ?_
  have h1 : (1 - ‖z‖)⁻¹ ≤ 2 := by
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) (by linarith : (1 : ℝ) / 2 ≤ 1 - ‖z‖)
    simpa using this
  have h2 : 0 ≤ ‖z‖ ^ 2 := sq_nonneg _
  nlinarith

theorem tsum_inv_sq_primes_le : (∑' p : Nat.Primes, ((((p : ℕ) : ℝ)) ^ 2)⁻¹) ≤ 3 := by
  have hN : HasSum (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) (Real.pi ^ 2 / 6) := by
    simpa [one_div] using hasSum_zeta_two
  have h1 : (∑' p : Nat.Primes, ((((p : ℕ) : ℝ)) ^ 2)⁻¹) ≤ ∑' n : ℕ, ((n : ℝ) ^ 2)⁻¹ :=
    tsum_le_tsum_of_inj (fun p : Nat.Primes => (p : ℕ)) Nat.Primes.coe_nat_injective
      (fun _ _ => by positivity) (fun _ => le_rfl)
      (hN.summable.comp_injective Nat.Primes.coe_nat_injective) hN.summable
  rw [hN.tsum_eq] at h1
  have hpi : Real.pi ^ 2 ≤ 16 := by
    have := Real.pi_le_four
    have := Real.pi_pos
    nlinarith
  linarith

theorem norm_logSum_sub_le {f : ℕ → ℂ} (hf : IsCompletelyMultiplicative f)
    (hb : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) {σ : ℝ} (hσ0 : σ ≠ 0) (hσ : 1 < σ) :
    ‖logSum f hf hσ0 - ∑' p : Nat.Primes, term f hf hσ0 p‖ ≤ 3 := by
  have hE : ∀ p : Nat.Primes, ‖-Complex.log (1 - term f hf hσ0 p) - term f hf hσ0 p‖
      ≤ ((((p : ℕ) : ℝ)) ^ 2)⁻¹ := by
    intro p
    have h1 := norm_term_prime_le hf hb hσ0 p
    refine (norm_neg_log_sub_le (h1.trans ((w_le_half hσ.le p).trans (by norm_num)))).trans ?_
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (h1.trans (w_le_inv hσ.le p)) 2
    rwa [inv_pow] at h2
  have hsq : Summable (fun p : Nat.Primes => ((((p : ℕ) : ℝ)) ^ 2)⁻¹) := by
    have : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) := by
      simpa [one_div] using hasSum_zeta_two.summable
    exact this.comp_injective Nat.Primes.coe_nat_injective
  have hEs : Summable (fun p : Nat.Primes =>
      -Complex.log (1 - term f hf hσ0 p) - term f hf hσ0 p) :=
    Summable.of_norm_bounded _ hsq hE
  have ht := summable_term_prime hf hb hσ0 hσ
  have hL : Summable (fun p : Nat.Primes => -Complex.log (1 - term f hf hσ0 p)) := by
    have := hEs.add ht
    simpa only [sub_add_cancel] using this
  have e : logSum f hf hσ0 - ∑' p : Nat.Primes, term f hf hσ0 p
      = ∑' p : Nat.Primes, (-Complex.log (1 - term f hf hσ0 p) - term f hf hσ0 p) :=
    (tsum_sub hL ht).symm
  rw [e]
  have hn : Summable (fun p : Nat.Primes =>
      ‖-Complex.log (1 - term f hf hσ0 p) - term f hf hσ0 p‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hE hsq
  exact (norm_tsum_le_tsum_norm hn).trans ((tsum_le_tsum hE hn hsq).trans tsum_inv_sq_primes_le)

/-! ### `ζ` and the prime sum `∑_p p^{-σ}` -/

/-- `ζ(σ)` as a real series (the `n = 0` term vanishes). -/
def Z (σ : ℝ) : ℝ := ∑' n : ℕ, ((n : ℝ) ^ σ)⁻¹

theorem sum_range_succ_eq {σ : ℝ} (hσ : σ ≠ 0) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), ((n : ℝ) ^ σ)⁻¹
      = ∑ i ∈ Finset.range N, (((i + 1 : ℕ) : ℝ) ^ σ)⁻¹ := by
  rw [Finset.sum_range_succ']
  simp [Real.zero_rpow hσ]

theorem integral_neg_rpow {σ : ℝ} (hσ : 1 < σ) (N : ℕ) :
    ∫ x in (1 : ℝ)..1 + N, x ^ (-σ) = (1 - (1 + (N : ℝ)) ^ (-(σ - 1))) / (σ - 1) := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  rw [integral_rpow]
  · rw [Real.one_rpow]
    have e : -σ + 1 = -(σ - 1) := by ring
    rw [e, div_neg, ← neg_div, neg_sub]
  · right
    refine ⟨by intro h; linarith, ?_⟩
    rw [Set.uIcc_of_le (by linarith)]
    intro h
    exact absurd h.1 (by norm_num)

theorem antitoneOn_neg_rpow {σ : ℝ} (hσ : 0 ≤ σ) (a b : ℝ) (ha : 0 < a) :
    AntitoneOn (fun x : ℝ => x ^ (-σ)) (Set.Icc a b) := by
  intro x hx y _ hxy
  exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le ha hx.1) hxy (by linarith)

theorem Z_lower {σ : ℝ} (hσ : 1 < σ) : (σ - 1)⁻¹ ≤ Z σ := by
  have hs := summable_inv_rpow hσ
  have key : ∀ N : ℕ, (1 - (1 + (N : ℝ)) ^ (-(σ - 1))) / (σ - 1) ≤ Z σ := by
    intro N
    rw [← integral_neg_rpow hσ N]
    have h := (antitoneOn_neg_rpow (σ := σ) (by linarith) 1 (1 + (N : ℝ)) one_pos).integral_le_sum
    refine h.trans ?_
    have e : ∑ i ∈ Finset.range N, (1 + (i : ℝ)) ^ (-σ)
        = ∑ n ∈ Finset.range (N + 1), ((n : ℝ) ^ σ)⁻¹ := by
      rw [sum_range_succ_eq (by linarith)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.rpow_neg (by positivity)]
      push_cast
      rw [add_comm]
    rw [e]
    exact sum_le_tsum _ (fun n _ => by positivity) hs
  have htend : Filter.Tendsto (fun N : ℕ => (1 - (1 + (N : ℝ)) ^ (-(σ - 1))) / (σ - 1))
      Filter.atTop (nhds ((1 - 0) / (σ - 1))) := by
    refine Filter.Tendsto.div_const (Filter.Tendsto.const_sub _ ?_) _
    have h1 : Filter.Tendsto (fun N : ℕ => (1 : ℝ) + N) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
    exact (tendsto_rpow_neg_atTop (by linarith)).comp h1
  have := le_of_tendsto' htend key
  simpa [one_div] using this

theorem Z_upper {σ : ℝ} (hσ : 1 < σ) : Z σ ≤ 1 + (σ - 1)⁻¹ := by
  have hu : 0 < σ - 1 := by linarith
  refine Real.tsum_le_of_sum_range_le (fun n => by positivity) fun M => ?_
  have h2 : ∑ n ∈ Finset.range M, ((n : ℝ) ^ σ)⁻¹
      ≤ ∑ n ∈ Finset.range (M + 2), ((n : ℝ) ^ σ)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun _ _ _ => by positivity)
  refine h2.trans ?_
  rw [sum_range_succ_eq (by linarith) (M + 1), Finset.sum_range_succ']
  have h := (antitoneOn_neg_rpow (σ := σ) (by linarith) 1 (1 + (M : ℝ)) one_pos).sum_le_integral
  rw [integral_neg_rpow hσ M] at h
  have e : ∑ i ∈ Finset.range M, (((i + 1 + 1 : ℕ) : ℝ) ^ σ)⁻¹
      = ∑ i ∈ Finset.range M, (1 + ((i + 1 : ℕ) : ℝ)) ^ (-σ) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.rpow_neg (by positivity)]
    push_cast
    ring_nf
  have h1 : (((0 + 1 : ℕ) : ℝ) ^ σ)⁻¹ = 1 := by simp
  rw [e, h1]
  have h3 : (1 - (1 + (M : ℝ)) ^ (-(σ - 1))) / (σ - 1) ≤ (σ - 1)⁻¹ := by
    rw [div_eq_mul_inv]
    refine mul_le_of_le_one_left (inv_nonneg.mpr hu.le) ?_
    have : 0 ≤ (1 + (M : ℝ)) ^ (-(σ - 1)) := Real.rpow_nonneg (by positivity) _
    linarith
  linarith

/-- `∑_p p^{-σ}`. -/
def P (σ : ℝ) : ℝ := ∑' p : Nat.Primes, w σ p

theorem one_isCM : IsCompletelyMultiplicative (fun _ => (1 : ℂ)) :=
  ⟨rfl, fun _ _ _ _ => (one_mul 1).symm⟩

theorem abs_log_Z_sub_P_le {σ : ℝ} (hσ : 1 < σ) : |Real.log (Z σ) - P σ| ≤ 3 := by
  have hσ0 : σ ≠ 0 := by linarith
  have hb : ∀ n : ℕ, 1 ≤ n → ‖(fun _ => (1 : ℂ)) n‖ ≤ 1 := fun _ _ => by simp
  have hexp := exp_logSum one_isCM hb hσ0 hσ
  have hZc : ∑' n : ℕ, (1 : ℂ) / (((n : ℝ) ^ σ : ℝ) : ℂ) = ((Z σ : ℝ) : ℂ) := by
    rw [Z, Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    rw [Complex.ofReal_inv, one_div]
  have hPc : ∑' p : Nat.Primes, term (fun _ => (1 : ℂ)) one_isCM hσ0 p = ((P σ : ℝ) : ℂ) := by
    rw [P, Complex.ofReal_tsum]
    refine tsum_congr fun p => ?_
    rw [term_apply, w, Complex.ofReal_inv, one_div]
  have hZpos : 0 < Z σ := lt_of_lt_of_le (inv_pos.mpr (by linarith)) (Z_lower hσ)
  have hre : Real.log (Z σ) = (logSum (fun _ => (1 : ℂ)) one_isCM hσ0).re := by
    have h := congrArg Complex.abs (hexp.trans hZc)
    rw [Complex.abs_exp, Complex.abs_ofReal, abs_of_pos hZpos] at h
    rw [← h, Real.log_exp]
  have h3 := norm_logSum_sub_le one_isCM hb hσ0 hσ
  rw [hPc] at h3
  have h4 := (Complex.abs_re_le_abs _).trans (le_of_eq (Complex.norm_eq_abs _).symm) |>.trans h3
  rwa [Complex.sub_re, Complex.ofReal_re, ← hre] at h4

/-! ### The primes above `X` -/

theorem card_primes_block {Y : ℝ} (hY : 3 ≤ Y) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ Y < p ∧ (p : ℝ) ≤ 2 * Y) :
    (s.card : ℝ) * Real.log Y ≤ 2 * Y * Real.log 4 := by
  have hY0 : (0 : ℝ) < Y := by linarith
  have hsub : s ⊆ (Finset.range (⌊2 * Y⌋₊ + 1)).filter Nat.Prime := by
    intro p hp
    have h := hs p hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ?_), h.1⟩
    exact Nat.le_floor h.2.2
  have h1 : ∏ p ∈ s, p ≤ 4 ^ ⌊2 * Y⌋₊ := by
    refine le_trans ?_ (primorial_le_4_pow ⌊2 * Y⌋₊)
    exact Finset.prod_le_prod_of_subset_of_one_le' hsub
      (fun p hp _ => (Finset.mem_filter.mp hp).2.one_le)
  have h2 : Y ^ s.card ≤ ∏ p ∈ s, (p : ℝ) := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => hY0.le) (fun p hp => (hs p hp).2.1.le)
  have h3 : Y ^ s.card ≤ (4 : ℝ) ^ ⌊2 * Y⌋₊ := by
    refine h2.trans ?_
    have h1' := (Nat.cast_le (α := ℝ)).mpr h1
    rwa [Nat.cast_prod, Nat.cast_pow, Nat.cast_ofNat] at h1'
  have h4 := Real.log_le_log (pow_pos hY0 _) h3
  rw [Real.log_pow, Real.log_pow] at h4
  refine h4.trans ?_
  refine mul_le_mul_of_nonneg_right (Nat.floor_le (by linarith)) (Real.log_nonneg (by norm_num))

theorem sum_primes_block {X : ℝ} (hX : 3 ≤ X) (j : ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ X * 2 ^ j < p ∧ (p : ℝ) ≤ X * 2 ^ (j + 1)) :
    ∑ p ∈ s, ((p : ℝ) ^ (1 + 1 / Real.log X))⁻¹
      ≤ 2 * Real.log 4 * Real.exp (-1) / Real.log X * ((2 : ℝ) ^ (-(1 / Real.log X))) ^ j := by
  set u : ℝ := 1 / Real.log X with hu
  set Y : ℝ := X * 2 ^ j with hYdef
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have hu0 : 0 < u := by positivity
  have hX0 : (0 : ℝ) < X := by linarith
  have h2j : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have hY : 3 ≤ Y := le_trans hX (le_mul_of_one_le_right hX0.le h2j)
  have hY0 : 0 < Y := by linarith
  have hlogY : Real.log X ≤ Real.log Y :=
    Real.log_le_log hX0 (le_mul_of_one_le_right hX0.le h2j)
  have hcard := card_primes_block hY s (fun p hp => by
    have h := hs p hp
    refine ⟨h.1, h.2.1, h.2.2.trans_eq ?_⟩
    rw [hYdef, pow_succ]; ring)
  have h1 : ∑ p ∈ s, ((p : ℝ) ^ (1 + u))⁻¹ ≤ (s.card : ℝ) * (Y ^ (1 + u))⁻¹ := by
    have : ∀ p ∈ s, ((p : ℝ) ^ (1 + u))⁻¹ ≤ (Y ^ (1 + u))⁻¹ := by
      intro p hp
      exact inv_anti₀ (Real.rpow_pos_of_pos hY0 _)
        (Real.rpow_le_rpow hY0.le (hs p hp).2.1.le (by linarith))
    simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul s _ _ this
  have h2 : (s.card : ℝ) ≤ 2 * Y * Real.log 4 / Real.log X := by
    rw [le_div_iff₀ hlogX]
    exact le_trans (mul_le_mul_of_nonneg_left hlogY (Nat.cast_nonneg _)) hcard
  have h3 : (Y ^ (1 + u))⁻¹ = Y⁻¹ * Y ^ (-u) := by
    rw [Real.rpow_add hY0, Real.rpow_one, mul_inv, Real.rpow_neg hY0.le]
  have h4 : Y ^ (-u) = Real.exp (-1) * ((2 : ℝ) ^ (-u)) ^ j := by
    rw [hYdef, Real.mul_rpow hX0.le (by positivity)]
    congr 1
    · rw [Real.rpow_def_of_pos hX0]
      congr 1
      rw [hu]; field_simp
    · rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
        Real.rpow_mul (by norm_num), Real.rpow_natCast]
  refine h1.trans ?_
  refine (mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr (Real.rpow_nonneg hY0.le _))).trans
    (le_of_eq ?_)
  rw [h3, h4]
  field_simp
  ring

theorem sum_primes_above {X : ℝ} (hX : 3 ≤ X) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    (N : ℕ) :
    ∑ p ∈ s.filter (fun p : ℕ => X < p ∧ (p : ℝ) ≤ X * 2 ^ N),
        ((p : ℝ) ^ (1 + 1 / Real.log X))⁻¹
      ≤ ∑ j ∈ Finset.range N, 2 * Real.log 4 * Real.exp (-1) / Real.log X
          * ((2 : ℝ) ^ (-(1 / Real.log X))) ^ j := by
  induction N with
  | zero =>
    rw [Finset.filter_false_of_mem, Finset.sum_empty, Finset.range_zero, Finset.sum_empty]
    intro p _ h
    rw [pow_zero, mul_one] at h
    exact absurd h.1 (not_lt.mpr h.2)
  | succ N ih =>
    have hsub : s.filter (fun p : ℕ => X < p ∧ (p : ℝ) ≤ X * 2 ^ (N + 1))
        ⊆ s.filter (fun p : ℕ => X < p ∧ (p : ℝ) ≤ X * 2 ^ N)
          ∪ s.filter (fun p : ℕ => X * 2 ^ N < p ∧ (p : ℝ) ≤ X * 2 ^ (N + 1)) := by
      intro p hp
      rw [Finset.mem_filter] at hp
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases le_or_lt (p : ℝ) (X * 2 ^ N) with h | h
      · exact Or.inl ⟨hp.1, hp.2.1, h⟩
      · exact Or.inr ⟨hp.1, h, hp.2.2⟩
    have hnn : ∀ p : ℕ, 0 ≤ ((p : ℝ) ^ (1 + 1 / Real.log X))⁻¹ := fun p => by positivity
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hnn p)).trans ?_
    have hu := Finset.sum_union_inter (s₁ := s.filter (fun p : ℕ => X < p ∧ (p : ℝ) ≤ X * 2 ^ N))
      (s₂ := s.filter (fun p : ℕ => X * 2 ^ N < p ∧ (p : ℝ) ≤ X * 2 ^ (N + 1)))
      (f := fun p : ℕ => ((p : ℝ) ^ (1 + 1 / Real.log X))⁻¹)
    have hi : 0 ≤ ∑ p ∈ s.filter (fun p : ℕ => X < p ∧ (p : ℝ) ≤ X * 2 ^ N)
        ∩ s.filter (fun p : ℕ => X * 2 ^ N < p ∧ (p : ℝ) ≤ X * 2 ^ (N + 1)),
        ((p : ℝ) ^ (1 + 1 / Real.log X))⁻¹ := Finset.sum_nonneg (fun p _ => hnn p)
    have hb := sum_primes_block hX N
      (s.filter (fun p : ℕ => X * 2 ^ N < p ∧ (p : ℝ) ≤ X * 2 ^ (N + 1)))
      (fun p hp => by
        rw [Finset.mem_filter] at hp
        exact ⟨hs p hp.1, hp.2⟩)
    rw [Finset.sum_range_succ]
    linarith

theorem geom_le {X : ℝ} (hX : 3 ≤ X) (N : ℕ) :
    ∑ j ∈ Finset.range N, 2 * Real.log 4 * Real.exp (-1) / Real.log X
        * ((2 : ℝ) ^ (-(1 / Real.log X))) ^ j ≤ 3 := by
  have hlogX : 1 < Real.log X := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hlogX0 : 0 < Real.log X := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set ρ : ℝ := (2 : ℝ) ^ (-(1 / Real.log X)) with hρ
  set x : ℝ := Real.log 2 / Real.log X with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 := by
    rw [hx, div_le_one hlogX0]
    have := Real.log_two_lt_d9
    linarith
  have hρx : ρ = Real.exp (-x) := by
    rw [hρ, Real.rpow_def_of_pos (by norm_num), hx]
    congr 1
    ring
  have hρ0 : 0 ≤ ρ := by rw [hρx]; positivity
  have hρ1 : ρ ≤ 1 - x / 2 := by
    have h1 : x + 1 ≤ Real.exp x := Real.add_one_le_exp x
    have h2 : Real.exp (-x) ≤ (x + 1)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (by linarith) h1
    have h3 : (x + 1)⁻¹ ≤ 1 - x / 2 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      nlinarith
    rw [hρx]
    exact h2.trans h3
  have hρlt : ρ < 1 := by linarith
  have hgeo : ∑ j ∈ Finset.range N, ρ ^ j ≤ 2 / x := by
    have h := geom_sum_mul_neg ρ N
    have h1 : (∑ j ∈ Finset.range N, ρ ^ j) * (x / 2) ≤ 1 := by
      have h2 : (∑ j ∈ Finset.range N, ρ ^ j) * (x / 2)
          ≤ (∑ j ∈ Finset.range N, ρ ^ j) * (1 - ρ) :=
        mul_le_mul_of_nonneg_left (by linarith)
          (Finset.sum_nonneg fun j _ => pow_nonneg hρ0 j)
      have h3 : 0 ≤ ρ ^ N := pow_nonneg hρ0 N
      linarith
    rw [le_div_iff₀ hx0]
    nlinarith
  rw [← Finset.mul_sum]
  have hc : 0 ≤ 2 * Real.log 4 * Real.exp (-1) / Real.log X := by
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    positivity
  refine (mul_le_mul_of_nonneg_left hgeo hc).trans ?_
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    have : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [this, Real.log_pow]; norm_num
  have e : 2 * Real.log 4 * Real.exp (-1) / Real.log X * (2 / x) = 8 * Real.exp (-1) := by
    rw [h4, hx]
    field_simp
    ring
  rw [e, Real.exp_neg]
  have h5 := Real.exp_one_gt_d9
  rw [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos 1)]
  linarith

/-- The primes above `X` carry bounded mass at `σ = 1 + 1/log X`. -/
theorem tail_le {X : ℝ} (hX : 3 ≤ X) :
    (∑' p : Nat.Primes, if X < ((p : ℕ) : ℝ) then w (1 + 1 / Real.log X) p else 0) ≤ 3 := by
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have hσ : 1 < 1 + 1 / Real.log X := by
    have : 0 < 1 / Real.log X := by positivity
    linarith
  have hsum : Summable (fun p : Nat.Primes =>
      if X < ((p : ℕ) : ℝ) then w (1 + 1 / Real.log X) p else 0) := by
    refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_) (summable_w hσ)
    · split_ifs
      · exact w_nonneg _ _
      · exact le_rfl
    · split_ifs
      · exact le_rfl
      · exact w_nonneg _ _
  refine tsum_le_of_sum_le hsum fun s => ?_
  set s' : Finset ℕ := s.map ⟨Subtype.val, Subtype.val_injective⟩ with hs'
  have hprime : ∀ p ∈ s', p.Prime := by
    intro p hp
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hp
    exact a.2
  have e : ∑ p ∈ s, (if X < ((p : ℕ) : ℝ) then w (1 + 1 / Real.log X) p else 0)
      = ∑ p ∈ s', if X < (p : ℝ) then ((p : ℝ) ^ (1 + 1 / Real.log X))⁻¹ else 0 := by
    rw [hs', Finset.sum_map]
    rfl
  rw [e, ← Finset.sum_filter]
  set N : ℕ := s'.sup id with hN
  have hsub : s'.filter (fun p : ℕ => X < (p : ℝ))
      ⊆ s'.filter (fun p : ℕ => X < p ∧ (p : ℝ) ≤ X * 2 ^ N) := by
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    refine ⟨hp.1, hp.2, ?_⟩
    have h1 : p ≤ N := Finset.le_sup (f := id) hp.1
    have h2 : p ≤ 2 ^ N := le_trans h1 (Nat.lt_two_pow_self).le
    have h3 : (p : ℝ) ≤ 2 ^ N := by exact_mod_cast h2
    exact h3.trans (le_mul_of_one_le_left (by positivity) (by linarith))
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by positivity)).trans ?_
  exact (sum_primes_above hX s' hprime N).trans (geom_le hX N)

/-! ### Characters -/

theorem norm_sum_char_le {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r) (hχ : χ ≠ 1) (M : ℕ) :
    ‖∑ i ∈ Finset.range M, χ ((i + 1 : ℕ) : ZMod r)‖ ≤ r := by
  have hr : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  have hper : ∑ i ∈ Finset.range r, χ ((i + 1 : ℕ) : ZMod r) = 0 := by
    have h1 : ∑ i ∈ Finset.range r, χ ((i + 1 : ℕ) : ZMod r) = ∑ a : ZMod r, χ (a + 1) := by
      refine Finset.sum_nbij' (fun i => (i : ZMod r)) (fun a => a.val) ?_ ?_ ?_ ?_ ?_
      · intro i _; exact Finset.mem_univ _
      · intro a _; exact Finset.mem_range.mpr (ZMod.val_lt a)
      · intro i hi; exact ZMod.val_cast_of_lt (Finset.mem_range.mp hi)
      · intro a _; exact ZMod.natCast_zmod_val a
      · intro i _; simp
    have h2 : ∑ a : ZMod r, χ (a + 1) = ∑ a : ZMod r, χ a :=
      Equiv.sum_comp (Equiv.addRight (1 : ZMod r)) (fun a => χ a)
    rw [h1, h2]
    exact MulChar.sum_eq_zero_of_ne_one hχ
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    by_cases hM : M < r
    · refine (norm_sum_le _ _).trans ?_
      calc ∑ i ∈ Finset.range M, ‖χ ((i + 1 : ℕ) : ZMod r)‖
          ≤ ∑ _i ∈ Finset.range M, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ => DirichletCharacter.norm_le_one χ _
        _ = M := by simp
        _ ≤ r := by exact_mod_cast hM.le
    · obtain ⟨m, rfl⟩ : ∃ m, M = r + m := ⟨M - r, by omega⟩
      rw [Finset.sum_range_add, hper, zero_add]
      have e : ∀ i : ℕ, ((r + i + 1 : ℕ) : ZMod r) = ((i + 1 : ℕ) : ZMod r) := by
        intro i; push_cast; rw [ZMod.natCast_self]; ring
      rw [Finset.sum_congr rfl (fun i _ => by rw [e i])]
      exact ih m (by omega)

theorem norm_sum_mul_le {w' : ℕ → ℝ} {b : ℕ → ℂ} {C : ℝ} (hw : ∀ i, w' (i + 1) ≤ w' i)
    (hw0 : ∀ i, 0 ≤ w' i) (hb : ∀ M, ‖∑ i ∈ Finset.range M, b i‖ ≤ C) (N : ℕ) :
    ‖∑ i ∈ Finset.range N, (w' i : ℂ) * b i‖ ≤ C * w' 0 := by
  have key : ∀ N, ∑ i ∈ Finset.range N, (w' i : ℂ) * b i
      = (w' N : ℂ) * (∑ i ∈ Finset.range N, b i)
        + ∑ i ∈ Finset.range N,
            ((w' i - w' (i + 1) : ℝ) : ℂ) * ∑ j ∈ Finset.range (i + 1), b j := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ (fun i => (w' i : ℂ) * b i), ih,
        Finset.sum_range_succ (fun i =>
          ((w' i - w' (i + 1) : ℝ) : ℂ) * ∑ j ∈ Finset.range (i + 1), b j),
        Finset.sum_range_succ b N]
      push_cast
      ring
  rw [key N]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖(w' N : ℂ) * (∑ i ∈ Finset.range N, b i)‖ ≤ w' N * C := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 N)]
    exact mul_le_mul_of_nonneg_left (hb N) (hw0 N)
  have h2 : ‖∑ i ∈ Finset.range N,
        ((w' i - w' (i + 1) : ℝ) : ℂ) * ∑ j ∈ Finset.range (i + 1), b j‖
      ≤ ∑ i ∈ Finset.range N, (w' i - w' (i + 1)) * C := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (hw i))]
    exact mul_le_mul_of_nonneg_left (hb _) (sub_nonneg.mpr (hw i))
  have h3 : ∑ i ∈ Finset.range N, (w' i - w' (i + 1)) * C = (w' 0 - w' N) * C := by
    rw [← Finset.sum_mul, Finset.sum_range_sub' w']
  linarith [h1, h2, h3, show w' N * C + (w' 0 - w' N) * C = C * w' 0 by ring]

theorem norm_tsum_char_le {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r) (hχ : χ ≠ 1) {σ : ℝ}
    (hσ : 1 < σ) : ‖∑' n : ℕ, χ (n : ZMod r) / (((n : ℝ) ^ σ : ℝ) : ℂ)‖ ≤ r := by
  have hσ0 : σ ≠ 0 := by linarith
  have hs : Summable (fun n : ℕ => χ (n : ZMod r) / (((n : ℝ) ^ σ : ℝ) : ℂ)) :=
    Summable.of_norm (summable_norm_div (f := fun n => χ (n : ZMod r))
      (fun n _ => DirichletCharacter.norm_le_one χ _) hσ)
  rw [tsum_eq_zero_add hs]
  have h0 : χ ((0 : ℕ) : ZMod r) / ((((0 : ℕ) : ℝ) ^ σ : ℝ) : ℂ) = 0 := by
    simp [Real.zero_rpow hσ0]
  rw [h0, zero_add]
  have hs' : Summable (fun i : ℕ =>
      χ ((i + 1 : ℕ) : ZMod r) / ((((i + 1 : ℕ) : ℝ) ^ σ : ℝ) : ℂ)) :=
    (summable_nat_add_iff 1).mpr hs
  refine le_of_tendsto' hs'.hasSum.tendsto_sum_nat.norm fun N => ?_
  have e : ∑ i ∈ Finset.range N,
        χ ((i + 1 : ℕ) : ZMod r) / ((((i + 1 : ℕ) : ℝ) ^ σ : ℝ) : ℂ)
      = ∑ i ∈ Finset.range N,
          (((((i + 1 : ℕ) : ℝ) ^ σ)⁻¹ : ℝ) : ℂ) * χ ((i + 1 : ℕ) : ZMod r) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.ofReal_inv, div_eq_inv_mul]
  rw [e]
  refine (norm_sum_mul_le (w' := fun i : ℕ => (((i + 1 : ℕ) : ℝ) ^ σ)⁻¹)
    (b := fun i => χ ((i + 1 : ℕ) : ZMod r)) (C := r) (fun i => ?_) (fun i => by positivity)
    (norm_sum_char_le χ hχ) N).trans (le_of_eq ?_)
  · refine inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_le_rpow (by positivity) ?_ (by linarith))
    exact_mod_cast Nat.le_succ (i + 1)
  · simp

/-! ### `h` on divisors of `q^k` -/

theorem hFac_eq_one_of_dvd_pow {g : ℕ → ℂ} {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ)
    {d k : ℕ} (hd : d ∣ q ^ k) : hFac g χ t d = 1 := by
  unfold hFac ofPrimes
  rw [Finsupp.prod]
  refine Finset.prod_eq_one fun p hp => ?_
  have h := prime_of_factorization_ne_zero (Finsupp.mem_support_iff.mp hp)
  have hpq : p ∣ q := h.1.dvd_of_dvd_pow (h.2.trans hd)
  rw [hVal, if_pos hpq, one_pow]

/-- Reduction of an arbitrary class to a primitive one. -/
theorem classSum_reduce {h : ℕ → ℂ} (hcm : IsCompletelyMultiplicative h) {σX : ℝ} {X : ℝ}
    (hσX : σX = 1 + 1 / Real.log X) (hσ0 : σX ≠ 0) {d r' b b' : ℕ} (hd : 0 < d)
    (hb : b = d * b') (hhd : h d = 1) :
    classSum h X (d * r') b = (((d : ℝ) ^ σX)⁻¹ : ℝ) * classSum h X r' b' := by
  unfold classSum
  rw [← hσX]
  set F : ℕ → ℂ := fun n =>
    if n % (d * r') = b % (d * r') then h n / (((n : ℝ) ^ σX : ℝ) : ℂ) else 0 with hF
  have hinj : Function.Injective (fun m : ℕ => d * m) :=
    fun a c hac => Nat.eq_of_mul_eq_mul_left hd hac
  have hsupp : Function.support F ⊆ Set.range (fun m : ℕ => d * m) := by
    intro n hn
    rw [Function.mem_support, hF] at hn
    dsimp only at hn
    split_ifs at hn with hc
    · have h1 : n % d = b % d := by
        have := congrArg (· % d) hc
        simpa [Nat.mod_mul_right_mod] using this
      have h2 : b % d = 0 := by rw [hb]; exact Nat.mul_mod_right d b'
      obtain ⟨c, hcn⟩ := Nat.dvd_of_mod_eq_zero (h1.trans h2)
      exact ⟨c, hcn.symm⟩
    · exact absurd rfl hn
  rw [← hinj.tsum_eq hsupp, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  have hiff : (d * m) % (d * r') = b % (d * r') ↔ m % r' = b' % r' := by
    rw [hb, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left]
    exact ⟨fun e => Nat.eq_of_mul_eq_mul_left hd e, fun e => by rw [e]⟩
  simp only [hF]
  by_cases hc : m % r' = b' % r'
  · rw [if_pos (hiff.mpr hc), if_pos hc]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [Real.zero_rpow hσ0]
    rw [hcm.2 d m hd hm, hhd, one_mul, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg d) (Nat.cast_nonneg m), Complex.ofReal_mul,
      Complex.ofReal_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring
  · rw [if_neg (fun e => hc (hiff.mp e)), if_neg hc, mul_zero]

theorem chi_cm {r : ℕ} (χ : DirichletCharacter ℂ r) :
    IsCompletelyMultiplicative (fun n : ℕ => χ (n : ZMod r)) := by
  refine ⟨by simp, fun m n _ _ => ?_⟩
  dsimp only
  rw [Nat.cast_mul, map_mul]

theorem chi_mul_cm {r : ℕ} (χ : DirichletCharacter ℂ r) {h : ℕ → ℂ}
    (hcm : IsCompletelyMultiplicative h) :
    IsCompletelyMultiplicative (fun n : ℕ => χ (n : ZMod r) * h n) := by
  refine ⟨by simp [hcm.1], fun m n hm hn => ?_⟩
  dsimp only
  rw [Nat.cast_mul, map_mul, hcm.2 m n hm hn]
  ring

/-- Orthogonality expansion of a primitive residue class. -/
theorem classSum_expand {h : ℕ → ℂ} (hb : ∀ n : ℕ, 1 ≤ n → ‖h n‖ ≤ 1) {σX X : ℝ}
    (hσX : σX = 1 + 1 / Real.log X) (hσ : 1 < σX) {r' b' : ℕ} [NeZero r']
    (hco : Nat.Coprime b' r') :
    classSum h X r' b' = ((r'.totient : ℂ))⁻¹ *
      ∑ χ : DirichletCharacter ℂ r', χ ((b' : ZMod r')⁻¹) *
        ∑' n : ℕ, χ (n : ZMod r') * h n / (((n : ℝ) ^ σX : ℝ) : ℂ) := by
  have ha : IsUnit ((b' : ZMod r')) := (ZMod.isUnit_iff_coprime b' r').mpr hco
  have htot : ((r'.totient : ℂ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne r'))).ne'
  have hs : ∀ χ : DirichletCharacter ℂ r',
      Summable (fun n : ℕ => χ (n : ZMod r') * h n / (((n : ℝ) ^ σX : ℝ) : ℂ)) := by
    intro χ
    refine Summable.of_norm (summable_norm_div (f := fun n => χ (n : ZMod r') * h n)
      (fun n hn => ?_) hσ)
    rw [norm_mul]
    exact mul_le_one₀ (DirichletCharacter.norm_le_one χ _) (norm_nonneg _) (hb n hn)
  unfold classSum
  rw [← hσX]
  have e1 : ∑ χ : DirichletCharacter ℂ r', χ ((b' : ZMod r')⁻¹) *
        ∑' n : ℕ, χ (n : ZMod r') * h n / (((n : ℝ) ^ σX : ℝ) : ℂ)
      = ∑' n : ℕ, ∑ χ : DirichletCharacter ℂ r', χ ((b' : ZMod r')⁻¹) *
          (χ (n : ZMod r') * h n / (((n : ℝ) ^ σX : ℝ) : ℂ)) := by
    rw [tsum_sum (fun χ _ => (hs χ).mul_left _)]
    exact Finset.sum_congr rfl fun χ _ => tsum_mul_left.symm
  rw [e1, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have e2 : ∑ χ : DirichletCharacter ℂ r', χ ((b' : ZMod r')⁻¹) *
        (χ (n : ZMod r') * h n / (((n : ℝ) ^ σX : ℝ) : ℂ))
      = (∑ χ : DirichletCharacter ℂ r', χ ((b' : ZMod r')⁻¹) * χ (n : ZMod r'))
          * (h n / (((n : ℝ) ^ σX : ℝ) : ℂ)) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun χ _ => by ring
  rw [e2, DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha]
  have hiff : ((b' : ZMod r') = (n : ZMod r')) ↔ n % r' = b' % r' := by
    rw [ZMod.eq_iff_modEq_nat]
    exact eq_comm
  by_cases hc : n % r' = b' % r'
  · rw [if_pos hc, if_pos (hiff.mpr hc), ← mul_assoc, inv_mul_cancel₀ htot, one_mul]
  · rw [if_neg hc, if_neg (fun e => hc (hiff.mp e)), zero_mul, mul_zero]

/-- The principal character removes the Euler factors at the primes dividing the modulus. -/
theorem tsum_principal {h : ℕ → ℂ} (hcm : IsCompletelyMultiplicative h)
    (hb : ∀ n : ℕ, 1 ≤ n → ‖h n‖ ≤ 1) {σ : ℝ} (hσ : 1 < σ) {r' : ℕ} [NeZero r']
    (hh1 : ∀ p : ℕ, p.Prime → p ∣ r' → h p = 1) :
    ∑' n : ℕ, (1 : DirichletCharacter ℂ r') (n : ZMod r') * h n / (((n : ℝ) ^ σ : ℝ) : ℂ)
      = (∑' n : ℕ, h n / (((n : ℝ) ^ σ : ℝ) : ℂ))
          * ((∏ p ∈ r'.primeFactors, (1 - ((p : ℝ) ^ σ)⁻¹) : ℝ) : ℂ) := by
  have hσ0 : σ ≠ 0 := by linarith
  have hr' : r' ≠ 0 := NeZero.ne r'
  have hk := chi_mul_cm (1 : DirichletCharacter ℂ r') hcm
  have hkb : ∀ n : ℕ, 1 ≤ n → ‖(1 : DirichletCharacter ℂ r') (n : ZMod r') * h n‖ ≤ 1 := by
    intro n hn
    rw [norm_mul]
    exact mul_le_one₀ (DirichletCharacter.norm_le_one _ _) (norm_nonneg _) (hb n hn)
  set s : Finset Nat.Primes := r'.primeFactors.subtype Nat.Prime with hsdef
  have hmem : ∀ p : Nat.Primes, p ∈ s ↔ (p : ℕ) ∣ r' := by
    intro p
    rw [hsdef, Finset.mem_subtype, Nat.mem_primeFactors]
    exact ⟨fun hh => hh.2.1, fun hh => ⟨p.2, hh, hr'⟩⟩
  have hunit : ∀ p : Nat.Primes, IsUnit (((p : ℕ)) : ZMod r') ↔ ¬ (p : ℕ) ∣ r' := by
    intro p
    rw [ZMod.isUnit_iff_coprime]
    exact Nat.Prime.coprime_iff_not_dvd p.2
  have hpt : ∀ p : Nat.Primes,
      -Complex.log (1 - term _ hk hσ0 p)
        = -Complex.log (1 - term h hcm hσ0 p)
          + (if p ∈ s then Complex.log (1 - (w σ p : ℂ)) else 0) := by
    intro p
    by_cases hp : (p : ℕ) ∣ r'
    · have h1 : term _ hk hσ0 p = 0 := by
        rw [term_apply]
        rw [MulChar.map_nonunit _ (fun hu => (hunit p).mp hu hp), zero_mul, zero_div]
      have h2 : term h hcm hσ0 p = (w σ p : ℂ) := by
        rw [term_apply, hh1 _ p.2 hp, w, Complex.ofReal_inv, one_div]
      rw [if_pos ((hmem p).mpr hp), h1, h2, sub_zero, Complex.log_one, neg_zero,
        neg_add_cancel]
    · have h1 : term _ hk hσ0 p = term h hcm hσ0 p := by
        rw [term_apply, term_apply, MulChar.one_apply ((hunit p).mpr hp), one_mul]
      rw [if_neg (fun hh => hp ((hmem p).mp hh)), h1, add_zero]
  have hsumh : Summable (fun p : Nat.Primes => -Complex.log (1 - term h hcm hσ0 p)) := by
    have ht := summable_term_prime hcm hb hσ0 hσ
    have := Complex.summable_log_one_add_of_summable (f := fun p : Nat.Primes =>
      -term h hcm hσ0 p) ht.neg
    simpa only [← sub_eq_add_neg] using this.neg
  have hsumite : Summable (fun p : Nat.Primes =>
      if p ∈ s then Complex.log (1 - (w σ p : ℂ)) else 0) :=
    summable_of_ne_finset_zero (s := s) (fun p hp => if_neg hp)
  have hlog : logSum _ hk hσ0
      = logSum h hcm hσ0 + ∑ p ∈ s, Complex.log (1 - (w σ p : ℂ)) := by
    unfold logSum
    rw [tsum_congr hpt, tsum_add hsumh hsumite]
    congr 1
    rw [tsum_eq_sum (s := s) (fun p hp => if_neg hp)]
    exact Finset.sum_congr rfl fun p hp => if_pos hp
  rw [← exp_logSum hk hkb hσ0 hσ, ← exp_logSum hcm hb hσ0 hσ, hlog, Complex.exp_add,
    Complex.exp_sum]
  congr 1
  have hne : ∀ p : Nat.Primes, (1 : ℂ) - (w σ p : ℂ) ≠ 0 := by
    intro p hp0
    have h1 := w_le_half hσ.le p
    have h2 : (1 : ℝ) - w σ p = 0 := by exact_mod_cast hp0
    have h3 : (2 : ℝ)⁻¹ < 1 := by norm_num
    linarith
  rw [Finset.prod_congr rfl (fun p _ => Complex.exp_log (hne p))]
  have e : ∏ p ∈ s, ((1 : ℂ) - (w σ p : ℂ))
      = ∏ p ∈ r'.primeFactors, ((1 - ((p : ℝ) ^ σ)⁻¹ : ℝ) : ℂ) := by
    rw [← Finset.prod_subtype_of_mem (p := Nat.Prime)
      (fun p : ℕ => ((1 - ((p : ℝ) ^ σ)⁻¹ : ℝ) : ℂ))
      (fun p hp => Nat.prime_of_mem_primeFactors hp)]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [w, Complex.ofReal_sub, Complex.ofReal_one]
  rw [e, Complex.ofReal_prod]

/-- Comparison of the twisted series with `L(σ, χ)`. -/
theorem norm_tsum_twist_le {h : ℕ → ℂ} (hcm : IsCompletelyMultiplicative h)
    (hb : ∀ n : ℕ, 1 ≤ n → ‖h n‖ ≤ 1) {σ : ℝ} (hσ : 1 < σ) {r' : ℕ} [NeZero r']
    (χ : DirichletCharacter ℂ r') (hχ : χ ≠ 1)
    (hW : Summable (fun p : Nat.Primes => ‖1 - h p‖ * w σ p)) :
    ‖∑' n : ℕ, χ (n : ZMod r') * h n / (((n : ℝ) ^ σ : ℝ) : ℂ)‖
      ≤ r' * Real.exp ((∑' p : Nat.Primes, ‖1 - h p‖ * w σ p) + 6) := by
  have hσ0 : σ ≠ 0 := by linarith
  have hc := chi_cm χ
  have hk := chi_mul_cm χ hcm
  have hcb : ∀ n : ℕ, 1 ≤ n → ‖χ (n : ZMod r')‖ ≤ 1 :=
    fun n _ => DirichletCharacter.norm_le_one _ _
  have hkb : ∀ n : ℕ, 1 ≤ n → ‖χ (n : ZMod r') * h n‖ ≤ 1 := by
    intro n hn
    rw [norm_mul]
    exact mul_le_one₀ (DirichletCharacter.norm_le_one _ _) (norm_nonneg _) (hb n hn)
  have hdiff : ‖(∑' p : Nat.Primes, term _ hk hσ0 p) - ∑' p : Nat.Primes, term _ hc hσ0 p‖
      ≤ ∑' p : Nat.Primes, ‖1 - h p‖ * w σ p := by
    have s1 := summable_term_prime hk hkb hσ0 hσ
    have s2 := summable_term_prime hc hcb hσ0 hσ
    rw [← tsum_sub s1 s2]
    have hpt : ∀ p : Nat.Primes, ‖term _ hk hσ0 p - term _ hc hσ0 p‖ ≤ ‖1 - h p‖ * w σ p := by
      intro p
      have e : term _ hk hσ0 p - term _ hc hσ0 p
          = χ (((p : ℕ)) : ZMod r') * (h p - 1) * (w σ p : ℂ) := by
        rw [term_apply, term_apply, w, Complex.ofReal_inv]
        ring
      rw [e, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (w_nonneg _ _),
        norm_sub_rev]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left (norm_nonneg _) (DirichletCharacter.norm_le_one _ _))
        (w_nonneg _ _)
    have hn : Summable (fun p : Nat.Primes => ‖term _ hk hσ0 p - term _ hc hσ0 p‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt hW
    exact (norm_tsum_le_tsum_norm hn).trans (tsum_le_tsum hpt hn hW)
  have h1 := norm_logSum_sub_le hk hkb hσ0 hσ
  have h2 := norm_logSum_sub_le hc hcb hσ0 hσ
  have h3 : (logSum _ hk hσ0 - logSum _ hc hσ0).re
      ≤ (∑' p : Nat.Primes, ‖1 - h p‖ * w σ p) + 6 := by
    have e : logSum _ hk hσ0 - logSum _ hc hσ0
        = (logSum _ hk hσ0 - ∑' p : Nat.Primes, term _ hk hσ0 p)
          - (logSum _ hc hσ0 - ∑' p : Nat.Primes, term _ hc hσ0 p)
          + ((∑' p : Nat.Primes, term _ hk hσ0 p) - ∑' p : Nat.Primes, term _ hc hσ0 p) := by
      ring
    refine (Complex.re_le_abs _).trans ?_
    rw [← Complex.norm_eq_abs, e]
    refine (norm_add_le _ _).trans ?_
    have := norm_sub_le (logSum _ hk hσ0 - ∑' p : Nat.Primes, term _ hk hσ0 p)
      (logSum _ hc hσ0 - ∑' p : Nat.Primes, term _ hc hσ0 p)
    linarith
  have hL := norm_tsum_char_le χ hχ hσ
  rw [← exp_logSum hk hkb hσ0 hσ]
  rw [← exp_logSum hc hcb hσ0 hσ] at hL
  have e : logSum _ hk hσ0 = logSum _ hc hσ0 + (logSum _ hk hσ0 - logSum _ hc hσ0) := by ring
  rw [e, Complex.exp_add, norm_mul]
  refine mul_le_mul hL ?_ (norm_nonneg _) (Nat.cast_nonneg _)
  rw [Complex.norm_eq_abs, Complex.abs_exp]
  exact Real.exp_le_exp.mpr h3

/-- The main term: the principal character gives `1/r` of the full series up to `O(1/log X)`. -/
theorem abs_main_le {q k d r' : ℕ} (hd : 0 < d) (hr' : 0 < r') (hdr : d * r' ≤ q ^ k)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |((d : ℝ) ^ (1 + u))⁻¹ * ((r'.totient : ℝ))⁻¹
        * (∏ p ∈ r'.primeFactors, (1 - ((p : ℝ) ^ (1 + u))⁻¹)) - (((d * r' : ℕ) : ℝ))⁻¹|
      ≤ u * (Real.log ((q ^ k : ℕ) : ℝ) + Real.exp ((q ^ k : ℕ) : ℝ)) := by
  set V₀ : ℝ := ∏ p ∈ r'.primeFactors, (1 - (p : ℝ)⁻¹) with hV₀
  set V₁ : ℝ := ∏ p ∈ r'.primeFactors, (1 - ((p : ℝ) ^ (1 + u))⁻¹) with hV₁
  set m : ℕ := r'.primeFactors.card with hm
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hr0 : (0 : ℝ) < r' := Nat.cast_pos.mpr hr'
  have hfac : ∀ p ∈ r'.primeFactors, 0 < 1 - (p : ℝ)⁻¹ ∧
      1 - (p : ℝ)⁻¹ ≤ 1 - ((p : ℝ) ^ (1 + u))⁻¹ ∧
      1 - ((p : ℝ) ^ (1 + u))⁻¹ ≤ (1 - (p : ℝ)⁻¹) * Real.exp u := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have hp0 : (0 : ℝ) < p := by linarith
    have hinv : (p : ℝ)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) h2
    have hpos : 0 < 1 - (p : ℝ)⁻¹ := by
      have : (2 : ℝ)⁻¹ < 1 := by norm_num
      linarith
    have e : ((p : ℝ) ^ (1 + u))⁻¹ = (p : ℝ)⁻¹ * Real.exp (-(u * Real.log p)) := by
      rw [Real.rpow_add hp0, Real.rpow_one, mul_inv, Real.rpow_def_of_pos hp0, ← Real.exp_neg,
        mul_comm (Real.log p) u]
    have hlog : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
    have hexp1 : Real.exp (-(u * Real.log p)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have := mul_nonneg hu0 hlog
      linarith
    have hexp2 : 1 - u * Real.log p ≤ Real.exp (-(u * Real.log p)) := by
      have := Real.add_one_le_exp (-(u * Real.log p))
      linarith
    have hinv0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr hp0.le
    refine ⟨hpos, ?_, ?_⟩
    · rw [e]
      have := mul_le_of_le_one_right hinv0 hexp1
      linarith
    · have h3 : (p : ℝ)⁻¹ * Real.log p ≤ 1 - (p : ℝ)⁻¹ := by
        have h4 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hp0) hinv0
        have h5 : (p : ℝ)⁻¹ * ((p : ℝ) - 1) = 1 - (p : ℝ)⁻¹ := by
          rw [mul_sub, inv_mul_cancel₀ hp0.ne', mul_one]
        linarith
      have h6 : 1 - ((p : ℝ) ^ (1 + u))⁻¹ ≤ (1 - (p : ℝ)⁻¹) * (1 + u) := by
        rw [e]
        have h7 := mul_le_mul_of_nonneg_left hexp2 hinv0
        have h8 := mul_le_mul_of_nonneg_left h3 hu0
        nlinarith
      refine h6.trans (mul_le_mul_of_nonneg_left ?_ hpos.le)
      linarith [Real.add_one_le_exp u]
  have hV₀pos : 0 < V₀ := Finset.prod_pos fun p hp => (hfac p hp).1
  have hV1 : V₀ ≤ V₁ :=
    Finset.prod_le_prod (fun p hp => (hfac p hp).1.le) (fun p hp => (hfac p hp).2.1)
  have hV2 : V₁ ≤ V₀ * Real.exp (m * u) := by
    have h := Finset.prod_le_prod (s := r'.primeFactors)
      (f := fun p : ℕ => 1 - ((p : ℝ) ^ (1 + u))⁻¹)
      (g := fun p : ℕ => (1 - (p : ℝ)⁻¹) * Real.exp u)
      (fun p hp => le_trans (hfac p hp).1.le (hfac p hp).2.1) (fun p hp => (hfac p hp).2.2)
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_nat_mul] at h
    exact h
  set G : ℝ := V₁ / V₀ with hG
  have hG1 : 1 ≤ G := by rw [hG, one_le_div hV₀pos]; exact hV1
  have hG2 : G ≤ Real.exp (m * u) := by
    rw [hG, div_le_iff₀ hV₀pos, mul_comm]; exact hV2
  set E : ℝ := Real.exp (-(u * Real.log d)) with hE
  have htot : (r'.totient : ℝ) = r' * V₀ := by
    have h := congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors r')
    push_cast at h
    exact h
  have hdpow : ((d : ℝ) ^ (1 + u))⁻¹ = (d : ℝ)⁻¹ * E := by
    rw [hE, Real.rpow_add hd0, Real.rpow_one, mul_inv, Real.rpow_def_of_pos hd0, ← Real.exp_neg,
      mul_comm (Real.log d) u]
  have hmain : ((d : ℝ) ^ (1 + u))⁻¹ * ((r'.totient : ℝ))⁻¹ * V₁ - (((d * r' : ℕ) : ℝ))⁻¹
      = (E * G - 1) * (((d * r' : ℕ) : ℝ))⁻¹ := by
    rw [hdpow, htot, hG, Nat.cast_mul]
    field_simp
    ring
  rw [hmain, abs_mul]
  have hinv1 : |(((d * r' : ℕ) : ℝ))⁻¹| ≤ 1 := by
    rw [abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    have h1 : (1 : ℝ) ≤ ((d * r' : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hd hr'
    exact inv_le_one_of_one_le₀ h1
  refine (mul_le_of_le_one_right (abs_nonneg _) hinv1).trans ?_
  have hlogd : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd)
  have hdq : d ≤ q ^ k := le_trans (Nat.le_mul_of_pos_right d hr') hdr
  have hrq : r' ≤ q ^ k := le_trans (Nat.le_mul_of_pos_left r' hd) hdr
  have hmq : (m : ℝ) ≤ ((q ^ k : ℕ) : ℝ) := by
    have h1 : m ≤ r' := by
      have hsub : r'.primeFactors ⊆ Finset.Ioc 0 r' := fun p hp =>
        Finset.mem_Ioc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).pos,
          Nat.le_of_mem_primeFactors hp⟩
      have := Finset.card_le_card hsub
      simpa using this
    exact_mod_cast le_trans h1 hrq
  have hlogq : Real.log d ≤ Real.log ((q ^ k : ℕ) : ℝ) :=
    Real.log_le_log hd0 (by exact_mod_cast hdq)
  have hE1 : E ≤ 1 := by
    rw [hE, Real.exp_le_one_iff]
    have := mul_nonneg hu0 hlogd
    linarith
  have hE2 : 1 - u * Real.log d ≤ E := by
    have := Real.add_one_le_exp (-(u * Real.log d))
    linarith
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hexpm : Real.exp (m * u) ≤ 1 + u * Real.exp ((q ^ k : ℕ) : ℝ) := by
    have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (m : ℝ))
      (by linarith : 0 ≤ 1 - u) hu0 (by ring : 1 - u + u = 1)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
    rw [mul_comm (m : ℝ) u]
    refine h.trans ?_
    have h2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hmq) hu0
    linarith
  have hupper : E * G - 1 ≤ u * Real.exp ((q ^ k : ℕ) : ℝ) := by
    have h1 : E * G ≤ G := mul_le_of_le_one_left (le_trans zero_le_one hG1) hE1
    linarith
  have hlower : -(u * Real.log d) ≤ E * G - 1 := by
    have h1 : E ≤ E * G := le_mul_of_one_le_right hE0 hG1
    linarith
  have h1 : 0 ≤ u * Real.exp ((q ^ k : ℕ) : ℝ) := mul_nonneg hu0 (Real.exp_pos _).le
  have h2 : u * Real.log d ≤ u * Real.log ((q ^ k : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left hlogq hu0
  have h3 : 0 ≤ u * Real.log d := mul_nonneg hu0 hlogd
  rw [abs_le, mul_add]
  constructor <;> linarith

end Equi

end ErdosDiscrepancy.Impl.BorweinChoiCoons
