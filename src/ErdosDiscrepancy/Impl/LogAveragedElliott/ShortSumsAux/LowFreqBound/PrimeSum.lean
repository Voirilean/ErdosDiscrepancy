import Mathlib
import SelbergSieve.Impl.GreenTao.ChenCount.TripleSwitching.Distribution.HarmonicWeights.Main
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound.Defs

/-!
# Prime reciprocal estimate for the proof of MRT Lemma A.7

This module implements the prime-sum estimate used in the proof of Lemma A.7 of
Matomäki–Radziwiłł–Tao, *An averaged form of Chowla's conjecture*
(`arXiv:1503.05121v3`, Appendix A, p. 25), together with the statement it proves.

For `f` completely multiplicative with `|f| ≤ 1`, `t₁ ∈ [-X, X]` satisfying
`M(f; X) = ∑_{p ≤ X} (1 - Re f(p) p^{-i t₁}) / p < (1/8) log log X`, and an index set
`I ⊆ {1, …, J}` with `ValidIntervals η X₀ P Q J`, `√X ≤ X₀ ≤ X`, the prime reciprocal sum
`∑_{p ≤ X} |1 - f(p) p^{-i t₁} g_I(p)| / p` is at most `(7/8) log log X + C` for an
absolute constant `C`.

The proof follows MRT p. 25:
* split the primes according to whether they lie in `⋃_{j ∈ I} [P_j, Q_j]`
  (there `g_I` vanishes and the summand is `1/p`) or not (there `g_I = 1`);
* the prime mass inside the intervals is bounded by Mertens' second theorem using
  `Q_J ≤ exp (√(log X₀)) ≤ exp (√(log X))`, giving `β ≤ (1/2) log log X + K`;
* the remaining primes are handled by Cauchy–Schwarz and `|1 - z| ≤ √(2 - 2 Re z)`
  for `|z| ≤ 1`, exactly as in Granville–Soundararajan, proof of Corollary 3;
* the resulting expression `β + √((log log X + K - β) log log X / 4)` is increasing
  in `β` up to `(1/2) log log X + K`, where it equals `(7/8) log log X + K`.
-/

noncomputable section

open scoped BigOperators Classical
open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.Defs

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound

/-! ## The statement -/

/-- The prime reciprocal estimate in the proof of MRT Lemma A.7 (Appendix A, p. 25):
under `ValidIntervals η X₀ P Q J`, `√X ≤ X₀ ≤ X`, `f` completely multiplicative and
1-bounded, `t₁ ∈ [-X, X]` with `primeDist f t₁ X < (1/8) log log X`, and `I ⊆ {1,…,J}`,
one has `∑_{p ≤ X} |1 - f(p) p^{-i t₁} g_I(p)| / p ≤ (7/8) log log X + C`. -/
def PrimeSumBoundStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (η X₀ X t₁ : ℝ) (P Q : ℕ → ℝ) (J : ℕ) (f : ℕ → ℂ) (I : Finset ℕ),
      ValidIntervals η X₀ P Q J →
      Real.sqrt X ≤ X₀ →
      X₀ ≤ X →
      IsCompletelyMultiplicative f →
      (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) →
      -X ≤ t₁ →
      t₁ ≤ X →
      primeDist f t₁ X < (1 / 8 : ℝ) * Real.log (Real.log X) →
      I ⊆ Finset.Icc 1 J →
      (∑ p ∈ (Finset.Icc 2 ⌊X⌋₊).filter Nat.Prime,
          ‖1 - f p * (p : ℂ) ^ (-(t₁ : ℂ) * Complex.I) * gSubset P Q I p‖ / (p : ℝ))
        ≤ (7 / 8 : ℝ) * Real.log (Real.log X) + C

/-! ## Elementary complex estimates -/

/-- `‖p^{-i t}‖ = 1` for positive integers `p`. -/
theorem norm_prime_cpow_neg_I (p : ℕ) (hp : 0 < p) (t : ℝ) :
    ‖(p : ℂ) ^ (-(t : ℂ) * Complex.I)‖ = 1 := by
  rw [Complex.norm_natCast_cpow_of_pos hp]
  have hre : (-(t : ℂ) * Complex.I).re = 0 := by
    simp [Complex.mul_re]
  rw [hre]
  simp

/-- The real part of a complex number is at most its norm. -/
theorem re_le_norm_complex (z : ℂ) : z.re ≤ ‖z‖ := by
  have hsq : z.re ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    nlinarith [sq_nonneg z.im]
  have h1 : Real.sqrt (z.re ^ 2) ≤ Real.sqrt (‖z‖ ^ 2) := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg z)] at h1
  exact le_trans (le_abs_self _) h1

/-- For `‖z‖ ≤ 1` one has `‖1 - z‖ ≤ √(2 - 2 Re z)` (MRT p. 25). -/
theorem norm_one_sub_le_sqrt {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖1 - z‖ ≤ Real.sqrt (2 - 2 * z.re) := by
  have hsq : ‖1 - z‖ ^ 2 ≤ 2 - 2 * z.re := by
    rw [← Complex.normSq_eq_norm_sq]
    have hsub : (1 - z).re = 1 - z.re := by simp
    have hsubim : (1 - z).im = -z.im := by simp
    rw [Complex.normSq_apply, hsub, hsubim]
    have hzsq : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
      have h3 : Complex.normSq z = z.re ^ 2 + z.im ^ 2 := by
        rw [Complex.normSq_apply]; ring
      have h4 : Complex.normSq z ≤ 1 := by
        rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z, hz]
      linarith
    nlinarith [hzsq]
  have hnn : 0 ≤ 2 - 2 * z.re := by
    have := re_le_norm_complex z
    linarith
  rw [← Real.sqrt_sq (norm_nonneg (1 - z))]
  exact Real.sqrt_le_sqrt hsq

/-- Cauchy–Schwarz step of MRT p. 25: for primes `p ∈ B`,
`∑ ‖1 - z_p‖ / p ≤ √((∑ 1/p) (∑ (2 - 2 Re z_p)/p))`. -/
theorem sum_norm_one_sub_div_le {B : Finset ℕ} {z : ℕ → ℂ}
    (hz : ∀ p ∈ B, ‖z p‖ ≤ 1) (hp : ∀ p ∈ B, 0 < p) :
    (∑ p ∈ B, ‖1 - z p‖ / (p : ℝ)) ≤
      Real.sqrt ((∑ p ∈ B, (1 : ℝ) / (p : ℝ)) *
        (∑ p ∈ B, (2 - 2 * (z p).re) / (p : ℝ))) := by
  have hpos : ∀ p ∈ B, (0 : ℝ) < (p : ℝ) := fun p hp' => by exact_mod_cast hp p hp'
  have hDnn : 0 ≤ ∑ p ∈ B, ‖1 - z p‖ / (p : ℝ) :=
    Finset.sum_nonneg fun p hp' => by
      have := hpos p hp'; positivity
  have hAnn : 0 ≤ ∑ p ∈ B, (2 - 2 * (z p).re) / (p : ℝ) := by
    refine Finset.sum_nonneg fun p hp' => ?_
    have hpz := hpos p hp'
    have hre : (z p).re ≤ 1 := by
      have := re_le_norm_complex (z p); linarith [hz p hp']
    exact div_nonneg (by linarith) hpz.le
  have hγnn : 0 ≤ ∑ p ∈ B, (1 : ℝ) / (p : ℝ) :=
    Finset.sum_nonneg fun p hp' => by
      have := hpos p hp'; positivity
  rw [Real.le_sqrt hDnn (mul_nonneg hγnn hAnn)]
  have hleft : (∑ p ∈ B, (‖1 - z p‖ / Real.sqrt (p : ℝ)) * ((1 : ℝ) / Real.sqrt (p : ℝ))) =
      ∑ p ∈ B, ‖1 - z p‖ / (p : ℝ) := by
    refine Finset.sum_congr rfl fun p hp' => ?_
    have hpz := hpos p hp'
    rw [div_mul_div_comm, mul_one, Real.mul_self_sqrt hpz.le]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq B
    (fun p => ‖1 - z p‖ / Real.sqrt (p : ℝ)) (fun p => (1 : ℝ) / Real.sqrt (p : ℝ))
  have hsq1 : ∑ p ∈ B, (‖1 - z p‖ / Real.sqrt (p : ℝ)) ^ 2 ≤
      ∑ p ∈ B, (2 - 2 * (z p).re) / (p : ℝ) := by
    refine Finset.sum_le_sum fun p hp' => ?_
    have hpz := hpos p hp'
    have hle := norm_one_sub_le_sqrt (hz p hp')
    have hsq : ‖1 - z p‖ ^ 2 ≤ 2 - 2 * (z p).re := by
      have h1 : ‖1 - z p‖ ^ 2 ≤ (Real.sqrt (2 - 2 * (z p).re)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
      have h2 : 0 ≤ 2 - 2 * (z p).re := by
        have := re_le_norm_complex (z p); linarith [hz p hp']
      rwa [Real.sq_sqrt h2] at h1
    rw [div_pow, Real.sq_sqrt hpz.le]
    exact div_le_div_of_nonneg_right hsq hpz.le
  have hsq2 : ∑ p ∈ B, ((1 : ℝ) / Real.sqrt (p : ℝ)) ^ 2 = ∑ p ∈ B, (1 : ℝ) / (p : ℝ) := by
    refine Finset.sum_congr rfl fun p hp' => ?_
    have hpz := hpos p hp'
    rw [div_pow, one_pow, Real.sq_sqrt hpz.le]
  calc (∑ p ∈ B, ‖1 - z p‖ / (p : ℝ)) ^ 2
      = (∑ p ∈ B, (‖1 - z p‖ / Real.sqrt (p : ℝ)) * ((1 : ℝ) / Real.sqrt (p : ℝ))) ^ 2 := by
        rw [hleft]
    _ ≤ (∑ p ∈ B, (‖1 - z p‖ / Real.sqrt (p : ℝ)) ^ 2) *
          (∑ p ∈ B, ((1 : ℝ) / Real.sqrt (p : ℝ)) ^ 2) := hcs
    _ ≤ (∑ p ∈ B, (2 - 2 * (z p).re) / (p : ℝ)) * (∑ p ∈ B, (1 : ℝ) / (p : ℝ)) := by
        rw [hsq2]
        exact mul_le_mul_of_nonneg_right hsq1 hγnn
    _ = (∑ p ∈ B, (1 : ℝ) / (p : ℝ)) * (∑ p ∈ B, (2 - 2 * (z p).re) / (p : ℝ)) := by
        ring

/-! ## Mertens' second theorem interface -/

/-- Mertens' second theorem (upper bound) at a real scale, in the form at integer
scales provided by the `selberg-sieve` dependency. -/
theorem prime_recip_sum_Iic_le {K : ℝ}
    (hK : ∀ x : ℕ, 2 ≤ x →
      ∑ p ∈ (Finset.Iic x).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
        Real.log (Real.log (x : ℝ)) + K)
    {y : ℝ} (hy : 2 ≤ y) :
    (∑ p ∈ (Finset.Iic ⌊y⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
      Real.log (Real.log y) + K := by
  have hy2 : (2 : ℕ) ≤ ⌊y⌋₊ := Nat.le_floor (show ((2 : ℕ) : ℝ) ≤ y by exact_mod_cast hy)
  have hfy : ((⌊y⌋₊ : ℕ) : ℝ) ≤ y := Nat.floor_le (by linarith)
  have h2r : (2 : ℝ) ≤ ((⌊y⌋₊ : ℕ) : ℝ) := by exact_mod_cast hy2
  have hl1 : 0 < Real.log ((⌊y⌋₊ : ℕ) : ℝ) := Real.log_pos (by linarith)
  have hlog : Real.log (Real.log ((⌊y⌋₊ : ℕ) : ℝ)) ≤ Real.log (Real.log y) :=
    Real.log_le_log hl1 (Real.log_le_log (by linarith) hfy)
  linarith [hK ⌊y⌋₊ hy2]

/-- Mertens' second theorem at the primes in `(0, y]`. -/
theorem prime_recip_sum_Icc_le {K : ℝ}
    (hK : ∀ x : ℕ, 2 ≤ x →
      ∑ p ∈ (Finset.Iic x).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
        Real.log (Real.log (x : ℝ)) + K)
    {y : ℝ} (hy : 2 ≤ y) :
    (∑ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
      Real.log (Real.log y) + K := by
  refine le_trans ?_ (prime_recip_sum_Iic_le hK hy)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Iic] at hp ⊢
    exact ⟨hp.1.2, hp.2⟩
  · intro p _ _; positivity

/-! ## Monotonicity of the interval endpoints -/

/-- The right endpoints `Q j` are nondecreasing for `j ≥ 1`. -/
theorem Q_mono {η X₀ : ℝ} {P Q : ℕ → ℝ} {J : ℕ} (h : ValidIntervals η X₀ P Q J)
    {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) : Q j ≤ Q k := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_refl _
  | succ m hm ih =>
      have hm1 : 1 ≤ m := le_trans hj hm
      have h1 : Q m < P (m + 1) := h.Q_lt_next_P m hm1
      have h2 : P (m + 1) < Q (m + 1) := h.P_lt_Q (m + 1) (by omega)
      exact le_trans (le_trans ih (le_of_lt h1)) (le_of_lt h2)

/-! ## Basic properties of `primeDist` -/

theorem primeDist_nonneg {f : ℕ → ℂ} (hf1 : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) (t X : ℝ) :
    0 ≤ primeDist f t X := by
  unfold primeDist
  refine Finset.sum_nonneg fun p hp => ?_
  have hpp : Nat.Prime p := (Finset.mem_filter.mp hp).2
  have hpz : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
  have hz : ‖f p * (p : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ≤ 1 := by
    rw [norm_mul, norm_prime_cpow_neg_I p hpp.pos t, mul_one]
    exact hf1 p hpp.one_le
  have hre : (f p * (p : ℂ) ^ (-(t : ℂ) * Complex.I)).re ≤ 1 := by
    have := re_le_norm_complex (f p * (p : ℂ) ^ (-(t : ℂ) * Complex.I))
    linarith
  exact div_nonneg (by linarith) hpz.le

/-! ## Elementary endpoint of the combination step -/

/-- The final combination step of MRT p. 25: for `0 ≤ L` and `β ≤ L/2 + K`,
`β + √((L + K - β) L / 4) ≤ (7/8) L + K`. -/
theorem combine_step {L β K : ℝ} (hL : 0 ≤ L) (hβ : β ≤ L / 2 + K) :
    β + Real.sqrt ((L + K - β) * (L / 4)) ≤ (7 / 8) * L + K := by
  set t : ℝ := L / 2 + K - β with ht
  have ht0 : 0 ≤ t := by rw [ht]; linarith
  have hval : L + K - β = L / 2 + t := by rw [ht]; ring
  have hval2 : (7 / 8) * L + K = β + t + (3 / 8) * L := by rw [ht]; ring
  have hR : 0 ≤ (3 / 8) * L + t := by linarith
  have hsq : (L / 2 + t) * (L / 4) ≤ ((3 / 8) * L + t) ^ 2 := by
    have hid : ((3 / 8) * L + t) ^ 2 - (L / 2 + t) * (L / 4) = L ^ 2 / 64 + L * t / 2 + t ^ 2 := by
      ring
    nlinarith [sq_nonneg L, sq_nonneg t, mul_nonneg hL ht0]
  have hsqrt : Real.sqrt ((L + K - β) * (L / 4)) ≤ (3 / 8) * L + t := by
    rw [hval, Real.sqrt_le_left hR]
    exact hsq
  linarith [hval2, hsqrt]

/-! ## The main theorem -/

theorem primeSumBound : PrimeSumBoundStatement := by
  obtain ⟨K, hK⟩ := Selberg.HarmonicWeightsAux.prime_recip_sum_le
  set K' : ℝ := max K 1 with hK'def
  have hK1 : (1 : ℝ) ≤ K' := le_max_right K 1
  have hKK' : K ≤ K' := le_max_left K 1
  have hKb : ∀ x : ℕ, 2 ≤ x →
      ∑ p ∈ (Finset.Iic x).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
        Real.log (Real.log (x : ℝ)) + K' := fun x hx => by
    linarith [hK x hx]
  refine ⟨2 * K' + 2, by linarith, ?_⟩
  intro η X₀ X t₁ P Q J f I hV hX0 hX0X hf hf1 ht1 ht2 hdist hI
  have hPd : 0 ≤ primeDist f t₁ X := primeDist_nonneg hf1 t₁ X
  -- `X ≥ 0` because `√X ≤ X₀ ≤ X`
  have hXnonneg : 0 ≤ X := le_trans (Real.sqrt_nonneg X) (le_trans hX0 hX0X)
  set Ts : Finset ℕ := (Finset.Icc 2 ⌊X⌋₊).filter Nat.Prime with hTs
  rcases le_or_lt X 1 with hXle1 | hXgt1
  · -- `X ≤ 1`: the sum is empty
    have hTs_empty : Ts = ∅ := by
      rw [hTs]
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      intro p hp
      obtain ⟨h1, _⟩ := Finset.mem_filter.mp hp
      rw [Finset.mem_Icc] at h1
      have h2 : (⌊X⌋₊ : ℝ) ≤ 1 := le_trans (Nat.floor_le hXnonneg) hXle1
      have h3 : ⌊X⌋₊ ≤ 1 := by exact_mod_cast h2
      omega
    have hzero : ∑ p ∈ (Finset.Icc 2 ⌊X⌋₊).filter Nat.Prime,
        ‖1 - f p * (p : ℂ) ^ (-(t₁ : ℂ) * Complex.I) * gSubset P Q I p‖ / (p : ℝ) = 0 := by
      rw [← hTs, hTs_empty]
      simp
    rw [hzero]
    rcases le_or_lt 0 (Real.log (Real.log X)) with hLnn | hLneg
    · nlinarith
    · -- hypothesis `primeDist ≥ 0` contradicts `(1/8) log log X < 0`
      exfalso
      have hpd0 : primeDist f t₁ X = 0 := by
        unfold primeDist
        rw [← hTs, hTs_empty]
        simp
      nlinarith
  -- from here `1 < X`
  rcases le_or_lt X (Real.exp 1) with hXle_e | hXgt_e
  · -- `1 < X ≤ e`: `log log X ≤ 0`, contradicting the hypothesis
    exfalso
    have hlogXpos : 0 < Real.log X := Real.log_pos (by linarith)
    have hlogXle : Real.log X ≤ 1 := by
      have h := Real.log_le_log (by linarith : (0 : ℝ) < X) hXle_e
      rwa [Real.log_exp] at h
    have hLnp : Real.log (Real.log X) ≤ 0 := Real.log_nonpos hlogXpos.le hlogXle
    nlinarith
  -- from here `X > e`, so `log X > 1` and `log log X ≥ 0`
  have hlogX_gt : 1 < Real.log X := by
    have h := Real.log_lt_log (Real.exp_pos 1) hXgt_e
    rwa [Real.log_exp] at h
  have hLnn : 0 ≤ Real.log (Real.log X) := Real.log_nonneg (by linarith)
  have hX2 : (2 : ℝ) ≤ X := by linarith [Real.exp_one_gt_d9]
  have hXpos : (0 : ℝ) < X := by linarith
  have hX0pos : (0 : ℝ) < X₀ := by
    have h1 : 0 < Real.sqrt X := Real.sqrt_pos.mpr hXpos
    linarith
  have hmem : ∀ p ∈ Ts, p ∈ (Finset.Icc 2 ⌊X⌋₊).filter Nat.Prime := by
    intro p hp
    rwa [hTs] at hp
  -- Mertens bound on all primes below `X`
  have hTs_le : ∑ p ∈ Ts, (1 : ℝ) / (p : ℝ) ≤ Real.log (Real.log X) + K' := by
    refine le_trans ?_ (prime_recip_sum_Icc_le hKb (by linarith))
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      exact hmem p hp
    · intro p _ _; positivity
  rcases le_or_lt (Real.log (Real.log X)) 1 with hLsmall | hLbig
  · -- small logarithmic range: the crude bound suffices
    have hterm : ∀ p ∈ Ts,
        ‖1 - f p * (p : ℂ) ^ (-(t₁ : ℂ) * Complex.I) * gSubset P Q I p‖ / (p : ℝ) ≤
          2 / (p : ℝ) := by
      intro p hp
      have hpp : Nat.Prime p := (Finset.mem_filter.mp (hmem p hp)).2
      have hpz : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
      have hw : ‖f p * (p : ℂ) ^ (-(t₁ : ℂ) * Complex.I) * gSubset P Q I p‖ ≤ 1 := by
        rw [norm_mul, norm_mul, norm_prime_cpow_neg_I p hpp.pos t₁]
        have h1 : ‖f p‖ ≤ 1 := hf1 p hpp.one_le
        have h2 : ‖gSubset P Q I p‖ ≤ 1 := gSubset_norm_le_one P Q I p
        nlinarith [norm_nonneg (f p), norm_nonneg (gSubset P Q I p)]
      have h2 : ‖(1 : ℂ) - f p * (p : ℂ) ^ (-(t₁ : ℂ) * Complex.I) * gSubset P Q I p‖ ≤ 2 := by
        calc ‖(1 : ℂ) - f p * (p : ℂ) ^ (-(t₁ : ℂ) * Complex.I) * gSubset P Q I p‖
            ≤ ‖(1 : ℂ)‖ + ‖f p * (p : ℂ) ^ (-(t₁ : ℂ) * Complex.I) * gSubset P Q I p‖ :=
              norm_sub_le _ _
          _ ≤ 2 := by rw [norm_one]; linarith
      exact div_le_div_of_nonneg_right h2 hpz.le
    have hsum_bound : ∑ p ∈ (Finset.Icc 2 ⌊X⌋₊).filter Nat.Prime,
        ‖1 - f p * (p : ℂ) ^ (-(t₁ : ℂ) * Complex.I) * gSubset P Q I p‖ / (p : ℝ) =
        ∑ p ∈ Ts,
          ‖1 - f p * (p : ℂ) ^ (-(t₁ : ℂ) * Complex.I) * gSubset P Q I p‖ / (p : ℝ) := by
      rw [hTs]
    rw [hsum_bound]
    calc ∑ p ∈ Ts, ‖1 - f p * (p : ℂ) ^ (-(t₁ : ℂ) * Complex.I) * gSubset P Q I p‖ / (p : ℝ)
        ≤ ∑ p ∈ Ts, 2 / (p : ℝ) := Finset.sum_le_sum hterm
      _ = 2 * ∑ p ∈ Ts, 1 / (p : ℝ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun p _ => by ring
      _ ≤ 2 * (Real.log (Real.log X) + K') := by linarith
      _ ≤ (7 / 8 : ℝ) * Real.log (Real.log X) + (2 * K' + 2) := by linarith
  · -- main range `1 < log log X`
    have hLbig' : 1 < Real.log (Real.log X) := hLbig
    have hlogX_exp : Real.exp 1 < Real.log X := by
      have h := Real.exp_lt_exp.mpr hLbig'
      rwa [Real.exp_log (by linarith : (0 : ℝ) < Real.log X)] at h
    set As : Finset ℕ := Ts.filter (fun p => ∃ j ∈ I, P j ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q j) with hAs
    set Bs : Finset ℕ := Ts.filter (fun p => ¬ ∃ j ∈ I, P j ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q j) with hBs
    -- (1) prime mass inside the intervals
    have hAs_le : ∑ p ∈ As, (1 : ℝ) / (p : ℝ) ≤ Real.log (Real.log X) / 2 + K' := by
      have hy2 : (2 : ℝ) ≤ Real.exp (Real.sqrt (Real.log X)) := by
        have h1 : (1 : ℝ) < Real.sqrt (Real.log X) := by
          rw [Real.lt_sqrt (by norm_num)]
          linarith [hlogX_exp]
        have := Real.exp_lt_exp.mpr h1
        linarith [Real.exp_one_gt_d9]
      have hM := prime_recip_sum_Iic_le hKb hy2 (y := Real.exp (Real.sqrt (Real.log X)))
      rw [Real.log_exp, Real.log_sqrt (by linarith)] at hM
      refine le_trans ?_ hM
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        rw [hAs] at hp
        obtain ⟨hpTs, j, hjI, hPj, hpQj⟩ := Finset.mem_filter.mp hp
        have hpp : Nat.Prime p := (Finset.mem_filter.mp (hmem p hpTs)).2
        rw [Finset.mem_filter, Finset.mem_Iic]
        refine ⟨?_, hpp⟩
        refine Nat.le_floor ?_
        have hjJ : j ∈ Finset.Icc 1 J := hI hjI
        obtain ⟨hj1, hjJ'⟩ := Finset.mem_Icc.mp hjJ
        have hQj : Q j ≤ Q J := Q_mono hV hj1 hjJ'
        have hsqrtle : Real.sqrt (Real.log X₀) ≤ Real.sqrt (Real.log X) :=
          Real.sqrt_le_sqrt (Real.log_le_log hX0pos hX0X)
        have hexple : Real.exp (Real.sqrt (Real.log X₀)) ≤ Real.exp (Real.sqrt (Real.log X)) :=
          Real.exp_le_exp.mpr hsqrtle
        calc (p : ℝ) ≤ Q j := hpQj
          _ ≤ Q J := hQj
          _ ≤ Real.exp (Real.sqrt (Real.log X₀)) := hV.Q_J_le
          _ ≤ Real.exp (Real.sqrt (Real.log X)) := hexple
      · intro p _ _; positivity
    -- (2) splitting the sum over `Ts`
    have hsplit : ∑ p ∈ Ts,
          ‖1 - f p * (p : ℂ) ^ (-(t₁ : ℂ) * Complex.I) * gSubset P Q I p‖ / (p : ℝ)
        = ∑ p ∈ As, ‖1 - f p * (p : ℂ) ^ (-(t₁ : ℂ) * Complex.I) * gSubset P Q I p‖ / (p : ℝ)
          + ∑ p ∈ Bs,
              ‖1 - f p * (p : ℂ) ^ (-(t₁ : ℂ) * Complex.I) * gSubset P Q I p‖ / (p : ℝ) := by
      rw [hAs, hBs]
      exact (Finset.sum_filter_add_sum_filter_not Ts _ _).symm
    -- (3) on `As` the factor `g_I` vanishes
    have hAs_term : ∀ p ∈ As,
        ‖1 - f p * (p : ℂ) ^ (-(t₁ : ℂ) * Complex.I) * gSubset P Q I p‖ / (p : ℝ) =
          1 / (p : ℝ) := by
      intro p hp
      rw [hAs] at hp
      obtain ⟨hpTs, j, hjI, hPj, hpQj⟩ := Finset.mem_filter.mp hp
      have hpp : Nat.Prime p := (Finset.mem_filter.mp (hmem p hpTs)).2
      have hg0 : gSubset P Q I p = 0 := by
        rw [gSubset_eq_zero_iff hpp.ne_zero]
        exact ⟨j, hjI, p, hpp, dvd_refl p, hPj, hpQj⟩
      rw [hg0, mul_zero, sub_zero, norm_one]
    -- (4) on `Bs` the factor `g_I` equals one
    have hBs_term : ∀ p ∈ Bs,
        ‖1 - f p * (p : ℂ) ^ (-(t₁ : ℂ) * Complex.I) * gSubset P Q I p‖ / (p : ℝ) =
          ‖1 - f p * (p : ℂ) ^ (-(t₁ : ℂ) * Complex.I)‖ / (p : ℝ) := by
      intro p hp
      rw [hBs] at hp
      obtain ⟨hpTs, hnot⟩ := Finset.mem_filter.mp hp
      have hpp : Nat.Prime p := (Finset.mem_filter.mp (hmem p hpTs)).2
      have hg1 : gSubset P Q I p = 1 := by
        rw [gSubset_apply_prime hpp]
        intro j hjI hle
        exact hnot ⟨j, hjI, hle⟩
      rw [hg1, mul_one]
    -- (5) Cauchy–Schwarz on the complement of the intervals
    have hBs_cs : ∑ p ∈ Bs,
          ‖1 - f p * (p : ℂ) ^ (-(t₁ : ℂ) * Complex.I)‖ / (p : ℝ) ≤
        Real.sqrt ((∑ p ∈ Bs, (1 : ℝ) / (p : ℝ)) *
          (∑ p ∈ Bs,
            (2 - 2 * (f p * (p : ℂ) ^ (-(t₁ : ℂ) * Complex.I)).re) / (p : ℝ))) := by
      apply sum_norm_one_sub_div_le
      · intro p hp
        rw [hBs] at hp
        have hpp : Nat.Prime p :=
          (Finset.mem_filter.mp (hmem p (Finset.mem_filter.mp hp).1)).2
        rw [norm_mul, norm_prime_cpow_neg_I p hpp.pos t₁, mul_one]
        exact hf1 p hpp.one_le
      · intro p hp
        rw [hBs] at hp
        have hpp : Nat.Prime p :=
          (Finset.mem_filter.mp (hmem p (Finset.mem_filter.mp hp).1)).2
        exact hpp.pos
    -- (6) the `2 - 2 Re` mass is at most `(1/4) log log X`
    have hBs_mass : ∑ p ∈ Bs,
          (2 - 2 * (f p * (p : ℂ) ^ (-(t₁ : ℂ) * Complex.I)).re) / (p : ℝ) ≤
        (1 / 4) * Real.log (Real.log X) := by
      have h1 : ∑ p ∈ Bs, (2 - 2 * (f p * (p : ℂ) ^ (-(t₁ : ℂ) * Complex.I)).re) / (p : ℝ) ≤
          ∑ p ∈ Ts, (2 - 2 * (f p * (p : ℂ) ^ (-(t₁ : ℂ) * Complex.I)).re) / (p : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp
          rw [hBs] at hp
          exact (Finset.mem_filter.mp hp).1
        · intro p hpTs _
          have hpp : Nat.Prime p := (Finset.mem_filter.mp (hmem p hpTs)).2
          have hpz : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
          have hz : (f p * (p : ℂ) ^ (-(t₁ : ℂ) * Complex.I)).re ≤ 1 := by
            have hnorm : ‖f p * (p : ℂ) ^ (-(t₁ : ℂ) * Complex.I)‖ ≤ 1 := by
              rw [norm_mul, norm_prime_cpow_neg_I p hpp.pos t₁, mul_one]
              exact hf1 p hpp.one_le
            have := re_le_norm_complex (f p * (p : ℂ) ^ (-(t₁ : ℂ) * Complex.I))
            linarith
          exact div_nonneg (by linarith) hpz.le
      have h2 : ∑ p ∈ Ts,
            (2 - 2 * (f p * (p : ℂ) ^ (-(t₁ : ℂ) * Complex.I)).re) / (p : ℝ) =
          2 * primeDist f t₁ X := by
        rw [hTs]
        unfold primeDist
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => by ring
      linarith
    -- (7) combine
    set β : ℝ := ∑ p ∈ As, (1 : ℝ) / (p : ℝ) with hβdef
    set γ : ℝ := ∑ p ∈ Bs, (1 : ℝ) / (p : ℝ) with hγdef
    have hγnn : 0 ≤ γ := Finset.sum_nonneg fun p _ => by positivity
    have hβγ : β + γ ≤ Real.log (Real.log X) + K' := by
      have h1 : β + γ = ∑ p ∈ Ts, (1 : ℝ) / (p : ℝ) := by
        rw [hβdef, hγdef, hAs, hBs]
        exact Finset.sum_filter_add_sum_filter_not Ts _ _
      rw [h1]
      exact hTs_le
    have hβK : β ≤ Real.log (Real.log X) / 2 + K' := by
      have h := hAs_le
      linarith
    -- the Cauchy–Schwarz sum is at most `√(γ L / 4)`
    have hBs_bound : ∑ p ∈ Bs,
          ‖1 - f p * (p : ℂ) ^ (-(t₁ : ℂ) * Complex.I)‖ / (p : ℝ) ≤
        Real.sqrt (γ * (Real.log (Real.log X) / 4)) := by
      refine le_trans hBs_cs (Real.sqrt_le_sqrt ?_)
      apply mul_le_mul_of_nonneg_left _ hγnn
      linarith
    have hγ_le : γ ≤ Real.log (Real.log X) + K' - β := by linarith
    have hsqrt_le : Real.sqrt (γ * (Real.log (Real.log X) / 4)) ≤
        Real.sqrt ((Real.log (Real.log X) + K' - β) * (Real.log (Real.log X) / 4)) := by
      apply Real.sqrt_le_sqrt
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      linarith
    have hfinal : β + Real.sqrt ((Real.log (Real.log X) + K' - β) *
        (Real.log (Real.log X) / 4)) ≤ (7 / 8) * Real.log (Real.log X) + K' :=
      combine_step hLnn hβK
    have hgoal : ∑ p ∈ Ts,
          ‖1 - f p * (p : ℂ) ^ (-(t₁ : ℂ) * Complex.I) * gSubset P Q I p‖ / (p : ℝ)
        ≤ (7 / 8) * Real.log (Real.log X) + K' := by
      rw [hsplit, Finset.sum_congr rfl hAs_term, Finset.sum_congr rfl hBs_term]
      exact le_trans (add_le_add_left (le_trans hBs_bound hsqrt_le) β) hfinal
    calc ∑ p ∈ (Finset.Icc 2 ⌊X⌋₊).filter Nat.Prime,
          ‖1 - f p * (p : ℂ) ^ (-(t₁ : ℂ) * Complex.I) * gSubset P Q I p‖ / (p : ℝ)
        = ∑ p ∈ Ts, _ := by rw [hTs]
      _ ≤ (7 / 8) * Real.log (Real.log X) + K' := hgoal
      _ ≤ (7 / 8) * Real.log (Real.log X) + (2 * K' + 2) := by linarith

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound
