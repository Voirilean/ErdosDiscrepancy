import ErdosDiscrepancy.Specs.IntegerHalaszAux
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare.MeanValue.TransposeDuality

/-!
# MR §4, Lemma 9: the Halász inequality for integers (Schur test + duality)

This module assembles `HalaszIntegersStatement` (Matomäki–Radziwiłł,
*Multiplicative functions in short intervals*, arXiv:1501.04585v4, Lemma 9;
Iwaniec–Kowalski, *Analytic Number Theory*, Theorem 9.6) from

* the van der Corput pointwise bound `IntegerExpSumVdCStatement` for the
  integer exponential sum `Z(θ) = ∑_{n ≤ N} n^{iθ}`, and
* the finite duality principle `dirichlet_transpose_duality` (MR Lemma 10).

## Proof outline

For arbitrary complex weights `(b_t)_{t ∈ S}` opening the square gives

`∑_{n ≤ N} ‖∑_{t ∈ S} b_t n^{it}‖² = ∑_{t,r ∈ S} b_t conj(b_r) Z(t - r)`.

The Schur test (`schur_test` below) bounds the right hand side by
`(max_{t ∈ S} ∑_{r ∈ S} ‖Z(t-r)‖) · ∑_{t ∈ S} ‖b_t‖²`, and the row sums are
estimated by the diagonal `‖Z(0)‖ = N` together with the van der Corput bound
on `1 ≤ |t - r| ≤ 2T` and the harmonic estimate
`∑_{r ≠ t} |t - r|⁻¹ ≤ 2(1 + log 2T)` for the 1-separated set `S ⊂ [-T, T]`.
This yields the "transpose" inequality with a constant `D ≪ (N + |S|√T) log 2T`;
`dirichlet_transpose_duality` then swaps the rôles of the two `ℓ²` norms and
gives the required bound for `∑_{t ∈ S} ‖∑_{n ≤ N} a_n n^{it}‖²`.
-/

noncomputable section

open scoped BigOperators Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare

/-! ### Elementary facts about `n^{it}` and `intExpSum` -/

/-- The pure exponential `n ^ (i t) = exp (i t log n)`. -/
private def nPow (t : ℝ) (n : ℕ) : ℂ :=
  Complex.exp ((t : ℂ) * (Real.log (n : ℝ) : ℂ) * Complex.I)

private lemma nPow_mul_neg (t r : ℝ) (n : ℕ) : nPow t n * nPow (-r) n = nPow (t - r) n := by
  simp only [nPow, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma conj_nPow (t : ℝ) (n : ℕ) : (starRingEnd ℂ) (nPow t n) = nPow (-t) n := by
  simp only [nPow, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

private lemma intExpSum_eq (N : ℕ) (t : ℝ) :
    intExpSum N t = ∑ n ∈ Finset.Icc 1 N, nPow t n := rfl

private lemma intExpSum_neg (N : ℕ) (t : ℝ) :
    intExpSum N (-t) = (starRingEnd ℂ) (intExpSum N t) := by
  simp only [intExpSum_eq, map_sum, conj_nPow]

private lemma norm_intExpSum_zero (N : ℕ) : ‖intExpSum N 0‖ = (N : ℝ) := by
  have h : intExpSum N 0 = ((N : ℕ) : ℂ) := by
    simp only [intExpSum_eq, nPow, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc, Nat.add_sub_cancel]
  rw [h, Complex.norm_natCast]

/-- Conjugation does not change the modulus. -/
private lemma norm_conj_eq (z : ℂ) : ‖(starRingEnd ℂ) z‖ = ‖z‖ := by
  change ‖star z‖ = ‖z‖
  exact norm_star _

/-- The norm of a nonnegative real, viewed inside `ℂ`. -/
private lemma norm_coe_real {x : ℝ} (hx : 0 ≤ x) : ‖((x : ℝ) : ℂ)‖ = x := by
  have h1 : Complex.normSq ((x : ℝ) : ℂ) = x * x := Complex.normSq_ofReal x
  rw [Complex.normSq_eq_norm_sq] at h1
  have h2 : (0 : ℝ) ≤ ‖((x : ℝ) : ℂ)‖ := norm_nonneg _
  have h4 : (‖((x : ℝ) : ℂ)‖ - x) * (‖((x : ℝ) : ℂ)‖ + x) = 0 := by nlinarith
  rcases mul_eq_zero.mp h4 with h5 | h5
  · linarith
  · linarith

/-! ### The harmonic sum bound -/

private lemma harmonic_aux : ∀ K : ℕ,
    ∑ k ∈ Finset.Icc 1 (K + 1), (1 : ℝ) / k ≤ 1 + Real.log ((K : ℝ) + 1) := by
  intro K
  induction K with
  | zero => simp
  | succ K ih =>
    push_cast
    have hsplit : ∑ k ∈ Finset.Icc 1 (K + 1 + 1), (1 : ℝ) / k
        = ∑ k ∈ Finset.Icc 1 (K + 1), (1 : ℝ) / k + (1 : ℝ) / ((K + 1 + 1 : ℕ) : ℝ) := by
      have hle : (1 : ℕ) ≤ (K + 1) + 1 := by omega
      exact Finset.sum_Icc_succ_top hle (fun k => (1 : ℝ) / k)
    rw [hsplit]
    push_cast
    have hkey : (1 : ℝ) / ((K : ℝ) + 1 + 1)
        ≤ Real.log ((K : ℝ) + 1 + 1) - Real.log ((K : ℝ) + 1) := by
      have h1 : Real.log (((K : ℝ) + 1) / ((K : ℝ) + 1 + 1))
          ≤ ((K : ℝ) + 1) / ((K : ℝ) + 1 + 1) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have h1' : Real.log (((K : ℝ) + 1) / ((K : ℝ) + 1 + 1))
          = Real.log ((K : ℝ) + 1) - Real.log ((K : ℝ) + 1 + 1) :=
        Real.log_div (show ((K : ℝ) + 1 : ℝ) ≠ 0 from by positivity)
          (show ((K : ℝ) + 1 + 1 : ℝ) ≠ 0 from by positivity)
      rw [h1'] at h1
      have h2 : ((K : ℝ) + 1) / ((K : ℝ) + 1 + 1) - 1 = -(1 / ((K : ℝ) + 1 + 1)) := by
        field_simp
      rw [h2] at h1
      linarith
    linarith

/-- `∑_{1 ≤ k ≤ K} 1/k ≤ 1 + log K`. -/
private lemma harmonic_le (K : ℕ) (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / k ≤ 1 + Real.log K := by
  obtain ⟨K', rfl⟩ := Nat.exists_eq_add_of_le hK
  have h := harmonic_aux K'
  rw [Nat.add_comm]
  simpa [Nat.cast_add] using h

/-! ### Reciprocal distance sums for separated sets -/

private lemma abs_sub_lt_one_of_floor_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ⌊x⌋₊ = ⌊y⌋₊) : |x - y| < 1 := by
  have h1 := Nat.floor_le hx
  have h2 : x < (⌊x⌋₊ : ℝ) + 1 := by simpa using Nat.lt_succ_floor x
  have h3 := Nat.floor_le hy
  have h4 : y < (⌊y⌋₊ : ℝ) + 1 := by simpa using Nat.lt_succ_floor y
  rw [← h] at h3 h4
  rw [abs_lt]
  constructor <;> linarith

/-- If `φ` is injective on `U` with `1 ≤ φ r ≤ |t - r|` and `φ r ≤ K`, then the
reciprocal distances from `t` are bounded by a harmonic sum. -/
private lemma sum_inv_le_of_inj (U : Finset ℝ) (φ : ℝ → ℕ) (t : ℝ) (K : ℕ)
    (hφ : ∀ r ∈ U, 1 ≤ φ r ∧ (φ r : ℝ) ≤ |t - r|)
    (hinj : ∀ r ∈ U, ∀ r' ∈ U, r ≠ r' → φ r ≠ φ r')
    (hK : ∀ r ∈ U, φ r ≤ K) (hK1 : 1 ≤ K) :
    ∑ r ∈ U, 1 / |t - r| ≤ 1 + Real.log K := by
  calc ∑ r ∈ U, 1 / |t - r|
      ≤ ∑ r ∈ U, (1 : ℝ) / (φ r : ℝ) := by
        refine Finset.sum_le_sum fun r hr => ?_
        exact one_div_le_one_div_of_le (by exact_mod_cast (hφ r hr).1) (hφ r hr).2
    _ = ∑ k ∈ U.image φ, (1 : ℝ) / (k : ℝ) := by
        refine (Finset.sum_image (f := fun k : ℕ => (1 : ℝ) / (k : ℝ)) (g := φ) ?_).symm
        intro r hr r' hr' h
        by_contra hne
        exact hinj r hr r' hr' hne h
    _ ≤ ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) := by
        have hsub : U.image φ ⊆ Finset.Icc 1 K := by
          rw [Finset.image_subset_iff]
          intro r hr
          exact Finset.mem_Icc.mpr ⟨(hφ r hr).1, hK r hr⟩
        have hsd : (∑ k ∈ Finset.Icc 1 K \ U.image φ, (1 : ℝ) / (k : ℝ))
            + (∑ k ∈ U.image φ, (1 : ℝ) / (k : ℝ))
            = (∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ)) := Finset.sum_sdiff hsub
        have hnonneg : (0 : ℝ) ≤ ∑ k ∈ Finset.Icc 1 K \ U.image φ, (1 : ℝ) / (k : ℝ) :=
          Finset.sum_nonneg fun k _ => by positivity
        linarith
    _ ≤ 1 + Real.log K := harmonic_le K hK1

/-- For a `1`-separated set `U ⊂ [-T,T]` the reciprocal distances from a point
`t ∈ [-T,T]` at distance at least `1` from `U` sum up to `≪ log 2T`. -/
private lemma sum_inv_dist_le (U : Finset ℝ) (T t : ℝ) (htT : |t| ≤ T)
    (hsepU : ∀ r ∈ U, 1 ≤ |t - r|)
    (hsep : ∀ r ∈ U, ∀ r' ∈ U, r ≠ r' → 1 ≤ |r - r'|)
    (hU : ∀ r ∈ U, |r| ≤ T) (hT : 1 ≤ T) :
    ∑ r ∈ U, 1 / |t - r| ≤ 2 * (1 + Real.log (2 * T)) := by
  have h2T : (1 : ℝ) ≤ 2 * T := by linarith
  have hK1 : 1 ≤ ⌊2 * T⌋₊ := Nat.le_floor (by exact_mod_cast h2T)
  have hKpos : (0 : ℝ) < (⌊2 * T⌋₊ : ℕ) := by
    have h1 : ((1 : ℕ) : ℝ) ≤ (⌊2 * T⌋₊ : ℕ) := by exact_mod_cast hK1
    rw [Nat.cast_one] at h1
    linarith
  have hKlog : Real.log (⌊2 * T⌋₊ : ℕ) ≤ Real.log (2 * T) := by
    rw [Real.log_le_log_iff hKpos (by linarith)]
    exact Nat.floor_le (by positivity)
  -- the right half
  have hR : ∑ r ∈ U.filter (fun r => t < r), 1 / |t - r| ≤ 1 + Real.log (⌊2 * T⌋₊ : ℕ) := by
    refine sum_inv_le_of_inj _ (fun r => ⌊r - t⌋₊) t _ ?_ ?_ ?_ hK1
    · intro r hr
      obtain ⟨hrU, htr⟩ := Finset.mem_filter.mp hr
      have h1 : (0 : ℝ) ≤ r - t := by linarith
      have habs : |t - r| = r - t := by
        rw [abs_sub_comm]
        exact abs_of_pos (sub_pos.mpr htr)
      refine ⟨Nat.le_floor ?_, ?_⟩
      · have hle : (1 : ℝ) ≤ r - t := by rw [← habs]; exact hsepU r hrU
        exact_mod_cast hle
      · rw [habs]
        exact Nat.floor_le h1
    · intro r hr r' hr' hne hφ
      obtain ⟨hrU, htr⟩ := Finset.mem_filter.mp hr
      obtain ⟨hr'U, htr'⟩ := Finset.mem_filter.mp hr'
      have h1 : (0 : ℝ) ≤ r - t := by linarith
      have h2 : (0 : ℝ) ≤ r' - t := by linarith
      have hlt := abs_sub_lt_one_of_floor_eq h1 h2 hφ
      rw [show r - t - (r' - t) = r - r' from by ring] at hlt
      have hsep' := hsep r hrU r' hr'U hne
      linarith
    · intro r hr
      refine Nat.floor_le_floor ?_
      have hrU := (Finset.mem_filter.mp hr).1
      have hle : r - t ≤ |t - r| := by
        rw [abs_sub_comm]
        exact le_abs_self _
      have hab : |t - r| ≤ |t| + |r| := abs_sub t r
      linarith [htT, hU r hrU]
  -- the left half
  have hL : ∑ r ∈ U.filter (fun r => r < t), 1 / |t - r| ≤ 1 + Real.log (⌊2 * T⌋₊ : ℕ) := by
    refine sum_inv_le_of_inj _ (fun r => ⌊t - r⌋₊) t _ ?_ ?_ ?_ hK1
    · intro r hr
      obtain ⟨hrU, hrt⟩ := Finset.mem_filter.mp hr
      have h1 : (0 : ℝ) ≤ t - r := by linarith
      have habs : |t - r| = t - r := abs_of_nonneg h1
      refine ⟨Nat.le_floor ?_, ?_⟩
      · have hle : (1 : ℝ) ≤ t - r := by rw [← habs]; exact hsepU r hrU
        exact_mod_cast hle
      · rw [habs]
        exact Nat.floor_le h1
    · intro r hr r' hr' hne hφ
      obtain ⟨hrU, hrt⟩ := Finset.mem_filter.mp hr
      obtain ⟨hr'U, hrt'⟩ := Finset.mem_filter.mp hr'
      have h1 : (0 : ℝ) ≤ t - r := by linarith
      have h2 : (0 : ℝ) ≤ t - r' := by linarith
      have hlt := abs_sub_lt_one_of_floor_eq h1 h2 hφ
      rw [show t - r - (t - r') = r' - r from by ring,
        show |r' - r| = |r - r'| from abs_sub_comm _ _] at hlt
      have hsep' := hsep r hrU r' hr'U hne
      linarith
    · intro r hr
      refine Nat.floor_le_floor ?_
      have hrU := (Finset.mem_filter.mp hr).1
      have hle : t - r ≤ |t - r| := le_abs_self _
      have hab : |t - r| ≤ |t| + |r| := abs_sub t r
      linarith [htT, hU r hrU]
  -- combine
  rw [← Finset.sum_filter_add_sum_filter_not U (fun r => t < r) (fun r => (1 : ℝ) / |t - r|)]
  have hsplit : U.filter (fun r => ¬ (t < r)) = U.filter (fun r => r < t) := by
    refine Finset.filter_congr fun r hr => ?_
    have hne : r ≠ t := by
      intro hsub
      subst hsub
      have hfalse := hsepU r hr
      simp only [sub_self, abs_zero] at hfalse
      linarith
    rw [not_lt]
    exact ⟨fun hhib => lt_of_le_of_ne hhib hne, fun hhib => le_of_lt hhib⟩
  rw [hsplit]
  linarith

/-! ### The Schur test -/

/-- Schur's test: a symmetric nonnegative matrix with row sums at most `D`
defines a quadratic form bounded by `D` on `ℓ²`. -/
private lemma schur_test {ι : Type*} (s : Finset ι) (x : ι → ℝ) (M : ι → ι → ℝ) (D : ℝ)
    (hM : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ M i j)
    (hsym : ∀ i ∈ s, ∀ j ∈ s, M i j = M j i)
    (hrow : ∀ i ∈ s, ∑ j ∈ s, M i j ≤ D) :
    ∑ i ∈ s, ∑ j ∈ s, x i * x j * M i j ≤ D * ∑ i ∈ s, (x i) ^ 2 := by
  have hAM : ∀ i j : ι, x i * x j ≤ ((x i) ^ 2 + (x j) ^ 2) / 2 := by
    intro i j
    nlinarith [sq_nonneg (x i - x j)]
  have hrow2 : ∀ j ∈ s, ∑ i ∈ s, M i j ≤ D := by
    intro j hj
    calc ∑ i ∈ s, M i j = ∑ i ∈ s, M j i := Finset.sum_congr rfl fun i hi => hsym i hi j hj
      _ ≤ D := hrow j hj
  have hsplit : ∑ i ∈ s, ∑ j ∈ s, ((x i) ^ 2 + (x j) ^ 2) / 2 * M i j
      = (∑ i ∈ s, ((x i) ^ 2 / 2) * ∑ j ∈ s, M i j)
        + (∑ i ∈ s, ∑ j ∈ s, ((x j) ^ 2 / 2) * M i j) := by
    simp only [add_div, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  have hswap : ∑ i ∈ s, ∑ j ∈ s, ((x j) ^ 2 / 2) * M i j
      = ∑ j ∈ s, ((x j) ^ 2 / 2) * ∑ i ∈ s, M i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
  have hbound1 : ∀ i ∈ s, ((x i) ^ 2 / 2) * ∑ j ∈ s, M i j ≤ ((x i) ^ 2 / 2) * D := by
    intro i hi
    exact mul_le_mul_of_nonneg_left (hrow i hi) (by positivity)
  have hbound2 : ∀ j ∈ s, ((x j) ^ 2 / 2) * ∑ i ∈ s, M i j ≤ ((x j) ^ 2 / 2) * D := by
    intro j hj
    exact mul_le_mul_of_nonneg_left (hrow2 j hj) (by positivity)
  have hlast : (∑ i ∈ s, ((x i) ^ 2 / 2) * D) + (∑ j ∈ s, ((x j) ^ 2 / 2) * D)
      = D * ∑ i ∈ s, (x i) ^ 2 := by
    have e1 : ∑ i ∈ s, ((x i) ^ 2 / 2) * D = (D / 2) * ∑ i ∈ s, (x i) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1]
    ring
  calc ∑ i ∈ s, ∑ j ∈ s, x i * x j * M i j
      ≤ ∑ i ∈ s, ∑ j ∈ s, ((x i) ^ 2 + (x j) ^ 2) / 2 * M i j := by
        refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
        exact mul_le_mul_of_nonneg_right (hAM i j) (hM i hi j hj)
    _ = (∑ i ∈ s, ((x i) ^ 2 / 2) * ∑ j ∈ s, M i j)
        + (∑ i ∈ s, ∑ j ∈ s, ((x j) ^ 2 / 2) * M i j) := hsplit
    _ = (∑ i ∈ s, ((x i) ^ 2 / 2) * ∑ j ∈ s, M i j)
        + (∑ j ∈ s, ((x j) ^ 2 / 2) * ∑ i ∈ s, M i j) := by rw [hswap]
    _ ≤ (∑ i ∈ s, ((x i) ^ 2 / 2) * D) + (∑ j ∈ s, ((x j) ^ 2 / 2) * D) :=
        add_le_add (Finset.sum_le_sum hbound1) (Finset.sum_le_sum hbound2)
    _ = D * ∑ i ∈ s, (x i) ^ 2 := hlast

/-! ### The second moment identity and the transpose bound -/

/-- Opening the square and applying Schur's test gives the "transpose"
second moment bound with constant `D` dominating all row sums
`∑_{r ∈ S} ‖Z(t - r)‖`. -/
private lemma second_moment_bound (N : ℕ) (S : Finset ℝ) (b : ℝ → ℂ) (D : ℝ)
    (hrow : ∀ t ∈ S, ∑ r ∈ S, ‖intExpSum N (t - r)‖ ≤ D) :
    ∑ n ∈ Finset.Icc 1 N, ‖∑ t ∈ S, b t * nPow t n‖ ^ 2 ≤ D * ∑ t ∈ S, ‖b t‖ ^ 2 := by
  have hc : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z := by
    intro z
    have h1 : Complex.normSq z = ‖z‖ ^ 2 := Complex.normSq_eq_norm_sq z
    have h2 : z * (starRingEnd ℂ) z = ((Complex.normSq z : ℝ) : ℂ) := Complex.mul_conj z
    rw [h1] at h2
    exact h2.symm
  have hId : ((∑ n ∈ Finset.Icc 1 N, ‖∑ t ∈ S, b t * nPow t n‖ ^ 2 : ℝ) : ℂ)
      = ∑ t ∈ S, ∑ r ∈ S, b t * (starRingEnd ℂ) (b r) * intExpSum N (t - r) := by
    rw [Complex.ofReal_sum]
    calc (∑ n ∈ Finset.Icc 1 N, ((‖∑ t ∈ S, b t * nPow t n‖ ^ 2 : ℝ) : ℂ))
        = ∑ n ∈ Finset.Icc 1 N, ∑ t ∈ S, ∑ r ∈ S,
            b t * (starRingEnd ℂ) (b r) * nPow (t - r) n := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [hc, map_sum, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun r _ => ?_
          rw [map_mul, conj_nPow]
          have hEq : (b t * nPow t n) * ((starRingEnd ℂ) (b r) * nPow (-r) n)
              = b t * (starRingEnd ℂ) (b r) * (nPow t n * nPow (-r) n) := by ring
          rw [hEq, nPow_mul_neg]
      _ = ∑ t ∈ S, ∑ n ∈ Finset.Icc 1 N, ∑ r ∈ S,
            b t * (starRingEnd ℂ) (b r) * nPow (t - r) n := Finset.sum_comm
      _ = ∑ t ∈ S, ∑ r ∈ S, ∑ n ∈ Finset.Icc 1 N,
            b t * (starRingEnd ℂ) (b r) * nPow (t - r) n :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ t ∈ S, ∑ r ∈ S, b t * (starRingEnd ℂ) (b r) * intExpSum N (t - r) := by
          refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun r _ => ?_
          rw [← Finset.mul_sum, ← intExpSum_eq]
  have hreal : (∑ n ∈ Finset.Icc 1 N, ‖∑ t ∈ S, b t * nPow t n‖ ^ 2 : ℝ)
      ≤ ‖∑ t ∈ S, ∑ r ∈ S, b t * (starRingEnd ℂ) (b r) * intExpSum N (t - r)‖ := by
    have h2 := congrArg (fun z : ℂ => ‖z‖) hId
    dsimp only at h2
    rw [norm_coe_real (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h2
    exact h2.le
  calc (∑ n ∈ Finset.Icc 1 N, ‖∑ t ∈ S, b t * nPow t n‖ ^ 2 : ℝ)
      ≤ ‖∑ t ∈ S, ∑ r ∈ S, b t * (starRingEnd ℂ) (b r) * intExpSum N (t - r)‖ := hreal
    _ ≤ ∑ t ∈ S, ∑ r ∈ S, ‖b t * (starRingEnd ℂ) (b r) * intExpSum N (t - r)‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => norm_sum_le _ _)
    _ = ∑ t ∈ S, ∑ r ∈ S, ‖b t‖ * ‖b r‖ * ‖intExpSum N (t - r)‖ := by
        refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun r _ => ?_
        rw [norm_mul, norm_mul, norm_conj_eq]
    _ ≤ D * ∑ t ∈ S, ‖b t‖ ^ 2 := by
        refine schur_test S (fun t => ‖b t‖) (fun t r => ‖intExpSum N (t - r)‖) D ?_ ?_ ?_
        · intro t ht r hr
          exact norm_nonneg _
        · intro t ht r hr
          show ‖intExpSum N (t - r)‖ = ‖intExpSum N (r - t)‖
          rw [show t - r = -(r - t) from by ring, intExpSum_neg, norm_conj_eq]
        · exact hrow

/-! ### Transporting the duality principle to finite index sets -/

/-- MR Lemma 10 for sums indexed by finite sets rather than by `Fin`. -/
private lemma duality_finset {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (s : Finset ι) (t : Finset κ) (x : ι → κ → ℂ) (D : ℝ) (hD : 0 ≤ D)
    (hf : ∀ a : κ → ℂ,
      ∑ i ∈ s, ‖∑ j ∈ t, a j * x i j‖ ^ 2 ≤ D * ∑ j ∈ t, ‖a j‖ ^ 2)
    (b : ι → ℂ) : ∑ j ∈ t, ‖∑ i ∈ s, b i * x i j‖ ^ 2 ≤ D * ∑ i ∈ s, ‖b i‖ ^ 2 := by
  classical
  have reidx : ∀ {β : Type} [AddCommMonoid β] (F : ι → β),
      ∑ i ∈ s, F i = ∑ j : Fin s.card, F ((Finset.equivFin s).symm j : ι) := by
    intro β _ F
    rw [← Finset.sum_coe_sort]
    exact Fintype.sum_equiv (Finset.equivFin s) (fun u => F (u : ι))
      (fun j => F ((Finset.equivFin s).symm j : ι)) (fun u => by simp)
  have reidx' : ∀ {β : Type} [AddCommMonoid β] (G : κ → β),
      ∑ j ∈ t, G j = ∑ j : Fin t.card, G ((Finset.equivFin t).symm j : κ) := by
    intro β _ G
    rw [← Finset.sum_coe_sort]
    exact Fintype.sum_equiv (Finset.equivFin t) (fun u => G (u : κ))
      (fun j => G ((Finset.equivFin t).symm j : κ)) (fun u => by simp)
  -- the forward hypothesis, transported to `Fin`
  have hyp : ∀ a' : Fin t.card → ℂ,
      ∑ i : Fin s.card, ‖∑ j : Fin t.card,
        a' j * x ((Finset.equivFin s).symm i) ((Finset.equivFin t).symm j)‖ ^ 2
        ≤ D * ∑ j : Fin t.card, ‖a' j‖ ^ 2 := by
    intro a'
    obtain ⟨A, hAeq⟩ : ∃ A : κ → ℂ, ∀ j : Fin t.card, A ((Finset.equivFin t).symm j) = a' j :=
      ⟨fun j => if h : j ∈ t then a' ((Finset.equivFin t) ⟨j, h⟩) else 0, by
        intro j
        show (if h : ((Finset.equivFin t).symm j : κ) ∈ t then
            a' ((Finset.equivFin t) ⟨_, h⟩) else 0) = a' j
        rw [dif_pos ((Finset.equivFin t).symm j).2]
        exact congrArg a' (Equiv.apply_symm_apply (Finset.equivFin t) j)⟩
    have hinner : ∀ i : ι, (∑ j : Fin t.card, a' j * x i ((Finset.equivFin t).symm j))
        = ∑ j ∈ t, A j * x i j := by
      intro i
      rw [reidx' (fun j => A j * x i j)]
      exact Finset.sum_congr rfl fun j _ => by rw [hAeq]
    calc ∑ i : Fin s.card, ‖∑ j : Fin t.card,
          a' j * x ((Finset.equivFin s).symm i) ((Finset.equivFin t).symm j)‖ ^ 2
        = ∑ i : Fin s.card, ‖∑ j ∈ t, A j * x ((Finset.equivFin s).symm i) j‖ ^ 2 :=
          Finset.sum_congr rfl fun i _ => congrArg (fun z => ‖z‖ ^ 2) (hinner _)
      _ = ∑ i ∈ s, ‖∑ j ∈ t, A j * x i j‖ ^ 2 :=
          (reidx (fun i => ‖∑ j ∈ t, A j * x i j‖ ^ 2)).symm
      _ ≤ D * ∑ j ∈ t, ‖A j‖ ^ 2 := hf A
      _ = D * ∑ j : Fin t.card, ‖a' j‖ ^ 2 := by
          rw [reidx' (fun j => ‖A j‖ ^ 2)]
          exact congrArg (fun z : ℝ => D * z) (Finset.sum_congr rfl fun j _ => by rw [hAeq])
  have hdy := dirichlet_transpose_duality s.card t.card
    (fun i j => x ((Finset.equivFin s).symm i) ((Finset.equivFin t).symm j)) D hD hyp
    (fun i => b ((Finset.equivFin s).symm i))
  calc ∑ j ∈ t, ‖∑ i ∈ s, b i * x i j‖ ^ 2
      = ∑ j : Fin t.card, ‖∑ i ∈ s, b i * x i ((Finset.equivFin t).symm j)‖ ^ 2 :=
        reidx' (fun j => ‖∑ i ∈ s, b i * x i j‖ ^ 2)
    _ = ∑ j : Fin t.card, ‖∑ i : Fin s.card,
          b ((Finset.equivFin s).symm i) * x ((Finset.equivFin s).symm i)
            ((Finset.equivFin t).symm j)‖ ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => congrArg (fun z => ‖z‖ ^ 2) ?_
        rw [reidx (fun i => b i * x i ((Finset.equivFin t).symm j))]
    _ ≤ D * ∑ i : Fin s.card, ‖b ((Finset.equivFin s).symm i)‖ ^ 2 := hdy
    _ = D * ∑ i ∈ s, ‖b i‖ ^ 2 := by rw [reidx (fun i => ‖b i‖ ^ 2)]

/-! ### MR Lemma 9 -/

/-- **MR Lemma 9 (Halász inequality for integers)**, assembled from the
van der Corput pointwise bound and the duality principle. -/
theorem integer_halasz (h : IntegerExpSumVdCStatement) : HalaszIntegersStatement := by
  obtain ⟨C, hCpos, hC⟩ := h
  classical
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(1 + 2 * C) / Real.log 2 + 6 * C, by positivity, ?_⟩
  intro a N T S hN hT hST hSsep
  have hC0 : (0 : ℝ) ≤ C := hCpos.le
  have hLpos : (0 : ℝ) < Real.log (2 * T) := Real.log_pos (by linarith)
  have hLge : Real.log 2 ≤ Real.log (2 * T) := by
    rw [Real.log_le_log_iff (by norm_num : (0 : ℝ) < 2) (by linarith : (0 : ℝ) < 2 * T)]
    linarith
  have h4Tpos : (0 : ℝ) < Real.log (4 * T) := Real.log_pos (by linarith)
  have hsq : Real.sqrt (2 * T) ≤ 2 * Real.sqrt T := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hs2 := Real.sq_sqrt (show (0 : ℝ) ≤ T by linarith)
    nlinarith
  have hlog4 : Real.log (4 * T) ≤ 2 * Real.log (2 * T) := by
    have h1 : Real.log (4 * T) = Real.log 2 + Real.log (2 * T) := by
      rw [show (4 : ℝ) * T = 2 * (2 * T) from by ring]
      exact Real.log_mul (by norm_num) (by linarith)
    rw [h1]
    linarith
  -- the separated reciprocal-distance sum
  have hsumsep : ∀ t ∈ S, ∑ r ∈ S.erase t, 1 / |t - r| ≤ 2 * (1 + Real.log (2 * T)) := by
    intro t ht
    refine sum_inv_dist_le (S.erase t) T t (hST t ht) ?_ ?_ ?_ hT
    · intro r hr
      exact hSsep t ht r (Finset.mem_of_mem_erase hr) (Finset.ne_of_mem_erase hr).symm
    · intro r hr r' hr'
      exact hSsep r (Finset.mem_of_mem_erase hr) r' (Finset.mem_of_mem_erase hr')
    · intro r hr
      exact hST r (Finset.mem_of_mem_erase hr)
  -- the pointwise van der Corput bound, uniform in the sign of `t - r`
  have hpt : ∀ t ∈ S, ∀ r ∈ S.erase t,
      ‖intExpSum N (t - r)‖ ≤ C * ((N : ℝ) / |t - r| + Real.sqrt (2 * T) * Real.log (4 * T)) := by
    intro t ht r hr
    have hrS : r ∈ S := Finset.mem_of_mem_erase hr
    have hrne : r ≠ t := Finset.ne_of_mem_erase hr
    have h1 : 1 ≤ |t - r| := hSsep t ht r hrS (fun he => hrne he.symm)
    have h2 : |t - r| ≤ 2 * T := by
      have hab : |t - r| ≤ |t| + |r| := abs_sub t r
      linarith [hST t ht, hST r hrS]
    have hsign : ‖intExpSum N (t - r)‖ = ‖intExpSum N |t - r|‖ := by
      by_cases htr : t - r < 0
      · have habs : |t - r| = -(t - r) := abs_of_neg htr
        rw [habs, intExpSum_neg, norm_conj_eq]
      · have habs : |t - r| = t - r := abs_of_nonneg (not_lt.mp htr)
        rw [habs]
    rw [hsign]
    have h3 := hC N |t - r| hN h1
    have hprod : Real.sqrt |t - r| * Real.log (2 * |t - r|)
        ≤ Real.sqrt (2 * T) * Real.log (4 * T) := by
      have h4 : Real.sqrt |t - r| ≤ Real.sqrt (2 * T) := Real.sqrt_le_sqrt (by linarith)
      have h5 : Real.log (2 * |t - r|) ≤ Real.log (4 * T) := by
        rw [Real.log_le_log_iff (by linarith : (0 : ℝ) < 2 * |t - r|)
          (by linarith : (0 : ℝ) < 4 * T)]
        linarith
      exact mul_le_mul h4 h5 (Real.log_nonneg (by linarith)) (Real.sqrt_nonneg _)
    calc ‖intExpSum N |t - r|‖
        ≤ C * ((N : ℝ) / |t - r| + Real.sqrt |t - r| * Real.log (2 * |t - r|)) := h3
      _ ≤ C * ((N : ℝ) / |t - r| + Real.sqrt (2 * T) * Real.log (4 * T)) :=
          mul_le_mul_of_nonneg_left (add_le_add_left hprod _) hC0
  -- the row sums of the matrix `‖Z(t - r)‖`
  have hrow : ∀ t ∈ S, ∑ r ∈ S, ‖intExpSum N (t - r)‖
      ≤ (N : ℝ) + C * ((N : ℝ) * (2 * (1 + Real.log (2 * T)))
          + (S.card : ℝ) * Real.sqrt (2 * T) * Real.log (4 * T)) := by
    intro t ht
    rw [← Finset.sum_erase_add S (fun r => ‖intExpSum N (t - r)‖) ht]
    rw [show ‖intExpSum N (t - t)‖ = (N : ℝ) by rw [sub_self, norm_intExpSum_zero]]
    have hEq : ∑ r ∈ S.erase t, C * ((N : ℝ) / |t - r| + Real.sqrt (2 * T) * Real.log (4 * T))
        = C * ((N : ℝ) * (∑ r ∈ S.erase t, 1 / |t - r|)
            + (S.erase t).card * (Real.sqrt (2 * T) * Real.log (4 * T))) := by
      have h1 : ∀ r ∈ S.erase t, C * ((N : ℝ) / |t - r| + Real.sqrt (2 * T) * Real.log (4 * T))
          = C * ((N : ℝ) / |t - r|) + C * (Real.sqrt (2 * T) * Real.log (4 * T)) :=
        fun r _ => by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
      have h2 : ∑ r ∈ S.erase t, C * ((N : ℝ) / |t - r|)
          = C * ((N : ℝ) * ∑ r ∈ S.erase t, 1 / |t - r|) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ => by ring
      have h3 : ∑ r ∈ S.erase t, C * (Real.sqrt (2 * T) * Real.log (4 * T))
          = C * ((S.erase t).card * (Real.sqrt (2 * T) * Real.log (4 * T))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
      rw [h2, h3]
      ring
    have hoff : ∑ r ∈ S.erase t, ‖intExpSum N (t - r)‖
        ≤ C * ((N : ℝ) * (2 * (1 + Real.log (2 * T)))
            + (S.card : ℝ) * Real.sqrt (2 * T) * Real.log (4 * T)) := by
      calc ∑ r ∈ S.erase t, ‖intExpSum N (t - r)‖
          ≤ ∑ r ∈ S.erase t,
              C * ((N : ℝ) / |t - r| + Real.sqrt (2 * T) * Real.log (4 * T)) :=
            Finset.sum_le_sum fun r hr => hpt t ht r hr
        _ = C * ((N : ℝ) * (∑ r ∈ S.erase t, 1 / |t - r|)
              + (S.erase t).card * (Real.sqrt (2 * T) * Real.log (4 * T))) := hEq
        _ ≤ C * ((N : ℝ) * (2 * (1 + Real.log (2 * T)))
              + (S.card : ℝ) * Real.sqrt (2 * T) * Real.log (4 * T)) := by
            refine mul_le_mul_of_nonneg_left ?_ hC0
            have hcard : ((S.erase t).card : ℝ) ≤ (S.card : ℝ) := by
              exact_mod_cast Finset.card_le_card (Finset.erase_subset t S)
            have hsum := hsumsep t ht
            have hsq0 : (0 : ℝ) ≤ Real.sqrt (2 * T) * Real.log (4 * T) :=
              mul_nonneg (Real.sqrt_nonneg _) h4Tpos.le
            have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
            nlinarith
    linarith
  -- the transpose second moment bound, then duality
  have hM0 : (0 : ℝ) ≤ (N : ℝ) + C * ((N : ℝ) * (2 * (1 + Real.log (2 * T)))
      + (S.card : ℝ) * Real.sqrt (2 * T) * Real.log (4 * T)) := by
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have h1 : (0 : ℝ) ≤ 2 * (1 + Real.log (2 * T)) := by linarith
    have h2 : (0 : ℝ) ≤ (S.card : ℝ) * Real.sqrt (2 * T) * Real.log (4 * T) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) h4Tpos.le
    have h3 : (0 : ℝ) ≤ (N : ℝ) * (2 * (1 + Real.log (2 * T))) := mul_nonneg hN0 h1
    have h4 : (0 : ℝ) ≤ (N : ℝ) * (2 * (1 + Real.log (2 * T)))
        + (S.card : ℝ) * Real.sqrt (2 * T) * Real.log (4 * T) := add_nonneg h3 h2
    have h5 : (0 : ℝ) ≤ C * ((N : ℝ) * (2 * (1 + Real.log (2 * T)))
        + (S.card : ℝ) * Real.sqrt (2 * T) * Real.log (4 * T)) := mul_nonneg hC0 h4
    linarith
  have hdual := duality_finset (Finset.Icc 1 N) S (fun n t => nPow t n)
    ((N : ℝ) + C * ((N : ℝ) * (2 * (1 + Real.log (2 * T)))
      + (S.card : ℝ) * Real.sqrt (2 * T) * Real.log (4 * T))) hM0
    (fun b => second_moment_bound N S b _ hrow) a
  -- compare with the target constant
  have hfinal : (N : ℝ) + C * ((N : ℝ) * (2 * (1 + Real.log (2 * T)))
        + (S.card : ℝ) * Real.sqrt (2 * T) * Real.log (4 * T))
      ≤ ((1 + 2 * C) / Real.log 2 + 6 * C) * (((N : ℝ) + (S.card : ℝ) * Real.sqrt T)
          * Real.log (2 * T)) := by
    have hA : (0 : ℝ) ≤ (1 + 2 * C) / Real.log 2 + 2 * C := by positivity
    have hB : (0 : ℝ) ≤ 4 * C := by positivity
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hS0 : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
    have hsq0 : (0 : ℝ) ≤ Real.sqrt T := Real.sqrt_nonneg _
    have hL0 : (0 : ℝ) ≤ Real.log (2 * T) := hLpos.le
    -- `1 ≤ log(2T)/log 2`
    have h1 : (1 : ℝ) ≤ Real.log (2 * T) / Real.log 2 := by
      rw [le_div_iff₀ hlog2]
      linarith
    have h2 : 2 * (1 + Real.log (2 * T)) ≤ (2 / Real.log 2 + 2) * Real.log (2 * T) := by
      have h2a : (2 : ℝ) ≤ (2 / Real.log 2) * Real.log (2 * T) := by
        have h2a1 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 2 by norm_num)
        have h2a2 : (1 : ℝ) * 2 = (2 : ℝ) := by ring
        have h2a3 : (Real.log (2 * T) / Real.log 2) * 2
            = (2 / Real.log 2) * Real.log (2 * T) := by ring
        rw [h2a2, h2a3] at h2a1
        exact h2a1
      calc 2 * (1 + Real.log (2 * T)) = 2 + 2 * Real.log (2 * T) := by ring
        _ ≤ (2 / Real.log 2) * Real.log (2 * T) + 2 * Real.log (2 * T) := by linarith
        _ = (2 / Real.log 2 + 2) * Real.log (2 * T) := by ring
    have hN1 : (N : ℝ) ≤ (1 / Real.log 2) * ((N : ℝ) * Real.log (2 * T)) := by
      have hN1a : (N : ℝ) * 1 ≤ (N : ℝ) * (Real.log (2 * T) / Real.log 2) :=
        mul_le_mul_of_nonneg_left h1 hN0
      have hN1b : (N : ℝ) * (Real.log (2 * T) / Real.log 2)
          = (1 / Real.log 2) * ((N : ℝ) * Real.log (2 * T)) := by ring
      calc (N : ℝ) = (N : ℝ) * 1 := by ring
        _ ≤ (N : ℝ) * (Real.log (2 * T) / Real.log 2) := hN1a
        _ = (1 / Real.log 2) * ((N : ℝ) * Real.log (2 * T)) := hN1b
    have hs : (S.card : ℝ) * Real.sqrt (2 * T) * Real.log (4 * T)
        ≤ (S.card : ℝ) * (2 * Real.sqrt T) * (2 * Real.log (2 * T)) := by
      have hprod : Real.sqrt (2 * T) * Real.log (4 * T)
          ≤ (2 * Real.sqrt T) * (2 * Real.log (2 * T)) :=
        mul_le_mul hsq hlog4 h4Tpos.le (by positivity)
      calc (S.card : ℝ) * Real.sqrt (2 * T) * Real.log (4 * T)
          = (S.card : ℝ) * (Real.sqrt (2 * T) * Real.log (4 * T)) := by ring
        _ ≤ (S.card : ℝ) * ((2 * Real.sqrt T) * (2 * Real.log (2 * T))) :=
            mul_le_mul_of_nonneg_left hprod hS0
        _ = (S.card : ℝ) * (2 * Real.sqrt T) * (2 * Real.log (2 * T)) := by ring
    have hstep1 : (N : ℝ) + C * ((N : ℝ) * (2 * (1 + Real.log (2 * T)))
          + (S.card : ℝ) * Real.sqrt (2 * T) * Real.log (4 * T))
        ≤ ((1 + 2 * C) / Real.log 2 + 2 * C) * ((N : ℝ) * Real.log (2 * T))
            + (4 * C) * ((S.card : ℝ) * Real.sqrt T * Real.log (2 * T)) := by
      have hprod2 : (N : ℝ) * (2 * (1 + Real.log (2 * T)))
          ≤ (N : ℝ) * ((2 / Real.log 2 + 2) * Real.log (2 * T)) :=
        mul_le_mul_of_nonneg_left h2 hN0
      have hmono : C * ((N : ℝ) * (2 * (1 + Real.log (2 * T)))
            + (S.card : ℝ) * Real.sqrt (2 * T) * Real.log (4 * T))
          ≤ C * ((N : ℝ) * ((2 / Real.log 2 + 2) * Real.log (2 * T))
            + (S.card : ℝ) * (2 * Real.sqrt T) * (2 * Real.log (2 * T))) := by
        refine mul_le_mul_of_nonneg_left ?_ hC0
        linarith
      have hcomb : C * ((N : ℝ) * ((2 / Real.log 2 + 2) * Real.log (2 * T))
            + (S.card : ℝ) * (2 * Real.sqrt T) * (2 * Real.log (2 * T)))
          = C * (2 / Real.log 2 + 2) * ((N : ℝ) * Real.log (2 * T))
              + (4 * C) * ((S.card : ℝ) * Real.sqrt T * Real.log (2 * T)) := by ring
      have hid : (1 / Real.log 2) * ((N : ℝ) * Real.log (2 * T))
          + C * (2 / Real.log 2 + 2) * ((N : ℝ) * Real.log (2 * T))
          = ((1 + 2 * C) / Real.log 2 + 2 * C) * ((N : ℝ) * Real.log (2 * T)) := by ring
      linarith
    have hstep2 : ((1 + 2 * C) / Real.log 2 + 2 * C) * ((N : ℝ) * Real.log (2 * T))
          + (4 * C) * ((S.card : ℝ) * Real.sqrt T * Real.log (2 * T))
        ≤ ((1 + 2 * C) / Real.log 2 + 6 * C)
            * (((N : ℝ) + (S.card : ℝ) * Real.sqrt T) * Real.log (2 * T)) := by
      have hdecomp : ((N : ℝ) + (S.card : ℝ) * Real.sqrt T) * Real.log (2 * T)
          = (N : ℝ) * Real.log (2 * T)
            + (S.card : ℝ) * Real.sqrt T * Real.log (2 * T) := by ring
      rw [hdecomp]
      have hexpand : ((1 + 2 * C) / Real.log 2 + 6 * C)
          * ((N : ℝ) * Real.log (2 * T) + (S.card : ℝ) * Real.sqrt T * Real.log (2 * T))
          = ((1 + 2 * C) / Real.log 2 + 2 * C) * ((N : ℝ) * Real.log (2 * T))
            + ((1 + 2 * C) / Real.log 2 + 2 * C)
                * ((S.card : ℝ) * Real.sqrt T * Real.log (2 * T))
            + (4 * C) * ((N : ℝ) * Real.log (2 * T))
            + (4 * C) * ((S.card : ℝ) * Real.sqrt T * Real.log (2 * T)) := by ring
      rw [hexpand]
      have hx1 : (0 : ℝ) ≤ ((1 + 2 * C) / Real.log 2 + 2 * C)
          * ((S.card : ℝ) * Real.sqrt T * Real.log (2 * T)) :=
        mul_nonneg hA (mul_nonneg (mul_nonneg hS0 hsq0) hL0)
      have hx2 : (0 : ℝ) ≤ (4 * C) * ((N : ℝ) * Real.log (2 * T)) :=
        mul_nonneg hB (mul_nonneg hN0 hL0)
      linarith
    exact le_trans hstep1 hstep2
  -- assemble
  have hsum_nonneg : (0 : ℝ) ≤ ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hdirpoly : ∀ t : ℝ, mrDirPoly a N t = ∑ n ∈ Finset.Icc 1 N, a n * nPow t n := by
    intro t
    rfl
  calc ∑ t ∈ S, ‖mrDirPoly a N t‖ ^ 2
      = ∑ t ∈ S, ‖∑ n ∈ Finset.Icc 1 N, a n * nPow t n‖ ^ 2 := by
        simp only [hdirpoly]
    _ ≤ ((N : ℝ) + C * ((N : ℝ) * (2 * (1 + Real.log (2 * T)))
          + (S.card : ℝ) * Real.sqrt (2 * T) * Real.log (4 * T)))
        * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := hdual
    _ ≤ ((1 + 2 * C) / Real.log 2 + 6 * C)
          * (((N : ℝ) + (S.card : ℝ) * Real.sqrt T) * Real.log (2 * T))
          * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hfinal hsum_nonneg
    _ = ((1 + 2 * C) / Real.log 2 + 6 * C) * (((N : ℝ) + (S.card : ℝ) * Real.sqrt T))
          * Real.log (2 * T) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by ring

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare
