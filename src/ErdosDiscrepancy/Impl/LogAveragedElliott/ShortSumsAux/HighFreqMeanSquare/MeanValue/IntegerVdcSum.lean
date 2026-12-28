import Mathlib
import ErdosDiscrepancy.Specs.IntegerHalaszAux

/-!
# Dyadic summation of the block van der Corput bounds (card `M02D7B2C2`)

This file derives the pointwise van der Corput bound
`‖∑_{1 ≤ n ≤ N} n^{iθ}‖ ≪ N/θ + √θ·log(2θ)` for `N ≥ 1`, `θ ≥ 1`
(`IntegerExpSumVdCStatement`) from the block version on half-dyadic blocks
`(A, B]`, `2A ≤ B ≤ 2A + 1` (`IntegerVdCBlockStatement`).

The proof decomposes `Finset.Icc 1 N` into the dyadic chain of blocks
`(⌊B/2⌋, B]`, `B = N, ⌊N/2⌋, ⌊N/4⌋, …` (lemma `intExpSum_split`), and sums the
block bounds.  Blocks with `2θ ≤ ⌊B/2⌋` contribute `≪ M/θ` and their lengths add
up to `N`; the remaining `O(log θ)` "fast" blocks have geometrically decreasing
lengths `M ≍ B/2`, so their `√M` and `√(M log 2M)` contributions form a
convergent geometric series bounded by `≪ √θ log(2θ)`.
-/

set_option maxHeartbeats 1600000

noncomputable section

open scoped BigOperators Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare

namespace IntegerVdcSumAux

/-! ### The summands and the dyadic splitting -/

/-- The summand `e ^ (i θ log n)` of the integer exponential sum. -/
def expTerm (θ : ℝ) (n : ℕ) : ℂ :=
  Complex.exp ((θ : ℂ) * (Real.log (n : ℝ) : ℂ) * Complex.I)

/-- The block sum `∑_{A < n ≤ B} e ^ (i θ log n)`. -/
def blockSum (A B : ℕ) (θ : ℝ) : ℂ := ∑ n ∈ Finset.Ioc A B, expTerm θ n

lemma intExpSum_eq (N : ℕ) (θ : ℝ) :
    intExpSum N θ = ∑ n ∈ Finset.Icc 1 N, expTerm θ n := rfl

lemma blockSum_eq (A B : ℕ) (θ : ℝ) :
    blockSum A B θ = ∑ n ∈ Finset.Ioc A B,
      Complex.exp ((θ : ℂ) * (Real.log (n : ℝ) : ℂ) * Complex.I) := rfl

/-- Splitting `∑_{n ≤ N}` into `∑_{n ≤ A}` and the block `(A, N]`. -/
lemma intExpSum_split (N A : ℕ) (hA : A ≤ N) (θ : ℝ) :
    intExpSum N θ = intExpSum A θ + blockSum A N θ := by
  have hEq : (Finset.Icc (1 : ℕ) N) = Finset.Icc 1 A ∪ Finset.Ioc A N := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]
    omega
  have hDis : Disjoint (Finset.Icc (1 : ℕ) A) (Finset.Ioc A N) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    have hx' := Finset.mem_Icc.mp hx
    have hy' := Finset.mem_Ioc.mp hy
    omega
  simp only [intExpSum_eq, blockSum, hEq, Finset.sum_union hDis]

/-! ### Elementary real estimates -/

lemma log2N_nonneg {N : ℕ} (hN : 1 ≤ N) : 0 ≤ Real.log (2 * (N : ℝ)) := by
  apply Real.log_nonneg
  exact_mod_cast (show 1 ≤ 2 * N by omega)

/-- `√x ≤ (7/8) √y` whenever `x ≤ (49/64) y` and `y ≥ 0`. -/
lemma sqrt_le_seven_eights {x y : ℝ} (hy : 0 ≤ y) (h : x ≤ (49 : ℝ) / 64 * y) :
    Real.sqrt x ≤ (7 : ℝ) / 8 * Real.sqrt y := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  nlinarith [Real.sq_sqrt hy]

/-! ### The chain bound and its monotonicity -/

/-- Nonlinear part of the chain bound. -/
def chainTail (K : ℝ) (N : ℕ) (θ : ℝ) : ℝ :=
  K * (Real.sqrt θ * Real.log (2 * (N : ℝ))) +
    K * Real.sqrt ((N : ℝ) * Real.log (2 * (N : ℝ))) + K * Real.sqrt (N : ℝ)

/-- The full chain bound `K * (N/θ + √θ log(2N) + √(N log(2N)) + √N)`. -/
def chainBound (K : ℝ) (N : ℕ) (θ : ℝ) : ℝ := K * ((N : ℝ) / θ) + chainTail K N θ

lemma chainTail_mono {K : ℝ} (hK : 0 ≤ K) {N M : ℕ} (hNM : N ≤ M) (hN : 1 ≤ N) (θ : ℝ) :
    chainTail K N θ ≤ chainTail K M θ := by
  have hlog : Real.log (2 * (N : ℝ)) ≤ Real.log (2 * (M : ℝ)) :=
    Real.log_le_log (by exact_mod_cast (show (0 : ℕ) < 2 * N by omega))
      (by exact_mod_cast (show 2 * N ≤ 2 * M by omega))
  have hprod : (N : ℝ) * Real.log (2 * (N : ℝ)) ≤ (M : ℝ) * Real.log (2 * (M : ℝ)) :=
    mul_le_mul (by exact_mod_cast hNM) hlog (log2N_nonneg hN) (by positivity)
  have h1 : K * (Real.sqrt θ * Real.log (2 * (N : ℝ))) ≤
      K * (Real.sqrt θ * Real.log (2 * (M : ℝ))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg θ)) hK
  have h2 : K * Real.sqrt ((N : ℝ) * Real.log (2 * (N : ℝ))) ≤
      K * Real.sqrt ((M : ℝ) * Real.log (2 * (M : ℝ))) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hprod) hK
  have h3 : K * Real.sqrt (N : ℝ) ≤ K * Real.sqrt (M : ℝ) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hNM)) hK
  unfold chainTail
  linarith

lemma chainBound_mono {K : ℝ} (hK : 0 ≤ K) {N M : ℕ} (hNM : N ≤ M) (hN : 1 ≤ N)
    (θ : ℝ) (hθ : 0 < θ) : chainBound K N θ ≤ chainBound K M θ := by
  have h1 : K * ((N : ℝ) / θ) ≤ K * ((M : ℝ) / θ) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by exact_mod_cast hNM) hθ.le) hK
  have h2 := chainTail_mono hK hNM hN θ
  unfold chainBound
  linarith

/-- The `√N` part of the chain bound is a lower bound for the whole. -/
lemma chainBound_ge_sqrt {K : ℝ} (hK : 0 ≤ K) {N : ℕ} (hN : 1 ≤ N) {θ : ℝ} (hθ : 0 < θ) :
    K * Real.sqrt (N : ℝ) ≤ chainBound K N θ := by
  unfold chainBound chainTail
  have h1 : 0 ≤ K * ((N : ℝ) / θ) := by positivity
  have h2 : 0 ≤ K * (Real.sqrt θ * Real.log (2 * (N : ℝ))) :=
    mul_nonneg hK (mul_nonneg (Real.sqrt_nonneg θ) (log2N_nonneg hN))
  have h3 : 0 ≤ K * Real.sqrt ((N : ℝ) * Real.log (2 * (N : ℝ))) :=
    mul_nonneg hK (Real.sqrt_nonneg _)
  linarith

/-! ### The key dyadic chain estimate -/

/-- **Dyadic chain estimate.**  Summing the block bounds along the dyadic chain
gives `‖∑_{n ≤ N} n^{iθ}‖ ≤ chainBound (8C+1) N θ` for all `N ≥ 1`, `θ ≥ 1`. -/
lemma chain_le (C : ℝ) (hC : 0 < C)
    (hblk : ∀ (θ : ℝ) (A B : ℕ), 1 ≤ θ → 1 ≤ A → 2 * A ≤ B → B ≤ 2 * A + 1 →
      ((2 * θ ≤ (A : ℝ)) →
          ‖blockSum A B θ‖ ≤ C * (((B - A : ℕ) : ℝ) / θ)) ∧
      (((A : ℝ) < 2 * θ) →
          ‖blockSum A B θ‖ ≤ C * (Real.sqrt ((B - A : ℕ) : ℝ) + Real.sqrt θ +
            Real.sqrt (((B - A : ℕ) : ℝ) * Real.log (2 * ((B - A : ℕ) : ℝ)))))) :
    ∀ (N : ℕ) (θ : ℝ), 1 ≤ N → 1 ≤ θ →
      ‖intExpSum N θ‖ ≤ chainBound (8 * C + 1) N θ := by
  have hK0 : (0 : ℝ) < 8 * C + 1 := by positivity
  have hK8 : 8 * C ≤ 8 * C + 1 := by linarith
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro θ hN hθ
    rcases Nat.eq_or_lt_of_le hN with h1 | hN2
    · -- base case `N = 1`
      subst h1
      have hsum : intExpSum 1 θ = 1 := by
        rw [intExpSum]
        have hset : (Finset.Icc (1 : ℕ) 1) = {1} := by ext x; simp
        rw [hset, Finset.sum_singleton]
        simp
      have hnorm : ‖(1 : ℂ)‖ = 1 := by norm_num
      rw [hsum, hnorm]
      have hc : Real.sqrt ((1 : ℕ) : ℝ) = 1 := by norm_num
      have hbase : (1 : ℝ) ≤ (8 * C + 1) * Real.sqrt ((1 : ℕ) : ℝ) := by
        rw [hc]
        linarith
      exact hbase.trans (chainBound_ge_sqrt hK0.le (le_refl 1) (by linarith))
    · -- step: `2 ≤ N`
      have hA1 : 1 ≤ N / 2 := by omega
      have hAN : N / 2 ≤ N := by omega
      have h2A : 2 * (N / 2) ≤ N := by omega
      have hNle : N ≤ 2 * (N / 2) + 1 := by omega
      have hblk' := hblk θ (N / 2) N hθ hA1 h2A hNle
      have ihA := ih (N / 2) (by omega) θ hA1 hθ
      have hstep1 : ‖intExpSum N θ‖ ≤
          chainBound (8 * C + 1) (N / 2) θ + ‖blockSum (N / 2) N θ‖ := by
        rw [intExpSum_split N (N / 2) hAN θ]
        exact (norm_add_le _ _).trans (add_le_add_right ihA _)
      rcases le_or_lt (2 * θ) ((N / 2 : ℕ) : ℝ) with hslow | hfast
      · -- slow block: first derivative bound
        have hb := hblk'.1 hslow
        rw [blockSum_eq] at hb
        have hCK : C * (((N - N / 2 : ℕ) : ℝ) / θ) ≤
            (8 * C + 1) * (((N - N / 2 : ℕ) : ℝ) / θ) :=
          mul_le_mul_of_nonneg_right (by linarith : C ≤ 8 * C + 1)
            (div_nonneg (by positivity) (by linarith))
        have hmono := chainTail_mono hK0.le hAN hA1 θ
        have hid : (8 * C + 1) * (((N / 2 : ℕ) : ℝ) / θ) +
            (8 * C + 1) * (((N - N / 2 : ℕ) : ℝ) / θ) = (8 * C + 1) * ((N : ℝ) / θ) := by
          have hMc : ((N - N / 2 : ℕ) : ℝ) = (N : ℝ) - ((N / 2 : ℕ) : ℝ) :=
            Nat.cast_sub (by omega)
          rw [hMc]
          field_simp
          ring
        calc ‖intExpSum N θ‖ ≤
            chainBound (8 * C + 1) (N / 2) θ + ‖blockSum (N / 2) N θ‖ := hstep1
          _ ≤ chainBound (8 * C + 1) (N / 2) θ + C * (((N - N / 2 : ℕ) : ℝ) / θ) :=
              add_le_add_left hb _
          _ ≤ chainBound (8 * C + 1) (N / 2) θ +
              (8 * C + 1) * (((N - N / 2 : ℕ) : ℝ) / θ) := add_le_add_left hCK _
          _ ≤ chainBound (8 * C + 1) N θ := by
              unfold chainBound
              linarith
      · -- fast block: second derivative bound
        have hb := hblk'.2 hfast
        rw [blockSum_eq] at hb
        -- casts
        have hMcast : ((N - N / 2 : ℕ) : ℝ) = (N : ℝ) - ((N / 2 : ℕ) : ℝ) :=
          Nat.cast_sub (by omega)
        have h1' : 2 * ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2A
        have h2' : (N : ℝ) ≤ 2 * ((N / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hNle
        have hA1' : (1 : ℝ) ≤ ((N / 2 : ℕ) : ℝ) := by exact_mod_cast hA1
        have hMpos : (1 : ℝ) ≤ ((N - N / 2 : ℕ) : ℝ) := by
          have hh : 1 ≤ N - N / 2 := by omega
          exact_mod_cast hh
        have hM0 : (0 : ℝ) ≤ ((N - N / 2 : ℕ) : ℝ) := by linarith
        have hA0 : (0 : ℝ) ≤ ((N / 2 : ℕ) : ℝ) := by linarith
        have hN0 : (0 : ℝ) ≤ (N : ℝ) := by positivity
        -- `M ≤ 49/64 * N` and `A ≤ 49/64 * N`
        have hM49 : ((N - N / 2 : ℕ) : ℝ) ≤ (49 : ℝ) / 64 * (N : ℝ) := by
          rw [hMcast]
          linarith
        have hA49 : ((N / 2 : ℕ) : ℝ) ≤ (49 : ℝ) / 64 * (N : ℝ) := by
          have hle : ((N / 2 : ℕ) : ℝ) ≤ ((N - N / 2 : ℕ) : ℝ) := by
            exact_mod_cast (show N / 2 ≤ N - N / 2 by omega)
          exact hle.trans hM49
        -- logarithms
        have hlogdiff : Real.log 2 ≤
            Real.log (2 * (N : ℝ)) - Real.log (2 * ((N / 2 : ℕ) : ℝ)) := by
          have hl : Real.log (2 * (2 * ((N / 2 : ℕ) : ℝ))) =
              Real.log 2 + Real.log (2 * ((N / 2 : ℕ) : ℝ)) :=
            Real.log_mul (by norm_num) (by linarith)
          have hpow : 2 * (2 * ((N / 2 : ℕ) : ℝ)) ≤ 2 * (N : ℝ) := by linarith
          have hle : Real.log (2 * (2 * ((N / 2 : ℕ) : ℝ))) ≤ Real.log (2 * (N : ℝ)) :=
            Real.log_le_log (by linarith) hpow
          linarith
        have hlogM : Real.log (2 * ((N - N / 2 : ℕ) : ℝ)) ≤ Real.log (2 * (N : ℝ)) := by
          apply Real.log_le_log (by linarith)
          exact_mod_cast (show 2 * (N - N / 2) ≤ 2 * N by omega)
        have hlogA : Real.log (2 * ((N / 2 : ℕ) : ℝ)) ≤
            Real.log (2 * ((N - N / 2 : ℕ) : ℝ)) := by
          apply Real.log_le_log (by linarith)
          exact_mod_cast (show 2 * (N / 2) ≤ 2 * (N - N / 2) by omega)
        -- products
        have hMlog : ((N - N / 2 : ℕ) : ℝ) * Real.log (2 * ((N - N / 2 : ℕ) : ℝ)) ≤
            (49 : ℝ) / 64 * ((N : ℝ) * Real.log (2 * (N : ℝ))) := by
          calc ((N - N / 2 : ℕ) : ℝ) * Real.log (2 * ((N - N / 2 : ℕ) : ℝ))
              ≤ ((49 : ℝ) / 64 * (N : ℝ)) * Real.log (2 * (N : ℝ)) :=
                mul_le_mul hM49 hlogM (log2N_nonneg (by omega)) (by positivity)
            _ = (49 : ℝ) / 64 * ((N : ℝ) * Real.log (2 * (N : ℝ))) := by ring
        have hAlog : ((N / 2 : ℕ) : ℝ) * Real.log (2 * ((N / 2 : ℕ) : ℝ)) ≤
            (49 : ℝ) / 64 * ((N : ℝ) * Real.log (2 * (N : ℝ))) := by
          calc ((N / 2 : ℕ) : ℝ) * Real.log (2 * ((N / 2 : ℕ) : ℝ))
              ≤ ((N - N / 2 : ℕ) : ℝ) * Real.log (2 * ((N - N / 2 : ℕ) : ℝ)) :=
                mul_le_mul (by exact_mod_cast (show N / 2 ≤ N - N / 2 by omega)) hlogA
                  (log2N_nonneg (by omega)) hM0
            _ ≤ (49 : ℝ) / 64 * ((N : ℝ) * Real.log (2 * (N : ℝ))) := hMlog
        -- square roots
        have hNlog0 : (0 : ℝ) ≤ (N : ℝ) * Real.log (2 * (N : ℝ)) :=
          mul_nonneg hN0 (log2N_nonneg (by omega))
        have hsqrtM : Real.sqrt ((N - N / 2 : ℕ) : ℝ) ≤ (7 : ℝ) / 8 * Real.sqrt (N : ℝ) :=
          sqrt_le_seven_eights hN0 hM49
        have hsqrtA : Real.sqrt ((N / 2 : ℕ) : ℝ) ≤ (7 : ℝ) / 8 * Real.sqrt (N : ℝ) :=
          sqrt_le_seven_eights hN0 hA49
        have hsqrtMlog : Real.sqrt (((N - N / 2 : ℕ) : ℝ) *
            Real.log (2 * ((N - N / 2 : ℕ) : ℝ))) ≤
            (7 : ℝ) / 8 * Real.sqrt ((N : ℝ) * Real.log (2 * (N : ℝ))) :=
          sqrt_le_seven_eights hNlog0 hMlog
        have hsqrtAlog : Real.sqrt (((N / 2 : ℕ) : ℝ) * Real.log (2 * ((N / 2 : ℕ) : ℝ))) ≤
            (7 : ℝ) / 8 * Real.sqrt ((N : ℝ) * Real.log (2 * (N : ℝ))) :=
          sqrt_le_seven_eights hNlog0 hAlog
        -- comparison of constants
        have hClog : C ≤ (8 * C + 1) * Real.log 2 := by
          have h2 : 8 * C * ((1 : ℝ) / 2) ≤ 8 * C * Real.log 2 :=
            mul_le_mul_of_nonneg_left hlog2 (by positivity)
          have h3 : 8 * C * Real.log 2 ≤ (8 * C + 1) * Real.log 2 :=
            mul_le_mul_of_nonneg_right hK8 (by linarith)
          nlinarith
        have h7C : (7 : ℝ) / 8 * C ≤ (1 : ℝ) / 8 * (8 * C + 1) := by
          have h : 7 * C ≤ 8 * C + 1 := by linarith
          nlinarith
        -- the three comparisons
        have hi : C * Real.sqrt θ ≤
            (8 * C + 1) * (Real.sqrt θ * Real.log (2 * (N : ℝ))) -
              (8 * C + 1) * (Real.sqrt θ * Real.log (2 * ((N / 2 : ℕ) : ℝ))) := by
          have h1 : (8 * C + 1) * Real.sqrt θ * Real.log 2 ≤
              (8 * C + 1) * Real.sqrt θ *
                (Real.log (2 * (N : ℝ)) - Real.log (2 * ((N / 2 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left hlogdiff
              (mul_nonneg hK0.le (Real.sqrt_nonneg θ))
          have h2 : C * Real.sqrt θ ≤ ((8 * C + 1) * Real.log 2) * Real.sqrt θ :=
            mul_le_mul_of_nonneg_right hClog (Real.sqrt_nonneg θ)
          rw [mul_sub] at h1
          nlinarith
        have hii : C * Real.sqrt ((N - N / 2 : ℕ) : ℝ) ≤
            (8 * C + 1) * Real.sqrt (N : ℝ) -
              (8 * C + 1) * Real.sqrt ((N / 2 : ℕ) : ℝ) := by
          have h1 : C * Real.sqrt ((N - N / 2 : ℕ) : ℝ) ≤
              C * ((7 : ℝ) / 8 * Real.sqrt (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hsqrtM hC.le
          have h2 : (8 * C + 1) * Real.sqrt ((N / 2 : ℕ) : ℝ) ≤
              (8 * C + 1) * ((7 : ℝ) / 8 * Real.sqrt (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hsqrtA hK0.le
          have h3 : C * ((7 : ℝ) / 8 * Real.sqrt (N : ℝ)) ≤
              (1 : ℝ) / 8 * ((8 * C + 1) * Real.sqrt (N : ℝ)) := by
            calc C * ((7 : ℝ) / 8 * Real.sqrt (N : ℝ)) =
                ((7 : ℝ) / 8 * C) * Real.sqrt (N : ℝ) := by ring
              _ ≤ ((1 : ℝ) / 8 * (8 * C + 1)) * Real.sqrt (N : ℝ) :=
                mul_le_mul_of_nonneg_right h7C (Real.sqrt_nonneg _)
              _ = (1 : ℝ) / 8 * ((8 * C + 1) * Real.sqrt (N : ℝ)) := by ring
          nlinarith
        have hiii : C * Real.sqrt (((N - N / 2 : ℕ) : ℝ) *
            Real.log (2 * ((N - N / 2 : ℕ) : ℝ))) ≤
            (8 * C + 1) * Real.sqrt ((N : ℝ) * Real.log (2 * (N : ℝ))) -
              (8 * C + 1) * Real.sqrt (((N / 2 : ℕ) : ℝ) *
                Real.log (2 * ((N / 2 : ℕ) : ℝ))) := by
          have h1 : C * Real.sqrt (((N - N / 2 : ℕ) : ℝ) *
              Real.log (2 * ((N - N / 2 : ℕ) : ℝ))) ≤
              C * ((7 : ℝ) / 8 * Real.sqrt ((N : ℝ) * Real.log (2 * (N : ℝ)))) :=
            mul_le_mul_of_nonneg_left hsqrtMlog hC.le
          have h2 : (8 * C + 1) * Real.sqrt (((N / 2 : ℕ) : ℝ) *
              Real.log (2 * ((N / 2 : ℕ) : ℝ))) ≤
              (8 * C + 1) * ((7 : ℝ) / 8 * Real.sqrt ((N : ℝ) * Real.log (2 * (N : ℝ)))) :=
            mul_le_mul_of_nonneg_left hsqrtAlog hK0.le
          have h3 : C * ((7 : ℝ) / 8 * Real.sqrt ((N : ℝ) * Real.log (2 * (N : ℝ)))) ≤
              (1 : ℝ) / 8 * ((8 * C + 1) *
                Real.sqrt ((N : ℝ) * Real.log (2 * (N : ℝ)))) := by
            calc C * ((7 : ℝ) / 8 * Real.sqrt ((N : ℝ) * Real.log (2 * (N : ℝ)))) =
                ((7 : ℝ) / 8 * C) * Real.sqrt ((N : ℝ) * Real.log (2 * (N : ℝ))) := by ring
              _ ≤ ((1 : ℝ) / 8 * (8 * C + 1)) *
                    Real.sqrt ((N : ℝ) * Real.log (2 * (N : ℝ))) :=
                mul_le_mul_of_nonneg_right h7C (Real.sqrt_nonneg _)
              _ = (1 : ℝ) / 8 * ((8 * C + 1) *
                    Real.sqrt ((N : ℝ) * Real.log (2 * (N : ℝ)))) := by ring
          nlinarith
        have hdiv : (8 * C + 1) * (((N / 2 : ℕ) : ℝ) / θ) ≤ (8 * C + 1) * ((N : ℝ) / θ) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (by exact_mod_cast hAN) (by linarith)) hK0.le
        calc ‖intExpSum N θ‖ ≤
            chainBound (8 * C + 1) (N / 2) θ + ‖blockSum (N / 2) N θ‖ := hstep1
          _ ≤ chainBound (8 * C + 1) (N / 2) θ +
              C * (Real.sqrt ((N - N / 2 : ℕ) : ℝ) + Real.sqrt θ +
                Real.sqrt (((N - N / 2 : ℕ) : ℝ) *
                  Real.log (2 * ((N - N / 2 : ℕ) : ℝ)))) := add_le_add_left hb _
          _ ≤ chainBound (8 * C + 1) N θ := by
              unfold chainBound chainTail
              nlinarith [hi, hii, hiii, hdiv]

/-! ### Absorbing the chain bound at the threshold `B ≤ 4θ + 2` -/

lemma chainBound_absorb {K : ℝ} (hK : 0 ≤ K) {B : ℕ} (hB1 : 1 ≤ B) {θ : ℝ} (hθ : 1 ≤ θ)
    (hB : (B : ℝ) ≤ 4 * θ + 2) :
    chainBound K B θ ≤ 48 * K * (Real.sqrt θ * Real.log (2 * θ)) := by
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogθ : (1 : ℝ) / 4 ≤ Real.log (2 * θ) := by
    have hle : Real.log 2 ≤ Real.log (2 * θ) :=
      Real.log_le_log (by norm_num) (by linarith)
    have h9 := Real.log_two_gt_d9
    linarith
  have hlogθpos : (0 : ℝ) < Real.log (2 * θ) := by linarith
  have hB6 : (B : ℝ) ≤ 6 * θ := by linarith
  have hBlog2 : (0 : ℝ) ≤ Real.log (2 * (B : ℝ)) := log2N_nonneg hB1
  -- `log (8θ + 4) ≤ 4 log (2θ)`
  have hlog84 : Real.log (8 * θ + 4) ≤ 4 * Real.log (2 * θ) := by
    have h3 : (1 : ℝ) ≤ θ ^ 3 := by
      have hh := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 by norm_num) hθ 3
      simpa using hh
    have h4 : θ ≤ θ ^ 4 := by nlinarith
    have hpow : (8 : ℝ) * θ + 4 ≤ (2 * θ) ^ 4 := by nlinarith
    calc Real.log (8 * θ + 4) ≤ Real.log ((2 * θ) ^ 4) :=
          Real.log_le_log (by linarith) hpow
      _ = 4 * Real.log (2 * θ) := by rw [Real.log_pow]; norm_num
  have hlogB : Real.log (2 * (B : ℝ)) ≤ 4 * Real.log (2 * θ) := by
    have hB1' : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB1
    have hle : Real.log (2 * (B : ℝ)) ≤ Real.log (8 * θ + 4) := by
      apply Real.log_le_log (by linarith)
      nlinarith
    exact hle.trans hlog84
  have hsqθ : Real.sqrt θ ^ 2 = θ := Real.sq_sqrt (show (0 : ℝ) ≤ θ by linarith)
  have hsqrtB : Real.sqrt (B : ℝ) ≤ (5 : ℝ) / 2 * Real.sqrt θ := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith
  have hBlog : (B : ℝ) * Real.log (2 * (B : ℝ)) ≤ 24 * θ * Real.log (2 * θ) := by
    calc (B : ℝ) * Real.log (2 * (B : ℝ)) ≤ (6 * θ) * (4 * Real.log (2 * θ)) :=
          mul_le_mul hB6 hlogB hBlog2 (by positivity)
      _ = 24 * θ * Real.log (2 * θ) := by ring
  have hsqrtBlog : Real.sqrt ((B : ℝ) * Real.log (2 * (B : ℝ))) ≤
      10 * (Real.sqrt θ * Real.log (2 * θ)) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hprod : (0 : ℝ) ≤ θ * Real.log (2 * θ) * (100 * Real.log (2 * θ) - 24) :=
      mul_nonneg (mul_nonneg (by linarith) hlogθpos.le) (by nlinarith)
    nlinarith
  have hBdiv : (B : ℝ) / θ ≤ 6 := by rw [div_le_iff₀ (by linarith)]; nlinarith
  have hs1 : (1 : ℝ) ≤ Real.sqrt θ := by
    have hh : Real.sqrt (1 : ℝ) ≤ Real.sqrt θ := Real.sqrt_le_sqrt (by linarith)
    simpa using hh
  have h6 : (6 : ℝ) ≤ 24 * (Real.sqrt θ * Real.log (2 * θ)) := by
    have hh := mul_le_mul hs1 hlogθ (by norm_num) (Real.sqrt_nonneg θ)
    nlinarith
  have h52 : (5 : ℝ) / 2 * Real.sqrt θ ≤ 10 * (Real.sqrt θ * Real.log (2 * θ)) := by
    have h2 : (5 : ℝ) / 2 ≤ 10 * Real.log (2 * θ) := by nlinarith
    have hh := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg θ)
    nlinarith
  unfold chainBound chainTail
  have hKdiv : K * ((B : ℝ) / θ) ≤ K * 6 := mul_le_mul_of_nonneg_left hBdiv hK
  have hA : K * (Real.sqrt θ * Real.log (2 * (B : ℝ))) ≤
      K * (Real.sqrt θ * (4 * Real.log (2 * θ))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogB (Real.sqrt_nonneg θ)) hK
  have hB' : K * Real.sqrt ((B : ℝ) * Real.log (2 * (B : ℝ))) ≤
      K * (10 * (Real.sqrt θ * Real.log (2 * θ))) :=
    mul_le_mul_of_nonneg_left hsqrtBlog hK
  have hC' : K * Real.sqrt (B : ℝ) ≤ K * ((5 : ℝ) / 2 * Real.sqrt θ) :=
    mul_le_mul_of_nonneg_left hsqrtB hK
  have hD : K * 6 ≤ K * (24 * (Real.sqrt θ * Real.log (2 * θ))) :=
    mul_le_mul_of_nonneg_left h6 hK
  nlinarith

/-! ### The main theorem -/

end IntegerVdcSumAux

open IntegerVdcSumAux in
/-- **Dyadic summation of the block van der Corput bounds.**
From the half-dyadic block bound `IntegerVdCBlockStatement` we obtain the
pointwise bound `‖∑_{n ≤ N} n^{iθ}‖ ≪ N/θ + √θ log(2θ)`. -/
theorem integer_vdc_sum (h : IntegerVdCBlockStatement) : IntegerExpSumVdCStatement := by
  obtain ⟨C, hC, hblk⟩ := h
  have hchain := IntegerVdcSumAux.chain_le C hC hblk
  have hK0 : (0 : ℝ) < 8 * C + 1 := by positivity
  have hslow : ∀ (N : ℕ) (θ : ℝ), 1 ≤ N → 1 ≤ θ →
      ‖intExpSum N θ‖ ≤ C * ((N : ℝ) / θ) +
        48 * (8 * C + 1) * (Real.sqrt θ * Real.log (2 * θ)) := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro θ hN hθ
      rcases le_or_lt ((N : ℝ)) (4 * θ + 2) with hsmall | hbig
      · calc ‖intExpSum N θ‖ ≤ IntegerVdcSumAux.chainBound (8 * C + 1) N θ :=
            hchain N θ hN hθ
          _ ≤ 48 * (8 * C + 1) * (Real.sqrt θ * Real.log (2 * θ)) :=
            IntegerVdcSumAux.chainBound_absorb hK0.le hN hθ hsmall
          _ ≤ C * ((N : ℝ) / θ) + 48 * (8 * C + 1) * (Real.sqrt θ * Real.log (2 * θ)) := by
            have h0 : 0 ≤ C * ((N : ℝ) / θ) := by positivity
            linarith
      · have hNbig : 6 < N := by
          have hh : (6 : ℝ) < (N : ℝ) := by linarith
          exact_mod_cast hh
        have hA1 : 1 ≤ N / 2 := by omega
        have hAN : N / 2 ≤ N := by omega
        have h2A : 2 * (N / 2) ≤ N := by omega
        have hNle : N ≤ 2 * (N / 2) + 1 := by omega
        have hA2 : 2 * θ ≤ ((N / 2 : ℕ) : ℝ) := by
          have h1 : (N : ℝ) ≤ 2 * ((N / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hNle
          linarith
        have hb := (hblk θ (N / 2) N hθ hA1 h2A hNle).1 hA2
        have ihA := ih (N / 2) (by omega) θ hA1 hθ
        have hMc : ((N - N / 2 : ℕ) : ℝ) = (N : ℝ) - ((N / 2 : ℕ) : ℝ) :=
          Nat.cast_sub (by omega)
        calc ‖intExpSum N θ‖ ≤ ‖intExpSum (N / 2) θ‖ + ‖blockSum (N / 2) N θ‖ := by
              rw [IntegerVdcSumAux.intExpSum_split N (N / 2) hAN θ]
              exact norm_add_le _ _
          _ ≤ (C * (((N / 2 : ℕ) : ℝ) / θ) +
                48 * (8 * C + 1) * (Real.sqrt θ * Real.log (2 * θ))) +
                C * (((N - N / 2 : ℕ) : ℝ) / θ) := add_le_add ihA hb
          _ = C * ((N : ℝ) / θ) + 48 * (8 * C + 1) * (Real.sqrt θ * Real.log (2 * θ)) := by
              rw [hMc]
              field_simp
              ring
  unfold IntegerExpSumVdCStatement
  refine ⟨48 * (8 * C + 1) + C, by positivity, ?_⟩
  intro N θ hN hθ
  have hlogθpos : (0 : ℝ) ≤ Real.log (2 * θ) := by
    apply Real.log_nonneg
    linarith [Real.log_pos (show (1 : ℝ) < 2 by norm_num)]
  calc ‖intExpSum N θ‖ ≤ C * ((N : ℝ) / θ) +
        48 * (8 * C + 1) * (Real.sqrt θ * Real.log (2 * θ)) := hslow N θ hN hθ
    _ ≤ (48 * (8 * C + 1) + C) * ((N : ℝ) / θ + Real.sqrt θ * Real.log (2 * θ)) := by
        have h1 : 0 ≤ 48 * (8 * C + 1) * ((N : ℝ) / θ) := by positivity
        have h2 : 0 ≤ C * (Real.sqrt θ * Real.log (2 * θ)) :=
          mul_nonneg hC.le (mul_nonneg (Real.sqrt_nonneg θ) hlogθpos)
        nlinarith

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare
