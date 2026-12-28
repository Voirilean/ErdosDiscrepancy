import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.GrowthBoundAux.ZetaTrunc
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.GrowthBoundAux.DyadicExpSum
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.GrowthBoundAux.CubicSum
import ErdosDiscrepancy.Impl.BorweinChoiCoons.PrimeSums.VKDirichlet.HurwitzGrowth
import Mathlib

set_option maxHeartbeats 1000000

noncomputable section

open scoped BigOperators
open Filter Topology

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-! ## Statement pins -/

def VKZetaGrowthStatement : Prop :=
  ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
    ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re → s.re ≤ 1 → 3 ≤ |s.im| →
      ‖riemannZeta s‖ ≤
        A * |s.im| ^ (B * (1 - s.re) ^ ((3 : ℝ) / 2)) * (Real.log |s.im|) ^ ((2 : ℝ) / 3)

def VKZetaStripLogStatement : Prop :=
  ∃ A : ℝ, 0 < A ∧
    ∀ s : ℂ, 1 ≤ s.re → 3 ≤ |s.im| →
      ‖riemannZeta s‖ ≤ A * (Real.log |s.im|) ^ ((2 : ℝ) / 3)

/-! ## Growth bound -/

/-- The Vinogradov–Korobov growth bound for `ζ`, already established in
`VKDirichlet/HurwitzGrowth.lean` (card `M04B1B`). -/
theorem vk_zeta_growth : VKZetaGrowthStatement := by
  obtain ⟨A, B, hA, hB, _hdiff, hzeta⟩ :=
    ErdosDiscrepancy.Impl.BorweinChoiCoons.PrimeSums.vk_hurwitz_growth
  exact ⟨A, B, hA, hB, hzeta⟩

/-! ## Elementary helpers for the strip bound -/

private lemma ofReal_cpow_eq_cexp' {u : ℝ} (hu : 0 < u) (w : ℂ) :
    (u : ℂ) ^ w = Complex.exp (w * (Real.log u : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne'),
    Complex.ofReal_log hu.le, mul_comm]

private lemma norm_cexp_eq' (z : ℂ) : ‖Complex.exp z‖ = Real.exp z.re := by
  rw [Complex.norm_eq_abs, Complex.abs_exp]

private lemma norm_ofReal_cpow' {u : ℝ} (hu : 0 < u) (w : ℂ) :
    ‖(u : ℂ) ^ w‖ = u ^ w.re := by
  rw [ofReal_cpow_eq_cexp' hu, norm_cexp_eq', Real.rpow_def_of_pos hu]
  congr 1
  simp [Complex.mul_re, mul_comm]

private lemma sum_Ioc_add_Ioc' (f : ℕ → ℂ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    ∑ n ∈ Finset.Ioc a b, f n + ∑ n ∈ Finset.Ioc b c, f n = ∑ n ∈ Finset.Ioc a c, f n := by
  have hunion : Finset.Ioc a b ∪ Finset.Ioc b c = Finset.Ioc a c := by
    ext n; simp only [Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Ioc a b) (Finset.Ioc b c) := by
    rw [Finset.disjoint_left]; intro n h1 h2; simp only [Finset.mem_Ioc] at h1 h2; omega
  rw [← Finset.sum_union hdisj, hunion]

/-- Decomposition of `Ioc 0 (2^k)` into `{1,2}` and the dyadic blocks. -/
private lemma sum_Ioc_zero_pow_two (f : ℕ → ℂ) :
    ∀ k : ℕ, 1 ≤ k →
      ∑ n ∈ Finset.Ioc 0 (2 ^ k), f n
        = f 1 + f 2 + ∑ j ∈ Finset.Ioc 0 (k - 1),
            ∑ n ∈ Finset.Ioc (2 ^ j) (2 ^ (j + 1)), f n := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
      have h12 : Finset.Ioc 0 (2 ^ 1) = ({1, 2} : Finset ℕ) := by
        ext n
        simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_singleton, pow_one]
        omega
      rw [h12, Finset.sum_insert (by norm_num), Finset.sum_singleton]
      simp
  | succ k hk ih =>
      have hpow : 2 ^ k ≤ 2 ^ (k + 1) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)
      have hsplit := sum_Ioc_add_Ioc' f (Nat.zero_le _) hpow
      rw [← hsplit, ih]
      have hk1 : k + 1 - 1 = k := by omega
      rw [hk1]
      have hdecomp : Finset.Ioc 0 k = Finset.Ioc 0 (k - 1) ∪ {k} := by
        ext n; simp only [Finset.mem_Ioc, Finset.mem_union, Finset.mem_singleton]; omega
      have hdisj : Disjoint (Finset.Ioc 0 (k - 1)) ({k} : Finset ℕ) := by
        rw [Finset.disjoint_left]
        intro n h1 h2
        simp only [Finset.mem_Ioc] at h1
        simp only [Finset.mem_singleton] at h2
        omega
      rw [hdecomp, Finset.sum_union hdisj, Finset.sum_singleton]
      ring

/-- Dyadic decomposition of `∑_{n ≤ N} f n` at the scale `r = ⌊log₂ N⌋ + 1`. -/
private lemma sum_Ioc_dyadic_decomp' (f : ℕ → ℂ) {N r : ℕ}
    (_hN2 : 2 ≤ N) (hlo : 2 ^ (r - 1) ≤ N) (hhi : N < 2 ^ r) (hr2 : 2 ≤ r) :
    ∑ n ∈ Finset.Ioc 0 N, f n
      = f 1 + f 2 + ∑ j ∈ Finset.Ioc 0 (r - 1),
          ∑ n ∈ Finset.Ioc (2 ^ j) (min N (2 ^ (j + 1))), f n := by
  have hk : 1 ≤ r - 1 := by omega
  have hsplit := sum_Ioc_add_Ioc' f (Nat.zero_le _) hlo
  rw [← hsplit, sum_Ioc_zero_pow_two f (r - 1) hk]
  have hdecomp : Finset.Ioc 0 (r - 1) = Finset.Ioc 0 (r - 2) ∪ {r - 1} := by
    ext n; simp only [Finset.mem_Ioc, Finset.mem_union, Finset.mem_singleton]; omega
  have hdisj : Disjoint (Finset.Ioc 0 (r - 2)) ({r - 1} : Finset ℕ) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [Finset.mem_Ioc] at h1
    simp only [Finset.mem_singleton] at h2
    omega
  rw [hdecomp, Finset.sum_union hdisj, Finset.sum_singleton]
  have hA : ∀ j ∈ Finset.Ioc 0 (r - 2), min N (2 ^ (j + 1)) = 2 ^ (j + 1) := by
    intro j hj
    rw [Finset.mem_Ioc] at hj
    exact min_eq_right (le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hlo)
  have hsum' : ∑ j ∈ Finset.Ioc 0 (r - 2),
        ∑ n ∈ Finset.Ioc (2 ^ j) (min N (2 ^ (j + 1))), f n
      = ∑ j ∈ Finset.Ioc 0 (r - 2),
        ∑ n ∈ Finset.Ioc (2 ^ j) (2 ^ (j + 1)), f n := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hA j hj]
  have hB : min N (2 ^ (r - 1 + 1)) = N := by
    have hr : r - 1 + 1 = r := by omega
    rw [hr]
    exact min_eq_left (le_of_lt hhi)
  rw [hsum', hB]
  have hrr : r - 1 - 1 = r - 2 := by omega
  rw [hrr]
  ring

/-- Rewriting the weighted dyadic block exponent `N^{1-σ-1/(D(L/log N)²)}` at `N = 2^j`. -/
private lemma rpow_two_pow_eq_exp {j : ℕ} {σ L D : ℝ}
    (hD : 0 < D) (hL : 0 < L) (hj : 1 ≤ j) :
    (((2 ^ j : ℕ) : ℝ) ^ (1 - σ - 1 / (D * (L / Real.log (((2 ^ j : ℕ) : ℝ))) ^ 2)))
      = Real.exp ((1 - σ) * ((j : ℝ) * Real.log 2) -
          ((j : ℝ) * Real.log 2) ^ 3 / (D * L ^ 2)) := by
  have hcast : (((2 ^ j : ℕ) : ℝ)) = (2 : ℝ) ^ j := by push_cast; norm_num
  have hu_log : Real.log (((2 ^ j : ℕ) : ℝ)) = (j : ℝ) * Real.log 2 := by
    rw [hcast, Real.log_pow]
  have h2pos : (0 : ℝ) < (((2 ^ j : ℕ) : ℝ)) := by positivity
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hu_pos : 0 < (j : ℝ) * Real.log 2 := by positivity
  rw [Real.rpow_def_of_pos h2pos, hu_log]
  congr 1
  have hDne : D ≠ 0 := hD.ne'
  have hLne : L ≠ 0 := hL.ne'
  have hune : (j : ℝ) * Real.log 2 ≠ 0 := hu_pos.ne'
  field_simp
  ring

/-- Common dyadic sum bound for `∑_{n ≤ ⌊|Im s|⌋} n^{-s}` when `1 ≤ Re s ≤ 2`. -/
private lemma dyadic_sum_bound_strip
    {C_B D_B : ℝ} (hC_B : 0 < C_B) (hD_B : 0 < D_B)
    (hdyadic : ∀ N R : ℕ, 2 ≤ N → N < R → R ≤ 2 * N →
      ∀ s : ℂ, 0 < s.re → (N : ℝ) ≤ |s.im| →
        ‖∑ n ∈ Finset.Ioc N R, (n : ℂ) ^ (-s)‖ ≤
          C_B * (N : ℝ) ^ (1 - s.re - 1 / (D_B * (Real.log |s.im| / Real.log N) ^ 2)))
    {K : ℝ} (_hK : 0 < K)
    (hcubic : ∀ a L : ℝ, 1 ≤ L → 0 ≤ a → ∀ r : ℕ,
      (∑ j ∈ Finset.range r,
          Real.exp (a * ((j : ℝ) * Real.log 2) -
            ((j : ℝ) * Real.log 2) ^ 3 / (D_B * L ^ 2)))
        ≤ K * L ^ ((2 : ℝ) / 3) *
            Real.exp ((2 / 3) * Real.sqrt (D_B / 3) * a ^ ((3 : ℝ) / 2) * L))
    {s : ℂ} (hσ1 : 1 ≤ s.re) (_hσ2 : s.re ≤ 2) (ht : 3 ≤ |s.im|) :
    ‖∑ n ∈ Finset.Ioc 0 ⌊|s.im|⌋₊, (n : ℂ) ^ (-s)‖ ≤
      2 + C_B * K * (Real.log |s.im|) ^ ((2 : ℝ) / 3) := by
  set N : ℕ := ⌊|s.im|⌋₊ with hN_def
  set r : ℕ := Nat.log 2 N + 1 with hr_def
  set L : ℝ := Real.log |s.im| with hL_def
  have ht1 : 1 ≤ |s.im| := by linarith
  have htpos : 0 < |s.im| := by linarith
  have hN3 : 3 ≤ N := by
    rw [hN_def]
    exact Nat.le_floor ht
  have hN2 : 2 ≤ N := by omega
  have hNle : (N : ℝ) ≤ |s.im| := by
    rw [hN_def]
    exact Nat.floor_le (le_of_lt htpos)
  have hlo : 2 ^ (r - 1) ≤ N := by
    have h := Nat.pow_log_le_self 2 (by omega : N ≠ 0)
    have hr1 : r - 1 = Nat.log 2 N := by rw [hr_def]; omega
    rw [hr1]
    exact h
  have hhi : N < 2 ^ r := by
    have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N
    have hr' : r = Nat.log 2 N + 1 := hr_def
    rw [hr']
    exact h
  have hr2 : 2 ≤ r := by
    have hpos := Nat.log_pos (by norm_num : 1 < 2) hN2
    rw [hr_def]
    omega
  have hL1 : 1 ≤ L := by
    rw [hL_def]
    have he : Real.exp 1 ≤ |s.im| := by have := Real.exp_one_lt_d9; linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log |s.im| := Real.log_le_log (Real.exp_pos 1) he
  have hLpos : 0 < L := by linarith
  have hL_eq : Real.log |s.im| = L := hL_def.symm
  have hdecomp := sum_Ioc_dyadic_decomp' (fun n : ℕ => (n : ℂ) ^ (-s)) hN2 hlo hhi hr2
  rw [hdecomp]
  dsimp only
  push_cast
  have h12 : ‖(1 : ℂ) ^ (-s) + (2 : ℂ) ^ (-s)‖ ≤ 2 := by
    calc ‖(1 : ℂ) ^ (-s) + (2 : ℂ) ^ (-s)‖
        ≤ ‖(1 : ℂ) ^ (-s)‖ + ‖(2 : ℂ) ^ (-s)‖ := norm_add_le _ _
      _ ≤ 1 + 1 := by
          have h1 : ‖(1 : ℂ) ^ (-s)‖ = 1 := by simp [Complex.one_cpow]
          have h2 : ‖(2 : ℂ) ^ (-s)‖ ≤ 1 := by
            change ‖((2 : ℝ) : ℂ) ^ (-s)‖ ≤ 1
            rw [norm_ofReal_cpow' (by norm_num : (0 : ℝ) < 2)]
            simp only [Complex.neg_re]
            exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num : (1 : ℝ) ≤ 2)
              (by linarith)
          linarith
      _ = 2 := by norm_num
  have hblock : ∀ j ∈ Finset.Ioc 0 (r - 1),
      ‖∑ n ∈ Finset.Ioc (2 ^ j) (min N (2 ^ (j + 1))), (n : ℂ) ^ (-s)‖
        ≤ C_B * Real.exp ((0 : ℝ) * ((j : ℝ) * Real.log 2) -
            ((j : ℝ) * Real.log 2) ^ 3 / (D_B * L ^ 2)) := by
    intro j hj
    rw [Finset.mem_Ioc] at hj
    obtain ⟨hj1, hjr⟩ := hj
    have hpow2 : 2 ≤ 2 ^ j := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hNj_le_N : 2 ^ j ≤ N :=
      le_trans (Nat.pow_le_pow_right (by norm_num) (by omega : j ≤ r - 1)) hlo
    have hle_t : ((2 ^ j : ℕ) : ℝ) ≤ |s.im| := by
      have h1 : ((2 ^ j : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNj_le_N
      exact le_trans h1 hNle
    have hNj_le_R : 2 ^ j ≤ min N (2 ^ (j + 1)) :=
      le_min hNj_le_N (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j))
    have hR_le : min N (2 ^ (j + 1)) ≤ 2 * 2 ^ j := by
      calc min N (2 ^ (j + 1)) ≤ 2 ^ (j + 1) := min_le_right _ _
        _ = 2 * 2 ^ j := by rw [pow_succ]; ring
    by_cases hlt : 2 ^ j < min N (2 ^ (j + 1))
    · have hd := hdyadic (2 ^ j) (min N (2 ^ (j + 1))) hpow2 hlt hR_le s
        (by linarith) hle_t
      have hrewrite : (((2 ^ j : ℕ) : ℝ) ^
          (1 - s.re - 1 / (D_B * (Real.log |s.im| / Real.log ((2 ^ j : ℕ) : ℝ)) ^ 2)))
          = Real.exp ((1 - s.re) * ((j : ℝ) * Real.log 2) -
              ((j : ℝ) * Real.log 2) ^ 3 / (D_B * L ^ 2)) := by
        rw [← hL_eq]
        exact rpow_two_pow_eq_exp hD_B hLpos hj1
      rw [hrewrite] at hd
      refine le_trans hd (mul_le_mul_of_nonneg_left ?_ hC_B.le)
      apply Real.exp_le_exp.mpr
      have hu_nn : 0 ≤ (j : ℝ) * Real.log 2 := by
        have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        positivity
      have hmul : (1 - s.re) * ((j : ℝ) * Real.log 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hu_nn
      linarith
    · have hle' : min N (2 ^ (j + 1)) ≤ 2 ^ j := le_of_not_gt hlt
      have hRj : min N (2 ^ (j + 1)) = 2 ^ j := le_antisymm hle' hNj_le_R
      have hempty : Finset.Ioc (2 ^ j) (min N (2 ^ (j + 1))) = ∅ := by
        rw [hRj]; exact Finset.Ioc_self _
      rw [hempty, Finset.sum_empty, norm_zero]
      exact mul_nonneg hC_B.le (Real.exp_pos _).le
  have hsum_le : ‖∑ j ∈ Finset.Ioc 0 (r - 1),
      ∑ n ∈ Finset.Ioc (2 ^ j) (min N (2 ^ (j + 1))), (n : ℂ) ^ (-s)‖
      ≤ C_B * K * L ^ ((2 : ℝ) / 3) := by
    have h2 : ∑ j ∈ Finset.Ioc 0 (r - 1),
          ‖∑ n ∈ Finset.Ioc (2 ^ j) (min N (2 ^ (j + 1))), (n : ℂ) ^ (-s)‖
        ≤ C_B * ∑ j ∈ Finset.Ioc 0 (r - 1),
          Real.exp ((0 : ℝ) * ((j : ℝ) * Real.log 2) -
            ((j : ℝ) * Real.log 2) ^ 3 / (D_B * L ^ 2)) := by
      calc ∑ j ∈ Finset.Ioc 0 (r - 1),
            ‖∑ n ∈ Finset.Ioc (2 ^ j) (min N (2 ^ (j + 1))), (n : ℂ) ^ (-s)‖
          ≤ ∑ j ∈ Finset.Ioc 0 (r - 1),
              C_B * Real.exp ((0 : ℝ) * ((j : ℝ) * Real.log 2) -
                ((j : ℝ) * Real.log 2) ^ 3 / (D_B * L ^ 2)) := Finset.sum_le_sum hblock
        _ = C_B * ∑ j ∈ Finset.Ioc 0 (r - 1),
              Real.exp ((0 : ℝ) * ((j : ℝ) * Real.log 2) -
                ((j : ℝ) * Real.log 2) ^ 3 / (D_B * L ^ 2)) := by
            rw [Finset.mul_sum]
    have hsubset : Finset.Ioc 0 (r - 1) ⊆ Finset.range r := by
      intro j hj
      rw [Finset.mem_Ioc] at hj
      rw [Finset.mem_range]
      omega
    have h3 : ∑ j ∈ Finset.Ioc 0 (r - 1),
          Real.exp ((0 : ℝ) * ((j : ℝ) * Real.log 2) -
            ((j : ℝ) * Real.log 2) ^ 3 / (D_B * L ^ 2))
        ≤ ∑ j ∈ Finset.range r,
          Real.exp ((0 : ℝ) * ((j : ℝ) * Real.log 2) -
            ((j : ℝ) * Real.log 2) ^ 3 / (D_B * L ^ 2)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun j _ _ => (Real.exp_pos _).le)
    have hcub := hcubic 0 L hL1 le_rfl r
    have hexp0 : Real.exp ((2 / 3) * Real.sqrt (D_B / 3) * (0 : ℝ) ^ ((3 : ℝ) / 2) * L) = 1 := by
      have h0 : (2 / 3) * Real.sqrt (D_B / 3) * (0 : ℝ) ^ ((3 : ℝ) / 2) * L = 0 := by
        rw [Real.zero_rpow (by norm_num)]
        ring
      rw [h0, Real.exp_zero]
    rw [hexp0, mul_one] at hcub
    calc ‖∑ j ∈ Finset.Ioc 0 (r - 1),
          ∑ n ∈ Finset.Ioc (2 ^ j) (min N (2 ^ (j + 1))), (n : ℂ) ^ (-s)‖
        ≤ ∑ j ∈ Finset.Ioc 0 (r - 1),
            ‖∑ n ∈ Finset.Ioc (2 ^ j) (min N (2 ^ (j + 1))), (n : ℂ) ^ (-s)‖ :=
          norm_sum_le _ _
      _ ≤ C_B * ∑ j ∈ Finset.Ioc 0 (r - 1),
            Real.exp ((0 : ℝ) * ((j : ℝ) * Real.log 2) -
              ((j : ℝ) * Real.log 2) ^ 3 / (D_B * L ^ 2)) := h2
      _ ≤ C_B * ∑ j ∈ Finset.range r,
            Real.exp ((0 : ℝ) * ((j : ℝ) * Real.log 2) -
              ((j : ℝ) * Real.log 2) ^ 3 / (D_B * L ^ 2)) :=
          mul_le_mul_of_nonneg_left h3 hC_B.le
      _ ≤ C_B * (K * L ^ ((2 : ℝ) / 3)) := mul_le_mul_of_nonneg_left hcub hC_B.le
      _ = C_B * K * L ^ ((2 : ℝ) / 3) := by ring
  calc ‖(1 : ℂ) ^ (-s) + (2 : ℂ) ^ (-s) +
        ∑ j ∈ Finset.Ioc 0 (r - 1),
          ∑ n ∈ Finset.Ioc (2 ^ j) (min N (2 ^ (j + 1))), (n : ℂ) ^ (-s)‖
      ≤ ‖(1 : ℂ) ^ (-s) + (2 : ℂ) ^ (-s)‖ +
        ‖∑ j ∈ Finset.Ioc 0 (r - 1),
          ∑ n ∈ Finset.Ioc (2 ^ j) (min N (2 ^ (j + 1))), (n : ℂ) ^ (-s)‖ := norm_add_le _ _
    _ ≤ 2 + C_B * K * L ^ ((2 : ℝ) / 3) := add_le_add h12 hsum_le

/-- The elementary tail estimate `∑_{n ≥ 1} n^{-2} ≤ 2`. -/
private lemma tsum_nat_add_one_rpow_neg_two_le_two :
    (∑' n : ℕ, (((n : ℝ) + 1) ^ (-(2 : ℝ)))) ≤ 2 := by
  let a : ℕ → ℝ := fun n => ((n : ℝ) + 1) ^ (-(2 : ℝ))
  have ha_summ : Summable a := by
    have h1 := (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)).comp_injective
      Nat.succ_injective
    refine h1.congr fun n => ?_
    simp only [Function.comp_apply]
    have hcast : ((n.succ : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    show (((n : ℝ) + 1) ^ (2 : ℝ))⁻¹ = a n
    simp only [a]
    exact (Real.rpow_neg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1) (2 : ℝ)).symm
  have hzero : a 0 = 1 := by
    simp only [a, Nat.cast_zero, zero_add]
    rw [Real.one_rpow]
  have hshift_summ : Summable (fun n => a (n + 1)) := (summable_nat_add_iff 1).mpr ha_summ
  have hsplit : ∑' n : ℕ, a n = 1 + ∑' n : ℕ, a (n + 1) := by
    have h := _root_.sum_add_tsum_nat_add 1 ha_summ
    simp only [Finset.sum_range_one] at h
    rw [← h, hzero]
  have hstep : ∀ n : ℕ, a (n + 1) ≤ 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) := by
    intro n
    have hpos1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hpos2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hprod : (0 : ℝ) < ((n : ℝ) + 1) * ((n : ℝ) + 2) := by positivity
    have hval : a (n + 1) = (((n : ℝ) + 2) ^ (2 : ℝ))⁻¹ := by
      simp only [a]
      push_cast
      rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]
      exact Real.rpow_neg hpos2.le (2 : ℝ)
    have hdiff : 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)
        = 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
      field_simp
      ring
    have hpos2sq : (0 : ℝ) < ((n : ℝ) + 2) ^ 2 := by positivity
    rw [hval, hdiff, Real.rpow_two, ← one_div, one_div_le_one_div hpos2sq hprod]
    nlinarith
  have hpartial : ∀ M : ℕ,
      ∑ n ∈ Finset.range M, (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2))
        = 1 - 1 / ((M : ℝ) + 1) := by
    intro M
    induction M with
    | zero => norm_num
    | succ M ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        field_simp
        ring
  have hnonneg : ∀ n : ℕ, 0 ≤ 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) := by
    intro n
    have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hle : (n : ℝ) + 1 ≤ (n : ℝ) + 2 := by norm_num
    have hle2 : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) :=
      (one_div_le_one_div h2 h1).mpr hle
    linarith
  have htend : Tendsto (fun M : ℕ =>
      ∑ n ∈ Finset.range M, (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2))) atTop (𝓝 1) := by
    simp_rw [hpartial]
    have hcast : Tendsto (fun M : ℕ => ((M : ℝ) + 1)) atTop atTop := by
      refine tendsto_atTop_atTop.mpr fun b => ?_
      obtain ⟨M₀, hM₀⟩ := exists_nat_gt b
      refine ⟨M₀, fun M hM => ?_⟩
      have : (M₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      linarith
    have h0 : Tendsto (fun M : ℕ => (1 : ℝ) / ((M : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hcast
    simpa using tendsto_const_nhds.sub h0
  have hg_hasSum : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) 1 :=
    (hasSum_iff_tendsto_nat_of_nonneg hnonneg 1).mpr htend
  have htail_le : ∑' n : ℕ, a (n + 1) ≤
      ∑' n : ℕ, (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) :=
    tsum_le_tsum hstep hshift_summ hg_hasSum.summable
  rw [hg_hasSum.tsum_eq] at htail_le
  rw [hsplit]
  linarith

/-- The logarithmic strip bound `|ζ(σ + it)| ≤ A (log t)^{2/3}` for `σ ≥ 1`, `t ≥ 3`. -/
theorem vk_zeta_strip_log : VKZetaStripLogStatement := by
  obtain ⟨C_A, hC_A, htrunc⟩ := zeta_trunc_bound
  obtain ⟨C_B, D_B, hC_B, hD_B, hdyadic⟩ := dyadic_weighted_block
  obtain ⟨K, hK, hcubic⟩ := cubic_exp_sum D_B hD_B
  refine ⟨2 * C_A + 2 + C_B * K + 2, by positivity, ?_⟩
  intro s hσ1 ht
  have ht1 : 1 ≤ |s.im| := by linarith
  have hL1 : 1 ≤ Real.log |s.im| := by
    have he : Real.exp 1 ≤ |s.im| := by have := Real.exp_one_lt_d9; linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log |s.im| := Real.log_le_log (Real.exp_pos 1) he
  have hL23 : 1 ≤ (Real.log |s.im|) ^ ((2 : ℝ) / 3) :=
    Real.one_le_rpow hL1 (by norm_num)
  rcases le_or_gt s.re 2 with hσ2 | hσlt
  · -- `1 ≤ σ ≤ 2`
    have htr := htrunc s (by linarith) hσ2 ht
    have hpow_le : |s.im| ^ (1 - s.re) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos ht1 (by linarith)
    have htr' : ‖riemannZeta s - ∑ n ∈ Finset.Ioc 0 ⌊|s.im|⌋₊, (n : ℂ) ^ (-s)‖ ≤
        2 * C_A := by
      have hle : C_A * (|s.im| ^ (1 - s.re) + 1) ≤ C_A * (1 + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hC_A.le
      linarith
    have hpart := dyadic_sum_bound_strip hC_B hD_B hdyadic hK hcubic (s := s) hσ1 hσ2 ht
    have htri : ‖riemannZeta s‖ ≤
        2 * C_A + (2 + C_B * K * (Real.log |s.im|) ^ ((2 : ℝ) / 3)) := by
      calc ‖riemannZeta s‖
          = ‖(riemannZeta s - ∑ n ∈ Finset.Ioc 0 ⌊|s.im|⌋₊, (n : ℂ) ^ (-s)) +
              ∑ n ∈ Finset.Ioc 0 ⌊|s.im|⌋₊, (n : ℂ) ^ (-s)‖ := by rw [sub_add_cancel]
        _ ≤ ‖riemannZeta s - ∑ n ∈ Finset.Ioc 0 ⌊|s.im|⌋₊, (n : ℂ) ^ (-s)‖ +
              ‖∑ n ∈ Finset.Ioc 0 ⌊|s.im|⌋₊, (n : ℂ) ^ (-s)‖ := norm_add_le _ _
        _ ≤ 2 * C_A + (2 + C_B * K * (Real.log |s.im|) ^ ((2 : ℝ) / 3)) :=
            add_le_add htr' hpart
    have hexpand : (2 * C_A + 2 + C_B * K + 2) * (Real.log |s.im|) ^ ((2 : ℝ) / 3)
        = (2 * C_A) * (Real.log |s.im|) ^ ((2 : ℝ) / 3)
          + 2 * (Real.log |s.im|) ^ ((2 : ℝ) / 3)
          + C_B * K * (Real.log |s.im|) ^ ((2 : ℝ) / 3)
          + 2 * (Real.log |s.im|) ^ ((2 : ℝ) / 3) := by ring
    have h1 : 2 * C_A ≤ (2 * C_A) * (Real.log |s.im|) ^ ((2 : ℝ) / 3) :=
      le_mul_of_one_le_right (by positivity) hL23
    have h2 : (2 : ℝ) ≤ 2 * (Real.log |s.im|) ^ ((2 : ℝ) / 3) := by linarith
    have h3 : (0 : ℝ) ≤ 2 * (Real.log |s.im|) ^ ((2 : ℝ) / 3) := by positivity
    rw [hexpand]
    linarith
  · -- `2 < σ`: compare with the Dirichlet series at `σ = 2`
    have hσpos : 0 < s.re := by linarith
    have hs1 : 1 < s.re := by linarith
    have hsum := zeta_eq_tsum_one_div_nat_add_one_cpow (s := s) hs1
    have hterm_norm : ∀ n : ℕ,
        ‖(1 : ℂ) / ((n : ℂ) + 1) ^ s‖ = (((n : ℝ) + 1) ^ (-s.re)) := by
      intro n
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hcast : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [norm_div, norm_one, hcast, norm_ofReal_cpow' hpos, one_div]
      exact (Real.rpow_neg hpos.le s.re).symm
    have hbound : ∀ n : ℕ, (((n : ℝ) + 1) ^ (-s.re)) ≤ (((n : ℝ) + 1) ^ (-(2 : ℝ))) := by
      intro n
      have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
    have hcmp_summ : Summable (fun n : ℕ => (((n : ℝ) + 1) ^ (-(2 : ℝ)))) := by
      have h1 := (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)).comp_injective
        Nat.succ_injective
      refine h1.congr fun n => ?_
      simp only [Function.comp_apply]
      have hcast : ((n.succ : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      exact (Real.rpow_neg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1) (2 : ℝ)).symm
    have hsumm_norm : Summable (fun n : ℕ => ‖(1 : ℂ) / ((n : ℂ) + 1) ^ s‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hcmp_summ
      rw [hterm_norm]
      exact hbound n
    have hsumm_lhs : Summable (fun n : ℕ => (((n : ℝ) + 1) ^ (-s.re))) :=
      hsumm_norm.congr fun n => hterm_norm n
    have hnorm_le : ‖riemannZeta s‖ ≤ ∑' n : ℕ, (((n : ℝ) + 1) ^ (-s.re)) := by
      rw [hsum]
      calc ‖∑' n : ℕ, (1 : ℂ) / ((n : ℂ) + 1) ^ s‖
          ≤ ∑' n : ℕ, ‖(1 : ℂ) / ((n : ℂ) + 1) ^ s‖ :=
            norm_tsum_le_tsum_norm hsumm_norm
        _ = ∑' n : ℕ, (((n : ℝ) + 1) ^ (-s.re)) := by simp_rw [hterm_norm]
    have hle2 : ∑' n : ℕ, (((n : ℝ) + 1) ^ (-s.re)) ≤ 2 := by
      have hle := tsum_le_tsum hbound hsumm_lhs hcmp_summ
      exact le_trans hle tsum_nat_add_one_rpow_neg_two_le_two
    have h2le : (2 : ℝ) ≤ 2 * (Real.log |s.im|) ^ ((2 : ℝ) / 3) := by linarith
    have hAle : (2 : ℝ) ≤ 2 * C_A + 2 + C_B * K + 2 := by
      have := hC_A.le; have := hC_B.le; have := hK.le
      nlinarith
    calc ‖riemannZeta s‖ ≤ 2 := le_trans hnorm_le hle2
      _ = 2 * 1 := by ring
      _ ≤ (2 * C_A + 2 + C_B * K + 2) * (Real.log |s.im|) ^ ((2 : ℝ) / 3) :=
          mul_le_mul hAle hL23 (by norm_num) (by positivity)

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
