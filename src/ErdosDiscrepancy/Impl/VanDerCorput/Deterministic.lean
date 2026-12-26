import Mathlib
import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Impl.VanDerCorput.Harmonic
import ErdosDiscrepancy.Impl.VanDerCorput.Basic
import ErdosDiscrepancy.Impl.VanDerCorput.Extraction

/-!
# Remark 3.1: deterministic multiplicative van der Corput argument

From Theorem 1.9 (`LogAveragedElliottStatement`) we derive the deterministic
unit-modulus multiplicative version of Proposition 1.10 (Remark 3.1 of Tao).
-/

namespace ErdosDiscrepancy.Impl.VanDerCorput

open scoped BigOperators
open ErdosDiscrepancy.Specs.Statements

theorem mult_van_der_corput_of_elliott
    (hE : LogAveragedElliottStatement) :
    MultiplicativeVanDerCorputStatement := by
  intro C hC
  set K : ℝ := 8 * C ^ 2 with hKdef
  have hKpos : 0 < K := by rw [hKdef]; positivity
  obtain ⟨H, hHgt⟩ := exists_nat_gt (max (16 * K) 2)
  have hH16 : 16 * K < (H : ℝ) := lt_of_le_of_lt (le_max_left _ _) hHgt
  have hH2r : (2 : ℝ) < (H : ℝ) := lt_of_le_of_lt (le_max_right _ _) hHgt
  have hH2 : 2 ≤ H := by
    have : (2 : ℕ) < H := by exact_mod_cast hH2r
    omega
  have hHpos : (0 : ℝ) < (H : ℝ) := by
    have : (0 : ℕ) < H := by omega
    exact_mod_cast this
  let ε' : ℝ := 1 / (32 * (H : ℝ))
  have hε'pos : 0 < ε' := by positivity
  -- Uniform Elliott constant over all distinct pairs `1 ≤ h₁, h₂ ≤ H`.
  have hExist : ∀ p : ℕ × ℕ, p.1 ≠ p.2 →
      ∃ A : ℝ, 1 < A ∧
        ∀ (x w : ℝ), A ≤ w → w ≤ x →
        ∀ (g₁ g₂ : ℕ → ℂ), IsMultiplicative g₁ → IsMultiplicative g₂ →
        (∀ n : ℕ, 1 ≤ n → ‖g₁ n‖ ≤ 1) → (∀ n : ℕ, 1 ≤ n → ‖g₂ n‖ ≤ 1) →
        (∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ A →
          ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ A * x →
            A ≤ pretentiousDist g₁ χ t x) →
        ‖∑ n ∈ Finset.Ioc ⌊x / w⌋₊ ⌊x⌋₊,
            evalPos g₁ ((1 : ℤ) * (n : ℤ) + (p.1 : ℤ)) *
            evalPos g₂ ((1 : ℤ) * (n : ℤ) + (p.2 : ℤ)) / (n : ℂ)‖ ≤
          ε' * Real.log w := by
    intro p hp
    have hlin : (1 : ℤ) * (p.2 : ℤ) - (1 : ℤ) * (p.1 : ℤ) ≠ 0 := by
      simp only [one_mul]
      intro hz
      apply hp
      omega
    exact hE 1 1 (by norm_num) (by norm_num) (p.1 : ℤ) (p.2 : ℤ) hlin ε' hε'pos
  let Aell : ℕ × ℕ → ℝ := fun p =>
    if h : p.1 ≠ p.2 then Classical.choose (hExist p h) else 1
  have hAell_spec : ∀ p : ℕ × ℕ, ∀ (hp : p.1 ≠ p.2),
      1 < Aell p ∧
        ∀ (x w : ℝ), Aell p ≤ w → w ≤ x →
        ∀ (g₁ g₂ : ℕ → ℂ), IsMultiplicative g₁ → IsMultiplicative g₂ →
        (∀ n : ℕ, 1 ≤ n → ‖g₁ n‖ ≤ 1) → (∀ n : ℕ, 1 ≤ n → ‖g₂ n‖ ≤ 1) →
        (∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ Aell p →
          ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ Aell p * x →
            Aell p ≤ pretentiousDist g₁ χ t x) →
        ‖∑ n ∈ Finset.Ioc ⌊x / w⌋₊ ⌊x⌋₊,
            evalPos g₁ ((1 : ℤ) * (n : ℤ) + (p.1 : ℤ)) *
            evalPos g₂ ((1 : ℤ) * (n : ℤ) + (p.2 : ℤ)) / (n : ℂ)‖ ≤
          ε' * Real.log w := by
    intro p hp
    simp only [Aell, dif_pos hp]
    exact Classical.choose_spec (hExist p hp)
  -- Set of distinct pairs and the final uniform constant.
  let P : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 H ×ˢ Finset.Icc 1 H).filter (fun p => p.1 ≠ p.2)
  have hPne : P.Nonempty := by
    refine ⟨(1, 2), ?_⟩
    simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    constructor
    · constructor <;> omega
    · norm_num
  set A : ℝ := max 1 (P.sup' hPne Aell) with hAdef
  have hA1 : 1 ≤ A := le_max_left _ _
  have hAell_le : ∀ p ∈ P, Aell p ≤ A := by
    intro p hp
    exact le_trans (Finset.le_sup' (f := Aell) hp) (le_max_right _ _)
  set X₀ : ℝ := max (max (Real.exp 4) (A ^ 2)) 1 with hX₀def
  have hX₀1 : 1 ≤ X₀ := le_max_right _ _
  refine ⟨A, X₀, hA1, hX₀1, ?_⟩
  intro g hg hgunit hgbound X hX
  have hXexp : Real.exp 4 ≤ X :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hXA2 : A ^ 2 ≤ X :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hXpos : 0 < X := lt_of_lt_of_le (Real.exp_pos 4) hXexp
  have hX1 : (1 : ℝ) ≤ X := by
    have : (1 : ℝ) < Real.exp 4 := (Real.one_lt_exp_iff).mpr (by norm_num)
    linarith
  have hlog4 : (4 : ℝ) ≤ Real.log X := by
    have h := Real.log_le_log (Real.exp_pos 4) hXexp
    rwa [Real.log_exp] at h
  have hAnonneg : 0 ≤ A := by linarith
  have hAsqrt : A ≤ Real.sqrt X := (Real.le_sqrt hAnonneg hXpos.le).mpr hXA2
  have hsqrt_le : Real.sqrt X ≤ X := by
    have hsq : (Real.sqrt X) ^ 2 = X := Real.sq_sqrt hXpos.le
    have hle1 : (1 : ℝ) ≤ Real.sqrt X := Real.one_le_sqrt.mpr hX1
    nlinarith [sq_nonneg (Real.sqrt X - 1)]
  -- The summation range and test function.
  let I : Finset ℕ := Finset.Ioc ⌊Real.sqrt X⌋₊ ⌊X⌋₊
  have hI : ∀ n ∈ I, 1 ≤ n := by
    intro n hn
    simp only [I, Finset.mem_Ioc] at hn
    have : (0 : ℕ) ≤ ⌊Real.sqrt X⌋₊ := Nat.zero_le _
    omega
  let z : ℕ → ℕ → ℂ := fun n h => g (n + h)
  have hz : ∀ n ∈ I, ∀ h ∈ Finset.Icc 1 H, ‖z n h‖ = 1 := by
    intro n hn h hh
    simp only [I, Finset.mem_Ioc] at hn
    simp only [Finset.mem_Icc] at hh
    have hn1 : 1 ≤ n := by
      have : (0 : ℕ) ≤ ⌊Real.sqrt X⌋₊ := Nat.zero_le _
      omega
    simp only [z]
    exact hgunit (n + h) (by omega)
  have hTge : (1 / 4 : ℝ) * Real.log X ≤
      ∑ n ∈ I, (1 : ℝ) / (n : ℝ) := harmonic_Ioc_sqrt_ge X hXexp
  have hTle : ∑ n ∈ I, (1 : ℝ) / (n : ℝ) ≤ 2 * Real.log X :=
    harmonic_Ioc_sqrt_le X hXexp
  -- Pointwise bound on the block sums.
  have hznorm : ∀ n ∈ I, ‖∑ h ∈ Finset.Icc 1 H, z n h‖ ≤ 2 * C := by
    intro n hn
    have hn1 : 1 ≤ n := hI n hn
    have hshift : ∑ h ∈ Finset.Icc 1 H, z n h =
        ∑ j ∈ Finset.Ioc n (n + H), g j := by
      calc ∑ h ∈ Finset.Icc 1 H, z n h
          = ∑ j ∈ Finset.Icc (n + 1) (n + H), g j := by
              exact (sum_Icc_shift n H g).symm
        _ = ∑ j ∈ Finset.Ioc n (n + H), g j := by rw [Icc_succ_eq_Ioc]
    have hdiff : ∑ j ∈ Finset.Ioc n (n + H), g j =
        (∑ j ∈ Finset.Icc 1 (n + H), g j) - (∑ j ∈ Finset.Icc 1 n, g j) := by
      have hsp := sum_Icc_eq_sum_Icc_add_Ioc n H g
      rw [hsp]
      ring
    rw [hshift, hdiff]
    have hb1 : ‖∑ j ∈ Finset.Icc 1 (n + H), g j‖ ≤ C := hgbound (n + H) (by omega)
    have hb2 : ‖∑ j ∈ Finset.Icc 1 n, g j‖ ≤ C := hgbound n hn1
    have htri := norm_sub_le (∑ j ∈ Finset.Icc 1 (n + H), g j)
      (∑ j ∈ Finset.Icc 1 n, g j)
    linarith
  have hznorm_sq : ∀ n ∈ I,
      ‖∑ h ∈ Finset.Icc 1 H, z n h‖ ^ 2 ≤ 4 * C ^ 2 := by
    intro n hn
    have h := hznorm n hn
    have hnn := norm_nonneg (∑ h ∈ Finset.Icc 1 H, z n h)
    nlinarith [hC]
  have hSbound :
      (∑ n ∈ I, (1 / (n : ℝ)) * ‖∑ h ∈ Finset.Icc 1 H, z n h‖ ^ 2) ≤
        K * Real.log X := by
    have hsum : (∑ n ∈ I, (1 / (n : ℝ)) * ‖∑ h ∈ Finset.Icc 1 H, z n h‖ ^ 2) ≤
        ∑ n ∈ I, (1 / (n : ℝ)) * (4 * C ^ 2) := by
      refine Finset.sum_le_sum ?_
      intro n hn
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hI n hn
      exact mul_le_mul_of_nonneg_left (hznorm_sq n hn) (by positivity)
    have hconst : ∑ n ∈ I, (1 / (n : ℝ)) * (4 * C ^ 2) =
        (4 * C ^ 2) * ∑ n ∈ I, (1 : ℝ) / (n : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun n _ => by ring)
    calc (∑ n ∈ I, (1 / (n : ℝ)) * ‖∑ h ∈ Finset.Icc 1 H, z n h‖ ^ 2)
        ≤ ∑ n ∈ I, (1 / (n : ℝ)) * (4 * C ^ 2) := hsum
      _ = (4 * C ^ 2) * ∑ n ∈ I, (1 : ℝ) / (n : ℝ) := hconst
      _ ≤ (4 * C ^ 2) * (2 * Real.log X) := by
          have h4 : (0 : ℝ) ≤ 4 * C ^ 2 := by positivity
          exact mul_le_mul_of_nonneg_left hTle h4
      _ = K * Real.log X := by rw [hKdef]; ring
  have hKL : 16 * K ≤ (H : ℝ) := le_of_lt hH16
  obtain ⟨h1, hh1, h2, hh2, hne, hcorr⟩ :=
    exists_pair_correlation_ge I hI H hH2 z hz (K := K) (L := Real.log X)
      (by linarith) hTge hSbound hKL
  -- Apply Elliott's theorem in contrapositive form for this pair.
  have hmemP : (h1, h2) ∈ P := by
    simp only [P, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hh1, hh2⟩, hne⟩
  set Ap : ℝ := Aell (h1, h2) with hApdef
  have hAp_gt : 1 < Ap := (hAell_spec (h1, h2) hne).1
  have hAp_le_A : Ap ≤ A := by
    rw [hApdef]
    exact hAell_le (h1, h2) hmemP
  have hAp_sqrt : Ap ≤ Real.sqrt X := le_trans hAp_le_A hAsqrt
  have hAp_spec := (hAell_spec (h1, h2) hne).2
  have hh1le : 1 ≤ h1 := (Finset.mem_Icc.mp hh1).1
  have hh2le : 1 ≤ h2 := (Finset.mem_Icc.mp hh2).1
  -- The correlation sum is an Elliott correlation sum.
  have hsum_eq :
      (∑ n ∈ Finset.Ioc ⌊X / Real.sqrt X⌋₊ ⌊X⌋₊,
          evalPos g ((1 : ℤ) * (n : ℤ) + (h1 : ℤ)) *
          evalPos (fun k => starRingEnd ℂ (g k)) ((1 : ℤ) * (n : ℤ) + (h2 : ℤ)) /
            (n : ℂ)) =
        ∑ n ∈ I, z n h1 * starRingEnd ℂ (z n h2) / (n : ℂ) := by
    have hdiv : X / Real.sqrt X = Real.sqrt X := Real.div_sqrt
    rw [hdiv]
    refine Finset.sum_congr rfl ?_
    intro n hn
    have hn1 : 1 ≤ n := hI n hn
    have harg1 : (1 : ℤ) * (n : ℤ) + (h1 : ℤ) = ((n + h1 : ℕ) : ℤ) := by
      push_cast; ring
    have harg2 : (1 : ℤ) * (n : ℤ) + (h2 : ℤ) = ((n + h2 : ℕ) : ℤ) := by
      push_cast; ring
    rw [harg1, harg2, evalPos_natCast g (by omega),
      evalPos_natCast (fun k => starRingEnd ℂ (g k)) (by omega)]
  -- Contradiction if `g` satisfies the non-pretentiousness hypothesis.
  have hnonpre_fail :
      ¬ (∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ Ap →
          ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ Ap * X →
            Ap ≤ pretentiousDist g χ t X) := by
    intro hnpre
    have hg2 : IsMultiplicative (fun k => starRingEnd ℂ (g k)) :=
      ErdosDiscrepancy.Impl.VanDerCorput.IsMultiplicative.conj hg
    have hg1b : ∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ 1 := by
      intro n hn
      rw [hgunit n hn]
    have hg2b : ∀ n : ℕ, 1 ≤ n → ‖starRingEnd ℂ (g n)‖ ≤ 1 := by
      intro n hn
      rw [RCLike.norm_conj, hgunit n hn]
    have hupper := hAp_spec X (Real.sqrt X) hAp_sqrt hsqrt_le
      g (fun k => starRingEnd ℂ (g k)) hg hg2 hg1b hg2b hnpre
    rw [hsum_eq] at hupper
    have hrhs : ε' * Real.log (Real.sqrt X) = Real.log X / (64 * (H : ℝ)) := by
      rw [Real.log_sqrt hXpos.le]
      simp only [ε']
      ring_nf
    rw [hrhs] at hupper
    have hHne : (H : ℝ) ≠ 0 := hHpos.ne'
    have hlt : Real.log X / (64 * (H : ℝ)) < Real.log X / (8 * (H : ℝ)) := by
      apply div_lt_div_of_pos_left (by linarith) (by positivity)
      <;> linarith
    linarith
  -- Negate the non-pretentiousness hypothesis.
  push_neg at hnonpre_fail
  obtain ⟨q, hq, hqle, χ, t, htle, hlt⟩ := hnonpre_fail
  refine ⟨q, hq, χ, t, ?_, ?_, ?_⟩
  · linarith
  · have hmul : Ap * X ≤ A * X := mul_le_mul_of_nonneg_right hAp_le_A hXpos.le
    linarith
  · linarith

end ErdosDiscrepancy.Impl.VanDerCorput
