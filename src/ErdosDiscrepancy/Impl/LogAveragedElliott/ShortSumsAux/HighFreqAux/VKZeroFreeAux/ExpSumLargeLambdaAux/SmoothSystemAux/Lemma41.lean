import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.Lemma41Statement
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.Lemma41Aux.SmallVar
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.Lemma41Aux.CaseS3
import ErdosDiscrepancy.Impl.S4CaseAux.Defs
import ErdosDiscrepancy.Impl.S4CaseAux.DivisorExtraction
import ErdosDiscrepancy.Impl.S4CaseAux.ZRDBound
import ErdosDiscrepancy.Impl.S4CaseAux.ModularCount
import ErdosDiscrepancy.Impl.S4CaseAux.HolderBound

noncomputable section

open scoped BigOperators Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-! # Ford Lemma 4.1: final assembly of the S3 and S4 cases

This is the sink module of card `M02D6C2A1CBD`.  It proves
`VKLemma41Statement` from the completed S3 and small-variation modules, together
with a self-contained assembly of the S4 case from the completed
`S4CaseAux` components (`Defs`, `DivisorExtraction`, `ZRDBound`, `ModularCount`,
`HolderBound`).  (Using a private S4 assembly here avoids coupling this file to
the still-running root card `M02D6C2A1CBD_S4ASSEMBLY`.)
-/

private theorem vk_lemma41_case_s4_self : VKLemma41CaseS4Statement := by
  intro k h t s r η P R hyp hlt hS0
  -- Basic facts
  have hbasic := vk_lemma41_s4_basic k h t s r η P R hyp
  obtain ⟨ht1, hs2, hr1, hP1, hR1, hη, hQ1, hQr, hksqrt, h1mem, hCposN, hCle⟩ := hbasic
  have hP0 : 0 < P := by linarith
  have hR0 : 0 < R := by linarith
  have hQ0 : 0 < VKS4Q r P := by linarith
  have hQnonneg : 0 ≤ VKS4Q r P := hQ0.le
  have hQRnonneg : 0 ≤ VKS4Q r P * R := mul_nonneg hQnonneg hR0.le
  have hst : t < s := Nat.lt_of_succ_le hyp.2.2.2.1
  have hstR : (t : ℝ) < (s : ℝ) := by exact_mod_cast hst
  set d : ℝ := 2 * (s : ℝ) - 2 * (t : ℝ) with hd_def
  have hd_pos : 0 < d := by rw [hd_def]; linarith
  have hd_nonneg : 0 ≤ d := hd_pos.le
  have hd_ne : d ≠ 0 := hd_pos.ne'
  set C : ℝ := ((VKSmoothSet P R).card : ℝ) with hC_def
  have hCpos : 0 < C := by
    rw [hC_def]
    exact_mod_cast hCposN
  have hCnonneg : 0 ≤ C := hCpos.le
  set H : ℝ := (k : ℝ) ^ (2 * (t : ℝ) * (1 / ((r : ℝ) * η) + 1)) with hH_def
  have hHnonneg : 0 ≤ H := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hhr : (h : ℝ) ≤ (r : ℝ) := by exact_mod_cast hyp.2.2.2.2.1
  set Aexp : ℝ := ((r : ℝ) - (h : ℝ)) * ((r : ℝ) - (h : ℝ) + 1) / 2 with hAexp_def
  have hAnonneg : 0 ≤ Aexp := by
    rw [hAexp_def]
    have h1 : 0 ≤ (r : ℝ) - (h : ℝ) := by linarith
    positivity
  set QR : ℝ := VKS4Q r P * R with hQR_def
  have hQRpos : 0 < QR := mul_pos hQ0 hR0
  have hQRle : QR = P ^ ((1 : ℝ) / (r : ℝ)) * R := rfl
  set E : ℝ := H * C ^ t * QR ^ Aexp with hE_def
  have hE_nonneg : 0 ≤ E := by
    rw [hE_def]
    exact mul_nonneg (mul_nonneg hHnonneg (pow_nonneg hCnonneg t))
      (Real.rpow_nonneg hQRnonneg _)
  -- Step 1: S0 ≤ 4 * T
  have hS0T : (VKLemma41S0 s k h P R : ℝ) ≤ 4 * (VKLemma41T k h t s r P R : ℝ) := by
    have hExtract := vk_lemma41_s4_extract k h t s r η P R hyp
    have hExtractR : (VKLemma41S4 k h t s r P R : ℝ) ≤
        (VKLemma41T k h t s r P R : ℝ) := by exact_mod_cast hExtract
    exact le_trans hS0 (mul_le_mul_of_nonneg_left hExtractR (by norm_num))
  -- Step 2: Holder bound on T
  have hHolder := vk_lemma41_s4_holder k h t s r η P R hyp
  have hS0W : (VKLemma41S0 s k h P R : ℝ) ≤ 4 * (VKS4WSum k h t s r P R) ^ d := by
    have e : 2 * (s : ℝ) - 2 * (t : ℝ) = d := rfl
    rw [e] at hHolder
    exact le_trans hS0T (mul_le_mul_of_nonneg_left hHolder (by norm_num))
  -- Step 3: Pointwise bound on W(q)
  set J : ℕ → ℕ := fun q =>
    VKIncompleteCount (s - t) k h (VKSmoothSet (P / (q : ℝ)) R) with hJ_def
  have hW_bound : ∀ q ∈ VKS4WSupport r P R,
      (VKLemma41W k h t s P R q : ℝ) ≤ E * (J q : ℝ) := by
    intro q hq
    have hqmem := hq
    rcases Finset.mem_filter.mp hq with ⟨hqsmooth, hqgt⟩
    rcases (mem_VKSmoothSet (VKS4Q r P * R) R q).mp hqsmooth with ⟨hq1n, hqle, _⟩
    have hq1 : 1 ≤ q := hq1n
    have hqR : (q : ℝ) ≤ QR := by
      rw [hQR_def]
      exact le_trans (Nat.cast_le.mpr hqle) (Nat.floor_le hQRnonneg)
    have hzrd := vk_lemma41_s4_zrd k h t s r η P R hyp q hq1
    have hmod := vk_lemma41_s4_mod k h t s r η P R hyp q hqmem
    -- cast zrd to ℝ
    have hzrdR : (VKLemma41W k h t s P R q : ℝ) ≤
        C ^ t * ((VKModMaxB k h t P q : ℕ) : ℝ) * (J q : ℝ) := by
      have hR : ((VKLemma41W k h t s P R q : ℕ) : ℝ) ≤
          ((((VKSmoothSet P R).card ^ t * VKModMaxB k h t P q) *
            VKIncompleteCount (s - t) k h (VKSmoothSet (P / (q : ℝ)) R) : ℕ) : ℝ) := by
        exact_mod_cast hzrd
      push_cast at hR
      simpa [hC_def, hJ_def] using hR
    -- q^Aexp ≤ QR^Aexp
    have hqpow : (q : ℝ) ^ Aexp ≤ QR ^ Aexp :=
      Real.rpow_le_rpow (Nat.cast_nonneg q) hqR hAnonneg
    calc
      (VKLemma41W k h t s P R q : ℝ)
          ≤ C ^ t * ((VKModMaxB k h t P q : ℕ) : ℝ) * (J q : ℝ) := hzrdR
      _ ≤ C ^ t * (H * (q : ℝ) ^ Aexp) * (J q : ℝ) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hmod (pow_nonneg hCnonneg t))
              (Nat.cast_nonneg _)
      _ ≤ C ^ t * (H * QR ^ Aexp) * (J q : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hqpow hHnonneg) (pow_nonneg hCnonneg t)
      _ = E * (J q : ℝ) := by
            rw [hE_def]
            ring
  -- Step 4: Sum the pointwise bound
  set Ssupp : ℝ := ∑ q ∈ VKS4WSupport r P R, (J q : ℝ) ^ (1 / d) with hSsupp_def
  have hSsupp_nonneg : 0 ≤ Ssupp := by
    rw [hSsupp_def]
    exact Finset.sum_nonneg fun q _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hWSum_le : VKS4WSum k h t s r P R ≤ E ^ (1 / d) * Ssupp := by
    unfold VKS4WSum
    change (∑ q ∈ VKS4WSupport r P R,
        (VKLemma41W k h t s P R q : ℝ) ^ (1 / d)) ≤ _
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq => ?_
    have hW := hW_bound q hq
    have hrpow := Real.rpow_le_rpow (Nat.cast_nonneg (VKLemma41W k h t s P R q)) hW
      (by positivity : (0 : ℝ) ≤ 1 / d)
    refine le_trans hrpow ?_
    rw [Real.mul_rpow hE_nonneg (Nat.cast_nonneg (J q))]
  -- Step 5: Raise to d
  have hWSum_pow : (VKS4WSum k h t s r P R) ^ d ≤ E * Ssupp ^ d := by
    have h1 : (VKS4WSum k h t s r P R) ^ d ≤ (E ^ (1 / d) * Ssupp) ^ d :=
      Real.rpow_le_rpow (by
        unfold VKS4WSum
        exact Finset.sum_nonneg fun q _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
        hWSum_le hd_nonneg
    have h2 : (E ^ (1 / d) * Ssupp) ^ d = E * Ssupp ^ d := by
      rw [Real.mul_rpow (Real.rpow_nonneg hE_nonneg _) hSsupp_nonneg]
      have hE : (E ^ (1 / d)) ^ d = E := by
        rw [← Real.rpow_mul hE_nonneg, one_div_mul_cancel hd_ne, Real.rpow_one]
      rw [hE]
    exact le_trans h1 (le_of_eq h2)
  -- Step 6: Extend the sum to the pinned Ioc range
  set IocSet : Finset ℕ :=
    Finset.Ioc ⌊VKS4Q r P⌋₊ ⌊VKS4Q r P * R⌋₊ with hIoc_def
  set Sioc : ℝ := ∑ q ∈ IocSet, (J q : ℝ) ^ (1 / d) with hSioc_def
  have hsub : VKS4WSupport r P R ⊆ IocSet := by
    rw [hIoc_def]
    exact VKS4WSupport_subset_Ioc hQnonneg
  have hSioc_nonneg : 0 ≤ Sioc := by
    rw [hSioc_def]
    exact Finset.sum_nonneg fun q _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hS_le : Ssupp ≤ Sioc := by
    rw [hSsupp_def, hSioc_def]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun q _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hSioc_pow : Ssupp ^ d ≤ Sioc ^ d :=
    Real.rpow_le_rpow hSsupp_nonneg hS_le hd_nonneg
  -- Assemble
  calc
    (VKLemma41S0 s k h P R : ℝ)
        ≤ 4 * (VKS4WSum k h t s r P R) ^ d := hS0W
    _ ≤ 4 * (E * Ssupp ^ d) := by
          exact mul_le_mul_of_nonneg_left hWSum_pow (by norm_num)
    _ ≤ 4 * (E * Sioc ^ d) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hSioc_pow hE_nonneg) (by norm_num)
    _ = VKLemma41B k h t s r η P R := by
          unfold VKLemma41B
          rw [hE_def, hSioc_def, hIoc_def, hJ_def, hd_def, hC_def, hH_def, hQR_def, hAexp_def]
          have hbase : VKS4Q r P = P ^ ((1 : ℝ) / (r : ℝ)) := rfl
          rw [hbase]
          rw [← Real.rpow_natCast ((VKSmoothSet P R).card : ℝ) t]
          ring

/-- Ford Lemma 4.1 (p. 30, with the corrected `A`-term constant). -/
theorem vk_lemma41 : VKLemma41Statement := by
  intro k h t s r η P R hyp
  have hsmall := vk_lemma41_small_var k h t s r η P R hyp
  rcases lt_or_ge (VKLemma41S3 k h t s r P R) (VKLemma41S4 k h t s r P R) with hlt | hge
  · have hmax : max (VKLemma41S3 k h t s r P R : ℝ) (VKLemma41S4 k h t s r P R : ℝ)
        = (VKLemma41S4 k h t s r P R : ℝ) := max_eq_right (by exact_mod_cast hlt.le)
    rw [hmax] at hsmall
    exact le_trans (vk_lemma41_case_s4_self k h t s r η P R hyp hlt hsmall) (le_max_right _ _)
  · have hmax : max (VKLemma41S3 k h t s r P R : ℝ) (VKLemma41S4 k h t s r P R : ℝ)
        = (VKLemma41S3 k h t s r P R : ℝ) := max_eq_left (by exact_mod_cast hge)
    rw [hmax] at hsmall
    exact le_trans (vk_lemma41_case_s3 k h t s r η P R hyp hge hsmall) (le_max_left _ _)

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
