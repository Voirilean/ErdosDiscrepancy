import ErdosDiscrepancy.Impl.S4CaseAux.Defs
import ErdosDiscrepancy.Impl.S4CaseAux.DivisorExtraction
import ErdosDiscrepancy.Impl.S4CaseAux.HolderBound
import ErdosDiscrepancy.Impl.S4CaseAux.ZRDBound
import ErdosDiscrepancy.Impl.S4CaseAux.ModularCount

noncomputable section

open scoped BigOperators Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-! # Ford Lemma 4.1 (`S₄` case): assembly of `S₀ ≤ 4 S₄ ≤ 4 T ≤ (4.8) ≤ B`

This module assembles the `S₄` case of Ford's Lemma 4.1 (Kevin Ford, *Vinogradov's integral
and bounds for the Riemann zeta function*, Proc. London Math. Soc. (3) 85 (2002), 565–633,
pp. 34–35; `docs/shared/notes/M02D6C2A1CBD-split-plan.md` §2.3, step 5) from the four sibling
modules `DivisorExtraction.lean`, `HolderBound.lean`, `ZRDBound.lean` and `ModularCount.lean`.

Under `VKLemma41Hyp k h t s r η P R`, `S₃ < S₄` and `S₀ ≤ 4 S₄`, we combine:
* `vk_lemma41_s4_extract`: `S₄ ≤ T`;
* `vk_lemma41_s4_holder`: `T ≤ (∑_{q ∈ VKS4WSupport} W(q)^θ)^{1/θ}`, `θ = 1/(2s-2t)`;
* `vk_lemma41_s4_zrd`: `W(q) ≤ |C(P,R)|^t * max_m B(m) * J_{s-t}(C(P/q,R))`;
* `vk_lemma41_s4_mod`: `max_m B(m) ≤ H * q^e`, `H = k^{2t(1/(rη)+1)}`,
  `e = (r-h)(r-h+1)/2`.
Raising the termwise bound to the power `θ` and summing over `VKS4WSupport ⊂ Ioc ⌊Q⌋ ⌊QR⌋`
gives `S₀ ≤ 4 H |C(P,R)|^t (QR)^e (∑_{q ∈ Ioc} J_{s-t}(C(P/q,R))^θ)^{2s-2t} = B`. -/

/-- Assembly of the `S₄` case of Ford's Lemma 4.1 (pp. 34–35).
Proves `vk_lemma41_case_s4_assembly : VKLemma41CaseS4Statement`. -/
theorem vk_lemma41_case_s4_assembly : VKLemma41CaseS4Statement := by
  intro k h t s r η P R hyp _hlt hS0
  -- Elementary consequences of the hypotheses.
  obtain ⟨ht1, hs2, hr1, hP1, hR1, hη, hQ1, hQr, hksqrt, h1mem, hcard_pos, hcard_le⟩ :=
    vk_lemma41_s4_basic k h t s r η P R hyp
  have hhyp := hyp
  rcases hyp with ⟨hh8, hhk, htk, hts, hhr, hrk, hPbig, hReq, hk2R, hcard_lb⟩
  have hP0 : 0 < P := by linarith
  have hQ0 : 0 ≤ VKS4Q r P := by linarith
  have hR0 : 0 ≤ R := by linarith
  have hexp_pos : 0 < 2 * (s : ℝ) - 2 * (t : ℝ) := by
    have htsR : (t : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast hts
    linarith
  have he_nonneg : 0 ≤ ((r : ℝ) - (h : ℝ)) * ((r : ℝ) - (h : ℝ) + 1) / 2 := by
    have hd : 0 ≤ (r : ℝ) - (h : ℝ) := by
      have hhrR : (h : ℝ) ≤ (r : ℝ) := by exact_mod_cast hhr
      linarith
    exact div_nonneg (mul_nonneg hd (by linarith)) (by norm_num)
  -- Local abbreviations matching the shape of `VKLemma41B`.
  let θ : ℝ := 1 / (2 * (s : ℝ) - 2 * (t : ℝ))
  let C : ℝ := ((VKSmoothSet P R).card : ℝ)
  let H : ℝ := (k : ℝ) ^ (2 * (t : ℝ) * (1 / ((r : ℝ) * η) + 1))
  let e : ℝ := ((r : ℝ) - (h : ℝ)) * ((r : ℝ) - (h : ℝ) + 1) / 2
  let QR : ℝ := VKS4Q r P * R
  let K : ℝ := C ^ (t : ℝ) * H * QR ^ e
  let J : ℕ → ℝ := fun q =>
    (VKIncompleteCount (s - t) k h (VKSmoothSet (P / (q : ℝ)) R) : ℝ)
  let S : ℝ := ∑ q ∈ Finset.Ioc ⌊VKS4Q r P⌋₊ ⌊VKS4Q r P * R⌋₊, (J q) ^ θ
  have hθ_pos : 0 < θ := one_div_pos.mpr hexp_pos
  have hCt_nonneg : 0 ≤ C ^ (t : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hH_nonneg : 0 ≤ H := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hQR_nonneg : 0 ≤ QR := mul_nonneg hQ0 hR0
  have hK_nonneg : 0 ≤ K :=
    mul_nonneg (mul_nonneg hCt_nonneg hH_nonneg) (Real.rpow_nonneg hQR_nonneg _)
  have hS_nonneg : 0 ≤ S :=
    Finset.sum_nonneg fun q _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
  -- `VKLemma41B` in terms of `K` and `S`.
  have hB_eq : VKLemma41B k h t s r η P R = 4 * K * S ^ (2 * (s : ℝ) - 2 * (t : ℝ)) := by
    unfold VKLemma41B
    dsimp only [K, S, C, H, e, J, θ, QR, VKS4Q]
    ring
  -- Step 1: `S₀ ≤ 4 S₄ ≤ 4 T`.
  have hS4T : (VKLemma41S4 k h t s r P R : ℝ) ≤ (VKLemma41T k h t s r P R : ℝ) := by
    exact_mod_cast vk_lemma41_s4_extract k h t s r η P R hhyp
  have hS0T : (VKLemma41S0 s k h P R : ℝ) ≤ 4 * (VKLemma41T k h t s r P R : ℝ) := by
    linarith
  -- Step 2: Hölder bound (4.8), `T ≤ (∑ W(q)^θ)^{1/θ}`.
  have hT : (VKLemma41T k h t s r P R : ℝ) ≤
      (VKS4WSum k h t s r P R) ^ (2 * (s : ℝ) - 2 * (t : ℝ)) :=
    vk_lemma41_s4_holder k h t s r η P R hhyp
  -- Step 3: termwise bound `W(q)^θ ≤ K^θ * J(q)^θ` for `q` in the support.
  have hterm : ∀ q ∈ VKS4WSupport r P R,
      (VKLemma41W k h t s P R q : ℝ) ^ θ ≤ K ^ θ * (J q) ^ θ := by
    intro q hq
    obtain ⟨hq_mem, hq_gt⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq1, hq_le_floor, _⟩ := (mem_VKSmoothSet _ _ q).mp hq_mem
    have hqR : (q : ℝ) ≤ QR := by
      have hfl : ((⌊VKS4Q r P * R⌋₊ : ℕ) : ℝ) ≤ VKS4Q r P * R := Nat.floor_le hQR_nonneg
      exact le_trans (by exact_mod_cast hq_le_floor) hfl
    -- ZRD bound for `W(q)` and modular bound for `max_m B(m)`.
    have hzrd := vk_lemma41_s4_zrd k h t s r η P R hhyp q hq1
    have hmod := vk_lemma41_s4_mod k h t s r η P R hhyp q hq
    have hJ_nonneg : 0 ≤ J q := Nat.cast_nonneg _
    have hzrdR : (VKLemma41W k h t s P R q : ℝ) ≤
        C ^ (t : ℝ) * (VKModMaxB k h t P q : ℝ) * J q := by
      calc (VKLemma41W k h t s P R q : ℝ)
          ≤ (((VKSmoothSet P R).card ^ t * VKModMaxB k h t P q *
              VKIncompleteCount (s - t) k h (VKSmoothSet (P / (q : ℝ)) R) : ℕ) : ℝ) := by
              exact_mod_cast hzrd
        _ = C ^ (t : ℝ) * (VKModMaxB k h t P q : ℝ) * J q := by
              push_cast
              rw [Real.rpow_natCast]
    have hqe : (q : ℝ) ^ e ≤ QR ^ e :=
      Real.rpow_le_rpow (Nat.cast_nonneg q) hqR he_nonneg
    have hmodR : (VKModMaxB k h t P q : ℝ) ≤ H * QR ^ e := by
      calc (VKModMaxB k h t P q : ℝ)
          ≤ H * (q : ℝ) ^ e := hmod
        _ ≤ H * QR ^ e := mul_le_mul_of_nonneg_left hqe hH_nonneg
    have hW_le : (VKLemma41W k h t s P R q : ℝ) ≤ K * J q := by
      calc (VKLemma41W k h t s P R q : ℝ)
          ≤ C ^ (t : ℝ) * (VKModMaxB k h t P q : ℝ) * J q := hzrdR
        _ ≤ C ^ (t : ℝ) * (H * QR ^ e) * J q :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hmodR hCt_nonneg) hJ_nonneg
        _ = K * J q := by
            dsimp only [K]
            ring
    have hW_nonneg : 0 ≤ (VKLemma41W k h t s P R q : ℝ) := Nat.cast_nonneg _
    have hpow := Real.rpow_le_rpow hW_nonneg hW_le hθ_pos.le
    rwa [Real.mul_rpow hK_nonneg hJ_nonneg] at hpow
  -- Step 4: sum over the support and extend to the pinned range.
  have hWsum_le : VKS4WSum k h t s r P R ≤ K ^ θ * S := by
    have hsum_eq : VKS4WSum k h t s r P R =
        ∑ q ∈ VKS4WSupport r P R, (VKLemma41W k h t s P R q : ℝ) ^ θ := rfl
    rw [hsum_eq]
    calc ∑ q ∈ VKS4WSupport r P R, (VKLemma41W k h t s P R q : ℝ) ^ θ
        ≤ ∑ q ∈ VKS4WSupport r P R, K ^ θ * (J q) ^ θ :=
            Finset.sum_le_sum fun q hq => hterm q hq
      _ = K ^ θ * ∑ q ∈ VKS4WSupport r P R, (J q) ^ θ := by
            rw [Finset.mul_sum]
      _ ≤ K ^ θ * S := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hK_nonneg θ)
            dsimp only [S]
            refine Finset.sum_le_sum_of_subset_of_nonneg (VKS4WSupport_subset_Ioc hQ0) ?_
            intro q _ _
            exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  -- Step 5: raise to the power `1/θ = 2s - 2t`.
  have hWsum_nonneg : 0 ≤ VKS4WSum k h t s r P R := by
    have hsum_eq : VKS4WSum k h t s r P R =
        ∑ q ∈ VKS4WSupport r P R, (VKLemma41W k h t s P R q : ℝ) ^ θ := rfl
    rw [hsum_eq]
    exact Finset.sum_nonneg fun q _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hraise := Real.rpow_le_rpow hWsum_nonneg hWsum_le hexp_pos.le
  have hcollapse : (K ^ θ * S) ^ (2 * (s : ℝ) - 2 * (t : ℝ)) =
      K * S ^ (2 * (s : ℝ) - 2 * (t : ℝ)) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hK_nonneg θ) hS_nonneg]
    congr 1
    rw [← Real.rpow_mul hK_nonneg]
    have hθmul : θ * (2 * (s : ℝ) - 2 * (t : ℝ)) = 1 := by
      dsimp only [θ]
      rw [one_div, inv_mul_cancel₀ (ne_of_gt hexp_pos)]
    rw [hθmul, Real.rpow_one]
  have hT_le : (VKLemma41T k h t s r P R : ℝ) ≤
      K * S ^ (2 * (s : ℝ) - 2 * (t : ℝ)) := by
    calc (VKLemma41T k h t s r P R : ℝ)
        ≤ (VKS4WSum k h t s r P R) ^ (2 * (s : ℝ) - 2 * (t : ℝ)) := hT
      _ ≤ (K ^ θ * S) ^ (2 * (s : ℝ) - 2 * (t : ℝ)) := hraise
      _ = K * S ^ (2 * (s : ℝ) - 2 * (t : ℝ)) := hcollapse
  -- Step 6: assemble.
  rw [hB_eq]
  calc (VKLemma41S0 s k h P R : ℝ)
      ≤ 4 * (VKLemma41T k h t s r P R : ℝ) := hS0T
    _ ≤ 4 * (K * S ^ (2 * (s : ℝ) - 2 * (t : ℝ))) := by linarith
    _ = 4 * K * S ^ (2 * (s : ℝ) - 2 * (t : ℝ)) := by ring

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
