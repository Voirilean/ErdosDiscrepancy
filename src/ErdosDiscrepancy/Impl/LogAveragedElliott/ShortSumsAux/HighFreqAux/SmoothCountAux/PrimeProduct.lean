import Mathlib
import SelbergSieve.Impl.GreenTao.ChenCount.SiftedLower.SieveDensity.MertensThird

/-!
# Mertens Euler-product ratio for Lemma A.5 (`prime_product_ratio`)

Provides `primeProduct`, `PrimeProductRatioStatement`, and proves
`prime_product_ratio : PrimeProductRatioStatement`:
there exists `C > 0` such that for all `2 ≤ P ≤ Q`,
`∏_{P ≤ p ≤ Q} (1 - 1/p)^{-1} ≤ C * Real.log Q / Real.log P`.
-/

noncomputable section

open scoped BigOperators Classical
open Real

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-- Euler-product ratio `∏_{P ≤ p ≤ Q} (1 - 1/p)^{-1}`. -/
def primeProduct (P Q : ℝ) : ℝ :=
  ∏ p ∈ (Finset.Icc ⌈P⌉₊ ⌊Q⌋₊).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ))⁻¹

def PrimeProductRatioStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ P Q : ℝ, 2 ≤ P → P ≤ Q →
    primeProduct P Q ≤ C * Real.log Q / Real.log P

private lemma one_sub_inv_prime_pos {p : ℕ} (hp : p.Prime) :
    0 < 1 - (1 : ℝ) / (p : ℝ) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have h1 : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := by
    exact one_div_le_one_div_of_le (by norm_num) hp2
  linarith

private def eulerPartial (n : ℕ) : ℝ :=
  ∏ p ∈ (Finset.Icc 2 n).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ))⁻¹

private def eulerLogPartial (n : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 2 n).filter Nat.Prime, -Real.log (1 - (1 : ℝ) / (p : ℝ))

private lemma eulerPartial_eq_exp (n : ℕ) :
    eulerPartial n = Real.exp (eulerLogPartial n) := by
  unfold eulerPartial eulerLogPartial
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp' : 0 < 1 - (1 : ℝ) / (p : ℝ) :=
    one_sub_inv_prime_pos (Finset.mem_filter.mp hp).2
  rw [Real.exp_neg, Real.exp_log hp']

private lemma finset_one_le_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h : ∀ x ∈ s, 1 ≤ f x) : 1 ≤ ∏ x ∈ s, f x := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _; simp
  · intro a s ha ih h
    rw [Finset.prod_insert ha]
    have h1 : 1 ≤ f a := h a (Finset.mem_insert_self a s)
    have h2 : 1 ≤ ∏ x ∈ s, f x := ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
    have hfa : 0 ≤ f a := by linarith
    calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
      _ ≤ f a * ∏ x ∈ s, f x := mul_le_mul h1 h2 zero_le_one hfa

private lemma eulerPartial_ge_one (n : ℕ) : 1 ≤ eulerPartial n := by
  unfold eulerPartial
  exact finset_one_le_prod _ _ (fun p hp => by
    have hp' : 0 < 1 - (1 : ℝ) / (p : ℝ) :=
      one_sub_inv_prime_pos (Finset.mem_filter.mp hp).2
    have hlt : 1 - (1 : ℝ) / (p : ℝ) ≤ 1 := by
      have : 0 ≤ (1 : ℝ) / (p : ℝ) := by positivity
      linarith
    exact (one_le_inv₀ hp').mpr hlt)

private lemma eulerPartial_split {A B : ℕ} (hA : 2 ≤ A) (hAB : A ≤ B) :
    eulerPartial B =
      eulerPartial (A - 1) *
        ∏ p ∈ (Finset.Icc A B).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
  have hsplit : (Finset.Icc 2 B).filter Nat.Prime =
      (Finset.Icc 2 (A - 1)).filter Nat.Prime ∪
        (Finset.Icc A B).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union]
    constructor
    · rintro ⟨⟨hp2, hpB⟩, hpp⟩
      by_cases h : p ≤ A - 1
      · exact Or.inl ⟨⟨hp2, h⟩, hpp⟩
      · exact Or.inr ⟨⟨by omega, hpB⟩, hpp⟩
    · rintro (⟨⟨hp2, hpA⟩, hpp⟩ | ⟨⟨hpA, hpB⟩, hpp⟩)
      · exact ⟨⟨hp2, by omega⟩, hpp⟩
      · exact ⟨⟨by omega, hpB⟩, hpp⟩
  have hdisj : Disjoint ((Finset.Icc 2 (A - 1)).filter Nat.Prime)
      ((Finset.Icc A B).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp1 hp2
    omega
  unfold eulerPartial
  rw [hsplit, Finset.prod_union hdisj]

private lemma log_primeProduct {P Q : ℝ} (hA : 2 ≤ ⌈P⌉₊) (hAB : ⌈P⌉₊ ≤ ⌊Q⌋₊) :
    Real.log (primeProduct P Q) =
      eulerLogPartial ⌊Q⌋₊ - eulerLogPartial (⌈P⌉₊ - 1) := by
  classical
  set A := ⌈P⌉₊
  set B := ⌊Q⌋₊
  have hsplit : (Finset.Icc 2 B).filter Nat.Prime =
      (Finset.Icc 2 (A - 1)).filter Nat.Prime ∪
        (Finset.Icc A B).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union]
    constructor
    · rintro ⟨⟨hp2, hpB⟩, hpp⟩
      by_cases h : p ≤ A - 1
      · exact Or.inl ⟨⟨hp2, h⟩, hpp⟩
      · exact Or.inr ⟨⟨by omega, hpB⟩, hpp⟩
    · rintro (⟨⟨hp2, hpA⟩, hpp⟩ | ⟨⟨hpA, hpB⟩, hpp⟩)
      · exact ⟨⟨hp2, by omega⟩, hpp⟩
      · exact ⟨⟨by omega, hpB⟩, hpp⟩
  have hdisj : Disjoint ((Finset.Icc 2 (A - 1)).filter Nat.Prime)
      ((Finset.Icc A B).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp1 hp2
    omega
  have hlog : Real.log (primeProduct P Q) =
      ∑ p ∈ (Finset.Icc A B).filter Nat.Prime,
        -Real.log (1 - (1 : ℝ) / (p : ℝ)) := by
    unfold primeProduct
    rw [Real.log_prod]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [Real.log_inv]
    · intro p hp
      exact inv_ne_zero (one_sub_inv_prime_pos (Finset.mem_filter.mp hp).2).ne'
  rw [hlog]
  unfold eulerLogPartial
  rw [hsplit, Finset.sum_union hdisj]
  ring

theorem prime_product_ratio : PrimeProductRatioStatement := by
  obtain ⟨C0, hC0, hMert⟩ := Selberg.SieveDensity.mertens_third_log_bound
  classical
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  let E : ℝ := Real.exp (Real.eulerMascheroniConstant + C0 / Real.log 3)
  let K : ℝ := max 2 (max (E * Real.log 4) (2 * Real.exp (2 * C0 / Real.log 3)))
  have hEpos : 0 < E := Real.exp_pos _
  have hKpos : 0 < K := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_left _ _)
  have hK2 : (2 : ℝ) ≤ K := le_max_left _ _
  have hKEL : E * Real.log 4 ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have hKexp : 2 * Real.exp (2 * C0 / Real.log 3) ≤ K :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨K, hKpos, ?_⟩
  intro P Q hP hPQ
  have hP0 : 0 < P := by linarith
  have hlogP_pos : 0 < Real.log P := Real.log_pos (by linarith)
  have hlogQ_pos : 0 < Real.log Q := Real.log_pos (by linarith)
  have hlogQ_ge : Real.log P ≤ Real.log Q := Real.log_le_log hP0 hPQ
  have hratio_ge_one : 1 ≤ Real.log Q / Real.log P :=
    (one_le_div hlogP_pos).2 hlogQ_ge
  set A := ⌈P⌉₊
  set B := ⌊Q⌋₊
  have hA2 : 2 ≤ A := by
    have h2 : (2 : ℝ) ≤ (A : ℝ) := le_trans hP (Nat.le_ceil P)
    exact_mod_cast h2
  have hBle : (B : ℝ) ≤ Q := Nat.floor_le (by linarith)
  have hABcases : A ≤ B ∨ B < A := le_or_gt A B
  rcases hABcases with hAB | hBA
  · have hB2 : 2 ≤ B := le_trans hA2 hAB
    have hB3or : B = 2 ∨ 3 ≤ B := by omega
    rcases hB3or with hB_eq | hB3
    · have hA_eq : A = 2 := by omega
      have hprod : primeProduct P Q = 2 := by
        unfold primeProduct
        have hIcc : Finset.Icc A B = {2} := by
          ext p; simp [hA_eq, hB_eq]
        have hfilt : (Finset.filter Nat.Prime ({2} : Finset ℕ)) = {2} := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl, _⟩; rfl
          · rintro rfl; exact ⟨rfl, Nat.prime_two⟩
        rw [hIcc, hfilt]
        simp
        norm_num
      rw [hprod]
      calc (2 : ℝ) ≤ K := hK2
        _ = K * 1 := (mul_one K).symm
        _ ≤ K * (Real.log Q / Real.log P) :=
            mul_le_mul_of_nonneg_left hratio_ge_one hKpos.le
        _ = K * Real.log Q / Real.log P := by ring
    · have hprod_le : primeProduct P Q ≤ eulerPartial B := by
        unfold primeProduct
        have hsplit := eulerPartial_split hA2 hAB
        have hnonneg : 0 ≤ ∏ p ∈ (Finset.Icc A B).filter Nat.Prime,
            (1 - (1 : ℝ) / (p : ℝ))⁻¹ :=
          Finset.prod_nonneg fun p hp => by
            have hp' : 0 < 1 - (1 : ℝ) / (p : ℝ) :=
              one_sub_inv_prime_pos (Finset.mem_filter.mp hp).2
            exact inv_nonneg.mpr hp'.le
        calc (∏ p ∈ (Finset.Icc A B).filter Nat.Prime,
              (1 - (1 : ℝ) / (p : ℝ))⁻¹)
            = 1 * (∏ p ∈ (Finset.Icc A B).filter Nat.Prime,
              (1 - (1 : ℝ) / (p : ℝ))⁻¹) := (one_mul _).symm
          _ ≤ eulerPartial (A - 1) * (∏ p ∈ (Finset.Icc A B).filter Nat.Prime,
              (1 - (1 : ℝ) / (p : ℝ))⁻¹) :=
              mul_le_mul_of_nonneg_right (eulerPartial_ge_one _) hnonneg
          _ = eulerPartial B := hsplit.symm
      have hmer := abs_le.mp (hMert B hB3)
      have hlogBound : eulerLogPartial B ≤ Real.log (Real.log B) +
          Real.eulerMascheroniConstant + C0 / Real.log (B : ℝ) := by
        unfold eulerLogPartial
        linarith [hmer.2]
      have heuler : eulerPartial B ≤ (Real.log B) * E := by
        rw [eulerPartial_eq_exp]
        have hlogBpos : 0 < Real.log B := Real.log_pos (by exact_mod_cast (by omega : 1 < B))
        calc Real.exp (eulerLogPartial B)
            ≤ Real.exp (Real.log (Real.log B) + Real.eulerMascheroniConstant +
                C0 / Real.log B) := Real.exp_le_exp.mpr hlogBound
          _ = (Real.log B) * Real.exp (Real.eulerMascheroniConstant + C0 / Real.log B) := by
              rw [show Real.log (Real.log B) + Real.eulerMascheroniConstant +
                    C0 / Real.log B
                  = Real.log (Real.log B) +
                    (Real.eulerMascheroniConstant + C0 / Real.log B) by ring,
                Real.exp_add, Real.exp_log hlogBpos]
          _ ≤ (Real.log B) * E := by
              refine mul_le_mul_of_nonneg_left ?_ hlogBpos.le
              unfold E
              refine Real.exp_le_exp.mpr ?_
              have hlogB_ge : Real.log 3 ≤ Real.log (B : ℝ) :=
                Real.log_le_log (by norm_num) (by exact_mod_cast hB3)
              have : C0 / Real.log (B : ℝ) ≤ C0 / Real.log 3 :=
                div_le_div_of_nonneg_left hC0.le hlog3 hlogB_ge
              linarith
      have hlogB_le : Real.log B ≤ Real.log Q := by
        refine Real.log_le_log (by exact_mod_cast (by omega : 0 < B)) ?_
        exact hBle
      rcases lt_or_ge P 4 with hPs | hPl
      · have hlogP_le : Real.log P ≤ Real.log 4 := Real.log_le_log hP0 (by linarith)
        have hE_le : E ≤ K / Real.log P := by
          have h1 : E ≤ K / Real.log 4 := by
            rw [le_div_iff₀ hlog4]
            linarith [hKEL]
          have h2 : K / Real.log 4 ≤ K / Real.log P :=
            div_le_div_of_nonneg_left hKpos.le hlogP_pos hlogP_le
          linarith
        have hmid : (Real.log Q) * E ≤ K * Real.log Q / Real.log P := by
          have h2 := mul_le_mul_of_nonneg_left hE_le hlogQ_pos.le
          calc (Real.log Q) * E ≤ (Real.log Q) * (K / Real.log P) := h2
            _ = K * Real.log Q / Real.log P := by ring
        calc primeProduct P Q ≤ (Real.log B) * E := hprod_le.trans heuler
          _ ≤ (Real.log Q) * E := mul_le_mul_of_nonneg_right hlogB_le hEpos.le
          _ ≤ K * Real.log Q / Real.log P := hmid
      · have hA4 : 4 ≤ A := by
          have h4 : (4 : ℝ) ≤ (A : ℝ) := le_trans hPl (Nat.le_ceil P)
          exact_mod_cast h4
        have hAm1_ge : (3 : ℕ) ≤ A - 1 := by omega
        have hAm1_ge3real : (3 : ℝ) ≤ (A - 1 : ℕ) := by exact_mod_cast hAm1_ge
        have hlog_split := log_primeProduct (P := P) (Q := Q) hA2 hAB
        have hBmer := abs_le.mp (hMert B hB3)
        have hAmer := abs_le.mp (hMert (A - 1) hAm1_ge)
        have hlogBpos : 0 < Real.log B := Real.log_pos (by exact_mod_cast (by omega : 1 < B))
        have hlogAm_pos : 0 < Real.log (A - 1 : ℕ) :=
          Real.log_pos (by exact_mod_cast (by omega : 1 < A - 1))
        have hprod_pos : 0 < primeProduct P Q := by
          unfold primeProduct
          exact Finset.prod_pos fun p hp =>
            inv_pos.mpr (one_sub_inv_prime_pos (Finset.mem_filter.mp hp).2)
        have hlogprod : Real.log (primeProduct P Q) ≤
            Real.log (2 * (Real.log Q / Real.log P)) + 2 * C0 / Real.log 3 := by
          rw [hlog_split]
          have hBup : eulerLogPartial B ≤
              Real.log (Real.log B) + Real.eulerMascheroniConstant + C0 / Real.log B := by
            unfold eulerLogPartial
            linarith [hBmer.2]
          have hAlow : Real.log (Real.log (A - 1 : ℕ)) + Real.eulerMascheroniConstant -
              C0 / Real.log (A - 1 : ℕ) ≤ eulerLogPartial (A - 1) := by
            unfold eulerLogPartial
            linarith [hAmer.1]
          have hlogAm_ge_logP : Real.log (P / 2) ≤ Real.log (A - 1 : ℕ) := by
            refine Real.log_le_log (by linarith) ?_
            have hcast : ((A - 1 : ℕ) : ℝ) = (A : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ A)]; norm_num
            rw [hcast]
            have hAleast : P ≤ (A : ℝ) := Nat.le_ceil P
            linarith
          have hlogAm_ge : (1 / 2) * Real.log P ≤ Real.log (A - 1 : ℕ) := by
            have h1 : Real.log (P / 2) = Real.log P - Real.log 2 := by
              rw [Real.log_div hP0.ne' (by norm_num : (2 : ℝ) ≠ 0)]
            rw [h1] at hlogAm_ge_logP
            have hP4log : 2 * Real.log 2 ≤ Real.log P := by
              have : Real.log 4 = 2 * Real.log 2 := by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
              have := Real.log_le_log (by norm_num : (0 : ℝ) < 4) hPl
              linarith [this]
            linarith
          have hratio_le : Real.log B / Real.log (A - 1 : ℕ) ≤
              2 * (Real.log Q / Real.log P) := by
            have hdiv : Real.log B / Real.log (A - 1 : ℕ) ≤
                Real.log Q / ((1 / 2) * Real.log P) :=
              div_le_div₀ hlogQ_pos.le hlogB_le (mul_pos (by norm_num) hlogP_pos) hlogAm_ge
            have heq : Real.log Q / ((1 / 2) * Real.log P) = 2 * (Real.log Q / Real.log P) := by
              field_simp
              ring
            linarith
          have hlogratio : Real.log (Real.log B) - Real.log (Real.log (A - 1 : ℕ)) ≤
              Real.log (2 * (Real.log Q / Real.log P)) := by
            rw [← Real.log_div hlogBpos.ne' hlogAm_pos.ne']
            exact Real.log_le_log (div_pos hlogBpos hlogAm_pos) hratio_le
          have herr : C0 / Real.log (B : ℝ) + C0 / Real.log (A - 1 : ℕ) ≤
              2 * C0 / Real.log 3 := by
            have h1 : C0 / Real.log (B : ℝ) ≤ C0 / Real.log 3 :=
              div_le_div_of_nonneg_left hC0.le hlog3 (Real.log_le_log (by norm_num) (by exact_mod_cast hB3))
            have h2 : C0 / Real.log (A - 1 : ℕ) ≤ C0 / Real.log 3 := by
              have hlogAm_ge3 : Real.log 3 ≤ Real.log (A - 1 : ℕ) :=
                Real.log_le_log (by norm_num) hAm1_ge3real
              exact div_le_div_of_nonneg_left hC0.le hlog3 hlogAm_ge3
            have : C0 / Real.log 3 + C0 / Real.log 3 = 2 * C0 / Real.log 3 := by ring
            linarith
          linarith [hBup, hAlow, hlogratio, herr]
        calc primeProduct P Q = Real.exp (Real.log (primeProduct P Q)) :=
              (Real.exp_log hprod_pos).symm
          _ ≤ Real.exp (Real.log (2 * (Real.log Q / Real.log P)) + 2 * C0 / Real.log 3) :=
              Real.exp_le_exp.mpr hlogprod
          _ = (2 * (Real.log Q / Real.log P)) * Real.exp (2 * C0 / Real.log 3) := by
              rw [Real.exp_add]
              have hpos : 0 < 2 * (Real.log Q / Real.log P) := by
                have : 0 < Real.log Q / Real.log P := div_pos hlogQ_pos hlogP_pos
                positivity
              rw [Real.exp_log hpos]
          _ = (2 * Real.exp (2 * C0 / Real.log 3)) * (Real.log Q / Real.log P) := by ring
          _ ≤ K * (Real.log Q / Real.log P) :=
              mul_le_mul_of_nonneg_right hKexp (div_nonneg hlogQ_pos.le hlogP_pos.le)
          _ = K * Real.log Q / Real.log P := by ring
  · have hempty : (Finset.Icc A B).filter Nat.Prime = ∅ := by
      rw [Finset.Icc_eq_empty (by omega)]
      simp
    have hprod : primeProduct P Q = 1 := by
      unfold primeProduct
      rw [hempty]
      simp
    rw [hprod]
    calc (1 : ℝ) ≤ K := by linarith [hK2]
      _ = K * 1 := (mul_one K).symm
      _ ≤ K * (Real.log Q / Real.log P) := mul_le_mul_of_nonneg_left hratio_ge_one hKpos.le
      _ = K * Real.log Q / Real.log P := by ring

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

end
