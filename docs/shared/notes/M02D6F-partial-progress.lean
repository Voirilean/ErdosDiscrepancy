import Mathlib
import SelbergSieve.Impl.GreenTao.ChenCount.SiftedLower.SieveDensity.MertensFirst
import SelbergSieve.Impl.GreenTao.ChenCount.SiftedLower.SieveDensity.MertensThird
import SelbergSieve.Impl.GreenTao.ChenCount.TripleAmbient.Mertens
import SelbergSieve.Impl.GreenTao.ChenCount.SiftedLower.BFI.LambdaBoxes.SWRoughTail.Main

set_option maxHeartbeats 4000000

noncomputable section

open scoped BigOperators Classical
open Real

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-! ## Statements -/

/-- The reciprocal sum of `Q`-smooth integers in the dyadic interval `[Y, 2Y]`. -/
def smoothCountSum (Y Q : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊,
    if (∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) ≤ Q) then (1 : ℝ) / (n : ℝ) else 0

/-- Dickman-type smooth-number bound, with the `1 / (log Y)^2` error term needed
when `Q` is small (the pure exponential form fails for `Q = 2`). -/
def SmoothCountStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ Y Q : ℝ, 2 ≤ Y → 2 ≤ Q →
    smoothCountSum Y Q ≤ C * (1 / (Real.log Y) ^ 2 +
      Real.exp (-(Real.log Y / (2 * Real.log Q)) * Real.log (Real.log Y / Real.log Q)))

/-- Euler-product ratio `∏_{P ≤ p ≤ Q} (1 - 1/p)^{-1}`. -/
def primeProduct (P Q : ℝ) : ℝ :=
  ∏ p ∈ (Finset.Icc ⌈P⌉₊ ⌊Q⌋₊).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ))⁻¹

def PrimeProductRatioStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ P Q : ℝ, 2 ≤ P → P ≤ Q →
    primeProduct P Q ≤ C * Real.log Q / Real.log P

/-! ## Mertens Euler-product ratio -/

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

private lemma eulerPartial_pos (n : ℕ) : 0 < eulerPartial n := by
  unfold eulerPartial
  exact Finset.prod_pos fun p hp =>
    inv_pos.mpr (one_sub_inv_prime_pos (Finset.mem_filter.mp hp).2)

private lemma eulerPartial_eq_exp (n : ℕ) :
    eulerPartial n = Real.exp (eulerLogPartial n) := by
  unfold eulerPartial eulerLogPartial
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp' : 0 < 1 - (1 : ℝ) / (p : ℝ) :=
    one_sub_inv_prime_pos (Finset.mem_filter.mp hp).2
  rw [Real.exp_neg, Real.exp_log hp']

private lemma log_eulerPartial (n : ℕ) :
    Real.log (eulerPartial n) = eulerLogPartial n := by
  rw [eulerPartial_eq_exp, Real.log_exp]

private lemma finset_one_le_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h : ∀ x ∈ s, 1 ≤ f x) : 1 ≤ ∏ x ∈ s, f x := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro h; simp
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
    · refine Finset.sum_congr rfl fun p hp => ?_
      have hp' : 0 < 1 - (1 : ℝ) / (p : ℝ) :=
        one_sub_inv_prime_pos (Finset.mem_filter.mp hp).2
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
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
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
  have hQ0 : 0 < Q := by linarith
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
    · -- B = 2, A = 2
      have hA_eq : A = 2 := by omega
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
      have hr : (1 : ℝ) ≤ Real.log Q / Real.log P := hratio_ge_one
      calc (2 : ℝ) ≤ K := hK2
        _ = K * 1 := (mul_one K).symm
        _ ≤ K * (Real.log Q / Real.log P) :=
            mul_le_mul_of_nonneg_left hr hKpos.le
        _ = K * Real.log Q / Real.log P := by ring
    · -- B ≥ 3
      have hprod_le : primeProduct P Q ≤ eulerPartial B := by
        unfold primeProduct
        have hsplit := eulerPartial_split hA2 hAB
        have hprod_ge_one : 1 ≤ ∏ p ∈ (Finset.Icc A B).filter Nat.Prime,
            (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
          exact finset_one_le_prod _ _ (fun p hp => by
            have hp' : 0 < 1 - (1 : ℝ) / (p : ℝ) :=
              one_sub_inv_prime_pos (Finset.mem_filter.mp hp).2
            have hlt : 1 - (1 : ℝ) / (p : ℝ) ≤ 1 := by
              have : 0 ≤ (1 : ℝ) / (p : ℝ) := by positivity
              linarith
            exact (one_le_inv₀ hp').mpr hlt)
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
        have hBpos : 0 < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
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
      -- compare with log Q / log P
      have hlogB_le : Real.log B ≤ Real.log Q := by
        refine Real.log_le_log (by exact_mod_cast (by omega : 0 < B)) ?_
        exact hBle
      have hB_ge2 : (2 : ℝ) ≤ B := by exact_mod_cast hB2
      have hlogB_pos : 0 < Real.log B := Real.log_pos (by linarith)
      have hPsmall_or : P < 4 ∨ 4 ≤ P := lt_or_ge P 4
      rcases hPsmall_or with hPs | hPl
      · -- P < 4: bound log P ≤ log 4
        have hlogP_le : Real.log P ≤ Real.log 4 := Real.log_le_log hP0 (by linarith)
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
      · -- P ≥ 4, use Mertens error cancellation
        have hA4 : 4 ≤ A := by
          have h4 : (4 : ℝ) ≤ (A : ℝ) := le_trans hPl (Nat.le_ceil P)
          exact_mod_cast h4
        have hAm1_ge : (3 : ℕ) ≤ A - 1 := by omega
        have hAm1_ge3real : (3 : ℝ) ≤ (A - 1 : ℕ) := by exact_mod_cast hAm1_ge
        have hB3' : 3 ≤ B := hB3
        have hlog_split := log_primeProduct (P := P) (Q := Q) hA2 hAB
        have hBmer := abs_le.mp (hMert B hB3')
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
          -- log B / log(A-1) ≤ 2 logQ/logP
          have hlogAm_ge_logP : Real.log (P / 2) ≤ Real.log (A - 1 : ℕ) := by
            refine Real.log_le_log (by linarith) ?_
            have : (A - 1 : ℕ) ≥ P / 2 := by
              have hcast : ((A - 1 : ℕ) : ℝ) = (A : ℝ) - 1 := by
                rw [Nat.cast_sub (by omega : 1 ≤ A)]; norm_num
              rw [hcast]
              have hAleast : P ≤ (A : ℝ) := Nat.le_ceil P
              linarith
            exact this
          have hlogAm_ge : (1 / 2) * Real.log P ≤ Real.log (A - 1 : ℕ) := by
            have h1 : Real.log (P / 2) = Real.log P - Real.log 2 := by
              rw [Real.log_div hP0.ne' (by norm_num : (2:ℝ) ≠ 0)]
            rw [h1] at hlogAm_ge_logP
            have hP4log : 2 * Real.log 2 ≤ Real.log P := by
              have : Real.log 4 = 2 * Real.log 2 := by
                rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
              have := Real.log_le_log (by norm_num : (0:ℝ) < 4) hPl
              linarith [this]
            linarith
          have hratio_le : Real.log B / Real.log (A - 1 : ℕ) ≤
              2 * (Real.log Q / Real.log P) := by
            have hpos_lA : 0 < Real.log (A - 1 : ℕ) := hlogAm_pos
            have hle1 : Real.log B ≤ Real.log Q := by
              refine Real.log_le_log ?_ hBle
              exact_mod_cast (by omega : 0 < B)
            have hdiv : Real.log B / Real.log (A - 1 : ℕ) ≤
                Real.log Q / ((1 / 2) * Real.log P) := by
              refine div_le_div₀ hlogQ_pos.le hle1 (mul_pos (by norm_num) hlogP_pos) hlogAm_ge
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
              div_le_div_of_nonneg_left hC0.le hlog3 (Real.log_le_log (by norm_num) (by exact_mod_cast hB3'))
            have h2 : C0 / Real.log (A - 1 : ℕ) ≤ C0 / Real.log 3 := by
              have hlogAm_ge3 : Real.log 3 ≤ Real.log (A - 1 : ℕ) :=
                Real.log_le_log (by norm_num) hAm1_ge3real
              exact div_le_div_of_nonneg_left hC0.le hlog3 hlogAm_ge3
            have : C0 / Real.log 3 + C0 / Real.log 3 = 2 * C0 / Real.log 3 := by ring
            linarith
          -- assemble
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
  · -- A > B: empty product
    have hempty : (Finset.Icc A B).filter Nat.Prime = ∅ := by
      rw [Finset.Icc_eq_empty (by omega)]
      simp
    have hprod : primeProduct P Q = 1 := by
      unfold primeProduct
      rw [hempty]
      simp
    rw [hprod]
    have hr : (1 : ℝ) ≤ Real.log Q / Real.log P := hratio_ge_one
    calc (1 : ℝ) ≤ K := by linarith [hK2]
      _ = K * 1 := (mul_one K).symm
      _ ≤ K * (Real.log Q / Real.log P) := mul_le_mul_of_nonneg_left hr hKpos.le
      _ = K * Real.log Q / Real.log P := by ring

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-! ## Smooth numbers: elementary Euler-product bounds -/

private def smoothPred (Q : ℝ) (n : ℕ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → p ∣ n → (p : ℝ) ≤ Q

private def smoothCard (x y : ℝ) : ℝ :=
  (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => smoothPred y n)).card : ℝ)

private lemma smoothPred_iff_mem_smoothNumbers {y : ℝ} (hy : 0 ≤ y) (n : ℕ) :
    smoothPred y n ↔ n ∈ (⌊y⌋₊ + 1).smoothNumbers := by
  rw [Nat.mem_smoothNumbers']
  constructor
  · intro h p hp hpn
    have hle : (p : ℝ) ≤ y := h p hp hpn
    have hple : p ≤ ⌊y⌋₊ := Nat.le_floor hle
    omega
  · intro h p hp hpn
    have hlt : p < ⌊y⌋₊ + 1 := h p hp hpn
    have hple : p ≤ ⌊y⌋₊ := by omega
    exact le_trans (by exact_mod_cast hple) (Nat.floor_le hy)

private def rpowMulHom (α : ℝ) : ℕ →*₀ ℝ where
  toFun n := if n = 0 then 0 else (n : ℝ) ^ (-α)
  map_zero' := by simp
  map_one' := by norm_num
  map_mul' m n := by
    by_cases hm : m = 0
    · subst hm; simp
    by_cases hn : n = 0
    · subst hn; simp
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hmn : m * n ≠ 0 := Nat.mul_ne_zero hm hn
    simp only [if_neg hmn, if_neg hm, if_neg hn, Nat.cast_mul]
    exact Real.mul_rpow hm0 hn0

private lemma rpowMulHom_apply_of_ne (α : ℝ) {n : ℕ} (hn : n ≠ 0) :
    rpowMulHom α n = (n : ℝ) ^ (-α) := by
  simp [rpowMulHom, hn]

private def eulerAlpha (α y : ℝ) : ℝ :=
  ∏ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime, (1 - (p : ℝ) ^ (-α))⁻¹

private lemma eulerAlpha_pos {α : ℝ} (hα : 0 < α) (y : ℝ) : 0 < eulerAlpha α y := by
  unfold eulerAlpha
  refine Finset.prod_pos fun p hp => ?_
  have hp' : (1 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hpow : (p : ℝ) ^ (-α) < 1 := by
    rw [Real.rpow_neg hp0.le]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hp' hα)
  exact inv_pos.mpr (by linarith)

private lemma eulerAlpha_eq_exp {α : ℝ} (hα : 0 < α) (y : ℝ) :
    eulerAlpha α y =
      Real.exp (∑ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime,
        -Real.log (1 - (p : ℝ) ^ (-α))) := by
  unfold eulerAlpha
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp' : (1 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hpow : (p : ℝ) ^ (-α) < 1 := by
    rw [Real.rpow_neg hp0.le]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hp' hα)
  have hpos : 0 < 1 - (p : ℝ) ^ (-α) := by linarith
  rw [Real.exp_neg, Real.exp_log hpos]

private lemma smooth_rpow_sum_le {α y : ℝ} (hα : 0 < α) (hy : 0 ≤ y)
    (T : Finset ℕ) (hT : ∀ n ∈ T, 1 ≤ n ∧ smoothPred y n) :
    ∑ n ∈ T, (n : ℝ) ^ (-α) ≤ eulerAlpha α y := by
  classical
  set f : ℕ →*₀ ℝ := rpowMulHom α with hf
  have hf0 : ∀ n : ℕ, 0 ≤ f n := by
    intro n
    by_cases hn : n = 0
    · simp [hf, hn]
    · rw [hf, rpowMulHom_apply_of_ne α hn]
      exact Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hfprime : ∀ p : ℕ, p.Prime → f p < 1 := by
    intro p hp
    have hp2 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have hp0 : (0 : ℝ) < p := by linarith
    have hne : p ≠ 0 := hp.ne_zero
    rw [show f p = (p : ℝ) ^ (-α) from by simp [hf, rpowMulHom, hne]]
    rw [Real.rpow_neg hp0.le]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hp2 hα)
  have hHas := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
      (f := f.toMonoidHom) (fun {p} hp => by
        change ‖f p‖ < 1
        rw [Real.norm_of_nonneg (hf0 p)]
        exact hfprime p hp) (⌊y⌋₊ + 1)).2
  have hset : (⌊y⌋₊ + 1).primesBelow = (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime := by
    ext p
    simp only [Nat.primesBelow, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h2.two_le, by omega⟩, h2⟩
    · rintro ⟨⟨_, h1⟩, h2⟩
      exact ⟨by omega, h2⟩
  rw [hset] at hHas
  have hprod : (∏ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime,
      (1 - (f.toMonoidHom : ℕ → ℝ) p)⁻¹) = eulerAlpha α y := by
    unfold eulerAlpha
    refine Finset.prod_congr rfl fun p hp => ?_
    have hne : p ≠ 0 := (Finset.mem_filter.mp hp).2.ne_zero
    have hv : (f.toMonoidHom : ℕ → ℝ) p = (p : ℝ) ^ (-α) := by
      change f p = (p : ℝ) ^ (-α)
      simp [hf, rpowMulHom, hne]
    rw [hv]
  rw [hprod] at hHas
  have hmem : ∀ n ∈ T, n ∈ (⌊y⌋₊ + 1).smoothNumbers := by
    intro n hn
    exact (smoothPred_iff_mem_smoothNumbers hy n).1 (hT n hn).2
  have hcongr : (∑ n ∈ T, (n : ℝ) ^ (-α)) = ∑ n ∈ T, f n := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : n ≠ 0 := by have h := (hT n hn).1; omega
    simp [hf, rpowMulHom, hn0]
  rw [hcongr]
  rw [← Finset.sum_subtype_of_mem (fun n => f n) hmem]
  exact sum_le_hasSum _ (fun i _ => hf0 i) hHas

private lemma smoothCard_le_rpow {α x y : ℝ} (hα : 0 < α) (hx : 0 < x) (hy : 0 ≤ y) :
    smoothCard x y ≤ x ^ α * eulerAlpha α y := by
  classical
  set T : Finset ℕ := (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => smoothPred y n) with hTdef
  have hT : ∀ n ∈ T, 1 ≤ n ∧ smoothPred y n := by
    intro n hn
    rw [hTdef, Finset.mem_filter, Finset.mem_Icc] at hn
    exact ⟨hn.1.1, hn.2⟩
  have hsum := smooth_rpow_sum_le hα hy T hT
  have hcard : smoothCard x y = ∑ n ∈ T, (1 : ℝ) := by
    unfold smoothCard
    change (T.card : ℝ) = ∑ n ∈ T, (1 : ℝ)
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hcard]
  calc ∑ n ∈ T, (1 : ℝ)
      ≤ ∑ n ∈ T, (x / (n : ℝ)) ^ α := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hn1 : 1 ≤ n := (hT n hn).1
        have hnx : (n : ℝ) ≤ x := by
          rw [hTdef, Finset.mem_filter, Finset.mem_Icc] at hn
          exact le_trans (by exact_mod_cast hn.1.2) (Nat.floor_le (by linarith))
        have hpos : 0 < (n : ℝ) := by exact_mod_cast hn1
        have hge1 : 1 ≤ x / (n : ℝ) := (one_le_div hpos).mpr hnx
        exact Real.one_le_rpow hge1 hα.le
    _ = ∑ n ∈ T, (x ^ α * (n : ℝ) ^ (-α)) := by
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn1 : 1 ≤ n := (hT n hn).1
        have hpos : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 0 ≤ n)
        rw [Real.div_rpow hx.le hpos, Real.rpow_neg hpos, div_eq_mul_inv]
    _ = x ^ α * ∑ n ∈ T, (n : ℝ) ^ (-α) := by rw [Finset.mul_sum]
    _ ≤ x ^ α * eulerAlpha α y :=
        mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hx.le _)

private lemma neg_log_one_sub_le_inv_sub_one {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    -Real.log (1 - t) ≤ 1 / (t⁻¹ - 1) := by
  have hpos : 0 < 1 - t := by linarith
  have hinvpos : 0 < (1 - t)⁻¹ := inv_pos.mpr hpos
  have htne : t ≠ 0 := ne_of_gt ht0
  have hlog : -Real.log (1 - t) = Real.log ((1 - t)⁻¹) := by rw [Real.log_inv]
  rw [hlog]
  have hle := Real.log_le_sub_one_of_pos hinvpos
  refine hle.trans ?_
  have h1 : (1 - t)⁻¹ - 1 = t / (1 - t) := by
    field_simp [hpos.ne']
  rw [h1]
  have hden : t⁻¹ - 1 = (1 - t) / t := by
    field_simp [htne]
  rw [hden]
  have h2 : 1 / ((1 - t) / t) = t / (1 - t) := by
    field_simp [hpos.ne']
  rw [h2]

private lemma eulerAlpha_log_le_sum_inv_pow_sub_one {α : ℝ} (hα : 0 < α) (y : ℝ) :
    Real.log (eulerAlpha α y) ≤
      ∑ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime, 1 / ((p : ℝ) ^ α - 1) := by
  rw [eulerAlpha_eq_exp hα y, Real.log_exp]
  refine Finset.sum_le_sum fun p hp => ?_
  have hp' : (1 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have ht0 : 0 < (p : ℝ) ^ (-α) := Real.rpow_pos_of_pos hp0 _
  have ht1 : (p : ℝ) ^ (-α) < 1 := by
    rw [Real.rpow_neg hp0.le]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hp' hα)
  have h := neg_log_one_sub_le_inv_sub_one ht0 ht1
  refine h.trans (le_of_eq ?_)
  have hpowpos : 0 < (p : ℝ) ^ α := Real.rpow_pos_of_pos hp0 _
  have hpowsub : 0 < (p : ℝ) ^ α - 1 := by
    have := Real.one_lt_rpow hp' hα
    linarith
  have htinv : ((p : ℝ) ^ (-α))⁻¹ = (p : ℝ) ^ α := by
    rw [Real.rpow_neg hp0.le, inv_inv]
  rw [htinv]

/-! ## Mertens bounds in the shapes needed below -/

private lemma exists_primeRecip_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 2 ≤ y →
      (∑ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ))
        ≤ Real.log (Real.log y) + C := by
  obtain ⟨C0, hC0, hM⟩ := Selberg.mertens_prime_reciprocal_interval
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C : ℝ := 1 / 2 + C0 / Real.log 2 - Real.log (Real.log 2)
  have hC : 0 < C := by
    have h1 : 0 < C0 / Real.log 2 := div_pos hC0 hlog2
    have h2 : 0 < -Real.log (Real.log 2) := by
      have : Real.log 2 < 1 := by
        rw [Real.log_lt_iff_lt_exp (by norm_num)]
        linarith [Real.exp_one_gt_d9]
      exact neg_pos.mpr (Real.log_neg hlog2 this)
    dsimp [C]; linarith
  refine ⟨C, hC, fun y hy => ?_⟩
  have hN2 : 2 ≤ ⌊y⌋₊ := by
    have : (2 : ℝ) ≤ (⌊y⌋₊ : ℝ) := by
      have hfloor : (2 : ℕ) ≤ ⌊y⌋₊ := Nat.le_floor (by exact_mod_cast hy)
      exact_mod_cast hfloor
    exact_mod_cast this
  have habs := abs_le.mp (hM 2 y (by norm_num) hy)
  have hIoc := habs.2
  norm_num at hIoc
  have hIoc' : (∑ p ∈ (Finset.Ioc 2 ⌊y⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ))
      ≤ Real.log (Real.log y / Real.log 2) + C0 / Real.log 2 := by
    have h := hIoc
    simp only [one_div] at h ⊢
    linarith
  have hsplit : (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime =
      insert 2 ((Finset.Ioc 2 ⌊y⌋₊).filter Nat.Prime) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hp2, hpN⟩, hpp⟩
      by_cases h : p = 2
      · exact Or.inl h
      · exact Or.inr ⟨⟨by omega, hpN⟩, hpp⟩
    · rintro (rfl | ⟨⟨hp2, hpN⟩, hpp⟩)
      · exact ⟨⟨le_refl 2, hN2⟩, Nat.prime_two⟩
      · exact ⟨⟨by omega, hpN⟩, hpp⟩
  have h2not : (2 : ℕ) ∉ (Finset.Ioc 2 ⌊y⌋₊).filter Nat.Prime := by
    simp
  calc (∑ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ))
      = 1 / 2 + ∑ p ∈ (Finset.Ioc 2 ⌊y⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
        rw [hsplit, Finset.sum_insert h2not]
        norm_num
    _ ≤ 1 / 2 + (Real.log (Real.log y / Real.log 2) + C0 / Real.log 2) := by
        linarith [hIoc']
    _ = Real.log (Real.log y) + C := by
        have hy0 : 0 < y := by linarith
        have hlogy : 0 < Real.log y := Real.log_pos (by linarith)
        have hlog_div : Real.log (Real.log y / Real.log 2) =
            Real.log (Real.log y) - Real.log (Real.log 2) :=
          Real.log_div hlogy.ne' hlog2.ne'
        rw [hlog_div]
        dsimp [C]
        ring

private lemma exists_mertensLog_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 2 ≤ y →
      (∑ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime,
          Real.log (p : ℝ) / (p : ℝ)) ≤ Real.log y + C := by
  obtain ⟨C0, hC0, hM⟩ := Selberg.SieveDensity.mertens_first
  refine ⟨C0, hC0, fun y hy => ?_⟩
  have hN2 : 2 ≤ ⌊y⌋₊ := by
    have hfloor : (2 : ℕ) ≤ ⌊y⌋₊ := Nat.le_floor (by exact_mod_cast hy)
    exact_mod_cast hfloor
  have habs := abs_le.mp (hM ⌊y⌋₊ hN2)
  have hle := habs.2
  have hsum_eq : (∑ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime,
      Real.log (p : ℝ) / (p : ℝ)) = Selberg.SieveDensity.mertensLogSum ⌊y⌋₊ := by
    unfold Selberg.SieveDensity.mertensLogSum
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h2, hN⟩, hp⟩; exact ⟨⟨by omega, hN⟩, hp⟩
    · rintro ⟨⟨h1, hN⟩, hp⟩; exact ⟨⟨hp.two_le, hN⟩, hp⟩
  rw [hsum_eq]
  have hfloor_le : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hlog_le : Real.log (⌊y⌋₊ : ℝ) ≤ Real.log y :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < ⌊y⌋₊)) hfloor_le
  linarith

private lemma chebyshevTheta_le_real (y : ℝ) (hy : 0 ≤ y) :
    (∑ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime, Real.log (p : ℝ))
      ≤ Real.log 4 * y := by
  have h := Selberg.SieveDensity.chebyshevTheta_le ⌊y⌋₊
  have heq : (∑ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime, Real.log (p : ℝ)) =
      Selberg.SieveDensity.chebyshevTheta ⌊y⌋₊ := by
    unfold Selberg.SieveDensity.chebyshevTheta
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h2, hN⟩, hp⟩; exact ⟨⟨by omega, hN⟩, hp⟩
    · rintro ⟨⟨h1, hN⟩, hp⟩; exact ⟨⟨hp.two_le, hN⟩, hp⟩
  rw [heq]
  have hfloor : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy
  calc (Selberg.SieveDensity.chebyshevTheta ⌊y⌋₊)
      ≤ (⌊y⌋₊ : ℝ) * Real.log 4 := h
    _ ≤ y * Real.log 4 := mul_le_mul_of_nonneg_right hfloor (Real.log_nonneg (by norm_num))
    _ = Real.log 4 * y := by ring

private lemma rpow_le_one_add_mul {u t : ℝ} (hu : 1 ≤ u) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    u ^ t ≤ 1 + t * (u - 1) := by
  rcases eq_or_lt_of_le hu with rfl | hul
  · simp
  have hu0 : 0 < u := by linarith
  have hs : 0 ≤ Real.log u := Real.log_nonneg hu
  rw [Real.rpow_def_of_pos hu0, mul_comm]
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log u))
    (by linarith : (0 : ℝ) ≤ 1 - t) ht0 (by ring)
  have hconv' : Real.exp (t * Real.log u) ≤ 1 - t + t * u := by
    simpa [smul_eq_mul, Real.exp_log hu0] using hconv
  calc Real.exp (t * Real.log u) ≤ 1 - t + t * u := hconv'
    _ = 1 + t * (u - 1) := by ring

private lemma sum_rpow_neg_le_integral {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≠ 1)
    {N : ℕ} (hN : 2 ≤ N) :
    (∑ n ∈ Finset.Icc 2 N, (n : ℝ) ^ (-β)) ≤
      ((N : ℝ) ^ (1 - β) - 1) / (1 - β) := by
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-β)) (Set.Icc (1 : ℝ) (1 + (N - 1 : ℕ))) := by
    intro x hx y hy hxy
    have hx0 : 0 < x := by have := hx.1; linarith
    exact Real.rpow_le_rpow_of_nonpos hx0 hxy (by linarith : -β ≤ 0)
  have hsum := hanti.sum_le_integral (x₀ := 1) (a := N - 1)
  have hIcc : Finset.Icc 2 N = (Finset.range (N - 1)).image (fun i => i + 2) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hn
      refine ⟨n - 2, by omega, ?_⟩
      omega
    · rintro ⟨i, hi, rfl⟩
      omega
  have hinj : Function.Injective (fun i : ℕ => i + 2) := by
    intro i j h
    exact Nat.add_right_cancel h
  have hcast : (1 : ℝ) + ((N - 1 : ℕ) : ℝ) = (N : ℝ) := by
    have h : N - 1 + 1 = N := Nat.sub_add_cancel (by omega)
    have h2 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast h
    linarith
  have hsum' : (∑ n ∈ Finset.Icc 2 N, (n : ℝ) ^ (-β)) ≤
      ∫ x in (1 : ℝ)..(N : ℝ), x ^ (-β) := by
    calc (∑ n ∈ Finset.Icc 2 N, (n : ℝ) ^ (-β))
        = ∑ i ∈ Finset.range (N - 1), (((i + 2 : ℕ)) : ℝ) ^ (-β) := by
            rw [hIcc, Finset.sum_image (fun i _ j _ h => hinj h)]
      _ = ∑ i ∈ Finset.range (N - 1), ((1 : ℝ) + ((i + 1 : ℕ) : ℝ)) ^ (-β) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            congr 1
            push_cast
            ring
      _ ≤ ∫ x in (1 : ℝ)..(1 + ((N - 1 : ℕ) : ℝ)), x ^ (-β) := hsum
      _ = ∫ x in (1 : ℝ)..(N : ℝ), x ^ (-β) := by rw [hcast]
  have hint : (∫ x in (1 : ℝ)..(N : ℝ), x ^ (-β)) = ((N : ℝ) ^ (1 - β) - 1) / (1 - β) := by
    have hNe : 0 ∉ Set.uIcc (1 : ℝ) (N : ℝ) := by
      rw [Set.uIcc_of_le (by exact_mod_cast (by omega : 1 ≤ N))]
      simp
    rw [integral_rpow (Or.inr ⟨by intro h; exact hβ1 (by linarith), hNe⟩)]
    have hexp : -β + 1 = 1 - β := by ring
    rw [hexp]
    simp
  rw [hint] at hsum'
  exact hsum'

private lemma sum_rpow_neg_le_of_lt_one {β : ℝ} (hβ0 : 0 < β) (hβlt : β < 1)
    {N : ℕ} (hN : 2 ≤ N) :
    (∑ n ∈ Finset.Icc 2 N, (n : ℝ) ^ (-β)) ≤ (N : ℝ) ^ (1 - β) / (1 - β) := by
  have h := sum_rpow_neg_le_integral hβ0 (ne_of_lt hβlt) hN
  have hden : 0 < 1 - β := by linarith
  have hpow : 0 ≤ (N : ℝ) ^ (1 - β) := Real.rpow_nonneg (by positivity) _
  have hnum : (N : ℝ) ^ (1 - β) - 1 ≤ (N : ℝ) ^ (1 - β) := by linarith
  refine h.trans ?_
  exact div_le_div_of_nonneg_right hnum hden.le

private lemma sum_rpow_neg_le_of_one_lt {β : ℝ} (hβ1 : 1 < β) {N : ℕ} (hN : 2 ≤ N) :
    (∑ n ∈ Finset.Icc 2 N, (n : ℝ) ^ (-β)) ≤ 1 / (β - 1) := by
  have h := sum_rpow_neg_le_integral (by linarith) (ne_of_gt hβ1) hN
  have hpow : 0 ≤ (N : ℝ) ^ (1 - β) := Real.rpow_nonneg (by positivity) _
  have heq : ((N : ℝ) ^ (1 - β) - 1) / (1 - β) = (1 - (N : ℝ) ^ (1 - β)) / (β - 1) := by
    have hne : (1 - β) ≠ 0 := by linarith
    have hne2 : β - 1 ≠ 0 := by linarith
    field_simp [hne, hne2]
    ring
  rw [heq] at h
  have hden : 0 < β - 1 := by linarith
  have hnum : 1 - (N : ℝ) ^ (1 - β) ≤ 1 := by linarith
  exact h.trans (div_le_div_of_nonneg_right hnum hden.le)

/-! ## The two regimes of the Dickman/Rankin estimate -/

private lemma log_ge_four {M : ℝ} (hM : 1000000 ≤ M) : 4 ≤ Real.log M := by
  have hM0 : 0 < M := by linarith
  rw [Real.le_log_iff_exp_le hM0]
  have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
  rw [h4]
  have hpow : (Real.exp 1) ^ 4 ≤ (2.7182818286 : ℝ) ^ 4 :=
    pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 4
  have hnum : (2.7182818286 : ℝ) ^ 4 ≤ 1000000 := by norm_num
  linarith

private lemma log_le_div_eight {M : ℝ} (hM : 1000000 ≤ M) : Real.log M ≤ M / 8 := by
  have hM0 : 0 < M := by linarith
  have hlog_le : Real.log M ≤ 2 * Real.sqrt M := by
    have h := Real.log_le_rpow_div (le_of_lt hM0) (by norm_num : (0 : ℝ) < 1 / 2)
    rw [Real.sqrt_eq_rpow]
    field_simp at h
    linarith
  have hsqrt : Real.sqrt M ≤ M / 16 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hM256 : (256 : ℝ) ≤ M := by linarith
    have hmul : 256 * M ≤ M * M := mul_le_mul_of_nonneg_right hM256 hM0.le
    nlinarith [hmul]
  linarith

private lemma caseA_key {u M s : ℝ} (hM : 1000000 ≤ M) (hu0 : 0 < u)
    (hs : s = M - Real.log u) (hspos : 0 < s) (hslog : Real.log M ≤ s)
    (hslt : s < (2 / 3) * M) :
    (M / s) * (2 : ℝ) ^ (M / s) ≤ u := by
  have hMpos : 0 < M := by linarith
  have hlogM4 : 4 ≤ Real.log M := log_ge_four hM
  have hlogM8 : Real.log M ≤ M / 8 := log_le_div_eight hM
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2lt : Real.log 2 ≤ 0.7 := by linarith [Real.log_two_lt_d9]
  have hlogu : Real.log u = M - s := by linarith
  have hinvpos : 0 < M / s := div_pos hMpos hspos
  have hlog_ratio : Real.log (M / s) ≤ Real.log M := by
    refine Real.log_le_log (div_pos hMpos hspos) ?_
    rw [div_le_iff₀ hspos]
    have hs1 : 1 ≤ s := by linarith
    nlinarith [hMpos, hs1]
  have hratio_le : M / s ≤ M / 4 := by
    have hs4 : 4 ≤ s := le_trans hlogM4 hslog
    rw [div_le_iff₀ hspos]
    nlinarith [hMpos, hs4]
  have hterm2 : (M / s) * Real.log 2 ≤ (M / 4) * 0.7 := by
    have h1 : (M / s) * Real.log 2 ≤ (M / 4) * Real.log 2 :=
      mul_le_mul_of_nonneg_right hratio_le hlog2pos.le
    nlinarith [h1, hlog2lt, hMpos]
  have hgoal : Real.log (M / s) + (M / s) * Real.log 2 ≤ M - s := by
    nlinarith [hlog_ratio, hlogM8, hterm2, hslt]
  have hprod_eq : (M / s) * (2 : ℝ) ^ (M / s) =
      Real.exp (Real.log (M / s) + (M / s) * Real.log 2) := by
    rw [Real.exp_add, Real.exp_log hinvpos, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  rw [hprod_eq]
  calc Real.exp (Real.log (M / s) + (M / s) * Real.log 2)
      ≤ Real.exp (M - s) := Real.exp_le_exp.mpr hgoal
    _ = u := by rw [← hlogu, Real.exp_log hu0]

private lemma log_eulerAlpha_caseA {x y α : ℝ} (hx : 10 ≤ x) (hy2 : 2 ≤ y)
    (hyle : Real.log x ≤ y) (hyx : y ≤ x) (hM : 1000000 ≤ Real.log y)
    (hα0 : 0 < α) (hαlt : α < 2 / 3)
    (hαdef : α = 1 - Real.log (Real.log x / Real.log y) / Real.log y) :
    Real.log (eulerAlpha α y) ≤ 8 * (Real.log x / Real.log y) := by
  have hMpos : 0 < Real.log y := by linarith
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hL0 : 0 < Real.log x := Real.log_pos (by linarith)
  have hLgeM : Real.log y ≤ Real.log x := Real.log_le_log hy0 hyx
  set u : ℝ := Real.log x / Real.log y with hu_def
  have hu_ge : 1 ≤ u := (one_le_div hMpos).mpr hLgeM
  have hu0 : 0 < u := div_pos hL0 hMpos
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2half : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hαlt1 : α < 1 := by linarith
  have hlogM_pos : 0 < Real.log (Real.log y) := Real.log_pos (by linarith)
  have hlogM4 : 4 ≤ Real.log (Real.log y) := log_ge_four hM
  have hMdef : Real.log y = Real.log y := rfl
  -- s = M - log u
  set s : ℝ := Real.log y - Real.log u with hs_def
  have hs_eq : s = α * Real.log y := by
    have h := hαdef
    dsimp [u, s] at h ⊢
    field_simp [hMpos.ne'] at h ⊢
    linarith
  have hspos : 0 < s := by
    have : 0 < α * Real.log y := mul_pos hα0 hMpos
    linarith [hs_eq]
  have halpha_s : α = s / Real.log y := by
    field_simp [hMpos.ne']
    linarith [hs_eq]
  -- s ≥ log log y from log x ≤ y, using log x = u * log y
  have huM : u * Real.log y = Real.log x := by
    dsimp [u]; field_simp [hMpos.ne']
  have hlogL : Real.log (Real.log x) = Real.log u + Real.log (Real.log y) := by
    rw [← huM, Real.log_mul hu0.ne' hMpos.ne']
  have hlogL_le : Real.log (Real.log x) ≤ Real.log y := by
    exact Real.log_le_log hL0 hyle
  have hs_ge_logM : Real.log (Real.log y) ≤ s := by
    dsimp [s]; linarith
  have hs_lt : s < (2 / 3) * Real.log y := by
    have h := hαlt
    rw [halpha_s] at h
    rw [div_lt_iff₀ hMpos] at h
    linarith
  have hkey := caseA_key hM hu0 hs_def hspos hs_ge_logM hs_lt
  have hinvα : (1 : ℝ) / α = Real.log y / s := by
    rw [halpha_s]
    field_simp [hMpos.ne', hspos.ne']
  have hinvN_le_u : (1 / α) * (2 : ℝ) ^ (1 / α) ≤ u := by
    rw [hinvα]
    exact hkey
  have hy_pow : y ^ (1 - α) = u := by
    have h1a : 1 - α = Real.log u / Real.log y := by
      have h := hαdef; dsimp [u] at h; linarith
    rw [h1a, Real.rpow_def_of_pos hy0]
    have hmul : Real.log y * (Real.log u / Real.log y) = Real.log u := by
      field_simp [hMpos.ne']
    rw [hmul, Real.exp_log hu0]
  have hfloor2 : 2 ≤ ⌊y⌋₊ := Nat.le_floor (by exact_mod_cast hy2)
  -- split the prime sum
  set S : Finset ℕ := (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime with hS_def
  have hlog_le := eulerAlpha_log_le_sum_inv_pow_sub_one hα0 y
  have hsplit_sum := (Finset.sum_filter_add_sum_filter_not S (fun p : ℕ => (p : ℝ) ^ α ≤ 2)
    (fun p : ℕ => (1 : ℝ) / ((p : ℝ) ^ α - 1))).symm
  rw [hsplit_sum] at hlog_le
  -- T1 bound
  have hT1_le : (∑ p ∈ S.filter (fun p : ℕ => (p : ℝ) ^ α ≤ 2),
      (1 : ℝ) / ((p : ℝ) ^ α - 1)) ≤ 2 * u := by
    set T1 : Finset ℕ := S.filter (fun p : ℕ => (p : ℝ) ^ α ≤ 2) with hT1_def
    have hterm : ∀ p ∈ T1, (1 : ℝ) / ((p : ℝ) ^ α - 1) ≤ 1 / (α * Real.log 2) := by
      intro p hp
      rw [hT1_def, Finset.mem_filter] at hp
      obtain ⟨hpS, hpαle⟩ := hp
      have hp_prime : p.Prime := (Finset.mem_filter.mp hpS).2
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_prime.two_le
      have hp0 : 0 < (p : ℝ) := by linarith
      have hlogp_ge : Real.log 2 ≤ Real.log (p : ℝ) := Real.log_le_log (by norm_num) hp2
      have hαlog_ge : α * Real.log 2 ≤ α * Real.log (p : ℝ) :=
        mul_le_mul_of_nonneg_left hlogp_ge hα0.le
      have hexp_le : α * Real.log (p : ℝ) ≤ (p : ℝ) ^ α - 1 := by
        have h := Real.add_one_le_exp (α * Real.log (p : ℝ))
        rw [Real.rpow_def_of_pos hp0 α, mul_comm (Real.log (p : ℝ)) α]
        linarith
      have hden_ge : α * Real.log 2 ≤ (p : ℝ) ^ α - 1 := le_trans hαlog_ge hexp_le
      have hαlog2pos : 0 < α * Real.log 2 := mul_pos hα0 hlog2pos
      exact one_div_le_one_div_of_le hαlog2pos hden_ge
    have hsum_le : (∑ p ∈ T1, (1 : ℝ) / ((p : ℝ) ^ α - 1)) ≤
        (T1.card : ℝ) * (1 / (α * Real.log 2)) := by
      calc (∑ p ∈ T1, (1 : ℝ) / ((p : ℝ) ^ α - 1))
          ≤ ∑ p ∈ T1, (1 / (α * Real.log 2)) := Finset.sum_le_sum hterm
        _ = (T1.card : ℝ) * (1 / (α * Real.log 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hN : ((2 : ℝ) ^ (1 / α)) ^ α = 2 := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have h1a : (1 / α) * α = 1 := by field_simp [hα0.ne']
      rw [h1a, Real.rpow_one]
    have hsubset : T1 ⊆ Finset.Icc 2 ⌊(2 : ℝ) ^ (1 / α)⌋₊ := by
      intro p hp
      rw [hT1_def, Finset.mem_filter] at hp
      obtain ⟨hpS, hpαle⟩ := hp
      have hp_prime : p.Prime := (Finset.mem_filter.mp hpS).2
      have hp2 : 2 ≤ p := hp_prime.two_le
      have hple : (p : ℝ) ≤ (2 : ℝ) ^ (1 / α) := by
        have h1 : (p : ℝ) ^ α ≤ ((2 : ℝ) ^ (1 / α)) ^ α := by
          rw [hN]; exact hpαle
        exact (Real.rpow_le_rpow_iff (by positivity) (by positivity) hα0).mp h1
      exact Finset.mem_Icc.mpr ⟨hp2, Nat.le_floor hple⟩
    have hcardNat : T1.card ≤ (Finset.Icc 2 ⌊(2 : ℝ) ^ (1 / α)⌋₊).card :=
      Finset.card_le_card hsubset
    have hcardFloor : (Finset.Icc 2 ⌊(2 : ℝ) ^ (1 / α)⌋₊).card ≤ ⌊(2 : ℝ) ^ (1 / α)⌋₊ := by
      rw [Nat.card_Icc]
      omega
    have hfloorle : ((⌊(2 : ℝ) ^ (1 / α)⌋₊ : ℕ) : ℝ) ≤ (2 : ℝ) ^ (1 / α) :=
      Nat.floor_le (by positivity)
    have hcard : (T1.card : ℝ) ≤ (2 : ℝ) ^ (1 / α) := by
      have hnat : T1.card ≤ ⌊(2 : ℝ) ^ (1 / α)⌋₊ := le_trans hcardNat hcardFloor
      exact le_trans (by exact_mod_cast hnat) hfloorle
    calc (∑ p ∈ T1, (1 : ℝ) / ((p : ℝ) ^ α - 1))
        ≤ (T1.card : ℝ) * (1 / (α * Real.log 2)) := hsum_le
      _ ≤ (2 : ℝ) ^ (1 / α) * (1 / (α * Real.log 2)) := by
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (1 / Real.log 2) * ((1 / α) * (2 : ℝ) ^ (1 / α)) := by
          field_simp [hα0.ne', hlog2pos.ne']
          ring
      _ ≤ (1 / Real.log 2) * u :=
          mul_le_mul_of_nonneg_left hinvN_le_u (by positivity)
      _ ≤ 2 * u := by
          have hinv : 1 / Real.log 2 ≤ 2 := by
            rw [div_le_iff₀ hlog2pos]; linarith
          exact mul_le_mul_of_nonneg_right hinv hu0.le
  -- T2 bound
  have hT2_le : (∑ p ∈ S.filter (fun p : ℕ => ¬ (p : ℝ) ^ α ≤ 2),
      (1 : ℝ) / ((p : ℝ) ^ α - 1)) ≤ 6 * u := by
    set T2 : Finset ℕ := S.filter (fun p : ℕ => ¬ (p : ℝ) ^ α ≤ 2) with hT2_def
    have hterm : ∀ p ∈ T2, (1 : ℝ) / ((p : ℝ) ^ α - 1) ≤ 2 * (p : ℝ) ^ (-α) := by
      intro p hp
      rw [hT2_def, Finset.mem_filter] at hp
      obtain ⟨hpS, hnot⟩ := hp
      have hpαgt : 2 < (p : ℝ) ^ α := lt_of_not_ge hnot
      have hp_prime : p.Prime := (Finset.mem_filter.mp hpS).2
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_prime.two_le
      have hp0 : 0 < (p : ℝ) := by linarith
      have hpospow : 0 < (p : ℝ) ^ α := Real.rpow_pos_of_pos hp0 α
      have hdenge : (p : ℝ) ^ α / 2 ≤ (p : ℝ) ^ α - 1 := by linarith
      have hposhalf : 0 < (p : ℝ) ^ α / 2 := by positivity
      have h1 := one_div_le_one_div_of_le hposhalf hdenge
      calc (1 : ℝ) / ((p : ℝ) ^ α - 1) ≤ 1 / ((p : ℝ) ^ α / 2) := h1
        _ = 2 * (p : ℝ) ^ (-α) := by
            rw [Real.rpow_neg hp0.le]
            field_simp [hpospow.ne']
    have hsum_le : (∑ p ∈ T2, (1 : ℝ) / ((p : ℝ) ^ α - 1)) ≤
        ∑ p ∈ T2, 2 * (p : ℝ) ^ (-α) := Finset.sum_le_sum hterm
    have hsubset : T2 ⊆ S := Finset.filter_subset _ _
    have hpowsum_le : (∑ p ∈ T2, (p : ℝ) ^ (-α)) ≤
        ∑ n ∈ Finset.Icc 2 ⌊y⌋₊, (n : ℝ) ^ (-α) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro p hp
        exact Finset.mem_filter.mp (hsubset hp) |>.1
      · intro n hn _
        exact Real.rpow_nonneg (Nat.cast_nonneg n) _
    have hint := sum_rpow_neg_le_of_lt_one hα0 hαlt1 hfloor2
    have hfloor_le : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le (by linarith)
    have hpow_le : ((⌊y⌋₊ : ℕ) : ℝ) ^ (1 - α) ≤ y ^ (1 - α) :=
      Real.rpow_le_rpow (by positivity) hfloor_le (by linarith)
    have hdenpos1 : 0 < 1 - α := by linarith
    have hsum_pow : (∑ n ∈ Finset.Icc 2 ⌊y⌋₊, (n : ℝ) ^ (-α)) ≤ 3 * u := by
      refine hint.trans ?_
      calc ((⌊y⌋₊ : ℕ) : ℝ) ^ (1 - α) / (1 - α)
          ≤ y ^ (1 - α) / (1 - α) := div_le_div_of_nonneg_right hpow_le hdenpos1.le
        _ = u / (1 - α) := by rw [hy_pow]
        _ = u * (1 / (1 - α)) := by ring
        _ ≤ u * 3 := by
            have h3 : 1 / (1 - α) ≤ 3 := by
              rw [div_le_iff₀ hdenpos1]; linarith
            exact mul_le_mul_of_nonneg_left h3 hu0.le
        _ = 3 * u := by ring
    calc (∑ p ∈ T2, (1 : ℝ) / ((p : ℝ) ^ α - 1))
        ≤ ∑ p ∈ T2, 2 * (p : ℝ) ^ (-α) := hsum_le
      _ = 2 * (∑ p ∈ T2, (p : ℝ) ^ (-α)) := by rw [Finset.mul_sum]
      _ ≤ 2 * (∑ n ∈ Finset.Icc 2 ⌊y⌋₊, (n : ℝ) ^ (-α)) :=
          mul_le_mul_of_nonneg_left hpowsum_le (by norm_num)
      _ ≤ 2 * (3 * u) := mul_le_mul_of_nonneg_left hsum_pow (by norm_num)
      _ = 6 * u := by ring
  calc Real.log (eulerAlpha α y)
      ≤ (∑ p ∈ S.filter (fun p : ℕ => (p : ℝ) ^ α ≤ 2), (1 : ℝ) / ((p : ℝ) ^ α - 1)) +
        (∑ p ∈ S.filter (fun p : ℕ => ¬ (p : ℝ) ^ α ≤ 2), (1 : ℝ) / ((p : ℝ) ^ α - 1)) := hlog_le
    _ ≤ 2 * u + 6 * u := add_le_add hT1_le hT2_le
    _ = 8 * u := by ring

private lemma log_eulerAlpha_caseB {x y α : ℝ} (hx : 10 ≤ x) (hy2 : 2 ≤ y)
    (hyx : y ≤ x) (hM : 1000000 ≤ Real.log y)
    (hαge : (2 / 3 : ℝ) ≤ α) (hαle : α ≤ 1)
    (hαdef : α = 1 - Real.log (Real.log x / Real.log y) / Real.log y) :
    ∃ K : ℝ, 0 < K ∧
      Real.log (eulerAlpha α y) ≤ Real.log (Real.log y) + K +
        K * (Real.log x / Real.log y) := by
  obtain ⟨C1, hC1, hRecip⟩ := exists_primeRecip_upper
  obtain ⟨C2, hC2, hLogSum⟩ := exists_mertensLog_upper
  have hMpos : 0 < Real.log y := by linarith
  have hy0 : 0 < y := by linarith
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < Real.log x := Real.log_pos (by linarith)
  have hLgeM : Real.log y ≤ Real.log x := Real.log_le_log hy0 hyx
  set u : ℝ := Real.log x / Real.log y with hu_def
  have hu_ge : 1 ≤ u := (one_le_div hMpos).mpr hLgeM
  have hu0 : 0 < u := div_pos hL0 hMpos
  have hα0 : 0 < α := by linarith
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hαle1 : α ≤ 1 := hαle
  have hfloor2 : 2 ≤ ⌊y⌋₊ := Nat.le_floor (by exact_mod_cast hy2)
  set S : Finset ℕ := (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime with hS_def
  have hfloor_le : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hlog_le := eulerAlpha_log_le_sum_inv_pow_sub_one hα0 y
  -- decompose 1/(p^α-1) = p^{-α} + diff
  have hdecomp : (∑ p ∈ S, (1 : ℝ) / ((p : ℝ) ^ α - 1)) =
      (∑ p ∈ S, (p : ℝ) ^ (-α)) +
        ∑ p ∈ S, ((1 : ℝ) / ((p : ℝ) ^ α - 1) - (p : ℝ) ^ (-α)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    ring
  -- difference sum bounded
  have hdiff_bound : ∃ C3 : ℝ, 0 < C3 ∧
      (∑ p ∈ S, ((1 : ℝ) / ((p : ℝ) ^ α - 1) - (p : ℝ) ^ (-α))) ≤ C3 := by
    have hlt1 : (2 : ℝ) ^ (-(2 / 3) : ℝ) < 1 := by
      refine Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) ?_
      linarith
    have hbase_pos : 0 < 1 - (2 : ℝ) ^ (-(2 / 3) : ℝ) := by linarith
    let C3 : ℝ := (3 : ℝ) / (1 - (2 : ℝ) ^ (-(2 / 3) : ℝ)) + 1
    have hC3 : 0 < C3 := by positivity
    refine ⟨C3, hC3, ?_⟩
    have hterm : ∀ p ∈ S, (1 : ℝ) / ((p : ℝ) ^ α - 1) - (p : ℝ) ^ (-α) ≤
        (1 / (1 - (2 : ℝ) ^ (-(2 / 3) : ℝ))) * (p : ℝ) ^ (-(2 * α)) := by
      intro p hp
      rw [hS_def, Finset.mem_filter, Finset.mem_Icc] at hp
      obtain ⟨⟨hp2nat, hpN⟩, hp_prime⟩ := hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp2nat
      have hp0 : 0 < (p : ℝ) := by linarith
      have hpα_ge : (2 : ℝ) ^ α ≤ (p : ℝ) ^ α :=
        Real.rpow_le_rpow (by norm_num) hp2 hα0.le
      have hpα_gt1 : 1 < (p : ℝ) ^ α :=
        lt_of_lt_of_le (Real.one_lt_rpow (by norm_num) hα0) hpα_ge
      have hden : 0 < (p : ℝ) ^ α - 1 := by linarith
      have hpneg_le : (p : ℝ) ^ (-α) ≤ (2 : ℝ) ^ (-(2 / 3) : ℝ) := by
        have h1 : (2 : ℝ) ^ (-α) ≤ (2 : ℝ) ^ (-(2 / 3) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        have h2 : (p : ℝ) ^ (-α) ≤ (2 : ℝ) ^ (-α) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith : -α ≤ 0)
        exact h2.trans h1
      have hden_ge : 1 - (2 : ℝ) ^ (-(2 / 3) : ℝ) ≤ 1 - (p : ℝ) ^ (-α) := by linarith
      have hden_pos : 0 < 1 - (p : ℝ) ^ (-α) := by
        have : (p : ℝ) ^ (-α) < 1 := by
          refine Real.rpow_lt_one_of_one_lt_of_neg (by linarith : (1:ℝ) < p) (by linarith)
        linarith
      -- 1/(p^α-1) - p^{-α} = p^{-2α}/(1-p^{-α})
      have hident : (1 : ℝ) / ((p : ℝ) ^ α - 1) - (p : ℝ) ^ (-α) =
          (p : ℝ) ^ (-(2 * α)) / (1 - (p : ℝ) ^ (-α)) := by
        have hpαpos : 0 < (p : ℝ) ^ α := Real.rpow_pos_of_pos hp0 α
        have hpow : (p : ℝ) ^ (-(2 * α)) = ((p : ℝ) ^ α)⁻¹ * ((p : ℝ) ^ α)⁻¹ := by
          rw [show -(2 * α) = (-α) + (-α) by ring, Real.rpow_add hp0, Real.rpow_neg hp0.le]
        rw [hpow]
        have h1 : (p : ℝ) ^ (-α) = ((p : ℝ) ^ α)⁻¹ := Real.rpow_neg hp0.le α
        rw [h1]
        field_simp [hpαpos.ne', hden_pos.ne']
        ring
      rw [hident]
      have hnumpow : 0 ≤ (p : ℝ) ^ (-(2 * α)) := Real.rpow_nonneg hp0.le _
      have hdivle : (p : ℝ) ^ (-(2 * α)) / (1 - (p : ℝ) ^ (-α)) ≤
          (p : ℝ) ^ (-(2 * α)) / (1 - (2 : ℝ) ^ (-(2 / 3) : ℝ)) :=
        div_le_div_of_nonneg_left hnumpow hbase_pos hden_ge
      refine hdivle.trans (le_of_eq ?_)
      rw [one_div]
      exact (mul_comm _ _).symm
    have hsum_term := Finset.sum_le_sum hterm
    have hpow_bound : (∑ p ∈ S, (p : ℝ) ^ (-(2 * α))) ≤ 3 := by
      have hbeta : 1 < 2 * α := by linarith
      have hsub : S ⊆ Finset.Icc 2 ⌊y⌋₊ := by
        intro p hp; exact Finset.mem_filter.mp hp |>.1
      have hle : (∑ p ∈ S, (p : ℝ) ^ (-(2 * α))) ≤
          ∑ n ∈ Finset.Icc 2 ⌊y⌋₊, (n : ℝ) ^ (-(2 * α)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
        intro n hn _
        exact Real.rpow_nonneg (Nat.cast_nonneg n) _
      have hint := sum_rpow_neg_le_of_one_lt hbeta hfloor2
      have h3 : 1 / (2 * α - 1) ≤ 3 := by
        rw [div_le_iff₀ (by linarith : (0 : ℝ) < 2 * α - 1)]
        linarith
      exact hle.trans (hint.trans h3)
    calc (∑ p ∈ S, ((1 : ℝ) / ((p : ℝ) ^ α - 1) - (p : ℝ) ^ (-α)))
        ≤ ∑ p ∈ S, (1 / (1 - (2 : ℝ) ^ (-(2 / 3) : ℝ))) * (p : ℝ) ^ (-(2 * α)) :=
          hsum_term
      _ = (1 / (1 - (2 : ℝ) ^ (-(2 / 3) : ℝ))) * (∑ p ∈ S, (p : ℝ) ^ (-(2 * α))) := by
          rw [Finset.mul_sum]
      _ ≤ (1 / (1 - (2 : ℝ) ^ (-(2 / 3) : ℝ))) * 3 := by
          refine mul_le_mul_of_nonneg_left hpow_bound ?_
          positivity
      _ ≤ C3 := by
          dsimp [C3]
          have heq : (1 / (1 - (2 : ℝ) ^ (-(2 / 3) : ℝ))) * 3 =
              3 / (1 - (2 : ℝ) ^ (-(2 / 3) : ℝ)) := by ring
          linarith
  obtain ⟨C3, hC3pos, hC3bound⟩ := hdiff_bound
  -- sum p^{-α}
  have hsum_pow : (∑ p ∈ S, (p : ℝ) ^ (-α)) ≤
      Real.log (Real.log y) + (1 + C2) * u + C1 := by
    have hterm : ∀ p ∈ S, (p : ℝ) ^ (-α) ≤
        (1 : ℝ) / (p : ℝ) + ((u - 1) / Real.log y) * (Real.log (p : ℝ) / (p : ℝ)) := by
      intro p hp
      rw [hS_def, Finset.mem_filter, Finset.mem_Icc] at hp
      obtain ⟨⟨hp2nat, hpN⟩, hp_prime⟩ := hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp2nat
      have hp0 : 0 < (p : ℝ) := by linarith
      have hp_le_y : (p : ℝ) ≤ y := le_trans (by exact_mod_cast hpN) hfloor_le
      have hlogp_nonneg : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
      have hlogp_le : Real.log (p : ℝ) ≤ Real.log y := Real.log_le_log hp0 hp_le_y
      set t : ℝ := Real.log (p : ℝ) / Real.log y with ht_def
      have ht0 : 0 ≤ t := div_nonneg hlogp_nonneg hMpos.le
      have ht1 : t ≤ 1 := (div_le_one hMpos).mpr hlogp_le
      have hconv := rpow_le_one_add_mul hu_ge ht0 ht1
      have hpow_split : (p : ℝ) ^ (-α) = (p : ℝ) ^ (1 - α) * (p : ℝ)⁻¹ := by
        rw [show -α = (1 - α) + (-1 : ℝ) by ring, Real.rpow_add hp0]
        rw [show (p : ℝ) ^ (-1 : ℝ) = (p : ℝ)⁻¹ from Real.rpow_neg_one (p : ℝ)]
      have h1a : 1 - α = Real.log u / Real.log y := by
        have := hαdef; dsimp [u] at this; linarith
      have hpow_u : (p : ℝ) ^ (1 - α) = u ^ t := by
        rw [h1a, Real.rpow_def_of_pos hp0, Real.rpow_def_of_pos hu0]
        congr 1
        dsimp [t]
        field_simp [hMpos.ne']
        ring
      rw [hpow_split, hpow_u]
      calc u ^ t * (p : ℝ)⁻¹ ≤ (1 + t * (u - 1)) * (p : ℝ)⁻¹ := by
            exact mul_le_mul_of_nonneg_right hconv (by positivity)
        _ = (1 : ℝ) / (p : ℝ) + ((u - 1) / Real.log y) * (Real.log (p : ℝ) / (p : ℝ)) := by
            dsimp [t]
            field_simp [hMpos.ne', hp0.ne']
            ring
    have hsum_le := Finset.sum_le_sum hterm
    have hR1 := hRecip y hy2
    have hR2 := hLogSum y hy2
    have hsum1 : (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ≤ Real.log (Real.log y) + C1 := by
      simpa [hS_def] using hR1
    have hsum2 : (∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ)) ≤ Real.log y + C2 := by
      simpa [hS_def] using hR2
    have hsplit : (∑ p ∈ S, ((1 : ℝ) / (p : ℝ) +
        ((u - 1) / Real.log y) * (Real.log (p : ℝ) / (p : ℝ)))) =
        (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) +
          ((u - 1) / Real.log y) * (∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ)) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    refine hsum_le.trans ?_
    rw [hsplit]
    have hmul_le : ((u - 1) / Real.log y) *
        (∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ)) ≤ ((u - 1) / Real.log y) * (Real.log y + C2) := by
      refine mul_le_mul_of_nonneg_left hsum2 ?_
      have : 0 ≤ u - 1 := by linarith
      positivity
    have hfinal_le : ((u - 1) / Real.log y) * (Real.log y + C2) ≤ u + C2 * u := by
      have h1 : ((u - 1) / Real.log y) * (Real.log y + C2) =
          (u - 1) + (u - 1) * (C2 / Real.log y) := by
        field_simp [hMpos.ne']
        ring
      have h2 : (u - 1) * (C2 / Real.log y) ≤ C2 * u := by
        have hC2le : C2 / Real.log y ≤ C2 := by
          rw [div_le_iff₀ hMpos]
          nlinarith [hC2, hM, hMpos]
        have h3 : (u - 1) * (C2 / Real.log y) ≤ (u - 1) * C2 :=
          mul_le_mul_of_nonneg_left hC2le (by linarith)
        nlinarith [h3, hC2, hu_ge]
      linarith
    nlinarith [hsum1, hmul_le, hfinal_le, hu_ge, hC1]
  let K : ℝ := max 1 (max (C1 + C3) (1 + C2))
  have hKpos : 0 < K := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_left _ _)
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK2 : C1 + C3 ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have hK3 : 1 + C2 ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨K, hKpos, ?_⟩
  have hsum_pow' : (∑ p ∈ S, (p : ℝ) ^ (-α)) ≤ Real.log (Real.log y) + K * u + C1 := by
    have := hsum_pow
    have huK : (1 + C2) * u ≤ K * u := mul_le_mul_of_nonneg_right hK3 hu0.le
    linarith
  have hC3K : C3 ≤ K := by linarith [hK2, hC1]
  have hdiffK : (∑ p ∈ S, ((1 : ℝ) / ((p : ℝ) ^ α - 1) - (p : ℝ) ^ (-α))) ≤ K :=
    le_trans hC3bound hC3K
  refine hlog_le.trans ?_
  rw [hdecomp]
  have hsum_all : (∑ p ∈ S, (p : ℝ) ^ (-α)) +
      (∑ p ∈ S, ((1 : ℝ) / ((p : ℝ) ^ α - 1) - (p : ℝ) ^ (-α))) ≤
      Real.log (Real.log y) + K * u + C1 + K :=
    add_le_add hsum_pow' hdiffK
  have hK2' : C1 ≤ K := by linarith [hK2, hC3pos]
  nlinarith [hsum_all, hK2', hKpos, hu0]

/-! ## Ford's elementary smooth-number estimate (Theorem 2.2 of Ford's notes) -/

private lemma nat_le_two_pow (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ]
      nlinarith [Nat.one_le_pow n 2 (by norm_num), ih]

private lemma real_log_eq_sum_factorization {n : ℕ} (hn : n ≠ 0) :
    Real.log (n : ℝ) =
      ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log (p : ℝ) := by
  have hprod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    rw [← Nat.prod_factorization_eq_prod_primeFactors (fun p e => p ^ e)]
    exact Nat.factorization_prod_pow_eq_self hn
  conv_lhs => rw [← hprod]
  push_cast
  rw [Real.log_prod n.primeFactors (fun p => (p : ℝ) ^ n.factorization p)
    (fun p hp => pow_ne_zero _ (by
      have hne : p ≠ 0 := (Nat.prime_of_mem_primeFactors hp).ne_zero
      exact_mod_cast hne))]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Real.log_pow]

private lemma min_le_rpow_mul {y z α : ℝ} (hy0 : 0 ≤ y) (hz0 : 0 ≤ z)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    min y z ≤ y ^ (1 - α) * z ^ α := by
  rcases le_total y z with hyz | hzy
  · rw [min_eq_left hyz]
    rcases eq_or_lt_of_le hy0 with rfl | hypos
    · positivity
    · have hsplit : y = y ^ (1 - α) * y ^ α := by
        rw [← Real.rpow_add hypos, sub_add_cancel, Real.rpow_one]
      conv_lhs => rw [hsplit]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy0 hyz hα0)
        (Real.rpow_nonneg hy0 _)
  · rw [min_eq_right hzy]
    rcases eq_or_lt_of_le hz0 with rfl | hzpos
    · positivity
    · have hsplit : z = z ^ (1 - α) * z ^ α := by
        rw [← Real.rpow_add hzpos, sub_add_cancel, Real.rpow_one]
      conv_lhs => rw [hsplit]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hz0 hzy (show 0 ≤ 1 - α by linarith))
        (Real.rpow_nonneg hz0 _)

private def smoothFinset (x y : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => smoothPred y n)

private lemma smoothCard_eq (x y : ℝ) : smoothCard x y = (smoothFinset x y).card := rfl

private lemma smoothFinset_card_le_rpow {α x y : ℝ} (hα : 0 < α) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ((smoothFinset x y).card : ℝ) ≤ x ^ α * eulerAlpha α y := by
  rw [← smoothCard_eq]
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · have hempty : smoothFinset 0 y = ∅ := by
      unfold smoothFinset
      have h0 : ⌊(0:ℝ)⌋₊ = 0 := by simp
      rw [h0]; simp
    have hsc0 : smoothCard 0 y = 0 := by
      rw [smoothCard_eq]; simp [hempty]
    rw [hsc0]
    exact mul_nonneg (Real.rpow_nonneg (le_refl 0) _) (eulerAlpha_pos hα y).le
  · exact smoothCard_le_rpow hα hxpos hy

private lemma card_pow_dvd_le_smoothCard {x y : ℝ} (hx : 0 ≤ x) {p j : ℕ}
    (hp : p.Prime) (hj : 1 ≤ j) :
    (((smoothFinset x y).filter (fun n => p ^ j ∣ n)).card) ≤
      (smoothFinset (x / (p : ℝ) ^ j) y).card := by
  classical
  have hpj_pos : 0 < p ^ j := pow_pos hp.pos j
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hpj_rpos : (0 : ℝ) < (p : ℝ) ^ j := by positivity
  refine Finset.card_le_card_of_injOn (fun n : ℕ => n / p ^ j) ?_ ?_
  · intro n hn
    have hn' : n ∈ (smoothFinset x y).filter (fun n => p ^ j ∣ n) := by simpa using hn
    obtain ⟨hnT, hdvd⟩ := Finset.mem_filter.mp hn'
    rw [smoothFinset, Finset.mem_filter, Finset.mem_Icc] at hnT
    obtain ⟨⟨hn1, hnx⟩, hnsm⟩ := hnT
    rw [smoothFinset, Finset.mem_filter, Finset.mem_Icc]
    have hn0 : n ≠ 0 := by omega
    have hmul : p ^ j * (n / p ^ j) = n := Nat.mul_div_cancel' hdvd
    have hm1 : 1 ≤ n / p ^ j := by
      by_contra h
      have h0 : n / p ^ j = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_le h)
      rw [h0, mul_zero] at hmul
      omega
    have hm_le : n / p ^ j ≤ ⌊x / (p : ℝ) ^ j⌋₊ := by
      refine Nat.le_floor ?_
      have hnreal : (n : ℝ) ≤ x := le_trans (by exact_mod_cast hnx) (Nat.floor_le hx)
      have hmulr : (n : ℝ) = ((n / p ^ j : ℕ) : ℝ) * (p : ℝ) ^ j := by
        have := congrArg (fun k : ℕ => (k : ℝ)) hmul
        push_cast at this
        linarith [this]
      have hle_mul : ((n / p ^ j : ℕ) : ℝ) * (p : ℝ) ^ j ≤ x := by
        rw [← hmulr]; exact hnreal
      exact (le_div_iff₀ hpj_rpos).mpr hle_mul
    have hmsm : smoothPred y (n / p ^ j) := by
      intro q hq hqm
      apply hnsm q hq
      have hmdvd : n / p ^ j ∣ n := ⟨p ^ j, by rw [mul_comm]; exact hmul.symm⟩
      exact dvd_trans hqm hmdvd
    exact ⟨⟨hm1, hm_le⟩, hmsm⟩
  · intro a ha b hb hab
    have ha' : a ∈ (smoothFinset x y).filter (fun n => p ^ j ∣ n) := by simpa using ha
    have hb' : b ∈ (smoothFinset x y).filter (fun n => p ^ j ∣ n) := by simpa using hb
    obtain ⟨haT, hadvd⟩ := Finset.mem_filter.mp ha'
    obtain ⟨hbT, hbdvd⟩ := Finset.mem_filter.mp hb'
    have h1 : p ^ j * (a / p ^ j) = a := Nat.mul_div_cancel' hadvd
    have h2 : p ^ j * (b / p ^ j) = b := Nat.mul_div_cancel' hbdvd
    change a / p ^ j = b / p ^ j at hab
    rw [← h1, ← h2, hab]

private lemma ford_k1_bound {x y α : ℝ} (hx : 0 < x) (hy2 : 2 ≤ y) (hα0 : 0 < α)
    (hαle : α ≤ 1)
    (hαdef : α = 1 - Real.log (Real.log x / Real.log y) / Real.log y)
    (hMpos : 0 < Real.log y) (hu0 : 0 < Real.log x / Real.log y) :
    (∑ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime,
        ∑ n ∈ smoothFinset x y,
          if (p : ℕ) ∣ n then Real.log (p : ℝ) else 0)
      ≤ Real.log 4 * (Real.log x / Real.log y) * x ^ α * eulerAlpha α y := by
  classical
  set S : Finset ℕ := (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime with hS_def
  set T : Finset ℕ := smoothFinset x y with hT_def
  set u : ℝ := Real.log x / Real.log y with hu_def
  have hu_eq : y ^ (1 - α) = u := by
    have h1a : 1 - α = Real.log u / Real.log y := by
      have := hαdef; dsimp [u] at this; linarith
    rw [h1a, Real.rpow_def_of_pos (by linarith)]
    have : Real.log y * (Real.log u / Real.log y) = Real.log u := by
      field_simp [hMpos.ne']
    rw [this, Real.exp_log hu0]
  have hfloor_le : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le (by linarith)
  -- convert to a double sum and swap
  have hswap : (∑ p ∈ S, ∑ n ∈ T,
        if (p : ℕ) ∣ n then Real.log (p : ℝ) else 0) =
      ∑ n ∈ T, ∑ p ∈ S, (if (p : ℕ) ∣ n then Real.log (p : ℝ) else 0) := by
    rw [Finset.sum_comm]
  -- pair bijection
  have hbij : (∑ n ∈ T, ∑ p ∈ S, (if (p : ℕ) ∣ n then Real.log (p : ℝ) else 0)) =
      ∑ m ∈ T, ∑ p ∈ S,
        (if (p : ℝ) ≤ x / (m : ℝ) then Real.log (p : ℝ) else 0) := by
    have hA_sum : (∑ n ∈ T, ∑ p ∈ S, (if (p : ℕ) ∣ n then Real.log (p : ℝ) else 0)) =
        ∑ q ∈ (T.product S).filter (fun q : ℕ × ℕ => q.2 ∣ q.1),
          (if q.2 ∣ q.1 then Real.log (q.2 : ℝ) else 0) := by
      rw [← Finset.sum_product T S (fun q : ℕ × ℕ =>
        if q.2 ∣ q.1 then Real.log (q.2 : ℝ) else 0)]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun q hq => ?_
      by_cases h : q.2 ∣ q.1 <;> simp [h]
    have hB_sum : (∑ m ∈ T, ∑ p ∈ S,
        (if (p : ℝ) ≤ x / (m : ℝ) then Real.log (p : ℝ) else 0)) =
        ∑ q ∈ (T.product S).filter (fun q : ℕ × ℕ => (q.2 : ℝ) ≤ x / (q.1 : ℝ)),
          (if (q.2 : ℝ) ≤ x / (q.1 : ℝ) then Real.log (q.2 : ℝ) else 0) := by
      rw [← Finset.sum_product T S (fun q : ℕ × ℕ =>
        if (q.2 : ℝ) ≤ x / (q.1 : ℝ) then Real.log (q.2 : ℝ) else 0)]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun q hq => ?_
      by_cases h : (q.2 : ℝ) ≤ x / (q.1 : ℝ) <;> simp [h]
    rw [hA_sum, hB_sum]
    refine Finset.sum_bij (fun q _ => (q.1 / q.2, q.2)) ?hmem ?hinj ?hsurj ?hval
    · intro q hq
      obtain ⟨hqprod, hdvd⟩ := Finset.mem_filter.mp hq
      obtain ⟨hnT, hpS⟩ := Finset.mem_product.mp hqprod
      rw [hT_def] at hnT
      rw [smoothFinset, Finset.mem_filter, Finset.mem_Icc] at hnT
      obtain ⟨⟨hn1, hnx⟩, hnsm⟩ := hnT
      have hpprime : Nat.Prime q.2 := (Finset.mem_filter.mp hpS).2
      have hp2 : 2 ≤ q.2 := hpprime.two_le
      have hn0 : q.1 ≠ 0 := by omega
      have hmul : q.2 * (q.1 / q.2) = q.1 := Nat.mul_div_cancel' hdvd
      have hm1 : 1 ≤ q.1 / q.2 := by
        by_contra h
        have h0 : q.1 / q.2 = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_le h)
        rw [h0, mul_zero] at hmul
        omega
      have hmsm : smoothPred y (q.1 / q.2) := by
        intro r hr hrm
        apply hnsm r hr
        have hrvd : q.1 / q.2 ∣ q.1 := ⟨q.2, by rw [mul_comm]; exact hmul.symm⟩
        exact dvd_trans hrm hrvd
      have hmlt : q.1 / q.2 ≤ ⌊x⌋₊ :=
        le_trans (Nat.div_le_self _ _) hnx
      have hpS' := hpS
      have hple_y : (q.2 : ℝ) ≤ y := by
        have h1 : q.2 ≤ ⌊y⌋₊ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hpS).1).2
        exact le_trans (by exact_mod_cast h1) hfloor_le
      have hcond : (q.2 : ℝ) ≤ x / ((q.1 / q.2 : ℕ) : ℝ) := by
        have hm_pos : (0 : ℝ) < (q.1 / q.2 : ℕ) := by exact_mod_cast hm1
        rw [le_div_iff₀ hm_pos]
        have hmulr : ((q.1 / q.2 : ℕ) : ℝ) * (q.2 : ℝ) = (q.1 : ℝ) := by
          have := congrArg (fun k : ℕ => (k : ℝ)) hmul
          push_cast at this
          linarith [this]
        have hnxr : (q.1 : ℝ) ≤ x := le_trans (by exact_mod_cast hnx) (Nat.floor_le (by linarith))
        nlinarith [hmulr, hnxr]
      rw [Finset.mem_filter]
      constructor
      · change (q.1 / q.2, q.2) ∈ T.product S
        refine Finset.mem_product.mpr ⟨?_, hpS⟩
        change q.1 / q.2 ∈ smoothFinset x y
        rw [smoothFinset, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hm1, hmlt⟩, hmsm⟩
      · exact hcond
    · intro a ha b hb hab
      obtain ⟨haprod, hadvd⟩ := Finset.mem_filter.mp ha
      obtain ⟨hbprod, hbdvd⟩ := Finset.mem_filter.mp hb
      obtain ⟨haT, haS⟩ := Finset.mem_product.mp haprod
      obtain ⟨hbT, hbS⟩ := Finset.mem_product.mp hbprod
      have h1 : a.2 * (a.1 / a.2) = a.1 := Nat.mul_div_cancel' hadvd
      have h2 : b.2 * (b.1 / b.2) = b.1 := Nat.mul_div_cancel' hbdvd
      have hprod := congrArg (fun q : ℕ × ℕ => q.2) hab
      have hquot := congrArg (fun q : ℕ × ℕ => q.1) hab
      simp only at hprod hquot
      apply Prod.ext
      · calc a.1 = a.2 * (a.1 / a.2) := h1.symm
          _ = b.2 * (b.1 / b.2) := by rw [hquot, hprod]
          _ = b.1 := h2
      · exact hprod
    · intro q hq
      obtain ⟨hqprod, hcond⟩ := Finset.mem_filter.mp hq
      obtain ⟨hmT, hpS⟩ := Finset.mem_product.mp hqprod
      rw [hT_def] at hmT
      rw [smoothFinset, Finset.mem_filter, Finset.mem_Icc] at hmT
      obtain ⟨⟨hm1, hmx⟩, hmsm⟩ := hmT
      have hpprime : Nat.Prime q.2 := (Finset.mem_filter.mp hpS).2
      have hp2 : 2 ≤ q.2 := hpprime.two_le
      have hm0 : q.1 ≠ 0 := by omega
      have hle : (q.2 : ℝ) * (q.1 : ℝ) ≤ x := by
        have hm_pos : (0 : ℝ) < (q.1 : ℝ) := by exact_mod_cast hm1
        exact (le_div_iff₀ hm_pos).mp hcond
      have hprod_le : q.2 * q.1 ≤ ⌊x⌋₊ := by
        refine Nat.le_floor ?_
        push_cast
        exact hle
      have hTmem : q.2 * q.1 ∈ T := by
        rw [hT_def, smoothFinset, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨?_, hprod_le⟩, ?_⟩
        · nlinarith [hp2, hm1]
        · intro r hr hrdvd
          rcases (Nat.Prime.dvd_mul hr).mp hrdvd with h | h
          · have hrq : r = q.2 := (Nat.prime_dvd_prime_iff_eq hr hpprime).mp h
            rw [hrq]
            exact le_trans (by exact_mod_cast (Finset.mem_Icc.mp
              (Finset.mem_filter.mp hpS).1).2) hfloor_le
          · exact hmsm r hr h
      have hSmem : q.2 ∈ S := hpS
      have hdvd : q.2 ∣ q.2 * q.1 := ⟨q.1, by ring⟩
      refine ⟨(q.2 * q.1, q.2), ?_, ?_⟩
      · rw [Finset.mem_filter]
        exact ⟨Finset.mem_product.mpr ⟨hTmem, hSmem⟩, hdvd⟩
      · ext
        · simp only
          -- q.1 / q.2 * q.2? map gives ((q.2*q.1)/q.2, q.2)
          have hdiv : q.2 * q.1 / q.2 = q.1 := Nat.mul_div_cancel_left q.1 hpprime.pos
          simp [hdiv]
        · simp
    · intro q hq
      obtain ⟨hqprod, hdvd⟩ := Finset.mem_filter.mp hq
      obtain ⟨hnT, hpS⟩ := Finset.mem_product.mp hqprod
      rw [hT_def] at hnT
      rw [smoothFinset, Finset.mem_filter, Finset.mem_Icc] at hnT
      obtain ⟨⟨hn1, hnx⟩, hnsm⟩ := hnT
      have hq2prime : Nat.Prime q.2 := (Finset.mem_filter.mp hpS).2
      have hmul : q.2 * (q.1 / q.2) = q.1 := Nat.mul_div_cancel' hdvd
      have hm1 : 1 ≤ q.1 / q.2 := by
        by_contra h
        have h0 : q.1 / q.2 = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_le h)
        rw [h0, mul_zero] at hmul
        omega
      have hm_pos : (0 : ℝ) < (q.1 / q.2 : ℕ) := by exact_mod_cast hm1
      have hmulr : ((q.1 / q.2 : ℕ) : ℝ) * (q.2 : ℝ) = (q.1 : ℝ) := by
        have := congrArg (fun k : ℕ => (k : ℝ)) hmul
        push_cast at this
        linarith [this]
      have hnxr : (q.1 : ℝ) ≤ x := le_trans (by exact_mod_cast hnx) (Nat.floor_le (by linarith))
      have hcond : (q.2 : ℝ) ≤ x / (q.1 / q.2 : ℕ) := by
        rw [le_div_iff₀ hm_pos]
        nlinarith [hmulr, hnxr]
      rw [if_pos hdvd, if_pos hcond]
  -- bound the B sum using theta
  have hB_bound : (∑ m ∈ T, ∑ p ∈ S,
      (if (p : ℝ) ≤ x / (m : ℝ) then Real.log (p : ℝ) else 0))
      ≤ Real.log 4 * u * x ^ α * eulerAlpha α y := by
    have hfix : ∀ m ∈ T, (∑ p ∈ S,
        (if (p : ℝ) ≤ x / (m : ℝ) then Real.log (p : ℝ) else 0))
        ≤ Real.log 4 * u * x ^ α * (m : ℝ) ^ (-α) := by
      intro m hm
      rw [hT_def, smoothFinset, Finset.mem_filter, Finset.mem_Icc] at hm
      obtain ⟨⟨hm1, hmx⟩, hmsm⟩ := hm
      have hm0 : 0 < (m : ℝ) := by exact_mod_cast hm1
      have hmreal : (m : ℝ) ≤ x := le_trans (by exact_mod_cast hmx) (Nat.floor_le (by linarith))
      have hsum_filter : (∑ p ∈ S,
          (if (p : ℝ) ≤ x / (m : ℝ) then Real.log (p : ℝ) else 0)) =
          ∑ p ∈ (Finset.filter (fun p : ℕ => (p : ℝ) ≤ x / (m : ℝ)) S), Real.log (p : ℝ) :=
        (Finset.sum_filter (p := fun p : ℕ => (p : ℝ) ≤ x / (m : ℝ))
          (f := fun p : ℕ => Real.log (p : ℝ))).symm
      rw [hsum_filter]
      set z := x / (m : ℝ)
      have hz0 : 0 ≤ z := by positivity
      have hsm_bound : (∑ p ∈ (Finset.filter (fun p : ℕ => (p : ℝ) ≤ z) S), Real.log (p : ℝ))
          ≤ ∑ p ∈ (Finset.Icc 2 ⌊min y z⌋₊).filter Nat.Prime, Real.log (p : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro p hp
          rw [Finset.mem_filter] at hp
          obtain ⟨hpS, hpz⟩ := hp
          rw [hS_def, Finset.mem_filter, Finset.mem_Icc] at hpS
          rw [Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨hpS.1.1, ?_⟩, hpS.2⟩
          refine Nat.le_floor ?_
          exact le_min (le_trans (by exact_mod_cast hpS.1.2) hfloor_le)
            (le_trans (by exact_mod_cast (Nat.le_floor hpz)) (Nat.floor_le hz0))
        · intro p hp _
          exact Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)
      -- fix the coefficient bound above separately
      have htheta := chebyshevTheta_le_real (min y z) (le_min (by linarith) hz0)
      have hmin := min_le_rpow_mul (y := y) (z := z) (α := α)
        (by linarith) hz0 hα0.le hαle
      have hzpow : z ^ α = x ^ α * (m : ℝ) ^ (-α) := by
        dsimp [z]
        rw [Real.div_rpow (by linarith) hm0.le, Real.rpow_neg hm0.le, div_eq_mul_inv]
      have hstep : (∑ p ∈ (Finset.filter (fun p : ℕ => (p : ℝ) ≤ z) S), Real.log (p : ℝ))
          ≤ Real.log 4 * u * x ^ α * (m : ℝ) ^ (-α) := by
        calc _ ≤ ∑ p ∈ (Finset.Icc 2 ⌊min y z⌋₊).filter Nat.Prime, Real.log (p : ℝ) := hsm_bound
          _ ≤ Real.log 4 * min y z := htheta
          _ ≤ Real.log 4 * (y ^ (1 - α) * z ^ α) :=
              mul_le_mul_of_nonneg_left hmin (Real.log_nonneg (by norm_num))
          _ = Real.log 4 * u * x ^ α * (m : ℝ) ^ (-α) := by
              rw [hu_eq, hzpow]
              ring
      exact hstep
    have hsum_fix := Finset.sum_le_sum hfix
    have hsum_m : (∑ m ∈ T, Real.log 4 * u * x ^ α * (m : ℝ) ^ (-α)) =
        Real.log 4 * u * x ^ α * ∑ m ∈ T, (m : ℝ) ^ (-α) := by
      rw [Finset.mul_sum]
    rw [hsum_m] at hsum_fix
    have hT_smooth : ∀ m ∈ T, 1 ≤ m ∧ smoothPred y m := by
      intro m hm
      rw [hT_def, smoothFinset, Finset.mem_filter, Finset.mem_Icc] at hm
      exact ⟨hm.1.1, hm.2⟩
    have hpow := smooth_rpow_sum_le hα0 (by linarith) T hT_smooth
    have hcoeff_nonneg : 0 ≤ Real.log 4 * u * x ^ α := by
      have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      have hu_pos' : 0 < u := hu0
      have : 0 ≤ x ^ α := Real.rpow_nonneg (by linarith) _
      positivity
    calc _ ≤ Real.log 4 * u * x ^ α * ∑ m ∈ T, (m : ℝ) ^ (-α) := hsum_fix
      _ ≤ Real.log 4 * u * x ^ α * eulerAlpha α y :=
          mul_le_mul_of_nonneg_left hpow hcoeff_nonneg
  rw [hswap, hbij]
  exact hB_bound
