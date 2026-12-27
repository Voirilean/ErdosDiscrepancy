import Mathlib
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.Defs

noncomputable section
open scoped BigOperators Classical
open Real
namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-- Copy of the statement pinned for card `M02D6C2A1CBE` (without `0 < P`). -/
def TestLemma42Statement : Prop :=
  ∀ (k h t L : ℕ) (η P R : ℝ),
    60 ≤ k → h ≤ k → t + h = k + 1 → 6 * t ≤ k → 1 ≤ L → L ≤ h / 2 →
    0 < η → η ≤ 2 / (3 * (h : ℝ)) → R = P ^ η → (2 / η) ^ 3 ≤ R →
    (∀ Q : ℝ, P ^ ((1 : ℝ) / 3) ≤ Q → Q ≤ P →
      Q ^ ((1 : ℝ) / 2) ≤ ((VKSmoothSet Q R).card : ℝ)) →
    (VKIncompleteCount (L * t) k h (VKSmoothSet P R) : ℝ) ≤
      (10 * η) ^ ((t : ℝ) * (L : ℝ) *
          ((1 / η + (h : ℝ)) * VKAlpha h ^ ((L : ℝ) - 1) - (h : ℝ))) *
        VKC k h L t η P *
        (Real.exp 2 * R) ^ ((t : ℝ) / 2 * (L : ℝ) * ((L : ℝ) - 1)) *
        P ^ (2 * (L : ℝ) * (t : ℝ) - ((t : ℝ) / 2) * ((h : ℝ) + (k : ℝ)) +
          VKDelta h t L)

private lemma vkIncompleteCount_empty_of_pos {s : ℕ} (hs : 0 < s) (k h : ℕ) :
    VKIncompleteCount s k h ∅ = 0 := by
  classical
  unfold VKIncompleteCount
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun xy => ?_⟩
  have hi : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  obtain ⟨i⟩ := hi
  have hmem : ((xy.1.1 i : ℕ)) ∈ (∅ : Finset ℕ) := (xy.1.1 i).2
  exact absurd hmem (Finset.not_mem_empty _)

theorem not_testLemma42Statement : ¬ TestLemma42Statement := by
  intro H
  set η : ℝ := 1 / 90
  set P : ℝ := -(Real.exp 9000)
  set R : ℝ := Real.exp 100 * Real.cos (Real.pi / 90)
  have hηpos : 0 < η := by norm_num [η]
  have hηle : η ≤ 2 / (3 * (60 : ℝ)) := by norm_num [η]
  have hPneg : P < 0 := by
    have : 0 < Real.exp 9000 := Real.exp_pos _
    simp only [P]; linarith
  have hPne : P ≠ 0 := ne_of_lt hPneg
  have hPle : P ≤ 0 := le_of_lt hPneg
  have hlogP : Real.log P = 9000 := by
    have h1 : |P| = Real.exp 9000 := by
      simp only [P]
      rw [abs_neg, abs_of_pos (Real.exp_pos 9000)]
    rw [← Real.log_abs P, h1, Real.log_exp]
  have hcos90 : (1 / 2 : ℝ) ≤ Real.cos (Real.pi / 90) := by
    have h1 : Real.cos (Real.pi / 3) ≤ Real.cos (Real.pi / 90) := by
      apply Real.cos_le_cos_of_nonneg_of_le_pi (x := Real.pi / 90) (y := Real.pi / 3)
      · positivity
      · nlinarith [Real.pi_pos]
      · nlinarith [Real.pi_pos]
    simpa [Real.cos_pi_div_three] using h1
  have hRpos : 0 < R := by
    simp only [R]
    exact mul_pos (Real.exp_pos _) (lt_of_lt_of_le (by norm_num) hcos90)
  have hReq : R = P ^ η := by
    rw [Real.rpow_def_of_nonpos hPle]
    rw [if_neg hPne]
    rw [hlogP]
    have h1 : (9000 : ℝ) * η = 100 := by norm_num [η]
    have h2 : η * Real.pi = Real.pi / 90 := by norm_num [η]; ring
    rw [h1, h2]
  have hRmin : (2 / η) ^ 3 ≤ R := by
    have h2powge : (2 : ℝ) ^ 100 ≤ Real.exp 100 := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp 1
        norm_num at this
        linarith
      have hpow : (2 : ℝ) ^ 100 ≤ (Real.exp 1) ^ 100 :=
        pow_le_pow_left₀ (by norm_num) h2e 100
      have hexp : Real.exp 100 = (Real.exp 1) ^ 100 := by
        have h := Real.exp_nat_mul (x := (1 : ℝ)) (n := 100)
        simpa using h
      rw [hexp]
      exact hpow
    have hstep : (2 / η) ^ 3 ≤ (2 : ℝ) ^ 100 * (1 / 2) := by norm_num [η]
    calc (2 / η) ^ 3 ≤ (2 : ℝ) ^ 100 * (1 / 2) := hstep
      _ ≤ Real.exp 100 * Real.cos (Real.pi / 90) := by
          apply mul_le_mul h2powge hcos90 (by norm_num) (by positivity)
  have hP13pos : 0 < P ^ ((1 : ℝ) / 3) := by
    rw [Real.rpow_def_of_nonpos hPle]
    rw [if_neg hPne]
    have harg : ((1 : ℝ) / 3) * Real.pi = Real.pi / 3 := by ring
    have hcos : 0 < Real.cos (((1 : ℝ) / 3) * Real.pi) := by
      rw [harg, Real.cos_pi_div_three]
      norm_num
    exact mul_pos (Real.exp_pos _) hcos
  have hcard : ∀ Q : ℝ, P ^ ((1 : ℝ) / 3) ≤ Q → Q ≤ P →
      Q ^ ((1 : ℝ) / 2) ≤ ((VKSmoothSet Q R).card : ℝ) := by
    intro Q hQ1 hQ2
    linarith
  -- the inequality from the statement
  have hineq := H 60 60 1 3 η P R (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hηpos hηle hReq hRmin hcard
  -- left side is zero
  have hfloorP : ⌊P⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
  have hSempty : VKSmoothSet P R = ∅ := by
    unfold VKSmoothSet
    rw [hfloorP]
    simp
  have hLHS0 : (VKIncompleteCount (3 * 1) 60 60 (VKSmoothSet P R) : ℝ) = 0 := by
    rw [hSempty]
    have h : VKIncompleteCount (3 * 1) 60 60 ∅ = 0 :=
      vkIncompleteCount_empty_of_pos (s := 3 * 1) (by norm_num) 60 60
    rw [h]
    norm_num
  -- the last factor is negative
  have hE : 2 * (3 : ℝ) * (1 : ℝ) - ((1 : ℝ) / 2) * ((60 : ℝ) + (60 : ℝ)) +
      VKDelta 60 1 3 = 10979 / 3600 := by
    unfold VKDelta VKAlpha
    norm_num [Real.rpow_natCast]
  have hcosneg : Real.cos ((10979 / 3600 : ℝ) * Real.pi) < 0 := by
    have harg : (10979 / 3600 : ℝ) * Real.pi =
        ((179 : ℝ) * Real.pi / 3600) + 3 * Real.pi := by ring
    rw [harg]
    have hrew : ((179 : ℝ) * Real.pi / 3600) + 3 * Real.pi =
        ((179 : ℝ) * Real.pi / 3600) + ((3 : ℕ) : ℝ) * Real.pi := by push_cast; ring
    rw [hrew, Real.cos_add_nat_mul_pi]
    have hxmem : ((179 : ℝ) * Real.pi / 3600) ∈
        Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      constructor <;> nlinarith [Real.pi_pos]
    have hxpos : 0 < Real.cos ((179 : ℝ) * Real.pi / 3600) :=
      Real.cos_pos_of_mem_Ioo hxmem
    norm_num
    linarith
  have hPpowneg : P ^ (2 * (3 : ℝ) * (1 : ℝ) -
      ((1 : ℝ) / 2) * ((60 : ℝ) + (60 : ℝ)) + VKDelta 60 1 3) < 0 := by
    rw [hE, Real.rpow_def_of_nonpos hPle]
    rw [if_neg hPne]
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) hcosneg
  -- VKC is positive
  have hVKCpos : 0 < VKC 60 60 3 1 η P := by
    unfold VKC
    rw [dif_neg (by norm_num)]
    have hmem : 2 ∈ Finset.Icc 2 3 := by norm_num
    have hle := Finset.le_sup' (s := Finset.Icc 2 3)
      (f := fun ℓ : ℕ => Real.exp ((1 : ℝ) * VKE 60 60 3 ℓ η P)) hmem
    have hpos : 0 < Real.exp ((1 : ℝ) * VKE 60 60 3 2 η P) := Real.exp_pos _
    have := lt_of_lt_of_le hpos hle
    simpa using this
  -- all other factors are positive
  have hfirst : 0 < (10 * η) ^ ((1 : ℝ) * (3 : ℝ) *
      ((1 / η + (60 : ℝ)) * VKAlpha 60 ^ ((3 : ℝ) - 1) - (60 : ℝ))) := by
    exact Real.rpow_pos_of_pos (by norm_num [η]) _
  have hthird : 0 < (Real.exp 2 * R) ^ (((1 : ℝ) / 2) * (3 : ℝ) * ((3 : ℝ) - 1)) := by
    apply Real.rpow_pos_of_pos
    exact mul_pos (Real.exp_pos 2) hRpos
  have hfirst3 : 0 < (10 * η) ^ ((1 : ℝ) * (3 : ℝ) *
      ((1 / η + (60 : ℝ)) * VKAlpha 60 ^ ((3 : ℝ) - 1) - (60 : ℝ))) *
      VKC 60 60 3 1 η P *
      (Real.exp 2 * R) ^ (((1 : ℝ) / 2) * (3 : ℝ) * ((3 : ℝ) - 1)) :=
    mul_pos (mul_pos hfirst hVKCpos) hthird
  have hRHSneg : (10 * η) ^ ((1 : ℝ) * (3 : ℝ) *
      ((1 / η + (60 : ℝ)) * VKAlpha 60 ^ ((3 : ℝ) - 1) - (60 : ℝ))) *
      VKC 60 60 3 1 η P *
      (Real.exp 2 * R) ^ (((1 : ℝ) / 2) * (3 : ℝ) * ((3 : ℝ) - 1)) *
      P ^ (2 * (3 : ℝ) * (1 : ℝ) - ((1 : ℝ) / 2) * ((60 : ℝ) + (60 : ℝ)) +
        VKDelta 60 1 3) < 0 :=
    mul_neg_of_pos_of_neg hfirst3 hPpowneg
  linarith

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
