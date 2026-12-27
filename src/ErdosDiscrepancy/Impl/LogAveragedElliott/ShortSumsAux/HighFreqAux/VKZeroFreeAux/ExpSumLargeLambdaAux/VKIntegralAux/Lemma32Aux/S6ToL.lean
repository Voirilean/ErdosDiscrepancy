import Mathlib
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.VKIntegralAux.Lemma32Aux.Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.VKIntegralAux.WooleyLemma
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.VKIntegralAux.VandermondeLemma

set_option maxHeartbeats 1600000
set_option linter.unusedVariables false

noncomputable section

open scoped BigOperators
open Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-! ### Generic combinatorial helpers -/

private theorem vk_sum_sq_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ s.card * ∑ i ∈ s, (f i) ^ 2 := by
  have h1 : (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, ∑ j ∈ s, f i * f j := by
    rw [pow_two, Finset.sum_mul_sum]
  have h2 : ∀ i ∈ s, ∀ j ∈ s, f i * f j ≤ ((f i) ^ 2 + (f j) ^ 2) / 2 := by
    intro i hi j hj
    nlinarith [sq_nonneg (f i - f j)]
  have key : ∀ i ∈ s, ∑ j ∈ s, ((f i) ^ 2 + (f j) ^ 2) / 2 =
      (s.card * (f i) ^ 2 + ∑ j ∈ s, (f j) ^ 2) / 2 := by
    intro i hi
    have hdiv : ∑ j ∈ s, ((f i) ^ 2 + (f j) ^ 2) / 2 =
        (∑ j ∈ s, ((f i) ^ 2 + (f j) ^ 2)) / 2 := by rw [Finset.sum_div]
    rw [hdiv, Finset.sum_add_distrib]
    have hc : ∑ j ∈ s, (f i : ℝ) ^ 2 = s.card * (f i) ^ 2 := by simp
    rw [hc]
  rw [h1]
  calc ∑ i ∈ s, ∑ j ∈ s, f i * f j
      ≤ ∑ i ∈ s, ∑ j ∈ s, ((f i) ^ 2 + (f j) ^ 2) / 2 :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => h2 i hi j hj
    _ = ∑ i ∈ s, (s.card * (f i) ^ 2 + ∑ j ∈ s, (f j) ^ 2) / 2 :=
        Finset.sum_congr rfl key
    _ = ((∑ i ∈ s, (s.card * (f i) ^ 2 + ∑ j ∈ s, (f j) ^ 2)) / 2) := by
        rw [Finset.sum_div]
    _ = s.card * ∑ i ∈ s, (f i) ^ 2 := by
        rw [Finset.sum_add_distrib]
        have hc : ∑ i ∈ s, (∑ j ∈ s, (f j) ^ 2 : ℝ) = s.card * ∑ j ∈ s, (f j) ^ 2 := by
          simp
        rw [← Finset.mul_sum, hc]
        ring

private theorem vk_card_fibers {A : Type*} [Fintype A] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : A → ι) (t : Finset ι) (hsub : ∀ a, g a ∈ t) :
    Fintype.card A = ∑ κ ∈ t, Fintype.card {a : A // g a = κ} := by
  classical
  have hcard : Fintype.card A = ∑ κ : ι, Fintype.card {a : A // g a = κ} := by
    rw [Fintype.card_congr (Equiv.sigmaFiberEquiv g).symm, Fintype.card_sigma]
  rw [hcard]
  refine (Finset.sum_subset (Finset.subset_univ t) ?_).symm
  intro κ _ hκt
  rw [Fintype.card_eq_zero_iff]
  exact ⟨fun a => absurd (hsub a.1) (by rw [← a.2] at hκt; exact hκt)⟩

private theorem vk_card_diag {X : Type*} [Fintype X] {Y : Type*} [Fintype Y]
    (h : X → Y) :
    Fintype.card {p : X × X // h p.1 = h p.2}
      = ∑ v : Y, (Fintype.card {x : X // h x = v}) ^ 2 := by
  classical
  have key : ∀ v : Y, Fintype.card {s : {p : X × X // h p.1 = h p.2} // h s.1.1 = v}
      = Fintype.card ({x : X // h x = v} × {y : X // h y = v}) := by
    intro v
    exact Fintype.card_congr
      { toFun := fun s => (⟨s.1.1.1, s.2⟩, ⟨s.1.1.2, s.1.2.symm.trans s.2⟩)
        invFun := fun q => ⟨⟨(q.1.1, q.2.1), q.1.2.trans q.2.2.symm⟩, q.1.2⟩
        left_inv := fun _ => Subtype.ext (Subtype.ext (Prod.ext rfl rfl))
        right_inv := fun _ => Prod.ext (Subtype.ext rfl) (Subtype.ext rfl) }
  have eF : (Sigma (fun v : Y =>
      {s : {p : X × X // h p.1 = h p.2} // h s.1.1 = v})) ≃
      {p : X × X // h p.1 = h p.2} :=
    Equiv.sigmaFiberEquiv (fun p : {p : X × X // h p.1 = h p.2} => h p.1.1)
  calc Fintype.card {p : X × X // h p.1 = h p.2}
      = Fintype.card (Sigma (fun v : Y =>
          {s : {p : X × X // h p.1 = h p.2} // h s.1.1 = v})) :=
        (Fintype.card_congr eF).symm
    _ = ∑ v : Y, Fintype.card {s : {p : X × X // h p.1 = h p.2} // h s.1.1 = v} :=
        Fintype.card_sigma
    _ = ∑ v : Y, (Fintype.card {x : X // h x = v}) ^ 2 := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [key v, Fintype.card_prod, pow_two]

private theorem vk_card_sq_le {A : Type*} [Fintype A] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : A → ι) (t : Finset ι) (hsub : ∀ a, g a ∈ t) :
    (Fintype.card A) ^ 2 ≤ t.card * ∑ κ ∈ t, (Fintype.card {a : A // g a = κ}) ^ 2 := by
  have hsum : Fintype.card A = ∑ κ ∈ t, Fintype.card {a : A // g a = κ} :=
    vk_card_fibers g t hsub
  have h2 := vk_sum_sq_le (ι := ι) t (fun κ : ι => (Fintype.card {a : A // g a = κ} : ℝ))
  rw [hsum]
  push_cast at h2
  exact_mod_cast h2

private theorem vk_sum_Icc_eq_range (a b : ℕ) (f : ℕ → ℤ) :
    ∑ m ∈ Finset.Icc a b, f m = ∑ i ∈ Finset.range (b + 1 - a), f (a + i) := by
  refine Finset.sum_nbij' (fun m => m - a) (fun i => a + i) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    have hmem := Finset.mem_Icc.mp hm
    show (m - a) ∈ Finset.range (b + 1 - a)
    rw [Finset.mem_range]
    omega
  · intro i hi
    have hmem := Finset.mem_range.mp hi
    show (a + i) ∈ Finset.Icc a b
    rw [Finset.mem_Icc]
    omega
  · intro m hm
    have hmem := Finset.mem_Icc.mp hm
    show a + (m - a) = m
    omega
  · intro i hi
    show (a + i) - a = i
    omega
  · intro m hm
    have hmem := Finset.mem_Icc.mp hm
    show f m = f (a + (m - a))
    congr 1
    omega

/-! ### Layer A: the triangle swap, alternating binomial identity, and `(3.5) ⟹ (3.6)` -/

private theorem vk_sum_triangle (n : ℕ) (f : ℕ → ℕ → ℤ) :
    (∑ m ∈ Finset.Icc 1 n, ∑ l ∈ Finset.Icc 1 m, f m l)
      = ∑ l ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc l n, f m l := by
  classical
  have hsub1 : ∀ m ∈ Finset.Icc 1 n, Finset.Icc 1 m ⊆ Finset.Icc 1 n := by
    intro m hm
    have hmn := Finset.mem_Icc.mp hm
    intro l hl
    rw [Finset.mem_Icc] at hl ⊢
    omega
  have hsub2 : ∀ l ∈ Finset.Icc 1 n, Finset.Icc l n ⊆ Finset.Icc 1 n := by
    intro l hl
    have hln := Finset.mem_Icc.mp hl
    intro m hm
    rw [Finset.mem_Icc] at hm ⊢
    omega
  have e1 : ∀ m ∈ Finset.Icc 1 n, (∑ l ∈ Finset.Icc 1 m, f m l)
      = ∑ l ∈ Finset.Icc 1 n, (if l ≤ m then f m l else 0) := by
    intro m hm
    calc (∑ l ∈ Finset.Icc 1 m, f m l)
        = ∑ l ∈ Finset.Icc 1 m, (if l ≤ m then f m l else 0) := by
          refine Finset.sum_congr rfl fun l hl => ?_
          rw [if_pos (Finset.mem_Icc.mp hl).2]
      _ = ∑ l ∈ Finset.Icc 1 n, (if l ≤ m then f m l else 0) := by
          refine Finset.sum_subset (hsub1 m hm) ?_
          intro l hl hnl
          have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
          exact if_neg (fun hle => hnl (Finset.mem_Icc.mpr ⟨hl1, hle⟩))
  have e2 : ∀ l ∈ Finset.Icc 1 n, (∑ m ∈ Finset.Icc l n, f m l)
      = ∑ m ∈ Finset.Icc 1 n, (if l ≤ m then f m l else 0) := by
    intro l hl
    calc (∑ m ∈ Finset.Icc l n, f m l)
        = ∑ m ∈ Finset.Icc l n, (if l ≤ m then f m l else 0) := by
          refine Finset.sum_congr rfl fun m hm => ?_
          rw [if_pos (Finset.mem_Icc.mp hm).1]
      _ = ∑ m ∈ Finset.Icc 1 n, (if l ≤ m then f m l else 0) := by
          refine Finset.sum_subset (hsub2 l hl) ?_
          intro m hm hnm
          have hm2 : m ≤ n := (Finset.mem_Icc.mp hm).2
          exact if_neg (fun hle => hnm (Finset.mem_Icc.mpr ⟨hle, hm2⟩))
  rw [Finset.sum_congr rfl e1, Finset.sum_comm]
  exact (Finset.sum_congr rfl e2).symm

private theorem vk_inner_binom (n l : ℕ) (c : ℤ) :
    (∑ m ∈ Finset.Icc l n, (n.choose m : ℤ) * (m.choose l : ℤ) * c ^ (n - m) * (-c) ^ (m - l))
      = if n = l then 1 else 0 := by
  classical
  rw [vk_sum_Icc_eq_range]
  by_cases hlt : l < n
  · rw [if_neg (by omega)]
    have hzero : ∑ i ∈ Finset.range (n + 1 - l), (-1 : ℤ) ^ i * ((n - l).choose i : ℤ) = 0 := by
      have h1 : n + 1 - l = (n - l) + 1 := by omega
      rw [h1]
      exact Int.alternating_sum_range_choose_of_ne (Nat.sub_pos_of_lt hlt).ne'
    have hterm : ∀ i ∈ Finset.range (n + 1 - l),
        ((n.choose (l + i) : ℤ) * ((l + i).choose l : ℤ) * c ^ (n - (l + i)) * (-c) ^ (l + i - l))
          = ((n.choose l : ℤ) * c ^ (n - l)) * ((-1 : ℤ) ^ i * ((n - l).choose i : ℤ)) := by
      intro i hi
      rw [Finset.mem_range] at hi
      have hi2 : l + i - l = i := by omega
      rw [hi2]
      have hch : (n.choose (l + i) : ℤ) * ((l + i).choose l : ℤ)
          = (n.choose l : ℤ) * ((n - l).choose i : ℤ) := by
        have h1 : l + i ≤ n := by omega
        have h2 := Nat.choose_mul (n := n) (k := l + i) (s := l) h1 (by omega)
        have h3 : l + i - l = i := by omega
        rw [h3] at h2
        exact_mod_cast h2
      have hexp : c ^ (n - (l + i)) * (-c) ^ i = (-1 : ℤ) ^ i * c ^ (n - l) := by
        rw [neg_pow]
        have hpow : c ^ (n - (l + i)) * c ^ i = c ^ (n - l) := by
          rw [← pow_add]
          congr 1
          omega
        calc c ^ (n - (l + i)) * ((-1) ^ i * c ^ i)
            = (-1 : ℤ) ^ i * (c ^ (n - (l + i)) * c ^ i) := by ring
          _ = (-1 : ℤ) ^ i * c ^ (n - l) := by rw [hpow]
      have hgroup : ((n.choose (l + i) : ℤ) * ((l + i).choose l : ℤ) * c ^ (n - (l + i)) * (-c) ^ i)
          = ((n.choose (l + i) : ℤ) * ((l + i).choose l : ℤ)) * (c ^ (n - (l + i)) * (-c) ^ i) := by
        ring
      rw [hgroup, hch, hexp]
      ring
    calc (∑ i ∈ Finset.range (n + 1 - l),
            (n.choose (l + i) : ℤ) * ((l + i).choose l : ℤ) * c ^ (n - (l + i)) * (-c) ^ (l + i - l))
        = ((n.choose l : ℤ) * c ^ (n - l)) *
            ∑ i ∈ Finset.range (n + 1 - l), ((-1 : ℤ) ^ i * ((n - l).choose i : ℤ)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl hterm
      _ = 0 := by rw [hzero]; ring
  · push_neg at hlt
    by_cases hnl : n = l
    · rw [if_pos hnl]
      have h1 : n + 1 - l = 1 := by omega
      rw [h1, Finset.sum_range_succ, Finset.sum_range_zero]
      simp only [Nat.zero_add, Nat.add_zero]
      rw [hnl]
      simp
    · rw [if_neg hnl]
      have h0 : n + 1 - l = 0 := by omega
      rw [h0]
      simp

private theorem vk_sum_Icc_one_eq_range (n : ℕ) (f : ℕ → ℤ) :
    ∑ m ∈ Finset.Icc 1 n, f m = ∑ l ∈ Finset.range n, f (l + 1) := by
  rw [vk_sum_Icc_eq_range 1 n f, Nat.add_sub_cancel]
  exact Finset.sum_congr rfl fun l _ => by rw [Nat.add_comm]

private theorem vk_binom_expand {s : ℕ} (n : ℕ) (p c : ℤ) (w : Fin s → ℤ) :
    (∑ i : Fin s, (p * w i - c) ^ n)
      = ∑ l ∈ Finset.range (n + 1),
          ((n.choose l : ℤ) * p ^ l * (-c) ^ (n - l)) * (∑ i : Fin s, (w i) ^ l) := by
  classical
  calc (∑ i : Fin s, (p * w i - c) ^ n)
      = ∑ i : Fin s, ∑ l ∈ Finset.range (n + 1),
          (n.choose l : ℤ) * (p * w i) ^ l * (-c) ^ (n - l) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [sub_eq_add_neg, add_pow]
        refine Finset.sum_congr rfl fun l _ => ?_
        ring
    _ = ∑ l ∈ Finset.range (n + 1),
          ((n.choose l : ℤ) * p ^ l * (-c) ^ (n - l)) * (∑ i : Fin s, (w i) ^ l) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_pow]
        ring

private theorem vk_moment_expand {s : ℕ} (n : ℕ) (p c : ℤ) (u v : Fin s → ℤ) :
    (∑ i : Fin s, ((p * u i - c) ^ n - (p * v i - c) ^ n))
      = ∑ l ∈ Finset.Icc 1 n,
          ((n.choose l : ℤ) * p ^ l * (-c) ^ (n - l)) * (∑ i : Fin s, ((u i) ^ l - (v i) ^ l)) := by
  classical
  rw [Finset.sum_sub_distrib, vk_binom_expand n p c u, vk_binom_expand n p c v,
    ← Finset.sum_sub_distrib]
  have hgroup : ∑ l ∈ Finset.range (n + 1),
        (((n.choose l : ℤ) * p ^ l * (-c) ^ (n - l)) * (∑ i : Fin s, (u i) ^ l) -
          ((n.choose l : ℤ) * p ^ l * (-c) ^ (n - l)) * (∑ i : Fin s, (v i) ^ l))
      = ∑ l ∈ Finset.range (n + 1),
          ((n.choose l : ℤ) * p ^ l * (-c) ^ (n - l)) * (∑ i : Fin s, ((u i) ^ l - (v i) ^ l)) := by
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_sub_distrib, mul_sub]
  rw [hgroup]
  have hsplit : ∑ l ∈ Finset.range (n + 1),
        ((n.choose l : ℤ) * p ^ l * (-c) ^ (n - l)) *
          (∑ i : Fin s, ((u i) ^ l - (v i) ^ l))
      = (∑ l ∈ Finset.range n,
          ((n.choose (l + 1) : ℤ) * p ^ (l + 1) * (-c) ^ (n - (l + 1))) *
            (∑ i : Fin s, ((u i) ^ (l + 1) - (v i) ^ (l + 1)))) +
        ((n.choose 0 : ℤ) * p ^ 0 * (-c) ^ (n - 0)) *
          (∑ i : Fin s, ((u i) ^ 0 - (v i) ^ 0)) := by
    exact Finset.sum_range_succ' _ n
  have h0 : ((n.choose 0 : ℤ) * p ^ 0 * (-c) ^ (n - 0)) *
      (∑ i : Fin s, ((u i) ^ 0 - (v i) ^ 0)) = 0 := by
    simp
  rw [hsplit, h0, add_zero]
  rw [← vk_sum_Icc_one_eq_range n (fun m =>
    ((n.choose m : ℤ) * p ^ m * (-c) ^ (n - m)) *
      (∑ i : Fin s, ((u i) ^ m - (v i) ^ m)))]

private theorem vk_transform (n : ℕ) (hn1 : 1 ≤ n) (A B : ℕ → ℤ) (q p c : ℤ)
    (h : ∀ m, 1 ≤ m → m ≤ n →
      A m + q ^ m * (∑ l ∈ Finset.Icc 1 m, ((m.choose l : ℤ) * p ^ l * (-c) ^ (m - l)) * B l) = 0) :
    (∑ l ∈ Finset.range n, ((n.choose (l + 1) : ℤ) * (q * c) ^ (n - l - 1)) * A (l + 1))
      + (p * q) ^ n * B n = 0 := by
  classical
  have hA : ∀ m, 1 ≤ m → m ≤ n →
      A m = -(q ^ m * ∑ l ∈ Finset.Icc 1 m, ((m.choose l : ℤ) * p ^ l * (-c) ^ (m - l)) * B l) := by
    intro m hm1 hmn
    linarith [h m hm1 hmn]
  set f : ℕ → ℕ → ℤ := fun m l =>
    (q ^ n * (p ^ l * (c ^ (n - l) * B l))) *
      ((n.choose m : ℤ) * ((m.choose l : ℤ) * (-1) ^ (m - l))) with hf
  have hpt : ∀ m ∈ Finset.Icc 1 n, ∀ l ∈ Finset.Icc 1 m,
      ((n.choose m : ℤ) * (q * c) ^ (n - m)) *
          (q ^ m * (((m.choose l : ℤ) * p ^ l * (-c) ^ (m - l)) * B l)) = f m l := by
    intro m hm l hl
    have hmn : m ≤ n := (Finset.mem_Icc.mp hm).2
    have hlm : l ≤ m := (Finset.mem_Icc.mp hl).2
    show ((n.choose m : ℤ) * (q * c) ^ (n - m)) *
          (q ^ m * (((m.choose l : ℤ) * p ^ l * (-c) ^ (m - l)) * B l))
        = (q ^ n * (p ^ l * (c ^ (n - l) * B l))) *
          ((n.choose m : ℤ) * ((m.choose l : ℤ) * (-1) ^ (m - l)))
    have e1 : (q * c) ^ (n - m) = q ^ (n - m) * c ^ (n - m) := mul_pow _ _ _
    have e2 : (-c) ^ (m - l) = (-1 : ℤ) ^ (m - l) * c ^ (m - l) := neg_pow _ _
    have e3 : q ^ (n - m) * q ^ m = q ^ n := by
      rw [← pow_add]; congr 1; omega
    have e4 : c ^ (n - m) * c ^ (m - l) = c ^ (n - l) := by
      rw [← pow_add]; congr 1; omega
    calc ((n.choose m : ℤ) * (q * c) ^ (n - m)) *
          (q ^ m * (((m.choose l : ℤ) * p ^ l * (-c) ^ (m - l)) * B l))
        = ((n.choose m : ℤ) * (m.choose l : ℤ)) * (q ^ (n - m) * q ^ m) *
            (c ^ (n - m) * c ^ (m - l)) * (p ^ l * ((-1) ^ (m - l) * B l)) := by
          rw [e1, e2]; ring
      _ = ((n.choose m : ℤ) * (m.choose l : ℤ)) * q ^ n * c ^ (n - l) *
            (p ^ l * ((-1) ^ (m - l) * B l)) := by rw [e3, e4]
      _ = (q ^ n * (p ^ l * (c ^ (n - l) * B l))) *
            ((n.choose m : ℤ) * ((m.choose l : ℤ) * (-1) ^ (m - l))) := by ring
  have step1 : (∑ l ∈ Finset.range n, ((n.choose (l + 1) : ℤ) * (q * c) ^ (n - l - 1)) * A (l + 1))
      = -(∑ m ∈ Finset.Icc 1 n, ∑ l ∈ Finset.Icc 1 m, f m l) := by
    rw [Finset.sum_congr rfl (fun l _ => by
      show ((n.choose (l + 1) : ℤ) * (q * c) ^ (n - l - 1)) * A (l + 1) =
        ((n.choose (l + 1) : ℤ) * (q * c) ^ (n - (l + 1))) * A (l + 1)
      rw [show n - l - 1 = n - (l + 1) from by omega])]
    have h1 : (∑ m ∈ Finset.Icc 1 n, ((n.choose m : ℤ) * (q * c) ^ (n - m)) * A m)
        = (∑ l ∈ Finset.range n,
            ((n.choose (l + 1) : ℤ) * (q * c) ^ (n - (l + 1))) * A (l + 1)) :=
      vk_sum_Icc_one_eq_range n (fun m => ((n.choose m : ℤ) * (q * c) ^ (n - m)) * A m)
    rw [← h1]
    rw [Finset.sum_congr rfl (fun m hm => by
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hmn : m ≤ n := (Finset.mem_Icc.mp hm).2
      rw [hA m hm1 hmn])]
    have hstep : ∀ m ∈ Finset.Icc 1 n,
        ((n.choose m : ℤ) * (q * c) ^ (n - m)) *
            (-(q ^ m * (∑ l ∈ Finset.Icc 1 m,
              ((m.choose l : ℤ) * p ^ l * (-c) ^ (m - l)) * B l)))
          = -(∑ l ∈ Finset.Icc 1 m, f m l) := by
      intro m hm
      have hc : (∑ l ∈ Finset.Icc 1 m,
          ((n.choose m : ℤ) * (q * c) ^ (n - m)) *
            (q ^ m * (((m.choose l : ℤ) * p ^ l * (-c) ^ (m - l)) * B l)))
          = (∑ l ∈ Finset.Icc 1 m, f m l) := by
        refine Finset.sum_congr rfl fun l hl => ?_
        exact hpt m hm l hl
      calc ((n.choose m : ℤ) * (q * c) ^ (n - m)) *
              (-(q ^ m * (∑ l ∈ Finset.Icc 1 m,
                ((m.choose l : ℤ) * p ^ l * (-c) ^ (m - l)) * B l)))
          = -(((n.choose m : ℤ) * (q * c) ^ (n - m)) *
              (q ^ m * (∑ l ∈ Finset.Icc 1 m,
                ((m.choose l : ℤ) * p ^ l * (-c) ^ (m - l)) * B l))) := by ring
        _ = -(∑ l ∈ Finset.Icc 1 m,
              ((n.choose m : ℤ) * (q * c) ^ (n - m)) *
                (q ^ m * (((m.choose l : ℤ) * p ^ l * (-c) ^ (m - l)) * B l))) := by
              rw [Finset.mul_sum, Finset.mul_sum]
        _ = -(∑ l ∈ Finset.Icc 1 m, f m l) := by rw [hc]
    rw [Finset.sum_congr rfl hstep, Finset.sum_neg_distrib]
  have step2 : (∑ m ∈ Finset.Icc 1 n, ∑ l ∈ Finset.Icc 1 m, f m l) = (p * q) ^ n * B n := by
    rw [vk_sum_triangle n f]
    have hsingle : (∑ l ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc l n, f m l)
        = (∑ m ∈ Finset.Icc n n, f m n) := by
      refine Finset.sum_eq_single n ?_ ?_
      · intro l hl hln
        have hconv : (∑ m ∈ Finset.Icc l n,
              (n.choose m : ℤ) * ((m.choose l : ℤ) * (-1) ^ (m - l)))
            = ∑ m ∈ Finset.Icc l n,
              (n.choose m : ℤ) * (m.choose l : ℤ) * (1 : ℤ) ^ (n - m) * (-1) ^ (m - l) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [one_pow]
          ring
        have hsplit : (∑ m ∈ Finset.Icc l n, f m l)
            = (q ^ n * (p ^ l * (c ^ (n - l) * B l))) *
                ∑ m ∈ Finset.Icc l n, ((n.choose m : ℤ) * ((m.choose l : ℤ) * (-1) ^ (m - l))) := by
          rw [Finset.mul_sum]
        have hinner : (∑ m ∈ Finset.Icc l n,
              (n.choose m : ℤ) * ((m.choose l : ℤ) * (-1) ^ (m - l))) = 0 := by
          rw [hconv, vk_inner_binom n l 1, if_neg (Ne.symm hln)]
        rw [hsplit, hinner]
        ring
      · intro hmem
        exact absurd (Finset.mem_Icc.mpr ⟨hn1, le_rfl⟩) hmem
    rw [hsingle, Finset.Icc_self, Finset.sum_singleton]
    show (q ^ n * (p ^ n * (c ^ (n - n) * B n))) *
        ((n.choose n : ℤ) * ((n.choose n : ℤ) * (-1) ^ (n - n))) = (p * q) ^ n * B n
    rw [Nat.sub_self, Nat.choose_self, mul_pow]
    simp only [pow_zero, Nat.cast_one, mul_one, one_mul]
    ring
  rw [step1, step2]
  ring

private theorem vk_s6_to_l_transform
    (k s d : ℕ) (P : ℝ) (Ψ : Fin k → Polynomial ℤ) (q p c N : ℕ)
    (t : ((Fin k → Fin ⌊P⌋₊) × (Fin k → Fin ⌊P⌋₊)) ×
         ((Fin s → Fin N) × (Fin s → Fin N)))
    (ht : VKS4Cond k s d P Ψ q p c (N := N) t) (j : Fin k) :
    (∑ i : Fin k, ((VKPhiFromΨ k q Ψ (c : ℤ) j).eval (((t.1.1 i).val + 1 : ℕ) : ℤ) -
        (VKPhiFromΨ k q Ψ (c : ℤ) j).eval (((t.1.2 i).val + 1 : ℕ) : ℤ))) +
      ((p * q : ℕ) : ℤ) ^ (j.val + 1) *
        (∑ i : Fin s, ((((t.2.1 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1) -
          (((t.2.2 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1))) = 0 := by
  classical
  let z : Fin k → ℤ := fun i => (((t.1.1 i).val + 1 : ℕ) : ℤ)
  let w : Fin k → ℤ := fun i => (((t.1.2 i).val + 1 : ℕ) : ℤ)
  let u : Fin s → ℤ := fun i => (((t.2.1 i).val + 1 : ℕ) : ℤ)
  let v : Fin s → ℤ := fun i => (((t.2.2 i).val + 1 : ℕ) : ℤ)
  let Ψext : ℕ → Polynomial ℤ := fun m => if h : m - 1 < k then Ψ ⟨m - 1, h⟩ else 0
  let A : ℕ → ℤ := fun m => ∑ i : Fin k, ((Ψext m).eval (z i) - (Ψext m).eval (w i))
  let B : ℕ → ℤ := fun l => ∑ i : Fin s, ((u i) ^ l - (v i) ^ l)
  have hcond : ∀ m, 1 ≤ m → m ≤ j.val + 1 →
      A m + (q : ℤ) ^ m *
        (∑ l ∈ Finset.Icc 1 m, ((m.choose l : ℤ) * (p : ℤ) ^ l * (-(c : ℤ)) ^ (m - l)) * B l) = 0 := by
    intro m hm1 hmle
    have hmk : m - 1 < k := by have := j.isLt; omega
    let jm : Fin k := ⟨m - 1, hmk⟩
    have hjmval : jm.val + 1 = m := by dsimp [jm]; omega
    have hPsi : Ψext m = Ψ jm := by simp [Ψext, hmk, jm]
    have hAeq : A m = ∑ i : Fin k, ((Ψ jm).eval (z i) - (Ψ jm).eval (w i)) := by
      dsimp [A]; rw [hPsi]
    have hmom : (∑ i : Fin s,
        ((((p : ℤ) * u i - (c : ℤ)) ^ m) - (((p : ℤ) * v i - (c : ℤ)) ^ m))) =
        ∑ l ∈ Finset.Icc 1 m, ((m.choose l : ℤ) * (p : ℤ) ^ l * (-(c : ℤ)) ^ (m - l)) * B l :=
      vk_moment_expand m (p : ℤ) (c : ℤ) u v
    have hraw := ht.2 jm
    rw [hjmval] at hraw
    rw [hAeq, ← hmom]
    exact hraw
  have htr := vk_transform (j.val + 1) (Nat.succ_pos j.val) A B (q : ℤ) (p : ℤ) (c : ℤ) hcond
  have hphi_sum : (∑ i : Fin k, ((VKPhiFromΨ k q Ψ (c : ℤ) j).eval (z i) -
        (VKPhiFromΨ k q Ψ (c : ℤ) j).eval (w i))) =
      ∑ l ∈ Finset.range (j.val + 1),
        (((j.val + 1).choose (l + 1) : ℤ) * ((q : ℤ) * (c : ℤ)) ^ (j.val + 1 - l - 1)) *
          A (l + 1) := by
    have heval : ∀ (x : ℤ), (VKPhiFromΨ k q Ψ (c : ℤ) j).eval x =
        ∑ ℓ : Fin (j.val + 1),
          (((j.val + 1).choose (ℓ.val + 1) : ℤ) * ((q : ℤ) * (c : ℤ)) ^ (j.val + 1 - ℓ.val - 1)) *
            (Ψ ⟨ℓ.val, lt_of_lt_of_le ℓ.isLt (Nat.succ_le_of_lt j.isLt)⟩).eval x := by
      intro x
      unfold VKPhiFromΨ VKPhiCoef
      rw [Polynomial.eval_finset_sum]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C]
      have hsub : j.val + 1 - (ℓ.val + 1) = j.val + 1 - ℓ.val - 1 := by omega
      rw [hsub]
    calc (∑ i : Fin k, ((VKPhiFromΨ k q Ψ (c : ℤ) j).eval (z i) -
            (VKPhiFromΨ k q Ψ (c : ℤ) j).eval (w i)))
        = ∑ i : Fin k, ∑ ℓ : Fin (j.val + 1),
            (((j.val + 1).choose (ℓ.val + 1) : ℤ) * ((q : ℤ) * (c : ℤ)) ^ (j.val + 1 - ℓ.val - 1)) *
              ((Ψ ⟨ℓ.val, lt_of_lt_of_le ℓ.isLt (Nat.succ_le_of_lt j.isLt)⟩).eval (z i) -
               (Ψ ⟨ℓ.val, lt_of_lt_of_le ℓ.isLt (Nat.succ_le_of_lt j.isLt)⟩).eval (w i)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [heval (z i), heval (w i), ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          ring
      _ = ∑ ℓ : Fin (j.val + 1),
            (((j.val + 1).choose (ℓ.val + 1) : ℤ) * ((q : ℤ) * (c : ℤ)) ^ (j.val + 1 - ℓ.val - 1)) *
              (∑ i : Fin k,
                ((Ψ ⟨ℓ.val, lt_of_lt_of_le ℓ.isLt (Nat.succ_le_of_lt j.isLt)⟩).eval (z i) -
                 (Ψ ⟨ℓ.val, lt_of_lt_of_le ℓ.isLt (Nat.succ_le_of_lt j.isLt)⟩).eval (w i))) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          rw [Finset.mul_sum]
      _ = ∑ ℓ : Fin (j.val + 1),
            (((j.val + 1).choose (ℓ.val + 1) : ℤ) * ((q : ℤ) * (c : ℤ)) ^ (j.val + 1 - ℓ.val - 1)) *
              A (ℓ.val + 1) := by
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          congr 1
          have hℓk : ℓ.val < k := lt_of_lt_of_le ℓ.isLt (Nat.succ_le_of_lt j.isLt)
          dsimp [A, Ψext]
          simp [hℓk]
      _ = ∑ l ∈ Finset.range (j.val + 1),
            (((j.val + 1).choose (l + 1) : ℤ) * ((q : ℤ) * (c : ℤ)) ^ (j.val + 1 - l - 1)) *
              A (l + 1) :=
          Fin.sum_univ_eq_sum_range
            (fun l => (((j.val + 1).choose (l + 1) : ℤ) * ((q : ℤ) * (c : ℤ)) ^ (j.val + 1 - l - 1)) * A (l + 1))
            (j.val + 1)
  change (∑ i : Fin k, ((VKPhiFromΨ k q Ψ (c : ℤ) j).eval (z i) -
      (VKPhiFromΨ k q Ψ (c : ℤ) j).eval (w i))) +
      ((p * q : ℕ) : ℤ) ^ (j.val + 1) * B (j.val + 1) = 0
  rw [hphi_sum, Nat.cast_mul]
  exact htr

/-! ### Layer B: the congruence bound `|B*(m)| ≤ (k-d)! p^{(r-d-1)(r-d)/2 + rd}` -/

private theorem vk_prod_succ_eq_factorial (m : ℕ) :
    (∏ j : Fin m, (j.val + 1)) = Nat.factorial m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.coe_castSucc, Fin.val_last]
    rw [ih, Nat.factorial_succ, mul_comm]

private theorem vk_sum_r_sub_min (k d r : ℕ) (hdr : d + 1 ≤ r) (hrk : r ≤ k) :
    (∑ j : Fin (k - d), (r - min (d + j.val + 1) r)) = (r - d - 1) * (r - d) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => r - min (d + j + 1) r) (k - d)]
  have hle : r - d ≤ k - d := by omega
  have hsplit : ∑ j ∈ Finset.range (k - d), (r - min (d + j + 1) r) =
      ∑ j ∈ Finset.range (r - d), (r - min (d + j + 1) r) := by
    refine (Finset.sum_subset (Finset.range_mono hle) ?_).symm
    intro j hj hnot
    rw [Finset.mem_range] at hj hnot
    have hge : r ≤ d + j + 1 := by omega
    rw [Nat.min_eq_right hge, Nat.sub_self]
  rw [hsplit]
  have hterm : ∑ j ∈ Finset.range (r - d), (r - min (d + j + 1) r) =
      ∑ j ∈ Finset.range (r - d), ((r - d) - 1 - j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hmin : d + j + 1 ≤ r := by omega
    rw [Nat.min_eq_left hmin]
    omega
  rw [hterm]
  have hrefl : ∑ j ∈ Finset.range (r - d), ((r - d) - 1 - j) =
      ∑ j ∈ Finset.range (r - d), j := by
    exact Finset.sum_range_reflect (fun i => i) (r - d)
  rw [hrefl, Finset.sum_range_id, Nat.mul_comm]

private theorem vk_zmod_fiber_card {p s r : ℕ} (hp : p.Prime) (hsr : s ≤ r)
    (b : ZMod (p ^ s)) :
    letI : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
    letI : NeZero (p ^ s) := ⟨pow_ne_zero s hp.ne_zero⟩
    Fintype.card { v : ZMod (p ^ r) //
      ZMod.castHom (Nat.pow_dvd_pow p hsr) (ZMod (p ^ s)) v = b } ≤ p ^ (r - s) := by
  classical
  haveI : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  haveI : NeZero (p ^ s) := ⟨pow_ne_zero s hp.ne_zero⟩
  have hdiv : p ^ s ∣ p ^ r := Nat.pow_dvd_pow p hsr
  have hpow : p ^ s * p ^ (r - s) = p ^ r := by
    rw [← pow_add, Nat.add_sub_of_le hsr]
  have hps_pos : 0 < p ^ s := pow_pos hp.pos s
  let f : { v : ZMod (p ^ r) // ZMod.castHom hdiv (ZMod (p ^ s)) v = b } → Fin (p ^ (r - s)) :=
    fun v => ⟨v.1.val / p ^ s, by
      have hlt : v.1.val < p ^ s * p ^ (r - s) := by
        rw [hpow]
        exact ZMod.val_lt v.1
      exact Nat.div_lt_of_lt_mul hlt⟩
  have hf : Function.Injective f := by
    intro v w hvw
    apply Subtype.ext
    have hq : v.1.val / p ^ s = w.1.val / p ^ s := congrArg Fin.val hvw
    have hcast_eq : ZMod.castHom hdiv (ZMod (p ^ s)) v.1 =
        ZMod.castHom hdiv (ZMod (p ^ s)) w.1 := v.2.trans w.2.symm
    have hmod_v : (ZMod.castHom hdiv (ZMod (p ^ s)) v.1).val = v.1.val % p ^ s := by
      rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
    have hmod_w : (ZMod.castHom hdiv (ZMod (p ^ s)) w.1).val = w.1.val % p ^ s := by
      rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
    have hrem : v.1.val % p ^ s = w.1.val % p ^ s := by
      rw [← hmod_v, ← hmod_w, hcast_eq]
    have hval : v.1.val = w.1.val := by
      calc v.1.val = p ^ s * (v.1.val / p ^ s) + v.1.val % p ^ s := (Nat.div_add_mod _ _).symm
        _ = p ^ s * (w.1.val / p ^ s) + w.1.val % p ^ s := by rw [hq, hrem]
        _ = w.1.val := Nat.div_add_mod _ _
    exact ZMod.val_injective (p ^ r) hval
  calc Fintype.card { v : ZMod (p ^ r) // ZMod.castHom hdiv (ZMod (p ^ s)) v = b }
      ≤ Fintype.card (Fin (p ^ (r - s))) := Fintype.card_le_of_injective f hf
    _ = p ^ (r - s) := Fintype.card_fin _

private lemma vk_sum_fin_split {M : Type*} [AddCommMonoid M] (k d : ℕ) (hdk : d ≤ k)
    (f : Fin k → M) :
    (∑ i : Fin k, f i) =
      (∑ i : Fin (k - d), f ⟨i.val, by omega⟩) +
      (∑ l : Fin d, f ⟨k - d + l.val, by omega⟩) := by
  have hk : k = (k - d) + d := by omega
  let e : Fin ((k - d) + d) ≃ Fin k := Fin.castOrderIso hk.symm |>.toEquiv
  rw [← Equiv.sum_comp e f, Fin.sum_univ_add]
  congr 1

private theorem vk_bstar_bound (k d r p : ℕ) (T : ℤ) (Φ : Fin k → Polynomial ℤ)
    (hdr : d + 1 ≤ r) (hrk : r ≤ k) (hp : p.Prime) (hΦ : VKPolyType k d T Φ)
    (t : Fin k → ℤ) :
    letI : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
    let φ : Fin (k - d) → Polynomial ℤ := fun j => Φ ⟨d + j.val, by omega⟩
    Fintype.card
      { ζ : Fin k → ZMod (p ^ r) //
          (∀ j : Fin (k - d),
            ZMod.castHom (Nat.pow_dvd_pow p (min_le_right (d + j.val + 1) r))
              (ZMod (p ^ min (d + j.val + 1) r))
              (∑ i : Fin k, (((φ j).eval (((ζ i).val : ℕ) : ℤ) : ℤ) : ZMod (p ^ r))) =
              (t ⟨d + j.val, by omega⟩ : ZMod (p ^ min (d + j.val + 1) r))) ∧
          ¬ ((p : ℤ) ∣
            (Matrix.of fun (i l : Fin (k - d)) =>
              (Polynomial.derivative (φ l)).eval (((ζ ⟨i.val, by omega⟩).val : ℕ) : ℤ)).det) }
      ≤ Nat.factorial (k - d) * p ^ ((r - d - 1) * (r - d) / 2 + r * d) := by
  classical
  haveI : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  let φ : Fin (k - d) → Polynomial ℤ := fun j => Φ ⟨d + j.val, by omega⟩
  let BStar :=
    { ζ : Fin k → ZMod (p ^ r) //
        (∀ j : Fin (k - d),
          ZMod.castHom (Nat.pow_dvd_pow p (min_le_right (d + j.val + 1) r))
            (ZMod (p ^ min (d + j.val + 1) r))
            (∑ i : Fin k, (((φ j).eval (((ζ i).val : ℕ) : ℤ) : ℤ) : ZMod (p ^ r))) =
            (t ⟨d + j.val, by omega⟩ : ZMod (p ^ min (d + j.val + 1) r))) ∧
        ¬ ((p : ℤ) ∣
          (Matrix.of fun (i l : Fin (k - d)) =>
            (Polynomial.derivative (φ l)).eval (((ζ ⟨i.val, by omega⟩).val : ℕ) : ℤ)).det) }
  let Tail := Fin d → ZMod (p ^ r)
  let Targets := ∀ j : Fin (k - d),
    { v : ZMod (p ^ r) //
        ZMod.castHom (Nat.pow_dvd_pow p (min_le_right (d + j.val + 1) r))
          (ZMod (p ^ min (d + j.val + 1) r)) v =
          (t ⟨d + j.val, by omega⟩ : ZMod (p ^ min (d + j.val + 1) r)) }
  let π : BStar → Tail × Targets := fun ζ =>
    (fun l : Fin d => ζ.1 ⟨k - d + l.val, by omega⟩,
     fun j : Fin (k - d) =>
       ⟨∑ i : Fin k, (((φ j).eval (((ζ.1 i).val : ℕ) : ℤ) : ℤ) : ZMod (p ^ r)), ζ.2.1 j⟩)
  have hdeg : ∀ j : Fin (k - d), (φ j).natDegree = j.val + 1 := by
    intro j
    obtain ⟨m, hm⟩ := hΦ
    have hj : d < (⟨d + j.val, by omega⟩ : Fin k).val + 1 := by simp; omega
    have h1 := ((hm ⟨d + j.val, by omega⟩).2 hj).1
    dsimp [φ]
    rw [h1]
    simp only [Fin.val_mk]
    omega
  have hprod_deg : (∏ j : Fin (k - d), (φ j).natDegree) = Nat.factorial (k - d) := by
    have h1 : (∏ j : Fin (k - d), (φ j).natDegree) = ∏ j : Fin (k - d), (j.val + 1) :=
      Finset.prod_congr rfl fun j _ => hdeg j
    rw [h1, vk_prod_succ_eq_factorial]
  have hfiber_le : ∀ κ : Tail × Targets,
      Fintype.card { ζ : BStar // π ζ = κ } ≤ Nat.factorial (k - d) := by
    intro κ
    let tail := κ.1
    let targ := κ.2
    let mκ : Fin (k - d) → ZMod (p ^ r) := fun j =>
      (targ j).1 - ∑ l : Fin d, (((φ j).eval (((tail l).val : ℕ) : ℤ) : ℤ) : ZMod (p ^ r))
    let W := { z : Fin (k - d) → ZMod (p ^ r) //
      (∀ j : Fin (k - d),
        (∑ i : Fin (k - d), (((φ j).eval ((z i).val : ℕ) : ℤ) : ZMod (p ^ r))) = mκ j) ∧
      ¬ ((p : ℤ) ∣
        (Matrix.of fun (i l : Fin (k - d)) =>
          (Polynomial.derivative (φ l)).eval (((z i).val : ℕ) : ℤ)).det) }
    let head : { ζ : BStar // π ζ = κ } → W := fun ζ =>
      ⟨fun i => ζ.1.1 ⟨i.val, by omega⟩,
       ⟨fun j => by
          have htail : ∀ l : Fin d, ζ.1.1 ⟨k - d + l.val, by omega⟩ = tail l := fun l =>
            congrFun (congrArg Prod.fst ζ.2) l
          have htarg : (∑ i : Fin k, (((φ j).eval (((ζ.1.1 i).val : ℕ) : ℤ) : ℤ) : ZMod (p ^ r))) =
              (targ j).1 := by
            have h1 := congrFun (congrArg Prod.snd ζ.2) j
            exact congrArg Subtype.val h1
          have hsplit := vk_sum_fin_split k d (by omega)
            (fun i : Fin k => (((φ j).eval (((ζ.1.1 i).val : ℕ) : ℤ) : ℤ) : ZMod (p ^ r)))
          rw [hsplit] at htarg
          have htail_sum : (∑ l : Fin d,
              (((φ j).eval (((ζ.1.1 ⟨k - d + l.val, by omega⟩).val : ℕ) : ℤ) : ℤ) : ZMod (p ^ r))) =
              ∑ l : Fin d, (((φ j).eval (((tail l).val : ℕ) : ℤ) : ℤ) : ZMod (p ^ r)) := by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [htail l]
          rw [htail_sum] at htarg
          dsimp [mκ]
          exact eq_sub_of_add_eq htarg,
        ζ.1.2.2⟩⟩
    have hhead_inj : Function.Injective head := by
      intro a b hab
      apply Subtype.ext
      apply Subtype.ext
      funext i
      by_cases hi : i.val < k - d
      · have h1 := congrFun (congrArg Subtype.val hab) ⟨i.val, hi⟩
        simpa [head] using h1
      · have ha_tail := congrFun (congrArg Prod.fst a.2) ⟨i.val - (k - d), by omega⟩
        have hb_tail := congrFun (congrArg Prod.fst b.2) ⟨i.val - (k - d), by omega⟩
        have hidx : (⟨k - d + (i.val - (k - d)), by omega⟩ : Fin k) = i := by
          ext; dsimp; omega
        dsimp [π] at ha_tail hb_tail
        rw [hidx] at ha_tail hb_tail
        exact ha_tail.trans hb_tail.symm
    have hwoo := vk_wooley_diagonal (k - d) φ p r mκ hp (by omega : 1 ≤ r)
    calc Fintype.card { ζ : BStar // π ζ = κ }
        ≤ Fintype.card W := Fintype.card_le_of_injective head hhead_inj
      _ ≤ ∏ j : Fin (k - d), (φ j).natDegree := hwoo
      _ = Nat.factorial (k - d) := hprod_deg
  have hcard_tail : Fintype.card Tail = p ^ (r * d) := by
    dsimp [Tail]
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul]
  have hcard_targets : Fintype.card Targets ≤ p ^ ((r - d - 1) * (r - d) / 2) := by
    dsimp [Targets]
    rw [Fintype.card_pi]
    calc (∏ j : Fin (k - d),
            Fintype.card { v : ZMod (p ^ r) //
              ZMod.castHom (Nat.pow_dvd_pow p (min_le_right (d + j.val + 1) r))
                (ZMod (p ^ min (d + j.val + 1) r)) v =
                (t ⟨d + j.val, by omega⟩ : ZMod (p ^ min (d + j.val + 1) r)) })
        ≤ ∏ j : Fin (k - d), p ^ (r - min (d + j.val + 1) r) := by
          refine Finset.prod_le_prod' fun j _ => ?_
          exact vk_zmod_fiber_card hp (min_le_right (d + j.val + 1) r) _
      _ = p ^ (∑ j : Fin (k - d), (r - min (d + j.val + 1) r)) := by
          rw [Finset.prod_pow_eq_pow_sum]
      _ = p ^ ((r - d - 1) * (r - d) / 2) := by
          rw [vk_sum_r_sub_min k d r hdr hrk]
  have hfib := vk_card_fibers π Finset.univ (fun _ => Finset.mem_univ _)
  calc Fintype.card BStar
      = ∑ κ : Tail × Targets, Fintype.card { ζ : BStar // π ζ = κ } := hfib
    _ ≤ ∑ _κ : Tail × Targets, Nat.factorial (k - d) :=
        Finset.sum_le_sum fun κ _ => hfiber_le κ
    _ = Fintype.card (Tail × Targets) * Nat.factorial (k - d) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ = Nat.factorial (k - d) * (Fintype.card Targets * Fintype.card Tail) := by
        rw [Fintype.card_prod]; ring
    _ ≤ Nat.factorial (k - d) * (p ^ ((r - d - 1) * (r - d) / 2) * p ^ (r * d)) := by
        rw [hcard_tail]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hcard_targets)
    _ = Nat.factorial (k - d) * p ^ ((r - d - 1) * (r - d) / 2 + r * d) := by
        rw [pow_add]

/-! ### Layer C: Cauchy–Schwarz assembly and the pinned theorem -/

private theorem vk_key_counting {X Y ι : Type*} [Fintype X] [Fintype Y] [Fintype ι] [DecidableEq ι]
    (mu : X → Y) (ze : X → ι) (C : ℕ) (S : Y → Finset ι)
    (hS_card : ∀ y, (S y).card ≤ C)
    (hS_mem : ∀ x, ze x ∈ S (mu x)) :
    Fintype.card { p : X × X // mu p.1 = mu p.2 } ≤
      C * Fintype.card { p : X × X // (mu p.1, ze p.1) = (mu p.2, ze p.2) } := by
  classical
  rw [vk_card_diag mu, vk_card_diag (fun x => (mu x, ze x))]
  have hpair_sum :
      (∑ y : Y, ∑ ζ : ι, (Fintype.card { x : X // (mu x, ze x) = (y, ζ) }) ^ 2) =
      ∑ v : Y × ι, (Fintype.card { x : X // (mu x, ze x) = v }) ^ 2 := by
    rw [Fintype.sum_prod_type]
  rw [← hpair_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  let Ay := { x : X // mu x = y }
  have hsub : ∀ a : Ay, ze a.1 ∈ S y := fun a => by
    have h := hS_mem a.1
    rw [a.2] at h
    exact h
  have hcs := vk_card_sq_le (A := Ay) (g := fun a : Ay => ze a.1) (S y) hsub
  have hfib_eq : ∀ ζ : ι,
      Fintype.card { a : Ay // ze a.1 = ζ } =
      Fintype.card { x : X // (mu x, ze x) = (y, ζ) } := by
    intro ζ
    exact Fintype.card_congr
      { toFun := fun a => ⟨a.1.1, Prod.ext a.1.2 a.2⟩
        invFun := fun x => ⟨⟨x.1, congrArg Prod.fst x.2⟩, congrArg Prod.snd x.2⟩
        left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ => Subtype.ext rfl }
  calc (Fintype.card Ay) ^ 2
      ≤ (S y).card * ∑ ζ ∈ S y, (Fintype.card { a : Ay // ze a.1 = ζ }) ^ 2 := hcs
    _ ≤ C * ∑ ζ ∈ S y, (Fintype.card { a : Ay // ze a.1 = ζ }) ^ 2 :=
        Nat.mul_le_mul_right _ (hS_card y)
    _ ≤ C * ∑ ζ : ι, (Fintype.card { a : Ay // ze a.1 = ζ }) ^ 2 := by
        refine Nat.mul_le_mul_left _ ?_
        exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    _ = C * ∑ ζ : ι, (Fintype.card { x : X // (mu x, ze x) = (y, ζ) }) ^ 2 := by
        congr 1
        refine Finset.sum_congr rfl fun ζ _ => ?_
        rw [hfib_eq ζ]

private lemma vk_eval_int_cast_zmod_eq {N : ℕ} [NeZero N] (f : Polynomial ℤ) (a : ℤ) :
    ((f.eval a : ℤ) : ZMod N) =
      ((f.eval ((((a : ZMod N).val : ℕ) : ℤ)) : ℤ) : ZMod N) := by
  let h : ℤ →+* ZMod N := Int.castRingHom (ZMod N)
  have ha : h a = h ((((a : ZMod N).val : ℕ) : ℤ)) := by
    change (a : ZMod N) = (((((a : ZMod N).val : ℕ) : ℤ)) : ZMod N)
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  calc ((f.eval a : ℤ) : ZMod N)
      = h (f.eval a) := rfl
    _ = Polynomial.eval₂ h (h a) f := (Polynomial.eval₂_at_apply h a).symm
    _ = Polynomial.eval₂ h (h ((((a : ZMod N).val : ℕ) : ℤ))) f := by rw [ha]
    _ = h (f.eval ((((a : ZMod N).val : ℕ) : ℤ))) := Polynomial.eval₂_at_apply h _
    _ = ((f.eval ((((a : ZMod N).val : ℕ) : ℤ)) : ℤ) : ZMod N) := rfl

private lemma vk_card_le_of_inj {α β : Type*} (instα : Fintype α) (instβ : Fintype β)
    (f : α → β) (hf : Function.Injective f) :
    @Fintype.card α instα ≤ @Fintype.card β instβ := by
  letI := instα
  letI := instβ
  exact Fintype.card_le_of_injective f hf

private lemma vk_card_filter_eq_card_subtype {α : Type*} [Fintype α] (P : α → Prop)
    [DecidablePred P] (inst : Fintype { x // P x }) :
    (Finset.univ.filter P).card = @Fintype.card { x // P x } inst := by
  rw [Subsingleton.elim inst (Subtype.fintype P)]
  exact (Fintype.card_subtype P).symm

/-- Ford Lemma 3.2, step 5 (`S_6 → L_s`): the congruence count `B*(m)` from
Wooley's Lemma 2.4 and the binomial transformation `Φ` give
`S_6(c,p) ≤ (k-d)! p^{(r-d-1)(r-d)/2 + rd} L_s(P,Q/p;Φ;p,q,r)`. -/
def VKS6ToLStatement : Prop :=
  ∀ (k s d r : ℕ) (P Q : ℝ) (T : ℤ) (Ψ : Fin k → Polynomial ℤ) (q p c : ℕ),
    1 ≤ s → d + 1 ≤ r → r ≤ k → p.Prime → 0 ≤ P → 0 ≤ Q → c < p →
    VKPolyType k d T Ψ → 1 ≤ T →
    VKS6Count k s d P Q Ψ q p c ≤
      Nat.factorial (k - d) * p ^ ((r - d - 1) * (r - d) / 2 + r * d) *
        VKCountL k s P (Q / (p : ℝ)) (VKPhiFromΨ k q Ψ (c : ℤ)) p q r

theorem vk_lemma32_s6_to_l : VKS6ToLStatement := by
  classical
  intro k s d r P Q T Ψ q p c hs hdr hrk hp hP hQ hc hΨ hT
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  let Φ : Fin k → Polynomial ℤ := VKPhiFromΨ k q Ψ (c : ℤ)
  have hΦ : VKPolyType k d T Φ := vk_lemma32_defs.2.2 k d q T Ψ (c : ℤ) hΨ
  let N : ℕ := ⌊P⌋₊
  let M : ℕ := ⌊Q / (p : ℝ)⌋₊
  let zVal : (Fin k → Fin N) → Fin k → ℤ := fun z i => (((z i).val + 1 : ℕ) : ℤ)
  let uVal : (Fin s → Fin M) → Fin s → ℤ := fun u i => (((u i).val + 1 : ℕ) : ℤ)
  let X := { x : (Fin k → Fin N) × (Fin s → Fin M) //
    ¬ ((p : ℤ) ∣ VKJacFirst k d Φ (zVal x.1)) }
  let μ : X → (Fin k → ℤ) := fun x j =>
    (∑ i : Fin k, (Φ j).eval (zVal x.1.1 i)) +
      ((p * q : ℕ) : ℤ) ^ (j.val + 1) * (∑ i : Fin s, (uVal x.1.2 i) ^ (j.val + 1))
  let Y := { y : Fin k → ℤ // y ∈ Finset.univ.image μ }
  haveI : Fintype Y := Finset.fintypeCoeSort (Finset.univ.image μ)
  let muFin : X → Y := fun x => ⟨μ x, Finset.mem_image_of_mem μ (Finset.mem_univ x)⟩
  let ze : X → (Fin k → ZMod (p ^ r)) := fun x i => (zVal x.1.1 i : ZMod (p ^ r))
  let C : ℕ := Nat.factorial (k - d) * p ^ ((r - d - 1) * (r - d) / 2 + r * d)
  let φ : Fin (k - d) → Polynomial ℤ := fun j => Φ ⟨d + j.val, by omega⟩
  -- Step 1: inject S_6(c,p) into { pair : X × X // muFin pair.1 = muFin pair.2 }
  have hstep1 : VKS6Count k s d P Q Ψ q p c ≤
      Fintype.card { pair : X × X // muFin pair.1 = muFin pair.2 } := by
    unfold VKS6Count
    let toPair :
        { t : ((Fin k → Fin N) × (Fin k → Fin N)) × ((Fin s → Fin M) × (Fin s → Fin M)) //
          VKS4Cond k s d P Ψ q p c (N := M) t } →
        { pair : X × X // muFin pair.1 = muFin pair.2 } := fun t =>
      let hnot1 : ¬ ((p : ℤ) ∣ VKJacFirst k d Φ (zVal t.1.1.1)) := by
        rw [vk_jacFirst_phi k d q T Ψ (c : ℤ) (zVal t.1.1.1) hΨ]
        intro hdiv
        exact t.2.1 (dvd_mul_of_dvd_left hdiv _)
      let hnot2 : ¬ ((p : ℤ) ∣ VKJacFirst k d Φ (zVal t.1.1.2)) := by
        rw [vk_jacFirst_phi k d q T Ψ (c : ℤ) (zVal t.1.1.2) hΨ]
        intro hdiv
        exact t.2.1 (dvd_mul_of_dvd_right hdiv _)
      let x1 : X := ⟨(t.1.1.1, t.1.2.1), hnot1⟩
      let x2 : X := ⟨(t.1.1.2, t.1.2.2), hnot2⟩
      ⟨(x1, x2), by
        apply Subtype.ext
        funext j
        have htr := vk_s6_to_l_transform k s d P Ψ q p c M t.1 t.2 j
        change (∑ i : Fin k, ((Φ j).eval (zVal t.1.1.1 i) - (Φ j).eval (zVal t.1.1.2 i))) +
          ((p * q : ℕ) : ℤ) ^ (j.val + 1) *
            (∑ i : Fin s, ((uVal t.1.2.1 i) ^ (j.val + 1) - (uVal t.1.2.2 i) ^ (j.val + 1))) = 0
          at htr
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at htr
        dsimp [muFin, μ, x1, x2]
        linarith⟩
    have htoPair_inj : Function.Injective toPair := by
      intro a b hab
      apply Subtype.ext
      have h11 : a.1.1.1 = b.1.1.1 := congrArg (fun x => x.1.1.1.1) hab
      have h12 : a.1.1.2 = b.1.1.2 := congrArg (fun x => x.1.2.1.1) hab
      have h21 : a.1.2.1 = b.1.2.1 := congrArg (fun x => x.1.1.1.2) hab
      have h22 : a.1.2.2 = b.1.2.2 := congrArg (fun x => x.1.2.1.2) hab
      exact Prod.ext (Prod.ext h11 h12) (Prod.ext h21 h22)
    exact vk_card_le_of_inj _ _ toPair htoPair_inj
  -- Step 2: Cauchy-Schwarz with B*(y)
  let BPred : (Fin k → ℤ) → (Fin k → ZMod (p ^ r)) → Prop := fun t ζ =>
    (∀ j : Fin (k - d),
      ZMod.castHom (Nat.pow_dvd_pow p (min_le_right (d + j.val + 1) r))
        (ZMod (p ^ min (d + j.val + 1) r))
        (∑ i : Fin k, (((φ j).eval (((ζ i).val : ℕ) : ℤ) : ℤ) : ZMod (p ^ r))) =
        (t ⟨d + j.val, by omega⟩ : ZMod (p ^ min (d + j.val + 1) r))) ∧
    ¬ ((p : ℤ) ∣
      (Matrix.of fun (i l : Fin (k - d)) =>
        (Polynomial.derivative (φ l)).eval (((ζ ⟨i.val, by omega⟩).val : ℕ) : ℤ)).det)
  let S : Y → Finset (Fin k → ZMod (p ^ r)) := fun y =>
    Finset.univ.filter (BPred y.1)
  have hS_card : ∀ y : Y, (S y).card ≤ C := by
    intro y
    have hbd := vk_bstar_bound k d r p T Φ hdr hrk hp hΦ y.1
    exact (le_of_eq (vk_card_filter_eq_card_subtype (BPred y.1) _)).trans hbd
  have hS_mem : ∀ x : X, ze x ∈ S (muFin x) := by
    intro x
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro j
      let j' : Fin k := ⟨d + j.val, by omega⟩
      let sj : ℕ := min (d + j.val + 1) r
      haveI : NeZero (p ^ sj) := ⟨pow_ne_zero sj hp.ne_zero⟩
      have hdiv_r : p ^ sj ∣ p ^ r := Nat.pow_dvd_pow p (min_le_right _ _)
      have hdiv_j : p ^ sj ∣ p ^ (j'.val + 1) := Nat.pow_dvd_pow p (min_le_left _ _)
      have hcast_int : ∀ (a : ℤ),
          ZMod.castHom hdiv_r (ZMod (p ^ sj)) (a : ZMod (p ^ r)) = (a : ZMod (p ^ sj)) := by
        intro a
        rw [ZMod.castHom_apply, ZMod.cast_intCast hdiv_r]
      have hsum_eq :
          (∑ i : Fin k, (((φ j).eval (((ze x i).val : ℕ) : ℤ) : ℤ) : ZMod (p ^ r))) =
          ((∑ i : Fin k, (φ j).eval (zVal x.1.1 i) : ℤ) : ZMod (p ^ r)) := by
        rw [Int.cast_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        exact (vk_eval_int_cast_zmod_eq (N := p ^ r) (φ j) (zVal x.1.1 i)).symm
      rw [hsum_eq, hcast_int]
      have hvanish : (((((p * q : ℕ) : ℤ) ^ (j'.val + 1) *
          (∑ i : Fin s, (uVal x.1.2 i) ^ (j'.val + 1))) : ℤ) : ZMod (p ^ sj)) = 0 := by
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
        have hdvd1 : ((p ^ sj : ℕ) : ℤ) ∣ ((p ^ (j'.val + 1) : ℕ) : ℤ) :=
          Int.natCast_dvd_natCast.mpr hdiv_j
        have hdvd2 : ((p ^ (j'.val + 1) : ℕ) : ℤ) ∣ ((p * q : ℕ) : ℤ) ^ (j'.val + 1) := by
          rw [Nat.cast_mul, mul_pow, Nat.cast_pow]
          exact dvd_mul_right _ _
        exact (hdvd1.trans hdvd2).trans (dvd_mul_right _ _)
      dsimp [muFin, μ, φ, j']
      rw [Int.cast_add, hvanish, add_zero]
    · intro hdvd
      apply x.2
      have hdiv_p : p ∣ p ^ r := by simpa using Nat.pow_dvd_pow p (by omega : 1 ≤ r)
      have hmat_eq :
          ((Matrix.of fun (i l : Fin (k - d)) =>
            (Polynomial.derivative (φ l)).eval (zVal x.1.1 ⟨i.val, by omega⟩)).map
              (Int.castRingHom (ZMod p))) =
          ((Matrix.of fun (i l : Fin (k - d)) =>
            (Polynomial.derivative (φ l)).eval (((ze x ⟨i.val, by omega⟩).val : ℕ) : ℤ)).map
              (Int.castRingHom (ZMod p))) := by
        ext i l
        simp only [Matrix.map_apply, Matrix.of_apply]
        have h1 := vk_eval_int_cast_zmod_eq (N := p ^ r) (Polynomial.derivative (φ l))
          (zVal x.1.1 ⟨i.val, by omega⟩)
        have h2 := congrArg (ZMod.castHom hdiv_p (ZMod p)) h1
        rw [ZMod.castHom_apply, ZMod.castHom_apply,
            ZMod.cast_intCast hdiv_p, ZMod.cast_intCast hdiv_p] at h2
        exact h2
      have hdet_eq : ((VKJacFirst k d Φ (zVal x.1.1) : ℤ) : ZMod p) =
          (((Matrix.of fun (i l : Fin (k - d)) =>
            (Polynomial.derivative (φ l)).eval
              (((ze x ⟨i.val, by omega⟩).val : ℕ) : ℤ)).det : ℤ) : ZMod p) := by
        let M1 : Matrix (Fin (k - d)) (Fin (k - d)) ℤ := Matrix.of fun i l =>
          (Polynomial.derivative (φ l)).eval (zVal x.1.1 ⟨i.val, by omega⟩)
        let M2 : Matrix (Fin (k - d)) (Fin (k - d)) ℤ := Matrix.of fun i l =>
          (Polynomial.derivative (φ l)).eval (((ze x ⟨i.val, by omega⟩).val : ℕ) : ℤ)
        have hmap1 : ((M1.det : ℤ) : ZMod p) = (M1.map (Int.castRingHom (ZMod p))).det := by
          have h := RingHom.map_det (Int.castRingHom (ZMod p)) M1
          rw [show (Int.castRingHom (ZMod p)).mapMatrix M1 = M1.map (Int.castRingHom (ZMod p)) from by
            ext i l; rfl] at h
          exact h
        have hmap2 : ((M2.det : ℤ) : ZMod p) = (M2.map (Int.castRingHom (ZMod p))).det := by
          have h := RingHom.map_det (Int.castRingHom (ZMod p)) M2
          rw [show (Int.castRingHom (ZMod p)).mapMatrix M2 = M2.map (Int.castRingHom (ZMod p)) from by
            ext i l; rfl] at h
          exact h
        change ((M1.det : ℤ) : ZMod p) = ((M2.det : ℤ) : ZMod p)
        rw [hmap1, hmap2, hmat_eq]
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hdet_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact hdvd
  have hstep2 := vk_key_counting muFin ze C S hS_card hS_mem
  -- Step 3: inject { pair : X × X // (muFin pair.1, ze pair.1) = (muFin pair.2, ze pair.2) } into VKCountL
  have hstep3 :
      Fintype.card { pair : X × X // (muFin pair.1, ze pair.1) = (muFin pair.2, ze pair.2) } ≤
      VKCountL k s P (Q / (p : ℝ)) Φ p q r := by
    unfold VKCountL
    let toL :
        { pair : X × X // (muFin pair.1, ze pair.1) = (muFin pair.2, ze pair.2) } →
        { t : ((Fin k → Fin N) × (Fin k → Fin N)) × ((Fin s → Fin M) × (Fin s → Fin M)) //
          VKCountLCond k s N M Φ p q r t } := fun pair =>
      ⟨((pair.1.1.1.1, pair.1.2.1.1), (pair.1.1.1.2, pair.1.2.1.2)),
       ⟨fun i => by
          have hze : ze pair.1.1 i = ze pair.1.2 i :=
            congrFun (congrArg Prod.snd pair.2) i
          dsimp [ze, zVal] at hze
          rw [Int.cast_natCast, Int.cast_natCast] at hze
          exact (ZMod.natCast_eq_natCast_iff _ _ (p ^ r)).mp hze,
        fun j => by
          have hmu : μ pair.1.1 j = μ pair.1.2 j :=
            congrFun (congrArg Subtype.val (congrArg Prod.fst pair.2)) j
          dsimp [μ, zVal, uVal] at hmu
          rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
          linarith⟩⟩
    have htoL_inj : Function.Injective toL := by
      intro a b hab
      apply Subtype.ext
      have h1 := congrArg (fun x => x.1.1.1) hab
      have h2 := congrArg (fun x => x.1.1.2) hab
      have h3 := congrArg (fun x => x.1.2.1) hab
      have h4 := congrArg (fun x => x.1.2.2) hab
      exact Prod.ext
        (Subtype.ext (Prod.ext h1 h3))
        (Subtype.ext (Prod.ext h2 h4))
    exact vk_card_le_of_inj _ _ toL htoL_inj
  exact hstep1.trans (hstep2.trans (Nat.mul_le_mul_left C hstep3))

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
