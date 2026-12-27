import Mathlib
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.VKIntegralAux.Lemma32Aux.Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.VKIntegralAux.WooleyLemma
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.VKIntegralAux.VandermondeLemma

/-!
# Draft for card `FIX_M02D6C2A1CAE_S6L` (Ford Lemma 3.2, step 5, pp. 17-18)

**Status of this draft.**  Everything in this file **compiles with no `sorry`**
(checked with `vl.sh check --kind LEAN`, remote Lean 4.16 / current Mathlib):
the generic combinatorial API (`vk_sum_sq_le`, `vk_card_fibers`, `vk_card_diag`,
`vk_card_sq_le`, `vk_sum_Icc_eq_range`, `vk_sum_Icc_one_eq_range`,
`vk_sum_triangle`, `vk_inner_binom`) and the **complete binomial transform**
of Ford p. 17 (`vk_binom_expand`, `vk_moment_expand`, `vk_transform`), i.e. the
implication "(3.5) ⟹ (3.6)" in the abstract form

`A m + q ^ m * ∑_{l ∈ Icc 1 m} C m l p ^ l (-c) ^ (m-l) B l = 0  (1 ≤ m ≤ n)`
`⟹ ∑_{l < n} C n (l+1) (q c) ^ (n-l-1) A (l+1) + (p q) ^ n B n = 0`.

**What is still missing** (see the maintenance cards
`FIX_M02D6C2A1CAE_S6L_TR`, `FIX_M02D6C2A1CAE_S6L_BD`):

1. `vk_s6_to_l_transform` (card `_TR`): glue `vk_transform` to the concrete
   tuple type of `VKS4Cond`, i.e. expand `VKPhiFromΨ` and reindex
   `Fin (j.val+1) ↔ Icc 1 (j.val+1)` (the statement is written at the bottom
   of this file, after the `end` of the namespace).
2. `vk_bstar_bound` (card `_BD`): Wooley's Lemma 2.4 plus the count of the
   target lifts gives `|B*(m)| ≤ (k-d)! p^{(r-d-1)(r-d)/2 + rd}`.
3. The Cauchy–Schwarz/double-counting assembly of the pinned statement
   `VKS6ToLStatement` (card `FIX_M02D6C2A1CAE_S6L`).

-/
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

/-! ### The triangle swap and the alternating binomial identity -/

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

/-- Ford Lemma 3.2, the triangular change of variables `Ψ ↦ Φ` (p. 17): if `A`
satisfies the equations (3.5) then the `Φ`-transformed equations (3.6) hold. -/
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
  -- the triangular double sum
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
  -- Step 1: rewrite the first sum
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
  -- Step 2: evaluate the double sum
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

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux


/-! ### Remaining work: the pinned statement of card `FIX_M02D6C2A1CAE_S6L_TR`

The transform card should deliver exactly the following theorem (the
`(3.5) ⟹ (3.6)` step for the concrete solution type of `VKS4Cond`); it is the
only new mathematics left in that card, the machinery above being complete.

def VKS6ToLTransformStatement : Prop :=
  ∀ (k s d : ℕ) (P : ℝ) (Ψ : Fin k → Polynomial ℤ) (q p c : ℕ) (N : ℕ)
    (t : ((Fin k → Fin ⌊P⌋₊) × (Fin k → Fin ⌊P⌋₊)) ×
       ((Fin s → Fin N) × (Fin s → Fin N))) (j : Fin k),
    VKS4Cond k s d P Ψ q p c (N := N) t →
    (∑ i : Fin k, ((VKPhiFromΨ k q Ψ (c : ℤ) j).eval (((t.1.1 i).val + 1 : ℕ) : ℤ) -
        (VKPhiFromΨ k q Ψ (c : ℤ) j).eval (((t.1.2 i).val + 1 : ℕ) : ℤ))) +
      ((p * q : ℕ) : ℤ) ^ (j.val + 1) *
        (∑ i : Fin s, ((((t.2.1 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1) -
          (((t.2.2 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1))) = 0

Proof sketch: put `A m := ∑ i, ((Ψext m).eval (z i) - (Ψext m).eval (w i))` with
`Ψext m := if h : m - 1 < k then Ψ ⟨m - 1, h⟩ else 0`, and
`B n := ∑ i, (u i ^ n - v i ^ n)`.  `vk_moment_expand` turns the hypothesis
`VKS4Cond` into the hypothesis of `vk_transform`, and unfolding `VKPhiFromΨ`
(as in `Defs.lean`) together with `Finset.sum_comm` and
`Finset.sum_range_succ`/`Fin.sum_univ_eq_sum_range` identifies its conclusion
with the displayed left-hand side.
-/
