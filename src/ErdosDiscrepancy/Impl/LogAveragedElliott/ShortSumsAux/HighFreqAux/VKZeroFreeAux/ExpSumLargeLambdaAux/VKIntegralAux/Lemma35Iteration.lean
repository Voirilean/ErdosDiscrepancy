import Mathlib
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.VKIntegralAux.Section3Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.VKIntegralAux.NewtonBase
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.VKIntegralAux.Lemma34Iteration

set_option maxHeartbeats 1600000

noncomputable section

open scoped BigOperators
open Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-!
# Ford Lemma 3.5: iteration of Lemma 3.4 over `n ≤ k²` steps

This module formalizes Lemma 3.5 of K. Ford, *Vinogradov's integral and bounds
for the Riemann zeta function* (Proc. LMS 85 (2002), arXiv:1910.08209,
pp. 22–23), corresponding to card `M02D6C2A1CAH`.

By induction on `n` (`1 ≤ n ≤ k²`), using the Newton–Girard base case
`J_{k,k}(P) ≤ k! P^k` (`vk_completeCount_base`) for `n = 1`, Ford Lemma 3.4
(`vk_lemma34_iteration`) for `P ≥ V^{k+1}`, and the Cauchy–Schwarz shift bound
`J_{s+k,k}(P) ≤ P^{2k} J_{s,k}(P)` for `1 ≤ P < V^{k+1}`, we obtain
`J_{nk,k}(P) ≤ VKCn k (1+ω) V Δ n · P^{2nk - k(k+1)/2 + Δ_n}`
for all real `P ≥ 1`.
-/

/-- Pinned statement of Ford Lemma 3.5 (card `M02D6C2A1CAH`). -/
def VKLemma35Statement : Prop :=
  ∀ (k n : ℕ) (ω V : ℝ) (Δ : ℕ → ℝ) (r : ℕ → ℕ),
    26 ≤ k →
    1 ≤ n → n ≤ k ^ 2 →
    1 / (3 * Real.log (k : ℝ)) ≤ ω → ω ≤ 1 / 2 →
    Real.exp (1.5 + 1.5 / ω) ≤ V →
    (18 / ω) * (k : ℝ) ^ 3 * Real.log (k : ℝ) ≤ V →
    (∀ M : ℝ, V ≤ M → (8 * k ^ 3 : ℕ) ≤ VKPi ((1 + ω) * M) - VKPi M) →
    Δ 1 = (1 / 2 : ℝ) * (k : ℝ) ^ 2 * (1 - 1 / (k : ℝ)) →
    (∀ m : ℕ, 1 ≤ m → m < n →
      4 ≤ r m ∧ r m ≤ k ∧
      0 ≤ 2 * Δ m - ((k - r m : ℕ) : ℝ) * ((k - r m + 1 : ℕ) : ℝ) ∧
      1 / ((k : ℝ) + 1) ≤
        2 * (k : ℝ) / (2 * (r m : ℝ) * (k : ℝ) + 2 * Δ m -
          ((k - r m : ℕ) : ℝ) * ((k - r m + 1 : ℕ) : ℝ)) ∧
      Δ (m + 1) = VKDelta0 k (r m) (Δ m)) →
    ∀ P : ℝ, 1 ≤ P →
      (VKCompleteCount (n * k) k ⌊P⌋₊ : ℝ) ≤
        VKCn k (1 + ω) V Δ n *
          P ^ (2 * ((n * k : ℕ) : ℝ) - (k : ℝ) * ((k : ℝ) + 1) / 2 + Δ n)

section Helpers

/-! ### Section 1: Combinatorial Cauchy–Schwarz bound `J_{s+k,k}(N) ≤ N^{2k} J_{s,k}(N)` -/

private def vkPowSum (m k N : ℕ) (x : Fin m → Fin N) : Fin k → ℤ :=
  fun j => ∑ i : Fin m, (((x i).val + 1 : ℕ) : ℤ) ^ (j.val + 1)

private def vkFiberCard (s k N : ℕ) (v : Fin k → ℤ) : ℕ :=
  (Finset.univ.filter (fun u : Fin s → Fin N => vkPowSum s k N u = v)).card

private lemma vkPowSum_eq_iff (m k N : ℕ) (x y : Fin m → Fin N) :
    vkPowSum m k N x = vkPowSum m k N y ↔
      ∀ j : Fin k, ∑ i : Fin m, ((x i).val + 1) ^ (j.val + 1) =
                   ∑ i : Fin m, ((y i).val + 1) ^ (j.val + 1) := by
  constructor
  · intro h j
    have hj := congrFun h j
    simp only [vkPowSum] at hj
    apply Nat.cast_injective (R := ℤ)
    simpa using hj
  · intro h
    funext j
    simp only [vkPowSum]
    have hj := congrArg (fun n : ℕ => (n : ℤ)) (h j)
    simpa using hj

private lemma vkCompleteCount_eq_sum_sq (s k N : ℕ) :
    VKCompleteCount s k N =
      ∑ v ∈ Finset.univ.image (vkPowSum s k N), (vkFiberCard s k N v) ^ 2 := by
  classical
  let S : Finset (Fin k → ℤ) := Finset.univ.image (vkPowSum s k N)
  have hcard : VKCompleteCount s k N =
      (Finset.univ.filter (fun xy : (Fin s → Fin N) × (Fin s → Fin N) =>
        vkPowSum s k N xy.1 = vkPowSum s k N xy.2)).card := by
    rw [VKCompleteCount, Fintype.card_subtype]
    congr 1
    ext xy
    simp [vkPowSum_eq_iff]
  rw [hcard]
  have hsplit : (Finset.univ.filter (fun xy : (Fin s → Fin N) × (Fin s → Fin N) =>
        vkPowSum s k N xy.1 = vkPowSum s k N xy.2)).card =
      ∑ y : Fin s → Fin N, vkFiberCard s k N (vkPowSum s k N y) := by
    rw [Finset.card_filter]
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [vkFiberCard, Finset.card_filter]
  rw [hsplit]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := vkPowSum s k N) (t := S)
    (fun y _ => Finset.mem_image_of_mem _ (Finset.mem_univ y))]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hconst : ∑ y ∈ Finset.univ.filter (fun u : Fin s → Fin N => vkPowSum s k N u = v),
      vkFiberCard s k N (vkPowSum s k N y) =
      ∑ _y ∈ Finset.univ.filter (fun u : Fin s → Fin N => vkPowSum s k N u = v),
      vkFiberCard s k N v := by
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [(Finset.mem_filter.mp hy).2]
  rw [hconst, Finset.sum_const, smul_eq_mul, sq]
  rfl

private lemma vkShiftCount_le (s k N : ℕ) (δ : Fin k → ℤ) :
    (Finset.univ.filter (fun xy : (Fin s → Fin N) × (Fin s → Fin N) =>
      vkPowSum s k N xy.1 - vkPowSum s k N xy.2 = δ)).card ≤
      VKCompleteCount s k N := by
  classical
  let S : Finset (Fin k → ℤ) := Finset.univ.image (vkPowSum s k N)
  have hsplit : (Finset.univ.filter (fun xy : (Fin s → Fin N) × (Fin s → Fin N) =>
        vkPowSum s k N xy.1 - vkPowSum s k N xy.2 = δ)).card =
      ∑ v ∈ S, vkFiberCard s k N (v + δ) * vkFiberCard s k N v := by
    have h1 : (Finset.univ.filter (fun xy : (Fin s → Fin N) × (Fin s → Fin N) =>
          vkPowSum s k N xy.1 - vkPowSum s k N xy.2 = δ)).card =
        ∑ y : Fin s → Fin N, vkFiberCard s k N (vkPowSum s k N y + δ) := by
      rw [Finset.card_filter, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [vkFiberCard, Finset.card_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hiff : vkPowSum s k N x - vkPowSum s k N y = δ ↔
          vkPowSum s k N x = vkPowSum s k N y + δ := by
        constructor <;> intro h
        · rw [← h]; abel
        · rw [h]; abel
      simp [hiff]
    rw [h1]
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := vkPowSum s k N) (t := S)
      (fun y _ => Finset.mem_image_of_mem _ (Finset.mem_univ y))]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hconst : ∑ y ∈ Finset.univ.filter (fun u : Fin s → Fin N => vkPowSum s k N u = v),
        vkFiberCard s k N (vkPowSum s k N y + δ) =
        ∑ _y ∈ Finset.univ.filter (fun u : Fin s → Fin N => vkPowSum s k N u = v),
        vkFiberCard s k N (v + δ) := by
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [(Finset.mem_filter.mp hy).2]
    rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm]
    rfl
  rw [hsplit, vkCompleteCount_eq_sum_sq]
  have hshift_sq : ∑ v ∈ S, ((vkFiberCard s k N (v + δ) : ℝ) ^ 2) ≤
      ∑ v ∈ S, ((vkFiberCard s k N v : ℝ) ^ 2) := by
    have hinj : Function.Injective (fun v : Fin k → ℤ => v + δ) := add_left_injective δ
    have h1 : ∑ v ∈ S, ((vkFiberCard s k N (v + δ) : ℝ) ^ 2) =
        ∑ w ∈ S.image (· + δ), ((vkFiberCard s k N w : ℝ) ^ 2) := by
      rw [Finset.sum_image (fun a _ b _ h => hinj h)]
    rw [h1]
    have h2 : ∑ w ∈ S.image (· + δ), ((vkFiberCard s k N w : ℝ) ^ 2) =
        ∑ w ∈ (S.image (· + δ)) ∩ S, ((vkFiberCard s k N w : ℝ) ^ 2) := by
      symm
      refine Finset.sum_subset Finset.inter_subset_left fun w hw hnot => ?_
      have hnotS : w ∉ S := fun hS => hnot (Finset.mem_inter.mpr ⟨hw, hS⟩)
      have hzero : vkFiberCard s k N w = 0 := by
        unfold vkFiberCard
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro u _ hu
        exact hnotS (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, hu⟩)
      simp [hzero]
    rw [h2]
    refine Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ => sq_nonneg _
  have hcs : (∑ v ∈ S, (vkFiberCard s k N (v + δ) : ℝ) * (vkFiberCard s k N v : ℝ)) ^ 2 ≤
      (∑ v ∈ S, (vkFiberCard s k N (v + δ) : ℝ) ^ 2) *
        (∑ v ∈ S, (vkFiberCard s k N v : ℝ) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq S
      (fun v => (vkFiberCard s k N (v + δ) : ℝ))
      (fun v => (vkFiberCard s k N v : ℝ))
  have hsum_nonneg : 0 ≤ ∑ v ∈ S, (vkFiberCard s k N v : ℝ) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq : (∑ v ∈ S, (vkFiberCard s k N (v + δ) : ℝ) * (vkFiberCard s k N v : ℝ)) ^ 2 ≤
      (∑ v ∈ S, (vkFiberCard s k N v : ℝ) ^ 2) ^ 2 := by
    calc (∑ v ∈ S, (vkFiberCard s k N (v + δ) : ℝ) * (vkFiberCard s k N v : ℝ)) ^ 2
        ≤ (∑ v ∈ S, (vkFiberCard s k N (v + δ) : ℝ) ^ 2) *
            (∑ v ∈ S, (vkFiberCard s k N v : ℝ) ^ 2) := hcs
      _ ≤ (∑ v ∈ S, (vkFiberCard s k N v : ℝ) ^ 2) *
            (∑ v ∈ S, (vkFiberCard s k N v : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hshift_sq hsum_nonneg
      _ = (∑ v ∈ S, (vkFiberCard s k N v : ℝ) ^ 2) ^ 2 := (sq _).symm
  have hle_R : (∑ v ∈ S, (vkFiberCard s k N (v + δ) : ℝ) * (vkFiberCard s k N v : ℝ)) ≤
      ∑ v ∈ S, (vkFiberCard s k N v : ℝ) ^ 2 := by
    nlinarith [Finset.sum_nonneg (s := S)
      (f := fun v => (vkFiberCard s k N (v + δ) : ℝ) * (vkFiberCard s k N v : ℝ))
      (fun _ _ => by positivity)]
  exact_mod_cast hle_R

private lemma vkCompleteCount_add_le (s k N : ℕ) :
    VKCompleteCount (s + k) k N ≤ N ^ (2 * k) * VKCompleteCount s k N := by
  classical
  let E : ((Fin (s + k) → Fin N) × (Fin (s + k) → Fin N)) ≃
      (((Fin s → Fin N) × (Fin s → Fin N)) × ((Fin k → Fin N) × (Fin k → Fin N))) :=
    { toFun := fun xy =>
        ((fun i => xy.1 (Fin.castAdd k i), fun i => xy.2 (Fin.castAdd k i)),
         (fun i => xy.1 (Fin.natAdd s i), fun i => xy.2 (Fin.natAdd s i)))
      invFun := fun t => (Fin.append t.1.1 t.2.1, Fin.append t.1.2 t.2.2)
      left_inv := fun xy => by
        apply Prod.ext
        · exact Fin.append_castAdd_natAdd
        · exact Fin.append_castAdd_natAdd
      right_inv := fun t => by
        apply Prod.ext
        · apply Prod.ext <;> funext i <;> simp [Fin.append_left]
        · apply Prod.ext <;> funext i <;> simp [Fin.append_right] }
  have hiff : ∀ xy : (Fin (s + k) → Fin N) × (Fin (s + k) → Fin N),
      (∀ j : Fin k, ∑ i : Fin (s + k), ((xy.1 i).val + 1) ^ (j.val + 1) =
                    ∑ i : Fin (s + k), ((xy.2 i).val + 1) ^ (j.val + 1)) ↔
        vkPowSum s k N (E xy).1.1 - vkPowSum s k N (E xy).1.2 =
          vkPowSum k k N (E xy).2.2 - vkPowSum k k N (E xy).2.1 := by
    intro xy
    rw [← vkPowSum_eq_iff]
    have hsplit_eq : ∀ f : Fin (s + k) → Fin N,
        vkPowSum (s + k) k N f =
          vkPowSum s k N (fun i => f (Fin.castAdd k i)) +
            vkPowSum k k N (fun i => f (Fin.natAdd s i)) := by
      intro f
      funext j
      simp only [vkPowSum, Pi.add_apply, Fin.sum_univ_add]
    rw [hsplit_eq xy.1, hsplit_eq xy.2]
    change vkPowSum s k N (E xy).1.1 + vkPowSum k k N (E xy).2.1 =
        vkPowSum s k N (E xy).1.2 + vkPowSum k k N (E xy).2.2 ↔ _
    constructor <;> intro h
    · funext j
      have hj := congrFun h j
      simp only [Pi.add_apply, Pi.sub_apply] at hj ⊢
      linarith
    · funext j
      have hj := congrFun h j
      simp only [Pi.add_apply, Pi.sub_apply] at hj ⊢
      linarith
  have hcard : VKCompleteCount (s + k) k N =
      (Finset.univ.filter fun t : ((Fin s → Fin N) × (Fin s → Fin N)) ×
                         ((Fin k → Fin N) × (Fin k → Fin N)) =>
        vkPowSum s k N t.1.1 - vkPowSum s k N t.1.2 =
          vkPowSum k k N t.2.2 - vkPowSum k k N t.2.1).card := by
    rw [VKCompleteCount, Fintype.card_subtype]
    refine Finset.card_bij (fun xy _ => E xy) (fun xy hxy => ?_)
      (fun _ _ _ _ h => E.injective h) (fun t ht => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy ⊢
      exact (hiff xy).mp hxy
    · refine ⟨E.symm t, ?_, E.apply_symm_apply t⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      rw [hiff, E.apply_symm_apply]
      exact ht
  rw [hcard, Finset.card_filter, Fintype.sum_prod_type_right]
  calc ∑ b : (Fin k → Fin N) × (Fin k → Fin N),
          ∑ a : (Fin s → Fin N) × (Fin s → Fin N),
            (if vkPowSum s k N a.1 - vkPowSum s k N a.2 =
                vkPowSum k k N b.2 - vkPowSum k k N b.1 then 1 else 0)
      = ∑ b : (Fin k → Fin N) × (Fin k → Fin N),
          (Finset.univ.filter (fun a : (Fin s → Fin N) × (Fin s → Fin N) =>
            vkPowSum s k N a.1 - vkPowSum s k N a.2 =
              vkPowSum k k N b.2 - vkPowSum k k N b.1)).card := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.card_filter]
    _ ≤ ∑ _b : (Fin k → Fin N) × (Fin k → Fin N), VKCompleteCount s k N := by
        refine Finset.sum_le_sum fun b _ => vkShiftCount_le s k N _
    _ = N ^ (2 * k) * VKCompleteCount s k N := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_fin, ← pow_add, ← two_mul, smul_eq_mul]

/-! ### Section 2: `VKPhiRec`, `VKJ`, and `VKDelta0` monotonicity -/

private def vkY35 (k r : ℕ) (Δ : ℝ) : ℝ :=
  2 * Δ - ((k - r : ℕ) : ℝ) * ((k - r + 1 : ℕ) : ℝ)

private def vkPhiStar35 (k r : ℕ) (Δ : ℝ) : ℝ :=
  2 * (k : ℝ) / (2 * (r : ℝ) * (k : ℝ) + vkY35 k r Δ)

private lemma vk_poly_id35 {k r : ℕ} (hrk : r ≤ k) (Δ : ℝ) :
    (k : ℝ) ^ 2 + (k : ℝ) + (r : ℝ) ^ 2 - (r : ℝ) - 2 * Δ =
      2 * (r : ℝ) * (k : ℝ) - vkY35 k r Δ := by
  unfold vkY35
  have hsub : ((k - r : ℕ) : ℝ) = (k : ℝ) - (r : ℝ) := Nat.cast_sub hrk
  have hsub1 : ((k - r + 1 : ℕ) : ℝ) = (k : ℝ) - (r : ℝ) + 1 := by
    push_cast [hsub]
    rfl
  rw [hsub, hsub1]
  ring

private lemma vkJ35_spec {k r : ℕ} (hr : 4 ≤ r) (Δ : ℝ) (hy0 : 0 ≤ vkY35 k r Δ) :
    2 ≤ VKJ k r Δ ∧
      10 * VKJ k r Δ ≤ 9 * r ∧
      ((VKJ k r Δ - 1 : ℕ) : ℝ) * ((VKJ k r Δ - 2 : ℕ) : ℝ) ≤ vkY35 k r Δ := by
  let P : ℕ → Prop := fun j =>
    2 ≤ j ∧ ((j - 1 : ℕ) : ℝ) * ((j - 2 : ℕ) : ℝ) ≤ vkY35 k r Δ
  have h2_mem : P 2 := by
    refine ⟨le_rfl, ?_⟩
    simpa using hy0
  have h2_le : 2 ≤ 9 * r / 10 := by omega
  have hge2 : 2 ≤ VKJ k r Δ := Nat.le_findGreatest h2_le h2_mem
  have hle_bound : VKJ k r Δ ≤ 9 * r / 10 := Nat.findGreatest_le (9 * r / 10)
  have hspec : P (VKJ k r Δ) :=
    Nat.findGreatest_spec (m := 2) h2_le h2_mem
  refine ⟨hge2, by omega, hspec.2⟩

private lemma vkPhiRec35_step_sub {k r j t : ℕ} (hk : 0 < k) (hr : 0 < r) (hrk : r ≤ k) (Δ : ℝ)
    (hden : 0 < 2 * (r : ℝ) * (k : ℝ) + vkY35 k r Δ) :
    VKPhiRec k r Δ j (t + 1) - vkPhiStar35 k r Δ =
      ((2 * (r : ℝ) * (k : ℝ) - vkY35 k r Δ +
          ((j - (t + 1) : ℕ) : ℝ) ^ 2 - ((j - (t + 1) : ℕ) : ℝ)) /
        (4 * (k : ℝ) * (r : ℝ))) * (VKPhiRec k r Δ j t - vkPhiStar35 k r Δ) +
      ((((j - (t + 1) : ℕ) : ℝ) ^ 2 - ((j - (t + 1) : ℕ) : ℝ)) /
        (4 * (k : ℝ) * (r : ℝ))) * vkPhiStar35 k r Δ := by
  simp only [VKPhiRec]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden0 : 2 * (r : ℝ) * (k : ℝ) + vkY35 k r Δ ≠ 0 := hden.ne'
  have hpoly := vk_poly_id35 hrk Δ
  set J : ℝ := ((j - (t + 1) : ℕ) : ℝ)
  have hnum : (k : ℝ) ^ 2 + (k : ℝ) + (r : ℝ) ^ 2 - (r : ℝ) + J ^ 2 - J - 2 * Δ =
      2 * (r : ℝ) * (k : ℝ) - vkY35 k r Δ + J ^ 2 - J := by
    linarith [hpoly]
  rw [hnum]
  unfold vkPhiStar35
  field_simp [hk0, hr0, hden0]
  ring

private lemma vkPhiRec35_bounds {k r j : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) (hrk : r ≤ k)
    (hj : 2 ≤ j) (Δ : ℝ)
    (hy0 : 0 ≤ vkY35 k r Δ)
    (hpos : 0 ≤ 2 * (r : ℝ) * (k : ℝ) - vkY35 k r Δ)
    (hjy : ((j - 1 : ℕ) : ℝ) * ((j - 2 : ℕ) : ℝ) ≤ vkY35 k r Δ) :
    ∀ t : ℕ, t ≤ j - 1 →
      vkPhiStar35 k r Δ ≤ VKPhiRec k r Δ j t ∧ VKPhiRec k r Δ j t ≤ 1 / (r : ℝ) := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hden : 0 < 2 * (r : ℝ) * (k : ℝ) + vkY35 k r Δ := by nlinarith
  have hφstar_pos : 0 < vkPhiStar35 k r Δ := by
    unfold vkPhiStar35
    exact div_pos (by positivity) hden
  intro t
  induction t with
  | zero =>
    intro _
    simp only [VKPhiRec]
    refine ⟨?_, le_rfl⟩
    unfold vkPhiStar35
    rw [div_le_div_iff₀ hden hrR]
    nlinarith
  | succ t ih =>
    intro ht
    have ht' : t ≤ j - 1 := by omega
    obtain ⟨hlo, hhi⟩ := ih ht'
    have hstep := vkPhiRec35_step_sub (j := j) (t := t)
      (show 0 < k by omega) (show 0 < r by omega) hrk Δ hden
    set Jnat : ℕ := j - (t + 1)
    set J : ℝ := (Jnat : ℝ)
    have hJ_ge1 : 1 ≤ Jnat := by omega
    have hJ_le : Jnat ≤ j - 1 := by omega
    have hJ_ge1_R : (1 : ℝ) ≤ J := Nat.one_le_cast.mpr hJ_ge1
    have hJ_le_R : J ≤ ((j - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hJ_le
    have hJ2_nonneg : 0 ≤ J ^ 2 - J := by nlinarith
    have hJ2_le_y : J ^ 2 - J ≤ vkY35 k r Δ := by
      have hjm2 : ((j - 2 : ℕ) : ℝ) = ((j - 1 : ℕ) : ℝ) - 1 := by
        have h1 : j - 1 = (j - 2) + 1 := by omega
        have h2 : ((j - 1 : ℕ) : ℝ) = ((j - 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h1
        linarith
      have hprod : J ^ 2 - J ≤ ((j - 1 : ℕ) : ℝ) * ((j - 2 : ℕ) : ℝ) := by
        rw [hjm2]
        nlinarith
      linarith
    set c : ℝ := (2 * (r : ℝ) * (k : ℝ) - vkY35 k r Δ + J ^ 2 - J) / (4 * (k : ℝ) * (r : ℝ))
    have hc_nonneg : 0 ≤ c := by
      apply div_nonneg
      · linarith
      · positivity
    have hc_le_half : c ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    constructor
    · have h1 : 0 ≤ c * (VKPhiRec k r Δ j t - vkPhiStar35 k r Δ) :=
        mul_nonneg hc_nonneg (sub_nonneg.mpr hlo)
      have h2 : 0 ≤ ((J ^ 2 - J) / (4 * (k : ℝ) * (r : ℝ))) * vkPhiStar35 k r Δ := by positivity
      linarith
    · have hrec : VKPhiRec k r Δ j (t + 1) = 1 / (2 * (r : ℝ)) + c * VKPhiRec k r Δ j t := by
        simp only [VKPhiRec, c]
        have hpoly := vk_poly_id35 hrk Δ
        have hnum : (k : ℝ) ^ 2 + (k : ℝ) + (r : ℝ) ^ 2 - (r : ℝ) + J ^ 2 - J - 2 * Δ =
            2 * (r : ℝ) * (k : ℝ) - vkY35 k r Δ + J ^ 2 - J := by
          linarith [hpoly]
        rw [hnum]
      rw [hrec]
      have hφt_nonneg : 0 ≤ VKPhiRec k r Δ j t := le_trans hφstar_pos.le hlo
      have hmul : c * VKPhiRec k r Δ j t ≤ (1 / 2) * (1 / (r : ℝ)) :=
        mul_le_mul hc_le_half hhi hφt_nonneg (by norm_num)
      have hsum : 1 / (2 * (r : ℝ)) + (1 / 2) * (1 / (r : ℝ)) = 1 / (r : ℝ) := by
        field_simp [hrR.ne']
        ring
      linarith

private lemma vkDelta0_le_self {k r : ℕ} (hk : 1 ≤ k) (hr : 4 ≤ r) (hrk : r ≤ k) (Δ : ℝ)
    (hy0 : 0 ≤ vkY35 k r Δ)
    (hpos : 0 ≤ 2 * (r : ℝ) * (k : ℝ) - vkY35 k r Δ) :
    VKDelta0 k r Δ ≤ Δ := by
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  obtain ⟨hj2, _, hjy⟩ := vkJ35_spec hr Δ hy0
  have hφ1_le : VKPhiRec k r Δ (VKJ k r Δ) (VKJ k r Δ - 1) ≤ 1 / (r : ℝ) :=
    (vkPhiRec35_bounds hk (by omega) hrk hj2 Δ hy0 hpos hjy (VKJ k r Δ - 1) le_rfl).2
  unfold VKDelta0
  dsimp only
  set φ1 := VKPhiRec k r Δ (VKJ k r Δ) (VKJ k r Δ - 1)
  have hpoly := vk_poly_id35 hrk Δ
  have hlin : Δ * (1 - φ1) - (k : ℝ) +
      φ1 / 2 * ((k : ℝ) ^ 2 + (k : ℝ) + (r : ℝ) ^ 2 - (r : ℝ)) =
      Δ - (k : ℝ) + (φ1 / 2) * (2 * (r : ℝ) * (k : ℝ) - vkY35 k r Δ) := by
    have hpoly' : (k : ℝ) ^ 2 + (k : ℝ) + (r : ℝ) ^ 2 - (r : ℝ) =
        2 * (r : ℝ) * (k : ℝ) - vkY35 k r Δ + 2 * Δ := by linarith
    rw [hpoly']
    ring
  rw [hlin]
  have hmul : (φ1 / 2) * (2 * (r : ℝ) * (k : ℝ) - vkY35 k r Δ) ≤
      ((1 / (r : ℝ)) / 2) * (2 * (r : ℝ) * (k : ℝ) - vkY35 k r Δ) :=
    mul_le_mul_of_nonneg_right (by linarith) hpos
  have hsimp : ((1 / (r : ℝ)) / 2) * (2 * (r : ℝ) * (k : ℝ) - vkY35 k r Δ) =
      (k : ℝ) - vkY35 k r Δ / (2 * (r : ℝ)) := by
    field_simp [hrR.ne']
    ring
  have hdiv_nonneg : 0 ≤ vkY35 k r Δ / (2 * (r : ℝ)) := by positivity
  linarith

private lemma vkCn_nonneg (k : ℕ) (η V : ℝ) (Δ : ℕ → ℝ) (hη : 0 ≤ η) (hV : 0 ≤ V) :
    ∀ n : ℕ, 0 ≤ VKCn k η V Δ n
  | 0 => by simp [VKCn]
  | 1 => by simp [VKCn]
  | n + 2 => by
    simp only [VKCn]
    apply mul_nonneg (vkCn_nonneg k η V Δ hη hV (n + 1))
    apply le_max_of_le_left
    positivity

end Helpers

/-! ### Section 3: Main theorem (Ford Lemma 3.5) -/

/-- Pinned theorem for card `M02D6C2A1CAH` (Ford Lemma 3.5):
iterating Ford Lemma 3.4 over `1 ≤ n ≤ k²` steps yields
`J_{nk,k}(P) ≤ VKCn k (1+ω) V Δ n · P^{2nk - k(k+1)/2 + Δ_n}` for all `P ≥ 1`. -/
theorem vk_lemma35_iteration : VKLemma35Statement := by
  intro k n ω V Δ r hk hn1 hnk2 hω1 hω2 hV1 hV2 hPi hΔ1 hstep
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hlogk_pos : 0 < Real.log (k : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < k by omega))
  have hω_pos : 0 < ω := lt_of_lt_of_le (by positivity) hω1
  have hη_nonneg : 0 ≤ 1 + ω := by linarith
  have hV_pos : 0 < V := lt_of_lt_of_le (Real.exp_pos _) hV1
  have hV_nonneg : 0 ≤ V := hV_pos.le
  -- Prove by induction on `m` (for `1 ≤ m ≤ n`) both the `J_{mk,k}` bound and `Δ m ≤ Δ 1`.
  have hmain : ∀ m : ℕ, 1 ≤ m → m ≤ n →
      Δ m ≤ (1 / 2 : ℝ) * (k : ℝ) ^ 2 * (1 - 1 / (k : ℝ)) ∧
      ∀ P : ℝ, 1 ≤ P →
        (VKCompleteCount (m * k) k ⌊P⌋₊ : ℝ) ≤
          VKCn k (1 + ω) V Δ m *
            P ^ (2 * ((m * k : ℕ) : ℝ) - (k : ℝ) * ((k : ℝ) + 1) / 2 + Δ m) := by
    intro m
    induction m with
    | zero => intro hm1; omega
    | succ m ih =>
      intro _ hmn
      cases m with
      | zero =>
        -- Base case `m = 1`: `J_{k,k}(P) ≤ k! P^k` via `vk_completeCount_base`.
        refine ⟨hΔ1.le, fun P hP1 => ?_⟩
        have hP_pos : 0 < P := lt_of_lt_of_le zero_lt_one hP1
        have hfl_ge1 : 1 ≤ ⌊P⌋₊ := Nat.le_floor (by simpa using hP1)
        have hbase : (VKCompleteCount k k ⌊P⌋₊ : ℝ) ≤
            (Nat.factorial k : ℝ) * ((⌊P⌋₊ : ℕ) : ℝ) ^ k := by
          exact_mod_cast vk_completeCount_base k ⌊P⌋₊ (by omega) hfl_ge1
        have hfl_le : ((⌊P⌋₊ : ℕ) : ℝ) ≤ P := Nat.floor_le hP_pos.le
        have hpow_le : ((⌊P⌋₊ : ℕ) : ℝ) ^ k ≤ P ^ k :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hfl_le k
        have hexp : 2 * (((1 * k : ℕ) : ℝ)) - (k : ℝ) * ((k : ℝ) + 1) / 2 + Δ 1 = (k : ℝ) := by
          rw [hΔ1, one_mul]
          field_simp [hk_pos.ne']
          ring
        simp only [Nat.zero_add]
        rw [hexp, Real.rpow_natCast, one_mul]
        simp only [VKCn]
        exact hbase.trans (mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _))
      | succ m' =>
        -- Inductive step from `m = m' + 1` to `m + 1 = m' + 2`.
        set m := m' + 1
        have hm1 : 1 ≤ m := Nat.succ_pos m'
        have hmltn : m < n := by omega
        obtain ⟨hΔm_le, hIH⟩ := ih hm1 hmltn.le
        obtain ⟨hrm4, hrmk, hy0, hφstar_ge, hΔnext⟩ := hstep m hm1 hmltn
        have hrm_pos : 0 < r m := by omega
        have hpos_m : 0 ≤ 2 * (r m : ℝ) * (k : ℝ) - vkY35 k (r m) (Δ m) := by
          rw [← vk_poly_id35 hrmk (Δ m)]
          have h2Δ : 2 * Δ m ≤ (k : ℝ) ^ 2 - (k : ℝ) := by
            have h1 : 2 * ((1 / 2 : ℝ) * (k : ℝ) ^ 2 * (1 - 1 / (k : ℝ))) =
                (k : ℝ) ^ 2 - (k : ℝ) := by
              field_simp [hk_pos.ne']
              ring
            linarith
          have hrR : (4 : ℝ) ≤ (r m : ℝ) := by exact_mod_cast hrm4
          nlinarith
        have hΔ_dec : Δ (m + 1) ≤ Δ m := by
          rw [hΔnext]
          exact vkDelta0_le_self (by omega) hrm4 hrmk (Δ m) hy0 hpos_m
        refine ⟨hΔ_dec.trans hΔm_le, fun P hP1 => ?_⟩
        have hP_pos : 0 < P := lt_of_lt_of_le zero_lt_one hP1
        have hCm_nonneg : 0 ≤ VKCn k (1 + ω) V Δ m :=
          vkCn_nonneg k (1 + ω) V Δ hη_nonneg hV_nonneg m
        have hCn_eq : VKCn k (1 + ω) V Δ (m + 1) =
            VKCn k (1 + ω) V Δ m *
              max ((k : ℝ) ^ (3 * k) * (1 + ω) ^ ((4 * k * m + k ^ 2 : ℕ) : ℝ))
                (V ^ (((k + 1 : ℕ) : ℝ) * (Δ m - Δ (m + 1)))) := rfl
        have hmul_eq : (m + 1) * k = m * k + k := by ring
        rw [hmul_eq]
        by_cases hPV : V ^ (k + 1) ≤ P
        · -- Case 1: `P ≥ V^{k+1}` — apply Ford Lemma 3.4 (`vk_lemma34_iteration`).
          obtain ⟨hj2, hj9, hjy⟩ := vkJ35_spec hrm4 (Δ m) hy0
          have hφ_ge : ∀ i : ℕ, 1 ≤ i → i ≤ VKJ k (r m) (Δ m) →
              1 / ((k : ℝ) + 1) ≤ VKPhiRec k (r m) (Δ m) (VKJ k (r m) (Δ m))
                (VKJ k (r m) (Δ m) - i) := by
            intro i hi1 hij
            have ht : VKJ k (r m) (Δ m) - i ≤ VKJ k (r m) (Δ m) - 1 := by omega
            have hlo := (vkPhiRec35_bounds (by omega) hrm_pos hrmk hj2 (Δ m) hy0 hpos_m hjy
              (VKJ k (r m) (Δ m) - i) ht).1
            rw [vkPhiStar35, vkY35, ← add_sub_assoc] at hlo
            exact hφstar_ge.trans hlo
          have hmk_ge : k ≤ m * k := Nat.le_mul_of_pos_left k hm1
          have hmk_le : m * k ≤ k ^ 3 := by
            have h1 : m ≤ k ^ 2 := by omega
            calc m * k ≤ k ^ 2 * k := Nat.mul_le_mul_right k h1
              _ = k ^ 3 := by ring
          have h34 := vk_lemma34_iteration k (r m) (m * k) (VKJ k (r m) (Δ m))
            (VKCn k (1 + ω) V Δ m) (Δ m) ω V P
            hk hrm4 hrmk hmk_ge hmk_le hCm_nonneg hIH
            hj2 hj9 hjy hφ_ge hω1 hω2 hV1 hV2 hPi hPV
          have hΔnext_eq :
              Δ m * (1 - VKPhiRec k (r m) (Δ m) (VKJ k (r m) (Δ m)) (VKJ k (r m) (Δ m) - 1)) -
                  (k : ℝ) +
                VKPhiRec k (r m) (Δ m) (VKJ k (r m) (Δ m)) (VKJ k (r m) (Δ m) - 1) / 2 *
                  ((k : ℝ) ^ 2 + (k : ℝ) + (r m : ℝ) ^ 2 - (r m : ℝ)) =
              Δ (m + 1) := by
            rw [hΔnext]
            rfl
          rw [hΔnext_eq] at h34
          rw [hCn_eq]
          have hcoef_le :
              (k : ℝ) ^ (3 * k) * (1 + ω) ^ (4 * (m * k) + k ^ 2) * VKCn k (1 + ω) V Δ m ≤
                VKCn k (1 + ω) V Δ m *
                  max ((k : ℝ) ^ (3 * k) * (1 + ω) ^ ((4 * k * m + k ^ 2 : ℕ) : ℝ))
                    (V ^ (((k + 1 : ℕ) : ℝ) * (Δ m - Δ (m + 1)))) := by
            have hpow_eq : (1 + ω) ^ (4 * (m * k) + k ^ 2) =
                (1 + ω) ^ ((4 * k * m + k ^ 2 : ℕ) : ℝ) := by
              rw [Real.rpow_natCast]
              congr 1
              ring
            rw [hpow_eq, mul_comm ((k : ℝ) ^ (3 * k) * _)]
            exact mul_le_mul_of_nonneg_left (le_max_left _ _) hCm_nonneg
          exact h34.trans (mul_le_mul_of_nonneg_right hcoef_le (Real.rpow_nonneg hP_pos.le _))
        · -- Case 2: `1 ≤ P < V^{k+1}` — use `J_{mk+k,k}(⌊P⌋) ≤ ⌊P⌋^{2k} J_{mk,k}(⌊P⌋)`.
          have hPV_le : P ≤ V ^ (k + 1) := le_of_not_ge hPV
          have htriv : (VKCompleteCount (m * k + k) k ⌊P⌋₊ : ℝ) ≤
              ((⌊P⌋₊ : ℕ) : ℝ) ^ (2 * k) * (VKCompleteCount (m * k) k ⌊P⌋₊ : ℝ) := by
            exact_mod_cast vkCompleteCount_add_le (m * k) k ⌊P⌋₊
          have hfl_pow : ((⌊P⌋₊ : ℕ) : ℝ) ^ (2 * k) ≤ P ^ (2 * k) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hP_pos.le) (2 * k)
          have hIH_P := hIH P hP1
          have h1 : (VKCompleteCount (m * k + k) k ⌊P⌋₊ : ℝ) ≤
              P ^ (2 * k) *
                (VKCn k (1 + ω) V Δ m *
                  P ^ (2 * ((m * k : ℕ) : ℝ) - (k : ℝ) * ((k : ℝ) + 1) / 2 + Δ m)) := by
            calc (VKCompleteCount (m * k + k) k ⌊P⌋₊ : ℝ)
                ≤ ((⌊P⌋₊ : ℕ) : ℝ) ^ (2 * k) * (VKCompleteCount (m * k) k ⌊P⌋₊ : ℝ) := htriv
              _ ≤ P ^ (2 * k) * (VKCompleteCount (m * k) k ⌊P⌋₊ : ℝ) :=
                  mul_le_mul_of_nonneg_right hfl_pow (Nat.cast_nonneg _)
              _ ≤ P ^ (2 * k) *
                    (VKCn k (1 + ω) V Δ m *
                      P ^ (2 * ((m * k : ℕ) : ℝ) - (k : ℝ) * ((k : ℝ) + 1) / 2 + Δ m)) :=
                  mul_le_mul_of_nonneg_left hIH_P (by positivity)
          have hP_combine :
              P ^ (2 * k) *
                (VKCn k (1 + ω) V Δ m *
                  P ^ (2 * ((m * k : ℕ) : ℝ) - (k : ℝ) * ((k : ℝ) + 1) / 2 + Δ m)) =
              VKCn k (1 + ω) V Δ m * P ^ (Δ m - Δ (m + 1)) *
                P ^ (2 * ((m * k + k : ℕ) : ℝ) - (k : ℝ) * ((k : ℝ) + 1) / 2 + Δ (m + 1)) := by
            rw [← Real.rpow_natCast P (2 * k)]
            have hmul_assoc :
                P ^ ((2 * k : ℕ) : ℝ) *
                  (VKCn k (1 + ω) V Δ m *
                    P ^ (2 * ((m * k : ℕ) : ℝ) - (k : ℝ) * ((k : ℝ) + 1) / 2 + Δ m)) =
                VKCn k (1 + ω) V Δ m *
                  (P ^ ((2 * k : ℕ) : ℝ) *
                    P ^ (2 * ((m * k : ℕ) : ℝ) - (k : ℝ) * ((k : ℝ) + 1) / 2 + Δ m)) := by ring
            rw [hmul_assoc, mul_assoc (VKCn k (1 + ω) V Δ m), ← Real.rpow_add hP_pos,
              ← Real.rpow_add hP_pos]
            congr 2
            push_cast
            ring
          have hP_le_V : P ^ (Δ m - Δ (m + 1)) ≤
              V ^ (((k + 1 : ℕ) : ℝ) * (Δ m - Δ (m + 1))) := by
            calc P ^ (Δ m - Δ (m + 1))
                ≤ (V ^ (k + 1)) ^ (Δ m - Δ (m + 1)) :=
                  Real.rpow_le_rpow hP_pos.le hPV_le (sub_nonneg.mpr hΔ_dec)
              _ = (V ^ ((k + 1 : ℕ) : ℝ)) ^ (Δ m - Δ (m + 1)) := by
                  rw [Real.rpow_natCast]
              _ = V ^ (((k + 1 : ℕ) : ℝ) * (Δ m - Δ (m + 1))) := by
                  rw [← Real.rpow_mul hV_nonneg]
          rw [hP_combine] at h1
          rw [hCn_eq]
          have hcoef_le :
              VKCn k (1 + ω) V Δ m * P ^ (Δ m - Δ (m + 1)) ≤
                VKCn k (1 + ω) V Δ m *
                  max ((k : ℝ) ^ (3 * k) * (1 + ω) ^ ((4 * k * m + k ^ 2 : ℕ) : ℝ))
                    (V ^ (((k + 1 : ℕ) : ℝ) * (Δ m - Δ (m + 1)))) :=
            mul_le_mul_of_nonneg_left (hP_le_V.trans (le_max_right _ _)) hCm_nonneg
          exact h1.trans (mul_le_mul_of_nonneg_right hcoef_le (Real.rpow_nonneg hP_pos.le _))
  exact (hmain n hn1 le_rfl).2

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
