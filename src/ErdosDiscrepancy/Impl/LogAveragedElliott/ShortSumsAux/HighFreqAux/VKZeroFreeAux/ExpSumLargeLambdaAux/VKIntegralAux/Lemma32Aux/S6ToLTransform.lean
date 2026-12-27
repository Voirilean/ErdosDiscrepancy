import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.VKIntegralAux.Lemma32Aux.Defs

/-!
# Ford Lemma 3.2, step 5, layer A: the binomial transform `(3.5) ⟹ (3.6)`

Ford, *On the distribution of integers with a divisor in a given interval*
(arXiv:1910.08209), Lemma 3.2, pp. 17–18.  The transformation
`Φ = VKPhiFromΨ k q Ψ c`, `Φ_j = ∑_{ℓ=1}^{j} binom(j,ℓ) (qc)^{j-ℓ} Ψ_ℓ`, is a
triangular change of variables: the system (3.5) of polynomial equations for
`Ψ` implies the system (3.6) for `Φ`, namely

`∑_i (Φ_j(z_i) - Φ_j(w_i)) + (pq)^j ∑_i (u_i^j - v_i^j) = 0`.

This module contains (i) the generic combinatorial/one-variable binomial
machinery (`vk_sum_Icc_eq_range`, `vk_sum_triangle`, `vk_inner_binom`,
`vk_sum_Icc_one_eq_range`, `vk_binom_expand`, `vk_moment_expand`) and the
abstract triangular transform `vk_transform`, and (ii) the glue
`vk_s6_to_l_transform` matching the concrete tuple type of `VKS4Cond`:
expand `VKPhiFromΨ` with `Polynomial.eval_finsetSum`/`eval_mul`/`eval_C`,
interchange the two sums with `Finset.sum_comm`, and reindex
`Fin (j.val + 1) ↔ Finset.range (j.val + 1)` with `Fin.sum_univ_eq_sum_range`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedVariables false

noncomputable section

open scoped BigOperators
open Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-! ### The elementary binomial bookkeeping -/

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

/-! ### The pinned statement and its proof: (3.5) ⟹ (3.6) for `Φ = VKPhiFromΨ k q Ψ c` -/

/-- Ford Lemma 3.2, step 5, layer A: the binomial transform `(3.5) ⟹ (3.6)`.
On the solution tuple `t` of `VKS4Cond` (Ford's (3.5) for `Ψ`), every solution of
(3.5) satisfies the `Φ`-equation (3.6) for `Φ = VKPhiFromΨ k q Ψ c`. -/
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

theorem vk_s6_to_l_transform : VKS6ToLTransformStatement := by
  intro k s d P Ψ q p c N t j h
  -- `Ψe m := Ψ_{m}` with `Ψe m = 0` for `m = 0` and `m > k`
  set Ψe : ℕ → Polynomial ℤ :=
    fun m => if hm : m - 1 < k then Ψ ⟨m - 1, hm⟩ else 0 with hΨe
  -- the `Ψ`-differences (left-hand side of (3.5)) and the `u`-powers
  set A : ℕ → ℤ := fun m => ∑ i : Fin k,
    ((Ψe m).eval (((t.1.1 i).val + 1 : ℕ) : ℤ) -
     (Ψe m).eval (((t.1.2 i).val + 1 : ℕ) : ℤ)) with hA
  set B : ℕ → ℤ := fun m => ∑ i : Fin s,
    (((((t.2.1 i).val + 1 : ℕ) : ℤ) ^ m) - ((((t.2.2 i).val + 1 : ℕ) : ℤ) ^ m)) with hB
  have hAall : ∀ m : ℕ, A m = ∑ i : Fin k,
      ((Ψe m).eval (((t.1.1 i).val + 1 : ℕ) : ℤ) -
       (Ψe m).eval (((t.1.2 i).val + 1 : ℕ) : ℤ)) := fun m => by simp only [hA]
  have hBall : ∀ m : ℕ, B m = ∑ i : Fin s,
      (((((t.2.1 i).val + 1 : ℕ) : ℤ) ^ m) - ((((t.2.2 i).val + 1 : ℕ) : ℤ) ^ m)) :=
    fun m => by simp only [hB]
  have hΨe_val : ∀ m : ℕ, 1 ≤ m → m ≤ j.val + 1 → ∀ (h : m - 1 < k),
      Ψe m = Ψ ⟨m - 1, h⟩ := by
    intro m hm1 hmn h
    simp only [hΨe]
    exact dif_pos h
  -- Step 1: (3.5) is the hypothesis of the abstract transform `vk_transform`
  have hhyp : ∀ m : ℕ, 1 ≤ m → m ≤ j.val + 1 →
      A m + (q : ℤ) ^ m * (∑ l ∈ Finset.Icc 1 m,
        ((m.choose l : ℤ) * (p : ℤ) ^ l * (-(c : ℤ)) ^ (m - l)) * B l) = 0 := by
    intro m hm1 hmn
    have hmk : m - 1 < k := by have := j.isLt; omega
    have hc := h.2 ⟨m - 1, hmk⟩
    have hval : (⟨m - 1, hmk⟩ : Fin k).val + 1 = m := by
      simp only [Fin.val_mk]; omega
    rw [hval] at hc
    have hAeq : A m = ∑ i : Fin k,
        ((Ψ ⟨m - 1, hmk⟩).eval (((t.1.1 i).val + 1 : ℕ) : ℤ) -
         (Ψ ⟨m - 1, hmk⟩).eval (((t.1.2 i).val + 1 : ℕ) : ℤ)) := by
      rw [hAall m]
      exact Finset.sum_congr rfl fun i _ => by rw [hΨe_val m hm1 hmn hmk]
    have hmom : (∑ i : Fin s,
          (((p : ℤ) * (((t.2.1 i).val + 1 : ℕ) : ℤ) - (c : ℤ)) ^ m -
           ((p : ℤ) * (((t.2.2 i).val + 1 : ℕ) : ℤ) - (c : ℤ)) ^ m))
        = ∑ l ∈ Finset.Icc 1 m,
          ((m.choose l : ℤ) * (p : ℤ) ^ l * (-(c : ℤ)) ^ (m - l)) *
            (∑ i : Fin s,
              ((((t.2.1 i).val + 1 : ℕ) : ℤ) ^ l - (((t.2.2 i).val + 1 : ℕ) : ℤ) ^ l)) :=
      vk_moment_expand m (p : ℤ) (c : ℤ)
        (fun i : Fin s => (((t.2.1 i).val + 1 : ℕ) : ℤ))
        (fun i : Fin s => (((t.2.2 i).val + 1 : ℕ) : ℤ))
    rw [hAeq]
    simp only [hBall]
    rw [← hmom]
    exact hc
  -- Step 2: the abstract triangular transform
  have key := vk_transform (j.val + 1) (by omega) A B (q : ℤ) (p : ℤ) (c : ℤ) hhyp
  -- Step 3: expand `Φ = VKPhiFromΨ k q Ψ c` at the `z_i` and `w_i`
  have hPhi_apply : VKPhiFromΨ k q Ψ (c : ℤ) j =
      ∑ ℓ : Fin (j.val + 1),
        Polynomial.C (VKPhiCoef ((q : ℤ) * (c : ℤ)) (j.val + 1) (ℓ.val + 1)) *
          Ψ ⟨ℓ.val, lt_of_lt_of_le ℓ.isLt (Nat.succ_le_of_lt j.isLt)⟩ := rfl
  have hEval : ∀ x : ℤ, (VKPhiFromΨ k q Ψ (c : ℤ) j).eval x =
      ∑ ℓ : Fin (j.val + 1),
        (VKPhiCoef ((q : ℤ) * (c : ℤ)) (j.val + 1) (ℓ.val + 1)) *
          (Ψ ⟨ℓ.val, lt_of_lt_of_le ℓ.isLt (Nat.succ_le_of_lt j.isLt)⟩).eval x := by
    intro x
    rw [hPhi_apply, Polynomial.eval_finset_sum]
    exact Finset.sum_congr rfl fun ℓ _ => by
      rw [Polynomial.eval_mul, Polynomial.eval_C]
  have hPhipart : (∑ i : Fin k,
        ((VKPhiFromΨ k q Ψ (c : ℤ) j).eval (((t.1.1 i).val + 1 : ℕ) : ℤ) -
         (VKPhiFromΨ k q Ψ (c : ℤ) j).eval (((t.1.2 i).val + 1 : ℕ) : ℤ)))
      = ∑ l ∈ Finset.range (j.val + 1),
          ((j.val + 1).choose (l + 1) : ℤ) * ((q : ℤ) * (c : ℤ)) ^ (j.val + 1 - l - 1) *
            A (l + 1) := by
    have hstep : ∀ i : Fin k,
        ((VKPhiFromΨ k q Ψ (c : ℤ) j).eval (((t.1.1 i).val + 1 : ℕ) : ℤ) -
         (VKPhiFromΨ k q Ψ (c : ℤ) j).eval (((t.1.2 i).val + 1 : ℕ) : ℤ))
        = ∑ ℓ : Fin (j.val + 1),
            (VKPhiCoef ((q : ℤ) * (c : ℤ)) (j.val + 1) (ℓ.val + 1)) *
              ((Ψ ⟨ℓ.val, lt_of_lt_of_le ℓ.isLt (Nat.succ_le_of_lt j.isLt)⟩).eval
                  (((t.1.1 i).val + 1 : ℕ) : ℤ) -
               (Ψ ⟨ℓ.val, lt_of_lt_of_le ℓ.isLt (Nat.succ_le_of_lt j.isLt)⟩).eval
                  (((t.1.2 i).val + 1 : ℕ) : ℤ)) := by
      intro i
      rw [hEval, hEval, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun ℓ _ => by ring
    have hmid : ∀ ℓ : Fin (j.val + 1),
        (∑ i : Fin k,
            (VKPhiCoef ((q : ℤ) * (c : ℤ)) (j.val + 1) (ℓ.val + 1)) *
              ((Ψ ⟨ℓ.val, lt_of_lt_of_le ℓ.isLt (Nat.succ_le_of_lt j.isLt)⟩).eval
                  (((t.1.1 i).val + 1 : ℕ) : ℤ) -
               (Ψ ⟨ℓ.val, lt_of_lt_of_le ℓ.isLt (Nat.succ_le_of_lt j.isLt)⟩).eval
                  (((t.1.2 i).val + 1 : ℕ) : ℤ)))
        = (VKPhiCoef ((q : ℤ) * (c : ℤ)) (j.val + 1) (ℓ.val + 1)) * A (ℓ.val + 1) := by
      intro ℓ
      rw [← Finset.mul_sum]
      congr 1
      rw [hAall (ℓ.val + 1)]
      exact Finset.sum_congr rfl fun i _ => by
        rw [hΨe_val (ℓ.val + 1) (by omega) (by have := ℓ.isLt; omega)
          (by have := ℓ.isLt; omega)]
        rfl
    refine Eq.trans (Finset.sum_congr rfl fun i _ => hstep i) ?_
    rw [Finset.sum_comm]
    refine Eq.trans (Finset.sum_congr rfl fun ℓ _ => hmid ℓ) ?_
    rw [Fin.sum_univ_eq_sum_range
      (fun l => VKPhiCoef ((q : ℤ) * (c : ℤ)) (j.val + 1) (l + 1) * A (l + 1)) (j.val + 1)]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl' : l < j.val + 1 := Finset.mem_range.mp hl
    unfold VKPhiCoef
    rw [show j.val + 1 - (l + 1) = j.val + 1 - l - 1 from by omega]
  -- Step 4: assemble
  have hBpart : ((p * q : ℕ) : ℤ) ^ (j.val + 1) *
        (∑ i : Fin s, ((((t.2.1 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1) -
          (((t.2.2 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1)))
      = ((p : ℤ) * (q : ℤ)) ^ (j.val + 1) * B (j.val + 1) := by
    rw [hBall (j.val + 1)]
    have hpq : ((p * q : ℕ) : ℤ) = (p : ℤ) * (q : ℤ) := by push_cast; ring
    rw [hpq]
  rw [hPhipart, hBpart]
  exact key

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
