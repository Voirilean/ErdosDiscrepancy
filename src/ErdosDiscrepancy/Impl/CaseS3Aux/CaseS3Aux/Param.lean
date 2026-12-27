import ErdosDiscrepancy.Impl.CaseS3Aux.CaseS3Aux.Defs

noncomputable section

open scoped BigOperators Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-! # Ford Lemma 4.1 (`S₃` case): parametrisation `I₂ ≤ N₂`

For `t < s` and `B ⊆ C(P, R)`, every `s`-tuple `x : Fin s → B` satisfying
`VKCase3TuplePred k h t s r P ⟨t, hts⟩ x` is parametrized by `(g, X, u, d, w)` where:
- `X : Fin t → B` is the prefix `(x₀, …, x_{t-1})`,
- `u : Fin (s - t - 1) → B` is the suffix `(x_{t+1}, …, x_{s-1})`,
- `d ∣ x_t` with `(d : ℝ) ≤ P^{1/r}` and `w = x_t / d`,
- `g = s₀(w) ∈ VKCase3Gset P R` divides `J(X)`.

Since `(X, u, d * w)` uniquely recovers `x` and preserves all power sums, sending
`(x, y) ↦ (toParam x, toParam y)` gives an injection from the `I₂` solution set into
the `N₂` solution set, proving `VKCase3I2 ≤ VKCase3N2`.
-/

/-- Partition of `Fin s` (for `t < s`) into the prefix `Fin t`, the suffix `Fin (s - t - 1)`,
and the distinguished index `⟨t, hts⟩`. -/
private def finSplitEquiv {t s : ℕ} (hts : t < s) :
    Fin t ⊕ Fin (s - t - 1) ⊕ Unit ≃ Fin s where
  toFun
    | Sum.inl i => ⟨i.1, lt_trans i.2 hts⟩
    | Sum.inr (Sum.inl i) => ⟨t + 1 + i.1, by omega⟩
    | Sum.inr (Sum.inr ()) => ⟨t, hts⟩
  invFun i :=
    if h1 : i.1 < t then Sum.inl ⟨i.1, h1⟩
    else if h2 : i.1 = t then Sum.inr (Sum.inr ())
    else Sum.inr (Sum.inl ⟨i.1 - t - 1, by omega⟩)
  left_inv z := by
    rcases z with i | i | ⟨⟩
    · simp [i.2]
    · have h1 : ¬ (t + 1 + i.1 < t) := by omega
      have h2 : ¬ (t + 1 + i.1 = t) := by omega
      simp only [h1, dite_false, h2]
      congr 1; congr 1; ext; dsimp; omega
    · simp
  right_inv i := by
    by_cases h1 : i.1 < t
    · simp [h1]
    · by_cases h2 : i.1 = t
      · dsimp only
        rw [dif_neg h1, dif_pos h2]
        ext; exact h2.symm
      · dsimp only
        rw [dif_neg h1, dif_neg h2]
        ext; dsimp; omega

private theorem fin_sum_split {t s : ℕ} (hts : t < s) (f : Fin s → ℕ) :
    ∑ i : Fin s, f i =
      (∑ i : Fin t, f ⟨i.1, lt_trans i.2 hts⟩) +
        (∑ i : Fin (s - t - 1), f ⟨t + 1 + i.1, by omega⟩) +
        f ⟨t, hts⟩ := by
  rw [← Fintype.sum_equiv (finSplitEquiv hts) (fun z => f (finSplitEquiv hts z)) f (fun _ => rfl)]
  simp [finSplitEquiv, Fintype.sum_sum_type, add_assoc]

/-- Parametrize a single tuple `x : Fin s → B` satisfying `VKCase3TuplePred` at `⟨t, hts⟩`. -/
private def singleToParam {k h t s r : ℕ} {P R : ℝ} {B : Finset ℕ}
    (hB : B ⊆ VKSmoothSet P R) (hts : t < s)
    (x : Fin s → B) (hx : VKCase3TuplePred k h t s r P ⟨t, hts⟩ (fun i => (x i : ℕ))) :
    { p : VKCase3ParamType t s r P R B //
      VKCase3ParamPred k h t s r P R B p ∧
      (∀ i : Fin t, p.2.1 i = x ⟨i.1, lt_trans i.2 hts⟩) ∧
      (∀ i : Fin (s - t - 1), p.2.2.1 i = x ⟨t + 1 + i.1, by omega⟩) ∧
      (p.2.2.2.1 : ℕ) * (p.2.2.2.2 : ℕ) = (x ⟨t, hts⟩ : ℕ) } := by
  let X : Fin t → B := fun i => x ⟨i.1, lt_trans i.2 hts⟩
  let u : Fin (s - t - 1) → B := fun i => x ⟨t + 1 + i.1, by omega⟩
  have hpref : VKPrefix s t (fun i => (x i : ℕ)) = fun i => (X i : ℕ) := by
    funext i
    simp only [VKPrefix, X, dif_pos (lt_trans i.2 hts)]
  have hJne : VKJac41 h k t (fun i => (X i : ℕ)) ≠ 0 := by
    rw [← hpref]; exact hx.1
  have hdvd_rel : VKDvdRel (P ^ ((1 : ℝ) / (r : ℝ))) (x ⟨t, hts⟩ : ℕ)
      (VKJac41 h k t (fun i => (X i : ℕ))) := by
    rw [← hpref]; exact hx.2
  let xt : ℕ := (x ⟨t, hts⟩ : ℕ)
  have hxt_mem : xt ∈ VKSmoothSet P R := hB (x ⟨t, hts⟩).2
  obtain ⟨hxt1, hxtP, hxt_primes⟩ := (mem_VKSmoothSet P R xt).mp hxt_mem
  have hxt_ne : xt ≠ 0 := by omega
  let d : ℕ := Classical.choose hdvd_rel
  have hd : d ∣ xt ∧ (d : ℝ) ≤ P ^ ((1 : ℝ) / (r : ℝ)) ∧
      VKSqfreeKernel (xt / d) ∣ VKSqfreeKernel (VKJac41 h k t (fun i => (X i : ℕ))).natAbs :=
    Classical.choose_spec hdvd_rel
  let w : ℕ := xt / d
  have hdw_eq : d * w = xt := Nat.mul_div_cancel' hd.1
  have hd_ne : d ≠ 0 := fun h0 => hxt_ne (by rw [← hdw_eq, h0, zero_mul])
  have hw_ne : w ≠ 0 := fun h0 => hxt_ne (by rw [← hdw_eq, h0, mul_zero])
  have hw_dvd : w ∣ xt := ⟨d, by rw [mul_comm, hdw_eq]⟩
  have hd_mem : d ∈ VKSmoothSet (P ^ ((1 : ℝ) / (r : ℝ))) R := by
    rw [mem_VKSmoothSet]
    exact ⟨Nat.pos_of_ne_zero hd_ne, Nat.le_floor hd.2.1,
      fun p hp hpd => hxt_primes p hp (dvd_trans hpd hd.1)⟩
  have hw_mem : w ∈ VKSmoothSet P R := by
    rw [mem_VKSmoothSet]
    exact ⟨Nat.pos_of_ne_zero hw_ne, le_trans (Nat.le_of_dvd (by omega) hw_dvd) hxtP,
      fun p hp hpw => hxt_primes p hp (dvd_trans hpw hw_dvd)⟩
  let g : ℕ := VKSqfreeKernel w
  have hg_dvd_w : g ∣ w := VKSqfreeKernel_dvd w
  have hg_pos : 0 < g := VKSqfreeKernel_pos w
  have hg_mem : g ∈ VKCase3Gset P R := by
    rw [mem_VKCase3Gset, mem_VKSmoothSet]
    refine ⟨⟨by omega, le_trans (Nat.le_of_dvd (by omega) (dvd_trans hg_dvd_w hw_dvd)) hxtP,
      fun p hp hpg => hxt_primes p hp (dvd_trans hpg (dvd_trans hg_dvd_w hw_dvd))⟩,
      VKSqfreeKernel_squarefree w⟩
  have hg_dvd_J : (g : ℤ) ∣ VKJac41 h k t (fun i => (X i : ℕ)) := by
    have hnat : g ∣ (VKJac41 h k t (fun i => (X i : ℕ))).natAbs :=
      dvd_trans hd.2.2 (VKSqfreeKernel_dvd _)
    exact Int.natCast_dvd.mpr hnat
  refine ⟨(⟨g, hg_mem⟩, X, u, ⟨d, hd_mem⟩, ⟨w, hw_mem⟩), ?_, fun _ => rfl, fun _ => rfl, hdw_eq⟩
  exact ⟨hJne, hg_dvd_J, rfl, by simpa only [hdw_eq] using hxt_mem⟩

/-- Parametrisation inequality `I₂(t) ≤ N₂` for `B ⊆ C(P, R)` and `t < s`. -/
theorem vk_case3_I2_le_N2 (k h t s r : ℕ) (P R : ℝ) (B : Finset ℕ)
    (hB : B ⊆ VKSmoothSet P R) (hts : t < s) :
    (VKCase3I2 k h t s r P B ⟨t, hts⟩ : ℝ) ≤ (VKCase3N2 k h t s r P R B : ℝ) := by
  suffices hnat : VKCase3I2 k h t s r P B ⟨t, hts⟩ ≤ VKCase3N2 k h t s r P R B by
    exact_mod_cast hnat
  unfold VKCase3I2 VKSolAux VKCase3N2
  have hle : Fintype.card
      { xy : (Fin s → B) × (Fin s → B) //
        (∀ j ∈ Finset.Icc h k,
          ∑ i : Fin s, ((xy.1 i : ℕ) ^ j) = ∑ i : Fin s, ((xy.2 i : ℕ) ^ j)) ∧
        VKCase3TuplePred k h t s r P ⟨t, hts⟩ (fun i => (xy.1 i : ℕ)) ∧
        VKCase3TuplePred k h t s r P ⟨t, hts⟩ (fun i => (xy.2 i : ℕ)) } ≤
      Fintype.card { pq : VKCase3ParamType t s r P R B × VKCase3ParamType t s r P R B //
        VKCase3ParamPred k h t s r P R B pq.1 ∧
        VKCase3ParamPred k h t s r P R B pq.2 ∧
        ∀ j ∈ Finset.Icc h k, VKCase3ParamPowSum pq.1 j = VKCase3ParamPowSum pq.2 j } := by
    refine Fintype.card_le_of_injective
      (fun xy =>
        let p1 := singleToParam hB hts xy.1.1 xy.2.2.1
        let p2 := singleToParam hB hts xy.1.2 xy.2.2.2
        ⟨(p1.1, p2.1), p1.2.1, p2.2.1, fun j hj => by
          have h1 : VKCase3ParamPowSum p1.1 j = ∑ i : Fin s, ((xy.1.1 i : ℕ) ^ j) := by
            unfold VKCase3ParamPowSum
            rw [fin_sum_split hts (fun i => (xy.1.1 i : ℕ) ^ j), p1.2.2.2.2]
            congr 2
            · exact Finset.sum_congr rfl fun i _ => by rw [p1.2.2.1 i]
            · exact Finset.sum_congr rfl fun i _ => by rw [p1.2.2.2.1 i]
          have h2 : VKCase3ParamPowSum p2.1 j = ∑ i : Fin s, ((xy.1.2 i : ℕ) ^ j) := by
            unfold VKCase3ParamPowSum
            rw [fin_sum_split hts (fun i => (xy.1.2 i : ℕ) ^ j), p2.2.2.2.2]
            congr 2
            · exact Finset.sum_congr rfl fun i _ => by rw [p2.2.2.1 i]
            · exact Finset.sum_congr rfl fun i _ => by rw [p2.2.2.2.1 i]
          rw [h1, h2]
          exact xy.2.1 j hj⟩)
      ?_
    intro a b hab
    have hmk := Subtype.mk.inj hab
    have hp1 : (singleToParam hB hts a.1.1 a.2.2.1).1 = (singleToParam hB hts b.1.1 b.2.2.1).1 :=
      congrArg Prod.fst hmk
    have hp2 : (singleToParam hB hts a.1.2 a.2.2.2).1 = (singleToParam hB hts b.1.2 b.2.2.2).1 :=
      congrArg Prod.snd hmk
    have recover : ∀ {x y : Fin s → B}
        {hx : VKCase3TuplePred k h t s r P ⟨t, hts⟩ (fun i => (x i : ℕ))}
        {hy : VKCase3TuplePred k h t s r P ⟨t, hts⟩ (fun i => (y i : ℕ))},
        (singleToParam hB hts x hx).1 = (singleToParam hB hts y hy).1 → x = y := by
      intro x y hx hy heq
      funext i
      by_cases h1 : i.1 < t
      · have hi : i = ⟨(⟨i.1, h1⟩ : Fin t).1, lt_trans h1 hts⟩ := by ext; rfl
        rw [hi, ← (singleToParam hB hts x hx).2.2.1 ⟨i.1, h1⟩,
          ← (singleToParam hB hts y hy).2.2.1 ⟨i.1, h1⟩, heq]
      · by_cases h2 : i.1 = t
        · have hi : i = ⟨t, hts⟩ := by ext; exact h2
          rw [hi]
          apply Subtype.ext
          rw [← (singleToParam hB hts x hx).2.2.2.2,
            ← (singleToParam hB hts y hy).2.2.2.2, heq]
        · have h3 : i.1 - t - 1 < s - t - 1 := by omega
          have hi : i = ⟨t + 1 + (⟨i.1 - t - 1, h3⟩ : Fin (s - t - 1)).1, by omega⟩ := by
            ext; dsimp; omega
          rw [hi, ← (singleToParam hB hts x hx).2.2.2.1 ⟨i.1 - t - 1, h3⟩,
            ← (singleToParam hB hts y hy).2.2.2.1 ⟨i.1 - t - 1, h3⟩, heq]
    exact Subtype.ext (Prod.ext (recover hp1) (recover hp2))
  convert hle

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
