import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.Lemma41Statement
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.Lemma41Aux.SmallVarAux.Analysis

noncomputable section

open scoped BigOperators Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

open SmallVarAnalysisAux SmallVarCountingAux

/-! ## Elementary real-power identities -/

private lemma rpow_mul_complement {x : ℝ} (hx : 0 < x) {s : ℕ} (hs : 1 ≤ s) :
    x ^ ((1:ℝ) - 1/(2*(s:ℝ))) * x ^ ((1:ℝ)/(2*(s:ℝ))) = x := by
  rw [← Real.rpow_add hx]
  have h : (1:ℝ) - 1/(2*(s:ℝ)) + 1/(2*(s:ℝ)) = 1 := by ring
  rw [h, Real.rpow_one]

private lemma rpow_div_complement {x : ℝ} (hx : 0 < x) {s : ℕ} (hs : 1 ≤ s) :
    x / x ^ ((1:ℝ) - 1/(2*(s:ℝ))) = x ^ ((1:ℝ)/(2*(s:ℝ))) := by
  have hpos : 0 < x ^ ((1:ℝ) - 1/(2*(s:ℝ))) := Real.rpow_pos_of_pos hx _
  symm
  rw [eq_div_iff (ne_of_gt hpos), mul_comm]
  exact rpow_mul_complement hx hs

/-! ## The `S₁` elimination: `4 * S₁ < S₀` -/

private lemma small_var_S1_lt (k h t s r : ℕ) (η P R : ℝ)
    (hyp : VKLemma41Hyp k h t s r η P R) :
    4 * (VKLemma41S1 k h t s r P R : ℝ) < (VKLemma41S0 s k h P R : ℝ) := by
  rcases hyp with ⟨hh8, hhk, htk, hts, hhr, hrk, hPbig, hR, hk2R, hPcard⟩
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 2 := ⟨s - 2, by omega⟩
  have hPpos : 0 < P := by
    refine lt_of_le_of_lt (pow_nonneg ?_ 20) hPbig
    positivity
  let B : Finset ℕ := VKSmoothSet P R
  have hS0_low : P ^ (((m + 2 : ℕ) : ℝ) / 2) ≤ (VKIncompleteCount (m + 2) k h B : ℝ) := by
    have hdiag := VKIncompleteCount_diag_lower (m + 2) k h B
    have hdiagR : ((B.card : ℝ)) ^ (m + 2) ≤ (VKIncompleteCount (m + 2) k h B : ℝ) := by
      exact_mod_cast hdiag
    have hbase : P ^ ((1:ℝ)/2) ≤ (B.card : ℝ) := hPcard
    have hpow : (P ^ ((1:ℝ)/2)) ^ (m + 2) ≤ ((B.card : ℝ)) ^ (m + 2) :=
      pow_le_pow_left₀ (Real.rpow_nonneg hPpos.le _) hbase (m + 2)
    have heq : (P ^ ((1:ℝ)/2)) ^ (m + 2) = P ^ (((m + 2 : ℕ) : ℝ) / 2) := by
      rw [← Real.rpow_natCast (P ^ ((1:ℝ)/2)) (m + 2), ← Real.rpow_mul hPpos.le]
      congr 1
      push_cast
      ring
    rw [heq] at hpow
    exact le_trans hpow hdiagR
  have hS0_pos : 0 < (VKIncompleteCount (m + 2) k h B : ℝ) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hPpos _) hS0_low
  have hS0_nonneg : 0 ≤ (VKIncompleteCount (m + 2) k h B : ℝ) := le_of_lt hS0_pos
  let M : ℕ := B.sup (fun y : ℕ => (y + 1) ^ k)
  let N : ℕ := (2 * (m + 2) + 1) * M + 1
  have hNpos : 0 < N := by
    dsimp only [N]
    exact Nat.succ_pos _
  have hMN : ∀ {a : ℕ}, a ≤ m + 2 → a * M < N := by
    intro a ha
    dsimp only [N]
    have h1 : a * M ≤ (2 * (m + 2) + 1) * M := Nat.mul_le_mul_right M (by omega)
    exact lt_of_le_of_lt h1 (Nat.lt_succ_self _)
  have hboundB : ∀ (y : Fin (m + 2) → B) (j : Finset.Icc h k),
      ∑ i : Fin (m + 2), (y i : ℕ) ^ (j : ℕ) < N := by
    intro y j
    have hjk : (j : ℕ) ≤ k := (Finset.mem_Icc.mp j.2).2
    have hle := sum_pow_le_sup (n := m + 2) (B := B) (k := k) (j := (j : ℕ)) y hjk
    have hle' : ∑ i : Fin (m + 2), ((y i : ℕ) ^ (j : ℕ)) ≤ (m + 2) * M := by
      simpa [M] using hle
    exact lt_of_le_of_lt hle' (hMN le_rfl)
  have hboundA : ∀ (w : B.filter (fun w : ℕ => (w:ℝ) ≤ P ^ ((1:ℝ)/5)))
      (x' : Fin (m + 1) → B) (j : Finset.Icc h k),
      (w : ℕ) ^ (j : ℕ) + ∑ i : Fin (m + 1), (x' i : ℕ) ^ (j : ℕ) < N := by
    intro w x' j
    have hjk : (j : ℕ) ≤ k := (Finset.mem_Icc.mp j.2).2
    have hwB : (w : ℕ) ∈ B := (Finset.mem_filter.mp w.2).1
    have hw : (w : ℕ) ^ (j : ℕ) ≤ M := by
      simpa [M] using pow_le_sup B k hwB hjk
    have hx := sum_pow_le_sup (n := m + 1) (B := B) (k := k) (j := (j : ℕ)) x' hjk
    have hx' : ∑ i : Fin (m + 1), ((x' i : ℕ) ^ (j : ℕ)) ≤ (m + 1) * M := by
      simpa [M] using hx
    have hsum : (w : ℕ) ^ (j : ℕ) + ∑ i : Fin (m + 1), ((x' i : ℕ) ^ (j : ℕ)) ≤
        M + (m + 1) * M := Nat.add_le_add hw hx'
    have hEq : M + (m + 1) * M = (m + 2) * M := by ring
    calc (w : ℕ) ^ (j : ℕ) + ∑ i : Fin (m + 1), ((x' i : ℕ) ^ (j : ℕ))
        ≤ M + (m + 1) * M := hsum
      _ = (m + 2) * M := hEq
      _ < N := hMN le_rfl
  have hTA_raw := TA_fourier_bound' (k := k) (h := h) (n := m + 1) (N := N) hNpos B
    (P ^ ((1:ℝ)/5)) hboundB hboundA
  have hAcard : ((B.filter (fun w : ℕ => (w:ℝ) ≤ P ^ ((1:ℝ)/5))).card : ℝ) ≤ P ^ ((1:ℝ)/5) := by
    have hqnonneg : 0 ≤ P ^ ((1:ℝ)/5) := Real.rpow_nonneg hPpos.le _
    have hsub : B.filter (fun w : ℕ => (w:ℝ) ≤ P ^ ((1:ℝ)/5)) ⊆
        Finset.Icc 1 ⌊P ^ ((1:ℝ)/5)⌋₊ := by
      intro w hw
      rw [Finset.mem_filter] at hw
      obtain ⟨hwB, hwQ⟩ := hw
      have hw1 : 1 ≤ w := ((mem_VKSmoothSet P R w).mp hwB).1
      exact Finset.mem_Icc.mpr ⟨hw1, Nat.le_floor hwQ⟩
    have hcard_le : (B.filter (fun w : ℕ => (w:ℝ) ≤ P ^ ((1:ℝ)/5))).card ≤
        ⌊P ^ ((1:ℝ)/5)⌋₊ := by
      calc (B.filter (fun w : ℕ => (w:ℝ) ≤ P ^ ((1:ℝ)/5))).card
          ≤ (Finset.Icc 1 ⌊P ^ ((1:ℝ)/5)⌋₊).card := Finset.card_le_card hsub
        _ = ⌊P ^ ((1:ℝ)/5)⌋₊ := by rw [Nat.card_Icc]; omega
    calc ((B.filter (fun w : ℕ => (w:ℝ) ≤ P ^ ((1:ℝ)/5))).card : ℝ)
        ≤ (⌊P ^ ((1:ℝ)/5)⌋₊ : ℝ) := by exact_mod_cast hcard_le
      _ ≤ P ^ ((1:ℝ)/5) := Nat.floor_le hqnonneg
  have hVK_TA : (VKSolAux (m + 2) k h B
        (fun x y => (x (0 : Fin (m + 2)) : ℝ) ≤ P ^ ((1:ℝ)/5)) : ℝ) ≤
      (VKIncompleteCount (m + 2) k h B : ℝ) ^ ((1:ℝ) - 1/(2*((m + 2 : ℕ) : ℝ))) *
        P ^ ((1:ℝ)/5) := by
    calc (VKSolAux (m + 2) k h B
          (fun x y => (x (0 : Fin (m + 2)) : ℝ) ≤ P ^ ((1:ℝ)/5)) : ℝ)
        ≤ (VKIncompleteCount (m + 2) k h B : ℝ) ^ ((1:ℝ) - 1/(2*((m + 2 : ℕ) : ℝ))) *
            ((B.filter (fun w : ℕ => (w:ℝ) ≤ P ^ ((1:ℝ)/5))).card : ℝ) := hTA_raw
      _ ≤ (VKIncompleteCount (m + 2) k h B : ℝ) ^ ((1:ℝ) - 1/(2*((m + 2 : ℕ) : ℝ))) *
            P ^ ((1:ℝ)/5) := by
          exact mul_le_mul_of_nonneg_left hAcard (Real.rpow_nonneg hS0_nonneg _)
  have hS1_raw := S1_le_TA (k := k) (h := h) (t := t) (s := m + 2) (r := r) P R (by omega)
  have hS1_le : (VKLemma41S1 k h t (m + 2) r P R : ℝ) ≤
      2 * ((m + 2 : ℕ) : ℝ) *
        ((VKIncompleteCount (m + 2) k h B : ℝ) ^ ((1:ℝ) - 1/(2*((m + 2 : ℕ) : ℝ))) *
          P ^ ((1:ℝ)/5)) := by
    have hcast : (VKLemma41S1 k h t (m + 2) r P R : ℝ) ≤
        (2 * (m + 2)) * (VKSolAux (m + 2) k h B
          (fun x y => (x (0 : Fin (m + 2)) : ℝ) ≤ P ^ ((1:ℝ)/5)) : ℝ) := by
      exact_mod_cast hS1_raw
    calc (VKLemma41S1 k h t (m + 2) r P R : ℝ)
        ≤ (2 * (m + 2)) * (VKSolAux (m + 2) k h B
            (fun x y => (x (0 : Fin (m + 2)) : ℝ) ≤ P ^ ((1:ℝ)/5)) : ℝ) := hcast
      _ ≤ (2 * (m + 2)) * ((VKIncompleteCount (m + 2) k h B : ℝ) ^
            ((1:ℝ) - 1/(2*((m + 2 : ℕ) : ℝ))) * P ^ ((1:ℝ)/5)) := by
          exact mul_le_mul_of_nonneg_left hVK_TA (by positivity)
      _ = 2 * ((m + 2 : ℕ) : ℝ) *
            ((VKIncompleteCount (m + 2) k h B : ℝ) ^ ((1:ℝ) - 1/(2*((m + 2 : ℕ) : ℝ))) *
              P ^ ((1:ℝ)/5)) := by push_cast; ring
  by_contra hcon
  have hS0_le : (VKIncompleteCount (m + 2) k h B : ℝ) ≤
      8 * ((m + 2 : ℕ) : ℝ) *
        ((VKIncompleteCount (m + 2) k h B : ℝ) ^ ((1:ℝ) - 1/(2*((m + 2 : ℕ) : ℝ))) *
          P ^ ((1:ℝ)/5)) := by
    have h4 : (VKIncompleteCount (m + 2) k h B : ℝ) ≤
        4 * (VKLemma41S1 k h t (m + 2) r P R : ℝ) := by
      have hh := le_of_not_lt hcon
      unfold VKLemma41S0 at hh
      exact hh
    calc (VKIncompleteCount (m + 2) k h B : ℝ)
        ≤ 4 * (VKLemma41S1 k h t (m + 2) r P R : ℝ) := h4
      _ ≤ 4 * (2 * ((m + 2 : ℕ) : ℝ) *
            ((VKIncompleteCount (m + 2) k h B : ℝ) ^ ((1:ℝ) - 1/(2*((m + 2 : ℕ) : ℝ))) *
              P ^ ((1:ℝ)/5))) := by
          exact mul_le_mul_of_nonneg_left hS1_le (by norm_num)
      _ = 8 * ((m + 2 : ℕ) : ℝ) *
            ((VKIncompleteCount (m + 2) k h B : ℝ) ^ ((1:ℝ) - 1/(2*((m + 2 : ℕ) : ℝ))) *
              P ^ ((1:ℝ)/5)) := by ring
  have hdiv := rpow_div_complement hS0_pos (s := m + 2) (by omega)
  have hpowpos : 0 < (VKIncompleteCount (m + 2) k h B : ℝ) ^
      ((1:ℝ) - 1/(2*((m + 2 : ℕ) : ℝ))) := Real.rpow_pos_of_pos hS0_pos _
  have hle1 : (VKIncompleteCount (m + 2) k h B : ℝ) ^ ((1:ℝ)/(2*((m + 2 : ℕ) : ℝ))) ≤
      8 * ((m + 2 : ℕ) : ℝ) * P ^ ((1:ℝ)/5) := by
    rw [← hdiv, div_le_iff₀ hpowpos]
    calc (VKIncompleteCount (m + 2) k h B : ℝ)
        ≤ 8 * ((m + 2 : ℕ) : ℝ) *
            ((VKIncompleteCount (m + 2) k h B : ℝ) ^ ((1:ℝ) - 1/(2*((m + 2 : ℕ) : ℝ))) *
              P ^ ((1:ℝ)/5)) := hS0_le
      _ = (8 * ((m + 2 : ℕ) : ℝ) * P ^ ((1:ℝ)/5)) *
            (VKIncompleteCount (m + 2) k h B : ℝ) ^ ((1:ℝ) - 1/(2*((m + 2 : ℕ) : ℝ))) := by ring
  have hP14_le : P ^ ((1:ℝ)/4) ≤
      8 * ((m + 2 : ℕ) : ℝ) * P ^ ((1:ℝ)/5) := by
    have hlow : P ^ ((1:ℝ)/4) ≤
        (VKIncompleteCount (m + 2) k h B : ℝ) ^ ((1:ℝ)/(2*((m + 2 : ℕ) : ℝ))) := by
      have hmono := Real.rpow_le_rpow (Real.rpow_nonneg hPpos.le _) hS0_low
        (by positivity : (0:ℝ) ≤ (1:ℝ)/(2*((m + 2 : ℕ) : ℝ)))
      convert hmono using 1
      rw [← Real.rpow_mul hPpos.le]
      congr 1
      have hm0 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    exact le_trans hlow hle1
  have hP20_le : P ^ ((1:ℝ)/20) ≤ 8 * ((m + 2 : ℕ) : ℝ) := by
    have hqpos : 0 < P ^ ((1:ℝ)/5) := Real.rpow_pos_of_pos hPpos _
    have h' : P ^ ((1:ℝ)/4) / P ^ ((1:ℝ)/5) ≤ 8 * ((m + 2 : ℕ) : ℝ) := by
      rw [div_le_iff₀ hqpos]
      calc P ^ ((1:ℝ)/4)
          ≤ 8 * ((m + 2 : ℕ) : ℝ) * P ^ ((1:ℝ)/5) := hP14_le
        _ = (8 * ((m + 2 : ℕ) : ℝ)) * P ^ ((1:ℝ)/5) := by ring
    have heq : P ^ ((1:ℝ)/4) / P ^ ((1:ℝ)/5) = P ^ ((1:ℝ)/20) := by
      rw [← Real.rpow_sub hPpos]
      congr 1
      norm_num
    rwa [heq] at h'
  have hP_le : P ≤ (8 * ((m + 2 : ℕ) : ℝ)) ^ 20 := by
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hPpos.le _) hP20_le 20
    have heq : (P ^ ((1:ℝ)/20)) ^ 20 = P := by
      rw [← Real.rpow_natCast (P ^ ((1:ℝ)/20)) 20, ← Real.rpow_mul hPpos.le]
      have h : (1:ℝ)/20 * ((20:ℕ):ℝ) = 1 := by push_cast; norm_num
      rw [h, Real.rpow_one]
    rwa [heq] at hpow
  linarith


/-! ## The `S₂` elimination: `4 * S₂ < S₀` -/

private lemma small_var_S2_lt (k h t s r : ℕ) (η P R : ℝ)
    (hyp : VKLemma41Hyp k h t s r η P R) :
    4 * (VKLemma41S2 k h t s r P R : ℝ) < (VKLemma41S0 s k h P R : ℝ) := by
  rcases hyp with ⟨hh8, hhk, htk, hts, hhr, hrk, hPbig, hR, hk2R, hPcard⟩
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 2 := ⟨s - 2, by omega⟩
  have hPpos : 0 < P := by
    refine lt_of_le_of_lt (pow_nonneg ?_ 20) hPbig
    positivity
  have htslt : t < m + 2 := by omega
  let B : Finset ℕ := VKSmoothSet P R
  have hS0_low : P ^ (((m + 2 : ℕ) : ℝ) / 2) ≤ (VKIncompleteCount (m + 2) k h B : ℝ) := by
    have hdiag := VKIncompleteCount_diag_lower (m + 2) k h B
    have hdiagR : ((B.card : ℝ)) ^ (m + 2) ≤ (VKIncompleteCount (m + 2) k h B : ℝ) := by
      exact_mod_cast hdiag
    have hbase : P ^ ((1:ℝ)/2) ≤ (B.card : ℝ) := hPcard
    have hpow : (P ^ ((1:ℝ)/2)) ^ (m + 2) ≤ ((B.card : ℝ)) ^ (m + 2) :=
      pow_le_pow_left₀ (Real.rpow_nonneg hPpos.le _) hbase (m + 2)
    have heq : (P ^ ((1:ℝ)/2)) ^ (m + 2) = P ^ (((m + 2 : ℕ) : ℝ) / 2) := by
      rw [← Real.rpow_natCast (P ^ ((1:ℝ)/2)) (m + 2), ← Real.rpow_mul hPpos.le]
      congr 1
      push_cast
      ring
    rw [heq] at hpow
    exact le_trans hpow hdiagR
  have hS0_pos : 0 < (VKIncompleteCount (m + 2) k h B : ℝ) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hPpos _) hS0_low
  let M : ℕ := B.sup (fun y : ℕ => (y + 1) ^ k)
  let N : ℕ := (2 * (m + 2) + 1) * M + 1
  have hNpos : 0 < N := by
    dsimp only [N]
    exact Nat.succ_pos _
  have hboundH : ∀ (w : B) (x'' : Fin m → B) (j : Finset.Icc h k),
      2 * (w : ℕ) ^ (j : ℕ) + ∑ i : Fin m, (x'' i : ℕ) ^ (j : ℕ) < N := by
    intro w x'' j
    have hjk : (j : ℕ) ≤ k := (Finset.mem_Icc.mp j.2).2
    have hw : (w : ℕ) ^ (j : ℕ) ≤ M := by
      simpa [M] using pow_le_sup B k w.2 hjk
    have hx := sum_pow_le_sup (n := m) (B := B) (k := k) (j := (j : ℕ)) x'' hjk
    have hx' : ∑ i : Fin m, ((x'' i : ℕ) ^ (j : ℕ)) ≤ m * M := by
      simpa [M] using hx
    have h2w : 2 * (w : ℕ) ^ (j : ℕ) ≤ 2 * M := Nat.mul_le_mul_left 2 hw
    have hsum : 2 * (w : ℕ) ^ (j : ℕ) + ∑ i : Fin m, ((x'' i : ℕ) ^ (j : ℕ)) ≤
        2 * M + m * M := Nat.add_le_add h2w hx'
    have hEq : 2 * M + m * M = (m + 2) * M := by ring
    have hlt : (m + 2) * M < N := by
      dsimp only [N]
      have h1 : (m + 2) * M ≤ (2 * (m + 2) + 1) * M :=
        Nat.mul_le_mul_right M (by omega)
      exact lt_of_le_of_lt h1 (Nat.lt_succ_self _)
    calc 2 * (w : ℕ) ^ (j : ℕ) + ∑ i : Fin m, ((x'' i : ℕ) ^ (j : ℕ))
        ≤ 2 * M + m * M := hsum
      _ = (m + 2) * M := hEq
      _ < N := hlt
  have hboundB : ∀ (y : Fin (m + 2) → B) (j : Finset.Icc h k),
      ∑ i : Fin (m + 2), (y i : ℕ) ^ (j : ℕ) < N := by
    intro y j
    have hjk : (j : ℕ) ≤ k := (Finset.mem_Icc.mp j.2).2
    have hle := sum_pow_le_sup (n := m + 2) (B := B) (k := k) (j := (j : ℕ)) y hjk
    have hle' : ∑ i : Fin (m + 2), ((y i : ℕ) ^ (j : ℕ)) ≤ (m + 2) * M := by
      simpa [M] using hle
    have hlt : (m + 2) * M < N := by
      dsimp only [N]
      have h1 : (m + 2) * M ≤ (2 * (m + 2) + 1) * M :=
        Nat.mul_le_mul_right M (by omega)
      exact lt_of_le_of_lt h1 (Nat.lt_succ_self _)
    exact lt_of_le_of_lt hle' hlt
  have hbound2 : ∀ (x : Fin (m + 2) → B) (j : Finset.Icc h k),
      2 * ∑ i : Fin (m + 2), (x i : ℕ) ^ (j : ℕ) < N := by
    intro x j
    have hjk : (j : ℕ) ≤ k := (Finset.mem_Icc.mp j.2).2
    have hle := sum_pow_le_sup (n := m + 2) (B := B) (k := k) (j := (j : ℕ)) x hjk
    have hle' : ∑ i : Fin (m + 2), ((x i : ℕ) ^ (j : ℕ)) ≤ (m + 2) * M := by
      simpa [M] using hle
    have h2le : 2 * ∑ i : Fin (m + 2), ((x i : ℕ) ^ (j : ℕ)) ≤ 2 * ((m + 2) * M) :=
      Nat.mul_le_mul_left 2 hle'
    have hEq : 2 * ((m + 2) * M) = (2 * (m + 2)) * M := by ring
    have hlt : (2 * (m + 2)) * M < N := by
      dsimp only [N]
      have h1 : (2 * (m + 2)) * M ≤ (2 * (m + 2) + 1) * M :=
        Nat.mul_le_mul_right M (by omega)
      exact lt_of_le_of_lt h1 (Nat.lt_succ_self _)
    calc 2 * ∑ i : Fin (m + 2), ((x i : ℕ) ^ (j : ℕ))
        ≤ 2 * ((m + 2) * M) := h2le
      _ = (2 * (m + 2)) * M := hEq
      _ < N := hlt
  have hTEq_raw := TEq_fourier_bound' (k := k) (h := h) (n := m) (N := N) hNpos B
    hboundH hboundB hbound2
  have hTEq : (VKSolAux (m + 2) k h B
        (fun x y => x (0 : Fin (m + 2)) = x (1 : Fin (m + 2))) : ℝ) ≤
      (VKIncompleteCount (m + 2) k h B : ℝ) ^ ((1:ℝ) - 1/(2*((m + 2 : ℕ) : ℝ))) := hTEq_raw
  have hpair : ∀ i j : Fin (m + 2), (i : ℕ) < (j : ℕ) → (j : ℕ) < t →
      ∃ σ : Equiv.Perm (Fin (m + 2)), σ ⟨0, by omega⟩ = i ∧ σ ⟨1, by omega⟩ = j := by
    intro i j hij _
    exact exists_perm_pair (by omega : 2 ≤ m + 2) hij
  have hi01 : (⟨0, by omega⟩ : Fin (m + 2)) ≠ ⟨1, by omega⟩ := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
  have hS2_raw := S2_le_teq (k := k) (h := h) (t := t) (s := m + 2) (r := r) P R
    ⟨0, by omega⟩ ⟨1, by omega⟩ hi01 hpair
  have hS2_le : (VKLemma41S2 k h t (m + 2) r P R : ℝ) ≤
      2 * ((t : ℝ) ^ 2) *
        (VKIncompleteCount (m + 2) k h B : ℝ) ^ ((1:ℝ) - 1/(2*((m + 2 : ℕ) : ℝ))) := by
    have hcast : (VKLemma41S2 k h t (m + 2) r P R : ℝ) ≤
        (2 * (t * t)) * (VKSolAux (m + 2) k h B
          (fun x y => x (0 : Fin (m + 2)) = x (1 : Fin (m + 2))) : ℝ) := by
      exact_mod_cast hS2_raw
    calc (VKLemma41S2 k h t (m + 2) r P R : ℝ)
        ≤ (2 * (t * t)) * (VKSolAux (m + 2) k h B
            (fun x y => x (0 : Fin (m + 2)) = x (1 : Fin (m + 2))) : ℝ) := hcast
      _ ≤ (2 * (t * t)) *
            ((VKIncompleteCount (m + 2) k h B : ℝ) ^ ((1:ℝ) - 1/(2*((m + 2 : ℕ) : ℝ)))) := by
          exact mul_le_mul_of_nonneg_left hTEq (by positivity)
      _ = 2 * ((t : ℝ) ^ 2) *
            (VKIncompleteCount (m + 2) k h B : ℝ) ^ ((1:ℝ) - 1/(2*((m + 2 : ℕ) : ℝ))) := by
          push_cast; ring
  by_contra hcon
  have hS0_le : (VKIncompleteCount (m + 2) k h B : ℝ) ≤
      8 * ((t : ℝ) ^ 2) *
        (VKIncompleteCount (m + 2) k h B : ℝ) ^ ((1:ℝ) - 1/(2*((m + 2 : ℕ) : ℝ))) := by
    have h4 : (VKIncompleteCount (m + 2) k h B : ℝ) ≤
        4 * (VKLemma41S2 k h t (m + 2) r P R : ℝ) := by
      have hh := le_of_not_lt hcon
      unfold VKLemma41S0 at hh
      exact hh
    calc (VKIncompleteCount (m + 2) k h B : ℝ)
        ≤ 4 * (VKLemma41S2 k h t (m + 2) r P R : ℝ) := h4
      _ ≤ 4 * (2 * ((t : ℝ) ^ 2) *
            (VKIncompleteCount (m + 2) k h B : ℝ) ^ ((1:ℝ) - 1/(2*((m + 2 : ℕ) : ℝ)))) := by
          exact mul_le_mul_of_nonneg_left hS2_le (by norm_num)
      _ = 8 * ((t : ℝ) ^ 2) *
            (VKIncompleteCount (m + 2) k h B : ℝ) ^ ((1:ℝ) - 1/(2*((m + 2 : ℕ) : ℝ))) := by ring
  have hdiv := rpow_div_complement hS0_pos (s := m + 2) (by omega)
  have hpowpos : 0 < (VKIncompleteCount (m + 2) k h B : ℝ) ^
      ((1:ℝ) - 1/(2*((m + 2 : ℕ) : ℝ))) := Real.rpow_pos_of_pos hS0_pos _
  have hle1 : (VKIncompleteCount (m + 2) k h B : ℝ) ^ ((1:ℝ)/(2*((m + 2 : ℕ) : ℝ))) ≤
      8 * ((t : ℝ) ^ 2) := by
    rw [← hdiv, div_le_iff₀ hpowpos]
    calc (VKIncompleteCount (m + 2) k h B : ℝ)
        ≤ 8 * ((t : ℝ) ^ 2) *
            (VKIncompleteCount (m + 2) k h B : ℝ) ^ ((1:ℝ) - 1/(2*((m + 2 : ℕ) : ℝ))) := hS0_le
      _ = (8 * ((t : ℝ) ^ 2)) *
            (VKIncompleteCount (m + 2) k h B : ℝ) ^ ((1:ℝ) - 1/(2*((m + 2 : ℕ) : ℝ))) := by ring
  have hP14_le : P ^ ((1:ℝ)/4) ≤ 8 * ((t : ℝ) ^ 2) := by
    have hlow : P ^ ((1:ℝ)/4) ≤
        (VKIncompleteCount (m + 2) k h B : ℝ) ^ ((1:ℝ)/(2*((m + 2 : ℕ) : ℝ))) := by
      have hmono := Real.rpow_le_rpow (Real.rpow_nonneg hPpos.le _) hS0_low
        (by positivity : (0:ℝ) ≤ (1:ℝ)/(2*((m + 2 : ℕ) : ℝ)))
      convert hmono using 1
      rw [← Real.rpow_mul hPpos.le]
      congr 1
      have hm0 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    exact le_trans hlow hle1
  have hP_le : P ≤ (8 * ((t : ℝ) ^ 2)) ^ 4 := by
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hPpos.le _) hP14_le 4
    have heq : (P ^ ((1:ℝ)/4)) ^ 4 = P := by
      rw [← Real.rpow_natCast (P ^ ((1:ℝ)/4)) 4, ← Real.rpow_mul hPpos.le]
      have h : (1:ℝ)/4 * ((4:ℕ):ℝ) = 1 := by push_cast; norm_num
      rw [h, Real.rpow_one]
    rwa [heq] at hpow
  have htsR : (t : ℝ) < ((m + 2 : ℕ) : ℝ) := by
    exact_mod_cast htslt
  have ht_nonneg : (0 : ℝ) ≤ (t : ℝ) := by positivity
  have hsq : (t : ℝ)^2 < (((m + 2 : ℕ) : ℝ))^2 :=
    pow_lt_pow_left₀ htsR ht_nonneg (by norm_num)
  have hstep1 : 8 * (t : ℝ)^2 < 8 * (((m + 2 : ℕ) : ℝ))^2 := by
    have h := mul_lt_mul_of_pos_left hsq (by norm_num : (0:ℝ) < 8)
    linarith
  have hstep2 : (8 * (t : ℝ)^2)^4 < (8 * (((m + 2 : ℕ) : ℝ))^2)^4 :=
    pow_lt_pow_left₀ hstep1 (by positivity) (by norm_num)
  have hstep3 : (8 * (((m + 2 : ℕ) : ℝ))^2)^4 ≤ (8 * ((m + 2 : ℕ) : ℝ))^20 := by
    have hs1R : (1 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by
      have : 1 ≤ m + 2 := by omega
      exact_mod_cast this
    calc (8 * (((m + 2 : ℕ) : ℝ))^2)^4 = 8^4 * (((m + 2 : ℕ) : ℝ))^8 := by ring
      _ ≤ 8^20 * (((m + 2 : ℕ) : ℝ))^20 := by
          apply mul_le_mul
          · norm_num
          · exact pow_le_pow_right₀ hs1R (by norm_num : 8 ≤ 20)
          · positivity
          · positivity
      _ = (8 * ((m + 2 : ℕ) : ℝ))^20 := by ring
  have hPbig' : (8 * ((m + 2 : ℕ) : ℝ))^20 < P := hPbig
  have hlt : (8 * (t : ℝ)^2)^4 < (8 * ((m + 2 : ℕ) : ℝ))^20 := lt_of_lt_of_le hstep2 hstep3
  linarith

/-! ## The small-variation elimination `S₀ ≤ 4 max(S₃, S₄)` -/

theorem vk_lemma41_small_var : VKLemma41SmallVarStatement := by
  intro k h t s r η P R hyp
  have hS1 := small_var_S1_lt k h t s r η P R hyp
  have hS2 := small_var_S2_lt k h t s r η P R hyp
  have hpart : VKLemma41S0 s k h P R =
      VKLemma41S1 k h t s r P R + VKLemma41S2 k h t s r P R +
        VKLemma41S3 k h t s r P R + VKLemma41S4 k h t s r P R :=
    vk_lemma41Defs.2.2.2.2.2.2.2 k h t s r P R
  have hsum : (VKLemma41S0 s k h P R : ℝ) =
      (VKLemma41S1 k h t s r P R : ℝ) + (VKLemma41S2 k h t s r P R : ℝ) +
        (VKLemma41S3 k h t s r P R : ℝ) + (VKLemma41S4 k h t s r P R : ℝ) := by
    exact_mod_cast hpart
  have hmax1 : (VKLemma41S3 k h t s r P R : ℝ) ≤
      max (VKLemma41S3 k h t s r P R : ℝ) (VKLemma41S4 k h t s r P R : ℝ) := le_max_left _ _
  have hmax2 : (VKLemma41S4 k h t s r P R : ℝ) ≤
      max (VKLemma41S3 k h t s r P R : ℝ) (VKLemma41S4 k h t s r P R : ℝ) := le_max_right _ _
  linarith [hS1, hS2, hsum, hmax1, hmax2]

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
