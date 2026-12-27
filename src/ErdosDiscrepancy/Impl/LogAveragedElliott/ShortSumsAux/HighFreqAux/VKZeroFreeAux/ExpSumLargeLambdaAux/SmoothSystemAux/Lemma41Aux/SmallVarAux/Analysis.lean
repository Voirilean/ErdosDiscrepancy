import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.Lemma41Statement
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.Lemma41Aux.SmallVarAux.Fourier
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.Lemma41Aux.SmallVarAux.Counting

noncomputable section

open scoped BigOperators Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

namespace SmallVarAnalysisAux

open SmallVarFourierAux SmallVarCountingAux

lemma pow_le_sup (B : Finset ℕ) (k : ℕ) {x : ℕ} (hx : x ∈ B) {j : ℕ} (hj : j ≤ k) :
    x ^ j ≤ B.sup (fun y => (y + 1) ^ k) := by
  calc x ^ j ≤ (x + 1) ^ j := Nat.pow_le_pow_left (Nat.le_succ x) j
    _ ≤ (x + 1) ^ k := Nat.pow_le_pow_right (Nat.succ_pos x) hj
    _ ≤ B.sup (fun y => (y + 1) ^ k) := Finset.le_sup (f := fun y => (y + 1) ^ k) hx

lemma sum_pow_le_sup {n : ℕ} {B : Finset ℕ} (x : Fin n → B) {k j : ℕ} (hj : j ≤ k) :
    ∑ i : Fin n, ((x i : ℕ) ^ j) ≤ n * B.sup (fun y => (y + 1) ^ k) := by
  calc ∑ i : Fin n, ((x i : ℕ) ^ j)
      ≤ ∑ _i : Fin n, B.sup (fun y => (y + 1) ^ k) :=
        Finset.sum_le_sum fun i _ => pow_le_sup B k (x i).2 hj
    _ = n * B.sup (fun y => (y + 1) ^ k) := by simp

lemma conjExponent_two_mul (s : ℕ) (hs : 1 ≤ s) :
    (2 * (s : ℝ)).IsConjExponent (2 * (s : ℝ) / (2 * (s : ℝ) - 1)) := by
  refine ⟨?_, ?_⟩
  · have : (1:ℝ) ≤ s := by exact_mod_cast hs
    linarith
  · have h2s : (2:ℝ) * s - 1 ≠ 0 := by
      have : (1:ℝ) ≤ s := by exact_mod_cast hs
      linarith
    have h2s0 : (2:ℝ) * s ≠ 0 := by
      have : (1:ℝ) ≤ s := by exact_mod_cast hs
      linarith
    field_simp
    try ring

lemma holder_TA {ι : Type*} [Fintype ι] (u v : ι → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (s : ℕ) (hs : 1 ≤ s) :
    (∑ i, u i * v i ^ (2*s - 1)) ≤
      (∑ i, u i ^ (2*s)) ^ ((1:ℝ)/(2*(s:ℝ))) * (∑ i, v i ^ (2*s)) ^ (1 - 1/(2*(s:ℝ))) := by
  have hconj := conjExponent_two_mul s hs
  have hmain := Real.inner_le_Lp_mul_Lq Finset.univ u (fun i => v i ^ (2*s-1)) hconj
  have h1 : ∀ i, |u i| ^ (2 * (s:ℝ)) = u i ^ (2*s) := by
    intro i
    rw [abs_of_nonneg (hu i), ← Real.rpow_natCast (u i) (2*s)]
    congr 1
    push_cast
    ring
  have h2 : ∀ i, |v i ^ (2*s-1)| ^ (2*(s:ℝ)/(2*(s:ℝ)-1)) = v i ^ (2*s) := by
    intro i
    rw [abs_of_nonneg (pow_nonneg (hv i) _)]
    rw [← Real.rpow_natCast (v i) (2*s-1)]
    rw [← Real.rpow_mul (hv i)]
    rw [← Real.rpow_natCast (v i) (2*s)]
    congr 1
    have h : (2:ℝ) * s - 1 ≠ 0 := by
      have : (1:ℝ) ≤ s := by exact_mod_cast hs
      linarith
    push_cast
    field_simp
    try ring
  simp only [h1, h2] at hmain
  have hexp : 1 / (2*(s:ℝ)/(2*(s:ℝ)-1)) = 1 - 1/(2*(s:ℝ)) := by
    have h : (2:ℝ)*s - 1 ≠ 0 := by
      have : (1:ℝ) ≤ s := by exact_mod_cast hs
      linarith
    have h2 : (2:ℝ)*s ≠ 0 := by
      have : (1:ℝ) ≤ s := by exact_mod_cast hs
      linarith
    field_simp
    try ring
  rwa [hexp] at hmain

lemma conjExponent_s (s : ℕ) (hs : 2 ≤ s) :
    (s : ℝ).IsConjExponent ((s : ℝ) / ((s : ℝ) - 1)) := by
  refine ⟨?_, ?_⟩
  · have : (2:ℝ) ≤ s := by exact_mod_cast hs
    linarith
  · have hne : (s:ℝ) - 1 ≠ 0 := by
      have : (2:ℝ) ≤ s := by exact_mod_cast hs
      linarith
    have hne0 : (s:ℝ) ≠ 0 := by
      have : (2:ℝ) ≤ s := by exact_mod_cast hs
      linarith
    field_simp
    try ring

lemma holder_TEq {ι : Type*} [Fintype ι] (u v : ι → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (s : ℕ) (hs : 2 ≤ s) :
    (∑ i, u i * v i ^ (2*(s-1))) ≤
      (∑ i, u i ^ (2*s)) ^ ((1:ℝ)/(2*(s:ℝ))) *
        ((Fintype.card ι : ℝ) ^ ((1:ℝ)/(2*(s:ℝ))) * (∑ i, v i ^ (2*s)) ^ (1 - 1/(s:ℝ))) := by
  have hconj := conjExponent_s s hs
  have hmain := Real.inner_le_Lp_mul_Lq Finset.univ u (fun i => v i ^ (2*(s-1))) hconj
  have h1 : ∀ i, |u i| ^ (s:ℝ) = u i ^ s := by
    intro i
    rw [abs_of_nonneg (hu i), ← Real.rpow_natCast (u i) s]
  have h2 : ∀ i, |v i ^ (2*(s-1))| ^ ((s:ℝ)/((s:ℝ)-1)) = v i ^ (2*s) := by
    intro i
    rw [abs_of_nonneg (pow_nonneg (hv i) _)]
    rw [← Real.rpow_natCast (v i) (2*(s-1))]
    rw [← Real.rpow_mul (hv i)]
    rw [← Real.rpow_natCast (v i) (2*s)]
    congr 1
    have hne : (s:ℝ) - 1 ≠ 0 := by
      have : (2:ℝ) ≤ s := by exact_mod_cast hs
      linarith
    have hne2 : (s:ℝ) ≠ 0 := by
      have : (2:ℝ) ≤ s := by exact_mod_cast hs
      linarith
    have hs1 : ((s - 1 : ℕ) : ℝ) = (s:ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ s)]; simp
    push_cast
    rw [hs1]
    field_simp
    try ring
  simp only [h1, h2] at hmain
  have hexp : 1 / ((s:ℝ)/((s:ℝ)-1)) = 1 - 1/(s:ℝ) := by
    have hne : (s:ℝ) - 1 ≠ 0 := by
      have : (2:ℝ) ≤ s := by exact_mod_cast hs
      linarith
    have hne2 : (s:ℝ) ≠ 0 := by
      have : (2:ℝ) ≤ s := by exact_mod_cast hs
      linarith
    field_simp
    try ring
  rw [hexp] at hmain
  have hcs : ∑ i, u i ^ s ≤ (∑ i, u i ^ (2*s)) ^ ((1:ℝ)/2) * (Fintype.card ι : ℝ) ^ ((1:ℝ)/2) := by
    have hconj2 : (2:ℝ).IsConjExponent 2 := by
      refine ⟨by norm_num, ?_⟩
      norm_num
    have h := Real.inner_le_Lp_mul_Lq Finset.univ (fun i => u i ^ s) (fun _ => (1:ℝ)) hconj2
    have ha : ∀ i : ι, |u i ^ s| ^ (2:ℝ) = u i ^ (2*s) := by
      intro i
      rw [abs_of_nonneg (pow_nonneg (hu i) _)]
      rw [show (2:ℝ) = ((2:ℕ):ℝ) from by norm_num, Real.rpow_natCast]
      conv_lhs => rw [← pow_mul]
      rw [Nat.mul_comm s 2]
    have hb : ∀ _i : ι, |(1:ℝ)| ^ (2:ℝ) = (1:ℝ) := by
      intro i
      simp
    simp only [ha] at h
    have hg : (∑ _i : ι, |(1:ℝ)| ^ (2:ℝ)) = (Fintype.card ι : ℝ) := by
      simp
    rw [hg] at h
    simpa only [mul_one] using h
  have hSnn : 0 ≤ ∑ i, u i ^ (2*s) := Finset.sum_nonneg fun i _ => pow_nonneg (hu i) _
  have hSμ : 0 ≤ ∑ i, u i ^ s := Finset.sum_nonneg fun i _ => pow_nonneg (hu i) _
  have hcs' : (∑ i, u i ^ s) ^ ((1:ℝ)/(s:ℝ)) ≤
      ((∑ i, u i ^ (2*s)) ^ ((1:ℝ)/2) * (Fintype.card ι : ℝ) ^ ((1:ℝ)/2)) ^ ((1:ℝ)/(s:ℝ)) :=
    Real.rpow_le_rpow hSμ hcs (by positivity)
  have hsimp : ((∑ i, u i ^ (2*s)) ^ ((1:ℝ)/2) * (Fintype.card ι : ℝ) ^ ((1:ℝ)/2)) ^ ((1:ℝ)/(s:ℝ))
      = (∑ i, u i ^ (2*s)) ^ ((1:ℝ)/(2*(s:ℝ))) * (Fintype.card ι : ℝ) ^ ((1:ℝ)/(2*(s:ℝ))) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hSnn _) (Real.rpow_nonneg (by positivity) _)]
    congr 1
    · rw [← Real.rpow_mul hSnn]; congr 1; field_simp
    · rw [← Real.rpow_mul (by positivity : (0:ℝ) ≤ (Fintype.card ι : ℝ))]; congr 1; field_simp
  calc ∑ i, u i * v i ^ (2*(s-1))
      ≤ (∑ i, u i ^ s) ^ ((1:ℝ)/(s:ℝ)) * (∑ i, v i ^ (2*s)) ^ (1 - 1/(s:ℝ)) := hmain
    _ ≤ ((∑ i, u i ^ (2*s)) ^ ((1:ℝ)/(2*(s:ℝ))) * (Fintype.card ι : ℝ) ^ ((1:ℝ)/(2*(s:ℝ)))) *
          (∑ i, v i ^ (2*s)) ^ (1 - 1/(s:ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (Finset.sum_nonneg fun i _ => pow_nonneg (hv i) _) _)
        rw [← hsimp]
        exact hcs'
    _ = (∑ i, u i ^ (2*s)) ^ ((1:ℝ)/(2*(s:ℝ))) *
          ((Fintype.card ι : ℝ) ^ ((1:ℝ)/(2*(s:ℝ))) * (∑ i, v i ^ (2*s)) ^ (1 - 1/(s:ℝ))) := by ring


/-! ### Counting bound `J_{r,k,h}(B) ≤ |B|^{2r}` -/

lemma VKIncompleteCount_le_card_pow (r k h : ℕ) (B : Finset ℕ) :
    VKIncompleteCount r k h B ≤ B.card ^ (2*r) := by
  classical
  unfold VKIncompleteCount
  calc Fintype.card {xy : (Fin r → B) × (Fin r → B) //
        ∀ j ∈ Finset.Icc h k, ∑ i : Fin r, ((xy.1 i : ℕ) ^ j) = ∑ i : Fin r, ((xy.2 i : ℕ) ^ j)}
      ≤ Fintype.card ((Fin r → B) × (Fin r → B)) := Fintype.card_subtype_le _
    _ = (Fintype.card (Fin r → B)) * (Fintype.card (Fin r → B)) := Fintype.card_prod _ _
    _ = B.card ^ (2*r) := by
        have hBcard : Fintype.card (Fin r → B) = B.card ^ r := by
          rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
        rw [hBcard, ← pow_add]
        congr 1
        omega

lemma norm_starRingEnd (z : ℂ) : ‖starRingEnd ℂ z‖ = ‖z‖ := by
  rw [← norm_star]
  congr 1
  exact Eq.symm (eq_star_of_eq_star rfl)

/-! ### Norm identity for the `S₁` Fourier expansion -/

lemma TA_norm_step {k h n N : ℕ} (hN : 0 < N) (B A : Finset ℕ)
    (hboundA : ∀ (w : A) (x' : Fin n → B) (j : Finset.Icc h k),
      (w : ℕ) ^ (j : ℕ) + ∑ i : Fin n, (x' i : ℕ) ^ (j : ℕ) < N)
    (hboundB : ∀ (y : Fin (n+1) → B) (j : Finset.Icc h k),
      ∑ i : Fin (n+1), (y i : ℕ) ^ (j : ℕ) < N) :
    (N : ℝ) ^ (Finset.Icc h k).card *
        (Fintype.card {q : A × ((Fin n → B) × (Fin (n+1) → B)) //
          ∀ j ∈ Finset.Icc h k,
            (q.1 : ℕ) ^ (j : ℕ) + ∑ i : Fin n, ((q.2.1 i : ℕ) ^ (j : ℕ)) =
              ∑ i : Fin (n+1), ((q.2.2 i : ℕ) ^ (j : ℕ))} : ℝ) ≤
      ∑ ξ : Finset.Icc h k → Fin N,
        ‖expSumW 1 k h N A ξ‖ * ‖expSumW 1 k h N B ξ‖ ^ (2*n+1) := by
  have hF := fourier_TA (k := k) (h := h) (N := N) (n := n) hN B A hboundA hboundB
  have hnorm := congrArg (fun z : ℂ => ‖z‖) hF
  beta_reduce at hnorm
  rw [norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_natCast] at hnorm
  rw [← hnorm]
  calc ‖∑ ξ : Finset.Icc h k → Fin N,
        expSumW 1 k h N A ξ * (expSumW 1 k h N B ξ) ^ n *
          (starRingEnd ℂ (expSumW 1 k h N B ξ)) ^ (n+1)‖
      ≤ ∑ ξ : Finset.Icc h k → Fin N,
          ‖expSumW 1 k h N A ξ * (expSumW 1 k h N B ξ) ^ n *
            (starRingEnd ℂ (expSumW 1 k h N B ξ)) ^ (n+1)‖ := norm_sum_le _ _
    _ = ∑ ξ : Finset.Icc h k → Fin N,
        ‖expSumW 1 k h N A ξ‖ * ‖expSumW 1 k h N B ξ‖ ^ (2*n+1) := by
        refine Finset.sum_congr rfl fun ξ _ => ?_
        rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_starRingEnd]
        rw [mul_assoc, ← pow_add]
        have hexp : n + (n + 1) = 2*n + 1 := by omega
        rw [hexp]

/-! ### Real-power combination helpers -/

lemma pow_combine_TA (Ac S Nm : ℝ) (s : ℕ) (hs : 1 ≤ s)
    (hAc : 0 ≤ Ac) (hS : 0 ≤ S) (hNm : 0 < Nm) :
    (Ac ^ (2*s) * Nm) ^ ((1:ℝ)/(2*(s:ℝ))) * (S * Nm) ^ ((1:ℝ) - 1/(2*(s:ℝ)))
      = Nm * (S ^ ((1:ℝ) - 1/(2*(s:ℝ))) * Ac) := by
  have hs0 : (s:ℝ) ≠ 0 := by positivity
  rw [Real.mul_rpow (pow_nonneg hAc _) (le_of_lt hNm), Real.mul_rpow hS (le_of_lt hNm)]
  have hAc' : (Ac ^ (2*s)) ^ ((1:ℝ)/(2*(s:ℝ))) = Ac := by
    rw [← Real.rpow_natCast Ac (2*s), ← Real.rpow_mul hAc]
    have he : ((2*s : ℕ) : ℝ) * ((1:ℝ)/(2*(s:ℝ))) = 1 := by
      push_cast
      field_simp
      try ring
    rw [he, Real.rpow_one]
  have hNm' : Nm ^ ((1:ℝ)/(2*(s:ℝ))) * Nm ^ ((1:ℝ) - 1/(2*(s:ℝ))) = Nm := by
    rw [← Real.rpow_add hNm]
    congr 1
    field_simp
    try ring
  rw [hAc']
  calc (Ac * Nm ^ ((1:ℝ)/(2*(s:ℝ)))) * (S ^ ((1:ℝ) - 1/(2*(s:ℝ))) * Nm ^ ((1:ℝ) - 1/(2*(s:ℝ))))
      = S ^ ((1:ℝ) - 1/(2*(s:ℝ))) * Ac *
          (Nm ^ ((1:ℝ)/(2*(s:ℝ))) * Nm ^ ((1:ℝ) - 1/(2*(s:ℝ)))) := by ring
    _ = S ^ ((1:ℝ) - 1/(2*(s:ℝ))) * Ac * Nm := by rw [hNm']
    _ = Nm * (S ^ ((1:ℝ) - 1/(2*(s:ℝ))) * Ac) := by ring

lemma pow_combine_TEq (S Nm : ℝ) (s : ℕ) (hs : 2 ≤ s)
    (hS : 0 ≤ S) (hNm : 0 < Nm) :
    (S * Nm) ^ ((1:ℝ)/(2*(s:ℝ))) * Nm ^ ((1:ℝ)/(2*(s:ℝ))) * (S * Nm) ^ ((1:ℝ) - 1/(s:ℝ))
      = Nm * S ^ ((1:ℝ) - 1/(2*(s:ℝ))) := by
  rcases lt_or_eq_of_le hS with hpos | h0
  · have hS0 : 0 ≤ S := le_of_lt hpos
    have hs0 : (s:ℝ) ≠ 0 := by positivity
    have ha1 : S ^ ((1:ℝ)/(2*(s:ℝ))) * S ^ ((1:ℝ) - 1/(s:ℝ)) = S ^ ((1:ℝ) - 1/(2*(s:ℝ))) := by
      rw [← Real.rpow_add hpos]
      congr 1
      field_simp
      try ring
    have ha2 : Nm ^ ((1:ℝ)/(2*(s:ℝ))) * Nm ^ ((1:ℝ)/(2*(s:ℝ))) * Nm ^ ((1:ℝ) - 1/(s:ℝ)) = Nm := by
      rw [← Real.rpow_add hNm, ← Real.rpow_add hNm]
      have he : (1:ℝ)/(2*(s:ℝ)) + (1:ℝ)/(2*(s:ℝ)) + ((1:ℝ) - 1/(s:ℝ)) = 1 := by
        field_simp
        try ring
      rw [he, Real.rpow_one]
    calc (S * Nm) ^ ((1:ℝ)/(2*(s:ℝ))) * Nm ^ ((1:ℝ)/(2*(s:ℝ))) * (S * Nm) ^ ((1:ℝ) - 1/(s:ℝ))
        = (S ^ ((1:ℝ)/(2*(s:ℝ))) * Nm ^ ((1:ℝ)/(2*(s:ℝ)))) * Nm ^ ((1:ℝ)/(2*(s:ℝ))) *
            (S ^ ((1:ℝ) - 1/(s:ℝ)) * Nm ^ ((1:ℝ) - 1/(s:ℝ))) := by
            rw [Real.mul_rpow hS0 (le_of_lt hNm), Real.mul_rpow hS0 (le_of_lt hNm)]
      _ = (S ^ ((1:ℝ)/(2*(s:ℝ))) * S ^ ((1:ℝ) - 1/(s:ℝ))) *
            (Nm ^ ((1:ℝ)/(2*(s:ℝ))) * Nm ^ ((1:ℝ)/(2*(s:ℝ))) * Nm ^ ((1:ℝ) - 1/(s:ℝ))) := by ring
      _ = S ^ ((1:ℝ) - 1/(2*(s:ℝ))) * Nm := by rw [ha1, ha2]
      _ = Nm * S ^ ((1:ℝ) - 1/(2*(s:ℝ))) := by ring
  · subst h0
    have hsR : (2:ℝ) ≤ (s:ℝ) := by exact_mod_cast hs
    have hspos : (0:ℝ) < (s:ℝ) := by linarith
    have hle : (1:ℝ)/(s:ℝ) ≤ 1/2 := by
      rw [div_le_iff hspos]; linarith
    have hle2 : (1:ℝ)/(2*(s:ℝ)) ≤ 1/4 := by
      rw [div_le_iff (by positivity)]; linarith
    have e1 : (1:ℝ)/(2*(s:ℝ)) ≠ 0 := by positivity
    have e2 : (1:ℝ) - 1/(s:ℝ) ≠ 0 := by linarith
    have e3 : (1:ℝ) - 1/(2*(s:ℝ)) ≠ 0 := by linarith
    rw [zero_mul]
    rw [Real.zero_rpow e1, Real.zero_rpow e2, Real.zero_rpow e3]
    ring

/-! ### The `S₁` Fourier bound -/

lemma TA_fourier_bound {k h n N : ℕ} (hN : 0 < N) (B A : Finset ℕ)
    (hAB : ∀ w ∈ A, w ∈ B)
    (hboundB : ∀ (y : Fin (n+1) → B) (j : Finset.Icc h k),
      ∑ i : Fin (n+1), (y i : ℕ) ^ (j : ℕ) < N)
    (hboundA : ∀ (w : A) (x' : Fin n → B) (j : Finset.Icc h k),
      (w : ℕ) ^ (j : ℕ) + ∑ i : Fin n, (x' i : ℕ) ^ (j : ℕ) < N) :
    (Fintype.card {q : A × ((Fin n → B) × (Fin (n+1) → B)) //
      ∀ j ∈ Finset.Icc h k,
        (q.1 : ℕ) ^ (j : ℕ) + ∑ i : Fin n, ((q.2.1 i : ℕ) ^ (j : ℕ)) =
          ∑ i : Fin (n+1), ((q.2.2 i : ℕ) ^ (j : ℕ))} : ℝ) ≤
      (VKIncompleteCount (n+1) k h B : ℝ) ^
        ((1:ℝ) - 1 / (2 * ((n+1 : ℕ) : ℝ))) * (A.card : ℝ) := by
  classical
  have hNpos : (0:ℝ) < (N:ℝ) := Nat.cast_pos.mpr hN
  have hNm_pos : (0:ℝ) < (N:ℝ)^(Finset.Icc h k).card := pow_pos hNpos _
  have hstep1 := TA_norm_step (k := k) (h := h) (n := n) (N := N) hN B A hboundA hboundB
  have hstep2 : (∑ ξ : Finset.Icc h k → Fin N,
        ‖expSumW 1 k h N A ξ‖ * ‖expSumW 1 k h N B ξ‖ ^ (2*n+1)) ≤
      (∑ ξ : Finset.Icc h k → Fin N, ‖expSumW 1 k h N A ξ‖ ^ (2*(n+1))) ^
          ((1:ℝ)/(2*((n+1:ℕ):ℝ))) *
        (∑ ξ : Finset.Icc h k → Fin N, ‖expSumW 1 k h N B ξ‖ ^ (2*(n+1))) ^
          ((1:ℝ) - 1/(2*((n+1:ℕ):ℝ))) := by
    have hh := holder_TA (fun ξ : Finset.Icc h k → Fin N => ‖expSumW 1 k h N A ξ‖)
        (fun ξ : Finset.Icc h k → Fin N => ‖expSumW 1 k h N B ξ‖)
        (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (n+1) (by omega)
    have he : 2*(n+1) - 1 = 2*n + 1 := by omega
    rwa [he] at hh
  have hboundAm : ∀ (x : Fin (n+1) → A) (j : Finset.Icc h k),
      ∑ i : Fin (n+1), (x i : ℕ) ^ (j : ℕ) < N := by
    intro x j
    have hx := hboundB (fun i => (⟨(x i : ℕ), hAB (x i) (x i).2⟩ : B)) j
    simpa using hx
  have hmA : (∑ ξ : Finset.Icc h k → Fin N, ‖expSumW 1 k h N A ξ‖ ^ (2*(n+1))) =
      (VKIncompleteCount (n+1) k h A : ℝ) * (N:ℝ)^(Finset.Icc h k).card := by
    have hm := fourier_momentW (k := k) (h := h) (N := N) (r := n+1) (w := 1) hN (by norm_num) A
      (by intro x j; simpa using hboundAm x j)
    rw [← hm]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [← pow_mul]
  have hmB : (∑ ξ : Finset.Icc h k → Fin N, ‖expSumW 1 k h N B ξ‖ ^ (2*(n+1))) =
      (VKIncompleteCount (n+1) k h B : ℝ) * (N:ℝ)^(Finset.Icc h k).card := by
    have hm := fourier_momentW (k := k) (h := h) (N := N) (r := n+1) (w := 1) hN (by norm_num) B
      (by intro y j; simpa using hboundB y j)
    rw [← hm]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [← pow_mul]
  have hcardA : (VKIncompleteCount (n+1) k h A : ℝ) ≤ (A.card : ℝ) ^ (2*(n+1)) := by
    exact_mod_cast VKIncompleteCount_le_card_pow (n+1) k h A
  have hGA : (∑ ξ : Finset.Icc h k → Fin N, ‖expSumW 1 k h N A ξ‖ ^ (2*(n+1))) ≤
      (A.card : ℝ) ^ (2*(n+1)) * (N:ℝ)^(Finset.Icc h k).card := by
    rw [hmA]
    exact mul_le_mul_of_nonneg_right hcardA (le_of_lt hNm_pos)
  have hGA_nonneg : 0 ≤ ∑ ξ : Finset.Icc h k → Fin N, ‖expSumW 1 k h N A ξ‖ ^ (2*(n+1)) :=
    Finset.sum_nonneg fun ξ _ => pow_nonneg (norm_nonneg _) _
  have hS_nonneg : 0 ≤ (VKIncompleteCount (n+1) k h B : ℝ) := Nat.cast_nonneg _
  have hexp1 : (0:ℝ) ≤ (1:ℝ)/(2*((n+1:ℕ):ℝ)) := by positivity
  have hexp2 : (0:ℝ) ≤ (1:ℝ) - 1/(2*((n+1:ℕ):ℝ)) := by
    have hs2 : (1:ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos n
    have h2 : (2:ℝ) ≤ 2*((n+1:ℕ):ℝ) := by linarith
    have h3 : 1/(2*((n+1:ℕ):ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  have hcomb : (N:ℝ)^(Finset.Icc h k).card *
      (Fintype.card {q : A × ((Fin n → B) × (Fin (n+1) → B)) //
        ∀ j ∈ Finset.Icc h k,
          (q.1 : ℕ) ^ (j : ℕ) + ∑ i : Fin n, ((q.2.1 i : ℕ) ^ (j : ℕ)) =
            ∑ i : Fin (n+1), ((q.2.2 i : ℕ) ^ (j : ℕ))} : ℝ) ≤
      ((A.card : ℝ) ^ (2*(n+1)) * (N:ℝ)^(Finset.Icc h k).card) ^ ((1:ℝ)/(2*((n+1:ℕ):ℝ))) *
        ((VKIncompleteCount (n+1) k h B : ℝ) * (N:ℝ)^(Finset.Icc h k).card) ^
          ((1:ℝ) - 1/(2*((n+1:ℕ):ℝ))) := by
    calc (N:ℝ)^(Finset.Icc h k).card *
        (Fintype.card {q : A × ((Fin n → B) × (Fin (n+1) → B)) //
          ∀ j ∈ Finset.Icc h k,
            (q.1 : ℕ) ^ (j : ℕ) + ∑ i : Fin n, ((q.2.1 i : ℕ) ^ (j : ℕ)) =
              ∑ i : Fin (n+1), ((q.2.2 i : ℕ) ^ (j : ℕ))} : ℝ)
        ≤ ∑ ξ : Finset.Icc h k → Fin N,
            ‖expSumW 1 k h N A ξ‖ * ‖expSumW 1 k h N B ξ‖ ^ (2*n+1) := hstep1
      _ ≤ (∑ ξ : Finset.Icc h k → Fin N, ‖expSumW 1 k h N A ξ‖ ^ (2*(n+1))) ^
              ((1:ℝ)/(2*((n+1:ℕ):ℝ))) *
            (∑ ξ : Finset.Icc h k → Fin N, ‖expSumW 1 k h N B ξ‖ ^ (2*(n+1))) ^
              ((1:ℝ) - 1/(2*((n+1:ℕ):ℝ))) := hstep2
      _ ≤ ((A.card : ℝ) ^ (2*(n+1)) * (N:ℝ)^(Finset.Icc h k).card) ^
              ((1:ℝ)/(2*((n+1:ℕ):ℝ))) *
            ((VKIncompleteCount (n+1) k h B : ℝ) * (N:ℝ)^(Finset.Icc h k).card) ^
              ((1:ℝ) - 1/(2*((n+1:ℕ):ℝ))) := by
          refine mul_le_mul ?_ ?_ ?_ ?_
          · exact Real.rpow_le_rpow hGA_nonneg hGA hexp1
          · rw [hmB]
          · exact Real.rpow_nonneg (by positivity) _
          · exact Real.rpow_nonneg (by positivity) _
  rw [pow_combine_TA (A.card : ℝ) (VKIncompleteCount (n+1) k h B : ℝ)
    ((N:ℝ)^(Finset.Icc h k).card) (n+1) (by omega) (Nat.cast_nonneg _) hS_nonneg hNm_pos] at hcomb
  exact le_of_mul_le_mul_left hcomb hNm_pos

/-! ### Norm identity for the `S₂` Fourier expansion -/

lemma TEq_norm_step {k h n N : ℕ} (hN : 0 < N) (B : Finset ℕ)
    (hboundH : ∀ (w : B) (x'' : Fin n → B) (j : Finset.Icc h k),
      2 * (w : ℕ) ^ (j : ℕ) + ∑ i : Fin n, (x'' i : ℕ) ^ (j : ℕ) < N)
    (hboundB : ∀ (y : Fin (n+2) → B) (j : Finset.Icc h k),
      ∑ i : Fin (n+2), (y i : ℕ) ^ (j : ℕ) < N) :
    (N : ℝ) ^ (Finset.Icc h k).card *
        (Fintype.card {q : B × ((Fin n → B) × (Fin (n+2) → B)) //
          ∀ j ∈ Finset.Icc h k,
            2 * (q.1 : ℕ) ^ (j : ℕ) + ∑ i : Fin n, ((q.2.1 i : ℕ) ^ (j : ℕ)) =
              ∑ i : Fin (n+2), ((q.2.2 i : ℕ) ^ (j : ℕ))} : ℝ) ≤
      ∑ ξ : Finset.Icc h k → Fin N,
        ‖expSumW 2 k h N B ξ‖ * ‖expSumW 1 k h N B ξ‖ ^ (2*n+2) := by
  have hF := fourier_TEq (k := k) (h := h) (N := N) (n := n) hN B hboundH hboundB
  have hnorm := congrArg (fun z : ℂ => ‖z‖) hF
  beta_reduce at hnorm
  rw [norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_natCast] at hnorm
  rw [← hnorm]
  calc ‖∑ ξ : Finset.Icc h k → Fin N,
        expSumW 2 k h N B ξ * (expSumW 1 k h N B ξ) ^ n *
          (starRingEnd ℂ (expSumW 1 k h N B ξ)) ^ (n+2)‖
      ≤ ∑ ξ : Finset.Icc h k → Fin N,
          ‖expSumW 2 k h N B ξ * (expSumW 1 k h N B ξ) ^ n *
            (starRingEnd ℂ (expSumW 1 k h N B ξ)) ^ (n+2)‖ := norm_sum_le _ _
    _ = ∑ ξ : Finset.Icc h k → Fin N,
        ‖expSumW 2 k h N B ξ‖ * ‖expSumW 1 k h N B ξ‖ ^ (2*n+2) := by
        refine Finset.sum_congr rfl fun ξ _ => ?_
        rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_starRingEnd]
        rw [mul_assoc, ← pow_add]
        have hexp : n + (n + 2) = 2*n + 2 := by omega
        rw [hexp]

/-! ### The `S₂` Fourier bound -/

lemma TEq_fourier_bound {k h n N : ℕ} (hN : 0 < N) (B : Finset ℕ)
    (hboundH : ∀ (w : B) (x'' : Fin n → B) (j : Finset.Icc h k),
      2 * (w : ℕ) ^ (j : ℕ) + ∑ i : Fin n, (x'' i : ℕ) ^ (j : ℕ) < N)
    (hboundB : ∀ (y : Fin (n+2) → B) (j : Finset.Icc h k),
      ∑ i : Fin (n+2), (y i : ℕ) ^ (j : ℕ) < N)
    (hbound2 : ∀ (x : Fin (n+2) → B) (j : Finset.Icc h k),
      2 * ∑ i : Fin (n+2), (x i : ℕ) ^ (j : ℕ) < N) :
    (Fintype.card {q : B × ((Fin n → B) × (Fin (n+2) → B)) //
      ∀ j ∈ Finset.Icc h k,
        2 * (q.1 : ℕ) ^ (j : ℕ) + ∑ i : Fin n, ((q.2.1 i : ℕ) ^ (j : ℕ)) =
          ∑ i : Fin (n+2), ((q.2.2 i : ℕ) ^ (j : ℕ))} : ℝ) ≤
      (VKIncompleteCount (n+2) k h B : ℝ) ^
        ((1:ℝ) - 1 / (2 * ((n+2 : ℕ) : ℝ))) := by
  classical
  have hNpos : (0:ℝ) < (N:ℝ) := Nat.cast_pos.mpr hN
  have hNm_pos : (0:ℝ) < (N:ℝ)^(Finset.Icc h k).card := pow_pos hNpos _
  have hstep1 := TEq_norm_step (k := k) (h := h) (n := n) (N := N) hN B hboundH hboundB
  have hcardΩ : Fintype.card (Finset.Icc h k → Fin N) = N ^ (Finset.Icc h k).card := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  have hstep2 : (∑ ξ : Finset.Icc h k → Fin N,
        ‖expSumW 2 k h N B ξ‖ * ‖expSumW 1 k h N B ξ‖ ^ (2*n+2)) ≤
      (∑ ξ : Finset.Icc h k → Fin N, ‖expSumW 2 k h N B ξ‖ ^ (2*(n+2))) ^
          ((1:ℝ)/(2*((n+2:ℕ):ℝ))) *
        ((Fintype.card (Finset.Icc h k → Fin N) : ℝ) ^ ((1:ℝ)/(2*((n+2:ℕ):ℝ))) *
          (∑ ξ : Finset.Icc h k → Fin N, ‖expSumW 1 k h N B ξ‖ ^ (2*(n+2))) ^
            ((1:ℝ) - 1/((n+2:ℕ):ℝ))) := by
    have hh := holder_TEq (fun ξ : Finset.Icc h k → Fin N => ‖expSumW 2 k h N B ξ‖)
        (fun ξ : Finset.Icc h k → Fin N => ‖expSumW 1 k h N B ξ‖)
        (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (n+2) (by omega)
    have he : 2*((n+2)-1) = 2*n+2 := by omega
    rwa [he] at hh
  have hm1 : (∑ ξ : Finset.Icc h k → Fin N, ‖expSumW 2 k h N B ξ‖ ^ (2*(n+2))) =
      (VKIncompleteCount (n+2) k h B : ℝ) * (N:ℝ)^(Finset.Icc h k).card := by
    have hm := fourier_momentW (k := k) (h := h) (N := N) (r := n+2) (w := 2) hN (by norm_num) B
      (by intro x j; simpa using hbound2 x j)
    rw [← hm]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [← pow_mul]
  have hm2 : (∑ ξ : Finset.Icc h k → Fin N, ‖expSumW 1 k h N B ξ‖ ^ (2*(n+2))) =
      (VKIncompleteCount (n+2) k h B : ℝ) * (N:ℝ)^(Finset.Icc h k).card := by
    have hm := fourier_momentW (k := k) (h := h) (N := N) (r := n+2) (w := 1) hN (by norm_num) B
      (by intro y j; simpa using hboundB y j)
    rw [← hm]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [← pow_mul]
  have hcardcast : (Fintype.card (Finset.Icc h k → Fin N) : ℝ) = (N:ℝ)^(Finset.Icc h k).card := by
    rw [hcardΩ]; push_cast; ring
  have hexp1 : (0:ℝ) ≤ (1:ℝ)/(2*((n+2:ℕ):ℝ)) := by positivity
  have hexp2 : (0:ℝ) ≤ (1:ℝ) - 1/((n+2:ℕ):ℝ) := by
    have hs2 : (2:ℝ) ≤ ((n+2:ℕ):ℝ) := by exact_mod_cast (show 2 ≤ n+2 by omega)
    have h3 : 1/((n+2:ℕ):ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  have hcomb : (N:ℝ)^(Finset.Icc h k).card *
      (Fintype.card {q : B × ((Fin n → B) × (Fin (n+2) → B)) //
        ∀ j ∈ Finset.Icc h k,
          2 * (q.1 : ℕ) ^ (j : ℕ) + ∑ i : Fin n, ((q.2.1 i : ℕ) ^ (j : ℕ)) =
            ∑ i : Fin (n+2), ((q.2.2 i : ℕ) ^ (j : ℕ))} : ℝ) ≤
      ((VKIncompleteCount (n+2) k h B : ℝ) * (N:ℝ)^(Finset.Icc h k).card) ^
          ((1:ℝ)/(2*((n+2:ℕ):ℝ))) *
        ((N:ℝ)^(Finset.Icc h k).card) ^ ((1:ℝ)/(2*((n+2:ℕ):ℝ))) *
        ((VKIncompleteCount (n+2) k h B : ℝ) * (N:ℝ)^(Finset.Icc h k).card) ^
          ((1:ℝ) - 1/((n+2:ℕ):ℝ)) := by
    calc (N:ℝ)^(Finset.Icc h k).card *
        (Fintype.card {q : B × ((Fin n → B) × (Fin (n+2) → B)) //
          ∀ j ∈ Finset.Icc h k,
            2 * (q.1 : ℕ) ^ (j : ℕ) + ∑ i : Fin n, ((q.2.1 i : ℕ) ^ (j : ℕ)) =
              ∑ i : Fin (n+2), ((q.2.2 i : ℕ) ^ (j : ℕ))} : ℝ)
        ≤ ∑ ξ : Finset.Icc h k → Fin N,
            ‖expSumW 2 k h N B ξ‖ * ‖expSumW 1 k h N B ξ‖ ^ (2*n+2) := hstep1
      _ ≤ (∑ ξ : Finset.Icc h k → Fin N, ‖expSumW 2 k h N B ξ‖ ^ (2*(n+2))) ^
              ((1:ℝ)/(2*((n+2:ℕ):ℝ))) *
            ((Fintype.card (Finset.Icc h k → Fin N) : ℝ) ^ ((1:ℝ)/(2*((n+2:ℕ):ℝ))) *
              (∑ ξ : Finset.Icc h k → Fin N, ‖expSumW 1 k h N B ξ‖ ^ (2*(n+2))) ^
                ((1:ℝ) - 1/((n+2:ℕ):ℝ))) := hstep2
      _ = ((VKIncompleteCount (n+2) k h B : ℝ) * (N:ℝ)^(Finset.Icc h k).card) ^
              ((1:ℝ)/(2*((n+2:ℕ):ℝ))) *
            ((N:ℝ)^(Finset.Icc h k).card) ^ ((1:ℝ)/(2*((n+2:ℕ):ℝ))) *
            ((VKIncompleteCount (n+2) k h B : ℝ) * (N:ℝ)^(Finset.Icc h k).card) ^
              ((1:ℝ) - 1/((n+2:ℕ):ℝ)) := by
          rw [hm1, hm2, hcardcast]
          ring
  rw [pow_combine_TEq (VKIncompleteCount (n+2) k h B : ℝ) ((N:ℝ)^(Finset.Icc h k).card)
    (n+2) (by omega) (Nat.cast_nonneg _) hNm_pos] at hcomb
  exact le_of_mul_le_mul_left hcomb hNm_pos


/-! ### Swapping the two tuples in `VKSolAux` -/

lemma VKSolAux_swap {s k h : ℕ} (B : Finset ℕ) (p : (Fin s → ℕ) → (Fin s → ℕ) → Prop) :
    VKSolAux s k h B (fun x y => p y x) = VKSolAux s k h B p := by
  classical
  unfold VKSolAux
  refine Fintype.card_congr ⟨?_, ?_, ?_, ?_⟩
  · intro a
    exact ⟨(a.1.2, a.1.1), ⟨fun j hj => (a.2.1 j hj).symm, a.2.2⟩⟩
  · intro a
    exact ⟨(a.1.2, a.1.1), ⟨fun j hj => (a.2.1 j hj).symm, a.2.2⟩⟩
  · intro a; rfl
  · intro a; rfl

/-! ### Membership in the filtered set vs. the real inequality -/

lemma VKSolAux_filter_le {s k h : ℕ} (B : Finset ℕ) (Q : ℝ) (i : Fin s) :
    VKSolAux s k h B (fun x y => (x i : ℝ) ≤ Q) =
      VKSolAux s k h B (fun x y => x i ∈ B.filter (fun w : ℕ => (w : ℝ) ≤ Q)) := by
  classical
  rw [VKSolAux_eq_filter, VKSolAux_eq_filter]
  congr 1
  apply Finset.ext
  intro xy
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hs, hQ⟩
    exact ⟨hs, (xy.1 i).2, hQ⟩
  · rintro ⟨hs, hmem⟩
    exact ⟨hs, hmem.2⟩

/-! ### The `S₁` counting bound -/

lemma S1_le_TA {k h t s r : ℕ} (P R : ℝ) (hs : 0 < s) :
    VKLemma41S1 k h t s r P R ≤
      2 * s * VKSolAux s k h (VKSmoothSet P R)
        (fun x y => (x ⟨0, hs⟩ : ℝ) ≤ P ^ ((1:ℝ)/5)) := by
  classical
  set Q : ℝ := P ^ ((1:ℝ)/5)
  unfold VKLemma41S1
  have h1 := VKSolAux_le_sum (s := s) (k := k) (h := h) (B := VKSmoothSet P R)
    (ι := Fin s × Bool)
    (p := fun x y => VKClassS1 s P x y)
    (q := fun ib x y => if ib.2 then (x ib.1 : ℝ) ≤ Q else (y ib.1 : ℝ) ≤ Q)
    (by
      intro x y hxy
      unfold VKClassS1 at hxy
      obtain ⟨i, hi | hi⟩ := hxy
      · exact ⟨(i, true), by simp only [if_true]; exact hi⟩
      · exact ⟨(i, false), by simp only [if_false]; exact hi⟩)
  refine le_trans h1 ?_
  have hsum : ∑ ib : Fin s × Bool, VKSolAux s k h (VKSmoothSet P R)
      (fun x y => if ib.2 then (x ib.1 : ℝ) ≤ Q else (y ib.1 : ℝ) ≤ Q) =
      ∑ i : Fin s, (VKSolAux s k h (VKSmoothSet P R) (fun x y => (x i : ℝ) ≤ Q) +
        VKSolAux s k h (VKSmoothSet P R) (fun x y => (y i : ℝ) ≤ Q)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool]
    simp
  rw [hsum]
  have hcoord : ∀ i : Fin s,
      VKSolAux s k h (VKSmoothSet P R) (fun x y => (x i : ℝ) ≤ Q) =
        VKSolAux s k h (VKSmoothSet P R) (fun x y => (x ⟨0, hs⟩ : ℝ) ≤ Q) :=
    fun i => VKSolAux_coord_le hs (VKSmoothSet P R) Q i
  have hswap : ∀ i : Fin s,
      VKSolAux s k h (VKSmoothSet P R) (fun x y => (y i : ℝ) ≤ Q) =
        VKSolAux s k h (VKSmoothSet P R) (fun x y => (x i : ℝ) ≤ Q) :=
    fun i => VKSolAux_swap (VKSmoothSet P R) (fun x y => (x i : ℝ) ≤ Q)
  have hsum2 : ∑ i : Fin s, (VKSolAux s k h (VKSmoothSet P R) (fun x y => (x i : ℝ) ≤ Q) +
        VKSolAux s k h (VKSmoothSet P R) (fun x y => (y i : ℝ) ≤ Q)) =
      ∑ _i : Fin s, (2 * VKSolAux s k h (VKSmoothSet P R) (fun x y => (x ⟨0, hs⟩ : ℝ) ≤ Q)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hswap i, hcoord i]
    ring
  rw [hsum2]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact le_of_eq (by ring)

lemma TA_fourier_bound' {k h n N : ℕ} (hN : 0 < N) (B : Finset ℕ) (Q : ℝ)
    (hboundB : ∀ (y : Fin (n+1) → B) (j : Finset.Icc h k),
      ∑ i : Fin (n+1), (y i : ℕ) ^ (j : ℕ) < N)
    (hboundA : ∀ (w : B.filter (fun w : ℕ => (w:ℝ) ≤ Q)) (x' : Fin n → B) (j : Finset.Icc h k),
      (w : ℕ) ^ (j : ℕ) + ∑ i : Fin n, (x' i : ℕ) ^ (j : ℕ) < N) :
    (VKSolAux (n+1) k h B (fun x y => (x (0 : Fin (n+1)) : ℝ) ≤ Q) : ℝ) ≤
      (VKIncompleteCount (n+1) k h B : ℝ) ^
        ((1:ℝ) - 1 / (2 * ((n+1 : ℕ) : ℝ))) *
        ((B.filter (fun w : ℕ => (w:ℝ) ≤ Q)).card : ℝ) := by
  classical
  have hAB : ∀ w ∈ B.filter (fun w : ℕ => (w:ℝ) ≤ Q), w ∈ B := by
    intro w hw; exact (Finset.mem_filter.mp hw).1
  have hcard := card_TA_cons (n := n) (k := k) (h := h) (B := B)
    (A := B.filter (fun w : ℕ => (w:ℝ) ≤ Q)) hAB
  have hmem := VKSolAux_filter_le (s := n+1) (k := k) (h := h) B Q (0 : Fin (n+1))
  -- rewrite left side using hmem
  have hL : (VKSolAux (n+1) k h B (fun x y => (x (0 : Fin (n+1)) : ℝ) ≤ Q) : ℝ) =
      (Fintype.card {q : (B.filter (fun w : ℕ => (w:ℝ) ≤ Q)) ×
          ((Fin n → B) × (Fin (n+1) → B)) //
        ∀ j ∈ Finset.Icc h k,
          (q.1 : ℕ) ^ (j : ℕ) + ∑ i : Fin n, ((q.2.1 i : ℕ) ^ (j : ℕ)) =
            ∑ i : Fin (n+1), ((q.2.2 i : ℕ) ^ (j : ℕ))} : ℝ) := by
    have hnat : VKSolAux (n+1) k h B (fun x y => (x (0 : Fin (n+1)) : ℝ) ≤ Q) =
        Fintype.card {q : (B.filter (fun w : ℕ => (w:ℝ) ≤ Q)) ×
          ((Fin n → B) × (Fin (n+1) → B)) //
        ∀ j ∈ Finset.Icc h k,
          (q.1 : ℕ) ^ (j : ℕ) + ∑ i : Fin n, ((q.2.1 i : ℕ) ^ (j : ℕ)) =
            ∑ i : Fin (n+1), ((q.2.2 i : ℕ) ^ (j : ℕ))} := hmem.trans hcard.symm
    exact_mod_cast hnat
  rw [hL]
  exact TA_fourier_bound (k := k) (h := h) (n := n) (N := N) hN B
    (B.filter (fun w : ℕ => (w:ℝ) ≤ Q)) hAB hboundB hboundA

/-! ### The `S₂` counting bound -/

lemma card_pair_index_le (s t : ℕ) :
    Fintype.card {p : Fin s × Fin s // (p.1 : ℕ) < (p.2 : ℕ) ∧ (p.2 : ℕ) < t} ≤ t * t := by
  classical
  let f : {p : Fin s × Fin s // (p.1 : ℕ) < (p.2 : ℕ) ∧ (p.2 : ℕ) < t} → Fin t × Fin t :=
    fun p => (⟨p.1.1.1, by have := p.2.2; omega⟩, ⟨p.1.2.1, by have := p.2.2; omega⟩)
  have hinj : Function.Injective f := by
    intro a b hab
    have h1 : a.1.1.1 = b.1.1.1 := by
      have := congrArg (fun z : Fin t × Fin t => (z.1 : ℕ)) hab
      simpa using this
    have h2 : a.1.2.1 = b.1.2.1 := by
      have := congrArg (fun z : Fin t × Fin t => (z.2 : ℕ)) hab
      simpa using this
    apply Subtype.ext
    apply Prod.ext
    · exact Fin.ext h1
    · exact Fin.ext h2
  calc Fintype.card _ ≤ Fintype.card (Fin t × Fin t) := Fintype.card_le_of_injective f hinj
    _ = t * t := by simp [Fintype.card_prod]

lemma S2_le_sum {k h t s r : ℕ} (P R : ℝ) :
    VKLemma41S2 k h t s r P R ≤
      ∑ p : {p : Fin s × Fin s // (p.1 : ℕ) < (p.2 : ℕ) ∧ (p.2 : ℕ) < t},
        (VKSolAux s k h (VKSmoothSet P R) (fun x y => x p.1.1 = x p.1.2) +
          VKSolAux s k h (VKSmoothSet P R) (fun x y => y p.1.1 = y p.1.2)) := by
  classical
  unfold VKLemma41S2
  have h1 := VKSolAux_le_sum (s := s) (k := k) (h := h) (B := VKSmoothSet P R)
    (ι := {p : Fin s × Fin s // (p.1 : ℕ) < (p.2 : ℕ) ∧ (p.2 : ℕ) < t} × Bool)
    (p := fun x y => ¬ VKClassS1 s P x y ∧ VKClassS2 t s x y)
    (q := fun pb x y => if pb.2 then x pb.1.1.1 = x pb.1.1.2 else y pb.1.1.1 = y pb.1.1.2)
    (by
      intro x y hxy
      obtain ⟨hns1, hall⟩ := hxy
      unfold VKClassS2 at hall
      obtain ⟨i, j, hij, hjt, hxyij⟩ := hall
      have hcond : ((i, j).1 : ℕ) < ((i, j).2 : ℕ) ∧ ((i, j).2 : ℕ) < t := ⟨hij, hjt⟩
      by_cases hx : x i = x j
      · exact ⟨(⟨(i, j), hcond⟩, true), by simp only [if_true]; exact hx⟩
      · have hy : y i = y j := hxyij.resolve_left hx
        exact ⟨(⟨(i, j), hcond⟩, false), by simp only [if_false]; exact hy⟩)
  refine le_trans h1 ?_
  have hsum : ∑ ib : {p : Fin s × Fin s // (p.1 : ℕ) < (p.2 : ℕ) ∧ (p.2 : ℕ) < t} × Bool,
      VKSolAux s k h (VKSmoothSet P R)
        (fun x y => if ib.2 then x ib.1.1.1 = x ib.1.1.2 else y ib.1.1.1 = y ib.1.1.2) =
      ∑ p : {p : Fin s × Fin s // (p.1 : ℕ) < (p.2 : ℕ) ∧ (p.2 : ℕ) < t},
        (VKSolAux s k h (VKSmoothSet P R) (fun x y => x p.1.1 = x p.1.2) +
          VKSolAux s k h (VKSmoothSet P R) (fun x y => y p.1.1 = y p.1.2)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Fintype.sum_bool]
    simp
  rw [hsum]

lemma S2_le_teq {k h t s r : ℕ} (P R : ℝ) (i₀ i₁ : Fin s) (hi01 : i₀ ≠ i₁)
    (hpair : ∀ i j : Fin s, (i : ℕ) < (j : ℕ) → (j : ℕ) < t →
      ∃ σ : Equiv.Perm (Fin s), σ i₀ = i ∧ σ i₁ = j) :
    VKLemma41S2 k h t s r P R ≤
      2 * (t * t) * VKSolAux s k h (VKSmoothSet P R) (fun x y => x i₀ = x i₁) := by
  classical
  refine le_trans (S2_le_sum P R) ?_
  have hterm : ∀ p : {p : Fin s × Fin s // (p.1 : ℕ) < (p.2 : ℕ) ∧ (p.2 : ℕ) < t},
      VKSolAux s k h (VKSmoothSet P R) (fun x y => x p.1.1 = x p.1.2) +
        VKSolAux s k h (VKSmoothSet P R) (fun x y => y p.1.1 = y p.1.2)
      = 2 * VKSolAux s k h (VKSmoothSet P R) (fun x y => x i₀ = x i₁) := by
    intro p
    obtain ⟨⟨i, j⟩, hij, hjt⟩ := p
    obtain ⟨σ, hσ0, hσ1⟩ := hpair i j hij hjt
    have hx : VKSolAux s k h (VKSmoothSet P R) (fun x y => x i = x j) =
        VKSolAux s k h (VKSmoothSet P R) (fun x y => x i₀ = x i₁) :=
      VKSolAux_pair_eq (VKSmoothSet P R) i₀ i₁ hi01 i j σ hσ0 hσ1
    have hy : VKSolAux s k h (VKSmoothSet P R) (fun x y => y i = y j) =
        VKSolAux s k h (VKSmoothSet P R) (fun x y => x i₀ = x i₁) := by
      rw [VKSolAux_swap]
      exact hx
    rw [hx, hy]
    ring
  have hsum2 : ∑ p : {p : Fin s × Fin s // (p.1 : ℕ) < (p.2 : ℕ) ∧ (p.2 : ℕ) < t},
      (VKSolAux s k h (VKSmoothSet P R) (fun x y => x p.1.1 = x p.1.2) +
        VKSolAux s k h (VKSmoothSet P R) (fun x y => y p.1.1 = y p.1.2)) =
      ∑ _p : {p : Fin s × Fin s // (p.1 : ℕ) < (p.2 : ℕ) ∧ (p.2 : ℕ) < t},
        (2 * VKSolAux s k h (VKSmoothSet P R) (fun x y => x i₀ = x i₁)) := by
    refine Finset.sum_congr rfl fun p _ => hterm p
  rw [hsum2, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hcard := card_pair_index_le s t
  calc Fintype.card {p : Fin s × Fin s // (p.1 : ℕ) < (p.2 : ℕ) ∧ (p.2 : ℕ) < t} *
        (2 * VKSolAux s k h (VKSmoothSet P R) (fun x y => x i₀ = x i₁))
      ≤ (t * t) * (2 * VKSolAux s k h (VKSmoothSet P R) (fun x y => x i₀ = x i₁)) :=
        Nat.mul_le_mul_right _ hcard
    _ = 2 * (t * t) * VKSolAux s k h (VKSmoothSet P R) (fun x y => x i₀ = x i₁) := by ring

/-! ### The `S₂` Fourier bound wrapper -/

lemma TEq_fourier_bound' {k h n N : ℕ} (hN : 0 < N) (B : Finset ℕ)
    (hboundH : ∀ (w : B) (x'' : Fin n → B) (j : Finset.Icc h k),
      2 * (w : ℕ) ^ (j : ℕ) + ∑ i : Fin n, (x'' i : ℕ) ^ (j : ℕ) < N)
    (hboundB : ∀ (y : Fin (n+2) → B) (j : Finset.Icc h k),
      ∑ i : Fin (n+2), (y i : ℕ) ^ (j : ℕ) < N)
    (hbound2 : ∀ (x : Fin (n+2) → B) (j : Finset.Icc h k),
      2 * ∑ i : Fin (n+2), (x i : ℕ) ^ (j : ℕ) < N) :
    (VKSolAux (n+2) k h B (fun x y => x (0 : Fin (n+2)) = x (1 : Fin (n+2))) : ℝ) ≤
      (VKIncompleteCount (n+2) k h B : ℝ) ^
        ((1:ℝ) - 1 / (2 * ((n+2 : ℕ) : ℝ))) := by
  classical
  have hcard := card_TEq_cons (n := n) (k := k) (h := h) B
  rw [← hcard]
  exact TEq_fourier_bound (k := k) (h := h) (n := n) (N := N) hN B hboundH hboundB hbound2

end SmallVarAnalysisAux

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
