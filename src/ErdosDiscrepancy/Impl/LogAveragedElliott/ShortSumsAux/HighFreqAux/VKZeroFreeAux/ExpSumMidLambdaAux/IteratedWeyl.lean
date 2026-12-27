import Mathlib
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumMidLambdaAux.KusminLandau

set_option maxHeartbeats 1600000

noncomputable section

open scoped BigOperators

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-- The list of entries `1 ≤ h ≤ H` encoded by a vector `v : Fin j → Fin H`. -/
private def vecList {H : ℕ} {j : ℕ} (v : Fin j → Fin H) : List ℕ :=
  List.ofFn (fun i => (v i).val + 1)

private def vecSum {H : ℕ} {j : ℕ} (v : Fin j → Fin H) : ℕ := (vecList v).sum

private lemma vecList_length {H : ℕ} {j : ℕ} (v : Fin j → Fin H) :
    (vecList v).length = j := by
  simp [vecList]

private lemma vecList_mem {H : ℕ} {j : ℕ} (v : Fin j → Fin H) {h : ℕ}
    (hh : h ∈ vecList v) : 1 ≤ h ∧ h ≤ H := by
  rw [vecList, List.mem_ofFn] at hh
  obtain ⟨i, rfl⟩ := hh
  have hi := (v i).isLt
  dsimp only
  constructor <;> omega

private lemma vecList_snoc {H : ℕ} {j : ℕ} (v : Fin j → Fin H) (e : Fin H) :
    vecList (Fin.snoc v e) = vecList v ++ [e.val + 1] := by
  unfold vecList
  rw [List.ofFn_succ', List.concat_eq_append]
  let w : Fin (j + 1) → Fin H := Fin.snoc (α := fun _ : Fin (j + 1) => Fin H) v e
  have hleft : (List.ofFn fun i : Fin j => (w i.castSucc).val + 1)
      = List.ofFn (fun i : Fin j => (v i).val + 1) := by
    congr 1
    funext i
    simp [w, Fin.snoc_castSucc]
  have hright : (w (Fin.last j)).val + 1 = e.val + 1 := by
    simp [w, Fin.snoc_last]
  rw [hleft, hright]

private lemma vecSum_snoc {H : ℕ} {j : ℕ} (v : Fin j → Fin H) (e : Fin H) :
    vecSum (Fin.snoc v e) = vecSum v + (e.val + 1) := by
  simp [vecSum, vecList_snoc, List.sum_append]

private lemma vecSum_eq_sum {H : ℕ} {j : ℕ} (v : Fin j → Fin H) :
    vecSum v = ∑ i : Fin j, ((v i).val + 1) := by
  simp [vecSum, vecList, List.sum_ofFn]

private lemma vecSum_le {H : ℕ} {j : ℕ} (v : Fin j → Fin H) :
    vecSum v ≤ j * H := by
  rw [vecSum_eq_sum]
  have hterm : ∀ i : Fin j, ((v i).val + 1) ≤ H := by
    intro i
    have := (v i).isLt
    omega
  calc
    ∑ i : Fin j, ((v i).val + 1) ≤ ∑ _i : Fin j, H := by
      exact Finset.sum_le_sum (fun i _ => hterm i)
    _ = j * H := by
      simp [Finset.sum_const, Finset.card_fin, Nat.mul_comm]

private lemma shiftProd_append_singleton (l : List ℕ) (h : ℕ) :
    shiftProd (l ++ [h]) = shiftProd l * (h : ℝ) := by
  simp [shiftProd, List.map_append]

private lemma shiftProd_vecList {H : ℕ} {j : ℕ} (v : Fin j → Fin H) :
    shiftProd (vecList v) = ∏ i : Fin j, (((v i).val + 1 : ℕ) : ℝ) := by
  unfold shiftProd vecList
  rw [List.map_ofFn]
  rw [List.prod_ofFn]
  rfl

private lemma iterDelta_append_singleton (l : List ℕ) (d : ℕ) (g : ℝ → ℝ) :
    iterDelta (l ++ [d]) g = delta d (iterDelta l g) := by
  unfold iterDelta
  rw [List.foldl_append]
  simp

private lemma iterDelta_vecList_snoc {H : ℕ} {j : ℕ} (v : Fin j → Fin H) (e : Fin H)
    (g : ℝ → ℝ) :
    iterDelta (vecList (Fin.snoc v e)) g
      = delta (e.val + 1) (iterDelta (vecList v) g) := by
  rw [vecList_snoc, iterDelta_append_singleton]

private lemma expPhase_neg (x : ℝ) : starRingEnd ℂ (expPhase x) = expPhase (-x) := by
  unfold expPhase
  rw [← Complex.exp_conj]
  congr 1
  have hz : x * (2 * Real.pi * Complex.I)
      = (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  have hzneg : (((-x : ℝ) : ℂ) * (2 * Real.pi * Complex.I))
      = -(((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [hz, hzneg]
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

private lemma expPhase_sub (x y : ℝ) :
    expPhase (x - y) = expPhase x * starRingEnd ℂ (expPhase y) := by
  rw [expPhase_neg, ← expPhase_add]
  rw [sub_eq_add_neg]

/-- The differenced exponential sum at a vector `v` of length `j`. -/
private noncomputable def S {H : ℕ} (f : ℝ → ℝ) (A B : ℕ) {j : ℕ}
    (v : Fin j → Fin H) : ℂ :=
  ∑ n ∈ Finset.Ioc A (B - vecSum v), expPhase (iterDelta (vecList v) f n)

private noncomputable def Z (H : ℕ) (f : ℝ → ℝ) (A B j : ℕ) : ℝ :=
  ∑ v : Fin j → Fin H, ‖S f A B v‖

private noncomputable def W (H : ℕ) (f : ℝ → ℝ) (A B j : ℕ) : ℝ :=
  Z H f A B j / (H : ℝ) ^ j

private lemma sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_iff]
  constructor
  · positivity
  · have hsq : (Real.sqrt a + Real.sqrt b) ^ 2
        = a + b + 2 * (Real.sqrt a * Real.sqrt b) := by
      rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
      ring
    have hnn : 0 ≤ 2 * (Real.sqrt a * Real.sqrt b) := by positivity
    rw [hsq]
    linarith


private lemma vecSum_succ_bound {H j : ℕ} (v : Fin j → Fin H) :
    vecSum v ≤ (j + 1) * H := by
  have hsum : vecSum v ≤ j * H := vecSum_le v
  have hsucc : j * H ≤ (j + 1) * H := by
    rw [Nat.add_mul, one_mul]
    exact Nat.le_add_right _ _
  exact le_trans hsum hsucc

private lemma vec_H_le_sub {H j A B : ℕ} (hH1 : 1 ≤ H) (v : Fin j → Fin H)
    (hMle : (j + 1) * H ≤ B - A) :
    H ≤ (B - vecSum v) - A := by
  have hsum : vecSum v ≤ j * H := vecSum_le v
  have hsucc : j * H ≤ (j + 1) * H := by
    rw [Nat.add_mul, one_mul]
    exact Nat.le_add_right _ _
  have hvecM : vecSum v ≤ B - A := le_trans hsum (le_trans hsucc hMle)
  have hHpos : 0 < H := lt_of_lt_of_le Nat.zero_lt_one hH1
  have hj1 : 0 < j + 1 := Nat.succ_pos j
  have h1le : 1 ≤ (j + 1) * H := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hMpos : 0 < B - A := lt_of_lt_of_le h1le hMle
  have hAB : A ≤ B := le_of_lt (Nat.lt_of_sub_pos hMpos)
  have hvecB : vecSum v ≤ B := le_trans hvecM (Nat.sub_le B A)
  have hMle' : (j + 1) * H + A ≤ B := (Nat.le_sub_iff_add_le hAB).mp hMle
  have hAle : A ≤ B - vecSum v := by
    apply (Nat.le_sub_iff_add_le hvecB).mpr
    have h1 : vecSum v + H ≤ (j + 1) * H := by
      calc vecSum v + H ≤ j * H + H := Nat.add_le_add_right hsum H
        _ = (j + 1) * H := by rw [Nat.add_mul, one_mul]
    have h2 : A + (vecSum v + H) ≤ B := by
      calc A + (vecSum v + H) ≤ A + (j + 1) * H := Nat.add_le_add_left h1 A
        _ = (j + 1) * H + A := Nat.add_comm _ _
        _ ≤ B := hMle'
    omega
  apply (Nat.le_sub_iff_add_le hAle).mpr
  apply (Nat.le_sub_iff_add_le hvecB).mpr
  have h1 : H + vecSum v ≤ (j + 1) * H := by
    calc H + vecSum v ≤ H + j * H := Nat.add_le_add_left hsum H
      _ = j * H + H := Nat.add_comm _ _
      _ = (j + 1) * H := by rw [Nat.add_mul, one_mul]
  have h2 : A + (H + vecSum v) ≤ B := by
    calc A + (H + vecSum v) ≤ A + (j + 1) * H := Nat.add_le_add_left h1 A
      _ = (j + 1) * H + A := Nat.add_comm _ _
      _ ≤ B := hMle'
  omega

private lemma sum_Icc_one_eq_sum_fin {H : ℕ} (g : ℕ → ℝ) :
    ∑ d ∈ Finset.Icc 1 H, g d = ∑ e : Fin H, g (e.val + 1) := by
  have hIcc : Finset.Icc 1 H = Finset.Ico 1 (H + 1) := by
    ext d
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  calc
    ∑ d ∈ Finset.Icc 1 H, g d
        = ∑ k ∈ Finset.range H, g (1 + k) := by
          rw [hIcc, Finset.sum_Ico_eq_sum_range]
          simp
    _ = ∑ k ∈ Finset.range H, g (k + 1) := by
          apply Finset.sum_congr rfl
          intro k hk
          congr 1
          omega
    _ = ∑ e : Fin H, g (e.val + 1) := by
          rw [Fin.sum_univ_eq_sum_range (fun k => g (k + 1)) H]

private lemma weyl_term_eq {H : ℕ} (f : ℝ → ℝ) (A B : ℕ) {j : ℕ}
    (v : Fin j → Fin H) (e : Fin H) :
    (∑ n ∈ Finset.Ioc A (B - vecSum v - (e.val + 1)),
        expPhase (iterDelta (vecList v) f ((n + (e.val + 1) : ℕ) : ℝ)) *
          starRingEnd ℂ (expPhase (iterDelta (vecList v) f (n : ℝ))))
      = S f A B (Fin.snoc (α := fun _ : Fin (j + 1) => Fin H) v e) := by
  have hidx : B - vecSum v - (e.val + 1)
      = B - vecSum (Fin.snoc (α := fun _ : Fin (j + 1) => Fin H) v e) := by
    rw [vecSum_snoc, Nat.sub_sub]
  rw [hidx]
  unfold S
  apply Finset.sum_congr rfl
  intro n hn
  rw [iterDelta_vecList_snoc]
  simp only [delta]
  rw [expPhase_sub]
  have harg : (n : ℝ) + ((e.val + 1 : ℕ) : ℝ) = ((n + (e.val + 1) : ℕ) : ℝ) := by
    push_cast
    ring
  rw [harg]

private lemma S_sq_le {H : ℕ} (f : ℝ → ℝ) (A B : ℕ) {j : ℕ}
    (hH1 : 1 ≤ H) (v : Fin j → Fin H)
    (hvecM : vecSum v ≤ B - A)
    (hHle : H ≤ (B - vecSum v) - A) :
    ‖S f A B v‖ ^ 2 ≤
      (2 * ((B - A : ℕ) : ℝ) / (H : ℝ)) *
        (((B - A : ℕ) : ℝ) + 2 * ∑ e : Fin H, ‖S f A B (Fin.snoc v e)‖) := by
  let bv : ℕ := B - vecSum v
  let a : ℕ → ℂ := fun n => expPhase (iterDelta (vecList v) f (n : ℝ))
  have hHle' : H ≤ bv - A := by simpa [bv] using hHle
  have ha : ∀ n ∈ Finset.Ioc A bv, ‖a n‖ ≤ 1 := by
    intro n hn
    dsimp [a]
    exact le_of_eq (norm_expPhase _)
  have hW := weyl_differencing a A bv H hH1 hHle' ha
  have hS_eq : (∑ n ∈ Finset.Ioc A bv, a n) = S f A B v := by
    dsimp [a, bv]
    unfold S
    apply Finset.sum_congr rfl
    intro n hn
    rfl
  rw [hS_eq] at hW
  let Tactual : ℝ :=
    ∑ d ∈ Finset.Icc 1 (H - 1),
      ‖∑ n ∈ Finset.Ioc A (bv - d), a (n + d) * starRingEnd ℂ (a n)‖
  let Tbig : ℝ := ∑ e : Fin H, ‖S f A B (Fin.snoc v e)‖
  have hterm : ∀ e : Fin H,
      ‖∑ n ∈ Finset.Ioc A (bv - (e.val + 1)),
          a (n + (e.val + 1)) * starRingEnd ℂ (a n)‖
        = ‖S f A B (Fin.snoc (α := fun _ : Fin (j + 1) => Fin H) v e)‖ := by
    intro e
    have h := weyl_term_eq (f := f) (A := A) (B := B) (v := v) (e := e)
    simpa [a, bv] using congrArg (fun z : ℂ => ‖z‖) h
  have hT_le : Tactual ≤ Tbig := by
    dsimp [Tactual, Tbig]
    have hsub : Finset.Icc 1 (H - 1) ⊆ Finset.Icc 1 H := by
      intro d hd
      simp only [Finset.mem_Icc] at hd ⊢
      omega
    calc
      ∑ d ∈ Finset.Icc 1 (H - 1),
          ‖∑ n ∈ Finset.Ioc A (bv - d), a (n + d) * starRingEnd ℂ (a n)‖
          ≤ ∑ d ∈ Finset.Icc 1 H,
              ‖∑ n ∈ Finset.Ioc A (bv - d), a (n + d) * starRingEnd ℂ (a n)‖ := by
            apply Finset.sum_le_sum_of_subset_of_nonneg hsub
            intro d hd hnot
            positivity
      _ = ∑ e : Fin H,
            ‖∑ n ∈ Finset.Ioc A (bv - (e.val + 1)),
                a (n + (e.val + 1)) * starRingEnd ℂ (a n)‖ := by
            exact sum_Icc_one_eq_sum_fin
              (fun d => ‖∑ n ∈ Finset.Ioc A (bv - d),
                a (n + d) * starRingEnd ℂ (a n)‖)
      _ = ∑ e : Fin H, ‖S f A B (Fin.snoc v e)‖ := by
            apply Finset.sum_congr rfl
            intro e he
            exact hterm e
  have hm_le_nat : bv - A ≤ B - A := by
    dsimp [bv]
    omega
  have hm_le : ((bv - A : ℕ) : ℝ) ≤ ((B - A : ℕ) : ℝ) := by
    exact_mod_cast hm_le_nat
  have hm_nonneg : (0 : ℝ) ≤ ((bv - A : ℕ) : ℝ) := by positivity
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hH1
  have hfac_le : 2 * ((bv - A : ℕ) : ℝ) / (H : ℝ)
      ≤ 2 * ((B - A : ℕ) : ℝ) / (H : ℝ) := by
    gcongr
  have hinner_le : ((bv - A : ℕ) : ℝ) + 2 * Tactual
      ≤ ((B - A : ℕ) : ℝ) + 2 * Tbig := by
    have h2 : 2 * Tactual ≤ 2 * Tbig := by
      exact mul_le_mul_of_nonneg_left hT_le (by norm_num)
    linarith
  have hinner_nonneg : (0 : ℝ) ≤ ((bv - A : ℕ) : ℝ) + 2 * Tactual := by positivity
  have hfac_right_nonneg : (0 : ℝ) ≤ 2 * ((B - A : ℕ) : ℝ) / (H : ℝ) := by positivity
  have hRHS := mul_le_mul hfac_le hinner_le hinner_nonneg hfac_right_nonneg
  calc
    ‖S f A B v‖ ^ 2
        ≤ (2 * ((bv - A : ℕ) : ℝ) / (H : ℝ)) *
            (((bv - A : ℕ) : ℝ) + 2 * Tactual) := hW
    _ ≤ (2 * ((B - A : ℕ) : ℝ) / (H : ℝ)) *
            (((B - A : ℕ) : ℝ) + 2 * Tbig) := hRHS
    _ = (2 * ((B - A : ℕ) : ℝ) / (H : ℝ)) *
            (((B - A : ℕ) : ℝ) + 2 * ∑ e : Fin H, ‖S f A B (Fin.snoc v e)‖) := by
          rfl

private lemma sum_snoc {H : ℕ} (j : ℕ)
    (F : (Fin (j + 1) → Fin H) → ℝ) :
    ∑ w : Fin (j + 1) → Fin H, F w
      = ∑ v : Fin j → Fin H, ∑ e : Fin H,
          F (Fin.snoc (α := fun _ : Fin (j + 1) => Fin H) v e) := by
  let eEquiv := Fin.snocEquiv (fun _ : Fin (j + 1) => Fin H)
  calc
    ∑ w : Fin (j + 1) → Fin H, F w
        = ∑ p : Fin H × (Fin j → Fin H), F (eEquiv p) := by
          rw [← Equiv.sum_comp eEquiv F]
    _ = ∑ e : Fin H, ∑ v : Fin j → Fin H,
          F (Fin.snoc (α := fun _ : Fin (j + 1) => Fin H) v e) := by
          rw [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl
          intro e he
          apply Finset.sum_congr rfl
          intro v hv
          dsimp only [eEquiv]
          congr 1
    _ = ∑ v : Fin j → Fin H, ∑ e : Fin H,
          F (Fin.snoc (α := fun _ : Fin (j + 1) => Fin H) v e) := by
          rw [Finset.sum_comm]

private lemma W_nonneg (H : ℕ) (f : ℝ → ℝ) (A B j : ℕ) :
    0 ≤ W H f A B j := by
  unfold W Z
  apply div_nonneg
  · exact Finset.sum_nonneg (fun v _ => norm_nonneg _)
  · positivity


private lemma sqrt_quad (M H : ℝ) (hM : 0 ≤ M) (_hH : 0 < H) :
    Real.sqrt (2 * M ^ 2 / H) = Real.sqrt 2 * M / Real.sqrt H := by
  have h2M : Real.sqrt (2 * M ^ 2) = Real.sqrt 2 * M := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hM]
  rw [Real.sqrt_div (x := 2 * M ^ 2) (by positivity : (0 : ℝ) ≤ 2 * M ^ 2) H, h2M]

private lemma sqrt_four_mul (M W : ℝ) (hM : 0 ≤ M) (_hW : 0 ≤ W) :
    Real.sqrt (4 * M * W) = 2 * Real.sqrt M * Real.sqrt W := by
  have hMW : Real.sqrt (M * W) = Real.sqrt M * Real.sqrt W := Real.sqrt_mul hM W
  have h4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [show (4 : ℝ) * M * W = 4 * (M * W) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4) (M * W), h4, hMW]
  ring

private lemma W_recurrence {H : ℕ} (f : ℝ → ℝ) (A B j : ℕ)
    (hH1 : 1 ≤ H) (hMle : (j + 1) * H ≤ B - A) :
    W H f A B j ≤
      Real.sqrt 2 * ((B - A : ℕ) : ℝ) / Real.sqrt (H : ℝ)
        + 2 * Real.sqrt ((B - A : ℕ) : ℝ) * Real.sqrt (W H f A B (j + 1)) := by
  let M : ℝ := ((B - A : ℕ) : ℝ)
  have hHpos : (0 : ℝ) < (H : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hH1
  have hHne : (H : ℝ) ≠ 0 := ne_of_gt hHpos
  have h1le : 1 ≤ (j + 1) * H :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (Nat.succ_ne_zero j) (by omega))
  have hMpos_nat : 0 < B - A := lt_of_lt_of_le h1le hMle
  have hMpos : 0 < M := by
    dsimp [M]
    exact_mod_cast hMpos_nat
  have hMnonneg : 0 ≤ M := le_of_lt hMpos
  have hper : ∀ v : Fin j → Fin H,
      ‖S f A B v‖ ^ 2 ≤
        (2 * M / (H : ℝ)) *
          (M + 2 * ∑ e : Fin H,
            ‖S f A B (Fin.snoc (α := fun _ : Fin (j + 1) => Fin H) v e)‖) := by
    intro v
    have hsum := vecSum_succ_bound v
    have hvecM : vecSum v ≤ B - A := le_trans hsum hMle
    have hHle : H ≤ (B - vecSum v) - A := vec_H_le_sub hH1 v hMle
    have h := S_sq_le f A B hH1 v hvecM hHle
    simpa [M] using h
  have hSsum : ∑ v : Fin j → Fin H, ‖S f A B v‖ ^ 2 ≤
      (2 * M / (H : ℝ)) * (M * (H : ℝ) ^ j + 2 * Z H f A B (j + 1)) := by
    have h1 : ∑ v : Fin j → Fin H, ‖S f A B v‖ ^ 2 ≤
        ∑ v : Fin j → Fin H,
          (2 * M / (H : ℝ)) *
            (M + 2 * ∑ e : Fin H,
              ‖S f A B (Fin.snoc (α := fun _ : Fin (j + 1) => Fin H) v e)‖) :=
      Finset.sum_le_sum (fun v _ => hper v)
    have hsum_eq :
        ∑ v : Fin j → Fin H,
          (M + 2 * ∑ e : Fin H,
            ‖S f A B (Fin.snoc (α := fun _ : Fin (j + 1) => Fin H) v e)‖)
          = M * (H : ℝ) ^ j + 2 * Z H f A B (j + 1) := by
      calc
        ∑ v : Fin j → Fin H,
            (M + 2 * ∑ e : Fin H,
              ‖S f A B (Fin.snoc (α := fun _ : Fin (j + 1) => Fin H) v e)‖)
            = ∑ v : Fin j → Fin H, M + ∑ v : Fin j → Fin H,
                2 * ∑ e : Fin H,
                  ‖S f A B (Fin.snoc (α := fun _ : Fin (j + 1) => Fin H) v e)‖ := by
              rw [Finset.sum_add_distrib]
        _ = M * (H : ℝ) ^ j + 2 * Z H f A B (j + 1) := by
              have hcard : ((Fintype.card (Fin j → Fin H)) : ℝ) = (H : ℝ) ^ j := by
                simp [Fintype.card_fun]
              have hsumM : ∑ v : Fin j → Fin H, M = M * (H : ℝ) ^ j := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
                ring
              have hsumT : ∑ v : Fin j → Fin H,
                  ∑ e : Fin H,
                    ‖S f A B (Fin.snoc (α := fun _ : Fin (j + 1) => Fin H) v e)‖
                  = Z H f A B (j + 1) := by
                dsimp [Z]
                exact (sum_snoc j (fun w : Fin (j + 1) → Fin H => ‖S f A B w‖)).symm
              have hsum2 : ∑ v : Fin j → Fin H,
                  2 * ∑ e : Fin H,
                    ‖S f A B (Fin.snoc (α := fun _ : Fin (j + 1) => Fin H) v e)‖
                  = 2 * Z H f A B (j + 1) := by
                rw [← Finset.mul_sum, hsumT]
              rw [hsumM, hsum2]
    calc
      ∑ v : Fin j → Fin H, ‖S f A B v‖ ^ 2
          ≤ ∑ v : Fin j → Fin H,
              (2 * M / (H : ℝ)) *
                (M + 2 * ∑ e : Fin H,
                  ‖S f A B (Fin.snoc (α := fun _ : Fin (j + 1) => Fin H) v e)‖) := h1
      _ = (2 * M / (H : ℝ)) * ∑ v : Fin j → Fin H,
              (M + 2 * ∑ e : Fin H,
                ‖S f A B (Fin.snoc (α := fun _ : Fin (j + 1) => Fin H) v e)‖) := by
            rw [Finset.mul_sum]
      _ = (2 * M / (H : ℝ)) * (M * (H : ℝ) ^ j + 2 * Z H f A B (j + 1)) := by
            rw [hsum_eq]
  have hCS : (Z H f A B j) ^ 2 ≤
      (H : ℝ) ^ j * ∑ v : Fin j → Fin H, ‖S f A B v‖ ^ 2 := by
    dsimp [Z]
    have hq := sq_sum_le_card_mul_sum_sq
      (s := (Finset.univ : Finset (Fin j → Fin H)))
      (f := fun v : Fin j → Fin H => ‖S f A B v‖)
    simpa [Finset.card_univ, Fintype.card_fun] using hq
  have hZsq : (Z H f A B j) ^ 2 ≤
      (H : ℝ) ^ j * ((2 * M / (H : ℝ)) *
        (M * (H : ℝ) ^ j + 2 * Z H f A B (j + 1))) := by
    exact le_trans hCS (mul_le_mul_of_nonneg_left hSsum (by positivity))
  have hWsq : W H f A B j ^ 2 ≤
      2 * M ^ 2 / (H : ℝ) + 4 * M * W H f A B (j + 1) := by
    let p : ℝ := (H : ℝ) ^ j
    have hp_pos : 0 < p := by dsimp [p]; positivity
    have hp_ne : p ≠ 0 := ne_of_gt hp_pos
    have hWj : W H f A B j = Z H f A B j / p := rfl
    have hWj1 : W H f A B (j + 1) = Z H f A B (j + 1) / (p * (H : ℝ)) := by
      dsimp [W, p]
      rw [pow_succ]
    rw [hWj, hWj1]
    have hZsq' : (Z H f A B j) ^ 2 ≤
        p * ((2 * M / (H : ℝ)) * (M * p + 2 * Z H f A B (j + 1))) := by
      simpa [p] using hZsq
    have hdiv : (Z H f A B j / p) ^ 2 ≤
        (p * ((2 * M / (H : ℝ)) * (M * p + 2 * Z H f A B (j + 1)))) / p ^ 2 := by
      rw [div_pow]
      exact div_le_div_of_nonneg_right hZsq' (by positivity)
    have hsimp : (p * ((2 * M / (H : ℝ)) * (M * p + 2 * Z H f A B (j + 1)))) / p ^ 2
        = 2 * M ^ 2 / (H : ℝ) + 4 * M * (Z H f A B (j + 1) / (p * (H : ℝ))) := by
      field_simp [hp_ne, hHne]
      ring
    calc
      (Z H f A B j / p) ^ 2
          ≤ (p * ((2 * M / (H : ℝ)) * (M * p + 2 * Z H f A B (j + 1)))) / p ^ 2 := hdiv
      _ = 2 * M ^ 2 / (H : ℝ) + 4 * M * (Z H f A B (j + 1) / (p * (H : ℝ))) := hsimp
  have hWj_nonneg : 0 ≤ W H f A B j := W_nonneg H f A B j
  have hWj1_nonneg : 0 ≤ W H f A B (j + 1) := W_nonneg H f A B (j + 1)
  have ha_nonneg : 0 ≤ 2 * M ^ 2 / (H : ℝ) := by positivity
  have hb_nonneg : 0 ≤ 4 * M * W H f A B (j + 1) := by positivity
  have hsqrt1 : W H f A B j ≤
      Real.sqrt (2 * M ^ 2 / (H : ℝ) + 4 * M * W H f A B (j + 1)) := by
    rw [← Real.sqrt_sq hWj_nonneg]
    exact Real.sqrt_le_sqrt hWsq
  have hsqrt2 := sqrt_add_le ha_nonneg hb_nonneg (a := 2 * M ^ 2 / (H : ℝ))
    (b := 4 * M * W H f A B (j + 1))
  have hsqrt_a := sqrt_quad M (H : ℝ) hMnonneg hHpos
  have hsqrt_b := sqrt_four_mul M (W H f A B (j + 1)) hMnonneg hWj1_nonneg
  calc
    W H f A B j
        ≤ Real.sqrt (2 * M ^ 2 / (H : ℝ) + 4 * M * W H f A B (j + 1)) := hsqrt1
    _ ≤ Real.sqrt (2 * M ^ 2 / (H : ℝ)) + Real.sqrt (4 * M * W H f A B (j + 1)) := hsqrt2
    _ = Real.sqrt 2 * M / Real.sqrt (H : ℝ)
          + 2 * Real.sqrt M * Real.sqrt (W H f A B (j + 1)) := by
          rw [hsqrt_a, hsqrt_b]
    _ = Real.sqrt 2 * ((B - A : ℕ) : ℝ) / Real.sqrt (H : ℝ)
          + 2 * Real.sqrt ((B - A : ℕ) : ℝ) * Real.sqrt (W H f A B (j + 1)) := by
          dsimp [M]


private lemma shiftProd_cons (a : ℕ) (hs : List ℕ) :
    shiftProd (a :: hs) = (a : ℝ) * shiftProd hs := by
  simp [shiftProd]

private lemma shiftProd_pos {hs : List ℕ} (hpos : ∀ h ∈ hs, 1 ≤ h) : 0 < shiftProd hs := by
  induction hs with
  | nil => simp [shiftProd]
  | cons a hs ih =>
      rw [shiftProd_cons]
      have ha : (0 : ℝ) < (a : ℝ) := by
        have : 0 < a := lt_of_lt_of_le Nat.zero_lt_one (hpos a (by simp))
        exact_mod_cast this
      have hhs : 0 < shiftProd hs := ih (fun h hh => hpos h (by simp [hh]))
      exact mul_pos ha hhs

private lemma KLPhase_mono_right {g : ℝ → ℝ} {A B C : ℕ} {ρ : ℝ}
    (h : KLPhase g A B ρ) (hCB : C ≤ B) :
    KLPhase g A C ρ := by
  rcases h with ⟨hρ, hCD, hmono, hlow, hup⟩
  have hsub : Set.Icc (A : ℝ) (C : ℝ) ⊆ Set.Icc (A : ℝ) (B : ℝ) := by
    intro x hx
    exact ⟨hx.1, le_trans hx.2 (by exact_mod_cast hCB)⟩
  refine ⟨hρ, hCD.mono hsub, ?_, ?_, ?_⟩
  · rcases hmono with hm | ha
    · exact Or.inl (hm.mono hsub)
    · exact Or.inr (ha.mono hsub)
  · intro x hx
    exact hlow x (hsub hx)
  · intro x hx
    exact hup x (hsub hx)

private lemma one_div_succ_le_log_ratio {m : ℕ} (hm : 1 ≤ m) :
    (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by
    have h : 0 < m + 1 := Nat.succ_pos m
    exact_mod_cast h
  let x : ℝ := (m : ℝ) / ((m + 1 : ℕ) : ℝ)
  have hxpos : 0 < x := by dsimp [x]; positivity
  have hlog := Real.log_le_sub_one_of_pos hxpos
  have hx_sub : x - 1 = -((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
    dsimp [x]
    field_simp [ne_of_gt hm1pos]
  have hlogx : Real.log x = -Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) := by
    have hinv : (((m + 1 : ℕ) : ℝ) / (m : ℝ)) = x⁻¹ := by
      dsimp [x]
      field_simp [ne_of_gt hmpos, ne_of_gt hm1pos]
    rw [hinv, Real.log_inv]
    ring
  rw [hlogx, hx_sub] at hlog
  linarith

private lemma sum_range_one_div_le_log {H : ℕ} (hH : 1 ≤ H) :
    ∑ k ∈ Finset.range H, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ 1 + Real.log (H : ℝ) := by
  induction H, hH using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
      have hsum : ∑ k ∈ Finset.range (m + 1), (1 : ℝ) / ((k + 1 : ℕ) : ℝ)
          = (∑ k ∈ Finset.range m, (1 : ℝ) / ((k + 1 : ℕ) : ℝ))
              + (1 : ℝ) / ((m + 1 : ℕ) : ℝ) := by
        rw [Finset.sum_range_succ]
      have hstep := one_div_succ_le_log_ratio hm
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hlog_ratio : Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ))
          = Real.log (((m + 1 : ℕ) : ℝ)) - Real.log (m : ℝ) := by
        rw [Real.log_div (by positivity) (ne_of_gt hmpos)]
      calc
        ∑ k ∈ Finset.range (m + 1), (1 : ℝ) / ((k + 1 : ℕ) : ℝ)
            = (∑ k ∈ Finset.range m, (1 : ℝ) / ((k + 1 : ℕ) : ℝ))
                + (1 : ℝ) / ((m + 1 : ℕ) : ℝ) := hsum
        _ ≤ (1 + Real.log (m : ℝ))
              + (Real.log (((m + 1 : ℕ) : ℝ)) - Real.log (m : ℝ)) := by
            rw [← hlog_ratio]
            exact add_le_add ih hstep
        _ = 1 + Real.log (((m + 1 : ℕ) : ℝ)) := by ring

private lemma harmonic_le_log_add_two {H : ℕ} (hH : 1 ≤ H) :
    ∑ e : Fin H, (1 : ℝ) / ((e.val + 1 : ℕ) : ℝ) ≤ 2 + Real.log (H : ℝ) := by
  have h1 : ∑ e : Fin H, (1 : ℝ) / ((e.val + 1 : ℕ) : ℝ)
      = ∑ k ∈ Finset.range H, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
    simpa using (Fin.sum_univ_eq_sum_range
      (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) H)
  rw [h1]
  have h := sum_range_one_div_le_log hH
  linarith

private lemma W_base_le {H : ℕ} (f : ℝ → ℝ) (A B r : ℕ)
    (hH1 : 1 ≤ H) (hr1 : 1 ≤ r)
    (hMle : r * H ≤ B - A)
    (ρ : ℝ) (hρ : 0 < ρ)
    (hKL : ∀ hs : List ℕ, hs.length = r → (∀ h ∈ hs, 1 ≤ h ∧ h ≤ H) →
      KLPhase (iterDelta hs f) A B (shiftProd hs * ρ)) :
    W H f A B r ≤ (16 / ρ) * ((2 + Real.log (H : ℝ)) / (H : ℝ)) ^ r := by
  have hHpos : (0 : ℝ) < (H : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hH1
  have h1le : 1 ≤ r * H :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hMpos_nat : 0 < B - A := lt_of_lt_of_le h1le hMle
  have hAB : A ≤ B := le_of_lt (Nat.lt_of_sub_pos hMpos_nat)
  have hMle' : r * H + A ≤ B := (Nat.le_sub_iff_add_le hAB).mp hMle
  have hper : ∀ v : Fin r → Fin H,
      ‖S f A B v‖ ≤
        (16 / ρ) * ∏ i : Fin r, (1 / (((v i).val + 1 : ℕ) : ℝ)) := by
    intro v
    have hKLv : KLPhase (iterDelta (vecList v) f) A B (shiftProd (vecList v) * ρ) :=
      hKL (vecList v) (vecList_length v) (fun h hh => vecList_mem v hh)
    have hvecM : vecSum v ≤ B - A := le_trans (vecSum_le v) hMle
    have hvecB : vecSum v ≤ B := le_trans hvecM (Nat.sub_le B A)
    have hA_le_C : A ≤ B - vecSum v := by
      apply (Nat.le_sub_iff_add_le hvecB).mpr
      calc
        A + vecSum v ≤ A + r * H := Nat.add_le_add_left (vecSum_le v) A
        _ = r * H + A := Nat.add_comm _ _
        _ ≤ B := hMle'
    have hKL_C := KLPhase_mono_right hKLv (Nat.sub_le B (vecSum v))
    have hkv := kusmin_landau (iterDelta (vecList v) f) A (B - vecSum v)
      (shiftProd (vecList v) * ρ) hKL_C
    refine le_trans hkv ?_
    rw [shiftProd_vecList]
    have hprodpos : 0 < ∏ i : Fin r, (((v i).val + 1 : ℕ) : ℝ) := by
      apply Finset.prod_pos
      intro i hi
      positivity
    have hrecip : (∏ i : Fin r, (1 / (((v i).val + 1 : ℕ) : ℝ)))
        = (∏ i : Fin r, (((v i).val + 1 : ℕ) : ℝ))⁻¹ := by
      rw [show (∏ i : Fin r, (1 / (((v i).val + 1 : ℕ) : ℝ)))
            = ∏ i : Fin r, ((((v i).val + 1 : ℕ) : ℝ)⁻¹) by
            apply Finset.prod_congr rfl
            intro i hi
            rw [one_div]]
      rw [Finset.prod_inv_distrib]
    rw [hrecip]
    have hPne : (∏ i : Fin r, (((v i).val + 1 : ℕ) : ℝ)) ≠ 0 := ne_of_gt hprodpos
    have heq : 16 / ((∏ i : Fin r, (((v i).val + 1 : ℕ) : ℝ)) * ρ)
        = (16 / ρ) * (∏ i : Fin r, (((v i).val + 1 : ℕ) : ℝ))⁻¹ := by
      field_simp [ne_of_gt hρ, hPne]
      ring
    exact le_of_eq heq
  have hsum_le : Z H f A B r ≤
      (16 / ρ) * (∑ e : Fin H, (1 : ℝ) / ((e.val + 1 : ℕ) : ℝ)) ^ r := by
    have h1 : Z H f A B r ≤
        ∑ v : Fin r → Fin H,
          (16 / ρ) * ∏ i : Fin r, (1 / (((v i).val + 1 : ℕ) : ℝ)) := by
      dsimp [Z]
      exact Finset.sum_le_sum (fun v _ => hper v)
    refine le_trans h1 ?_
    rw [← Finset.mul_sum]
    rw [Fintype.sum_pow (fun e : Fin H => (1 : ℝ) / ((e.val + 1 : ℕ) : ℝ)) r]
  have hharm := harmonic_le_log_add_two hH1
  have hsum_nonneg : 0 ≤ ∑ e : Fin H, (1 : ℝ) / ((e.val + 1 : ℕ) : ℝ) := by
    apply Finset.sum_nonneg
    intro e he
    positivity
  have hpow_le : (∑ e : Fin H, (1 : ℝ) / ((e.val + 1 : ℕ) : ℝ)) ^ r
      ≤ (2 + Real.log (H : ℝ)) ^ r := by
    exact pow_le_pow_left₀ hsum_nonneg hharm r
  have hZle : Z H f A B r ≤ (16 / ρ) * (2 + Real.log (H : ℝ)) ^ r := by
    have hcoef : 0 ≤ (16 / ρ) := by positivity
    exact le_trans hsum_le (mul_le_mul_of_nonneg_left hpow_le hcoef)
  have hpowH : 0 < (H : ℝ) ^ r := by positivity
  unfold W
  have hdiv := div_le_div_of_nonneg_right hZle (le_of_lt hpowH)
  calc
    Z H f A B r / (H : ℝ) ^ r
        ≤ ((16 / ρ) * (2 + Real.log (H : ℝ)) ^ r) / (H : ℝ) ^ r := hdiv
    _ = (16 / ρ) * ((2 + Real.log (H : ℝ)) / (H : ℝ)) ^ r := by
          rw [div_pow]
          ring


private def q (n : ℕ) : ℝ := ((1 : ℝ) / 2) ^ n

private lemma q_zero : q 0 = 1 := by simp [q]

private lemma q_pos (n : ℕ) : 0 < q n := by
  unfold q
  positivity

private lemma q_nonneg (n : ℕ) : 0 ≤ q n := le_of_lt (q_pos n)

private lemma q_le_one (n : ℕ) : q n ≤ 1 := by
  unfold q
  exact pow_le_one₀ (by norm_num) (by norm_num)

private lemma q_succ (n : ℕ) : q (n + 1) = q n / 2 := by
  unfold q
  rw [pow_succ]
  ring

private lemma q_anti {m n : ℕ} (h : m ≤ n) : q n ≤ q m := by
  unfold q
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h

private lemma q_eq_inv_pow (n : ℕ) : q n = (1 : ℝ) / (2 : ℝ) ^ n := by
  unfold q
  rw [div_pow]
  simp

private lemma rpow_add_le_add_rpow {u v p : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (u + v) ^ p ≤ u ^ p + v ^ p := by
  rcases hp0.eq_or_lt with hpzero | hppos
  · subst hpzero
    simp [Real.rpow_zero]
  · by_cases hsum0 : u + v = 0
    · have hu0 : u = 0 := le_antisymm (by linarith) hu
      have hv0 : v = 0 := le_antisymm (by linarith) hv
      subst hu0
      subst hv0
      simp [Real.zero_rpow (ne_of_gt hppos)]
    · have hspos : 0 < u + v := lt_of_le_of_ne (add_nonneg hu hv) (Ne.symm hsum0)
      set s : ℝ := u + v
      set t : ℝ := u / s
      have ht0 : 0 ≤ t := by
        apply div_nonneg hu (le_of_lt hspos)
      have ht1 : t ≤ 1 := by
        change u / s ≤ 1
        rw [div_le_one hspos]
        have hsval : s = u + v := rfl
        rw [hsval]
        linarith
      have h1t0 : 0 ≤ 1 - t := by linarith
      have h1t1 : 1 - t ≤ 1 := by linarith
      have htpow : t ≤ t ^ p := by
        rcases eq_or_lt_of_le ht0 with h0 | hpos
        · rw [← h0]
          simp [Real.zero_rpow (ne_of_gt hppos)]
        · have := Real.rpow_le_rpow_of_exponent_ge hpos ht1 hp1
          simpa using this
      have h1tpow : 1 - t ≤ (1 - t) ^ p := by
        rcases eq_or_lt_of_le h1t0 with h0 | hpos
        · rw [← h0]
          simp [Real.zero_rpow (ne_of_gt hppos)]
        · have := Real.rpow_le_rpow_of_exponent_ge hpos h1t1 hp1
          simpa using this
      have hu_eq : u = s * t := by
        dsimp [s, t]
        field_simp [ne_of_gt hspos]
      have hv_eq : v = s * (1 - t) := by
        dsimp [s, t]
        field_simp [ne_of_gt hspos]
      have hspow_nonneg : 0 ≤ s ^ p := Real.rpow_nonneg (le_of_lt hspos) p
      have hstep1 : s ^ p * t ≤ s ^ p * t ^ p :=
        mul_le_mul_of_nonneg_left htpow hspow_nonneg
      have hstep2 : s ^ p * (1 - t) ≤ s ^ p * (1 - t) ^ p :=
        mul_le_mul_of_nonneg_left h1tpow hspow_nonneg
      calc
        (u + v) ^ p = s ^ p := by rfl
        _ = s ^ p * (t + (1 - t)) := by ring
        _ = s ^ p * t + s ^ p * (1 - t) := by ring
        _ ≤ s ^ p * t ^ p + s ^ p * (1 - t) ^ p := by linarith
        _ = (s * t) ^ p + (s * (1 - t)) ^ p := by
              rw [Real.mul_rpow (le_of_lt hspos) ht0,
                  Real.mul_rpow (le_of_lt hspos) h1t0]
        _ = u ^ p + v ^ p := by rw [← hu_eq, ← hv_eq]

private lemma sqrt_rpow {x p : ℝ} (hx : 0 ≤ x) :
    (Real.sqrt x) ^ p = x ^ (p / 2) := by
  rw [Real.sqrt_eq_rpow]
  rw [← Real.rpow_mul hx]
  congr 1
  ring

private lemma unroll {Wfun : ℕ → ℝ} {A0 B0 : ℝ} {r : ℕ}
    (hA0 : 0 ≤ A0) (hB0 : 0 < B0)
    (hWnonneg : ∀ k ≤ r, 0 ≤ Wfun k)
    (hrec : ∀ j < r, Wfun j ≤ A0 + B0 * Real.sqrt (Wfun (j + 1))) :
    ∀ n j : ℕ, j + n ≤ r →
      Wfun j ≤
        (∑ l ∈ Finset.range n, A0 ^ (q l) * B0 ^ (2 * (1 - q l)))
          + B0 ^ (2 * (1 - q n)) * (Wfun (j + n)) ^ (q n) := by
  intro n
  induction n with
  | zero =>
      intro j hj
      simp [q_zero, Real.rpow_zero, Real.rpow_one]
  | succ n ih =>
      intro j hj
      have hjn_le : j + n ≤ r := by omega
      have hjn_lt : j + n < r := by omega
      have hjn_nonneg : 0 ≤ Wfun (j + n) := hWnonneg (j + n) hjn_le
      have hnext_nonneg : 0 ≤ Wfun (j + n + 1) := hWnonneg (j + n + 1) (by omega)
      have hWstep := hrec (j + n) hjn_lt
      have hU_nonneg : 0 ≤ A0 + B0 * Real.sqrt (Wfun (j + n + 1)) := by
        exact add_nonneg hA0 (mul_nonneg (le_of_lt hB0) (Real.sqrt_nonneg _))
      have hpow_le :
          (Wfun (j + n)) ^ (q n) ≤
            (A0 + B0 * Real.sqrt (Wfun (j + n + 1))) ^ (q n) :=
        Real.rpow_le_rpow hjn_nonneg hWstep (q_nonneg n)
      have hsub := rpow_add_le_add_rpow hA0
        (mul_nonneg (le_of_lt hB0) (Real.sqrt_nonneg (Wfun (j + n + 1))))
        (q_nonneg n) (q_le_one n)
      have hmulrp : (B0 * Real.sqrt (Wfun (j + n + 1))) ^ (q n)
          = B0 ^ (q n) * (Wfun (j + n + 1)) ^ (q (n + 1)) := by
        rw [Real.mul_rpow (le_of_lt hB0) (Real.sqrt_nonneg _)]
        congr 1
        rw [sqrt_rpow hnext_nonneg, q_succ]
      have hWn_bound :
          (Wfun (j + n)) ^ (q n) ≤
            A0 ^ (q n) + B0 ^ (q n) * (Wfun (j + n + 1)) ^ (q (n + 1)) := by
        calc
          (Wfun (j + n)) ^ (q n)
              ≤ (A0 + B0 * Real.sqrt (Wfun (j + n + 1))) ^ (q n) := hpow_le
          _ ≤ A0 ^ (q n) + (B0 * Real.sqrt (Wfun (j + n + 1))) ^ (q n) := hsub
          _ = A0 ^ (q n) + B0 ^ (q n) * (Wfun (j + n + 1)) ^ (q (n + 1)) := by
                rw [hmulrp]
      have hBpow_nonneg : 0 ≤ B0 ^ (2 * (1 - q n)) := Real.rpow_nonneg (le_of_lt hB0) _
      have hmul := mul_le_mul_of_nonneg_left hWn_bound hBpow_nonneg
      have hBcombine : B0 ^ (2 * (1 - q n)) * B0 ^ (q n)
          = B0 ^ (2 * (1 - q (n + 1))) := by
        rw [← Real.rpow_add hB0]
        congr 1
        rw [q_succ]
        ring
      have hmul' : B0 ^ (2 * (1 - q n)) * (Wfun (j + n)) ^ (q n) ≤
          A0 ^ (q n) * B0 ^ (2 * (1 - q n))
            + B0 ^ (2 * (1 - q (n + 1))) * (Wfun (j + n + 1)) ^ (q (n + 1)) := by
        calc
          B0 ^ (2 * (1 - q n)) * (Wfun (j + n)) ^ (q n)
              ≤ B0 ^ (2 * (1 - q n)) *
                  (A0 ^ (q n) + B0 ^ (q n) * (Wfun (j + n + 1)) ^ (q (n + 1))) := hmul
          _ = B0 ^ (2 * (1 - q n)) * A0 ^ (q n)
                + B0 ^ (2 * (1 - q n)) *
                    (B0 ^ (q n) * (Wfun (j + n + 1)) ^ (q (n + 1))) := by
                rw [mul_add]
          _ = A0 ^ (q n) * B0 ^ (2 * (1 - q n))
                + (B0 ^ (2 * (1 - q n)) * B0 ^ (q n)) *
                    (Wfun (j + n + 1)) ^ (q (n + 1)) := by
                rw [mul_comm (B0 ^ (2 * (1 - q n))) (A0 ^ (q n)), mul_assoc]
          _ = A0 ^ (q n) * B0 ^ (2 * (1 - q n))
                + B0 ^ (2 * (1 - q (n + 1))) * (Wfun (j + n + 1)) ^ (q (n + 1)) := by
                rw [hBcombine]
      have hprev := ih j hjn_le
      calc
        Wfun j
            ≤ (∑ l ∈ Finset.range n, A0 ^ (q l) * B0 ^ (2 * (1 - q l)))
                + B0 ^ (2 * (1 - q n)) * (Wfun (j + n)) ^ (q n) := hprev
        _ ≤ (∑ l ∈ Finset.range n, A0 ^ (q l) * B0 ^ (2 * (1 - q l)))
                + (A0 ^ (q n) * B0 ^ (2 * (1 - q n))
                    + B0 ^ (2 * (1 - q (n + 1))) * (Wfun (j + n + 1)) ^ (q (n + 1))) := by
              linarith [hmul']
        _ = (∑ l ∈ Finset.range (n + 1), A0 ^ (q l) * B0 ^ (2 * (1 - q l)))
                + B0 ^ (2 * (1 - q (n + 1))) * (Wfun (j + (n + 1))) ^ (q (n + 1)) := by
              rw [Finset.sum_range_succ]
              simp only [Nat.add_assoc, add_assoc]


private lemma W_zero_eq {H : ℕ} (f : ℝ → ℝ) (A B : ℕ) :
    W H f A B 0 = ‖∑ n ∈ Finset.Ioc A B, expPhase (f n)‖ := by
  unfold W Z
  simp only [pow_zero, div_one]
  let v0 : Fin 0 → Fin H := fun i => Fin.elim0 i
  have hunique : ∀ v : Fin 0 → Fin H, v = v0 := by
    intro v
    funext i
    exact Fin.elim0 i
  rw [Finset.sum_eq_single v0]
  · have hS0 : S f A B v0 = ∑ n ∈ Finset.Ioc A B, expPhase (f n) := by
      unfold S
      have hvsum : vecSum v0 = 0 := by simp [vecSum, vecList]
      have hiter : iterDelta (vecList v0) f = f := by simp [vecList, iterDelta]
      simp [hvsum, hiter]
    rw [hS0]
  · intro v hv hvne
    exact absurd (hunique v) hvne
  · intro hnot
    exact absurd (Finset.mem_univ v0) hnot

private lemma first_term_single_bound {M Hr : ℝ} (hM : 0 < M) (hH1 : 1 ≤ Hr)
    {r l : ℕ} (hl : l < r) :
    (Real.sqrt 2 * M / Real.sqrt Hr) ^ (q l) *
      (2 * Real.sqrt M) ^ (2 * (1 - q l))
      ≤ 4 * M * (2 / Real.sqrt Hr) ^ (q (r - 1)) := by
  have hHpos : 0 < Hr := by linarith
  have hsqrtHpos : 0 < Real.sqrt Hr := Real.sqrt_pos.mpr hHpos
  have hMnonneg : 0 ≤ M := le_of_lt hM
  have hB0nonneg : 0 ≤ 2 * Real.sqrt M := by positivity
  have hDpos : 0 < 4 * M := by positivity
  have hDnonneg : 0 ≤ 4 * M := le_of_lt hDpos
  have hB0sq : (2 * Real.sqrt M) ^ (2 : ℝ) = 4 * M := by
    rw [Real.rpow_two, mul_pow, Real.sq_sqrt hMnonneg]
    norm_num
  let b : ℝ := Real.sqrt 2 / (4 * Real.sqrt Hr)
  have hb_nonneg : 0 ≤ b := by
    dsimp [b]
    positivity
  have hb_pos : 0 < b := by
    dsimp [b]
    have hsqrt2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    positivity
  have hA0_eq : Real.sqrt 2 * M / Real.sqrt Hr = b * (4 * M) := by
    dsimp [b]
    field_simp [ne_of_gt hsqrtHpos]
    ring
  have hterm_eq :
      (Real.sqrt 2 * M / Real.sqrt Hr) ^ (q l) *
        (2 * Real.sqrt M) ^ (2 * (1 - q l))
        = 4 * M * b ^ (q l) := by
    rw [hA0_eq]
    rw [Real.rpow_mul hB0nonneg (2 : ℝ) (1 - q l), hB0sq]
    calc
      (b * (4 * M)) ^ (q l) * (4 * M) ^ (1 - q l)
          = (b ^ (q l) * (4 * M) ^ (q l)) * (4 * M) ^ (1 - q l) := by
              rw [Real.mul_rpow hb_nonneg hDnonneg]
      _ = b ^ (q l) * ((4 * M) ^ (q l) * (4 * M) ^ (1 - q l)) := by ring
      _ = b ^ (q l) * ((4 * M) ^ (q l + (1 - q l))) := by
              rw [← Real.rpow_add hDpos (q l) (1 - q l)]
      _ = b ^ (q l) * (4 * M) := by
              have h1 : q l + (1 - q l) = 1 := by ring
              rw [h1, Real.rpow_one]
      _ = 4 * M * b ^ (q l) := by ring
  have hsqrt2_le_two : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have hsqrtH_ge_one : 1 ≤ Real.sqrt Hr := by
    have h : Real.sqrt 1 ≤ Real.sqrt Hr := Real.sqrt_le_sqrt hH1
    simpa using h
  have hb_le_one : b ≤ 1 := by
    dsimp [b]
    have hden : 0 < 4 * Real.sqrt Hr := by positivity
    rw [div_le_one hden]
    linarith
  have hb_le_base : b ≤ 2 / Real.sqrt Hr := by
    dsimp [b]
    have hden : 0 < 4 * Real.sqrt Hr := by positivity
    rw [div_le_iff₀ hden]
    have hmul : (2 / Real.sqrt Hr) * (4 * Real.sqrt Hr) = 8 := by
      field_simp [ne_of_gt hsqrtHpos]
      ring
    rw [hmul]
    linarith
  have hql_ge : q (r - 1) ≤ q l := by
    apply q_anti
    omega
  have hpow_b : b ^ (q l) ≤ b ^ (q (r - 1)) :=
    Real.rpow_le_rpow_of_exponent_ge hb_pos hb_le_one hql_ge
  have hpow_base : b ^ (q (r - 1)) ≤ (2 / Real.sqrt Hr) ^ (q (r - 1)) :=
    Real.rpow_le_rpow hb_nonneg hb_le_base (q_nonneg _)
  calc
    (Real.sqrt 2 * M / Real.sqrt Hr) ^ (q l) *
        (2 * Real.sqrt M) ^ (2 * (1 - q l))
        = 4 * M * b ^ (q l) := hterm_eq
    _ ≤ 4 * M * b ^ (q (r - 1)) :=
        mul_le_mul_of_nonneg_left hpow_b (by positivity)
    _ ≤ 4 * M * (2 / Real.sqrt Hr) ^ (q (r - 1)) :=
        mul_le_mul_of_nonneg_left hpow_base (by positivity)

private lemma first_sum_bound {M Hr : ℝ} (hM : 0 < M) (hH1 : 1 ≤ Hr) (r : ℕ) :
    (∑ l ∈ Finset.range r,
      (Real.sqrt 2 * M / Real.sqrt Hr) ^ (q l) *
        (2 * Real.sqrt M) ^ (2 * (1 - q l)))
      ≤ 8 * (r : ℝ) * M * (2 / Real.sqrt Hr) ^ (q (r - 1)) := by
  have hHpos : 0 < Hr := by linarith
  have hsqrtHpos : 0 < Real.sqrt Hr := Real.sqrt_pos.mpr hHpos
  have hbasepos : 0 < 2 / Real.sqrt Hr := by positivity
  have hBnonneg : 0 ≤ (2 / Real.sqrt Hr) ^ (q (r - 1)) :=
    Real.rpow_nonneg (le_of_lt hbasepos) _
  calc
    (∑ l ∈ Finset.range r,
        (Real.sqrt 2 * M / Real.sqrt Hr) ^ (q l) *
          (2 * Real.sqrt M) ^ (2 * (1 - q l)))
        ≤ ∑ _l ∈ Finset.range r, 4 * M * (2 / Real.sqrt Hr) ^ (q (r - 1)) := by
          apply Finset.sum_le_sum
          intro l hl
          exact first_term_single_bound hM hH1 (Finset.mem_range.mp hl)
    _ = (r : ℝ) * (4 * M * (2 / Real.sqrt Hr) ^ (q (r - 1))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = 4 * (r : ℝ) * M * (2 / Real.sqrt Hr) ^ (q (r - 1)) := by ring
    _ ≤ 8 * (r : ℝ) * M * (2 / Real.sqrt Hr) ^ (q (r - 1)) := by
          have hnonneg : 0 ≤ 4 * (r : ℝ) * M * (2 / Real.sqrt Hr) ^ (q (r - 1)) := by
            positivity
          linarith

private lemma second_term_bound {M R W : ℝ} (hM : 0 < M) (_hR : 0 ≤ R)
    (hW0 : 0 ≤ W) (hWR : W ≤ R) (r : ℕ) :
    (2 * Real.sqrt M) ^ (2 * (1 - q r)) * W ^ (q r)
      ≤ (4 * M) ^ (1 - q r) * R ^ (q r) := by
  have hMnonneg : 0 ≤ M := le_of_lt hM
  have hB0nonneg : 0 ≤ 2 * Real.sqrt M := by positivity
  have hB0sq : (2 * Real.sqrt M) ^ (2 : ℝ) = 4 * M := by
    rw [Real.rpow_two, mul_pow, Real.sq_sqrt hMnonneg]
    norm_num
  have hBpow : (2 * Real.sqrt M) ^ (2 * (1 - q r)) = (4 * M) ^ (1 - q r) := by
    rw [Real.rpow_mul hB0nonneg (2 : ℝ) (1 - q r), hB0sq]
  rw [hBpow]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hW0 hWR (q_nonneg r))
    (Real.rpow_nonneg (by positivity : 0 ≤ 4 * M) _)


/-- Iterated Weyl differencing bound: if every `r`-fold difference of `f`
satisfies the Kusmin–Landau hypotheses on `[A,B]` with lower bound
`(∏ h) * ρ`, then the exponential sum is bounded by the displayed two-term
expression. -/
def IteratedWeylStatement : Prop :=
  ∀ (f : ℝ → ℝ) (A B r H : ℕ), 1 ≤ r → 1 ≤ H →
    (r : ℕ) * H ≤ (B - A) / 2 →
    ∀ (ρ : ℝ), 0 < ρ →
    (∀ hs : List ℕ, hs.length = r → (∀ h ∈ hs, 1 ≤ h ∧ h ≤ H) →
      KLPhase (iterDelta hs f) A B (shiftProd hs * ρ)) →
    ‖∑ n ∈ Finset.Ioc A B, expPhase (f n)‖ ≤
      (8 * (r : ℝ) * ((B - A : ℕ) : ℝ) *
          (2 / Real.sqrt (H : ℝ)) ^ ((1 : ℝ) / (2 : ℝ) ^ (r - 1)))
      + (2 * (4 * ((B - A : ℕ) : ℝ)) ^ ((1 : ℝ) - 1 / (2 : ℝ) ^ r)) *
          (((16 / ρ) * ((2 + Real.log (H : ℝ)) / (H : ℝ)) ^ r) ^ ((1 : ℝ) / (2 : ℝ) ^ r))

theorem iterated_weyl_bound : IteratedWeylStatement := by
  intro f A B r H hr1 hH1 hrH ρ hρ hKL
  have hM_le : r * H ≤ B - A := le_trans hrH (Nat.div_le_self (B - A) 2)
  have hprod_ge1 : 1 ≤ r * H :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hMpos_nat : 0 < B - A := lt_of_lt_of_le hprod_ge1 hM_le
  let M : ℝ := ((B - A : ℕ) : ℝ)
  have hMpos : 0 < M := by
    dsimp [M]
    exact_mod_cast hMpos_nat
  have hHreal : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH1
  have hHpos : (0 : ℝ) < (H : ℝ) := by linarith
  have hWbase : W H f A B r ≤
      (16 / ρ) * ((2 + Real.log (H : ℝ)) / (H : ℝ)) ^ r :=
    W_base_le f A B r hH1 hr1 hM_le ρ hρ hKL
  have hrec : ∀ j < r, W H f A B j ≤
      Real.sqrt 2 * M / Real.sqrt (H : ℝ)
        + 2 * Real.sqrt M * Real.sqrt (W H f A B (j + 1)) := by
    intro j hj
    have hjle : j + 1 ≤ r := by omega
    have hjH : (j + 1) * H ≤ B - A :=
      le_trans (Nat.mul_le_mul_right H hjle) hM_le
    have h := W_recurrence f A B j hH1 hjH
    simpa [M] using h
  have hA0_nonneg : 0 ≤ Real.sqrt 2 * M / Real.sqrt (H : ℝ) := by
    apply div_nonneg
    · positivity
    · positivity
  have hB0_pos : 0 < 2 * Real.sqrt M := by
    have hsqrtM : 0 < Real.sqrt M := Real.sqrt_pos.mpr hMpos
    positivity
  have hWnonneg : ∀ k ≤ r, 0 ≤ W H f A B k := fun k hk => W_nonneg H f A B k
  have hW0 := unroll (Wfun := W H f A B)
    (A0 := Real.sqrt 2 * M / Real.sqrt (H : ℝ))
    (B0 := 2 * Real.sqrt M) (r := r) hA0_nonneg hB0_pos hWnonneg hrec r 0 (by omega)
  rw [W_zero_eq (H := H) f A B] at hW0
  have hW0' : ‖∑ n ∈ Finset.Ioc A B, expPhase (f n)‖ ≤
      (∑ l ∈ Finset.range r,
        (Real.sqrt 2 * M / Real.sqrt (H : ℝ)) ^ (q l) *
          (2 * Real.sqrt M) ^ (2 * (1 - q l)))
        + (2 * Real.sqrt M) ^ (2 * (1 - q r)) * (W H f A B r) ^ (q r) := by
    simpa using hW0
  have hsum_bound := first_sum_bound hMpos hHreal r
  let R : ℝ := (16 / ρ) * ((2 + Real.log (H : ℝ)) / (H : ℝ)) ^ r
  have hR_nonneg : 0 ≤ R := by
    dsimp [R]
    have hlog_nonneg : 0 ≤ Real.log (H : ℝ) := Real.log_nonneg hHreal
    have hbasepos : 0 < (2 + Real.log (H : ℝ)) / (H : ℝ) := by
      apply div_pos (by linarith) hHpos
    exact mul_nonneg (by positivity : 0 ≤ 16 / ρ) (pow_nonneg (le_of_lt hbasepos) r)
  have hWr_le_R : W H f A B r ≤ R := by simpa [R] using hWbase
  have hsec_bound := second_term_bound hMpos hR_nonneg (W_nonneg H f A B r) hWr_le_R r
  have hcombined : ‖∑ n ∈ Finset.Ioc A B, expPhase (f n)‖ ≤
      (8 * (r : ℝ) * M * (2 / Real.sqrt (H : ℝ)) ^ (q (r - 1)))
        + ((4 * M) ^ (1 - q r) * R ^ (q r)) := by
    linarith [hW0', hsum_bound, hsec_bound]
  have hq_r : q r = (1 : ℝ) / (2 : ℝ) ^ r := q_eq_inv_pow r
  have hq_rm1 : q (r - 1) = (1 : ℝ) / (2 : ℝ) ^ (r - 1) := q_eq_inv_pow (r - 1)
  calc
    ‖∑ n ∈ Finset.Ioc A B, expPhase (f n)‖
        ≤ (8 * (r : ℝ) * M * (2 / Real.sqrt (H : ℝ)) ^ (q (r - 1)))
            + ((4 * M) ^ (1 - q r) * R ^ (q r)) := hcombined
    _ = (8 * (r : ℝ) * ((B - A : ℕ) : ℝ) *
            (2 / Real.sqrt (H : ℝ)) ^ ((1 : ℝ) / (2 : ℝ) ^ (r - 1)))
          + ((4 * ((B - A : ℕ) : ℝ)) ^ ((1 : ℝ) - 1 / (2 : ℝ) ^ r) *
              R ^ ((1 : ℝ) / (2 : ℝ) ^ r)) := by
          rw [hq_rm1, hq_r]
    _ ≤ (8 * (r : ℝ) * ((B - A : ℕ) : ℝ) *
            (2 / Real.sqrt (H : ℝ)) ^ ((1 : ℝ) / (2 : ℝ) ^ (r - 1)))
          + (2 * (4 * ((B - A : ℕ) : ℝ)) ^ ((1 : ℝ) - 1 / (2 : ℝ) ^ r) *
              R ^ ((1 : ℝ) / (2 : ℝ) ^ r)) := by
          have hX : 0 ≤ (4 * ((B - A : ℕ) : ℝ)) ^ ((1 : ℝ) - 1 / (2 : ℝ) ^ r) *
              R ^ ((1 : ℝ) / (2 : ℝ) ^ r) := by
            apply mul_nonneg
            · exact Real.rpow_nonneg (by positivity) _
            · exact Real.rpow_nonneg hR_nonneg _
          have htwo : 2 * (4 * ((B - A : ℕ) : ℝ)) ^ ((1 : ℝ) - 1 / (2 : ℝ) ^ r) *
              R ^ ((1 : ℝ) / (2 : ℝ) ^ r)
              = 2 * ((4 * ((B - A : ℕ) : ℝ)) ^ ((1 : ℝ) - 1 / (2 : ℝ) ^ r) *
                R ^ ((1 : ℝ) / (2 : ℝ) ^ r)) := by ring
          rw [htwo]
          linarith [hX]
    _ = (8 * (r : ℝ) * ((B - A : ℕ) : ℝ) *
            (2 / Real.sqrt (H : ℝ)) ^ ((1 : ℝ) / (2 : ℝ) ^ (r - 1)))
          + (2 * (4 * ((B - A : ℕ) : ℝ)) ^ ((1 : ℝ) - 1 / (2 : ℝ) ^ r)) *
              (((16 / ρ) * ((2 + Real.log (H : ℝ)) / (H : ℝ)) ^ r) ^
                ((1 : ℝ) / (2 : ℝ) ^ r)) := by
          dsimp [R]

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

end
