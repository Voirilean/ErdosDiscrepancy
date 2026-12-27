import Mathlib
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.SmoothSystemAux.Defs

noncomputable section

open scoped BigOperators Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-- Ford (arXiv:1910.08209), proof of Lemma 4.1 (p. 34): for `t = k - h + 1`,
`J_{t,k,h}(B) ≤ k^t |B|^t`. -/
def VKIncompleteCountTopStatement : Prop :=
  ∀ (t k h : ℕ) (B : Finset ℕ), 1 ≤ t → 1 ≤ h → h ≤ k → t + h = k + 1 →
    (∀ b ∈ B, 1 ≤ b) →
    (VKIncompleteCount t k h B : ℝ) ≤ (k : ℝ) ^ t * (B.card : ℝ) ^ t

section TopCountProof

/-! ### Step 1: Permutation witness from equal multisets -/

private lemma exists_equiv_of_list_perm {α : Type*} :
    ∀ {l₁ l₂ : List α}, l₁.Perm l₂ →
      ∃ e : Fin l₁.length ≃ Fin l₂.length, ∀ i : Fin l₁.length, l₁[i] = l₂[e i] := by
  intro l₁ l₂ h
  induction h with
  | nil =>
    exact ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  | @cons a l₁ l₂ _ ih =>
    rcases ih with ⟨e, he⟩
    let e' : Fin (l₁.length + 1) ≃ Fin (l₂.length + 1) :=
      (finSuccEquiv _).trans ((Equiv.optionCongr e).trans (finSuccEquiv _).symm)
    refine ⟨e', fun i => ?_⟩
    refine Fin.cases ?_ ?_ i
    · simp [e']
    · intro j
      simpa [e'] using he j
  | @swap a b l =>
    let i0 : Fin (l.length + 2) := ⟨0, by omega⟩
    let i1 : Fin (l.length + 2) := ⟨1, by omega⟩
    let e : Fin (l.length + 2) ≃ Fin (l.length + 2) := Equiv.swap i0 i1
    refine ⟨e, fun i => ?_⟩
    rcases i with ⟨i, hi⟩
    match i with
    | 0 =>
      have h0 : e i0 = i1 := Equiv.swap_apply_left i0 i1
      change (b :: a :: l)[0] = (a :: b :: l)[(e i0).1]
      simp only [h0]; rfl
    | 1 =>
      have h1 : e i1 = i0 := Equiv.swap_apply_right i0 i1
      change (b :: a :: l)[1] = (a :: b :: l)[(e i1).1]
      simp only [h1]; rfl
    | n + 2 =>
      have hn : n + 2 < l.length + 2 := by simpa [List.length_cons] using hi
      let idx : Fin (l.length + 2) := ⟨n + 2, hn⟩
      have hne0 : idx ≠ i0 := by
        intro h; have := congrArg Fin.val h; dsimp [idx, i0] at this; omega
      have hne1 : idx ≠ i1 := by
        intro h; have := congrArg Fin.val h; dsimp [idx, i1] at this; omega
      have hfix : e idx = idx := Equiv.swap_apply_of_ne_of_ne hne0 hne1
      change (b :: a :: l)[n + 2] = (a :: b :: l)[(e idx).1]
      simp only [hfix]; rfl
  | @trans l₁ l₂ l₃ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨e₁, he₁⟩
    rcases ih₂ with ⟨e₂, he₂⟩
    exact ⟨e₁.trans e₂, fun i => (he₁ i).trans (he₂ (e₁ i))⟩

private lemma ofFn_eq_map_finRange {α : Type*} {t : ℕ} (f : Fin t → α) :
    List.ofFn f = (List.finRange t).map f := by
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    simp

private lemma exists_perm_of_multiset_eq {α : Type*} {t : ℕ} (x y : Fin t → α)
    (h : Finset.univ.val.map x = Finset.univ.val.map y) :
    ∃ σ : Equiv.Perm (Fin t), x = y ∘ σ := by
  have hcoe : (↑(List.ofFn x) : Multiset α) = ↑(List.ofFn y) := by
    have hx : (↑(List.ofFn x) : Multiset α) = Finset.univ.val.map x := by
      rw [ofFn_eq_map_finRange, ← Multiset.map_coe]
      rfl
    have hy : (↑(List.ofFn y) : Multiset α) = Finset.univ.val.map y := by
      rw [ofFn_eq_map_finRange, ← Multiset.map_coe]
      rfl
    rw [hx, hy, h]
  have hperm : (List.ofFn x).Perm (List.ofFn y) := Multiset.coe_eq_coe.mp hcoe
  rcases exists_equiv_of_list_perm hperm with ⟨e, he⟩
  let c₁ : Fin t ≃ Fin (List.ofFn x).length := finCongr (List.length_ofFn x).symm
  let c₂ : Fin (List.ofFn y).length ≃ Fin t := finCongr (List.length_ofFn y)
  refine ⟨c₁.trans (e.trans c₂), ?_⟩
  funext i
  have h1 : (List.ofFn x)[(c₁ i).1] = (List.ofFn y)[(e (c₁ i)).1] := he (c₁ i)
  rw [List.getElem_ofFn, List.getElem_ofFn] at h1
  exact h1

/-! ### Step 2: Sign-change compression and total-variation bound -/

private def sameSign (a b : ℤ) : Bool :=
  decide (0 < a ↔ 0 < b)

/-- Given a list of indices where `N` is nonzero, keep the last index of each maximal
constant-sign run. -/
private def compressSign (N : ℕ → ℤ) : List ℕ → List ℕ
  | [] => []
  | [x] => [x]
  | x :: y :: rest =>
    if sameSign (N x) (N y) then compressSign N (y :: rest)
    else x :: compressSign N (y :: rest)

private lemma compressSign_ne_nil (N : ℕ → ℤ) :
    ∀ {l : List ℕ}, l ≠ [] → compressSign N l ≠ []
  | [], h => absurd rfl h
  | [_], _ => by simp [compressSign]
  | x :: y :: rest, _ => by
    unfold compressSign
    split_ifs
    · exact compressSign_ne_nil N (List.cons_ne_nil y rest)
    · exact List.cons_ne_nil _ _

private lemma compressSign_sublist (N : ℕ → ℤ) :
    ∀ (l : List ℕ), (compressSign N l).Sublist l
  | [] => List.Sublist.slnil
  | [_] => List.Sublist.refl _
  | x :: y :: rest => by
    unfold compressSign
    split_ifs
    · exact (compressSign_sublist N (y :: rest)).trans (List.sublist_cons_self x _)
    · exact List.Sublist.cons₂ x (compressSign_sublist N (y :: rest))

private lemma compressSign_head_sameSign (N : ℕ → ℤ) :
    ∀ (l : List ℕ) (hl : l ≠ []),
      sameSign (N (l.head hl)) (N ((compressSign N l).head (compressSign_ne_nil N hl))) = true
  | [], hl => absurd rfl hl
  | [x], _ => by simp [compressSign, sameSign]
  | x :: y :: rest, _ => by
    unfold compressSign
    split_ifs with hxy
    · have ih := compressSign_head_sameSign N (y :: rest) (List.cons_ne_nil y rest)
      simp only [List.head_cons, sameSign, decide_eq_true_eq] at hxy ih ⊢
      exact hxy.trans ih
    · simp [sameSign]

private lemma compressSign_chain_opp (N : ℕ → ℤ) :
    ∀ (l : List ℕ), (compressSign N l).Chain' (fun a b => sameSign (N a) (N b) = false)
  | [] => List.chain'_nil
  | [_] => List.chain'_singleton _
  | x :: y :: rest => by
    unfold compressSign
    split_ifs with hxy
    · exact compressSign_chain_opp N (y :: rest)
    · have ih := compressSign_chain_opp N (y :: rest)
      have hhead := compressSign_head_sameSign N (y :: rest) (List.cons_ne_nil y rest)
      cases hcs : compressSign N (y :: rest) with
      | nil => exact absurd hcs (compressSign_ne_nil N (List.cons_ne_nil y rest))
      | cons z zs =>
        rw [List.chain'_cons]
        rw [hcs] at ih
        have hhead' : sameSign (N y) (N z) = true := by
          simpa [hcs] using hhead
        refine ⟨?_, ih⟩
        simp only [sameSign, decide_eq_true_eq, decide_eq_false_iff_not] at hxy hhead' ⊢
        intro hxz
        exact hxy (hxz.trans hhead'.symm)

private lemma compressSign_filter_parity (N : ℕ → ℤ) :
    ∀ (l : List ℕ) (hl : l ≠ []) (_ : l.Pairwise (· < ·)) (m : ℕ) (_ : m ∈ l),
      (((compressSign N l).dropLast.filter (· < m)).length % 2 = 0) ↔
        (0 < N m ↔ 0 < N (l.head hl))
  | [], hl, _, _, _ => absurd rfl hl
  | [x], _, _, m, hm => by
    simp only [List.mem_singleton] at hm
    subst hm
    simp [compressSign]
  | x :: y :: rest, _, hp, m, hm => by
    have hxy_lt : x < y := (List.pairwise_cons.mp hp).1 y (List.mem_cons_self y rest)
    have hrest_p : (y :: rest).Pairwise (· < ·) := (List.pairwise_cons.mp hp).2
    have hyr_ne : y :: rest ≠ [] := List.cons_ne_nil y rest
    unfold compressSign
    split_ifs with hxy
    · rcases List.mem_cons.mp hm with rfl | hm'
      · have hsub := compressSign_sublist N (y :: rest)
        have hnone : ((compressSign N (y :: rest)).dropLast.filter (· < m)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro c hc
          simp only [decide_eq_true_eq]
          have hc' : c ∈ y :: rest := hsub.subset (List.dropLast_subset _ hc)
          rcases List.mem_cons.mp hc' with rfl | hc''
          · exact not_lt.mpr (le_of_lt hxy_lt)
          · have hyc : y < c := (List.pairwise_cons.mp hrest_p).1 c hc''
            exact not_lt.mpr (le_of_lt (hxy_lt.trans hyc))
        simp [hnone]
      · have ih := compressSign_filter_parity N (y :: rest) hyr_ne hrest_p m hm'
        simp only [List.head_cons, sameSign, decide_eq_true_eq] at hxy ih ⊢
        tauto
    · have hcs_ne : compressSign N (y :: rest) ≠ [] := compressSign_ne_nil N hyr_ne
      have hdl : (x :: compressSign N (y :: rest)).dropLast =
          x :: (compressSign N (y :: rest)).dropLast := by
        cases hcs : compressSign N (y :: rest) with
        | nil => exact absurd hcs hcs_ne
        | cons z zs => rfl
      rw [hdl]
      rcases List.mem_cons.mp hm with rfl | hm'
      · have hsub := compressSign_sublist N (y :: rest)
        have hnone : ((m :: (compressSign N (y :: rest)).dropLast).filter (· < m)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro c hc
          simp only [decide_eq_true_eq]
          rcases List.mem_cons.mp hc with rfl | hc'
          · exact lt_irrefl c
          · have hc'' : c ∈ y :: rest := hsub.subset (List.dropLast_subset _ hc')
            rcases List.mem_cons.mp hc'' with rfl | hc'''
            · exact not_lt.mpr (le_of_lt hxy_lt)
            · have hyc : y < c := (List.pairwise_cons.mp hrest_p).1 c hc'''
              exact not_lt.mpr (le_of_lt (hxy_lt.trans hyc))
        simp [hnone]
      · have hxm : x < m := (List.pairwise_cons.mp hp).1 m hm'
        have hfilt : ((x :: (compressSign N (y :: rest)).dropLast).filter (· < m)) =
            x :: ((compressSign N (y :: rest)).dropLast.filter (· < m)) := by
          simp [List.filter_cons, hxm]
        rw [hfilt, List.length_cons]
        have ih := compressSign_filter_parity N (y :: rest) hyr_ne hrest_p m hm'
        simp only [List.head_cons, sameSign, decide_eq_true_eq] at hxy ih ⊢
        have hpar : (((compressSign N (y :: rest)).dropLast.filter (· < m)).length + 1) % 2 = 0 ↔
            ¬ (((compressSign N (y :: rest)).dropLast.filter (· < m)).length % 2 = 0) := by
          omega
        rw [hpar, ih]
        tauto

/-- Sum of `|N b - N a|` over adjacent pairs in a list. -/
private def adjVar (N : ℕ → ℤ) : List ℕ → ℤ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => |N b - N a| + adjVar N (b :: rest)

private lemma abs_sub_le_range_sum (N : ℕ → ℤ) :
    ∀ {p q : ℕ}, p ≤ q → |N q - N p| ≤ ∑ m ∈ Finset.Ico p q, |N (m + 1) - N m| := by
  intro p q hpq
  induction q, hpq using Nat.le_induction with
  | base => simp
  | succ q hpq ih =>
    rw [Finset.sum_Ico_succ_top hpq]
    have htri : |N (q + 1) - N p| ≤ |N q - N p| + |N (q + 1) - N q| := by
      have : N (q + 1) - N p = (N q - N p) + (N (q + 1) - N q) := by ring
      rw [this]
      exact abs_add_le _ _
    linarith

private lemma adjVar_le_sum_Ico (N : ℕ → ℤ) :
    ∀ (l : List ℕ) (hl : l ≠ []),
      l.Pairwise (· < ·) →
      ∀ {M : ℕ}, (∀ x ∈ l, x < M) →
        |N (l.head hl) - N 0| + adjVar N l + |N M - N (l.getLast hl)| ≤
          ∑ m ∈ Finset.range M, |N (m + 1) - N m| := by
  intro l hl hp M hM
  suffices hgen : ∀ (l : List ℕ) (hl : l ≠ []) (p : ℕ),
      l.Pairwise (· < ·) → p ≤ l.head hl → (∀ x ∈ l, x < M) →
      |N (l.head hl) - N p| + adjVar N l + |N M - N (l.getLast hl)| ≤
        ∑ m ∈ Finset.Ico p M, |N (m + 1) - N m| by
    simpa [Nat.Ico_zero_eq_range] using hgen l hl 0 hp (Nat.zero_le _) hM
  intro l
  induction l with
  | nil => intro hl; exact absurd rfl hl
  | cons a rest ih =>
    intro hl p hp hpa hM
    simp only [List.head_cons] at hpa
    cases rest with
    | nil =>
      simp only [List.head_cons, List.getLast_singleton, adjVar, add_zero]
      have haM : a ≤ M := le_of_lt (hM a (List.mem_cons_self a []))
      have h1 := abs_sub_le_range_sum N hpa
      have h2 := abs_sub_le_range_sum N haM
      have hsplit : ∑ m ∈ Finset.Ico p M, |N (m + 1) - N m| =
          (∑ m ∈ Finset.Ico p a, |N (m + 1) - N m|) +
          (∑ m ∈ Finset.Ico a M, |N (m + 1) - N m|) :=
        (Finset.sum_Ico_consecutive _ hpa haM).symm
      linarith
    | cons b bs =>
      have hab : a ≤ b := le_of_lt ((List.pairwise_cons.mp hp).1 b (List.mem_cons_self b bs))
      have haM : a ≤ M := le_of_lt (hM a (List.mem_cons_self a _))
      have hrec := ih (List.cons_ne_nil b bs) a (List.pairwise_cons.mp hp).2 hab
        (fun x hx => hM x (List.mem_cons_of_mem a hx))
      have h1 := abs_sub_le_range_sum N hpa
      have hsplit : ∑ m ∈ Finset.Ico p M, |N (m + 1) - N m| =
          (∑ m ∈ Finset.Ico p a, |N (m + 1) - N m|) +
          (∑ m ∈ Finset.Ico a M, |N (m + 1) - N m|) :=
        (Finset.sum_Ico_consecutive _ hpa haM).symm
      simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil b bs), adjVar] at hrec ⊢
      linarith

private lemma adjVar_ge_two_mul_length (N : ℕ → ℤ) :
    ∀ (l : List ℕ) (hl : l ≠ []),
      (∀ x ∈ l, N x ≠ 0) →
      l.Chain' (fun a b => sameSign (N a) (N b) = false) →
      (2 * l.length : ℤ) ≤ |N (l.head hl)| + adjVar N l + |N (l.getLast hl)| := by
  intro l
  induction l with
  | nil => intro hl; exact absurd rfl hl
  | cons a rest ih =>
    intro hl hnz hch
    cases rest with
    | nil =>
      simp only [List.head_cons, List.getLast_singleton, adjVar, add_zero, List.length_singleton,
        Nat.cast_one]
      have ha : N a ≠ 0 := hnz a (List.mem_cons_self a [])
      have h1 : 1 ≤ |N a| := Int.one_le_abs ha
      linarith
    | cons b bs =>
      have hrec := ih (List.cons_ne_nil b bs)
        (fun x hx => hnz x (List.mem_cons_of_mem a hx))
        (List.chain'_cons.mp hch).2
      have hopp : sameSign (N a) (N b) = false := (List.chain'_cons.mp hch).1
      have ha : N a ≠ 0 := hnz a (List.mem_cons_self a _)
      have hb : N b ≠ 0 := hnz b (List.mem_cons_of_mem a (List.mem_cons_self b bs))
      have ha1 : 1 ≤ |N a| := Int.one_le_abs ha
      have hadd : |N b - N a| = |N a| + |N b| := by
        simp only [sameSign, decide_eq_false_iff_not] at hopp
        by_cases hpa : 0 < N a
        · have hnb : N b < 0 := by
            by_contra h
            have hpb : 0 < N b := by omega
            exact hopp ⟨fun _ => hpb, fun _ => hpa⟩
          rw [abs_of_neg (by omega : N b - N a < 0), abs_of_pos hpa, abs_of_neg hnb]
          ring
        · have hna : N a < 0 := by omega
          have hpb : 0 < N b := by
            by_contra hnb
            exact hopp ⟨fun h => absurd h hpa, fun h => absurd h hnb⟩
          rw [abs_of_pos (by omega : 0 < N b - N a), abs_of_neg hna, abs_of_pos hpb]
          ring
      simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil b bs), adjVar,
        List.length_cons] at hrec ⊢
      push_cast at hrec ⊢
      linarith

/-! ### Step 3: Polynomial antiderivative and sign helpers -/

/-- Antiderivative `Q(X) = ∑_{d=0}^D (P.coeff d / (h + d)) X^{h + d}` satisfying
`Q(0) = 0` and `derivative Q = X^{h - 1} * P`. -/
private def shiftedAntideriv (h : ℕ) (P : Polynomial ℝ) : Polynomial ℝ :=
  ∑ d ∈ Finset.range (P.natDegree + 1),
    Polynomial.C (P.coeff d / ((h + d : ℕ) : ℝ)) * Polynomial.X ^ (h + d)

private lemma shiftedAntideriv_eval_zero {h : ℕ} (hh : 1 ≤ h) (P : Polynomial ℝ) :
    (shiftedAntideriv h P).eval 0 = 0 := by
  unfold shiftedAntideriv
  rw [Polynomial.eval_finset_sum]
  apply Finset.sum_eq_zero
  intro d _
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    zero_pow (by omega : h + d ≠ 0), mul_zero]

private lemma shiftedAntideriv_derivative {h : ℕ} (hh : 1 ≤ h) (P : Polynomial ℝ) :
    Polynomial.derivative (shiftedAntideriv h P) = Polynomial.X ^ (h - 1) * P := by
  unfold shiftedAntideriv
  rw [map_sum]
  have hterm : ∀ d ∈ Finset.range (P.natDegree + 1),
      Polynomial.derivative
        (Polynomial.C (P.coeff d / ((h + d : ℕ) : ℝ)) * Polynomial.X ^ (h + d)) =
      Polynomial.X ^ (h - 1) * (Polynomial.C (P.coeff d) * Polynomial.X ^ d) := by
    intro d _
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
    have hne : ((h + d : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show h + d ≠ 0 by omega)
    have hexp : h + d - 1 = (h - 1) + d := by omega
    rw [hexp, pow_add]
    have hC : Polynomial.C (P.coeff d / ((h + d : ℕ) : ℝ)) * Polynomial.C ((h + d : ℕ) : ℝ) =
        Polynomial.C (P.coeff d) := by
      rw [← map_mul, div_mul_cancel₀ _ hne]
    calc Polynomial.C (P.coeff d / ((h + d : ℕ) : ℝ)) *
          (Polynomial.C ((h + d : ℕ) : ℝ) * (Polynomial.X ^ (h - 1) * Polynomial.X ^ d))
        = (Polynomial.C (P.coeff d / ((h + d : ℕ) : ℝ)) * Polynomial.C ((h + d : ℕ) : ℝ)) *
          (Polynomial.X ^ (h - 1) * Polynomial.X ^ d) := by ring
      _ = Polynomial.C (P.coeff d) * (Polynomial.X ^ (h - 1) * Polynomial.X ^ d) := by rw [hC]
      _ = Polynomial.X ^ (h - 1) * (Polynomial.C (P.coeff d) * Polynomial.X ^ d) := by ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Polynomial.as_sum_range_C_mul_X_pow P]

private lemma prod_X_sub_C_ne_zero :
    ∀ (l : List ℝ), (l.map (fun r => Polynomial.X - Polynomial.C r)).prod ≠ 0
  | [] => by simp
  | r :: rs => by
    simp only [List.map_cons, List.prod_cons]
    exact mul_ne_zero (Polynomial.X_sub_C_ne_zero r) (prod_X_sub_C_ne_zero rs)

private lemma natDegree_prod_X_sub_C :
    ∀ (l : List ℝ), (l.map (fun r => Polynomial.X - Polynomial.C r)).prod.natDegree = l.length
  | [] => by simp
  | r :: rs => by
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) (prod_X_sub_C_ne_zero rs),
      Polynomial.natDegree_X_sub_C, natDegree_prod_X_sub_C rs]
    omega

private lemma list_prod_sign_split (l : List ℕ) (r : ℕ) (f : ℕ → ℝ)
    (hfac : ∀ c ∈ l, (c < r → 0 < f c) ∧ (r ≤ c → f c < 0)) :
    ∃ A : ℝ, 0 < A ∧
      (l.map f).prod = (-1 : ℝ) ^ (l.filter (fun c => decide (¬ (c < r)))).length * A := by
  induction l with
  | nil => exact ⟨1, one_pos, by simp⟩
  | cons c cs ih =>
    have hc_mem : c ∈ c :: cs := List.mem_cons_self c cs
    rcases ih (fun c' hc' => hfac c' (List.mem_cons_of_mem c hc')) with ⟨A, hA, hprod⟩
    by_cases hcr : c < r
    · refine ⟨f c * A, mul_pos ((hfac c hc_mem).1 hcr) hA, ?_⟩
      simp only [List.map_cons, List.prod_cons, List.filter_cons, hcr, not_true_eq_false,
        decide_false, Bool.false_eq_true, ↓reduceIte, hprod]
      ring
    · have hrc : r ≤ c := not_lt.mp hcr
      have hneg : 0 < -(f c) := neg_pos.mpr ((hfac c hc_mem).2 hrc)
      refine ⟨(-(f c)) * A, mul_pos hneg hA, ?_⟩
      simp only [List.map_cons, List.prod_cons, List.filter_cons, hcr, not_false_eq_true,
        decide_true, ↓reduceIte, List.length_cons, pow_succ, hprod]
      ring

private lemma length_filter_lt_add_not_lt (l : List ℕ) (r : ℕ) :
    (l.filter (fun c => decide (c < r))).length +
      (l.filter (fun c => decide (¬ (c < r)))).length = l.length := by
  induction l with
  | nil => simp
  | cons c cs ih =>
    by_cases hcr : c < r
    · simp only [List.filter_cons, hcr, decide_true, not_true_eq_false, decide_false,
        Bool.false_eq_true, ↓reduceIte, List.length_cons]
      omega
    · simp only [List.filter_cons, hcr, decide_false, Bool.false_eq_true, not_false_eq_true,
        decide_true, ↓reduceIte, List.length_cons]
      omega

private lemma sign_eval_helper (bhead : Bool) (n k m : ℕ) (A : ℝ) (hA : 0 < A)
    (hlen : k + m = n) (hr : ℤ) (hpar : (k % 2 = 0) ↔ (0 < hr ↔ bhead = true)) :
    (0 < hr → 0 < ((if bhead then (1 : ℝ) else -1) * (-1 : ℝ) ^ n) * ((-1 : ℝ) ^ m * A)) ∧
    (hr < 0 → ((if bhead then (1 : ℝ) else -1) * (-1 : ℝ) ^ n) * ((-1 : ℝ) ^ m * A) < 0) := by
  have hpow : (-1 : ℝ) ^ n * (-1 : ℝ) ^ m = (-1 : ℝ) ^ k := by
    rw [← pow_add]
    have heq : n + m = k + 2 * m := by omega
    rw [heq, pow_add, pow_mul]
    norm_num
  have hrewrite :
      ((if bhead then (1 : ℝ) else -1) * (-1 : ℝ) ^ n) * ((-1 : ℝ) ^ m * A) =
      (if bhead then (1 : ℝ) else -1) * (-1 : ℝ) ^ k * A := by
    calc _ = (if bhead then (1 : ℝ) else -1) * ((-1 : ℝ) ^ n * (-1 : ℝ) ^ m) * A := by ring
      _ = _ := by rw [hpow]
  rw [hrewrite]
  constructor
  · intro hpos
    cases bhead
    · have hodd : k % 2 = 1 := by
        have hne : ¬ (k % 2 = 0) := fun h => by
          have := (hpar.mp h).mp hpos; contradiction
        omega
      have h1 : (-1 : ℝ) ^ k = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr hodd)
      simp only [Bool.false_eq_true, ↓reduceIte, h1]; linarith
    · have heven : k % 2 = 0 := hpar.mpr ⟨fun _ => rfl, fun _ => hpos⟩
      have h1 : (-1 : ℝ) ^ k = 1 := Even.neg_one_pow (Nat.even_iff.mpr heven)
      simp only [↓reduceIte, h1]; linarith
  · intro hneg
    have hnpos : ¬ (0 < hr) := by omega
    cases bhead
    · have heven : k % 2 = 0 := hpar.mpr ⟨fun h => absurd h hnpos, fun h => by contradiction⟩
      have h1 : (-1 : ℝ) ^ k = 1 := Even.neg_one_pow (Nat.even_iff.mpr heven)
      simp only [Bool.false_eq_true, ↓reduceIte, h1]; linarith
    · have hodd : k % 2 = 1 := by
        have hne : ¬ (k % 2 = 0) := fun h => hnpos ((hpar.mp h).mpr rfl)
        omega
      have h1 : (-1 : ℝ) ^ k = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr hodd)
      simp only [↓reduceIte, h1]; linarith

/-- Main uniqueness lemma: two `t`-tuples of positive natural numbers with identical
`t` consecutive power sums `h, h+1, ..., h+t-1` have the same underlying multiset. -/
private lemma multiset_eq_of_consecutive_power_sums {t h k : ℕ} (ht : 1 ≤ t) (hh : 1 ≤ h)
    (hthk : t + h = k + 1) (x y : Fin t → ℕ) (hxpos : ∀ i, 1 ≤ x i) (hypos : ∀ i, 1 ≤ y i)
    (hsum : ∀ j ∈ Finset.Icc h k, ∑ i : Fin t, (x i) ^ j = ∑ i : Fin t, (y i) ^ j) :
    Finset.univ.val.map x = Finset.univ.val.map y := by
  let S : Finset ℕ := (Finset.univ.image x) ∪ (Finset.univ.image y)
  let M : ℕ := S.card
  let eS : Fin M ≃o {v // v ∈ S} := S.orderIsoOfFin rfl
  let z : Fin M → ℕ := fun m => (eS m : ℕ)
  have hz_mem : ∀ m : Fin M, z m ∈ S := fun m => (eS m).2
  have hz_strict : StrictMono z := fun m₁ m₂ hlt => eS.strictMono hlt
  have hx_mem : ∀ i : Fin t, x i ∈ S := fun i =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem x (Finset.mem_univ i))
  have hy_mem : ∀ i : Fin t, y i ∈ S := fun i =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem y (Finset.mem_univ i))
  have hS_pos : ∀ v ∈ S, 1 ≤ v := by
    intro v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩; exact hxpos i
    · rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩; exact hypos i
  let a : ℕ → ℕ := fun m =>
    if hm : m < M then (Finset.univ.filter (fun i : Fin t => x i = z ⟨m, hm⟩)).card else 0
  let b : ℕ → ℕ := fun m =>
    if hm : m < M then (Finset.univ.filter (fun i : Fin t => y i = z ⟨m, hm⟩)).card else 0
  let N : ℕ → ℤ := fun m =>
    ∑ r ∈ Finset.Ico m M, ((a r : ℤ) - (b r : ℤ))
  have hfiber_card : ∀ (f : Fin t → ℕ) (hf : ∀ i, f i ∈ S),
      ∑ m : Fin M, (Finset.univ.filter (fun i : Fin t => f i = z m)).card = t := by
    intro f hf
    have h1 : ∑ m : Fin M, (Finset.univ.filter (fun i : Fin t => f i = z m)).card =
        ∑ m : Fin M, (Finset.univ.filter (fun i : Fin t => eS.symm ⟨f i, hf i⟩ = m)).card := by
      refine Finset.sum_congr rfl fun m _ => ?_
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        apply eS.injective
        rw [eS.apply_symm_apply]
        exact Subtype.ext h
      · intro h
        have := congrArg (fun u => (eS u : ℕ)) h
        simpa [z] using this
    rw [h1, ← Finset.card_eq_sum_card_fiberwise (f := fun i : Fin t => eS.symm ⟨f i, hf i⟩)
      (fun i _ => Finset.mem_univ _)]
    simp
  have ha_sum : ∑ m ∈ Finset.range M, a m = t := by
    rw [← Fin.sum_univ_eq_sum_range]
    have : ∀ m : Fin M, a m.1 = (Finset.univ.filter (fun i : Fin t => x i = z m)).card := by
      intro m; simp [a, m.isLt]
    rw [Finset.sum_congr rfl fun m _ => this m]
    exact hfiber_card x hx_mem
  have hb_sum : ∑ m ∈ Finset.range M, b m = t := by
    rw [← Fin.sum_univ_eq_sum_range]
    have : ∀ m : Fin M, b m.1 = (Finset.univ.filter (fun i : Fin t => y i = z m)).card := by
      intro m; simp [b, m.isLt]
    rw [Finset.sum_congr rfl fun m _ => this m]
    exact hfiber_card y hy_mem
  have hN0 : N 0 = 0 := by
    simp only [N, Nat.Ico_zero_eq_range, Finset.sum_sub_distrib, ← Nat.cast_sum, ha_sum, hb_sum,
      sub_self]
  have hNM : N M = 0 := by simp [N]
  have hN_step : ∀ m < M, N m - N (m + 1) = (a m : ℤ) - (b m : ℤ) := by
    intro m hm
    simp only [N]
    have hsplit : ∑ r ∈ Finset.Ico m M, ((a r : ℤ) - (b r : ℤ)) =
        ((a m : ℤ) - (b m : ℤ)) + ∑ r ∈ Finset.Ico (m + 1) M, ((a r : ℤ) - (b r : ℤ)) :=
      Finset.sum_eq_sum_Ico_succ_bot hm _
    linarith
  by_cases hN_all : ∀ m < M, N m = 0
  · have hab_eq : ∀ m < M, a m = b m := by
      intro m hm
      have h1 := hN_step m hm
      have h2 := hN_all m hm
      have h3 : N (m + 1) = 0 := by
        by_cases hlt : m + 1 < M
        · exact hN_all (m + 1) hlt
        · have : m + 1 = M := by omega
          rw [this, hNM]
      omega
    rw [Multiset.ext]
    intro v
    simp only [Multiset.count_map]
    by_cases hv : v ∈ S
    · let m : Fin M := eS.symm ⟨v, hv⟩
      have hzm : z m = v := by
        show (eS (eS.symm ⟨v, hv⟩) : ℕ) = v
        rw [eS.apply_symm_apply]
      have hcx : (Finset.univ.val.filter (fun i : Fin t => v = x i)).card = a m.1 := by
        simp only [a, m.isLt, dite_true, hzm]
        change (Finset.univ.filter (fun i : Fin t => v = x i)).card = _
        congr 1; ext i; simp [eq_comm]
      have hcy : (Finset.univ.val.filter (fun i : Fin t => v = y i)).card = b m.1 := by
        simp only [b, m.isLt, dite_true, hzm]
        change (Finset.univ.filter (fun i : Fin t => v = y i)).card = _
        congr 1; ext i; simp [eq_comm]
      rw [hcx, hcy]
      exact hab_eq m.1 m.isLt
    · have hcx : (Finset.univ.val.filter (fun i : Fin t => v = x i)).card = 0 := by
        rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
        intro i _ heq
        exact hv (heq ▸ hx_mem i)
      have hcy : (Finset.univ.val.filter (fun i : Fin t => v = y i)).card = 0 := by
        rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
        intro i _ heq
        exact hv (heq ▸ hy_mem i)
      rw [hcx, hcy]
  · exfalso
    push_neg at hN_all
    let nz : List ℕ := (List.range M).filter (fun m => decide (N m ≠ 0))
    have hnz_mem : ∀ m, m ∈ nz ↔ m < M ∧ N m ≠ 0 := by
      intro m
      simp [nz, List.mem_filter, List.mem_range]
    have hnz_ne : nz ≠ [] := by
      rcases hN_all with ⟨m, hm, hnm⟩
      intro hnil
      have hmem : m ∈ nz := (hnz_mem m).mpr ⟨hm, hnm⟩
      rw [hnil] at hmem
      cases hmem
    have hnz_pairwise : nz.Pairwise (· < ·) :=
      (List.pairwise_lt_range M).filter _
    let reps : List ℕ := compressSign N nz
    have hreps_ne : reps ≠ [] := compressSign_ne_nil N hnz_ne
    have hreps_sub : reps.Sublist nz := compressSign_sublist N nz
    have hreps_pairwise : reps.Pairwise (· < ·) := hnz_pairwise.sublist hreps_sub
    have hreps_lt : ∀ r ∈ reps, r < M := fun r hr => ((hnz_mem r).mp (hreps_sub.subset hr)).1
    have hreps_nz : ∀ r ∈ reps, N r ≠ 0 := fun r hr => ((hnz_mem r).mp (hreps_sub.subset hr)).2
    have hreps_opp : reps.Chain' (fun u v => sameSign (N u) (N v) = false) :=
      compressSign_chain_opp N nz
    have hvar_low : (2 * reps.length : ℤ) ≤
        |N (reps.head hreps_ne) - N 0| + adjVar N reps + |N M - N (reps.getLast hreps_ne)| := by
      rw [hN0, hNM, sub_zero, zero_sub, abs_neg]
      exact adjVar_ge_two_mul_length N reps hreps_ne hreps_nz hreps_opp
    have hvar_mid : |N (reps.head hreps_ne) - N 0| + adjVar N reps +
        |N M - N (reps.getLast hreps_ne)| ≤ ∑ m ∈ Finset.range M, |N (m + 1) - N m| :=
      adjVar_le_sum_Ico N reps hreps_ne hreps_pairwise hreps_lt
    have hvar_high : ∑ m ∈ Finset.range M, |N (m + 1) - N m| ≤ (2 * t : ℤ) := by
      have hle : ∀ m ∈ Finset.range M, |N (m + 1) - N m| ≤ (a m : ℤ) + (b m : ℤ) := by
        intro m hm
        have hm' : m < M := Finset.mem_range.mp hm
        have hstep : N (m + 1) - N m = (b m : ℤ) - (a m : ℤ) := by linarith [hN_step m hm']
        rw [hstep]
        have : |(b m : ℤ) - (a m : ℤ)| ≤ |(b m : ℤ)| + |(a m : ℤ)| := abs_sub _ _
        simp only [Nat.abs_cast] at this
        linarith
      calc ∑ m ∈ Finset.range M, |N (m + 1) - N m|
          ≤ ∑ m ∈ Finset.range M, ((a m : ℤ) + (b m : ℤ)) := Finset.sum_le_sum hle
        _ = (∑ m ∈ Finset.range M, (a m : ℤ)) + (∑ m ∈ Finset.range M, (b m : ℤ)) :=
            Finset.sum_add_distrib
        _ = (t : ℤ) + (t : ℤ) := by rw [← Nat.cast_sum, ← Nat.cast_sum, ha_sum, hb_sum]
        _ = 2 * (t : ℤ) := by ring
    let cuts : List ℕ := reps.dropLast
    have hcuts_len : cuts.length + 1 ≤ t := by
      have hlen : cuts.length + 1 = reps.length := by
        simp only [cuts, List.length_dropLast]
        have : 1 ≤ reps.length := List.length_pos_of_ne_nil hreps_ne
        omega
      omega
    let w : ℕ → ℝ := fun m =>
      match m with
      | 0 => 0
      | m' + 1 => if hm' : m' < M then (z ⟨m', hm'⟩ : ℝ) else 0
    have hw_strict : ∀ m₁ m₂, m₁ < m₂ → m₂ ≤ M → w m₁ < w m₂ := by
      intro m₁ m₂ hlt hle
      cases m₁ with
      | zero =>
        cases m₂ with
        | zero => omega
        | succ m₂' =>
          have hm₂' : m₂' < M := by omega
          simp only [w, hm₂', dite_true]
          have hpos : 1 ≤ z ⟨m₂', hm₂'⟩ := hS_pos _ (hz_mem ⟨m₂', hm₂'⟩)
          have : (1 : ℝ) ≤ (z ⟨m₂', hm₂'⟩ : ℝ) := by exact_mod_cast hpos
          linarith
      | succ m₁' =>
        cases m₂ with
        | zero => omega
        | succ m₂' =>
          have hm₁' : m₁' < M := by omega
          have hm₂' : m₂' < M := by omega
          simp only [w, hm₁', hm₂', dite_true]
          have : z ⟨m₁', hm₁'⟩ < z ⟨m₂', hm₂'⟩ := hz_strict (by show m₁' < m₂'; omega)
          exact_mod_cast this
    let bhead : Bool := decide (0 < N (nz.head hnz_ne))
    let σ : ℝ := (if bhead then (1 : ℝ) else -1) * (-1 : ℝ) ^ cuts.length
    let P : Polynomial ℝ :=
      Polynomial.C σ * (cuts.map (fun c => Polynomial.X - Polynomial.C (w (c + 1)))).prod
    have hP_deg : P.natDegree ≤ t - 1 := by
      have hprod_deg : (cuts.map (fun c => Polynomial.X - Polynomial.C (w (c + 1)))).prod.natDegree =
          cuts.length := by
        have hmap : cuts.map (fun c => Polynomial.X - Polynomial.C (w (c + 1))) =
            (cuts.map (fun c => w (c + 1))).map (fun r => Polynomial.X - Polynomial.C r) := by
          rw [List.map_map]; rfl
        rw [hmap, natDegree_prod_X_sub_C, List.length_map]
      calc P.natDegree
          ≤ (Polynomial.C σ).natDegree +
            (cuts.map (fun c => Polynomial.X - Polynomial.C (w (c + 1)))).prod.natDegree :=
            Polynomial.natDegree_mul_le
        _ = cuts.length := by rw [Polynomial.natDegree_C, zero_add, hprod_deg]
        _ ≤ t - 1 := by omega
    let Q : Polynomial ℝ := shiftedAntideriv h P
    have hQ_zero : ∑ i : Fin t, Q.eval (x i : ℝ) - ∑ i : Fin t, Q.eval (y i : ℝ) = 0 := by
      have heval : ∀ (f : Fin t → ℕ),
          ∑ i : Fin t, Q.eval (f i : ℝ) =
          ∑ d ∈ Finset.range (P.natDegree + 1),
            (P.coeff d / ((h + d : ℕ) : ℝ)) * ∑ i : Fin t, ((f i : ℝ) ^ (h + d)) := by
        intro f
        simp only [Q, shiftedAntideriv, Polynomial.eval_finset_sum, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← Finset.mul_sum]
      rw [heval x, heval y, ← Finset.sum_sub_distrib]
      apply Finset.sum_eq_zero
      intro d hd
      have hd_lt : d < P.natDegree + 1 := Finset.mem_range.mp hd
      have hmem : h + d ∈ Finset.Icc h k := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hpow_eq : ∑ i : Fin t, ((x i : ℝ) ^ (h + d)) = ∑ i : Fin t, ((y i : ℝ) ^ (h + d)) := by
        have := hsum (h + d) hmem
        exact_mod_cast this
      rw [hpow_eq, sub_self]
    have hQ_abel : ∑ i : Fin t, Q.eval (x i : ℝ) - ∑ i : Fin t, Q.eval (y i : ℝ) =
        ∑ r ∈ Finset.range M, (N r : ℝ) * (Q.eval (w (r + 1)) - Q.eval (w r)) := by
      have hgroup : ∀ (f : Fin t → ℕ) (hf : ∀ i, f i ∈ S),
          ∑ i : Fin t, Q.eval (f i : ℝ) =
          ∑ m ∈ Finset.range M,
            ((if hm : m < M then (Finset.univ.filter (fun i : Fin t => f i = z ⟨m, hm⟩)).card else 0 : ℕ) : ℝ) *
              Q.eval (w (m + 1)) := by
        intro f hf
        rw [← Fin.sum_univ_eq_sum_range]
        have hfib := Finset.sum_fiberwise_of_maps_to
          (s := (Finset.univ : Finset (Fin t)))
          (t := (Finset.univ : Finset (Fin M)))
          (g := fun i => eS.symm ⟨f i, hf i⟩)
          (f := fun i => Q.eval (f i : ℝ))
          (fun i _ => Finset.mem_univ _)
        rw [← hfib]
        refine Finset.sum_congr rfl fun m _ => ?_
        have hfilt : Finset.univ.filter (fun i : Fin t => eS.symm ⟨f i, hf i⟩ = m) =
            Finset.univ.filter (fun i : Fin t => f i = z m) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro h
            have := congrArg (fun u => (eS u : ℕ)) h
            simpa [z] using this
          · intro h
            apply eS.injective
            rw [eS.apply_symm_apply]
            exact Subtype.ext h
        rw [hfilt]
        have hconst : ∀ i ∈ Finset.univ.filter (fun i : Fin t => f i = z m),
            Q.eval (f i : ℝ) = Q.eval (w (m.1 + 1)) := by
          intro i hi
          have hfi : f i = z m := (Finset.mem_filter.mp hi).2
          have hwm : w (m.1 + 1) = (z m : ℝ) := by simp [w, m.isLt]
          rw [hwm, hfi]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        simp [m.isLt]
      rw [hgroup x hx_mem, hgroup y hy_mem, ← Finset.sum_sub_distrib]
      have htele : ∀ m ∈ Finset.range M,
          ((a m : ℝ) - (b m : ℝ)) * Q.eval (w (m + 1)) =
          ∑ r ∈ Finset.range (m + 1), ((a m : ℝ) - (b m : ℝ)) * (Q.eval (w (r + 1)) - Q.eval (w r)) := by
        intro m _
        rw [← Finset.mul_sum, Finset.sum_range_sub (fun r => Q.eval (w r)) (m + 1)]
        have hQ0 : Q.eval (w 0) = 0 := by simpa [w] using shiftedAntideriv_eval_zero hh P
        rw [hQ0, sub_zero]
      have hsub : ∑ m ∈ Finset.range M,
            ((a m : ℝ) * Q.eval (w (m + 1)) - (b m : ℝ) * Q.eval (w (m + 1))) =
          ∑ m ∈ Finset.range M,
            ∑ r ∈ Finset.range (m + 1),
              ((a m : ℝ) - (b m : ℝ)) * (Q.eval (w (r + 1)) - Q.eval (w r)) := by
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [← sub_mul]
        exact htele m hm
      rw [hsub]
      have hswap :
          (∑ m ∈ Finset.range M, ∑ r ∈ Finset.range (m + 1),
            ((a m : ℝ) - (b m : ℝ)) * (Q.eval (w (r + 1)) - Q.eval (w r))) =
          (∑ r ∈ Finset.range M, ∑ m ∈ Finset.Ico r M,
            ((a m : ℝ) - (b m : ℝ)) * (Q.eval (w (r + 1)) - Q.eval (w r))) := by
        have h1 : ∀ m ∈ Finset.range M,
            ∑ r ∈ Finset.range (m + 1),
              ((a m : ℝ) - (b m : ℝ)) * (Q.eval (w (r + 1)) - Q.eval (w r)) =
            ∑ r ∈ Finset.range M,
              if r ≤ m then ((a m : ℝ) - (b m : ℝ)) * (Q.eval (w (r + 1)) - Q.eval (w r)) else 0 := by
          intro m hm
          rw [← Finset.sum_filter]
          congr 1
          ext r
          simp only [Finset.mem_range, Finset.mem_filter]
          have hm' := Finset.mem_range.mp hm
          omega
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← Finset.sum_filter]
        congr 1
        ext m
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        omega
      rw [hswap]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.sum_mul]
      congr 1
      have hNr_cast : (N r : ℝ) = ∑ m ∈ Finset.Ico r M, ((a m : ℝ) - (b m : ℝ)) := by
        dsimp [N]
        push_cast
        rfl
      exact hNr_cast.symm
    have hterm_pos : ∀ r ∈ Finset.range M, N r ≠ 0 →
        0 < (N r : ℝ) * (Q.eval (w (r + 1)) - Q.eval (w r)) := by
      intro r hr hNr
      have hrM : r < M := Finset.mem_range.mp hr
      have hr_nz : r ∈ nz := (hnz_mem r).mpr ⟨hrM, hNr⟩
      have hpar_raw := compressSign_filter_parity N nz hnz_ne hnz_pairwise r hr_nz
      have hpar : ((cuts.filter (fun c => decide (c < r))).length % 2 = 0) ↔
          (0 < N r ↔ bhead = true) := by
        simpa [cuts, bhead, decide_eq_true_eq] using hpar_raw
      have hw_lt : w r < w (r + 1) := hw_strict r (r + 1) (Nat.lt_succ_self r) (by omega)
      have hP_sign : ∀ u ∈ Set.Ioo (w r) (w (r + 1)),
          (0 < N r → 0 < P.eval u) ∧ (N r < 0 → P.eval u < 0) := by
        intro u hu
        have hevalP : P.eval u = σ * (cuts.map (fun c => u - w (c + 1))).prod := by
          simp only [P, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_list_prod,
            List.map_map]
          congr 2
          ext c
          simp [Function.comp]
        have hfac : ∀ c ∈ cuts, (c < r → 0 < u - w (c + 1)) ∧ (r ≤ c → u - w (c + 1) < 0) := by
          intro c hc
          have hcM : c < M := hreps_lt c (List.dropLast_subset _ hc)
          constructor
          · intro hcr
            have hle : w (c + 1) ≤ w r := by
              by_cases heq : c + 1 = r
              · rw [heq]
              · exact le_of_lt (hw_strict (c + 1) r (by omega) (by omega))
            linarith [hu.1]
          · intro hrc
            have hle : w (r + 1) ≤ w (c + 1) := by
              by_cases heq : r = c
              · rw [heq]
              · exact le_of_lt (hw_strict (r + 1) (c + 1) (by omega) (by omega))
            linarith [hu.2]
        rcases list_prod_sign_split cuts r (fun c => u - w (c + 1)) hfac with ⟨A, hA, hprod⟩
        rw [hevalP, hprod]
        exact sign_eval_helper bhead cuts.length
          (cuts.filter (fun c => decide (c < r))).length
          (cuts.filter (fun c => decide (¬ (c < r)))).length
          A hA (length_filter_lt_add_not_lt cuts r) (N r) hpar
      have hderiv : ∀ u : ℝ, deriv (fun x => Q.eval x) u = u ^ (h - 1) * P.eval u := by
        intro u
        have h1 : HasDerivAt (fun x => Q.eval x) ((Polynomial.derivative Q).eval u) u :=
          Q.hasDerivAt u
        rw [h1.deriv, shiftedAntideriv_derivative hh P, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_X]
      have hcont : ContinuousOn (fun x => Q.eval x) (Set.Icc (w r) (w (r + 1))) :=
        Q.continuous.continuousOn
      have hw0 : 0 ≤ w r := by
        cases r with
        | zero => simp [w]
        | succ r' =>
          have hr' : r' < M := by omega
          simp only [w, hr', dite_true]
          exact Nat.cast_nonneg _
      by_cases hpos : 0 < N r
      · have hmono : StrictMonoOn (fun x => Q.eval x) (Set.Icc (w r) (w (r + 1))) := by
          apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont
          intro u hu
          rw [interior_Icc] at hu
          rw [hderiv u]
          have hu_pos : 0 < u := lt_of_le_of_lt hw0 hu.1
          exact mul_pos (pow_pos hu_pos _) ((hP_sign u hu).1 hpos)
        have hQlt : Q.eval (w r) < Q.eval (w (r + 1)) :=
          hmono (Set.left_mem_Icc.mpr (le_of_lt hw_lt)) (Set.right_mem_Icc.mpr (le_of_lt hw_lt)) hw_lt
        have hNr_pos : (0 : ℝ) < (N r : ℝ) := by exact_mod_cast hpos
        exact mul_pos hNr_pos (sub_pos.mpr hQlt)
      · have hneg : N r < 0 := by omega
        have hanti : StrictAntiOn (fun x => Q.eval x) (Set.Icc (w r) (w (r + 1))) := by
          apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont
          intro u hu
          rw [interior_Icc] at hu
          rw [hderiv u]
          have hu_pos : 0 < u := lt_of_le_of_lt hw0 hu.1
          exact mul_neg_of_pos_of_neg (pow_pos hu_pos _) ((hP_sign u hu).2 hneg)
        have hQgt : Q.eval (w (r + 1)) < Q.eval (w r) :=
          hanti (Set.left_mem_Icc.mpr (le_of_lt hw_lt)) (Set.right_mem_Icc.mpr (le_of_lt hw_lt)) hw_lt
        have hNr_neg : (N r : ℝ) < 0 := by exact_mod_cast hneg
        exact mul_pos_of_neg_of_neg hNr_neg (sub_neg.mpr hQgt)
    have hsum_pos : 0 < ∑ r ∈ Finset.range M, (N r : ℝ) * (Q.eval (w (r + 1)) - Q.eval (w r)) := by
      rcases hN_all with ⟨r₀, hr₀, hNr₀⟩
      apply Finset.sum_pos'
      · intro r hr
        by_cases hNr : N r = 0
        · simp [hNr]
        · exact le_of_lt (hterm_pos r hr hNr)
      · exact ⟨r₀, Finset.mem_range.mpr hr₀, hterm_pos r₀ (Finset.mem_range.mpr hr₀) hNr₀⟩
    linarith

end TopCountProof

/-- Proof of `VKIncompleteCountTopStatement`: for `1 ≤ t`, `1 ≤ h ≤ k`, `t + h = k + 1`,
and `B ⊆ ℕ_{≥ 1}`, any `x, y ∈ B^t` with identical `t` consecutive power sums `h, …, k`
have the same multiset, so `x = y ∘ σ` for some permutation `σ : Equiv.Perm (Fin t)`.
Hence `J_{t,k,h}(B) ≤ t! · |B|^t ≤ k^t · |B|^t`. -/
theorem vk_incomplete_count_top : VKIncompleteCountTopStatement := by
  intro t k h B ht hh hhk hthk hB
  have hcard_nat : VKIncompleteCount t k h B ≤ k ^ t * B.card ^ t := by
    unfold VKIncompleteCount
    have hex : ∀ xy : { xy : (Fin t → B) × (Fin t → B) //
        ∀ j ∈ Finset.Icc h k,
          ∑ i : Fin t, ((xy.1 i : ℕ) ^ j) = ∑ i : Fin t, ((xy.2 i : ℕ) ^ j) },
        ∃ σ : Equiv.Perm (Fin t), xy.1.1 = xy.1.2 ∘ σ := by
      intro xy
      have hms : Finset.univ.val.map (fun i => (xy.1.1 i : ℕ)) =
          Finset.univ.val.map (fun i => (xy.1.2 i : ℕ)) :=
        multiset_eq_of_consecutive_power_sums ht hh hthk
          (fun i => (xy.1.1 i : ℕ)) (fun i => (xy.1.2 i : ℕ))
          (fun i => hB _ (xy.1.1 i).2) (fun i => hB _ (xy.1.2 i).2) xy.2
      rcases exists_perm_of_multiset_eq (fun i => (xy.1.1 i : ℕ)) (fun i => (xy.1.2 i : ℕ)) hms
        with ⟨σ, hσ⟩
      refine ⟨σ, ?_⟩
      funext i
      exact Subtype.ext (congrFun hσ i)
    let φ : { xy : (Fin t → B) × (Fin t → B) //
        ∀ j ∈ Finset.Icc h k,
          ∑ i : Fin t, ((xy.1 i : ℕ) ^ j) = ∑ i : Fin t, ((xy.2 i : ℕ) ^ j) } →
        Equiv.Perm (Fin t) × (Fin t → B) :=
      fun xy => (Classical.choose (hex xy), xy.1.2)
    have hφ_inj : Function.Injective φ := by
      intro u v huv
      have hσ : Classical.choose (hex u) = Classical.choose (hex v) :=
        congrArg (Prod.fst : Equiv.Perm (Fin t) × (Fin t → B) → Equiv.Perm (Fin t)) huv
      have hy : u.1.2 = v.1.2 :=
        congrArg (Prod.snd : Equiv.Perm (Fin t) × (Fin t → B) → (Fin t → B)) huv
      have hx : u.1.1 = v.1.1 := by
        rw [Classical.choose_spec (hex u), Classical.choose_spec (hex v), hσ, hy]
      exact Subtype.ext (Prod.ext hx hy)
    have hle : Fintype.card { xy : (Fin t → B) × (Fin t → B) //
        ∀ j ∈ Finset.Icc h k,
          ∑ i : Fin t, ((xy.1 i : ℕ) ^ j) = ∑ i : Fin t, ((xy.2 i : ℕ) ^ j) } ≤
        Fintype.card (Equiv.Perm (Fin t) × (Fin t → B)) :=
      Fintype.card_le_of_injective φ hφ_inj
    have hperm_card : Fintype.card (Equiv.Perm (Fin t) × (Fin t → B)) =
        t.factorial * B.card ^ t := by
      rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, Fintype.card_fun,
        Fintype.card_coe, Fintype.card_fin]
    have hfact_le : t.factorial ≤ k ^ t :=
      le_trans (Nat.factorial_le_pow t) (Nat.pow_le_pow_left (by omega : t ≤ k) t)
    calc Fintype.card { xy : (Fin t → B) × (Fin t → B) //
            ∀ j ∈ Finset.Icc h k,
              ∑ i : Fin t, ((xy.1 i : ℕ) ^ j) = ∑ i : Fin t, ((xy.2 i : ℕ) ^ j) }
        ≤ t.factorial * B.card ^ t := hperm_card ▸ hle
      _ ≤ k ^ t * B.card ^ t := Nat.mul_le_mul_right _ hfact_le
  exact_mod_cast hcard_nat

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
