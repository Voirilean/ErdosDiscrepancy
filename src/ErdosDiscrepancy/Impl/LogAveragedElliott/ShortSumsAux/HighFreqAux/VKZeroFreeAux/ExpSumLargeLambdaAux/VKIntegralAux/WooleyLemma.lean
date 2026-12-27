import Mathlib
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1600000

noncomputable section
open scoped BigOperators
open Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

private noncomputable instance subtypeFintypeOfFintype (α : Type*) [Fintype α] (P : α → Prop) :
    Fintype {x // P x} :=
  Fintype.ofInjective Subtype.val Subtype.val_injective

private noncomputable instance decPredClassical {α : Type*} (P : α → Prop) : DecidablePred P :=
  fun a => Classical.propDecidable (P a)

private def expToSym (n D : ℕ) (e : {e : Fin n →₀ ℕ // e.sum (fun _ k => k) ≤ D}) :
    Sym (Option (Fin n)) D := by
  classical
  let P : Option (Fin n) → ℕ := fun o =>
    match o with
    | none => D - e.1.sum (fun _ k => k)
    | some i => e.1 i
  have hsum : ∑ i : Option (Fin n), P i = D := by
    rw [Fintype.sum_option]
    simp only [P]
    have hsumf : e.1.sum (fun _ k => k) = ∑ i : Fin n, e.1 i := by
      rw [Finsupp.sum_fintype _ _ (by intro i; rfl)]
    have h2 : D - e.1.sum (fun _ k => k) + e.1.sum (fun _ k => k) = D :=
      Nat.sub_add_cancel e.2
    simpa [hsumf] using h2
  exact (Sym.equivNatSumOfFintype (Option (Fin n)) D).symm ⟨P, hsum⟩

private lemma expToSym_injective (n D : ℕ) :
    Function.Injective (expToSym n D) := by
  classical
  intro e f h
  apply Subtype.ext
  apply Finsupp.ext
  intro i
  have h' := congrArg (fun s : Sym (Option (Fin n)) D =>
    (Sym.equivNatSumOfFintype (Option (Fin n)) D s).1 (some i)) h
  simpa [expToSym] using h'

private instance expFintype (n D : ℕ) :
    Fintype {e : Fin n →₀ ℕ // e.sum (fun _ k => k) ≤ D} :=
  Fintype.ofInjective (expToSym n D) (expToSym_injective n D)

private def symToExp (n D : ℕ) (s : Sym (Option (Fin n)) D) :
    {e : Fin n →₀ ℕ // e.sum (fun _ k => k) ≤ D} := by
  classical
  let P : Option (Fin n) → ℕ := (Sym.equivNatSumOfFintype (Option (Fin n)) D s).1
  have hP : ∑ i : Option (Fin n), P i = D :=
    (Sym.equivNatSumOfFintype (Option (Fin n)) D s).2
  refine ⟨Finsupp.equivFunOnFinite.symm (fun i : Fin n => P (some i)), ?_⟩
  have hsum : ((Finsupp.equivFunOnFinite.symm (fun i : Fin n => P (some i)) : Fin n →₀ ℕ).sum
      (fun _ k => k)) = ∑ i : Fin n, P (some i) := by
    rw [Finsupp.sum_fintype _ _ (by intro i; rfl)]
    rfl
  rw [hsum]
  have h := hP
  rw [Fintype.sum_option] at h
  omega

private lemma symToExp_injective (n D : ℕ) :
    Function.Injective (symToExp n D) := by
  classical
  intro s t h
  apply (Sym.equivNatSumOfFintype (Option (Fin n)) D).injective
  apply Subtype.ext
  funext o
  have he := congrArg Subtype.val h
  have hsome : ∀ i : Fin n,
      (Sym.equivNatSumOfFintype (Option (Fin n)) D s).1 (some i) =
      (Sym.equivNatSumOfFintype (Option (Fin n)) D t).1 (some i) := by
    intro i
    have hi := congrArg (fun z : Fin n →₀ ℕ => z i) he
    simpa [symToExp] using hi
  cases o with
  | none =>
    have hs := (Sym.equivNatSumOfFintype (Option (Fin n)) D s).2
    have ht := (Sym.equivNatSumOfFintype (Option (Fin n)) D t).2
    rw [Fintype.sum_option] at hs ht
    have hsum_eq : ∑ i : Fin n, (Sym.equivNatSumOfFintype (Option (Fin n)) D s).1 (some i) =
        ∑ i : Fin n, (Sym.equivNatSumOfFintype (Option (Fin n)) D t).1 (some i) := by
      exact Finset.sum_congr rfl (fun i _ => hsome i)
    omega
  | some i => exact hsome i

lemma card_exponent_le (n D : ℕ) :
    Fintype.card {e : Fin n →₀ ℕ // e.sum (fun _ k => k) ≤ D}
      = Nat.choose (D + n) n := by
  classical
  have hSym : Fintype.card (Sym (Option (Fin n)) D) = Nat.choose (D + n) n := by
    have h := Sym.card_sym_eq_choose (α := Option (Fin n)) (k := D)
    rw [h]
    simp only [Fintype.card_option, Fintype.card_fin]
    rw [show n + 1 + D - 1 = D + n by omega]
    have hsym := Nat.choose_symm (Nat.le_add_left n D)
    have hsub : D + n - n = D := by omega
    rw [hsub] at hsym
    exact hsym
  apply le_antisymm
  · have h := Fintype.card_le_of_injective (expToSym n D) (expToSym_injective n D)
    rwa [hSym] at h
  · have h := Fintype.card_le_of_injective (symToExp n D) (symToExp_injective n D)
    rwa [hSym] at h

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

open Finset

variable {n : ℕ}

private def wt (d : Fin n → ℕ) (a : Fin n → ℕ) : ℕ := ∑ j, d j * a j

private def WType (d : Fin n → ℕ) (D M : ℕ) : Type :=
  {a : Fin n → Fin (D+1) // wt d (fun j => (a j).val) ≤ M}

private def PairType (d : Fin n → ℕ) (D B : ℕ) : Type :=
  {p : (Fin n → Fin (D+1)) × Fin (B+1) //
    wt d (fun j => (p.1 j).val) + (p.2).val ≤ D}

private instance (d : Fin n → ℕ) (D M : ℕ) : Fintype (WType d D M) := by
  classical
  unfold WType
  infer_instance

private instance (d : Fin n → ℕ) (D B : ℕ) : Fintype (PairType d D B) := by
  classical
  unfold PairType
  infer_instance

private lemma card_weighted_ge (d : Fin n → ℕ) (hd : ∀ j, 0 < d j) (D M : ℕ) (hMD : M ≤ D) :
    Nat.choose (M + n) n ≤ Fintype.card (WType d D M) * (∏ j, d j) := by
  classical
  let S := {e : Fin n →₀ ℕ // e.sum (fun _ k => k) ≤ M}
  let target := WType d D M × ((j : Fin n) → Fin (d j))
  have hcardTarget : Fintype.card target = Fintype.card (WType d D M) * (∏ j, d j) := by
    simp [target, Fintype.card_prod, Fintype.card_pi]
  let aOf : S → Fin n → Fin (D+1) := fun e j =>
    ⟨e.1 j / d j, by
      have h1 : e.1 j / d j ≤ e.1 j := by
        have hdj : 1 ≤ d j := hd j
        calc e.1 j / d j = (e.1 j / d j) * 1 := (mul_one _).symm
          _ ≤ (e.1 j / d j) * d j := Nat.mul_le_mul_left _ hdj
          _ ≤ e.1 j := Nat.div_mul_le_self _ _
      have h2 : e.1 j ≤ M := by
        have hle : e.1 j ≤ e.1.sum (fun _ k => k) := by
          rw [Finsupp.sum_fintype e.1 (fun i k => k) (by intro i; rfl)]
          exact Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
        omega
      omega⟩
  let rOf : S → (j : Fin n) → Fin (d j) := fun e j => ⟨e.1 j % d j, Nat.mod_lt _ (hd j)⟩
  let f : S → target := fun e =>
    ⟨⟨aOf e, by
      change wt d (fun j => (aOf e j).val) ≤ M
      simp only [wt, aOf]
      calc ∑ j, d j * (e.1 j / d j) ≤ ∑ j, e.1 j := by
            exact Finset.sum_le_sum (fun j _ => Nat.mul_div_le (e.1 j) (d j))
        _ = e.1.sum (fun _ k => k) :=
            (Finsupp.sum_fintype e.1 (fun i k => k) (by intro i; rfl)).symm
        _ ≤ M := e.2⟩, rOf e⟩
  have hf_inj : Function.Injective f := by
    intro e e' h
    have h1 : (f e).1 = (f e').1 := congrArg Prod.fst h
    have h2 : (f e).2 = (f e').2 := congrArg Prod.snd h
    have h1a : aOf e = aOf e' := congrArg Subtype.val h1
    have h2a : rOf e = rOf e' := h2
    apply Subtype.ext
    apply Finsupp.ext
    intro j
    have h1v : e.1 j / d j = e'.1 j / d j := by
      exact congrArg Fin.val (congrFun h1a j)
    have h2v : e.1 j % d j = e'.1 j % d j := by
      exact congrArg Fin.val (congrFun h2a j)
    calc e.1 j = d j * (e.1 j / d j) + e.1 j % d j := (Nat.div_add_mod (e.1 j) (d j)).symm
      _ = d j * (e'.1 j / d j) + e'.1 j % d j := by rw [h1v, h2v]
      _ = e'.1 j := Nat.div_add_mod (e'.1 j) (d j)
  have hcard := Fintype.card_le_of_injective f hf_inj
  have hcardS : Fintype.card S = Nat.choose (M + n) n := by
    change @Fintype.card {e : Fin n →₀ ℕ // e.sum (fun _ k => k) ≤ M}
      (expFintype n M) = _
    exact card_exponent_le n M
  rw [hcardS, hcardTarget] at hcard
  exact hcard

private lemma pair_card_ge (d : Fin n → ℕ) (D B M : ℕ) (hDB : M + B = D) :
    Fintype.card (WType d D M) * (B + 1) ≤ Fintype.card (PairType d D B) := by
  classical
  let f : WType d D M × Fin (B+1) → PairType d D B := fun p =>
    ⟨(p.1.1, p.2), by
      have hp := p.1.2
      have hb : p.2.val ≤ B := Nat.lt_succ_iff.mp p.2.isLt
      change wt d (fun j => (p.1.1 j).val) + p.2.val ≤ D
      omega⟩
  have hf : Function.Injective f := by
    intro p q h
    have hval : (p.1.1, p.2) = (q.1.1, q.2) := by
      simpa [f] using congrArg (Subtype.val : PairType d D B → _) h
    have hfst : p.1.1 = q.1.1 := by
      exact congrArg (fun z : (Fin n → Fin (D+1)) × Fin (B+1) => z.1) hval
    have hsnd : p.2 = q.2 := by
      exact congrArg (fun z : (Fin n → Fin (D+1)) × Fin (B+1) => z.2) hval
    exact Prod.ext (Subtype.ext hfst) hsnd
  have hcard := Fintype.card_le_of_injective f hf
  simpa [Fintype.card_prod] using hcard

private lemma one_add_pow_le_of_le_one (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (m : ℕ) :
    (1 + y) ^ m ≤ 1 + (((2 ^ m : ℕ) : ℝ) - 1) * y := by
  classical
  rw [show (1 + y) ^ m = (y + 1) ^ m by ring]
  rw [add_pow y 1 m]
  simp only [one_pow, mul_one]
  set k := m
  have hsum : (∑ i ∈ Finset.range (k + 1), y ^ i * (k.choose i : ℝ)) =
      (∑ i ∈ Finset.range k, y ^ (i + 1) * (k.choose (i + 1) : ℝ)) + 1 := by
    rw [Finset.sum_range_succ']
    simp
  rw [hsum]
  have hbound : ∑ i ∈ Finset.range k, y ^ (i + 1) * (k.choose (i + 1) : ℝ) ≤
      ∑ i ∈ Finset.range k, y * (k.choose (i + 1) : ℝ) := by
    refine Finset.sum_le_sum (fun i hi => ?_)
    have hpow : y ^ (i + 1) ≤ y := by
      rw [pow_succ']
      exact mul_le_of_le_one_right hy0 (pow_le_one₀ hy0 hy1)
    have hnonneg : (0 : ℝ) ≤ (k.choose (i + 1) : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_right hpow hnonneg
  have hsumchoose : ∑ i ∈ Finset.range k, (k.choose (i + 1) : ℝ) = (((2 ^ k : ℕ) : ℝ) - 1) := by
    have h := Nat.sum_range_choose k
    have hR : (∑ m ∈ Finset.range (k + 1), (k.choose m : ℝ)) = ((2 ^ k : ℕ) : ℝ) := by
      exact_mod_cast h
    rw [Finset.sum_range_succ'] at hR
    simp only [Nat.choose_zero_right, Nat.cast_one] at hR
    calc ∑ i ∈ Finset.range k, (k.choose (i + 1) : ℝ)
        = (∑ i ∈ Finset.range k, (k.choose (i + 1) : ℝ)) + 1 - 1 := by ring
      _ = ((2 ^ k : ℕ) : ℝ) - 1 := by rw [hR]
  calc (∑ i ∈ Finset.range k, y ^ (i + 1) * (k.choose (i + 1) : ℝ)) + 1
      ≤ (∑ i ∈ Finset.range k, y * (k.choose (i + 1) : ℝ)) + 1 := by linarith
    _ = y * (∑ i ∈ Finset.range k, (k.choose (i + 1) : ℝ)) + 1 := by
          rw [Finset.mul_sum]
    _ = 1 + (((2 ^ k : ℕ) : ℝ) - 1) * y := by
          rw [hsumchoose]; ring

private def DB (n B : ℕ) : ℕ := B * (2 ^ n - 1) * (B + n) + B - 1

private lemma choose_binom_lt (n B : ℕ) (hn : 1 ≤ n) (hB : 1 ≤ B) :
    B * Nat.choose (DB n B + n) n < (B + 1) * Nat.choose (DB n B - B + n) n := by
  classical
  set T : ℕ := B * (2 ^ n - 1) * (B + n) with hTdef
  set M : ℕ := T - 1 with hMdef
  set C : ℕ := B + n - 1 with hCdef
  have hpow2 : 1 ≤ 2 ^ n - 1 := by
    have h2 : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    omega
  have h2n1 : (1 : ℕ) ≤ 2 ^ n := by omega
  have hTpos : 0 < T := by
    have : 0 < B * (2 ^ n - 1) * (B + n) := by positivity
    simpa [hTdef] using this
  have hM1 : M + 1 = T := by omega
  have hD : DB n B = M + B := by
    simp only [DB, hMdef, hTdef]
    omega
  have hC_lt : C < B + n := by omega
  have hTreal : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hTpos
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hB
  have hTcast : (T : ℝ) = (B : ℝ) * (((2 ^ n : ℕ) : ℝ) - 1) * ((B + n : ℕ) : ℝ) := by
    rw [hTdef]
    push_cast [Nat.cast_sub h2n1]
    ring
  have hpowpos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) - 1 := by
    have hnat : (0 : ℕ) < 2 ^ n - 1 := by omega
    have h1 : (0 : ℝ) < ((2 ^ n - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_sub h2n1] at h1
    simpa using h1
  set y : ℝ := (C : ℝ) / (T : ℝ) with hydef
  have hy0 : 0 ≤ y := div_nonneg (Nat.cast_nonneg _) (le_of_lt hTreal)
  have hCT_lt : (C : ℝ) < (T : ℝ) := by
    have hCn : (C : ℝ) < ((B + n : ℕ) : ℝ) := by exact_mod_cast hC_lt
    have hBT : ((B + n : ℕ) : ℝ) ≤ (T : ℝ) := by
      have hprod : 0 < B * (2 ^ n - 1) := by
        have : 0 < 2 ^ n - 1 := by omega
        positivity
      have h1 : B + n ≤ B * (2 ^ n - 1) * (B + n) := by
        simpa using Nat.le_mul_of_pos_left (B + n) hprod
      have h2 : B * (2 ^ n - 1) * (B + n) = T := by rw [hTdef]
      rw [h2] at h1
      exact_mod_cast h1
    exact hCn.trans_le hBT
  have hy1 : y ≤ 1 := by
    rw [hydef, div_le_one hTreal]
    exact le_of_lt hCT_lt
  have hDn : (DB n B + n : ℕ) = T + C := by
    have : DB n B = T + B - 1 := by simp [DB, hTdef]
    omega
  have hM1' : (DB n B - B + n + 1 - n : ℕ) = M + 1 := by
    simp only [hD]; omega
  have hkey : (B : ℝ) * ((DB n B + n : ℕ) : ℝ) ^ n <
      (B + 1 : ℝ) * (((DB n B - B + n + 1 - n : ℕ) : ℝ) ^ n) := by
    have hDncast : ((DB n B + n : ℕ) : ℝ) = (T : ℝ) + (C : ℝ) := by
      exact_mod_cast hDn
    have hMncast : ((DB n B - B + n + 1 - n : ℕ) : ℝ) = (T : ℝ) := by
      rw [hM1']; exact_mod_cast hM1
    rw [hDncast, hMncast]
    have h1 : ((T : ℝ) + (C : ℝ)) ^ n = (T : ℝ) ^ n * (1 + y) ^ n := by
      have hTeq : (T : ℝ) + (C : ℝ) = (T : ℝ) * (1 + y) := by
        rw [hydef]; field_simp [ne_of_gt hTreal]
      rw [hTeq, mul_pow]
    have hb := one_add_pow_le_of_le_one y hy0 hy1 n
    have h2 : (1 : ℝ) + (((2 ^ n : ℕ) : ℝ) - 1) * y < (B + 1 : ℝ) / (B : ℝ) := by
      have hpart : (((2 ^ n : ℕ) : ℝ) - 1) * y =
          (C : ℝ) / ((B : ℝ) * ((B : ℝ) + (n : ℝ))) := by
        rw [hydef, hTcast]
        push_cast
        have hBne : (B : ℝ) ≠ 0 := ne_of_gt hBpos
        have hpowne : (2 : ℝ) ^ n - 1 ≠ 0 := by
          have hpp : (0:ℝ) < (2:ℝ)^n - 1 := by
            have := hpowpos
            push_cast at this
            exact this
          exact ne_of_gt hpp
        have hBnne : (B : ℝ) + (n : ℝ) ≠ 0 := by positivity
        field_simp [hBne, hpowne, hBnne]
        ring
      have hpart' : (((2 ^ n : ℕ) : ℝ) - 1) * y =
          (C : ℝ) / ((B : ℝ) * ((B + n : ℕ) : ℝ)) := by
        rw [hpart]; push_cast; rfl
      rw [hpart']
      have hlt : (C : ℝ) / ((B : ℝ) * ((B + n : ℕ) : ℝ)) < (1 : ℝ) / (B : ℝ) := by
        rw [div_lt_div_iff₀ (by positivity) hBpos]
        have hCn : (C : ℝ) < ((B + n : ℕ) : ℝ) := by exact_mod_cast hC_lt
        nlinarith
      have hstep : 1 + (C : ℝ) / ((B : ℝ) * ((B + n : ℕ) : ℝ)) < 1 + (1 : ℝ) / (B : ℝ) := by
        linarith
      have hEq : 1 + (1 : ℝ) / (B : ℝ) = (B + 1 : ℝ) / (B : ℝ) := by field_simp
      rwa [hEq] at hstep
    have hTpow : (0 : ℝ) < (T : ℝ) ^ n := pow_pos hTreal n
    calc (B : ℝ) * (((T : ℝ) + (C : ℝ)) ^ n)
        = (B : ℝ) * ((T : ℝ) ^ n * (1 + y) ^ n) := by rw [h1]
      _ ≤ (B : ℝ) * ((T : ℝ) ^ n * (1 + (((2 ^ n : ℕ) : ℝ) - 1) * y)) := by
          have := mul_le_mul_of_nonneg_left hb (pow_nonneg (le_of_lt hTreal) n)
          exact mul_le_mul_of_nonneg_left this (le_of_lt hBpos)
      _ < (B : ℝ) * ((T : ℝ) ^ n * ((B + 1 : ℝ) / (B : ℝ))) := by
          apply mul_lt_mul_of_pos_left _ hBpos
          exact mul_lt_mul_of_pos_left h2 hTpow
      _ = (B + 1 : ℝ) * (T : ℝ) ^ n := by
          field_simp [ne_of_gt hBpos]; ring
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  have hC1_le : ((Nat.choose (DB n B + n) n : ℕ) : ℝ) ≤
      ((DB n B + n : ℕ) : ℝ)^n / (n.factorial : ℝ) := by
    simpa using (Nat.choose_le_pow_div (α := ℝ) n (DB n B + n))
  have hC0_ge : (((DB n B - B + n + 1 - n : ℕ) : ℝ)^n) / (n.factorial : ℝ) ≤
      ((Nat.choose (DB n B - B + n) n : ℕ) : ℝ) := by
    have h := Nat.pow_le_choose (α := ℝ) n (DB n B - B + n)
    simpa using h
  have hnat : ((B * Nat.choose (DB n B + n) n : ℕ) : ℝ) <
      (((B + 1) * Nat.choose (DB n B - B + n) n : ℕ) : ℝ) := by
    push_cast
    calc (B : ℝ) * (Nat.choose (DB n B + n) n : ℝ)
        ≤ (B : ℝ) * (((DB n B + n : ℕ) : ℝ)^n / (n.factorial : ℝ)) := by
          exact mul_le_mul_of_nonneg_left hC1_le (le_of_lt hBpos)
      _ = ((B : ℝ) * ((DB n B + n : ℕ) : ℝ)^n) / (n.factorial : ℝ) := by ring
      _ < ((B + 1 : ℝ) * (((DB n B - B + n + 1 - n : ℕ) : ℝ)^n)) / (n.factorial : ℝ) := by
          gcongr
      _ ≤ ((B + 1 : ℝ) * (Nat.choose (DB n B - B + n) n : ℝ)) := by
          have h := mul_le_mul_of_nonneg_left hC0_ge (by positivity : (0:ℝ) ≤ (B+1:ℝ))
          calc ((B + 1 : ℝ) * (((DB n B - B + n + 1 - n : ℕ) : ℝ)^n)) / (n.factorial : ℝ)
              = (B + 1 : ℝ) * ((((DB n B - B + n + 1 - n : ℕ) : ℝ)^n) / (n.factorial : ℝ)) := by ring
            _ ≤ (B + 1 : ℝ) * (Nat.choose (DB n B - B + n) n : ℝ) := h
  exact_mod_cast hnat


-- total degree helper lemmas
private lemma totalDegree_sum_le {σ : Type*} {R : Type*} [CommSemiring R]
    {ι : Type*} (t : Finset ι) (f : ι → MvPolynomial σ R) (e : ι → ℕ)
    (h : ∀ i ∈ t, (f i).totalDegree ≤ e i) :
    (∑ i ∈ t, f i).totalDegree ≤ t.sup e := by
  classical
  revert h
  refine Finset.induction_on t ?_ ?_
  · intro h; simp
  · intro a s ha ih h
    rw [Finset.sum_insert ha]
    refine (MvPolynomial.totalDegree_add _ _).trans ?_
    have hac : (f a).totalDegree ≤ e a := h a (by simp)
    have htc : (∑ i ∈ s, f i).totalDegree ≤ s.sup e := ih (fun i hi => h i (by simp [hi]))
    rw [Finset.sup_insert]
    exact max_le (le_trans hac (le_max_left _ _)) (le_trans htc (le_max_right _ _))

private lemma totalDegree_prod_le {σ : Type*} {R : Type*} [CommSemiring R]
    {ι : Type*} (t : Finset ι) (f : ι → MvPolynomial σ R) (e : ι → ℕ)
    (h : ∀ i ∈ t, (f i).totalDegree ≤ e i) :
    (∏ i ∈ t, f i).totalDegree ≤ ∑ i ∈ t, e i := by
  classical
  revert h
  refine Finset.induction_on t ?_ ?_
  · intro h; simp
  · intro a s ha ih h
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    exact add_le_add (h a (by simp)) (ih (fun i hi => h i (by simp [hi])))

private lemma totalDegree_diag_le {K : Type*} [Field K] {n : ℕ}
    (F : Polynomial K) (hn : 1 ≤ n) :
    (∑ i : Fin n, F.eval₂ MvPolynomial.C (MvPolynomial.X i)).totalDegree ≤ F.natDegree := by
  classical
  refine (totalDegree_sum_le Finset.univ
    (fun i : Fin n => F.eval₂ MvPolynomial.C (MvPolynomial.X i))
    (fun _ => F.natDegree) (fun i _ => ?_)).trans ?_
  · change (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X i) F).totalDegree ≤ F.natDegree
    rw [Polynomial.eval₂_eq_sum_range]
    refine (totalDegree_sum_le (Finset.range (F.natDegree + 1))
      (fun k => (MvPolynomial.C (F.coeff k) : MvPolynomial (Fin n) K) * (MvPolynomial.X i) ^ k)
      (fun k => k) (fun k hk => ?_)).trans ?_
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have hc : (MvPolynomial.C (F.coeff k) : MvPolynomial (Fin n) K).totalDegree = 0 := by simp
      have hx : ((MvPolynomial.X i : MvPolynomial (Fin n) K) ^ k).totalDegree = k := by simp
      simp only [hc, zero_add]
      exact le_of_eq hx
    · refine Finset.sup_le (fun k hk => ?_)
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  · exact Finset.sup_le (fun _ _ => le_rfl)

private lemma finrank_restrictTotalDegree_le (K : Type*) [Field K] (n D : ℕ) :
    Module.finrank K (MvPolynomial.restrictTotalDegree (Fin n) K D) ≤ Nat.choose (D + n) n := by
  classical
  rw [show MvPolynomial.restrictTotalDegree (Fin n) K D =
      MvPolynomial.restrictSupport K {e : Fin n →₀ ℕ | e.sum (fun _ k => k) ≤ D} from rfl]
  rw [Module.finrank_eq_nat_card_basis (MvPolynomial.basisRestrictSupport K _)]
  change Nat.card {e : Fin n →₀ ℕ // e.sum (fun _ k => k) ≤ D} ≤ _
  rw [Nat.card_eq_fintype_card]
  exact le_of_eq (card_exponent_le n D)

private lemma card_pair_gt_choose (n : ℕ) (hn : 1 ≤ n) (d : Fin n → ℕ)
    (hd : ∀ j, 0 < d j) :
    Nat.choose (DB n (∏ j, d j) + n) n <
      Fintype.card (PairType d (DB n (∏ j, d j)) (∏ j, d j)) := by
  classical
  let B : ℕ := ∏ j, d j
  let D : ℕ := DB n B
  let M : ℕ := D - B
  change Nat.choose (D + n) n < Fintype.card (PairType d D B)
  have hB1 : 1 ≤ B := by
    dsimp [B]
    exact Finset.prod_pos (fun j _ => hd j)
  have hpow2 : 1 ≤ 2 ^ n - 1 := by
    have h2 : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    omega
  have hpowpos : 0 < 2 ^ n - 1 := by omega
  have hBnpos : 0 < B + n := by omega
  have hX1 : 1 ≤ (2 ^ n - 1) * (B + n) := Nat.mul_pos hpowpos hBnpos
  have hBX : B ≤ B * ((2 ^ n - 1) * (B + n)) := by
    have := Nat.mul_le_mul_left B hX1
    simpa using this
  have hBX' : B ≤ B * (2 ^ n - 1) * (B + n) := by
    calc B ≤ B * ((2 ^ n - 1) * (B + n)) := hBX
      _ = B * (2 ^ n - 1) * (B + n) := by ring
  have hB_le_D : B ≤ D := by
    dsimp [D, DB]
    omega
  have hDB_eq : M + B = D := by
    dsimp [M]
    exact Nat.sub_add_cancel hB_le_D
  have h1 : B * Nat.choose (D + n) n < (B + 1) * Nat.choose (M + n) n := by
    dsimp [D, M, DB]
    exact choose_binom_lt n B hn hB1
  have h2 : Nat.choose (M + n) n ≤ Fintype.card (WType d D M) * B := by
    dsimp [M, D, B]
    exact card_weighted_ge d hd (DB n (∏ j, d j)) _ (Nat.sub_le _ _)
  have h3 : Fintype.card (WType d D M) * (B + 1) ≤ Fintype.card (PairType d D B) :=
    pair_card_ge d D B M hDB_eq
  have hmul : B * Nat.choose (D + n) n < B * (Fintype.card (WType d D M) * (B + 1)) := by
    calc B * Nat.choose (D + n) n
        < (B + 1) * Nat.choose (M + n) n := h1
      _ ≤ (B + 1) * (Fintype.card (WType d D M) * B) := Nat.mul_le_mul_left _ h2
      _ = B * (Fintype.card (WType d D M) * (B + 1)) := by ring
  have hlt : Nat.choose (D + n) n < Fintype.card (WType d D M) * (B + 1) :=
    Nat.lt_of_mul_lt_mul_left hmul
  exact hlt.trans_le h3

private lemma exists_eliminant_relation
    (K : Type*) [Field K] (n : ℕ) (hn : 1 ≤ n)
    (G : Fin n → MvPolynomial (Fin n) K) (d : Fin n → ℕ)
    (hd : ∀ j, 0 < d j) (hG : ∀ j, (G j).totalDegree ≤ d j)
    (L : MvPolynomial (Fin n) K) (hLdeg : L.totalDegree ≤ 1) :
    let B := ∏ j, d j
    let D := DB n B
    ∃ (s : Finset (PairType d D B)) (g : PairType d D B → K),
      (∃ p ∈ s, g p ≠ 0) ∧
      (∑ p ∈ s, g p • ((∏ j, (G j) ^ ((p.1.1 j).val)) *
          L ^ (p.1.2).val)) = 0 := by
  classical
  intro B D
  let V := MvPolynomial.restrictTotalDegree (Fin n) K D
  haveI : Module.Finite K V := inferInstance
  let P : PairType d D B → V := fun p =>
    ⟨(∏ j, (G j) ^ ((p.1.1 j).val)) * L ^ (p.1.2).val, by
      rw [MvPolynomial.mem_restrictTotalDegree]
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have hprod : (∏ j, (G j) ^ ((p.1.1 j).val)).totalDegree ≤
          ∑ j, d j * (p.1.1 j).val := by
        refine totalDegree_prod_le Finset.univ _ (fun j => d j * (p.1.1 j).val) (fun j _ => ?_)
        calc ((G j) ^ ((p.1.1 j).val)).totalDegree
            ≤ ((p.1.1 j).val) * (G j).totalDegree := MvPolynomial.totalDegree_pow _ _
          _ ≤ ((p.1.1 j).val) * d j := Nat.mul_le_mul_left _ (hG j)
          _ = d j * (p.1.1 j).val := by ring
      have hLpow : (L ^ (p.1.2).val).totalDegree ≤ (p.1.2).val := by
        refine (MvPolynomial.totalDegree_pow L _).trans ?_
        calc (p.1.2).val * L.totalDegree ≤ (p.1.2).val * 1 :=
              Nat.mul_le_mul_left _ hLdeg
          _ = (p.1.2).val := by ring
      have hp := p.2
      change wt d (fun j => (p.1.1 j).val) + (p.1.2).val ≤ D at hp
      dsimp [wt] at hp
      omega⟩
  have hnotLI : ¬ LinearIndependent K (fun p : PairType d D B => (P p : V)) := by
    intro hLI
    have hcard := LinearIndependent.fintype_card_le_finrank hLI
    have hfin : Module.finrank K V ≤ Nat.choose (D + n) n :=
      finrank_restrictTotalDegree_le K n D
    have hgt : Nat.choose (D + n) n < Fintype.card (PairType d D B) := by
      dsimp [B, D]
      exact card_pair_gt_choose n hn d hd
    omega
  rw [not_linearIndependent_iff] at hnotLI
  obtain ⟨s, g, hrel, p0, hp0, hgne⟩ := hnotLI
  refine ⟨s, g, ⟨p0, hp0, hgne⟩, ?_⟩
  have hrel' := congrArg (fun z : V => (z : MvPolynomial (Fin n) K)) hrel
  simpa [P] using hrel'



private lemma C_mul_X_pow_pow {R : Type*} [CommRing R] (v : R) (M n : ℕ) :
    (Polynomial.C v * Polynomial.X ^ M : Polynomial R) ^ n =
      Polynomial.C (v ^ n) * Polynomial.X ^ (M * n) := by
  rw [mul_pow, ← pow_mul, Polynomial.C_pow]

private lemma coeff_eval_C_mul_X_pow {R : Type*} [CommRing R]
    (g : Polynomial (Polynomial R)) (v : R) (M : ℕ) (hM : 1 ≤ M) :
    (g.eval (Polynomial.C v * Polynomial.X ^ M)).coeff M
      = (g.coeff 0).coeff M + v * (g.coeff 1).coeff 0 := by
  classical
  set N : ℕ := max (g.natDegree + 1) 2 with hN
  have hNge2 : 2 ≤ N := le_max_right _ _
  have hdeg : g.natDegree < N := by
    have : g.natDegree + 1 ≤ N := le_max_left _ _
    omega
  rw [Polynomial.eval_eq_sum_range' hdeg]
  rw [Polynomial.finset_sum_coeff]
  let h : ℕ → R := fun i => (g.coeff i * (Polynomial.C v * Polynomial.X ^ M) ^ i).coeff M
  have hsplit : (∑ i ∈ Finset.range N, h i) = h 0 + h 1 +
      ∑ i ∈ Finset.range (N - 2), h (i + 2) := by
    have hN2 : N = 2 + (N - 2) := by omega
    conv_lhs => rw [hN2]
    rw [Finset.sum_range_add]
    have h2 : ∑ i ∈ Finset.range 2, h i = h 0 + h 1 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
    rw [h2]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    rw [Nat.add_comm]
  rw [hsplit]
  have hzero : ∑ i ∈ Finset.range (N - 2), h (i + 2) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hi2 : 2 ≤ i + 2 := by omega
    dsimp [h]
    rw [C_mul_X_pow_pow]
    rw [show g.coeff (i + 2) * (Polynomial.C (v ^ (i + 2)) *
        Polynomial.X ^ (M * (i + 2))) =
        (g.coeff (i + 2) * Polynomial.C (v ^ (i + 2))) *
        Polynomial.X ^ (M * (i + 2)) by ring]
    rw [Polynomial.coeff_mul_X_pow']
    have hnot : ¬ M * (i + 2) ≤ M := by nlinarith
    simp [hnot]
  rw [hzero, add_zero]
  have h0 : h 0 = (g.coeff 0).coeff M := by
    dsimp [h]; simp
  have h1 : h 1 = v * (g.coeff 1).coeff 0 := by
    dsimp [h]
    simp only [pow_one]
    rw [show g.coeff 1 * (Polynomial.C v * Polynomial.X ^ M) =
        (g.coeff 1 * Polynomial.C v) * Polynomial.X ^ M by ring]
    rw [Polynomial.coeff_mul_X_pow']
    simp
    ring
  rw [h0, h1]


private lemma coeff_eval₂_add_C_mul_X_pow
    {K R : Type*} [Field K] [CommRing R] (ι : K →+* R)
    (f : Polynomial K) (a : Polynomial R) (v : R) (M : ℕ) (hM : 1 ≤ M) :
    (Polynomial.eval₂ (Polynomial.C.comp ι)
        (a + Polynomial.C v * Polynomial.X ^ M) f).coeff M
      = (Polynomial.eval₂ (Polynomial.C.comp ι) a f).coeff M
        + v * (Polynomial.eval₂ (Polynomial.C.comp ι) a (Polynomial.derivative f)).coeff 0 := by
  classical
  let P : K →+* Polynomial R := Polynomial.C.comp ι
  let fA : Polynomial (Polynomial R) := f.map P
  let b : Polynomial R := Polynomial.C v * Polynomial.X ^ M
  have h_eval : Polynomial.eval₂ P (a + b) f = fA.eval (a + b) := by
    rw [Polynomial.eval_map]
  rw [h_eval]
  let g : Polynomial (Polynomial R) := Polynomial.taylor a fA
  have h_taylor : fA.eval (a + b) = g.eval b := by
    dsimp [g]
    rw [Polynomial.taylor_eval, add_comm]
  rw [h_taylor]
  have hcoeff := coeff_eval_C_mul_X_pow g v M hM
  dsimp [b] at hcoeff ⊢
  rw [hcoeff]
  have h0 : g.coeff 0 = Polynomial.eval₂ P a f := by
    dsimp [g, fA]
    rw [Polynomial.taylor_coeff, Polynomial.hasseDeriv_zero]
    exact Polynomial.eval_map P a
  have h1 : g.coeff 1 = Polynomial.eval₂ P a (Polynomial.derivative f) := by
    dsimp [g, fA]
    rw [Polynomial.taylor_coeff, Polynomial.hasseDeriv_one, Polynomial.derivative_map,
      Polynomial.eval_map]
  rw [h0, h1]

private lemma coeff_zero_eval₂_eq
    {K R : Type*} [Field K] [CommRing R] (ι : K →+* R)
    (q : Polynomial K) (a : Polynomial R) (z : K) (ha : a.coeff 0 = ι z) :
    (Polynomial.eval₂ (Polynomial.C.comp ι) a q).coeff 0 = ι (q.eval z) := by
  classical
  let P : K →+* Polynomial R := Polynomial.C.comp ι
  rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range]
  rw [Polynomial.finset_sum_coeff]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hc0 : (P (q.coeff k) * a ^ k).coeff 0 =
      (P (q.coeff k)).coeff 0 * (a ^ k).coeff 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.coeff_zero_eq_eval_zero]
    simp [Polynomial.eval_mul, Polynomial.eval_pow]
  rw [hc0]
  have hpow0 : (a ^ k).coeff 0 = (ι z) ^ k := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    have hz : Polynomial.eval 0 a = a.coeff 0 := by rw [Polynomial.coeff_zero_eq_eval_zero]
    rw [Polynomial.eval_pow, hz, ha]
  have hP0 : (P (q.coeff k)).coeff 0 = ι (q.coeff k) := by
    dsimp [P]
    simp
  rw [hP0, hpow0, map_mul, map_pow]


private lemma eval₂_powerSeries_coe
    {K R : Type*} [Field K] [CommRing R] (ι : K →+* R)
    (F : Polynomial K) (b : Polynomial R) :
    Polynomial.eval₂ (((PowerSeries.C (R := R)).comp ι)) (b : PowerSeries R) F =
      ((Polynomial.eval₂ (Polynomial.C.comp ι) b F : Polynomial R) : PowerSeries R) := by
  classical
  have hcomp : (Polynomial.coeToPowerSeries.ringHom (R := R)).comp (Polynomial.C.comp ι) =
      ((PowerSeries.C (R := R)).comp ι) := by
    apply RingHom.ext
    intro a
    exact Polynomial.coe_C (ι a)
  have h := Polynomial.hom_eval₂ F (Polynomial.C.comp ι)
    (Polynomial.coeToPowerSeries.ringHom (R := R)) b
  rw [hcomp] at h
  simpa using h.symm

private lemma eval₂_powerSeries_coeff_eq
    {K R : Type*} [Field K] [CommRing R] (ι : K →+* R)
    (F : Polynomial K) (a : PowerSeries R) (b : Polynomial R) (N : ℕ)
    (h : ∀ k ≤ N, PowerSeries.coeff R k a = b.coeff k) :
    ∀ k ≤ N, PowerSeries.coeff R k (F.eval₂ (((PowerSeries.C (R := R)).comp ι)) a) =
      (Polynomial.eval₂ (Polynomial.C.comp ι) b F).coeff k := by
  classical
  have hdvd : (PowerSeries.X : PowerSeries R) ^ (N + 1) ∣ (a - (b : PowerSeries R)) := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    have hmb : PowerSeries.coeff R m (b : PowerSeries R) = b.coeff m := by
      simpa using (Polynomial.coeff_coe (R := R) b m)
    have hmN : m ≤ N := by omega
    simp [h m hmN, hmb]
  let Fp : Polynomial (PowerSeries R) :=
    F.map (((PowerSeries.C (R := R)).comp ι))
  have hdiv := Polynomial.sub_dvd_eval_sub a (b : PowerSeries R) Fp
  have hXdiv : (PowerSeries.X : PowerSeries R) ^ (N + 1) ∣
      Polynomial.eval a Fp - Polynomial.eval (b : PowerSeries R) Fp :=
    hdvd.trans hdiv
  have hcoeff := (PowerSeries.X_pow_dvd_iff.mp hXdiv)
  intro k hk
  have hdiff : PowerSeries.coeff R k (Polynomial.eval a Fp) -
      PowerSeries.coeff R k (Polynomial.eval (b : PowerSeries R) Fp) = 0 := by
    rw [← map_sub]
    exact hcoeff k (by omega)
  have hdiff' : PowerSeries.coeff R k (Polynomial.eval a Fp) =
      PowerSeries.coeff R k (Polynomial.eval (b : PowerSeries R) Fp) := sub_eq_zero.mp hdiff
  have h1 : Polynomial.eval a Fp = F.eval₂ (((PowerSeries.C (R := R)).comp ι)) a := by
    dsimp [Fp]
    exact Polynomial.eval_map (((PowerSeries.C (R := R)).comp ι)) a
  have h2 : Polynomial.eval (b : PowerSeries R) Fp =
      ((Polynomial.eval₂ (Polynomial.C.comp ι) b F : Polynomial R) : PowerSeries R) := by
    dsimp [Fp]
    rw [Polynomial.eval_map]
    exact eval₂_powerSeries_coe ι F b
  rw [h1, h2] at hdiff'
  rw [hdiff']
  exact Polynomial.coeff_coe (R := R) (Polynomial.eval₂ (Polynomial.C.comp ι) b F) k


private lemma exists_formal_solution
    {K R : Type*} [Field K] [CommRing R] (ι : K →+* R)
    (n : ℕ) (F : Fin n → Polynomial K) (z : Fin n → K) (m : Fin n → K)
    (c : Fin n → R)
    (hz : ∀ j, ∑ i, (F j).eval (z i) = m j)
    (hdet : (Matrix.of fun j i => (F j).derivative.eval (z i)).det ≠ 0) :
    ∃ y : Fin n → PowerSeries R,
      (∀ i, PowerSeries.coeff R 0 (y i) = ι (z i)) ∧
      (∀ j, ∑ i, (F j).eval₂ ((PowerSeries.C (R:=R)).comp ι) (y i) =
        PowerSeries.C (R:=R) (ι (m j)) +
          PowerSeries.X * PowerSeries.C (R:=R) (c j)) := by
  classical
  let P : K →+* Polynomial R := Polynomial.C.comp ι
  let Pps : K →+* PowerSeries R := (PowerSeries.C (R:=R)).comp ι
  let M0 : Matrix (Fin n) (Fin n) K := Matrix.of fun j i => (F j).derivative.eval (z i)
  have hM0det : M0.det ≠ 0 := by simpa [M0] using hdet
  haveI : Invertible M0.det := invertibleOfNonzero hM0det
  haveI : Invertible M0 := Matrix.invertibleOfDetInvertible M0
  let ν : Matrix (Fin n) (Fin n) K := M0⁻¹
  have hνM : ν * M0 = 1 := by dsimp [ν]; exact Matrix.inv_mul_of_invertible M0
  have hMν : M0 * ν = 1 := by dsimp [ν]; exact Matrix.mul_inv_of_invertible M0
  let targetCoeff : ℕ → Fin n → R := fun k j =>
    if k = 0 then ι (m j) else if k = 1 then c j else 0
  let newcoef : ℕ → (Fin n → Polynomial R) → Fin n → R := fun N uN i =>
    ∑ j : Fin n, ι (ν i j) *
      ((if N = 0 then c j else 0) -
        (∑ l : Fin n, Polynomial.eval₂ P (uN l) (F j)).coeff (N+1))
  let base : Fin n → Polynomial R := fun i => Polynomial.C (ι (z i))
  let step : ℕ → (Fin n → Polynomial R) → Fin n → Polynomial R :=
    fun N prev i => prev i + Polynomial.C (newcoef N prev i) * Polynomial.X ^ (N+1)
  let u : ℕ → Fin n → Polynomial R := fun N => Nat.rec base step N
  have hu_succ : ∀ N i, u (N+1) i = u N i +
      Polynomial.C (newcoef N (u N) i) * Polynomial.X ^ (N+1) := by
    intro N i; rfl
  have hhigh : ∀ N i k, N < k → (u N i).coeff k = 0 := by
    intro N
    induction N with
    | zero =>
        intro i k hk
        change (Polynomial.C (ι (z i))).coeff k = 0
        rw [Polynomial.coeff_C]
        simp [Nat.ne_of_gt hk]
    | succ N ih =>
        intro i k hk
        rw [hu_succ, Polynomial.coeff_add]
        have h1 : (u N i).coeff k = 0 := ih i k (by omega)
        have h2 : (Polynomial.C (newcoef N (u N) i) * Polynomial.X ^ (N+1)).coeff k = 0 := by
          have hkne : k ≠ N+1 := by omega
          rw [Polynomial.coeff_C_mul_X_pow, if_neg hkne]
        rw [h1, h2, add_zero]
  have hconst : ∀ N i, (u N i).coeff 0 = ι (z i) := by
    intro N
    induction N with
    | zero =>
        intro i
        change (Polynomial.C (ι (z i))).coeff 0 = ι (z i)
        simp
    | succ N ih =>
        intro i
        rw [hu_succ, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow]
        simp [ih i]
  have hstable : ∀ N i k, k ≤ N → (u (N+1) i).coeff k = (u N i).coeff k := by
    intro N i k hk
    rw [hu_succ, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow]
    have hne : k ≠ N+1 := by omega
    simp [hne]
  have hu_stable_le : ∀ m N i, m ≤ N → (u N i).coeff m = (u m i).coeff m := by
    intro m N
    induction N with
    | zero =>
        intro i h
        have hm0 : m = 0 := by omega
        subst hm0; rfl
    | succ N ih =>
        intro i h
        rcases Nat.lt_or_ge m (N+1) with hlt | hge
        · have hmN : m ≤ N := by omega
          rw [hstable N i m hmN, ih i hmN]
        · have hm : m = N+1 := by omega
          subst hm; rfl
  have hbase_j : ∀ j, ∑ i, Polynomial.eval₂ P (u 0 i) (F j) =
      Polynomial.C (ι (m j)) := by
    intro j
    have hterm : ∀ i, Polynomial.eval₂ P (u 0 i) (F j) =
        Polynomial.C (ι ((F j).eval (z i))) := by
      intro i
      have h : Polynomial.eval₂ P (P (z i)) (F j) = P ((F j).eval (z i)) :=
        Polynomial.eval₂_at_apply P (z i)
      simpa [u, base, P] using h
    calc ∑ i, Polynomial.eval₂ P (u 0 i) (F j)
        = ∑ i, Polynomial.C (ι ((F j).eval (z i))) := by
            exact Finset.sum_congr rfl (fun i _ => hterm i)
      _ = Polynomial.C (ι (∑ i, (F j).eval (z i))) := by
            rw [show (∑ i, Polynomial.C (ι ((F j).eval (z i)))) =
                Polynomial.C (∑ i, ι ((F j).eval (z i))) from
              (map_sum (Polynomial.C : R →+* Polynomial R)
                (fun i => ι ((F j).eval (z i))) Finset.univ).symm]
            congr 1
            exact (map_sum ι (fun i => (F j).eval (z i)) Finset.univ).symm
      _ = Polynomial.C (ι (m j)) := by rw [hz j]
  have hinv : ∀ N j, ∀ k ≤ N,
      (∑ i, Polynomial.eval₂ P (u N i) (F j)).coeff k = targetCoeff k j := by
    intro N
    induction N with
    | zero =>
        intro j k hk
        have hk0 : k = 0 := by omega
        subst hk0
        simp only [targetCoeff, if_pos rfl]
        rw [hbase_j j]
        simp
    | succ N ih =>
        intro j k hk
        rcases Nat.lt_or_ge k (N+1) with hlt | hge
        · have hkN : k ≤ N := by omega
          have hcoeff_i : ∀ i, (Polynomial.eval₂ P (u (N+1) i) (F j)).coeff k =
              (Polynomial.eval₂ P (u N i) (F j)).coeff k := by
            intro i
            let A : Polynomial (Polynomial R) := Polynomial.map P (F j)
            have hdvd : (Polynomial.X : Polynomial R) ^ (N+1) ∣
                Polynomial.eval (u (N+1) i) A - Polynomial.eval (u N i) A := by
              have hsub := Polynomial.sub_dvd_eval_sub (u (N+1) i) (u N i) A
              have hb : (u (N+1) i) - (u N i) =
                  Polynomial.C (newcoef N (u N) i) * Polynomial.X ^ (N+1) := by
                rw [hu_succ]; ring
              rw [hb] at hsub
              have hdiv : (Polynomial.X : Polynomial R) ^ (N+1) ∣
                  Polynomial.C (newcoef N (u N) i) * Polynomial.X ^ (N+1) :=
                ⟨Polynomial.C (newcoef N (u N) i), by ring⟩
              exact hdiv.trans hsub
            have hzero := (Polynomial.X_pow_dvd_iff.mp hdvd) k (by omega)
            rw [Polynomial.coeff_sub] at hzero
            rw [← Polynomial.eval_map P, ← Polynomial.eval_map P]
            rw [sub_eq_zero] at hzero
            exact hzero
          calc (∑ i, Polynomial.eval₂ P (u (N+1) i) (F j)).coeff k
              = ∑ i, (Polynomial.eval₂ P (u (N+1) i) (F j)).coeff k := by
                  rw [Polynomial.finset_sum_coeff]
            _ = ∑ i, (Polynomial.eval₂ P (u N i) (F j)).coeff k :=
                  Finset.sum_congr rfl (fun i _ => hcoeff_i i)
            _ = (∑ i, Polynomial.eval₂ P (u N i) (F j)).coeff k := by
                  rw [Polynomial.finset_sum_coeff]
            _ = targetCoeff k j := ih j k hkN
        · have hkN : k = N+1 := by omega
          subst hkN
          let Hc : Fin n → R := fun j' =>
            (∑ l, Polynomial.eval₂ P (u N l) (F j')).coeff (N+1)
          let rhs : Fin n → R := fun j' => (if N = 0 then c j' else 0) - Hc j'
          have hnew : ∀ i, newcoef N (u N) i = ∑ j', ι (ν i j') * rhs j' := by
            intro i; rfl
          have hstep_i : ∀ i,
              (Polynomial.eval₂ P (u (N+1) i) (F j)).coeff (N+1) =
                (Polynomial.eval₂ P (u N i) (F j)).coeff (N+1) +
                  newcoef N (u N) i *
                    ι ((F j).derivative.eval (z i)) := by
            intro i
            rw [hu_succ]
            have h := coeff_eval₂_add_C_mul_X_pow ι (F j) (u N i)
              (newcoef N (u N) i) (N+1) (by omega)
            rw [h]
            have hd := coeff_zero_eval₂_eq ι (Polynomial.derivative (F j))
              (u N i) (z i) (hconst N i)
            rw [hd]
          have hsum_step : (∑ i, Polynomial.eval₂ P (u (N+1) i) (F j)).coeff (N+1) =
              Hc j + ∑ i, newcoef N (u N) i * ι ((F j).derivative.eval (z i)) := by
            rw [Polynomial.finset_sum_coeff]
            calc ∑ i, (Polynomial.eval₂ P (u (N+1) i) (F j)).coeff (N+1)
                = ∑ i, ((Polynomial.eval₂ P (u N i) (F j)).coeff (N+1) +
                    newcoef N (u N) i * ι ((F j).derivative.eval (z i))) :=
                    Finset.sum_congr rfl (fun i _ => hstep_i i)
              _ = (∑ i, (Polynomial.eval₂ P (u N i) (F j)).coeff (N+1)) +
                    ∑ i, newcoef N (u N) i * ι ((F j).derivative.eval (z i)) :=
                    Finset.sum_add_distrib
              _ = Hc j + ∑ i, newcoef N (u N) i * ι ((F j).derivative.eval (z i)) := by
                    congr 1
                    dsimp [Hc]
                    rw [Polynomial.finset_sum_coeff]
          have hmat_entry : ∀ j' : Fin n,
              ∑ i, ι ((F j).derivative.eval (z i)) * ι (ν i j') =
                if j' = j then (1 : R) else 0 := by
            intro j'
            have hentry := congrArg ι (congrFun (congrFun hMν j) j')
            rw [Matrix.mul_apply, Matrix.one_apply] at hentry
            have hsum_map : ι (∑ i, M0 j i * ν i j') =
                ∑ i, ι (M0 j i) * ι (ν i j') := by
              rw [map_sum]
              exact Finset.sum_congr rfl (fun i _ => map_mul ι _ _)
            change ∑ i, ι (M0 j i) * ι (ν i j') = if j' = j then (1 : R) else 0
            rw [← hsum_map]
            simpa [M0, eq_comm] using hentry
          have hmul : ∑ i, newcoef N (u N) i * ι ((F j).derivative.eval (z i)) = rhs j := by
            calc ∑ i, newcoef N (u N) i * ι ((F j).derivative.eval (z i))
                = ∑ i, (∑ j', ι (ν i j') * rhs j') * ι ((F j).derivative.eval (z i)) := by
                    apply Finset.sum_congr rfl; intro i _; rw [hnew i]
              _ = ∑ j', (∑ i, ι ((F j).derivative.eval (z i)) * ι (ν i j')) * rhs j' := by
                    simp only [Finset.sum_mul, Finset.mul_sum]
                    rw [Finset.sum_comm]
                    apply Finset.sum_congr rfl; intro j' _
                    apply Finset.sum_congr rfl; intro i _
                    ring
              _ = ∑ j', (if j' = j then (1 : R) else 0) * rhs j' := by
                    apply Finset.sum_congr rfl; intro j' _
                    rw [hmat_entry j']
              _ = rhs j := by
                    rw [Finset.sum_eq_single j]
                    · simp
                    · intro j' _ hj'; simp [hj']
                    · intro hj; simp at hj
          have htargetN : targetCoeff (N+1) j = if N = 0 then c j else 0 := by
            dsimp [targetCoeff]
            by_cases hN : N = 0
            · subst hN; simp
            · have h1 : N + 1 ≠ 0 := by omega
              have h2 : N + 1 ≠ 1 := by omega
              simp [hN, h1, h2]
          rw [hsum_step, hmul, htargetN]
          dsimp [rhs, Hc]
          ring
  let y : Fin n → PowerSeries R := fun i => PowerSeries.mk (fun k => (u k i).coeff k)
  refine ⟨y, ?_, ?_⟩
  · intro i
    change PowerSeries.coeff R 0 (PowerSeries.mk (fun k => (u k i).coeff k)) = ι (z i)
    rw [PowerSeries.coeff_mk]
    exact hconst 0 i
  · intro j
    apply PowerSeries.ext
    intro k
    have hsame : ∀ i, ∀ m ≤ k, PowerSeries.coeff R m (y i) = (u k i).coeff m := by
      intro i m hm
      change PowerSeries.coeff R m (PowerSeries.mk (fun l => (u l i).coeff l)) = (u k i).coeff m
      rw [PowerSeries.coeff_mk]
      exact (hu_stable_le m k i hm).symm
    have heval_congr : ∀ i, PowerSeries.coeff R k
        ((F j).eval₂ Pps (y i)) = (Polynomial.eval₂ P (u k i) (F j)).coeff k := by
      intro i
      have h := eval₂_powerSeries_coeff_eq ι (F j) (y i) (u k i) k (hsame i) k le_rfl
      simpa [Pps, P] using h
    have hps_target : PowerSeries.coeff R k (PowerSeries.C (R:=R) (ι (m j)) +
        PowerSeries.X * PowerSeries.C (R:=R) (c j)) = targetCoeff k j := by
      dsimp [targetCoeff]
      rw [map_add, PowerSeries.coeff_C]
      cases k with
      | zero => simp
      | succ k =>
          rw [PowerSeries.coeff_succ_X_mul]
          simp only [Nat.succ_ne_zero, if_false, zero_add, PowerSeries.coeff_C]
          by_cases hk : k = 0
          · subst hk; simp
          · have h1 : k + 1 ≠ 0 := by omega
            have h2 : k + 1 ≠ 1 := by omega
            simp [hk, h1, h2]
    calc PowerSeries.coeff R k (∑ i, (F j).eval₂ Pps (y i))
        = ∑ i, PowerSeries.coeff R k ((F j).eval₂ Pps (y i)) := by
            rw [map_sum]
      _ = ∑ i, (Polynomial.eval₂ P (u k i) (F j)).coeff k :=
            Finset.sum_congr rfl (fun i _ => heval_congr i)
      _ = (∑ i, Polynomial.eval₂ P (u k i) (F j)).coeff k := by
            rw [Polynomial.finset_sum_coeff]
      _ = targetCoeff k j := hinv k j k le_rfl
      _ = PowerSeries.coeff R k (PowerSeries.C (R:=R) (ι (m j)) +
          PowerSeries.X * PowerSeries.C (R:=R) (c j)) := hps_target.symm



-- auxiliary: the target family in the perturbation is linear with leading coefficient X j
private noncomputable def targetPoly {K : Type*} [Field K] {n : ℕ} (m : Fin n → K) (j : Fin n) :
    Polynomial (MvPolynomial (Fin n) K) :=
  Polynomial.C (MvPolynomial.C (m j)) +
    Polynomial.X * Polynomial.C (MvPolynomial.X j)

private lemma targetPoly_ne_zero {K : Type*} [Field K] {n : ℕ} (m : Fin n → K) (j : Fin n) :
    targetPoly m j ≠ 0 := by
  classical
  intro h
  have hXne : (Polynomial.X : Polynomial (MvPolynomial (Fin n) K)) ≠ 0 :=
    Polynomial.X_ne_zero
  have hCne : Polynomial.C (MvPolynomial.X j : MvPolynomial (Fin n) K) ≠ 0 := by
    rw [Polynomial.C_ne_zero]
    exact MvPolynomial.X_ne_zero j
  have hlin : (Polynomial.X * Polynomial.C (MvPolynomial.X j) :
      Polynomial (MvPolynomial (Fin n) K)) ≠ 0 := mul_ne_zero hXne hCne
  have hdeglin : (Polynomial.X * Polynomial.C (MvPolynomial.X j) :
      Polynomial (MvPolynomial (Fin n) K)).natDegree = 1 := by
    rw [Polynomial.natDegree_mul hXne hCne, Polynomial.natDegree_X, Polynomial.natDegree_C,
      add_zero]
  have hdegconst : (Polynomial.C (MvPolynomial.C (m j)) :
      Polynomial (MvPolynomial (Fin n) K)).natDegree = 0 := Polynomial.natDegree_C _
  have hdeg : (targetPoly m j).natDegree = 1 := by
    change (Polynomial.C (MvPolynomial.C (m j)) +
      Polynomial.X * Polynomial.C (MvPolynomial.X j)).natDegree = 1
    rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt (by omega), hdeglin]
  rw [h] at hdeg
  simp at hdeg

private lemma targetPoly_natDegree {K : Type*} [Field K] {n : ℕ} (m : Fin n → K) (j : Fin n) :
    (targetPoly m j).natDegree = 1 := by
  classical
  have hXne : (Polynomial.X : Polynomial (MvPolynomial (Fin n) K)) ≠ 0 := Polynomial.X_ne_zero
  have hCne : Polynomial.C (MvPolynomial.X j : MvPolynomial (Fin n) K) ≠ 0 := by
    rw [Polynomial.C_ne_zero]; exact MvPolynomial.X_ne_zero j
  have hdeglin : (Polynomial.X * Polynomial.C (MvPolynomial.X j) :
      Polynomial (MvPolynomial (Fin n) K)).natDegree = 1 := by
    rw [Polynomial.natDegree_mul hXne hCne, Polynomial.natDegree_X, Polynomial.natDegree_C,
      add_zero]
  have hdegconst : (Polynomial.C (MvPolynomial.C (m j)) :
      Polynomial (MvPolynomial (Fin n) K)).natDegree = 0 := Polynomial.natDegree_C _
  change (Polynomial.C (MvPolynomial.C (m j)) +
      Polynomial.X * Polynomial.C (MvPolynomial.X j)).natDegree = 1
  rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt (by omega), hdeglin]

private lemma targetPoly_leadingCoeff {K : Type*} [Field K] {n : ℕ} (m : Fin n → K) (j : Fin n) :
    (targetPoly m j).leadingCoeff = MvPolynomial.X j := by
  classical
  have hXne : (Polynomial.X : Polynomial (MvPolynomial (Fin n) K)) ≠ 0 := Polynomial.X_ne_zero
  have hCne : Polynomial.C (MvPolynomial.X j : MvPolynomial (Fin n) K) ≠ 0 := by
    rw [Polynomial.C_ne_zero]; exact MvPolynomial.X_ne_zero j
  have hdeglin : (Polynomial.X * Polynomial.C (MvPolynomial.X j) :
      Polynomial (MvPolynomial (Fin n) K)).natDegree = 1 := by
    rw [Polynomial.natDegree_mul hXne hCne, Polynomial.natDegree_X, Polynomial.natDegree_C,
      add_zero]
  have hlc : (Polynomial.X * Polynomial.C (MvPolynomial.X j) :
      Polynomial (MvPolynomial (Fin n) K)).leadingCoeff = MvPolynomial.X j := by
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X, Polynomial.leadingCoeff_C]
    simp
  rw [Polynomial.leadingCoeff, targetPoly_natDegree m j]
  change (Polynomial.C (MvPolynomial.C (m j)) +
      Polynomial.X * Polynomial.C (MvPolynomial.X j)).coeff 1 = MvPolynomial.X j
  rw [Polynomial.coeff_add]
  have hc0 : (Polynomial.C (MvPolynomial.C (m j)) :
      Polynomial (MvPolynomial (Fin n) K)).coeff 1 = 0 := by simp
  have hclin : (Polynomial.X * Polynomial.C (MvPolynomial.X j) :
      Polynomial (MvPolynomial (Fin n) K)).coeff 1 = MvPolynomial.X j := by
    have htmp : (Polynomial.X * Polynomial.C (MvPolynomial.X j) :
        Polynomial (MvPolynomial (Fin n) K)).coeff 1 =
          (Polynomial.X * Polynomial.C (MvPolynomial.X j) :
            Polynomial (MvPolynomial (Fin n) K)).leadingCoeff := by
      rw [Polynomial.leadingCoeff, hdeglin]
    rw [htmp, hlc]
  rw [hc0, zero_add, hclin]

private noncomputable def expA {n : ℕ} (a : Fin n → ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm a

private lemma expA_apply {n : ℕ} (a : Fin n → ℕ) (j : Fin n) : expA a j = a j := by
  classical
  dsimp [expA]

private lemma C_mul_prod_X_pow_eq_monomial {K : Type*} [Field K] {n : ℕ}
    (a : Fin n → ℕ) (c : K) :
    MvPolynomial.C c * (∏ j : Fin n, (MvPolynomial.X j : MvPolynomial (Fin n) K) ^ (a j))
      = MvPolynomial.monomial (expA a) c := by
  classical
  rw [MvPolynomial.monomial_eq, Finsupp.prod_pow]
  rfl

private lemma prod_targetPoly_spec {K : Type*} [Field K] {n : ℕ}
    (m : Fin n → K) (a : Fin n → ℕ) :
    (∏ j : Fin n, (targetPoly m j) ^ (a j)).natDegree = ∑ j, a j ∧
    (∏ j : Fin n, (targetPoly m j) ^ (a j)).leadingCoeff =
      ∏ j : Fin n, (MvPolynomial.X j : MvPolynomial (Fin n) K) ^ (a j) := by
  classical
  constructor
  · rw [Polynomial.natDegree_prod]
    · apply Finset.sum_congr rfl
      intro j _
      rw [Polynomial.natDegree_pow, targetPoly_natDegree]
      ring
    · intro j _
      exact pow_ne_zero _ (targetPoly_ne_zero m j)
  · rw [Polynomial.leadingCoeff_prod]
    apply Finset.prod_congr rfl
    intro j _
    rw [Polynomial.leadingCoeff_pow, targetPoly_leadingCoeff]

private noncomputable def Pterm {K : Type*} [Field K] {n : ℕ}
    (d : Fin n → ℕ) (B D : ℕ) (m : Fin n → K)
    (g : PairType d D B → K) (p : PairType d D B) :
    Polynomial (MvPolynomial (Fin n) K) :=
  Polynomial.C (MvPolynomial.C (g p)) *
    ∏ j : Fin n, (targetPoly m j) ^ ((p.1.1 j).val)

private lemma Pterm_eq_zero_of_g_eq_zero {K : Type*} [Field K] {n : ℕ}
    (d : Fin n → ℕ) (B D : ℕ) (m : Fin n → K)
    (g : PairType d D B → K) (p : PairType d D B) (hp : g p = 0) :
    Pterm d B D m g p = 0 := by
  dsimp [Pterm]
  rw [hp, map_zero, map_zero, zero_mul]

private lemma Pterm_spec {K : Type*} [Field K] {n : ℕ}
    (d : Fin n → ℕ) (B D : ℕ) (m : Fin n → K)
    (g : PairType d D B → K) (p : PairType d D B) (hp : g p ≠ 0) :
    (Pterm d B D m g p).natDegree = ∑ j : Fin n, (p.1.1 j).val ∧
    (Pterm d B D m g p).leadingCoeff =
      MvPolynomial.monomial (expA (fun j => (p.1.1 j).val)) (g p) := by
  classical
  have hCne : Polynomial.C (g p) ≠ 0 := by
    rw [Polynomial.C_ne_zero]
    exact hp
  have hCpoly : (Polynomial.C (MvPolynomial.C (g p)) :
      Polynomial (MvPolynomial (Fin n) K)) ≠ 0 := by
    rw [Polynomial.C_ne_zero]
    intro hc
    apply hp
    exact (MvPolynomial.C_injective (Fin n) K) (by simpa using hc)
  have hprodne : (∏ j : Fin n, (targetPoly m j) ^ ((p.1.1 j).val)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    exact pow_ne_zero _ (targetPoly_ne_zero m j)
  constructor
  · dsimp [Pterm]
    rw [Polynomial.natDegree_mul hCpoly hprodne, Polynomial.natDegree_C, zero_add]
    exact (prod_targetPoly_spec m _).1
  · dsimp [Pterm]
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      (prod_targetPoly_spec m _).2]
    exact C_mul_prod_X_pow_eq_monomial _ _


private noncomputable def absA {n : ℕ} (p : PairType (fun _ : Fin n => 0) 0 0) : ℕ := 0

private lemma Pterm_coeff_of_degree_lt {K : Type*} [Field K] {n : ℕ}
    (d : Fin n → ℕ) (B D : ℕ) (m : Fin n → K)
    (g : PairType d D B → K) (p : PairType d D B) (hp : g p ≠ 0)
    (k : ℕ) (hk : (Pterm d B D m g p).natDegree < k) :
    (Pterm d B D m g p).coeff k = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt hk

private lemma rootQp_ne_zero
    {K : Type*} [Field K] (n : ℕ)
    (d : Fin n → ℕ) (B D : ℕ) (m : Fin n → K)
    (s : Finset (PairType d D B)) (g : PairType d D B → K)
    (hne : ∃ p ∈ s, g p ≠ 0) :
    (∑ p ∈ s, Polynomial.C (Pterm d B D m g p) *
        Polynomial.X ^ (p.1.2).val) ≠ 0 := by
  classical
  intro hzero
  obtain ⟨p0, hp0s, hp0g⟩ := hne
  let b0 : Fin (B+1) := p0.1.2
  let S : Finset (PairType d D B) := s.filter (fun p => p.1.2 = b0)
  let T : Finset (PairType d D B) := S.filter (fun p => g p ≠ 0)
  have hp0S : p0 ∈ S := by simp [S, hp0s, b0]
  have hp0T : p0 ∈ T := by simp [T, hp0S, hp0g]
  have hTne : T.Nonempty := ⟨p0, hp0T⟩
  let absA : PairType d D B → ℕ := fun p => ∑ j : Fin n, (p.1.1 j).val
  let Kmax : ℕ := T.sup absA
  obtain ⟨pstar, hpstarT, hKmax⟩ := Finset.exists_mem_eq_sup T hTne absA
  have hpstarS : pstar ∈ S := (Finset.mem_filter.mp hpstarT).1
  have hpstarg : g pstar ≠ 0 := (Finset.mem_filter.mp hpstarT).2
  -- coefficient at outer degree b0 of the zero polynomial
  let A : Polynomial (MvPolynomial (Fin n) K) :=
    (∑ p ∈ s, Polynomial.C (Pterm d B D m g p) *
        Polynomial.X ^ (p.1.2).val).coeff b0.val
  have hAzero : A = 0 := by
    dsimp [A]
    rw [hzero]
    simp
  have hAeq : A = ∑ p ∈ S, Pterm d B D m g p := by
    dsimp [A]
    rw [Polynomial.finset_sum_coeff]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hp
    rw [Polynomial.coeff_C_mul_X_pow]
    by_cases hpb : p.1.2 = b0
    · have hv : b0.val = (p.1.2).val := by rw [hpb]
      simp [hpb, hv]
    · have hv : b0.val ≠ (p.1.2).val := by
        intro hv
        apply hpb
        apply Fin.ext
        exact hv.symm
      simp [hpb, hv]
  let ca : MvPolynomial (Fin n) K := A.coeff Kmax
  have hca_eq : ca = ∑ p ∈ S, (Pterm d B D m g p).coeff Kmax := by
    dsimp [ca]
    rw [hAeq, Polynomial.finset_sum_coeff]
  have hca_coeff : MvPolynomial.coeff (expA (fun j => (pstar.1.1 j).val)) ca = g pstar := by
    rw [hca_eq, MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single pstar]
    · -- pstar term
      have hdeg := (Pterm_spec d B D m g pstar hpstarg).1
      have hK : Kmax = (Pterm d B D m g pstar).natDegree := by
        rw [hdeg]
        exact hKmax
      have hcoeff : (Pterm d B D m g pstar).coeff Kmax =
          (Pterm d B D m g pstar).leadingCoeff := by
        rw [Polynomial.leadingCoeff, hK]
      rw [hcoeff, (Pterm_spec d B D m g pstar hpstarg).2]
      simp [expA_apply]
    · intro p hpS hpne
      by_cases hpg : g p = 0
      · rw [Pterm_eq_zero_of_g_eq_zero d B D m g p hpg]
        simp
      · have hpT : p ∈ T := by
          simp [T, hpS, hpg]
        have hle : absA p ≤ Kmax := by
          dsimp [Kmax]
          exact Finset.le_sup hpT
        have hdeg := (Pterm_spec d B D m g p hpg).1
        rcases lt_or_eq_of_le hle with hlt | heq
        · have hdeg_lt : (Pterm d B D m g p).natDegree < Kmax := by
            rw [hdeg]; exact hlt
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_lt]
          simp
        · have hKp : Kmax = (Pterm d B D m g p).natDegree := by
            rw [hdeg]; exact heq.symm
          have hcoeffp : (Pterm d B D m g p).coeff Kmax =
              (Pterm d B D m g p).leadingCoeff := by
            rw [Polynomial.leadingCoeff, hKp]
          rw [hcoeffp, (Pterm_spec d B D m g p hpg).2]
          have hgap : (expA (fun j => (p.1.1 j).val)) ≠
              (expA (fun j => (pstar.1.1 j).val)) := by
            intro hEq
            apply hpne
            apply Subtype.ext
            apply Prod.ext
            · funext j
              have hj := congrArg (fun z : Fin n →₀ ℕ => z j) hEq
              dsimp only at hj
              rw [expA_apply, expA_apply] at hj
              exact Fin.ext hj
            · apply Fin.ext
              have hpSval : p.1.2.val = b0.val := by
                have := (Finset.mem_filter.mp hpS).2
                rw [this]
              have hpsSval : pstar.1.2.val = b0.val := by
                have := (Finset.mem_filter.mp hpstarS).2
                rw [this]
              exact hpSval.trans hpsSval.symm
          simp [MvPolynomial.coeff_monomial, hgap]
    · intro hnot
      exact absurd hpstarS hnot
  have hca_ne : ca ≠ 0 := by
    intro h
    have := hca_coeff
    rw [h, MvPolynomial.coeff_zero] at this
    exact hpstarg this.symm
  have hA_ne : A ≠ 0 := by
    intro h
    have hc0 : ca = 0 := by
      dsimp [ca]
      rw [h]
      simp
    exact hca_ne hc0
  exact hA_ne hAzero


private noncomputable def targetSeries {K : Type*} [Field K] {n : ℕ} (m : Fin n → K) (j : Fin n) :
    PowerSeries (MvPolynomial (Fin n) K) :=
  PowerSeries.C (R := MvPolynomial (Fin n) K) (MvPolynomial.C (m j)) +
    PowerSeries.X * PowerSeries.C (R := MvPolynomial (Fin n) K) (MvPolynomial.X j)

private lemma targetSeries_eq_coe {K : Type*} [Field K] {n : ℕ} (m : Fin n → K) (j : Fin n) :
    targetSeries m j = ((targetPoly m j : Polynomial (MvPolynomial (Fin n) K)) :
        PowerSeries (MvPolynomial (Fin n) K)) := by
  simp [targetSeries, targetPoly, Polynomial.coe_C, Polynomial.coe_X,
    Polynomial.coe_add, Polynomial.coe_mul]
  rw [mul_comm]

private noncomputable def rootQp {K : Type*} [Field K] {n : ℕ}
    (d : Fin n → ℕ) (B D : ℕ) (m : Fin n → K)
    (s : Finset (PairType d D B)) (g : PairType d D B → K) :
    Polynomial (Polynomial (MvPolynomial (Fin n) K)) :=
  ∑ p ∈ s, Polynomial.C (Pterm d B D m g p) * Polynomial.X ^ (p.1.2).val

private noncomputable def rootQ {K : Type*} [Field K] {n : ℕ}
    (d : Fin n → ℕ) (B D : ℕ) (m : Fin n → K)
    (s : Finset (PairType d D B)) (g : PairType d D B → K) :
    Polynomial (PowerSeries (MvPolynomial (Fin n) K)) :=
  (rootQp d B D m s g).map
    (Polynomial.coeToPowerSeries.ringHom (R := MvPolynomial (Fin n) K))

private lemma rootQ_ne_zero {K : Type*} [Field K] {n : ℕ}
    (d : Fin n → ℕ) (B D : ℕ) (m : Fin n → K)
    (s : Finset (PairType d D B)) (g : PairType d D B → K)
    (hne : ∃ p ∈ s, g p ≠ 0) :
    rootQ d B D m s g ≠ 0 := by
  classical
  have hQp := rootQp_ne_zero n d B D m s g hne
  intro h
  apply hQp
  have hmap : (rootQp d B D m s g).map
      (Polynomial.coeToPowerSeries.ringHom (R := MvPolynomial (Fin n) K)) = 0 := h
  have hinj : Function.Injective
      (Polynomial.coeToPowerSeries.ringHom (R := MvPolynomial (Fin n) K)) := by
    intro a b hab
    apply Polynomial.coe_injective (R := MvPolynomial (Fin n) K)
    simpa [Polynomial.coeToPowerSeries.ringHom] using hab
  exact (Polynomial.map_eq_zero_iff hinj).mp hmap

private lemma rootQ_natDegree_le {K : Type*} [Field K] {n : ℕ}
    (d : Fin n → ℕ) (B D : ℕ) (m : Fin n → K)
    (s : Finset (PairType d D B)) (g : PairType d D B → K) :
    (rootQ d B D m s g).natDegree ≤ B := by
  classical
  have hinj : Function.Injective
      (Polynomial.coeToPowerSeries.ringHom (R := MvPolynomial (Fin n) K)) := by
    intro a b hab
    apply Polynomial.coe_injective (R := MvPolynomial (Fin n) K)
    simpa [Polynomial.coeToPowerSeries.ringHom] using hab
  rw [rootQ, Polynomial.natDegree_map_eq_of_injective hinj]
  dsimp [rootQp]
  refine Polynomial.natDegree_sum_le_of_forall_le s
    (fun p => Polynomial.C (Pterm d B D m g p) * Polynomial.X ^ (p.1.2).val)
    (fun p hp => ?_)
  refine (Polynomial.natDegree_mul_le).trans ?_
  have hC : (Polynomial.C (Pterm d B D m g p) :
      Polynomial (Polynomial (MvPolynomial (Fin n) K))).natDegree = 0 :=
    Polynomial.natDegree_C _
  have hX : (Polynomial.X ^ (p.1.2).val :
      Polynomial (Polynomial (MvPolynomial (Fin n) K))).natDegree = (p.1.2).val :=
    Polynomial.natDegree_X_pow _
  have hb : (p.1.2).val ≤ B := Nat.lt_succ_iff.mp p.1.2.isLt
  omega


private lemma eval_map_apply {K L : Type*} [Field K] [Field L] (κ : K →+* L)
    (f : Polynomial K) (a : K) :
    (f.map κ).eval (κ a) = κ (f.eval a) := by
  rw [Polynomial.eval_map]
  exact Polynomial.eval₂_at_apply κ a

private lemma det_map_ne_zero {K L : Type*} [Field K] [Field L] (κ : K →+* L)
    (hκ : Function.Injective κ) {m : ℕ} (M : Matrix (Fin m) (Fin m) K)
    (hM : M.det ≠ 0) : (M.map κ).det ≠ 0 := by
  intro h0
  have h2 := RingHom.map_det κ M
  have hMeq : (κ.mapMatrix M : Matrix (Fin m) (Fin m) L) = M.map (fun x => κ x) := by
    ext i j
    simp [RingHom.mapMatrix]
  rw [hMeq, h0] at h2
  apply hM
  apply hκ
  exact h2.trans (map_zero κ).symm

private lemma frac_linear_sep {K : Type*} [Field K] {n : ℕ}
    (x y : Fin n → K)
    (h : ∑ i : Fin n,
      (algebraMap (MvPolynomial (Fin n) K)
          (FractionRing (MvPolynomial (Fin n) K))) (MvPolynomial.X i) *
        (algebraMap (MvPolynomial (Fin n) K)
          (FractionRing (MvPolynomial (Fin n) K))) (MvPolynomial.C (x i - y i)) = 0) :
    x = y := by
  classical
  let R0 := MvPolynomial (Fin n) K
  let K' := FractionRing R0
  have hp : (∑ i : Fin n, MvPolynomial.X i * MvPolynomial.C (x i - y i) : R0) = 0 := by
    apply IsFractionRing.injective R0 K'
    rw [map_sum]
    simpa [R0, map_mul] using h
  funext j
  have hc : (∑ i : Fin n, MvPolynomial.X i * MvPolynomial.C (x i - y i)).coeff
      (Finsupp.single j (1:ℕ)) = 0 := by
    rw [hp]; simp
  rw [MvPolynomial.coeff_sum] at hc
  have hterm : ∀ i : Fin n,
      MvPolynomial.coeff (Finsupp.single j (1:ℕ)) (MvPolynomial.X i * MvPolynomial.C (x i - y i))
        = if i = j then x j - y j else 0 := by
    intro i
    rw [show MvPolynomial.X i * MvPolynomial.C (x i - y i) =
        MvPolynomial.monomial (Finsupp.single i (1:ℕ)) (x i - y i) by
      rw [MvPolynomial.monomial_eq]
      rw [Finsupp.prod_single_index (by simp)]
      ring]
    rw [MvPolynomial.coeff_monomial]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (Finsupp.single i (1:ℕ) : Fin n →₀ ℕ) ≠ Finsupp.single j (1:ℕ) := by
        intro heq
        have hval := congrArg (fun z : Fin n →₀ ℕ => z i) heq
        have hji : ¬ j = i := fun h => hij h.symm
        have h0 : (Finsupp.single j (1:ℕ) : Fin n →₀ ℕ) i = 0 := by
          rw [Finsupp.single_apply]
          simp [hji]
        change (Finsupp.single i (1:ℕ) : Fin n →₀ ℕ) i =
          (Finsupp.single j (1:ℕ) : Fin n →₀ ℕ) i at hval
        rw [Finsupp.single_eq_same, h0] at hval
        exact one_ne_zero hval
      simp [hij, hne]
  have hc' : (∑ i : Fin n, if i = j then x j - y j else 0) = 0 := by
    calc (∑ i : Fin n, if i = j then x j - y j else 0)
        = ∑ i : Fin n, MvPolynomial.coeff (Finsupp.single j (1:ℕ))
            (MvPolynomial.X i * MvPolynomial.C (x i - y i)) := by
            apply Finset.sum_congr rfl
            intro i _
            exact (hterm i).symm
      _ = 0 := hc
  have hxj : x j - y j = 0 := by
    simpa [Finset.sum_ite_eq'] using hc'
  exact sub_eq_zero.mp hxj


private abbrev FB (K : Type*) [Field K] (n : ℕ) := MvPolynomial (Fin n) K
private abbrev FF (K : Type*) [Field K] (n : ℕ) := FractionRing (FB K n)
private abbrev CRF (K : Type*) [Field K] (n : ℕ) := MvPolynomial (Fin n) (FF K n)
private abbrev PSF (K : Type*) [Field K] (n : ℕ) := PowerSeries (CRF K n)
private abbrev CF (K : Type*) [Field K] (n : ℕ) := FractionRing (PSF K n)

private lemma card_nonsingular_diagonal_le
    (K : Type*) [Field K] [Fintype K]
    (n : ℕ) (hn : 1 ≤ n)
    (F : Fin n → Polynomial K) (d : Fin n → ℕ)
    (hd : ∀ j, 0 < d j) (hdeg : ∀ j, (F j).natDegree ≤ d j)
    (m : Fin n → K) :
    Nat.card {x : Fin n → K //
      (∀ j, ∑ i : Fin n, (F j).eval (x i) = m j) ∧
      (Matrix.of fun j i : Fin n => (F j).derivative.eval (x i)).det ≠ 0}
      ≤ ∏ j, d j := by
  classical
  let B : ℕ := ∏ j, d j
  let D : ℕ := DB n B
  let κ : K →+* (FF K n) := (algebraMap (FB K n) (FF K n)).comp (MvPolynomial.C : K →+* (FB K n))
  have hκinj : Function.Injective κ := by
    intro a b hab
    apply MvPolynomial.C_injective (Fin n) K
    apply IsFractionRing.injective (FB K n) (FF K n)
    simpa [κ] using hab
  let F' : Fin n → Polynomial (FF K n) := fun j => (F j).map κ
  let m' : Fin n → (FF K n) := fun j => κ (m j)
  let G : Fin n → MvPolynomial (Fin n) (FF K n) := fun j =>
    ∑ i : Fin n, (F' j).eval₂ (MvPolynomial.C (R := (FF K n))) (MvPolynomial.X i)
  have hGdeg : ∀ j, (G j).totalDegree ≤ d j := by
    intro j
    have hdiag := totalDegree_diag_le (F' j) hn
    exact hdiag.trans ((Polynomial.natDegree_map_le (f := κ) (p := F j)).trans (hdeg j))
  let β : Fin n → (FF K n) := fun i =>
    algebraMap (FB K n) (FF K n) (MvPolynomial.X i)
  let Llin : MvPolynomial (Fin n) (FF K n) :=
    ∑ i : Fin n, MvPolynomial.C (β i) * MvPolynomial.X i
  have hLdeg : Llin.totalDegree ≤ 1 := by
    refine (totalDegree_sum_le Finset.univ
      (fun i : Fin n => MvPolynomial.C (β i) * MvPolynomial.X i)
      (fun _ => 1) (fun i _ => ?_)).trans ?_
    · calc (MvPolynomial.C (β i) * MvPolynomial.X i :
            MvPolynomial (Fin n) (FF K n)).totalDegree
          ≤ (MvPolynomial.C (β i) : MvPolynomial (Fin n) (FF K n)).totalDegree +
              (MvPolynomial.X i : MvPolynomial (Fin n) (FF K n)).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
        _ = 1 := by simp
    · exact Finset.sup_le (fun i _ => le_rfl)
  obtain ⟨s, g, hne, hrel⟩ :=
    exists_eliminant_relation (FF K n) n hn G d hd hGdeg Llin hLdeg
  let S := {x : Fin n → K //
      (∀ j, ∑ i : Fin n, (F j).eval (x i) = m j) ∧
      (Matrix.of fun j i : Fin n => (F j).derivative.eval (x i)).det ≠ 0}
  rw [Nat.card_eq_fintype_card]
  suffices hS : Fintype.card S ≤ B by simpa [S, B] using hS
  have hformal : ∀ x : S, ∃ y : Fin n → PowerSeries (CRF K n),
      (∀ i, PowerSeries.coeff (CRF K n) 0 (y i) = MvPolynomial.C (κ (x.1 i))) ∧
      (∀ j, ∑ i : Fin n,
        (F' j).eval₂ ((PowerSeries.C (R := (CRF K n))).comp (MvPolynomial.C : (FF K n) →+* (CRF K n))) (y i)
          = targetSeries m' j) := by
    intro x
    have hzx : ∀ j, ∑ i : Fin n, (F' j).eval (κ (x.1 i)) = m' j := by
      intro j
      have hterm : ∀ i : Fin n, (F' j).eval (κ (x.1 i)) = κ ((F j).eval (x.1 i)) := by
        intro i; exact eval_map_apply κ (F j) (x.1 i)
      calc ∑ i : Fin n, (F' j).eval (κ (x.1 i))
          = ∑ i : Fin n, κ ((F j).eval (x.1 i)) :=
              Finset.sum_congr rfl (fun i _ => hterm i)
        _ = κ (∑ i : Fin n, (F j).eval (x.1 i)) := (map_sum κ _ _).symm
        _ = κ (m j) := by rw [x.2.1 j]
    have hdetx : (Matrix.of fun (j i : Fin n) => (F' j).derivative.eval (κ (x.1 i))).det ≠ 0 := by
      have hM : (Matrix.of fun (j i : Fin n) => (F' j).derivative.eval (κ (x.1 i))) =
          (Matrix.of fun (j i : Fin n) => (F j).derivative.eval (x.1 i)).map κ := by
        ext j i
        simp only [Matrix.of_apply, Matrix.map_apply]
        have hderiv : (F' j).derivative = (Polynomial.derivative (F j)).map κ := by
          dsimp [F']; rw [Polynomial.derivative_map]
        rw [hderiv, eval_map_apply]
      rw [hM]
      exact det_map_ne_zero κ hκinj _ (x.2.2)
    exact exists_formal_solution (ι := (MvPolynomial.C : (FF K n) →+* (CRF K n))) n F'
      (fun i => κ (x.1 i)) m' (fun j => MvPolynomial.X j) hzx hdetx
  choose y hy0 hyeq using hformal
  let rx : S → PowerSeries (CRF K n) := fun x =>
    ∑ i : Fin n, PowerSeries.C (R := (CRF K n)) (MvPolynomial.C (β i)) * y x i
  have hroot_ps : ∀ x : S, (rootQ d B D m' s g).eval (rx x) = 0 := by
    intro x
    let pps : (FF K n) →+* PowerSeries (CRF K n) :=
      (PowerSeries.C (R := (CRF K n))).comp (MvPolynomial.C : (FF K n) →+* (CRF K n))
    let φ : MvPolynomial (Fin n) (FF K n) →+* PowerSeries (CRF K n) :=
      MvPolynomial.eval₂Hom pps (y x)
    have hφC : ∀ a : (FF K n), φ (MvPolynomial.C a) = pps a := by
      intro a; exact MvPolynomial.eval₂Hom_C pps (y x) a
    have hφX : ∀ i : Fin n, φ (MvPolynomial.X i) = y x i := by
      intro i; simp [φ]
    have hGφ : ∀ j : Fin n, φ (G j) = targetSeries m' j := by
      intro j
      dsimp [G]
      rw [map_sum φ]
      calc ∑ i : Fin n, φ (Polynomial.eval₂
              (MvPolynomial.C : (FF K n) →+* MvPolynomial (Fin n) (FF K n)) (MvPolynomial.X i) (F' j))
          = ∑ i : Fin n, (F' j).eval₂ pps (y x i) := by
            apply Finset.sum_congr rfl
            intro i _
            have hhom := Polynomial.hom_eval₂ (F' j)
              (MvPolynomial.C : (FF K n) →+* MvPolynomial (Fin n) (FF K n)) φ (MvPolynomial.X i)
            rw [hhom]
            have hcomp : φ.comp (MvPolynomial.C : (FF K n) →+* MvPolynomial (Fin n) (FF K n)) = pps := by
              apply RingHom.ext; intro a; exact hφC a
            rw [hcomp, hφX i]
        _ = targetSeries m' j := hyeq x j
    have hLφ : φ Llin = rx x := by
      dsimp [Llin, rx]
      rw [map_sum φ]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_mul, hφC (β i), hφX i]
      rfl
    have hrelφ := congrArg φ hrel
    have hrel' : ∑ p ∈ s, pps (g p) *
        ((∏ j : Fin n, (targetSeries m' j) ^ ((p.1.1 j).val)) *
          (rx x) ^ (p.1.2).val) = 0 := by
      rw [map_sum φ] at hrelφ
      simpa [map_smul, MvPolynomial.smul_eq_C_mul, hφC, hGφ, hLφ, map_prod, map_pow]
        using hrelφ
    have hterm_eval : ∀ p : PairType d D B,
        Polynomial.eval₂ (Polynomial.coeToPowerSeries.ringHom (R := (CRF K n))) (rx x)
          (Polynomial.C (Pterm d B D m' g p) * Polynomial.X ^ (p.1.2).val)
        = (PowerSeries.C (R := (CRF K n)) (MvPolynomial.C (g p)) *
            ∏ j : Fin n, (targetSeries m' j) ^ ((p.1.1 j).val)) *
            (rx x) ^ (p.1.2).val := by
      intro p
      have hcoe : (Polynomial.coeToPowerSeries.ringHom (R := (CRF K n))) (Pterm d B D m' g p)
          = PowerSeries.C (R := (CRF K n)) (MvPolynomial.C (g p)) *
            ∏ j : Fin n, (targetSeries m' j) ^ ((p.1.1 j).val) := by
        dsimp [Pterm]
        change (Polynomial.coeToPowerSeries.ringHom (R := (CRF K n)))
          (Polynomial.C (MvPolynomial.C (g p)) *
            ∏ j : Fin n, (targetPoly m' j) ^ ((p.1.1 j).val)) = _
        rw [map_mul, map_prod]
        congr 1
        · change ((Polynomial.C (MvPolynomial.C (g p)) : Polynomial (CRF K n)) :
              PowerSeries (CRF K n)) = _
          rw [Polynomial.coe_C]
        · apply Finset.prod_congr rfl
          intro j _
          rw [map_pow]
          congr 1
          change ((targetPoly m' j : Polynomial (CRF K n)) : PowerSeries (CRF K n)) =
            targetSeries m' j
          exact (targetSeries_eq_coe m' j).symm
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X,
        hcoe]
    have hroot_eval_eq : (rootQ d B D m' s g).eval (rx x) =
        ∑ p ∈ s, (PowerSeries.C (R := (CRF K n)) (MvPolynomial.C (g p)) *
            ∏ j : Fin n, (targetSeries m' j) ^ ((p.1.1 j).val)) *
            (rx x) ^ (p.1.2).val := by
      dsimp [rootQ, rootQp]
      rw [Polynomial.eval_map]
      rw [← Polynomial.coe_eval₂RingHom]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro p hp
      have hh := hterm_eval p
      rwa [← Polynomial.coe_eval₂RingHom] at hh
    rw [hroot_eval_eq]
    simpa [mul_assoc] using hrel'
  have hrx_distinct : Function.Injective rx := by
    intro x x' hxx
    apply Subtype.ext
    have hc0 : PowerSeries.coeff (CRF K n) 0 (rx x) = PowerSeries.coeff (CRF K n) 0 (rx x') := by rw [hxx]
    have hcoeff : ∀ z : S, PowerSeries.coeff (CRF K n) 0 (rx z) =
        MvPolynomial.C (∑ i : Fin n, β i * κ (z.1 i)) := by
      intro z
      dsimp [rx]
      rw [map_sum (PowerSeries.coeff (CRF K n) 0)]
      calc ∑ i : Fin n, PowerSeries.coeff (CRF K n) 0
            (PowerSeries.C (R := (CRF K n)) (MvPolynomial.C (β i)) * y z i)
          = ∑ i : Fin n, MvPolynomial.C (β i) * MvPolynomial.C (κ (z.1 i)) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [PowerSeries.coeff_C_mul, hy0 z i]
        _ = ∑ i : Fin n, MvPolynomial.C (β i * κ (z.1 i)) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [map_mul]
        _ = MvPolynomial.C (∑ i : Fin n, β i * κ (z.1 i)) :=
            (map_sum (MvPolynomial.C : (FF K n) →+* (CRF K n)) _ _).symm
    rw [hcoeff x, hcoeff x'] at hc0
    have hsum_eq : ∑ i : Fin n, β i * κ (x.1 i) =
        ∑ i : Fin n, β i * κ (x'.1 i) := by
      apply MvPolynomial.C_injective (Fin n) (FF K n)
      simpa using hc0
    have hdiff : ∑ i : Fin n, β i * κ (x.1 i - x'.1 i) = 0 := by
      calc ∑ i : Fin n, β i * κ (x.1 i - x'.1 i)
          = ∑ i : Fin n, (β i * κ (x.1 i) - β i * κ (x'.1 i)) := by
              apply Finset.sum_congr rfl
              intro i _
              rw [map_sub]; ring
        _ = (∑ i : Fin n, β i * κ (x.1 i)) - ∑ i : Fin n, β i * κ (x'.1 i) :=
              Finset.sum_sub_distrib
        _ = 0 := by rw [hsum_eq, sub_self]
    exact frac_linear_sep (K := K) (n := n) x.1 x'.1 (by
      simpa [β, κ] using hdiff)
  let qL : Polynomial (CF K n) :=
    (rootQ d B D m' s g).map (algebraMap (PowerSeries (CRF K n)) (CF K n))
  have hinjalg : Function.Injective (algebraMap (PowerSeries (CRF K n)) (CF K n)) :=
    IsFractionRing.injective _ _
  have hqLne : qL ≠ 0 := by
    intro h
    exact rootQ_ne_zero d B D m' s g hne
      ((Polynomial.map_eq_zero_iff hinjalg).mp h)
  have hqdeg : qL.natDegree ≤ B := by
    dsimp [qL]
    exact (Polynomial.natDegree_map_le).trans (rootQ_natDegree_le d B D m' s g)
  let rL : S → (CF K n) := fun x => algebraMap (PowerSeries (CRF K n)) (CF K n) (rx x)
  have hrootL : ∀ x : S, qL.IsRoot (rL x) := by
    intro x
    rw [Polynomial.IsRoot.def]
    dsimp [qL, rL]
    rw [Polynomial.eval_map]
    have h : Polynomial.eval₂ (algebraMap (PowerSeries (CRF K n)) (CF K n))
        (algebraMap (PowerSeries (CRF K n)) (CF K n) (rx x))
        (rootQ d B D m' s g) =
        algebraMap (PowerSeries (CRF K n)) (CF K n)
          (Polynomial.eval (rx x) (rootQ d B D m' s g)) :=
      Polynomial.eval₂_at_apply _ (rx x)
    -- h : eval₂ alg (alg (rx x)) rootQ = alg (eval (rx x) rootQ)
    rw [h, hroot_ps x, map_zero]
  have hrL_inj : Function.Injective rL := by
    intro x x' h
    apply hrx_distinct
    apply hinjalg
    exact h
  let rootsSet : Finset (CF K n) := Finset.univ.image rL
  have hcardRoots : rootsSet.card = Fintype.card S := by
    dsimp [rootsSet]
    rw [Finset.card_image_of_injective Finset.univ hrL_inj, Finset.card_univ]
  have hsubset : rootsSet ⊆ qL.roots.toFinset := by
    intro yr hyr
    rw [Multiset.mem_toFinset]
    rcases Finset.mem_image.mp hyr with ⟨x, _, rfl⟩
    rw [Polynomial.mem_roots hqLne]
    exact hrootL x
  have hle1 := Finset.card_le_card hsubset
  rw [hcardRoots] at hle1
  have hle2 := Multiset.toFinset_card_le qL.roots
  have hle3 := Polynomial.card_roots' qL
  exact hle1.trans (hle2.trans (hle3.trans hqdeg))


private lemma eval_int_cast_eq_map {N : ℕ} [NeZero N] (φ : Polynomial ℤ) (z : ZMod N) :
    (((φ.eval (z.val : ℕ) : ℤ)) : ZMod N) =
      Polynomial.eval z (Polynomial.map (Int.castRingHom (ZMod N)) φ) := by
  classical
  let f : ℤ →+* ZMod N := Int.castRingHom (ZMod N)
  have hz : f (((z.val : ℕ) : ℤ)) = z := by
    change ((((z.val : ℕ) : ℤ)) : ZMod N) = z
    rw [Int.cast_natCast]
    exact ZMod.natCast_zmod_val z
  have h : Polynomial.eval₂ f (f (((z.val : ℕ) : ℤ))) φ =
      f (Polynomial.eval (((z.val : ℕ) : ℤ)) φ) :=
    Polynomial.eval₂_at_apply f (((z.val : ℕ) : ℤ))
  rw [hz] at h
  calc (((φ.eval (z.val : ℕ) : ℤ)) : ZMod N)
      = f (Polynomial.eval (((z.val : ℕ) : ℤ)) φ) := rfl
    _ = Polynomial.eval₂ f z φ := h.symm
    _ = Polynomial.eval z (Polynomial.map f φ) := (Polynomial.eval_map f z).symm

private lemma castHom_eval_map {M N : ℕ} (h : M ∣ N)
    (φ : Polynomial ℤ) (z : ZMod N) :
    (ZMod.castHom h (ZMod M))
      ((φ.map (Int.castRingHom (ZMod N))).eval z)
    = (φ.map (Int.castRingHom (ZMod M))).eval
        (ZMod.castHom h (ZMod M) z) := by
  classical
  have hcomp : (ZMod.castHom h (ZMod M)).comp (Int.castRingHom (ZMod N)) =
      Int.castRingHom (ZMod M) := by
    ext k
    simp [ZMod.castHom_apply]
  have h1 := Polynomial.hom_eval₂ φ (Int.castRingHom (ZMod N))
    (ZMod.castHom h (ZMod M)) z
  rw [hcomp] at h1
  simpa [Polynomial.eval_map] using h1

private lemma natCast_eq_zero_iff_dvd {M n : ℕ} [NeZero M] :
    ((n : ℕ) : ZMod M) = 0 ↔ M ∣ n := by
  have h : ((n : ℤ) : ZMod M) = 0 ↔ (M : ℤ) ∣ (n : ℤ) :=
    ZMod.intCast_zmod_eq_zero_iff_dvd (n : ℤ) M
  rw [show ((n : ℕ) : ZMod M) = ((n : ℤ) : ZMod M) by push_cast; rfl]
  rw [h]
  exact Int.natCast_dvd_natCast

private lemma isUnit_of_castHom_ne_zero {p : ℕ} (hp : p.Prime) {s : ℕ} (hs : 1 ≤ s)
    (a : ZMod (p^s)) (h : ZMod.castHom (by simpa using Nat.pow_dvd_pow p hs) (ZMod p) a ≠ 0) :
    IsUnit a := by
  classical
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : NeZero (p^s) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let hdiv : p ∣ p^s := by simpa using Nat.pow_dvd_pow p hs
  have hcast : (ZMod.castHom hdiv (ZMod p) a) = (a.val : ZMod p) := by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  have hnotdvd : ¬ p ∣ a.val := by
    intro hd
    apply h
    rw [hcast]
    exact (natCast_eq_zero_iff_dvd).mpr hd
  have hcop : a.val.Coprime (p^s) := by
    have hcop' : a.val.Coprime p := by
      rw [Nat.coprime_comm]
      exact (hp.coprime_iff_not_dvd).mpr hnotdvd
    exact hcop'.pow_right s
  rw [← ZMod.natCast_zmod_val a]
  exact (ZMod.isUnit_iff_coprime a.val (p^s)).mpr hcop

private lemma eval_add_of_sq_zero {R : Type*} [CommRing R] (f : Polynomial R) (a d : R)
    (hd : d * d = 0) :
    f.eval (a + d) = f.eval a + d * f.derivative.eval a := by
  classical
  rw [show a + d = d + a by ring, ← Polynomial.taylor_eval a f d]
  set g : Polynomial R := Polynomial.taylor a f
  set N : ℕ := max (g.natDegree + 1) 2
  have hNge : 2 ≤ N := le_max_right _ _
  have hdeg : g.natDegree < N := by
    have := le_max_left (g.natDegree + 1) 2
    omega
  rw [Polynomial.eval_eq_sum_range' hdeg]
  have hzero : ∀ i, 2 ≤ i → d ^ i = 0 := by
    intro i hi
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
    have h2 : d ^ 2 = 0 := by rw [pow_two, hd]
    rw [pow_add, h2, mul_zero]
  have hsplit : (∑ i ∈ Finset.range N, g.coeff i * d ^ i) =
      g.coeff 0 + g.coeff 1 * d := by
    have hN2 : N = 2 + (N - 2) := by omega
    conv_lhs => rw [hN2]
    rw [Finset.sum_range_add]
    have h2 : ∑ i ∈ Finset.range 2, g.coeff i * d ^ i =
        g.coeff 0 + g.coeff 1 * d := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp
    have hrest : ∑ i ∈ Finset.range (N - 2), g.coeff (2 + i) * d ^ (2 + i) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [hzero (2 + i) (by omega), mul_zero]
    rw [h2, hrest, add_zero]
  rw [hsplit]
  simp only [g, Polynomial.taylor_coeff_zero, Polynomial.taylor_coeff_one]
  ring

private lemma coeff_zero_taylor_one {R : Type*} [CommRing R] (a : R) (f : Polynomial R) :
    ((Polynomial.taylor a f).coeff 1) = f.derivative.eval a := Polynomial.taylor_coeff_one a f

private lemma sq_zero_of_castHom_eq {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (a b : ZMod (p^(k+1)))
    (h : ZMod.castHom (pow_dvd_pow p (Nat.le_succ k)) (ZMod (p^k)) a =
         ZMod.castHom (pow_dvd_pow p (Nat.le_succ k)) (ZMod (p^k)) b) :
    (a - b) * (a - b) = 0 := by
  classical
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : NeZero (p^(k+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  haveI : NeZero (p^k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hab : ZMod.castHom (pow_dvd_pow p (Nat.le_succ k)) (ZMod (p^k)) (a - b) = 0 := by
    rw [map_sub, h, sub_self]
  have hv : (((a - b).val : ℕ) : ZMod (p^k)) = 0 := by
    have h' := hab
    rw [ZMod.castHom_apply, ZMod.cast_eq_val] at h'
    exact h'
  have hdvd : p^k ∣ (a - b).val := (natCast_eq_zero_iff_dvd).mp hv
  have hsq : p^(k+1) ∣ (a - b).val * (a - b).val := by
    obtain ⟨q, hq⟩ := hdvd
    rw [hq]
    have hpow : p^(k+1) ∣ p^k * p^k := by
      rw [← pow_add]
      exact Nat.pow_dvd_pow p (by omega)
    have : (p^k * q) * (p^k * q) = (p^k * p^k) * (q * q) := by ring
    rw [this]
    exact dvd_mul_of_dvd_left hpow (q * q)
  calc (a - b) * (a - b)
      = (((a - b).val : ℕ) : ZMod (p^(k+1))) * (((a - b).val : ℕ) : ZMod (p^(k+1))) := by
          rw [ZMod.natCast_zmod_val (a - b)]
    _ = (((a - b).val * (a - b).val : ℕ) : ZMod (p^(k+1))) := by rw [Nat.cast_mul]
    _ = 0 := (natCast_eq_zero_iff_dvd).mpr hsq

private lemma zmod_solutions_injective (p : ℕ) (hp : p.Prime) :
    ∀ k : ℕ, 1 ≤ k → ∀ (n : ℕ) (phi : Fin n → Polynomial ℤ) (m : Fin n → ZMod (p^k))
      (z w : Fin n → ZMod (p^k)),
      (∀ j, ∑ i : Fin n, Polynomial.eval (z i) (Polynomial.map (Int.castRingHom (ZMod (p^k))) (phi j)) = m j) →
      (∀ j, ∑ i : Fin n, Polynomial.eval (w i) (Polynomial.map (Int.castRingHom (ZMod (p^k))) (phi j)) = m j) →
      (∀ i, ((z i).cast : ZMod p) = ((w i).cast : ZMod p)) →
      (Matrix.of fun (j i : Fin n) =>
        Polynomial.eval ((z i).cast) (Polynomial.map (Int.castRingHom (ZMod p)) (Polynomial.derivative (phi j)))).det ≠ 0 →
      z = w := by
  classical
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
      intro n phi m z w hz hw hcast hdet
      funext i
      haveI : NeZero (p^1) := ⟨by rw [pow_one p]; exact hp.ne_zero⟩
      have hvz : (((z i).cast : ZMod p)).val = (z i).val % p := by
        rw [ZMod.cast_eq_val, ZMod.val_natCast]
      have hvw : (((w i).cast : ZMod p)).val = (w i).val % p := by
        rw [ZMod.cast_eq_val, ZMod.val_natCast]
      have hvals : (z i).val % p = (w i).val % p := by
        have := congrArg ZMod.val (hcast i)
        rw [hvz, hvw] at this
        exact this
      have hzlt : (z i).val < p :=
        lt_of_lt_of_eq (ZMod.val_lt (z i)) (pow_one p)
      have hwlt : (w i).val < p :=
        lt_of_lt_of_eq (ZMod.val_lt (w i)) (pow_one p)
      rw [Nat.mod_eq_of_lt hzlt, Nat.mod_eq_of_lt hwlt] at hvals
      calc z i = ((z i).val : ZMod (p^1)) := (ZMod.natCast_zmod_val (z i)).symm
        _ = ((w i).val : ZMod (p^1)) := by rw [hvals]
        _ = w i := ZMod.natCast_zmod_val (w i)
  | succ k hk ih =>
      intro n phi m z w hz hw hcast hdet
      haveI : NeZero p := ⟨hp.ne_zero⟩
      haveI : NeZero (p^(k+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
      haveI : NeZero (p^k) := ⟨pow_ne_zero _ hp.ne_zero⟩
      have hpk : p ∣ p^k := by simpa using Nat.pow_dvd_pow p hk
      have hpow : p^k ∣ p^(k+1) := pow_dvd_pow p (Nat.le_succ k)
      have hpsucc : p ∣ p^(k+1) := hpk.trans hpow
      let ψ : ZMod (p^(k+1)) →+* ZMod (p^k) := ZMod.castHom hpow (ZMod (p^k))
      let ψp : ZMod (p^(k+1)) →+* ZMod p := ZMod.castHom hpsucc (ZMod p)
      let zbar : Fin n → ZMod (p^k) := fun i => ψ (z i)
      let wbar : Fin n → ZMod (p^k) := fun i => ψ (w i)
      let mbar : Fin n → ZMod (p^k) := fun j => ψ (m j)
      have hzbar : ∀ j, ∑ i : Fin n,
          Polynomial.eval (zbar i) (Polynomial.map (Int.castRingHom (ZMod (p^k))) (phi j)) = mbar j := by
        intro j
        have h := congrArg ψ (hz j)
        rw [map_sum ψ] at h
        calc ∑ i : Fin n, Polynomial.eval (zbar i) (Polynomial.map (Int.castRingHom (ZMod (p^k))) (phi j))
            = ∑ i : Fin n, ψ (Polynomial.eval (z i) (Polynomial.map (Int.castRingHom (ZMod (p^(k+1)))) (phi j))) := by
                apply Finset.sum_congr rfl
                intro i _
                dsimp [zbar]
                exact (castHom_eval_map (M := p^k) (N := p^(k+1)) hpow (phi j) (z i)).symm
          _ = ψ (∑ i : Fin n, Polynomial.eval (z i) (Polynomial.map (Int.castRingHom (ZMod (p^(k+1)))) (phi j))) :=
                (map_sum ψ _ _).symm
          _ = mbar j := by rw [hz j]
      have hwbar : ∀ j, ∑ i : Fin n,
          Polynomial.eval (wbar i) (Polynomial.map (Int.castRingHom (ZMod (p^k))) (phi j)) = mbar j := by
        intro j
        have h := congrArg ψ (hw j)
        rw [map_sum ψ] at h
        calc ∑ i : Fin n, Polynomial.eval (wbar i) (Polynomial.map (Int.castRingHom (ZMod (p^k))) (phi j))
            = ∑ i : Fin n, ψ (Polynomial.eval (w i) (Polynomial.map (Int.castRingHom (ZMod (p^(k+1)))) (phi j))) := by
                apply Finset.sum_congr rfl
                intro i _
                dsimp [wbar]
                exact (castHom_eval_map (M := p^k) (N := p^(k+1)) hpow (phi j) (w i)).symm
          _ = ψ (∑ i : Fin n, Polynomial.eval (w i) (Polynomial.map (Int.castRingHom (ZMod (p^(k+1)))) (phi j))) :=
                (map_sum ψ _ _).symm
          _ = mbar j := by rw [hw j]
      have hcomp := ZMod.castHom_comp hpk hpow
      have hcastzbar : ∀ i, ((zbar i).cast : ZMod p) = ((z i).cast : ZMod p) := by
        intro i
        dsimp [zbar, ψ, ψp]
        have h1 : (ZMod.castHom hpk (ZMod p)) (ZMod.castHom hpow (ZMod (p^k)) (z i)) =
            (ZMod.castHom (hpk.trans hpow) (ZMod p)) (z i) := by
          exact DFunLike.congr_fun hcomp (z i)
        simpa [ZMod.castHom_apply] using h1
      have hcastwbar : ∀ i, ((wbar i).cast : ZMod p) = ((w i).cast : ZMod p) := by
        intro i
        dsimp [wbar, ψ, ψp]
        have h1 : (ZMod.castHom hpk (ZMod p)) (ZMod.castHom hpow (ZMod (p^k)) (w i)) =
            (ZMod.castHom (hpk.trans hpow) (ZMod p)) (w i) := by
          exact DFunLike.congr_fun hcomp (w i)
        simpa [ZMod.castHom_apply] using h1
      have hcastbar : ∀ i, ((zbar i).cast : ZMod p) = ((wbar i).cast : ZMod p) := by
        intro i
        rw [hcastzbar i, hcastwbar i, hcast i]
      have hdetbar : (Matrix.of fun (j i : Fin n) =>
          Polynomial.eval ((zbar i).cast) (Polynomial.map (Int.castRingHom (ZMod p)) (Polynomial.derivative (phi j)))).det ≠ 0 := by
        have hmat : (Matrix.of fun (j i : Fin n) =>
            Polynomial.eval ((zbar i).cast) (Polynomial.map (Int.castRingHom (ZMod p)) (Polynomial.derivative (phi j)))) =
            (Matrix.of fun (j i : Fin n) =>
              Polynomial.eval ((z i).cast) (Polynomial.map (Int.castRingHom (ZMod p)) (Polynomial.derivative (phi j)))) := by
          ext j i; simp only [Matrix.of_apply]; rw [hcastzbar i]
        rw [hmat]; exact hdet
      have hzbarwbar : zbar = wbar :=
        ih n phi mbar zbar wbar hzbar hwbar hcastbar hdetbar
      have hsq : ∀ i, (z i - w i) * (z i - w i) = 0 := by
        intro i
        exact sq_zero_of_castHom_eq hp hk (z i) (w i) (congrFun hzbarwbar i)
      let d : Fin n → ZMod (p^(k+1)) := fun i => z i - w i
      let A : Matrix (Fin n) (Fin n) (ZMod (p^(k+1))) := Matrix.of fun j i =>
        Polynomial.eval (w i) (Polynomial.map (Int.castRingHom (ZMod (p^(k+1)))) (Polynomial.derivative (phi j)))
      have hdiff : ∀ j, ∑ i : Fin n, d i * A j i = 0 := by
        intro j
        have hz_eq : ∀ i, Polynomial.eval (z i) (Polynomial.map (Int.castRingHom (ZMod (p^(k+1)))) (phi j)) =
            Polynomial.eval (w i) (Polynomial.map (Int.castRingHom (ZMod (p^(k+1)))) (phi j)) + d i * A j i := by
          intro i
          have h := eval_add_of_sq_zero
            ((phi j).map (Int.castRingHom (ZMod (p^(k+1))))) (w i) (z i - w i) (hsq i)
          have hwz : w i + (z i - w i) = z i := by abel
          rw [hwz] at h
          rw [h]
          have hderiv : Polynomial.derivative
              ((phi j).map (Int.castRingHom (ZMod (p^(k+1))))) =
              (Polynomial.derivative (phi j)).map (Int.castRingHom (ZMod (p^(k+1)))) :=
            Polynomial.derivative_map (phi j) _
          rw [hderiv]
          dsimp [A, d]
        have hsum : (∑ i : Fin n, Polynomial.eval (w i) (Polynomial.map (Int.castRingHom (ZMod (p^(k+1)))) (phi j))) +
            ∑ i : Fin n, d i * A j i = m j := by
          calc (∑ i : Fin n, Polynomial.eval (w i)
                  (Polynomial.map (Int.castRingHom (ZMod (p^(k+1)))) (phi j))) +
                ∑ i : Fin n, d i * A j i
              = ∑ i : Fin n, (Polynomial.eval (w i)
                  (Polynomial.map (Int.castRingHom (ZMod (p^(k+1)))) (phi j)) + d i * A j i) :=
                (Finset.sum_add_distrib).symm
            _ = ∑ i : Fin n, Polynomial.eval (z i)
                  (Polynomial.map (Int.castRingHom (ZMod (p^(k+1)))) (phi j)) := by
                apply Finset.sum_congr rfl; intro i _; exact (hz_eq i).symm
            _ = m j := hz j
        rw [hw j] at hsum
        have h0 : m j + (∑ i : Fin n, d i * A j i) = m j + 0 := by
          simpa using hsum
        exact add_left_cancel h0
      have hAvec : A.mulVec d = 0 := by
        funext j
        have h := hdiff j
        simpa [Matrix.mulVec, dotProduct, A, d, mul_comm] using h
      have hcastA : A.map ψp =
          (Matrix.of fun (j i : Fin n) =>
            Polynomial.eval ((z i).cast) (Polynomial.map (Int.castRingHom (ZMod p)) (Polynomial.derivative (phi j)))) := by
        ext j i
        have h := castHom_eval_map (M := p) (N := p^(k+1)) hpsucc
          (Polynomial.derivative (phi j)) (w i)
        have hzwi : (ZMod.castHom hpsucc (ZMod p) (w i)) = ((z i).cast : ZMod p) := by
          rw [ZMod.castHom_apply]
          exact (hcast i).symm
        change ψp (A j i) = _
        rw [show ψp (A j i) = ZMod.castHom hpsucc (ZMod p)
            (Polynomial.eval (w i) (Polynomial.map (Int.castRingHom (ZMod (p^(k+1)))) (Polynomial.derivative (phi j)))) from by
          dsimp [A, ψp]]
        rw [h]
        have hzw : (ZMod.castHom hpsucc (ZMod p) (w i)) = ((z i).cast : ZMod p) := by
          rw [ZMod.castHom_apply]
          exact (hcast i).symm
        rw [hzw]
        rfl
      have hdet_unit : IsUnit A.det := by
        apply isUnit_of_castHom_ne_zero hp (s := k+1) (by omega)
        have hdetmap : (A.map ψp).det ≠ 0 := by
          rw [hcastA]; exact hdet
        have hmapdet : ψp A.det = (A.map ψp).det := by
          rw [RingHom.map_det]
          congr 1
        rw [hmapdet]; exact hdetmap
      have hAunit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr hdet_unit
      obtain ⟨u, hu⟩ := hAunit
      let B : Matrix (Fin n) (Fin n) (ZMod (p^(k+1))) := ↑u⁻¹
      have hBA : B * A = 1 := by
        rw [← hu]
        simp [B]
      have hdzero : d = 0 := by
        have hstep : B.mulVec (A.mulVec d) = 0 := by rw [hAvec]; simp
        rw [Matrix.mulVec_mulVec, hBA] at hstep
        simpa using hstep
      funext i
      have hi := congrFun hdzero i
      dsimp [d] at hi
      exact sub_eq_zero.mp hi


private lemma eval_int_cast_castHom {M N : ℕ} [NeZero M] [NeZero N] (hdiv : M ∣ N)
    (q : Polynomial ℤ) (r : ZMod N) :
    ((((q.eval (r.val : ℕ) : ℤ)) : ZMod M)) =
      Polynomial.eval (ZMod.castHom hdiv (ZMod M) r)
        (Polynomial.map (Int.castRingHom (ZMod M)) q) := by
  classical
  let f : ℤ →+* ZMod M := Int.castRingHom (ZMod M)
  let x : ZMod M := ZMod.castHom hdiv (ZMod M) r
  have hx : f (((r.val : ℕ) : ℤ)) = x := by
    change (((r.val : ℕ) : ℤ) : ZMod M) = x
    rw [Int.cast_natCast]
    dsimp [x]
    rw [ZMod.cast_eq_val]
  have h : Polynomial.eval₂ f (f (((r.val : ℕ) : ℤ))) q =
      f (Polynomial.eval (((r.val : ℕ) : ℤ)) q) :=
    Polynomial.eval₂_at_apply f (((r.val : ℕ) : ℤ))
  rw [hx] at h
  calc ((((q.eval (r.val : ℕ) : ℤ)) : ZMod M))
      = f (Polynomial.eval (((r.val : ℕ) : ℤ)) q) := rfl
    _ = Polynomial.eval₂ f x q := h.symm
    _ = Polynomial.eval x (Polynomial.map f q) := (Polynomial.eval_map f x).symm

def VKWooleyDiagonalStatement : Prop :=
  ∀ (n : Nat) (phi : Fin n -> Polynomial Int) (p s : Nat) (m : Fin n -> ZMod (p ^ s)),
    (hp : p.Prime) -> (hs : 1 <= s) ->
    letI : NeZero (p ^ s) := ⟨pow_ne_zero _ hp.ne_zero⟩
    Fintype.card
      { z : Fin n -> ZMod (p ^ s) //
          (∀ j : Fin n,
             (∑ i : Fin n, (((phi j).eval ((z i).val : Nat) : Int) : ZMod (p ^ s))) = m j) ∧
          ¬ ((p : Int) ∣
            (Matrix.of fun (i j : Fin n) =>
              (Polynomial.derivative (phi j)).eval (((z i).val : Nat) : Int)).det) }
      ≤ ∏ j : Fin n, (phi j).natDegree

theorem vk_wooley_diagonal : VKWooleyDiagonalStatement := by
  classical
  intro n phi p s m hp hs
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : NeZero (p^s) := ⟨pow_ne_zero _ hp.ne_zero⟩
  by_cases hn0 : n = 0
  · subst hn0
    haveI : Subsingleton {z : Fin 0 → ZMod (p^s) //
        (∀ j : Fin 0, (∑ i : Fin 0, (((phi j).eval ((z i).val : Nat) : Int) : ZMod (p^s))) = m j) ∧
        ¬ ((p : Int) ∣ (Matrix.of fun (i j : Fin 0) =>
          (Polynomial.derivative (phi j)).eval (((z i).val : Nat) : Int)).det)} := by
      refine ⟨fun a b => Subtype.ext ?_⟩
      funext i
      exact Fin.elim0 i
    have hle : Fintype.card {z : Fin 0 → ZMod (p^s) //
        (∀ j : Fin 0, (∑ i : Fin 0, (((phi j).eval ((z i).val : Nat) : Int) : ZMod (p^s))) = m j) ∧
        ¬ ((p : Int) ∣ (Matrix.of fun (i j : Fin 0) =>
          (Polynomial.derivative (phi j)).eval (((z i).val : Nat) : Int)).det)} ≤ 1 := by
      have h := Fintype.card_subtype_le (p := fun z : Fin 0 → ZMod (p^s) =>
        (∀ j : Fin 0, (∑ i : Fin 0, (((phi j).eval ((z i).val : Nat) : Int) : ZMod (p^s))) = m j) ∧
        ¬ ((p : Int) ∣ (Matrix.of fun (i j : Fin 0) =>
          (Polynomial.derivative (phi j)).eval (((z i).val : Nat) : Int)).det))
      simpa using h
    simpa using hle
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
  by_cases hzero : ∃ j, (phi j).natDegree = 0
  · obtain ⟨j, hj0⟩ := hzero
    have hprod : ∏ k : Fin n, (phi k).natDegree = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) hj0
    rw [hprod, Nat.le_zero]
    rw [Fintype.card_eq_zero_iff]
    refine ⟨fun z => ?_⟩
    apply z.2.2
    have hderiv : Polynomial.derivative (phi j) = 0 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hj0]
      simp
    rw [Matrix.det_eq_zero_of_column_eq_zero j (fun i => by simp [hderiv])]
    exact dvd_zero _
  push_neg at hzero
  have hdpos : ∀ j, 0 < (phi j).natDegree := fun j => Nat.pos_of_ne_zero (hzero j)
  let F : Fin n → Polynomial (ZMod p) := fun j => (phi j).map (Int.castRingHom (ZMod p))
  let hdiv : p ∣ p^s := by simpa using Nat.pow_dvd_pow p hs
  let mbar : Fin n → ZMod p := fun j => ZMod.castHom hdiv (ZMod p) (m j)
  let Ss := {z : Fin n → ZMod (p^s) //
      (∀ j : Fin n,
        (∑ i : Fin n, (((phi j).eval ((z i).val : Nat) : Int) : ZMod (p^s))) = m j) ∧
      ¬ ((p : Int) ∣ (Matrix.of fun (i j : Fin n) =>
        (Polynomial.derivative (phi j)).eval (((z i).val : Nat) : Int)).det)}
  let Sp := {x : Fin n → ZMod p //
      (∀ j, ∑ i : Fin n, Polynomial.eval (x i) (F j) = mbar j) ∧
      (Matrix.of fun (j i : Fin n) =>
        Polynomial.eval (x i) (Polynomial.derivative (F j))).det ≠ 0}
  have hcastint : ∀ (n : ℤ), ZMod.castHom hdiv (ZMod p) ((n : ZMod (p^s))) = (n : ZMod p) := by
    intro n
    rw [ZMod.castHom_apply]
    exact ZMod.cast_intCast hdiv n
  have hz_eq_map : ∀ (z : Ss) (j : Fin n),
      ∑ i : Fin n, Polynomial.eval (ZMod.castHom hdiv (ZMod p) (z.1 i)) (F j) = mbar j := by
    intro z j
    have h := congrArg (ZMod.castHom hdiv (ZMod p)) (z.2.1 j)
    rw [map_sum] at h
    calc ∑ i : Fin n, Polynomial.eval (ZMod.castHom hdiv (ZMod p) (z.1 i)) (F j)
        = ∑ i : Fin n, ((((phi j).eval (((z.1 i).val : ℕ) : ℤ)) : ℤ) : ZMod p) := by
          apply Finset.sum_congr rfl
          intro i _
          dsimp [F]
          exact (eval_int_cast_castHom (M := p) (N := p^s) hdiv (phi j) (z.1 i)).symm
      _ = ∑ i : Fin n, ZMod.castHom hdiv (ZMod p)
            ((((phi j).eval (((z.1 i).val : ℕ) : ℤ)) : ℤ) : ZMod (p^s)) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [hcastint]
      _ = mbar j := by simpa [mbar] using h
  have hdet_map : ∀ z : Ss,
      (Matrix.of fun (j i : Fin n) =>
        Polynomial.eval (ZMod.castHom hdiv (ZMod p) (z.1 i))
          (Polynomial.derivative (F j))).det ≠ 0 := by
    intro z
    let Mint : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun (i j : Fin n) =>
      (Polynomial.derivative (phi j)).eval (((z.1 i).val : Nat) : Int)
    have hnonzero : ¬ ((p : ℤ) ∣ Mint.det) := z.2.2
    have hM : (Matrix.of fun (j i : Fin n) =>
        Polynomial.eval (ZMod.castHom hdiv (ZMod p) (z.1 i))
          (Polynomial.derivative (F j))) =
        (Mint.map (Int.castRingHom (ZMod p))).transpose := by
      ext j i
      simp only [Matrix.of_apply, Matrix.transpose_apply, Matrix.map_apply]
      have hderiv : Polynomial.derivative (F j) =
          (Polynomial.derivative (phi j)).map (Int.castRingHom (ZMod p)) := by
        dsimp [F]; rw [Polynomial.derivative_map]
      rw [hderiv]
      exact (eval_int_cast_castHom (M := p) (N := p^s) hdiv (Polynomial.derivative (phi j)) (z.1 i)).symm
    rw [hM, Matrix.det_transpose]
    have hmapdet : (Mint.map (Int.castRingHom (ZMod p))).det =
        (((Mint.det : ℤ)) : ZMod p) := by
      have h := RingHom.map_det (Int.castRingHom (ZMod p)) Mint
      rw [show (Int.castRingHom (ZMod p)).mapMatrix Mint =
          Mint.map (Int.castRingHom (ZMod p)) from by ext i j; rfl] at h
      exact h.symm
    rw [hmapdet]
    intro hzero
    apply hnonzero
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd Mint.det p).mp hzero
  let fmap : Ss → Sp := fun z =>
    ⟨fun i => ZMod.castHom hdiv (ZMod p) (z.1 i), hz_eq_map z, hdet_map z⟩
  have hfmap_inj : Function.Injective fmap := by
    intro z w hzw
    have hcast : ∀ i, ((z.1 i).cast : ZMod p) = ((w.1 i).cast : ZMod p) := by
      intro i
      have h := congrFun (congrArg Subtype.val hzw) i
      simpa [ZMod.castHom_apply] using h
    have hz_ring : ∀ j, ∑ i : Fin n,
        Polynomial.eval (z.1 i) (Polynomial.map (Int.castRingHom (ZMod (p^s))) (phi j)) = m j := by
      intro j
      have h := z.2.1 j
      calc ∑ i : Fin n, Polynomial.eval (z.1 i)
            (Polynomial.map (Int.castRingHom (ZMod (p^s))) (phi j))
          = ∑ i : Fin n, ((((phi j).eval (((z.1 i).val : ℕ) : ℤ)) : ℤ) : ZMod (p^s)) := by
            apply Finset.sum_congr rfl
            intro i _
            exact (eval_int_cast_eq_map (N := p^s) (phi j) (z.1 i)).symm
        _ = m j := h
    have hw_ring : ∀ j, ∑ i : Fin n,
        Polynomial.eval (w.1 i) (Polynomial.map (Int.castRingHom (ZMod (p^s))) (phi j)) = m j := by
      intro j
      have h := w.2.1 j
      calc ∑ i : Fin n, Polynomial.eval (w.1 i)
            (Polynomial.map (Int.castRingHom (ZMod (p^s))) (phi j))
          = ∑ i : Fin n, ((((phi j).eval (((w.1 i).val : ℕ) : ℤ)) : ℤ) : ZMod (p^s)) := by
            apply Finset.sum_congr rfl
            intro i _
            exact (eval_int_cast_eq_map (N := p^s) (phi j) (w.1 i)).symm
        _ = m j := h
    have hdet_ring : (Matrix.of fun (j i : Fin n) =>
        Polynomial.eval ((z.1 i).cast) (Polynomial.map (Int.castRingHom (ZMod p))
          (Polynomial.derivative (phi j)))).det ≠ 0 := by
      have hm : (Matrix.of fun (j i : Fin n) =>
            Polynomial.eval ((z.1 i).cast) (Polynomial.map (Int.castRingHom (ZMod p))
              (Polynomial.derivative (phi j)))) =
          (Matrix.of fun (j i : Fin n) =>
            Polynomial.eval (ZMod.castHom hdiv (ZMod p) (z.1 i))
              (Polynomial.derivative (F j))) := by
        ext j i
        simp [F, Polynomial.derivative_map, ZMod.castHom_apply]
      rw [hm]
      exact hdet_map z
    have heq := zmod_solutions_injective p hp s hs n phi m z.1 w.1 hz_ring hw_ring hcast hdet_ring
    exact Subtype.ext heq
  have hcard_le : Fintype.card Ss ≤ Fintype.card Sp :=
    Fintype.card_le_of_injective fmap hfmap_inj
  have hmain : Fintype.card Sp ≤ ∏ j : Fin n, (phi j).natDegree := by
    have h := card_nonsingular_diagonal_le (ZMod p) n hn1 F (fun j => (phi j).natDegree)
      hdpos (fun j => Polynomial.natDegree_map_le) mbar
    simpa [Sp] using h
  exact hcard_le.trans hmain

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

