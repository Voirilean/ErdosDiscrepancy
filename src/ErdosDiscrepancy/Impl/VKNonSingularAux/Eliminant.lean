import Mathlib

/-!
# Eliminant existence (Matoušek Lemma 9.3)

This file provides `VKEliminantStatement` and its proof `vk_eliminant`.

Statement source: `docs/shared/notes/M02D6C2A1CBC_WOOLEY-plan.md`,
`VKEliminantStatement` (item 2 of the elementary route to Ford's Lemma 2.4 /
Wooley's lemma).  Mathematically this is Lemma 9.3 of J. Matoušek,
*Polynomials*, a chapter for the Mathematics++ Lecture Notes
(`https://kam.mff.cuni.cz/~matousek/polychap.pdf`), cf. Chen–Kayal–Wigderson,
*Partial derivatives in arithmetic complexity and beyond*, §5.

Given a field `K`, polynomials `f_j ∈ K[x_1,…,x_d]` with `1 ≤ kk j` and
`deg f_j ≤ kk j`, and a linear polynomial `π` (`totalDegree π ≤ 1`), there is
a nonzero `h ∈ K[y_1,…,y_d,z]` with `h(f_1,…,f_d,π) = 0` identically and
`deg_z h ≤ D = ∏ j, kk j`.

Proof outline (following the plan): take the exponent box
`A(W) = {α : ℕ^(d+1) | ∑ kk_i α_i + α_last ≤ W, α_last ≤ D}` with
`W = 2 d D^2 + D`.  Counting gives `|A(W)| > C(W+d,d)`:
`|A(W)| ≥ (D+1) N(W-D)` where `N(T) = #{α : ℕ^d | ∑ kk_i α_i ≤ T}`, and
`D * N(T) ≥ C(T+d,d) = |B(T)| = #{β : ℕ^d | ∑ β_i ≤ T}` via the residue-class
partition modulo `kk_i`.  Choosing `W` large with the binomial/geometric bound
`(1 + D/N)^d < (D+1)/D` makes `|A(W)|` exceed the dimension `C(W+d,d)` of the
space of degree-`≤ W` polynomials in `d` variables.  Substitution
`y_i ↦ f_i`, `z ↦ π` is therefore linearly dependent on the monomials with
exponents in `A(W)`, and any nonzero coefficient vector gives the desired `h`.
-/

noncomputable section

open scoped BigOperators Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

private def vkB (n T : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset (fun _ : Fin n => Finset.range (T + 1))).filter
    (fun a => ∑ i, a i ≤ T)

private lemma mem_vkB_iff {n T : ℕ} {a : Fin n → ℕ} :
    a ∈ vkB n T ↔ (∀ i, a i ≤ T) ∧ ∑ i, a i ≤ T := by
  simp [vkB, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff]

private lemma sum_range_choose_add (n T : ℕ) :
    ∑ s ∈ Finset.range (T + 1), Nat.choose (s + n) n =
      Nat.choose (T + 1 + n) (n + 1) := by
  induction T with
  | zero =>
      simp
      rw [show 1 + n = n + 1 by omega, Nat.choose_self]
  | succ T ih =>
      rw [Finset.sum_range_succ, ih]
      have h := Nat.choose_succ_succ (T + 1 + n) n
      have hidx : T + 1 + 1 + n = (T + 1 + n).succ := by omega
      rw [hidx, h, Nat.add_comm]

private lemma card_vkB (n T : ℕ) : (vkB n T).card = Nat.choose (T + n) n := by
  induction n generalizing T with
  | zero =>
      simp [vkB]
  | succ n ih =>
      have hselfiber : ∀ k ∈ Finset.range (T + 1),
          ((vkB (n + 1) T).filter (fun a => a (Fin.last n) = k)).card =
            (vkB n (T - k)).card := by
        intro k hk
        have hk_le : k ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        symm
        refine Finset.card_nbij' (fun g : Fin n → ℕ => Fin.snoc g k)
          (fun a : Fin (n + 1) → ℕ => Fin.init a) ?_ ?_ ?_ ?_
        · intro g hg
          change g ∈ vkB n (T - k) at hg
          rw [mem_vkB_iff] at hg
          change Fin.snoc g k ∈ (vkB (n + 1) T).filter (fun a => a (Fin.last n) = k)
          rw [Finset.mem_filter]
          obtain ⟨hgcoord, hgsum⟩ := hg
          refine ⟨?_, ?_⟩
          · rw [mem_vkB_iff]
            refine ⟨?_, ?_⟩
            · intro i
              refine Fin.lastCases ?_ ?_ i
              · simpa using hk_le
              · intro j
                simpa using (hgcoord j).trans (Nat.sub_le T k)
            · rw [Fin.sum_univ_castSucc]
              simp only [Fin.snoc_castSucc, Fin.snoc_last]
              exact (add_le_add_right hgsum k).trans_eq (Nat.sub_add_cancel hk_le)
          · simp [Fin.snoc_last]
        · intro a ha
          change a ∈ (vkB (n + 1) T).filter (fun a => a (Fin.last n) = k) at ha
          rw [Finset.mem_filter] at ha
          obtain ⟨haB, halast⟩ := ha
          change Fin.init a ∈ vkB n (T - k)
          rw [mem_vkB_iff] at haB ⊢
          obtain ⟨hacoord, hasum⟩ := haB
          have hsum_split : ∑ i : Fin (n + 1), a i =
              (∑ i : Fin n, Fin.init a i) + k := by
            conv_lhs => rw [← Fin.snoc_init_self a]
            rw [Fin.sum_univ_castSucc]
            simp only [Fin.snoc_castSucc, Fin.snoc_last]
            rw [halast]
          have hsum_a : (∑ i : Fin n, Fin.init a i) + k ≤ T := by
            rw [← hsum_split]
            exact hasum
          have hsum_init_le : ∑ i : Fin n, Fin.init a i ≤ T - k := by omega
          refine ⟨?_, hsum_init_le⟩
          intro i
          have hsingle : Fin.init a i ≤ ∑ j : Fin n, Fin.init a j :=
            Finset.single_le_sum (fun j _ => Nat.zero_le (Fin.init a j)) (Finset.mem_univ i)
          exact hsingle.trans hsum_init_le
        · intro g hg
          funext i
          simp [Fin.init, Fin.snoc_castSucc]
        · intro a ha
          change a ∈ (vkB (n + 1) T).filter (fun a => a (Fin.last n) = k) at ha
          rw [Finset.mem_filter] at ha
          obtain ⟨haB, halast⟩ := ha
          rw [← halast]
          exact Fin.snoc_init_self a
      have hmaps : Set.MapsTo (fun a : Fin (n + 1) → ℕ => a (Fin.last n))
          ↑(vkB (n + 1) T) ↑(Finset.range (T + 1)) := by
        intro a ha
        change a ∈ vkB (n + 1) T at ha
        rw [mem_vkB_iff] at ha
        have hlast : a (Fin.last n) ≤ T := ha.1 (Fin.last n)
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le hlast)
      calc
        (vkB (n + 1) T).card
            = ∑ k ∈ Finset.range (T + 1),
                ((vkB (n + 1) T).filter (fun a => a (Fin.last n) = k)).card :=
              Finset.card_eq_sum_card_fiberwise hmaps
        _ = ∑ k ∈ Finset.range (T + 1), (vkB n (T - k)).card := by
              apply Finset.sum_congr rfl
              intro k hk
              exact hselfiber k hk
        _ = ∑ k ∈ Finset.range (T + 1), Nat.choose (T - k + n) n := by
              apply Finset.sum_congr rfl
              intro k hk
              rw [ih]
        _ = ∑ k ∈ Finset.range (T + 1), Nat.choose (k + n) n := by
              exact Finset.sum_range_reflect (fun s => Nat.choose (s + n) n) (T + 1)
        _ = Nat.choose (T + 1 + n) (n + 1) := sum_range_choose_add n T
        _ = Nat.choose (T + (n + 1)) (n + 1) := by
              have h : T + 1 + n = T + (n + 1) := by omega
              rw [h]

private def vkN (d : ℕ) (kk : Fin d → ℕ) (T : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset (fun _ : Fin d => Finset.range (T + 1))).filter
    (fun a => ∑ i, kk i * a i ≤ T)

private lemma mem_vkN_iff {d T : ℕ} {kk : Fin d → ℕ} {a : Fin d → ℕ} :
    a ∈ vkN d kk T ↔ (∀ i, a i ≤ T) ∧ ∑ i, kk i * a i ≤ T := by
  simp [vkN, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff]

private lemma choose_le_card_vkN (d T : ℕ) (kk : Fin d → ℕ)
    (hkk : ∀ i, 1 ≤ kk i) :
    Nat.choose (T + d) d ≤ (∏ i, kk i) * (vkN d kk T).card := by
  let R := (i : Fin d) → Fin (kk i)
  let res : (Fin d → ℕ) → R := fun a i =>
    ⟨a i % kk i, Nat.mod_lt _ (by have := hkk i; omega)⟩
  have hmaps : ∀ a ∈ vkB d T, res a ∈ (Finset.univ : Finset R) :=
    fun _ _ => Finset.mem_univ _
  have hcard : (vkB d T).card =
      ∑ r : R, ((vkB d T).filter (fun a => res a = r)).card := by
    simpa using Finset.card_eq_sum_card_fiberwise (s := vkB d T) (f := res)
      (t := Finset.univ) hmaps
  have hfiber : ∀ r : R,
      ((vkB d T).filter (fun a => res a = r)).card ≤ (vkN d kk T).card := by
    intro r
    let q : (Fin d → ℕ) → (Fin d → ℕ) := fun a i => a i / kk i
    refine Finset.card_le_card_of_injOn q ?_ ?_
    · intro a ha
      change a ∈ (vkB d T).filter (fun a => res a = r) at ha
      rw [Finset.mem_filter] at ha
      obtain ⟨haB, hres⟩ := ha
      change q a ∈ vkN d kk T
      rw [mem_vkN_iff]
      rw [mem_vkB_iff] at haB
      obtain ⟨hacoord, hasum⟩ := haB
      refine ⟨?_, ?_⟩
      · intro i
        exact (Nat.div_le_self (a i) (kk i)).trans (hacoord i)
      · have hterm : ∀ i, kk i * q a i ≤ a i := by
          intro i
          have h := Nat.div_mul_le_self (a i) (kk i)
          simpa [q, mul_comm] using h
        exact (Finset.sum_le_sum (fun i _ => hterm i)).trans hasum
    · intro a ha b hb hq
      change a ∈ (vkB d T).filter (fun a => res a = r) at ha
      change b ∈ (vkB d T).filter (fun a => res a = r) at hb
      rw [Finset.mem_filter] at ha hb
      obtain ⟨_, hra⟩ := ha
      obtain ⟨_, hrb⟩ := hb
      have hres_eq : res a = res b := hra.trans hrb.symm
      funext i
      have hmod : a i % kk i = b i % kk i := by
        have := congrArg Fin.val (congrFun hres_eq i)
        simpa [res] using this
      have hdiv : a i / kk i = b i / kk i := congrFun hq i
      calc a i = kk i * (a i / kk i) + a i % kk i :=
            (Nat.div_add_mod (a i) (kk i)).symm
        _ = kk i * (b i / kk i) + b i % kk i := by rw [hdiv, hmod]
        _ = b i := Nat.div_add_mod (b i) (kk i)
  have hsum_le : (vkB d T).card ≤
      ∑ r : R, (vkN d kk T).card := by
    rw [hcard]
    exact Finset.sum_le_sum (fun r _ => hfiber r)
  have hRcard : Fintype.card R = ∏ i, kk i := by
    simp [R, Fintype.card_pi]
  calc
    Nat.choose (T + d) d = (vkB d T).card := (card_vkB d T).symm
    _ ≤ ∑ r : R, (vkN d kk T).card := hsum_le
    _ = Fintype.card R * (vkN d kk T).card := by
          simp [Finset.sum_const, nsmul_eq_mul]
    _ = (∏ i, kk i) * (vkN d kk T).card := by rw [hRcard]

private def vkA (d : ℕ) (kk : Fin d → ℕ) (D W : ℕ) : Finset (Fin (d + 1) → ℕ) :=
  (Fintype.piFinset (fun _ : Fin (d + 1) => Finset.range (W + 1))).filter
    (fun a => (∑ i : Fin d, kk i * a i.castSucc) + a (Fin.last d) ≤ W ∧
      a (Fin.last d) ≤ D)

private lemma mem_vkA_iff {d D W : ℕ} {kk : Fin d → ℕ} {a : Fin (d + 1) → ℕ} :
    a ∈ vkA d kk D W ↔
      (∀ i, a i ≤ W) ∧
        ((∑ i : Fin d, kk i * a i.castSucc) + a (Fin.last d) ≤ W ∧
          a (Fin.last d) ≤ D) := by
  simp [vkA, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff]

private lemma card_vkN_mul_le_vkA (d : ℕ) (kk : Fin d → ℕ) (D W : ℕ)
    (hDW : D ≤ W) :
    (D + 1) * (vkN d kk (W - D)).card ≤ (vkA d kk D W).card := by
  let S : Finset (Fin (D + 1) × (Fin d → ℕ)) :=
    (Finset.univ : Finset (Fin (D + 1))) ×ˢ (vkN d kk (W - D))
  let f : Fin (D + 1) × (Fin d → ℕ) → (Fin (d + 1) → ℕ) :=
    fun p => Fin.snoc p.2 (p.1 : ℕ)
  have hS : S.card = (D + 1) * (vkN d kk (W - D)).card := by
    simp [S, Finset.card_product]
  have hle : S.card ≤ (vkA d kk D W).card := by
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro p hp
      simp only [S, Finset.mem_product, Finset.mem_univ, true_and] at hp
      change p.2 ∈ vkN d kk (W - D) at hp
      rw [mem_vkN_iff] at hp
      obtain ⟨hcoord, hsum⟩ := hp
      change Fin.snoc p.2 (p.1 : ℕ) ∈ vkA d kk D W
      rw [mem_vkA_iff]
      have hleD : (p.1 : ℕ) ≤ D := Nat.lt_succ_iff.mp p.1.2
      refine ⟨?_, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simpa [Fin.snoc_last] using hleD.trans hDW
        · intro j
          simpa [Fin.snoc_castSucc] using (hcoord j).trans (Nat.sub_le W D)
      · have hle := (add_le_add hsum hleD).trans_eq (Nat.sub_add_cancel hDW)
        simpa [Fin.snoc_castSucc, Fin.snoc_last] using hle
      · simpa [Fin.snoc_last] using hleD
    · intro p hp q hq hpq
      simp only [S, Finset.mem_product, Finset.mem_univ, true_and] at hp hq
      have hsnoc := Fin.snoc_inj.mp hpq
      refine Prod.ext ?_ hsnoc.1
      exact Fin.ext hsnoc.2
  calc
    (D + 1) * (vkN d kk (W - D)).card = S.card := hS.symm
    _ ≤ (vkA d kk D W).card := hle

private lemma one_add_div_pow_lt (d D : ℕ) (hd : 1 ≤ d) (hD : 1 ≤ D) :
    (1 + (D : ℚ) / ((2 * d * D ^ 2 + 1 : ℕ) : ℚ)) ^ d <
      ((D : ℚ) + 1) / (D : ℚ) := by
  let N : ℕ := 2 * d * D ^ 2 + 1
  let z : ℚ := (d : ℚ) * (D : ℚ) / (N : ℚ)
  have hDpos : (0 : ℚ) < (D : ℚ) := by exact_mod_cast (by omega : 0 < D)
  have hNpos_nat : 0 < N := by dsimp [N]; omega
  have hNpos : (0 : ℚ) < (N : ℚ) := by exact_mod_cast hNpos_nat
  have hD1pos : (0 : ℚ) < (D : ℚ) + 1 := by positivity
  have hz_nonneg : 0 ≤ z := by positivity
  -- z < 1/(2D)
  have hkey_nat : d * D * (2 * D) < N := by
    dsimp [N]
    have h : d * D * (2 * D) = 2 * d * D ^ 2 := by ring
    rw [h]; omega
  have hkey : (d : ℚ) * (D : ℚ) * (2 * (D : ℚ)) < (N : ℚ) := by
    have := (Nat.cast_lt (α := ℚ)).mpr hkey_nat
    simpa [Nat.cast_mul, Nat.cast_ofNat] using this
  have hz_lt_2D : z < 1 / (2 * (D : ℚ)) := by
    dsimp [z]
    have h2D : (0 : ℚ) < 2 * (D : ℚ) := by positivity
    rw [div_lt_div_iff hNpos h2D]
    simpa using hkey
  have htwoD_le : (D : ℚ) + 1 ≤ 2 * (D : ℚ) := by
    have hDq : (1 : ℚ) ≤ D := by exact_mod_cast hD
    linarith
  have hinv_le : 1 / (2 * (D : ℚ)) ≤ 1 / ((D : ℚ) + 1) := by
    have h2Dpos : (0 : ℚ) < 2 * (D : ℚ) := by positivity
    exact one_div_le_one_div_of_le hD1pos htwoD_le
  have hz_lt : z < 1 / ((D : ℚ) + 1) := hz_lt_2D.trans_le hinv_le
  -- binomial bound
  have hbin : (1 + (D : ℚ) / (N : ℚ)) ^ d ≤ ∑ k ∈ Finset.range (d + 1), z ^ k := by
    have hpow := add_pow ((D : ℚ) / (N : ℚ)) 1 d
    have hleft : (1 + (D : ℚ) / (N : ℚ)) ^ d =
        ((D : ℚ) / (N : ℚ) + 1) ^ d := by ring
    rw [hleft, hpow]
    apply Finset.sum_le_sum
    intro m hm
    have hchoose_nat := Nat.choose_le_pow d m
    have hchoose : ((Nat.choose d m : ℕ) : ℚ) ≤ (d : ℚ) ^ m := by
      exact_mod_cast hchoose_nat
    have hxnonneg : 0 ≤ (D : ℚ) / (N : ℚ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hchoose (pow_nonneg hxnonneg m)
    calc
      ((D : ℚ) / (N : ℚ)) ^ m * 1 ^ (d - m) * ((Nat.choose d m : ℕ) : ℚ)
          = ((D : ℚ) / (N : ℚ)) ^ m * ((Nat.choose d m : ℕ) : ℚ) := by ring
      _ ≤ ((D : ℚ) / (N : ℚ)) ^ m * (d : ℚ) ^ m := hmul
      _ = z ^ m := by
            rw [← mul_pow]
            congr 1
            dsimp [z]
            ring
  -- geometric bound
  have hz_lt_one : z < 1 := by
    have hle : 1 / ((D : ℚ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hDq : (1 : ℚ) ≤ D := by exact_mod_cast hD
      linarith
    exact hz_lt.trans_le hle
  have hz_ne_one : z ≠ 1 := ne_of_lt hz_lt_one
  have h1z_pos : 0 < 1 - z := by linarith
  have hgeom : ∑ k ∈ Finset.range (d + 1), z ^ k ≤ 1 / (1 - z) := by
    rw [geom_sum_eq hz_ne_one (d + 1)]
    have hq : (z ^ (d + 1) - 1) / (z - 1) = (1 - z ^ (d + 1)) / (1 - z) := by
      have hz1 : z - 1 ≠ 0 := by linarith
      have h1z : 1 - z ≠ 0 := by linarith
      field_simp [hz1, h1z]
      ring
    rw [hq]
    have hnum : 1 - z ^ (d + 1) ≤ 1 := by
      have : 0 ≤ z ^ (d + 1) := pow_nonneg hz_nonneg _
      linarith
    exact (div_le_div_iff_of_pos_right h1z_pos).mpr hnum
  -- strict final bound
  have hstrict : 1 / (1 - z) < ((D : ℚ) + 1) / (D : ℚ) := by
    have hDfrac_pos : 0 < (D : ℚ) / ((D : ℚ) + 1) := by positivity
    have hfrac_eq : (1 : ℚ) - 1 / ((D : ℚ) + 1) = (D : ℚ) / ((D : ℚ) + 1) := by
      field_simp
    have hlt : (D : ℚ) / ((D : ℚ) + 1) < 1 - z := by
      rw [← hfrac_eq]
      linarith [hz_lt]
    have hinv := one_div_lt_one_div_of_lt hDfrac_pos hlt
    have hrew : 1 / ((D : ℚ) / ((D : ℚ) + 1)) = ((D : ℚ) + 1) / (D : ℚ) := by
      field_simp
    rwa [hrew] at hinv
  exact lt_of_le_of_lt (le_trans hbin hgeom) hstrict

private lemma choose_lt_choose (d D : ℕ) (hd : 1 ≤ d) (hD : 1 ≤ D) :
    D * Nat.choose (2 * d * D ^ 2 + D + d) d <
      (D + 1) * Nat.choose (2 * d * D ^ 2 + d) d := by
  let n2 : ℕ := 2 * d * D ^ 2 + d
  let n1 : ℕ := 2 * d * D ^ 2 + D + d
  let N : ℕ := 2 * d * D ^ 2 + 1
  let q : ℚ := 1 + (D : ℚ) / (N : ℚ)
  have hn1 : n1 = n2 + D := by dsimp [n1, n2]; omega
  have hNpos_nat : 0 < N := by dsimp [N]; omega
  have hNpos : (0 : ℚ) < (N : ℚ) := by exact_mod_cast hNpos_nat
  have hDpos : (0 : ℚ) < (D : ℚ) := by exact_mod_cast (show 0 < D by omega)
  have hdesc1 : ((n1.descFactorial d : ℕ) : ℚ) =
      ∏ i ∈ Finset.range d, ((n1 - i : ℕ) : ℚ) := by
    rw [Nat.descFactorial_eq_prod_range]
    push_cast
    rfl
  have hdesc2 : ((n2.descFactorial d : ℕ) : ℚ) =
      ∏ i ∈ Finset.range d, ((n2 - i : ℕ) : ℚ) := by
    rw [Nat.descFactorial_eq_prod_range]
    push_cast
    rfl
  have hterm : ∀ i ∈ Finset.range d,
      ((n1 - i : ℕ) : ℚ) ≤ ((n2 - i : ℕ) : ℚ) * q := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hile : i ≤ d - 1 := by omega
    have hbi : N ≤ n2 - i := by
      dsimp [N, n2]
      omega
    have ha_eq : n1 - i = (n2 - i) + D := by
      dsimp [n1, n2]
      omega
    have hbq : (N : ℚ) ≤ ((n2 - i : ℕ) : ℚ) := by exact_mod_cast hbi
    have hfrac_nonneg : 0 ≤ (D : ℚ) / (N : ℚ) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hbq hfrac_nonneg
    have hND : (N : ℚ) * ((D : ℚ) / (N : ℚ)) = (D : ℚ) := by
      field_simp
    have hDle : (D : ℚ) ≤ ((n2 - i : ℕ) : ℚ) * ((D : ℚ) / (N : ℚ)) := by
      calc (D : ℚ) = (N : ℚ) * ((D : ℚ) / (N : ℚ)) := hND.symm
        _ ≤ ((n2 - i : ℕ) : ℚ) * ((D : ℚ) / (N : ℚ)) := hmul
    have hcast_eq : ((n1 - i : ℕ) : ℚ) = ((n2 - i : ℕ) : ℚ) + (D : ℚ) := by
      rw [ha_eq]
      push_cast
      ring
    rw [hcast_eq]
    dsimp [q]
    nlinarith
  have hprod := Finset.prod_le_prod (s := Finset.range d)
    (f := fun i => ((n1 - i : ℕ) : ℚ))
    (g := fun i => ((n2 - i : ℕ) : ℚ) * q)
    (fun i _ => by positivity) hterm
  have hprod_rhs : ∏ i ∈ Finset.range d, (((n2 - i : ℕ) : ℚ) * q) =
      (∏ i ∈ Finset.range d, ((n2 - i : ℕ) : ℚ)) * q ^ d := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  have hstep : ((n1.descFactorial d : ℕ) : ℚ) ≤
      ((n2.descFactorial d : ℕ) : ℚ) * q ^ d := by
    rw [hdesc1, hdesc2]
    calc
      ∏ i ∈ Finset.range d, ((n1 - i : ℕ) : ℚ)
          ≤ ∏ i ∈ Finset.range d, (((n2 - i : ℕ) : ℚ) * q) := hprod
      _ = (∏ i ∈ Finset.range d, ((n2 - i : ℕ) : ℚ)) * q ^ d := hprod_rhs
  have hqpow : q ^ d < ((D : ℚ) + 1) / (D : ℚ) := by
    simpa [q, N] using one_add_div_pow_lt d D hd hD
  have hdesc2_pos : (0 : ℚ) < ((n2.descFactorial d : ℕ) : ℚ) := by
    have hpos : 0 < n2.descFactorial d := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.mul_pos (Nat.factorial_pos d) (Nat.choose_pos (by dsimp [n2]; omega))
    exact_mod_cast hpos
  have hmain_rat : (D : ℚ) * ((n1.descFactorial d : ℕ) : ℚ) <
      ((D : ℚ) + 1) * ((n2.descFactorial d : ℕ) : ℚ) := by
    calc
      (D : ℚ) * ((n1.descFactorial d : ℕ) : ℚ)
          ≤ (D : ℚ) * (((n2.descFactorial d : ℕ) : ℚ) * q ^ d) := by
            exact mul_le_mul_of_nonneg_left hstep (le_of_lt hDpos)
      _ = (D : ℚ) * ((n2.descFactorial d : ℕ) : ℚ) * q ^ d := by ring
      _ < (D : ℚ) * ((n2.descFactorial d : ℕ) : ℚ) * (((D : ℚ) + 1) / (D : ℚ)) := by
            apply mul_lt_mul_of_pos_left hqpow
            positivity
      _ = ((D : ℚ) + 1) * ((n2.descFactorial d : ℕ) : ℚ) := by
            field_simp
            ring
  have hmain_nat : D * n1.descFactorial d < (D + 1) * n2.descFactorial d := by
    exact_mod_cast hmain_rat
  have hA : D * n1.descFactorial d = D * Nat.choose n1 d * d.factorial := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    ring
  have hB : (D + 1) * n2.descFactorial d =
      (D + 1) * Nat.choose n2 d * d.factorial := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    ring
  rw [hA, hB] at hmain_nat
  have hfacpos : 0 < d.factorial := Nat.factorial_pos d
  have hchoose := (Nat.mul_lt_mul_right hfacpos).mp hmain_nat
  simpa [n1, n2, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hchoose

private def toFinsupp {n : ℕ} (a : Fin n → ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm a

@[simp] private lemma toFinsupp_apply {n : ℕ} (a : Fin n → ℕ) (i : Fin n) :
    toFinsupp a i = a i := by
  simp [toFinsupp]

private lemma toFinsupp_sum {n : ℕ} (a : Fin n → ℕ) :
    (toFinsupp a).sum (fun _ e => e) = ∑ i, a i := by
  rw [Finsupp.sum_fintype]
  · simp [toFinsupp_apply]
  · intro i; rfl

@[simp] private lemma toFinsupp_apply_self {n : ℕ} (s : Fin n →₀ ℕ) :
    toFinsupp (fun i => s i) = s := by
  simpa [toFinsupp] using Finsupp.equivFunOnFinite_symm_coe s

private lemma eq_zero_of_coeff_vkB {K : Type*} [Field K] {d W : ℕ}
    (p : MvPolynomial (Fin d) K) (hp : p.totalDegree ≤ W)
    (hcoef : ∀ b : vkB d W, p.coeff (toFinsupp b.1) = 0) : p = 0 := by
  apply MvPolynomial.ext
  intro s
  rw [MvPolynomial.coeff_zero]
  by_cases hs : s ∈ p.support
  · have hsum_le : s.sum (fun _ e => e) ≤ W := (MvPolynomial.le_totalDegree hs).trans hp
    have heq : s.sum (fun _ e => e) = ∑ i, s i := by
      have h := toFinsupp_sum (fun i : Fin d => s i)
      simpa using h
    rw [heq] at hsum_le
    have hcoord : ∀ i, s i ≤ W := by
      intro i
      have hsingle : s i ≤ ∑ j, s j := by
        simpa using Finset.single_le_sum (s := Finset.univ) (f := fun j => s j)
          (fun j _ => Nat.zero_le (s j)) (Finset.mem_univ i)
      exact hsingle.trans hsum_le
    have hmem : (fun i => s i) ∈ vkB d W := by
      rw [mem_vkB_iff]
      exact ⟨hcoord, hsum_le⟩
    let b : vkB d W := ⟨fun i => s i, hmem⟩
    have hb := hcoef b
    simpa [b] using hb
  · by_contra h
    exact hs (MvPolynomial.mem_support_iff.mpr h)

private def vkSub {K : Type*} [Field K] (d : ℕ)
    (f : Fin d → MvPolynomial (Fin d) K) (π : MvPolynomial (Fin d) K)
    (x : Fin (d + 1) → ℕ) : MvPolynomial (Fin d) K :=
  MvPolynomial.aeval (Fin.snoc f π) (MvPolynomial.monomial (toFinsupp x) (1 : K))

private lemma totalDegree_finset_prod_le {R : Type*} [CommSemiring R] {σ : Type*}
    {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ R) :
    (s.prod f).totalDegree ≤ ∑ i in s, (f i).totalDegree := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a t ha ih
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    calc (f a * t.prod f).totalDegree
        ≤ (f a).totalDegree + (t.prod f).totalDegree := MvPolynomial.totalDegree_mul _ _
      _ ≤ (f a).totalDegree + ∑ i in t, (f i).totalDegree := Nat.add_le_add_left ih _

private lemma totalDegree_vkSub_le {K : Type*} [Field K] {d : ℕ}
    (f : Fin d → MvPolynomial (Fin d) K) (π : MvPolynomial (Fin d) K)
    (kk : Fin d → ℕ)
    (hf : ∀ j, (f j).totalDegree ≤ kk j) (hπ : π.totalDegree ≤ 1)
    (W : ℕ) (x : Fin (d + 1) → ℕ)
    (hxsum : (∑ i : Fin d, kk i * x i.castSucc) + x (Fin.last d) ≤ W) :
    (vkSub d f π x).totalDegree ≤ W := by
  let F : Fin (d + 1) → MvPolynomial (Fin d) K := Fin.snoc f π
  have hFcast : ∀ i : Fin d, F i.castSucc = f i := by
    intro i; simp [F]
  have hFlast : F (Fin.last d) = π := by simp [F]
  have hv_eq : vkSub d f π x = ∏ i : Fin (d + 1), F i ^ x i := by
    change MvPolynomial.aeval F (MvPolynomial.monomial (toFinsupp x) (1 : K)) =
      ∏ i : Fin (d + 1), F i ^ x i
    rw [MvPolynomial.aeval_monomial]
    simp only [map_one, one_mul]
    rw [Finsupp.prod_pow]
    simp [toFinsupp]
  have hdeg_prod : (∏ i : Fin (d + 1), F i ^ x i).totalDegree ≤
      ∑ i : Fin (d + 1), (F i ^ x i).totalDegree := by
    simpa using totalDegree_finset_prod_le (Finset.univ : Finset (Fin (d + 1)))
      (fun i : Fin (d + 1) => F i ^ x i)
  have hsum_deg :
      ∑ i : Fin (d + 1), (F i ^ x i).totalDegree ≤ W := by
    rw [Fin.sum_univ_castSucc]
    have hcast : ∑ i : Fin d, (F i.castSucc ^ x i.castSucc).totalDegree ≤
        ∑ i : Fin d, kk i * x i.castSucc := by
      apply Finset.sum_le_sum
      intro j _
      rw [hFcast j]
      calc ((f j) ^ x j.castSucc).totalDegree
          ≤ x j.castSucc * (f j).totalDegree := MvPolynomial.totalDegree_pow (f j) _
        _ ≤ x j.castSucc * kk j := Nat.mul_le_mul_left _ (hf j)
        _ = kk j * x j.castSucc := Nat.mul_comm _ _
    have hlast : (F (Fin.last d) ^ x (Fin.last d)).totalDegree ≤
        x (Fin.last d) := by
      rw [hFlast]
      calc (π ^ x (Fin.last d)).totalDegree
          ≤ x (Fin.last d) * π.totalDegree := MvPolynomial.totalDegree_pow π _
        _ ≤ x (Fin.last d) * 1 := Nat.mul_le_mul_left _ hπ
        _ = x (Fin.last d) := Nat.mul_one _
    exact (add_le_add hcast hlast).trans hxsum
  calc
    (vkSub d f π x).totalDegree
        = (∏ i : Fin (d + 1), F i ^ x i).totalDegree := by rw [hv_eq]
    _ ≤ ∑ i : Fin (d + 1), (F i ^ x i).totalDegree := hdeg_prod
    _ ≤ W := hsum_deg

private noncomputable def vkPhi {K : Type*} [Field K] (d : ℕ)
    (A : Finset (Fin (d + 1) → ℕ))
    (f : Fin d → MvPolynomial (Fin d) K) (π : MvPolynomial (Fin d) K) :
    (A → K) →ₗ[K] MvPolynomial (Fin d) K where
  toFun c := ∑ x : A, c x • vkSub d f π x.1
  map_add' c c' := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a c := by
    simp [Finset.smul_sum, mul_smul, smul_eq_mul]

private noncomputable def vkCoord {K : Type*} [Field K] (d : ℕ)
    (B : Finset (Fin d → ℕ)) :
    MvPolynomial (Fin d) K →ₗ[K] (B → K) where
  toFun p b := p.coeff (toFinsupp b.1)
  map_add' p q := by
    funext b
    simp [MvPolynomial.coeff_add]
  map_smul' a p := by
    funext b
    simp [MvPolynomial.coeff_smul]

private lemma totalDegree_vkPhi_le {K : Type*} [Field K] {d W : ℕ}
    (A : Finset (Fin (d + 1) → ℕ))
    (f : Fin d → MvPolynomial (Fin d) K) (π : MvPolynomial (Fin d) K)
    (g : A → K)
    (hAdeg : ∀ x : A, (vkSub d f π x.1).totalDegree ≤ W) :
    (vkPhi d A f π g).totalDegree ≤ W := by
  have h : (∑ x : A, g x • vkSub d f π x.1).totalDegree ≤ W := by
    apply MvPolynomial.totalDegree_finsetSum_le
    intro x _
    exact (MvPolynomial.totalDegree_smul_le (g x) _).trans (hAdeg x)
  simpa [vkPhi] using h

def VKEliminantStatement : Prop :=
  ∀ (K : Type) [Field K] (d : ℕ)
    (f : Fin d → MvPolynomial (Fin d) K) (π : MvPolynomial (Fin d) K)
    (kk : Fin d → ℕ),
    1 ≤ d → (∀ j, 1 ≤ kk j) →
    (∀ j, (f j).totalDegree ≤ kk j) →
    π.totalDegree ≤ 1 →
    ∃ h : MvPolynomial (Fin (d + 1)) K,
      h ≠ 0 ∧
      MvPolynomial.aeval (Fin.snoc f π) h = 0 ∧
      MvPolynomial.degreeOf (Fin.last d) h ≤ ∏ j : Fin d, kk j

theorem vk_eliminant : VKEliminantStatement := by
  intro K _ d f π kk hd hkk hf hπ
  let D : ℕ := ∏ j : Fin d, kk j
  let W : ℕ := 2 * d * D ^ 2 + D
  let A : Finset (Fin (d + 1) → ℕ) := vkA d kk D W
  let B : Finset (Fin d → ℕ) := vkB d W
  have hD_pos : 0 < D := by
    dsimp [D]
    exact Finset.prod_pos (fun j _ => by have := hkk j; omega)
  have hD_ge : 1 ≤ D := hD_pos
  have hD_le_W : D ≤ W := by dsimp [W]; omega
  have hWD : W - D = 2 * d * D ^ 2 := by dsimp [W]; omega
  have hchoose := choose_lt_choose d D hd hD_ge
  have hN := choose_le_card_vkN d (W - D) kk hkk
  have hA := card_vkN_mul_le_vkA d kk D W hD_le_W
  have hchoose' : D * Nat.choose (W + d) d <
      (D + 1) * Nat.choose (W - D + d) d := by
    simpa [W, hWD, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hchoose
  have hA_gt_B : B.card < A.card := by
    have hchain : D * Nat.choose (W + d) d < D * A.card := by
      calc
        D * Nat.choose (W + d) d
            < (D + 1) * Nat.choose (W - D + d) d := hchoose'
        _ ≤ (D + 1) * (D * (vkN d kk (W - D)).card) := by
              exact Nat.mul_le_mul_left (D + 1) hN
        _ = D * ((D + 1) * (vkN d kk (W - D)).card) := by ring
        _ ≤ D * A.card := by
              exact Nat.mul_le_mul_left D (by simpa [A] using hA)
    have hC : Nat.choose (W + d) d < A.card := (Nat.mul_lt_mul_left hD_pos).mp hchain
    have hBcard : B.card = Nat.choose (W + d) d := card_vkB d W
    omega
  have hAdeg : ∀ x : A, (vkSub d f π x.1).totalDegree ≤ W := by
    intro x
    have hxA : x.1 ∈ vkA d kk D W := x.2
    rw [mem_vkA_iff] at hxA
    exact totalDegree_vkSub_le f π kk hf hπ W x.1 hxA.2.1
  let Φ := vkPhi d A f π
  let Coord : MvPolynomial (Fin d) K →ₗ[K] (B → K) := vkCoord d B
  let Ψ : (A → K) →ₗ[K] (B → K) := Coord.comp Φ
  have hnotinj : ¬ Function.Injective Ψ := by
    intro hinj
    have hfr := LinearMap.finrank_le_finrank_of_injective hinj
    have hcardA : Module.finrank K (A → K) = A.card := by
      rw [Module.finrank_fintype_fun_eq_card K]
      exact Fintype.card_coe A
    have hcardB : Module.finrank K (B → K) = B.card := by
      rw [Module.finrank_fintype_fun_eq_card K]
      exact Fintype.card_coe B
    rw [hcardA, hcardB] at hfr
    omega
  have hker_ne : LinearMap.ker Ψ ≠ ⊥ := by
    intro h
    apply hnotinj
    rw [← LinearMap.ker_eq_bot]
    exact h
  obtain ⟨g, hgker, hgne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hΨg : Ψ g = 0 := by simpa using hgker
  have hcoefPhi : ∀ b : B, (Φ g).coeff (toFinsupp b.1) = 0 := by
    intro b
    have h := congrFun hΨg b
    simpa [Ψ, Coord, vkCoord, LinearMap.comp_apply] using h
  have hPhiZero : Φ g = 0 :=
    eq_zero_of_coeff_vkB (Φ g) (totalDegree_vkPhi_le A f π g hAdeg) hcoefPhi
  let h : MvPolynomial (Fin (d + 1)) K :=
    ∑ x : A, g x • MvPolynomial.monomial (toFinsupp x.1) (1 : K)
  have hli : LinearIndependent K
      (fun x : A => MvPolynomial.monomial (toFinsupp x.1) (1 : K)) := by
    have hb := (MvPolynomial.basisMonomials (Fin (d + 1)) K).linearIndependent
    have hinj : Function.Injective (fun x : A => toFinsupp x.1) := by
      intro x y hxy
      apply Subtype.ext
      funext i
      have := congrArg (fun s : Fin (d + 1) →₀ ℕ => s i) hxy
      simpa [toFinsupp_apply] using this
    have hcomp := hb.comp (fun x : A => toFinsupp x.1) hinj
    simpa [MvPolynomial.coe_basisMonomials] using hcomp
  have hhne : h ≠ 0 := by
    intro hzero
    have hcoeffs := (Fintype.linearIndependent_iff.mp hli) g (by simpa [h] using hzero)
    exact hgne (funext fun x => hcoeffs x)
  have haeval : MvPolynomial.aeval (Fin.snoc f π) h = 0 := by
    have h1 : MvPolynomial.aeval (Fin.snoc f π) h = vkPhi d A f π g := by
      dsimp [h, vkPhi, vkSub]
      simp [map_sum, map_smul]
    rw [h1]
    exact hPhiZero
  have hdegree : MvPolynomial.degreeOf (Fin.last d) h ≤ D := by
    rw [MvPolynomial.degreeOf_le_iff]
    intro m hm
    have hsupp : h.support ⊆
        (Finset.univ : Finset A).biUnion
          (fun x : A => (MvPolynomial.monomial (toFinsupp x.1) (1 : K)).support) := by
      have hsum_supp := MvPolynomial.support_sum
        (s := (Finset.univ : Finset A))
        (f := fun x : A => g x • MvPolynomial.monomial (toFinsupp x.1) (1 : K))
      refine hsum_supp.trans ?_
      intro y hy
      obtain ⟨x, hx, hyx⟩ := Finset.mem_biUnion.mp hy
      exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x,
        MvPolynomial.support_smul hyx⟩
    obtain ⟨x, hx, hmx⟩ := Finset.mem_biUnion.mp (hsupp hm)
    have hmeq : m = toFinsupp x.1 := by
      have := hmx
      rw [MvPolynomial.support_monomial] at this
      simpa using this
    rw [hmeq]
    have hxA : x.1 ∈ vkA d kk D W := x.2
    rw [mem_vkA_iff] at hxA
    have hlastD : x.1 (Fin.last d) ≤ D := hxA.2.2
    simpa [toFinsupp_apply] using hlastD
  exact ⟨h, hhne, haeval, hdegree⟩


end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

end
