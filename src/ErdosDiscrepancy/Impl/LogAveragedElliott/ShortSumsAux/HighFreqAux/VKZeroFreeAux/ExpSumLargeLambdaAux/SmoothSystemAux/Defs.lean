import Mathlib

noncomputable section

open scoped BigOperators Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-! ## Ford §2: smooth numbers and incomplete Vinogradov systems

The three definitions below are moved verbatim from
`SmoothSystemBound.lean` (parent card `M02D6C2A1CB`) so that all descendant modules can
import them without creating an import cycle.
-/

/-- `C(P,R)`: the set of positive integers `n ≤ P` all of whose prime factors lie in
`(√R, R]` (Ford, arXiv:1910.08209, §2). -/
def VKSmoothSet (P R : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊P⌋₊).filter (fun n =>
    ∀ p ∈ Finset.Icc 1 ⌊P⌋₊, p.Prime → p ∣ n → Real.sqrt R < (p : ℝ) ∧ (p : ℝ) ≤ R)

/-- The incomplete Vinogradov count `J_{s,k,h}(B)` of Ford (1.8): the number of pairs of
`s`-tuples in `B` with `∑ i, x_i^j = ∑ i, y_i^j` for all `h ≤ j ≤ k`. -/
def VKIncompleteCount (s k h : ℕ) (B : Finset ℕ) : ℕ :=
  Fintype.card { xy : (Fin s → B) × (Fin s → B) //
    ∀ j ∈ Finset.Icc h k, ∑ i : Fin s, ((xy.1 i : ℕ) ^ j) = ∑ i : Fin s, ((xy.2 i : ℕ) ^ j) }

/-- Ford Theorem 4 (p. 7), with the paper's §4 definition `t = k - h + 1` of `t`
(equivalently `t + h = k + 1`) made explicit.  For `k ≥ 60`, `0.9k ≤ h ≤ k-2`,
`2t ≤ s ≤ ⌊h/2⌋ t`, `D ≥ 10`, `P ≥ e^{Dk²}` and `η` satisfying (1.10), one has
`J_{s,k,h}(C(P,P^η)) ≤ e^C P^{2s - (t/2)(h+k) + t(t-1)/2 + ηs²/(2t) + ht exp(-s/(ht))}`. -/
def VKSmoothSystemStatement : Prop :=
  ∀ (k h t s : ℕ), 60 ≤ k → 9 * k ≤ 10 * h → h + 2 ≤ k → t + h = k + 1 → 1 ≤ t →
    2 * t ≤ s → s ≤ (h / 2) * t →
    ∀ (D η P : ℝ), 10 ≤ D → Real.exp (D * (k : ℝ) ^ 2) ≤ P →
      2 / (k : ℝ) ^ 3 < η → η ≤ 1 / (2 * (k : ℝ)) →
      18 / (k : ℝ) ≤ 4 * Real.log (k : ℝ) / (D * (k : ℝ) ^ 2 * η) →
      4 * Real.log (k : ℝ) / (D * (k : ℝ) ^ 2 * η) ≤ 0.4 →
      (VKIncompleteCount s k h (VKSmoothSet P (P ^ η)) : ℝ) ≤
        Real.exp ((s : ℝ) ^ 2 / (t : ℝ) +
            10.5 * (t : ℝ) * (Real.log (k : ℝ)) ^ 2 / (D * (k : ℝ) * η ^ 2) -
            (s : ℝ) * ((1 / η + (h : ℝ)) * (1 - 1 / (h : ℝ)) ^ ((s : ℝ) / (t : ℝ)) - (h : ℝ)) *
              Real.log (1 / (10 * η))) *
          P ^ (2 * (s : ℝ) - ((t : ℝ) / 2) * ((h : ℝ) + (k : ℝ)) +
            (t : ℝ) * ((t : ℝ) - 1) / 2 + η * (s : ℝ) ^ 2 / (2 * (t : ℝ)) +
            (h : ℝ) * (t : ℝ) * Real.exp (-(s : ℝ) / ((h : ℝ) * (t : ℝ))))

/-! ## Ford §4: the auxiliary constants `α`, `Δ_j`, `E_j` and `C_L` -/

/-- `α = 1 - 1/h` (Ford §4, above (4.6)). -/
def VKAlpha (h : ℕ) : ℝ := 1 - 1 / (h : ℝ)

/-- `Δ_j = t(t-1)/2 + h t α^j` (Ford §4, (4.6)). -/
def VKDelta (h t j : ℕ) : ℝ :=
  (t : ℝ) * ((t : ℝ) - 1) / 2 + (h : ℝ) * (t : ℝ) * VKAlpha h ^ (j : ℝ)

/-- `E_j` (Ford §4, (4.12)); only the range `2 ≤ j ≤ L` is used in the proof of
Theorem 4. -/
def VKE (k h L j : ℕ) (η P : ℝ) : ℝ :=
  VKAlpha h ^ ((L : ℝ) - (j : ℝ)) *
    ((4 * Real.log (k : ℝ) / η) * ((j : ℝ) - 1) -
      ((j : ℝ) - ((j : ℝ) - 1) / (h : ℝ) - (h : ℝ) + (h : ℝ) * VKAlpha h ^ (j : ℝ)) *
        Real.log P)

/-- `C_L` (Ford §4, (4.10)). -/
def VKC (k h L t : ℕ) (η P : ℝ) : ℝ :=
  if hL : L ≤ 1 then (k : ℝ) ^ (t : ℝ)
  else
    (Finset.Icc 2 L).sup' (show (Finset.Icc 2 L).Nonempty from
      ⟨2, Finset.mem_Icc.mpr (by omega)⟩)
      (fun j => Real.exp ((t : ℝ) * VKE k h L j η P))

/-! ## Elementary properties of the definitions above -/

/-- Membership in `C(P,R)`: the bounded quantification over primes `p ≤ ⌊P⌋` in the
definition of `VKSmoothSet` is equivalent to quantifying over all prime divisors of `n`,
because a prime divisor of a positive integer `n ≤ ⌊P⌋` is itself at most `⌊P⌋`. -/
theorem mem_VKSmoothSet (P R : ℝ) (n : ℕ) :
    n ∈ VKSmoothSet P R ↔
      1 ≤ n ∧ n ≤ ⌊P⌋₊ ∧ ∀ p : ℕ, p.Prime → p ∣ n → Real.sqrt R < (p : ℝ) ∧ (p : ℝ) ≤ R := by
  classical
  simp only [VKSmoothSet, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, hp⟩
    refine ⟨h1, h2, fun p hprime hdvd => hp p ⟨Nat.Prime.one_le hprime, ?_⟩ hprime hdvd⟩
    exact le_trans (Nat.le_of_dvd (by omega) hdvd) h2
  · rintro ⟨h1, h2, hp⟩
    exact ⟨⟨h1, h2⟩, fun p _ hprime hdvd => hp p hprime hdvd⟩

/-- `C(P,R)` is increasing in `P`. -/
theorem VKSmoothSet_mono {P P' R : ℝ} (h : P ≤ P') : VKSmoothSet P R ⊆ VKSmoothSet P' R := by
  intro n hn
  rw [mem_VKSmoothSet] at hn ⊢
  exact ⟨hn.1, le_trans hn.2.1 (Nat.floor_mono h), hn.2.2⟩

/-- Trivial bound `|C(P,R)| ≤ ⌊P⌋`. -/
theorem VKSmoothSet_card_le (P R : ℝ) : (VKSmoothSet P R).card ≤ ⌊P⌋₊ := by
  have hsub : VKSmoothSet P R ⊆ Finset.Icc 1 ⌊P⌋₊ := by
    intro n hn
    obtain ⟨h1, h2, _⟩ := (mem_VKSmoothSet P R n).mp hn
    exact Finset.mem_Icc.mpr ⟨h1, h2⟩
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hcard
  omega

/-- `J_{s,k,h}` is monotone in the underlying set `B`. -/
theorem VKIncompleteCount_mono (s k h : ℕ) {B B' : Finset ℕ} (hB : B ⊆ B') :
    VKIncompleteCount s k h B ≤ VKIncompleteCount s k h B' := by
  classical
  have hinj : Function.Injective (fun x : (Fin s → B) × (Fin s → B) =>
      ((fun i => (⟨(x.1 i : ℕ), hB (x.1 i).2⟩ : B')),
        (fun i => (⟨(x.2 i : ℕ), hB (x.2 i).2⟩ : B')))) := by
    intro u v huv
    have h1 : ∀ i : Fin s,
        (⟨(u.1 i : ℕ), hB (u.1 i).2⟩ : B') = (⟨(v.1 i : ℕ), hB (v.1 i).2⟩ : B') :=
      fun i => congrFun (congrArg Prod.fst huv) i
    have h2 : ∀ i : Fin s,
        (⟨(u.2 i : ℕ), hB (u.2 i).2⟩ : B') = (⟨(v.2 i : ℕ), hB (v.2 i).2⟩ : B') :=
      fun i => congrFun (congrArg Prod.snd huv) i
    have e1 : u.1 = v.1 := by
      funext i
      have hval : (u.1 i : ℕ) = (v.1 i : ℕ) :=
        congrArg (fun z : B' => (z : ℕ)) (h1 i)
      exact Subtype.ext hval
    have e2 : u.2 = v.2 := by
      funext i
      have hval : (u.2 i : ℕ) = (v.2 i : ℕ) :=
        congrArg (fun z : B' => (z : ℕ)) (h2 i)
      exact Subtype.ext hval
    exact Prod.ext_iff.mpr ⟨e1, e2⟩
  have hcond : ∀ (xy : (Fin s → B) × (Fin s → B)),
      (∀ j ∈ Finset.Icc h k, ∑ i : Fin s, ((xy.1 i : ℕ) ^ j) = ∑ i : Fin s, ((xy.2 i : ℕ) ^ j)) →
      ∀ j ∈ Finset.Icc h k,
        ∑ i : Fin s,
            (((fun i => (⟨(xy.1 i : ℕ), hB (xy.1 i).2⟩ : B')) i : ℕ) ^ j) =
          ∑ i : Fin s,
            (((fun i => (⟨(xy.2 i : ℕ), hB (xy.2 i).2⟩ : B')) i : ℕ) ^ j) := by
    intro xy hxy j hj
    exact hxy j hj
  unfold VKIncompleteCount
  exact Fintype.card_le_of_injective
    (fun xy : { xy : (Fin s → B) × (Fin s → B) //
        ∀ j ∈ Finset.Icc h k, ∑ i : Fin s, ((xy.1 i : ℕ) ^ j) = ∑ i : Fin s, ((xy.2 i : ℕ) ^ j) } =>
      ⟨((fun i => (⟨(xy.1.1 i : ℕ), hB (xy.1.1 i).2⟩ : B')),
        (fun i => (⟨(xy.1.2 i : ℕ), hB (xy.1.2 i).2⟩ : B'))), hcond _ xy.2⟩)
    (fun a b hab => Subtype.ext (hinj (Subtype.mk.inj hab)))

/-- The diagonal solutions `(x,x)` give the lower bound `|B|^s ≤ J_{s,k,h}(B)` (Ford,
(4.4)). -/
theorem VKIncompleteCount_diag_lower (s k h : ℕ) (B : Finset ℕ) :
    B.card ^ s ≤ VKIncompleteCount s k h B := by
  classical
  have key : Fintype.card (Fin s → B) ≤
      Fintype.card { xy : (Fin s → B) × (Fin s → B) //
        ∀ j ∈ Finset.Icc h k, ∑ i : Fin s, ((xy.1 i : ℕ) ^ j) = ∑ i : Fin s, ((xy.2 i : ℕ) ^ j) } :=
    Fintype.card_le_of_injective (fun x => ⟨(x, x), fun j _ => rfl⟩)
      (fun a b hab => congrArg Prod.fst (Subtype.mk.inj hab))
  unfold VKIncompleteCount
  simpa [Fintype.card_fun] using key

/-- For `h ≥ 2` we have `0 < α = 1 - 1/h`. -/
theorem VKAlpha_pos {h : ℕ} (hh : 2 ≤ h) : 0 < VKAlpha h := by
  unfold VKAlpha
  have hpos : 0 < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
  have hlt : 1 / (h : ℝ) < 1 := (div_lt_one hpos).2 (by exact_mod_cast hh)
  linarith

/-- For `h ≥ 2` we have `α = 1 - 1/h < 1`. -/
theorem VKAlpha_lt_one {h : ℕ} (hh : 2 ≤ h) : VKAlpha h < 1 := by
  unfold VKAlpha
  have hpos : 0 < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
  have hlt : 0 < 1 / (h : ℝ) := one_div_pos.mpr hpos
  linarith

/-- The elementary facts about the definitions of this module which are used freely in the
proof of Ford's Theorem 4 (§4). -/
structure VKSmoothBasicStatement : Prop where
  mem_VKSmoothSet : ∀ (P R : ℝ) (n : ℕ),
    n ∈ VKSmoothSet P R ↔
      1 ≤ n ∧ n ≤ ⌊P⌋₊ ∧ ∀ p : ℕ, p.Prime → p ∣ n → Real.sqrt R < (p : ℝ) ∧ (p : ℝ) ≤ R
  VKSmoothSet_mono : ∀ {P P' R : ℝ}, P ≤ P' → VKSmoothSet P R ⊆ VKSmoothSet P' R
  VKSmoothSet_card_le : ∀ (P R : ℝ), (VKSmoothSet P R).card ≤ ⌊P⌋₊
  VKIncompleteCount_mono : ∀ (s k h : ℕ) {B B' : Finset ℕ}, B ⊆ B' →
    VKIncompleteCount s k h B ≤ VKIncompleteCount s k h B'
  VKIncompleteCount_diag_lower : ∀ (s k h : ℕ) (B : Finset ℕ),
    B.card ^ s ≤ VKIncompleteCount s k h B
  VKAlpha_pos : ∀ {h : ℕ}, 2 ≤ h → 0 < VKAlpha h
  VKAlpha_lt_one : ∀ {h : ℕ}, 2 ≤ h → VKAlpha h < 1

theorem vk_smooth_basic : VKSmoothBasicStatement :=
  ⟨mem_VKSmoothSet, VKSmoothSet_mono, VKSmoothSet_card_le, VKIncompleteCount_mono,
    VKIncompleteCount_diag_lower, VKAlpha_pos, VKAlpha_lt_one⟩

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
