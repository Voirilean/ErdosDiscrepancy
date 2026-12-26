import Mathlib
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.CosineSegment

noncomputable section
open scoped BigOperators Classical
open Complex MeasureTheory

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

local instance : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩

/-- `PhaseExpSumSmall S w x H δ` says that all nonzero Fourier modes up to `H` of the weighted
finite set of phases `x p` on the circle are at most `δ` times the total weight. -/
def PhaseExpSumSmall (S : Finset ℕ) (w : ℕ → ℝ) (x : ℕ → ℝ) (H : ℕ) (δ : ℝ) : Prop :=
  ∀ n : ℤ, n ≠ 0 → n.natAbs ≤ H →
    ‖∑ p ∈ S, (w p : ℂ) * Complex.exp (2 * (n : ℂ) * (x p : ℂ) * Complex.I)‖
      ≤ δ * ∑ p ∈ S, w p

/-- Weighted Erdős–Turán equidistribution for `x ↦ |cos x|`: if the nonzero Fourier modes
up to `H` of a weighted finite set are bounded by `δ W`, then the weighted average of
`|cos|` is within `C (1/H + δ)` of `2 / π`. -/
def WeightedCosineEquidistStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (S : Finset ℕ) (w x : ℕ → ℝ) (H : ℕ) (δ W : ℝ),
      1 ≤ H → 0 ≤ δ → (∀ p ∈ S, 0 ≤ w p) → W = ∑ p ∈ S, w p → 0 < W →
      PhaseExpSumSmall S w x H δ →
      |(∑ p ∈ S, w p * |Real.cos (x p)|) / W - 2 / Real.pi| ≤ C * (1 / (H : ℝ) + δ)

/-! ### Elementary bounds for the Fourier coefficients of `|cos|` -/

private lemma mem_Icc_natAbs (H : ℕ) (n : ℤ) :
    n ∈ Finset.Icc (-(H : ℤ)) H ↔ n.natAbs ≤ H := by
  rw [Finset.mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩
    rcases le_or_lt 0 n with hn | hn
    · have h3 : (n.natAbs : ℤ) = n := Int.natAbs_of_nonneg hn
      omega
    · have h3 : (n.natAbs : ℤ) = -n := Int.ofNat_natAbs_of_nonpos hn.le
      omega
  · intro h
    constructor
    · rcases le_or_lt 0 n with hn | hn
      · omega
      · have h3 : (n.natAbs : ℤ) = -n := Int.ofNat_natAbs_of_nonpos hn.le
        omega
    · rcases le_or_lt 0 n with hn | hn
      · have h3 : (n.natAbs : ℤ) = n := Int.natAbs_of_nonneg hn
        omega
      · omega

private lemma sum_Icc_one_div_sq_le (H : ℕ) (hH : 1 ≤ H) :
    ∑ m ∈ Finset.Icc 1 H, (1 : ℝ) / ((m : ℝ) ^ 2) ≤ 2 := by
  have hstr : ∀ N : ℕ, 1 ≤ N →
      ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / ((m : ℝ) ^ 2) ≤ 2 - 1 / (N : ℝ) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => simp; norm_num
    | succ N hN ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      push_cast
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      have hterm : (1 : ℝ) / ((N : ℝ) + 1) ^ 2 ≤ 1 / (N : ℝ) - 1 / ((N : ℝ) + 1) := by
        have h1 : (0 : ℝ) < (N : ℝ) * ((N : ℝ) + 1) := by positivity
        have h2 : (N : ℝ) * ((N : ℝ) + 1) ≤ ((N : ℝ) + 1) ^ 2 := by nlinarith
        have h3 := one_div_le_one_div_of_le h1 h2
        have he : (1 : ℝ) / (N : ℝ) - 1 / ((N : ℝ) + 1) = 1 / ((N : ℝ) * ((N : ℝ) + 1)) := by
          field_simp
        rw [he]
        exact h3
      have hstep : (∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / ((m : ℝ) ^ 2)) + 1 / ((N : ℝ) + 1) ^ 2
          ≤ (2 - 1 / (N : ℝ)) + (1 / (N : ℝ) - 1 / ((N : ℝ) + 1)) :=
        add_le_add ih hterm
      have heq : (2 - 1 / (N : ℝ)) + (1 / (N : ℝ) - 1 / ((N : ℝ) + 1))
          = 2 - 1 / ((N : ℝ) + 1) := by ring
      linarith
  have hpos : (0 : ℝ) ≤ 1 / (H : ℝ) := by positivity
  have := hstr H hH
  linarith

private lemma sum_erase_Icc_one_div_sq_le (H : ℕ) (hH : 1 ≤ H) :
    ∑ n ∈ (Finset.Icc (-(H : ℤ)) H).erase 0, (1 : ℝ) / ((n : ℝ) ^ 2) ≤ 4 := by
  classical
  set P : Finset ℤ := (Finset.Icc 1 H).image (fun m : ℕ => (m : ℤ)) with hP
  set M : Finset ℤ := (Finset.Icc 1 H).image (fun m : ℕ => -(m : ℤ)) with hM
  have hunion : (Finset.Icc (-(H : ℤ)) H).erase 0 = P ∪ M := by
    ext n
    simp only [hP, hM, Finset.mem_erase, Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
    constructor
    · intro ⟨hn0, h1, h2⟩
      rcases lt_or_gt_of_ne hn0 with hlt | hgt
      · right
        have h3 : (n.natAbs : ℤ) = -n := Int.ofNat_natAbs_of_nonpos hlt.le
        have hnat : 1 ≤ n.natAbs := by
          have h0 : 0 < n.natAbs := Int.natAbs_pos.2 hn0
          omega
        refine ⟨n.natAbs, ⟨hnat, by omega⟩, ?_⟩
        omega
      · left
        have h3 : (n.natAbs : ℤ) = n := Int.natAbs_of_nonneg hgt.le
        have hnat : 1 ≤ n.natAbs := by
          have h0 : 0 < n.natAbs := Int.natAbs_pos.2 hn0
          omega
        refine ⟨n.natAbs, ⟨hnat, by omega⟩, ?_⟩
        omega
    · rintro (⟨m, ⟨h1, h2⟩, rfl⟩ | ⟨m, ⟨h1, h2⟩, rfl⟩)
      · refine ⟨?_, ?_, ?_⟩
        · intro h
          have : m = 0 := by exact_mod_cast h
          omega
        · omega
        · exact_mod_cast h2
      · refine ⟨?_, ?_, ?_⟩
        · omega
        · omega
        · omega
  have hdisj : Disjoint P M := by
    rw [Finset.disjoint_left]
    intro n hnP hnM
    rw [hP] at hnP
    rw [hM] at hnM
    obtain ⟨m1, hm1, rfl⟩ := Finset.mem_image.1 hnP
    obtain ⟨m2, hm2, hEq⟩ := Finset.mem_image.1 hnM
    have h1 : 1 ≤ m1 := (Finset.mem_Icc.1 hm1).1
    have h2 : 1 ≤ m2 := (Finset.mem_Icc.1 hm2).1
    omega
  have hsumP : ∑ n ∈ P, (1 : ℝ) / ((n : ℝ) ^ 2)
      = ∑ m ∈ Finset.Icc 1 H, (1 : ℝ) / ((m : ℝ) ^ 2) := by
    rw [hP]
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun m _ => ?_
      have h : ((m : ℤ) : ℝ) = (m : ℝ) := by push_cast; rfl
      rw [h]
    · intro a _ b _ h
      exact Nat.cast_injective h
  have hsumM : ∑ n ∈ M, (1 : ℝ) / ((n : ℝ) ^ 2)
      = ∑ m ∈ Finset.Icc 1 H, (1 : ℝ) / ((m : ℝ) ^ 2) := by
    rw [hM]
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun m _ => ?_
      push_cast
      rw [neg_sq]
    · intro a _ b _ h
      have h' : (a : ℤ) = (b : ℤ) := neg_injective h
      exact Nat.cast_injective h'
  rw [hunion, Finset.sum_union hdisj, hsumP, hsumM]
  have hI := sum_Icc_one_div_sq_le H hH
  linarith

/-! ### The tail of `∑ 1 / n²` over the integers -/

private lemma sum_range_telescope (H : ℕ) (N : ℕ) :
    ∑ k ∈ Finset.range N, ((1 : ℝ) / ((H + k : ℕ) : ℝ) - 1 / ((H + (k + 1) : ℕ) : ℝ))
      = 1 / (H : ℝ) - 1 / ((H + N : ℕ) : ℝ) := by
  have h := Finset.sum_range_sub (fun k : ℕ => -(1 : ℝ) / ((H + k : ℕ) : ℝ)) N
  have h' : ∑ k ∈ Finset.range N,
        ((1 : ℝ) / ((H + k : ℕ) : ℝ) - 1 / ((H + (k + 1) : ℕ) : ℝ))
      = ∑ k ∈ Finset.range N,
        (-(1 : ℝ) / ((H + (k + 1) : ℕ) : ℝ) - (-(1 : ℝ) / ((H + k : ℕ) : ℝ))) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [h', h]
  have h0 : H + 0 = H := by omega
  rw [h0]
  ring

private lemma tsum_succ_sq_le {H : ℕ} (hH : 1 ≤ H) :
    ∑' k : ℕ, (1 : ℝ) / ((H + (k + 1) : ℕ) : ℝ) ^ 2 ≤ 1 / (H : ℝ) := by
  set v : ℕ → ℝ := fun k => (1 : ℝ) / ((H + (k + 1) : ℕ) : ℝ) ^ 2 with hv
  set w : ℕ → ℝ := fun k => (1 : ℝ) / ((H + k : ℕ) : ℝ) - 1 / ((H + (k + 1) : ℕ) : ℝ) with hw
  have hcast_add : ∀ k : ℕ, ((H + (k + 1) : ℕ) : ℝ) = ((H + k : ℕ) : ℝ) + 1 := by
    intro k; push_cast; try ring
  have hvw : ∀ k : ℕ, v k ≤ w k := by
    intro k
    change (1 : ℝ) / ((H + (k + 1) : ℕ) : ℝ) ^ 2
      ≤ (1 : ℝ) / ((H + k : ℕ) : ℝ) - 1 / ((H + (k + 1) : ℕ) : ℝ)
    have hmk : (1 : ℝ) ≤ ((H + k : ℕ) : ℝ) := by
      have : 1 ≤ H + k := by omega
      exact_mod_cast this
    have h1 : (0 : ℝ) < ((H + k : ℕ) : ℝ) * ((H + (k + 1) : ℕ) : ℝ) := by
      have h2 : (0 : ℝ) < ((H + (k + 1) : ℕ) : ℝ) := by
        have : 0 < H + (k + 1) := by omega
        exact_mod_cast this
      positivity
    have hle : ((H + k : ℕ) : ℝ) ≤ ((H + (k + 1) : ℕ) : ℝ) := by
      have : H + k ≤ H + (k + 1) := by omega
      exact_mod_cast this
    have h2 : ((H + k : ℕ) : ℝ) * ((H + (k + 1) : ℕ) : ℝ)
        ≤ ((H + (k + 1) : ℕ) : ℝ) ^ 2 := by nlinarith
    have h3 := one_div_le_one_div_of_le h1 h2
    have he : (1 : ℝ) / ((H + k : ℕ) : ℝ) - 1 / ((H + (k + 1) : ℕ) : ℝ)
        = 1 / (((H + k : ℕ) : ℝ) * ((H + (k + 1) : ℕ) : ℝ)) := by
      have hna : ((H + k : ℕ) : ℝ) ≠ 0 := by positivity
      have hnb : ((H + (k + 1) : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
    rw [he]
    exact h3
  have hw_nonneg : ∀ k : ℕ, 0 ≤ w k := by
    intro k
    rw [hw]
    have hle : ((H + k : ℕ) : ℝ) ≤ ((H + (k + 1) : ℕ) : ℝ) := by
      have : H + k ≤ H + (k + 1) := by omega
      exact_mod_cast this
    have h1 : (0 : ℝ) < ((H + k : ℕ) : ℝ) := by
      have : 1 ≤ H + k := by omega
      exact_mod_cast this
    have h2 : (0 : ℝ) < ((H + (k + 1) : ℕ) : ℝ) := by
      have : 1 ≤ H + (k + 1) := by omega
      exact_mod_cast this
    have := one_div_le_one_div_of_le h1 hle
    linarith
  have hw_sum : Summable w := by
    refine summable_of_sum_range_le (c := 1 / (H : ℝ)) hw_nonneg ?_
    intro N
    rw [hw, sum_range_telescope]
    have : (0 : ℝ) ≤ 1 / ((H + N : ℕ) : ℝ) := by positivity
    linarith
  have hv_sum : Summable v :=
    Summable.of_nonneg_of_le (fun k => by rw [hv]; positivity)
      (fun k => hvw k) hw_sum
  calc ∑' k, v k ≤ ∑' k, w k := tsum_le_tsum hvw hv_sum hw_sum
    _ ≤ 1 / (H : ℝ) := by
      refine tsum_le_of_sum_range_le hw_sum ?_
      intro N
      rw [hw, sum_range_telescope]
      have : (0 : ℝ) ≤ 1 / ((H + N : ℕ) : ℝ) := by positivity
      linarith

private lemma tsum_tail_one_div_sq_le {H : ℕ} (hH : 1 ≤ H) :
    ∑' (n : ↥((Finset.Icc (-(H : ℤ)) H : Finset ℤ) : Set ℤ)ᶜ),
      (1 : ℝ) / (((n : ℤ) : ℝ) ^ 2) ≤ 2 / (H : ℝ) := by
  classical
  set F : Finset ℤ := Finset.Icc (-(H : ℤ)) H with hFdef
  have hmem : ∀ n : ℤ, n ∈ F ↔ n.natAbs ≤ H := fun n => mem_Icc_natAbs H n
  rw [tsum_subtype ((F : Set ℤ)ᶜ) (fun m : ℤ => (1 : ℝ) / ((m : ℝ) ^ 2))]
  set pos : ℤ → ℝ := fun n => if (H : ℤ) < n then (1 : ℝ) / ((n : ℝ) ^ 2) else 0 with hposdef
  set neg : ℤ → ℝ := fun n => if n < -(H : ℤ) then (1 : ℝ) / ((n : ℝ) ^ 2) else 0 with hnegdef
  have hgsum : Summable (fun n : ℤ => (1 : ℝ) / ((n : ℝ) ^ 2)) :=
    Real.summable_one_div_int_pow (p := 2) |>.2 (by norm_num)
  have hg_nonneg : ∀ n : ℤ, 0 ≤ (1 : ℝ) / ((n : ℝ) ^ 2) := fun n => by positivity
  have hind : (fun n : ℤ => ((F : Set ℤ)ᶜ).indicator (fun n : ℤ => (1 : ℝ) / ((n : ℝ) ^ 2)) n)
      = fun n : ℤ => pos n + neg n := by
    funext n
    rw [Set.indicator_apply]
    by_cases hn : n ∈ F
    · rw [if_neg (by simpa using hn)]
      have hb := (hmem n).1 hn
      have h1 : ¬ (H : ℤ) < n := by omega
      have h2 : ¬ n < -(H : ℤ) := by omega
      show (0 : ℝ) = (if (H : ℤ) < n then (1 : ℝ) / ((n : ℝ) ^ 2) else 0)
        + (if n < -(H : ℤ) then (1 : ℝ) / ((n : ℝ) ^ 2) else 0)
      rw [if_neg h1, if_neg h2]
      ring
    · rw [if_pos (by simpa using hn)]
      have hb : ¬ n.natAbs ≤ H := by
        intro h; exact hn ((hmem n).2 h)
      have hcases : n < -(H : ℤ) ∨ (H : ℤ) < n := by
        by_contra hcon
        push_neg at hcon
        exact hb ((mem_Icc_natAbs H n).1 (Finset.mem_Icc.mpr hcon))
      show (1 : ℝ) / ((n : ℝ) ^ 2) = (if (H : ℤ) < n then (1 : ℝ) / ((n : ℝ) ^ 2) else 0)
        + (if n < -(H : ℤ) then (1 : ℝ) / ((n : ℝ) ^ 2) else 0)
      rcases hcases with hlt | hgt
      · have h1 : ¬ (H : ℤ) < n := by omega
        rw [if_neg h1, if_pos hlt]
        ring
      · have h1 : ¬ n < -(H : ℤ) := by omega
        rw [if_pos hgt, if_neg h1]
        ring
  rw [hind]
  have hpos_sum : Summable pos :=
    Summable.of_nonneg_of_le
      (fun n => by
        show (0 : ℝ) ≤ (if (H : ℤ) < n then (1 : ℝ) / ((n : ℝ) ^ 2) else 0)
        split_ifs
        · positivity
        · exact le_rfl)
      (fun n => by
        show (if (H : ℤ) < n then (1 : ℝ) / ((n : ℝ) ^ 2) else 0) ≤ (1 : ℝ) / ((n : ℝ) ^ 2)
        split_ifs with h
        · exact le_rfl
        · exact hg_nonneg n) hgsum
  have hneg_sum : Summable neg :=
    Summable.of_nonneg_of_le
      (fun n => by
        show (0 : ℝ) ≤ (if n < -(H : ℤ) then (1 : ℝ) / ((n : ℝ) ^ 2) else 0)
        split_ifs
        · positivity
        · exact le_rfl)
      (fun n => by
        show (if n < -(H : ℤ) then (1 : ℝ) / ((n : ℝ) ^ 2) else 0) ≤ (1 : ℝ) / ((n : ℝ) ^ 2)
        split_ifs with h
        · exact le_rfl
        · exact hg_nonneg n) hgsum
  have hsym : ∑' n : ℤ, neg n = ∑' n : ℤ, pos n := by
    have h := (Equiv.neg ℤ).tsum_eq pos
    rw [← h]
    refine tsum_congr fun n => ?_
    simp only [Equiv.neg_apply]
    show (if n < -(H : ℤ) then (1 : ℝ) / ((n : ℝ) ^ 2) else 0)
      = (if (H : ℤ) < -n then (1 : ℝ) / (((-n : ℤ) : ℝ) ^ 2) else 0)
    by_cases hn : n < -(H : ℤ)
    · have h1 : (H : ℤ) < -n := by omega
      rw [if_pos hn, if_pos h1]
      have hcast : ((-n : ℤ) : ℝ) = -(n : ℝ) := by push_cast; ring
      rw [hcast, neg_sq]
    · have h1 : ¬ (H : ℤ) < -n := by omega
      rw [if_neg hn, if_neg h1]
  have hpostsum : ∑' n : ℤ, pos n ≤ 1 / (H : ℝ) := by
    have hbij : ∑' n : ℤ, pos n
        = ∑' k : ℕ, (1 : ℝ) / ((H + (k + 1) : ℕ) : ℝ) ^ 2 := by
      refine tsum_eq_tsum_of_ne_zero_bij
        (fun x : ↑(Function.support (fun k : ℕ => (1 : ℝ) / ((H + (k + 1) : ℕ) : ℝ) ^ 2)) =>
          ((H + ((x : ℕ) + 1) : ℕ) : ℤ)) ?_ ?_ ?_
      · intro x y hxy
        have h1 : H + ((x : ℕ) + 1) = H + ((y : ℕ) + 1) := Nat.cast_injective hxy
        exact Subtype.ext (by omega)
      · intro n hn
        have hnpos : pos n ≠ 0 := hn
        have hgt : (H : ℤ) < n := by
          by_contra h
          exact hnpos (by rw [hposdef]; simp [h])
        have hnonneg : (0 : ℤ) ≤ n := by omega
        have hge : (H + 1 : ℤ) ≤ n := by omega
        have hle_nat : H + 1 ≤ n.toNat := by
          have := Int.toNat_of_nonneg hnonneg
          omega
        refine ⟨⟨n.toNat - (H + 1), ?_⟩, ?_⟩
        · have hsum : H + ((n.toNat - (H + 1)) + 1) = n.toNat := by omega
          have hne : (1 : ℝ) / ((H + ((n.toNat - (H + 1)) + 1) : ℕ) : ℝ) ^ 2 ≠ 0 := by
            rw [hsum]
            have : (0 : ℝ) < (n.toNat : ℝ) := by
              have : 0 < n.toNat := by omega
              exact_mod_cast this
            positivity
          simpa using hne
        · simp only
          have hsum : H + ((n.toNat - (H + 1)) + 1) = n.toNat := by omega
          rw [hsum]
          have := Int.toNat_of_nonneg hnonneg
          exact_mod_cast this
      · intro x
        show (if (H : ℤ) < ((H + ((x : ℕ) + 1) : ℕ) : ℤ)
            then (1 : ℝ) / ((((H + ((x : ℕ) + 1) : ℕ) : ℤ) : ℝ) ^ 2) else 0)
          = (1 : ℝ) / ((H + ((x : ℕ) + 1) : ℕ) : ℝ) ^ 2
        have hx : (H : ℤ) < ((H + ((x : ℕ) + 1) : ℕ) : ℤ) := by
          push_cast; omega
        rw [if_pos hx]
        push_cast
        ring
    rw [hbij]
    exact tsum_succ_sq_le hH
  calc ∑' n : ℤ, (pos n + neg n) = ∑' n : ℤ, pos n + ∑' n : ℤ, neg n :=
        tsum_add hpos_sum hneg_sum
    _ = 2 * ∑' n : ℤ, pos n := by rw [hsym]; ring
    _ ≤ 2 * (1 / (H : ℝ)) := by linarith
    _ = 2 / (H : ℝ) := by ring

/-! ### Main theorem -/

theorem weighted_cosine_equidist : WeightedCosineEquidistStatement := by
  refine ⟨4, by norm_num, ?_⟩
  intro S w x H δ W hH hδ hw hW hWpos hsmall
  classical
  have hsmall' : ∀ n : ℤ, n ≠ 0 → n.natAbs ≤ H →
      ‖∑ p ∈ S, (w p : ℂ) * Complex.exp (2 * (n : ℂ) * (x p : ℂ) * Complex.I)‖
        ≤ δ * W := by
    intro n hn hle
    have h := hsmall n hn hle
    rwa [← hW] at h
  set A : ℤ → ℂ := fun n => ∑ p ∈ S, (w p : ℂ) *
    Complex.exp (2 * (n : ℂ) * (x p : ℂ) * Complex.I) with hAdef
  set T : ℝ := ∑ p ∈ S, w p * |Real.cos (x p)| with hTdef
  have hsum : HasSum (fun n : ℤ => fourierCoeff absCos n * A n) (T : ℂ) := by
    have h1 : HasSum (fun n : ℤ => ∑ p ∈ S, (w p : ℂ) *
        (fourierCoeff absCos n * Complex.exp (2 * (n : ℂ) * (x p : ℂ) * Complex.I)))
        (∑ p ∈ S, (w p : ℂ) * ((|Real.cos (x p)| : ℝ) : ℂ)) :=
      hasSum_sum fun p _ => (hasSum_abs_cos (x p)).mul_left ((w p : ℂ))
    have hfun : (fun n : ℤ => ∑ p ∈ S, (w p : ℂ) *
        (fourierCoeff absCos n * Complex.exp (2 * (n : ℂ) * (x p : ℂ) * Complex.I)))
        = (fun n : ℤ => fourierCoeff absCos n * A n) := by
      funext n
      rw [hAdef, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    have hval : (∑ p ∈ S, (w p : ℂ) * ((|Real.cos (x p)| : ℝ) : ℂ)) = (T : ℂ) := by
      rw [hTdef, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun p _ => by rw [← Complex.ofReal_mul]
    rw [hfun, hval] at h1
    exact h1
  have hA0 : A 0 = (W : ℂ) := by
    have e1 : A 0 = ∑ p ∈ S, ((w p : ℝ) : ℂ) := by
      rw [hAdef]
      exact Finset.sum_congr rfl fun p _ => by simp
    rw [e1, ← Complex.ofReal_sum, ← hW]
  have hsub : HasSum (fun n : ℤ => if n = 0 then 0 else fourierCoeff absCos n * A n)
      ((T - (2 / Real.pi) * W : ℝ) : ℂ) := by
    have h0 : HasSum (fun n : ℤ => if n = 0 then fourierCoeff absCos 0 * A 0 else 0)
        (fourierCoeff absCos 0 * A 0) := hasSum_ite_eq 0 _
    have h := hsum.sub h0
    have hval : (T : ℂ) - fourierCoeff absCos 0 * A 0
        = ((T - (2 / Real.pi) * W : ℝ) : ℂ) := by
      rw [fourierCoeff_absCos_zero, hA0]
      push_cast
      ring
    rw [hval] at h
    refine h.congr_fun fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [hn]
  set c : ℤ → ℂ := fun n => if n = 0 then 0 else fourierCoeff absCos n * A n with hcdef
  have hsub' : HasSum c ((T - (2 / Real.pi) * W : ℝ) : ℂ) := hsub
  have hcsum : Summable c := hsub'.summable
  have hA_bound : ∀ n : ℤ, ‖A n‖ ≤ W := by
    intro n
    have h1 : ‖A n‖ ≤ ∑ p ∈ S,
        ‖(w p : ℂ) * Complex.exp (2 * (n : ℂ) * (x p : ℂ) * Complex.I)‖ := by
      rw [hAdef]
      exact norm_sum_le _ _
    refine h1.trans ?_
    have h2 : ∑ p ∈ S, ‖(w p : ℂ) * Complex.exp (2 * (n : ℂ) * (x p : ℂ) * Complex.I)‖
        = ∑ p ∈ S, w p := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw p hp)]
      have h3 : ‖Complex.exp (2 * (n : ℂ) * (x p : ℂ) * Complex.I)‖ = 1 := by
        have e : 2 * (n : ℂ) * (x p : ℂ) * Complex.I
            = ((2 * (n : ℝ) * x p : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [e, Complex.norm_exp_ofReal_mul_I]
      rw [h3, mul_one]
    rw [h2, hW]
  set F : Finset ℤ := Finset.Icc (-(H : ℤ)) H with hFdef
  have hFmem : ∀ n : ℤ, n ∈ F ↔ n.natAbs ≤ H := fun n => mem_Icc_natAbs H n
  have hfin : ∑ n ∈ F, ‖c n‖ ≤ 4 * (δ * W) := by
    have h0F : (0 : ℤ) ∈ F := by rw [hFmem]; simp
    have hzero : ‖c 0‖ = 0 := by rw [hcdef]; simp
    have hEq : ∑ n ∈ F, ‖c n‖ = ∑ n ∈ F.erase 0, ‖c n‖ := by
      have hthis : ‖c 0‖ + ∑ n ∈ F.erase 0, ‖c n‖ = ∑ n ∈ F, ‖c n‖ := by
        simpa using Finset.add_sum_erase F (fun n => ‖c n‖) h0F
      rw [hzero, zero_add] at hthis
      exact hthis.symm
    rw [hEq]
    have hstep : ∑ n ∈ F.erase 0, ‖c n‖
        ≤ ∑ n ∈ F.erase 0, ‖fourierCoeff absCos n‖ * (δ * W) := by
      refine Finset.sum_le_sum fun n hn => ?_
      have hn0 : n ≠ 0 := Finset.ne_of_mem_erase hn
      have hnF : n ∈ F := Finset.mem_of_mem_erase hn
      have hle : n.natAbs ≤ H := (hFmem n).1 hnF
      have hcval : ‖c n‖ = ‖fourierCoeff absCos n * A n‖ := by
        show ‖(if n = 0 then (0 : ℂ) else fourierCoeff absCos n * A n)‖
          = ‖fourierCoeff absCos n * A n‖
        rw [if_neg hn0]
      rw [hcval, norm_mul]
      exact mul_le_mul_of_nonneg_left (hsmall' n hn0 hle) (norm_nonneg _)
    refine hstep.trans ?_
    have hsumfac : ∑ n ∈ F.erase 0, ‖fourierCoeff absCos n‖ * (δ * W)
        = (∑ n ∈ F.erase 0, ‖fourierCoeff absCos n‖) * (δ * W) := by
      rw [Finset.sum_mul]
    rw [hsumfac]
    have hsq : ∑ n ∈ F.erase 0, ‖fourierCoeff absCos n‖ ≤ 4 := by
      have hle2 : ∑ n ∈ F.erase 0, ‖fourierCoeff absCos n‖
          ≤ ∑ n ∈ F.erase 0, (1 : ℝ) / ((n : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun n hn => ?_
        exact norm_fourierCoeff_absCos_le (Finset.ne_of_mem_erase hn)
      refine hle2.trans ?_
      rw [hFdef]
      exact sum_erase_Icc_one_div_sq_le H hH
    exact mul_le_mul_of_nonneg_right hsq (mul_nonneg hδ hWpos.le)
  have htail : ∑' (n : ↥((F : Set ℤ)ᶜ)), ‖c (n : ℤ)‖ ≤ 2 * W / (H : ℝ) := by
    have hle : ∀ n : ↥((F : Set ℤ)ᶜ), ‖c (n : ℤ)‖ ≤ (1 : ℝ) / (((n : ℤ) : ℝ) ^ 2) * W := by
      intro n
      have hnF : (n : ℤ) ∉ F := by
        simpa only [Set.mem_compl_iff, Finset.mem_coe] using n.2
      have hgt : H < (n : ℤ).natAbs := by
        by_contra h
        exact hnF ((hFmem (n : ℤ)).2 (by omega))
      have hn0 : (n : ℤ) ≠ 0 := by
        intro h
        rw [h] at hgt
        simp only [Int.natAbs_zero] at hgt
        omega
      have hcval : ‖c (n : ℤ)‖ = ‖fourierCoeff absCos (n : ℤ) * A (n : ℤ)‖ := by
        show ‖(if (n : ℤ) = 0 then (0 : ℂ) else fourierCoeff absCos (n : ℤ) * A (n : ℤ))‖
          = ‖fourierCoeff absCos (n : ℤ) * A (n : ℤ)‖
        rw [if_neg hn0]
      rw [hcval, norm_mul]
      exact mul_le_mul (norm_fourierCoeff_absCos_le hn0) (hA_bound (n : ℤ))
        (norm_nonneg _) (by positivity)
    have hdom_sum : Summable (fun n : ↥((F : Set ℤ)ᶜ) => (1 : ℝ) / (((n : ℤ) : ℝ) ^ 2) * W) := by
      have hbase : Summable (fun n : ℤ => (1 : ℝ) / ((n : ℝ) ^ 2) * W) := by
        have h1 : Summable (fun n : ℤ => (1 : ℝ) / ((n : ℝ) ^ 2)) :=
          Real.summable_one_div_int_pow (p := 2) |>.2 (by norm_num)
        exact h1.mul_right W
      exact hbase.comp_injective Subtype.val_injective
    have hleft_sum : Summable (fun n : ↥((F : Set ℤ)ᶜ) => ‖c (n : ℤ)‖) :=
      hcsum.norm.comp_injective Subtype.val_injective
    have htsum_le : ∑' (n : ↥((F : Set ℤ)ᶜ)), ‖c (n : ℤ)‖
        ≤ ∑' (n : ↥((F : Set ℤ)ᶜ)), (1 : ℝ) / (((n : ℤ) : ℝ) ^ 2) * W :=
      tsum_le_tsum hle hleft_sum hdom_sum
    refine htsum_le.trans ?_
    have hfactor : ∑' (n : ↥((F : Set ℤ)ᶜ)), (1 : ℝ) / (((n : ℤ) : ℝ) ^ 2) * W
        = (∑' (n : ↥((F : Set ℤ)ᶜ)), (1 : ℝ) / (((n : ℤ) : ℝ) ^ 2)) * W :=
      tsum_mul_right
    rw [hfactor]
    have htb : ∑' (n : ↥((F : Set ℤ)ᶜ)), (1 : ℝ) / (((n : ℤ) : ℝ) ^ 2) ≤ 2 / (H : ℝ) := by
      rw [hFdef]
      exact tsum_tail_one_div_sq_le hH
    calc (∑' (n : ↥((F : Set ℤ)ᶜ)), (1 : ℝ) / (((n : ℤ) : ℝ) ^ 2)) * W
        ≤ (2 / (H : ℝ)) * W := mul_le_mul_of_nonneg_right htb hWpos.le
      _ = 2 * W / (H : ℝ) := by ring
  have hsplit := sum_add_tsum_compl (f := fun n : ℤ => ‖c n‖) (s := F) hcsum.norm
  have hnorm_bound : |T - (2 / Real.pi) * W| ≤ 4 * (δ * W) + 2 * W / (H : ℝ) := by
    have h1 : |T - (2 / Real.pi) * W| = ‖((T - (2 / Real.pi) * W : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [h1, ← hsub'.tsum_eq]
    calc ‖∑' n : ℤ, c n‖ ≤ ∑' n : ℤ, ‖c n‖ := norm_tsum_le_tsum_norm hcsum.norm
      _ ≤ 4 * (δ * W) + 2 * W / (H : ℝ) := by
        rw [← hsplit]
        linarith
  have hgoal : |T / W - 2 / Real.pi| ≤ 4 * (1 / (H : ℝ) + δ) := by
    have hdiv : T / W - 2 / Real.pi = (T - (2 / Real.pi) * W) / W := by
      field_simp
      ring
    rw [hdiv, abs_div, abs_of_pos hWpos, div_le_iff₀ hWpos]
    have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
    have hle : 2 * W / (H : ℝ) ≤ 4 * W / (H : ℝ) := by
      have h1 : (0 : ℝ) ≤ W / (H : ℝ) := div_nonneg hWpos.le hHpos.le
      have h2 : 2 * W / (H : ℝ) = 2 * (W / (H : ℝ)) := by ring
      have h3 : 4 * W / (H : ℝ) = 4 * (W / (H : ℝ)) := by ring
      linarith
    have heq : 4 * (1 / (H : ℝ) + δ) * W = 4 * W / (H : ℝ) + 4 * (δ * W) := by
      field_simp
      ring
    linarith
  exact hgoal

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
