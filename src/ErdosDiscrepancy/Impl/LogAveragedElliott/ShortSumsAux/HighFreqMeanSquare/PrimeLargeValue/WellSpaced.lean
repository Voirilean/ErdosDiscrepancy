import Mathlib

/-!
# Cardinality bound for 1-separated subsets of `[-T, T]`

Helper module for `HighFreqMeanSquare/PrimeLargeValue.lean` (card `M02D7C2`).
-/

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare.PrimeLargeValue

/-- Any 1-separated finite set `S ⊆ [-T, T]` has cardinality at most `2T + 1`. -/
lemma card_well_spaced_le (T : ℝ) (S : Finset ℝ) (hT : 0 ≤ T)
    (hS_bd : ∀ t ∈ S, |t| ≤ T)
    (hS_sep : ∀ t ∈ S, ∀ r ∈ S, t ≠ r → 1 ≤ |t - r|) :
    (S.card : ℝ) ≤ 2 * T + 1 := by
  have hmaps : Set.MapsTo (fun t : ℝ => ⌊t + T⌋₊) (S : Set ℝ)
      (Finset.range (⌊2 * T⌋₊ + 1) : Set ℕ) := by
    intro t ht
    simp only [Finset.mem_coe, Finset.mem_range]
    have hle : t + T ≤ 2 * T := by
      have := (abs_le.mp (hS_bd t ht)).2
      linarith
    exact Nat.lt_succ_of_le (Nat.floor_mono hle)
  have hinj : Set.InjOn (fun t : ℝ => ⌊t + T⌋₊) (S : Set ℝ) := by
    intro t ht r hr heq
    by_contra hne
    have ht0 : 0 ≤ t + T := by
      have := (abs_le.mp (hS_bd t ht)).1
      linarith
    have hr0 : 0 ≤ r + T := by
      have := (abs_le.mp (hS_bd r hr)).1
      linarith
    have ht_lo : (⌊t + T⌋₊ : ℝ) ≤ t + T := Nat.floor_le ht0
    have ht_hi : t + T < (⌊t + T⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (t + T)
    have hr_lo : (⌊r + T⌋₊ : ℝ) ≤ r + T := Nat.floor_le hr0
    have hr_hi : r + T < (⌊r + T⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (r + T)
    dsimp only at heq
    rw [heq] at ht_lo ht_hi
    have hsep := hS_sep t ht r hr hne
    have habs : |t - r| < 1 := by
      rw [abs_lt]
      constructor <;> linarith
    linarith
  have hcard : S.card ≤ (Finset.range (⌊2 * T⌋₊ + 1)).card :=
    Finset.card_le_card_of_injOn (fun t => ⌊t + T⌋₊) hmaps hinj
  rw [Finset.card_range] at hcard
  have hcast : (S.card : ℝ) ≤ (⌊2 * T⌋₊ : ℝ) + 1 := by
    exact_mod_cast hcard
  have hfl : (⌊2 * T⌋₊ : ℝ) ≤ 2 * T := Nat.floor_le (by linarith)
  linarith

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare.PrimeLargeValue
