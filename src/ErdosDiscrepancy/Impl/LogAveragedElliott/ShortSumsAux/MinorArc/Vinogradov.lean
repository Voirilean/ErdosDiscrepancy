import Mathlib
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MinorArc.Defs

/-!
Vinogradov's lemma for `∑ min (M, 1 / ‖n α‖)` with `α` close to a rational `a / q`
(Iwaniec–Kowalski, Analytic Number Theory, p. 346), as used in MRT (arXiv:1503.05121v3) §3.

Proof: cut `[0, 4P]` into blocks of length `q`. Inside one block, `q n α` is congruent modulo `q`
to `u + (error in (-1, 2))`, where `u` runs over all residues modulo `q` exactly once because
`(a, q) = 1`. Apart from four residues this gives `‖n α‖ ≥ min (u - 1, q - u - 2) / q`.
-/

noncomputable section

open scoped BigOperators Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MinorArc

private theorem minInvDist_le_left (M z : ℝ) : minInvDist M z ≤ M := by
  unfold minInvDist
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

private theorem minInvDist_le_one_div {M z x : ℝ} (hx : 0 < x) (h : x ≤ distToInt z) :
    minInvDist M z ≤ 1 / x := by
  unfold minInvDist
  rw [if_neg (lt_of_lt_of_le hx h).ne']
  exact (min_le_right _ _).trans (one_div_le_one_div_of_le hx h)

private theorem sum_one_div_succ_le (q : ℕ) :
    ∑ i ∈ Finset.range q, (1 : ℝ) / ((i : ℝ) + 1) ≤ 1 + Real.log q := by
  have h := harmonic_le_one_add_log q
  have e : ((harmonic q : ℚ) : ℝ) = ∑ i ∈ Finset.range q, (1 : ℝ) / ((i : ℝ) + 1) := by
    unfold harmonic
    push_cast
    exact Finset.sum_congr rfl fun i _ => (one_div _).symm
  rwa [e] at h

/-- A sum of `q / (i + 1)` over an injective reindexing into `range q`. -/
private theorem sum_reindex_le (q : ℕ) (s : Finset ℕ) (e : ℕ → ℕ)
    (he : ∀ u ∈ s, e u < q) (hinj : Set.InjOn e s) (F : ℕ → ℝ)
    (hF : ∀ u ∈ s, F u = (q : ℝ) * (1 / ((e u : ℝ) + 1))) :
    ∑ u ∈ s, F u ≤ (q : ℝ) * (1 + Real.log q) := by
  calc ∑ u ∈ s, F u = ∑ u ∈ s, (q : ℝ) * (1 / ((e u : ℝ) + 1)) := Finset.sum_congr rfl hF
    _ = ∑ i ∈ s.image e, (q : ℝ) * (1 / ((i : ℝ) + 1)) :=
        (Finset.sum_image (f := fun i : ℕ => (q : ℝ) * (1 / ((i : ℝ) + 1))) hinj).symm
    _ ≤ ∑ i ∈ Finset.range q, (q : ℝ) * (1 / ((i : ℝ) + 1)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) (fun i _ _ => by positivity)
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hi
        exact Finset.mem_range.2 (he u hu)
    _ = (q : ℝ) * ∑ i ∈ Finset.range q, 1 / ((i : ℝ) + 1) := by rw [Finset.mul_sum]
    _ ≤ (q : ℝ) * (1 + Real.log q) :=
        mul_le_mul_of_nonneg_left (sum_one_div_succ_le q) (Nat.cast_nonneg _)

/-- The contribution of one block of `q` consecutive integers. -/
private theorem block_sum_le {q : ℕ} (hq : 1 ≤ q) {M α : ℝ} (hM : 0 ≤ M) {a : ℤ}
    (hcop : Nat.Coprime a.natAbs q) (hα : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2)
    (n0 : ℕ) :
    ∑ r ∈ Finset.range q, minInvDist M (((n0 + r : ℕ) : ℝ) * α)
      ≤ 4 * M + 2 * ((q : ℝ) * (1 + Real.log q)) := by
  have hqZ : (0 : ℤ) < q := by exact_mod_cast hq
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  set β := α - (a : ℝ) / (q : ℝ) with hβ
  set m := ⌊(q : ℝ) * ((n0 : ℝ) * α)⌋ with hm
  set u : ℕ → ℕ := fun r => (((r : ℤ) * a + m) % (q : ℤ)).toNat with hu
  set g : ℕ → ℝ := fun v =>
    (if v ≤ 1 then M else 0) + (if q ≤ v + 2 then M else 0)
      + (if 2 ≤ v then (q : ℝ) / ((v : ℝ) - 1) else 0)
      + (if v + 3 ≤ q then (q : ℝ) / ((q : ℝ) - v - 2) else 0) with hg
  have huZ : ∀ r, ((u r : ℕ) : ℤ) = ((r : ℤ) * a + m) % (q : ℤ) := fun r =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ hqZ.ne')
  have hult : ∀ r, u r < q := by
    intro r
    have h := Int.emod_lt_of_pos ((r : ℤ) * a + m) hqZ
    rw [← huZ r] at h
    exact_mod_cast h
  have h3 : ∀ v : ℕ, 2 ≤ v → (0 : ℝ) < (v : ℝ) - 1 := by
    intro v hv
    have : (2 : ℝ) ≤ v := by exact_mod_cast hv
    linarith
  have h4 : ∀ v : ℕ, v + 3 ≤ q → (0 : ℝ) < (q : ℝ) - v - 2 := by
    intro v hv
    have : (v : ℝ) + 3 ≤ q := by exact_mod_cast hv
    linarith
  have hpoint : ∀ r ∈ Finset.range q,
      minInvDist M (((n0 + r : ℕ) : ℝ) * α) ≤ g (u r) := by
    intro r hr
    rw [Finset.mem_range] at hr
    have hn3 : 0 ≤ (if 2 ≤ u r then (q : ℝ) / ((u r : ℝ) - 1) else 0) := by
      split_ifs with h
      · exact div_nonneg hqR.le (h3 _ h).le
      · exact le_rfl
    have hn4 : 0 ≤ (if u r + 3 ≤ q then (q : ℝ) / ((q : ℝ) - (u r : ℝ) - 2) else 0) := by
      split_ifs with h
      · exact div_nonneg hqR.le (h4 _ h).le
      · exact le_rfl
    by_cases hgood : 2 ≤ u r ∧ u r + 3 ≤ q
    · obtain ⟨hu2, hu3⟩ := hgood
      have hx := h3 _ hu2
      have hy := h4 _ hu3
      set x := (u r : ℝ) - 1 with hxdef
      set y := (q : ℝ) - (u r : ℝ) - 2 with hydef
      set z := ((n0 + r : ℕ) : ℝ) * α with hz
      set δ := (q : ℝ) * ((r : ℝ) * β) with hδ
      set j := ((r : ℤ) * a + m) / (q : ℤ) with hj
      set f := (q : ℝ) * ((n0 : ℝ) * α) - (m : ℝ) with hf
      have hf0 : 0 ≤ f := sub_nonneg.2 (Int.floor_le _)
      have hf1 : f < 1 := by
        have := Int.lt_floor_add_one ((q : ℝ) * ((n0 : ℝ) * α))
        rw [hf, hm]
        linarith
      have hδ1 : |δ| < 1 := by
        rw [hδ, abs_mul, abs_mul, abs_of_nonneg hqR.le, abs_of_nonneg (Nat.cast_nonneg r)]
        have h1 : (r : ℝ) * |β| ≤ (r : ℝ) * (1 / (q : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hα (Nat.cast_nonneg r)
        have h2 : (q : ℝ) * ((r : ℝ) * (1 / (q : ℝ) ^ 2)) = (r : ℝ) / q := by
          field_simp
          ring
        calc (q : ℝ) * ((r : ℝ) * |β|)
            ≤ (q : ℝ) * ((r : ℝ) * (1 / (q : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_left h1 hqR.le
          _ = (r : ℝ) / q := h2
          _ < 1 := by
              rw [div_lt_one hqR]
              exact_mod_cast hr
      have hdecZ : (r : ℤ) * a + m = (u r : ℤ) + (q : ℤ) * j := by
        rw [huZ r, hj]
        exact (Int.emod_add_ediv _ _).symm
      have hdec : (r : ℝ) * a + (m : ℝ) = (u r : ℝ) + (q : ℝ) * (j : ℝ) := by
        exact_mod_cast hdecZ
      have hqz : (q : ℝ) * z = (u r : ℝ) + f + δ + (q : ℝ) * (j : ℝ) := by
        have h1 : (q : ℝ) * z = (q : ℝ) * ((n0 : ℝ) * α) + (r : ℝ) * a + δ := by
          rw [hz, hδ, hβ]
          push_cast
          field_simp
          ring
        rw [h1, hf]
        linear_combination hdec
      have hlow : min x y / q ≤ distToInt z := by
        unfold distToInt
        set k := ⌊z + (1 / 2 : ℝ)⌋ with hk
        rw [div_le_iff₀ hqR]
        have h1 : |z - (k : ℝ)| * q = |(u r : ℝ) + f + δ + (q : ℝ) * (((j - k : ℤ)) : ℝ)| := by
          have h2 : (u r : ℝ) + f + δ + (q : ℝ) * (((j - k : ℤ)) : ℝ) = (z - (k : ℝ)) * q := by
            push_cast
            linear_combination -hqz
          rw [h2, abs_mul, abs_of_nonneg hqR.le]
        rw [h1]
        obtain ⟨hδl, hδu⟩ := abs_lt.1 hδ1
        rcases le_or_lt 0 (j - k) with hi | hi
        · have hi' : (0 : ℝ) ≤ (((j - k : ℤ)) : ℝ) := by exact_mod_cast hi
          have h5 : (0 : ℝ) ≤ (q : ℝ) * (((j - k : ℤ)) : ℝ) := mul_nonneg hqR.le hi'
          refine le_trans (min_le_left _ _) (le_trans ?_ (le_abs_self _))
          rw [hxdef]
          linarith
        · have hi' : (((j - k : ℤ)) : ℝ) ≤ -1 := by
            have : j - k ≤ -1 := by omega
            exact_mod_cast this
          have h5 : (q : ℝ) * (((j - k : ℤ)) : ℝ) ≤ -q := by
            have := mul_le_mul_of_nonneg_left hi' hqR.le
            linarith
          refine le_trans (min_le_right _ _) (le_trans ?_ (neg_le_abs _))
          rw [hydef]
          linarith
      have hmin : 0 < min x y := lt_min hx hy
      have h6 := minInvDist_le_one_div (M := M) (div_pos hmin hqR) hlow
      rw [one_div_div] at h6
      have h7 : (q : ℝ) / min x y ≤ (q : ℝ) / x + (q : ℝ) / y := by
        rcases le_total x y with h | h
        · rw [min_eq_left h]
          exact le_add_of_nonneg_right (div_nonneg hqR.le hy.le)
        · rw [min_eq_right h]
          exact le_add_of_nonneg_left (div_nonneg hqR.le hx.le)
      refine h6.trans (h7.trans (le_of_eq ?_))
      have e1 : ¬ u r ≤ 1 := by omega
      have e2 : ¬ q ≤ u r + 2 := by omega
      simp only [hg, if_neg e1, if_neg e2, if_pos hu2, if_pos hu3, zero_add, ← hxdef, ← hydef]
    · have h8 : M ≤ (if u r ≤ 1 then M else 0) + (if q ≤ u r + 2 then M else 0) := by
        by_cases h1 : u r ≤ 1
        · rw [if_pos h1]
          refine le_add_of_nonneg_right ?_
          split_ifs
          · exact hM
          · exact le_rfl
        · have h2 : q ≤ u r + 2 := by
            by_contra h2
            exact hgood ⟨by omega, by omega⟩
          rw [if_neg h1, if_pos h2, zero_add]
      refine (minInvDist_le_left _ _).trans (h8.trans ?_)
      simp only [hg]
      linarith
  have hinj : Set.InjOn u (Finset.range q) := by
    intro r hr s hs hrs
    rw [Finset.coe_range, Set.mem_Iio] at hr hs
    have h1 : ((r : ℤ) * a + m) % (q : ℤ) = ((s : ℤ) * a + m) % (q : ℤ) := by
      rw [← huZ r, ← huZ s, hrs]
    have h2 : (q : ℤ) ∣ ((s : ℤ) - (r : ℤ)) * a := by
      have h := Int.ModEq.dvd h1
      have e : ((s : ℤ) * a + m) - ((r : ℤ) * a + m) = ((s : ℤ) - (r : ℤ)) * a := by ring
      rwa [e] at h
    have h3' : (q : ℤ) ∣ (s : ℤ) - (r : ℤ) := by
      refine Int.dvd_of_dvd_mul_left_of_gcd_one h2 ?_
      rw [Int.gcd_eq_natAbs, Int.natAbs_ofNat]
      exact (Nat.coprime_comm.1 hcop)
    have h4' : (s : ℤ) - (r : ℤ) = 0 := by
      refine Int.eq_zero_of_abs_lt_dvd h3' ?_
      rw [abs_lt]
      omega
    omega
  have himage : (Finset.range q).image u = Finset.range q := by
    refine Finset.eq_of_subset_of_card_le (fun v hv => ?_) ?_
    · obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hv
      exact Finset.mem_range.2 (hult r)
    · rw [Finset.card_image_of_injOn hinj]
  have hsum : ∑ r ∈ Finset.range q, g (u r) = ∑ v ∈ Finset.range q, g v := by
    conv_rhs => rw [← himage]
    exact (Finset.sum_image hinj).symm
  have s1 : ∑ v ∈ Finset.range q, (if v ≤ 1 then M else 0) ≤ 2 * M := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hM
    have h : ((Finset.range q).filter (fun v => v ≤ 1)).card ≤ 2 := by
      refine le_trans (Finset.card_le_card (t := Finset.range 2) fun v hv => ?_) (by simp)
      rw [Finset.mem_filter] at hv
      exact Finset.mem_range.2 (by omega)
    exact_mod_cast h
  have s2 : ∑ v ∈ Finset.range q, (if q ≤ v + 2 then M else 0) ≤ 2 * M := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hM
    have h : ((Finset.range q).filter (fun v => q ≤ v + 2)).card ≤ 2 := by
      refine le_trans (Finset.card_le_card (t := Finset.Ico (q - 2) q) fun v hv => ?_) ?_
      · rw [Finset.mem_filter, Finset.mem_range] at hv
        exact Finset.mem_Ico.2 (by omega)
      · rw [Nat.card_Ico]
        omega
    exact_mod_cast h
  have s3 : ∑ v ∈ Finset.range q, (if 2 ≤ v then (q : ℝ) / ((v : ℝ) - 1) else 0)
      ≤ (q : ℝ) * (1 + Real.log q) := by
    rw [← Finset.sum_filter]
    refine sum_reindex_le q _ (fun v => v - 2) (fun v hv => ?_) (fun v hv w hw h => ?_) _
      (fun v hv => ?_)
    · rw [Finset.mem_filter, Finset.mem_range] at hv
      dsimp only
      omega
    · rw [Finset.coe_filter, Set.mem_setOf_eq] at hv hw
      dsimp only at h
      omega
    · rw [Finset.mem_filter] at hv
      have e : (((v - 2 : ℕ)) : ℝ) + 1 = (v : ℝ) - 1 := by
        rw [Nat.cast_sub hv.2, Nat.cast_two]
        ring
      rw [e, mul_one_div]
  have s4 : ∑ v ∈ Finset.range q, (if v + 3 ≤ q then (q : ℝ) / ((q : ℝ) - v - 2) else 0)
      ≤ (q : ℝ) * (1 + Real.log q) := by
    rw [← Finset.sum_filter]
    refine sum_reindex_le q _ (fun v => q - 3 - v) (fun v hv => ?_) (fun v hv w hw h => ?_) _
      (fun v hv => ?_)
    · rw [Finset.mem_filter, Finset.mem_range] at hv
      dsimp only
      omega
    · rw [Finset.coe_filter, Set.mem_setOf_eq] at hv hw
      dsimp only at h
      omega
    · rw [Finset.mem_filter] at hv
      have e : (((q - 3 - v : ℕ)) : ℝ) + 1 = (q : ℝ) - v - 2 := by
        have h : q - 3 - v + (v + 3) = q := by omega
        have h' : (((q - 3 - v : ℕ)) : ℝ) + ((v : ℝ) + 3) = (q : ℝ) := by exact_mod_cast h
        linarith
      rw [e, mul_one_div]
  calc ∑ r ∈ Finset.range q, minInvDist M (((n0 + r : ℕ) : ℝ) * α)
      ≤ ∑ r ∈ Finset.range q, g (u r) := Finset.sum_le_sum hpoint
    _ = ∑ v ∈ Finset.range q, g v := hsum
    _ ≤ 4 * M + 2 * ((q : ℝ) * (1 + Real.log q)) := by
        simp only [hg, Finset.sum_add_distrib]
        linarith

private theorem sum_range_blocks (f : ℕ → ℝ) (q K : ℕ) :
    ∑ n ∈ Finset.range (K * q), f n
      = ∑ k ∈ Finset.range K, ∑ r ∈ Finset.range q, f (k * q + r) := by
  induction K with
  | zero => simp
  | succ K ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- **Vinogradov's lemma** near a rational point. -/
theorem vinogradov : VinogradovStatement := by
  refine ⟨24, by norm_num, ?_⟩
  intro P q H α a hP hq hH hcop hα
  set M := H / (P : ℝ) with hMdef
  have hM : 0 ≤ M := div_nonneg hH.le (Nat.cast_nonneg _)
  have hPR : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hlog : 0 ≤ Real.log q := Real.log_nonneg hqR
  have hPq : 0 ≤ (P : ℝ) / q := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rcases eq_or_lt_of_le hq with h1 | h2
  · subst h1
    simp only [Nat.cast_one, Real.log_one, mul_zero, add_zero, div_one]
    have hcard : ∑ n ∈ Finset.Icc 0 (4 * P), M = (4 * (P : ℝ) + 1) * M := by
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      push_cast
      ring
    calc ∑ n ∈ Finset.Icc 0 (4 * P), minInvDist M ((n : ℝ) * α)
        ≤ ∑ n ∈ Finset.Icc 0 (4 * P), M :=
          Finset.sum_le_sum fun n _ => minInvDist_le_left _ _
      _ = (4 * (P : ℝ) + 1) * M := hcard
      _ ≤ (24 * ((P : ℝ) + 1)) * M := mul_le_mul_of_nonneg_right (by linarith) hM
      _ = 24 * (((P : ℝ) + 1) * M) := by ring
  · have hlog2 : (1 : ℝ) / 2 ≤ Real.log q := by
      have h : Real.log 2 ≤ Real.log q :=
        Real.log_le_log two_pos (by exact_mod_cast h2)
      have := Real.log_two_gt_d9
      linarith
    set K := 4 * P / q + 1 with hK
    have hsub : Finset.Icc 0 (4 * P) ⊆ Finset.range (K * q) := by
      intro n hn
      rw [Finset.mem_Icc] at hn
      rw [Finset.mem_range, hK, Nat.add_mul, one_mul]
      exact lt_of_le_of_lt hn.2 (Nat.lt_div_mul_add hq)
    have hKR : (K : ℝ) ≤ 4 * ((P : ℝ) / q + 1) := by
      have h : (((4 * P / q : ℕ)) : ℝ) ≤ ((4 * P : ℕ) : ℝ) / (q : ℝ) := Nat.cast_div_le
      rw [hK, Nat.cast_add, Nat.cast_one]
      have e : ((4 * P : ℕ) : ℝ) / (q : ℝ) = 4 * ((P : ℝ) / q) := by
        push_cast
        ring
      linarith
    have hB : 4 * M + 2 * ((q : ℝ) * (1 + Real.log q)) ≤ 6 * (M + (q : ℝ) * Real.log q) := by
      have h : (q : ℝ) * (1 + Real.log q) ≤ (q : ℝ) * (3 * Real.log q) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      linarith
    have hB0 : 0 ≤ 4 * M + 2 * ((q : ℝ) * (1 + Real.log q)) := by
      have : 0 ≤ (q : ℝ) * (1 + Real.log q) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
      linarith
    calc ∑ n ∈ Finset.Icc 0 (4 * P), minInvDist M ((n : ℝ) * α)
        ≤ ∑ n ∈ Finset.range (K * q), minInvDist M ((n : ℝ) * α) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => ?_
          unfold minInvDist
          split_ifs
          · exact hM
          · exact le_min hM (div_nonneg zero_le_one (abs_nonneg _))
      _ = ∑ k ∈ Finset.range K, ∑ r ∈ Finset.range q,
            minInvDist M (((k * q + r : ℕ) : ℝ) * α) :=
          sum_range_blocks (fun n => minInvDist M ((n : ℝ) * α)) q K
      _ ≤ ∑ k ∈ Finset.range K, (4 * M + 2 * ((q : ℝ) * (1 + Real.log q))) :=
          Finset.sum_le_sum fun k _ => block_sum_le hq hM hcop hα (k * q)
      _ = (K : ℝ) * (4 * M + 2 * ((q : ℝ) * (1 + Real.log q))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (4 * ((P : ℝ) / q + 1)) * (6 * (M + (q : ℝ) * Real.log q)) :=
          mul_le_mul hKR hB hB0 (by linarith)
      _ = 24 * (((P : ℝ) / q + 1) * (M + (q : ℝ) * Real.log q)) := by ring

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MinorArc
