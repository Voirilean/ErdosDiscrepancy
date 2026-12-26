import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Impl.VanDerCorput.Harmonic

/-!
# Logarithmic mass of arithmetic progressions (Proposition 2.2, step 4)

Elementary harmonic (logarithmic mass) estimates used in the proof of Proposition 2.2 of
Terence Tao, *The logarithmically averaged Chowla and Elliott conjectures for two-point
correlations*, `arXiv:1509.05422v4` (see `docs/shared/papers/Tao2015-LogAveragedElliott.pdf`).

* `harmonic_range`: the harmonic sum over `z < n ≤ y` is at most `log (y / z) + 2`.
* `class_count`: the congruence `d ∣ a r + b` has at most `Nat.gcd a d ≤ a` solutions `r`
  in `Finset.range d`.
* `ap_mass`: the logarithmic mass of `{n : x/ω < n ≤ x, d ∣ a n + b}` is `O (a/d · log ω)`.
* `pretentious_shift`: `pretentiousDist` is monotone up to `2 (log (X/Y) + 1)`.
-/

open scoped BigOperators

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.CMReduction.LogMass

open ErdosDiscrepancy.Impl.VanDerCorput
open ErdosDiscrepancy.Specs.Statements

/-- Sharp form of the harmonic (logarithmic mass) estimate: for `1 ≤ z ≤ y`,
`∑_{z < n ≤ y} 1/n ≤ log (y / z) + 1`. -/
theorem harmonic_range_le (y z : ℝ) (hz : 1 ≤ z) (hzy : z ≤ y) :
    ∑ n ∈ Finset.Ioc ⌊z⌋₊ ⌊y⌋₊, (1 : ℝ) / (n : ℝ) ≤ Real.log (y / z) + 1 := by
  have hzpos : (0 : ℝ) < z := lt_of_lt_of_le zero_lt_one hz
  have hypos : (0 : ℝ) < y := lt_of_lt_of_le hzpos hzy
  have hZ1 : 1 ≤ ⌊z⌋₊ := Nat.le_floor (by exact_mod_cast hz)
  have hZY : ⌊z⌋₊ ≤ ⌊y⌋₊ := Nat.floor_mono hzy
  have hZpos : (0 : ℝ) < ((⌊z⌋₊ : ℕ) : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hZ1)
  have hYpos : (0 : ℝ) < ((⌊y⌋₊ : ℕ) : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (Nat.le_trans hZ1 hZY))
  have hle : ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (1 : ℝ) / (n : ℝ) ≤
      1 + Real.log ((⌊y⌋₊ : ℕ) : ℝ) :=
    sum_inv_le_one_add_log _
  have hge : Real.log (((⌊z⌋₊ : ℕ) : ℝ) + 1) ≤
      ∑ n ∈ Finset.Icc 1 ⌊z⌋₊, (1 : ℝ) / (n : ℝ) := by
    have hset : Finset.Ioc 0 ⌊z⌋₊ = Finset.Icc 1 ⌊z⌋₊ := by
      ext n
      simp only [Finset.mem_Ioc, Finset.mem_Icc]
      omega
    have h := sum_inv_ge_log 0 ⌊z⌋₊ (Nat.zero_le _)
    rw [hset] at h
    have hden : (((⌊z⌋₊ : ℕ) : ℝ) + 1) / (((0 : ℕ) : ℝ) + 1) =
        ((⌊z⌋₊ : ℕ) : ℝ) + 1 := by simp
    rw [hden] at h
    exact h
  have hid : ∑ n ∈ Finset.Ioc ⌊z⌋₊ ⌊y⌋₊, (1 : ℝ) / (n : ℝ) =
      (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (1 : ℝ) / (n : ℝ)) -
        ∑ n ∈ Finset.Icc 1 ⌊z⌋₊, (1 : ℝ) / (n : ℝ) := by
    have hsub : (Finset.Icc 1 ⌊y⌋₊) \ (Finset.Icc 1 ⌊z⌋₊) = Finset.Ioc ⌊z⌋₊ ⌊y⌋₊ := by
      ext n
      simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc]
      omega
    have hss : Finset.Icc 1 ⌊z⌋₊ ⊆ Finset.Icc 1 ⌊y⌋₊ := Finset.Icc_subset_Icc (le_refl 1) hZY
    rw [← hsub]
    have hsd : (∑ n ∈ (Finset.Icc 1 ⌊y⌋₊) \ (Finset.Icc 1 ⌊z⌋₊), (1 : ℝ) / (n : ℝ)) +
        (∑ n ∈ Finset.Icc 1 ⌊z⌋₊, (1 : ℝ) / (n : ℝ)) =
        ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (1 : ℝ) / (n : ℝ) := Finset.sum_sdiff hss
    linarith
  rw [hid]
  have hsub2 : (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (1 : ℝ) / (n : ℝ)) -
      ∑ n ∈ Finset.Icc 1 ⌊z⌋₊, (1 : ℝ) / (n : ℝ) ≤
      (1 + Real.log ((⌊y⌋₊ : ℕ) : ℝ)) - Real.log (((⌊z⌋₊ : ℕ) : ℝ) + 1) :=
    sub_le_sub hle hge
  have hYle : ((⌊y⌋₊ : ℕ) : ℝ) ≤ y := Nat.floor_le hypos.le
  have hZge : z ≤ ((⌊z⌋₊ : ℕ) : ℝ) + 1 := by
    have := Nat.lt_floor_add_one z
    linarith
  have hlogy : Real.log ((⌊y⌋₊ : ℕ) : ℝ) ≤ Real.log y := Real.log_le_log hYpos hYle
  have hlogz : Real.log z ≤ Real.log (((⌊z⌋₊ : ℕ) : ℝ) + 1) := Real.log_le_log hzpos hZge
  have hdivlog : Real.log (y / z) = Real.log y - Real.log z := Real.log_div hypos.ne' hzpos.ne'
  linarith

/-- Harmonic (logarithmic mass) estimate: for `1 ≤ z ≤ y`,
`∑_{z < n ≤ y} 1/n ≤ log (y / z) + 2`. -/
theorem harmonic_range (y z : ℝ) (hz : 1 ≤ z) (hzy : z ≤ y) :
    ∑ n ∈ Finset.Ioc ⌊z⌋₊ ⌊y⌋₊, (1 : ℝ) / (n : ℝ) ≤ Real.log (y / z) + 2 :=
  (harmonic_range_le y z hz hzy).trans (by linarith)


/-- The congruence `d ∣ a r + b` has at most `Nat.gcd a d ≤ a` solutions `r` in `Finset.range d`. -/
theorem class_count (a d : ℕ) (ha : 1 ≤ a) (hd : 1 ≤ d) (b : ℤ) :
    ((Finset.range d).filter (fun (r : ℕ) => (d : ℤ) ∣ (a : ℤ) * (r : ℤ) + b)).card ≤ a := by
  classical
  have hgpos : 0 < Nat.gcd a d := Nat.gcd_pos_of_pos_right a hd
  have hga : Nat.gcd a d ∣ a := Nat.gcd_dvd_left a d
  have hgd : Nat.gcd a d ∣ d := Nat.gcd_dvd_right a d
  have hcop : (a / Nat.gcd a d).Coprime (d / Nat.gcd a d) := Nat.coprime_div_gcd_div_gcd hgpos
  have hd'pos : 0 < d / Nat.gcd a d := Nat.div_pos (Nat.le_of_dvd hd hgd) hgpos
  have hd'g : d = Nat.gcd a d * (d / Nat.gcd a d) := by
    have h := Nat.div_mul_cancel hgd
    exact h.symm.trans (mul_comm _ _)
  rcases ((Finset.range d).filter (fun (r : ℕ) => (d : ℤ) ∣ (a : ℤ) * (r : ℤ) + b)).eq_empty_or_nonempty
    with he | hne
  · have hz := Finset.card_eq_zero.mpr he
    omega
  · obtain ⟨r₀, hr₀⟩ := hne
    obtain ⟨hr₀mem, hr₀dvd⟩ := Finset.mem_filter.mp hr₀
    have hcastd : (d : ℤ) = ((Nat.gcd a d : ℕ) : ℤ) * (((d / Nat.gcd a d : ℕ) : ℤ)) := by
      have h := Nat.div_mul_cancel hgd
      have h2 : (((d / Nat.gcd a d : ℕ) * (Nat.gcd a d : ℕ) : ℕ) : ℤ) = (d : ℤ) := by rw [h]
      rw [Nat.cast_mul] at h2
      rw [← h2]
      ring
    have hcasta : (a : ℤ) = ((Nat.gcd a d : ℕ) : ℤ) * (((a / Nat.gcd a d : ℕ) : ℤ)) := by
      have h := Nat.div_mul_cancel hga
      have h2 : (((a / Nat.gcd a d : ℕ) * (Nat.gcd a d : ℕ) : ℕ) : ℤ) = (a : ℤ) := by rw [h]
      rw [Nat.cast_mul] at h2
      rw [← h2]
      ring
    have hgint : ((Nat.gcd a d : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hgpos.ne'
    have hmod : ∀ r ∈ (Finset.range d).filter (fun (r : ℕ) => (d : ℤ) ∣ (a : ℤ) * (r : ℤ) + b),
        r % (d / Nat.gcd a d) = r₀ % (d / Nat.gcd a d) := by
      intro r hr
      obtain ⟨hrmem, hrdvd⟩ := Finset.mem_filter.mp hr
      have hstep1 : (d : ℤ) ∣ (a : ℤ) * ((r : ℤ) - (r₀ : ℤ)) := by
        have e : (a : ℤ) * ((r : ℤ) - (r₀ : ℤ)) =
            ((a : ℤ) * (r : ℤ) + b) - ((a : ℤ) * (r₀ : ℤ) + b) := by ring
        rw [e]
        exact dvd_sub hrdvd hr₀dvd
      rw [hcasta, hcastd] at hstep1
      have hstep1' : ((Nat.gcd a d : ℕ) : ℤ) * (((d / Nat.gcd a d : ℕ) : ℤ)) ∣
          ((Nat.gcd a d : ℕ) : ℤ) *
            ((((a / Nat.gcd a d : ℕ) : ℤ)) * ((r : ℤ) - (r₀ : ℤ))) := by
        simpa only [mul_assoc] using hstep1
      have hstep2 : (((d / Nat.gcd a d : ℕ) : ℤ)) ∣
          (((a / Nat.gcd a d : ℕ) : ℤ)) * ((r : ℤ) - (r₀ : ℤ)) := by
        exact Int.dvd_of_mul_dvd_mul_left hgint hstep1'
      have hcast : (((a / Nat.gcd a d : ℕ) : ℤ)).natAbs = a / Nat.gcd a d := by
        have h := Int.natAbs_of_nonneg (Nat.cast_nonneg (a / Nat.gcd a d))
        exact_mod_cast h
      have hstep3 : (d / Nat.gcd a d) ∣ (a / Nat.gcd a d) * (((r : ℤ) - (r₀ : ℤ)).natAbs) := by
        have h := Int.natCast_dvd.mp hstep2
        rw [Int.natAbs_mul, hcast] at h
        exact h
      have hstep4 : (d / Nat.gcd a d) ∣ ((r : ℤ) - (r₀ : ℤ)).natAbs :=
        Nat.Coprime.dvd_of_dvd_mul_left hcop.symm hstep3
      have hstep5 : (((d / Nat.gcd a d : ℕ) : ℤ)) ∣ ((r : ℤ) - (r₀ : ℤ)) :=
        Int.natCast_dvd.mpr hstep4
      have hme : ((r₀ : ℕ) : ℤ) % ((d / Nat.gcd a d : ℕ) : ℤ) =
          ((r : ℕ) : ℤ) % ((d / Nat.gcd a d : ℕ) : ℤ) := Int.modEq_of_dvd hstep5
      have e1 : (((r % (d / Nat.gcd a d) : ℕ)) : ℤ) =
          ((r : ℕ) : ℤ) % ((d / Nat.gcd a d : ℕ) : ℤ) := Int.natCast_mod _ _
      have e2 : (((r₀ % (d / Nat.gcd a d) : ℕ)) : ℤ) =
          ((r₀ : ℕ) : ℤ) % ((d / Nat.gcd a d : ℕ) : ℤ) := Int.natCast_mod _ _
      have hz : (((r % (d / Nat.gcd a d) : ℕ)) : ℤ) =
          (((r₀ % (d / Nat.gcd a d) : ℕ)) : ℤ) := by rw [e1, e2, hme]
      exact_mod_cast hz
    have hsub : (Finset.range d).filter (fun (r : ℕ) => (d : ℤ) ∣ (a : ℤ) * (r : ℤ) + b) ⊆
        (Finset.range d).filter (fun r => r % (d / Nat.gcd a d) = r₀ % (d / Nat.gcd a d)) := by
      intro r hr
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).1, hmod r hr⟩
    have hcard : ((Finset.range d).filter
        (fun r => r % (d / Nat.gcd a d) = r₀ % (d / Nat.gcd a d))).card ≤ Nat.gcd a d := by
      have key : ((Finset.range d).filter
          (fun r => r % (d / Nat.gcd a d) = r₀ % (d / Nat.gcd a d))).card ≤
          (Finset.range (Nat.gcd a d)).card := by
        refine Finset.card_le_card_of_injOn (fun r => r / (d / Nat.gcd a d)) ?_ ?_
        · intro r hr
          have hrmem := (Finset.mem_filter.mp hr).1
          simp only [Finset.mem_range] at hrmem
          have hlt : r / (d / Nat.gcd a d) < Nat.gcd a d := by
            rw [Nat.div_lt_iff_lt_mul hd'pos, ← hd'g]
            exact hrmem
          simp only [Finset.mem_range]
          exact hlt
        · intro r hr r' hr' hdiv
          have h1 := (Finset.mem_filter.mp hr).2
          have h2 := (Finset.mem_filter.mp hr').2
          have hrmod : r % (d / Nat.gcd a d) = r' % (d / Nat.gcd a d) := by rw [h1, h2]
          have hA := Nat.div_add_mod r (d / Nat.gcd a d)
          have hB := Nat.div_add_mod r' (d / Nat.gcd a d)
          have hdiv' : r / (d / Nat.gcd a d) = r' / (d / Nat.gcd a d) := hdiv
          rw [hdiv'] at hA
          linarith
      rwa [Finset.card_range] at key
    calc ((Finset.range d).filter (fun (r : ℕ) => (d : ℤ) ∣ (a : ℤ) * (r : ℤ) + b)).card
        ≤ ((Finset.range d).filter
            (fun r => r % (d / Nat.gcd a d) = r₀ % (d / Nat.gcd a d))).card :=
          Finset.card_le_card hsub
      _ ≤ Nat.gcd a d := hcard
      _ ≤ a := Nat.le_of_dvd ha hga

set_option maxHeartbeats 1600000 in
/-- **Step 4 of Proposition 2.2 of `arXiv:1509.05422v4`**: the logarithmic mass of the set
`{n : x/ω < n ≤ x, d ∣ a n + b}` is at most `(2 a / d) (log ω + 5)`. -/
theorem ap_mass (a d : ℕ) (ha : 1 ≤ a) (hd : 1 ≤ d) (b : ℤ) (hbd : 2 * |b| < d)
    (x ω : ℝ) (h1 : 1 ≤ x / ω) (h2 : ω ≤ x) (hx : 2 * |b| ≤ x) (hω : 1 ≤ ω) :
    ∑ n ∈ Finset.Ioc ⌊x / ω⌋₊ ⌊x⌋₊,
        (if 0 < (a : ℤ) * (n : ℤ) + b ∧ (d : ℤ) ∣ (a : ℤ) * (n : ℤ) + b
         then (1 : ℝ) / (n : ℝ) else 0) ≤
      (2 * (a : ℝ) / (d : ℝ)) * (Real.log ω + 5) := by
  classical
  have hnpos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have haR : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hωpos : (0 : ℝ) < ω := lt_of_lt_of_le zero_lt_one hω
  have hxpos : (0 : ℝ) < x := lt_of_lt_of_le hωpos h2
  have hbdR : (2 : ℝ) * ((|b| : ℤ) : ℝ) < (d : ℝ) := by exact_mod_cast hbd
  have hxR : (2 : ℝ) * ((|b| : ℤ) : ℝ) ≤ x := by exact_mod_cast hx
  have habsEq : ((|b| : ℤ) : ℝ) = |(b : ℝ)| := Int.cast_abs (R := ℝ) (a := b)
  have hble : (b : ℝ) ≤ ((|b| : ℤ) : ℝ) := by
    rw [habsEq]; exact le_abs_self _
  have hxω : x / ω ≤ x := by
    rw [div_le_iff₀ hωpos]
    nlinarith
  have hxb : (0 : ℝ) < (a : ℝ) * x + (b : ℝ) := by
    have hnb : -((|b| : ℤ) : ℝ) ≤ (b : ℝ) := by
      have h := neg_abs_le ((b : ℝ))
      rw [← habsEq] at h
      exact h
    have habsnn : (0 : ℝ) ≤ ((|b| : ℤ) : ℝ) := by positivity
    nlinarith [hxR, haR, hxpos, hnb, habsnn]
  set u : ℝ := ((a : ℝ) * (x / ω) + (b : ℝ)) / (d : ℝ) with hu
  set v : ℝ := ((a : ℝ) * x + (b : ℝ)) / (d : ℝ) with hv
  have hA : (d : ℝ) * u = (a : ℝ) * (x / ω) + (b : ℝ) := by
    rw [hu]
    have h : (((a : ℝ) * (x / ω) + (b : ℝ)) : ℝ) / (d : ℝ) * (d : ℝ) =
        (a : ℝ) * (x / ω) + (b : ℝ) := div_mul_cancel₀ _ hdpos.ne'
    calc (d : ℝ) * (((a : ℝ) * (x / ω) + (b : ℝ)) / (d : ℝ))
        = (((a : ℝ) * (x / ω) + (b : ℝ)) / (d : ℝ)) * (d : ℝ) := mul_comm _ _
      _ = (a : ℝ) * (x / ω) + (b : ℝ) := h
  have hB : (d : ℝ) * v = (a : ℝ) * x + (b : ℝ) := by
    rw [hv]
    have h : (((a : ℝ) * x + (b : ℝ)) : ℝ) / (d : ℝ) * (d : ℝ) =
        (a : ℝ) * x + (b : ℝ) := div_mul_cancel₀ _ hdpos.ne'
    calc (d : ℝ) * (((a : ℝ) * x + (b : ℝ)) / (d : ℝ))
        = (((a : ℝ) * x + (b : ℝ)) / (d : ℝ)) * (d : ℝ) := mul_comm _ _
      _ = (a : ℝ) * x + (b : ℝ) := h
  have hvpos : (0 : ℝ) < v := by
    rw [hv]; exact div_pos hxb hdpos
  have huv : u ≤ v := by
    apply (mul_le_mul_left hdpos).mp
    rw [hA, hB]
    have hle : (a : ℝ) * (x / ω) ≤ (a : ℝ) * x := by gcongr
    linarith
  have hkey : (b : ℝ) * (1 - ω) ≤ ((|b| : ℤ) : ℝ) * ω := by
    rcases le_or_lt (0 : ℝ) (b : ℝ) with hb0 | hb0
    · have hz : (b : ℝ) * (1 - ω) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hb0 (by linarith [hω])
      have hp : (0 : ℝ) ≤ ((|b| : ℤ) : ℝ) * ω := by positivity
      linarith
    · have hneg : ((|b| : ℤ) : ℝ) = -(b : ℝ) := by
        rw [habsEq, abs_of_neg hb0]
      have hz : (b : ℝ) * (1 - ω) = ((|b| : ℤ) : ℝ) * (ω - 1) := by rw [hneg]; ring
      have hnn : (0 : ℝ) ≤ ((|b| : ℤ) : ℝ) := by positivity
      have hle : ((|b| : ℤ) : ℝ) * (ω - 1) ≤ ((|b| : ℤ) : ℝ) * ω := by
        nlinarith [hnn, hωpos]
      linarith
  have hvA : 1 ≤ u → v ≤ 3 * ω * u := by
    intro hu1
    have hdu : (d : ℝ) ≤ (d : ℝ) * u := by
      have h : (d : ℝ) * 1 ≤ (d : ℝ) * u := by gcongr
      simpa using h
    have hAg : (a : ℝ) * (x / ω) + (b : ℝ) = (d : ℝ) * u := hA.symm
    have habsle : ((|b| : ℤ) : ℝ) ≤ ((a : ℝ) * (x / ω) + (b : ℝ)) / 2 := by
      have h2' : (d : ℝ) ≤ (a : ℝ) * (x / ω) + (b : ℝ) := by rw [hAg]; exact hdu
      linarith
    have hnn : (0 : ℝ) ≤ (a : ℝ) * (x / ω) + (b : ℝ) := by linarith
    have hmul : ((|b| : ℤ) : ℝ) * ω ≤ 2 * ω * ((a : ℝ) * (x / ω) + (b : ℝ)) := by
      have h1' : ((|b| : ℤ) : ℝ) * ω ≤ (((a : ℝ) * (x / ω) + (b : ℝ)) / 2) * ω := by
        gcongr
      nlinarith
    have hfin : (a : ℝ) * x + (b : ℝ) ≤ 3 * ω * ((a : ℝ) * (x / ω) + (b : ℝ)) := by
      have hsplit : (a : ℝ) * x + (b : ℝ) =
          ω * ((a : ℝ) * (x / ω) + (b : ℝ)) + (b : ℝ) * (1 - ω) := by
        field_simp [hωpos.ne']
        ring
      linarith
    apply (mul_le_mul_left hdpos).mp
    have hid : (d : ℝ) * (3 * ω * u) = 3 * ω * ((d : ℝ) * u) := by ring
    rw [hid, hB, hA]
    exact hfin
  have hvB : u < 1 → v ≤ 2 * ω := by
    intro hu1
    have hdu : (d : ℝ) * u < (d : ℝ) := by
      have h : (d : ℝ) * u < (d : ℝ) * 1 := by gcongr
      simpa using h
    have h1' : (a : ℝ) * (x / ω) + (b : ℝ) < (d : ℝ) := by linarith [hA]
    have h2' : (a : ℝ) * x + (b : ℝ) < ω * (d : ℝ) + ((|b| : ℤ) : ℝ) * ω := by
      have hsplit : (a : ℝ) * x + (b : ℝ) =
          ω * ((a : ℝ) * (x / ω) + (b : ℝ)) + (b : ℝ) * (1 - ω) := by
        field_simp [hωpos.ne']
        ring
      have hω1 : (0 : ℝ) ≤ ω := hωpos.le
      nlinarith
    have h3' : ((|b| : ℤ) : ℝ) * ω ≤ ω * (d : ℝ) := by
      have : ((|b| : ℤ) : ℝ) < (d : ℝ) := by linarith
      nlinarith [hωpos.le]
    have h5 : (d : ℝ) * v < (d : ℝ) * (2 * ω) := by
      have hid : (d : ℝ) * (2 * ω) = 2 * ω * (d : ℝ) := by ring
      rw [hB, hid]
      nlinarith
    have := (mul_lt_mul_left hdpos).mp h5
    linarith
  set m : ℕ → ℕ := fun n => (((a : ℤ) * (n : ℤ) + b) / (d : ℤ)).toNat with hmdef
  set S : Finset ℕ := (Finset.Ioc ⌊x / ω⌋₊ ⌊x⌋₊).filter
    (fun n => 0 < (a : ℤ) * (n : ℤ) + b ∧ (d : ℤ) ∣ (a : ℤ) * (n : ℤ) + b) with hSdef
  have hgoal0 : ∑ n ∈ Finset.Ioc ⌊x / ω⌋₊ ⌊x⌋₊,
      (if 0 < (a : ℤ) * (n : ℤ) + b ∧ (d : ℤ) ∣ (a : ℤ) * (n : ℤ) + b
       then (1 : ℝ) / (n : ℝ) else 0) = ∑ n ∈ S, (1 : ℝ) / (n : ℝ) := by
    rw [hSdef, Finset.sum_filter]
  have hK : ∀ n ∈ S, 1 ≤ m n ∧
      (d : ℝ) * ((m n : ℕ) : ℝ) = (a : ℝ) * (n : ℝ) + (b : ℝ) ∧
      ((m n : ℕ) : ℝ) ≤ v ∧ u < ((m n : ℕ) : ℝ) ∧
      (1 : ℝ) / (n : ℝ) ≤ (2 * (a : ℝ)) / ((d : ℝ) * ((m n : ℕ) : ℝ)) := by
    intro n hn
    obtain ⟨hnIoc, hn2⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn3, hn4⟩ := hn2
    obtain ⟨hn5, hn6⟩ := Finset.mem_Ioc.mp hnIoc
    have hfloor1 : 1 ≤ ⌊x / ω⌋₊ := Nat.le_floor (by exact_mod_cast h1)
    have hn1 : 1 ≤ n := by omega
    have hnRpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hq : (((a : ℤ) * (n : ℤ) + b) / (d : ℤ)) * (d : ℤ) = (a : ℤ) * (n : ℤ) + b :=
      Int.ediv_mul_cancel hn4
    have hqpos : 0 < ((a : ℤ) * (n : ℤ) + b) / (d : ℤ) := by
      by_contra hcon
      have hle : ((a : ℤ) * (n : ℤ) + b) / (d : ℤ) * (d : ℤ) ≤ 0 := by
        refine mul_nonpos_of_nonpos_of_nonneg ?_ (by exact_mod_cast Nat.zero_le d)
        push_neg at hcon
        omega
      rw [hq] at hle
      linarith
    have hKq : ((m n : ℕ) : ℤ) = ((a : ℤ) * (n : ℤ) + b) / (d : ℤ) :=
      Int.toNat_of_nonneg hqpos.le
    have hK1 : 1 ≤ m n := by
      have h2 : (0 : ℤ) < ((m n : ℕ) : ℤ) := by rw [hKq]; exact hqpos
      exact_mod_cast h2
    have hkey2 : (d : ℤ) * ((m n : ℕ) : ℤ) = (a : ℤ) * (n : ℤ) + b := by
      have h1 : (d : ℤ) * (((a : ℤ) * (n : ℤ) + b) / (d : ℤ)) = (a : ℤ) * (n : ℤ) + b := by
        rw [mul_comm]
        exact hq
      rw [hKq]
      exact h1
    have hkeyR : (d : ℝ) * ((m n : ℕ) : ℝ) = (a : ℝ) * (n : ℝ) + (b : ℝ) := by
      exact_mod_cast hkey2
    have hnle : (n : ℝ) ≤ x := by
      have h1' : ((n : ℕ) : ℝ) ≤ ((⌊x⌋₊ : ℕ) : ℝ) := by exact_mod_cast hn6
      have h2' : ((⌊x⌋₊ : ℕ) : ℝ) ≤ x := Nat.floor_le hxpos.le
      linarith
    have hngt : x / ω < (n : ℝ) := by
      have h1' : (x / ω) < ((⌊x / ω⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
      have h3' : ⌊x / ω⌋₊ + 1 ≤ n := by omega
      have h4' : ((⌊x / ω⌋₊ : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h3'
      linarith
    have hKle : ((m n : ℕ) : ℝ) ≤ v := by
      have h : (d : ℝ) * ((m n : ℕ) : ℝ) ≤ (d : ℝ) * v := by
        rw [hB, hkeyR]
        have hle : (a : ℝ) * (n : ℝ) ≤ (a : ℝ) * x := by gcongr
        linarith
      exact (mul_le_mul_left hdpos).mp h
    have hKgt : u < ((m n : ℕ) : ℝ) := by
      have h : (d : ℝ) * u < (d : ℝ) * ((m n : ℕ) : ℝ) := by
        rw [hA, hkeyR]
        have hle : (a : ℝ) * (x / ω) < (a : ℝ) * (n : ℝ) := by gcongr
        linarith
      exact (mul_lt_mul_left hdpos).mp h
    have hterm : (1 : ℝ) / (n : ℝ) ≤ (2 * (a : ℝ)) / ((d : ℝ) * ((m n : ℕ) : ℝ)) := by
      have hBpos : (0 : ℝ) < (d : ℝ) * ((m n : ℕ) : ℝ) := by positivity
      rw [div_le_div_iff₀ hnRpos hBpos]
      have hK1' : (1 : ℝ) ≤ ((m n : ℕ) : ℝ) := by exact_mod_cast hK1
      have hb2 : (b : ℝ) ≤ ((d : ℝ) * ((m n : ℕ) : ℝ)) / 2 := by
        have h1' : (d : ℝ) / 2 ≤ ((d : ℝ) * ((m n : ℕ) : ℝ)) / 2 := by
          nlinarith [hK1', hdpos]
        linarith
      have hAeq : (a : ℝ) * (n : ℝ) = (d : ℝ) * ((m n : ℕ) : ℝ) - (b : ℝ) := by
        linarith [hkeyR]
      nlinarith
    exact ⟨hK1, hkeyR, hKle, hKgt, hterm⟩
  have hinj : ∀ n ∈ S, ∀ n' ∈ S, m n = m n' → n = n' := by
    intro n hn n' hn' hEq
    obtain ⟨-, hkeyn, -, -, -⟩ := hK n hn
    obtain ⟨-, hkeyn', -, -, -⟩ := hK n' hn'
    have hEqR : ((m n : ℕ) : ℝ) = ((m n' : ℕ) : ℝ) := by exact_mod_cast hEq
    have hne : (a : ℝ) * (n : ℝ) = (a : ℝ) * (n' : ℝ) := by
      nlinarith [hEqR, hkeyn, hkeyn']
    have hnne : (n : ℝ) = (n' : ℝ) := mul_left_cancel₀ hnpos.ne' hne
    exact_mod_cast hnne
  have himg : (∑ n ∈ S, (1 : ℝ) / ((m n : ℕ) : ℝ)) =
      ∑ K ∈ S.image m, (1 : ℝ) / (K : ℝ) :=
    (Finset.sum_image (f := fun K : ℕ => (1 : ℝ) / (K : ℝ)) hinj).symm
  have hsum : ∑ n ∈ S, (1 : ℝ) / ((m n : ℕ) : ℝ) ≤ Real.log ω + 5 := by
    rw [himg]
    by_cases hu1 : 1 ≤ u
    · have hupos : (0 : ℝ) < u := lt_of_lt_of_le zero_lt_one hu1
      have hsub : S.image m ⊆ Finset.Ioc ⌊u⌋₊ ⌊v⌋₊ := by
        intro K hKmem
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hKmem
        obtain ⟨-, -, hKle, hKgt, -⟩ := hK n hn
        simp only [Finset.mem_Ioc]
        refine ⟨?_, Nat.le_floor hKle⟩
        exact (Nat.floor_lt hupos.le).mpr hKgt
      have hvu : v / u ≤ 3 * ω := (div_le_iff₀ hupos).mpr (hvA hu1)
      have hlog1 : Real.log (v / u) ≤ Real.log (3 * ω) :=
        Real.log_le_log (by positivity) hvu
      have hlog2 : Real.log (3 * ω) = Real.log 3 + Real.log ω :=
        Real.log_mul (by norm_num) hωpos.ne'
      have hlog3 : Real.log 3 ≤ 2 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
        linarith
      calc (∑ K ∈ S.image m, (1 : ℝ) / (K : ℝ))
          ≤ ∑ K ∈ Finset.Ioc ⌊u⌋₊ ⌊v⌋₊, (1 : ℝ) / (K : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)
        _ ≤ Real.log (v / u) + 1 := harmonic_range_le v u hu1 huv
        _ ≤ Real.log ω + 5 := by linarith
    · have hsub : S.image m ⊆ Finset.Icc 1 ⌊v⌋₊ := by
        intro K hKmem
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hKmem
        obtain ⟨hK1, -, hKle, -, -⟩ := hK n hn
        simp only [Finset.mem_Icc]
        exact ⟨hK1, Nat.le_floor hKle⟩
      have hv2 : v ≤ 2 * ω := hvB (lt_of_not_ge hu1)
      have hN2 : ((⌊v⌋₊ : ℕ) : ℝ) ≤ 2 * ω := by
        have h1' : ((⌊v⌋₊ : ℕ) : ℝ) ≤ v := Nat.floor_le hvpos.le
        linarith
      have hlogN : Real.log ((⌊v⌋₊ : ℕ) : ℝ) ≤ Real.log (2 * ω) := by
        rcases Nat.eq_zero_or_pos ⌊v⌋₊ with h0 | h0
        · rw [h0]
          simp only [Nat.cast_zero, Real.log_zero]
          exact Real.log_nonneg (by nlinarith [hωpos])
        · exact Real.log_le_log (by exact_mod_cast h0) hN2
      have hlog2w : Real.log (2 * ω) = Real.log 2 + Real.log ω :=
        Real.log_mul (by norm_num) hωpos.ne'
      have hlog2le : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
        linarith
      calc (∑ K ∈ S.image m, (1 : ℝ) / (K : ℝ))
          ≤ ∑ K ∈ Finset.Icc 1 ⌊v⌋₊, (1 : ℝ) / (K : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)
        _ ≤ 1 + Real.log ((⌊v⌋₊ : ℕ) : ℝ) := sum_inv_le_one_add_log _
        _ ≤ Real.log ω + 5 := by linarith
  rw [hgoal0]
  calc (∑ n ∈ S, (1 : ℝ) / (n : ℝ))
      ≤ ∑ n ∈ S, (2 * (a : ℝ)) / ((d : ℝ) * ((m n : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun n hn => (hK n hn).2.2.2.2
    _ = (2 * (a : ℝ) / (d : ℝ)) * ∑ n ∈ S, (1 : ℝ) / ((m n : ℕ) : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        field_simp
    _ ≤ (2 * (a : ℝ) / (d : ℝ)) * (Real.log ω + 5) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)

/-- The pretentious distance is monotone in the upper limit: for `1 ≤ Y ≤ X`,
`pretentiousDist g χ t X ≤ pretentiousDist g χ t Y + 2 (log (X/Y) + 1)`. -/
theorem pretentious_shift (g : ℕ → ℂ) (hg : ∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ 1)
    (q : ℕ) (χ : DirichletCharacter ℂ q) (t X Y : ℝ) (hY : 1 ≤ Y) (hYX : Y ≤ X) :
    pretentiousDist g χ t X ≤ pretentiousDist g χ t Y + 2 * (Real.log (X / Y) + 1) := by
  classical
  have hYpos : (0 : ℝ) < Y := lt_of_lt_of_le zero_lt_one hY
  have hXpos : (0 : ℝ) < X := lt_of_lt_of_le hYpos hYX
  -- the character is bounded by one at primes (no `NeZero q` assumption needed)
  have hχnorm : ∀ p : ℕ, p.Prime → ‖(χ (p : ZMod q))‖ ≤ 1 := by
    intro p hp
    by_cases hu : IsUnit (p : ZMod q)
    · by_cases hq : q = 0
      · subst hq
        exact absurd (ZMod.eq_one_of_isUnit_natCast hu) (Nat.Prime.ne_one hp)
      · haveI : NeZero q := ⟨hq⟩
        exact dirichletChar_norm_le_one χ _
    · rw [MulChar.map_nonunit χ hu, norm_zero]
      exact zero_le_one
  -- the summands are bounded by `2 / p`
  have hterm : ∀ p ∈ (Finset.Ioc ⌊Y⌋₊ ⌊X⌋₊).filter Nat.Prime,
      (1 - (g p * starRingEnd ℂ (χ (p : ZMod q)) * (p : ℂ) ^ (-(t : ℂ) * Complex.I)).re) / (p : ℝ) ≤
        (2 : ℝ) / (p : ℝ) := by
    intro p hp
    obtain ⟨hpIoc, hpprime⟩ := Finset.mem_filter.mp hp
    have hpre : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpprime.pos
    have hpow : ‖(p : ℂ) ^ (-(t : ℂ) * Complex.I)‖ = 1 := by
      have hpNe : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpprime.ne_zero
      rw [Complex.cpow_def_of_ne_zero hpNe, ← Complex.ofReal_natCast,
        ← Complex.ofReal_log hpre.le, Complex.norm_eq_abs, Complex.abs_exp]
      have hre0 : ∀ r : ℝ, ((r : ℂ) * (-(t : ℂ) * Complex.I)).re = 0 := fun r => by
        simp [Complex.mul_re]
      rw [hre0, Real.exp_zero]
    have hnorm : ‖g p * starRingEnd ℂ (χ (p : ZMod q)) * (p : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ≤ 1 := by
      rw [norm_mul, norm_mul, RCLike.norm_conj, hpow]
      have h1 : ‖g p‖ ≤ 1 := hg p hpprime.one_le
      have h2 : ‖χ (p : ZMod q)‖ ≤ 1 := hχnorm p hpprime
      have h0g : (0 : ℝ) ≤ ‖g p‖ := norm_nonneg _
      have h0c : (0 : ℝ) ≤ ‖χ (p : ZMod q)‖ := norm_nonneg _
      nlinarith
    have hre : (-1 : ℝ) ≤ (g p * starRingEnd ℂ (χ (p : ZMod q)) * (p : ℂ) ^ (-(t : ℂ) * Complex.I)).re := by
      have h1 := neg_le_abs ((g p * starRingEnd ℂ (χ (p : ZMod q)) *
        (p : ℂ) ^ (-(t : ℂ) * Complex.I)).re)
      have h2 : |(g p * starRingEnd ℂ (χ (p : ZMod q)) * (p : ℂ) ^ (-(t : ℂ) * Complex.I)).re| ≤
          ‖g p * starRingEnd ℂ (χ (p : ZMod q)) * (p : ℂ) ^ (-(t : ℂ) * Complex.I)‖ := by
        rw [Complex.norm_eq_abs]
        exact Complex.abs_re_le_abs _
      linarith
    have hle : (1 - (g p * starRingEnd ℂ (χ (p : ZMod q)) * (p : ℂ) ^ (-(t : ℂ) * Complex.I)).re) ≤ 2 := by
      linarith
    exact div_le_div_of_nonneg_right hle hpre.le
  -- splitting the prime sum
  have hset : ((Finset.Icc 2 ⌊X⌋₊).filter Nat.Prime) =
      ((Finset.Icc 2 ⌊Y⌋₊).filter Nat.Prime) ∪ ((Finset.Ioc ⌊Y⌋₊ ⌊X⌋₊).filter Nat.Prime) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h2, hX⟩, hpr⟩
      rcases le_or_lt p ⌊Y⌋₊ with h | h
      · exact Or.inl ⟨⟨h2, h⟩, hpr⟩
      · exact Or.inr ⟨⟨h, hX⟩, hpr⟩
    · rintro (⟨⟨h2, hY⟩, hpr⟩ | ⟨⟨hY, hX⟩, hpr⟩)
      · exact ⟨⟨h2, le_trans hY (Nat.floor_mono hYX)⟩, hpr⟩
      · exact ⟨⟨by have := hpr.two_le; omega, hX⟩, hpr⟩
  have hdisj : Disjoint ((Finset.Icc 2 ⌊Y⌋₊).filter Nat.Prime)
      ((Finset.Ioc ⌊Y⌋₊ ⌊X⌋₊).filter Nat.Prime) := by
    refine Finset.disjoint_iff_ne.mpr ?_
    intro a ha b hab
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at ha hab
    omega
  have hsumC : (∑ p ∈ (Finset.Ioc ⌊Y⌋₊ ⌊X⌋₊).filter Nat.Prime,
      (1 - (g p * starRingEnd ℂ (χ (p : ZMod q)) * (p : ℂ) ^ (-(t : ℂ) * Complex.I)).re) / (p : ℝ)) ≤
      2 * (Real.log (X / Y) + 1) := by
    calc (∑ p ∈ (Finset.Ioc ⌊Y⌋₊ ⌊X⌋₊).filter Nat.Prime,
          (1 - (g p * starRingEnd ℂ (χ (p : ZMod q)) * (p : ℂ) ^ (-(t : ℂ) * Complex.I)).re) / (p : ℝ))
        ≤ ∑ p ∈ (Finset.Ioc ⌊Y⌋₊ ⌊X⌋₊).filter Nat.Prime, (2 : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊X⌋₊, (2 : ℝ) / (n : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun i _ _ => by positivity)
      _ = 2 * ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊X⌋₊, (1 : ℝ) / (n : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          ring
      _ ≤ 2 * (Real.log (X / Y) + 1) := by
          gcongr
          exact harmonic_range_le X Y hY hYX
  unfold pretentiousDist
  rw [hset, Finset.sum_union hdisj]
  linarith

end ErdosDiscrepancy.Impl.LogAveragedElliott.CMReduction.LogMass
