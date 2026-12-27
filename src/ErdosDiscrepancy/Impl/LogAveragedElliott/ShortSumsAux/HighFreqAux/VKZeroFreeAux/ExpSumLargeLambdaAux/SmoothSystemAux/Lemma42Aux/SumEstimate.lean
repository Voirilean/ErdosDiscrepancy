import Mathlib

noncomputable section

open scoped BigOperators Classical
open MeasureTheory

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-- Ford Lemma 4.2 auxiliary finite-sum estimate (p. 37): for
`1 ≤ h`, `1 ≤ M`, `1 ≤ R` and `-5/8 ≤ E ≤ -1/2`,
`∑_{M^{1/h} < q ≤ M^{1/h} R} q^E ≤ exp 1 · R^{1/2} · M^{(E+1)/h}`. -/
theorem vk42_sum :
    ∀ (h j : ℕ) (M R E : ℝ),
      1 ≤ h → 2 ≤ j → 1 ≤ M → 1 ≤ R →
      -(5 / 8 : ℝ) ≤ E → E ≤ -(1 / 2 : ℝ) →
      (∑ q ∈ Finset.Ioc ⌊M ^ ((1 : ℝ) / (h : ℝ))⌋₊ ⌊M ^ ((1 : ℝ) / (h : ℝ)) * R⌋₊,
          (q : ℝ) ^ E)
        ≤ Real.exp 1 * R ^ ((1 : ℝ) / 2) * M ^ ((E + 1) / (h : ℝ)) := by
  intro h j M R E hh hj hM hR hElow hEup
  set a : ℕ := ⌊M ^ ((1 : ℝ) / (h : ℝ))⌋₊ with ha_def
  set b : ℕ := ⌊M ^ ((1 : ℝ) / (h : ℝ)) * R⌋₊ with hb_def
  have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hMpos : (0 : ℝ) < M := lt_of_lt_of_le zero_lt_one hM
  have hRpos : (0 : ℝ) < R := lt_of_lt_of_le zero_lt_one hR
  have hXpos : 0 < M ^ ((1 : ℝ) / (h : ℝ)) := Real.rpow_pos_of_pos hMpos _
  have hXge1 : 1 ≤ M ^ ((1 : ℝ) / (h : ℝ)) :=
    Real.one_le_rpow hM (by positivity)
  have ha_ge1 : 1 ≤ a := by
    rw [ha_def]
    exact Nat.le_floor (by simpa using hXge1)
  have hb_ge_a : a ≤ b := by
    rw [ha_def, hb_def]
    apply Nat.floor_mono
    exact le_mul_of_one_le_right hXpos.le hR
  -- Pointwise comparison with the integral of `x^E` over `[q-1,q]`.
  have hterm : ∀ q ∈ Finset.Ioc a b,
      (q : ℝ) ^ E
        ≤ ((q : ℝ) ^ (E + 1) - ((q : ℝ) - 1) ^ (E + 1)) / (E + 1) := by
    intro q hq
    rw [Finset.mem_Ioc] at hq
    obtain ⟨hqa, hqb⟩ := hq
    have hq2nat : 2 ≤ q := by omega
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2nat
    have hqm1_pos : 0 < (q : ℝ) - 1 := by linarith
    have huIcc : Set.uIcc ((q : ℝ) - 1) (q : ℝ) = Set.Icc ((q : ℝ) - 1) (q : ℝ) :=
      Set.uIcc_of_le (by linarith)
    have hcont : ContinuousOn (fun x : ℝ => x ^ E)
        (Set.uIcc ((q : ℝ) - 1) (q : ℝ)) := by
      apply ContinuousOn.rpow_const continuousOn_id
      intro x hx
      rw [huIcc] at hx
      exact Or.inl (ne_of_gt (lt_of_lt_of_le hqm1_pos hx.1))
    have hint : IntervalIntegrable (fun x : ℝ => x ^ E) volume
        ((q : ℝ) - 1) (q : ℝ) := hcont.intervalIntegrable
    have hint_const : IntervalIntegrable (fun _ : ℝ => (q : ℝ) ^ E) volume
        ((q : ℝ) - 1) (q : ℝ) := (continuousOn_const).intervalIntegrable
    have hmono : (∫ x in ((q : ℝ) - 1)..(q : ℝ), (q : ℝ) ^ E)
        ≤ ∫ x in ((q : ℝ) - 1)..(q : ℝ), x ^ E := by
      apply intervalIntegral.integral_mono_on (by linarith) hint_const hint
      intro x hx
      exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hqm1_pos hx.1) hx.2 (by linarith)
    have hleft : (∫ x in ((q : ℝ) - 1)..(q : ℝ), (q : ℝ) ^ E) = (q : ℝ) ^ E := by
      rw [intervalIntegral.integral_const]
      have h1 : (q : ℝ) - ((q : ℝ) - 1) = 1 := by ring
      rw [h1, one_smul]
    have hright : (∫ x in ((q : ℝ) - 1)..(q : ℝ), x ^ E)
        = ((q : ℝ) ^ (E + 1) - ((q : ℝ) - 1) ^ (E + 1)) / (E + 1) :=
      integral_rpow (Or.inl (by linarith))
    rw [hleft, hright] at hmono
    exact hmono
  -- Telescoping the right-hand side over `q ∈ Ioc a b`.
  have htele : (∑ q ∈ Finset.Ioc a b,
        ((q : ℝ) ^ (E + 1) - ((q : ℝ) - 1) ^ (E + 1)))
      = (b : ℝ) ^ (E + 1) - (a : ℝ) ^ (E + 1) := by
    have hIoc_eq : Finset.Ioc a b = Finset.Ico (a + 1) (b + 1) := by
      ext q
      simp only [Finset.mem_Ioc, Finset.mem_Ico]
      omega
    rw [hIoc_eq, Finset.sum_Ico_eq_sum_range]
    have hsub : b + 1 - (a + 1) = b - a := by omega
    rw [hsub]
    let g : ℕ → ℝ := fun k => ((a + k : ℕ) : ℝ) ^ (E + 1)
    have hcongr : ∀ i ∈ Finset.range (b - a),
        (((((a + 1) + i : ℕ) : ℝ) ^ (E + 1)) -
            (((((a + 1) + i : ℕ) : ℝ) - 1) ^ (E + 1)))
          = g (i + 1) - g i := by
      intro i hi
      dsimp [g]
      have h1 : (((a + 1) + i : ℕ) : ℝ) = ((a + (i + 1) : ℕ) : ℝ) := by
        congr 1
        omega
      have h2 : (((a + (i + 1) : ℕ) : ℝ) - 1) = ((a + i : ℕ) : ℝ) := by
        have h3 : ((a + (i + 1) : ℕ) : ℝ) = ((a + i : ℕ) : ℝ) + 1 := by
          push_cast
          ring
        rw [h3]
        ring
      rw [h1, h2]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_range_sub g (b - a)]
    dsimp [g]
    have hb' : a + (b - a) = b := by omega
    rw [hb']
  have hsum_le :
      (∑ q ∈ Finset.Ioc a b, (q : ℝ) ^ E)
        ≤ ((b : ℝ) ^ (E + 1) - (a : ℝ) ^ (E + 1)) / (E + 1) := by
    calc
      (∑ q ∈ Finset.Ioc a b, (q : ℝ) ^ E)
          ≤ ∑ q ∈ Finset.Ioc a b,
              ((q : ℝ) ^ (E + 1) - ((q : ℝ) - 1) ^ (E + 1)) / (E + 1) :=
            Finset.sum_le_sum hterm
      _ = (∑ q ∈ Finset.Ioc a b,
              ((q : ℝ) ^ (E + 1) - ((q : ℝ) - 1) ^ (E + 1))) / (E + 1) := by
            rw [Finset.sum_div]
      _ = ((b : ℝ) ^ (E + 1) - (a : ℝ) ^ (E + 1)) / (E + 1) := by
            rw [htele]
  -- Bounds on the endpoint contribution.
  have hαpos : 0 < E + 1 := by linarith
  have hapow_nonneg : 0 ≤ (a : ℝ) ^ (E + 1) := Real.rpow_nonneg (Nat.cast_nonneg a) _
  have hnum_le :
      ((b : ℝ) ^ (E + 1) - (a : ℝ) ^ (E + 1)) / (E + 1)
        ≤ (b : ℝ) ^ (E + 1) / (E + 1) := by
    apply div_le_div_of_nonneg_right _ hαpos.le
    linarith
  have hb_le : (b : ℝ) ≤ M ^ ((1 : ℝ) / (h : ℝ)) * R := by
    rw [hb_def]
    exact Nat.floor_le (le_of_lt (mul_pos hXpos hRpos))
  have hpow_b_le : (b : ℝ) ^ (E + 1)
      ≤ (M ^ ((1 : ℝ) / (h : ℝ)) * R) ^ (E + 1) := by
    apply Real.rpow_le_rpow (Nat.cast_nonneg b) hb_le hαpos.le
  have hmul_pow : (M ^ ((1 : ℝ) / (h : ℝ)) * R) ^ (E + 1)
      = M ^ ((E + 1) / (h : ℝ)) * R ^ (E + 1) := by
    rw [Real.mul_rpow hXpos.le hRpos.le]
    congr 1
    rw [← Real.rpow_mul hMpos.le ((1 : ℝ) / (h : ℝ)) (E + 1)]
    congr 1
    field_simp
  have hRpow_le : R ^ (E + 1) ≤ R ^ ((1 : ℝ) / 2) := by
    apply Real.rpow_le_rpow_of_exponent_le hR (by linarith)
  have hbpow_le : (b : ℝ) ^ (E + 1)
      ≤ M ^ ((E + 1) / (h : ℝ)) * R ^ ((1 : ℝ) / 2) := by
    calc
      (b : ℝ) ^ (E + 1) ≤ (M ^ ((1 : ℝ) / (h : ℝ)) * R) ^ (E + 1) := hpow_b_le
      _ = M ^ ((E + 1) / (h : ℝ)) * R ^ (E + 1) := hmul_pow
      _ ≤ M ^ ((E + 1) / (h : ℝ)) * R ^ ((1 : ℝ) / 2) := by
            exact mul_le_mul_of_nonneg_left hRpow_le (Real.rpow_nonneg hMpos.le _)
  have hdiv_le : (b : ℝ) ^ (E + 1) / (E + 1)
      ≤ (M ^ ((E + 1) / (h : ℝ)) * R ^ ((1 : ℝ) / 2)) / (E + 1) :=
    div_le_div_of_nonneg_right hbpow_le hαpos.le
  have hinv_le : 1 / (E + 1) ≤ Real.exp 1 := by
    have hα_ge : (3 / 8 : ℝ) ≤ E + 1 := by linarith
    have hinv : 1 / (E + 1) ≤ 8 / 3 := by
      rw [div_le_iff₀ hαpos]
      nlinarith
    have hexp : (8 / 3 : ℝ) ≤ Real.exp 1 := by
      linarith [Real.exp_one_gt_d9]
    exact le_trans hinv hexp
  have hprod_nonneg : 0 ≤ M ^ ((E + 1) / (h : ℝ)) * R ^ ((1 : ℝ) / 2) :=
    mul_nonneg (Real.rpow_nonneg hMpos.le _) (Real.rpow_nonneg hRpos.le _)
  calc
    (∑ q ∈ Finset.Ioc a b, (q : ℝ) ^ E)
        ≤ ((b : ℝ) ^ (E + 1) - (a : ℝ) ^ (E + 1)) / (E + 1) := hsum_le
    _ ≤ (b : ℝ) ^ (E + 1) / (E + 1) := hnum_le
    _ ≤ (M ^ ((E + 1) / (h : ℝ)) * R ^ ((1 : ℝ) / 2)) / (E + 1) := hdiv_le
    _ = (1 / (E + 1)) * (M ^ ((E + 1) / (h : ℝ)) * R ^ ((1 : ℝ) / 2)) := by ring
    _ ≤ Real.exp 1 * (M ^ ((E + 1) / (h : ℝ)) * R ^ ((1 : ℝ) / 2)) := by
          exact mul_le_mul_of_nonneg_right hinv_le hprod_nonneg
    _ = Real.exp 1 * R ^ ((1 : ℝ) / 2) * M ^ ((E + 1) / (h : ℝ)) := by ring
