import Mathlib
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare.Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare.MeanValue.ContinuousMean

/-!
# Pointwise Ramaré–Buchstab decomposition and L² error bound

Proves `ramare_error_l2_bound`, bounding the continuous mean square on `[-T, T]`
of the difference between `∑_{X ≤ n ≤ 2X} a n / n^{1+it}` and
`∑_{v ∈ mrI H P Q} mrQPoly c P Q v H (1+it) * mrRPoly b P Q v H X (1+it)`
for `1 ≤ H`, `2 ≤ P ≤ Q`, `4 * Q ≤ X`, `1 ≤ T`, `1 ≤ X`.
-/

noncomputable section

open scoped BigOperators Classical
open MeasureTheory
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.Defs

set_option maxHeartbeats 1200000

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare

private lemma exp_sub_one_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x - 1 ≤ 2 * x := by
  have h1 : Real.exp x ≤ 1 + x + x ^ 2 := by
    have := Real.exp_bound (x := x) (n := 2) (by rw [abs_of_nonneg hx0]; exact hx1) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
      pow_zero, div_one, zero_add, pow_one, Nat.cast_mul, Nat.cast_ofNat, abs_of_nonneg hx0] at this
    norm_num at this
    rw [abs_le] at this
    nlinarith [sq_nonneg x, hx0, hx1]
  nlinarith [sq_nonneg x, hx0, hx1]

private lemma inv_cpow_one_add_mul_I (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    ((n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I))⁻¹ =
      ((n : ℂ)⁻¹) * Complex.exp (((-t : ℝ) : ℂ) * (Real.log (n : ℝ) : ℂ) * Complex.I) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hnc0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [Complex.cpow_def_of_ne_zero hnc0, ← Complex.exp_neg]
  have hlog : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log hn_pos.le]
  rw [hlog]
  have hsplit : -((Real.log (n : ℝ) : ℂ) * ((1 : ℂ) + (t : ℂ) * Complex.I)) =
      (-(Real.log (n : ℝ) : ℂ)) + (((-t : ℝ) : ℂ) * (Real.log (n : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [hsplit, Complex.exp_add]
  have hexp_neg : Complex.exp (-(Real.log (n : ℝ) : ℂ)) = (n : ℂ)⁻¹ := by
    rw [Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hn_pos, Complex.ofReal_natCast]
  rw [hexp_neg]

private lemma div_cpow_one_add_mul_I (z : ℂ) (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    z / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I) =
      (z / (n : ℂ)) * Complex.exp (((-t : ℝ) : ℂ) * (Real.log (n : ℝ) : ℂ) * Complex.I) := by
  rw [div_eq_mul_inv, inv_cpow_one_add_mul_I n hn t, div_eq_mul_inv, ← mul_assoc]

private lemma sum_inv_sq_le_two_div (a b : ℕ) (ha : 2 ≤ a) :
    ∑ k ∈ Finset.Icc a b, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 / (a : ℝ) := by
  by_cases hab : b < a
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    positivity
  · push_neg at hab
    have hstep : ∀ k ∈ Finset.Icc a b,
        (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) := by
      intro k hk
      have hk_ge : 2 ≤ k := le_trans ha (Finset.mem_Icc.mp hk).1
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
        linarith
      rw [div_sub_div _ _ hk1_pos.ne' hk_pos.ne']
      rw [div_le_div_iff₀ (sq_pos_of_pos hk_pos) (mul_pos hk1_pos hk_pos)]
      nlinarith
    have hsum1 := Finset.sum_le_sum hstep
    have htele : ∑ k ∈ Finset.Icc a b, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) =
        1 / ((a : ℝ) - 1) - 1 / (b : ℝ) := by
      clear hstep hsum1
      induction b, hab using Nat.le_induction with
      | base =>
        simp
      | succ m hm ih =>
        rw [Finset.sum_Icc_succ_top (by omega), ih]
        push_cast
        ring
    have ha_ge : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
    have h1 : 1 / ((a : ℝ) - 1) ≤ 2 / (a : ℝ) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      linarith
    have h2 : 0 ≤ 1 / (b : ℝ) := by positivity
    linarith

private lemma countPrimesIn_eq_nat_card (P Q : ℝ) (n : ℕ) :
    countPrimesIn P Q n =
      (n.primeFactors.filter (fun q : ℕ => P ≤ (q : ℝ) ∧ (q : ℝ) ≤ Q)).card := by
  classical
  unfold countPrimesIn
  have h :
      (Finset.filter (fun p : ℝ => P ≤ p ∧ p ≤ Q)
        (do let a ← n.primeFactors; pure (a : ℝ))) =
      (n.primeFactors.filter (fun q : ℕ => P ≤ (q : ℝ) ∧ (q : ℝ) ≤ Q)).image
        (Nat.cast : ℕ → ℝ) := by
    ext x
    rw [Finset.mem_filter, Finset.mem_image]
    have hmem : (x ∈ (do let a ← n.primeFactors; pure (a : ℝ))) ↔
        ∃ a ∈ n.primeFactors, (a : ℝ) = x := by
      simp [Bind.bind, Pure.pure]
    rw [hmem]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hx⟩
      exact ⟨a, Finset.mem_filter.mpr ⟨ha, hx⟩, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, (Finset.mem_filter.mp ha).1, rfl⟩, (Finset.mem_filter.mp ha).2⟩
  rw [h, Finset.card_image_of_injective _ Nat.cast_injective]

private lemma countPrimesIn_div_prime_add_one {P Q : ℝ} {n p : ℕ}
    (hp : p.Prime) (hpn : p ∣ n) (hn : n ≠ 0) (_hpP : P ≤ (p : ℝ)) (_hpQ : (p : ℝ) ≤ Q) :
    countPrimesIn P Q n ≤ countPrimesIn P Q (n / p) + 1 := by
  classical
  rw [countPrimesIn_eq_nat_card, countPrimesIn_eq_nat_card]
  have hmul : (n / p) * p = n := Nat.div_mul_cancel hpn
  have hnp0 : n / p ≠ 0 := by
    intro h
    rw [h, zero_mul] at hmul
    exact hn hmul.symm
  have hsub : n.primeFactors.filter (fun q : ℕ => P ≤ (q : ℝ) ∧ (q : ℝ) ≤ Q) ⊆
      insert p ((n / p).primeFactors.filter (fun q : ℕ => P ≤ (q : ℝ) ∧ (q : ℝ) ≤ Q)) := by
    intro q hq
    rw [Finset.mem_filter] at hq
    rw [Finset.mem_insert, Finset.mem_filter]
    by_cases hqp : q = p
    · exact Or.inl hqp
    · right
      refine ⟨?_, hq.2⟩
      have hqP : q.Prime := Nat.prime_of_mem_primeFactors hq.1
      have hqn : q ∣ n := Nat.dvd_of_mem_primeFactors hq.1
      rw [← hmul] at hqn
      rcases hqP.dvd_mul.mp hqn with h1 | h2
      · exact Nat.mem_primeFactors.mpr ⟨hqP, h1, hnp0⟩
      · have hqeq : q = p := (Nat.dvd_prime hp).mp h2 |>.resolve_left hqP.ne_one
        exact absurd hqeq hqp
  calc (n.primeFactors.filter (fun q : ℕ => P ≤ (q : ℝ) ∧ (q : ℝ) ≤ Q)).card
      ≤ (insert p ((n / p).primeFactors.filter (fun q : ℕ => P ≤ (q : ℝ) ∧ (q : ℝ) ≤ Q))).card :=
        Finset.card_le_card hsub
    _ ≤ ((n / p).primeFactors.filter (fun q : ℕ => P ≤ (q : ℝ) ∧ (q : ℝ) ≤ Q)).card + 1 :=
        Finset.card_insert_le _ _

private lemma countPrimesIn_div_prime_eq_sub_one {P Q : ℝ} {n p : ℕ}
    (hp : p.Prime) (hpn : p ∣ n) (hn : n ≠ 0) (hpP : P ≤ (p : ℝ)) (hpQ : (p : ℝ) ≤ Q)
    (hnd : ¬ p ∣ (n / p)) :
    countPrimesIn P Q (n / p) + 1 = countPrimesIn P Q n := by
  classical
  rw [countPrimesIn_eq_nat_card, countPrimesIn_eq_nat_card]
  have hmul : (n / p) * p = n := Nat.div_mul_cancel hpn
  have hnp0 : n / p ≠ 0 := by
    intro h
    rw [h, zero_mul] at hmul
    exact hn hmul.symm
  have hnotmem : p ∉ (n / p).primeFactors.filter (fun q : ℕ => P ≤ (q : ℝ) ∧ (q : ℝ) ≤ Q) := by
    intro h
    exact hnd (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h).1)
  have heq : n.primeFactors.filter (fun q : ℕ => P ≤ (q : ℝ) ∧ (q : ℝ) ≤ Q) =
      insert p ((n / p).primeFactors.filter (fun q : ℕ => P ≤ (q : ℝ) ∧ (q : ℝ) ≤ Q)) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hq, hqPQ⟩
      by_cases hqp : q = p
      · exact Or.inl hqp
      · right
        refine ⟨?_, hqPQ⟩
        have hqP : q.Prime := Nat.prime_of_mem_primeFactors hq
        have hqn : q ∣ n := Nat.dvd_of_mem_primeFactors hq
        rw [← hmul] at hqn
        rcases hqP.dvd_mul.mp hqn with h1 | h2
        · exact Nat.mem_primeFactors.mpr ⟨hqP, h1, hnp0⟩
        · exact absurd ((Nat.dvd_prime hp).mp h2 |>.resolve_left hqP.ne_one) hqp
    · rintro (rfl | ⟨hq, hqPQ⟩)
      · exact ⟨Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩, hpP, hpQ⟩
      · have hqP : q.Prime := Nat.prime_of_mem_primeFactors hq
        have hqnp : q ∣ n / p := Nat.dvd_of_mem_primeFactors hq
        exact ⟨Nat.mem_primeFactors.mpr ⟨hqP, dvd_trans hqnp (Nat.div_dvd_of_dvd hpn), hn⟩, hqPQ⟩
  rw [heq, Finset.card_insert_of_not_mem hnotmem]

private lemma card_Icc_real_bound (A B : ℝ) (hA : 0 ≤ A) (hAB : A ≤ B) :
    ((Finset.Icc ⌊A⌋₊ ⌊B⌋₊).card : ℝ) ≤ B - A + 2 := by
  have hcard : (Finset.Icc ⌊A⌋₊ ⌊B⌋₊).card = ⌊B⌋₊ + 1 - ⌊A⌋₊ := Nat.card_Icc _ _
  have hle : ⌊A⌋₊ ≤ ⌊B⌋₊ := Nat.floor_mono hAB
  rw [hcard, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  have h1 : (⌊B⌋₊ : ℝ) ≤ B := Nat.floor_le (le_trans hA hAB)
  have h2 : A - 1 < (⌊A⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one A
    linarith
  linarith

/-- **Pointwise Ramaré–Buchstab decomposition L² error bound**:
for `1 ≤ H`, `2 ≤ P ≤ Q`, `4 * Q ≤ X`, `1 ≤ T`, `1 ≤ X`, the L² norm on `[-T, T]`
of the difference between the Dirichlet polynomial on `[X, 2X]` and the Ramaré sum
`∑_{v ∈ I} Q_{v,H} R_{v,H}` is bounded by
`C * ((T + X) / X) * (mrNoIntervalPrimeSum a P Q X + 1 / H + 1 / P + Q / X)`. -/
theorem ramare_error_l2_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ (H P Q X T : ℝ) (a b c : ℕ → ℂ),
        1 ≤ H → 2 ≤ P → P ≤ Q → 4 * Q ≤ X → 1 ≤ T → 1 ≤ X →
        (∀ n, ‖a n‖ ≤ 1) → (∀ n, ‖b n‖ ≤ 1) → (∀ n, ‖c n‖ ≤ 1) →
        (∀ (m p : ℕ), p.Prime → P ≤ (p : ℝ) → (p : ℝ) ≤ Q → ¬ p ∣ m →
          a (m * p) = b m * c p) →
        (∫ t in (-T)..T,
            ‖(∑ n ∈ Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊,
                a n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)) -
              ∑ v ∈ mrI H P Q,
                mrQPoly c P Q (v : ℝ) H ((1 : ℂ) + (t : ℂ) * Complex.I) *
                  mrRPoly b P Q (v : ℝ) H X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) ≤
          C * ((T + X) / X) * (mrNoIntervalPrimeSum a P Q X + 1 / H + 1 / P + Q / X) := by
  classical
  obtain ⟨C_MV, hCMV_pos, hMV⟩ := dirichlet_mean_value
  refine ⟨1568 * C_MV, by positivity, ?_⟩
  intro H P Q X T a b c hH1 hP2 hPQ h4QX hT1 hX1 ha hb hc hfac
  have hH_pos : 0 < H := by linarith
  have hP_pos : 0 < P := by linarith
  have hQ_pos : 0 < Q := by linarith
  have hX_ge8 : 8 ≤ X := by linarith
  have hX_pos : 0 < X := by linarith
  have hlogP_pos : 0 < Real.log P := Real.log_pos (by linarith)
  have hlogQ_pos : 0 < Real.log Q := Real.log_pos (by linarith)
  have hexp_invH_le : Real.exp (1 / H) ≤ 3 := by
    have h1 : 1 / H ≤ 1 := by rw [div_le_one hH_pos]; exact hH1
    calc Real.exp (1 / H) ≤ Real.exp 1 := Real.exp_le_exp.mpr h1
      _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
  -- Define upper cutoff N for all products p * m and n ∈ [X, 2X]
  set N : ℕ := ⌊6 * X⌋₊ + 1 with hN_def
  have hN_ge1 : 1 ≤ N := by omega
  have hN_le : (N : ℝ) ≤ 7 * X := by
    rw [hN_def, Nat.cast_add, Nat.cast_one]
    have h1 : (⌊6 * X⌋₊ : ℝ) ≤ 6 * X := Nat.floor_le (by positivity)
    linarith
  -- For any prime p ∈ [P, Q], let vp p = ⌊H * log p⌋₊
  let vp : ℕ → ℕ := fun p => ⌊H * Real.log (p : ℝ)⌋₊
  -- Define the coefficient g(n) of n^{-(1+it)} in ∑_{v ∈ mrI H P Q} Q_v R_v
  let g : ℕ → ℂ := fun n =>
    ∑ p ∈ n.primeFactors.filter (fun p : ℕ =>
      P ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q ∧
        n / p ∈ Finset.Icc ⌊X * Real.exp (-((vp p : ℝ) / H))⌋₊
                           ⌊2 * X * Real.exp (-((vp p : ℝ) / H))⌋₊),
      c p * b (n / p) / ((countPrimesIn P Q (n / p) : ℂ) + 1)
  let d : ℕ → ℂ := fun n =>
    (if n ∈ Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊ then a n else 0) - g n
  -- Key property of vp p for P ≤ p ≤ Q
  have hvp_mem : ∀ p : ℕ, P ≤ (p : ℝ) → (p : ℝ) ≤ Q → vp p ∈ mrI H P Q := by
    intro p hpP hpQ
    simp only [mrI, Finset.mem_Icc, vp]
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    exact ⟨Nat.floor_mono (mul_le_mul_of_nonneg_left (Real.log_le_log hP_pos hpP) hH_pos.le),
           Nat.floor_mono (mul_le_mul_of_nonneg_left (Real.log_le_log hp_pos hpQ) hH_pos.le)⟩
  have hvp_bounds : ∀ p : ℕ, P ≤ (p : ℝ) →
      Real.exp ((vp p : ℝ) / H) ≤ (p : ℝ) ∧ (p : ℝ) < Real.exp (((vp p : ℝ) + 1) / H) := by
    intro p hpP
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hlogp_nonneg : 0 ≤ H * Real.log (p : ℝ) :=
      mul_nonneg hH_pos.le (Real.log_nonneg (by linarith))
    have h1 : (vp p : ℝ) ≤ H * Real.log (p : ℝ) := Nat.floor_le hlogp_nonneg
    have h2 : H * Real.log (p : ℝ) < (vp p : ℝ) + 1 := Nat.lt_floor_add_one _
    constructor
    · rw [← Real.exp_log hp_pos]
      exact Real.exp_le_exp.mpr ((div_le_iff₀ hH_pos).mpr (by linarith))
    · rw [← Real.exp_log hp_pos]
      exact Real.exp_lt_exp.mpr ((lt_div_iff₀ hH_pos).mpr (by linarith))
  have hvp_uniq : ∀ (p v : ℕ), 0 < (p : ℝ) →
      Real.exp ((v : ℝ) / H) ≤ (p : ℝ) → (p : ℝ) < Real.exp (((v : ℝ) + 1) / H) →
      v = vp p := by
    intro p v hp_pos hlo hhi
    have h1 : (v : ℝ) / H ≤ Real.log (p : ℝ) := by
      rw [← Real.log_exp ((v : ℝ) / H)]
      exact Real.log_le_log (Real.exp_pos _) hlo
    have h2 : Real.log (p : ℝ) < ((v : ℝ) + 1) / H := by
      rw [← Real.log_exp (((v : ℝ) + 1) / H)]
      exact Real.log_lt_log hp_pos hhi
    have h3 : (v : ℝ) ≤ H * Real.log (p : ℝ) := by
      have := (div_le_iff₀ hH_pos).mp h1; linarith
    have h4 : H * Real.log (p : ℝ) < (v : ℝ) + 1 := by
      have := (lt_div_iff₀ hH_pos).mp h2; linarith
    symm
    exact (Nat.floor_eq_iff (by positivity)).mpr ⟨h3, h4⟩
  -- Step 1: Identify ∑_{v ∈ mrI H P Q} Q_v(1+it) R_v(1+it) = ∑_{n=1}^N g(n) / n^{1+it}
  have hQR_eq : ∀ t : ℝ,
      ∑ v ∈ mrI H P Q,
        mrQPoly c P Q (v : ℝ) H ((1 : ℂ) + (t : ℂ) * Complex.I) *
          mrRPoly b P Q (v : ℝ) H X ((1 : ℂ) + (t : ℂ) * Complex.I) =
      ∑ n ∈ Finset.Icc 1 N, g n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I) := by
    intro t
    set s : ℂ := (1 : ℂ) + (t : ℂ) * Complex.I
    -- Expand each Q_v * R_v as a double sum over (p, m)
    have h1 :
        ∑ v ∈ mrI H P Q, mrQPoly c P Q (v : ℝ) H s * mrRPoly b P Q (v : ℝ) H X s =
        ∑ p ∈ (Finset.Icc 2 ⌊Q⌋₊).filter (fun p => Nat.Prime p ∧ P ≤ (p : ℝ)),
          ∑ m ∈ Finset.Icc ⌊X * Real.exp (-((vp p : ℝ) / H))⌋₊
                           ⌊2 * X * Real.exp (-((vp p : ℝ) / H))⌋₊,
            (c p * b m / ((countPrimesIn P Q m : ℂ) + 1)) / ((p * m : ℕ) : ℂ) ^ s := by
      -- First expand mrQPoly * mrRPoly inside ∑_v
      have hinner : ∀ v ∈ mrI H P Q,
          mrQPoly c P Q (v : ℝ) H s * mrRPoly b P Q (v : ℝ) H X s =
          ∑ p ∈ (Finset.Icc 2 ⌊Q⌋₊).filter (fun p => Nat.Prime p ∧ P ≤ (p : ℝ) ∧
              Real.exp ((v : ℝ) / H) ≤ (p : ℝ) ∧ (p : ℝ) < Real.exp (((v : ℝ) + 1) / H)),
            ∑ m ∈ Finset.Icc ⌊X * Real.exp (-((v : ℝ) / H))⌋₊
                             ⌊2 * X * Real.exp (-((v : ℝ) / H))⌋₊,
              (c p * b m / ((countPrimesIn P Q m : ℂ) + 1)) / ((p * m : ℕ) : ℂ) ^ s := by
        intro v _
        unfold mrQPoly mrRPoly
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hp_pos : (0 : ℝ) < (p : ℝ) := by
          have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
          positivity
        have hm_ge1 : 1 ≤ m := by
          have hvle : (v : ℝ) / H ≤ Real.log Q := by
            have := (Finset.mem_filter.mp hp).2.2.2.1
            have hpQ : (p : ℝ) ≤ Q := by
              have hle : p ≤ ⌊Q⌋₊ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
              exact (Nat.cast_le.mpr hle).trans (Nat.floor_le hQ_pos.le)
            rw [← Real.log_exp ((v : ℝ) / H)]
            exact Real.log_le_log (Real.exp_pos _) (le_trans this hpQ)
          have hexp_ge : 4 ≤ X * Real.exp (-((v : ℝ) / H)) := by
            rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
            have hleQ : Real.exp ((v : ℝ) / H) ≤ Q := by
              rw [← Real.exp_log hQ_pos]
              exact Real.exp_le_exp.mpr hvle
            linarith
          have hfl : 4 ≤ ⌊X * Real.exp (-((v : ℝ) / H))⌋₊ :=
            Nat.le_floor (by exact_mod_cast hexp_ge)
          exact le_trans (by omega : 1 ≤ 4) (le_trans hfl (Finset.mem_Icc.mp hm).1)
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
        have hcpow : ((p * m : ℕ) : ℂ) ^ s = (p : ℂ) ^ s * (m : ℂ) ^ s := by
          rw [Nat.cast_mul, ← Complex.ofReal_natCast p, ← Complex.ofReal_natCast m]
          exact Complex.mul_cpow_ofReal_nonneg hp_pos.le hm_pos.le s
        rw [hcpow]
        ring
      rw [Finset.sum_congr rfl hinner]
      -- Swap ∑_v and ∑_p using uniqueness v = vp p
      have hswap :
          ∑ v ∈ mrI H P Q,
            ∑ p ∈ (Finset.Icc 2 ⌊Q⌋₊).filter (fun p => Nat.Prime p ∧ P ≤ (p : ℝ) ∧
                Real.exp ((v : ℝ) / H) ≤ (p : ℝ) ∧ (p : ℝ) < Real.exp (((v : ℝ) + 1) / H)),
              ∑ m ∈ Finset.Icc ⌊X * Real.exp (-((v : ℝ) / H))⌋₊
                               ⌊2 * X * Real.exp (-((v : ℝ) / H))⌋₊,
                (c p * b m / ((countPrimesIn P Q m : ℂ) + 1)) / ((p * m : ℕ) : ℂ) ^ s =
          ∑ v ∈ mrI H P Q,
            ∑ p ∈ (Finset.Icc 2 ⌊Q⌋₊).filter (fun p => Nat.Prime p ∧ P ≤ (p : ℝ)),
              if v = vp p then
                ∑ m ∈ Finset.Icc ⌊X * Real.exp (-((vp p : ℝ) / H))⌋₊
                                 ⌊2 * X * Real.exp (-((vp p : ℝ) / H))⌋₊,
                  (c p * b m / ((countPrimesIn P Q m : ℂ) + 1)) / ((p * m : ℕ) : ℂ) ^ s
              else 0 := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun p hp => by
          have hv := (Finset.mem_filter.mp hp).2
          subst hv; rfl)
        ext p
        simp only [Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨h2p, hpQ⟩, hpPr, hpP, hlo, hhi⟩
          have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
          exact ⟨⟨⟨h2p, hpQ⟩, hpPr, hpP⟩, hvp_uniq p v hp_pos hlo hhi⟩
        · rintro ⟨⟨⟨h2p, hpQ⟩, hpPr, hpP⟩, rfl⟩
          exact ⟨⟨h2p, hpQ⟩, hpPr, hpP, (hvp_bounds p hpP).1, (hvp_bounds p hpP).2⟩
      rw [hswap, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpP : P ≤ (p : ℝ) := (Finset.mem_filter.mp hp).2.2
      have hpQ : (p : ℝ) ≤ Q :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2).trans
          (Nat.floor_le hQ_pos.le)
      rw [Finset.sum_ite_eq' (mrI H P Q) (vp p), if_pos (hvp_mem p hpP hpQ)]
    rw [h1]
    -- Now regroup by n = p * m ∈ Finset.Icc 1 N
    let Pset := (Finset.Icc 2 ⌊Q⌋₊).filter (fun p => Nat.Prime p ∧ P ≤ (p : ℝ))
    let Mset : ℕ → Finset ℕ := fun p =>
      Finset.Icc ⌊X * Real.exp (-((vp p : ℝ) / H))⌋₊ ⌊2 * X * Real.exp (-((vp p : ℝ) / H))⌋₊
    change ∑ p ∈ Pset, ∑ m ∈ Mset p,
        (c p * b m / ((countPrimesIn P Q m : ℂ) + 1)) / ((p * m : ℕ) : ℂ) ^ s =
      ∑ n ∈ Finset.Icc 1 N, g n / (n : ℂ) ^ s
    have hpm_mem : ∀ p ∈ Pset, ∀ m ∈ Mset p, p * m ∈ Finset.Icc 1 N := by
      intro p hp m hm
      have hp_mem := Finset.mem_filter.mp hp
      have hpP : P ≤ (p : ℝ) := hp_mem.2.2
      have hpQ : (p : ℝ) ≤ Q :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp hp_mem.1).2).trans (Nat.floor_le hQ_pos.le)
      have hv_le : Real.exp ((vp p : ℝ) / H) ≤ Q := le_trans (hvp_bounds p hpP).1 hpQ
      have hm_ge1 : 1 ≤ m := by
        have h4 : 4 ≤ X * Real.exp (-((vp p : ℝ) / H)) := by
          rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
          linarith
        have hfl : 4 ≤ ⌊X * Real.exp (-((vp p : ℝ) / H))⌋₊ :=
          Nat.le_floor (by exact_mod_cast h4)
        exact le_trans (by omega : 1 ≤ 4) (le_trans hfl (Finset.mem_Icc.mp hm).1)
      have hp2 : 2 ≤ p := (Finset.mem_Icc.mp hp_mem.1).1
      have hpm_ge1 : 1 ≤ p * m := Nat.mul_pos (by omega) (by omega)
      have hpm_le : (p * m : ℝ) ≤ 6 * X := by
        have hp_lt : (p : ℝ) < Real.exp ((vp p : ℝ) / H) * Real.exp (1 / H) := by
          have := (hvp_bounds p hpP).2
          rw [add_div, Real.exp_add] at this
          exact this
        have hm_le : (m : ℝ) ≤ 2 * X * Real.exp (-((vp p : ℝ) / H)) :=
          (Nat.cast_le.mpr (Finset.mem_Icc.mp hm).2).trans (Nat.floor_le (by positivity))
        have hprod : (p : ℝ) * (m : ℝ) ≤
            (Real.exp ((vp p : ℝ) / H) * Real.exp (1 / H)) *
              (2 * X * Real.exp (-((vp p : ℝ) / H))) :=
          mul_le_mul hp_lt.le hm_le (by positivity) (by positivity)
        have hcancel : (Real.exp ((vp p : ℝ) / H) * Real.exp (1 / H)) *
            (2 * X * Real.exp (-((vp p : ℝ) / H))) = 2 * X * Real.exp (1 / H) := by
          have : Real.exp ((vp p : ℝ) / H) * Real.exp (-((vp p : ℝ) / H)) = 1 := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          linear_combination 2 * X * Real.exp (1 / H) * this
        rw [hcancel] at hprod
        have : (p * m : ℝ) = (p : ℝ) * (m : ℝ) := by push_cast; rfl
        rw [this]
        nlinarith [hexp_invH_le]
      have hpm_leN : p * m ≤ N := by
        have hfl : p * m ≤ ⌊6 * X⌋₊ := Nat.le_floor (by exact_mod_cast hpm_le)
        omega
      exact Finset.mem_Icc.mpr ⟨hpm_ge1, hpm_leN⟩
    -- Rewrite LHS by fiber over n = p * m ∈ Icc 1 N
    calc ∑ p ∈ Pset, ∑ m ∈ Mset p,
          (c p * b m / ((countPrimesIn P Q m : ℂ) + 1)) / ((p * m : ℕ) : ℂ) ^ s
        = ∑ p ∈ Pset, ∑ m ∈ Mset p, ∑ n ∈ Finset.Icc 1 N,
            if p * m = n then
              (c p * b m / ((countPrimesIn P Q m : ℂ) + 1)) / (n : ℂ) ^ s
            else 0 := by
          refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun m hm => ?_
          rw [Finset.sum_ite_eq (Finset.Icc 1 N) (p * m), if_pos (hpm_mem p hp m hm)]
      _ = ∑ n ∈ Finset.Icc 1 N, ∑ p ∈ Pset, ∑ m ∈ Mset p,
            if p * m = n then
              (c p * b m / ((countPrimesIn P Q m : ℂ) + 1)) / (n : ℂ) ^ s
            else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
      _ = ∑ n ∈ Finset.Icc 1 N, g n / (n : ℂ) ^ s := by
          refine Finset.sum_congr rfl fun n hn => ?_
          have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
          have hinner_n : ∀ p ∈ Pset,
              (∑ m ∈ Mset p, if p * m = n then
                  (c p * b m / ((countPrimesIn P Q m : ℂ) + 1)) / (n : ℂ) ^ s
                else 0) =
              if p ∣ n ∧ n / p ∈ Mset p then
                (c p * b (n / p) / ((countPrimesIn P Q (n / p) : ℂ) + 1)) / (n : ℂ) ^ s
              else 0 := by
            intro p hp
            have hp0 : p ≠ 0 := by
              have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1; omega
            split_ifs with hcond
            · rcases hcond with ⟨hpn, hmem⟩
              rw [Finset.sum_eq_single (n / p)]
              · rw [if_pos (Nat.mul_div_cancel' hpn)]
              · intro m _ hne
                rw [if_neg]
                intro heq
                apply hne
                have := congrArg (· / p) heq
                simpa [Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero hp0)] using this
              · intro hnot; exact absurd hmem hnot
            · refine Finset.sum_eq_zero fun m hm => ?_
              rw [if_neg]
              intro heq
              apply hcond
              have hpn : p ∣ n := ⟨m, heq.symm⟩
              have hm_eq : m = n / p := by
                have := congrArg (· / p) heq
                simpa [Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero hp0)] using this
              exact ⟨hpn, hm_eq ▸ hm⟩
          rw [Finset.sum_congr rfl hinner_n, ← Finset.sum_filter]
          rw [Finset.sum_div]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext p
          simp only [Finset.mem_filter, Finset.mem_Icc, Pset, Mset]
          constructor
          · rintro ⟨⟨⟨_, hpQ⟩, hpPr, hpP⟩, hpn, hm⟩
            have hpQ' : (p : ℝ) ≤ Q :=
              (Nat.cast_le.mpr hpQ).trans (Nat.floor_le hQ_pos.le)
            exact ⟨Nat.mem_primeFactors.mpr ⟨hpPr, hpn, hn0⟩, hpP, hpQ', hm⟩
          · rintro ⟨hpf, hpP, hpQ, hm⟩
            have hpPr : p.Prime := Nat.prime_of_mem_primeFactors hpf
            have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hpf
            have hpQ' : p ≤ ⌊Q⌋₊ := Nat.le_floor hpQ
            exact ⟨⟨⟨hpPr.two_le, hpQ'⟩, hpPr, hpP⟩, hpn, hm⟩
  -- Step 2: Identify the difference with mrDirPoly (fun n => d n / n) N (-t)
  have hdiff_eq : ∀ t : ℝ,
      (∑ n ∈ Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊, a n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)) -
        ∑ v ∈ mrI H P Q,
          mrQPoly c P Q (v : ℝ) H ((1 : ℂ) + (t : ℂ) * Complex.I) *
            mrRPoly b P Q (v : ℝ) H X ((1 : ℂ) + (t : ℂ) * Complex.I) =
      mrDirPoly (fun n => d n / (n : ℂ)) N (-t) := by
    intro t
    rw [hQR_eq t]
    have hsub : Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊ ⊆ Finset.Icc 1 N := by
      intro n hn
      simp only [Finset.mem_Icc] at hn ⊢
      have h1 : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by exact_mod_cast hX1)
      have h2 : ⌊2 * X⌋₊ ≤ ⌊6 * X⌋₊ := Nat.floor_mono (by linarith)
      omega
    have hF_eq :
        ∑ n ∈ Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊, a n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I) =
        ∑ n ∈ Finset.Icc 1 N,
          (if n ∈ Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊ then a n else 0) /
            (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I) := by
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun n hn => by rw [if_pos hn]
      · intro n _ hnot; rw [if_neg hnot, zero_div]
    rw [hF_eq, ← Finset.sum_sub_distrib]
    unfold mrDirPoly
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    rw [← sub_div]
    exact div_cpow_one_add_mul_I (d n) n hn1 t
  -- Step 3: Apply dirichlet_mean_value after t ↦ -t
  have hMV_app :
      (∫ t in (-T)..T,
          ‖(∑ n ∈ Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊,
              a n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)) -
            ∑ v ∈ mrI H P Q,
              mrQPoly c P Q (v : ℝ) H ((1 : ℂ) + (t : ℂ) * Complex.I) *
                mrRPoly b P Q (v : ℝ) H X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) ≤
        C_MV * (T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖d n‖ ^ 2 / (n : ℝ) ^ 2 := by
    have heq_int :
        (∫ t in (-T)..T,
            ‖(∑ n ∈ Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊,
                a n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)) -
              ∑ v ∈ mrI H P Q,
                mrQPoly c P Q (v : ℝ) H ((1 : ℂ) + (t : ℂ) * Complex.I) *
                  mrRPoly b P Q (v : ℝ) H X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) =
        ∫ t in (-T)..T, ‖mrDirPoly (fun n => d n / (n : ℂ)) N t‖ ^ 2 := by
      have h1 :
          (∫ t in (-T)..T,
              ‖(∑ n ∈ Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊,
                  a n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)) -
                ∑ v ∈ mrI H P Q,
                  mrQPoly c P Q (v : ℝ) H ((1 : ℂ) + (t : ℂ) * Complex.I) *
                    mrRPoly b P Q (v : ℝ) H X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) =
          ∫ t in (-T)..T, ‖mrDirPoly (fun n => d n / (n : ℂ)) N (-t)‖ ^ 2 := by
        refine intervalIntegral.integral_congr fun t _ => ?_
        rw [hdiff_eq t]
      rw [h1, intervalIntegral.integral_comp_neg (fun u => ‖mrDirPoly (fun n => d n / (n : ℂ)) N u‖ ^ 2)]
      simp
    rw [heq_int]
    have hmv := hMV (fun n => d n / (n : ℂ)) N T hN_ge1 hT1
    have hnorm : ∑ n ∈ Finset.Icc 1 N, ‖d n / (n : ℂ)‖ ^ 2 =
        ∑ n ∈ Finset.Icc 1 N, ‖d n‖ ^ 2 / (n : ℝ) ^ 2 := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [norm_div, Complex.norm_natCast, div_pow]
    rwa [hnorm] at hmv
  -- Step 4: Pointwise coefficient bounds on g(n) and d(n)
  have hg_norm : ∀ n ∈ Finset.Icc 1 N, ‖g n‖ ≤ 1 := by
    intro n hn
    have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
    let S_n := n.primeFactors.filter (fun p : ℕ => P ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q)
    let T_n := n.primeFactors.filter (fun p : ℕ =>
      P ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q ∧
        n / p ∈ Finset.Icc ⌊X * Real.exp (-((vp p : ℝ) / H))⌋₊
                           ⌊2 * X * Real.exp (-((vp p : ℝ) / H))⌋₊)
    have hsub_n : T_n ⊆ S_n := by
      intro p hp
      simp only [T_n, S_n, Finset.mem_filter] at hp ⊢
      exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
    by_cases hcard0 : S_n.card = 0
    · have hT0 : T_n = ∅ := by
        rw [Finset.card_eq_zero] at hcard0
        exact Finset.subset_empty.mp (hcard0 ▸ hsub_n)
      change ‖∑ p ∈ T_n, c p * b (n / p) / ((countPrimesIn P Q (n / p) : ℂ) + 1)‖ ≤ 1
      rw [hT0, Finset.sum_empty, norm_zero]
      norm_num
    · have hcard_pos : (0 : ℝ) < (S_n.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hcard0
      change ‖∑ p ∈ T_n, c p * b (n / p) / ((countPrimesIn P Q (n / p) : ℂ) + 1)‖ ≤ 1
      calc ‖∑ p ∈ T_n, c p * b (n / p) / ((countPrimesIn P Q (n / p) : ℂ) + 1)‖
          ≤ ∑ p ∈ T_n, ‖c p * b (n / p) / ((countPrimesIn P Q (n / p) : ℂ) + 1)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _p ∈ T_n, (1 : ℝ) / (S_n.card : ℝ) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hp' := Finset.mem_filter.mp hp
            have hpPr : p.Prime := Nat.prime_of_mem_primeFactors hp'.1
            have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp'.1
            have hnum : ‖c p * b (n / p)‖ ≤ 1 := by
              rw [norm_mul]
              exact mul_le_one₀ (hc p) (norm_nonneg _) (hb _)
            have hden_eq : ‖(countPrimesIn P Q (n / p) : ℂ) + 1‖ =
                (countPrimesIn P Q (n / p) : ℝ) + 1 := by
              rw [← Nat.cast_one, ← Nat.cast_add, Complex.norm_natCast, Nat.cast_add, Nat.cast_one]
            have hden_ge : (S_n.card : ℝ) ≤ (countPrimesIn P Q (n / p) : ℝ) + 1 := by
              have h1 := countPrimesIn_div_prime_add_one hpPr hpn hn0 hp'.2.1 hp'.2.2.1
              rw [countPrimesIn_eq_nat_card] at h1
              exact_mod_cast h1
            rw [norm_div, hden_eq]
            calc ‖c p * b (n / p)‖ / ((countPrimesIn P Q (n / p) : ℝ) + 1)
                ≤ 1 / ((countPrimesIn P Q (n / p) : ℝ) + 1) :=
                  div_le_div_of_nonneg_right hnum (by positivity)
              _ ≤ 1 / (S_n.card : ℝ) :=
                  one_div_le_one_div_of_le hcard_pos hden_ge
        _ = (T_n.card : ℝ) / (S_n.card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
        _ ≤ (S_n.card : ℝ) / (S_n.card : ℝ) := by
            gcongr
        _ = 1 := div_self hcard_pos.ne'
  have hd_norm : ∀ n ∈ Finset.Icc 1 N, ‖d n‖ ≤ 2 := by
    intro n hn
    have h1 : ‖if n ∈ Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊ then a n else 0‖ ≤ 1 := by
      split_ifs
      · exact ha n
      · simp
    calc ‖d n‖ ≤ ‖if n ∈ Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊ then a n else 0‖ + ‖g n‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add h1 (hg_norm n hn)
      _ = 2 := by norm_num
  -- Lower bound on support of g(n): if g(n) ≠ 0, then X - Q < n
  have hg_zero_lt : ∀ n ∈ Finset.Icc 1 N, (n : ℝ) ≤ X - Q → g n = 0 := by
    intro n _ hle
    refine Finset.sum_eq_zero fun p hp => ?_
    exfalso
    have hp' := Finset.mem_filter.mp hp
    have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp'.1
    have hpP : P ≤ (p : ℝ) := hp'.2.1
    have hpQ : (p : ℝ) ≤ Q := hp'.2.2.1
    have hm_lo : ⌊X * Real.exp (-((vp p : ℝ) / H))⌋₊ ≤ n / p :=
      (Finset.mem_Icc.mp hp'.2.2.2).1
    have hm_gt : X * Real.exp (-((vp p : ℝ) / H)) - 1 < ((n / p : ℕ) : ℝ) := by
      have h1 : X * Real.exp (-((vp p : ℝ) / H)) - 1 < (⌊X * Real.exp (-((vp p : ℝ) / H))⌋₊ : ℝ) := by
        linarith [Nat.lt_floor_add_one (X * Real.exp (-((vp p : ℝ) / H)))]
      exact lt_of_lt_of_le h1 (Nat.cast_le.mpr hm_lo)
    have hp_ge : Real.exp ((vp p : ℝ) / H) ≤ (p : ℝ) := (hvp_bounds p hpP).1
    have hexp_pos : 0 < Real.exp ((vp p : ℝ) / H) := Real.exp_pos _
    have hmul_eq : (p : ℝ) * ((n / p : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' hpn
    have hmul_gt : Real.exp ((vp p : ℝ) / H) * (X * Real.exp (-((vp p : ℝ) / H)) - 1) <
        (p : ℝ) * ((n / p : ℕ) : ℝ) := by
      have hX_sub : 0 < X * Real.exp (-((vp p : ℝ) / H)) - 1 := by
        have hleQ : Real.exp ((vp p : ℝ) / H) ≤ Q := le_trans hp_ge hpQ
        have h4 : 4 ≤ X * Real.exp (-((vp p : ℝ) / H)) := by
          rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ hexp_pos]; linarith
        linarith
      calc Real.exp ((vp p : ℝ) / H) * (X * Real.exp (-((vp p : ℝ) / H)) - 1)
          ≤ (p : ℝ) * (X * Real.exp (-((vp p : ℝ) / H)) - 1) :=
            mul_le_mul_of_nonneg_right hp_ge hX_sub.le
        _ < (p : ℝ) * ((n / p : ℕ) : ℝ) :=
            mul_lt_mul_of_pos_left hm_gt (by linarith)
    have hsimp : Real.exp ((vp p : ℝ) / H) * (X * Real.exp (-((vp p : ℝ) / H)) - 1) =
        X - Real.exp ((vp p : ℝ) / H) := by
      have hcan : Real.exp ((vp p : ℝ) / H) * Real.exp (-((vp p : ℝ) / H)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      linear_combination X * hcan
    rw [hsimp, hmul_eq] at hmul_gt
    linarith [le_trans hp_ge hpQ]
  -- Upper bound on support of g(n): if 2 * X * exp(1/H) < n, then g(n) = 0
  have hg_zero_gt : ∀ n ∈ Finset.Icc 1 N, 2 * X * Real.exp (1 / H) < (n : ℝ) → g n = 0 := by
    intro n _ hgt
    refine Finset.sum_eq_zero fun p hp => ?_
    exfalso
    have hp' := Finset.mem_filter.mp hp
    have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp'.1
    have hpP : P ≤ (p : ℝ) := hp'.2.1
    have hm_hi : n / p ≤ ⌊2 * X * Real.exp (-((vp p : ℝ) / H))⌋₊ :=
      (Finset.mem_Icc.mp hp'.2.2.2).2
    have hm_le : ((n / p : ℕ) : ℝ) ≤ 2 * X * Real.exp (-((vp p : ℝ) / H)) :=
      (Nat.cast_le.mpr hm_hi).trans (Nat.floor_le (by positivity))
    have hp_lt : (p : ℝ) < Real.exp ((vp p : ℝ) / H) * Real.exp (1 / H) := by
      have := (hvp_bounds p hpP).2
      rw [add_div, Real.exp_add] at this
      exact this
    have hmul_eq : (p : ℝ) * ((n / p : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' hpn
    have hprod : (p : ℝ) * ((n / p : ℕ) : ℝ) ≤
        (Real.exp ((vp p : ℝ) / H) * Real.exp (1 / H)) *
          (2 * X * Real.exp (-((vp p : ℝ) / H))) :=
      mul_le_mul hp_lt.le hm_le (by positivity) (by positivity)
    have hcan : Real.exp ((vp p : ℝ) / H) * Real.exp (-((vp p : ℝ) / H)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hsimp : (Real.exp ((vp p : ℝ) / H) * Real.exp (1 / H)) *
        (2 * X * Real.exp (-((vp p : ℝ) / H))) = 2 * X * Real.exp (1 / H) := by
      linear_combination 2 * X * Real.exp (1 / H) * hcan
    rw [hmul_eq, hsimp] at hprod
    linarith
  -- Exact cancellation in the interior for squarefree-in-[P,Q] integers with a prime in [P,Q]
  have hd_zero_interior : ∀ n ∈ Finset.Icc 1 N,
      X * Real.exp (1 / H) + Q ≤ (n : ℝ) → (n : ℝ) ≤ 2 * X - Q →
      ¬ noPrimeFactorIn P Q n →
      (∀ p : ℕ, p.Prime → P ≤ (p : ℝ) → (p : ℝ) ≤ Q → ¬ p ^ 2 ∣ n) →
      d n = 0 := by
    intro n hn hlo hhi hhas hsqf
    have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
    have hn_in_X : n ∈ Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊ := by
      simp only [Finset.mem_Icc]
      have h1 : X ≤ (n : ℝ) := by
        have : 1 ≤ Real.exp (1 / H) := Real.one_le_exp (by positivity)
        nlinarith
      have h2 : (n : ℝ) ≤ 2 * X := by linarith
      exact ⟨le_trans (Nat.floor_le_of_le (by exact_mod_cast h1)) le_rfl, Nat.le_floor h2⟩
    -- Wait: check Nat.floor_le_of_le? Actually Nat.floor_le_iff is simpler:
    -- Let's use the fact that X ≤ n → ⌊X⌋₊ ≤ n directly via Nat.floor_le
    simp only [d, if_pos hn_in_X, sub_eq_zero]
    symm
    let S_n := n.primeFactors.filter (fun p : ℕ => P ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q)
    have hS_ne : S_n.Nonempty := by
      unfold noPrimeFactorIn at hhas
      push_neg at hhas
      obtain ⟨p, hp, hpP, hpQ, hpn⟩ := hhas
      exact ⟨p, Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩, hpP, hpQ⟩⟩
    have hT_eq_S :
        n.primeFactors.filter (fun p : ℕ =>
          P ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q ∧
            n / p ∈ Finset.Icc ⌊X * Real.exp (-((vp p : ℝ) / H))⌋₊
                               ⌊2 * X * Real.exp (-((vp p : ℝ) / H))⌋₊) = S_n := by
      ext p
      simp only [S_n, Finset.mem_filter]
      constructor
      · rintro ⟨hpf, hpP, hpQ, _⟩; exact ⟨hpf, hpP, hpQ⟩
      · rintro ⟨hpf, hpP, hpQ⟩
        refine ⟨hpf, hpP, hpQ, ?_⟩
        have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hpf
        have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
        have hmul_eq : (p : ℝ) * ((n / p : ℕ) : ℝ) = (n : ℝ) := by
          exact_mod_cast Nat.mul_div_cancel' hpn
        have hp_lo := (hvp_bounds p hpP).1
        have hp_hi := (hvp_bounds p hpP).2
        rw [add_div, Real.exp_add] at hp_hi
        simp only [Finset.mem_Icc]
        constructor
        · -- ⌊X * exp(-vp/H)⌋₊ ≤ n / p
          have hge : X * Real.exp (-((vp p : ℝ) / H)) ≤ ((n / p : ℕ) : ℝ) := by
            rw [← mul_le_mul_iff_of_pos_left hp_pos, hmul_eq]
            have hcan : Real.exp ((vp p : ℝ) / H) * Real.exp (-((vp p : ℝ) / H)) = 1 := by
              rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
            have hprod : (p : ℝ) * (X * Real.exp (-((vp p : ℝ) / H))) ≤
                (Real.exp ((vp p : ℝ) / H) * Real.exp (1 / H)) *
                  (X * Real.exp (-((vp p : ℝ) / H))) :=
              mul_le_mul_of_nonneg_right hp_hi.le (by positivity)
            have hsimp : (Real.exp ((vp p : ℝ) / H) * Real.exp (1 / H)) *
                (X * Real.exp (-((vp p : ℝ) / H))) = X * Real.exp (1 / H) := by
              linear_combination X * Real.exp (1 / H) * hcan
            linarith
          exact le_trans (Nat.floor_le_of_le (by exact_mod_cast hge)) le_rfl
        · -- n / p ≤ ⌊2 * X * exp(-vp/H)⌋₊
          have hle : ((n / p : ℕ) : ℝ) ≤ 2 * X * Real.exp (-((vp p : ℝ) / H)) := by
            rw [← mul_le_mul_iff_of_pos_left hp_pos, hmul_eq]
            have hcan : Real.exp ((vp p : ℝ) / H) * Real.exp (-((vp p : ℝ) / H)) = 1 := by
              rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
            have hprod : 2 * X =
                Real.exp ((vp p : ℝ) / H) * (2 * X * Real.exp (-((vp p : ℝ) / H))) := by
              linear_combination -(2 * X) * hcan
            have hstep : Real.exp ((vp p : ℝ) / H) * (2 * X * Real.exp (-((vp p : ℝ) / H))) ≤
                (p : ℝ) * (2 * X * Real.exp (-((vp p : ℝ) / H))) :=
              mul_le_mul_of_nonneg_right hp_lo (by positivity)
            linarith
          exact Nat.le_floor hle
    change ∑ p ∈ n.primeFactors.filter _, _ = a n
    rw [hT_eq_S]
    have hterm : ∀ p ∈ S_n,
        c p * b (n / p) / ((countPrimesIn P Q (n / p) : ℂ) + 1) =
        a n / (S_n.card : ℂ) := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hpPr : p.Prime := Nat.prime_of_mem_primeFactors hp'.1
      have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp'.1
      have hnd : ¬ p ∣ (n / p) := by
        intro hdiv
        apply hsqf p hpPr hp'.2.1 hp'.2.2
        have h1 : p * p ∣ p * (n / p) := mul_dvd_mul_left p hdiv
        rwa [← sq, Nat.mul_div_cancel' hpn] at h1
      have hnum : c p * b (n / p) = a n := by
        rw [mul_comm, ← hfac (n / p) p hpPr hp'.2.1 hp'.2.2 hnd, Nat.div_mul_cancel hpn]
      have hden : (countPrimesIn P Q (n / p) : ℂ) + 1 = (S_n.card : ℂ) := by
        have h1 := countPrimesIn_div_prime_eq_sub_one hpPr hpn hn0 hp'.2.1 hp'.2.2 hnd
        rw [countPrimesIn_eq_nat_card P Q n] at h1
        exact_mod_cast h1
      rw [hnum, hden]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hcard_ne : (S_n.card : ℂ) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.mpr hS_ne).ne'
    field_simp [hcard_ne]
  -- Step 5: Split ∑_{n=1}^N ‖d n‖² / n² into Set1 (no prime in [P,Q]), Set2 (p² ∣ n), Set3 (boundary)
  let Set1 := (Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊).filter (fun n : ℕ => noPrimeFactorIn P Q n)
  let Set2 := (Finset.Icc 1 N).filter (fun n : ℕ =>
    X - Q < (n : ℝ) ∧ ∃ p : ℕ, p.Prime ∧ P ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q ∧ p ^ 2 ∣ n)
  let Set3L := Finset.Icc ⌊X - Q⌋₊ ⌊X * Real.exp (1 / H) + Q⌋₊
  let Set3R := Finset.Icc ⌊2 * X - Q⌋₊ ⌊2 * X * Real.exp (1 / H)⌋₊
  have hsum_split :
      ∑ n ∈ Finset.Icc 1 N, ‖d n‖ ^ 2 / (n : ℝ) ^ 2 ≤
        (∑ n ∈ Set1, ‖d n‖ ^ 2 / (n : ℝ) ^ 2) +
        (∑ n ∈ Set2, ‖d n‖ ^ 2 / (n : ℝ) ^ 2) +
        (∑ n ∈ Set3L, if n ∈ Finset.Icc 1 N ∧ X - Q < (n : ℝ) then ‖d n‖ ^ 2 / (n : ℝ) ^ 2 else 0) +
        (∑ n ∈ Set3R, if n ∈ Finset.Icc 1 N ∧ X - Q < (n : ℝ) then ‖d n‖ ^ 2 / (n : ℝ) ^ 2 else 0) := by
    -- Bound termwise using nonnegativity
    have hnn : ∀ n, 0 ≤ ‖d n‖ ^ 2 / (n : ℝ) ^ 2 := fun _ => by positivity
    calc ∑ n ∈ Finset.Icc 1 N, ‖d n‖ ^ 2 / (n : ℝ) ^ 2
        ≤ ∑ n ∈ Finset.Icc 1 N,
            ((if n ∈ Set1 then ‖d n‖ ^ 2 / (n : ℝ) ^ 2 else 0) +
             (if n ∈ Set2 then ‖d n‖ ^ 2 / (n : ℝ) ^ 2 else 0) +
             (if n ∈ Set3L ∧ X - Q < (n : ℝ) then ‖d n‖ ^ 2 / (n : ℝ) ^ 2 else 0) +
             (if n ∈ Set3R ∧ X - Q < (n : ℝ) then ‖d n‖ ^ 2 / (n : ℝ) ^ 2 else 0)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          by_cases hd0 : d n = 0
          · simp only [hd0, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_div,
              ite_self, add_zero, le_refl]
          · have hgt : X - Q < (n : ℝ) := by
              by_contra hle
              push_neg at hle
              have hg0 := hg_zero_lt n hn hle
              have hnotX : n ∉ Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊ := by
                intro hmem
                have hfl : (⌊X⌋₊ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hmem).1
                have hfl_gt : X - 1 < (⌊X⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one X]
                linarith
              apply hd0
              show (if n ∈ Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊ then a n else 0) - g n = 0
              rw [if_neg hnotX, hg0, sub_zero]
            by_cases h1 : n ∈ Set1
            · rw [if_pos h1]
              have : 0 ≤ (if n ∈ Set2 then ‖d n‖ ^ 2 / (n : ℝ) ^ 2 else 0) := by split_ifs <;> positivity
              have : 0 ≤ (if n ∈ Set3L ∧ X - Q < (n : ℝ) then ‖d n‖ ^ 2 / (n : ℝ) ^ 2 else 0) := by split_ifs <;> positivity
              have : 0 ≤ (if n ∈ Set3R ∧ X - Q < (n : ℝ) then ‖d n‖ ^ 2 / (n : ℝ) ^ 2 else 0) := by split_ifs <;> positivity
              linarith
            · by_cases h2 : n ∈ Set2
              · have hpos2 : (if n ∈ Set2 then ‖d n‖ ^ 2 / (n : ℝ) ^ 2 else 0) = ‖d n‖ ^ 2 / (n : ℝ) ^ 2 :=
                  if_pos h2
                rw [hpos2]
                have : 0 ≤ (if n ∈ Set1 then ‖d n‖ ^ 2 / (n : ℝ) ^ 2 else 0) := by split_ifs <;> positivity
                have : 0 ≤ (if n ∈ Set3L ∧ X - Q < (n : ℝ) then ‖d n‖ ^ 2 / (n : ℝ) ^ 2 else 0) := by split_ifs <;> positivity
                have : 0 ≤ (if n ∈ Set3R ∧ X - Q < (n : ℝ) then ‖d n‖ ^ 2 / (n : ℝ) ^ 2 else 0) := by split_ifs <;> positivity
                linarith
              · -- Must be in Set3L or Set3R!
                have hno_sqf : ∀ p : ℕ, p.Prime → P ≤ (p : ℝ) → (p : ℝ) ≤ Q → ¬ p ^ 2 ∣ n := by
                  intro p hp hpP hpQ hp2
                  exact h2 (Finset.mem_filter.mpr ⟨hn, hgt, p, hp, hpP, hpQ, hp2⟩)
                by_cases hL : (n : ℝ) < X * Real.exp (1 / H) + Q
                · have h3L : n ∈ Set3L := by
                    simp only [Set3L, Finset.mem_Icc]
                    exact ⟨Nat.floor_le_of_le (by exact_mod_cast hgt.le), Nat.le_floor hL.le⟩
                  have hpos3L : (if n ∈ Set3L ∧ X - Q < (n : ℝ) then ‖d n‖ ^ 2 / (n : ℝ) ^ 2 else 0) =
                      ‖d n‖ ^ 2 / (n : ℝ) ^ 2 := if_pos ⟨h3L, hgt⟩
                  rw [hpos3L]
                  have : 0 ≤ (if n ∈ Set1 then ‖d n‖ ^ 2 / (n : ℝ) ^ 2 else 0) := by split_ifs <;> positivity
                  have : 0 ≤ (if n ∈ Set2 then ‖d n‖ ^ 2 / (n : ℝ) ^ 2 else 0) := by split_ifs <;> positivity
                  have : 0 ≤ (if n ∈ Set3R ∧ X - Q < (n : ℝ) then ‖d n‖ ^ 2 / (n : ℝ) ^ 2 else 0) := by split_ifs <;> positivity
                  linarith
                · push_neg at hL
                  by_cases hR : 2 * X - Q < (n : ℝ)
                  · have hle_hi : (n : ℝ) ≤ 2 * X * Real.exp (1 / H) := by
                      by_contra hgt_hi
                      push_neg at hgt_hi
                      have hg0 := hg_zero_gt n hn hgt_hi
                      have hnotX : n ∉ Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊ := by
                        intro hmem
                        have h1 : (n : ℝ) ≤ 2 * X :=
                          (Nat.cast_le.mpr (Finset.mem_Icc.mp hmem).2).trans (Nat.floor_le (by positivity))
                        have h2 : 1 ≤ Real.exp (1 / H) := Real.one_le_exp (by positivity)
                        nlinarith
                      apply hd0
                      show (if n ∈ Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊ then a n else 0) - g n = 0
                      rw [if_neg hnotX, hg0, sub_zero]
                    have h3R : n ∈ Set3R := by
                      simp only [Set3R, Finset.mem_Icc]
                      exact ⟨Nat.floor_le_of_le (by exact_mod_cast hR.le), Nat.le_floor hle_hi⟩
                    have hpos3R : (if n ∈ Set3R ∧ X - Q < (n : ℝ) then ‖d n‖ ^ 2 / (n : ℝ) ^ 2 else 0) =
                        ‖d n‖ ^ 2 / (n : ℝ) ^ 2 := if_pos ⟨h3R, hgt⟩
                    rw [hpos3R]
                    have : 0 ≤ (if n ∈ Set1 then ‖d n‖ ^ 2 / (n : ℝ) ^ 2 else 0) := by split_ifs <;> positivity
                    have : 0 ≤ (if n ∈ Set2 then ‖d n‖ ^ 2 / (n : ℝ) ^ 2 else 0) := by split_ifs <;> positivity
                    have : 0 ≤ (if n ∈ Set3L ∧ X - Q < (n : ℝ) then ‖d n‖ ^ 2 / (n : ℝ) ^ 2 else 0) := by split_ifs <;> positivity
                    linarith
                  · push_neg at hR
                    -- In interior and not in Set2; if noPrimeFactorIn then in Set1!
                    exfalso
                    have hhas : ¬ noPrimeFactorIn P Q n := by
                      intro hno
                      apply h1
                      refine Finset.mem_filter.mpr ⟨?_, hno⟩
                      simp only [Finset.mem_Icc]
                      have h1' : X ≤ (n : ℝ) := by
                        have : 1 ≤ Real.exp (1 / H) := Real.one_le_exp (by positivity)
                        nlinarith
                      exact ⟨Nat.floor_le_of_le (by exact_mod_cast h1'), Nat.le_floor (by linarith)⟩
                    exact hd0 (hd_zero_interior n hn hL hR hhas hno_sqf)
      _ = (∑ n ∈ Finset.Icc 1 N, if n ∈ Set1 then ‖d n‖ ^ 2 / (n : ℝ) ^ 2 else 0) +
          (∑ n ∈ Finset.Icc 1 N, if n ∈ Set2 then ‖d n‖ ^ 2 / (n : ℝ) ^ 2 else 0) +
          (∑ n ∈ Finset.Icc 1 N, if n ∈ Set3L ∧ X - Q < (n : ℝ) then ‖d n‖ ^ 2 / (n : ℝ) ^ 2 else 0) +
          (∑ n ∈ Finset.Icc 1 N, if n ∈ Set3R ∧ X - Q < (n : ℝ) then ‖d n‖ ^ 2 / (n : ℝ) ^ 2 else 0) := by
          simp only [Finset.sum_add_distrib]
      _ ≤ _ := by
          have hsub1 : Set1 ⊆ Finset.Icc 1 N := by
            intro n hn
            have hm := (Finset.mem_filter.mp hn).1
            simp only [Finset.mem_Icc] at hm ⊢
            have h1 : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by exact_mod_cast hX1)
            have h2 : ⌊2 * X⌋₊ ≤ ⌊6 * X⌋₊ := Nat.floor_mono (by linarith)
            omega
          have hsub2 : Set2 ⊆ Finset.Icc 1 N := Finset.filter_subset _ _
          have heq1 : (∑ n ∈ Finset.Icc 1 N, if n ∈ Set1 then ‖d n‖ ^ 2 / (n : ℝ) ^ 2 else 0) =
              ∑ n ∈ Set1, ‖d n‖ ^ 2 / (n : ℝ) ^ 2 := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub1]
          have heq2 : (∑ n ∈ Finset.Icc 1 N, if n ∈ Set2 then ‖d n‖ ^ 2 / (n : ℝ) ^ 2 else 0) =
              ∑ n ∈ Set2, ‖d n‖ ^ 2 / (n : ℝ) ^ 2 := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub2]
          have heq3L :
              (∑ n ∈ Finset.Icc 1 N, if n ∈ Set3L ∧ X - Q < (n : ℝ) then ‖d n‖ ^ 2 / (n : ℝ) ^ 2 else 0) =
              ∑ n ∈ Set3L, if n ∈ Finset.Icc 1 N ∧ X - Q < (n : ℝ) then ‖d n‖ ^ 2 / (n : ℝ) ^ 2 else 0 := by
            rw [← Finset.sum_filter, ← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext n; simp only [Finset.mem_filter]; tauto
          have heq3R :
              (∑ n ∈ Finset.Icc 1 N, if n ∈ Set3R ∧ X - Q < (n : ℝ) then ‖d n‖ ^ 2 / (n : ℝ) ^ 2 else 0) =
              ∑ n ∈ Set3R, if n ∈ Finset.Icc 1 N ∧ X - Q < (n : ℝ) then ‖d n‖ ^ 2 / (n : ℝ) ^ 2 else 0 := by
            rw [← Finset.sum_filter, ← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext n; simp only [Finset.mem_filter]; tauto
          rw [heq1, heq2, heq3L, heq3R]
  -- Bound Set1: ≤ (2 / X) * mrNoIntervalPrimeSum a P Q X
  have hbound1 : ∑ n ∈ Set1, ‖d n‖ ^ 2 / (n : ℝ) ^ 2 ≤
      (2 / X) * mrNoIntervalPrimeSum a P Q X := by
    unfold mrNoIntervalPrimeSum
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    have hn' := Finset.mem_filter.mp hn
    have hgn0 : g n = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      exfalso
      have hp' := Finset.mem_filter.mp hp
      exact hn'.2 p (Nat.prime_of_mem_primeFactors hp'.1) hp'.2.1 hp'.2.2.1
        (Nat.dvd_of_mem_primeFactors hp'.1)
    have hdn : d n = a n := by
      show (if n ∈ Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊ then a n else 0) - g n = a n
      rw [if_pos hn'.1, hgn0, sub_zero]
    rw [hdn]
    have hn_ge : X / 2 ≤ (n : ℝ) := by
      have h1 : (⌊X⌋₊ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hn'.1).1
      have h2 : X - 1 < (⌊X⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one X]
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hinv : 1 / (n : ℝ) ≤ 2 / X := by
      rw [div_le_div_iff₀ hn_pos hX_pos]; linarith
    calc ‖a n‖ ^ 2 / (n : ℝ) ^ 2
        = (1 / (n : ℝ)) * (‖a n‖ ^ 2 / (n : ℝ)) := by ring
      _ ≤ (2 / X) * (‖a n‖ ^ 2 / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hinv (by positivity)
  -- Bound Set2: ≤ (224 / X) * (1 / P)
  have hbound2 : ∑ n ∈ Set2, ‖d n‖ ^ 2 / (n : ℝ) ^ 2 ≤ (224 / X) * (1 / P) := by
    have hterm : ∀ n ∈ Set2, ‖d n‖ ^ 2 / (n : ℝ) ^ 2 ≤ 8 / X ^ 2 := by
      intro n hn
      have hn' := Finset.mem_filter.mp hn
      have hdn2 : ‖d n‖ ^ 2 ≤ 4 := by
        have := hd_norm n hn'.1
        nlinarith [norm_nonneg (d n)]
      have hn_ge : 3 * X / 4 ≤ (n : ℝ) := by linarith [hn'.2.1]
      have hsq_ge : (3 * X / 4) ^ 2 ≤ (n : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hn_ge 2
      calc ‖d n‖ ^ 2 / (n : ℝ) ^ 2 ≤ 4 / (3 * X / 4) ^ 2 :=
            div_le_div₀ (by norm_num) hdn2 (by positivity) hsq_ge
        _ ≤ 8 / X ^ 2 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [sq_nonneg X]
    have hcard2 : (Set2.card : ℝ) ≤ 28 * X / P := by
      let P2 := Finset.Icc ⌊P⌋₊ ⌊Q⌋₊
      have hsub_u : Set2 ⊆ P2.biUnion (fun p => (Finset.Icc 1 N).filter (fun n => p ^ 2 ∣ n)) := by
        intro n hn
        have hn' := Finset.mem_filter.mp hn
        obtain ⟨p, _, hpP, hpQ, hp2⟩ := hn'.2.2
        refine Finset.mem_biUnion.mpr ⟨p, ?_, Finset.mem_filter.mpr ⟨hn'.1, hp2⟩⟩
        simp only [P2, Finset.mem_Icc]
        exact ⟨Nat.floor_le_of_le (by exact_mod_cast hpP), Nat.le_floor hpQ⟩
      have hcard_le : (Set2.card : ℝ) ≤
          ∑ p ∈ P2, (((Finset.Icc 1 N).filter (fun n => p ^ 2 ∣ n)).card : ℝ) := by
        have hnat := le_trans (Finset.card_le_card hsub_u) Finset.card_biUnion_le
        exact_mod_cast hnat
      have hmult : ∀ p ∈ P2,
          (((Finset.Icc 1 N).filter (fun n => p ^ 2 ∣ n)).card : ℝ) ≤ (N : ℝ) / (p : ℝ) ^ 2 := by
        intro p hp
        have hp_ge2 : 2 ≤ p := le_trans (Nat.le_floor (by exact_mod_cast hP2)) (Finset.mem_Icc.mp hp).1
        have hp2_pos : 0 < p ^ 2 := by positivity
        have hinj : ((Finset.Icc 1 N).filter (fun n => p ^ 2 ∣ n)).card ≤ N / p ^ 2 := by
          have hsub_img : (Finset.Icc 1 N).filter (fun n => p ^ 2 ∣ n) ⊆
              (Finset.Icc 1 (N / p ^ 2)).image (fun k => p ^ 2 * k) := by
            intro n hn
            have hn' := Finset.mem_filter.mp hn
            obtain ⟨k, rfl⟩ := hn'.2
            refine Finset.mem_image.mpr ⟨k, ?_, rfl⟩
            simp only [Finset.mem_Icc] at hn' ⊢
            refine ⟨?_, ?_⟩
            · by_contra hk0
              have : k = 0 := by omega
              subst this; simp at hn'
            · exact (Nat.le_div_iff_mul_le hp2_pos).mpr (by rw [mul_comm]; exact hn'.1.2)
          calc ((Finset.Icc 1 N).filter (fun n => p ^ 2 ∣ n)).card
              ≤ ((Finset.Icc 1 (N / p ^ 2)).image (fun k => p ^ 2 * k)).card :=
                Finset.card_le_card hsub_img
            _ ≤ (Finset.Icc 1 (N / p ^ 2)).card := Finset.card_image_le
            _ = N / p ^ 2 := by rw [Nat.card_Icc]; exact Nat.add_sub_cancel (N / p ^ 2) 1
        calc (((Finset.Icc 1 N).filter (fun n => p ^ 2 ∣ n)).card : ℝ)
            ≤ ((N / p ^ 2 : ℕ) : ℝ) := by exact_mod_cast hinj
          _ ≤ (N : ℝ) / ((p ^ 2 : ℕ) : ℝ) := Nat.cast_div_le
          _ = (N : ℝ) / (p : ℝ) ^ 2 := by push_cast; rfl
      have hsum_p := sum_inv_sq_le_two_div ⌊P⌋₊ ⌊Q⌋₊ (Nat.le_floor (by exact_mod_cast hP2))
      have hflP_ge : P / 2 ≤ (⌊P⌋₊ : ℝ) := by
        have := Nat.lt_floor_add_one P; linarith
      have hflP_pos : (0 : ℝ) < (⌊P⌋₊ : ℝ) := by linarith
      have h2div : 2 / (⌊P⌋₊ : ℝ) ≤ 4 / P := by
        rw [div_le_div_iff₀ hflP_pos hP_pos]; linarith
      calc (Set2.card : ℝ)
          ≤ ∑ p ∈ P2, ((N : ℝ) / (p : ℝ) ^ 2) := hcard_le.trans (Finset.sum_le_sum hmult)
        _ = (N : ℝ) * ∑ p ∈ P2, (1 : ℝ) / (p : ℝ) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
        _ ≤ (7 * X) * (4 / P) :=
            mul_le_mul hN_le (hsum_p.trans h2div) (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        _ = 28 * X / P := by ring
    calc ∑ n ∈ Set2, ‖d n‖ ^ 2 / (n : ℝ) ^ 2
        ≤ ∑ _n ∈ Set2, (8 / X ^ 2) := Finset.sum_le_sum hterm
      _ = (Set2.card : ℝ) * (8 / X ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (28 * X / P) * (8 / X ^ 2) := mul_le_mul_of_nonneg_right hcard2 (by positivity)
      _ = (224 / X) * (1 / P) := by field_simp [hX_pos.ne', hP_pos.ne']; ring
  -- Bound Set3L and Set3R
  have hterm3 : ∀ n, (if n ∈ Finset.Icc 1 N ∧ X - Q < (n : ℝ) then ‖d n‖ ^ 2 / (n : ℝ) ^ 2 else 0) ≤
      8 / X ^ 2 := by
    intro n
    split_ifs with h
    · have hdn2 : ‖d n‖ ^ 2 ≤ 4 := by
        have := hd_norm n h.1; nlinarith [norm_nonneg (d n)]
      have hn_ge : 3 * X / 4 ≤ (n : ℝ) := by linarith [h.2]
      have hsq_ge : (3 * X / 4) ^ 2 ≤ (n : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hn_ge 2
      calc ‖d n‖ ^ 2 / (n : ℝ) ^ 2 ≤ 4 / (3 * X / 4) ^ 2 :=
            div_le_div₀ (by norm_num) hdn2 (by positivity) hsq_ge
        _ ≤ 8 / X ^ 2 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [sq_nonneg X]
    · positivity
  have hexp_diff : Real.exp (1 / H) - 1 ≤ 2 / H := by
    have h1 : 1 / H ≤ 1 := by rw [div_le_one hH_pos]; exact hH1
    have h2 := exp_sub_one_le_two_mul (by positivity : (0 : ℝ) ≤ 1 / H) h1
    simpa [mul_div_assoc, mul_one] using h2
  have hbound3L :
      (∑ n ∈ Set3L, if n ∈ Finset.Icc 1 N ∧ X - Q < (n : ℝ) then ‖d n‖ ^ 2 / (n : ℝ) ^ 2 else 0) ≤
        (16 / X) * (1 / H) + (24 / X) * (Q / X) := by
    have hcardL : (Set3L.card : ℝ) ≤ 2 * X / H + 3 * Q := by
      have h1 := card_Icc_real_bound (X - Q) (X * Real.exp (1 / H) + Q) (by linarith) (by
        have : 1 ≤ Real.exp (1 / H) := Real.one_le_exp (by positivity); nlinarith)
      have h2 : X * Real.exp (1 / H) - X ≤ 2 * X / H := by
        have hmul := mul_le_mul_of_nonneg_left hexp_diff hX_pos.le
        have heq1 : X * (Real.exp (1 / H) - 1) = X * Real.exp (1 / H) - X := by ring
        have heq2 : X * (2 / H) = 2 * X / H := by ring
        linarith
      linarith
    calc (∑ n ∈ Set3L, if n ∈ Finset.Icc 1 N ∧ X - Q < (n : ℝ) then ‖d n‖ ^ 2 / (n : ℝ) ^ 2 else 0)
        ≤ ∑ _n ∈ Set3L, (8 / X ^ 2) := Finset.sum_le_sum fun n _ => hterm3 n
      _ = (Set3L.card : ℝ) * (8 / X ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * X / H + 3 * Q) * (8 / X ^ 2) := mul_le_mul_of_nonneg_right hcardL (by positivity)
      _ = (16 / X) * (1 / H) + (24 / X) * (Q / X) := by
          field_simp [hX_pos.ne', hH_pos.ne']; ring
  have hbound3R :
      (∑ n ∈ Set3R, if n ∈ Finset.Icc 1 N ∧ X - Q < (n : ℝ) then ‖d n‖ ^ 2 / (n : ℝ) ^ 2 else 0) ≤
        (32 / X) * (1 / H) + (16 / X) * (Q / X) := by
    have hcardR : (Set3R.card : ℝ) ≤ 4 * X / H + 2 * Q := by
      have h1 := card_Icc_real_bound (2 * X - Q) (2 * X * Real.exp (1 / H)) (by linarith) (by
        have : 1 ≤ Real.exp (1 / H) := Real.one_le_exp (by positivity); nlinarith)
      have h2 : 2 * X * Real.exp (1 / H) - 2 * X ≤ 4 * X / H := by
        have hmul := mul_le_mul_of_nonneg_left hexp_diff (by positivity : (0 : ℝ) ≤ 2 * X)
        have heq1 : 2 * X * (Real.exp (1 / H) - 1) = 2 * X * Real.exp (1 / H) - 2 * X := by ring
        have heq2 : 2 * X * (2 / H) = 4 * X / H := by ring
        linarith
      linarith
    calc (∑ n ∈ Set3R, if n ∈ Finset.Icc 1 N ∧ X - Q < (n : ℝ) then ‖d n‖ ^ 2 / (n : ℝ) ^ 2 else 0)
        ≤ ∑ _n ∈ Set3R, (8 / X ^ 2) := Finset.sum_le_sum fun n _ => hterm3 n
      _ = (Set3R.card : ℝ) * (8 / X ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 * X / H + 2 * Q) * (8 / X ^ 2) := mul_le_mul_of_nonneg_right hcardR (by positivity)
      _ = (32 / X) * (1 / H) + (16 / X) * (Q / X) := by
          field_simp [hX_pos.ne', hH_pos.ne']; ring
  -- Combine everything with hMV_app
  have hno_nn : 0 ≤ mrNoIntervalPrimeSum a P Q X := by
    unfold mrNoIntervalPrimeSum
    exact Finset.sum_nonneg fun _ _ => by positivity
  have hsum_d :
      ∑ n ∈ Finset.Icc 1 N, ‖d n‖ ^ 2 / (n : ℝ) ^ 2 ≤
        (224 / X) * (mrNoIntervalPrimeSum a P Q X + 1 / H + 1 / P + Q / X) := by
    have h2 : (2 / X) * mrNoIntervalPrimeSum a P Q X ≤ (224 / X) * mrNoIntervalPrimeSum a P Q X :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hX_pos.le) hno_nn
    have h3 : (48 / X) * (1 / H) ≤ (224 / X) * (1 / H) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hX_pos.le) (by positivity)
    have h4 : (40 / X) * (Q / X) ≤ (224 / X) * (Q / X) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hX_pos.le) (by positivity)
    have h5 : (16 / X) * (1 / H) + (32 / X) * (1 / H) = (48 / X) * (1 / H) := by ring
    have h6 : (24 / X) * (Q / X) + (16 / X) * (Q / X) = (40 / X) * (Q / X) := by ring
    have h7 : (224 / X) * (mrNoIntervalPrimeSum a P Q X + 1 / H + 1 / P + Q / X) =
        (224 / X) * mrNoIntervalPrimeSum a P Q X + (224 / X) * (1 / H) +
        (224 / X) * (1 / P) + (224 / X) * (Q / X) := by ring
    linarith [hsum_split, hbound1, hbound2, hbound3L, hbound3R]
  have hTN : T + (N : ℝ) ≤ 7 * (T + X) := by linarith
  calc (∫ t in (-T)..T,
          ‖(∑ n ∈ Finset.Icc ⌊X⌋₊ ⌊2 * X⌋₊,
              a n / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)) -
            ∑ v ∈ mrI H P Q,
              mrQPoly c P Q (v : ℝ) H ((1 : ℂ) + (t : ℂ) * Complex.I) *
                mrRPoly b P Q (v : ℝ) H X ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2)
      ≤ C_MV * (T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖d n‖ ^ 2 / (n : ℝ) ^ 2 := hMV_app
    _ ≤ C_MV * (7 * (T + X)) *
          ((224 / X) * (mrNoIntervalPrimeSum a P Q X + 1 / H + 1 / P + Q / X)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hTN hCMV_pos.le) hsum_d
          (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    _ = (1568 * C_MV) * ((T + X) / X) *
          (mrNoIntervalPrimeSum a P Q X + 1 / H + 1 / P + Q / X) := by ring

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare
