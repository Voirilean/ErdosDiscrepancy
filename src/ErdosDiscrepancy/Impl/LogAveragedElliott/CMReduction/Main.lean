import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Specs.LogAveragedElliott
import ErdosDiscrepancy.Impl.LogAveragedElliott.CMReduction.MixedReduction

/-!
# Proposition 2.2 of arXiv:1509.05422v4, step 7

The statement of Theorem 1.3 for a completely multiplicative `g₁` and a multiplicative `g₂`
(`MixedStatement`) implies the statement for two multiplicative functions
(`ElliottUnitStatement`).

One writes `g₁ = cmExt g₁ * hFac g₁` and expands the correlation over the divisor `d` of
`a₁ n + b₁`. Small `d` are handled residue class by residue class (`small_divisor_bound`, with
the roles of the two linear forms exchanged); large `d` are handled by the logarithmic mass of
arithmetic progressions and the Euler product bound.
-/

open scoped BigOperators

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.CMReduction.Main

open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Specs.LogAveragedElliott
open ErdosDiscrepancy.Impl.LogAveragedElliott.CMReduction.CMExt
open ErdosDiscrepancy.Impl.LogAveragedElliott.CMReduction.Factorization
open ErdosDiscrepancy.Impl.LogAveragedElliott.CMReduction.EulerBound
open ErdosDiscrepancy.Impl.LogAveragedElliott.CMReduction.LogMass
open ErdosDiscrepancy.Impl.LogAveragedElliott.CMReduction.MixedReduction

/-- The mixed bound for a fixed pair of linear forms at scale `A`. -/
def MixedBoundAt (a₁ a₂ : ℕ) (b₁ b₂ : ℤ) (ε A : ℝ) : Prop :=
  ∀ (x ω : ℝ), A ≤ ω → ω ≤ x →
  ∀ (g₁ g₂ : ℕ → ℂ),
    IsCompletelyMultiplicative g₁ → IsMultiplicative g₂ →
    (∀ n : ℕ, 1 ≤ n → ‖g₁ n‖ = 1) → (∀ n : ℕ, 1 ≤ n → ‖g₂ n‖ = 1) →
    (∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ A →
      ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ A * x →
        A ≤ pretentiousDist g₁ χ t x) →
    ‖∑ n ∈ Finset.Ioc ⌊x / ω⌋₊ ⌊x⌋₊,
        evalPos g₁ ((a₁ : ℤ) * (n : ℤ) + b₁) *
        evalPos g₂ ((a₂ : ℤ) * (n : ℤ) + b₂) / (n : ℂ)‖ ≤
      ε * Real.log ω

theorem MixedBoundAt.mono {a₁ a₂ : ℕ} {b₁ b₂ : ℤ} {ε A A' : ℝ} (hA : 0 < A) (h : A ≤ A')
    (H : MixedBoundAt a₁ a₂ b₁ b₂ ε A) : MixedBoundAt a₁ a₂ b₁ b₂ ε A' := by
  intro x ω h1 h2 g₁ g₂ c1 c2 u1 u2 np
  refine H x ω (h.trans h1) h2 g₁ g₂ c1 c2 u1 u2 (fun q _ hq χ t ht => ?_)
  have hx : 0 ≤ x := by linarith
  exact h.trans (np q (hq.trans h) χ t (ht.trans (mul_le_mul_of_nonneg_right h hx)))

set_option maxHeartbeats 1000000 in
/-- **Step 7 of Proposition 2.2 of `arXiv:1509.05422v4`**: the case of a completely
multiplicative first function implies the case of two multiplicative functions. -/
theorem complete_mult_reduction_mixed : MixedStatement → ElliottUnitStatement := by
  intro hMix a₁ a₂ ha₁ ha₂ b₁ b₂ hdet ε hε
  obtain ⟨C, hC1, hC⟩ := euler_bound
  have ha₁R : (1 : ℝ) ≤ a₁ := by exact_mod_cast ha₁
  obtain ⟨A₀, hA₀1, hA₀2, hA₀3⟩ : ∃ A₀ : ℕ, 1 ≤ A₀ ∧ 2 * b₁.natAbs < A₀ ∧
      (8 * (a₁ : ℝ) * C / ε) ^ 3 ≤ (A₀ : ℝ) := by
    refine ⟨⌈(8 * (a₁ : ℝ) * C / ε) ^ 3⌉₊ + 2 * b₁.natAbs + 1, by omega, by omega, ?_⟩
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast (by omega : ⌈(8 * (a₁ : ℝ) * C / ε) ^ 3⌉₊ ≤
      ⌈(8 * (a₁ : ℝ) * C / ε) ^ 3⌉₊ + 2 * b₁.natAbs + 1)
  have hA₀R : (1 : ℝ) ≤ A₀ := by exact_mod_cast hA₀1
  obtain ⟨B, hBdef⟩ : ∃ B : ℕ, B = b₂.natAbs + b₁.natAbs := ⟨_, rfl⟩
  obtain ⟨ε', hε'def⟩ : ∃ e : ℝ, e = ε / (4 * a₁ * A₀) := ⟨_, rfl⟩
  have hε' : 0 < ε' := by
    rw [hε'def]
    have : (0 : ℝ) < 4 * a₁ * A₀ := by positivity
    positivity
  obtain ⟨S, hS⟩ : ∃ S : Finset (Σ _ : ℕ, ℕ), S = (Finset.Icc 1 A₀).sigma (fun d =>
      (Finset.range d).filter (fun r : ℕ => (d : ℤ) ∣ (a₁ : ℤ) * (r : ℤ) + b₁)) := ⟨_, rfl⟩
  obtain ⟨Ah, hAh1, hAh⟩ : ∃ A : ℝ, 1 < A ∧ ∀ i ∈ S,
      MixedBoundAt a₁ (a₂ * i.1) (((a₁ : ℤ) * (i.2 : ℤ) + b₁) / (i.1 : ℤ))
        ((a₂ : ℤ) * (i.2 : ℤ) + b₂) (ε' / 2) A := by
    refine exists_uniform S (fun i A => MixedBoundAt a₁ (a₂ * i.1)
      (((a₁ : ℤ) * (i.2 : ℤ) + b₁) / (i.1 : ℤ)) ((a₂ : ℤ) * (i.2 : ℤ) + b₂) (ε' / 2) A)
      (fun i A A' h1 h2 H => H.mono h1 h2) (fun i hi => ?_)
    rw [hS, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter] at hi
    obtain ⟨⟨hd1, -⟩, -, c, hc⟩ := hi
    have hdz : (0 : ℤ) < i.1 := by exact_mod_cast hd1
    have hdet' : (a₁ : ℤ) * ((a₂ : ℤ) * (i.2 : ℤ) + b₂) -
        ((a₂ * i.1 : ℕ) : ℤ) * (((a₁ : ℤ) * (i.2 : ℤ) + b₁) / (i.1 : ℤ)) ≠ 0 := by
      have e : (a₁ : ℤ) * ((a₂ : ℤ) * (i.2 : ℤ) + b₂) -
          ((a₂ * i.1 : ℕ) : ℤ) * (((a₁ : ℤ) * (i.2 : ℤ) + b₁) / (i.1 : ℤ)) =
          (a₁ : ℤ) * b₂ - (a₂ : ℤ) * b₁ := by
        rw [hc, Int.mul_ediv_cancel_left _ hdz.ne', Nat.cast_mul]
        linear_combination (a₂ : ℤ) * hc
      rw [e]
      exact hdet
    obtain ⟨A, hA, H⟩ := hMix a₁ (a₂ * i.1) ha₁ (Nat.mul_pos ha₂ hd1) _ _ hdet' (ε' / 2)
      (half_pos hε')
    exact ⟨A, hA, H⟩
  obtain ⟨Apre, hApredef⟩ : ∃ y : ℝ, y = max Ah (Real.exp (2 * B / ε')) := ⟨_, rfl⟩
  have hApre1 : 1 < Apre := by
    rw [hApredef]
    exact lt_of_lt_of_le hAh1 (le_max_left _ _)
  have hAhApre : Ah ≤ Apre := by
    rw [hApredef]
    exact le_max_left _ _
  have hlogApre : 0 < Real.log Apre := Real.log_pos hApre1
  have hlogA₀ : 0 ≤ Real.log A₀ := Real.log_nonneg hA₀R
  have p1 : 0 < Real.exp (Real.log Apre / ε') := Real.exp_pos _
  have p2 : 0 < Real.exp (4 * a₁ * (A₀ : ℝ) ^ 2 * (9 + B) / ε) := Real.exp_pos _
  have p3 : 0 < Real.exp 5 := Real.exp_pos _
  have p4 : (0 : ℝ) ≤ b₁.natAbs := Nat.cast_nonneg _
  refine ⟨Apre + Real.exp (Real.log Apre / ε') + (Ah + 2 * (Real.log A₀ + 1)) +
    Real.exp (4 * a₁ * (A₀ : ℝ) ^ 2 * (9 + B) / ε) + Real.exp 5 + A₀ + 2 * b₁.natAbs + 1,
    by linarith, ?_⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = Apre + Real.exp (Real.log Apre / ε') +
    (Ah + 2 * (Real.log A₀ + 1)) + Real.exp (4 * a₁ * (A₀ : ℝ) ^ 2 * (9 + B) / ε) +
    Real.exp 5 + A₀ + 2 * b₁.natAbs + 1 := ⟨_, rfl⟩
  rw [← hA]
  intro x ω hω hωx g₁ g₂ hg₁ hg₂ hu₁ hu₂ hnp
  have t1 : Apre ≤ ω := by linarith
  have t2 : Real.exp (Real.log Apre / ε') ≤ ω := by linarith
  have t3 : Ah + 2 * (Real.log A₀ + 1) ≤ A := by linarith
  have t4 : Real.exp (4 * a₁ * (A₀ : ℝ) ^ 2 * (9 + B) / ε) ≤ ω := by linarith
  have t5 : Real.exp 5 ≤ ω := by linarith
  have t6 : (A₀ : ℝ) ≤ ω := by linarith
  have t7 : 2 * (b₁.natAbs : ℝ) ≤ ω := by linarith
  have hAhA : Ah ≤ A := by linarith
  have hω1 : 1 < ω := lt_of_lt_of_le hApre1 t1
  have hω0 : 0 < ω := by linarith
  have hx0 : 0 < x := by linarith
  have h1xω : 1 ≤ x / ω := (one_le_div hω0).mpr hωx
  have hlogω0 : 0 ≤ Real.log ω := Real.log_nonneg hω1.le
  have hlogω5 : 5 ≤ Real.log ω := (Real.le_log_iff_exp_le hω0).mpr t5
  have hlogω4 : 4 * a₁ * (A₀ : ℝ) ^ 2 * (9 + B) / ε ≤ Real.log ω :=
    (Real.le_log_iff_exp_le hω0).mpr t4
  have hlogApreω : Real.log Apre ≤ ε' * Real.log ω := by
    have h := (Real.le_log_iff_exp_le hω0).mpr t2
    rw [div_le_iff₀ hε'] at h
    linarith
  have hBlog : ∀ y : ℝ, Apre ≤ y → ((b₂.natAbs + b₁.natAbs : ℕ) : ℝ) ≤ ε' / 2 * Real.log y := by
    intro y hy
    rw [← hBdef]
    have hy0 : 0 < y := by linarith
    have h1 : Real.exp (2 * B / ε') ≤ y := by
      refine le_trans ?_ hy
      rw [hApredef]
      exact le_max_right _ _
    have h := (Real.le_log_iff_exp_le hy0).mpr h1
    rw [div_le_iff₀ hε'] at h
    linarith
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = a₁ * ⌊x⌋₊ + b₁.natAbs := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ s : Finset ℕ, s = Finset.Ioc ⌊x / ω⌋₊ ⌊x⌋₊ := ⟨_, rfl⟩
  rw [← hI]
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℂ, T = fun d : ℕ => ∑ n ∈ I,
      evalPos g₂ ((a₂ : ℤ) * (n : ℤ) + b₂) * part g₁ a₁ b₁ d n / (n : ℂ) := ⟨_, rfl⟩
  have hdec : ∑ n ∈ I, evalPos g₁ ((a₁ : ℤ) * (n : ℤ) + b₁) *
      evalPos g₂ ((a₂ : ℤ) * (n : ℤ) + b₂) / (n : ℂ) =
      ∑ d ∈ Finset.Icc 1 M, hFac g₁ d * T d := by
    simp only [hT, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnx : n ≤ ⌊x⌋₊ := by
      rw [hI, Finset.mem_Ioc] at hn
      exact hn.2
    have hk : (a₁ : ℤ) * (n : ℤ) + b₁ ≤ (M : ℤ) := by
      have h1 : a₁ * n ≤ a₁ * ⌊x⌋₊ := Nat.mul_le_mul_left _ hnx
      have h2 : (a₁ : ℤ) * (n : ℤ) ≤ ((a₁ * ⌊x⌋₊ : ℕ) : ℤ) := by exact_mod_cast h1
      rw [hM, Nat.cast_add]
      omega
    rw [evalPos_expand g₁ _ M hk, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun d _ => ?_
    unfold part
    ring
  rw [hdec, ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 M) (fun d => d ≤ A₀)]
  -- small divisors
  have hsmall : ‖∑ d ∈ (Finset.Icc 1 M).filter (fun d => d ≤ A₀), hFac g₁ d * T d‖ ≤
      ε / 2 * Real.log ω := by
    have hterm : ∀ d ∈ (Finset.Icc 1 M).filter (fun d => d ≤ A₀),
        ‖hFac g₁ d * T d‖ ≤ (a₁ : ℝ) * (ε' * Real.log ω + A₀ * (9 + B)) := by
      intro d hd
      rw [Finset.mem_filter, Finset.mem_Icc] at hd
      obtain ⟨⟨hd1, -⟩, hdA⟩ := hd
      have hdR : (0 : ℝ) < d := by exact_mod_cast hd1
      have hdAR : (d : ℝ) ≤ A₀ := by exact_mod_cast hdA
      have hTd : ‖T d‖ ≤ (a₁ : ℝ) * ((1 / (d : ℝ)) * (ε' * Real.log ω) + 9 + B) := by
        rw [hT, hI, hBdef]
        refine small_divisor_bound g₂ g₁ hu₂ hu₁ a₂ a₁ ha₂ ha₁ b₂ b₁ d hd1 Apre ε' x ω
          hApre1 hε' t1 hωx hlogApreω hBlog (fun r hr hdvd hcase => ?_)
        have hxd1 : 1 ≤ x / d := hApre1.le.trans hcase
        have hxdx : x / d ≤ x := div_le_self hx0.le (by exact_mod_cast hd1)
        have hω' : Apre ≤ min ω (x / d) := le_min t1 hcase
        have hmem : (⟨d, r⟩ : Σ _ : ℕ, ℕ) ∈ S := by
          rw [hS, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
          exact ⟨⟨hd1, hdA⟩, hr, hdvd⟩
        simp only [mul_comm (evalPos g₂ _)]
        refine hAh ⟨d, r⟩ hmem (x / d) (min ω (x / d)) (hAhApre.trans hω') (min_le_right _ _)
          (cmExt g₁) g₂ (cmExt_isCompletelyMultiplicative g₁) hg₂ (cmExt_norm g₁ hu₁) hu₂
          (fun q _ hq χ t ht => ?_)
        have hqA : (q : ℝ) ≤ A := hq.trans hAhA
        have htA : |t| ≤ A * x :=
          ht.trans (mul_le_mul hAhA hxdx (by positivity) (by linarith))
        have h1 := hnp q hqA χ t htA
        have h2 := pretentious_shift g₁ (fun n hn => (hu₁ n hn).le) q χ t x (x / d) hxd1 hxdx
        have h3 : x / (x / d) = d := by
          rw [div_div_eq_mul_div, mul_comm, mul_div_assoc, div_self hx0.ne', mul_one]
        have h4 : Real.log d ≤ Real.log A₀ := Real.log_le_log hdR hdAR
        rw [h3] at h2
        rw [cmExt_pretentiousDist]
        linarith
      rw [norm_mul]
      have hh : ‖hFac g₁ d‖ ≤ (d : ℝ) := fac_norm_le g₁ hu₁ d hd1
      refine (mul_le_mul hh hTd (norm_nonneg _) hdR.le).trans ?_
      have e : (d : ℝ) * ((a₁ : ℝ) * ((1 / (d : ℝ)) * (ε' * Real.log ω) + 9 + B)) =
          (a₁ : ℝ) * (ε' * Real.log ω + d * (9 + B)) := by
        have e0 : (d : ℝ) * (1 / (d : ℝ)) = 1 := mul_one_div_cancel hdR.ne'
        linear_combination ((a₁ : ℝ) * (ε' * Real.log ω)) * e0
      rw [e]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have := mul_le_mul_of_nonneg_right hdAR (by positivity : (0 : ℝ) ≤ 9 + B)
      linarith
    refine (norm_sum_le_of_le _ hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.Icc 1 M).filter (fun d => d ≤ A₀)).card ≤ A₀ := by
      have hsub : (Finset.Icc 1 M).filter (fun d => d ≤ A₀) ⊆ Finset.Icc 1 A₀ := by
        intro d hd
        rw [Finset.mem_filter, Finset.mem_Icc] at hd
        exact Finset.mem_Icc.mpr ⟨hd.1.1, hd.2⟩
      have h := Finset.card_le_card hsub
      rw [Nat.card_Icc] at h
      omega
    have hnn : 0 ≤ (a₁ : ℝ) * (ε' * Real.log ω + A₀ * (9 + B)) := by
      have : 0 ≤ ε' * Real.log ω := mul_nonneg hε'.le hlogω0
      positivity
    refine (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard : _ ≤ (A₀ : ℝ)) hnn).trans ?_
    have e1 : (a₁ : ℝ) * A₀ * ε' = ε / 4 := by
      rw [hε'def]
      have h1 : (a₁ : ℝ) ≠ 0 := by positivity
      have h2 : (A₀ : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    have e2 : (A₀ : ℝ) * ((a₁ : ℝ) * (ε' * Real.log ω + A₀ * (9 + B))) =
        ((a₁ : ℝ) * A₀ * ε') * Real.log ω + (a₁ : ℝ) * (A₀ : ℝ) ^ 2 * (9 + B) := by
      ring
    have e3 : 4 * a₁ * (A₀ : ℝ) ^ 2 * (9 + B) ≤ Real.log ω * ε := (div_le_iff₀ hε).mp hlogω4
    rw [e2, e1]
    linarith
  -- large divisors
  have hlarge : ‖∑ d ∈ (Finset.Icc 1 M).filter (fun d => ¬ d ≤ A₀), hFac g₁ d * T d‖ ≤
      ε / 2 * Real.log ω := by
    obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (A₀ : ℝ) ^ ((1 : ℝ) / 3) := ⟨_, rfl⟩
    have hq0 : 0 < q := by
      rw [hq]
      exact Real.rpow_pos_of_pos (by linarith) _
    have hqbig : 8 * (a₁ : ℝ) * C / ε ≤ q := by
      have hpos : 0 ≤ 8 * (a₁ : ℝ) * C / ε := by
        have : 0 ≤ C := by linarith
        positivity
      have e : 8 * (a₁ : ℝ) * C / ε = ((8 * (a₁ : ℝ) * C / ε) ^ 3) ^ ((1 : ℝ) / 3) := by
        rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hpos]
        norm_num
      rw [hq, e]
      exact Real.rpow_le_rpow (pow_nonneg hpos 3) hA₀3 (by norm_num)
    have hterm : ∀ d ∈ (Finset.Icc 1 M).filter (fun d => ¬ d ≤ A₀),
        ‖hFac g₁ d * T d‖ ≤ (‖hFac g₁ d‖ / (d : ℝ) ^ ((2 : ℝ) / 3)) *
          (2 * a₁ * (Real.log ω + 5) / q) := by
      intro d hd
      rw [Finset.mem_filter, Finset.mem_Icc] at hd
      obtain ⟨⟨hd1, -⟩, hdA⟩ := hd
      have hdA' : A₀ < d := by omega
      have hdR : (0 : ℝ) < d := by exact_mod_cast hd1
      have hTd : ‖T d‖ ≤ (2 * (a₁ : ℝ) / d) * (Real.log ω + 5) := by
        have hbd : 2 * |b₁| < (d : ℤ) := by
          rw [Int.abs_eq_natAbs]
          exact_mod_cast (by omega : 2 * b₁.natAbs < d)
        have hbx : 2 * |(b₁ : ℝ)| ≤ x := by
          have e : |(b₁ : ℝ)| = (b₁.natAbs : ℝ) := by
            rw [Nat.cast_natAbs, Int.cast_abs]
          rw [e]
          linarith
        have hap := ap_mass a₁ d ha₁ hd1 b₁ hbd x ω h1xω hωx (by exact_mod_cast hbx) hω1.le
        rw [hT, hI]
        refine (norm_sum_le_of_le _ (fun n _ => ?_)).trans hap
        rw [norm_div, norm_mul, Complex.norm_natCast]
        have h1 := norm_part_le g₁ hu₁ a₁ b₁ d n hd1
        have h2 := norm_evalPos_le g₂ hu₂ ((a₂ : ℤ) * (n : ℤ) + b₂)
        split_ifs at h1 ⊢ with hc
        · exact div_le_div_of_nonneg_right
            (mul_le_one₀ h2 (norm_nonneg _) h1) (Nat.cast_nonneg _)
        · rw [le_antisymm h1 (norm_nonneg _), mul_zero, zero_div]
      have hcube : q ≤ (d : ℝ) ^ ((1 : ℝ) / 3) := by
        rw [hq]
        exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hdA'.le) (by norm_num)
      have hsplit : (d : ℝ) ^ ((2 : ℝ) / 3) * (d : ℝ) ^ ((1 : ℝ) / 3) = d := by
        rw [← Real.rpow_add hdR]
        norm_num
      have hw0 : (0 : ℝ) < (d : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hdR _
      have hL : 0 ≤ 2 * (a₁ : ℝ) * (Real.log ω + 5) := by
        have : 0 ≤ Real.log ω + 5 := by linarith
        positivity
      rw [norm_mul]
      refine (mul_le_mul_of_nonneg_left hTd (norm_nonneg _)).trans ?_
      have e : ‖hFac g₁ d‖ * ((2 * (a₁ : ℝ) / d) * (Real.log ω + 5)) =
          (‖hFac g₁ d‖ / (d : ℝ) ^ ((2 : ℝ) / 3)) *
            (2 * a₁ * (Real.log ω + 5) / (d : ℝ) ^ ((1 : ℝ) / 3)) := by
        rw [div_mul_div_comm, hsplit]
        ring
      rw [e]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hL hq0 hcube)
        (div_nonneg (norm_nonneg _) hw0.le)
    refine (norm_sum_le_of_le _ hterm).trans ?_
    rw [← Finset.sum_mul]
    have hsum : ∑ d ∈ (Finset.Icc 1 M).filter (fun d => ¬ d ≤ A₀),
        ‖hFac g₁ d‖ / (d : ℝ) ^ ((2 : ℝ) / 3) ≤ C := by
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun d _ _ => ?_)) (hC g₁ hg₁ hu₁ M)
      exact div_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hK : 0 ≤ 2 * (a₁ : ℝ) * (Real.log ω + 5) / q := by
      have : 0 ≤ Real.log ω + 5 := by linarith
      positivity
    refine (mul_le_mul_of_nonneg_right hsum hK).trans ?_
    have h1 : 8 * (a₁ : ℝ) * C ≤ q * ε := (div_le_iff₀ hε).mp hqbig
    have h2 : C * (2 * (a₁ : ℝ) * (Real.log ω + 5) / q) ≤ ε / 4 * (Real.log ω + 5) := by
      rw [← mul_div_assoc, div_le_iff₀ hq0]
      have h3 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ Real.log ω + 5)
      nlinarith [h3]
    have h4 := mul_le_mul_of_nonneg_left (by linarith : Real.log ω + 5 ≤ 2 * Real.log ω)
      (by positivity : 0 ≤ ε / 4)
    linarith
  refine (norm_add_le _ _).trans ?_
  linarith

end ErdosDiscrepancy.Impl.LogAveragedElliott.CMReduction.Main
