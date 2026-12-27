import Mathlib
import ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.Preliminaries
import ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.Halasz
import SelbergSieve.Impl.GreenTao.ChenCount.TripleAmbient.Mertens

/-!
# The large-deficit case of Proposition 2.1 (Tao, `arXiv:1509.05422v4`)

If the nonnegative multiplicative function `f ≤ 1` has a large prime deficit
`S_x`, then the logarithmically weighted linear-form sum
`∑_{x/ω < n ≤ x} f(an+b)/n` is at most `ε log ω`.
-/

noncomputable section

open scoped Classical BigOperators

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux

/-- Proposition 2.1(v): the weighted linear-form bound in the large deficit case.
The threshold `A₀` depends only on `a`, `b`, `ε`. -/
def HalaszLinearStatement : Prop :=
  ∀ (a : ℕ), 1 ≤ a → ∀ (b : ℤ) (ε : ℝ), 0 < ε →
    ∃ A₀ : ℝ, 1 < A₀ ∧ ∀ x ω : ℝ, A₀ ≤ ω → ω ≤ x →
      ∀ f : ℕ → ℝ, IsMultiplicativeReal f → (∀ n : ℕ, 1 ≤ n → 0 ≤ f n ∧ f n ≤ 1) →
        A₀ ≤ primeRecipDeficit f x →
        ∑ n ∈ Finset.Ioc ⌊x / ω⌋₊ ⌊x⌋₊, evalPosReal f ((a : ℤ) * (n : ℤ) + b) / (n : ℝ)
          ≤ ε * Real.log ω

/-- A large deficit at `x` persists at all scales `t ≥ x^{1/A}`. -/
private lemma halaszLinear_deficit_ge {CM A x t : ℝ} {f : ℕ → ℝ}
    (hf01 : ∀ n : ℕ, 1 ≤ n → 0 ≤ f n ∧ f n ≤ 1) (hCM : 0 < CM)
    (hM : ∀ a b : ℝ, 2 ≤ a → a ≤ b →
      |∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) -
          Real.log (Real.log b / Real.log a)| ≤ CM / Real.log a)
    (hA0 : 0 < A) (hA : Real.log A + CM / Real.log 2 ≤ A / 2)
    (hS : A ≤ primeRecipDeficit f x) (hx : 2 ≤ x) (ht : 2 ≤ t)
    (htx : Real.log x / A ≤ Real.log t) :
    A / 2 ≤ primeRecipDeficit f t := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA1 : A / 2 ≤ A := by linarith
  rcases le_total x t with h | h
  · refine hA1.trans (hS.trans ?_)
    unfold primeRecipDeficit
    refine Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right (Nat.floor_le_floor h)))
      (fun p hp _ => ?_)
    rw [Finset.mem_filter] at hp
    have := (hf01 p hp.2.one_lt.le).2
    exact div_nonneg (by linarith) (Nat.cast_nonneg p)
  · have h2t : 2 ≤ ⌊t⌋₊ := Nat.le_floor (by exact_mod_cast ht)
    have htx' : ⌊t⌋₊ ≤ ⌊x⌋₊ := Nat.floor_le_floor h
    have hsplit : Finset.Icc 2 ⌊x⌋₊ = Finset.Icc 2 ⌊t⌋₊ ∪ Finset.Ioc ⌊t⌋₊ ⌊x⌋₊ := by
      ext p
      simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
      omega
    have hdisj : Disjoint ((Finset.Icc 2 ⌊t⌋₊).filter Nat.Prime)
        ((Finset.Ioc ⌊t⌋₊ ⌊x⌋₊).filter Nat.Prime) := by
      refine Finset.disjoint_filter_filter ?_
      rw [Finset.disjoint_left]
      intro p hp hp'
      rw [Finset.mem_Icc] at hp
      rw [Finset.mem_Ioc] at hp'
      omega
    have hle : primeRecipDeficit f x ≤ primeRecipDeficit f t +
        ∑ p ∈ (Finset.Ioc ⌊t⌋₊ ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
      unfold primeRecipDeficit
      rw [hsplit, Finset.filter_union, Finset.sum_union hdisj]
      refine add_le_add le_rfl (Finset.sum_le_sum fun p hp => ?_)
      rw [Finset.mem_filter] at hp
      have := (hf01 p hp.2.one_lt.le).1
      exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg p)
    have hlogt : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht
    have hlogt0 : 0 < Real.log t := lt_of_lt_of_le hlog2 hlogt
    have hlogx0 : 0 < Real.log x := Real.log_pos (by linarith)
    have h1 := (abs_le.1 (hM t x ht h)).2
    have h2 : CM / Real.log t ≤ CM / Real.log 2 :=
      div_le_div_of_nonneg_left hCM.le hlog2 hlogt
    have h3 : Real.log (Real.log x / Real.log t) ≤ Real.log A := by
      refine Real.log_le_log (div_pos hlogx0 hlogt0) ?_
      rw [div_le_iff₀ hlogt0]
      rw [div_le_iff₀ hA0] at htx
      linarith
    linarith

/-- Dyadic summation of a mean-value bound. -/
private lemma halaszLinear_dyadic {f : ℕ → ℝ} (hf0 : ∀ n : ℕ, 1 ≤ n → 0 ≤ f n) {δ : ℝ}
    {N : ℕ} (hN : 1 ≤ N)
    (hmean : ∀ M : ℕ, N ≤ M → (1 / (M : ℝ)) * ∑ n ∈ Finset.Icc 1 M, f n ≤ δ) (J : ℕ) :
    ∑ m ∈ Finset.Ioc N (2 ^ J * N), f m / (m : ℝ) ≤ J * (2 * δ) := by
  induction J with
  | zero => simp
  | succ J ih =>
    have h1 : N ≤ 2 ^ J * N := Nat.le_mul_of_pos_left N (by positivity)
    have h2 : 2 ^ (J + 1) * N = 2 * (2 ^ J * N) := by rw [pow_succ]; ring
    obtain ⟨M, hM⟩ : ∃ M, M = 2 ^ J * N := ⟨_, rfl⟩
    rw [h2, ← hM]
    rw [← hM] at ih h1
    have hM0 : 0 < M := by omega
    have hMr : (0 : ℝ) < M := by exact_mod_cast hM0
    rw [← Finset.sum_Ioc_consecutive (fun m : ℕ => f m / (m : ℝ)) h1
      (by omega : M ≤ 2 * M)]
    have hblock : ∑ m ∈ Finset.Ioc M (2 * M), f m / (m : ℝ) ≤ 2 * δ := by
      have hstep : ∑ m ∈ Finset.Ioc M (2 * M), f m / (m : ℝ) ≤
          (∑ n ∈ Finset.Icc 1 (2 * M), f n) / M := by
        rw [Finset.sum_div]
        have hsub : Finset.Ioc M (2 * M) ⊆ Finset.Icc 1 (2 * M) := by
          intro m hm
          rw [Finset.mem_Ioc] at hm
          rw [Finset.mem_Icc]
          omega
        refine (Finset.sum_le_sum fun m hm => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun m hm _ => ?_)
        · rw [Finset.mem_Ioc] at hm
          exact div_le_div_of_nonneg_left (hf0 m (by omega)) hMr (by exact_mod_cast hm.1.le)
        · rw [Finset.mem_Icc] at hm
          exact div_nonneg (hf0 m hm.1) hMr.le
      have h3 := hmean (2 * M) (by omega)
      have h4 : (∑ n ∈ Finset.Icc 1 (2 * M), f n) / M =
          2 * ((1 / ((2 * M : ℕ) : ℝ)) * ∑ n ∈ Finset.Icc 1 (2 * M), f n) := by
        push_cast
        field_simp
        ring
      linarith
    push_cast
    linarith

set_option maxHeartbeats 1000000 in
theorem halaszLinearBound : HalaszLinearStatement := by
  intro a ha b ε hε
  obtain ⟨C, hC, hH⟩ := halaszNonneg
  obtain ⟨CM, hCM, hM⟩ := Selberg.mertens_prime_reciprocal_interval
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = b.natAbs := ⟨_, rfl⟩
  obtain ⟨δ0, hδ0⟩ : ∃ δ0 : ℝ, δ0 = ε / (12 * (a + 1)) := ⟨_, rfl⟩
  have hδ0pos : 0 < δ0 := by rw [hδ0]; positivity
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = (4 * C / δ0) ^ 2 := ⟨_, rfl⟩
  have hU0 : 0 < U := by
    rw [hU]
    exact pow_pos (div_pos (by linarith) hδ0pos) 2
  obtain ⟨T0, hT0⟩ : ∃ T : ℝ, T = max 16 (Real.exp U) := ⟨_, rfl⟩
  have hT16 : 16 ≤ T0 := hT0 ▸ le_max_left _ _
  have hTU : U ≤ Real.log T0 := by
    have : Real.exp U ≤ T0 := hT0 ▸ le_max_right _ _
    have h := Real.log_le_log (Real.exp_pos U) this
    rwa [Real.log_exp] at h
  have hlogT0 : 0 ≤ Real.log T0 := hU0.le.trans hTU
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 * B + (a + 1) * (1 + Real.log 2 + Real.log T0 +
      Real.log 4 + 2 * δ0 * (3 / 2 * Real.log (4 * (a + 1)) + 1)) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = max 64 (max (4 * (CM / Real.log 2))
      (max (1 + 4 * (a + 1) / ε) (max (16 * C / δ0) (Real.exp (2 * K / ε))))) := ⟨_, rfl⟩
  have hA64 : 64 ≤ A := hA ▸ le_max_left _ _
  have hACM : 4 * (CM / Real.log 2) ≤ A :=
    hA ▸ le_trans (le_max_left _ _) (le_max_right _ _)
  have hAε : 1 + 4 * (a + 1) / ε ≤ A :=
    hA ▸ le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hAC : 16 * C / δ0 ≤ A :=
    hA ▸ le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hAK : Real.exp (2 * K / ε) ≤ A :=
    hA ▸ le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hA0 : 0 < A := by linarith
  have hAdef : Real.log A + CM / Real.log 2 ≤ A / 2 := by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hA0)
    rw [Real.log_sqrt hA0.le] at h1
    have h2 : 8 ≤ Real.sqrt A := by
      rw [show (8 : ℝ) = Real.sqrt 64 by
        rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hA64
    have h3 : 8 * Real.sqrt A ≤ A := by
      have := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg A)
      rwa [Real.mul_self_sqrt hA0.le] at this
    linarith
  refine ⟨A, by linarith, ?_⟩
  intro x ω hω hωx f hf hf01 hS
  have hf0 : ∀ n : ℕ, 1 ≤ n → 0 ≤ f n := fun n hn => (hf01 n hn).1
  have hω0 : 0 < ω := by linarith
  have hx0 : 0 < x := by linarith
  have hx2 : 2 ≤ x := by linarith
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log ω := ⟨_, rfl⟩
  rw [← hL]
  have hLK : 2 * K / ε ≤ L := by
    have h := Real.log_le_log (Real.exp_pos _) (hAK.trans hω)
    rwa [Real.log_exp, ← hL] at h
  have hL0 : 0 ≤ L := hL ▸ Real.log_nonneg (by linarith)
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = x ^ (1 / A) := ⟨_, rfl⟩
  have hz0 : 0 < z := hz ▸ Real.rpow_pos_of_pos hx0 _
  have hlogz : Real.log z = Real.log x / A := by
    rw [hz, Real.log_rpow hx0]; ring
  obtain ⟨M0, hM0⟩ : ∃ M : ℕ, M = ⌊x / (2 * ω)⌋₊ := ⟨_, rfl⟩
  obtain ⟨M1, hM1⟩ : ∃ M : ℕ, M = ⌊((a : ℝ) + 1) * x⌋₊ := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = max M0 ⌈max T0 z⌉₊ := ⟨_, rfl⟩
  have hNTz : max T0 z ≤ (N : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast (hN ▸ le_max_right _ _ : ⌈max T0 z⌉₊ ≤ N))
  have hNT : T0 ≤ (N : ℝ) := le_trans (le_max_left _ _) hNTz
  have hNz : z ≤ (N : ℝ) := le_trans (le_max_right _ _) hNTz
  have hN16 : (16 : ℝ) ≤ N := hT16.trans hNT
  have hNnat : 16 ≤ N := by exact_mod_cast hN16
  have hM0N : M0 ≤ N := hN ▸ le_max_left _ _
  -- the mean value bound at all scales beyond `N`
  have hmean : ∀ M : ℕ, N ≤ M → (1 / (M : ℝ)) * ∑ n ∈ Finset.Icc 1 M, f n ≤ δ0 := by
    intro M hNM
    have hNMr : (N : ℝ) ≤ M := by exact_mod_cast hNM
    have hM16 : (16 : ℝ) ≤ M := hN16.trans hNMr
    have h := hH f hf hf01 (M : ℝ) hM16
    rw [Nat.floor_natCast] at h
    have hlogM : U ≤ Real.log M :=
      hTU.trans (Real.log_le_log (by linarith) (hNT.trans hNMr))
    have hlogzM : Real.log x / A ≤ Real.log M :=
      hlogz ▸ Real.log_le_log hz0 (hNz.trans hNMr)
    have hSM : A / 2 ≤ primeRecipDeficit f (M : ℝ) :=
      halaszLinear_deficit_ge hf01 hCM hM hA0 hAdef hS hx2 (by linarith) hlogzM
    obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = primeRecipDeficit f (M : ℝ) := ⟨_, rfl⟩
    rw [← hSdef] at h hSM
    have hS0 : 0 ≤ S := le_trans (by linarith) hSM
    have hpart1 : (S + 1) * Real.exp (-S) ≤ 8 / A := by
      have h1 : S + 1 ≤ 2 * Real.exp (S / 2) := by
        have := Real.add_one_le_exp (S / 2)
        linarith
      have h2 : (S + 1) * Real.exp (-S) ≤ 2 * Real.exp (-(S / 2)) := by
        refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans (le_of_eq ?_)
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
      have h3 : Real.exp (-(S / 2)) ≤ Real.exp (-(A / 4)) :=
        Real.exp_le_exp.2 (by linarith)
      have h4 : Real.exp (-(A / 4)) ≤ 4 / A := by
        have h5 : A / 4 ≤ Real.exp (A / 4) := by
          have := Real.add_one_le_exp (A / 4)
          linarith
        rw [Real.exp_neg]
        refine (inv_anti₀ (by linarith) h5).trans (le_of_eq ?_)
        rw [inv_div]
      calc (S + 1) * Real.exp (-S) ≤ 2 * Real.exp (-(S / 2)) := h2
        _ ≤ 2 * (4 / A) := by linarith
        _ = 8 / A := by ring
    have hpart2 : Real.log (Real.log M) / Real.log M ≤ δ0 / (2 * C) := by
      obtain ⟨u, hu⟩ : ∃ u : ℝ, u = Real.log M := ⟨_, rfl⟩
      rw [← hu] at hlogM ⊢
      have hu0 : 0 < u := lt_of_lt_of_le hU0 hlogM
      have hsu : 0 < Real.sqrt u := Real.sqrt_pos.2 hu0
      have h1 := Real.log_le_sub_one_of_pos hsu
      rw [Real.log_sqrt hu0.le] at h1
      have h2 : 4 * C / δ0 ≤ Real.sqrt u := by
        have h3 : 0 ≤ 4 * C / δ0 := (div_pos (by linarith) hδ0pos).le
        rw [← Real.sqrt_sq h3]
        exact Real.sqrt_le_sqrt (hU ▸ hlogM)
      have h4 : 4 * C ≤ δ0 * Real.sqrt u := by
        rw [div_le_iff₀ hδ0pos] at h2
        linarith
      rw [div_le_div_iff₀ hu0 (by linarith)]
      have h5 : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu0.le
      calc Real.log u * (2 * C) ≤ (2 * Real.sqrt u) * (2 * C) :=
            mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        _ = Real.sqrt u * (4 * C) := by ring
        _ ≤ Real.sqrt u * (δ0 * Real.sqrt u) := mul_le_mul_of_nonneg_left h4 hsu.le
        _ = δ0 * (Real.sqrt u * Real.sqrt u) := by ring
        _ = δ0 * u := by rw [h5]
    have hC1 : C * (8 / A) ≤ δ0 / 2 := by
      rw [mul_div_assoc', div_le_iff₀ hA0]
      rw [div_le_iff₀ hδ0pos] at hAC
      linarith
    have hC2 : C * (δ0 / (2 * C)) = δ0 / 2 := by
      field_simp
      ring
    refine h.trans ?_
    calc C * ((S + 1) * Real.exp (-S) + Real.log (Real.log M) / Real.log M)
        ≤ C * (8 / A + δ0 / (2 * C)) :=
          mul_le_mul_of_nonneg_left (add_le_add hpart1 hpart2) hC.le
      _ = C * (8 / A) + C * (δ0 / (2 * C)) := by ring
      _ ≤ δ0 := by rw [hC2]; linarith
  -- small scales
  have hsmall : ∑ m ∈ Finset.Ioc M0 N, f m / (m : ℝ) ≤
      1 + Real.log 2 + Real.log T0 + (Real.log 4 + L) / (A - 1) := by
    have hA1 : 0 < A - 1 := by linarith
    have hrest : 0 ≤ (Real.log 4 + L) / (A - 1) :=
      div_nonneg (add_nonneg (Real.log_nonneg (by norm_num)) hL0) hA1.le
    have hlog2' := hlog2.le
    rcases eq_or_lt_of_le hM0N with heq | hlt
    · rw [heq, Finset.Ioc_self, Finset.sum_empty]
      linarith
    have h1 : ∑ m ∈ Finset.Ioc M0 N, f m / (m : ℝ) ≤ 1 + Real.log N := by
      have hsub : Finset.Ioc M0 N ⊆ Finset.Icc 1 N := by
        intro m hm
        rw [Finset.mem_Ioc] at hm
        rw [Finset.mem_Icc]
        omega
      have h2 : ∑ m ∈ Finset.Ioc M0 N, f m / (m : ℝ) ≤ ∑ m ∈ Finset.Icc 1 N, ((m : ℝ))⁻¹ := by
        refine (Finset.sum_le_sum fun m hm => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ =>
            inv_nonneg.2 (Nat.cast_nonneg m))
        rw [Finset.mem_Ioc] at hm
        rw [inv_eq_one_div]
        exact div_le_div_of_nonneg_right (hf01 m (by omega)).2 (Nat.cast_nonneg m)
      have h3 : ((harmonic N : ℚ) : ℝ) = ∑ m ∈ Finset.Icc 1 N, ((m : ℝ))⁻¹ := by
        rw [harmonic_eq_sum_Icc]
        push_cast
        rfl
      rw [← h3] at h2
      exact h2.trans (harmonic_le_one_add_log N)
    have hNceil : N = ⌈max T0 z⌉₊ := by omega
    have hmax0 : 0 ≤ max T0 z := le_trans (by linarith) (le_max_left T0 z)
    have hNlt : (N : ℝ) < max T0 z + 1 := hNceil ▸ Nat.ceil_lt_add_one hmax0
    have hN0 : (0 : ℝ) < N := by linarith
    rcases le_or_lt z T0 with hzT | hzT
    · rw [max_eq_left hzT] at hNlt
      have h2 : Real.log N ≤ Real.log 2 + Real.log T0 := by
        rw [← Real.log_mul (by norm_num) (by linarith)]
        exact Real.log_le_log hN0 (by linarith)
      linarith
    · rw [max_eq_right hzT.le] at hNlt
      have h2 : Real.log N ≤ Real.log 2 + Real.log z := by
        rw [← Real.log_mul (by norm_num) hz0.ne']
        exact Real.log_le_log hN0 (by linarith)
      have h3 : x < 4 * ω * z := by
        have h4 : x / (2 * ω) < (M0 : ℝ) + 1 := hM0 ▸ Nat.lt_floor_add_one _
        have h5 : (M0 : ℝ) + 1 ≤ N := by exact_mod_cast hlt
        have h6 : x / (2 * ω) < 2 * z := by linarith only [h4, h5, hNlt, hzT, hT16]
        rw [div_lt_iff₀ (by linarith)] at h6
        linarith
      have h7 : Real.log x < Real.log 4 + L + Real.log x / A := by
        have h8 := Real.log_lt_log hx0 h3
        rwa [Real.log_mul (by positivity) hz0.ne',
          Real.log_mul (by norm_num) hω0.ne', ← hL, hlogz] at h8
      have h9 : Real.log z ≤ (Real.log 4 + L) / (A - 1) := by
        rw [le_div_iff₀ hA1, hlogz]
        have h10 : Real.log x / A * (A - 1) = Real.log x - Real.log x / A := by
          field_simp
          ring
        linarith
      linarith
  -- large scales
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, J = Nat.log 2 (M1 / N) + 1 := ⟨_, rfl⟩
  have hbig : ∑ m ∈ Finset.Ioc N M1, f m / (m : ℝ) ≤ J * (2 * δ0) := by
    have hMJ : M1 ≤ 2 ^ J * N := by
      have h1 : M1 / N < 2 ^ J := hJ ▸ Nat.lt_pow_succ_log_self one_lt_two _
      exact ((Nat.div_lt_iff_lt_mul (by omega)).1 h1).le
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right hMJ)
      fun m hm _ => ?_).trans (halaszLinear_dyadic hf0 (by omega) hmean J)
    rw [Finset.mem_Ioc] at hm
    exact div_nonneg (hf0 m (by omega)) (Nat.cast_nonneg m)
  have hJle : (J : ℝ) ≤ 3 / 2 * (Real.log (4 * (a + 1)) + L) + 1 := by
    have hpos : (1 : ℝ) ≤ 4 * (a + 1) * ω := by
      have : (1 : ℝ) * 1 ≤ 4 * (a + 1) * ω :=
        mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
      linarith
    have h1 : (2 : ℝ) ^ Nat.log 2 (M1 / N) ≤ 4 * (a + 1) * ω := by
      rcases Nat.eq_zero_or_pos (M1 / N) with h0 | h0
      · rw [h0, Nat.log_zero_right, pow_zero]
        exact hpos
      have h2 : 2 ^ Nat.log 2 (M1 / N) ≤ M1 / N := Nat.pow_log_le_self 2 (by omega)
      have h3 : 2 ^ Nat.log 2 (M1 / N) * N ≤ M1 :=
        (Nat.mul_le_mul_right N h2).trans (Nat.div_mul_le_self M1 N)
      have h4 : (2 : ℝ) ^ Nat.log 2 (M1 / N) * N ≤ M1 := by exact_mod_cast h3
      have h5 : (M1 : ℝ) ≤ ((a : ℝ) + 1) * x := hM1 ▸ Nat.floor_le (by positivity)
      have h6 : x / (4 * ω) ≤ N := by
        have h7 : x / (2 * ω) < (M0 : ℝ) + 1 := hM0 ▸ Nat.lt_floor_add_one _
        have h8 : (M0 : ℝ) ≤ N := by exact_mod_cast hM0N
        have h9 : x / (4 * ω) = x / (2 * ω) / 2 := by ring
        rw [h9]
        linarith
      have h10 : x ≤ 4 * ω * N := by
        rw [div_le_iff₀ (by linarith)] at h6
        linarith
      have hN0 : (0 : ℝ) < N := by linarith
      refine le_of_mul_le_mul_right ?_ hN0
      calc (2 : ℝ) ^ Nat.log 2 (M1 / N) * N ≤ ((a : ℝ) + 1) * x := h4.trans h5
        _ ≤ ((a : ℝ) + 1) * (4 * ω * N) := mul_le_mul_of_nonneg_left h10 (by positivity)
        _ = 4 * (a + 1) * ω * N := by ring
    have h11 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow, Real.log_mul (by positivity) hω0.ne', ← hL] at h11
    have h12 : (2 / 3 : ℝ) ≤ Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    have h13 : (Nat.log 2 (M1 / N) : ℝ) * (2 / 3) ≤
        (Nat.log 2 (M1 / N) : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left h12 (Nat.cast_nonneg _)
    rw [hJ]
    push_cast
    linarith
  -- reduction to a sum over values of the linear form
  have hred : ∑ n ∈ Finset.Ioc ⌊x / ω⌋₊ ⌊x⌋₊, evalPosReal f ((a : ℤ) * (n : ℤ) + b) / (n : ℝ)
      ≤ 2 * B + (a + 1) * ∑ m ∈ Finset.Ioc M0 M1, f m / (m : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ioc ⌊x / ω⌋₊ ⌊x⌋₊) (fun n => n ≤ 2 * B)]
    refine add_le_add ?_ ?_
    · have h1 : ∀ n ∈ (Finset.Ioc ⌊x / ω⌋₊ ⌊x⌋₊).filter (fun n => n ≤ 2 * B),
          evalPosReal f ((a : ℤ) * (n : ℤ) + b) / (n : ℝ) ≤ 1 := by
        intro n hn
        rw [Finset.mem_filter, Finset.mem_Ioc] at hn
        have hn1 : 1 ≤ n := by omega
        have h2 : evalPosReal f ((a : ℤ) * (n : ℤ) + b) ≤ 1 := by
          unfold evalPosReal
          split
          · exact (hf01 _ (by omega)).2
          · exact zero_le_one
        rw [div_le_one (by exact_mod_cast hn1)]
        exact h2.trans (by exact_mod_cast hn1)
      refine (Finset.sum_le_sum h1).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      have h3 : (Finset.Ioc ⌊x / ω⌋₊ ⌊x⌋₊).filter (fun n => n ≤ 2 * B) ⊆
          Finset.Icc 1 (2 * B) := by
        intro n hn
        rw [Finset.mem_filter, Finset.mem_Ioc] at hn
        rw [Finset.mem_Icc]
        omega
      have h4 := Finset.card_le_card h3
      rw [Nat.card_Icc] at h4
      have h5 : ((Finset.Ioc ⌊x / ω⌋₊ ⌊x⌋₊).filter (fun n => n ≤ 2 * B)).card ≤ 2 * B := by
        omega
      exact_mod_cast h5
    · obtain ⟨I, hI⟩ : ∃ I : Finset ℕ,
          I = (Finset.Ioc ⌊x / ω⌋₊ ⌊x⌋₊).filter (fun n => ¬ n ≤ 2 * B) := ⟨_, rfl⟩
      rw [← hI]
      obtain ⟨φ, hφ⟩ : ∃ φ : ℕ → ℕ, φ = fun n : ℕ => ((a : ℤ) * (n : ℤ) + b).toNat :=
        ⟨_, rfl⟩
      have hfacts : ∀ n ∈ I, ((φ n : ℕ) : ℤ) = (a : ℤ) * (n : ℤ) + b ∧ n < 2 * φ n ∧
          φ n ≤ (a + 1) * n ∧ M0 < φ n ∧ φ n ≤ M1 ∧ 1 ≤ n := by
        intro n hn
        rw [hI, Finset.mem_filter, Finset.mem_Ioc] at hn
        obtain ⟨⟨h1, h2⟩, h3⟩ := hn
        have han : (n : ℤ) ≤ (a : ℤ) * (n : ℤ) := by
          have : (1 : ℤ) * (n : ℤ) ≤ (a : ℤ) * (n : ℤ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast ha) (Int.natCast_nonneg n)
          simpa using this
        have hbB : -(B : ℤ) ≤ b ∧ b ≤ (B : ℤ) := by omega
        have hpos : (0 : ℤ) ≤ (a : ℤ) * (n : ℤ) + b := by omega
        have hφn : ((φ n : ℕ) : ℤ) = (a : ℤ) * (n : ℤ) + b := by
          rw [hφ]
          exact Int.toNat_of_nonneg hpos
        have hlt : n < 2 * φ n := by
          have : (n : ℤ) < 2 * ((φ n : ℕ) : ℤ) := by rw [hφn]; omega
          exact_mod_cast this
        have hle : φ n ≤ (a + 1) * n := by
          have : ((φ n : ℕ) : ℤ) ≤ ((a : ℤ) + 1) * (n : ℤ) := by
            rw [hφn, add_mul, one_mul]; omega
          exact_mod_cast this
        have hnx : x / ω < n := (Nat.floor_lt (div_nonneg hx0.le hω0.le)).1 h1
        have hnle : (n : ℝ) ≤ x := le_trans (by exact_mod_cast h2) (Nat.floor_le hx0.le)
        have hM0lt : M0 < φ n := by
          rw [hM0, Nat.floor_lt (div_nonneg hx0.le (by linarith))]
          have h4 : (n : ℝ) < 2 * (φ n : ℝ) := by exact_mod_cast hlt
          have h5 : x / (2 * ω) = x / ω / 2 := by ring
          rw [h5]
          linarith
        have hM1le : φ n ≤ M1 := by
          rw [hM1]
          refine Nat.le_floor ?_
          have h4 : (φ n : ℝ) ≤ ((a : ℝ) + 1) * n := by exact_mod_cast hle
          exact h4.trans (mul_le_mul_of_nonneg_left hnle (by positivity))
        exact ⟨hφn, hlt, hle, hM0lt, hM1le, by omega⟩
      have hinj : Set.InjOn φ I := by
        intro m hm n hn h
        have h1 := (hfacts m hm).1
        have h2 := (hfacts n hn).1
        rw [h] at h1
        have h3 : (a : ℤ) * (m : ℤ) = (a : ℤ) * (n : ℤ) := by omega
        have h4 : (a : ℤ) ≠ 0 := by
          have : (1 : ℤ) ≤ a := by exact_mod_cast ha
          omega
        exact_mod_cast mul_left_cancel₀ h4 h3
      have hterm : ∀ n ∈ I, evalPosReal f ((a : ℤ) * (n : ℤ) + b) / (n : ℝ) ≤
          (a + 1) * (f (φ n) / (φ n : ℝ)) := by
        intro n hn
        obtain ⟨h1, h2, h3, _, _, h6⟩ := hfacts n hn
        have hφ1 : 1 ≤ φ n := by omega
        rw [← h1, evalPosReal_natCast f hφ1, mul_div_assoc', div_le_div_iff₀
          (by exact_mod_cast h6) (by exact_mod_cast hφ1)]
        have h7 : (φ n : ℝ) ≤ ((a : ℝ) + 1) * n := by exact_mod_cast h3
        have h8 := mul_le_mul_of_nonneg_left h7 (hf0 _ hφ1)
        linarith
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.mul_sum, ← Finset.sum_image (f := fun m : ℕ => f m / (m : ℝ)) hinj]
      refine mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun m hm _ => ?_) (by positivity)
      · intro m hm
        rw [Finset.mem_image] at hm
        obtain ⟨n, hn, rfl⟩ := hm
        obtain ⟨_, _, _, h4, h5, _⟩ := hfacts n hn
        exact Finset.mem_Ioc.2 ⟨h4, h5⟩
      · rw [Finset.mem_Ioc] at hm
        exact div_nonneg (hf0 m (by omega)) (Nat.cast_nonneg m)
  -- assembly
  have hsplit : ∑ m ∈ Finset.Ioc M0 M1, f m / (m : ℝ) ≤
      ∑ m ∈ Finset.Ioc M0 N, f m / (m : ℝ) + ∑ m ∈ Finset.Ioc N M1, f m / (m : ℝ) := by
    have hnn : ∀ m ∈ Finset.Ioc M0 (max N M1), 0 ≤ f m / (m : ℝ) := by
      intro m hm
      rw [Finset.mem_Ioc] at hm
      exact div_nonneg (hf0 m (by omega)) (Nat.cast_nonneg m)
    rcases le_total N M1 with h | h
    · rw [Finset.sum_Ioc_consecutive (fun m : ℕ => f m / (m : ℝ)) hM0N h]
    · rw [Finset.Ioc_eq_empty_of_le h, Finset.sum_empty, add_zero]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right h)
        fun m hm _ => ?_
      exact hnn m (by rw [max_eq_left h]; exact hm)
  have htotal : ∑ m ∈ Finset.Ioc M0 M1, f m / (m : ℝ) ≤
      1 + Real.log 2 + Real.log T0 + (Real.log 4 + L) / (A - 1) +
        (3 / 2 * (Real.log (4 * (a + 1)) + L) + 1) * (2 * δ0) := by
    have h1 : (J : ℝ) * (2 * δ0) ≤
        (3 / 2 * (Real.log (4 * (a + 1)) + L) + 1) * (2 * δ0) :=
      mul_le_mul_of_nonneg_right hJle (by linarith)
    linarith only [hsplit, hsmall, hbig, h1]
  have hfrac : (a + 1) * ((Real.log 4 + L) / (A - 1)) ≤
      (a + 1) * Real.log 4 + ε / 4 * L := by
    have hA1 : 0 < A - 1 := by linarith
    have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have h1 : Real.log 4 / (A - 1) ≤ Real.log 4 := by
      rw [div_le_iff₀ hA1]
      exact le_mul_of_one_le_right hlog4 (by linarith)
    have h2 : (a + 1) / (A - 1) ≤ ε / 4 := by
      rw [div_le_iff₀ hA1]
      have h3 : 4 * (a + 1) / ε ≤ A - 1 := by linarith
      rw [div_le_iff₀ hε] at h3
      linarith
    have h4 : (a + 1) * ((Real.log 4 + L) / (A - 1)) =
        (a + 1) * (Real.log 4 / (A - 1)) + (a + 1) / (A - 1) * L := by ring
    rw [h4]
    exact add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
      (mul_le_mul_of_nonneg_right h2 hL0)
  have hδε : (a + 1) * (3 * δ0) = ε / 4 := by
    have : (a : ℝ) + 1 ≠ 0 := by positivity
    rw [hδ0]
    field_simp
    ring
  have hKL : K ≤ ε / 2 * L := by
    rw [div_le_iff₀ hε] at hLK
    linarith
  have hfinal := hred.trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left htotal (show (0 : ℝ) ≤ a + 1 by positivity)))
  refine hfinal.trans ?_
  have hexpand : 2 * (B : ℝ) + (a + 1) * (1 + Real.log 2 + Real.log T0 +
        (Real.log 4 + L) / (A - 1) +
        (3 / 2 * (Real.log (4 * (a + 1)) + L) + 1) * (2 * δ0)) =
      2 * B + (a + 1) * (1 + Real.log 2 + Real.log T0 +
        2 * δ0 * (3 / 2 * Real.log (4 * (a + 1)) + 1)) +
      (a + 1) * ((Real.log 4 + L) / (A - 1)) + (a + 1) * (3 * δ0) * L := by ring
  have hKexp : K = 2 * B + (a + 1) * (1 + Real.log 2 + Real.log T0 +
      2 * δ0 * (3 / 2 * Real.log (4 * (a + 1)) + 1)) + (a + 1) * Real.log 4 := by
    rw [hK]; ring
  rw [hexpand, hδε]
  linarith only [hKexp, hKL, hfrac]

end ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux
