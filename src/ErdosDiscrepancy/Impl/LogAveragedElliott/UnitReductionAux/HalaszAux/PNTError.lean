import Mathlib
import SelbergSieve.Impl.GreenTao.ChenCount.SiftedLower.BFI.SiegelWalfisz.MoebiusAP.Main

/-!
# Prime number theorem with an explicit error term

`ψ(x) = x + O(x / log² x)`, used in Granville–Soundararajan, Lemmas 2.1 and 3.2.

The input is the Siegel–Walfisz bound for the Möbius function
(`Selberg.siegel_walfisz_moebius_ap`, taken with modulus `1`), which gives
`∑_{n ≤ X} μ(n) ≪ X / log³ X`.  The passage to `ψ` is the classical hyperbola argument applied to
`Λ - 1 = μ * (log - τ + 2γ) - 2γ δ`, where `τ = ζ * ζ` is the divisor function.
-/

noncomputable section

open scoped Classical BigOperators
open ArithmeticFunction Filter

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux

/-- The prime number theorem in the form `|ψ(x) - x| ≤ C x / log² x` for `x ≥ 3`. -/
def HalaszPNTErrorStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 3 ≤ x →
    |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n) - x|
      ≤ C * x / (Real.log x) ^ 2

namespace PNTError

/-! ### Sums over the region under a hyperbola -/

/-- The pairs of positive integers with product at most `N`. -/
def hyp (N : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter (fun p => p.1 * p.2 ≤ N)

lemma mem_hyp {N d m : ℕ} : (d, m) ∈ hyp N ↔ 1 ≤ d ∧ 1 ≤ m ∧ d * m ≤ N := by
  simp only [hyp, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨h1, -⟩, h2, -⟩, h3⟩
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨⟨h1, ?_⟩, h2, ?_⟩, h3⟩
    · exact le_trans (Nat.le_mul_of_pos_right d h2) h3
    · exact le_trans (Nat.le_mul_of_pos_left m h1) h3

lemma sum_mul_eq_sum_hyp (f g : ArithmeticFunction ℝ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (f * g) n = ∑ p ∈ hyp N, f p.1 * g p.2 := by
  have key : ∀ n ∈ Finset.Icc 1 N, (f * g) n
      = ∑ p ∈ (hyp N).filter (fun p => p.1 * p.2 = n), f p.1 * g p.2 := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    rw [ArithmeticFunction.mul_apply]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext ⟨d, m⟩
    rw [Nat.mem_divisorsAntidiagonal, Finset.mem_filter, mem_hyp]
    constructor
    · rintro ⟨h1, h2⟩
      have h0 : d * m ≠ 0 := h1 ▸ h2
      rw [mul_ne_zero_iff] at h0
      exact ⟨⟨Nat.one_le_iff_ne_zero.mpr h0.1, Nat.one_le_iff_ne_zero.mpr h0.2,
        le_of_eq_of_le h1 hn.2⟩, h1⟩
    · rintro ⟨-, h⟩
      exact ⟨h, by omega⟩
  rw [Finset.sum_congr rfl key]
  refine Finset.sum_fiberwise_of_maps_to (fun p hp => ?_) _
  obtain ⟨d, m⟩ := p
  rw [mem_hyp] at hp
  rw [Finset.mem_Icc]
  exact ⟨Nat.mul_pos hp.1 hp.2.1, hp.2.2⟩

/-- The hyperbola decomposition. -/
lemma hyperbola (F : ℕ → ℕ → ℝ) (N K L : ℕ) (hKL : L * K ≤ N)
    (hcov : ∀ d m : ℕ, 1 ≤ d → 1 ≤ m → d * m ≤ N → d ≤ L ∨ m ≤ K) :
    ∑ p ∈ hyp N, F p.1 p.2
      = ∑ m ∈ Finset.Icc 1 K, ∑ d ∈ Finset.Icc 1 (N / m), F d m
        + ∑ d ∈ Finset.Icc 1 L, ∑ m ∈ Finset.Icc 1 (N / d), F d m
        - ∑ d ∈ Finset.Icc 1 L, ∑ m ∈ Finset.Icc 1 K, F d m := by
  have h1 : ∑ p ∈ (hyp N).filter (fun p => p.2 ≤ K), F p.1 p.2
      = ∑ m ∈ Finset.Icc 1 K, ∑ d ∈ Finset.Icc 1 (N / m), F d m := by
    refine Finset.sum_finset_product_right _ _ _ (fun p => ?_)
    obtain ⟨d, m⟩ := p
    simp only [Finset.mem_filter, mem_hyp, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hd, hm, h⟩, hmK⟩
      exact ⟨⟨hm, hmK⟩, hd, (Nat.le_div_iff_mul_le hm).mpr h⟩
    · rintro ⟨⟨hm, hmK⟩, hd, h⟩
      exact ⟨⟨hd, hm, (Nat.le_div_iff_mul_le hm).mp h⟩, hmK⟩
  have h2 : ∑ p ∈ (hyp N).filter (fun p => p.1 ≤ L), F p.1 p.2
      = ∑ d ∈ Finset.Icc 1 L, ∑ m ∈ Finset.Icc 1 (N / d), F d m := by
    refine Finset.sum_finset_product _ _ _ (fun p => ?_)
    obtain ⟨d, m⟩ := p
    simp only [Finset.mem_filter, mem_hyp, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hd, hm, h⟩, hdL⟩
      exact ⟨⟨hd, hdL⟩, hm, (Nat.le_div_iff_mul_le hd).mpr (by rwa [mul_comm])⟩
    · rintro ⟨⟨hd, hdL⟩, hm, h⟩
      have := (Nat.le_div_iff_mul_le hd).mp h
      exact ⟨⟨hd, hm, by rwa [mul_comm]⟩, hdL⟩
  have h3 : ∑ p ∈ (hyp N).filter (fun p => p.2 ≤ K) ∩ (hyp N).filter (fun p => p.1 ≤ L),
        F p.1 p.2 = ∑ d ∈ Finset.Icc 1 L, ∑ m ∈ Finset.Icc 1 K, F d m := by
    refine Finset.sum_finset_product _ _ _ (fun p => ?_)
    obtain ⟨d, m⟩ := p
    simp only [Finset.mem_inter, Finset.mem_filter, mem_hyp, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨hd, hm, -⟩, hmK⟩, -, hdL⟩
      exact ⟨⟨hd, hdL⟩, hm, hmK⟩
    · rintro ⟨⟨hd, hdL⟩, hm, hmK⟩
      have h : d * m ≤ N := le_trans (Nat.mul_le_mul hdL hmK) hKL
      exact ⟨⟨⟨hd, hm, h⟩, hmK⟩, ⟨hd, hm, h⟩, hdL⟩
  have hun : (hyp N).filter (fun p => p.2 ≤ K) ∪ (hyp N).filter (fun p => p.1 ≤ L) = hyp N := by
    ext ⟨d, m⟩
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro h
      have h' := mem_hyp.mp h
      rcases hcov d m h'.1 h'.2.1 h'.2.2 with hd | hm
      · exact Or.inr ⟨h, hd⟩
      · exact Or.inl ⟨h, hm⟩
  have key := Finset.sum_union_inter (s₁ := (hyp N).filter (fun p => p.2 ≤ K))
    (s₂ := (hyp N).filter (fun p => p.1 ≤ L)) (f := fun p => F p.1 p.2)
  rw [hun, h1, h2, h3] at key
  linarith

/-! ### The divisor function and `∑ log` -/

/-- The divisor function `τ = ζ * ζ`, real valued. -/
def tau : ArithmeticFunction ℝ :=
  (ArithmeticFunction.zeta : ArithmeticFunction ℝ) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)

lemma zeta_real_apply {n : ℕ} (hn : 1 ≤ n) :
    (ArithmeticFunction.zeta : ArithmeticFunction ℝ) n = 1 := by
  rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne (by omega), Nat.cast_one]

lemma tau_eq_card (n : ℕ) : tau n = (n.divisorsAntidiagonal.card : ℝ) := by
  rw [tau, ArithmeticFunction.mul_apply, Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Nat.mem_divisorsAntidiagonal] at hp
  have h0 : p.1 * p.2 ≠ 0 := hp.1 ▸ hp.2
  rw [mul_ne_zero_iff] at h0
  rw [zeta_real_apply (Nat.one_le_iff_ne_zero.mpr h0.1),
    zeta_real_apply (Nat.one_le_iff_ne_zero.mpr h0.2), Nat.cast_one, mul_one]

lemma sum_tau_eq_card_hyp (N : ℕ) : ∑ n ∈ Finset.Icc 1 N, tau n = ((hyp N).card : ℝ) := by
  rw [tau, sum_mul_eq_sum_hyp, Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨d, m⟩ := p
  rw [mem_hyp] at hp
  rw [zeta_real_apply hp.1, zeta_real_apply hp.2.1, Nat.cast_one, mul_one]

lemma card_hyp_eq (N : ℕ) :
    ((hyp N).card : ℝ)
      = 2 * ∑ m ∈ Finset.Icc 1 (Nat.sqrt N), ((N / m : ℕ) : ℝ) - (Nat.sqrt N : ℝ) ^ 2 := by
  set s := Nat.sqrt N with hs
  have hcov : ∀ d m : ℕ, 1 ≤ d → 1 ≤ m → d * m ≤ N → d ≤ s ∨ m ≤ s := by
    intro d m _ _ h
    by_contra hc
    push_neg at hc
    have h1 : (s + 1) * (s + 1) ≤ d * m := Nat.mul_le_mul hc.1 hc.2
    have h2 : N < (s + 1) * (s + 1) := Nat.lt_succ_sqrt N
    omega
  have h := hyperbola (fun _ _ => 1) N s s (Nat.sqrt_le N) hcov
  simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one] at h
  rw [h]
  ring

lemma abs_harmonic_sub (s : ℕ) (hs : 1 ≤ s) :
    0 ≤ (∑ i ∈ Finset.Icc 1 s, ((i : ℝ))⁻¹) - Real.log s - Real.eulerMascheroniConstant ∧
      (∑ i ∈ Finset.Icc 1 s, ((i : ℝ))⁻¹) - Real.log s - Real.eulerMascheroniConstant
        ≤ 1 / (s : ℝ) := by
  have hH : (harmonic s : ℝ) = ∑ i ∈ Finset.Icc 1 s, ((i : ℝ))⁻¹ := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    rfl
  have h1 := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant s
  have h2 := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' s
  have hs0 : s ≠ 0 := by omega
  rw [Real.eulerMascheroniSeq, hH] at h1
  rw [Real.eulerMascheroniSeq', if_neg hs0, hH] at h2
  have hsr : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have h3 : Real.log ((s : ℝ) + 1) - Real.log s ≤ 1 / (s : ℝ) := by
    rw [← Real.log_div (by positivity) hsr.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
    field_simp
  constructor <;> linarith

lemma abs_sum_tau_sub (N : ℕ) (hN : 1 ≤ N) :
    |∑ n ∈ Finset.Icc 1 N, tau n
        - ((N : ℝ) * Real.log N + (2 * Real.eulerMascheroniConstant - 1) * N)|
      ≤ 6 * Real.sqrt N := by
  set s := Nat.sqrt N with hs
  set r := Real.sqrt N with hr
  have hs1 : 1 ≤ s := by
    rw [hs, Nat.le_sqrt]
    omega
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hr0 : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hr2 : r ^ 2 = N := Real.sq_sqrt (by positivity)
  have hsr : (s : ℝ) ≤ r := by
    rw [hr]
    refine Real.le_sqrt_of_sq_le ?_
    have := Nat.sqrt_le' N
    rw [← hs] at this
    exact_mod_cast this
  have hrs : r < (s : ℝ) + 1 := by
    rw [hr, Real.sqrt_lt' (by positivity)]
    have := Nat.lt_succ_sqrt' N
    rw [← hs] at this
    exact_mod_cast this
  have hr2s : r ≤ 2 * (s : ℝ) := by linarith
  -- the harmonic number
  obtain ⟨he1, he2⟩ := abs_harmonic_sub s hs1
  set H := ∑ i ∈ Finset.Icc 1 s, ((i : ℝ))⁻¹ with hH
  set γ := Real.eulerMascheroniConstant
  set S := ∑ m ∈ Finset.Icc 1 s, ((N / m : ℕ) : ℝ) with hS
  have hSu : S ≤ (N : ℝ) * H := by
    rw [hH, Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    rw [← div_eq_mul_inv]
    exact Nat.cast_div_le
  have hSl : (N : ℝ) * H - s ≤ S := by
    have hcard : (s : ℝ) = ∑ _m ∈ Finset.Icc 1 s, (1 : ℝ) := by simp
    rw [hH, Finset.mul_sum]
    conv_lhs => arg 2; rw [hcard]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun m hm => ?_
    rw [Finset.mem_Icc] at hm
    have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have h1 : N < m * (N / m + 1) := Nat.lt_mul_div_succ N hm.1
    have h2 : (N : ℝ) < (m : ℝ) * (((N / m : ℕ) : ℝ) + 1) := by exact_mod_cast h1
    have h3 : (N : ℝ) * (m : ℝ)⁻¹ < ((N / m : ℕ) : ℝ) + 1 := by
      rw [← div_eq_mul_inv, div_lt_iff₀ hmR, mul_comm]
      exact h2
    linarith
  -- comparison of logarithms
  have hlogr : Real.log r = Real.log N / 2 := by
    rw [hr, Real.log_sqrt (by positivity)]
  have hlog1 : Real.log s ≤ Real.log r := Real.log_le_log (by linarith) hsr
  have hlog2 : Real.log r - Real.log s ≤ 1 / (s : ℝ) := by
    have h1 : Real.log r ≤ Real.log ((s : ℝ) + 1) := Real.log_le_log hr0 hrs.le
    have h2 : Real.log ((s : ℝ) + 1) - Real.log s ≤ 1 / (s : ℝ) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
      field_simp
    linarith
  have hNs : (N : ℝ) * (1 / (s : ℝ)) ≤ 2 * r := by
    rw [mul_one_div, div_le_iff₀ (by linarith), ← hr2]
    nlinarith
  have hN0 : (0 : ℝ) ≤ N := by positivity
  have hNe : (N : ℝ) * (H - Real.log s - γ) ≤ 2 * r :=
    (mul_le_mul_of_nonneg_left he2 hN0).trans hNs
  have hNe0 : 0 ≤ (N : ℝ) * (H - Real.log s - γ) := mul_nonneg hN0 he1
  have hNl : (N : ℝ) * (Real.log r - Real.log s) ≤ 2 * r :=
    (mul_le_mul_of_nonneg_left hlog2 hN0).trans hNs
  have hNl0 : 0 ≤ (N : ℝ) * (Real.log r - Real.log s) := mul_nonneg hN0 (by linarith)
  have hsq1 : (s : ℝ) ^ 2 ≤ N := by
    rw [← hr2]
    exact pow_le_pow_left₀ (by positivity) hsr 2
  have hsq2 : (N : ℝ) - (s : ℝ) ^ 2 ≤ 2 * r := by
    have e : (N : ℝ) - (s : ℝ) ^ 2 = (r - s) * (r + s) := by rw [← hr2]; ring
    rw [e]
    have h1 : (r - s) * (r + s) ≤ 1 * (2 * r) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
    linarith
  rw [sum_tau_eq_card_hyp, card_hyp_eq, ← hs, ← hS, abs_le]
  have hlogN : Real.log N = 2 * Real.log r := by rw [hlogr]; ring
  rw [hlogN]
  constructor
  · nlinarith
  · nlinarith

lemma abs_sum_log_sub (N : ℕ) (hN : 1 ≤ N) :
    |∑ n ∈ Finset.Icc 1 N, Real.log n - ((N : ℝ) * Real.log N - N)| ≤ Real.log N + 1 := by
  have key : ∀ N : ℕ, 1 ≤ N →
      (N : ℝ) * Real.log N - N + 1 ≤ ∑ n ∈ Finset.Icc 1 N, Real.log n ∧
        ∑ n ∈ Finset.Icc 1 N, Real.log n ≤ (N : ℝ) * Real.log N - N + 1 + Real.log N := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ N hN ih =>
      have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1)]
      push_cast
      have h1 : Real.log ((N : ℝ) + 1) - Real.log N ≤ 1 / (N : ℝ) := by
        rw [← Real.log_div (by positivity) hNR.ne']
        refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
        field_simp
      have h2 : 1 / ((N : ℝ) + 1) ≤ Real.log ((N : ℝ) + 1) - Real.log N := by
        rw [← Real.log_div (by positivity) hNR.ne']
        refine le_trans (le_of_eq ?_) (Real.one_sub_inv_le_log_of_pos (by positivity))
        field_simp
      have h3 : (N : ℝ) * (Real.log ((N : ℝ) + 1) - Real.log N) ≤ 1 := by
        refine (mul_le_mul_of_nonneg_left h1 hNR.le).trans (le_of_eq ?_)
        field_simp
      have h4 : 1 ≤ ((N : ℝ) + 1) * (Real.log ((N : ℝ) + 1) - Real.log N) := by
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h2 (by positivity))
        field_simp
      constructor <;> nlinarith [ih.1, ih.2]
  obtain ⟨h1, h2⟩ := key N hN
  have h0 : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  rw [abs_le]
  constructor <;> linarith

lemma log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x - 2 := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  rw [Real.log_sqrt hx.le] at h
  linarith

/-! ### The weight `log - τ + 2γ` -/

/-- `f(m) = log m - τ(m) + 2γ`, a function with mean value zero. -/
def fw (m : ℕ) : ℝ := Real.log m - tau m + 2 * Real.eulerMascheroniConstant

lemma abs_sum_fw_le (N : ℕ) (hN : 1 ≤ N) : |∑ m ∈ Finset.Icc 1 N, fw m| ≤ 8 * Real.sqrt N := by
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hr1 : 1 ≤ Real.sqrt N := Real.one_le_sqrt.mpr hNR
  have h1 := abs_sum_log_sub N hN
  have h2 := abs_sum_tau_sub N hN
  have h3 := log_le_two_sqrt (show (0 : ℝ) < N by linarith)
  have e : ∑ m ∈ Finset.Icc 1 N, fw m
      = (∑ n ∈ Finset.Icc 1 N, Real.log n - ((N : ℝ) * Real.log N - N))
        - (∑ n ∈ Finset.Icc 1 N, tau n
            - ((N : ℝ) * Real.log N + (2 * Real.eulerMascheroniConstant - 1) * N)) := by
    simp only [fw, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  linarith

lemma abs_fw_le (m : ℕ) : |fw m| ≤ Real.log m + tau m + 2 := by
  have h1 : 0 ≤ Real.log m := Real.log_natCast_nonneg m
  have h2 : 0 ≤ tau m := by rw [tau_eq_card]; positivity
  have h3 := Real.eulerMascheroniConstant_lt_two_thirds
  have h4 := Real.one_half_lt_eulerMascheroniConstant
  rw [fw, abs_le]
  constructor <;> linarith

lemma sum_abs_fw_div_le (K : ℕ) :
    ∑ m ∈ Finset.Icc 1 K, |fw m| * ((m : ℝ))⁻¹ ≤ 2 * (2 + Real.log K) ^ 2 := by
  set H := ∑ i ∈ Finset.Icc 1 K, ((i : ℝ))⁻¹ with hH
  have hH0 : 0 ≤ H := Finset.sum_nonneg fun _ _ => by positivity
  have hHle : H ≤ 1 + Real.log K := by
    have h := harmonic_le_one_add_log K
    have e : (harmonic K : ℝ) = H := by
      rw [harmonic_eq_sum_Icc, hH]
      push_cast
      rfl
    rwa [e] at h
  have hlK : 0 ≤ Real.log K := Real.log_natCast_nonneg K
  have htau : ∑ m ∈ Finset.Icc 1 K, tau m * ((m : ℝ))⁻¹ ≤ H ^ 2 := by
    let g : ArithmeticFunction ℝ := ⟨fun n => ((n : ℝ))⁻¹, by simp⟩
    have e1 : ∀ m ∈ Finset.Icc 1 K, tau m * ((m : ℝ))⁻¹ = (g * g) m := by
      intro m _
      have h : (g * g) m = ∑ _p ∈ m.divisorsAntidiagonal, ((m : ℝ))⁻¹ := by
        rw [ArithmeticFunction.mul_apply]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Nat.mem_divisorsAntidiagonal] at hp
        show ((p.1 : ℝ))⁻¹ * ((p.2 : ℝ))⁻¹ = ((m : ℝ))⁻¹
        rw [← hp.1, Nat.cast_mul, mul_inv]
      rw [h, Finset.sum_const, nsmul_eq_mul, tau_eq_card]
    rw [Finset.sum_congr rfl e1, sum_mul_eq_sum_hyp, sq, hH, Finset.sum_mul_sum,
      ← Finset.sum_product']
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p _ _ => ?_
    show 0 ≤ ((p.1 : ℝ))⁻¹ * ((p.2 : ℝ))⁻¹
    positivity
  have hmain : ∑ m ∈ Finset.Icc 1 K, |fw m| * ((m : ℝ))⁻¹
      ≤ ∑ m ∈ Finset.Icc 1 K,
          ((Real.log K + 2) * ((m : ℝ))⁻¹ + tau m * ((m : ℝ))⁻¹) := by
    refine Finset.sum_le_sum fun m hm => ?_
    rw [Finset.mem_Icc] at hm
    have hlm : Real.log m ≤ Real.log K :=
      Real.log_le_log (by exact_mod_cast (show 0 < m by omega)) (by exact_mod_cast hm.2)
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have := abs_fw_le m
    linarith
  refine hmain.trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hH]
  have h1 : (Real.log K + 2) * H ≤ (Real.log K + 2) * (1 + Real.log K) :=
    mul_le_mul_of_nonneg_left hHle (by linarith)
  have h2 : H ^ 2 ≤ (1 + Real.log K) ^ 2 := pow_le_pow_left₀ hH0 hHle 2
  nlinarith

/-! ### The Möbius function -/

/-- `M(y) = ∑_{n ≤ y} μ(n)`. -/
def Mob (y : ℕ) : ℝ := ∑ n ∈ Finset.Icc 1 y, (ArithmeticFunction.moebius n : ℝ)

lemma abs_Mob_le_self (y : ℕ) : |Mob y| ≤ y := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h : ∀ n ∈ Finset.Icc 1 y, |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
    intro n _
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  refine (Finset.sum_le_sum h).trans ?_
  simp

lemma Mob_bound : ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, 3 ≤ X₀ ∧
    ∀ X : ℕ, X₀ ≤ X → |Mob X| ≤ C * X / Real.log X ^ 3 := by
  obtain ⟨C, hC, X₀, hX₀, h⟩ :=
    Selberg.siegel_walfisz_moebius_ap 1 one_pos 3 (by norm_num)
  refine ⟨C, hC, max 3 X₀, le_max_left _ _, fun X hX => ?_⟩
  have h3 : 3 ≤ X := le_trans (le_max_left _ _) hX
  have hlog : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le (by exact_mod_cast (show 0 < X by omega))]
    have h1 : Real.exp 1 ≤ 3 := by
      have := Real.exp_one_lt_d9
      linarith
    exact h1.trans (by exact_mod_cast h3)
  have := h X (le_trans (le_max_right _ _) hX) 1 le_rfl
    (by rw [Real.rpow_one]; exact_mod_cast hlog) 0 (by simp)
  rw [Finset.filter_true_of_mem (fun n _ => Nat.modEq_one)] at this
  have e : Real.log X ^ (3 : ℝ) = Real.log X ^ 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [e] at this
  exact this

/-! ### Assembly -/

lemma sum_hyp_moebius_fw (N : ℕ) (hN : 1 ≤ N) :
    ∑ p ∈ hyp N, (ArithmeticFunction.moebius p.1 : ℝ) * fw p.2
      = (∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n) - N
        + 2 * Real.eulerMascheroniConstant := by
  set mu : ArithmeticFunction ℝ :=
    ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ) with hmu
  set z : ArithmeticFunction ℝ :=
    ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℝ) with hz
  have hmua : ∀ n : ℕ, mu n = (ArithmeticFunction.moebius n : ℝ) := fun n => by
    rw [hmu, ArithmeticFunction.intCoe_apply]
  have hmuz : mu * z = 1 := ArithmeticFunction.coe_moebius_mul_coe_zeta
  have h1 : ∑ p ∈ hyp N, mu p.1 * ArithmeticFunction.log p.2
      = ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n := by
    rw [← sum_mul_eq_sum_hyp, hmu, ArithmeticFunction.moebius_mul_log_eq_vonMangoldt]
  have h2 : ∑ p ∈ hyp N, mu p.1 * tau p.2 = (N : ℝ) := by
    have e : mu * tau = z := by
      show mu * (z * z) = z
      rw [← mul_assoc, hmuz, one_mul]
    rw [← sum_mul_eq_sum_hyp, e]
    have : ∀ n ∈ Finset.Icc 1 N, z n = 1 := fun n hn =>
      zeta_real_apply (Finset.mem_Icc.mp hn).1
    rw [Finset.sum_congr rfl this]
    simp
  have h3 : ∑ p ∈ hyp N, mu p.1 * z p.2 = 1 := by
    rw [← sum_mul_eq_sum_hyp, hmuz]
    simp only [ArithmeticFunction.one_apply]
    rw [Finset.sum_ite_eq' (Finset.Icc 1 N) 1 (fun _ => (1 : ℝ)),
      if_pos (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩)]
  have e : ∀ p ∈ hyp N, (ArithmeticFunction.moebius p.1 : ℝ) * fw p.2
      = mu p.1 * ArithmeticFunction.log p.2 - mu p.1 * tau p.2
        + 2 * Real.eulerMascheroniConstant * (mu p.1 * z p.2) := by
    intro p hp
    obtain ⟨d, m⟩ := p
    rw [mem_hyp] at hp
    have hzm : z m = 1 := zeta_real_apply hp.2.1
    simp only [hmua, hzm, ArithmeticFunction.log_apply, fw]
    ring
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    h1, h2, h3, mul_one]

lemma sum_inv_sqrt_le (D : ℕ) : ∑ d ∈ Finset.Icc 1 D, (Real.sqrt d)⁻¹ ≤ 2 * Real.sqrt D := by
  induction D with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
    have hb : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have ha : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
    have hab : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ n)
    have h1 : Real.sqrt (n : ℝ) ^ 2 = n := Real.sq_sqrt (by positivity)
    have h2 : Real.sqrt ((n + 1 : ℕ) : ℝ) ^ 2 = (n : ℝ) + 1 := by
      rw [Real.sq_sqrt (by positivity)]
      push_cast
      ring
    have h3 : (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹
        ≤ 2 * Real.sqrt ((n + 1 : ℕ) : ℝ) - 2 * Real.sqrt n := by
      rw [inv_eq_one_div, div_le_iff₀ hb]
      nlinarith [sq_nonneg (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt n)]
    linarith

/-- The main estimate for large `N`. -/
lemma main_bound : ∃ C : ℝ, 0 ≤ C ∧ ∃ N₁ : ℕ, 3 ≤ N₁ ∧ ∀ N : ℕ, N₁ ≤ N →
    |(∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n) - N
        + 2 * Real.eulerMascheroniConstant| ≤ C * N / Real.log N ^ 2 := by
  obtain ⟨C, hC, X₀, hX₀, hM⟩ := Mob_bound
  have hev : ∀ᶠ N : ℕ in atTop, Real.log N ^ 4 ≤ Real.sqrt N := by
    have h := (isLittleO_log_rpow_rpow_atTop 4 (by norm_num : (0 : ℝ) < 1 / 2)).bound one_pos
    filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with N hN
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs] at hN
    rw [Real.sqrt_eq_rpow]
    have e : Real.log N ^ (4 : ℝ) = Real.log N ^ 4 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [e, abs_of_nonneg (pow_nonneg (Real.log_natCast_nonneg N) 4),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)] at hN
    exact hN
  have hlogev : ∀ᶠ N : ℕ in atTop, (2 : ℝ) ≤ Real.log N :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 2)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hev.and hlogev)
  refine ⟨12800 * C + 48, by positivity, max N₂ (X₀ * X₀), ?_, fun N hN => ?_⟩
  · exact le_trans (le_trans hX₀ (Nat.le_mul_self X₀)) (le_max_right _ _)
  obtain ⟨h4, hL2⟩ := hN₂ N (le_trans (le_max_left _ _) hN)
  have hXX : X₀ * X₀ ≤ N := le_trans (le_max_right _ _) hN
  set L := Real.log N with hL
  set s := Nat.sqrt N with hs
  have hsX : X₀ ≤ s := Nat.le_sqrt.mpr hXX
  have hs3 : 3 ≤ s := le_trans hX₀ hsX
  have hN1 : 1 ≤ N := le_trans (by omega) (le_trans hsX (Nat.sqrt_le_self N))
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN1
  set K := ⌊L ^ 4⌋₊ with hK
  have hL4 : (16 : ℝ) ≤ L ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hL2 4
    norm_num at this
    exact this
  have hKle : (K : ℝ) ≤ L ^ 4 := Nat.floor_le (by positivity)
  have hKlt : L ^ 4 < (K : ℝ) + 1 := Nat.lt_floor_add_one _
  have hK1 : 1 ≤ K := Nat.le_floor (by push_cast; linarith)
  have hKs : K ≤ s := by
    rw [hs, Nat.le_sqrt]
    have h1 : (K : ℝ) ≤ Real.sqrt N := hKle.trans h4
    have h2 : (K : ℝ) * K ≤ N := by
      have h3 := mul_le_mul h1 h1 (Nat.cast_nonneg K) (Real.sqrt_nonneg _)
      rwa [Real.mul_self_sqrt hNR.le] at h3
    exact_mod_cast h2
  have hcov : ∀ d m : ℕ, 1 ≤ d → 1 ≤ m → d * m ≤ N → d ≤ N / K ∨ m ≤ K := by
    intro d m _ _ h
    rcases le_or_lt m K with hm | hm
    · exact Or.inr hm
    · refine Or.inl ((Nat.le_div_iff_mul_le hK1).mpr (le_trans ?_ h))
      exact Nat.mul_le_mul_left d hm.le
  set D := N / K with hD
  have hdec := hyperbola (fun d m => (ArithmeticFunction.moebius d : ℝ) * fw m) N K D
    (Nat.div_mul_le_self N K) hcov
  rw [sum_hyp_moebius_fw N hN1] at hdec
  have e1 : ∑ m ∈ Finset.Icc 1 K, ∑ d ∈ Finset.Icc 1 (N / m),
        (ArithmeticFunction.moebius d : ℝ) * fw m
      = ∑ m ∈ Finset.Icc 1 K, fw m * Mob (N / m) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Mob, Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => mul_comm _ _
  have e2 : ∑ d ∈ Finset.Icc 1 D, ∑ m ∈ Finset.Icc 1 (N / d),
        (ArithmeticFunction.moebius d : ℝ) * fw m
      = ∑ d ∈ Finset.Icc 1 D, (ArithmeticFunction.moebius d : ℝ) *
          ∑ m ∈ Finset.Icc 1 (N / d), fw m :=
    Finset.sum_congr rfl fun d _ => (Finset.mul_sum _ _ _).symm
  have e3 : ∑ d ∈ Finset.Icc 1 D, ∑ m ∈ Finset.Icc 1 K,
        (ArithmeticFunction.moebius d : ℝ) * fw m
      = Mob D * ∑ m ∈ Finset.Icc 1 K, fw m := by
    rw [Mob, Finset.sum_mul_sum]
  rw [e1, e2, e3] at hdec
  rw [hdec]
  have hL0 : 0 < L := by linarith
  -- first term
  have t1 : |∑ m ∈ Finset.Icc 1 K, fw m * Mob (N / m)| ≤ 12800 * C * N / L ^ 2 := by
    have hterm : ∀ m ∈ Finset.Icc 1 K,
        |fw m * Mob (N / m)| ≤ 64 * C * N / L ^ 3 * (|fw m| * ((m : ℝ))⁻¹) := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
      set y := N / m with hy
      have hsy : s ≤ y := by
        rw [hy, Nat.le_div_iff_mul_le (by omega : 0 < m)]
        exact le_trans (Nat.mul_le_mul_left s (le_trans hm.2 hKs)) (Nat.sqrt_le N)
      have hy3 : 3 ≤ y := le_trans hs3 hsy
      have hyR : (0 : ℝ) < y := by exact_mod_cast (show 0 < y by omega)
      have hNy : N ≤ y ^ 4 := by
        have h1 : N < (s + 1) * (s + 1) := Nat.lt_succ_sqrt N
        have h2 : s + 1 ≤ s * s := by nlinarith
        have h3 : (s + 1) * (s + 1) ≤ (s * s) * (s * s) := Nat.mul_le_mul h2 h2
        have h4 : s ^ 4 ≤ y ^ 4 := Nat.pow_le_pow_left hsy 4
        have e : (s * s) * (s * s) = s ^ 4 := by ring
        omega
      have hlogy : L / 4 ≤ Real.log y := by
        have h1 : (N : ℝ) ≤ (y : ℝ) ^ 4 := by exact_mod_cast hNy
        have h2 := Real.log_le_log hNR h1
        rw [Real.log_pow] at h2
        push_cast at h2
        rw [← hL] at h2
        linarith
      have hly0 : 0 < Real.log y := lt_of_lt_of_le (by linarith) hlogy
      have hMy : |Mob y| ≤ 64 * C * N / L ^ 3 * ((m : ℝ))⁻¹ := by
        refine (hM y (le_trans hsX hsy)).trans ?_
        have h1 : (y : ℝ) ≤ (N : ℝ) / m := by rw [hy]; exact Nat.cast_div_le
        have h2 : (L / 4) ^ 3 ≤ Real.log y ^ 3 := pow_le_pow_left₀ (by positivity) hlogy 3
        have h3 : C * y / Real.log y ^ 3 ≤ C * ((N : ℝ) / m) / (L / 4) ^ 3 :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h1 hC) (by positivity) h2
        refine h3.trans (le_of_eq ?_)
        field_simp
        ring
      rw [abs_mul]
      refine (mul_le_mul_of_nonneg_left hMy (abs_nonneg _)).trans (le_of_eq ?_)
      ring
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (sum_abs_fw_div_le K) (by positivity)).trans ?_
    have hlK : (2 + Real.log K) ^ 2 ≤ 100 * L := by
      have h1 : Real.log K ≤ 4 * Real.log L := by
        have h := Real.log_le_log (by exact_mod_cast (show 0 < K by omega) : (0 : ℝ) < K) hKle
        rw [Real.log_pow] at h
        exact_mod_cast h
      have h2 := log_le_two_sqrt hL0
      have h3 : 1 ≤ Real.sqrt L := Real.one_le_sqrt.mpr (by linarith)
      have h4 : 2 + Real.log K ≤ 10 * Real.sqrt L := by linarith
      have h5 : 0 ≤ 2 + Real.log K := by
        have := Real.log_natCast_nonneg K
        linarith
      have h6 := pow_le_pow_left₀ h5 h4 2
      rw [mul_pow, Real.sq_sqrt hL0.le] at h6
      linarith
    have e : 12800 * C * N / L ^ 2 = 64 * C * N / L ^ 3 * (2 * (100 * L)) := by
      field_simp
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  -- the two remaining terms
  have hKR : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hsK : 0 < Real.sqrt K := Real.sqrt_pos.mpr hKR
  have hDR : (D : ℝ) ≤ (N : ℝ) / K := by rw [hD]; exact Nat.cast_div_le
  have hsqK : L ^ 2 / 2 ≤ Real.sqrt K := by
    refine Real.le_sqrt_of_sq_le ?_
    have e : (L ^ 2 / 2) ^ 2 = L ^ 4 / 4 := by ring
    rw [e]
    linarith
  have hNsK : (N : ℝ) / Real.sqrt K ≤ 2 * N / L ^ 2 := by
    have h := div_le_div_of_nonneg_left hNR.le (by positivity : (0 : ℝ) < L ^ 2 / 2) hsqK
    refine h.trans (le_of_eq ?_)
    field_simp
    ring
  have hKsq : Real.sqrt K * Real.sqrt K = K := Real.mul_self_sqrt hKR.le
  have t2 : |∑ d ∈ Finset.Icc 1 D, (ArithmeticFunction.moebius d : ℝ) *
        ∑ m ∈ Finset.Icc 1 (N / d), fw m| ≤ 16 * (N / Real.sqrt K) := by
    have hterm : ∀ d ∈ Finset.Icc 1 D, |(ArithmeticFunction.moebius d : ℝ) *
        ∑ m ∈ Finset.Icc 1 (N / d), fw m| ≤ 8 * Real.sqrt N * (Real.sqrt d)⁻¹ := by
      intro d hd
      rw [Finset.mem_Icc] at hd
      have hdN : d ≤ N := le_trans hd.2 (Nat.div_le_self _ _)
      have h1 : 1 ≤ N / d := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr (by omega)
      have h2 := abs_sum_fw_le (N / d) h1
      have h3 : Real.sqrt ((N / d : ℕ) : ℝ) ≤ Real.sqrt N * (Real.sqrt d)⁻¹ := by
        rw [← div_eq_mul_inv, ← Real.sqrt_div (Nat.cast_nonneg N)]
        exact Real.sqrt_le_sqrt Nat.cast_div_le
      have h4 : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      rw [abs_mul]
      refine (mul_le_mul h4 h2 (abs_nonneg _) zero_le_one).trans ?_
      rw [one_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left h3 (by norm_num)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (sum_inv_sqrt_le D) (by positivity)).trans ?_
    have h1 : Real.sqrt N * Real.sqrt D ≤ N / Real.sqrt K := by
      have h2 : Real.sqrt D ≤ Real.sqrt N / Real.sqrt K := by
        rw [← Real.sqrt_div (Nat.cast_nonneg N)]
        exact Real.sqrt_le_sqrt hDR
      refine (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)).trans (le_of_eq ?_)
      rw [← mul_div_assoc, Real.mul_self_sqrt hNR.le]
    have e : 8 * Real.sqrt N * (2 * Real.sqrt D) = 16 * (Real.sqrt N * Real.sqrt D) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left h1 (by norm_num)
  have t3 : |Mob D * ∑ m ∈ Finset.Icc 1 K, fw m| ≤ 8 * (N / Real.sqrt K) := by
    rw [abs_mul]
    refine (mul_le_mul (abs_Mob_le_self D) (abs_sum_fw_le K hK1) (abs_nonneg _)
      (Nat.cast_nonneg _)).trans ?_
    have h1 : (D : ℝ) * Real.sqrt K ≤ N / Real.sqrt K := by
      refine (mul_le_mul_of_nonneg_right hDR hsK.le).trans (le_of_eq ?_)
      rw [div_mul_eq_mul_div, div_eq_div_iff hKR.ne' hsK.ne', mul_assoc, hKsq]
    have e : (D : ℝ) * (8 * Real.sqrt K) = 8 * ((D : ℝ) * Real.sqrt K) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left h1 (by norm_num)
  have hfinal : (12800 * C + 48) * N / L ^ 2
      = 12800 * C * N / L ^ 2 + 24 * (2 * N / L ^ 2) := by ring
  rw [hfinal]
  refine (abs_sub _ _).trans ?_
  refine (add_le_add (abs_add _ _) le_rfl).trans ?_
  linarith

end PNTError

open PNTError

/-- **Prime number theorem** with explicit error: `ψ(x) = x + O(x / log² x)`. -/
theorem halaszPNTError : HalaszPNTErrorStatement := by
  obtain ⟨C, hC, N₁, hN₁, h⟩ := main_bound
  have hlN₁ : 0 < Real.log N₁ := Real.log_pos (by exact_mod_cast (show 1 < N₁ by omega))
  set C' : ℝ := max (16 * C + 40) ((Real.log N₁ + 1) * Real.log N₁ ^ 2) with hC'
  have hC'pos : 0 < C' := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C', hC'pos, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  set N := ⌊x⌋₊ with hN
  have hNx : (N : ℝ) ≤ x := Nat.floor_le hx0.le
  have hxN : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  have hN3 : 3 ≤ N := Nat.le_floor (by exact_mod_cast hx)
  have hN3R : (3 : ℝ) ≤ N := by exact_mod_cast hN3
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < Real.log x ^ 2)]
  rcases le_or_lt N₁ N with hlarge | hsmall
  · have h1 := h N hlarge
    have hlN : 0 < Real.log N := Real.log_pos (by linarith)
    -- compare `log N` with `log x`
    have hlog : Real.log x ≤ 2 * Real.log N := by
      have h2 : x ≤ (N : ℝ) ^ 2 := by nlinarith
      have h3 := Real.log_le_log hx0 h2
      rw [Real.log_pow] at h3
      exact_mod_cast h3
    have h4 : C * N / Real.log N ^ 2 ≤ 4 * C * x / Real.log x ^ 2 := by
      have h5 : (Real.log x / 2) ^ 2 ≤ Real.log N ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have h6 : C * N / Real.log N ^ 2 ≤ C * x / (Real.log x / 2) ^ 2 :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hNx hC) (by positivity) h5
      refine h6.trans (le_of_eq ?_)
      field_simp
      ring
    have hγ1 := Real.eulerMascheroniConstant_lt_two_thirds
    have hγ2 := Real.one_half_lt_eulerMascheroniConstant
    have h7 : |(∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n) - x|
        ≤ 4 * C * x / Real.log x ^ 2 + 3 := by
      have h8 := abs_le.mp (h1.trans h4)
      rw [abs_le]
      constructor <;> linarith [h8.1, h8.2]
    have h9 : Real.log x ^ 2 ≤ 4 * x := by
      have h10 := log_le_two_sqrt hx0
      have h11 : Real.log x ≤ 2 * Real.sqrt x := by linarith
      have h12 := pow_le_pow_left₀ hlx.le h11 2
      rw [mul_pow, Real.sq_sqrt hx0.le] at h12
      linarith
    have h13 := mul_le_mul_of_nonneg_right h7 (sq_nonneg (Real.log x))
    have e : (4 * C * x / Real.log x ^ 2 + 3) * Real.log x ^ 2
        = 4 * C * x + 3 * Real.log x ^ 2 := by
      field_simp
    rw [e] at h13
    have h14 : (16 * C + 40) * x ≤ C' * x :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hx0.le
    have h15 : 0 ≤ C * x := mul_nonneg hC hx0.le
    linarith
  · have hxN₁ : x ≤ N₁ := by
      have : (N : ℝ) + 1 ≤ N₁ := by exact_mod_cast hsmall
      linarith
    have hlxN : Real.log x ≤ Real.log N₁ := Real.log_le_log hx0 hxN₁
    have hψ0 : 0 ≤ ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n :=
      Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
    have hψ : ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n ≤ x * Real.log N₁ := by
      have h1 : ∀ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n ≤ Real.log N₁ := by
        intro n hn
        rw [Finset.mem_Icc] at hn
        refine ArithmeticFunction.vonMangoldt_le_log.trans
          (Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) ?_)
        exact_mod_cast (show n ≤ N₁ by omega)
      refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
      rw [Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hNx hlN₁.le
    have habs : |(∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n) - x|
        ≤ x * (Real.log N₁ + 1) := by
      have : 0 ≤ x * Real.log N₁ := mul_nonneg hx0.le hlN₁.le
      rw [abs_le]
      constructor <;> linarith
    have h2 : Real.log x ^ 2 ≤ Real.log N₁ ^ 2 := pow_le_pow_left₀ hlx.le hlxN 2
    have h3 := mul_le_mul habs h2 (sq_nonneg _)
      (mul_nonneg hx0.le (by linarith : (0 : ℝ) ≤ Real.log N₁ + 1))
    refine h3.trans ?_
    have h4 : (Real.log N₁ + 1) * Real.log N₁ ^ 2 ≤ C' := le_max_right _ _
    have e : x * (Real.log N₁ + 1) * Real.log N₁ ^ 2
        = (Real.log N₁ + 1) * Real.log N₁ ^ 2 * x := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right h4 hx0.le

end ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszAux
