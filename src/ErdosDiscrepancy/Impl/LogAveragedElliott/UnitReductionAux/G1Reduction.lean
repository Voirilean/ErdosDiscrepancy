import Mathlib
import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Specs.LogAveragedElliott
import ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.Preliminaries
import ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.RandomRounding
import ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux.HalaszLinear

/-!
# `g₁`-reduction in Proposition 2.1 of `arXiv:1509.05422v4`

The logarithmically averaged Elliott statement with `g₁` taking values in `S¹` implies the
statement for arbitrary multiplicative `g₁, g₂` bounded by one. Write `g₁ = f · u`. If the
prime deficit `S = ∑_{p ≤ x} (1 - f p) / p` is at least a large constant `B`, the triangle
inequality and the linear-form Halász bound suffice. Otherwise `f` is the mean of random
multiplicative signs `h`; the event `∑_{p ≤ x} (1 - h p) / p ≥ B²` has probability at most
`1 / B` by Markov's inequality, and outside it `h · u` is still non-pretentious.
-/

noncomputable section

open scoped Classical BigOperators

open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Specs.LogAveragedElliott

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux

private lemma g1_sum_inv_Ioc_le_log (m X : ℕ) (hm : 1 ≤ m) (hmX : m ≤ X) :
    ∑ n ∈ Finset.Ioc m X, (1 : ℝ) / (n : ℝ) ≤ Real.log X - Real.log m := by
  induction X, hmX using Nat.le_induction with
  | base => simp
  | succ X hmX ih =>
    rw [Finset.sum_Ioc_succ_top hmX]
    have hX : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
    have hX1 : (0 : ℝ) < (X : ℝ) + 1 := by positivity
    have h := Real.log_le_sub_one_of_pos (div_pos hX hX1)
    rw [Real.log_div hX.ne' hX1.ne'] at h
    have e : (X : ℝ) / ((X : ℝ) + 1) - 1 = -(1 / ((X : ℝ) + 1)) := by
      field_simp
    rw [e] at h
    push_cast
    linarith

private lemma g1_sum_inv_Ioc_floor_le {x ω : ℝ} (hω : 1 ≤ ω) (hωx : ω ≤ x) :
    ∑ n ∈ Finset.Ioc ⌊x / ω⌋₊ ⌊x⌋₊, (1 : ℝ) / (n : ℝ) ≤ Real.log ω + Real.log 2 := by
  have hω0 : 0 < ω := by linarith
  have hx0 : 0 < x := by linarith
  have hy1 : 1 ≤ x / ω := (one_le_div hω0).mpr hωx
  have hm : 1 ≤ ⌊x / ω⌋₊ := Nat.le_floor (by simpa using hy1)
  have hle : x / ω ≤ x := div_le_self hx0.le hω
  have hmX : ⌊x / ω⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono hle
  refine (g1_sum_inv_Ioc_le_log _ _ hm hmX).trans ?_
  have hXx : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0.le
  have hX0 : (0 : ℝ) < ⌊x⌋₊ := by exact_mod_cast (show 0 < ⌊x⌋₊ by omega)
  have h1 : Real.log ⌊x⌋₊ ≤ Real.log x := Real.log_le_log hX0 hXx
  have hm2 : x / ω / 2 ≤ (⌊x / ω⌋₊ : ℝ) := by
    have h := Nat.lt_floor_add_one (x / ω)
    have : (1 : ℝ) ≤ ⌊x / ω⌋₊ := by exact_mod_cast hm
    linarith
  have h2 : Real.log (x / ω / 2) ≤ Real.log ⌊x / ω⌋₊ :=
    Real.log_le_log (by positivity) hm2
  rw [Real.log_div (by positivity) (by norm_num), Real.log_div hx0.ne' hω0.ne'] at h2
  linarith

/-- Proposition 2.1 (`g₁`-reduction) of `arXiv:1509.05422v4`: the logarithmically averaged
Elliott statement with `g₁` taking values in `S¹` implies the general statement. -/
theorem unitReductionG1 :
    ElliottUnitFirstStatement → LogAveragedElliottStatement := by
  intro hE a₁ a₂ ha₁ ha₂ b₁ b₂ hdet ε hε
  obtain ⟨A₁, hA₁, hA⟩ := hE a₁ a₂ ha₁ ha₂ b₁ b₂ hdet (ε / 2) (by positivity)
  obtain ⟨A₀, _hA₀, hH⟩ := halaszLinearBound a₁ ha₁ b₁ ε hε
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = max A₀ (max (4 / ε) 3) := ⟨_, rfl⟩
  have hBA₀ : A₀ ≤ B := by rw [hBdef]; exact le_max_left _ _
  have hBε : 4 / ε ≤ B := by
    rw [hBdef]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hB3 : 3 ≤ B := by
    rw [hBdef]; exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hB0 : 0 < B := by linarith
  have hB2 : 0 ≤ B ^ 2 := sq_nonneg B
  refine ⟨A₁ + B + B ^ 2, by linarith, ?_⟩
  intro x ω hAω hωx g₁ g₂ hg₁ hg₂ hg₁le hg₂le hpreten
  have hω3 : 3 ≤ ω := by linarith
  have hlogω : 1 ≤ Real.log ω := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) hω3)
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hx0 : 0 ≤ x := by linarith
  obtain ⟨f, u, hfmult, humult, hf01, hunorm, hfeq, hgfu⟩ := factorization g₁ hg₁ hg₁le
  obtain ⟨supp, hsupp⟩ : ∃ s : Finset ℕ, s = Finset.Ioc ⌊x / ω⌋₊ ⌊x⌋₊ := ⟨_, rfl⟩
  rw [← hsupp]
  have hmass : ∑ n ∈ supp, (1 : ℝ) / (n : ℝ) ≤ 2 * Real.log ω := by
    rw [hsupp]
    have := g1_sum_inv_Ioc_floor_le (x := x) (ω := ω) (by linarith) hωx
    linarith
  have hg₂e : ∀ k : ℤ, ‖evalPos g₂ k‖ ≤ 1 := by
    intro k
    unfold evalPos
    split_ifs with h
    · exact hg₂le _ (by omega)
    · simp
  by_cases hS : B ≤ primeRecipDeficit f x
  · have h := hH x ω (by linarith) hωx f hfmult hf01 (hBA₀.trans hS)
    rw [← hsupp] at h
    refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun n _ => ?_) h)
    have hk : ‖evalPos g₁ ((a₁ : ℤ) * (n : ℤ) + b₁)‖
        = evalPosReal f ((a₁ : ℤ) * (n : ℤ) + b₁) := by
      unfold evalPos evalPosReal
      split_ifs with h
      · exact (hfeq _ (by omega)).symm
      · simp
    rw [norm_div, norm_mul, Complex.norm_natCast, hk]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    exact mul_le_of_le_one_right (hk ▸ norm_nonneg _) (hg₂e _)
  · push_neg at hS
    obtain ⟨X, hX⟩ : ∃ X : ℕ, X = ⌊x⌋₊ := ⟨_, rfl⟩
    obtain ⟨N, hN⟩ : ∃ N : ℕ, N = a₁ * X + b₁.natAbs + 1 := ⟨_, rfl⟩
    obtain ⟨model, hmean⟩ := randomRounding N f hfmult hf01
    obtain ⟨G, hG⟩ : ∃ G : (Fin N → Bool) → ℕ → ℂ,
        ∀ (s : Fin N → Bool) (n : ℕ), G s n = ((model.h s n : ℝ) : ℂ) * u n :=
      ⟨fun s n => ((model.h s n : ℝ) : ℂ) * u n, fun _ _ => rfl⟩
    have hhle : ∀ (s : Fin N → Bool) (n : ℕ), 1 ≤ n → model.h s n ≤ 1 := by
      intro s n hn
      rcases model.h_pm_one s n hn with h | h <;> rw [h] <;> norm_num
    have hmult : ∀ s : Fin N → Bool, IsMultiplicative (G s) := by
      intro s
      refine ⟨?_, ?_⟩
      · rw [hG, (model.h_multiplicative s).1, humult.1]
        simp
      · intro m n hm hn hcop
        rw [hG, hG, hG, (model.h_multiplicative s).2 m n hm hn hcop,
          humult.2 m n hm hn hcop]
        push_cast
        ring
    have hnorm : ∀ (s : Fin N → Bool) (n : ℕ), 1 ≤ n → ‖G s n‖ = 1 := by
      intro s n hn
      have habs : |model.h s n| = 1 := by
        rcases model.h_pm_one s n hn with h | h <;> simp [h]
      rw [hG, norm_mul, Complex.norm_real, Real.norm_eq_abs, hunorm n hn, habs, one_mul]
    have hGe : ∀ (s : Fin N → Bool) (k : ℤ), ‖evalPos (G s) k‖ ≤ 1 := by
      intro s k
      unfold evalPos
      split_ifs with h
      · exact (hnorm s _ (by omega)).le
      · simp
    have hsum_h : ∀ k : ℕ, 1 ≤ k → k ≤ N →
        (∑ s : Fin N → Bool, ((model.weight s : ℝ) : ℂ) * ((model.h s k : ℝ) : ℂ))
          = (f k : ℂ) := by
      intro k hk hkN
      exact_mod_cast hmean k hk hkN
    have hpoint : ∀ n ∈ supp,
        evalPos g₁ ((a₁ : ℤ) * (n : ℤ) + b₁)
          = ∑ s : Fin N → Bool, ((model.weight s : ℝ) : ℂ) *
              evalPos (G s) ((a₁ : ℤ) * (n : ℤ) + b₁) := by
      intro n hn
      rw [hsupp] at hn
      have hnX : n ≤ X := by rw [hX]; exact (Finset.mem_Ioc.mp hn).2
      unfold evalPos
      split_ifs with hm
      · have hm1 : 1 ≤ ((a₁ : ℤ) * (n : ℤ) + b₁).toNat := by omega
        have hmN : ((a₁ : ℤ) * (n : ℤ) + b₁).toNat ≤ N := by
          rw [Int.toNat_le]
          have h1 : (a₁ : ℤ) * (n : ℤ) ≤ (a₁ : ℤ) * (X : ℤ) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hnX) (by positivity)
          have h2 : b₁ ≤ (b₁.natAbs : ℤ) := Int.le_natAbs
          have h3 : (N : ℤ) = (a₁ : ℤ) * (X : ℤ) + (b₁.natAbs : ℤ) + 1 := by
            exact_mod_cast hN
          linarith
        rw [hgfu _ hm1, ← hsum_h _ hm1 hmN, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [hG]
        ring
      · simp
    have hS_eq :
        (∑ n ∈ supp, evalPos g₁ ((a₁ : ℤ) * (n : ℤ) + b₁) *
            evalPos g₂ ((a₂ : ℤ) * (n : ℤ) + b₂) / (n : ℂ))
          = ∑ s : Fin N → Bool, ((model.weight s : ℝ) : ℂ) *
              (∑ n ∈ supp, evalPos (G s) ((a₁ : ℤ) * (n : ℤ) + b₁) *
                evalPos g₂ ((a₂ : ℤ) * (n : ℤ) + b₂) / (n : ℂ)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [hpoint n hn, Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun s _ => ?_
      ring
    obtain ⟨Sh, hSh⟩ : ∃ S : (Fin N → Bool) → ℝ,
        ∀ s, S s = primeRecipDeficit (model.h s) x :=
      ⟨fun s => primeRecipDeficit (model.h s) x, fun _ => rfl⟩
    have hSh0 : ∀ s, 0 ≤ Sh s := by
      intro s
      rw [hSh]
      exact primeRecipDeficit_nonneg (hhle s) x
    have hES : ∑ s, model.weight s * Sh s = primeRecipDeficit f x := by
      simp_rw [hSh]
      unfold primeRecipDeficit
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp' := Finset.mem_filter.mp hp
      have hp1 : 1 ≤ p := hp'.2.one_le
      have hpX : p ≤ X := by rw [hX]; exact (Finset.mem_Icc.mp hp'.1).2
      have hpN : p ≤ N := by
        have : X ≤ a₁ * X := Nat.le_mul_of_pos_left X (by omega)
        omega
      have e : ∑ s : Fin N → Bool, model.weight s * ((1 - model.h s p) / (p : ℝ))
          = ((∑ s : Fin N → Bool, model.weight s)
              - ∑ s : Fin N → Bool, model.weight s * model.h s p) / (p : ℝ) := by
        rw [← Finset.sum_sub_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun s _ => ?_
        ring
      rw [e, model.weight_sum_one, hmean p hp1 hpN]
    have hdist : ∀ s, Sh s < B ^ 2 → ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ A₁ →
        ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ A₁ * x →
          A₁ ≤ pretentiousDist (G s) χ t x := by
      intro s hgood q _ hq χ t ht
      have hqA : (q : ℝ) ≤ A₁ + B + B ^ 2 := by linarith
      have htA : |t| ≤ (A₁ + B + B ^ 2) * x :=
        ht.trans (mul_le_mul_of_nonneg_right (by linarith) hx0)
      have h := hpreten q hqA χ t htA
      have hdiff : pretentiousDist g₁ χ t x - pretentiousDist (G s) χ t x
          ≤ Sh s + primeRecipDeficit f x := by
        rw [hSh]
        unfold pretentiousDist primeRecipDeficit
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun p hp => ?_
        have hp1 : 1 ≤ p := (Finset.mem_filter.mp hp).2.one_le
        have hp0 : (0 : ℝ) < p := by exact_mod_cast hp1
        rw [← sub_div, ← add_div]
        refine div_le_div_of_nonneg_right ?_ hp0.le
        obtain ⟨w, hw⟩ : ∃ w : ℂ, w = starRingEnd ℂ (χ (p : ZMod q))
            * (p : ℂ) ^ (-(t : ℂ) * Complex.I) := ⟨_, rfl⟩
        have hwn : ‖w‖ ≤ 1 := by
          have hc : ‖(p : ℂ) ^ (-(t : ℂ) * Complex.I)‖ = 1 := by
            have h0 := Complex.abs_cpow_eq_rpow_re_of_pos hp0 (-(t : ℂ) * Complex.I)
            have h1 : (-(t : ℂ) * Complex.I).re = 0 := by simp
            rw [h1, Real.rpow_zero, Complex.ofReal_natCast] at h0
            rw [Complex.norm_eq_abs]
            exact h0
          rw [hw, norm_mul, RCLike.norm_conj, hc, mul_one]
          exact dirichletChar_norm_le_one χ _
        have e0 : ∀ z : ℂ, z * starRingEnd ℂ (χ (p : ZMod q))
            * (p : ℂ) ^ (-(t : ℂ) * Complex.I) = z * w := by
          intro z
          rw [hw, mul_assoc]
        rw [e0, e0]
        have e1 : (G s p * w).re - (g₁ p * w).re = (model.h s p - f p) * (u p * w).re := by
          rw [hG, hgfu p hp1, mul_assoc, mul_assoc]
          simp only [Complex.mul_re (((model.h s p : ℝ)) : ℂ),
            Complex.mul_re (((f p : ℝ)) : ℂ), Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero]
          ring
        have e2 : |(u p * w).re| ≤ 1 := by
          refine (Complex.abs_re_le_abs _).trans ?_
          rw [← Complex.norm_eq_abs, norm_mul, hunorm p hp1, one_mul]
          exact hwn
        have e3 : |model.h s p - f p| ≤ (1 - model.h s p) + (1 - f p) := by
          have h1 := hhle s p hp1
          have h2 := (hf01 p hp1).2
          rw [abs_le]
          constructor <;> linarith
        have e4 : (model.h s p - f p) * (u p * w).re ≤ |model.h s p - f p| := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) e2
        linarith
      linarith
    have hbound : ∀ s : Fin N → Bool,
        ‖∑ n ∈ supp, evalPos (G s) ((a₁ : ℤ) * (n : ℤ) + b₁) *
            evalPos g₂ ((a₂ : ℤ) * (n : ℤ) + b₂) / (n : ℂ)‖
          ≤ ε / 2 * Real.log ω + Sh s / B ^ 2 * (2 * Real.log ω) := by
      intro s
      by_cases hgood : Sh s < B ^ 2
      · have h := hA x ω (by linarith) hωx (G s) g₂ (hmult s) hg₂ (hnorm s) hg₂le
          (hdist s hgood)
        rw [← hsupp] at h
        refine h.trans (le_add_of_nonneg_right ?_)
        exact mul_nonneg (div_nonneg (hSh0 s) hB2) (by linarith)
      · push_neg at hgood
        have htriv : ‖∑ n ∈ supp, evalPos (G s) ((a₁ : ℤ) * (n : ℤ) + b₁) *
            evalPos g₂ ((a₂ : ℤ) * (n : ℤ) + b₂) / (n : ℂ)‖ ≤ 2 * Real.log ω := by
          refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun n _ => ?_) hmass)
          rw [norm_div, norm_mul, Complex.norm_natCast]
          refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
          exact mul_le_one₀ (hGe s _) (norm_nonneg _) (hg₂e _)
        have h1 : 1 ≤ Sh s / B ^ 2 := (one_le_div (by positivity)).mpr hgood
        have h2 := le_mul_of_one_le_left (show 0 ≤ 2 * Real.log ω by linarith) h1
        have h3 : 0 ≤ ε / 2 * Real.log ω := mul_nonneg (by linarith) (by linarith)
        linarith
    rw [hS_eq]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ s : Fin N → Bool, model.weight s *
            (ε / 2 * Real.log ω + Sh s / B ^ 2 * (2 * Real.log ω)) := by
          refine Finset.sum_le_sum fun s _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (model.weight_nonneg s)]
          exact mul_le_mul_of_nonneg_left (hbound s) (model.weight_nonneg s)
      _ = (∑ s, model.weight s) * (ε / 2 * Real.log ω)
            + (∑ s, model.weight s * Sh s) / B ^ 2 * (2 * Real.log ω) := by
          rw [Finset.sum_mul, Finset.sum_div, Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s _ => ?_
          ring
      _ ≤ ε * Real.log ω := by
          rw [model.weight_sum_one, hES, one_mul]
          have h2 : primeRecipDeficit f x / B ^ 2 ≤ 1 / B := by
            rw [div_le_div_iff₀ (by positivity) hB0]
            nlinarith
          have h3 : 1 / B ≤ ε / 4 := by
            rw [div_le_iff₀ hB0]
            have := (div_le_iff₀ hε).mp hBε
            linarith
          have h4 := mul_le_mul_of_nonneg_right (h2.trans h3)
            (show 0 ≤ 2 * Real.log ω by linarith)
          linarith

end ErdosDiscrepancy.Impl.LogAveragedElliott.UnitReductionAux
