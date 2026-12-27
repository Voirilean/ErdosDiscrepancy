import Mathlib
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.VKIntegralAux.Section3Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.VKIntegralAux.Lemma32Differencing
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.VKIntegralAux.Lemma33Differencing

set_option maxHeartbeats 1600000

noncomputable section

open scoped BigOperators
open Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-!
# Ford Lemma 3.4: iteration of `j` efficient-differencing steps

This module formalizes Lemma 3.4 of K. Ford, *Vinogradov's integral and bounds
for the Riemann zeta function* (Proc. LMS 85 (2002), arXiv:1910.08209,
pp. 20–22), corresponding to card `M02D6C2A1CAG`.

Given an upper bound `J_{s,k}(Q) ≤ C Q^{2s - k(k+1)/2 + Δ}` for all real
`Q ≥ 1`, an admissible step count `j` satisfying Ford's (3.8) and
`φ_i = VKPhiRec k r Δ j (j - i) ≥ 1/(k+1)`, and short-interval prime supply
`8 k³ ≤ π((1+ω)M) - π(M)` for `M ≥ V`, we iterate Ford's Lemmas 3.2 and 3.3
alternately over `j` levels to deduce
`J_{s+k,k}(P) ≤ k^{3k} (1+ω)^{4s+k²} C P^{2(s+k) - k(k+1)/2 + Δ'}`
for all `P ≥ V^{k+1}`.
-/

/-- Pinned statement of Ford Lemma 3.4 (card `M02D6C2A1CAG`). -/
def VKLemma34Statement : Prop :=
  ∀ (k r s j : ℕ) (C Δ ω V P : ℝ),
    26 ≤ k →
    4 ≤ r → r ≤ k →
    k ≤ s → s ≤ k ^ 3 →
    0 ≤ C →
    (∀ Q : ℝ, 1 ≤ Q →
      (VKCompleteCount s k ⌊Q⌋₊ : ℝ) ≤
        C * Q ^ (2 * (s : ℝ) - (k : ℝ) * ((k : ℝ) + 1) / 2 + Δ)) →
    2 ≤ j → 10 * j ≤ 9 * r →
    ((j - 1 : ℕ) : ℝ) * ((j - 2 : ℕ) : ℝ) ≤
      2 * Δ - ((k - r : ℕ) : ℝ) * ((k - r + 1 : ℕ) : ℝ) →
    (∀ i : ℕ, 1 ≤ i → i ≤ j → 1 / ((k : ℝ) + 1) ≤ VKPhiRec k r Δ j (j - i)) →
    1 / (3 * Real.log (k : ℝ)) ≤ ω → ω ≤ 1 / 2 →
    Real.exp (1.5 + 1.5 / ω) ≤ V →
    (18 / ω) * (k : ℝ) ^ 3 * Real.log (k : ℝ) ≤ V →
    (∀ M : ℝ, V ≤ M → (8 * k ^ 3 : ℕ) ≤ VKPi ((1 + ω) * M) - VKPi M) →
    V ^ (k + 1) ≤ P →
    (VKCompleteCount (s + k) k ⌊P⌋₊ : ℝ) ≤
      (k : ℝ) ^ (3 * k) * (1 + ω) ^ (4 * s + k ^ 2) * C *
        P ^ (2 * ((s + k : ℕ) : ℝ) - (k : ℝ) * ((k : ℝ) + 1) / 2 +
          (Δ * (1 - VKPhiRec k r Δ j (j - 1)) - (k : ℝ) +
            (VKPhiRec k r Δ j (j - 1) / 2) *
              ((k : ℝ) ^ 2 + (k : ℝ) + (r : ℝ) ^ 2 - (r : ℝ))))

/-! ### Section 1: Short-interval variant of Ford Lemma 3.2 -/

private lemma vk_primes_of_vkPi_short (M η : ℝ) (n : ℕ) (hM : 0 ≤ M) (hη : 1 ≤ η)
    (h : n ≤ VKPi (η * M) - VKPi M) :
    ∃ primes : Finset ℕ, primes.card = n ∧
      ∀ p ∈ primes, p.Prime ∧ M < (p : ℝ) ∧ (p : ℝ) ≤ η * M := by
  classical
  have hπ : ∀ x : ℕ, Nat.primeCounting x =
      (Finset.filter Nat.Prime (Finset.range (x + 1))).card := by
    intro x
    have h1 : Nat.primeCounting x = (x + 1).primeCounting' := rfl
    rw [h1, ← Nat.primesBelow_card_eq_primeCounting']
    rfl
  have hab : ⌊M⌋₊ ≤ ⌊η * M⌋₊ := Nat.floor_mono (by nlinarith)
  have hsub : (Finset.filter Nat.Prime (Finset.range (⌊M⌋₊ + 1))) ⊆
      (Finset.filter Nat.Prime (Finset.range (⌊η * M⌋₊ + 1))) :=
    Finset.filter_subset_filter _ (by
      intro x hx
      exact Finset.mem_range.mpr (by
        have := Finset.mem_range.mp hx
        omega))
  have hcard : ((Finset.filter Nat.Prime (Finset.range (⌊η * M⌋₊ + 1))) \
        (Finset.filter Nat.Prime (Finset.range (⌊M⌋₊ + 1)))).card =
      VKPi (η * M) - VKPi M := by
    rw [Finset.card_sdiff hsub]
    unfold VKPi
    rw [hπ, hπ]
  have hnle : n ≤ ((Finset.filter Nat.Prime (Finset.range (⌊η * M⌋₊ + 1))) \
        (Finset.filter Nat.Prime (Finset.range (⌊M⌋₊ + 1)))).card := by
    rw [hcard]; exact h
  obtain ⟨t, htsub, htcard⟩ := Finset.exists_subset_card_eq hnle
  refine ⟨t, htcard, fun p hpmem => ?_⟩
  have hsd := Finset.mem_sdiff.mp (htsub hpmem)
  have hpin := hsd.1
  have hpout := hsd.2
  have hpprime : p.Prime := (Finset.mem_filter.mp hpin).2
  have hplt : p < ⌊η * M⌋₊ + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hpin).1
  have hpgt : ⌊M⌋₊ < p := by
    by_contra hcon
    push_neg at hcon
    exact hpout (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hpprime⟩)
  refine ⟨hpprime, ?_, ?_⟩
  · have h1 : M < ((⌊M⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one M
    have h2 : ((⌊M⌋₊ : ℕ) : ℝ) + 1 ≤ (p : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hpgt
    linarith
  · have h1 : ((⌊η * M⌋₊ : ℕ) : ℝ) ≤ η * M := Nat.floor_le (by positivity)
    have h2 : ((p : ℕ) : ℝ) ≤ ((⌊η * M⌋₊ : ℕ) : ℝ) := by exact_mod_cast (by omega)
    linarith

/-- Short-interval version of Ford Lemma 3.2: when `(M, η M]` (with `1 ≤ η ≤ 2`)
contains at least `8 k³` primes, the prime `p` produced by the five-step
assembly lies in `(M, η M]` and the output system `Φ` keeps the exact same
leading parameter `T`. -/
private theorem vk_lemma32_short_interval
    (k r d s : ℕ) (M η P Q : ℝ) (T : ℤ) (Ψ : Fin k → Polynomial ℤ) (q : ℕ)
    (hk : 4 ≤ k) (hr : 2 ≤ r) (hrk : r ≤ k) (hdr : d ≤ r - 1) (hds : d + 1 ≤ s)
    (hη1 : 1 ≤ η) (hη2 : η ≤ 2)
    (hPM : P ^ ((1 : ℝ) / ((k : ℝ) + 1)) ≤ M) (hMP : M ≤ P ^ ((1 : ℝ) / (r : ℝ)))
    (hQ1 : 32 * (s : ℝ) ^ 2 * M < Q) (hQP : Q ≤ P) (hkM : (k : ℝ) ≤ M)
    (hq : 1 ≤ q)
    (hΨ : VKPolyType k d T Ψ) (hT1 : 1 ≤ T) (hTP : (T : ℝ) ≤ P ^ d)
    (hPi : (8 * k ^ 3 : ℕ) ≤ VKPi (η * M) - VKPi M) :
    ∃ (Φ : Fin k → Polynomial ℤ) (p : ℕ),
      p.Prime ∧ M < (p : ℝ) ∧ (p : ℝ) ≤ η * M ∧
      VKPolyType k d T Φ ∧
      (VKCountK k s P Q Ψ q : ℝ) ≤
        64 * (k : ℝ) ^ 3 * (Nat.factorial k : ℝ) *
          (p : ℝ) ^ (2 * s + (r ^ 2 - r + d ^ 2 - d) / 2) *
          (VKCountL k s P (Q / (p : ℝ)) Φ p q r : ℝ) := by
  classical
  have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hs1' : 1 ≤ s := by omega
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs1'
  have hM0 : (0 : ℝ) ≤ M := by linarith
  have hM1 : (1 : ℝ) ≤ M := by linarith
  have hQpos : (0 : ℝ) < Q := by
    have hpos : (0 : ℝ) < 32 * (s : ℝ) ^ 2 * M := by positivity
    linarith
  have hQ1' : (1 : ℝ) ≤ Q := by
    have hsm : (1 : ℝ) ≤ (s : ℝ) ^ 2 * M := by nlinarith
    nlinarith
  have hPpos : (0 : ℝ) < P := by linarith
  have hP0 : (0 : ℝ) ≤ P := by linarith
  have hQ0 : (0 : ℝ) ≤ Q := by linarith
  have hd1k : d + 1 ≤ k := by omega
  have hdr1 : d + 1 ≤ r := by omega
  obtain ⟨primes, hcard, hpr⟩ := vk_primes_of_vkPi_short M η (8 * k ^ 3) hM0 hη1 hPi
  have hpr2 : ∀ p ∈ primes, p.Prime ∧ M < (p : ℝ) ∧ (p : ℝ) ≤ 2 * M := by
    intro p hp
    obtain ⟨h1, h2, h3⟩ := hpr p hp
    exact ⟨h1, h2, by nlinarith⟩
  have hMb : 4 * k ^ 3 ≤ ⌊M⌋₊ + 1 :=
    vk_lemma32_M_bound k M primes hcard hM0 (fun p hp => (hpr2 p hp).2.2)
  have hP4 : 4 * (k : ℝ) ^ 4 < (⌊P⌋₊ : ℝ) :=
    vk_lemma32_P_floor k r M P hk hr hM0 hP0 hMP hMb
  have hprod : P ^ (k ^ 2 - k) < primes.prod (fun p => (p : ℝ)) :=
    vk_lemma32_prod_lower k M P primes hk hM0 hP0 hPM hcard
      (fun p hp => (hpr2 p hp).2.1) hMb
  obtain ⟨Ψ₀, hΨ₀, hmax⟩ := vk_countK_maximizer k s d P Q T q Ψ hΨ
  obtain ⟨p, hpmem, hPDle⟩ :=
    vk_lemma32_prime_divisibility k s d M P Q T Ψ₀ q primes hk hPpos hd1k hds hkM hΨ₀ hT1 hTP hcard
      hpr2 hprod
  have hpp : p.Prime := (hpr p hpmem).1
  have hpM : M < (p : ℝ) := (hpr p hpmem).2.1
  have hpηM : (p : ℝ) ≤ η * M := (hpr p hpmem).2.2
  have hp2M : (p : ℝ) ≤ 2 * M := (hpr2 p hpmem).2.2
  have hppos : 0 < p := hpp.pos
  have hdp : d < p := by
    have h1 : (d : ℝ) < (k : ℝ) := by exact_mod_cast (show d < k by omega)
    have h2 : (d : ℝ) < (p : ℝ) := by linarith
    exact_mod_cast h2
  have hQ16 : 16 * (s : ℝ) ^ 2 * (p : ℝ) < Q := by
    have h1 : 16 * (s : ℝ) ^ 2 * (p : ℝ) ≤ 16 * (s : ℝ) ^ 2 * (2 * M) :=
      mul_le_mul_of_nonneg_left hp2M (by positivity)
    nlinarith
  have hne : (Finset.range p).Nonempty := ⟨0, Finset.mem_range.mpr hppos⟩
  obtain ⟨c, hcmem, hcmax⟩ := Finset.exists_max_image (Finset.range p)
    (fun c => VKS4Count k s d P Q Ψ₀ q p c) hne
  have hclt : c < p := Finset.mem_range.mp hcmem
  have e1 : VKCountK k s P Q Ψ q ≤ VKCountK k s P Q Ψ₀ q := hmax Ψ hΨ
  have e2 : VKCountK k s P Q Ψ₀ q ≤ 2 * VKDistinctCount k s P Q Ψ₀ q :=
    vk_lemma32_collision_bound k s d P Q T Ψ₀ q hk hs1' hq hQ1' hP4 hΨ₀ hmax
  have e3 : VKDistinctCount k s P Q Ψ₀ q ≤ 8 * k ^ 3 * VKS3Count k s d P Q Ψ₀ q p := hPDle
  have e4 : VKS3Count k s d P Q Ψ₀ q p ≤
      Nat.factorial d * p ^ (2 * s - d) *
        (Finset.range p).sup (fun c => VKS4Count k s d P Q Ψ₀ q p c) :=
    vk_lemma32_s3_to_s4 k s d P Q T Ψ₀ q p hds (by omega) hdp hpp hP0 hQ0 hq hΨ₀
  have e5 : (Finset.range p).sup (fun c => VKS4Count k s d P Q Ψ₀ q p c) ≤
      VKS4Count k s d P Q Ψ₀ q p c :=
    Finset.sup_le (fun i hi => hcmax i hi)
  have e6 : VKS4Count k s d P Q Ψ₀ q p c ≤ 2 * VKS6Count k s d P Q Ψ₀ q p c :=
    vk_lemma32_s4_le_s6 k s d P Q Ψ₀ q p c hs1' hpp hppos hclt hP0 hQ16
  have e7 : VKS6Count k s d P Q Ψ₀ q p c ≤
      Nat.factorial (k - d) * p ^ ((r - d - 1) * (r - d) / 2 + r * d) *
        VKCountL k s P (Q / (p : ℝ)) (VKPhiFromΨ k q Ψ₀ (c : ℤ)) p q r :=
    vk_lemma32_s6_to_l k s d r P Q T Ψ₀ q p c hs1' hdr1 hrk hpp hP0 hQ0 hclt hΨ₀ hT1
  have key : VKCountK k s P Q Ψ q ≤
      32 * k ^ 3 * (Nat.factorial d * Nat.factorial (k - d)) *
        p ^ ((2 * s - d) + ((r - d - 1) * (r - d) / 2 + r * d)) *
        VKCountL k s P (Q / (p : ℝ)) (VKPhiFromΨ k q Ψ₀ (c : ℤ)) p q r := by
    calc VKCountK k s P Q Ψ q
        ≤ 2 * VKDistinctCount k s P Q Ψ₀ q := e1.trans e2
      _ ≤ 2 * (8 * k ^ 3 * VKS3Count k s d P Q Ψ₀ q p) := Nat.mul_le_mul_left _ e3
      _ = 16 * k ^ 3 * VKS3Count k s d P Q Ψ₀ q p := by ring
      _ ≤ 16 * k ^ 3 * (Nat.factorial d * p ^ (2 * s - d) *
            VKS4Count k s d P Q Ψ₀ q p c) :=
          Nat.mul_le_mul_left _ (le_trans e4 (Nat.mul_le_mul_left _ e5))
      _ ≤ 16 * k ^ 3 * (Nat.factorial d * p ^ (2 * s - d) *
            (2 * VKS6Count k s d P Q Ψ₀ q p c)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ e6)
      _ = 32 * k ^ 3 * (Nat.factorial d * p ^ (2 * s - d) *
            VKS6Count k s d P Q Ψ₀ q p c) := by ring
      _ ≤ 32 * k ^ 3 * (Nat.factorial d * p ^ (2 * s - d) *
            (Nat.factorial (k - d) * p ^ ((r - d - 1) * (r - d) / 2 + r * d) *
              VKCountL k s P (Q / (p : ℝ)) (VKPhiFromΨ k q Ψ₀ (c : ℤ)) p q r)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ e7)
      _ = 32 * k ^ 3 * (Nat.factorial d * Nat.factorial (k - d)) *
            p ^ ((2 * s - d) + ((r - d - 1) * (r - d) / 2 + r * d)) *
            VKCountL k s P (Q / (p : ℝ)) (VKPhiFromΨ k q Ψ₀ (c : ℤ)) p q r := by
          rw [pow_add]; ring
  have hexp : (2 * s - d) + ((r - d - 1) * (r - d) / 2 + r * d)
      = 2 * s + (r ^ 2 - r + d ^ 2 - d) / 2 := by
    have h := vk_lemma32_exp_identity r d s hdr1 hds
    omega
  have hfac : Nat.factorial d * Nat.factorial (k - d) ≤ Nat.factorial k :=
    vk_lemma32_factorial_le k d (by omega)
  rw [hexp] at key
  have key' : VKCountK k s P Q Ψ q ≤
      64 * k ^ 3 * Nat.factorial k *
        p ^ (2 * s + (r ^ 2 - r + d ^ 2 - d) / 2) *
        VKCountL k s P (Q / (p : ℝ)) (VKPhiFromΨ k q Ψ₀ (c : ℤ)) p q r := by
    refine le_trans key ?_
    have step1 : 32 * k ^ 3 * (Nat.factorial d * Nat.factorial (k - d)) ≤
        64 * k ^ 3 * Nat.factorial k :=
      Nat.mul_le_mul (by omega) hfac
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ step1)
  refine ⟨VKPhiFromΨ k q Ψ₀ (c : ℤ), p, hpp, hpM, hpηM,
    (vk_lemma32_defs).2.2 k d q T Ψ₀ (c : ℤ) hΨ₀, ?_⟩
  exact_mod_cast key'

/-! ### Section 2: Elementary helpers (`VKIdPoly`, `VKCountL` base case, arithmetic) -/

private lemma vkIdPoly_polyType (k : ℕ) : VKPolyType k 0 1 (VKIdPoly k) := by
  refine ⟨0, fun j => ⟨fun h => absurd h (by omega), fun _ => ?_⟩⟩
  simp only [VKIdPoly, Nat.sub_zero, Polynomial.natDegree_X_pow,
    Polynomial.leadingCoeff_X_pow, pow_zero, mul_one]
  refine ⟨trivial, ?_⟩
  have hpos : 0 < Nat.factorial (j.val + 1) := Nat.factorial_pos _
  rw [Nat.div_self hpos]
  simp

/-- Base case of the downward induction: when `p^r > P`, the congruence
`z_i ≡ w_i (mod p^r)` forces `z_i = w_i` for every `i`, so
`L_s(P, Q; Φ; p, q, r) ≤ ⌊P⌋₊^k J_{s,k}(⌊Q⌋₊)`. -/
private lemma vkCountL_le_of_lt_pow
    (k s : ℕ) (P Q : ℝ) (Φ : Fin k → Polynomial ℤ) (p q r : ℕ)
    (hp : p.Prime) (hq : 1 ≤ q) (hPr : P < (p : ℝ) ^ r) :
    VKCountL k s P Q Φ p q r ≤ ⌊P⌋₊ ^ k * VKCompleteCount s k ⌊Q⌋₊ := by
  classical
  have hfloor_lt : ⌊P⌋₊ < p ^ r := by
    by_cases hP0 : 0 ≤ P
    · have h1 : ((⌊P⌋₊ : ℕ) : ℝ) ≤ P := Nat.floor_le hP0
      have h2 : ((⌊P⌋₊ : ℕ) : ℝ) < ((p ^ r : ℕ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast h2
    · push_neg at hP0
      rw [Nat.floor_of_nonpos hP0.le]
      exact pow_pos hp.pos r
  have hpq_ne : ∀ m : ℕ, (((p * q : ℕ) : ℤ) ^ m) ≠ 0 := by
    intro m
    have hpos : 0 < p * q := Nat.mul_pos hp.pos (by omega)
    exact pow_ne_zero m (by exact_mod_cast hpos.ne')
  let f : { t : ((Fin k → Fin ⌊P⌋₊) × (Fin k → Fin ⌊P⌋₊)) ×
                ((Fin s → Fin ⌊Q⌋₊) × (Fin s → Fin ⌊Q⌋₊)) //
            VKCountLCond k s ⌊P⌋₊ ⌊Q⌋₊ Φ p q r t } →
          (Fin k → Fin ⌊P⌋₊) ×
          { xy : (Fin s → Fin ⌊Q⌋₊) × (Fin s → Fin ⌊Q⌋₊) //
            ∀ j : Fin k, ∑ i : Fin s, ((xy.1 i).val + 1) ^ (j.val + 1) =
                           ∑ i : Fin s, ((xy.2 i).val + 1) ^ (j.val + 1) } :=
    fun t =>
      (t.1.1.1, ⟨t.1.2, by
        have hzw : t.1.1.1 = t.1.1.2 := by
          funext i
          apply Fin.ext
          have hmod : (t.1.1.1 i).val + 1 ≡ (t.1.1.2 i).val + 1 [MOD p ^ r] := t.2.1 i
          have hmod' : (t.1.1.1 i).val ≡ (t.1.1.2 i).val [MOD p ^ r] :=
            Nat.ModEq.add_right_cancel' 1 hmod
          have h1 : (t.1.1.1 i).val < p ^ r := lt_trans (t.1.1.1 i).isLt hfloor_lt
          have h2 : (t.1.1.2 i).val < p ^ r := lt_trans (t.1.1.2 i).isLt hfloor_lt
          rw [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod'
          exact hmod'
        intro j
        have heq := t.2.2 j
        rw [hzw] at heq
        have hzero : (∑ i : Fin k, ((Φ j).eval (((t.1.1.2 i).val + 1 : ℕ) : ℤ) -
                       (Φ j).eval (((t.1.1.2 i).val + 1 : ℕ) : ℤ))) = 0 := by simp
        rw [hzero, zero_add] at heq
        have hsum0 : (∑ i : Fin s, ((((t.1.2.1 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1) -
                       (((t.1.2.2 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1))) = 0 := by
          rcases mul_eq_zero.mp heq with h | h
          · exact absurd h (hpq_ne (j.val + 1))
          · exact h
        rw [Finset.sum_sub_distrib, sub_eq_zero] at hsum0
        apply Nat.cast_injective (R := ℤ)
        push_cast
        exact hsum0⟩)
  have hf : Function.Injective f := by
    intro t t' h
    have hzw : t.1.1.1 = t.1.1.2 := by
      funext i
      apply Fin.ext
      have hmod' : (t.1.1.1 i).val ≡ (t.1.1.2 i).val [MOD p ^ r] :=
        Nat.ModEq.add_right_cancel' 1 (t.2.1 i)
      have h1 : (t.1.1.1 i).val < p ^ r := lt_trans (t.1.1.1 i).isLt hfloor_lt
      have h2 : (t.1.1.2 i).val < p ^ r := lt_trans (t.1.1.2 i).isLt hfloor_lt
      rw [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod'
      exact hmod'
    have hzw' : t'.1.1.1 = t'.1.1.2 := by
      funext i
      apply Fin.ext
      have hmod' : (t'.1.1.1 i).val ≡ (t'.1.1.2 i).val [MOD p ^ r] :=
        Nat.ModEq.add_right_cancel' 1 (t'.2.1 i)
      have h1 : (t'.1.1.1 i).val < p ^ r := lt_trans (t'.1.1.1 i).isLt hfloor_lt
      have h2 : (t'.1.1.2 i).val < p ^ r := lt_trans (t'.1.1.2 i).isLt hfloor_lt
      rw [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod'
      exact hmod'
    have h1 : t.1.1.1 = t'.1.1.1 := by simpa [f] using congrArg Prod.fst h
    have h2 : t.1.2 = t'.1.2 := by simpa [f] using congrArg (fun x => x.2.1) h
    apply Subtype.ext
    apply Prod.ext
    · apply Prod.ext h1
      rw [← hzw, ← hzw', h1]
    · exact h2
  have hcard := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod] at hcard
  simp only [Fintype.card_fun, Fintype.card_fin] at hcard
  unfold VKCountL VKCompleteCount
  rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card]
  rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card] at hcard
  exact hcard

private lemma le_of_sq_le_sq {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  nlinarith [sq_nonneg (a - b)]

private lemma nat_le_sq (n : ℕ) : n ≤ n ^ 2 := by
  cases n with
  | zero => simp
  | succ m =>
    calc m + 1 = (m + 1) * 1 := by ring
      _ ≤ (m + 1) * (m + 1) := Nat.mul_le_mul_left _ (by omega)
      _ = (m + 1) ^ 2 := by ring

private lemma two_dvd_sq_sub_self (n : ℕ) : 2 ∣ n ^ 2 - n := by
  have hEq : n ^ 2 - n = n * (n - 1) := by
    rw [pow_two, Nat.mul_sub, Nat.mul_one]
  rw [hEq]
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · exact dvd_mul_of_dvd_left ⟨m, by omega⟩ _
  · exact dvd_mul_of_dvd_right ⟨m, by omega⟩ _

private lemma cast_half_r2_d2 (r d : ℕ) :
    (((r ^ 2 - r + d ^ 2 - d) / 2 : ℕ) : ℝ) =
      ((r : ℝ) ^ 2 - (r : ℝ) + (d : ℝ) ^ 2 - (d : ℝ)) / 2 := by
  have hr : r ≤ r ^ 2 := nat_le_sq r
  have hd : d ≤ d ^ 2 := nat_le_sq d
  have hdvd : 2 ∣ r ^ 2 - r + d ^ 2 - d := by
    rw [Nat.add_sub_assoc hd]
    exact Nat.dvd_add (two_dvd_sq_sub_self r) (two_dvd_sq_sub_self d)
  have hmul : (2 : ℝ) * (((r ^ 2 - r + d ^ 2 - d) / 2 : ℕ) : ℝ) =
      ((r ^ 2 - r + d ^ 2 - d : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_div_cancel' hdvd
  have hcast : ((r ^ 2 - r + d ^ 2 - d : ℕ) : ℝ) =
      (r : ℝ) ^ 2 - (r : ℝ) + (d : ℝ) ^ 2 - (d : ℝ) := by
    rw [Nat.add_sub_assoc hd, Nat.cast_add, Nat.cast_sub hr, Nat.cast_sub hd]
    push_cast
    ring
  linarith

/-! ### Section 3: Properties of `VKPhiRec` and the final constant bounds -/

/-- Upper bound `φ_i ≤ 1 / r` for `1 ≤ i ≤ j`, proved by downward induction
using `(j - 1)(j - 2) ≤ 2Δ - (k - r)(k - r + 1)` and `φ_i ≥ 1/(k+1) > 0`. -/
private lemma vkPhiRec_le_inv_r
    (k r j : ℕ) (Δ : ℝ)
    (hk : 26 ≤ k) (hr : 4 ≤ r) (hrk : r ≤ k)
    (hj2 : 2 ≤ j)
    (hΔ : ((j - 1 : ℕ) : ℝ) * ((j - 2 : ℕ) : ℝ) ≤
      2 * Δ - ((k - r : ℕ) : ℝ) * ((k - r + 1 : ℕ) : ℝ))
    (hφ_pos : ∀ i : ℕ, 1 ≤ i → i ≤ j → 0 ≤ VKPhiRec k r Δ j (j - i)) :
    ∀ n : ℕ, n ≤ j - 1 → VKPhiRec k r Δ j n ≤ 1 / (r : ℝ) := by
  intro n
  induction n with
  | zero =>
    intro _
    simp [VKPhiRec]
  | succ n ih =>
    intro hn
    have hprev : VKPhiRec k r Δ j n ≤ 1 / (r : ℝ) := ih (by omega)
    have hprev_nonneg : 0 ≤ VKPhiRec k r Δ j n := by
      have hi := hφ_pos (j - n) (by omega) (by omega)
      have heq : j - (j - n) = n := by omega
      rwa [heq] at hi
    set J : ℕ := j - (n + 1) with hJ
    have hJle : J ≤ j - 1 := by omega
    have hJ_prod : (J : ℝ) ^ 2 - (J : ℝ) ≤ ((j - 1 : ℕ) : ℝ) * ((j - 2 : ℕ) : ℝ) := by
      have h1 : (J : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := by exact_mod_cast hJle
      by_cases hJ0 : J = 0
      · rw [hJ0]
        have hnn : (0 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) * ((j - 2 : ℕ) : ℝ) := by positivity
        simpa using hnn
      · have hJ1 : 1 ≤ J := by omega
        have h2 : (J : ℝ) - 1 ≤ ((j - 2 : ℕ) : ℝ) := by
          have : J - 1 ≤ j - 2 := by omega
          have hsub : ((J - 1 : ℕ) : ℝ) = (J : ℝ) - 1 := by
            rw [Nat.cast_sub hJ1, Nat.cast_one]
          rw [← hsub]
          exact_mod_cast this
        have hJ_nn : (0 : ℝ) ≤ (J : ℝ) - 1 := by
          have : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ1
          linarith
        have hJ_nn' : (0 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := by positivity
        nlinarith
    have hkr_cast : ((k - r : ℕ) : ℝ) = (k : ℝ) - (r : ℝ) := Nat.cast_sub hrk
    have hkr1_cast : ((k - r + 1 : ℕ) : ℝ) = (k : ℝ) - (r : ℝ) + 1 := by
      rw [Nat.cast_add, hkr_cast, Nat.cast_one]
    have hnum_le : (k : ℝ) ^ 2 + (k : ℝ) + (r : ℝ) ^ 2 - (r : ℝ) +
        (J : ℝ) ^ 2 - (J : ℝ) - 2 * Δ ≤ 2 * (k : ℝ) * (r : ℝ) := by
      rw [hkr_cast, hkr1_cast] at hΔ
      linarith
    have hkr_pos : (0 : ℝ) < 4 * (k : ℝ) * (r : ℝ) := by positivity
    have hα_le : ((k : ℝ) ^ 2 + (k : ℝ) + (r : ℝ) ^ 2 - (r : ℝ) +
        (J : ℝ) ^ 2 - (J : ℝ) - 2 * Δ) / (4 * (k : ℝ) * (r : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hkr_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
    simp only [VKPhiRec]
    have hmul : (((k : ℝ) ^ 2 + (k : ℝ) + (r : ℝ) ^ 2 - (r : ℝ) +
        (J : ℝ) ^ 2 - (J : ℝ) - 2 * Δ) / (4 * (k : ℝ) * (r : ℝ))) *
        VKPhiRec k r Δ j n ≤ (1 / 2) * (1 / (r : ℝ)) := by
      calc (((k : ℝ) ^ 2 + (k : ℝ) + (r : ℝ) ^ 2 - (r : ℝ) +
            (J : ℝ) ^ 2 - (J : ℝ) - 2 * Δ) / (4 * (k : ℝ) * (r : ℝ))) *
            VKPhiRec k r Δ j n
          ≤ (1 / 2) * VKPhiRec k r Δ j n :=
            mul_le_mul_of_nonneg_right hα_le hprev_nonneg
        _ ≤ (1 / 2) * (1 / (r : ℝ)) :=
            mul_le_mul_of_nonneg_left hprev (by norm_num)
    have hhalf : 1 / (2 * (r : ℝ)) + (1 / 2) * (1 / (r : ℝ)) = 1 / (r : ℝ) := by
      field_simp [hr_ne]
      ring
    linarith

/-- Elementary constant bound for `k ≥ 26`:
`64 k³ k! * max((2k)^k, 2^{2k+8} k³ k!) ≤ k^{3k}`. -/
private lemma vk_lemma34_const_bound (k : ℕ) (hk : 26 ≤ k) :
    64 * (k : ℝ) ^ 3 * (Nat.factorial k : ℝ) *
      max ((2 * (k : ℝ)) ^ k) ((2 : ℝ) ^ (2 * k + 8) * (k : ℝ) ^ 3 * (Nat.factorial k : ℝ)) ≤
      (k : ℝ) ^ (3 * k) := by
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hk16 : (16 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 16 ≤ k by omega)
  have hfac_nat : Nat.factorial k ≤ k ^ k := Nat.factorial_le_pow k
  have hfac : (Nat.factorial k : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast hfac_nat
  have h64 : (64 : ℝ) = (2 : ℝ) ^ 6 := by norm_num
  have h16_pow : ∀ m : ℕ, (2 : ℝ) ^ (4 * m) ≤ (k : ℝ) ^ m := by
    intro m
    calc (2 : ℝ) ^ (4 * m) = ((2 : ℝ) ^ 4) ^ m := by rw [pow_mul]
      _ = (16 : ℝ) ^ m := by norm_num
      _ ≤ (k : ℝ) ^ m := pow_le_pow_left₀ (by norm_num) hk16 m
  rw [mul_max_of_nonneg _ _ (by positivity)]
  apply max_le
  · -- Branch 1: `64 k³ k! * (2k)^k ≤ k^{3k}`
    have hpow : (2 : ℝ) ^ (k + 6) ≤ (k : ℝ) ^ (k - 3) := by
      calc (2 : ℝ) ^ (k + 6) ≤ (2 : ℝ) ^ (4 * (k - 3)) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ (k : ℝ) ^ (k - 3) := h16_pow (k - 3)
    have hsplit : (k : ℝ) ^ (3 * k) = (k : ℝ) ^ (k - 3) * (k : ℝ) ^ 3 * (k : ℝ) ^ k * (k : ℝ) ^ k := by
      rw [← pow_add, ← pow_add, ← pow_add]
      congr 1
      omega
    calc 64 * (k : ℝ) ^ 3 * (Nat.factorial k : ℝ) * (2 * (k : ℝ)) ^ k
        = (2 : ℝ) ^ (k + 6) * (k : ℝ) ^ 3 * (Nat.factorial k : ℝ) * (k : ℝ) ^ k := by
          rw [mul_pow, h64, pow_add]; ring
      _ ≤ (k : ℝ) ^ (k - 3) * (k : ℝ) ^ 3 * (k : ℝ) ^ k * (k : ℝ) ^ k := by
          have h1 : (2 : ℝ) ^ (k + 6) * (k : ℝ) ^ 3 ≤ (k : ℝ) ^ (k - 3) * (k : ℝ) ^ 3 :=
            mul_le_mul_of_nonneg_right hpow (by positivity)
          have h2 : (2 : ℝ) ^ (k + 6) * (k : ℝ) ^ 3 * (Nat.factorial k : ℝ) ≤
              (k : ℝ) ^ (k - 3) * (k : ℝ) ^ 3 * (k : ℝ) ^ k :=
            mul_le_mul h1 hfac (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (k : ℝ) ^ (3 * k) := hsplit.symm
  · -- Branch 2: `64 k³ k! * (2^{2k+8} k³ k!) ≤ k^{3k}`
    have hpow : (2 : ℝ) ^ (2 * k + 14) ≤ (k : ℝ) ^ (k - 6) := by
      calc (2 : ℝ) ^ (2 * k + 14) ≤ (2 : ℝ) ^ (4 * (k - 6)) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ (k : ℝ) ^ (k - 6) := h16_pow (k - 6)
    have hsplit : (k : ℝ) ^ (3 * k) = (k : ℝ) ^ (k - 6) * (k : ℝ) ^ 6 * ((k : ℝ) ^ k * (k : ℝ) ^ k) := by
      rw [← pow_add, ← pow_add, ← pow_add]
      congr 1
      omega
    calc 64 * (k : ℝ) ^ 3 * (Nat.factorial k : ℝ) *
          ((2 : ℝ) ^ (2 * k + 8) * (k : ℝ) ^ 3 * (Nat.factorial k : ℝ))
        = (2 : ℝ) ^ (2 * k + 14) * (k : ℝ) ^ 6 *
            ((Nat.factorial k : ℝ) * (Nat.factorial k : ℝ)) := by
          rw [h64]
          have h2e : (2 : ℝ) ^ 6 * (2 : ℝ) ^ (2 * k + 8) = (2 : ℝ) ^ (2 * k + 14) := by
            rw [← pow_add]; congr 1; omega
          calc (2 : ℝ) ^ 6 * (k : ℝ) ^ 3 * (Nat.factorial k : ℝ) *
                ((2 : ℝ) ^ (2 * k + 8) * (k : ℝ) ^ 3 * (Nat.factorial k : ℝ))
              = ((2 : ℝ) ^ 6 * (2 : ℝ) ^ (2 * k + 8)) * ((k : ℝ) ^ 3 * (k : ℝ) ^ 3) *
                  ((Nat.factorial k : ℝ) * (Nat.factorial k : ℝ)) := by ring
            _ = (2 : ℝ) ^ (2 * k + 14) * (k : ℝ) ^ 6 *
                  ((Nat.factorial k : ℝ) * (Nat.factorial k : ℝ)) := by
              rw [h2e]; ring
      _ ≤ (k : ℝ) ^ (k - 6) * (k : ℝ) ^ 6 * ((k : ℝ) ^ k * (k : ℝ) ^ k) := by
          have h1 : (2 : ℝ) ^ (2 * k + 14) * (k : ℝ) ^ 6 ≤ (k : ℝ) ^ (k - 6) * (k : ℝ) ^ 6 :=
            mul_le_mul_of_nonneg_right hpow (by positivity)
          have h2 : (Nat.factorial k : ℝ) * (Nat.factorial k : ℝ) ≤ (k : ℝ) ^ k * (k : ℝ) ^ k :=
            mul_le_mul hfac hfac (by positivity) (by positivity)
          exact mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = (k : ℝ) ^ (3 * k) := hsplit.symm

/-! ### Section 4: Main theorem (`VKLemma34Statement`) -/

/-- **Ford Lemma 3.4 (iteration of `j` efficient-differencing steps)**, i.e. the
pinned statement `VKLemma34Statement` of card `M02D6C2A1CAG`. -/
theorem vk_lemma34_iteration : VKLemma34Statement := by
  intro k r s j C Δ ω V P hk hr hrk hks hsk3 hC0 hJbound hj2 hjr hΔ hφ_lb
    hω_lb hω_ub hV_exp hV_k3 hPi hP_lb
  classical
  -- Basic positivity and parameter bounds
  have hkR : (26 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hrR : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hrkR : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hrk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hk_le_k3 : (k : ℝ) ≤ (k : ℝ) ^ 3 := by
    have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    have h : (k : ℝ) * 1 ≤ (k : ℝ) * (k : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hk2 hk_pos.le
    linarith [show (k : ℝ) * (k : ℝ) ^ 2 = (k : ℝ) ^ 3 by ring]
  have hlogk_ge1 : (1 : ℝ) ≤ Real.log (k : ℝ) := by
    have hexp : Real.exp 1 ≤ (k : ℝ) := by
      have h1 := Real.exp_one_lt_d9
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (k : ℝ) := Real.log_le_log (Real.exp_pos 1) hexp
  have hω_pos : 0 < ω := lt_of_lt_of_le (by positivity) hω_lb
  have hη1 : (1 : ℝ) ≤ 1 + ω := by linarith
  have hη2 : 1 + ω ≤ (2 : ℝ) := by linarith
  set η : ℝ := 1 + ω with hη_def
  have hη_pos : 0 < η := by linarith
  have hV_ge_36k3 : 36 * (k : ℝ) ^ 3 ≤ V := by
    have h1 : (36 : ℝ) ≤ 18 / ω := by
      rw [le_div_iff₀ hω_pos]
      linarith
    calc 36 * (k : ℝ) ^ 3 = 36 * (k : ℝ) ^ 3 * 1 := by ring
      _ ≤ (18 / ω) * (k : ℝ) ^ 3 * Real.log (k : ℝ) := by
        have h2 : 36 * (k : ℝ) ^ 3 ≤ (18 / ω) * (k : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
        exact mul_le_mul h2 hlogk_ge1 (by norm_num) (by positivity)
      _ ≤ V := hV_k3
  have hV_gt1 : 1 < V := by linarith
  have hV_pos : 0 < V := by linarith
  have hP_ge_V : V ≤ P := by
    calc V = V ^ 1 := (pow_one V).symm
      _ ≤ V ^ (k + 1) := pow_le_pow_right₀ hV_gt1.le (by omega)
      _ ≤ P := hP_lb
  have hP_gt1 : 1 < P := lt_of_lt_of_le hV_gt1 hP_ge_V
  have hP_pos : 0 < P := by linarith
  have hP1 : (1 : ℝ) ≤ P := hP_gt1.le
  -- Set up `φ`, `M`, `S`, `Q`, `λ`, `K₀`, `b`
  let φ : ℕ → ℝ := fun i => VKPhiRec k r Δ j (j - i)
  have hφ_bounds : ∀ i : ℕ, 1 ≤ i → i ≤ j →
      1 / ((k : ℝ) + 1) ≤ φ i ∧ φ i ≤ 1 / (r : ℝ) := by
    intro i hi1 hij
    refine ⟨hφ_lb i hi1 hij, ?_⟩
    have hpos : ∀ m : ℕ, 1 ≤ m → m ≤ j → 0 ≤ VKPhiRec k r Δ j (j - m) := by
      intro m hm1 hmj
      have := hφ_lb m hm1 hmj
      have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    exact vkPhiRec_le_inv_r k r j Δ hk hr hrk hj2 hΔ hpos (j - i) (by omega)
  let M : ℕ → ℝ := fun i => P ^ (φ i)
  let S : ℕ → ℝ := fun i => ∑ t ∈ Finset.range i, φ (t + 1)
  let Q : ℕ → ℝ := fun i => P ^ (1 - S i)
  have hS_step : ∀ i : ℕ, S (i + 1) = S i + φ (i + 1) := fun i =>
    Finset.sum_range_succ (fun t => φ (t + 1)) i
  have hS_le : ∀ i : ℕ, i ≤ j → S i ≤ 9 / 10 := by
    intro i hij
    have h1 : S i ≤ ∑ _t ∈ Finset.range i, (1 / (r : ℝ)) := by
      refine Finset.sum_le_sum fun t ht => ?_
      have ht' : t < i := Finset.mem_range.mp ht
      exact (hφ_bounds (t + 1) (by omega) (by omega)).2
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    have h2 : (i : ℝ) * (1 / (r : ℝ)) ≤ 9 / 10 := by
      rw [mul_one_div, div_le_iff₀ hr_pos]
      have : (10 * i : ℕ) ≤ 9 * r := by omega
      have : (10 : ℝ) * (i : ℝ) ≤ 9 * (r : ℝ) := by exact_mod_cast this
      linarith
    linarith
  have hS_nonneg : ∀ i : ℕ, i ≤ j → 0 ≤ S i := by
    intro i hij
    refine Finset.sum_nonneg fun t ht => ?_
    have ht' : t < i := Finset.mem_range.mp ht
    have hlb := (hφ_bounds (t + 1) (by omega) (by omega)).1
    have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith
  have hM_bounds : ∀ i : ℕ, 1 ≤ i → i ≤ j →
      V ≤ M i ∧ P ^ ((1 : ℝ) / ((k : ℝ) + 1)) ≤ M i ∧ M i ≤ P ^ ((1 : ℝ) / (r : ℝ)) := by
    intro i hi1 hij
    obtain ⟨hlb, hub⟩ := hφ_bounds i hi1 hij
    have hPM : P ^ ((1 : ℝ) / ((k : ℝ) + 1)) ≤ M i :=
      Real.rpow_le_rpow_of_exponent_le hP1 hlb
    have hMP : M i ≤ P ^ ((1 : ℝ) / (r : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hP1 hub
    have hV_le_PM : V ≤ P ^ ((1 : ℝ) / ((k : ℝ) + 1)) := by
      have h1 : V = (V ^ ((k : ℝ) + 1)) ^ ((1 : ℝ) / ((k : ℝ) + 1)) := by
        rw [← Real.rpow_mul hV_pos.le]
        have hne : (k : ℝ) + 1 ≠ 0 := by linarith
        rw [mul_one_div_cancel hne, Real.rpow_one]
      have h2 : V ^ ((k : ℝ) + 1) ≤ P := by
        have hcast : V ^ ((k : ℝ) + 1) = V ^ (k + 1) := by
          rw [show ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
        rw [hcast]
        exact hP_lb
      rw [h1]
      exact Real.rpow_le_rpow (by positivity) h2 (by positivity)
    exact ⟨le_trans hV_le_PM hPM, hPM, hMP⟩
  have hQ_div : ∀ i : ℕ, Q i / M (i + 1) = Q (i + 1) := by
    intro i
    show P ^ (1 - S i) / P ^ (φ (i + 1)) = P ^ (1 - S (i + 1))
    rw [← Real.rpow_sub hP_pos, hS_step i]
    congr 1
    ring
  have hQ_ge_V2 : ∀ i : ℕ, i ≤ j → V ^ 2 ≤ Q i := by
    intro i hij
    have hexp : (1 : ℝ) / 10 ≤ 1 - S i := by linarith [hS_le i hij]
    have h1 : P ^ ((1 : ℝ) / 10) ≤ Q i := Real.rpow_le_rpow_of_exponent_le hP1 hexp
    have h2 : V ^ (((k : ℝ) + 1) / 10) ≤ P ^ ((1 : ℝ) / 10) := by
      have hP_rpow : V ^ ((k : ℝ) + 1) ≤ P := by
        rw [show ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
        exact hP_lb
      calc V ^ (((k : ℝ) + 1) / 10)
          = (V ^ ((k : ℝ) + 1)) ^ ((1 : ℝ) / 10) := by
            rw [← Real.rpow_mul hV_pos.le]; congr 1; ring
        _ ≤ P ^ ((1 : ℝ) / 10) := Real.rpow_le_rpow (by positivity) hP_rpow (by norm_num)
    have h3 : V ^ 2 ≤ V ^ (((k : ℝ) + 1) / 10) := by
      rw [show V ^ 2 = V ^ ((2 : ℝ)) by exact_mod_cast (Real.rpow_natCast V 2).symm]
      exact Real.rpow_le_rpow_of_exponent_le hV_gt1.le (by linarith)
    linarith
  have hQ_bounds : ∀ i : ℕ, i ≤ j → (1 : ℝ) ≤ Q i ∧ Q i ≤ P := by
    intro i hij
    refine ⟨?_, ?_⟩
    · have hV2 := hQ_ge_V2 i hij
      have : (1 : ℝ) ≤ V ^ 2 := by nlinarith
      linarith
    · have hS0 := hS_nonneg i hij
      calc Q i = P ^ (1 - S i) := rfl
        _ ≤ P ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)
        _ = P := Real.rpow_one P
  have hQ_32s2M : ∀ i : ℕ, i < j → 32 * (s : ℝ) ^ 2 * M (i + 1) < Q i := by
    intro i hij
    have hMpos : 0 < M (i + 1) := Real.rpow_pos_of_pos hP_pos _
    have hQnext : V ^ 2 ≤ Q (i + 1) := hQ_ge_V2 (i + 1) (by omega)
    have hs_le : (s : ℝ) ≤ (k : ℝ) ^ 3 := by exact_mod_cast hsk3
    have h32 : 32 * (s : ℝ) ^ 2 < V ^ 2 := by
      have hs2 : (s : ℝ) ^ 2 ≤ (k : ℝ) ^ 6 := by
        have h1 : (s : ℝ) ^ 2 ≤ ((k : ℝ) ^ 3) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hs_le 2
        linarith [show ((k : ℝ) ^ 3) ^ 2 = (k : ℝ) ^ 6 by ring]
      have hV2 : (36 * (k : ℝ) ^ 3) ^ 2 ≤ V ^ 2 :=
        pow_le_pow_left₀ (by positivity) hV_ge_36k3 2
      have h36 : (36 * (k : ℝ) ^ 3) ^ 2 = 1296 * (k : ℝ) ^ 6 := by ring
      have hk6 : (0 : ℝ) < (k : ℝ) ^ 6 := by positivity
      linarith
    have hlt : 32 * (s : ℝ) ^ 2 < Q i / M (i + 1) := by
      rw [hQ_div i]
      linarith
    exact (lt_div_iff₀ hMpos).mp hlt
  -- Parameters for the downward induction
  set lam : ℝ := 2 * (s : ℝ) - (k : ℝ) * ((k : ℝ) + 1) / 2 + Δ with hlam_def
  set K0 : ℝ := max ((2 * (k : ℝ)) ^ k)
      ((2 : ℝ) ^ (2 * k + 8) * (k : ℝ) ^ 3 * (Nat.factorial k : ℝ)) with hK0_def
  let b : ℕ → ℝ := fun J =>
    2 * (s : ℝ) + ((r : ℝ) ^ 2 - (r : ℝ)) / 2 + ((J : ℝ) ^ 2 + 3 * (J : ℝ) + 4) / 2
  have hK0_ge_one : (1 : ℝ) ≤ K0 := by
    refine le_trans ?_ (le_max_left _ _)
    have : (1 : ℝ) ≤ 2 * (k : ℝ) := by linarith
    exact one_le_pow₀ this
  have hK0_nonneg : 0 ≤ K0 := by linarith
  have hb_nonneg : ∀ J : ℕ, 0 ≤ b J := by
    intro J
    have hr2 : (r : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
    have hJnn : (0 : ℝ) ≤ (J : ℝ) ^ 2 + 3 * (J : ℝ) + 4 := by positivity
    show 0 ≤ 2 * (s : ℝ) + ((r : ℝ) ^ 2 - (r : ℝ)) / 2 + ((J : ℝ) ^ 2 + 3 * (J : ℝ) + 4) / 2
    linarith
  -- Downward induction: for `m = 0, 1, ..., j - 1`, letting `J = j - 1 - m`,
  -- every admissible `Φ` of type `(J, T)` with `1 ≤ T ≤ P^J`, `p > M_{J+1}`, `q ≥ 1`
  -- satisfies `L_s(P, Q_{J+1}; Φ; p, q, r) ≤ K0 * η^{b J} * C * P^k * Q_{J+1}^lam`.
  have hind : ∀ m : ℕ, m ≤ j - 1 →
      ∀ (T : ℤ) (Φ : Fin k → Polynomial ℤ) (p q : ℕ),
        1 ≤ T → (T : ℝ) ≤ P ^ (j - 1 - m) → VKPolyType k (j - 1 - m) T Φ →
        p.Prime → M (j - 1 - m + 1) < (p : ℝ) → 1 ≤ q →
        (VKCountL k s P (Q (j - 1 - m + 1)) Φ p q r : ℝ) ≤
          K0 * η ^ (b (j - 1 - m)) * C * P ^ k * (Q (j - 1 - m + 1)) ^ lam := by
    intro m
    induction m with
    | zero =>
      intro _ T Φ p q _ _ _ hpp hpM hq
      simp only [Nat.sub_zero] at hpM ⊢
      have hj_eq : j - 1 + 1 = j := by omega
      rw [hj_eq] at hpM ⊢
      have hMj : M j = P ^ ((1 : ℝ) / (r : ℝ)) := by
        show P ^ (VKPhiRec k r Δ j (j - j)) = P ^ ((1 : ℝ) / (r : ℝ))
        simp [VKPhiRec]
      have hPr : P < (p : ℝ) ^ r := by
        have h1 : P = (M j) ^ r := by
          rw [hMj, ← Real.rpow_natCast, ← Real.rpow_mul hP_pos.le]
          have hrne : (r : ℝ) ≠ 0 := hr_pos.ne'
          rw [one_div_mul_cancel hrne, Real.rpow_one]
        rw [h1]
        have hMj_pos : 0 ≤ M j := Real.rpow_nonneg hP_pos.le _
        exact pow_lt_pow_left₀ hpM hMj_pos (by omega)
      have hbase_nat := vkCountL_le_of_lt_pow k s P (Q j) Φ p q r hpp hq hPr
      have hbase_real : (VKCountL k s P (Q j) Φ p q r : ℝ) ≤
          ((⌊P⌋₊ : ℕ) : ℝ) ^ k * (VKCompleteCount s k ⌊Q j⌋₊ : ℝ) := by
        exact_mod_cast hbase_nat
      have hflP : ((⌊P⌋₊ : ℕ) : ℝ) ^ k ≤ P ^ k :=
        pow_le_pow_left₀ (by positivity) (Nat.floor_le hP_pos.le) k
      have hJQj := hJbound (Q j) (hQ_bounds j le_rfl).1
      have hηb : (1 : ℝ) ≤ η ^ (b (j - 1)) := Real.one_le_rpow hη1 (hb_nonneg (j - 1))
      have hKη : (1 : ℝ) ≤ K0 * η ^ (b (j - 1)) := by nlinarith
      have hCQ_nn : 0 ≤ C * P ^ k * (Q j) ^ lam :=
        mul_nonneg (mul_nonneg hC0 (by positivity)) (Real.rpow_nonneg (by linarith [(hQ_bounds j le_rfl).1]) _)
      calc (VKCountL k s P (Q j) Φ p q r : ℝ)
          ≤ ((⌊P⌋₊ : ℕ) : ℝ) ^ k * (VKCompleteCount s k ⌊Q j⌋₊ : ℝ) := hbase_real
        _ ≤ P ^ k * (C * (Q j) ^ lam) :=
            mul_le_mul hflP hJQj (by positivity) (by positivity)
        _ = 1 * (C * P ^ k * (Q j) ^ lam) := by ring
        _ ≤ (K0 * η ^ (b (j - 1))) * (C * P ^ k * (Q j) ^ lam) :=
            mul_le_mul_of_nonneg_right hKη hCQ_nn
        _ = K0 * η ^ (b (j - 1)) * C * P ^ k * (Q j) ^ lam := by ring
    | succ m ih =>
      intro hm T Φ p q hT1 hTP hΦ hpp hpM hq
      set J : ℕ := j - 1 - (m + 1) with hJ_def
      have hJ1_eq : j - 1 - m = J + 1 := by omega
      have hJ_lt_j : J + 1 < j := by omega
      have hJ_le_r : J + 1 ≤ r - 1 := by omega
      have hJ_le_k2 : J + 2 ≤ k := by omega
      have hJ_le_s : J ≤ s := by omega
      -- Step A: Apply Ford Lemma 3.3 to `L_s(P, Q_{J+1}; Φ; p, q, r)`
      have hQ1_pos : (0 : ℝ) < Q (J + 1) := by linarith [(hQ_bounds (J + 1) (by omega)).1]
      obtain ⟨T', Υ, hT'1, _, hT'le, hΥ, hL33⟩ :=
        vk_lemma33_differencing k s J r p q T Φ P (Q (J + 1))
          hJ_le_s (by omega) hrk hJ_le_k2 hq hpp hT1 hΦ hP1 hQ1_pos.le
      have hT'P : (T' : ℝ) ≤ P ^ (J + 1) := by
        calc (T' : ℝ) ≤ P * (T : ℝ) := hT'le
          _ ≤ P * P ^ J := mul_le_mul_of_nonneg_left hTP hP_pos.le
          _ = P ^ (J + 1) := by rw [pow_succ']
      have hJ_Q1 := hJbound (Q (J + 1)) (hQ_bounds (J + 1) (by omega)).1
      refine le_trans hL33 ?_
      rw [mul_max_of_nonneg _ _ (by positivity)]
      apply max_le
      · -- First branch of Lemma 3.3: `(2P)^k * k^k * J_{s,k}(Q_{J+1})`
        have h2k_le : (2 * (k : ℝ)) ^ k ≤ K0 := le_max_left _ _
        have hηb : (1 : ℝ) ≤ η ^ (b J) := Real.one_le_rpow hη1 (hb_nonneg J)
        have h2k_le' : (2 * (k : ℝ)) ^ k ≤ K0 * η ^ (b J) := by
          calc (2 * (k : ℝ)) ^ k = (2 * (k : ℝ)) ^ k * 1 := (mul_one _).symm
            _ ≤ K0 * η ^ (b J) := mul_le_mul h2k_le hηb (by norm_num) hK0_nonneg
        calc (2 * P) ^ k * ((k : ℝ) ^ k * (VKCompleteCount s k ⌊Q (J + 1)⌋₊ : ℝ))
            = (2 * (k : ℝ)) ^ k * (P ^ k * (VKCompleteCount s k ⌊Q (J + 1)⌋₊ : ℝ)) := by
              rw [mul_pow, mul_pow]; ring
          _ ≤ (2 * (k : ℝ)) ^ k * (P ^ k * (C * (Q (J + 1)) ^ lam)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hJ_Q1 (by positivity)) (by positivity)
          _ = (2 * (k : ℝ)) ^ k * (C * P ^ k * (Q (J + 1)) ^ lam) := by ring
          _ ≤ (K0 * η ^ (b J)) * (C * P ^ k * (Q (J + 1)) ^ lam) :=
              mul_le_mul_of_nonneg_right h2k_le'
                (mul_nonneg (mul_nonneg hC0 (by positivity)) (Real.rpow_nonneg hQ1_pos.le _))
          _ = K0 * η ^ (b J) * C * P ^ k * (Q (J + 1)) ^ lam := by ring
      · -- Second branch of Lemma 3.3: apply short-interval Lemma 3.2 to `K_s(P, Q_{J+1}; Υ; pq)`
        have hM2_b := hM_bounds (J + 2) (by omega) (by omega)
        have hM2_ge_k : (k : ℝ) ≤ M (J + 2) := by linarith [hM2_b.1]
        have h32_2 := hQ_32s2M (J + 1) hJ_lt_j
        have hpq1 : 1 ≤ p * q := Nat.mul_pos hpp.pos (by omega)
        obtain ⟨Φ', p', hpp', hp'M, hp'ηM, hΦ', hK32⟩ :=
          vk_lemma32_short_interval k r (J + 1) s (M (J + 2)) η P (Q (J + 1)) T' Υ (p * q)
            (by omega) (by omega) hrk hJ_le_r (by omega) hη1 hη2
            hM2_b.2.1 hM2_b.2.2 h32_2 (hQ_bounds (J + 1) (by omega)).2 hM2_ge_k
            hpq1 hΥ hT'1 hT'P (hPi (M (J + 2)) hM2_b.1)
        -- Monotonicity `Q_{J+1} / p' ≤ Q_{J+2}` and IH at `J + 1`
        have hM2_pos : 0 < M (J + 2) := Real.rpow_pos_of_pos hP_pos _
        have hdiv_le : Q (J + 1) / (p' : ℝ) ≤ Q (J + 2) := by
          rw [← hQ_div (J + 1)]
          exact div_le_div_of_nonneg_left hQ1_pos.le hM2_pos hp'M.le
        have hL_mono : (VKCountL k s P (Q (J + 1) / (p' : ℝ)) Φ' p' (p * q) r : ℝ) ≤
            (VKCountL k s P (Q (J + 2)) Φ' p' (p * q) r : ℝ) := by
          exact_mod_cast VKCountL_mono k s P Φ' p' (p * q) r hdiv_le
        have hIH_raw := ih (by omega)
        rw [hJ1_eq] at hIH_raw
        have hIH := hIH_raw T' Φ' p' (p * q) hT'1 hT'P hΦ' hpp' hp'M hpq1
        set a_next : ℕ := 2 * s + (r ^ 2 - r + (J + 1) ^ 2 - (J + 1)) / 2 with ha_next_def
        have hp'_pow : (p' : ℝ) ^ a_next ≤ (η * M (J + 2)) ^ a_next :=
          pow_le_pow_left₀ (by positivity) hp'ηM a_next
        have hK_bound : (VKCountK k s P (Q (J + 1)) Υ (p * q) : ℝ) ≤
            (64 * (k : ℝ) ^ 3 * (Nat.factorial k : ℝ) * η ^ a_next * K0 * η ^ (b (J + 1))) *
              (C * P ^ k * (M (J + 2)) ^ a_next * (Q (J + 2)) ^ lam) := by
          have h1 : (VKCountK k s P (Q (J + 1)) Υ (p * q) : ℝ) ≤
              64 * (k : ℝ) ^ 3 * (Nat.factorial k : ℝ) * (η * M (J + 2)) ^ a_next *
                (K0 * η ^ (b (J + 1)) * C * P ^ k * (Q (J + 2)) ^ lam) := by
            refine le_trans hK32 ?_
            have hL_le : (VKCountL k s P (Q (J + 1) / (p' : ℝ)) Φ' p' (p * q) r : ℝ) ≤
                K0 * η ^ (b (J + 1)) * C * P ^ k * (Q (J + 2)) ^ lam :=
              le_trans hL_mono hIH
            have hA : 64 * (k : ℝ) ^ 3 * (Nat.factorial k : ℝ) * (p' : ℝ) ^ a_next ≤
                64 * (k : ℝ) ^ 3 * (Nat.factorial k : ℝ) * (η * M (J + 2)) ^ a_next :=
              mul_le_mul_of_nonneg_left hp'_pow (by positivity)
            exact mul_le_mul hA hL_le (by positivity) (by positivity)
          rw [mul_pow] at h1
          linarith
        -- Exact cancellation of the extra power of `P` via `VKPhiRec`
        have ha_real : (a_next : ℝ) =
            2 * (s : ℝ) + ((r : ℝ) ^ 2 - (r : ℝ) + ((J + 1 : ℕ) : ℝ) ^ 2 - ((J + 1 : ℕ) : ℝ)) / 2 := by
          rw [ha_next_def, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, cast_half_r2_d2 r (J + 1)]
        have hφ_rec : φ (J + 1) =
            1 / (2 * (r : ℝ)) +
              (((k : ℝ) ^ 2 + (k : ℝ) + (r : ℝ) ^ 2 - (r : ℝ) +
                  ((J + 1 : ℕ) : ℝ) ^ 2 - ((J + 1 : ℕ) : ℝ) - 2 * Δ) /
                (4 * (k : ℝ) * (r : ℝ))) * φ (J + 2) := by
          show VKPhiRec k r Δ j (j - (J + 1)) = _
          have hsub1 : j - (J + 1) = (j - (J + 2)) + 1 := by omega
          have hsub2 : j - ((j - (J + 2)) + 1) = J + 1 := by omega
          rw [hsub1, VKPhiRec, hsub2]
        have hexp_zero : (k : ℝ) - 2 * (r : ℝ) * (k : ℝ) * φ (J + 1) +
            ((a_next : ℝ) - lam) * φ (J + 2) = 0 := by
          rw [hφ_rec, ha_real, hlam_def]
          have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
          have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
          field_simp [hk_ne, hr_ne]
          ring
        have hP_cancel :
            ((M (J + 1)) ^ (r * k))⁻¹ ^ 2 *
              (P ^ k * (M (J + 2)) ^ a_next * (Q (J + 2)) ^ lam) =
              (Q (J + 1)) ^ lam := by
          have hQ2_eq : (Q (J + 2)) ^ lam = (Q (J + 1)) ^ lam * P ^ (-lam * φ (J + 2)) := by
            rw [← hQ_div (J + 1), Real.div_rpow hQ1_pos.le hM2_pos.le]
            show (Q (J + 1)) ^ lam / (P ^ (φ (J + 2))) ^ lam = _
            rw [← Real.rpow_mul hP_pos.le (φ (J + 2)) lam, div_eq_mul_inv, ← Real.rpow_neg hP_pos.le]
            congr 2; ring
          have hM1_pow : (((M (J + 1)) ^ (r * k))⁻¹) ^ 2 =
              P ^ (-2 * (r : ℝ) * (k : ℝ) * φ (J + 1)) := by
            show (((P ^ (φ (J + 1))) ^ (r * k))⁻¹) ^ 2 = _
            rw [← Real.rpow_natCast (P ^ φ (J + 1)) (r * k), ← Real.rpow_mul hP_pos.le,
              ← Real.rpow_neg hP_pos.le, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hP_pos.le]
            congr 1; push_cast; ring
          have hPk : P ^ k = P ^ (k : ℝ) := (Real.rpow_natCast P k).symm
          have hM2_pow : (M (J + 2)) ^ a_next = P ^ ((a_next : ℝ) * φ (J + 2)) := by
            show (P ^ (φ (J + 2))) ^ a_next = _
            rw [← Real.rpow_natCast, ← Real.rpow_mul hP_pos.le]
            congr 1; ring
          rw [hQ2_eq, hM1_pow, hPk, hM2_pow]
          calc P ^ (-2 * (r : ℝ) * (k : ℝ) * φ (J + 1)) *
                (P ^ (k : ℝ) * P ^ ((a_next : ℝ) * φ (J + 2)) *
                  ((Q (J + 1)) ^ lam * P ^ (-lam * φ (J + 2))))
              = (P ^ (-2 * (r : ℝ) * (k : ℝ) * φ (J + 1)) * P ^ (k : ℝ) *
                  P ^ ((a_next : ℝ) * φ (J + 2)) * P ^ (-lam * φ (J + 2))) *
                  (Q (J + 1)) ^ lam := by ring
            _ = P ^ ((k : ℝ) - 2 * (r : ℝ) * (k : ℝ) * φ (J + 1) +
                  ((a_next : ℝ) - lam) * φ (J + 2)) * (Q (J + 1)) ^ lam := by
                rw [← Real.rpow_add hP_pos, ← Real.rpow_add hP_pos, ← Real.rpow_add hP_pos]
                congr 2; ring
            _ = (Q (J + 1)) ^ lam := by rw [hexp_zero, Real.rpow_zero, one_mul]
        -- Combine constants: `2^{k+1} * √(64 k³ k! K0 η^{a_next + b_{J+1}}) ≤ K0 * η^{b J}`
        have hη_exp : (a_next : ℝ) + b (J + 1) = 2 * b J := by
          rw [ha_real]
          show 2 * (s : ℝ) + ((r : ℝ) ^ 2 - (r : ℝ) + ((J + 1 : ℕ) : ℝ) ^ 2 - ((J + 1 : ℕ) : ℝ)) / 2 +
            (2 * (s : ℝ) + ((r : ℝ) ^ 2 - (r : ℝ)) / 2 +
              (((J + 1 : ℕ) : ℝ) ^ 2 + 3 * ((J + 1 : ℕ) : ℝ) + 4) / 2) =
            2 * (2 * (s : ℝ) + ((r : ℝ) ^ 2 - (r : ℝ)) / 2 + ((J : ℝ) ^ 2 + 3 * (J : ℝ) + 4) / 2)
          push_cast
          ring
        have hconst_sq :
            ((2 : ℝ) ^ (k + 1)) ^ 2 *
              (64 * (k : ℝ) ^ 3 * (Nat.factorial k : ℝ) * η ^ a_next * K0 * η ^ (b (J + 1))) ≤
              (K0 * η ^ (b J)) ^ 2 := by
          have hη_prod : η ^ a_next * η ^ (b (J + 1)) = (η ^ (b J)) ^ 2 := by
            rw [← Real.rpow_natCast η a_next, ← Real.rpow_add hη_pos, hη_exp,
              ← Real.rpow_natCast (η ^ (b J)) 2, ← Real.rpow_mul hη_pos.le]
            congr 1; push_cast; ring
          have h2_pow : ((2 : ℝ) ^ (k + 1)) ^ 2 * 64 = (2 : ℝ) ^ (2 * k + 8) := by
            rw [← pow_mul, show (64 : ℝ) = (2 : ℝ) ^ 6 by norm_num, ← pow_add]
            congr 1; omega
          have hB2_le : (2 : ℝ) ^ (2 * k + 8) * (k : ℝ) ^ 3 * (Nat.factorial k : ℝ) ≤ K0 :=
            le_max_right _ _
          calc ((2 : ℝ) ^ (k + 1)) ^ 2 *
                (64 * (k : ℝ) ^ 3 * (Nat.factorial k : ℝ) * η ^ a_next * K0 * η ^ (b (J + 1)))
              = (((2 : ℝ) ^ (k + 1)) ^ 2 * 64) * (k : ℝ) ^ 3 * (Nat.factorial k : ℝ) *
                  K0 * (η ^ a_next * η ^ (b (J + 1))) := by ring
            _ = ((2 : ℝ) ^ (2 * k + 8) * (k : ℝ) ^ 3 * (Nat.factorial k : ℝ)) *
                  K0 * (η ^ (b J)) ^ 2 := by rw [h2_pow, hη_prod]
            _ ≤ K0 * K0 * (η ^ (b J)) ^ 2 :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hB2_le hK0_nonneg) (by positivity)
            _ = (K0 * η ^ (b J)) ^ 2 := by ring
        -- Assemble the square-root bound
        have hM1_pos : 0 < M (J + 1) := Real.rpow_pos_of_pos hP_pos _
        have hp_inv_le : ((p : ℝ) ^ (r * k))⁻¹ ≤ ((M (J + 1)) ^ (r * k))⁻¹ :=
          inv_anti₀ (pow_pos hM1_pos _) (pow_le_pow_left₀ hM1_pos.le hpM.le _)
        have hprod_le :
            (VKCompleteCount s k ⌊Q (J + 1)⌋₊ : ℝ) *
              (VKCountK k s P (Q (J + 1)) Υ (p * q) : ℝ) ≤
              (C * (Q (J + 1)) ^ lam) *
                ((64 * (k : ℝ) ^ 3 * (Nat.factorial k : ℝ) * η ^ a_next * K0 * η ^ (b (J + 1))) *
                  (C * P ^ k * (M (J + 2)) ^ a_next * (Q (J + 2)) ^ lam)) :=
          mul_le_mul hJ_Q1 hK_bound (by positivity)
            (mul_nonneg hC0 (Real.rpow_nonneg hQ1_pos.le _))
        have hRHS_nn : 0 ≤ K0 * η ^ (b J) * C * (Q (J + 1)) ^ lam :=
          mul_nonneg (mul_nonneg (mul_nonneg hK0_nonneg (Real.rpow_nonneg hη_pos.le _)) hC0)
            (Real.rpow_nonneg hQ1_pos.le _)
        have hsq_le :
            ((2 : ℝ) ^ (k + 1) * ((M (J + 1)) ^ (r * k))⁻¹ *
              Real.sqrt ((VKCompleteCount s k ⌊Q (J + 1)⌋₊ : ℝ) *
                (VKCountK k s P (Q (J + 1)) Υ (p * q) : ℝ))) ^ 2 ≤
              (K0 * η ^ (b J) * C * (Q (J + 1)) ^ lam) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
          calc ((2 : ℝ) ^ (k + 1)) ^ 2 * (((M (J + 1)) ^ (r * k))⁻¹) ^ 2 *
                ((VKCompleteCount s k ⌊Q (J + 1)⌋₊ : ℝ) *
                  (VKCountK k s P (Q (J + 1)) Υ (p * q) : ℝ))
              ≤ ((2 : ℝ) ^ (k + 1)) ^ 2 * (((M (J + 1)) ^ (r * k))⁻¹) ^ 2 *
                  ((C * (Q (J + 1)) ^ lam) *
                    ((64 * (k : ℝ) ^ 3 * (Nat.factorial k : ℝ) * η ^ a_next * K0 * η ^ (b (J + 1))) *
                      (C * P ^ k * (M (J + 2)) ^ a_next * (Q (J + 2)) ^ lam))) :=
                mul_le_mul_of_nonneg_left hprod_le (by positivity)
            _ = (((2 : ℝ) ^ (k + 1)) ^ 2 *
                  (64 * (k : ℝ) ^ 3 * (Nat.factorial k : ℝ) * η ^ a_next * K0 * η ^ (b (J + 1)))) *
                  (C ^ 2 * (Q (J + 1)) ^ lam *
                    ((((M (J + 1)) ^ (r * k))⁻¹) ^ 2 *
                      (P ^ k * (M (J + 2)) ^ a_next * (Q (J + 2)) ^ lam))) := by ring
            _ = (((2 : ℝ) ^ (k + 1)) ^ 2 *
                  (64 * (k : ℝ) ^ 3 * (Nat.factorial k : ℝ) * η ^ a_next * K0 * η ^ (b (J + 1)))) *
                  (C ^ 2 * ((Q (J + 1)) ^ lam * (Q (J + 1)) ^ lam)) := by
                rw [hP_cancel]; ring
            _ ≤ (K0 * η ^ (b J)) ^ 2 * (C ^ 2 * ((Q (J + 1)) ^ lam * (Q (J + 1)) ^ lam)) :=
                mul_le_mul_of_nonneg_right hconst_sq (by positivity)
            _ = (K0 * η ^ (b J) * C * (Q (J + 1)) ^ lam) ^ 2 := by ring
        have hcore :
            (2 : ℝ) ^ (k + 1) * ((M (J + 1)) ^ (r * k))⁻¹ *
              Real.sqrt ((VKCompleteCount s k ⌊Q (J + 1)⌋₊ : ℝ) *
                (VKCountK k s P (Q (J + 1)) Υ (p * q) : ℝ)) ≤
              K0 * η ^ (b J) * C * (Q (J + 1)) ^ lam :=
          le_of_sq_le_sq hRHS_nn hsq_le
        calc (2 * P) ^ k *
              (2 * ((p : ℝ) ^ (r * k))⁻¹ *
                Real.sqrt ((VKCompleteCount s k ⌊Q (J + 1)⌋₊ : ℝ) *
                  (VKCountK k s P (Q (J + 1)) Υ (p * q) : ℝ)))
            = P ^ k * ((2 : ℝ) ^ (k + 1) * ((p : ℝ) ^ (r * k))⁻¹ *
                Real.sqrt ((VKCompleteCount s k ⌊Q (J + 1)⌋₊ : ℝ) *
                  (VKCountK k s P (Q (J + 1)) Υ (p * q) : ℝ))) := by
              rw [mul_pow, pow_succ]; ring
          _ ≤ P ^ k * ((2 : ℝ) ^ (k + 1) * ((M (J + 1)) ^ (r * k))⁻¹ *
                Real.sqrt ((VKCompleteCount s k ⌊Q (J + 1)⌋₊ : ℝ) *
                  (VKCountK k s P (Q (J + 1)) Υ (p * q) : ℝ))) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
              exact mul_le_mul_of_nonneg_left hp_inv_le (by positivity)
          _ ≤ P ^ k * (K0 * η ^ (b J) * C * (Q (J + 1)) ^ lam) :=
              mul_le_mul_of_nonneg_left hcore (by positivity)
          _ = K0 * η ^ (b J) * C * P ^ k * (Q (J + 1)) ^ lam := by ring
  -- Final step: apply short-interval Lemma 3.2 at `d = 0` to `VKIdPoly k` and close with `J = 0`
  have hM1_b := hM_bounds 1 le_rfl (by omega)
  have hM1_ge_k : (k : ℝ) ≤ M 1 := by linarith [hM1_b.1]
  have hQ0_eq : Q 0 = P := by
    show P ^ (1 - ∑ t ∈ Finset.range 0, φ (t + 1)) = P
    simp [Real.rpow_one]
  have h32_0 : 32 * (s : ℝ) ^ 2 * M 1 < P := by
    simpa [hQ0_eq] using hQ_32s2M 0 (by omega)
  obtain ⟨Φ₀, p₁, hpp₁, hp₁M, hp₁ηM, hΦ₀, hK32_0⟩ :=
    vk_lemma32_short_interval k r 0 s (M 1) η P P 1 (VKIdPoly k) 1
      (by omega) (by omega) hrk (by omega) (by omega) hη1 hη2
      hM1_b.2.1 hM1_b.2.2 h32_0 le_rfl hM1_ge_k le_rfl
      (vkIdPoly_polyType k) le_rfl (by simp) (hPi (M 1) hM1_b.1)
  have hM1_pos : 0 < M 1 := Real.rpow_pos_of_pos hP_pos _
  have hdiv_0 : P / (p₁ : ℝ) ≤ Q 1 := by
    rw [← hQ0_eq, ← hQ_div 0, hQ0_eq]
    exact div_le_div_of_nonneg_left hP_pos.le hM1_pos hp₁M.le
  have hL0_mono : (VKCountL k s P (P / (p₁ : ℝ)) Φ₀ p₁ 1 r : ℝ) ≤
      (VKCountL k s P (Q 1) Φ₀ p₁ 1 r : ℝ) := by
    exact_mod_cast VKCountL_mono k s P Φ₀ p₁ 1 r hdiv_0
  have hind0 := hind (j - 1) le_rfl
  simp only [Nat.sub_self, zero_add] at hind0
  have hL0 := hind0 1 Φ₀ p₁ 1 le_rfl (by simp) hΦ₀ hpp₁ hp₁M le_rfl
  set a0 : ℕ := 2 * s + (r ^ 2 - r + 0 ^ 2 - 0) / 2 with ha0_def
  have hp₁_pow : (p₁ : ℝ) ^ a0 ≤ (η * M 1) ^ a0 :=
    pow_le_pow_left₀ (by positivity) hp₁ηM a0
  have hstep_comb : (VKCompleteCount (s + k) k ⌊P⌋₊ : ℝ) ≤
      (64 * (k : ℝ) ^ 3 * (Nat.factorial k : ℝ) * K0) *
        (η ^ a0 * η ^ (b 0)) * C *
        (P ^ k * (M 1) ^ a0 * (Q 1) ^ lam) := by
    have hid : (VKCompleteCount (s + k) k ⌊P⌋₊ : ℝ) =
        (VKCountK k s P P (VKIdPoly k) 1 : ℝ) := by
      exact_mod_cast (VKCountK_idPoly_eq k s P).symm
    rw [hid]
    have h1 : (VKCountK k s P P (VKIdPoly k) 1 : ℝ) ≤
        64 * (k : ℝ) ^ 3 * (Nat.factorial k : ℝ) * (η * M 1) ^ a0 *
          (K0 * η ^ (b 0) * C * P ^ k * (Q 1) ^ lam) := by
      refine le_trans hK32_0 ?_
      have hA : 64 * (k : ℝ) ^ 3 * (Nat.factorial k : ℝ) * (p₁ : ℝ) ^ a0 ≤
          64 * (k : ℝ) ^ 3 * (Nat.factorial k : ℝ) * (η * M 1) ^ a0 :=
        mul_le_mul_of_nonneg_left hp₁_pow (by positivity)
      exact mul_le_mul hA (le_trans hL0_mono hL0) (by positivity) (by positivity)
    rw [mul_pow] at h1
    linarith
  -- Bound the three factors: `k`-constant, `η`-power, and exact `P`-exponent
  have hk_const : 64 * (k : ℝ) ^ 3 * (Nat.factorial k : ℝ) * K0 ≤ (k : ℝ) ^ (3 * k) :=
    vk_lemma34_const_bound k hk
  have ha0_real : (a0 : ℝ) = 2 * (s : ℝ) + ((r : ℝ) ^ 2 - (r : ℝ)) / 2 := by
    rw [ha0_def, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, cast_half_r2_d2 r 0]
    simp
  have hη_bound : η ^ a0 * η ^ (b 0) ≤ η ^ (4 * s + k ^ 2) := by
    rw [← Real.rpow_natCast η a0, ← Real.rpow_add hη_pos, ← Real.rpow_natCast η (4 * s + k ^ 2)]
    refine Real.rpow_le_rpow_of_exponent_le hη1 ?_
    rw [ha0_real]
    show 2 * (s : ℝ) + ((r : ℝ) ^ 2 - (r : ℝ)) / 2 +
      (2 * (s : ℝ) + ((r : ℝ) ^ 2 - (r : ℝ)) / 2 + ((0 : ℕ) ^ 2 + 3 * (0 : ℕ) + 4) / 2) ≤
      ((4 * s + k ^ 2 : ℕ) : ℝ)
    push_cast
    have hr2 : (r : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := by nlinarith
    linarith
  have hP_exp_eq :
      P ^ k * (M 1) ^ a0 * (Q 1) ^ lam =
        P ^ (2 * ((s + k : ℕ) : ℝ) - (k : ℝ) * ((k : ℝ) + 1) / 2 +
          (Δ * (1 - φ 1) - (k : ℝ) +
            (φ 1 / 2) * ((k : ℝ) ^ 2 + (k : ℝ) + (r : ℝ) ^ 2 - (r : ℝ)))) := by
    have hPk : P ^ k = P ^ (k : ℝ) := (Real.rpow_natCast P k).symm
    have hM1_pow : (M 1) ^ a0 = P ^ ((a0 : ℝ) * φ 1) := by
      show (P ^ (φ 1)) ^ a0 = _
      rw [← Real.rpow_natCast, ← Real.rpow_mul hP_pos.le]
      congr 1; ring
    have hQ1_eq : Q 1 = P ^ (1 - φ 1) := by
      show P ^ (1 - ∑ t ∈ Finset.range 1, φ (t + 1)) = P ^ (1 - φ 1)
      simp
    have hQ1_pow : (Q 1) ^ lam = P ^ ((1 - φ 1) * lam) := by
      rw [hQ1_eq, ← Real.rpow_mul hP_pos.le]
    rw [hPk, hM1_pow, hQ1_pow, ← Real.rpow_add hP_pos, ← Real.rpow_add hP_pos]
    congr 1
    rw [ha0_real, hlam_def]
    push_cast
    ring
  rw [hP_exp_eq] at hstep_comb
  have hcomb1 : (64 * (k : ℝ) ^ 3 * (Nat.factorial k : ℝ) * K0) * (η ^ a0 * η ^ (b 0)) ≤
      (k : ℝ) ^ (3 * k) * η ^ (4 * s + k ^ 2) :=
    mul_le_mul hk_const hη_bound (by positivity) (by positivity)
  have hCP_nn : 0 ≤ C * P ^ (2 * ((s + k : ℕ) : ℝ) - (k : ℝ) * ((k : ℝ) + 1) / 2 +
      (Δ * (1 - φ 1) - (k : ℝ) +
        (φ 1 / 2) * ((k : ℝ) ^ 2 + (k : ℝ) + (r : ℝ) ^ 2 - (r : ℝ)))) :=
    mul_nonneg hC0 (Real.rpow_nonneg hP_pos.le _)
  calc (VKCompleteCount (s + k) k ⌊P⌋₊ : ℝ)
      ≤ ((64 * (k : ℝ) ^ 3 * (Nat.factorial k : ℝ) * K0) * (η ^ a0 * η ^ (b 0))) *
          (C * P ^ (2 * ((s + k : ℕ) : ℝ) - (k : ℝ) * ((k : ℝ) + 1) / 2 +
            (Δ * (1 - φ 1) - (k : ℝ) +
              (φ 1 / 2) * ((k : ℝ) ^ 2 + (k : ℝ) + (r : ℝ) ^ 2 - (r : ℝ))))) := by
        linarith
    _ ≤ ((k : ℝ) ^ (3 * k) * η ^ (4 * s + k ^ 2)) *
          (C * P ^ (2 * ((s + k : ℕ) : ℝ) - (k : ℝ) * ((k : ℝ) + 1) / 2 +
            (Δ * (1 - φ 1) - (k : ℝ) +
              (φ 1 / 2) * ((k : ℝ) ^ 2 + (k : ℝ) + (r : ℝ) ^ 2 - (r : ℝ))))) :=
        mul_le_mul_of_nonneg_right hcomb1 hCP_nn
    _ = (k : ℝ) ^ (3 * k) * (1 + ω) ^ (4 * s + k ^ 2) * C *
          P ^ (2 * ((s + k : ℕ) : ℝ) - (k : ℝ) * ((k : ℝ) + 1) / 2 +
            (Δ * (1 - VKPhiRec k r Δ j (j - 1)) - (k : ℝ) +
              (VKPhiRec k r Δ j (j - 1) / 2) *
                ((k : ℝ) ^ 2 + (k : ℝ) + (r : ℝ) ^ 2 - (r : ℝ)))) := by
        rw [hη_def]; ring

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
