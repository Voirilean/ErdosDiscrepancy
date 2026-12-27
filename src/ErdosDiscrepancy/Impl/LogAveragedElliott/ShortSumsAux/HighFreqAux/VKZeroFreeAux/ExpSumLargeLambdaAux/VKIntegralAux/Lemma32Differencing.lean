import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.VKIntegralAux.Lemma32Aux.AssemblyGlue
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.VKIntegralAux.Lemma32Aux.CollisionBound
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.VKIntegralAux.Lemma32Aux.PrimeDivisibility
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.VKIntegralAux.Lemma32Aux.S3ToS4
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.VKIntegralAux.Lemma32Aux.S4VsS6
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.VKIntegralAux.Lemma32Aux.S6ToL

set_option maxHeartbeats 1600000

noncomputable section

open scoped BigOperators
open Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux


/-- **Assembly of Ford Lemma 3.2 from the five step statements.**

This is the complete proof of `VKLemma32Statement` from the statements delivered by
the cards `FIX_M02D6C2A1CAE_CB2` (step 1), `FIX_M02D6C2A1CAE_PD` (step 2),
`FIX_M02D6C2A1CAE_S34C` (step 3), `FIX_M02D6C2A1CAE_S46P` (step 4) and
`FIX_M02D6C2A1CAE_S6L` (step 5, via its layers `..._S6L_TR` and `..._S6L_BD`),
together with the glue module `Lemma32Aux/AssemblyGlue.lean`. -/
theorem vk_lemma32_assembly (hCB : VKCollisionBoundStatement)
    (hPD : VKPrimeDivisibilityStatement) (hS34 : VKS3ToS4Statement)
    (hS46 : VKS4LeS6Statement) (hS6L : VKS6ToLStatement) :
    VKLemma32Statement := by
  intro k r d s M P Q T Ψ q hk hr hrk hdr hds hPM hMP hQ1 hQP hkM hq hΨ hT1 hTP hPi
  classical
  have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hs1' : 1 ≤ s := by omega
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  have hs0 : (0 : ℝ) ≤ s := by linarith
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
  obtain ⟨primes, hcard, hpr⟩ := vk_primes_of_vkPi M (8 * k ^ 3) hM0 hPi
  have hMb : 4 * k ^ 3 ≤ ⌊M⌋₊ + 1 :=
    vk_lemma32_M_bound k M primes hcard hM0 (fun p hp => (hpr p hp).2.2)
  have hP4 : 4 * (k : ℝ) ^ 4 < (⌊P⌋₊ : ℝ) :=
    vk_lemma32_P_floor k r M P hk hr hM0 hP0 hMP hMb
  have hprod : P ^ (k ^ 2 - k) < primes.prod (fun p => (p : ℝ)) :=
    vk_lemma32_prod_lower k M P primes hk hM0 hP0 hPM hcard
      (fun p hp => (hpr p hp).2.1) hMb
  obtain ⟨Ψ₀, hΨ₀, hmax⟩ := vk_countK_maximizer k s d P Q T q Ψ hΨ
  obtain ⟨p, hpmem, hPDle⟩ :=
    hPD k s d M P Q T Ψ₀ q primes hk hPpos hd1k hds hkM hΨ₀ hT1 hTP hcard
      (fun x hx => hpr x hx) hprod
  have hpp : p.Prime := (hpr p hpmem).1
  have hpM : M < (p : ℝ) := (hpr p hpmem).2.1
  have hp2M : (p : ℝ) ≤ 2 * M := (hpr p hpmem).2.2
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
    hCB k s d P Q T Ψ₀ q hk hs1' hq hQ1' hP4 hΨ₀ hmax
  have e3 : VKDistinctCount k s P Q Ψ₀ q ≤ 8 * k ^ 3 * VKS3Count k s d P Q Ψ₀ q p :=
    hPDle
  have e4 : VKS3Count k s d P Q Ψ₀ q p ≤
      Nat.factorial d * p ^ (2 * s - d) *
        (Finset.range p).sup (fun c => VKS4Count k s d P Q Ψ₀ q p c) :=
    hS34 k s d P Q T Ψ₀ q p hds (by omega) hdp hpp hP0 hQ0 hq hΨ₀
  have e5 : (Finset.range p).sup (fun c => VKS4Count k s d P Q Ψ₀ q p c) ≤
      VKS4Count k s d P Q Ψ₀ q p c :=
    Finset.sup_le (fun i hi => hcmax i hi)
  have e6 : VKS4Count k s d P Q Ψ₀ q p c ≤ 2 * VKS6Count k s d P Q Ψ₀ q p c :=
    hS46 k s d P Q Ψ₀ q p c hs1' hpp hppos hclt hP0 hQ16
  have e7 : VKS6Count k s d P Q Ψ₀ q p c ≤
      Nat.factorial (k - d) * p ^ ((r - d - 1) * (r - d) / 2 + r * d) *
        VKCountL k s P (Q / (p : ℝ)) (VKPhiFromΨ k q Ψ₀ (c : ℤ)) p q r :=
    hS6L k s d r P Q T Ψ₀ q p c hs1' hdr1 hrk hpp hP0 hQ0 hclt hΨ₀ hT1
  have key : VKCountK k s P Q Ψ q ≤
      32 * k ^ 3 * (Nat.factorial d * Nat.factorial (k - d)) *
        p ^ ((2 * s - d) + ((r - d - 1) * (r - d) / 2 + r * d)) *
        VKCountL k s P (Q / (p : ℝ)) (VKPhiFromΨ k q Ψ₀ (c : ℤ)) p q r := by
    calc VKCountK k s P Q Ψ q
        ≤ 2 * VKDistinctCount k s P Q Ψ₀ q := e1.trans e2
      _ ≤ 2 * (8 * k ^ 3 * VKS3Count k s d P Q Ψ₀ q p) := by
          exact Nat.mul_le_mul_left _ e3
      _ = 16 * k ^ 3 * VKS3Count k s d P Q Ψ₀ q p := by ring
      _ ≤ 16 * k ^ 3 * (Nat.factorial d * p ^ (2 * s - d) *
            VKS4Count k s d P Q Ψ₀ q p c) := by
          refine Nat.mul_le_mul_left _ ?_
          exact le_trans e4 (Nat.mul_le_mul_left _ e5)
      _ ≤ 16 * k ^ 3 * (Nat.factorial d * p ^ (2 * s - d) *
            (2 * VKS6Count k s d P Q Ψ₀ q p c)) := by
          refine Nat.mul_le_mul_left _ ?_
          exact Nat.mul_le_mul_left _ e6
      _ = 32 * k ^ 3 * (Nat.factorial d * p ^ (2 * s - d) *
            VKS6Count k s d P Q Ψ₀ q p c) := by ring
      _ ≤ 32 * k ^ 3 * (Nat.factorial d * p ^ (2 * s - d) *
            (Nat.factorial (k - d) * p ^ ((r - d - 1) * (r - d) / 2 + r * d) *
              VKCountL k s P (Q / (p : ℝ)) (VKPhiFromΨ k q Ψ₀ (c : ℤ)) p q r)) := by
          refine Nat.mul_le_mul_left _ ?_
          exact Nat.mul_le_mul_left _ e7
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
  refine ⟨VKPhiFromΨ k q Ψ₀ (c : ℤ), T, p, hpp, hpM, hp2M, hT1, ?_,
    (vk_lemma32_defs).2.2 k d q T Ψ₀ (c : ℤ) hΨ₀, ?_⟩
  · have hPd : (0 : ℝ) ≤ P ^ d := by positivity
    linarith
  · exact_mod_cast key'


/-- **Ford Lemma 3.2 (efficient differencing $K_s \to L_s$)**, i.e. the pinned
statement `VKLemma32Statement` of card `M02D6C2A1CAE`: for `k ≥ 4`, `2 ≤ r ≤ k`,
`d ≤ r - 1`, `s ≥ d + 1`, reals `M, P, Q` with `P^{1/(k+1)} ≤ M ≤ P^{1/r}`,
`32 s² M < Q ≤ P`, `M ≥ k`, `q ≥ 1`, `Ψ` of type `(d,T)` with `1 ≤ T ≤ P^d` and
`(M, 2M]` containing at least `8k³` primes, there are `Φ` of type `(d,T')` with
`1 ≤ T' ≤ 2P^d`, a prime `p ∈ (M,2M]` and
`K_s(P,Q;Ψ;q) ≤ 64 k³ k! p^{2s + (r²-r+d²-d)/2} L_s(P,Q/p;Φ;p,q,r)`. -/
theorem vk_lemma32_differencing : VKLemma32Statement :=
  vk_lemma32_assembly vk_lemma32_collision_bound vk_lemma32_prime_divisibility
    vk_lemma32_s3_to_s4 vk_lemma32_s4_le_s6 vk_lemma32_s6_to_l

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
