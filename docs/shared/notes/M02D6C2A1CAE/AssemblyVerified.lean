import Mathlib
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.VKIntegralAux.Lemma32Aux.Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.VKIntegralAux.Lemma32Aux.PrimeDivisibility
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.VKIntegralAux.Lemma32Aux.S4VsS6

set_option maxHeartbeats 1600000

noncomputable section

open scoped BigOperators
open Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-- Local copy of the pinned statement of card `FIX_M02D6C2A1CAE_CB` (step 1). -/
def VKCollisionBoundStatement : Prop :=
  ∀ (k s d : ℕ) (P Q : ℝ) (T : ℤ) (Ψ : Fin k → Polynomial ℤ) (q : ℕ),
    4 ≤ k → 1 ≤ s → 1 ≤ q → (1 : ℝ) ≤ Q →
    4 * (k : ℝ) ^ 4 < (⌊P⌋₊ : ℝ) →
    VKPolyType k d T Ψ →
    (∀ Ψ' : Fin k → Polynomial ℤ, VKPolyType k d T Ψ' →
      VKCountK k s P Q Ψ' q ≤ VKCountK k s P Q Ψ q) →
    VKCountK k s P Q Ψ q ≤ 2 * VKDistinctCount k s P Q Ψ q

/-- Local copy of the (twice corrected) pinned statement of card
`FIX_M02D6C2A1CAE_S34C` (step 3). -/
def VKS3ToS4Statement : Prop :=
  ∀ (k s d : ℕ) (P Q : ℝ) (T : ℤ) (Ψ : Fin k → Polynomial ℤ) (q p : ℕ),
    d + 1 ≤ s → d ≤ k → d < p → p.Prime → 0 ≤ P → 0 ≤ Q → 1 ≤ q →
    VKPolyType k d T Ψ →
    VKS3Count k s d P Q Ψ q p ≤
      Nat.factorial d * p ^ (2 * s - d) *
        ((Finset.range p).sup (fun c => VKS4Count k s d P Q Ψ q p c))

/-- Local copy of the pinned statement of card `FIX_M02D6C2A1CAE_S6L` (step 5). -/
def VKS6ToLStatement : Prop :=
  ∀ (k s d r : ℕ) (P Q : ℝ) (T : ℤ) (Ψ : Fin k → Polynomial ℤ) (q p c : ℕ),
    1 ≤ s → d + 1 ≤ r → r ≤ k → p.Prime → 0 ≤ P → 0 ≤ Q → c < p →
    VKPolyType k d T Ψ → 1 ≤ T →
    VKS6Count k s d P Q Ψ q p c ≤
      Nat.factorial (k - d) * p ^ ((r - d - 1) * (r - d) / 2 + r * d) *
        VKCountL k s P (Q / (p : ℝ)) (VKPhiFromΨ k q Ψ (c : ℤ)) p q r

/-- `K_s(P,Q;·;q)` attains a maximum over all systems of type `(d,T)`. -/
theorem vk_countK_maximizer (k s d : ℕ) (P Q : ℝ) (T : ℤ) (q : ℕ)
    (Ψ : Fin k → Polynomial ℤ) (hΨ : VKPolyType k d T Ψ) :
    ∃ Ψ₀ : Fin k → Polynomial ℤ, VKPolyType k d T Ψ₀ ∧
      ∀ Ψ' : Fin k → Polynomial ℤ, VKPolyType k d T Ψ' →
        VKCountK k s P Q Ψ' q ≤ VKCountK k s P Q Ψ₀ q := by
  classical
  set N : ℕ := ⌊P⌋₊ ^ (2 * k) * ⌊Q⌋₊ ^ (2 * s) with hN
  have hbound : ∀ Ψ' : Fin k → Polynomial ℤ, VKCountK k s P Q Ψ' q ≤ N := by
    intro Ψ'
    exact VKCountK_trivial k s P Q Ψ' q
  set A : ℕ → Prop := fun n => ∃ Ψ' : Fin k → Polynomial ℤ,
    VKPolyType k d T Ψ' ∧ VKCountK k s P Q Ψ' q = n with hA
  have hex : A (VKCountK k s P Q Ψ q) := ⟨Ψ, hΨ, rfl⟩
  have hle : VKCountK k s P Q Ψ q ≤ N := hbound Ψ
  obtain ⟨Ψ₀, hΨ₀type, hΨ₀eq⟩ := Nat.findGreatest_spec (P := A) hle hex
  refine ⟨Ψ₀, hΨ₀type, fun Ψ' hΨ' => ?_⟩
  have hle' := Nat.le_findGreatest (P := A) (hbound Ψ')
    (show A (VKCountK k s P Q Ψ' q) from ⟨Ψ', hΨ', rfl⟩)
  rw [hΨ₀eq]
  exact hle'

/-- Extraction of `n` primes in `(M, 2M]` from `n ≤ π(2M) - π(M)`. -/
theorem vk_primes_of_vkPi (M : ℝ) (n : ℕ) (hM : 0 ≤ M)
    (h : n ≤ VKPi (2 * M) - VKPi M) :
    ∃ primes : Finset ℕ, primes.card = n ∧
      ∀ p ∈ primes, p.Prime ∧ M < (p : ℝ) ∧ (p : ℝ) ≤ 2 * M := by
  classical
  have hπ : ∀ x : ℕ, Nat.primeCounting x =
      (Finset.filter Nat.Prime (Finset.range (x + 1))).card := by
    intro x
    have h1 : Nat.primeCounting x = (x + 1).primeCounting' := rfl
    rw [h1, ← Nat.primesBelow_card_eq_primeCounting']
    rfl
  have hab : ⌊M⌋₊ ≤ ⌊2 * M⌋₊ := Nat.floor_mono (by linarith)
  have hsub : (Finset.filter Nat.Prime (Finset.range (⌊M⌋₊ + 1))) ⊆
      (Finset.filter Nat.Prime (Finset.range (⌊2 * M⌋₊ + 1))) :=
    Finset.filter_subset_filter _ (by
      intro x hx
      exact Finset.mem_range.mpr (by
        have := Finset.mem_range.mp hx
        omega))
  have hcard : ((Finset.filter Nat.Prime (Finset.range (⌊2 * M⌋₊ + 1))) \
        (Finset.filter Nat.Prime (Finset.range (⌊M⌋₊ + 1)))).card =
      VKPi (2 * M) - VKPi M := by
    rw [Finset.card_sdiff hsub]
    unfold VKPi
    rw [hπ, hπ]
  have hex : ∃ u ⊆ (Finset.filter Nat.Prime (Finset.range (⌊2 * M⌋₊ + 1)) \
        (Finset.filter Nat.Prime (Finset.range (⌊M⌋₊ + 1)))), u.card = n :=
    Finset.exists_subset_card_eq (by rw [hcard]; exact h)
  obtain ⟨t, htsub, htcard⟩ := hex
  refine ⟨t, htcard, fun p hpmem => ?_⟩
  have hsd := Finset.mem_sdiff.mp (htsub hpmem)
  have hpin := hsd.1
  have hpout := hsd.2
  have hpprime : p.Prime := (Finset.mem_filter.mp hpin).2
  have hplt : p < ⌊2 * M⌋₊ + 1 := (Finset.mem_range.mp (Finset.mem_filter.mp hpin).1)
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
  · have h1 : ((⌊2 * M⌋₊ : ℕ) : ℝ) ≤ 2 * M := Nat.floor_le (by linarith)
    have h2 : ((p : ℕ) : ℝ) ≤ ((⌊2 * M⌋₊ : ℕ) : ℝ) := by exact_mod_cast (by omega)
    linarith


namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-- `8k³` primes in `(M,2M]` force `4k³ ≤ ⌊M⌋₊ + 1`. -/
theorem vk_lemma32_M_bound (k : ℕ) (M : ℝ) (primes : Finset ℕ)
    (hcard : primes.card = 8 * k ^ 3) (hM : 0 ≤ M)
    (hp : ∀ p ∈ primes, (p : ℝ) ≤ 2 * M) :
    4 * k ^ 3 ≤ ⌊M⌋₊ + 1 := by
  classical
  by_cases hk0 : k = 0
  · simp [hk0]
  have hkpos : 0 < k := by omega
  have hk3 : 1 ≤ 4 * k ^ 3 := by
    have h : 1 ≤ k ^ 3 := Nat.one_le_pow 3 k hkpos
    omega
  have hsub : primes ⊆ Finset.range (⌊2 * M⌋₊ + 1) := by
    intro p hpmem
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (hp p hpmem)))
  have hcardle := Finset.card_le_card hsub
  rw [hcard, Finset.card_range] at hcardle
  have h1 : ((⌊2 * M⌋₊ : ℕ) : ℝ) ≤ 2 * M := Nat.floor_le (by linarith)
  have h5 : ((8 * k ^ 3 : ℕ) : ℝ) ≤ ((⌊2 * M⌋₊ : ℕ) : ℝ) + 1 := by
    exact_mod_cast hcardle
  have h7 : ((4 * k ^ 3 - 1 : ℕ) : ℝ) = ((4 * k ^ 3 : ℕ) : ℝ) - 1 := by
    rw [Nat.cast_sub hk3, Nat.cast_one]
  have h8 : ((8 * k ^ 3 : ℕ) : ℝ) = 2 * ((4 * k ^ 3 : ℕ) : ℝ) := by push_cast; ring
  have h4 : ((4 * k ^ 3 - 1 : ℕ) : ℝ) ≤ M := by linarith
  have h6 := Nat.le_floor h4
  omega

/-- The exponent identity of Ford Lemma 3.2 (in ℕ, both halves are even). -/
theorem vk_lemma32_exp_identity (r d s : ℕ) (hdr : d + 1 ≤ r) (hds : d + 1 ≤ s) :
    2 * s - d + (r - d - 1) * (r - d) / 2 + r * d = 2 * s + (r ^ 2 - r + d ^ 2 - d) / 2 := by
  have hX : 2 ∣ (r - d - 1) * (r - d) := by
    rcases Nat.even_or_odd (r - d) with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact dvd_mul_of_dvd_right ⟨m, by omega⟩ _
    · refine dvd_mul_of_dvd_left ⟨m, ?_⟩ _
      omega
  have hY : 2 ∣ r ^ 2 - r + d ^ 2 - d := by
    have hEq : ∀ n : ℕ, n ^ 2 - n = n * (n - 1) := by
      intro n
      rw [pow_two, Nat.mul_sub, Nat.mul_one]
    have h1 : 2 ∣ r ^ 2 - r := by
      rw [hEq r]
      rcases Nat.even_or_odd r with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact dvd_mul_of_dvd_left ⟨m, by omega⟩ _
      · exact dvd_mul_of_dvd_right ⟨m, by omega⟩ _
    have h2 : 2 ∣ d ^ 2 - d := by
      rw [hEq d]
      rcases Nat.even_or_odd d with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact dvd_mul_of_dvd_left ⟨m, by omega⟩ _
      · exact dvd_mul_of_dvd_right ⟨m, by omega⟩ _
    have hd2 : d ≤ d ^ 2 := by
      by_cases hd : d = 0
      · simp [hd]
      · calc d = d ^ 1 := (pow_one d).symm
          _ ≤ d ^ 2 := pow_le_pow_right₀ (by omega) (by omega)
    rw [Nat.add_sub_assoc hd2]
    exact Nat.dvd_add h1 h2
  have h2L : 2 * (2 * s - d + (r - d - 1) * (r - d) / 2 + r * d)
      = 2 * (2 * s - d) + (r - d - 1) * (r - d) + 2 * (r * d) := by
    rw [mul_add, mul_add, Nat.mul_div_cancel' hX]
  have h2R : 2 * (2 * s + (r ^ 2 - r + d ^ 2 - d) / 2)
      = 2 * (2 * s) + (r ^ 2 - r + d ^ 2 - d) := by
    rw [mul_add, Nat.mul_div_cancel' hY]
  apply Nat.mul_left_cancel (show 0 < 2 by omega)
  rw [h2L, h2R]
  obtain ⟨e, he⟩ : ∃ e, r = d + e := ⟨r - d, by omega⟩
  have he1 : 1 ≤ e := by omega
  have hA : (r - d - 1) * (r - d) = e * e - e := by
    have h1 : r - d = e := by omega
    have h2 : r - d - 1 = e - 1 := by omega
    rw [h1, Nat.sub_mul, Nat.one_mul]
  have hnn : ∀ n : ℕ, 1 ≤ n → n ≤ n * n := by
    intro n hn
    calc n = n * 1 := by ring
      _ ≤ n * n := Nat.mul_le_mul_left n hn
  have hdd : d ≤ d * d := by
    by_cases hd : d = 0
    · simp [hd]
    · exact hnn d (by omega)
  have hee : e ≤ e * e := hnn e he1
  have hde : d + e ≤ (d + e) * (d + e) := hnn (d + e) (by omega)
  have hB : r ^ 2 - r + d ^ 2 - d = (d + e) * (d + e) - (d + e) + (d * d - d) := by
    rw [he]
    have hq1 : (d + e) ^ 2 = (d + e) * (d + e) := by ring
    have hq2 : d ^ 2 = d * d := by ring
    rw [hq1, hq2]
    omega
  have hC : 2 * ((d + e) * d) = 2 * (d * d) + 2 * (e * d) := by ring
  have hD : (d + e) * (d + e) = d * d + 2 * (e * d) + e * e := by ring
  have hE : 2 * (2 * s - d) = 2 * (2 * s) - 2 * d := by
    rw [Nat.mul_sub]
  rw [hE, hA, hB, he, hC, hD]
  omega


/-- `d! (k-d)! ≤ k!`. -/
theorem vk_lemma32_factorial_le (k d : ℕ) (hd : d ≤ k) :
    Nat.factorial d * Nat.factorial (k - d) ≤ Nat.factorial k := by
  have h1 := Nat.choose_eq_factorial_div_factorial hd
  have h2 : 0 < k.choose d := Nat.choose_pos hd
  rw [h1] at h2
  calc Nat.factorial d * Nat.factorial (k - d)
      = 1 * (Nat.factorial d * Nat.factorial (k - d)) := by ring
    _ ≤ (Nat.factorial k / (Nat.factorial d * Nat.factorial (k - d))) *
          (Nat.factorial d * Nat.factorial (k - d)) := Nat.mul_le_mul_right _ h2
    _ ≤ Nat.factorial k := Nat.div_mul_le_self _ _

/-- Elementary consequences of the hypotheses of `VKLemma32Statement` for a fixed
prime `p ∈ (M, 2M]`. -/
theorem vk_lemma32_prime_facts (k r d s : ℕ) (M P Q : ℝ) (p : ℕ)
    (hk : 4 ≤ k) (hds : d + 1 ≤ s) (hdr : d ≤ r - 1) (hrk : r ≤ k)
    (hQ1 : 32 * (s : ℝ) ^ 2 * M < Q) (hQP : Q ≤ P) (hkM : (k : ℝ) ≤ M)
    (hplt : (p : ℝ) ≤ 2 * M) (hpgt : M < (p : ℝ)) :
    0 < P ∧ 1 ≤ Q ∧ (d : ℝ) < (p : ℝ) ∧ 16 * (s : ℝ) ^ 2 * (p : ℝ) < Q := by
  have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  have hs0 : (0 : ℝ) ≤ s := by linarith
  have hM1 : (1 : ℝ) ≤ M := by linarith
  have hM0 : (0 : ℝ) ≤ M := by linarith
  have hsm : (1 : ℝ) ≤ s ^ 2 * M := by nlinarith
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · linarith
  · have h1 : (d : ℝ) < (k : ℝ) := by exact_mod_cast (show d < k by omega)
    linarith
  · have h1 : 16 * (s : ℝ) ^ 2 * (p : ℝ) ≤ 16 * (s : ℝ) ^ 2 * (2 * M) :=
      mul_le_mul_of_nonneg_left hplt (by positivity)
    nlinarith

/-- The Vandermonde product hypothesis of step 2:
`P ^ (k² - k) < ∏ p` over the `8k³` primes of `(M, 2M]`. -/
theorem vk_lemma32_prod_lower (k : ℕ) (M P : ℝ) (primes : Finset ℕ)
    (hk : 4 ≤ k) (hM : 0 ≤ M) (hP : 0 ≤ P)
    (hPM : P ^ ((1 : ℝ) / ((k : ℝ) + 1)) ≤ M)
    (hcard : primes.card = 8 * k ^ 3)
    (hp : ∀ p ∈ primes, M < (p : ℝ))
    (hMb : 4 * k ^ 3 ≤ ⌊M⌋₊ + 1) :
    P ^ (k ^ 2 - k) < primes.prod (fun p => (p : ℝ)) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hk3 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := by
    exact_mod_cast Nat.one_le_pow 3 k (by omega)
  have hM4 : ((4 * k ^ 3 : ℕ) : ℝ) ≤ M + 1 := by
    have h1 : ((⌊M⌋₊ : ℕ) : ℝ) ≤ M := Nat.floor_le hM
    have h2 : ((4 * k ^ 3 : ℕ) : ℝ) ≤ ((⌊M⌋₊ : ℕ) : ℝ) + 1 := by
      exact_mod_cast hMb
    linarith
  have hM4' : 4 * (k : ℝ) ^ 3 ≤ M + 1 := by
    have h : ((4 * k ^ 3 : ℕ) : ℝ) = 4 * (k : ℝ) ^ 3 := by push_cast; ring
    rw [← h]
    exact hM4
  have hM1 : (1 : ℝ) ≤ M := by linarith
  have hM0' : (0 : ℝ) ≤ M := by linarith
  have hPm : P ≤ M ^ (k + 1) := by
    have h1 : P = (P ^ ((1 : ℝ) / ((k : ℝ) + 1))) ^ (k + 1) := by
      rw [← Real.rpow_natCast]
      push_cast
      rw [← Real.rpow_mul hP]
      have h2 : ((1 : ℝ) / ((k : ℝ) + 1)) * ((k : ℝ) + 1) = 1 := by field_simp
      rw [h2, Real.rpow_one]
    rw [h1]
    exact pow_le_pow_left₀ (Real.rpow_nonneg hP _) hPM (k + 1)
  have hexp1 : P ^ (k ^ 2 - k) ≤ (M ^ (k + 1)) ^ (k ^ 2 - k) :=
    pow_le_pow_left₀ hP hPm (k ^ 2 - k)
  have hexp2 : (M ^ (k + 1)) ^ (k ^ 2 - k) = M ^ ((k + 1) * (k ^ 2 - k)) := (pow_mul _ _ _).symm
  have hexp3 : (k + 1) * (k ^ 2 - k) ≤ 8 * k ^ 3 := by
    have hk2 : k ^ 2 ≤ k ^ 3 := pow_le_pow_right₀ (show 1 ≤ k by omega) (by omega)
    calc (k + 1) * (k ^ 2 - k) ≤ (k + 1) * k ^ 2 := by
          exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = k ^ 3 + k ^ 2 := by ring
      _ ≤ k ^ 3 + k ^ 3 := by omega
      _ ≤ 8 * k ^ 3 := by omega
  have hexp4 : M ^ ((k + 1) * (k ^ 2 - k)) ≤ M ^ (8 * k ^ 3) :=
    pow_le_pow_right₀ hM1 hexp3
  have hM0pos : (0 : ℝ) < M := by linarith
  have hprod : M ^ (8 * k ^ 3) < primes.prod (fun p => (p : ℝ)) := by
    rw [← hcard, ← Finset.prod_const]
    refine Finset.prod_lt_prod (fun _ _ => hM0pos) (fun q hq => le_of_lt (hp q hq)) ?_
    have hne : primes.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      rw [h] at hcard
      simp at hcard
      omega
    obtain ⟨p, hpmem⟩ := hne
    exact ⟨p, hpmem, hp p hpmem⟩
  all_goals skip
  linarith

/-- The hypothesis `4k⁴ < ⌊P⌋₊` of step 1 follows from `8k³` primes in `(M,2M]`
together with `M ≤ P ^ {1/r}` and `r ≥ 2`. -/
theorem vk_lemma32_P_floor (k r : ℕ) (M P : ℝ) (hk : 4 ≤ k) (hr : 2 ≤ r)
    (hM : 0 ≤ M) (hP : 0 ≤ P) (hMP : M ≤ P ^ ((1 : ℝ) / (r : ℝ)))
    (hMb : 4 * k ^ 3 ≤ ⌊M⌋₊ + 1) :
    4 * (k : ℝ) ^ 4 < (⌊P⌋₊ : ℝ) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hk3 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := by
    exact_mod_cast Nat.one_le_pow 3 k (by omega)
  have hk4 : (1 : ℝ) ≤ (k : ℝ) ^ 4 := by
    exact_mod_cast Nat.one_le_pow 4 k (by omega)
  have hM4 : ((4 * k ^ 3 : ℕ) : ℝ) ≤ M + 1 := by
    have h1 : ((⌊M⌋₊ : ℕ) : ℝ) ≤ M := Nat.floor_le hM
    have h2 : ((4 * k ^ 3 : ℕ) : ℝ) ≤ ((⌊M⌋₊ : ℕ) : ℝ) + 1 := by
      exact_mod_cast hMb
    linarith
  have hM4' : 4 * (k : ℝ) ^ 3 ≤ M + 1 := by
    have h : ((4 * k ^ 3 : ℕ) : ℝ) = 4 * (k : ℝ) ^ 3 := by push_cast; ring
    rw [← h]
    exact hM4
  have hM1 : (1 : ℝ) ≤ M := by linarith
  have hM0 : (0 : ℝ) ≤ M := by linarith
  have hM3 : (3 : ℝ) * (k : ℝ) ^ 3 ≤ M := by linarith
  have hPr : M ^ r ≤ P := by
    have h1 : M ^ r ≤ (P ^ ((1 : ℝ) / (r : ℝ))) ^ r :=
      pow_le_pow_left₀ hM0 hMP r
    have h2 : (P ^ ((1 : ℝ) / (r : ℝ))) ^ r = P := by
      rw [← Real.rpow_natCast]
      push_cast
      rw [← Real.rpow_mul hP]
      have h3 : ((1 : ℝ) / (r : ℝ)) * (r : ℝ) = 1 := by field_simp
      rw [h3, Real.rpow_one]
    linarith
  have hMr2 : M ^ 2 ≤ M ^ r := pow_le_pow_right₀ hM1 hr
  have hM3sq : (3 * (k : ℝ) ^ 3) ^ 2 ≤ M ^ 2 := by
    rw [pow_two, pow_two]
    exact mul_self_le_mul_self (by positivity) hM3
  have hEq : (3 * (k : ℝ) ^ 3) ^ 2 = 9 * (k : ℝ) ^ 6 := by ring
  have hK : (4 * (k : ℝ) ^ 4 + 1) ≤ 9 * (k : ℝ) ^ 6 := by
    have hk6 : (k : ℝ) ^ 4 ≤ (k : ℝ) ^ 6 := pow_le_pow_right₀ hk1 (by omega)
    nlinarith
  have hFinal : 4 * (k : ℝ) ^ 4 + 1 ≤ P := by linarith
  have hcast : ((4 * k ^ 4 + 1 : ℕ) : ℝ) = 4 * (k : ℝ) ^ 4 + 1 := by push_cast; ring
  have hNat : (4 * k ^ 4 + 1 : ℕ) ≤ ⌊P⌋₊ := Nat.le_floor (by rw [hcast]; exact hFinal)
  have hNatR : ((4 * k ^ 4 + 1 : ℕ) : ℝ) ≤ ((⌊P⌋₊ : ℕ) : ℝ) := by exact_mod_cast hNat
  rw [hcast] at hNatR
  linarith


/-- **Assembly of Ford Lemma 3.2 from the five step statements.**

This is the complete proof of `VKLemma32Statement` from the statements delivered by
the cards `FIX_M02D6C2A1CAE_CB` (step 1), `FIX_M02D6C2A1CAE_PD` (step 2),
`FIX_M02D6C2A1CAE_S34B` (step 3), `FIX_M02D6C2A1CAE_S46P` (step 4) and
`FIX_M02D6C2A1CAE_S6L` (step 5). -/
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

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
