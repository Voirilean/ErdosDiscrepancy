import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.VKIntegralAux.Lemma32Aux.Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.VKIntegralAux.VandermondeLemma

set_option maxHeartbeats 1600000

noncomputable section

open scoped BigOperators
open Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-- Ford Lemma 3.2, step 2 (Vandermonde divisibility): every solution in `S_1`
has nonvanishing Jacobian, and the product bound forces one of the `8k³` primes
in `(M,2M]` not to divide `J_{k-d}(z;Ψ) J_{k-d}(w;Ψ)`. -/
def VKPrimeDivisibilityStatement : Prop :=
  ∀ (k s d : ℕ) (M P Q : ℝ) (T : ℤ) (Ψ : Fin k → Polynomial ℤ) (q : ℕ)
    (primes : Finset ℕ),
    4 ≤ k → 0 < P → d + 1 ≤ k → d + 1 ≤ s → (k : ℝ) ≤ M →
    VKPolyType k d T Ψ → 1 ≤ T → (T : ℝ) ≤ P ^ d →
    primes.card = 8 * k ^ 3 →
    (∀ p ∈ primes, p.Prime ∧ M < (p : ℝ) ∧ (p : ℝ) ≤ 2 * M) →
    P ^ (k ^ 2 - k) < primes.prod (fun p => (p : ℝ)) →
    ∃ p ∈ primes,
      VKDistinctCount k s P Q Ψ q ≤
        8 * k ^ 3 * VKS3Count k s d P Q Ψ q p

/-- Number of strictly ordered pairs `i < i'` in `Fin n` is `n * (n - 1) / 2`. -/
private lemma sum_card_Ioi_fin_pd (n : ℕ) :
    ∑ i : Fin n, (Finset.Ioi i).card = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have h0 : (Finset.Ioi (0 : Fin (n + 1))).card = n := by
      have hset : Finset.Ioi (0 : Fin (n + 1)) =
          Finset.univ.map ⟨Fin.succ, Fin.succ_injective n⟩ := by
        ext x
        simp only [Finset.mem_Ioi, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
          true_and]
        constructor
        · intro hx
          have hpos : 0 < x.val := hx
          refine ⟨⟨x.val - 1, by omega⟩, ?_⟩
          ext
          simp only [Fin.val_succ]
          omega
        · rintro ⟨y, rfl⟩
          exact Fin.succ_pos y
      rw [hset, Finset.card_map, Finset.card_fin]
    have hsucc : ∀ j : Fin n, (Finset.Ioi j.succ).card = (Finset.Ioi j).card := by
      intro j
      have hset : Finset.Ioi j.succ =
          (Finset.Ioi j).map ⟨Fin.succ, Fin.succ_injective n⟩ := by
        ext x
        simp only [Finset.mem_Ioi, Finset.mem_map, Function.Embedding.coeFn_mk]
        constructor
        · intro hx
          have hpos : j.val + 1 < x.val := hx
          refine ⟨⟨x.val - 1, by omega⟩, ?_, ?_⟩
          · show j.val < x.val - 1
            omega
          · ext
            simp only [Fin.val_succ]
            omega
        · rintro ⟨y, hy, rfl⟩
          exact Fin.succ_lt_succ_iff.mpr hy
      rw [hset, Finset.card_map]
    simp_rw [hsucc]
    rw [h0, ih]
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h1 : (m + m) * (m + m - 1) = 2 * (m * (m + m - 1)) := by ring
      have h2 : (m + m + 1) * (m + m + 1 - 1) = 2 * ((m + m + 1) * m) := by
        have hsub : m + m + 1 - 1 = m + m := by omega
        rw [hsub]
        ring
      rw [h1, h2, Nat.mul_div_cancel_left _ (by norm_num),
        Nat.mul_div_cancel_left _ (by norm_num)]
      cases m with
      | zero => simp
      | succ m' =>
        have hsub : m' + 1 + (m' + 1) - 1 = 2 * m' + 1 := by omega
        rw [hsub]
        ring
    · have h1 : (2 * m + 1) * (2 * m + 1 - 1) = 2 * ((2 * m + 1) * m) := by
        have hsub : 2 * m + 1 - 1 = 2 * m := by omega
        rw [hsub]
        ring
      have h2 : (2 * m + 1 + 1) * (2 * m + 1 + 1 - 1) = 2 * ((m + 1) * (2 * m + 1)) := by
        have hsub : 2 * m + 1 + 1 - 1 = 2 * m + 1 := by omega
        rw [hsub]
        ring
      rw [h1, h2, Nat.mul_div_cancel_left _ (by norm_num),
        Nat.mul_div_cancel_left _ (by norm_num)]
      ring

/-- Exponent inequality `d + (k - d) * (k - d - 1) ≤ k^2 - k` for `d + 1 ≤ k`. -/
private lemma exp_le_sq_sub (k d : ℕ) (hd_k : d + 1 ≤ k) :
    d + (k - d) * (k - d - 1) ≤ k ^ 2 - k := by
  have hk_le : k ≤ k ^ 2 := by nlinarith
  zify [hd_k, hk_le, (show d ≤ k by omega), (show 1 ≤ k - d by omega)]
  nlinarith

/-- For any `n : ℕ`, `n * (n - 1) / 2 + n * (n - 1) / 2 = n * (n - 1)`. -/
private lemma two_mul_choose_two (n : ℕ) :
    n * (n - 1) / 2 + n * (n - 1) / 2 = n * (n - 1) := by
  have heven : 2 ∣ n * (n - 1) := by
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m * (m + m - 1), by ring⟩
    · have hsub : 2 * m + 1 - 1 = 2 * m := by omega
      rw [hsub]
      exact ⟨(2 * m + 1) * m, by ring⟩
  omega

/-- Vandermonde product bound: if `1 ≤ z i ≤ P` for all `i`, then
`|∏_{i < i'} (z i' - z i)| ≤ P ^ (n * (n - 1) / 2)`. -/
private lemma vandermonde_prod_abs_le {n : ℕ} (P : ℝ) (_hP : 0 ≤ P) (z : Fin n → ℤ)
    (hz : ∀ i : Fin n, (0 : ℝ) ≤ (z i : ℝ) ∧ (z i : ℝ) ≤ P) :
    |((∏ i : Fin n, ∏ i' ∈ Finset.Ioi i, (z i' - z i) : ℤ) : ℝ)| ≤
      P ^ (n * (n - 1) / 2) := by
  push_cast
  rw [Finset.abs_prod]
  calc
    ∏ i : Fin n, |∏ i' ∈ Finset.Ioi i, ((z i' : ℝ) - (z i : ℝ))|
        = ∏ i : Fin n, ∏ i' ∈ Finset.Ioi i, |(z i' : ℝ) - (z i : ℝ)| := by
          refine Finset.prod_congr rfl (fun i _ => Finset.abs_prod _ _)
    _ ≤ ∏ i : Fin n, ∏ _i' ∈ Finset.Ioi i, P := by
          refine Finset.prod_le_prod (fun i _ => Finset.prod_nonneg (fun _ _ => abs_nonneg _)) ?_
          intro i _
          refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) ?_
          intro i' _
          rw [abs_le]
          have hi := hz i
          have hi' := hz i'
          constructor <;> linarith
    _ = ∏ i : Fin n, P ^ (Finset.Ioi i).card := by
          refine Finset.prod_congr rfl (fun i _ => Finset.prod_const P)
    _ = P ^ (∑ i : Fin n, (Finset.Ioi i).card) := by
          rw [Finset.prod_pow_eq_pow_sum]
    _ = P ^ (n * (n - 1) / 2) := by
          rw [sum_card_Ioi_fin_pd]

theorem vk_lemma32_prime_divisibility : VKPrimeDivisibilityStatement := by
  intro k s d M P Q T Ψ q primes hk hP hd_k _hd_s hkM hΨ hT1 hTP hcard hprimes hprod
  have hprimes_ne : primes.Nonempty := by
    rw [← Finset.card_pos, hcard]
    positivity
  obtain ⟨m, hm⟩ := hΨ
  let α := ((Fin k → Fin ⌊P⌋₊) × (Fin k → Fin ⌊P⌋₊)) ×
    ((Fin s → Fin ⌊Q⌋₊) × (Fin s → Fin ⌊Q⌋₊))
  let S1 : Finset α :=
    Finset.univ.filter (fun t =>
      VKCountKCond k s ⌊P⌋₊ ⌊Q⌋₊ Ψ q t ∧
        Function.Injective t.1.1 ∧ Function.Injective t.1.2)
  let S3 : ℕ → Finset α := fun p =>
    Finset.univ.filter (fun t =>
      VKCountKCond k s ⌊P⌋₊ ⌊Q⌋₊ Ψ q t ∧
        ¬ (p : ℤ) ∣
          VKJacFirst k d Ψ (fun i => (((t.1.1 i).val + 1 : ℕ) : ℤ)) *
          VKJacFirst k d Ψ (fun i => (((t.1.2 i).val + 1 : ℕ) : ℤ)))
  have hS1_card : VKDistinctCount k s P Q Ψ q = S1.card := by
    unfold VKDistinctCount
    simpa [S1] using Fintype.card_subtype
      (fun t : α => VKCountKCond k s ⌊P⌋₊ ⌊Q⌋₊ Ψ q t ∧
        Function.Injective t.1.1 ∧ Function.Injective t.1.2)
  have hS3_card : ∀ p, VKS3Count k s d P Q Ψ q p = (S3 p).card := by
    intro p
    unfold VKS3Count
    simpa [S3] using Fintype.card_subtype
      (fun t : α => VKCountKCond k s ⌊P⌋₊ ⌊Q⌋₊ Ψ q t ∧
        ¬ (p : ℤ) ∣
          VKJacFirst k d Ψ (fun i => (((t.1.1 i).val + 1 : ℕ) : ℤ)) *
          VKJacFirst k d Ψ (fun i => (((t.1.2 i).val + 1 : ℕ) : ℤ)))
  have hsub : S1 ⊆ primes.biUnion S3 := by
    intro t ht
    simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    obtain ⟨hcond, hz_inj_full, hw_inj_full⟩ := ht
    rw [Finset.mem_biUnion]
    by_contra hall
    push_neg at hall
    have hdvd_all : ∀ p ∈ primes,
        (p : ℤ) ∣
          VKJacFirst k d Ψ (fun i => (((t.1.1 i).val + 1 : ℕ) : ℤ)) *
          VKJacFirst k d Ψ (fun i => (((t.1.2 i).val + 1 : ℕ) : ℤ)) := by
      intro p hp
      have hnot := hall p hp
      simp only [S3, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      by_contra hndvd
      exact hnot ⟨hcond, hndvd⟩
    let z : Fin (k - d) → ℤ := fun i =>
      (((t.1.1 ⟨i.val, by have := i.isLt; omega⟩).val + 1 : ℕ) : ℤ)
    let w : Fin (k - d) → ℤ := fun i =>
      (((t.1.2 ⟨i.val, by have := i.isLt; omega⟩).val + 1 : ℕ) : ℤ)
    have hz_inj : Function.Injective z := by
      intro i j hij
      have hval : (t.1.1 ⟨i.val, by have := i.isLt; omega⟩).val =
          (t.1.1 ⟨j.val, by have := j.isLt; omega⟩).val := by
        dsimp only [z] at hij
        omega
      have heq := hz_inj_full (Fin.ext hval)
      exact Fin.ext (congrArg (fun x : Fin k => x.val) heq)
    have hw_inj : Function.Injective w := by
      intro i j hij
      have hval : (t.1.2 ⟨i.val, by have := i.isLt; omega⟩).val =
          (t.1.2 ⟨j.val, by have := j.isLt; omega⟩).val := by
        dsimp only [w] at hij
        omega
      have heq := hw_inj_full (Fin.ext hval)
      exact Fin.ext (congrArg (fun x : Fin k => x.val) heq)
    let F : ℤ :=
      ∏ j : Fin (k - d), ((Nat.factorial (j.val + d + 1) / Nat.factorial j.val : ℕ) : ℤ)
    let Vz : ℤ := ∏ i : Fin (k - d), ∏ i' ∈ Finset.Ioi i, (z i' - z i)
    let Vw : ℤ := ∏ i : Fin (k - d), ∏ i' ∈ Finset.Ioi i, (w i' - w i)
    let N : ℤ := T * Vz * Vw
    have hVz_ne : Vz ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro i _
      rw [Finset.prod_ne_zero_iff]
      intro i' hi'
      exact sub_ne_zero.mpr (fun heq => (ne_of_gt (Finset.mem_Ioi.mp hi')) (hz_inj heq))
    have hVw_ne : Vw ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro i _
      rw [Finset.prod_ne_zero_iff]
      intro i' hi'
      exact sub_ne_zero.mpr (fun heq => (ne_of_gt (Finset.mem_Ioi.mp hi')) (hw_inj heq))
    have hN_ne : N ≠ 0 := mul_ne_zero (mul_ne_zero (by omega) hVz_ne) hVw_ne
    have hjac_eq :
        VKJacFirst k d Ψ (fun i => (((t.1.1 i).val + 1 : ℕ) : ℤ)) *
          VKJacFirst k d Ψ (fun i => (((t.1.2 i).val + 1 : ℕ) : ℤ)) =
        (2 ^ m) ^ (2 * (k - d)) * F ^ 2 * (T ^ (2 * (k - d)) * Vz * Vw) := by
      change VKJacDet k d Ψ z * VKJacDet k d Ψ w = _
      rw [vk_jacDet_formula k d m T Ψ hm z, vk_jacDet_formula k d m T Ψ hm w]
      ring
    have hp_dvd_N : ∀ p ∈ primes, (p : ℤ) ∣ N := by
      intro p hp_mem
      obtain ⟨hp_prime, hMp, _⟩ := hprimes p hp_mem
      have hkp : k < p := by
        have hlt : (k : ℝ) < (p : ℝ) := lt_of_le_of_lt hkM hMp
        exact_mod_cast hlt
      have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp_prime
      have hdvd_jac := hdvd_all p hp_mem
      rw [hjac_eq] at hdvd_jac
      have hnot_two : ¬ (p : ℤ) ∣ (2 : ℤ) := by
        intro h2
        have h2' : p ∣ 2 := by exact_mod_cast h2
        have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) h2'
        omega
      have hnot_pow2 : ¬ (p : ℤ) ∣ (2 ^ m) ^ (2 * (k - d)) := by
        intro h2p
        have h2m : (p : ℤ) ∣ 2 ^ m := hp_int.dvd_of_dvd_pow h2p
        exact hnot_two (hp_int.dvd_of_dvd_pow h2m)
      have hnot_F : ¬ (p : ℤ) ∣ F := by
        intro hF
        obtain ⟨j, _, hj⟩ := (hp_int.dvd_finset_prod_iff _).mp hF
        have hj' : p ∣ Nat.factorial (j.val + d + 1) / Nat.factorial j.val := by
          exact_mod_cast hj
        have hdiv : Nat.factorial (j.val + d + 1) / Nat.factorial j.val ∣
            Nat.factorial (j.val + d + 1) :=
          Nat.div_dvd_of_dvd (Nat.factorial_dvd_factorial (by omega))
        have hfac : p ∣ Nat.factorial (j.val + d + 1) := dvd_trans hj' hdiv
        have hle : p ≤ j.val + d + 1 := hp_prime.dvd_factorial.mp hfac
        have hjlt := j.isLt
        omega
      have hnot_F2 : ¬ (p : ℤ) ∣ F ^ 2 := fun h => hnot_F (hp_int.dvd_of_dvd_pow h)
      have hdvd_rest : (p : ℤ) ∣ T ^ (2 * (k - d)) * Vz * Vw := by
        rcases hp_int.dvd_or_dvd hdvd_jac with hleft | hright
        · rcases hp_int.dvd_or_dvd hleft with h1 | h2
          · exact absurd h1 hnot_pow2
          · exact absurd h2 hnot_F2
        · exact hright
      rcases hp_int.dvd_or_dvd hdvd_rest with h1 | hVw
      · rcases hp_int.dvd_or_dvd h1 with hTpow | hVz
        · have hT : (p : ℤ) ∣ T := hp_int.dvd_of_dvd_pow hTpow
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hT Vz) Vw
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hVz T) Vw
      · exact dvd_mul_of_dvd_right hVw (T * Vz)
    have hprod_dvd : (primes.prod (fun p => (p : ℤ))) ∣ N := by
      refine Finset.prod_dvd_of_coprime ?_ hp_dvd_N
      intro p hp q hq hpq
      exact ((Nat.coprime_primes (hprimes p hp).1 (hprimes q hq).1).mpr hpq).isCoprime
    have hprod_le_int : primes.prod (fun p => (p : ℤ)) ≤ |N| :=
      Int.le_of_dvd (abs_pos.mpr hN_ne) ((dvd_abs _ _).mpr hprod_dvd)
    have hprod_le_real : primes.prod (fun p => (p : ℝ)) ≤ |(N : ℝ)| := by
      have hcast : ((primes.prod (fun p => (p : ℤ)) : ℤ) : ℝ) ≤ ((|N| : ℤ) : ℝ) := by
        exact_mod_cast hprod_le_int
      simpa [Int.cast_prod, Int.cast_abs] using hcast
    have hP_ge1 : 1 ≤ P := by
      have hpos : 0 < ⌊P⌋₊ := (t.1.1 ⟨0, by omega⟩).pos
      have h1 : (1 : ℝ) ≤ (⌊P⌋₊ : ℝ) := by exact_mod_cast hpos
      exact le_trans h1 (Nat.floor_le hP.le)
    have hz_bound : ∀ i : Fin (k - d), (0 : ℝ) ≤ (z i : ℝ) ∧ (z i : ℝ) ≤ P := by
      intro i
      dsimp only [z]
      constructor
      · positivity
      · have hlt : (t.1.1 ⟨i.val, by have := i.isLt; omega⟩).val + 1 ≤ ⌊P⌋₊ :=
          (t.1.1 ⟨i.val, by have := i.isLt; omega⟩).isLt
        have hcast : (((t.1.1 ⟨i.val, by have := i.isLt; omega⟩).val + 1 : ℕ) : ℝ) ≤ (⌊P⌋₊ : ℝ) := by
          exact_mod_cast hlt
        exact le_trans (by simpa using hcast) (Nat.floor_le hP.le)
    have hw_bound : ∀ i : Fin (k - d), (0 : ℝ) ≤ (w i : ℝ) ∧ (w i : ℝ) ≤ P := by
      intro i
      dsimp only [w]
      constructor
      · positivity
      · have hlt : (t.1.2 ⟨i.val, by have := i.isLt; omega⟩).val + 1 ≤ ⌊P⌋₊ :=
          (t.1.2 ⟨i.val, by have := i.isLt; omega⟩).isLt
        have hcast : (((t.1.2 ⟨i.val, by have := i.isLt; omega⟩).val + 1 : ℕ) : ℝ) ≤ (⌊P⌋₊ : ℝ) := by
          exact_mod_cast hlt
        exact le_trans (by simpa using hcast) (Nat.floor_le hP.le)
    have hVz_le : |(Vz : ℝ)| ≤ P ^ ((k - d) * (k - d - 1) / 2) :=
      vandermonde_prod_abs_le P hP.le z hz_bound
    have hVw_le : |(Vw : ℝ)| ≤ P ^ ((k - d) * (k - d - 1) / 2) :=
      vandermonde_prod_abs_le P hP.le w hw_bound
    have hT_abs : |(T : ℝ)| ≤ P ^ d := by
      rw [abs_of_nonneg (by exact_mod_cast (show (0 : ℤ) ≤ T by omega))]
      exact hTP
    have hN_le : |(N : ℝ)| ≤ P ^ (k ^ 2 - k) := by
      have hN_abs : |(N : ℝ)| = |(T : ℝ)| * |(Vz : ℝ)| * |(Vw : ℝ)| := by
        dsimp only [N]
        push_cast
        rw [abs_mul, abs_mul]
      rw [hN_abs]
      calc
        |(T : ℝ)| * |(Vz : ℝ)| * |(Vw : ℝ)|
            ≤ P ^ d * P ^ ((k - d) * (k - d - 1) / 2) * P ^ ((k - d) * (k - d - 1) / 2) := by
              have h1 : |(T : ℝ)| * |(Vz : ℝ)| ≤ P ^ d * P ^ ((k - d) * (k - d - 1) / 2) :=
                mul_le_mul hT_abs hVz_le (abs_nonneg _) (by positivity)
              exact mul_le_mul h1 hVw_le (abs_nonneg _) (by positivity)
        _ = P ^ (d + (k - d) * (k - d - 1) / 2 + (k - d) * (k - d - 1) / 2) := by
              rw [← pow_add, ← pow_add]
        _ = P ^ (d + (k - d) * (k - d - 1)) := by
              congr 1
              have h2 := two_mul_choose_two (k - d)
              omega
        _ ≤ P ^ (k ^ 2 - k) := pow_le_pow_right₀ hP_ge1 (exp_le_sq_sub k d hd_k)
    linarith
  obtain ⟨p, hp_mem, hp_max⟩ :=
    Finset.exists_max_image primes (fun p => (S3 p).card) hprimes_ne
  refine ⟨p, hp_mem, ?_⟩
  rw [hS1_card, hS3_card p]
  calc
    S1.card ≤ (primes.biUnion S3).card := Finset.card_le_card hsub
    _ ≤ ∑ q' ∈ primes, (S3 q').card := Finset.card_biUnion_le
    _ ≤ ∑ _q' ∈ primes, (S3 p).card := Finset.sum_le_sum (fun q' hq' => hp_max q' hq')
    _ = primes.card * (S3 p).card := by simp
    _ = 8 * k ^ 3 * (S3 p).card := by rw [hcard]

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
