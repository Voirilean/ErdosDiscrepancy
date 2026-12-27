import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.VKIntegralAux.Section3Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.VKIntegralAux.Assembly

open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-- Ford's Theorem 3 (second part), existential-constant form for `k ≥ 129`:
there are absolute constants `ρ, θ > 0` and `0 < η ≤ 0.001` such that for every
`k ≥ 129` there is `s ≤ ρ k²` with
`J_{s,k}(P) ≤ k^{θ k³} P^{2s - k(k+1)/2 + η k²}` for all `P ≥ 1`.

This is the statement pinned by card `M02D6C2A1CA`; it is definitionally the
auxiliary statement assembled in `VKIntegralAux/Assembly.lean` from the
`M02D6C2A1CA` split DAG. -/
def VKVinogradovIntegralStatement : Prop := VKVinogradovIntegralAuxStatement

/-- The Vinogradov integral bound of Ford Theorem 3 (second part), obtained
from the single-sink assembly `vk_vinogradov_integral_aux`. -/
theorem vk_vinogradov_integral : VKVinogradovIntegralStatement := by
  unfold VKVinogradovIntegralStatement
  exact vk_vinogradov_integral_aux

/-- Any exponent `s` satisfying the Vinogradov integral bound for a given
`k ≥ 1` and real parameters `θ, η` satisfies
`s ≥ k(k+1)/2 - η k²`.  This is the "diagonal solution" consequence used
downstream: comparing `J_{s,k}(P) ≥ P^s` with the assumed upper bound and
letting `P → ∞` forces `s ≥ 2s - k(k+1)/2 + η k²`. -/
theorem vk_vinogradov_integral_s_lower
    {k s : ℕ} {θ η : ℝ} (hk : 1 ≤ k)
    (hbound : ∀ P : ℕ, 1 ≤ P →
      (VKCompleteCount s k P : ℝ) ≤
        (k : ℝ) ^ (θ * (k : ℝ) ^ 3) *
          (P : ℝ) ^ (2 * (s : ℝ) - (k : ℝ) * ((k : ℝ) + 1) / 2 +
            η * (k : ℝ) ^ 2)) :
    (k : ℝ) * ((k : ℝ) + 1) / 2 - η * (k : ℝ) ^ 2 ≤ (s : ℝ) := by
  by_contra hlt
  push_neg at hlt
  set K : ℝ := (k : ℝ) with hKdef
  set S : ℝ := (s : ℝ) with hSdef
  set C : ℝ := K ^ (θ * K ^ 3) with hCdef
  set E : ℝ := 2 * S - K * (K + 1) / 2 + η * K ^ 2 with hEdef
  set δ : ℝ := K * (K + 1) / 2 - η * K ^ 2 - S with hδdef
  have hKpos : 0 < K := by
    have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    simpa [K] using this
  have hCpos : 0 < C := by
    rw [hCdef]
    exact Real.rpow_pos_of_pos hKpos _
  have hδpos : 0 < δ := by
    rw [hδdef]
    linarith
  have hEeq : E = S - δ := by
    rw [hEdef, hδdef]
    ring
  have hforall : ∀ P : ℕ, 1 ≤ P → (P : ℝ) ^ δ ≤ C := by
    intro P hP1
    have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
    have hdiag : (P : ℝ) ^ s ≤ (VKCompleteCount s k P : ℝ) := by
      exact_mod_cast VKCompleteCount_diag_lower s k P
    have hub := hbound P hP1
    have hle : (P : ℝ) ^ s ≤ C * (P : ℝ) ^ E := hdiag.trans hub
    have hsplit : (P : ℝ) ^ (s : ℝ) = (P : ℝ) ^ E * (P : ℝ) ^ δ := by
      rw [← Real.rpow_add hPpos, hEeq]
      congr 1
      ring
    have hSval : (P : ℝ) ^ s = (P : ℝ) ^ (s : ℝ) := by rw [Real.rpow_natCast]
    rw [hSval, hsplit] at hle
    have hle_comm : (P : ℝ) ^ δ * (P : ℝ) ^ E ≤ C * (P : ℝ) ^ E := by
      rw [mul_comm ((P : ℝ) ^ δ) ((P : ℝ) ^ E)]
      exact hle
    exact le_of_mul_le_mul_right hle_comm (Real.rpow_pos_of_pos hPpos E)
  set R : ℝ := C ^ (1 / δ) with hRdef
  have hRpos : 0 < R := by
    rw [hRdef]
    exact Real.rpow_pos_of_pos hCpos _
  obtain ⟨n, hn⟩ := exists_nat_gt R
  have hnpos : 0 < n := by
    have : (0 : ℝ) < (n : ℝ) := lt_trans hRpos hn
    exact_mod_cast this
  have hP1 : 1 ≤ n := by omega
  have hn_gt : C < (n : ℝ) ^ δ := by
    have hlt' : R < (n : ℝ) := hn
    have hpow := Real.rpow_lt_rpow hRpos.le hlt' hδpos
    have hRδ : R ^ δ = C := by
      rw [hRdef, ← Real.rpow_mul hCpos.le]
      field_simp [ne_of_gt hδpos]
    linarith [hpow, hRδ]
  exact not_le.mpr hn_gt (hforall n hP1)

/-- Correct replacement for the informal downstream remark: the Vinogradov
integral bound forces `s ≥ (1/2 - η) k²`, hence `s ≥ 0.499 k²` whenever
`η ≤ 0.001`.  (The stronger `s ≥ k²/2` for all `k ≥ 129` is not a consequence
for large `k`, since the saving `η k²` eventually exceeds `k/2`.) -/
theorem vk_vinogradov_integral_s_lower_half
    {k s : ℕ} {θ η : ℝ} (hk : 1 ≤ k) (hη' : η ≤ 0.001)
    (hbound : ∀ P : ℕ, 1 ≤ P →
      (VKCompleteCount s k P : ℝ) ≤
        (k : ℝ) ^ (θ * (k : ℝ) ^ 3) *
          (P : ℝ) ^ (2 * (s : ℝ) - (k : ℝ) * ((k : ℝ) + 1) / 2 +
            η * (k : ℝ) ^ 2)) :
    (0.499 : ℝ) * (k : ℝ) ^ 2 ≤ (s : ℝ) := by
  have h := vk_vinogradov_integral_s_lower hk hbound
  have hKnonneg : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 0 ≤ k)
  have h1 : (0.499 : ℝ) * (k : ℝ) ^ 2 ≤ ((1 / 2 : ℝ) - η) * (k : ℝ) ^ 2 := by
    have h0 : (0.499 : ℝ) ≤ (1 / 2 : ℝ) - η := by norm_num; linarith
    exact mul_le_mul_of_nonneg_right h0 (sq_nonneg _)
  have h2 : ((1 / 2 : ℝ) - η) * (k : ℝ) ^ 2 ≤
      (k : ℝ) * ((k : ℝ) + 1) / 2 - η * (k : ℝ) ^ 2 := by
    nlinarith [hKnonneg]
  exact h1.trans (h2.trans h)
