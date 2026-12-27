import Mathlib
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound.HalaszProp.Shiu.SelbergBound
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound.HalaszProp.Shiu.PrimeAux
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound.HalaszProp.Shiu.RankinAux
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound.HalaszProp.Shiu.Prefix

/-!
# Shiu's Brun–Titchmarsh bound for large `x`

Shiu, *J. Reine Angew. Math.* **313** (1980), Theorem 1 with `q = 1`, `y = x`,
for completely multiplicative `0 ≤ g ≤ 1` (§5, classes I–IV), with `z = x^{1/10}`.
-/

noncomputable section

open scoped Classical BigOperators
open ErdosDiscrepancy.Specs.Statements

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound.ShiuAux

private lemma shiu_class_bound (g : ℕ → ℝ)
    (hg01 : ∀ n : ℕ, 1 ≤ n → 0 ≤ g n ∧ g n ≤ 1)
    (hmul : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → g (m * n) = g m * g n)
    (S B : Finset ℕ) (R : ℕ → Finset ℕ) (β δ : ℕ → ℕ)
    (hprod : ∀ n ∈ S, β n * δ n = n) (hβ : ∀ n ∈ S, β n ∈ B)
    (hδ : ∀ n ∈ S, δ n ∈ R (β n))
    (hB : ∀ b ∈ B, 1 ≤ b) (hR : ∀ b ∈ B, ∀ d ∈ R b, 1 ≤ d) :
    ∑ n ∈ S, g n ≤ ∑ b ∈ B, g b * ((R b).card : ℝ) := by
  have hinj : Set.InjOn (fun n => (⟨β n, δ n⟩ : (_ : ℕ) × ℕ)) S := by
    intro m hm n hn h
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
    rw [← hprod m hm, ← hprod n hn, h.1, h.2]
  have h1 : ∑ n ∈ S, g n =
      ∑ y ∈ S.image (fun n => (⟨β n, δ n⟩ : (_ : ℕ) × ℕ)), g y.1 * g y.2 := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hb := hB _ (hβ n hn)
    have hd := hR _ (hβ n hn) _ (hδ n hn)
    conv_lhs => rw [← hprod n hn]
    exact hmul _ _ hb hd
  rw [h1]
  have h2 : S.image (fun n => (⟨β n, δ n⟩ : (_ : ℕ) × ℕ)) ⊆ B.sigma R := by
    intro y hy
    rw [Finset.mem_image] at hy
    obtain ⟨n, hn, rfl⟩ := hy
    exact Finset.mem_sigma.2 ⟨hβ n hn, hδ n hn⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg h2 (fun y hy _ => ?_)).trans ?_
  · rw [Finset.mem_sigma] at hy
    exact mul_nonneg (hg01 _ (hB _ hy.1)).1 (hg01 _ (hR _ hy.1 _ hy.2)).1
  rw [Finset.sum_sigma]
  refine Finset.sum_le_sum fun b hb => ?_
  change ∑ d ∈ R b, g b * g d ≤ g b * ((R b).card : ℝ)
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (hg01 b (hB b hb)).1
  calc ∑ d ∈ R b, g d ≤ ∑ _d ∈ R b, (1 : ℝ) :=
        Finset.sum_le_sum fun d hd => (hg01 d (hR b hb d hd)).2
    _ = ((R b).card : ℝ) := by simp

private lemma shiu_summable_rankin :
    Summable (fun r : ℕ => ((r : ℝ) + 1) * Real.exp (-((r : ℝ) * Real.log r / 16))) := by
  refine Summable.of_norm_bounded_eventually (fun r : ℕ => 2 * (1 / (r : ℝ) ^ 2))
    ((Real.summable_one_div_nat_pow.2 one_lt_two).mul_left 2) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [Filter.eventually_ge_atTop 48] with r hr
  have hr48 : (48 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < r := by linarith
  have hlog : 0 ≤ Real.log r := Real.log_nonneg (by linarith)
  have h1 : Real.exp (-((r : ℝ) * Real.log r / 16)) ≤ 1 / (r : ℝ) ^ 3 := by
    have h2 : (r : ℝ) ^ 3 = Real.exp (3 * Real.log r) := by
      rw [show (3 : ℝ) * Real.log r = ((3 : ℕ) : ℝ) * Real.log r by norm_num,
        Real.exp_nat_mul, Real.exp_log hr0]
    rw [h2, one_div, ← Real.exp_neg]
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have := mul_le_mul_of_nonneg_right hr48 hlog
    linarith
  rw [Real.norm_of_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le)]
  calc ((r : ℝ) + 1) * Real.exp (-((r : ℝ) * Real.log r / 16))
      ≤ (2 * r) * (1 / (r : ℝ) ^ 3) :=
        mul_le_mul (by linarith) h1 (Real.exp_pos _).le (by linarith)
    _ = 2 * (1 / (r : ℝ) ^ 2) := by
      field_simp
      ring

set_option maxHeartbeats 2000000 in
/-- **Shiu's theorem** (large `x`). -/
theorem shiu_large : ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℝ, 2 ≤ X₀ ∧
    ∀ (g : ℕ → ℝ) (x : ℝ),
      IsCompletelyMultiplicative (fun n => (g n : ℂ)) →
      (∀ n : ℕ, 1 ≤ n → 0 ≤ g n ∧ g n ≤ 1) →
      X₀ ≤ x →
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, g n ≤
        C * (x / Real.log x) *
          Real.exp (∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime, g p / (p : ℝ)) := by
  obtain ⟨CA, hCA, hA⟩ := shiu_selberg_bound
  obtain ⟨CB, hCB, hPB⟩ := shiu_prime_inv_log_sum_bound
  obtain ⟨C2, hC2, h2⟩ := shiu_smooth_recip_sum_le
  obtain ⟨CC, hCC, z₀, hz₀, h3⟩ := shiu_rough_recip_sum_le
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ∑' r : ℕ,
      ((r : ℝ) + 1) * Real.exp (-((r : ℝ) * Real.log r / 16)) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := hK ▸ tsum_nonneg fun r =>
    mul_nonneg (by positivity) (Real.exp_pos _).le
  obtain ⟨L₀, hL₀⟩ : ∃ L : ℝ, L = max 30 (max (10 * Real.log z₀)
      (Real.exp ((4 + 40 * CB) ^ 2))) := ⟨_, rfl⟩
  have hL₀30 : 30 ≤ L₀ := hL₀ ▸ le_max_left _ _
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 2 + CA * (20 * C2 + 2) + 120 + 40 + CA * (10 * CC * K + 3) :=
    ⟨_, rfl⟩
  have hC0 : 0 < C := by
    rw [hC]
    have h1 : 0 ≤ CA * (20 * C2 + 2) := mul_nonneg hCA.le (by linarith)
    have h2' : 0 ≤ CA * (10 * CC * K + 3) :=
      mul_nonneg hCA.le (by
        have := mul_nonneg (show (0 : ℝ) ≤ 10 * CC by linarith) hK0
        linarith)
    linarith
  have hX₀ : 2 ≤ Real.exp L₀ := by
    have := Real.add_one_le_exp L₀
    linarith
  refine ⟨C, hC0, Real.exp L₀, hX₀, ?_⟩
  intro g x hg hg01 hx
  have hg1 : g 1 = 1 := by
    have h : ((g 1 : ℝ) : ℂ) = 1 := hg.1
    exact_mod_cast h
  have hmul : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → g (m * n) = g m * g n := by
    intro m n hm hn
    have h : ((g (m * n) : ℝ) : ℂ) = (g m : ℂ) * (g n : ℂ) := hg.2 m n hm hn
    exact_mod_cast h
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log x := ⟨_, rfl⟩
  have hxL : x = Real.exp L := by rw [hL, Real.exp_log hx0]
  have hLL₀ : L₀ ≤ L := by
    rw [hL]
    exact (Real.le_log_iff_exp_le hx0).2 hx
  have hL30 : 30 ≤ L := hL₀30.trans hLL₀
  have hL0 : 0 < L := by linarith
  have hLz : 10 * Real.log z₀ ≤ L :=
    (hL₀ ▸ le_trans (le_max_left _ _) (le_max_right _ _) : 10 * Real.log z₀ ≤ L₀).trans hLL₀
  have hLexp : Real.exp ((4 + 40 * CB) ^ 2) ≤ L :=
    (hL₀ ▸ le_trans (le_max_right _ _) (le_max_right _ _) :
      Real.exp ((4 + 40 * CB) ^ 2) ≤ L₀).trans hLL₀
  rw [← hL]
  have hxdiv0 : 0 ≤ x / L := div_nonneg hx0.le hL0.le
  obtain ⟨E, hE⟩ : ∃ E : ℝ,
      E = Real.exp (∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime, g p / (p : ℝ)) := ⟨_, rfl⟩
  rw [← hE]
  have hE1 : 1 ≤ E := by
    rw [hE]
    refine Real.one_le_exp (Finset.sum_nonneg fun p hp => ?_)
    rw [Finset.mem_filter] at hp
    exact div_nonneg (hg01 p hp.2.one_lt.le).1 (Nat.cast_nonneg p)
  -- absorption of exponentials
  have habs : ∀ a k : ℝ, L ≤ k * Real.exp ((1 - a) * L) → Real.exp (a * L) ≤ k * (x / L) := by
    intro a k h
    have h1 := mul_le_mul_of_nonneg_left h (Real.exp_pos (a * L)).le
    have h4 : Real.exp (a * L) * (k * Real.exp ((1 - a) * L)) = k * x := by
      rw [hxL, mul_left_comm, ← Real.exp_add]
      congr 2
      ring
    rw [h4] at h1
    rw [mul_div_assoc', le_div_iff₀ hL0]
    exact h1
  have hlin : ∀ c k : ℝ, 1 ≤ k * c → 0 ≤ k → L ≤ k * Real.exp (c * L) := by
    intro c k h hk
    have h1 : c * L ≤ Real.exp (c * L) := by
      have := Real.add_one_le_exp (c * L)
      linarith
    have h4 := mul_le_mul_of_nonneg_left h1 hk
    have h5 := mul_le_mul_of_nonneg_right h hL0.le
    rw [one_mul, mul_assoc] at h5
    exact h5.trans h4
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = Real.exp (L / 10) := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = Real.exp (L / 20) := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = Real.exp (L / 40) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = L * Real.log L := ⟨_, rfl⟩
  have hz0 : 0 < z := hz ▸ Real.exp_pos _
  have hh0 : 0 < h := hh ▸ Real.exp_pos _
  have hk0 : 0 < k := hk ▸ Real.exp_pos _
  have hlogz : Real.log z = L / 10 := by rw [hz, Real.log_exp]
  have hh2 : 2 ≤ h := by
    have := Real.add_one_le_exp (L / 20)
    linarith
  have hk1 : 1 ≤ k := hk ▸ Real.one_le_exp (by linarith)
  have hz2 : 2 ≤ z := by
    have := Real.add_one_le_exp (L / 10)
    linarith
  have hzz₀ : z₀ ≤ z := by
    have h1 : Real.log z₀ ≤ L / 10 := by linarith
    have := Real.exp_le_exp.2 h1
    rwa [Real.exp_log (by linarith), ← hz] at this
  have hzx : z ≤ x := by
    rw [hz, hxL]
    exact Real.exp_le_exp.2 (by linarith)
  have hhz : h * h = z := by
    rw [hh, hz, ← Real.exp_add]
    ring_nf
  have hkh : k * k = h := by
    rw [hk, hh, ← Real.exp_add]
    ring_nf
  have hxk : x / k ≤ 40 * (x / L) := by
    have h1 : x / k = Real.exp ((39 / 40) * L) := by
      rw [hxL, hk, ← Real.exp_sub]
      ring_nf
    rw [h1]
    refine habs _ _ (hlin _ _ (by norm_num) (by norm_num))
  have hlogL : 1 ≤ Real.log L := by
    refine (Real.le_log_iff_exp_le hL0).2 ?_
    have := Real.exp_one_lt_d9
    linarith
  have hW2 : L ≤ W := hW ▸ le_mul_of_one_le_right hL0.le hlogL
  have hlogLW : Real.log L ≤ Real.log W := Real.log_le_log hL0 hW2
  have hlogW : 1 ≤ Real.log W := hlogL.trans hlogLW
  -- the prefix decomposition
  have hpre : ∀ n : ℕ, ∃ b d : ℕ, 1 ≤ n →
      b ∣ n ∧ b * d = n ∧ 1 ≤ b ∧ (b : ℝ) ≤ z ∧
      (∀ p q : ℕ, p.Prime → p ∣ b → q.Prime → q ∣ d → p < q) ∧
      (d = 1 ∨ (b * (Nat.minFac d) ^ n.factorization (Nat.minFac d) > z ∧
                Nat.Prime (Nat.minFac d) ∧ Nat.minFac d ∣ d ∧
                ∀ q : ℕ, q.Prime → q ∣ d → Nat.minFac d ≤ q ∧
                  (Nat.minFac d) ^ n.factorization (Nat.minFac d) ∣ n)) := by
    intro n
    by_cases hn : 1 ≤ n
    · obtain ⟨b, d, hbd⟩ := shiuPrefix_spec z n (by linarith) hn
      exact ⟨b, d, fun _ => hbd⟩
    · exact ⟨1, 1, fun h => absurd h hn⟩
  choose β δ hβδ using hpre
  obtain ⟨M, hM⟩ : ∃ M : Finset ℕ,
      M = (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => z < (n : ℝ)) := ⟨_, rfl⟩
  have hfacts : ∀ n ∈ M, β n * δ n = n ∧ 1 ≤ β n ∧ 1 ≤ δ n ∧ (β n : ℝ) ≤ z ∧
      (n : ℝ) ≤ x ∧ (Nat.minFac (δ n)).Prime ∧
      (∀ p : ℕ, p.Prime → p ∣ δ n → Nat.minFac (δ n) ≤ p) ∧
      (∀ p : ℕ, p.Prime → p ∣ β n → p < Nat.minFac (δ n)) ∧
      z < (β n : ℝ) * ((Nat.minFac (δ n) : ℝ)) ^ n.factorization (Nat.minFac (δ n)) ∧
      (Nat.minFac (δ n)) ^ n.factorization (Nat.minFac (δ n)) ∣ n := by
    intro n hn
    rw [hM, Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨hn1, hnx⟩, hzn⟩ := hn
    obtain ⟨_, hbd, hb1, hbz, hord, hlast⟩ := hβδ n hn1
    have hd1 : 1 ≤ δ n := by
      rcases Nat.eq_zero_or_pos (δ n) with h0 | h0
      · rw [h0, mul_zero] at hbd
        omega
      · exact h0
    have hdne : δ n ≠ 1 := by
      intro h1
      rw [h1, mul_one] at hbd
      rw [hbd] at hbz
      linarith
    obtain ⟨hbig, hqp, hqd, hmin⟩ := hlast.resolve_left hdne
    refine ⟨hbd, hb1, hd1, hbz, ?_, hqp, fun p hp hpd => (hmin p hp hpd).1,
      fun p hp hpb => hord p _ hp hpb hqp hqd, by exact_mod_cast hbig, (hmin _ hqp hqd).2⟩
    exact le_trans (by exact_mod_cast hnx) (Nat.floor_le hx0.le)
  have hsmooth : ∀ n ∈ M, δ n ∈ Finset.Icc 1 ⌊x / (β n : ℝ)⌋₊ := by
    intro n hn
    obtain ⟨hbd, hb1, hd1, _, hnx, _⟩ := hfacts n hn
    rw [Finset.mem_Icc]
    refine ⟨hd1, Nat.le_floor ?_⟩
    have hb0 : (0 : ℝ) < β n := by exact_mod_cast hb1
    rw [le_div_iff₀ hb0]
    have : ((δ n : ℕ) : ℝ) * (β n : ℝ) = n := by
      rw [mul_comm]
      exact_mod_cast hbd
    linarith
  have hβz : ∀ n ∈ M, β n ∈ Finset.Icc 1 ⌊z⌋₊ := by
    intro n hn
    obtain ⟨_, hb1, _, hbz, _⟩ := hfacts n hn
    exact Finset.mem_Icc.2 ⟨hb1, Nat.le_floor hbz⟩
  have hzsum : ∀ B : Finset ℕ, B ⊆ Finset.Icc 1 ⌊z⌋₊ → ∑ b ∈ B, g b ≤ z := by
    intro B hB
    have h1 : ∑ b ∈ B, g b ≤ ∑ _b ∈ B, (1 : ℝ) := Finset.sum_le_sum fun b hb =>
      (hg01 b (Finset.mem_Icc.1 (hB hb)).1).2
    have h4 := Finset.card_le_card hB
    rw [Nat.card_Icc] at h4
    have h5 : (B.card : ℝ) ≤ (⌊z⌋₊ : ℝ) := by exact_mod_cast (show B.card ≤ ⌊z⌋₊ by omega)
    rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    exact h1.trans (h5.trans (Nat.floor_le hz0.le))
  -- the range `n ≤ z`
  have hsmall : ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ¬ z < (n : ℝ)), g n ≤
      2 * (x / L) := by
    have h1 : (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ¬ z < (n : ℝ)) ⊆
        Finset.Icc 1 ⌊z⌋₊ := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      exact Finset.mem_Icc.2 ⟨hn.1.1, Nat.le_floor (not_lt.1 hn.2)⟩
    refine (hzsum _ h1).trans ?_
    have h4 : z = Real.exp ((1 / 10) * L) := by
      rw [hz]
      ring_nf
    rw [h4]
    exact habs _ _ (hlin _ _ (by norm_num) (by norm_num))
  -- class I
  have hI : ∑ n ∈ M.filter (fun n => h < (Nat.minFac (δ n) : ℝ)), g n ≤
      CA * (20 * C2 + 2) * (E * (x / L)) := by
    have hbound := shiu_class_bound g hg01 hmul
      (M.filter (fun n => h < (Nat.minFac (δ n) : ℝ))) (Finset.Icc 1 ⌊z⌋₊)
      (fun b => (Finset.Icc 1 ⌊x / (b : ℝ)⌋₊).filter (fun d => yRough h d)) β δ
      (fun n hn => (hfacts n (Finset.mem_filter.1 hn).1).1)
      (fun n hn => hβz n (Finset.mem_filter.1 hn).1)
      (fun n hn => by
        rw [Finset.mem_filter] at hn ⊢
        obtain ⟨hn, hq⟩ := hn
        obtain ⟨_, _, hd1, _, _, _, hmin, _⟩ := hfacts n hn
        refine ⟨hsmooth n hn, by omega, fun p hp hpd => ?_⟩
        exact lt_of_lt_of_le hq (by exact_mod_cast hmin p hp hpd))
      (fun b hb => (Finset.mem_Icc.1 hb).1)
      (fun b _ d hd => (Finset.mem_Icc.1 (Finset.mem_filter.1 hd).1).1)
    have hcard : ∀ b ∈ Finset.Icc 1 ⌊z⌋₊,
        g b * (((Finset.Icc 1 ⌊x / (b : ℝ)⌋₊).filter (fun d => yRough h d)).card : ℝ) ≤
          CA * (20 * (x / L)) * (g b / (b : ℝ)) + CA * z * g b := by
      intro b hb
      have hb1 := (Finset.mem_Icc.1 hb).1
      have hb0 : (0 : ℝ) < b := by exact_mod_cast hb1
      have h1 := hA (x / b) (div_nonneg hx0.le hb0.le) h hh2
      have h4 : Real.log h = L / 20 := by rw [hh, Real.log_exp]
      rw [h4, show h ^ 2 = z by rw [sq]; exact hhz] at h1
      refine (mul_le_mul_of_nonneg_left h1 (hg01 b hb1).1).trans (le_of_eq ?_)
      field_simp
      ring
    have hsum := Finset.sum_le_sum hcard
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    refine (hbound.trans hsum).trans ?_
    have hrec : ∑ b ∈ Finset.Icc 1 ⌊z⌋₊, g b / (b : ℝ) ≤ C2 * E := by
      refine (h2 g hg hg01 z hz2).trans (mul_le_mul_of_nonneg_left ?_ hC2.le)
      rw [hE]
      refine Real.exp_le_exp.2 (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right (Nat.floor_le_floor hzx)))
        (fun p hp _ => ?_))
      rw [Finset.mem_filter] at hp
      exact div_nonneg (hg01 p hp.2.one_lt.le).1 (Nat.cast_nonneg p)
    have hzz : z * z ≤ 2 * (x / L) := by
      have h4 : z * z = Real.exp ((1 / 5) * L) := by
        rw [hz, ← Real.exp_add]
        ring_nf
      rw [h4]
      exact habs _ _ (hlin _ _ (by norm_num) (by norm_num))
    have h5 := mul_le_mul_of_nonneg_left hrec
      (show 0 ≤ CA * (20 * (x / L)) from mul_nonneg hCA.le (by linarith))
    have h6 := mul_le_mul_of_nonneg_left (hzsum _ (subset_refl _))
      (show 0 ≤ CA * z from mul_nonneg hCA.le hz0.le)
    have h7 : CA * z * z ≤ CA * (2 * (E * (x / L))) := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (hzz.trans ?_) hCA.le
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hxdiv0 hE1) (by norm_num)
    have h8 : CA * (20 * (x / L)) * (C2 * E) + CA * (2 * (E * (x / L))) =
        CA * (20 * C2 + 2) * (E * (x / L)) := by ring
    linarith only [h5, h6, h7, h8]
  -- class II
  have hII : ∑ n ∈ (M.filter (fun n => ¬ h < (Nat.minFac (δ n) : ℝ))).filter
      (fun n => (β n : ℝ) ≤ h), g n ≤ 120 * (x / L) := by
    obtain ⟨S, hS⟩ : ∃ S : Finset ℕ, S = (M.filter (fun n =>
        ¬ h < (Nat.minFac (δ n) : ℝ))).filter (fun n => (β n : ℝ) ≤ h) := ⟨_, rfl⟩
    rw [← hS]
    have h1 : ∑ n ∈ S, g n ≤ (S.card : ℝ) := by
      have h1' : ∑ n ∈ S, g n ≤ ∑ _n ∈ S, (1 : ℝ) := by
        refine Finset.sum_le_sum fun n hn => (hg01 n ?_).2
        rw [hS, Finset.mem_filter, Finset.mem_filter, hM, Finset.mem_filter,
          Finset.mem_Icc] at hn
        exact hn.1.1.1.1
      simpa using h1'
    have hex : ∀ p : ℕ, p.Prime → ∃ s : ℕ, h < (p : ℝ) ^ s := fun p hp =>
      pow_unbounded_of_one_lt h (by exact_mod_cast hp.one_lt)
    obtain ⟨s, hs⟩ : ∃ s : ℕ → ℕ, ∀ p : ℕ, p.Prime →
        h < (p : ℝ) ^ s p ∧ ∀ t < s p, (p : ℝ) ^ t ≤ h := by
      refine ⟨fun p => if hp : p.Prime then Nat.find (hex p hp) else 0, fun p hp => ?_⟩
      simp only [dif_pos hp]
      exact ⟨Nat.find_spec (hex p hp), fun t ht => not_lt.1 (Nat.find_min (hex p hp) ht)⟩
    obtain ⟨P, hP⟩ : ∃ P : Finset ℕ, P = (Finset.Icc 2 ⌊h⌋₊).filter Nat.Prime := ⟨_, rfl⟩
    have hsub : S ⊆ P.biUnion (fun p => (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => p ^ s p ∣ n)) := by
      intro n hn
      rw [hS, Finset.mem_filter, Finset.mem_filter] at hn
      obtain ⟨⟨hnM, hq⟩, hbh⟩ := hn
      obtain ⟨_, hb1, _, _, _, hqp, _, _, hbig, hdvd⟩ := hfacts n hnM
      have hqh : (Nat.minFac (δ n) : ℝ) ≤ h := not_lt.1 hq
      rw [hM, Finset.mem_filter, Finset.mem_Icc] at hnM
      rw [Finset.mem_biUnion]
      refine ⟨Nat.minFac (δ n), ?_, ?_⟩
      · rw [hP, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hqp.two_le, Nat.le_floor hqh⟩, hqp⟩
      rw [Finset.mem_filter, Finset.mem_Ioc]
      refine ⟨⟨hnM.1.1, hnM.1.2⟩, (pow_dvd_pow _ ?_).trans hdvd⟩
      by_contra hlt
      have h4 := (hs _ hqp).2 _ (not_le.1 hlt)
      have h5 : z < h * h := by
        refine lt_of_lt_of_le hbig (mul_le_mul hbh h4 ?_ hh0.le)
        positivity
      rw [hhz] at h5
      exact lt_irrefl z h5
    have hcard : (S.card : ℝ) ≤ ∑ p ∈ P, x * (1 / (p : ℝ) ^ s p) := by
      have h4 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      have h5 : (S.card : ℝ) ≤ ∑ p ∈ P,
          (((Finset.Ioc 0 ⌊x⌋₊).filter (fun n => p ^ s p ∣ n)).card : ℝ) := by
        exact_mod_cast h4
      refine h5.trans (Finset.sum_le_sum fun p _ => ?_)
      rw [Nat.Ioc_filter_dvd_card_eq_div]
      refine Nat.cast_div_le.trans ?_
      rw [Nat.cast_pow, mul_one_div]
      exact div_le_div_of_nonneg_right (Nat.floor_le hx0.le) (by positivity)
    have hsum : ∑ p ∈ P, 1 / (p : ℝ) ^ s p ≤ 3 / k := by
      rw [← Finset.sum_filter_add_sum_filter_not P (fun p : ℕ => (p : ℝ) ≤ k)]
      have hlo : ∑ p ∈ P.filter (fun p : ℕ => (p : ℝ) ≤ k), 1 / (p : ℝ) ^ s p ≤ 1 / k := by
        have h4 : ∀ p ∈ P.filter (fun p : ℕ => (p : ℝ) ≤ k), 1 / (p : ℝ) ^ s p ≤ 1 / h := by
          intro p hp
          rw [Finset.mem_filter, hP, Finset.mem_filter] at hp
          exact one_div_le_one_div_of_le hh0 (hs p hp.1.2).1.le
        refine (Finset.sum_le_sum h4).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have h5 : P.filter (fun p : ℕ => (p : ℝ) ≤ k) ⊆ Finset.Icc 1 ⌊k⌋₊ := by
          intro p hp
          rw [Finset.mem_filter, hP, Finset.mem_filter, Finset.mem_Icc] at hp
          exact Finset.mem_Icc.2 ⟨by omega, Nat.le_floor hp.2⟩
        have h6 := Finset.card_le_card h5
        rw [Nat.card_Icc] at h6
        have h7 : ((P.filter (fun p : ℕ => (p : ℝ) ≤ k)).card : ℝ) ≤ k :=
          le_trans (by
            exact_mod_cast (show (P.filter (fun p : ℕ => (p : ℝ) ≤ k)).card ≤ ⌊k⌋₊ by omega))
            (Nat.floor_le hk0.le)
        refine (mul_le_mul_of_nonneg_right h7 (div_nonneg zero_le_one hh0.le)).trans
          (le_of_eq ?_)
        rw [← hkh]
        field_simp
      have hhi : ∑ p ∈ P.filter (fun p : ℕ => ¬ (p : ℝ) ≤ k), 1 / (p : ℝ) ^ s p ≤ 2 / k := by
        have h4 : ∀ p ∈ P.filter (fun p : ℕ => ¬ (p : ℝ) ≤ k),
            1 / (p : ℝ) ^ s p ≤ 1 / (p : ℝ) ^ 2 := by
          intro p hp
          rw [Finset.mem_filter, hP, Finset.mem_filter, Finset.mem_Icc] at hp
          obtain ⟨⟨⟨_, hph⟩, hpp⟩, _⟩ := hp
          have hph' : (p : ℝ) ≤ h := le_trans (by exact_mod_cast hph) (Nat.floor_le hh0.le)
          have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpp.one_lt.le
          have hs2 : 2 ≤ s p := by
            by_contra hcon
            have h5 := (hs p hpp).1
            have h6 : (p : ℝ) ^ s p ≤ (p : ℝ) ^ 1 := pow_le_pow_right₀ hp1 (by omega)
            rw [pow_one] at h6
            linarith
          exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hp1 hs2)
        have h5 : P.filter (fun p : ℕ => ¬ (p : ℝ) ≤ k) ⊆ Finset.Ioc ⌊k⌋₊ ⌊h⌋₊ := by
          intro p hp
          rw [Finset.mem_filter, hP, Finset.mem_filter, Finset.mem_Icc] at hp
          refine Finset.mem_Ioc.2 ⟨(Nat.floor_lt hk0.le).2 (not_le.1 hp.2), hp.1.1.2⟩
        refine (Finset.sum_le_sum h4).trans
          ((Finset.sum_le_sum_of_subset_of_nonneg h5 fun n _ _ => by positivity).trans
            (shiu_inv_sq_tail_bound k hk1 ⌊h⌋₊))
      have h8 : 1 / k + 2 / k = 3 / k := by ring
      linarith only [hlo, hhi, h8]
    rw [← Finset.mul_sum] at hcard
    have h9 := hcard.trans (mul_le_mul_of_nonneg_left hsum hx0.le)
    have h10 : x * (3 / k) = 3 * (x / k) := by ring
    linarith only [h1, h9, h10, hxk]
  -- class III
  have hIII : ∑ n ∈ ((M.filter (fun n => ¬ h < (Nat.minFac (δ n) : ℝ))).filter
      (fun n => ¬ (β n : ℝ) ≤ h)).filter (fun n => (Nat.minFac (δ n) : ℝ) ≤ W), g n ≤
      40 * (x / L) := by
    obtain ⟨S, hS⟩ : ∃ S : Finset ℕ, S = ((M.filter (fun n =>
        ¬ h < (Nat.minFac (δ n) : ℝ))).filter (fun n => ¬ (β n : ℝ) ≤ h)).filter
        (fun n => (Nat.minFac (δ n) : ℝ) ≤ W) := ⟨_, rfl⟩
    rw [← hS]
    have hSM : ∀ n ∈ S, n ∈ M := by
      intro n hn
      rw [hS, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter] at hn
      exact hn.1.1.1
    have h1 : ∑ n ∈ S, g n ≤ ∑ _n ∈ S, (1 : ℝ) := by
      refine Finset.sum_le_sum fun n hn => (hg01 n ?_).2
      have := hSM n hn
      rw [hM, Finset.mem_filter, Finset.mem_Icc] at this
      exact this.1.1
    obtain ⟨B3, hB3⟩ : ∃ B : Finset ℕ, B = (Finset.Icc 1 ⌊z⌋₊).filter (fun b : ℕ =>
        h < (b : ℝ) ∧ ∀ p : ℕ, p.Prime → p ∣ b → (p : ℝ) ≤ W) := ⟨_, rfl⟩
    have hbound := shiu_class_bound (fun _ => (1 : ℝ)) (fun _ _ => ⟨zero_le_one, le_rfl⟩)
      (fun _ _ _ _ => (one_mul 1).symm) S B3 (fun b => Finset.Icc 1 ⌊x / (b : ℝ)⌋₊) β δ
      (fun n hn => (hfacts n (hSM n hn)).1)
      (fun n hn => by
        have hnM := hSM n hn
        rw [hS, Finset.mem_filter, Finset.mem_filter] at hn
        rw [hB3, Finset.mem_filter]
        refine ⟨hβz n hnM, not_le.1 hn.1.2, fun p hp hpb => ?_⟩
        obtain ⟨_, _, _, _, _, _, _, hlt, _⟩ := hfacts n hnM
        exact le_trans (by exact_mod_cast (hlt p hp hpb).le) hn.2)
      (fun n hn => hsmooth n (hSM n hn))
      (fun b hb => by
        rw [hB3, Finset.mem_filter, Finset.mem_Icc] at hb
        exact hb.1.1)
      (fun b _ d hd => (Finset.mem_Icc.1 hd).1)
    have hcard : ∀ b ∈ B3, (1 : ℝ) * ((Finset.Icc 1 ⌊x / (b : ℝ)⌋₊).card : ℝ) ≤ x / h := by
      intro b hb
      rw [hB3, Finset.mem_filter] at hb
      have hb0 : (0 : ℝ) < b := lt_trans hh0 hb.2.1
      rw [one_mul, Nat.card_Icc, Nat.add_sub_cancel]
      exact (Nat.floor_le (div_nonneg hx0.le hb0.le)).trans
        (div_le_div_of_nonneg_left hx0.le hh0 hb.2.1.le)
    have hsum := hbound.trans (Finset.sum_le_sum hcard)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum h1
    have hB3card : (B3.card : ℝ) ≤ k := by
      obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = Real.sqrt (Real.log L) := ⟨_, rfl⟩
      have hσ1 : 1 ≤ σ := by
        rw [hσ, ← Real.sqrt_one]
        exact Real.sqrt_le_sqrt hlogL
      have hσ0 : 0 < σ := by linarith
      have hσ2 : σ ^ 2 = Real.log L := by
        rw [hσ]
        exact Real.sq_sqrt (by linarith)
      have hσC : 4 + 40 * CB ≤ σ := by
        have h4 : (4 + 40 * CB) ^ 2 ≤ Real.log L :=
          (Real.le_log_iff_exp_le hL0).2 hLexp
        rw [hσ, ← Real.sqrt_sq (show 0 ≤ 4 + 40 * CB by linarith)]
        exact Real.sqrt_le_sqrt h4
      have hW2' : 2 ≤ W := by linarith
      have h4 := shiu_smooth_rankin z W (1 / σ) hz2 hW2' (by positivity)
        (by rw [div_le_one hσ0]; exact hσ1)
      have h5 : B3 ⊆ (Finset.Icc 1 ⌊z⌋₊).filter
          (fun n : ℕ => ∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) ≤ W) := by
        intro b hb
        rw [hB3, Finset.mem_filter] at hb
        exact Finset.mem_filter.2 ⟨hb.1, hb.2.2⟩
      refine le_trans (by exact_mod_cast Finset.card_le_card h5) (h4.trans ?_)
      rw [hk]
      refine Real.exp_le_exp.2 ?_
      rw [hlogz, one_div_one_div]
      have h6 := hPB W hW2'
      have h7 : CB * W / (Real.log W) ^ 2 ≤ CB * L / σ ^ 2 := by
        have h8 : CB * W / (Real.log W) ^ 2 ≤ CB * W / (Real.log L) ^ 2 :=
          div_le_div_of_nonneg_left (mul_nonneg hCB.le (by linarith))
            (pow_pos (by linarith) 2) (pow_le_pow_left₀ (by linarith) hlogLW 2)
        have h9 : CB * W / (Real.log L) ^ 2 = CB * L / σ ^ 2 := by
          have h10 : Real.log L ≠ 0 := by linarith
          rw [hσ2, hW]
          field_simp
          ring
        exact h8.trans h9.le
      have h11 := mul_le_mul_of_nonneg_left (h6.trans h7) hσ0.le
      have h12 : σ * (CB * L / σ ^ 2) = CB * L / σ := by
        field_simp
        ring
      have h13 : 1 / σ * (L / 10) + CB * L / σ ≤ L / 40 := by
        have h14 : 1 / σ * (L / 10) + CB * L / σ = L * (1 / 10 + CB) / σ := by ring
        rw [h14, div_le_iff₀ hσ0]
        have h15 := mul_le_mul_of_nonneg_left hσC hL0.le
        linarith only [h15]
      linarith only [h11, h12, h13]
    have h16 : (B3.card : ℝ) * (x / h) ≤ k * (x / h) :=
      mul_le_mul_of_nonneg_right hB3card (div_nonneg hx0.le hh0.le)
    have h17 : k * (x / h) = x / k := by
      rw [← hkh]
      field_simp
      ring
    have h18 : (S.card : ℝ) ≤ x / k := by
      linarith only [hsum, h16, h17]
    exact h1.trans (h18.trans hxk)
  -- class IV
  have hIV : ∑ n ∈ ((M.filter (fun n => ¬ h < (Nat.minFac (δ n) : ℝ))).filter
      (fun n => ¬ (β n : ℝ) ≤ h)).filter (fun n => ¬ (Nat.minFac (δ n) : ℝ) ≤ W), g n ≤
      CA * (10 * CC * K + 3) * (E * (x / L)) := by
    obtain ⟨S, hS⟩ : ∃ S : Finset ℕ, S = ((M.filter (fun n =>
        ¬ h < (Nat.minFac (δ n) : ℝ))).filter (fun n => ¬ (β n : ℝ) ≤ h)).filter
        (fun n => ¬ (Nat.minFac (δ n) : ℝ) ≤ W) := ⟨_, rfl⟩
    rw [← hS]
    obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ → ℕ,
        ρ = fun n => ⌊(L / 10) / Real.log (Nat.minFac (δ n))⌋₊ := ⟨_, rfl⟩
    obtain ⟨r₀, hr₀⟩ : ∃ r : ℕ, r = ⌊(L / 10) / Real.log W⌋₊ := ⟨_, rfl⟩
    have hW0 : 0 < W := by linarith
    have hlogW0 : 0 < Real.log W := by linarith
    have hSfacts : ∀ n ∈ S, n ∈ M ∧ h < (β n : ℝ) ∧ (Nat.minFac (δ n) : ℝ) ≤ h ∧
        W < (Nat.minFac (δ n) : ℝ) := by
      intro n hn
      rw [hS, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter] at hn
      exact ⟨hn.1.1.1, not_le.1 hn.1.2, not_lt.1 hn.1.1.2, not_le.1 hn.2⟩
    have hmaps : ∀ n ∈ S, ρ n ∈ Finset.Icc 2 r₀ := by
      intro n hn
      obtain ⟨_, _, hqh, hWq⟩ := hSfacts n hn
      have hlogq : Real.log W < Real.log (Nat.minFac (δ n)) := Real.log_lt_log hW0 hWq
      have hlogq0 : 0 < Real.log (Nat.minFac (δ n)) := lt_trans hlogW0 hlogq
      have hlogqh : Real.log (Nat.minFac (δ n)) ≤ L / 20 := by
        have := Real.log_le_log (lt_trans hW0 hWq) hqh
        rwa [hh, Real.log_exp] at this
      rw [Finset.mem_Icc, hρ, hr₀]
      constructor
      · refine Nat.le_floor ?_
        rw [le_div_iff₀ hlogq0]
        push_cast
        linarith
      · exact Nat.floor_le_floor
          (div_le_div_of_nonneg_left (by linarith) hlogW0 hlogq.le)
    have hfiber : ∀ r ∈ Finset.Icc 2 r₀, ∑ n ∈ S.filter (fun n => ρ n = r), g n ≤
        CA * (10 * CC * (E * (x / L))) *
          (((r : ℝ) + 1) * Real.exp (-((r : ℝ) * Real.log r / 16))) +
        CA * Real.exp ((1 / 6) * L) := by
      intro r hr
      rw [Finset.mem_Icc] at hr
      have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr.1
      have hr0 : (0 : ℝ) < r := by linarith
      have hrW : (r : ℝ) ≤ (L / 10) / Real.log W := by
        have h4 : (r : ℝ) ≤ (r₀ : ℝ) := by exact_mod_cast hr.2
        exact h4.trans (hr₀ ▸ Nat.floor_le (div_nonneg (by linarith) hlogW0.le))
      obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = Real.exp ((L / 10) / ((r : ℝ) + 1)) := ⟨_, rfl⟩
      have hlogZ : Real.log Z = (L / 10) / ((r : ℝ) + 1) := by rw [hZ, Real.log_exp]
      have hZ2 : 2 ≤ Z := by
        have h4 : 1 ≤ (L / 10) / ((r : ℝ) + 1) := by
          rw [le_div_iff₀ (by linarith), one_mul]
          rw [le_div_iff₀ hlogW0] at hrW
          have h5 : (3 : ℝ) ≤ Real.log W := by
            refine (Real.le_log_iff_exp_le hW0).2 ?_
            have h6 : Real.exp 3 ≤ 30 := by
              rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
              have h7 := Real.exp_one_lt_d9
              have h8 : Real.exp 1 ^ 3 ≤ (2.7182818286 : ℝ) ^ 3 :=
                pow_le_pow_left₀ (Real.exp_pos 1).le h7.le 3
              exact h8.trans (by norm_num)
            linarith
          have h9 := mul_le_mul_of_nonneg_left h5 hr0.le
          linarith
        have h10 := Real.exp_le_exp.2 h4
        rw [← hZ] at h10
        have := Real.add_one_le_exp (1 : ℝ)
        linarith
      have hzr : z ^ ((1 : ℝ) / r) = Real.exp ((L / 10) / r) := by
        rw [hz, ← Real.exp_mul]
        ring_nf
      have hz12 : z ^ ((1 : ℝ) / 2) = h := by
        rw [hz, hh, ← Real.exp_mul]
        ring_nf
      obtain ⟨Br, hBr⟩ : ∃ B : Finset ℕ, B = (Finset.Icc 1 ⌊z⌋₊).filter (fun b : ℕ =>
          z ^ ((1 : ℝ) / 2) ≤ (b : ℝ) ∧
          ∀ p : ℕ, p.Prime → p ∣ b → (p : ℝ) ≤ z ^ ((1 : ℝ) / (r : ℝ))) := ⟨_, rfl⟩
      have hbound := shiu_class_bound g hg01 hmul (S.filter (fun n => ρ n = r)) Br
        (fun b => (Finset.Icc 1 ⌊x / (b : ℝ)⌋₊).filter (fun d => yRough Z d)) β δ
        (fun n hn => (hfacts n (hSfacts n (Finset.mem_filter.1 hn).1).1).1)
        (fun n hn => by
          rw [Finset.mem_filter] at hn
          obtain ⟨hnM, hbh, hqh, hWq⟩ := hSfacts n hn.1
          obtain ⟨_, _, _, _, _, _, _, hlt, _⟩ := hfacts n hnM
          rw [hBr, Finset.mem_filter, hz12]
          refine ⟨hβz n hnM, hbh.le, fun p hp hpb => ?_⟩
          have hlogq0 : 0 < Real.log (Nat.minFac (δ n)) :=
            lt_trans hlogW0 (Real.log_lt_log hW0 hWq)
          have hρle : (ρ n : ℝ) ≤ (L / 10) / Real.log (Nat.minFac (δ n)) := by
            rw [hρ]
            exact Nat.floor_le (div_nonneg (by linarith) hlogq0.le)
          rw [hn.2, le_div_iff₀ hlogq0] at hρle
          have h4 : Real.log (Nat.minFac (δ n)) ≤ (L / 10) / r := by
            rw [le_div_iff₀ hr0, mul_comm]
            exact hρle
          have h5 := Real.exp_le_exp.2 h4
          rw [Real.exp_log (lt_trans hW0 hWq)] at h5
          rw [hzr]
          exact le_trans (by exact_mod_cast (hlt p hp hpb).le) h5)
        (fun n hn => by
          rw [Finset.mem_filter] at hn
          obtain ⟨hnM, _, _, hWq⟩ := hSfacts n hn.1
          obtain ⟨_, _, hd1, _, _, _, hmin, _⟩ := hfacts n hnM
          refine Finset.mem_filter.2 ⟨hsmooth n hnM, by omega, fun p hp hpd => ?_⟩
          have hlogq0 : 0 < Real.log (Nat.minFac (δ n)) :=
            lt_trans hlogW0 (Real.log_lt_log hW0 hWq)
          have hρlt : (L / 10) / Real.log (Nat.minFac (δ n)) < (ρ n : ℝ) + 1 := by
            rw [hρ]
            exact Nat.lt_floor_add_one _
          rw [hn.2, div_lt_iff₀ hlogq0] at hρlt
          have h4 : (L / 10) / ((r : ℝ) + 1) < Real.log (Nat.minFac (δ n)) := by
            rw [div_lt_iff₀ (by linarith), mul_comm]
            exact hρlt
          have h5 := Real.exp_lt_exp.2 h4
          rw [Real.exp_log (lt_trans hW0 hWq), ← hZ] at h5
          exact lt_of_lt_of_le h5 (by exact_mod_cast hmin p hp hpd))
        (fun b hb => by
          rw [hBr, Finset.mem_filter, Finset.mem_Icc] at hb
          exact hb.1.1)
        (fun b _ d hd => (Finset.mem_Icc.1 (Finset.mem_filter.1 hd).1).1)
      have hZsq : Z ^ 2 ≤ Real.exp ((1 / 15) * L) := by
        rw [hZ, sq, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h4 : (L / 10) / ((r : ℝ) + 1) ≤ (L / 10) / 3 :=
          div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
        linarith
      have hcard : ∀ b ∈ Br,
          g b * (((Finset.Icc 1 ⌊x / (b : ℝ)⌋₊).filter (fun d => yRough Z d)).card : ℝ) ≤
            CA * (10 * ((r : ℝ) + 1) * (x / L)) * (g b / (b : ℝ)) +
              CA * Real.exp ((1 / 15) * L) * g b := by
        intro b hb
        rw [hBr, Finset.mem_filter, Finset.mem_Icc] at hb
        have hb1 := hb.1.1
        have hb0 : (0 : ℝ) < b := by exact_mod_cast hb1
        have h4 := hA (x / b) (div_nonneg hx0.le hb0.le) Z hZ2
        rw [hlogZ] at h4
        have h5 : x / (b : ℝ) / ((L / 10) / ((r : ℝ) + 1)) =
            10 * ((r : ℝ) + 1) * (x / L) * (1 / b) := by
          have h6 : (r : ℝ) + 1 ≠ 0 := by positivity
          field_simp
          ring
        rw [h5] at h4
        have h7 := h4.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hZsq) hCA.le)
        refine (mul_le_mul_of_nonneg_left h7 (hg01 b hb1).1).trans (le_of_eq ?_)
        ring
      have hsum := Finset.sum_le_sum hcard
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
      have hrbound : (r : ℝ) ≤ Real.log z / Real.log (Real.log z * Real.log (Real.log z)) := by
        rw [hlogz]
        have h4 : 1 ≤ Real.log (L / 10) := by
          refine (Real.le_log_iff_exp_le (by linarith)).2 ?_
          have := Real.exp_one_lt_d9
          linarith
        have h5 : 3 ≤ L / 10 * Real.log (L / 10) := by
          have h6 : L / 10 ≤ L / 10 * Real.log (L / 10) :=
            le_mul_of_one_le_right (by linarith) h4
          linarith
        have h7 : 0 < Real.log (L / 10 * Real.log (L / 10)) :=
          Real.log_pos (by linarith)
        have h8 : L / 10 * Real.log (L / 10) ≤ W := by
          rw [hW]
          exact mul_le_mul (by linarith) (Real.log_le_log (by linarith) (by linarith))
            (by linarith) hL0.le
        have h9 : Real.log (L / 10 * Real.log (L / 10)) ≤ Real.log W :=
          Real.log_le_log (by linarith) h8
        exact hrW.trans (div_le_div_of_nonneg_left (by linarith) h7 h9)
      have hrough := h3 g hg hg01 z r hzz₀ hr2 hrbound
      rw [← hBr] at hrough
      have hrec : ∑ b ∈ Br, g b / (b : ℝ) ≤
          CC * E * Real.exp (-((r : ℝ) * Real.log r / 16)) := by
        refine hrough.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ?_ hCC.le) (Real.exp_pos _).le)
        rw [hE]
        refine Real.exp_le_exp.2 (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right (Nat.floor_le_floor hzx)))
          (fun p hp _ => ?_))
        rw [Finset.mem_filter] at hp
        exact div_nonneg (hg01 p hp.2.one_lt.le).1 (Nat.cast_nonneg p)
      have hBsum : ∑ b ∈ Br, g b ≤ z :=
        hzsum Br (hBr ▸ Finset.filter_subset _ _)
      have h10 := mul_le_mul_of_nonneg_left hrec
        (show 0 ≤ CA * (10 * ((r : ℝ) + 1) * (x / L)) from
          mul_nonneg hCA.le (mul_nonneg (by positivity) hxdiv0))
      have h11 := mul_le_mul_of_nonneg_left hBsum
        (show 0 ≤ CA * Real.exp ((1 / 15) * L) from mul_nonneg hCA.le (Real.exp_pos _).le)
      have h12 : CA * Real.exp ((1 / 15) * L) * z = CA * Real.exp ((1 / 6) * L) := by
        rw [mul_assoc, hz, ← Real.exp_add]
        congr 2
        ring
      have h13 : CA * (10 * ((r : ℝ) + 1) * (x / L)) *
            (CC * E * Real.exp (-((r : ℝ) * Real.log r / 16))) =
          CA * (10 * CC * (E * (x / L))) *
            (((r : ℝ) + 1) * Real.exp (-((r : ℝ) * Real.log r / 16))) := by ring
      linarith only [hbound, hsum, h10, h11, h12, h13]
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine (Finset.sum_le_sum hfiber).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hKsum : ∑ r ∈ Finset.Icc 2 r₀,
        ((r : ℝ) + 1) * Real.exp (-((r : ℝ) * Real.log r / 16)) ≤ K := by
      rw [hK]
      exact sum_le_tsum _ (fun r _ => mul_nonneg (by positivity) (Real.exp_pos _).le)
        shiu_summable_rankin
    have hcardr : ((Finset.Icc 2 r₀).card : ℝ) ≤ L := by
      have h4 : (Finset.Icc 2 r₀).card ≤ r₀ := by
        rw [Nat.card_Icc]
        omega
      have h5 : (r₀ : ℝ) ≤ (L / 10) / Real.log W :=
        hr₀ ▸ Nat.floor_le (div_nonneg (by linarith) hlogW0.le)
      have h6 : (L / 10) / Real.log W ≤ L / 10 := div_le_self (by linarith) hlogW
      have h7 : ((Finset.Icc 2 r₀).card : ℝ) ≤ r₀ := by exact_mod_cast h4
      linarith
    have hlast : L * Real.exp ((1 / 6) * L) ≤ 3 * (x / L) := by
      have h4 : L ^ 2 ≤ 3 * Real.exp ((5 / 6) * L) := by
        have h5 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ (5 / 6) * L by linarith)
        nlinarith only [h5, hL30]
      have h6 := mul_le_mul_of_nonneg_left h4 (Real.exp_pos ((1 / 6) * L)).le
      have h7 : Real.exp ((1 / 6) * L) * (3 * Real.exp ((5 / 6) * L)) = 3 * x := by
        rw [mul_left_comm, ← Real.exp_add, hxL]
        congr 2
        ring
      rw [h7] at h6
      rw [mul_div_assoc', le_div_iff₀ hL0]
      have h8 : L * Real.exp ((1 / 6) * L) * L = Real.exp ((1 / 6) * L) * L ^ 2 := by ring
      rw [h8]
      exact h6
    have h10 := mul_le_mul_of_nonneg_left hKsum
      (show 0 ≤ CA * (10 * CC * (E * (x / L))) from
        mul_nonneg hCA.le (mul_nonneg (by linarith) (mul_nonneg (by linarith) hxdiv0)))
    have h11 : ((Finset.Icc 2 r₀).card : ℝ) * (CA * Real.exp ((1 / 6) * L)) ≤
        CA * (3 * (E * (x / L))) := by
      have h12 := mul_le_mul_of_nonneg_right hcardr
        (mul_nonneg hCA.le (Real.exp_pos ((1 / 6) * L)).le)
      refine h12.trans ?_
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left (hlast.trans ?_) hCA.le
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hxdiv0 hE1) (by norm_num)
    have h13 : CA * (10 * CC * (E * (x / L))) * K + CA * (3 * (E * (x / L))) =
        CA * (10 * CC * K + 3) * (E * (x / L)) := by ring
    linarith only [h10, h11, h13]
  -- assembly
  have hsplit : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, g n =
      ∑ n ∈ M, g n + ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ¬ z < (n : ℝ)), g n := by
    rw [hM, Finset.sum_filter_add_sum_filter_not]
  rw [hsplit, ← Finset.sum_filter_add_sum_filter_not M
      (fun n => h < (Nat.minFac (δ n) : ℝ)) g,
    ← Finset.sum_filter_add_sum_filter_not
      (M.filter (fun n => ¬ h < (Nat.minFac (δ n) : ℝ))) (fun n => (β n : ℝ) ≤ h) g,
    ← Finset.sum_filter_add_sum_filter_not
      ((M.filter (fun n => ¬ h < (Nat.minFac (δ n) : ℝ))).filter (fun n => ¬ (β n : ℝ) ≤ h))
      (fun n => (Nat.minFac (δ n) : ℝ) ≤ W) g]
  have hxE : x / L ≤ E * (x / L) := le_mul_of_one_le_left hxdiv0 hE1
  have hfinal : C * (x / L) * E = 2 * (E * (x / L)) + CA * (20 * C2 + 2) * (E * (x / L)) +
      120 * (E * (x / L)) + 40 * (E * (x / L)) + CA * (10 * CC * K + 3) * (E * (x / L)) := by
    rw [hC]; ring
  linarith only [hsmall, hI, hII, hIII, hIV, hxE, hfinal]

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound.ShiuAux
