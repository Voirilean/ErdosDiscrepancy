import ErdosDiscrepancy.Impl.BorweinChoiCoons.Basic

/-!
# Lemmas for the estimate (4.4) of §4 (`arXiv:1509.05363`)

On a good class `a (mod q^k)` the values `χ̃(n + m)` do not depend on `n ≡ a`, so the weighted
second moment controls the class sums of `h` after Cauchy–Schwarz and a shift `n ↦ n - m`.
-/

noncomputable section

open scoped BigOperators Classical
open ErdosDiscrepancy.Specs.Statements

namespace ErdosDiscrepancy.Impl.BorweinChoiCoons

namespace GoodClasses

variable {g : ℕ → ℂ} {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ)

/-! ### Periodicity of `χ̃` on good classes -/

lemma tildeChi_coprime (n : ℕ) : Nat.Coprime n q → 1 ≤ n → tildeChi g χ t n = χ (n : ZMod q) := by
  induction n using induction_on_primes with
  | h₀ => intro _ h; omega
  | h₁ =>
    intro _ _
    rw [(tildeChi_isCompletelyMultiplicative g χ t).1, Nat.cast_one, map_one]
  | h p a hp ih =>
    intro hc hpa
    have ha : 1 ≤ a := Nat.pos_of_ne_zero (by rintro rfl; simp at hpa)
    obtain ⟨hcp, hca⟩ := Nat.coprime_mul_iff_left.1 hc
    rw [(tildeChi_isCompletelyMultiplicative g χ t).2 p a hp.one_le ha,
      tildeChi_prime_of_not_dvd χ t ((Nat.Prime.coprime_iff_not_dvd hp).1 hcp) hp, ih hca ha,
      Nat.cast_mul, map_mul]

lemma tildeChi_periodic [NeZero q] {k M N : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hmod : N ≡ M [MOD q ^ k]) (hgood : ∀ p ∈ q.primeFactors, ¬ p ^ k ∣ M) :
    tildeChi g χ t N = tildeChi g χ t M := by
  have hq0 : q ≠ 0 := NeZero.ne q
  have hqk : q ^ k ≠ 0 := pow_ne_zero _ hq0
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = Nat.gcd M (q ^ k) := ⟨_, rfl⟩
  have hd0 : d ≠ 0 := hd ▸ Nat.gcd_ne_zero_right hqk
  have hdq : d * q ∣ q ^ k := by
    rw [← Nat.factorization_le_iff_dvd (mul_ne_zero hd0 hq0) hqk]
    intro p
    rw [Nat.factorization_mul hd0 hq0, Finsupp.add_apply, hd,
      Nat.factorization_gcd (by omega) hqk, Finsupp.inf_apply, Nat.factorization_pow,
      Finsupp.smul_apply, smul_eq_mul]
    by_cases hp : p ∈ q.primeFactors
    · have hpp := Nat.prime_of_mem_primeFactors hp
      have h1 : M.factorization p < k := by
        by_contra h
        exact hgood p hp ((Nat.Prime.pow_dvd_iff_le_factorization hpp (by omega)).2 (not_lt.1 h))
      have h2 : 1 ≤ q.factorization p :=
        (Nat.Prime.dvd_iff_one_le_factorization hpp hq0).1 (Nat.dvd_of_mem_primeFactors hp)
      have h3 : M.factorization p ⊓ k * q.factorization p ≤ M.factorization p := inf_le_left
      obtain ⟨v, hv⟩ : ∃ v, q.factorization p = v + 1 := ⟨q.factorization p - 1, by omega⟩
      obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have h4 : k * q.factorization p = k' * v + k' + v + 1 := by rw [hv, hk']; ring
      omega
    · have : q.factorization p = 0 := by
        rw [← Finsupp.not_mem_support_iff, Nat.support_factorization]; exact hp
      simp [this]
  have dM : d ∣ M := hd ▸ Nat.gcd_dvd_left _ _
  have dq : d ∣ q ^ k := hd ▸ Nat.gcd_dvd_right _ _
  have dN : d ∣ N := (Nat.ModEq.dvd_iff hmod dq).2 dM
  obtain ⟨M', hM'⟩ := dM
  obtain ⟨N', hN'⟩ := dN
  have hmodq : N' ≡ M' [MOD q] := by
    have h := Nat.ModEq.of_dvd hdq hmod
    rw [hM', hN'] at h
    exact Nat.ModEq.mul_left_cancel' hd0 h
  have hcM : Nat.Coprime M' q := by
    refine Nat.coprime_of_dvd fun p hp hpM hpq => ?_
    have h1 : d * p ∣ Nat.gcd M (q ^ k) :=
      Nat.dvd_gcd (hM' ▸ mul_dvd_mul_left d hpM) ((mul_dvd_mul_left d hpq).trans hdq)
    rw [← hd] at h1
    have h2 : d * p ∣ d * 1 := by rwa [mul_one]
    exact hp.not_dvd_one (Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_ne_zero hd0) h2)
  have hcN : Nat.Coprime N' q := by
    unfold Nat.Coprime
    rw [Nat.ModEq.gcd_eq hmodq]
    exact hcM
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
  have hM1 : 1 ≤ M' := Nat.pos_of_ne_zero (by rintro rfl; rw [mul_zero] at hM'; omega)
  have hN1 : 1 ≤ N' := Nat.pos_of_ne_zero (by rintro rfl; rw [mul_zero] at hN'; omega)
  rw [hM', hN', (tildeChi_isCompletelyMultiplicative g χ t).2 d N' hd1 hN1,
    (tildeChi_isCompletelyMultiplicative g χ t).2 d M' hd1 hM1,
    tildeChi_coprime χ t N' hcN hN1, tildeChi_coprime χ t M' hcM hM1,
    (ZMod.eq_iff_modEq_nat q).2 hmodq]

/-! ### The logarithmic weight -/

/-- `n^{-s}`, equal to `0` at `n = 0`. -/
def wt (s : ℝ) (n : ℕ) : ℝ := 1 / (n : ℝ) ^ s

lemma wt_nonneg (s : ℝ) (n : ℕ) : 0 ≤ wt s n := by unfold wt; positivity

lemma wt_zero {s : ℝ} (hs : 0 < s) : wt s 0 = 0 := by
  unfold wt; rw [Nat.cast_zero, Real.zero_rpow hs.ne', div_zero]

lemma wt_anti {s : ℝ} (hs : 0 < s) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) : wt s n ≤ wt s m := by
  unfold wt
  have : (0 : ℝ) < m := by exact_mod_cast hm
  exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos this s)
    (Real.rpow_le_rpow this.le (by exact_mod_cast hmn) hs.le)

lemma wt_le_one {s : ℝ} (hs : 0 < s) (n : ℕ) : wt s n ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [wt_zero hs]; exact zero_le_one
  · refine (wt_anti hs le_rfl hn).trans_eq ?_
    simp [wt]

lemma tsum_wt_le {X : ℝ} (hX : 1 < X) :
    ∑' n, wt (1 + 1 / Real.log X) n ≤ 1 + Real.log X := by
  have hL : 0 < Real.log X := Real.log_pos hX
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 1 + 1 / Real.log X := ⟨_, rfl⟩
  rw [← hs]
  have hs1 : 1 < s := by
    have : 0 < 1 / Real.log X := by positivity
    linarith
  have hs0 : 0 < s := by linarith
  refine Real.tsum_le_of_sum_range_le (fun n => wt_nonneg _ _) fun N => ?_
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.le_add_right N 2)) fun _ _ _ => wt_nonneg _ _) ?_
  rw [Finset.sum_range_succ', Finset.sum_range_succ', wt_zero hs0, add_zero]
  have h1 : AntitoneOn (fun x : ℝ => x ^ (-s)) (Set.Icc 1 (1 + (N : ℕ))) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) hxy (by linarith)
  have h2 := h1.sum_le_integral
  have h3 : ∑ i ∈ Finset.range N, wt s (i + 1 + 1) =
      ∑ i ∈ Finset.range N, (1 + ((i + 1 : ℕ) : ℝ)) ^ (-s) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [wt, Real.rpow_neg (by positivity), one_div]
    congr 2
    push_cast; ring
  have h4 : ∫ x in (1 : ℝ)..(1 + (N : ℕ)), x ^ (-s) ≤ Real.log X := by
    have h0 : (0 : ℝ) ∉ Set.uIcc (1 : ℝ) (1 + (N : ℕ)) := by
      rw [Set.uIcc_of_le (by have : (0 : ℝ) ≤ (N : ℕ) := Nat.cast_nonneg _; linarith)]
      intro h
      linarith [h.1]
    rw [integral_rpow (Or.inr ⟨by intro h; linarith, h0⟩)]
    have e : -s + 1 = -(1 / Real.log X) := by rw [hs]; ring
    rw [e, Real.one_rpow, div_le_iff_of_neg (by
      have : 0 < 1 / Real.log X := by positivity
      linarith)]
    have h5 : 0 ≤ (1 + ((N : ℕ) : ℝ)) ^ (-(1 / Real.log X)) := by positivity
    have h6 : Real.log X * -(1 / Real.log X) = -1 := by field_simp
    linarith
  have h7 : wt s (0 + 1) = 1 := by simp [wt]
  rw [h3, h7]
  linarith

lemma tsum_class_le {X : ℝ} {r a : ℕ} (hX : 1 < X) (ha1 : 1 ≤ a) (har : a ≤ r)
    (hrL : (r : ℝ) + 1 ≤ Real.log X) :
    ∑' n, (if n % r = a % r then wt (1 + 1 / Real.log X) n else 0) ≤ 2 * Real.log X / r := by
  have hL : 0 < Real.log X := Real.log_pos hX
  have htsum := tsum_wt_le hX
  have hsum : Summable (wt (1 + 1 / Real.log X)) := summable_logWeight hX
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 1 + 1 / Real.log X := ⟨_, rfl⟩
  rw [← hs] at htsum hsum ⊢
  have hs1 : 1 ≤ s := by
    have : 0 < 1 / Real.log X := by positivity
    linarith
  have hs0 : 0 < s := by linarith
  have hr : 1 ≤ r := ha1.trans har
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  refine Real.tsum_le_of_sum_range_le (fun n => by
    split_ifs
    exacts [wt_nonneg _ _, le_rfl]) fun N => ?_
  have h1 : ∑ n ∈ Finset.range N, (if n % r = a % r then wt s n else 0) ≤
      ∑ j ∈ Finset.range N, wt s (a + j * r) := by
    rw [← Finset.sum_filter]
    have hsub : (Finset.range N).filter (fun n => n % r = a % r) ⊆
        insert 0 ((Finset.range N).image fun j => a + j * r) := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_range] at hn
      rw [Finset.mem_insert, Finset.mem_image]
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · exact Or.inl h0
      right
      have han : a ≤ n := by
        rcases har.lt_or_eq with h | h
        · rw [Nat.mod_eq_of_lt h] at hn
          exact hn.2 ▸ Nat.mod_le _ _
        · rw [h, Nat.mod_self] at hn
          rw [h]
          exact Nat.le_of_dvd h0 (Nat.dvd_of_mod_eq_zero hn.2)
      have hdvd : r ∣ n - a := (Nat.modEq_iff_dvd' han).1 hn.2.symm
      refine ⟨(n - a) / r, Finset.mem_range.2 ?_, ?_⟩
      · exact lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
      · rw [Nat.div_mul_cancel hdvd]; omega
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => wt_nonneg _ _).trans ?_
    rw [Finset.sum_insert_zero (wt_zero hs0)]
    exact Finset.sum_image_le_of_nonneg fun _ _ => wt_nonneg _ _
  have h2 : ∑ j ∈ Finset.range N, wt s (a + j * r) ≤ 1 + (1 + Real.log X) / r := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.le_add_right N 1)) fun _ _ _ => wt_nonneg _ _) ?_
    rw [Finset.sum_range_succ', zero_mul, add_zero]
    have h3 : ∀ j ∈ Finset.range N, wt s (a + (j + 1) * r) ≤ wt s (j + 1) / r := by
      intro j _
      have hjr : 1 ≤ (j + 1) * r := Nat.mul_pos (Nat.succ_pos _) hr
      refine (wt_anti hs0 hjr (Nat.le_add_left _ _)).trans ?_
      unfold wt
      rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), div_div]
      have hj0 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
      refine one_div_le_one_div_of_le (mul_pos (Real.rpow_pos_of_pos hj0 s) hr0) ?_
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hj0.le s)
      conv_lhs => rw [← Real.rpow_one (r : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hr) hs1
    have h4 : ∑ j ∈ Finset.range N, wt s (j + 1) ≤ 1 + Real.log X := by
      have h5 := sum_le_tsum (Finset.range (N + 1)) (fun n _ => wt_nonneg s n) hsum
      rw [Finset.sum_range_succ', wt_zero hs0, add_zero] at h5
      exact h5.trans htsum
    have h6 := Finset.sum_le_sum h3
    rw [← Finset.sum_div] at h6
    have h7 := h6.trans (div_le_div_of_nonneg_right h4 hr0.le)
    linarith [wt_le_one hs0 a]
  refine (h1.trans h2).trans ?_
  rw [le_div_iff₀ hr0, add_mul, div_mul_cancel₀ _ hr0.ne']
  linarith

/-! ### The shift `n ↦ n - m` -/

lemma sum_residue_le {s : ℝ} (hs : 0 < s) (r c : ℕ) (hr : 1 ≤ r) :
    ∑ u ∈ Finset.range (2 * r), (if u % r = c then wt s u else 0) ≤ 2 := by
  rw [← Finset.sum_filter]
  have hsub : (Finset.range (2 * r)).filter (fun u => u % r = c) ⊆ {c, c + r} := by
    intro u hu
    rw [Finset.mem_filter, Finset.mem_range] at hu
    rw [Finset.mem_insert, Finset.mem_singleton]
    have h1 := Nat.mod_add_div u r
    rw [hu.2] at h1
    have h2 : u / r < 2 := by
      rw [Nat.div_lt_iff_lt_mul hr]; omega
    rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h | h
    · left
      have h3 : u / r = 0 := Nat.lt_one_iff.1 h
      rw [h3, mul_zero] at h1; omega
    · right
      rw [h, mul_one] at h1; omega
  have hc : ((Finset.range (2 * r)).filter (fun u => u % r = c)).card ≤ 2 :=
    (Finset.card_le_card hsub).trans (Finset.card_le_two)
  refine (Finset.sum_le_card_nsmul _ _ 1 fun u _ => wt_le_one hs u).trans ?_
  rw [nsmul_eq_mul, mul_one]
  exact_mod_cast hc

lemma shift_bound {h : ℕ → ℂ} (hh : ∀ n : ℕ, 1 ≤ n → ‖h n‖ ≤ 1) {s : ℝ} (hs : 0 < s)
    (hsum : Summable (wt s)) {r a m : ℕ} (hr : 1 ≤ r) (hm1 : 1 ≤ m) (hm : m ≤ 2 * r) :
    ‖(∑' u : ℕ, if u % r = (a + m) % r then h u * (wt s u : ℂ) else 0) -
      ∑' n : ℕ, if n % r = a % r then h (n + m) * (wt s n : ℂ) else 0‖ ≤ 8 := by
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℂ,
      F = fun u => if u % r = (a + m) % r then h u * (wt s u : ℂ) else 0 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℂ,
      G = fun n => if n % r = a % r then h (n + m) * (wt s n : ℂ) else 0 := ⟨_, rfl⟩
  rw [← hF, ← hG]
  have hnorm : ∀ (u : ℕ) (x : ℝ), 0 ≤ x → 1 ≤ u → ‖h u * (x : ℂ)‖ ≤ x := by
    intro u x hx hu
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx]
    exact mul_le_of_le_one_left hx (hh u hu)
  have hFle : ∀ u, ‖F u‖ ≤ (if u % r = (a + m) % r then wt s u else 0) := by
    intro u
    rw [hF]
    dsimp only
    split_ifs
    · rcases Nat.eq_zero_or_pos u with rfl | hu
      · simp [wt_zero hs]
      · exact hnorm u _ (wt_nonneg _ _) hu
    · simp
  have hFsum : Summable F := by
    refine Summable.of_norm_bounded _ hsum fun u => (hFle u).trans ?_
    split_ifs
    exacts [le_rfl, wt_nonneg _ _]
  have hGsum : Summable G := by
    refine Summable.of_norm_bounded _ hsum fun n => ?_
    rw [hG]
    dsimp only
    split_ifs
    · exact hnorm _ _ (wt_nonneg _ _) (by omega)
    · rw [norm_zero]; exact wt_nonneg _ _
  have hFs : Summable (fun n => F (n + m)) := (summable_nat_add_iff m).2 hFsum
  have hsplit : (∑' u, F u) - ∑' n, G n =
      (∑ u ∈ Finset.range m, F u) + ∑' n, (F (n + m) - G n) := by
    rw [← sum_add_tsum_nat_add m hFsum, tsum_sub hFs hGsum]
    ring
  have hfin : ‖∑ u ∈ Finset.range m, F u‖ ≤ 2 := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun u _ => hFle u).trans ?_)
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm) fun u _ _ => ?_).trans
      (sum_residue_le hs r _ hr)
    split_ifs
    exacts [wt_nonneg _ _, le_rfl]
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ, c = fun n => if n % r = a % r then 1 else 0 := ⟨_, rfl⟩
  have hc0 : ∀ n, 0 ≤ c n := fun n => by rw [hc]; dsimp only; split_ifs <;> norm_num
  have hc1 : ∀ n, c n ≤ 1 := fun n => by rw [hc]; dsimp only; split_ifs <;> norm_num
  have hcper : ∀ n, c (2 * r + n) = c n := fun n => by
    rw [hc]; dsimp only
    rw [mul_comm, Nat.mul_add_mod]
  obtain ⟨e, he⟩ : ∃ e : ℕ → ℝ,
      e = fun n => c n * (wt s n - wt s (2 * r + n)) + (if n = 0 then 2 else 0) := ⟨_, rfl⟩
  have hle : ∀ n, ‖F (n + m) - G n‖ ≤ e n := by
    intro n
    have hmod : (n + m) % r = (a + m) % r ↔ n % r = a % r :=
      ⟨fun h' => Nat.ModEq.add_right_cancel' m h', fun h' => Nat.ModEq.add_right m h'⟩
    have hF' : F (n + m) - G n =
        if n % r = a % r then h (n + m) * ((wt s (n + m) - wt s n : ℝ) : ℂ) else 0 := by
      rw [hF, hG]
      dsimp only
      simp only [hmod]
      split_ifs
      · push_cast; ring
      · simp
    have h2r : wt s (2 * r + n) ≤ 1 := wt_le_one hs _
    rw [hF', he, hc]
    dsimp only
    split_ifs with h1 h0 h0
    · subst h0
      refine le_trans (b := 1) ?_ ?_
      · rw [norm_mul, Complex.norm_real, wt_zero hs, sub_zero, Real.norm_of_nonneg (wt_nonneg _ _)]
        exact mul_le_one₀ (hh _ (by omega)) (wt_nonneg _ _) (wt_le_one hs _)
      · rw [wt_zero hs]; linarith
    · have hn : 1 ≤ n := Nat.pos_of_ne_zero h0
      have h3 : wt s (n + m) ≤ wt s n := wt_anti hs hn (Nat.le_add_right _ _)
      have h4 : wt s (2 * r + n) ≤ wt s (n + m) := wt_anti hs (by omega) (by omega)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      refine le_trans (mul_le_of_le_one_left (by linarith) (hh _ (by omega))) ?_
      linarith
    · rw [norm_zero]; linarith
    · simp
  have htail : ∀ N, ∑ n ∈ Finset.range N, e n ≤ 4 := by
    intro N
    rw [he]
    rw [Finset.sum_add_distrib]
    have h1 : ∑ n ∈ Finset.range N, c n * (wt s n - wt s (2 * r + n)) ≤ 2 := by
      have h2 : ∑ n ∈ Finset.range N, c n * wt s n ≤
          ∑ n ∈ Finset.range (2 * r + N), c n * wt s n :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_add_left _ _))
          fun n _ _ => mul_nonneg (hc0 n) (wt_nonneg _ _)
      rw [Finset.sum_range_add] at h2
      simp only [hcper] at h2
      have h3 : ∑ n ∈ Finset.range (2 * r), c n * wt s n ≤ 2 := by
        refine le_trans (le_of_eq ?_) (sum_residue_le hs r (a % r) hr)
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [hc]; dsimp only; split_ifs <;> simp
      simp only [mul_sub]
      rw [Finset.sum_sub_distrib]
      linarith
    have h4 : ∑ n ∈ Finset.range N, (if n = 0 then (2 : ℝ) else 0) ≤ 2 := by
      rw [Finset.sum_ite_eq']
      split_ifs <;> norm_num
    linarith
  have he0 : ∀ n, 0 ≤ e n := fun n => (norm_nonneg _).trans (hle n)
  have hesum : Summable e := summable_of_sum_range_le he0 htail
  have hinf : ‖∑' n, (F (n + m) - G n)‖ ≤ 4 :=
    (tsum_of_norm_bounded hesum.hasSum hle).trans (Real.tsum_le_of_sum_range_le he0 htail)
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  linarith

/-! ### Cauchy–Schwarz -/

lemma tsum_cauchy_schwarz {u v : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) (hv : ∀ n, 0 ≤ v n)
    (hsu : Summable u) (hsuv : Summable (fun n => u n * v n ^ 2)) :
    (∑' n, u n * v n) ^ 2 ≤ (∑' n, u n) * ∑' n, u n * v n ^ 2 := by
  have hA : 0 ≤ ∑' n, u n := tsum_nonneg hu
  have hB : 0 ≤ ∑' n, u n * v n ^ 2 := tsum_nonneg fun n => mul_nonneg (hu n) (sq_nonneg _)
  have key : ∑' n, u n * v n ≤ Real.sqrt ((∑' n, u n) * ∑' n, u n * v n ^ 2) := by
    refine Real.tsum_le_of_sum_range_le (fun n => mul_nonneg (hu n) (hv n)) fun N => ?_
    refine Real.le_sqrt_of_sq_le ?_
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) (fun n => Real.sqrt (u n))
      (fun n => Real.sqrt (u n) * v n)
    have e1 : ∀ n ∈ Finset.range N, Real.sqrt (u n) * (Real.sqrt (u n) * v n) = u n * v n :=
      fun n _ => by rw [← mul_assoc, Real.mul_self_sqrt (hu n)]
    have e2 : ∀ n ∈ Finset.range N, Real.sqrt (u n) ^ 2 = u n :=
      fun n _ => Real.sq_sqrt (hu n)
    have e3 : ∀ n ∈ Finset.range N, (Real.sqrt (u n) * v n) ^ 2 = u n * v n ^ 2 :=
      fun n _ => by rw [mul_pow, Real.sq_sqrt (hu n)]
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_congr rfl e3] at h
    exact h.trans (mul_le_mul (sum_le_tsum _ (fun n _ => hu n) hsu)
      (sum_le_tsum _ (fun n _ => mul_nonneg (hu n) (sq_nonneg _)) hsuv)
      (Finset.sum_nonneg fun n _ => mul_nonneg (hu n) (sq_nonneg _)) hA)
  have h0 : 0 ≤ ∑' n, u n * v n := tsum_nonneg fun n => mul_nonneg (hu n) (hv n)
  have h := pow_le_pow_left₀ h0 key 2
  rwa [Real.sq_sqrt (mul_nonneg hA hB)] at h

end GoodClasses

end ErdosDiscrepancy.Impl.BorweinChoiCoons
