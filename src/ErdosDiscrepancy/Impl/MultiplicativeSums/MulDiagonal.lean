import Mathlib
import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Impl.BorweinChoiCoons.Basic
import ErdosDiscrepancy.Impl.BorweinChoiCoons.Diagonal.Cancellation
import ErdosDiscrepancy.Impl.BorweinChoiCoons.Diagonal.Reduction
import ErdosDiscrepancy.Impl.MultiplicativeSums.Basic

/-!
# Diagonal contradiction for multiplicative `χ̃` with optional sign weight `ε` (`M05`)

For a fixed primitive Dirichlet character `χ` mod `q ≥ 2`, multiplicative `w = mulTildeChi f χ`,
and any unimodular weight `ε : ℕ → ℂ` (taken to be `1` in Step 2 and `chi2` in Step 3), we
derive a contradiction from the good-class second moment bound `(4.6)` / `(5.2)` by:
1. Choosing `N = ⌈12 q (K' + 1)⌉ + 1`, `H = 4 q^N`, and `k` large enough that `k ≥ N + 1` and
   `8 H^3 q ≤ 2^k` (so all bad classes contribute at most `1` to the `q^k`-averaged second moment);
2. Applying Granville's perfect cancellation (`granville_cancellation`) to expand the full
   `q^k`-averaged second moment of `ε(m) FModMul w χ (q^k) (a + m)` into diagonal pieces;
3. Differencing `H' ↦ H' + q^i` for `i < N`, noting each short block `(L, L + q^i]` has at most
   one multiple of `q^i` (so `‖ε m‖ = 1` removes `ε` identically), and evaluating via
   `sum_diag_block_eq`.
-/

noncomputable section

open scoped BigOperators Classical
open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Impl.BorweinChoiCoons
open ErdosDiscrepancy.Impl.BorweinChoiCoons.Diagonal

namespace ErdosDiscrepancy.Impl.MultiplicativeSums

/-- The `M`-periodic truncation `∑_{d ∣ M/q} w(d) · 1_{d ∣ n} · χ(n / d)`. -/
def FModMul (w : ℕ → ℂ) {q : ℕ} (χ : DirichletCharacter ℂ q) (M n : ℕ) : ℂ :=
  ∑ d ∈ (M / q).divisors, w d * chiPart q χ d n

lemma norm_FModMul_le_one {w : ℕ → ℂ} (hw : ∀ n : ℕ, 1 ≤ n → ‖w n‖ = 1)
    {q M : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hqM : q ∣ M) (hMprimes : ∀ p : ℕ, p.Prime → p ∣ M → p ∣ q)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖FModMul w χ M n‖ ≤ 1 := by
  unfold FModMul
  by_cases hex : ∃ d ∈ (M / q).divisors, chiPart q χ d n ≠ 0
  · obtain ⟨d₀, hd₀, hne₀⟩ := hex
    have huniq : ∀ d ∈ (M / q).divisors, d ≠ d₀ → w d * chiPart q χ d n = 0 := by
      intro d hd hne
      by_cases hcz : chiPart q χ d n = 0
      · rw [hcz, mul_zero]
      · exfalso
        apply hne
        have hfac1 := factorization_eq_of_chiPart_ne_zero hqM hMprimes hd hn hcz
        have hfac2 := factorization_eq_of_chiPart_ne_zero hqM hMprimes hd₀ hn hne₀
        have hd_ne : d ≠ 0 := by
          intro h0; rw [h0] at hd
          exact (Nat.mem_divisors.mp hd).2 (zero_dvd_iff.mp (Nat.mem_divisors.mp hd).1)
        have hd₀_ne : d₀ ≠ 0 := by
          intro h0; rw [h0] at hd₀
          exact (Nat.mem_divisors.mp hd₀).2 (zero_dvd_iff.mp (Nat.mem_divisors.mp hd₀).1)
        exact Nat.eq_of_factorization_eq hd_ne hd₀_ne fun p => (hfac1 p).trans (hfac2 p).symm
    rw [Finset.sum_eq_single d₀ huniq (fun h => absurd hd₀ h)]
    have hd₀_pos : 1 ≤ d₀ := Nat.pos_of_ne_zero fun h0 => by
      rw [h0] at hd₀
      exact (Nat.mem_divisors.mp hd₀).2 (zero_dvd_iff.mp (Nat.mem_divisors.mp hd₀).1)
    rw [norm_mul, hw d₀ hd₀_pos, one_mul]
    unfold chiPart
    split_ifs
    · exact dirichletChar_norm_le_one χ _
    · rw [norm_zero]; exact zero_le_one
  · push_neg at hex
    have hzero : ∑ d ∈ (M / q).divisors, w d * chiPart q χ d n = 0 :=
      Finset.sum_eq_zero fun d hd => by rw [hex d hd, mul_zero]
    rw [hzero, norm_zero]
    exact zero_le_one

lemma FModMul_eq_mulTildeChi {f : ℕ → ℤ} {q M : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hqM : q ∣ M) (hM0 : M ≠ 0) (hMprimes : ∀ p : ℕ, p.Prime → p ∣ M → p ∣ q)
    {n : ℕ} (hn : 1 ≤ n)
    (hv : ∀ p ∈ q.primeFactors, n.factorization p ≤ (M / q).factorization p) :
    FModMul (mulTildeChi f χ) χ M n = mulTildeChi f χ n := by
  have hMq_pos : 0 < M / q := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hM0) hqM)
    (Nat.pos_of_ne_zero (NeZero.ne q))
  have hMq_ne : M / q ≠ 0 := hMq_pos.ne'
  set d₀ := Nat.gcd n (M / q) with hd₀_def
  have hd₀_dvd_n : d₀ ∣ n := Nat.gcd_dvd_left n (M / q)
  have hd₀_dvd_Mq : d₀ ∣ M / q := Nat.gcd_dvd_right n (M / q)
  have hd₀_mem : d₀ ∈ (M / q).divisors := Nat.mem_divisors.mpr ⟨hd₀_dvd_Mq, hMq_ne⟩
  have hd₀_pos : 1 ≤ d₀ := Nat.gcd_pos_of_pos_right n hMq_pos
  have hd₀_ne : d₀ ≠ 0 := by omega
  have hnd_pos : 1 ≤ n / d₀ := Nat.div_pos (Nat.le_of_dvd (by omega) hd₀_dvd_n) hd₀_pos
  have hnd_ne : n / d₀ ≠ 0 := by omega
  have hcop : Nat.Coprime (n / d₀) q := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    set p := (Nat.gcd (n / d₀) q).minFac
    have hp : p.Prime := Nat.minFac_prime hne
    have hp_dvd_nd : p ∣ n / d₀ := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
    have hp_dvd_q : p ∣ q := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
    have hp_mem : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hp_dvd_q, NeZero.ne q⟩
    have hle : n.factorization p ≤ (M / q).factorization p := hv p hp_mem
    have hfac_d₀ : d₀.factorization p = min (n.factorization p) ((M / q).factorization p) := by
      rw [hd₀_def, Nat.factorization_gcd (by omega) hMq_ne, Finsupp.inf_apply]
    rw [min_eq_left hle] at hfac_d₀
    have hmul : n = d₀ * (n / d₀) := (Nat.mul_div_cancel' hd₀_dvd_n).symm
    have hadd := congrArg (fun fn : ℕ →₀ ℕ => fn p) (Nat.factorization_mul hd₀_ne hnd_ne)
    dsimp only at hadd
    rw [← hmul, Finsupp.add_apply, hfac_d₀] at hadd
    have hp_pos : 1 ≤ (n / d₀).factorization p :=
      Nat.Prime.factorization_pos_of_dvd hp hnd_ne hp_dvd_nd
    omega
  have hcop_d₀ : Nat.Coprime d₀ (n / d₀) := by
    refine Nat.coprime_of_dvd fun p hp hpd hpnd => ?_
    have hpq : p ∣ q := hMprimes p hp (hpd.trans (hd₀_dvd_Mq.trans (Nat.div_dvd_of_dvd hqM)))
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpnd hpq)
  have hchi₀ : chiPart q χ d₀ n = χ ((n / d₀ : ℕ) : ZMod q) := if_pos hd₀_dvd_n
  have hchi₀_ne : chiPart q χ d₀ n ≠ 0 := by
    rw [hchi₀]
    have hunit : IsUnit (((n / d₀ : ℕ) : ZMod q)) := (ZMod.isUnit_iff_coprime _ _).mpr hcop
    obtain ⟨u, hu⟩ := hunit
    rw [← hu]
    intro h0
    have hn1 := DirichletCharacter.unit_norm_eq_one χ u
    rw [h0, norm_zero] at hn1
    norm_num at hn1
  unfold FModMul
  rw [Finset.sum_eq_single d₀]
  · rw [hchi₀, ← mulTildeChi_eq_chi_of_coprime f χ hnd_pos hcop,
      ← (mulTildeChi_isMultiplicative f χ).2 d₀ (n / d₀) hd₀_pos hnd_pos hcop_d₀,
      Nat.mul_div_cancel' hd₀_dvd_n]
  · intro d hd hne
    by_cases hcz : chiPart q χ d n = 0
    · rw [hcz, mul_zero]
    · exfalso
      apply hne
      have hfac1 := factorization_eq_of_chiPart_ne_zero hqM hMprimes hd hn hcz
      have hfac2 := factorization_eq_of_chiPart_ne_zero hqM hMprimes hd₀_mem hn hchi₀_ne
      have hd_ne : d ≠ 0 := fun h0 => by
        rw [h0] at hd
        exact (Nat.mem_divisors.mp hd).2 (zero_dvd_iff.mp (Nat.mem_divisors.mp hd).1)
      exact Nat.eq_of_factorization_eq hd_ne hd₀_ne fun p => (hfac1 p).trans (hfac2 p).symm
  · intro h; exact absurd hd₀_mem h

/-- Diagonal identity for `ε(m) * FModMul w χ M (a + m)` via `granville_cancellation`. -/
lemma sum_norm_sq_FModMul_eq_diag {w ε : ℕ → ℂ} (hw : ∀ n : ℕ, 1 ≤ n → ‖w n‖ = 1)
    {q M : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive)
    (hqM : q ∣ M) (hM0 : M ≠ 0) (hMprimes : ∀ p : ℕ, p.Prime → p ∣ M → p ∣ q) (L : ℕ) :
    ∑ a ∈ Finset.Icc 1 M, ‖∑ m ∈ Finset.Icc 1 L, ε m * FModMul w χ M (a + m)‖ ^ 2 =
      ∑ d ∈ (M / q).divisors, ∑ a ∈ Finset.Icc 1 M,
        ‖∑ m ∈ Finset.Icc 1 L, ε m * chiPart q χ d (a + m)‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_sum]
  simp_rw [Complex.ofReal_sum, ← mul_star_eq_norm_sq]
  have hinner_eq : ∀ a : ℕ,
      ∑ m ∈ Finset.Icc 1 L, ε m * FModMul w χ M (a + m) =
        ∑ d ∈ (M / q).divisors, w d * ∑ m ∈ Finset.Icc 1 L, ε m * chiPart q χ d (a + m) := by
    intro a
    unfold FModMul
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    refine Finset.sum_congr rfl fun m _ => by ring
  simp_rw [hinner_eq]
  have hexpand : ∀ a : ℕ,
      (∑ d ∈ (M / q).divisors, w d * ∑ m ∈ Finset.Icc 1 L, ε m * chiPart q χ d (a + m)) *
        star (∑ d ∈ (M / q).divisors, w d * ∑ m ∈ Finset.Icc 1 L, ε m * chiPart q χ d (a + m)) =
      ∑ d₁ ∈ (M / q).divisors, ∑ d₂ ∈ (M / q).divisors,
        (w d₁ * star (w d₂)) *
          ((∑ m ∈ Finset.Icc 1 L, ε m * chiPart q χ d₁ (a + m)) *
            star (∑ m ∈ Finset.Icc 1 L, ε m * chiPart q χ d₂ (a + m))) := by
    intro a
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d₂ _ => ?_
    rw [star_mul']; ring
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d₁ hd₁ => ?_
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single d₁]
  · rw [← Finset.mul_sum]
    have hd₁_pos : 1 ≤ d₁ := Nat.pos_of_ne_zero fun h0 => by
      rw [h0] at hd₁
      exact (Nat.mem_divisors.mp hd₁).2 (zero_dvd_iff.mp (Nat.mem_divisors.mp hd₁).1)
    rw [mul_star_eq_norm_sq, hw d₁ hd₁_pos]
    norm_num
  · intro d₂ hd₂ hne
    rw [← Finset.mul_sum]
    suffices hzero : ∑ a ∈ Finset.Icc 1 M,
        (∑ m ∈ Finset.Icc 1 L, ε m * chiPart q χ d₁ (a + m)) *
          star (∑ m ∈ Finset.Icc 1 L, ε m * chiPart q χ d₂ (a + m)) = 0 by
      rw [hzero, mul_zero]
    have hexp2 : ∀ a : ℕ,
        (∑ m ∈ Finset.Icc 1 L, ε m * chiPart q χ d₁ (a + m)) *
          star (∑ m ∈ Finset.Icc 1 L, ε m * chiPart q χ d₂ (a + m)) =
        ∑ m₁ ∈ Finset.Icc 1 L, ∑ m₂ ∈ Finset.Icc 1 L,
          (ε m₁ * star (ε m₂)) *
            (chiPart q χ d₁ (a + m₁) * star (chiPart q χ d₂ (a + m₂))) := fun a => by
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m₂ _ => ?_
      rw [star_mul']; ring
    simp_rw [hexp2]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun m₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun m₂ _ => ?_
    rw [← Finset.mul_sum]
    rw [granville_cancellation hprim hqM hM0 hMprimes
      (Nat.mem_divisors.mp hd₁).1 (Nat.mem_divisors.mp hd₂).1 (Ne.symm hne) m₁ m₂, mul_zero]
  · intro h; exact absurd hd₁ h

/-- In a block of length `d`, at most one `m` has `d ∣ a + m`, so a unimodular weight `ε` leaves
the norm squared of the block sum unchanged. -/
lemma norm_sq_weighted_block_eq {ε : ℕ → ℂ} (hε : ∀ m : ℕ, 1 ≤ m → ‖ε m‖ = 1)
    {q d : ℕ} (χ : DirichletCharacter ℂ q) (L a : ℕ) :
    ‖∑ m ∈ Finset.Icc (L + 1) (L + d), ε m * chiPart q χ d (a + m)‖ ^ 2 =
      ‖∑ m ∈ Finset.Icc (L + 1) (L + d), chiPart q χ d (a + m)‖ ^ 2 := by
  by_cases hex : ∃ m₀ ∈ Finset.Icc (L + 1) (L + d), d ∣ a + m₀
  · obtain ⟨m₀, hm₀, hdvd₀⟩ := hex
    have huniq : ∀ m ∈ Finset.Icc (L + 1) (L + d), m ≠ m₀ → chiPart q χ d (a + m) = 0 := by
      intro m hm hne
      unfold chiPart
      rw [if_neg]
      intro hdvd
      rw [Finset.mem_Icc] at hm hm₀
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hsub : d ∣ (a + m₀) - (a + m) := Nat.dvd_sub' hdvd₀ hdvd
        have hpos : 0 < (a + m₀) - (a + m) := by omega
        have hle := Nat.le_of_dvd hpos hsub
        omega
      · have hsub : d ∣ (a + m) - (a + m₀) := Nat.dvd_sub' hdvd hdvd₀
        have hpos : 0 < (a + m) - (a + m₀) := by omega
        have hle := Nat.le_of_dvd hpos hsub
        omega
    rw [Finset.sum_eq_single m₀ (fun m hm hne => by rw [huniq m hm hne, mul_zero])
        (fun h => absurd hm₀ h),
      Finset.sum_eq_single m₀ (fun m hm hne => huniq m hm hne) (fun h => absurd hm₀ h)]
    have hm₀1 : 1 ≤ m₀ := by have := (Finset.mem_Icc.mp hm₀).1; omega
    rw [norm_mul, hε m₀ hm₀1, one_mul]
  · push_neg at hex
    have h0 : ∀ m ∈ Finset.Icc (L + 1) (L + d), chiPart q χ d (a + m) = 0 := fun m hm => by
      unfold chiPart; rw [if_neg (hex m hm)]
    rw [Finset.sum_eq_zero (fun m hm => by rw [h0 m hm, mul_zero]),
      Finset.sum_eq_zero (fun m hm => h0 m hm)]

/-- Upper bound on the number of bad classes in `[1, q ^ k]`. -/
lemma card_bad_classes_le {q k H : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) :
    (((Finset.Icc 1 (q ^ k)).filter (fun a => ¬ GoodClass q k H a)).card : ℝ) ≤
      2 * (H : ℝ) * (q : ℝ) * ((q ^ k : ℕ) : ℝ) / (2 ^ k : ℝ) := by
  have hqk_pos : 0 < q ^ k := pow_pos (by omega) k
  -- Bad classes are covered by `⋃ p ∈ q.primeFactors, ⋃ m ∈ Icc 1 (2 * H), {a | p^k ∣ a + m}`.
  have hsub : (Finset.Icc 1 (q ^ k)).filter (fun a => ¬ GoodClass q k H a) ⊆
      q.primeFactors.biUnion fun p =>
        (Finset.Icc 1 (2 * H)).biUnion fun m =>
          (Finset.Icc 1 (q ^ k)).filter fun a => p ^ k ∣ a + m := by
    intro a ha
    rw [Finset.mem_filter] at ha
    unfold GoodClass at ha
    push_neg at ha
    obtain ⟨haI, p, hp, m, hm, hdvd⟩ := ha
    exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_biUnion.mpr ⟨m, hm,
      Finset.mem_filter.mpr ⟨haI, hdvd⟩⟩⟩
  -- For each `p ∈ q.primeFactors` and `m`, `|{a ∈ [1, q^k] | p^k ∣ a + m}| = q^k / p^k`.
  have hfiber : ∀ p ∈ q.primeFactors, ∀ m : ℕ,
      (((Finset.Icc 1 (q ^ k)).filter fun a => p ^ k ∣ a + m).card : ℝ) ≤
        ((q ^ k : ℕ) : ℝ) / (2 ^ k : ℝ) := by
    intro p hp m
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpk_dvd : p ^ k ∣ q ^ k := pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hp) k
    have hpk_pos : 0 < p ^ k := pow_pos hpp.pos k
    have hcard_eq : ((Finset.Icc 1 (q ^ k)).filter fun a => p ^ k ∣ a + m).card ≤ q ^ k / p ^ k := by
      have hinj : ∀ a ∈ (Finset.Icc 1 (q ^ k)).filter (fun a => p ^ k ∣ a + m),
          ((a + m) % (q ^ k)) / (p ^ k) ∈ Finset.range (q ^ k / p ^ k) := by
        intro a _
        rw [Finset.mem_range]
        exact (Nat.div_lt_iff_lt_mul hpk_pos).mpr
          (by rw [Nat.div_mul_cancel hpk_dvd]; exact Nat.mod_lt _ hqk_pos)
      have hcard_le := Finset.card_le_card_of_injOn (fun a => ((a + m) % (q ^ k)) / (p ^ k)) hinj
        (fun a₁ ha₁ a₂ ha₂ heq => by
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha₁ ha₂
          have hd₁ : p ^ k ∣ (a₁ + m) % (q ^ k) :=
            (Nat.dvd_mod_iff hpk_dvd).mpr ha₁.2
          have hd₂ : p ^ k ∣ (a₂ + m) % (q ^ k) :=
            (Nat.dvd_mod_iff hpk_dvd).mpr ha₂.2
          have hmod_eq : (a₁ + m) % (q ^ k) = (a₂ + m) % (q ^ k) := by
            calc (a₁ + m) % (q ^ k) = ((a₁ + m) % (q ^ k)) / (p ^ k) * (p ^ k) :=
                  (Nat.div_mul_cancel hd₁).symm
              _ = ((a₂ + m) % (q ^ k)) / (p ^ k) * (p ^ k) := by dsimp only at heq; rw [heq]
              _ = (a₂ + m) % (q ^ k) := Nat.div_mul_cancel hd₂
          have hmeq : a₁ ≡ a₂ [MOD q ^ k] := Nat.ModEq.add_right_cancel' m hmod_eq
          have hmeq1 : a₁ - 1 ≡ a₂ - 1 [MOD q ^ k] := by
            refine Nat.ModEq.add_right_cancel' 1 ?_
            rw [Nat.sub_add_cancel ha₁.1.1, Nat.sub_add_cancel ha₂.1.1]
            exact hmeq
          rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmeq1
          omega)
      simpa [Finset.card_range] using hcard_le
    have hdiv_le : ((q ^ k / p ^ k : ℕ) : ℝ) ≤ ((q ^ k : ℕ) : ℝ) / (2 ^ k : ℝ) := by
      have h1 : ((q ^ k / p ^ k : ℕ) : ℝ) = ((q ^ k : ℕ) : ℝ) / ((p ^ k : ℕ) : ℝ) := by
        rw [eq_div_iff (by exact_mod_cast hpk_pos.ne')]
        exact_mod_cast Nat.div_mul_cancel hpk_dvd
      rw [h1]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
        (by exact_mod_cast Nat.pow_le_pow_left hpp.two_le k)
    exact (by exact_mod_cast hcard_eq : _ ≤ ((q ^ k / p ^ k : ℕ) : ℝ)).trans hdiv_le
  have hcard_nat : ((Finset.Icc 1 (q ^ k)).filter (fun a => ¬ GoodClass q k H a)).card ≤
      ∑ p ∈ q.primeFactors, ∑ m ∈ Finset.Icc 1 (2 * H),
        ((Finset.Icc 1 (q ^ k)).filter fun a => p ^ k ∣ a + m).card := by
    refine (Finset.card_le_card hsub).trans ?_
    refine (Finset.card_biUnion_le).trans ?_
    exact Finset.sum_le_sum fun p _ => Finset.card_biUnion_le
  have hcard_real : (((Finset.Icc 1 (q ^ k)).filter (fun a => ¬ GoodClass q k H a)).card : ℝ) ≤
      ∑ p ∈ q.primeFactors, ∑ m ∈ Finset.Icc 1 (2 * H),
        (((Finset.Icc 1 (q ^ k)).filter fun a => p ^ k ∣ a + m).card : ℝ) := by
    exact_mod_cast hcard_nat
  refine hcard_real.trans ?_
  calc ∑ p ∈ q.primeFactors, ∑ m ∈ Finset.Icc 1 (2 * H),
        (((Finset.Icc 1 (q ^ k)).filter fun a => p ^ k ∣ a + m).card : ℝ)
      ≤ ∑ _p ∈ q.primeFactors, ∑ _m ∈ Finset.Icc 1 (2 * H),
          ((q ^ k : ℕ) : ℝ) / (2 ^ k : ℝ) :=
        Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun m _ => hfiber p hp m
    _ = (q.primeFactors.card : ℝ) * (((Finset.Icc 1 (2 * H)).card : ℝ) *
          (((q ^ k : ℕ) : ℝ) / (2 ^ k : ℝ))) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (q : ℝ) * ((2 * (H : ℝ)) * (((q ^ k : ℕ) : ℝ) / (2 ^ k : ℝ))) := by
        have hpf : (q.primeFactors.card : ℝ) ≤ (q : ℝ) := by
          have : q.primeFactors.card ≤ q := by
            refine (Finset.card_le_card (show q.primeFactors ⊆ Finset.Icc 1 q from fun p hp => ?_)).trans ?_
            · rw [Nat.mem_primeFactors] at hp
              exact Finset.mem_Icc.mpr ⟨hp.1.one_le, Nat.le_of_dvd (by omega) hp.2.1⟩
            · rw [Nat.card_Icc]; omega
          exact_mod_cast this
        have hIcc : ((Finset.Icc 1 (2 * H)).card : ℝ) = 2 * (H : ℝ) := by
          rw [Nat.card_Icc]; push_cast; ring
        rw [hIcc]
        exact mul_le_mul_of_nonneg_right hpf (by positivity)
    _ = 2 * (H : ℝ) * (q : ℝ) * ((q ^ k : ℕ) : ℝ) / (2 ^ k : ℝ) := by ring

/-- Diagonal contradiction for `mulTildeChi f χ` weighted by any unimodular `ε : ℕ → ℂ`. -/
theorem mul_contra_false {f : ℕ → ℤ} (hfpm : ∀ n : ℕ, 1 ≤ n → f n = -1 ∨ f n = 1)
    {q : ℕ} [NeZero q] (hq2 : 2 ≤ q) (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive)
    (hreal : IsRealDirichletChar χ)
    (ε : ℕ → ℂ) (hε : ∀ m : ℕ, 1 ≤ m → ‖ε m‖ = 1)
    {K' : ℝ} (hK' : 0 ≤ K') :
    ∃ H k : ℕ, 1 ≤ H ∧ 1 ≤ k ∧ (H : ℝ) ≤ ((q ^ k : ℕ) : ℝ) ∧
      ¬ ((1 / ((q ^ k : ℕ) : ℝ)) *
          ∑ a ∈ (Finset.Icc 1 (q ^ k)).filter (fun a => GoodClass q k H a),
            (1 / (H : ℝ)) * ∑ H' ∈ Finset.Icc (H + 1) (2 * H),
                ‖∑ m ∈ Finset.Icc 1 H', ε m * mulTildeChi f χ (a + m)‖ ^ 2
        ≤ K') := by
  have hq3 : 3 ≤ q := three_le_of_primitive hprim hq2
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  set N : ℕ := Nat.ceil (12 * (q : ℝ) * (K' + 1)) + 1
  set H : ℕ := 4 * q ^ N
  have hH_ge : 12 ≤ H := by
    have : 1 ≤ N := by omega
    have : 3 ≤ q ^ N := le_trans hq3 (Nat.le_self_pow (by omega) q)
    omega
  have hH1 : 1 ≤ H := by omega
  have hHR : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH1
  set k : ℕ := max (N + 1) (8 * H ^ 3 * q)
  have hk1 : 1 ≤ k := le_trans (by omega : 1 ≤ N + 1) (le_max_left _ _)
  have hkN : N + 1 ≤ k := le_max_left _ _
  have h2k_nat : 8 * H ^ 3 * q ≤ 2 ^ k :=
    (le_max_right (N + 1) (8 * H ^ 3 * q)).trans (Nat.le_of_lt Nat.lt_two_pow_self)
  have h2k : 8 * (H : ℝ) ^ 3 * (q : ℝ) ≤ (2 ^ k : ℝ) := by exact_mod_cast h2k_nat
  have hH_le_qk : (H : ℝ) ≤ ((q ^ k : ℕ) : ℝ) := by
    have h1 : H ≤ 8 * H ^ 3 * q := by
      have hH2 : 1 ≤ H ^ 2 := Nat.one_le_pow 2 H hH1
      calc H = H * 1 := (mul_one H).symm
        _ ≤ H * (8 * H ^ 2 * q) := Nat.mul_le_mul_left H (by nlinarith)
        _ = 8 * H ^ 3 * q := by ring
    have h2 : 2 ^ k ≤ q ^ k := Nat.pow_le_pow_left hq2 k
    exact_mod_cast h1.trans (h2k_nat.trans h2)
  refine ⟨H, k, hH1, hk1, hH_le_qk, fun hbound => ?_⟩
  set M : ℕ := q ^ k
  have hM0 : M ≠ 0 := pow_ne_zero k (by omega)
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM0)
  have hqM : q ∣ M := dvd_pow_self q (by omega)
  have hMprimes : ∀ p : ℕ, p.Prime → p ∣ M → p ∣ q := fun p hp h => hp.dvd_of_dvd_pow h
  have hw_norm : ∀ n : ℕ, 1 ≤ n → ‖mulTildeChi f χ n‖ = 1 := fun n hn => by
    rcases mulTildeChi_pm_one hfpm hreal hn with h1 | h1 <;> simp [h1]
  -- Step 1: On good classes, `mulTildeChi f χ (a + m) = FModMul (mulTildeChi f χ) χ M (a + m)`.
  have hgood_eq : ∀ a ∈ (Finset.Icc 1 M).filter (fun a => GoodClass q k H a),
      ∀ H' ∈ Finset.Icc (H + 1) (2 * H),
        ∑ m ∈ Finset.Icc 1 H', ε m * mulTildeChi f χ (a + m) =
          ∑ m ∈ Finset.Icc 1 H', ε m * FModMul (mulTildeChi f χ) χ M (a + m) := by
    intro a ha H' hH'
    rw [Finset.mem_filter] at ha
    rw [Finset.mem_Icc] at hH'
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_Icc] at hm
    congr 1
    symm
    refine FModMul_eq_mulTildeChi χ hqM hM0 hMprimes (by omega) fun p hp => ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hnot : ¬ p ^ k ∣ a + m := ha.2 p hp m (Finset.mem_Icc.mpr ⟨hm.1, by omega⟩)
    have hlt : (a + m).factorization p < k := by
      by_contra hge
      exact hnot ((Nat.Prime.pow_dvd_iff_le_factorization hpp (by omega)).mpr (not_lt.mp hge))
    have hMq : M / q = q ^ (k - 1) := by
      dsimp only [M]
      rw [show q ^ k = q ^ (k - 1) * q by rw [← pow_succ, Nat.sub_add_cancel hk1],
        Nat.mul_div_cancel _ (by omega : 0 < q)]
    rw [hMq, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    have hqp : 1 ≤ q.factorization p :=
      (Nat.Prime.dvd_iff_one_le_factorization hpp (by omega)).mp (Nat.dvd_of_mem_primeFactors hp)
    have : k - 1 ≤ (k - 1) * q.factorization p := Nat.le_mul_of_pos_right _ (by omega)
    omega
  -- Step 2: Reinstate bad classes at cost `≤ 1`.
  have hfull : (1 / (M : ℝ)) * ∑ a ∈ Finset.Icc 1 M,
      (1 / (H : ℝ)) * ∑ H' ∈ Finset.Icc (H + 1) (2 * H),
        ‖∑ m ∈ Finset.Icc 1 H', ε m * FModMul (mulTildeChi f χ) χ M (a + m)‖ ^ 2 ≤ K' + 1 := by
    set S_good := (Finset.Icc 1 M).filter (fun a => GoodClass q k H a)
    set S_bad := (Finset.Icc 1 M).filter (fun a => ¬ GoodClass q k H a)
    have hsplit : ∑ a ∈ Finset.Icc 1 M,
        (1 / (H : ℝ)) * ∑ H' ∈ Finset.Icc (H + 1) (2 * H),
          ‖∑ m ∈ Finset.Icc 1 H', ε m * FModMul (mulTildeChi f χ) χ M (a + m)‖ ^ 2 =
        (∑ a ∈ S_good, (1 / (H : ℝ)) * ∑ H' ∈ Finset.Icc (H + 1) (2 * H),
            ‖∑ m ∈ Finset.Icc 1 H', ε m * FModMul (mulTildeChi f χ) χ M (a + m)‖ ^ 2) +
        (∑ a ∈ S_bad, (1 / (H : ℝ)) * ∑ H' ∈ Finset.Icc (H + 1) (2 * H),
            ‖∑ m ∈ Finset.Icc 1 H', ε m * FModMul (mulTildeChi f χ) χ M (a + m)‖ ^ 2) :=
      (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 M) (fun a => GoodClass q k H a) _).symm
    rw [hsplit, mul_add]
    have hpart1 : (1 / (M : ℝ)) * ∑ a ∈ S_good, (1 / (H : ℝ)) * ∑ H' ∈ Finset.Icc (H + 1) (2 * H),
        ‖∑ m ∈ Finset.Icc 1 H', ε m * FModMul (mulTildeChi f χ) χ M (a + m)‖ ^ 2 ≤ K' := by
      refine (le_of_eq ?_).trans hbound
      congr 1
      refine Finset.sum_congr rfl fun a ha => ?_
      congr 1
      refine Finset.sum_congr rfl fun H' hH' => ?_
      rw [hgood_eq a ha H' hH']
    have hbad_term : ∀ a ∈ S_bad,
        (1 / (H : ℝ)) * ∑ H' ∈ Finset.Icc (H + 1) (2 * H),
          ‖∑ m ∈ Finset.Icc 1 H', ε m * FModMul (mulTildeChi f χ) χ M (a + m)‖ ^ 2 ≤
        4 * (H : ℝ) ^ 2 := by
      intro a _
      have hH'_le : ∀ H' ∈ Finset.Icc (H + 1) (2 * H),
          ‖∑ m ∈ Finset.Icc 1 H', ε m * FModMul (mulTildeChi f χ) χ M (a + m)‖ ^ 2 ≤
            4 * (H : ℝ) ^ 2 := by
        intro H' hH'
        have hnorm : ‖∑ m ∈ Finset.Icc 1 H', ε m * FModMul (mulTildeChi f χ) χ M (a + m)‖ ≤
            2 * (H : ℝ) := by
          refine (norm_sum_le _ _).trans ?_
          calc ∑ m ∈ Finset.Icc 1 H', ‖ε m * FModMul (mulTildeChi f χ) χ M (a + m)‖
              ≤ ∑ _m ∈ Finset.Icc 1 H', (1 : ℝ) := by
                refine Finset.sum_le_sum fun m hm => ?_
                have hm1 := (Finset.mem_Icc.mp hm).1
                rw [norm_mul, hε m hm1, one_mul]
                exact norm_FModMul_le_one hw_norm χ hqM hMprimes (by omega)
            _ = (H' : ℝ) := by
                rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
                have := (Finset.mem_Icc.mp hH').1
                exact_mod_cast (by omega : H' + 1 - 1 = H')
            _ ≤ 2 * (H : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hH').2
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        linarith
      have hcardI : ((Finset.Icc (H + 1) (2 * H)).card : ℝ) = (H : ℝ) := by
        rw [Nat.card_Icc]; exact_mod_cast (by omega : 2 * H + 1 - (H + 1) = H)
      calc (1 / (H : ℝ)) * ∑ H' ∈ Finset.Icc (H + 1) (2 * H),
            ‖∑ m ∈ Finset.Icc 1 H', ε m * FModMul (mulTildeChi f χ) χ M (a + m)‖ ^ 2
          ≤ (1 / (H : ℝ)) * ∑ _H' ∈ Finset.Icc (H + 1) (2 * H), (4 * (H : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hH'_le) (by positivity)
        _ = 4 * (H : ℝ) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul, hcardI, ← mul_assoc, one_div_mul_cancel hHR.ne',
              one_mul]
    have hpart2 : (1 / (M : ℝ)) * ∑ a ∈ S_bad, (1 / (H : ℝ)) * ∑ H' ∈ Finset.Icc (H + 1) (2 * H),
        ‖∑ m ∈ Finset.Icc 1 H', ε m * FModMul (mulTildeChi f χ) χ M (a + m)‖ ^ 2 ≤ 1 := by
      calc (1 / (M : ℝ)) * ∑ a ∈ S_bad, (1 / (H : ℝ)) * ∑ H' ∈ Finset.Icc (H + 1) (2 * H),
            ‖∑ m ∈ Finset.Icc 1 H', ε m * FModMul (mulTildeChi f χ) χ M (a + m)‖ ^ 2
          ≤ (1 / (M : ℝ)) * ∑ _a ∈ S_bad, (4 * (H : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hbad_term) (by positivity)
        _ = (1 / (M : ℝ)) * ((S_bad.card : ℝ) * (4 * (H : ℝ) ^ 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (1 / (M : ℝ)) * ((2 * (H : ℝ) * (q : ℝ) * (M : ℝ) / (2 ^ k : ℝ)) * (4 * (H : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (card_bad_classes_le hq2 hk1)
              (by positivity)) (by positivity)
        _ = 8 * (H : ℝ) ^ 3 * (q : ℝ) / (2 ^ k : ℝ) := by
            have := hMpos.ne'; field_simp; ring
        _ ≤ 1 := by rw [div_le_one (by positivity)]; exact h2k
    linarith
  -- Step 3: Diagonal identity + differencing `L ↦ L + q^i` for `i < N`.
  set K₂ : ℝ := K' + 1
  have hdiag_bound :
      ∑ i ∈ Finset.range N,
        ∑ L ∈ Finset.Icc (H + 1) (2 * H),
          ∑ a ∈ Finset.Icc 1 M, ‖∑ m ∈ Finset.Icc 1 L, ε m * chiPart q χ (q ^ i) (a + m)‖ ^ 2
        ≤ K₂ * (H : ℝ) * (M : ℝ) := by
    have h1 : ∑ L ∈ Finset.Icc (H + 1) (2 * H),
        ∑ a ∈ Finset.Icc 1 M, ‖∑ m ∈ Finset.Icc 1 L, ε m * FModMul (mulTildeChi f χ) χ M (a + m)‖ ^ 2
        ≤ K₂ * (H : ℝ) * (M : ℝ) := by
      have hcomm : (1 / (M : ℝ)) * ∑ a ∈ Finset.Icc 1 M,
          (1 / (H : ℝ)) * ∑ L ∈ Finset.Icc (H + 1) (2 * H),
            ‖∑ m ∈ Finset.Icc 1 L, ε m * FModMul (mulTildeChi f χ) χ M (a + m)‖ ^ 2 =
          (∑ L ∈ Finset.Icc (H + 1) (2 * H),
            ∑ a ∈ Finset.Icc 1 M,
              ‖∑ m ∈ Finset.Icc 1 L, ε m * FModMul (mulTildeChi f χ) χ M (a + m)‖ ^ 2) /
          ((H : ℝ) * (M : ℝ)) := by
        rw [← Finset.mul_sum, Finset.sum_comm, ← mul_assoc, one_div_mul_one_div,
          one_div_mul_eq_div, mul_comm (M : ℝ)]
      rw [hcomm, div_le_iff₀ (mul_pos hHR hMpos)] at hfull
      linarith
    have hdiag_eq : ∀ L : ℕ,
        ∑ a ∈ Finset.Icc 1 M, ‖∑ m ∈ Finset.Icc 1 L, ε m * FModMul (mulTildeChi f χ) χ M (a + m)‖ ^ 2 =
          ∑ d ∈ (M / q).divisors, ∑ a ∈ Finset.Icc 1 M,
            ‖∑ m ∈ Finset.Icc 1 L, ε m * chiPart q χ d (a + m)‖ ^ 2 :=
      fun L => sum_norm_sq_FModMul_eq_diag hw_norm hprim hqM hM0 hMprimes L
    simp_rw [hdiag_eq] at h1
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun L _ => ?_).trans h1
    have hMq0 : M / q ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hM0) hqM) (by omega)).ne'
    have himg : ∑ i ∈ Finset.range N, ∑ a ∈ Finset.Icc 1 M,
          ‖∑ m ∈ Finset.Icc 1 L, ε m * chiPart q χ (q ^ i) (a + m)‖ ^ 2 =
        ∑ d ∈ (Finset.range N).image (fun i => q ^ i), ∑ a ∈ Finset.Icc 1 M,
          ‖∑ m ∈ Finset.Icc 1 L, ε m * chiPart q χ d (a + m)‖ ^ 2 := by
      rw [Finset.sum_image]
      intro i₁ _ i₂ _ heq
      exact Nat.pow_right_injective hq2 heq
    rw [himg]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_
      (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    intro d hd
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hd
    rw [Finset.mem_range] at hi
    rw [Nat.mem_divisors]
    refine ⟨?_, hMq0⟩
    have hqM_i : q ^ (i + 1) ∣ M := Nat.pow_dvd_pow q (by omega)
    obtain ⟨c, hc⟩ := hqM_i
    refine ⟨c, ?_⟩
    rw [hc, pow_succ, mul_assoc, mul_comm q c, ← mul_assoc,
      Nat.mul_div_cancel _ (by omega : 0 < q)]
  set L_sub : Finset ℕ := Finset.Icc (H + 1) (H + H / 2)
  have hdiff_upper :
      ∑ i ∈ Finset.range N, ∑ L ∈ L_sub, ∑ a ∈ Finset.Icc 1 M,
        ‖∑ m ∈ Finset.Icc (L + 1) (L + q ^ i), ε m * chiPart q χ (q ^ i) (a + m)‖ ^ 2
        ≤ 4 * K₂ * (H : ℝ) * (M : ℝ) := by
    have hper_i : ∀ i ∈ Finset.range N,
        ∑ L ∈ L_sub, ∑ a ∈ Finset.Icc 1 M,
          ‖∑ m ∈ Finset.Icc (L + 1) (L + q ^ i), ε m * chiPart q χ (q ^ i) (a + m)‖ ^ 2 ≤
        4 * ∑ L ∈ Finset.Icc (H + 1) (2 * H), ∑ a ∈ Finset.Icc 1 M,
          ‖∑ m ∈ Finset.Icc 1 L, ε m * chiPart q χ (q ^ i) (a + m)‖ ^ 2 := by
      intro i hi
      rw [Finset.mem_range] at hi
      have hqi_half : q ^ i ≤ H / 2 := by
        have : q ^ i ≤ q ^ N := Nat.pow_le_pow_right (by omega) hi.le
        omega
      have hstep : ∀ L ∈ L_sub, ∀ a ∈ Finset.Icc 1 M,
          ‖∑ m ∈ Finset.Icc (L + 1) (L + q ^ i), ε m * chiPart q χ (q ^ i) (a + m)‖ ^ 2 ≤
            2 * ‖∑ m ∈ Finset.Icc 1 (L + q ^ i), ε m * chiPart q χ (q ^ i) (a + m)‖ ^ 2 +
            2 * ‖∑ m ∈ Finset.Icc 1 L, ε m * chiPart q χ (q ^ i) (a + m)‖ ^ 2 := by
        intro L _ a _
        have hunion : Finset.Icc 1 (L + q ^ i) = Finset.Icc 1 L ∪ Finset.Icc (L + 1) (L + q ^ i) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hdisj : Disjoint (Finset.Icc 1 L) (Finset.Icc (L + 1) (L + q ^ i)) := by
          rw [Finset.disjoint_left]; intro m h1 h2; rw [Finset.mem_Icc] at h1 h2; omega
        have hsum_eq := Finset.sum_union hdisj (f := fun m => ε m * chiPart q χ (q ^ i) (a + m))
        rw [← hunion] at hsum_eq
        have hdiff : ∑ m ∈ Finset.Icc (L + 1) (L + q ^ i), ε m * chiPart q χ (q ^ i) (a + m) =
            (∑ m ∈ Finset.Icc 1 (L + q ^ i), ε m * chiPart q χ (q ^ i) (a + m)) -
            (∑ m ∈ Finset.Icc 1 L, ε m * chiPart q χ (q ^ i) (a + m)) :=
          eq_sub_of_add_eq' hsum_eq.symm
        rw [hdiff]
        exact norm_sq_sub_le _ _
      have h1 : ∑ L ∈ L_sub, ∑ a ∈ Finset.Icc 1 M,
            ‖∑ m ∈ Finset.Icc (L + 1) (L + q ^ i), ε m * chiPart q χ (q ^ i) (a + m)‖ ^ 2 ≤
          2 * (∑ L ∈ L_sub, ∑ a ∈ Finset.Icc 1 M,
                ‖∑ m ∈ Finset.Icc 1 (L + q ^ i), ε m * chiPart q χ (q ^ i) (a + m)‖ ^ 2) +
          2 * (∑ L ∈ L_sub, ∑ a ∈ Finset.Icc 1 M,
                ‖∑ m ∈ Finset.Icc 1 L, ε m * chiPart q χ (q ^ i) (a + m)‖ ^ 2) := by
        calc ∑ L ∈ L_sub, ∑ a ∈ Finset.Icc 1 M,
              ‖∑ m ∈ Finset.Icc (L + 1) (L + q ^ i), ε m * chiPart q χ (q ^ i) (a + m)‖ ^ 2
            ≤ ∑ L ∈ L_sub, ∑ a ∈ Finset.Icc 1 M,
                (2 * ‖∑ m ∈ Finset.Icc 1 (L + q ^ i), ε m * chiPart q χ (q ^ i) (a + m)‖ ^ 2 +
                 2 * ‖∑ m ∈ Finset.Icc 1 L, ε m * chiPart q χ (q ^ i) (a + m)‖ ^ 2) :=
              Finset.sum_le_sum fun L hL => Finset.sum_le_sum fun a ha => hstep L hL a ha
          _ = _ := by simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have hsub1 : ∑ L ∈ L_sub, ∑ a ∈ Finset.Icc 1 M,
            ‖∑ m ∈ Finset.Icc 1 (L + q ^ i), ε m * chiPart q χ (q ^ i) (a + m)‖ ^ 2 ≤
          ∑ L' ∈ Finset.Icc (H + 1) (2 * H), ∑ a ∈ Finset.Icc 1 M,
            ‖∑ m ∈ Finset.Icc 1 L', ε m * chiPart q χ (q ^ i) (a + m)‖ ^ 2 := by
        have himg : ∑ L ∈ L_sub, ∑ a ∈ Finset.Icc 1 M,
              ‖∑ m ∈ Finset.Icc 1 (L + q ^ i), ε m * chiPart q χ (q ^ i) (a + m)‖ ^ 2 =
            ∑ L' ∈ L_sub.image (fun L => L + q ^ i), ∑ a ∈ Finset.Icc 1 M,
              ‖∑ m ∈ Finset.Icc 1 L', ε m * chiPart q χ (q ^ i) (a + m)‖ ^ 2 := by
          rw [Finset.sum_image]; intro x _ y _ hxy; omega
        rw [himg]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_
          (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        intro L' hL'
        obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hL'
        rw [Finset.mem_Icc] at hL ⊢
        omega
      have hsub2 : ∑ L ∈ L_sub, ∑ a ∈ Finset.Icc 1 M,
            ‖∑ m ∈ Finset.Icc 1 L, ε m * chiPart q χ (q ^ i) (a + m)‖ ^ 2 ≤
          ∑ L' ∈ Finset.Icc (H + 1) (2 * H), ∑ a ∈ Finset.Icc 1 M,
            ‖∑ m ∈ Finset.Icc 1 L', ε m * chiPart q χ (q ^ i) (a + m)‖ ^ 2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_
          (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        intro L hL; rw [Finset.mem_Icc] at hL ⊢; omega
      linarith
    calc ∑ i ∈ Finset.range N, ∑ L ∈ L_sub, ∑ a ∈ Finset.Icc 1 M,
          ‖∑ m ∈ Finset.Icc (L + 1) (L + q ^ i), ε m * chiPart q χ (q ^ i) (a + m)‖ ^ 2
        ≤ ∑ i ∈ Finset.range N, 4 * ∑ L ∈ Finset.Icc (H + 1) (2 * H), ∑ a ∈ Finset.Icc 1 M,
            ‖∑ m ∈ Finset.Icc 1 L, ε m * chiPart q χ (q ^ i) (a + m)‖ ^ 2 := Finset.sum_le_sum hper_i
      _ = 4 * ∑ i ∈ Finset.range N, ∑ L ∈ Finset.Icc (H + 1) (2 * H), ∑ a ∈ Finset.Icc 1 M,
            ‖∑ m ∈ Finset.Icc 1 L, ε m * chiPart q χ (q ^ i) (a + m)‖ ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ 4 * (K₂ * (H : ℝ) * (M : ℝ)) := mul_le_mul_of_nonneg_left hdiag_bound (by norm_num)
      _ = 4 * K₂ * (H : ℝ) * (M : ℝ) := by ring
  -- Step 4: Evaluate LHS via `norm_sq_weighted_block_eq` and `sum_diag_block_eq`.
  have hdiff_lower :
      (N : ℝ) * ((H : ℝ) / 3) * ((M : ℝ) / (q : ℝ)) ≤
        ∑ i ∈ Finset.range N, ∑ L ∈ L_sub, ∑ a ∈ Finset.Icc 1 M,
          ‖∑ m ∈ Finset.Icc (L + 1) (L + q ^ i), ε m * chiPart q χ (q ^ i) (a + m)‖ ^ 2 := by
    have heq : ∀ i ∈ Finset.range N, ∀ L ∈ L_sub,
        ∑ a ∈ Finset.Icc 1 M,
          ‖∑ m ∈ Finset.Icc (L + 1) (L + q ^ i), ε m * chiPart q χ (q ^ i) (a + m)‖ ^ 2 =
        ((M / q : ℕ) : ℝ) * (Nat.totient q : ℝ) := by
      intro i hi L _
      rw [Finset.mem_range] at hi
      simp_rw [norm_sq_weighted_block_eq hε χ L]
      exact sum_diag_block_eq χ (Nat.pow_dvd_pow q (by omega)) L
    have hsum_eq : ∑ i ∈ Finset.range N, ∑ L ∈ L_sub, ∑ a ∈ Finset.Icc 1 M,
          ‖∑ m ∈ Finset.Icc (L + 1) (L + q ^ i), ε m * chiPart q χ (q ^ i) (a + m)‖ ^ 2 =
        (N : ℝ) * (L_sub.card : ℝ) * (((M / q : ℕ) : ℝ) * (Nat.totient q : ℝ)) := by
      rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun L hL => heq i hi L hL]
      simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    rw [hsum_eq]
    have hLsub : (H : ℝ) / 3 ≤ (L_sub.card : ℝ) := by
      have hc : L_sub.card = H / 2 := by rw [Nat.card_Icc]; omega
      rw [hc]
      have hnat : H ≤ 3 * (H / 2) := by omega
      have hR : (H : ℝ) ≤ 3 * ((H / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hMq_eq : ((M / q : ℕ) : ℝ) = (M : ℝ) / (q : ℝ) := by
      rw [eq_div_iff hqR.ne']
      exact_mod_cast Nat.div_mul_cancel hqM
    have hphi : (1 : ℝ) ≤ (Nat.totient q : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < q)
    have hMq_phi : (M : ℝ) / (q : ℝ) ≤ ((M / q : ℕ) : ℝ) * (Nat.totient q : ℝ) := by
      rw [hMq_eq]
      nlinarith [div_nonneg hMpos.le hqR.le]
    have h1 : (N : ℝ) * ((H : ℝ) / 3) ≤ (N : ℝ) * (L_sub.card : ℝ) :=
      mul_le_mul_of_nonneg_left hLsub (Nat.cast_nonneg N)
    exact mul_le_mul h1 hMq_phi (div_nonneg hMpos.le hqR.le)
      (mul_nonneg (Nat.cast_nonneg N) (Nat.cast_nonneg _))
  have hineq : (N : ℝ) * ((H : ℝ) / 3) * ((M : ℝ) / (q : ℝ)) ≤ 4 * K₂ * (H : ℝ) * (M : ℝ) :=
    hdiff_lower.trans hdiff_upper
  have hN_le : (N : ℝ) ≤ 12 * (q : ℝ) * K₂ := by
    have hHM : 0 < (H : ℝ) * (M : ℝ) := mul_pos hHR hMpos
    have h1 : ((N : ℝ) / (3 * (q : ℝ))) * ((H : ℝ) * (M : ℝ)) ≤
        (4 * K₂) * ((H : ℝ) * (M : ℝ)) := by
      have : ((N : ℝ) / (3 * (q : ℝ))) * ((H : ℝ) * (M : ℝ)) =
          (N : ℝ) * ((H : ℝ) / 3) * ((M : ℝ) / (q : ℝ)) := by field_simp; ring
      rw [this]; linarith
    have h2 : (N : ℝ) / (3 * (q : ℝ)) ≤ 4 * K₂ := le_of_mul_le_mul_right h1 hHM
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 3 * (q : ℝ))] at h2
    linarith
  have hN_gt : 12 * (q : ℝ) * K₂ < (N : ℝ) := by
    have hceil : 12 * (q : ℝ) * K₂ ≤ (Nat.ceil (12 * (q : ℝ) * K₂) : ℝ) := Nat.le_ceil _
    have hNcast : (N : ℝ) = (Nat.ceil (12 * (q : ℝ) * K₂) : ℝ) + 1 := by
      dsimp only [N, K₂]; push_cast; rfl
    linarith
  linarith

end ErdosDiscrepancy.Impl.MultiplicativeSums
