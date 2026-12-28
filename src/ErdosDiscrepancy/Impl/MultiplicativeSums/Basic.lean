import Mathlib
import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Impl.BorweinChoiCoons.Basic
import ErdosDiscrepancy.Impl.BorweinChoiCoons.Equidistribution.Lemmas

/-!
# Section 5 Basic Vocabulary: Multiplicative Factorisation and `χ₂`

Definitions and elementary properties for Section 5 (`\ref{sumsec}`) of
Terence Tao, *The Erdős discrepancy problem* (`arXiv:1509.05363v6`):
- `IsRealDirichletChar`,
- `ofPrimePowers`, `mulTildeChi`, `mulHFac`,
- `chi2` (`+1` on odd, `-1` on even),
- deterministic weighted second-moment bound `Wsum_le_of_bounded_sums`.
-/

noncomputable section

open scoped BigOperators Classical
open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Impl.BorweinChoiCoons

namespace ErdosDiscrepancy.Impl.MultiplicativeSums

/-- A Dirichlet character `χ` mod `q` is real-valued if it takes values in `{-1, +1}` on units. -/
def IsRealDirichletChar {q : ℕ} (χ : DirichletCharacter ℂ q) : Prop :=
  ∀ a : ZMod q, IsUnit a → χ a = 1 ∨ χ a = -1

theorem IsRealDirichletChar.conj_eq {q : ℕ} {χ : DirichletCharacter ℂ q}
    (hreal : IsRealDirichletChar χ) (a : ZMod q) :
    starRingEnd ℂ (χ a) = χ a := by
  by_cases ha : IsUnit a
  · rcases hreal a ha with h | h <;> simp [h]
  · simp [MulChar.map_nonunit χ ha]

theorem IsRealDirichletChar.im_eq_zero {q : ℕ} {χ : DirichletCharacter ℂ q}
    (hreal : IsRealDirichletChar χ) (a : ZMod q) :
    (χ a).im = 0 := by
  by_cases ha : IsUnit a
  · rcases hreal a ha with h | h <;> simp [h]
  · simp [MulChar.map_nonunit χ ha]

theorem IsRealDirichletChar.ofReal_re {q : ℕ} {χ : DirichletCharacter ℂ q}
    (hreal : IsRealDirichletChar χ) (a : ZMod q) :
    ((χ a).re : ℂ) = χ a := by
  apply Complex.ext
  · simp
  · simp [hreal.im_eq_zero a]

/-- Multiplicative function determined by its values `v p e` on prime powers `p ^ e` (`e ≥ 1`). -/
def ofPrimePowers (v : ℕ → ℕ → ℂ) (n : ℕ) : ℂ :=
  n.factorization.prod fun p e => v p e

theorem ofPrimePowers_one (v : ℕ → ℕ → ℂ) : ofPrimePowers v 1 = 1 := by
  simp [ofPrimePowers]

theorem ofPrimePowers_mul_coprime (v : ℕ → ℕ → ℂ) {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hcop : Nat.Coprime m n) :
    ofPrimePowers v (m * n) = ofPrimePowers v m * ofPrimePowers v n := by
  have hm0 : m ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  unfold ofPrimePowers
  rw [Nat.factorization_mul hm0 hn0]
  have hdisj : Disjoint m.factorization.support n.factorization.support := by
    rw [Nat.support_factorization, Nat.support_factorization]
    exact hcop.disjoint_primeFactors
  rw [Finsupp.prod, Finsupp.prod, Finsupp.prod, Finsupp.support_add_eq hdisj,
    Finset.prod_union hdisj]
  congr 1
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hp0 : n.factorization p = 0 := Finsupp.not_mem_support_iff.mp
      (Finset.disjoint_left.mp hdisj hp)
    simp [hp0]
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hp0 : m.factorization p = 0 := Finsupp.not_mem_support_iff.mp
      (Finset.disjoint_right.mp hdisj hp)
    simp [hp0]

theorem ofPrimePowers_isMultiplicative (v : ℕ → ℕ → ℂ) :
    IsMultiplicative (ofPrimePowers v) :=
  ⟨ofPrimePowers_one v, fun _ _ hm hn hcop => ofPrimePowers_mul_coprime v hm hn hcop⟩

theorem ofPrimePowers_prime_pow (v : ℕ → ℕ → ℂ) {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    ofPrimePowers v (p ^ e) = v p e := by
  unfold ofPrimePowers
  rw [Nat.Prime.factorization_pow hp]
  have he0 : e ≠ 0 := by omega
  rw [Finsupp.prod, Finsupp.support_single_ne_zero _ he0, Finset.prod_singleton,
    Finsupp.single_eq_same]

theorem ofPrimePowers_prime (v : ℕ → ℕ → ℂ) {p : ℕ} (hp : p.Prime) :
    ofPrimePowers v p = v p 1 := by
  simpa using ofPrimePowers_prime_pow v hp le_rfl

/-- Two multiplicative functions agreeing on all prime powers `p ^ e` (`e ≥ 1`) agree on all
positive integers. -/
theorem mul_ext {a b : ℕ → ℂ} (ha : IsMultiplicative a) (hb : IsMultiplicative b)
    (h : ∀ p : ℕ, p.Prime → ∀ e : ℕ, 1 ≤ e → a (p ^ e) = b (p ^ e)) :
    ∀ n : ℕ, 1 ≤ n → a n = b n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases h1 : n = 1
    · rw [h1, ha.1, hb.1]
    have hp : n.minFac.Prime := Nat.minFac_prime h1
    set p := n.minFac
    set e := n.factorization p
    have he1 : 1 ≤ e := by
      have hdvd : p ∣ n := Nat.minFac_dvd n
      have hne : n ≠ 0 := by omega
      exact Nat.one_le_iff_ne_zero.mpr
        (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸
          Nat.mem_primeFactors.mpr ⟨hp, hdvd, hne⟩))
    have hpe_dvd : p ^ e ∣ n := Nat.ordProj_dvd n p
    set m := n / p ^ e
    have hmul : p ^ e * m = n := Nat.mul_div_cancel' hpe_dvd
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun hm0 => by
      rw [hm0, mul_zero] at hmul
      omega
    have hcop : Nat.Coprime (p ^ e) m := by
      refine Nat.Coprime.pow_left e ?_
      exact (hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_ordCompl hp (by omega))
    have hpe1 : 1 ≤ p ^ e := Nat.one_le_pow e p hp.pos
    have hlt : m < n := by
      have hpe2 : 2 ≤ p ^ e := by
        calc 2 ≤ p := hp.two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he1
      nlinarith
    rw [← hmul, ha.2 _ _ hpe1 hm1 hcop, hb.2 _ _ hpe1 hm1 hcop, h p hp e he1, ih m hlt hm1]

/-- The modified character `χ̃` in the multiplicative factorisation `f = χ̃ · h` (§5). -/
def mulTildeChi (f : ℕ → ℤ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℕ → ℂ :=
  ofPrimePowers fun p e =>
    if p ∣ q then (f (p ^ e) : ℂ) else χ ((p ^ e : ℕ) : ZMod q)

/-- The pretentious factor `h` in the multiplicative factorisation `f = χ̃ · h` (§5). -/
def mulHFac (f : ℕ → ℤ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℕ → ℂ :=
  ofPrimePowers fun p e =>
    if p ∣ q then 1 else (f (p ^ e) : ℂ) * starRingEnd ℂ (χ ((p ^ e : ℕ) : ZMod q))

theorem mulTildeChi_isMultiplicative (f : ℕ → ℤ) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    IsMultiplicative (mulTildeChi f χ) :=
  ofPrimePowers_isMultiplicative _

theorem mulHFac_isMultiplicative (f : ℕ → ℤ) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    IsMultiplicative (mulHFac f χ) :=
  ofPrimePowers_isMultiplicative _

theorem mulTildeChi_prime_pow_of_dvd (f : ℕ → ℤ) {q : ℕ} (χ : DirichletCharacter ℂ q)
    {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) (hdvd : p ∣ q) :
    mulTildeChi f χ (p ^ e) = (f (p ^ e) : ℂ) := by
  unfold mulTildeChi
  rw [ofPrimePowers_prime_pow _ hp he, if_pos hdvd]

theorem mulTildeChi_prime_pow_of_not_dvd (f : ℕ → ℤ) {q : ℕ} (χ : DirichletCharacter ℂ q)
    {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) (hndvd : ¬ p ∣ q) :
    mulTildeChi f χ (p ^ e) = χ ((p ^ e : ℕ) : ZMod q) := by
  unfold mulTildeChi
  rw [ofPrimePowers_prime_pow _ hp he, if_neg hndvd]

theorem mulHFac_prime_pow_of_dvd (f : ℕ → ℤ) {q : ℕ} (χ : DirichletCharacter ℂ q)
    {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) (hdvd : p ∣ q) :
    mulHFac f χ (p ^ e) = 1 := by
  unfold mulHFac
  rw [ofPrimePowers_prime_pow _ hp he, if_pos hdvd]

theorem mulHFac_prime_pow_of_not_dvd (f : ℕ → ℤ) {q : ℕ} (χ : DirichletCharacter ℂ q)
    {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) (hndvd : ¬ p ∣ q) :
    mulHFac f χ (p ^ e) = (f (p ^ e) : ℂ) * starRingEnd ℂ (χ ((p ^ e : ℕ) : ZMod q)) := by
  unfold mulHFac
  rw [ofPrimePowers_prime_pow _ hp he, if_neg hndvd]

theorem mulTildeChi_eq_chi_of_coprime (f : ℕ → ℤ) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {n : ℕ} (hn : 1 ≤ n) (hcop : Nat.Coprime n q) :
    mulTildeChi f χ n = χ (n : ZMod q) := by
  have h1 : mulTildeChi f χ n = n.factorization.prod fun p e => χ ((p ^ e : ℕ) : ZMod q) := by
    unfold mulTildeChi ofPrimePowers
    refine Finsupp.prod_congr fun p hp => ?_
    have hpn := prime_of_factorization_ne_zero (Finsupp.mem_support_iff.mp hp)
    have hndvd : ¬ p ∣ q := fun hdvd =>
      hpn.1.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpn.2 hdvd)
    dsimp only
    rw [if_neg hndvd]
  rw [h1]
  have hnat : n = n.factorization.prod fun p e => p ^ e :=
    (Nat.factorization_prod_pow_eq_self (by omega : n ≠ 0)).symm
  conv_rhs => rw [hnat]
  rw [Finsupp.prod, Finsupp.prod, Nat.cast_prod, map_prod]

theorem mulTildeChi_mul_mulHFac {f : ℕ → ℤ}
    (hf_mul : f 1 = 1 ∧ ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → Nat.Coprime m n → f (m * n) = f m * f n)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {n : ℕ} (hn : 1 ≤ n) :
    mulTildeChi f χ n * mulHFac f χ n = (f n : ℂ) := by
  have hmul_lhs : IsMultiplicative (fun k => mulTildeChi f χ k * mulHFac f χ k) := by
    refine ⟨by simp [(mulTildeChi_isMultiplicative f χ).1, (mulHFac_isMultiplicative f χ).1],
      fun m k hm hk hcop => ?_⟩
    dsimp only
    rw [(mulTildeChi_isMultiplicative f χ).2 m k hm hk hcop,
      (mulHFac_isMultiplicative f χ).2 m k hm hk hcop]
    ring
  have hmul_rhs : IsMultiplicative (fun k => (f k : ℂ)) := by
    refine ⟨by simp [hf_mul.1], fun m k hm hk hcop => ?_⟩
    dsimp only
    rw [hf_mul.2 m k hm hk hcop, Int.cast_mul]
  refine mul_ext hmul_lhs hmul_rhs (fun p hp e he => ?_) n hn
  by_cases hdvd : p ∣ q
  · rw [mulTildeChi_prime_pow_of_dvd f χ hp he hdvd,
      mulHFac_prime_pow_of_dvd f χ hp he hdvd, mul_one]
  · rw [mulTildeChi_prime_pow_of_not_dvd f χ hp he hdvd,
      mulHFac_prime_pow_of_not_dvd f χ hp he hdvd]
    have hcop : Nat.Coprime (p ^ e) q :=
      Nat.Coprime.pow_left e ((hp.coprime_iff_not_dvd).mpr hdvd)
    have hunit : IsUnit ((p ^ e : ℕ) : ZMod q) :=
      (ZMod.isUnit_iff_coprime (p ^ e) q).mpr hcop
    have hnorm : ‖χ ((p ^ e : ℕ) : ZMod q)‖ = 1 := by
      obtain ⟨u, hu⟩ := hunit
      rw [← hu]
      have hpow : ‖χ (u : ZMod q)‖ ^ Fintype.card (ZMod q)ˣ = 1 := by
        rw [← norm_pow, ← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one,
          Units.val_one, map_one, norm_one]
      have hpos : 0 ≤ ‖χ (u : ZMod q)‖ := norm_nonneg _
      have hne : Fintype.card (ZMod q)ˣ ≠ 0 := Fintype.card_ne_zero
      by_contra hne1
      rcases lt_or_gt_of_ne hne1 with hlt | hgt
      · exact (pow_lt_one₀ hpos hlt hne).ne hpow
      · exact (one_lt_pow₀ hgt hne).ne' hpow
    have hmul1 : χ ((p ^ e : ℕ) : ZMod q) * starRingEnd ℂ (χ ((p ^ e : ℕ) : ZMod q)) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_abs, ← Complex.norm_eq_abs, hnorm]
      simp
    calc χ ((p ^ e : ℕ) : ZMod q) *
          ((f (p ^ e) : ℂ) * starRingEnd ℂ (χ ((p ^ e : ℕ) : ZMod q)))
        = (f (p ^ e) : ℂ) * (χ ((p ^ e : ℕ) : ZMod q) *
            starRingEnd ℂ (χ ((p ^ e : ℕ) : ZMod q))) := by ring
      _ = (f (p ^ e) : ℂ) := by rw [hmul1, mul_one]

theorem mulTildeChi_pm_one {f : ℕ → ℤ} (hf_val : ∀ n : ℕ, 1 ≤ n → f n = -1 ∨ f n = 1)
    {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hreal : IsRealDirichletChar χ)
    {n : ℕ} (_hn : 1 ≤ n) :
    mulTildeChi f χ n = 1 ∨ mulTildeChi f χ n = -1 := by
  unfold mulTildeChi ofPrimePowers
  rw [Finsupp.prod]
  refine Finset.prod_induction _ (fun z : ℂ => z = 1 ∨ z = -1)
    (fun a b ha hb => by rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp)
    (Or.inl rfl) fun p hp => ?_
  have hpn := prime_of_factorization_ne_zero (Finsupp.mem_support_iff.mp hp)
  dsimp only
  by_cases hdvd : p ∣ q
  · rw [if_pos hdvd]
    rcases hf_val (p ^ n.factorization p) (Nat.one_le_pow _ _ hpn.1.pos) with h | h
    · exact Or.inr (by exact_mod_cast h)
    · exact Or.inl (by exact_mod_cast h)
  · rw [if_neg hdvd]
    have hcop : Nat.Coprime (p ^ n.factorization p) q :=
      Nat.Coprime.pow_left _ ((hpn.1.coprime_iff_not_dvd).mpr hdvd)
    exact hreal _ ((ZMod.isUnit_iff_coprime _ q).mpr hcop)

theorem mulHFac_pm_one {f : ℕ → ℤ} (hf_val : ∀ n : ℕ, 1 ≤ n → f n = -1 ∨ f n = 1)
    {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hreal : IsRealDirichletChar χ)
    {n : ℕ} (_hn : 1 ≤ n) :
    mulHFac f χ n = 1 ∨ mulHFac f χ n = -1 := by
  unfold mulHFac ofPrimePowers
  rw [Finsupp.prod]
  refine Finset.prod_induction _ (fun z : ℂ => z = 1 ∨ z = -1)
    (fun a b ha hb => by rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp)
    (Or.inl rfl) fun p hp => ?_
  have hpn := prime_of_factorization_ne_zero (Finsupp.mem_support_iff.mp hp)
  dsimp only
  by_cases hdvd : p ∣ q
  · rw [if_pos hdvd]; exact Or.inl rfl
  · rw [if_neg hdvd]
    have hcop : Nat.Coprime (p ^ n.factorization p) q :=
      Nat.Coprime.pow_left _ ((hpn.1.coprime_iff_not_dvd).mpr hdvd)
    rcases hf_val (p ^ n.factorization p) (Nat.one_le_pow _ _ hpn.1.pos) with hf | hf <;>
    rcases hreal _ ((ZMod.isUnit_iff_coprime _ q).mpr hcop) with hχ | hχ <;>
    (rw [hf, hχ]; simp)

/-- The multiplicative character `χ₂ : ℕ → {-1, +1}` equal to `+1` on odd integers and `-1` on
even integers (`§5`). -/
def chi2 (n : ℕ) : ℂ :=
  if n % 2 = 0 then -1 else 1

theorem chi2_pm_one (n : ℕ) : chi2 n = 1 ∨ chi2 n = -1 := by
  unfold chi2
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem chi2_norm_one (n : ℕ) : ‖chi2 n‖ = 1 := by
  rcases chi2_pm_one n with h | h <;> simp [h]

theorem chi2_mul_self (n : ℕ) : chi2 n * chi2 n = 1 := by
  rcases chi2_pm_one n with h | h <;> simp [h]

theorem chi2_isMultiplicative : IsMultiplicative chi2 := by
  refine ⟨by simp [chi2], fun m n _ _ hcop => ?_⟩
  unfold chi2
  by_cases hm : m % 2 = 0 <;> by_cases hn : n % 2 = 0
  · exfalso
    have h2 : 2 ∣ Nat.gcd m n := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hm) (Nat.dvd_of_mod_eq_zero hn)
    rw [hcop.gcd_eq_one] at h2
    omega
  · have hmn : (m * n) % 2 = 0 := by rw [Nat.mul_mod, hm]; norm_num
    simp [hm, hn, hmn]
  · have hmn : (m * n) % 2 = 0 := by rw [Nat.mul_mod, hn]; norm_num
    simp [hm, hn, hmn]
  · have hmn : (m * n) % 2 ≠ 0 := by
      have hm1 : m % 2 = 1 := by omega
      have hn1 : n % 2 = 1 := by omega
      rw [Nat.mul_mod, hm1, hn1]; norm_num
    simp [hm, hn, hmn]

theorem chi2_add (a m : ℕ) : chi2 (a + m) = -chi2 a * chi2 m := by
  unfold chi2
  by_cases ha : a % 2 = 0 <;> by_cases hm : m % 2 = 0
  · have ham : (a + m) % 2 = 0 := by omega
    simp [ha, hm, ham]
  · have ham : (a + m) % 2 ≠ 0 := by omega
    simp [ha, hm, ham]
  · have ham : (a + m) % 2 ≠ 0 := by omega
    simp [ha, hm, ham]
  · have ham : (a + m) % 2 = 0 := by omega
    simp [ha, hm, ham]

/-- Deterministic weighted second-moment bound from uniformly bounded partial sums:
if `|∑_{j=1}^n f(j)| ≤ C` for all `n ≥ 1`, then `Wsum f X H' ≤ 8 C² log X` for all `X ≥ 3`. -/
theorem Wsum_le_of_bounded_sums {f : ℕ → ℂ} {C X : ℝ} (hC : 0 ≤ C) (hX : 3 ≤ X)
    (hbd : ∀ n : ℕ, 1 ≤ n → ‖∑ j ∈ Finset.Icc 1 n, f j‖ ≤ C) (H' : ℕ) :
    Wsum f X H' ≤ 8 * C ^ 2 * Real.log X := by
  have hX1 : 1 < X := by linarith
  have hL : 0 < Real.log X := Real.log_pos hX1
  have hL1 : 1 < Real.log X := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    linarith [Real.exp_one_lt_d9]
  set σ : ℝ := 1 + 1 / Real.log X
  have hσ : 1 < σ := by dsimp [σ]; linarith [div_pos one_pos hL]
  have hdiff : ∀ n : ℕ, ‖∑ m ∈ Finset.Icc 1 H', f (n + m)‖ ≤ 2 * C := by
    intro n
    rcases Nat.eq_zero_or_pos H' with rfl | hH'
    · simp; linarith
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h1 : ∑ m ∈ Finset.Icc 1 H', f (0 + m) = ∑ j ∈ Finset.Icc 1 H', f j := by
        simp
      rw [h1]
      linarith [hbd H' hH']
    · have hsplit : ∑ m ∈ Finset.Icc 1 H', f (n + m) =
          (∑ j ∈ Finset.Icc 1 (n + H'), f j) - (∑ j ∈ Finset.Icc 1 n, f j) := by
        have hdisj : Disjoint (Finset.Icc 1 n) (Finset.Icc (n + 1) (n + H')) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          have := (Finset.mem_Icc.mp hx1).2
          have := (Finset.mem_Icc.mp hx2).1
          omega
        have hunion : Finset.Icc 1 n ∪ Finset.Icc (n + 1) (n + H') = Finset.Icc 1 (n + H') := by
          ext x
          simp only [Finset.mem_union, Finset.mem_Icc]
          omega
        have hshift : ∑ m ∈ Finset.Icc 1 H', f (n + m) =
            ∑ j ∈ Finset.Icc (n + 1) (n + H'), f j := by
          refine Finset.sum_nbij (fun m => n + m) ?_ ?_ ?_ ?_
          · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
          · intro a _ b _ hab; dsimp only at hab; omega
          · intro j hj; simp only [Finset.mem_coe, Finset.mem_Icc] at hj
            exact ⟨j - n, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
              by dsimp only; omega⟩
          · intro m _; rfl
        rw [← hunion, Finset.sum_union hdisj, hshift]
        ring
      rw [hsplit]
      calc ‖(∑ j ∈ Finset.Icc 1 (n + H'), f j) - (∑ j ∈ Finset.Icc 1 n, f j)‖
          ≤ ‖∑ j ∈ Finset.Icc 1 (n + H'), f j‖ + ‖∑ j ∈ Finset.Icc 1 n, f j‖ :=
            norm_sub_le _ _
        _ ≤ C + C := add_le_add (hbd (n + H') (by omega)) (hbd n hn)
        _ = 2 * C := by ring
  have hsum_w : Summable (fun n : ℕ => 1 / (n : ℝ) ^ σ) := summable_logWeight hX1
  have hsum_bd : Summable (fun n : ℕ => (2 * C) ^ 2 * (1 / (n : ℝ) ^ σ)) :=
    hsum_w.mul_left ((2 * C) ^ 2)
  have hW_le : Wsum f X H' ≤ (2 * C) ^ 2 * ∑' n : ℕ, (1 / (n : ℝ) ^ σ) := by
    rw [← tsum_mul_left]
    unfold Wsum
    refine tsum_le_tsum (fun n => ?_) ?_ hsum_bd
    · have h1 := pow_le_pow_left₀ (norm_nonneg _) (hdiff n) 2
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right h1 (by positivity)
    · refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hsum_bd
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (hdiff n) 2
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right h1 (by positivity)
  have hzeta : ∑' n : ℕ, (1 / (n : ℝ) ^ σ) ≤ 1 + Real.log X := by
    have hZ := Equi.Z_upper hσ
    have hinv : (σ - 1)⁻¹ = Real.log X := by
      dsimp [σ]; rw [add_sub_cancel_left, one_div, inv_inv]
    rw [hinv] at hZ
    have hEq : ∑' n : ℕ, (1 / (n : ℝ) ^ σ) = Equi.Z σ := by
      unfold Equi.Z
      simp [one_div]
    rwa [hEq]
  calc Wsum f X H'
      ≤ (2 * C) ^ 2 * ∑' n : ℕ, (1 / (n : ℝ) ^ σ) := hW_le
    _ ≤ (2 * C) ^ 2 * (1 + Real.log X) := mul_le_mul_of_nonneg_left hzeta (by positivity)
    _ ≤ (2 * C) ^ 2 * (2 * Real.log X) := by
        refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 8 * C ^ 2 * Real.log X := by ring

end ErdosDiscrepancy.Impl.MultiplicativeSums
