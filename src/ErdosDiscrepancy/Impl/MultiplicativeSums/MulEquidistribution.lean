import Mathlib
import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Impl.BorweinChoiCoons.Basic
import ErdosDiscrepancy.Impl.BorweinChoiCoons.Equidistribution
import ErdosDiscrepancy.Impl.MultiplicativeSums.Basic

/-!
# Equidistribution of multiplicative `{-1, +1}`-valued functions (`M05`)

For a multiplicative `h : ℕ → ℂ` taking values in `{-1, +1}` with `h (p ^ j) = 1` for all
`p ∣ r₀, j ≥ 1`, `h (2 ^ j₀) = 1` for some `j₀ ≥ 1`, and `∑_p (1 - Re h(p)) / p < ∞`, we factor
`h = gErr h * h_cm` as a Dirichlet convolution where `h_cm = ofPrimes h` is completely
multiplicative and `gErr h` is supported on squarefull integers coprime to `r₀` with
`∑_d ‖gErr h d‖ / d < ∞` and `∑_d gErr h d / d^σ ≥ c_G > 0` uniformly for `σ ∈ (1, 2]`.

This reduces the equidistribution of `classSum h X r b` (`r ∣ r₀ ^ k`) directly to
`BorweinChoiCoons.equidistribution_uniform` applied to `h_cm`.
-/

noncomputable section

open scoped BigOperators Classical
open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Impl.BorweinChoiCoons

namespace ErdosDiscrepancy.Impl.MultiplicativeSums

/-! ### The Dirichlet-convolution error factor `gErr h` -/

/-- Prime-power values of the Dirichlet-convolution error `gErr h = h * (μ · ofPrimes h)`. -/
def gErrVal (h : ℕ → ℂ) (p e : ℕ) : ℂ :=
  if e = 1 then 0 else h (p ^ e) - h (p ^ (e - 1)) * h p

/-- Multiplicative error factor satisfying `h = gErr h * ofPrimes h`. -/
def gErr (h : ℕ → ℂ) : ℕ → ℂ :=
  ofPrimePowers (gErrVal h)

lemma gErr_isMultiplicative (h : ℕ → ℂ) : IsMultiplicative (gErr h) :=
  ofPrimePowers_isMultiplicative _

lemma gErr_one (h : ℕ → ℂ) : gErr h 1 = 1 :=
  ofPrimePowers_one _

lemma gErr_prime (h : ℕ → ℂ) {p : ℕ} (hp : p.Prime) : gErr h p = 0 := by
  rw [gErr, ofPrimePowers_prime _ hp, gErrVal, if_pos rfl]

lemma gErr_prime_pow (h : ℕ → ℂ) {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e) :
    gErr h (p ^ e) = h (p ^ e) - h (p ^ (e - 1)) * h p := by
  rw [gErr, ofPrimePowers_prime_pow _ hp (by omega), gErrVal, if_neg (by omega)]

lemma gErr_prime_pow_one_or_ge (h : ℕ → ℂ) (hh1 : h 1 = 1) {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    gErr h (p ^ e) = h (p ^ e) - h (p ^ (e - 1)) * h p := by
  by_cases h1 : e = 1
  · subst h1
    rw [pow_one, gErr_prime h hp]
    simp [hh1]
  · exact gErr_prime_pow h hp (by omega)

lemma gErr_eq_zero_of_prime_dvd_pow_one {h : ℕ → ℂ} {p : ℕ} (_hp : p.Prime)
    {d : ℕ} (_hd : 1 ≤ d) (hpd : d.factorization p = 1) : gErr h d = 0 := by
  unfold gErr ofPrimePowers
  rw [Finsupp.prod]
  refine Finset.prod_eq_zero (i := p) (Finsupp.mem_support_iff.mpr (by omega)) ?_
  rw [hpd, gErrVal, if_pos rfl]

lemma gErr_eq_zero_of_not_coprime {h : ℕ → ℂ} {r₀ : ℕ}
    (hhr : ∀ p : ℕ, p.Prime → p ∣ r₀ → ∀ j : ℕ, 1 ≤ j → h (p ^ j) = 1)
    {d : ℕ} (hd : 1 ≤ d) (hnc : ¬ Nat.Coprime d r₀) : gErr h d = 0 := by
  rw [Nat.coprime_iff_gcd_eq_one] at hnc
  set p := (Nat.gcd d r₀).minFac
  have hp : p.Prime := Nat.minFac_prime hnc
  have hpd : p ∣ d := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
  have hpr : p ∣ r₀ := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
  have hfac_pos : 1 ≤ d.factorization p :=
    Nat.Prime.factorization_pos_of_dvd hp (by omega) hpd
  unfold gErr ofPrimePowers
  rw [Finsupp.prod]
  refine Finset.prod_eq_zero (i := p) (Finsupp.mem_support_iff.mpr (by omega)) ?_
  unfold gErrVal
  split_ifs with h1
  · rfl
  · have he2 : 2 ≤ d.factorization p := by omega
    rw [hhr p hp hpr _ (by omega), hhr p hp hpr _ (by omega),
      show h p = h (p ^ 1) by rw [pow_one], hhr p hp hpr 1 le_rfl]
    ring

lemma gErr_im_eq_zero {h : ℕ → ℂ} (hhpm : ∀ n : ℕ, 1 ≤ n → h n = 1 ∨ h n = -1)
    (d : ℕ) : (gErr h d).im = 0 := by
  have him_h : ∀ n : ℕ, 1 ≤ n → (h n).im = 0 := fun n hn => by
    rcases hhpm n hn with h1 | h1 <;> simp [h1]
  have him_prod : ∀ (s : Finset ℕ) (f : ℕ → ℂ),
      (∀ x ∈ s, (f x).im = 0) → (∏ x ∈ s, f x).im = 0 := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Complex.mul_im, hf a (Finset.mem_insert_self a s),
        ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))]
      ring
  unfold gErr ofPrimePowers
  rw [Finsupp.prod]
  refine him_prod _ _ fun p hp => ?_
  have hpp := (prime_of_factorization_ne_zero (Finsupp.mem_support_iff.mp hp)).1
  unfold gErrVal
  split_ifs with h1
  · simp
  · rw [Complex.sub_im, Complex.mul_im,
      him_h _ (Nat.one_le_pow _ _ hpp.pos),
      him_h _ (Nat.one_le_pow _ _ hpp.pos),
      him_h _ hpp.one_le]
    ring

lemma norm_gErr_prime_pow_le {h : ℕ → ℂ} (hhpm : ∀ n : ℕ, 1 ≤ n → h n = 1 ∨ h n = -1)
    {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e) : ‖gErr h (p ^ e)‖ ≤ 2 := by
  have hnorm : ∀ n : ℕ, 1 ≤ n → ‖h n‖ = 1 := fun n hn => by
    rcases hhpm n hn with h1 | h1 <;> simp [h1]
  rw [gErr_prime_pow h hp he]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, hnorm _ (Nat.one_le_pow _ _ hp.pos), hnorm _ (Nat.one_le_pow _ _ hp.pos),
    hnorm _ hp.one_le]
  norm_num

/-! ### Dirichlet convolution identity `h = gErr h * ofPrimes h` -/

/-- The Dirichlet convolution `n ↦ ∑ d ∣ n, gErr h d * ofPrimes h (n / d)` equals `h n`. -/
lemma h_eq_conv_gErr {h : ℕ → ℂ} (hh : IsMultiplicative h) {n : ℕ} (hn : 1 ≤ n) :
    h n = ∑ d ∈ n.divisors, gErr h d * ofPrimes h (n / d) := by
  let conv : ℕ → ℂ := fun m => ∑ d ∈ m.divisors, gErr h d * ofPrimes h (m / d)
  change h n = conv n
  have hconv_mul : IsMultiplicative conv := by
    refine ⟨by simp [conv, gErr_one, ofPrimes_one], fun a b ha hb hcop => ?_⟩
    dsimp only [conv]
    have ha0 : a ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    have hbij : ∑ d ∈ (a * b).divisors, gErr h d * ofPrimes h (a * b / d) =
        ∑ p ∈ a.divisors ×ˢ b.divisors,
          gErr h (p.1 * p.2) * ofPrimes h (a * b / (p.1 * p.2)) := by
      symm
      refine Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro ⟨d₁, d₂⟩ hp
        rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at hp
        rw [Nat.mem_divisors]
        exact ⟨mul_dvd_mul hp.1.1 hp.2.1, mul_ne_zero ha0 hb0⟩
      · intro ⟨d₁, d₂⟩ hp₁ ⟨e₁, e₂⟩ hp₂ heq
        dsimp only at heq
        rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at hp₁ hp₂
        have hd₁e₁ : d₁ = e₁ := by
          apply Nat.dvd_antisymm
          · have h1 : d₁ ∣ e₁ * e₂ := ⟨d₂, heq.symm⟩
            have hcop' : Nat.Coprime d₁ e₂ :=
              (hcop.coprime_dvd_left hp₁.1.1).coprime_dvd_right hp₂.2.1
            exact hcop'.dvd_of_dvd_mul_right h1
          · have h1 : e₁ ∣ d₁ * d₂ := ⟨e₂, heq⟩
            have hcop' : Nat.Coprime e₁ d₂ :=
              (hcop.coprime_dvd_left hp₂.1.1).coprime_dvd_right hp₁.2.1
            exact hcop'.dvd_of_dvd_mul_right h1
        subst hd₁e₁
        have hd₁0 : d₁ ≠ 0 := fun h0 => by rw [h0, zero_dvd_iff] at hp₁; exact ha0 hp₁.1.1
        exact Prod.ext rfl (mul_left_cancel₀ hd₁0 heq)
      · intro d hd
        rw [Nat.mem_divisors] at hd
        refine ⟨(Nat.gcd d a, Nat.gcd d b), ?_, ?_⟩
        · rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors]
          exact ⟨⟨Nat.gcd_dvd_right d a, ha0⟩, ⟨Nat.gcd_dvd_right d b, hb0⟩⟩
        · dsimp only
          rw [← hcop.gcd_mul d, Nat.gcd_eq_left hd.1]
    rw [hbij, Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d₁ hd₁ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d₂ hd₂ => ?_
    rw [Nat.mem_divisors] at hd₁ hd₂
    have hd₁_pos : 1 ≤ d₁ := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, zero_dvd_iff] at hd₁; exact ha0 hd₁.1
    have hd₂_pos : 1 ≤ d₂ := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, zero_dvd_iff] at hd₂; exact hb0 hd₂.1
    have hcop_d : Nat.Coprime d₁ d₂ := (hcop.coprime_dvd_left hd₁.1).coprime_dvd_right hd₂.1
    have hdiv : a * b / (d₁ * d₂) = (a / d₁) * (b / d₂) :=
      Nat.mul_div_mul_comm hd₁.1 hd₂.1
    have ha' : 1 ≤ a / d₁ := Nat.div_pos (Nat.le_of_dvd (by omega) hd₁.1) hd₁_pos
    have hb' : 1 ≤ b / d₂ := Nat.div_pos (Nat.le_of_dvd (by omega) hd₂.1) hd₂_pos
    rw [(gErr_isMultiplicative h).2 _ _ hd₁_pos hd₂_pos hcop_d,
      hdiv, ofPrimes_mul h ha' hb']
    ring
  refine mul_ext hh hconv_mul (fun p hp e he => ?_) n hn
  dsimp only [conv]
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have hterm : ∀ k ∈ Finset.range (e + 1),
      gErr h (p ^ k) * ofPrimes h (p ^ e / p ^ k) = gErr h (p ^ k) * h p ^ (e - k) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hdiv : p ^ e / p ^ k = p ^ (e - k) := Nat.pow_div (by omega) hp.pos
    rw [hdiv]
    congr 1
    clear hk hdiv
    induction (e - k) with
    | zero => simp [ofPrimes_one]
    | succ m ih =>
      rw [pow_succ, ofPrimes_mul h (Nat.one_le_pow _ _ hp.pos) hp.one_le, ih, ofPrimes_prime hp,
        pow_succ]
  rw [Finset.sum_congr rfl hterm]
  clear hterm
  induction e with
  | zero => omega
  | succ m ih =>
    rw [Finset.sum_range_succ]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [gErr_one, gErr_prime h hp]
    · have htail : ∑ x ∈ Finset.range (m + 1), gErr h (p ^ x) * h p ^ (m + 1 - x) =
          (∑ x ∈ Finset.range (m + 1), gErr h (p ^ x) * h p ^ (m - x)) * h p := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [Finset.mem_range] at hx
        have hexp : m + 1 - x = (m - x) + 1 := by omega
        rw [hexp, pow_succ]
        ring
      rw [htail, ← ih hm, Nat.sub_self, pow_zero, mul_one,
        gErr_prime_pow_one_or_ge h hh.1 hp (by omega), Nat.add_sub_cancel]
      ring

/-! ### Absolute summability of `‖gErr h d‖ / d` -/

/-- Squarefull integers in `[1, N]` whose prime factors lie in `S`. -/
private def sqfullSmooth (S : Finset ℕ) (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter fun d =>
    d.primeFactors ⊆ S ∧ ∀ p ∈ d.primeFactors, 2 ≤ d.factorization p

private lemma sum_sqfullSmooth_le {h : ℕ → ℂ} (hhpm : ∀ n : ℕ, 1 ≤ n → h n = 1 ∨ h n = -1)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (N : ℕ) :
    ∑ d ∈ sqfullSmooth S N, ‖gErr h d‖ / (d : ℝ) ≤
      ∏ p ∈ S, (1 + ∑ e ∈ Finset.Icc 2 N, 2 / (p : ℝ) ^ e) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    have hsub : sqfullSmooth ∅ N ⊆ {1} := by
      intro d hd
      rw [sqfullSmooth, Finset.mem_filter, Finset.mem_Icc] at hd
      rw [Finset.mem_singleton]
      have hemp : d.primeFactors = ∅ := Finset.subset_empty.mp hd.2.1
      by_contra hne
      have hp : d.minFac.Prime := Nat.minFac_prime hne
      have hmem : d.minFac ∈ d.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd d, by omega⟩
      rw [hemp] at hmem
      exact Finset.not_mem_empty _ hmem
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
    simp [gErr_one]
  | @insert p S hpS ih =>
    have hpp : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hpS]
    let E : Finset ℕ := insert 0 (Finset.Icc 2 N)
    have hsub : sqfullSmooth (insert p S) N ⊆
        (E ×ˢ sqfullSmooth S N).image (fun pair => p ^ pair.1 * pair.2) := by
      intro d hd
      rw [sqfullSmooth, Finset.mem_filter, Finset.mem_Icc] at hd
      obtain ⟨⟨hd1, hdN⟩, hpf, hge2⟩ := hd
      set e := d.factorization p
      have hpe_dvd : p ^ e ∣ d := Nat.ordProj_dvd d p
      set m := d / p ^ e
      have hmul : p ^ e * m = d := Nat.mul_div_cancel' hpe_dvd
      have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd (by omega) hpe_dvd) (Nat.one_le_pow _ _ hpp.pos)
      have hmN : m ≤ N := (Nat.div_le_self d (p ^ e)).trans hdN
      have hpm : ¬ p ∣ m := by
        intro hdiv
        have h1 : p ^ (e + 1) ∣ d := by
          rw [pow_succ, ← hmul]
          exact mul_dvd_mul_left (p ^ e) hdiv
        have h2 := (Nat.Prime.pow_dvd_iff_le_factorization hpp (by omega)).mp h1
        omega
      have hm_mem : m ∈ sqfullSmooth S N := by
        rw [sqfullSmooth, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨hm1, hmN⟩, ?_, ?_⟩
        · intro q hq
          have hq_mem : q ∈ d.primeFactors := by
            rw [Nat.mem_primeFactors] at hq ⊢
            exact ⟨hq.1, hq.2.1.trans ⟨p ^ e, by rw [mul_comm, hmul]⟩, by omega⟩
          have hq_ne : q ≠ p := by
            intro heq; subst heq; exact hpm (Nat.dvd_of_mem_primeFactors hq)
          exact Finset.mem_of_mem_insert_of_ne (hpf hq_mem) hq_ne
        · intro q hq
          have hq_ne : q ≠ p := by
            intro heq; subst heq; exact hpm (Nat.dvd_of_mem_primeFactors hq)
          have hq_mem : q ∈ d.primeFactors := by
            rw [Nat.mem_primeFactors] at hq ⊢
            exact ⟨hq.1, hq.2.1.trans ⟨p ^ e, by rw [mul_comm, hmul]⟩, by omega⟩
          have hfac : d.factorization q = m.factorization q := by
            have hadd := congrArg (fun fn : ℕ →₀ ℕ => fn q)
              (Nat.factorization_mul (pow_ne_zero e hpp.ne_zero) (by omega : m ≠ 0))
            dsimp only at hadd
            rw [hmul, Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply,
              Nat.Prime.factorization hpp, Finsupp.single_eq_of_ne hq_ne.symm,
              smul_zero, zero_add] at hadd
            exact hadd
          rw [← hfac]
          exact hge2 q hq_mem
      have he_mem : e ∈ E := by
        dsimp only [E]
        by_cases he0 : e = 0
        · rw [he0]; exact Finset.mem_insert_self 0 _
        · refine Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨?_, ?_⟩)
          · have hp_mem : p ∈ d.primeFactors := by
              rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact he0
            exact hge2 p hp_mem
          · have hle : e ≤ p ^ e := le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
              (Nat.pow_le_pow_left hpp.two_le e)
            exact hle.trans ((Nat.le_of_dvd (by omega) hpe_dvd).trans hdN)
      exact Finset.mem_image.mpr ⟨(e, m), Finset.mem_product.mpr ⟨he_mem, hm_mem⟩, hmul⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
    refine (Finset.sum_image_le_of_nonneg fun _ _ => by positivity).trans ?_
    rw [Finset.sum_product]
    have hpt : ∀ e ∈ E, ∀ m ∈ sqfullSmooth S N,
        ‖gErr h (p ^ e * m)‖ / ((p ^ e * m : ℕ) : ℝ) ≤
          (if e = 0 then (1 : ℝ) else 2 / (p : ℝ) ^ e) * (‖gErr h m‖ / (m : ℝ)) := by
      intro e he m hm
      rw [sqfullSmooth, Finset.mem_filter, Finset.mem_Icc] at hm
      have hcop : Nat.Coprime (p ^ e) m := by
        refine Nat.Coprime.pow_left e ?_
        rw [Nat.Prime.coprime_iff_not_dvd hpp]
        intro hdiv
        have hmem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, hdiv, by omega⟩
        exact hpS (hm.2.1 hmem)
      rw [(gErr_isMultiplicative h).2 _ _ (Nat.one_le_pow _ _ hpp.pos) hm.1.1 hcop,
        norm_mul, Nat.cast_mul, mul_div_mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      split_ifs with he0
      · subst he0; simp [gErr_one]
      · have he2 : 2 ≤ e := by
          dsimp only [E] at he
          rcases Finset.mem_insert.mp he with rfl | he'
          · exact absurd rfl he0
          · exact (Finset.mem_Icc.mp he').1
        rw [Nat.cast_pow]
        exact div_le_div_of_nonneg_right (norm_gErr_prime_pow_le hhpm hpp he2) (by positivity)
    calc ∑ e ∈ E, ∑ m ∈ sqfullSmooth S N, ‖gErr h (p ^ e * m)‖ / ((p ^ e * m : ℕ) : ℝ)
        ≤ ∑ e ∈ E, ∑ m ∈ sqfullSmooth S N,
            (if e = 0 then (1 : ℝ) else 2 / (p : ℝ) ^ e) * (‖gErr h m‖ / (m : ℝ)) :=
          Finset.sum_le_sum fun e he => Finset.sum_le_sum fun m hm => hpt e he m hm
      _ = (∑ e ∈ E, if e = 0 then (1 : ℝ) else 2 / (p : ℝ) ^ e) *
            (∑ m ∈ sqfullSmooth S N, ‖gErr h m‖ / (m : ℝ)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [← Finset.mul_sum]
      _ = (1 + ∑ e ∈ Finset.Icc 2 N, 2 / (p : ℝ) ^ e) *
            (∑ m ∈ sqfullSmooth S N, ‖gErr h m‖ / (m : ℝ)) := by
          congr 1
          dsimp only [E]
          rw [Finset.sum_insert (by simp), if_pos rfl]
          congr 1
          refine Finset.sum_congr rfl fun e he => ?_
          have : e ≠ 0 := by have := (Finset.mem_Icc.mp he).1; omega
          rw [if_neg this]
      _ ≤ (1 + ∑ e ∈ Finset.Icc 2 N, 2 / (p : ℝ) ^ e) *
            ∏ q ∈ S, (1 + ∑ e ∈ Finset.Icc 2 N, 2 / (q : ℝ) ^ e) := by
          exact mul_le_mul_of_nonneg_left (ih hS') (by positivity)

lemma summable_norm_gErr_div {h : ℕ → ℂ} (hhpm : ∀ n : ℕ, 1 ≤ n → h n = 1 ∨ h n = -1) :
    Summable (fun d : ℕ => ‖gErr h d‖ / (d : ℝ)) := by
  have hinv2 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ (2 : ℕ)) :=
    (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
  refine summable_of_sum_range_le (fun d => by positivity)
    (c := Real.exp (4 * ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (2 : ℕ))) fun N => ?_
  set P : Finset ℕ := (Finset.Icc 2 N).filter Nat.Prime
  have hP : ∀ p ∈ P, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hsum_le : ∑ d ∈ Finset.range N, ‖gErr h d‖ / (d : ℝ) ≤
      ∑ d ∈ sqfullSmooth P N, ‖gErr h d‖ / (d : ℝ) := by
    calc ∑ d ∈ Finset.range N, ‖gErr h d‖ / (d : ℝ)
        = ∑ d ∈ (Finset.range N).filter (fun d => d ∈ sqfullSmooth P N),
            ‖gErr h d‖ / (d : ℝ) := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnot => ?_
          rw [Finset.mem_range] at hd
          rcases Nat.eq_zero_or_pos d with rfl | hd1
          · simp
          · have hnot' : ¬ d ∈ sqfullSmooth P N := fun hm => hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hd, hm⟩)
            rw [sqfullSmooth, Finset.mem_filter, Finset.mem_Icc] at hnot'
            have hd_in : 1 ≤ d ∧ d ≤ N := ⟨hd1, by omega⟩
            have hpf_sub : d.primeFactors ⊆ P := by
              intro p hp
              rw [Nat.mem_primeFactors] at hp
              exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.1.two_le,
                (Nat.le_of_dvd hd1 hp.2.1).trans hd_in.2⟩, hp.1⟩
            have hex : ∃ p ∈ d.primeFactors, d.factorization p = 1 := by
              by_contra hno
              push_neg at hno
              refine hnot' ⟨hd_in, hpf_sub, fun p hp => ?_⟩
              have hpos : 1 ≤ d.factorization p := by
                rw [Nat.mem_primeFactors] at hp
                exact Nat.Prime.factorization_pos_of_dvd hp.1 hp.2.2 hp.2.1
              have hne1 := hno p hp
              omega
            obtain ⟨p, hp, hfac1⟩ := hex
            rw [gErr_eq_zero_of_prime_dvd_pow_one (Nat.prime_of_mem_primeFactors hp) hd1 hfac1,
              norm_zero, zero_div]
      _ ≤ ∑ d ∈ sqfullSmooth P N, ‖gErr h d‖ / (d : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun d hd => (Finset.mem_filter.mp hd).2)
            (fun _ _ _ => by positivity)
  refine hsum_le.trans ((sum_sqfullSmooth_le hhpm P hP N).trans ?_)
  have hfac_le : ∀ p ∈ P, 1 + ∑ e ∈ Finset.Icc 2 N, 2 / (p : ℝ) ^ e ≤
      Real.exp (4 * ((1 : ℝ) / (p : ℝ) ^ (2 : ℕ))) := by
    intro p hp
    have hpp := hP p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
    have hgeo : ∑ e ∈ Finset.Icc 2 N, (1 : ℝ) / (p : ℝ) ^ e ≤ 2 / (p : ℝ) ^ (2 : ℕ) := by
      have h1 : ∑ e ∈ Finset.Icc 2 N, (1 : ℝ) / (p : ℝ) ^ e ≤
          ∑' e : ℕ, ((p : ℝ)⁻¹) ^ (e + 2) := by
        have hsum_p : Summable (fun e : ℕ => ((p : ℝ)⁻¹) ^ (e + 2)) := by
          have := summable_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ (p : ℝ)⁻¹)
            (inv_lt_one_of_one_lt₀ (by linarith))
          exact this.comp_injective (fun a b hab => by omega)
        have hbij : ∑ e ∈ Finset.Icc 2 N, (1 : ℝ) / (p : ℝ) ^ e =
            ∑ k ∈ Finset.range (N - 1), ((p : ℝ)⁻¹) ^ (k + 2) := by
          refine Finset.sum_bij (fun e _ => e - 2) ?_ ?_ ?_ ?_
          · intro e he; dsimp only; rw [Finset.mem_Icc] at he; rw [Finset.mem_range]; omega
          · intro a ha b hb h; dsimp only at h; rw [Finset.mem_Icc] at ha hb; omega
          · intro k hk; rw [Finset.mem_range] at hk
            exact ⟨k + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
          · intro e he; dsimp only; rw [Finset.mem_Icc] at he
            rw [show e - 2 + 2 = e by omega, one_div, inv_pow]
        rw [hbij]
        exact sum_le_tsum _ (fun _ _ => by positivity) hsum_p
      have h2 : ∑' e : ℕ, ((p : ℝ)⁻¹) ^ (e + 2) = ((p : ℝ)⁻¹) ^ 2 * (1 - (p : ℝ)⁻¹)⁻¹ := by
        have heq : (fun e : ℕ => ((p : ℝ)⁻¹) ^ (e + 2)) =
            fun e : ℕ => ((p : ℝ)⁻¹) ^ 2 * ((p : ℝ)⁻¹) ^ e := by
          funext e; rw [pow_add, mul_comm]
        rw [heq, tsum_mul_left,
          tsum_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ (p : ℝ)⁻¹)
            (inv_lt_one_of_one_lt₀ (by linarith))]
      rw [h2] at h1
      refine h1.trans ?_
      have h3 : (1 - (p : ℝ)⁻¹)⁻¹ ≤ 2 := by
        have : (1 / 2 : ℝ) ≤ 1 - (p : ℝ)⁻¹ := by
          have : (p : ℝ)⁻¹ ≤ 1 / 2 := by
            rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
          linarith
        calc (1 - (p : ℝ)⁻¹)⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) this
          _ = 2 := by norm_num
      calc ((p : ℝ)⁻¹) ^ 2 * (1 - (p : ℝ)⁻¹)⁻¹ ≤ ((p : ℝ)⁻¹) ^ 2 * 2 :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = 2 / (p : ℝ) ^ (2 : ℕ) := by rw [inv_pow]; ring
    have hsum2 : ∑ e ∈ Finset.Icc 2 N, 2 / (p : ℝ) ^ e ≤ 4 * ((1 : ℝ) / (p : ℝ) ^ (2 : ℕ)) := by
      have : ∑ e ∈ Finset.Icc 2 N, 2 / (p : ℝ) ^ e =
          2 * ∑ e ∈ Finset.Icc 2 N, (1 : ℝ) / (p : ℝ) ^ e := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by ring
      rw [this]
      linarith [show 4 * ((1 : ℝ) / (p : ℝ) ^ (2 : ℕ)) = 2 * (2 / (p : ℝ) ^ (2 : ℕ)) by ring]
    calc 1 + ∑ e ∈ Finset.Icc 2 N, 2 / (p : ℝ) ^ e
        ≤ 1 + 4 * ((1 : ℝ) / (p : ℝ) ^ (2 : ℕ)) := by linarith
      _ ≤ Real.exp (4 * ((1 : ℝ) / (p : ℝ) ^ (2 : ℕ))) := by
          linarith [Real.add_one_le_exp (4 * ((1 : ℝ) / (p : ℝ) ^ (2 : ℕ)))]
  calc ∏ p ∈ P, (1 + ∑ e ∈ Finset.Icc 2 N, 2 / (p : ℝ) ^ e)
      ≤ ∏ p ∈ P, Real.exp (4 * ((1 : ℝ) / (p : ℝ) ^ (2 : ℕ))) :=
        Finset.prod_le_prod (fun _ _ => by positivity) hfac_le
    _ = Real.exp (4 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ (2 : ℕ)) := by
        rw [← Real.exp_sum, ← Finset.mul_sum]
    _ ≤ Real.exp (4 * ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (2 : ℕ)) := by
        refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by norm_num))
        exact sum_le_tsum P (fun _ _ => by positivity) hinv2

/-! ### Uniform positive lower bound on `∑' d, gErr h d / d^σ` for `1 < σ ≤ 2` -/

/-- The `p`-th Euler factor of `gErr h` at `σ`. -/
private def gErrFactor (h : ℕ → ℂ) (p : ℕ) (σ : ℝ) : ℝ :=
  ∑' e : ℕ, (gErr h (p ^ e)).re / ((p : ℝ) ^ σ) ^ e

private lemma summable_gErrFactor_terms {h : ℕ → ℂ}
    (hhpm : ∀ n : ℕ, 1 ≤ n → h n = 1 ∨ h n = -1) {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun e : ℕ => (gErr h (p ^ e)).re / ((p : ℝ) ^ σ) ^ e) := by
  have hpσ0 : 0 ≤ (p : ℝ) ^ σ := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hp1 : (1 : ℝ) < (p : ℝ) ^ σ :=
    Real.one_lt_rpow (by exact_mod_cast hp.one_lt) (by linarith)
  have hgeo : Summable (fun e : ℕ => 2 * (((p : ℝ) ^ σ)⁻¹) ^ e) :=
    (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp1)).mul_left 2
  refine Summable.of_norm_bounded _ hgeo fun e => ?_
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (pow_nonneg hpσ0 e), div_eq_mul_inv, ← inv_pow]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hre : |(gErr h (p ^ e)).re| ≤ ‖gErr h (p ^ e)‖ := by
    rw [Complex.norm_eq_abs]; exact Complex.abs_re_le_abs _
  refine hre.trans ?_
  rcases e with _ | _ | e'
  · simp [gErr_one]
  · simp [gErr_prime h hp]
  · exact norm_gErr_prime_pow_le hhpm hp (by omega)

set_option maxHeartbeats 800000 in
private lemma gErrFactor_eq_prod {h : ℕ → ℂ} (hh : IsMultiplicative h)
    (hhpm : ∀ n : ℕ, 1 ≤ n → h n = 1 ∨ h n = -1) {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 1 < σ) :
    gErrFactor h p σ =
      (1 - (h p).re / (p : ℝ) ^ σ) * ∑' e : ℕ, (h (p ^ e)).re / ((p : ℝ) ^ σ) ^ e := by
  have hpσ0 : 0 ≤ (p : ℝ) ^ σ := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hp1 : (1 : ℝ) < (p : ℝ) ^ σ :=
    Real.one_lt_rpow (by exact_mod_cast hp.one_lt) (by linarith)
  have hsum_h : Summable (fun e : ℕ => (h (p ^ e)).re / ((p : ℝ) ^ σ) ^ e) := by
    have hgeo := summable_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ ((p : ℝ) ^ σ)⁻¹)
      (inv_lt_one_of_one_lt₀ hp1)
    refine Summable.of_norm_bounded _ hgeo fun e => ?_
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (pow_nonneg hpσ0 e), div_eq_mul_inv, ← inv_pow]
    have h1 : |(h (p ^ e)).re| = 1 := by
      rcases hhpm _ (Nat.one_le_pow e p hp.pos) with h1 | h1 <;> simp [h1]
    rw [h1, one_mul]
  have hsum_g := summable_gErrFactor_terms hhpm hp hσ
  have h1 : gErrFactor h p σ =
      1 + ∑' e : ℕ, (gErr h (p ^ (e + 1))).re / ((p : ℝ) ^ σ) ^ (e + 1) := by
    unfold gErrFactor
    rw [← sum_add_tsum_nat_add 1 hsum_g, Finset.sum_range_one]
    simp [gErr_one]
  have h2 : ∑' e : ℕ, (h (p ^ e)).re / ((p : ℝ) ^ σ) ^ e =
      1 + ∑' e : ℕ, (h (p ^ (e + 1))).re / ((p : ℝ) ^ σ) ^ (e + 1) := by
    rw [← sum_add_tsum_nat_add 1 hsum_h, Finset.sum_range_one]
    simp [hh.1]
  have hterm : ∀ e : ℕ, (gErr h (p ^ (e + 1))).re / ((p : ℝ) ^ σ) ^ (e + 1) =
      (h (p ^ (e + 1))).re / ((p : ℝ) ^ σ) ^ (e + 1) -
        ((h p).re / (p : ℝ) ^ σ) * ((h (p ^ e)).re / ((p : ℝ) ^ σ) ^ e) := by
    intro e
    rw [gErr_prime_pow_one_or_ge h hh.1 hp (by omega), Nat.add_sub_cancel,
      Complex.sub_re, Complex.mul_re]
    have him : (h p).im = 0 := by rcases hhpm p hp.one_le with h1 | h1 <;> simp [h1]
    rw [him, mul_zero, sub_zero, pow_succ]
    ring
  have hsum_h1 : Summable (fun e : ℕ => (h (p ^ (e + 1))).re / ((p : ℝ) ^ σ) ^ (e + 1)) :=
    (summable_nat_add_iff 1).mpr hsum_h
  have hsum_m : Summable (fun e : ℕ =>
      ((h p).re / (p : ℝ) ^ σ) * ((h (p ^ e)).re / ((p : ℝ) ^ σ) ^ e)) :=
    hsum_h.mul_left _
  rw [h1, tsum_congr hterm, tsum_sub hsum_h1 hsum_m, tsum_mul_left,
    show (∑' e : ℕ, (h (p ^ (e + 1))).re / ((p : ℝ) ^ σ) ^ (e + 1)) =
      (∑' e : ℕ, (h (p ^ e)).re / ((p : ℝ) ^ σ) ^ e) - 1 from eq_sub_of_add_eq' h2.symm]
  ring

private lemma gErrFactor_two_ge {h : ℕ → ℂ} (hh : IsMultiplicative h)
    (hhpm : ∀ n : ℕ, 1 ≤ n → h n = 1 ∨ h n = -1)
    {j₀ : ℕ} (hj₀ : 1 ≤ j₀) (h2j : h (2 ^ j₀) = 1) {σ : ℝ} (hσ : 1 < σ) (hσ2 : σ ≤ 2) :
    (1 : ℝ) / (2 : ℝ) ^ (2 * j₀) ≤ gErrFactor h 2 σ := by
  rw [gErrFactor_eq_prod hh hhpm Nat.prime_two hσ]
  have h2σ0 : 0 ≤ (2 : ℝ) ^ σ := Real.rpow_nonneg (by norm_num) _
  have h2σ_gt : (2 : ℝ) < (2 : ℝ) ^ σ := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hσ
  have h2σ_le : (2 : ℝ) ^ σ ≤ 4 := by
    calc (2 : ℝ) ^ σ ≤ (2 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hσ2
      _ = 4 := by norm_num
  have hfirst : (1 : ℝ) / 2 ≤ 1 - (h 2).re / (2 : ℝ) ^ σ := by
    have hre : (h 2).re ≤ 1 := by rcases hhpm 2 (by omega) with h1 | h1 <;> simp [h1]
    have hdiv : (h 2).re / (2 : ℝ) ^ σ ≤ 1 / 2 := by
      calc (h 2).re / (2 : ℝ) ^ σ ≤ 1 / (2 : ℝ) ^ σ :=
            div_le_div_of_nonneg_right hre (by positivity)
        _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2σ_gt.le
    linarith
  have hsum_h : Summable (fun e : ℕ => (h (2 ^ e)).re / ((2 : ℝ) ^ σ) ^ e) := by
    have hgeo := summable_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ σ)⁻¹)
      (inv_lt_one_of_one_lt₀ (by linarith))
    refine Summable.of_norm_bounded _ hgeo fun e => ?_
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (pow_nonneg h2σ0 e), div_eq_mul_inv, ← inv_pow]
    have h1 : |(h (2 ^ e)).re| = 1 := by
      rcases hhpm (2 ^ e) (Nat.one_le_pow e 2 (by norm_num)) with h1 | h1 <;> simp [h1]
    rw [h1, one_mul]
  have hgeo_s : Summable (fun e : ℕ => ((2 : ℝ) ^ σ)⁻¹ ^ e) :=
    summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (by linarith))
  have hsum_low : 2 / ((2 : ℝ) ^ σ) ^ j₀ ≤ ∑' e : ℕ, (h (2 ^ e)).re / ((2 : ℝ) ^ σ) ^ e := by
    let lb : ℕ → ℝ := fun e =>
      if e = 0 then 1
      else if e = j₀ then 1 / ((2 : ℝ) ^ σ) ^ j₀
      else -(1 / ((2 : ℝ) ^ σ) ^ e)
    have hlb_eq : ∀ e : ℕ, lb e =
        -(1 / ((2 : ℝ) ^ σ) ^ e) +
          (if e = 0 then 2 else 0) + (if e = j₀ then 2 / ((2 : ℝ) ^ σ) ^ j₀ else 0) := by
      intro e
      dsimp only [lb]
      by_cases h0 : e = 0
      · subst h0; rw [if_pos rfl, if_pos rfl, if_neg (by omega : (0 : ℕ) ≠ j₀)]; norm_num
      · by_cases hj : e = j₀
        · subst hj; rw [if_neg h0, if_pos rfl, if_neg h0, if_pos rfl]; ring
        · rw [if_neg h0, if_neg hj, if_neg h0, if_neg hj]; ring
    have hlb_le : ∀ e : ℕ, lb e ≤ (h (2 ^ e)).re / ((2 : ℝ) ^ σ) ^ e := by
      intro e
      dsimp only [lb]
      split_ifs with h0 hj
      · subst h0; simp [hh.1]
      · subst hj; simp [h2j]
      · have hre : -(1 : ℝ) ≤ (h (2 ^ e)).re := by
          rcases hhpm (2 ^ e) (Nat.one_le_pow e 2 (by norm_num)) with h1 | h1 <;> simp [h1]
        rw [← neg_div]
        exact div_le_div_of_nonneg_right hre (by positivity)
    have hsum1 : Summable (fun e : ℕ => -(1 / ((2 : ℝ) ^ σ) ^ e)) := by
      have : (fun e : ℕ => -(1 / ((2 : ℝ) ^ σ) ^ e)) = fun e => -(((2 : ℝ) ^ σ)⁻¹ ^ e) := by
        funext e; rw [one_div, inv_pow]
      rw [this]; exact hgeo_s.neg
    have hsum2 : Summable (fun e : ℕ => if e = 0 then (2 : ℝ) else 0) :=
      summable_of_ne_finset_zero (s := {0}) fun e he => if_neg (by simpa using he)
    have hsum3 : Summable (fun e : ℕ => if e = j₀ then 2 / ((2 : ℝ) ^ σ) ^ j₀ else 0) :=
      summable_of_ne_finset_zero (s := {j₀}) fun e he => if_neg (by simpa using he)
    have hsum_lb : Summable lb := ((hsum1.add hsum2).add hsum3).congr (fun e => (hlb_eq e).symm)
    have htsum_lb : ∑' e : ℕ, lb e =
        -(1 - ((2 : ℝ) ^ σ)⁻¹)⁻¹ + 2 + 2 / ((2 : ℝ) ^ σ) ^ j₀ := by
      rw [tsum_congr hlb_eq, tsum_add (hsum1.add hsum2) hsum3, tsum_add hsum1 hsum2]
      have hts1 : ∑' e : ℕ, -(1 / ((2 : ℝ) ^ σ) ^ e) = -(1 - ((2 : ℝ) ^ σ)⁻¹)⁻¹ := by
        have : (fun e : ℕ => -(1 / ((2 : ℝ) ^ σ) ^ e)) = fun e => -(((2 : ℝ) ^ σ)⁻¹ ^ e) := by
          funext e; rw [one_div, inv_pow]
        rw [this, tsum_neg, tsum_geometric_of_lt_one (by positivity)
          (inv_lt_one_of_one_lt₀ (by linarith))]
      rw [hts1, tsum_ite_eq, tsum_ite_eq]
    have hgeom_lt : (1 - ((2 : ℝ) ^ σ)⁻¹)⁻¹ < 2 := by
      have hhalf : (1 / 2 : ℝ) < 1 - ((2 : ℝ) ^ σ)⁻¹ := by
        have : ((2 : ℝ) ^ σ)⁻¹ < 1 / 2 := by
          rw [inv_lt_comm₀ (by positivity) (by norm_num)]; linarith
        linarith
      calc (1 - ((2 : ℝ) ^ σ)⁻¹)⁻¹ < (1 / 2 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) hhalf
        _ = 2 := by norm_num
    have hle := tsum_le_tsum hlb_le hsum_lb hsum_h
    rw [htsum_lb] at hle
    linarith
  have hpow_le : ((2 : ℝ) ^ σ) ^ j₀ ≤ (2 : ℝ) ^ (2 * j₀) := by
    calc ((2 : ℝ) ^ σ) ^ j₀ ≤ (4 : ℝ) ^ j₀ := pow_le_pow_left₀ h2σ0 h2σ_le j₀
      _ = ((2 : ℝ) ^ 2) ^ j₀ := by norm_num
      _ = (2 : ℝ) ^ (2 * j₀) := by rw [← pow_mul]
  have hsecond : 2 / (2 : ℝ) ^ (2 * j₀) ≤ ∑' e : ℕ, (h (2 ^ e)).re / ((2 : ℝ) ^ σ) ^ e :=
    (div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow_le).trans hsum_low
  calc (1 : ℝ) / (2 : ℝ) ^ (2 * j₀) = (1 / 2) * (2 / (2 : ℝ) ^ (2 * j₀)) := by ring
    _ ≤ (1 - (h 2).re / (2 : ℝ) ^ σ) * ∑' e : ℕ, (h (2 ^ e)).re / ((2 : ℝ) ^ σ) ^ e :=
        mul_le_mul hfirst hsecond (by positivity) (by linarith)

private lemma gErrFactor_three_ge {h : ℕ → ℂ} (hh : IsMultiplicative h)
    (hhpm : ∀ n : ℕ, 1 ≤ n → h n = 1 ∨ h n = -1) {σ : ℝ} (hσ : 1 < σ) :
    (1 : ℝ) / 3 ≤ gErrFactor h 3 σ := by
  rw [gErrFactor_eq_prod hh hhpm Nat.prime_three hσ]
  have h3σ0 : 0 ≤ (3 : ℝ) ^ σ := Real.rpow_nonneg (by norm_num) _
  have h3σ : (3 : ℝ) < (3 : ℝ) ^ σ := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 3) hσ
  have hfirst : (2 : ℝ) / 3 ≤ 1 - (h 3).re / (3 : ℝ) ^ σ := by
    have hre : (h 3).re ≤ 1 := by rcases hhpm 3 (by omega) with h1 | h1 <;> simp [h1]
    have hdiv : (h 3).re / (3 : ℝ) ^ σ ≤ 1 / 3 := by
      calc (h 3).re / (3 : ℝ) ^ σ ≤ 1 / (3 : ℝ) ^ σ :=
            div_le_div_of_nonneg_right hre (by positivity)
        _ ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) h3σ.le
    linarith
  have hsum_h : Summable (fun e : ℕ => (h (3 ^ e)).re / ((3 : ℝ) ^ σ) ^ e) := by
    have hgeo := summable_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ ((3 : ℝ) ^ σ)⁻¹)
      (inv_lt_one_of_one_lt₀ (by linarith))
    refine Summable.of_norm_bounded _ hgeo fun e => ?_
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (pow_nonneg h3σ0 e), div_eq_mul_inv, ← inv_pow]
    have h1 : |(h (3 ^ e)).re| = 1 := by
      rcases hhpm (3 ^ e) (Nat.one_le_pow e 3 (by norm_num)) with h1 | h1 <;> simp [h1]
    rw [h1, one_mul]
  have hgeo_s : Summable (fun e : ℕ => ((3 : ℝ) ^ σ)⁻¹ ^ e) :=
    summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (by linarith))
  have hsecond : (1 : ℝ) / 2 ≤ ∑' e : ℕ, (h (3 ^ e)).re / ((3 : ℝ) ^ σ) ^ e := by
    have hsplit : ∑' e : ℕ, (h (3 ^ e)).re / ((3 : ℝ) ^ σ) ^ e =
        1 + ∑' e : ℕ, (h (3 ^ (e + 1))).re / ((3 : ℝ) ^ σ) ^ (e + 1) := by
      rw [← sum_add_tsum_nat_add 1 hsum_h, Finset.sum_range_one]; simp [hh.1]
    rw [hsplit]
    have htail : |∑' e : ℕ, (h (3 ^ (e + 1))).re / ((3 : ℝ) ^ σ) ^ (e + 1)| ≤ 1 / 2 := by
      have h1 : Summable (fun e : ℕ => ((3 : ℝ) ^ σ)⁻¹ ^ (e + 1)) :=
        (summable_nat_add_iff 1).mpr hgeo_s
      have h2 : ‖∑' e : ℕ, (h (3 ^ (e + 1))).re / ((3 : ℝ) ^ σ) ^ (e + 1)‖ ≤
          ∑' e : ℕ, ((3 : ℝ) ^ σ)⁻¹ ^ (e + 1) := by
        refine (norm_tsum_le_tsum_norm ((summable_nat_add_iff 1).mpr hsum_h).norm).trans ?_
        refine tsum_le_tsum (fun e => ?_) ((summable_nat_add_iff 1).mpr hsum_h).norm h1
        rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (pow_nonneg h3σ0 _), div_eq_mul_inv, ← inv_pow]
        have hre : |(h (3 ^ (e + 1))).re| = 1 := by
          rcases hhpm (3 ^ (e + 1)) (Nat.one_le_pow (e + 1) 3 (by norm_num)) with h1 | h1 <;> simp [h1]
        rw [hre, one_mul]
      rw [Real.norm_eq_abs] at h2
      refine h2.trans ?_
      have h3 : ∑' e : ℕ, ((3 : ℝ) ^ σ)⁻¹ ^ (e + 1) =
          ((3 : ℝ) ^ σ)⁻¹ * (1 - ((3 : ℝ) ^ σ)⁻¹)⁻¹ := by
        have heq : (fun e : ℕ => ((3 : ℝ) ^ σ)⁻¹ ^ (e + 1)) =
            fun e : ℕ => ((3 : ℝ) ^ σ)⁻¹ * ((3 : ℝ) ^ σ)⁻¹ ^ e := by
          funext e; rw [pow_succ']
        rw [heq, tsum_mul_left,
          tsum_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ ((3 : ℝ) ^ σ)⁻¹)
            (inv_lt_one_of_one_lt₀ (by linarith))]
      rw [h3]
      have hinv : ((3 : ℝ) ^ σ)⁻¹ ≤ 1 / 3 := by
        rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
      have hden : (1 - ((3 : ℝ) ^ σ)⁻¹)⁻¹ ≤ 3 / 2 := by
        have : (2 / 3 : ℝ) ≤ 1 - ((3 : ℝ) ^ σ)⁻¹ := by linarith
        calc (1 - ((3 : ℝ) ^ σ)⁻¹)⁻¹ ≤ (2 / 3 : ℝ)⁻¹ := inv_anti₀ (by norm_num) this
          _ = 3 / 2 := by norm_num
      calc ((3 : ℝ) ^ σ)⁻¹ * (1 - ((3 : ℝ) ^ σ)⁻¹)⁻¹ ≤ (1 / 3) * (3 / 2) :=
            mul_le_mul hinv hden (inv_nonneg.mpr (by linarith)) (by norm_num)
        _ = 1 / 2 := by norm_num
    linarith [(abs_le.mp htail).1]
  calc (1 : ℝ) / 3 = (2 / 3) * (1 / 2) := by norm_num
    _ ≤ (1 - (h 3).re / (3 : ℝ) ^ σ) * ∑' e : ℕ, (h (3 ^ e)).re / ((3 : ℝ) ^ σ) ^ e :=
        mul_le_mul hfirst hsecond (by norm_num) (by linarith)

private lemma gErrFactor_ge_five {h : ℕ → ℂ} (hhpm : ∀ n : ℕ, 1 ≤ n → h n = 1 ∨ h n = -1)
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {σ : ℝ} (hσ : 1 < σ) :
    Real.exp (-(8 * ((1 : ℝ) / (p : ℝ) ^ (2 : ℕ)))) ≤ gErrFactor h p σ := by
  have hpR : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
  have hpσ0 : 0 ≤ (p : ℝ) ^ σ := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hpσ : (p : ℝ) ≤ (p : ℝ) ^ σ := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ (p : ℝ)) hσ.le
  have hsum_g := summable_gErrFactor_terms hhpm hp hσ
  have hsplit : gErrFactor h p σ =
      1 + ∑' e : ℕ, (gErr h (p ^ (e + 2))).re / ((p : ℝ) ^ σ) ^ (e + 2) := by
    unfold gErrFactor
    rw [← sum_add_tsum_nat_add 2 hsum_g, Finset.sum_range_succ, Finset.sum_range_one]
    simp [gErr_one, gErr_prime h hp]
  rw [hsplit]
  have htail : |∑' e : ℕ, (gErr h (p ^ (e + 2))).re / ((p : ℝ) ^ σ) ^ (e + 2)| ≤
      4 * ((1 : ℝ) / (p : ℝ) ^ (2 : ℕ)) := by
    have hgeo := summable_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ ((p : ℝ) ^ σ)⁻¹)
      (inv_lt_one_of_one_lt₀ (by linarith))
    have hbd_s : Summable (fun e : ℕ => 2 * (((p : ℝ) ^ σ)⁻¹) ^ (e + 2)) :=
      ((summable_nat_add_iff 2).mpr hgeo).mul_left 2
    have h1 : ‖∑' e : ℕ, (gErr h (p ^ (e + 2))).re / ((p : ℝ) ^ σ) ^ (e + 2)‖ ≤
        ∑' e : ℕ, 2 * (((p : ℝ) ^ σ)⁻¹) ^ (e + 2) := by
      refine (norm_tsum_le_tsum_norm ((summable_nat_add_iff 2).mpr hsum_g).norm).trans ?_
      refine tsum_le_tsum (fun e => ?_) ((summable_nat_add_iff 2).mpr hsum_g).norm hbd_s
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (pow_nonneg hpσ0 _), div_eq_mul_inv, ← inv_pow]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hre : |(gErr h (p ^ (e + 2))).re| ≤ ‖gErr h (p ^ (e + 2))‖ := by
        rw [Complex.norm_eq_abs]; exact Complex.abs_re_le_abs _
      exact hre.trans (norm_gErr_prime_pow_le hhpm hp (by omega))
    rw [Real.norm_eq_abs] at h1
    refine h1.trans ?_
    have h2 : ∑' e : ℕ, 2 * (((p : ℝ) ^ σ)⁻¹) ^ (e + 2) =
        2 * (((p : ℝ) ^ σ)⁻¹) ^ 2 * (1 - ((p : ℝ) ^ σ)⁻¹)⁻¹ := by
      have heq : (fun e : ℕ => 2 * (((p : ℝ) ^ σ)⁻¹) ^ (e + 2)) =
          fun e : ℕ => (2 * (((p : ℝ) ^ σ)⁻¹) ^ 2) * (((p : ℝ) ^ σ)⁻¹) ^ e := by
        funext e; rw [pow_add]; ring
      rw [heq, tsum_mul_left,
        tsum_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ ((p : ℝ) ^ σ)⁻¹)
          (inv_lt_one_of_one_lt₀ (by linarith))]
    rw [h2]
    have hinv : ((p : ℝ) ^ σ)⁻¹ ≤ (p : ℝ)⁻¹ := inv_anti₀ (by linarith) hpσ
    have hden : (1 - ((p : ℝ) ^ σ)⁻¹)⁻¹ ≤ 2 := by
      have : (1 / 2 : ℝ) ≤ 1 - ((p : ℝ) ^ σ)⁻¹ := by
        have : ((p : ℝ) ^ σ)⁻¹ ≤ 1 / 5 := by
          rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
        linarith
      calc (1 - ((p : ℝ) ^ σ)⁻¹)⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) this
        _ = 2 := by norm_num
    have hden0 : 0 ≤ (1 - ((p : ℝ) ^ σ)⁻¹)⁻¹ := by
      have : ((p : ℝ) ^ σ)⁻¹ ≤ 1 / 5 := by
        rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
      exact inv_nonneg.mpr (by linarith)
    calc 2 * (((p : ℝ) ^ σ)⁻¹) ^ 2 * (1 - ((p : ℝ) ^ σ)⁻¹)⁻¹
        ≤ 2 * ((p : ℝ)⁻¹) ^ 2 * 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) hinv 2) (by norm_num)) hden hden0 (by positivity)
      _ = 4 * ((1 : ℝ) / (p : ℝ) ^ (2 : ℕ)) := by rw [inv_pow]; ring
  have hx : 4 * ((1 : ℝ) / (p : ℝ) ^ (2 : ℕ)) ≤ 1 / 2 := by
    have : (25 : ℝ) ≤ (p : ℝ) ^ (2 : ℕ) := by nlinarith
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hexp : Real.exp (-(8 * ((1 : ℝ) / (p : ℝ) ^ (2 : ℕ)))) ≤
      1 - 4 * ((1 : ℝ) / (p : ℝ) ^ (2 : ℕ)) := by
    set x := 4 * ((1 : ℝ) / (p : ℝ) ^ (2 : ℕ))
    have hx0 : 0 ≤ x := by positivity
    have h1 : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
    have h2 : (1 - x) * (1 + 2 * x) ≥ 1 := by nlinarith
    have h3 : Real.exp (-(2 * x)) = (Real.exp (2 * x))⁻¹ := Real.exp_neg (2 * x)
    have h4 : (Real.exp (2 * x))⁻¹ ≤ (1 + 2 * x)⁻¹ := inv_anti₀ (by linarith) h1
    have h5 : (1 + 2 * x)⁻¹ ≤ 1 - x := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      linarith
    have h6 : -(8 * ((1 : ℝ) / (p : ℝ) ^ (2 : ℕ))) = -(2 * x) := by dsimp [x]; ring
    rw [h6, h3]
    exact h4.trans h5
  linarith [(abs_le.mp htail).1]

/-- Finite Euler product identity for `gErr h` over a finite set of primes `S`. -/
private lemma prod_gErrFactor_eq_tsum {h : ℕ → ℂ}
    (hhpm : ∀ n : ℕ, 1 ≤ n → h n = 1 ∨ h n = -1)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) {σ : ℝ} (hσ : 1 < σ) :
    ∏ p ∈ S, gErrFactor h p σ =
      ∑' d : ℕ, if 1 ≤ d ∧ d.primeFactors ⊆ S then (gErr h d).re / (d : ℝ) ^ σ else 0 := by
  have hsum_all : Summable (fun d : ℕ => ‖gErr h d‖ / (d : ℝ) ^ σ) := by
    refine Summable.of_nonneg_of_le (fun d => by positivity) (fun d => ?_)
      (summable_norm_gErr_div hhpm)
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [Real.zero_rpow (by linarith : σ ≠ 0)]
    · exact div_le_div_of_nonneg_left (norm_nonneg _) (by exact_mod_cast hd)
        (by simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd : (1 : ℝ) ≤ d) hσ.le)
  have hsum_sub : ∀ T : Finset ℕ,
      Summable (fun d : ℕ => if 1 ≤ d ∧ d.primeFactors ⊆ T then (gErr h d).re / (d : ℝ) ^ σ else 0) := by
    intro T
    refine Summable.of_norm_bounded _ hsum_all fun d => ?_
    split_ifs
    · rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
      exact div_le_div_of_nonneg_right
        (by rw [Complex.norm_eq_abs]; exact Complex.abs_re_le_abs _)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · rw [norm_zero]; positivity
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    have heq : (fun d : ℕ => if 1 ≤ d ∧ d.primeFactors ⊆ ∅ then (gErr h d).re / (d : ℝ) ^ σ else 0) =
        fun d : ℕ => if d = 1 then (1 : ℝ) else 0 := by
      funext d
      by_cases h1 : d = 1
      · subst h1; simp [gErr_one]
      · rw [if_neg h1, if_neg]
        intro ⟨hd1, hsub⟩
        have hemp := Finset.subset_empty.mp hsub
        have hmem : d.minFac ∈ d.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime h1, Nat.minFac_dvd d, by omega⟩
        rw [hemp] at hmem
        exact Finset.not_mem_empty _ hmem
    rw [heq, tsum_ite_eq]
  | @insert p S hpS ih =>
    have hpp : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hpS, ih hS']
    let f : ℕ → ℝ := fun e => (gErr h (p ^ e)).re / ((p : ℝ) ^ σ) ^ e
    let g : ℕ → ℝ := fun m => if 1 ≤ m ∧ m.primeFactors ⊆ S then (gErr h m).re / (m : ℝ) ^ σ else 0
    have hf : Summable f := summable_gErrFactor_terms hhpm hpp hσ
    have hg : Summable g := hsum_sub S
    have hfg : Summable (fun pair : ℕ × ℕ => f pair.1 * g pair.2) := by
      have hf' : Summable (fun e => ‖f e‖) := hf.norm
      have hg' : Summable (fun m => ‖g m‖) := hg.norm
      exact Summable.of_norm_bounded _
        (hf'.mul_of_nonneg hg' (fun _ => norm_nonneg _) (fun _ => norm_nonneg _))
        (fun pair => by rw [norm_mul])
    have hmul : (∑' e, f e) * (∑' m, g m) = ∑' pair : ℕ × ℕ, f pair.1 * g pair.2 :=
      tsum_mul_tsum hf hg hfg
    change (∑' e, f e) * (∑' m, g m) = _
    rw [hmul]
    let φ : ℕ × ℕ → ℕ := fun pair => p ^ pair.1 * pair.2
    have hφ_eq : ∀ d : ℕ, (if 1 ≤ d ∧ d.primeFactors ⊆ insert p S then
        (gErr h d).re / (d : ℝ) ^ σ else 0) =
        ∑' pair : {pair : ℕ × ℕ // φ pair = d}, f pair.1.1 * g pair.1.2 := by
      intro d
      by_cases hd : 1 ≤ d ∧ d.primeFactors ⊆ insert p S
      · rw [if_pos hd]
        set e₀ := d.factorization p
        set m₀ := d / p ^ e₀
        have hpe_dvd : p ^ e₀ ∣ d := Nat.ordProj_dvd d p
        have hmul₀ : p ^ e₀ * m₀ = d := Nat.mul_div_cancel' hpe_dvd
        have hm₀1 : 1 ≤ m₀ := Nat.div_pos (Nat.le_of_dvd hd.1 hpe_dvd) (Nat.one_le_pow _ _ hpp.pos)
        have hpm₀ : ¬ p ∣ m₀ := by
          intro hdiv
          have h1 : p ^ (e₀ + 1) ∣ d := by rw [pow_succ, ← hmul₀]; exact mul_dvd_mul_left _ hdiv
          have h2 := (Nat.Prime.pow_dvd_iff_le_factorization hpp (by omega)).mp h1
          omega
        have hm₀S : m₀.primeFactors ⊆ S := by
          intro q hq
          have hq_mem : q ∈ d.primeFactors := by
            rw [Nat.mem_primeFactors] at hq ⊢
            exact ⟨hq.1, hq.2.1.trans ⟨p ^ e₀, by rw [mul_comm, hmul₀]⟩, by omega⟩
          have hq_ne : q ≠ p := fun heq => hpm₀ (heq ▸ Nat.dvd_of_mem_primeFactors hq)
          exact Finset.mem_of_mem_insert_of_ne (hd.2 hq_mem) hq_ne
        let x₀ : {pair : ℕ × ℕ // φ pair = d} := ⟨(e₀, m₀), hmul₀⟩
        rw [tsum_eq_single x₀]
        · dsimp only [x₀, f, g]
          rw [if_pos ⟨hm₀1, hm₀S⟩]
          have hcop : Nat.Coprime (p ^ e₀) m₀ :=
            Nat.Coprime.pow_left e₀ ((Nat.Prime.coprime_iff_not_dvd hpp).mpr hpm₀)
          have hre_mul : (gErr h d).re = (gErr h (p ^ e₀)).re * (gErr h m₀).re := by
            rw [← hmul₀, (gErr_isMultiplicative h).2 _ _ (Nat.one_le_pow _ _ hpp.pos) hm₀1 hcop,
              Complex.mul_re, gErr_im_eq_zero hhpm, gErr_im_eq_zero hhpm, mul_zero, sub_zero]
          have hrpow : (d : ℝ) ^ σ = ((p : ℝ) ^ σ) ^ e₀ * (m₀ : ℝ) ^ σ := by
            rw [← hmul₀, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity),
              Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
              mul_comm (e₀ : ℝ) σ, Real.rpow_mul (by positivity), Real.rpow_natCast]
          rw [hre_mul, hrpow, mul_div_mul_comm]
        · intro ⟨⟨e, m⟩, hφ⟩ hne
          dsimp only [f, g]
          by_cases hm : 1 ≤ m ∧ m.primeFactors ⊆ S
          · exfalso
            apply hne
            apply Subtype.ext
            dsimp only [φ] at hφ
            have hpm : ¬ p ∣ m := fun hdiv =>
              hpS (hm.2 (Nat.mem_primeFactors.mpr ⟨hpp, hdiv, by omega⟩))
            have he_eq : e = e₀ := by
              have hadd := congrArg (fun fn : ℕ →₀ ℕ => fn p)
                (Nat.factorization_mul (pow_ne_zero e hpp.ne_zero) (by omega : m ≠ 0))
              dsimp only at hadd
              rw [hφ, Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply,
                Nat.Prime.factorization_self hpp, smul_eq_mul, mul_one,
                Nat.factorization_eq_zero_of_not_dvd hpm, add_zero] at hadd
              exact hadd.symm
            subst he_eq
            have hm_eq : m = m₀ := by
              have : p ^ e₀ * m = p ^ e₀ * m₀ := hφ.trans hmul₀.symm
              exact mul_left_cancel₀ (pow_ne_zero e₀ hpp.ne_zero) this
            subst hm_eq
            rfl
          · rw [if_neg hm, mul_zero]
      · rw [if_neg hd]
        symm
        have hzero : (fun pair : {pair : ℕ × ℕ // φ pair = d} => f pair.1.1 * g pair.1.2) =
            fun _ => 0 := by
          ext ⟨⟨e, m⟩, hφ⟩
          dsimp only [f, g]
          by_cases hm : 1 ≤ m ∧ m.primeFactors ⊆ S
          · exfalso
            apply hd
            dsimp only [φ] at hφ
            have hd1 : 1 ≤ d := by
              rw [← hφ]; exact Nat.mul_pos (Nat.one_le_pow _ _ hpp.pos) hm.1
            refine ⟨hd1, fun q hq => ?_⟩
            rw [← hφ, Nat.mem_primeFactors] at hq
            rcases hq.1.dvd_mul.mp hq.2.1 with hqp | hqm
            · have : q = p := (Nat.prime_dvd_prime_iff_eq hq.1 hpp).mp (hq.1.dvd_of_dvd_pow hqp)
              rw [this]; exact Finset.mem_insert_self p S
            · exact Finset.mem_insert_of_mem (hm.2 (Nat.mem_primeFactors.mpr ⟨hq.1, hqm, by omega⟩))
          · rw [if_neg hm, mul_zero]
        rw [hzero, tsum_zero]
    rw [tsum_congr hφ_eq]
    rw [← (Equiv.sigmaFiberEquiv φ).tsum_eq (fun pair : ℕ × ℕ => f pair.1 * g pair.2)]
    exact tsum_sigma' (fun d => hfg.comp_injective Subtype.val_injective)
      (hfg.comp_injective (Equiv.sigmaFiberEquiv φ).injective)

/-- Uniform positive lower bound on `∑' d, (gErr h d).re / d^σ` for `1 < σ ≤ 2`. -/
lemma gErr_tsum_re_lower {h : ℕ → ℂ} (hh : IsMultiplicative h)
    (hhpm : ∀ n : ℕ, 1 ≤ n → h n = 1 ∨ h n = -1)
    {j₀ : ℕ} (hj₀ : 1 ≤ j₀) (h2j : h (2 ^ j₀) = 1) :
    ∃ c_G : ℝ, 0 < c_G ∧ ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
      c_G ≤ ∑' d : ℕ, (gErr h d).re / (d : ℝ) ^ σ := by
  have hinv2 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ (2 : ℕ)) :=
    (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
  set c_G : ℝ := ((1 : ℝ) / (2 : ℝ) ^ (2 * j₀)) * (1 / 3) *
    Real.exp (-(8 * ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (2 : ℕ)))
  have hcG : 0 < c_G := by positivity
  refine ⟨c_G, hcG, fun σ hσ hσ2 => ?_⟩
  have hsum_abs : Summable (fun d : ℕ => ‖gErr h d‖ / (d : ℝ)) := summable_norm_gErr_div hhpm
  have hsum_σ : Summable (fun d : ℕ => (gErr h d).re / (d : ℝ) ^ σ) := by
    refine Summable.of_norm_bounded _ hsum_abs fun d => ?_
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [Real.zero_rpow (by linarith : σ ≠ 0)]
    · rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
      refine div_le_div₀ (norm_nonneg _)
        (by rw [Complex.norm_eq_abs]; exact Complex.abs_re_le_abs _)
        (by exact_mod_cast hd) ?_
      simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd : (1 : ℝ) ≤ d) hσ.le
  have hbound : ∀ N : ℕ, 3 ≤ N →
      c_G ≤ (∑' d : ℕ, (gErr h d).re / (d : ℝ) ^ σ) +
        ∑' d : ℕ, if N < d then ‖gErr h d‖ / (d : ℝ) else 0 := by
    intro N hN
    set S : Finset ℕ := (Finset.Icc 2 N).filter Nat.Prime
    have hS : ∀ p ∈ S, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
    have h2S : 2 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, Nat.prime_two⟩
    have h3S : 3 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hN⟩, Nat.prime_three⟩
    set S₅ : Finset ℕ := (S.erase 2).erase 3
    have hprod_split : ∏ p ∈ S, gErrFactor h p σ =
        gErrFactor h 2 σ * (gErrFactor h 3 σ * ∏ p ∈ S₅, gErrFactor h p σ) := by
      have h3e : 3 ∈ S.erase 2 := Finset.mem_erase.mpr ⟨by norm_num, h3S⟩
      rw [← Finset.mul_prod_erase S _ h2S, ← Finset.mul_prod_erase (S.erase 2) _ h3e]
    have hS5_ge : Real.exp (-(8 * ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (2 : ℕ))) ≤
        ∏ p ∈ S₅, gErrFactor h p σ := by
      have hpt : ∀ p ∈ S₅, Real.exp (-(8 * ((1 : ℝ) / (p : ℝ) ^ (2 : ℕ)))) ≤ gErrFactor h p σ := by
        intro p hp
        have hp3 : p ≠ 3 := (Finset.mem_erase.mp hp).1
        have hp2 : p ≠ 2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
        have hpp : p.Prime := hS p (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))
        have hp5 : 5 ≤ p := by
          have := hpp.two_le
          by_contra hlt
          have : p = 4 := by omega
          subst this; norm_num at hpp
        exact gErrFactor_ge_five hhpm hpp hp5 hσ
      calc Real.exp (-(8 * ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (2 : ℕ)))
          ≤ Real.exp (-(8 * ∑ p ∈ S₅, (1 : ℝ) / (p : ℝ) ^ (2 : ℕ))) := by
            refine Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
            exact sum_le_tsum S₅ (fun _ _ => by positivity) hinv2
        _ = ∏ p ∈ S₅, Real.exp (-(8 * ((1 : ℝ) / (p : ℝ) ^ (2 : ℕ)))) := by
            rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum]
        _ ≤ ∏ p ∈ S₅, gErrFactor h p σ :=
            Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) hpt
    have hprod_ge : c_G ≤ ∏ p ∈ S, gErrFactor h p σ := by
      rw [hprod_split]
      have h2 := gErrFactor_two_ge hh hhpm hj₀ h2j hσ hσ2
      have h3 := gErrFactor_three_ge hh hhpm hσ
      have h2_0 : 0 ≤ gErrFactor h 2 σ := le_trans (by positivity) h2
      dsimp only [c_G]
      rw [mul_assoc]
      exact mul_le_mul h2 (mul_le_mul h3 hS5_ge (Real.exp_pos _).le (by linarith))
        (by positivity) h2_0
    rw [prod_gErrFactor_eq_tsum hhpm S hS hσ] at hprod_ge
    have hsum_S : Summable (fun d : ℕ =>
        if 1 ≤ d ∧ d.primeFactors ⊆ S then (gErr h d).re / (d : ℝ) ^ σ else 0) := by
      refine Summable.of_norm_bounded _ hsum_abs fun d => ?_
      split_ifs with hd
      · rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
        refine div_le_div₀ (norm_nonneg _)
          (by rw [Complex.norm_eq_abs]; exact Complex.abs_re_le_abs _)
          (by exact_mod_cast hd.1) ?_
        simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd.1 : (1 : ℝ) ≤ d) hσ.le
      · rw [norm_zero]; positivity
    have hsum_tail : Summable (fun d : ℕ => if N < d then ‖gErr h d‖ / (d : ℝ) else 0) :=
      Summable.of_nonneg_of_le (fun d => by split_ifs <;> positivity)
        (fun d => by split_ifs; exacts [le_rfl, by positivity]) hsum_abs
    have hdiff : (∑' d : ℕ, if 1 ≤ d ∧ d.primeFactors ⊆ S then (gErr h d).re / (d : ℝ) ^ σ else 0) -
        (∑' d : ℕ, (gErr h d).re / (d : ℝ) ^ σ) ≤
        ∑' d : ℕ, if N < d then ‖gErr h d‖ / (d : ℝ) else 0 := by
      rw [← tsum_sub hsum_S hsum_σ]
      refine tsum_le_tsum (fun d => ?_) (hsum_S.sub hsum_σ) hsum_tail
      by_cases hd : 1 ≤ d ∧ d.primeFactors ⊆ S
      · rw [if_pos hd, sub_self]; split_ifs <;> positivity
      · rw [if_neg hd, zero_sub]
        rcases Nat.eq_zero_or_pos d with rfl | hd1
        · simp [Real.zero_rpow (by linarith : σ ≠ 0)]
        · have hNd : N < d := by
            by_contra hle
            apply hd
            refine ⟨hd1, fun p hp => ?_⟩
            rw [Nat.mem_primeFactors] at hp
            exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.1.two_le,
              (Nat.le_of_dvd hd1 hp.2.1).trans (by omega)⟩, hp.1⟩
          rw [if_pos hNd]
          have h1 : -((gErr h d).re / (d : ℝ) ^ σ) ≤ |(gErr h d).re| / (d : ℝ) ^ σ := by
            rw [← neg_div]
            exact div_le_div_of_nonneg_right (neg_le_abs _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          refine h1.trans (div_le_div₀ (norm_nonneg _)
            (by rw [Complex.norm_eq_abs]; exact Complex.abs_re_le_abs _)
            (by exact_mod_cast hd1) ?_)
          simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd1 : (1 : ℝ) ≤ d) hσ.le
    linarith
  have htend : Filter.Tendsto (fun N : ℕ =>
      (∑' d : ℕ, (gErr h d).re / (d : ℝ) ^ σ) +
        ∑' d : ℕ, if N < d then ‖gErr h d‖ / (d : ℝ) else 0)
      Filter.atTop (nhds ((∑' d : ℕ, (gErr h d).re / (d : ℝ) ^ σ) + 0)) := by
    refine Filter.Tendsto.const_add _ ?_
    have heq : (fun N : ℕ => ∑' d : ℕ, if N < d then ‖gErr h d‖ / (d : ℝ) else 0) =
        fun N : ℕ => (∑' d : ℕ, ‖gErr h d‖ / (d : ℝ)) -
          ∑ d ∈ Finset.range (N + 1), ‖gErr h d‖ / (d : ℝ) := by
      funext N
      have h1 := sum_add_tsum_nat_add (N + 1) hsum_abs
      have hsum_tN : Summable (fun d : ℕ => if N < d then ‖gErr h d‖ / (d : ℝ) else 0) :=
        Summable.of_nonneg_of_le (fun d => by split_ifs <;> positivity)
          (fun d => by split_ifs; exacts [le_rfl, by positivity]) hsum_abs
      have h2 : (∑' d : ℕ, if N < d then ‖gErr h d‖ / (d : ℝ) else 0) =
          ∑' k : ℕ, ‖gErr h (k + (N + 1))‖ / ((k + (N + 1) : ℕ) : ℝ) := by
        have hsplit := sum_add_tsum_nat_add (N + 1) hsum_tN
        rw [← hsplit]
        have hzero : ∑ d ∈ Finset.range (N + 1),
            (if N < d then ‖gErr h d‖ / (d : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun d hd => if_neg (by rw [Finset.mem_range] at hd; omega)
        rw [hzero, zero_add]
        refine tsum_congr fun k => if_pos (by omega)
      linarith
    rw [heq]
    have hlim : Filter.Tendsto (fun N : ℕ => ∑ d ∈ Finset.range (N + 1), ‖gErr h d‖ / (d : ℝ))
        Filter.atTop (nhds (∑' d : ℕ, ‖gErr h d‖ / (d : ℝ))) :=
      (hsum_abs.hasSum.tendsto_sum_nat).comp (Filter.tendsto_add_atTop_nat 1)
    simpa [sub_self] using Filter.Tendsto.const_sub (∑' d : ℕ, ‖gErr h d‖ / (d : ℝ)) hlim
  rw [add_zero] at htend
  exact ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨3, hbound⟩)

/-! ### Convolution formula for `classSum` and main equidistribution theorem -/

set_option maxHeartbeats 600000 in
/-- `classSum h X r b` expressed as a `gErr h`-weighted average of `classSum (ofPrimes h) X r`. -/
private lemma classSum_conv_eq {h : ℕ → ℂ} (hh : IsMultiplicative h)
    (hhpm : ∀ n : ℕ, 1 ≤ n → h n = 1 ∨ h n = -1)
    {r₀ r : ℕ} (hr : 1 ≤ r)
    (hhr : ∀ p : ℕ, p.Prime → p ∣ r₀ → ∀ j : ℕ, 1 ≤ j → h (p ^ j) = 1)
    (hr_primes : ∀ p : ℕ, p.Prime → p ∣ r → p ∣ r₀)
    {X : ℝ} (hX : 3 ≤ X) (b : ℕ) :
    classSum h X r b =
      ∑' d : ℕ, (gErr h d / (((d : ℝ) ^ (1 + 1 / Real.log X) : ℝ) : ℂ)) *
        classSum (ofPrimes h) X r (b * ZMod.val ((d : ZMod r)⁻¹)) := by
  haveI : NeZero r := ⟨by omega⟩
  set σ : ℝ := 1 + 1 / Real.log X
  have hlog : 0 < Real.log X := Real.log_pos (by linarith)
  have hσ : 1 < σ := by dsimp only [σ]; linarith [one_div_pos.mpr hlog]
  have hσ0 : σ ≠ 0 := by linarith
  have hnorm_h : ∀ n : ℕ, 1 ≤ n → ‖h n‖ = 1 := fun n hn => by
    rcases hhpm n hn with h1 | h1 <;> simp [h1]
  have hnorm_cm : ∀ n : ℕ, 1 ≤ n → ‖ofPrimes h n‖ = 1 := fun n hn =>
    ofPrimes_norm_one (fun p hp => hnorm_h p hp.one_le) hn
  have hsum_rpow : Summable (fun n : ℕ => 1 / (n : ℝ) ^ σ) :=
    Real.summable_one_div_nat_rpow.mpr hσ
  have hsum_g : Summable (fun d : ℕ => ‖gErr h d‖ / (d : ℝ) ^ σ) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun d => ?_)
      (summable_norm_gErr_div hhpm)
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [Real.zero_rpow hσ0]
    · exact div_le_div_of_nonneg_left (norm_nonneg _) (by exact_mod_cast hd)
        (by simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd : (1 : ℝ) ≤ d) hσ.le)
  let F : ℕ × ℕ → ℂ := fun pair =>
    if 1 ≤ pair.1 ∧ 1 ≤ pair.2 ∧ (pair.1 * pair.2) % r = b % r then
      (gErr h pair.1 / (((pair.1 : ℝ) ^ σ : ℝ) : ℂ)) *
        (ofPrimes h pair.2 / (((pair.2 : ℝ) ^ σ : ℝ) : ℂ))
    else 0
  have hF_sum : Summable F := by
    have hprod : Summable (fun pair : ℕ × ℕ =>
        (‖gErr h pair.1‖ / (pair.1 : ℝ) ^ σ) * (1 / (pair.2 : ℝ) ^ σ)) :=
      hsum_g.mul_of_nonneg hsum_rpow (fun _ => by positivity) (fun _ => by positivity)
    refine Summable.of_norm_bounded _ hprod fun ⟨d, m⟩ => ?_
    dsimp only [F]
    split_ifs with hcond
    · rw [norm_mul, norm_div, norm_div, hnorm_cm m hcond.2.1,
        Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
        Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    · rw [norm_zero]; positivity
  have hRHS : (∑' d : ℕ, (gErr h d / (((d : ℝ) ^ σ : ℝ) : ℂ)) *
        classSum (ofPrimes h) X r (b * ZMod.val ((d : ZMod r)⁻¹))) =
      ∑' pair : ℕ × ℕ, F pair := by
    rw [tsum_prod' hF_sum (fun d => hF_sum.comp_injective (fun a b h => by simpa using h))]
    refine tsum_congr fun d => ?_
    rcases Nat.eq_zero_or_pos d with rfl | hd1
    · simp [Real.zero_rpow hσ0, F]
    · by_cases hcop : Nat.Coprime d r
      · unfold classSum
        rw [← tsum_mul_left]
        refine tsum_congr fun m => ?_
        dsimp only [F]
        rcases Nat.eq_zero_or_pos m with rfl | hm1
        · have hσ0' : (1 : ℝ) + (Real.log X)⁻¹ ≠ 0 := by positivity
          simp [Real.zero_rpow hσ0, Real.zero_rpow hσ0']
        · have hmod_iff : (d * m) % r = b % r ↔ m % r = (b * ZMod.val ((d : ZMod r)⁻¹)) % r := by
            have hu : IsUnit (d : ZMod r) := (ZMod.isUnit_iff_coprime d r).mpr hcop
            have hinv : (d : ZMod r) * (d : ZMod r)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hu
            have h1 : (d * m) % r = b % r ↔ ((d * m : ℕ) : ZMod r) = (b : ZMod r) :=
              (ZMod.natCast_eq_natCast_iff' (d * m) b r).symm
            have h2 : m % r = (b * ZMod.val ((d : ZMod r)⁻¹)) % r ↔
                (m : ZMod r) = ((b * ZMod.val ((d : ZMod r)⁻¹) : ℕ) : ZMod r) :=
              (ZMod.natCast_eq_natCast_iff' m _ r).symm
            rw [h1, h2, Nat.cast_mul, Nat.cast_mul, ZMod.natCast_zmod_val]
            constructor
            · intro hdm
              calc (m : ZMod r) = 1 * (m : ZMod r) := (one_mul _).symm
                _ = ((d : ZMod r)⁻¹ * (d : ZMod r)) * (m : ZMod r) := by
                    rw [mul_comm (d : ZMod r)⁻¹, hinv]
                _ = (d : ZMod r)⁻¹ * ((d : ZMod r) * (m : ZMod r)) := by ring
                _ = (d : ZMod r)⁻¹ * (b : ZMod r) := by rw [hdm]
                _ = (b : ZMod r) * (d : ZMod r)⁻¹ := mul_comm _ _
            · intro hm_eq
              calc (d : ZMod r) * (m : ZMod r)
                  = (d : ZMod r) * ((b : ZMod r) * (d : ZMod r)⁻¹) := by rw [hm_eq]
                _ = (b : ZMod r) * ((d : ZMod r) * (d : ZMod r)⁻¹) := by ring
                _ = (b : ZMod r) := by rw [hinv, mul_one]
          by_cases hcond : (d * m) % r = b % r
          · rw [if_pos (hmod_iff.mp hcond), if_pos ⟨hd1, hm1, hcond⟩]
          · rw [if_neg (mt hmod_iff.mpr hcond), mul_zero,
              if_neg (fun hc => hcond hc.2.2)]
      · have hnc₀ : ¬ Nat.Coprime d r₀ := by
          intro hc
          apply hcop
          refine Nat.coprime_of_dvd fun p hp hpd hpr => ?_
          exact hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hpd (hr_primes p hp hpr))
        rw [gErr_eq_zero_of_not_coprime hhr hd1 hnc₀, zero_div, zero_mul]
        have hzero : (fun m : ℕ => F (d, m)) = fun _ => 0 := by
          ext m
          dsimp only [F]
          split_ifs
          · rw [gErr_eq_zero_of_not_coprime hhr hd1 hnc₀, zero_div, zero_mul]
          · rfl
        rw [hzero, tsum_zero]
  rw [hRHS]
  let φ : ℕ × ℕ → ℕ := fun pair => pair.1 * pair.2
  have hfib_sum : (∑' pair : ℕ × ℕ, F pair) =
      ∑' n : ℕ, ∑' x : {pair : ℕ × ℕ // φ pair = n}, F x.1 := by
    rw [← (Equiv.sigmaFiberEquiv φ).tsum_eq F]
    exact tsum_sigma' (fun n => hF_sum.comp_injective Subtype.val_injective)
      (hF_sum.comp_injective (Equiv.sigmaFiberEquiv φ).injective)
  rw [hfib_sum]
  unfold classSum
  refine tsum_congr fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · have hσ0' : (1 : ℝ) + 1 / Real.log X ≠ 0 := by positivity
    simp only [Nat.cast_zero, Real.zero_rpow hσ0', Complex.ofReal_zero, div_zero, ite_self]
    have hzero : (fun x : {pair : ℕ × ℕ // φ pair = 0} => F x.1) = fun _ => 0 := by
      ext ⟨⟨d, m⟩, hφ⟩
      dsimp only [F, φ] at hφ ⊢
      rw [if_neg]
      intro ⟨hd1, hm1, _⟩
      have := Nat.mul_pos hd1 hm1
      omega
    rw [hzero, tsum_zero]
  · by_cases hmod : n % r = b % r
    · rw [if_pos hmod, h_eq_conv_gErr hh hn1, Finset.sum_div]
      have hfib : (∑' x : {pair : ℕ × ℕ // φ pair = n}, F x.1) =
          ∑ d ∈ n.divisors, gErr h d * ofPrimes h (n / d) / (((n : ℝ) ^ σ : ℝ) : ℂ) := by
        let S_fib : Finset {pair : ℕ × ℕ // φ pair = n} :=
          n.divisors.attach.map
            ⟨fun d => ⟨(d.1, n / d.1), Nat.mul_div_cancel' (Nat.mem_divisors.mp d.2).1⟩,
             fun a b hab => by
               have := congrArg (fun x : {pair : ℕ × ℕ // φ pair = n} => x.1.1) hab
               exact Subtype.ext this⟩
        rw [tsum_eq_sum (s := S_fib)]
        · rw [Finset.sum_map, ← Finset.sum_attach n.divisors]
          refine Finset.sum_congr rfl fun d _ => ?_
          dsimp only [Function.Embedding.coeFn_mk, F]
          have hd_dvd := (Nat.mem_divisors.mp d.2).1
          have hd1 : 1 ≤ d.1 := Nat.pos_of_ne_zero fun h0 => by
            rw [h0, zero_dvd_iff] at hd_dvd; omega
          have hm1 : 1 ≤ n / d.1 := Nat.div_pos (Nat.le_of_dvd hn1 hd_dvd) hd1
          have hmul : d.1 * (n / d.1) = n := Nat.mul_div_cancel' hd_dvd
          rw [if_pos ⟨hd1, hm1, by rw [hmul]; exact hmod⟩]
          have hrpow : (((n : ℝ) ^ σ : ℝ) : ℂ) =
              (((d.1 : ℝ) ^ σ : ℝ) : ℂ) * ((((n / d.1 : ℕ) : ℝ) ^ σ : ℝ) : ℂ) := by
            rw [← Complex.ofReal_mul, ← Real.mul_rpow (by positivity) (by positivity),
              ← Nat.cast_mul, hmul]
          rw [hrpow, div_mul_div_comm]
        · intro ⟨⟨d, m⟩, hφ⟩ hnot
          dsimp only [F]
          split_ifs with hcond
          · exfalso
            apply hnot
            dsimp only [S_fib, φ] at hφ ⊢
            have hd_mem : d ∈ n.divisors := Nat.mem_divisors.mpr ⟨⟨m, hφ.symm⟩, by omega⟩
            refine Finset.mem_map.mpr ⟨⟨d, hd_mem⟩, Finset.mem_attach _ _, ?_⟩
            apply Subtype.ext
            dsimp only [Function.Embedding.coeFn_mk]
            ext
            · rfl
            · dsimp only; rw [← hφ, Nat.mul_div_cancel_left _ hcond.1]
          · rfl
      exact hfib.symm
    · rw [if_neg hmod]
      have hzero : (fun x : {pair : ℕ × ℕ // φ pair = n} => F x.1) = fun _ => 0 := by
        ext ⟨⟨d, m⟩, hφ⟩
        dsimp only [F, φ] at hφ ⊢
        rw [if_neg]
        intro hcond
        exact hmod (hφ ▸ hcond.2.2)
      rw [hzero, tsum_zero]

/-- Equidistribution of a multiplicative `{-1, +1}`-valued function `h` in residue classes
mod `r ∣ r₀ ^ k`. -/
theorem mul_equidistribution
    {h : ℕ → ℂ} (hh : IsMultiplicative h)
    (hhpm : ∀ n : ℕ, 1 ≤ n → h n = 1 ∨ h n = -1)
    {r₀ : ℕ} [NeZero r₀]
    (hhr : ∀ p : ℕ, p.Prime → p ∣ r₀ → ∀ j : ℕ, 1 ≤ j → h (p ^ j) = 1)
    {j₀ : ℕ} (hj₀ : 1 ≤ j₀) (h2j : h (2 ^ j₀) = 1)
    (hsumm : Summable (fun p : ℕ => if p.Prime then (1 - (h p).re) / (p : ℝ) else 0)) :
    ∃ K₁ : ℝ, 0 < K₁ ∧
      ∀ k : ℕ, 1 ≤ k →
        ∃ K₂ K₃ : ℝ, 0 ≤ K₂ ∧ 0 ≤ K₃ ∧
          ∀ X : ℝ, 3 ≤ X →
            (∀ r : ℕ, r ∣ r₀ ^ k → ∀ b : ℕ,
              ‖classSum h X r b - Complex.ofReal ((1 : ℝ) / (r : ℝ)) * classSum h X 1 1‖ ≤
                K₂ * Real.exp (K₃ * Real.sqrt (Real.log (Real.log X)))) ∧
            K₁ * Real.log X ≤ ‖classSum h X 1 1‖ := by
  have hnorm_h : ∀ n : ℕ, 1 ≤ n → ‖h n‖ = 1 := fun n hn => by
    rcases hhpm n hn with h1 | h1 <;> simp [h1]
  set h_cm : ℕ → ℂ := ofPrimes h
  have hcm_cm : IsCompletelyMultiplicative h_cm := ofPrimes_isCompletelyMultiplicative h
  have hcm_norm : ∀ n : ℕ, 1 ≤ n → ‖h_cm n‖ = 1 := fun n hn =>
    ofPrimes_norm_one (fun p hp => hnorm_h p hp.one_le) hn
  have hhFac_eq : ∀ n : ℕ, 1 ≤ n → hFac h_cm (1 : DirichletCharacter ℂ r₀) 0 n = h_cm n := by
    refine cm_ext (hFac_isCompletelyMultiplicative _ _ _) hcm_cm fun p hp => ?_
    by_cases hpr : p ∣ r₀
    · rw [hFac_prime_of_dvd _ _ hpr]
      dsimp only [h_cm]
      rw [ofPrimes_prime hp, show h p = h (p ^ 1) by rw [pow_one], hhr p hp hpr 1 le_rfl]
    · rw [hFac_prime_of_not_dvd _ _ hpr hp]
      have hu : IsUnit (p : ZMod r₀) :=
        (ZMod.isUnit_iff_coprime p r₀).mpr ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpr)
      rw [MulChar.one_apply hu, map_one, mul_one]
      simp
  have hclass_eq : ∀ X r b, 3 ≤ X →
      classSum (hFac h_cm (1 : DirichletCharacter ℂ r₀) 0) X r b = classSum h_cm X r b := by
    intro X r b hX
    have hσ0 : 1 + 1 / Real.log X ≠ 0 := by
      have : 0 < Real.log X := Real.log_pos (by linarith); positivity
    unfold classSum
    refine tsum_congr fun n => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Nat.cast_zero, Real.zero_rpow hσ0, Complex.ofReal_zero, div_zero, ite_self]
    · split_ifs
      · rw [hhFac_eq n hn]
      · rfl
  set A : ℝ := max 1 (∑' p : ℕ, if p.Prime then (1 - (h p).re) / (p : ℝ) else 0)
  have hA : 1 ≤ A := le_max_left _ _
  have hpret : ∀ X : ℝ, pret1 (hFac h_cm (1 : DirichletCharacter ℂ r₀) 0) X ≤ A := by
    intro X
    refine le_trans ?_ (le_max_right 1 _)
    unfold pret1
    have heq : ∑ p ∈ primesTo X, (1 - (hFac h_cm (1 : DirichletCharacter ℂ r₀) 0 p).re) / (p : ℝ) =
        ∑ p ∈ primesTo X, if p.Prime then (1 - (h p).re) / (p : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpp := (mem_primesTo hp).1
      rw [if_pos hpp, hhFac_eq p hpp.one_le]
      dsimp only [h_cm]
      rw [ofPrimes_prime hpp]
    rw [heq]
    refine sum_le_tsum (primesTo X) (fun p _ => ?_) hsumm
    split_ifs with hpp
    · have hre : (h p).re ≤ 1 := by rcases hhpm p hpp.one_le with h1 | h1 <;> simp [h1]
      exact div_nonneg (by linarith) (Nat.cast_nonneg _)
    · exact le_rfl
  obtain ⟨K₁_cm, hK₁_cm, heq_unif⟩ := equidistribution_uniform A hA
  obtain ⟨c_G, hcG, hcG_spec⟩ := gErr_tsum_re_lower hh hhpm hj₀ h2j
  set M_G : ℝ := ∑' d : ℕ, ‖gErr h d‖ / (d : ℝ)
  have hMG : 0 ≤ M_G := tsum_nonneg fun _ => by positivity
  refine ⟨c_G * K₁_cm, mul_pos hcG hK₁_cm, fun k hk => ?_⟩
  obtain ⟨K₂_cm, K₃_cm, hK₂_cm, hK₃_cm, hcm_spec⟩ := heq_unif r₀ k hk
  refine ⟨M_G * K₂_cm, K₃_cm, mul_nonneg hMG hK₂_cm, hK₃_cm, fun X hX => ?_⟩
  have ⟨hcm_err, hcm_low⟩ := hcm_spec h_cm hcm_cm hcm_norm (1 : DirichletCharacter ℂ r₀) 0 X hX
    (hpret X)
  set σ : ℝ := 1 + 1 / Real.log X
  have hlog_ge : 1 ≤ Real.log X := by
    have : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) (this.trans hX)
    rwa [Real.log_exp] at this
  have hσ : 1 < σ := by dsimp only [σ]; linarith [one_div_pos.mpr (by linarith : 0 < Real.log X)]
  have hσ2 : σ ≤ 2 := by
    dsimp only [σ]
    have : 1 / Real.log X ≤ 1 := div_le_one_of_le₀ hlog_ge (by linarith)
    linarith
  have hσ0 : σ ≠ 0 := by linarith
  have hsum_g : Summable (fun d : ℕ => ‖gErr h d‖ / (d : ℝ) ^ σ) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun d => ?_)
      (summable_norm_gErr_div hhpm)
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [Real.zero_rpow hσ0]
    · exact div_le_div_of_nonneg_left (norm_nonneg _) (by exact_mod_cast hd)
        (by simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd : (1 : ℝ) ≤ d) hσ.le)
  have hsum_gC : Summable (fun d : ℕ => gErr h d / (((d : ℝ) ^ σ : ℝ) : ℂ)) := by
    refine Summable.of_norm_bounded _ hsum_g fun d => ?_
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  have hclass1 : classSum h X 1 1 =
      (∑' d : ℕ, gErr h d / (((d : ℝ) ^ σ : ℝ) : ℂ)) * classSum h_cm X 1 1 := by
    have hc1 := classSum_conv_eq hh hhpm (r₀ := r₀) (r := 1) le_rfl hhr
      (fun p hp h1 => absurd h1 hp.not_dvd_one) hX 1
    rw [hc1]
    have h1 : ∀ d : ℕ, classSum (ofPrimes h) X 1 (1 * ZMod.val ((d : ZMod 1)⁻¹)) =
        classSum (ofPrimes h) X 1 1 := by
      intro d; unfold classSum; congr 1; ext n; simp [Nat.mod_one]
    simp_rw [h1, tsum_mul_right]
    rfl
  constructor
  · intro r hr b
    have hr0 : 1 ≤ r := Nat.pos_of_dvd_of_pos hr (pow_pos (Nat.pos_of_ne_zero (NeZero.ne r₀)) k)
    have hr_primes : ∀ p : ℕ, p.Prime → p ∣ r → p ∣ r₀ := fun p hp hpr =>
      hp.dvd_of_dvd_pow (hpr.trans hr)
    have hconv := classSum_conv_eq hh hhpm hr0 hhr hr_primes hX b
    rw [hconv, hclass1]
    have hsub_eq :
        (∑' d : ℕ, (gErr h d / (((d : ℝ) ^ σ : ℝ) : ℂ)) *
            classSum h_cm X r (b * ZMod.val ((d : ZMod r)⁻¹))) -
          Complex.ofReal ((1 : ℝ) / (r : ℝ)) *
            ((∑' d : ℕ, gErr h d / (((d : ℝ) ^ σ : ℝ) : ℂ)) * classSum h_cm X 1 1) =
        ∑' d : ℕ, (gErr h d / (((d : ℝ) ^ σ : ℝ) : ℂ)) *
          (classSum h_cm X r (b * ZMod.val ((d : ZMod r)⁻¹)) -
            Complex.ofReal ((1 : ℝ) / (r : ℝ)) * classSum h_cm X 1 1) := by
      have hconst : Complex.ofReal ((1 : ℝ) / (r : ℝ)) *
          ((∑' d : ℕ, gErr h d / (((d : ℝ) ^ σ : ℝ) : ℂ)) * classSum h_cm X 1 1) =
          ∑' d : ℕ, (gErr h d / (((d : ℝ) ^ σ : ℝ) : ℂ)) *
            (Complex.ofReal ((1 : ℝ) / (r : ℝ)) * classSum h_cm X 1 1) := by
        rw [← mul_assoc, mul_comm (Complex.ofReal _), mul_assoc, ← tsum_mul_right]
      rw [hconst]
      set E : ℝ := K₂_cm * Real.exp (K₃_cm * Real.sqrt (Real.log (Real.log X)))
      have hterm_s : Summable (fun d : ℕ =>
          (gErr h d / (((d : ℝ) ^ σ : ℝ) : ℂ)) *
            (classSum h_cm X r (b * ZMod.val ((d : ZMod r)⁻¹)) -
              Complex.ofReal ((1 : ℝ) / (r : ℝ)) * classSum h_cm X 1 1)) := by
        refine Summable.of_norm_bounded _ (hsum_g.mul_right E) fun d => ?_
        rw [norm_mul, norm_div, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have := hcm_err r hr (b * ZMod.val ((d : ZMod r)⁻¹))
        rwa [hclass_eq X r _ hX, hclass_eq X 1 1 hX] at this
      have hterm2_s : Summable (fun d : ℕ =>
          (gErr h d / (((d : ℝ) ^ σ : ℝ) : ℂ)) *
            (Complex.ofReal ((1 : ℝ) / (r : ℝ)) * classSum h_cm X 1 1)) :=
        hsum_gC.mul_right _
      have hterm1_s : Summable (fun d : ℕ =>
          (gErr h d / (((d : ℝ) ^ σ : ℝ) : ℂ)) *
            classSum h_cm X r (b * ZMod.val ((d : ZMod r)⁻¹))) := by
        have hadd := hterm_s.add hterm2_s
        refine hadd.congr fun d => by ring
      rw [← tsum_sub hterm1_s hterm2_s]
      refine tsum_congr fun d => by ring
    rw [hsub_eq]
    set E : ℝ := K₂_cm * Real.exp (K₃_cm * Real.sqrt (Real.log (Real.log X)))
    have hE0 : 0 ≤ E := by positivity
    have hterm_s : Summable (fun d : ℕ =>
        ‖(gErr h d / (((d : ℝ) ^ σ : ℝ) : ℂ)) *
          (classSum h_cm X r (b * ZMod.val ((d : ZMod r)⁻¹)) -
            Complex.ofReal ((1 : ℝ) / (r : ℝ)) * classSum h_cm X 1 1)‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun d => ?_)
        ((summable_norm_gErr_div hhpm).mul_right E)
      rw [norm_mul, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
      have h1 : ‖gErr h d‖ / (d : ℝ) ^ σ ≤ ‖gErr h d‖ / (d : ℝ) := by
        rcases Nat.eq_zero_or_pos d with rfl | hd
        · simp [Real.zero_rpow hσ0]
        · exact div_le_div_of_nonneg_left (norm_nonneg _) (by exact_mod_cast hd)
            (by simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd : (1 : ℝ) ≤ d) hσ.le)
      have h2 := hcm_err r hr (b * ZMod.val ((d : ZMod r)⁻¹))
      rw [hclass_eq X r _ hX, hclass_eq X 1 1 hX] at h2
      exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    refine (norm_tsum_le_tsum_norm hterm_s).trans ?_
    have hle : ∑' d : ℕ, ‖(gErr h d / (((d : ℝ) ^ σ : ℝ) : ℂ)) *
          (classSum h_cm X r (b * ZMod.val ((d : ZMod r)⁻¹)) -
            Complex.ofReal ((1 : ℝ) / (r : ℝ)) * classSum h_cm X 1 1)‖ ≤
        ∑' d : ℕ, (‖gErr h d‖ / (d : ℝ)) * E := by
      refine tsum_le_tsum (fun d => ?_) hterm_s ((summable_norm_gErr_div hhpm).mul_right E)
      rw [norm_mul, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
      have h1 : ‖gErr h d‖ / (d : ℝ) ^ σ ≤ ‖gErr h d‖ / (d : ℝ) := by
        rcases Nat.eq_zero_or_pos d with rfl | hd
        · simp [Real.zero_rpow hσ0]
        · exact div_le_div_of_nonneg_left (norm_nonneg _) (by exact_mod_cast hd)
            (by simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd : (1 : ℝ) ≤ d) hσ.le)
      have h2 := hcm_err r hr (b * ZMod.val ((d : ZMod r)⁻¹))
      rw [hclass_eq X r _ hX, hclass_eq X 1 1 hX] at h2
      exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    refine hle.trans ?_
    rw [tsum_mul_right]
    dsimp only [M_G, E]
    linarith [show (∑' d : ℕ, ‖gErr h d‖ / (d : ℝ)) *
        (K₂_cm * Real.exp (K₃_cm * Real.sqrt (Real.log (Real.log X)))) =
        (∑' d : ℕ, ‖gErr h d‖ / (d : ℝ)) * K₂_cm *
          Real.exp (K₃_cm * Real.sqrt (Real.log (Real.log X))) by ring]
  · rw [hclass1, norm_mul]
    have hG_low : c_G ≤ ‖∑' d : ℕ, gErr h d / (((d : ℝ) ^ σ : ℝ) : ℂ)‖ := by
      have hre : (∑' d : ℕ, gErr h d / (((d : ℝ) ^ σ : ℝ) : ℂ)).re =
          ∑' d : ℕ, (gErr h d).re / (d : ℝ) ^ σ := by
        rw [Complex.re_tsum hsum_gC]
        refine tsum_congr fun d => by rw [Complex.div_ofReal_re]
      calc c_G ≤ ∑' d : ℕ, (gErr h d).re / (d : ℝ) ^ σ := hcG_spec σ hσ hσ2
        _ = (∑' d : ℕ, gErr h d / (((d : ℝ) ^ σ : ℝ) : ℂ)).re := hre.symm
        _ ≤ ‖∑' d : ℕ, gErr h d / (((d : ℝ) ^ σ : ℝ) : ℂ)‖ := by
            rw [Complex.norm_eq_abs]; exact Complex.re_le_abs _
    rw [hclass_eq X 1 1 hX] at hcm_low
    calc c_G * K₁_cm * Real.log X = c_G * (K₁_cm * Real.log X) := by ring
      _ ≤ ‖∑' d : ℕ, gErr h d / (((d : ℝ) ^ σ : ℝ) : ℂ)‖ * ‖classSum h_cm X 1 1‖ :=
          mul_le_mul hG_low hcm_low (by positivity) (norm_nonneg _)

end ErdosDiscrepancy.Impl.MultiplicativeSums
