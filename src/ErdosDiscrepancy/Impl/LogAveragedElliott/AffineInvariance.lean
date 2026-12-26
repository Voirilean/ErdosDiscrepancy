import Mathlib
import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Specs.LogAveragedElliott

/-!
# Approximate affine invariance of the logarithmic distribution

Lemma 2.5 of `arXiv:1509.05422`. The difference of the two logarithmic sums is bounded by a
constant depending only on `H_+`, while the harmonic mass is at least `log ω - log 2`.
-/

open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Specs.LogAveragedElliott

namespace ErdosDiscrepancy.Impl.LogAveragedElliott

namespace AffineInvariance

lemma log_le_sum_Ioc (M N : ℕ) (h : M ≤ N) :
    Real.log ((N:ℝ)+1) - Real.log ((M:ℝ)+1) ≤ ∑ n ∈ Finset.Ioc M N, (1:ℝ)/n := by
  induction N, h using Nat.le_induction with
  | base => simp
  | succ N h ih =>
    rw [Finset.sum_Ioc_succ_top h]
    have h1 : Real.log (((N+1 : ℕ):ℝ)+1) - Real.log ((N:ℝ)+1) ≤ 1/(((N+1 : ℕ)):ℝ) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
      push_cast
      field_simp
    have h2 : (((N+1 : ℕ)) : ℝ) = (N:ℝ) + 1 := by push_cast; ring
    rw [h2] at h1 ⊢
    linarith

lemma log_le_mass {x ω : ℝ} (hω : 1 ≤ ω) (hωx : ω ≤ x) :
    Real.log ω - Real.log 2 ≤ harmonicMass x ω := by
  have hω0 : 0 < ω := by linarith
  have hx0 : 0 < x := by linarith
  have h1 : 1 ≤ x/ω := (one_le_div hω0).2 hωx
  have hMN : ⌊x/ω⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono (div_le_self hx0.le hω)
  have hN : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
  have hM : (⌊x/ω⌋₊:ℝ) ≤ x/ω := Nat.floor_le (by positivity)
  refine le_trans ?_ (log_le_sum_Ioc _ _ hMN)
  rw [← Real.log_div hω0.ne' two_ne_zero, ← Real.log_div (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) ?_
  rw [div_le_div_iff₀ two_pos (by positivity)]
  have h2 : (⌊x/ω⌋₊:ℝ) + 1 ≤ 2 * (x/ω) := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 hω0.le
  have e : ω * (2 * (x/ω)) = 2 * x := by field_simp
  linarith

lemma sum_inv_sq_le_two (s : Finset ℕ) (hs : ∀ n ∈ s, 1 ≤ n) :
    ∑ n ∈ s, ((n:ℝ)^2)⁻¹ ≤ 2 := by
  have hsub : s ⊆ Finset.Ioo 0 (s.sup id + 1) := by
    intro n hn
    rw [Finset.mem_Ioo]
    exact ⟨hs n hn, Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)).trans ?_
  have := sum_Ioo_inv_sq_le (α := ℝ) 0 (s.sup id + 1)
  simpa using this

/-- The two logarithmic sums differ by a bounded amount. -/
lemma main_bound (X : ℕ → ℂ) (hX : ∀ n : ℕ, 1 ≤ n → ‖X n‖ ≤ 1) (q h M N : ℕ) (r : ℤ)
    (hq : 1 ≤ q) (hqh : q ≤ h) (hr : r.natAbs ≤ h) (hM : 1 ≤ M) (hMN : M ≤ N) :
    ‖∑ n ∈ Finset.Ioc M N, (if Int.ModEq (q:ℤ) (n:ℤ) r then X n else 0) / (n:ℂ)
      - (1/(q:ℂ)) * ∑ m ∈ Finset.Ioc M N, evalPos X ((q:ℤ) * (m:ℤ) + r) / (m:ℂ)‖
      ≤ 7 * (h:ℝ) + 1 := by
  obtain ⟨S, hS⟩ : ∃ S : Finset ℕ, S = Finset.Ioc M N := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : ℕ → ℕ, φ = fun m : ℕ => ((q:ℤ) * (m:ℤ) + r).toNat := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : Finset ℕ,
      A = S.filter (fun n : ℕ => Int.ModEq (q:ℤ) (n:ℤ) r) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : Finset ℕ,
      T = S.filter (fun m : ℕ => 0 < (q:ℤ) * (m:ℤ) + r) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Finset ℕ, B = T.image φ := ⟨_, rfl⟩
  rw [← hS]
  have hqZ : (0:ℤ) < q := by exact_mod_cast hq
  have hrZ : r ≤ (h:ℤ) := by omega
  have hrZ' : -(h:ℤ) ≤ r := by omega
  have hφval : ∀ m ∈ T, (φ m : ℤ) = (q:ℤ) * m + r := by
    intro m hm
    rw [hT, Finset.mem_filter] at hm
    simp only [hφ]
    exact Int.toNat_of_nonneg hm.2.le
  have hT1 : ∀ m ∈ T, 1 ≤ m ∧ 1 ≤ φ m := by
    intro m hm
    have hz := hφval m hm
    rw [hT, Finset.mem_filter, hS, Finset.mem_Ioc] at hm
    obtain ⟨⟨hm1, _⟩, h0⟩ := hm
    exact ⟨by omega, by omega⟩
  have hinj : Set.InjOn φ T := by
    intro a ha b hb hab
    have h1 := hφval a ha
    have h2 := hφval b hb
    rw [hab] at h1
    have h3 : (q:ℤ) * a = q * b := by linarith
    exact_mod_cast mul_left_cancel₀ hqZ.ne' h3
  have hBpos : ∀ n ∈ B, 1 ≤ n ∧ ∃ m ∈ T, n = φ m ∧ (n:ℤ) = (q:ℤ) * m + r := by
    intro n hn
    rw [hB, Finset.mem_image] at hn
    obtain ⟨m, hm, rfl⟩ := hn
    exact ⟨(hT1 m hm).2, m, hm, rfl, hφval m hm⟩
  have hL : ∑ n ∈ S, (if Int.ModEq (q:ℤ) (n:ℤ) r then X n else 0) / (n:ℂ)
      = ∑ n ∈ A, X n / (n:ℂ) := by
    rw [hA, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs <;> simp
  have hR : (1/(q:ℂ)) * ∑ m ∈ S, evalPos X ((q:ℤ) * (m:ℤ) + r) / (m:ℂ)
      = ∑ n ∈ B, X n / ((n:ℂ) - r) := by
    rw [hB, Finset.sum_image hinj, hT, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    unfold evalPos
    split_ifs with h0
    · have h1 : (φ m : ℤ) = (q:ℤ) * m + r := by
        simp only [hφ]
        exact Int.toNat_of_nonneg h0.le
      have h2 : ((φ m : ℕ):ℂ) = (q:ℂ) * m + r := by exact_mod_cast h1
      have h3 : ((q:ℤ) * (m:ℤ) + r).toNat = φ m := by rw [hφ]
      rw [h3, h2, add_sub_cancel_right]
      ring
    · simp
  have hsplit : ∑ n ∈ A, X n / (n:ℂ) - ∑ n ∈ B, X n / ((n:ℂ) - r)
      = (∑ n ∈ A ∩ B, (X n / (n:ℂ) - X n / ((n:ℂ) - r)))
        + (∑ n ∈ A \ B, X n / (n:ℂ)) - ∑ n ∈ B \ A, X n / ((n:ℂ) - r) := by
    rw [← Finset.sum_inter_add_sum_diff A B (fun n => X n / (n:ℂ)),
      ← Finset.sum_inter_add_sum_diff B A (fun n => X n / ((n:ℂ) - r)),
      Finset.inter_comm B A, Finset.sum_sub_distrib]
    ring
  rw [hL, hR, hsplit]
  -- the common terms
  have hbda : ‖∑ n ∈ A ∩ B, (X n / (n:ℂ) - X n / ((n:ℂ) - r))‖ ≤ 2 * (h:ℝ) := by
    have h1 : ‖∑ n ∈ A ∩ B, (X n / (n:ℂ) - X n / ((n:ℂ) - r))‖
        ≤ ∑ n ∈ B, ‖X n / (n:ℂ) - X n / ((n:ℂ) - r)‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        (fun _ _ _ => norm_nonneg _))
    have h2 : ∀ m ∈ T, ‖X (φ m) / ((φ m : ℕ):ℂ) - X (φ m) / (((φ m : ℕ):ℂ) - r)‖
        ≤ (r.natAbs:ℝ)/2 * ((((φ m : ℕ):ℝ)^2)⁻¹ + ((m:ℝ)^2)⁻¹) := by
      intro m hm
      obtain ⟨hm1, hφ1⟩ := hT1 m hm
      have hz := hφval m hm
      have h3 : ((φ m : ℕ):ℂ) = (q:ℂ) * m + r := by exact_mod_cast hz
      have h4 : ((φ m : ℕ):ℂ) - r = (q:ℂ) * m := by rw [h3]; ring
      have ha0 : (0:ℝ) < (φ m : ℕ) := by exact_mod_cast hφ1
      have hb0 : (0:ℝ) < (q:ℝ) * m := mul_pos (by exact_mod_cast hq) (by exact_mod_cast hm1)
      have hbm : (m:ℝ) ≤ (q:ℝ) * m :=
        le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast hq)
      have ha0C : ((φ m : ℕ):ℂ) ≠ 0 := by exact_mod_cast (show φ m ≠ 0 by omega)
      have hb0C : (q:ℂ) * m ≠ 0 :=
        mul_ne_zero (by exact_mod_cast (show q ≠ 0 by omega))
          (by exact_mod_cast (show m ≠ 0 by omega))
      have hc : X (φ m) / ((φ m : ℕ):ℂ) - X (φ m) / (((φ m : ℕ):ℂ) - r)
          = X (φ m) * (-(r:ℂ) / (((φ m : ℕ):ℂ) * ((q:ℂ) * m))) := by
        rw [h4, div_sub_div _ _ ha0C hb0C, mul_div_assoc']
        congr 1
        rw [h3]
        ring
      have hnr : ‖(r:ℂ)‖ = |(r:ℝ)| := by
        rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
      rw [hc, norm_mul, norm_div, norm_neg, norm_mul, norm_mul, hnr, Complex.norm_natCast,
        Complex.norm_natCast, Complex.norm_natCast]
      have habs : ((r.natAbs : ℕ):ℝ) = |(r:ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
      have key : 1/(((φ m : ℕ):ℝ) * ((q:ℝ) * m))
          ≤ ((((φ m : ℕ):ℝ)^2)⁻¹ + ((m:ℝ)^2)⁻¹)/2 := by
        have h6 : (((q:ℝ) * m)^2)⁻¹ ≤ ((m:ℝ)^2)⁻¹ :=
          inv_anti₀ (by have : (0:ℝ) < m := by exact_mod_cast hm1
                        positivity)
            (pow_le_pow_left₀ (Nat.cast_nonneg _) hbm 2)
        have h7 := two_mul_le_add_sq (((φ m : ℕ):ℝ))⁻¹ (((q:ℝ) * m))⁻¹
        rw [inv_pow, inv_pow] at h7
        rw [one_div, mul_inv]
        linarith
      calc ‖X (φ m)‖ * (|(r:ℝ)| / (((φ m : ℕ):ℝ) * ((q:ℝ) * m)))
          ≤ 1 * (|(r:ℝ)| / (((φ m : ℕ):ℝ) * ((q:ℝ) * m))) :=
            mul_le_mul_of_nonneg_right (hX _ hφ1)
              (div_nonneg (abs_nonneg _) (mul_nonneg ha0.le hb0.le))
        _ = |(r:ℝ)| * (1/(((φ m : ℕ):ℝ) * ((q:ℝ) * m))) := by ring
        _ ≤ |(r:ℝ)| * (((((φ m : ℕ):ℝ)^2)⁻¹ + ((m:ℝ)^2)⁻¹)/2) :=
            mul_le_mul_of_nonneg_left key (abs_nonneg _)
        _ = (r.natAbs:ℝ)/2 * ((((φ m : ℕ):ℝ)^2)⁻¹ + ((m:ℝ)^2)⁻¹) := by rw [habs]; ring
    have h3 : ∑ n ∈ B, ‖X n / (n:ℂ) - X n / ((n:ℂ) - r)‖
        ≤ (r.natAbs:ℝ)/2 * (∑ n ∈ B, ((n:ℝ)^2)⁻¹ + ∑ m ∈ T, ((m:ℝ)^2)⁻¹) := by
      rw [hB, Finset.sum_image hinj, Finset.sum_image hinj, ← Finset.sum_add_distrib,
        Finset.mul_sum]
      exact Finset.sum_le_sum h2
    have h4 : ∑ n ∈ B, ((n:ℝ)^2)⁻¹ ≤ 2 := sum_inv_sq_le_two B (fun n hn => (hBpos n hn).1)
    have h5 : ∑ m ∈ T, ((m:ℝ)^2)⁻¹ ≤ 2 := sum_inv_sq_le_two T (fun m hm => (hT1 m hm).1)
    have h6 : (r.natAbs:ℝ) ≤ h := by exact_mod_cast hr
    refine h1.trans (h3.trans ?_)
    have h7 := mul_le_mul h6 (add_le_add h4 h5)
      (add_nonneg (Finset.sum_nonneg fun _ _ => by positivity)
        (Finset.sum_nonneg fun _ _ => by positivity)) (Nat.cast_nonneg _)
    linarith
  -- integers `≡ r` in the window that are not of the form `q m + r` with `m` in the window
  have hAB : A \ B ⊆ Finset.Ioc M (q * M + h) ∪ Finset.Ioc (N - h) N := by
    intro n hn
    rw [Finset.mem_sdiff, hA, Finset.mem_filter, hS, Finset.mem_Ioc] at hn
    obtain ⟨⟨⟨hnM, hnN⟩, hmod⟩, hnB⟩ := hn
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.1 hmod.symm
    rw [Finset.mem_union, Finset.mem_Ioc, Finset.mem_Ioc]
    by_cases hkM : k ≤ (M:ℤ)
    · left
      refine ⟨hnM, ?_⟩
      have h1 : (q:ℤ) * k ≤ q * M := mul_le_mul_of_nonneg_left hkM hqZ.le
      have h2 : (n:ℤ) ≤ (q:ℤ) * M + h := by linarith
      exact_mod_cast h2
    · by_cases hkN : k ≤ (N:ℤ)
      · exfalso
        apply hnB
        have hk0 : 0 ≤ k := by omega
        obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
        have hnz : (0:ℤ) < n := by exact_mod_cast (show 0 < n by omega)
        have he : (q:ℤ) * (m:ℤ) + r = n := by linarith
        rw [hB, Finset.mem_image]
        refine ⟨m, ?_, ?_⟩
        · rw [hT, Finset.mem_filter, hS, Finset.mem_Ioc]
          refine ⟨⟨by omega, by exact_mod_cast hkN⟩, by rw [he]; exact hnz⟩
        · simp only [hφ, he, Int.toNat_natCast]
      · right
        refine ⟨?_, hnN⟩
        have h1 : (q:ℤ) * ((N:ℤ) + 1) ≤ q * k := mul_le_mul_of_nonneg_left (by omega) hqZ.le
        have h2 : (N:ℤ) + 1 ≤ (q:ℤ) * ((N:ℤ) + 1) :=
          le_mul_of_one_le_left (by positivity) (by exact_mod_cast hq)
        have h3 : (N:ℤ) - h < n := by linarith
        omega
  have hbdb : ‖∑ n ∈ A \ B, X n / (n:ℂ)‖ ≤ (q:ℝ) + 2 * h := by
    have h1 : ‖∑ n ∈ A \ B, X n / (n:ℂ)‖ ≤ ∑ n ∈ A \ B, (1:ℝ)/n := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
      have hn1 : 1 ≤ n := by
        have h0 := (Finset.mem_sdiff.1 hn).1
        rw [hA, Finset.mem_filter, hS, Finset.mem_Ioc] at h0
        omega
      rw [norm_div, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right (hX n hn1) (Nat.cast_nonneg _)
    have h2 : ∑ n ∈ Finset.Ioc M (q * M + h), (1:ℝ)/n ≤ q + h := by
      have hle : ∀ n ∈ Finset.Ioc M (q * M + h), (1:ℝ)/n ≤ 1/((M:ℝ)+1) := by
        intro n hn
        refine one_div_le_one_div_of_le (by positivity) ?_
        exact_mod_cast (Finset.mem_Ioc.1 hn).1
      refine (Finset.sum_le_card_nsmul _ _ _ hle).trans ?_
      rw [Nat.card_Ioc, nsmul_eq_mul, mul_one_div, div_le_iff₀ (by positivity)]
      have h5 : q * M + h - M ≤ (q + h) * (M + 1) := by
        refine (Nat.sub_le _ _).trans ?_
        nlinarith
      exact_mod_cast h5
    have h3 : ∑ n ∈ Finset.Ioc (N - h) N, (1:ℝ)/n ≤ h := by
      have hle : ∀ n ∈ Finset.Ioc (N - h) N, (1:ℝ)/n ≤ 1 := by
        intro n hn
        have hn1 : 1 ≤ n := by
          have := (Finset.mem_Ioc.1 hn).1
          omega
        rw [div_le_one (by exact_mod_cast hn1)]
        exact_mod_cast hn1
      refine (Finset.sum_le_card_nsmul _ _ _ hle).trans ?_
      rw [Nat.card_Ioc, nsmul_eq_mul, mul_one]
      exact_mod_cast (show N - (N - h) ≤ h by omega)
    have h4 : ∑ n ∈ A \ B, (1:ℝ)/n
        ≤ (∑ n ∈ Finset.Ioc M (q * M + h), (1:ℝ)/n)
          + ∑ n ∈ Finset.Ioc (N - h) N, (1:ℝ)/n := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hAB (fun i _ _ => by positivity)).trans ?_
      have h5 := Finset.sum_union_inter (s₁ := Finset.Ioc M (q * M + h))
        (s₂ := Finset.Ioc (N - h) N) (f := fun n : ℕ => (1:ℝ)/n)
      have h0 : 0 ≤ ∑ n ∈ Finset.Ioc M (q * M + h) ∩ Finset.Ioc (N - h) N, (1:ℝ)/n :=
        Finset.sum_nonneg fun i _ => by positivity
      linarith
    linarith
  -- terms of the right hand side with `q m + r` outside the window
  have hbdc : ‖∑ n ∈ B \ A, X n / ((n:ℂ) - r)‖ ≤ 2 * (h:ℝ) + 1 := by
    obtain ⟨T', hT'⟩ : ∃ T' : Finset ℕ, T' = T.filter (fun m => φ m ∉ S) := ⟨_, rfl⟩
    have hsub : B \ A ⊆ T'.image φ := by
      intro n hn
      obtain ⟨hnB, hnA⟩ := Finset.mem_sdiff.1 hn
      obtain ⟨_, m, hm, hnm, hnz⟩ := hBpos n hnB
      refine Finset.mem_image.2 ⟨m, ?_, hnm.symm⟩
      rw [hT', Finset.mem_filter]
      refine ⟨hm, fun hS' => hnA ?_⟩
      rw [hA, Finset.mem_filter]
      refine ⟨by rw [hnm]; exact hS', ?_⟩
      rw [Int.modEq_iff_dvd]
      exact ⟨-(m:ℤ), by rw [hnz]; ring⟩
    have hterm : ∀ m ∈ T', ‖X (φ m) / (((φ m : ℕ):ℂ) - r)‖
        ≤ (if m ≤ M + h then (1:ℝ) else 0)
          + (if q * m ∈ Finset.Ioc (N - h) N then (1:ℝ) else 0) + 1/(N:ℝ) := by
      intro m hm
      rw [hT', Finset.mem_filter] at hm
      obtain ⟨hmT, hmS⟩ := hm
      obtain ⟨hm1, hφ1⟩ := hT1 m hmT
      have hz := hφval m hmT
      have hc : ((φ m : ℕ):ℂ) - r = ((q * m : ℕ):ℂ) := by
        have h2 : ((φ m : ℕ):ℂ) = (q:ℂ) * m + r := by exact_mod_cast hz
        rw [h2]
        push_cast
        ring
      have hqm : 1 ≤ q * m := Nat.mul_pos hq hm1
      have hqmR : (1:ℝ) ≤ ((q * m : ℕ):ℝ) := by exact_mod_cast hqm
      have hle : ‖X (φ m) / (((φ m : ℕ):ℂ) - r)‖ ≤ 1/((q * m : ℕ):ℝ) := by
        rw [hc, norm_div, Complex.norm_natCast]
        exact div_le_div_of_nonneg_right (hX _ hφ1) (Nat.cast_nonneg _)
      have hle1 : 1/((q * m : ℕ):ℝ) ≤ 1 := by
        rw [div_le_one (by linarith)]
        exact hqmR
      have i1 : (0:ℝ) ≤ if m ≤ M + h then (1:ℝ) else 0 := by split_ifs <;> norm_num
      have i2 : (0:ℝ) ≤ if q * m ∈ Finset.Ioc (N - h) N then (1:ℝ) else 0 := by
        split_ifs <;> norm_num
      have i3 : (0:ℝ) ≤ 1/(N:ℝ) := by positivity
      have hcase : φ m ≤ M ∨ N < φ m := by
        rw [hS, Finset.mem_Ioc] at hmS
        omega
      rcases hcase with hc1 | hc1
      · have h0 : m ≤ M + h := by
          have h1 : (m:ℤ) ≤ (q:ℤ) * m :=
            le_mul_of_one_le_left (by positivity) (by exact_mod_cast hq)
          have h2 : (φ m : ℤ) ≤ M := by exact_mod_cast hc1
          have h3 : (m:ℤ) ≤ (M:ℤ) + h := by linarith
          exact_mod_cast h3
        rw [if_pos h0]
        linarith
      · by_cases h2 : q * m ≤ N
        · have h0 : q * m ∈ Finset.Ioc (N - h) N := by
            rw [Finset.mem_Ioc]
            refine ⟨?_, h2⟩
            have h4 : (N:ℤ) < (φ m : ℤ) := by exact_mod_cast hc1
            have h5 : (N:ℤ) - h < ((q * m : ℕ):ℤ) := by
              push_cast
              linarith
            omega
          rw [if_pos h0]
          linarith
        · have h3 : 1/((q * m : ℕ):ℝ) ≤ 1/(N:ℝ) :=
            one_div_le_one_div_of_le (by exact_mod_cast (show 0 < N by omega))
              (by exact_mod_cast (show N ≤ q * m by omega))
          linarith
    have hsum : ∑ m ∈ T', ‖X (φ m) / (((φ m : ℕ):ℂ) - r)‖ ≤ 2 * (h:ℝ) + 1 := by
      have hT'S : T' ⊆ S := by
        rw [hT', hT]
        exact (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      refine (Finset.sum_le_sum hterm).trans ((Finset.sum_le_sum_of_subset_of_nonneg hT'S
        (fun i _ _ => add_nonneg (add_nonneg (by split_ifs <;> norm_num)
          (by split_ifs <;> norm_num)) (by positivity))).trans ?_)
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole]
      have c1 : (S.filter (fun m => m ≤ M + h)).card ≤ h := by
        have hs : S.filter (fun m => m ≤ M + h) ⊆ Finset.Ioc M (M + h) := by
          intro m hm
          rw [Finset.mem_filter, hS, Finset.mem_Ioc] at hm
          exact Finset.mem_Ioc.2 ⟨hm.1.1, hm.2⟩
        refine (Finset.card_le_card hs).trans ?_
        rw [Nat.card_Ioc]
        omega
      have c2 : (S.filter (fun m => q * m ∈ Finset.Ioc (N - h) N)).card ≤ h := by
        refine (Finset.card_le_card_of_injOn (fun m => q * m) (t := Finset.Ioc (N - h) N)
          ?_ ?_).trans ?_
        · intro m hm
          exact (Finset.mem_filter.1 hm).2
        · intro a _ b _ hab
          exact Nat.eq_of_mul_eq_mul_left (by omega) hab
        · rw [Nat.card_Ioc]
          omega
      have c3 : ∑ _m ∈ S, 1/(N:ℝ) ≤ 1 := by
        rw [Finset.sum_const, hS, Nat.card_Ioc, nsmul_eq_mul, mul_one_div,
          div_le_one (by exact_mod_cast (show 0 < N by omega))]
        exact_mod_cast Nat.sub_le N M
      have c1' : (((S.filter (fun m => m ≤ M + h)).card : ℕ) : ℝ) ≤ h := by exact_mod_cast c1
      have c2' : (((S.filter (fun m => q * m ∈ Finset.Ioc (N - h) N)).card : ℕ) : ℝ) ≤ h := by
        exact_mod_cast c2
      linarith
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => norm_nonneg _)).trans ?_)
    have hinj' : Set.InjOn φ T' := hinj.mono (by
      rw [hT']
      exact_mod_cast Finset.filter_subset _ _)
    rw [Finset.sum_image hinj']
    exact hsum
  have hfinal := (norm_sub_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add hbda hbdb)) hbdc)
  refine hfinal.trans ?_
  have hqR : (q:ℝ) ≤ h := by exact_mod_cast hqh
  linarith

end AffineInvariance

open AffineInvariance

/-- **Lemma 2.5** of `arXiv:1509.05422`: approximate affine invariance of the logarithmic
distribution. -/
theorem approx_affine_invariance : ApproxAffineInvarianceStatement := by
  intro Hp _ δ hδ
  obtain ⟨h, hh⟩ : ∃ h : ℕ, h = ⌊Hp⌋₊ := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 7 * (h:ℝ) + 1 := ⟨_, rfl⟩
  have hC0 : 0 < C := by rw [hC]; positivity
  have hCδ : 0 < C/δ := div_pos hC0 hδ
  refine ⟨Real.exp (C/δ + 1), Real.one_lt_exp_iff.2 (by linarith),
    fun A hA x ω hAω hωx q hq hqH r hr X hX => ?_⟩
  have hω : Real.exp (C/δ + 1) ≤ ω := hA.trans hAω
  have hlogω : C/δ + 1 ≤ Real.log ω := by
    rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) hω)]
    exact hω
  have hω1 : 1 ≤ ω := le_trans (Real.one_le_exp (by linarith)) hω
  have hmass : C/δ ≤ harmonicMass x ω := by
    have h1 := log_le_mass hω1 hωx
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9
      linarith
    linarith
  have hmass0 : 0 < harmonicMass x ω := lt_of_lt_of_le hCδ hmass
  have hqh : q ≤ h := by rw [hh]; exact Nat.le_floor hqH
  have hrh : r.natAbs ≤ h := by
    rw [hh]
    exact Nat.le_floor (by rwa [Nat.cast_natAbs, Int.cast_abs])
  have hM : 1 ≤ ⌊x/ω⌋₊ :=
    Nat.le_floor (by rw [Nat.cast_one]; exact (one_le_div (by linarith)).2 hωx)
  have hMN : ⌊x/ω⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono (div_le_self (by linarith) hω1)
  have hb := main_bound X hX q h _ _ r hq hqh hrh hM hMN
  rw [← hC] at hb
  unfold logExpect
  rw [← mul_div_assoc, div_sub_div_same, norm_div, Complex.norm_real,
    Real.norm_of_nonneg hmass0.le, div_le_iff₀ hmass0]
  refine hb.trans ?_
  have h3 := mul_le_mul_of_nonneg_left hmass hδ.le
  rwa [mul_div_cancel₀ _ hδ.ne'] at h3

end ErdosDiscrepancy.Impl.LogAveragedElliott
