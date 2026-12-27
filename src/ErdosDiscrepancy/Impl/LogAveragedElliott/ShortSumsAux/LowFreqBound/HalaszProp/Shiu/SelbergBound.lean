import Mathlib
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound.HalaszProp.Defs
import SelbergSieve.Impl.GreenTao.SieveComparison.Normalizer.Main
import SelbergSieve.Impl.GreenTao.SieveComparison.IdentityForm.Main

noncomputable section
open scoped Classical BigOperators
open ErdosDiscrepancy.Specs.Statements

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound.ShiuAux

/-! ### The squarefree divisor set, the normaliser `G`, and the Selberg weights -/

/-- The squarefree integers in `[1, R]`. -/
private def sqf (R : ℕ) : Finset ℕ := (Finset.Icc 1 R).filter Squarefree

/-- The Selberg normaliser `G(R) = ∑_{d ∈ [1,R], squarefree} 1/φ(d)`. -/
private def selG (R : ℕ) : ℝ := ∑ d ∈ sqf R, ((Nat.totient d : ℝ))⁻¹

private lemma mem_sqf {R d : ℕ} : d ∈ sqf R ↔ 1 ≤ d ∧ d ≤ R ∧ Squarefree d := by
  simp [sqf, and_assoc]

private lemma one_mem_sqf {R : ℕ} (hR : 1 ≤ R) : 1 ∈ sqf R := by
  simp [mem_sqf, hR]

private lemma sqf_le {R d : ℕ} (h : d ∈ sqf R) : d ≤ R := (mem_sqf.mp h).2.1

private lemma sqf_pos {R d : ℕ} (h : d ∈ sqf R) : 1 ≤ d := (mem_sqf.mp h).1

private lemma sqf_squarefree {R d : ℕ} (h : d ∈ sqf R) : Squarefree d := (mem_sqf.mp h).2.2

private lemma sqf_dvd_mem {R k d : ℕ} (hk : k ∈ sqf R) (hdvd : d ∣ k) : d ∈ sqf R := by
  obtain ⟨hk1, hk2, hks⟩ := mem_sqf.mp hk
  have hk0 : k ≠ 0 := by omega
  have hd0 : d ≠ 0 := by
    rintro rfl
    simp at hdvd
    exact hk0 hdvd
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
  have hdle : d ≤ k := Nat.le_of_dvd (by omega) hdvd
  exact mem_sqf.mpr ⟨hd1, le_trans hdle hk2, Squarefree.squarefree_of_dvd hdvd hks⟩

private lemma totient_pos_of_mem {R d : ℕ} (h : d ∈ sqf R) : (0 : ℝ) < (Nat.totient d : ℝ) := by
  have hd : 0 < d := lt_of_lt_of_le zero_lt_one (sqf_pos h)
  exact_mod_cast Nat.totient_pos.mpr hd

private lemma selG_pos {R : ℕ} (hR : 1 ≤ R) : 0 < selG R := by
  have h1 : 1 ∈ sqf R := one_mem_sqf hR
  have hnonneg : ∀ d ∈ sqf R, 0 ≤ ((Nat.totient d : ℝ))⁻¹ :=
    fun d hd => inv_nonneg.mpr (totient_pos_of_mem hd).le
  have hle : ((Nat.totient 1 : ℝ))⁻¹ ≤ selG R := Finset.single_le_sum hnonneg h1
  have h1v : ((Nat.totient 1 : ℝ))⁻¹ = 1 := by simp
  linarith

/-- `G(R)` agrees with the Green–Tao normaliser `sieveG` of the identity form. -/
private lemma selG_eq_sieveG (R : ℕ) :
    selG R = Selberg.sieveG (fun _ : Fin 1 => 1) (fun _ => 0) R := by
  rw [selG, sqf, Selberg.sieveG, Finset.sum_filter]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
  rw [Selberg.identity_form_sieveH q hq1, ← Int.cast_pow, ArithmeticFunction.moebius_sq]
  split_ifs <;> simp

/-- Logarithmic growth of the Selberg normaliser. -/
private lemma selG_log_bound :
    ∃ Cg : ℝ, 0 < Cg ∧ ∀ R : ℕ, 2 ≤ R → |selG R - Real.log (R : ℝ)| ≤ Cg := by
  obtain ⟨Cg, hCg, hb⟩ := Selberg.identity_sieveG_log_bound
  exact ⟨Cg, hCg, fun R hR => by rw [selG_eq_sieveG]; exact hb R hR⟩


/-! ### The optimal Selberg weights -/

/-- The dual Selberg weights `Y_e = μ(e)/(G φ(e))`, extended by `0` off `sqf R`. -/
private def selY (R e : ℕ) : ℝ :=
  if e ∈ sqf R then (ArithmeticFunction.moebius e : ℝ) / (selG R * (Nat.totient e : ℝ)) else 0

/-- The optimal Selberg weights `λ_d`, extended by `0` off `sqf R`:
`λ_d = d ∑_{k ∈ [1,R], squarefree, d ∣ k} μ(k/d) Y_k`. -/
private def selLam (R d : ℕ) : ℝ :=
  if d ∈ sqf R then
    (d : ℝ) * ∑ k ∈ (sqf R).filter (fun k => d ∣ k),
      (ArithmeticFunction.moebius (k / d) : ℝ) * selY R k
  else 0

private lemma selY_of_mem {R e : ℕ} (he : e ∈ sqf R) :
    selY R e = (ArithmeticFunction.moebius e : ℝ) / (selG R * (Nat.totient e : ℝ)) := by
  rw [selY, if_pos he]

private lemma selY_of_not_mem {R e : ℕ} (he : e ∉ sqf R) : selY R e = 0 := by
  rw [selY, if_neg he]

private lemma selLam_of_mem {R d : ℕ} (hd : d ∈ sqf R) :
    selLam R d = (d : ℝ) * ∑ k ∈ (sqf R).filter (fun k => d ∣ k),
      (ArithmeticFunction.moebius (k / d) : ℝ) * selY R k := by
  rw [selLam, if_pos hd]

private lemma selLam_of_not_mem {R d : ℕ} (hd : d ∉ sqf R) : selLam R d = 0 := by
  rw [selLam, if_neg hd]

/-- Möbius inversion on the divisor lattice: `∑_{m ∣ u} μ(u/m) = [u = 1]`. -/
private lemma sum_moebius_div_divisors (u : ℕ) :
    ∑ m ∈ u.divisors, (ArithmeticFunction.moebius (u / m) : ℝ) = if u = 1 then 1 else 0 := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  have hinj : Set.InjOn (fun m : ℕ => u / m) (↑u.divisors : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Nat.mem_divisors] at ha hb
    have ha0 : a ≠ 0 := by rintro rfl; simp at ha
    have hb0 : b ≠ 0 := by rintro rfl; simp at hb
    have hab' : u / a = u / b := hab
    calc a = u / (u / a) := (Nat.div_div_self ha.1 hu).symm
      _ = u / (u / b) := by rw [hab']
      _ = b := Nat.div_div_self hb.1 hu
  have hmem : ∀ a ∈ u.divisors, u / a ∈ u.divisors := by
    intro a ha
    rw [Nat.mem_divisors] at ha ⊢
    exact ⟨Nat.div_dvd_of_dvd ha.1, hu⟩
  have hsurj : Set.SurjOn (fun m : ℕ => u / m) (↑u.divisors : Set ℕ) (↑u.divisors : Set ℕ) := by
    intro b hb
    simp only [Finset.mem_coe, Nat.mem_divisors] at hb
    refine ⟨u / b, ?_, ?_⟩
    · simp only [Finset.mem_coe, Nat.mem_divisors]
      exact ⟨Nat.div_dvd_of_dvd hb.1, hu⟩
    · exact Nat.div_div_self hb.1 hu
  have hswap : ∑ m ∈ u.divisors, (ArithmeticFunction.moebius (u / m) : ℝ)
      = ∑ m ∈ u.divisors, (ArithmeticFunction.moebius m : ℝ) :=
    Finset.sum_nbij (fun m : ℕ => u / m) hmem hinj hsurj (fun a _ => rfl)
  rw [hswap]
  have h2z : (∑ m ∈ u.divisors, ArithmeticFunction.moebius m : ℤ) = if u = 1 then 1 else 0 := by
    rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta]
    exact ArithmeticFunction.one_apply
  have h2 : ∑ m ∈ u.divisors, (ArithmeticFunction.moebius m : ℝ) = if u = 1 then 1 else 0 := by
    rw [← Int.cast_sum, h2z]
    split_ifs <;> simp
  exact h2

/-- For `k ∈ sqf R` and `e ∣ k`, the Möbius sum over the divisors of `k` that are multiples of
`e` collapses to `[k = e]`. -/
private lemma sum_moebius_filter {R e k : ℕ} (hk : k ∈ sqf R) (he : e ∣ k) :
    ∑ d ∈ (sqf R).filter (fun d => e ∣ d ∧ d ∣ k),
      (ArithmeticFunction.moebius (k / d) : ℝ) = if k = e then 1 else 0 := by
  have hk0 : k ≠ 0 := by have := sqf_pos hk; omega
  have he0 : e ≠ 0 := by
    rintro rfl
    simp at he
    exact hk0 he
  have hepos : 0 < e := Nat.pos_of_ne_zero he0
  set u := k / e with hu_def
  have hk_eq : k = e * u := (Nat.mul_div_cancel' he).symm
  have hmem : ∀ m ∈ u.divisors, e * m ∈ (sqf R).filter (fun d => e ∣ d ∧ d ∣ k) := by
    intro m hm
    have hm1 : m ∣ u := (Nat.mem_divisors.mp hm).1
    have hdvd : e * m ∣ k := by
      rw [hk_eq]
      exact mul_dvd_mul_left e hm1
    refine Finset.mem_filter.mpr ⟨sqf_dvd_mem hk hdvd, ⟨⟨m, rfl⟩, hdvd⟩⟩
  have hback : ∀ d ∈ (sqf R).filter (fun d => e ∣ d ∧ d ∣ k), d / e ∈ u.divisors := by
    intro d hd
    obtain ⟨_, hed, hdk⟩ := Finset.mem_filter.mp hd
    rw [Nat.mem_divisors]
    refine ⟨?_, ?_⟩
    · obtain ⟨c, hc⟩ := hdk
      refine ⟨c, ?_⟩
      have hd_eq : d = e * (d / e) := (Nat.mul_div_cancel' hed).symm
      have h1 : e * u = e * ((d / e) * c) := by
        rw [← hk_eq, hc]
        conv_lhs => rw [hd_eq]
        rw [mul_assoc]
      exact Nat.mul_left_cancel hepos h1
    · intro hu0
      have : k = e * u := hk_eq
      rw [hu0, mul_zero] at this
      exact hk0 this
  have hinj : Set.InjOn (fun d : ℕ => d / e) (↑((sqf R).filter (fun d => e ∣ d ∧ d ∣ k)) : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
    have hab' : a / e = b / e := hab
    have hae : e * (a / e) = a := Nat.mul_div_cancel' ha.2.1
    have hbe : e * (b / e) = b := Nat.mul_div_cancel' hb.2.1
    rw [← hae, ← hbe, hab']
  have hsurj : Set.SurjOn (fun d : ℕ => d / e) (↑((sqf R).filter (fun d => e ∣ d ∧ d ∣ k)) : Set ℕ)
      (↑u.divisors : Set ℕ) := by
    intro m hm
    refine ⟨e * m, ?_, ?_⟩
    · exact hmem m hm
    · show e * m / e = m
      exact Nat.mul_div_cancel_left m hepos
  have hsum : ∑ d ∈ (sqf R).filter (fun d => e ∣ d ∧ d ∣ k),
      (ArithmeticFunction.moebius (k / d) : ℝ)
      = ∑ m ∈ u.divisors, (ArithmeticFunction.moebius (k / (e * m)) : ℝ) := by
    refine Finset.sum_nbij (fun d : ℕ => d / e) hback hinj hsurj ?_
    intro a ha
    have hae : e * (a / e) = a := Nat.mul_div_cancel' (Finset.mem_filter.mp ha).2.1
    show (ArithmeticFunction.moebius (k / a) : ℝ) =
      (ArithmeticFunction.moebius (k / (e * (a / e))) : ℝ)
    rw [hae]
  rw [hsum]
  have hdiv : ∀ m ∈ u.divisors, k / (e * m) = u / m := by
    intro m _
    rw [hk_eq, Nat.mul_div_mul_left u m hepos]
  rw [Finset.sum_congr rfl (fun m hm => by rw [hdiv m hm])]
  rw [sum_moebius_div_divisors u]
  have hiff : u = 1 ↔ k = e := by
    rw [hk_eq]
    constructor
    · intro h; rw [h, mul_one]
    · intro h
      exact (Nat.mul_right_eq_self_iff hepos).mp h
  by_cases h : u = 1
  · rw [if_pos h, if_pos (hiff.mp h)]
  · rw [if_neg h, if_neg (fun hk => h (hiff.mpr hk))]


/-- The fundamental identity `Y_e = ∑_{d ∈ D, e ∣ d} λ_d / d` for the dual weights. -/
private lemma selY_eq_sum {R : ℕ} {e : ℕ} (he : e ∈ sqf R) :
    ∑ d ∈ (sqf R).filter (fun d => e ∣ d), selLam R d / d = selY R e := by
  have h1 : ∀ d ∈ (sqf R).filter (fun d => e ∣ d),
      selLam R d / d = ∑ k ∈ (sqf R).filter (fun k => d ∣ k),
        (ArithmeticFunction.moebius (k / d) : ℝ) * selY R k := by
    intro d hd
    have hdD : d ∈ sqf R := (Finset.mem_filter.mp hd).1
    have hd0 : (d : ℝ) ≠ 0 := by
      have h1 := sqf_pos hdD
      have : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
      exact this.ne'
    rw [selLam_of_mem hdD, mul_div_cancel_left₀ _ hd0]
  rw [Finset.sum_congr rfl h1]
  -- unfold the inner filter and swap the two sums
  have hstep : ∀ d ∈ (sqf R).filter (fun d => e ∣ d),
      ∑ k ∈ (sqf R).filter (fun k => d ∣ k),
        (ArithmeticFunction.moebius (k / d) : ℝ) * selY R k
      = ∑ k ∈ sqf R,
        (if d ∣ k then (ArithmeticFunction.moebius (k / d) : ℝ) * selY R k else 0) := by
    intro d _
    rw [Finset.sum_filter]
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  -- the summands with `e ∤ k` vanish
  have hzero : ∀ k ∈ sqf R, k ∉ (sqf R).filter (fun k => e ∣ k) →
      (∑ d ∈ (sqf R).filter (fun d => e ∣ d),
        (if d ∣ k then (ArithmeticFunction.moebius (k / d) : ℝ) * selY R k else 0)) = 0 := by
    intro k hk hknot
    refine Finset.sum_eq_zero fun d hd => ?_
    have hed : e ∣ d := (Finset.mem_filter.mp hd).2
    have hnk : ¬ e ∣ k := fun h => hknot (Finset.mem_filter.mpr ⟨hk, h⟩)
    have hndk : ¬ d ∣ k := fun h => hnk (dvd_trans hed h)
    simp [hndk]
  rw [← Finset.sum_subset (Finset.filter_subset _ _) hzero]
  -- evaluate the Möbius sums
  have h3 : ∀ k ∈ (sqf R).filter (fun k => e ∣ k),
      ∑ d ∈ (sqf R).filter (fun d => e ∣ d),
        (if d ∣ k then (ArithmeticFunction.moebius (k / d) : ℝ) * selY R k else 0)
      = selY R k * (if k = e then 1 else 0) := by
    intro k hk
    obtain ⟨hkD, hek⟩ := Finset.mem_filter.mp hk
    have hsub : ((sqf R).filter (fun d => e ∣ d)).filter (fun d => d ∣ k)
        = (sqf R).filter (fun d => e ∣ d ∧ d ∣ k) := by
      ext d
      simp [and_assoc]
    rw [← Finset.sum_filter, hsub, ← Finset.sum_mul, sum_moebius_filter hkD hek, mul_comm]
  rw [Finset.sum_congr rfl h3]
  rw [Finset.sum_eq_single e]
  · simp
  · intro k hk hke
    rw [if_neg hke, mul_zero]
  · intro henot
    exact absurd (Finset.mem_filter.mpr ⟨he, dvd_refl e⟩) henot


/-- The Selberg quadratic form identity: `∑_{d₁,d₂ ∈ D} λ_{d₁}λ_{d₂}/lcm(d₁,d₂) = 1/G`. -/
private lemma selLam_quadform {R : ℕ} (hR : 1 ≤ R) :
    ∑ d1 ∈ sqf R, ∑ d2 ∈ sqf R,
      selLam R d1 * selLam R d2 / (Nat.lcm d1 d2 : ℝ) = (selG R)⁻¹ := by
  have hG : (selG R) ≠ 0 := (selG_pos hR).ne'
  have hDpos : ∀ d ∈ sqf R, (0:ℝ) < (d:ℝ) := by
    intro d hd
    have h1 := sqf_pos hd
    exact_mod_cast (by omega : 0 < d)
  -- Step 1: `1 / lcm = gcd / (d₁ d₂)` and `gcd = ∑_{e ∣ gcd} φ(e)`
  have step1 : ∑ d1 ∈ sqf R, ∑ d2 ∈ sqf R,
        selLam R d1 * selLam R d2 / (Nat.lcm d1 d2 : ℝ)
      = ∑ d1 ∈ sqf R, ∑ d2 ∈ sqf R, ∑ e ∈ (Nat.gcd d1 d2).divisors,
          (Nat.totient e : ℝ) * (selLam R d1 / (d1:ℝ)) * (selLam R d2 / (d2:ℝ)) := by
    refine Finset.sum_congr rfl fun d1 hd1 => Finset.sum_congr rfl fun d2 hd2 => ?_
    have hp1 : (0:ℝ) < (d1:ℝ) := hDpos d1 hd1
    have hp2 : (0:ℝ) < (d2:ℝ) := hDpos d2 hd2
    have hgl : ((Nat.gcd d1 d2 : ℕ) : ℝ) * ((Nat.lcm d1 d2 : ℕ) : ℝ) = (d1:ℝ) * (d2:ℝ) := by
      exact_mod_cast Nat.gcd_mul_lcm d1 d2
    have hlpos : (0:ℝ) < ((Nat.lcm d1 d2 : ℕ) : ℝ) := by
      have h1 : 0 < d1 := by have := sqf_pos hd1; omega
      have h2 : 0 < d2 := by have := sqf_pos hd2; omega
      exact_mod_cast Nat.lcm_pos h1 h2
    have hgc : ((Nat.gcd d1 d2 : ℕ) : ℝ) = ∑ e ∈ (Nat.gcd d1 d2).divisors, (Nat.totient e : ℝ) := by
      rw [← Nat.cast_sum, Nat.sum_totient]
    have key : selLam R d1 * selLam R d2 / (Nat.lcm d1 d2 : ℝ)
        = selLam R d1 * selLam R d2 * ((Nat.gcd d1 d2 : ℕ) : ℝ) / ((d1:ℝ) * (d2:ℝ)) := by
      rw [div_eq_div_iff hlpos.ne' (by positivity)]
      calc selLam R d1 * selLam R d2 * ((d1:ℝ) * (d2:ℝ))
          = selLam R d1 * selLam R d2 *
              (((Nat.gcd d1 d2 : ℕ) : ℝ) * ((Nat.lcm d1 d2 : ℕ) : ℝ)) := by rw [hgl]
        _ = selLam R d1 * selLam R d2 * ((Nat.gcd d1 d2 : ℕ) : ℝ) *
              ((Nat.lcm d1 d2 : ℕ) : ℝ) := by ring
    rw [key, hgc, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun e _ => ?_
    field_simp
    ring
  -- Step 2: swap the sums and factor
  have hgset : ∀ d1 ∈ sqf R, ∀ d2 ∈ sqf R,
      (Nat.gcd d1 d2).divisors = (sqf R).filter (fun e => e ∣ d1 ∧ e ∣ d2) := by
    intro d1 hd1 d2 hd2
    have hd1ne : d1 ≠ 0 := by have := sqf_pos hd1; omega
    have hd2ne : d2 ≠ 0 := by have := sqf_pos hd2; omega
    have hgne : Nat.gcd d1 d2 ≠ 0 := by
      intro h
      exact hd1ne (Nat.gcd_eq_zero_iff.mp h).1
    ext e
    rw [Nat.mem_divisors, Nat.dvd_gcd_iff, Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, h2⟩, _⟩
      exact ⟨sqf_dvd_mem hd1 h1, h1, h2⟩
    · rintro ⟨_, h1, h2⟩
      exact ⟨⟨h1, h2⟩, hgne⟩
  have step2 : ∑ d1 ∈ sqf R, ∑ d2 ∈ sqf R, ∑ e ∈ (Nat.gcd d1 d2).divisors,
        (Nat.totient e : ℝ) * (selLam R d1 / (d1:ℝ)) * (selLam R d2 / (d2:ℝ))
      = ∑ e ∈ sqf R, (Nat.totient e : ℝ) *
          (∑ d1 ∈ (sqf R).filter (fun d1 => e ∣ d1), selLam R d1 / (d1:ℝ)) *
          (∑ d2 ∈ (sqf R).filter (fun d2 => e ∣ d2), selLam R d2 / (d2:ℝ)) := by
    rw [Finset.sum_congr rfl fun d1 hd1 => Finset.sum_congr rfl fun d2 hd2 =>
      by rw [hgset d1 hd1 d2 hd2]]
    simp only [Finset.sum_filter]
    rw [Finset.sum_congr rfl fun d1 _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    have h1 : (Nat.totient e : ℝ) *
        (∑ d1 ∈ sqf R, if e ∣ d1 then selLam R d1 / (d1:ℝ) else 0) *
        (∑ d2 ∈ sqf R, if e ∣ d2 then selLam R d2 / (d2:ℝ) else 0)
      = ∑ d1 ∈ sqf R, ∑ d2 ∈ sqf R,
          (Nat.totient e : ℝ) * (if e ∣ d1 then selLam R d1 / (d1:ℝ) else 0) *
            (if e ∣ d2 then selLam R d2 / (d2:ℝ) else 0) := by
      rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d2 _ => ?_
      ring
    rw [h1]
    refine Finset.sum_congr rfl fun d1 _ => Finset.sum_congr rfl fun d2 _ => ?_
    by_cases h1 : e ∣ d1 <;> by_cases h2 : e ∣ d2 <;> simp [h1, h2]
  -- Step 3: evaluate using the dual weights
  have step3 : ∑ e ∈ sqf R, (Nat.totient e : ℝ) *
        (∑ d1 ∈ (sqf R).filter (fun d1 => e ∣ d1), selLam R d1 / (d1:ℝ)) *
        (∑ d2 ∈ (sqf R).filter (fun d2 => e ∣ d2), selLam R d2 / (d2:ℝ))
      = (selG R)⁻¹ := by
    have hterm : ∀ e ∈ sqf R,
        (Nat.totient e : ℝ) *
          (∑ d1 ∈ (sqf R).filter (fun d1 => e ∣ d1), selLam R d1 / (d1:ℝ)) *
          (∑ d2 ∈ (sqf R).filter (fun d2 => e ∣ d2), selLam R d2 / (d2:ℝ))
        = (selG R ^ 2 * (Nat.totient e : ℝ))⁻¹ := by
      intro e he
      rw [selY_eq_sum he, selY_of_mem he]
      have hsq : (ArithmeticFunction.moebius e : ℤ) ^ 2 = 1 := by
        rw [ArithmeticFunction.moebius_sq, if_pos (sqf_squarefree he)]
      have hmu : (ArithmeticFunction.moebius e : ℝ) ^ 2 = 1 := by
        have := congrArg (fun z : ℤ => (z : ℝ)) hsq
        simpa using this
      have hphi : (Nat.totient e : ℝ) ≠ 0 := (totient_pos_of_mem he).ne'
      have hGne : selG R ≠ 0 := hG
      calc (Nat.totient e : ℝ) *
            ((ArithmeticFunction.moebius e : ℝ) / (selG R * (Nat.totient e : ℝ))) *
            ((ArithmeticFunction.moebius e : ℝ) / (selG R * (Nat.totient e : ℝ)))
          = (Nat.totient e : ℝ) *
              (((ArithmeticFunction.moebius e : ℝ) / (selG R * (Nat.totient e : ℝ))) *
               ((ArithmeticFunction.moebius e : ℝ) / (selG R * (Nat.totient e : ℝ)))) := by
              ring
        _ = (Nat.totient e : ℝ) *
              (((ArithmeticFunction.moebius e : ℝ) * (ArithmeticFunction.moebius e : ℝ)) /
              ((selG R * (Nat.totient e : ℝ)) * (selG R * (Nat.totient e : ℝ)))) := by
              rw [div_mul_div_comm]
        _ = (Nat.totient e : ℝ) * (1 /
              ((selG R * (Nat.totient e : ℝ)) * (selG R * (Nat.totient e : ℝ)))) := by
              rw [← sq, hmu]
        _ = (selG R ^ 2 * (Nat.totient e : ℝ))⁻¹ := by
              field_simp
              ring
    rw [Finset.sum_congr rfl hterm]
    have h1 : ∑ e ∈ sqf R, (selG R ^ 2 * (Nat.totient e : ℝ))⁻¹
        = (selG R ^ 2)⁻¹ * ∑ e ∈ sqf R, ((Nat.totient e : ℝ))⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [mul_inv]
    rw [h1]
    change (selG R ^ 2)⁻¹ * selG R = (selG R)⁻¹
    field_simp
    ring
  rw [step1, step2, step3]


/-! ### The divisor sum identity `∑_{m ∣ d} 1/φ(m) = d/φ(d)` for squarefree `d` -/

/-- The arithmetic function `n ↦ 1/φ(n)` (and `0` at `0`). -/
private def invPhiFun : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else ((Nat.totient n : ℝ))⁻¹, by simp⟩

private lemma invPhiFun_apply (n : ℕ) :
    invPhiFun n = if n = 0 then 0 else ((Nat.totient n : ℝ))⁻¹ := rfl

private lemma invPhiFun_mult : invPhiFun.IsMultiplicative := by
  constructor
  · simp [invPhiFun_apply]
  · intro m n hmn
    rcases eq_or_ne m 0 with rfl | hm
    · have hn : n = 1 := by
        rw [Nat.coprime_iff_gcd_eq_one] at hmn
        simpa using hmn
      subst hn
      simp [invPhiFun_apply]
    · rcases eq_or_ne n 0 with rfl | hn
      · have hm1 : m = 1 := by
          rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one] at hmn
          simpa using hmn
        subst hm1
        simp [invPhiFun_apply]
      · have hmn0 : m * n ≠ 0 := mul_ne_zero hm hn
        rw [invPhiFun_apply, invPhiFun_apply, invPhiFun_apply, if_neg hmn0, if_neg hm, if_neg hn,
          Nat.totient_mul hmn]
        push_cast
        rw [mul_inv]

private lemma sum_inv_totient_divisors {d : ℕ} (hd0 : d ≠ 0) (hsf : Squarefree d) :
    ∑ m ∈ d.divisors, ((Nat.totient m : ℝ))⁻¹ = (d : ℝ) / (Nat.totient d : ℝ) := by
  have hmult : (invPhiFun * ↑ArithmeticFunction.zeta).IsMultiplicative :=
    invPhiFun_mult.mul ArithmeticFunction.isMultiplicative_zeta.natCast
  have hL : ∑ m ∈ d.divisors, ((Nat.totient m : ℝ))⁻¹
      = (invPhiFun * ↑ArithmeticFunction.zeta) d := by
    rw [ArithmeticFunction.coe_mul_zeta_apply]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm0 : m ≠ 0 := by
      rintro rfl
      have h := (Nat.mem_divisors.mp hm).1
      exact hd0 (zero_dvd_iff.mp h)
    rw [invPhiFun_apply, if_neg hm0]
  rw [hL]
  have hfac : (invPhiFun * ↑ArithmeticFunction.zeta) d
      = ∏ p ∈ d.primeFactors, (invPhiFun * ↑ArithmeticFunction.zeta) p := by
    rw [ArithmeticFunction.IsMultiplicative.multiplicative_factorization _ hmult hd0,
      Finsupp.prod, Nat.support_factorization]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [Nat.factorization_eq_one_of_squarefree hsf (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp), pow_one]
  rw [hfac]
  have hval : ∀ p ∈ d.primeFactors,
      (invPhiFun * ↑ArithmeticFunction.zeta) p = (p : ℝ) / ((p : ℝ) - 1) := by
    intro p hp
    have hpprime := Nat.prime_of_mem_primeFactors hp
    rw [ArithmeticFunction.coe_mul_zeta_apply, hpprime.divisors,
      Finset.sum_pair (Ne.symm hpprime.ne_one), invPhiFun_apply, invPhiFun_apply,
      if_neg hpprime.ne_zero, if_neg (by norm_num : (1:ℕ) ≠ 0),
      Nat.totient_one, Nat.totient_prime hpprime]
    rw [Nat.cast_sub hpprime.one_le, Nat.cast_one]
    have hpgt : (1:ℝ) < p := by exact_mod_cast hpprime.one_lt
    have hsub : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  rw [Finset.prod_congr rfl hval]
  have hdprod_nat : d = ∏ p ∈ d.primeFactors, p := by
    calc d = d.factorization.prod (fun p k => p ^ k) := (Nat.factorization_prod_pow_eq_self hd0).symm
      _ = ∏ p ∈ d.primeFactors, p ^ d.factorization p := by
            rw [Finsupp.prod, Nat.support_factorization]
      _ = ∏ p ∈ d.primeFactors, p := by
            refine Finset.prod_congr rfl fun p hp => ?_
            rw [Nat.factorization_eq_one_of_squarefree hsf (Nat.prime_of_mem_primeFactors hp)
              (Nat.dvd_of_mem_primeFactors hp), pow_one]
  have hphiprod_nat : Nat.totient d = ∏ p ∈ d.primeFactors, (p - 1) := by
    have h := Nat.totient_eq_prod_factorization hd0
    rw [h, Finsupp.prod, Nat.support_factorization]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [Nat.factorization_eq_one_of_squarefree hsf (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp)]
    simp
  have hcast : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
    conv_lhs => rw [hdprod_nat]
    rw [Nat.cast_prod]
  have hphicast : (Nat.totient d : ℝ) = ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) := by
    rw [hphiprod_nat, Nat.cast_prod]
    refine Finset.prod_congr rfl fun p hp => ?_
    have h1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_le
    rw [Nat.cast_sub h1, Nat.cast_one]
  rw [hcast, hphicast, ← Finset.prod_div_distrib]


/-- A divisor of a squarefree number is coprime to its cofactor. -/
private lemma coprime_div_of_squarefree {d k : ℕ} (hd : d ∣ k) (hk : Squarefree k) :
    Nat.Coprime (k / d) d := by
  have hd0 : d ≠ 0 := by
    rintro rfl
    have hk0 : k = 0 := zero_dvd_iff.mp hd
    subst hk0
    exact (Nat.squarefree_iff_prime_squarefree.mp hk 2 Nat.prime_two) (by norm_num)
  rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  have hpos : 0 < Nat.gcd d (k / d) := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hd0)
  obtain ⟨p, hpprime, hpdvd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd d (k / d) ≠ 1)
  have hpd : p ∣ d := dvd_trans hpdvd (Nat.gcd_dvd_left _ _)
  have hpk : p ∣ k / d := dvd_trans hpdvd (Nat.gcd_dvd_right _ _)
  obtain ⟨a, ha⟩ := hpd
  obtain ⟨b, hb⟩ := hpk
  have hp2 : p * p ∣ k := by
    refine ⟨a * b, ?_⟩
    calc k = d * (k / d) := (Nat.mul_div_cancel' hd).symm
      _ = (p * a) * (p * b) := by nth_rewrite 1 [ha]; rw [hb]
      _ = p * p * (a * b) := by ring
  exact (Nat.squarefree_iff_prime_squarefree.mp hk p hpprime) hp2

/-- For squarefree `k` and `d ∣ k` one has `μ(k/d) μ(k) = μ(d)`. -/
private lemma moebius_div_mul {d k : ℕ} (hd : d ∣ k) (hk : Squarefree k) :
    (ArithmeticFunction.moebius (k / d) : ℝ) * (ArithmeticFunction.moebius k : ℝ)
      = (ArithmeticFunction.moebius d : ℝ) := by
  have hcop : Nat.Coprime d (k / d) := (coprime_div_of_squarefree hd hk).symm
  have hkd : d * (k / d) = k := Nat.mul_div_cancel' hd
  have hmul := ArithmeticFunction.isMultiplicative_moebius.2 hcop
  rw [hkd] at hmul
  have hmulR : (ArithmeticFunction.moebius k : ℝ)
      = (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius (k / d) : ℝ) := by
    have h := congrArg (fun z : ℤ => (z : ℝ)) hmul
    simpa using h
  have hsq : Squarefree (k / d) := Squarefree.squarefree_of_dvd (Nat.div_dvd_of_dvd hd) hk
  have hq2 : (ArithmeticFunction.moebius (k / d) : ℝ) ^ 2 = 1 := by
    have h1 : (ArithmeticFunction.moebius (k / d) : ℤ) ^ 2 = 1 := by
      rw [ArithmeticFunction.moebius_sq, if_pos hsq]
    have := congrArg (fun z : ℤ => (z : ℝ)) h1
    simpa using this
  rw [hmulR]
  ring_nf
  rw [hq2]
  ring

/-- The key size estimate `d · ∑_{k ∈ D, d ∣ k} 1/φ(k) ≤ G` for squarefree `d ≤ R`. -/
private lemma selLam_bound_aux {R : ℕ} {d : ℕ} (hd : d ∈ sqf R) :
    (d : ℝ) * ∑ k ∈ (sqf R).filter (fun k => d ∣ k), ((Nat.totient k : ℝ))⁻¹ ≤ selG R := by
  have hd0 : d ≠ 0 := by have := sqf_pos hd; omega
  have hdpos : (0:ℝ) < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hphi : (0:ℝ) < (Nat.totient d : ℝ) := totient_pos_of_mem hd
  set Y := (sqf R).filter (fun k => d ∣ k) with hY
  have hA : ∑ p ∈ d.divisors ×ˢ Y,
        ((Nat.totient (p.1 * (p.2 / d)) : ℝ))⁻¹
      = (d : ℝ) * ∑ k ∈ Y, ((Nat.totient k : ℝ))⁻¹ := by
    rw [Finset.sum_product]
    have hrow : ∀ m ∈ d.divisors,
        ∑ k ∈ Y, ((Nat.totient (m * (k / d)) : ℝ))⁻¹
          = ((Nat.totient m : ℝ))⁻¹ * ∑ k ∈ Y, ((Nat.totient (k / d) : ℝ))⁻¹ := by
      intro m hm
      have hmd : m ∣ d := Nat.dvd_of_mem_divisors hm
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_filter.mp hk
      have hcop : Nat.Coprime m (k / d) :=
        (coprime_div_of_squarefree hk'.2 (sqf_squarefree hk'.1)).symm.coprime_dvd_left hmd
      rw [Nat.totient_mul hcop, Nat.cast_mul, mul_inv]
    rw [Finset.sum_congr rfl hrow, ← Finset.sum_mul]
    rw [sum_inv_totient_divisors hd0 (sqf_squarefree hd)]
    have hkphi : ∀ k ∈ Y,
        ((Nat.totient (k / d) : ℝ))⁻¹ = (Nat.totient d : ℝ) * ((Nat.totient k : ℝ))⁻¹ := by
      intro k hk
      have hk' := Finset.mem_filter.mp hk
      have hcop : Nat.Coprime d (k / d) :=
        (coprime_div_of_squarefree hk'.2 (sqf_squarefree hk'.1)).symm
      have hφ : Nat.totient k = Nat.totient d * Nat.totient (k / d) := by
        rw [← Nat.totient_mul hcop, Nat.mul_div_cancel' hk'.2]
      rw [hφ, Nat.cast_mul, mul_inv]
      have hned : (Nat.totient d : ℝ) ≠ 0 := hphi.ne'
      have hnek : (Nat.totient (k / d) : ℝ) ≠ 0 :=
        (totient_pos_of_mem (sqf_dvd_mem hk'.1 (Nat.div_dvd_of_dvd hk'.2))).ne'
      field_simp
    rw [Finset.sum_congr rfl hkphi, ← Finset.mul_sum]
    field_simp
    ring
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * (p.2 / d))
      (↑(d.divisors ×ˢ Y) : Set (ℕ × ℕ)) := by
    intro p hp q hq hpq
    change p.1 * (p.2 / d) = q.1 * (q.2 / d) at hpq
    simp only [Finset.mem_coe, Finset.mem_product] at hp hq
    obtain ⟨hmp, hkp⟩ := hp
    obtain ⟨hmq, hkq⟩ := hq
    have hdp : p.1 ∣ d := Nat.dvd_of_mem_divisors hmp
    have hdq : q.1 ∣ d := Nat.dvd_of_mem_divisors hmq
    have hkpf := Finset.mem_filter.mp hkp
    have hkqf := Finset.mem_filter.mp hkq
    have hcop_p : Nat.Coprime (p.2 / d) d :=
      coprime_div_of_squarefree hkpf.2 (sqf_squarefree hkpf.1)
    have hcop_q : Nat.Coprime (q.2 / d) d :=
      coprime_div_of_squarefree hkqf.2 (sqf_squarefree hkqf.1)
    have hgcdp : (p.2 / d * p.1).gcd d = p.1 := by
      rw [Nat.Coprime.gcd_mul_left_cancel p.1 hcop_p, Nat.gcd_eq_left hdp]
    have hgcdq : (q.2 / d * q.1).gcd d = q.1 := by
      rw [Nat.Coprime.gcd_mul_left_cancel q.1 hcop_q, Nat.gcd_eq_left hdq]
    have h1 : p.1 = q.1 := by
      have hpq' : p.2 / d * p.1 = q.2 / d * q.1 := by
        rw [mul_comm (p.2 / d), mul_comm (q.2 / d)]
        exact hpq
      calc p.1 = (p.2 / d * p.1).gcd d := hgcdp.symm
        _ = (q.2 / d * q.1).gcd d := by rw [hpq']
        _ = q.1 := hgcdq
    have hp1ne : p.1 ≠ 0 := by
      intro hp0
      have hdzero : d = 0 := by
        have h := hdp
        rw [hp0] at h
        exact zero_dvd_iff.mp h
      exact hd0 hdzero
    have h2 : p.2 / d = q.2 / d := by
      rw [← h1] at hpq
      exact Nat.mul_left_cancel (Nat.pos_of_ne_zero hp1ne) hpq
    exact Prod.ext h1 (by rw [← Nat.mul_div_cancel' hkpf.2, ← Nat.mul_div_cancel' hkqf.2, h2])
  have himage_sub : ∀ n ∈ (d.divisors ×ˢ Y).image (fun p : ℕ × ℕ => p.1 * (p.2 / d)),
      n ∈ sqf R := by
    intro n hn
    rw [Finset.mem_image] at hn
    obtain ⟨p, hp, rfl⟩ := hn
    obtain ⟨hmp, hkp⟩ := Finset.mem_product.mp hp
    have hdp : p.1 ∣ d := Nat.dvd_of_mem_divisors hmp
    have hk := Finset.mem_filter.mp hkp
    have hdvd : p.1 * (p.2 / d) ∣ p.2 := by
      have h := mul_dvd_mul_right hdp (p.2 / d)
      rwa [Nat.mul_div_cancel' hk.2] at h
    exact sqf_dvd_mem hk.1 hdvd
  have hle : ∑ n ∈ (d.divisors ×ˢ Y).image (fun p : ℕ × ℕ => p.1 * (p.2 / d)),
        ((Nat.totient n : ℝ))⁻¹ ≤ selG R := by
    refine Finset.sum_le_sum_of_subset_of_nonneg himage_sub ?_
    intro n hn _
    exact inv_nonneg.mpr (totient_pos_of_mem hn).le
  have himg : ∑ n ∈ (d.divisors ×ˢ Y).image (fun p : ℕ × ℕ => p.1 * (p.2 / d)),
        ((Nat.totient n : ℝ))⁻¹
      = ∑ p ∈ d.divisors ×ˢ Y, ((Nat.totient (p.1 * (p.2 / d)) : ℝ))⁻¹ := by
    rw [Finset.sum_image]
    intro a ha b hb hab
    exact hinj ha hb hab
  rw [← hA, ← himg]
  exact hle

/-- The optimal Selberg weights are bounded by `1` in absolute value. -/
private lemma selLam_abs_le_one {R : ℕ} (hR : 1 ≤ R) (d : ℕ) : |selLam R d| ≤ 1 := by
  by_cases hd : d ∈ sqf R
  · set Y := (sqf R).filter (fun k => d ∣ k) with hY
    have hd0 : d ≠ 0 := by have := sqf_pos hd; omega
    have hG := selG_pos hR
    have hLam : selLam R d = (ArithmeticFunction.moebius d : ℝ) * ((d : ℝ) / selG R) *
        ∑ k ∈ Y, ((Nat.totient k : ℝ))⁻¹ := by
      rw [selLam_of_mem hd]
      have hterm : ∀ k ∈ Y,
          (ArithmeticFunction.moebius (k / d) : ℝ) * selY R k
            = (ArithmeticFunction.moebius d : ℝ) / (selG R * (Nat.totient k : ℝ)) := by
        intro k hk
        obtain ⟨hkD, hdk⟩ := Finset.mem_filter.mp hk
        rw [selY_of_mem hkD, ← mul_div_assoc, moebius_div_mul hdk (sqf_squarefree hkD)]
      rw [Finset.sum_congr rfl hterm]
      have h2 : ∑ k ∈ Y, (ArithmeticFunction.moebius d : ℝ) / (selG R * (Nat.totient k : ℝ))
          = ((ArithmeticFunction.moebius d : ℝ) / selG R) * ∑ k ∈ Y, ((Nat.totient k : ℝ))⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk0 : (Nat.totient k : ℝ) ≠ 0 :=
          (totient_pos_of_mem (Finset.mem_filter.mp hk).1).ne'
        have hGne : selG R ≠ 0 := hG.ne'
        field_simp
      rw [h2]
      ring
    have hSnn : 0 ≤ ∑ k ∈ Y, ((Nat.totient k : ℝ))⁻¹ :=
      Finset.sum_nonneg fun k hk =>
        inv_nonneg.mpr (totient_pos_of_mem (Finset.mem_filter.mp hk).1).le
    have hmu1 : |(ArithmeticFunction.moebius d : ℝ)| = 1 := by
      have h1 := ArithmeticFunction.abs_moebius_eq_one_of_squarefree (sqf_squarefree hd)
      have h2 : |((ArithmeticFunction.moebius d : ℤ) : ℝ)| = 1 := by exact_mod_cast h1
      simpa using h2
    have hdpos : (0:ℝ) < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
    have habs : |selLam R d| = ((d : ℝ) / selG R) * ∑ k ∈ Y, ((Nat.totient k : ℝ))⁻¹ := by
      rw [hLam, abs_mul, abs_mul, hmu1, one_mul, abs_div, abs_of_pos hdpos,
        abs_of_pos hG, abs_of_nonneg hSnn]
    rw [habs, div_mul_eq_mul_div, div_le_one hG]
    exact selLam_bound_aux hd
  · rw [selLam_of_not_mem hd, abs_zero]
    norm_num


/-- `λ_1 = 1`. -/
private lemma selLam_one {R : ℕ} (hR : 1 ≤ R) : selLam R 1 = 1 := by
  have hG : selG R ≠ 0 := (selG_pos hR).ne'
  have h1 : 1 ∈ sqf R := one_mem_sqf hR
  rw [selLam_of_mem h1]
  have hfilt : (sqf R).filter (fun k => (1:ℕ) ∣ k) = sqf R := by
    ext k
    simp
  rw [hfilt, Nat.cast_one, one_mul]
  have hterm : ∀ k ∈ sqf R, (ArithmeticFunction.moebius (k / 1) : ℝ) * selY R k
      = (selG R * (Nat.totient k : ℝ))⁻¹ := by
    intro k hk
    rw [Nat.div_one, selY_of_mem hk]
    have hsq : (ArithmeticFunction.moebius k : ℤ) ^ 2 = 1 := by
      rw [ArithmeticFunction.moebius_sq, if_pos (sqf_squarefree hk)]
    have hmu : (ArithmeticFunction.moebius k : ℝ) ^ 2 = 1 := by
      have h := congrArg (fun z : ℤ => (z : ℝ)) hsq
      simpa using h
    have hmu' : (ArithmeticFunction.moebius k : ℝ) * (ArithmeticFunction.moebius k : ℝ) = 1 := by
      rw [← sq]; exact hmu
    calc (ArithmeticFunction.moebius k : ℝ) *
          ((ArithmeticFunction.moebius k : ℝ) / (selG R * (Nat.totient k : ℝ)))
        = ((ArithmeticFunction.moebius k : ℝ) * (ArithmeticFunction.moebius k : ℝ)) /
            (selG R * (Nat.totient k : ℝ)) := by rw [mul_div_assoc']
      _ = 1 / (selG R * (Nat.totient k : ℝ)) := by rw [hmu']
      _ = (selG R * (Nat.totient k : ℝ))⁻¹ := by rw [one_div]
  rw [Finset.sum_congr rfl hterm]
  have h2 : ∑ k ∈ sqf R, (selG R * (Nat.totient k : ℝ))⁻¹
      = (selG R)⁻¹ * ∑ k ∈ sqf R, ((Nat.totient k : ℝ))⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_inv]
  rw [h2]
  change (selG R)⁻¹ * selG R = 1
  field_simp

/-- The pointwise Selberg sieve inequality. -/
private lemma selberg_pointwise {Z : ℝ} (hZ : 2 ≤ Z) {N n : ℕ}
    (_hn : n ∈ Finset.Icc 1 N) :
    (if yRough Z n then (1:ℝ) else 0) ≤
      (∑ d ∈ (sqf ⌊Z⌋₊).filter (fun d => d ∣ n), selLam ⌊Z⌋₊ d) ^ 2 := by
  have hZ0 : 0 ≤ Z := by linarith
  have hR1 : 1 ≤ ⌊Z⌋₊ := Nat.le_floor (show ((1:ℕ) : ℝ) ≤ Z by push_cast; linarith)
  by_cases hy : yRough Z n
  · rw [if_pos hy]
    have hfilt : (sqf ⌊Z⌋₊).filter (fun d => d ∣ n) = {1} := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hdD, hdvd⟩
        by_contra hd1
        obtain ⟨p, hpprime, hpd⟩ := Nat.exists_prime_and_dvd hd1
        have hpn : p ∣ n := dvd_trans hpd hdvd
        have hpZ : Z < (p : ℝ) := hy.2 p hpprime hpn
        have hpd' : p ≤ d := Nat.le_of_dvd (by have := sqf_pos hdD; omega) hpd
        have hdle : d ≤ ⌊Z⌋₊ := sqf_le hdD
        have hpg : (p : ℝ) ≤ (⌊Z⌋₊ : ℝ) := by exact_mod_cast le_trans hpd' hdle
        have hfloor : ((⌊Z⌋₊ : ℕ) : ℝ) ≤ Z := Nat.floor_le hZ0
        linarith
      · intro hd
        subst hd
        exact ⟨one_mem_sqf hR1, one_dvd n⟩
    rw [hfilt, Finset.sum_singleton, selLam_one hR1]
    norm_num
  · rw [if_neg hy]
    exact sq_nonneg _

/-- Counting multiples of `L` in `[1, N]`. -/
private lemma card_multiples_Icc (N L : ℕ) (hL : 0 < L) :
    ((Finset.Icc 1 N).filter (fun n => L ∣ n)).card = N / L := by
  have hbi : (Finset.Icc 1 (N / L)).card = ((Finset.Icc 1 N).filter (fun n => L ∣ n)).card := by
    refine Finset.card_nbij (fun m : ℕ => m * L) ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_Icc] at hm
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨le_trans hm.1 (Nat.le_mul_of_pos_right m hL),
        le_trans (Nat.mul_le_mul_right L hm.2) (Nat.div_mul_le_self N L)⟩, ⟨m, mul_comm m L⟩⟩
    · intro a _ b _ hab
      exact Nat.eq_of_mul_eq_mul_right hL hab
    · intro n hn
      simp only [Finset.mem_coe] at hn
      rw [Finset.mem_filter] at hn
      rw [Finset.mem_Icc] at hn
      refine ⟨n / L, ?_, ?_⟩
      · simp only [Finset.mem_coe]
        rw [Finset.mem_Icc]
        refine ⟨?_, Nat.div_le_div_right hn.1.2⟩
        rw [Nat.le_div_iff_mul_le hL, one_mul]
        obtain ⟨c, hc⟩ := hn.2
        have hc1 : 1 ≤ c := by
          by_contra hc0
          have hc0' : c = 0 := by omega
          rw [hc0', mul_zero] at hc
          omega
        rw [hc]
        calc L = L * 1 := (mul_one L).symm
          _ ≤ L * c := Nat.mul_le_mul_left L hc1
      · show n / L * L = n
        exact Nat.div_mul_cancel hn.2
  calc ((Finset.Icc 1 N).filter (fun n => L ∣ n)).card
      = (Finset.Icc 1 (N / L)).card := hbi.symm
    _ = N / L := by rw [Nat.card_Icc]; exact Nat.add_sub_cancel_right (N / L) 1

/-- Expanding the sum of squares of the divisor sums. -/
private lemma sum_sq_expand (R N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (∑ d ∈ (sqf R).filter (fun d => d ∣ n), selLam R d) ^ 2
      = ∑ d1 ∈ sqf R, ∑ d2 ∈ sqf R,
          selLam R d1 * selLam R d2 * ((N / Nat.lcm d1 d2 : ℕ) : ℝ) := by
  have hstep : ∀ n : ℕ,
      (∑ d ∈ (sqf R).filter (fun d => d ∣ n), selLam R d) ^ 2
        = ∑ d1 ∈ sqf R, ∑ d2 ∈ sqf R,
            (if d1 ∣ n ∧ d2 ∣ n then selLam R d1 * selLam R d2 else 0) := by
    intro n
    rw [Finset.sum_filter, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun d1 _ => Finset.sum_congr rfl fun d2 _ => ?_
    by_cases h1 : d1 ∣ n <;> by_cases h2 : d2 ∣ n <;> simp [h1, h2]
  rw [Finset.sum_congr rfl fun n _ => hstep n]
  calc ∑ n ∈ Finset.Icc 1 N, ∑ d1 ∈ sqf R, ∑ d2 ∈ sqf R,
          (if d1 ∣ n ∧ d2 ∣ n then selLam R d1 * selLam R d2 else 0)
      = ∑ d1 ∈ sqf R, ∑ n ∈ Finset.Icc 1 N, ∑ d2 ∈ sqf R,
          (if d1 ∣ n ∧ d2 ∣ n then selLam R d1 * selLam R d2 else 0) := Finset.sum_comm
    _ = ∑ d1 ∈ sqf R, ∑ d2 ∈ sqf R, ∑ n ∈ Finset.Icc 1 N,
          (if d1 ∣ n ∧ d2 ∣ n then selLam R d1 * selLam R d2 else 0) := by
          refine Finset.sum_congr rfl fun d1 _ => Finset.sum_comm
    _ = ∑ d1 ∈ sqf R, ∑ d2 ∈ sqf R,
          selLam R d1 * selLam R d2 * ((N / Nat.lcm d1 d2 : ℕ) : ℝ) := by
          refine Finset.sum_congr rfl fun d1 hd1 => Finset.sum_congr rfl fun d2 hd2 => ?_
          rw [← Finset.sum_filter (p := fun n => d1 ∣ n ∧ d2 ∣ n)
            (f := fun _ => selLam R d1 * selLam R d2)]
          have hlcm : 0 < Nat.lcm d1 d2 :=
            Nat.lcm_pos (by have := sqf_pos hd1; omega) (by have := sqf_pos hd2; omega)
          have hfilt : (Finset.Icc 1 N).filter (fun n => d1 ∣ n ∧ d2 ∣ n)
              = (Finset.Icc 1 N).filter (fun n => Nat.lcm d1 d2 ∣ n) := by
            ext n
            simp only [Finset.mem_filter]
            exact and_congr_right fun _ => (Nat.lcm_dvd_iff).symm
          rw [hfilt, Finset.sum_const, card_multiples_Icc N (Nat.lcm d1 d2) hlcm,
            nsmul_eq_mul]
          ring


/-- The distance between the integer quotient `N / L` and the real quotient is at most `1`. -/
private lemma abs_cast_div_sub (N L : ℕ) (hL : 0 < L) :
    |((N / L : ℕ) : ℝ) - (N : ℝ) / (L : ℝ)| ≤ 1 := by
  have hLr : (0:ℝ) < (L:ℝ) := by exact_mod_cast hL
  have hdm : (L : ℝ) * ((N / L : ℕ) : ℝ) + ((N % L : ℕ) : ℝ) = (N : ℝ) := by
    exact_mod_cast Nat.div_add_mod N L
  have hmod : ((N % L : ℕ) : ℝ) < (L : ℝ) := by exact_mod_cast Nat.mod_lt N hL
  have hmod0 : (0:ℝ) ≤ ((N % L : ℕ) : ℝ) := Nat.cast_nonneg _
  have heq : ((N / L : ℕ) : ℝ) - (N : ℝ) / (L : ℝ) = - (((N % L : ℕ) : ℝ) / (L : ℝ)) := by
    field_simp
    linarith
  rw [heq, abs_neg, abs_of_nonneg (div_nonneg hmod0 hLr.le), div_le_one hLr]
  exact hmod.le

/-- The Selberg sieve bound for the count of `Z`-rough integers up to `X`. -/
private lemma rough_card_le {Z : ℝ} (hZ : 2 ≤ Z) (X : ℝ) (_hX : 0 ≤ X) :
    (((Finset.Icc 1 ⌊X⌋₊).filter (fun n : ℕ => yRough Z n)).card : ℝ)
      ≤ (⌊X⌋₊ : ℝ) / selG ⌊Z⌋₊ + (⌊Z⌋₊ : ℝ) ^ 2 := by
  have hR1 : 1 ≤ ⌊Z⌋₊ := Nat.le_floor (show ((1:ℕ) : ℝ) ≤ Z by push_cast; linarith)
  have hG := selG_pos hR1
  set D := sqf ⌊Z⌋₊ with hD
  set N := ⌊X⌋₊ with hN
  have hsum1 : ∑ n ∈ Finset.Icc 1 N, (if yRough Z n then (1:ℝ) else 0)
      = (((Finset.Icc 1 N).filter (fun n : ℕ => yRough Z n)).card : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h2 : ∑ n ∈ Finset.Icc 1 N, (if yRough Z n then (1:ℝ) else 0)
      ≤ ∑ n ∈ Finset.Icc 1 N, (∑ d ∈ D.filter (fun d => d ∣ n), selLam ⌊Z⌋₊ d) ^ 2 :=
    Finset.sum_le_sum fun n hn => selberg_pointwise hZ hn
  have h3 : ∑ n ∈ Finset.Icc 1 N, (∑ d ∈ D.filter (fun d => d ∣ n), selLam ⌊Z⌋₊ d) ^ 2
      = ∑ d1 ∈ D, ∑ d2 ∈ D,
          selLam ⌊Z⌋₊ d1 * selLam ⌊Z⌋₊ d2 * ((N / Nat.lcm d1 d2 : ℕ) : ℝ) :=
    sum_sq_expand ⌊Z⌋₊ N
  -- the quadratic form
  have hQ : ∑ d1 ∈ D, ∑ d2 ∈ D,
        selLam ⌊Z⌋₊ d1 * selLam ⌊Z⌋₊ d2 * ((N : ℝ) / (Nat.lcm d1 d2 : ℝ))
      = (N : ℝ) * (selG ⌊Z⌋₊)⁻¹ := by
    rw [← selLam_quadform hR1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d1 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d2 _ => ?_
    ring
  have hlcmpos : ∀ d1 ∈ D, ∀ d2 ∈ D, 0 < Nat.lcm d1 d2 := by
    intro d1 hd1 d2 hd2
    exact Nat.lcm_pos (by have := sqf_pos hd1; omega) (by have := sqf_pos hd2; omega)
  have herr : ∑ d1 ∈ D, ∑ d2 ∈ D,
        selLam ⌊Z⌋₊ d1 * selLam ⌊Z⌋₊ d2 *
          (((N / Nat.lcm d1 d2 : ℕ) : ℝ) - (N : ℝ) / (Nat.lcm d1 d2 : ℝ))
      ≤ (⌊Z⌋₊ : ℝ) ^ 2 := by
    have hterm : ∀ d1 ∈ D, ∀ d2 ∈ D,
        selLam ⌊Z⌋₊ d1 * selLam ⌊Z⌋₊ d2 *
          (((N / Nat.lcm d1 d2 : ℕ) : ℝ) - (N : ℝ) / (Nat.lcm d1 d2 : ℝ)) ≤ 1 := by
      intro d1 hd1 d2 hd2
      have hb1 : |selLam ⌊Z⌋₊ d1| ≤ 1 := selLam_abs_le_one hR1 d1
      have hb2 : |selLam ⌊Z⌋₊ d2| ≤ 1 := selLam_abs_le_one hR1 d2
      have hfr : |((N / Nat.lcm d1 d2 : ℕ) : ℝ) - (N : ℝ) / (Nat.lcm d1 d2 : ℝ)| ≤ 1 :=
        abs_cast_div_sub N (Nat.lcm d1 d2) (hlcmpos d1 hd1 d2 hd2)
      have hmul1 : |selLam ⌊Z⌋₊ d1| * |selLam ⌊Z⌋₊ d2| ≤ 1 * 1 :=
        mul_le_mul hb1 hb2 (abs_nonneg _) zero_le_one
      have hmul2 : |selLam ⌊Z⌋₊ d1| * |selLam ⌊Z⌋₊ d2| *
          |((N / Nat.lcm d1 d2 : ℕ) : ℝ) - (N : ℝ) / (Nat.lcm d1 d2 : ℝ)| ≤ 1 * 1 * 1 :=
        mul_le_mul hmul1 hfr (abs_nonneg _) (by norm_num)
      calc selLam ⌊Z⌋₊ d1 * selLam ⌊Z⌋₊ d2 *
            (((N / Nat.lcm d1 d2 : ℕ) : ℝ) - (N : ℝ) / (Nat.lcm d1 d2 : ℝ))
          ≤ |selLam ⌊Z⌋₊ d1 * selLam ⌊Z⌋₊ d2 *
            (((N / Nat.lcm d1 d2 : ℕ) : ℝ) - (N : ℝ) / (Nat.lcm d1 d2 : ℝ))| := le_abs_self _
        _ = |selLam ⌊Z⌋₊ d1| * |selLam ⌊Z⌋₊ d2| *
            |((N / Nat.lcm d1 d2 : ℕ) : ℝ) - (N : ℝ) / (Nat.lcm d1 d2 : ℝ)| := by
              rw [abs_mul, abs_mul]
        _ ≤ 1 := by norm_num at hmul2 ⊢; exact hmul2
    have hcardD : D.card ≤ ⌊Z⌋₊ := by
      calc D.card ≤ (Finset.Icc 1 ⌊Z⌋₊).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = ⌊Z⌋₊ := by rw [Nat.card_Icc]; exact Nat.add_sub_cancel_right _ 1
    calc ∑ d1 ∈ D, ∑ d2 ∈ D,
          selLam ⌊Z⌋₊ d1 * selLam ⌊Z⌋₊ d2 *
            (((N / Nat.lcm d1 d2 : ℕ) : ℝ) - (N : ℝ) / (Nat.lcm d1 d2 : ℝ))
        ≤ ∑ d1 ∈ D, ∑ d2 ∈ D, (1:ℝ) :=
          Finset.sum_le_sum fun d1 hd1 => Finset.sum_le_sum fun d2 hd2 => hterm d1 hd1 d2 hd2
      _ = (D.card : ℝ) * (D.card : ℝ) := by
            simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ (⌊Z⌋₊ : ℝ) ^ 2 := by
            have hc : (D.card : ℝ) ≤ (⌊Z⌋₊ : ℝ) := by exact_mod_cast hcardD
            have h0 : (0:ℝ) ≤ (D.card : ℝ) := Nat.cast_nonneg _
            nlinarith
  have hsplit : ∑ d1 ∈ D, ∑ d2 ∈ D,
        selLam ⌊Z⌋₊ d1 * selLam ⌊Z⌋₊ d2 * ((N / Nat.lcm d1 d2 : ℕ) : ℝ)
      = (∑ d1 ∈ D, ∑ d2 ∈ D,
          selLam ⌊Z⌋₊ d1 * selLam ⌊Z⌋₊ d2 * ((N : ℝ) / (Nat.lcm d1 d2 : ℝ))) +
        (∑ d1 ∈ D, ∑ d2 ∈ D,
          selLam ⌊Z⌋₊ d1 * selLam ⌊Z⌋₊ d2 *
            (((N / Nat.lcm d1 d2 : ℕ) : ℝ) - (N : ℝ) / (Nat.lcm d1 d2 : ℝ))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d1 _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d2 _ => ?_
    ring
  have hQ' : (N : ℝ) * (selG ⌊Z⌋₊)⁻¹ = (N : ℝ) / selG ⌊Z⌋₊ := by
    rw [div_eq_mul_inv]
  calc (((Finset.Icc 1 N).filter (fun n : ℕ => yRough Z n)).card : ℝ)
      = ∑ n ∈ Finset.Icc 1 N, (if yRough Z n then (1:ℝ) else 0) := hsum1.symm
    _ ≤ ∑ n ∈ Finset.Icc 1 N, (∑ d ∈ D.filter (fun d => d ∣ n), selLam ⌊Z⌋₊ d) ^ 2 := h2
    _ = ∑ d1 ∈ D, ∑ d2 ∈ D,
          selLam ⌊Z⌋₊ d1 * selLam ⌊Z⌋₊ d2 * ((N / Nat.lcm d1 d2 : ℕ) : ℝ) := h3
    _ = _ + _ := hsplit
    _ ≤ (N : ℝ) / selG ⌊Z⌋₊ + (⌊Z⌋₊ : ℝ) ^ 2 := by
          rw [hQ]; linarith [herr]
    _ = (⌊X⌋₊ : ℝ) / selG ⌊Z⌋₊ + (⌊Z⌋₊ : ℝ) ^ 2 := by rw [hN]

/-- Shiu's Lemma 2 (p. 164) in the case `k = 1`, `a = 1`: the number of `Z`-rough integers
up to `X` is `≪ X / log Z + Z²`. -/
theorem shiu_selberg_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 0 ≤ X → ∀ Z : ℝ, 2 ≤ Z →
      (((Finset.Icc 1 ⌊X⌋₊).filter (fun n : ℕ => yRough Z n)).card : ℝ) ≤
        C * (X / Real.log Z + Z ^ 2) := by
  obtain ⟨Cg, hCg, hbound⟩ := selG_log_bound
  obtain ⟨R₀, hR₀⟩ := exists_nat_ge (Real.exp (2 * Cg))
  set R₁ : ℕ := max 2 R₀ with hR₁def
  have hR₁2 : 2 ≤ R₁ := le_max_left _ _
  have hR₁le : R₀ ≤ R₁ := le_max_right _ _
  have hlogR₁ : 2 * Cg ≤ Real.log (R₁ : ℝ) := by
    have h1 : Real.exp (2 * Cg) ≤ (R₁ : ℝ) := le_trans hR₀ (by exact_mod_cast hR₁le)
    calc 2 * Cg = Real.log (Real.exp (2 * Cg)) := (Real.log_exp _).symm
      _ ≤ Real.log (R₁ : ℝ) := Real.log_le_log (Real.exp_pos _) h1
  set Z₁ : ℝ := max 4 (2 * (R₁ : ℝ)) with hZ₁def
  have hZ₁4 : (4:ℝ) ≤ Z₁ := le_max_left _ _
  have hZ₁R : (R₁ : ℝ) ≤ Z₁ := by
    have h2 : (2:ℝ) * R₁ ≤ Z₁ := le_max_right _ _
    have h0 : (0:ℝ) ≤ R₁ := by positivity
    linarith
  have hlarge : ∀ X : ℝ, 0 ≤ X → ∀ Z : ℝ, Z₁ ≤ Z →
      (((Finset.Icc 1 ⌊X⌋₊).filter (fun n : ℕ => yRough Z n)).card : ℝ)
        ≤ 4 * (X / Real.log Z + Z ^ 2) := by
    intro X hX Z hZ
    have hZ2 : 2 ≤ Z := by linarith
    have hZ0 : 0 ≤ Z := by linarith
    have hRge : R₁ ≤ ⌊Z⌋₊ := by
      have h1 : (R₁ : ℝ) ≤ Z := le_trans hZ₁R hZ
      exact Nat.le_floor h1
    have hR2 : 2 ≤ ⌊Z⌋₊ := le_trans hR₁2 hRge
    have hlogZpos : 0 < Real.log Z := Real.log_pos (by linarith)
    have hRgehalf : Z / 2 ≤ ((⌊Z⌋₊ : ℕ) : ℝ) := by
      have hfloor : ((⌊Z⌋₊ : ℕ) : ℝ) ≤ Z := Nat.floor_le hZ0
      have hfloor' : Z - 1 < ((⌊Z⌋₊ : ℕ) : ℝ) := by
        have := Nat.lt_floor_add_one Z
        linarith
      linarith
    have hlogR : (1/2:ℝ) * Real.log Z ≤ Real.log ((⌊Z⌋₊ : ℕ) : ℝ) := by
      have h1 : Real.log (Z/2) ≤ Real.log ((⌊Z⌋₊ : ℕ) : ℝ) :=
        Real.log_le_log (by linarith) hRgehalf
      have h2 : Real.log (Z/2) = Real.log Z - Real.log 2 := by
        rw [Real.log_div (by linarith) (by norm_num)]
      have h3 : Real.log 2 ≤ (1/2:ℝ) * Real.log Z := by
        have hZ4 : (4:ℝ) ≤ Z := le_trans hZ₁4 hZ
        have h4 : Real.log 4 ≤ Real.log Z := Real.log_le_log (by norm_num) hZ4
        have hlog4 : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
          norm_num
        linarith
      linarith
    have hGlarge : (1/2:ℝ) * Real.log ((⌊Z⌋₊ : ℕ) : ℝ) ≤ selG ⌊Z⌋₊ := by
      have hb := hbound ⌊Z⌋₊ hR2
      have h1 : Real.log ((⌊Z⌋₊ : ℕ) : ℝ) - Cg ≤ selG ⌊Z⌋₊ := by
        have := (abs_le.mp hb).1
        linarith
      have h2 : 2 * Cg ≤ Real.log ((⌊Z⌋₊ : ℕ) : ℝ) := by
        calc 2 * Cg ≤ Real.log (R₁ : ℝ) := hlogR₁
          _ ≤ Real.log ((⌊Z⌋₊ : ℕ) : ℝ) := by
              refine Real.log_le_log (by positivity) ?_
              exact_mod_cast hRge
      linarith
    have hGpos : 0 < selG ⌊Z⌋₊ := selG_pos (by omega)
    have hcard := rough_card_le hZ2 X hX
    have hGquarter : (1/4:ℝ) * Real.log Z ≤ selG ⌊Z⌋₊ := by linarith
    have hNle : ((⌊X⌋₊ : ℕ) : ℝ) ≤ X := Nat.floor_le hX
    have hNG : ((⌊X⌋₊ : ℕ) : ℝ) / selG ⌊Z⌋₊ ≤ X / selG ⌊Z⌋₊ :=
      div_le_div_of_nonneg_right hNle hGpos.le
    have hXG : X / selG ⌊Z⌋₊ ≤ 4 * (X / Real.log Z) := by
      have h1 : X / selG ⌊Z⌋₊ ≤ X / ((1/4) * Real.log Z) :=
        div_le_div_of_nonneg_left hX (by linarith) hGquarter
      have h2 : X / ((1/4) * Real.log Z) = 4 * (X / Real.log Z) := by
        field_simp
        ring
      linarith
    have hR2le : ((⌊Z⌋₊ : ℕ) : ℝ)^2 ≤ Z^2 := by
      have hRle : ((⌊Z⌋₊ : ℕ) : ℝ) ≤ Z := Nat.floor_le hZ0
      have hR0 : (0:ℝ) ≤ ((⌊Z⌋₊ : ℕ) : ℝ) := by positivity
      nlinarith
    have hZsq0 : (0:ℝ) ≤ Z ^ 2 := by positivity
    linarith
  have hsmall : ∀ X : ℝ, 0 ≤ X → ∀ Z : ℝ, 2 ≤ Z → Z ≤ Z₁ →
      (((Finset.Icc 1 ⌊X⌋₊).filter (fun n : ℕ => yRough Z n)).card : ℝ)
        ≤ max 1 (Real.log Z₁) * (X / Real.log Z + Z ^ 2) := by
    intro X hX Z hZ2 hZle
    have hlogZpos : 0 < Real.log Z := Real.log_pos (by linarith)
    have hlogZle : Real.log Z ≤ Real.log Z₁ := by
      have hZ1 : (0:ℝ) < Z₁ := by linarith
      exact Real.log_le_log (by linarith) hZle
    have hC'1 : (1:ℝ) ≤ max 1 (Real.log Z₁) := le_max_left _ _
    have hC'log : Real.log Z₁ ≤ max 1 (Real.log Z₁) := le_max_right _ _
    have hcard : (((Finset.Icc 1 ⌊X⌋₊).filter (fun n : ℕ => yRough Z n)).card : ℝ) ≤ X + 1 := by
      have h1 : (((Finset.Icc 1 ⌊X⌋₊).filter (fun n : ℕ => yRough Z n)).card : ℝ)
          ≤ ((Finset.Icc 1 ⌊X⌋₊).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      have h2 : ((Finset.Icc 1 ⌊X⌋₊).card : ℝ) = ((⌊X⌋₊ : ℕ) : ℝ) := by
        rw [Nat.card_Icc]
        exact_mod_cast Nat.add_sub_cancel_right (⌊X⌋₊) 1
      have h3 : ((⌊X⌋₊ : ℕ) : ℝ) ≤ X := Nat.floor_le hX
      linarith
    have hXle : X ≤ Real.log Z₁ * (X / Real.log Z) := by
      have hXnn : 0 ≤ X / Real.log Z := div_nonneg hX hlogZpos.le
      calc X = (X / Real.log Z) * Real.log Z := by field_simp
        _ ≤ (X / Real.log Z) * Real.log Z₁ := by nlinarith
        _ = Real.log Z₁ * (X / Real.log Z) := by ring
    have hZsq : (1:ℝ) ≤ Z ^ 2 := by nlinarith
    have hnn : 0 ≤ X / Real.log Z := div_nonneg hX hlogZpos.le
    have hZsq0 : (0:ℝ) ≤ Z ^ 2 := by positivity
    calc (((Finset.Icc 1 ⌊X⌋₊).filter (fun n : ℕ => yRough Z n)).card : ℝ)
        ≤ X + 1 := hcard
      _ ≤ Real.log Z₁ * (X / Real.log Z) + Z^2 := by linarith
      _ ≤ max 1 (Real.log Z₁) * (X / Real.log Z) + max 1 (Real.log Z₁) * Z^2 := by
            have h1 : Real.log Z₁ * (X / Real.log Z) ≤ max 1 (Real.log Z₁) * (X / Real.log Z) :=
              mul_le_mul_of_nonneg_right hC'log hnn
            have h2 : Z^2 ≤ max 1 (Real.log Z₁) * Z^2 :=
              le_mul_of_one_le_left hZsq0 hC'1
            linarith
      _ = max 1 (Real.log Z₁) * (X / Real.log Z + Z ^ 2) := by ring
  refine ⟨max 4 (max 1 (Real.log Z₁)) + 1, by positivity, fun X hX Z hZ2 => ?_⟩
  have hnn : 0 ≤ X / Real.log Z + Z ^ 2 := by
    have h1 : 0 < Real.log Z := Real.log_pos (by linarith)
    have h2 : 0 ≤ X / Real.log Z := div_nonneg hX h1.le
    have h3 : (0:ℝ) ≤ Z ^ 2 := by positivity
    linarith
  by_cases hZ : Z₁ ≤ Z
  · have h := hlarge X hX Z hZ
    have hC : (4:ℝ) ≤ max 4 (max 1 (Real.log Z₁)) + 1 := by
      have := le_max_left 4 (max 1 (Real.log Z₁)); linarith
    calc (((Finset.Icc 1 ⌊X⌋₊).filter (fun n : ℕ => yRough Z n)).card : ℝ)
        ≤ 4 * (X / Real.log Z + Z ^ 2) := h
      _ ≤ (max 4 (max 1 (Real.log Z₁)) + 1) * (X / Real.log Z + Z ^ 2) :=
            mul_le_mul_of_nonneg_right hC hnn
  · push_neg at hZ
    have h := hsmall X hX Z hZ2 hZ.le
    have hC : max 1 (Real.log Z₁) ≤ max 4 (max 1 (Real.log Z₁)) + 1 := by
      have := le_max_right 4 (max 1 (Real.log Z₁)); linarith
    calc (((Finset.Icc 1 ⌊X⌋₊).filter (fun n : ℕ => yRough Z n)).card : ℝ)
        ≤ max 1 (Real.log Z₁) * (X / Real.log Z + Z ^ 2) := h
      _ ≤ (max 4 (max 1 (Real.log Z₁)) + 1) * (X / Real.log Z + Z ^ 2) :=
            mul_le_mul_of_nonneg_right hC hnn

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.LowFreqBound.ShiuAux
