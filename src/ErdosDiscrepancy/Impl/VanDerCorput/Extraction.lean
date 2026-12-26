import Mathlib
import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Impl.VanDerCorput.Harmonic
import ErdosDiscrepancy.Impl.VanDerCorput.Basic

/-!
# Van der Corput extraction step

Given a bounded logarithmic `L²` average of the sums `∑_{h=1}^H z (n + h)`
(with `|z| = 1`), the expansion into diagonal and off-diagonal terms, together
with a pigeonhole argument, yields two distinct shifts `h₁ ≠ h₂` whose
logarithmically weighted correlation is large.
-/

namespace ErdosDiscrepancy.Impl.VanDerCorput

open scoped BigOperators
open ErdosDiscrepancy.Specs.Statements

theorem exists_pair_correlation_ge
    (I : Finset ℕ) (_hI : ∀ n ∈ I, 1 ≤ n)
    (H : ℕ) (hH : 2 ≤ H) (z : ℕ → ℕ → ℂ)
    (hz : ∀ n ∈ I, ∀ h ∈ Finset.Icc 1 H, ‖z n h‖ = 1)
    {K L : ℝ} (hL : 0 < L)
    (hT : (1 / 4) * L ≤ ∑ n ∈ I, (1 : ℝ) / (n : ℝ))
    (hS : (∑ n ∈ I, (1 / (n : ℝ)) * ‖∑ h ∈ Finset.Icc 1 H, z n h‖ ^ 2) ≤ K * L)
    (hKL : 16 * K ≤ (H : ℝ)) :
    ∃ h1 ∈ Finset.Icc 1 H, ∃ h2 ∈ Finset.Icc 1 H, h1 ≠ h2 ∧
      L / (8 * (H : ℝ)) ≤
        ‖∑ n ∈ I, z n h1 * starRingEnd ℂ (z n h2) / (n : ℂ)‖ := by
  set T : ℝ := ∑ n ∈ I, (1 : ℝ) / (n : ℝ) with hTdef
  set S : ℝ := ∑ n ∈ I, (1 / (n : ℝ)) * ‖∑ h ∈ Finset.Icc 1 H, z n h‖ ^ 2 with hSdef
  set inner : ℕ → ℕ → ℂ := fun h1 h2 =>
    ∑ n ∈ I, z n h1 * starRingEnd ℂ (z n h2) / (n : ℂ) with hinner
  have hHpos : (0 : ℝ) < (H : ℝ) := by
    have h2 : (2 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    linarith
  have hHne : (H : ℝ) ≠ 0 := hHpos.ne'
  have hT' : (1 / 4) * L ≤ T := by rw [hTdef]; exact hT
  have hS' : S ≤ K * L := by rw [hSdef]; exact hS
  have hKle : K ≤ (H : ℝ) / 16 := by linarith
  have hSle : S ≤ ((H : ℝ) / 16) * L := by
    have := mul_le_mul_of_nonneg_right hKle hL.le
    linarith
  -- Expand S as a double sum of correlations.
  have hS_cast : (S : ℂ) =
      ∑ h1 ∈ Finset.Icc 1 H, ∑ h2 ∈ Finset.Icc 1 H, inner h1 h2 := by
    rw [hSdef, Complex.ofReal_sum]
    calc ∑ n ∈ I, ((1 / (n : ℝ) * ‖∑ h ∈ Finset.Icc 1 H, z n h‖ ^ 2 : ℝ) : ℂ)
        = ∑ n ∈ I, ∑ h1 ∈ Finset.Icc 1 H, ∑ h2 ∈ Finset.Icc 1 H,
            (z n h1 * starRingEnd ℂ (z n h2)) / (n : ℂ) := by
          refine Finset.sum_congr rfl ?_
          intro n hn
          have h1n : Complex.ofReal ((1 : ℝ) / (n : ℝ)) = 1 / (n : ℂ) := by
            rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
          have hnorm := norm_sum_sq_eq_double_sum (Finset.Icc 1 H) (fun h => z n h)
          rw [Complex.ofReal_mul, h1n, hnorm]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro h1 hh1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro h2 hh2
          ring
      _ = ∑ h1 ∈ Finset.Icc 1 H, ∑ h2 ∈ Finset.Icc 1 H,
            ∑ n ∈ I, (z n h1 * starRingEnd ℂ (z n h2)) / (n : ℂ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl ?_
          intro h1 hh1
          rw [Finset.sum_comm]
      _ = ∑ h1 ∈ Finset.Icc 1 H, ∑ h2 ∈ Finset.Icc 1 H, inner h1 h2 := by
          simp only [hinner]
  -- Diagonal terms.
  have hdiag : ∀ h ∈ Finset.Icc 1 H, inner h h = (T : ℂ) := by
    intro h hh
    rw [hinner, hTdef, Complex.ofReal_sum]
    refine Finset.sum_congr rfl ?_
    intro n hn
    have hzn : ‖z n h‖ = 1 := hz n hn h hh
    have hzc : z n h * starRingEnd ℂ (z n h) = 1 := by
      rw [Complex.mul_conj', hzn]
      norm_num
    rw [hzc]
    have h1n : Complex.ofReal ((1 : ℝ) / (n : ℝ)) = 1 / (n : ℂ) := by
      rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
    rw [h1n]
  have hdiag_sum : ∑ h ∈ Finset.Icc 1 H, inner h h = (H : ℂ) * (T : ℂ) := by
    calc ∑ h ∈ Finset.Icc 1 H, inner h h
        = ∑ _h ∈ Finset.Icc 1 H, (T : ℂ) := by
          refine Finset.sum_congr rfl ?_
          intro h hh
          exact hdiag h hh
      _ = (H : ℂ) * (T : ℂ) := by
          rw [Finset.sum_const, Nat.card_Icc]
          simp [nsmul_eq_mul]
  set Q : Finset (ℕ × ℕ) := Finset.Icc 1 H ×ˢ Finset.Icc 1 H with hQ
  have hQsum : ∑ p ∈ Q, inner p.1 p.2 = (S : ℂ) := by
    rw [hQ, Finset.sum_product']
    exact hS_cast.symm
  have hDsum :
      ∑ p ∈ Q.filter (fun p : ℕ × ℕ => ¬ p.1 ≠ p.2), inner p.1 p.2 =
        (H : ℂ) * (T : ℂ) := by
    rw [← hdiag_sum]
    refine (Finset.sum_bij (s := Finset.Icc 1 H)
      (t := Q.filter (fun p : ℕ × ℕ => ¬ p.1 ≠ p.2))
      (f := fun h => inner h h) (g := fun p => inner p.1 p.2)
      (fun h _ => (h, h)) ?_ ?_ ?_ ?_).symm
    · intro h hh
      rw [hQ]
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hh, hh⟩, by simp⟩
    · intro h1 _ h2 _ heq
      simpa using congrArg Prod.fst heq
    · intro p hp
      rw [hQ] at hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp
      obtain ⟨⟨hp1, hp2⟩, hne⟩ := hp
      have he : p.1 = p.2 := by simpa using hne
      exact ⟨p.1, hp1, Prod.ext rfl he⟩
    · intro h _
      rfl
  have hPsum :
      ∑ p ∈ Q.filter (fun p : ℕ × ℕ => p.1 ≠ p.2), inner p.1 p.2 =
        (S : ℂ) - (H : ℂ) * (T : ℂ) := by
    have hs := Finset.sum_filter_add_sum_filter_not Q
      (fun p : ℕ × ℕ => p.1 ≠ p.2) (fun p => inner p.1 p.2)
    rw [hQsum, hDsum] at hs
    rw [← hs]
    ring
  -- Norm of the off-diagonal sum.
  have hST : S ≤ (H : ℝ) * T := by
    have hHT : (H : ℝ) * (1 / 4 * L) ≤ (H : ℝ) * T := by
      exact mul_le_mul_of_nonneg_left hT' hHpos.le
    have hSL : S ≤ (H : ℝ) * (1 / 4 * L) := by
      have : ((H : ℝ) / 16) * L ≤ (H : ℝ) * (1 / 4 * L) := by nlinarith [hHpos, hL]
      linarith
    linarith
  have hPnorm :
      ‖∑ p ∈ Q.filter (fun p : ℕ × ℕ => p.1 ≠ p.2), inner p.1 p.2‖ =
        (H : ℝ) * T - S := by
    have hcast :
        ∑ p ∈ Q.filter (fun p : ℕ × ℕ => p.1 ≠ p.2), inner p.1 p.2 =
          (((S - (H : ℝ) * T : ℝ) : ℂ)) := by
      rw [hPsum]
      push_cast
      ring
    rw [hcast]
    have hreal : ‖(((S - (H : ℝ) * T : ℝ) : ℂ))‖ = |S - (H : ℝ) * T| := by
      rw [Complex.norm_real]
      exact Real.norm_eq_abs _
    rw [hreal, abs_of_nonpos (by linarith [hST])]
    ring
  have hlower_sum :
      (H : ℝ) / 8 * L ≤
        ∑ p ∈ Q.filter (fun p : ℕ × ℕ => p.1 ≠ p.2), ‖inner p.1 p.2‖ := by
    have htri := norm_sum_le (Q.filter (fun p : ℕ × ℕ => p.1 ≠ p.2))
      (fun p => inner p.1 p.2)
    rw [hPnorm] at htri
    have hHT : (H : ℝ) * (1 / 4 * L) ≤ (H : ℝ) * T :=
      mul_le_mul_of_nonneg_left hT' hHpos.le
    have : (H : ℝ) / 8 * L ≤ (H : ℝ) * T - S := by nlinarith [hHpos, hL, hT', hSle]
    linarith
  -- Pigeonhole over at most `H²` pairs.
  set P : Finset (ℕ × ℕ) := Q.filter (fun p : ℕ × ℕ => p.1 ≠ p.2) with hP
  have hPcard : P.card ≤ H * H := by
    have h1 : P.card ≤ Q.card := Finset.card_filter_le Q _
    have h2 : Q.card = (Finset.Icc 1 H).card * (Finset.Icc 1 H).card := by
      rw [hQ, Finset.card_product]
    have hcardIcc : (Finset.Icc 1 H).card = H := by rw [Nat.card_Icc]; omega
    rw [h2, hcardIcc] at h1
    exact h1
  have hPe : P.Nonempty := by
    refine ⟨(1, 2), ?_⟩
    rw [hP, hQ]
    simp only [Finset.mem_filter, Finset.mem_product]
    have h1 : 1 ∈ Finset.Icc 1 H := by
      simp only [Finset.mem_Icc]
      omega
    have h2 : 2 ∈ Finset.Icc 1 H := by
      simp only [Finset.mem_Icc]
      omega
    exact ⟨⟨h1, h2⟩, by norm_num⟩
  have hB : 0 ≤ (H : ℝ) / 8 * L := by positivity
  have hsumP : (H : ℝ) / 8 * L ≤ ∑ p ∈ P, ‖inner p.1 p.2‖ := by
    rw [hP]; exact hlower_sum
  have hH1 : 1 ≤ H := by omega
  obtain ⟨p, hpP, hpbound⟩ :=
    exists_norm_ge_of_sum_ge (H := H) hH1 hPe hPcard inner hB hsumP
  rcases p with ⟨h1, h2⟩
  rw [hP] at hpP
  rw [hQ] at hpP
  simp only [Finset.mem_filter, Finset.mem_product] at hpP
  obtain ⟨⟨hh1, hh2⟩, hne⟩ := hpP
  have hquot : (H : ℝ) / 8 * L / (H : ℝ) ^ 2 = L / (8 * (H : ℝ)) := by
    field_simp [hHne]
    ring
  refine ⟨h1, hh1, h2, hh2, hne, ?_⟩
  rw [← hquot]
  simpa only [hinner] using hpbound

end ErdosDiscrepancy.Impl.VanDerCorput
