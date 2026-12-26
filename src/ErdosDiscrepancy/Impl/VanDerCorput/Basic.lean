import Mathlib
import ErdosDiscrepancy.Specs.Statements

/-!
# Elementary algebraic and combinatorial helpers for the van der Corput argument
-/

namespace ErdosDiscrepancy.Impl.VanDerCorput

open scoped BigOperators
open ErdosDiscrepancy.Specs.Statements

/-- Reindexing a sum over an interval of length `H`. -/
theorem sum_Icc_shift (n H : ℕ) (f : ℕ → ℂ) :
    ∑ j ∈ Finset.Icc (n + 1) (n + H), f j =
      ∑ h ∈ Finset.Icc 1 H, f (n + h) := by
  induction H with
  | zero => simp
  | succ H ih =>
      have h1 : n + 1 ≤ n + H + 1 := by omega
      have h2 : 1 ≤ H + 1 := by omega
      rw [show n + (H + 1) = n + H + 1 by omega]
      rw [Finset.sum_Icc_succ_top h1, Finset.sum_Icc_succ_top h2, ih]
      congr 1

/-- The conjugate of a completely multiplicative function is completely multiplicative. -/
theorem IsCompletelyMultiplicative.conj {g : ℕ → ℂ}
    (hg : IsCompletelyMultiplicative g) :
    IsCompletelyMultiplicative (fun n => starRingEnd ℂ (g n)) := by
  refine ⟨?_, ?_⟩
  · show starRingEnd ℂ (g 1) = 1
    rw [hg.1, map_one]
  · intro m n hm hn
    show starRingEnd ℂ (g (m * n)) = starRingEnd ℂ (g m) * starRingEnd ℂ (g n)
    rw [hg.2 m n hm hn, map_mul]

/-- The conjugate of a multiplicative function is multiplicative. -/
theorem IsMultiplicative.conj {g : ℕ → ℂ} (hg : IsMultiplicative g) :
    IsMultiplicative (fun n => starRingEnd ℂ (g n)) := by
  refine ⟨?_, ?_⟩
  · show starRingEnd ℂ (g 1) = 1
    rw [hg.1, map_one]
  · intro m n hm hn hcop
    show starRingEnd ℂ (g (m * n)) = starRingEnd ℂ (g m) * starRingEnd ℂ (g n)
    rw [hg.2 m n hm hn hcop, map_mul]

/-- Norm of the conjugate. -/
theorem norm_conj_complex (z : ℂ) : ‖starRingEnd ℂ z‖ = ‖z‖ :=
  RCLike.norm_conj z


/-- Splitting an `Icc` sum into an initial `Icc` sum and a tail `Ioc` sum. -/
theorem sum_Icc_eq_sum_Icc_add_Ioc (n H : ℕ) (f : ℕ → ℂ) :
    ∑ j ∈ Finset.Icc 1 (n + H), f j =
      (∑ j ∈ Finset.Icc 1 n, f j) + ∑ j ∈ Finset.Ioc n (n + H), f j := by
  have h1 : Finset.Icc 1 (n + H) = Finset.Ico 1 (n + H + 1) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  have h2 : Finset.Icc 1 n = Finset.Ico 1 (n + 1) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  have h3 : Finset.Ioc n (n + H) = Finset.Ico (n + 1) (n + H + 1) := by
    ext k
    simp only [Finset.mem_Ioc, Finset.mem_Ico]
    omega
  rw [h1, h2, h3]
  exact (Finset.sum_Ico_consecutive f (by omega) (by omega)).symm

theorem Icc_succ_eq_Ioc (n b : ℕ) : Finset.Icc (n + 1) b = Finset.Ioc n b := by
  ext k
  simp only [Finset.mem_Icc, Finset.mem_Ioc]
  omega

/-- Expanding `‖∑ z_i‖²` as a double sum. -/
theorem norm_sum_sq_eq_double_sum {ι : Type*} (s : Finset ι) (z : ι → ℂ) :
    ((‖∑ i ∈ s, z i‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, z i * starRingEnd ℂ (z j) := by
  have hmul : ((‖∑ i ∈ s, z i‖ ^ 2 : ℝ) : ℂ) =
      (∑ i ∈ s, z i) * starRingEnd ℂ (∑ i ∈ s, z i) := by
    rw [Complex.mul_conj']
    push_cast
    ring
  rw [hmul, map_sum]
  rw [Finset.sum_mul_sum]

/-- Finite pigeonhole: a sum of at most `H²` many norms bounded below in total has one
term at least the total divided by `H²`. -/
theorem exists_norm_ge_of_sum_ge {P : Finset (ℕ × ℕ)} {H : ℕ} (hH : 1 ≤ H)
    (hP : P.Nonempty) (hcard : P.card ≤ H * H) (f : ℕ → ℕ → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hsum : B ≤ ∑ p ∈ P, ‖f p.1 p.2‖) :
    ∃ p ∈ P, B / (H : ℝ) ^ 2 ≤ ‖f p.1 p.2‖ := by
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hHsq : (0 : ℝ) < (H : ℝ) ^ 2 := by positivity
  set c : ℝ := B / (H : ℝ) ^ 2 with hc
  have hc_nonneg : 0 ≤ c := div_nonneg hB hHsq.le
  have hsum_const : ∑ _p ∈ P, c = (P.card : ℝ) * c := by
    rw [Finset.sum_const, nsmul_eq_mul]
  have hPcard : (P.card : ℝ) ≤ (H : ℝ) * (H : ℝ) := by exact_mod_cast hcard
  have hle : ∑ _p ∈ P, c ≤ ∑ p ∈ P, ‖f p.1 p.2‖ := by
    calc ∑ _p ∈ P, c = (P.card : ℝ) * c := hsum_const
      _ ≤ ((H : ℝ) * (H : ℝ)) * c := by gcongr
      _ = B := by
          rw [hc]
          field_simp [hHsq.ne']
          ring
      _ ≤ ∑ p ∈ P, ‖f p.1 p.2‖ := hsum
  obtain ⟨p, hpP, hp⟩ := Finset.exists_le_of_sum_le hP hle
  exact ⟨p, hpP, hp⟩

end ErdosDiscrepancy.Impl.VanDerCorput
